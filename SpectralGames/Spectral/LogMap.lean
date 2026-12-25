import Spectral.Base
noncomputable section
open Real
namespace Spectral
variable {I : Type}

def ex (y : I → ℝ) (i : I) : ℝ := exp (y i)

def clipLog (F : (I → ℝ) → I → ℝ) (a C : ℝ) (y : I → ℝ) (i : I) : ℝ :=
  min C (log (max 1 (F (ex y) i / a)))

def Approx (T : (I → ℝ) → I → ℝ) (C d : ℝ) (y : I → ℝ) : Prop :=
  ∀ i, 0 ≤ y i ∧ y i ≤ C ∧ |T y i - y i| ≤ d

def Nonexpanding (T : (I → ℝ) → I → ℝ) : Prop :=
  ∀ y z d, 0 ≤ d → (∀ i, |y i - z i| ≤ d) → ∀ i, |T y i - T z i| ≤ d

variable {F : (I → ℝ) → I → ℝ} {a C d : ℝ} {y z : I → ℝ}

lemma clip_box (F : (I → ℝ) → I → ℝ) (a : ℝ) (hC : 0 ≤ C) (y : I → ℝ) (i : I) :
    0 ≤ clipLog F a C y i ∧ clipLog F a C y i ≤ C :=
  ⟨le_min hC (log_nonneg (le_max_left _ _)),min_le_left _ _⟩

lemma clip_forward (hm : Monotone F)
    (hh : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c • F x)
    (ha : 0 < a) (hd : 0 ≤ d) (hy : ∀ i, y i ≤ d + z i) (i : I) :
    clipLog F a C y i ≤ d + clipLog F a C z i := by
  have hx : ex y ≤ exp d • ex z := by
    intro j
    simpa [ex, exp_add] using exp_monotone (hy j)
  have h := hm hx i
  rw [hh _ (exp_pos _) _] at h
  have h1 : 1 ≤ exp d := one_le_exp_iff.mpr hd
  let b := max 1 (F (ex z) i / a)
  have hb : 1 ≤ b := le_max_left _ _
  have h2 : max 1 (F (ex y) i / a) ≤ exp d * b := by
    apply max_le (one_le_mul_of_one_le_of_one_le h1 hb)
    refine (div_le_div_of_nonneg_right h ha.le).trans ?_
    change exp d * F (ex z) i / a ≤ _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le
  have h3 := log_le_log (zero_lt_one.trans_le (le_max_left _ _)) h2
  rw [log_mul (exp_pos _).ne' (zero_lt_one.trans_le hb).ne',log_exp] at h3
  unfold clipLog
  rw [min_comm C (log (max 1 (F (ex z) i / a))), add_min]
  exact le_min ((min_le_right _ _).trans h3)
    ((min_le_left _ _).trans (le_add_of_nonneg_left hd))


theorem clip_nonexpanding (hm : Monotone F)
    (hh : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c • F x)
    (ha : 0 < a) (C : ℝ) : Nonexpanding (clipLog F a C) := by
  intro y z d hd h i
  have h1 := clip_forward (C := C) (y := y) (z := z) hm hh ha hd
    (fun j => sub_le_iff_le_add.mp (abs_le.mp (h j)).2) i
  have h2 := clip_forward (C := C) (y := z) (z := y) hm hh ha hd
    (fun j => by linarith [(abs_le.mp (h j)).1]) i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Real existence by lattice fixed points, separate from efficient approximation. -/
theorem clip_exists (hm : Monotone F)
    (hh : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c • F x)
    (ha : 0 < a) (hC : 0 ≤ C) (hd : 0 ≤ d) :
    ∃ y, Approx (clipLog F a C) C d y := by
  let : Fact ((0:ℝ) ≤ C) := ⟨hC⟩
  let X := I → Set.Icc (0:ℝ) C
  let val : X → I → ℝ := fun y i => (y i).val
  let g : X →o X :=
    { toFun := fun y i => ⟨_,clip_box F a hC (val y) i⟩
      monotone' := by
        intro y z hy i
        change clipLog F a C (val y) i ≤ clipLog F a C (val z) i
        have h := clip_forward (y := val y) (z := val z) (C := C) hm hh ha (d := 0)
          le_rfl (fun j => by rw [zero_add]; exact hy j) i
        simpa only [zero_add] using h }
  let y := g.lfp
  refine ⟨val y,fun i => ⟨(y i).property.1,(y i).property.2,?_⟩⟩
  have hfix : clipLog F a C (val y) i = val y i :=
    congrArg (fun x : X => val x i) (OrderHom.map_lfp g)
  rwa [hfix,sub_self,abs_zero]

lemma upper_residual (hy : Approx (clipLog F a C) C d y) (i : I) :
    ex y i ≤ exp d * max 1 (F (ex y) i / a) := by
  have h : y i ≤ d + log (max 1 (F (ex y) i / a)) := by
    have h1 := (abs_le.mp (hy i).2.2).1
    unfold clipLog at h1
    linarith [min_le_right C (log (max 1 (F (ex y) i / a)))]
  simpa only [ex,exp_add,exp_log (zero_lt_one.trans_le (le_max_left (1:ℝ) _))] using exp_le_exp.mpr h

lemma lower_residual (ha : 0 < a) (hy : Approx (clipLog F a C) C d y)
    {i : I} (hi : y i + d < C) :
    F (ex y) i ≤ a * exp d * ex y i := by
  have h := (abs_le.mp (hy i).2.2).2
  unfold clipLog at h
  have ht := (min_le_iff.mp (sub_le_iff_le_add.mp h)).resolve_left (by linarith)
  have hu := (log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left (1:ℝ) _))).mp ht
  rw [exp_add] at hu
  have h1 := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hu)
  exact h1.trans_eq (by unfold ex; ring)

lemma edge_residual (ha : 0 < a) (hy : Approx (clipLog F a C) C d y)
    {i j : I} {s : ℝ} (hs : 1 ≤ s) (has : a ≤ s)
    (he : ex y j ≤ F (ex y) i) : y j ≤ y i + (log s + d) := by
  have hj : y j - log s ≤ clipLog F a C y i := by
    apply le_min
    · exact (sub_le_self _ (log_nonneg hs)).trans (hy j).2.1
    apply (le_log_iff_exp_le (zero_lt_one.trans_le (le_max_left _ _))).mpr
    rw [exp_sub, exp_log (ha.trans_le has)]
    exact le_max_of_le_right ((div_le_div_of_nonneg_right he (ha.le.trans has)).trans
      (div_le_div_of_nonneg_left ((exp_pos _).le.trans he) ha has))
  linarith [(abs_le.mp (hy i).2.2).2]
end Spectral

