import Spectral.Unit

/-!
# Additive error in the unit-cube evaluation oracle

Approximating exponentials changes the *input* of the nonexpansive log map
by at most twice the requested inner error. Thus the error estimate needs
no Lipschitz constant for the original matrix operator F.
-/

noncomputable section
namespace Spectral
open Real

variable {I : Type} {e x y C : ℝ}

private lemma log_sub_le_two_mul (hx : 0 < x) (hy : 1 / 2 ≤ y)
    (he : 0 ≤ e) (hxy : x - y ≤ e) : log x - log y ≤ 2 * e := by
  have hy' : 0 < y := by linarith only [hy]
  rw [← log_div hx.ne' hy'.ne']
  refine (log_le_sub_one_of_pos (div_pos hx hy')).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy']
  linarith only [hxy, mul_le_mul_of_nonneg_left hy he]

/-- Absolute error in exp, viewed as an additive displacement in log coordinates. -/
theorem log_exp_error (hy : 0 ≤ y) (he : 0 ≤ e) (he' : e ≤ 1 / 2)
    (h : |x - exp y| ≤ e) : 0 < x ∧ |log x - y| ≤ 2 * e := by
  have hy' := one_le_exp_iff.mpr hy
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h
  have hx : 1 / 2 ≤ x := by linarith only [hy', he', hl]
  have hp : 0 < x := by linarith only [hx]
  have hub := log_sub_le_two_mul hp (by linarith only [hy'] : 1 / 2 ≤ exp y) he hu
  have hlb := log_sub_le_two_mul (exp_pos y) hx he hl
  rw [log_exp] at hub hlb
  exact ⟨hp, abs_sub_le_iff.mpr ⟨hub, hlb⟩⟩

private lemma cap_error (C : ℝ) (he : 0 ≤ e) (h : |x - y| ≤ e) :
    |min C x - min C y| ≤ e := by
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, add_min, add_min]
  exact ⟨min_le_min (le_add_of_nonneg_left he) (sub_le_iff_le_add.mp hu),
    min_le_min (le_add_of_nonneg_left he) (sub_le_iff_le_add.mp hl)⟩

/-- The inner oracle computes the natural logarithm after the positive
floor. Its input X is an approximation to the coordinatewise exponential. -/
def logOutput (F : (I → ℝ) → I → ℝ) (a : ℝ) (X : I → ℝ) (i : I) : ℝ :=
  log (max 1 (F X i / a))

def encodeOutput (C : ℝ) (L : I → ℝ) : I → ℝ :=
  rescale C (fun i ↦ min C (L i))

variable {F : (I → ℝ) → I → ℝ} {a : ℝ} {X L z : I → ℝ}

/-- The full evaluation bound, before rounding the final scaled output. -/
theorem normalized_eval_error (hm : Monotone F)
    (hh : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c • F x)
    (ha : 0 < a) (hC : 1 ≤ C) (hz : unitCube z) (he : 0 ≤ e) (he' : e ≤ 1 / 2)
    (hX : ∀ i, |X i - ex (unscale C z) i| ≤ e)
    (hL : ∀ i, |L i - logOutput F a X i| ≤ e) (i : I) :
    |encodeOutput C L i - rescale C (clipLog F a C (unscale C z)) i| ≤ 6 * e := by
  have hCp := zero_lt_one.trans_le hC
  let w (j : I) := log (X j)
  have hx (j : I) := log_exp_error (unscale_box hCp hz j).1 he he' (hX j)
  have hwe : ex w = X := funext fun j ↦ exp_log (hx j).1
  have hc := clip_nonexpanding hm hh ha C w (unscale C z) (2 * e) (by positivity)
    (fun j ↦ (hx j).2) i
  have hcap : |min C (L i) - clipLog F a C w i| ≤ e := by
    unfold clipLog
    rw [hwe]
    exact cap_error C he (hL i)
  have hsum : |min C (L i) - clipLog F a C (unscale C z) i| ≤ 3 * e :=
    (abs_sub_le _ (clipLog F a C w i) _).trans
      ((add_le_add hcap hc).trans (by linarith))
  unfold encodeOutput rescale
  rw [sub_sub_sub_cancel_right, div_sub_div_same, abs_div, abs_of_pos (half_pos hCp),
    div_le_iff₀ (half_pos hCp)]
  linarith only [hsum, mul_le_mul_of_nonneg_left hC he]


variable [Fintype I]

/-- Six times the inner error controls the normalized unit-cube oracle. -/
theorem unit_eval_error (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s)
    (hz : unitCube z) (he : 0 ≤ e) (he' : e ≤ 1 / 2)
    (hX : ∀ i, |X i - ex (unscale (polyCap (Fintype.card I) b) z) i| ≤ e)
    (hL : ∀ i, |L i - logOutput T.F (rate s (scaleK (Fintype.card I) s U)) X i| ≤ e)
    (i : I) :
    |encodeOutput (polyCap (Fintype.card I) b) L i - unitMap T s U b z i| ≤ 6 * e := by
  have hC : 1 ≤ (polyCap (Fintype.card I) b : ℝ) := by
    exact Nat.one_le_cast.mpr (by unfold polyCap; omega)
  exact normalized_eval_error T.mono T.hom (scale_bounds (Fintype.card I) s U hs).rate_pos
    hC hz he he' hX hL i

/-- Round to the nearest grid point, breaking ties up, then project the integer
numerator onto the interval from -2^m to 2^m. -/
def roundUnit (m : ℕ) (x : ℝ) : ℤ :=
  max (-(2 : ℤ)^m) (min ((2 : ℤ)^m) ⌊x * (2 : ℝ)^m + 1 / 2⌋)

private lemma roundUnit_real (m : ℕ) (x : ℝ) :
    (roundUnit m x : ℝ) =
      max (-(2 : ℝ)^m) (min ((2 : ℝ)^m) (⌊x * (2 : ℝ)^m + 1 / 2⌋ : ℝ)) := by
  unfold roundUnit
  push_cast
  rfl

theorem roundUnit_box (m : ℕ) (x : ℝ) :
    |(roundUnit m x : ℝ) / (2 : ℝ)^m| ≤ 1 := by
  have hp : 0 < (2 : ℝ)^m := by positivity
  rw [roundUnit_real, abs_le, le_div_iff₀ hp, div_le_iff₀ hp, neg_mul, one_mul]
  exact ⟨le_max_left _ _, max_le (neg_le_self hp.le) (min_le_left _ _)⟩

/-- Projection onto the integer box cannot increase the error relative
to the true answer. The rounding stage costs half a unit in the last place. -/
theorem roundUnit_error (m : ℕ) (hy : |y| ≤ 1)
    (he : 0 ≤ e) (h : |x-y| ≤ e) :
    |(roundUnit m x : ℝ) / (2 : ℝ)^m - y| ≤ 1 / (2 * (2 : ℝ)^m) + e := by
  have hp : 0 < (2 : ℝ)^m := by positivity
  let d : ℝ := 1 / (2 * (2 : ℝ)^m)
  have heq : d * (2 : ℝ)^m = 1/2 := by unfold d; field_simp
  have h1 := Int.floor_le (x * (2 : ℝ)^m + 1 / 2)
  have h2 := Int.lt_floor_add_one (x * (2 : ℝ)^m + 1 / 2)
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  rw [roundUnit_real]
  apply abs_sub_le_iff.mpr
  change _ ≤ d + e ∧ _ ≤ d + e
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_right hy₁ hp.le, heq,
        mul_nonneg he hp.le]
    · exact min_le_of_right_le (by
        linarith only [h1, mul_le_mul_of_nonneg_right hu hp.le, heq])
  · rw [sub_le_comm, le_div_iff₀ hp]
    apply le_max_of_le_right
    apply le_min
    · linarith only [mul_le_mul_of_nonneg_right hy₂ hp.le, heq,
        mul_nonneg he hp.le]
    · linarith only [h2, mul_le_mul_of_nonneg_right hl hp.le, heq]


/-- Four guard bits suffice at both transcendental evaluation stages.
Even after rounding and projection the answer lies in the cube and
meets the requested precision in every coordinate. -/
theorem unit_oracle_precision (T : RowTest I) (s U b m : ℕ) (hs : 1 ≤ s)
    (hz : unitCube z)
    (hX : ∀ i, |X i - ex (unscale (polyCap (Fintype.card I) b) z) i| ≤
      1 / (2 : ℝ)^(m + 4))
    (hL : ∀ i, |L i - logOutput T.F (rate s (scaleK (Fintype.card I) s U)) X i| ≤
      1 / (2 : ℝ)^(m + 4)) :
    let u := fun i ↦ roundUnit m (encodeOutput (polyCap (Fintype.card I) b) L i)
    let w := readDyadic u (fun _ ↦ m)
    unitCube w ∧ ∀ i, |w i - unitMap T s U b z i| ≤ 1 / (2 : ℝ)^m := by
  have hp : 0 < (2 : ℝ)^m := by positivity
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 4) := by
    rw [pow_add]
    have hge : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    linarith only [hge]
  have he : 1 / (2 : ℝ) ^ (m + 4) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  intro u w
  refine ⟨fun i ↦ roundUnit_box m _, fun i ↦ ?_⟩
  have h := unit_eval_error T s U b hs hz (by positivity) he hX hL i
  apply (roundUnit_error m (unitMap_box T s U b z i) (by positivity) h).trans
  rw [pow_add]
  field_simp
  norm_num

end Spectral

