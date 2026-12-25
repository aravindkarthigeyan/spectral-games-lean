import Spectral.Base
open Matrix Finset
noncomputable section
namespace Spectral
variable {ι : Type} [Fintype ι] [Nonempty ι] {M : Matrix ι ι ℝ} {r : ℝ}

lemma strict_pos (h : NN M) (hr : Strict M r) : 0 < r := by
  obtain ⟨x,hx,h₁⟩ := hr
  let i := Classical.arbitrary ι
  exact pos_of_mul_pos_left ((mv_pos h (fun i => (hx i).le) i).trans_lt (h₁ i)) (hx i).le

lemma strict_exists (M : Matrix ι ι ℝ) : ∃ r, Strict M r := by
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (M *ᵥ (1 : ι → ℝ)) univ_nonempty
  refine ⟨(M *ᵥ 1) j + 1, 1, fun _ => zero_lt_one, fun i => ?_⟩
  simp only [Pi.one_apply, mul_one]
  exact (hj i (mem_univ i)).trans_lt (lt_add_one _)

lemma rad_le (h : NN M) (hr : Strict M r) : rad M ≤ r :=
  csInf_le ⟨0, fun _ ha => (strict_pos h ha).le⟩ hr

lemma strict_iff (h : NN M) : Strict M r ↔ rad M < r := by
  constructor
  · rintro ⟨x,hx,h₁⟩
    obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => (M *ᵥ x) i / x i) univ_nonempty
    obtain ⟨s,hj',hs⟩ := exists_between ((div_lt_iff₀ (hx j)).mpr (h₁ j))
    exact (rad_le h ⟨x, hx, fun i => (div_lt_iff₀ (hx i)).mp
      ((hj i (mem_univ i)).trans_lt hj')⟩).trans_lt hs
  · intro hlt
    obtain ⟨s,⟨x,hx,h₁⟩,hs⟩ := exists_lt_of_csInf_lt (strict_exists M) hlt
    exact ⟨x,hx,fun i => (h₁ i).trans (mul_lt_mul_of_pos_right hs (hx i))⟩


/-- Solve a forced positive linear equation in an order interval. -/
private lemma forced (h : NN M) (hr : Strict M r) :
    ∃ (x : ι → ℝ) (a : ℝ), (∀ i, 0 < x i) ∧ 0 < a ∧
      ∀ i, (M *ᵥ x) i + a = r * x i := by
  have hr0 := strict_pos h hr
  obtain ⟨v,hv,h₁⟩ := hr
  obtain ⟨j,_,hj⟩ := univ.exists_min_image (fun i => r*v i - (M *ᵥ v) i) univ_nonempty
  let a := r*v j - (M *ᵥ v) j
  have ha : 0 < a := sub_pos.mpr (h₁ j)
  let : ∀ i, Fact ((0:ℝ) ≤ v i) := fun i => ⟨(hv i).le⟩
  let X := ∀ i, Set.Icc (0:ℝ) (v i)
  let val : X → ι → ℝ := fun x i => (x i).val
  have pos (x : X) (i : ι) : 0 < ((M *ᵥ val x) i + a) / r :=
    div_pos (add_pos_of_nonneg_of_pos (mv_pos h (fun k => (x k).property.1) i) ha) hr0
  let f : X →o X :=
    { toFun := fun x i => ⟨((M *ᵥ val x) i + a) / r, (pos x i).le, by
        apply (div_le_iff₀ hr0).mpr
        have hle : (M *ᵥ val x) i ≤ (M *ᵥ v) i := mv_mono h (fun k => (x k).property.2) i
        have hm : a ≤ r*v i - (M *ᵥ v) i := hj i (mem_univ i)
        linarith⟩
      monotone' := by
        intro x y hxy i
        exact div_le_div_of_nonneg_right
          (add_le_add_left (mv_mono h (show val x ≤ val y from fun k => hxy k) i) a) hr0.le }
  let x := f.lfp
  have heq (i : ι) : ((M *ᵥ val x) i + a) / r = val x i :=
    congrArg (fun t : X => val t i) (OrderHom.map_lfp f)
  refine ⟨val x, a, fun i => (pos x i).trans_eq (heq i), ha, fun i => ?_⟩
  exact ((div_eq_iff hr0.ne').mp (heq i)).trans (mul_comm _ _)


private abbrev Triple (ι : Type) := ℝ × ℝ × (ι → ℝ)

private def sol (M : Matrix ι ι ℝ) (R : ℝ) : Set (Triple ι) :=
  Set.Icc (rad M,0,0) (R,R,1) ∩
  ({p | ∑ i, p.2.2 i = 1} ∩
   {p | M *ᵥ p.2.2 + (fun _ => p.2.1) = p.1 • p.2.2})

omit [Nonempty ι] in
private lemma sol_compact (M : Matrix ι ι ℝ) (R : ℝ) : IsCompact (sol M R) := by
  apply isCompact_Icc.inter_right
  apply IsClosed.inter
  · exact isClosed_eq (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).comp continuous_snd.snd)) continuous_const
  · apply isClosed_eq
    · exact (continuous_const.matrix_mulVec continuous_snd.snd).add
        (continuous_pi fun _ => continuous_snd.fst)
    · exact continuous_fst.smul continuous_snd.snd

private lemma sol_mem (h : NN M) (hr : Strict M r) {R : ℝ} (hrR : r ≤ R) :
    ∃ p ∈ sol M R, p.1 = r := by
  have hr0 := strict_pos h hr
  obtain ⟨v,a,hv,ha,he⟩ := forced h hr
  let b := ∑ i, v i
  have hb : 0 < b := Finset.sum_pos (fun i _ => hv i) univ_nonempty
  let w : ι → ℝ := b⁻¹ • v
  have hw (i) : 0 < w i := mul_pos (inv_pos.mpr hb) (hv i)
  have hu (i) : w i ≤ 1 := by
    change b⁻¹ * v i ≤ 1
    rw [inv_mul_le_iff₀ hb, mul_one]
    exact single_le_sum (f := v) (fun i _ => (hv i).le) (mem_univ i)
  have heq : M *ᵥ w + (fun _ => b⁻¹ * a) = r • w := by
    dsimp [w]
    rw [Matrix.mulVec_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, he]
    ring
  have haux : b⁻¹ * a ≤ R := by
    let j := Classical.arbitrary ι
    have h1 := congrFun heq j
    change (M *ᵥ w) j + b⁻¹ * a = r * w j at h1
    have h2 := mv_pos h (fun i => (hw i).le) j
    nlinarith [hu j]
  refine ⟨(r,b⁻¹*a,w), ⟨⟨⟨rad_le h hr, (mul_pos (inv_pos.mpr hb) ha).le, fun i => (hw i).le⟩,
    hrR, haux, hu⟩, ?_, heq⟩, rfl⟩
  change ∑ i, b⁻¹ * v i = 1
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ hb.ne'


lemma rad_nonneg (h : NN M) : 0 ≤ rad M :=
  le_csInf (strict_exists M) (fun _ ht => (strict_pos h ht).le)

/-- The infimum of strict upper tests is attained as an actual eigenvalue.
We normalize the forced equations to mass one and minimize their parameter on
a compact set. A positive forcing at the minimum would allow a smaller test. -/
theorem perron (h : NN M) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧ M *ᵥ v = rad M • v := by
  obtain ⟨R,hR⟩ := strict_exists M
  obtain ⟨u,hu,_⟩ := sol_mem h hR le_rfl
  obtain ⟨⟨r,a,v⟩,⟨⟨⟨hr,ha,hv⟩,hR'⟩,h1,he⟩,hmin⟩ :=
    (sol_compact M R).exists_isMinOn ⟨u,hu⟩ continuous_fst.continuousOn
  change rad M ≤ r at hr
  change 0 ≤ a at ha
  change (0 : ι → ℝ) ≤ v at hv
  change M *ᵥ v + (fun _ => a) = r • v at he
  have hrad : rad M = r := by
    apply hr.eq_or_lt.resolve_right
    intro hh
    obtain ⟨s,hs,h'⟩ := exists_between hh
    obtain ⟨q,hq,hq'⟩ := sol_mem h ((strict_iff h).mpr hs) (h'.le.trans hR'.1)
    have hle : r ≤ q.1 := hmin hq
    exact h'.not_ge (hle.trans_eq hq')
  have ha0 : a = 0 := by
    apply le_antisymm _ ha
    by_contra! ha'
    have hl (i) : (M *ᵥ v) i < r * v i := by
      have he' : (M *ᵥ v) i + a = r * v i := congrFun he i
      linarith
    have hvp (i) : 0 < v i := pos_of_mul_pos_right
      ((mv_pos h hv i).trans_lt (hl i)) ((rad_nonneg h).trans hr)
    exact hrad.not_lt ((strict_iff h).mp ⟨v,hvp,hl⟩)
  refine ⟨v,hv,h1,?_⟩
  ext i
  have he' : (M *ᵥ v) i + a = r * v i := congrFun he i
  rw [ha0, add_zero, ← hrad] at he'
  exact he'

theorem rad_root [DecidableEq ι] (h : NN M) :
    (Matrix.scalar ι (rad M) - M).det = 0 := by
  obtain ⟨x,_,hs,he⟩ := perron h
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, fun h0 => ?_, ?_⟩
  · simp [h0] at hs
  · rw [Matrix.sub_mulVec, he, Matrix.scalar_apply, sub_eq_zero]
    ext i
    rw [Matrix.mulVec_diagonal]
    rfl

theorem rad_transpose_le (h : NN M) : rad Mᵀ ≤ rad M := by
  obtain ⟨v,hv,hs,he⟩ := perron (M := Mᵀ) (fun i j => h j i)
  rw [Matrix.mulVec_transpose] at he
  refine le_csInf (strict_exists M) ?_
  rintro r ⟨x,hx,hlt⟩
  have hp : 0 < v ⬝ᵥ x := by
    have : ∃ j, 0 < v j := by
      by_contra! hz
      have hh : v = 0 := funext fun i => le_antisymm (hz i) (hv i)
      simp [hh] at hs
    obtain ⟨i,hi⟩ := this
    exact (mul_pos hi (hx i)).trans_le (Finset.single_le_sum
      (f := fun j => v j * x j) (fun j _ => mul_nonneg (hv j) (hx j).le) (mem_univ i))
  apply le_of_mul_le_mul_right _ hp
  calc
    rad Mᵀ * (v ⬝ᵥ x) = v ⬝ᵥ M *ᵥ x := by rw [dotProduct_mulVec, he, smul_dotProduct, smul_eq_mul]
    _ ≤ r * (v ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (hlt i).le (hv i)).trans_eq (mul_left_comm _ _ _)

theorem rad_transpose (h : NN M) : rad Mᵀ = rad M :=
  le_antisymm (rad_transpose_le h)
    (by simpa using (rad_transpose_le (M := Mᵀ) (fun i j => h j i)))

end Spectral
