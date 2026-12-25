import Spectral.Base
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Finset
namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Order reflection from a strictly positive supersolution. The maximum
    principle applied to a quotient avoids any spectral decomposition. -/
theorem zMatrix_order_reflect (N : Matrix ι ι ℝ) (v : ι → ℝ)
    (hz : ∀ i j, i ≠ j → N i j ≤ 0) (hv : ∀ i, 0 < v i)
    (hNv : ∀ i, 0 < (N *ᵥ v) i)
    {x y : ι → ℝ} (hxy : N *ᵥ x ≤ N *ᵥ y) : x ≤ y := by
  intro k
  by_contra! hk
  let w := x - y
  have hw : ∀ j, (N *ᵥ w) j ≤ 0 := by
    intro j
    dsimp [w]
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    exact sub_nonpos.mpr (hxy j)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => w j / v j) ⟨k, mem_univ k⟩
  let t := w i / v i
  have ht : 0 < t := lt_of_lt_of_le (div_pos (sub_pos.mpr hk) (hv k)) (hmax k (mem_univ k))
  have hle : ∀ j, w j ≤ t * v j := fun j =>
    (div_le_iff₀ (hv j)).mp (hmax j (mem_univ j))
  have heq : t * v i = w i := div_mul_cancel₀ _ (hv i).ne'
  have hc : t * (N *ᵥ v) i ≤ (N *ᵥ w) i := by
    change t * ∑ j, N i j * v j ≤ ∑ j, N i j * w j
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    by_cases h : i = j
    · subst j
      exact le_of_eq (congrArg _ heq)
    · exact mul_le_mul_of_nonpos_left (hle j) (hz i j h)
  exact not_lt_of_ge (hc.trans (hw i)) (mul_pos ht (hNv i))

/-- Expand the determinant down all permutation terms. In Cramer's
    numerator exactly one factor is supplied by the right-hand side. -/
theorem cramer_abs_bound (N : Matrix ι ι ℝ) (B c : ℝ)
    (hB : ∀ i j, |N i j| ≤ B) (hc : 0 ≤ c) (i : ι) :
    |N.cramer (fun _ => c) i| ≤ c * (Fintype.card ι).factorial *
      B ^ (Fintype.card ι - 1) := by
  rw [Matrix.cramer_apply, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let A := N.updateCol i (fun _ => c)
  have hterm (σ : Equiv.Perm ι) :
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, A (σ j) j| ≤ c * B ^ (Fintype.card ι - 1) := by
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hsign, one_mul, Finset.abs_prod,
      ← Finset.mul_prod_erase _ _ (mem_univ i)]
    have hcol : |A (σ i) i| = c := by
      simp [A, Matrix.updateCol_self, abs_of_nonneg hc]
    rw [hcol]
    refine mul_le_mul_of_nonneg_left ?_ hc
    calc
      _ ≤ ∏ _j ∈ (univ.erase i), B := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
        intro j hj
        dsimp only [A]
        rw [Matrix.updateCol_ne (mem_erase.mp hj).1]
        exact hB _ _
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ i), card_univ]
  refine (sum_le_card_nsmul _ _ _ (fun σ _ => hterm σ)).trans ?_
  rw [card_univ, Fintype.card_perm, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- An invertible matrix with integral entries has absolute determinant at least one. -/
theorem one_le_abs_det_integral (N : Matrix ι ι ℝ)
    (hInt : ∀ i j, ∃ z : ℤ, N i j = (z : ℝ)) (hdet : N.det ≠ 0) :
    1 ≤ |N.det| := by
  choose f hf using hInt
  let Z : Matrix ι ι ℤ := Matrix.of f
  have hZ : N = Z.map (fun z => (z : ℝ)) := by
    ext i j
    exact hf i j
  have hcast : N.det = (Z.det : ℝ) := by rw [Int.cast_det, ← hZ]
  have hnz : Z.det ≠ 0 := fun h => hdet (by rw [hcast, h, Int.cast_zero])
  rw [hcast, ← Int.cast_abs, ← Int.cast_one (R := ℝ)]
  exact Int.cast_le.mpr (Int.one_le_abs hnz)

/-- Cofactor estimate for an integral Z-matrix with a strictly positive
    supersolution. No inverse or spectral hypothesis is required separately. -/
theorem integral_zMatrix_bound (N : Matrix ι ι ℝ) (v x : ι → ℝ) (B c : ℝ)
    (hInt : ∀ i j, ∃ z : ℤ, N i j = (z : ℝ))
    (hB : ∀ i j, |N i j| ≤ B) (hc : 0 ≤ c)
    (hz : ∀ i j, i ≠ j → N i j ≤ 0) (hv : ∀ i, 0 < v i)
    (hNv : ∀ i, 0 < (N *ᵥ v) i) (hx : ∀ i, (N *ᵥ x) i ≤ c) (i : ι) :
    x i ≤ c * (Fintype.card ι).factorial * B ^ (Fintype.card ι - 1) := by
  have hreflect := @zMatrix_order_reflect ι _ _ N v hz hv hNv
  have hinj : Function.Injective N.mulVec := fun _ _ h =>
    le_antisymm (hreflect h.le) (hreflect h.ge)
  have hunit : IsUnit N.det :=
    (Matrix.isUnit_iff_isUnit_det N).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have hd := one_le_abs_det_integral N hInt hunit.ne_zero
  let d : ι → ℝ := fun _ => c
  let y := N⁻¹ *ᵥ d
  have hy : N *ᵥ y = d := by
    rw [show y = N⁻¹ *ᵥ d from rfl, Matrix.mulVec_mulVec, N.mul_nonsing_inv hunit,
      Matrix.one_mulVec]
  have hxy : x ≤ y := hreflect (by rw [hy]; exact hx)
  have hcramer : N.det * y i = N.cramer d i :=
    congrFun (Matrix.det_smul_inv_mulVec_eq_cramer N d hunit) i
  calc
    x i ≤ y i := hxy i
    _ ≤ |y i| := le_abs_self _
    _ ≤ |N.det| * |y i| := le_mul_of_one_le_left (abs_nonneg _) hd
    _ = |N.cramer d i| := by rw [← abs_mul, hcramer]
    _ ≤ _ := cramer_abs_bound N B c hB hc i

/-- The low comparison bound. This applies to any finite principal block
    and to any real subsolution x. Here b = Ks - 3 in the spectral test.
    The strict supersolution is exactly the order information used from
    the low-side Perron bound. -/
theorem low_cofactor_bound (M : Matrix ι ι ℝ) (b K : ℤ) (U : ℝ) (x v : ι → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hInt : ∀ i j, ∃ z : ℤ, M i j = (z : ℝ))
    (hU : ∀ i j, M i j ≤ U) (hb : 0 < b) (hK : 0 < K)
    (hv : ∀ i, 0 < v i)
    (hstrict : ∀ i, (K : ℝ) * (M *ᵥ v) i < (b : ℝ) * v i)
    (hx : ∀ i, x i ≤ 2 + (K : ℝ) / b * (M *ᵥ x) i) (i : ι) :
    x i ≤ 2 * (b : ℝ) * (Fintype.card ι).factorial *
      ((b : ℝ) + K * U) ^ (Fintype.card ι - 1) := by
  let N : Matrix ι ι ℝ := (b : ℝ) • (1 : Matrix ι ι ℝ) - (K : ℝ) • M
  have hb' : 0 < (b : ℝ) := Int.cast_pos.mpr hb
  have hK' : 0 < (K : ℝ) := Int.cast_pos.mpr hK
  have hentry (j k : ι) :
      N j k = (b : ℝ) * (if j = k then 1 else 0) - (K : ℝ) * M j k := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hmul (w : ι → ℝ) (j : ι) :
      (N *ᵥ w) j = (b : ℝ) * w j - (K : ℝ) * (M *ᵥ w) j := by
    simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine integral_zMatrix_bound N v x ((b : ℝ) + K * U) (2 * b) ?_ ?_ (by positivity)
    ?_ hv ?_ ?_ i
  · intro j k
    obtain ⟨z, hz⟩ := hInt j k
    refine ⟨b * (if j = k then 1 else 0) - K * z, ?_⟩
    rw [hentry, hz]
    split <;> simp
  · intro j k
    rw [hentry]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split <;> simp [abs_of_pos hb', hb'.le]
    · rw [abs_of_nonneg (mul_nonneg hK'.le (hM j k))]
      exact mul_le_mul_of_nonneg_left (hU j k) hK'.le
  · intro j k hjk
    rw [hentry, ite_eq_right hjk, mul_zero]
    exact sub_nonpos.mpr (mul_nonneg hK'.le (hM j k))
  · intro j
    rw [hmul]
    exact sub_pos.mpr (hstrict j)
  · intro j
    rw [hmul]
    have h := mul_le_mul_of_nonneg_left (hx j) hb'.le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hb'.ne'] at h
    linarith only [h]

/-- Pad the dimension m of the reachable block to the ambient dimension n.
    The right side equals 2 L K^n for L = n! (s + U + 1)^n. -/
theorem cofactor_scale_bound (m n s U K : ℕ) (b : ℝ)
    (hm : 0 < m) (hmn : m ≤ n) (hK : 0 < K) (hb : 0 ≤ b)
    (hbK : b ≤ (K : ℝ) * s) :
    2 * b * (m.factorial : ℝ) * (b + (K : ℝ) * U) ^ (m - 1) ≤
      2 * ((n.factorial : ℝ) * ((s : ℝ) + U + 1) ^ n) * (K : ℝ) ^ n := by
  let P : ℝ := ((s : ℝ) + U + 1) * K
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) hK1
  have hsum : b + (K : ℝ) * U ≤ P := by
    dsimp [P]
    linarith only [hbK, hK1]
  have hbp : b ≤ P := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hp : b * (b + (K : ℝ) * U) ^ (m - 1) ≤ P ^ n := by
    calc
      _ ≤ P * P ^ (m - 1) := mul_le_mul hbp
        (pow_le_pow_left₀ (by positivity) hsum _) (by positivity) (by linarith only [hP])
      _ = P ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
      _ ≤ _ := pow_le_pow_right₀ hP hmn
  have hf : (m.factorial : ℝ) ≤ n.factorial := Nat.cast_le.mpr (Nat.factorial_le hmn)
  calc
    _ = 2 * (m.factorial : ℝ) * (b * (b + (K : ℝ) * U) ^ (m - 1)) := by ring
    _ ≤ 2 * (n.factorial : ℝ) * P ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hp
        (by positivity) (by positivity)
    _ = _ := by dsimp [P]; rw [mul_pow]; ring

/-- Section 1.3, in the same scale as the translated characteristic
    polynomial. Apply to the full matrix or a reachable principal block.
    For h = 1/K the assumptions use the threshold s - 3h and the
    conclusion is x_i ≤ 2 L K^n at every coordinate of that block. -/
theorem low_region_bound {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (n s U K : ℕ) (x : I → ℝ)
    (hn : Fintype.card I ≤ n) (hs : 3 < K * s)
    (hM : ∀ i j, 0 ≤ M i j) (hU : ∀ i j, M i j ≤ (U : ℤ))
    (hlow : Strict (M.map (Int.castRingHom ℝ)) ((s : ℝ) - 3 * (1 / (K : ℝ))))
    (hx : ∀ i, x i ≤ 2 + (M.map (Int.castRingHom ℝ) *ᵥ x) i /
        ((s : ℝ) - 3 * (1 / (K : ℝ)))) (i : I) :
    x i ≤ 2 * ((n.factorial : ℝ) * ((s : ℝ) + U + 1) ^ n) * (K : ℝ) ^ n := by
  let b := (K : ℤ) * s - 3
  let A := M.map (Int.castRingHom ℝ)
  have hb : 0 < b := sub_pos.mpr (by exact_mod_cast hs)
  have hK : 0 < K := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hs)
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hcast : (b : ℝ) = (K : ℝ) * s - 3 := by simp [b]
  have hscale : (s : ℝ) - 3 * (1 / (K : ℝ)) = (b : ℝ) / K := by
    rw [hcast]
    field_simp
  obtain ⟨v, hv, hv'⟩ := hlow
  have hsuper (j : I) : (((K : ℤ) : ℝ)) * (A *ᵥ v) j < (b : ℝ) * v j := by
    have h := hv' j
    rw [hscale, div_mul_eq_mul_div, lt_div_iff₀ hK'] at h
    rw [Int.cast_natCast, mul_comm]
    exact h
  have hsub (j : I) : x j ≤ 2 + (((K : ℤ) : ℝ)) / b * (A *ᵥ x) j := by
    have h := hx j
    rw [hscale, div_div_eq_mul_div] at h
    rw [Int.cast_natCast, div_mul_eq_mul_div, mul_comm (K : ℝ)]
    exact h
  have hbound := low_cofactor_bound A b (K : ℤ) (U : ℝ) x v
    (fun j k => Int.cast_nonneg (hM j k)) (fun j k => ⟨M j k, rfl⟩)
    (fun j k => by
      change (M j k : ℝ) ≤ (U : ℝ)
      exact_mod_cast hU j k)
    hb (by exact_mod_cast hK) hv hsuper hsub i
  rw [Int.cast_natCast] at hbound
  exact hbound.trans (cofactor_scale_bound _ n s U K b (Fintype.card_pos_iff.mpr ⟨i⟩)
    hn hK (Int.cast_nonneg hb.le) (by rw [hcast]; exact sub_le_self _ (by positivity)))

end Spectral

