import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Separation of an integer matrix eigenvalue from an integral threshold

The argument works at repeated roots as well. We shift the matrix by the threshold,
bound the sum of absolute coefficients of its characteristic polynomial by expansion
of the determinant, then select the *least* nonvanishing coefficient.
-/

namespace Spectral
open Polynomial

/-- Sum of the absolute values of integer coefficients. -/
noncomputable def coeffMass (p : ℤ[X]) : ℝ :=
  ∑ i ∈ p.support, |(p.coeff i : ℝ)|

private lemma mass_nn (p : ℤ[X]) : 0 ≤ coeffMass p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma mass_ext {p : ℤ[X]} {t : Finset ℕ} (h : p.support ⊆ t) :
    coeffMass p = ∑ i ∈ t, |(p.coeff i : ℝ)| := by
  apply Finset.sum_subset h
  intro i _ hi
  have h0 : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
  simp [h0]

private lemma mass_add (p q : ℤ[X]) :
    coeffMass (p + q) ≤ coeffMass p + coeffMass q := by
  rw [mass_ext (Polynomial.support_add (p := p) (q := q)),
      mass_ext (p := p) (Finset.subset_union_left (s₂ := q.support)),
      mass_ext (p := q) (Finset.subset_union_right (s₁ := p.support)),
      ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by rw [coeff_add, Int.cast_add]; exact abs_add_le _ _

private lemma mass_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    coeffMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMass]
  | @insert a s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (mass_add ..).trans (add_le_add le_rfl ih)

private lemma mass_monomial (i : ℕ) (a : ℤ) :
    coeffMass (monomial i a) = |(a : ℝ)| := by
  rw [mass_ext (support_monomial_subset i a), Finset.sum_singleton]; simp

private lemma mass_neg (p : ℤ[X]) : coeffMass (-p) = coeffMass p := by
  simp [coeffMass]

private lemma mass_mul (p q : ℤ[X]) :
    coeffMass (p * q) ≤ coeffMass p * coeffMass q := by
  calc
    coeffMass (p * q) =
        coeffMass (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial i (p.coeff i) * monomial j (q.coeff j)) := by
        congr 1
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        exact congrArg₂ (· * ·) p.as_sum_support q.as_sum_support
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          coeffMass (monomial i (p.coeff i) * monomial j (q.coeff j)) :=
        (mass_sum ..).trans (Finset.sum_le_sum fun _ _ ↦ mass_sum ..)
    _ = coeffMass p * coeffMass q := by
        simp_rw [monomial_mul_monomial, mass_monomial, Int.cast_mul, abs_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rfl

private lemma mass_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (a : ℝ)
    (ha : 0 ≤ a) (hf : ∀ i, coeffMass (f i) ≤ a) :
    coeffMass (∏ i ∈ s, f i) ≤ a ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [monomial_zero_left] using (mass_monomial 0 1).le
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.card_insert_of_notMem h, pow_succ']
    exact (mass_mul ..).trans (mul_le_mul (hf i) ih (mass_nn _) ha)


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mass_charmatrix (M : Matrix ι ι ℤ) (a : ℝ)
    (hM : ∀ i j, |(M i j : ℝ)| ≤ a) (i j : ι) :
    coeffMass (M.charmatrix i j) ≤ a + 1 := by
  have hc : coeffMass (C (M i j)) = |(M i j : ℝ)| := by
    simpa [monomial_zero_left] using mass_monomial 0 (M i j)
  by_cases he : i = j
  · subst j
    rw [Matrix.charmatrix_apply_eq, sub_eq_add_neg]
    apply (mass_add ..).trans
    have hx : coeffMass X = 1 := by simpa [monomial_one_one_eq_X] using mass_monomial 1 1
    rw [mass_neg, hc, hx, add_comm]
    exact add_le_add (hM i i) le_rfl
  · rw [Matrix.charmatrix_apply_ne _ _ _ he, mass_neg, hc]
    exact (hM i j).trans (le_add_of_nonneg_right zero_le_one)

/-- Leibniz expansion bound, uniform over arbitrary finite index types. -/
theorem charpoly_coeffMass_le (M : Matrix ι ι ℤ) (a : ℝ)
    (ha : 0 ≤ a) (hM : ∀ i j, |(M i j : ℝ)| ≤ a) :
    coeffMass M.charpoly ≤
      ((Fintype.card ι).factorial : ℝ) * (a + 1) ^ Fintype.card ι := by
  change coeffMass M.charmatrix.det ≤ _
  rw [Matrix.det_apply']
  apply (mass_sum ..).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, (a + 1) ^ Fintype.card ι := by
      apply Finset.sum_le_sum
      intro σ _
      have hprod := mass_prod Finset.univ (fun i ↦ M.charmatrix (σ i) i)
        (a + 1) (by positivity) (fun i ↦ mass_charmatrix M a hM (σ i) i)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simpa [h, mass_neg] using hprod
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]


/-- A real root of a nonzero integer polynomial, if nonzero and at most one
in magnitude, must have magnitude at least the reciprocal coefficient mass. -/
theorem one_le_coeffMass_mul_abs (p : ℤ[X]) (hp : p ≠ 0)
    (t : ℝ) (ht : t ≠ 0) (ht₁ : |t| ≤ 1)
    (hroot : p.eval₂ (Int.castRingHom ℝ) t = 0) :
    1 ≤ coeffMass p * |t| := by
  let r := p.support.min' (support_nonempty.mpr hp)
  have hr : r ∈ p.support := Finset.min'_mem _ _
  have hr₁ : 1 ≤ |(p.coeff r : ℝ)| := by
    exact_mod_cast (Int.one_le_abs (mem_support_iff.mp hr))
  let f (i : ℕ) : ℝ := (p.coeff i : ℝ) * t ^ i
  have hsum : ∑ i ∈ p.support, f i = 0 := by
    rw [eval₂_eq_sum, Polynomial.sum_def] at hroot
    exact hroot
  have htail : ∑ i ∈ p.support.erase r, f i = -f r := by
    apply eq_neg_of_add_eq_zero_left
    exact (Finset.sum_erase_add _ f hr).trans hsum
  have hsmall : ∀ i ∈ p.support.erase r,
      |f i| ≤ |(p.coeff i : ℝ)| * (|t| * |t| ^ r) := by
    intro i hi
    obtain ⟨hir, his⟩ := Finset.mem_erase.mp hi
    have hrle : r ≤ i := Finset.min'_le _ _ his
    have hri : r+1 ≤ i := by omega
    dsimp [f]
    rw [abs_mul, abs_pow, ← pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg t) ht₁ hri) (abs_nonneg _)
  have hpow : 0 < |t| ^ r := pow_pos (abs_pos.mpr ht) _
  apply le_of_mul_le_mul_right _ hpow
  calc
    1 * |t| ^ r ≤ |(p.coeff r : ℝ)| * |t| ^ r :=
      mul_le_mul_of_nonneg_right hr₁ hpow.le
    _ = |∑ i ∈ p.support.erase r, f i| := by rw [htail, abs_neg]; simp [f, abs_mul]
    _ ≤ ∑ i ∈ p.support.erase r, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ p.support.erase r, |(p.coeff i : ℝ)| * (|t| * |t| ^ r) :=
      Finset.sum_le_sum hsmall
    _ ≤ coeffMass p * |t| * |t| ^ r := by
      rw [← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ ↦ abs_nonneg _)) (by positivity)


/-- The shifted integral matrix packages the translated determinant without
expanding a polynomial substitution. -/
theorem shift_charpoly_root (M : Matrix ι ι ℤ) (s : ℕ) (ρ : ℝ)
    (hρ : (Matrix.scalar ι ρ - M.map (Int.castRingHom ℝ)).det = 0) :
    (M - Matrix.scalar ι (s : ℤ)).charpoly.eval₂ (Int.castRingHom ℝ) (ρ - s) = 0 := by
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  convert hρ using 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.scalar_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem shift_mass (M : Matrix ι ι ℤ) (s U : ℕ)
    (hM : ∀ i j, |M i j| ≤ (U : ℤ)) :
    coeffMass (M - Matrix.scalar ι (s : ℤ)).charpoly ≤
      ((Fintype.card ι).factorial : ℝ) * ((s : ℝ) + U + 1) ^ Fintype.card ι := by
  apply charpoly_coeffMass_le _ _ (by positivity)
  intro i j
  have hij : |(M i j : ℝ)| ≤ (U : ℝ) := by exact_mod_cast hM i j
  rw [Matrix.sub_apply, Int.cast_sub, Matrix.scalar_apply]
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Int.cast_natCast]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s), add_comm]
    exact add_le_add le_rfl hij
  · rw [Matrix.diagonal_apply_ne _ he, Int.cast_zero, sub_zero]
    exact hij.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))


/-- Reciprocal separation, with an upper bound on the dimension. In particular
any principal block of an ambient n-dimensional matrix can use the same bound. -/
theorem eigenvalue_separation (M : Matrix ι ι ℤ) (s U n : ℕ) (ρ : ℝ)
    (hcard : Fintype.card ι ≤ n)
    (hM : ∀ i j, |M i j| ≤ (U : ℤ))
    (hρ : (Matrix.scalar ι ρ - M.map (Int.castRingHom ℝ)).det = 0)
    (hne : ρ ≠ (s : ℝ)) :
    1 ≤ (n.factorial : ℝ) * ((s : ℝ) + U + 1) ^ n * |ρ - s| := by
  have hbase : 1 ≤ (s : ℝ) + U + 1 := le_add_of_nonneg_left (by positivity)
  by_cases ht : |ρ - s| ≤ 1
  · have hmass := one_le_coeffMass_mul_abs _
      (Matrix.charpoly_monic (M - Matrix.scalar ι (s : ℤ))).ne_zero
      _ (sub_ne_zero.mpr hne) ht (shift_charpoly_root M s ρ hρ)
    apply hmass.trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (shift_mass M s U hM).trans
    apply mul_le_mul _ (pow_le_pow_right₀ hbase hcard) (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le hcard
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (Nat.one_le_cast.mpr (Nat.factorial_pos n)) (one_le_pow₀ hbase))
      (le_of_not_ge ht)

/-- A gap that works simultaneously for all blocks of size at most n. -/
theorem eigenvalue_gap_of_le (M : Matrix ι ι ℤ) (s U n : ℕ) (ρ h : ℝ)
    (hcard : Fintype.card ι ≤ n)
    (hM : ∀ i j, |M i j| ≤ (U : ℤ))
    (hρ : (Matrix.scalar ι ρ - M.map (Int.castRingHom ℝ)).det = 0)
    (hh : 8 * h * ((n.factorial : ℝ) * ((s : ℝ) + U + 1) ^ n) ≤ 1) :
    ρ = s ∨ 4 * h < |ρ - s| := by
  by_cases he : ρ = (s : ℝ)
  · exact Or.inl he
  right
  have hsep := eigenvalue_separation M s U n ρ hcard hM hρ he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n.factorial : ℝ) * ((s : ℝ) + U + 1) ^ n by positivity)
  linarith only [hsep, hh]

/-- The formula of Section 1.1, with arbitrary ambient dimension n. -/
theorem eigenvalue_gap_padded (M : Matrix ι ι ℤ) (s U n : ℕ) (ρ h : ℝ)
    (hcard : Fintype.card ι ≤ n)
    (hM : ∀ i j, |M i j| ≤ (U : ℤ))
    (hρ : (Matrix.scalar ι ρ - M.map (Int.castRingHom ℝ)).det = 0)
    (hh : h = 1 / (8 * (n.factorial : ℝ) * ((s : ℝ) + U + 1) ^ n)) :
    ρ = s ∨ 4 * h < |ρ - s| := by
  apply eigenvalue_gap_of_le M s U n ρ h hcard hM hρ
  rw [hh]
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  apply le_of_eq
  field_simp

/-- The bound for a full matrix, without padding the dimension. -/
theorem eigenvalue_gap (M : Matrix ι ι ℤ) (s U : ℕ) (ρ h : ℝ)
    (hM : ∀ i j, |M i j| ≤ (U : ℤ))
    (hρ : (Matrix.scalar ι ρ - M.map (Int.castRingHom ℝ)).det = 0)
    (hh : h = 1 / (8 * ((Fintype.card ι).factorial : ℝ) *
      ((s : ℝ) + U + 1) ^ Fintype.card ι)) :
    ρ = s ∨ 4 * h < |ρ - s| :=
  eigenvalue_gap_padded M s U _ ρ h le_rfl hM hρ hh

end Spectral

