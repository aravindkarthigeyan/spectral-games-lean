import Spectral.Perron
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Basic

/-!
# Identification of the order-theoretic radius with Mathlib's spectral radius

Every complex eigenvector obeys a weighted maximum norm bound coming
from each strict positive test vector. The real Perron root attains
the bound. Neither irreducibility nor a positive Perron vector is needed.
-/

noncomputable section
namespace Spectral
open Matrix Finset
open scoped ENNReal NNReal

variable {I : Type} [Fintype I] [Nonempty I] {M : Matrix I I ℝ}

/-- A complex eigenvalue has modulus at most the infimum of the strict tests. -/
theorem complex_eigenvalue_le_rad (h : NN M) {z : ℂ} {v : I → ℂ}
    (hv : v ≠ 0) (he : M.map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    ‖z‖ ≤ rad M := by
  refine le_csInf (strict_exists M) ?_
  rintro r ⟨x, hx, hlt⟩
  obtain ⟨i, _, hi⟩ :=
    univ.exists_max_image (fun j ↦ ‖v j‖ / x j) univ_nonempty
  let c : ℝ := ‖v i‖ / x i
  have hc : 0 < c := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact (div_pos (norm_pos_iff.mpr hj) (hx j)).trans_le (hi j (mem_univ j))
  have hci : c * x i = ‖v i‖ := div_mul_cancel₀ _ (hx i).ne'
  have hcv (j : I) : ‖v j‖ ≤ c * x j :=
    (div_le_iff₀ (hx j)).mp (hi j (mem_univ j))
  have hvi : 0 < ‖v i‖ := (mul_pos hc (hx i)).trans_eq hci
  apply le_of_mul_le_mul_right _ hvi
  calc
    ‖z‖ * ‖v i‖ = ‖(z • v) i‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    _ = ‖∑ j, (M i j : ℂ) * v j‖ := by rw [← he]; rfl
    _ ≤ ∑ j, ‖(M i j : ℂ) * v j‖ := norm_sum_le _ _
    _ ≤ c * (M *ᵥ x) i := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h i j)]
      exact (mul_le_mul_of_nonneg_left (hcv j) (h i j)).trans_eq (mul_left_comm _ _ _)
    _ ≤ c * (r * x i) := mul_le_mul_of_nonneg_left (hlt i).le hc.le
    _ = r * ‖v i‖ := by rw [mul_left_comm, hci]

variable [DecidableEq I]

/-- All spectral values of the complexified matrix lie in the closed disk. -/
theorem norm_le_rad_of_mem_spectrum (h : NN M) {z : ℂ}
    (hz : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) : ‖z‖ ≤ rad M := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, he⟩ := hz
  rw [Matrix.sub_mulVec, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at he
  exact complex_eigenvalue_le_rad h hv he.symm

/-- The real Perron root belongs to the complex spectrum. -/
theorem rad_mem_spectrum (h : NN M) :
    (rad M : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hroot := congrArg (algebraMap ℝ ℂ) (rad_root h)
  rw [RingHom.map_det, map_zero, RingHom.mapMatrix_apply] at hroot
  convert hroot using 2
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.scalar_apply]
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ he, map_zero]

/-- The spectral radius of the complexification, as an extended nonnegative real. -/
theorem spectralRadius_eq_rad (h : NN M) :
    spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) = ENNReal.ofReal (rad M) := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz ↦ ?_
    have hcast : (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)).symm
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal (norm_le_rad_of_mem_spectrum h hz)
  · apply le_iSup₂_of_le (rad M : ℂ) (rad_mem_spectrum h)
    have hcast : (‖(rad M : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖(rad M : ℂ)‖ :=
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (rad M : ℂ))).symm
    rw [hcast]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rad_nonneg h)]

/-- Real-valued version convenient for comparison with a threshold. -/
theorem rad_eq_spectralRadius (h : NN M) :
    rad M = (spectralRadius ℂ (M.map (algebraMap ℝ ℂ))).toReal := by
  rw [spectralRadius_eq_rad h, ENNReal.toReal_ofReal (rad_nonneg h)]


/-- The supremum is attained, including at spectral radius zero. -/
theorem rad_isGreatest (h : NN M) :
    IsGreatest ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (M.map (algebraMap ℝ ℂ))) (rad M) := by
  constructor
  · exact ⟨(rad M : ℂ), rad_mem_spectrum h, by
      change ‖(rad M : ℂ)‖ = rad M
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rad_nonneg h)]⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact norm_le_rad_of_mem_spectrum h hz

theorem strict_iff_spectralRadius_lt (h : NN M) {r : ℝ} :
    Strict M r ↔ (spectralRadius ℂ (M.map (algebraMap ℝ ℂ))).toReal < r := by
  rw [← rad_eq_spectralRadius h, strict_iff h]

end Spectral
