import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix Finset
namespace Spectral

variable {ι : Type} [Fintype ι]

/-- The strict Collatz upper test. -/
def Strict (M : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (M *ᵥ x) i < r * x i

def NN (M : Matrix ι ι ℝ) : Prop := ∀ i j, 0 ≤ M i j

noncomputable def rad (M : Matrix ι ι ℝ) : ℝ := sInf {r | Strict M r}

lemma mv_mono {M : Matrix ι ι ℝ} (hM : NN M) {x y : ι → ℝ} (h : x ≤ y) :
    M *ᵥ x ≤ M *ᵥ y := by
  intro i
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j))

lemma mv_pos {M : Matrix ι ι ℝ} (hM : NN M) {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ (M *ᵥ x) i := by
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hM i j) (h j))

end Spectral
