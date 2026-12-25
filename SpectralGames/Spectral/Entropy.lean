import Spectral.Scaling
import Spectral.Radius

/-!
Strict rational thresholds, with explicit common denominators for the two
families. The computed query uses the scaled rows. The target predicate uses
the original matrices and Mathlib's complex spectral radius.
-/
noncomputable section
open Matrix
open scoped Classical
namespace Spectral
variable {I J : Type} [Fintype I] [Fintype J]

def RowFamily.scale (A : RowFamily I J) (d : ℕ) : RowFamily I J where
  actions := A.actions
  row i a j := d * A.row i a j
  nn i a j := mul_nonneg (Nat.cast_nonneg _) (A.nn i a j)

def RowFamily.Encoded (A : RowFamily I J) (d U : ℕ) : Prop :=
  ∀ i a j, (∃ z : ℤ, (d:ℝ) * A.row i a j = z) ∧ (d:ℝ) * A.row i a j ≤ U

def Growth (M : Matrix I I ℝ) :=
  (spectralRadius ℂ (M.map (algebraMap ℝ ℂ))).toReal

def EntropyWin (A : RowFamily I J) (B : RowFamily J I) (t : ℝ) :=
  ∃ p : A.Policy, ∀ q : B.Policy, Growth (A.mat p * B.mat q) < t

variable (A : RowFamily I J) (B : RowFamily J I) {d e s U V : ℕ} {t : ℝ}

theorem entropy_scaled [Nonempty I] (hd : 0 < d) (he : 0 < e)
    (ht : (d:ℝ) * e * t = s) :
    EntropyWin A B t ↔
    (entropyTest (A.scale d) (B.scale e)).Wins (Below Set.univ s) := by
  change (∃ p : A.Policy, ∀ q : B.Policy, Growth (A.mat p * B.mat q) < t) ↔
    ∃ p : A.Policy, ∀ q : B.Policy,
      Below Set.univ s (((d:ℝ) • A.mat p) * ((e:ℝ) • B.mat q))
  apply exists_congr
  intro p
  apply forall_congr'
  intro q
  have hM : NN (A.mat p * B.mat q) := (entropyTest A B).nn _ ⟨p,q,rfl⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← ht,
    below_scale hM Set.univ_nonempty (by positivity),
    below_all hM, rad_eq_spectralRadius hM]
  rfl

/-- One approximate log-map query determines the global value comparison.
All row choices are independent, including in rectangular families. -/
theorem entropy_iff [Nonempty I] (hd : 0 < d) (he : 0 < e) (hs : 1 ≤ s)
    (ht : (d:ℝ) * e * t = s) (hA : A.Encoded d U) (hB : B.Encoded e V)
    {y : I → ℝ}
    (hy : Query (entropyTest (A.scale d) (B.scale e)) s (Fintype.card J * (U*V)) y) :
    EntropyWin A B t ↔ ∀ i, y i < boundary I s (Fintype.card J * (U*V)) := by
  have hi := entropyTest_integral (A.scale d) (B.scale e) U V hA hB
  rw [entropy_scaled A B hd he ht, classify hs hi Set.univ_nonempty hy]
  simp

end Spectral
