import Spectral.Entropy
import Spectral.BranchGame
import Spectral.Unit

/-!
# The two decision reductions

A query certificate is just a dyadic point with a small residual in the
unit cube. The Boolean tests below do not inspect a spectral radius,
a policy, or a limiting probability.
-/
open Matrix Finset Filter Topology
namespace Spectral
variable {I J : Type} [Fintype I] [Fintype J]
  {u : I → ℤ} {m : I → ℕ} {d e s U V b : ℕ} {t : ℝ}

/-- The global comparison for independently chosen matrix rows. -/
theorem entropy_decode [Nonempty I] (A : RowFamily I J) (B : RowFamily J I)
    (hd : 0 < d) (he : 0 < e) (hs : 1 ≤ s)
    (ht : (d:ℝ) * e * t = s) (hA : A.Encoded d U) (hB : B.Encoded e V)
    (hb : s + Fintype.card J * (U*V) + 1 ≤ 2^b)
    (hz : UnitQuery (entropyTest (A.scale d) (B.scale e)) s
      (Fintype.card J * (U*V)) b (readDyadic u m)) :
    (∃ p : A.Policy, ∀ q : B.Policy,
      (spectralRadius ℂ ((A.mat p * B.mat q).map (algebraMap ℝ ℂ))).toReal < t) ↔
    decodeUnit Finset.univ b u m = true := by
  have hi := entropyTest_integral (A.scale d) (B.scale e) U V hA hB
  have h := unit_classify_dyadic hs hb hi Finset.univ_nonempty hz
  rw [Finset.coe_univ] at h
  exact (entropy_scaled A B hd he ht).trans h

namespace Branch.Game
variable {D W : ℕ} (G : Game I D W)

/-- One dyadic answer determines the winning predicate for every starting
type. We expose the generation limit and both strategy quantifiers. -/
theorem branching_decode [DecidableEq I]
    (hb : threshold (Fintype.card I) D W + threshold (Fintype.card I) D W * W + 1 ≤ 2^b)
    (hz : UnitQuery G.rows.test (threshold (Fintype.card I) D W)
      (threshold (Fintype.card I) D W * W) b (readDyadic u m)) (i : I) :
    (∃ p : G.Policy, ∀ q : G.Policy, Tendsto
      (fun n => (G.law (G.play p q)).generation n i) atTop (𝓝 0)) ↔
      decodeUnit {i} b u m = true := by
  have h := unit_classify_dyadic (threshold_pos _ G.denom) hb G.rows_integral
    (Finset.singleton_nonempty i) hz
  rw [Finset.coe_singleton] at h
  exact (G.wins_iff_limit i).symm.trans ((G.wins_iff i).trans h)

/-- A bound on the initial encoding gives a sufficient polynomial size
for the input of the spectral query, even after the perturbation. -/
def branchBits (n a : ℕ) : ℕ := 3 + n*n + a*n + 3*a + 1

theorem branching_bits (n a : ℕ) (ha : D + D * W + 1 ≤ 2 ^ a) (hd : 1 ≤ D) :
    threshold n D W + threshold n D W * W + 1 ≤ 2 ^ branchBits n a := by
  have hD : D ≤ 2^a := by omega
  have hW : W+1 ≤ 2^a := by nlinarith
  have hK := scaleK_le_pow n D (D*W) a ha
  let j := 3+n*n+a*n
  have hT : threshold n D W ≤ 2^a * (2^a * 2^j) :=
    Nat.mul_le_mul hD (Nat.mul_le_mul hD hK)
  have hL : threshold n D W + threshold n D W * W ≤ 2^a * (2^a * 2^j) * 2^a := by
    calc
      _ = threshold n D W * (W+1) := by ring
      _ ≤ _ := Nat.mul_le_mul hT hW
  have hp : 1 ≤ 2^a * (2^a * 2^j) * 2^a := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb : branchBits n a = a+(a+j)+a+1 := by unfold branchBits j; omega
  rw [hb,pow_succ,pow_add,pow_add,pow_add (2:ℕ) a j]
  omega
end Branch.Game
end Spectral

