import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
/-!
# Spectral decisions and branching perturbations
Standalone edition. Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The original development is split into the modules below. For the public
theorems, search for entropy_decode and branching_decode. The approximate
fixed-point solver's runtime and the game strategy results are external.
-/

/-! ## Spectral/Base.lean -/
section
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
end

/-! ## Spectral/Branch.lean -/
section
/-!
# Branching processes on a finite irreducible block

The offspring counts below include only children within this block.
Positive Perron vectors are supplied as explicit witnesses.
-/

noncomputable section
open scoped Matrix
open Finset
namespace Spectral.Branch

variable {I : Type} [Fintype I]

/-- A positive left eigenvector of a given eigenvalue. -/
def LeftPF (A : Matrix I I ℝ) (r : ℝ) : Prop :=
  ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ (∀ j, (∑ i, u i * A i j) = r * u j)

/-- A positive right eigenvector of a given eigenvalue. -/
def RightPF (A : Matrix I I ℝ) (r : ℝ) : Prop :=
  ∃ v : I → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (A *ᵥ v) i = r * v i

/-- The support has no nonempty proper successor-closed subset. -/
def Connected (A : Matrix I I ℝ) : Prop :=
  ∀ S : I → Prop, (∃ i, S i) → (∀ i j, S i → 0 < A i j → S j) → ∀ i, S i

variable {A : Matrix I I ℝ} {r a : ℝ} {v : I → ℝ}

/-- Pairing with a left eigenvector. -/
lemma pair_eig (u : I → ℝ) (hu : ∀ j, (∑ i, u i * A i j) = r * u j)
    (v : I → ℝ) :
    ∑ i, u i * (A *ᵥ v) i = r * ∑ i, u i * v i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, hu]

lemma LeftPF.upper [Nonempty I] (h : LeftPF A r) (hv : ∀ i, 0 < v i)
    (hle : ∀ i, (A *ᵥ v) i ≤ a * v i) :
    r ≤ a ∧ (r = a → ∀ i, (A *ᵥ v) i = a * v i) := by
  obtain ⟨u, hu, eig⟩ := h
  have hp : 0 < ∑ i, u i * v i :=
    sum_pos (fun i _ => mul_pos (hu i) (hv i)) univ_nonempty
  have hrow : ∀ i ∈ univ, u i * (A *ᵥ v) i ≤ a * (u i * v i) := by
    intro i _
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (hle i) (hu i).le
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [← pair_eig u eig, Finset.mul_sum]
    exact sum_le_sum hrow
  · intro he i
    have heq : ∑ i, u i * (A *ᵥ v) i = ∑ i, a * (u i * v i) := by
      rw [pair_eig u eig, he, Finset.mul_sum]
    have hi := (sum_eq_sum_iff_of_le hrow).mp heq i (mem_univ i)
    rw [mul_left_comm a] at hi
    exact mul_left_cancel₀ (hu i).ne' hi

lemma LeftPF.lower [Nonempty I] (h : LeftPF A r) (hv : ∀ i, 0 < v i)
    (hle : ∀ i, a * v i ≤ (A *ᵥ v) i) :
    a ≤ r ∧ (r = a → ∀ i, a * v i = (A *ᵥ v) i) := by
  obtain ⟨u, hu, eig⟩ := h
  have hp : 0 < ∑ i, u i * v i :=
    sum_pos (fun i _ => mul_pos (hu i) (hv i)) univ_nonempty
  have hrow : ∀ i ∈ univ, a * (u i * v i) ≤ u i * (A *ᵥ v) i := by
    intro i _
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (hle i) (hu i).le
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [← pair_eig u eig, Finset.mul_sum]
    exact sum_le_sum hrow
  · intro he i
    have heq : ∑ i, a * (u i * v i) = ∑ i, u i * (A *ᵥ v) i := by
      rw [pair_eig u eig, he, Finset.mul_sum]
    have hi := (sum_eq_sum_iff_of_le hrow).mp heq i (mem_univ i)
    rw [mul_left_comm a] at hi
    exact mul_left_cancel₀ (hu i).ne' hi

/-- Finite support with strictly positive probabilities. Outcomes in a row can
    coincide after discarding children outside the block. -/
structure Law (I : Type) (O : I → Type) [∀ i, Fintype (O i)] where
  prob : ∀ i, O i → ℝ
  count : ∀ i, O i → I → ℕ
  pos : ∀ i o, 0 < prob i o
  total : ∀ i, ∑ o, prob i o = 1

namespace Law
variable {O : I → Type} [∀ i, Fintype (O i)] (b : Law I O)

def mean : Matrix I I ℝ := Matrix.of fun i j => ∑ o, b.prob i o * b.count i o j

def weight (v : I → ℝ) (i : I) (o : O i) : ℝ := ∑ j, (b.count i o j : ℝ) * v j

def Singular : Prop := ∀ i o, ∑ j, b.count i o j = 1

def pert (η : ℝ) (s : ∀ i, O i) : Matrix I I ℝ :=
  Matrix.of fun i j => (1 - η) * b.mean i j + η * (b.count i (s i) j : ℝ)

lemma mean_mul (v : I → ℝ) (i : I) :
    (b.mean *ᵥ v) i = ∑ o, b.prob i o * b.weight v i o := by
  simp only [mean, Matrix.mulVec, dotProduct, Matrix.of_apply, weight, sum_mul, mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

lemma pert_mul (η : ℝ) (s : ∀ i, O i) (v : I → ℝ) (i : I) :
    (b.pert η s *ᵥ v) i = (1-η) * (b.mean *ᵥ v) i + η * b.weight v i (s i) := by
  simp only [pert, Matrix.mulVec, dotProduct, Matrix.of_apply, weight, add_mul, mul_sum,
    sum_add_distrib, mul_assoc]

omit [Fintype I] in
lemma mean_pos_iff (i j : I) : 0 < b.mean i j ↔ ∃ o, 0 < b.count i o j := by
  change 0 < ∑ o, b.prob i o * (b.count i o j : ℝ) ↔ _
  constructor
  · intro h
    obtain ⟨o, _, ho⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨o, Nat.pos_of_ne_zero (fun he => ho (by simp [he]))⟩
  · rintro ⟨o, ho⟩
    exact sum_pos' (fun u _ => mul_nonneg (b.pos i u).le (Nat.cast_nonneg _))
      ⟨o, mem_univ _, mul_pos (b.pos i o) (Nat.cast_pos.mpr ho)⟩


omit [Fintype I] in
lemma pert_support {η : ℝ} (hη : 0 < η) (hη' : η < 1)
    (s : ∀ i, O i) (i j : I) :
    0 < b.pert η s i j ↔ 0 < b.mean i j := by
  change 0 < (1 - η) * b.mean i j + η * (b.count i (s i) j : ℝ) ↔ _
  constructor
  · intro h
    by_contra hnot
    have hzero : b.count i (s i) j = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      hnot ((b.mean_pos_iff i j).mpr ⟨s i, hpos⟩)
    rw [hzero, Nat.cast_zero, mul_zero, add_zero] at h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hη'.le)
      (le_of_not_gt hnot))) h
  · intro h
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hη') h)
      (mul_nonneg hη.le (Nat.cast_nonneg _))

omit [Fintype I] in
lemma mean_nonneg (i j : I) : 0 ≤ b.mean i j :=
  Finset.sum_nonneg (fun o _ => mul_nonneg (b.pos i o).le (Nat.cast_nonneg _))

omit [Fintype I] in
include b in
lemma outcome_exists (i : I) : (univ : Finset (O i)).Nonempty := by
  have hp : ∑ o, b.prob i o ≠ 0 := by rw [b.total]; exact one_ne_zero
  obtain ⟨o, ho, _⟩ := exists_ne_zero_of_sum_ne_zero hp
  exact ⟨o, ho⟩

omit [Fintype I] in
lemma min_average (i : I) (f : O i → ℝ) (o : O i) (h : ∀ u, f o ≤ f u) :
    f o ≤ ∑ u, b.prob i u * f u ∧
      (f o = ∑ u, b.prob i u * f u → ∀ u, f u = f o) := by
  have he : ∑ u, b.prob i u * f o = f o := by
    rw [← sum_mul, b.total, one_mul]
  have hle : ∀ u ∈ univ, b.prob i u * f o ≤ b.prob i u * f u :=
    fun u _ => mul_le_mul_of_nonneg_left (h u) (b.pos i u).le
  exact ⟨he.symm.le.trans (sum_le_sum hle), fun heq u =>
    (mul_left_cancel₀ (b.pos i u).ne' ((sum_eq_sum_iff_of_le hle).mp
      (he.trans heq) u (mem_univ _))).symm⟩

lemma exists_minimizer (v : I → ℝ) :
    ∃ s : ∀ i, O i, ∀ i o, b.weight v i (s i) ≤ b.weight v i o := by
  have h : ∀ i, ∃ o, ∀ u, b.weight v i o ≤ b.weight v i u := by
    intro i
    obtain ⟨o, _, ho⟩ := exists_min_image univ (b.weight v i) (b.outcome_exists i)
    exact ⟨o, fun u => ho u (mem_univ _)⟩
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

lemma weight_const (c : ℝ) (i : I) (o : O i) :
    b.weight (fun _ => c) i o = (↑(∑ j, b.count i o j) : ℝ) * c := by
  simp only [weight, Nat.cast_sum, sum_mul]

/-- If every realized offspring vector preserves the parent's mass, the block
    must be singular. A parent of minimal weight has no heavier successor. -/
theorem mass_preserving_singular [Nonempty I] (hc : Connected b.mean)
    (hv : ∀ i, 0 < v i) (he : ∀ i o, b.weight v i o = v i) :
    b.Singular := by
  obtain ⟨m, _, hmin⟩ := exists_min_image univ v univ_nonempty
  have hconst : ∀ i, v i = v m := by
    apply hc (fun i => v i = v m) ⟨m, rfl⟩
    intro i j hi hij
    obtain ⟨o, ho⟩ := (b.mean_pos_iff i j).mp hij
    have hone : (1 : ℝ) ≤ b.count i o j := by exact_mod_cast (show 1 ≤ b.count i o j from ho)
    have hle : v j ≤ b.weight v i o := by
      apply le_trans (le_mul_of_one_le_left (hv j).le hone)
      exact single_le_sum (f := fun t => (b.count i o t : ℝ) * v t)
        (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hv t).le) (mem_univ _)
    exact le_antisymm (hle.trans ((he i o).trans hi).le) (hmin j (mem_univ _))
  intro i o
  have heq := he i o
  have hveq : v = fun _ => v m := funext hconst
  rw [hveq, weight_const] at heq
  have hcast : (↑(∑ j, b.count i o j) : ℝ) = 1 :=
    mul_right_cancel₀ (hv m).ne' (heq.trans (one_mul _).symm)
  exact_mod_cast hcast


variable [Nonempty I] {η r' : ℝ}

/-- The minimizing choice never increases the original eigenvalue. In the
    critical case equality forces all offspring weights to equal the mean. -/
theorem minimizing_perturbation (hc : Connected b.mean)
    (hv : ∀ i, 0 < v i) (he : ∀ i, (b.mean *ᵥ v) i = r * v i)
    (hη : 0 < η) (s : ∀ i, O i) (hs : ∀ i o, b.weight v i (s i) ≤ b.weight v i o)
    (hp : LeftPF (b.pert η s) r') :
    r' ≤ r ∧ (r = 1 → r' = r → b.Singular) := by
  have hmin (i : I) : b.weight v i (s i) ≤ r * v i := by
    rw [← he i, b.mean_mul]
    exact (b.min_average i (b.weight v i) (s i) (hs i)).1
  have hle (i : I) : (b.pert η s *ᵥ v) i ≤ r * v i := by
    rw [b.pert_mul, he i]
    linarith only [mul_le_mul_of_nonneg_left (hmin i) hη.le]
  obtain ⟨hupper, heq⟩ := hp.upper hv hle
  refine ⟨hupper, ?_⟩
  intro hr hr'
  apply b.mass_preserving_singular hc hv
  intro i o
  have hsel : b.weight v i (s i) = r * v i := by
    have hi := heq hr' i
    rw [b.pert_mul, he i] at hi
    exact mul_left_cancel₀ hη.ne' (by linarith only [hi] :
      η * b.weight v i (s i) = η * (r * v i))
  have hsel' := hsel.trans (he i).symm
  rw [b.mean_mul] at hsel'
  rw [(b.min_average i (b.weight v i) (s i) (hs i)).2 hsel' o, hsel, hr, one_mul]

/-- Every selection preserves the radius of a singular irreducible component. -/
theorem singular_perturbation (hsing : b.Singular) (s : ∀ i, O i)
    (hp : LeftPF (b.pert η s) r') : r' = 1 := by
  have hone (i : I) (o : O i) : b.weight (fun _ => 1) i o = 1 := by
    rw [b.weight_const, hsing i o, Nat.cast_one, one_mul]
  have heq (i : I) :
      (b.pert η s *ᵥ (fun _ => 1)) i = (1 : ℝ) * (fun _ : I => (1 : ℝ)) i := by
    rw [b.pert_mul, b.mean_mul]
    simp only [hone, mul_one, b.total, sub_add_cancel]
  have hv : ∀ _ : I, (0 : ℝ) < 1 := fun _ => zero_lt_one
  exact le_antisymm (hp.upper (v := fun _ => 1) (a := 1) hv (fun i => (heq i).le)).1
    (hp.lower (v := fun _ => 1) (a := 1) hv (fun i => (heq i).ge)).1

/-- Supercriticality is stable at the scale prescribed by the spectral gap. -/
theorem supercritical_perturbation (hr : RightPF b.mean r)
    (hη : 0 < η) (hsmall : η ≤ 1/2) (hgap : 1 + 4*η < r)
    (s : ∀ i, O i) (hp : LeftPF (b.pert η s) r') :
    1 < r' := by
  obtain ⟨v, hv, he⟩ := hr
  have hle (i : I) : ((1-η)*r) * v i ≤ (b.pert η s *ᵥ v) i := by
    rw [b.pert_mul, he, mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg hη.le
      (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j).le))
  have h1 : 1 < (1-η) * (1+4*η) := by
    nlinarith only [hη, mul_le_mul_of_nonneg_left hsmall hη.le]
  exact (h1.trans (mul_lt_mul_of_pos_left hgap (by linarith only [hsmall]))).trans_le
    (hp.lower hv hle).1

/-- Perturbation lemma for one connected component. The values r and ρ(s)
    are supplied with right and left Perron witnesses, respectively. The
    spectral separation hypothesis is needed only for supercritical inputs. -/
theorem perturbation_iff (hc : Connected b.mean) (hr : RightPF b.mean r)
    (hη : 0 < η) (hsmall : η ≤ 1/2) (hgap : 1 < r → 1 + 4*η < r)
    (ρ : (∀ i, O i) → ℝ) (hp : ∀ s, LeftPF (b.pert η s) (ρ s)) :
    (∃ s, ρ s < 1) ↔ r ≤ 1 ∧ ¬ b.Singular := by
  constructor
  · rintro ⟨s, hs⟩
    constructor
    · exact le_of_not_gt fun h =>
        (not_lt_of_ge (b.supercritical_perturbation hr hη hsmall (hgap h) s (hp s)).le) hs
    · exact fun h => hs.ne (b.singular_perturbation h s (hp s))
  · rintro ⟨hle, hns⟩
    obtain ⟨v, hv, he⟩ := hr
    obtain ⟨s, hs⟩ := b.exists_minimizer v
    obtain ⟨hupper, heq⟩ := b.minimizing_perturbation hc hv he hη s hs (hp s)
    refine ⟨s, lt_of_le_of_ne (hupper.trans hle) ?_⟩
    intro hu
    have h1 := le_antisymm hle (hu ▸ hupper : 1 ≤ r)
    exact hns (heq h1 (hu.trans h1.symm))


end Law

section Union
variable {T : Type} (p : T → ℝ)

/-- Sharp linear upper bound for a union of independent events.
    With all probabilities positive, equality requires at most one event. -/
lemma union_upper (hp : ∀ t, 0 < p t) (hp' : ∀ t, p t ≤ 1) (S : Finset T) :
    1 - ∏ t ∈ S, (1 - p t) ≤ ∑ t ∈ S, p t ∧
    (1 - ∏ t ∈ S, (1 - p t) = ∑ t ∈ S, p t → S.card ≤ 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha]
    have hprod : 0 ≤ 1 - ∏ t ∈ S, (1 - p t) :=
      sub_nonneg.mpr (prod_le_one₀ (fun i _ => sub_nonneg.mpr (hp' i))
        (fun i _ => sub_le_self _ (hp i).le))
    constructor
    · linarith only [ih.1, mul_nonneg (hp a).le hprod]
    · intro he
      by_cases h : S.Nonempty
      · have hsum := sum_pos (s := S) (fun i _ => hp i) h
        have hpos : 0 < 1 - ∏ t ∈ S, (1 - p t) := by
          by_contra hn
          have heq := le_antisymm (le_of_not_gt hn) hprod
          have hz := congrArg (fun x : ℝ => p a * x) heq
          linarith only [he, hsum, hz, heq]
        linarith only [ih.1, he, mul_pos (hp a) hpos]
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp

/-- A quadratic remainder bound, used in place of differentiating at zero. -/
lemma union_lower (hp : ∀ t, 0 < p t) (hp' : ∀ t, p t ≤ 1) (S : Finset T) :
    (1 - ∑ t ∈ S, p t) * (∑ t ∈ S, p t) ≤ 1 - ∏ t ∈ S, (1 - p t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hs := sum_nonneg (s := S) (fun i _ => (hp i).le)
    have hu := (union_upper p hp hp' S).1
    linarith only [ih, mul_le_mul_of_nonneg_left hu (hp a).le, sq_nonneg (p a),
      mul_nonneg (hp a).le hs]
end Union

namespace Law
variable {O : I → Type} [∀ i, Fintype (O i)] (b : Law I O)

/-- Survival given one outcome. -/
def trial (z : I → ℝ) (i : I) (o : O i) : ℝ :=
  1 - ∏ j, (1 - z j) ^ b.count i o j

/-- The one-step survival operator. -/
def H (z : I → ℝ) (i : I) : ℝ := ∑ o, b.prob i o * b.trial z i o

lemma trial_bounds {z : I → ℝ} (hz : ∀ i, 0 < z i) (hz' : ∀ i, z i ≤ 1)
    (i : I) (o : O i) :
    (1 - b.weight z i o) * b.weight z i o ≤ b.trial z i o ∧
    b.trial z i o ≤ b.weight z i o ∧
    (b.trial z i o = b.weight z i o → ∑ j, b.count i o j ≤ 1) := by
  let p : ((j : I) × Fin (b.count i o j)) → ℝ := fun c => z c.1
  have hl := union_lower p (fun c => hz c.1) (fun c => hz' c.1) univ
  have hu := union_upper p (fun c => hz c.1) (fun c => hz' c.1) univ
  simp only [p, Fintype.prod_sigma, Fintype.sum_sigma, card_univ, Fintype.card_sigma,
    sum_const, prod_const, Fintype.card_fin, nsmul_eq_mul] at hl hu
  exact ⟨hl, hu⟩

lemma trial_mem {z : I → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (i : I) (o : O i) :
    0 ≤ b.trial z i o ∧ b.trial z i o ≤ 1 := by
  have hn (j : I) (_ : j ∈ univ) : 0 ≤ (1-z j) ^ b.count i o j :=
    pow_nonneg (sub_nonneg.mpr (hz j).2) _
  refine ⟨sub_nonneg.mpr (prod_le_one₀ hn ?_), sub_le_self _ (prod_nonneg hn)⟩
  exact fun j _ => pow_le_one₀ (sub_nonneg.mpr (hz j).2) (sub_le_self _ (hz j).1)


lemma H_mem {z : I → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (i : I) :
    0 ≤ b.H z i ∧ b.H z i ≤ 1 := by
  refine ⟨sum_nonneg (fun o _ => mul_nonneg (b.pos i o).le (b.trial_mem hz i o).1),
    le_trans ?_ (b.total i).le⟩
  exact sum_le_sum fun o _ => mul_le_of_le_one_right (b.pos i o).le (b.trial_mem hz i o).2

lemma H_mono {z w : I → ℝ} (h : ∀ i, z i ≤ w i) (hw : ∀ i, w i ≤ 1)
    (i : I) : b.H z i ≤ b.H w i := by
  apply sum_le_sum
  intro o _
  apply mul_le_mul_of_nonneg_left _ (b.pos i o).le
  apply sub_le_sub_left
  exact prod_le_prod₀ (fun j _ => pow_nonneg (sub_nonneg.mpr (hw j)) _)
    (fun j _ => pow_le_pow_left₀ (sub_nonneg.mpr (hw j)) (sub_le_sub_left (h j) _) _)

/-- Nonnegative lower solutions in the unit cube. -/
def Post (z : I → ℝ) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∀ i, z i ≤ b.H z i

def levels (i : I) : Set ℝ := {a | ∃ z, b.Post z ∧ z i = a}

/-- Algebraic survival vector, constructed as the greatest fixed point. -/
def survival (i : I) : ℝ := sSup (b.levels i)

lemma zero_post : b.Post (fun _ => 0) := by
  have h : ∀ _ : I, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  exact ⟨h, fun i => (b.H_mem (z := fun _ => 0) h i).1⟩

lemma le_survival {z : I → ℝ} (h : b.Post z) (i : I) : z i ≤ b.survival i := by
  apply le_csSup _ (show z i ∈ b.levels i from ⟨z, h, rfl⟩)
  refine ⟨1, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hw.1 i).2

lemma survival_mem (i : I) : 0 ≤ b.survival i ∧ b.survival i ≤ 1 := by
  refine ⟨b.le_survival b.zero_post i, csSup_le (s := b.levels i)
    ⟨0, (fun _ => 0), b.zero_post, rfl⟩ ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hw.1 i).2

lemma survival_post : b.Post b.survival := by
  refine ⟨b.survival_mem, fun i => csSup_le (s := b.levels i)
    ⟨0, (fun _ => 0), b.zero_post, rfl⟩ ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hw.2 i).trans (b.H_mono (b.le_survival hw) (fun j => (b.survival_mem j).2) i)

theorem survival_fixed (i : I) : b.survival i = b.H b.survival i := by
  apply le_antisymm (b.survival_post.2 i)
  have h := b.H_mem b.survival_mem
  exact b.le_survival ⟨h, b.H_mono b.survival_post.2 (fun j => (h j).2)⟩ i

/-- Positivity of survival propagates against the arrows of the support. -/
lemma survival_parent {i j : I} (hij : 0 < b.mean i j) (h : 0 < b.survival j) :
    0 < b.survival i := by
  classical
  obtain ⟨o, ho⟩ := (b.mean_pos_iff i j).mp hij
  rw [b.survival_fixed i]
  apply sum_pos' (fun u _ => mul_nonneg (b.pos i u).le (b.trial_mem b.survival_mem i u).1)
  refine ⟨o, mem_univ _, mul_pos (b.pos i o) (sub_pos.mpr ?_)⟩
  let f := fun k => (1-b.survival k) ^ b.count i o k
  have hn (k : I) (_ : k ∈ univ.erase j) : 0 ≤ f k :=
    pow_nonneg (sub_nonneg.mpr (b.survival_mem k).2) _
  have hle : ∏ k ∈ univ.erase j, f k ≤ 1 :=
    prod_le_one₀ hn (fun k _ => pow_le_one₀ (sub_nonneg.mpr (b.survival_mem k).2)
      (sub_le_self _ (b.survival_mem k).1))
  have hlt : f j < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr (b.survival_mem j).2) (sub_lt_self _ h) ho.ne'
  rw [← mul_prod_erase univ f (mem_univ j)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right
    (pow_nonneg (sub_nonneg.mpr (b.survival_mem j).2) _) hle) hlt


lemma singular_survival (hs : b.Singular) (i : I) : b.survival i = 1 := by
  apply le_antisymm (b.survival_mem i).2
  apply b.le_survival (z := fun _ => 1)
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro j
  have ht (o : O j) : b.trial (fun _ => 1) j o = 1 := by
    unfold trial
    simp only [sub_self, Finset.prod_pow_eq_pow_sum, hs j o, pow_one, sub_zero]
  simp only [H, ht, mul_one, b.total, le_refl]

lemma scale_weight (t : ℝ) (v : I → ℝ) (i : I) (o : O i) :
    b.weight (fun j => t * v j) i o = t * b.weight v i o := by
  simp only [weight, mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- A supercritical block admits a strictly positive lower solution of H.
    The explicit scale works simultaneously for all types and all outcomes. -/
lemma supercritical_post (hr : RightPF b.mean r) (hr' : 1 < r) :
    ∃ z, b.Post z ∧ ∀ i, 0 < z i := by
  obtain ⟨v, hv, he⟩ := hr
  obtain ⟨B, hb⟩ := (Set.finite_range v).bddAbove
  let w : ((i : I) × O i) → ℝ := fun a => b.weight v a.1 a.2
  obtain ⟨C, hc⟩ := (Set.finite_range w).bddAbove
  let d := max 1 (max B C)
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr0 : 0 < r := zero_lt_one.trans hr'
  let t := (1 - 1/r) / d
  have ht : 0 < t := div_pos (sub_pos.mpr ((div_lt_one hr0).mpr hr')) hd
  have htd : t * d = 1 - 1/r := div_mul_cancel₀ _ hd.ne'
  let z := fun j => t * v j
  have hz (i : I) : 0 < z i := mul_pos ht (hv i)
  have hz' (i : I) : z i ≤ 1 := by
    have hvi : v i ≤ d := le_trans (hb (Set.mem_range_self i))
      ((le_max_left B C).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hvi ht.le).trans
      (htd.le.trans (sub_le_self _ (one_div_pos.mpr hr0).le))
  refine ⟨z, ⟨fun i => ⟨(hz i).le, hz' i⟩, ?_⟩, hz⟩
  intro i
  have hbound (o : O i) : (1/r) * b.weight z i o ≤ b.trial z i o := by
    have hw : b.weight v i o ≤ d := le_trans (hc (Set.mem_range_self (f := w) ⟨i,o⟩))
      ((le_max_right B C).trans (le_max_right _ _))
    have hw' : b.weight z i o ≤ 1 - 1/r := by
      change b.weight (fun j => t * v j) i o ≤ _
      rw [b.scale_weight]
      exact (mul_le_mul_of_nonneg_left hw ht.le).trans htd.le
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (b.trial_bounds hz hz' i o).1
    · linarith only [hw']
    · exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hz j).le
  calc
    z i = (1/r) * (t * (b.mean *ᵥ v) i) := by
      rw [he i, mul_left_comm (1/r), ← mul_assoc (1/r), one_div_mul_cancel hr0.ne', one_mul]
    _ = ∑ o, b.prob i o * ((1/r) * b.weight z i o) := by
      rw [b.mean_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun o _ => ?_
      dsimp only [z]
      rw [b.scale_weight]
      ring
    _ ≤ b.H z i := sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (hbound o) (b.pos i o).le


/-- In the absence of supercritical growth, any positive survival fixed point
    forces equality in all union bounds and hence singularity. -/
lemma singular_of_positive [Nonempty I] (hpf : LeftPF b.mean r) (hr : r ≤ 1)
    (hz : ∀ i, 0 < b.survival i) : b.Singular := by
  let z := b.survival
  have hz' (i : I) : z i ≤ 1 := (b.survival_mem i).2
  have hrow (i : I) (o : O i) (_ : o ∈ univ) :
      b.prob i o * b.trial z i o ≤ b.prob i o * b.weight z i o :=
    mul_le_mul_of_nonneg_left (b.trial_bounds hz hz' i o).2.1 (b.pos i o).le
  have hle (i : I) : 1 * z i ≤ (b.mean *ᵥ z) i := by
    rw [one_mul, b.mean_mul]
    exact (b.survival_fixed i).le.trans (sum_le_sum (hrow i))
  obtain ⟨hge, heq⟩ := hpf.lower hz hle
  have hr1 := le_antisymm hr hge
  have hcnt (i : I) (o : O i) : ∑ j, b.count i o j ≤ 1 := by
    have hs : b.H z i = ∑ u, b.prob i u * b.weight z i u := by
      rw [← b.mean_mul, ← heq hr1 i, one_mul]
      exact (b.survival_fixed i).symm
    have ht := (sum_eq_sum_iff_of_le (hrow i)).mp hs o (mem_univ _)
    exact (b.trial_bounds hz hz' i o).2.2 (mul_left_cancel₀ (b.pos i o).ne' ht)
  have hn (i : I) (o : O i) (_ : o ∈ univ) :
      b.prob i o * b.weight (fun _ => 1) i o ≤ b.prob i o := by
    rw [b.weight_const, mul_one]
    exact mul_le_of_le_one_right (b.pos i o).le (Nat.cast_le_one.mpr (hcnt i o))
  have hupper (i : I) : (b.mean *ᵥ (fun _ => 1)) i ≤ (1 : ℝ) * 1 := by
    rw [b.mean_mul, one_mul]
    exact (sum_le_sum (hn i)).trans (b.total i).le
  have hfull := (hpf.upper (v := fun _ => 1) (a := 1) (fun _ => zero_lt_one) hupper).2 hr1
  intro i o
  have hmass : ∑ u, b.prob i u * b.weight (fun _ => 1) i u = ∑ u, b.prob i u := by
    rw [← b.mean_mul, hfull i, b.total i, one_mul]
  have ht := (sum_eq_sum_iff_of_le (hn i)).mp hmass o (mem_univ _)
  rw [b.weight_const, mul_one] at ht
  have hsame := mul_left_cancel₀ (b.pos i o).ne' (ht.trans (mul_one (b.prob i o)).symm)
  exact_mod_cast hsame


/-- Single-block extinction criterion for the greatest survival fixed point.
    The quantified type i is any starting type in the block. -/
theorem survival_pos_iff (hc : Connected b.mean)
    (hl : LeftPF b.mean r) (hr : RightPF b.mean r) (i : I) :
    0 < b.survival i ↔ 1 < r ∨ b.Singular := by
  have : Nonempty I := ⟨i⟩
  constructor
  · intro hi
    by_cases hr' : 1 < r
    · exact Or.inl hr'
    right
    apply b.singular_of_positive hl (le_of_not_gt hr')
    intro j
    by_contra hj
    have hclosed : ∀ u v, ¬ 0 < b.survival u → 0 < b.mean u v → ¬ 0 < b.survival v :=
      fun _ _ hu huv hv => hu (b.survival_parent huv hv)
    exact hc (fun u => ¬ 0 < b.survival u) ⟨j, hj⟩ hclosed i hi
  · rintro (h | hs)
    · obtain ⟨z, hp, hz⟩ := b.supercritical_post hr h
      exact lt_of_lt_of_le (hz i) (b.le_survival hp i)
    · rw [b.singular_survival hs i]
      exact zero_lt_one

/-- Combining the algebraic branching criterion and the perturbation lemma.
    Covers an arbitrary connected component, including a single type with
    no internal children. -/
theorem extinction_iff_selection (hc : Connected b.mean)
    (hl : LeftPF b.mean r) (hr : RightPF b.mean r)
    {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/2) (hgap : 1 < r → 1 + 4*η < r)
    (ρ : (∀ i, O i) → ℝ) (hp : ∀ s, LeftPF (b.pert η s) (ρ s))
    (i : I) : b.survival i = 0 ↔ ∃ s, ρ s < 1 := by
  have : Nonempty I := ⟨i⟩
  rw [b.perturbation_iff hc hr hη hsmall hgap ρ hp]
  have hz : b.survival i = 0 ↔ ¬ 0 < b.survival i :=
    ⟨fun h h' => h'.ne h.symm, fun h => le_antisymm (le_of_not_gt h) (b.survival_mem i).1⟩
  rw [hz, b.survival_pos_iff hc hl hr i, not_or, not_lt]

end Law
end Spectral.Branch
end
end

/-! ## Spectral/Gap.lean -/
section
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
end

/-! ## Spectral/Bounds.lean -/
section
/-!
Natural-log numerical bounds for the spectral threshold reduction.
The arithmetic is over the reals except for the size and scale parameters.
-/

namespace Spectral

def scaleK (n s U : ℕ) : ℕ := 8 * n.factorial * (s + U + 1) ^ n

noncomputable def rate (s K : ℕ) : ℝ := (s : ℝ) - 2 / (K : ℝ)

noncomputable def tol (s K : ℕ) : ℝ := 1 / (4 * (K : ℝ) * (s + 1))

noncomputable def cutoff (n s U K : ℕ) : ℝ :=
  1 + Real.log (2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n)

/-- The complete numerical interface for the log formulation. -/
structure NumericalBounds (n s U K : ℕ) : Prop where
  K_ge : 8 ≤ K
  Ks_gt : 3 < K * s
  rate_pos : 0 < rate s K
  tol_pos : 0 < tol s K
  tol_le_one : tol s K ≤ 1
  exp_tol_le : Real.exp (tol s K) ≤ 2
  rate_mul_exp_lt : rate s K * Real.exp (tol s K) < (s : ℝ)
  exp_div_rate_le : Real.exp (tol s K) / rate s K ≤ (K : ℝ) / ((K : ℝ) * s - 3)
  exp_div_rate_le' : Real.exp (tol s K) / rate s K ≤ 1 / ((s : ℝ) - 3 * (1 / (K : ℝ)))
  recip : 1 / (K : ℝ) = 1 / (8 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n)
  cutoff_pos : 0 < cutoff n s U K
  bound_lt_exp_cutoff :
    2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n < Real.exp (cutoff n s U K)
  low_lt_exp_cutoff :
    2 * ((n.factorial : ℝ) * ((s : ℝ) + U + 1)^n) * (K : ℝ)^n < Real.exp (cutoff n s U K)

lemma scaleK_ge (n s U : ℕ) : 8 ≤ scaleK n s U := by
  exact (Nat.le_mul_of_pos_right 8 (Nat.factorial_pos n)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))

lemma scaleK_cast (n s U : ℕ) :
    (scaleK n s U : ℝ) = 8 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n := by
  simp [scaleK]

lemma one_le_cutoff_argument (n s U K : ℕ) (hK : 1 ≤ K) :
    1 ≤ 2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hf)
      (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))) (one_le_pow₀ hk)

lemma cutoff_pos (n s U K : ℕ) (hK : 1 ≤ K) : 0 < cutoff n s U K := by
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg (one_le_cutoff_argument n s U K hK))

lemma bound_lt_exp_cutoff (n s U K : ℕ) (hK : 1 ≤ K) :
    2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n < Real.exp (cutoff n s U K) := by
  exact (Real.log_lt_iff_lt_exp (zero_lt_one.trans_le
    (one_le_cutoff_argument n s U K hK))).mp (lt_add_of_pos_left _ zero_lt_one)

/-- Both factors used by the decision test have enough slack. We use
    exp(t) ≤ 1 + 2t and 2ts < 1/K with t = tol s K. -/
theorem numerical_bounds (n s U K : ℕ) (hs : 1 ≤ s) (heq : K = scaleK n s U) :
    NumericalBounds n s U K := by
  have hK : 8 ≤ K := heq.symm ▸ scaleK_ge n s U
  have hK1 : 1 ≤ K := by omega
  have hKs : 3 < K * s := lt_of_lt_of_le (by omega : 3 < K)
    (Nat.le_mul_of_pos_right _ hs)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hk : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < K := by positivity
  have hksp : (0 : ℝ) < (K : ℝ) * s - 3 := sub_pos.mpr (by exact_mod_cast hKs)
  let a : ℝ := 1 / (K : ℝ)
  have ha : 0 < a := one_div_pos.mpr hk0
  have ha' : a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hk
  have hr : rate s K = (s : ℝ) - 2 * a := by dsimp [rate, a]; ring
  have hrp : 0 < rate s K := by linarith only [hs', hr, ha']
  have hrle : rate s K ≤ (s : ℝ) := by linarith only [hr, ha]
  have hgap : 0 < (s : ℝ) - 3 * a := by linarith only [hs', ha']
  have ht : 0 < tol s K := by unfold tol; positivity
  have ht' : 2 * tol s K * s < a := by
    dsimp [tol, a]
    field_simp
    linarith only [hs']
  have hsmall : 2 * tol s K ≤ 1 := by
    have hmul := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * tol s K) hs'
    linarith only [ht', ha', hmul]
  have ht1 : tol s K ≤ 1 := by linarith only [hsmall]
  have hupper : Real.exp (tol s K) ≤ 1 + 2 * tol s K := by
    have h := Real.abs_exp_sub_one_le (show |tol s K| ≤ 1 by rw [abs_of_pos ht]; exact ht1)
    rw [abs_of_pos ht] at h
    linarith only [(le_abs_self _).trans h]
  have hkey (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ (s : ℝ)) :
      Real.exp (tol s K) * z < z + a := by
    refine (mul_le_mul_of_nonneg_right hupper hz).trans_lt ?_
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * tol s K)
    linarith only [hmul, ht']
  have hhigh : rate s K * Real.exp (tol s K) < (s : ℝ) := by
    rw [mul_comm]
    linarith only [hkey _ hrp.le hrle, hr, ha]
  have hlow : Real.exp (tol s K) / rate s K ≤ 1 / ((s : ℝ) - 3 * a) := by
    apply (div_le_div_iff₀ hrp hgap).mpr
    have hle : (s : ℝ) - 3 * a ≤ s := sub_le_self _ (by positivity)
    linarith only [hkey _ hgap.le hle, hr]
  have hrho : 1 / ((s : ℝ) - 3 * a) = (K : ℝ) / ((K : ℝ) * s - 3) := by
    apply (div_eq_div_iff hgap.ne' hksp.ne').mpr
    dsimp [a]
    field_simp
  have hcap := bound_lt_exp_cutoff n s U K hK1
  refine ⟨hK, hKs, hrp, ht, ht1, by linarith only [hupper, hsmall], hhigh,
    hlow.trans_eq hrho, hlow, ?_, cutoff_pos n s U K hK1, hcap, ?_⟩
  · rw [heq, scaleK_cast]
  · rwa [← mul_assoc]

theorem scale_bounds (n s U : ℕ) (hs : 1 ≤ s) :
    NumericalBounds n s U (scaleK n s U) :=
  numerical_bounds n s U _ hs rfl

/-- If s + U + 1 fits the binary bound 2^b, the scale has at most
    3 + n² + bn plus one bits. -/
lemma scaleK_le_pow (n s U b : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    scaleK n s U ≤ 2 ^ (3 + n * n + b * n) := by
  have hf : n.factorial ≤ (2 ^ n) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  calc
    _ ≤ 8 * (2 ^ n) ^ n * (2 ^ b) ^ n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (Nat.pow_le_pow_left hb n)
    _ = _ := by rw [pow_add, pow_add, pow_mul, pow_mul]; rfl

/-- A purely polynomial upper bound for the cutoff, independent of any
    numerical evaluation of the logarithm or exponential. -/
lemma cutoff_le_poly (n s U b : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    cutoff n s U (scaleK n s U) ≤ 1 + (((3 + n * n + b * n) * (n + 1) : ℕ) : ℝ) := by
  let K := scaleK n s U
  let a := 3 + n * n + b * n
  have hK : 1 ≤ K := le_trans (by norm_num : 1 ≤ 8) (scaleK_ge n s U)
  have hK2 : (K : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast scaleK_le_pow n s U b hb
  have hfirst : 2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n ≤ (K : ℝ) := by
    rw [show (K : ℝ) = _ from scaleK_cast n s U]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  unfold cutoff
  refine add_le_add_right ?_ _
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le
    (one_le_cutoff_argument n s U K hK))).mpr
  calc
    _ ≤ (K : ℝ) * (K : ℝ)^n := mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = (K : ℝ)^(n + 1) := (pow_succ' _ _).symm
    _ ≤ ((2 : ℝ)^a)^(n + 1) := pow_le_pow_left₀ (by positivity) hK2 _
    _ = (2 : ℝ)^(a * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ (Real.exp 1)^(a * (n + 1)) := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

/-- A dyadic tolerance of polynomial precision suffices before rescaling. -/
lemma dyadic_le_tol (n s U b : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    1 / (2 : ℝ)^(2 + (3 + n * n + b * n) + b) ≤ tol s (scaleK n s U) := by
  have hK : 0 < (scaleK n s U : ℝ) :=
    Nat.cast_pos.mpr ((by norm_num : 0 < 8).trans_le (scaleK_ge n s U))
  have hK2 : (scaleK n s U : ℝ) ≤ (2 : ℝ)^(3 + n * n + b * n) := by
    exact_mod_cast scaleK_le_pow n s U b hb
  have hs2 : (s : ℝ) + 1 ≤ (2 : ℝ)^b := by
    exact_mod_cast (show s + 1 ≤ 2 ^ b by omega)
  unfold tol
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_add, pow_add, show (2 : ℝ)^2 = 4 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hK2 (by positivity)) hs2
    (by positivity) (by positivity)

end Spectral
end

/-! ## Spectral/Inverse.lean -/
section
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
end

/-! ## Spectral/LogMap.lean -/
section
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
end
end

/-! ## Spectral/Perron.lean -/
section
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
end
end

/-! ## Spectral/Reach.lean -/
section
noncomputable section
open Matrix Finset
open scoped Classical
namespace Spectral
variable {I : Type}

/-- Any nonempty set of starting states is allowed. -/
inductive Seen (A : Set I) (M : Matrix I I ℝ) : I → Prop
  | initial {i} : i ∈ A → Seen A M i
  | next {i j} : Seen A M i → 0 < M i j → Seen A M j

variable {A : Set I} {M : Matrix I I ℝ}

def onSeen (A : Set I) (M : Matrix I I ℝ) : Matrix (Subtype (Seen A M)) (Subtype (Seen A M)) ℝ :=
  M.submatrix Subtype.val Subtype.val

variable [Fintype I]

def Below (A : Set I) (s : ℝ) (M : Matrix I I ℝ) : Prop := rad (onSeen A M) < s

lemma seen_mul (hM : NN M) (x : I → ℝ) (i : Subtype (Seen A M)) :
    (onSeen A M *ᵥ (fun j => x j.val)) i = (M *ᵥ x) i.val := by
  have hz : ∑ j : { j // ¬ Seen A M j }, M i.val j.val * x j.val = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hu : M i.val j.val ≤ 0 := le_of_not_gt (fun h => j.property (.next i.property h))
    rw [le_antisymm hu (hM i.val j.val),zero_mul]
  have hh := Fintype.sum_subtype_add_sum_subtype (Seen A M) (fun j => M i.val j * x j)
  rw [hz,add_zero] at hh
  exact hh

/-- No simple-path selection is necessary. Each crossed layer needs a new vertex. -/
lemma seen_bound {b d : ℝ} {y : I → ℝ} (hd : 0 ≤ d)
    (base : ∀ i ∈ A, y i ≤ b) (step : ∀ u v, 0 < M u v → y v ≤ y u + d)
    {j} (hj : Seen A M j) :
    y j ≤ b + (Fintype.card I : ℝ) * d := by
  by_contra! hj'
  have cross (t : ℝ) (ht : b ≤ t) {v} (hv : Seen A M v) (hy : t < y v) :
      ∃ i, t < y i ∧ y i ≤ t+d := by
    induction hv with
    | initial hi => exact False.elim (hy.not_ge ((base _ hi).trans ht))
    | @next u v _ huv ih =>
      by_cases h : t < y u
      · exact ih h
      · exact ⟨v,hy,(step u v huv).trans (add_le_add_left (le_of_not_gt h) d)⟩
  have layers (k : Fin (Fintype.card I + 1)) :
      ∃ i, b + (k.val : ℝ)*d < y i ∧ y i ≤ b + (k.val : ℝ)*d + d :=
    cross _ (le_add_of_nonneg_right (by positivity)) hj
      (lt_of_le_of_lt (add_le_add_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hd) _) hj')
  choose f hf hg using layers
  have hneq (k l : Fin (Fintype.card I + 1)) (h : k < l) : f k ≠ f l := by
    have hkl : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show k.val + 1 ≤ l.val from h)
    intro he
    have hu := hg k
    rw [he] at hu
    nlinarith [hf l, mul_le_mul_of_nonneg_right hkl hd]
  have hi : Function.Injective f := by
    intro k l he
    exact le_antisymm (le_of_not_gt fun h => hneq _ _ h he.symm) (le_of_not_gt fun h => hneq _ _ h he)
  have h := Fintype.card_le_of_injective f hi
  simp at h

end Spectral
end
end

/-! ## Spectral/Rows.lean -/
section
/-!
# Static policy quantifiers and pointwise matrix witnesses

A policy is a dependent function, choosing one action separately in each row.
For rectangular entropy games we use two independently chosen matrices.
For turn-based games an outcome selector acts after the two policies are fixed.
The predicate on a legal matrix may depend on the start state, as with a
spectral test on the submatrix reachable from that state.
-/

noncomputable section
namespace Spectral
open Matrix Finset

/-- The interface shared by both games. Finiteness concerns the set of legal
matrices. No enumeration of that set is involved in the definition of F. -/
structure RowTest (I : Type) [Fintype I] where
  F : (I → ℝ) → I → ℝ
  Legal : Matrix I I ℝ → Prop
  Wins : (Matrix I I ℝ → Prop) → Prop
  mono : Monotone F
  hom : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c • F x
  finite : Set.Finite {M | Legal M}
  nn : ∀ M, Legal M → NN M
  low : ∀ good, Wins good → ∀ x, ∃ M, Legal M ∧ good M ∧ F x ≤ M *ᵥ x
  high : ∀ good, ¬Wins good → ∀ x, ∃ M, Legal M ∧ ¬good M ∧ M *ᵥ x ≤ F x

/-- A finite nonempty menu of moves, with actions indexed by their type. -/
structure Menu where
  Obj : Type
  [fin : Fintype Obj]
  [ne : Nonempty Obj]

attribute [instance] Menu.fin Menu.ne

namespace Menu
variable (A : Menu)

private theorem hasLo (f : A.Obj → ℝ) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨a, _, h⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨a, fun b ↦ h b (mem_univ b)⟩

private theorem hasHi (f : A.Obj → ℝ) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨a, _, h⟩ := univ.exists_max_image f univ_nonempty
  exact ⟨a, fun b ↦ h b (mem_univ b)⟩

def argLo (f : A.Obj → ℝ) := Classical.choose (A.hasLo f)
def argHi (f : A.Obj → ℝ) := Classical.choose (A.hasHi f)
def lo (f : A.Obj → ℝ) := f (A.argLo f)
def hi (f : A.Obj → ℝ) := f (A.argHi f)

lemma lo_le (f : A.Obj → ℝ) (a : A.Obj) : A.lo f ≤ f a :=
  Classical.choose_spec (A.hasLo f) a

lemma le_hi (f : A.Obj → ℝ) (a : A.Obj) : f a ≤ A.hi f :=
  Classical.choose_spec (A.hasHi f) a

lemma lo_mono {f g : A.Obj → ℝ} (h : ∀ a, f a ≤ g a) : A.lo f ≤ A.lo g :=
  (A.lo_le f _).trans (h (A.argLo g))

lemma hi_mono {f g : A.Obj → ℝ} (h : ∀ a, f a ≤ g a) : A.hi f ≤ A.hi g :=
  (h (A.argHi f)).trans (A.le_hi g _)

lemma lo_mul (c : ℝ) (hc : 0 < c) (f : A.Obj → ℝ) :
    A.lo (fun a ↦ c * f a) = c * A.lo f := by
  apply le_antisymm
  · exact A.lo_le (fun a ↦ c * f a) (A.argLo f)
  · exact mul_le_mul_of_nonneg_left (A.lo_le f (A.argLo (fun a ↦ c * f a))) hc.le

lemma hi_mul (c : ℝ) (hc : 0 < c) (f : A.Obj → ℝ) :
    A.hi (fun a ↦ c * f a) = c * A.hi f := by
  apply le_antisymm
  · exact mul_le_mul_of_nonneg_left (A.le_hi f (A.argHi (fun a ↦ c * f a))) hc.le
  · exact A.le_hi (fun a ↦ c * f a) (A.argHi f)

end Menu

variable {I J : Type} [Fintype J]

private lemma dotMono {a x y : J → ℝ} (ha : ∀ j, 0 ≤ a j) (h : x ≤ y) :
    a ⬝ᵥ x ≤ a ⬝ᵥ y :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (ha j)

/-- Every row possesses its own menu of nonnegative row vectors. -/
structure RowFamily (I J : Type) where
  actions : I → Menu
  row : ∀ i, (actions i).Obj → J → ℝ
  nn : ∀ i a j, 0 ≤ row i a j

namespace RowFamily
variable (A : RowFamily I J)

abbrev Policy := ∀ i, (A.actions i).Obj

def mat (p : A.Policy) : Matrix I J ℝ := Matrix.of fun i ↦ A.row i (p i)

def lo (x : J → ℝ) (i : I) := (A.actions i).lo (fun a ↦ A.row i a ⬝ᵥ x)
def hi (x : J → ℝ) (i : I) := (A.actions i).hi (fun a ↦ A.row i a ⬝ᵥ x)

def minimize (x : J → ℝ) : A.Policy :=
  fun i ↦ (A.actions i).argLo (fun a ↦ A.row i a ⬝ᵥ x)

def maximize (x : J → ℝ) : A.Policy :=
  fun i ↦ (A.actions i).argHi (fun a ↦ A.row i a ⬝ᵥ x)

lemma lo_le (p : A.Policy) (x : J → ℝ) : A.lo x ≤ A.mat p *ᵥ x :=
  fun i ↦ (A.actions i).lo_le (fun a ↦ A.row i a ⬝ᵥ x) (p i)

lemma le_hi (p : A.Policy) (x : J → ℝ) : A.mat p *ᵥ x ≤ A.hi x :=
  fun i ↦ (A.actions i).le_hi (fun a ↦ A.row i a ⬝ᵥ x) (p i)

lemma lo_eq (x : J → ℝ) : A.lo x = A.mat (A.minimize x) *ᵥ x := rfl
lemma hi_eq (x : J → ℝ) : A.hi x = A.mat (A.maximize x) *ᵥ x := rfl

lemma lo_mono : Monotone A.lo :=
  fun _ _ h i ↦ (A.actions i).lo_mono (fun a ↦ dotMono (A.nn i a) h)

lemma hi_mono : Monotone A.hi :=
  fun _ _ h i ↦ (A.actions i).hi_mono (fun a ↦ dotMono (A.nn i a) h)

lemma lo_hom (c : ℝ) (hc : 0 < c) (x : J → ℝ) : A.lo (c • x) = c • A.lo x := by
  funext i
  simp only [lo, Pi.smul_apply, dotProduct_smul, smul_eq_mul]
  exact (A.actions i).lo_mul c hc _

lemma hi_hom (c : ℝ) (hc : 0 < c) (x : J → ℝ) : A.hi (c • x) = c • A.hi x := by
  funext i
  simp only [hi, Pi.smul_apply, dotProduct_smul, smul_eq_mul]
  exact (A.actions i).hi_mul c hc _

end RowFamily


variable [Fintype I]

/-- The entropy policy game. First Min fixes a left factor, then Max
chooses the right factor. The row operator is Min applied to Max. -/
def entropyTest (A : RowFamily I J) (B : RowFamily J I) : RowTest I where
  F x := A.lo (B.hi x)
  Legal M := ∃ (p : A.Policy) (q : B.Policy), M = A.mat p * B.mat q
  Wins good := ∃ p : A.Policy, ∀ q : B.Policy, good (A.mat p * B.mat q)
  mono := A.lo_mono.comp B.hi_mono
  hom := by
    intro c hc x
    rw [B.hi_hom c hc, A.lo_hom c hc]
  finite := by
    classical
    refine (Set.finite_range (fun pq : A.Policy × B.Policy ↦ A.mat pq.1 * B.mat pq.2)).subset ?_
    rintro M ⟨p, q, rfl⟩
    exact ⟨(p, q), rfl⟩
  nn := by
    rintro _ ⟨p, q, rfl⟩ i k
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun j _ ↦ mul_nonneg (A.nn i (p i) j) (B.nn j (q j) k))
  low := by
    rintro good ⟨p, hp⟩ x
    let q := B.maximize x
    refine ⟨_, ⟨p, q, rfl⟩, hp q, ?_⟩
    rw [← Matrix.mulVec_mulVec]
    exact A.lo_le p (B.hi x)
  high := by
    intro good h x
    let p := A.minimize (B.hi x)
    obtain ⟨q, hq⟩ := not_forall.mp (show ¬ ∀ q : B.Policy, good (A.mat p * B.mat q)
      from fun hp ↦ h ⟨p, hp⟩)
    refine ⟨_, ⟨p, q, rfl⟩, hq, ?_⟩
    rw [← Matrix.mulVec_mulVec]
    exact fun i ↦ dotMono (A.nn i (p i)) (B.le_hi q x)

/-- A turn-based game with an inner selection of a row after the action.
For extinction games the vectors here are the perturbed offspring rows.
The inner choice can depend on both policies. -/
structure TurnRows (I : Type) where
  isMax : I → Bool
  actions : I → Menu
  outcomes : ∀ i, (actions i).Obj → Menu
  row : ∀ i a, (outcomes i a).Obj → I → ℝ
  nn : ∀ i a o j, 0 ≤ row i a o j

namespace TurnRows
variable (A : TurnRows I)

/-- A player chooses an action at every row. At the opponent's rows the
choice has no effect, so no consistency across the two players is needed. -/
abbrev Policy := ∀ i, (A.actions i).Obj

abbrev Selector (p : A.Policy) := ∀ i, (A.outcomes i (p i)).Obj

def play (p q : A.Policy) : A.Policy :=
  fun i ↦ if A.isMax i then q i else p i

def mat (p : A.Policy) (k : A.Selector p) : Matrix I I ℝ :=
  Matrix.of fun i ↦ A.row i (p i) (k i)

def inner (x : I → ℝ) (i : I) (a : (A.actions i).Obj) : ℝ :=
  (A.outcomes i a).lo (fun o ↦ A.row i a o ⬝ᵥ x)

def F (x : I → ℝ) (i : I) : ℝ :=
  if A.isMax i then (A.actions i).hi (A.inner x i) else (A.actions i).lo (A.inner x i)

def minimize (x : I → ℝ) : A.Policy := fun i ↦ (A.actions i).argLo (A.inner x i)
def maximize (x : I → ℝ) : A.Policy := fun i ↦ (A.actions i).argHi (A.inner x i)

def select (x : I → ℝ) (p : A.Policy) : A.Selector p :=
  fun i ↦ (A.outcomes i (p i)).argLo (fun o ↦ A.row i (p i) o ⬝ᵥ x)

theorem monotone : Monotone A.F := by
  intro x y h i
  have hinner (a : (A.actions i).Obj) : A.inner x i a ≤ A.inner y i a :=
    (A.outcomes i a).lo_mono (fun o ↦ dotMono (A.nn i a o) h)
  unfold F
  split
  · exact (A.actions i).hi_mono hinner
  · exact (A.actions i).lo_mono hinner

theorem hom (c : ℝ) (hc : 0 < c) (x : I → ℝ) :
    A.F (c • x) = c • A.F x := by
  funext i
  have hinner : A.inner (c • x) i = (fun a ↦ c * A.inner x i a) := by
    funext a
    simp only [inner, dotProduct_smul, smul_eq_mul]
    exact (A.outcomes i a).lo_mul c hc _
  simp only [F, Pi.smul_apply, smul_eq_mul, hinner]
  split
  · exact (A.actions i).hi_mul c hc _
  · exact (A.actions i).lo_mul c hc _


/-- When Max responds greedily, every selector gives an upper witness,
regardless of Min's fixed policy. -/
theorem le_response (x : I → ℝ) (p : A.Policy)
    (k : A.Selector (A.play p (A.maximize x))) :
    A.F x ≤ A.mat (A.play p (A.maximize x)) k *ᵥ x := by
  intro i
  let a := A.play p (A.maximize x) i
  have h₁ : A.F x i ≤ A.inner x i a := by
    dsimp only [a, play, F]
    split
    · exact le_rfl
    · exact (A.actions i).lo_le (A.inner x i) (p i)
  exact h₁.trans ((A.outcomes i a).lo_le (fun o ↦ A.row i a o ⬝ᵥ x) (k i))

/-- When Min plays greedily, each Max policy admits the lower witness
formed by selecting an inner minimizer for the actual action. -/
theorem response_le (x : I → ℝ) (q : A.Policy) :
    let a := A.play (A.minimize x) q
    A.mat a (A.select x a) *ᵥ x ≤ A.F x := by
  intro a i
  change A.inner x i (a i) ≤ _
  dsimp only [a, play, F]
  split
  · exact (A.actions i).le_hi (A.inner x i) (q i)
  · exact le_rfl

/-- Quantifier order: a single Min policy, every Max response,
then some possibly response-dependent selection. -/
def test : RowTest I where
  F := A.F
  Legal M := ∃ (p : A.Policy) (k : A.Selector p), M = A.mat p k
  Wins good := ∃ p : A.Policy, ∀ q : A.Policy,
    ∃ k : A.Selector (A.play p q), good (A.mat (A.play p q) k)
  mono := A.monotone
  hom := A.hom
  finite := by
    classical
    refine (Set.finite_range (fun pk : Σ p : A.Policy, A.Selector p ↦ A.mat pk.1 pk.2)).subset ?_
    rintro M ⟨p, k, rfl⟩
    exact ⟨⟨p, k⟩, rfl⟩
  nn := by
    rintro _ ⟨p, k, rfl⟩ i j
    exact A.nn i (p i) (k i) j
  low := by
    rintro good ⟨p, hp⟩ x
    obtain ⟨k, hk⟩ := hp (A.maximize x)
    exact ⟨_, ⟨_, k, rfl⟩, hk, A.le_response x p k⟩
  high := by
    intro good h x
    let p := A.minimize x
    obtain ⟨q, hq⟩ := not_forall.mp (show ¬ ∀ q : A.Policy,
      ∃ k : A.Selector (A.play p q), good (A.mat (A.play p q) k) from fun hp ↦ h ⟨p, hp⟩)
    let k := A.select x (A.play p q)
    exact ⟨_, ⟨_, k, rfl⟩, fun h₁ ↦ hq ⟨k, h₁⟩, A.response_le x q⟩

end TurnRows

namespace RowTest
variable (T : RowTest I)

lemma zero : T.F 0 = 0 := by
  have h := T.hom 2 (by norm_num) 0
  rw [smul_zero] at h
  funext i
  have hi := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul] at hi
  change T.F 0 i = (0 : ℝ)
  linarith only [hi]

lemma nonneg {x : I → ℝ} (h : 0 ≤ x) : 0 ≤ T.F x :=
  (le_of_eq T.zero.symm).trans (T.mono h)

/-- All legal matrices can be lifted to bounded integer matrices when
the row data have already been scaled to integral entries. -/
def Integral (U : ℕ) : Prop :=
  ∀ M, T.Legal M → ∀ i j, (∃ z : ℤ, M i j = (z : ℝ)) ∧ M i j ≤ (U : ℝ)

lemma lift (U : ℕ) (h : T.Integral U) (M : Matrix I I ℝ) (hM : T.Legal M) :
    ∃ Z : Matrix I I ℤ, (∀ i j, 0 ≤ Z i j) ∧ (∀ i j, Z i j ≤ (U : ℤ)) ∧
      M = Z.map (Int.castRingHom ℝ) := by
  choose z hz using fun i j ↦ (h M hM i j).1
  refine ⟨Matrix.of z, ?_, ?_, ?_⟩
  · intro i j
    have hnn := T.nn M hM i j
    rw [hz] at hnn
    change 0 ≤ z i j
    exact_mod_cast hnn
  · intro i j
    have hle := (h M hM i j).2
    rw [hz] at hle
    change z i j ≤ (U : ℤ)
    exact_mod_cast hle
  · ext i j
    exact hz i j


theorem low_int (U : ℕ) (h : T.Integral U) (good : Matrix I I ℝ → Prop)
    (hw : T.Wins good) (x : I → ℝ) :
    ∃ Z : Matrix I I ℤ, (∀ i j, 0 ≤ Z i j) ∧ (∀ i j, Z i j ≤ (U : ℤ)) ∧
      T.Legal (Z.map (Int.castRingHom ℝ)) ∧ good (Z.map (Int.castRingHom ℝ)) ∧
      T.F x ≤ Z.map (Int.castRingHom ℝ) *ᵥ x := by
  obtain ⟨M, hm, hg, hx⟩ := T.low good hw x
  obtain ⟨Z, hn, hu, rfl⟩ := T.lift U h M hm
  exact ⟨Z, hn, hu, hm, hg, hx⟩

theorem high_int (U : ℕ) (h : T.Integral U) (good : Matrix I I ℝ → Prop)
    (hw : ¬T.Wins good) (x : I → ℝ) :
    ∃ Z : Matrix I I ℤ, (∀ i j, 0 ≤ Z i j) ∧ (∀ i j, Z i j ≤ (U : ℤ)) ∧
      T.Legal (Z.map (Int.castRingHom ℝ)) ∧ ¬good (Z.map (Int.castRingHom ℝ)) ∧
      Z.map (Int.castRingHom ℝ) *ᵥ x ≤ T.F x := by
  obtain ⟨M, hm, hg, hx⟩ := T.high good hw x
  obtain ⟨Z, hn, hu, rfl⟩ := T.lift U h M hm
  exact ⟨Z, hn, hu, hm, hg, hx⟩

end RowTest

/-- Integral bounded menus on both sides give a uniform product bound. -/
theorem entropyTest_integral (A : RowFamily I J) (B : RowFamily J I) (U V : ℕ)
    (hA : ∀ i a j, (∃ z : ℤ, A.row i a j = (z : ℝ)) ∧ A.row i a j ≤ (U : ℝ))
    (hB : ∀ j b k, (∃ z : ℤ, B.row j b k = (z : ℝ)) ∧ B.row j b k ≤ (V : ℝ)) :
    (entropyTest A B).Integral (Fintype.card J * (U * V)) := by
  rintro _ ⟨p, q, rfl⟩ i k
  rw [Matrix.mul_apply]
  change (∃ z : ℤ, (∑ j, A.row i (p i) j * B.row j (q j) k) = (z : ℝ)) ∧ _
  constructor
  · choose a ha using fun j ↦ (hA i (p i) j).1
    choose b hb using fun j ↦ (hB j (q j) k).1
    exact ⟨∑ j, a j * b j, by simp only [ha, hb, Int.cast_sum, Int.cast_mul]⟩
  · calc
      _ ≤ ∑ _ : J, (U : ℝ) * V := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (hA i (p i) j).2 (hB j (q j) k).2 (B.nn j (q j) k) (Nat.cast_nonneg U)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul]

/-- A single uniform bound on all scaled outcome rows suffices. -/
theorem TurnRows.integral (A : TurnRows I) (U : ℕ)
    (h : ∀ i a k j, (∃ z : ℤ, A.row i a k j = (z : ℝ)) ∧ A.row i a k j ≤ (U : ℝ)) :
    A.test.Integral U := by
  rintro _ ⟨p, k, rfl⟩ i j
  exact h i (p i) (k i) j

end Spectral
end
end

/-! ## Spectral/BranchLimit.lean -/
section
/-! Convergence of the finite-generation recursions to the greatest survival fixed point. -/

noncomputable section
open Filter Topology Finset
namespace Spectral.Branch.Law

variable {I : Type} [Fintype I] {O : I → Type} [∀ i, Fintype (O i)] (b : Law I O)

/-- Iterate the independent-offspring recursion from probability one. -/
def generation : ℕ → I → ℝ
  | 0 => fun _ => 1
  | n + 1 => b.H (generation n)

lemma generation_mem (n : ℕ) (i : I) : 0 ≤ b.generation n i ∧ b.generation n i ≤ 1 := by
  induction n generalizing i with
  | zero => simp [generation]
  | succ n ih => exact b.H_mem (z := b.generation n) ih i

lemma generation_antitone (i : I) : Antitone (fun n => b.generation n i) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing i with
  | zero => exact (b.generation_mem 1 i).2
  | succ n ih =>
    exact b.H_mono (z := b.generation (n+1)) (w := b.generation n) ih
      (fun j => (b.generation_mem n j).2) i

lemma survival_le_generation (n : ℕ) (i : I) : b.survival i ≤ b.generation n i := by
  induction n generalizing i with
  | zero => exact (b.survival_mem i).2
  | succ n ih => exact (b.survival_fixed i).le.trans (b.H_mono ih
      (fun j => (b.generation_mem n j).2) i)

/-- The limit is obtained by taking infima and passing through finite sums,
    products and powers. No spectral hypotheses are needed. -/
theorem tendsto_generation (i : I) :
    Tendsto (fun n => b.generation n i) atTop (𝓝 (b.survival i)) := by
  let x := fun k => ⨅ n, b.generation n k
  have hlim (k : I) : Tendsto (fun n => b.generation n k) atTop (𝓝 (x k)) := by
    apply tendsto_atTop_ciInf (b.generation_antitone k)
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (b.generation_mem n k).1
  have hlo (k : I) : b.survival k ≤ x k :=
    ge_of_tendsto (hlim k) (Eventually.of_forall fun n => b.survival_le_generation n k)
  have hmem (k : I) : 0 ≤ x k ∧ x k ≤ 1 :=
    ⟨(b.survival_mem k).1.trans (hlo k),
      le_of_tendsto (hlim k) (Eventually.of_forall fun n => (b.generation_mem n k).2)⟩
  have hfix : b.Post x := by
    refine ⟨hmem, ?_⟩
    intro k
    have hstep : Tendsto (fun n => b.H (b.generation n) k) atTop (𝓝 (b.H x k)) := by
      unfold H
      refine tendsto_finsetSum _ fun o _ => tendsto_const_nhds.mul ?_
      unfold trial
      refine tendsto_const_nhds.sub (tendsto_finsetProd _ ?_)
      exact fun j _ => (tendsto_const_nhds.sub (hlim j)).pow _
    have hnext : Tendsto (fun n => b.H (b.generation n) k) atTop (𝓝 (x k)) :=
      (hlim k).comp (tendsto_add_atTop_nat 1)
    exact (tendsto_nhds_unique hnext hstep).le
  rw [le_antisymm (hlo i) (b.le_survival hfix i)]
  exact hlim i

end Spectral.Branch.Law
end
end

/-! ## Spectral/BranchSCC.lean -/
section
/-!
# Decomposing the survival fixed point into communicating classes

The argument uses the finite support graph. For positive survival, a type
minimizing the size of the forward cone of positive types determines a
reachable component with positive survival even without its outgoing children.
-/

noncomputable section
open scoped Classical Matrix
open Finset Relation

namespace Spectral.Branch.Law

variable {I : Type} [Fintype I] {O : I → Type} [∀ i, Fintype (O i)] (b : Law I O)

/-- Support reachability, including paths of length zero. -/
abbrev Reach := ReflTransGen (fun i j : I => 0 < b.mean i j)

/-- The strongly connected component of a type. -/
def comp (i : I) : Set I := {j | b.Reach i j ∧ b.Reach j i}

omit [Fintype I] in
lemma comp_self (i : I) : i ∈ b.comp i := ⟨.refl, .refl⟩

omit [Fintype I] in
lemma comp_eq {i j : I} (h : j ∈ b.comp i) : b.comp j = b.comp i := by
  ext k
  exact ⟨fun x => ⟨h.1.trans x.1, x.2.trans h.2⟩, fun x => ⟨h.2.trans x.1, x.2.trans h.1⟩⟩

/-- Delete all children outside S, retaining the probabilities even if two
    different outcomes then have the same internal counts. -/
def onSet (S : Set I) : Law S (fun i => O i.val) where
  prob i := b.prob i
  count i o j := b.count i o j
  pos i := b.pos i
  total i := b.total i

omit [Fintype I] in
lemma onSet_mean (S : Set I) (i j : S) :
    (b.onSet S).mean i j = b.mean i j := rfl

omit [Fintype I] in
lemma connected_comp (i : I) : Connected (b.onSet (b.comp i)).mean := by
  rintro P ⟨j, hj⟩ hs k
  have hpath (u : I) (hju : b.Reach j u) (hu : u ∈ b.comp i) : P ⟨u, hu⟩ := by
    induction hju with
    | refl => exact hj
    | @tail x y h hxy ih =>
      have hx : x ∈ b.comp i := ⟨j.property.1.trans h, ReflTransGen.head hxy hu.2⟩
      exact hs ⟨x,hx⟩ ⟨y,hu⟩ (ih hx) hxy
  exact hpath k (j.property.2.trans k.property.1) k.property


/-- Exact identity on a restriction when outside children contribute zero. -/
lemma H_restrict (S : Set I) (z : I → ℝ) (i : S)
    (hz : ∀ j, 0 < b.mean i j → j ∉ S → z j = 0) :
    (b.onSet S).H (fun j => z j) i = b.H z i := by
  refine sum_congr rfl fun o _ => congrArg (fun t => b.prob i o * (1 - t)) ?_
  let f (j : I) := (1 - z j) ^ b.count i o j
  change (∏ j : S, f j) = ∏ j, f j
  rw [← Finset.prod_subtype (p := fun j => j ∈ S) (univ.filter (fun j => j ∈ S))
    (by simp) f]
  refine prod_subset (filter_subset _ _) ?_
  intro j hj hnj
  have hout : j ∉ S := fun h => hnj (mem_filter.mpr ⟨hj, h⟩)
  by_cases h : b.count i o j = 0
  · simp [f, h]
  · have hpos := (b.mean_pos_iff i j).mpr ⟨o, Nat.pos_of_ne_zero h⟩
    simp [f, hz j hpos hout]

/-- Every lower solution on a restriction lifts by setting the remaining
    coordinates to zero. -/
lemma onSet_survival_le (S : Set I) (i : S) :
    (b.onSet S).survival i ≤ b.survival i := by
  let w := (b.onSet S).survival
  let z : I → ℝ := fun j => if h : j ∈ S then w ⟨j,h⟩ else 0
  have hz (j : S) : z j = w j := dite_eq_left j.property
  have hmem (j : I) : 0 ≤ z j ∧ z j ≤ 1 := by
    by_cases h : j ∈ S
    · rw [show z j = w ⟨j,h⟩ from dite_eq_left h]
      exact (b.onSet S).survival_mem _
    · simp [z, h]
  have hpost : b.Post z := by
    refine ⟨hmem, ?_⟩
    intro j
    by_cases hj : j ∈ S
    · have he := b.H_restrict S z ⟨j,hj⟩ (fun k _ hk => dite_eq_right hk)
      rw [show (fun k : S => z k) = w from funext hz] at he
      rw [← he, show z j = w ⟨j,hj⟩ from dite_eq_left hj]
      exact ((b.onSet S).survival_fixed _).le
    · rw [show z j = 0 from dite_eq_right hj]
      exact (b.H_mem hmem j).1
  exact (hz i).ge.trans (b.le_survival hpost i)

lemma survival_ancestor {i j : I} (h : b.Reach i j) (hj : 0 < b.survival j) :
    0 < b.survival i := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hj
  | head h _ ih => exact b.survival_parent h ih


/-- Every nonempty family of marked descendants contains an element for
    which every marked descendant belongs to its communicating class. -/
lemma sink_comp (i : I) (p : I → Prop) (hne : ∃ j, b.Reach i j ∧ p j) :
    ∃ j, b.Reach i j ∧ p j ∧ ∀ k, b.Reach j k → p k → k ∈ b.comp j := by
  let cone := fun t : I => univ.filter (fun j => b.Reach t j ∧ p j)
  have mem (t j : I) : j ∈ cone t ↔ b.Reach t j ∧ p j := by simp [cone]
  have hn : (cone i).Nonempty := by
    obtain ⟨j,hj⟩ := hne
    exact ⟨j,(mem i j).mpr hj⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image (cone i) (fun k => (cone k).card) hn
  obtain ⟨hij, hpj⟩ := (mem i j).mp hj
  refine ⟨j, hij, hpj, ?_⟩
  intro k hjk hpk
  have hs : cone k ⊆ cone j := by
    intro t ht
    obtain ⟨hkt, hpt⟩ := (mem k t).mp ht
    exact (mem j t).mpr ⟨hjk.trans hkt, hpt⟩
  have he := eq_of_subset_of_card_le hs (hmin k ((mem i k).mpr ⟨hij.trans hjk, hpk⟩))
  have hm : j ∈ cone k := he.symm ▸ (mem j j).mpr ⟨.refl,hpj⟩
  exact ⟨hjk, ((mem k j).mp hm).1⟩

/-- Find an internally surviving reachable component, or lift one back. -/
theorem survival_reachable_iff (i : I) :
    0 < b.survival i ↔ ∃ j, b.Reach i j ∧
      0 < (b.onSet (b.comp j)).survival ⟨j,b.comp_self j⟩ := by
  constructor
  · intro hi
    obtain ⟨j,hij,hj,hs⟩ := b.sink_comp i (fun t => 0 < b.survival t) ⟨i,.refl,hi⟩
    refine ⟨j,hij,lt_of_lt_of_le hj ?_⟩
    refine (b.onSet (b.comp j)).le_survival (z := fun u => b.survival u) ?_ ⟨j,b.comp_self j⟩
    refine ⟨fun u => b.survival_mem u, ?_⟩
    intro u
    have hz : ∀ k, 0 < b.mean u k → k ∉ b.comp j → b.survival k = 0 := by
      intro k huk hk
      exact le_antisymm (le_of_not_gt fun h => hk (hs k (u.property.1.tail huk) h))
        (b.survival_mem k).1
    rw [b.H_restrict _ _ _ hz]
    exact (b.survival_fixed u).le
  · rintro ⟨j,hij,hj⟩
    exact b.survival_ancestor hij (lt_of_lt_of_le hj
      (b.onSet_survival_le _ ⟨j,b.comp_self j⟩))

theorem extinction_components_iff (i : I) :
    b.survival i = 0 ↔ ∀ j, b.Reach i j →
      (b.onSet (b.comp j)).survival ⟨j,b.comp_self j⟩ = 0 := by
  constructor
  · intro hi j hij
    apply le_antisymm _ ((b.onSet _).survival_mem _).1
    exact le_of_not_gt fun h => ((b.survival_reachable_iff i).mpr ⟨j,hij,h⟩).ne hi.symm
  · intro h
    apply le_antisymm _ (b.survival_mem i).1
    by_contra hnot
    obtain ⟨j, hij, hj⟩ := (b.survival_reachable_iff i).mp (lt_of_not_ge hnot)
    exact hj.ne (h j hij).symm


omit [Fintype I] in
/-- Gluing the separately chosen selectors works because communicating
    classes are either disjoint or identical. Choices use the class itself
    as the index, ensuring identical choices on equal classes. -/
theorem glue_selectors (i : I) (q : ∀ S : Set I, (∀ j : S, O j) → Prop)
    (h : ∀ j, b.Reach i j → ∃ s, q (b.comp j) s) :
    ∃ s : ∀ j, O j, ∀ j, b.Reach i j → q (b.comp j) (fun k => s k) := by
  have hex (S : Set I) : ∃ u : ∀ j : S, O j, ((∃ w, q S w) → q S u) := by
    by_cases he : ∃ w, q S w
    · exact ⟨Classical.choose he, fun _ => Classical.choose_spec he⟩
    · exact ⟨fun j => Classical.choose (b.outcome_exists j), fun h' => (he h').elim⟩
  let f := fun S => Classical.choose (hex S)
  let s := fun j => f (b.comp j) ⟨j,b.comp_self j⟩
  refine ⟨s, ?_⟩
  intro j hj
  have hv (x : I) (S T : Set I) (hs : x ∈ S) (ht : x ∈ T) (he : S = T) :
      f S ⟨x,hs⟩ = f T ⟨x,ht⟩ := by subst T; rfl
  have heq : (fun k : b.comp j => s k) = f (b.comp j) :=
    funext fun k => hv k _ _ _ _ (b.comp_eq k.property)
  rw [heq]
  exact Classical.choose_spec (hex (b.comp j)) (h j hj)

end Spectral.Branch.Law
end
end

/-! ## Spectral/Connect.lean -/
section
/-!
A connected support forces the nonnegative Perron witnesses to be strictly
positive. This file discharges the eigenvector and spectral-gap hypotheses
in the branching-process classification on each connected block.
-/

open Matrix Finset

namespace Spectral.Branch

variable {I : Type} [Fintype I] {M : Matrix I I ℝ}

omit [Fintype I] in
lemma Connected.transpose (hc : Connected M) : Connected Mᵀ := by
  rintro S ⟨i, hi⟩ hS k
  by_contra hk
  apply (hc (fun j => ¬ S j) ⟨k, hk⟩ _ i) hi
  exact fun p q hp hpq hq => hp (hS q p hq hpq)

/-- In a connected block, the zero coordinates in a nonnegative Perron
    vector would be closed under successors and hence fill the whole block. -/
theorem rightPF [Nonempty I] (h : NN M) (hc : Connected M) : RightPF M (rad M) := by
  obtain ⟨v, hv, hsum, he⟩ := perron h
  refine ⟨v, ?_, fun i => congrFun he i⟩
  have hclosed (i j : I) (hi : v i = 0) (hij : 0 < M i j) : v j = 0 := by
    have hrow : (M *ᵥ v) i = 0 := by rw [he, Pi.smul_apply, hi, smul_zero]
    have hle : M i j * v j ≤ (M *ᵥ v) i :=
      Finset.single_le_sum (f := fun k => M i k * v k)
        (fun k _ => mul_nonneg (h i k) (hv k)) (mem_univ j)
    exact (hv j).eq_of_not_lt (fun hj => (mul_pos hij hj).not_ge (hle.trans_eq hrow)) |>.symm
  intro i
  apply (hv i).lt_of_ne
  intro hi
  have hzero := hc (fun j => v j = 0) ⟨i, hi.symm⟩ hclosed
  rw [Finset.sum_eq_zero (fun j _ => hzero j)] at hsum
  exact zero_ne_one hsum

theorem leftPF [Nonempty I] (h : NN M) (hc : Connected M) : LeftPF M (rad M) := by
  obtain ⟨v, hv, he⟩ := rightPF (M := Mᵀ) (fun i j => h j i) hc.transpose
  rw [rad_transpose h] at he
  refine ⟨v, hv, ?_⟩
  intro j
  rw [← he j]
  exact sum_congr rfl fun i _ => mul_comm _ _

noncomputable def eta (n D U : ℕ) : ℝ := 1 / ((D : ℝ) * (scaleK n D U : ℝ))

lemma eta_pos (n D U : ℕ) (hD : 0 < D) : 0 < eta n D U := by
  have hk : 0 < scaleK n D U := (by norm_num : 0 < 8).trans_le (scaleK_ge n D U)
  unfold eta
  positivity

lemma eta_le_half (n D U : ℕ) (hD : 0 < D) : eta n D U ≤ 1/2 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hK : (8 : ℝ) ≤ scaleK n D U := by exact_mod_cast scaleK_ge n D U
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    ((by linarith only [hK] : (2 : ℝ) ≤ scaleK n D U).trans
      (le_mul_of_one_le_left (by positivity) hD1))

/-- If D M has integral entries of absolute value at most U, the
    supercritical Perron value of a nonnegative M stays above 1 + 4η.
    n can be the size of the larger ambient instance. -/
theorem scaled_rad_gap [Nonempty I] (h : NN M) (n D U : ℕ)
    (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * M i j = z ∧ |z| ≤ (U : ℤ))
    (hr : 1 < rad M) : 1 + 4 * eta n D U < rad M := by
  classical
  choose f hf hbound using hM
  let A : Matrix I I ℤ := Matrix.of f
  have hA : A.map (Int.castRingHom ℝ) = (D : ℝ) • M := by
    ext i j
    exact (hf i j).symm
  obtain ⟨v, _, hsum, he⟩ := perron h
  have hroot : (Matrix.scalar I ((D : ℝ) * rad M) - A.map (Int.castRingHom ℝ)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, fun h0 => ?_, ?_⟩
    · simp [h0] at hsum
    · rw [hA, Matrix.sub_mulVec, Matrix.smul_mulVec, he, Matrix.scalar_apply,
        sub_eq_zero, smul_smul]
      ext i
      rw [Matrix.mulVec_diagonal]
      rfl
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hcrit : (D : ℝ) < D * rad M := lt_mul_of_one_lt_right hD' hr
  have hgap := eigenvalue_gap_padded A D U n ((D : ℝ) * rad M)
    (1 / (scaleK n D U : ℝ)) hn hbound hroot (scale_bounds n D U hD).recip
  have hgap' := hgap.resolve_left hcrit.ne'
  rw [abs_of_pos (sub_pos.mpr hcrit)] at hgap'
  have hid : (D : ℝ) * eta n D U = 1 / (scaleK n D U : ℝ) := by
    unfold eta
    have hk : 0 < scaleK n D U := (by norm_num : 0 < 8).trans_le (scaleK_ge n D U)
    field_simp
  apply lt_of_mul_lt_mul_left _ hD'.le
  linarith only [hgap', hid]

namespace Law
variable {O : I → Type} [∀ i, Fintype (O i)] (b : Law I O)

omit [Fintype I] in
lemma pert_nn {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (s : ∀ i, O i) : NN (b.pert t s) := by
  intro i j
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (b.mean_nonneg i j))
    (mul_nonneg ht (Nat.cast_nonneg _))

omit [Fintype I] in
lemma pert_connected (hc : Connected b.mean)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (s : ∀ i, O i) : Connected (b.pert t s) := by
  intro S hS hclosed
  exact hc S hS (fun i j hi hij => hclosed i j hi ((b.pert_support ht ht' s i j).mpr hij))

lemma selector_leftPF [Nonempty I] (hc : Connected b.mean)
    (n D U : ℕ) (hD : 0 < D) (s : ∀ i, O i) :
    LeftPF (b.pert (eta n D U) s) (rad (b.pert (eta n D U) s)) := by
  have hp := eta_pos n D U hD
  have hlt : eta n D U < 1 := (eta_le_half n D U hD).trans_lt (by norm_num)
  exact leftPF (b.pert_nn hp.le hlt.le s) (b.pert_connected hc hp hlt s)

/-- The connected-block criterion with no external eigenvector hypotheses. -/
theorem connected_survival_pos_iff (hc : Connected b.mean) (i : I) :
    0 < b.survival i ↔ 1 < rad b.mean ∨ b.Singular := by
  let : Nonempty I := ⟨i⟩
  exact b.survival_pos_iff hc (leftPF b.mean_nonneg hc) (rightPF b.mean_nonneg hc) i

/-- The perturbation lemma for connected support with a common numerical
    scale for every principal block of size at most n. -/
theorem connected_perturbation_iff [Nonempty I] (hc : Connected b.mean)
    (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * b.mean i j = z ∧ |z| ≤ (U : ℤ)) :
    (∃ s, rad (b.pert (eta n D U) s) < 1) ↔ rad b.mean ≤ 1 ∧ ¬ b.Singular :=
  b.perturbation_iff hc (rightPF b.mean_nonneg hc)
    (eta_pos n D U hD) (eta_le_half n D U hD)
    (scaled_rad_gap b.mean_nonneg n D U hn hD hM)
    (fun s => rad (b.pert (eta n D U) s)) (b.selector_leftPF hc n D U hD)

/-- Zero greatest survival fixed point at a given type in a connected
    block is equivalent to strict subcriticality for at least one selector.
    The only numerical data required are a common denominator D, the
    bound U on scaled entries, and an upper bound n on the number of types. -/
theorem connected_extinction_iff_selection (hc : Connected b.mean)
    (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * b.mean i j = z ∧ |z| ≤ (U : ℤ)) (i : I) :
    b.survival i = 0 ↔ ∃ s, rad (b.pert (eta n D U) s) < 1 := by
  let : Nonempty I := ⟨i⟩
  exact b.extinction_iff_selection hc (leftPF b.mean_nonneg hc) (rightPF b.mean_nonneg hc)
    (eta_pos n D U hD) (eta_le_half n D U hD) (scaled_rad_gap b.mean_nonneg n D U hn hD hM)
    (fun s => rad (b.pert (eta n D U) s)) (b.selector_leftPF hc n D U hD) i

end Law
end Spectral.Branch
end

/-! ## Spectral/Radius.lean -/
section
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
end
end

/-! ## Spectral/Blocks.lean -/
section
/-!
Spectral comparison on the reachable principal submatrix is equivalent to
the same comparison on each reachable strongly connected component.
The support relation can be supplied separately, allowing matrices with
identical support to share literal component types.
-/

noncomputable section
open Matrix Finset Relation
open scoped Classical

namespace Spectral

variable {I : Type} {M : Matrix I I ℝ}

/-- Strong component at a vertex for a specified support relation. -/
def scc (r : I → I → Prop) (j : I) : Set I :=
  {k | ReflTransGen r j k ∧ ReflTransGen r k j}

lemma scc_mem (r : I → I → Prop) (j : I) : j ∈ scc r j := ⟨.refl, .refl⟩

lemma seen_iff_reachable (r : I → I → Prop) (hr : ∀ i j, 0 < M i j ↔ r i j)
    (i j : I) : Seen {i} M j ↔ ReflTransGen r i j := by
  constructor
  · intro h
    induction h with
    | initial h => exact (Set.mem_singleton_iff.mp h).symm ▸ ReflTransGen.refl
    | next _ h ih => exact ih.tail ((hr _ _).mp h)
  · intro h
    induction h with
    | refl => exact .initial rfl
    | tail _ h ih => exact .next ih ((hr _ _).mpr h)

variable [Fintype I]

/-- Pick a marked descendant with a minimal forward cone. Every further
    marked descendant must be in the same strong component. -/
private lemma choose_sink_scc (r : I → I → Prop) (i : I) (P : I → Prop)
    (hne : ∃ j, ReflTransGen r i j ∧ P j) :
    ∃ j, ReflTransGen r i j ∧ P j ∧ ∀ k, ReflTransGen r j k → P k → k ∈ scc r j := by
  let cone (j : I) := univ.filter (fun k => ReflTransGen r j k ∧ P k)
  have mem (j k : I) : k ∈ cone j ↔ ReflTransGen r j k ∧ P k := by simp [cone]
  have hn : (cone i).Nonempty := by
    obtain ⟨j,hj⟩ := hne
    exact ⟨j,(mem i j).mpr hj⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image (cone i) (fun k => (cone k).card) hn
  obtain ⟨hij, hpj⟩ := (mem i j).mp hj
  refine ⟨j, hij, hpj, ?_⟩
  intro k hjk hpk
  have hs : cone k ⊆ cone j := by
    intro t ht
    obtain ⟨hkt, hpt⟩ := (mem k t).mp ht
    exact (mem j t).mpr ⟨hjk.trans hkt, hpt⟩
  have he := eq_of_subset_of_card_le hs (hmin k ((mem i k).mpr ⟨hij.trans hjk, hpk⟩))
  have hm : j ∈ cone k := he.symm ▸ (mem j j).mpr ⟨.refl,hpj⟩
  exact ⟨hjk, ((mem k j).mp hm).1⟩

/-- Comparison against a strict test. It suffices to have one positive
    coordinate of a right eigenvector. -/
lemma eigen_lt_of_strict (hM : NN M) {a t : ℝ} (ht : Strict M t)
    (x : I → ℝ) (hx : ∃ k, 0 < x k) (he : ∀ j, (M *ᵥ x) j = a * x j) : a < t := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨v,hv,hMv⟩ := ht
  obtain ⟨j,_,hmax⟩ := univ.exists_max_image (fun i => x i / v i) ⟨k, mem_univ _⟩
  let c := x j / v j
  have hc : 0 < c := (div_pos hk (hv k)).trans_le (hmax k (mem_univ _))
  have hmul : c * v j = x j := div_mul_cancel₀ _ (hv j).ne'
  have hle : x ≤ c • v := fun i => (div_le_iff₀ (hv i)).mp (hmax i (mem_univ _))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x j from ((mul_pos hc (hv j)).trans_eq hmul).le)
  calc
    a * x j = (M *ᵥ x) j := (he j).symm
    _ ≤ (M *ᵥ (c • v)) j := mv_mono hM hle j
    _ = c * (M *ᵥ v) j := by rw [mulVec_smul]; rfl
    _ < c * (t * v j) := mul_lt_mul_of_pos_left (hMv j) hc
    _ = t * x j := by rw [mul_left_comm, hmul]

private lemma block_mul_le (hM : NN M) (S : Set I) (x : I → ℝ)
    (hx : ∀ j, 0 ≤ x j) (j : S) :
    (M.submatrix (Subtype.val : S → I) (Subtype.val : S → I) *ᵥ (fun k => x k.val)) j ≤
      (M *ᵥ x) j.val := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ S)
    (fun k => M j.val k * x k)
  exact (le_add_of_nonneg_right (Finset.sum_nonneg
    (fun k _ => mul_nonneg (hM j.val k.val) (hx k.val)))).trans_eq hsplit

private lemma block_mul_eq (hM : NN M) (S : Set I) (x : I → ℝ) (j : S)
    (hz : ∀ k, 0 < M j.val k → k ∉ S → x k = 0) :
    (M.submatrix (Subtype.val : S → I) (Subtype.val : S → I) *ᵥ (fun k => x k.val)) j =
      (M *ᵥ x) j.val := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ S)
    (fun k => M j.val k * x k)
  have hzero : ∑ k : { k // ¬ k ∈ S }, M j.val k.val * x k.val = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rcases (hM j.val k.val).eq_or_lt with h | h
    · exact mul_eq_zero.mpr (Or.inl h.symm)
    · exact mul_eq_zero.mpr (Or.inr (hz k.val h k.property))
  rw [hzero, add_zero] at hsplit
  exact hsplit

private def extend_seen {i : I} (v : Subtype (Seen {i} M) → ℝ) (k : I) : ℝ :=
  if h : Seen {i} M k then v ⟨k,h⟩ else 0

omit [Fintype I] in
private lemma extend_seen_eq {i : I} (v : Subtype (Seen {i} M) → ℝ)
    (j : Subtype (Seen {i} M)) : extend_seen v j.val = v j := dite_eq_left j.property

omit [Fintype I] in
private lemma extend_seen_nonneg {i : I} (v : Subtype (Seen {i} M) → ℝ)
    (hv : ∀ j, 0 ≤ v j) (j : I) : 0 ≤ extend_seen v j := by
  unfold extend_seen
  split
  · exact hv _
  · exact le_rfl

private lemma extend_seen_mul (hM : NN M) {i : I} (v : Subtype (Seen {i} M) → ℝ)
    (j : Subtype (Seen {i} M)) : (M *ᵥ extend_seen v) j.val = (onSeen {i} M *ᵥ v) j := by
  rw [← seen_mul hM (extend_seen v) j, show (fun k => extend_seen v k.val) = v
    from funext (extend_seen_eq v)]

/-- A strict threshold on the entire reachable principal block is equivalent
    to the same strict threshold on each reachable strong component. -/
theorem below_scc_iff (hM : NN M) (r : I → I → Prop)
    (hr : ∀ i j, 0 < M i j ↔ r i j) (i : I) (t : ℝ) :
    Below {i} t M ↔ ∀ j, ReflTransGen r i j →
      rad (M.submatrix (Subtype.val : scc r j → I) (Subtype.val : scc r j → I)) < t := by
  let : Nonempty (Subtype (Seen {i} M)) := ⟨⟨i, .initial rfl⟩⟩
  have hN : NN (onSeen {i} M) := fun a b => hM a b
  have hS (j : I) : NN (M.submatrix (Subtype.val : scc r j → I)
      (Subtype.val : scc r j → I)) := fun a b => hM a b
  have hseen (j : I) (hj : ReflTransGen r i j) (u : scc r j) : Seen {i} M u.val :=
    (seen_iff_reachable r hr i u.val).mpr (hj.trans u.property.1)
  constructor
  · intro h j hij
    let : Nonempty (scc r j) := ⟨⟨j, scc_mem r j⟩⟩
    obtain ⟨v, hv, hstrict⟩ := (strict_iff hN).mpr h
    refine (strict_iff (hS j)).mp ⟨fun k => extend_seen v k.val, ?_, ?_⟩
    · intro k
      exact (hv ⟨k.val, hseen j hij k⟩).trans_eq
        (extend_seen_eq v ⟨k.val, hseen j hij k⟩).symm
    · intro k
      let u : Subtype (Seen {i} M) := ⟨k.val, hseen j hij k⟩
      refine (block_mul_le hM (scc r j) (extend_seen v)
        (extend_seen_nonneg v (fun p => (hv p).le)) k).trans_lt ?_
      change (M *ᵥ extend_seen v) u.val < t * extend_seen v u.val
      rw [extend_seen_mul hM v u, extend_seen_eq v u]
      exact hstrict u
  · intro h
    obtain ⟨v, hv, hsum, he⟩ := perron hN
    have hpos : ∃ j, ReflTransGen r i j ∧ 0 < extend_seen v j := by
      have hnon : ∃ u, 0 < v u := by
        by_contra! hnon
        rw [sum_eq_zero (fun u _ => le_antisymm (hnon u) (hv u))] at hsum
        exact zero_ne_one hsum
      obtain ⟨u, hu⟩ := hnon
      exact ⟨u.val, (seen_iff_reachable r hr i u.val).mp u.property,
        hu.trans_eq (extend_seen_eq v u).symm⟩
    obtain ⟨j, hij, hj, hsink⟩ := choose_sink_scc r i (fun k => 0 < extend_seen v k) hpos
    let : Nonempty (scc r j) := ⟨⟨j, scc_mem r j⟩⟩
    refine eigen_lt_of_strict (hS j) ((strict_iff (hS j)).mpr (h j hij))
      (fun k => extend_seen v k.val) ⟨⟨j, scc_mem r j⟩, hj⟩ ?_
    intro k
    have hz (l : I) (hkl : 0 < M k.val l) (hl : l ∉ scc r j) : extend_seen v l = 0 :=
      le_antisymm (le_of_not_gt (fun hpos' =>
        hl (hsink l (k.property.1.tail ((hr _ _).mp hkl)) hpos'))) (extend_seen_nonneg v hv l)
    rw [block_mul_eq hM (scc r j) (extend_seen v) k hz]
    let u : Subtype (Seen {i} M) := ⟨k.val, hseen j hij k⟩
    change (M *ᵥ extend_seen v) u.val = rad (onSeen {i} M) * extend_seen v u.val
    rw [extend_seen_mul hM v u, extend_seen_eq v u]
    exact congrFun he u

/-- Specialization to the support of the matrix itself. -/
theorem below_iff_support_blocks (hM : NN M) (i : I) (t : ℝ) :
    Below {i} t M ↔ ∀ j, ReflTransGen (fun a b => 0 < M a b) i j →
      rad (M.submatrix (Subtype.val : scc (fun a b => 0 < M a b) j → I)
        (Subtype.val : scc (fun a b => 0 < M a b) j → I)) < t :=
  below_scc_iff hM _ (fun _ _ => Iff.rfl) i t

/-- The reachable radius is attained by a reachable component. -/
theorem rad_onSeen_attained (hM : NN M) (r : I → I → Prop)
    (hr : ∀ i j, 0 < M i j ↔ r i j) (i : I) :
    ∃ j, ReflTransGen r i j ∧
      rad (M.submatrix (Subtype.val : scc r j → I) (Subtype.val : scc r j → I)) =
        rad (onSeen {i} M) := by
  let a := rad (onSeen {i} M)
  have hfail : ¬ Below {i} a M := lt_irrefl a
  rw [below_scc_iff hM r hr] at hfail
  push Not at hfail
  obtain ⟨j, hij, hle⟩ := hfail
  refine ⟨j, hij, le_antisymm (le_of_not_gt (fun hgt => ?_)) hle⟩
  exact (lt_irrefl _) ((below_scc_iff hM r hr i _).mp hgt j hij)

end Spectral
end
end

/-! ## Spectral/Decision.lean -/
section
noncomputable section
open Matrix Real
open scoped Classical
namespace Spectral
variable {I : Type} [Fintype I] {n s U K : ℕ} {C : ℝ}
  {T : RowTest I} {y : I → ℝ} {A : Set I}

def cap (n s U K : ℕ) : ℝ :=
  cutoff n s U K + (n : ℝ) * (log s + 1) + 2

lemma cap_pos (b : NumericalBounds n s U K) (hs : 1 ≤ s) : 0 < cap n s U K := by
  have := b.cutoff_pos
  have hl : 0 ≤ log s := log_nonneg (by exact_mod_cast hs)
  unfold cap
  positivity

private theorem low_entries (b : NumericalBounds n s U K)
    (hy : Approx (clipLog T.F (rate s K) C) C (tol s K) y)
    {M : Matrix I I ℝ} (h : T.F (ex y) ≤ M *ᵥ ex y) (hn : NN M) (i : I) :
    ex y i ≤ 2 + (M *ᵥ ex y) i / ((s : ℝ) - 3 * (1/(K:ℝ))) := by
  have h0 := mv_pos hn (x := ex y) (fun j => (exp_pos _).le) i
  have he := b.exp_div_rate_le'
  have hr := b.rate_pos
  have hg := div_le_div_of_nonneg_right (h i) hr.le
  have h1 := div_nonneg h0 hr.le
  have h2 : max 1 (T.F (ex y) i / rate s K) ≤ 1 + (M *ᵥ ex y) i / rate s K :=
    max_le (le_add_of_nonneg_right h1) (hg.trans (le_add_of_nonneg_left zero_le_one))
  refine (upper_residual hy i).trans ((mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_)
  rw [mul_add,mul_one]
  refine add_le_add b.exp_tol_le ?_
  convert mul_le_mul_of_nonneg_right he h0 using 1 <;> ring

theorem low_state (b : NumericalBounds (Fintype.card I) s U K)
    (hi : T.Integral U) (hy : Approx (clipLog T.F (rate s K) C) C (tol s K) y)
    (hw : T.Wins (Below A s)) (i : I) (hiA : i ∈ A) :
    y i < cutoff (Fintype.card I) s U K := by
  obtain ⟨Z,hz,hu,hl,hg,hx⟩ := T.low_int U hi _ hw (ex y)
  let M := Z.map (Int.castRingHom ℝ)
  let R := Subtype (Seen A M)
  let v : R := ⟨i,.initial hiA⟩
  let : Nonempty R := ⟨v⟩
  let W : Matrix R R ℤ := Z.submatrix Subtype.val Subtype.val
  let N := W.map (Int.castRingHom ℝ)
  have hN : NN N := fun j k => T.nn M hl j.val k.val
  have hcard : Fintype.card R ≤ Fintype.card I := Fintype.card_subtype_le _
  have hlt : rad N < (s:ℝ) := hg
  have hgap := eigenvalue_gap_padded W s U _ (rad N) _ hcard
    (fun j k => by
      change |Z j.val k.val| ≤ _
      rw [abs_of_nonneg (hz _ _)]
      exact hu _ _) (rad_root hN) b.recip
  have hg' := hgap.resolve_left hlt.ne
  rw [abs_of_neg (sub_neg.mpr hlt)] at hg'
  have hK : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by have := b.K_ge; omega)
  have hstrict : Strict N ((s:ℝ) - 3 * (1/(K:ℝ))) :=
    (strict_iff hN).mpr (by linarith [one_div_pos.mpr hK])
  let x : R → ℝ := fun j => ex y j.val
  have hres (j : R) : x j ≤ 2 + (N *ᵥ x) j / ((s : ℝ) - 3 * (1 / (K : ℝ))) := by
    have he : (N *ᵥ x) j = (M *ᵥ ex y) j.val := seen_mul (T.nn M hl) (ex y) j
    rw [he]
    exact low_entries b hy hx (T.nn M hl) j.val
  exact exp_lt_exp.mp ((low_region_bound W _ s U K x hcard b.Ks_gt
    (fun j k => hz j.val k.val) (fun j k => hu j.val k.val)
    hstrict hres v).trans_lt b.low_lt_exp_cutoff)


lemma edge_bound (b : NumericalBounds n s U K) (hs : 1 ≤ s)
    (hy : Approx (clipLog T.F (rate s K) C) C (tol s K) y)
    {Z : Matrix I I ℤ} (hz : ∀ i j, 0 ≤ Z i j)
    (hx : Z.map (Int.castRingHom ℝ) *ᵥ ex y ≤ T.F (ex y))
    (i j : I) (h : 0 < (Z.map (Int.castRingHom ℝ)) i j) :
    y j ≤ y i + (log s + 1) := by
  have hp : 0 < Z i j := by
    change (0:ℝ) < (Z i j : ℝ) at h
    exact_mod_cast h
  have h1 : (1:ℝ) ≤ (Z i j : ℝ) := by exact_mod_cast (show 1 ≤ Z i j by omega)
  have he : ex y j ≤ T.F (ex y) i := by
    refine le_trans (b := (Z i j : ℝ) * ex y j)
      (le_mul_of_one_le_left (exp_pos _).le h1) ?_
    refine le_trans ?_ (hx i)
    exact Finset.single_le_sum (f := fun k => (Z i k : ℝ) * ex y k)
      (fun k _ => mul_nonneg (by exact_mod_cast hz i k) (exp_pos _).le) (Finset.mem_univ j)
  have hr : rate s K ≤ (s:ℝ) := sub_le_self _ (by positivity)
  have h' := edge_residual b.rate_pos hy (by exact_mod_cast hs : 1 ≤ (s:ℝ)) hr he
  linarith [b.tol_le_one]

theorem high_state (b : NumericalBounds (Fintype.card I) s U K)
    (hs : 1 ≤ s) (hi : T.Integral U) (ha : A.Nonempty)
    (hy : Approx (clipLog T.F (rate s K) (cap (Fintype.card I) s U K))
      (cap (Fintype.card I) s U K) (tol s K) y)
    (hw : ¬T.Wins (Below A s)) :
    ∃ i ∈ A, cutoff (Fintype.card I) s U K < y i := by
  by_contra! hh
  obtain ⟨Z,hz,_,hl,hg,hx⟩ := T.high_int U hi _ hw (ex y)
  let M := Z.map (Int.castRingHom ℝ)
  let R := Subtype (Seen A M)
  have hn := T.nn M hl
  obtain ⟨i,hiA⟩ := ha
  let : Nonempty R := ⟨⟨i,.initial hiA⟩⟩
  have hN : NN (onSeen A M) := fun j k => hn j.val k.val
  apply hg
  apply (strict_iff hN).mp
  refine ⟨(fun j => ex y j.val), fun j => exp_pos _, ?_⟩
  intro j
  rw [seen_mul hn]
  have hd : 0 ≤ log s + 1 := add_nonneg (log_nonneg (by exact_mod_cast hs)) zero_le_one
  have hj := seen_bound (M := M) hd hh (edge_bound b hs hy hz hx) j.property
  have huv : y j.val + tol s K < cap (Fintype.card I) s U K := by
    unfold cap
    linarith [b.tol_le_one]
  exact ((hx j.val).trans (lower_residual b.rate_pos hy huv)).trans_lt
    (mul_lt_mul_of_pos_right b.rate_mul_exp_lt (exp_pos _))


def Query (T : RowTest I) (s U : ℕ) (y : I → ℝ) : Prop :=
  let n := Fintype.card I
  let K := scaleK n s U
  let C := cap n s U K
  Approx (clipLog T.F (rate s K) C) C (tol s K) y

def boundary (I : Type) [Fintype I] (s U : ℕ) : ℝ :=
  cutoff (Fintype.card I) s U (scaleK (Fintype.card I) s U)

/-- One approximate fixed point answers every nonempty initial-set query. -/
theorem classify (hs : 1 ≤ s) (hi : T.Integral U) (ha : A.Nonempty)
    (hy : Query T s U y) :
    T.Wins (Below A s) ↔ ∀ i ∈ A, y i < boundary I s U := by
  have b := scale_bounds (Fintype.card I) s U hs
  refine ⟨fun hw => low_state b hi hy hw, ?_⟩
  intro h
  by_contra hw
  obtain ⟨i,hi',he⟩ := high_state b hs hi ha hy hw
  exact he.not_ge (h i hi').le

theorem query_exists (T : RowTest I) (s U : ℕ) (hs : 1 ≤ s) :
    ∃ y, Query T s U y := by
  have b := scale_bounds (Fintype.card I) s U hs
  exact clip_exists T.mono T.hom b.rate_pos (cap_pos b hs).le b.tol_pos.le

theorem query_nonexpanding (T : RowTest I) (s U : ℕ) (hs : 1 ≤ s) :
    let n := Fintype.card I
    let K := scaleK n s U
    Nonexpanding (clipLog T.F (rate s K) (cap n s U K)) :=
  clip_nonexpanding T.mono T.hom (scale_bounds (Fintype.card I) s U hs).rate_pos _

end Spectral
end
end

/-! ## Spectral/BranchGlobal.lean -/
section
/-!
# Branching perturbation for arbitrary finite support graphs

The same selector works simultaneously on every reachable component.
The last step identifies the threshold test for the complete reachable
matrix using the nonnegative eigenvector constructed in Spectral.Perron.
-/

noncomputable section
open scoped Classical Matrix
open Finset Relation

namespace Spectral.Branch.Law

variable {I : Type} [Fintype I] {O : I → Type} [∀ i, Fintype (O i)] (b : Law I O)

theorem survival_criterion (i : I) :
    0 < b.survival i ↔ ∃ j, b.Reach i j ∧
      (1 < rad (b.onSet (b.comp j)).mean ∨ (b.onSet (b.comp j)).Singular) := by
  rw [b.survival_reachable_iff]
  exact exists_congr fun j => and_congr_right fun _ =>
    (b.onSet _).connected_survival_pos_iff (b.connected_comp j) _

theorem extinction_iff_local_tests (i : I)
    (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * b.mean i j = z ∧ |z| ≤ (U : ℤ)) :
    b.survival i = 0 ↔ ∃ s : ∀ j, O j, ∀ j, b.Reach i j →
      rad ((b.onSet (b.comp j)).pert (eta n D U) (fun k => s k)) < 1 := by
  rw [b.extinction_components_iff]
  have he (j : I) := (b.onSet (b.comp j)).connected_extinction_iff_selection
    (b.connected_comp j) n D U ((Fintype.card_subtype_le _).trans hn)
    hD (fun k l => hM k l) ⟨j,b.comp_self j⟩
  constructor
  · intro h
    exact b.glue_selectors i (fun S u => rad ((b.onSet S).pert (eta n D U) u) < 1)
      (fun j hj => (he j).mp (h j hj))
  · rintro ⟨s,hs⟩ j hj
    exact (he j).mpr ⟨(fun k => s k), hs j hj⟩

/-- Exact test on the entire reachable restriction. There are no remaining
    connectedness, Perron vector or root-separation assumptions. The bounds
    n,D,U can be uniform across different choices of policies. -/
theorem extinction_iff_below (i : I)
    (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * b.mean i j = z ∧ |z| ≤ (U : ℤ)) :
    b.survival i = 0 ↔ ∃ s, Below {i} 1 (b.pert (eta n D U) s) := by
  rw [b.extinction_iff_local_tests i n D U hn hD hM]
  refine exists_congr fun s => ?_
  have hp := eta_pos n D U hD
  have hlt : eta n D U < 1 := (eta_le_half n D U hD).trans_lt (by norm_num)
  exact (below_scc_iff (b.pert_nn hp.le hlt.le s) (fun j k => 0 < b.mean j k)
    (b.pert_support hp hlt s) i 1).symm

open Filter Topology

/-- The threshold test is also equivalent to vanishing probability in the
    limit of the finite-generation recurrences. -/
theorem generation_tends_to_zero_iff (i : I)
    (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * b.mean i j = z ∧ |z| ≤ (U : ℤ)) :
    Tendsto (fun k => b.generation k i) atTop (𝓝 0) ↔
      ∃ s, Below {i} 1 (b.pert (eta n D U) s) := by
  rw [← b.extinction_iff_below i n D U hn hD hM]
  constructor
  · exact fun h => tendsto_nhds_unique (b.tendsto_generation i) h
  · intro h
    rw [← h]
    exact b.tendsto_generation i

/-- The probability-generating map of the offspring distributions.
    This is the extinction recurrence for the fixed policies. -/
def gen (q : I → ℝ) (i : I) : ℝ :=
  ∑ o, b.prob i o * ∏ j, q j ^ b.count i o j

lemma survival_duality (z : I → ℝ) (i : I) :
    b.H z i = 1 - b.gen (fun j => 1 - z j) i := by
  simp only [H, trial, gen, mul_sub, mul_one, sum_sub_distrib, b.total]

/-- The complementary vector is the least fixed point of the generating
    map on the unit cube, the usual algebraic definition of extinction. -/
theorem least_extinction_fixed :
    IsLeast {q : I → ℝ | (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ b.gen q = q}
      (fun i => 1 - b.survival i) := by
  refine ⟨⟨fun i => ⟨sub_nonneg.mpr (b.survival_mem i).2,
    sub_le_self _ (b.survival_mem i).1⟩, funext ?_⟩, ?_⟩
  · intro i
    have hi := b.survival_fixed i
    rw [b.survival_duality] at hi
    linarith only [hi]
  · rintro q ⟨hq, he⟩ i
    have hp : b.Post (fun j => 1 - q j) := by
      refine ⟨fun j => ⟨sub_nonneg.mpr (hq j).2, sub_le_self _ (hq j).1⟩, ?_⟩
      intro j
      rw [b.survival_duality, show (fun k => 1 - (1 - q k)) = q from
        funext fun _ => sub_sub_cancel _ _, he]
    exact sub_le_comm.mp (b.le_survival hp i)

end Spectral.Branch.Law
end
end

/-! ## Spectral/Scaling.lean -/
section
open Matrix
open scoped Classical
noncomputable section
namespace Spectral
variable {I : Type} [Fintype I] {M : Matrix I I ℝ} {A : Set I} {r c : ℝ}

/-- A strict test on the reachable submatrix, written using whole vectors. -/
theorem below_iff (hM : NN M) (ha : A.Nonempty) :
    Below A r M ↔ ∃ x : I → ℝ, ∀ i, Seen A M i →
      0 < x i ∧ (M *ᵥ x) i < r * x i := by
  obtain ⟨j,hj⟩ := ha
  let : Nonempty (Subtype (Seen A M)) := ⟨⟨j,.initial hj⟩⟩
  have hN : NN (onSeen A M) := fun i k => hM i.val k.val
  rw [Below, ← strict_iff hN]
  constructor
  · rintro ⟨v,hv,hlt⟩
    let x (i : I) := if h : Seen A M i then v ⟨i,h⟩ else 0
    have he : (fun i : Subtype (Seen A M) => x i.val) = v := by
      ext i
      simp [x,i.property]
    refine ⟨x,fun i hi => ?_⟩
    have heq := seen_mul hM x (⟨i,hi⟩ : Subtype (Seen A M))
    rw [he] at heq
    have hx : x i = v ⟨i,hi⟩ := by simp [x,hi]
    rw [hx, ← show (onSeen A M *ᵥ v) ⟨i,hi⟩ = (M *ᵥ x) i from heq]
    exact ⟨hv _,hlt _⟩
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i.val, fun i => (hx i.val i.property).1, fun i => ?_⟩
    rw [seen_mul hM]
    exact (hx _ i.property).2

omit [Fintype I] in
lemma seen_mono_support {N : Matrix I I ℝ} (h : ∀ i j, 0 < M i j → 0 < N i j)
    {i : I} (hi : Seen A M i) : Seen A N i := by
  induction hi with
  | initial h => exact .initial h
  | next _ h' ih => exact .next ih (h _ _ h')

theorem below_scale (hM : NN M) (ha : A.Nonempty) (hc : 0 < c) :
    Below A (c*r) (c • M) ↔ Below A r M := by
  have h' : NN (c • M) := fun i j => mul_nonneg hc.le (hM i j)
  have he (i) : Seen A (c • M) i ↔ Seen A M i :=
    ⟨seen_mono_support (fun _ _ h => pos_of_mul_pos_right h hc.le),
     seen_mono_support (fun _ _ h => mul_pos hc h)⟩
  rw [below_iff h' ha, below_iff hM ha]
  apply exists_congr
  intro x
  apply forall_congr'
  intro i
  rw [he, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_lt_mul_iff_right₀ hc]

lemma below_all [Nonempty I] (hM : NN M) :
    Below Set.univ r M ↔ rad M < r := by
  rw [below_iff hM Set.univ_nonempty, ← strict_iff hM]
  exact ⟨fun ⟨x,h⟩ => ⟨x,fun i => (h i (.initial trivial)).1,
    fun i => (h i (.initial trivial)).2⟩, fun ⟨x,hx,hl⟩ => ⟨x,fun i _ => ⟨hx i,hl i⟩⟩⟩

end Spectral
end
end

/-! ## Spectral/Unit.lean -/
section
/-!
# Polynomial precision on the unit cube

This interface uses an integer clipping level and an integer comparison threshold.
Rescaling gives a self-map of [-1,1]^I and a dyadic residual tolerance. No
logarithms need to be compared in order to decode a successful oracle answer.
-/

noncomputable section
namespace Spectral
open Matrix Real
open scoped Classical

variable {I : Type} {z y : I → ℝ} {n b s U : ℕ} {C : ℝ}

/-- b can be any upper bound with s + U + 1 ≤ 2^b. -/
def polyCut (n b : ℕ) : ℕ := 1 + (3 + n * n + b * n) * (n + 1)

def polyCap (n b : ℕ) : ℕ := polyCut n b + n * (b + 1) + 2

/-- Precision requested on the unit cube. -/
def unitPrecision (n b : ℕ) : ℕ := 2 + (3 + n * n + b * n) + b + polyCap n b

lemma polyCap_pos (n b : ℕ) : 0 < (polyCap n b : ℝ) := by
  unfold polyCap
  positivity

lemma cutoff_le_polyCut (hb : s + U + 1 ≤ 2 ^ b) :
    cutoff n s U (scaleK n s U) ≤ (polyCut n b : ℝ) := by
  unfold polyCut
  rw [Nat.cast_add, Nat.cast_one]
  exact cutoff_le_poly n s U b hb

lemma log_le_bits (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b) :
    log (s : ℝ) ≤ (b : ℝ) := by
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  apply (log_le_iff_le_exp hp).mpr
  calc
    _ ≤ (2 : ℝ) ^ b := by exact_mod_cast (show s ≤ 2 ^ b by omega)
    _ ≤ (exp 1) ^ b := pow_le_pow_left₀ (by norm_num)
      (by linarith only [add_one_le_exp 1]) _
    _ = _ := by rw [← exp_nat_mul, mul_one]

lemma scaled_dyadic_le_tol (n : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    ((polyCap n b : ℝ) / 2) * (1 / (2 : ℝ) ^ unitPrecision n b) ≤
      tol s (scaleK n s U) := by
  have hc : (polyCap n b : ℝ) ≤ (2 : ℝ) ^ polyCap n b := by
    exact_mod_cast (Nat.lt_two_pow_self (n := polyCap n b)).le
  apply le_trans _ (dyadic_le_tol n s U b hb)
  unfold unitPrecision
  rw [pow_add]
  have hhalf : (polyCap n b : ℝ) / 2 ≤ (2 : ℝ) ^ polyCap n b :=
    (half_le_self (by positivity : 0 ≤ (polyCap n b : ℝ))).trans hc
  refine (mul_le_mul_of_nonneg_right hhalf (by positivity : (0 : ℝ) ≤
    1 / ((2 : ℝ)^(2 + (3 + n * n + b * n) + b) * 2 ^ polyCap n b))).trans ?_
  apply le_of_eq
  field_simp

/-- The box [-1,1]^I, expressed without any choice of norm instances. -/
def unitCube (z : I → ℝ) : Prop := ∀ i, |z i| ≤ 1

/-- Decode a point on [-1,1]^I as a point on [0,C]^I. -/
def unscale (C : ℝ) (z : I → ℝ) : I → ℝ := fun i ↦ (C / 2) * (z i + 1)

/-- Encode a point on [0,C]^I as a point on [-1,1]^I. -/
def rescale (C : ℝ) (y : I → ℝ) : I → ℝ := fun i ↦ y i / (C / 2) - 1

lemma unscale_rescale (hC : 0 < C) (y : I → ℝ) :
    unscale C (rescale C y) = y := by
  funext i
  simp only [unscale, rescale, sub_add_cancel, mul_div_cancel₀ _ (half_pos hC).ne']

lemma rescale_unscale (hC : 0 < C) (z : I → ℝ) :
    rescale C (unscale C z) = z := by
  funext i
  simp only [unscale, rescale, mul_div_cancel_left₀ _ (half_pos hC).ne', add_sub_cancel_right]

lemma unscale_diff (hC : 0 < C) (z y : I → ℝ) (i : I) :
    |unscale C z i - unscale C y i| = C / 2 * |z i - y i| := by
  simp only [unscale, ← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos (half_pos hC)]

lemma unscale_box (hC : 0 < C) (hz : unitCube z) (i : I) :
    0 ≤ unscale C z i ∧ unscale C z i ≤ C := by
  obtain ⟨hl, hu⟩ := abs_le.mp (hz i)
  unfold unscale
  constructor
  · exact mul_nonneg (half_pos hC).le (by linarith)
  · have h := mul_le_mul_of_nonneg_left hu hC.le
    linarith only [h]

lemma rescale_box (hC : 0 < C) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ C) :
    unitCube (rescale C y) := by
  intro i
  obtain ⟨hl, hu⟩ := hy i
  unfold rescale
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [div_nonneg hl (half_pos hC).le]
  · have h : y i / (C / 2) ≤ 2 := (div_le_iff₀ (half_pos hC)).mpr (by linarith only [hu])
    linarith only [h]


variable [Fintype I] {T : RowTest I} {A : Set I}

/-- The normalized oracle. All parameters of the affine rescaling are rational. -/
def unitMap (T : RowTest I) (s U b : ℕ) (z : I → ℝ) : I → ℝ :=
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  rescale C (clipLog T.F (rate s (scaleK n s U)) C (unscale C z))

def UnitQuery (T : RowTest I) (s U b : ℕ) (z : I → ℝ) : Prop :=
  unitCube z ∧ ∀ i, |unitMap T s U b z i - z i| ≤
    1 / (2 : ℝ) ^ unitPrecision (Fintype.card I) b

lemma unscale_unitMap (T : RowTest I) (s U b : ℕ) (z : I → ℝ) :
    let n := Fintype.card I
    let C : ℝ := polyCap n b
    unscale C (unitMap T s U b z) =
      clipLog T.F (rate s (scaleK n s U)) C (unscale C z) :=
  unscale_rescale (polyCap_pos _ _) _

/-- In particular the normalized map is a self-map of the cube. -/
theorem unitMap_box (T : RowTest I) (s U b : ℕ) (z : I → ℝ) :
    unitCube (unitMap T s U b z) := by
  apply rescale_box (polyCap_pos _ _)
  exact clip_box _ _ (polyCap_pos _ _).le _

theorem unitMap_nonexpanding (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    Nonexpanding (unitMap T s U b) := by
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  have hC : 0 < C := polyCap_pos _ _
  have hclip := clip_nonexpanding T.mono T.hom (scale_bounds n s U hs).rate_pos C
  intro z w d hd h i
  apply le_of_mul_le_mul_left _ (half_pos hC)
  rw [← unscale_diff hC, unscale_unitMap, unscale_unitMap]
  refine hclip _ _ _ (mul_nonneg (half_pos hC).le hd) ?_ i
  intro j
  rw [unscale_diff hC]
  exact mul_le_mul_of_nonneg_left (h j) (half_pos hC).le

/-- Exact fixed point existence in the reals. The decision theorem only
needs a dyadic point with small residual. -/
theorem unit_fixed_exists (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    ∃ z, unitCube z ∧ unitMap T s U b z = z := by
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  have hC : 0 < C := polyCap_pos _ _
  obtain ⟨y, hy⟩ := clip_exists T.mono T.hom (scale_bounds n s U hs).rate_pos
    hC.le (le_refl (0 : ℝ))
  have hfix : clipLog T.F (rate s (scaleK n s U)) C y = y := by
    funext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hy i).2.2)
  refine ⟨rescale C y, rescale_box hC (fun i ↦ ⟨(hy i).1, (hy i).2.1⟩), ?_⟩
  change rescale C (clipLog T.F _ C (unscale C (rescale C y))) = rescale C y
  rw [unscale_rescale hC, hfix]

theorem unit_query_exists (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    ∃ z, UnitQuery T s U b z := by
  obtain ⟨z, hz, he⟩ := unit_fixed_exists T s U b hs
  refine ⟨z, hz, fun i ↦ ?_⟩
  rw [he, sub_self, abs_zero]
  positivity

theorem unit_query_decode (hb : s + U + 1 ≤ 2 ^ b) (hz : UnitQuery T s U b z) :
    let n := Fintype.card I
    let C : ℝ := polyCap n b
    Approx (clipLog T.F (rate s (scaleK n s U)) C) C
      (tol s (scaleK n s U)) (unscale C z) := by
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  have hC : 0 < C := polyCap_pos _ _
  intro _ _ i
  obtain ⟨hl, hu⟩ := unscale_box hC hz.1 i
  refine ⟨hl, hu, ?_⟩
  rw [← unscale_unitMap, unscale_diff hC]
  exact (mul_le_mul_of_nonneg_left (hz.2 i) (half_pos hC).le).trans
    (scaled_dyadic_le_tol n hb)


/-- A losing start set has a coordinate strictly above the enlarged
integer cutoff. This is where the extra padding in polyCap is needed. -/
private theorem high_poly (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b)
    (hi : T.Integral U) (ha : A.Nonempty)
    (hy : Approx (clipLog T.F (rate s (scaleK (Fintype.card I) s U))
      (polyCap (Fintype.card I) b)) (polyCap (Fintype.card I) b)
      (tol s (scaleK (Fintype.card I) s U)) y)
    (hw : ¬T.Wins (Below A s)) :
    ∃ i ∈ A, (polyCut (Fintype.card I) b : ℝ) < y i := by
  by_contra! hh
  have bounds := scale_bounds (Fintype.card I) s U hs
  obtain ⟨Z, hz, _, hl, hg, hx⟩ := T.high_int U hi _ hw (ex y)
  let M := Z.map (Int.castRingHom ℝ)
  let R := Subtype (Seen A M)
  have hn := T.nn M hl
  obtain ⟨i, hiA⟩ := ha
  let : Nonempty R := ⟨⟨i, .initial hiA⟩⟩
  have hN : NN (onSeen A M) := fun j k ↦ hn j.val k.val
  apply hg
  apply (strict_iff hN).mp
  refine ⟨(fun j ↦ ex y j.val), fun j ↦ exp_pos _, ?_⟩
  intro j
  rw [seen_mul hn]
  have hd : 0 ≤ log s + 1 := add_nonneg (log_nonneg (by exact_mod_cast hs)) zero_le_one
  have hj := seen_bound (M := M) hd hh (edge_bound bounds hs hy hz hx) j.property
  have hlog := mul_le_mul_of_nonneg_left (log_le_bits hs hb) (Nat.cast_nonneg (Fintype.card I))
  have huv : y j.val + tol s (scaleK (Fintype.card I) s U) <
      (polyCap (Fintype.card I) b : ℝ) := by
    unfold polyCap
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith only [hlog, hj, bounds.tol_le_one]
  exact ((hx j.val).trans (lower_residual bounds.rate_pos hy huv)).trans_lt
    (mul_lt_mul_of_pos_right bounds.rate_mul_exp_lt (exp_pos _))

/-- A single query classifies all nonempty start sets. The comparison
has integral coefficients and uses no division by the cap. -/
theorem unit_classify (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b)
    (hi : T.Integral U) (ha : A.Nonempty) (hz : UnitQuery T s U b z) :
    T.Wins (Below A s) ↔ ∀ i ∈ A,
      (polyCap (Fintype.card I) b : ℝ) * (z i + 1) < 2 * (polyCut (Fintype.card I) b : ℝ) := by
  have hy := unit_query_decode hb hz
  constructor
  · intro hw i hiA
    have hlo := (low_state (scale_bounds (Fintype.card I) s U hs) hi hy hw i hiA).trans_le
      (cutoff_le_polyCut hb)
    unfold unscale at hlo
    linarith only [hlo]
  · intro hall
    by_contra hw
    obtain ⟨i, hiA, hhi⟩ := high_poly hs hb hi ha hy hw
    unfold unscale at hhi
    linarith only [hall i hiA, hhi]


/-- The point whose ith coordinate is the dyadic integer numerator
u i divided by 2 raised to m i. Coordinates may use different precisions. -/
def readDyadic (u : I → ℤ) (m : I → ℕ) (i : I) : ℝ :=
  (u i : ℝ) / (2 : ℝ) ^ m i

/-- The decision stage, using just integer comparisons. -/
def decodeUnit (A : Finset I) (b : ℕ) (u : I → ℤ) (m : I → ℕ) : Bool :=
  @decide (∀ i ∈ A,
    (polyCap (Fintype.card I) b : ℤ) * (u i + (2 : ℤ) ^ m i) <
      2 * (polyCut (Fintype.card I) b : ℤ) * (2 : ℤ) ^ m i)
    (Finset.decidableDforallFinset (s := A))

private lemma dyadic_cmp (u : ℤ) (m c t : ℕ) :
    (c : ℝ) * ((u : ℝ) / (2 : ℝ) ^ m + 1) < 2 * (t : ℝ) ↔
      (c : ℤ) * (u + (2 : ℤ) ^ m) < 2 * (t : ℤ) * (2 : ℤ) ^ m := by
  have h : 0 < (2 : ℝ) ^ m := by positivity
  rw [div_add_one h.ne', ← mul_div_assoc, div_lt_iff₀ h]
  norm_cast

/-- End-to-end threshold decoding for a dyadic fixed-point oracle answer.
No condition on how the dyadic answer was found is used. -/
theorem unit_classify_dyadic {u : I → ℤ} {m : I → ℕ} {A : Finset I}
    (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b) (hi : T.Integral U) (ha : A.Nonempty)
    (hz : UnitQuery T s U b (readDyadic u m)) :
    T.Wins (Below (A : Set I) s) ↔ decodeUnit A b u m = true := by
  rw [unit_classify hs hb hi (A := (A : Set I)) (by exact ha) hz]
  simp only [readDyadic, Finset.mem_coe, dyadic_cmp, decodeUnit,
    decide_eq_true_eq]


omit [Fintype I] in
/-- Every point of the cube admits a finite-grid approximation in the cube.
This existential statement does not compute the underlying fixed point. -/
private lemma grid_approx (m : ℕ) (hz : unitCube z) :
    ∃ u : I → ℤ, unitCube (readDyadic u (fun _ ↦ m)) ∧
      ∀ i, |readDyadic u (fun _ ↦ m) i - z i| ≤ 1 / (2 : ℝ)^m := by
  let u (i : I) : ℤ := ⌊z i * (2 : ℝ)^m⌋
  have hp : 0 < (2 : ℝ)^m := by positivity
  have hu (i : I) : (u i : ℝ) / (2 : ℝ)^m ≤ z i :=
    (div_le_iff₀ hp).mpr (Int.floor_le _)
  refine ⟨u, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hl, hh⟩ := abs_le.mp (hz i)
    have hlo : -((2 : ℤ) ^ m) ≤ u i := by
      apply Int.le_floor.mpr
      push_cast
      simpa only [neg_mul, one_mul] using mul_le_mul_of_nonneg_right hl hp.le
    refine abs_le.mpr ⟨(le_div_iff₀ hp).mpr ?_, (hu i).trans hh⟩
    rw [neg_mul, one_mul]
    exact_mod_cast hlo
  · unfold readDyadic
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_nonpos.mpr (hu i)).trans (by positivity)
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
      have h : z i * (2 : ℝ)^m < (u i : ℝ) + 1 := Int.lt_floor_add_one _
      linarith only [h]

/-- A dyadic answer always exists with just one extra fractional bit.
This proof uses real fixed-point existence, independently of oracle runtime. -/
theorem unit_query_dyadic_exists (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    ∃ u : I → ℤ, UnitQuery T s U b
      (readDyadic u (fun _ ↦ unitPrecision (Fintype.card I) b + 1)) := by
  let k := unitPrecision (Fintype.card I) b
  obtain ⟨z, hz, he⟩ := unit_fixed_exists T s U b hs
  obtain ⟨u, hu, ha⟩ := grid_approx (k + 1) hz
  let w := readDyadic u (fun _ ↦ k + 1)
  refine ⟨u, hu, fun i ↦ ?_⟩
  have hstep := unitMap_nonexpanding T s U b hs w z _ (by positivity) ha i
  rw [he] at hstep
  apply (abs_sub_le _ (z i) _).trans
  have h' : |z i - w i| ≤ 1 / (2 : ℝ) ^ (k + 1) := by rw [abs_sub_comm]; exact ha i
  refine (add_le_add hstep h').trans ?_
  change 1 / (2 : ℝ) ^ (k + 1) + 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k
  rw [pow_succ]
  apply le_of_eq
  field_simp
  ring

end Spectral
end
end

/-! ## Spectral/BranchGame.lean -/
section
noncomputable section
open Matrix Finset
namespace Spectral.Branch

/-- Positive integer weights summing to a common denominator. Outcomes with
zero probability are omitted. -/
structure Game (I : Type) (D W : ℕ) where
  isMax : I → Bool
  actions : I → Menu
  outcomes : ∀ i, (actions i).Obj → Menu
  mass : ∀ i a, (outcomes i a).Obj → ℕ
  count : ∀ i a, (outcomes i a).Obj → I → ℕ
  positive : ∀ i a o, 0 < mass i a o
  total : ∀ i a, ∑ o, mass i a o = D
  denom : 0 < D
  bound : ∀ i a o j, count i a o j ≤ W

namespace Game
variable {I : Type} {D W : ℕ} (G : Game I D W)

abbrev Policy := ∀ i, (G.actions i).Obj

def play (p q : G.Policy) : G.Policy := fun i => if G.isMax i then q i else p i

def law (p : G.Policy) : Law I (fun i => (G.outcomes i (p i)).Obj) where
  prob i o := (G.mass i (p i) o : ℝ) / D
  count i := G.count i (p i)
  pos i o := div_pos (Nat.cast_pos.mpr (G.positive _ _ _)) (Nat.cast_pos.mpr G.denom)
  total i := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, G.total]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr G.denom).ne'

def numer (i : I) (a : (G.actions i).Obj) (j : I) :=
  ∑ o, G.mass i a o * G.count i a o j

theorem numer_le (i : I) (a : (G.actions i).Obj) (j : I) :
    G.numer i a j ≤ D * W := by
  calc
    _ ≤ ∑ o, G.mass i a o * W := Finset.sum_le_sum fun o _ =>
        Nat.mul_le_mul_left _ (G.bound i a o j)
    _ = D * W := by rw [← Finset.sum_mul, G.total]


theorem numer_eq (p : G.Policy) (i j : I) :
    (D:ℝ) * (G.law p).mean i j = G.numer i (p i) j := by
  have hd : (D:ℝ) ≠ 0 := (Nat.cast_pos.mpr G.denom).ne'
  simp only [Law.mean, Matrix.of_apply, law, numer, Finset.mul_sum, Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_congr rfl fun o _ => by field_simp

theorem data (p : G.Policy) (i j : I) :
    ∃ z : ℤ, (D:ℝ) * (G.law p).mean i j = z ∧ |z| ≤ ((D*W : ℕ):ℤ) := by
  refine ⟨(G.numer i (p i) j : ℤ), ?_, ?_⟩
  · simpa using G.numer_eq p i j
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast G.numer_le i (p i) j

variable [Fintype I]

/-- Both quantifiers range over deterministic policies that use only the type. -/
def Wins (start : I) : Prop :=
  ∃ p : G.Policy, ∀ q : G.Policy, (G.law (G.play p q)).survival start = 0

def den (n D W : ℕ) : ℕ := D * scaleK n D (D*W)

def threshold (n D W : ℕ) : ℕ := D * den n D W

lemma den_pos (n : ℕ) (hd : 0 < D) : 0 < den n D W :=
  Nat.mul_pos hd ((show 0 < 8 by decide).trans_le (scaleK_ge _ _ _))

lemma threshold_pos (n : ℕ) (hd : 0 < D) : 0 < threshold n D W :=
  Nat.mul_pos hd (den_pos n hd)

def scaledRow (i : I) (a : (G.actions i).Obj) (o : (G.outcomes i a).Obj) (j : I) : ℕ :=
  (den (Fintype.card I) D W - 1) * G.numer i a j + D * G.count i a o j

def rows : TurnRows I where
  isMax := G.isMax
  actions := G.actions
  outcomes := G.outcomes
  row i a o j := G.scaledRow i a o j
  nn _ _ _ _ := Nat.cast_nonneg _


theorem rows_integral :
    G.rows.test.Integral (threshold (Fintype.card I) D W * W) := by
  apply TurnRows.integral
  intro i a o j
  let v := G.scaledRow i a o j
  refine ⟨⟨(v:ℤ),by change (v:ℝ) = ((v:ℤ):ℝ); simp⟩,?_⟩
  change (v:ℝ) ≤ _
  have hn := den_pos (W := W) (Fintype.card I) G.denom
  let E := den (Fintype.card I) D W
  have hv : v ≤ threshold (Fintype.card I) D W * W := by
    calc
      _ ≤ (E-1)*(D*W) + D*W := Nat.add_le_add
        (Nat.mul_le_mul_left (E-1) (G.numer_le i a j)) (Nat.mul_le_mul_left D (G.bound i a o j))
      _ = (E-1+1)*(D*W) := by rw [add_mul,one_mul]
      _ = _ := by
        rw [Nat.sub_add_cancel hn]
        unfold threshold
        change E * (D * W) = D * E * W
        ring
  exact_mod_cast hv

theorem rows_eq (p : G.Policy) (k : G.rows.Selector p) :
    G.rows.mat p k = (threshold (Fintype.card I) D W : ℝ) •
      (G.law p).pert (eta (Fintype.card I) D (D*W)) k := by
  let n := Fintype.card I
  let E := den n D W
  have hE : 1 ≤ E := den_pos n G.denom
  have he : (E:ℝ) ≠ 0 := by positivity
  have heq : eta n D (D*W) = 1 / (E:ℝ) := by simp [eta,E,den]
  ext i j
  change (((E-1) * G.numer i (p i) j + D * G.count i (p i) (k i) j : ℕ) : ℝ) =
      ((D*E : ℕ):ℝ) * ((1-eta n D (D*W)) * (G.law p).mean i j +
        eta n D (D*W) * G.count i (p i) (k i) j)
  rw [heq,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hE,Nat.cast_one,Nat.cast_mul,
    Nat.cast_mul,← G.numer_eq p i j]
  field_simp


theorem fixed_pair (p : G.Policy) (i : I) :
    (G.law p).survival i = 0 ↔
    ∃ k : G.rows.Selector p,
      Below {i} (threshold (Fintype.card I) D W) (G.rows.mat p k) := by
  let n := Fintype.card I
  rw [(G.law p).extinction_iff_below i n D (D*W) le_rfl G.denom (G.data p)]
  apply exists_congr
  intro k
  erw [G.rows_eq p k]
  have ht : 0 < (threshold n D W : ℝ) :=
    Nat.cast_pos.mpr (threshold_pos n G.denom)
  have hn := (G.law p).pert_nn (eta_pos n D (D*W) G.denom).le
    ((eta_le_half n D (D*W) G.denom).trans (by norm_num)) k
  simpa only [mul_one] using (below_scale (r := 1) hn (Set.singleton_nonempty i) ht).symm

theorem wins_iff (i : I) :
    G.Wins i ↔ G.rows.test.Wins (Below {i} (threshold (Fintype.card I) D W)) :=
  exists_congr fun p => forall_congr' fun q => G.fixed_pair (G.play p q) i

open Filter Topology

theorem wins_iff_limit (i : I) :
    G.Wins i ↔ ∃ p : G.Policy, ∀ q : G.Policy,
      Tendsto (fun n => (G.law (G.play p q)).generation n i) atTop (𝓝 0) := by
  apply exists_congr
  intro p
  apply forall_congr'
  intro q
  have h := (G.law (G.play p q)).tendsto_generation i
  exact ⟨fun e => e ▸ h, fun h' => tendsto_nhds_unique h h'⟩

theorem branching_iff (i : I) {y : I → ℝ}
    (hy : Query G.rows.test (threshold (Fintype.card I) D W)
      (threshold (Fintype.card I) D W * W) y) :
    G.Wins i ↔ y i < boundary I (threshold (Fintype.card I) D W)
      (threshold (Fintype.card I) D W * W) := by
  rw [G.wins_iff, classify (threshold_pos _ G.denom) G.rows_integral (Set.singleton_nonempty i) hy]
  simp

end Game
end Spectral.Branch
end
end

/-! ## Spectral/Entropy.lean -/
section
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
end
end

/-! ## Spectral/Precision.lean -/
section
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
end
end

/-! ## Spectral/Results.lean -/
section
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
end

/-! ## Interface and kernel axiom report -/
open Spectral
#check Spectral.entropy_decode
#check Spectral.Branch.Game.branching_decode
#check Spectral.Branch.Law.extinction_iff_below
#check Spectral.unit_classify_dyadic
#check Spectral.unit_query_dyadic_exists

#print axioms Spectral.perron
#print axioms Spectral.rad_eq_spectralRadius
#print axioms Spectral.eigenvalue_gap_padded
#print axioms Spectral.low_region_bound
#print axioms Spectral.classify
#print axioms Spectral.unitMap_nonexpanding
#print axioms Spectral.unitMap_box
#print axioms Spectral.unit_query_dyadic_exists
#print axioms Spectral.unit_classify_dyadic
#print axioms Spectral.entropy_decode
#print axioms Spectral.Branch.Law.tendsto_generation
#print axioms Spectral.Branch.Law.survival_criterion
#print axioms Spectral.Branch.Law.connected_perturbation_iff
#print axioms Spectral.Branch.Law.extinction_iff_below
#print axioms Spectral.Branch.Law.least_extinction_fixed
#print axioms Spectral.Branch.Game.branching_bits
#print axioms Spectral.Branch.Game.branching_decode
#print axioms Spectral.unit_oracle_precision
