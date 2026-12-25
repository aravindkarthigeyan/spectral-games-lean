import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

