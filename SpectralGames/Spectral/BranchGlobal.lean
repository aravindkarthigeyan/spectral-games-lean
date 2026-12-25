import Spectral.BranchSCC
import Spectral.Connect
import Spectral.Blocks
import Spectral.BranchLimit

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
