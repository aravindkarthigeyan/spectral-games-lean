import Spectral.Branch
import Spectral.Base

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

