import Spectral.Base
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
