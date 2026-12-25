import Spectral.Branch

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

