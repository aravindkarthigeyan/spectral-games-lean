import Spectral.Perron
import Spectral.Reach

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

