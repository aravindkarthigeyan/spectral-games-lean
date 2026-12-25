import Spectral.Decision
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
