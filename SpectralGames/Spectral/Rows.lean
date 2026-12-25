import Spectral.Base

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

