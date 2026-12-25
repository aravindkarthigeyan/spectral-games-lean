import Spectral.Scaling
import Spectral.BranchGlobal
import Spectral.BranchLimit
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

