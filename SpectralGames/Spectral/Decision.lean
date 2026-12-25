import Spectral.Reach
import Spectral.LogMap
import Spectral.Perron
import Spectral.Rows
import Spectral.Gap
import Spectral.Bounds
import Spectral.Inverse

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

