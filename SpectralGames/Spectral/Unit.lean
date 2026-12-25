import Spectral.Decision

/-!
# Polynomial precision on the unit cube

This interface uses an integer clipping level and an integer comparison threshold.
Rescaling gives a self-map of [-1,1]^I and a dyadic residual tolerance. No
logarithms need to be compared in order to decode a successful oracle answer.
-/

noncomputable section
namespace Spectral
open Matrix Real
open scoped Classical

variable {I : Type} {z y : I → ℝ} {n b s U : ℕ} {C : ℝ}

/-- b can be any upper bound with s + U + 1 ≤ 2^b. -/
def polyCut (n b : ℕ) : ℕ := 1 + (3 + n * n + b * n) * (n + 1)

def polyCap (n b : ℕ) : ℕ := polyCut n b + n * (b + 1) + 2

/-- Precision requested on the unit cube. -/
def unitPrecision (n b : ℕ) : ℕ := 2 + (3 + n * n + b * n) + b + polyCap n b

lemma polyCap_pos (n b : ℕ) : 0 < (polyCap n b : ℝ) := by
  unfold polyCap
  positivity

lemma cutoff_le_polyCut (hb : s + U + 1 ≤ 2 ^ b) :
    cutoff n s U (scaleK n s U) ≤ (polyCut n b : ℝ) := by
  unfold polyCut
  rw [Nat.cast_add, Nat.cast_one]
  exact cutoff_le_poly n s U b hb

lemma log_le_bits (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b) :
    log (s : ℝ) ≤ (b : ℝ) := by
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  apply (log_le_iff_le_exp hp).mpr
  calc
    _ ≤ (2 : ℝ) ^ b := by exact_mod_cast (show s ≤ 2 ^ b by omega)
    _ ≤ (exp 1) ^ b := pow_le_pow_left₀ (by norm_num)
      (by linarith only [add_one_le_exp 1]) _
    _ = _ := by rw [← exp_nat_mul, mul_one]

lemma scaled_dyadic_le_tol (n : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    ((polyCap n b : ℝ) / 2) * (1 / (2 : ℝ) ^ unitPrecision n b) ≤
      tol s (scaleK n s U) := by
  have hc : (polyCap n b : ℝ) ≤ (2 : ℝ) ^ polyCap n b := by
    exact_mod_cast (Nat.lt_two_pow_self (n := polyCap n b)).le
  apply le_trans _ (dyadic_le_tol n s U b hb)
  unfold unitPrecision
  rw [pow_add]
  have hhalf : (polyCap n b : ℝ) / 2 ≤ (2 : ℝ) ^ polyCap n b :=
    (half_le_self (by positivity : 0 ≤ (polyCap n b : ℝ))).trans hc
  refine (mul_le_mul_of_nonneg_right hhalf (by positivity : (0 : ℝ) ≤
    1 / ((2 : ℝ)^(2 + (3 + n * n + b * n) + b) * 2 ^ polyCap n b))).trans ?_
  apply le_of_eq
  field_simp

/-- The box [-1,1]^I, expressed without any choice of norm instances. -/
def unitCube (z : I → ℝ) : Prop := ∀ i, |z i| ≤ 1

/-- Decode a point on [-1,1]^I as a point on [0,C]^I. -/
def unscale (C : ℝ) (z : I → ℝ) : I → ℝ := fun i ↦ (C / 2) * (z i + 1)

/-- Encode a point on [0,C]^I as a point on [-1,1]^I. -/
def rescale (C : ℝ) (y : I → ℝ) : I → ℝ := fun i ↦ y i / (C / 2) - 1

lemma unscale_rescale (hC : 0 < C) (y : I → ℝ) :
    unscale C (rescale C y) = y := by
  funext i
  simp only [unscale, rescale, sub_add_cancel, mul_div_cancel₀ _ (half_pos hC).ne']

lemma rescale_unscale (hC : 0 < C) (z : I → ℝ) :
    rescale C (unscale C z) = z := by
  funext i
  simp only [unscale, rescale, mul_div_cancel_left₀ _ (half_pos hC).ne', add_sub_cancel_right]

lemma unscale_diff (hC : 0 < C) (z y : I → ℝ) (i : I) :
    |unscale C z i - unscale C y i| = C / 2 * |z i - y i| := by
  simp only [unscale, ← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos (half_pos hC)]

lemma unscale_box (hC : 0 < C) (hz : unitCube z) (i : I) :
    0 ≤ unscale C z i ∧ unscale C z i ≤ C := by
  obtain ⟨hl, hu⟩ := abs_le.mp (hz i)
  unfold unscale
  constructor
  · exact mul_nonneg (half_pos hC).le (by linarith)
  · have h := mul_le_mul_of_nonneg_left hu hC.le
    linarith only [h]

lemma rescale_box (hC : 0 < C) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ C) :
    unitCube (rescale C y) := by
  intro i
  obtain ⟨hl, hu⟩ := hy i
  unfold rescale
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [div_nonneg hl (half_pos hC).le]
  · have h : y i / (C / 2) ≤ 2 := (div_le_iff₀ (half_pos hC)).mpr (by linarith only [hu])
    linarith only [h]


variable [Fintype I] {T : RowTest I} {A : Set I}

/-- The normalized oracle. All parameters of the affine rescaling are rational. -/
def unitMap (T : RowTest I) (s U b : ℕ) (z : I → ℝ) : I → ℝ :=
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  rescale C (clipLog T.F (rate s (scaleK n s U)) C (unscale C z))

def UnitQuery (T : RowTest I) (s U b : ℕ) (z : I → ℝ) : Prop :=
  unitCube z ∧ ∀ i, |unitMap T s U b z i - z i| ≤
    1 / (2 : ℝ) ^ unitPrecision (Fintype.card I) b

lemma unscale_unitMap (T : RowTest I) (s U b : ℕ) (z : I → ℝ) :
    let n := Fintype.card I
    let C : ℝ := polyCap n b
    unscale C (unitMap T s U b z) =
      clipLog T.F (rate s (scaleK n s U)) C (unscale C z) :=
  unscale_rescale (polyCap_pos _ _) _

/-- In particular the normalized map is a self-map of the cube. -/
theorem unitMap_box (T : RowTest I) (s U b : ℕ) (z : I → ℝ) :
    unitCube (unitMap T s U b z) := by
  apply rescale_box (polyCap_pos _ _)
  exact clip_box _ _ (polyCap_pos _ _).le _

theorem unitMap_nonexpanding (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    Nonexpanding (unitMap T s U b) := by
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  have hC : 0 < C := polyCap_pos _ _
  have hclip := clip_nonexpanding T.mono T.hom (scale_bounds n s U hs).rate_pos C
  intro z w d hd h i
  apply le_of_mul_le_mul_left _ (half_pos hC)
  rw [← unscale_diff hC, unscale_unitMap, unscale_unitMap]
  refine hclip _ _ _ (mul_nonneg (half_pos hC).le hd) ?_ i
  intro j
  rw [unscale_diff hC]
  exact mul_le_mul_of_nonneg_left (h j) (half_pos hC).le

/-- Exact fixed point existence in the reals. The decision theorem only
needs a dyadic point with small residual. -/
theorem unit_fixed_exists (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    ∃ z, unitCube z ∧ unitMap T s U b z = z := by
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  have hC : 0 < C := polyCap_pos _ _
  obtain ⟨y, hy⟩ := clip_exists T.mono T.hom (scale_bounds n s U hs).rate_pos
    hC.le (le_refl (0 : ℝ))
  have hfix : clipLog T.F (rate s (scaleK n s U)) C y = y := by
    funext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hy i).2.2)
  refine ⟨rescale C y, rescale_box hC (fun i ↦ ⟨(hy i).1, (hy i).2.1⟩), ?_⟩
  change rescale C (clipLog T.F _ C (unscale C (rescale C y))) = rescale C y
  rw [unscale_rescale hC, hfix]

theorem unit_query_exists (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    ∃ z, UnitQuery T s U b z := by
  obtain ⟨z, hz, he⟩ := unit_fixed_exists T s U b hs
  refine ⟨z, hz, fun i ↦ ?_⟩
  rw [he, sub_self, abs_zero]
  positivity

theorem unit_query_decode (hb : s + U + 1 ≤ 2 ^ b) (hz : UnitQuery T s U b z) :
    let n := Fintype.card I
    let C : ℝ := polyCap n b
    Approx (clipLog T.F (rate s (scaleK n s U)) C) C
      (tol s (scaleK n s U)) (unscale C z) := by
  let n := Fintype.card I
  let C : ℝ := polyCap n b
  have hC : 0 < C := polyCap_pos _ _
  intro _ _ i
  obtain ⟨hl, hu⟩ := unscale_box hC hz.1 i
  refine ⟨hl, hu, ?_⟩
  rw [← unscale_unitMap, unscale_diff hC]
  exact (mul_le_mul_of_nonneg_left (hz.2 i) (half_pos hC).le).trans
    (scaled_dyadic_le_tol n hb)


/-- A losing start set has a coordinate strictly above the enlarged
integer cutoff. This is where the extra padding in polyCap is needed. -/
private theorem high_poly (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b)
    (hi : T.Integral U) (ha : A.Nonempty)
    (hy : Approx (clipLog T.F (rate s (scaleK (Fintype.card I) s U))
      (polyCap (Fintype.card I) b)) (polyCap (Fintype.card I) b)
      (tol s (scaleK (Fintype.card I) s U)) y)
    (hw : ¬T.Wins (Below A s)) :
    ∃ i ∈ A, (polyCut (Fintype.card I) b : ℝ) < y i := by
  by_contra! hh
  have bounds := scale_bounds (Fintype.card I) s U hs
  obtain ⟨Z, hz, _, hl, hg, hx⟩ := T.high_int U hi _ hw (ex y)
  let M := Z.map (Int.castRingHom ℝ)
  let R := Subtype (Seen A M)
  have hn := T.nn M hl
  obtain ⟨i, hiA⟩ := ha
  let : Nonempty R := ⟨⟨i, .initial hiA⟩⟩
  have hN : NN (onSeen A M) := fun j k ↦ hn j.val k.val
  apply hg
  apply (strict_iff hN).mp
  refine ⟨(fun j ↦ ex y j.val), fun j ↦ exp_pos _, ?_⟩
  intro j
  rw [seen_mul hn]
  have hd : 0 ≤ log s + 1 := add_nonneg (log_nonneg (by exact_mod_cast hs)) zero_le_one
  have hj := seen_bound (M := M) hd hh (edge_bound bounds hs hy hz hx) j.property
  have hlog := mul_le_mul_of_nonneg_left (log_le_bits hs hb) (Nat.cast_nonneg (Fintype.card I))
  have huv : y j.val + tol s (scaleK (Fintype.card I) s U) <
      (polyCap (Fintype.card I) b : ℝ) := by
    unfold polyCap
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith only [hlog, hj, bounds.tol_le_one]
  exact ((hx j.val).trans (lower_residual bounds.rate_pos hy huv)).trans_lt
    (mul_lt_mul_of_pos_right bounds.rate_mul_exp_lt (exp_pos _))

/-- A single query classifies all nonempty start sets. The comparison
has integral coefficients and uses no division by the cap. -/
theorem unit_classify (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b)
    (hi : T.Integral U) (ha : A.Nonempty) (hz : UnitQuery T s U b z) :
    T.Wins (Below A s) ↔ ∀ i ∈ A,
      (polyCap (Fintype.card I) b : ℝ) * (z i + 1) < 2 * (polyCut (Fintype.card I) b : ℝ) := by
  have hy := unit_query_decode hb hz
  constructor
  · intro hw i hiA
    have hlo := (low_state (scale_bounds (Fintype.card I) s U hs) hi hy hw i hiA).trans_le
      (cutoff_le_polyCut hb)
    unfold unscale at hlo
    linarith only [hlo]
  · intro hall
    by_contra hw
    obtain ⟨i, hiA, hhi⟩ := high_poly hs hb hi ha hy hw
    unfold unscale at hhi
    linarith only [hall i hiA, hhi]


/-- The point whose ith coordinate is the dyadic integer numerator
u i divided by 2 raised to m i. Coordinates may use different precisions. -/
def readDyadic (u : I → ℤ) (m : I → ℕ) (i : I) : ℝ :=
  (u i : ℝ) / (2 : ℝ) ^ m i

/-- The decision stage, using just integer comparisons. -/
def decodeUnit (A : Finset I) (b : ℕ) (u : I → ℤ) (m : I → ℕ) : Bool :=
  @decide (∀ i ∈ A,
    (polyCap (Fintype.card I) b : ℤ) * (u i + (2 : ℤ) ^ m i) <
      2 * (polyCut (Fintype.card I) b : ℤ) * (2 : ℤ) ^ m i)
    (Finset.decidableDforallFinset (s := A))

private lemma dyadic_cmp (u : ℤ) (m c t : ℕ) :
    (c : ℝ) * ((u : ℝ) / (2 : ℝ) ^ m + 1) < 2 * (t : ℝ) ↔
      (c : ℤ) * (u + (2 : ℤ) ^ m) < 2 * (t : ℤ) * (2 : ℤ) ^ m := by
  have h : 0 < (2 : ℝ) ^ m := by positivity
  rw [div_add_one h.ne', ← mul_div_assoc, div_lt_iff₀ h]
  norm_cast

/-- End-to-end threshold decoding for a dyadic fixed-point oracle answer.
No condition on how the dyadic answer was found is used. -/
theorem unit_classify_dyadic {u : I → ℤ} {m : I → ℕ} {A : Finset I}
    (hs : 1 ≤ s) (hb : s + U + 1 ≤ 2 ^ b) (hi : T.Integral U) (ha : A.Nonempty)
    (hz : UnitQuery T s U b (readDyadic u m)) :
    T.Wins (Below (A : Set I) s) ↔ decodeUnit A b u m = true := by
  rw [unit_classify hs hb hi (A := (A : Set I)) (by exact ha) hz]
  simp only [readDyadic, Finset.mem_coe, dyadic_cmp, decodeUnit,
    decide_eq_true_eq]


omit [Fintype I] in
/-- Every point of the cube admits a finite-grid approximation in the cube.
This existential statement does not compute the underlying fixed point. -/
private lemma grid_approx (m : ℕ) (hz : unitCube z) :
    ∃ u : I → ℤ, unitCube (readDyadic u (fun _ ↦ m)) ∧
      ∀ i, |readDyadic u (fun _ ↦ m) i - z i| ≤ 1 / (2 : ℝ)^m := by
  let u (i : I) : ℤ := ⌊z i * (2 : ℝ)^m⌋
  have hp : 0 < (2 : ℝ)^m := by positivity
  have hu (i : I) : (u i : ℝ) / (2 : ℝ)^m ≤ z i :=
    (div_le_iff₀ hp).mpr (Int.floor_le _)
  refine ⟨u, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hl, hh⟩ := abs_le.mp (hz i)
    have hlo : -((2 : ℤ) ^ m) ≤ u i := by
      apply Int.le_floor.mpr
      push_cast
      simpa only [neg_mul, one_mul] using mul_le_mul_of_nonneg_right hl hp.le
    refine abs_le.mpr ⟨(le_div_iff₀ hp).mpr ?_, (hu i).trans hh⟩
    rw [neg_mul, one_mul]
    exact_mod_cast hlo
  · unfold readDyadic
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_nonpos.mpr (hu i)).trans (by positivity)
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
      have h : z i * (2 : ℝ)^m < (u i : ℝ) + 1 := Int.lt_floor_add_one _
      linarith only [h]

/-- A dyadic answer always exists with just one extra fractional bit.
This proof uses real fixed-point existence, independently of oracle runtime. -/
theorem unit_query_dyadic_exists (T : RowTest I) (s U b : ℕ) (hs : 1 ≤ s) :
    ∃ u : I → ℤ, UnitQuery T s U b
      (readDyadic u (fun _ ↦ unitPrecision (Fintype.card I) b + 1)) := by
  let k := unitPrecision (Fintype.card I) b
  obtain ⟨z, hz, he⟩ := unit_fixed_exists T s U b hs
  obtain ⟨u, hu, ha⟩ := grid_approx (k + 1) hz
  let w := readDyadic u (fun _ ↦ k + 1)
  refine ⟨u, hu, fun i ↦ ?_⟩
  have hstep := unitMap_nonexpanding T s U b hs w z _ (by positivity) ha i
  rw [he] at hstep
  apply (abs_sub_le _ (z i) _).trans
  have h' : |z i - w i| ≤ 1 / (2 : ℝ) ^ (k + 1) := by rw [abs_sub_comm]; exact ha i
  refine (add_le_add hstep h').trans ?_
  change 1 / (2 : ℝ) ^ (k + 1) + 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k
  rw [pow_succ]
  apply le_of_eq
  field_simp
  ring

end Spectral

