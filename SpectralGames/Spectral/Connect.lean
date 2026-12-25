import Spectral.Perron
import Spectral.Branch
import Spectral.Gap
import Spectral.Bounds

/-!
A connected support forces the nonnegative Perron witnesses to be strictly
positive. This file discharges the eigenvector and spectral-gap hypotheses
in the branching-process classification on each connected block.
-/

open Matrix Finset

namespace Spectral.Branch

variable {I : Type} [Fintype I] {M : Matrix I I ℝ}

omit [Fintype I] in
lemma Connected.transpose (hc : Connected M) : Connected Mᵀ := by
  rintro S ⟨i, hi⟩ hS k
  by_contra hk
  apply (hc (fun j => ¬ S j) ⟨k, hk⟩ _ i) hi
  exact fun p q hp hpq hq => hp (hS q p hq hpq)

/-- In a connected block, the zero coordinates in a nonnegative Perron
    vector would be closed under successors and hence fill the whole block. -/
theorem rightPF [Nonempty I] (h : NN M) (hc : Connected M) : RightPF M (rad M) := by
  obtain ⟨v, hv, hsum, he⟩ := perron h
  refine ⟨v, ?_, fun i => congrFun he i⟩
  have hclosed (i j : I) (hi : v i = 0) (hij : 0 < M i j) : v j = 0 := by
    have hrow : (M *ᵥ v) i = 0 := by rw [he, Pi.smul_apply, hi, smul_zero]
    have hle : M i j * v j ≤ (M *ᵥ v) i :=
      Finset.single_le_sum (f := fun k => M i k * v k)
        (fun k _ => mul_nonneg (h i k) (hv k)) (mem_univ j)
    exact (hv j).eq_of_not_lt (fun hj => (mul_pos hij hj).not_ge (hle.trans_eq hrow)) |>.symm
  intro i
  apply (hv i).lt_of_ne
  intro hi
  have hzero := hc (fun j => v j = 0) ⟨i, hi.symm⟩ hclosed
  rw [Finset.sum_eq_zero (fun j _ => hzero j)] at hsum
  exact zero_ne_one hsum

theorem leftPF [Nonempty I] (h : NN M) (hc : Connected M) : LeftPF M (rad M) := by
  obtain ⟨v, hv, he⟩ := rightPF (M := Mᵀ) (fun i j => h j i) hc.transpose
  rw [rad_transpose h] at he
  refine ⟨v, hv, ?_⟩
  intro j
  rw [← he j]
  exact sum_congr rfl fun i _ => mul_comm _ _

noncomputable def eta (n D U : ℕ) : ℝ := 1 / ((D : ℝ) * (scaleK n D U : ℝ))

lemma eta_pos (n D U : ℕ) (hD : 0 < D) : 0 < eta n D U := by
  have hk : 0 < scaleK n D U := (by norm_num : 0 < 8).trans_le (scaleK_ge n D U)
  unfold eta
  positivity

lemma eta_le_half (n D U : ℕ) (hD : 0 < D) : eta n D U ≤ 1/2 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hK : (8 : ℝ) ≤ scaleK n D U := by exact_mod_cast scaleK_ge n D U
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    ((by linarith only [hK] : (2 : ℝ) ≤ scaleK n D U).trans
      (le_mul_of_one_le_left (by positivity) hD1))

/-- If D M has integral entries of absolute value at most U, the
    supercritical Perron value of a nonnegative M stays above 1 + 4η.
    n can be the size of the larger ambient instance. -/
theorem scaled_rad_gap [Nonempty I] (h : NN M) (n D U : ℕ)
    (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * M i j = z ∧ |z| ≤ (U : ℤ))
    (hr : 1 < rad M) : 1 + 4 * eta n D U < rad M := by
  classical
  choose f hf hbound using hM
  let A : Matrix I I ℤ := Matrix.of f
  have hA : A.map (Int.castRingHom ℝ) = (D : ℝ) • M := by
    ext i j
    exact (hf i j).symm
  obtain ⟨v, _, hsum, he⟩ := perron h
  have hroot : (Matrix.scalar I ((D : ℝ) * rad M) - A.map (Int.castRingHom ℝ)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, fun h0 => ?_, ?_⟩
    · simp [h0] at hsum
    · rw [hA, Matrix.sub_mulVec, Matrix.smul_mulVec, he, Matrix.scalar_apply,
        sub_eq_zero, smul_smul]
      ext i
      rw [Matrix.mulVec_diagonal]
      rfl
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hcrit : (D : ℝ) < D * rad M := lt_mul_of_one_lt_right hD' hr
  have hgap := eigenvalue_gap_padded A D U n ((D : ℝ) * rad M)
    (1 / (scaleK n D U : ℝ)) hn hbound hroot (scale_bounds n D U hD).recip
  have hgap' := hgap.resolve_left hcrit.ne'
  rw [abs_of_pos (sub_pos.mpr hcrit)] at hgap'
  have hid : (D : ℝ) * eta n D U = 1 / (scaleK n D U : ℝ) := by
    unfold eta
    have hk : 0 < scaleK n D U := (by norm_num : 0 < 8).trans_le (scaleK_ge n D U)
    field_simp
  apply lt_of_mul_lt_mul_left _ hD'.le
  linarith only [hgap', hid]

namespace Law
variable {O : I → Type} [∀ i, Fintype (O i)] (b : Law I O)

omit [Fintype I] in
lemma pert_nn {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (s : ∀ i, O i) : NN (b.pert t s) := by
  intro i j
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (b.mean_nonneg i j))
    (mul_nonneg ht (Nat.cast_nonneg _))

omit [Fintype I] in
lemma pert_connected (hc : Connected b.mean)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (s : ∀ i, O i) : Connected (b.pert t s) := by
  intro S hS hclosed
  exact hc S hS (fun i j hi hij => hclosed i j hi ((b.pert_support ht ht' s i j).mpr hij))

lemma selector_leftPF [Nonempty I] (hc : Connected b.mean)
    (n D U : ℕ) (hD : 0 < D) (s : ∀ i, O i) :
    LeftPF (b.pert (eta n D U) s) (rad (b.pert (eta n D U) s)) := by
  have hp := eta_pos n D U hD
  have hlt : eta n D U < 1 := (eta_le_half n D U hD).trans_lt (by norm_num)
  exact leftPF (b.pert_nn hp.le hlt.le s) (b.pert_connected hc hp hlt s)

/-- The connected-block criterion with no external eigenvector hypotheses. -/
theorem connected_survival_pos_iff (hc : Connected b.mean) (i : I) :
    0 < b.survival i ↔ 1 < rad b.mean ∨ b.Singular := by
  let : Nonempty I := ⟨i⟩
  exact b.survival_pos_iff hc (leftPF b.mean_nonneg hc) (rightPF b.mean_nonneg hc) i

/-- The perturbation lemma for connected support with a common numerical
    scale for every principal block of size at most n. -/
theorem connected_perturbation_iff [Nonempty I] (hc : Connected b.mean)
    (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * b.mean i j = z ∧ |z| ≤ (U : ℤ)) :
    (∃ s, rad (b.pert (eta n D U) s) < 1) ↔ rad b.mean ≤ 1 ∧ ¬ b.Singular :=
  b.perturbation_iff hc (rightPF b.mean_nonneg hc)
    (eta_pos n D U hD) (eta_le_half n D U hD)
    (scaled_rad_gap b.mean_nonneg n D U hn hD hM)
    (fun s => rad (b.pert (eta n D U) s)) (b.selector_leftPF hc n D U hD)

/-- Zero greatest survival fixed point at a given type in a connected
    block is equivalent to strict subcriticality for at least one selector.
    The only numerical data required are a common denominator D, the
    bound U on scaled entries, and an upper bound n on the number of types. -/
theorem connected_extinction_iff_selection (hc : Connected b.mean)
    (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * b.mean i j = z ∧ |z| ≤ (U : ℤ)) (i : I) :
    b.survival i = 0 ↔ ∃ s, rad (b.pert (eta n D U) s) < 1 := by
  let : Nonempty I := ⟨i⟩
  exact b.extinction_iff_selection hc (leftPF b.mean_nonneg hc) (rightPF b.mean_nonneg hc)
    (eta_pos n D U hD) (eta_le_half n D U hD) (scaled_rad_gap b.mean_nonneg n D U hn hD hM)
    (fun s => rad (b.pert (eta n D U) s)) (b.selector_leftPF hc n D U hD) i

end Law
end Spectral.Branch

