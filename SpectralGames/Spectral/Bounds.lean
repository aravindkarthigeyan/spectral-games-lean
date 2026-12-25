import Spectral.Base

/-!
Natural-log numerical bounds for the spectral threshold reduction.
The arithmetic is over the reals except for the size and scale parameters.
-/

namespace Spectral

def scaleK (n s U : ℕ) : ℕ := 8 * n.factorial * (s + U + 1) ^ n

noncomputable def rate (s K : ℕ) : ℝ := (s : ℝ) - 2 / (K : ℝ)

noncomputable def tol (s K : ℕ) : ℝ := 1 / (4 * (K : ℝ) * (s + 1))

noncomputable def cutoff (n s U K : ℕ) : ℝ :=
  1 + Real.log (2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n)

/-- The complete numerical interface for the log formulation. -/
structure NumericalBounds (n s U K : ℕ) : Prop where
  K_ge : 8 ≤ K
  Ks_gt : 3 < K * s
  rate_pos : 0 < rate s K
  tol_pos : 0 < tol s K
  tol_le_one : tol s K ≤ 1
  exp_tol_le : Real.exp (tol s K) ≤ 2
  rate_mul_exp_lt : rate s K * Real.exp (tol s K) < (s : ℝ)
  exp_div_rate_le : Real.exp (tol s K) / rate s K ≤ (K : ℝ) / ((K : ℝ) * s - 3)
  exp_div_rate_le' : Real.exp (tol s K) / rate s K ≤ 1 / ((s : ℝ) - 3 * (1 / (K : ℝ)))
  recip : 1 / (K : ℝ) = 1 / (8 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n)
  cutoff_pos : 0 < cutoff n s U K
  bound_lt_exp_cutoff :
    2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n < Real.exp (cutoff n s U K)
  low_lt_exp_cutoff :
    2 * ((n.factorial : ℝ) * ((s : ℝ) + U + 1)^n) * (K : ℝ)^n < Real.exp (cutoff n s U K)

lemma scaleK_ge (n s U : ℕ) : 8 ≤ scaleK n s U := by
  exact (Nat.le_mul_of_pos_right 8 (Nat.factorial_pos n)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))

lemma scaleK_cast (n s U : ℕ) :
    (scaleK n s U : ℝ) = 8 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n := by
  simp [scaleK]

lemma one_le_cutoff_argument (n s U K : ℕ) (hK : 1 ≤ K) :
    1 ≤ 2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hf)
      (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))) (one_le_pow₀ hk)

lemma cutoff_pos (n s U K : ℕ) (hK : 1 ≤ K) : 0 < cutoff n s U K := by
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg (one_le_cutoff_argument n s U K hK))

lemma bound_lt_exp_cutoff (n s U K : ℕ) (hK : 1 ≤ K) :
    2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n * (K : ℝ)^n < Real.exp (cutoff n s U K) := by
  exact (Real.log_lt_iff_lt_exp (zero_lt_one.trans_le
    (one_le_cutoff_argument n s U K hK))).mp (lt_add_of_pos_left _ zero_lt_one)

/-- Both factors used by the decision test have enough slack. We use
    exp(t) ≤ 1 + 2t and 2ts < 1/K with t = tol s K. -/
theorem numerical_bounds (n s U K : ℕ) (hs : 1 ≤ s) (heq : K = scaleK n s U) :
    NumericalBounds n s U K := by
  have hK : 8 ≤ K := heq.symm ▸ scaleK_ge n s U
  have hK1 : 1 ≤ K := by omega
  have hKs : 3 < K * s := lt_of_lt_of_le (by omega : 3 < K)
    (Nat.le_mul_of_pos_right _ hs)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hk : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < K := by positivity
  have hksp : (0 : ℝ) < (K : ℝ) * s - 3 := sub_pos.mpr (by exact_mod_cast hKs)
  let a : ℝ := 1 / (K : ℝ)
  have ha : 0 < a := one_div_pos.mpr hk0
  have ha' : a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hk
  have hr : rate s K = (s : ℝ) - 2 * a := by dsimp [rate, a]; ring
  have hrp : 0 < rate s K := by linarith only [hs', hr, ha']
  have hrle : rate s K ≤ (s : ℝ) := by linarith only [hr, ha]
  have hgap : 0 < (s : ℝ) - 3 * a := by linarith only [hs', ha']
  have ht : 0 < tol s K := by unfold tol; positivity
  have ht' : 2 * tol s K * s < a := by
    dsimp [tol, a]
    field_simp
    linarith only [hs']
  have hsmall : 2 * tol s K ≤ 1 := by
    have hmul := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * tol s K) hs'
    linarith only [ht', ha', hmul]
  have ht1 : tol s K ≤ 1 := by linarith only [hsmall]
  have hupper : Real.exp (tol s K) ≤ 1 + 2 * tol s K := by
    have h := Real.abs_exp_sub_one_le (show |tol s K| ≤ 1 by rw [abs_of_pos ht]; exact ht1)
    rw [abs_of_pos ht] at h
    linarith only [(le_abs_self _).trans h]
  have hkey (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ (s : ℝ)) :
      Real.exp (tol s K) * z < z + a := by
    refine (mul_le_mul_of_nonneg_right hupper hz).trans_lt ?_
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * tol s K)
    linarith only [hmul, ht']
  have hhigh : rate s K * Real.exp (tol s K) < (s : ℝ) := by
    rw [mul_comm]
    linarith only [hkey _ hrp.le hrle, hr, ha]
  have hlow : Real.exp (tol s K) / rate s K ≤ 1 / ((s : ℝ) - 3 * a) := by
    apply (div_le_div_iff₀ hrp hgap).mpr
    have hle : (s : ℝ) - 3 * a ≤ s := sub_le_self _ (by positivity)
    linarith only [hkey _ hgap.le hle, hr]
  have hrho : 1 / ((s : ℝ) - 3 * a) = (K : ℝ) / ((K : ℝ) * s - 3) := by
    apply (div_eq_div_iff hgap.ne' hksp.ne').mpr
    dsimp [a]
    field_simp
  have hcap := bound_lt_exp_cutoff n s U K hK1
  refine ⟨hK, hKs, hrp, ht, ht1, by linarith only [hupper, hsmall], hhigh,
    hlow.trans_eq hrho, hlow, ?_, cutoff_pos n s U K hK1, hcap, ?_⟩
  · rw [heq, scaleK_cast]
  · rwa [← mul_assoc]

theorem scale_bounds (n s U : ℕ) (hs : 1 ≤ s) :
    NumericalBounds n s U (scaleK n s U) :=
  numerical_bounds n s U _ hs rfl

/-- If s + U + 1 fits the binary bound 2^b, the scale has at most
    3 + n² + bn plus one bits. -/
lemma scaleK_le_pow (n s U b : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    scaleK n s U ≤ 2 ^ (3 + n * n + b * n) := by
  have hf : n.factorial ≤ (2 ^ n) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  calc
    _ ≤ 8 * (2 ^ n) ^ n * (2 ^ b) ^ n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (Nat.pow_le_pow_left hb n)
    _ = _ := by rw [pow_add, pow_add, pow_mul, pow_mul]; rfl

/-- A purely polynomial upper bound for the cutoff, independent of any
    numerical evaluation of the logarithm or exponential. -/
lemma cutoff_le_poly (n s U b : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    cutoff n s U (scaleK n s U) ≤ 1 + (((3 + n * n + b * n) * (n + 1) : ℕ) : ℝ) := by
  let K := scaleK n s U
  let a := 3 + n * n + b * n
  have hK : 1 ≤ K := le_trans (by norm_num : 1 ≤ 8) (scaleK_ge n s U)
  have hK2 : (K : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast scaleK_le_pow n s U b hb
  have hfirst : 2 * (n.factorial : ℝ) * ((s : ℝ) + U + 1)^n ≤ (K : ℝ) := by
    rw [show (K : ℝ) = _ from scaleK_cast n s U]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  unfold cutoff
  refine add_le_add_right ?_ _
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le
    (one_le_cutoff_argument n s U K hK))).mpr
  calc
    _ ≤ (K : ℝ) * (K : ℝ)^n := mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = (K : ℝ)^(n + 1) := (pow_succ' _ _).symm
    _ ≤ ((2 : ℝ)^a)^(n + 1) := pow_le_pow_left₀ (by positivity) hK2 _
    _ = (2 : ℝ)^(a * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ (Real.exp 1)^(a * (n + 1)) := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

/-- A dyadic tolerance of polynomial precision suffices before rescaling. -/
lemma dyadic_le_tol (n s U b : ℕ) (hb : s + U + 1 ≤ 2 ^ b) :
    1 / (2 : ℝ)^(2 + (3 + n * n + b * n) + b) ≤ tol s (scaleK n s U) := by
  have hK : 0 < (scaleK n s U : ℝ) :=
    Nat.cast_pos.mpr ((by norm_num : 0 < 8).trans_le (scaleK_ge n s U))
  have hK2 : (scaleK n s U : ℝ) ≤ (2 : ℝ)^(3 + n * n + b * n) := by
    exact_mod_cast scaleK_le_pow n s U b hb
  have hs2 : (s : ℝ) + 1 ≤ (2 : ℝ)^b := by
    exact_mod_cast (show s + 1 ≤ 2 ^ b by omega)
  unfold tol
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_add, pow_add, show (2 : ℝ)^2 = 4 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hK2 (by positivity)) hs2
    (by positivity) (by positivity)

end Spectral

