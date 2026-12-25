import SpectralGames

/-! Additional consequences of the standalone edition, with no solver assumption. -/
namespace Spectral.Review
open Filter Topology Branch
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem below_complex (M : Matrix I I ℝ) (h : NN M) (i : I) (s : ℝ) :
    Below {i} s M ↔ Growth (onSeen {i} M) < s := by
  let _ : Nonempty (Subtype (Seen {i} M)) := ⟨⟨i, .initial (by simp)⟩⟩
  have h' : NN (onSeen {i} M) := fun a b => h a.val b.val
  unfold Below Growth
  rw [rad_eq_spectralRadius h']

/-- The generation limit and the ordinary complex spectral radius. -/
theorem branching_complex {O : I → Type} [∀ i, Fintype (O i)]
    (L : Law I O) (i : I) (n D U : ℕ) (hn : Fintype.card I ≤ n) (hD : 0 < D)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * L.mean i j = z ∧ |z| ≤ (U : ℤ)) :
    Tendsto (fun k => L.generation k i) atTop (𝓝 0) ↔
      ∃ o, Growth (onSeen {i} (L.pert (eta n D U) o)) < 1 := by
  rw [L.generation_tends_to_zero_iff i n D U hn hD hM]
  refine exists_congr fun o => below_complex _ ?_ i 1
  exact L.pert_nn (eta_pos n D U hD).le ((eta_le_half n D U hD).trans (by norm_num)) o

abbrev bits (I : Type) [Fintype I] (b : ℕ) := unitPrecision (Fintype.card I) b + 1

omit [Fintype I] in
theorem numerator_bound {u : I → ℤ} {p : ℕ} (h : unitCube (readDyadic u (fun _ => p))) :
    ∀ i, |u i| ≤ (2 : ℤ) ^ p := by
  intro i
  have hi : |(u i : ℝ) / 2^p| ≤ 1 := h i
  have hp : 0 < (2 : ℝ) ^ p := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul] at hi
  exact_mod_cast hi

/-- A bounded answer exists and decodes the strict spectral comparison. -/
theorem entropy_short [Nonempty I] {d e s U V b : ℕ} {t : ℝ}
    (A : RowFamily I J) (B : RowFamily J I)
    (hd : 0 < d) (he : 0 < e) (hs : 1 ≤ s) (ht : (d:ℝ) * e * t = s)
    (hA : A.Encoded d U) (hB : B.Encoded e V)
    (hb : s + Fintype.card J * (U*V) + 1 ≤ 2^b) :
    ∃ u : I → ℤ, (∀ i, |u i| ≤ (2 : ℤ) ^ bits I b) ∧
      UnitQuery (entropyTest (A.scale d) (B.scale e)) s (Fintype.card J * (U*V))
        b (readDyadic u (fun _ => bits I b)) ∧
      (EntropyWin A B t ↔ decodeUnit Finset.univ b u (fun _ => bits I b) = true) := by
  obtain ⟨u, hu⟩ := unit_query_dyadic_exists (entropyTest (A.scale d) (B.scale e)) s
    (Fintype.card J * (U*V)) b hs
  exact ⟨u, numerator_bound hu.1, hu, entropy_decode A B hd he hs ht hA hB hb hu⟩

open Branch.Game
/-- A single bounded answer works for all starts, each with its own policy quantifiers. -/
theorem branching_short [DecidableEq I] {D W a : ℕ} (G : Game I D W)
    (ha : D + D * W + 1 ≤ 2 ^ a) :
    let b := branchBits (Fintype.card I) a
    let s := threshold (Fintype.card I) D W
    ∃ u : I → ℤ, (∀ i, |u i| ≤ (2 : ℤ) ^ bits I b) ∧
      UnitQuery G.rows.test s (s*W) b (readDyadic u (fun _ => bits I b)) ∧
      ∀ i, G.Wins i ↔ decodeUnit {i} b u (fun _ => bits I b) = true := by
  intro b s
  have hb := branching_bits (Fintype.card I) a ha G.denom
  obtain ⟨u, hu⟩ := unit_query_dyadic_exists G.rows.test s (s*W) b
    (threshold_pos _ G.denom)
  exact ⟨u, numerator_bound hu.1, hu, fun i =>
    (G.wins_iff_limit i).trans (G.branching_decode hb hu i)⟩

end
end Spectral.Review
#print axioms Spectral.Review.below_complex
#print axioms Spectral.Review.branching_complex
#print axioms Spectral.Review.numerator_bound
#print axioms Spectral.Review.entropy_short
#print axioms Spectral.Review.branching_short
