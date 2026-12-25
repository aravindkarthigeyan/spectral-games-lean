import Spectral.Results

/-!
One type and equal mean offspring. Both the direct survival calculation
and the perturbed strict spectral test distinguish the two processes.
-/
namespace Spectral.Examples
open Branch
noncomputable section

def line : Law Unit (fun _ => Unit) where
  prob _ _ := 1
  count _ _ _ := 1
  pos _ _ := zero_lt_one
  total _ := by simp

def split : Law Unit (fun _ => Bool) where
  prob _ _ := 1/2
  count _ o _ := if o then 2 else 0
  pos _ _ := by norm_num
  total _ := by norm_num [Fintype.sum_bool]

theorem same_mean : line.mean = split.mean := by
  ext i j
  norm_num [Law.mean, line, split, Fintype.sum_bool]

theorem line_survives : line.survival () = 1 :=
  line.singular_survival (by intro i o; simp [line]) ()

theorem split_dies : split.survival () = 0 := by
  let z := split.survival
  have h : z () = 1/2 * (1-(1-z ())^2) := by
    change split.survival () = _
    rw [split.survival_fixed ()]
    change split.H z () = _
    norm_num [Law.H, Law.trial, split, Fintype.sum_bool]
  change z () = 0
  nlinarith [sq_nonneg (z ())]

theorem opposite_tests :
    (¬ ∃ s, Below {()} 1 (line.pert (eta 1 1 1) s)) ∧
    (∃ s, Below {()} 1 (split.pert (eta 1 1 1) s)) := by
  have h : ∀ i j, ∃ z : ℤ, (↑(1:ℕ) : ℝ) * line.mean i j = z ∧ |z| ≤ ((1:ℕ):ℤ) := by
    intro i j
    exact ⟨1, by simp [Law.mean, line], by norm_num⟩
  have a := line.extinction_iff_below () 1 1 1 (by simp) (by decide) h
  rw [same_mean] at h
  have b := split.extinction_iff_below () 1 1 1 (by simp) (by decide) h
  rw [← a, ← b, line_survives, split_dies]
  simp

#print axioms opposite_tests
end
end Spectral.Examples
