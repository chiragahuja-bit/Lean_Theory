/-
# Your review probes for the curves work

This file is your scratch space for reviewing. It is NOT part of the library build
(`lake build` ignores the `review/` folder), so you can edit it freely.

How to use it in VS Code (with the Lean 4 extension):
* Put your cursor on a line: the "Lean Infoview" panel on the right shows what Lean knows there.
* Hover over any name (like `fenchel` or `curvature`) to see its statement; Cmd-click to jump
  to its definition.
* A blue/green check means Lean accepted the line; red squiggles mean an error.
* `sorry` means "proof left out": Lean shows a yellow warning. Probe 6 has exercises for you.

Each probe is a question about the definitions, answered by Lean.
-/
import LeanTheory

open LeanTheory.Curves Real

/-! ## Probe 1: What exactly does `fenchel` say?

Put your cursor at the end of the `#check` line and read the statement in the Infoview.
Compare with the textbook: "a closed regular curve has total curvature ≥ 2π".
`#print axioms` should list only `propext`, `Classical.choice`, `Quot.sound`
(the standard axioms): no `sorry`, no extra assumptions. -/

#check @fenchel
#print axioms fenchel

-- The definitions it uses: hover or Cmd-click on each.
#check @IsRegularCurve
#check @IsClosedCurve
#check @totalCurvature
#check @curvature

/-! ## Probe 2: Is 2π the best constant?

If the definitions were wrong, maybe a bigger bound like 3π would also be provable.
Here Lean proves that the "3π version" of Fenchel is FALSE: the circle has total curvature
exactly 2π. So 2π is the right constant. -/

theorem fenchel_with_three_pi_is_false :
    ¬ ∀ (γ : ℝ → ℂ) (L : ℝ), IsRegularCurve γ → IsClosedCurve γ L →
        3 * π ≤ totalCurvature γ 0 L := by
  intro h
  have := h (circle 1) (2 * π * 1) (isRegularCurve_circle one_pos) (isClosedCurve_circle one_pos)
  rw [totalCurvature_circle one_pos] at this
  linarith [pi_pos]

/-! ## Probe 3: Is the "regular" hypothesis really needed?

Drop `IsRegularCurve`: a constant curve (a point that never moves) is "closed", and Lean's
definitions give it total curvature 0 (its velocity is 0, and division by 0 is 0 in Lean).
So without regularity, Fenchel would be FALSE. This shows the hypothesis is doing real work. -/

theorem fenchel_without_regularity_is_false :
    ¬ ∀ (γ : ℝ → ℂ) (L : ℝ), IsClosedCurve γ L → 2 * π ≤ totalCurvature γ 0 L := by
  intro h
  have hcl : IsClosedCurve (fun _ : ℝ => (0 : ℂ)) 1 := ⟨one_pos, fun _ => rfl⟩
  have := h _ 1 hcl
  simp [totalCurvature] at this
  linarith [pi_pos]

/-! ## Probe 4: Does curvature give sensible values?

A straight line should have curvature 0, NOT 1. Lean confirms the line's curvature is not 1. -/

example : curvature (line (0 : ℂ) 1) 0 ≠ 1 := by
  rw [curvature_line]
  norm_num

/-! ## Probe 5: Check the helix against your own hand computation

For the helix `t ↦ (a cos t, a sin t, b t)` with a = 3, b = 4:
compute κ and τ by hand first (textbook formulas), then compare:
Lean says κ = 3/25 and τ = 4/25. -/

example : curvature (helix 3 4) 0 = 3 / 25 := by
  rw [curvature_helix (by norm_num)]
  norm_num

example : torsion (helix 3 4) 0 = 4 / 25 := by
  rw [torsion_helix (by norm_num)]
  norm_num

/-! ## Probe 6: Exercises for you

Replace each `sorry` with a proof. Hints are in the comments. When a `sorry` is gone and
there is no red squiggle, Lean has accepted your proof.

Exercise A: the circle of radius 2 has curvature 1/2.
  Hint: `rw [curvature_circle (by norm_num)]` turns the goal into `1 / 2 = 1 / 2`.

Exercise B: the helix with a = 1, b = 0 is a circle of radius 1, so its torsion is 0.
  Hint: there is a theorem called `torsion_helix_flat`. Try `exact torsion_helix_flat one_pos 0`.

Exercise C (harder, a real probe): can you prove the false statement
  "every regular closed curve has total curvature ≤ 2π"? You should NOT be able to
  (a circle traversed twice has 4π: see `totalCurvature_circle_twice`).
  Try instead to prove its negation, like Probe 2. -/

example : curvature (circle 2) 0 = 1 / 2 := by
  sorry

example : torsion (helix 1 0) 0 = 0 := by
  sorry
