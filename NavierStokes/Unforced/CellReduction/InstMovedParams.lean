/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import PDE.Analysis.Calculus.ContDiff
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Shape parameters stay valid when a multiple of a radial phase is added

The profile at the parameter `q` uses the radial phase `Φ + a X`, with `a` linear in `q`, and the
shape parameters with this phase are still valid.
`Breakdown.CellReduction.Instantiation.movedParamsValid_holds` proves this, the proposition
`MovedParamsValidHolds`: for valid shape parameters `P`, a radial phase `moving` and a real `a`,
`movedParams P moving a` is valid. The reason is
`Breakdown.CellReduction.Instantiation.Internal.radialPhase_combo`: if `f` and `g` are radial
phases, so is `f + a g`. `NavierStokes.Unforced.CellReduction.InstMovedDecay`,
`NavierStokes.Unforced.CellReduction.InstMovedSmooth` and three other modules use it.

## Motivation

The profile at the parameter `q` uses the radial phase `Φ + a X`, with `a` linear in `q`. Are
the shape parameters with this phase still valid, so that the lemmas on shape fields apply to
them? This module says yes. It serves the instantiation of the extended certificate by shape
data, a step of the cell layer (question `unforced`).

## The idea

A radial phase (`IsRadialPhase`) is a function `f` that is `C³` on `(-δ, ∞)` for some `δ > 0`,
with `|s f'(s)|`, `|s² f''(s)|` and `|s³ f'''(s)|` bounded for `s ≥ 0`. Derivatives up to order
three are linear in `f` at the points `s ≥ 0`, so the three bounds of `f + a g` follow from
those of `f` and `g` with the triangle inequality. The other conditions on shape parameters do
not involve the phase.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.movedParamsValid_holds`: the proposition
  `MovedParamsValidHolds`: for valid shape parameters `P`, a radial phase `moving` and a real
  `a`, the parameters `movedParams P moving a` are valid.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.radialPhase_combo`: if `f` and
  `g` are radial phases, so is `f + a g`.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstanceStatements`, which states
`Breakdown.CellReduction.Instantiation.MovedParamsValidHolds`. The result is used in
`NavierStokes.Unforced.CellReduction.InstAssembly`,
`NavierStokes.Unforced.CellReduction.InstMovedDecay`,
`NavierStokes.Unforced.CellReduction.InstMovedSmooth`,
`NavierStokes.Unforced.CellReduction.InstOffsetClause` and
`NavierStokes.Unforced.CellReduction.InstProfilePieces`.

The module uses the shared lemmas `PDE.Analysis.iteratedDeriv_add_const_mul_of_le_three` and
`PDE.Analysis.contDiffAt_of_contDiffOn_Ioi_neg` of `PDE.Analysis.Calculus.ContDiff`, and
`PDE.Analysis.abs_add_mul_le_add_abs_mul` of `PDE.Analysis.Scalar.Inequalities`.

## What stays open

Nothing: the statement is proved for all valid shape parameters and all radial phases.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

/-- If `f` and `g` are radial phases, so is `f + a g`. -/
theorem radialPhase_combo {f g : ℝ → ℝ} (hf : IsRadialPhase f) (hg : IsRadialPhase g) (a : ℝ) :
    IsRadialPhase (fun s => f s + a * g s) := by
  obtain ⟨δ₁, hδ₁, hf₁⟩ := hf.smooth
  obtain ⟨δ₂, hδ₂, hg₁⟩ := hg.smooth
  obtain ⟨B₁, hB₁⟩ := hf.scaled_bounded
  obtain ⟨B₂, hB₂⟩ := hg.scaled_bounded
  have hsub₁ : Set.Ioi (-min δ₁ δ₂) ⊆ Set.Ioi (-δ₁) :=
    Set.Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsub₂ : Set.Ioi (-min δ₁ δ₂) ⊆ Set.Ioi (-δ₂) :=
    Set.Ioi_subset_Ioi (neg_le_neg (min_le_right _ _))
  refine ⟨⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (hf₁.mono hsub₁).add (contDiffOn_const.mul (hg₁.mono hsub₂))⟩,
    ⟨B₁ + |a| * B₂, fun s hs => ?_⟩⟩
  have cf := contDiffAt_of_contDiffOn_Ioi_neg hf₁ hδ₁ hs
  have cg := contDiffAt_of_contDiffOn_Ioi_neg hg₁ hδ₂ hs
  have e1 : deriv (fun t => f t + a * g t) s = deriv f s + a * deriv g s := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_add_const_mul_of_le_three a 1 (by norm_num) cf cg
  have e2 := iteratedDeriv_add_const_mul_of_le_three a 2 (by norm_num) cf cg
  have e3 := iteratedDeriv_add_const_mul_of_le_three a 3 (by norm_num) cf cg
  obtain ⟨f1, f2, f3⟩ := hB₁ s hs
  obtain ⟨g1, g2, g3⟩ := hB₂ s hs
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, show s * (deriv f s + a * deriv g s) = s * deriv f s + a * (s * deriv g s) by ring]
    exact abs_add_mul_le_add_abs_mul f1 g1
  · rw [e2, show s ^ 2 * (iteratedDeriv 2 f s + a * iteratedDeriv 2 g s) =
      s ^ 2 * iteratedDeriv 2 f s + a * (s ^ 2 * iteratedDeriv 2 g s) by ring]
    exact abs_add_mul_le_add_abs_mul f2 g2
  · rw [e3, show s ^ 3 * (iteratedDeriv 3 f s + a * iteratedDeriv 3 g s) =
      s ^ 3 * iteratedDeriv 3 f s + a * (s ^ 3 * iteratedDeriv 3 g s) by ring]
    exact abs_add_mul_le_add_abs_mul f3 g3

end Internal

/-- For valid shape parameters `P`, a radial phase `moving` and a real `a`, the parameters
`movedParams P moving a` are valid. This is the proposition `MovedParamsValidHolds`. -/
theorem movedParamsValid_holds : MovedParamsValidHolds := by
  intro P moving a hP hm
  exact ⟨hP.chartLength_pos, hP.azimuthOrder_pos, Internal.radialPhase_combo hP.phase hm a, hP.origin⟩

end Instantiation

end CellReduction

end Breakdown
