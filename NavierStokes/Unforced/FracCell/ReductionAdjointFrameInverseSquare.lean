/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareLower
public import NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareHalfPlane

/-!
# The inverse square inequality for each angular mode of a second order field

## Motivation

The remainder of the adjoint pairing is bounded through an inverse square inequality (Hardy's
inequality) with a constant that grows with the angular mode. This module proves that
inequality, mode by mode, for every second order field, from its four parts: the case of
smooth fields with compact support, an approximation, and two limit statements. It serves the
analogue with fractional dissipation, in the adjoint clauses of the fractional certificate
(question `unforced`). The module is also in the import closure of the cell layer of the
unforced equations.

## The idea

For a field `v` with gradient `G` let `a_k` and `b_k` be the angular modes of order `k` of the
horizontal part `v₀ + i v₁` and of the vertical part `v₂`, as functions of `(ρ, z)` on the half
plane `ρ > 0`. The statement is
`∫ 2πρ ((|k| + 1/2)² |a_k|² + (|k| + 3/2)² |b_k|²)/(ρ² + z²) dρ dz ≤ ∫ 2πρ frameModeSq G k dρ dz`,
where `frameModeSq G k` is the sum of the squared angular modes of order `k` of the three
columns of `G` in the frame `e_ρ, e_θ, e_z`. For a smooth field with compact support that
commutes with the reflection `z ↦ -z` this is the smooth mode bound; the constant
`|k| + 3/2` of the vertical part uses that `b_k` is then odd in `z`. A second order field
commutes with the reflection almost everywhere, and it is approximated by such smooth fields
`u_n`, with `∇u_n → G` in `L²` and `u_n → v` in `L²` on every ball. Along the approximation the
left side is lower semicontinuous and the right side converges. So the left side for `v` is at
most the lower limit of the left sides for `u_n`, which is at most the limit of the right
sides, and that limit is the right side for `G`.

## Main results

* **all** `Breakdown.CellCert.Reduction.frameInverseSquare`: `FrameInverseSquareStatement`
  holds: for every second order field `(v, G, H)` and every integer `k` the inequality above
  holds. Both sides are integrals of nonnegative functions with values in `[0, ∞]`.
* **all** `Breakdown.CellCert.Reduction.frameInverseSquare_of`: the same statement from the four
  statements `SmoothModeBoundStatement`, `MirrorApproxStatement`, `ModeWeightedLowerStatement`
  and `ModeGradientLimitStatement`.

The module has no other declaration.

## Relations

The statement is defined in `NavierStokes.Unforced.FracCell.StWeightedInverseSquare`. The four
parts are stated in `NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareParts`,
which proves the approximation
(`Breakdown.FracInternal.FrameInverseSquareParts.mirrorApprox`) and reduces the smooth mode
bound to a bound on the half plane
(`Breakdown.FracInternal.FrameInverseSquareParts.smoothModeBound_of`). The bound on the half
plane is in `NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareHalfPlane`, the
lower semicontinuity in `NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareLower`
and the limit in `NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareLimit`.
`NavierStokes.Unforced.FracCell.FinalChain` passes
`Breakdown.CellCert.Reduction.frameInverseSquare` to
`Breakdown.CellCert.Reduction.weightedInverseSquare_of_frameBound`.
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts` imports this module.

## What stays open

Nothing: the inequality is proved for all second order fields as stated.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert FracInternal.FrameInverseSquareParts

theorem frameInverseSquare_of (hS : SmoothModeBoundStatement) (hA : MirrorApproxStatement)
    (hL : ModeWeightedLowerStatement) (hR : ModeGradientLimitStatement) : FrameInverseSquareStatement := by
  intro m v G H hf k
  obtain ⟨u, hu, hG, hv⟩ := hA m v G H hf
  have h1 := hL v u hf.measurable_velocity (fun n => (hu n).1.continuous) hv k
  have h2 := hR G (fun n y => fderiv ℝ (u n) y) hf.measurable_gradient
    (fun n => ((hu n).1.continuous_fderiv (by simp)).aestronglyMeasurable) hf.gradient_two hG k
  have h3 : liminf (fun n => modeWeightedSide (u n) k) atTop ≤
      liminf (fun n => modeGradientSide (fun y => fderiv ℝ (u n) y) k) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n => hS (u n) (hu n).1 (hu n).2.1 (hu n).2.2 k)
  rw [h2.liminf_eq] at h3
  exact h1.trans h3

theorem frameInverseSquare : FrameInverseSquareStatement :=
  frameInverseSquare_of (smoothModeBound_of frameModeCalculus halfPlaneBound') mirrorApprox modeWeightedLower modeGradientLimit

end Reduction

end CellCert

end Breakdown
