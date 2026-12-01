/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusInverse
public import NavierStokes.Unforced.Torus.OpBounds
import PDE.Analysis.Complex.Definitions

/-!
# The linearized operators depend continuously on the pieces they are linearized at

## Motivation

The right inverse of the linearized problem is first known at the pieces of the orbit, then
needed at an approximant, and on the torus first at the transplanted approximant, then at
the approximate pieces. A right inverse survives a small change of the operator. How much
does the linearized operator change when the pieces change? This module proves the bound,
the proposition `FracOpDiffBounds`. It serves the analogue with fractional dissipation of
the transfer of the right inverse (question `unforced`).

## The idea

The linearized operator at pieces `fₙ` is the identity minus a shift, a seed and the
diagonal operator `2 B(fₙ, ·)`. Only the last part depends on `f`, and it is linear in `f`.
The bilinear operator on pieces of length `L ≤ 1` is bounded by a multiple of `CK L^(1/4)`,
and the difference of the operators at `f` and at `g` is at most
`8 CK L^(1/4) sup ‖fₙ - gₙ‖`. This
is a lemma of the folder `Torus` about any sequence of heat and bilinear frames with one
constant `CK`; it is applied to the scaled framework on `ℝ³` and to the frames of the steps
on the torus, which all have the constant `fracStepCK α`.

## Main results

* **all** `Breakdown.Periodic.fracOpDiffBounds`: for `α > 1`, if `SeqOpSpec` and
  `PieceOperatorStatement` hold, then `FracOpDiffBounds α` holds: if `‖fₙ - gₙ‖ ≤ M` for all
  `n`, then `fracR3Op` at `f` and at `g` differ by at most `8 CK L^(1/4) M` (step length
  `0 < L ≤ 1`), and `fracTorusOp` at `f` and at `g` differ by at most
  `8 fracStepCK α (1-λ)^(1/4) M` (for `0 < λ < 1`).

## Relations

The operators and the statement are in `NavierStokes.Unforced.Frac.StTorusInverse`; the
lemma `norm_chain_sub_le` is in `NavierStokes.Unforced.Torus.OpBounds`.
`NavierStokes.Unforced.Frac.TorusBlowupExports` closes the theorem, and
`Breakdown.Periodic.fracTorusBlowup_of_parts` uses it twice, with
`Breakdown.Periodic.RightInversePerturb`.

## What stays open

Nothing inside the module.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

open OpBounds.Internal in
theorem fracOpDiffBounds (α : ℝ) (hα : 1 < α) (hS : SeqOpSpec) (hP : PieceOperatorStatement) :
    FracOpDiffBounds α hα := by
  constructor
  · intro F P k θ M E _ _ J f g hL hL1 h
    unfold fracR3Op
    exact norm_chain_sub_le hS hP (fun _ => F.toHeatBilinear) F.CK
      (MildFramework.stepLength P k) M (fun _ => rfl) hL hL1 _ _ f g h
  · intro T lam θ M hT hT1 hl hl1 E _ _ Jt f g hlam h
    have hck : ∀ n, (fracStepFrame α hα (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1 n)).CK = fracStepCK α hα := fun _ => rfl
    have hL : 0 < 1 - lam := by linarith
    have hL1 : 1 - lam ≤ 1 := by linarith
    unfold fracTorusOp
    exact norm_chain_sub_le hS hP _ (fracStepCK α hα) (1 - lam) M hck hL hL1 _ _ f g h

end Breakdown.Periodic
