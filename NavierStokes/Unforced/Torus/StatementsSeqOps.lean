/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsDefs

/-!
# Two statements on right inverses: perturbation, and transfer through a common factor

In Banach spaces, an operator `A'` near an operator `A` with a right inverse `R` has a right
inverse: if `‖R‖ ≤ K` and `‖A' - A‖ K ≤ 1/2`, there is one of norm at most `2K`. This is the
proposition `Breakdown.Periodic.RightInversePerturb`. `Breakdown.Periodic.ShellInverseTransfer`
carries a right inverse from one chain operator `Breakdown.Periodic.chainOp` to another on a
different space, when their reduced operators `Rr (1 - S)⁻¹ B` and `Rr (1 - S)⁻¹ G` are within a
small `δ`. `NavierStokes.Unforced.Torus.InverseAlgebra` proves both.

## Motivation

A right inverse of the linearized operator is known on `ℝ³`, and the operator on the torus is
close to it only after both are factored through shell data. Which statement of linear
algebra turns this into a right inverse on the torus? (question `unforced`) The module states
it, for the chain `torus`.

## The idea

In Banach spaces, an operator `A'` near an operator `A` with a bounded right inverse `R` has
a right inverse: if `‖R‖ ≤ K` and `‖A' - A‖ K ≤ 1/2`, there is one of norm at most `2K`.
The chain operator is `(e, y) ↦ y - S y - G e - B (Rr y)`, where `S` is a shift of norm less
than one, `G` a seed, `Rr` a restriction to a common space `Z` and `B` a map out of `Z`. Two
chain operators on different spaces `Y` and `Yt` with the same `Z` and the same parameter
space cannot be compared directly. They can be compared after the reduction to `Z`: if the
operators `Rr (1 - S)⁻¹ B` and `Rr (1 - S)⁻¹ G` on the two sides are within `δ`, a right
inverse of the first chain operator gives one of the second, with an explicit bound.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.RightInversePerturb`: the perturbation statement above,
  for all Banach spaces `E` and `F`.
* **definition** `Breakdown.Periodic.chainOp`: the operator
  `(e, y) ↦ y - S y - G e - B (Rr y)` from `E × Y` to `Y`.
* **definition** `Breakdown.Periodic.ShellInverseTransfer`: if `‖S‖, ‖St‖ ≤ q < 1`, the first
  chain operator has a right inverse of norm at most `Kf`, the two reduced operators are
  within `δ`, and `4 δ (1 + Kf ‖B‖ (1 + ‖Rr‖)) ≤ 1`, then the second chain operator has a
  right inverse with the bound written in the statement.

## Relations

The module uses only `NavierStokes.Unforced.Transfer.StatementsDefs`. The two propositions are
proved by `Breakdown.Periodic.rightInversePerturb` and
`Breakdown.Periodic.shellInverseTransfer` of `NavierStokes.Unforced.Torus.InverseAlgebra`.
`NavierStokes.Unforced.Torus.InverseDefs` uses `chainOp`, and
`Breakdown.Periodic.torusBlowup_of_parts` takes both propositions as hypotheses.

## What stays open

The module proves nothing. The statements are about arbitrary Banach spaces and bounded
operators and do not mention the equations.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

/-- The proposition that an operator near one with a bounded right inverse has a bounded right
inverse. For Banach spaces `E`, `F` and bounded operators `A`, `A'` from `E` to `F`, if
`A ∘ R = id`, `‖R‖ ≤ K` and `‖A' - A‖ * K ≤ 1/2`, there is `R'` with `A' ∘ R' = id` and
`‖R'‖ ≤ 2 * K`. -/
def RightInversePerturb : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A A' : E →L[ℝ] F) (R : F →L[ℝ] E) (K : ℝ),
    A.comp R = ContinuousLinearMap.id ℝ F → ‖R‖ ≤ K → ‖A' - A‖ * K ≤ 1 / 2 →
      ∃ R' : F →L[ℝ] E, A'.comp R' = ContinuousLinearMap.id ℝ F ∧ ‖R'‖ ≤ 2 * K

/-- The operator `(e, y) ↦ y - S y - G e - B (Rr y)` from `E × Y` to `Y`. -/
def chainOp {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : Y →L[ℝ] Y) (G : E →L[ℝ] Y) (B : Z →L[ℝ] Y) (Rr : Y →L[ℝ] Z) : E × Y →L[ℝ] Y :=
  ContinuousLinearMap.snd ℝ E Y - S.comp (ContinuousLinearMap.snd ℝ E Y) -
    G.comp (ContinuousLinearMap.fst ℝ E Y) - (B.comp Rr).comp (ContinuousLinearMap.snd ℝ E Y)

/-- The proposition that a right inverse of one chain operator gives a right inverse of another when
their reduced operators are close. Assume `‖S‖, ‖St‖ ≤ q < 1`, a right inverse of `chainOp S G B Rr`
of norm at most `Kf`, and that `Rt (1 - St)⁻¹ Bt` and `Rt (1 - St)⁻¹ Gt` are within `δ` in norm of
`Rr (1 - S)⁻¹ B` and `Rr (1 - S)⁻¹ G`, with `4 δ κ ≤ 1` for `κ = 1 + Kf ‖B‖ (1 + ‖Rr‖)`. Then
`chainOp St Gt Bt Rt` has a right inverse `R'` with `‖R'‖ ≤ (1 - q)⁻¹ (1 + 2 (‖Bt‖ + ‖Gt‖ + 1) κ
‖Rt‖ (1 - q)⁻¹)`. -/
def ShellInverseTransfer : Prop :=
  ∀ (E Y Yt Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Yt] [NormedSpace ℝ Yt] [CompleteSpace Yt]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (S : Y →L[ℝ] Y) (G : E →L[ℝ] Y) (B : Z →L[ℝ] Y) (Rr : Y →L[ℝ] Z)
    (St : Yt →L[ℝ] Yt) (Gt : E →L[ℝ] Yt) (Bt : Z →L[ℝ] Yt) (Rt : Yt →L[ℝ] Z)
    (Rf : Y →L[ℝ] E × Y) (q Kf δ : ℝ),
    0 ≤ q → q < 1 → ‖S‖ ≤ q → ‖St‖ ≤ q →
    (chainOp S G B Rr).comp Rf = ContinuousLinearMap.id ℝ Y → ‖Rf‖ ≤ Kf →
    ‖Rt.comp ((Ring.inverse (1 - St)).comp Bt) - Rr.comp ((Ring.inverse (1 - S)).comp B)‖ ≤ δ →
    ‖Rt.comp ((Ring.inverse (1 - St)).comp Gt) - Rr.comp ((Ring.inverse (1 - S)).comp G)‖ ≤ δ →
    4 * δ * (1 + Kf * ‖B‖ * (1 + ‖Rr‖)) ≤ 1 →
    ∃ R' : Yt →L[ℝ] E × Yt, (chainOp St Gt Bt Rt).comp R' = ContinuousLinearMap.id ℝ Yt ∧
      ‖R'‖ ≤ (1 - q)⁻¹ * (1 + (‖Bt‖ + ‖Gt‖ + 1) * 2 * (1 + Kf * ‖B‖ * (1 + ‖Rr‖)) * ‖Rt‖ * (1 - q)⁻¹)

end Breakdown.Periodic
