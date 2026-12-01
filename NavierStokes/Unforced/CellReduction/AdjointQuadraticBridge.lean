/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# The adjoint quadratic clause of an extended certificate, from size bounds of the adjoint fields

The clause `adjoint_quadratic` of an extended certificate bounds `|∫₀¹ ∫ ⟨(∇v) v, ζ_j⟩|` by a
multiple of the weighted energy of the perturbation `v`, for each adjoint field `ζ_j`. The main
result is `Breakdown.CertReduction.adjointQuadraticBridge_of`: if `AdjointQuadTermHolds` and
`PeriodGlueHolds` hold, the clause follows from bounds of each `ζ_j` in `L²` or `L³` on every time
slice. The hypotheses on the data `d` are `BridgeStanding d` and `AdjointQuadraticBounded d r`, and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` applies the theorem.

## Motivation

The clause `adjoint_quadratic` says `|∫₀¹ ∫ ⟨(∇v) v, ζ_j⟩| ≤ d.adjointQuad j · E` for each
adjoint field `ζ_j` of the certificate and each perturbation `v` with weighted energy `E`. This
module derives the clause from numbers that bound `ζ_j` in `L²` or in `L³` on each time slice.
It serves the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

`AdjointQuadTermHolds` bounds `∫₀¹ ∫ |(∇v) v| |ζ_j|` by
`adjointQuadCoeff w₀ cubic · sizeNum j · E`, where `w₀` is the constant weight of the
certificate. The absolute value of the pairing is at most the integral of the product of the
norms; this is one part of `PeriodGlueHolds`. The condition `coeff_le` of
`AdjointQuadraticBounded` says that the coefficient times `sizeNum j` is at most
`d.adjointQuad j`.

## Main results

* **all** `Breakdown.CertReduction.adjointQuadraticBridge_of`: `AdjointQuadTermHolds` and
  `PeriodGlueHolds` imply `AdjointQuadraticBridgeHolds`. That is: for all extended certificate
  data `d` with `BridgeStanding d` and all numbers `r` with `AdjointQuadraticBounded d r`, the
  clause `AdjointQuadraticClause d` holds.

## Relations

The propositions are defined in `NavierStokes.Unforced.CellReduction.ReductionStatements`.
`Breakdown.CertReduction.adjointQuadTerm_of` supplies the first hypothesis.
`Breakdown.CellLayerSystem.isExtendedCertificate_of_parts` uses
`Breakdown.CertReduction.AdjointQuadraticBridgeHolds` for the clause `adjoint_quadratic`;
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` composes them.

The module uses the shared lemma `Breakdown.CertReduction.coeff_nonneg` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

The bridge is an implication. That the adjoint fields satisfy the size bounds of
`Breakdown.CertReduction.AdjointQuadraticBounded` is a hypothesis, which a cell system supplies
in the condition `adjoint_quadratic` of `Breakdown.CellLayerSystem.CellSystemCondition`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

/-- Size bounds for the adjoint fields give the clause `adjoint_quadratic` of an extended
certificate. If `AdjointQuadTermHolds` and `PeriodGlueHolds` hold, then `AdjointQuadraticClause d`
holds for all data `d` with `BridgeStanding d` and all numbers `r` with
`AdjointQuadraticBounded d r`. The proof applies the first hypothesis to each adjoint field with the
size `r.sizeNum j`, passes from the integral of the norms to the pairing by the second part of
`PeriodGlueHolds`, and ends with `coeff_le`. -/
theorem adjointQuadraticBridge_of (hQ : AdjointQuadTermHolds) (hP : PeriodGlueHolds) :
    AdjointQuadraticBridgeHolds := by
  intro k d r hs hc j hj q hq v G H g hv
  have hw : 0 < d.weight := hs.weight_pos
  have hz : 0 ≤ r.sizeNum j := hc.sizeNum_nonneg j hj
  have h1 := hQ d.symmetries (d.period q) d.weight (r.sizeNum j) (r.cubicForm j) v G H g
    (d.adjoint j q) hw hz hv (hs.adjoint_measurable j hj q hq) (fun σ => hc.size_bound j hj q hq σ)
  have hcoef : 0 ≤ adjointQuadCoeff d.weight (r.cubicForm j) := coeff_nonneg hw _
  have hE : 0 ≤ weightedEnergy (fun _ => d.weight) G H := ENNReal.toReal_nonneg
  have hB : 0 ≤ adjointQuadCoeff d.weight (r.cubicForm j) * r.sizeNum j *
      weightedEnergy (fun _ => d.weight) G H := mul_nonneg (mul_nonneg hcoef hz) hE
  have h2 := hP.2.1 (fun σ y => G σ y (v σ y)) (d.adjoint j q) _ hB h1
  rw [hs.weightFn_const]
  exact h2.trans (mul_le_mul_of_nonneg_right (hc.coeff_le j hj) hE)

end CertReduction

end Breakdown
