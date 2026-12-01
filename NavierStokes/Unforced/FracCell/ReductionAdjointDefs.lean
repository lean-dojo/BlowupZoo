/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.ReductionLossDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Definitions for the adjoint bounds: regularity, dual data of an adjoint field, four statements

## Motivation

The fractional certificate has two clauses on each adjoint field, `adjoint_local` and
`adjoint_spread` of `Breakdown.SteadyCert.IsFracCert`. Both are estimates for every
perturbation. This module defines the objects from which the library derives them: the
regularity asked of an adjoint field, the conditions on its dual data, and the statements of
the identities and inequalities that the derivation uses. It serves the analogue with
fractional dissipation, in the adjoint clauses of the fractional certificate
(question `unforced`). The module is also in the import closure of the cell layer of the
unforced equations.

## The idea

An adjoint field `ζ` is paired with the linearized operator applied to a perturbation `v`.
After integration by parts the pairing is `⟨v, R₀⟩` for a residual field `R₀` made from `ζ`.
The dual data (`AdjointDual`) split `R₀` into `-ΔD` for a dual field `D`, a multiple of `-ΔΠ`
for a potential field `Π`, the divergence of a matrix field `Y`, and a remainder. The structure
`IsAdjointDual` says what these pieces must satisfy. The remainder is paired with `v` through
an inverse square inequality whose weights depend on the angular mode. For this,
`harmonicWeightSq F` is the sum over the integers `k` of
`∫ 2πρ (ρ² + z²) (|F_k^h|²/(|k| + 1/2)² + |F_k^z|²/(|k| + 3/2)²) dρ dz` over the half plane
`ρ > 0`, where `F_k^h` and `F_k^z` are the angular modes of order `k` of the horizontal part
`F₀ + i F₁` and of the vertical part `F₂` of `F`.

## Main results

The module has definitions only. In them `-tr H` (`negSecondTrace H`) is the weak `-Δv` of a
second order field `(v, G, H)`, and `ζ^♯` is `d.adjointSharp j p`.

* **definition** `Breakdown.CellCert.Reduction.IsWeakScalarGradientOf`: `Q` is the weak gradient
  of the scalar `q`, that is `∫ (∂_j φ) q = -∫ φ Q_j` for every smooth `φ` with compact support
  and every `j`.
* **definition** `Breakdown.CellCert.Reduction.harmonicWeightSq`: the weighted sum over the
  angular modes described above, with values in `[0, ∞]`.
* **definition** `Breakdown.CellCert.Reduction.IsAdjointRegular`: `ζ` is in `L²` and in `L³`,
  `|y| ζ` is in `L²`, `Dζ` is a measurable weak gradient of `ζ` with `∫ |Dζ|²` and
  `∫ |y|⁴ |Dζ|²` finite, and `Hζ` is a measurable, square integrable weak second derivative.
* **definition** `Breakdown.CellCert.Reduction.IsAdjointDual`: the 30 conditions on the dual
  data `D` of the adjoint field `ζ = d.adjoint j p`. In groups: `ζ` is adjoint regular with the
  derivatives given in `D`; `D.sharpTrace` is the weak `-Δ(ν_s ζ + ζ^♯)`, `ν_s = d.splitVisc`;
  each smooth pin is a positive multiple of the gradient of a potential of class `C¹` with
  compact support; a pressure in `L²` with its weak gradient; the dual field, the potential
  field and the flux field with their weak derivatives and their integrability, with the weight
  `|y|` on the derived fields; `remainder_split`, which writes the remainder field as
  `D.inverseSquarePart`, a field with angular modes in a finite set only, plus `p_i` times the
  adjoint convection by the shift field `D.shiftField i` for the `i` outside `D.exactSet`; and
  bounds of the corresponding norms by `D.dualBound`, `D.potentialBound`, `D.fluxBound`,
  `D.inverseSquareBound`, `D.shiftBound i` and `D.shiftGradBound i`.
* **definition** `Breakdown.CellCert.Reduction.InverseSquareConstStatement`: for an order `m`
  and a number `H`: `H ≥ 0`, and for every second order field `(v, G, K)` of the class `m`,
  `|v|²/|y|²` is integrable and `∫ |v|²/|y|² ≤ H² ∫ |G|²`.
* **definition** `Breakdown.CellCert.Reduction.WeightedInverseSquareStatement`: for every second
  order field `(v, G, H)` and every measurable `F` with `|y| F` in `L²` and
  `harmonicWeightSq F` finite, `|∫ ⟨v, F⟩| ≤ √(harmonicWeightSq F) · √(∫ |G|²)`.
* **definition** `Breakdown.CellCert.Reduction.AdjointRepresentationStatement`: the number
  `⟨localField α p v G H 0, ζ⟩ + ⟨-tr H, ζ^♯⟩ - Σ_l adjointPin j p l · pinValue (smoothPin l) G`
  equals `⟨-tr H, D.dualField⟩ + D.potentialScale ∫ ⟨G, D.potentialGrad⟩ - ∫ ⟨G, D.fluxField⟩`
  plus `⟨v, D.remainderField α d j p⟩`. This is stated for `1 < α < 5/4`, dual data with
  `IsAdjointDual α d j p D`, a profile of class `C¹` with zero divergence, `|W| ≤ C/(1 + |y|)`
  and `|∇W| ≤ C/(1 + |y|)²`, an adjoint field that is solenoidal in `L²`, and every second
  order field of the class `d.order` with a square integrable drift field.
* **definition** `Breakdown.CellCert.Reduction.PowerPairingStatement`: for `1 < α < 5/4`, a
  measurable adjoint regular `ζ`, a second order field `(v, G, H)` and a weak fractional power
  `P` of `v`: `lowPowerAt (α - 1) ζ` is in `L²` and `⟨P, ζ⟩ = ⟨-tr H, lowPowerAt (α - 1) ζ⟩`.

## Relations

Uses `Breakdown.CellCert.Reduction.AdjointDual` and the weak derivative notions of
`NavierStokes.Unforced.FracCell.StatementDefs`, and `Breakdown.SteadyCert.FracCertData` of
`NavierStokes.Unforced.FracCert.Defs`.
`NavierStokes.Unforced.FracCell.ReductionAdjointInverseSquareConst_two` proves the inverse
square statement with the constant `2`.
`NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare`,
`NavierStokes.Unforced.FracCell.ReductionAdjointAdjointRepresentation` and
`NavierStokes.Unforced.FracCell.ReductionAdjointPowerPairing` prove the other three statements.
They are the hypotheses of `NavierStokes.Unforced.FracCell.ReductionAdjointAdjointLocal_of_dual`
and `NavierStokes.Unforced.FracCell.ReductionAdjointAdjointSpread_of_power`. Fifteen modules
import this one, among them `NavierStokes.Unforced.FracCell.CellSystemDefs`.

/-!
# Definitions for the adjoint bounds: regularity, dual data of an adjoint field, four statements

## Motivation

The fractional certificate has two clauses on each adjoint field, `adjoint_local` and
`adjoint_spread` of `Breakdown.SteadyCert.IsFracCert`. Both are estimates for every
perturbation. This module defines the objects from which the library derives them: the
regularity asked of an adjoint field, the conditions on its dual data, and the statements of
the identities and inequalities that the derivation uses. It serves the analogue with
fractional dissipation, in the adjoint clauses of the fractional certificate
(question `unforced`). The module is also in the import closure of the cell layer of the
unforced equations.

## The idea

An adjoint field `ζ` is paired with the linearized operator applied to a perturbation `v`.
After integration by parts the pairing is `⟨v, R₀⟩` for a residual field `R₀` made from `ζ`.
The dual data (`AdjointDual`) split `R₀` into `-ΔD` for a dual field `D`, a multiple of `-ΔΠ`
for a potential field `Π`, the divergence of a matrix field `Y`, and a remainder. The structure
`IsAdjointDual` says what these pieces must satisfy. The remainder is paired with `v` through
an inverse square inequality whose weights depend on the angular mode. For this,
`harmonicWeightSq F` is the sum over the integers `k` of
`∫ 2πρ (ρ² + z²) (|F_k^h|²/(|k| + 1/2)² + |F_k^z|²/(|k| + 3/2)²) dρ dz` over the half plane
`ρ > 0`, where `F_k^h` and `F_k^z` are the angular modes of order `k` of the horizontal part
`F₀ + i F₁` and of the vertical part `F₂` of `F`.

## Main results

The module has definitions only. In them `-tr H` (`negSecondTrace H`) is the weak `-Δv` of a
second order field `(v, G, H)`, and `ζ^♯` is `d.adjointSharp j p`.

* **definition** `Breakdown.CellCert.Reduction.IsWeakScalarGradientOf`: `Q` is the weak gradient
  of the scalar `q`, that is `∫ (∂_j φ) q = -∫ φ Q_j` for every smooth `φ` with compact support
  and every `j`.
* **definition** `Breakdown.CellCert.Reduction.harmonicWeightSq`: the weighted sum over the
  angular modes described above, with values in `[0, ∞]`.
* **definition** `Breakdown.CellCert.Reduction.IsAdjointRegular`: `ζ` is in `L²` and in `L³`,
  `|y| ζ` is in `L²`, `Dζ` is a measurable weak gradient of `ζ` with `∫ |Dζ|²` and
  `∫ |y|⁴ |Dζ|²` finite, and `Hζ` is a measurable, square integrable weak second derivative.
* **definition** `Breakdown.CellCert.Reduction.IsAdjointDual`: the 30 conditions on the dual
  data `D` of the adjoint field `ζ = d.adjoint j p`. In groups: `ζ` is adjoint regular with the
  derivatives given in `D`; `D.sharpTrace` is the weak `-Δ(ν_s ζ + ζ^♯)`, `ν_s = d.splitVisc`;
  each smooth pin is a positive multiple of the gradient of a potential of class `C¹` with
  compact support; a pressure in `L²` with its weak gradient; the dual field, the potential
  field and the flux field with their weak derivatives and their integrability, with the weight
  `|y|` on the derived fields; `remainder_split`, which writes the remainder field as
  `D.inverseSquarePart`, a field with angular modes in a finite set only, plus `p_i` times the
  adjoint convection by the shift field `D.shiftField i` for the `i` outside `D.exactSet`; and
  bounds of the corresponding norms by `D.dualBound`, `D.potentialBound`, `D.fluxBound`,
  `D.inverseSquareBound`, `D.shiftBound i` and `D.shiftGradBound i`.
* **definition** `Breakdown.CellCert.Reduction.InverseSquareConstStatement`: for an order `m`
  and a number `H`: `H ≥ 0`, and for every second order field `(v, G, K)` of the class `m`,
  `|v|²/|y|²` is integrable and `∫ |v|²/|y|² ≤ H² ∫ |G|²`.
* **definition** `Breakdown.CellCert.Reduction.WeightedInverseSquareStatement`: for every second
  order field `(v, G, H)` and every measurable `F` with `|y| F` in `L²` and
  `harmonicWeightSq F` finite, `|∫ ⟨v, F⟩| ≤ √(harmonicWeightSq F) · √(∫ |G|²)`.
* **definition** `Breakdown.CellCert.Reduction.AdjointRepresentationStatement`: the number
  `⟨localField α p v G H 0, ζ⟩ + ⟨-tr H, ζ^♯⟩ - Σ_l adjointPin j p l · pinValue (smoothPin l) G`
  equals `⟨-tr H, D.dualField⟩ + D.potentialScale ∫ ⟨G, D.potentialGrad⟩ - ∫ ⟨G, D.fluxField⟩`
  plus `⟨v, D.remainderField α d j p⟩`. This is stated for `1 < α < 5/4`, dual data with
  `IsAdjointDual α d j p D`, a profile of class `C¹` with zero divergence, `|W| ≤ C/(1 + |y|)`
  and `|∇W| ≤ C/(1 + |y|)²`, an adjoint field that is solenoidal in `L²`, and every second
  order field of the class `d.order` with a square integrable drift field.
* **definition** `Breakdown.CellCert.Reduction.PowerPairingStatement`: for `1 < α < 5/4`, a
  measurable adjoint regular `ζ`, a second order field `(v, G, H)` and a weak fractional power
  `P` of `v`: `lowPowerAt (α - 1) ζ` is in `L²` and `⟨P, ζ⟩ = ⟨-tr H, lowPowerAt (α - 1) ζ⟩`.

## Relations

Uses `Breakdown.CellCert.Reduction.AdjointDual` and the weak derivative notions of
`NavierStokes.Unforced.FracCell.StatementDefs`, and `Breakdown.SteadyCert.FracCertData` of
`NavierStokes.Unforced.FracCert.Defs`.
`NavierStokes.Unforced.FracCell.ReductionAdjointInverseSquareConst_two` proves the inverse
square statement with the constant `2`.
`NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare`,
`NavierStokes.Unforced.FracCell.ReductionAdjointAdjointRepresentation` and
`NavierStokes.Unforced.FracCell.ReductionAdjointPowerPairing` prove the other three statements.
They are the hypotheses of `NavierStokes.Unforced.FracCell.ReductionAdjointAdjointLocal_of_dual`
and `NavierStokes.Unforced.FracCell.ReductionAdjointAdjointSpread_of_power`. Fifteen modules
import this one, among them `NavierStokes.Unforced.FracCell.CellSystemDefs`.
`NavierStokes.Unforced.CellReduction.PotPressureWeakShell` uses
`Breakdown.CellCert.Reduction.IsWeakScalarGradientOf`.

## What stays open

Nothing is proved here: the module only states the definitions and the four propositions.
-/

`NavierStokes.Unforced.CellReduction.PotPressureWeakShell` uses
`Breakdown.CellCert.Reduction.IsWeakScalarGradientOf`.

## What stays open

Nothing is proved here: the module only states the definitions and the four propositions.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

/-- The condition that `Q` is the weak gradient of the scalar `q`: `∫ (∂_j φ) q = -∫ φ Q_j` for
every smooth `φ` with compact support and every `j`. -/
def IsWeakScalarGradientOf (q : Space → ℝ) (Q : Space → Space) : Prop :=
  ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
    ∫ y, fderiv ℝ φ y (unitVector j) * q y = -∫ y, φ y * inner ℝ (Q y) (unitVector j)

def harmonicWeightSq (F : Space → Space) : ENNReal :=
  ∑' k : ℤ, ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
    ENNReal.ofReal (2 * Real.pi * q.1 * (q.1 ^ 2 + q.2 ^ 2) *
      (‖angularMode (horizontalPart F) k q.1 q.2‖ ^ 2 / (((|k| : ℤ) : ℝ) + 1 / 2) ^ 2
        + ‖angularMode (verticalPart F) k q.1 q.2‖ ^ 2 / (((|k| : ℤ) : ℝ) + 3 / 2) ^ 2))

def IsAdjointRegular (ζ : Space → Space) (Dζ : Space → (Space →L[ℝ] Space))
    (Hζ : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop :=
  MemLp ζ 2 volume ∧ MemLp ζ 3 volume ∧ MemLp (fun y => ‖y‖ • ζ y) 2 volume ∧
    AEStronglyMeasurable Dζ volume ∧ IsWeakGradientOf ζ Dζ ∧ Integrable (fun y => entrySq (Dζ y)) ∧
    Integrable (fun y => ‖y‖ ^ 4 * entrySq (Dζ y)) ∧ AEStronglyMeasurable Hζ volume ∧ IsWeakSecondDerivOf Dζ Hζ ∧
    Integrable (fun y => fullSecondSq (Hζ y))

structure IsAdjointDual (α : ℝ) {k N : ℕ} (d : FracCertData k N) (j : Fin k) (p : Fin k → ℝ) (D : AdjointDual k) :
    Prop where
  adjoint_gradient : IsWeakGradientOf (d.adjoint j p) D.adjointGrad
  adjoint_measurable : AEStronglyMeasurable (d.adjoint j p) volume ∧ AEStronglyMeasurable D.adjointGrad volume
  adjoint_regular : IsAdjointRegular (d.adjoint j p) D.adjointGrad D.adjointSecond
  sharp_trace : IsWeakNegTraceOf (fun y => d.splitVisc • d.adjoint j p y + d.adjointSharp j p y) D.sharpTrace
  sharp_weighted : MemLp (fun y => ‖y‖ • D.sharpTrace y) 2 volume ∧ MemLp (d.adjointSharp j p) 2 volume ∧
    IsWeakGradientOf (d.adjointSharp j p) D.sharpGrad ∧ AEStronglyMeasurable D.sharpGrad volume ∧
    Integrable (fun y => entrySq (D.sharpGrad y))
  pin_regular : ∀ l, ContDiff ℝ 1 (D.pinPotential l) ∧ HasCompactSupport (D.pinPotential l) ∧
    AEStronglyMeasurable (D.pinSecond l) volume ∧ IsWeakSecondDerivOf (fun y => fderiv ℝ (D.pinPotential l) y) (D.pinSecond l) ∧
    (∃ C : ℝ, ∀ᵐ y ∂volume, ‖D.pinSecond l y‖ ≤ C) ∧
    IsWeakNegTraceOf (D.pinPotential l) (D.pinTrace l) ∧ AEStronglyMeasurable (D.pinTrace l) volume ∧
    (∃ C : ℝ, ∀ᵐ y ∂volume, ‖D.pinTrace l y‖ ≤ C)
  pin_scale : ∀ l, 0 < D.pinScale l
  pin_field : ∀ l y, d.smoothPin l y = (1 / D.pinScale l) • fderiv ℝ (D.pinPotential l) y
  pressure_gradient : IsWeakScalarGradientOf D.pressure D.pressureGrad
  pressure_two : MemLp D.pressure 2 volume ∧ MemLp (fun y => ‖y‖ • D.pressureGrad y) 2 volume
  dual_trace : IsWeakNegTraceOf D.dualField D.dualTrace
  dual_two : MemLp D.dualField 2 volume ∧ MemLp (fun y => ‖y‖ • D.dualTrace y) 2 volume ∧
    IsWeakGradientOf D.dualField D.dualGrad ∧ AEStronglyMeasurable D.dualGrad volume ∧
    Integrable (fun y => entrySq (D.dualGrad y))
  potential_gradient : IsWeakGradientOf D.potentialField D.potentialGrad
  potential_trace : IsWeakNegTraceOf D.potentialField D.potentialTrace
  potential_two : MemLp D.potentialField 2 volume ∧ AEStronglyMeasurable D.potentialGrad volume ∧
    Integrable (fun y => entrySq (D.potentialGrad y)) ∧ MemLp (fun y => ‖y‖ • D.potentialTrace y) 2 volume
  potentialScale_nonneg : 0 ≤ D.potentialScale
  flux_divergence : IsWeakMatrixDivergenceOf D.fluxField D.fluxDiv
  flux_two : AEStronglyMeasurable D.fluxField volume ∧ Integrable (fun y => entrySq (D.fluxField y)) ∧
    MemLp (fun y => ‖y‖ • D.fluxDiv y) 2 volume
  remainder_split : ∀ᵐ y ∂volume, D.remainderField α d j p y =
    D.inverseSquarePart y + ∑ i ∈ Finset.univ \ D.exactSet, p i • convectionAdjointField (D.shiftField i) (D.shiftGrad i)
      (d.adjoint j p) D.adjointGrad y
  shift_regular : ∀ i, ContDiff ℝ 1 (D.shiftField i) ∧ (∀ y, D.shiftGrad i y = fderiv ℝ (D.shiftField i) y) ∧
    (∀ y, divergenceAt (D.shiftField i) y = 0) ∧
    ∃ C : ℝ, ∀ y, ‖D.shiftField i y‖ ≤ C * (1 + ‖y‖)⁻¹ ∧ ‖D.shiftGrad i y‖ ≤ C * (1 + ‖y‖) ^ (-2 : ℝ)
  dual_bound : l2Norm D.dualField ≤ D.dualBound
  potential_bound : Real.sqrt (∫ y, entrySq (D.potentialGrad y)) ≤ D.potentialBound
  flux_bound : Real.sqrt (∫ y, entrySq (D.fluxField y)) ≤ D.fluxBound
  inverseSquare_part : AEStronglyMeasurable D.inverseSquarePart volume ∧
    MemLp (fun y => ‖y‖ • D.inverseSquarePart y) 2 volume
  inverseSquare_modes : ∀ k ∉ D.inverseSquareModes, ∀ ρ z : ℝ,
    angularMode (horizontalPart D.inverseSquarePart) k ρ z = 0 ∧ angularMode (verticalPart D.inverseSquarePart) k ρ z = 0
  inverseSquare_weight : harmonicWeightSqOn D.inverseSquareModes D.inverseSquarePart ≤
    ENNReal.ofReal (D.inverseSquareBound ^ 2)
  inverseSquareBound_nonneg : 0 ≤ D.inverseSquareBound
  shift_weighted : ∀ i, Integrable (fun y => ‖D.shiftField i y‖ ^ 2 * ‖d.adjoint j p y‖ ^ 2) ∧
    Integrable (fun y => ‖y‖ ^ 2 * ‖D.shiftGrad i y‖ ^ 2 * ‖d.adjoint j p y‖ ^ 2)
  shift_bound : ∀ i, Real.sqrt (∫ y, ‖D.shiftField i y‖ ^ 2 * ‖d.adjoint j p y‖ ^ 2) ≤ D.shiftBound i
  shiftGrad_bound : ∀ i, Real.sqrt (∫ y, ‖y‖ ^ 2 * ‖D.shiftGrad i y‖ ^ 2 * ‖d.adjoint j p y‖ ^ 2) ≤ D.shiftGradBound i

def InverseSquareConstStatement (m : ℕ) (H : ℝ) : Prop :=
  0 ≤ H ∧ ∀ v G K, IsSecondOrderField m v G K →
    Integrable (fun y => ‖v y‖ ^ 2 / ‖y‖ ^ 2) ∧ (∫ y, ‖v y‖ ^ 2 / ‖y‖ ^ 2) ≤ H ^ 2 * ∫ y, entrySq (G y)

def WeightedInverseSquareStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H → ∀ F : Space → Space, AEStronglyMeasurable F volume →
      MemLp (fun y => ‖y‖ • F y) 2 volume → harmonicWeightSq F ≠ ⊤ →
      |∫ y, inner ℝ (v y) (F y)| ≤ Real.sqrt (harmonicWeightSq F).toReal * Real.sqrt (∫ y, entrySq (G y))

def AdjointRepresentationStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N) (j : Fin k) (p : Fin k → ℝ) (D : AdjointDual k),
    IsAdjointDual α d j p D → ContDiff ℝ 1 (d.profile p) → (∀ y, divergenceAt (d.profile p) y = 0) →
    (∃ C : ℝ, ∀ y, ‖d.profile p y‖ ≤ C * (1 + ‖y‖)⁻¹ ∧ ‖d.gradProfile p y‖ ≤ C * (1 + ‖y‖) ^ (-2 : ℝ)) →
    IsSolenoidalL2 (d.adjoint j p) →
    ∀ v G H, IsSecondOrderField d.order v G H → MemLp (driftField α (d.rotationRate p) v G) 2 volume →
      l2Pair (d.localField α p v G H 0) (d.adjoint j p) + l2Pair (negSecondTrace H) (d.adjointSharp j p)
          - ∑ l, d.adjointPin j p l * pinValue (d.smoothPin l) G
        = l2Pair (negSecondTrace H) D.dualField + D.potentialScale * (∫ y, entryInner (G y) (D.potentialGrad y))
          - (∫ y, entryInner (G y) (D.fluxField y)) + l2Pair v (D.remainderField α d j p)

def PowerPairingStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (m : ℕ) (ζ : Space → Space) (Dζ : Space → (Space →L[ℝ] Space)),
    ∀ Hζ : Space → (Space →L[ℝ] Space →L[ℝ] Space), IsAdjointRegular ζ Dζ Hζ → AEStronglyMeasurable ζ volume →
    ∀ v G H P, IsSecondOrderField m v G H → IsWeakFractionalPower α v P →
      MemLp (lowPowerAt (α - 1) ζ) 2 volume ∧
        l2Pair P ζ = l2Pair (negSecondTrace H) (lowPowerAt (α - 1) ζ)

end Reduction

end CellCert

end Breakdown
