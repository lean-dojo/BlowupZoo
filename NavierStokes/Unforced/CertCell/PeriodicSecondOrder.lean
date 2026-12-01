/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.CertCell.BridgeStatements

/-!
# A perturbation is a periodic field of second order

Every perturbation of the coercive estimate is a periodic field of second order, the class of fields
`(v, G, H)` that the cell calculus works with.
`Breakdown.CertCell.CellCalculus.periodicSecondOrder_of_perturbation` proves
`IsPeriodicSecondOrder v G H` for every perturbation, given `Bridge.VelocitySixthIntegralHolds` and
`Bridge.HessianEnergyIdentityHolds`. The second statement is needed because a perturbation has only
the trace of `H` square integrable over a period, not all of `H`. Eight modules use the theorem,
among them `NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` and
`NavierStokes.Unforced.CertCell.AssemblyRowRemoval`.

## Motivation

The cell calculus works with fields `(v, G, H)` of period one in time whose velocity has a
finite `L⁶` integral and whose gradient and second derivative are square integrable over a
period (`IsPeriodicSecondOrder`). A perturbation of the coercive estimate is defined with the
trace of the second derivative square integrable, not the full second derivative. This
module bridges the two. It serves the cell calculus of the cell layer (question `unforced`).

## The idea

All clauses but two are clauses of `IsPerturbation`. The `L⁶` clause is the statement
`VelocitySixthIntegralHolds`. For the second derivative, the Hessian energy identity says
that the integral over a period and space of the sum of squares of all entries of `H`
equals the integral of the square of the trace `∑ j, H e_j e_j`; the latter is finite for a
perturbation.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.periodicSecondOrder_of_perturbation`: given the
  statements `Bridge.VelocitySixthIntegralHolds` and `Bridge.HessianEnergyIdentityHolds`, every
  perturbation `(v, G, H, g)`, for every symmetry set and period, satisfies
  `IsPeriodicSecondOrder v G H`.

This is the only declaration of the module.

## Relations

`Breakdown.CertCell.CellCalculus.IsPeriodicSecondOrder` is defined in
`NavierStokes.Unforced.CertCell.CellCalculusStatements` and the two hypotheses in
`NavierStokes.Unforced.CertCell.BridgeStatements`; they are proved in
`NavierStokes.Unforced.CertCell.VelocitySixthIntegral` and
`NavierStokes.Unforced.CertCell.SecondDerivEnergyIdentity`. The theorem is used in eight
modules, among them `NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow`,
`NavierStokes.Unforced.CertCell.AssemblyRowRemoval` and
`NavierStokes.Unforced.CertCell.AssemblyBandIntegrable`.
`NavierStokes.Unforced.CertCell.ModeAxisPlainIntegrable` uses it to reach the time harmonics
of a perturbation.

## What stays open

The theorem is an implication from two statements about perturbations, which other modules
prove. Nothing else is assumed.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

/-- If `Bridge.VelocitySixthIntegralHolds` and `Bridge.HessianEnergyIdentityHolds`, then every
perturbation is a periodic field of second order. That is, `IsPerturbation Γ P v G H g` implies
`IsPeriodicSecondOrder v G H`, for every set of symmetries `Γ` and every period `P`. The first
hypothesis gives the `L⁶` clause, and the second gives that all entries of `H` are square integrable
over a period, where a perturbation has only the trace of `H`. -/
theorem periodicSecondOrder_of_perturbation (h4 : Bridge.VelocitySixthIntegralHolds)
    (h5 : Bridge.HessianEnergyIdentityHolds) (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) : IsPeriodicSecondOrder v G H where
  measurable_velocity := hv.measurable_velocity
  measurable_gradient := hv.measurable_gradient
  measurable_secondDeriv := hv.measurable_secondDeriv
  periodic_velocity := hv.periodic_velocity
  periodic_gradient := hv.periodic_gradient
  periodic_secondDeriv := hv.periodic_secondDeriv
  weak_gradient := hv.weak_gradient
  weak_secondDeriv := hv.weak_secondDeriv
  divergence_free := hv.divergence_free
  sixth_power_integrated := h4 Γ P v G H g hv
  gradient_finite := hv.gradient_finite
  hessian_finite := by
    show periodLIntegral (fun σ y => Bridge.hessFrobSq (H σ y)) < ⊤
    rw [h5 Γ P v G H g hv]
    exact hv.sumSecondPartials_finite

end CellCalculus

end CertCell

end Breakdown
