/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsSetting
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartialsModes

/-!
# The viscous term of the eps estimate for mode weights

## Motivation

In the eps pairing the viscous term `−Δv` of the linearized operator has no sign. This
module bounds its contribution for one mode from below by minus the gradient term. It serves
the coercive estimate of a certificate (question `unforced`). The chains coercive and cell
reach it.

## The idea

The integrand with `−Δv` in the second slot is `Re(i ε_ι ω_ι · conj(−Δω_ι))`, with the curl mode
`ω_ι` of `v` and the weight `ε_ι = epsW` of the class of `ι`. With a constant weight its integral
over `ℝ³` would vanish. With a Lipschitz weight an integration by parts leaves a term with
`∇ε_ι` only, and it is at most `‖∇ε_ι‖ |∇ω_ι| |ω_ι|`, which is `epsGradTerm`. The module applies
the general bound for a Lipschitz weight to `ε_ι`; admissible weights are Lipschitz with
`|ε_ι| ≤ epsSup` and `‖∇ε_ι‖ ≤ epsGradSup`.

## Main results

* **all** `Breakdown.Coercive.SmoothEpsInternal.epsSumSecondPartials_lower`: if
  `WeightedSumSecondPartialsPairingHolds` holds, then in an `EpsSetting`, for every mode `ι` and
  every time `σ`, `−∫ epsGradTerm ≤ ∫ Re(i ε_ι ω_ι · conj(ω_ι(−Δv)))`, with integrals over `ℝ³`.

This is the only declaration of the module.

## Relations

The general bound is `Breakdown.Coercive.Internal.SmoothEpsSumSecondPartials.mode_lower` of
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartialsModes`. The proposition
`Breakdown.Coercive.WeightedSumSecondPartialsPairingHolds` is defined in
`NavierStokes.Unforced.Cert.CoerciveNodes`. The result is used by
`Breakdown.Coercive.SmoothEpsInternal.epsMode_bound`.

## What stays open

The proposition on the weighted pairing of two Laplacians is a hypothesis here. It is proved
in `NavierStokes.Unforced.Cert.CoerciveSmoothSumSecondPartialsPairing`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEpsInternal

theorem epsSumSecondPartials_lower (hSsp : WeightedSumSecondPartialsPairingHolds) {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v) (ι : ℤ × ℤ) (σ : ℝ) :
    -(∫ y, epsGradTerm m v ι σ y) ≤ ∫ y, epsIntegrand m v (negSumSecondPartials v) ι σ y := by
  obtain ⟨K, hK⟩ := hS.admissible.epsW_increment (m.classOf ι)
  exact Internal.SmoothEpsSumSecondPartials.mode_lower hSsp hS.smooth hK
    (fun y => hS.admissible.epsW_le (m.classOf ι) y) (fun y => hS.admissible.epsW_grad_le (m.classOf ι) y) ι σ

end SmoothEpsInternal

end Coercive

end Breakdown
