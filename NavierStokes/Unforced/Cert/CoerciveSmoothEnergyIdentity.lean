/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityBounds
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityTransport
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentitySumSecondPartials
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityStretch
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentitySliceIntegrable
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityTime
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityRest

/-!
# The energy identity for a smooth perturbation

## Motivation

The multiplier field of the coercive theorems contains `−Δv`. Paired with the linearized
equation, this term gives the positive main part of the estimate. This module proves the
identity that computes the pairing for a smooth perturbation. It serves the coercive estimate
of a certificate (question `unforced`). The chains coercive and cell reach it.

## The idea

Write `smoothRight P W v = T v − Δv + A`, with the transport part `T v` and the advection part
`A = (W·∇)v + (v·∇)W`, and `ω = curl v`. Pair with `−Δv` at a fixed time and integrate by parts in
space. The transport part gives `(1/P) ∫ ∇∂_σ v : ∇v + ¼ ∫ |ω|²`. The middle term gives
`∫ |Δv|² = ∫ |∇ω|²`. The advection part gives the integral of the stretch form. The integrand
`∇∂_σ v : ∇v` of the first integral is `½ ∂_σ |∇v|²`, and its integral over one period vanishes
at each point because `v` is periodic in time. Hence
`∫∫ smoothRight · (−Δv) = ∫∫ (|∇ω|² + ¼ |ω|² + stretchForm W v ∇v)` over one period. The slice
identity needs integrability at the time in question (`SliceBounds`), which holds at almost
every time.

## Main results

* **all** `Breakdown.Coercive.energyIdentitySmoothHolds_proof`: the proposition
  `EnergyIdentitySmoothHolds`. For `P > 0`, a divergence-free periodic profile `W` of class
  `C²` with `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2`, and a smooth perturbation `v`:
  `∫∫ smoothRight P W v · (−Δv) = ∫∫ (|∇ω|² + ¼ |ω|² + stretchForm W v ∇v)` over one period.
* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.slice_identity`: at a time `σ` with
  `SliceBounds P v σ`,
  `∫ smoothRight · (−Δv) = (1/P) ∫ timePair v σ + ∫ (|∇ω|² + ¼ |ω|² + stretchForm W v ∇v)`, with
  integrals over `ℝ³`.
* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.slice_identity_ae`: the same
  identity for almost every time of `[0, 1]`.

## Relations

The proposition `Breakdown.Coercive.EnergyIdentitySmoothHolds` is defined in
`NavierStokes.Unforced.Cert.CoerciveNodes`. The three parts of the slice identity are
`Breakdown.Coercive.SmoothEnergyIdentityInternal.transport_slice`,
`Breakdown.Coercive.SmoothEnergyIdentityInternal.sumSecondPartials_slice` and
`Breakdown.Coercive.SmoothEnergyIdentityInternal.stretch_slice`; the time term is treated by
`Breakdown.Coercive.SmoothEnergyIdentityInternal.time_term_zero`. The result is a node of
`Breakdown.Coercive.multiplierDensityHolds_proof` and
`Breakdown.Coercive.pieceMultiplierDensityHolds_proof`.
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity` repeats the argument for a
profile with a weak second derivative.

## What stays open

Nothing: the identity holds for every smooth perturbation and every profile with the stated
properties. It is an identity; the sign of the stretch form is not decided here.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEnergyIdentityInternal

open EnergyIdentityInternal

theorem slice_identity (P : ℝ) (W v : ℝ → Space → Space)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWd : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdec : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hv : IsSmoothPerturbation P v) (σ : ℝ) (hs : SliceBounds P v σ) :
    ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)) =
      (1 / P) * (∫ y, timePair v σ y)
      + ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
        + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchForm W v (gradField v) σ y) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := slice_integrable P W v hW hWdec hv σ hs
  simp_rw [smoothRight_split]
  rw [integral_add _ i3, integral_add i1 i2, integral_add _ i7, integral_add i5 i6,
    transport_slice P v hv σ hs, sumSecondPartials_slice P v hv σ hs, stretch_slice P W v hW hWd hWdec hv σ hs]
  all_goals first | exact i5.add i6 | exact i1.add i2 | ring

theorem slice_identity_ae (P : ℝ) (W v : ℝ → Space → Space)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWd : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdec : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hv : IsSmoothPerturbation P v) :
    (fun σ => ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun σ => (1 / P) * (∫ y, timePair v σ y)
        + ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
          + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchForm W v (gradField v) σ y) := by
  filter_upwards [slice_bounds_ae P v hv] with σ hs
  exact slice_identity P W v hW hWd hWdec hv σ hs

end SmoothEnergyIdentityInternal

open SmoothEnergyIdentityInternal in
theorem energyIdentitySmoothHolds_proof : EnergyIdentitySmoothHolds := by
  intro P W v _ hW _ hWd hWdec hv
  rw [integral_congr_ae (slice_identity_ae P W v hW hWd hWdec hv),
    integral_add ((time_integrable P v hv).const_mul _) (rest_integrable P W v hW hWdec hv),
    integral_const_mul, time_term_zero P v hv, mul_zero, zero_add]

end Coercive

end Breakdown
