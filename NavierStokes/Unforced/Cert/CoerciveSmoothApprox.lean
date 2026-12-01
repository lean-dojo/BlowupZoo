/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothApproxClass
public import NavierStokes.Unforced.Cert.CoerciveSmoothApproxLimits

/-!
# Every perturbation is a limit of smooth perturbations

The density inequality of the coercive theorems is first proved for smooth perturbations, so every
perturbation must be a limit of smooth ones in the norms of the estimate.
`Breakdown.Coercive.smoothApproximationHolds_proof` proves this, the proposition
`SmoothApproximationHolds`: every perturbation `(v, G, H, g)` has a sequence `u` with
`IsSmoothApproximation P v G H g u`. The proof takes the mollifications of `v` in time and space.
`NavierStokes.Unforced.Cert.CoerciveMain` and `NavierStokes.Unforced.Cert.ExtendedCoerciveMain` use
it as a node of the coercive theorems.

## Motivation

The density inequality of the coercive theorems is first proved for smooth perturbations,
where one can integrate by parts, and then passed to the limit. For this, every perturbation of
the linearized equation must be a limit of smooth ones in the norms of the estimate. This
module proves that such a sequence of smooth perturbations exists. It serves the coercive
estimate of a certificate (question `unforced`). The chains coercive and cell reach it.

## The idea

A perturbation `(v, G, H, g)` is a velocity `v`, periodic in time, with a weak gradient `G`, a
weak second derivative `H` and a transport part `g`. The approximants are the mollifications
`u_n = κ_n * v` in time and space, with smooth kernels `κ_n` whose supports shrink to the
origin. Each `u_n` is a smooth perturbation. Four integrals over one period tend to zero:
`∫∫ |∇u_n − G|²`, `∫∫ |∇²u_n − H|²`, `∫∫ |u_n − v|² / (1 + |y|)²` and `∫∫ |T u_n − g|²`, where
`T u = (1/P) ∂_σ u + ½ u + ½ (y·∇) u` is the transport part of `u`.

## Main results

* **all** `Breakdown.Coercive.smoothApproximationHolds_proof`: the proposition
  `SmoothApproximationHolds`. For every set of symmetries `Γ`, every `P` and every perturbation
  `(v, G, H, g)` in the sense of `IsPerturbation Γ P v G H g` there is a sequence `u` with
  `IsSmoothApproximation P v G H g u`. The sequence of the proof is the mollification of `v`.

This is the only declaration of the module.

## Relations

`Breakdown.Coercive.SmoothApproximationHolds`, `Breakdown.Coercive.IsSmoothApproximation` and
`Breakdown.Coercive.IsSmoothPerturbation` are defined in
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The proof combines
`Breakdown.Coercive.Internal.SmoothApprox.mollify_isSmoothPerturbation` with the four limits of
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxLimits`. The result is a node of
`Breakdown.Coercive.multiplierDensityHolds_proof`,
`Breakdown.Coercive.pieceMultiplierDensityHolds_proof` and
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof`, and it is used in
`NavierStokes.Unforced.CertCell.ActuatorPairingGradientDensity`.

## What stays open

Nothing: the statement is proved for every perturbation. The approximants are not asked to
keep the symmetries `Γ`; `IsSmoothPerturbation` does not mention them. The passage to the limit
in the density inequality is the subject of other modules.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology Convolution
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

open Internal.SmoothApprox in
/-- Every perturbation is a limit of smooth perturbations (`SmoothApproximationHolds`). That is, for
every set of symmetries `Γ`, every `P` and every perturbation `(v, G, H, g)` there is a sequence `u`
with `IsSmoothApproximation P v G H g u`. The proof takes `u n = mollify n v`, which is a smooth
perturbation by `mollify_isSmoothPerturbation`, and the four limits are `mollify_gradient_tendsto`,
`mollify_secondDeriv_tendsto`, `mollify_weighted_tendsto` and `mollify_transport_tendsto`. -/
theorem smoothApproximationHolds_proof : SmoothApproximationHolds := by
  intro Γ P v G H g hv
  exact ⟨fun n => mollify n v, fun n => mollify_isSmoothPerturbation hv n,
    mollify_gradient_tendsto hv, mollify_secondDeriv_tendsto hv, mollify_weighted_tendsto hv,
    mollify_transport_tendsto hv⟩

end Coercive

end Breakdown
