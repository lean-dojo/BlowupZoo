/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.FiniteRank
public import BoussinesqBlowup.Boundary.Interfaces.ProfileSpec
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness
import PDE.FDeriv.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# The jets of the frozen profile at the origin

## Motivation

Which numbers of the profile enter the equation of the second-order jets at the origin, the jet
ODE behind Part I, Lemma 4.7? This module computes them for every profile with
`FrozenProfile.Spec`: the second-order jets of the residual and of the range of the strain mode
(step 2 of the outline, the finite-rank split; the jet equation that uses them also serves
step 3; question `bb-steps`).

## The idea

The profile is smooth on the closed upper half-plane only, so a jet at the origin is the limit of
a derivative from the open upper half-plane (`originLimit`). For a profile with
`FrozenProfile.Spec`, the vorticity is odd, the temperature even and zero on the vertical axis,
and the exact stream function odd, zero on the boundary and `C⁴` up to it, so the jet lemmas of
PDEAtlas apply with every jet a limit from the upper half-plane. Write
`ω̄_x(0) = xDerivAtOrigin ω̄`, `ω̄_xy(0) = mixedDerivAtOrigin ω̄`, `θ̄_xx(0) = xxDerivAtOrigin θ̄`,
`θ̄_xyx(0) = mixedDerivAtOrigin θ̄_x` and `ū_x(0) = originLimit ū_x`.

* The residuals of Part I (2.18) are the rescaled tendencies of the profile: `F̄₁` of the
  vorticity, `F̄₂ = ∂ₓF̄_θ` of `θ_x` and `F̄₃ = ∂ᵧF̄_θ` of `θ_y`. The jet lemmas expand two
  derivatives of a tendency by the product rule on the open half-plane and pass to the limit
  term by term. With `ψ̄_xy(0) = -ū_x(0)`, with `ψ̄_xyy(0) = -ω̄_x(0)` from `-Δψ̄ = ω̄`, and with
  `c̄_θ = c̄_l + 2 c̄_ω`, the residual jets are
  `∂ₓ∂ᵧF̄₁(0) = (c̄_ω - 2 c̄_l) ω̄_xy(0) - ω̄_x(0)² + θ̄_xyx(0)` and
  `∂ₓ∂ᵧF̄₂(0) = ∂ₓ²F̄₃(0) = (2 c̄_ω - 2 c̄_l - ū_x(0)) θ̄_xyx(0) - 2 ω̄_x(0) θ̄_xx(0)`.
* The strain range `f̄_{c_ω}` of Part I (4.9) has the components `ω̄ - x ω̄_x + y ω̄_y`,
  `θ̄_x - x θ̄_xx + y θ̄_xy` and `3 θ̄_y - x θ̄_xy + y θ̄_yy`. Two derivatives of a component leave
  one second derivative of the profile and third derivatives multiplied by `x` or `y`. The third
  derivatives have limits at the origin and the coordinates tend to zero, so the jets of the
  strain range are `ω̄_xy(0)`, `θ̄_xyx(0)`, `θ̄_xyx(0)`.

These are the profile constants of the jet ODE behind Part I, Lemma 4.7: the entries
`λ₁ = c̄_ω - 2 c̄_l`, `λ₂ = λ₃ = 2 c̄_ω - 2 c̄_l - ū_x(0)` of the matrix of Part II (3.28), which
appear above as the coefficients of `ω̄_xy(0)` and `θ̄_xyx(0)`, and the strain forcing vector
`(ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`.

## Main results

* `originLimit_eq_of_tendsto`, `tendsto_originLimit`: a limit at the origin from the upper
  half-plane is the value of `originLimit`, and a function with such a limit tends to its
  `originLimit` (all functions).
* `FrozenProfile.Spec.isJetStream`, `FrozenProfile.Spec.oddVorticity`,
  `FrozenProfile.Spec.evenTemperature`: the exact stream function, the vorticity and the
  temperature of the profile are in the classes `IsJetStream`, `IsOddJetField 4` and
  `IsEvenAxisJetField 4` of the jet lemmas (all profiles with `P.Spec`).
* `FrozenProfile.Spec.tendsto_xDeriv_vorticity`, `tendsto_mixedDeriv_vorticity`,
  `tendsto_xxDeriv_temperature`, `tendsto_mixedDeriv_eta`, `tendsto_strain`, `tendsto_uxy`: the
  derivatives `ω̄_x`, `ω̄_xy`, `θ̄_xx`, `θ̄_xyx`, `ψ̄_xy` and `ψ̄_xyy` tend at the origin to
  `ω̄_x(0)`, `ω̄_xy(0)`, `θ̄_xx(0)`, `θ̄_xyx(0)`, `-ū_x(0)` and `-ω̄_x(0)` (all profiles with
  `P.Spec`).
* `FrozenProfile.Spec.eqOn_residual_eta`, `FrozenProfile.Spec.eqOn_residual_xi`: on the open
  upper half-plane `F̄₂` and `F̄₃` are the rescaled tendencies of `θ_x` and `θ_y` of the profile
  (all profiles with `P.Spec`).
* `FrozenProfile.Spec.tendsto_mixedDeriv_residual_omega`,
  `FrozenProfile.Spec.tendsto_mixedDeriv_residual_eta`,
  `FrozenProfile.Spec.tendsto_xxDeriv_residual_xi`: `∂ₓ∂ᵧF̄₁`, `∂ₓ∂ᵧF̄₂` and `∂ₓ²F̄₃` tend at the
  origin to the residual jets displayed above (all profiles with `P.Spec`).
* `FrozenProfile.Spec.xxDerivAtOrigin_residual_xi`: `∂ₓ²F̄₃(0) = ∂ₓ∂ᵧF̄₂(0)` (all profiles with
  `P.Spec`).
* `FrozenProfile.Spec.tendsto_mixedDeriv_strainRange_omega`,
  `FrozenProfile.Spec.tendsto_mixedDeriv_strainRange_eta`,
  `FrozenProfile.Spec.tendsto_xxDeriv_strainRange_xi`: `∂ₓ∂ᵧf̄_{c_ω,1}`, `∂ₓ∂ᵧf̄_{c_ω,2}` and
  `∂ₓ²f̄_{c_ω,3}` tend at the origin to `ω̄_xy(0)`, `θ̄_xyx(0)` and `θ̄_xyx(0)` (all profiles with
  `P.Spec`).

## Relations

The hypothesis is `FrozenProfile.Spec` (`Interfaces/ProfileSpec.lean`). The residual is
`FrozenProfile.residual` (`Interfaces/Profile.lean`), the strain range is
`FrozenProfile.strainRange` (`Interfaces/FiniteRank.lean`), and the jets are `originLimit`,
`xDerivAtOrigin`, `mixedDerivAtOrigin` and `xxDerivAtOrigin` (`Interfaces/Perturbation.lean`).
The jet lemmas are `Boussinesq.tendsto_mixedDeriv_vorticityTendency`,
`Boussinesq.tendsto_mixedDeriv_etaTendency`,
`Boussinesq.tendsto_partialDeriv_partialDeriv_xiTendency` and
`Boussinesq.IsJetStream.tendsto_stream_xyy` of PDEAtlas.

Later modules use the results as follows. `FiniteRank/JetEvolution.lean` inserts the residual
jets into the jet equation of the perturbation (`hasDerivAt_perturbationJets`), which
`Stability/Characteristics.lean` uses for the two Taylor components of the energy.
`FiniteRank/JetEvolution.lean` uses `∂ₓ²F̄₃(0) = ∂ₓ∂ᵧF̄₂(0)`
(`FrozenProfile.Spec.xxDerivAtOrigin_residual_xi`) for the two nonlinear modes
(`FrozenProfile.Spec.nonlinearFunctional_perturbation_group`). `FiniteRank/ModeJets.lean` uses
the jets of
the strain range for the jets of the linearized operator
(`FrozenProfile.Spec.jets_of_linearizedOperator`), and `FiniteRank/KernelJets.lean` for the
initial jets of the strain mode (`jetKernel_zero_strain`). `FiniteRank/ProfileTaylor.lean` and
`Stability/Linearization.lean` use the limits of the profile derivatives.
`Stability/Linearization.lean`, `Stability/JetDefect.lean` and `Stability/ModifiedSystem.lean`
use the residuals as rescaled tendencies (`FrozenProfile.Spec.eqOn_residual_eta`,
`FrozenProfile.Spec.eqOn_residual_xi`). For 3D Euler, `JetIdentity.lean`, `JetScalars.lean`,
`RemainderJets.lean` and `ResidualComparison.lean` in `EulerBlowup/Boundary/Stability/` use the
residual jets, and `OperatorJets.lean`, `PlanarJets.lean` and other modules of that folder use
the limits of the profile derivatives. `originLimit_eq_of_tendsto` and `tendsto_originLimit` are
used in many modules of both libraries.

## What stays open

`FrozenProfile.Spec` is a hypothesis: it is not proved here for any profile. The values of the
jets are not computed. The inequalities that involve the jets of the profile and of its residual,
for example `ScalarInequalities.taylor_omega` and `ScalarInequalities.nonlinearMode_omega`, are
hypotheses (the field `NumericalBounds.scalar`).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Set PDE PDE.Common IncompressibleFlow
open Boussinesq (IsSmoothToBoundary IsOddJetField IsEvenAxisJetField IsJetStream
  rescaledVorticityTendency rescaledTemperatureTendency rescaledEtaTendency rescaledXiTendency)
open scoped Topology

set_option linter.missingDocs true

/-- A limit at the origin from the upper half-plane is `originLimit`: if `f → L` along
`𝓝[upperHalfPlane] 0`, then `originLimit f = L`. The modules on jets use it to identify a jet
with its formula. Proof: the origin is a limit point of the open upper half-plane, so the limit
is unique. -/
theorem originLimit_eq_of_tendsto {f : ℝ^2 → ℝ} {L : ℝ}
    (h : Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 L)) : originLimit f = L := by
  have := Boussinesq.neBot_upperHalfPlane_axis.mono (nhdsWithin_mono _ inter_subset_left)
  exact h.limUnder_eq

/-- An existing limit at the origin from the upper half-plane is `originLimit`: if `f` has a limit
there, then `f → originLimit f`. It turns the existence of a limit, which regularity up to the
boundary gives, into a limit with a named value. Proof: `originLimit_eq_of_tendsto`. -/
theorem tendsto_originLimit {f : ℝ^2 → ℝ} (h : ∃ L, Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 L)) :
    Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 (originLimit f)) := by
  obtain ⟨L, hL⟩ := h
  rwa [originLimit_eq_of_tendsto hL]

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- The exact stream function `ψ̄` of a profile with `P.Spec` is a stream function for the jet
lemmas: `C⁴` on the closed upper half-plane, odd in `x₁` and zero on the boundary. With
`oddVorticity` and `evenTemperature` this gives the hypotheses of the jet lemmas of PDEAtlas.
Proof: `FrozenProfile.Spec.streamFunction_regular` (`Stream/ProfileStream.lean`) and the field
`stream` of `FrozenProfile.Spec`. -/
theorem isJetStream : IsJetStream P.streamFunction where
  contDiffOn := hP.streamFunction_regular
  odd x hx := by
    have := hP.stream.odd x (le_of_lt (show 0 < x 1 from hx))
    simp only [this, neg_one_mul]
  boundary x hx := by
    have hxe : x = horizontalBoundaryPoint (x 0) := by
      ext i
      fin_cases i
      · simp
      · simpa using hx
    rw [hxe]
    exact hP.stream.boundary (x 0)

/-- The vorticity `ω̄` of a profile with `P.Spec` is an odd field for the jet lemmas: of class `C⁴`
up to the boundary and odd in `x₁`. The modules on jets of both libraries use it for the limits
of the derivatives of `ω̄` at the origin. Proof: the fields `vorticity_regular` and `symmetric`
of `FrozenProfile.Spec`. -/
theorem oddVorticity : IsOddJetField 4 P.vorticity where
  smooth := IsSmoothToBoundary.of_contDiffOn hP.vorticity_regular.contDiffOn
  odd x hx := by
    have := hP.symmetric.vorticity_odd x (le_of_lt (show 0 < x 1 from hx))
    simp only [this, neg_one_mul]

/-- The temperature `θ̄` of a profile with `P.Spec` is an even field vanishing on the axis for the
jet lemmas: of class `C⁴` up to the boundary, even in `x₁` and zero on the vertical axis. Its
derivatives `θ̄_x` and `θ̄_y` are then an odd field and an even field vanishing on the axis, the
classes of the components `η` and `ξ`. Proof: the fields `temperature_regular` and `symmetric`
of `FrozenProfile.Spec`. -/
theorem evenTemperature : IsEvenAxisJetField 4 P.temperature where
  smooth := IsSmoothToBoundary.of_contDiffOn hP.temperature_regular.contDiffOn
  even x hx := by
    have := hP.symmetric.temperature_even x (le_of_lt (show 0 < x 1 from hx))
    simp only [this, one_mul]
  axis x hx hx0 := hP.symmetric.temperature_axis x hx0 (le_of_lt (show 0 < x 1 from hx))

/-- `∂ₓω̄ → ω̄_x(0) = xDerivAtOrigin ω̄` at the origin from the upper half-plane. This jet is the
denominator of the rate `c̄_l` and enters the residual jets through `ψ̄_xyy(0) = -ω̄_x(0)`. Proof:
the derivatives up to order four of a field that is `C⁴` up to the boundary have limits at the
origin (`Boussinesq.IsSmoothToBoundary.exists_tendsto` of PDEAtlas), and `tendsto_originLimit`
names the limit. -/
theorem tendsto_xDeriv_vorticity :
    Tendsto (∂[0] P.vorticity) (𝓝[upperHalfPlane] 0) (𝓝 (xDerivAtOrigin P.vorticity)) :=
  tendsto_originLimit (hP.oddVorticity.smooth.exists_tendsto [0] (by norm_num))

/-- `∂ₓ∂ᵧω̄ → ω̄_xy(0) = mixedDerivAtOrigin ω̄` at the origin from the upper half-plane. It is the
first component of the strain forcing vector of the jet ODE. Proof: as for
`tendsto_xDeriv_vorticity`. -/
theorem tendsto_mixedDeriv_vorticity :
    Tendsto (∂[0] (∂[1] P.vorticity)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.vorticity)) :=
  tendsto_originLimit (hP.oddVorticity.smooth.exists_tendsto [0, 1] (by norm_num))

/-- `∂ₓ²θ̄ → θ̄_xx(0) = xxDerivAtOrigin θ̄` at the origin from the upper half-plane. This jet is
the numerator of the rate `c̄_l = 2 θ̄_xx(0) / ω̄_x(0)` and enters the residual jets of `θ_x` and
`θ_y`. Proof: as for `tendsto_xDeriv_vorticity`. -/
theorem tendsto_xxDeriv_temperature :
    Tendsto (∂[0] (∂[0] P.temperature)) (𝓝[upperHalfPlane] 0)
      (𝓝 (xxDerivAtOrigin P.temperature)) :=
  tendsto_originLimit (hP.evenTemperature.smooth.exists_tendsto [0, 0] (by norm_num))

/-- `∂ₓ∂ᵧ∂ₓθ̄ → θ̄_xyx(0)` at the origin from the upper half-plane, where
`θ̄_xyx(0) = mixedDerivAtOrigin P.state.eta` is the mixed jet of the component `θ̄_x` of the
profile state. It is the second and the third component of the strain forcing vector. Proof: on
the open half-plane `P.state.eta` is `∂ₓθ̄` (`FrozenProfile.state_eta_eqOn`), and the third
derivatives of `θ̄` have limits at the origin. -/
theorem tendsto_mixedDeriv_eta :
    Tendsto (∂[0] (∂[1] (∂[0] P.temperature))) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.state.eta)) := by
  rw [mixedDerivAtOrigin_congr P.state_eta_eqOn]
  exact tendsto_originLimit (hP.evenTemperature.smooth.exists_tendsto [0, 1, 0] (by norm_num))

omit hP in
/-- `ū_x = -ψ̄_xy`. -/
theorem velocityDeriv_zero_zero :
    EqOn (P.velocityDeriv 0 0) (fun x ↦ -(∂[0] (∂[1] P.streamFunction)) x) upperHalfPlane := by
  have : (fun y ↦ planarStreamVelocity P.streamFunction y 0) =
      fun y ↦ -(∂[1] P.streamFunction) y := by
    funext y
    simp [planarStreamVelocity]
  intro x hx
  rw [P.velocityDeriv_eqOn 0 0 hx, this, partialDeriv_neg_fun]

/-- `∂ₓ∂ᵧψ̄ → -ū_x(0)` at the origin from the upper half-plane, with
`ū_x(0) = originLimit (P.velocityDeriv 0 0)` the strain of the exact velocity. This is the form
in which the jet lemmas take the strain. Proof: `ψ̄_xy` has a limit because `ψ̄` is `C⁴` up to the
boundary, and `ū_x = -ψ̄_xy` on the open half-plane (`velocityDeriv_zero_zero`). -/
theorem tendsto_strain :
    Tendsto (∂[0] (∂[1] P.streamFunction)) (𝓝[upperHalfPlane] 0)
      (𝓝 (-originLimit (P.velocityDeriv 0 0))) := by
  obtain ⟨L, hL⟩ := hP.isJetStream.exists_tendsto [0, 1] (by norm_num)
  have h2 : Tendsto (P.velocityDeriv 0 0) (𝓝[upperHalfPlane] 0) (𝓝 (-L)) :=
    hL.neg.congr' (eventuallyEq_nhdsWithin_of_eqOn velocityDeriv_zero_zero.symm)
  rw [originLimit_eq_of_tendsto h2, neg_neg]
  exact hL

/-- `∂ₓ∂ᵧ²ψ̄ → -ω̄_x(0)` at the origin from the upper half-plane, that is `ū_xy(0) = ω̄_x(0)`. It
turns the term `-ū_xy(0) ω̄_x(0)` of the vorticity jet into `-ω̄_x(0)²`. Proof:
`Boussinesq.IsJetStream.tendsto_stream_xyy` of PDEAtlas, from `-Δψ̄ = ω̄` and `ψ̄_xxx(0) = 0`. -/
theorem tendsto_uxy :
    Tendsto (∂[0] (∂[1] (∂[1] P.streamFunction))) (𝓝[upperHalfPlane] 0)
      (𝓝 (-xDerivAtOrigin P.vorticity)) :=
  hP.isJetStream.tendsto_stream_xyy hP.stream.poisson hP.tendsto_xDeriv_vorticity

omit hP in
/-- The vorticity residual is the rescaled vorticity tendency of the profile. -/
theorem vorticityResidual_eq :
    EqOn P.vorticityResidual (rescaledVorticityTendency P.spatialRate P.vorticityRate P.vorticity
      (∂[0] P.temperature) P.streamFunction) upperHalfPlane := fun x hx ↦ by
  rw [P.vorticityResidual_eqOn hx]
  simp only [rescaledVorticityTendency]
  ring

omit hP in
/-- The temperature residual is the rescaled temperature tendency of the profile. -/
theorem temperatureResidual_eq :
    EqOn P.temperatureResidual (rescaledTemperatureTendency P.spatialRate P.temperatureRate
      P.temperature P.streamFunction) upperHalfPlane := fun x hx ↦ by
  rw [P.temperatureResidual_eqOn hx]
  simp only [rescaledTemperatureTendency]
  ring

/-- **The vorticity residual jet**: `∂ₓ∂ᵧF̄₁ → (c̄_ω - 2 c̄_l) ω̄_xy(0) - ω̄_x(0)² + θ̄_xyx(0)` at
the origin from the upper half-plane, for a profile with `P.Spec`. The limit is the constant term
`∂_xy F̄₁(0)` of the first nonlinear functional, and the jet equation of the perturbation uses
this value (`hasDerivAt_perturbationJets`). Proof: `F̄₁` is the rescaled vorticity tendency of
the profile, so the jet formula `Boussinesq.tendsto_mixedDeriv_vorticityTendency` of PDEAtlas
applies with the limits of the profile derivatives, and `ū_xy(0) = ω̄_x(0)` gives the square. -/
theorem tendsto_mixedDeriv_residual_omega :
    Tendsto (∂[0] (∂[1] P.residual.omega)) (𝓝[upperHalfPlane] 0)
      (𝓝 ((P.vorticityRate - 2 * P.spatialRate) * mixedDerivAtOrigin P.vorticity -
        xDerivAtOrigin P.vorticity ^ 2 + mixedDerivAtOrigin P.state.eta)) := by
  have h := Boussinesq.tendsto_mixedDeriv_vorticityTendency P.spatialRate P.vorticityRate
    (hP.oddVorticity.mono (by norm_num))
    ((hP.evenTemperature.partialDeriv_zero (k := 3)).smooth.mono (by norm_num)) hP.isJetStream
    hP.tendsto_xDeriv_vorticity hP.tendsto_mixedDeriv_vorticity hP.tendsto_mixedDeriv_eta
    hP.tendsto_strain hP.tendsto_uxy
  rw [sq]
  change Tendsto (∂[0] (∂[1] P.vorticityResidual)) _ _
  exact h.congr' (eventuallyEq_nhdsWithin_of_eqOn
    (eqOn_partialDeriv isOpen_upperHalfPlane
      (eqOn_partialDeriv isOpen_upperHalfPlane vorticityResidual_eq 1) 0).symm)

/-- On the open upper half-plane `F̄₂ = ∂ₓF̄_θ` is the rescaled tendency of `η = θ_x` at the
profile: `F̄₂ = R_η(θ̄_x, θ̄_y)` with the rates `c̄_l`, `c̄_θ` and the stream function `ψ̄`. The
jet lemmas are stated for tendencies, and the equations of the perturbation
(`Stability/Linearization.lean`) expand the residual in this form. Proof: `F̄_θ` is the rescaled
temperature tendency (`temperatureResidual_eq`), and the `x`-derivative of that tendency is `R_η`
because `θ̄` and `ψ̄` are `C²` on the open half-plane
(`Boussinesq.partialDeriv_temperatureTendency_eq` of PDEAtlas). -/
theorem eqOn_residual_eta :
    EqOn P.residual.eta (rescaledEtaTendency P.spatialRate P.temperatureRate
      (∂[0] P.temperature) (∂[1] P.temperature) P.streamFunction) upperHalfPlane := fun x hx ↦ by
  change partialDerivWithin 0 P.temperatureResidual {y | 0 ≤ y 1} x = _
  rw [P.residual_eqOn 0 hx, eqOn_partialDeriv isOpen_upperHalfPlane temperatureResidual_eq 0 hx]
  exact Boussinesq.partialDeriv_temperatureTendency_eq _ _
    (hP.evenTemperature.smooth.contDiffOn.of_le (by norm_num))
    (hP.isJetStream.smooth.contDiffOn.of_le (by norm_num)) hx

/-- On the open upper half-plane `F̄₃ = ∂ᵧF̄_θ` is the rescaled tendency of `ξ = θ_y` at the
profile: `F̄₃ = R_ξ(θ̄_x, θ̄_y)` with the rates `c̄_l`, `c̄_θ` and the stream function `ψ̄`. It is
used as `eqOn_residual_eta` is. Proof: as for `eqOn_residual_eta`, with the `y`-derivative of the
temperature tendency (`Boussinesq.partialDeriv_one_temperatureTendency_eq` of PDEAtlas). -/
theorem eqOn_residual_xi :
    EqOn P.residual.xi (rescaledXiTendency P.spatialRate P.temperatureRate
      (∂[0] P.temperature) (∂[1] P.temperature) P.streamFunction) upperHalfPlane := fun x hx ↦ by
  change partialDerivWithin 1 P.temperatureResidual {y | 0 ≤ y 1} x = _
  rw [P.residual_eqOn 1 hx, eqOn_partialDeriv isOpen_upperHalfPlane temperatureResidual_eq 1 hx]
  exact Boussinesq.partialDeriv_one_temperatureTendency_eq _ _
    (hP.evenTemperature.smooth.contDiffOn.of_le (by norm_num))
    (hP.isJetStream.smooth.contDiffOn.of_le (by norm_num)) hx

omit hP in
/-- `c̄_θ - 3 c̄_l - ū_x(0) = 2 c̄_ω - 2 c̄_l - ū_x(0)`, by `c̄_θ = c̄_l + 2 c̄_ω`: the rate of the
jet lemmas for `θ_x` and `θ_y`, written with `c̄_ω`. -/
theorem temperatureRate_sub :
    P.temperatureRate - 3 * P.spatialRate - originLimit (P.velocityDeriv 0 0) =
      2 * P.vorticityRate - 2 * P.spatialRate - originLimit (P.velocityDeriv 0 0) := by
  simp only [FrozenProfile.temperatureRate]
  ring

/-- **The `θ_x` residual jet**: `∂ₓ∂ᵧF̄₂ → (2 c̄_ω - 2 c̄_l - ū_x(0)) θ̄_xyx(0) - 2 ω̄_x(0)
θ̄_xx(0)` at the origin from the upper half-plane, for a profile with `P.Spec`. The limit is the
constant term `∂_xy F̄₂(0)` of the second nonlinear functional, and the jet equation of the
perturbation uses this value (`hasDerivAt_perturbationJets`). Proof: `F̄₂` is the rescaled
tendency of `θ_x` (`eqOn_residual_eta`), so `Boussinesq.tendsto_mixedDeriv_etaTendency` of
PDEAtlas applies, and `c̄_θ - 3 c̄_l = 2 c̄_ω - 2 c̄_l` by `c̄_θ = c̄_l + 2 c̄_ω`. -/
theorem tendsto_mixedDeriv_residual_eta :
    Tendsto (∂[0] (∂[1] P.residual.eta)) (𝓝[upperHalfPlane] 0)
      (𝓝 ((2 * P.vorticityRate - 2 * P.spatialRate - originLimit (P.velocityDeriv 0 0)) *
          mixedDerivAtOrigin P.state.eta -
        2 * xDerivAtOrigin P.vorticity * xxDerivAtOrigin P.temperature)) := by
  have h := Boussinesq.tendsto_mixedDeriv_etaTendency P.spatialRate P.temperatureRate
    (hP.evenTemperature.partialDeriv_zero (k := 3))
    (hP.evenTemperature.partialDeriv_one (k := 3) |>.mono (by norm_num)) hP.isJetStream
    hP.tendsto_xxDeriv_temperature hP.tendsto_mixedDeriv_eta hP.tendsto_strain hP.tendsto_uxy
  rw [← temperatureRate_sub]
  refine h.congr' (eventuallyEq_nhdsWithin_of_eqOn ?_)
  exact (eqOn_partialDeriv isOpen_upperHalfPlane (eqOn_partialDeriv isOpen_upperHalfPlane
    hP.eqOn_residual_eta 1) 0).symm

/-- **The `θ_y` residual jet**: `∂ₓ²F̄₃ → (2 c̄_ω - 2 c̄_l - ū_x(0)) θ̄_xyx(0) - 2 ω̄_x(0)
θ̄_xx(0)` at the origin from the upper half-plane, for a profile with `P.Spec`: the same limit as
for `∂ₓ∂ᵧF̄₂`. The limit is the constant term `∂_xx F̄₃(0)` of the third nonlinear functional.
Proof: `F̄₃` is the rescaled tendency of `θ_y` (`eqOn_residual_xi`), so
`Boussinesq.tendsto_partialDeriv_partialDeriv_xiTendency` of PDEAtlas applies, with
`∂ₓ²θ̄_y → θ̄_xyx(0)` because the derivatives of `θ̄` commute. -/
theorem tendsto_xxDeriv_residual_xi :
    Tendsto (∂[0] (∂[0] P.residual.xi)) (𝓝[upperHalfPlane] 0)
      (𝓝 ((2 * P.vorticityRate - 2 * P.spatialRate - originLimit (P.velocityDeriv 0 0)) *
          mixedDerivAtOrigin P.state.eta -
        2 * xDerivAtOrigin P.vorticity * xxDerivAtOrigin P.temperature)) := by
  have hcomm : EqOn (∂[0] (∂[0] (∂[1] P.temperature))) (∂[0] (∂[1] (∂[0] P.temperature)))
      upperHalfPlane := eqOn_partialDeriv isOpen_upperHalfPlane (fun y hy ↦
        (Boussinesq.eqOn_partialDeriv_comm
          (hP.evenTemperature.smooth.contDiffOn.of_le (by norm_num)) hy).symm) 0
  have hr : Tendsto (∂[0] (∂[0] (∂[1] P.temperature))) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.state.eta)) :=
    hP.tendsto_mixedDeriv_eta.congr' (eventuallyEq_nhdsWithin_of_eqOn hcomm.symm)
  have h := Boussinesq.tendsto_partialDeriv_partialDeriv_xiTendency P.spatialRate
    P.temperatureRate (hP.evenTemperature.partialDeriv_zero (k := 3) |>.mono (by norm_num))
    (hP.evenTemperature.partialDeriv_one (k := 3)) hP.isJetStream
    hP.tendsto_xxDeriv_temperature hr hP.tendsto_strain hP.tendsto_uxy
  rw [← temperatureRate_sub]
  refine h.congr' (eventuallyEq_nhdsWithin_of_eqOn ?_)
  exact (eqOn_partialDeriv isOpen_upperHalfPlane (eqOn_partialDeriv isOpen_upperHalfPlane
    hP.eqOn_residual_xi 0) 0).symm

/-- `∂_xx F̄₃(0) = ∂_xy F̄₂(0)` for the frozen profile: both residual jets have the limit
`(2 c̄_ω - 2 c̄_l - ū_x(0)) θ̄_xyx(0) - 2 ω̄_x(0) θ̄_xx(0)` (`tendsto_mixedDeriv_residual_eta`,
`tendsto_xxDeriv_residual_xi`). -/
theorem xxDerivAtOrigin_residual_xi :
    xxDerivAtOrigin P.residual.xi = mixedDerivAtOrigin P.residual.eta := by
  have hne : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Boussinesq.closure_upperHalfPlane]
    simp
  unfold xxDerivAtOrigin mixedDerivAtOrigin originLimit
  rw [hP.tendsto_xxDeriv_residual_xi.limUnder_eq, hP.tendsto_mixedDeriv_residual_eta.limUnder_eq]

/-- **The strain range jet, vorticity**: `∂ₓ∂ᵧf̄_{c_ω,1} → ω̄_xy(0)` at the origin from the upper
half-plane, for a profile with `P.Spec`. It is the first component of the strain forcing vector:
the jets of the linearized operator (`jets_of_linearizedOperator`) and the initial jets of the
strain mode (`jetKernel_zero_strain`) use it. Proof: for `f̄_{c_ω,1} = ω̄ - x ω̄_x + y ω̄_y` the
product rule gives `∂ₓ∂ᵧf̄_{c_ω,1} = ω̄_xy - x ω̄_xyx + y ω̄_xyy` on the open half-plane, and the
last two terms tend to zero. -/
theorem tendsto_mixedDeriv_strainRange_omega :
    Tendsto (∂[0] (∂[1] P.strainRange.omega)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.vorticity)) := by
  have hω := hP.oddVorticity.smooth
  -- on the open half-plane `∂ₓ∂ᵧf̄ = ω̄_xy - (ω̄_yx + x ω̄_xyx) + (ω̄_xy + y ω̄_xyy)`
  have hexp : ∀ x ∈ upperHalfPlane, (∂[0] (∂[1] P.strainRange.omega)) x =
      (∂[0] (∂[1] P.vorticity)) x -
        ((∂[1] (∂[0] P.vorticity)) x + x 0 * (∂[0] (∂[1] (∂[0] P.vorticity))) x) +
        ((∂[0] (∂[1] P.vorticity)) x + x 1 * (∂[0] (∂[1] (∂[1] P.vorticity))) x) := by
    intro x hx
    have hE : EqOn (∂[1] P.strainRange.omega) (fun y ↦ (∂[1] P.vorticity) y -
        y 0 * (∂[1] (∂[0] P.vorticity)) y + ((∂[1] P.vorticity) y +
          y 1 * (∂[1] (∂[1] P.vorticity)) y)) upperHalfPlane := fun y hy ↦ by
      have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
      have d1 : DifferentiableAt ℝ P.vorticity y := hω.differentiableAt [] (by norm_num) hy
      have d2 : DifferentiableAt ℝ (∂[0] P.vorticity) y := hω.differentiableAt [0] (by norm_num) hy
      have d3 : DifferentiableAt ℝ (∂[1] P.vorticity) y := hω.differentiableAt [1] (by norm_num) hy
      rw [eqOn_partialDeriv isOpen_upperHalfPlane P.strainRange_eqOn.1 1 hy]
      change (∂[1] (fun z ↦ P.vorticity z - z 0 * (∂[0] P.vorticity) z +
        z 1 * (∂[1] P.vorticity) z)) y = _
      simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_sub, partialDeriv_mul,
        partialDeriv_coord]
      simp
    rw [eqOn_partialDeriv isOpen_upperHalfPlane hE 0 hx]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).differentiableAt
    have d3 : DifferentiableAt ℝ (∂[1] P.vorticity) x := hω.differentiableAt [1] (by norm_num) hx
    have e1 : DifferentiableAt ℝ (∂[1] (∂[0] P.vorticity)) x :=
      hω.differentiableAt [1, 0] (by norm_num) hx
    have e2 : DifferentiableAt ℝ (∂[1] (∂[1] P.vorticity)) x :=
      hω.differentiableAt [1, 1] (by norm_num) hx
    simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_sub, partialDeriv_mul,
      partialDeriv_coord]
    simp
  -- the mixed derivatives commute, so `ω̄_yx` also tends to `ω̄_xy(0)`
  have hcomm : EqOn (∂[1] (∂[0] P.vorticity)) (∂[0] (∂[1] P.vorticity)) upperHalfPlane :=
    Boussinesq.eqOn_partialDeriv_comm (hω.contDiffOn.of_le (by norm_num))
  have tA := hP.tendsto_mixedDeriv_vorticity
  have tA' : Tendsto (∂[1] (∂[0] P.vorticity)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.vorticity)) :=
    tA.congr' (eventuallyEq_nhdsWithin_of_eqOn hcomm.symm)
  -- the third derivatives have limits at the origin, so `x ω̄_xyx` and `y ω̄_xyy` tend to zero
  obtain ⟨L₁, t1⟩ := hω.exists_tendsto [0, 1, 0] (by norm_num)
  obtain ⟨L₂, t2⟩ := hω.exists_tendsto [0, 1, 1] (by norm_num)
  -- the limit of the sum is `A - (A + 0) + (A + 0) = A` with `A = ω̄_xy(0)`
  have hlim := (tA.sub (tA'.add ((Boussinesq.tendsto_coord_upperHalfPlane 0).mul t1))).add
    (tA.add ((Boussinesq.tendsto_coord_upperHalfPlane 1).mul t2))
  refine (hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hexp x hx).symm)).trans ?_
  convert le_refl _ using 2
  ring

/-- **The strain range jet, `θ_x`**: `∂ₓ∂ᵧf̄_{c_ω,2} → θ̄_xyx(0)` at the origin from the upper
half-plane, for a profile with `P.Spec`. It is the second component of the strain forcing vector,
used as the first one is. Proof: for `f̄_{c_ω,2} = η̄ - x η̄_x + y η̄_y` with `η̄ = θ̄_x` the
product rule gives `∂ₓ∂ᵧf̄_{c_ω,2} = η̄_xy - x η̄_xyx + y η̄_xyy` on the open half-plane, and the
last two terms tend to zero. -/
theorem tendsto_mixedDeriv_strainRange_eta :
    Tendsto (∂[0] (∂[1] P.strainRange.eta)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.state.eta)) := by
  have hθ := hP.evenTemperature.smooth
  -- on the open half-plane `∂ₓ∂ᵧf̄ = η̄_xy - (η̄_yx + x η̄_xyx) + (η̄_xy + y η̄_xyy)`, `η̄ = θ̄_x`
  have hexp : ∀ x ∈ upperHalfPlane, (∂[0] (∂[1] P.strainRange.eta)) x =
      (∂[0] (∂[1] (∂[0] P.temperature))) x -
        ((∂[1] (∂[0] (∂[0] P.temperature))) x +
          x 0 * (∂[0] (∂[1] (∂[0] (∂[0] P.temperature)))) x) +
        ((∂[0] (∂[1] (∂[0] P.temperature))) x +
          x 1 * (∂[0] (∂[1] (∂[1] (∂[0] P.temperature)))) x) := by
    intro x hx
    have hE : EqOn (∂[1] P.strainRange.eta) (fun y ↦ (∂[1] (∂[0] P.temperature)) y -
        y 0 * (∂[1] (∂[0] (∂[0] P.temperature))) y + ((∂[1] (∂[0] P.temperature)) y +
          y 1 * (∂[1] (∂[1] (∂[0] P.temperature))) y)) upperHalfPlane := fun y hy ↦ by
      have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
      have d1 : DifferentiableAt ℝ (∂[0] P.temperature) y :=
        hθ.differentiableAt [0] (by norm_num) hy
      have d2 : DifferentiableAt ℝ (∂[0] (∂[0] P.temperature)) y :=
        hθ.differentiableAt [0, 0] (by norm_num) hy
      have d3 : DifferentiableAt ℝ (∂[1] (∂[0] P.temperature)) y :=
        hθ.differentiableAt [1, 0] (by norm_num) hy
      rw [eqOn_partialDeriv isOpen_upperHalfPlane P.strainRange_eqOn.2.1 1 hy]
      change (∂[1] (fun z ↦ (∂[0] P.temperature) z - z 0 * (∂[0] (∂[0] P.temperature)) z +
        z 1 * (∂[1] (∂[0] P.temperature)) z)) y = _
      simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_sub, partialDeriv_mul,
        partialDeriv_coord]
      simp
    rw [eqOn_partialDeriv isOpen_upperHalfPlane hE 0 hx]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).differentiableAt
    have d3 : DifferentiableAt ℝ (∂[1] (∂[0] P.temperature)) x :=
      hθ.differentiableAt [1, 0] (by norm_num) hx
    have e1 : DifferentiableAt ℝ (∂[1] (∂[0] (∂[0] P.temperature))) x :=
      hθ.differentiableAt [1, 0, 0] (by norm_num) hx
    have e2 : DifferentiableAt ℝ (∂[1] (∂[1] (∂[0] P.temperature))) x :=
      hθ.differentiableAt [1, 1, 0] (by norm_num) hx
    simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_sub, partialDeriv_mul,
      partialDeriv_coord]
    simp
  -- the mixed derivatives commute, so `η̄_yx` also tends to `θ̄_xyx(0)`
  have hcomm : EqOn (∂[1] (∂[0] (∂[0] P.temperature))) (∂[0] (∂[1] (∂[0] P.temperature)))
      upperHalfPlane := Boussinesq.eqOn_partialDeriv_comm
        ((hθ.partialDeriv 0).contDiffOn.of_le (by norm_num))
  have tB := hP.tendsto_mixedDeriv_eta
  have tB' : Tendsto (∂[1] (∂[0] (∂[0] P.temperature))) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.state.eta)) :=
    tB.congr' (eventuallyEq_nhdsWithin_of_eqOn hcomm.symm)
  -- the fourth derivatives of `θ̄` have limits at the origin, so the terms with `x` and `y` tend
  -- to zero
  obtain ⟨L₁, t1⟩ := hθ.exists_tendsto [0, 1, 0, 0] (by norm_num)
  obtain ⟨L₂, t2⟩ := hθ.exists_tendsto [0, 1, 1, 0] (by norm_num)
  -- the limit of the sum is `B - (B + 0) + (B + 0) = B` with `B = θ̄_xyx(0)`
  have hlim := (tB.sub (tB'.add ((Boussinesq.tendsto_coord_upperHalfPlane 0).mul t1))).add
    (tB.add ((Boussinesq.tendsto_coord_upperHalfPlane 1).mul t2))
  refine (hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hexp x hx).symm)).trans ?_
  convert le_refl _ using 2
  ring

/-- **The strain range jet, `θ_y`**: `∂ₓ²f̄_{c_ω,3} → θ̄_xyx(0)` at the origin from the upper
half-plane, for a profile with `P.Spec`. It is the third component of the strain forcing vector,
used as the first one is. Proof: for `f̄_{c_ω,3} = 3 ξ̄ - x ξ̄_x + y ξ̄_y` with `ξ̄ = θ̄_y` the
product rule gives `∂ₓ²f̄_{c_ω,3} = ξ̄_xx - x ξ̄_xxx + y ξ̄_xxy` on the open half-plane, the last
two terms tend to zero, and `ξ̄_xx = ∂ₓ²θ̄_y` has the limit `θ̄_xyx(0)` because the derivatives of
`θ̄` commute. -/
theorem tendsto_xxDeriv_strainRange_xi :
    Tendsto (∂[0] (∂[0] P.strainRange.xi)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.state.eta)) := by
  have hθ := hP.evenTemperature.smooth
  -- on the open half-plane `∂ₓ²f̄ = 3 ξ̄_xx - (ξ̄_xx + (ξ̄_xx + x ξ̄_xxx)) + y ξ̄_xxy`, `ξ̄ = θ̄_y`
  have hexp : ∀ x ∈ upperHalfPlane, (∂[0] (∂[0] P.strainRange.xi)) x =
      3 * (∂[0] (∂[0] (∂[1] P.temperature))) x -
        ((∂[0] (∂[0] (∂[1] P.temperature))) x + ((∂[0] (∂[0] (∂[1] P.temperature))) x +
          x 0 * (∂[0] (∂[0] (∂[0] (∂[1] P.temperature)))) x)) +
        x 1 * (∂[0] (∂[0] (∂[1] (∂[1] P.temperature)))) x := by
    intro x hx
    have hE : EqOn (∂[0] P.strainRange.xi) (fun y ↦ 3 * (∂[0] (∂[1] P.temperature)) y -
        ((∂[0] (∂[1] P.temperature)) y + y 0 * (∂[0] (∂[0] (∂[1] P.temperature))) y) +
          y 1 * (∂[0] (∂[1] (∂[1] P.temperature))) y) upperHalfPlane := fun y hy ↦ by
      have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
      have d1 : DifferentiableAt ℝ (∂[1] P.temperature) y :=
        hθ.differentiableAt [1] (by norm_num) hy
      have d2 : DifferentiableAt ℝ (∂[0] (∂[1] P.temperature)) y :=
        hθ.differentiableAt [0, 1] (by norm_num) hy
      have d3 : DifferentiableAt ℝ (∂[1] (∂[1] P.temperature)) y :=
        hθ.differentiableAt [1, 1] (by norm_num) hy
      rw [eqOn_partialDeriv isOpen_upperHalfPlane P.strainRange_eqOn.2.2 0 hy]
      change (∂[0] (fun z ↦ 3 * (∂[1] P.temperature) z - z 0 * (∂[0] (∂[1] P.temperature)) z +
        z 1 * (∂[1] (∂[1] P.temperature)) z)) y = _
      simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_sub, partialDeriv_mul,
        partialDeriv_coord, partialDeriv_const]
      simp
    rw [eqOn_partialDeriv isOpen_upperHalfPlane hE 0 hx]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).differentiableAt
    have d2 : DifferentiableAt ℝ (∂[0] (∂[1] P.temperature)) x :=
      hθ.differentiableAt [0, 1] (by norm_num) hx
    have e1 : DifferentiableAt ℝ (∂[0] (∂[0] (∂[1] P.temperature))) x :=
      hθ.differentiableAt [0, 0, 1] (by norm_num) hx
    have e2 : DifferentiableAt ℝ (∂[0] (∂[1] (∂[1] P.temperature))) x :=
      hθ.differentiableAt [0, 1, 1] (by norm_num) hx
    simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_sub, partialDeriv_mul,
      partialDeriv_coord, partialDeriv_const]
    simp
  -- `∂ₓ²θ̄_y = ∂ₓ∂ᵧθ̄_x` on the open half-plane, so `ξ̄_xx` tends to `θ̄_xyx(0)`
  have hcomm : EqOn (∂[0] (∂[0] (∂[1] P.temperature))) (∂[0] (∂[1] (∂[0] P.temperature)))
      upperHalfPlane := eqOn_partialDeriv isOpen_upperHalfPlane (fun y hy ↦
        (Boussinesq.eqOn_partialDeriv_comm (hθ.contDiffOn.of_le (by norm_num)) hy).symm) 0
  have tB : Tendsto (∂[0] (∂[0] (∂[1] P.temperature))) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.state.eta)) :=
    hP.tendsto_mixedDeriv_eta.congr' (eventuallyEq_nhdsWithin_of_eqOn hcomm.symm)
  -- the fourth derivatives of `θ̄` have limits at the origin, so the terms with `x` and `y` tend
  -- to zero
  obtain ⟨L₁, t1⟩ := hθ.exists_tendsto [0, 0, 0, 1] (by norm_num)
  obtain ⟨L₂, t2⟩ := hθ.exists_tendsto [0, 0, 1, 1] (by norm_num)
  -- the limit of the sum is `3 B - (B + (B + 0)) + 0 = B` with `B = θ̄_xyx(0)`
  have hlim := ((tB.const_mul 3).sub (tB.add (tB.add
    ((Boussinesq.tendsto_coord_upperHalfPlane 0).mul t1)))).add
    ((Boussinesq.tendsto_coord_upperHalfPlane 1).mul t2)
  refine (hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hexp x hx).symm)).trans ?_
  convert le_refl _ using 2
  ring

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
