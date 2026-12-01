/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.FDeriv.Operators
public import PDE.FDeriv.PartialDeriv.WithinOperators
public import BoussinesqBlowup.Boundary.Interfaces.Perturbation
public import BoussinesqBlowup.Boundary.Interfaces.Weights
public import PDE.Fluid.Incompressible.StreamFunction
import PDE.FDeriv.Calculus
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The frozen approximate profile

## Motivation

The theorems are stated for a profile `P`. What is a profile as an object, and how are its
rates, its residual and its Poisson error defined from it? (question `bb-assumed`)

## The idea

`FrozenProfile` records an approximate steady state `(ω̄, θ̄)` of the dynamic rescaling equations
of Chen and Hou, Part I (2.8), together with two stream functions: the exact one `ψ̄`, whose
velocity `ū = ∇^⊥ ψ̄` is the half-plane Biot-Savart velocity of `ω̄` (Part I (2.17)), and the
numerical one `φ̄^N` of Part I (7.12), whose Laplacian matches `-ω̄` only up to the Poisson error
`ε̄ = ω̄ + Δ φ̄^N` (Part I (7.13)). The velocity convention is `u = (-∂₂ψ, ∂₁ψ)`
(`planarStreamVelocity`), with clockwise vorticity and `-Δψ = ω`.

The rates are defined from the fields of the profile; they are not extra data. Their traces at
the origin are limits from the open upper half-plane (`originLimit`):

* `spatialRate P = c̄_l = 2 θ̄_xx(0) / ω̄_x(0)`, the normalization (2.9), so that the
  perturbation normalization `c_l = 0` of (2.19) holds;
* `vorticityRate P = c̄_ω = c̄_l / 2 + ū_x(0)` with the exact velocity;
* `numericalVorticityRate P = c̄_ω^N = c̄_l / 2 + ū^N_x(0)` with the numerical velocity, the rate
  of the transport and damping of the modified system (5.103) and of (D.11). The two differ by
  `u_x(ε̄)(0)`, and the local residual `F̄_loc` uses the exact rate in the form
  `c̄_ω^N + u_x(ε̄₁)(0)`;
* `temperatureRate P = c̄_θ = c̄_l + 2 c̄_ω`, (2.7).

The residuals `F̄_ω`, `F̄_θ` and `F̄ᵢ` of Part I (2.18) use the exact velocity and the exact
`c̄_ω`. The Poisson error is split as `ε̄ = ε̄₁ + ε̄₂` with
`ε̄₂ = ε̄_xy(0) Δ((x y³/6) χ_ε̄)`, `χ_ε̄ = κ(x; 1/192, 3/2) κ(y; 1/192, 3/2)`, Part II (C.19) and
Part I (C.9a); `ε̄₁` vanishes to third order at the origin. Their stream functions are
`poissonErrorStream = ψ̄ - φ̄^N`, with `ū = ū^N + ∇^⊥(ψ̄ - φ̄^N)` (Part I (5.93)), and
`poissonErrorRemainderStream`, the stream function of `ε̄₁`.

The profile fields are taken to be smooth on the closed upper half-plane `{x | 0 ≤ x₂}` only. A
stream function that is the odd reflection of a Green potential has a second normal derivative
that jumps across the boundary where `ω̄ ≠ 0`, and far-field formulas in polar coordinates are
not smooth across the negative `x₁`-axis. Every derivative of a profile field is therefore taken
within the closed half-plane (`PDE.partialDerivWithin`, `PDE.advectiveDerivativeWithin`,
`PDE.laplacianWithin`), and the definitions on the closed half-plane depend only on the profile
there. On the open half-plane they are the ordinary derivatives.

## Main results

* `FrozenProfile`: the fields `vorticity`, `temperature`, `streamFunction`, `numericalStream` and
  the far-field exponent `farFieldExponent` (definition).
* `FrozenProfile.velocity`, `FrozenProfile.numericalVelocity`, `FrozenProfile.velocityDeriv`,
  `FrozenProfile.numericalVelocityDeriv`, `FrozenProfile.transport`: the two velocities, their
  derivatives and the transport field `c̄_l x + ū` (definitions).
* `FrozenProfile.spatialRate`, `FrozenProfile.vorticityRate`,
  `FrozenProfile.numericalVorticityRate`, `FrozenProfile.temperatureRate`: the rates
  (definitions).
* `FrozenProfile.vorticityResidual`, `FrozenProfile.temperatureResidual`,
  `FrozenProfile.residual`, `FrozenProfile.state`: the residuals of Part I (2.18) and the profile
  in the variables `(ω̄, θ̄_x, θ̄_y)` (definitions).
* `poissonCutoff`, `poissonCorrector`, `FrozenProfile.poissonError`,
  `FrozenProfile.poissonErrorMixed`, `FrozenProfile.poissonErrorRemainder`,
  `FrozenProfile.poissonErrorStream`, `FrozenProfile.poissonErrorRemainderStream`: the Poisson
  error, its two parts and their stream functions (definitions).
* `FrozenProfile.velocity_eqOn`, `FrozenProfile.velocityDeriv_eqOn`,
  `FrozenProfile.vorticityResidual_eqOn`, `FrozenProfile.poissonError_eqOn` and the other
  `_eqOn` lemmas: on the open upper half-plane the definitions are given by ordinary derivatives
  (all profiles).

## Relations

The states and the limits at the origin are from `Interfaces/Perturbation.lean`, the cutoff
`nearCutoff` from `Interfaces/Weights.lean`, `planarStreamVelocity` from PDEAtlas.

`Interfaces/ProfileSpec.lean` states the hypotheses `FrozenProfile.Spec` on a profile. Every
module of the library that speaks of the profile uses `FrozenProfile`; the residual and the
Poisson error enter `Interfaces/LocalResidual.lean` and `Interfaces/Certificates.lean`.

## What stays open

This module has definitions and the `_eqOn` lemmas. No profile is constructed in the library:
the profile of the authors is not part of it. The number `u_x(ε̄)(0)` is not computed.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open IncompressibleFlow Set
open PDE (advectiveDerivative advectiveDerivativeWithin laplacian laplacianWithin
  partialDerivWithin)

set_option linter.missingDocs true

/-- An approximate steady state of the dynamic rescaling equations, Part I (2.8) and
Section 7: the vorticity `ω̄`, the temperature `θ̄`, the exact stream function `ψ̄` of `ω̄`, the
numerical stream function `φ̄^N` and the far-field exponent `ᾱ₁` of `ω̄ ~ r^{ᾱ₁} g₁(β)`. -/
structure FrozenProfile where
  /-- The profile vorticity `ω̄`, odd in `x₁`. -/
  vorticity : ℝ^2 → ℝ
  /-- The profile temperature `θ̄`, even in `x₁` and zero on the vertical axis. -/
  temperature : ℝ^2 → ℝ
  /-- The exact stream function `ψ̄`: `-Δψ̄ = ω̄` on the upper half-plane, `ψ̄ = 0` on the
  boundary, and `∇^⊥ψ̄` is the Biot-Savart velocity of `ω̄`. -/
  streamFunction : ℝ^2 → ℝ
  /-- The numerical stream function `φ̄^N` of Part I (7.12). -/
  numericalStream : ℝ^2 → ℝ
  /-- The far-field exponent `ᾱ₁` of Part I (7.1), close to but not equal to `c̄_ω / c̄_l`. -/
  farFieldExponent : ℝ

/-- The cutoff `χ_ε̄ = κ(x₁; 1/192, 3/2) κ(x₂; 1/192, 3/2)` of Part I (C.9a) and Part II (D.6). -/
def poissonCutoff (x : ℝ^2) : ℝ :=
  nearCutoff (1 / 192) (3 / 2) (x 0) * nearCutoff (1 / 192) (3 / 2) (x 1)

/-- The localized mixed profile `(x₁ x₂³ / 6) χ_ε̄` whose Laplacian carries the mixed Taylor
coefficient of the Poisson error, Part II (C.19). -/
def poissonCorrector (x : ℝ^2) : ℝ :=
  x 0 * x 1 ^ 3 / 6 * poissonCutoff x

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The exact velocity `ū = ∇^⊥ ψ̄ = (-∂₂ψ̄, ∂₁ψ̄)`, with the derivatives within the closed upper
half-plane. -/
def velocity (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![-partialDerivWithin 1 P.streamFunction {y | 0 ≤ y 1} x,
    partialDerivWithin 0 P.streamFunction {y | 0 ≤ y 1} x]

/-- The numerical velocity `ū^N = ∇^⊥ φ̄^N`, with the derivatives within the closed upper
half-plane. -/
def numericalVelocity (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![-partialDerivWithin 1 P.numericalStream {y | 0 ≤ y 1} x,
    partialDerivWithin 0 P.numericalStream {y | 0 ≤ y 1} x]

/-- The derivative `∂_j ūₖ` of the exact profile velocity within the closed upper half-plane. -/
def velocityDeriv (j k : Fin 2) (x : ℝ^2) : ℝ :=
  partialDerivWithin j (fun y ↦ P.velocity y k) {y | 0 ≤ y 1} x

/-- The derivative `∂_j ū^N_k` of the numerical velocity within the closed upper half-plane. -/
def numericalVelocityDeriv (j k : Fin 2) (x : ℝ^2) : ℝ :=
  partialDerivWithin j (fun y ↦ P.numericalVelocity y k) {y | 0 ≤ y 1} x

/-- The rate `c̄_l = 2 θ̄_xx(0) / ω̄_x(0)` of the normalization (2.9). -/
def spatialRate : ℝ :=
  2 * xxDerivAtOrigin P.temperature / xDerivAtOrigin P.vorticity

/-- The rate `c̄_ω = c̄_l / 2 + ū_x(0)` of the normalization (2.9), with the exact velocity. -/
def vorticityRate : ℝ :=
  P.spatialRate / 2 + originLimit (P.velocityDeriv 0 0)

/-- The rate `c̄_ω^N = c̄_l / 2 + ū^N_x(0)` of the numerical velocity, used by the modified
system (5.103) and by (D.11). -/
def numericalVorticityRate : ℝ :=
  P.spatialRate / 2 + originLimit (P.numericalVelocityDeriv 0 0)

/-- The rate `c̄_θ = c̄_l + 2 c̄_ω` of (2.7). -/
def temperatureRate : ℝ :=
  P.spatialRate + 2 * P.vorticityRate

/-- The transport field `c̄_l x + ū(x)` of the rescaled equations. -/
def transport (x : ℝ^2) : ℝ^2 :=
  P.spatialRate • x + P.velocity x

/-- The vorticity residual `F̄_ω = -(c̄_l x + ū)·∇ω̄ + θ̄_x + c̄_ω ω̄` of Part I (2.18). -/
def vorticityResidual (x : ℝ^2) : ℝ :=
  -advectiveDerivativeWithin P.transport P.vorticity {y | 0 ≤ y 1} x +
    partialDerivWithin 0 P.temperature {y | 0 ≤ y 1} x + P.vorticityRate * P.vorticity x

/-- The temperature residual `F̄_θ = -(c̄_l x + ū)·∇θ̄ + c̄_θ θ̄` of Part I (2.18). -/
def temperatureResidual (x : ℝ^2) : ℝ :=
  -advectiveDerivativeWithin P.transport P.temperature {y | 0 ≤ y 1} x +
    P.temperatureRate * P.temperature x

/-- The residuals `F̄₁ = F̄_ω`, `F̄₂ = ∂_x F̄_θ`, `F̄₃ = ∂_y F̄_θ` of Part I (2.18), indexed from
zero. -/
def residual : PerturbationState where
  omega := P.vorticityResidual
  eta := partialDerivWithin 0 P.temperatureResidual {y | 0 ≤ y 1}
  xi := partialDerivWithin 1 P.temperatureResidual {y | 0 ≤ y 1}

/-- The profile in perturbation variables, `W̄ = (ω̄, θ̄_x, θ̄_y)`. -/
def state : PerturbationState :=
  PerturbationState.ofScalars P.vorticity P.temperature

/-- The Poisson error `ε̄ = ω̄ + Δ φ̄^N` of Part I (7.13). -/
def poissonError (x : ℝ^2) : ℝ :=
  P.vorticity x + laplacianWithin P.numericalStream {y | 0 ≤ y 1} x

/-- The near-origin part `ε̄₂ = ε̄_xy(0) Δ((x₁ x₂³/6) χ_ε̄)` of the Poisson error, Part II
(C.19). -/
def poissonErrorMixed (x : ℝ^2) : ℝ :=
  mixedDerivAtOrigin P.poissonError * laplacian poissonCorrector x

/-- The remaining part `ε̄₁ = ε̄ - ε̄₂` of the Poisson error, which vanishes to third order at the
origin, Part II (C.19). -/
def poissonErrorRemainder (x : ℝ^2) : ℝ :=
  P.poissonError x - P.poissonErrorMixed x

/-- The stream function `ψ̄ - φ̄^N` of the Poisson error `ε̄ = ω̄ + Δφ̄^N`: on the open upper
half-plane `-Δ(ψ̄ - φ̄^N) = ε̄`, and `ū = ū^N + ∇^⊥(ψ̄ - φ̄^N)` is the split `ū = ū^N + u(ε̄)` of
Part I (5.93). -/
def poissonErrorStream (y : ℝ^2) : ℝ :=
  P.streamFunction y - P.numericalStream y

/-- The stream function `ψ̄ - φ̄^N + ε̄_xy(0) (x₁ x₂³/6) χ_ε̄` of the part `ε̄₁ = ε̄ - ε̄₂` of the
Poisson error, Part I (5.91) and Part II (C.19): `u(ε̄₂) = -ε̄_xy(0) ∇^⊥((x₁ x₂³/6) χ_ε̄)`. -/
def poissonErrorRemainderStream (y : ℝ^2) : ℝ :=
  P.poissonErrorStream y + mixedDerivAtOrigin P.poissonError * poissonCorrector y

/-! ### The definitions on the open upper half-plane -/

/-- The closed upper half-plane `{y | 0 ≤ y₂}` is a neighbourhood of every point of the open upper
half-plane. -/
theorem closedUpperHalfPlane_mem_nhds_of_mem {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    {y : ℝ^2 | 0 ≤ y 1} ∈ nhds x :=
  Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦
    (le_of_lt hy : 0 ≤ y 1)

/-- On the open upper half-plane the velocity is `planarStreamVelocity` of the exact stream. Proof:
the closed half-plane is a neighbourhood of every interior point, so derivatives within it are
ordinary derivatives there. -/
theorem velocity_eqOn : EqOn P.velocity (planarStreamVelocity P.streamFunction) upperHalfPlane :=
  fun x hx ↦ by
    have h := closedUpperHalfPlane_mem_nhds_of_mem hx
    simp only [velocity, planarStreamVelocity, PDE.partialDerivWithin_of_mem_nhds _ h]

/-- On the open upper half-plane the numerical velocity is `planarStreamVelocity` of the
numerical stream. -/
theorem numericalVelocity_eqOn :
    EqOn P.numericalVelocity (planarStreamVelocity P.numericalStream) upperHalfPlane :=
  fun x hx ↦ by
    have h := closedUpperHalfPlane_mem_nhds_of_mem hx
    simp only [numericalVelocity, planarStreamVelocity, PDE.partialDerivWithin_of_mem_nhds _ h]

/-- On the open upper half-plane `velocityDeriv` is the ordinary derivative of the velocity of the
exact stream. Proof: `velocity_eqOn` near the point, and the same remark on derivatives within the
closed half-plane. -/
theorem velocityDeriv_eqOn (j k : Fin 2) :
    EqOn (P.velocityDeriv j k) (∂[j] (fun y ↦ planarStreamVelocity P.streamFunction y k))
      upperHalfPlane := fun x hx ↦ by
  rw [velocityDeriv, PDE.partialDerivWithin_of_mem_nhds _ (closedUpperHalfPlane_mem_nhds_of_mem hx)]
  have hev : (fun y ↦ P.velocity y k) =ᶠ[nhds x]
      fun y ↦ planarStreamVelocity P.streamFunction y k :=
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by
      rw [P.velocity_eqOn hy]
  exact (hev.partialDeriv j).eq_of_nhds

/-- On the open upper half-plane `numericalVelocityDeriv` is the ordinary derivative of the
velocity of the numerical stream. -/
theorem numericalVelocityDeriv_eqOn (j k : Fin 2) :
    EqOn (P.numericalVelocityDeriv j k)
      (∂[j] (fun y ↦ planarStreamVelocity P.numericalStream y k)) upperHalfPlane := fun x hx ↦ by
  rw [numericalVelocityDeriv,
    PDE.partialDerivWithin_of_mem_nhds _ (closedUpperHalfPlane_mem_nhds_of_mem hx)]
  have hev : (fun y ↦ P.numericalVelocity y k) =ᶠ[nhds x]
      fun y ↦ planarStreamVelocity P.numericalStream y k :=
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by
      rw [P.numericalVelocity_eqOn hy]
  exact (hev.partialDeriv j).eq_of_nhds

/-- On the open upper half-plane `θ̄_x` of the profile state is the ordinary derivative. -/
theorem state_eta_eqOn : EqOn P.state.eta (∂[(0 : Fin 2)] P.temperature) upperHalfPlane :=
  PerturbationState.ofScalars_eta_eqOn _ _

/-- On the open upper half-plane `θ̄_y` of the profile state is the ordinary derivative. -/
theorem state_xi_eqOn : EqOn P.state.xi (∂[(1 : Fin 2)] P.temperature) upperHalfPlane :=
  PerturbationState.ofScalars_xi_eqOn _ _

/-- On the open upper half-plane the transport field uses the velocity of the exact stream. -/
theorem transport_eqOn :
    EqOn P.transport (fun y ↦ P.spatialRate • y + planarStreamVelocity P.streamFunction y)
      upperHalfPlane := fun x hx ↦ by
  simp only [transport, P.velocity_eqOn hx]

/-- On the open upper half-plane the vorticity residual is given by ordinary derivatives. Proof:
each derivative within the closed half-plane is the ordinary one at an interior point, and
`transport_eqOn`. -/
theorem vorticityResidual_eqOn :
    EqOn P.vorticityResidual (fun x ↦
      -advectiveDerivative (fun y ↦ P.spatialRate • y + planarStreamVelocity P.streamFunction y)
          P.vorticity x + (∂[(0 : Fin 2)] P.temperature) x + P.vorticityRate * P.vorticity x)
      upperHalfPlane := fun x hx ↦ by
  have h := closedUpperHalfPlane_mem_nhds_of_mem hx
  simp only [vorticityResidual, PDE.advectiveDerivativeWithin_of_mem_nhds _ h,
    PDE.partialDerivWithin_of_mem_nhds _ h, advectiveDerivative, P.transport_eqOn hx]

/-- On the open upper half-plane the temperature residual is given by ordinary derivatives. -/
theorem temperatureResidual_eqOn :
    EqOn P.temperatureResidual (fun x ↦
      -advectiveDerivative (fun y ↦ P.spatialRate • y + planarStreamVelocity P.streamFunction y)
          P.temperature x + P.temperatureRate * P.temperature x) upperHalfPlane := fun x hx ↦ by
  have h := closedUpperHalfPlane_mem_nhds_of_mem hx
  simp only [temperatureResidual, PDE.advectiveDerivativeWithin_of_mem_nhds _ h,
    advectiveDerivative, P.transport_eqOn hx]

/-- On the open upper half-plane the residual components `F̄₂`, `F̄₃` are ordinary derivatives of
the temperature residual. -/
theorem residual_eqOn (k : Fin 2) :
    EqOn (partialDerivWithin k P.temperatureResidual {y | 0 ≤ y 1})
      (∂[k] P.temperatureResidual) upperHalfPlane :=
  PDE.eqOn_partialDerivWithin isOpen_upperHalfPlane Boussinesq.upperHalfPlane_subset_closed k

/-- On the open upper half-plane the Poisson error is `ω̄ + Δ φ̄^N` with the ordinary Laplacian.
Proof: the Laplacian within the closed half-plane is the ordinary one at an interior point. -/
theorem poissonError_eqOn :
    EqOn P.poissonError (fun x ↦ P.vorticity x + laplacian P.numericalStream x)
      upperHalfPlane := fun x hx ↦ by
  simp only [poissonError, PDE.eqOn_laplacianWithin isOpen_upperHalfPlane
    Boussinesq.upperHalfPlane_subset_closed hx]

end FrozenProfile

end Boussinesq.BoundaryBlowup
