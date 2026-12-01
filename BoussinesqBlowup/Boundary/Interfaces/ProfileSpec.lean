/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import BoussinesqBlowup.Boundary.Interfaces.Profile
public import BoussinesqBlowup.Boundary.Interfaces.Velocity
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# The properties of the frozen profile

## Motivation

What do the theorems assume about the approximate steady state `(ω̄, θ̄, ψ̄, φ̄^N, ᾱ₁)`?
(question `bb-assumed`)

## The idea

The profile enters the proofs as a record `P : FrozenProfile` of functions and one number, and
`FrozenProfile.Spec P` lists the properties of that record that the stability argument uses. They
are qualitative: none of them compares the profile with a computed table. The regularity is
required on the closed upper half-plane only: the far field is a polar formula whose values below
the boundary are not used, and the jets at the origin are limits from the interior
(`originLimit`).

## Main results

* `IsSymmetricData ω θ`: the symmetry (Sym) of Part I, Section 2.1 on the closed upper half-plane
  (definition).
* `IsProfileRegular f`: `C^{4,1}` up to the boundary (definition).
* `FrozenProfile.Spec P` (definition), the first hypothesis of every theorem of the folder:
  `ω̄_x(0) ≠ 0`, the denominator of the normalization (2.9); the symmetry (Sym); `C^{4,1}`
  regularity of `ω̄`, `θ̄` and `φ̄^N` (Part II, Lemma 2.2 and Part I (4.48a)); the exact stream
  function `ψ̄` in the uniqueness class of `IsHalfPlaneStream`, with four continuous derivatives;
  the boundary values and the oddness of the numerical stream `φ̄^N`; the vanishing
  `ε̄ = O(|x|²)` of the Poisson error (Part I (7.13)); the range `ᾱ₁ ∈ (-1, -1/3)` of the far-field
  exponent; and the decay of `ω̄`, `θ̄`, `φ̄^N` with their derivatives up to order three (Part I
  (Decay)).

## Relations

Every theorem of `BoussinesqBlowup/Boundary` and `EulerBlowup/Boundary` that speaks of the profile
takes `hP : P.Spec`. The identity `ū_x(0) = c_ω(ω̄)` of Part I (5.67) is not a field: it follows
from the fields (`FrozenProfile.Spec.strain_eq`, `Stream/DecayingStream.lean`). The statements of
the folder are in `Statement.lean`; the other hypotheses are in `Interfaces/Bundle.lean`.

## What stays open

No profile with these properties is constructed in this library: the theorems hold for every
profile that has them.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open IncompressibleFlow PDE.Common

set_option linter.missingDocs true

/-- The symmetry (Sym) of Part I, Section 2.1 on the closed upper half-plane: `ω` odd in `x₁`,
`θ` even in `x₁` and `θ(0, x₂) = 0`. -/
structure IsSymmetricData (ω θ : ℝ^2 → ℝ) : Prop where
  /-- The vorticity is odd in `x₁` on the closed upper half-plane: `ω(-x₁, x₂) = -ω(x₁, x₂)`. Part I
  (Sym), first condition. -/
  vorticity_odd : IsTangentiallyOdd ω
  /-- The temperature is even in `x₁` on the closed upper half-plane: `θ(-x₁, x₂) = θ(x₁, x₂)`.
  Part I (Sym), second condition. -/
  temperature_even : IsTangentiallyEven θ
  /-- The temperature vanishes on the vertical axis: `θ(0, x₂) = 0` for `x₂ ≥ 0`. Part I (Sym),
  third condition. -/
  temperature_axis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → θ x = 0

/-- The regularity `C^{4,1}` up to the boundary: four continuous derivatives on the closed upper
half-plane and a Lipschitz fourth derivative on the open upper half-plane. -/
structure IsProfileRegular (f : ℝ^2 → ℝ) : Prop where
  /-- The function has four continuous derivatives on the closed upper half-plane. For the profile
  this is the `C⁴` part of `ω̄, θ̄, φ̄^N ∈ C^{4,1}`, Part I, Section 2.4 and (4.48a). -/
  contDiffOn : ContDiffOn ℝ 4 f {x | 0 ≤ x 1}
  /-- The fourth derivative is Lipschitz on the open upper half-plane. For the profile this is the
  Lipschitz part of `ω̄, θ̄, φ̄^N ∈ C^{4,1}`, Part I, Section 2.4 and (4.48a). -/
  lipschitzOn : ∃ K, LipschitzOnWith K (iteratedFDeriv ℝ 4 f) upperHalfPlane

/-- The properties of the frozen profile used by the stability argument. -/
structure FrozenProfile.Spec (P : FrozenProfile) : Prop where
  /-- The derivative `ω̄_x(0)` of the profile vorticity at the origin is not zero. It is the
  denominator of the rate `c̄_l = 2 θ̄_xx(0) / ω̄_x(0)` of the normalization, Part I (2.9). -/
  vorticity_x_ne_zero : xDerivAtOrigin P.vorticity ≠ 0
  /-- The profile has the symmetry of the data: `ω̄` is odd in `x₁`, `θ̄` is even in `x₁`, and `θ̄`
  vanishes on the vertical axis. Part I (Sym) and Section 2.4. -/
  symmetric : IsSymmetricData P.vorticity P.temperature
  /-- The profile vorticity `ω̄` is `C^{4,1}` up to the boundary. Part I, Section 2.4 and (4.48a);
  Part II, Lemma 2.2. -/
  vorticity_regular : IsProfileRegular P.vorticity
  /-- The profile temperature `θ̄` is `C^{4,1}` up to the boundary. Part I, Section 2.4 and (4.48a);
  Part II, Lemma 2.2. -/
  temperature_regular : IsProfileRegular P.temperature
  /-- The exact stream function `ψ̄` is the half-plane stream function of `ω̄`: it solves
  `-Δψ̄ = ω̄` on the upper half-plane, vanishes on the boundary, is odd in `x₁` and grows more
  slowly than `|x|²`. Then `∇^⊥ψ̄` is the exact velocity `ū` of Part I (2.3c) and (2.17). -/
  stream : IsHalfPlaneStream P.vorticity P.streamFunction
  /-- The exact stream function `ψ̄` has four continuous derivatives on the closed upper half-plane,
  so the jets of the residuals at the origin are limits of continuous derivatives. Part I,
  Section 2.4 states the stronger `∇ū ∈ C^{4,α}`. -/
  streamFunction_regular : ContDiffOn ℝ 4 P.streamFunction {x | 0 ≤ x 1}
  /-- The numerical stream function `φ̄^N` is `C^{4,1}` up to the boundary. Part I, Section 2.4,
  (4.48a) and (7.12). -/
  numericalStream_regular : IsProfileRegular P.numericalStream
  /-- The numerical stream function `φ̄^N` vanishes on the boundary `x₂ = 0`. Part I, Section 7.2
  and Part II (C.9a), (C.10): a weight that vanishes on the boundary enforces it. -/
  numericalStream_boundary : ∀ x₁ : ℝ, P.numericalStream (horizontalBoundaryPoint x₁) = 0
  /-- The numerical stream function `φ̄^N` is odd in `x₁` on the closed upper half-plane. Part I,
  Section 2.4. -/
  numericalStream_odd : IsTangentiallyOdd P.numericalStream
  /-- The Poisson error `ε̄ = ω̄ + Δφ̄^N` vanishes to second order at the origin. Part I (7.13), by
  the correction `φ̄_cor` of (7.12), whose amplitude `c` the paper bounds by `|c| < 10⁻¹⁰`. -/
  poissonError_vanishes : VanishesToOrder 2 P.poissonError
  /-- The far-field exponent `ᾱ₁` lies strictly between `-1` and `-1/3`. The paper prints
  `ᾱ₁ ∈ [-0.343, -0.342]`, Part I (Decay). -/
  farFieldExponent_mem : P.farFieldExponent ∈ Set.Ioo (-1) (-(1 / 3))
  /-- The derivatives of `ω̄` up to order three decay at infinity: `|∇ⁱ ω̄(x)| ≤ C ⟨x⟩^{ᾱ₁ - i}` for
  `i ≤ 3`, with `1 + |x|` in place of `⟨x⟩`. Part I (Decay) and (4.48b). -/
  vorticity_decay : ∃ C, ∀ i ≤ 3, ∀ x ∈ upperHalfPlane,
    ‖iteratedFDeriv ℝ i P.vorticity x‖ ≤ C * (1 + ‖x‖) ^ (P.farFieldExponent - i)
  /-- The derivatives of `θ̄` up to order three satisfy `|∇ⁱ θ̄(x)| ≤ C ⟨x⟩^{1 + 2ᾱ₁ - i}` for
  `i ≤ 3`, with `1 + |x|` in place of `⟨x⟩`. Part I (Decay) and (4.48b). -/
  temperature_decay : ∃ C, ∀ i ≤ 3, ∀ x ∈ upperHalfPlane,
    ‖iteratedFDeriv ℝ i P.temperature x‖ ≤ C * (1 + ‖x‖) ^ (1 + 2 * P.farFieldExponent - i)
  /-- The derivatives of `φ̄^N` up to order three satisfy `|∇ⁱ φ̄^N(x)| ≤ C ⟨x⟩^{2 + ᾱ₁ - i}` for
  `i ≤ 3`, with `1 + |x|` in place of `⟨x⟩`. Part I (Decay). -/
  numericalStream_decay : ∃ C, ∀ i ≤ 3, ∀ x ∈ upperHalfPlane,
    ‖iteratedFDeriv ℝ i P.numericalStream x‖ ≤ C * (1 + ‖x‖) ^ (2 + P.farFieldExponent - i)

end Boussinesq.BoundaryBlowup
