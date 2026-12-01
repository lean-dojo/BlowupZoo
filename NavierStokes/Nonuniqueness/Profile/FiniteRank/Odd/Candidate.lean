/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Radial

/-!
# Exact continuum evaluation of the odd finite-rank fields

The odd finite-rank fields `φ⁰_j` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.2) are
stored here in a layout of the odd sector whose radial families have the parity of a smooth
field at the origin. The angular bases are those of the odd eigenfunction candidate: the radial
velocity in odd spherical degrees `2l + 1` through the exact odd cosine conversion, the polar
velocity in its negative derivative, the swirl in the angular sines `sin((2l+2)θ)` and the
pressure in the odd angular cosines `cos((2l+1)θ)`, without conversion. The first spherical
column of the radial and polar velocity uses the radial cosines `cos((2m+1)β)`, every later
column and every swirl column the vanishing family `cos((2m+1)β) - cos((2m+3)β)`, and the
pressure the radial sines `sin((2m+2)β)`. The polar coefficients are the overwrite by the
divergence stencils of `FiniteRank.Odd.Radial` with the odd spherical eigenvalue
`(2l+1)(2l+2)`, so the weighted compactified divergence vanishes in every odd spherical degree for
every coefficient array (`odd_modal_divergence_eq_zero`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile.Eigenpair (scalarAngularBasis polarAngularBasis evenSineMode)
open scoped BigOperators

/-- Finite coefficient arrays of the odd finite-rank layout. The polar velocity is not stored:
it is the divergence-free overwrite of the radial velocity (`OddCoefficients.polar`). -/
structure OddCoefficients (M L : ℕ) where
  /-- Physical radius scale in `β = arctan(r / scale)`. -/
  scale : ℝ
  /-- Radial velocity in odd spherical degrees, with radial cosines in the first column and the
  vanishing family in later columns. -/
  radial : Fin M → Fin L → ℝ
  /-- Swirl velocity in the vanishing radial family and the angular sines `sin((2l+2)θ)`. -/
  swirl : Fin M → Fin L → ℝ
  /-- Pressure in the radial sines `sin((2m+2)β)` and the odd angular cosines. -/
  pressure : Fin M → Fin L → ℝ

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- The polar coefficients, with one additional radial mode: the divergence-free overwrite of
the radial column in each odd spherical degree. -/
def polar (m : Fin (M + 1)) (l : Fin L) : ℝ :=
  oddPolarCoefficients (fun k ↦ B.radial k l) l m

/-- The compactified radial component with its exact angular conversion. -/
def radialComponent (β θ : ℝ) : ℝ :=
  ∑ l : Fin L, oddRadialEvaluation M l β (fun m ↦ B.radial m l) * scalarAngularBasis L l θ

/-- The compactified polar component after the coefficient overwrite. -/
def polarComponent (β θ : ℝ) : ℝ :=
  ∑ l : Fin L, oddRadialEvaluation (M + 1) l β (fun m ↦ B.polar m l) *
    polarAngularBasis L l θ

/-- The compactified swirl component in the vanishing radial family and the angular sines. -/
def swirlComponent (β θ : ℝ) : ℝ :=
  ∑ m, ∑ l : Fin L, B.swirl m l * vanishingCosineMode m β * evenSineMode l θ

/-- The compactified pressure in radial sines and odd angular cosines. -/
def compactifiedPressure (β θ : ℝ) : ℝ :=
  ∑ m, ∑ l : Fin L, B.pressure m l * evenSineMode m β * Real.cos ((2 * (l : ℝ) + 1) * θ)

/-- Physical spherical velocity components, ordered radial, polar and azimuthal. -/
def sphericalVelocity (r θ : ℝ) : Fin 3 → ℝ :=
  let β := Real.arctan (r / B.scale)
  fun i ↦ Real.cos β *
    ![B.radialComponent β θ, B.polarComponent β θ, B.swirlComponent β θ] i

/-- The stored pressure at physical radius, with the compactification factor. It is `-π` for
the pressure `π` in the sign of Assumption 1, as for the profile in `PressureConvention.lean`. -/
def physicalPressure (r θ : ℝ) : ℝ :=
  let β := Real.arctan (r / B.scale)
  Real.cos β * B.compactifiedPressure β θ

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
