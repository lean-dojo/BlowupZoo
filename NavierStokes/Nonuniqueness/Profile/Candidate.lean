/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularEigenfunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Exact continuum evaluation of finite candidate arrays

The frequency-domain input already stores the radial velocity in even
spherical angular modes. Evaluation applies the exact spherical-to-cosine
matrix; the polar angular evaluator uses its negative derivative. The supplied
polar array is overwritten by the rectangular divergence reconstruction.
The swirl and pressure arrays retain their trigonometric angular bases.

Physical components use `β = arctan(r / scale)` and the factor `cos β`.
Evaluation and the overwrite are interpreted in exact real arithmetic; the
definitions do not include the numerical code's floating-point roundoff or grid interpolation.
The pinned `UP.mat` has scale `22`, `300` radial modes and `150` angular modes.
`upCandidate` maps exact rational input arrays into these continuum definitions.
The small provenance record and exact input mapping are documented in
`NavierStokes/Nonuniqueness/Computation/profile-source.json`; numerical bounds
are not inferred from the data or its hash.

The angular spectral equation and finite radial reconstruction give zero weighted compactified
spherical divergence in every angular mode (`modal_divergence_eq_zero`). `CartesianReconstruction`
identifies the evaluator with a Cartesian field and proves its punctured divergence identity;
`OriginContinuity` and `WeakDivergence` give its continuous and distributionally incompressible
extension through the origin.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 5.6: the expansion (5.17) and the relations (5.18), for `U`.
* T. Y. Hou, Y. Wang and C. Yang, numerical data and original computer-assisted proof,
  [HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/615ee6f3eca3abad7b5814fe9334bcd80bea0328),
  file `data/UP.mat`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Finite input arrays with the source's distinct radial and polar shapes.
The stored polar array records the input but is overwritten during reconstruction. -/
structure CandidateCoefficients (M L : ℕ) where
  /-- Physical radius scale in `β = arctan(r / scale)`. -/
  scale : ℝ
  /-- Radial velocity in odd radial sine and even spherical angular modes. -/
  radial : Fin M → Fin L → ℝ
  /-- Stored polar coefficients, with one additional radial mode. -/
  storedPolar : Fin (M + 1) → Fin L → ℝ
  /-- Swirl velocity in odd radial and angular sine modes. -/
  swirl : Fin M → Fin L → ℝ
  /-- Pressure in odd radial cosine and even angular cosine modes. -/
  pressure : Fin M → Fin L → ℝ

/-- Apply the source's polar overwrite independently in each even angular mode. -/
def CandidateCoefficients.overwrittenPolar {M L : ℕ} (B : CandidateCoefficients M L)
    (m : Fin (M + 1)) (l : Fin L) : ℝ :=
  polarCoefficients (fun k ↦ B.radial k l) l m

/-- The compactified radial component with its explicit angular evaluation conversion. -/
def CandidateCoefficients.radialComponent {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ l, oddSineEvaluation M β (fun m ↦ B.radial m l) * scalarAngularBasis L l θ

/-- The compactified polar component after the coefficient overwrite. -/
def CandidateCoefficients.polarComponent {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ l, oddSineEvaluation (M + 1) β (fun m ↦ B.overwrittenPolar m l) *
    polarAngularBasis L l θ

/-- The compactified swirl component retains the source's odd sine angular basis. -/
def CandidateCoefficients.swirlComponent {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ m, ∑ l, B.swirl m l * oddSineMode m β * oddSineMode l θ

/-- The pressure evaluator retains odd radial cosines and even angular cosines. -/
def CandidateCoefficients.compactifiedPressure {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ m, ∑ l, B.pressure m l * Real.cos ((2 * (m : ℝ) + 1) * β) *
    Real.cos (2 * (l : ℝ) * θ)

/-- Physical spherical velocity components, ordered radial, polar, and azimuthal.
The angular frame's identification with Cartesian fields is not part of this definition. -/
def CandidateCoefficients.sphericalVelocity {M L : ℕ} (B : CandidateCoefficients M L)
    (r θ : ℝ) : Fin 3 → ℝ :=
  let β := Real.arctan (r / B.scale)
  fun i ↦ Real.cos β *
    ![B.radialComponent β θ, B.polarComponent β θ, B.swirlComponent β θ] i

/-- The stored pressure at physical radius, with the source compactification factor. It is
`-p` for the pressure `p` of Assumption 1 (`PressureConvention.lean`). -/
def CandidateCoefficients.physicalPressure {M L : ℕ} (B : CandidateCoefficients M L)
    (r θ : ℝ) : ℝ :=
  let β := Real.arctan (r / B.scale)
  Real.cos β * B.compactifiedPressure β θ

/-- Map the pinned profile's exact rational coefficient arrays to its continuum evaluator.
IEEE-754 binary64 inputs are decoded to exact rationals by the provenance extractor. -/
def upCandidate
    (radial swirl pressure : Fin 300 → Fin 150 → ℚ)
    (storedPolar : Fin 301 → Fin 150 → ℚ) : CandidateCoefficients 300 150 where
  scale := 22
  radial m l := radial m l
  storedPolar m l := storedPolar m l
  swirl m l := swirl m l
  pressure m l := pressure m l

end NavierStokes.SpectralProfile
