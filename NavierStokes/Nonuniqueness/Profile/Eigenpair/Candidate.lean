/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialReconstruction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Exact continuum evaluation of the odd eigenfunction candidate

Boundary index one uses odd spherical degrees in its radial and polar velocity.
The first radial column uses odd cosines; later columns use even sines.
The source overwrites the polar coefficients by the rectangular divergence solve.
Swirl uses even sine frequencies in both variables. Pressure keeps odd angular
cosines, without the velocity's spherical conversion, and the mixed radial basis.

These finite formulas retain the actual source reconstruction in exact arithmetic.
They give weighted compactified incompressibility in every odd harmonic
(`modal_divergence_eq_zero`), not the temporal eigenpair equation, its residual bound, its
normalization, or its unstable eigenvalue.

The source reverses the radial descriptor before its divergence solve and applies the `10`
stencil of `div_mat` to the first column and the `00` stencil to the later ones; the omitted
lower sine frequency is zero. At the origin the first radial value is `a`, the sum of its radial
coefficients, the overwritten polar value is `-a` and the first angular polynomial is `X`, which
together give the constant Cartesian value `a e₃`; the reconstruction keeps it instead of a zero
extension. The words of `up_eig.mat` in `Profile/Data/Eigenpair` are data only: no module loads
them, and the unstable eigenvalue of the proof comes from the determinant route.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 5.6: the expansion of `v`, with the relations (5.19).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open scoped BigOperators

/-- The first odd spherical conversion contains only its degree-one cosine coefficient. -/
theorem firstAngularConversion {L : ℕ} (l j : Fin L) (hl : l.val = 0) :
    angularConversion L l j = if j = l then 1 else 0 := by
  unfold angularConversion
  rw [hl, PDE.Analysis.oddCosineCoefficient_zero]
  have hjl : j.val = 0 ↔ j = l := by
    constructor
    · intro hj
      apply Fin.ext
      exact hj.trans hl.symm
    · rintro rfl
      exact hl
  simp only [hjl]

/-- The first odd scalar spherical mode is the physical axial cosine. -/
theorem firstScalarAngularBasis {L : ℕ} (l : Fin L) (hl : l.val = 0) (θ : ℝ) :
    scalarAngularBasis L l θ = Real.cos θ := by
  simp [scalarAngularBasis, firstAngularConversion l _ hl, apply_ite, hl]

/-- The first odd polar spherical mode is the physical polar sine. -/
theorem firstPolarAngularBasis {L : ℕ} (l : Fin L) (hl : l.val = 0) (θ : ℝ) :
    polarAngularBasis L l θ = Real.sin θ := by
  simp [polarAngularBasis, firstAngularConversion l _ hl, apply_ite, hl]

/-- At the origin only the first radial branch can have nonzero values. -/
theorem radialEvaluation_zero (M l : ℕ) (c : Fin M → ℝ) :
    radialEvaluation M l 0 c = if l = 0 then ∑ m, c m else 0 := by
  by_cases hl : l = 0
  · simp [radialEvaluation, radialMode, hl, oddCosineMode]
  · simp [radialEvaluation, radialMode, hl, evenSineMode]

/-- The compactified radial divergence at the origin is twice the radial value. -/
theorem radialDivergence_radialEvaluation_zero (M l : ℕ) (c : Fin M → ℝ) :
    radialDivergence (fun t ↦ radialEvaluation M l t c) 0 =
      2 * radialEvaluation M l 0 c := by
  norm_num [radialDivergence]

/-- The first odd harmonic has opposite radial and polar values at the origin.
This is the cancellation giving a constant Cartesian axial value, rather than zero. -/
theorem firstPolarEvaluation_zero {M L : ℕ} (c : Fin M → ℝ)
    (l : Fin L) (hl : l.val = 0) :
    radialEvaluation (M + 1) l 0 (polarCoefficients c l) = -∑ m, c m := by
  have h := modal_divergence_eq_zero c l 0
  rw [radialDivergence_radialEvaluation_zero, radialEvaluation_zero] at h
  simp only [angularEigenvalue, hl, Nat.cast_zero, mul_zero, zero_add, ite_true] at h
  rw [hl]
  linarith

/-- Finite coefficient arrays with the source's odd boundary descriptor and polar shape. -/
structure CandidateCoefficients (M L : ℕ) where
  /-- Physical radius scale in `β = arctan(r / scale)`. -/
  scale : ℝ
  /-- Radial velocity in odd spherical degrees and the column-dependent radial basis. -/
  radial : Fin M → Fin L → ℝ
  /-- Stored polar array, subsequently replaced by the source divergence overwrite. -/
  storedPolar : Fin (M + 1) → Fin L → ℝ
  /-- Swirl coefficients in even radial and angular sine modes. -/
  swirl : Fin M → Fin L → ℝ
  /-- Pressure coefficients in odd angular cosines and the mixed radial basis. -/
  pressure : Fin M → Fin L → ℝ

/-- The actual polar overwrite for each odd spherical degree. -/
def CandidateCoefficients.overwrittenPolar {M L : ℕ} (B : CandidateCoefficients M L)
    (m : Fin (M + 1)) (l : Fin L) : ℝ :=
  polarCoefficients (fun k ↦ B.radial k l) l m

/-- Radial component after applying the exact odd spherical angular conversion. -/
def CandidateCoefficients.radialComponent {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ l : Fin L, radialEvaluation M l β (fun m ↦ B.radial m l) * scalarAngularBasis L l θ

/-- Polar component after the source's coefficient overwrite. -/
def CandidateCoefficients.polarComponent {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ l : Fin L, radialEvaluation (M + 1) l β (fun m ↦ B.overwrittenPolar m l) *
    polarAngularBasis L l θ

/-- Swirl uses the source `00` bases, starting at frequency two in both variables. -/
def CandidateCoefficients.swirlComponent {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ m, ∑ l : Fin L, B.swirl m l * evenSineMode m β * evenSineMode l θ

/-- Pressure retains its odd cosine angular basis, without spherical coefficient conversion. -/
def CandidateCoefficients.compactifiedPressure {M L : ℕ} (B : CandidateCoefficients M L)
    (β θ : ℝ) : ℝ :=
  ∑ m, ∑ l : Fin L, B.pressure m l * radialMode l m β * Real.cos ((2 * (l : ℝ) + 1) * θ)

/-- Physical spherical velocity, with the actual common compactification multiplier. -/
def CandidateCoefficients.sphericalVelocity {M L : ℕ} (B : CandidateCoefficients M L)
    (r θ : ℝ) : Fin 3 → ℝ :=
  let β := Real.arctan (r / B.scale)
  fun i ↦ Real.cos β *
    ![B.radialComponent β θ, B.polarComponent β θ, B.swirlComponent β θ] i

/-- Physical stored pressure, before any convention for the temporal eigenpair equation. -/
def CandidateCoefficients.physicalPressure {M L : ℕ} (B : CandidateCoefficients M L)
    (r θ : ℝ) : ℝ :=
  let β := Real.arctan (r / B.scale)
  Real.cos β * B.compactifiedPressure β θ

end NavierStokes.SpectralProfile.Eigenpair
