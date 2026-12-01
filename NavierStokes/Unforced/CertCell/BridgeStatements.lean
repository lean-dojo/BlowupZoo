/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.Defs
public import NavierStokes.Unforced.CertCell.CouplingStatements
public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.CertCell.StatementDefs
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas

/-!
# Statements of the bridge from integrals over space and time to the half plane

The coercive estimate is about integrals over a period and `ℝ³`, the cell layer about forms on the
half plane; we state the facts that carry one to the other. The end statement is
`Breakdown.CertCell.Bridge.ModeDensityBridgeHolds`: under symmetry and admissibility conditions, the
integrals of the two parts of the density over `[0, 1] × ℝ³` are `4π · D.formPos` and
`4π · D.formNeg`. The others treat modes under time shifts, rotations and `z ↦ -z`, and traces on
`z = 0`. `NavierStokes.Unforced.CertCell.ModeDensityBridgeLinks` proves the end statement from ten
of them.

## Motivation

The coercive estimate of a certificate is about integrals over a period and over `ℝ³`. The
cell layer works with forms on the half plane `{(r, z) : r > 0, z > 0}`. Which facts carry one
to the other? This module states them, one proposition for each lemma: how the modes of a
field behave under time shifts, rotations, conjugation and the reflection `z ↦ −z`, which
modes vanish, how an integral over `ℝ³` reduces to the half plane, how a mode has a trace on
the plane `z = 0`, and bounds for the stretch term and for patches. It serves the cell layer,
which derives the coercive estimate of an extended certificate from a cell system (question
`unforced`).

## The idea

A mode of index `ξ = (a, b)` is the Fourier coefficient of a field for the frequency `a` in
time and `b` in the angle about the axis, in the rotated frame. The symmetry class of the
layer contains the rotation by `π/m` with the time shift `1/2` and the reflection `z ↦ −z`.
Then only the modes `labelHarmonic m ι = (2ι₂ − ι₁, ι₁ m)` can be nonzero (`ClassSupportHolds`),
and a mode with reflected index at the reflected point is the mode itself up to signs
(`ModeFlipHolds`). For functions `g_ξ` that are invariant under rotations and compatible with
the reflection, `∫_{ℝ³} Σ_ξ g_ξ = 4π Σ_ξ ∫_{half plane} g_ξ r` (`HalfPlaneReductionHolds`). The
end statement `ModeDensityBridgeHolds` says that the integrals over one period and `ℝ³` of the
positive and of the negative part of the density of a perturbation are `4π` times the half
plane forms `formPos` and `formNeg`. The trace at `z = 0` of a function `f` with weak
derivative `fz` is written as `upperTrace f fz h = −∫₀ʰ (fz(z)(1 − z/h) − f(z)/h) dz`; the
statements say that it agrees with the trace from below and does not depend on `h`. The
stretch term of the density is expanded in products of three modes (`stretchTriple`), which
are bounded by charges (`StretchTripleBoundHolds`, `CrossWaveBoundHolds`).

## Main results

The module has definitions: two structures of symmetry conditions, auxiliary functions, and
propositions named `...Holds`. Three theorems derive one proposition from others; they are
not listed. The main definitions:

* **definition** `Breakdown.CertCell.Bridge.ModeDensityBridgeHolds`: for cell layer data with
  a mode class, a model invariant under the reflection, a weak second derivative of the given
  field, measurable bounds, weights compatible with the reflection and admissible weights, and
  for every perturbation: the integral of `densityPosWith` over `[0, 1] × ℝ³` is
  `4π · D.formPos q v G H`, and the integral of `densityNegWith` is `4π · D.formNeg q v G H`.
* **definition** `Breakdown.CertCell.Bridge.HalfPlaneReductionHolds`,
  `Breakdown.CertCell.Bridge.RotationAverageHolds`: the reduction of `∫ Σ_ξ g_ξ` to the half
  plane displayed above, and the identity `∫ f = ∫ (1/2π) ∫₀^{2π} f(R_φ y) dφ dy`.
* **definition** `Breakdown.CertCell.Bridge.LabelArithmeticHolds`,
  `Breakdown.CertCell.Bridge.ModeOffLatticeHolds`, `Breakdown.CertCell.Bridge.ClassSupportHolds`:
  `labelHarmonic m` is injective and commutes with the reflection and the negation of labels,
  and its range is `{ξ : m ∣ ξ₂, ξ₁ + ξ₂/m even}`; the modes of a perturbation that is invariant
  under a rotation with a time shift vanish when the phase of the index is not one; for a mode
  class the modes outside the range vanish almost everywhere.
* **definition** `Breakdown.CertCell.Bridge.ModeShiftRotateHolds`,
  `Breakdown.CertCell.Bridge.ModeShiftRotateTensorHolds`,
  `Breakdown.CertCell.Bridge.ModeConjugateHolds`, `Breakdown.CertCell.Bridge.ModeFlipHolds`: a
  time shift and a rotation multiply a mode by a phase and rotate its components; the mode of
  index `−ξ` is the conjugate; the reflection acts by the signs `frameSign`.
* **definition** `Breakdown.CertCell.Bridge.IsFlipCompatible`,
  `Breakdown.CertCell.Bridge.IsFlipInvariantModel`: the weights and bounds, respectively the
  given field and its second derivative, are compatible with the reflection.
* **definition** `Breakdown.CertCell.Bridge.upperTrace`, `Breakdown.CertCell.Bridge.lowerTrace`,
  `Breakdown.CertCell.Bridge.HasWeakDerivOn`, `Breakdown.CertCell.Bridge.TraceMatchHolds`,
  `Breakdown.CertCell.Bridge.TraceHeightHolds`, `Breakdown.CertCell.Bridge.TraceFlipHolds`: the
  two integral formulas for the value at `0`, weak derivatives on an interval, and the three
  statements that the formulas agree, do not depend on `h`, and are exchanged by `z ↦ −z`.
* **definition** `Breakdown.CertCell.Bridge.stretchTriple`,
  `Breakdown.CertCell.Bridge.MeanStretchModeSumHolds`,
  `Breakdown.CertCell.Bridge.StretchTripleBoundHolds`,
  `Breakdown.CertCell.Bridge.CrossWaveBoundHolds`: the symmetric trilinear expression of the
  stretch term in a mode of the given field and two modes of the perturbation, the expansion of
  the mean stretch as a sum of such terms, and their bounds by `crossCharge`.
* **definition** `Breakdown.CertCell.Bridge.PatchTraceBoundHolds`,
  `Breakdown.CertCell.Bridge.PatchCreditHolds`: the square of a trace integral on the bottom of
  a patch is at most the product of a weighted integral of the velocity mode and a weighted
  Dirichlet integral of the test function; the matrix form of this bound for finitely many
  test functions.
* **definition** `Breakdown.CertCell.Bridge.HessianEnergyIdentityHolds`,
  `Breakdown.CertCell.Bridge.VelocitySixthIntegralHolds`,
  `Breakdown.CertCell.Bridge.PairingModeIdentityHolds`: for a perturbation `∫∫ |H|² = ∫∫ |tr H|²`
  over a period; the time integral of the `L⁶` norm of the velocity is finite; the pairing of
  two matrix fields over a period is the sum of the pairings of their modes.

Further definitions state the same kind of facts for moments over strips and at corners
(`Breakdown.CertCell.Bridge.StripMomentTraceHolds`, `Breakdown.CertCell.Bridge.CornerTraceHolds`,
`Breakdown.CertCell.Bridge.CornerMatchHolds`, `Breakdown.CertCell.Bridge.CornerFlipHolds`), for
the data of a perturbation under the reflection (`Breakdown.CertCell.Bridge.PlaneDataFlipHolds`,
`Breakdown.CertCell.Bridge.StripDataFlipHolds`, `Breakdown.CertCell.Bridge.CornerDataFlipHolds`,
`Breakdown.CertCell.Bridge.ScalarPlaneFlipHolds`), for weak derivatives of modes in `z`
(`Breakdown.CertCell.Bridge.ModeHeightDerivHolds`), and the patch entries
`Breakdown.CertCell.Bridge.PatchEntry`, `Breakdown.CertCell.Bridge.IsPatchEntry`.

* **general lemma** `Breakdown.CertCell.Bridge.tfBilin_add_left`,
  `Breakdown.CertCell.Bridge.tfBilin_add_model`, `Breakdown.CertCell.Bridge.tfBilin_add_right`,
  `Breakdown.CertCell.Bridge.tfBilin_smul_left`, `Breakdown.CertCell.Bridge.tfBilin_smul_model` and
  1 more, in the last section of the file: basic facts that several modules use. Each has its own
  docstring.

## Relations

The module imports the definitions of `NavierStokes.Unforced.CertCell.StatementDefs`,
`NavierStokes.Unforced.CertCell.Defs` and `NavierStokes.Unforced.CertCell.CouplingStatements`.
Each proposition is proved in a module of its own, for example
`NavierStokes.Unforced.CertCell.ModeShiftRotate`,
`NavierStokes.Unforced.CertCell.HalfPlaneReduction`,
`NavierStokes.Unforced.CertCell.CornerTrace` and `NavierStokes.Unforced.CertCell.CrossWaveBound`;
`NavierStokes.Unforced.CertCell.ModeDensityBridgeLinks` proves `ModeDensityBridgeHolds` from
ten of the other propositions, and `NavierStokes.Unforced.CertCell.TopStatements` uses it. 41
modules import this one.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here for the analysis: the rest
states propositions, and the modules named above prove them. The symmetry and admissibility
conditions in `ModeDensityBridgeHolds` are hypotheses that the cell layer derives from a cell
system. -/

@[expose] public section

open scoped ContDiff ENNReal ComplexOrder
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

structure IsFlipCompatible {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (w : Space → ℝ) : Prop where
  strain_flip : ∀ ξ y, m.convD (m.classOf (flipLabel ξ)) (flipPoint y) = m.convD (m.classOf ξ) y
  vorticity_flip : ∀ ξ y, m.convZ (m.classOf (flipLabel ξ)) (flipPoint y) = m.convZ (m.classOf ξ) y
  weight_flip : ∀ y, w (flipPoint y) = w y
  eps_mirror : ∃ π : Equiv.Perm (Fin nE), ∀ β,
    (m.epsP (π β)).modes = flipLabel '' (m.epsP β).modes ∧ (m.epsP (π β)).frame = -(m.epsP β).frame ∧
    ∀ y, (m.epsP (π β)).wt (flipPoint y) = (m.epsP β).wt y
      ∧ (m.epsP (π β)).speed (flipPoint y) = (m.epsP β).speed y
      ∧ (y 2 ≠ 0 → (m.epsP (π β)).share1 (flipPoint y) = (m.epsP β).share1 y
        ∧ (m.epsP (π β)).share2 (flipPoint y) = (m.epsP β).share2 y
        ∧ (m.epsP (π β)).len (flipPoint y) = (m.epsP β).len y
        ∧ (m.epsP (π β)).t0 (flipPoint y) = (m.epsP β).t0 y
        ∧ (m.epsP (π β)).t1 (flipPoint y) = (m.epsP β).t1 y
        ∧ (m.epsP (π β)).t2 (flipPoint y) = (m.epsP β).t2 y
        ∧ (m.epsP (π β)).t3 (flipPoint y) = (m.epsP β).t3 y
        ∧ (m.epsP (π β)).scale (flipPoint y) = (m.epsP β).scale y)
  mu_mirror : ∃ π : Equiv.Perm (Fin nM), ∀ β,
    (m.muP (π β)).modes = flipLabel '' (m.muP β).modes ∧ (m.muP (π β)).frame = -(m.muP β).frame ∧
    (m.muP (π β)).eta = (m.muP β).eta ∧
    ∀ y, (m.muP (π β)).wt (flipPoint y) = (m.muP β).wt y
      ∧ (m.muP (π β)).speed (flipPoint y) = (m.muP β).speed y
      ∧ (y 2 ≠ 0 → (m.muP (π β)).share (flipPoint y) = (m.muP β).share y
        ∧ (m.muP (π β)).t4 (flipPoint y) = (m.muP β).t4 y)
  harmonics_flip : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics
  amplitudes_flip : ∀ β y, h.ampW (flipLabel β) (flipPoint y) = h.ampW β y
    ∧ h.ampGradW (flipLabel β) (flipPoint y) = h.ampGradW β y
    ∧ h.ampVort (flipLabel β) (flipPoint y) = h.ampVort β y
    ∧ h.ampGradVort (flipLabel β) (flipPoint y) = h.ampGradVort β y
  sups_flip : ∀ y, h.supVort (flipPoint y) = h.supVort y ∧ h.supGradVort (flipPoint y) = h.supGradVort y
  amplitudes_axi : ∀ β φ y, h.ampW β (axialRot φ y) = h.ampW β y
    ∧ h.ampGradW β (axialRot φ y) = h.ampGradW β y
    ∧ h.ampVort β (axialRot φ y) = h.ampVort β y
    ∧ h.ampGradVort β (axialRot φ y) = h.ampGradVort β y
  sups_axi : ∀ φ y, h.supVort (axialRot φ y) = h.supVort y ∧ h.supGradVort (axialRot φ y) = h.supGradVort y
  eps_speed_axi : ∀ β, IsAxisymmetric (m.epsP β).speed
  mu_speed_axi : ∀ β, IsAxisymmetric (m.muP β).speed

structure IsFlipInvariantModel (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop where
  field_flip : ∀ σ y, W σ (flipPoint y) = flipPoint (W σ y)
  hessian_flip : ∀ σ y a b, HW σ (flipPoint y) (flipPoint a) (flipPoint b) = flipPoint (HW σ y a b)

def LabelArithmeticHolds : Prop :=
  ∀ m : ℕ, 1 ≤ m → Function.Injective (labelHarmonic m) ∧
    (∀ ι, labelHarmonic m (labelFlip ι) = flipLabel (labelHarmonic m ι)) ∧
    (∀ ι, labelHarmonic m (-ι) = -labelHarmonic m ι) ∧
    ∀ ξ : ℤ × ℤ, IsLatticeHarmonic m ξ ↔ ((m : ℤ) ∣ ξ.2 ∧ Even (ξ.1 + ξ.2 / m))

def VelocitySixthIntegralHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g →
      ∫⁻ σ in Set.Icc (0 : ℝ) 1, (∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6)) ^ ((1 : ℝ) / 6) < ⊤

def ModeShiftRotateHolds : Prop :=
  ∀ (v : ℝ → Space → Space), IsTimePeriodic v → ∀ (ξ : ℤ × ℤ) (σ s φ : ℝ) (y : Space),
    MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => v (σ + p.1) (axialRot p.2 y))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) →
    modeVel ξ v (σ + s) (axialRot φ y) = fun i =>
      Complex.exp (((2 * Real.pi * ξ.1 * s + ξ.2 * φ : ℝ) : ℂ) * Complex.I)
        * ∑ j : Fin 3, ((axialRot φ (unitVector j) i : ℝ) : ℂ) * modeVel ξ v σ y j

def ModeShiftRotateTensorHolds : Prop :=
  (∀ (G : ℝ → Space → (Space →L[ℝ] Space)), IsTimePeriodic G → ∀ (ξ : ℤ × ℤ) (σ s φ : ℝ) (y : Space),
    (∀ j : Fin 3, MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => G (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) →
    modeGrad ξ G (σ + s) (axialRot φ y) = fun ij =>
      Complex.exp (((2 * Real.pi * ξ.1 * s + ξ.2 * φ : ℝ) : ℂ) * Complex.I)
        * ∑ a : Fin 3, ∑ b : Fin 3, ((axialRot φ (unitVector a) ij.1 * axialRot φ (unitVector b) ij.2 : ℝ) : ℂ)
          * modeGrad ξ G σ y (a, b)) ∧
  (∀ (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsTimePeriodic H → ∀ (ξ : ℤ × ℤ) (σ s φ : ℝ) (y : Space),
    (∀ j l : Fin 3, MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => H (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j)) (axialRot p.2 (unitVector l)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) →
    modeSecondDeriv ξ H (σ + s) (axialRot φ y) = fun ijl =>
      Complex.exp (((2 * Real.pi * ξ.1 * s + ξ.2 * φ : ℝ) : ℂ) * Complex.I)
        * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ((axialRot φ (unitVector a) ijl.1 * axialRot φ (unitVector b) ijl.2.1
            * axialRot φ (unitVector c) ijl.2.2 : ℝ) : ℂ) * modeSecondDeriv ξ H σ y (a, b, c))

def ModeConjugateHolds : Prop :=
  ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ξ : ℤ × ℤ) (σ : ℝ) (y : Space),
    modeVel (-ξ) v σ y = star (modeVel ξ v σ y) ∧ modeGrad (-ξ) G σ y = star (modeGrad ξ G σ y) ∧
      modeSecondDeriv (-ξ) H σ y = star (modeSecondDeriv ξ H σ y)

def ModeFlipHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) → ∀ ξ : ℤ × ℤ,
    ∀ᵐ z : ℝ × Space,
      modeVel (flipLabel ξ) v z.1 (flipPoint z.2) = (fun a => (frameSign a : ℂ) * modeVel ξ v z.1 z.2 a) ∧
      modeGrad (flipLabel ξ) G z.1 (flipPoint z.2)
        = (fun ab => ((frameSign ab.1 * frameSign ab.2 : ℝ) : ℂ) * modeGrad ξ G z.1 z.2 ab) ∧
      modeSecondDeriv (flipLabel ξ) H z.1 (flipPoint z.2)
        = (fun abc => ((frameSign abc.1 * frameSign abc.2.1 * frameSign abc.2.2 : ℝ) : ℂ)
            * modeSecondDeriv ξ H z.1 z.2 abc)

def ModeOffLatticeHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → ∀ α s : ℝ,
    (∀ᵐ z : ℝ × Space, v (z.1 + s) (axialRot α z.2) = axialRot α (v z.1 z.2)) → ∀ ξ : ℤ × ℤ,
    Complex.exp (((ξ.2 * α + 2 * Real.pi * ξ.1 * s : ℝ) : ℂ) * Complex.I) ≠ 1 →
    ∀ᵐ z : ℝ × Space, modeVel ξ v z.1 z.2 = 0 ∧ modeGrad ξ G z.1 z.2 = 0 ∧ modeSecondDeriv ξ H z.1 z.2 = 0

def ClassSupportHolds : Prop :=
  ∀ (Γ : Set Symmetry) (m : ℕ) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsModeClass Γ m → IsPerturbation Γ P v G H g → ∀ ξ : ℤ × ℤ, ¬ IsLatticeHarmonic m ξ →
    ∀ᵐ z : ℝ × Space, modeVel ξ v z.1 z.2 = 0 ∧ modeGrad ξ G z.1 z.2 = 0 ∧ modeSecondDeriv ξ H z.1 z.2 = 0

def HalfPlaneReductionHolds : Prop :=
  ∀ g : ℤ × ℤ → Space → ℝ≥0∞, (∀ ξ, AEMeasurable (g ξ)) →
    ∀ S : Set Space, (∀ φ y, axialRot φ y ∈ S ↔ y ∈ S) → (∀ᵐ y, y ∈ S) →
    (∀ ξ φ, ∀ y ∈ S, g ξ (axialRot φ y) = g ξ y) → (∀ ξ, ∀ᵐ y, g (flipLabel ξ) (flipPoint y) = g ξ y) →
    ∫⁻ y, ∑' ξ, g ξ y = ENNReal.ofReal (4 * Real.pi) * ∑' ξ, ∫⁻ p in halfPlane, g ξ (planePoint p) * ENNReal.ofReal p.1

def RotationAverageHolds : Prop :=
  ∀ f : Space → ℝ≥0∞, AEMeasurable f →
    ∫⁻ y, f y = ∫⁻ y, ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), f (axialRot φ y)

def hessFrobSq (A : Space →L[ℝ] Space →L[ℝ] Space) : ℝ :=
  ∑ j : Fin 3, ∑ l : Fin 3, ‖A (unitVector j) (unitVector l)‖ ^ 2

def HessianEnergyIdentityHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g →
      periodLIntegral (fun σ y => hessFrobSq (H σ y)) = periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2)

/-- The proposition that the integrals of the densities over a period are `4π` times the forms of
the half plane. That is, for every perturbation, the integral of `densityPosWith` over `[0, 1] × ℝ³`
is `4π · D.formPos q v G H` and that of `densityNegWith` is `4π · D.formNeg q v G H`. The hypotheses
on the cell layer data are a mode class, a model invariant under the flip, a weak second derivative
of the given field, measurable bounds, weights compatible with the flip and admissible weights. -/
def ModeDensityBridgeHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (D₀ : ℝ),
    IsModeClass D.cert.symmetries D.azimuthOrder → IsFlipInvariantModel D.given D.givenHess →
    CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess D₀ →
    (∀ q ∈ D.cert.params, HasMeasurableBoundData (D.pieces q) (D.bounds q)) →
    (∀ q ∈ D.cert.params, IsFlipCompatible (D.pieces q) (D.bounds q) D.cert.weightFn) →
    ∀ q ∈ D.cert.params, (∃ e₁ e₂ e₃ : ℝ, CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn D.given D.givenHess D.cert.weight e₁ e₂ e₃) →
    ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, CoerciveWeak.densityPosWith (D.pieces q) (D.cert.period q) (D.bounds q)
          D.cert.weightFn v G H D.given D.givenHess σ y) = ENNReal.ofReal (4 * Real.pi) * D.formPos q v G H ∧
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, CoerciveWeak.densityNegWith (D.pieces q) (D.cert.period q) (D.bounds q)
          D.cert.weightFn v G H D.given D.givenHess σ y) = ENNReal.ofReal (4 * Real.pi) * D.formNeg q v G H

def ModeTermFlipHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ),
    IsFlipCompatible m h w →
    ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ξ : ℤ × ℤ) (σ : ℝ) (y : Space), y 2 ≠ 0 →
      modeVel (flipLabel ξ) v σ (flipPoint y) = (fun a => (frameSign a : ℂ) * modeVel ξ v σ y a) →
      modeGrad (flipLabel ξ) G σ (flipPoint y)
        = (fun ab => ((frameSign ab.1 * frameSign ab.2 : ℝ) : ℂ) * modeGrad ξ G σ y ab) →
      modeSecondDeriv (flipLabel ξ) H σ (flipPoint y)
        = (fun abc => ((frameSign abc.1 * frameSign abc.2.1 * frameSign abc.2.2 : ℝ) : ℂ) * modeSecondDeriv ξ H σ y abc) →
      m.modeTerm P h w v G H (flipLabel ξ) σ (flipPoint y) = m.modeTerm P h w v G H ξ σ y

def StretchFlipHolds : Prop :=
  ∀ (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsFlipInvariantModel W HW → (∀ σ, Differentiable ℝ (W σ)) →
    ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space),
      v σ (flipPoint y) = flipPoint (v σ y) → (∀ a, G σ (flipPoint y) (flipPoint a) = flipPoint (G σ y a)) →
      CoerciveWeak.stretchFormWith W HW v G σ (flipPoint y) = CoerciveWeak.stretchFormWith W HW v G σ y

def stretchBilin (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ)
    (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) : ℂ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * ((gW (i, j) + gW (j, i)) / 2) * curlOfGrad g' j)
    + ∑ j : Fin 3, (∑ l : Fin 3, a l * curlGradOfSecondDeriv hW (j, l)) * curlOfGrad g' j
    + (1 / 2 : ℂ) * ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * curlGradOfSecondDeriv hW (j, l) * g (i, j) * a' n

def stretchTriple (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ)
    (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) : ℂ :=
  (stretchBilin gW hW a g a' g' + stretchBilin gW hW a' g' a g) / 2

def MeanStretchModeSumHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (D₀ : ℝ),
    CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess D₀ →
    IsHarmonicExpansion D.givenLabels D.given D.givenHess →
    ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g →
    ∀ᵐ p ∂(volume.restrict halfPlane),
      (∀ β ∈ D.givenLabels, Summable (fun ξ : ℤ × ℤ =>
        ‖stretchTriple (modeGrad β (gradField D.given) 0 (planePoint p)) (modeSecondDeriv β D.givenHess 0 (planePoint p))
          (modeVel ξ v 0 (planePoint p)) (modeGrad ξ G 0 (planePoint p))
          (star (modeVel (ξ + β) v 0 (planePoint p))) (star (modeGrad (ξ + β) G 0 (planePoint p)))‖)) ∧
      D.meanStretch v G p = ∑ β ∈ D.givenLabels, ∑' ξ : ℤ × ℤ,
        (stretchTriple (modeGrad β (gradField D.given) 0 (planePoint p)) (modeSecondDeriv β D.givenHess 0 (planePoint p))
          (modeVel ξ v 0 (planePoint p)) (modeGrad ξ G 0 (planePoint p))
          (star (modeVel (ξ + β) v 0 (planePoint p))) (star (modeGrad (ξ + β) G 0 (planePoint p)))).re

def crossCharge (σc γc ℓ : ℝ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : ℝ :=
  σc * cnormSq (curlOfGrad g) + 3 / (2 * Real.sqrt 2) * γc * (ℓ * cnormSq g + cnormSq a / ℓ)

def StretchTripleBoundHolds : Prop :=
  ∀ (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ) (σc γc : ℝ), 0 ≤ σc → 0 ≤ γc →
    (∀ u : Fin 3 → ℂ, cnormSq (fun i => ∑ j : Fin 3, ((gW (i, j) + gW (j, i)) / 2) * u j) ≤ σc ^ 2 * cnormSq u) →
    (∀ u : Fin 3 → ℂ, cnormSq (fun j => ∑ l : Fin 3, curlGradOfSecondDeriv hW (j, l) * u l) ≤ γc ^ 2 * cnormSq u) →
    ∀ a g a' g', ‖stretchTriple gW hW a g a' g'‖ ≤
      σc * Real.sqrt (cnormSq (curlOfGrad g)) * Real.sqrt (cnormSq (curlOfGrad g'))
        + 3 / (2 * Real.sqrt 2) * γc * (Real.sqrt (cnormSq a) * Real.sqrt (cnormSq g')
          + Real.sqrt (cnormSq a') * Real.sqrt (cnormSq g))

def CrossWaveBoundHolds : Prop :=
  ∀ (m : ℕ) (A A' B : Finset ℤ) (x x' : ℤ → (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ))
    (wg : ℤ → Fin 3 × Fin 3 → ℂ) (wh : ℤ → Fin 3 × Fin 3 × Fin 3 → ℂ) (σc γc ℓ βc : ℝ),
    1 ≤ m → 0 ≤ σc → 0 ≤ γc → 0 < ℓ → 0 < βc →
    (∀ θ (u : Fin 3 → ℂ), cnormSq (fun i => ∑ j : Fin 3,
        (∑ n ∈ B, azimuthPhase m n θ * ((wg n (i, j) + wg n (j, i)) / 2)) * u j) ≤ σc ^ 2 * cnormSq u) →
    (∀ θ (u : Fin 3 → ℂ), cnormSq (fun j => ∑ l : Fin 3,
        (∑ n ∈ B, azimuthPhase m n θ * curlGradOfSecondDeriv (wh n) (j, l)) * u l) ≤ γc ^ 2 * cnormSq u) →
    2 * ‖∑ n ∈ B, ∑ n₁ ∈ A, ∑ n₂ ∈ A', if n + n₁ = n₂ then
        stretchTriple (wg n) (wh n) (x n₁).1 (x n₁).2 (star (x' n₂).1) (star (x' n₂).2) else 0‖
      ≤ βc * ∑ n₁ ∈ A, crossCharge σc γc ℓ (x n₁).1 (x n₁).2
        + βc⁻¹ * ∑ n₂ ∈ A', crossCharge σc γc ℓ (x' n₂).1 (x' n₂).2

def upperTrace (f fz : ℝ → ℂ) (h : ℝ) : ℂ :=
  -∫ z in (0 : ℝ)..h, (fz z * ((1 - z / h : ℝ) : ℂ) - f z / (h : ℂ))

def lowerTrace (f fz : ℝ → ℂ) (h : ℝ) : ℂ :=
  ∫ z in (-h)..0, (fz z * ((1 + z / h : ℝ) : ℂ) + f z / (h : ℂ))

def HasWeakDerivOn (f fz : ℝ → ℂ) (a b : ℝ) : Prop :=
  MeasureTheory.IntegrableOn f (Set.Ioo a b) ∧ MeasureTheory.IntegrableOn fz (Set.Ioo a b) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo a b →
      ∫ z in Set.Ioo a b, f z * Complex.ofReal (deriv ψ z) = -∫ z in Set.Ioo a b, fz z * Complex.ofReal (ψ z)

def TraceFlipHolds : Prop :=
  ∀ (f fz : ℝ → ℂ) (h : ℝ) (s : ℂ),
    upperTrace (fun z => s * f (-z)) (fun z => -(s * fz (-z))) h = s * lowerTrace f fz h

def TraceMatchHolds : Prop :=
  ∀ (f fz : ℝ → ℂ) (h : ℝ), 0 < h → HasWeakDerivOn f fz (-(2 * h)) (2 * h) →
    upperTrace f fz h = lowerTrace f fz h

def TraceHeightHolds : Prop :=
  ∀ (f fz : ℝ → ℂ) (h h' : ℝ), 0 < h → h ≤ h' → HasWeakDerivOn f fz (-(2 * h')) (2 * h') →
    upperTrace f fz h = upperTrace f fz h'

def planeVel (ξ : ℤ × ℤ) (v : ℝ → Space → Space) (a : Fin 3) (r : ℝ) : ℝ → ℂ :=
  fun z => modeVel ξ v 0 (planePoint (r, z)) a

def planeVelHeight (ξ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (a : Fin 3) (r : ℝ) : ℝ → ℂ :=
  fun z => modeGrad ξ G 0 (planePoint (r, z)) (a, 2)

def planeVelHeight2 (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3) (r : ℝ) :
    ℝ → ℂ :=
  fun z => modeSecondDeriv ξ H 0 (planePoint (r, z)) (a, 2, 2)

def planeScalar (ξ : ℤ × ℤ) (q : ℝ → Space → ℝ) (r : ℝ) : ℝ → ℂ :=
  fun z => modeAverage ξ (fun τ φ (_ : Unit) => q τ (axialRot φ (planePoint (r, z)))) ()

def planeScalarHeight (ξ : ℤ × ℤ) (dq : ℝ → Space → Space) (r : ℝ) : ℝ → ℂ :=
  fun z => modeAverage ξ (fun τ φ (_ : Unit) => dq τ (axialRot φ (planePoint (r, z))) 2) ()

def StripMomentTraceHolds : Prop :=
  ∀ (h lo hi : ℝ) (wt t : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ), 0 < h → lo < hi →
    MeasureTheory.IntegrableOn F (Set.Icc lo hi ×ˢ Set.Icc 0 h) →
    MeasureTheory.IntegrableOn dF (Set.Icc lo hi ×ˢ Set.Icc 0 h) →
    Continuous wt → Continuous t →
    CellCert.CellFormula.heightStripMoment 0 h lo hi wt F dF t
      = ∫ r in lo..hi, ((wt r * t r : ℝ) : ℂ) * upperTrace (fun z => F (r, z)) (fun z => dF (r, z)) h

def HasWeakPlaneDerivsOn (F Fr Fz Frz : ℝ × ℝ → ℂ) (R : Set (ℝ × ℝ)) : Prop :=
  MeasureTheory.IntegrableOn F R ∧ MeasureTheory.IntegrableOn Fr R ∧ MeasureTheory.IntegrableOn Fz R ∧
    MeasureTheory.IntegrableOn Frz R ∧
    ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior R →
      (∫ p in R, F p * Complex.ofReal (fderiv ℝ ψ p (1, 0)) = -∫ p in R, Fr p * Complex.ofReal (ψ p)) ∧
      (∫ p in R, F p * Complex.ofReal (fderiv ℝ ψ p (0, 1)) = -∫ p in R, Fz p * Complex.ofReal (ψ p)) ∧
      (∫ p in R, Fr p * Complex.ofReal (fderiv ℝ ψ p (0, 1)) = -∫ p in R, Frz p * Complex.ofReal (ψ p))

def CornerFlipHolds : Prop :=
  ∀ (F Fr Fz Frz : ℝ × ℝ → ℂ) (cr orr h : ℝ) (s : ℂ),
    CellCert.CellFormula.cornerMoment cr orr 0 h (fun p => s * F (p.1, -p.2)) (fun p => s * Fr (p.1, -p.2))
        (fun p => -(s * Fz (p.1, -p.2))) (fun p => -(s * Frz (p.1, -p.2)))
      = s * CellCert.CellFormula.cornerMoment cr orr 0 (-h) F Fr Fz Frz

def CornerMatchHolds : Prop :=
  ∀ (F Fr Fz Frz : ℝ × ℝ → ℂ) (cr orr h lo hi : ℝ), cr ≠ orr → 0 < h → lo < min cr orr → max cr orr < hi →
    HasWeakPlaneDerivsOn F Fr Fz Frz (Set.Icc lo hi ×ˢ Set.Icc (-(2 * h)) (2 * h)) →
    CellCert.CellFormula.cornerMoment cr orr 0 h F Fr Fz Frz = CellCert.CellFormula.cornerMoment cr orr 0 (-h) F Fr Fz Frz

def CornerTraceHolds : Prop :=
  ∀ (F Fr Fz Frz : ℝ × ℝ → ℂ) (cr orr h : ℝ), cr ≠ orr → 0 < h →
    MeasureTheory.IntegrableOn F (Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc 0 h) →
    MeasureTheory.IntegrableOn Fr (Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc 0 h) →
    MeasureTheory.IntegrableOn Fz (Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc 0 h) →
    MeasureTheory.IntegrableOn Frz (Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc 0 h) →
    CellCert.CellFormula.cornerMoment cr orr 0 h F Fr Fz Frz
      = CellCert.CellFormula.edgeSign cr orr * ∫ r in Set.Icc (min cr orr) (max cr orr),
          ((((1 / (cr - orr) : ℝ)) : ℂ) * upperTrace (fun z => F (r, z)) (fun z => Fz (r, z)) h
            + (((r - orr) / (cr - orr) : ℝ) : ℂ) * upperTrace (fun z => Fr (r, z)) (fun z => Frz (r, z)) h)

def ModeHeightDerivHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → ∀ (ξ : ℤ × ℤ) (a : Fin 3),
    ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ h : ℝ, 0 < h →
      HasWeakDerivOn (planeVel ξ v a r) (planeVelHeight ξ G a r) (-h) h ∧
      HasWeakDerivOn (planeVelHeight ξ G a r) (planeVelHeight2 ξ H a r) (-h) h ∧
      HasWeakDerivOn (fun z => modeGrad ξ G 0 (planePoint (r, z)) (a, 0))
        (fun z => modeSecondDeriv ξ H 0 (planePoint (r, z)) (a, 0, 2)) (-h) h

def PlaneDataFlipHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (a : Fin 3), ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ h : ℝ, 0 < h →
      upperTrace (planeVel (flipLabel ξ) v a r) (planeVelHeight (flipLabel ξ) G a r) h
          = (frameSign a : ℂ) * upperTrace (planeVel ξ v a r) (planeVelHeight ξ G a r) h ∧
      upperTrace (planeVelHeight (flipLabel ξ) G a r) (planeVelHeight2 (flipLabel ξ) H a r) h
          = -((frameSign a : ℂ) * upperTrace (planeVelHeight ξ G a r) (planeVelHeight2 ξ H a r) h)

def planeVelRadial (ξ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (a : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeGrad ξ G 0 (planePoint p) (a, 0)

def planeVelMixed (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeSecondDeriv ξ H 0 (planePoint p) (a, 0, 2)

def StripDataFlipHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (a : Fin 3) (lo hi h h' : ℝ) (wt t : ℝ → ℝ),
      0 < lo → lo < hi → 0 < h → 0 < h' → Continuous wt → Continuous t →
      CellCert.CellFormula.heightStripMoment 0 h lo hi wt (fun p => planeVel (flipLabel ξ) v a p.1 p.2)
          (fun p => planeVelHeight (flipLabel ξ) G a p.1 p.2) t
        = (frameSign a : ℂ) * CellCert.CellFormula.heightStripMoment 0 h' lo hi wt
          (fun p => planeVel ξ v a p.1 p.2) (fun p => planeVelHeight ξ G a p.1 p.2) t ∧
      CellCert.CellFormula.heightStripMoment 0 h lo hi wt (fun p => planeVelHeight (flipLabel ξ) G a p.1 p.2)
          (fun p => planeVelHeight2 (flipLabel ξ) H a p.1 p.2) t
        = -((frameSign a : ℂ) * CellCert.CellFormula.heightStripMoment 0 h' lo hi wt
          (fun p => planeVelHeight ξ G a p.1 p.2) (fun p => planeVelHeight2 ξ H a p.1 p.2) t)

def CornerDataFlipHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (a : Fin 3) (cr orr h h' : ℝ), 0 < cr → 0 < orr → cr ≠ orr → 0 < h → 0 < h' →
      CellCert.CellFormula.cornerMoment cr orr 0 h (fun p => planeVel (flipLabel ξ) v a p.1 p.2)
          (planeVelRadial (flipLabel ξ) G a) (fun p => planeVelHeight (flipLabel ξ) G a p.1 p.2)
          (planeVelMixed (flipLabel ξ) H a)
        = (frameSign a : ℂ) * CellCert.CellFormula.cornerMoment cr orr 0 h' (fun p => planeVel ξ v a p.1 p.2)
          (planeVelRadial ξ G a) (fun p => planeVelHeight ξ G a p.1 p.2) (planeVelMixed ξ H a)

def ScalarPlaneFlipHolds : Prop :=
  ∀ (q : ℝ → Space → ℝ) (dq : ℝ → Space → Space),
    AEStronglyMeasurable (fun z : ℝ × Space => q z.1 z.2) volume →
    AEStronglyMeasurable (fun z : ℝ × Space => dq z.1 z.2) volume → IsTimePeriodic q → IsTimePeriodic dq →
    (∀ᵐ σ, IsWeakGradient (fun y => q σ y • unitVector 0) (fun y => (innerSL ℝ (dq σ y)).smulRight (unitVector 0))) →
    (∀ R : ℝ, periodLIntegral (fun σ y => if ‖y‖ ≤ R then q σ y ^ 2 + ‖dq σ y‖ ^ 2 else 0) < ⊤) →
    (∀ᵐ z : ℝ × Space, q z.1 (flipPoint z.2) = q z.1 z.2) →
    ∀ ξ : ℤ × ℤ, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ h : ℝ, 0 < h →
      upperTrace (planeScalar (flipLabel ξ) q r) (planeScalarHeight (flipLabel ξ) dq r) h
        = upperTrace (planeScalar ξ q r) (planeScalarHeight ξ dq r) h

def ScalarHeightDerivHolds : Prop :=
  ∀ (q : ℝ → Space → ℝ) (dq : ℝ → Space → Space),
    AEStronglyMeasurable (fun z : ℝ × Space => q z.1 z.2) volume →
    AEStronglyMeasurable (fun z : ℝ × Space => dq z.1 z.2) volume → IsTimePeriodic q → IsTimePeriodic dq →
    (∀ᵐ σ, IsWeakGradient (fun y => q σ y • unitVector 0) (fun y => (innerSL ℝ (dq σ y)).smulRight (unitVector 0))) →
    (∀ R : ℝ, periodLIntegral (fun σ y => if ‖y‖ ≤ R then q σ y ^ 2 + ‖dq σ y‖ ^ 2 else 0) < ⊤) →
    (∀ᵐ z : ℝ × Space, q z.1 (flipPoint z.2) = q z.1 z.2) →
    ∀ ξ : ℤ × ℤ, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ h : ℝ, 0 < h →
      HasWeakDerivOn (planeScalar ξ q r) (planeScalarHeight ξ dq r) (-h) h

def patchTrace (ξ : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (ρ₁ ρ₂ h : ℝ) (φ : ℝ × ℝ → ℂ) : ℂ :=
  ∫ r in ρ₁..ρ₂, upperTrace (planeVel ξ v 2 r) (planeVelHeight ξ G 2 r) h * φ (r, 0) * (r : ℂ)

def PatchTraceBoundHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (ρ₁ ρ₂ h : ℝ) (b : ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℂ) (K : NNReal),
      0 < ρ₁ → ρ₁ < ρ₂ → 0 < h → Measurable b → (∃ b₀ > 0, ∀ p, b₀ ≤ b p) → (∃ b₁, ∀ p, b p ≤ b₁) →
      LipschitzWith K φ → (∀ z, φ (ρ₁, z) = 0 ∧ φ (ρ₂, z) = 0) → (∀ r, φ (r, h) = 0) →
      ‖patchTrace ξ v G ρ₁ ρ₂ h φ‖ ^ 2 ≤
        (∫ p in patch ρ₁ ρ₂ h, b p * cnormSq (modeVel (flipLabel ξ) v 0 (planePoint p)) * p.1)
          * ∫ p in patch ρ₁ ρ₂ h, patchGradSq ξ.2 φ p / b p * p.1

def PatchCreditHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (ρ₁ ρ₂ h : ℝ) (b : ℝ × ℝ → ℝ) {N : ℕ} (φ : Fin N → ℝ × ℝ → ℝ) (K : NNReal)
      (Gp : Matrix (Fin N) (Fin N) ℝ),
      0 < ρ₁ → ρ₁ < ρ₂ → 0 < h → Measurable b → (∃ b₀ > 0, ∀ p, b₀ ≤ b p) → (∃ b₁, ∀ p, b p ≤ b₁) →
      (∀ i, LipschitzWith K (φ i)) → (∀ i z, φ i (ρ₁, z) = 0 ∧ φ i (ρ₂, z) = 0) → (∀ i r, φ i (r, h) = 0) →
      Gp.PosDef →
      (∀ c : Fin N → ℂ, ∫ p in patch ρ₁ ρ₂ h,
          patchGradSq ξ.2 (fun p => ∑ i, (starRingEnd ℂ) (c i) * (φ i p : ℂ)) p / b p * p.1
        ≤ Coupling.realQuadForm Gp c) →
      Coupling.realQuadForm Gp⁻¹ (fun i => patchTrace ξ v G ρ₁ ρ₂ h (fun p => (φ i p : ℂ)))
        ≤ ∫ p in patch ρ₁ ρ₂ h, b p * cnormSq (modeVel (flipLabel ξ) v 0 (planePoint p)) * p.1

def PairingModeIdentityHolds : Prop :=
  ∀ (A B : ℝ → Space → (Space →L[ℝ] Space)),
    AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume →
    AEStronglyMeasurable (fun z : ℝ × Space => B z.1 z.2) volume →
    IsTimePeriodic A → IsTimePeriodic B →
    periodLIntegral (fun σ y => matSq (A σ y)) < ⊤ → periodLIntegral (fun σ y => matSq (B σ y)) < ⊤ →
    Summable (fun ξ : ℤ × ℤ => ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdotMat (modeGrad ξ A σ y) (modeGrad ξ B σ y)).re) ∧
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (A σ y) (B σ y)
      = ∑' ξ : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdotMat (modeGrad ξ A σ y) (modeGrad ξ B σ y)).re

def PlaneSegment.velocityData (S : PlaneSegment) (ξ : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (a : Fin 3) (j : Fin S.testCount) : ℂ :=
  CellCert.CellFormula.heightStripMoment 0 S.height S.lower S.upper (fun _ => 1)
    (fun p => planeVel ξ v a p.1 p.2) (fun p => planeVelHeight ξ G a p.1 p.2) (S.test j)

structure PatchEntry where
  label : ℤ × ℤ
  inner : ℝ
  outer : ℝ
  height : ℝ
  charge : ℝ × ℝ → ℝ
  chargeLower : ℝ
  chargeUpper : ℝ
  testCount : ℕ
  test : Fin testCount → ℝ × ℝ → ℝ
  testSlope : NNReal
  testForm : Matrix (Fin testCount) (Fin testCount) ℝ
  segmentCount : ℕ
  segment : Fin segmentCount → PlaneSegment
  dataCount : ℕ
  dataOf : Fin dataCount → (Σ s : Fin segmentCount, Fin (segment s).testCount)
  traceMap : Matrix (Fin testCount) (Fin dataCount) ℝ
  factorRows : ℕ
  factor : Matrix (Fin factorRows) (Fin testCount) ℝ
  factorSlack : ℝ
  credit : Matrix (Fin dataCount) (Fin dataCount) ℂ

namespace PatchEntry

variable (R : PatchEntry)

def data (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) : Fin R.dataCount → ℂ :=
  fun d => (R.segment (R.dataOf d).1).velocityData R.label v G 2 (R.dataOf d).2

def testCombination (c : Fin R.testCount → ℂ) : ℝ × ℝ → ℂ :=
  fun p => ∑ i, (starRingEnd ℂ) (c i) * (R.test i p : ℂ)

end PatchEntry

structure IsPatchEntry (R : PatchEntry) : Prop where
  inner_pos : 0 < R.inner
  inner_lt_outer : R.inner < R.outer
  height_pos : 0 < R.height
  charge_measurable : Measurable R.charge
  charge_lower_pos : 0 < R.chargeLower
  charge_between : ∀ p, R.chargeLower ≤ R.charge p ∧ R.charge p ≤ R.chargeUpper
  test_slope_bound : ∀ i, LipschitzWith R.testSlope (R.test i)
  test_sides : ∀ i z, R.test i (R.inner, z) = 0 ∧ R.test i (R.outer, z) = 0
  test_top : ∀ i r, R.test i (r, R.height) = 0
  segments : ∀ s, IsPlaneSegment (R.segment s)
  segments_cover : ∀ r, R.inner ≤ r → r ≤ R.outer →
    ∃ s, (R.segment s).lower ≤ r ∧ r ≤ (R.segment s).upper
  segments_disjoint : ∀ s s', s ≠ s' → (R.segment s).upper ≤ (R.segment s').lower ∨
    (R.segment s').upper ≤ (R.segment s).lower
  segments_inside : ∀ s, R.inner ≤ (R.segment s).lower ∧ (R.segment s).upper ≤ R.outer
  trace_expansion : ∀ i s r, (R.segment s).lower ≤ r → r ≤ (R.segment s).upper →
    r * R.test i (r, 0) = ∑ d, (if (R.dataOf d).1 = s then R.traceMap i d * (R.segment (R.dataOf d).1).test (R.dataOf d).2 r else 0)
  form_posDef : R.testForm.PosDef
  form_bound : ∀ c : Fin R.testCount → ℂ,
    ∫ p in patch R.inner R.outer R.height, patchGradSq R.label.2 (R.testCombination c) p / R.charge p * p.1
      ≤ Coupling.realQuadForm R.testForm c
  slack_nonneg : 0 ≤ R.factorSlack
  factor_bound : ((1 + R.factorSlack) • (1 : Matrix (Fin R.factorRows) (Fin R.factorRows) ℝ)
    - R.factor * R.testForm * R.factorᵀ).PosSemidef
  credit_le : ∀ g : Fin R.dataCount → ℂ, Coupling.quadForm R.credit g
    ≤ Coupling.realQuadForm ((R.factor * R.traceMap)ᵀ * (R.factor * R.traceMap)) g / (1 + R.factorSlack)

structure SourceEntry where
  groupCount : ℕ
  share : Fin groupCount → ℝ
  portDim : ℕ
  sourceDim : ℕ
  port : Fin groupCount → Matrix (Fin sourceDim) (Fin portDim) ℂ

structure IsSourceEntry (S : SourceEntry) : Prop where
  share_pos : ∀ j, 0 < S.share j
  share_sum_le : ∑ j, S.share j ≤ 1
  port_sum : ∑ j, S.port j = 0

structure ClosedPlaneEntry where
  pairCount : ℕ
  partner : Fin pairCount → Fin pairCount
  dataDim : ℕ
  sign : Fin dataDim → ℝ
  weight : Fin pairCount → Matrix (Fin dataDim) (Fin dataDim) ℂ

structure IsClosedPlaneEntry (Q : ClosedPlaneEntry) : Prop where
  partner_involutive : ∀ i, Q.partner (Q.partner i) = i
  sign_sq : ∀ a, Q.sign a ^ 2 = 1
  weight_partner : ∀ i, Q.weight (Q.partner i) = -(Coupling.signDiag Q.sign * Q.weight i * Coupling.signDiag Q.sign)

structure CouplingEntry where
  patchCount : ℕ
  patches : Fin patchCount → PatchEntry
  sourceCount : ℕ
  sources : Fin sourceCount → SourceEntry
  crossCount : ℕ
  crosses : Fin crossCount → CrossWaveEntry
  closedPlanes : ClosedPlaneEntry
  pinWeight : ℝ

structure IsCouplingEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CouplingEntry) : Prop where
  mode_class : IsModeClass D.cert.symmetries D.azimuthOrder
  model_flip : IsFlipInvariantModel D.given D.givenHess
  pieces_flip : ∀ q ∈ D.cert.params, IsFlipCompatible (D.pieces q) (D.bounds q) D.cert.weightFn
  model_harmonics : IsHarmonicExpansion D.givenLabels D.given D.givenHess
  model_state : ∃ D₀ : ℝ, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess D₀
  bounds_measurable : ∀ q ∈ D.cert.params, HasMeasurableBoundData (D.pieces q) (D.bounds q)
  patches : ∀ i, IsPatchEntry (R.patches i)
  sources : ∀ i, IsSourceEntry (R.sources i)
  crosses : ∀ i, IsCrossWaveEntry (R.crosses i) ∧ (R.crosses i).azimuthOrder = D.azimuthOrder
  closed_planes : IsClosedPlaneEntry R.closedPlanes
  pinWeight_pos : 0 < R.pinWeight

end Bridge

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.Bridge

section

open scoped ComplexOrder

/-- The form `stretchBilin gW hW a g a' g'` is additive in the pair `(a, g)`: with the other
arguments fixed, its value at `(a + b, g + f)` is the sum of those at `(a, g)` and `(b, f)`. -/
theorem tfBilin_add_left (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ)
    (a b : Fin 3 → ℂ) (g f : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    stretchBilin gW hW (a + b) (g + f) a' g'
      = stretchBilin gW hW a g a' g' + stretchBilin gW hW b f a' g' := by
  simp only [stretchBilin, Pi.add_apply, curlOfGrad_add, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The form `stretchBilin gW hW a g a' g'` is homogeneous in the pair `(a', g')`: for every
complex `c`, `stretchBilin gW hW a g (c • a') (c • g') = c * stretchBilin gW hW a g a' g'`. -/
theorem tfBilin_smul_right (c : ℂ) (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ)
    (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    stretchBilin gW hW a g (c • a') (c • g') = c * stretchBilin gW hW a g a' g' := by
  simp only [stretchBilin, Pi.smul_apply, smul_eq_mul, curlOfGrad_smul, div_eq_mul_inv, mul_add, add_mul,
    mul_neg, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_comm, mul_assoc, mul_left_comm]

/-- The form `stretchBilin gW hW a g a' g'` is additive in the pair `(a', g')`: with the other
arguments fixed, its value at `(a' + b', g' + f')` is the sum of those at `(a', g')` and
`(b', f')`. -/
theorem tfBilin_add_right (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ)
    (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' b' : Fin 3 → ℂ) (g' f' : Fin 3 × Fin 3 → ℂ) :
    stretchBilin gW hW a g (a' + b') (g' + f')
      = stretchBilin gW hW a g a' g' + stretchBilin gW hW a g b' f' := by
  simp only [stretchBilin, Pi.add_apply, curlOfGrad_add, mul_add, Finset.sum_add_distrib]
  ring

/-- The form `stretchBilin gW hW a g a' g'` is additive in the pair `(gW, hW)`: with the other
arguments fixed, its value at `(gW + gW', hW + hW')` is the sum of those at `(gW, hW)` and
`(gW', hW')`. -/
theorem tfBilin_add_model (gW gW' : Fin 3 × Fin 3 → ℂ) (hW hW' : Fin 3 × Fin 3 × Fin 3 → ℂ)
    (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    stretchBilin (gW + gW') (hW + hW') a g a' g'
      = stretchBilin gW hW a g a' g' + stretchBilin gW' hW' a g a' g' := by
  simp only [stretchBilin, Pi.add_apply, tfCurlGrad_add, add_div, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The form `stretchBilin gW hW a g a' g'` is homogeneous in the pair `(gW, hW)`: for every
complex `c`, `stretchBilin (c • gW) (c • hW) a g a' g' = c * stretchBilin gW hW a g a' g'`. -/
theorem tfBilin_smul_model (c : ℂ) (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ)
    (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    stretchBilin (c • gW) (c • hW) a g a' g' = c * stretchBilin gW hW a g a' g' := by
  simp only [stretchBilin, Pi.smul_apply, smul_eq_mul, tfCurlGrad_smul, div_eq_mul_inv, mul_add, add_mul,
    mul_neg, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_comm, mul_assoc, mul_left_comm]

/-- The form `stretchBilin gW hW a g a' g'` is homogeneous in the pair `(a, g)`: for every
complex `c`, `stretchBilin gW hW (c • a) (c • g) a' g' = c * stretchBilin gW hW a g a' g'`. -/
theorem tfBilin_smul_left (c : ℂ) (gW : Fin 3 × Fin 3 → ℂ) (hW : Fin 3 × Fin 3 × Fin 3 → ℂ)
    (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    stretchBilin gW hW (c • a) (c • g) a' g' = c * stretchBilin gW hW a g a' g' := by
  simp only [stretchBilin, Pi.smul_apply, smul_eq_mul, curlOfGrad_smul, div_eq_mul_inv, mul_add, add_mul,
    mul_neg, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_comm, mul_assoc, mul_left_comm]

end

end Breakdown.CertCell.Bridge
