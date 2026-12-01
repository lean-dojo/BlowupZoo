/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowOrbit
public import NavierStokes.Unforced.CertCell.CellCalculusStatements
public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
public import NavierStokes.Unforced.CertCell.ModeShiftRotate
public import NavierStokes.Unforced.CertCell.ModeShiftRotateTensor
public import NavierStokes.Unforced.CertCell.MeanStretchTorus
public import NavierStokes.Unforced.Cert.CoerciveCurlEnergy
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The modes of the given profile vanish outside its harmonics

The row identity keeps only the finitely many labels of the given profile, so all its other modes
must vanish. The main result is
`Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_given_off_label`: if `W` has a harmonic
expansion over `S` and the harmonic of a label `α` is not in `S`, the modes `α` of `W` and of its
vorticity vanish at every point of the half plane. `Breakdown.CertCell.Assembly.rowIdentity_entry`
of `NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` uses it to restrict the couplings of a
row to the labels of the given profile.

## Motivation

The row identity sums the couplings of a row over the harmonics of the given profile. To
restrict the sum to the finitely many labels of the profile, one needs that all other modes
of the profile and of its vorticity are zero. This module proves it. It serves the cell
calculus of the chain from a cell system (question `unforced`): the row identity of the row
moment expansion.

## The idea

Let `X` be continuous and periodic in time with `X = ∑_{β ∈ S} Re(mode_β X)` for a finite
symmetric set `S` of harmonics. In the rotating frame at a point `y`,
`rot_{-φ} X(τ, rot_φ y) = ∑_{β ∈ S} Re(e^{i(2π β₁ τ + β₂ φ)} mode_β X(0, y))`. The mode `ξ`
is the mean of this function against `e^{-i(2π ξ₁ τ + ξ₂ φ)}`. Each term gives the two
exponentials of `ξ - β` and `ξ + β`, whose integrals over a period in time and angle vanish
when `ξ ∉ S`. The vorticity of a profile with a harmonic expansion has an expansion over the
same set, so the statement holds for it as well.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_given_off_label`: for a
  profile `W` with `IsWeakSecondDerivState` and a harmonic expansion over `S`, and a label
  `α` whose harmonic is not in `S`, the modes `α` of `W` and of its vorticity vanish at every
  point of the half plane.
* **lemma**
  `Breakdown.CertCell.Assembly.Internal.RowIdentity.OffSupport.modeVel_eq_zero_off_support`:
  for a continuous, time periodic field with an expansion over a symmetric finite set `S`,
  the mode `ξ ∉ S` vanishes at time zero at every point.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.OffSupport.rotated_expansion`:
  the expansion of such a field in the rotating frame, written above.
* **lemma**
  `Breakdown.CertCell.Assembly.Internal.RowIdentity.OffSupport.iter_expFactor_eq_zero`,
  `Breakdown.CertCell.Assembly.Internal.RowIdentity.OffSupport.iter_sum_eq_zero`: the
  integral over a period in time and angle of the exponential of a nonzero harmonic is zero,
  and so is the integral of a finite combination of such exponentials.
* **lemma**
  `Breakdown.CertCell.Assembly.Internal.RowIdentity.OffSupport.expFactor_mul_re_phase`:
  `e_ξ · Re(phase_β c) = ½ c e_{ξ-β} + ½ conj(c) e_{ξ+β}`.

And 13 further lemmas: integrals of single exponentials, the measure of the box of time and
angle, continuity along orbits, continuity and periodicity of the vorticity, and the curl in
coordinates.

## Relations

The module uses the behaviour of modes under shifts and rotations from
`NavierStokes.Unforced.CertCell.ModeShiftRotate` and
`NavierStokes.Unforced.CertCell.ModeShiftRotateTensor`, and the phases of
`NavierStokes.Unforced.CertCell.MeanStretchTorus`.
`Breakdown.CertCell.Assembly.rowIdentity_entry` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` uses `labelVel_given_off_label`.

The module uses the shared lemma `Breakdown.CertCell.CellCalculus.vorticity_span` of
`NavierStokes.Unforced.CertCell.StretchMeanIntegral`.

## What stays open

The finite harmonic expansion of the given profile (`IsHarmonicExpansion`) is a hypothesis; a
cell system supplies it through its conditions on the given shape.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.Assembly.Internal.RowIdentity

open Breakdown Breakdown.CertCell CellCalculus CellCert CellCert.CellAnalysis

namespace OffSupport

open _root_.Breakdown.Coercive.Internal.ModeRotation (expFactor boxMeasure iter_eq_prod
  continuous_expFactor)
open _root_.Breakdown.CertCell.Bridge.Internal.MeanStretch (phase expFactor_mul_phase expFactor_mul_expFactor
  expFactor_eq)

theorem expFactor_split (η : ℤ × ℤ) (τ φ : ℝ) :
    expFactor η τ φ = Complex.exp (-(((2 * Real.pi * η.1 * τ : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((η.2 * φ : ℝ) : ℂ) * Complex.I)) := by
  unfold expFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem iter_expFactor_eq_zero {η : ℤ × ℤ} (hη : η ≠ 0) :
    ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), expFactor η τ φ = 0 := by
  simp_rw [expFactor_split, intervalIntegral.integral_const_mul]
  by_cases h2 : η.2 = 0
  · have h1 : η.1 ≠ 0 := fun h1 => hη (Prod.ext h1 h2)
    have e : ∀ φ : ℝ, Complex.exp (-(((η.2 * φ : ℝ) : ℂ) * Complex.I)) = 1 := fun φ => by simp [h2]
    simp_rw [e, intervalIntegral.integral_mul_const, integral_exp_neg_two_pi_mul_int h1, zero_mul]
  · simp_rw [integral_exp_neg_int_mul_I h2, mul_zero, intervalIntegral.integral_zero]

theorem iter_sum_eq_zero {κ : Type*} (s : Finset κ) (a b : κ → ℂ) (η ζ : κ → ℤ × ℤ)
    (hη : ∀ k ∈ s, η k ≠ 0) (hζ : ∀ k ∈ s, ζ k ≠ 0) :
    ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∑ k ∈ s, (a k * expFactor (η k) τ φ + b k * expFactor (ζ k) τ φ) = 0 := by
  have hc : ∀ (c : ℂ) (θ : ℤ × ℤ), Integrable (fun p : ℝ × ℝ => c * expFactor θ p.1 p.2) boxMeasure :=
    fun c θ => Coercive.Internal.ModeRotation.integrable_box_of_continuous (continuous_const.mul (continuous_expFactor θ))
  have hz : ∀ (c : ℂ) (θ : ℤ × ℤ), θ ≠ 0 → ∫ p, c * expFactor θ p.1 p.2 ∂boxMeasure = 0 := by
    intro c θ hθ
    rw [integral_const_mul, ← iter_eq_prod (fun τ φ => expFactor θ τ φ)
      (Coercive.Internal.ModeRotation.integrable_box_of_continuous (continuous_expFactor θ)), iter_expFactor_eq_zero hθ, mul_zero]
  have hs : ∀ k ∈ s, Integrable (fun p : ℝ × ℝ => a k * expFactor (η k) p.1 p.2 + b k * expFactor (ζ k) p.1 p.2)
      boxMeasure := fun k _ => (hc (a k) (η k)).add (hc (b k) (ζ k))
  rw [iter_eq_prod (fun τ φ => ∑ k ∈ s, (a k * expFactor (η k) τ φ + b k * expFactor (ζ k) τ φ))
    (integrable_finsetSum s hs), integral_finsetSum s hs]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [integral_add (hc (a k) (η k)) (hc (b k) (ζ k)), hz _ _ (hη k hk), hz _ _ (hζ k hk), add_zero]

theorem conj_phase (β : ℤ × ℤ) (τ φ : ℝ) : conj (phase β τ φ) = expFactor β τ φ := by
  rw [expFactor_eq, phase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `e_ξ · Re(phase_β c) = ½ c e_{ξ-β} + ½ conj(c) e_{ξ+β}`, where `e_ξ = expFactor ξ τ φ` and
`phase_β = phase β τ φ`. -/
theorem expFactor_mul_re_phase (ξ β : ℤ × ℤ) (c : ℂ) (τ φ : ℝ) :
    expFactor ξ τ φ * (((phase β τ φ * c).re : ℝ) : ℂ)
      = (1 / 2 * c) * expFactor (ξ - β) τ φ + (1 / 2 * conj c) * expFactor (ξ + β) τ φ := by
  rw [Complex.re_eq_add_conj, map_mul, conj_phase, ← expFactor_mul_phase, ← expFactor_mul_expFactor]
  ring

/-- The expansion in the rotating frame of a continuous, time periodic field `X` with
`X = ∑ β ∈ S, Re (modeVel β X)` for a finite set `S`. At every point `y`, `axialRot (-φ) (X τ
(axialRot φ y)) = ∑ β ∈ S, Re (phase β τ φ * modeVel β X 0 y)`. -/
theorem rotated_expansion {X : ℝ → Space → Space} (hXp : IsTimePeriodic X)
    (hXc : Continuous (fun z : ℝ × Space => X z.1 z.2)) {S : Finset (ℤ × ℤ)}
    (hspan : ∀ σ x i, X σ x i = ∑ β ∈ S, (modeVel β X σ x i).re) (y : Space) (τ φ : ℝ) (l : Fin 3) :
    axialRot (-φ) (X τ (axialRot φ y)) l = ∑ β ∈ S, (phase β τ φ * modeVel β X 0 y l).re := by
  have hint : IntegrableOn (fun q : ℝ × ℝ => X (0 + q.1) (axialRot q.2 y))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    (continuous_orbit hXc 0 y).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmode : ∀ β : ℤ × ℤ, ∀ i, modeVel β X τ (axialRot φ y) i
      = phase β τ φ * ∑ j : Fin 3, ((axialRot φ (unitVector j) i : ℝ) : ℂ) * modeVel β X 0 y j := by
    intro β i
    have h := congrFun (Bridge.modeShiftRotate X hXp β 0 τ φ y hint) i
    rw [zero_add] at h
    exact h
  have hXu : X τ (axialRot φ y)
      = axialRot φ (∑ k : Fin 3, (∑ β ∈ S, (phase β τ φ * modeVel β X 0 y k).re) • unitVector k) := by
    ext i
    rw [hspan, axialRot_apply]
    simp_rw [hmode, sum_unit_apply, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]
  rw [hXu, Coercive.rot_inv
    _root_.Breakdown.Coercive.axialRotationHolds_proof, sum_unit_apply]

/-- For a continuous, time periodic field with an expansion over a symmetric finite set `S`, the
mode `ξ ∉ S` vanishes at time zero at every point. The expansion of the field `X` is
`X = ∑ β ∈ S, Re (modeVel β X)`, and `S` contains `-β` with each `β`. -/
theorem modeVel_eq_zero_off_support {X : ℝ → Space → Space} (hXp : IsTimePeriodic X)
    (hXc : Continuous (fun z : ℝ × Space => X z.1 z.2)) {S : Finset (ℤ × ℤ)} (hsym : ∀ β ∈ S, -β ∈ S)
    (hspan : ∀ σ x i, X σ x i = ∑ β ∈ S, (modeVel β X σ x i).re) {ξ : ℤ × ℤ} (hξ : ξ ∉ S) (y : Space) :
    modeVel ξ X 0 y = 0 := by
  funext l
  have h1 : ∀ β ∈ S, ξ - β ≠ 0 := fun β hβ h => hξ (sub_eq_zero.1 h ▸ hβ)
  have h2 : ∀ β ∈ S, ξ + β ≠ 0 := fun β hβ h => hξ (eq_neg_of_add_eq_zero_left h ▸ hsym β hβ)
  have e : modeVel ξ X 0 y l = (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      expFactor ξ τ φ * ((axialRot (-φ) (X τ (axialRot φ y)) l : ℝ) : ℂ) := by
    simp only [modeVel, modeAverage, zero_add]
    rfl
  have hz := iter_sum_eq_zero S (fun β => 1 / 2 * modeVel β X 0 y l) (fun β => 1 / 2 * conj (modeVel β X 0 y l))
    (fun β => ξ - β) (fun β => ξ + β) h1 h2
  rw [e, Pi.zero_apply]
  simp_rw [rotated_expansion hXp hXc hspan y, Complex.ofReal_sum, Finset.mul_sum, expFactor_mul_re_phase]
  rw [hz, mul_zero]

end OffSupport

/-- A profile and its vorticity have no modes at labels whose harmonic is outside the expansion.
Here `W` has `IsWeakSecondDerivState` and a harmonic expansion over `S`, and if
`labelHarmonic m α ∉ S` then `labelVel m α W p = 0` and `labelVel m α (vorticityOf W) p = 0` at
every `p`. The proof is `OffSupport.modeVel_eq_zero_off_support` applied to `W` and to its
vorticity, which has an expansion over the same set by `vorticity_span`. -/
theorem labelVel_given_off_label {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {B : ℝ} (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) {S : Finset (ℤ × ℤ)}
    (hS : Bridge.IsHarmonicExpansion S W HW) (m : ℕ) {α : ℤ × ℤ} (hα : labelHarmonic m α ∉ S) (p : ℝ × ℝ) :
    labelVel m α W p = 0 ∧ labelVel m α (vorticityOf W) p = 0 :=
  ⟨OffSupport.modeVel_eq_zero_off_support hW.periodic hW.smooth.continuous hS.symmetric hS.field_span hα
      (planePoint p),
    OffSupport.modeVel_eq_zero_off_support (CellCalculus.periodic_vorticity hW.periodic)
      (CellCalculus.continuous_vorticity hW.smooth) hS.symmetric (CellCalculus.vorticity_span hW hS) hα
      (planePoint p)⟩

end Breakdown.CertCell.Assembly.Internal.RowIdentity
