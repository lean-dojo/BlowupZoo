/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuWave
public import PDE.Analysis.Complex.Exponential
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The given field in the rotating frame is the finite sum of its harmonics

The model stage compares the given field, at each time and angle, with a sum over its harmonics. The
main result is `Breakdown.CertCell.Assembly.Internal.givenExpansion`: for a field with a harmonic
expansion over `S` and a weak second derivative, the frame gradient is
`∑ β ∈ S, phase β τ φ * modeGrad β`, and likewise the frame second derivative almost everywhere on a
cell. It is a field of `Breakdown.CertCell.Assembly.Internal.frameFacts`, and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` uses the lemma
`Breakdown.CertCell.Assembly.Internal.rect_ac_halfPlane`.

## Motivation

The model stage and the treatment of the exterior compare the given field, at each time and
angle, with a sum over its harmonics. This module proves that the frame matrices of the
gradient and of the second derivative of the given field are these finite sums. It serves
the cell layer (question `unforced`), in the potential stage of the assembly.

## The idea

The given field has a harmonic expansion over a finite set `S` of harmonics
(`IsHarmonicExpansion`) and a bounded weak second derivative. The frame gradient at a point,
a time and an angle is a real number; the expansion gives it as the sum over `S` of the
phase times the mode of the gradient at time zero, which is real because `S` is closed
under `β ↦ -β` and the modes at `-β` are the conjugates of the modes at `β`. For the second
derivative the same holds at almost every point of a cell. To pass from almost every point
of the half plane to almost every point of a cell, the module shows that the measure on the
rectangle of a valid box is absolutely continuous with respect to the measure on the half
plane.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.givenExpansion`: the proposition
  `GivenExpansionStatement`: for a field with a harmonic expansion over `S` and a weak second
  derivative, the frame gradient equals `∑ β ∈ S, phase β τ φ * modeGrad β` at every point,
  time and angle, and on every valid box the frame second derivative equals
  `∑ β ∈ S, phase β τ φ * modeSecondDeriv β` at almost every point of the rectangle.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.rect_ac_halfPlane`: for a valid box, the
  measure restricted to its rectangle is absolutely continuous with respect to the measure
  restricted to `halfPlane`.

The 3 private declarations are conjugation rules for phases and modes and the sign of the
bound.

## Relations

The proposition is stated in `NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame`;
the module also imports `NavierStokes.Unforced.Cert.CoerciveSmoothMuWave`. The theorem is a
field of `Breakdown.CertCell.Assembly.Internal.frameFacts`. The lemma `rect_ac_halfPlane` is
used by `NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsSection`, and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretchPointwise` imports the module.

The module uses the shared lemmas `PDE.Analysis.ae_fst_ne_zero` and `PDE.Analysis.ae_snd_ne_zero` of
`PDE.Analysis.MeasureTheory.AlmostEverywhere`.

## What stays open

Nothing: the statement is proved for every field with a finite harmonic expansion and a weak
second derivative. That the given field of a cell system is such a field is a hypothesis
elsewhere.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal Coercive.RotationInternal


/-- For a valid box, the measure restricted to its rectangle is absolutely continuous with respect
to the measure restricted to `halfPlane`. -/
theorem rect_ac_halfPlane (K : CellBox) (hK : IsCellBox K) :
    volume.restrict K.rect ≪ volume.restrict halfPlane := by
  refine Measure.absolutelyContinuous_of_le (Measure.restrict_mono_ae ?_)
  filter_upwards [ae_fst_ne_zero, ae_snd_ne_zero] with p h1 h2 hp
  obtain ⟨⟨hr1, _⟩, hz1, _⟩ := hp
  exact ⟨lt_of_le_of_ne (hK.r_order.1.trans hr1) (Ne.symm h1), lt_of_le_of_ne (hK.z_order.1.trans hz1) (Ne.symm h2)⟩

theorem phase_neg_conj (β : ℤ × ℤ) (τ φ : ℝ) : phase (-β) τ φ = (starRingEnd ℂ) (phase β τ φ) := by
  simp only [phase, waveArg]
  exact exp_neg_index_eq_conj_exp β τ φ

/-- The proposition `GivenExpansionStatement`. For a field with a harmonic expansion over `S` and a
weak second derivative, the frame gradient equals `∑ β ∈ S, phase β τ φ * modeGrad β` at every
point, time and angle. On every valid box the frame second derivative equals
`∑ β ∈ S, phase β τ φ * modeSecondDeriv β` at almost every point of the rectangle. -/
theorem givenExpansion : GivenExpansionStatement := by
  intro S W HW B hE hW K hK
  have hB := CoerciveWeak.decay_nonneg hW
  have hgper : IsTimePeriodic (gradField W) := by
    intro σ y
    have e : W (σ + 1) = W σ := funext (hW.periodic σ)
    simp only [gradField, e]
  have hcont := continuous_gradField hW.smooth
  refine ⟨fun y τ φ a b => ?_, ?_⟩
  · have hint : ∀ τ φ : ℝ, ∀ x : Fin 3 × Fin 3, Integrable (fun θ : ℝ × ℝ =>
        axialRot (-θ.2) (gradField W (τ + θ.1) (axialRot θ.2 (axialRot φ y)) (axialRot θ.2 (unitVector x.2))) x.1)
        boxMeasure := by
      intro τ φ x
      have hc : Continuous (fun θ : ℝ × ℝ => gradField W (τ + θ.1) (axialRot θ.2 (axialRot φ y))) := by
        refine hcont.comp (f := fun θ : ℝ × ℝ => ((τ + θ.1, axialRot θ.2 (axialRot φ y)) : ℝ × Space)) ?_
        unfold axialRot
        fun_prop
      have h := integrable_shift_grad _ hc.aestronglyMeasurable B (fun θ => ?_) (0, 0) x
      · simpa only [add_zero] using h
      · refine (hW.decay _ _).2.1.trans (div_le_self hB (one_le_pow₀ ?_))
        linarith [norm_nonneg (axialRot θ.2 (axialRot φ y))]
    rw [frameGrad_expansion hE hgper y hint τ φ a b]
    refine ofReal_sum_re_eq_sum_of_conj S hE.symmetric _ fun β => ?_
    rw [map_mul, phase_neg_conj, Coercive.Internal.MuSmooth.modeGrad_neg]
  · have hae := (ae_aestronglyMeasurable_orbit (u := fun z : ℝ × Space => HW z.1 z.2)
      hW.secondDeriv_measurable)
    filter_upwards [rect_ac_halfPlane K hK hae] with p hp τ φ a b c
    have hint : ∀ τ φ : ℝ, ∀ x : Fin 3 × Fin 3 × Fin 3, Integrable (fun θ : ℝ × ℝ =>
        axialRot (-θ.2) (HW (τ + θ.1) (axialRot θ.2 (axialRot φ (planePoint p))) (axialRot θ.2 (unitVector x.2.1))
          (axialRot θ.2 (unitVector x.2.2))) x.1) boxMeasure := by
      intro τ φ x
      have h := integrable_shift_secondDeriv (fun θ : ℝ × ℝ => HW θ.1 (axialRot θ.2 (planePoint p))) hp B
        (fun θ => ?_) (τ, φ) x
      · refine h.congr (Filter.Eventually.of_forall fun θ => ?_)
        simp only [axialRot_add]
        rw [add_comm θ.1 τ]
      · refine (hW.decay _ _).2.2.trans (div_le_self hB (one_le_pow₀ ?_))
        linarith [norm_nonneg (axialRot θ.2 (planePoint p))]
    rw [frameSecondDeriv_expansion hE hW.secondDeriv_periodic (planePoint p) hint τ φ a b c]
    refine ofReal_sum_re_eq_sum_of_conj S hE.symmetric _ fun β => ?_
    rw [map_mul, phase_neg_conj, modeSecondDeriv_neg]

end Internal
end Assembly
end CertCell
end Breakdown
