/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven

/-!
# Measurability of a field along the circles about the axis

A field that is only measurable on time and space is still measurable on almost every circle about
the axis. `Breakdown.CertCell.Assembly.Internal.gradSection` proves it for a measurable matrix field
`F` and a valid box: the frame entries of `F` are measurable in time and angle at almost every point
of the rectangle, and the modes `labelGrad m ι F` are measurable on it.
`Breakdown.CertCell.Assembly.Internal.secondDerivSection` is the same for a field of second
derivatives. `NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFacts` uses both.

## Motivation

The model stage integrates a field over time and angle at a fixed point of the half plane.
For a field that is only measurable on time and space, this needs that the restriction to
almost every circle is measurable, and that the modes are measurable functions on a cell.
This module proves both, for gradients and for second derivatives. It serves the cell layer
(question `unforced`), in the potential stage of the assembly.

## The idea

The map from a point of the half plane, a time and an angle to the time and the rotated
point pulls null sets of time and space back to null sets. So a measurable function on time
and space, composed with this map, is measurable in the three variables jointly. Its
sections at almost every point of the half plane are then measurable in time and angle. A
mode is an integral over time and angle of the field times a phase, and such an integral
depends measurably on the point. The statements on a cell follow because the measure on a
rectangle is absolutely continuous with respect to the measure on the half plane.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.gradSection`: the proposition
  `GradSectionStatement`: for a measurable matrix field `F` and a valid box, at almost every
  point of the rectangle the frame entries of `F` are measurable in time and angle, and every
  entry of every mode `labelGrad m ι F` is measurable on the rectangle.
* **all** `Breakdown.CertCell.Assembly.Internal.secondDerivSection`: the proposition
  `SecondDerivSectionStatement`: the same for a measurable field of second derivatives, its
  frame arrays and its modes `labelHess m ι H`.

The 2 private declarations are the section lemma and the measurability of a mean.

## Relations

The propositions are stated in `NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame`.
The module uses `Breakdown.CertCell.Assembly.Internal.rect_ac_halfPlane` of
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven`. The two theorems are
fields of `Breakdown.CertCell.Assembly.Internal.frameFacts`.

## What stays open

Nothing: the statements hold for every measurable field.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal Coercive.RotationInternal

private theorem fiber_section {E : Type*} [NormedAddCommGroup E] {u : ℝ × Space → E}
    (hu : AEStronglyMeasurable u volume) {Φ : ℝ × E → ℝ} (hΦ : Continuous Φ) {K : CellBox} (hK : IsCellBox K) :
    ∀ᵐ p ∂(volume.restrict K.rect),
      AEStronglyMeasurable (fun z : ℝ × ℝ => Φ (z.2, u (z.1, axialRot z.2 (planePoint p)))) boxMeasure := by
  filter_upwards [(rect_ac_halfPlane K hK).ae_le (ae_aestronglyMeasurable_orbit hu)] with p hp
  have h := hΦ.comp_aestronglyMeasurable (continuous_snd.aestronglyMeasurable.prodMk hp)
  exact h.mono_ac boxMeasure_ac

private theorem mean_section {E : Type*} [NormedAddCommGroup E] {u : ℝ × Space → E}
    (hu : AEStronglyMeasurable u volume) {Φ : ℝ × E → ℝ} (hΦ : Continuous Φ) {K : CellBox} (hK : IsCellBox K)
    (β : ℤ × ℤ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      expFactor β τ φ * ((Φ (φ, u (τ, axialRot φ (planePoint p))) : ℝ) : ℂ)) (volume.restrict K.rect) := by
  have hac : (volume.restrict K.rect).prod boxMeasure
      ≪ (volume.restrict halfPlane).prod (volume : Measure (ℝ × ℝ)) :=
    Measure.AbsolutelyContinuous.prod (rect_ac_halfPlane K hK) boxMeasure_ac
  have hq := quasiMeasurePreserving_orbitPair.mono_left hac
  have hU : AEStronglyMeasurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => u (w.2.1, axialRot w.2.2 (planePoint w.1)))
      ((volume.restrict K.rect).prod boxMeasure) := hu.comp_quasiMeasurePreserving hq
  have hΦ' : Continuous (fun x : (ℝ × ℝ) × E => Φ (x.1.2, x.2)) :=
    hΦ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hE : Continuous (fun x : (ℝ × ℝ) × E => expFactor β x.1.1 x.1.2) := by
    unfold expFactor
    fun_prop
  have hc : Continuous (fun x : (ℝ × ℝ) × E => expFactor β x.1.1 x.1.2 * ((Φ (x.1.2, x.2) : ℝ) : ℂ)) :=
    hE.mul (Complex.continuous_ofReal.comp hΦ')
  have hsnd : AEStronglyMeasurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2) ((volume.restrict K.rect).prod boxMeasure) :=
    continuous_snd.aestronglyMeasurable
  have hpair := hsnd.prodMk hU
  have hf := hc.comp_aestronglyMeasurable hpair
  have hf' := hf.comp_measurePreserving (measurePreserving_prodAssoc (volume.restrict K.rect)
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))))
  have hh := hf'.integral_prod_right'.integral_prod_right'
  have e1 : (0 : ℝ) ≤ 1 := zero_le_one
  have e2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine hh.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [intervalIntegral.integral_of_le e1, intervalIntegral.integral_of_le e2, Function.comp_apply]
  rfl

/-- The proposition `GradSectionStatement`. For a measurable matrix field `F` and a valid box, at
almost every point of the rectangle the frame entries of `F` are measurable in time and angle. Every
entry of every mode `labelGrad m ι F` is measurable on the rectangle. -/
theorem gradSection : GradSectionStatement := by
  intro F hF K hK
  refine ⟨?_, fun m ι ab => ?_⟩
  · have hall : ∀ a b : Fin 3, ∀ᵐ p ∂(volume.restrict K.rect),
        AEStronglyMeasurable (fun z : ℝ × ℝ => fibGrad F (planePoint p) z.1 z.2 a b) boxMeasure := by
      intro a b
      have hc : Continuous (fun x : ℝ × (Space →L[ℝ] Space) => axialRot (-x.1) (x.2 (axialRot x.1 (unitVector b))) a) := by
        unfold axialRot
        fun_prop
      exact fiber_section hF hc hK
    simp only [ae_all_iff] at hall ⊢
    exact hall
  · have hc : Continuous (fun x : ℝ × (Space →L[ℝ] Space) =>
        axialRot (-x.1) (x.2 (axialRot x.1 (unitVector ab.2))) ab.1) := by
      unfold axialRot
      fun_prop
    have h := (mean_section hF hc hK (labelHarmonic m ι)).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [labelGrad]
    rw [show ab = (ab.1, ab.2) from rfl, modeGrad_zero_eq]
    rfl

/-- The proposition `SecondDerivSectionStatement`. For a measurable field `H` of second derivatives
and a valid box, at almost every point of the rectangle the entries of the frame array of `H` are
measurable in time and angle. Every entry of every mode `labelHess m ι H` is measurable on the
rectangle. -/
theorem secondDerivSection : SecondDerivSectionStatement := by
  intro H hH K hK
  refine ⟨?_, fun m ι abc => ?_⟩
  · have hall : ∀ a b c : Fin 3, ∀ᵐ p ∂(volume.restrict K.rect),
        AEStronglyMeasurable (fun z : ℝ × ℝ => frameSecondDeriv H (planePoint p) z.1 z.2 a b c) boxMeasure := by
      intro a b c
      have hc : Continuous (fun x : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
          axialRot (-x.1) (x.2 (axialRot x.1 (unitVector b)) (axialRot x.1 (unitVector c))) a) := by
        unfold axialRot
        fun_prop
      exact fiber_section hH hc hK
    simp only [ae_all_iff] at hall ⊢
    exact hall
  · have hc : Continuous (fun x : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
        axialRot (-x.1) (x.2 (axialRot x.1 (unitVector abc.2.1)) (axialRot x.1 (unitVector abc.2.2))) abc.1) := by
      unfold axialRot
      fun_prop
    have h := (mean_section hH hc hK (labelHarmonic m ι)).const_mul (1 / (2 * Real.pi) : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [labelHess]
    rw [show abc = (abc.1, abc.2.1, abc.2.2) from rfl, modeSecondDeriv_zero_eq]
    rfl

end Internal

end Assembly

end CertCell

end Breakdown
