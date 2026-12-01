/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstancePairStatements
public import NavierStokes.Unforced.CertCell.ModeShiftRotateTensor
public import NavierStokes.Unforced.CertCell.HalfPlaneReduction
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveBordered
public import NavierStokes.Unforced.Cert.CoerciveGain
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# The modes of the gradient of an actuator vanish off the labels of the actuator

An actuator of the prescribed shape has modes only for the harmonics of finitely many labels, and so
has its gradient. This is `Breakdown.CertCell.InstancePair.actuatorGradientModes`: for `m > 0`,
`ActuatorShapeFacts m S b` and a harmonic `ξ` that is not, up to sign, `labelHarmonic m ι` for an
`ι` in `S`, `modeGrad ξ (gradField b) 0 (planePoint p) = 0` for almost every `p` in `halfPlane`.
`NavierStokes.Unforced.CertCell.InstancePairSurrogateClosed` uses it, so that the pairing with the
gradient of an actuator is a finite sum over labels.

## Motivation

An actuator of the prescribed shape has modes only for the harmonics of finitely many
labels. Does its gradient have modes only for the same harmonics? The module proves the
proposition `ActuatorGradientModes`. It serves the pair surrogate of the cell layer
(question `unforced`): the pairing of a perturbation with the gradient of an actuator is
then a finite sum over labels.

## The idea

Taking a mode commutes with the weak gradient: the real and the imaginary part of the mode
of the gradient are weak gradients of the real and the imaginary part of the mode of the
field. For a harmonic that is not, up to sign, the harmonic of a label, the mode of the
actuator is zero off the axis, so almost everywhere. A weak gradient of a function that is
zero almost everywhere is zero almost everywhere. Finally, a rotation about the axis
multiplies a mode by a phase and a rotation, so the set where the mode is not zero is
invariant under rotations; a null set of this kind meets the plane of the points `(r, 0, z)`
in a null set of the half plane.

## Main results

* **all** `Breakdown.CertCell.InstancePair.actuatorGradientModes`: the proposition
  `ActuatorGradientModes`. For `m > 0`, an actuator shape `ActuatorShapeFacts m S b` and a
  harmonic `ξ` with `labelHarmonic m ι ≠ ξ` and `labelHarmonic m ι ≠ -ξ` for all `ι` in `S`:
  for almost every `p` in `halfPlane` (the set `r > 0`, `z > 0`),
  `modeGrad ξ (gradField b) 0 (planePoint p) = 0`.
* **all** `Breakdown.CertCell.InstancePair.Internal.GradientModes.mode_weak_gradient`: given
  `AxialRotationHolds`, for measurable locally integrable `v` and `G` with `G σ` the weak
  gradient of `v σ` at every time, the real part and the imaginary part of
  `modeGrad ι G σ` are weak gradients of the real and the imaginary part of `modeVel ι v σ`.
* **all** `Breakdown.CertCell.InstancePair.Internal.GradientModes.rotated_zero`: for a
  periodic `G` that is integrable on the orbit of `y`, if `modeGrad ι G 0 y = 0` then
  `modeGrad ι G 0 (axialRot φ y) = 0` for every `φ`.
* **all** `Breakdown.CertCell.InstancePair.Internal.GradientModes.column_integrableOn`: for a
  measurable locally integrable `G`, the columns of `G` are integrable on the orbit of
  almost every `y`.

There are 4 further lemmas: the axis is a null set, an actuator and its gradient are locally
integrable, and a complex array with zero real and imaginary parts is zero.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveModeDerivative` (modes of weak
derivatives), `NavierStokes.Unforced.Cert.CoerciveRotation` and
`NavierStokes.Unforced.CertCell.ModeShiftRotateTensor` (modes under rotations), and
`NavierStokes.Unforced.CertCell.HalfPlaneReduction` (null sets that are invariant under
rotations). The theorem is used in
`NavierStokes.Unforced.CertCell.InstancePairSurrogateClosed`.

The module uses the shared lemma `Breakdown.weak_zero` of `NavierStokes.Unforced.Cert.CoerciveGain`.

## What stays open

Nothing: the proposition is proved for every field with `ActuatorShapeFacts`. That the
actuators of a cell system have this shape is shown elsewhere, from the shape entries.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

open Instance

namespace Internal.GradientModes

open Coercive Coercive.ModeDerivative.Internal

theorem field_locallyIntegrable {m : ℕ} {S : Finset (ℤ × ℤ)} {b : ℝ → Space → Space}
    (hb : ActuatorShapeFacts m S b) : LocallyIntegrable (fun z : ℝ × Space => b z.1 z.2) volume := by
  have hn := locallyIntegrable_of_periodic_sq (fun σ y => ‖b σ y‖)
    hb.measurable.norm (fun σ y => by simp only [hb.periodic σ y]) hb.square_finite
  exact hn.mono hb.measurable (Filter.Eventually.of_forall fun z => by simp)

theorem gradient_locallyIntegrable {m : ℕ} {S : Finset (ℤ × ℤ)} {b : ℝ → Space → Space}
    (hb : ActuatorShapeFacts m S b) :
    LocallyIntegrable (fun z : ℝ × Space => gradField b z.1 z.2) volume := by
  have hcol : ∀ i, LocallyIntegrable (fun z : ℝ × Space => ‖gradField b z.1 z.2 (unitVector i)‖) volume :=
    fun i => Cert.Internal.CoerciveBordered.column_locallyIntegrable hb.gradient_measurable
      hb.gradient_periodic hb.gradient_finite i
  have hs := locallyIntegrable_finsetSum Finset.univ fun i _ => hcol i
  refine hs.mono hb.gradient_measurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  exact opNorm_le_sum _

/-- If `AxialRotationHolds` holds, the real and imaginary parts of `modeGrad ι G σ` are weak
gradients of the real and imaginary parts of `modeVel ι v σ`. Here `v` and `G` are measurable and
locally integrable on `ℝ × ℝ³`, and `G s` is the weak gradient of `v s` at every time `s`.
`AxialRotationHolds` collects the properties of the rotation `axialRot` about the axis. -/
theorem mode_weak_gradient (hRot : AxialRotationHolds) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hvm : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume)
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume)
    (hvl : LocallyIntegrable (fun z : ℝ × Space => v z.1 z.2) volume)
    (hGl : LocallyIntegrable (fun z : ℝ × Space => G z.1 z.2) volume)
    (hw : ∀ s, IsWeakGradient (v s) (G s)) (ι : ℤ × ℤ) (σ : ℝ) :
    IsWeakGradient (fun y => reVec (modeVel ι v σ y)) (fun y => reMat (modeGrad ι G σ y)) ∧
      IsWeakGradient (fun y => imVec (modeVel ι v σ y)) (fun y => imMat (modeGrad ι G σ y)) := by
  have hav : ∀ K : Set Space, IsCompact K → Integrable (fun q : Space × (ℝ × ℝ) => velFamily v σ q.2 q.1)
      ((volume.restrict K).prod angleMeasure) := fun K hK =>
    integrable_of_rot (integrable_rotated hRot hvm hvl σ hK) (fun φ w => axialRot (-φ) w)
      (continuous_axialRot_of (Y := ℝ × Space) continuous_fst.neg continuous_snd)
      (fun _ _ => (Coercive.norm_axialRot hRot _ _).le)
  have hag : ∀ K : Set Space, IsCompact K →
      Integrable (fun q : Space × (ℝ × ℝ) => gradFamily hRot G σ q.2 q.1)
        ((volume.restrict K).prod angleMeasure) := fun K hK =>
    integrable_of_rot (integrable_rotated hRot hGm hGl σ hK) (fun φ A => rotConj hRot φ A)
      (continuous_rotConj hRot) (fun φ A => norm_rotConj_le hRot φ A)
  have hwf : ∀ᵐ p ∂angleMeasure, IsWeakGradient (velFamily v σ p) (gradFamily hRot G σ p) := by
    refine Filter.Eventually.of_forall fun p => ?_
    refine weakGradient_rotate (hw (σ + p.1)) (rotIso hRot p.2) (fun y => ?_) (fun y u => ?_)
    · simp only [velFamily, rotIso_symm_apply, rotIso_apply]
    · simp only [gradFamily, rotConj_apply, rotIso_symm_apply, rotIso_apply]
  have sv := ae_slice_integrable hav
  have sg := ae_slice_integrable hag
  constructor
  · refine isWeakGradient_congr
      (weakGradient_average (weightRe ι) (measurable_weightRe ι) (abs_weightRe_le ι) hav hag hwf) ?_ ?_
    · filter_upwards [sv] with y hy
      exact (reVec_modeAverage ι (f := fun τ φ => velFamily v σ (τ, φ) y) hy).symm
    · filter_upwards [sg] with y hy
      rw [modeGrad_eq_average hRot]
      exact (reMat_modeAverage ι (M := fun τ φ => gradFamily hRot G σ (τ, φ) y) hy).symm
  · refine isWeakGradient_congr
      (weakGradient_average (weightIm ι) (measurable_weightIm ι) (abs_weightIm_le ι) hav hag hwf) ?_ ?_
    · filter_upwards [sv] with y hy
      exact (imVec_modeAverage ι (f := fun τ φ => velFamily v σ (τ, φ) y) hy).symm
    · filter_upwards [sg] with y hy
      rw [modeGrad_eq_average hRot]
      exact (imMat_modeAverage ι (M := fun τ φ => gradFamily hRot G σ (τ, φ) y) hy).symm

/-- If `AxialRotationHolds` holds, the columns of a measurable locally integrable `G` are integrable
on the orbit of almost every `y`. That is, for every time `σ`, almost every `y` and every `j`, `(τ,
φ) ↦ G (σ + τ) (axialRot φ y) (axialRot φ (unitVector j))` is integrable on `[0, 1] × [0, 2π]`. -/
theorem column_integrableOn (hRot : AxialRotationHolds) {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume)
    (hGl : LocallyIntegrable (fun z : ℝ × Space => G z.1 z.2) volume) (σ : ℝ) :
    ∀ᵐ y : Space, ∀ j : Fin 3, IntegrableOn
      (fun p : ℝ × ℝ => G (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hF : ∀ K : Set Space, IsCompact K →
      Integrable (fun q : Space × (ℝ × ℝ) => G (σ + q.2.1) (axialRot q.2.2 q.1))
        ((volume.restrict K).prod angleMeasure) := fun K hK => integrable_rotated hRot hGm hGl σ hK
  have hs := ae_slice_integrable (F := fun p y => G (σ + p.1) (axialRot p.2 y)) hF
  filter_upwards [hs] with y hy j
  have hc : Continuous (fun x : (ℝ × ℝ) × (Space →L[ℝ] Space) => x.2 (axialRot x.1.2 (unitVector j))) :=
    continuous_snd.clm_apply (continuous_axialRot_of continuous_fst.snd continuous_const)
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => G (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j))) angleMeasure :=
    (hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hy.aestronglyMeasurable) : _)
  have hcol : Integrable
      (fun p : ℝ × ℝ => G (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j))) angleMeasure := by
    refine Integrable.mono' hy.norm hm (Filter.Eventually.of_forall fun p => ?_)
    calc ‖G (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j))‖
        ≤ ‖G (σ + p.1) (axialRot p.2 y)‖ * ‖axialRot p.2 (unitVector j)‖ := (G _ _).le_opNorm _
      _ = ‖G (σ + p.1) (axialRot p.2 y)‖ := by rw [Coercive.norm_axialRot hRot, norm_unitVector, mul_one]
  have e : angleMeasure = (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_restrict _ _
  have h2 : IntegrableOn (fun p : ℝ × ℝ => G (σ + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j)))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [IntegrableOn, ← e]
    exact hcol
  refine h2.congr_set_ae ?_
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm

/-- For a periodic `G` that is integrable on the orbit of `y`, if `modeGrad ι G 0 y = 0` then
`modeGrad ι G 0 (axialRot φ y) = 0` for every `φ`. Integrable on the orbit means that
`(τ, φ) ↦ G τ (axialRot φ y) (axialRot φ (unitVector j))` is integrable on `[0, 1] × [0, 2π]` for
every `j`. -/
theorem rotated_zero {G : ℝ → Space → (Space →L[ℝ] Space)} (hG : IsTimePeriodic G) (ι : ℤ × ℤ)
    {y : Space} (hy : ∀ j : Fin 3, IntegrableOn
      (fun p : ℝ × ℝ => G (0 + p.1) (axialRot p.2 y) (axialRot p.2 (unitVector j)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
    (h0 : modeGrad ι G 0 y = 0) (φ : ℝ) : modeGrad ι G 0 (axialRot φ y) = 0 := by
  have e := Bridge.modeShiftRotateTensor.1 G hG ι 0 0 φ y hy
  rw [add_zero] at e
  rw [e, h0]
  funext ij
  simp

end Internal.GradientModes

open Internal.GradientModes in
/-- The modes of the gradient of an actuator vanish off the labels of the actuator, almost
everywhere on the half plane. For `m > 0`, an actuator with `ActuatorShapeFacts m S b` and a
harmonic `ξ` with `labelHarmonic m ι ≠ ξ` and `labelHarmonic m ι ≠ -ξ` for all `ι` in `S`,
`modeGrad ξ (gradField b) 0 (planePoint p) = 0` for almost every `p` in `halfPlane` (the set
`r > 0`, `z > 0`). This is the proposition `ActuatorGradientModes`. -/
theorem actuatorGradientModes : ActuatorGradientModes := by
  intro m S b _ hb ξ hξ
  have hRot := Coercive.axialRotationHolds_proof
  have hGl := gradient_locallyIntegrable hb
  have hvz : ∀ᵐ y : Space, modeVel ξ b 0 y = 0 := by
    filter_upwards [ae_off_axis] with y hy
    by_contra hne
    obtain ⟨ι, hι, h⟩ := hb.modes_in ξ 0 y hy hne
    rcases h with h | h
    · exact (hξ ι hι).1 h
    · exact (hξ ι hι).2 h
  have hw := mode_weak_gradient hRot hb.measurable hb.gradient_measurable (field_locallyIntegrable hb) hGl
    hb.weak_gradient ξ 0
  have hre := weak_zero hw.1 (by
    filter_upwards [hvz] with y hy
    rw [hy]
    simp [Coercive.reVec])
  have him := weak_zero hw.2 (by
    filter_upwards [hvz] with y hy
    rw [hy]
    simp [Coercive.imVec])
  have hgz : ∀ᵐ y : Space, modeGrad ξ (gradField b) 0 y = 0 := by
    filter_upwards [hre, him] with y a c
    exact Coercive.entries_zero a c
  have hgood := column_integrableOn hRot hb.gradient_measurable hGl 0
  set Z : Set Space := {y | ∃ φ, modeGrad ξ (gradField b) 0 (axialRot φ y) ≠ 0} with hZdef
  have hZ : volume Z = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 (hgood.and hgz))
    obtain ⟨φ, hφ⟩ := hy
    intro hyy
    exact hφ (rotated_zero hb.gradient_periodic ξ hyy.1 hyy.2 φ)
  have hrot : ∀ φ y, y ∈ Z → axialRot φ y ∈ Z := by
    rintro φ y ⟨ψ, hψ⟩
    refine ⟨ψ - φ, ?_⟩
    rw [← hRot.2.1 (ψ - φ) φ y, sub_add_cancel]
    exact hψ
  have hp := (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).1
    (Bridge.Internal.HalfPlaneReduction.plane_null Z hZ hrot)
  filter_upwards [hp] with p hpZ hpH
  have hnot := hpZ ⟨hpH.1, trivial⟩
  by_contra hne
  exact hnot ⟨0, by rw [hRot.2.2.1]; exact hne⟩

end InstancePair

end CertCell

end Breakdown
