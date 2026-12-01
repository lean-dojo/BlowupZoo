/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstancePairStatements
public import NavierStokes.Unforced.CertCell.PinHalfPlane
public import NavierStokes.Unforced.CertCell.HalfPlaneReduction
public import NavierStokes.Unforced.CertCell.ModeFlip
public import NavierStokes.Unforced.CertCell.ModeTermFlip
public import NavierStokes.Unforced.FracCell.RowTurnPair
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The modes of the gradient of an actuator vanish off its labels, at every time

The proposition `ActuatorGradientModes` gives the vanishing of the modes of the gradient of an
actuator off its labels only at time zero and in the quarter plane `r > 0`, `z > 0`. The main result
is `Breakdown.CertCell.InstancePair.Internal.ByPartsModes.modeGrad_gradField_ae_zero`: under this
proposition, `modeGrad ξ (gradField b) σ y = 0` for every time `σ` and almost every `y` in space.
Here `b` has `ActuatorShapeFacts m S b` with `m > 0`, and neither `ξ` nor `-ξ` is the harmonic of a
label in `S`. `NavierStokes.Unforced.CertCell.InstancePairByParts` uses it.

## Motivation

The proposition `ActuatorGradientModes` says that the modes of the gradient of an actuator
vanish at time zero at almost every point of the quarter plane `r > 0`, `z > 0`, for
harmonics that are not labels of the actuator. The integration by parts for the actuators
needs this at every time and at almost every point of space. The module extends the
statement. It serves the pair surrogate of the cell layer (question `unforced`).

## The idea

The squared norm of a mode is invariant under rotations about the axis, so its integral
over space is a multiple of the integrals over the quarter plane of its values at `(r, z)`
and at `(r, -z)`, with the weight `r`. The first integral is zero by the proposition. For
the second, reflect the actuator: the field `flippedField b` is again an actuator shape,
with the labels `labelFlip ι`, and the mode of `∇b` at the reflected point is, up to signs,
the mode of the gradient of the reflected field for the harmonic `flipLabel ξ`. So the
second integral is zero too, and the mode vanishes almost everywhere at time zero. A time
shift multiplies a mode by a phase, which gives every time.

## Main results

* **all** `Breakdown.CertCell.InstancePair.Internal.ByPartsModes.modeGrad_gradField_ae_zero`:
  assume `ActuatorGradientModes`, `m > 0`, an actuator shape `ActuatorShapeFacts m S b` and a
  harmonic `ξ` with `labelHarmonic m ι ≠ ξ` and `labelHarmonic m ι ≠ -ξ` for all `ι` in `S`.
  Then for every `σ`, `modeGrad ξ (gradField b) σ y = 0` for almost every `y`.
* **all** `Breakdown.CertCell.InstancePair.Internal.ByPartsModes.flipped_shape`: if `b` has
  `ActuatorShapeFacts m S b`, then `flippedField b` has the same facts with the labels
  `S.image labelFlip`.
* **general lemma** `Breakdown.CertCell.InstancePair.Internal.ByPartsModes.modeGrad_flip_pair`,
  `Breakdown.CertCell.InstancePair.Internal.ByPartsModes.modeVel_flip_pair`: if two fields
  are related by the reflection, the mode of the first for `flipLabel ξ` at `flipPoint y` is
  the mode of the second for `ξ` at `y`, times the signs `frameSign` of the components.
* **general lemma** `Breakdown.CertCell.InstancePair.Internal.ByPartsModes.gradField_flipped`: the
  gradient of the reflected field is the reflection of the gradient.

There are 18 further declarations: the reflection as a linear isometry, its action on
labels, on the frame and on integrals, and the invariance of `matSq` under it.

## Relations

The module uses the reduction of an integral over space to the half plane from
`NavierStokes.Unforced.CertCell.HalfPlaneReduction` and lemmas of
`NavierStokes.Unforced.CertCell.PinHalfPlane`, `NavierStokes.Unforced.CertCell.ModeFlip` and
`NavierStokes.Unforced.CertCell.ModeTermFlip`. The main theorem is used in
`NavierStokes.Unforced.CertCell.InstancePairByParts`.

The module uses the shared lemmas `Breakdown.CertCell.flipConj` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

`ActuatorGradientModes` is a hypothesis; `NavierStokes.Unforced.CertCell.InstancePairGradModes`
proves it.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

namespace Internal.ByPartsModes

open Instance
open Coercive.Internal.ModeRotation (expFactor modeAverage_eq expFactor_add_period)
open TailBand.Internal.FlipDecay (rot_neg_flip)
open Bridge.Internal.PinHalf (rot_unit_flip)
open Bridge.Internal.ModeFlip (expFactor_flip flipPoint_unitVector)

theorem expFactor_flipLabel (ξ : ℤ × ℤ) (τ φ : ℝ) : expFactor (flipLabel ξ) τ φ = expFactor ξ τ (-φ) := by
  have h := expFactor_flip ξ τ (-φ)
  rwa [neg_neg] at h

theorem modeGrad_flip_pair {B B' : ℝ → Space → (Space →L[ℝ] Space)}
    (hB : ∀ σ y a, B σ (flipPoint y) (flipPoint a) = flipPoint (B' σ y a)) (ξ : ℤ × ℤ) (σ : ℝ) (y : Space)
    (a c : Fin 3) :
    modeGrad (flipLabel ξ) B σ (flipPoint y) (a, c) =
      ((frameSign a * frameSign c : ℝ) : ℂ) * modeGrad ξ B' σ y (a, c) := by
  set g : ℝ → ℝ → ℂ := fun τ φ => expFactor ξ τ φ *
    ((axialRot (-φ) (B' (σ + τ) (axialRot φ y) (axialRot φ (unitVector c))) a : ℝ) : ℂ) with hg
  have hper : ∀ τ, Function.Periodic (g τ) (2 * Real.pi) := by
    intro τ φ
    simp only [hg, expFactor_add_period, axialRot_add_two_pi, axialRot_neg_add_two_pi]
  have hpt : ∀ τ φ, expFactor (flipLabel ξ) τ φ *
      ((axialRot (-φ) (B (σ + τ) (axialRot φ (flipPoint y)) (axialRot φ (unitVector c))) a : ℝ) : ℂ) =
      ((frameSign a * frameSign c : ℝ) : ℂ) * g τ (-φ) := by
    intro τ φ
    rw [expFactor_flipLabel, flip_rot, rot_unit_flip φ c, map_smul, hB, axialRot_smul_apply, rot_neg_flip]
    simp only [hg, neg_neg]
    push_cast
    ring
  have hin : ∀ τ, (∫ φ in (0 : ℝ)..(2 * Real.pi), expFactor (flipLabel ξ) τ φ *
      ((axialRot (-φ) (B (σ + τ) (axialRot φ (flipPoint y)) (axialRot φ (unitVector c))) a : ℝ) : ℂ)) =
      ((frameSign a * frameSign c : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), g τ φ := by
    intro τ
    rw [intervalIntegral.integral_congr fun φ _ => hpt τ φ, intervalIntegral.integral_const_mul,
      intervalIntegral_comp_neg_of_periodic _ (hper τ)]
  simp only [modeGrad, modeAverage_eq]
  rw [intervalIntegral.integral_congr fun τ _ => hin τ, intervalIntegral.integral_const_mul]
  ring

theorem modeVel_flip_pair {v v' : ℝ → Space → Space} (hv : ∀ σ y, v σ (flipPoint y) = flipPoint (v' σ y))
    (ξ : ℤ × ℤ) (σ : ℝ) (y : Space) (a : Fin 3) :
    modeVel (flipLabel ξ) v σ (flipPoint y) a = (frameSign a : ℂ) * modeVel ξ v' σ y a := by
  set g : ℝ → ℝ → ℂ := fun τ φ => expFactor ξ τ φ *
    ((axialRot (-φ) (v' (σ + τ) (axialRot φ y)) a : ℝ) : ℂ) with hg
  have hper : ∀ τ, Function.Periodic (g τ) (2 * Real.pi) := by
    intro τ φ
    simp only [hg, expFactor_add_period, axialRot_add_two_pi, axialRot_neg_add_two_pi]
  have hpt : ∀ τ φ, expFactor (flipLabel ξ) τ φ *
      ((axialRot (-φ) (v (σ + τ) (axialRot φ (flipPoint y))) a : ℝ) : ℂ) = (frameSign a : ℂ) * g τ (-φ) := by
    intro τ φ
    rw [expFactor_flipLabel, flip_rot, hv, rot_neg_flip]
    simp only [hg, neg_neg]
    push_cast
    ring
  have hin : ∀ τ, (∫ φ in (0 : ℝ)..(2 * Real.pi), expFactor (flipLabel ξ) τ φ *
      ((axialRot (-φ) (v (σ + τ) (axialRot φ (flipPoint y))) a : ℝ) : ℂ)) =
      (frameSign a : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), g τ φ := by
    intro τ
    rw [intervalIntegral.integral_congr fun φ _ => hpt τ φ, intervalIntegral.integral_const_mul,
      intervalIntegral_comp_neg_of_periodic _ (hper τ)]
  simp only [modeVel, modeAverage_eq]
  rw [intervalIntegral.integral_congr fun τ _ => hin τ, intervalIntegral.integral_const_mul]
  ring


abbrev flipEquiv : Space ≃ₗᵢ[ℝ] Space := Bridge.Internal.ModeTermFlip.flipIsometryEquiv

abbrev flipCLM : Space →L[ℝ] Space := (flipEquiv.toContinuousLinearEquiv : Space →L[ℝ] Space)

theorem flipEquiv_apply (y : Space) : flipEquiv y = flipPoint y := rfl

theorem flipCLM_apply (y : Space) : flipCLM y = flipPoint y := rfl

theorem flippedField_flip (b : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    b σ (flipPoint y) = flipPoint (flipConj b σ y) := by
  simp only [flipConj, flipPoint_flipPoint]

/-- The gradient of the reflected field `flipConj b` at `y` is the gradient of `b` at `flipPoint y`,
composed with the reflection on both sides. -/
theorem gradField_flipped (b : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    gradField (flipConj b) σ y = flipCLM.comp ((gradField b σ (flipPoint y)).comp flipCLM) := by
  have e : flipConj b σ = (flipEquiv.toContinuousLinearEquiv) ∘ ((b σ) ∘ flipEquiv.toContinuousLinearEquiv) :=
    rfl
  unfold gradField
  rw [e, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem gradField_flip_rel (b : ℝ → Space → Space) (σ : ℝ) (y a : Space) :
    gradField b σ (flipPoint y) (flipPoint a) = flipPoint (gradField (flipConj b) σ y a) := by
  rw [gradField_flipped]
  simp only [ContinuousLinearMap.comp_apply, flipCLM_apply, flipPoint_flipPoint]

theorem entrySquareSum_flip (A : Space →L[ℝ] Space) : matSq (flipCLM.comp (A.comp flipCLM)) = matSq A := by
  unfold matSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, flipCLM_apply, flipPoint_unitVector, map_smul, norm_flipPoint,
    norm_smul, Real.norm_eq_abs, abs_frameSign, one_mul]

theorem lintegral_flip (h : Space → ℝ≥0∞) : ∫⁻ y, h (flipPoint y) = ∫⁻ y, h y :=
  flipEquiv.measurePreserving.lintegral_comp_emb flipEquiv.toHomeomorph.measurableEmbedding h

theorem measurePreserving_flipSnd :
    MeasurePreserving (fun z : ℝ × Space => (z.1, flipPoint z.2)) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod flipEquiv.measurePreserving

theorem labelHarmonic_labelFlip (m : ℕ) (ι : ℤ × ℤ) :
    labelHarmonic m (labelFlip ι) = flipLabel (labelHarmonic m ι) := by
  simp only [labelHarmonic, labelTime, labelAzimuth, labelFlip, flipLabel, Prod.mk.injEq]
  constructor <;> ring

theorem pointPlane_flip (y : Space) : (pointPlane (flipPoint y)).1 = (pointPlane y).1 := by
  simp only [pointPlane, flip_coord, frameSign]
  norm_num


theorem frameSign_ne_zero (a : Fin 3) : (frameSign a : ℂ) ≠ 0 := by
  unfold frameSign
  split_ifs <;> norm_num

/-- If `b` has `ActuatorShapeFacts m S b`, then the reflected field `flipConj b` has the same facts
with the labels `S.image labelFlip`. -/
theorem flipped_shape {m : ℕ} {S : Finset (ℤ × ℤ)} {b : ℝ → Space → Space} (hb : ActuatorShapeFacts m S b) :
    ActuatorShapeFacts m (S.image labelFlip) (flipConj b) where
  measurable :=
    flipEquiv.continuous.comp_aestronglyMeasurable (hb.measurable.comp_measurePreserving measurePreserving_flipSnd)
  periodic := fun σ y => by simp only [flipConj, hb.periodic σ]
  bounded_support := by
    obtain ⟨B, R, h⟩ := hb.bounded_support
    refine ⟨B, R, fun σ y => ⟨?_, fun hy => ?_⟩⟩
    · rw [flipConj, norm_flipPoint]
      exact (h σ _).1
    · rw [flipConj, (h σ _).2 (by rwa [norm_flipPoint]), ← flipEquiv_apply, map_zero]
  square_finite := by
    have e : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖flipConj b σ y‖ ^ 2) = ∫⁻ y, ENNReal.ofReal (‖b σ y‖ ^ 2) := by
      intro σ
      simp only [flipConj, norm_flipPoint]
      exact lintegral_flip (fun y => ENNReal.ofReal (‖b σ y‖ ^ 2))
    unfold periodLIntegral
    simp_rw [e]
    exact hb.square_finite
  gradient_measurable := by
    have hc : Continuous (fun A : Space →L[ℝ] Space => flipCLM.comp (A.comp flipCLM)) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    have h := hc.comp_aestronglyMeasurable (hb.gradient_measurable.comp_measurePreserving measurePreserving_flipSnd)
    refine h.congr (Eventually.of_forall fun z => ?_)
    exact (gradField_flipped b z.1 z.2).symm
  gradient_periodic := fun σ y => by rw [gradField_flipped, gradField_flipped, hb.gradient_periodic]
  gradient_finite := by
    have e : ∀ σ, ∫⁻ y, ENNReal.ofReal (matSq (gradField (flipConj b) σ y)) =
        ∫⁻ y, ENNReal.ofReal (matSq (gradField b σ y)) := by
      intro σ
      simp only [gradField_flipped, entrySquareSum_flip]
      exact lintegral_flip (fun y => ENNReal.ofReal (matSq (gradField b σ y)))
    unfold periodLIntegral
    simp_rw [e]
    exact hb.gradient_finite
  weak_gradient := by
    intro σ
    have h := Bridge.Internal.ModeFlip.weakGradient_flip flipEquiv flipEquiv_apply (hb.weak_gradient σ) 1
      (by norm_num)
    simp only [one_smul] at h
    have e : gradField (flipConj b) σ = fun y => flipCLM.comp ((gradField b σ (flipEquiv y)).comp flipCLM) :=
      funext (gradField_flipped b σ)
    rw [e]
    exact h
  modes_in := by
    intro ξ σ y hy hne
    have hrel := modeVel_flip_pair (v := b) (v' := flipConj b) (flippedField_flip b) ξ σ y
    have hne' : modeVel (flipLabel ξ) b σ (flipPoint y) ≠ 0 := by
      intro h0
      apply hne
      funext a
      have h1 := hrel a
      rw [h0] at h1
      have h2 : (frameSign a : ℂ) * modeVel ξ (flipConj b) σ y a = 0 := by
        rw [← h1]
        rfl
      exact (mul_eq_zero.1 h2).resolve_left (frameSign_ne_zero a)
    obtain ⟨ι, hι, hιe⟩ := hb.modes_in (flipLabel ξ) σ (flipPoint y) (by rwa [pointPlane_flip]) hne'
    refine ⟨labelFlip ι, Finset.mem_image_of_mem _ hι, ?_⟩
    rw [labelHarmonic_labelFlip]
    rcases hιe with h | h
    · left
      rw [h, Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipLabel_flipLabel]
    · right
      rw [h, Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipLabel_neg, Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipLabel_flipLabel]
  invariant := by
    set θ : ℝ := Real.pi / m with hθ
    have hT : MeasurePreserving (fun z : ℝ × Space => (z.1 + 1 / 2, axialRot (-θ) (flipPoint z.2))) volume volume :=
      (measurePreserving_add_right volume (1 / 2 : ℝ)).prod
        ((Coercive.RotationInternal.axialRotEquiv (-θ)).measurePreserving.comp flipEquiv.measurePreserving)
    filter_upwards [hT.quasiMeasurePreserving.ae hb.invariant, hb.invariant] with z h1 h2
    obtain ⟨σ, y⟩ := z
    constructor
    · have e1 : σ + 1 / 2 + 1 / 2 = σ + 1 := by ring
      have h3 := h1.1
      simp only at h3
      rw [e1, hb.periodic, Coercive.RotationInternal.axialRot_self_neg] at h3
      simp only [flipConj]
      rw [Bridge.Internal.HalfPlaneReduction.flipPoint_axialRot θ y, h3,
        Bridge.Internal.HalfPlaneReduction.flipPoint_axialRot, Coercive.RotationInternal.axialRot_self_neg]
    · simp only [flipConj, flipPoint_flipPoint]
      rw [h2.2]


open Bridge.Internal.PinHalf (pairDensity goodSet goodSet_rot ae_goodSet aesm_pairDensity_zero) in
/-- The modes of the gradient of an actuator vanish off its labels, at every time and almost
everywhere. If `ActuatorGradientModes` holds, `m > 0`, `b` has `ActuatorShapeFacts m S b`, and
`labelHarmonic m ι` is neither `ξ` nor `-ξ` for all `ι` in `S`, then for every `σ`,
`modeGrad ξ (gradField b) σ y = 0` for almost every `y`. The proof applies the hypothesis to `b` and
to the reflected actuator `flipConj b` (`flipped_shape`), which gives the vanishing at `(r, z)` and
`(r, -z)`, reduces the integral over space of the squared mode to these two (`meridian_split`), and
passes from time zero to `σ` by `modeGrad_shift`. -/
theorem modeGrad_gradField_ae_zero (hgm : ActuatorGradientModes) {m : ℕ} (hm : 0 < m) {S : Finset (ℤ × ℤ)}
    {b : ℝ → Space → Space} (hb : ActuatorShapeFacts m S b) {ξ : ℤ × ℤ}
    (hξ : ∀ ι ∈ S, labelHarmonic m ι ≠ ξ ∧ labelHarmonic m ι ≠ -ξ) (σ : ℝ) :
    ∀ᵐ y, modeGrad ξ (gradField b) σ y = 0 := by
  set B := gradField b with hBdef
  set B' := gradField (flipConj b) with hB'def
  have h1 := hgm m S b hm hb ξ hξ
  have h2 := hgm m (S.image labelFlip) (flipConj b) hm (flipped_shape hb) (flipLabel ξ) (by
    intro ι hι
    obtain ⟨ι₀, hι₀, rfl⟩ := Finset.mem_image.1 hι
    rw [labelHarmonic_labelFlip, ← Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipLabel_neg]
    exact ⟨fun h => (hξ ι₀ hι₀).1 (by simpa [Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipLabel_flipLabel] using congrArg flipLabel h),
      fun h => (hξ ι₀ hι₀).2 (by simpa [Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipLabel_flipLabel] using congrArg flipLabel h)⟩)
  have hpair : ∀ y, modeGrad (flipLabel ξ) B' 0 y = 0 → modeGrad ξ B 0 (flipPoint y) = 0 := by
    intro y h0
    funext ab
    obtain ⟨a, c⟩ := ab
    have h := modeGrad_flip_pair (B := B) (B' := B') (gradField_flip_rel b) (flipLabel ξ) 0 y a c
    rw [Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipLabel_flipLabel, h0] at h
    rw [h]
    simp
  have hpd : ∀ y, modeGrad ξ B 0 y = 0 → pairDensity ξ B B 0 y = 0 := by
    intro y h0
    simp [pairDensity, cdotMat, h0]
  have hli := locallyIntegrable_of_matSq hb.gradient_measurable hb.gradient_periodic hb.gradient_finite
  have hS := ae_goodSet hb.gradient_periodic hb.gradient_periodic hli hli
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (pairDensity ξ B B 0 y)) volume :=
    (aesm_pairDensity_zero hb.gradient_measurable hb.gradient_measurable hb.gradient_periodic
      hb.gradient_periodic ξ).aemeasurable.ennreal_ofReal
  have hint := Bridge.Internal.HalfPlaneReduction.meridian_lintegral
    (fun y => ENNReal.ofReal (pairDensity ξ B B 0 y)) hmeas (goodSet B B) (goodSet_rot B B) hS (ae_iff.1 hS)
    (fun φ y hy => by simp only [hy ξ φ])
  rw [Bridge.Internal.HalfPlaneReduction.meridian_split
    (fun p => ENNReal.ofReal (pairDensity ξ B B 0 (planePoint p)) * ENNReal.ofReal p.1)] at hint
  have z1 : ∫⁻ p in halfPlane, ENNReal.ofReal (pairDensity ξ B B 0 (planePoint p)) * ENNReal.ofReal p.1 = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [(ae_restrict_iff' measurableSet_halfPlane).2 h1] with p hp
    simp [hpd _ hp]
  have z2 : ∫⁻ p in halfPlane, ENNReal.ofReal (pairDensity ξ B B 0 (planePoint (p.1, -p.2))) *
      ENNReal.ofReal (p.1, -p.2).1 = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [(ae_restrict_iff' measurableSet_halfPlane).2 h2] with p hp
    rw [Bridge.Internal.HalfPlaneReduction.planePoint_neg_height, hpd _ (hpair _ hp)]
    simp
  rw [z1, z2, add_zero, mul_zero] at hint
  have hae := (lintegral_eq_zero_iff' hmeas).1 hint
  filter_upwards [hae] with y hy
  have hle : pairDensity ξ B B 0 y ≤ 0 := ENNReal.ofReal_eq_zero.1 hy
  have hsum : pairDensity ξ B B 0 y = ∑ ab, ‖modeGrad ξ B 0 y ab‖ ^ 2 := by
    simp only [pairDensity, cdotMat, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsum] at hle
  have hz : ∀ ab, modeGrad ξ B 0 y ab = 0 := by
    intro ab
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1
      (le_antisymm hle (Finset.sum_nonneg fun i _ => by positivity)) ab (Finset.mem_univ ab)
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)
  rw [Coercive.FrequencySeminorm.Internal.modeGrad_shift ξ hb.gradient_periodic σ y]
  funext ab
  rw [show modeGrad ξ (gradField b) 0 y ab = 0 from hz ab, mul_zero]
  rfl

end Internal.ByPartsModes

end InstancePair

end CertCell

end Breakdown
