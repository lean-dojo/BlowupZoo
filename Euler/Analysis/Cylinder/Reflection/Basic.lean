/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Words.Derivatives

/-!
# Joint reflection on cylinder vector fields

The map `x ↦ -x` on ℝ³ × T reverses both the spatial and the angular coordinate and preserves the
measure, so pullback by it is an L² isometry and an involution. Strong translation derivatives
change sign under it, and it maps lifted test gradients to lifted test gradients with the opposite
sign, so it preserves the gradient space. `Euler.Analysis.Cylinder.Reflection.Field` defines the
same map on `CylinderL2 P V` for any Hilbert space `V`.

## Main definitions

* `reflection`: pullback by the joint spatial and angular reflection `x ↦ -x`, as an L² isometry
* `reflectedTest`: a scalar test pulled back by joint negation

## Main results

* `measurePreserving_reflection`: joint negation of the spatial and periodic coordinates preserves
  cylinder measure
* `reflection_ae`: the L² reflection is represented by composition with negation
* `reflection_translation`: reflection reverses translations in every spatial or angular direction
* `reflection_hasDerivAt`: strong translation derivatives change sign under reflection
* `localLift_reflected`: in covering coordinates reflection is exactly negation of the increment
* `smoothCompactTest_reflected`: reflection preserves the class of smooth compact scalar tests
* `liftedGradient_reflected`: the lifted gradient of a reflected test is minus the reflected lifted
  gradient

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderReflection

open MeasureTheory Euler.LiftedGradientSpace Euler.PressureSpatialRegularity
open scoped Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Joint negation of the spatial and periodic coordinates preserves cylinder measure. -/
theorem measurePreserving_reflection :
    MeasurePreserving (fun x : LiftDomain period ↦ -x) (liftMeasure period)
    (liftMeasure period) := by
  exact (Measure.measurePreserving_neg (volume : Measure (ℝ^3))).prod
    (Measure.measurePreserving_neg (volume : Measure (AddCircle period)))

/-- Pullback by the joint spatial and angular reflection `x ↦ -x`, as an L² isometry. -/
@[expose] def reflection : LiftL2 period →ₗᵢ[ℝ] LiftL2 period :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : LiftDomain period ↦ -x)
      (measurePreserving_reflection period)

/-- The L² reflection is represented by composition with negation. -/
theorem reflection_ae (f : LiftL2 period) :
    reflection period f =ᵐ[liftMeasure period] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_reflection period)

/-- Reflecting twice is the identity. -/
@[simp] theorem reflection_involutive (f : LiftL2 period) :
    reflection period (reflection period f) = f := by
  apply Lp.ext
  filter_upwards [reflection_ae period (reflection period f),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (reflection_ae period f)] with x
        hx hy
  rw [hx, hy, neg_neg]

/-- Reflection reverses translations in every spatial or angular direction. -/
private theorem reflection_translation (a : LiftDomain period) (f : LiftL2 period) :
    reflection period (translation period a f) = translation period (-a) (reflection period f) := by
  apply Lp.ext
  filter_upwards [reflection_ae period (translation period a f),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (translation_ae period a f),
    translation_ae period (-a) (reflection period f),
    (measurePreserving_translation period (-a)).quasiMeasurePreserving.ae (reflection_ae period f)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 1
  abel

/-- Strong translation derivatives change sign under reflection. -/
theorem reflection_hasDerivAt (a : LiftTangent) {f g : LiftL2 period}
    (h : HasDerivAt (fun t ↦ translation period (translationPath period a t) f) g 0) :
    HasDerivAt (fun t ↦ translation period (translationPath period a t) (reflection period f))
      (-reflection period g) 0 := by
  have h0 : HasDerivAt (fun t ↦ translation period (translationPath period a t) f) g
      ((-id) (0 : ℝ)) := by
    simpa using h
  have hn := h0.scomp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have hr := (reflection period).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hn
  convert! hr using 1
  · funext t
    change translation period (translationPath period a t) (reflection period f) =
      reflection period (translation period (translationPath period a (-t)) f)
    rw [reflection_translation, translationPath_neg, neg_neg]
  · simp

/-- A scalar test pulled back by joint negation. -/
def reflectedTest (φ : LiftDomain period → ℝ) : LiftDomain period → ℝ := fun x ↦ φ (-x)

omit [Fact (0 < period)] in
/-- In covering coordinates reflection is exactly negation of the increment. -/
private theorem localLift_reflected (φ : LiftDomain period → ℝ) (x : LiftDomain period) :
    localLift period (reflectedTest period φ) x = fun h ↦ localLift period φ (-x) (-h) := by
  funext h
  simp [localLift, reflectedTest, neg_add_rev, add_comm]

omit [Fact (0 < period)] in
/-- Reflection preserves the class of smooth compact scalar tests. -/
theorem smoothCompactTest_reflected (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    HasCompactSupport (reflectedTest period φ) ∧
      ∀ x, ContDiff ℝ ∞ (localLift period (reflectedTest period φ) x) := by
  refine ⟨hφ.1.comp_homeomorph (Homeomorph.neg _), fun x ↦ ?_⟩
  rw [localLift_reflected]
  exact (hφ.2 (-x)).comp contDiff_id.neg

omit [Fact (0 < period)] in
/-- The lifted gradient of a reflected test is minus the reflected lifted gradient. -/
theorem liftedGradient_reflected (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localLift period φ x)) (x : LiftDomain period) :
    liftedGradient period κ m (reflectedTest period φ) x = -liftedGradient period κ m φ (-x) := by
  have hd := ((hφ (-x)).differentiable (by simp) (0 : LiftTangent)).hasFDerivAt
  have hn := (hasFDerivAt_id (𝕜 := ℝ) (0 : LiftTangent)).neg
  have hd0 : HasFDerivAt (localLift period φ (-x)) (fderiv ℝ (localLift period φ (-x)) 0)
      ((-id) (0 : LiftTangent)) := by simpa using hd
  have hh := hd0.comp (0 : LiftTangent) hn
  have hder : fderiv ℝ (localLift period (reflectedTest period φ) x) 0 =
      -fderiv ℝ (localLift period φ (-x)) 0 := by
    rw [localLift_reflected]
    simpa [Function.comp_def] using hh.fderiv
  ext i
  simp [liftedGradient, hder, add_comm]

end Euler.CylinderReflection
