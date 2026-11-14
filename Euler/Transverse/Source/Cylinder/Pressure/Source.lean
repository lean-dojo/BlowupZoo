/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.Cylinder.Regularity
public import Euler.Transverse.Source.Normal.Coefficient

/-!
# The scalar pressure source on cylinder L²

The normal functional is constructed from the positive one-column Gram
matrix. Applying it to `f - 2MA` gives a scalar L² path, with the
normal residual as representative and smooth mixed translation orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceCylinderEquation

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.LpCylinderRectangular
  Euler.SourceNormalCoefficient
open scoped ContDiff BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] ℝ^3))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (f : C(Icc (0 : ℝ) T, Supported period ℝ^3 S hS)) (a₀ : Supported period U S hS)
  (M : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
  (m : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖ ^ 2)

/-- A supported scalar path representing the right side of `∂θπ` in (3.29). -/
@[expose] def pressureSource : C(Icc (0 : ℝ) T,Supported period ℝ S hS) :=
  supportedMultiplierMap period S hS (normalFunctional m cm hcm hm)
    (f - (2 : ℝ) • supportedMultiplierMap period S hS M.field
      (velocity period S hS T hT Q Q₁ c hc hQ f a₀))

/-- The pressure source is represented by the scalar quotient `(m·f - 2m·MA)/|m|²`. -/
theorem pressureSource_ae (t : Icc (0 : ℝ) T) :
    (pressureSource period S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t : CylinderL2 period ℝ)
    =ᵐ[liftMeasure period]
      fun x ↦ (⟪m.field t x.1,(f t : CylinderL2 period ℝ^3) x⟫_ℝ -
        2*⟪m.field t x.1,M.field t x.1
          ((velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period ℝ^3) x)⟫_ℝ) /
            ‖m.field t x.1‖ ^ 2 := by
  let v := velocity period S hS T hT Q Q₁ c hc hQ f a₀ t
  let w := supportedOperatorMap period S hS (M.field t) v
  let r : Supported period ℝ^3 S hS := f t - (2 : ℝ) • w
  let N := normalFunctional m cm hcm hm t
  filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period N)
        (r : CylinderL2 period ℝ^3),
    Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period (M.field t))
        (v : CylinderL2 period ℝ^3),
    Lp.coeFn_sub (f t : CylinderL2 period ℝ^3) ((2 : ℝ) • (w : CylinderL2 period ℝ^3)),
    Lp.coeFn_smul (2 : ℝ) (w : CylinderL2 period ℝ^3)] with x hn hM hr hs
  change (Euler.LpOperatorField.full (liftMeasure period) (fieldLift period N)
        (r : CylinderL2 period ℝ^3)) x = _
  rw [hn]
  change normalFunctional m cm hcm hm t x.1 ((r : CylinderL2 period ℝ^3) x) = _
  rw [normalFunctional_apply]
  change (⟪m.field t x.1,
        ((f t : CylinderL2 period ℝ^3) - (2 : ℝ) • (w : CylinderL2 period ℝ^3)) x⟫_ℝ) / _ = _
  rw [hr]
  simp only [Pi.sub_apply]
  rw [hs]
  simp only [Pi.smul_apply]
  change (⟪m.field t x.1,(f t : CylinderL2 period ℝ^3) x - (2 : ℝ) •
    (Euler.LpOperatorField.full (liftMeasure period) (fieldLift period (M.field t))
            (v : CylinderL2 period ℝ^3)) x⟫_ℝ) / _ = _
  rw [hM,inner_sub_right,inner_smul_right]
  rfl

/-- The scalar pressure source inherits mixed regularity from the solve. -/
theorem pressureSource_contDiff (hSc : IsCompact S)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a (a₀ : CylinderL2 period U))) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS
      (pressureSource period S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm))) := by
  let v := velocity period S hS T hT Q Q₁ c hc hQ f a₀
  let w := supportedMultiplierMap period S hS M.field v
  have hv := velocity_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀
  have hw := supported_product_orbit_contDiff period M.field M.translation_contDiff S hS v hv
  have hr : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a
      (includePath period S hS (f - (2 : ℝ) • w))) := by
    simpa only [map_sub,map_smul] using hf.sub (hw.const_smul (2 : ℝ))
  exact supported_product_orbit_contDiff period (normalFunctional m cm hcm hm)
    (normalFunctional_translation_contDiff m cm hcm hm) S hS (f - (2 : ℝ) • w) hr

end Euler.SourceCylinderEquation
