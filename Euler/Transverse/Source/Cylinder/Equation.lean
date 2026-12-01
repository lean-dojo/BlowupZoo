/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.Cylinder.Forward.Basic
public import Euler.Transverse.Source.Cylinder.Forcing
import Euler.Analysis.Cylinder.Lp.Coefficients.CoefficientTime
import Euler.Transverse.Strong.NormalResidual

/-!
# The source forward equation on cylinder L²

The coordinate path is the constructed Duhamel integral with the
Gram-projected forcing. Its physical velocity has a time derivative within
the closed interval. The projected equation (3.30) and the normal pressure
balance (3.29) are derived on the L² representatives.

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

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
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.LpCylinderCoefficients
  Euler.LpCylinderRectangular Euler.SourceForwardCoefficient Euler.SourceCylinderForcing
  Euler.SourceCylinderForward Euler.LinearDuhamel Euler.TransverseGramInverse
  Euler.TransverseNormalResidual Euler.VolterraConvolution
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (f : C(Icc (0 : ℝ) T, Supported period E S hS)) (a₀ : Supported period U S hS)

private local instance : NormedAddCommGroup (Supported period U S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period U S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period E S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period E S hS) := inferInstance

/-- The unnormalized coordinate solution. -/
@[expose] def coordinates : C(Icc (0 : ℝ) T,Supported period U S hS) :=
  (evolution period T hT Q Q₁ c hc hQ S hS).solution (projectedForcing period S hS Q c hc hQ f) a₀

/-- Its ordinary right side. -/
@[expose] def coordinateDerivative : C(Icc (0 : ℝ) T,Supported period U S hS) :=
  supportedMultiplierMap period S hS (sourceGenerator Q Q₁ c hc hQ)
    (coordinates period S hS T hT Q Q₁ c hc hQ f a₀) + projectedForcing period S hS Q c hc hQ f

/-- The physical transverse velocity A=Q a. -/
@[expose] def velocity : C(Icc (0 : ℝ) T,Supported period E S hS) :=
  physicalVelocity period S hS Q (coordinates period S hS T hT Q Q₁ c hc hQ f a₀)

/-- Its product-rule expression, proved below to be the time derivative. -/
@[expose] def velocityDerivative : C(Icc (0 : ℝ) T,Supported period E S hS) :=
  supportedMultiplierMap period S hS Q₁.field (coordinates period S hS T hT Q Q₁ c hc hQ f a₀) +
    supportedMultiplierMap period S hS Q.field
        (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀)

/-- The coordinate solution starts at `a₀`. -/
@[simp] theorem coordinates_initial :
    coordinates period S hS T hT Q Q₁ c hc hQ f a₀ ⟨0,le_rfl,hT⟩ = a₀ :=
  (evolution period T hT Q Q₁ c hc hQ S hS).solution_initial _ _

/-- The coordinate equation holds with its derivative on the closed time interval. -/
private theorem coordinates_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (coordinates period S hS T hT Q Q₁ c hc hQ f a₀))
      (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t) (Icc (0 : ℝ) T) t := by
  have hd := (evolution period T hT Q Q₁ c hc hQ S hS).solution_derivative
    (projectedForcing period S hS Q c hc hQ f) a₀ t
  have hB := congrArg (fun A ↦ A t)
    (supportedPath_eq_square period S hS T (sourceGenerator Q Q₁ c hc hQ))
  change supportedOperatorMap period S hS (sourceGenerator Q Q₁ c hc hQ t) =
    liftedOperatorPath period S hS T (sourceGenerator Q Q₁ c hc hQ) t at hB
  change HasDerivWithinAt _
    (liftedOperatorPath period S hS T (sourceGenerator Q Q₁ c hc hQ) t
      (coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t) +
      projectedForcing period S hS Q c hc hQ f t) (Icc (0 : ℝ) T) t at hd
  rw [← hB] at hd
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath,projIcc_of_mem hT hs]
  rfl

/-- Coefficient time derivatives induce the physical time derivative. -/
theorem velocity_hasDerivWithinAt
    (hQt : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      HasDerivWithinAt (fun s ↦ extendPath T hT Q.field s x)
        (extendPath T hT Q₁.field t x) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (velocity period S hS T hT Q Q₁ c hc hQ f a₀))
      (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t) (Icc (0 : ℝ) T) t :=
  supportedProduct_hasDerivWithinAt period S hS T hT Q.field Q₁.field hQt
    (coordinates period S hS T hT Q Q₁ c hc hQ f a₀)
    (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀)
    (coordinates_hasDerivWithinAt period S hS T hT Q Q₁ c hc hQ f a₀) t

/-- The L² representatives satisfy the projected equation (3.30). -/
private theorem coordinate_equation_ae (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure period,
      gram (Q.field t x.1)
        ((coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) =
        (Q.field t x.1).adjoint ((f t : CylinderL2 period E) x - (2 : ℝ) •
          Q₁.field t x.1
              ((coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x)) := by
  let u := coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t
  let B := sourceGenerator Q Q₁ c hc hQ t
  let P := sourceForcing Q c hc hQ t
  filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period B)
        (u : CylinderL2 period U),
    Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period P)
        (f t : CylinderL2 period E),
    Lp.coeFn_add (fullOperatorMap period B (u : CylinderL2 period U))
      (fullOperatorMap period P (f t : CylinderL2 period E))] with x hB hP hs
  change gram (Q.field t x.1)
      ((fullOperatorMap period B (u : CylinderL2 period U) +
        fullOperatorMap period P (f t : CylinderL2 period E)) x) = _
  rw [hs]
  simp only [Pi.add_apply,fullOperatorMap_apply]
  rw [hB,hP]
  change gram (Q.field t x.1) ((-2 : ℝ) • gramInverse (Q.field t x.1) c hc (hQ t x.1)
      ((Q.field t x.1).adjoint (Q₁.field t x.1 ((u : CylinderL2 period U) x))) +
    gramInverse (Q.field t x.1) c hc (hQ t x.1)
          ((Q.field t x.1).adjoint ((f t : CylinderL2 period E) x))) = _
  rw [map_add,map_smul,gram_gramInverse_apply,gram_gramInverse_apply,map_sub,map_smul]
  module

/-- The physical velocity is represented by Q times the solved coordinate. -/
theorem velocity_ae (t : Icc (0 : ℝ) T) :
    (velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) =ᵐ[liftMeasure period]
      fun x ↦
        Q.field t x.1
          ((coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) :=
  Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period (Q.field t)) _

/-- The velocity derivative is represented almost everywhere by the product rule `Q₁ a + Q
a'`. -/
private theorem velocityDerivative_ae (t : Icc (0 : ℝ) T) :
    (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E)
    =ᵐ[liftMeasure period]
      fun x ↦
        Q₁.field t x.1
          ((coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) +
        Q.field t x.1
          ((coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) :=
          by
  let u := coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t
  let a := coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t
  filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period (Q₁.field t))
        (u : CylinderL2 period U),
    Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period (Q.field t))
        (a : CylinderL2 period U),
    Lp.coeFn_add (fullOperatorMap period (Q₁.field t) (u : CylinderL2 period U))
      (fullOperatorMap period (Q.field t) (a : CylinderL2 period U))] with x h₁ h₂ hs
  exact hs.trans (congrArg₂ (·+·) h₁ h₂)

/-- The normal residual of (3.29) follows from the coordinate solve. -/
theorem velocity_balance_ae
    (M : Icc (0 : ℝ) T → ℝ^3 → E →L[ℝ] E) (m : Icc (0 : ℝ) T → ℝ^3 → E)
    (hm : ∀ t x, m t x ≠ 0)
    (hTangent : ∀ t x v, ⟪m t x, Q.field t x v⟫_ℝ = 0)
    (hRange : ∀ t x η, ⟪m t x, η⟫_ℝ = 0 → ∃ v, Q.field t x v = η)
    (hFlow : ∀ t x, Q₁.field t x = (M t x).comp (Q.field t x))
    (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure period,
      (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) x +
        M t x.1 ((velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) x) +
        ((⟪m t x.1,(f t : CylinderL2 period E) x⟫_ℝ - 2*⟪m t x.1,
          M t x.1 ((velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) x)⟫_ℝ) /
            ‖m t x.1‖^2) • m t x.1 = (f t : CylinderL2 period E) x := by
  filter_upwards [coordinate_equation_ae period S hS T hT Q Q₁ c hc hQ f a₀ t,
    velocity_ae period S hS T hT Q Q₁ c hc hQ f a₀ t,
    velocityDerivative_ae period S hS T hT Q Q₁ c hc hQ f a₀ t] with x he hv hd
  rw [hv,hd]
  exact physical_velocity_balance (Q.field t x.1) (Q₁.field t x.1) (M t x.1) (m t x.1)
    (hm t x.1) (hTangent t x.1) (hRange t x.1) (hFlow t x.1) _ _ _ he

end Euler.SourceCylinderEquation
