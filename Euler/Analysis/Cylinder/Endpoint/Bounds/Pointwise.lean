/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
import Euler.Analysis.Cylinder.Lp.Translation.Basic
import Euler.Analysis.Continuous.Time.Integral
public import Euler.Analysis.Cylinder.Endpoint.Fields.Labels
public import Euler.Analysis.Cylinder.Endpoint.Regularity
import Euler.Analysis.Cylinder.Endpoint.Fields.Equation
public import Euler.Analysis.Cylinder.Cover.Descent.RetractRepresentative
import Euler.Transverse.Fixed.Endpoint.Classical

/-!
# Time integration and pointwise endpoint fields

Initial time integration commutes with mixed cylinder translation, so a path with a smooth orbit has
a primitive with a smooth orbit. For the endpoint inverse this gives smooth orbits of the
displacement and pointwise continuous representatives of the displacement, coordinate and
acceleration. At each label these representatives solve the projected equation and coincide with the
finite-dimensional stationary history of `Euler.Analysis.Cylinder.Endpoint.Fields.Labels`.

## Main definitions

* `Euler.CylinderDirichlet.Coefficients.endpointPointDisplacement`: pointwise continuous
  representative of the endpoint displacement
* `Euler.CylinderDirichlet.Coefficients.endpointPointCoordinate`: pointwise continuous
  representative of the endpoint coordinate
* `Euler.CylinderDirichlet.Coefficients.endpointPointAcceleration`: pointwise continuous
  representative of the endpoint acceleration

## Main results

* `Euler.CylinderDirichlet.Coefficients.endpointPointCoordinate_hasDerivWithinAt`: the pointwise
  coordinate has the pointwise acceleration as its derivative
* `Euler.CylinderDirichlet.Coefficients.endpointPointCoordinate_ae`: the endpoint coordinate agrees
  almost everywhere with its pointwise representative
* `Euler.CylinderDirichlet.Coefficients.endpointPointAcceleration_ae`: the endpoint acceleration
  agrees almost everywhere with its pointwise representative
* `Euler.CylinderDirichlet.Coefficients.endpointPointDisplacement_initial`: the pointwise
  displacement vanishes at time zero
* `Euler.CylinderDirichlet.Coefficients.endpointPointDisplacement_terminal`: the pointwise
  displacement at time `T` is the continuous terminal representative
* `Euler.CylinderDirichlet.Coefficients.endpointPoint_projected_equation`: the pointwise projected
  equation `Qᵀ Q ξ_tt = -2 Qᵀ Q_t ξ_t` at each label
* `Euler.CylinderDirichlet.Coefficients.endpointPointCoordinate_eq_label`: the pointwise coordinate
  is the stationary history at the label
* `Euler.CylinderDirichlet.Coefficients.endpointVelocity_pointwise`: the endpoint velocity at each
  point is the label velocity of the terminal representative

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

section

noncomputable section

namespace Euler.CylinderPathIntegral

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LiftedGradientSpace
  Euler.VolterraConvolution Euler.ContinuousTimeIntegral
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (T : ℝ) (hT : 0 ≤ T)

/-- Time integration commutes with mixed translation. -/
private theorem integral_translate (p : C(Icc (0 : ℝ) T, CylinderL2 P V)) (a : LiftTangent) :
    integral T hT (pathTranslate P a p) = pathTranslate P a (integral T hT p) := by
  apply ContinuousMap.ext
  intro t
  exact (translate P a).intervalIntegral_comp_comm (extendPath T hT p)

/-- The time integral of a path with smooth orbit has a smooth orbit. -/
private theorem integral_orbit_contDiff (p : C(Icc (0 : ℝ) T, CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (integral T hT p)) := by
  have hh := (integral (E := CylinderL2 P V) T hT).contDiff.comp hp
  convert hh using 1
  funext a
  exact (integral_translate P T hT p a).symm

/-- A path vanishing at zero whose derivative has a smooth orbit has a smooth orbit. -/
private theorem orbit_contDiff_of_derivative
    (p q : C(Icc (0 : ℝ) T, CylinderL2 P V))
    (hq : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a q))
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (hzero : p ⟨0,le_rfl,hT⟩ = 0) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p) := by
  have he : p = integral T hT q := by
    apply ContinuousMap.ext
    intro t
    have hh := eq_initial_add_integral T hT q (extendPath T hT p) hd t
    simpa only [extendPath,projIcc_of_mem hT t.property,
      projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩),hzero,zero_add] using hh
  rw [he]
  exact integral_orbit_contDiff P T hT q hq

end Euler.CylinderPathIntegral

end

end

section

/-!
The cylinder endpoint inverse agrees at every spatial/angular point
with the finite-dimensional stationary history. The proof first recovers
continuous coordinate representatives and their time derivatives, then uses
the proved two-endpoint energy uniqueness theorem.
-/

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.VolterraConvolution Euler.CylinderRetractRepresentative
  Euler.TransverseGramInverse Euler.MetricTransport Euler.MeanCoefficients
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Coefficients T U ℝ^3)
  (J : U →L[ℝ] ℝ^3) (L : ℝ^3 →L[ℝ] U)
  (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a Y))

include hQ hQ₁ hY in
/-- The endpoint displacement has a smooth orbit. -/
theorem endpointDisplacement_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (D.endpointDisplacement P Y)) :=
  Euler.CylinderPathIntegral.orbit_contDiff_of_derivative P T D.time_pos.le
    (D.endpointDisplacement P Y) (D.endpointCoordinate P Y)
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ Y hY)
    (D.endpointDisplacement_hasDerivWithinAt P Y) (D.endpointDisplacement_initial P Y)

/-- Pointwise continuous representative of the endpoint displacement. -/
def endpointPointDisplacement (x : LiftDomain P) : C(Icc (0 : ℝ) T,U) :=
  pointPath P J L (D.endpointDisplacement P Y)
    (D.endpointDisplacement_orbit_contDiff P hQ hQ₁ Y hY) x

/-- Pointwise continuous representative of the endpoint coordinate. -/
def endpointPointCoordinate (x : LiftDomain P) : C(Icc (0 : ℝ) T,U) :=
  pointPath P J L (D.endpointCoordinate P Y)
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ Y hY) x

/-- Pointwise continuous representative of the endpoint acceleration. -/
def endpointPointAcceleration (x : LiftDomain P) : C(Icc (0 : ℝ) T,U) :=
  pointPath P J L (D.endpointAcceleration P Y)
    (D.endpointAcceleration_orbit_contDiff P hQ hQ₁ Y hY) x

/-- The pointwise displacement has the pointwise coordinate as its derivative. -/
private theorem endpointPointDisplacement_hasDerivWithinAt (x : LiftDomain P) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (extendPath T D.time_pos.le (D.endpointPointDisplacement P J L hQ hQ₁ Y hY x))
      (D.endpointPointCoordinate P J L hQ hQ₁ Y hY x t) (Icc (0 : ℝ) T) t :=
  pointPath_hasDerivWithinAt P J L T D.time_pos.le
    (D.endpointDisplacement P Y) (D.endpointCoordinate P Y)
    (D.endpointDisplacement_orbit_contDiff P hQ hQ₁ Y hY)
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ Y hY)
    (D.endpointDisplacement_hasDerivWithinAt P Y) x t

/-- The pointwise coordinate has the pointwise acceleration as its derivative. -/
private theorem endpointPointCoordinate_hasDerivWithinAt (x : LiftDomain P) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (extendPath T D.time_pos.le (D.endpointPointCoordinate P J L hQ hQ₁ Y hY x))
      (D.endpointPointAcceleration P J L hQ hQ₁ Y hY x t) (Icc (0 : ℝ) T) t :=
  pointPath_hasDerivWithinAt P J L T D.time_pos.le
    (D.endpointCoordinate P Y) (D.endpointAcceleration P Y)
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ Y hY)
    (D.endpointAcceleration_orbit_contDiff P hQ hQ₁ Y hY)
    (D.endpointCoordinate_hasDerivWithinAt P Y) x t

variable (hL : ∀ v : U, L (J v) = v)

include hL in
/-- The endpoint coordinate agrees almost everywhere with its pointwise representative. -/
private theorem endpointPointCoordinate_ae (t : Icc (0 : ℝ) T) :
    D.endpointCoordinate P Y t =ᵐ[liftMeasure P]
      fun x ↦ D.endpointPointCoordinate P J L hQ hQ₁ Y hY x t :=
  pointField_ae P J L (D.endpointCoordinate P Y)
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ Y hY) hL t

include hL in
/-- The endpoint acceleration agrees almost everywhere with its pointwise representative. -/
private theorem endpointPointAcceleration_ae (t : Icc (0 : ℝ) T) :
    D.endpointAcceleration P Y t =ᵐ[liftMeasure P]
      fun x ↦ D.endpointPointAcceleration P J L hQ hQ₁ Y hY x t :=
  pointField_ae P J L (D.endpointAcceleration P Y)
    (D.endpointAcceleration_orbit_contDiff P hQ hQ₁ Y hY) hL t

include hL in
/-- The pointwise displacement vanishes at time zero. -/
private theorem endpointPointDisplacement_initial (x : LiftDomain P) :
    D.endpointPointDisplacement P J L hQ hQ₁ Y hY x ⟨0,le_rfl,D.time_pos.le⟩ = 0 := by
  have he := pointField_eq P J L (D.endpointDisplacement P Y)
    (D.endpointDisplacement_orbit_contDiff P hQ hQ₁ Y hY) hL
    ⟨0,le_rfl,D.time_pos.le⟩ (fun _ ↦ (0 : U)) continuous_const
    (by rw [D.endpointDisplacement_initial P Y]; exact Lp.coeFn_zero U 2 (liftMeasure P))
  exact congrFun he x

include hL in
/-- The pointwise displacement at time `T` is the continuous terminal representative. -/
private theorem endpointPointDisplacement_terminal (f : LiftDomain P → U) (hf : Continuous f)
    (hrep : Y =ᵐ[liftMeasure P] f) (x : LiftDomain P) :
    D.endpointPointDisplacement P J L hQ hQ₁ Y hY x ⟨T,D.time_pos.le,le_rfl⟩ = f x := by
  have he := pointField_eq P J L (D.endpointDisplacement P Y)
    (D.endpointDisplacement_orbit_contDiff P hQ hQ₁ Y hY) hL
    ⟨T,D.time_pos.le,le_rfl⟩ f hf
    (by rw [D.endpointDisplacement_terminal P Y]; exact hrep)
  exact congrFun he x

include hL in
/-- The pointwise projected equation `Qᵀ Q ξ_tt = -2 Qᵀ Q_t ξ_t` at each label. -/
private theorem endpointPoint_projected_equation (x : LiftDomain P) (t : Icc (0 : ℝ) T) :
    gram (D.Q t x.1) (D.endpointPointAcceleration P J L hQ hQ₁ Y hY x t) =
      (D.Q t x.1).adjoint ((-2 : ℝ) • D.Q₁ t x.1
        (D.endpointPointCoordinate P J L hQ hQ₁ Y hY x t)) := by
  have hcQ : Continuous (fun x : LiftDomain P ↦ D.Q t x.1) :=
    (D.Q t).continuous.comp continuous_fst
  have hcQ₁ : Continuous (fun x : LiftDomain P ↦ D.Q₁ t x.1) :=
    (D.Q₁ t).continuous.comp continuous_fst
  have hcAdj : Continuous (fun x : LiftDomain P ↦ (D.Q t x.1).adjoint) :=
    (realAdjoint (U := U) (E := ℝ^3)).continuous.comp hcQ
  have hcv := pointField_continuous P J L (D.endpointCoordinate P Y)
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ Y hY) t
  have hca := pointField_continuous P J L (D.endpointAcceleration P Y)
    (D.endpointAcceleration_orbit_contDiff P hQ hQ₁ Y hY) t
  have he : (fun x : LiftDomain P ↦
      gram (D.Q t x.1) (D.endpointPointAcceleration P J L hQ hQ₁ Y hY x t)) =ᵐ[liftMeasure P]
      (fun x ↦ (D.Q t x.1).adjoint ((-2 : ℝ) • D.Q₁ t x.1
        (D.endpointPointCoordinate P J L hQ hQ₁ Y hY x t))) := by
    filter_upwards [D.endpoint_coordinate_equation_ae P Y t,
      D.endpointPointCoordinate_ae P J L hQ hQ₁ Y hY hL t,
      D.endpointPointAcceleration_ae P J L hQ hQ₁ Y hY hL t] with x hx hv ha
    simpa only [hv,ha] using hx
  exact congrFun (Measure.eq_of_ae_eq he (hcAdj.clm_apply (hcQ.clm_apply hca))
    (hcAdj.clm_apply ((hcQ₁.clm_apply hcv).const_smul (-2 : ℝ)))) x

include hL in
/-- The pointwise coordinate is the stationary history at the label. -/
private theorem endpointPointCoordinate_eq_label (f : LiftDomain P → U) (hf : Continuous f)
    (hrep : Y =ᵐ[liftMeasure P] f) (x : LiftDomain P) :
    D.endpointPointCoordinate P J L hQ hQ₁ Y hY x = D.labelCoordinate x.1 (f x) := by
  exact (Euler.FixedEndpointClassical.unique T D.time_pos.le (D.labelFrame x.1)
    (D.labelFrameDerivative x.1) (D.labelHessian x.1)
    D.lower D.lower_pos (D.labelFrame_lower x.1) (D.labelFrame_derivative x.1)
    D.potential D.potential_nonneg (D.labelHessian_upper x.1) D.small
    (D.labelFrameSecond x.1) D.time_pos (D.labelFrame_second_derivative x.1)
        (D.labelFrame_equation x.1)
    (f x) (D.endpointPointDisplacement P J L hQ hQ₁ Y hY x)
    (D.endpointPointCoordinate P J L hQ hQ₁ Y hY x)
    (D.endpointPointAcceleration P J L hQ hQ₁ Y hY x)
    (D.endpointPointDisplacement_hasDerivWithinAt P J L hQ hQ₁ Y hY x)
    (D.endpointPointCoordinate_hasDerivWithinAt P J L hQ hQ₁ Y hY x)
    (D.endpointPointDisplacement_initial P J L hQ hQ₁ Y hY hL x)
    (D.endpointPointDisplacement_terminal P J L hQ hQ₁ Y hY hL f hf hrep x)
    (D.endpointPoint_projected_equation P J L hQ hQ₁ Y hY hL x)).2

/-- The endpoint velocity at each point is the label velocity of the terminal representative. -/
theorem endpointVelocity_pointwise (f : LiftDomain P → U) (hf : Continuous f)
    (hrep : Y =ᵐ[liftMeasure P] f) (x : LiftDomain P) (t : Icc (0 : ℝ) T) :
    Euler.CylinderSmoothOrbit.pointField P (D.endpointVelocity P Y)
      (D.endpointVelocity_orbit_contDiff P hQ hQ₁ Y hY) t x =
      D.labelVelocity x.1 (f x) t := by
  -- Coordinates `J` with a left inverse `L`: the frame at time `0` and origin is injective.
  obtain ⟨J, L, hL⟩ : ∃ (J : U →L[ℝ] ℝ^3) (L : ℝ^3 →L[ℝ] U), ∀ v, L (J v) = v := by
    let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, D.time_pos.le⟩
    let J' : U →L[ℝ] ℝ^3 := D.Q t₀ 0
    have hker : LinearMap.ker (J' : U →ₗ[ℝ] ℝ^3) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
      have hb : D.lower * ‖v‖ ^ 2 ≤ ‖J' v‖ ^ 2 := D.lower_bound t₀ 0 v
      have hv' : J' v = 0 := hv
      rw [hv', norm_zero] at hb
      have h2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [D.lower_pos, sq_nonneg ‖v‖]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _)))
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
    exact ⟨J', LinearMap.toContinuousLinearMap g, fun v ↦ LinearMap.congr_fun hg v⟩
  have he : (fun x ↦ Euler.CylinderSmoothOrbit.pointField P (D.endpointVelocity P Y)
      (D.endpointVelocity_orbit_contDiff P hQ hQ₁ Y hY) t x) =ᵐ[liftMeasure P]
      (fun x ↦ D.Q t x.1 (D.endpointPointCoordinate P J L hQ hQ₁ Y hY x t)) := by
    filter_upwards [D.endpointVelocity_ae P Y t,
      D.endpointPointCoordinate_ae P J L hQ hQ₁ Y hY hL t,
      Euler.CylinderSmoothOrbit.pointField_ae P (D.endpointVelocity P Y)
        (D.endpointVelocity_orbit_contDiff P hQ hQ₁ Y hY) t] with x hx hv hp
    rw [← hp,hx,hv]
  have hevery := Measure.eq_of_ae_eq he
    (smoothField_continuous P _ (Euler.CylinderSmoothOrbit.pointField_smooth P
      (D.endpointVelocity P Y) (D.endpointVelocity_orbit_contDiff P hQ hQ₁ Y hY) t))
    (((D.Q t).continuous.comp continuous_fst).clm_apply
      (pointField_continuous P J L (D.endpointCoordinate P Y)
        (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ Y hY) t))
  rw [congrFun hevery x,D.endpointPointCoordinate_eq_label P J L hQ hQ₁ Y hY hL f hf hrep x]
  exact (D.labelVelocity_apply x.1 (f x) t).symm

end Euler.CylinderDirichlet.Coefficients

end

end
