/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Dirichlet.Bounds.PhysicalBounds
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Coefficient budget for the affine-terminal inverse

`EndpointBudget` collects the coefficient estimates and radius guards needed for unit terminal data.
The affine forcing `2 Q_t (Y/T)` is bounded for unit data, so no terminal amplitude, derivative
shift or recursive grade appears in the radius conditions. The costs defined at the end are the
constants of the unit estimates in `Euler.Analysis.Cylinder.Endpoint.Bounds.UnitBounds`.

## Main definitions

* `endpointForcingCost`: the cost `6 · C₁' / T` of the affine forcing for unit terminal data, where
  `C₁'` is the Sobolev coefficient amplitude of the frame derivative
* `EndpointBudget`: coefficient estimates and radius guards for unit terminal data
* `EndpointBudget.coordinateCost`: the coordinate cost `T⁻¹ + traceCost T` for unit terminal data
* `EndpointBudget.velocityCost`: the velocity cost: three times the frame amplitude times the
  coordinate cost
* `EndpointBudget.derivativeCost`: the derivative cost, from the product rule
  `A_t = Q_t ξ_t + Q ξ_tt`

## Main results

* `EndpointBudget.strong_radius`: the time-uniform acceleration guard subsumes the L² guard
* `EndpointBudget.radius_bounds`: the budget radius dominates one and the Sobolev coefficient radius

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.Gevrey Euler.ParameterWordGevrey
  Euler.TransverseFixedSobolev Euler.FixedEvolutionSobolev Euler.TimeLpGramSobolev
open scoped ContDiff BoundedContinuousFunction

/-- The cost `6 · C₁' / T` of the affine forcing for unit terminal data, where `C₁'` is the Sobolev
coefficient amplitude of the frame derivative. -/
@[expose] def endpointForcingCost (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₁ : ℝ) : ℝ :=
  6*sobolevCoefficientAmplitude ι q Rc C₁*T⁻¹

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coefficient estimates and radius guards for unit terminal data. The weak
guard controls the history inverse; the uniform guard controls acceleration
after the time trace. It also implies the L² acceleration guard, so that weaker
condition is derived rather than stored independently. The coefficient amplitudes
are nonnegative by their zeroth-order estimates. -/
structure EndpointBudget (D : Coefficients T U E) (ι : Type*) [Fintype ι] (q : ℕ) where
  /-- Radius of the translation-derivative majorants of the coefficients. -/
  Rc : ℝ
  /-- Majorant amplitude of the frame `Q`. -/
  C₀ : ℝ
  /-- Majorant amplitude of the frame derivative `Q_t`. -/
  C₁ : ℝ
  /-- Output radius of the endpoint estimates. -/
  R : ℝ
  /-- The coefficient radius is nonnegative. -/
  Rc_nonneg : 0 ≤ Rc
  /-- The time horizon is at most one. -/
  time_le_one : T ≤ 1
  /-- The translation orbit of the frame is smooth. -/
  frame_smooth : ContDiff ℝ ∞ (translateCoefficientPath D.Q)
  /-- The translation orbit of the frame derivative is smooth. -/
  frameDerivative_smooth : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁)
  /-- Majorant bounds for all translation derivatives of the frame. -/
  frame_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q) a‖ ≤ C₀*majorant Rc 0 n
  /-- Majorant bounds for all translation derivatives of the frame derivative. -/
  frameDerivative_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q₁) a‖ ≤
      C₁*majorant Rc 0 n
  /-- Radius guard for the time-L² estimates of the forced inverse. -/
  weak_radius : 2*blockCost ι q T Rc C₀ C₁ D.lower (endpointForcingCost ι q T Rc C₁)*
    (sobolevCoefficientRadius ι Rc+1) ≤ R
  /-- Radius guard for the time-uniform acceleration estimate. -/
  uniform_radius : 2*gramBlockCost ι q D.lower Rc C₀
    (accelerationBlockAmplitude ι q Rc C₀ C₁ (endpointForcingCost ι q T Rc C₁) (traceCost T))*
      (sobolevCoefficientRadius ι Rc+1) ≤ R

namespace EndpointBudget

variable {D : Coefficients T U E} {ι : Type*} [Fintype ι] {q : ℕ} (L : EndpointBudget D ι q)

/-- At order zero the majorant is one, so the frame norm forces a nonnegative amplitude. -/
theorem C₀_nonneg : 0 ≤ L.C₀ := by
  simpa [majorant] using (norm_nonneg _).trans (L.frame_bound 0 0)

/-- The frame-derivative estimate likewise determines the sign of its amplitude. -/
theorem C₁_nonneg : 0 ≤ L.C₁ := by
  simpa [majorant] using (norm_nonneg _).trans (L.frameDerivative_bound 0 0)

/-- The time-uniform acceleration guard subsumes the L² guard. For `0 < T ≤ 1`,
the trace cost is at least one; the acceleration amplitude and Gram inverse cost
are increasing affine functions of that cost with nonnegative coefficients. -/
theorem strong_radius :
    2*gramBlockCost ι q D.lower L.Rc L.C₀
      (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁
        (endpointForcingCost ι q T L.Rc L.C₁) 1)*
      (sobolevCoefficientRadius ι L.Rc+1) ≤ L.R := by
  have htrace : 1 ≤ traceCost T := by
    have hs : Real.sqrt T ≤ 1 := Real.sqrt_le_one.mpr L.time_le_one
    have hi : 1 ≤ T⁻¹ * Real.sqrt T := by
      rw [mul_comm, ← div_eq_mul_inv]
      apply (le_div_iff₀ D.time_pos).mpr
      nlinarith [Real.sq_sqrt D.time_pos.le, Real.sqrt_nonneg T]
    unfold traceCost
    linarith [Real.sqrt_nonneg T]
  have hA := sobolevCoefficientAmplitude_nonneg (ι := ι)
    q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have hB := sobolevCoefficientAmplitude_nonneg (ι := ι)
    q L.Rc L.C₁ L.Rc_nonneg L.C₁_nonneg
  have hacc :
      accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁
        (endpointForcingCost ι q T L.Rc L.C₁) 1 ≤
      accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁
        (endpointForcingCost ι q T L.Rc L.C₁) (traceCost T) := by
    unfold accelerationBlockAmplitude
    gcongr
  have hcost := sobolevInverseCost_nonneg D.lower⁻¹
    (sobolevCoefficientAmplitude ι q L.Rc (3*L.C₀^2))
    (inv_nonneg.mpr D.lower_pos.le)
    (sobolevCoefficientAmplitude_nonneg q L.Rc (3*L.C₀^2) L.Rc_nonneg (by positivity)) q
  apply le_trans _ L.uniform_radius
  have hr := sobolevCoefficientRadius_nonneg (ι := ι) L.Rc L.Rc_nonneg
  unfold gramBlockCost inverseBlockCost
  gcongr

/-- The forcing cost is nonnegative. -/
theorem forcingCost_nonneg : 0 ≤ endpointForcingCost ι q T L.Rc L.C₁ :=
  mul_nonneg (mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg q L.Rc L.C₁ L.Rc_nonneg L.C₁_nonneg))
      (inv_nonneg.mpr D.time_pos.le)

/-- The budget radius dominates one and the Sobolev coefficient radius. -/
theorem radius_bounds : 1 ≤ L.R ∧ sobolevCoefficientRadius ι L.Rc ≤ L.R :=
  weak_radius_bounds ι q T L.Rc L.C₀ L.C₁ D.lower
    (endpointForcingCost ι q T L.Rc L.C₁) L.R D.time_pos.le L.Rc_nonneg
    L.C₀_nonneg L.C₁_nonneg L.forcingCost_nonneg L.weak_radius

/-- The coordinate cost `T⁻¹ + traceCost T` for unit terminal data. -/
@[expose] def coordinateCost (_L : EndpointBudget D ι q) : ℝ := T⁻¹+traceCost T
/-- The velocity cost: three times the frame amplitude times the coordinate cost. -/
@[expose] def velocityCost : ℝ := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*L.coordinateCost
/-- The derivative cost, from the product rule `A_t = Q_t ξ_t + Q ξ_tt`. -/
@[expose] def derivativeCost : ℝ := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*L.coordinateCost+
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

/-- The coordinate cost is nonnegative. -/
theorem coordinateCost_nonneg : 0 ≤ L.coordinateCost :=
  add_nonneg (inv_nonneg.mpr D.time_pos.le) (traceCost_nonneg T D.time_pos.le)

end EndpointBudget
end Euler.CylinderDirichlet.Coefficients
