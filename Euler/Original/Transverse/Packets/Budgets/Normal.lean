/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Forward.CoefficientGevrey

public import Euler.Original.Transverse.Packets.Budgets.Basic
public import Euler.Transverse.Packets.Data.CoefficientBounds

/-!
# Coefficient budgets for the joined pressure, potential and corrector

The pressure `π` of (3.29), the potential `Q_A` and the curl correction `C_A` of Lemma 3.2(b)
all involve the normal `m = F⁻ᵀm₀` and its derivatives. These coefficients are bounded from the
source data alone, and the budget radius dominates them.

## Main definitions

* `NormalBudget`: derivative bounds for `F⁻¹` and `M`, the scalar inverse radius and the radius
  guard for the corrector coefficients.
* `Budget.commonCost`: the sum of the velocity and derivative costs of a joined budget.

## Main results

* `NormalBudget.coefficient_bounds`: factorial bounds for the translated corrector coefficients.
* `NormalBudget.normal_bound`: factorial bounds for the moving normal `m`.
* `NormalBudget.pressure_radius`: the budget radius dominates the pressure coefficient radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.TransversePacketProvider
  Euler.TransversePacketProvider.Data Euler.Gevrey Euler.ParameterWordGevrey Euler.TimeLpGramGevrey
  Euler.TransverseBoundedFrame Euler.TransverseForwardCoefficientGevrey
  Euler.SourceCylinderTimeBounds
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Derivative bounds for the inverse deformation `F⁻¹` and the strain `M` with one constant and
one radius, the radius of the scalar inverse by `D_m = |m|²`, and the guard that `R` dominates
the corrector coefficient radius. -/
structure NormalBudget (D : Data U) (q : ℕ) (R : ℝ) where
  /-- The radius in the derivative bounds of `F⁻¹` and `M`. -/
  Rc : ℝ
  /-- The constant in the derivative bounds of `F⁻¹` and `M`. -/
  C : ℝ
  /-- The radius of the inverse `1 / D_m`. -/
  Ri : ℝ
  /-- The inverse-frame/strain derivative radius Rc is nonnegative. -/
  Rc_nonneg : 0 ≤ Rc
  /-- The inverse-frame/strain derivative amplitude C is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The Gram-inverse cost 2*gramCost(normalLower,C,1)*(Rc+1) fits the denominator inverse
  radius Ri. -/
  inverse_radius : 2*gramCost D.normalLower C 1*(Rc+1) ≤ Ri
  /-- Every order-n spatial derivative of the inverse frame is at most C*Rc^n*(n!)², uniformly
  in time and space. -/
  inverse_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.FInv.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C*majorant Rc 0 n
  /-- Every order-n spatial derivative of the strain is at most C*Rc^n*(n!)², uniformly in time
  and space. -/
  strain_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.M.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C*majorant Rc 0 n
  /-- The Fin 4 Sobolev radius of the corrector coefficients built from Rc and Ri fits R. -/
  radius : sobolevCoefficientRadius (Fin 4) (correctorCoefficientRadius Rc Ri) ≤ R

namespace NormalBudget

variable {D : Data U} {q : ℕ} {R : ℝ} (N : NormalBudget D q R)

/-- `Ri` is nonnegative. -/
theorem Ri_nonneg : 0 ≤ N.Ri :=
  (inverseRadius_bounds D.normalLower N.C N.Rc N.Ri D.normalLower_pos
        N.Rc_nonneg N.inverse_radius).1

/-- The radius of the corrector coefficients. -/
@[expose] def coefficientRadius : ℝ := correctorCoefficientRadius N.Rc N.Ri
/-- The amplitude of the corrector coefficients. -/
@[expose] def coefficientAmplitude : ℝ := correctorCoefficientAmplitude N.C N.Ri
/-- The amplitude of the corrector coefficients in the derivative-word block norm. -/
@[expose] def blockAmplitude : ℝ :=
    sobolevCoefficientAmplitude (Fin 4) q N.coefficientRadius N.coefficientAmplitude

/-- The translated normal coefficient has nonnegative radius and amplitude and the stated
factorial derivative bounds. -/
theorem coefficient_bounds :
    0 ≤ N.coefficientRadius ∧ 0 ≤ N.coefficientAmplitude ∧
    ∀ n a,
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        N.coefficientAmplitude*majorant N.coefficientRadius 0 n :=
  D.corrector_coefficient_bounds N.Rc N.C N.Ri N.Rc_nonneg N.C_nonneg N.Ri_nonneg
    N.inverse_radius N.inverse_bound N.strain_bound

/-- The block amplitude is nonnegative. -/
theorem blockAmplitude_nonneg : 0 ≤ N.blockAmplitude :=
  sobolevCoefficientAmplitude_nonneg q N.coefficientRadius N.coefficientAmplitude
    N.coefficient_bounds.1 N.coefficient_bounds.2.1

/-- Spatial derivatives of the normal field are bounded by the normal budget majorant. -/
theorem normal_bound (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (D.normal.field t : ℝ^3 → ℝ^3) x‖ ≤ N.C*majorant N.Rc 0 n :=
  normalCoefficient_derivative_bound D.m₀ D.FInv D.m₀_unit n _ (N.inverse_bound n) t x

/-- The budget radius dominates the coefficient radius used by the pressure. -/
theorem pressure_radius : sobolevCoefficientRadius (Fin 4) (4*N.Ri) ≤ R := by
  apply le_trans _ N.radius
  unfold sobolevCoefficientRadius correctorCoefficientRadius
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (le_max_left _ _))
  linarith [N.Rc_nonneg]

end NormalBudget

namespace Budget

variable [CompleteSpace U] {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : Budget D τ hτ hτT B ι q)

/-- The velocity cost is nonnegative. -/
theorem velocityCost_nonneg : 0 ≤ L.velocityCost := by
  have hC := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have ht := Euler.FixedEvolutionSobolev.traceCost_nonneg τ hτ.le
  unfold velocityCost
  positivity

/-- The derivative cost is nonnegative. -/
theorem derivativeCost_nonneg : 0 ≤ L.derivativeCost := by
  have hRi := (inverseRadius_bounds (D.tail τ hτ.le hτT).frameLower L.C₀ L.Rc L.Ri
    (D.tail τ hτ.le hτT).frameLower_pos L.Rc_nonneg L.forward_inverse).1
  have h0 := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have h1 := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₁ L.Rc_nonneg L.C₁_nonneg
  have ht := Euler.FixedEvolutionSobolev.traceCost_nonneg τ hτ.le
  have hb0 :=
      sobolevCoefficientAmplitude_nonneg (ι := ι) q (4 * L.Ri) L.C₀ (by positivity) L.C₀_nonneg
  have hb1 :=
      sobolevCoefficientAmplitude_nonneg (ι := ι) q (4 * L.Ri) L.C₁ (by positivity) L.C₁_nonneg
  have hC₀ := L.C₀_nonneg
  have hC₁ := L.C₁_nonneg
  have hbb := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)
    (by positivity) (by positivity)
  have hbf := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (3*L.Ri*L.C₀)
    (by positivity) (by positivity)
  unfold derivativeCost physicalCost coordinateCost
  positivity

/-- The sum of the velocity and derivative costs. -/
@[expose] def commonCost : ℝ := L.velocityCost+L.derivativeCost

/-- The common cost is nonnegative. -/
theorem commonCost_nonneg : 0 ≤ L.commonCost :=
    add_nonneg L.velocityCost_nonneg L.derivativeCost_nonneg
/-- The velocity cost is at most the common cost. -/
theorem velocityCost_le_common : L.velocityCost ≤ L.commonCost :=
    le_add_of_nonneg_right L.derivativeCost_nonneg
/-- The derivative cost is at most the common cost. -/
theorem derivativeCost_le_common : L.derivativeCost ≤ L.commonCost :=
    le_add_of_nonneg_left L.velocityCost_nonneg

end Budget
end Euler.TransversePacketJoin
