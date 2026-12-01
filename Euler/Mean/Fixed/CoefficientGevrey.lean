/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
public import Euler.Mean.Fixed.CoefficientRegularity
import Euler.Analysis.Time.Lp.Coefficient.Gevrey
import Euler.Mean.Variational.FormGevrey

/-!
# Coefficient bounds for the fixed mean inverse

The fixed mean operator depends on the coefficients `F`, `F₁ = F_t` and the boundary operator
through bounded linear constructions. Each construction preserves the factorial radius and
derivative shift of a Gevrey bound, and costs a polynomial amplitude in `T` and the coefficient
bounds. Those amplitudes are explicit for the frame restriction, the derivative map, the whole
operator and the forcing pullback. The operator is bounded in its momentum form
`meanMomentumOperator`, so the pressure Hessian `H` and the initial gradient `M(0)` need no bound.

## Main results

* `fixedMeanDerivative_bound`: Gevrey bound for the fixed derivative map.
* `meanMomentumOperator_bound`: Gevrey bound for the momentum form of the fixed mean operator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanFixedCoefficientGevrey

open Set ContinuousLinearMap Euler.TimeLp Euler.TerminalTimePrimitive EulerMeanSolenoidal
  Euler.MeanVariationalInverse Euler.MeanFixedSpaceInverse Euler.MeanFixedCoefficientRegularity
  Euler.TimeLpCoefficientMap Euler.TimeLpCoefficientGevrey Euler.OperatorGevreyCalculus
  Euler.MeanFormGevrey Euler.Gevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : P → C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (M0 A : P → L2 →L[ℝ] L2) (L : ℝ)

/-- Restricting a frame family to the solenoidal space keeps its Gevrey bound `C · majorant r d n`.
-/
theorem solenoidalFrame_bound (hF : ContDiff ℝ ∞ F)
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C * majorant r d n) (n : ℕ) (x : P) :
    letI : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
    letI : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
    letI : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
    ‖iteratedFDeriv ℝ n (fun p ↦ solenoidalFrame T (F p)) x‖ ≤ C*majorant r d n :=
  contraction_bound (P := P) (E := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (F := C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2))
    (framePathRestriction T) (framePathRestriction_norm T) F hF r C hr hC d hb n x

/-- Gevrey bound `(T C_{F₁} + C_F) · majorant r d n` for the fixed derivative map, from Gevrey
bounds on `F` and `F₁`. -/
theorem fixedMeanDerivative_bound (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    (r CF CF₁ : ℝ) (hr : 0 ≤ r) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (d : ℕ)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF * majorant r d n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁ * majorant r d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p ↦ fixedMeanDerivative T hT (F p) (F₁ p)) x‖ ≤
      (T*CF₁+CF)*majorant r d n :=
  productDerivative_bound T hT (fun p ↦ solenoidalFrame T (F p))
    (fun p ↦ solenoidalFrame T (F₁ p)) (contDiff_solenoidalFrame T F hF)
    (contDiff_solenoidalFrame T F₁ hF₁) r CF CF₁ hr hCF hCF₁ d
    (solenoidalFrame_bound T F hF r CF hr hCF d hFb)
    (solenoidalFrame_bound T F₁ hF₁ r CF₁ hr hCF₁ d hF₁b) n x

/-- Gevrey bound for the momentum form of the mean problem with amplitude
`3 (T C_{F₁} + C_F)² (1 + 3 T |L| C_A)`, from Gevrey bounds on `F`, `F₁` and `A`. No bound on `H`
or on `M(0)` enters. -/
theorem meanMomentumOperator_bound
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁) (hA : ContDiff ℝ ∞ A)
    (r CF CF₁ CA : ℝ) (hr : 0 ≤ r) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCA : 0 ≤ CA)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF * majorant r 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁ * majorant r 0 n)
    (hAb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ CA * majorant r 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p ↦ meanMomentumOperator T hT (F p) (F₁ p) (A p) L) x‖ ≤
      (3*(T*CF₁+CF)^2*(1+3*T*(|L| *CA))) * majorant r 0 n := by
  have hD := contDiff_fixedMeanDerivative T hT F F₁ hF hF₁
  have hZ := contDiff_fixedMeanPrimitive T hT F F₁ hF hF₁
  have hR : ContDiff ℝ ∞ (fun p ↦ fixedMeanTrace T hT (F p) (F₁ p)) :=
    contDiff_const.clm_comp hD
  have hD0 : 0 ≤ T*CF₁+CF := add_nonneg (mul_nonneg hT hCF₁) hCF
  have hDb := fixedMeanDerivative_bound T hT F F₁ hF hF₁ r CF CF₁ hr hCF hCF₁ 0 hFb hF₁b
  have hZb (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun p ↦ fixedMeanPrimitive T hT (F p) (F₁ p)) y‖ ≤
        (T*(T*CF₁+CF))*majorant r 0 k :=
    primitive_comp_bound T hT (fun p ↦ fixedMeanDerivative T hT (F p) (F₁ p)) hD
      r (T*CF₁+CF) hr hD0 0 hDb k y
  have hRb (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun p ↦ fixedMeanTrace T hT (F p) (F₁ p)) y‖ ≤
        (Real.sqrt T*(T*CF₁+CF))*majorant r 0 k :=
    (clm_comp_const_left_bound (initialTrace (E := L2) T hT)
      (fun p ↦ fixedMeanDerivative T hT (F p) (F₁ p)) hD r (T*CF₁+CF) hr hD0 0 hDb k y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (initialTrace_norm_le (E := L2) T hT) hD0)
        (majorant_nonneg r hr 0 k))
  have hb := momentumForm_bound
    (fun p ↦ fixedMeanDerivative T hT (F p) (F₁ p))
    (fun p ↦ timeMultiplier T hT (solenoidalFrame T (F p)))
    (fun p ↦ fixedMeanPrimitive T hT (F p) (F₁ p))
    (fun p ↦ timeMultiplier T hT (solenoidalFrame T (F₁ p)))
    (fun p ↦ fixedMeanTrace T hT (F p) (F₁ p)) A L hD
    (contDiff_timeMultiplier T hT (fun p ↦ solenoidalFrame T (F p))
      (contDiff_solenoidalFrame T F hF)) hZ
    (contDiff_timeMultiplier T hT (fun p ↦ solenoidalFrame T (F₁ p))
      (contDiff_solenoidalFrame T F₁ hF₁)) hR hA
    r (T*CF₁+CF) CF (T*(T*CF₁+CF)) CF₁ (Real.sqrt T*(T*CF₁+CF)) CA hr hD0 hCF
    (mul_nonneg hT hD0) hCF₁ (mul_nonneg (Real.sqrt_nonneg T) hD0) hCA hDb
    (timeMultiplier_bound T hT (fun p ↦ solenoidalFrame T (F p))
      (contDiff_solenoidalFrame T F hF) r CF hr hCF 0
      (solenoidalFrame_bound T F hF r CF hr hCF 0 hFb)) hZb
    (timeMultiplier_bound T hT (fun p ↦ solenoidalFrame T (F₁ p))
      (contDiff_solenoidalFrame T F₁ hF₁) r CF₁ hr hCF₁ 0
      (solenoidalFrame_bound T F₁ hF₁ r CF₁ hr hCF₁ 0 hF₁b)) hRb hAb n x
  have hs : Real.sqrt T*Real.sqrt T = T := Real.mul_self_sqrt hT
  have he : 3*(T*CF₁+CF)*CF+3*(T*(T*CF₁+CF))*CF₁+
      |L| *(3*(Real.sqrt T*(T*CF₁+CF))*(3*CA*(Real.sqrt T*(T*CF₁+CF)))) =
      3*(T*CF₁+CF)^2*(1+3*T*(|L| *CA)) := by
    linear_combination (9*|L| *CA*(T*CF₁+CF)^2)*hs
  exact hb.trans_eq (congrArg (fun c : ℝ ↦ c*majorant r 0 n) he)

end Euler.MeanFixedCoefficientGevrey
