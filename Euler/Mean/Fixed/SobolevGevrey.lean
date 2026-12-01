/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Time.Lp.Coefficient.Gevrey
import Euler.Mean.Fixed.CoefficientGevrey
import Euler.Mean.Translation.Gram.Inverse

public import Euler.Mean.Translation.Gevrey
public import Euler.Analysis.Parameters.Sobolev.Gevrey.Basic
public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient
import Euler.Analysis.Parameters.Sobolev.Product.Gevrey
public import Euler.Mean.Fixed.SpaceInverse
public import Euler.Mean.Translation.Operator
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Fixed-order Sobolev bounds for the mean inverse

The one-shift Gevrey estimate of Lemma 3.2 holds for the mean solution in a fixed base Sobolev
order. Input and output use the same ordered spatial words, the same base order and the same radius.
Only the coefficient estimates are converted from tensor bounds, and their finite Sobolev cost is
paid once, before the inverse recurrence is applied.

## Main definitions

* `operatorBlockAmplitude`: the operator amplitude in base order `q`.
* `forcingBlockAmplitude`: the forcing amplitude in base order `q`.

## Main results

* `solution_translation_block_gevrey`: the one-shift Gevrey estimate for the mean solution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.MeanFixedSobolevGevrey

open Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
  Euler.MeanTimeTranslation Euler.MeanOperatorTranslation Euler.MeanFixedSpaceInverse
  Euler.MeanFixedTranslation Euler.MeanTranslatedInverse Euler.MeanFixedCoefficientRegularity
  Euler.MeanFixedCoefficientGevrey Euler.MeanTranslatedGevrey Euler.CoerciveProjection Euler.Gevrey
  Euler.OperatorGevreyCalculus Euler.TransverseGramInverse Euler.ParameterWordGevrey
  Euler.TimeLpCoefficientGevrey
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the adjoint and inverse estimates.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- The amplitude of the Gevrey bound for the fixed mean operator in the base Sobolev order `q`,
depending only on `T` and the coefficient bounds. -/
@[expose] def operatorBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ)
    (T Rc CF CF₁ CA L : ℝ) : ℝ :=
  sobolevCoefficientAmplitude ι q Rc (operatorAmplitude T CF CF₁ CA L)

/-- The amplitude of the Gevrey bound for the forcing pullback `-Pᵀ f` in the base Sobolev order
`q`. -/
@[expose] def forcingBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ)
    (T Rc CF CF₁ Cf : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q Rc (T*(T*CF₁+CF))*Cf

/-- Gevrey bound `T (T C_{F₁} + C_F) · majorant Rc 0 n` for the forcing pullback operator `-Pᵀ`,
where `P` is the fixed primitive. -/
private theorem forcingOperator_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : ℝ) (hT : 0 ≤ T)
    (F F₁ : P → C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    (Rc CF CF₁ : ℝ) (hRc : 0 ≤ Rc) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF * majorant Rc 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁ * majorant Rc 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ -(fixedMeanPrimitive T hT (F y) (F₁ y)).adjoint) x‖ ≤
      (T*(T*CF₁+CF))*majorant Rc 0 n := by
  have hD := contDiff_fixedMeanDerivative T hT F F₁ hF hF₁
  have hJ := contDiff_fixedMeanPrimitive T hT F F₁ hF hF₁
  have hD0 : 0 ≤ T*CF₁+CF := by positivity
  have hJb (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun z ↦ fixedMeanPrimitive T hT (F z) (F₁ z)) y‖ ≤
        (T*(T*CF₁+CF))*majorant Rc 0 k :=
    primitive_comp_bound T hT (fun z ↦ fixedMeanDerivative T hT (F z) (F₁ z)) hD
      Rc (T*CF₁+CF) hRc hD0 0
      (fixedMeanDerivative_bound T hT F F₁ hF hF₁ Rc CF CF₁ hRc hCF hCF₁ 0 hFb hF₁b) k y
  exact neg_bound (fun y ↦ (fixedMeanPrimitive T hT (F y) (F₁ y)).adjoint)
    Rc (T*(T*CF₁+CF)) 0
    (adjoint_bound (fun y ↦ fixedMeanPrimitive T hT (F y) (F₁ y)) hJ
      Rc (T*(T*CF₁+CF)) hRc (by positivity) 0 hJb) n x

variable {ι : Type*} [Fintype ι]
  (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L c : ℝ)
  (hc : 0 < c)
  (hcoercive : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ)

include hd in
/-- One-shift Gevrey estimate of Lemma 3.2 for the mean solution in base order `q`: if the forcing
has blocks at most `C_f · majorant R d n` and the radius condition holds, the solution has blocks at
most `majorant R (d + 1) n`. The mean form is assumed to be its momentum form (`hmom`), which
holds under the Jacobi equation, so only `F`, `F₁` and the boundary operator `A` need bounds. -/
theorem solution_translation_block_gevrey
    (hmom : fixedMeanOperator T hT F F₁ H M0 A L = meanMomentumOperator T hT F F₁ A L)
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hA : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translateOperator a A))
    (f : TimeLp T L2) (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f))
    (Rc R M CF CF₁ CA Cf : ℝ)
    (hRc : 0 ≤ Rc)
    (hM : 1 ≤ M)
    (hMC : sobolevInverseCost c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CA L) q*
      operatorBlockAmplitude ι q T Rc CF CF₁ CA L ≤ M)
    (hMD : sobolevInverseCost c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CA L) q*
      forcingBlockAmplitude ι q T Rc CF CF₁ Cf ≤ M)
    (hR : 2*M*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤
      CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F₁) a‖ ≤
      CF₁*majorant Rc 0 n)
    (hAb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translateOperator b A) a‖ ≤
      CA*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation T b f) n a ≤
      Cf*majorant R d n)
    (n : ℕ) (x : ℝ^3) :
    block directions q (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
        (-(fixedMeanPrimitive T hT F F₁).adjoint f))) n x ≤ majorant R (d+1) n := by
  let O := fun a : ℝ^3 ↦ translatedMeanOperator T hT a F F₁ H M0 A L
  let J := fun a : ℝ^3 ↦ -(translatedMeanPrimitive T hT a F F₁).adjoint
  let u := fun a : ℝ^3 ↦ timeSolenoidalTranslation T a
    (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
      (-(fixedMeanPrimitive T hT F F₁).adjoint f))
  let g := fun a : ℝ^3 ↦ J a (timeTranslation T a f)
  have hm0 : majorant Rc 0 0 = 1 := by simp [majorant]
  have key : ∀ {C N : ℝ}, N ≤ C * majorant Rc 0 0 → 0 ≤ N → 0 ≤ C := fun h hN ↦ by
    rw [hm0, mul_one] at h; exact hN.trans h
  have hCF : 0 ≤ CF := key (hFb 0 0) (norm_nonneg _)
  have hCF₁ : 0 ≤ CF₁ := key (hF₁b 0 0) (norm_nonneg _)
  have hCA : 0 ≤ CA := key (hAb 0 0) (norm_nonneg _)
  have hOeq : O = fun a : ℝ^3 ↦ meanMomentumOperator T hT (translatePath T a F)
      (translatePath T a F₁) (translateOperator a A) L :=
    funext fun a ↦ translatedMeanOperator_eq_momentum T hT a F F₁ H M0 A L hmom
  have hO : ContDiff ℝ ∞ O :=
    (congrArg (fun G : ℝ^3 → TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace ↦
      ContDiff ℝ ∞ G) hOeq).mpr
      (contDiff_meanMomentumOperator T hT (fun a ↦ translatePath T a F)
        (fun a ↦ translatePath T a F₁) (fun a ↦ translateOperator a A) L hF hF₁ hA)
  have hOb (k a) : ‖iteratedFDeriv ℝ k O a‖ ≤
      operatorAmplitude T CF CF₁ CA L*majorant Rc 0 k :=
    (congrArg (fun G : ℝ^3 → TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace ↦
      ‖iteratedFDeriv ℝ k G a‖) hOeq).trans_le
      (meanMomentumOperator_bound T hT (fun a ↦ translatePath T a F)
        (fun a ↦ translatePath T a F₁) (fun a ↦ translateOperator a A) L hF hF₁ hA
        Rc CF CF₁ CA hRc hCF hCF₁ hCA hFb hF₁b hAb k a)
  -- The operator identities are no longer needed, and arithmetic tactics should not scan them.
  clear hOeq hmom
  have hCf : 0 ≤ Cf := by
    have hr : 0 ≤ sobolevCoefficientRadius ι Rc := sobolevCoefficientRadius_nonneg Rc hRc
    have hRpos : 0 < R := by nlinarith
    have hmaj : 0 < majorant R d 0 := by unfold majorant; positivity
    exact nonneg_of_mul_nonneg_left ((block_nonneg directions q _ 0 x).trans (hfb 0 x)) hmaj
  have hJ0 : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatedMeanPrimitive T hT a F F₁) :=
    contDiff_fixedMeanPrimitive T hT (fun a ↦ translatePath T a F)
        (fun a ↦ translatePath T a F₁) hF hF₁
  have hJ : ContDiff ℝ ∞ J :=
    ((realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hJ0).neg
  have hu : ContDiff ℝ ∞ u :=
      solution_translation_contDiff T hT F F₁ H M0 A L c hc hcoercive f hO hJ0 hf
  have hg : ContDiff ℝ ∞ g := hJ.clm_apply hf
  have heq (a : ℝ^3) : O a (u a) = g a := by
    dsimp only [u]
    exact (congrArg (O a)
      (translatedMeanSolver_covariance T hT F F₁ H M0 A L c hc hcoercive a f).symm).trans
        (operator_inverse_apply (O a) c hc
          (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive) _)
  have hJb (k a) : ‖iteratedFDeriv ℝ k J a‖ ≤ (T*(T*CF₁+CF))*majorant Rc 0 k :=
    forcingOperator_bound T hT (fun a ↦ translatePath T a F) (fun a ↦ translatePath T a F₁)
      hF hF₁ Rc CF CF₁ hRc hCF hCF₁ hFb hF₁b k a
  have hO0 := operatorAmplitude_nonneg T CF CF₁ CA L hT hCA
  have hOA0 : 0 ≤ operatorBlockAmplitude ι q T Rc CF CF₁ CA L :=
    sobolevCoefficientAmplitude_nonneg q Rc _ hRc hO0
  have hD0 : 0 ≤ forcingBlockAmplitude ι q T Rc CF CF₁ Cf :=
    mul_nonneg (mul_nonneg (by norm_num)
      (sobolevCoefficientAmplitude_nonneg q Rc _ hRc (by positivity))) hCf
  have hr₀ : 0 ≤ sobolevCoefficientRadius ι Rc := sobolevCoefficientRadius_nonneg Rc hRc
  have hrR : sobolevCoefficientRadius ι Rc ≤ R := by nlinarith
  have hbO (k a) := coefficientBlock_of_tensor_bound directions hd q O hO Rc _ hRc hO0 hOb k a
  have hgb (k a) : block directions q g k a ≤
      forcingBlockAmplitude ι q T Rc CF CF₁ Cf*majorant R d k :=
    block_clm_apply_gevrey_of_tensor_bound directions hd q J (fun a ↦ timeTranslation T a f)
      hJ hf Rc R (T*(T*CF₁+CF)) Cf hRc hrR (by positivity) hCf hJb d hfb k a
  apply block_inverse_gevrey directions q O u g hO hu hg heq
    (translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive)
    (fun a v ↦ inverse_operator_apply (O a) c hc
      (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive) v)
    c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CA L)
    (operatorBlockAmplitude ι q T Rc CF CF₁ CA L)
    (forcingBlockAmplitude ι q T Rc CF CF₁ Cf) M (sobolevCoefficientRadius ι Rc) R
    hM hMC hMD hr₀ hR
    (translatedMeanInverse_norm T hT F F₁ H M0 A L c hc hcoercive)
    (baseSize_of_tensor_bound directions hd q O hO Rc _ hRc hO0 hOb) _ d hgb n x
  intro j a
  simpa only [majorant, Nat.add_zero, operatorBlockAmplitude] using hbO (j+1) a

end Euler.MeanFixedSobolevGevrey
