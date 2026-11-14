/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Variational.Operator
public import Euler.Analysis.Hilbert.Coercive.Transport
public import Euler.Analysis.Gevrey.OperatorGevreyCalculus

/-!
# Factorial bounds for the mean variational form

Iterated Fréchet derivatives of the variational form (3.21) in the translation parameter satisfy
factorial bounds. The initial trace operator enters through its operator norm, as does the time
primitive. The coefficient amplitudes stay outside the factorial radius, so the bounds compose with
the inverse recurrence of Lemma 3.2.

## Main definitions

* `baseAmplitude`: the amplitude of the variational form.

## Main results

* `meanOperator_contDiff`: the form is smooth in its coefficient operators.
* `pullbackMeanOperator_bound`: the factorial bound of the fixed-space operator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4 and 8.
-/

public section

noncomputable section

namespace Euler.MeanFormGevrey

open ContinuousLinearMap InnerProductSpace Euler.Gevrey Euler.MeanVariationalOperator
  Euler.HilbertCoerciveTransport Euler.OperatorGevreyCalculus Euler.TransverseGramInverse
open scoped ContDiff

variable {P V W X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

variable (J : W →L[ℝ] W) (R : W →L[ℝ] X)
  (H : P → W →L[ℝ] W) (C : P → X →L[ℝ] X)

/-- The full physical form is a smooth polynomial in its coefficient operators. -/
private theorem meanOperator_contDiff {n : ℕ∞ω} (hH : ContDiff ℝ n H) (hC : ContDiff ℝ n C) :
    ContDiff ℝ n (fun p ↦ meanOperator J R (H p) (C p)) :=
  (contDiff_const.sub (contDiff_const.clm_comp (hH.clm_comp contDiff_const))).add
    (contDiff_const.clm_comp (hC.clm_comp contDiff_const))

/-- A polynomial amplitude for the original kinetic, potential, and boundary form. -/
@[expose] def baseAmplitude (CH CC : ℝ) : ℝ := 1+‖J‖^2*CH+‖R‖^2*CC

omit [CompleteSpace W] [CompleteSpace X] in
/-- The base amplitude of the variational form is nonnegative. -/
private theorem baseAmplitude_nonneg (CH CC : ℝ) (hCH : 0 ≤ CH) (hCC : 0 ≤ CC) :
    0 ≤ baseAmplitude J R CH CC := by unfold baseAmplitude; positivity

/-- The physical mean operator has the stated all-order factorial bound. -/
private theorem meanOperator_bound (hH : ContDiff ℝ ∞ H) (hC : ContDiff ℝ ∞ C)
    (r CH CC : ℝ) (hr : 0 ≤ r) (hCH : 0 ≤ CH) (hCC : 0 ≤ CC)
    (hHb : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH * majorant r 0 n)
    (hCb : ∀ n x, ‖iteratedFDeriv ℝ n C x‖ ≤ CC * majorant r 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p ↦ meanOperator J R (H p) (C p)) x‖ ≤
      baseAmplitude J R CH CC * majorant r 0 n := by
  have hHJ := clm_comp_const_right_bound H J hH r CH hr hCH 0 hHb
  have hJHJ : ∀ k y,
      ‖iteratedFDeriv ℝ k (fun p ↦ J.adjoint.comp ((H p).comp J)) y‖ ≤
        (‖J‖^2*CH) * majorant r 0 k := by
    intro k y
    have h := clm_comp_const_left_bound J.adjoint (fun p ↦ (H p).comp J)
      (hH.clm_comp contDiff_const) r (‖J‖*CH) hr (mul_nonneg (norm_nonneg _) hCH) 0 hHJ k y
    simpa only [LinearIsometryEquiv.norm_map, pow_two, mul_assoc] using h
  have hCR := clm_comp_const_right_bound C R hC r CC hr hCC 0 hCb
  have hRCR : ∀ k y,
      ‖iteratedFDeriv ℝ k (fun p ↦ R.adjoint.comp ((C p).comp R)) y‖ ≤
        (‖R‖^2*CC) * majorant r 0 k := by
    intro k y
    have h := clm_comp_const_left_bound R.adjoint (fun p ↦ (C p).comp R)
      (hC.clm_comp contDiff_const) r (‖R‖*CC) hr (mul_nonneg (norm_nonneg _) hCC) 0 hCR k y
    simpa only [LinearIsometryEquiv.norm_map, pow_two, mul_assoc] using h
  have hId :=
      const_bound (P := P) (ContinuousLinearMap.id ℝ W) r 1 hr
          (norm_id_le : ‖ContinuousLinearMap.id ℝ W‖ ≤ 1)
  have hsub := sub_bound (fun _ : P ↦ ContinuousLinearMap.id ℝ W)
    (fun p ↦ J.adjoint.comp ((H p).comp J)) contDiff_const
    (contDiff_const.clm_comp (hH.clm_comp contDiff_const)) r 1 (‖J‖^2*CH) 0 hId hJHJ
  exact add_bound
    (fun p ↦ ContinuousLinearMap.id ℝ W-J.adjoint.comp ((H p).comp J))
    (fun p ↦ R.adjoint.comp ((C p).comp R))
    (contDiff_const.sub (contDiff_const.clm_comp (hH.clm_comp contDiff_const)))
    (contDiff_const.clm_comp (hC.clm_comp contDiff_const))
    r (1+‖J‖^2*CH) (‖R‖^2*CC) 0 hsub hRCR n x

variable (D : P → V →L[ℝ] W)

/-- The full fixed-space mean operator obeys a polynomial factorial bound. -/
theorem pullbackMeanOperator_bound
    (hD : ContDiff ℝ ∞ D) (hH : ContDiff ℝ ∞ H) (hC : ContDiff ℝ ∞ C)
    (r CD CH CC : ℝ) (hr : 0 ≤ r) (hCD : 0 ≤ CD) (hCH : 0 ≤ CH) (hCC : 0 ≤ CC)
    (hDb : ∀ n x, ‖iteratedFDeriv ℝ n D x‖ ≤ CD * majorant r 0 n)
    (hHb : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH * majorant r 0 n)
    (hCb : ∀ n x, ‖iteratedFDeriv ℝ n C x‖ ≤ CC * majorant r 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p ↦ transportedOperator (D p) (meanOperator J R (H p) (C p))) x‖ ≤
      (9*CD^2*baseAmplitude J R CH CC) * majorant r 0 n := by
  have hB := meanOperator_contDiff J R H C hH hC
  have hBb := meanOperator_bound J R H C hH hC r CH CC hr hCH hCC hHb hCb
  have hB0 := baseAmplitude_nonneg J R CH CC hCH hCC
  have hBD : ∀ k y,
      ‖iteratedFDeriv ℝ k (fun p ↦ (meanOperator J R (H p) (C p)).comp (D p)) y‖ ≤
        (3*baseAmplitude J R CH CC*CD) * majorant r 0 k := by
    intro k y
    simpa only [Nat.zero_add] using clm_comp_bound
      (fun p ↦ meanOperator J R (H p) (C p)) D hB hD r (baseAmplitude J R CH CC) CD
      hr hB0 hCD 0 0 hBb hDb k y
  have hDa := (realAdjoint (U := V) (E := W)).contDiff.comp hD
  have hDab := adjoint_bound D hD r CD hr hCD 0 hDb
  have h := clm_comp_bound (fun p ↦ (D p).adjoint)
    (fun p ↦ (meanOperator J R (H p) (C p)).comp (D p)) hDa (hB.clm_comp hD)
    r CD (3*baseAmplitude J R CH CC*CD) hr hCD (by positivity) 0 0 hDab hBD n x
  calc
    _ ≤ (3*CD*(3*baseAmplitude J R CH CC*CD)) * majorant r 0 n := by
      simpa only [transportedOperator, Nat.zero_add] using h
    _ = _ := by ring

end Euler.MeanFormGevrey
