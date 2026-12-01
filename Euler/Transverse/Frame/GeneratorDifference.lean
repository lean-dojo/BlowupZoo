/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Energy.Coercivity.CoerciveEndpointBounds

public import Euler.Transverse.Forward.Inverse
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Size and sensitivity of the transverse generator

The forward equation (3.30) reads `a_t = C a + K_R⁻¹ R⊥ᵀFᵀ f` with generator
`C = -2 K_R⁻¹ R⊥ᵀFᵀF_tR⊥`. The proof of Lemma 3.2(b) writes (3.30) as `a_t + C a = D f`, so its
`C` is the negative of this generator. The norm of the generator, and the difference of two
generators, are bounded by the frame bounds and the lower Gram bound.

## Main definitions

* `Euler.TransverseGeneratorDifference.generatorDifferenceCost`: the bound on the difference of
  two generators.

## Main results

* `Euler.TransverseGeneratorDifference.gram_sub_norm_le`,
  `Euler.TransverseGeneratorDifference.gramInverse_sub_norm_le`: Lipschitz bounds for `Q ↦ QᵀQ`
  and its inverse.
* `Euler.TransverseGeneratorDifference.generator_norm_le`: `‖C‖ ≤ 2 c⁻¹ q r`.
* `Euler.TransverseGeneratorDifference.generator_sub_norm_le`: two generators differ by at most
  `Euler.TransverseGeneratorDifference.generatorDifferenceCost`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7, 8.3 and 8.4.
-/

public section

noncomputable section


namespace Euler.TransverseGeneratorDifference

open Set ContinuousLinearMap InnerProductSpace Euler.TransverseGramInverse
  Euler.TransverseForwardInverse Euler.CoerciveEndpointBounds Euler.CoerciveProjection

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Two Gram operators differ by at most `2q ‖A - B‖` when both frames have norm at most `q`. -/
private theorem gram_sub_norm_le (A B : U →L[ℝ] E) (q : ℝ)
    (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) :
    ‖gram A - gram B‖ ≤ 2 * q * ‖A - B‖ := by
  have had : ‖A.adjoint-B.adjoint‖ = ‖A-B‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  apply (norm_comp_sub_le A.adjoint B.adjoint A B).trans
  rw [had, LinearIsometryEquiv.norm_map]
  exact (add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _))).trans_eq (by ring)

/-- Two Gram inverses with lower bound `c` differ by at most `2c⁻² q ‖A - B‖`. -/
private theorem gramInverse_sub_norm_le (A B : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hA : ∀ u, c * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ ‖B u‖ ^ 2)
    (q : ℝ) (hAn : ‖A‖ ≤ q) (hBn : ‖B‖ ≤ q) :
    ‖gramInverse A c hc hA - gramInverse B c hc hB‖ ≤
      2 * (c⁻¹) ^ 2 * q * ‖A - B‖ := by
  have hh := coerciveInverse_norm_sub_le (gram A) (gram B) c c hc hc
    (gram_coercive A c hA) (gram_coercive B c hB)
  have hgram : ‖gram B-gram A‖ ≤ 2*q*‖A-B‖ :=
    (norm_sub_rev _ _).trans_le (gram_sub_norm_le A B q hAn hBn)
  exact hh.trans ((mul_le_mul_of_nonneg_left hgram (by positivity)).trans_eq (by ring))

variable (T : ℝ) (Q Q₁ P P₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t u, c * ‖u‖ ^ 2 ≤ ‖Q t u‖ ^ 2)
  (hP : ∀ t u, c * ‖u‖ ^ 2 ≤ ‖P t u‖ ^ 2)

/-- The generator has norm at most `2c⁻¹ q r`. -/
theorem generator_norm_le (q r : ℝ) (hQn : ‖Q‖ ≤ q) (hQ₁n : ‖Q₁‖ ≤ r) :
    ‖generator T Q Q₁ c hc hQ‖ ≤ 2 * c⁻¹ * q * r := by
  have hq := (norm_nonneg Q).trans hQn
  have hr := (norm_nonneg Q₁).trans hQ₁n
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖(-2 : ℝ) • (gramInverse (Q t) c hc (hQ t)).comp ((Q t).adjoint.comp (Q₁ t))‖ ≤ _
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs]
  have hprod : ‖(Q t).adjoint.comp (Q₁ t)‖ ≤ q*r := by
    apply (opNorm_comp_le _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul ((Q.norm_coe_le_norm t).trans hQn)
      ((Q₁.norm_coe_le_norm t).trans hQ₁n) (norm_nonneg _) hq
  apply (mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
    (mul_le_mul (norm_gramInverse_le (Q t) c hc (hQ t)) hprod
      (norm_nonneg _) (inv_nonneg.mpr hc.le))) (by norm_num)).trans_eq
  ring

/-- The constant `(4 c⁻² q² r + 2 c⁻¹ r) δq + 2 c⁻¹ q δr`, where `δq` and `δr` bound the
differences of the frames and of their time derivatives. -/
@[expose] def generatorDifferenceCost (c q r δq δr : ℝ) : ℝ :=
  (4 * (c⁻¹) ^ 2 * q ^ 2 * r + 2 * c⁻¹ * r) * δq + 2 * c⁻¹ * q * δr

/-- Two generators differ by at most `generatorDifferenceCost`. -/
theorem generator_sub_norm_le (q r : ℝ)
    (hQn : ‖Q‖ ≤ q) (hPn : ‖P‖ ≤ q) (hQ₁n : ‖Q₁‖ ≤ r) :
    ‖generator T Q Q₁ c hc hQ - generator T P P₁ c hc hP‖ ≤
      generatorDifferenceCost c q r ‖Q - P‖ ‖Q₁ - P₁‖ := by
  have hq := (norm_nonneg Q).trans hQn
  have hr := (norm_nonneg Q₁).trans hQ₁n
  have hcost : 0 ≤ generatorDifferenceCost c q r ‖Q - P‖ ‖Q₁ - P₁‖ := by cas
  apply (ContinuousMap.norm_le _ hcost).2
  intro t
  have htQ : ‖Q t‖ ≤ q := (Q.norm_coe_le_norm t).trans hQn
  have htP : ‖P t‖ ≤ q := (P.norm_coe_le_norm t).trans hPn
  have htQ₁ : ‖Q₁ t‖ ≤ r := (Q₁.norm_coe_le_norm t).trans hQ₁n
  have hδQ : ‖Q t-P t‖ ≤ ‖Q-P‖ := (Q-P).norm_coe_le_norm t
  have hδQ₁ : ‖Q₁ t-P₁ t‖ ≤ ‖Q₁-P₁‖ := (Q₁-P₁).norm_coe_le_norm t
  have hI : ‖gramInverse (Q t) c hc (hQ t) - gramInverse (P t) c hc (hP t)‖ ≤
      2*(c⁻¹)^2*q*‖Q-P‖ :=
    (gramInverse_sub_norm_le (Q t) (P t) c hc (hQ t) (hP t) q htQ htP).trans
      (mul_le_mul_of_nonneg_left hδQ (by positivity))
  have hprod : ‖(Q t).adjoint.comp (Q₁ t)‖ ≤ q*r := by
    apply (opNorm_comp_le _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul htQ htQ₁ (norm_nonneg _) hq
  have hprodδ : ‖(Q t).adjoint.comp (Q₁ t) - (P t).adjoint.comp (P₁ t)‖ ≤
      ‖Q-P‖*r + q*‖Q₁-P₁‖ := by
    apply (norm_comp_sub_le _ _ _ _).trans
    have had : ‖(Q t).adjoint-(P t).adjoint‖ = ‖Q t-P t‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [had, LinearIsometryEquiv.norm_map]
    exact add_le_add (mul_le_mul hδQ htQ₁ (by positivity) (by positivity))
      (mul_le_mul htP hδQ₁ (norm_nonneg _) hq)
  have htotal := (norm_comp_sub_le
    (gramInverse (Q t) c hc (hQ t)) (gramInverse (P t) c hc (hP t))
    ((Q t).adjoint.comp (Q₁ t)) ((P t).adjoint.comp (P₁ t))).trans
      (add_le_add (mul_le_mul hI hprod (norm_nonneg _) (by positivity))
        (mul_le_mul (norm_gramInverse_le (P t) c hc (hP t)) hprodδ
          (norm_nonneg _) (inv_nonneg.mpr hc.le)))
  change ‖(-2 : ℝ) • (gramInverse (Q t) c hc (hQ t)).comp ((Q t).adjoint.comp (Q₁ t)) -
    (-2 : ℝ) • (gramInverse (P t) c hc (hP t)).comp ((P t).adjoint.comp (P₁ t))‖ ≤ _
  rw [← smul_sub, norm_smul]
  norm_num only [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left htotal (by norm_num)).trans_eq
    (by unfold generatorDifferenceCost; ring)

end Euler.TransverseGeneratorDifference
