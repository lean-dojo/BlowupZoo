/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Analysis.Sobolev.Words.TopBlocks
import Euler.Analysis.Time.Lp.Basic
import Euler.Original.Correction.Quadratic.Cauchy
import Euler.Original.Analysis.Finite.QuadraticCauchy
public import Euler.Original.Analysis.Heat.Maximal.Regularity
public import Euler.Original.Correction.Regularized.TopBlocks

/-!
# Maximal regularity at finite order from top derivative blocks

Heat maximal regularity in §3.6 gives `e^ν ∈ L²(I; H^{q+1})` at every finite order. This
file reduces the estimate to finitely many top derivative equations. A path whose values
and top word blocks are Cauchy in `L²` in time is Cauchy in the full Sobolev norm, since
the norm is a quadratic sum over the blocks. Applied to the maximal approximations, this
gives the strong limit in `L²(I; H^{q+1})`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.TopBlockTimeNorm

open MeasureTheory Set Euler.TimeLp Euler.VolterraConvolution Euler.CylinderSobolevSpace
  Euler.SobolevWordBlocks Euler.SobolevTopBlocks
open scoped Topology

/-- Integration preserves a finite quadratic norm comparison between bounded spatial observations.
-/
private theorem pathLp_quadratic_bound {X Y Z I : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Y) (B : I → X →L[ℝ] Z)
    (hb : ∀ x, ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 + ∑ i, ‖B i x‖ ^ 2)
    (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) :
    ‖pathLp T hT u‖ ^ 2 ≤ ‖pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖ ^ 2 +
      ∑ i, ‖pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖ ^ 2 := by
  have hu := extendPath_continuous T hT u
  have hA : Continuous (fun t ↦ ‖A (extendPath T hT u t)‖ ^ 2) := (A.continuous.comp hu).norm.pow 2
  have hB : ∀ i, Continuous (fun t ↦ ‖B i (extendPath T hT u t)‖ ^ 2) :=
    fun i ↦ ((B i).continuous.comp hu).norm.pow 2
  have hsum : Continuous (fun t ↦ ∑ i, ‖B i (extendPath T hT u t)‖ ^ 2) :=
      continuous_finsetSum _ (fun i _ ↦ hB i)
  have h :=
      intervalIntegral.integral_mono_on hT ((hu.norm.pow 2).intervalIntegrable (μ := volume) 0 T)
    ((hA.add hsum).intervalIntegrable (μ := volume) 0 T) (fun t _ ↦ hb (extendPath T hT u t))
  change (∫ t in (0 : ℝ)..T, ‖extendPath T hT u t‖ ^ 2) ≤
    ∫ t in (0 : ℝ)..T, ‖A (extendPath T hT u t)‖ ^ 2 + ∑ i, ‖B i (extendPath T hT u t)‖ ^ 2 at h
  rw [intervalIntegral.integral_add (hA.intervalIntegrable (μ := volume) 0 T)
    (hsum.intervalIntegrable (μ := volume) 0 T),
    intervalIntegral.integral_finsetSum
        (fun i _ ↦ (hB i).intervalIntegrable (μ := volume) 0 T)] at h
  simp only [pathLp_norm_sq]
  exact h

end Euler.TopBlockTimeNorm

end

end

section

/-! Strong L²-time completion from finitely many closed derivative blocks. -/

noncomputable section

namespace Euler.TopBlockTimeNorm

open MeasureTheory Set Euler.TimeLp Euler.VolterraConvolution
open scoped Topology

variable {X Y Z I : Type*} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The integrated spatial block bound also controls time-space differences. -/
private theorem pathLp_quadratic_difference (A : X →L[ℝ] Y) (B : I → X →L[ℝ] Z)
    (hb : ∀ x, ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 + ∑ i, ‖B i x‖ ^ 2)
    (T : ℝ) (hT : 0 ≤ T) (u v : C(Icc (0 : ℝ) T, X)) :
    ‖pathLp T hT u - pathLp T hT v‖ ^ 2 ≤
      ‖pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) u) -
        pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v)‖ ^ 2 +
      ∑ i, ‖pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) u) -
        pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) v)‖ ^ 2 := by
  have h := pathLp_quadratic_bound A B hb T hT (u - v)
  simp only [map_sub] at h
  exact h

/-- Finite block convergence and lower-order convergence construct strong convergence in the full
Bochner Sobolev space. -/
private theorem cauchy_pathLp_of_blocks (A : X →L[ℝ] Y) (B : I → X →L[ℝ] Z)
    (hb : ∀ x, ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 + ∑ i, ‖B i x‖ ^ 2)
    (T : ℝ) (hT : 0 ≤ T) (u : ℕ → C(Icc (0 : ℝ) T, X))
    (hu : CauchySeq (fun n ↦ pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))))
    (hf : ∀ i,
      CauchySeq (fun n ↦ pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n)))) :
    CauchySeq (fun n ↦ pathLp T hT (u n)) := by
  exact Euler.QuadraticCauchy.cauchy_of_finite_quadratic_bound _ _ _ hu hf
    (fun n m ↦ pathLp_quadratic_difference A B hb T hT (u n) (u m))

end Euler.TopBlockTimeNorm

end

end

section

/-! Maximal regularity at arbitrary finite Sobolev order via finitely many top derivative equations.
-/

noncomputable section

namespace Euler.MaximalTopCauchy

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.TimeLp
  Euler.VolterraConvolution Euler.MildWordEquation Euler.MildTopWord Euler.RegularizedTopBlocks
  Euler.HeatMaximalRegularity Euler.TopBlockTimeNorm Euler.SobolevTopBlocks Euler.SobolevWordBlocks
  Euler.HeatMaximalCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The top block norm estimate in the original q+1 indexing used by mild solutions. -/
private theorem top_blocks_norm_sq_original (q : ℕ) (u : SobolevSpace period (2 + q)) :
    ‖u‖ ^ 2 ≤ ‖restrictOperator period (by omega : q + 1 ≤ 2 + q) u‖ ^ 2 +
      ∑ w : Fin q → Fin 4, ‖wordBlock period 2 q w u‖ ^ 2 := by
  have h := top_blocks_norm_sq period q u
  have hr := restrictOperator_bound period (by omega : 1 + q ≤ q + 1)
    (restrictOperator period (by omega : q + 1 ≤ 2 + q) u)
  rw [restrictOperator_comp] at hr
  nlinarith [norm_nonneg (restrictOperator period (by omega : 1 + q ≤ 2 + q) u),
    norm_nonneg (restrictOperator period (by omega : q + 1 ≤ 2 + q) u)]

/-- Every top-word regularization is strongly Cauchy in time with its two full extra spatial
derivatives. -/
private theorem maximalApproximation_word_cauchy {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val - r)))
    (w : Fin q → Fin 4) :
    CauchySeq (fun n ↦ pathLp T hT ((wordBlock period 2 q w).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (maximalApproximation period q T n u))) := by
  have h := regularized_mild_cauchy period T hT ν hν
    (boundedWordBlock period 1 q (by omega) w u₀)
    (mapPath period T (boundedWordBlock period 0 q (by omega) w) f)
    (mapPath period T (boundedWordBlock period 1 q (by omega) w) u)
    (top_word_mild period ν hν T hT u₀ f u hsol w)
  simpa only [maximalApproximation_word, higherTime] using h

/-- The full H^(q+2) heat regularizations form a strong Bochner Cauchy sequence. -/
theorem maximalApproximation_cauchy {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val - r))) :
    CauchySeq (fun n ↦ pathLp T hT (maximalApproximation period q T n u)) := by
  apply cauchy_pathLp_of_blocks (restrictOperator period (by omega : q + 1 ≤ 2 + q))
    (fun w : Fin q → Fin 4 ↦ wordBlock period 2 q w) (top_blocks_norm_sq_original period q)
    T hT (fun n ↦ maximalApproximation period q T n u)
  · exact (((pathLp T hT).continuous.tendsto u).comp
      (maximalApproximation_low_tendsto period q T u)).cauchySeq
  · exact maximalApproximation_word_cauchy period ν hν T hT u₀ f u hsol

end Euler.MaximalTopCauchy

end

end
