/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Translation.Time.Continuous
public import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

/-!
# From uniform-time to Bochner word bounds

The map from continuous paths on `[0, T]` to Bochner L² in time has norm at most `√T` and
commutes with spatial translation. Uniform-time spatial word bounds therefore give the Bochner
word bounds, with a factor `√T`.

## Main results

* `pathLpOperator_norm_sqrt`: continuous paths to Bochner L² has norm at most `√T`.
* `pathLp_block_le`: Bochner word blocks are at most `√T` times uniform-time blocks.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanTimeContinuousTranslation

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.TimeLp Euler.ParameterWordGevrey
open scoped ContDiff

/-- The map from continuous paths to Bochner L² has norm at most `√T`. -/
theorem pathLpOperator_norm_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 ≤ T) : ‖pathLpOperator (E := E) T hT‖ ≤ Real.sqrt T := by
  have hm : (measureUnivNNReal (timeMeasure T) : ℝ) = T := by
    change (timeMeasure T univ).toReal = T
    simp only [timeMeasure, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hT]
  apply opNorm_le_bound _ (Real.sqrt_nonneg T)
  intro f
  change ‖pathLp T hT f‖ ≤ Real.sqrt T * ‖f‖
  simpa only [hm, ← Real.sqrt_eq_rpow] using pathLp_bound T hT f

/-- Spatial translation commutes with the passage to Bochner L². -/
private theorem timeTranslation_pathLp (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
    (p : C(Icc (0 : ℝ) T, L2)) :
    timeTranslation T a (pathLp T hT p) = pathLp T hT (pathTranslation T a p) :=
  pathLp_map T hT (translation a).toContinuousLinearMap p

/-- Every Bochner word block is at most `√T` times the uniform-time block. -/
theorem pathLp_block_le {ι : Type*} [Fintype ι] (directions : ι → ℝ^3) (q : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (p : C(Icc (0 : ℝ) T, L2))
    (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a p)) (n : ℕ) (x : ℝ^3) :
    block directions q (fun a : ℝ^3 ↦ timeTranslation T a (pathLp T hT p)) n x ≤
      Real.sqrt T*block directions q (fun a : ℝ^3 ↦ pathTranslation T a p) n x := by
  have he : (fun a : ℝ^3 ↦ timeTranslation T a (pathLp T hT p)) =
      (pathLpOperator T hT) ∘ (fun a : ℝ^3 ↦ pathTranslation T a p) :=
    funext (fun a ↦ timeTranslation_pathLp T hT a p)
  have hn : ‖pathLpOperator (E := L2) T hT‖ ≤ Real.sqrt T := pathLpOperator_norm_sqrt T hT
  exact (congrArg (fun f ↦ block directions q f n x) he).trans_le
    (block_comp_clm_le_of_norm_le (E := C(Icc (0 : ℝ) T,L2)) (F := TimeLp T L2)
      directions q (pathLpOperator (E := L2) T hT) hn
      (fun a : ℝ^3 ↦ pathTranslation T a p) hp n x)

end Euler.MeanTimeContinuousTranslation
