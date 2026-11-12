/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Regularized.Mollifier
public import Euler.LocalTheory.Regularized.SmoothingOperator
import Euler.LocalTheory.Sobolev.HelmholtzField
import CAS.CEGA

/-!
# Solenoidal regularizers

The regularizer `P ρₙ P` sandwiches the mollifier between Leray projections. It is a
symmetric contraction with smooth orbits that commutes with translations and maps into the
solenoidal space, so it is a `SmoothingOperator`. It converges to the Leray projection with
the explicit `H¹` error `regularizerError n = 6·cutoffScale n`, where `6 = 2·3` is the
mollifier error times the one-word count. This is the regularization of §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal Euler.MeanSmoothRepresentative
  Euler.OrdinaryMollifier
open scoped ContDiff Topology

/-- The Leray projection is symmetric. -/
private theorem projection_inner (u v : L2) :
    ⟪solenoidalProjection u, v⟫_ℝ=⟪u, solenoidalProjection v⟫_ℝ :=
  solenoidalSpace.inner_starProjection_left_eq_right u v

/-- The Leray projection is idempotent. -/
private theorem projection_idempotent (u : L2) :
    solenoidalProjection (solenoidalProjection u) = solenoidalProjection u :=
  solenoidalSpace.starProjection_eq_self_iff.mpr (solenoidalProjection_mem u)

/-- The regularizer `P ρₙ P`. -/
@[expose] def regularizerMap (n : ℕ) : L2 →L[ℝ] L2 :=
  solenoidalProjection.comp ((mollifier n).comp solenoidalProjection)

/-- Evaluation of the regularizer. -/
@[simp] theorem regularizerMap_apply (n : ℕ) (u : L2) :
    regularizerMap n u = solenoidalProjection (mollifier n (solenoidalProjection u)) := by rfl

/-- The regularizer commutes with translations. -/
theorem regularizerMap_translation (n : ℕ) (a : ℝ^3) (u : L2) :
    EulerMeanSolenoidal.translation a (regularizerMap n u) =
      regularizerMap n (EulerMeanSolenoidal.translation a u) := by
  simp only [regularizerMap_apply, solenoidalProjection_translation, mollify_translation]

/-- The regularizer has smooth translation orbits. -/
theorem regularizerMap_smooth (n : ℕ) (u : L2) : SmoothOrbit (regularizerMap n u) := by
  have h := solenoidalProjection.contDiff.comp (mollify_smooth n (solenoidalProjection u))
  simpa only [Function.comp_def, ← solenoidalProjection_translation, ← regularizerMap_apply] using h

/-- The regularizer is symmetric. -/
theorem regularizerMap_symmetric (n : ℕ) (u v : L2) :
    ⟪regularizerMap n u, v⟫_ℝ=⟪u, regularizerMap n v⟫_ℝ := by
  simp only [regularizerMap_apply, projection_inner, mollify_symmetric]

/-- The regularizer is a contraction. -/
theorem regularizerMap_contract (n : ℕ) (u : L2) : ‖regularizerMap n u‖ ≤ ‖u‖ :=
  (solenoidalProjection_apply_norm_le _).trans
    ((mollify_norm_le n _).trans (solenoidalProjection_apply_norm_le u))

/-- The regularizer as a smoothing operator. -/
@[expose] def regularizer (n : ℕ) : SmoothingOperator where
  op := regularizerMap n
  smooth := regularizerMap_smooth n
  translation := regularizerMap_translation n
  symmetric := regularizerMap_symmetric n
  contraction := regularizerMap_contract n
  solenoidal _u := solenoidalProjection_mem _

/-- `‖P ρₙ P A - P A‖₂ ≤ 2·cutoffScale n·‖∇(P A)‖₂`. -/
private theorem regularizer_error (n : ℕ) (A : SmoothL2Field ℝ^3) :
    ‖(regularizer n).op A.toLp - solenoidalProjection A.toLp‖ ≤
      (2 * Euler.NoncompactTransport.cutoffScale n) * ‖(solenoidalField A).derivative.toLp‖ := by
  change ‖solenoidalProjection (mollifier n (solenoidalProjection A.toLp)) -
    solenoidalProjection A.toLp‖ ≤ _
  have he : solenoidalProjection (mollifier n (solenoidalProjection A.toLp)) -
      solenoidalProjection A.toLp = solenoidalProjection
        (mollifier n (solenoidalProjection A.toLp) - solenoidalProjection A.toLp) := by
    rw [map_sub, projection_idempotent]
  rw [he]
  apply (solenoidalProjection_apply_norm_le _).trans
  simpa only [solenoidalField_toLp] using mollify_error n (solenoidalField A)

/-- The Leray projection preserves word bounds. -/
private theorem solenoidalField_wordBound (A : SmoothL2Field ℝ^3) (q : ℕ) (M : ℝ)
    (hM : WordBound q M A) : WordBound q M (solenoidalField A) := by
  intro k hk w
  rw [solenoidalField_word]
  exact (solenoidalProjection_apply_norm_le _).trans (hM k hk w)

/-- The regularization error `6·cutoffScale n`. -/
def regularizerError (n : ℕ) : ℝ := 6 * Euler.NoncompactTransport.cutoffScale n

/-- The regularization error is nonnegative. -/
theorem regularizerError_nonneg (n : ℕ) : 0 ≤ regularizerError n :=
  mul_nonneg (by norm_num) (Euler.NoncompactTransport.cutoffScale_pos n).le

/-- The regularization error tends to zero. -/
theorem regularizerError_tendsto : Tendsto regularizerError atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (fun n ↦ 6 * Euler.NoncompactTransport.cutoffScale n) atTop (𝓝 (0 : ℝ))
  simpa only [regularizerError, mul_zero]
      using Euler.NoncompactTransport.cutoffScale_tendsto.const_mul 6

/-- `‖P ρₙ P A - P A‖₂ ≤ regularizerError n·M` under a one-word bound `M`. -/
theorem regularizer_error_wordBound (n : ℕ) (A : SmoothL2Field ℝ^3) (M : ℝ)
    (hM : WordBound 1 M A) :
    ‖(regularizer n).op A.toLp - solenoidalProjection A.toLp‖ ≤ regularizerError n * M := by
  apply (regularizer_error n A).trans
  have hb := wordBound_jet_norm (solenoidalField_wordBound A 1 M hM) (le_refl 1)
  rw [← (solenoidalField A).derivative.norm_jetLp_zero, (solenoidalField A).norm_derivative_jetLp]
  exact (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) (Euler.NoncompactTransport.cutoffScale_pos n).le)).trans_eq (by cas)

end EulerOrdinarySobolev
