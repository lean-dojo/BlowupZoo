/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Pressure.VelocityPressure

/-!
# Quantitative time estimates for the mean inverse

The constants here depend polynomially on the length of the time interval, the coefficient
bounds and the bound on the inverse frame. The only square roots come from the finite-time trace
and Poincaré factors. The estimates apply to the Bochner fields and continuous representatives
built by the inverse of §3.3.

## Main results

* `solenoidalFrame_norm_le`: restriction to solenoidal fields does not increase the norm of `F`.
* `gram_equation_of_ordinary`: the projected equation gives the Gram equation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.TransverseGramInverse

-- Cache the inherited structures before forming norms of nested operator paths.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance

/-- Restricting F to the solenoidal subspace does not increase its norm. -/
theorem solenoidalFrame_norm_le (T : ℝ) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    letI : NormedAddCommGroup solenoidalSpace := inferInstance
    letI : InnerProductSpace ℝ solenoidalSpace := inferInstance
    letI : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
    ‖solenoidalFrame T F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).2
  intro t
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro z
  exact ((F t).le_opNorm (z : L2)).trans
    (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm t) (norm_nonneg z))

/-- The projected equation in L² gives the Gram equation on `L²σ`. -/
theorem gram_equation_of_ordinary (F F₁ : L2 →L[ℝ] L2) (f : L2) (a v : solenoidalSpace)
    (h : solenoidalProjection (F.adjoint (F (a : L2))) =
      solenoidalProjection (F.adjoint (f - (2 : ℝ) • F₁ (v : L2)))) :
    gram (F.comp solenoidalSpace.subtypeL) a =
      (F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2)) := by
  apply Subtype.ext
  simpa only [gram, adjoint_comp, Submodule.adjoint_subtypeL, comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    solenoidalProjection] using h

end Euler.MeanVariationalInverse
