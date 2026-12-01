/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Energy.Evolution.BreakdownCriterion
public import Euler.LocalTheory.Evolution.Restriction

/-!
# H³ stability on varying horizons

Here the `n`-th comparison evolution lives on its own interval `[0, durations n] ⊆ [0,T]`
and is compared with the restriction `R n` of a fixed reference evolution. The comparison
constant uses only the reference and its full horizon `T`, so it is uniform in `n`. If the
initial `H³` distances tend to zero, so do the `H³` distances at arbitrary sampled times.
The gradients at the origin then cannot escape to infinity, the error term being
`3·smoothEmbeddingConstant` times the `H³` distance.

This is the comparison of §6.2. There the packet solutions `U_j` live on `[0, t_j]`, the
reference is the solution `u` from the limiting datum on `[0, T∞]`, and the bootstrap of (6.5)
gives `sup_{t ≤ t_j} ‖U_j(t) - u(t)‖_{H³} → 0`. The embedding `H³ ↪ C¹_b` then keeps
`∇U_j(t_j, 0)` close to the bounded `∇u(t_j, 0)`, which contradicts the growth of the
activation gradients. `Euler.Breakdown.Limit` applies the comparison on the base horizon, and
`Euler.Vorticity.Confinement.Horizons` on each packet horizon.

## Main results

* `EulerOrdinarySobolev.Evolution.sampled_h3_tendsto_zero_varying`: the `H³` distances at
  sampled times tend to zero.
* `EulerOrdinarySobolev.Evolution.no_gradient_escape_of_initial_tendsto_varying`: the
  gradients at the origin do not tend to infinity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 19.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.SmoothSobolev
open scoped ContDiff Topology

variable {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)
  (durations : ℕ → ℝ) (hD : ∀ n, 0 ≤ durations n) (hDT : ∀ n, durations n ≤ T)
  (V : ∀ n, Evolution (durations n) (hD n))

local notation "R" => fun n ↦ U.restrictTime (durations n) (hD n) (hDT n)

include hDT in
/-- The exponential factor on a shorter horizon is at most the one on `[0,T]`. -/
private theorem restricted_exponential_le (n : ℕ) :
    Real.exp (3 * stabilityConstant U.referenceSize * durations n) ≤
      Real.exp (3 * stabilityConstant U.referenceSize * T) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (hDT n)
    (mul_nonneg (by norm_num) (stabilityConstant_pos U.referenceSize_nonneg).le)

/-- Eventually the `H³` distance on each shorter horizon is bounded by the uniform constant. -/
private theorem eventually_h3_bound_varying
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hinit : ∀ n, tensorNorm 3 ((R n).difference (V n) ⟨0, le_rfl, hD n⟩) ≤ ε n) :
    ∀ᶠ n in atTop, ∀ t : Icc (0 : ℝ) (durations n),
      tensorNorm 3 ((R n).difference (V n) t) ≤
        640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * T) := by
  have hb : Tendsto (fun n ↦ 640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * T))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hlim.const_mul 640).mul_const
      (Real.exp (3 * stabilityConstant U.referenceSize * T))
  have hs : ∀ᶠ n in atTop,
      640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * T) ≤ 1 / 2 :=
    hb.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hs] with n hn t
  have hexp : 640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * durations n) ≤
      640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * T) :=
    mul_le_mul_of_nonneg_left (U.restricted_exponential_le durations hDT n)
      (mul_nonneg (by norm_num) (hε n).le)
  exact ((R n).h3_stability (V n) U.referenceSize (ε n)
    (U.restrictTime_referenceWordBound (durations n) (hD n) (hDT n))
    (hε n) (hinit n) (hexp.trans hn) t).trans hexp

/-- The `H³` distances at sampled times tend to zero. -/
private theorem sampled_h3_tendsto_zero_varying
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hinit : ∀ n, tensorNorm 3 ((R n).difference (V n) ⟨0, le_rfl, hD n⟩) ≤ ε n)
    (times : ∀ n, Icc (0 : ℝ) (durations n)) :
    Tendsto (fun n ↦ tensorNorm 3 ((R n).difference (V n) (times n))) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ tensorNorm_nonneg 3 _))
    ((U.eventually_h3_bound_varying durations hD hDT V ε hε hlim hinit).mono
      (fun n hn ↦ hn (times n)))
  simpa only [mul_zero, zero_mul] using (hlim.const_mul 640).mul_const
    (Real.exp (3 * stabilityConstant U.referenceSize * T))

/-- The gradients at the origin of the comparison evolutions do not tend to infinity. -/
private theorem no_gradient_escape_varying
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hinit : ∀ n, tensorNorm 3 ((R n).difference (V n) ⟨0, le_rfl, hD n⟩) ≤ ε n)
    (times : ∀ n, Icc (0 : ℝ) (durations n)) :
    ¬ Tendsto (fun n ↦ ‖fderiv ℝ ((V n).velocity (times n)).field 0‖) atTop atTop := by
  let err : ℕ → ℝ := fun n ↦ (3 * smoothEmbeddingConstant) *
    tensorNorm 3 ((R n).difference (V n) (times n))
  have he : Tendsto err atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (U.sampled_h3_tendsto_zero_varying durations hD hDT V ε hε hlim hinit times).const_mul
        (3 * smoothEmbeddingConstant)
  have hc : Continuous (fun r ↦ fderiv ℝ (U.velocity (projIcc 0 T hT r)).field 0) :=
    (U.gradient_continuous 0).comp continuous_projIcc
  apply Euler.BreakdownCriterion.no_escape_near_compact_trajectory
    (fun r ↦ fderiv ℝ (U.velocity (projIcc 0 T hT r)).field 0)
    (fun n ↦ fderiv ℝ ((V n).velocity (times n)).field 0)
    (fun n ↦ (times n : ℝ)) err T hc.continuousOn
    (fun n ↦ ⟨(times n).property.1, (times n).property.2.trans (hDT n)⟩) he
  apply Eventually.of_forall
  intro n
  have hb := real_smooth_fderiv_le_H3 3 ((R n).difference (V n) (times n)).field
    ((R n).difference (V n) (times n)).smooth
    (fun j _ ↦ ((R n).difference (V n) (times n)).integrable j) 0
  have hf : ((R n).difference (V n) (times n)).field =
      ((V n).velocity (times n)).field - ((R n).velocity (times n)).field :=
    funext (fieldSub_field _ _)
  rw [hf, fderiv_sub (((V n).velocity (times n)).smooth.differentiable (by simp) 0)
    (((R n).velocity (times n)).smooth.differentiable (by simp) 0)] at hb
  rw [projIcc_of_mem hT ⟨(times n).property.1, (times n).property.2.trans (hDT n)⟩]
  change ‖fderiv ℝ ((V n).velocity (times n)).field 0 -
      fderiv ℝ ((R n).velocity (times n)).field 0‖ ≤
    (3 * smoothEmbeddingConstant) * tensorNorm 3 ((R n).difference (V n) (times n))
  rw [tensorNorm_eq, hf]
  exact hb

/-- No gradient escape, the comparison of §6.2. Let `U` be an evolution on `[0, T]` and `V n`
evolutions on `[0, durations n] ⊆ [0, T]` whose initial `H³` distances to `U` tend to zero. Then
for any times `times n ∈ [0, durations n]` the gradients `‖∇(V n)(times n, 0)‖` do not tend to
infinity. In §6.2 the `V n` are the packet solutions `U_j` on `[0, t_j]`, and the `H³` bound
comes from the bootstrap of (6.5). Under the contradiction assumption `T*(u₀) > T∞` this
excludes the divergence of the activation gradients, which proves `T*(u₀) ≤ T∞` in (6.6). -/
theorem no_gradient_escape_of_initial_tendsto_varying
    (hinit : Tendsto (fun n ↦ tensorNorm 3 ((R n).difference (V n) ⟨0, le_rfl, hD n⟩))
      atTop (𝓝 0)) (times : ∀ n, Icc (0 : ℝ) (durations n)) :
    ¬ Tendsto (fun n ↦ ‖fderiv ℝ ((V n).velocity (times n)).field 0‖) atTop atTop := by
  let ε : ℕ → ℝ :=
      fun n ↦ tensorNorm 3 ((R n).difference (V n) ⟨0, le_rfl, hD n⟩) + 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < ε n :=
    add_pos_of_nonneg_of_pos (tensorNorm_nonneg 3 _) (by positivity)
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero] using hinit.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact U.no_gradient_escape_varying durations hD hDT V ε hp he
    (fun n ↦ le_add_of_nonneg_right (by positivity)) times

end EulerOrdinarySobolev.Evolution
