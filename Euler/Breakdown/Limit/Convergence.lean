/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Construction.Stage.InitialInput
public import Euler.Construction.Scales.InitialSummability
public import Euler.Analysis.Smooth.L2.Series

/-!
# Convergence of the initial data

For each stage the initial increment is the sum of the oscillatory and mean increments of
(3.60). With the scales of (5.3), (3.17) bounds them by the majorants of (6.1) and (6.2), which are
summable (§6.1). The sequence `U_j(0)` is then Cauchy in every `H^m`, and its limit is a smooth
field with support in the ball of radius `2` (`initialLimit`, `fullInitialLimit_Hm`), as in
(6.3). Only the parameter cap and the scale identities are assumed; the field estimates and the
decay of the amplitudes are derived.

## Main definitions

* `Euler.PacketInitial.Input.increment`: the initial increment `u_high,0 + u_mean,0` of one stage.
* `Euler.PacketInitial.initialLimit`: the sum of all increments as a smooth `L²` field.
* `Euler.PacketInitial.fullInitialLimit`: the initial datum `u₀`, the base datum plus that sum.

## Main results

* `Euler.PacketInitial.increment_summable`: the `H^s` norms of the increments are summable.
* `Euler.PacketInitial.initialLimit_Hm`: the partial sums converge in every `H^s`.
* `Euler.PacketInitial.initialLimit_support`: the limit is supported in the ball of radius `2`.
* `Euler.PacketInitial.fullInitialLimit_Hm`: the convergence (6.3) to `u₀`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 18.
-/

public section

section

/-! Summability of the initial increment norms over the stages, as in §6.1. -/

noncomputable section

namespace Euler.PacketInitial

open Set MeasureTheory Euler.PhysicalL2Scaling Euler.PacketInitialScale
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketUniformFrequencyScales

variable {U : ℕ → Type} [∀ n, NormedAddCommGroup (U n)] [∀ n, InnerProductSpace ℝ (U n)]
  [∀ n, CompleteSpace (U n)] (A : ∀ n, Input (U n))
  (J : ℕ) (hJ : 2 ≤ J) (C c : ℝ) (hC : 0 < C) (hc : 0 ≤ c)
  (p q : ℕ) (X : ℝ) (hX : 1 ≤ X)
  (hparameter : ∀ n, (A n).parameterSize ≤ parameterEnvelope J C c p q X n)
  (hscale : ∀ n, (A n).parent.ell = supportScale J X n)
  (hσ : ∀ n, (A n).frame.sigma * scaleSequence J X n ≤ 2)
  (hk : ∀ n, 4 ≤ frequency J X n)
  (hfrequency : ∀ n, (A n).FrequencyGuard (frequency J X n))

include hJ hC hc hX hparameter hscale hσ hk hfrequency in
/-- The `H^s` norms of the oscillatory increments are summable over the stages. -/
theorem highIncrement_summable (s : ℕ) :
    Summable (fun n ↦ derivativeSum s ((A n).high (frequency J X n))) := by
  have hs := high_summable J hJ C c
    (Euler.PacketInitialAmplitude.constant*Euler.PacketInitialCost.sourceConstant s)
    hC hc
        (mul_pos Euler.PacketInitialAmplitude.constant_pos
          (Euler.PacketInitialCost.sourceConstant_pos s))
    p q (Euler.PacketInitialAmplitude.degree+Euler.PacketInitialCost.sourcePower s) s X hX
  apply hs.of_nonneg_of_le
  · intro n
    exact Finset.sum_nonneg (fun _ _ ↦ lpNorm_nonneg)
  · intro n
    have hb := ((A n).initial_bounds (scaleSequence J X n) (hσ n)
      (frequency J X n) (hk n) (hfrequency n) s).1
    rw [hscale n] at hb
    apply hb.trans
    unfold highMajorant
    apply mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left ?_ (by unfold supportScale frequency; positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (A n).parameterSize_one) (hparameter n) _)
      (mul_pos Euler.PacketInitialAmplitude.constant_pos
        (Euler.PacketInitialCost.sourceConstant_pos s)).le

include hJ hC hX hparameter hscale hσ hk hfrequency in
/-- The `H^s` norms of the mean increments are summable over the stages. -/
theorem meanIncrement_summable (s : ℕ) :
    Summable (fun n ↦ derivativeSum s ((A n).mean (frequency J X n))) := by
  have hs := mean_summable J hJ C c (Euler.PacketInitialCost.sourceConstant s)
    hC (Euler.PacketInitialCost.sourceConstant_pos s) p q
        (Euler.PacketInitialCost.sourcePower s) s X hX
  apply hs.of_nonneg_of_le
  · intro n
    exact Finset.sum_nonneg (fun _ _ ↦ lpNorm_nonneg)
  · intro n
    have hb := ((A n).initial_bounds (scaleSequence J X n) (hσ n)
      (frequency J X n) (hk n) (hfrequency n) s).2
    rw [hscale n] at hb
    apply hb.trans
    unfold meanMajorant
    apply mul_le_mul_of_nonneg_left ?_ (by unfold supportScale frequency; positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (A n).parameterSize_one) (hparameter n) _)
      (Euler.PacketInitialCost.sourceConstant_pos s).le

end Euler.PacketInitial

end

end

section

/-! The packet initial increments converge in every finite
Sobolev norm to a single smooth field with the same compact support. -/

noncomputable section

namespace Euler.PacketInitial

open Set Filter Finset MeasureTheory Euler.PhysicalL2Scaling Euler.PacketSourceScaleChoice
  Euler.PacketSourceScaleSequence Euler.PacketUniformFrequencyScales EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev Euler.SmoothL2Series
open scoped Topology ContDiff

namespace Input

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (A : Input U)

/-- The initial increment `u_high,0 + u_mean,0` as a smooth `L²` field. -/
def increment (k : ℝ) : SmoothL2Field ℝ^3 := addField (A.highField k) (A.meanField k)

/-- The field of `increment` is `high + mean`. -/
private theorem increment_field (k : ℝ) : (A.increment k).field=A.high k+A.mean k := rfl

/-- The `H^s` norm of the increment is at most the sum of the norms of its two parts. -/
private theorem increment_norm_le (k : ℝ) (s : ℕ) :
    tensorNorm s (A.increment k) ≤ derivativeSum s (A.high k)+derivativeSum s (A.mean k) := by
  apply (tensorNorm_add_le (A.highField k) (A.meanField k) s).trans_eq
  rw [tensorNorm_eq_derivativeSum, tensorNorm_eq_derivativeSum, A.highField_field,
      A.meanField_field]

/-- The increment is supported in the closed ball of radius `2`. -/
private theorem increment_support (k : ℝ) :
    tsupport (A.increment k).field ⊆ Metric.closedBall 0 2 := by
  rw [increment_field]
  exact (tsupport_add (A.high k) (A.mean k)).trans
    (union_subset (A.initial_support k).1 (A.initial_support k).2)

end Input

variable {U : ℕ → Type} [∀ n, NormedAddCommGroup (U n)] [∀ n, InnerProductSpace ℝ (U n)]
  [∀ n, CompleteSpace (U n)] (A : ∀ n, Input (U n))
  (J : ℕ) (hJ : 2 ≤ J) (C c : ℝ) (hC : 0 < C) (hc : 0 ≤ c)
  (p q : ℕ) (X : ℝ) (hX : 1 ≤ X)
  (hparameter : ∀ n, (A n).parameterSize ≤ parameterEnvelope J C c p q X n)
  (hscale : ∀ n, (A n).parent.ell = supportScale J X n)
  (hσ : ∀ n, (A n).frame.sigma * scaleSequence J X n ≤ 2)
  (hk : ∀ n, 4 ≤ frequency J X n)
  (hfrequency : ∀ n, (A n).FrequencyGuard (frequency J X n))

include hJ hC hc hX hparameter hscale hσ hk hfrequency in
/-- The `H^s` norms of the increments are summable over the stages. -/
theorem increment_summable (s : ℕ) :
    Summable (fun n ↦ tensorNorm s ((A n).increment (frequency J X n))) := by
  have hh := highIncrement_summable A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency s
  have hm := meanIncrement_summable A J hJ C c hC p q X hX hparameter hscale hσ hk hfrequency s
  exact (hh.add hm).of_nonneg_of_le (fun n ↦ tensorNorm_nonneg s _)
    (fun n ↦ (A n).increment_norm_le (frequency J X n) s)

/-- The partial sum of the first `N` initial increments. -/
@[expose] def initialPartial (N : ℕ) : ℝ^3 → ℝ^3 :=
  fun x ↦ ∑ n ∈ range N, ((A n).high (frequency J X n) x+(A n).mean (frequency J X n) x)

/-- The partial sum of the increment fields is `initialPartial`. -/
private theorem initialPartial_field (N : ℕ) :
    (partialSum (fun n ↦ (A n).increment (frequency J X n)) N).field=initialPartial A J X N := by
  funext x
  exact partialSum_field (fun n ↦ (A n).increment (frequency J X n)) N x

/-- The sum of all initial increments as a smooth `L²` field. -/
@[expose] def initialLimit : SmoothL2Field ℝ^3 :=
  sumField (fun n ↦ (A n).increment (frequency J X n))
    (increment_summable A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency)

local notation "V" => initialLimit A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency

/-- The partial sums converge to `initialLimit` in every `H^s`. -/
theorem initialLimit_Hm (s : ℕ) :
    Tendsto (fun N ↦ derivativeSum s (initialPartial A J X N-(V).field)) atTop (𝓝 0) := by
  have h := sumField_derivativeSum_tendsto (fun n ↦ (A n).increment (frequency J X n))
    (increment_summable A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency) s
  simpa only [initialLimit, initialPartial_field] using h

/-- The limit of the increments is supported in the closed ball of radius `2`. -/
theorem initialLimit_support : tsupport (V).field ⊆ Metric.closedBall 0 2 :=
  sumField_support (fun n ↦ (A n).increment (frequency J X n))
    (increment_summable A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency)
    (Metric.closedBall 0 2) Metric.isClosed_closedBall
    (fun n ↦ (A n).increment_support (frequency J X n))

/-- The initial datum `u₀`: the base datum plus the sum of all increments. -/
@[expose] def fullInitialLimit (base : SmoothL2Field ℝ^3) : SmoothL2Field ℝ^3 := addField base V

/-- The base datum plus the partial sums converges to `u₀` in every `H^s`, as in (6.3). -/
theorem fullInitialLimit_Hm (base : SmoothL2Field ℝ^3) (s : ℕ) :
    Tendsto (fun N ↦ derivativeSum s ((base.field+initialPartial A J X N)-
      (fullInitialLimit A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency base).field))
      atTop (𝓝 0) := by
  have he (N : ℕ) : (base.field+initialPartial A J X N)-
      (fullInitialLimit A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency base).field=
      initialPartial A J X N-(V).field := by
    funext x
    change (base.field x+initialPartial A J X N x)-(base.field x+(V).field x)=
      initialPartial A J X N x-(V).field x
    abel
  simpa only [he] using initialLimit_Hm A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency
      s

end Euler.PacketInitial

end

end
