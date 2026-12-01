/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Stage.Geometry
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum.RealSqrt
public import Euler.Construction.Scales.Source.Choice.GeometryError


/-!
# Numerical stage guards of the source scale sequences

The source construction of §5 runs each stage on the target time and retained horizon of (5.8), with
time widths (5.7) and the scale sequence of (5.3). Under `NormalFormBounds`, every stage meets the
numerical guards used by the activation ODE and by the error estimates of Proposition 4.1: small
`β`, target time inside a horizon at most `Θ`, extra time at most `Θ^(-60)`, halving widths, a small
geometric error and compression domination. The guards are packaged as `StageGuards` and proved in
`stage_guards`.

## Main definitions

* `Euler.PacketSourceScaleGuards.targetTime`, `Euler.PacketSourceScaleGuards.horizon`: the target
  time and retained horizon of stage `n`.
* `Euler.PacketSourceScaleGuards.StageGuards`: the numerical guards at stage `n`.

## Main results

* `Euler.PacketScaleActivation.source_activation_ode_guards`: the small-`β` and target-time
  guards of the activation ODE.
* `Euler.PacketSourceScaleGuards.widths_contract`: the time widths at least halve.
* `Euler.PacketSourceScaleGuards.coefficient_small`: the weighted geometric error is small.
* `Euler.PacketSourceScaleGuards.stage_guards`: every stage satisfies `StageGuards`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5 and Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6 and 15 to 17.
-/

public section

noncomputable section

namespace Euler.PacketScaleActivation

open Real Euler.PacketScaleGeometry

/-- A quadratic target with `β x^2 ∈ [1/2, 2]` implies every basic small-`β` and target-time guard
used in the scalar ODE estimates. -/
private theorem source_activation_ode_guards {j x β : ℝ}
    (hj : 3 ≤ j) (hx : 8 ≤ x)
    (hβx : 1 / 2 ≤ β * x ^ 2) (hβx₂ : β * x ^ 2 ≤ 2) :
    0 < β ∧ β ≤ 1 / 16 ∧ 0 < sqrt β ∧ sqrt β ≤ 1 / 4 ∧
    1 / sqrt β ≤ (j ^ 2 * x) / sqrt β ∧
    (j ^ 2 * x) / sqrt β ≤ 2 * j ^ 2 * x ^ 2 ∧
    0 < 1 / (j ^ 2 * x) ∧ 1 / (j ^ 2 * x) ≤ 1 / 2 := by
  have hxp : 0 < x := by linarith
  have hβ : 0 < β := by nlinarith only [hβx, sq_nonneg x]
  have hx64 : 64 ≤ x ^ 2 := by nlinarith only [hx]
  have hm := mul_le_mul_of_nonneg_left hx64 hβ.le
  have hβsmall : β ≤ 1 / 16 := by nlinarith only [hm, hβx₂]
  have hσ : 0 < sqrt β := sqrt_pos.mpr hβ
  have hσsmall : sqrt β ≤ 1 / 4 := (sqrt_le_iff).2 ⟨by norm_num, by nlinarith only [hβsmall]⟩
  have hj2 : 9 ≤ j ^ 2 := by nlinarith only [hj]
  have hX : 2 ≤ j ^ 2 * x := by nlinarith
  have htLow : 1 / sqrt β ≤ (j ^ 2 * x) / sqrt β :=
    div_le_div_of_nonneg_right (by linarith only [hX]) hσ.le
  have htime := activation_time_bounds (a := 1) (H := 1) (β := β) (x := x) (X := j ^ 2 * x)
    (by norm_num) (by norm_num) (by norm_num) hxp (by positivity) hβx hβx₂
  norm_num only [mul_one, sqrt_one, div_one] at htime
  have htUp : (j ^ 2 * x) / sqrt β ≤ 2 * j ^ 2 * x ^ 2 := by nlinarith only [htime.2]
  have hy : 0 < 1 / (j ^ 2 * x) := by positivity
  have hy₂ : 1 / (j ^ 2 * x) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < j ^ 2 * x)).2
    nlinarith only [hX]
  exact ⟨hβ, hβsmall, hσ, hσsmall, htLow, htUp, hy, hy₂⟩

end Euler.PacketScaleActivation


namespace Euler.PacketSourceScaleGuards

open Real Filter Euler.Scale Euler.PacketScaleGeometry Euler.PacketScaleActivation
  Euler.PacketSourceScales Euler.PacketSourceTime Euler.PacketSourceScaleChoice
  Euler.PacketSourceScaleSequence Euler.PacketSourceScaleNormalForm

open scoped Topology

/-- The ratio of consecutive time widths (5.7) is bounded by its normal form. -/
private theorem scaleTimeRatio_le (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 0 < X)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) :
    timeWidth J X (n+1)/timeWidth J X n ≤ sourceTimeRatio J (scaleSequence J X) n := by
  apply (div_le_iff₀ (timeWidth_pos J hJ hX n)).mpr
  rw [timeWidth_succ_eq, sourceNextTimeWidth_eq_mul]
  apply mul_le_mul_of_nonneg_left (sourceTimeWidth_le J hJ X hX hbase n)
  unfold sourceTimeRatio
  positivity

/-- The extra time `2 sqrt (a h) W` is bounded by its normal form. -/
private theorem scaleExtraTime_le (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 0 < X)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    2*sqrt (a*previousShear J X n)*timeWidth J X (n+1) ≤
      2*sqrt (a*exp (scaleSequence J X n/((J-1+n:ℕ):ℝ)^7))*
        sourceNextTimeWidth J (scaleSequence J X) n := by
  have hh := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (previousShear_le_normal J hJ X hbase n) ha)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    (timeWidth_pos J hJ hX (n+1)).le
  simpa only [timeWidth_succ_eq] using hm

/-- The squared previous shear over the current shear is bounded by `parentSquareRatio`. -/
theorem parentRatio_le (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 0 < X)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) :
    previousShear J X n^2/shear J X n ≤ parentSquareRatio J (scaleSequence J X) n := by
  have hh :=
      pow_le_pow_left₀ (previousShear_pos J hX n).le (previousShear_le_normal J hJ X hbase n) 2
  have he : exp (scaleSequence J X n/((J-1+n:ℕ):ℝ)^7)^2 =
      exp (2*scaleSequence J X n/((J-1+n:ℕ):ℝ)^7) := by
    rw [pow_two, ← exp_add]
    congr 1
    ring
  rw [he] at hh
  exact div_le_div_of_nonneg_right hh (exp_pos _).le

/-- The good-stage product of spike, shear and previous shear is bounded by `goodCost`. -/
theorem scaleGoodCost_le (J : ℕ) (hJ : 1 ≤ J) (X : ℝ)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) :
    spike J X n*shear J X n*previousShear J X n ≤ goodCost J (scaleSequence J X) n := by
  exact mul_le_mul_of_nonneg_left (previousShear_le_normal J hJ X hbase n)
    (mul_nonneg (exp_pos _).le (exp_pos _).le)

/-- The extra time `2 sqrt (a h_{n-1}) W_{n+1}` retained after the target time at stage `n`. -/
@[expose] def stageExtraTime (J : ℕ) (X a : ℝ) (n : ℕ) : ℝ :=
  2*sqrt (a*previousShear J X n)*timeWidth J X (n+1)

/-- The extra time weighted by `Θ^60` is at most `δ`. -/
private theorem stageExtraTime_small (J D : ℕ) (hJ : 3 ≤ J) (C c X δ : ℝ)
    (hC : 1 ≤ C) (hX : 8 ≤ X) (hb : NormalFormBounds J D C c X δ)
    (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
    stageExtraTime J X a n * sourceTheta J C (scaleSequence J X) n^60 ≤ δ := by
  have hx1 :=
      quadratic_growth_one_le J (by omega) (scaleSequence J X) (by change 1 ≤ X; linarith only [hX])
    (scaleSequence_succ J X)
  have hθ : 0 ≤ sourceTheta J C (scaleSequence J X) n :=
    le_trans zero_le_one (sourceTheta_bounds (by omega : 1 ≤ J) hC hx1 n).1
  have hfirst := mul_le_mul_of_nonneg_right
    (scaleExtraTime_le J (by omega) X (by linarith only [hX]) hb.initial_shear n a ha)
    (pow_nonneg hθ 60)
  exact hfirst.trans ((hb.normal.extraTime (fun _ ↦ a) (fun _ ↦ ha) (fun _ ↦ ha₂)).term_le n)

/-- Under `NormalFormBounds` the time widths (5.7) at least halve from one stage to the next. -/
private theorem widths_contract (J D : ℕ) (hJ : 3 ≤ J) (C c X δ : ℝ)
    (hX : 8 ≤ X) (hb : NormalFormBounds J D C c X δ) (hδ : δ ≤ 1 / 2) (n : ℕ) :
    timeWidth J X (n+1) ≤ timeWidth J X n/2 := by
  have hh := (scaleTimeRatio_le J (by omega) X (by linarith only [hX]) hb.initial_shear n).trans
    ((hb.normal.width.term_le n).trans hδ)
  have hmul := (div_le_iff₀ (timeWidth_pos J (by omega) (by linarith only [hX]) n)).mp hh
  nlinarith only [hmul]

/-- Under `NormalFormBounds` the geometric error weighted by `Θ^A`, for `A ≤ 60`, is at most `δ`. -/
private theorem coefficient_small (J D : ℕ) (hJ : 3 ≤ J) (C c X δ : ℝ)
    (hC : 1 ≤ C) (hX : 8 ≤ X) (hb : NormalFormBounds J D C c X δ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₂ : ∀ n, a n ≤ 2)
    (A : ℕ) (hA : A ≤ 60) (n : ℕ) :
    geometryError J D C c X a n * sourceTheta J C (scaleSequence J X) n^A ≤ δ := by
  have hx1 :=
      quadratic_growth_one_le J (by omega) (scaleSequence J X) (by change 1 ≤ X; linarith only [hX])
    (scaleSequence_succ J X)
  have hθ := (sourceTheta_bounds (by omega : 1 ≤ J) hC hx1 n).1
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hθ hA)
    (geometryError_nonneg J D C c X a n (le_trans zero_le_one hC) (by linarith only [hX]))
  exact hh.trans ((hb.coefficient a ha ha₂).term_le n)

/-- The strong coefficient-error guard already implies compression
domination; no independent scale choice is required for it. -/
private theorem compression_of_error_small {a ε Θ target G d : ℝ}
    (ha : 1 / 2 ≤ a) (hε : 0 ≤ ε) (hΘ : 0 ≤ Θ) (htarget : target ≤ Θ)
    (hG : 1 ≤ G) (hd : 0 ≤ d)
    (herr : 16 * (ε * Θ * (4 * G) ^ 2 + d) ≤ 1) : 60*(G+d)*target*ε < a := by
  have hprod : 0 ≤ ε*Θ*G^2 := mul_nonneg (mul_nonneg hε hΘ) (sq_nonneg G)
  have hd1 : d ≤ 1 := by nlinarith only [herr, hprod]
  have hGsq : G+d ≤ 2*G^2 := by nlinarith only [hG, hd1, sq_nonneg (G-1)]
  have htargetmul := mul_le_mul_of_nonneg_right htarget hε
  have hfull := mul_le_mul_of_nonneg_left htargetmul (show 0 ≤ 60*(G+d) by positivity)
  have hscale := mul_le_mul_of_nonneg_right hGsq (mul_nonneg hΘ hε)
  nlinarith only [herr, hd, hfull, hscale, ha]

/-- The target time `x_{n+1} / sqrt β` of stage `n`. -/
@[expose] def targetTime (J : ℕ) (X β : ℝ) (n : ℕ) : ℝ := scaleSequence J X (n+1)/sqrt β

/-- The retained horizon at stage `n`: the target time plus the extra time, as in (5.8). -/
@[expose] def horizon (J : ℕ) (X a β : ℝ) (n : ℕ) : ℝ := targetTime J X β n+stageExtraTime J X a n

/-- The numerical guards required at stage `n` of the source construction. -/
structure StageGuards (J D : ℕ) (C c X K : ℝ) (a β : ℕ → ℝ) (n : ℕ) : Prop where
  /-- The amplitude ratio is positive. -/
  epsilon_pos : 0 < epsilon J X (a n) n
  /-- The amplitude ratio is at most one. -/
  epsilon_small : epsilon J X (a n) n ≤ 1
  /-- The square root of `β` is positive. -/
  sigma_pos : 0 < sqrt (β n)
  /-- The square root of `β` is at most `1/4`. -/
  sigma_small : sqrt (β n) ≤ 1/4
  /-- The reciprocal of the next scale is positive. -/
  reciprocal_pos : 0 < (scaleSequence J X (n+1))⁻¹
  /-- The reciprocal of the next scale is at most `1/2`. -/
  reciprocal_small : (scaleSequence J X (n+1))⁻¹ ≤ 1/2
  /-- The target time is at least `1 / sqrt β`. -/
  target_from_sigma : 1/sqrt (β n) ≤ targetTime J X (β n) n
  /-- The target time lies before the horizon. -/
  target_le_horizon : targetTime J X (β n) n ≤ horizon J X (a n) (β n) n
  /-- The horizon is at most `Θ`. -/
  horizon_le_Theta : horizon J X (a n) (β n) n ≤ sourceTheta J C (scaleSequence J X) n
  /-- The extra time is at most `Θ^(-60)`. -/
  extra_time : horizon J X (a n) (β n) n-targetTime J X (β n) n ≤
    1/sourceTheta J C (scaleSequence J X) n^60
  /-- The next time width is at most half the current one. -/
  next_width : timeWidth J X (n+1) ≤ timeWidth J X n/2
  /-- The geometric error, weighted by `10^6 K Θ^40`, is at most one. -/
  geometry_small : 1000000*K*geometryError J D C c X a n*sourceTheta J C (scaleSequence J X) n^40 ≤
      1
  /-- The compression term is dominated by the amplitude `a`. -/
  compression : 60*((1+olderShear J X n)+(priorError J D X n+neighborError J D X c n))*
    targetTime J X (β n) n*epsilon J X (a n) n < a n

/-- Under `NormalFormBounds`, with `a ∈ [1/2, 2]` and `β x^2 ∈ [1/2, 2]`, every stage satisfies
`StageGuards`. -/
theorem stage_guards (J D : ℕ) (hJ : 3 ≤ J) (C c X K δ : ℝ)
    (hC : 4 ≤ C) (hX : 8 ≤ X) (hK : 1 ≤ K) (hδ : δ ≤ 1 / 2)
    (hδK : 1000000 * K * δ ≤ 1) (hb : NormalFormBounds J D C c X δ)
    (a β : ℕ → ℝ) (ha : ∀ n, 1 / 2 ≤ a n) (ha₂ : ∀ n, a n ≤ 2)
    (hβ : ∀ n, 1 / 2 ≤ β n * scaleSequence J X n ^ 2)
    (hβ₂ : ∀ n, β n * scaleSequence J X n ^ 2 ≤ 2) (n : ℕ) :
    StageGuards J D C c X K a β n := by
  have hJ1 : 1 ≤ J := by omega
  have hC1 : 1 ≤ C := by linarith only [hC]
  have hXp : 0 < X := by linarith only [hX]
  have hxn : 8 ≤ scaleSequence J X n := hX.trans (le_scaleSequence J hJ1 X hXp.le n)
  have hj : (3:ℝ) ≤ (J+n:ℕ) := by exact_mod_cast (show 3 ≤ J+n by omega)
  have hact := source_activation_ode_guards hj hxn (hβ n) (hβ₂ n)
  have ht : targetTime J X (β n) n ≤ 2*((J+n:ℕ):ℝ)^2*scaleSequence J X n^2 := by
    simpa only [targetTime, scaleSequence_succ] using hact.2.2.2.2.2.1
  have hx1 : ∀ m, 1 ≤ scaleSequence J X m := fun m ↦
    (by linarith only [hX] : 1 ≤ X).trans (le_scaleSequence J hJ1 X hXp.le m)
  have hθ := (sourceTheta_bounds hJ1 hC1 hx1 n).1
  have hθp : 0 < sourceTheta J C (scaleSequence J X) n := lt_of_lt_of_le zero_lt_one hθ
  have ha₀ : ∀ m, 0 ≤ a m := fun m ↦ by linarith only [ha m]
  have heps : 0 < epsilon J X (a n) n :=
    sqrt_pos.mpr (div_pos (by linarith only [ha n]) (previousShear_pos J hXp n))
  have hextra₀ : 0 ≤ stageExtraTime J X (a n) n := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (timeWidth_pos J hJ1 hXp (n+1)).le
  have hextra := stageExtraTime_small J D hJ C c X δ hC1 hX hb n (a n) (ha₀ n) (ha₂ n)
  have hextra1 : stageExtraTime J X (a n) n ≤ 1 := by
    have hh :=
        mul_le_mul_of_nonneg_left
            (one_le_pow₀ hθ : 1 ≤ sourceTheta J C (scaleSequence J X) n^60) hextra₀
    nlinarith only [hh, hextra, hδ]
  have hpow : 0 < sourceTheta J C (scaleSequence J X) n^60 := pow_pos hθp 60
  have hextraSharp : stageExtraTime J X (a n) n ≤ 1/sourceTheta J C (scaleSequence J X) n^60 :=
    (le_div_iff₀ hpow).mpr (hextra.trans (by linarith only [hδ]))
  have hg : 1 ≤ 1+olderShear J X n := by
    cases n with
    | zero => norm_num [olderShear]
    | succ m =>
      change 1 ≤ 1+previousShear J X m
      linarith only [previousShear_pos J hXp m]
  have hd : 0 ≤ priorError J D X n+neighborError J D X c n := by
    have hp := (previousShear_pos J hXp n).le
    have hk := (previousFrequency_pos J D hXp n).le
    unfold priorError neighborError supportScale
    positivity
  have he0 : geometryError J D C c X a n ≤ 1 := by
    have hh := coefficient_small J D hJ C c X δ hC1 hX hb a ha₀ ha₂ 0 (by omega) n
    norm_num only [pow_zero, mul_one] at hh
    linarith only [hh, hδ]
  have heps1 : epsilon J X (a n) n ≤ 1 := by
    have hG : 1 ≤ (4*(1+olderShear J X n))^2 :=
        by nlinarith only [hg, sq_nonneg (1+olderShear J X n-1)]
    have htG : 1 ≤ sourceTheta J C (scaleSequence J X) n*(4*(1+olderShear J X n))^2 :=
      one_le_mul_of_one_le_of_one_le hθ hG
    have hh := mul_le_mul_of_nonneg_left htG heps.le
    unfold geometryError at he0
    nlinarith only [he0, hh, hd]
  have htθ : targetTime J X (β n) n ≤ sourceTheta J C (scaleSequence J X) n := by
    have hnonneg : 0 ≤ ((J+n:ℕ):ℝ)^2*scaleSequence J X n^2 := by positivity
    have hm :=
        mul_le_mul_of_nonneg_right hC
            (by linarith only [hnonneg] : 0 ≤ 1+((J+n:ℕ):ℝ)^2*scaleSequence J X n^2)
    unfold sourceTheta
    nlinarith only [hm, hnonneg, ht]
  refine ⟨heps, heps1, hact.2.2.1, hact.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
    widths_contract J D hJ C c X δ hX hb hδ n, ?_, ?_⟩
  · simpa only [one_div, scaleSequence_succ] using hact.2.2.2.2.2.2.1
  · simpa only [one_div, scaleSequence_succ] using hact.2.2.2.2.2.2.2
  · simpa only [targetTime, scaleSequence_succ] using hact.2.2.2.2.1
  · exact le_add_of_nonneg_right hextra₀
  · have hnonneg : 0 ≤ ((J+n:ℕ):ℝ)^2*scaleSequence J X n^2 := by positivity
    have hm :=
        mul_le_mul_of_nonneg_right hC
            (by linarith only [hnonneg] : 0 ≤ 1+((J+n:ℕ):ℝ)^2*scaleSequence J X n^2)
    unfold horizon sourceTheta
    nlinarith only [hm, hnonneg, ht, hextra1]
  · simpa only [horizon, add_sub_cancel_left] using hextraSharp
  · have hh := mul_le_mul_of_nonneg_left
      (coefficient_small J D hJ C c X δ hC1 hX hb a ha₀ ha₂ 40 (by omega) n)
      (show 0 ≤ 1000000*K by positivity)
    nlinarith only [hh, hδK]
  · exact compression_of_error_small (ha n) heps.le hθp.le htθ hg hd
      (by simpa only [geometryError, add_assoc] using he0)

end Euler.PacketSourceScaleGuards

end
