/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceSlope
import PDE.Analysis.Scalar.Inequalities

/-!
# Decay of a chart scalar and of its gradient

For a chart scalar `f = (1 - t)^d h(t, x)` we bound `|f(y)|`, `|y|^d |f(y)|` and `|y| ‖∇f(y)‖` on
`ℝ³`, which is the decay that the admissible weights need. The main result is
`Breakdown.CertCell.Instance.scalarRateOfDecay`: if `ScalarSlopeBoundOfJoins` holds, then for valid
chart parameters a chart scalar `S` with `IsJoinedScalar 0 S` and `IsFlatAtOrigin S` has one `B`
that bounds all three. `NavierStokes.Unforced.CertCell.CellLayerConclusion` applies it to
`Breakdown.CertCell.Instance.scalarSlopeBoundOfJoins` for the field `rate` of
`Breakdown.CertCell.instanceParts_holds`.

## Motivation

The admissible weights must decay: `|y| w(y)` bounded for the weights `eps`,
`|y|² w(y)` bounded for the weights `mu`, and `|y| |∇w(y)|` bounded. Does a chart scalar
with decay exponent `d` have these properties? The module proves the proposition
`ScalarRateOfDecay`. It serves the instance part of the cell layer (question `unforced`).

## The idea

A chart scalar is `(1 - t)^d h(t, x)` with the chart coordinate `t = |y|/(|y| + L₀)`, the
height ratio `x = y₃/|y|` and the spline value `h`, which is bounded on `[0, 1] × [-1, 1]`.
Since `|y| (1 - t) = |y| L₀/(|y| + L₀) ≤ L₀`, the product `|y|^d (1 - t)^d` is at most
`L₀^d`. For the gradient, the function is Lipschitz near `y` with constant `M/|y|`: the
variation of `t` between `x` and `y` is at most `|x - y|/|y|`, that of the height ratio at
most `2|x - y|/|y|`, and `h` has bounded slopes in `t` and `x`. A function that is Lipschitz
with constant `L` has a derivative of norm at most `L`.

## Main results

* **all** `Breakdown.CertCell.Instance.scalarRateOfDecay`: `ScalarSlopeBoundOfJoins` implies
  `ScalarRateOfDecay`. The conclusion: for valid chart parameters and a chart scalar `S` with
  `IsJoinedScalar 0 S` that is flat at the origin (`IsFlatAtOrigin`), there is `B` with
  `|f(y)| ≤ B`, `|y|^d |f(y)| ≤ B` and `|y| ‖∇f(y)‖ ≤ B` for all `y`, where `f = S.eval P`
  and `d = S.decay`.
* **general lemma** `Breakdown.CertCell.Instance.Internal.Rate.norm_mul_one_sub_chart`:
  `|y| (1 - t(y)) ≤ L₀`.
* **general lemma** `Breakdown.CertCell.Instance.Internal.Rate.norm_mul_chart_sub`:
  `|y| |t(x) - t(y)| ≤ |x - y|`.

There are 2 further lemmas: `|x| ≤ 1` and `|(1 - a)^d| ≤ 1`.

## Relations

The module uses the slope bounds of the spline value from
`NavierStokes.Unforced.CertCell.InstanceSlope` (`half_t_bound`, `half_x_bound`, `half_bound`,
`height_slope`, `eval_eq`). From the same module it uses
`PDE.Analysis.abs_one_sub_pow_sub_pow_le`, the bound
`|(1 - a)^d - (1 - b)^d| ≤ d |a - b|` for `a`, `b` in `[0, 1]`, and
`Breakdown.CertCell.Instance.Internal.Slope.chart_mem`, which says that `t` is in `[0, 1]`.
The propositions are defined in
`NavierStokes.Unforced.CertCell.InstanceStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`, in the field `rate` of
`Breakdown.CertCell.instanceParts_holds`.

## What stays open

`ScalarSlopeBoundOfJoins` is a hypothesis of the statement;
`NavierStokes.Unforced.CertCell.InstanceSlope` proves it. The bound `B` is not explicit in
the statement.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.GivenFields

namespace Internal.Rate

/-- For valid chart parameters `P` and every `y`, `‖y‖ * (1 - chartT P y) ≤ P.L0`, where
`chartT P y = ‖y‖ / (‖y‖ + P.L0)` is the chart coordinate. -/
theorem norm_mul_one_sub_chart (P : ChartParams) (hP : IsChartParams P) (y : Space) :
    ‖y‖ * (1 - chartT P y) ≤ P.L0 := by
  have hL := hP.L0_pos
  have hd : 0 < ‖y‖ + P.L0 := add_pos_of_nonneg_of_pos (norm_nonneg y) hL
  have e : 1 - chartT P y = P.L0 / (‖y‖ + P.L0) := by
    unfold chartT
    field_simp
    ring
  rw [e, ← mul_div_assoc, div_le_iff₀ hd]
  nlinarith [norm_nonneg y]

/-- For valid chart parameters `P` and all `x`, `y`, `‖y‖ * |chartT P x - chartT P y| ≤ ‖x - y‖`,
where `chartT P y = ‖y‖ / (‖y‖ + P.L0)` is the chart coordinate. -/
theorem norm_mul_chart_sub (P : ChartParams) (hP : IsChartParams P) (y x : Space) :
    ‖y‖ * |chartT P x - chartT P y| ≤ ‖x - y‖ := by
  have hL := hP.L0_pos
  have hy : 0 < ‖y‖ + P.L0 := add_pos_of_nonneg_of_pos (norm_nonneg y) hL
  have hx : 0 < ‖x‖ + P.L0 := add_pos_of_nonneg_of_pos (norm_nonneg x) hL
  have e : chartT P x - chartT P y = P.L0 * (‖x‖ - ‖y‖) / ((‖x‖ + P.L0) * (‖y‖ + P.L0)) := by
    unfold chartT
    rw [div_sub_div _ _ hx.ne' hy.ne']
    congr 1
    ring
  have h1 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have h2 : ‖y‖ * P.L0 ≤ (‖x‖ + P.L0) * (‖y‖ + P.L0) := by
    nlinarith [norm_nonneg x, norm_nonneg y]
  rw [e, abs_div, abs_mul, abs_of_pos hL, abs_of_pos (mul_pos hx hy), ← mul_div_assoc,
    div_le_iff₀ (mul_pos hx hy)]
  calc ‖y‖ * (P.L0 * |‖x‖ - ‖y‖|) = (‖y‖ * P.L0) * |‖x‖ - ‖y‖| := by ring
    _ ≤ ((‖x‖ + P.L0) * (‖y‖ + P.L0)) * ‖x - y‖ := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = ‖x - y‖ * ((‖x‖ + P.L0) * (‖y‖ + P.L0)) := by ring

end Internal.Rate

open Internal.Slope Internal.Rate in
/-- `ScalarSlopeBoundOfJoins` implies `ScalarRateOfDecay`. The conclusion: for valid chart
parameters and a chart scalar `S` with `IsJoinedScalar 0 S` that is flat at the origin
(`IsFlatAtOrigin`), there is `B` with `|f(y)| ≤ B`, `|y|^d |f(y)| ≤ B` and `|y| ‖∇f(y)‖ ≤ B` for all
`y`, where `f = S.eval P` and `d = S.decay`. -/
theorem scalarRateOfDecay (_hlip : ScalarSlopeBoundOfJoins) : ScalarRateOfDecay := by
  intro P S hP hS hF
  obtain ⟨v, hvu, hvl⟩ := hF
  obtain ⟨A, hA0, hA⟩ := half_t_bound S hS
  obtain ⟨C, hC0, hC⟩ := half_x_bound S hS v hvu hvl
  obtain ⟨B, hB0, hB⟩ := half_bound S A C hA hC hA0
  have hL := hP.L0_pos
  have ev : ∀ z, S.eval P z = (1 - chartT P z) ^ S.decay * halfVal S (chartT P z) (heightRatio z) :=
    fun z => congrFun (eval_eq P S) z
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = S.decay * B + A + 2 * C := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  refine ⟨max B (max (P.L0 ^ S.decay * B) M), fun y => ⟨?_, ?_, ?_⟩⟩
  · have ht := Breakdown.CertCell.Instance.Internal.Slope.chart_mem P hP y
    refine le_max_of_le_left ?_
    rw [ev, abs_mul]
    calc _ ≤ 1 * B := mul_le_mul (abs_one_sub_pow_le_one _ ht) (hB _ ht _ (CellCert.GivenFields.height_abs_le y)) (abs_nonneg _)
          zero_le_one
      _ = B := one_mul B
  · have ht := Breakdown.CertCell.Instance.Internal.Slope.chart_mem P hP y
    have h0 : 0 ≤ 1 - chartT P y := by linarith [ht.2]
    have h1 : ‖y‖ ^ S.decay * |(1 - chartT P y) ^ S.decay| ≤ P.L0 ^ S.decay := by
      rw [abs_of_nonneg (pow_nonneg h0 _), ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) h0) (norm_mul_one_sub_chart P hP y) _
    refine le_max_of_le_right (le_max_of_le_left ?_)
    rw [ev, abs_mul, ← mul_assoc]
    exact mul_le_mul h1 (hB _ ht _ (CellCert.GivenFields.height_abs_le y)) (abs_nonneg _) (by positivity)
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hy
    · rw [← h0, zero_mul]
      exact hM0
    · have key : ∀ x, ‖S.eval P x - S.eval P y‖ ≤ M / ‖y‖ * ‖x - y‖ := by
        intro x
        rw [ev, ev, Real.norm_eq_abs]
        have ha := Breakdown.CertCell.Instance.Internal.Slope.chart_mem P hP x
        have hb := Breakdown.CertCell.Instance.Internal.Slope.chart_mem P hP y
        have hu := CellCert.GivenFields.height_abs_le x
        have hw := CellCert.GivenFields.height_abs_le y
        have e1 : (1 - chartT P x) ^ S.decay * halfVal S (chartT P x) (heightRatio x) -
            (1 - chartT P y) ^ S.decay * halfVal S (chartT P y) (heightRatio y) =
            ((1 - chartT P x) ^ S.decay - (1 - chartT P y) ^ S.decay) *
                halfVal S (chartT P x) (heightRatio x) +
              (1 - chartT P y) ^ S.decay *
                ((halfVal S (chartT P x) (heightRatio x) - halfVal S (chartT P y) (heightRatio x)) +
                  (halfVal S (chartT P y) (heightRatio x) - halfVal S (chartT P y) (heightRatio y))) := by
          ring
        have p5 : |halfVal S (chartT P y) (heightRatio x) - halfVal S (chartT P y) (heightRatio y)| ≤
            C * |heightRatio x - heightRatio y| := by
          refine (hC _ hb _ _ hu hw).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hb.2) hC0
        have q1 : |chartT P x - chartT P y| ≤ ‖x - y‖ / ‖y‖ := by
          rw [le_div_iff₀ hy]
          linarith [norm_mul_chart_sub P hP y x]
        have q2 : |heightRatio x - heightRatio y| ≤ 2 * ‖x - y‖ / ‖y‖ := by
          rw [le_div_iff₀ hy]
          linarith [height_slope x y]
        have s1 : |((1 - chartT P x) ^ S.decay - (1 - chartT P y) ^ S.decay) *
            halfVal S (chartT P x) (heightRatio x)| ≤ S.decay * |chartT P x - chartT P y| * B := by
          rw [abs_mul]
          exact mul_le_mul (abs_one_sub_pow_sub_pow_le S.decay ha hb) (hB _ ha _ hu) (abs_nonneg _) (by positivity)
        have s2 : |(1 - chartT P y) ^ S.decay *
            ((halfVal S (chartT P x) (heightRatio x) - halfVal S (chartT P y) (heightRatio x)) +
              (halfVal S (chartT P y) (heightRatio x) - halfVal S (chartT P y) (heightRatio y)))| ≤
            A * |chartT P x - chartT P y| + C * |heightRatio x - heightRatio y| := by
          rw [abs_mul]
          calc _ ≤ 1 * (A * |chartT P x - chartT P y| + C * |heightRatio x - heightRatio y|) :=
                mul_le_mul (abs_one_sub_pow_le_one _ hb)
                  ((abs_add_le _ _).trans (add_le_add (hA _ hu _ ha _ hb) p5)) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        have s3 := abs_add_le (((1 - chartT P x) ^ S.decay - (1 - chartT P y) ^ S.decay) *
            halfVal S (chartT P x) (heightRatio x))
          ((1 - chartT P y) ^ S.decay *
            ((halfVal S (chartT P x) (heightRatio x) - halfVal S (chartT P y) (heightRatio x)) +
              (halfVal S (chartT P y) (heightRatio x) - halfVal S (chartT P y) (heightRatio y))))
        have r1 : S.decay * |chartT P x - chartT P y| * B ≤ S.decay * B * (‖x - y‖ / ‖y‖) := by
          calc S.decay * |chartT P x - chartT P y| * B = (S.decay * B) * |chartT P x - chartT P y| := by ring
            _ ≤ (S.decay * B) * (‖x - y‖ / ‖y‖) := mul_le_mul_of_nonneg_left q1 (by positivity)
        have r2 : A * |chartT P x - chartT P y| ≤ A * (‖x - y‖ / ‖y‖) := mul_le_mul_of_nonneg_left q1 hA0
        have r3 : C * |heightRatio x - heightRatio y| ≤ C * (2 * ‖x - y‖ / ‖y‖) :=
          mul_le_mul_of_nonneg_left q2 hC0
        have eM : M / ‖y‖ * ‖x - y‖ =
            S.decay * B * (‖x - y‖ / ‖y‖) + A * (‖x - y‖ / ‖y‖) + C * (2 * ‖x - y‖ / ‖y‖) := by
          rw [hM]
          ring
        rw [e1, eM]
        linarith
      have hd := norm_fderiv_le_of_lip' ℝ (div_nonneg hM0 hy.le) (Filter.Eventually.of_forall key)
      unfold PieceWeights.wtGrad
      calc ‖y‖ * ‖fderiv ℝ (S.eval P) y‖ ≤ ‖y‖ * (M / ‖y‖) := mul_le_mul_of_nonneg_left hd hy.le
        _ = M := by field_simp

end Instance

end CertCell

end Breakdown
