/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FreezingInterpolation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TorusFourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Two elementary estimates of the freezing argument: the cutoff coefficient and interpolation

The coefficient `f = χ (B(a) - B)`, with `B` Lipschitz and `χ` a cutoff to the ball of radius `2 r`
about `a`, is small in `C^{0,1/2}`. By `TorusEuler.localizedCoefficient_holderHalf`, `‖f‖ ≤ 2 r L`
and `‖f(x) - f(y)‖ ≤ max(4, 1 + 2 C) L √r √(dist(x, y))`, with Lipschitz constants `L` of `B` and
`C / r` of `χ`. `TorusEuler.unitTorus_sup_le_holderHalf_add_l2` bounds `sup ‖v‖` on the torus by
`ε H + ε⁻³ ‖v‖_{L²}`, with Hölder constant `H` and `0 < ε ≤ 1`.
`Euler.Torus.Endpoint.FreezingLocalization` uses both.

## Motivation

The proof of Lemma A.2 of the paper (Appendix A) uses two elementary facts. First, near the
frozen label `a₀` the coefficient `χ (B₀ - B)`, cut off to the ball of radius `2 r`, is small:
its supremum is of order `r`, its Lipschitz constant does not depend on `r`, and so its Hölder
norm of exponent `1/2` is of order `r^{1/2}`. This smallness lets the second term of (A.7) be
absorbed. Second, the supremum of a Hölder function is bounded by a small multiple of its Hölder
constant plus a large multiple of its `L²` norm, which is how the lower-order term `‖v‖_∞` is
reduced to the `L²` norm that coercivity controls. This module proves both. Lemma A.2 gives
Theorem A.1 and through it Theorem 4.2.

## The idea

For the cutoff: on the support of `χ` the distance to `a₀` is at most `2 r`, so
`‖B(a₀) - B(x)‖ ≤ 2 r L` for a Lipschitz constant `L` of `B`. The increment of `χ (B₀ - B)` is
`(χ(x) - χ(y)) (B₀ - B(x)) + χ(y) (B(y) - B(x))`; the first term is at most
`(C / r) d · 2 r L` and the second at most `L d`, with `d = dist(x, y)`. For `d ≤ r` the Lipschitz
bound gives `d ≤ √r √d`, and for `d > r` the supremum bound gives `4 r L ≤ 4 L √r √d`.

For the interpolation: if `‖v(a)‖` is large at a point `a`, then by Hölder continuity `‖v‖` is at
least `‖v(a)‖ - ε H` on the ball of radius `ε²` about `a`. On the torus with the maximum metric
this ball has measure at least `ε⁶`, so the `L²` norm is at least `ε³ (‖v(a)‖ - ε H)`.

## Main results

* **lemma** `TorusEuler.localizedCoefficient_holderHalf`: on a metric space, let `χ` have values
  in `[0, 1]`, vanish at distance more than `2 r` from `a`, and be Lipschitz with constant
  `C / r`; let `B` be Lipschitz with constant `L`. Then `f = χ (B(a) - B)` satisfies
  `‖f‖ ≤ 2 r L`, is Lipschitz with constant `(1 + 2 C) L`, and
  `‖f(x) - f(y)‖ ≤ max(4, 1 + 2 C) L √r √(dist(x, y))`.
* **lemma** `TorusEuler.unitTorus_sup_le_holderHalf_add_l2`: for a continuous function `v` on
  the torus with `‖v(a) - v(b)‖ ≤ H √(dist(a, b))` and for `0 < ε ≤ 1`,
  `sup ‖v‖ ≤ ε H + ε⁻³ ‖v‖_{L²}`.
* **lemma** `TorusEuler.unitTorusMeasure_closedBall`: a closed ball of radius `r ≥ 0` of the
  torus has Haar measure `min(1, 2 r)³`.

## Relations

The Haar measure of the torus is `TorusEuler.unitTorusMeasure`
(`Euler.Torus.Fourier.TorusFourier`). `Euler.Torus.Endpoint.FreezingLocalization` uses
`localizedCoefficient_holderHalf` for the near part of the source in (A.7) and
`unitTorus_sup_le_holderHalf_add_l2` to absorb the supremum.
`Euler.Torus.Endpoint.SpatialRegularity` uses the interpolation for the difference quotients of
a solution.

## What stays open

Both statements are elementary and have no hypotheses left to other modules. The constants `2`,
`max(4, 1 + 2 C)` and `1` are explicit; in the paper they are unnamed constants `C`. The cutoff
`χ` with these properties is constructed in `Euler.Torus.Endpoint.FreezingLocalization`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TorusEuler

local notation "Labels" => UnitAddTorus (Fin 3)

/-- Exact ball mass for the product metric and normalized Haar measure on the unit torus: the
closed ball of radius `r ≥ 0` about any point has measure `min(1, 2 r)³`. The distance of the
torus is the maximum of the distances of the three coordinates on the circle of length one, so
the ball is a product of three arcs. The interpolation estimate below uses the lower bound
`ε⁶` for the ball of radius `ε²`. -/
theorem unitTorusMeasure_closedBall (a : Labels) {r : ℝ} (hr : 0 ≤ r) :
    unitTorusMeasure (Metric.closedBall a r) = ENNReal.ofReal ((min 1 (2 * r)) ^ 3) := by
  have hc (x : UnitAddCircle) :
      AddCircle.haarAddCircle (Metric.closedBall x r) = ENNReal.ofReal (min 1 (2 * r)) := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      simp
    rw [← hvol]
    exact AddCircle.volume_closedBall 1 r
  rw [unitTorusMeasure, Measure.pi_closedBall _ _ hr]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (le_min (by norm_num) (by positivity))]

/-- The interpolation step in Appendix A, with the product metric on the unit torus.
The real square root of the squared norm integral is the spatial `L²` norm. Precisely: for a
continuous function `v` on the torus with values in a normed group, with
`‖v a - v b‖ ≤ H √(dist a b)` for all `a`, `b`, and for `0 < ε ≤ 1`, the supremum of `‖v‖` is at
most `ε H + ε⁻³ (∫ ‖v‖²)^{1/2}`. In the paper this is the bound
`‖v‖_∞ ≤ ε ‖v‖_{C^{0,1/2}} + C ε⁻³ ‖v‖_{L²}`, here with `C = 1`;
`freezing_torus_absorb_supremum` in `Euler.Torus.Endpoint.FreezingLocalization` uses it to remove
the supremum from the freezing estimate. The proof averages over the ball of radius `ε²` about a
point, on which `‖v‖` stays above its value at the center minus `ε H`. -/
theorem unitTorus_sup_le_holderHalf_add_l2 {E : Type*} [NormedAddCommGroup E]
    (v : C(Labels, E)) {ε H : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ a b, ‖v a - v b‖ ≤ H * Real.sqrt (dist a b)) :
    ‖v‖ ≤ ε * H + ε⁻¹ ^ 3 * Real.sqrt (∫ b, ‖v b‖ ^ 2 ∂unitTorusMeasure) := by
  rw [ContinuousMap.norm_le_of_nonempty]
  intro a
  let S := Metric.closedBall a (ε ^ 2)
  let m := max 0 (‖v a‖ - ε * H)
  have hm : 0 ≤ m := le_max_left _ _
  have hSmeas : MeasurableSet S := measurableSet_closedBall
  -- the ball of radius `ε ^ 2` has measure at least `ε ^ 6`
  have hball : ε ^ 6 ≤ unitTorusMeasure.real S := by
    have hmin : ε ^ 2 ≤ min 1 (2 * ε ^ 2) :=
      le_min (by simpa only [one_pow] using pow_le_pow_left₀ hε.le hε1 2)
        (by linarith only [sq_nonneg ε])
    have hpow := pow_le_pow_left₀ (sq_nonneg ε) hmin 3
    rw [measureReal_def, unitTorusMeasure_closedBall a (sq_nonneg ε),
      ENNReal.toReal_ofReal (by positivity)]
    simpa only [← pow_mul] using hpow
  have hg : Integrable (fun b => ‖v b‖ ^ 2) unitTorusMeasure := by
    rw [← integrableOn_univ]
    exact (v.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_univ
  -- on the ball, `‖v‖` is at least `m`, the positive part of `‖v a‖ - ε H`
  have hpoint (b : Labels) (hb : b ∈ S) : m ≤ ‖v b‖ := by
    have hdist : dist a b ≤ ε ^ 2 := (dist_comm b a) ▸ (Metric.mem_closedBall.mp hb)
    have hsqrt : Real.sqrt (dist a b) ≤ ε := by
      simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hdist
    have hf := (hholder a b).trans (mul_le_mul_of_nonneg_left hsqrt hH)
    apply max_le (norm_nonneg _)
    have htri := norm_sub_norm_le (v a) (v b)
    linarith
  -- so the integral of `‖v‖ ^ 2` is at least `ε ^ 6 m ^ 2`
  have hbound : (m * ε ^ 3) ^ 2 ≤ ∫ b, ‖v b‖ ^ 2 ∂unitTorusMeasure := by
    calc
      (m * ε ^ 3) ^ 2 = ε ^ 6 * m ^ 2 := by ring
      _ ≤ unitTorusMeasure.real S * m ^ 2 := mul_le_mul_of_nonneg_right hball (sq_nonneg _)
      _ = ∫ _ in S, m ^ 2 ∂unitTorusMeasure := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ b in S, ‖v b‖ ^ 2 ∂unitTorusMeasure := by
        apply integral_mono_ae (integrable_const _) hg.integrableOn
        filter_upwards [ae_restrict_mem hSmeas] with b hb
        exact pow_le_pow_left₀ hm (hpoint b hb) 2
      _ ≤ ∫ b, ‖v b‖ ^ 2 ∂unitTorusMeasure :=
        setIntegral_le_integral hg (ae_of_all _ fun _ => sq_nonneg _)
  have hnorm : m ≤ Real.sqrt (∫ b, ‖v b‖ ^ 2 ∂unitTorusMeasure) / ε ^ 3 :=
    (le_div_iff₀ (pow_pos hε 3)).mpr (Real.le_sqrt_of_sq_le hbound)
  have hsub : ‖v a‖ - ε * H ≤ m := le_max_right _ _
  rw [inv_pow, ← div_eq_inv_mul]
  linarith

/-- A localized coefficient has a small supremum and a radius-independent
Lipschitz bound. Together these give a half-Hölder seminorm of order `√r`. Precisely: on a
pseudometric space let `χ` have values in `[0, 1]`, vanish at distance more than `2 r` from the
point `a`, and be Lipschitz with constant `C / r`, and let `B` be Lipschitz with constant `L`,
with values in a normed space. Then `f = χ • (B a - B ·)` satisfies `‖f x‖ ≤ 2 r L`,
`‖f x - f y‖ ≤ (1 + 2 C) L dist x y` and
`‖f x - f y‖ ≤ max(4, 1 + 2 C) L √r √(dist x y)`. This is the bound of the paper for the
coefficient `χ (B₀ - B)` of the near term of (A.7), whose Hölder norm of exponent `1/2` is of
order `r^{1/2}`; `exists_freezing_near_source` in `Euler.Torus.Endpoint.FreezingLocalization`
uses it. The proof bounds the supremum on the support of `χ`, splits the increment into the
increment of `χ` and that of `B`, and then uses the Lipschitz bound for distances up to `r` and
the supremum bound beyond. -/
theorem localizedCoefficient_holderHalf {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : X) (χ : X → ℝ) (B : X → E)
    {r C L : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hsupp : ∀ x, 2 * r < dist x a → χ x = 0)
    (hχlip : ∀ x y, ‖χ x - χ y‖ ≤ C / r * dist x y)
    (hBlip : ∀ x y, ‖B x - B y‖ ≤ L * dist x y) :
    let f := fun x => χ x • (B a - B x)
    (∀ x, ‖f x‖ ≤ 2 * r * L) ∧
      (∀ x y, ‖f x - f y‖ ≤ (1 + 2 * C) * L * dist x y) ∧
      (∀ x y, ‖f x - f y‖ ≤ max 4 (1 + 2 * C) * L * Real.sqrt r * Real.sqrt (dist x y)) := by
  let f := fun x => χ x • (B a - B x)
  change (∀ x, ‖f x‖ ≤ 2 * r * L) ∧
    (∀ x y, ‖f x - f y‖ ≤ (1 + 2 * C) * L * dist x y) ∧
    (∀ x y, ‖f x - f y‖ ≤ max 4 (1 + 2 * C) * L * Real.sqrt r * Real.sqrt (dist x y))
  have hχnorm (x : X) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ x).1]
    exact (hχ x).2
  have hnear (x : X) (hx : dist x a ≤ 2 * r) : ‖B a - B x‖ ≤ L * (2 * r) := by
    rw [dist_comm x a] at hx
    exact (hBlip a x).trans (mul_le_mul_of_nonneg_left hx hL)
  -- the supremum: on the support of `χ` the coefficient differs from `B a` by at most `2 r L`
  have hsup (x : X) : ‖f x‖ ≤ 2 * r * L := by
    by_cases hx : dist x a ≤ 2 * r
    · calc
        ‖f x‖ = ‖χ x‖ * ‖B a - B x‖ := norm_smul _ _
        _ ≤ 1 * (L * (2 * r)) := mul_le_mul (hχnorm _) (hnear x hx) (norm_nonneg _) zero_le_one
        _ = 2 * r * L := by ring
    · simp only [f, hsupp x (lt_of_not_ge hx), zero_smul, norm_zero]
      positivity
  -- the Lipschitz bound when one of the points is within `2 r` of `a`: the increment of `χ`
  -- costs `(C / r) · 2 r L` and the increment of `B` costs `L`
  have hlipNear (x y : X) (hx : dist x a ≤ 2 * r) :
      ‖f x - f y‖ ≤ (1 + 2 * C) * L * dist x y := by
    have hsplit : f x - f y = (χ x - χ y) • (B a - B x) + χ y • (B y - B x) := by
      simp only [f, sub_smul, smul_sub]
      abel
    have hdy : ‖B y - B x‖ ≤ L * dist x y := by
      rw [dist_comm x y]
      exact hBlip y x
    rw [hsplit]
    calc
      _ ≤ ‖χ x - χ y‖ * ‖B a - B x‖ + ‖χ y‖ * ‖B y - B x‖ := by
        simpa only [norm_smul] using norm_add_le ((χ x - χ y) • (B a - B x)) (χ y • (B y - B x))
      _ ≤ (C / r * dist x y) * (L * (2 * r)) + 1 * (L * dist x y) :=
        add_le_add
          (mul_le_mul (hχlip x y) (hnear x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (hχnorm _) hdy (norm_nonneg _) zero_le_one)
      _ = (1 + 2 * C) * L * dist x y := by
        field_simp [hr.ne']
        ring
  have hlip (x y : X) : ‖f x - f y‖ ≤ (1 + 2 * C) * L * dist x y := by
    by_cases hx : dist x a ≤ 2 * r
    · exact hlipNear x y hx
    by_cases hy : dist y a ≤ 2 * r
    · rw [norm_sub_rev, dist_comm x y]
      exact hlipNear y x hy
    · simp only [f, hsupp x (lt_of_not_ge hx), hsupp y (lt_of_not_ge hy), zero_smul,
        sub_zero, norm_zero]
      positivity
  -- the Hölder bound: Lipschitz for `d ≤ r`, twice the supremum for `d > r`
  refine ⟨hsup, hlip, fun x y => ?_⟩
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have hcoef : 0 ≤ max 4 (1 + 2 * C) * L :=
    mul_nonneg (zero_le_four.trans (le_max_left _ _)) hL
  have ht : ‖f x - f y‖ ≤ 4 * r * L := by
    linarith only [(norm_sub_le (f x) (f y)).trans (add_le_add (hsup x) (hsup y))]
  change ‖f x - f y‖ ≤ max 4 (1 + 2 * C) * L * Real.sqrt r * Real.sqrt d
  rw [mul_assoc (max 4 (1 + 2 * C) * L)]
  by_cases hsmall : d ≤ r
  · have hd' : d ≤ Real.sqrt r * Real.sqrt d := by
      conv_lhs => rw [← Real.sq_sqrt hd, pow_two]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsmall) (Real.sqrt_nonneg _)
    have hmono : (1 + 2 * C) * L ≤ max 4 (1 + 2 * C) * L :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hL
    exact (hlip x y).trans (mul_le_mul hmono hd' hd hcoef)
  · have hr' : r ≤ Real.sqrt r * Real.sqrt d := by
      conv_lhs => rw [← Real.sq_sqrt hr.le, pow_two]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge hsmall)))
        (Real.sqrt_nonneg _)
    calc
      ‖f x - f y‖ ≤ 4 * r * L := ht
      _ = (4 * L) * r := by ring
      _ ≤ (max 4 (1 + 2 * C) * L) * (Real.sqrt r * Real.sqrt d) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) hr' hr.le hcoef

end TorusEuler
