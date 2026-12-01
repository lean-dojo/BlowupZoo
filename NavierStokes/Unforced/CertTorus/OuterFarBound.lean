/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertTorus.DecayStatements
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The integral in time of the far majorant decays like `R^{-min(γ, n + 1)}`

For `R ≥ 1` the integral over `τ > 0` of `(1 + τ)^{-(1 + n/2)} farMajorant γ τ R`, with
`farMajorant γ τ R = τ^{-1/2} min(1, (√(1 + τ)/R)^γ)`, is at most `K R^{-min(γ, n + 1)}`.
`Breakdown.FarField.outerFarBound_holds` proves this proposition, `OuterFarBound`, for `n ≤ 2`,
`γ ≥ 0` and `γ ≠ n + 1`, with `K` independent of `R`. It is one of the two integrals in time to
which the weighted bound of `profileOp` reduces. `Breakdown.FarField.farFieldDecay_holds` of
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it, as a hypothesis of
`Breakdown.FarField.opWeightedBound_of_split`.

## Motivation

The weighted bound of the operator `profileOp` reduces to two integrals over the time `τ`.
This module treats the first, with `farMajorant γ τ R = τ^{-1/2} min(1, (√(1 + τ)/R)^γ)`: for
`n ≤ 2` and `γ ≥ 0`, `γ ≠ n + 1`, the integral of `(1 + τ)^{-(1 + n/2)} farMajorant γ τ R` over
`τ > 0` is at most `K R^{-min(γ, n + 1)}` for `R ≥ 1`. This is the proposition `OuterFarBound`.
It serves the decay of the far field in the proof that a weak profile gives a profile, on
the way from a cell system to the statement on the torus (question `unforced`).

## The idea

For `x > 0` and `0 ≤ c ≤ γ`, `min(1, x^γ) ≤ x^c`. So the integrand is at most
`R^{-c} τ^{-1/2} (1 + τ)^{c/2 - b}` with `b = 1 + n/2`. If `γ < n + 1`, take `c = γ`: the power
of `τ` at infinity is below `-1`, the integral converges, and the result is `K R^{-γ}`. If
`γ > n + 1`, take `c = min(γ, n + 2)` and split at `τ = R²`. On `(0, R²]` the bound with `c`
integrates to a constant times `R^{-c} R^{c - n - 1}`. On `(R², ∞)` use `min ≤ 1`: the integrand
is at most `τ^{-1/2 - b}`, whose integral is a constant times `R^{-(n + 1)}`.

## Main results

* **general lemma** `Breakdown.FarField.outerFarBound_holds`: the proposition `OuterFarBound`. For
  `n ≤ 2`, `γ ≥ 0` and `γ ≠ n + 1` there is `K` such that for `R ≥ 1` the function
  `τ ↦ (1 + τ)^{-(1 + n/2)} farMajorant γ τ R` is integrable on `(0, ∞)` with integral at most
  `K R^{-min(γ, n + 1)}`.
* **general lemma** `Breakdown.FarField.OuterFar.Internal.pointwise_weight`: for `τ > 0`, `R > 0`
  and `0 ≤ c ≤ γ`, `(1 + τ)^{-b} farMajorant γ τ R ≤ R^{-c} τ^{-1/2} (1 + τ)^{c/2 - b}`.
* **general lemma** `Breakdown.FarField.OuterFar.Internal.pointwise_tail`: for `b ≥ 0`,
  `(1 + τ)^{-b} farMajorant γ τ R ≤ τ^{-1/2 - b}`.
* **general lemma** `PDE.Analysis.min_one_rpow_le` (in `PDE.Analysis.Scalar.Powers.Basic`),
  `PDE.Analysis.integral_Ioc_rpow` (in `PDE.Analysis.MeasureTheory.IntervalIntegral`): `min(1, x^γ) ≤ x^c`
  for `x > 0`, `0 ≤ c ≤ γ`; and `∫ τ^a dτ = T^{a+1}/(a + 1)` over `(0, T]` for `a > -1`.

There are 3 further lemmas.

## Relations

`Breakdown.FarField.OuterFarBound` and `Breakdown.FarField.farMajorant` are defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`; it is a hypothesis of
`Breakdown.FarField.opWeightedBound_of_split`.

The module uses the shared lemmas `PDE.Analysis.setIntegral_Ioi_le_integral_Ioc_add_Ioi` of
`PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

Nothing: the bound is a lemma on an integral over the half line, proved as stated. The case
`γ = n + 1` is excluded.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real intervalIntegral

noncomputable section

namespace Breakdown.FarField

namespace OuterFar.Internal

lemma integrand_nonneg {b γ τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) :
    0 ≤ (1 + τ) ^ (-b) * farMajorant γ τ R := by
  unfold farMajorant
  have hx : 0 < Real.sqrt (1 + τ) / R := div_pos (Real.sqrt_pos.2 (by linarith)) hR
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_min zero_le_one (Real.rpow_nonneg hx.le _)))

/-- For `τ > 0`, `R > 0` and `0 ≤ c ≤ γ`, `(1 + τ)^{-b} farMajorant γ τ R ≤ R^{-c} τ^{-1/2} (1 +
τ)^{c/2 - b}`. -/
lemma pointwise_weight {b γ c τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hc : 0 ≤ c) (hcγ : c ≤ γ) :
    (1 + τ) ^ (-b) * farMajorant γ τ R ≤ R ^ (-c) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (c / 2 - b)) := by
  have h1 : 0 < 1 + τ := by linarith
  have hx : 0 < Real.sqrt (1 + τ) / R := div_pos (Real.sqrt_pos.2 h1) hR
  have hm := min_one_rpow_le hx hc hcγ
  have hxc : (Real.sqrt (1 + τ) / R) ^ c = (1 + τ) ^ (c / 2) * R ^ (-c) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) hR.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h1.le,
      Real.rpow_neg hR.le, div_eq_mul_inv, show (1 / (2 : ℝ)) * c = c / 2 by ring]
  unfold farMajorant
  rw [inv_sqrt_eq_rpow_neg_half hτ]
  have hp : 0 ≤ (1 + τ) ^ (-b) * τ ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg hτ.le _)
  calc (1 + τ) ^ (-b) * (τ ^ (-(1 / 2 : ℝ)) * min 1 ((Real.sqrt (1 + τ) / R) ^ γ))
      = ((1 + τ) ^ (-b) * τ ^ (-(1 / 2 : ℝ))) * min 1 ((Real.sqrt (1 + τ) / R) ^ γ) := by ring
    _ ≤ ((1 + τ) ^ (-b) * τ ^ (-(1 / 2 : ℝ))) * ((1 + τ) ^ (c / 2) * R ^ (-c)) := by
        rw [← hxc]; exact mul_le_mul_of_nonneg_left hm hp
    _ = R ^ (-c) * (τ ^ (-(1 / 2 : ℝ)) * ((1 + τ) ^ (-b) * (1 + τ) ^ (c / 2))) := by ring
    _ = R ^ (-c) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (c / 2 - b)) := by
        rw [← Real.rpow_add h1, show -b + c / 2 = c / 2 - b by ring]

/-- For `τ > 0`, `R > 0` and `b ≥ 0`, `(1 + τ)^{-b} farMajorant γ τ R ≤ τ^{-1/2 - b}`. -/
lemma pointwise_tail {b γ τ R : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b) (hR : 0 < R) :
    (1 + τ) ^ (-b) * farMajorant γ τ R ≤ τ ^ (-(1 / 2 : ℝ) - b) := by
  have hx : 0 < Real.sqrt (1 + τ) / R := div_pos (Real.sqrt_pos.2 (by linarith)) hR
  unfold farMajorant
  rw [inv_sqrt_eq_rpow_neg_half hτ]
  have h1 : (1 + τ) ^ (-b) ≤ τ ^ (-b) := Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by linarith)
  have hm : min 1 ((Real.sqrt (1 + τ) / R) ^ γ) ≤ 1 := min_le_left _ _
  have hm0 : 0 ≤ min 1 ((Real.sqrt (1 + τ) / R) ^ γ) :=
    le_min zero_le_one (Real.rpow_nonneg hx.le _)
  calc (1 + τ) ^ (-b) * (τ ^ (-(1 / 2 : ℝ)) * min 1 ((Real.sqrt (1 + τ) / R) ^ γ))
      ≤ τ ^ (-b) * (τ ^ (-(1 / 2 : ℝ)) * 1) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hτ.le _))
          (mul_nonneg (Real.rpow_nonneg hτ.le _) hm0) (Real.rpow_nonneg hτ.le _)
    _ = τ ^ (-(1 / 2 : ℝ) - b) := by
        rw [mul_one, ← Real.rpow_add hτ, show -b + -(1 / 2 : ℝ) = -(1 / 2) - b by ring]

lemma integrand_measurable (b γ R : ℝ) :
    AEStronglyMeasurable (fun τ : ℝ => (1 + τ) ^ (-b) * farMajorant γ τ R)
      (volume.restrict (Ioi 0)) := by
  unfold farMajorant
  apply Measurable.aestronglyMeasurable
  fun_prop

end OuterFar.Internal

open OuterFar.Internal in
/-- The proposition `OuterFarBound`. For `n ≤ 2`, `γ ≥ 0` and `γ ≠ n + 1` there is `K` such that for
`R ≥ 1` the function `τ ↦ (1 + τ)^{-(1 + n/2)} farMajorant γ τ R` is integrable on `(0, ∞)` with
integral at most `K R^{-min(γ, n + 1)}`. -/
theorem outerFarBound_holds : OuterFarBound := by
  intro n _ γ hγ hγn
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  set b : ℝ := 1 + (n : ℝ) / 2 with hb
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  rcases lt_or_gt_of_ne hγn with hlt | hgt
  · have he : γ / 2 - b - 1 / 2 < -1 := by rw [hb]; linarith
    refine ⟨2 - 1 / (γ / 2 - b - 1 / 2 + 1), fun R hR => ?_⟩
    have hR0 : 0 < R := by linarith
    have hA := integral_Ioc_rpow (a := -(1 / 2 : ℝ)) (by norm_num) zero_le_one
    have hB := integrableOn_Ioi_rpow_of_lt he zero_lt_one
    have hBv := integral_Ioi_rpow_of_lt he zero_lt_one
    have key := setIntegral_Ioi_le_integral_Ioc_add_Ioi (f := fun τ => (1 + τ) ^ (-b) * farMajorant γ τ R)
      (g := fun τ => R ^ (-γ) * τ ^ (-(1 / 2 : ℝ)))
      (h := fun τ => R ^ (-γ) * τ ^ (γ / 2 - b - 1 / 2)) zero_lt_one
      (integrand_measurable b γ R) (fun τ hτ => integrand_nonneg hτ hR0)
      (hA.1.const_mul _) (hB.const_mul _) ?_ ?_
    · refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hA.2, hBv, min_eq_left hlt.le,
        Real.one_rpow, Real.one_rpow]
      ring
    · intro τ hτ
      refine (pointwise_weight hτ.1 hR0 hγ le_rfl).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR0.le _)
      calc τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (γ / 2 - b)
          ≤ τ ^ (-(1 / 2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hτ.1]) (by linarith))
              (Real.rpow_nonneg hτ.1.le _)
        _ = τ ^ (-(1 / 2 : ℝ)) := mul_one _
    · intro τ hτ
      have hτ0 : (0 : ℝ) < τ := zero_lt_one.trans hτ
      refine (pointwise_weight hτ0 hR0 hγ le_rfl).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR0.le _)
      calc τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (γ / 2 - b)
          ≤ τ ^ (-(1 / 2 : ℝ)) * τ ^ (γ / 2 - b) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) (by linarith))
              (Real.rpow_nonneg hτ0.le _)
        _ = τ ^ (γ / 2 - b - 1 / 2) := by
            rw [← Real.rpow_add hτ0, show -(1 / 2 : ℝ) + (γ / 2 - b) = γ / 2 - b - 1 / 2 by ring]
  · set c : ℝ := min γ ((n : ℝ) + 2) with hc
    have hc0 : 0 ≤ c := le_min hγ (by linarith)
    have hcγ : c ≤ γ := min_le_left _ _
    have hc1 : (n : ℝ) + 1 < c := lt_min hgt (by linarith)
    have hc2 : c ≤ (n : ℝ) + 2 := min_le_right _ _
    have ha : -1 < c / 2 - b - 1 / 2 := by rw [hb]; linarith
    have ha' : c / 2 - b ≤ 0 := by rw [hb]; linarith
    have ht : -(1 / 2 : ℝ) - b < -1 := by rw [hb]; linarith
    refine ⟨1 / (c / 2 - b - 1 / 2 + 1) - 1 / (-(1 / 2 : ℝ) - b + 1), fun R hR => ?_⟩
    have hR0 : 0 < R := by linarith
    have hT : 0 < R ^ 2 := by positivity
    have hA := integral_Ioc_rpow ha hT.le
    have hB := integrableOn_Ioi_rpow_of_lt ht hT
    have hBv := integral_Ioi_rpow_of_lt ht hT
    have key := setIntegral_Ioi_le_integral_Ioc_add_Ioi (f := fun τ => (1 + τ) ^ (-b) * farMajorant γ τ R)
      (g := fun τ => R ^ (-c) * τ ^ (c / 2 - b - 1 / 2))
      (h := fun τ => τ ^ (-(1 / 2 : ℝ) - b)) hT
      (integrand_measurable b γ R) (fun τ hτ => integrand_nonneg hτ hR0)
      (hA.1.const_mul _) hB ?_ ?_
    · refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
      have e1 : R ^ (-c) * (R ^ 2) ^ (c / 2 - b - 1 / 2 + 1) = R ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast_mul hR0.le, ← Real.rpow_add hR0]
        congr 1
        rw [hb]
        push_cast
        ring
      have e2 : (R ^ 2) ^ (-(1 / 2 : ℝ) - b + 1) = R ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast_mul hR0.le]
        congr 1
        rw [hb]
        push_cast
        ring
      rw [MeasureTheory.integral_const_mul, hA.2, hBv, min_eq_right hgt.le, mul_div_assoc', e1, e2]
      ring
    · intro τ hτ
      refine (pointwise_weight hτ.1 hR0 hc0 hcγ).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR0.le _)
      calc τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (c / 2 - b)
          ≤ τ ^ (-(1 / 2 : ℝ)) * τ ^ (c / 2 - b) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hτ.1 (by linarith) ha')
              (Real.rpow_nonneg hτ.1.le _)
        _ = τ ^ (c / 2 - b - 1 / 2) := by
            rw [← Real.rpow_add hτ.1, show -(1 / 2 : ℝ) + (c / 2 - b) = c / 2 - b - 1 / 2 by ring]
    · intro τ hτ
      exact pointwise_tail (hT.trans hτ) hb0 hR0

end Breakdown.FarField
