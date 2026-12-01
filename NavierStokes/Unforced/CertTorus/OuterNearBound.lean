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
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The integral in time of the near majorant decays like `R^{-min(γ, n + 1)}`

With `nearMajorant γ τ R = R³ (R + √τ)⁻⁴ min(1, (√(1 + τ)/R)^{min(γ, 3)})`, the integral over
`τ > 0` of `(1 + τ)^{-(1 + n/2)} nearMajorant γ τ R` is at most `3 R^{-min(γ, n + 1)}` for `R ≥ 1`.
`Breakdown.FarField.outerNearBound_holds` proves this for `n ≤ 2` and `γ ≥ 0`, which is the
proposition `OuterNearBound` with `K = 3`. The proof splits the integral at `τ = R²`.
`Breakdown.FarField.farFieldDecay_holds` of `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`
uses it, as a hypothesis of `Breakdown.FarField.opWeightedBound_of_split`.

## Motivation

The weighted bound of the operator `profileOp` reduces to two integrals over the time `τ`.
This module treats the second, with
`nearMajorant γ τ R = R³ (R + √τ)⁻⁴ min(1, (√(1 + τ)/R)^{min(γ, 3)})`: for `n ≤ 2`, `γ ≥ 0` and
`R ≥ 1`, the integral of `(1 + τ)^{-(1 + n/2)} nearMajorant γ τ R` over `τ > 0` is at most
`3 R^{-min(γ, n + 1)}`. This is the proposition `OuterNearBound`. It serves the decay of the
far field in the proof that a weak profile gives a profile, on the way from a cell system to
the statement on the torus (question `unforced`).

## The idea

Put `m = min(γ, n + 1)`, so `m ≤ min(γ, 3)`. Then `min(1, x^{min(γ, 3)}) ≤ x^m`, and
`(1 + τ)^{-(1 + n/2) + m/2} ≤ τ^{-1/2}`. So the integrand is at most
`R^{-m} τ^{-1/2} R³ (R + √τ)⁻⁴`. For `τ ≤ R²` use `R³ (R + √τ)⁻⁴ ≤ 1/R`: the integral of
`τ^{-1/2}/R` over `(0, R²]` is `2`. For `τ > R²` use `R³ (R + √τ)⁻⁴ ≤ R³/τ²`: the integral of
`R³ τ^{-5/2}` over `(R², ∞)` is `2/3`. The sum is `8/3`.

## Main results

* **general lemma** `Breakdown.FarField.outerNearBound_holds`: the proposition `OuterNearBound`,
  with the constant `3`. For `n ≤ 2`, `γ ≥ 0` and `R ≥ 1` the function
  `τ ↦ (1 + τ)^{-(1 + n/2)} nearMajorant γ τ R` is integrable on `(0, ∞)` with integral at most
  `3 R^{-min(γ, n + 1)}`.
* **general lemma** `Breakdown.FarField.Internal.nearIntegrand_le`: the pointwise bound of the
  integrand by `R^{-min(γ, n + 1)} τ^{-1/2} R³ (R + √τ)⁻⁴`, for `R ≥ 1` and `τ > 0`.

There are 5 further lemmas.

## Relations

`Breakdown.FarField.OuterNearBound` and `Breakdown.FarField.nearMajorant` are defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`; it is a hypothesis of
`Breakdown.FarField.opWeightedBound_of_split`.

The module uses the shared lemmas `PDE.Analysis.div_add_sqrt_pow_four_le_inv` and
`PDE.Analysis.div_add_sqrt_pow_le_div_sq` of `PDE.Analysis.Scalar.Powers`, and
`PDE.Analysis.integral_Ioc_rpow_neg_half` and `PDE.Analysis.integral_Ioi_rpow_neg_five_half` of
`PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

Nothing: the bound is a lemma on an integral over the half line, proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.FarField

namespace Internal

theorem nearMajorant_nonneg (γ τ : ℝ) {R : ℝ} (hR : 0 < R) :
    0 ≤ nearMajorant γ τ R := by
  unfold nearMajorant
  refine mul_nonneg (div_add_sqrt_pow_four_nonneg hR) (le_min zero_le_one (Real.rpow_nonneg ?_ _))
  exact div_nonneg (Real.sqrt_nonneg _) hR.le

/-- For `n ≤ 2`, `γ ≥ 0`, `R ≥ 1` and `τ > 0`, `(1 + τ)^{-(1 + n/2)} nearMajorant γ τ R ≤ R^{-min(γ,
n + 1)} τ^{-1/2} R³ (R + √τ)⁻⁴`. -/
theorem nearIntegrand_le {n : ℕ} (hn : n ≤ 2) {γ : ℝ} (hγ : 0 ≤ γ) {R τ : ℝ} (hR : 1 ≤ R)
    (hτ : 0 < τ) :
    (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R ≤
      R ^ (-min γ ((n : ℝ) + 1)) * (τ ^ (-(1 / 2 : ℝ)) * (R ^ 3 / (R + Real.sqrt τ) ^ 4)) := by
  have hR0 : 0 < R := by linarith
  have h1τ : 0 < 1 + τ := by linarith
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : 0 ≤ min γ ((n : ℝ) + 1) := le_min hγ (by linarith)
  have hmn : min γ ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := min_le_right _ _
  have hmg : min γ ((n : ℝ) + 1) ≤ min γ 3 := min_le_min_left _ (by linarith)
  have hK := div_add_sqrt_pow_four_nonneg (τ := τ) hR0
  have hx : 0 < Real.sqrt (1 + τ) / R := div_pos (Real.sqrt_pos.mpr h1τ) hR0
  have hmin : min 1 ((Real.sqrt (1 + τ) / R) ^ min γ 3) ≤
      (1 + τ) ^ (min γ ((n : ℝ) + 1) / 2) * R ^ (-min γ ((n : ℝ) + 1)) := by
    refine (min_one_rpow_le hx hm0 hmg).trans (le_of_eq ?_)
    rw [Real.div_rpow (Real.sqrt_nonneg _) hR0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h1τ.le,
      Real.rpow_neg hR0.le, div_eq_mul_inv,
      show (1 / 2 : ℝ) * min γ ((n : ℝ) + 1) = min γ ((n : ℝ) + 1) / 2 by ring]
  have hexp : (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * (1 + τ) ^ (min γ ((n : ℝ) + 1) / 2) ≤
      τ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add h1τ]
    calc (1 + τ) ^ (-(1 + (n : ℝ) / 2) + min γ ((n : ℝ) + 1) / 2)
        ≤ (1 + τ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by norm_num)
  unfold nearMajorant
  calc (1 + τ) ^ (-(1 + (n : ℝ) / 2)) *
        (R ^ 3 / (R + Real.sqrt τ) ^ 4 * min 1 ((Real.sqrt (1 + τ) / R) ^ min γ 3))
      ≤ (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * (R ^ 3 / (R + Real.sqrt τ) ^ 4 *
          ((1 + τ) ^ (min γ ((n : ℝ) + 1) / 2) * R ^ (-min γ ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hK) (Real.rpow_nonneg h1τ.le _)
    _ = R ^ (-min γ ((n : ℝ) + 1)) * (((1 + τ) ^ (-(1 + (n : ℝ) / 2)) *
          (1 + τ) ^ (min γ ((n : ℝ) + 1) / 2)) * (R ^ 3 / (R + Real.sqrt τ) ^ 4)) := by ring
    _ ≤ R ^ (-min γ ((n : ℝ) + 1)) * (τ ^ (-(1 / 2 : ℝ)) * (R ^ 3 / (R + Real.sqrt τ) ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hK) (Real.rpow_nonneg hR0.le _)

theorem measurable_nearIntegrand (n : ℕ) (γ R : ℝ) :
    Measurable (fun τ : ℝ => (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R) := by
  unfold nearMajorant
  fun_prop

end Internal

open Internal in
/-- The proposition `OuterNearBound`. For `n ≤ 2` and `γ ≥ 0` there is `K` such that for `R ≥ 1` the
function `τ ↦ (1 + τ)^{-(1 + n/2)} nearMajorant γ τ R` is integrable on `(0, ∞)` with integral at
most `K R^{-min(γ, n + 1)}`. The proof gives `K = 3`. -/
theorem outerNearBound_holds : OuterNearBound := by
  intro n hn γ hγ
  refine ⟨3, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hmeas := measurable_nearIntegrand n γ R
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (R ^ 2) ∪ Ioi (R ^ 2) := (Ioc_union_Ioi_eq_Ioi hR2.le).symm
  have hnn : ∀ τ : ℝ, 0 < τ → 0 ≤ (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R :=
    fun τ hτ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (nearMajorant_nonneg γ τ hR0)
  have hle1 : ∀ τ ∈ Ioc 0 (R ^ 2), (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R ≤
      R ^ (-min γ ((n : ℝ) + 1)) * R⁻¹ * τ ^ (-(1 / 2 : ℝ)) := by
    intro τ hτ
    refine (nearIntegrand_le hn hγ hR hτ.1).trans ?_
    have h := mul_le_mul_of_nonneg_left (div_add_sqrt_pow_four_le_inv (τ := τ) hR0)
      (Real.rpow_nonneg hτ.1.le (-(1 / 2 : ℝ)))
    calc R ^ (-min γ ((n : ℝ) + 1)) * (τ ^ (-(1 / 2 : ℝ)) * (R ^ 3 / (R + Real.sqrt τ) ^ 4))
        ≤ R ^ (-min γ ((n : ℝ) + 1)) * (τ ^ (-(1 / 2 : ℝ)) * R⁻¹) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-min γ ((n : ℝ) + 1)) * R⁻¹ * τ ^ (-(1 / 2 : ℝ)) := by ring
  have hle2 : ∀ τ ∈ Ioi (R ^ 2), (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R ≤
      R ^ (-min γ ((n : ℝ) + 1)) * R ^ 3 * τ ^ (-(5 / 2 : ℝ)) := by
    intro τ hτ
    have hτ0 : 0 < τ := hR2.trans hτ
    refine (nearIntegrand_le hn hγ hR hτ0).trans ?_
    have h := mul_le_mul_of_nonneg_left (div_add_sqrt_pow_le_div_sq hR0 hτ0)
      (Real.rpow_nonneg hτ0.le (-(1 / 2 : ℝ)))
    have he : τ ^ (-(1 / 2 : ℝ)) * (R ^ 3 / τ ^ 2) = R ^ 3 * τ ^ (-(5 / 2 : ℝ)) := by
      rw [show -(5 / 2 : ℝ) = -(1 / 2) + -((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hτ0,
        Real.rpow_neg hτ0.le ((2 : ℕ) : ℝ), Real.rpow_natCast]
      ring
    calc R ^ (-min γ ((n : ℝ) + 1)) * (τ ^ (-(1 / 2 : ℝ)) * (R ^ 3 / (R + Real.sqrt τ) ^ 4))
        ≤ R ^ (-min γ ((n : ℝ) + 1)) * (τ ^ (-(1 / 2 : ℝ)) * (R ^ 3 / τ ^ 2)) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-min γ ((n : ℝ) + 1)) * R ^ 3 * τ ^ (-(5 / 2 : ℝ)) := by rw [he]; ring
  have hg1 : IntegrableOn (fun τ : ℝ => R ^ (-min γ ((n : ℝ) + 1)) * R⁻¹ * τ ^ (-(1 / 2 : ℝ)))
      (Ioc 0 (R ^ 2)) :=
    (integrableOn_Ioc_rpow_neg_half _ hR2.le).const_mul _
  have hg2 : IntegrableOn (fun τ : ℝ => R ^ (-min γ ((n : ℝ) + 1)) * R ^ 3 * τ ^ (-(5 / 2 : ℝ)))
      (Ioi (R ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR2).const_mul _
  have hI1 : IntegrableOn (fun τ : ℝ => (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R)
      (Ioc 0 (R ^ 2)) :=
    Integrable.mono' hg1 hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun τ hτ => by
        rw [Real.norm_of_nonneg (hnn τ hτ.1)]; exact hle1 τ hτ))
  have hI2 : IntegrableOn (fun τ : ℝ => (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R)
      (Ioi (R ^ 2)) :=
    Integrable.mono' hg2 hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun τ hτ => by
        rw [Real.norm_of_nonneg (hnn τ (hR2.trans hτ))]; exact hle2 τ hτ))
  refine ⟨by rw [hsplit]; exact hI1.union hI2, ?_⟩
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2]
  have hRm : 0 ≤ R ^ (-min γ ((n : ℝ) + 1)) := Real.rpow_nonneg hR0.le _
  calc (∫ τ in Ioc 0 (R ^ 2), (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R) +
        ∫ τ in Ioi (R ^ 2), (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R
      ≤ (∫ τ in Ioc 0 (R ^ 2), R ^ (-min γ ((n : ℝ) + 1)) * R⁻¹ * τ ^ (-(1 / 2 : ℝ))) +
          ∫ τ in Ioi (R ^ 2), R ^ (-min γ ((n : ℝ) + 1)) * R ^ 3 * τ ^ (-(5 / 2 : ℝ)) :=
        add_le_add (setIntegral_mono_on hI1 hg1 measurableSet_Ioc hle1)
          (setIntegral_mono_on hI2 hg2 measurableSet_Ioi hle2)
    _ = R ^ (-min γ ((n : ℝ) + 1)) * (8 / 3) := by
        rw [integral_const_mul, integral_const_mul, integral_Ioc_rpow_neg_half hR0,
          integral_Ioi_rpow_neg_five_half hR0]
        field_simp
        ring
    _ ≤ 3 * R ^ (-min γ ((n : ℝ) + 1)) := by linarith

end Breakdown.FarField
