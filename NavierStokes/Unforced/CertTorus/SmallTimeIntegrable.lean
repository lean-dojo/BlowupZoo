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
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The weight in time of the integral operator is integrable

The function `τ ↦ (1 + τ)^{-(1 + n/2)} (√τ)⁻¹` is integrable on `(0, ∞)` for every natural number
`n`: on `(0, 1]` it is at most `τ^{-1/2}`, and beyond `τ = 1` at most `τ^{-3/2}`. This is
`Breakdown.FarField.smallTimeIntegrable_holds`, the proposition `SmallTimeIntegrable`. The function
is the weight in time of the operator `profileOp (1 + n/2)` times the bound `τ^{-1/2}` of the
convolution. `Breakdown.FarField.farFieldDecay_holds` of
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` passes it to
`Breakdown.FarField.opWeightedBound_of_split`, `Breakdown.FarField.opLinear_of_kernel` and
`Breakdown.FarField.profileOpDeriv_holds`.

## Motivation

The operator `profileOp (1 + n/2)` integrates over `τ > 0` with the weight `(1 + τ)^{-(1 + n/2)}`
a convolution that is bounded by `τ^{-1/2}`. All estimates of the operator need that the
product `(1 + τ)^{-(1 + n/2)} τ^{-1/2}` is integrable on `(0, ∞)`. This is the proposition
`SmallTimeIntegrable`. It serves the decay of the far field in the proof that a weak profile
gives a profile, on the way from a cell system to the statement on the torus (question
`unforced`).

## The idea

Split at `τ = 1`. On `(0, 1]` the weight is at most one and `τ^{-1/2}` is integrable. On
`(1, ∞)` the weight is at most `1/τ`, because the exponent `1 + n/2` is at least one, and
`τ^{-3/2}` is integrable.

## Main results

* **general lemma** `Breakdown.FarField.smallTimeIntegrable_holds`: the proposition
  `SmallTimeIntegrable`. For every natural number `n`, the function
  `τ ↦ (1 + τ)^{-(1 + n/2)} (√τ)⁻¹` is integrable on `(0, ∞)`.

There are 2 further lemmas, on powers of `τ`.

## Relations

`Breakdown.FarField.SmallTimeIntegrable` is defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, as a hypothesis of
`Breakdown.FarField.opWeightedBound_of_split`, `Breakdown.FarField.opLinear_of_kernel` and
`Breakdown.FarField.profileOpDeriv_holds`.

The module uses the shared lemmas `PDE.Analysis.one_add_rpow_neg_le_one` and
`PDE.Analysis.one_add_rpow_neg_le_inv` of `PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing: the integrability is proved for every `n`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

namespace SmallTimeWeight.Internal

end SmallTimeWeight.Internal

open SmallTimeWeight.Internal in
/-- The proposition `SmallTimeIntegrable`. For every natural number `n`, the function
`τ ↦ (1 + τ)^{-(1 + n/2)} (√τ)⁻¹` is integrable on `(0, ∞)`. -/
theorem smallTimeIntegrable_holds : SmallTimeIntegrable := by
  intro n
  set β : ℝ := 1 + (n : ℝ) / 2 with hβdef
  have hβ : 1 ≤ β := by
    have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith
  have hcont : ContinuousOn (fun τ : ℝ => (1 + τ) ^ (-β) * (Real.sqrt τ)⁻¹) (Ioi 0) := by
    intro τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact (continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by show (1 : ℝ) + τ ≠ 0; linarith))
    · exact Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hτ').ne'
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have hg : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    refine hg.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => ?_
    have h0 : 0 < τ := hτ.1
    have hs : 0 ≤ (Real.sqrt τ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg τ)
    have hw : 0 ≤ (1 + τ) ^ (-β) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (mul_nonneg hw hs), ← inv_sqrt_eq_rpow_neg_half h0]
    calc (1 + τ) ^ (-β) * (Real.sqrt τ)⁻¹ ≤ 1 * (Real.sqrt τ)⁻¹ :=
          mul_le_mul_of_nonneg_right (one_add_rpow_neg_le_one h0.le (by linarith)) hs
      _ = (Real.sqrt τ)⁻¹ := one_mul _
  · have hg : IntegrableOn (fun τ : ℝ => τ ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hg.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => ?_
    have h1 : 1 < τ := hτ
    have h0 : 0 < τ := by linarith
    have hs : 0 ≤ (Real.sqrt τ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg τ)
    have hw : 0 ≤ (1 + τ) ^ (-β) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (mul_nonneg hw hs), ← inv_mul_inv_sqrt_eq_rpow h0]
    exact mul_le_mul_of_nonneg_right (one_add_rpow_neg_le_inv h1.le hβ) hs

end Breakdown.FarField
