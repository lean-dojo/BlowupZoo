/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PDE.Analysis.Lp.TwoNorm
import PDE.Analysis.Lp.Functions

/-!
# Normalizing a function in `Lᵖ`

## Motivation

An approximate eigenfunction is a computed field divided by its `L²` norm. When does the
quotient have norm one?

## The idea

When the norm is neither zero nor infinite. The norm of a continuous function is not zero as
soon as the function has one nonzero value, for a measure that is positive on open sets: a
continuous function that vanishes almost everywhere vanishes everywhere.

## Main results

All hold for all functions with the stated hypotheses (scope: all).

* `PDE.Analysis.eLpNorm_ne_zero_of_continuous`: a continuous function with a nonzero value has
  a nonzero `Lᵖ` norm, `p ≠ 0`.
* `PDE.Analysis.eLpNorm_toReal_inv_smul`: `f / ‖f‖_p` has norm one when `0 < ‖f‖_p < ∞`.
* `PDE.Analysis.sqrt_le_toReal_eLpNorm_two`: `√m ≤ ‖f‖₂` when `m ≤ ∫ |f|²` and `‖f‖₂ < ∞`.
* `PDE.Analysis.eLpNorm_toReal_inv_smul_le`, `eLpNorm_toReal_inv_smul_le_of_lintegral`: a bound of
  `g / ‖f‖₂` in `L²` from a lower bound of `‖f‖₂` and an upper bound of `‖g‖₂`, also in the form
  with the integrals of the squares.

## Relations

They are `MeasureTheory.eLpNorm_eq_zero_iff` with `MeasureTheory.Measure.eq_of_ae_eq`, and
`MeasureTheory.eLpNorm_const_smul`; the form with integrals uses `eLpNorm_two_le_ofReal_iff`
(`Lp/TwoNorm.lean`). `Lp/UnitProjection.lean` uses a unit function; this module
makes one. `NavierStokes.Nonuniqueness.Exact.November.sqrt_le_rawNorm` of BlowupZoo uses the
lower bound of the norm for the pointwise bounds of a normalized field.

## What stays open

Nothing here.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory
open scoped ENNReal

/-- A continuous function with a nonzero value has a nonzero `Lᵖ` norm, for `p ≠ 0` and a
measure that is positive on open sets. -/
theorem eLpNorm_ne_zero_of_continuous {X E : Type*} [TopologicalSpace X] {m : MeasurableSpace X}
    [NormedAddCommGroup E] {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → E} (hf : Continuous f)
    {x : X} (hx : f x ≠ 0) {p : ℝ≥0∞} (hp : p ≠ 0) : eLpNorm f p μ ≠ 0 := fun h ↦
  hx (congrFun (Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff hp).1 h) hf continuous_zero) x)

/-- A function divided by its `Lᵖ` norm has `Lᵖ` norm one, when that norm is neither zero nor
infinite. -/
theorem eLpNorm_toReal_inv_smul {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f : α → E} {p : ℝ≥0∞} (h0 : eLpNorm f p μ ≠ 0)
    (htop : eLpNorm f p μ ≠ ∞) :
    eLpNorm (fun x ↦ (eLpNorm f p μ).toReal⁻¹ • f x) p μ = 1 := by
  have hpos : 0 < (eLpNorm f p μ).toReal := ENNReal.toReal_pos h0 htop
  have hsmul := eLpNorm_const_smul (eLpNorm f p μ).toReal⁻¹ f p μ
  rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hpos.le)] at hsmul
  calc eLpNorm (fun x ↦ (eLpNorm f p μ).toReal⁻¹ • f x) p μ
      = ENNReal.ofReal (eLpNorm f p μ).toReal⁻¹ * ENNReal.ofReal (eLpNorm f p μ).toReal := by
        rw [ENNReal.ofReal_toReal htop]
        exact hsmul
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne',
          ENNReal.ofReal_one]

/-- **A lower bound of the `L²` norm from a lower bound of the mass.** If `‖f‖₂ < ∞` and
`m ≤ ∫ |f|²` for a real number `m`, then `√m ≤ ‖f‖₂`. For every almost everywhere strongly
measurable `f`; for `m < 0` the root is `0`. -/
theorem sqrt_le_toReal_eLpNorm_two {α E : Type*} {mα : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hfm : AEStronglyMeasurable f μ)
    (hftop : eLpNorm f 2 μ ≠ ∞) {m : ℝ}
    (hf : ENNReal.ofReal m ≤ ∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂μ) :
    Real.sqrt m ≤ (eLpNorm f 2 μ).toReal := by
  rcases le_or_gt 0 m with hm | hm
  · refine (ENNReal.ofReal_le_iff_le_toReal hftop).1 ?_
    rw [eLpNorm_two_eq_lintegral f hfm, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (p := 1 / 2) hm (by norm_num)]
    exact ENNReal.rpow_le_rpow hf (by norm_num)
  · rw [Real.sqrt_eq_zero_of_nonpos hm.le]
    exact ENNReal.toReal_nonneg

section Bound

variable {α E : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {f g : α → E}

/-- **A bound of a function divided by the norm of another.** If `0 < c ≤ ‖f‖₂` and
`‖g‖₂ ≤ ε c` with `ε ≥ 0`, then `g / ‖f‖₂` has `L²` norm at most `ε`. The norm of a constant
multiple is the multiple of the norm (`eLpNorm_const_smul`), and `ε c / ‖f‖₂ ≤ ε`. -/
theorem eLpNorm_toReal_inv_smul_le {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c)
    (hf : c ≤ (eLpNorm f 2 μ).toReal) (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal (ε * c)) :
    eLpNorm (fun x ↦ (eLpNorm f 2 μ).toReal⁻¹ • g x) 2 μ ≤ ENNReal.ofReal ε := by
  have hpos : 0 < (eLpNorm f 2 μ).toReal := hc.trans_le hf
  have hsmul := eLpNorm_const_smul (eLpNorm f 2 μ).toReal⁻¹ g 2 μ
  rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hpos.le)] at hsmul
  calc eLpNorm (fun x ↦ (eLpNorm f 2 μ).toReal⁻¹ • g x) 2 μ
      = ENNReal.ofReal (eLpNorm f 2 μ).toReal⁻¹ * eLpNorm g 2 μ := hsmul
    _ ≤ ENNReal.ofReal (eLpNorm f 2 μ).toReal⁻¹ * ENNReal.ofReal (ε * c) := by gcongr
    _ = ENNReal.ofReal ((eLpNorm f 2 μ).toReal⁻¹ * (ε * c)) :=
        (ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal <| (inv_mul_le_iff₀ hpos).2 <|
        (mul_le_mul_of_nonneg_left hf hε).trans_eq (mul_comm _ _)

/-- **The same bound from the integrals of the squares.** For measurable `f`, `g` with
`‖f‖₂ < ∞`, if `m ≤ ∫ |f|²` and `∫ |g|² ≤ ε² m` with `m > 0` and `ε ≥ 0`, then `g / ‖f‖₂` has
`L²` norm at most `ε`. It is `eLpNorm_toReal_inv_smul_le` with `c = √m`
(`sqrt_le_toReal_eLpNorm_two`). -/
theorem eLpNorm_toReal_inv_smul_le_of_lintegral (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hftop : eLpNorm f 2 μ ≠ ∞) {ε m : ℝ} (hε : 0 ≤ ε)
    (hm : 0 < m) (hf : ENNReal.ofReal m ≤ ∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂μ)
    (hg : ∫⁻ a, ENNReal.ofReal (‖g a‖ ^ 2) ∂μ ≤ ENNReal.ofReal (ε ^ 2 * m)) :
    eLpNorm (fun x ↦ (eLpNorm f 2 μ).toReal⁻¹ • g x) 2 μ ≤ ENNReal.ofReal ε := by
  have h2 : Real.sqrt m ≤ (eLpNorm f 2 μ).toReal :=
    sqrt_le_toReal_eLpNorm_two hfm hftop hf
  have h3 : eLpNorm g 2 μ ≤ ENNReal.ofReal (ε * Real.sqrt m) :=
    (eLpNorm_two_le_ofReal_iff hgm (mul_nonneg hε (Real.sqrt_nonneg m))).2
      (by rwa [mul_pow, Real.sq_sqrt hm.le])
  exact eLpNorm_toReal_inv_smul_le hε (Real.sqrt_pos.2 hm) h2 h3

end Bound

end PDE.Analysis
