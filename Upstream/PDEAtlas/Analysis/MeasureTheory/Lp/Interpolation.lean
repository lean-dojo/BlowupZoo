/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PDE.Analysis.ENNReal.Basic

/-!
# Interpolation between two Lebesgue norms

## Motivation

A function in `Lᵖ ∩ Lᵠ` is in every `Lʳ` with `r` between `p` and `q`
(`MeasureTheory.MemLp.of_exponent_between` in PDEAtlas). With which bound? The uniqueness
theorem of Prodi and Serrin (the condition (1.3) of Hou, Wang and Yang, arXiv:2509.25116v3)
needs the bound `‖w‖_r ≤ ‖w‖₂^θ ‖w‖₆^{1-θ}` on `ℝ³`.

## The idea

Write `|f| = |f|^θ |f|^{1-θ}` and apply Hölder's inequality with the exponents `p/θ` and
`q/(1-θ)`: `1/r = θ/p + (1-θ)/q`. The norm of `|f|^θ` in `L^{p/θ}` is `‖f‖_p^θ`.

## Main results

* `MeasureTheory.eLpNorm_le_rpow_mul_rpow` (**all** measures, all measurable functions with
  values in a normed group, all `0 < θ < 1`): `‖f‖_r ≤ ‖f‖_p^θ ‖f‖_q^{1-θ}`.

## Relations

Uses Mathlib's `eLpNorm_smul_le_mul_eLpNorm` (Hölder) and `eLpNorm_norm_rpow`, and PDEAtlas's
`PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq` for the Hölder triple. PDEAtlas's
`MemLp.of_exponent_between` is the membership without the bound, and
`eLpNorm_le_eLpNorm_add_eLpNorm_top` is the case `q = ∞` with a sum.

## What stays open

The endpoint cases `θ = 0`, `θ = 1` and `q = ∞` are not stated here.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {f : α → E}

/-- **Interpolation of Lebesgue norms.** For `0 < θ < 1` and `1/r = θ/p + (1-θ)/q`,

`‖f‖_r ≤ ‖f‖_p^θ ‖f‖_q^{1-θ}`.

Proof: `|f| = |f|^θ |f|^{1-θ}` and Hölder's inequality with the exponents `p/θ` and
`q/(1-θ)`. -/
theorem eLpNorm_le_rpow_mul_rpow (hf : AEStronglyMeasurable f μ) {p q r θ : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr : r⁻¹ = θ / p + (1 - θ) / q) :
    eLpNorm f (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ ^ θ * eLpNorm f (ENNReal.ofReal q) μ ^ (1 - θ) := by
  have hθ' : 0 < 1 - θ := by linarith
  have hr0 : 0 < r := inv_pos.mp (by rw [hr]; positivity)
  -- the two factors
  have hg : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ θ) μ :=
    (Real.continuous_rpow_const hθ0.le).comp_aestronglyMeasurable hf.norm
  have hh : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (1 - θ)) μ :=
    (Real.continuous_rpow_const hθ'.le).comp_aestronglyMeasurable hf.norm
  have hsplit : eLpNorm f (ENNReal.ofReal r) μ =
      eLpNorm ((fun x ↦ ‖f x‖ ^ θ) • fun x ↦ ‖f x‖ ^ (1 - θ)) (ENNReal.ofReal r) μ := by
    refine eLpNorm_congr_norm_ae hf (hg.smul hh) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply', smul_eq_mul, ← Real.rpow_add' (norm_nonneg _) (by simp),
      add_sub_cancel, Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _)]
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / θ)) (ENNReal.ofReal (q / (1 - θ)))
      (ENNReal.ofReal r) :=
    PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq (by positivity) (by positivity) hr0
      (by rw [hr, inv_div, inv_div])
  have hpθ : ENNReal.ofReal (p / θ) * ENNReal.ofReal θ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hθ0.ne']
  have hqθ : ENNReal.ofReal (q / (1 - θ)) * ENNReal.ofReal (1 - θ) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hθ'.ne']
  calc eLpNorm f (ENNReal.ofReal r) μ
      = eLpNorm ((fun x ↦ ‖f x‖ ^ θ) • fun x ↦ ‖f x‖ ^ (1 - θ)) (ENNReal.ofReal r) μ := hsplit
    _ ≤ eLpNorm (fun x ↦ ‖f x‖ ^ θ) (ENNReal.ofReal (p / θ)) μ *
          eLpNorm (fun x ↦ ‖f x‖ ^ (1 - θ)) (ENNReal.ofReal (q / (1 - θ))) μ :=
        eLpNorm_smul_le_mul_eLpNorm hg hh
    _ = eLpNorm f (ENNReal.ofReal p) μ ^ θ * eLpNorm f (ENNReal.ofReal q) μ ^ (1 - θ) := by
        rw [eLpNorm_norm_rpow f hf hθ0, eLpNorm_norm_rpow f hf hθ', hpθ, hqθ]

end MeasureTheory
