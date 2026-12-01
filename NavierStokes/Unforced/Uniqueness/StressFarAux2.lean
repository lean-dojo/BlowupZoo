/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.StressFarAux
import PDE.Analysis.ENNReal.Basic

/-!
# Norms of the flux and of the weighted field for the far part of the pressure term

Hölder's inequality for the far part of the pressure term needs the norms of three functions built
from the field `w`, the cutoff `e` and the flux `g`. The main one is
`Breakdown.Internal.FarStress.productBound_weight_le`: for measurable `w` and `e` and `A, S ≥ 0`
with `∫ |w|² ≤ A²` and `∫ (e² |w|)⁶ ≤ S⁶`, one has `(∫ (|w|² e²)^{3/2})^{2/3} ≤ S A`. The two other
lemmas bound `∫ |g|²` and `∫ (e² |g|)⁶` when `|g| ≤ (c₂ / r) |w|`.
`Breakdown.Internal.FarStress.far_base_le` in `NavierStokes.Unforced.Uniqueness.StressFarAux3` uses
all three.

## Motivation

The base estimate of the far part of the pressure term applies Hölder's inequality to three
functions built from the field `w`, the cutoff `e` and the flux `g`. This module computes the
norms of these functions from the two given bounds. It serves the uniqueness of smooth solutions
of bounded energy, step 3 of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

The flux satisfies `|g| ≤ (c₂ / r) |w|` pointwise. So `‖g‖_{L²} ≤ c₂ A / r` when `‖w‖_{L²} ≤ A`,
and `‖e² g‖_{L⁶} ≤ c₂ S / r` when `‖e² w‖_{L⁶} ≤ S`. For the factor `|w|² e²`, Hölder's inequality
with the exponents `4` and `4/3` gives `‖|w|² e²‖_{L^{3/2}} ≤ ‖e² w‖_{L⁶} ‖w‖_{L²} ≤ S A`.

## Main results

All names are in the namespace `Breakdown.Internal.FarStress`. The data are `r`, `A`, `S`,
`c₂`, a field `w` and real functions `e`, `g`.

* **general lemma** `Breakdown.Internal.FarStress.lintegral_flux_sq_le`: if `|g| ≤ (c₂ / r) |w|` and
  `∫ |w|² ≤ A²`, then `∫ |g|² ≤ (c₂ A / r)²`.
* **general lemma** `Breakdown.Internal.FarStress.lintegral_weighted_flux_six_le`: if
  `|g| ≤ (c₂ / r) |w|` and `∫ (e² |w|)⁶ ≤ S⁶`, then `∫ (e² |g|)⁶ ≤ (c₂ S / r)⁶`.
* **general lemma** `Breakdown.Internal.FarStress.productBound_weight_le`: for measurable `w` and
  `e`, `A, S ≥ 0`, `∫ |w|² ≤ A²` and `∫ (e² |w|)⁶ ≤ S⁶`, one has `(∫ (|w|² e²)^{3/2})^{2/3} ≤ S A`.
* And 3 further lemmas on powers of nonnegative numbers.

## Relations

Uses `NavierStokes.Unforced.Uniqueness.StressFarAux`. Used by
`Breakdown.Internal.FarStress.far_base_le` in `NavierStokes.Unforced.Uniqueness.StressFarAux3`;
`NavierStokes.Unforced.Uniqueness.StressFar` uses one of the lemmas on powers.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Internal.FarStress

variable {r A c₂ S : ℝ} {w : Space → Space} {e g : Space → ℝ}

/-- If `|g| ≤ (c₂ / r) |w|` and `∫ |w|² ≤ A²`, then `∫ |g|² ≤ (c₂ A / r)²`. -/
theorem lintegral_flux_sq_le
    (hg : ∀ y, |g y| ≤ c₂ / r * ‖w y‖)
    (hE : ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ≤ ENNReal.ofReal (A ^ 2)) :
    ∫⁻ y, ENNReal.ofReal |g y| ^ (2 : ℝ) ≤ ENNReal.ofReal ((c₂ * A / r) ^ 2) := by
  have hpt : ∀ y, ENNReal.ofReal |g y| ^ (2 : ℝ) ≤
      ENNReal.ofReal ((c₂ / r) ^ 2) * ENNReal.ofReal (‖w y‖ ^ 2) := by
    intro y
    rw [ofReal_rpow_two (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
  calc ∫⁻ y, ENNReal.ofReal |g y| ^ (2 : ℝ)
      ≤ ∫⁻ y, ENNReal.ofReal ((c₂ / r) ^ 2) * ENNReal.ofReal (‖w y‖ ^ 2) :=
        lintegral_mono fun y => hpt y
    _ = ENNReal.ofReal ((c₂ / r) ^ 2) * ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((c₂ / r) ^ 2) * ENNReal.ofReal (A ^ 2) := by gcongr
    _ = ENNReal.ofReal ((c₂ * A / r) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- If `|g| ≤ (c₂ / r) |w|` and `∫ (e² |w|)⁶ ≤ S⁶`, then `∫ (e² |g|)⁶ ≤ (c₂ S / r)⁶`. -/
theorem lintegral_weighted_flux_six_le
    (hg : ∀ y, |g y| ≤ c₂ / r * ‖w y‖)
    (hS6 : ∫⁻ x, ENNReal.ofReal (e x ^ 2 * ‖w x‖) ^ (6 : ℝ) ≤ ENNReal.ofReal (S ^ 6)) :
    ∫⁻ y, ENNReal.ofReal (e y ^ 2 * |g y|) ^ (6 : ℝ) ≤ ENNReal.ofReal ((c₂ * S / r) ^ 6) := by
  have hpt : ∀ y, ENNReal.ofReal (e y ^ 2 * |g y|) ^ (6 : ℝ) ≤
      ENNReal.ofReal ((c₂ / r) ^ 6) * ENNReal.ofReal (e y ^ 2 * ‖w y‖) ^ (6 : ℝ) := by
    intro y
    rw [ofReal_rpow_six (by positivity), ofReal_rpow_six (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have he : 0 ≤ e y ^ 2 := sq_nonneg _
    calc e y ^ 2 * |g y| ≤ e y ^ 2 * (c₂ / r * ‖w y‖) := mul_le_mul_of_nonneg_left (hg y) he
      _ = c₂ / r * (e y ^ 2 * ‖w y‖) := by ring
  calc ∫⁻ y, ENNReal.ofReal (e y ^ 2 * |g y|) ^ (6 : ℝ)
      ≤ ∫⁻ y, ENNReal.ofReal ((c₂ / r) ^ 6) * ENNReal.ofReal (e y ^ 2 * ‖w y‖) ^ (6 : ℝ) :=
        lintegral_mono fun y => hpt y
    _ = ENNReal.ofReal ((c₂ / r) ^ 6) * ∫⁻ y, ENNReal.ofReal (e y ^ 2 * ‖w y‖) ^ (6 : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((c₂ / r) ^ 6) * ENNReal.ofReal (S ^ 6) := by gcongr
    _ = ENNReal.ofReal ((c₂ * S / r) ^ 6) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- For measurable `w` and `e`, `A, S ≥ 0`, `∫ |w|² ≤ A²` and `∫ (e² |w|)⁶ ≤ S⁶`, one has
`(∫ (|w|² e²)^{3/2})^{2/3} ≤ S A`. -/
theorem productBound_weight_le (hA : 0 ≤ A) (hS : 0 ≤ S) (hw : Measurable w) (he : Measurable e)
    (hE : ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ≤ ENNReal.ofReal (A ^ 2))
    (hS6 : ∫⁻ x, ENNReal.ofReal (e x ^ 2 * ‖w x‖) ^ (6 : ℝ) ≤ ENNReal.ofReal (S ^ 6)) :
    (∫⁻ x, (ENNReal.ofReal (‖w x‖ ^ 2) * ENNReal.ofReal (e x ^ 2)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      ENNReal.ofReal (S * A) := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfm : AEMeasurable (fun x => ENNReal.ofReal (e x ^ 2 * ‖w x‖) ^ (3 / 2 : ℝ)) volume :=
    ((ENNReal.measurable_ofReal.comp ((he.pow_const 2).mul hw.norm)).pow_const _).aemeasurable
  have hkm : AEMeasurable (fun x => ENNReal.ofReal ‖w x‖ ^ (3 / 2 : ℝ)) volume :=
    ((ENNReal.measurable_ofReal.comp hw.norm).pow_const _).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hfm hkm
  simp only [Pi.mul_apply] at h
  have e1 : ∀ x, ENNReal.ofReal (e x ^ 2 * ‖w x‖) ^ (3 / 2 : ℝ) * ENNReal.ofReal ‖w x‖ ^ (3 / 2 : ℝ) =
      (ENNReal.ofReal (‖w x‖ ^ 2) * ENNReal.ofReal (e x ^ 2)) ^ (3 / 2 : ℝ) := by
    intro x
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ e x ^ 2 * ‖w x‖),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖w x‖ ^ 2)]
    congr 2
    ring
  have e2 : ∀ x, (ENNReal.ofReal (e x ^ 2 * ‖w x‖) ^ (3 / 2 : ℝ)) ^ (4 : ℝ) =
      ENNReal.ofReal (e x ^ 2 * ‖w x‖) ^ (6 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ x, (ENNReal.ofReal ‖w x‖ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) =
      ENNReal.ofReal (‖w x‖ ^ 2) := by
    intro x
    rw [← ENNReal.rpow_mul, ← ofReal_rpow_two (norm_nonneg _)]
    norm_num
  simp only [e1, e2, e3] at h
  have hS' : (∫⁻ x, ENNReal.ofReal (e x ^ 2 * ‖w x‖) ^ (6 : ℝ)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (S ^ (3 / 2 : ℝ)) := by
    calc _ ≤ ENNReal.ofReal (S ^ 6) ^ (1 / 4 : ℝ) := ENNReal.rpow_le_rpow hS6 (by norm_num)
      _ = _ := by rw [ofReal_pow_rpow hS 6 (by norm_num)]; norm_num
  have hA' : (∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2)) ^ (1 / (4 / 3) : ℝ) ≤
      ENNReal.ofReal (A ^ (3 / 2 : ℝ)) := by
    calc _ ≤ ENNReal.ofReal (A ^ 2) ^ (1 / (4 / 3) : ℝ) := ENNReal.rpow_le_rpow hE (by norm_num)
      _ = _ := by rw [ofReal_pow_rpow hA 2 (by norm_num)]; norm_num
  have hprod := h.trans (mul_le_mul' hS' hA')
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hS hA] at hprod
  calc _ ≤ ENNReal.ofReal ((S * A) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
        ENNReal.rpow_le_rpow hprod (by norm_num)
    _ = _ := ofReal_rpow_three_halves_rpow_two_thirds (by positivity)

end Breakdown.Internal.FarStress
