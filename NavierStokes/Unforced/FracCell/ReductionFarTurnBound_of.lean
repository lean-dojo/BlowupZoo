/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionFarDefs
import PDE.Analysis.Complex.NormSq

/-!
# The norm of the map `turnAdjInv k` on the band modes of a cell

## Motivation

The far majorant of a cell asks for a bound, uniform over the band modes `n`, of the map
`turnAdjInv k` of `ℂ³` at the angular wave number `k = n m` (field `turn_bound` of
`IsFarMajorant`). This module proves the bound from one inequality for the number
`turnBound`. It serves the analogue with fractional dissipation, in the far part of the bound
of one cell (question `unforced`).

## The idea

The map is `turnAdjInv k w = ((-ik w₁ - w₂)/(1 - k²), (w₁ - ik w₂)/(1 - k²), w₃/(-ik))`. This
is the inverse of the conjugate transpose of the matrix of `∂_θ` on fields
`e^(ikθ) (u_ρ e_ρ + u_θ e_θ + u_z e_z)`. Write `a = |k| > 1`. The squared norm of the first
two components is `((k² + 1) (|w₁|² + |w₂|²) + c)/(1 - k²)²` with a cross term `c` of size at
most `2a (|w₁|² + |w₂|²)`, so it is at most `(a + 1)² (|w₁|² + |w₂|²)/(1 - k²)²`, and
`(1 - k²)² = (a - 1)² (a + 1)²`. The third component has the squared norm
`|w₃|²/k² ≤ |w₃|²/(a - 1)²`. Hence `|turnAdjInv k w|² (|k| - 1)² ≤ |w|²`. On the band
`|n| ≥ J + 1`, so `|k| ≥ (J + 1) m ≥ 3` and `1/(|k| - 1) ≤ 1/((J + 1) m - 1) ≤ turnBound`.

## Main results

The module has one public theorem; its 2 other declarations are private lemmas.

* **all** `Breakdown.CellCert.Reduction.turnBound_of`: `TurnBoundStatement` holds. That is: for
  cell data `c` with `3 ≤ c.order`, scalars `S`, weight data `W` and far data `F`, if `S.band`
  is the set of the `n` with `W.J < |n| ≤ W.J + W.JB` and
  `1/((W.J + 1) · c.order - 1) ≤ F.turnBound`, then
  `vecSq (turnAdjInv (n · c.order) w) ≤ F.turnBound² · vecSq w` for every band mode `n` and
  every `w` in `ℂ³`.

## Relations

Proves `Breakdown.CellCert.Reduction.TurnBoundStatement` of
`NavierStokes.Unforced.FracCell.ReductionFarDefs`. The map
`Breakdown.CellCert.CellAnalysis.turnAdjInv` is defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. `NavierStokes.Unforced.FracCell.FinalChain`
uses the theorem for the field `turn_bound` of `Breakdown.CellCert.CellAnalysis.IsFarMajorant`.

## What stays open

The inequality `1/((J + 1) m - 1) ≤ turnBound` and the form of the band are hypotheses;
`NavierStokes.Unforced.FracCell.FinalChain` takes them from the condition of the fractional
cell system. The bound is for a symmetry order `m ≥ 3`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

private theorem turnAdjInv_vecSq_mul (k : ℝ) (hk : 1 < |k|) (w : Fin 3 → ℂ) :
    vecSq (turnAdjInv k w) * (|k| - 1) ^ 2 ≤ vecSq w := by
  set a := |k| with ha_def
  have ha0 : 0 < a - 1 := by linarith
  have hk2 : k ^ 2 = a ^ 2 := (sq_abs k).symm
  have hkne : k ≠ 0 := by
    intro h
    rw [h, abs_zero] at ha_def
    linarith
  have hden : (1 - k ^ 2) ^ 2 = ((a - 1) * (a + 1)) ^ 2 := by rw [hk2]; ring
  have hdenpos : 0 < (1 - k ^ 2) ^ 2 := by
    rw [hden]
    have : 0 < (a - 1) * (a + 1) := by nlinarith
    positivity
  have hc : ((1 : ℂ) / (1 - (k : ℂ) ^ 2)) = (((1 / (1 - k ^ 2) : ℝ)) : ℂ) := by push_cast; ring
  set x0 := (w 0).re
  set y0 := (w 0).im
  set x1 := (w 1).re
  set y1 := (w 1).im
  have h0 : ‖turnAdjInv k w 0‖ ^ 2 = (1 / (1 - k ^ 2)) ^ 2 * ((k * y0 - x1) ^ 2 + (-(k * x0) - y1) ^ 2) := by
    simp only [turnAdjInv, Matrix.cons_val_zero]
    rw [hc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_norm_eq_re_sq_add_im_sq]
    congr 1
    simp [x0, y0, x1, y1]
  have h1 : ‖turnAdjInv k w 1‖ ^ 2 = (1 / (1 - k ^ 2)) ^ 2 * ((x0 + k * y1) ^ 2 + (y0 - k * x1) ^ 2) := by
    simp only [turnAdjInv, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_norm_eq_re_sq_add_im_sq]
    congr 1
    simp [x0, y0, x1, y1]
  have h2 : ‖turnAdjInv k w 2‖ ^ 2 = ‖w 2‖ ^ 2 / k ^ 2 := by
    simp only [turnAdjInv]
    simp [div_pow]
  have hw0 : ‖w 0‖ ^ 2 = x0 ^ 2 + y0 ^ 2 := sq_norm_eq_re_sq_add_im_sq _
  have hw1 : ‖w 1‖ ^ 2 = x1 ^ 2 + y1 ^ 2 := sq_norm_eq_re_sq_add_im_sq _
  have hB : (k * y0 - x1) ^ 2 + (-(k * x0) - y1) ^ 2 + ((x0 + k * y1) ^ 2 + (y0 - k * x1) ^ 2)
      ≤ (a + 1) ^ 2 * (x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2)) := by
    have hexp : (k * y0 - x1) ^ 2 + (-(k * x0) - y1) ^ 2 + ((x0 + k * y1) ^ 2 + (y0 - k * x1) ^ 2)
        = (k ^ 2 + 1) * (x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2)) + 4 * k * (x0 * y1 - y0 * x1) := by ring
    have hcross : 4 * k * (x0 * y1 - y0 * x1) ≤ 2 * a * (x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2)) := by
      have hq1 : 0 ≤ (x0 - y1) ^ 2 + (y0 + x1) ^ 2 := by positivity
      have hq2 : 0 ≤ (x0 + y1) ^ 2 + (y0 - x1) ^ 2 := by positivity
      rcases abs_cases k with ⟨hak, hk0⟩ | ⟨hak, hk0⟩
      · rw [ha_def, hak]; nlinarith
      · rw [ha_def, hak]; nlinarith
    rw [hexp, hk2]
    nlinarith
  have hmain01 : (‖turnAdjInv k w 0‖ ^ 2 + ‖turnAdjInv k w 1‖ ^ 2) * (a - 1) ^ 2
      ≤ ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    rw [h0, h1, hw0, hw1]
    have hid : (1 / (1 - k ^ 2)) ^ 2 * (a + 1) ^ 2 * (a - 1) ^ 2 = 1 := by
      rw [div_pow, one_pow, hden]
      field_simp
    have hsq : 0 ≤ (1 / (1 - k ^ 2)) ^ 2 * (a - 1) ^ 2 := by positivity
    calc ((1 / (1 - k ^ 2)) ^ 2 * ((k * y0 - x1) ^ 2 + (-(k * x0) - y1) ^ 2)
          + (1 / (1 - k ^ 2)) ^ 2 * ((x0 + k * y1) ^ 2 + (y0 - k * x1) ^ 2)) * (a - 1) ^ 2
        = ((1 / (1 - k ^ 2)) ^ 2 * (a - 1) ^ 2) * ((k * y0 - x1) ^ 2 + (-(k * x0) - y1) ^ 2
          + ((x0 + k * y1) ^ 2 + (y0 - k * x1) ^ 2)) := by ring
      _ ≤ ((1 / (1 - k ^ 2)) ^ 2 * (a - 1) ^ 2) * ((a + 1) ^ 2 * (x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2))) :=
          mul_le_mul_of_nonneg_left hB hsq
      _ = ((1 / (1 - k ^ 2)) ^ 2 * (a + 1) ^ 2 * (a - 1) ^ 2) * (x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2)) := by ring
      _ = x0 ^ 2 + y0 ^ 2 + (x1 ^ 2 + y1 ^ 2) := by rw [hid, one_mul]
  have hmain2 : ‖turnAdjInv k w 2‖ ^ 2 * (a - 1) ^ 2 ≤ ‖w 2‖ ^ 2 := by
    rw [h2, hk2]
    have hapos : 0 < a ^ 2 := pow_pos (by linarith) 2
    have hle : (a - 1) ^ 2 ≤ a ^ 2 := by
      have hd : a ^ 2 - (a - 1) ^ 2 = 2 * a - 1 := by ring
      linarith
    calc ‖w 2‖ ^ 2 / a ^ 2 * (a - 1) ^ 2 = ‖w 2‖ ^ 2 * ((a - 1) ^ 2 / a ^ 2) := by ring
      _ ≤ ‖w 2‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hapos).mpr hle) (sq_nonneg _)
      _ = ‖w 2‖ ^ 2 := mul_one _
  unfold vecSq
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  calc (‖turnAdjInv k w 0‖ ^ 2 + ‖turnAdjInv k w 1‖ ^ 2 + ‖turnAdjInv k w 2‖ ^ 2) * (a - 1) ^ 2
      = (‖turnAdjInv k w 0‖ ^ 2 + ‖turnAdjInv k w 1‖ ^ 2) * (a - 1) ^ 2
        + ‖turnAdjInv k w 2‖ ^ 2 * (a - 1) ^ 2 := by ring
    _ ≤ ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 := by linarith [hmain01, hmain2]

theorem turnBound_of : TurnBoundStatement := by
  intro k N c S W F hm hband hT n hn w
  rw [hband, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
  obtain ⟨-, hout⟩ := hn
  have hn1 : ((W.J : ℤ) + 1) ≤ |n| := by
    by_contra h
    push Not at h
    exact hout ⟨by linarith [neg_abs_le n], by linarith [le_abs_self n]⟩
  have hn1r : ((W.J + 1 : ℕ) : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hn1
  have hmr : (3 : ℝ) ≤ c.order := by exact_mod_cast hm
  have hJ : (1 : ℝ) ≤ ((W.J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos W.J
  have hq : 3 ≤ ((W.J + 1 : ℕ) : ℝ) * c.order := by nlinarith
  have hkabs : ((W.J + 1 : ℕ) : ℝ) * c.order ≤ |azimuth c.order n| := by
    unfold azimuth
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hn1r (Nat.cast_nonneg _)
  have hk1 : 1 < |azimuth c.order n| := by linarith
  have hkey := turnAdjInv_vecSq_mul (azimuth c.order n) hk1 w
  have hpos : 0 < |azimuth c.order n| - 1 := by linarith
  have hqpos : 0 < ((W.J + 1 : ℕ) : ℝ) * c.order - 1 := by linarith
  have hinv : 1 / (|azimuth c.order n| - 1) ≤ F.turnBound := by
    refine le_trans ?_ hT
    exact one_div_le_one_div_of_le hqpos (by linarith)
  have hinv0 : 0 ≤ 1 / (|azimuth c.order n| - 1) := by positivity
  have hsq : (1 / (|azimuth c.order n| - 1)) ^ 2 ≤ F.turnBound ^ 2 := pow_le_pow_left₀ hinv0 hinv 2
  have hw0 : 0 ≤ vecSq w := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : vecSq (turnAdjInv (azimuth c.order n) w) ≤ (1 / (|azimuth c.order n| - 1)) ^ 2 * vecSq w := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact hkey
  exact hv.trans (mul_le_mul_of_nonneg_right hsq hw0)

end Reduction

end CellCert

end Breakdown
