/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# Fourier coefficients on the torus of a field transplanted from self-similar variables

A field supported in a ball in the variable `y = (x - c)/√μ` has, once placed in the cell, Fourier
coefficients that sample its Fourier transform on `ℝ³` at the points `√μ k`. The main result is
`Breakdown.Periodic.sourceCoefFormula`: if `√μ b' ≤ 1/4` and `A` vanishes outside the ball of radius
`b'`, the coefficient at `k` of `x ↦ A (simCoord μ x)` is `μ^(3/2) e^(-2πi k·c) Â(√μ k)`.
`Breakdown.Periodic.transplantCoefFormula` is the same for `transplantField μ φ`, with the factor
`μ`. `NavierStokes.Unforced.Torus.HeatComparison` passes them to
`Breakdown.Periodic.torusSourceSeries_of` and `Breakdown.Periodic.torusFreeSeries_of`.

## Motivation

A field given in the variable `y = (x - c)/√μ` and supported in a ball is placed in the
periodicity cell. What are its Fourier coefficients on the torus in terms of its Fourier
transform on `ℝ³`? This module computes them, the propositions
`Breakdown.Periodic.SourceCoefFormula` and `Breakdown.Periodic.TransplantCoefFormula`. They
turn the torus side of the heat comparison in the torus chain (question `unforced`) into a
lattice sum.

## The idea

Let `g` vanish outside the ball `|y| ≤ b'` and let `√μ b' ≤ 1/4`, so that the image of the
ball under `y ↦ c + √μ y` lies in the cell. By the substitution `x = c + √μ y` the Fourier
coefficient at `k` of `x ↦ g((x - c)/√μ)` on the cell is `(√μ)³ e^(-2πi k·c) ĝ(√μ k)`, with
`ĝ` the Fourier transform on `ℝ³`. The transplant of a test field `φ` carries the extra
factor `μ^(-1/2)`, so its coefficient is `μ e^(-2πi k·c) φ̂(√μ k)`.

## Main results

* **all** `Breakdown.Periodic.sourceCoefFormula`: for `μ > 0` with `√μ b' ≤ 1/4` and every
  `A` in `L²` that vanishes almost everywhere outside the ball of radius `b'`, the
  coefficient at `k` of `x ↦ A(simCoord μ x)` is `μ^(3/2) e^(-2πi k·c) Â(√μ k)`.
* **all** `Breakdown.Periodic.transplantCoefFormula`: for a test field `φ` with support in
  the ball of radius `b'`, `μ > 0` and `√μ b' ≤ 1/4`, the coefficient at `k` of
  `transplantField μ φ` is `μ e^(-2πi k·c) φ̂(√μ k)`.
* **general lemma** `Breakdown.Periodic.ShellCoef.Internal.cell_integral_eq`: the substitution for a
  function `g` that vanishes almost everywhere outside the ball.
* **general lemma** `Breakdown.Periodic.ShellCoef.Internal.character_shift`: the character at
  `c + s y` is the character at `c` times `e^(-2πi y·(s k))`.
* **general lemma** `Breakdown.Periodic.ShellCoef.Internal.mem_cell_of_close`: a point within
  distance `1/4` of the centre lies in the cell.
* and 4 further lemmas.

## Relations

The propositions and `Breakdown.Periodic.freqTrVec` are defined in
`NavierStokes.Unforced.Torus.HeatComparisonStatements`.
`NavierStokes.Unforced.Torus.HeatComparison` passes the two formulas to
`Breakdown.Periodic.torusSourceSeries_of` and `Breakdown.Periodic.torusFreeSeries_of`. The
fractional analogue `NavierStokes.Unforced.Frac.TorusBlowupExports` uses them too.

## What stays open

Nothing: the formulas are proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic.ShellCoef.Internal

open Breakdown.Periodic Breakdown.Periodic.ShellDefs.Internal

theorem complexify_eq_vec (v : Space) : complexify v = Freq.complexifyVec v := rfl

/-- A point within distance `1/4` of the centre lies in the cell. -/
theorem mem_cell_of_close {x : Space} (hx : ‖x - center‖ ≤ 1 / 4) : x ∈ cell := by
  intro i
  have h1 : ‖(x - center) i‖ ≤ ‖x - center‖ := PiLp.norm_apply_le _ _
  have h2 : (x - center) i = x i - 1 / 2 := by
    simp [center_coord]
  rw [h2, Real.norm_eq_abs] at h1
  have h3 := abs_le.1 (h1.trans hx)
  constructor <;> linarith [h3.1, h3.2]

/-- `character k (center + s y) = character k center · e^(-2πi y·(s freq k))` for every lattice
point `k`, real `s` and point `y`. -/
theorem character_shift (k : Lattice) (s : ℝ) (y : Space) :
    character k (center + s • y) =
      character k center * Complex.exp (((-2 * π * inner ℝ y (s • freq k) : ℝ) : ℂ) * Complex.I) := by
  unfold character
  rw [← Complex.exp_add]
  congr 1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm y (freq k)]
  push_cast
  ring

/-- The coefficient `freqTrCoef (x ↦ g (simCoord μ x)) k` is `(√μ)³ character k center` times the
Fourier transform of `g` at `√μ freq k`. This is for `μ > 0` with `√μ b' ≤ 1/4` and `g` that
vanishes almost everywhere outside the closed ball of radius `b'`. -/
theorem cell_integral_eq {μ b' : ℝ} (hμ : 0 < μ) (hb : Real.sqrt μ * b' ≤ 1 / 4) (g : Space → Space)
    (hg : ∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → g y = 0) (k : Lattice) :
    freqTrCoef (fun x => g (simCoord μ x)) k =
      (Real.sqrt μ) ^ 3 • (character k center •
        FourierTransform.fourier (fun x => Freq.complexifyVec (g x)) (Real.sqrt μ • freq k)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  unfold freqTrCoef
  have e1 : ∫ x in cell, character k x • complexify (g (simCoord μ x)) =
      ∫ x in cell, character k x • complexify (g (simLin μ x)) := by
    apply integral_congr_ae
    filter_upwards [simCoord_ae μ] with x hx
    rw [hx]
  have h2 : ∀ᵐ x ∂(volume : Measure Space), x ∉ cell →
      character k x • complexify (g (simLin μ x)) = 0 := by
    filter_upwards [(qmp_simLin hμ).ae hg] with x hx hxc
    rw [hx, complexify_eq_vec, map_zero, smul_zero]
    intro hmem
    apply hxc
    apply mem_cell_of_close
    rw [Metric.mem_closedBall, dist_zero_right, simLin, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hs] at hmem
    have h3 : ‖x - center‖ ≤ Real.sqrt μ * b' := by
      rw [inv_mul_le_iff₀ hs] at hmem
      exact hmem
    linarith
  rw [e1, setIntegral_eq_integral_of_ae_compl_eq_zero h2]
  set H : Space → Coef := fun y => character k (center + Real.sqrt μ • y) • Freq.complexifyVec (g y)
    with hH
  have e3 : (fun x => character k x • complexify (g (simLin μ x))) =
      fun x => (fun z => H ((Real.sqrt μ)⁻¹ • z)) (x - center) := by
    funext x
    simp only [hH, simLin, complexify_eq_vec]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  rw [e3, integral_sub_right_eq_self (fun z => H ((Real.sqrt μ)⁻¹ • z)) center,
    Measure.integral_comp_inv_smul_of_nonneg volume H hs.le]
  have hd : Module.finrank ℝ Space = 3 := by simp
  rw [hd]
  congr 1
  rw [Real.fourier_eq', ← integral_smul]
  congr 1
  funext y
  simp only [hH]
  rw [character_shift, smul_smul]

end Breakdown.Periodic.ShellCoef.Internal

namespace Breakdown.Periodic

open ShellCoef.Internal

/-- The coefficient at `k` of `x ↦ A(simCoord μ x)` is `μ^(3/2) character k center` times
`freqTrVec A (√μ freq k)`, the Fourier transform of `A` at `√μ freq k`. This is for `μ > 0` with
`√μ b' ≤ 1/4` and every `A` in `Freq.L2R` that vanishes almost everywhere outside the closed ball of
radius `b'`. It is the proposition `SourceCoefFormula`. -/
theorem sourceCoefFormula : SourceCoefFormula := by
  intro b' μ hμ hb A hA k
  rw [cell_integral_eq hμ hb (A : Space → Space) hA k, sqrt_pow_three_eq_rpow hμ]
  rfl

/-- The coefficient at `k` of `transplantField μ φ` is `μ character k center` times
`freqTrVec φ (√μ freq k)`, the Fourier transform of `φ` at `√μ freq k`. This is for a test field `φ`
with support in the closed ball of radius `b'`, `μ > 0` and `√μ b' ≤ 1/4`. It is the proposition
`TransplantCoefFormula`. -/
theorem transplantCoefFormula : TransplantCoefFormula := by
  intro φ _ b' μ hμ hb hsupp k
  have hg : ∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → φ y = 0 :=
    Filter.Eventually.of_forall fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)
  have e : freqTrCoef (transplantField μ φ) k =
      (Real.sqrt μ)⁻¹ • freqTrCoef (fun x => φ (simCoord μ x)) k := by
    unfold freqTrCoef transplantField
    simp_rw [Breakdown.Periodic.ShellDefs.Internal.complexify_smul', smul_comm (character k _) ((Real.sqrt μ)⁻¹ : ℝ)]
    rw [integral_smul]
  rw [e, cell_integral_eq hμ hb φ hg k, smul_smul, inv_sqrt_mul_sqrt_pow_three hμ]
  rfl

end Breakdown.Periodic
