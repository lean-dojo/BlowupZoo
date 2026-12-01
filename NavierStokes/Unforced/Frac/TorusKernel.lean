/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusBasic
public import NavierStokes.Unforced.Torus.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional bilinear term on the space of the torus exists

## Motivation

The bilinear term `fracTorusKernel α τ` on the space `V` is defined by choice: some bounded
bilinear operator with the specified Fourier coefficients if one exists, and zero otherwise.
Does one exist, and which laws does it satisfy? This module proves the existence and the
laws, the proposition `FracTorusKernelAlgebra`. It serves the analogue with fractional
dissipation of the setting of the torus chain (question `unforced`).

## The idea

The folder `Torus` already has the bilinear term `kernel τ` of the Navier-Stokes equations,
whose coefficient at `k` carries the classical heat factor `exp(-4π² |k|² τ)`. The
fractional factor is the classical one times the ratio
`exp(-((2π|k|)^(2α) - 4π²|k|²) τ)`, which is at most one for `α ≥ 1` because `|k| ≥ 1` for
`k ≠ 0`. Multiplication of the coefficients by this ratio is a bounded operator on `V`.
Composed with `kernel τ` it has the specified coefficients, so the fractional term exists.
Symmetry and the shift law `G(s) B(τ) = B(s + τ)` are read off the coefficients. Continuity
in `τ` at `τ₀ > 0` follows from the shift law: near `τ₀` the term is
`G(τ - τ₀/2) B(τ₀/2)(u, v)`, and the heat flow is strongly continuous.

## Main results

* **all** `Breakdown.Periodic.fracTorusKernelExists`: for `α ≥ 1` and every `τ` there is a
  bounded bilinear operator on `V` with the coefficients `fracTorusKernelCoef α τ`
  (`FracTorusKernelExists α`).
* **all** `Breakdown.Periodic.fracTorusKernelAlgebra`: for `α ≥ 1`, if
  `FracTorusHeatAlgebra α` holds, then `FracTorusKernelAlgebra α` holds: the coefficient
  formula, symmetry, continuity of `τ ↦ B(τ)(u, v)` on `(0, ∞)`, and
  `G(s) B(τ) = B(s + τ)` for `s ≥ 0`, `τ > 0`.

The other sixteen declarations are private: the ratio, its bound, the multiplier operator
and its coefficients.

## Relations

The definitions and the statements are in `NavierStokes.Unforced.Frac.StTorusBasic`; the
classical term `Breakdown.Periodic.kernel` is in `NavierStokes.Unforced.Torus.Basic`.
`Breakdown.Periodic.fracTorusKernelAlgebra` is used by `NavierStokes.Unforced.Frac.StTorusStep`
(the frame of a step), `NavierStokes.Unforced.Frac.TorusExports` and
`NavierStokes.Unforced.Frac.TorusBlowupExports`.

## What stays open

Nothing inside the module. The bound `‖B(τ)‖ ≤ C τ^(-3/(4α))` is not proved here; it is in
`NavierStokes.Unforced.Frac.TorusKernelBound`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.Periodic

namespace FracKernelInternal

private def ratio (α τ : ℝ) (k : Lattice) : ℝ :=
  Real.exp (-(((2 * π * ‖freq k‖) ^ (2 * α) - 4 * π ^ 2 * ‖freq k‖ ^ 2) * max τ 0))

private lemma abs_ratio_le {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (k : Lattice) : |ratio α τ k| ≤ 1 := by
  rw [ratio, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  have h1 := sq_le_rpow hα k
  have h2 := le_max_right τ 0
  exact mul_nonneg (by linarith) h2

private lemma ratio_neg (α τ : ℝ) (k : Lattice) : ratio α τ (-k) = ratio α τ k := by
  rw [ratio, ratio, Breakdown.Periodic.freq_neg, norm_neg]

private lemma factor_eq (α τ : ℝ) (k : Lattice) :
    fracLatticeFactor α τ k = ratio α τ k * heatFactor τ k := by
  rw [fracLatticeFactor, ratio, heatFactor, ← Real.exp_add]
  congr 1
  ring

private lemma factor_add (α : ℝ) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (k : Lattice) :
    fracLatticeFactor α s k * fracLatticeFactor α τ k = fracLatticeFactor α (s + τ) k := by
  rw [fracLatticeFactor, fracLatticeFactor, fracLatticeFactor, max_eq_left hs, max_eq_left hτ,
    max_eq_left (add_nonneg hs hτ), ← Real.exp_add]
  congr 1
  ring

private lemma ratio_mem {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (a : V) :
    mulSeq (ratio α τ) zero_le_one (abs_ratio_le hα τ) (a : Seq) ∈ fieldSpace := by
  obtain ⟨ha, ha'⟩ := Breakdown.Periodic.mem_fieldSpace.mp a.2
  refine Breakdown.Periodic.mem_fieldSpace.mpr ⟨fun k i => ?_, fun k => ?_⟩
  · show (ratio α τ (-k) • (a : Seq) (-k)) i = starRingEnd ℂ ((ratio α τ k • (a : Seq) k) i)
    rw [ratio_neg, PiLp.smul_apply, PiLp.smul_apply, ha k i]
    simp [Complex.real_smul]
  · show divPairing k (ratio α τ k • (a : Seq) k) = 0
    rw [Breakdown.Periodic.divPairing_smul, ha' k, mul_zero]

private def mult {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) : V →L[ℝ] V :=
  ((mulSeq (ratio α τ) zero_le_one (abs_ratio_le hα τ)).comp fieldSpace.subtypeL).codRestrict
    fieldSpace (ratio_mem hα τ)

private lemma coeff_mult {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (x : V) (k : Lattice) :
    coeff (mult hα τ x) k = ratio α τ k • coeff x k := by
  have e : ((mult hα τ x : V) : Seq) k = ratio α τ k • (x : Seq) k := rfl
  unfold coeff
  rw [e, smul_comm]

private lemma coeff_kernel_nonpos {τ : ℝ} (hτ : ¬ 0 < τ) (u v : V) (k : Lattice) :
    coeff (kernel τ u v) k = 0 := by
  unfold coeff
  rw [Internal.kernel_apply]
  unfold kernelSeq
  rw [ite_eq_right hτ, smul_zero]

end FracKernelInternal

open FracKernelInternal

theorem fracTorusKernelExists (α : ℝ) (hα : 1 ≤ α) : FracTorusKernelExists α := by
  intro τ
  refine ⟨(ContinuousLinearMap.compL ℝ V V V (mult hα τ)).comp (kernel τ), fun u v k => ?_⟩
  show coeff (mult hα τ (kernel τ u v)) k = fracTorusKernelCoef α τ u v k
  rw [coeff_mult]
  unfold fracTorusKernelCoef
  split_ifs with hτ
  · rw [coeff_kernel τ hτ, smul_smul, factor_eq]
    congr 1
    ring
  · rw [coeff_kernel_nonpos hτ, smul_zero]

namespace FracKernelInternal

private lemma coeff_fracKernel {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (u v : V) (k : Lattice) :
    coeff (fracTorusKernel α τ u v) k = fracTorusKernelCoef α τ u v k := by
  have h := fracTorusKernelExists α hα τ
  unfold fracTorusKernel
  rw [dite_eq_left h]
  exact h.choose_spec u v k

end FracKernelInternal

theorem fracTorusKernelAlgebra (α : ℝ) (hα : 1 ≤ α) (hH : FracTorusHeatAlgebra α) :
    FracTorusKernelAlgebra α := by
  have hHK : ∀ s τ : ℝ, 0 ≤ s → 0 < τ → ∀ u v,
      fracTorusHeat α s (fracTorusKernel α τ u v) = fracTorusKernel α (s + τ) u v := by
    intro s τ hs hτ u v
    refine coeff_injective fun k => ?_
    rw [hH.1, coeff_fracKernel hα, coeff_fracKernel hα]
    unfold fracTorusKernelCoef
    rw [ite_eq_left hτ, ite_eq_left (add_pos_of_nonneg_of_pos hs hτ), smul_smul, ← factor_add α hs hτ.le]
    congr 1
    ring
  refine ⟨fun τ u v k => coeff_fracKernel hα τ u v k, fun τ u v => ?_, fun u v => ?_, hHK⟩
  · refine coeff_injective fun k => ?_
    rw [coeff_fracKernel hα, coeff_fracKernel hα]
    unfold fracTorusKernelCoef
    rw [add_comm (advCoef u v k)]
  · intro τ₀ hτ₀
    have hτ₀' : (0 : ℝ) < τ₀ := hτ₀
    have h0 : (0 : ℝ) < τ₀ / 2 := half_pos hτ₀'
    have hc : Continuous fun τ => fracTorusHeat α (τ - τ₀ / 2) (fracTorusKernel α (τ₀ / 2) u v) :=
      (hH.2.2.2.2.2 _).comp (continuous_id.sub continuous_const)
    have heq : (fun τ => fracTorusHeat α (τ - τ₀ / 2) (fracTorusKernel α (τ₀ / 2) u v)) =ᶠ[𝓝 τ₀]
        fun τ => fracTorusKernel α τ u v := by
      filter_upwards [Ioi_mem_nhds (half_lt_self hτ₀')] with τ hτ
      have hτ' : τ₀ / 2 < τ := hτ
      rw [hHK (τ - τ₀ / 2) (τ₀ / 2) (by linarith) h0 u v, sub_add_cancel]
    exact (hc.continuousAt.congr heq).continuousWithinAt

end Breakdown.Periodic
