/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusShell
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# The projected fractional heat flow of a source is continuous in the time

## Motivation

The source operators are convolutions in time with the kernel `fracHeatSolenoidal α τ`. The
specification of such convolutions asks that the kernel, applied to a fixed element, is
continuous in `τ > 0`. This module proves it, the proposition
`FracHeatSolenoidalContinuous`. It serves the analogue with fractional dissipation of the
comparison step of the torus chain (question `unforced`).

## The idea

The operator is a composition of fixed bounded operators with the Fourier multiplier
`m(τ, ξ) = 2π|ξ| exp(-τ (2π|ξ|)^(2α))`. For `α > 1` and `τ > 0` the multiplier is at most
`1 + 1/τ`, and it is continuous in `τ` for every `ξ`. For `τ` near `τ₀ > 0` the square of
`m(τ, ξ) - m(τ₀, ξ)` is bounded by a constant, so for a fixed `g` in `L²` the functions
`(m(τ) - m(τ₀)) g` tend to zero in `L²` by dominated convergence. Hence the multiplier
operator, and with it `fracHeatSolenoidal α τ A`, is continuous in `τ` on `(0, ∞)`.

## Main results

* **all** `Breakdown.Periodic.fracHeatSolenoidalContinuous`: for `α > 1` and every `A` in
  `L²`, `τ ↦ fracHeatSolenoidal α τ A` is continuous on `(0, ∞)`
  (`FracHeatSolenoidalContinuous α`).
* **definition** `Breakdown.Periodic.FracHeatProjCont.Internal.fracPhiOp`: the multiplier
  operator on complex `L²` with the factor `m(τ, ξ)`.
* **all** `Breakdown.Periodic.FracHeatProjCont.Internal.fracPhiOp_continuousOn`: for `α > 1`
  and every `g`, `τ ↦ fracPhiOp α τ g` is continuous on `(0, ∞)`.
* **general lemma** `Breakdown.Freq.factor_le` (in `NavierStokes.Unforced.Frac.StRealize`),
  `Breakdown.Periodic.FracHeatProjCont.Internal.sub_sq_factor_le`: `m(τ, ξ) ≤ 1 + 1/τ`, and `(m(τ,
  ξ) - m(τ₀, ξ))² ≤ (2 (1 + 2/τ₀))²` for `τ > τ₀/2`.
* and 5 further lemmas on the factor and on the action of the operator.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusShell`; the operator is defined in
`NavierStokes.Unforced.Frac.StRealize`. The proposition is a hypothesis of
`Breakdown.Periodic.fracR3ChainEq`, `Breakdown.Periodic.fracR3LambdaFormula`,
`Breakdown.Periodic.fracR3EntryFormula` and `Breakdown.Periodic.fracWindowBound`.

## What stays open

Nothing: the statement holds for every `α > 1` without hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace FracHeatProjCont.Internal

open Breakdown.Freq Breakdown.Freq.Internal.Phi

def fracPhiOp (α τ : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef)

theorem abs_factor_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    |fracPhiFactor α τ ξ| ≤ 1 + τ⁻¹ := by
  rw [abs_of_nonneg (Freq.fracPhiFactor_nonneg α τ ξ)]
  exact Freq.factor_le hα hτ ξ

theorem continuous_factor_time (α : ℝ) (ξ : Space) :
    Continuous (fun τ => fracPhiFactor α τ ξ) := by
  unfold fracPhiFactor
  fun_prop

theorem fracPhiOp_ae {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (g : L2C) :
    (fracPhiOp α τ g : Space → PDE.Analysis.Coef) =ᵐ[volume]
      fun ξ => fracPhiFactor α τ ξ • (g : Space → PDE.Analysis.Coef) ξ :=
  Freq.scalar_ae Breakdown.Freq.fieldOpRealized (Freq.continuous_factor hα τ) (abs_factor_le hα hτ) g

theorem sub_sq_factor_le {α τ₀ τ : ℝ} (hα : 1 < α) (hτ₀ : 0 < τ₀) (hτ : τ₀ / 2 < τ)
    (ξ : Space) :
    (fracPhiFactor α τ ξ - fracPhiFactor α τ₀ ξ) ^ 2 ≤ (2 * (1 + 2 / τ₀)) ^ 2 := by
  have hpos : 0 < τ := by linarith
  have h1 := Freq.factor_le hα hpos ξ
  have h2 := Freq.factor_le hα hτ₀ ξ
  have n1 := Freq.fracPhiFactor_nonneg α τ ξ
  have n2 := Freq.fracPhiFactor_nonneg α τ₀ ξ
  have h3 : τ⁻¹ ≤ 2 / τ₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hpos hτ₀]
    linarith
  have h4 : τ₀⁻¹ ≤ 2 / τ₀ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hτ₀.le
  have hab : |fracPhiFactor α τ ξ - fracPhiFactor α τ₀ ξ| ≤ 2 * (1 + 2 / τ₀) := by
    rw [abs_le]; constructor <;> linarith
  calc (fracPhiFactor α τ ξ - fracPhiFactor α τ₀ ξ) ^ 2
      = |fracPhiFactor α τ ξ - fracPhiFactor α τ₀ ξ| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * (1 + 2 / τ₀)) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2

theorem fracPhiOp_continuousOn {α : ℝ} (hα : 1 < α) (g : L2C) :
    ContinuousOn (fun τ => fracPhiOp α τ g) (Ioi 0) := by
  intro τ₀ hτ₀
  have hτ₀' : (0 : ℝ) < τ₀ := hτ₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have heq : ∀ τ, 0 < τ → ‖fracPhiOp α τ g - fracPhiOp α τ₀ g‖ ^ 2 =
      ∫ ξ, (fracPhiFactor α τ ξ - fracPhiFactor α τ₀ ξ) ^ 2 * ‖(g : Space → PDE.Analysis.Coef) ξ‖ ^ 2 := by
    intro τ hτ
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (fracPhiOp α τ g) (fracPhiOp α τ₀ g), fracPhiOp_ae hα hτ g,
      fracPhiOp_ae hα hτ₀' g] with ξ hs ha hb
    rw [hs, Pi.sub_apply, ha, hb, ← sub_smul, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun ξ => ‖(g : Space → PDE.Analysis.Coef) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hev : ∀ᶠ τ in 𝓝[Ioi 0] τ₀, τ₀ / 2 < τ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  have hlim : Tendsto (fun τ => ∫ ξ, (fracPhiFactor α τ ξ - fracPhiFactor α τ₀ ξ) ^ 2 *
      ‖(g : Space → PDE.Analysis.Coef) ξ‖ ^ 2) (𝓝[Ioi 0] τ₀)
      (𝓝 (∫ ξ, (fracPhiFactor α τ₀ ξ - fracPhiFactor α τ₀ ξ) ^ 2 *
        ‖(g : Space → PDE.Analysis.Coef) ξ‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => (2 * (1 + 2 / τ₀)) ^ 2 * ‖(g : Space → PDE.Analysis.Coef) ξ‖ ^ 2) ?_ ?_
      (hint.const_mul _) ?_
    · refine Eventually.of_forall fun τ => ?_
      exact ((((Freq.continuous_factor hα τ).sub (Freq.continuous_factor hα τ₀)).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable g).norm.pow 2))
    · filter_upwards [hev] with τ hτ
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (sub_sq_factor_le hα hτ₀' hτ ξ) (by positivity)
    · refine Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun τ => (fracPhiFactor α τ ξ - fracPhiFactor α τ₀ ξ) ^ 2 *
          ‖(g : Space → PDE.Analysis.Coef) ξ‖ ^ 2) :=
        (((continuous_factor_time α ξ).sub continuous_const).pow 2).mul continuous_const
      exact (hc.tendsto τ₀).mono_left nhdsWithin_le_nhds
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    integral_zero] at hlim
  have hsq : Tendsto (fun τ => ‖fracPhiOp α τ g - fracPhiOp α τ₀ g‖ ^ 2) (𝓝[Ioi 0] τ₀) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (heq τ hτ).symm
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

end FracHeatProjCont.Internal

open FracHeatProjCont.Internal in
theorem fracHeatSolenoidalContinuous (α : ℝ) (hα : 1 < α) : FracHeatSolenoidalContinuous α := by
  intro A
  exact Freq.projX.continuous.comp_continuousOn
    (fracPhiOp_continuousOn hα (Freq.freqTrR (Freq.complexify A)))

end Breakdown.Periodic
