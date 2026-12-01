/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepCompare
public import NavierStokes.Unforced.Frac.RExports
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional heat flow composed with the projected heat flow of a source

## Motivation

In the entry formulas a heat operator is applied to the source produced on an earlier step,
and it has to be absorbed into the time of the source operator. On `ℝ³` this needs the law
`fracHeatX α t ∘ fracHeatSolenoidal α τ = fracHeatSolenoidal α (t + τ)`. This module proves
it, the proposition `FracHeatSolenoidalShift`. It serves the analogue with fractional
dissipation of the comparison step of the torus chain (question `unforced`).

## The idea

On the Fourier side `fracHeatSolenoidal α τ` multiplies the transform of a field `A` in `L²`
by `2π|ξ| exp(-τ (2π|ξ|)^(2α))` and projects on `Freq.X`, and the heat operator multiplies
by `exp(-t (2π|ξ|)^(2α))`. The product of the two multipliers is the multiplier at the time
`t + τ`. The identity is proved by pairing both sides with an arbitrary element `ψ` of
`Freq.X`: the heat operator is symmetric, the pairing of `fracHeatSolenoidal α τ A` with `ψ`
is the `L²` pairing of `A` with `fracPhiX α τ ψ`, and
`fracPhiX α τ (fracHeatX α t ψ) = fracPhiX α (t + τ) ψ`.

## Main results

* **all** `Breakdown.Periodic.fracHeatSolenoidalShift`: for `α > 1`, if
  `Freq.FracHeatSemigroup α` holds, then for `t ≥ 0`, `τ > 0` and every `A` in `L²`,
  `fracHeatX α t (fracHeatSolenoidal α τ A) = fracHeatSolenoidal α (t + τ) A`
  (`FracHeatSolenoidalShift α`).
* **all** `Breakdown.Periodic.FracShiftCompare.Internal.phiX_heat`: for `t ≥ 0`, `τ > 0`,
  `fracPhiX α τ (fracHeatX α t ψ) = fracPhiX α (t + τ) ψ`, given the semigroup statement.
* **general lemma** `Breakdown.Periodic.FracShiftCompare.Internal.heat_mul_phi`,
  `Breakdown.Periodic.FracShiftCompare.Internal.phiSmul_norm_le`: the product of the two
  factors is the factor at `t + τ`, and the factor at `τ > 0` is at most `τ^(-1/(2α))`.
* and 6 further lemmas and one auxiliary definition on the multiplier operator and on the
  pairings with the complexification and the Fourier transform.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusStepCompare`; the operators are those
of `NavierStokes.Unforced.Frac.StRealize`. The module imports
`NavierStokes.Unforced.Frac.RExports` and `NavierStokes.Unforced.FreqTr.Realization`.
`Breakdown.Periodic.fracR3EntryFormula` takes the proposition as a hypothesis.

The module uses the shared lemma `Breakdown.FracInternal.BilinH1.proj_inner` of
`NavierStokes.Unforced.Frac.RBilinH1`.

## What stays open

Nothing inside the module. The semigroup statement is a hypothesis, proved in
`NavierStokes.Unforced.Frac.RHeat`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace FracShiftCompare.Internal

open Breakdown.Freq

theorem phiSmul_norm_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    ‖fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef‖ ≤ τ ^ (-(1 / (2 * α))) := by
  refine (norm_smul_le _ _).trans ?_
  have h1 := Breakdown.FracInternal.PhiBound.fracPhiFactor_le hα hτ ξ
  rw [Real.norm_eq_abs]
  calc |fracPhiFactor α τ ξ| * ‖ContinuousLinearMap.id ℝ PDE.Analysis.Coef‖
      ≤ τ ^ (-(1 / (2 * α))) * 1 :=
        mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _) (Real.rpow_nonneg hτ.le _)
    _ = τ ^ (-(1 / (2 * α))) := mul_one _

theorem phiOp_ae {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (f : L2C) :
    (fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) f : Space → PDE.Analysis.Coef)
      =ᵐ[volume] fun ξ => fracPhiFactor α τ ξ • (f : Space → PDE.Analysis.Coef) ξ := by
  have h := Breakdown.Freq.fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) _ _ (Freq.aesm_factor α τ)
    (phiSmul_norm_le hα hτ) f
  simpa using h

theorem heat_mul_phi (α : ℝ) {t τ : ℝ} (ht : 0 ≤ t) (ξ : Space) :
    fracPhiFactor α τ ξ * fracHeatFactor α t ξ = fracPhiFactor α (t + τ) ξ := by
  unfold fracPhiFactor fracHeatFactor
  rw [max_eq_left ht, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem phiOp_heat {α t τ : ℝ} (hα : 1 < α) (ht : 0 ≤ t) (hτ : 0 < τ) (f : L2C) :
    fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) (fracHeatL2 α t f) =
      fieldOp id (fun ξ => fracPhiFactor α (t + τ) ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) f := by
  have htτ : 0 < t + τ := by linarith
  apply Lp.ext
  filter_upwards [phiOp_ae hα hτ (fracHeatL2 α t f), phiOp_ae hα htτ f,
    Breakdown.FracInternal.RHeat.op_ae α t f] with ξ h1 h2 h3
  rw [h1, h2, h3, smul_smul, heat_mul_phi α ht]

theorem phiX_heat {α t τ : ℝ} (hα : 1 < α) (hH : FracHeatSemigroup α) (ht : 0 ≤ t) (hτ : 0 < τ)
    (ψ : X) : fracPhiX α τ (fracHeatX α t ψ) = fracPhiX α (t + τ) ψ := by
  unfold fracPhiX
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [hH.2.2.2.2.2 t ψ, phiOp_heat hα ht hτ]

end FracShiftCompare.Internal

open FracShiftCompare.Internal

theorem fracHeatSolenoidalShift (α : ℝ) (hα : 1 < α) (hH : Freq.FracHeatSemigroup α) :
    FracHeatSolenoidalShift α := by
  intro t τ ht hτ A
  have htτ : 0 < t + τ := by linarith
  apply ext_inner_right ℝ
  intro ψ
  rw [hH.2.2.2.2.1, FracInternal.BilinH1.proj_inner hα hτ, FracInternal.BilinH1.proj_inner hα htτ, phiX_heat hα hH ht hτ]

end Breakdown.Periodic
