/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.FreqTr.BilinTestFormula
public import NavierStokes.Unforced.FreqTr.Heat
public import PDE.Analysis.Complex.Definitions

/-!
# The heat semigroup shifts the time of the whole-space source operator

The source operator `Freq.heatDivFree τ` on `ℝ³` stands for `A ↦ e^(τΔ) P A`, so a further heat flow
adds to its time, and it is continuous in `τ > 0`. The main result is
`Breakdown.Periodic.heatDivFreeShift`: if `Freq.FieldOpRealized` and `Freq.HeatSemigroup` hold, then
`heatX t (heatDivFree τ A) = heatDivFree (t + τ) A` for `t ≥ 0`, `τ > 0` and every `A` in `L²`.
`Breakdown.Periodic.heatDivFreeContinuous` derives the continuity from it, and
`NavierStokes.Unforced.Torus.CompareFinal` passes both to `Breakdown.Periodic.r3EntryFormula` and
the continuity also to `Breakdown.Periodic.r3LambdaFormula` and `Breakdown.Periodic.windowBound`.

## Motivation

The whole-space source operator `Freq.heatDivFree τ` maps an `L²` field `A` to the element of
`Freq.X` that stands for `e^{τΔ} P A`. The entry formulas of the comparison in the torus chain
(question `unforced`) need two properties: a further heat flow adds to `τ`, and the operator
is continuous in `τ > 0`. This module proves them, the propositions
`Breakdown.Periodic.HeatDivFreeShift` and `Breakdown.Periodic.HeatDivFreeContinuous`.

## The idea

On the Fourier side `heatDivFree τ` multiplies the transform of `A` by
`2π|ξ| e^(-4π²τ|ξ|²)` and projects on `Freq.X`, and the heat operator multiplies by
`e^(-4π²t|ξ|²)`. The product of the two multipliers is the multiplier of
`heatDivFree (t + τ)`. The identity `heatX t (heatDivFree τ A) = heatDivFree (t + τ) A` is
proved by pairing both sides with an arbitrary element of `Freq.X`: the heat operator is
symmetric, and the pairing with `heatDivFree τ A` is the `L²` pairing of `A` with `phiX τ`.
Continuity at `τ₀ > 0` follows, because near `τ₀` the operator is
`heatX (τ - τ₀/2)` applied to the fixed element `heatDivFree (τ₀/2) A`, and the heat semigroup
is strongly continuous.

## Main results

* **all** `Breakdown.Periodic.heatDivFreeShift`: for `t ≥ 0`, `τ > 0` and every `A` in `L²`,
  `heatX t (heatDivFree τ A) = heatDivFree (t + τ) A`. Hypotheses: `Freq.FieldOpRealized`,
  `Freq.HeatSemigroup`.
* **all** `Breakdown.Periodic.heatDivFreeContinuous`: for every `A` the map
  `τ ↦ heatDivFree τ A` is continuous on `(0, ∞)`. Hypotheses: `HeatDivFreeShift`,
  `Freq.HeatSemigroup`.
* **all** `Breakdown.Periodic.CompareHeatDivFree.Internal.phiX_heat`:
  `phiX τ (heatX t ψ) = phiX (t + τ) ψ` for `t ≥ 0` and `τ > 0`.
* **general lemma** `Breakdown.Periodic.CompareHeatDivFree.Internal.heatFactor_mul_phiFactor`: for
  `t ≥ 0` the product of the multipliers of `phiX τ` and of the heat operator at `t` is the
  multiplier of `phiX (t + τ)`.
* and 3 further lemmas.

## Relations

The proof uses `NavierStokes.Unforced.FreqTr.BilinTestFormula` and
`NavierStokes.Unforced.FreqTr.Heat`. `NavierStokes.Unforced.Torus.CompareFinal` passes the two
results to `Breakdown.Periodic.r3EntryFormula`, `Breakdown.Periodic.r3LambdaFormula` and
`Breakdown.Periodic.windowBound`. The module `NavierStokes.Unforced.Torus.HeatDivFreeCont`
proves the same continuity by another route, as `Breakdown.Periodic.heatDivFree_continuousOn`.

## What stays open

Nothing inside the module: both results hold for every `A`, given two properties of the
whole-space realization that `NavierStokes.Unforced.Torus.Main` supplies.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace CompareHeatDivFree.Internal

open Breakdown.Freq

/-- For `t ≥ 0` the product of the multipliers of `phiX τ` and of the heat operator at `t` is the
multiplier of `phiX (t + τ)`. -/
theorem heatFactor_mul_phiFactor {t τ : ℝ} (ht : 0 ≤ t) (ξ : Space) :
    Freq.phiFactor τ ξ * Freq.heatFactor t ξ = Freq.phiFactor (t + τ) ξ := by
  unfold Freq.phiFactor Freq.heatFactor
  rw [max_eq_left ht, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem phiOp_heat (hF : Freq.FieldOpRealized) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) (f : Freq.L2C) :
    Freq.fieldOp id (fun ξ => Freq.phiFactor τ ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) (Freq.heatL2 t f) =
      Freq.fieldOp id (fun ξ => Freq.phiFactor (t + τ) ξ • ContinuousLinearMap.id ℝ PDE.Analysis.Coef) f := by
  have htτ : 0 < t + τ := by linarith
  apply Lp.ext
  filter_upwards [Freq.phi_ae hF hτ (Freq.heatL2 t f), Freq.phi_ae hF htτ f,
    Freq.Internal.Heat.heat_ae hF t f] with ξ h1 h2 h3
  rw [h1, h2, h3, smul_smul, heatFactor_mul_phiFactor ht]

/-- If `Freq.FieldOpRealized` and `Freq.HeatSemigroup` hold, then
`Freq.phiX τ (Freq.heatX t ψ) = Freq.phiX (t + τ) ψ` for `t ≥ 0`, `τ > 0` and `ψ` in `Freq.X`. -/
theorem phiX_heat (hF : Freq.FieldOpRealized) (hH : Freq.HeatSemigroup) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (ψ : Freq.X) : Freq.phiX τ (Freq.heatX t ψ) = Freq.phiX (t + τ) ψ := by
  unfold Freq.phiX
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [hH.2.2.2.2.2 t ψ, phiOp_heat hF ht hτ]

end CompareHeatDivFree.Internal

open CompareHeatDivFree.Internal

/-- If `Freq.FieldOpRealized` and `Freq.HeatSemigroup` hold, then `HeatDivFreeShift` holds. It says
that `Freq.heatX t (Freq.heatDivFree τ A) = Freq.heatDivFree (t + τ) A` for `t ≥ 0`, `τ > 0` and
every `A` in `Freq.L2R`. -/
theorem heatDivFreeShift (hF : Freq.FieldOpRealized) (hH : Freq.HeatSemigroup) : HeatDivFreeShift := by
  intro t τ ht hτ A
  have htτ : 0 < t + τ := by linarith
  apply ext_inner_right ℝ
  intro ψ
  rw [hH.2.2.2.2.1, Freq.Internal.BilinTestFormula.heatDivFree_inner hF hτ,
    Freq.Internal.BilinTestFormula.heatDivFree_inner hF htτ, phiX_heat hF hH ht hτ]

/-- If `HeatDivFreeShift` and `Freq.HeatSemigroup` hold, then for every `A` in `Freq.L2R` the map
`τ ↦ Freq.heatDivFree τ A` is continuous on `(0, ∞)`. -/
theorem heatDivFreeContinuous (hS : HeatDivFreeShift) (hH : Freq.HeatSemigroup) :
    HeatDivFreeContinuous := by
  intro A
  refine fun τ₀ hτ₀ => (ContinuousAt.continuousWithinAt ?_)
  have hτ₀ : 0 < τ₀ := hτ₀
  have hh : 0 < τ₀ / 2 := by linarith
  set x := Freq.heatDivFree (τ₀ / 2) A
  have hc : ContinuousAt (fun τ => Freq.heatX (τ - τ₀ / 2) x) τ₀ := by
    have hw : ContinuousWithinAt (fun t => Freq.heatX t x) (Ici 0) (τ₀ - τ₀ / 2) :=
      hH.2.2.2.1 x _ (by simp only [mem_Ici]; linarith)
    have hat : ContinuousAt (fun t => Freq.heatX t x) (τ₀ - τ₀ / 2) :=
      hw.continuousAt (Ici_mem_nhds (by linarith))
    exact hat.comp (f := fun τ : ℝ => τ - τ₀ / 2) (by fun_prop)
  refine hc.congr ?_
  filter_upwards [lt_mem_nhds (show τ₀ / 2 < τ₀ by linarith)] with τ hτ
  have := hS (τ - τ₀ / 2) (τ₀ / 2) (by linarith) hh A
  rw [sub_add_cancel] at this
  exact this

end Breakdown.Periodic
