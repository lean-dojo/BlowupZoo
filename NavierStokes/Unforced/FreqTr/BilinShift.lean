/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# The heat flow shifts the time parameter of the bilinear term

## Motivation

Is `e^{sΔ} K τ (u, v) = K (s + τ) (u, v)`? The abstract setting asks for this rule (field
`K_shift` of `Breakdown.MildFramework`). It says that the bilinear term already contains the
heat flow over the time `τ`. The module serves the realization of the equations on the Fourier
side (step 1 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

Test against `ψ`. The heat operator on `X` is self-adjoint, so the left side is the defining
form of `K τ` at `e^{sΔ} ψ`. That form sees `ψ` only through the field `phiX τ ψ`, and
`phiX τ (heatX s ψ) = phiX (s + τ) ψ`, since the multipliers satisfy
`2π|ξ| e^{-4π² τ |ξ|²} · e^{-4π² s |ξ|²} = 2π|ξ| e^{-4π² (s + τ) |ξ|²}` for `s ≥ 0`. Both
multipliers are bounded and continuous, so they act on `L²` by pointwise multiplication.

## Main results

* **all** `Breakdown.Freq.bilinShift`: for `s ≥ 0`, `τ > 0` and `u`, `v` in `X`,
  `heatX s (bilinX τ u v) = bilinX (s + τ) u v`. Hypotheses: `BilinExists`, `HeatSemigroup` and
  `FieldOpRealized`.
* **all** `Breakdown.Freq.Internal.BilinShift.phiX_heatX`: `phiX τ (heatX s ψ) = phiX (s + τ) ψ`
  for `s ≥ 0` and `τ > 0`.
* **general lemma** `Breakdown.Freq.Internal.BilinShift.phiFactor_mul_heatFactor`: the identity of
  the multipliers, for `s ≥ 0`.
* **general lemma** `Breakdown.Freq.Internal.BilinShift.phiFactor_abs_le`:
  `|phiFactor τ ξ| ≤ 1 + 1/τ` for `τ > 0`.

There are 4 further lemmas.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` uses `Breakdown.Freq.bilinShift` for the field
`K_shift` of the framework and for `Breakdown.Freq.mildOfWeak`.

The module uses the shared lemma `Breakdown.Freq.scalar_ae` of
`NavierStokes.Unforced.FreqTr.Statements`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.BilinShift

/-- `|phiFactor τ ξ| ≤ 1 + 1/τ` for `τ > 0`. -/
theorem phiFactor_abs_le {τ : ℝ} (hτ : 0 < τ) (ξ : Space) : |phiFactor τ ξ| ≤ 1 + τ⁻¹ := by
  unfold phiFactor
  set a : ℝ := 2 * π * ‖ξ‖ with ha
  have ha0 : 0 ≤ a := by positivity
  have hq : 4 * π ^ 2 * τ * ‖ξ‖ ^ 2 = τ * a ^ 2 := by rw [ha]; ring
  rw [hq]
  have he : 1 + τ * a ^ 2 ≤ Real.exp (τ * a ^ 2) := by
    linarith [Real.add_one_le_exp (τ * a ^ 2)]
  have hpos : 0 < 1 + τ * a ^ 2 := by positivity
  have hm : Real.exp (-(τ * a ^ 2)) * Real.exp (τ * a ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE : 0 < Real.exp (-(τ * a ^ 2)) := Real.exp_pos _
  have hinv : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ.ne'
  have hτi : 0 < τ⁻¹ := inv_pos.mpr hτ
  rw [abs_of_nonneg (by positivity)]
  have key : a ≤ (1 + τ⁻¹) * (1 + τ * a ^ 2) := by
    nlinarith [sq_nonneg (a - 1), mul_nonneg hτi.le (sq_nonneg a)]
  have h1 : a * Real.exp (-(τ * a ^ 2)) * (1 + τ * a ^ 2) ≤ a := by
    calc a * Real.exp (-(τ * a ^ 2)) * (1 + τ * a ^ 2)
        ≤ a * Real.exp (-(τ * a ^ 2)) * Real.exp (τ * a ^ 2) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = a := by rw [mul_assoc, hm, mul_one]
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_right hc hpos
  linarith

/-- For `s ≥ 0`, `phiFactor τ ξ * heatFactor s ξ = phiFactor (s + τ) ξ` for every `τ` and `ξ`. -/
theorem phiFactor_mul_heatFactor {s : ℝ} (hs : 0 ≤ s) (τ : ℝ) (ξ : Space) :
    phiFactor τ ξ * heatFactor s ξ = phiFactor (s + τ) ξ := by
  unfold phiFactor heatFactor
  rw [max_eq_left hs, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- If `HeatSemigroup` and `FieldOpRealized` hold, then `phiX τ (heatX s ψ) = phiX (s + τ) ψ` for
`s ≥ 0`, `τ > 0` and every `ψ` in `X`. -/
theorem phiX_heatX (h2 : HeatSemigroup) (h3 : FieldOpRealized) {s τ : ℝ} (hs : 0 ≤ s)
    (hτ : 0 < τ) (ψ : X) : phiX τ (heatX s ψ) = phiX (s + τ) ψ := by
  have hst : 0 < s + τ := by linarith
  simp only [phiX, ContinuousLinearMap.coe_comp, Function.comp_apply]
  congr 1
  change fieldOp id _ (heatX s ψ : L2C) = fieldOp id _ (ψ : L2C)
  rw [h2.2.2.2.2.2 s ψ]
  apply Lp.ext
  filter_upwards [scalar_ae h3 (continuous_phiFactor τ) (phiFactor_abs_le hτ) (heatL2 s ψ),
    scalar_ae h3 (continuous_heatFactor s) (heatFactor_le s) (ψ : L2C),
    scalar_ae h3 (continuous_phiFactor (s + τ)) (phiFactor_abs_le hst) (ψ : L2C)] with ξ e1 e2 e3
  rw [e1, e3]
  change phiFactor τ ξ • (fieldOp id (fun ξ => heatFactor s ξ • ContinuousLinearMap.id ℝ Coef)
    (ψ : L2C) : Space → Coef) ξ = _
  rw [e2, smul_smul, phiFactor_mul_heatFactor hs]

end Internal.BilinShift

open Internal.BilinShift in
/-- If `BilinExists`, `HeatSemigroup` and `FieldOpRealized` hold, then
`heatX s (bilinX τ u v) = bilinX (s + τ) u v` for `s ≥ 0`, `τ > 0` and `u`, `v` in `X`. This is the
proposition `BilinShift`. -/
theorem bilinShift (h1 : BilinExists) (h2 : HeatSemigroup) (h3 : FieldOpRealized) :
    BilinShift := by
  intro s τ hs hτ u v
  have hst : 0 < s + τ := by linarith
  apply ext_inner_right ℝ
  intro ψ
  rw [h2.2.2.2.2.1 s, Internal.bilinX_spec h1 hτ, Internal.bilinX_spec h1 hst, bilinForm, bilinForm,
    phiX_heatX h2 h3 hs hτ]

end Breakdown.Freq
