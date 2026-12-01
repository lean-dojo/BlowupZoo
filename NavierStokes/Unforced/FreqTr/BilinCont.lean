/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Phi
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear term is continuous in its time parameter

## Motivation

Is `τ ↦ K τ (u, v)` continuous for `τ > 0`? The abstract setting asks for it (field `K_cont` of
`Breakdown.MildFramework`). This module proves it for the model on the Fourier side. It serves
the realization of the equations (step 1 of the chain; question `unforced`). Every headline
chain reaches the module.

## The idea

For `0 < s ≤ τ` the bilinear term satisfies `K τ (u, v) = e^{(τ - s)Δ} K s (u, v)`. To see
this, test against `ψ`. The heat operator on `X` is self-adjoint, and
`phiX s (heatX t ψ) = phiX (s + t) ψ`, because the multipliers satisfy
`2π|ξ| e^{-4π² s |ξ|²} · e^{-4π² t |ξ|²} = 2π|ξ| e^{-4π² (s + t) |ξ|²}`. With `s = τ₀/2` the
continuity at `τ₀` follows from the strong continuity of the heat semigroup.

## Main results

* **all** `Breakdown.Freq.bilinContinuous`: for all `u`, `v` in `X` the map `τ ↦ bilinX τ u v`
  is continuous on `(0, ∞)`. Hypotheses: `BilinExists`, `FieldOpRealized` and `HeatSemigroup`;
  four further hypotheses are not used.
* **all** `Breakdown.Freq.Internal.BilinCont.bilinX_shift`: `bilinX τ u v =
  heatX (τ - s) (bilinX s u v)` for `0 < s ≤ τ`.
* **all** `Breakdown.Freq.Internal.BilinCont.phiX_heatX`: `phiX s (heatX t ψ) = phiX (s + t) ψ`
  for `s > 0` and `t ≥ 0`.
* **general lemma** `Breakdown.Freq.Internal.BilinCont.phiFactor_mul_heatFactor`: the identity of
  the two multipliers, for `t ≥ 0`.

## Relations

The module imports `NavierStokes.Unforced.FreqTr.Phi`. `NavierStokes.Unforced.FreqTr.Realization`
uses `Breakdown.Freq.bilinContinuous` for the field `K_cont` of the framework.
`NavierStokes.Unforced.FreqTr.BilinShift` proves the same shift rule in the form that the
framework asks for.

The module uses the shared lemma `Breakdown.Freq.Internal.bilinX_spec` of
`NavierStokes.Unforced.FreqTr.Statements`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
Continuity at `τ = 0` is not claimed; the bound of the bilinear term grows like `τ^(-3/4)`
there.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.BilinCont

/-- For `t ≥ 0`, `phiFactor s ξ * heatFactor t ξ = phiFactor (s + t) ξ` for every `s` and `ξ`. -/
theorem phiFactor_mul_heatFactor (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : Space) :
    phiFactor s ξ * heatFactor t ξ = phiFactor (s + t) ξ := by
  unfold phiFactor heatFactor
  rw [max_eq_left ht, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- If `FieldOpRealized` and `HeatSemigroup` hold, then `phiX s (heatX t ψ) = phiX (s + t) ψ` for
`s > 0`, `t ≥ 0` and every `ψ` in `X`. -/
theorem phiX_heatX (h6 : FieldOpRealized) (h7 : HeatSemigroup) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (ψ : X) : phiX s (heatX t ψ) = phiX (s + t) ψ := by
  have e1 : phiX s (heatX t ψ) = toPhys (fieldOp id
      (fun ξ => phiFactor s ξ • ContinuousLinearMap.id ℝ Coef) ((heatX t ψ : X) : L2C)) := rfl
  have e2 : phiX (s + t) ψ = toPhys (fieldOp id
      (fun ξ => phiFactor (s + t) ξ • ContinuousLinearMap.id ℝ Coef) (ψ : L2C)) := rfl
  rw [e1, e2, h7.2.2.2.2.2 t ψ]
  congr 1
  apply Lp.ext
  have ha := scalar_ae h6 (continuous_phiFactor s) (Internal.Phi.phiFactor_le hs)
    (heatL2 t (ψ : L2C))
  have hb : (heatL2 t (ψ : L2C) : Space → Coef) =ᵐ[volume] fun ξ => heatFactor t ξ • (ψ : L2C) ξ :=
    scalar_ae h6 (continuous_heatFactor t) (heatFactor_le t) (ψ : L2C)
  have hc := scalar_ae h6 (continuous_phiFactor (s + t))
    (Internal.Phi.phiFactor_le (add_pos_of_pos_of_nonneg hs ht)) (ψ : L2C)
  filter_upwards [ha, hb, hc] with ξ a b c
  rw [a, b, c, smul_smul, phiFactor_mul_heatFactor s ht]

/-- If `BilinExists`, `FieldOpRealized` and `HeatSemigroup` hold, then
`bilinX τ u v = heatX (τ - s) (bilinX s u v)` for `0 < s ≤ τ` and all `u`, `v` in `X`. -/
theorem bilinX_shift (h1 : BilinExists) (h6 : FieldOpRealized) (h7 : HeatSemigroup) {s τ : ℝ}
    (hs : 0 < s) (hsτ : s ≤ τ) (u v : X) : bilinX τ u v = heatX (τ - s) (bilinX s u v) := by
  have ht : 0 ≤ τ - s := sub_nonneg.mpr hsτ
  have hτ : 0 < τ := lt_of_lt_of_le hs hsτ
  have hst : s + (τ - s) = τ := by ring
  have hφ : ∀ ψ : X, phiX s (heatX (τ - s) ψ) = phiX τ ψ := fun ψ =>
    (phiX_heatX h6 h7 hs ht ψ).trans (congrArg (fun r => phiX r ψ) hst)
  apply ext_inner_right ℝ
  intro ψ
  rw [bilinX_spec h1 hτ u v ψ, h7.2.2.2.2.1 (τ - s), bilinX_spec h1 hs u v]
  unfold bilinForm
  rw [hφ]

end Internal.BilinCont

open Internal.BilinCont in
/-- If `BilinExists`, `FieldOpRealized` and `HeatSemigroup` hold, then for all `u`, `v` in `X` the
map `τ ↦ bilinX τ u v` is continuous on `(0, ∞)`. The statement has four further hypotheses,
`BilinBound`, `TrilinearBound`, `PhiBounds` and `PhiVelocity`, which the proof does not use. -/
theorem bilinContinuous (h1 : BilinExists) (_h2 : BilinBound) (_h3 : TrilinearBound)
    (_h4 : PhiBounds) (_h5 : PhiVelocity) (h6 : FieldOpRealized) (h7 : HeatSemigroup) :
    BilinContinuous := by
  intro u v τ₀ hτ₀
  have hτ : (0 : ℝ) < τ₀ := hτ₀
  have hs : 0 < τ₀ / 2 := by positivity
  have hc : ContinuousAt (fun t => heatX t (bilinX (τ₀ / 2) u v)) (τ₀ - τ₀ / 2) :=
    (h7.2.2.2.1 (bilinX (τ₀ / 2) u v)).continuousAt (Ici_mem_nhds (by linarith))
  have hcont : ContinuousAt (fun τ => heatX (τ - τ₀ / 2) (bilinX (τ₀ / 2) u v)) τ₀ :=
    ContinuousAt.comp_of_eq (g := fun t => heatX t (bilinX (τ₀ / 2) u v)) (f := fun τ => τ - τ₀ / 2)
      hc (continuous_sub_right (τ₀ / 2)).continuousAt rfl
  have heq : (fun τ => heatX (τ - τ₀ / 2) (bilinX (τ₀ / 2) u v)) =ᶠ[nhds τ₀]
      (fun τ => bilinX τ u v) := by
    filter_upwards [Ioi_mem_nhds (show τ₀ / 2 < τ₀ by linarith)] with τ hτ'
    exact (bilinX_shift h1 h6 h7 hs (le_of_lt hτ') u v).symm
  exact (hcont.congr heq).continuousWithinAt

end Breakdown.Freq
