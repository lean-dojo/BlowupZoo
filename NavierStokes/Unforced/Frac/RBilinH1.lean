/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StBilinH1
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear term on a smooth field of class `H¹`: the heat flow of the advection term

## Motivation

`fracBilinX α τ` is defined by duality. To identify a mild solution in `Freq.X` with a
solution on the Fourier side, the regularity theory needs the value of the bilinear term on
the embedding of an explicit smooth field. This module computes it. It serves the regularity
of mild solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

Let `f` be smooth and divergence free, with `f` and its partial derivatives in `L²`
(`IsH1Field`), and bounded with bounded gradient. Then `(f·∇)f` is in `L²`. The velocity and
the partial derivatives of `embedX f` are `f` and `∂ⱼf` almost everywhere, so the trilinear
form `T(embedX f, embedX f, w)` is `∫ (f·∇)f · w`. The operator `fracHeatSolenoidal α τ` is
the projection on `X` of the multiplier `2π|ξ| e^{-τ(2π|ξ|)^{2α}}` applied to the Fourier
transform of an `L²` field; its pairing with `ψ` is the pairing of the field with
`fracPhiX α τ ψ`. Both sides of the formula then have the same inner product with every `ψ`.

## Main results

* **all** `Breakdown.FracInternal.BilinH1.formula`: for `α > 1`, `FracBilinExists α` implies
  `FracBilinH1Formula α`: for an `H¹` field `f` that is bounded with bounded gradient and
  every `τ > 0`, `fracBilinX α τ (embedX f) (embedX f)` equals minus `fracHeatSolenoidal α τ`
  applied to the `L²` class of `(f·∇)f`.

The 12 private declarations are the specification of `fracBilinX`, the action of scalar
multipliers almost everywhere, inner products under complexification and under the Fourier
transform, bounds of the multiplier, and the pairing of the projection.

## Relations

`Breakdown.Freq.FracBilinH1Formula` is defined in `NavierStokes.Unforced.Frac.StBilinH1`; the
module uses `NavierStokes.Unforced.FreqTr.Realization`. The theorem is closed in
`NavierStokes.Unforced.Frac.RExports` as `Breakdown.Freq.fracBilinH1_holds`, which
`NavierStokes.Unforced.Frac.RegPowerBilinPhys` uses through its hypothesis. The membership of
the advection term in `L²` is `Breakdown.Freq.Internal.BilinH1.advection_memLp` of
`NavierStokes.Unforced.FreqTr.BilinH1`.

## What stays open

Nothing beyond `Breakdown.Freq.FracBilinExists`, which `Breakdown.Freq.fracBilin_holds`
proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracInternal.BilinH1

open Breakdown.Freq

theorem proj_inner {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (g : L2R) (ψ : X) :
    inner ℝ (fracHeatSolenoidal α τ g) ψ = inner ℝ g (fracPhiX α τ ψ) := by
  set M := fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef)
    with hMdef
  have hM : ∀ f : L2C, (M f : Space → Coef) =ᵐ[volume] fun ξ => fracPhiFactor α τ ξ • f ξ := by
    intro f
    have := fieldOp_id_ae _ (1 + τ⁻¹) (Freq.aesm_factor α τ) (Freq.norm_fracPhiOp_le hα hτ) f
    simpa using this
  have hsa : ∀ a b : L2C, inner ℝ (M a) b = inner ℝ a (M b) := by
    intro a b
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM a, hM b] with x ha hb
    rw [ha, hb, real_inner_smul_left, real_inner_smul_right]
  have hproj : ∀ w : L2C, inner ℝ (projX w) ψ = inner ℝ w (ψ : L2C) := fun w =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ψ w
  show inner ℝ (projX (M (freqTrR (complexify g)))) ψ = inner ℝ g (realPart (freqTrInvR (M ψ)))
  rw [hproj, hsa, Freq.Internal.BilinH1.inner_freqTrR, Freq.inner_complexify]

theorem formula (α : ℝ) (hα : 1 < α) (h1 : FracBilinExists α) : FracBilinH1Formula α := by
  intro f hf hb τ hτ
  apply ext_inner_right ℝ
  intro ψ
  obtain ⟨_, hv, hp⟩ := h1Consistency_holds f hf
  have hA := Freq.toLpOrZero_ae (Breakdown.Freq.Internal.BilinH1.advection_memLp hf hb)
  rw [Freq.spec_of_exists h1 hτ, inner_neg_left, proj_inner hα hτ, fracBilinForm,
    MeasureTheory.L2.inner_def]
  have ht : trilinear (embedX f) (embedX f) (fracPhiX α τ ψ : Space → Space) =
      ∫ x, inner ℝ ((toLpOrZero 2 (fun x => advectionAt f x) : Space → Space) x)
        ((fracPhiX α τ ψ : Space → Space) x) := by
    unfold trilinear
    apply integral_congr_ae
    filter_upwards [hv, ae_all_iff.2 hp, hA] with x hx hpx hax
    rw [hax, Breakdown.Freq.Internal.BilinH1.advectionAt_eq_sum, sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx, hpx j, real_inner_smul_left]
  rw [ht]
  ring

end Breakdown.FracInternal.BilinH1
