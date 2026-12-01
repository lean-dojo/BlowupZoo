/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.Space.Measure
public import PDE.Analysis.LinearAlgebra.InnerProduct

/-!
# Convergence of pairings against test fields extends to all of L² for bounded sequences

## Motivation

Several limits in the compactness argument for held solutions are proved first against
smooth fields of compact support. The equation is tested against solenoidal fields in
`L²`. This module provides the passage from the first class to the second. It serves the
analogue with fractional dissipation of the step "a certificate gives a weak profile"
(question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

In a real inner product space let `xₙ` be bounded by `B`, and let `⟨xₙ, z⟩ → ⟨x₀, z⟩` for
all `z` in a dense set. For an arbitrary `z` choose `z'` in the dense set close to `z`;
then `|⟨xₙ - x₀, z⟩| ≤ |⟨xₙ - x₀, z'⟩| + (B + ‖x₀‖) ‖z - z'‖`. Smooth fields of compact
support are dense in `L²(ℝ³; ℝ³)`.

## Main results

* **general lemma** `Breakdown.SteadyCert.WeakPairingInternal.tendsto_pair_of_tests`: if `fₙ` are
  in `L²` with `∫ |fₙ|² ≤ B`, `f₀` is in `L²` and `∫ fₙ·ψ → ∫ f₀·ψ` for every smooth `ψ`
  of compact support, then `∫ fₙ·ζ → ∫ f₀·ζ` for every `ζ` in `L²`.

## Relations

The module imports only `NavierStokes.Unforced.FracCert.Defs`.
`Breakdown.SteadyCert.crossPairingLimit_of` and
`Breakdown.SteadyCert.profileFreePairingLimit_of` use `tendsto_pair_of_tests`;
`NavierStokes.Unforced.FracCert.HeldStateLimitAApply` and
`NavierStokes.Unforced.FracCert.HeldStateLimitAFree` use the two identities.

The module uses the shared lemmas `Breakdown.pair_eq` and `Breakdown.norm_toLp_sq` of
`NavierStokes.Unforced.Space.Measure`.

The module uses the shared lemmas `PDE.Analysis.tendsto_inner_of_dense` of
`PDE.Analysis.LinearAlgebra.InnerProduct`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace WeakPairingInternal

theorem tendsto_pair_of_tests {f : ℕ → Space → Space} {f₀ : Space → Space} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hB : ∀ n, ∫ y, ‖f n y‖ ^ 2 ≤ B) (hf₀ : MemLp f₀ 2 volume)
    (htest : ∀ ψ : Space → Space, IsTestVectorField ψ →
      Tendsto (fun n => ∫ y, inner ℝ (f n y) (ψ y)) atTop (nhds (∫ y, inner ℝ (f₀ y) (ψ y))))
    {ζ : Space → Space} (hζ : MemLp ζ 2 volume) :
    Tendsto (fun n => ∫ y, inner ℝ (f n y) (ζ y)) atTop (nhds (∫ y, inner ℝ (f₀ y) (ζ y))) := by
  have hD := Lp.dense_hasCompactSupport_contDiff (E := Space) (F := Space) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  have hnB : ∀ n, ‖(hf n).toLp (f n)‖ ≤ Real.sqrt B := by
    intro n
    rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq]
    exact Real.sqrt_le_sqrt (hB n)
  have key := tendsto_inner_of_dense hD hnB (x₀ := hf₀.toLp f₀) ?_ (hζ.toLp ζ)
  · simp only [pair_eq (hf _) hζ, pair_eq hf₀ hζ]
    exact key
  · rintro Z ⟨ψ, hZψ, hψs, hψd⟩
    have hψ : IsTestVectorField ψ := ⟨hψd, hψs⟩
    have hψ2 : MemLp ψ 2 volume := hψd.continuous.memLp_of_hasCompactSupport hψs
    have e : ∀ g : Space → Space, ∀ hg : MemLp g 2 volume,
        inner ℝ (hg.toLp g) Z = ∫ y, inner ℝ (g y) (ψ y) := by
      intro g hg
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp, hZψ] with y h1 h2
      rw [h1, h2]
    simp only [e]
    exact htest ψ hψ

end WeakPairingInternal

end SteadyCert

end Breakdown
