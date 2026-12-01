/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.Stokes.Ball.SectorForms

/-!
# The `L²` value of a finite combination of sector fields on a ball

## Motivation

A field of the sector subspace of `H¹(B(0, R))³` has a value in `L²(B(0, R); ℝ³)`, a class of
functions. For a finite combination of fields whose values are known functions, which function
represents the value of the combination?

## The idea

The value map is linear, so the value of `∑_k c_k ψ_k` is `∑_k c_k` times the value of `ψ_k`.
A finite sum and a scalar multiple of `L²` classes are represented, almost everywhere, by the
sum and the multiple of representatives. So if the value of `ψ_k` is `φ_k` almost everywhere on
the ball, the value of the combination is `x ↦ ∑_k c_k φ_k(x)` almost everywhere.

## Main results

* `sectorValue_sum_smul_ae` (every radius, both sectors, every finite family; scope: all).

## Relations

`sectorValue` is of `BasisSector.lean`; with `sectorValue_smoothSectorField_ae` of
`SectorForms.lean` the lemma gives the function of a combination of smooth sector fields. Level
8 of BlowupZoo has the same statement at `R = 32` for its own copy of the value map,
`NavierStokes.Nonuniqueness.Ball.sectorValue_sum_smul_ae`
(`NavierStokes/Nonuniqueness/Ball/SectorCapture.lean`), with the same proof.
`NavierStokes.Nonuniqueness.Exact.Ball.EigenTable.sectorValue_mode_ae` uses it for the retained
modes of a table of eigenpairs.

## What stays open

Level 8's theorem of the same name, for its own copy of the value map, is not derived from this
one.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Analysis
open scoped ENNReal RealInnerProductSpace

namespace PDE.Fluid.Stokes.Ball

variable {R : ℝ} {odd : Bool}

/-- **The value of a combination of sector fields is the combination of their values.** If the
`L²` value of `ψ k` is the function `φ k` almost everywhere on the ball, for every `k`, then the
value of `∑ k, c k • ψ k` is `x ↦ ∑ k, c k • φ k x` almost everywhere on the ball. -/
theorem sectorValue_sum_smul_ae {N : ℕ} (ψ : Fin N → sectorSubmodule R odd)
    (φ : Fin N → ℝ^3 → ℝ^3)
    (hψ : ∀ k, (sectorValue R odd (ψ k) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] φ k) (c : Fin N → ℝ) :
    (sectorValue R odd (∑ k, c k • ψ k) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] fun x ↦ ∑ k, c k • φ k x := by
  rw [map_sum]
  have hk : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)), ∀ k,
      (sectorValue R odd (c k • ψ k) : ℝ^3 → ℝ^3) x = c k • φ k x := by
    refine ae_all_iff.mpr fun k ↦ ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c k) (sectorValue R odd (ψ k)), hψ k] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ sectorValue R odd (c k • ψ k), hk]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ ↦ h2 k

end PDE.Fluid.Stokes.Ball
