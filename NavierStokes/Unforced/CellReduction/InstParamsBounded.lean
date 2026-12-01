/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements

/-!
# The parameter set of an extended certificate is bounded

A parameter `q` of an extended certificate satisfies `|q j| ≤ radius j` for `j` in `adjointSet` and
`∑ (scale j · q j)² ≤ stiffRadius²` over the other `j`, so its coordinates are bounded when no scale
is zero. `Breakdown.CellReduction.Instantiation.paramsBounded_holds` proves it with the bound
`∑ⱼ (|radius j| + |stiffRadius| / |scale j|)`.
`NavierStokes.Unforced.CellReduction.InstAdjointStructure` and
`NavierStokes.Unforced.CellReduction.InstAssembly` use it, because several estimates of the cell
layer are uniform only over bounded parameters.

## Motivation

Several estimates of the cell layer are uniform only over parameters in a bounded set. Is the
parameter set of an extended certificate bounded? This module proves it when all scales are
nonzero. It serves the instantiation of the extended certificate by shape data, a step of the
cell layer (question `unforced`).

## The idea

A parameter `q` belongs to the set when `|q j| ≤ radius j` for `j` in `adjointSet` and
`∑ (scale j · q j)² ≤ stiffRadius²`, the sum over the other `j`. A coordinate in `adjointSet`
is bounded by its radius. For another coordinate, one term of the sum is at most the sum, so
`|q i| ≤ |stiffRadius| / |scale i|`. The number `∑ⱼ (|radius j| + |stiffRadius| / |scale j|)`
bounds all coordinates.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.paramsBounded_holds`: the proposition
  `ParamsBoundedHolds`: for all extended certificate data `d` with `scale j ≠ 0` for every
  `j` there is `M` with `|q i| ≤ M` for all `q` in `d.params` and all `i`.

The module has this one declaration.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstanceStatements`, which states
`Breakdown.CellReduction.Instantiation.ParamsBoundedHolds`. The parameter set is
`Breakdown.ExtendedCertificateData.params` of `NavierStokes.Unforced.Cert.ExtendedStatement`.
The result is used in `NavierStokes.Unforced.CellReduction.InstAdjointStructure` and
`NavierStokes.Unforced.CellReduction.InstAssembly`.

## What stays open

Nothing: the statement is proved for all data with nonzero scales. That the scales are
nonzero is a clause of the certificate.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

/-- For all extended certificate data `d` with `d.scale j ≠ 0` for every `j` there is `M` with
`|q i| ≤ M` for all `q` in `d.params` and all `i`. This is the proposition `ParamsBoundedHolds`. -/
theorem paramsBounded_holds : ParamsBoundedHolds := by
  intro k d hscale
  refine ⟨∑ j, (|d.radius j| + |d.stiffRadius| / |d.scale j|), ?_⟩
  intro q hq i
  obtain ⟨hadj, hstiff⟩ := hq
  have hterm : ∀ j, 0 ≤ |d.radius j| + |d.stiffRadius| / |d.scale j| := fun j =>
    add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsingle : |d.radius i| + |d.stiffRadius| / |d.scale i| ≤
      ∑ j, (|d.radius j| + |d.stiffRadius| / |d.scale j|) :=
    Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
  refine le_trans ?_ hsingle
  by_cases hi : i ∈ d.adjointSet
  · have h1 : |q i| ≤ |d.radius i| := le_trans (hadj i hi) (le_abs_self _)
    have h2 : 0 ≤ |d.stiffRadius| / |d.scale i| := div_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  · have hic : i ∈ d.adjointSetᶜ := Finset.mem_compl.mpr hi
    have hsq : (d.scale i * q i) ^ 2 ≤ d.stiffRadius ^ 2 := by
      refine le_trans ?_ hstiff
      exact Finset.single_le_sum (f := fun j => (d.scale j * q j) ^ 2)
        (fun j _ => sq_nonneg _) hic
    have habs : |d.scale i| * |q i| ≤ |d.stiffRadius| := by
      rw [← abs_mul]
      exact sq_le_sq.mp hsq
    have hpos : 0 < |d.scale i| := abs_pos.mpr (hscale i)
    have h3 : |q i| ≤ |d.stiffRadius| / |d.scale i| := by
      rw [le_div_iff₀ hpos]
      linarith
    have h4 : 0 ≤ |d.radius i| := abs_nonneg _
    linarith

end Instantiation

end CellReduction

end Breakdown
