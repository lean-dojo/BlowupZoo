/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.CouplingStatements
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# A bound of all pairings gives a bound of the inverse quadratic form

The analysis bounds each pairing `c* t` of the trace data `t` of a perturbation by a form `G(c)`,
while the credit of a patch needs the inverse form of `t`.
`Breakdown.CertCell.Coupling.inverseFormCredit` passes from one to the other: for a positive
definite real `G` and `A ≥ 0`, if `‖c* t‖² ≤ A · realQuadForm G c` for all complex `c`, then
`realQuadForm G⁻¹ t ≤ A`. The proof takes `c = G⁻¹ t`, and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` passes the lemma to
`Breakdown.CertCell.Bridge.patchCredit`.

## Motivation

The credit of a patch is bounded by a quadratic form in the trace data `t` of a perturbation,
with the inverse of a positive definite matrix `G` attached to the test functions. What the
analysis gives is a bound of each pairing `c* t` by the form `G(c)`. This module passes from
one to the other. It is a lemma of linear algebra for the credit patches of the cell layer
(question `unforced`).

## The idea

Let `G` be real, symmetric and positive definite, and let `|c* t|² ≤ A · G(c)` for all complex
vectors `c`. Choose `c = G⁻¹ t`. Then `c* t = t* G⁻¹ t = G(c)`, a real number `τ`. The hypothesis
gives `τ² ≤ A τ`, hence `τ ≤ A` (if `τ ≤ 0` use `A ≥ 0`). This is the duality between a quadratic
form and its inverse.

## Main results

* **general lemma** `Breakdown.CertCell.Coupling.inverseFormCredit`: the proposition
  `InverseFormCreditHolds`: for a positive definite real matrix `G` of size `N`, a complex
  vector `t` and `A ≥ 0` with `‖c* t‖² ≤ A · realQuadForm G c` for all `c`,
  `realQuadForm G⁻¹ t ≤ A`.

## Relations

`Breakdown.CertCell.Coupling.InverseFormCreditHolds` and
`Breakdown.CertCell.Coupling.realQuadForm` are defined in
`NavierStokes.Unforced.CertCell.CouplingStatements` and
`NavierStokes.Unforced.CertCell.StatementDefs`. `Breakdown.CertCell.creditPatchBound_closed`
(`NavierStokes.Unforced.CertCell.CellLayerPartProofs`) passes `inverseFormCredit` to
`Breakdown.CertCell.Bridge.patchCredit`, which turns the trace bound on a patch into the
matrix form of the credit.

The module uses the shared lemmas `PDE.Analysis.conjTranspose_map_ofReal_of_transpose_eq` and
`PDE.Analysis.map_ofReal_mul_map_inv_eq_one` of `PDE.Analysis.LinearAlgebra.Matrix`.

## What stays open

Nothing: the lemma is proved for all matrices as stated.
-/

open PDE.Analysis

@[expose] public section

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Coupling

namespace InverseCreditInternal

end InverseCreditInternal

open InverseCreditInternal in
/-- The proposition `InverseFormCreditHolds` holds: a bound of `t` by the form of `G` bounds the
form of `G⁻¹` at `t`. For a positive definite real matrix `G` of size `N`, a complex vector `t` and
`A ≥ 0`, if `‖star c ⬝ᵥ t‖ ^ 2 ≤ A * realQuadForm G c` for all `c`, then `realQuadForm G⁻¹ t ≤ A`.
-/
theorem inverseFormCredit : InverseFormCreditHolds := by
  intro N G t A hG hA hbound
  set Gc := G.map (fun s : ℝ => (s : ℂ)) with hGc
  set Hc := G⁻¹.map (fun s : ℝ => (s : ℂ)) with hHc
  have hdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have hsymm : (G⁻¹)ᵀ = G⁻¹ := by
    have h := hG.isHermitian.inv
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h
  have hHh : Hcᴴ = Hc := conjTranspose_map_ofReal_of_transpose_eq G⁻¹ hsymm
  set c := Hc *ᵥ t with hc
  have hGcc : Gc *ᵥ c = t := by
    rw [hc, mulVec_mulVec, hGc, hHc, map_ofReal_mul_map_inv_eq_one G hdet, one_mulVec]
  have hct : star c ⬝ᵥ t = star t ⬝ᵥ (Hc *ᵥ t) := by
    rw [hc, star_mulVec, ← dotProduct_mulVec, hHh]
  set τ := realQuadForm G⁻¹ t with hτ
  have hτre : (star c ⬝ᵥ t).re = τ := by
    rw [hct, hτ]
    rfl
  have hquad : realQuadForm G c = τ := by
    show (star c ⬝ᵥ (Gc *ᵥ c)).re = τ
    rw [hGcc, hτre]
  have hsq : τ ^ 2 ≤ ‖star c ⬝ᵥ t‖ ^ 2 := by
    rw [← hτre]
    have h1 : |(star c ⬝ᵥ t).re| ≤ ‖star c ⬝ᵥ t‖ := Complex.abs_re_le_norm _
    have h2 := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
    simpa using h2
  have hmain : τ ^ 2 ≤ A * τ := by
    have := hbound c
    rw [hquad] at this
    linarith
  rcases le_or_gt τ 0 with hle | hpos
  · linarith
  · nlinarith
