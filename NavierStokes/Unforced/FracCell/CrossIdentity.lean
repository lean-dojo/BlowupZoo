/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StClauses

/-!
# The identity `(u·∇)w + (w·∇)u = curl w × u + curl u × w + ∇(u·w)` at one point

## Motivation

The convection term linearized at a profile `W` is `(W·∇)v + (v·∇)W`. The model of a cell
writes it with the curls of `v` and of `W`, up to a gradient, which the row norm does not see.
Which identity allows this? This module proves it, as an identity of linear algebra at one
point. It serves the analogue with fractional dissipation, in the step from a cell certificate
to a steady certificate (question `unforced`).

## The idea

Let `Du`, `Dw` be the matrices of the derivatives of two fields at a point and `u`, `w` their
values. Then `Dw u + Du w = curl(Dw) × u + curl(Du) × w + Duᵀ w + Dwᵀ u`. The last two terms
are the gradient of `u·w`. The proof writes both sides in the three coordinates, with the curl
of a matrix `M` given by its antisymmetric part, and compares the coordinates.

## Main results

* **general lemma** `Breakdown.CellCert.crossIdentity`: the proposition `CrossIdentityStatement`:
  for all vectors `u`, `w` of `ℝ³` and all continuous linear maps `Du`, `Dw` of `ℝ³`,
  `Dw u + Du w = crossVec (curlOf Dw) u + crossVec (curlOf Du) w + Duᵀ w + Dwᵀ u`.

The module has 3 further lemmas: a vector, the image of a vector under a linear map and the
image under its adjoint, written in coordinates.

## Relations

The proposition `Breakdown.CellCert.CrossIdentityStatement` is defined in
`NavierStokes.Unforced.FracCell.StClauses`; `Breakdown.CellCert.curlOf` and
`Breakdown.CellCert.crossVec` are defined in `NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.CertificateOfCell` uses the identity for the comparison of the
linearized operator with its model, `Breakdown.CellCert.modelField_holds`.

## What stays open

Nothing: the lemma is an identity of linear algebra and is proved in full generality as
stated.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CellCert

namespace CrossIdentityInternal

theorem apply_coord (A : Space →L[ℝ] Space) (u : Space) (l : Fin 3) :
    A u l = u 0 * entry A l 0 + u 1 * entry A l 1 + u 2 * entry A l 2 := by
  conv_lhs => rw [vec_eq u]
  simp [entry]

theorem adjoint_coord (A : Space →L[ℝ] Space) (w : Space) (k : Fin 3) :
    ContinuousLinearMap.adjoint A w k = entry A 0 k * w 0 + entry A 1 k * w 1 + entry A 2 k * w 2 := by
  have h : ContinuousLinearMap.adjoint A w k = inner ℝ (unitVector k) (ContinuousLinearMap.adjoint A w) := by
    simp [unitVector, EuclideanSpace.inner_single_left]
  rw [h, ContinuousLinearMap.adjoint_inner_right]
  simp [entry, PiLp.inner_apply, Fin.sum_univ_three]
  ring

end CrossIdentityInternal

open CrossIdentityInternal in
theorem crossIdentity : CrossIdentityStatement := by
  intro u w Du Dw
  ext i
  simp only [PiLp.add_apply, adjoint_coord]
  simp only [apply_coord]
  fin_cases i <;> simp [crossVec, curlOf, permSign, Fin.sum_univ_three, unitVector] <;> ring

end CellCert

end Breakdown
