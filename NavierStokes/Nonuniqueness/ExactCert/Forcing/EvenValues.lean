/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Vectors
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Grid
public import NavierStokes.Nonuniqueness.Exact.Ball.NovemberSetting

/-!
# The retained even eigenvalues of the November data as exact rationals

## Motivation

The fields `q_j = Q ψ̄_j / λ̄_j` of (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, Section
4.5.1, p. 43) divide by the `18` retained even eigenvalues `λ̄_j` of `eig.mat`. Which rational
numbers are these eigenvalues, and how far are they from zero?

## The idea

A stored eigenvalue is a binary64 number, so it is an integer over a power of two. The capture
certificate has the `18` numerators on the grid `2⁻⁵⁴` in one literal, with a kernel test that
every word of the table is its slot and nothing was rounded. So `λ̄_j = evenK6Lam j / 2⁵⁴`
exactly, and a bound of the eigenvalues is a comparison of `18` integers, which the kernel does.
The smallest stored value is `0.474490…`, so the bound with three decimals is `0.474`.

## Main results

All for one example, the even eigenvalues of the November data.

* `evenEigenTable_eigenvalue_eq`: `λ̄_j = evenK6Lam j / 2 ^ 54`.
* `evenK6Lam_ge`: `2 ^ 54 · 474 ≤ 1000 · evenK6Lam j`, a kernel check of the `18` numerators.
* `zero_lt_evenK6Lam`: the numerators are positive.
* `evenEigenTable_eigenvalue_ge`: `λ̄_j ≥ 0.474`.

## Relations

`evenValLit`, `evenValLit_check` and `evenK6Lam` are those of the capture certificate
(`ExactCert/Capture/Even/Vectors.lean`), `value_eq_of_storedRowCheck`
(`Exact/Ball/Capture/Grid.lean`) says what the test proves, and the eigenvalues are those of
`evenEigenTable` (`Exact/Ball/NovemberSetting.lean`).

The capture certificate has two of the statements already: `evenEigenvalue_eq`
(`ExactCert/Capture/Even/K6.lean`) is `evenEigenTable_eigenvalue_eq`, and `evenK6Lam_pos`
(`ExactCert/Capture/Even/K6Checks.lean`) is `zero_lt_evenK6Lam`. They are stated again here,
under other names so that a module can import both, because those two modules import the
`LDLᵀ` factor of the certificate of (4.74) (`K6Params.lean`), and a module that needs the
eigenvalues only should not have to build it.

`evenEigenTable_eigenvalue_ge` sharpens `Data.Samples.evenValues_ge`, which has `0.45` for the
rational values of the table. The fields `qEven j` (`Exact/Candidates/FiniteRank.lean`) divide
by these eigenvalues. `Exact/Forcing/EvenQEnclosure.lean` uses this module, for the Gram matrix
of the fields `qEven j`, whose entries are the entries of the Gram matrix of the fields
`Q ψ̄_j` over `λ̄_i λ̄_j`.

## What stays open

* The two statements that the capture certificate also has should be stated once. The place is
  `Vectors.lean`, which `Computation/Exact/generate-ball-capture.py` writes, at the next run of
  that generator.
* The `25` odd eigenvalues (`oddValLit_check`, `oddK6Lam`) have no such module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- **The retained even eigenvalues are their stored numerators over `2 ^ 54`.** For `j < 18`
the eigenvalue `λ̄_j` of `evenEigenTable` is the integer `evenK6Lam j` divided by `2 ^ 54`, with
no rounding: by the kernel test `evenValLit_check` the binary64 word of the table is slot `j` of
the literal `evenValLit`. This is `evenEigenvalue_eq` of the capture certificate
(`ExactCert/Capture/Even/K6.lean`), stated again so that the modules of its `LDLᵀ` factor are
not imported. -/
theorem evenEigenTable_eigenvalue_eq (j : Fin 18) :
    evenEigenTable.eigenvalue j = (evenK6Lam j : ℝ) / 2 ^ 54 := by
  have hv := (value_eq_of_storedRowCheck (evenValLit_check 0) j.isLt).1
  have he : evenEigenTable.eigenvalue j =
      ((Data.value Data.BallEigenpairs.evenValues 0 j : ℚ) : ℝ) := rfl
  rw [he, hv, evenK6Lam]

/-- **A lower bound of the numerators, checked by the kernel.** Each of the `18` numerators
satisfies `2 ^ 54 · 474 ≤ 1000 · evenK6Lam j`, which says that the eigenvalue
`λ̄_j = evenK6Lam j / 2 ^ 54` is at least `474 / 1000`. -/
theorem evenK6Lam_ge : ∀ j : Fin 18, (2 ^ 54 : ℤ) * 474 ≤ evenK6Lam j * 1000 := by
  cega

/-- The numerators of the retained even eigenvalues are positive. This is `evenK6Lam_pos` of the
capture certificate (`ExactCert/Capture/Even/K6Checks.lean`), here from the bound `evenK6Lam_ge`
and without the modules of that certificate. -/
theorem zero_lt_evenK6Lam (j : Fin 18) : 0 < evenK6Lam j := by
  have h := evenK6Lam_ge j
  linarith

/-- **The retained even eigenvalues are at least `0.474`.** For `j < 18`,
`474 / 1000 ≤ λ̄_j`. So the reciprocal of a product `λ̄_i λ̄_j` is at most `(1000 / 474)²`, which
bounds how an error of an entry of the Gram matrix of the fields `Q ψ̄_j` grows in the Gram
matrix of the fields `q_j = Q ψ̄_j / λ̄_j`. -/
theorem evenEigenTable_eigenvalue_ge (j : Fin 18) :
    (474 / 1000 : ℝ) ≤ evenEigenTable.eigenvalue j := by
  have h : (2 : ℝ) ^ 54 * 474 ≤ (evenK6Lam j : ℝ) * 1000 := by
    exact_mod_cast evenK6Lam_ge j
  rw [evenEigenTable_eigenvalue_eq j, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end NavierStokes.Nonuniqueness.Exact.November
