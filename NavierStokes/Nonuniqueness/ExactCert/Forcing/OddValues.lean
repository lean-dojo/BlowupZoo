/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Vectors
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Grid
public import NavierStokes.Nonuniqueness.Exact.Ball.NovemberSetting

/-!
# The retained odd eigenvalues of the November data as exact rationals

## Motivation

The fields `q_j = Q ψ̄_j / λ̄_j` of the odd family of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, pp. 43-44: (4.78), (4.81), (4.82), (4.87)) divide by the `25` retained odd
eigenvalues `λ̄_j` of `eig.mat`. Which rational numbers are these eigenvalues, and how far are
they from zero?

## The idea

As for the even eigenvalues. A stored eigenvalue is a binary64 number, an integer over a power
of two. The capture certificate has the `25` numerators on the grid `2⁻⁵⁴` in one literal, with
a kernel test that every word of the table is its slot and nothing was rounded. So
`λ̄_j = oddK6Lam j / 2⁵⁴` exactly, and a bound of the eigenvalues is a comparison of `25`
integers, which the kernel does. The stored values run from `42.887…` down to `0.478864…`, so
the bound with three decimals is `0.478`.

## Main results

All for one example, the odd eigenvalues of the November data.

* `oddEigenTable_eigenvalue_eq`: `λ̄_j = oddK6Lam j / 2 ^ 54`.
* `oddK6Lam_ge`: `2 ^ 54 · 478 ≤ 1000 · oddK6Lam j`, a kernel check of the `25` numerators.
* `zero_lt_oddK6Lam`: the numerators are positive.
* `oddEigenTable_eigenvalue_ge`: `λ̄_j ≥ 0.478`.

## Relations

`oddValLit`, `oddValLit_check` and `oddK6Lam` are those of the capture certificate
(`ExactCert/Capture/Odd/Vectors.lean`), `value_eq_of_storedRowCheck`
(`Exact/Ball/Capture/Grid.lean`) says what the test proves, and the eigenvalues are those of
`oddEigenTable` (`Exact/Ball/NovemberSetting.lean`). The twin for the even sector is
`ExactCert/Forcing/EvenValues.lean`.

As there, the capture certificate has two of the statements already: `oddEigenvalue_eq`
(`ExactCert/Capture/Odd/K6.lean`) is `oddEigenTable_eigenvalue_eq`, and `oddK6Lam_pos`
(`ExactCert/Capture/Odd/K6Checks.lean`) is `zero_lt_oddK6Lam`. They are stated again here,
under other names so that a module can import both, because those two modules import the
`LDLᵀ` factor of the certificate of (4.75), and a module that needs the eigenvalues only should
not have to build it.

`oddEigenTable_eigenvalue_ge` sharpens `oddEigenTable_eigenvalue_pos`
(`Exact/Ball/MatrixProblem.lean`) and `Data.Samples.oddValues_ge` (`Exact/Data/Samples.lean`),
which has `0.45` for the rational values of the table. The fields `qOdd j`
(`Exact/Candidates/FiniteRank.lean`) divide by these eigenvalues, and
`Exact/Forcing/OddQRule.lean` uses this module for their Gram matrix.

## What stays open

The two statements that the capture certificate also has should be stated once, in
`Vectors.lean`, at the next run of `Computation/Exact/generate-ball-capture.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- **The retained odd eigenvalues are their stored numerators over `2 ^ 54`.** For `j < 25`
the eigenvalue `λ̄_j` of `oddEigenTable` is the integer `oddK6Lam j` divided by `2 ^ 54`, with no
rounding: by the kernel test `oddValLit_check` the binary64 word of the table is slot `j` of the
literal `oddValLit`. This is `oddEigenvalue_eq` of the capture certificate
(`ExactCert/Capture/Odd/K6.lean`), stated again so that the modules of its `LDLᵀ` factor are
not imported. -/
theorem oddEigenTable_eigenvalue_eq (j : Fin 25) :
    oddEigenTable.eigenvalue j = (oddK6Lam j : ℝ) / 2 ^ 54 := by
  have hv := (value_eq_of_storedRowCheck (oddValLit_check 0) j.isLt).1
  have he : oddEigenTable.eigenvalue j =
      ((Data.value Data.BallEigenpairs.oddValues 0 j : ℚ) : ℝ) := rfl
  rw [he, hv, oddK6Lam]

/-- **A lower bound of the numerators, checked by the kernel.** Each of the `25` numerators
satisfies `2 ^ 54 · 478 ≤ 1000 · oddK6Lam j`, which says that the eigenvalue
`λ̄_j = oddK6Lam j / 2 ^ 54` is at least `478 / 1000`. -/
theorem oddK6Lam_ge : ∀ j : Fin 25, (2 ^ 54 : ℤ) * 478 ≤ oddK6Lam j * 1000 := by
  cega

/-- The numerators of the retained odd eigenvalues are positive. This is `oddK6Lam_pos` of the
capture certificate (`ExactCert/Capture/Odd/K6Checks.lean`), here from the bound `oddK6Lam_ge`
and without the modules of that certificate. -/
theorem zero_lt_oddK6Lam (j : Fin 25) : 0 < oddK6Lam j := by
  have h := oddK6Lam_ge j
  linarith

/-- **The retained odd eigenvalues are at least `0.478`.** For `j < 25`, `478 / 1000 ≤ λ̄_j`. So
the reciprocal of a product `λ̄_i λ̄_j` is at most `(1000 / 478)²`, which bounds how an error of
an entry of the Gram matrix of the fields `Q ψ̄_j` grows in the Gram matrix of the fields
`q_j = Q ψ̄_j / λ̄_j`. -/
theorem oddEigenTable_eigenvalue_ge (j : Fin 25) :
    (478 / 1000 : ℝ) ≤ oddEigenTable.eigenvalue j := by
  have h : (2 : ℝ) ^ 54 * 478 ≤ (oddK6Lam j : ℝ) * 1000 := by
    exact_mod_cast oddK6Lam_ge j
  rw [oddEigenTable_eigenvalue_eq j, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end NavierStokes.Nonuniqueness.Exact.November
