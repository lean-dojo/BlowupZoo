/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params

/-!
# The Gram matrix of the scaled eigenvectors C̃ of the even certificate of (4.74)

## Motivation

The certificate of (4.74) needs a bound of the norm of the scaled eigenvectors `C̃`. Which Gram
matrix is tested?

## The idea

The `18 × 18` Gram matrix of the scaled eigenvectors `C̃` is computed exactly, in packed rows,
when this module is elaborated. The modules `K6GramZetaRows*` check the rows in the kernel.

## Main results

* `evenK6GzLit`, `evenK6GzRows` (definitions; one example).

## Relations

`packedMatMulRow` (PDEAtlas, `CaptureCertificateChecks.lean`).

## What stays open

Nothing here: the rows are checked in `K6Gram*Rows*`. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The Gram rows, computed during elaboration. -/
def evenK6GzLit : ℕ := computed_nat% (packSlots (244 * 18) 18 fun i ↦
  if h : i < 18 then packedMatMulRow 244
    (fun (i : Fin 18) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 18) ↦ evenK6Cnum k j * 2 ^ evenCapP k) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def evenK6GzRows (i : ℕ) : ℕ := slot (244 * 18) i evenK6GzLit

end NavierStokes.Nonuniqueness.Exact.November
