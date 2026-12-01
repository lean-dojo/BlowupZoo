/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params

/-!
# The Gram matrix of the scaled eigenvectors C̃ of the odd certificate of (4.75)

## Motivation

The certificate of (4.75) needs a bound of the norm of the scaled eigenvectors `C̃`. Which Gram
matrix is tested?

## The idea

The `25 × 25` Gram matrix of the scaled eigenvectors `C̃` is computed exactly, in packed rows,
when this module is elaborated. The modules `K6GramZetaRows*` check the rows in the kernel.

## Main results

* `oddK6GzLit`, `oddK6GzRows` (definitions; one example).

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
def oddK6GzLit : ℕ := computed_nat% (packSlots (234 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 234
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddK6Cnum k j * 2 ^ oddCapP k) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def oddK6GzRows (i : ℕ) : ℕ := slot (234 * 25) i oddK6GzLit

end NavierStokes.Nonuniqueness.Exact.November
