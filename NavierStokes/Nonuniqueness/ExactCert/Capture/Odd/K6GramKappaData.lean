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
# The Gram matrix of the products V of the odd certificate of (4.75)

## Motivation

The certificate of (4.75) needs a bound of the norm of the products `V`. Which Gram matrix is
tested?

## The idea

The `25 × 25` Gram matrix of the products `V` is computed exactly, in packed rows, when this
module is elaborated. The modules `K6GramKappaRows*` check the rows in the kernel.

## Main results

* `oddK6GkLit`, `oddK6GkRows` (definitions; one example).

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
def oddK6GkLit : ℕ := computed_nat% (packSlots (80 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 80
    (fun (i : Fin 25) (k : Fin 1260) ↦ signedSlot 107 k.val (oddK6V.getNat i.val))
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 107 k.val (oddK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def oddK6GkRows (i : ℕ) : ℕ := slot (80 * 25) i oddK6GkLit

end NavierStokes.Nonuniqueness.Exact.November
