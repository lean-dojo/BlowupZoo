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
# The Gram matrix of the products V of the even certificate of (4.74)

## Motivation

The certificate of (4.74) needs a bound of the norm of the products `V`. Which Gram matrix is
tested?

## The idea

The `18 × 18` Gram matrix of the products `V` is computed exactly, in packed rows, when this
module is elaborated. The modules `K6GramKappaRows*` check the rows in the kernel.

## Main results

* `evenK6GkLit`, `evenK6GkRows` (definitions; one example).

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
def evenK6GkLit : ℕ := computed_nat% (packSlots (76 * 18) 18 fun i ↦
  if h : i < 18 then packedMatMulRow 76
    (fun (i : Fin 18) (k : Fin 1257) ↦ signedSlot 104 k.val (evenK6V.getNat i.val))
    (fun (k : Fin 1257) (j : Fin 18) ↦ signedSlot 104 k.val (evenK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def evenK6GkRows (i : ℕ) : ℕ := slot (76 * 18) i evenK6GkLit

end NavierStokes.Nonuniqueness.Exact.November
