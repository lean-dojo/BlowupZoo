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
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables

/-!
# The data of the lower bound of the retained even eigenvalues

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) says that the `18` retained
eigenvalues of the even matrix problem are at least `0.45`. The test is a matrix inequality on the
span of the stored eigenvectors. Which integers does it use?

## The idea

With the scaled eigenvectors `C̃`, the products `Ṽ ≈ c C̃` of the centre and upper energy weights
`Dg`, the two Gram matrices `C̃ᵀ Ṽ` and `C̃ᵀ diag(Dg) C̃` are computed exactly, in packed rows,
when this module is elaborated. The factor of the dense check is stored as text.

## Main results

* `evenCountL`, `evenCountD`, `evenCountDg`, `evenCountG1Lit`, `evenCountG2Lit` and their readers
  (definitions; one example).

## Relations

`packedMatMulRow` (PDEAtlas); the texts are `Data/even-cnt-L.hex`, `even-cnt-d.hex`, written by
`Computation/Exact/ball-capture-count.py`; level 8's `evenCapEh`. The rows are checked in
`CountG1Rows*`, `CountG2Rows*`, the dense test in `CountCheck.lean`.

## What stays open

Nothing here: the rows are checked elsewhere. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The factor of the dense check (`Data/even-cnt-L.hex`). -/
def evenCountL : Binary64WordTree 18 :=
  hex_rows% 346 18 (include_str "../Data/even-cnt-L.hex")

/-- The diagonal of the dense check (`Data/even-cnt-d.hex`). -/
def evenCountD : Binary64WordTree 1 :=
  hex_rows% 346 18 (include_str "../Data/even-cnt-d.hex")

/-- Entry `(i, k)` of the factor, as a signed integer. -/
def evenCountLf (i k : Fin 18) : ℤ := signedSlot 346 k.val (evenCountL.getNat i.val)

/-- Entry `k` of the diagonal, as a natural number. -/
def evenCountDf (k : Fin 18) : ℕ := Int.toNat (signedSlot 346 k.val (evenCountD.getNat 0))

/-- The upper energy weights `29 (eh_k 2 ^ 20 + 1969372928455)` on the grid `2 ^ (-66)`: at least
`29/64` times `σ_k² e_k`, by level 8's energy weights `eh`. -/
def evenCountDg (k : ℕ) : ℤ := ((29 * (evenCapEh k * 2 ^ 20 + 1969372928455) : ℕ) : ℤ)

/-- The Gram rows of the scaled eigenvectors against the products, computed during
elaboration. -/
def evenCountG1Lit : ℕ := computed_nat% (packSlots (159 * 18) 18 fun i ↦
  if h : i < 18 then packedMatMulRow 159
    (fun (i : Fin 18) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 18) ↦ signedSlot 104 k.val (evenK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the first Gram rows. -/
def evenCountG1Rows (i : ℕ) : ℕ := slot (159 * 18) i evenCountG1Lit

/-- The Gram rows of the scaled eigenvectors with the upper energy weights, computed during
elaboration. -/
def evenCountG2Lit : ℕ := computed_nat% (packSlots (309 * 18) 18 fun i ↦
  if h : i < 18 then packedMatMulRow 309
    (fun (i : Fin 18) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 18) ↦
      evenCountDg k * (evenK6Cnum k j * 2 ^ evenCapP k)) ⟨i, h⟩
  else 0)

/-- Row `i` of the second Gram rows. -/
def evenCountG2Rows (i : ℕ) : ℕ := slot (309 * 18) i evenCountG2Lit

end NavierStokes.Nonuniqueness.Exact.November
