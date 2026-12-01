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
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables

/-!
# The data of the lower bound of the retained odd eigenvalues

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) says that the `25` retained
eigenvalues of the odd matrix problem are at least `0.45`. The test is a matrix inequality on the
span of the stored eigenvectors. Which integers does it use?

## The idea

With the scaled eigenvectors `C̃`, the products `Ṽ ≈ c C̃` of the centre and upper energy weights
`Dg`, the two Gram matrices `C̃ᵀ Ṽ` and `C̃ᵀ diag(Dg) C̃` are computed exactly, in packed rows,
when this module is elaborated. The factor of the dense check is stored as text.

## Main results

* `oddCountL`, `oddCountD`, `oddCountDg`, `oddCountG1Lit`, `oddCountG2Lit` and their readers
  (definitions; one example).

## Relations

`packedMatMulRow` (PDEAtlas); the texts are `Data/odd-cnt-L.hex`, `odd-cnt-d.hex`, written by
`Computation/Exact/ball-capture-count.py`; level 8's `oddCapEh`. The rows are checked in
`CountG1Rows*`, `CountG2Rows*`, the dense test in `CountCheck.lean`.

## What stays open

Nothing here: the rows are checked elsewhere. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The factor of the dense check (`Data/odd-cnt-L.hex`). -/
def oddCountL : Binary64WordTree 25 :=
  hex_rows% 344 25 (include_str "../Data/odd-cnt-L.hex")

/-- The diagonal of the dense check (`Data/odd-cnt-d.hex`). -/
def oddCountD : Binary64WordTree 1 :=
  hex_rows% 344 25 (include_str "../Data/odd-cnt-d.hex")

/-- Entry `(i, k)` of the factor, as a signed integer. -/
def oddCountLf (i k : Fin 25) : ℤ := signedSlot 344 k.val (oddCountL.getNat i.val)

/-- Entry `k` of the diagonal, as a natural number. -/
def oddCountDf (k : Fin 25) : ℕ := Int.toNat (signedSlot 344 k.val (oddCountD.getNat 0))

/-- The upper energy weights `29 (eh_k 2 ^ 20 + 195068458213)` on the grid `2 ^ (-66)`: at least
`29/64` times `σ_k² e_k`, by level 8's energy weights `eh`. -/
def oddCountDg (k : ℕ) : ℤ := ((29 * (oddCapEh k * 2 ^ 20 + 195068458213) : ℕ) : ℤ)

/-- The Gram rows of the scaled eigenvectors against the products, computed during
elaboration. -/
def oddCountG1Lit : ℕ := computed_nat% (packSlots (156 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 156
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 107 k.val (oddK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the first Gram rows. -/
def oddCountG1Rows (i : ℕ) : ℕ := slot (156 * 25) i oddCountG1Lit

/-- The Gram rows of the scaled eigenvectors with the upper energy weights, computed during
elaboration. -/
def oddCountG2Lit : ℕ := computed_nat% (packSlots (299 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 299
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦
      oddCountDg k * (oddK6Cnum k j * 2 ^ oddCapP k)) ⟨i, h⟩
  else 0)

/-- Row `i` of the second Gram rows. -/
def oddCountG2Rows (i : ℕ) : ℕ := slot (299 * 25) i oddCountG2Lit

end NavierStokes.Nonuniqueness.Exact.November
