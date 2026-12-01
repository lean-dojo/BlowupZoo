/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks

/-!
# The Gram rows `k` of the even K₆ certificate

The norm check of the 19 product columns `V` of the even K₆ certificate works on their Gram matrix
`Vᵀ V`, which is stored here. `evenK6GkLit` holds its rows as one natural number, computed during
elaboration by `computed_nat%` with entries in slots of 72 bits, and `evenK6GkRows` reads row `i`.
The literal is data only: the shards `K6GramKappaRows0` to `K6GramKappaRows2` prove that the rows
are this product, and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramKappaCheck`
runs the norm check on them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def evenK6GkLit : ℕ := computed_nat% (packSlots (72 * 19) 19 fun i ↦
  if h : i < 19 then packedMatMulRow 72
    (fun (i : Fin 19) (k : Fin 1257) ↦ signedSlot 106 k.val (evenK6V.getNat i.val))
    (fun (k : Fin 1257) (j : Fin 19) ↦ signedSlot 106 k.val (evenK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def evenK6GkRows (i : ℕ) : ℕ := slot (72 * 19) i evenK6GkLit

end NavierStokes.Nonuniqueness.Ball
