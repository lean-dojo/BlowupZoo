/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks

/-!
# The Gram rows `k` of the odd K₆ certificate

The norm check of the 25 product columns `V` of the odd K₆ certificate works on their Gram matrix
`Vᵀ V`, which is stored here. `oddK6GkLit` holds its rows as one natural number, computed during
elaboration by `computed_nat%` with entries in slots of 76 bits, and `oddK6GkRows` reads row `i`.
The literal is data only: the shards `K6GramKappaRows0` to `K6GramKappaRows2` prove that the rows
are this product, and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramKappaCheck`
runs the norm check on them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def oddK6GkLit : ℕ := computed_nat% (packSlots (76 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 76
    (fun (i : Fin 25) (k : Fin 1260) ↦ signedSlot 109 k.val (oddK6V.getNat i.val))
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 109 k.val (oddK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def oddK6GkRows (i : ℕ) : ℕ := slot (76 * 25) i oddK6GkLit

end NavierStokes.Nonuniqueness.Ball
