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
# The Gram rows `z` of the odd K₆ certificate

The norm check of the 25 scaled coefficient columns `C` of the odd capture certificate works on
their Gram matrix `Cᵀ C`, which is stored here. `oddK6GzLit` holds its rows as one natural number,
computed during elaboration by `computed_nat%` with entries in slots of 234 bits, and `oddK6GzRows`
reads row `i`. The literal is data only: the shards `K6GramZetaRows0` to `K6GramZetaRows2` prove
that the rows are this product, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramZetaCheck` runs the norm check on
them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def oddK6GzLit : ℕ := computed_nat% (packSlots (234 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 234
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddK6Cnum k j * 2 ^ oddCapP k) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def oddK6GzRows (i : ℕ) : ℕ := slot (234 * 25) i oddK6GzLit

end NavierStokes.Nonuniqueness.Ball
