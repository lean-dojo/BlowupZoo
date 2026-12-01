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
# The Gram rows `z` of the even K₆ certificate

The norm check of the 19 scaled coefficient columns `C` of the even capture certificate works on
their Gram matrix `Cᵀ C`, which is stored here. `evenK6GzLit` holds its rows as one natural number,
computed during elaboration by `computed_nat%` with entries in slots of 246 bits, and `evenK6GzRows`
reads row `i`. The literal is data only: the shards `K6GramZetaRows0` to `K6GramZetaRows2` prove
that the rows are this product, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramZetaCheck` runs the norm check on
them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def evenK6GzLit : ℕ := computed_nat% (packSlots (246 * 19) 19 fun i ↦
  if h : i < 19 then packedMatMulRow 246
    (fun (i : Fin 19) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 19) ↦ evenK6Cnum k j * 2 ^ evenCapP k) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def evenK6GzRows (i : ℕ) : ℕ := slot (246 * 19) i evenK6GzLit

end NavierStokes.Nonuniqueness.Ball
