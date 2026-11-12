/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
