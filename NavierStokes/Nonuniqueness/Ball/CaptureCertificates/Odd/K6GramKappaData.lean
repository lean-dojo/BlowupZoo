/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
