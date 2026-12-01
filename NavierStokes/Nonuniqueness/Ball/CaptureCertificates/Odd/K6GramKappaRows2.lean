/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramKappaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramKappaData

/-!
# Gram rows `17` to `24` of the odd K₆ certificate

One of the three shards of the same form, one range of rows per file. The check `oddK6GkRows_eq_2`
is a computation that the kernel runs (`cega`). `oddK6_of_center` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd Gram rows `17 ≤ i < 25` within `Fin 25` equal their exact
packed matrix products, in slots of 76 bits. The zeta table uses columns
`Cnum * 2^p`; the kappa table uses decoded signed product columns. -/
theorem oddK6GkRows_eq_2 : ∀ i : Fin 25, 17 ≤ i.val → i.val < 25 →
    oddK6GkRows i.val = packedMatMulRow 76
      (fun (i : Fin 25) (k : Fin 1260) ↦ signedSlot 109 k.val (oddK6V.getNat i.val))
      (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 109 k.val (oddK6V.getNat j.val)) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
