/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramKappaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramKappaData

/-!
# Gram rows `13` to `18` of the even K₆ certificate

One of the three shards of the same form, one range of rows per file. The check `evenK6GkRows_eq_2`
is a computation that the kernel runs (`cega`). `evenK6_of_center` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even Gram rows `13 ≤ i < 19` within `Fin 19` equal their exact
packed matrix products, in slots of 72 bits. The zeta table uses columns
`Cnum * 2^p`; the kappa table uses decoded signed product columns. -/
theorem evenK6GkRows_eq_2 : ∀ i : Fin 19, 13 ≤ i.val → i.val < 19 →
    evenK6GkRows i.val = packedMatMulRow 72
      (fun (i : Fin 19) (k : Fin 1257) ↦ signedSlot 106 k.val (evenK6V.getNat i.val))
      (fun (k : Fin 1257) (j : Fin 19) ↦ signedSlot 106 k.val (evenK6V.getNat j.val)) i := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
