/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramZetaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramZetaData

/-!
# Gram rows `8` to `16` of the odd K₆ certificate

One of the three shards of the same form, one range of rows per file. The check `oddK6GzRows_eq_1`
is a computation that the kernel runs (`cega`).
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` use it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd Gram rows `8 ≤ i < 17` within `Fin 25` equal their exact
packed matrix products, in slots of 234 bits. The zeta table uses columns
`Cnum * 2^p`; the kappa table uses decoded signed product columns. -/
theorem oddK6GzRows_eq_1 : ∀ i : Fin 25, 8 ≤ i.val → i.val < 17 →
    oddK6GzRows i.val = packedMatMulRow 234
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddK6Cnum k j * 2 ^ oddCapP k) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
