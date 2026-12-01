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
# Gram rows `0` to `7` of the odd K₆ certificate

One of the three shards of the same form, one range of rows per file. The check `oddK6GzRows_eq_0`
is a computation that the kernel runs (`cega`).
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` use it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd Gram rows `0 ≤ i < 8` within `Fin 25` equal their exact
packed matrix products, in slots of 234 bits. The zeta table uses columns
`Cnum * 2^p`; the kappa table uses decoded signed product columns. -/
theorem oddK6GzRows_eq_0 : ∀ i : Fin 25, 0 ≤ i.val → i.val < 8 →
    oddK6GzRows i.val = packedMatMulRow 234
      (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
      (fun (k : Fin 1260) (j : Fin 25) ↦ oddK6Cnum k j * 2 ^ oddCapP k) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
