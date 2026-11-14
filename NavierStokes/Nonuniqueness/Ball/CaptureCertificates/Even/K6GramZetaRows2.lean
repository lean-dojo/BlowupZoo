/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramZetaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramZetaData

/-!
# Gram rows `13` to `18` of the even K₆ certificate
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even Gram rows `13 ≤ i < 19` within `Fin 19` equal their exact
packed matrix products, in slots of 246 bits. The zeta table uses columns
`Cnum * 2^p`; the kappa table uses decoded signed product columns. -/
theorem evenK6GzRows_eq_2 : ∀ i : Fin 19, 13 ≤ i.val → i.val < 19 →
    evenK6GzRows i.val = packedMatMulRow 246
      (fun (i : Fin 19) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
      (fun (k : Fin 1257) (j : Fin 19) ↦ evenK6Cnum k j * 2 ^ evenCapP k) i := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
