/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.CenterDefs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.CenterDefs

/-!
# The even center against the certified entries, row groups `75` to `78`

One of the 44 shards of the same form, one range of row groups per file. The check
`evenCapCenter_41` is a computation that the kernel runs (`cega`). `evenCapCenter_all` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.CenterAll` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- For the even capture center, row groups `75 ≤ gA < 79` (mode indices
`1167 ≤ a < 1201`) are checked against all `96` column groups. With `c_ab` the signed
`106`-bit center entry and `E_ab` the decoded `64`-bit tile entry, the integer bound is
`|m_a m_b E_ab + [a = b] dg_b * 2^147 - c_ab * 2^147| ≤ 2^146`,
where `m` and `dg` are read from `evenCapMTab` and `evenCapDgTab`.
The center matrix uses the entries `c_ab / 2^40`; `g` is relative to group `75`. -/
theorem evenCapCenter_41 : ∀ g : Fin 4, ∀ gB : Fin 96,
    evenCapBlock (75 + g.val) gB = true := by
  cega [fast, batch := 96]

end NavierStokes.Nonuniqueness.Ball
