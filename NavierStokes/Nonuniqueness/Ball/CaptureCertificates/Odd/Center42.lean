/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.CenterDefs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.CenterDefs

/-!
# The odd center against the certified entries, row groups `84` to `94`

One of the 43 shards of the same form, one range of row groups per file. The check `oddCapCenter_42`
is a computation that the kernel runs (`cega`). `oddCapCenter_all` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.CenterAll` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- For the odd capture center, row groups `84 ≤ gA < 95` (mode indices
`1236 ≤ a < 1260`) are checked against all `95` column groups. With `c_ab` the signed
`109`-bit center entry and `E_ab` the decoded `64`-bit tile entry, the integer bound is
`|m_a m_b E_ab + [a = b] dg_b * 2^149 - c_ab * 2^149| ≤ 2^148`,
where `m` and `dg` are read from `oddCapMTab` and `oddCapDgTab`.
The center matrix uses the entries `c_ab / 2^40`; `g` is relative to group `84`. -/
theorem oddCapCenter_42 : ∀ g : Fin 11, ∀ gB : Fin 95,
    oddCapBlock (84 + g.val) gB = true := by
  cega [fast, batch := 95]

end NavierStokes.Nonuniqueness.Ball
