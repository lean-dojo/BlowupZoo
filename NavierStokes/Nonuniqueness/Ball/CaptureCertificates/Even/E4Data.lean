/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The data of the even residual certificate

The even residual certificate weighs each of the 1257 modes by its energy, and its dense check needs
a factor and a diagonal. `evenE4TI`, `evenE4L4` and `evenE4D4` are the inverse energy weights, the
factor and the diagonal, read from hexadecimal files embedded with `include_str`, and `evenE4El`,
`evenE4Ei`, `evenE4Eh`, `evenE4Lf` and `evenE4Df` give the weights and the entries as integers.
Nothing is proved here. `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4Check` checks
the weights and the factor, and the four Gram tables of the certificate are computed from the
weights.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The inverse energy weights `ei_k ≥ 2 ^ 80 / el_k`. -/
def evenE4TI : Binary64WordTree 1 :=
  hex_rows% 43 1257 (include_str "../../Data/CaptureCertificates/even-e4-ei.hex")

/-- The factor of the dense check. -/
def evenE4L4 : Binary64WordTree 19 :=
  hex_rows% 1063 19 (include_str "../../Data/CaptureCertificates/even-e4-L.hex")

/-- The diagonal of the dense check. -/
def evenE4D4 : Binary64WordTree 1 :=
  hex_rows% 1063 19 (include_str "../../Data/CaptureCertificates/even-e4-d.hex")

/-- The lower energy weight `evenCapEl k`, as an integer. -/
def evenE4El (k : Fin 1257) : ℤ := (evenCapEl k : ℤ)
/-- Entry `k` of the inverse energy weights `evenE4TI`, as a signed integer. -/
def evenE4Ei (k : Fin 1257) : ℤ := signedSlot 43 k.val (evenE4TI.getNat 0)
/-- The energy weight `evenCapEh k`, as an integer. -/
def evenE4Eh (k : Fin 1257) : ℤ := (evenCapEh k : ℤ)
/-- Entry `(i, k)` of the factor `evenE4L4` of the dense check, as a signed integer. -/
def evenE4Lf (i k : Fin 19) : ℤ := signedSlot 1063 k.val (evenE4L4.getNat i.val)
/-- Entry `k` of the diagonal `evenE4D4` of the dense check, as a natural number. -/
def evenE4Df (k : Fin 19) : ℕ := Int.toNat (signedSlot 1063 k.val (evenE4D4.getNat 0))

end NavierStokes.Nonuniqueness.Ball
