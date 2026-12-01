/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The data of the odd residual certificate

The odd residual certificate weighs each of the 1260 modes by its energy, and its dense check needs
a factor and a diagonal. `oddE4TI`, `oddE4L4` and `oddE4D4` are the inverse energy weights, the
factor and the diagonal, read from hexadecimal files embedded with `include_str`, and `oddE4El`,
`oddE4Ei`, `oddE4Eh`, `oddE4Lf` and `oddE4Df` give the weights and the entries as integers. Nothing
is proved here. `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4Check` checks the weights
and the factor, and the four Gram tables of the certificate are computed from the weights.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The inverse energy weights `ei_k ≥ 2 ^ 80 / el_k`. -/
def oddE4TI : Binary64WordTree 1 :=
  hex_rows% 43 1260 (include_str "../../Data/CaptureCertificates/odd-e4-ei.hex")

/-- The factor of the dense check. -/
def oddE4L4 : Binary64WordTree 25 :=
  hex_rows% 1061 25 (include_str "../../Data/CaptureCertificates/odd-e4-L.hex")

/-- The diagonal of the dense check. -/
def oddE4D4 : Binary64WordTree 1 :=
  hex_rows% 1061 25 (include_str "../../Data/CaptureCertificates/odd-e4-d.hex")

/-- The lower energy weight `oddCapEl k`, as an integer. -/
def oddE4El (k : Fin 1260) : ℤ := (oddCapEl k : ℤ)
/-- Entry `k` of the inverse energy weights `oddE4TI`, as a signed integer. -/
def oddE4Ei (k : Fin 1260) : ℤ := signedSlot 43 k.val (oddE4TI.getNat 0)
/-- The energy weight `oddCapEh k`, as an integer. -/
def oddE4Eh (k : Fin 1260) : ℤ := (oddCapEh k : ℤ)
/-- Entry `(i, k)` of the factor `oddE4L4` of the dense check, as a signed integer. -/
def oddE4Lf (i k : Fin 25) : ℤ := signedSlot 1061 k.val (oddE4L4.getNat i.val)
/-- Entry `k` of the diagonal `oddE4D4` of the dense check, as a natural number. -/
def oddE4Df (k : Fin 25) : ℕ := Int.toNat (signedSlot 1061 k.val (oddE4D4.getNat 0))

end NavierStokes.Nonuniqueness.Ball
