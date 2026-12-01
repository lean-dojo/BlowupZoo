/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The product columns of the even K₆ certificate

The 19 product columns `V` of the even K₆ certificate approximate the products of the center with
the coefficient columns, and they enter the fields `k6`, `eps3` and `eps4` of the capture
certificate. `evenK6V` reads them from a hexadecimal file embedded with `include_str`, as 19 rows of
1257 signed entries in slots of 106 bits. The table is data: the shards `K6VCheck0` to `K6VCheck2`
check it against the center, and 21 modules of this folder use it, among them
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Checks`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `V` of the even K₆ certificate (`Data/CaptureCertificates/even-V.hex`). -/
def evenK6V : Binary64WordTree 19 :=
  hex_rows% 106 1257 (include_str "../../Data/CaptureCertificates/even-V.hex")

end NavierStokes.Nonuniqueness.Ball
