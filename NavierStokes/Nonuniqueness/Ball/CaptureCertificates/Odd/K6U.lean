/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The factor columns of the odd K₆ certificate

The packed LDLᵀ check of the odd K₆ certificate needs a triangular factor `U`, a `1260 × 1260` table
of signed entries in slots of 109 bits. `oddK6U` reads it from a hexadecimal file embedded with
`include_str`: row `i` stores the columns from `i` on, and the others are zero. The factor is data
and proves nothing by itself: the 50 shards `K6Rows00` to `K6Rows49` check its rows against the
matrix, and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` joins them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `U` of the odd K₆ certificate (`Data/CaptureCertificates/odd-U.hex`). -/
def oddK6U : Binary64WordTree 1260 :=
  hex_lower_rows% 109 1260 (include_str "../../Data/CaptureCertificates/odd-U.hex")

end NavierStokes.Nonuniqueness.Ball
