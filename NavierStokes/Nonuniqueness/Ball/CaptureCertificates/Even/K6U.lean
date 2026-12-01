/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The factor columns of the even K₆ certificate

The packed LDLᵀ check of the even K₆ certificate needs a triangular factor `U`, a `1257 × 1257`
table of signed entries in slots of 106 bits. `evenK6U` reads it from a hexadecimal file embedded
with `include_str`: row `i` stores the columns from `i` on, and the others are zero. The factor is
data and proves nothing by itself: the 50 shards `K6Rows00` to `K6Rows49` check its rows against the
matrix, and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6` joins them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `U` of the even K₆ certificate (`Data/CaptureCertificates/even-U.hex`). -/
def evenK6U : Binary64WordTree 1257 :=
  hex_lower_rows% 106 1257 (include_str "../../Data/CaptureCertificates/even-U.hex")

end NavierStokes.Nonuniqueness.Ball
