/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The factor columns of the even K₆ certificate
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `U` of the even K₆ certificate (`Data/CaptureCertificates/even-U.hex`). -/
def evenK6U : Binary64WordTree 1257 :=
  hex_lower_rows% 106 1257 (include_str "../../Data/CaptureCertificates/even-U.hex")

end NavierStokes.Nonuniqueness.Ball
