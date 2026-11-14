/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The product columns of the even K₆ certificate
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `V` of the even K₆ certificate (`Data/CaptureCertificates/even-V.hex`). -/
def evenK6V : Binary64WordTree 19 :=
  hex_rows% 106 1257 (include_str "../../Data/CaptureCertificates/even-V.hex")

end NavierStokes.Nonuniqueness.Ball
