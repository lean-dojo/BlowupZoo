/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The product columns of the odd K₆ certificate
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `V` of the odd K₆ certificate (`Data/CaptureCertificates/odd-V.hex`). -/
def oddK6V : Binary64WordTree 25 :=
  hex_rows% 109 1260 (include_str "../../Data/CaptureCertificates/odd-V.hex")

end NavierStokes.Nonuniqueness.Ball
