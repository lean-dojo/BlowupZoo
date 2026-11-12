/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The factor columns of the odd K₆ certificate
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `U` of the odd K₆ certificate (`Data/CaptureCertificates/odd-U.hex`). -/
def oddK6U : Binary64WordTree 1260 :=
  hex_lower_rows% 109 1260 (include_str "../../Data/CaptureCertificates/odd-U.hex")

end NavierStokes.Nonuniqueness.Ball
