/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The small tables of the odd K₆ certificate
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `t` of the odd K₆ certificate. -/
def oddK6T : Binary64WordTree 1 :=
  hex_rows% 64 25 (include_str "../../Data/CaptureCertificates/odd-t.hex")

/-- Stored rows `Lz` of the odd K₆ certificate. -/
def oddK6Lz : Binary64WordTree 25 :=
  hex_rows% 320 25 (include_str "../../Data/CaptureCertificates/odd-Lz.hex")

/-- Stored rows `dz` of the odd K₆ certificate. -/
def oddK6Dz : Binary64WordTree 1 :=
  hex_rows% 320 25 (include_str "../../Data/CaptureCertificates/odd-dz.hex")

/-- Stored rows `Lk` of the odd K₆ certificate. -/
def oddK6Lk : Binary64WordTree 25 :=
  hex_rows% 320 25 (include_str "../../Data/CaptureCertificates/odd-Lk.hex")

/-- Stored rows `dk` of the odd K₆ certificate. -/
def oddK6Dk : Binary64WordTree 1 :=
  hex_rows% 320 25 (include_str "../../Data/CaptureCertificates/odd-dk.hex")


end NavierStokes.Nonuniqueness.Ball
