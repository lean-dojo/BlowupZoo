/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The small tables of the even K₆ certificate

Five small tables of the even K₆ certificate are read here from hexadecimal files embedded with
`include_str`. `evenK6T` holds the 19 low-rank weights, and `evenK6Lz`, `evenK6Dz`, `evenK6Lk` and
`evenK6Dk` hold the factors and the diagonals of the two dense norm checks, with signed entries in
slots of 316 bits. The tables are data and prove nothing by themselves.
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params` decodes them into integers.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Stored rows `t` of the even K₆ certificate. -/
def evenK6T : Binary64WordTree 1 :=
  hex_rows% 64 19 (include_str "../../Data/CaptureCertificates/even-t.hex")

/-- Stored rows `Lz` of the even K₆ certificate. -/
def evenK6Lz : Binary64WordTree 19 :=
  hex_rows% 316 19 (include_str "../../Data/CaptureCertificates/even-Lz.hex")

/-- Stored rows `dz` of the even K₆ certificate. -/
def evenK6Dz : Binary64WordTree 1 :=
  hex_rows% 316 19 (include_str "../../Data/CaptureCertificates/even-dz.hex")

/-- Stored rows `Lk` of the even K₆ certificate. -/
def evenK6Lk : Binary64WordTree 19 :=
  hex_rows% 316 19 (include_str "../../Data/CaptureCertificates/even-Lk.hex")

/-- Stored rows `dk` of the even K₆ certificate. -/
def evenK6Dk : Binary64WordTree 1 :=
  hex_rows% 316 19 (include_str "../../Data/CaptureCertificates/even-dk.hex")


end NavierStokes.Nonuniqueness.Ball
