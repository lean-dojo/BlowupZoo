/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The small tables of the odd certificate of (4.75)

## Motivation

Where are the weights of the low-rank term and the factors of the two norm checks of the
certificate of (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)?

## The idea

They are stored as text and prove nothing; the checks of `K6Checks.lean` and of the two Gram
modules verify them.

## Main results

* `oddK6T`, `oddK6Lz`, `oddK6Dz`, `oddK6Lk`, `oddK6Dk` (definitions; one example).

## Relations

The texts are `ExactCert/Capture/Data/odd-t.hex`, `-Lz.hex`, `-dz.hex`, `-Lk.hex`, `-dk.hex`,
written by `Computation/Exact/ball-capture-k6.py`.

## What stays open

Nothing here: the rows are data. Written by `Computation/Exact/generate-ball-capture.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored rows `t` of the odd certificate. -/
def oddK6T : Binary64WordTree 1 :=
  hex_rows% 64 25 (include_str "../Data/odd-t.hex")

/-- The stored rows `Lz` of the odd certificate. -/
def oddK6Lz : Binary64WordTree 25 :=
  hex_rows% 237 25 (include_str "../Data/odd-Lz.hex")

/-- The stored rows `dz` of the odd certificate. -/
def oddK6Dz : Binary64WordTree 1 :=
  hex_rows% 237 25 (include_str "../Data/odd-dz.hex")

/-- The stored rows `Lk` of the odd certificate. -/
def oddK6Lk : Binary64WordTree 25 :=
  hex_rows% 237 25 (include_str "../Data/odd-Lk.hex")

/-- The stored rows `dk` of the odd certificate. -/
def oddK6Dk : Binary64WordTree 1 :=
  hex_rows% 237 25 (include_str "../Data/odd-dk.hex")

end NavierStokes.Nonuniqueness.Exact.November
