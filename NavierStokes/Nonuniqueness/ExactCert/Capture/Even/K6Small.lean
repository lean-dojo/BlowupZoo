/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The small tables of the even certificate of (4.74)

## Motivation

Where are the weights of the low-rank term and the factors of the two norm checks of the
certificate of (4.74) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)?

## The idea

They are stored as text and prove nothing; the checks of `K6Checks.lean` and of the two Gram
modules verify them.

## Main results

* `evenK6T`, `evenK6Lz`, `evenK6Dz`, `evenK6Lk`, `evenK6Dk` (definitions; one example).

## Relations

The texts are `ExactCert/Capture/Data/even-t.hex`, `-Lz.hex`, `-dz.hex`, `-Lk.hex`, `-dk.hex`,
written by `Computation/Exact/ball-capture-k6.py`.

## What stays open

Nothing here: the rows are data. Written by `Computation/Exact/generate-ball-capture.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored rows `t` of the even certificate. -/
def evenK6T : Binary64WordTree 1 :=
  hex_rows% 64 18 (include_str "../Data/even-t.hex")

/-- The stored rows `Lz` of the even certificate. -/
def evenK6Lz : Binary64WordTree 18 :=
  hex_rows% 242 18 (include_str "../Data/even-Lz.hex")

/-- The stored rows `dz` of the even certificate. -/
def evenK6Dz : Binary64WordTree 1 :=
  hex_rows% 242 18 (include_str "../Data/even-dz.hex")

/-- The stored rows `Lk` of the even certificate. -/
def evenK6Lk : Binary64WordTree 18 :=
  hex_rows% 242 18 (include_str "../Data/even-Lk.hex")

/-- The stored rows `dk` of the even certificate. -/
def evenK6Dk : Binary64WordTree 1 :=
  hex_rows% 242 18 (include_str "../Data/even-dk.hex")

end NavierStokes.Nonuniqueness.Exact.November
