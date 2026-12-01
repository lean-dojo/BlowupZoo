/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The factor of the odd certificate of (4.75)

## Motivation

Where are the rows of the approximate factor of the certificate of (4.75) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43)?

## The idea

The factor `U` of an approximate `LDLᵀ` decomposition was computed in floating point and rounded.
It is stored as text and proves nothing; the row checks verify it.

## Main results

* `oddK6U` (a definition; one example).

## Relations

The text is `ExactCert/Capture/Data/odd-U.hex`, written by `Computation/Exact/ball-capture-k6.py`;
the reader is SymLean's `hex_lower_rows%`.

## What stays open

Nothing here: the rows are data. Written by `Computation/Exact/generate-ball-capture.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored rows `U` of the odd certificate (`Data/odd-U.hex`). -/
def oddK6U : Binary64WordTree 1260 :=
  hex_lower_rows% 107 1260 (include_str "../Data/odd-U.hex")

end NavierStokes.Nonuniqueness.Exact.November
