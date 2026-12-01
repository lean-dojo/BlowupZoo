/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The products of the even certificate of (4.74)

## Motivation

Where are the approximate products of the certificate of (4.74) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43)?

## The idea

The products `V ≈ c̃ C̃` of the centre and the scaled eigenvectors were computed exactly and
rounded. They are stored as text and prove nothing; the product checks verify them.

## Main results

* `evenK6V` (a definition; one example).

## Relations

The text is `ExactCert/Capture/Data/even-V.hex`, written by
`Computation/Exact/ball-capture-k6.py`; the reader is SymLean's `hex_rows%`.

## What stays open

Nothing here: the rows are data. Written by `Computation/Exact/generate-ball-capture.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored rows `V` of the even certificate (`Data/even-V.hex`). -/
def evenK6V : Binary64WordTree 18 :=
  hex_rows% 104 1257 (include_str "../Data/even-V.hex")

end NavierStokes.Nonuniqueness.Exact.November
