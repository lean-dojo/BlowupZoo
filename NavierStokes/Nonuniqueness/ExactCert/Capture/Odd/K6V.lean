/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The products of the odd certificate of (4.75)

## Motivation

Where are the approximate products of the certificate of (4.75) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43)?

## The idea

The products `V ≈ c̃ C̃` of the centre and the scaled eigenvectors were computed exactly and
rounded. They are stored as text and prove nothing; the product checks verify them.

## Main results

* `oddK6V` (a definition; one example).

## Relations

The text is `ExactCert/Capture/Data/odd-V.hex`, written by `Computation/Exact/ball-capture-k6.py`;
the reader is SymLean's `hex_rows%`.

## What stays open

Nothing here: the rows are data. Written by `Computation/Exact/generate-ball-capture.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored rows `V` of the odd certificate (`Data/odd-V.hex`). -/
def oddK6V : Binary64WordTree 25 :=
  hex_rows% 107 1260 (include_str "../Data/odd-V.hex")

end NavierStokes.Nonuniqueness.Exact.November
