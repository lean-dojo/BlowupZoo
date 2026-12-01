/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Setups
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Hints
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Compensation.Setups -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.Compensation.Hints -- shake: keep

/-!
# The second derivatives of `Q̂` on band 26: the tests of the sample lines

## Motivation

How large are the Frobenius norms of `∂tt Q̂` and `∂θθ Q̂` at the sample nodes of the
radial band 26 of the quarter square?

## The idea

On each of the `65` sample lines of the band the kernel computes the six entries of both
second derivatives at the `1025` angular sample nodes and compares the Frobenius norms,
with the error radii added, with the bounds `hatD0 26` and `hatD1 26`.

## Main results

* `hatSecond26` (one example, band 26 of `Q̂` of the November data): all tests pass.

## Relations

`Compensation.Setup.lineSecond` (`Exact/Compensation/Programs.lean`); its meaning is
`Compensation.Evaluates.frobenius_le_of_lineSecond`. `Instance.lean` collects the bands.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-compensation-bands.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Bands

open NavierStokes.Nonuniqueness.Exact.Compensation

set_option maxHeartbeats 3000000 in
-- The kernel work of the batches is charged to this declaration: 65 lines at about
-- 1.4 s each (measured on band 31).
/-- The tests of the second derivatives of `Q̂` pass on the sample lines of band 26. -/
theorem hatSecond26 : ∀ i : Fin 65,
    hat1025.lineSecond hatEta0 (hatD0 26) hatEta1 (hatD1 26) ((26 * 64 + i) * 4) =
      true := by
  cega [fast, batch := 8]

end NavierStokes.Nonuniqueness.Exact.November.Bands
