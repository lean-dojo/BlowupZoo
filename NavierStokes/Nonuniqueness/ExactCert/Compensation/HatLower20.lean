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
# The matrix `Q̂` on band 20: the lower tests at the nodes

## Motivation

What is the lower bound of the quadratic form of `Q̂` at the nodes of the grid of the radial
band 20 of the quarter square?

## The idea

The grid of the band has `256` radial and `2048` angular cells. On each of its
`257` lines the kernel computes the six entries at the `2049` angular nodes and
runs Sylvester's test for `C - τ I` with the threshold `τ = hatTau 20`.

## Main results

* `hatLower20` (one example, band 20 of `Q̂` of the November data): all tests pass.

## Relations

`Compensation.Setup.lineLower` (`Exact/Compensation/Programs.lean`); its meaning is
`Compensation.Evaluates.le_dotProduct_of_lineLower`.
`Instance.lean` collects the bands.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-compensation-bands.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Bands

open NavierStokes.Nonuniqueness.Exact.Compensation

set_option maxHeartbeats 15420000 in
-- The kernel work of the batches is charged to this declaration: 257 lines at up to
-- 1.9 s each (measured on band 31 of `Q̂`, with 4097 nodes on a line).
/-- The lower tests of `Q̂` pass on the lines of the grid of band 20. -/
theorem hatLower20 : ∀ i : Fin (256 + 1),
    (hatSetup (hatNθ 20)).lineLower (hatTau 20)
      (20 * (64 * 4) + i * (64 * 4 / hatN 20)) = true := by
  cega [fast, batch := 8]

end NavierStokes.Nonuniqueness.Exact.November.Bands
