/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S0H0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S0H1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S0H2
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S1H0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S1H1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S1H2
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S2H0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S2H1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S2H2
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S3H0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S3H1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S3H2
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S4H0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S4H1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S4H2
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S5H0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S5H1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Radial.S5H2

/-!
# The table of the radial combinations of the November compensation matrix

## Motivation

The tile program reads the radial combinations of the six entries of `Q` at a node as one
function `gNode k s`. Where are its values?

## The idea

The eighteen shards hold the rows of `256` nodes each. `gNode` reads the row of node `k` of the
entry `s` from its shard. This module has the two definitions only, so that the tiles depend on
the shards and not on the proofs about them.

## Main results

* `gShard`, `gNode` (definitions; one example, the November `Q`).

## Relations

The shards are `Radial/S0H0.lean` to `Radial/S5H2.lean`. `Radial.lean` proves that `gNode` is a
table of radial combinations of the November `Q`. Level 8's table for the March matrix is `gAt`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The shard literal of the entry `s` holding panels `8 h` to `8 h + 7`. -/
def gShard (s : Fin 6) (h : ℕ) : ℕ :=
  if s.val = 0 then (if h = 0 then gRowsS0H0 else if h = 1 then gRowsS0H1
    else gRowsS0H2) else
  if s.val = 1 then (if h = 0 then gRowsS1H0 else if h = 1 then gRowsS1H1
    else gRowsS1H2) else
  if s.val = 2 then (if h = 0 then gRowsS2H0 else if h = 1 then gRowsS2H1
    else gRowsS2H2) else
  if s.val = 3 then (if h = 0 then gRowsS3H0 else if h = 1 then gRowsS3H1
    else gRowsS3H2) else
  if s.val = 4 then (if h = 0 then gRowsS4H0 else if h = 1 then gRowsS4H1
    else gRowsS4H2) else
  (if h = 0 then gRowsS5H0 else if h = 1 then gRowsS5H1
    else gRowsS5H2)

/-- The row of the `150` radial combinations of the entry `s` of the November `Q` at node `k`. -/
def gNode (k : ℕ) (s : Fin 6) : ℕ :=
  slot (136 * 150) (32 * (k / 32 % 8) + k % 32) (gShard s (k / 32 / 8))

end NavierStokes.Nonuniqueness.Exact.November
