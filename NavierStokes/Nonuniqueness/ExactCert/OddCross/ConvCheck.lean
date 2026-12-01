/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.ConvCols
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowPrograms
public import CAS.Numerics.Tactic

/-!
# The test of the conversion columns of the cross family

## Motivation

The rows of a stored odd field at a node of the ball, which the cross matrix `X` of Hou, Wang and
Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46) needs, are computed with the stored
conversion columns `crossConvCol`. Are these columns the conversion numbers of the odd layout?

## The idea

The kernel runs the integer test `ballConvCheck` on the three literals and the stored exact
numerators: `67500` comparisons of natural numbers of about `670` bits.

## Main results

One example.

* `crossConvCol_check`: the columns pass the test on the grid `2^-60`.

## Relations

`ballConvCheck` is of `Exact/OddFields/BallRowPrograms.lean`, its meaning `BallConvRows.of_check`
of `Exact/OddFields/BallConvRows.lean`; the exact numerators are `oddConvRows` with
`oddTables_sound` (`ExactCert/EigenResidual/OddSound.lean`). `November.crossConvRows`
(`Exact/OddFields/BallCrossNode.lean`) is the statement that the node theorem uses.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.OddFields
open NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- **The stored conversion columns pass the integer test** against the exact numerators of the
odd conversion over `2^600`: every integer of the columns is within one unit of `2^60` times its
conversion number, every column has `150` slots, and the absolute values of a column add up to at
most `2^70 + 150`. -/
theorem crossConvCol_check : ballConvCheck 60 oddConvRows 840 crossConvCol = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
