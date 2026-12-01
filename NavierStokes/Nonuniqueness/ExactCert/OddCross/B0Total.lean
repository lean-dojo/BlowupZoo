/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel0
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel1
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel2
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel3
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel4
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel5
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel6
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel7
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel8
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel9
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel10
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel11
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel12
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel13
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel14
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel15
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel16
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel17
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel18
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel19
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel20
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel21
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel22
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel23
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel24
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel25
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel26
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel27
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel28
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel29
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel30
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel31
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel32
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel33
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel34
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel35
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel36
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel37
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel38
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel39
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel2
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel3
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel4
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel5
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel6
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel7
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel8
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel9
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel10
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel11
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel12
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel13
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel14
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel15
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel16
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel17
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel18
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel19
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel20
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel21
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel22
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel23
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel24
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel25
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel26
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel27
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel28
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel29
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel30
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel31
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel32
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel33
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel34
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel35
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel36
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel37
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel38
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Panel39

/-!
# The kernel of the cross pairs of the block `0` over the rule

## Motivation

The pairings of the fields `Q ψ̄_i` with the stored fields `0` to `4`, behind the cross matrix `X`
of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46): have all nodes of the
radial rule passed their guards and table tests, and what is the weighted sum of their pair rows?

## The idea

The `40` panels are collected: the flags and table tests of their nodes, and the sum of their
literals, added by compiled code and checked by the kernel against the literals of the panels.

## Main results

* `oddCrossFlagsB0`, `oddCrossAbsB0` (one example): at all `1280` nodes.
* `oddCrossTotalLitB0`, `oddCrossTotalB0` (one example): the literal is the sum of the `40` panel
  sums `oddCrossPanelSum 0 p` plus the bias.

## Relations

The panels are `B0Panel0.lean` to `B0Panel39.lean`. `Total.lean` collects the five blocks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- For all `p < 40` and `i < 32` the output of `oddCrossOut 0` has `1` in its flag slot `930`. -/
theorem oddCrossFlagsB0 :
    ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 0 p i) = 1 := by
  intro p hp
  interval_cases p
  exacts [oddCrossFlagsB0P0, oddCrossFlagsB0P1, oddCrossFlagsB0P2, oddCrossFlagsB0P3,
    oddCrossFlagsB0P4, oddCrossFlagsB0P5, oddCrossFlagsB0P6, oddCrossFlagsB0P7,
    oddCrossFlagsB0P8, oddCrossFlagsB0P9, oddCrossFlagsB0P10, oddCrossFlagsB0P11,
    oddCrossFlagsB0P12, oddCrossFlagsB0P13, oddCrossFlagsB0P14, oddCrossFlagsB0P15,
    oddCrossFlagsB0P16, oddCrossFlagsB0P17, oddCrossFlagsB0P18, oddCrossFlagsB0P19,
    oddCrossFlagsB0P20, oddCrossFlagsB0P21, oddCrossFlagsB0P22, oddCrossFlagsB0P23,
    oddCrossFlagsB0P24, oddCrossFlagsB0P25, oddCrossFlagsB0P26, oddCrossFlagsB0P27,
    oddCrossFlagsB0P28, oddCrossFlagsB0P29, oddCrossFlagsB0P30, oddCrossFlagsB0P31,
    oddCrossFlagsB0P32, oddCrossFlagsB0P33, oddCrossFlagsB0P34, oddCrossFlagsB0P35,
    oddCrossFlagsB0P36, oddCrossFlagsB0P37, oddCrossFlagsB0P38, oddCrossFlagsB0P39]

/-- For all `p < 40` and `i < 32` the table test of the block `0` passes. -/
theorem oddCrossAbsB0 : ∀ p < 40, ∀ i < 32, oddCrossAbsOk 0 p i = true := by
  intro p hp
  interval_cases p
  exacts [oddCrossAbsB0P0, oddCrossAbsB0P1, oddCrossAbsB0P2, oddCrossAbsB0P3,
    oddCrossAbsB0P4, oddCrossAbsB0P5, oddCrossAbsB0P6, oddCrossAbsB0P7,
    oddCrossAbsB0P8, oddCrossAbsB0P9, oddCrossAbsB0P10, oddCrossAbsB0P11,
    oddCrossAbsB0P12, oddCrossAbsB0P13, oddCrossAbsB0P14, oddCrossAbsB0P15,
    oddCrossAbsB0P16, oddCrossAbsB0P17, oddCrossAbsB0P18, oddCrossAbsB0P19,
    oddCrossAbsB0P20, oddCrossAbsB0P21, oddCrossAbsB0P22, oddCrossAbsB0P23,
    oddCrossAbsB0P24, oddCrossAbsB0P25, oddCrossAbsB0P26, oddCrossAbsB0P27,
    oddCrossAbsB0P28, oddCrossAbsB0P29, oddCrossAbsB0P30, oddCrossAbsB0P31,
    oddCrossAbsB0P32, oddCrossAbsB0P33, oddCrossAbsB0P34, oddCrossAbsB0P35,
    oddCrossAbsB0P36, oddCrossAbsB0P37, oddCrossAbsB0P38, oddCrossAbsB0P39]

/-- The pair rows of all nodes of the block `0` with the node weights, plus the bias. -/
def oddCrossTotalLitB0 : ℕ :=
  computed_nat% (Int.toNat (
      ((oddCrossPanelLitB0P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P39 : ℤ) - zBias 256 930) +
      zBias 256 930))

/-- The stored total of the block `0` is the sum of the `40` weighted panel sums plus
`zBias 256 930`. The pair slots have width `256`; the node weights have the scale `2 ^ 64`. -/
theorem oddCrossTotalB0 :
    (oddCrossTotalLitB0 : ℤ) = ∑ p ∈ range 40, oddCrossPanelSum 0 p + zBias 256 930 := by
  have hlit : (oddCrossTotalLitB0 : ℤ) =
      ((oddCrossPanelLitB0P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB0P39 : ℤ) - zBias 256 930) +
      zBias 256 930 := by
    have key : decide ((oddCrossTotalLitB0 : ℤ) =
          ((oddCrossPanelLitB0P0 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P1 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P2 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P3 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P4 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P5 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P6 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P7 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P8 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P9 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P10 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P11 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P12 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P13 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P14 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P15 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P16 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P17 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P18 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P19 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P20 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P21 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P22 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P23 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P24 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P25 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P26 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P27 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P28 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P29 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P30 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P31 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P32 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P33 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P34 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P35 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P36 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P37 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P38 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB0P39 : ℤ) - zBias 256 930) +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  have h0 := oddCrossPanelB0P0
  have h1 := oddCrossPanelB0P1
  have h2 := oddCrossPanelB0P2
  have h3 := oddCrossPanelB0P3
  have h4 := oddCrossPanelB0P4
  have h5 := oddCrossPanelB0P5
  have h6 := oddCrossPanelB0P6
  have h7 := oddCrossPanelB0P7
  have h8 := oddCrossPanelB0P8
  have h9 := oddCrossPanelB0P9
  have h10 := oddCrossPanelB0P10
  have h11 := oddCrossPanelB0P11
  have h12 := oddCrossPanelB0P12
  have h13 := oddCrossPanelB0P13
  have h14 := oddCrossPanelB0P14
  have h15 := oddCrossPanelB0P15
  have h16 := oddCrossPanelB0P16
  have h17 := oddCrossPanelB0P17
  have h18 := oddCrossPanelB0P18
  have h19 := oddCrossPanelB0P19
  have h20 := oddCrossPanelB0P20
  have h21 := oddCrossPanelB0P21
  have h22 := oddCrossPanelB0P22
  have h23 := oddCrossPanelB0P23
  have h24 := oddCrossPanelB0P24
  have h25 := oddCrossPanelB0P25
  have h26 := oddCrossPanelB0P26
  have h27 := oddCrossPanelB0P27
  have h28 := oddCrossPanelB0P28
  have h29 := oddCrossPanelB0P29
  have h30 := oddCrossPanelB0P30
  have h31 := oddCrossPanelB0P31
  have h32 := oddCrossPanelB0P32
  have h33 := oddCrossPanelB0P33
  have h34 := oddCrossPanelB0P34
  have h35 := oddCrossPanelB0P35
  have h36 := oddCrossPanelB0P36
  have h37 := oddCrossPanelB0P37
  have h38 := oddCrossPanelB0P38
  have h39 := oddCrossPanelB0P39
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    h10 + h11 + h12 + h13 + h14 + h15 + h16 + h17 + h18 + h19 +
    h20 + h21 + h22 + h23 + h24 + h25 + h26 + h27 + h28 + h29 +
    h30 + h31 + h32 + h33 + h34 + h35 + h36 + h37 + h38 + h39

end NavierStokes.Nonuniqueness.Exact.November
