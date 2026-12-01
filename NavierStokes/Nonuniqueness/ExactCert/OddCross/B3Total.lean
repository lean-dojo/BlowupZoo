/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel0
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel1
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel2
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel3
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel4
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel5
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel6
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel7
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel8
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel9
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel10
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel11
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel12
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel13
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel14
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel15
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel16
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel17
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel18
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel19
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel20
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel21
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel22
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel23
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel24
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel25
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel26
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel27
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel28
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel29
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel30
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel31
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel32
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel33
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel34
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel35
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel36
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel37
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel38
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel39
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel2
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel3
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel4
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel5
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel6
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel7
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel8
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel9
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel10
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel11
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel12
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel13
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel14
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel15
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel16
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel17
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel18
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel19
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel20
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel21
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel22
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel23
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel24
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel25
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel26
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel27
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel28
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel29
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel30
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel31
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel32
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel33
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel34
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel35
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel36
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel37
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel38
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Panel39

/-!
# The kernel of the cross pairs of the block `3` over the rule

## Motivation

The pairings of the fields `Q ψ̄_i` with the stored fields `15` to `19`, behind the cross matrix
`X` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46): have all nodes of
the radial rule passed their guards and table tests, and what is the weighted sum of their pair
rows?

## The idea

The `40` panels are collected: the flags and table tests of their nodes, and the sum of their
literals, added by compiled code and checked by the kernel against the literals of the panels.

## Main results

* `oddCrossFlagsB3`, `oddCrossAbsB3` (one example): at all `1280` nodes.
* `oddCrossTotalLitB3`, `oddCrossTotalB3` (one example): the literal is the sum of the `40` panel
  sums `oddCrossPanelSum 3 p` plus the bias.

## Relations

The panels are `B3Panel0.lean` to `B3Panel39.lean`. `Total.lean` collects the five blocks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- For all `p < 40` and `i < 32` the output of `oddCrossOut 3` has `1` in its flag slot `930`. -/
theorem oddCrossFlagsB3 :
    ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 p i) = 1 := by
  intro p hp
  interval_cases p
  exacts [oddCrossFlagsB3P0, oddCrossFlagsB3P1, oddCrossFlagsB3P2, oddCrossFlagsB3P3,
    oddCrossFlagsB3P4, oddCrossFlagsB3P5, oddCrossFlagsB3P6, oddCrossFlagsB3P7,
    oddCrossFlagsB3P8, oddCrossFlagsB3P9, oddCrossFlagsB3P10, oddCrossFlagsB3P11,
    oddCrossFlagsB3P12, oddCrossFlagsB3P13, oddCrossFlagsB3P14, oddCrossFlagsB3P15,
    oddCrossFlagsB3P16, oddCrossFlagsB3P17, oddCrossFlagsB3P18, oddCrossFlagsB3P19,
    oddCrossFlagsB3P20, oddCrossFlagsB3P21, oddCrossFlagsB3P22, oddCrossFlagsB3P23,
    oddCrossFlagsB3P24, oddCrossFlagsB3P25, oddCrossFlagsB3P26, oddCrossFlagsB3P27,
    oddCrossFlagsB3P28, oddCrossFlagsB3P29, oddCrossFlagsB3P30, oddCrossFlagsB3P31,
    oddCrossFlagsB3P32, oddCrossFlagsB3P33, oddCrossFlagsB3P34, oddCrossFlagsB3P35,
    oddCrossFlagsB3P36, oddCrossFlagsB3P37, oddCrossFlagsB3P38, oddCrossFlagsB3P39]

/-- For all `p < 40` and `i < 32` the table test of the block `3` passes. -/
theorem oddCrossAbsB3 : ∀ p < 40, ∀ i < 32, oddCrossAbsOk 3 p i = true := by
  intro p hp
  interval_cases p
  exacts [oddCrossAbsB3P0, oddCrossAbsB3P1, oddCrossAbsB3P2, oddCrossAbsB3P3,
    oddCrossAbsB3P4, oddCrossAbsB3P5, oddCrossAbsB3P6, oddCrossAbsB3P7,
    oddCrossAbsB3P8, oddCrossAbsB3P9, oddCrossAbsB3P10, oddCrossAbsB3P11,
    oddCrossAbsB3P12, oddCrossAbsB3P13, oddCrossAbsB3P14, oddCrossAbsB3P15,
    oddCrossAbsB3P16, oddCrossAbsB3P17, oddCrossAbsB3P18, oddCrossAbsB3P19,
    oddCrossAbsB3P20, oddCrossAbsB3P21, oddCrossAbsB3P22, oddCrossAbsB3P23,
    oddCrossAbsB3P24, oddCrossAbsB3P25, oddCrossAbsB3P26, oddCrossAbsB3P27,
    oddCrossAbsB3P28, oddCrossAbsB3P29, oddCrossAbsB3P30, oddCrossAbsB3P31,
    oddCrossAbsB3P32, oddCrossAbsB3P33, oddCrossAbsB3P34, oddCrossAbsB3P35,
    oddCrossAbsB3P36, oddCrossAbsB3P37, oddCrossAbsB3P38, oddCrossAbsB3P39]

/-- The pair rows of all nodes of the block `3` with the node weights, plus the bias. -/
def oddCrossTotalLitB3 : ℕ :=
  computed_nat% (Int.toNat (
      ((oddCrossPanelLitB3P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P39 : ℤ) - zBias 256 930) +
      zBias 256 930))

/-- The stored total of the block `3` is the sum of the `40` weighted panel sums plus
`zBias 256 930`. The pair slots have width `256`; the node weights have the scale `2 ^ 64`. -/
theorem oddCrossTotalB3 :
    (oddCrossTotalLitB3 : ℤ) = ∑ p ∈ range 40, oddCrossPanelSum 3 p + zBias 256 930 := by
  have hlit : (oddCrossTotalLitB3 : ℤ) =
      ((oddCrossPanelLitB3P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB3P39 : ℤ) - zBias 256 930) +
      zBias 256 930 := by
    have key : decide ((oddCrossTotalLitB3 : ℤ) =
          ((oddCrossPanelLitB3P0 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P1 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P2 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P3 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P4 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P5 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P6 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P7 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P8 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P9 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P10 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P11 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P12 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P13 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P14 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P15 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P16 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P17 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P18 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P19 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P20 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P21 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P22 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P23 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P24 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P25 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P26 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P27 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P28 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P29 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P30 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P31 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P32 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P33 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P34 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P35 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P36 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P37 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P38 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB3P39 : ℤ) - zBias 256 930) +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  have h0 := oddCrossPanelB3P0
  have h1 := oddCrossPanelB3P1
  have h2 := oddCrossPanelB3P2
  have h3 := oddCrossPanelB3P3
  have h4 := oddCrossPanelB3P4
  have h5 := oddCrossPanelB3P5
  have h6 := oddCrossPanelB3P6
  have h7 := oddCrossPanelB3P7
  have h8 := oddCrossPanelB3P8
  have h9 := oddCrossPanelB3P9
  have h10 := oddCrossPanelB3P10
  have h11 := oddCrossPanelB3P11
  have h12 := oddCrossPanelB3P12
  have h13 := oddCrossPanelB3P13
  have h14 := oddCrossPanelB3P14
  have h15 := oddCrossPanelB3P15
  have h16 := oddCrossPanelB3P16
  have h17 := oddCrossPanelB3P17
  have h18 := oddCrossPanelB3P18
  have h19 := oddCrossPanelB3P19
  have h20 := oddCrossPanelB3P20
  have h21 := oddCrossPanelB3P21
  have h22 := oddCrossPanelB3P22
  have h23 := oddCrossPanelB3P23
  have h24 := oddCrossPanelB3P24
  have h25 := oddCrossPanelB3P25
  have h26 := oddCrossPanelB3P26
  have h27 := oddCrossPanelB3P27
  have h28 := oddCrossPanelB3P28
  have h29 := oddCrossPanelB3P29
  have h30 := oddCrossPanelB3P30
  have h31 := oddCrossPanelB3P31
  have h32 := oddCrossPanelB3P32
  have h33 := oddCrossPanelB3P33
  have h34 := oddCrossPanelB3P34
  have h35 := oddCrossPanelB3P35
  have h36 := oddCrossPanelB3P36
  have h37 := oddCrossPanelB3P37
  have h38 := oddCrossPanelB3P38
  have h39 := oddCrossPanelB3P39
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    h10 + h11 + h12 + h13 + h14 + h15 + h16 + h17 + h18 + h19 +
    h20 + h21 + h22 + h23 + h24 + h25 + h26 + h27 + h28 + h29 +
    h30 + h31 + h32 + h33 + h34 + h35 + h36 + h37 + h38 + h39

end NavierStokes.Nonuniqueness.Exact.November
