/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel0
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel1
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel2
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel3
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel4
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel5
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel6
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel7
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel8
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel9
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel10
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel11
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel12
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel13
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel14
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel15
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel16
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel17
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel18
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel19
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel20
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel21
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel22
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel23
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel24
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel25
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel26
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel27
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel28
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel29
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel30
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel31
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel32
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel33
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel34
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel35
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel36
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel37
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel38
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel39
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel2
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel3
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel4
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel5
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel6
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel7
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel8
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel9
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel10
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel11
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel12
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel13
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel14
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel15
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel16
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel17
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel18
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel19
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel20
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel21
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel22
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel23
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel24
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel25
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel26
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel27
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel28
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel29
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel30
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel31
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel32
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel33
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel34
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel35
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel36
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel37
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel38
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Panel39

/-!
# The kernel of the cross pairs of the block `4` over the rule

## Motivation

The pairings of the fields `Q ψ̄_i` with the stored fields `20` to `24`, behind the cross matrix
`X` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46): have all nodes of
the radial rule passed their guards and table tests, and what is the weighted sum of their pair
rows?

## The idea

The `40` panels are collected: the flags and table tests of their nodes, and the sum of their
literals, added by compiled code and checked by the kernel against the literals of the panels.

## Main results

* `oddCrossFlagsB4`, `oddCrossAbsB4` (one example): at all `1280` nodes.
* `oddCrossTotalLitB4`, `oddCrossTotalB4` (one example): the literal is the sum of the `40` panel
  sums `oddCrossPanelSum 4 p` plus the bias.

## Relations

The panels are `B4Panel0.lean` to `B4Panel39.lean`. `Total.lean` collects the five blocks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- For all `p < 40` and `i < 32` the output of `oddCrossOut 4` has `1` in its flag slot `930`. -/
theorem oddCrossFlagsB4 :
    ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 p i) = 1 := by
  intro p hp
  interval_cases p
  exacts [oddCrossFlagsB4P0, oddCrossFlagsB4P1, oddCrossFlagsB4P2, oddCrossFlagsB4P3,
    oddCrossFlagsB4P4, oddCrossFlagsB4P5, oddCrossFlagsB4P6, oddCrossFlagsB4P7,
    oddCrossFlagsB4P8, oddCrossFlagsB4P9, oddCrossFlagsB4P10, oddCrossFlagsB4P11,
    oddCrossFlagsB4P12, oddCrossFlagsB4P13, oddCrossFlagsB4P14, oddCrossFlagsB4P15,
    oddCrossFlagsB4P16, oddCrossFlagsB4P17, oddCrossFlagsB4P18, oddCrossFlagsB4P19,
    oddCrossFlagsB4P20, oddCrossFlagsB4P21, oddCrossFlagsB4P22, oddCrossFlagsB4P23,
    oddCrossFlagsB4P24, oddCrossFlagsB4P25, oddCrossFlagsB4P26, oddCrossFlagsB4P27,
    oddCrossFlagsB4P28, oddCrossFlagsB4P29, oddCrossFlagsB4P30, oddCrossFlagsB4P31,
    oddCrossFlagsB4P32, oddCrossFlagsB4P33, oddCrossFlagsB4P34, oddCrossFlagsB4P35,
    oddCrossFlagsB4P36, oddCrossFlagsB4P37, oddCrossFlagsB4P38, oddCrossFlagsB4P39]

/-- For all `p < 40` and `i < 32` the table test of the block `4` passes. -/
theorem oddCrossAbsB4 : ∀ p < 40, ∀ i < 32, oddCrossAbsOk 4 p i = true := by
  intro p hp
  interval_cases p
  exacts [oddCrossAbsB4P0, oddCrossAbsB4P1, oddCrossAbsB4P2, oddCrossAbsB4P3,
    oddCrossAbsB4P4, oddCrossAbsB4P5, oddCrossAbsB4P6, oddCrossAbsB4P7,
    oddCrossAbsB4P8, oddCrossAbsB4P9, oddCrossAbsB4P10, oddCrossAbsB4P11,
    oddCrossAbsB4P12, oddCrossAbsB4P13, oddCrossAbsB4P14, oddCrossAbsB4P15,
    oddCrossAbsB4P16, oddCrossAbsB4P17, oddCrossAbsB4P18, oddCrossAbsB4P19,
    oddCrossAbsB4P20, oddCrossAbsB4P21, oddCrossAbsB4P22, oddCrossAbsB4P23,
    oddCrossAbsB4P24, oddCrossAbsB4P25, oddCrossAbsB4P26, oddCrossAbsB4P27,
    oddCrossAbsB4P28, oddCrossAbsB4P29, oddCrossAbsB4P30, oddCrossAbsB4P31,
    oddCrossAbsB4P32, oddCrossAbsB4P33, oddCrossAbsB4P34, oddCrossAbsB4P35,
    oddCrossAbsB4P36, oddCrossAbsB4P37, oddCrossAbsB4P38, oddCrossAbsB4P39]

/-- The pair rows of all nodes of the block `4` with the node weights, plus the bias. -/
def oddCrossTotalLitB4 : ℕ :=
  computed_nat% (Int.toNat (
      ((oddCrossPanelLitB4P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P39 : ℤ) - zBias 256 930) +
      zBias 256 930))

/-- The stored total of the block `4` is the sum of the `40` weighted panel sums plus
`zBias 256 930`. The pair slots have width `256`; the node weights have the scale `2 ^ 64`. -/
theorem oddCrossTotalB4 :
    (oddCrossTotalLitB4 : ℤ) = ∑ p ∈ range 40, oddCrossPanelSum 4 p + zBias 256 930 := by
  have hlit : (oddCrossTotalLitB4 : ℤ) =
      ((oddCrossPanelLitB4P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB4P39 : ℤ) - zBias 256 930) +
      zBias 256 930 := by
    have key : decide ((oddCrossTotalLitB4 : ℤ) =
          ((oddCrossPanelLitB4P0 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P1 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P2 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P3 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P4 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P5 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P6 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P7 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P8 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P9 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P10 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P11 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P12 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P13 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P14 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P15 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P16 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P17 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P18 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P19 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P20 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P21 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P22 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P23 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P24 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P25 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P26 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P27 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P28 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P29 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P30 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P31 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P32 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P33 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P34 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P35 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P36 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P37 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P38 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB4P39 : ℤ) - zBias 256 930) +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  have h0 := oddCrossPanelB4P0
  have h1 := oddCrossPanelB4P1
  have h2 := oddCrossPanelB4P2
  have h3 := oddCrossPanelB4P3
  have h4 := oddCrossPanelB4P4
  have h5 := oddCrossPanelB4P5
  have h6 := oddCrossPanelB4P6
  have h7 := oddCrossPanelB4P7
  have h8 := oddCrossPanelB4P8
  have h9 := oddCrossPanelB4P9
  have h10 := oddCrossPanelB4P10
  have h11 := oddCrossPanelB4P11
  have h12 := oddCrossPanelB4P12
  have h13 := oddCrossPanelB4P13
  have h14 := oddCrossPanelB4P14
  have h15 := oddCrossPanelB4P15
  have h16 := oddCrossPanelB4P16
  have h17 := oddCrossPanelB4P17
  have h18 := oddCrossPanelB4P18
  have h19 := oddCrossPanelB4P19
  have h20 := oddCrossPanelB4P20
  have h21 := oddCrossPanelB4P21
  have h22 := oddCrossPanelB4P22
  have h23 := oddCrossPanelB4P23
  have h24 := oddCrossPanelB4P24
  have h25 := oddCrossPanelB4P25
  have h26 := oddCrossPanelB4P26
  have h27 := oddCrossPanelB4P27
  have h28 := oddCrossPanelB4P28
  have h29 := oddCrossPanelB4P29
  have h30 := oddCrossPanelB4P30
  have h31 := oddCrossPanelB4P31
  have h32 := oddCrossPanelB4P32
  have h33 := oddCrossPanelB4P33
  have h34 := oddCrossPanelB4P34
  have h35 := oddCrossPanelB4P35
  have h36 := oddCrossPanelB4P36
  have h37 := oddCrossPanelB4P37
  have h38 := oddCrossPanelB4P38
  have h39 := oddCrossPanelB4P39
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    h10 + h11 + h12 + h13 + h14 + h15 + h16 + h17 + h18 + h19 +
    h20 + h21 + h22 + h23 + h24 + h25 + h26 + h27 + h28 + h29 +
    h30 + h31 + h32 + h33 + h34 + h35 + h36 + h37 + h38 + h39

end NavierStokes.Nonuniqueness.Exact.November
