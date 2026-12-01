/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel0
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel1
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel2
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel3
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel4
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel5
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel6
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel7
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel8
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel9
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel10
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel11
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel12
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel13
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel14
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel15
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel16
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel17
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel18
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel19
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel20
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel21
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel22
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel23
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel24
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel25
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel26
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel27
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel28
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel29
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel30
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel31
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel32
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel33
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel34
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel35
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel36
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel37
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel38
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel39
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel2
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel3
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel4
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel5
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel6
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel7
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel8
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel9
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel10
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel11
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel12
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel13
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel14
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel15
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel16
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel17
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel18
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel19
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel20
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel21
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel22
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel23
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel24
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel25
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel26
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel27
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel28
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel29
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel30
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel31
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel32
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel33
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel34
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel35
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel36
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel37
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel38
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Panel39

/-!
# The kernel of the cross pairs of the block `1` over the rule

## Motivation

The pairings of the fields `Q ψ̄_i` with the stored fields `5` to `9`, behind the cross matrix `X`
of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46): have all nodes of the
radial rule passed their guards and table tests, and what is the weighted sum of their pair rows?

## The idea

The `40` panels are collected: the flags and table tests of their nodes, and the sum of their
literals, added by compiled code and checked by the kernel against the literals of the panels.

## Main results

* `oddCrossFlagsB1`, `oddCrossAbsB1` (one example): at all `1280` nodes.
* `oddCrossTotalLitB1`, `oddCrossTotalB1` (one example): the literal is the sum of the `40` panel
  sums `oddCrossPanelSum 1 p` plus the bias.

## Relations

The panels are `B1Panel0.lean` to `B1Panel39.lean`. `Total.lean` collects the five blocks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- For all `p < 40` and `i < 32` the output of `oddCrossOut 1` has `1` in its flag slot `930`. -/
theorem oddCrossFlagsB1 :
    ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 1 p i) = 1 := by
  intro p hp
  interval_cases p
  exacts [oddCrossFlagsB1P0, oddCrossFlagsB1P1, oddCrossFlagsB1P2, oddCrossFlagsB1P3,
    oddCrossFlagsB1P4, oddCrossFlagsB1P5, oddCrossFlagsB1P6, oddCrossFlagsB1P7,
    oddCrossFlagsB1P8, oddCrossFlagsB1P9, oddCrossFlagsB1P10, oddCrossFlagsB1P11,
    oddCrossFlagsB1P12, oddCrossFlagsB1P13, oddCrossFlagsB1P14, oddCrossFlagsB1P15,
    oddCrossFlagsB1P16, oddCrossFlagsB1P17, oddCrossFlagsB1P18, oddCrossFlagsB1P19,
    oddCrossFlagsB1P20, oddCrossFlagsB1P21, oddCrossFlagsB1P22, oddCrossFlagsB1P23,
    oddCrossFlagsB1P24, oddCrossFlagsB1P25, oddCrossFlagsB1P26, oddCrossFlagsB1P27,
    oddCrossFlagsB1P28, oddCrossFlagsB1P29, oddCrossFlagsB1P30, oddCrossFlagsB1P31,
    oddCrossFlagsB1P32, oddCrossFlagsB1P33, oddCrossFlagsB1P34, oddCrossFlagsB1P35,
    oddCrossFlagsB1P36, oddCrossFlagsB1P37, oddCrossFlagsB1P38, oddCrossFlagsB1P39]

/-- For all `p < 40` and `i < 32` the table test of the block `1` passes. -/
theorem oddCrossAbsB1 : ∀ p < 40, ∀ i < 32, oddCrossAbsOk 1 p i = true := by
  intro p hp
  interval_cases p
  exacts [oddCrossAbsB1P0, oddCrossAbsB1P1, oddCrossAbsB1P2, oddCrossAbsB1P3,
    oddCrossAbsB1P4, oddCrossAbsB1P5, oddCrossAbsB1P6, oddCrossAbsB1P7,
    oddCrossAbsB1P8, oddCrossAbsB1P9, oddCrossAbsB1P10, oddCrossAbsB1P11,
    oddCrossAbsB1P12, oddCrossAbsB1P13, oddCrossAbsB1P14, oddCrossAbsB1P15,
    oddCrossAbsB1P16, oddCrossAbsB1P17, oddCrossAbsB1P18, oddCrossAbsB1P19,
    oddCrossAbsB1P20, oddCrossAbsB1P21, oddCrossAbsB1P22, oddCrossAbsB1P23,
    oddCrossAbsB1P24, oddCrossAbsB1P25, oddCrossAbsB1P26, oddCrossAbsB1P27,
    oddCrossAbsB1P28, oddCrossAbsB1P29, oddCrossAbsB1P30, oddCrossAbsB1P31,
    oddCrossAbsB1P32, oddCrossAbsB1P33, oddCrossAbsB1P34, oddCrossAbsB1P35,
    oddCrossAbsB1P36, oddCrossAbsB1P37, oddCrossAbsB1P38, oddCrossAbsB1P39]

/-- The pair rows of all nodes of the block `1` with the node weights, plus the bias. -/
def oddCrossTotalLitB1 : ℕ :=
  computed_nat% (Int.toNat (
      ((oddCrossPanelLitB1P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P39 : ℤ) - zBias 256 930) +
      zBias 256 930))

/-- The stored total of the block `1` is the sum of the `40` weighted panel sums plus
`zBias 256 930`. The pair slots have width `256`; the node weights have the scale `2 ^ 64`. -/
theorem oddCrossTotalB1 :
    (oddCrossTotalLitB1 : ℤ) = ∑ p ∈ range 40, oddCrossPanelSum 1 p + zBias 256 930 := by
  have hlit : (oddCrossTotalLitB1 : ℤ) =
      ((oddCrossPanelLitB1P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB1P39 : ℤ) - zBias 256 930) +
      zBias 256 930 := by
    have key : decide ((oddCrossTotalLitB1 : ℤ) =
          ((oddCrossPanelLitB1P0 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P1 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P2 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P3 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P4 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P5 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P6 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P7 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P8 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P9 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P10 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P11 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P12 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P13 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P14 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P15 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P16 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P17 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P18 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P19 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P20 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P21 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P22 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P23 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P24 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P25 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P26 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P27 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P28 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P29 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P30 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P31 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P32 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P33 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P34 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P35 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P36 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P37 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P38 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB1P39 : ℤ) - zBias 256 930) +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  have h0 := oddCrossPanelB1P0
  have h1 := oddCrossPanelB1P1
  have h2 := oddCrossPanelB1P2
  have h3 := oddCrossPanelB1P3
  have h4 := oddCrossPanelB1P4
  have h5 := oddCrossPanelB1P5
  have h6 := oddCrossPanelB1P6
  have h7 := oddCrossPanelB1P7
  have h8 := oddCrossPanelB1P8
  have h9 := oddCrossPanelB1P9
  have h10 := oddCrossPanelB1P10
  have h11 := oddCrossPanelB1P11
  have h12 := oddCrossPanelB1P12
  have h13 := oddCrossPanelB1P13
  have h14 := oddCrossPanelB1P14
  have h15 := oddCrossPanelB1P15
  have h16 := oddCrossPanelB1P16
  have h17 := oddCrossPanelB1P17
  have h18 := oddCrossPanelB1P18
  have h19 := oddCrossPanelB1P19
  have h20 := oddCrossPanelB1P20
  have h21 := oddCrossPanelB1P21
  have h22 := oddCrossPanelB1P22
  have h23 := oddCrossPanelB1P23
  have h24 := oddCrossPanelB1P24
  have h25 := oddCrossPanelB1P25
  have h26 := oddCrossPanelB1P26
  have h27 := oddCrossPanelB1P27
  have h28 := oddCrossPanelB1P28
  have h29 := oddCrossPanelB1P29
  have h30 := oddCrossPanelB1P30
  have h31 := oddCrossPanelB1P31
  have h32 := oddCrossPanelB1P32
  have h33 := oddCrossPanelB1P33
  have h34 := oddCrossPanelB1P34
  have h35 := oddCrossPanelB1P35
  have h36 := oddCrossPanelB1P36
  have h37 := oddCrossPanelB1P37
  have h38 := oddCrossPanelB1P38
  have h39 := oddCrossPanelB1P39
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    h10 + h11 + h12 + h13 + h14 + h15 + h16 + h17 + h18 + h19 +
    h20 + h21 + h22 + h23 + h24 + h25 + h26 + h27 + h28 + h29 +
    h30 + h31 + h32 + h33 + h34 + h35 + h36 + h37 + h38 + h39

end NavierStokes.Nonuniqueness.Exact.November
