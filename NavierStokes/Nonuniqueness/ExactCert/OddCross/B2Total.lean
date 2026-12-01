/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel0
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel1
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel2
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel3
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel4
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel5
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel6
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel7
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel8
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel9
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel10
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel11
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel12
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel13
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel14
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel15
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel16
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel17
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel18
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel19
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel20
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel21
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel22
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel23
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel24
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel25
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel26
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel27
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel28
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel29
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel30
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel31
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel32
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel33
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel34
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel35
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel36
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel37
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel38
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel39
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel2
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel3
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel4
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel5
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel6
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel7
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel8
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel9
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel10
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel11
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel12
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel13
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel14
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel15
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel16
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel17
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel18
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel19
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel20
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel21
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel22
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel23
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel24
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel25
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel26
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel27
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel28
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel29
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel30
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel31
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel32
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel33
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel34
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel35
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel36
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel37
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel38
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Panel39

/-!
# The kernel of the cross pairs of the block `2` over the rule

## Motivation

The pairings of the fields `Q ψ̄_i` with the stored fields `10` to `14`, behind the cross matrix
`X` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46): have all nodes of
the radial rule passed their guards and table tests, and what is the weighted sum of their pair
rows?

## The idea

The `40` panels are collected: the flags and table tests of their nodes, and the sum of their
literals, added by compiled code and checked by the kernel against the literals of the panels.

## Main results

* `oddCrossFlagsB2`, `oddCrossAbsB2` (one example): at all `1280` nodes.
* `oddCrossTotalLitB2`, `oddCrossTotalB2` (one example): the literal is the sum of the `40` panel
  sums `oddCrossPanelSum 2 p` plus the bias.

## Relations

The panels are `B2Panel0.lean` to `B2Panel39.lean`. `Total.lean` collects the five blocks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- For all `p < 40` and `i < 32` the output of `oddCrossOut 2` has `1` in its flag slot `930`. -/
theorem oddCrossFlagsB2 :
    ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 p i) = 1 := by
  intro p hp
  interval_cases p
  exacts [oddCrossFlagsB2P0, oddCrossFlagsB2P1, oddCrossFlagsB2P2, oddCrossFlagsB2P3,
    oddCrossFlagsB2P4, oddCrossFlagsB2P5, oddCrossFlagsB2P6, oddCrossFlagsB2P7,
    oddCrossFlagsB2P8, oddCrossFlagsB2P9, oddCrossFlagsB2P10, oddCrossFlagsB2P11,
    oddCrossFlagsB2P12, oddCrossFlagsB2P13, oddCrossFlagsB2P14, oddCrossFlagsB2P15,
    oddCrossFlagsB2P16, oddCrossFlagsB2P17, oddCrossFlagsB2P18, oddCrossFlagsB2P19,
    oddCrossFlagsB2P20, oddCrossFlagsB2P21, oddCrossFlagsB2P22, oddCrossFlagsB2P23,
    oddCrossFlagsB2P24, oddCrossFlagsB2P25, oddCrossFlagsB2P26, oddCrossFlagsB2P27,
    oddCrossFlagsB2P28, oddCrossFlagsB2P29, oddCrossFlagsB2P30, oddCrossFlagsB2P31,
    oddCrossFlagsB2P32, oddCrossFlagsB2P33, oddCrossFlagsB2P34, oddCrossFlagsB2P35,
    oddCrossFlagsB2P36, oddCrossFlagsB2P37, oddCrossFlagsB2P38, oddCrossFlagsB2P39]

/-- For all `p < 40` and `i < 32` the table test of the block `2` passes. -/
theorem oddCrossAbsB2 : ∀ p < 40, ∀ i < 32, oddCrossAbsOk 2 p i = true := by
  intro p hp
  interval_cases p
  exacts [oddCrossAbsB2P0, oddCrossAbsB2P1, oddCrossAbsB2P2, oddCrossAbsB2P3,
    oddCrossAbsB2P4, oddCrossAbsB2P5, oddCrossAbsB2P6, oddCrossAbsB2P7,
    oddCrossAbsB2P8, oddCrossAbsB2P9, oddCrossAbsB2P10, oddCrossAbsB2P11,
    oddCrossAbsB2P12, oddCrossAbsB2P13, oddCrossAbsB2P14, oddCrossAbsB2P15,
    oddCrossAbsB2P16, oddCrossAbsB2P17, oddCrossAbsB2P18, oddCrossAbsB2P19,
    oddCrossAbsB2P20, oddCrossAbsB2P21, oddCrossAbsB2P22, oddCrossAbsB2P23,
    oddCrossAbsB2P24, oddCrossAbsB2P25, oddCrossAbsB2P26, oddCrossAbsB2P27,
    oddCrossAbsB2P28, oddCrossAbsB2P29, oddCrossAbsB2P30, oddCrossAbsB2P31,
    oddCrossAbsB2P32, oddCrossAbsB2P33, oddCrossAbsB2P34, oddCrossAbsB2P35,
    oddCrossAbsB2P36, oddCrossAbsB2P37, oddCrossAbsB2P38, oddCrossAbsB2P39]

/-- The pair rows of all nodes of the block `2` with the node weights, plus the bias. -/
def oddCrossTotalLitB2 : ℕ :=
  computed_nat% (Int.toNat (
      ((oddCrossPanelLitB2P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P39 : ℤ) - zBias 256 930) +
      zBias 256 930))

/-- The stored total of the block `2` is the sum of the `40` weighted panel sums plus
`zBias 256 930`. The pair slots have width `256`; the node weights have the scale `2 ^ 64`. -/
theorem oddCrossTotalB2 :
    (oddCrossTotalLitB2 : ℤ) = ∑ p ∈ range 40, oddCrossPanelSum 2 p + zBias 256 930 := by
  have hlit : (oddCrossTotalLitB2 : ℤ) =
      ((oddCrossPanelLitB2P0 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P1 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P2 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P3 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P4 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P5 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P6 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P7 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P8 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P9 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P10 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P11 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P12 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P13 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P14 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P15 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P16 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P17 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P18 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P19 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P20 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P21 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P22 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P23 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P24 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P25 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P26 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P27 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P28 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P29 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P30 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P31 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P32 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P33 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P34 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P35 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P36 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P37 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P38 : ℤ) - zBias 256 930) +
      ((oddCrossPanelLitB2P39 : ℤ) - zBias 256 930) +
      zBias 256 930 := by
    have key : decide ((oddCrossTotalLitB2 : ℤ) =
          ((oddCrossPanelLitB2P0 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P1 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P2 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P3 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P4 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P5 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P6 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P7 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P8 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P9 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P10 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P11 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P12 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P13 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P14 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P15 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P16 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P17 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P18 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P19 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P20 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P21 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P22 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P23 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P24 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P25 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P26 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P27 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P28 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P29 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P30 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P31 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P32 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P33 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P34 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P35 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P36 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P37 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P38 : ℤ) - zBias 256 930) +
          ((oddCrossPanelLitB2P39 : ℤ) - zBias 256 930) +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  have h0 := oddCrossPanelB2P0
  have h1 := oddCrossPanelB2P1
  have h2 := oddCrossPanelB2P2
  have h3 := oddCrossPanelB2P3
  have h4 := oddCrossPanelB2P4
  have h5 := oddCrossPanelB2P5
  have h6 := oddCrossPanelB2P6
  have h7 := oddCrossPanelB2P7
  have h8 := oddCrossPanelB2P8
  have h9 := oddCrossPanelB2P9
  have h10 := oddCrossPanelB2P10
  have h11 := oddCrossPanelB2P11
  have h12 := oddCrossPanelB2P12
  have h13 := oddCrossPanelB2P13
  have h14 := oddCrossPanelB2P14
  have h15 := oddCrossPanelB2P15
  have h16 := oddCrossPanelB2P16
  have h17 := oddCrossPanelB2P17
  have h18 := oddCrossPanelB2P18
  have h19 := oddCrossPanelB2P19
  have h20 := oddCrossPanelB2P20
  have h21 := oddCrossPanelB2P21
  have h22 := oddCrossPanelB2P22
  have h23 := oddCrossPanelB2P23
  have h24 := oddCrossPanelB2P24
  have h25 := oddCrossPanelB2P25
  have h26 := oddCrossPanelB2P26
  have h27 := oddCrossPanelB2P27
  have h28 := oddCrossPanelB2P28
  have h29 := oddCrossPanelB2P29
  have h30 := oddCrossPanelB2P30
  have h31 := oddCrossPanelB2P31
  have h32 := oddCrossPanelB2P32
  have h33 := oddCrossPanelB2P33
  have h34 := oddCrossPanelB2P34
  have h35 := oddCrossPanelB2P35
  have h36 := oddCrossPanelB2P36
  have h37 := oddCrossPanelB2P37
  have h38 := oddCrossPanelB2P38
  have h39 := oddCrossPanelB2P39
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    h10 + h11 + h12 + h13 + h14 + h15 + h16 + h17 + h18 + h19 +
    h20 + h21 + h22 + h23 + h24 + h25 + h26 + h27 + h28 + h29 +
    h30 + h31 + h32 + h33 + h34 + h35 + h36 + h37 + h38 + h39

end NavierStokes.Nonuniqueness.Exact.November
