/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel0
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel1
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel2
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel3
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel4
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel5
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel6
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel7
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel8
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel9
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel10
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel11
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel12
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel13
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel14
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel15
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel16
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel17
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel18
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel19
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel20
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel21
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel22
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel23
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel24
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel25
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel26
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel27
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel28
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel29
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel30
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel31
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel32
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel33
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel34
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel35
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel36
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel37
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel38
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel39
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel2
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel3
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel4
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel5
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel6
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel7
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel8
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel9
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel10
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel11
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel12
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel13
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel14
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel15
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel16
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel17
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel18
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel19
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel20
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel21
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel22
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel23
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel24
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel25
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel26
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel27
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel28
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel29
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel30
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel31
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel32
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel33
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel34
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel35
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel36
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel37
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel38
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Panel39

/-!
# The kernel of the block of the eigenfunction over the rule

## Motivation

The pairings of the fields `Q ψ̄_j` with the stored eigenfunction `v_raw`, behind the `25` source
coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43): have all nodes of the radial rule passed their guards and table tests, and
what is the weighted sum of their pair rows?

## The idea

The `40` panels are collected: the flags and table tests of their nodes, and the sum of their
literals, added by compiled code and checked by the kernel against the literals of the panels. The
block has one total, so the literal is stored here and no total is selected by a block number.

## Main results

* `eigenCrossFlags`, `eigenCrossAbs` (one example): the flag is `1` and the table test passes at
  all `1280` nodes.
* `eigenCrossTotalLit`, `eigenCrossTotal` (one example): the literal is the sum of the `40` panel
  sums `eigenCrossPanelSum p` plus the bias.

## Relations

The panels are `Panel0.lean` to `Panel39.lean`; `eigenCrossPanelSum`, `eigenCrossOut`,
`eigenCrossAbsOk` are of `Exact/OddFields/BallBlockPrograms.lean`. Nothing about the pairings is
proved in this module: the slots of `eigenCrossTotalLit` are read by the module that compares the
pairings with the stored centres. The twins for a block of the cross matrix `X` are
`ExactCert/OddCross/B0Total.lean` and `Total.lean` of that folder.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- For all `p < 40` and `i < 32` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass at every node. -/
theorem eigenCrossFlags :
    ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut p i) = 1 := by
  intro p hp
  interval_cases p
  exacts [eigenCrossFlagsP0, eigenCrossFlagsP1, eigenCrossFlagsP2, eigenCrossFlagsP3,
    eigenCrossFlagsP4, eigenCrossFlagsP5, eigenCrossFlagsP6, eigenCrossFlagsP7,
    eigenCrossFlagsP8, eigenCrossFlagsP9, eigenCrossFlagsP10, eigenCrossFlagsP11,
    eigenCrossFlagsP12, eigenCrossFlagsP13, eigenCrossFlagsP14, eigenCrossFlagsP15,
    eigenCrossFlagsP16, eigenCrossFlagsP17, eigenCrossFlagsP18, eigenCrossFlagsP19,
    eigenCrossFlagsP20, eigenCrossFlagsP21, eigenCrossFlagsP22, eigenCrossFlagsP23,
    eigenCrossFlagsP24, eigenCrossFlagsP25, eigenCrossFlagsP26, eigenCrossFlagsP27,
    eigenCrossFlagsP28, eigenCrossFlagsP29, eigenCrossFlagsP30, eigenCrossFlagsP31,
    eigenCrossFlagsP32, eigenCrossFlagsP33, eigenCrossFlagsP34, eigenCrossFlagsP35,
    eigenCrossFlagsP36, eigenCrossFlagsP37, eigenCrossFlagsP38, eigenCrossFlagsP39]

/-- For all `p < 40` and `i < 32` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbs : ∀ p < 40, ∀ i < 32, eigenCrossAbsOk p i = true := by
  intro p hp
  interval_cases p
  exacts [eigenCrossAbsP0, eigenCrossAbsP1, eigenCrossAbsP2, eigenCrossAbsP3,
    eigenCrossAbsP4, eigenCrossAbsP5, eigenCrossAbsP6, eigenCrossAbsP7,
    eigenCrossAbsP8, eigenCrossAbsP9, eigenCrossAbsP10, eigenCrossAbsP11,
    eigenCrossAbsP12, eigenCrossAbsP13, eigenCrossAbsP14, eigenCrossAbsP15,
    eigenCrossAbsP16, eigenCrossAbsP17, eigenCrossAbsP18, eigenCrossAbsP19,
    eigenCrossAbsP20, eigenCrossAbsP21, eigenCrossAbsP22, eigenCrossAbsP23,
    eigenCrossAbsP24, eigenCrossAbsP25, eigenCrossAbsP26, eigenCrossAbsP27,
    eigenCrossAbsP28, eigenCrossAbsP29, eigenCrossAbsP30, eigenCrossAbsP31,
    eigenCrossAbsP32, eigenCrossAbsP33, eigenCrossAbsP34, eigenCrossAbsP35,
    eigenCrossAbsP36, eigenCrossAbsP37, eigenCrossAbsP38, eigenCrossAbsP39]

/-- The total of the block of the eigenfunction: the pair rows of all nodes with the node
weights, plus the bias. -/
def eigenCrossTotalLit : ℕ :=
  computed_nat% (Int.toNat (
      ((eigenCrossPanelLitP0 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP1 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP2 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP3 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP4 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP5 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP6 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP7 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP8 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP9 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP10 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP11 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP12 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP13 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP14 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP15 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP16 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP17 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP18 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP19 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP20 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP21 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP22 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP23 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP24 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP25 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP26 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP27 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP28 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP29 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP30 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP31 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP32 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP33 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP34 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP35 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP36 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP37 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP38 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP39 : ℤ) - zBias 256 930) +
      zBias 256 930))

/-- The stored total of the block of the eigenfunction is the sum of the `40` weighted panel sums
plus `zBias 256 930`. The pair slots have width `256`; the node weights have the scale `2 ^ 64`. -/
theorem eigenCrossTotal :
    (eigenCrossTotalLit : ℤ) = ∑ p ∈ range 40, eigenCrossPanelSum p + zBias 256 930 := by
  have hlit : (eigenCrossTotalLit : ℤ) =
      ((eigenCrossPanelLitP0 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP1 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP2 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP3 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP4 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP5 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP6 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP7 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP8 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP9 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP10 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP11 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP12 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP13 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP14 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP15 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP16 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP17 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP18 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP19 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP20 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP21 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP22 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP23 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP24 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP25 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP26 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP27 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP28 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP29 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP30 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP31 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP32 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP33 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP34 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP35 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP36 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP37 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP38 : ℤ) - zBias 256 930) +
      ((eigenCrossPanelLitP39 : ℤ) - zBias 256 930) +
      zBias 256 930 := by
    have key : decide ((eigenCrossTotalLit : ℤ) =
          ((eigenCrossPanelLitP0 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP1 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP2 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP3 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP4 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP5 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP6 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP7 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP8 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP9 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP10 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP11 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP12 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP13 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP14 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP15 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP16 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP17 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP18 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP19 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP20 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP21 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP22 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP23 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP24 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP25 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP26 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP27 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP28 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP29 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP30 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP31 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP32 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP33 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP34 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP35 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP36 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP37 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP38 : ℤ) - zBias 256 930) +
          ((eigenCrossPanelLitP39 : ℤ) - zBias 256 930) +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  have h0 := eigenCrossPanelP0
  have h1 := eigenCrossPanelP1
  have h2 := eigenCrossPanelP2
  have h3 := eigenCrossPanelP3
  have h4 := eigenCrossPanelP4
  have h5 := eigenCrossPanelP5
  have h6 := eigenCrossPanelP6
  have h7 := eigenCrossPanelP7
  have h8 := eigenCrossPanelP8
  have h9 := eigenCrossPanelP9
  have h10 := eigenCrossPanelP10
  have h11 := eigenCrossPanelP11
  have h12 := eigenCrossPanelP12
  have h13 := eigenCrossPanelP13
  have h14 := eigenCrossPanelP14
  have h15 := eigenCrossPanelP15
  have h16 := eigenCrossPanelP16
  have h17 := eigenCrossPanelP17
  have h18 := eigenCrossPanelP18
  have h19 := eigenCrossPanelP19
  have h20 := eigenCrossPanelP20
  have h21 := eigenCrossPanelP21
  have h22 := eigenCrossPanelP22
  have h23 := eigenCrossPanelP23
  have h24 := eigenCrossPanelP24
  have h25 := eigenCrossPanelP25
  have h26 := eigenCrossPanelP26
  have h27 := eigenCrossPanelP27
  have h28 := eigenCrossPanelP28
  have h29 := eigenCrossPanelP29
  have h30 := eigenCrossPanelP30
  have h31 := eigenCrossPanelP31
  have h32 := eigenCrossPanelP32
  have h33 := eigenCrossPanelP33
  have h34 := eigenCrossPanelP34
  have h35 := eigenCrossPanelP35
  have h36 := eigenCrossPanelP36
  have h37 := eigenCrossPanelP37
  have h38 := eigenCrossPanelP38
  have h39 := eigenCrossPanelP39
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    h10 + h11 + h12 + h13 + h14 + h15 + h16 + h17 + h18 + h19 +
    h20 + h21 + h22 + h23 + h24 + h25 + h26 + h27 + h28 + h29 +
    h30 + h31 + h32 + h33 + h34 + h35 + h36 + h37 + h38 + h39

end NavierStokes.Nonuniqueness.Exact.November
