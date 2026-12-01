/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes248
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes249
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes250
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes251
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 62 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `62` pass its two checks, and which number is the sum of
the panel?

## The idea

The four node modules of the panel prove the two checks of each of its `32` nodes against
literals. The two theorems of a node give the proposition `SolveBallNodeChecks`: the output of
the node, as a program of the node, is the stored literal, its flag is `1`, and both checks
hold with the computed rows and the computed output. The `32` literals are collected in one
function of the node. Their `930` pair slots, widened to `256` bits and multiplied by the
scaled integer weights of the nodes, are added by the kernel's evaluator and stored with the
bias as a literal, which a second kernel run checks.

## Main results

One example each, the November data.

* `solveBallPanelOut62`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks62`: `SolveBallNodeChecks 62 i (solveBallPanelOut62 i)` for `i < 32`.
  `solveBallOut_panel62`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum62`, `solveBallPanelSumInt62`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum62`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 62` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1984 ≤ n ≤ 2015`, of the node modules
`BallNodes248.lean` to `BallNodes251.lean`; `kernel_nat%` of
`Upstream/SymLean/Numerics/KernelLiteral.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-solve-ball.py`; do not edit.
-/

@[expose] public section

-- The kernel checks of this module run one after the other, so that the kernel releases the
-- numbers of one check before the next.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.BallRule (panelPairSum panelPairSumInt panelPairSumNat
  panelPairSumInt_eq)

/-- The stored outputs of the block of the solve at the node `i` of the panel `62`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut62 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1984, solveBallNodeOut1985, solveBallNodeOut1986, solveBallNodeOut1987,
    solveBallNodeOut1988, solveBallNodeOut1989, solveBallNodeOut1990, solveBallNodeOut1991,
    solveBallNodeOut1992, solveBallNodeOut1993, solveBallNodeOut1994, solveBallNodeOut1995,
    solveBallNodeOut1996, solveBallNodeOut1997, solveBallNodeOut1998, solveBallNodeOut1999,
    solveBallNodeOut2000, solveBallNodeOut2001, solveBallNodeOut2002, solveBallNodeOut2003,
    solveBallNodeOut2004, solveBallNodeOut2005, solveBallNodeOut2006, solveBallNodeOut2007,
    solveBallNodeOut2008, solveBallNodeOut2009, solveBallNodeOut2010, solveBallNodeOut2011,
    solveBallNodeOut2012, solveBallNodeOut2013, solveBallNodeOut2014, solveBallNodeOut2015] i 0

/-- **Every node of the panel `62` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks62 :
    ∀ i < 32, SolveBallNodeChecks 62 i (solveBallPanelOut62 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1984 solveBallOutputCheck_node1984,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1985 solveBallOutputCheck_node1985,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1986 solveBallOutputCheck_node1986,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1987 solveBallOutputCheck_node1987,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1988 solveBallOutputCheck_node1988,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1989 solveBallOutputCheck_node1989,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1990 solveBallOutputCheck_node1990,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1991 solveBallOutputCheck_node1991,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1992 solveBallOutputCheck_node1992,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1993 solveBallOutputCheck_node1993,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1994 solveBallOutputCheck_node1994,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1995 solveBallOutputCheck_node1995,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1996 solveBallOutputCheck_node1996,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1997 solveBallOutputCheck_node1997,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1998 solveBallOutputCheck_node1998,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1999 solveBallOutputCheck_node1999,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2000 solveBallOutputCheck_node2000,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2001 solveBallOutputCheck_node2001,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2002 solveBallOutputCheck_node2002,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2003 solveBallOutputCheck_node2003,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2004 solveBallOutputCheck_node2004,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2005 solveBallOutputCheck_node2005,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2006 solveBallOutputCheck_node2006,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2007 solveBallOutputCheck_node2007,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2008 solveBallOutputCheck_node2008,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2009 solveBallOutputCheck_node2009,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2010 solveBallOutputCheck_node2010,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2011 solveBallOutputCheck_node2011,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2012 solveBallOutputCheck_node2012,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2013 solveBallOutputCheck_node2013,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2014 solveBallOutputCheck_node2014,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2015 solveBallOutputCheck_node2015]

/-- The outputs of the block of the solve at the `32` nodes of the panel `62`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel62 : ∀ i < 32, solveBallOut 62 i = solveBallPanelOut62 i :=
  fun i hi ↦ (solveBallPanelChecks62 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `62`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum62 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 62 solveBallPanelOut62)

/-- The literal of the panel `62` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt62 : (solveBallPanelSum62 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 62 solveBallPanelOut62 := by
  cega

/-- **The sum of the rule on the panel `62`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 62` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum62 : (solveBallPanelSum62 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 62 + zBias 256 930 :=
  solveBallPanelSumInt62.trans
    (panelPairSumInt_eq solvePanelScale 64 930 62 solveBallOut_panel62)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
