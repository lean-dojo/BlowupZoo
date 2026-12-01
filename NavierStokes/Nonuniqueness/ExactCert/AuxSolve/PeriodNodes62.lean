/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes50
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1984 to 2015 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1984 ≤ a ≤ 2015`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `50` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds62`: the stored words of the 32 nodes.
* `periodNodeOk_node1984` to `periodNodeOk_node2015`: one node each.
* `periodNodeOk_block62`: the 32 nodes together.

## Relations

The test is `periodNodeOk` of `ExactCert/AuxSolve/PeriodCheck.lean`. The stored words come from
a computation in floating point that is not trusted: a word that is wrong fails the test.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-solve-period.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The stored words of the nodes `1984` to `2015`: four words of 64 bits a node, a node a line. -/
def periodBounds62 : List ℕ := [
  0x0000000000000000, 0x0000000000070a8e, 0x00000000003ee222, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000070651, 0x00000000003ee220, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ce22, 0x00000000003ee220, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069264, 0x00000000003ee220, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000690fd, 0x00000000003ee221, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006e16b, 0x00000000003ee222, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000075829, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000079e48, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000773bc, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006eddb, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000067d2e, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a95e, 0x00000000003ee223, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000007aa01, 0x00000000003ee222, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000009279e, 0x00000000003ee21f, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000a5fde, 0x00000000003ee21b, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000aa582, 0x00000000003ee217, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000009e9ba, 0x00000000003ee212, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000008e1c7, 0x00000000003ee20e, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000089274, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000097e75, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000b1fed, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000c693b, 0x00000000003ee20e, 0x00000000003ee1f4,
  0x0000000000010cb1, 0x00000000000da049, 0x00000000003ee20f, 0x00000000003ee1f4,
  0x0000000000069342, 0x00000000001326da, 0x00000000003ee210, 0x00000000003ee1f4,
  0x00000000001b793f, 0x0000000000280cd7, 0x00000000003ee211, 0x00000000003ee1f4,
  0x0000000000527909, 0x00000000005f0ca1, 0x00000000003ee210, 0x00000000003ee1f4,
  0x0000000000c4702c, 0x0000000000d103c4, 0x00000000003ee20f, 0x00000000003ee1f4,
  0x00000000018c63cf, 0x000000000198f767, 0x00000000003ee20e, 0x00000000003ee1f4,
  0x0000000002c2345f, 0x0000000002cec7f7, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x000000000475c8d6, 0x0000000004825c6e, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x0000000006ac5d6f, 0x0000000006b8f107, 0x00000000003ee20c, 0x00000000003ee1f4,
  0x000000000960d108, 0x00000000096d64a0, 0x00000000003ee20e, 0x00000000003ee1f4]

/-- The node `a = 1984` passes its test. -/
theorem periodNodeOk_node1984 : periodNodeOk periodBounds62 1984 = true := by
  cega

/-- The node `a = 1985` passes its test. -/
theorem periodNodeOk_node1985 : periodNodeOk periodBounds62 1985 = true := by
  cega

/-- The node `a = 1986` passes its test. -/
theorem periodNodeOk_node1986 : periodNodeOk periodBounds62 1986 = true := by
  cega

/-- The node `a = 1987` passes its test. -/
theorem periodNodeOk_node1987 : periodNodeOk periodBounds62 1987 = true := by
  cega

/-- The node `a = 1988` passes its test. -/
theorem periodNodeOk_node1988 : periodNodeOk periodBounds62 1988 = true := by
  cega

/-- The node `a = 1989` passes its test. -/
theorem periodNodeOk_node1989 : periodNodeOk periodBounds62 1989 = true := by
  cega

/-- The node `a = 1990` passes its test. -/
theorem periodNodeOk_node1990 : periodNodeOk periodBounds62 1990 = true := by
  cega

/-- The node `a = 1991` passes its test. -/
theorem periodNodeOk_node1991 : periodNodeOk periodBounds62 1991 = true := by
  cega

/-- The node `a = 1992` passes its test. -/
theorem periodNodeOk_node1992 : periodNodeOk periodBounds62 1992 = true := by
  cega

/-- The node `a = 1993` passes its test. -/
theorem periodNodeOk_node1993 : periodNodeOk periodBounds62 1993 = true := by
  cega

/-- The node `a = 1994` passes its test. -/
theorem periodNodeOk_node1994 : periodNodeOk periodBounds62 1994 = true := by
  cega

/-- The node `a = 1995` passes its test. -/
theorem periodNodeOk_node1995 : periodNodeOk periodBounds62 1995 = true := by
  cega

/-- The node `a = 1996` passes its test. -/
theorem periodNodeOk_node1996 : periodNodeOk periodBounds62 1996 = true := by
  cega

/-- The node `a = 1997` passes its test. -/
theorem periodNodeOk_node1997 : periodNodeOk periodBounds62 1997 = true := by
  cega

/-- The node `a = 1998` passes its test. -/
theorem periodNodeOk_node1998 : periodNodeOk periodBounds62 1998 = true := by
  cega

/-- The node `a = 1999` passes its test. -/
theorem periodNodeOk_node1999 : periodNodeOk periodBounds62 1999 = true := by
  cega

/-- The node `a = 2000` passes its test. -/
theorem periodNodeOk_node2000 : periodNodeOk periodBounds62 2000 = true := by
  cega

/-- The node `a = 2001` passes its test. -/
theorem periodNodeOk_node2001 : periodNodeOk periodBounds62 2001 = true := by
  cega

/-- The node `a = 2002` passes its test. -/
theorem periodNodeOk_node2002 : periodNodeOk periodBounds62 2002 = true := by
  cega

/-- The node `a = 2003` passes its test. -/
theorem periodNodeOk_node2003 : periodNodeOk periodBounds62 2003 = true := by
  cega

/-- The node `a = 2004` passes its test. -/
theorem periodNodeOk_node2004 : periodNodeOk periodBounds62 2004 = true := by
  cega

/-- The node `a = 2005` passes its test. -/
theorem periodNodeOk_node2005 : periodNodeOk periodBounds62 2005 = true := by
  cega

/-- The node `a = 2006` passes its test. -/
theorem periodNodeOk_node2006 : periodNodeOk periodBounds62 2006 = true := by
  cega

/-- The node `a = 2007` passes its test. -/
theorem periodNodeOk_node2007 : periodNodeOk periodBounds62 2007 = true := by
  cega

/-- The node `a = 2008` passes its test. -/
theorem periodNodeOk_node2008 : periodNodeOk periodBounds62 2008 = true := by
  cega

/-- The node `a = 2009` passes its test. -/
theorem periodNodeOk_node2009 : periodNodeOk periodBounds62 2009 = true := by
  cega

/-- The node `a = 2010` passes its test. -/
theorem periodNodeOk_node2010 : periodNodeOk periodBounds62 2010 = true := by
  cega

/-- The node `a = 2011` passes its test. -/
theorem periodNodeOk_node2011 : periodNodeOk periodBounds62 2011 = true := by
  cega

/-- The node `a = 2012` passes its test. -/
theorem periodNodeOk_node2012 : periodNodeOk periodBounds62 2012 = true := by
  cega

/-- The node `a = 2013` passes its test. -/
theorem periodNodeOk_node2013 : periodNodeOk periodBounds62 2013 = true := by
  cega

/-- The node `a = 2014` passes its test. -/
theorem periodNodeOk_node2014 : periodNodeOk periodBounds62 2014 = true := by
  cega

/-- The node `a = 2015` passes its test. -/
theorem periodNodeOk_node2015 : periodNodeOk periodBounds62 2015 = true := by
  cega

/-- The nodes `1984 ≤ a ≤ 2015` pass their tests. -/
theorem periodNodeOk_block62 (a : ℕ) (h₁ : 1984 ≤ a) (h₂ : a < 2016) :
    periodNodeOk periodBounds62 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1984, periodNodeOk_node1985, periodNodeOk_node1986, periodNodeOk_node1987,
    periodNodeOk_node1988, periodNodeOk_node1989, periodNodeOk_node1990, periodNodeOk_node1991,
    periodNodeOk_node1992, periodNodeOk_node1993, periodNodeOk_node1994, periodNodeOk_node1995,
    periodNodeOk_node1996, periodNodeOk_node1997, periodNodeOk_node1998, periodNodeOk_node1999,
    periodNodeOk_node2000, periodNodeOk_node2001, periodNodeOk_node2002, periodNodeOk_node2003,
    periodNodeOk_node2004, periodNodeOk_node2005, periodNodeOk_node2006, periodNodeOk_node2007,
    periodNodeOk_node2008, periodNodeOk_node2009, periodNodeOk_node2010, periodNodeOk_node2011,
    periodNodeOk_node2012, periodNodeOk_node2013, periodNodeOk_node2014, periodNodeOk_node2015]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
