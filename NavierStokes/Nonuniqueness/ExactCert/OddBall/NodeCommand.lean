/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Programs
public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeWordPrograms
public import CAS.Numerics.Tactic
public meta import Upstream.SymLean.Numerics.KernelLiteral
public meta import FloatLib.Util.Declaration

/-!
# The checks of a node of the rule with 64 panels, and the command of a node module

## Motivation

The ball family of the raw residual columns of the odd family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) checks the programs of `Programs.lean` at the `2048` nodes
of the radial rule with `64` panels. Which closed statements does the kernel check at the node
`i` of the panel `p`, and how does a node module get the numbers that they compare with?

## The idea

The node is `r = 32 u / v` with `u = gramNodeU p i`, `v = gramNodeV 64 i`, and its words are
`ballWords u v`, which the kernel computes in a fraction of a second, so no check needs a
literal of words. The six checks of a node are `groupCheck` for the five groups of columns and
`outputCheck` for the five blocks, at these `u`, `v` and words.

The scale of the programs is `nodeShift p`: `8` in the first panel, `0` elsewhere. In the first
panel (`r < 1/2`) the table part of a column grows like `1 / r` towards the origin, and the
rows of the columns fit the kernel only after a division by `2^8`; measured in the kernel at
the first node, `r = 6.8·10⁻⁴`: the largest entry of a row is then between `1/8` and `1/4`,
against the limit `1/2`. A panel whose rows do not fit at this scale runs at a scale of its own
through the command `oball_node_at` (`ScaledNodeCommand.lean`); `familyShift`
(`FamilyShift.lean`) is the scale of every panel.

Each check compares a large number with a literal. The literal cannot come from compiled code:
the interpreter is far slower than the kernel on the row program. So a node module takes it
from the kernel's own evaluator (`kernel_nat%`), which runs the program once while the
definition is elaborated, and the check then runs it a second time. The literal is data: only
the check is a statement.

## Main results

* `nodeShift p`: the scale of the panel `p`.
* `ballGroupTables`, `ballGroupCheck`, `ballNodeOutputs`, `ballOutputCheck`: the programs of
  `Programs.lean` at the node `i` of the panel `p` (definitions only; one example, the November
  data, every node of the rule with `64` panels).
* The command `oball_node p i`: the five literals of the table rows with their checks, the
  literal of the outputs with its check.

## Relations

`groupTables`, `groupCheck`, `nodeOutputs`, `outputCheck` (`Programs.lean`); `ballWords`
(`Exact/OddBall/NodeWordPrograms.lean`); `gramNodeU`, `gramNodeV` (`Ball/QGram/RadialNodes.lean`,
for any number of panels); SymLean's `kernel_nat%` (staged,
`Upstream/SymLean/Numerics/KernelLiteral.lean`) and `cega`. The node modules are written by
`Computation/Exact/generate-odd-ball.py`.

## What stays open

Nothing here proves anything about the integrals. A node of the ball can fail a check (a guard
or a cap of the row program or of the node kernel): the module of that node then does not
build. Its panel then runs at another scale (`ScaledNodeCommand.lean`).
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- The scale of the programs in the panel `p` of the rule with `64` panels: the fields are
divided by `2^8` in the first panel and are as they are in the others. -/
def nodeShift (p : ℕ) : ℕ := cond (Nat.beq p 0) 8 0

/-- The fifteen table rows of the columns `5 g, …, 5 g + 4` at the node `i` of the panel `p` of
the rule with `64` panels, at the scale of the panel, side by side. -/
def ballGroupTables (p i g : ℕ) : ℕ :=
  groupTables (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i) (gramNodeV 64 i)
    (nodeShift p) g

/-- The check of the columns `5 g, …, 5 g + 4` at the node `i` of the panel `p` of the rule
with `64` panels against the literal `tab` of their table rows. -/
def ballGroupCheck (p i g tab : ℕ) : Bool :=
  groupCheck (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i) (gramNodeV 64 i)
    (nodeShift p) g tab

/-- The outputs of the five blocks at the node `i` of the panel `p` of the rule with `64`
panels, for the stored table rows `tabs g` of the five groups. -/
def ballNodeOutputs (p i : ℕ) (tabs : ℕ → ℕ) : ℕ :=
  nodeOutputs (gramNodeU p i) (gramNodeV 64 i) (nodeShift p) tabs

/-- The check of the outputs of the five blocks at the node `i` of the panel `p` of the rule
with `64` panels against the literal `out`. -/
def ballOutputCheck (p i : ℕ) (tabs : ℕ → ℕ) (out : ℕ) : Bool :=
  outputCheck (gramNodeU p i) (gramNodeV 64 i) (nodeShift p) tabs out

/-! ### The command of a node -/

public meta section

open Lean in
/-- `oball_node p i` adds, for the node `i` of the panel `p` of the rule with `64` panels: for
each group `g < 5` the literal `oballTabP{p}N{i}G{g}` of the fifteen table rows of the columns
`5 g, …, 5 g + 4`, computed by the kernel's evaluator during elaboration, and its kernel check
`oballGroupP{p}N{i}G{g}` (`ballGroupCheck`: the checks of the row programs, the sums of the
rows, the rows against the literal); the function `oballTabsP{p}N{i}` of the five literals; the
literal `oballOutP{p}N{i}` of the outputs of the five blocks on these rows and its kernel check
`oballOutputP{p}N{i}` (`ballOutputCheck`: the outputs against the literal, the five flags, and
the guard of the entry rows).
The node modules of `Computation/Exact/generate-odd-ball.py` consist of this command. -/
macro "oball_node " p:num i:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let node : String := "P" ++ toString pv ++ "N" ++ toString iv
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let tab (g : ℕ) : Ident := name ("oballTab" ++ node ++ "G" ++ toString g)
  let grp (g : ℕ) : Ident := name ("oballGroup" ++ node ++ "G" ++ toString g)
  let tabs := name ("oballTabs" ++ node)
  let out := name ("oballOut" ++ node)
  let chk := name ("oballOutput" ++ node)
  let place : String := "node `" ++ toString iv ++ "` of panel `" ++ toString pv ++ "`"
  let mut cmds : Array Syntax := #[]
  for g in [0, 1, 2, 3, 4] do
    let gs := Syntax.mkNumLit (toString g)
    let doc := FloatLib.Floats.ExecFloat.generatedDoc
      (" The fifteen table rows of the columns `" ++ toString (5 * g) ++ "` to `" ++
        toString (5 * g + 4) ++ "` at " ++ place ++ ", side by side. ")
    let c₁ ← `($doc:docComment
      noncomputable def $(tab g) : ℕ := kernel_nat% (ballGroupTables $p $i $gs))
    let c₂ ← `(
      /-- At the panel `p` and the node `i` of `oball_node`, the row program of the five columns
      of the group and of the eigenfunction passes its checks, the sums of the fifteen table
      rows pass their test, and the rows are the stored literal (`ballGroupCheck`). -/
      theorem $(grp g) : ballGroupCheck $p $i $gs $(tab g) = true := by
        cega [fast])
    cmds := (cmds.push c₁).push c₂
  let doc := FloatLib.Floats.ExecFloat.generatedDoc
    (" The stored table rows of the five groups of columns at " ++ place ++ ". ")
  let c₃ ← `($doc:docComment
    noncomputable def $tabs (g : ℕ) : ℕ :=
      List.getD [$(tab 0), $(tab 1), $(tab 2), $(tab 3), $(tab 4)] g 0)
  let doc := FloatLib.Floats.ExecFloat.generatedDoc
    (" The outputs of the five blocks of the node kernel at " ++ place ++ ", side by side. ")
  let c₄ ← `($doc:docComment
    noncomputable def $out : ℕ := kernel_nat% (ballNodeOutputs $p $i $tabs))
  let c₅ ← `(
    /-- At the panel `p` and the node `i` of `oball_node`, the outputs of the five blocks of the
    node kernel on the stored table rows are the stored literal, and the flag of each block is
    `1`: every guard of the node passes (`ballOutputCheck`). -/
    theorem $chk : ballOutputCheck $p $i $tabs $out = true := by
      cega [fast])
  cmds := ((cmds.push c₃).push c₄).push c₅
  return ⟨mkNullNode cmds⟩

end

end NavierStokes.Nonuniqueness.Exact.OddBall
