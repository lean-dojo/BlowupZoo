/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeCommand
public meta import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeCommand

/-!
# The checks of a node of the rule with 64 panels at a given scale

## Motivation

The ball family of the raw residual columns of the odd family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) runs the programs of `Programs.lean` on fields divided by
`2^s`. The command `oball_node` of `NodeCommand.lean` fixes the scale of a panel (`8` in the
first panel, `0` elsewhere). At the scale `0` the group check is false at nodes of the panel
`37`: the part of a table row of the column `0` that the cut to the window `399` drops is
larger than its cap of `2^10` units of `2^(-48)` there. Which statements does the kernel check
at a node when the scale is chosen for the node module?

## The idea

The cap is on the row of the weighted table divided by `2^s`, so a larger scale brings the
dropped part under the cap, and the node theorem holds at every scale (the errors of the
fields grow by `2^s`). The checks of a node are the checks of `NodeCommand.lean` with the scale
as an argument: `groupCheck` for the five groups of columns and `outputCheck` for the five
blocks at the node `r = 32 u / v`, `u = gramNodeU p i`, `v = gramNodeV 64 i`, with its words
`ballWords u v`. A node module of a panel whose scale is not that of `nodeShift` consists of
the command `oball_node_at s p i`.

## Main results

* `scaledGroupTables`, `scaledGroupCheck`, `scaledNodeOutputs`, `scaledOutputCheck`: the
  programs of `Programs.lean` at the node `i` of the panel `p` at the scale `s` (definitions
  only; one example, the November data, every node of the rule with `64` panels, every scale).
* The command `oball_node_at s p i`: the five literals of the table rows with their checks,
  the literal of the outputs with its check, at the scale `s`.

## Relations

`groupTables`, `groupCheck`, `nodeOutputs`, `outputCheck` (`Programs.lean`); `ballWords`
(`Exact/OddBall/NodeWordPrograms.lean`); `gramNodeU`, `gramNodeV`. The definitions
`ballGroupTables`, `ballGroupCheck`, `ballNodeOutputs`, `ballOutputCheck` of `NodeCommand.lean`
are the cases `s = nodeShift p`, and the command `oball_node p i` is `oball_node_at` at that
scale; they stay because the node modules of the other panels consist of `oball_node`. The
scale of every panel of the family is `familyShift` (`FamilyShift.lean`).

## What stays open

Nothing here proves anything about the integrals. The two commands can be united when no node
module is being built.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- The fifteen table rows of the columns `5 g, …, 5 g + 4` at the node `i` of the panel `p` of
the rule with `64` panels, at the scale `s`, side by side. -/
def scaledGroupTables (s p i g : ℕ) : ℕ :=
  groupTables (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i) (gramNodeV 64 i) s g

/-- The check of the columns `5 g, …, 5 g + 4` at the node `i` of the panel `p` of the rule
with `64` panels, at the scale `s`, against the literal `tab` of their table rows. -/
def scaledGroupCheck (s p i g tab : ℕ) : Bool :=
  groupCheck (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i) (gramNodeV 64 i) s g
    tab

/-- The outputs of the five blocks at the node `i` of the panel `p` of the rule with `64`
panels, at the scale `s`, for the stored table rows `tabs g` of the five groups. -/
def scaledNodeOutputs (s p i : ℕ) (tabs : ℕ → ℕ) : ℕ :=
  nodeOutputs (gramNodeU p i) (gramNodeV 64 i) s tabs

/-- The check of the outputs of the five blocks at the node `i` of the panel `p` of the rule
with `64` panels, at the scale `s`, against the literal `out`. -/
def scaledOutputCheck (s p i : ℕ) (tabs : ℕ → ℕ) (out : ℕ) : Bool :=
  outputCheck (gramNodeU p i) (gramNodeV 64 i) s tabs out

/-! ### The command of a node at a given scale -/

public meta section

open Lean in
/-- `oball_node_at s p i` adds, for the node `i` of the panel `p` of the rule with `64` panels
and the scale `s`: for each group `g < 5` the literal `oballTabP{p}N{i}G{g}` of the fifteen
table rows of the columns `5 g, …, 5 g + 4`, computed by the kernel's evaluator during
elaboration, and its kernel check `oballGroupP{p}N{i}G{g}` (`scaledGroupCheck`); the function
`oballTabsP{p}N{i}` of the five literals; the literal `oballOutP{p}N{i}` of the outputs of the
five blocks on these rows and its kernel check `oballOutputP{p}N{i}` (`scaledOutputCheck`). The
names are those of `oball_node`, which is the case of the scale `nodeShift p`. -/
macro "oball_node_at " s:num p:num i:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let node : String := "P" ++ toString pv ++ "N" ++ toString iv
  let name (t : String) : Ident := mkIdent (Name.mkSimple t)
  let tab (g : ℕ) : Ident := name ("oballTab" ++ node ++ "G" ++ toString g)
  let grp (g : ℕ) : Ident := name ("oballGroup" ++ node ++ "G" ++ toString g)
  let tabs := name ("oballTabs" ++ node)
  let out := name ("oballOut" ++ node)
  let chk := name ("oballOutput" ++ node)
  let place : String := "node `" ++ toString iv ++ "` of panel `" ++ toString pv ++
    "`, at the scale `" ++ toString s.getNat ++ "`"
  let mut cmds : Array Syntax := #[]
  for g in [0, 1, 2, 3, 4] do
    let gs := Syntax.mkNumLit (toString g)
    let doc := FloatLib.Floats.ExecFloat.generatedDoc
      (" The fifteen table rows of the columns `" ++ toString (5 * g) ++ "` to `" ++
        toString (5 * g + 4) ++ "` at " ++ place ++ ", side by side. ")
    let c₁ ← `($doc:docComment
      noncomputable def $(tab g) : ℕ := kernel_nat% (scaledGroupTables $s $p $i $gs))
    let c₂ ← `(
      /-- At the scale `s`, the panel `p` and the node `i` of `oball_node_at`, the row program
      of the five columns of the group and of the eigenfunction passes its checks, the sums of
      the fifteen table rows pass their test, and the rows are the stored literal
      (`scaledGroupCheck`). -/
      theorem $(grp g) : scaledGroupCheck $s $p $i $gs $(tab g) = true := by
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
    noncomputable def $out : ℕ := kernel_nat% (scaledNodeOutputs $s $p $i $tabs))
  let c₅ ← `(
    /-- At the scale `s`, the panel `p` and the node `i` of `oball_node_at`, the outputs of the
    five blocks of the node kernel on the stored table rows are the stored literal, and the
    flag of each block is `1`: every guard of the node passes (`scaledOutputCheck`). -/
    theorem $chk : scaledOutputCheck $s $p $i $tabs $out = true := by
      cega [fast])
  cmds := ((cmds.push c₃).push c₄).push c₅
  return ⟨mkNullNode cmds⟩

end

end NavierStokes.Nonuniqueness.Exact.OddBall
