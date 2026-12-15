/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Upstream.PDEAtlas.Analysis.Integration.CellChains

/-!
# Kernel checks of the steps of a chain, one theorem a step

`chain_steps chain check i n` adds, for `i ≤ k < i + n`, the theorems

`chain_step_k : check (chain.drop k) = true`,

each by `decide +kernel`, and the theorem

`chain_steps_i : List.Forall (fun k ↦ check (chain.drop k) = true) (List.range' i n)`.

The check of a step reads the first rows of the suffix `chain.drop k`, as
`chainStepOk cell` of `PDE.Analysis` does.

The kernel checks the declarations of a module one after the other, so the steps of a long chain
are checked in parts, in modules that do not import each other and that Lake builds side by side;
`PDE.Analysis.forall_lt_add_of_forall_range'` joins the parts. Each step is a theorem of its own,
since the kernel checks a long conjunction of evaluations in one declaration more slowly than its
parts one by one.
-/

open Lean Elab Command PDE.Analysis

namespace HolderConstants

/-- `chain_steps chain check i n` checks the steps `i ≤ k < i + n` of the chain `chain` with the
check `check` of a step in the kernel, one theorem `chain_step_k` a step, and gathers them in
`chain_steps_i : List.Forall (fun k ↦ check (chain.drop k) = true) (List.range' i n)`. -/
elab "chain_steps " chain:ident ppSpace check:term:max ppSpace i:num ppSpace n:num : command => do
  let (i, n) := (i.getNat, n.getNat)
  if n = 0 then throwError "chain_steps: no step to check"
  let base := chain.getId
  let mut steps : Array Ident := #[]
  for k in [i:i + n] do
    let name := mkIdent (base.appendAfter s!"_step_{k}")
    -- the kernel evaluates the cell check of one step, with no limit of heartbeats
    withScope (fun s ↦ { s with opts := maxHeartbeats.set s.opts 0 }) <| elabCommand (← `(command|
      theorem $name : $check (List.drop $(Syntax.mkNumLit (toString k)) $chain) = true := by
        decide +kernel))
    steps := steps.push name
  let part := mkIdent (base.appendAfter s!"_steps_{i}")
  let proof ← if h : steps.size = 1 then `($(steps[0])) else `(⟨$steps,*⟩)
  elabCommand (← `(command|
    theorem $part : List.Forall (fun k ↦ $check (List.drop k $chain) = true)
        (List.range' $(Syntax.mkNumLit (toString i)) $(Syntax.mkNumLit (toString n))) :=
      $proof))

end HolderConstants
