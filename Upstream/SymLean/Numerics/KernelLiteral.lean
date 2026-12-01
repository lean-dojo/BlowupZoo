/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public meta import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars

/-!
# Natural-number literals computed by the kernel's evaluator

## Motivation

A certificate computes a large packed row once and several later checks read it. A kernel check
keeps what it computes only until its declaration ends, so each of the later checks would form
the row again. How can the row be stored without compiled code and without a data file?

## The idea

`kernel_nat% t` reduces the closed natural-number term `t` with the kernel's evaluator while
the declaration is elaborated and stands for the resulting raw literal. The evaluator is the
one that checks `decide +kernel`, so a program written for the kernel runs at its kernel speed;
compiled code and the interpreter are not involved. The literal is data and establishes no
claim: an equation between `t` and the literal has to be proved, for instance by
`decide +kernel` on `Nat.beq t literal`, and that proof runs the evaluator a second time.

## Main results

* `kernel_nat% t` (all closed terms of type `ℕ` that the kernel reduces to a literal): the term
  elaborator.

## Relations

`computed_nat%` and `nat_literal%` of `CAS/Numerics/` produce the literal with compiled code
(or with the interpreter when the producers are not compiled) and store it for compiled code
too. `CAS.Tactic.KernelReadBack.kernelWhnf` runs the same evaluator for the exact tactics.

## What stays open

The allocations of the evaluator advance the heartbeat counter of the elaborating thread, so a
very long evaluation can need `set_option maxHeartbeats` on its declaration. A row of
BlowupZoo's certificate of (4.71) of Hou, Wang and Yang outside the ball, a literal of 4.3
megabits whose evaluation and comparison take about 21 s together, stays below 50,000 of the
default 200,000. A definition whose body is a large literal should be `noncomputable`, so that
the compiler does not write the literal into its output.
-/

public meta section

namespace CAS.Numerics

open Lean Elab Term Meta

/-- `kernel_nat% t` is the literal value of the closed natural-number term `t`, computed by the
kernel's evaluator during elaboration. -/
syntax (name := kernelNat) "kernel_nat% " term:max : term

/-- Elaborate `kernel_nat% t` to the raw literal that the kernel reduces `t` to. -/
@[term_elab kernelNat]
def elabKernelNat : TermElab := fun stx _ ↦ do
  match stx with
  | `(kernel_nat% $term) => do
      let e ← elabTermEnsuringType term (mkConst ``Nat)
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar || e.hasFVar then
        throwError "kernel_nat%: the term is not closed"
      match Lean.Kernel.whnf (← getEnv) {} e with
      | .ok (.lit (.natVal n)) => return mkRawNatLit n
      | .ok _ => throwError "kernel_nat%: the kernel did not reduce the term to a literal"
      | .error err =>
          throwError "kernel_nat%: the kernel evaluator failed: {err.toMessageData (← getOptions)}"
  | _ => throwUnsupportedSyntax

end CAS.Numerics
