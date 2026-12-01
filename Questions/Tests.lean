/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Questions.Answers

/-!
# Tests of the questions and the tags

## Motivation

`Questions.Answers` is a small mechanism that many modules rely on. These tests fix its
behaviour: what a tag accepts, what it refuses, which links the command computes, and what the
command `recovers` accepts and refuses.

## The idea

A toy chain of four statements about a property `Holds` of natural numbers is tagged. `general`
is used by `special` directly and by `far` through the untagged `middle`, so the command must
show a direct link and an indirect one. A fifth statement, `tool`, is a fact about numbers that
carries the scope word `lemma`, and a sixth, `conditional`, rests on a hypothesis that the tests
leave open and names it after `assuming`. A question whose name is no Lean identifier is declared
with a string, and two declarations are tagged after they were made: `late` of this file and a
theorem of an imported module. The statements of `special` and `far` are then proved again with
`recovers`, and four wrong uses of that command are tried. Every expected message is checked
with `#guard_msgs`, so a change of behaviour fails the build.

## Main results

No theorem of interest. The file checks: a tag with an undeclared question is an error; a tag
with a word that is no scope is an error; a tag with an empty hypothesis after `assuming` is an
error; a question cannot be declared twice; a declaration cannot be tagged twice; a tag can be
given after the declaration, also for a declaration of an imported module; `#questions` lists
the tagged declarations of a question with the hypothesis of a conditional one and the direct
and the indirect links, and the statements that were proved again with what their new proofs
rest on; the record of `#questions_json` has the hypothesis of a conditional tag, and null for
another; `recovers` refuses a name that is no theorem, a proof of another statement, a proof that
uses the theorem itself (directly or through another declaration) and a proof with a hole, which
rests on the axiom `sorryAx`.

## Relations

Tests `Questions.Answers`. Nothing uses this module.

## What stays open

The JSON command itself is not run here, because it writes a file; the record that it writes,
`Questions.record`, is checked for two tags. `scripts/NavierStokesRelations.lean` runs it.
-/

namespace Questions.Tests

register_question first "Does the property hold?"
register_question second "Does it hold at particular numbers?"
register_question "third-question" "Can a name have a hyphen?"

/-- error: the question `first` is declared already -/
#guard_msgs in
register_question first "Again?"

/-- The property of the tests: a natural number is at most itself. -/
def Holds (n : Nat) : Prop := n ≤ n

/-- The general statement. -/
@[answers first : all]
theorem general (n : Nat) : Holds n := Nat.le_refl n

/-- A special case, proved from the general statement. -/
@[answers first second : example]
theorem special : Holds 0 := general 0

/-- An untagged step. -/
theorem middle (n : Nat) : Holds (n + 1) := general (n + 1)

/-- A statement that reaches the general one through the untagged step only. -/
@[answers second : family]
theorem far (n : Nat) : Holds (n + 1 + 1) := middle (n + 1)

/-- A general fact about numbers: it does not mention the property. -/
@[answers first : lemma]
theorem tool (n : Nat) : n ≤ n + 1 := Nat.le_succ n

/-- A statement from a hypothesis that the tests leave open, which its tag names. -/
@[answers second : family assuming "a step from each number to the next"]
theorem conditional (step : ∀ n, Holds n → Holds (n + 1)) (n : Nat) : Holds (n + 1) :=
  step n (general n)

/-- error: the hypothesis after `assuming` is empty -/
#guard_msgs in
@[answers first : all assuming " "]
theorem emptyHypothesis : Holds 4 := general 4

/-- A statement that is tagged after it is made, with the question whose name is a string. -/
theorem late : Holds 3 := far 1

attribute [answers "third-question" second : example] late

-- A theorem of an imported module can be tagged too.
attribute [answers "third-question" : lemma] Nat.le_refl

/--
error: `Questions.Tests.general` has a tag `answers` already; one tag names all its questions
-/
#guard_msgs in
attribute [answers second : all] general

/--
error: `third` is no declared question; the declared questions are [first, second, third-question]
-/
#guard_msgs in
@[answers third : all]
theorem unknownQuestion : Holds 2 := general 2

/-- The statement of `special`, proved again from the general statement. -/
recovers special := general 0

/-- The statement of `far`, proved again through the untagged step. -/
recovers far := fun n => middle (n + 1)

/-- error: `Questions.Tests.Holds` is no theorem -/
#guard_msgs in
recovers Holds := fun n => n ≤ n

/-- error: the proof uses `Questions.Tests.special` itself -/
#guard_msgs in
recovers special := special

/--
error: the proof uses `Questions.Tests.general` itself, through `Questions.Tests.middle`
-/
#guard_msgs in
recovers general := by
  intro n
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k => exact middle k

/-- error: the proof rests on the axiom `sorryAx` -/
#guard_msgs in
recovers special := sorryAx _ false

/--
error: Type mismatch
  general 1
has type
  Holds 1
but is expected to have type
  Holds 0
-/
#guard_msgs in
recovers special := general 1

/-- error: <input>:1:16: expected 'all', 'construction', 'example', 'family' or 'lemma' -/
#guard_msgs in
run_cmd do
  let _ ← Lean.ofExcept <|
    Lean.Parser.runParserCategory (← Lean.getEnv) `attr "answers first : most"
  pure ()

/--
info: first: Does the property hold?
  Questions.Tests.general (all)
    uses Nat.le_refl (direct)
  Questions.Tests.special (one example)
    uses Questions.Tests.general (direct)
  Questions.Tests.tool (general lemma)
second: Does it hold at particular numbers?
  Questions.Tests.special (one example)
    uses Questions.Tests.general (direct)
  Questions.Tests.far (family)
    uses Questions.Tests.general
  Questions.Tests.conditional (family, assuming a step from each number to the next)
    uses Questions.Tests.general (direct)
  Questions.Tests.late (one example)
    uses Questions.Tests.far (direct)
third-question: Can a name have a hyphen?
  Questions.Tests.late (one example)
    uses Questions.Tests.far (direct)
  Nat.le_refl (general lemma)
proved again in Questions.Tests: Questions.Tests.special
    from Questions.Tests.general (direct)
proved again in Questions.Tests: Questions.Tests.far
    from Questions.Tests.general
-/
#guard_msgs in
#questions

/--
info: second: Does it hold at particular numbers?
  Questions.Tests.special (one example)
    uses Questions.Tests.general (direct)
  Questions.Tests.far (family)
    uses Questions.Tests.general
  Questions.Tests.conditional (family, assuming a step from each number to the next)
    uses Questions.Tests.general (direct)
  Questions.Tests.late (one example)
    uses Questions.Tests.far (direct)
-/
#guard_msgs in
#questions second

-- The record of `#questions_json` for a tag without a hypothesis and for one with a hypothesis.
/--
info: [{"uses": [{"name": "Nat.le_refl", "direct": true}],
  "scope": "all",
  "questions": ["first"],
  "name": "Questions.Tests.general",
  "module": "Questions.Tests",
  "kind": "theorem",
  "assuming": null},
 {"uses": [{"name": "Questions.Tests.general", "direct": true}],
  "scope": "family",
  "questions": ["second"],
  "name": "Questions.Tests.conditional",
  "module": "Questions.Tests",
  "kind": "theorem",
  "assuming": "a step from each number to the next"}]
-/
#guard_msgs in
run_cmd do
  let some (.arr answers) := ((Questions.record (← Lean.getEnv)).getObjVal? "answers").toOption
    | throwError "the record has no answers"
  let names := [Lean.Json.str "Questions.Tests.general", .str "Questions.Tests.conditional"]
  let shown := answers.filter fun answer => names.contains (answer.getObjValD "name")
  Lean.logInfo ((Lean.Json.arr shown).pretty 80)

/--
info: third-question: Can a name have a hyphen?
  Questions.Tests.late (one example)
    uses Questions.Tests.far (direct)
  Nat.le_refl (general lemma)
-/
#guard_msgs in
#questions "third-question"

/-- error: `fourth` is no declared question -/
#guard_msgs in
#questions fourth

end Questions.Tests
