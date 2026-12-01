/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Constants.Propagate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the web of constants

## Motivation

`Constants.Web` and `Constants.Propagate` read statements, compute a fixpoint and add theorems.
These tests fix what they accept, what they refuse, which values they compute and which theorems
they prove, on an invented example that contains no mathematics of any paper.

## The idea

Three invented quantities form a chain: `toyA = 1/5`, `toyB = 2 toyA + 1/10` and
`toyC = 1 - toyB/4`. The constant `toy.a` has the proved value `1/4`. The derivation `toyB_le`
gives `toy.b` from `toy.a`; the derivation `toyC_ge` gives the lower bound `toy.c` from `toy.b`
with a free parameter `p > 0` whose best choice is `p = 1`; `toyG_le` needs the closed value
`toyA ≤ 1/2`, which the monotonicity of `toy.a` gives from `1/4`; `toyN_gt` gives `toy.n`, a
lower bound for numbers of steps registered as a predicate, with that predicate unfolded in its
conclusion, under an invented hypothesis (`assuming`). The condition `toy.order` asks for the
bound of `toy.b` to stay below the bound of `toy.c`; the condition `toy.room` says the same with
a conclusion that has binders of its own, which the reading must not take for hypotheses. Two
constants without a meaning in Lean, `toy.d` (printed `3`, estimated `2.9`) and `toy.e` (its
square on paper, and a value chosen for a check, which no computation uses), and a printed
condition test the relations that are never certified. Every expected message is checked with
`#guard_msgs`, so a change of behaviour fails the build.

## Main results

No theorem of interest. The file checks that a constant cannot be registered twice; that the
attributes refuse an unknown constant, a constant without meaning in Lean, a statement that is
no bound, a hypothesis that is neither a bound nor a relation, a theorem that rests on `sorryAx`,
a condition without meaning in Lean and a conclusion that is not the condition; that a tag of a
theorem whose certificate ran as compiled code (the fast certificate profile) is left out with a
message, and that the propagation proves its side conditions in the kernel when the option of
that profile is set; the table of
`#constants` before and after `propagate_constants`, with `toy.b ≤ 3/5`, `toy.c ≥ 17/20` (at
`p = 1`), `toy.g ≤ 1/4`, `toy.n ≥ 50/3` and the conditions `toyB < toyC` and `toy.room` with
margin `1/4`; that these theorems rest on the standard axioms only (`#constants_axioms`); that a
second `propagate_constants` proves nothing new; the changes of `#constants_whatif toy.a := 1/8`
before the propagation and of `#constants_whatif toy.a := 1/2` after it, which computes the
proved values that rest on `toy.a` again; and part of the record of `#constants_json`.

## Relations

Tests `Constants.Web` and `Constants.Propagate`. Nothing uses this module.

## What stays open

The record is checked through `Constants.record` on three fields; the command `#constants_json`
itself writes a file and is not run here.
-/

-- The tests run `#`-commands on purpose.
set_option linter.hashCommand false

namespace Constants.Tests

/-- The first invented quantity. -/
noncomputable def toyA : ℝ := 1 / 5

/-- The second invented quantity: twice the first and a tenth. -/
noncomputable def toyB : ℝ := 2 * toyA + 1 / 10

/-- The third invented quantity: one minus a quarter of the second. -/
noncomputable def toyC : ℝ := 1 - toyB / 4

/-- An invented property of a number of steps `J`: `J` steps of size `toyB` pass `10`. -/
def toyNeeds (J : ℕ) : Prop := 10 < (J : ℝ) * toyB

register_constant toy.a "an invented quantity" upper := toyA
register_constant toy.b "twice toy.a and a tenth" upper unit "1" := toyB
register_constant toy.c "one minus a quarter of toy.b" lower := toyC
register_constant toy.g "the square of toy.a" upper := toyA * toyA
register_constant toy.d "a quantity that only a paper bounds" upper
register_constant toy.e "the square of toy.d, on paper" upper
register_constant toy.n "a lower bound for every number of steps that toyNeeds" lower
  assuming "an invented hypothesis" := fun v ↦ ∀ J : ℕ, toyNeeds J → v < J
register_condition toy.order "the bound of toy.b stays below the bound of toy.c" := toyB < toyC
register_condition toy.room "toy.b stays below toy.c with room t, for every t > 0"
  := ∀ t : ℝ, 0 < t → toyB < toyC + t
register_condition toy.printed "toy.d times toy.b stays below two, on paper"

/-- error: the constant `toy.a` is registered already -/
#guard_msgs in
register_constant toy.a "again" upper := toyA

constant_source toy.a "invented for the tests, (1.1)"
constant_source toy.d "invented for the tests, (2.1)" printed := 3
constant_source toy.d "an invented estimate" estimated := 2.9
constant_source toy.e "an invented check" chosen := 9

/-- The proved value `1/4` of `toy.a`. -/
@[bounds toy.a] theorem toyA_le : toyA ≤ 1 / 4 := by norm_num [toyA]

/-- `toy.b` from `toy.a`: `toyB ≤ 2 x + 1/10` for every upper bound `x` of `toyA`. -/
@[derives toy.b] theorem toyB_le (x : ℝ) (hx : toyA ≤ x) : toyB ≤ 2 * x + 1 / 10 := by
  unfold toyB
  linarith

/-- `toy.c` from `toy.b`, with a free parameter: `1 - (p - 1)²/p - y/4 ≤ toyC` for every upper
bound `y` of `toyB` and every `p > 0`. The best choice is `p = 1`. -/
@[derives toy.c] theorem toyC_ge (y p : ℝ) (hy : toyB ≤ y) (hp : 0 < p) :
    1 - (p - 1) ^ 2 / p - y / 4 ≤ toyC := by
  have h : 0 ≤ (p - 1) ^ 2 / p := div_nonneg (sq_nonneg _) hp.le
  unfold toyC
  linarith

/-- `toy.g` from the closed value `toyA ≤ 1/2` of `toy.a`. -/
@[derives toy.g] theorem toyG_le (h : toyA ≤ 1 / 2) : toyA * toyA ≤ 1 / 4 := by
  have h0 : 0 ≤ toyA := by norm_num [toyA]
  nlinarith

/-- The condition `toy.order`: the bound `y` of `toyB` below the bound `z` of `toyC` gives
`toyB < toyC`. -/
@[closes toy.order] theorem toy_order (y z : ℝ) (hy : toyB ≤ y) (hz : z ≤ toyC) (h : y < z) :
    toyB < toyC := by
  linarith

/-- The condition `toy.room`, whose conclusion has binders of its own: the closing side is
`y ≤ z`, not `0 < t`. -/
@[closes toy.room] theorem toy_room (y z : ℝ) (hy : toyB ≤ y) (hz : z ≤ toyC) (h : y ≤ z) :
    ∀ t : ℝ, 0 < t → toyB < toyC + t := by
  intro t ht
  linarith

/-- `toy.n` from `toy.b`, with the predicate of `toy.n` unfolded in the conclusion. -/
@[derives toy.n] theorem toyN_gt (y : ℝ) (hy : toyB ≤ y) (hpos : 0 < y) :
    ∀ J : ℕ, toyNeeds J → 10 / y < J := by
  intro J hJ
  unfold toyNeeds at hJ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  rw [div_lt_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hy hJ0]

printed_derivation toy.e "invented for the tests, (2.2)" (u : toy.d) := u ^ 2
printed_condition toy.printed "invented for the tests, (2.3)" (u : toy.d) (y : toy.b) : u * y < 2

/-! ## What the attributes refuse -/

/-- error: `toy.nope` is no registered constant; declare it with `register_constant` -/
#guard_msgs in
@[bounds toy.nope] theorem unknownBound : toyA ≤ 1 := by norm_num [toyA]

/-- error: the constant `toy.d` has no meaning in Lean, so no theorem bounds it -/
#guard_msgs in
@[bounds toy.d] theorem paperBound : toyA ≤ 1 := by norm_num [toyA]

/-- error: `Constants.Tests.wrongBound` is no bound of `toy.b`:
its statement is not `toy.b.holds v` for a closed real `v` -/
#guard_msgs in
@[bounds toy.b] theorem wrongBound : toyA ≤ 1 := by norm_num [toyA]

/-- error: `Constants.Tests.setHypothesis`: the hypothesis
  x ∈ Set.Icc 0 1
is neither a bound of a registered constant nor a relation between real numbers -/
#guard_msgs in
@[derives toy.b] theorem setHypothesis (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    toyB ≤ toyB + x ^ 2 := by
  nlinarith [sq_nonneg x, hx.1]

/--
error: `Constants.Tests.sorryBound` rests on [sorryAx], beyond propext, Classical.choice and Quot.sound
---
error: declaration uses `sorry`
-/
#guard_msgs in
@[bounds toy.a] theorem sorryBound : toyA ≤ 1 / 8 := by sorry

/--
error: the condition `toy.printed` has no meaning in Lean, so no theorem makes it hold: give it one (`register_condition toy.printed "…" := Q`), or record a printed condition with `printed_condition`
-/
#guard_msgs in
@[closes toy.printed] theorem paperClose (y : ℝ) (hy : toyB ≤ y) (h : y < 1) : toyB < 1 := by
  linarith

/--
error: the conclusion of `Constants.Tests.otherClose` is not the condition `toy.order`, that is `toy.order.holds`:
  toyB < 1
-/
#guard_msgs in
@[closes toy.order] theorem otherClose (y : ℝ) (hy : toyB ≤ y) (h : y < 1) : toyB < 1 := by
  linarith

/-! ## Propagation -/

/--
info: constants:
  toy.a (upper): 1/4, proved by Constants.Tests.toyA_le
  toy.b (upper): 0.6, derived from [toy.a] by Constants.Tests.toyB_le
  toy.c (lower): 0.85, derived from [toy.b] by Constants.Tests.toyC_ge
  toy.g (upper): 0.25, derived from [toy.a] by Constants.Tests.toyG_le
  toy.d (upper): 29/10, estimated (an invented estimate)
  toy.e (upper): 8.41, derived from [toy.d] by invented for the tests, (2.2)
  toy.n (lower): 16.6667, derived from [toy.b] by Constants.Tests.toyN_gt; assuming an invented hypothesis
conditions:
  toy.order: margin 0.25, derived
  toy.room: margin 0.25, derived
  toy.printed: margin 0.26, derived
-/
#guard_msgs in
#constants

/--
info: what if toy.a = 0.125; nothing below is certified:
  toy.a: 0.25 → 0.125
  toy.b: 0.6 → 0.35
  toy.c: 0.85 → 0.9125
  toy.n: 16.6667 → 28.5714
  toy.order: margin 0.25 → 0.5625
  toy.room: margin 0.25 → 0.5625
  toy.printed: margin 0.26 → 0.985
-/
#guard_msgs in
#constants_whatif toy.a := 1 / 8

/--
info: toy.b: Constants.Tests.ok.toy.b : toyB ≤ 3 / 5
toy.c: Constants.Tests.ok.toy.c : 17 / 20 ≤ toyC
toy.g: Constants.Tests.ok.toy.g : toyA * toyA ≤ 1 / 4
toy.n: Constants.Tests.ok.toy.n : ∀ (J : ℕ), toyNeeds J → 50 / 3 < ↑J
toy.order: Constants.Tests.ok.toy.order : toyB < toyC, margin 0.25
toy.room: Constants.Tests.ok.toy.room : ∀ (t : ℝ), 0 < t → toyB < toyC + t, margin 0.25
-/
#guard_msgs in
propagate_constants Constants.Tests.ok

/--
info: constants:
  toy.a (upper): 1/4, proved by Constants.Tests.toyA_le
  toy.b (upper): 3/5, proved by Constants.Tests.ok.toy.b
  toy.c (lower): 17/20, proved by Constants.Tests.ok.toy.c
  toy.g (upper): 1/4, proved by Constants.Tests.ok.toy.g
  toy.d (upper): 29/10, estimated (an invented estimate)
  toy.e (upper): 8.41, derived from [toy.d] by invented for the tests, (2.2)
  toy.n (lower): 50/3, proved by Constants.Tests.ok.toy.n; assuming an invented hypothesis
conditions:
  toy.order: margin 0.25, at proved values; proved by Constants.Tests.ok.toy.order
  toy.room: margin 0.25, at proved values; proved by Constants.Tests.ok.toy.room
  toy.printed: margin 0.26, derived
-/
#guard_msgs in
#constants

/--
info: what if toy.a = 0.5; nothing below is certified:
  toy.a: 0.25 → 0.5
  toy.b: 0.6 → 1.1
  toy.c: 0.85 → 0.725
  toy.n: 16.6667 → 9.09091
  toy.order: margin 0.25 → -0.375
  toy.room: margin 0.25 → -0.375
  toy.printed: margin 0.26 → -1.19
-/
#guard_msgs in
#constants_whatif toy.a := 1 / 2

/-- info: Constants.Tests.ok.toy.c : 17 / 20 ≤ toyC -/
#guard_msgs in
#check ok.toy.c

/--
info: 'Constants.Tests.ok.toy.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ok.toy.order

/-- info: 18 theorems of the web rest on propext, Classical.choice and Quot.sound only -/
#guard_msgs in
#constants_axioms

/-- info: no new value -/
#guard_msgs in
propagate_constants

/-! ## The record -/

-- Small values keep their digits in the record and in the messages.
#guard (Constants.numJson 1.09719e-7).compress == "0.000000109719"
#guard (Constants.numJson 0.85).compress == "0.85"
#guard Constants.showFloat 1e-6 == "1e-6"
-- The digest of the stamp is FNV-1a over UTF-8 bytes.
#guard Constants.digest "" == "cbf29ce484222325"
#guard Constants.digest "a" == "af63dc4c8601ec8c"

/--
info: {"op": "add",
 "args":
 [{"op": "mul",
   "args":
   [{"value": "2", "op": "nat"},
    {"op": "var", "index": 0}]},
  {"op": "div",
   "args":
   [{"value": "1", "op": "nat"},
    {"value": "10", "op": "nat"}]}]}
"1 - (p - 1)^2/p - y/4"
{"inputs":["toy.b"],"value":0.85}
p = 1
["citation","written","text","kind"]
-/
#guard_msgs in
#eval show Lean.Meta.MetaM Unit from do
  let record ← Constants.record (← Lean.getEnv)
  let relations := (record.getObjValD "relations").getArr?.toOption.getD #[]
  for r in relations do
    if (r.getObjValD "name") == Lean.Json.str "Constants.Tests.toyB_le" then
      IO.println ((r.getObjValD "output").pretty 60)
    if (r.getObjValD "name") == Lean.Json.str "Constants.Tests.toyC_ge" then
      IO.println (r.getObjValD "outputText").compress
      let point := r.getObjValD "at"
      IO.println (Lean.Json.mkObj [("value", point.getObjValD "value"),
        ("inputs", point.getObjValD "inputs")]).compress
      -- the parameter that the search found, to six digits: the search runs in floating point
      for q in (point.getObjValD "params").getArr?.toOption.getD #[] do
        let x := ((q.getObjValD "value").getNum?.toOption.map (·.toFloat)).getD 0
        let name := (q.getObjValD "name").getStr?.toOption.getD ""
        IO.println s!"{name} = {Constants.showFloat x}"
  -- a printed source keeps its citation, the value as written and the value
  let constants := (record.getObjValD "constants").getArr?.toOption.getD #[]
  for c in constants do
    if (c.getObjValD "id") == Lean.Json.str "toy.d" then
      let first := ((c.getObjValD "sources").getArr?.toOption.getD #[])[1]!
      let keys := ["citation", "written", "text", "kind"].filter fun k ↦
        (first.getObjVal? k).toOption.isSome
      IO.println (Lean.Json.arr (keys.toArray.map Lean.Json.str)).compress

/-! ## The fast certificate profile -/

/-- A fourth invented quantity. -/
noncomputable def toyF : ℝ := 1 / 7

register_constant toy.f "an invented quantity with a certificate checked by compiled code" upper
  := toyF
register_constant toy.h "twice toy.f" upper := 2 * toyF

set_option cega.nativeCertificates true in
/-- A value of `toy.f` whose certificate runs as compiled code, as in the fast profile. -/
theorem toyF_le_compiled : toyF ≤ 1 / 6 := by
  unfold toyF
  cert_close

/--
info: `Constants.Tests.toyF_le_compiled` rests on certificates checked by compiled code (the fast certificate profile), so its tag is left out: the web of constants is certified in the kernel profile
-/
#guard_msgs in
attribute [bounds toy.f] toyF_le_compiled

/-- The proved value `1/5` of `toy.f`. -/
@[bounds toy.f] theorem toyF_le : toyF ≤ 1 / 5 := by norm_num [toyF]

/-- `toy.h` from `toy.f`, with a side condition that `cert_close` proves. -/
@[derives toy.h] theorem toyH_le (x : ℝ) (hx : toyF ≤ x) (_hpos : 0 < x) : 2 * toyF ≤ 2 * x := by
  linarith

-- With certificates checked by compiled code, the propagation still proves its side conditions
-- in the kernel, so its theorems rest on the standard axioms.
set_option cega.nativeCertificates true in
/-- info: toy.h: Constants.Tests.fast.toy.h : 2 * toyF ≤ 2 / 5 -/
#guard_msgs in
propagate_constants Constants.Tests.fast

/-- info: 'Constants.Tests.fast.toy.h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fast.toy.h

end Constants.Tests
