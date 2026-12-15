/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Web
public meta import Constants.Web

/-!
# The values of the constants of a problem, and the numbers of a term

## Motivation

Where is the exponent of a worked example written, and how does a program find a statement that
writes `5 / 4` where it means that exponent? A problem keeps its numbers in one constants file,
each a definition with a name, a docstring and its source; every other declaration uses the names.
This module records those definitions and reads the numbers of a term, so that
`Constants.Check` can find the numbers that are written instead of a name.

## The idea

`@[constant "source"] def p : ℝ := 5 / 4` records `p` in a store with its source and its value. A
number of a term is a closed term built from numerals (`OfNat`, decimal literals, raw literals),
the registered constants, `+`, `-`, `*`, `/`, natural and integer powers, negation, inverses,
`Nat.zero`, `Nat.succ` and the casts between number types (`Numeral`, read by `numeral?`). Its
value is a rational number, computed exactly; a subtraction that stops at `0` (`ℕ`, `ℝ≥0`) or a
division of natural or integer numbers is a number only when it is exact. The value is the
number's value only in the faithful types (`ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`, `ℝ≥0`, `ℚ≥0`): `(4 : Fin 3)`
is `1` and `(0.1 : Float)` is no tenth, so such a number is not `exact`, and its literals are
still read. The value of a registered constant is the value of its body, read in the same way,
so a constant defined from other constants (`def q := p - 1`) has a value too. A constant whose
body is no exact number has no rational value; `compute_constant` gives an enclosure to one of a
real form (`π`, a blowup time). The literals of a number are the numerals written in it, with
whether their type is discrete (`ℕ`, `ℤ`, `Fin n`, `ℕ+`).

## Main results

* `@[constant "source"]`: records a definition as a constant of its problem (`valueExt`, `values`).
* `Numeral`, `numeral?`: the numbers of terms, their values and their literals.
* `generatedExt`, `markGenerated`: the declarations that a command of the constants files made,
  whose numbers are computed and not written.

## Relations

The stores work as those of `Constants.Web`, whose registered constants (`register_constant`)
are bounds with a meaning in Lean; a constant of this module is the number itself, and the web's
meaning `register_constant powerode.p ... := p` refers to it. `Constants.Check` reads terms with
`numeral?`, `Constants.Facts` proves facts of the values, and `Constants.Table` prints them.

## What stays open

A constant is a definition without arguments. Numbers in other forms (a real power with a
non-integer exponent, `Real.sqrt 2`, `n % 4`) are not read as numbers; their numeral parts are. A
numeral of a type that is not faithful (a matrix, `Fin n`) is read with the value written, which
is not its value there, so it is not `exact`. An instance `OfNat` declared apart is a definition
of its own, read where it is declared, and not at its uses.
-/

public meta section

open Lean Meta Elab Command

namespace Constants

/-- The named values that can be expanded in a closed arithmetic certificate. -/
initialize numberDefExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun entries ↦
      entries.foldl (fun names more ↦ more.foldl NameSet.insert names) {}
  }

/-- Expand registered numeric definitions before reifying or certifying an expression. -/
def unfoldNumbers (expr : Lean.Expr) : MetaM Lean.Expr := do
  let defs := numberDefExt.getState (← getEnv)
  if defs.isEmpty then return expr
  deltaExpand expr defs.contains

/-- Read a certificate expression, allowing references to other named values. -/
def treeOfNumbers (vars : Array Lean.Expr) (expr : Lean.Expr) : MetaM Tree := do
  treeOf vars (← unfoldNumbers expr)

/-! ## The store of values -/

/-- A constant of a problem: a definition of its constants file. -/
structure Value where
  /-- The definition. -/
  decl : Name
  /-- Where the number comes from: a paper, an equation, a choice. -/
  source : String
  /-- Its exact value, when its body is a rational number. -/
  value : Option ℚ
  /-- Whether its type is discrete (`ℕ`, `ℤ`, `Fin n`, `ℕ+`). -/
  discrete : Bool
  /-- The module of the definition. -/
  module : Name
  deriving Inhabited

/-- The constants of the imported modules and of the current one, in the order of registration. -/
initialize valueExt : SimplePersistentEnvExtension Value (Array Value) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The constants of the problems, in the order of registration. -/
def values (env : Environment) : Array Value := valueExt.getState env

/-- The constant `decl`, if it is registered. -/
def value? (env : Environment) (decl : Name) : Option Value :=
  (values env).find? (·.decl == decl)

/-- A declaration made by a command of the constants files. With `whole`, its statement is
computed too (a bound at a computed value); otherwise only its proof or body is. -/
structure Generated where
  /-- The declaration. -/
  decl : Name
  /-- Whether the statement is computed too. -/
  whole : Bool
  deriving Inhabited

/-- The declarations made by the commands of the constants files. -/
initialize generatedExt : SimplePersistentEnvExtension Generated (Array Generated) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- Records that a command made `decl`, its statement too when `whole`. -/
def markGenerated (decl : Name) (whole : Bool := false) : CoreM Unit :=
  modifyEnv (generatedExt.addEntry · { decl := decl, whole := whole })

/-! ## Numbers in terms -/

/-- Whether a type is discrete: `ℕ`, `ℤ`, `Fin n` or `ℕ+`. -/
def discreteType (type : Lean.Expr) : Bool :=
  match type.getAppFn.constName? with
  | some n => n == ``Nat || n == ``Int || n == ``Fin || n == ``PNat
  | none => false

/-- Whether the arithmetic of a type is that of the rational numbers on the numbers that the
reading computes: `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`, `ℝ≥0` and `ℚ≥0` (with the truncations of
`truncatingType` and the inexact divisions of `discreteType` excluded). In other types (`Fin n`,
`Float`, `ℝ≥0∞`, a matrix) a numeral may have another value than the one written. -/
def faithfulType (type : Lean.Expr) : Bool :=
  match type.getAppFn.constName? with
  | some n => [``Nat, ``Int, ``Rat, `Real, `Complex, `NNReal, `NNRat].contains n
  | none => false

/-- Whether a faithful type has a subtraction that stops at `0`: `ℕ`, `ℝ≥0`, `ℚ≥0`. -/
def truncatingType (type : Lean.Expr) : Bool :=
  match type.getAppFn.constName? with
  | some n => [``Nat, `NNReal, `NNRat].contains n
  | none => false

/-- A number of a term: a closed term of numerals, registered constants and arithmetic. -/
structure Numeral where
  /-- The term. -/
  expr : Lean.Expr
  /-- Its type. -/
  type : Lean.Expr
  /-- Its value, computed in the rational numbers. -/
  value : ℚ
  /-- Whether `value` is its value: its type and the types of its parts are faithful
  (`faithfulType`). -/
  exact : Bool
  /-- The numerals written in it, with whether their type is discrete. -/
  literals : Array (ℚ × Bool)
  /-- The registered constants in it. -/
  names : Array Name
  /-- Its parts, for an operation. -/
  parts : Array Numeral
  deriving Inhabited

/-- A natural-number literal, raw or through `OfNat.ofNat`. -/
partial def natLit? (e : Lean.Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then natLit? (e.getArg! 1) else none

/-- The number of an operation of the type `type` on the parts `parts`. -/
def Numeral.op (e type : Lean.Expr) (value : ℚ) (parts : Array Numeral) : Numeral :=
  { expr := e, type := type, value := value, exact := faithfulType type && parts.all (·.exact),
    literals := parts.foldl (· ++ ·.literals) #[], names := parts.foldl (· ++ ·.names) #[],
    parts := parts }

/-- A numeral of the type `type` with the value `v`. -/
def Numeral.literal (e type : Lean.Expr) (v : ℚ) : Numeral :=
  { expr := e, type := type, value := v, exact := faithfulType type,
    literals := #[(v, discreteType type)], names := #[], parts := #[] }

/-- The largest exponent of a power that the reading evaluates. -/
def maxExponent : ℕ := 256

/-- The number of the term `e`, when it is one. `lookup` gives the values of the registered
constants. A subtraction that truncates (`truncatingType`), a division of natural or integer
numbers that is not exact, and a division by zero or an inverse of zero, whose value is a
convention of Lean, are not numbers; their parts may be. A numeral `OfNat.ofNat` whose instance
is written in place (`⟨5 / 4⟩`) is the number of the instance. -/
partial def numeral? (lookup : Name → Option ℚ) (e : Lean.Expr) : Option Numeral :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some (.literal e (mkConst ``Nat) n)
  | .const ``Nat.zero _ => some (.literal e (mkConst ``Nat) 0)
  | .const c _ => (lookup c).map fun v ↦
      { expr := e, type := default, value := v, exact := true, literals := #[], names := #[c],
        parts := #[] }
  | _ =>
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``OfNat.ofNat, 3 =>
    let inst := args[2]!.consumeMData
    if inst.isAppOfArity ``OfNat.mk 3 then
      (numeral? lookup inst.appArg!).map fun n ↦ { n with expr := e }
    else (natLit? args[1]!).map (.literal e args[0]! ·)
  | some ``OfScientific.ofScientific, 5 => do
    let m ← natLit? args[2]!
    let k ← natLit? args[4]!
    let v : ℚ := if args[3]!.isConstOf ``Bool.true then (m : ℚ) / 10 ^ k else (m : ℚ) * 10 ^ k
    some (.literal e args[0]! v)
  | some ``HAdd.hAdd, 6 => binary args fun a b ↦ some (a + b)
  | some ``HMul.hMul, 6 => binary args fun a b ↦ some (a * b)
  | some ``HSub.hSub, 6 => binary args fun a b ↦
      if truncatingType args[2]! && a < b then none else some (a - b)
  | some ``HDiv.hDiv, 6 => binary args fun a b ↦
      if b == 0 || (discreteType args[2]! && (a / b).den != 1) then none else some (a / b)
  | some ``HPow.hPow, 6 => binary args fun a b ↦
      if b.den != 1 || maxExponent < b.num.natAbs || (b < 0 && a == 0) then none
      else if 0 ≤ b then some (a ^ b.num.toNat) else some (a ^ b.num.natAbs)⁻¹
  | some ``Neg.neg, 3 => unary args[0]! args[2]! fun a ↦ some (-a)
  | some ``Inv.inv, 3 => unary args[0]! args[2]! fun a ↦ if a == 0 then none else some a⁻¹
  | some ``Nat.cast, 3 | some ``Int.cast, 3 | some ``Rat.cast, 3 | some ``NNRat.cast, 3 =>
    unary args[0]! args[2]! some
  | some ``Nat.succ, 1 => unary (mkConst ``Nat) args[0]! fun a ↦ some (a + 1)
  | some ``Int.ofNat, 1 => unary (mkConst ``Int) args[0]! some
  | _, _ => none
where
  /-- An operation of two arguments, the last two of `args`, with the result type `args[2]`. -/
  binary (args : Array Lean.Expr) (f : ℚ → ℚ → Option ℚ) : Option Numeral := do
    let a ← numeral? lookup args[4]!
    let b ← numeral? lookup args[5]!
    let v ← f a.value b.value
    some (.op e args[2]! v #[a, b])
  /-- An operation of one argument. -/
  unary (type x : Lean.Expr) (f : ℚ → Option ℚ) : Option Numeral := do
    let a ← numeral? lookup x
    let v ← f a.value
    some (.op e type v #[a])

/-- The values of the registered constants of the environment. -/
def lookupIn (env : Environment) : Name → Option ℚ :=
  let m : Std.HashMap Name ℚ := (values env).foldl (init := {}) fun m v ↦
    match v.value with
    | some q => m.insert v.decl q
    | none => m
  fun n ↦ m[n]?

/-- A rational number as Lean writes it: `5 / 4`, `-3`, `2`. -/
def ratText (q : ℚ) : String :=
  if q.den == 1 then toString q.num else s!"{q.num} / {q.den}"

/-! ## The attribute -/

/-- `@[constant "source"]` records the definition as a constant of its problem, with the source
of its number (a paper with its equation, or a choice and why). The definition takes no
arguments; its value is read from its body (`numeral?`), and a body that is no rational number
(`π`, a blowup time), or a number of a type that is not faithful (`Fin n`, `Float`), gives a
constant without a rational value, whose enclosure `compute_constant` proves. A constant with a
rational value, or a real one whose body the web reads (`√3 / 3`, `Constants.treeOf`), is also
expanded by `compute_constant` (`numberDefExt`). Every other declaration of the problem writes its
name. -/
syntax (name := constant) &"constant" ppSpace str : attr

/-- The attribute `constant`, at the definition. -/
initialize registerBuiltinAttribute {
  name := `constant
  descr := "the definition is a constant of its problem: one of the numbers of its constants file"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "the attribute `constant` is global"
    let some source := stx[1].isStrLit? | throwError "`constant` takes the source as a string"
    let env ← getEnv
    let some (.defnInfo info) := env.find? decl
      | throwError "`{decl}` is no definition: a constant of a problem is a definition"
    if info.type.isForall then
      throwError "`{decl}` takes arguments: a constant of a problem is a number"
    if (value? env decl).isSome then throwError "the constant `{decl}` is registered already"
    let value := (numeral? (lookupIn env) info.value).bind fun n ↦
      if n.exact then some n.value else none
    noteModule
    -- the web reads through the constants of a closed real form too (`√3 / 3`)
    let closed ← if value.isSome then pure true
      else if !info.type.isConstOf ``Real then pure false
      else try
          discard <| (treeOfNumbers #[] info.value).run'
          pure true
        catch _ => pure false
    if closed then modifyEnv (numberDefExt.addEntry · decl)
    modifyEnv (valueExt.addEntry ·
      { decl := decl, source := source, value := value, discrete := discreteType info.type,
        module := Questions.moduleOf env decl })
}

end Constants
