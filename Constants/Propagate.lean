/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Web
public meta import Constants.Web

/-!
# Propagation in the web of constants, with a proof of every new value

## Motivation

When a constant gets a better value, which other constants get better values, and how much room
do the conditions gain? A table kept by hand goes stale, and a program in another language that
answers the question proves nothing. This module computes the answer from the registrations of
`Constants.Web` and proves every new value in Lean.

## The idea

A value is a number with a status (`proved`, `printed`, `estimated`, `derived` or `whatif`) and
an origin: a source, or a derivation at the values of its inputs and of its parameters. The
computation starts from the sources and applies every derivation to the best values of its
inputs until no value improves by more than one part in `10⁷` (a fixpoint). Inputs take their
best values; the free parameters are chosen by a numerical search in floating point inside the
box that their side conditions give (`Constants.minimize`). The floating-point numbers only guide
the search: no theorem rests on them.

`propagate_constants` runs the computation on the proved values and the derivations that are
theorems, and then proves each new value. It applies the theorem of the derivation to the
values of its inputs, which are proved values, and to short rational values of its parameters.
It proves the side conditions with `cert_close` of SymLean (`CAS.Cert`), whose interval test
the kernel evaluates, and passes from the expression of the derivation to a short rational
bound `w`: the exact value when it is a short rational, otherwise the value rounded outward to
nine digits. The monotonicity of the target then gives `holds w`, which is added as a theorem
(`addDecl`, checked by the kernel) and recorded as a proved source. A condition whose closing
inequality holds at the proved values (a positive margin, or a margin `0` for `≤`) is proved in
the same way. The command fails on a proof that rests on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and then adds nothing. Values chosen for a check (`chosen`)
take no part in any computation.

`#constants_whatif c := v` runs the computation on all values, with `v` in place of every
source and derivation of `c`, and lists what changes; nothing of it is certified. The values of
the constants that the derivations reach from `c` may rest on the old value of `c`, so the
computation sets their sources aside and computes them again from the derivations.

## Main results

This module proves no theorem; `propagate_constants` proves the theorems that it adds. It
defines:

* `propagate_constants [ns]`: the computation on the proved values and the theorems, with a
  theorem `ns.‹constant›` for each new value and `ns.‹condition›` for each condition that it
  closes (the namespace `ns` is `‹current namespace›.certified` by default).
* `#constants`: the best value of every constant with its status and origin, and the margins
  of the conditions.
* `#constants_whatif c := v`: the values and margins that change when `c` has the value `v`.
* `#constants_json "file"`: the record for a site, described in `Constants/README.md`, stamped
  with the digests of the source texts that it was made from.
* `#constants_axioms`: the check that every theorem of the web rests on the three standard
  axioms only.
* `Constants.fixpoint`, `Constants.evaluate`, `Constants.minimize`, `Constants.certify`,
  `Constants.record`: the functions behind the commands.

## Relations

The registrations are those of `Constants.Web`. The numerical checks are `cert_close` of
`CAS.Cert.Reduce`, so a proved value rests on `CAS.Cert.Cond.holds_of_check` and on the exact
rational comparison `CAS.Cert.rel_of_ratTest`. The record has the form of the record of
`Questions.record`: one JSON file that a site reads.

## What stays open

The search for parameters is a local search in floating point: it finds a good point, not
necessarily the best one, and a proof by `cert_close` can fail when the point is too close to
the boundary of a side condition. An input takes the best value of its constant; a derivation
whose expression is not monotone in an input is not searched over the worse values that the
monotonicity of `holds` also allows. Values are floating-point numbers in the search, so a
constant of double-exponential size (a time `1 - 2^(-N)` with `N` near `10⁷⁰`) must be
registered through its logarithm. The command proves values along the derivations that the
fixpoint chose; it does not look for a second proof of a value that is already proved. A what-if
sets aside every source of a constant that the changed one reaches, also a source that does not
rest on it.
-/

public meta section

open Lean Meta Elab Command

namespace Constants

/-! ## Numbers -/

/-- Infinity in floating point. -/
def infinity : Float := 1 / 0

/-- The value of a tree in floating point at the values `ρ` of its variables, with Mathlib's
conventions for division by zero, `Real.log`, `Real.sqrt`, `Real.arcsin`, `Real.arccos` and the
real power. It guides the search; no theorem rests on it. -/
def evalFloat (ρ : ℕ → Float) : Tree → Float
  | .nat n => n.toFloat
  | .int n => Float.ofInt n
  | .rat a b => if b == 0 then 0 else Float.ofInt a / b.toFloat
  | .pi => 3.141592653589793
  | .e => Float.exp 1
  | .var i => ρ i
  | .add a b => evalFloat ρ a + evalFloat ρ b
  | .mul a b => evalFloat ρ a * evalFloat ρ b
  | .sub a b => evalFloat ρ a - evalFloat ρ b
  | .div a b =>
    let d := evalFloat ρ b
    if d == 0 then 0 else evalFloat ρ a / d
  | .neg a => -evalFloat ρ a
  | .pow a n => Float.pow (evalFloat ρ a) n.toFloat
  | .sin a => (evalFloat ρ a).sin
  | .cos a => (evalFloat ρ a).cos
  | .atan a => (evalFloat ρ a).atan
  | .asin a => (max (-1) (min 1 (evalFloat ρ a))).asin
  | .acos a => (max (-1) (min 1 (evalFloat ρ a))).acos
  | .exp a => (evalFloat ρ a).exp
  | .log a =>
    let x := evalFloat ρ a
    if x == 0 then 0 else x.abs.log
  | .sqrt a =>
    let x := evalFloat ρ a
    if x ≤ 0 then 0 else x.sqrt
  | .rpow a b =>
    let x := evalFloat ρ a
    let y := evalFloat ρ b
    if x == 0 then (if y == 0 then 1 else 0)
    else if x < 0 then Float.exp ((-x).log * y) * Float.cos (y * 3.141592653589793)
    else Float.pow x y

/-- The value of a closed tree in floating point. -/
def closedFloat (t : Tree) : Float := evalFloat (fun _ ↦ 0) t

/-- The exact rational value of a finite float. -/
def ratOfFloat? (x : Float) : Option ℚ :=
  if x.isNaN || x.isInf then none
  else
    let (m, e) := x.frExp
    let n : Int := (m.abs * 9007199254740992).toUInt64.toNat
    let n := if m < 0 then -n else n
    let k := e - 53
    some (if 0 ≤ k then (n : ℚ) * 2 ^ k.toNat else (n : ℚ) / 2 ^ (-k).toNat)

/-- A rational as a float. -/
def floatOfRat (q : ℚ) : Float := Float.ofInt q.num / q.den.toFloat

/-- `10 ^ k` for an integer `k`. -/
def tenPow (k : Int) : ℚ := if 0 ≤ k then 10 ^ k.toNat else 1 / 10 ^ (-k).toNat

/-- The decimal exponent of a nonzero rational: the `m` with `10 ^ m ≤ |q| < 10 ^ (m + 1)`. -/
def magnitude (q : ℚ) : Int :=
  let a := q.num.natAbs
  let r : ℚ := (a : ℚ) / q.den
  let m : Int := (toString a).length - (toString q.den).length
  if r < tenPow m then m - 1 else if tenPow (m + 1) ≤ r then m + 1 else m

/-- `q` rounded outward to `digits` significant digits: up for an upper bound, down for a lower
bound. -/
def roundOut (d : Direction) (digits : Nat) (q : ℚ) : ℚ :=
  if q == 0 then 0
  else
    let scale := tenPow ((digits : Int) - 1 - magnitude q)
    let n := match d with
      | .upper => (q * scale).ceil
      | .lower => (q * scale).floor
    n / scale

/-- `q` rounded to the nearest number with `digits` significant digits. -/
def roundNear (digits : Nat) (q : ℚ) : ℚ :=
  if q == 0 then 0
  else
    let scale := tenPow ((digits : Int) - 1 - magnitude q)
    (q * scale + 1 / 2).floor / scale

/-- A rational in decimal notation with at most `places` digits after the point, when it has
that many, and as a fraction otherwise. -/
def showRat (q : ℚ) (places : Nat := 12) : String := Id.run do
  if q.den == 1 then return toString q.num
  for k in [1:places + 1] do
    let n := q * 10 ^ k
    if n.den == 1 then
      let digits := toString n.num.natAbs
      let digits := "".pushn '0' (k + 1 - min (k + 1) digits.length) ++ digits
      let cut := digits.length - k
      let sign := if q < 0 then "-" else ""
      return s!"{sign}{(digits.take cut).toString}.{(digits.drop cut).toString}"
  return s!"{q.num}/{q.den}"

/-- A float with six significant digits, in decimal or in scientific notation. -/
def showFloat (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if 0 < x then "∞" else "-∞")
  else match ratOfFloat? x with
    | none => toString x
    | some q =>
      if q == 0 then "0"
      else
        let m := magnitude q
        if m < -4 || 9 < m then
          let r := roundNear 6 (q / tenPow m)
          if 10 ≤ r.abs then s!"{showRat (r / 10)}e{m + 1}" else s!"{showRat r}e{m}"
        else showRat (roundNear 6 q)

/-- The value of a closed tree as text: the exact rational when it has one, otherwise the
expression. -/
def showTree (t : Tree) : String :=
  match exact? t with
  | some q => if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"
  | none => render #[] t

/-! ## The search for parameters -/

/-- A search for a small value of `f` on the box `[lo, hi]`: from the center, four rounds over
the coordinates, each a scan of 65 points (logarithmic on a positive axis that spans more than
two decades), followed by a golden-section refinement around the best point of the scan.
Returns the best point seen and its value. -/
def minimize (f : Array Float → Float) (lo hi : Array Float) : Array Float × Float := Id.run do
  let m := lo.size
  let logAxis (i : Nat) : Bool := 0 < lo[i]! && 100 * lo[i]! < hi[i]!
  let point (i : Nat) (u : Float) : Float :=
    if logAxis i then lo[i]! * Float.pow (hi[i]! / lo[i]!) u else lo[i]! + (hi[i]! - lo[i]!) * u
  let mut p := (List.range m).toArray.map fun i ↦ point i 0.5
  let mut best := f p
  for _ in [0:(if m == 0 then 0 else 4)] do
    for i in [0:m] do
      let mut found : Option Float := none
      for k in [0:65] do
        let u := k.toFloat / 64
        let v := f (p.set! i (point i u))
        if v < best then
          best := v
          found := some u
      if let some u := found then
        p := p.set! i (point i u)
        let mut a := max 0 (u - 1 / 64)
        let mut b := min 1 (u + 1 / 64)
        for _ in [0:40] do
          let c := b - 0.6180339887 * (b - a)
          let d := a + 0.6180339887 * (b - a)
          let fc := f (p.set! i (point i c))
          let fd := f (p.set! i (point i d))
          if fc < best then
            best := fc
            p := p.set! i (point i c)
          if fd < best then
            best := fd
            p := p.set! i (point i d)
          if fc < fd then b := d else a := c
  return (p, best)

/-- The slack of a side condition at `ρ`: `rhs - lhs` for `≤` and `<`, `-|rhs - lhs|` for `=` and
`|rhs - lhs|` for `≠`. For a condition it is the margin. -/
def Side.slack (s : Side) (ρ : ℕ → Float) : Float :=
  let a := evalFloat ρ s.lhs
  let b := evalFloat ρ s.rhs
  match s.rel with
  | .le | .lt => b - a
  | .eq => -(b - a).abs
  | .ne => (b - a).abs

/-- Whether a side condition holds at `ρ` in floating point. -/
def Side.holdsAt (s : Side) (ρ : ℕ → Float) : Bool :=
  let a := evalFloat ρ s.lhs
  let b := evalFloat ρ s.rhs
  match s.rel with
  | .le => decide (a ≤ b)
  | .lt => decide (a < b)
  | .eq => a == b
  | .ne => a != b

/-- Whether a side condition, as the closing inequality of a condition, holds with the margin
`m`: `0 ≤ m` for `≤` and `=`, `0 < m` for `<` and `≠`. -/
def Side.closes (s : Side) (m : Float) : Bool :=
  match s.rel with
  | .le | .eq => decide (0 ≤ m)
  | .lt | .ne => decide (0 < m)

/-- The number that the search makes small at the point `ρ`: the output of a derivation for a
target with direction `d` (its negative for a lower bound), or minus the margin of a condition;
infinite where a side condition other than the closing one fails. -/
def score (rel : Relation) (d : Direction) (ρ : ℕ → Float) : Float :=
  let ok := (List.range rel.sides.size).all fun k ↦
    some k == rel.closing || rel.sides[k]!.holdsAt ρ
  if !ok then infinity
  else match rel.kind with
    | .derivation =>
      let y := evalFloat ρ (rel.output.getD (.nat 0))
      if !y.isFinite then infinity
      else match d with
        | .upper => y
        | .lower => -y
    | .condition =>
      match rel.closing with
      | some k =>
        let m := rel.sides[k]!.slack ρ
        if m.isFinite then -m else infinity
      | none => infinity

/-- The search box of the parameters `params` of a relation: for each, the bounds that the side
conditions `x ≤ e`, `x < e`, `e ≤ x`, `e < x` and `x = e` give with an expression `e` free of
parameters, evaluated at `ρ`; a missing bound is taken 1000 times the size of the other one away,
and `[-1000, 1000]` when both are missing. -/
def box (rel : Relation) (params : Array Nat) (ρ : ℕ → Float) : Array Float × Array Float :=
  let free (expr : Tree) : Bool := !params.any fun j ↦ expr.containsVar j
  let bounds := params.map fun i ↦ Id.run do
    let mut lo := -infinity
    let mut hi := infinity
    for s in rel.sides do
      if s.rel == .ne then continue
      if let .var j := s.lhs then
        if j == i && free s.rhs then
          hi := min hi (evalFloat ρ s.rhs)
          if s.rel == .eq then lo := max lo (evalFloat ρ s.rhs)
      if let .var j := s.rhs then
        if j == i && free s.lhs then
          lo := max lo (evalFloat ρ s.lhs)
          if s.rel == .eq then hi := min hi (evalFloat ρ s.lhs)
    let width (x : Float) : Float := 1000 * max 1 x.abs
    if lo.isFinite && hi.isFinite then return (lo, hi)
    else if lo.isFinite then return (lo, lo + width lo)
    else if hi.isFinite then return (hi - width hi, hi)
    else return (-1000, 1000)
  (bounds.map (·.1), bounds.map (·.2))

/-! ## The fixpoint -/

/-- The status of a value. -/
inductive Status where
  /-- A Lean theorem, or a value that `propagate_constants` proves. -/
  | proved
  /-- A value that a paper prints. -/
  | printed
  /-- An estimated value. -/
  | estimated
  /-- A value computed from values or relations of which one at least is not proved. -/
  | derived
  /-- A value given by hand to `#constants_whatif`, or computed from one. -/
  | whatif
  deriving Inhabited, BEq

/-- The status in one word. -/
def Status.word : Status → String
  | .proved => "proved"
  | .printed => "printed"
  | .estimated => "estimated"
  | .derived => "derived"
  | .whatif => "what-if"

/-- The order of preference between two statuses of equal values. -/
def Status.rank : Status → Nat
  | .proved => 0
  | .printed => 1
  | .estimated => 2
  | .derived => 3
  | .whatif => 4

/-- The status of a source with a value; none for a citation and for a value chosen for a check,
which no computation uses. -/
def SourceKind.status? : SourceKind → Option Status
  | .paper => none
  | .printed => some .printed
  | .estimated => some .estimated
  | .chosen => none
  | .proved => some .proved

/-- Where a value comes from. -/
inductive Origin where
  /-- A source, by its position in the store. -/
  | source (index : Nat)
  /-- A value given by hand. -/
  | whatif
  /-- A derivation, by its position, at the values `inputs` (positions in the state) and at the
  parameter values `params` (variable, value). -/
  | derived (relation : Nat) (inputs : Array Nat) (params : Array (Nat × Float))
  deriving Inhabited

/-- A value of a constant. -/
structure Val where
  /-- The constant. -/
  constant : Name
  /-- The value in floating point. -/
  num : Float
  /-- Its status. -/
  status : Status
  /-- Its origin. -/
  origin : Origin
  deriving Inhabited

/-- Everything that the imported modules and the current one registered. -/
structure Web where
  /-- The constants. -/
  consts : Array Constant
  /-- The conditions. -/
  conds : Array Condition
  /-- The sources. -/
  sources : Array Source
  /-- The derivations and conditions. -/
  relations : Array Relation
  /-- The theorems that conditions hold. -/
  closings : Array Closing

/-- The registrations of an environment. -/
def Web.of (env : Environment) : Web :=
  { consts := Constants.constants env, conds := Constants.conditions env,
    sources := Constants.sources env, relations := Constants.relations env,
    closings := Constants.closings env }

/-- The constant `id`. -/
def Web.constant (web : Web) (id : Name) : Constant :=
  (web.consts.find? (·.id == id)).getD default

/-- The direction of the constant `id`. -/
def Web.direction (web : Web) (id : Name) : Direction := (web.constant id).direction

/-- The values found so far and the best value of each constant. -/
structure State where
  /-- Every value found, in order. -/
  vals : Array Val := #[]
  /-- The position of the best value of each constant. -/
  best : Std.HashMap Name Nat := {}
  deriving Inhabited

/-- Whether `a` is better than `b` in the direction `d` by more than one part in `10⁷`. -/
def better (d : Direction) (a b : Float) : Bool :=
  let tol := 1e-7 * b.abs + 1e-300
  match d with
  | .upper => decide (a < b - tol)
  | .lower => decide (b + tol < a)

/-- The state with the value `v` added when it is better than the best value of its constant, or
as good and of a stronger status; and whether it was added. -/
def State.offer (st : State) (d : Direction) (v : Val) : State × Bool :=
  let added := { vals := st.vals.push v, best := st.best.insert v.constant st.vals.size }
  match st.best[v.constant]? with
  | none => (added, true)
  | some i =>
    let cur := st.vals[i]!
    if better d v.num cur.num || (!better d cur.num v.num && v.status.rank < cur.status.rank)
    then (added, true) else (st, false)

/-- A point of a relation: the positions of the values of its inputs, the values of its
parameters, and its value there (the output of a derivation, the margin of a condition). -/
structure Eval where
  /-- The positions of the values of the inputs, in the order of the inputs. -/
  inputs : Array Nat
  /-- The parameters: variable and value. -/
  params : Array (Nat × Float)
  /-- The output of a derivation, or the margin of a condition. -/
  value : Float
  deriving Inhabited

/-- The relation at the best values of its inputs, with the parameters chosen by `minimize`:
none when an input has no value, when a closed input requirement is not met, or when no point of
the box satisfies the side conditions. -/
def evaluate (web : Web) (st : State) (rel : Relation) : Option Eval := do
  let mut base : Array Float := Array.replicate rel.vars.size 0
  let mut used : Array Nat := #[]
  for inp in rel.inputs do
    let vid ← st.best[inp.constant]?
    let v := st.vals[vid]!
    used := used.push vid
    if let some i := inp.var then base := base.set! i v.num
    if let some t := inp.fixed then
      let need := closedFloat t
      let ok := match web.direction inp.constant with
        | .upper => decide (v.num ≤ need)
        | .lower => decide (need ≤ v.num)
      unless ok do failure
  let params := (List.range rel.vars.size).toArray.filter fun i ↦ rel.vars[i]!.constant.isNone
  let d := match rel.kind with
    | .derivation => web.direction rel.target
    | .condition => .upper
  let fill (p : Array Float) : ℕ → Float :=
    let full := (params.zip p).foldl (fun acc (i, x) ↦ acc.set! i x) base
    fun i ↦ full[i]?.getD 0
  let (lo, hi) := box rel params (fill (params.map fun _ ↦ 0))
  let (p, s) := minimize (fun p ↦ score rel d (fill p)) lo hi
  unless s.isFinite do failure
  let value := match rel.kind, d with
    | .derivation, .upper => s
    | _, _ => -s
  return { inputs := used, params := params.zip p, value := value }

/-- Which values and relations a computation uses. -/
structure Mode where
  /-- Only the proved values and the derivations that are theorems. -/
  certified : Bool := false
  /-- A value given by hand for one constant, in place of its sources and derivations. -/
  override : Option (Name × Float) := none

/-- The constants that the derivations reach from `c`, other than `c` itself: those whose values
may rest on a value of `c`. -/
def Web.downstream (web : Web) (c : Name) : Array Name := Id.run do
  let mut reached : Array Name := #[]
  for _ in [0:web.consts.size + 1] do
    let mut changed := false
    for rel in web.relations do
      unless rel.kind == .derivation do continue
      if rel.target == c || reached.contains rel.target then continue
      if rel.inputs.any fun i ↦ i.constant == c || reached.contains i.constant then
        reached := reached.push rel.target
        changed := true
    unless changed do break
  return reached

/-- The fixpoint: the best value of every constant, from the sources and the derivations that the
mode admits, after at most 100 rounds over the derivations. With a value given by hand for `c`,
the sources of the constants that the derivations reach from `c` are set aside. -/
def fixpoint (web : Web) (mode : Mode) : State := Id.run do
  let mut st : State := {}
  let aside := match mode.override with
    | some (c, _) => web.downstream c
    | none => #[]
  for i in [0:web.sources.size] do
    let s := web.sources[i]!
    if mode.override.any (·.1 == s.constant) || aside.contains s.constant then continue
    let some status := s.kind.status? | continue
    if mode.certified && status != .proved then continue
    let some t := s.value | continue
    let x := closedFloat t
    unless x.isFinite do continue
    st := (st.offer (web.direction s.constant)
      { constant := s.constant, num := x, status := status, origin := .source i }).1
  if let some (c, x) := mode.override then
    st := (st.offer (web.direction c)
      { constant := c, num := x, status := .whatif, origin := .whatif }).1
  for _ in [0:100] do
    let mut changed := false
    for r in [0:web.relations.size] do
      let rel := web.relations[r]!
      unless rel.kind == .derivation do continue
      if mode.certified && rel.decl.isNone then continue
      if mode.override.any (·.1 == rel.target) then continue
      let some ev := evaluate web st rel | continue
      let status :=
        if mode.certified then Status.proved
        else if ev.inputs.any (st.vals[·]!.status == .whatif) then .whatif
        else .derived
      let (next, added) := st.offer (web.direction rel.target)
        { constant := rel.target, num := ev.value, status := status,
          origin := .derived r ev.inputs ev.params }
      st := next
      changed := changed || added
    unless changed do break
  return st

/-- For each condition, the relation with the largest margin at the values of the state, and its
point. -/
def margins (web : Web) (st : State) (mode : Mode) : Array (Condition × Option (Nat × Eval)) :=
  web.conds.map fun k ↦
    let best := (List.range web.relations.size).foldl (init := none) fun acc r ↦
      let rel := web.relations[r]!
      if rel.kind != .condition || rel.target != k.id || (mode.certified && rel.decl.isNone)
      then acc
      else match evaluate web st rel, acc with
        | none, _ => acc
        | some ev, some (_, e) => if e.value < ev.value then some (r, ev) else acc
        | some ev, none => some (r, ev)
    (k, best)

/-! ## Proofs of the new values -/

/-- A proved value: its theorem, the value as a Lean term, as a float and as an exact rational
when it has one. -/
structure Proved where
  /-- The theorem `holds v`. -/
  decl : Name
  /-- The value `v`. -/
  term : Lean.Expr
  /-- The value in floating point. -/
  num : Float
  /-- The exact rational value. -/
  exact : Option ℚ
  deriving Inhabited

/-- A rational number as a real numeral term. -/
def realLit (q : ℚ) : MetaM Lean.Expr := do
  let real := mkConst ``Real
  let num ← mkNumeral real q.num.natAbs
  let base ← if q.den == 1 then pure num else mkAppM ``HDiv.hDiv #[num, ← mkNumeral real q.den]
  if q.num < 0 then mkAppM ``Neg.neg #[base] else pure base

/-- The tree of a rational number. -/
def ratTree (q : ℚ) : Tree :=
  if q.den == 1 then .int q.num else .rat q.num q.den

/-- A proof of a closed numerical statement by `cert_close` of `CAS.Cert`, whose test the kernel
evaluates, also when the option `cega.nativeCertificates` is on: it is off for this proof. -/
def proveClosed (type : Lean.Expr) : TermElabM Lean.Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let tac ← `(tactic| cert_close)
  let check : TermElabM (List MVarId) := Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  let rest ← try withOptions (·.setBool `cega.nativeCertificates false) check
    catch e => throwError "the numerical check of{indentExpr type}\nfailed: {e.toMessageData}"
  unless rest.isEmpty do throwError "the numerical check of{indentExpr type}\nleft goals"
  instantiateMVars goal

/-- The proved value of a source `holds v`. -/
def provedSource (web : Web) (i : Nat) : MetaM Proved := do
  let s := web.sources[i]!
  let some decl := s.decl | throwError "the value of `{s.constant}` is not proved"
  let some v ← matchHolds? (web.constant s.constant) (← getConstInfo decl).type
    | throwError "the statement of `{decl}` is no bound of `{s.constant}`"
  let t := s.value.getD (.nat 0)
  return { decl := decl, term := v, num := closedFloat t, exact := exact? t }

/-- The proof of the hypothesis `dom` on the input `j` of a relation from the proved value `p`:
`p` itself when `dom` is its statement, otherwise the monotonicity of the input constant with a
check that `p` is at least as good as the value that `dom` names. -/
def inputProof (web : Web) (rel : Relation) (ins : Array Proved) (j : Nat) (dom : Lean.Expr) :
    TermElabM Lean.Expr := do
  let p := ins[j]!
  let fact := mkConst p.decl
  if ← withReducible (isDefEq (← inferType fact) dom) then return fact
  let c := web.constant rel.inputs[j]!.constant
  let some t ← matchHolds? c dom
    | throwError "the hypothesis{indentExpr dom}\nis no bound of `{c.id}`"
  let some mono := c.mono | throwError "the constant `{c.id}` has no monotonicity theorem"
  let order ← match c.direction with
    | .upper => mkAppM ``LE.le #[p.term, t]
    | .lower => mkAppM ``LE.le #[t, p.term]
  return mkAppN (mkConst mono) #[p.term, t, fact, ← proveClosed order]

/-- The theorem of a relation applied to the values `values` of its variables, with the
hypotheses on inputs proved by `input` and the side conditions by `proveClosed`: the proof and
the instantiated conclusion. -/
def apply (rel : Relation) (values : Array Lean.Expr)
    (input : Nat → Lean.Expr → TermElabM Lean.Expr) : TermElabM (Lean.Expr × Lean.Expr) := do
  let some decl := rel.decl | throwError "a printed relation has no theorem"
  let info ← getConstInfo decl
  unless info.levelParams.isEmpty do throwError "`{decl}` has universe parameters"
  let mut proof := mkConst decl
  let mut type := info.type
  for role in rel.roles do
    let .forallE _ dom body _ := type.consumeMData
      | throwError "the statement of `{decl}` has fewer binders than when it was tagged"
    let arg ← match role with
      | .var i => pure values[i]!
      | .input j => input j dom
      | .side _ => proveClosed dom
    proof := mkApp proof arg
    type := body.instantiate1 arg
  return (proof, type)

/-- Short rationals for the parameters of a point: each parameter, in turn, rounded to the fewest
of 3, 6, 9 or 12 significant digits that keep the score within `10⁻⁹` of its value at the point,
or the exact value of its float. -/
def roundParams (rel : Relation) (d : Direction) (base : Array Float)
    (params : Array (Nat × Float)) : Array (Nat × ℚ) := Id.run do
  let at? (p : Array (Nat × Float)) : ℕ → Float :=
    let full := p.foldl (fun acc (i, x) ↦ acc.set! i x) base
    fun i ↦ full[i]?.getD 0
  let goal := score rel d (at? params)
  let tol := 1e-9 * (1 + goal.abs)
  let mut cur := params
  let mut out : Array (Nat × ℚ) := #[]
  for k in [0:params.size] do
    let (i, x) := params[k]!
    let exact := (ratOfFloat? x).getD 0
    let mut chosen := exact
    for digits in [3, 6, 9, 12] do
      let q := roundNear digits exact
      let s := score rel d (at? (cur.set! k (i, floatOfRat q)))
      if s.isFinite && s ≤ goal + tol then
        chosen := q
        break
    cur := cur.set! k (i, floatOfRat chosen)
    out := out.push (i, chosen)
  return out

/-- The values of the variables of a relation at a point: the proved values of its inputs and the
rounded values of its parameters, as Lean terms, floats and exact rationals. -/
def pointOf (rel : Relation) (d : Direction) (ins : Array Proved) (params : Array (Nat × Float)) :
    MetaM (Array Lean.Expr × Array Float × Array (Option ℚ) × Array (Nat × ℚ)) := do
  let mut values : Array Lean.Expr := Array.replicate rel.vars.size (mkConst ``Real.pi)
  let mut nums : Array Float := Array.replicate rel.vars.size 0
  let mut exacts : Array (Option ℚ) := Array.replicate rel.vars.size none
  for j in [0:rel.inputs.size] do
    if let some i := rel.inputs[j]!.var then
      values := values.set! i ins[j]!.term
      nums := nums.set! i ins[j]!.num
      exacts := exacts.set! i ins[j]!.exact
  let chosen := roundParams rel d nums params
  for (i, q) in chosen do
    values := values.set! i (← realLit q)
    nums := nums.set! i (floatOfRat q)
    exacts := exacts.set! i (some q)
  return (values, nums, exacts, chosen)

/-- A short rational bound `w` of the expression `e` of value about `x`, in the direction `d`,
with the proof of `e ≤ w` (upper) or `w ≤ e` (lower): the exact value `exact` when it is a short
rational, otherwise the value rounded outward to nine digits, then wider if the check fails. -/
def outward (d : Direction) (e : Lean.Expr) (x : Float) (exact : Option ℚ) :
    TermElabM (ℚ × Lean.Expr) := do
  let widen (q r : ℚ) : ℚ := match d with
    | .upper => q + r * (q.abs + 1 / 10 ^ 15)
    | .lower => q - r * (q.abs + 1 / 10 ^ 15)
  let candidates : Array ℚ := match exact, ratOfFloat? x with
    | some q, _ =>
      if q.den ≤ 10 ^ 9 && q.num.natAbs ≤ 10 ^ 18 then #[q] else #[roundOut d 9 q]
    | none, some q =>
      #[roundOut d 9 (widen q (1 / 10 ^ 12)), roundOut d 9 (widen q (1 / 10 ^ 9)),
        roundOut d 6 (widen q (1 / 10 ^ 6))]
    | none, none => #[]
  for w in candidates do
    let order ← match d with
      | .upper => mkAppM ``LE.le #[e, ← realLit w]
      | .lower => mkAppM ``LE.le #[← realLit w, e]
    let saved ← saveState
    try
      return (w, ← proveClosed order)
    catch _ => saved.restore
  throwError "no short bound of{indentExpr e}\nwas proved"

/-- Adds the theorem `name : type := value`, checked by the kernel, with its docstring and the
place of `ref`. It fails, and adds nothing, if the theorem rests on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. -/
def addTheorem (name : Name) (type value : Lean.Expr) (ref : Syntax) (doc : String) :
    TermElabM Unit := do
  if (← getEnv).contains name then
    throwError "`{name}` exists already; give `propagate_constants` another namespace"
  let value ← instantiateMVars value
  let before ← getEnv
  addDecl (.thmDecl { name := name, levelParams := [], type := type, value := value })
  try checkAxioms name
  catch e =>
    setEnv before
    throw e
  addDocStringCore name doc
  addDeclarationRangesFromSyntax name ref

/-- The parameters of a point, by name, with their values as trees. -/
def paramTrees (rel : Relation) (chosen : Array (Nat × ℚ)) : Array (String × Tree) :=
  chosen.map fun (i, q) ↦ (rel.vars[i]!.name, ratTree q)

/-- `certify web st ns ref memo vid` proves the value at position `vid` of the state: a proved
source is its theorem; a derived value is proved from the proved values of its inputs (proved
first) by the theorem of its derivation, as a new theorem `ns.‹constant›` for the best value of
the constant and `ns.‹constant›.step‹vid›` for an earlier one, which is then a proved source. -/
partial def certify (web : Web) (st : State) (ns : Name) (ref : Syntax)
    (memo : IO.Ref (Std.HashMap Nat Proved)) (vid : Nat) : TermElabM Proved := do
  if let some p := (← memo.get)[vid]? then return p
  let v := st.vals[vid]!
  let p ← match v.origin with
    | .source i => provedSource web i
    | .whatif => throwError "a value given by hand is not proved"
    | .derived r inputs params =>
      let ins ← inputs.mapM (certify web st ns ref memo)
      let rel := web.relations[r]!
      let c := web.constant rel.target
      let (values, nums, exacts, chosen) ← pointOf rel c.direction ins params
      let (proof, concl) ← apply rel values (inputProof web rel ins)
      let some e ← matchHolds? c concl
        | throwError "the conclusion of `{rel.decl}` is no bound of `{c.id}`"
      let out := rel.output.getD (.nat 0)
      let exact := if exacts.all (·.isSome) then
          CAS.Verified.Expr.evalRat? (fun i ↦ (exacts[i]?.join).getD 0) out
        else none
      let (w, cert) ← outward c.direction e (evalFloat (fun i ↦ nums[i]?.getD 0) out) exact
      let wTerm ← realLit w
      let some holds := c.holds | throwError "the constant `{c.id}` has no meaning in Lean"
      let some mono := c.mono | throwError "the constant `{c.id}` has no monotonicity theorem"
      let type ← whnfR (mkApp (mkConst holds) wTerm)
      let name := if st.best[c.id]? == some vid then ns ++ c.id
        else (ns ++ c.id).str s!"step{vid}"
      let relDecl := rel.decl.getD .anonymous
      addTheorem name type (mkAppN (mkConst mono) #[e, wTerm, proof, cert]) ref
        s!"The value `{showRat w}` of the constant `{c.id}`, proved by `propagate_constants` \
          from `{relDecl}` at the values of {ins.map (·.decl)}."
      let module := (← getEnv).header.mainModule
      let via : Via :=
        { relation := relDecl, inputs := ins.map (·.decl), params := paramTrees rel chosen }
      modifyEnv (sourceExt.addEntry ·
        { constant := c.id, kind := .proved, value := some (ratTree w), decl := some name,
          via := some via, module := module })
      pure { decl := name, term := wTerm, num := floatOfRat w, exact := some w }
  memo.modify (·.insert vid p)
  return p

/-- Proves the condition `k` by the relation at position `r` at its point `ev` of the state: the
theorem `ns.‹condition›`, recorded as a closing. Returns its name and its margin. -/
def certifyCondition (web : Web) (st : State) (ns : Name) (ref : Syntax)
    (memo : IO.Ref (Std.HashMap Nat Proved)) (k : Name) (r : Nat) (ev : Eval) :
    TermElabM (Name × Float) := do
  let rel := web.relations[r]!
  let ins ← ev.inputs.mapM (certify web st ns ref memo)
  let (values, nums, _, chosen) ← pointOf rel .upper ins ev.params
  let (proof, concl) ← apply rel values (inputProof web rel ins)
  let margin := (rel.closing.map fun i ↦ rel.sides[i]!.slack fun j ↦ nums[j]?.getD 0).getD 0
  let name := ns ++ k
  let relDecl := rel.decl.getD .anonymous
  addTheorem name (← instantiateMVars concl) proof ref
    s!"The condition `{k}` holds, with margin {showFloat margin}: proved by \
      `propagate_constants` from `{relDecl}` at the values of {ins.map (·.decl)}."
  let via : Via :=
    { relation := relDecl, inputs := ins.map (·.decl), params := paramTrees rel chosen }
  modifyEnv (closingExt.addEntry ·
    { condition := k, decl := name, margin := margin, via := via })
  return (name, margin)

/-! ## The commands -/

/-- `propagate_constants` computes the fixpoint of the proved values and of the derivations that
are theorems, and proves every value that improves, as a theorem `ns.‹constant›` (with
`ns.‹constant›.step‹n›` for earlier values that a proof needs), and every condition whose margin
is positive at the proved values and that no earlier theorem closes with at least that margin,
as `ns.‹condition›`. The namespace `ns` is the identifier after the command, or
`‹current namespace›.certified`. The new theorems are proved sources from then on. -/
syntax (name := propagateConstants) "propagate_constants" (ppSpace ident)? : command

/-- The elaborator of `propagate_constants`. It computes the fixpoint of the proved sources and
relations, proves in the namespace one theorem for each constant whose best value is derived and one
for each condition that closes at the proved values with a margin that no earlier theorem reaches,
and logs these theorems, the conditions that do not close, or `no new value`. -/
@[command_elab propagateConstants] def elabPropagate : CommandElab := fun stx => do
  let current ← getCurrNamespace
  let ns := if stx[1].isNone then current ++ `certified else stx[1][0].getId
  let web := Web.of (← getEnv)
  let st := fixpoint web { certified := true }
  let lines ← liftTermElabM do
    let memo ← IO.mkRef {}
    let mut lines : Array MessageData := #[]
    for c in web.consts do
      let some vid := st.best[c.id]? | continue
      unless st.vals[vid]!.origin matches .derived .. do continue
      let p ← certify web st ns stx memo vid
      lines := lines.push m!"{c.id}: {p.decl} : {(← getConstInfo p.decl).type}"
    for (k, best) in margins web st { certified := true } do
      let some (r, ev) := best | continue
      let rel := web.relations[r]!
      unless (rel.closing.map fun i ↦ rel.sides[i]!.closes ev.value).getD false do
        lines := lines.push m!"{k.id}: does not close at the proved values, margin \
          {showFloat ev.value}"
        continue
      if web.closings.any fun cl ↦ cl.condition == k.id && !better .lower ev.value cl.margin then
        continue
      let (name, margin) ← certifyCondition web st ns stx memo k.id r ev
      lines := lines.push m!"{k.id}: {name} : {(← getConstInfo name).type}, margin \
        {showFloat margin}"
    return lines
  logInfo (if lines.isEmpty then m!"no new value" else MessageData.joinSep lines.toList "\n")

/-- The value of a state as text, with its status and its origin. -/
def describe (web : Web) (st : State) (v : Val) : String :=
  match v.origin with
  | .source i =>
    let s := web.sources[i]!
    let value := showTree (s.value.getD (.nat 0))
    match s.decl with
    | some decl => s!"{value}, proved by {decl}"
    | none => s!"{value}, {v.status.word} ({s.text})"
  | .whatif => s!"{showFloat v.num}, {v.status.word}"
  | .derived r inputs _ =>
    let rel := web.relations[r]!
    let from? := (inputs.map fun i ↦ toString st.vals[i]!.constant).toList
    let source := match rel.decl with
      | some decl => toString decl
      | none => rel.citation
    s!"{showFloat v.num}, {v.status.word} from {from?} by {source}"

/-- The hypothesis of a registration as the end of a line of `#constants`, or nothing. -/
def assumingText (assuming : String) : String :=
  if assuming.isEmpty then "" else s!"; assuming {assuming}"

/-- The best proved value of a constant: the best of its proved sources. -/
def bestProved (web : Web) (c : Constant) : Option Source :=
  web.sources.foldl (init := none) fun acc s ↦
    if s.constant != c.id || s.kind != .proved then acc
    else match acc with
      | none => some s
      | some t =>
        if better c.direction (closedFloat (s.value.getD (.nat 0)))
          (closedFloat (t.value.getD (.nat 0))) then some s else acc

/-- The best theorem that a condition holds: the one with the largest margin. -/
def bestClosing (web : Web) (k : Condition) : Option Closing :=
  web.closings.foldl (init := none) fun acc cl ↦
    if cl.condition != k.id then acc
    else match acc with
      | none => some cl
      | some other => if other.margin < cl.margin then some cl else acc

/-- `#constants` lists every constant with its best value, the status and the origin of that
value, and its best proved value when that is another one, and every condition with its best
margin and its best theorem. The values are those of the fixpoint of all sources and relations,
proved or not. -/
syntax (name := constantsCmd) "#constants" : command

/-- The elaborator of `#constants`. It computes the fixpoint of all sources and relations and logs
one line for each constant and one for each condition. -/
@[command_elab constantsCmd] def elabConstants : CommandElab := fun _ => do
  let web := Web.of (← getEnv)
  let st := fixpoint web {}
  let mut lines : Array String := #["constants:"]
  for c in web.consts do
    let best := st.best[c.id]?.map (st.vals[·]!)
    let shown := (best.map (describe web st)).getD "no value"
    let proved := match bestProved web c, best with
      | some s, some v =>
        if v.origin matches .source _ && v.status == Status.proved then ""
        else s!"; proved {showTree (s.value.getD (.nat 0))} by {s.decl.getD .anonymous}"
      | some s, none => s!"; proved {showTree (s.value.getD (.nat 0))} by {s.decl.getD .anonymous}"
      | none, _ => ""
    lines := lines.push s!"  {c.id} ({c.direction.word}): {shown}{proved}{assumingText c.assuming}"
  lines := lines.push "conditions:"
  for (k, best) in margins web st {} do
    let shown := match best with
      | some (r, ev) =>
        let status := if web.relations[r]!.decl.isSome &&
            ev.inputs.all (st.vals[·]!.status == Status.proved) then "at proved values"
          else "derived"
        s!"margin {showFloat ev.value}, {status}"
      | none => "no margin"
    let proved := match bestClosing web k, best with
      | some cl, some (_, ev) =>
        if better .lower ev.value cl.margin then
          s!"; proved by {cl.decl} with margin {showFloat cl.margin}"
        else s!"; proved by {cl.decl}"
      | some cl, none => s!"; proved by {cl.decl} with margin {showFloat cl.margin}"
      | none, _ => ""
    lines := lines.push s!"  {k.id}: {shown}{proved}{assumingText k.assuming}"
  logInfo (String.intercalate "\n" lines.toList)

/-- `#constants_whatif c := v` computes the fixpoint of all sources and relations with the value
`v` for the constant `c` in place of its sources and derivations, and lists the constants whose
best values and the conditions whose margins change. Nothing of it is certified. -/
syntax (name := whatIfCmd) "#constants_whatif " ident " := " term : command

/-- The elaborator of `#constants_whatif`. It refuses an identifier that is no registered constant,
evaluates the term as a closed real number, computes the fixpoint with and without that value, and
logs the constants and the margins that differ. -/
@[command_elab whatIfCmd] def elabWhatIf : CommandElab := fun stx => do
  let id := stx[1].getId.eraseMacroScopes
  let env ← getEnv
  unless (constant? env id).isSome do
    throwErrorAt stx[1] "`{id}` is no registered constant"
  let x ← liftTermElabM do
    let e ← Term.elabTermEnsuringType stx[3] (mkConst ``Real)
    Term.synthesizeSyntheticMVarsNoPostponing
    return closedFloat (← treeOf #[] (← instantiateMVars e))
  let web := Web.of env
  let base := fixpoint web {}
  let what := fixpoint web { override := some (id, x) }
  let value (st : State) (c : Name) : Option Float := st.best[c]?.map (st.vals[·]!.num)
  let show? (x : Option Float) : String := (x.map showFloat).getD "none"
  let mut lines : Array String := #[s!"what if {id} = {showFloat x}; nothing below is certified:"]
  for c in web.consts do
    let (a, b) := (value base c.id, value what c.id)
    let same := match a, b with
      | some a, some b => !better .upper a b && !better .upper b a
      | none, none => true
      | _, _ => false
    unless same do lines := lines.push s!"  {c.id}: {show? a} → {show? b}"
  let before := margins web base {}
  let after := margins web what {}
  for ((k, a), (_, b)) in before.zip after do
    let (a, b) := (a.map (·.2.value), b.map (·.2.value))
    let same := match a, b with
      | some a, some b => !better .upper a b && !better .upper b a
      | none, none => true
      | _, _ => false
    unless same do lines := lines.push s!"  {k.id}: margin {show? a} → {show? b}"
  logInfo (String.intercalate "\n" lines.toList)

/-! ## The record -/

/-- A float as JSON, or `null` when it is not finite: its value rounded to twelve significant
digits, so that a small value keeps its digits and does not become `0`. -/
def numJson (x : Float) : Json :=
  match ratOfFloat? x with
  | none => .null
  | some q =>
    if q == 0 then .num ⟨0, 0⟩
    else
      let k := 11 - magnitude q
      let n := (q * tenPow k + 1 / 2).floor
      if 0 ≤ k then .num ⟨n, k.toNat⟩ else .num ⟨n * 10 ^ (-k).toNat, 0⟩

/-- A tree as JSON: `op` names the constructor of `CAS.Verified.Expr`; `args` are the
subexpressions; `value` (for `nat` and `int`), `num` and `den` (for `rat`) are integers written as
strings; `index` is the variable of `var` and `exponent` the natural exponent of `pow`. -/
partial def treeJson : Tree → Json
  | .nat n => Json.mkObj [("op", "nat"), ("value", toString n)]
  | .int n => Json.mkObj [("op", "int"), ("value", toString n)]
  | .rat a b => Json.mkObj [("op", "rat"), ("num", toString a), ("den", toString b)]
  | .pi => Json.mkObj [("op", "pi")]
  | .e => Json.mkObj [("op", "e")]
  | .var i => Json.mkObj [("op", "var"), ("index", toJson i)]
  | .add a b => node "add" #[a, b]
  | .mul a b => node "mul" #[a, b]
  | .sub a b => node "sub" #[a, b]
  | .div a b => node "div" #[a, b]
  | .neg a => node "neg" #[a]
  | .pow a n => Json.mkObj [("op", "pow"), ("args", Json.arr #[treeJson a]),
      ("exponent", toJson n)]
  | .sin a => node "sin" #[a]
  | .cos a => node "cos" #[a]
  | .atan a => node "atan" #[a]
  | .asin a => node "asin" #[a]
  | .acos a => node "acos" #[a]
  | .exp a => node "exp" #[a]
  | .log a => node "log" #[a]
  | .sqrt a => node "sqrt" #[a]
  | .rpow a b => node "rpow" #[a, b]
where
  /-- A constructor with subexpressions. -/
  node (op : String) (args : Array Tree) : Json :=
    Json.mkObj [("op", op), ("args", Json.arr (args.map treeJson))]

/-- An optional string as JSON. -/
def strJson (s : Option String) : Json := (s.map Json.str).getD .null

/-- The module, the file and the line of a registration: those of the declaration when there is
one, those of the command otherwise. -/
def placeJson (decl : Option Name) (module : Name) (line : Nat) : CoreM (List (String × Json)) := do
  let env ← getEnv
  let (module, line) ← match decl with
    | some d => do
      let ranges ← findDeclarationRanges? d
      pure (Questions.moduleOf env d, (ranges.map (·.range.pos.line)).getD line)
    | none => pure (module, line)
  return [("module", toString module), ("file", (toString module).replace "." "/" ++ ".lean"),
    ("line", toJson line)]

/-- A closed tree as JSON with its value: `expr` (the tree), `text`, `value` (a float) and `exact`
(the exact rational, or `null`). -/
def valueJson (t : Tree) : List (String × Json) :=
  [("expr", treeJson t), ("text", showTree t), ("value", numJson (closedFloat t)),
    ("exact", strJson ((exact? t).map fun q ↦ s!"{q.num}/{q.den}"))]

/-- How `propagate_constants` proved something, as JSON. -/
def viaJson : Option Via → Json
  | none => .null
  | some via => Json.mkObj [("relation", Questions.shown via.relation),
      ("inputs", Json.arr (via.inputs.map fun n ↦ Json.str (Questions.shown n))),
      ("params", Json.arr (via.params.map fun (n, t) ↦
        Json.mkObj ([("name", Json.str n)] ++ valueJson t)))]

/-- A value of a state as JSON: `value`, `status`, and `from`, the source (`source`, the position
in the list `sources` of its constant) or the derivation (`relation`, the position in the list
`relations`; `inputs`, the constants; `params`, name and value). -/
def valJson (web : Web) (st : State) (v : Val) : Json :=
  let origin := match v.origin with
    | .source i =>
      let s := web.sources[i]!
      Json.mkObj [("kind", "source"), ("name", strJson (s.decl.map Questions.shown)),
        ("index", toJson (sourceIndex web i))]
    | .whatif => Json.mkObj [("kind", "whatif")]
    | .derived r inputs params =>
      let rel := web.relations[r]!
      Json.mkObj [("kind", "relation"), ("relation", toJson r),
        ("inputs", Json.arr (inputs.map fun i ↦ Json.str (toString st.vals[i]!.constant))),
        ("params", Json.arr (params.map fun (i, x) ↦
          Json.mkObj [("name", Json.str rel.vars[i]!.name), ("value", numJson x)]))]
  Json.mkObj [("value", numJson v.num), ("status", v.status.word), ("from", origin)]
where
  /-- The position of the source `i` among the sources of its constant. -/
  sourceIndex (web : Web) (i : Nat) : Nat :=
    let c := web.sources[i]!.constant
    ((List.range i).filter (web.sources[·]!.constant == c)).length

/-- A relation as JSON (see `Constants/README.md`). -/
def relationJson (web : Web) (st : State) (r : Nat) : MetaM Json := do
  let rel := web.relations[r]!
  let names := rel.vars.map (·.name)
  let statement ← match rel.decl with
    | some d => pure (Json.str (toString (← ppExpr (← getConstInfo d).type)))
    | none => pure .null
  let place ← placeJson rel.decl rel.module rel.line
  let ev := evaluate web st rel
  let trees := rel.output.toList ++ rel.sides.toList.flatMap fun s ↦ [s.lhs, s.rhs]
  return Json.mkObj ([("index", toJson r), ("kind", rel.kind.word), ("target", toString rel.target),
    ("name", strJson (rel.decl.map Questions.shown)),
    ("status", if rel.decl.isSome then "theorem" else "printed"),
    ("citation", rel.citation), ("statement", statement)] ++ place ++ [
    ("variables", Json.arr (rel.vars.map fun v ↦ Json.mkObj [("name", v.name),
      ("role", if v.constant.isSome then "input" else "parameter"),
      ("constant", strJson (v.constant.map toString))])),
    ("inputs", Json.arr (rel.inputs.map fun i ↦ Json.mkObj [("constant", toString i.constant),
      ("variable", (i.var.map toJson).getD .null),
      ("fixed", (i.fixed.map fun t ↦ Json.mkObj (valueJson t)).getD .null)])),
    ("sides", Json.arr (rel.sides.map fun s ↦ Json.mkObj [("lhs", treeJson s.lhs),
      ("rel", s.rel.symbol), ("rhs", treeJson s.rhs),
      ("text", s!"{render names s.lhs} {s.rel.symbol} {render names s.rhs}")])),
    ("output", (rel.output.map treeJson).getD .null),
    ("outputText", strJson (rel.output.map (render names))),
    ("closing", (rel.closing.map toJson).getD .null),
    ("shared", trees.all shared),
    ("at", match ev with
      | some ev => Json.mkObj [("value", numJson ev.value),
          ("inputs", Json.arr (ev.inputs.map fun i ↦ Json.str (toString st.vals[i]!.constant))),
          ("params", Json.arr (ev.params.map fun (i, x) ↦
            Json.mkObj [("name", Json.str names[i]!), ("value", numJson x)]))]
      | none => .null)])

/-- The statement of a definition `holds` as Lean prints its value, or `null`. -/
def statementJson (holds : Option Name) : MetaM Json := do
  let some h := holds | return .null
  let value := (← getConstInfo h).value?.getD (.const h [])
  return Json.str (toString (← ppExpr value))

/-- The record of the web as JSON, for a site (see `Constants/README.md`): `constants` with their
sources, their best proved value (`proved`) and their best value (`best`); `conditions` with their
best theorem (`proved`) and their best margin (`best`); `relations`, the derivations and
conditions with their expressions as trees; `stamp`, the modules that registered something with
the digests of their source texts, and `script`, the file and the digest of the script that wrote
the record (`null` when none is given). The best values are those of the fixpoint of all sources
and relations. -/
def record (env : Environment) (script : Json := .null) : MetaM Json := do
  let web := Web.of env
  let st := fixpoint web {}
  let mut consts : Array Json := #[]
  for c in web.consts do
    let place ← placeJson none c.module c.line
    let statement ← statementJson c.holds
    let mut srcs : Array Json := #[]
    for s in web.sources do
      if s.constant != c.id then continue
      let place ← placeJson s.decl s.module s.line
      srcs := srcs.push (Json.mkObj ([("kind", Json.str s.kind.word), ("citation", s.text),
        ("written", strJson (if s.written.isEmpty then none else some s.written)),
        ("name", strJson (s.decl.map Questions.shown)), ("via", viaJson s.via)] ++
        ((s.value.map valueJson).getD []) ++ place))
    let proved := match bestProved web c with
      | some s => Json.mkObj ([("name", strJson (s.decl.map Questions.shown))] ++
          valueJson (s.value.getD (.nat 0)))
      | none => .null
    let best := match st.best[c.id]? with
      | some i => valJson web st st.vals[i]!
      | none => .null
    consts := consts.push (Json.mkObj ([("id", Json.str (toString c.id)), ("text", c.text),
      ("direction", c.direction.word), ("unit", c.unit),
      ("assuming", strJson (if c.assuming.isEmpty then none else some c.assuming)),
      ("holds", strJson (c.holds.map toString)), ("mono", strJson (c.mono.map toString)),
      ("statement", statement)] ++ place ++
      [("sources", Json.arr srcs), ("proved", proved), ("best", best)]))
  let mut conds : Array Json := #[]
  for (k, best) in margins web st {} do
    let place ← placeJson none k.module k.line
    let proved := match bestClosing web k with
      | some cl => Json.mkObj [("name", Questions.shown cl.decl), ("margin", numJson cl.margin),
          ("via", viaJson (some cl.via))]
      | none => .null
    let best := match best with
      | some (r, ev) => Json.mkObj [("relation", toJson r), ("margin", numJson ev.value)]
      | none => .null
    let meaning ← statementJson k.holds
    conds := conds.push (Json.mkObj ([("id", Json.str (toString k.id)), ("text", k.text),
      ("assuming", strJson (if k.assuming.isEmpty then none else some k.assuming)),
      ("holds", strJson (k.holds.map toString)), ("statement", meaning)] ++
      place ++ [("proved", proved), ("best", best)]))
  let rels ← (List.range web.relations.size).toArray.mapM (relationJson web st)
  let stamp := (digests env).map fun (m, d) ↦ Json.mkObj [("module", toString m),
    ("file", (toString m).replace "." "/" ++ ".lean"), ("digest", d)]
  return Json.mkObj [("constants", Json.arr consts), ("conditions", Json.arr conds),
    ("relations", Json.arr rels), ("stamp", Json.arr stamp), ("script", script)]

/-- `#constants_json "file"` writes the record of the web (`Constants.record`) to the file as
JSON, with the file and the digest of the script that runs the command. The path is relative to
the folder in which Lean runs. -/
syntax (name := constantsJson) "#constants_json " str : command

/-- The elaborator of `#constants_json`. It writes `Constants.record` of the present environment to
the file, with the name and the digest of the file that runs the command, and logs how many
constants, conditions and relations it wrote. -/
@[command_elab constantsJson] def elabConstantsJson : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let file ← getFileName
  let source := (← getFileMap).source
  let script := Json.mkObj [("file", file), ("digest", digest source)]
  let json ← liftTermElabM (record (← getEnv) script)
  IO.FS.writeFile path (json.pretty 100 ++ "\n")
  let web := Web.of (← getEnv)
  logInfo s!"{web.consts.size} constants, {web.conds.size} conditions and \
    {web.relations.size} relations written to {path}"

/-- `#constants_axioms` checks that every theorem of the web rests on `propext`,
`Classical.choice` and `Quot.sound` only: the theorems of the proved sources, of the derivations
and the conditions, of the closings and of the monotonicity of the constants. It fails and names
every theorem that rests on another axiom. -/
syntax (name := constantsAxioms) "#constants_axioms" : command

/-- The elaborator of `#constants_axioms`. It collects the axioms of each theorem of the web once
and throws an error that names every theorem with an axiom other than `propext`, `Classical.choice`
and `Quot.sound`; otherwise it logs the number of theorems that it checked. -/
@[command_elab constantsAxioms] def elabConstantsAxioms : CommandElab := fun _ => do
  let web := Web.of (← getEnv)
  let decls := web.sources.filterMap (·.decl) ++ web.relations.filterMap (·.decl) ++
    web.closings.map (·.decl) ++ web.consts.filterMap (·.mono)
  let mut seen : Std.HashSet Name := {}
  let mut bad : Array MessageData := #[]
  for d in decls do
    if seen.contains d then continue
    seen := seen.insert d
    let extra := (← liftCoreM (collectAxioms d)).filter (!standardAxiom ·)
    unless extra.isEmpty do bad := bad.push m!"{d}: {extra.toList}"
  unless bad.isEmpty do
    throwError m!"theorems of the web that rest on other axioms:\n\
      {MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{seen.size} theorems of the web rest on propext, Classical.choice and Quot.sound \
    only"

end Constants
