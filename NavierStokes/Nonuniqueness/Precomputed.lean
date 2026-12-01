/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.NatLiteralPrivate
public import CAS.Numerics.ComputedLiteral
public meta import CAS.Numerics.NatLiteralPrivate
public meta import CAS.Numerics.ComputedLiteral
public import Lean.Exception

/-!
# Precomputed literals

`precomputed% size hash t`, for a literal term `t` (`nat_literal% e`, `nat_literal_priv% e` or
`computed_nat% e`), is the literal that `t` elaborates to, with the value of `e` read from a data
file instead of computed during elaboration. The file of the declaration `d` of the module
`NavierStokes.Nonuniqueness.A.B.M` is `NavierStokes/Nonuniqueness/Data/A/B/M/d.bin` (`d` the last
component of the declaration name) below the source root of the module, the directory its module
name is relative to, so the data of the proof sit in its own folder. It holds the value in
little-endian bytes without a trailing zero byte, so no bytes for `0`; `size` is its length in
bytes and `hash` its `ByteArray.hash`, and a file of another length or hash is an error.

The result is the expression that `t` gives for the same value, with the same auxiliary
definitions. As with `t`, the literal is data and proves nothing by itself, so `precomputed%`
belongs only where theorems about the literal are checked by the kernel against its value, as
for every literal of the certificate modules. The term `e` is still elaborated as a closed
natural number, without being evaluated, so that it keeps type-checking against the definitions
it names. One literal per declaration: two declarations of a module whose names end in the same
component would share a file.

The option `precomputed.mode` decides what happens to `e`. `read`, the default, does not evaluate
it. `verify` elaborates `t` as written, which computes `e`, and fails unless the value equals the
file. `write` elaborates `t` and writes the file. Both log the position of the site with the size
and hash of the file; `scripts/precomputed.py` runs these two modes over modules and puts the new
sizes and hashes into the sources. The option is registered by a `meta import` of this module.
-/

register_option precomputed.mode : String := {
  defValue := "read"
  descr := "precomputed% literals: read their data files (read), compute their terms and compare \
    (verify), or compute them and write the files (write)"
}

public meta section

namespace NavierStokes.Nonuniqueness

open Lean Elab Term Meta CAS.Numerics

/-- `precomputed% size hash t` is the literal of `t` with its value read from the data file of the
declaration, which has `size` bytes and hash `hash`. -/
syntax (name := precomputed) "precomputed% " num num term : term

/-- The natural number with the little-endian bytes `bytes[lo:hi]`, split by halving. -/
partial def natOfBytes (bytes : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo + 8 then Id.run do
    let mut n := 0
    for i in [0:hi - lo] do
      n := n ||| (bytes.get! (lo + i)).toNat <<< (8 * i)
    return n
  else
    let mid := lo + (hi - lo) / 2
    natOfBytes bytes lo mid ||| natOfBytes bytes mid hi <<< (8 * (mid - lo))

/-- The `size` little-endian bytes of `n < 2 ^ (8 * size)`, split by halving. -/
partial def bytesOfNat (n size : Nat) : ByteArray :=
  if size ≤ 8 then Id.run do
    let mut out := ByteArray.emptyWithCapacity size
    for i in [0:size] do
      out := out.push (n >>> (8 * i)).toUInt8
    return out
  else
    let low := size / 2
    bytesOfNat (n % 2 ^ (8 * low)) low ++ bytesOfNat (n >>> (8 * low)) (size - low)

/-- The number of bytes of `n` without trailing zero bytes. -/
def byteLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 / 8 + 1

/-- A hash as `0x` and sixteen hexadecimal digits. -/
def hashString (h : UInt64) : String :=
  let digits := Nat.toDigits 16 h.toNat
  "0x" ++ String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The data file of the declaration `decl` of the current module
`NavierStokes.Nonuniqueness.A.B.M`: `NavierStokes/Nonuniqueness/Data/A/B/M/d.bin` below the source
root, `d` the last component of `decl`. The source root is the directory of the source file, one
level up per further component of the module name. -/
def dataFile (decl : Name) : CoreM System.FilePath := do
  let lib := `NavierStokes.Nonuniqueness
  let mod ← getMainModule
  unless lib.isPrefixOf mod do
    throwError "precomputed%: the module {mod} is not below {lib}"
  let source ← IO.FS.realPath (← getFileName)
  let parts := mod.components
  let mut root := source
  for _ in parts do
    root := root.parent.getD root
  let data := (lib.components.foldl (fun path part ↦ path / part.toString) root) / "Data"
  let dir := (parts.drop lib.getNumParts).foldl (fun path part ↦ path / part.toString) data
  return dir / s!"{(decl.componentsRev.headD .anonymous).toString}.bin"

/-- The bytes of the file `path`, which must have `size` bytes and hash `hash`. -/
def readPinned (path : System.FilePath) (size hash : Nat) : CoreM ByteArray := do
  unless ← path.pathExists do
    throwError "precomputed%: no data file {path}"
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == size && bytes.hash.toNat == hash do
    throwError "precomputed%: {path} has {bytes.size} bytes and hash {hashString bytes.hash}, \
      not {size} bytes and hash {hashString hash.toUInt64}"
  if bytes.size > 0 && bytes.get! (bytes.size - 1) == 0 then
    throwError "precomputed%: {path} ends in a zero byte"
  return bytes

/-- The value of a literal of `nat_literal%`, `nat_literal_priv%` or `computed_nat%`: a natural
literal, possibly behind `OfNat.ofNat` or the auxiliary definition that holds it. -/
partial def literalValue (e : Expr) : MetaM Nat := do
  match e.consumeMData with
  | .lit (.natVal n) => return n
  | .const name _ =>
    let some (.defnInfo info) := (← getEnv).find? name
      | throwError "precomputed%: {name} is not a definition"
    literalValue info.value
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then literalValue (e.getArg! 1)
    else throwError "precomputed%: {e} is not a natural literal"

/-- The syntax kinds of the literal terms that `precomputed%` takes. -/
def literalKinds : List SyntaxNodeKind := [``natLiteral, ``natLiteralPriv, ``computedNat]

/-- Elaborate the term `e` of a literal term as a closed natural number, as `evalTerm` does before
it evaluates (the environment restored afterwards, metavariables reported), without evaluating it;
`priv` elaborates it as in a private declaration, as `nat_literal_priv%` does. -/
def checkTerm (e : Term) (priv : Bool) : TermElabM Unit := do
  let act : TermElabM Unit := withoutModifyingEnv do
    let v ← elabTermEnsuringType e (mkConst ``Nat)
    synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if (← logUnassignedUsingErrorInfos (← getMVars v)) then throwAbortTerm
    if v.hasFVar then throwErrorAt e "precomputed%: the term is not closed"
  if priv then withoutExporting act else act

/-- The literal that `t` elaborates to when its term has the value `value`, built as the
elaborator of `t` builds it, after `checkTerm` on the term of `t`. -/
def precomputedLiteral (t : Term) (value : Nat) : TermElabM Expr := do
  let natLiteral : TermElabM Expr := do
    let name ← mkAuxDeclName `_natLiteral
    let result ← mkCompactNatLiteral name value
    setReducibilityStatus name .irreducible
    return result
  match t with
  | `(nat_literal% $e) => checkTerm e false; natLiteral
  | `(nat_literal_priv% $e) => checkTerm e true; natLiteral
  | `(computed_nat% $e) =>
    checkTerm e false
    if value < 2 ^ compactLiteralBits then return mkRawNatLit value
    mkCompactNatLiteral (← mkAuxDeclName `_computedNat) value
  | _ => throwUnsupportedSyntax

/-- Log `precomputed% file:line:column path size hash` for the site `stx` (for a site written by a
command, the position of the command) and the bytes of its data file. -/
def logSite (stx : Syntax) (path : System.FilePath) (bytes : ByteArray) :
    TermElabM Unit := do
  let pos := (← getFileMap).toPosition (stx.getPos?.getD 0)
  logInfo m!"precomputed% {← getFileName}:{pos.line}:{pos.column} {path} {bytes.size} \
    {hashString bytes.hash}"

/-- Elaborate `precomputed% size hash t` as described in the module documentation. -/
@[term_elab precomputed] def elabPrecomputed : TermElab := fun stx expectedType? ↦ do
  let `(precomputed% $size:num $hash:num $t) := stx | throwUnsupportedSyntax
  unless literalKinds.any t.raw.isOfKind do
    throwErrorAt t "precomputed% takes nat_literal%, nat_literal_priv% or computed_nat%"
  let some decl ← getDeclName? | throwError "precomputed% is used outside a declaration"
  let path ← dataFile decl
  match (← getOptions).get `precomputed.mode "read" with
  | "read" =>
    let bytes ← readPinned path size.getNat hash.getNat
    precomputedLiteral t (natOfBytes bytes 0 bytes.size)
  | "verify" =>
    let result ← elabTerm t expectedType?
    let bytes ← readPinned path size.getNat hash.getNat
    unless natOfBytes bytes 0 bytes.size == (← literalValue result) do
      throwError "precomputed%: {path} does not hold the value of the term"
    logSite stx path bytes
    return result
  | "write" =>
    let result ← elabTerm t expectedType?
    let value ← literalValue result
    let bytes := bytesOfNat value (byteLength value)
    IO.FS.createDirAll (path.parent.getD ".")
    IO.FS.writeBinFile path bytes
    logSite stx path bytes
    return result
  | mode => throwError "precomputed%: unknown precomputed.mode {mode}; use read, verify or write"

end NavierStokes.Nonuniqueness
