#!/usr/bin/env python3
"""Generate the shared data modules of the Gram kernel: QGram/AngData.lean (angular rows),
QGram/QMatrices/E0..E5.lean (the coefficient matrices with their row checks) and QGram/QData.lean
(the matrices by entry and the moment row).

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Ball/gram-data.py
"""
import os
DEV = 'NavierStokes/Nonuniqueness/Ball/QGram'
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Kernel
"""
def write(name, body):
    open(os.path.join(DEV, name), 'w').write(body)

# angular rows
L = [HDR, """
/-!
# The angular rows of the Gram kernel

The two-sided rows `angRowZ false l` (`S_l`) and `angRowZ true l` (`S_l'`), `l < 100`, as biased
natural literals computed during elaboration, and the kernel check that they are the rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
"""]
for l in range(100):
    for nm, b in (('Cos', 'false'), ('Sin', 'true')):
        L.append(f"""
/-- The row `angRowZ {b} {l}` plus the bias. -/
def ang{nm}Lit{l} : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ {b} {l}) (zBias 128 199)))""")
L.append("""
/-- The angular row of degree `l` from the literals. -/
def angLit (isSin : Bool) (l : ℕ) : ℕ :=
  match isSin, l with""")
for l in range(100):
    L.append(f"  | false, {l} => angCosLit{l}")
    L.append(f"  | true, {l} => angSinLit{l}")
L.append("  | _, _ => 0")
L.append("""
/-- The literals are the biased angular rows. -/
theorem angLit_eq : ∀ l : Fin 100, ∀ isSin : Bool,
    (angLit isSin l : ℤ) = Int.add (angRowZ isSin l) (zBias 128 199) := by
  cega [fast, batch := 20]

end NavierStokes.Nonuniqueness.Ball
""")
write('AngData.lean', "\n".join(L))

# coefficient matrices: one module per entry
QHDR = HDR.replace("public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel\n",
    "public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrixCheck\n").replace(
    "public import CAS.Numerics.Tactic\n", "")
os.makedirs(os.path.join(DEV, 'QMatrices'), exist_ok=True)
for s in range(6):
    L = [QHDR, f"""
/-!
# The coefficient matrices of entry `{s}`

The matrices `qMatrix64 {s} false` and `qMatrix64 {s} true` as biased natural literals computed
during elaboration. The kernel checks every literal by its size and empty slots (`qEdgeOk`) and
by its ten blocks of thirty radial rows against the grid shards (`qBlockOk`), which give the
matrix (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
"""]
    for rv in ('false', 'true'):
        n = f"qMat{s}{rv[0]}"
        L.append(f"""
/-- The matrix `qMatrix64 {s} {rv}` plus the bias. -/
def {n}Lit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 {s} {rv}) (zBias 128 45300)))

private theorem {n}_edge : qEdgeOk {n}Lit = true := by decide +kernel
""")
        for b in range(10):
            L.append(f"""private theorem {n}_b{b} :
    qBlockOk {rv} {n}Lit {b} (gridWidth {s} {b}) (gridLeaf {s} {b}) = true := by
  decide +kernel
""")
        bl = ", ".join(f"{n}_b{b}" for b in range(5)) + ",\n      " + ", ".join(
            f"{n}_b{b}" for b in range(5, 10))
        L.append(f"""/-- The stored matrix of entry `{s}` in {'reversed' if rv == 'true' else 'forward'} column order,
cast to `ℤ`, equals `qMatrix64 {s} {rv}` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem {n}Lit_eq : ({n}Lit : ℤ) = qMatrix64 {s} {rv} + zBias 128 45300 :=
  qMatrixLit_eq {s} {rv} {n}_edge fun b hb ↦ by
    interval_cases b
    exacts [{bl}]
""")
    L.append("end NavierStokes.Nonuniqueness.Ball\n")
    write(f'QMatrices/E{s}.lean', "\n".join(L))

# the matrices by entry and the moment row
imports = "".join(f"public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrices.E{s}\n"
    for s in range(6))
L = [HDR.replace("public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel\n",
    "public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel\n" + imports), """
/-!
# The coefficient matrices by entry and the moment row of the Gram kernel

`qMatLit s rev` reads the matrix literal of entry `s` (`QMatrices/E0`, …, `QMatrices/E5`), which
is `qMatrix64 s rev` (`qMatLit_eq`); the moment row `momentRowZ` is a biased natural literal
computed during elaboration and checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The coefficient matrix of entry `s` from the literals, as a signed row. -/
def qMatLit (s : Fin 6) (rev : Bool) : ℤ :=
  Int.sub (if rev then (if s = 0 then qMat0tLit else if s = 1 then qMat1tLit else
      if s = 2 then qMat2tLit else if s = 3 then qMat3tLit else if s = 4 then qMat4tLit
      else qMat5tLit : ℕ)
    else (if s = 0 then qMat0fLit else if s = 1 then qMat1fLit else if s = 2 then qMat2fLit
      else if s = 3 then qMat3fLit else if s = 4 then qMat4fLit else qMat5fLit : ℕ))
    (zBias 128 45300)

/-- For each of the six entries and either column order, selecting and unbiasing the stored
literal recovers the signed coefficient matrix `qMatrix64`. -/
theorem qMatLit_eq (s : Fin 6) (rev : Bool) : qMatLit s rev = qMatrix64 s rev := by
  unfold qMatLit
  fin_cases s <;> cases rev <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      Bool.false_eq_true, ↓reduceIte, Int.Internal.Linear.sub_fold, qMat0fLit_eq, qMat0tLit_eq, qMat1fLit_eq,
      qMat1tLit_eq, qMat2fLit_eq, qMat2tLit_eq, qMat3fLit_eq, qMat3tLit_eq, qMat4fLit_eq,
      qMat4tLit_eq, qMat5fLit_eq, qMat5tLit_eq, add_sub_cancel_right]

/-- The moment row plus the bias. -/
def momentLit : ℕ := computed_nat% (Int.toNat (Int.add momentRowZ (zBias 128 1597)))

/-- As an integer, the stored moment literal is the `1597`-slot row `momentRowZ` plus
`zBias 128 1597`; its rounded cosine moments use `128`-bit slots at scale `2^48`. -/
theorem momentLit_eq : (momentLit : ℤ) = Int.add momentRowZ (zBias 128 1597) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
"""]
write('QData.lean', "\n".join(L))
print('ok')
