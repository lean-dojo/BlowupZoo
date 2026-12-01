/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel
public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrices.E0
public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrices.E1
public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrices.E2
public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrices.E3
public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrices.E4
public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrices.E5
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Kernel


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
      Bool.false_eq_true, ↓reduceIte, Int.Internal.Linear.sub_fold, qMat0fLit_eq, qMat0tLit_eq,
      qMat1fLit_eq,
      qMat1tLit_eq, qMat2fLit_eq, qMat2tLit_eq, qMat3fLit_eq, qMat3tLit_eq, qMat4fLit_eq,
      qMat4tLit_eq, qMat5fLit_eq, qMat5tLit_eq, add_sub_cancel_right]

/-- The moment row plus the bias. -/
def momentLit : ℕ := computed_nat% (Int.toNat (Int.add momentRowZ (zBias 128 1597)))

/-- As an integer, the stored moment literal is the `1597`-slot row `momentRowZ` plus
`zBias 128 1597`; its rounded cosine moments use `128`-bit slots at scale `2^48`. -/
theorem momentLit_eq : (momentLit : ℤ) = Int.add momentRowZ (zBias 128 1597) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
