/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Small
public import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public import CAS.Numerics.LowRankLDL

/-!
# The parameters and rows of the even K₆ certificate

The field `k6` of `EvenCaptureCertificate` is checked through a packed LDLᵀ factorization of a
`1257 × 1257` integer matrix, and its format and rows are set up here. `evenK6Params` fixes the
format, 1257 rows in slots of 106 bits, `evenK6Mrow` gives the rows of
`-c A + diag(g) + V diag(t) Vᵀ`, and `evenK6Lam` and `evenK6Cnum` are the eigenvalue and eigenvector
numerators. `evenK6Params_valid` checks by `decide` that the parameters are valid. The 50 shards
`K6Rows00` to `K6Rows49` check the rows, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6` joins them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The parameters of the packed LDLᵀ rows of the even K₆ certificate. -/
def evenK6Params : PackedLDLParams where
  width := 106
  size := 1257
  rank := 1257
  matrixBits := 73
  factorBits := 37
  residualBits := 46
  scale := 1
  shift := 494571159923373760
  diagonalBound := 1

/-- The low-rank weights `t_j`. -/
def evenK6Tw (j : ℕ) : ℕ := Nat.sub (slot 64 j (evenK6T.getNat 0)) (slotBias 64)

/-- The eigenvector numerators. -/
def evenK6Cnum (k : Fin 1257) (j : Fin 19) : ℤ := evenEigenvectorNumerator k j

/-- The capture eigenvalue numerators `4095 n_j` on the grid `2 ^ (-108)`. -/
def evenK6Lam (j : Fin 19) : ℤ := evenEigenvalueNumerator j * 4095

/-- The rows of `-c A + diag(g) + V diag(t) Vᵀ`. -/
def evenK6Mrow : ℕ → ℕ :=
  lowRankRow 106 1257 19 2251799813685248 4294967296
    evenCapA.getNat evenK6V.getNat evenK6Tw evenCapG

/-- The unit diagonal of the factor. -/
def evenK6D (_ : ℕ) : ℕ := 1

/-- Entry `(i, k)` of the stored rows `evenK6Lz`, as a signed integer. -/
def evenK6Lzf (i k : Fin 19) : ℤ := signedSlot 316 k.val (evenK6Lz.getNat i.val)
/-- Entry `k` of the stored row `evenK6Dz`, as a natural number. -/
def evenK6Dzf (k : Fin 19) : ℕ := Int.toNat (signedSlot 316 k.val (evenK6Dz.getNat 0))
/-- Entry `(i, k)` of the stored rows `evenK6Lk`, as a signed integer. -/
def evenK6Lkf (i k : Fin 19) : ℤ := signedSlot 316 k.val (evenK6Lk.getNat i.val)
/-- Entry `k` of the stored row `evenK6Dk`, as a natural number. -/
def evenK6Dkf (k : Fin 19) : ℕ := Int.toNat (signedSlot 316 k.val (evenK6Dk.getNat 0))

/-- The even packed LDLᵀ parameters for 1257 rows in 106-bit slots satisfy the width,
rank, and no-carry inequalities in `PackedLDLParams.valid`, before any row checks. -/
theorem evenK6Params_valid : evenK6Params.valid = true := by decide

end NavierStokes.Nonuniqueness.Ball
