/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Small
public import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public import CAS.Numerics.LowRankLDL

/-!
# The parameters and rows of the odd K₆ certificate

The field `k6` of `OddCaptureCertificate` is checked through a packed LDLᵀ factorization of a
`1260 × 1260` integer matrix, and its format and rows are set up here. `oddK6Params` fixes the
format, 1260 rows in slots of 109 bits, `oddK6Mrow` gives the rows of
`-c A + diag(g) + V diag(t) Vᵀ`, and `oddK6Lam` and `oddK6Cnum` are the eigenvalue and eigenvector
numerators. `oddK6Params_valid` checks by `decide` that the parameters are valid. The 50 shards
`K6Rows00` to `K6Rows49` check the rows, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` joins them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The parameters of the packed LDLᵀ rows of the odd K₆ certificate. -/
def oddK6Params : PackedLDLParams where
  width := 109
  size := 1260
  rank := 1260
  matrixBits := 73
  factorBits := 37
  residualBits := 46
  scale := 1
  shift := 494624464247088320
  diagonalBound := 1

/-- The low-rank weights `t_j`. -/
def oddK6Tw (j : ℕ) : ℕ := Nat.sub (slot 64 j (oddK6T.getNat 0)) (slotBias 64)

/-- The eigenvector numerators. -/
def oddK6Cnum (k : Fin 1260) (j : Fin 25) : ℤ := oddEigenvectorNumerator k j

/-- The capture eigenvalue numerators `4095 n_j` on the grid `2 ^ (-108)`. -/
def oddK6Lam (j : Fin 25) : ℤ := oddEigenvalueNumerator j * 4095

/-- The rows of `-c A + diag(g) + V diag(t) Vᵀ`. -/
def oddK6Mrow : ℕ → ℕ :=
  lowRankRow 109 1260 25 9007199254740992 4294967296
    oddCapA.getNat oddK6V.getNat oddK6Tw oddCapG

/-- The unit diagonal of the factor. -/
def oddK6D (_ : ℕ) : ℕ := 1

/-- Entry `(i, k)` of the stored rows `oddK6Lz`, as a signed integer. -/
def oddK6Lzf (i k : Fin 25) : ℤ := signedSlot 320 k.val (oddK6Lz.getNat i.val)
/-- Entry `k` of the stored row `oddK6Dz`, as a natural number. -/
def oddK6Dzf (k : Fin 25) : ℕ := Int.toNat (signedSlot 320 k.val (oddK6Dz.getNat 0))
/-- Entry `(i, k)` of the stored rows `oddK6Lk`, as a signed integer. -/
def oddK6Lkf (i k : Fin 25) : ℤ := signedSlot 320 k.val (oddK6Lk.getNat i.val)
/-- Entry `k` of the stored row `oddK6Dk`, as a natural number. -/
def oddK6Dkf (k : Fin 25) : ℕ := Int.toNat (signedSlot 320 k.val (oddK6Dk.getNat 0))

/-- The odd packed LDLᵀ parameters for 1260 rows in 109-bit slots satisfy the width,
rank, and no-carry inequalities in `PackedLDLParams.valid`, before any row checks. -/
theorem oddK6Params_valid : oddK6Params.valid = true := by decide

end NavierStokes.Nonuniqueness.Ball
