/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products.Values
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.JetPolynomialsBalls

/-!
# Balls of the checked midpoint convolution values

`Products.value k reflected j` is a signed integer combination of entries of the nine product
columns over the common denominator. Its ball `valueBall P k reflected j` reads the entries
directly from their slot blocks, decodes them as pairs of natural numbers (`coefficientPair`)
and divides once (`valueBall_encloses`). No rational arithmetic and no descent of the balanced
coefficient trees enters the evaluation. `valueBallOf` takes the nine entries at the address
(`ProductEntries`) as an argument, so that a certificate can read them from slot blocks it has
already selected (`fastDirectEntries`, `fastReflectedEntries`); `productEntries i` reads them at
the address `i`.
-/

@[expose] public section

open CAS.Numerics DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The signed entry `2 |c| + [c < 0]` of a signed table, read back as a pair of naturals. -/
def coefficientPair (v : ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.mod v 2) 0) (Nat.div v 2, 0) (0, Nat.div v 2)

/-- `coefficientPair v` has value `signedCoefficient v`. -/
theorem pairValue_coefficientPair (v : ℕ) :
    pairValue (coefficientPair v) = signedCoefficient v := by
  unfold coefficientPair signedCoefficient pairValue
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · have hb : Nat.beq (Nat.mod v 2) 0 = true := Nat.beq_eq.mpr h
    simp only [hb, Bool.cond_true, h, ↓reduceIte, Nat.cast_zero, sub_zero]
    rfl
  · have hb : Nat.beq (Nat.mod v 2) 0 = false := by
      rw [show Nat.mod v 2 = 1 from h]
      rfl
    simp only [hb, Bool.cond_false, h, one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_sub]
    rfl

/-- The coefficient address of the direct or the reflected target midpoint `j`. -/
def momentIndex (reflected : Bool) (j : ℕ) : ℕ := cond reflected (15998 - j) (15999 + j)

/-- `momentIndex reflected j.val` is `momentProductIndex reflected j`. -/
theorem momentIndex_eq (reflected : Bool) (j : Fin 8000) :
    momentIndex reflected j.val = momentProductIndex reflected j := by
  cases reflected <;> rfl

namespace Products

/-- The entries of the nine product columns at one coefficient address, as raw slot entries. -/
structure ProductEntries where
  /-- The entry of the column `pair00`. -/
  e00 : ℕ
  /-- The entry of the column `pair11`. -/
  e11 : ℕ
  /-- The entry of the column `pair22`. -/
  e22 : ℕ
  /-- The entry of the column `pair33`. -/
  e33 : ℕ
  /-- The entry of the column `pair10`. -/
  e10 : ℕ
  /-- The entry of the column `pair21`. -/
  e21 : ℕ
  /-- The entry of the column `pair32`. -/
  e32 : ℕ
  /-- The entry of the column `pair20`. -/
  e20 : ℕ
  /-- The entry of the column `pair31`. -/
  e31 : ℕ

/-- The entries of the product columns at the address `i`, read from the slot blocks. -/
def productEntries (i : ℕ) : ProductEntries :=
  ⟨blockSlot 192 128 pair00Blocks i, blockSlot 192 128 pair11Blocks i,
    blockSlot 192 128 pair22Blocks i, blockSlot 192 128 pair33Blocks i,
    blockSlot 192 128 pair10Blocks i, blockSlot 192 128 pair21Blocks i,
    blockSlot 192 128 pair32Blocks i, blockSlot 192 128 pair20Blocks i,
    blockSlot 192 128 pair31Blocks i⟩

/-- The product entries of the midpoint `128 b + k` at its direct address `15999 + (128 b + k)`,
from the two slot blocks of each column selected by the block `b`. -/
def fastDirectEntries (b k : ℕ) : ProductEntries :=
  ⟨readDirect 192 pair00Blocks b k, readDirect 192 pair11Blocks b k,
    readDirect 192 pair22Blocks b k, readDirect 192 pair33Blocks b k,
    readDirect 192 pair10Blocks b k, readDirect 192 pair21Blocks b k,
    readDirect 192 pair32Blocks b k, readDirect 192 pair20Blocks b k,
    readDirect 192 pair31Blocks b k⟩

/-- The product entries of the midpoint `128 b + k` at its reflected address
`15998 - (128 b + k)`. -/
def fastReflectedEntries (b k : ℕ) : ProductEntries :=
  ⟨readReflected 192 pair00Blocks b k, readReflected 192 pair11Blocks b k,
    readReflected 192 pair22Blocks b k, readReflected 192 pair33Blocks b k,
    readReflected 192 pair10Blocks b k, readReflected 192 pair21Blocks b k,
    readReflected 192 pair32Blocks b k, readReflected 192 pair20Blocks b k,
    readReflected 192 pair31Blocks b k⟩

/-- For `k < 128`, `fastDirectEntries b k` is
`productEntries (momentIndex false (128 * b + k))`. -/
theorem fastDirectEntries_eq {b k : ℕ} (hk : k < 128) :
    fastDirectEntries b k = productEntries (momentIndex false (128 * b + k)) := by
  simp only [fastDirectEntries, productEntries, momentIndex, Bool.cond_false, readDirect_eq hk]

/-- For `k < 128` and `b ≤ 123`, `fastReflectedEntries b k` is
`productEntries (momentIndex true (128 * b + k))`. -/
theorem fastReflectedEntries_eq {b k : ℕ} (hk : k < 128) (hb : b ≤ 123) :
    fastReflectedEntries b k = productEntries (momentIndex true (128 * b + k)) := by
  simp only [fastReflectedEntries, productEntries, momentIndex, Bool.cond_true,
    readReflected_eq hk hb]

/-- The numerator of order `k` from the product entries at one address. -/
def numeratorPairOf (k : Fin 3) (E : ProductEntries) : ℕ × ℕ :=
  ![pairAdd (pairAdd (pairAdd (coefficientPair E.e00) (coefficientPair E.e11))
        (coefficientPair E.e22)) (coefficientPair E.e33),
    pairAdd (pairAdd (coefficientPair E.e10) (pairSmul 2 (coefficientPair E.e21)))
      (pairSmul 3 (coefficientPair E.e32)),
    pairAdd (pairSmul 2 (coefficientPair E.e20)) (pairSmul 6 (coefficientPair E.e31))] k

/-- The numerator `numerator k i`, from the slot blocks of the product columns. -/
def numeratorPair (k : Fin 3) (i : ℕ) : ℕ × ℕ := numeratorPairOf k (productEntries i)

private theorem signedCoefficient_lookup {blocks : ℕ → ℕ} {r : Fin 9}
    (hr : data r = .ofFnBlock (blockSlot 192 128 blocks) 15 0) {i : ℕ} (hi : i < 32768) :
    signedCoefficient ((data r).lookup i) =
      pairValue (coefficientPair (blockSlot 192 128 blocks i)) := by
  rw [hr, CoefficientTree.lookup_ofFnBlock _ _ _ (show i < 2 ^ 15 from hi), Nat.zero_add,
    pairValue_coefficientPair]

private theorem pairValue_numeratorPair (k : Fin 3) {i : ℕ} (hi : i < 32768) :
    pairValue (numeratorPair k i) = numerator k i := by
  have h0 := signedCoefficient_lookup data_zero hi
  have h1 := signedCoefficient_lookup data_one hi
  have h2 := signedCoefficient_lookup data_two hi
  have h3 := signedCoefficient_lookup data_three hi
  have h4 := signedCoefficient_lookup data_four hi
  have h5 := signedCoefficient_lookup data_five hi
  have h6 := signedCoefficient_lookup data_six hi
  have h7 := signedCoefficient_lookup data_seven hi
  have h8 := signedCoefficient_lookup data_eight hi
  fin_cases k
  · change pairValue (pairAdd (pairAdd (pairAdd _ _) _) _) = signedCoefficient _ +
      signedCoefficient _ + signedCoefficient _ + signedCoefficient _
    rw [h0, h1, h2, h3]
    simp only [pairValue_pairAdd, productEntries]
  · change pairValue (pairAdd (pairAdd _ (pairSmul 2 _)) (pairSmul 3 _)) = signedCoefficient _ +
      2 * signedCoefficient _ + 3 * signedCoefficient _
    rw [h4, h5, h6]
    simp only [pairValue_pairAdd, pairValue_pairSmul, Nat.cast_ofNat, productEntries]
  · change pairValue (pairAdd (pairSmul 2 _) (pairSmul 6 _)) = 2 * signedCoefficient _ +
      6 * signedCoefficient _
    rw [h7, h8]
    simp only [pairValue_pairAdd, pairValue_pairSmul, Nat.cast_ofNat, productEntries]

/-- The ball of the source sum of order `k` from the product entries at its address. -/
def valueBallOf (P : ℕ) (k : Fin 3) (E : ProductEntries) : GridBall :=
  pairFracBall P (numeratorPairOf k E) denominator

/-- The ball of `value k reflected j` at precision `P`. -/
def valueBall (P : ℕ) (k : Fin 3) (reflected : Bool) (j : ℕ) : GridBall :=
  valueBallOf P k (productEntries (momentIndex reflected j))

/-- `valueBall P k reflected j.val` encloses `value k reflected j`. -/
theorem valueBall_encloses (P : ℕ) (k : Fin 3) (reflected : Bool) (j : Fin 8000) :
    (valueBall P k reflected j.val).Encloses P (value k reflected j) := by
  have hi : momentProductIndex reflected j < 32768 := by
    unfold momentProductIndex
    split <;> omega
  unfold valueBall valueBallOf value
  rw [momentIndex_eq, ← pairValue_numeratorPair k hi]
  exact pairFracBall_encloses P _ _

end Products

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
