/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.PsiFloor.Integers
public import DeGregorio.Certificates.SlopeResidual.Pairs

/-!
# The six integer margin controls on pairs of natural numbers

`marginPair0`, ..., `marginPair5` evaluate the six Bernstein controls of `marginNumerator` on
pairs of natural numbers (`pairValue_marginPair0`, ..., `pairValue_marginPair5`), reading the
stored value and slope numerators as biased slots, so
`panelPairCheck i`, natural-number arithmetic and six natural comparisons, decides
`PanelCheck i` (`panelCheck_of_pair`).
-/

@[expose] public section

namespace DeGregorio.Profiles.PsiFloorCertificate

open GlobalReplay CAS.Numerics

/-- The factors `c, e, q, r, s` shared by the six controls of `marginNumerator`. -/
structure MarginFactors where
  /-- `1000 i (64000000 - i ^ 2)`. -/
  c : ℕ × ℕ
  /-- `64000000 - 3 i ^ 2`. -/
  e : ℕ × ℕ
  /-- `i ^ 2 + 64000000`. -/
  q : ℕ × ℕ
  /-- `i (i + 1) + 64000000`. -/
  r : ℕ × ℕ
  /-- `(i + 1) ^ 2 + 64000000`. -/
  s : ℕ × ℕ

/-- The shared factors at a natural index, on pairs. -/
def marginFactors (i : ℕ) : MarginFactors :=
  let I := pairOfNat i
  let I₁ := pairOfNat (i + 1)
  let K := pairOfNat 64000000
  ⟨pairSmul 1000 (pairMul I (pairSub K (pairMul I I))), pairSub K (pairSmul 3 (pairMul I I)),
    pairAdd (pairMul I I) K, pairAdd (pairMul I I₁) K, pairAdd (pairMul I₁ I₁) K⟩

/-- Control `0` of `marginNumerator i a b da db d` on pairs, from the shared factors. -/
def marginPair0 (F : MarginFactors) (_i : ℕ) (a _b _da _db d : ℕ × ℕ) : ℕ × ℕ :=
  pairAdd (pairMul F.c d) (pairMul (pairSmul 776000 F.q) a)

/-- Control `1` of `marginNumerator i a b da db d` on pairs, from the shared factors. -/
def marginPair1 (F : MarginFactors) (_i : ℕ) (a _b da _db d : ℕ × ℕ) : ℕ × ℕ :=
  pairAdd (pairAdd (pairMul (pairAdd F.c (pairSmul 200 F.e)) d)
    (pairMul (pairSmul 155200 (pairAdd (pairSmul 3 F.q) (pairSmul 2 F.r))) a))
    (pairMul (pairSmul 194 F.q) da)

/-- Control `2` of `marginNumerator i a b da db d` on pairs, from the shared factors. -/
def marginPair2 (F : MarginFactors) (i : ℕ) (a b da db d : ℕ × ℕ) : ℕ × ℕ :=
  pairSub (pairAdd (pairAdd (pairAdd
    (pairMul (pairSub (pairAdd F.c (pairSmul 400 F.e)) (pairOfNat (300 * i))) d)
    (pairMul (pairSmul 77600 (pairAdd (pairSmul 6 F.r) F.s)) a))
    (pairMul (pairSmul 232800 F.q) b)) (pairMul (pairSmul 194 F.r) da))
    (pairMul (pairSmul 97 F.q) db)

/-- Control `3` of `marginNumerator i a b da db d` on pairs, from the shared factors. -/
def marginPair3 (F : MarginFactors) (i : ℕ) (a b da db d : ℕ × ℕ) : ℕ × ℕ :=
  pairSub (pairAdd (pairAdd (pairAdd
    (pairMul (pairSub (pairAdd F.c (pairSmul 600 F.e)) (pairOfNat (900 * i + 100))) d)
    (pairMul (pairSmul 232800 F.s) a))
    (pairMul (pairSmul 77600 (pairAdd F.q (pairSmul 6 F.r))) b))
    (pairMul (pairSmul 97 F.s) da)) (pairMul (pairSmul 194 F.r) db)

/-- Control `4` of `marginNumerator i a b da db d` on pairs, from the shared factors. -/
def marginPair4 (F : MarginFactors) (i : ℕ) (_a b _da db d : ℕ × ℕ) : ℕ × ℕ :=
  pairSub (pairAdd
    (pairMul (pairSub (pairAdd F.c (pairSmul 800 F.e)) (pairOfNat (1800 * i + 400))) d)
    (pairMul (pairSmul 155200 (pairAdd (pairSmul 2 F.r) (pairSmul 3 F.s))) b))
    (pairMul (pairSmul 194 F.s) db)

/-- Control `5` of `marginNumerator i a b da db d` on pairs, from the shared factors. -/
def marginPair5 (F : MarginFactors) (i : ℕ) (_a b _da _db d : ℕ × ℕ) : ℕ × ℕ :=
  pairAdd (pairMul (pairSmul 1000 (pairMul (pairOfNat (i + 1))
    (pairSub (pairOfNat 64000000) (pairMul (pairOfNat (i + 1)) (pairOfNat (i + 1)))))) d)
    (pairMul (pairSmul 776000 F.s) b)

private theorem marginNumerator_0 (i a b da db d : ℤ) : marginNumerator i a b da db d 0 =
    (1000 * i * (64000000 - i ^ 2)) * d + 776000 * (i ^ 2 + 64000000) * a := rfl

private theorem marginNumerator_1 (i a b da db d : ℤ) : marginNumerator i a b da db d 1 =
    ((1000 * i * (64000000 - i ^ 2)) + 200 * (64000000 - 3 * i ^ 2)) * d + 155200 * (3 * (i ^ 2
      + 64000000) + 2 * (i * (i + 1) + 64000000)) * a + 194 * (i ^ 2 + 64000000) * da := rfl

private theorem marginNumerator_2 (i a b da db d : ℤ) : marginNumerator i a b da db d 2 =
    ((1000 * i * (64000000 - i ^ 2)) + 400 * (64000000 - 3 * i ^ 2) - 300 * i) * d
      + 77600 * (6 * (i * (i + 1) + 64000000) + ((i + 1) ^ 2 + 64000000)) * a + 232800 * (i ^ 2
      + 64000000) * b + 194 * (i * (i + 1) + 64000000) * da - 97 * (i ^ 2 + 64000000) * db := rfl

private theorem marginNumerator_3 (i a b da db d : ℤ) : marginNumerator i a b da db d 3 =
    ((1000 * i * (64000000 - i ^ 2)) + 600 * (64000000 - 3 * i ^ 2) - 900 * i - 100) * d
      + 232800 * ((i + 1) ^ 2 + 64000000) * a + 77600 * ((i ^ 2 + 64000000) + 6 * (i * (i + 1)
      + 64000000)) * b + 97 * ((i + 1) ^ 2 + 64000000) * da - 194 * (i * (i + 1)
      + 64000000) * db := rfl

private theorem marginNumerator_4 (i a b da db d : ℤ) : marginNumerator i a b da db d 4 =
    ((1000 * i * (64000000 - i ^ 2)) + 800 * (64000000 - 3 * i ^ 2) - 1800 * i - 400) * d
      + 155200 * (2 * (i * (i + 1) + 64000000) + 3 * ((i + 1) ^ 2 + 64000000)) * b - 194 * ((i
      + 1) ^ 2 + 64000000) * db := rfl

private theorem marginNumerator_5 (i a b da db d : ℤ) : marginNumerator i a b da db d 5 =
    1000 * (i + 1) * (64000000 - (i + 1) ^ 2) * d + 776000 * ((i + 1) ^ 2 + 64000000) * b := rfl

private theorem pairValue_marginPair0 (i : ℕ) (a b da db d : ℕ × ℕ) :
    pairValue (marginPair0 (marginFactors i) i a b da db d) = marginNumerator (i : ℤ)
      (pairValue a) (pairValue b) (pairValue da) (pairValue db) (pairValue d) 0 := by
  rw [marginNumerator_0]
  simp only [marginPair0, marginFactors, pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub,
    pairValue_pairSmul, pairValue_pairOfNat]
  push_cast
  ring

private theorem pairValue_marginPair1 (i : ℕ) (a b da db d : ℕ × ℕ) :
    pairValue (marginPair1 (marginFactors i) i a b da db d) = marginNumerator (i : ℤ)
      (pairValue a) (pairValue b) (pairValue da) (pairValue db) (pairValue d) 1 := by
  rw [marginNumerator_1]
  simp only [marginPair1, marginFactors, pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub,
    pairValue_pairSmul, pairValue_pairOfNat]
  push_cast
  ring

private theorem pairValue_marginPair2 (i : ℕ) (a b da db d : ℕ × ℕ) :
    pairValue (marginPair2 (marginFactors i) i a b da db d) = marginNumerator (i : ℤ)
      (pairValue a) (pairValue b) (pairValue da) (pairValue db) (pairValue d) 2 := by
  rw [marginNumerator_2]
  simp only [marginPair2, marginFactors, pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub,
    pairValue_pairSmul, pairValue_pairOfNat]
  push_cast
  ring

private theorem pairValue_marginPair3 (i : ℕ) (a b da db d : ℕ × ℕ) :
    pairValue (marginPair3 (marginFactors i) i a b da db d) = marginNumerator (i : ℤ)
      (pairValue a) (pairValue b) (pairValue da) (pairValue db) (pairValue d) 3 := by
  rw [marginNumerator_3]
  simp only [marginPair3, marginFactors, pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub,
    pairValue_pairSmul, pairValue_pairOfNat]
  push_cast
  ring

private theorem pairValue_marginPair4 (i : ℕ) (a b da db d : ℕ × ℕ) :
    pairValue (marginPair4 (marginFactors i) i a b da db d) = marginNumerator (i : ℤ)
      (pairValue a) (pairValue b) (pairValue da) (pairValue db) (pairValue d) 4 := by
  rw [marginNumerator_4]
  simp only [marginPair4, marginFactors, pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub,
    pairValue_pairSmul, pairValue_pairOfNat]
  push_cast
  ring

private theorem pairValue_marginPair5 (i : ℕ) (a b da db d : ℕ × ℕ) :
    pairValue (marginPair5 (marginFactors i) i a b da db d) = marginNumerator (i : ℤ)
      (pairValue a) (pairValue b) (pairValue da) (pairValue db) (pairValue d) 5 := by
  rw [marginNumerator_5]
  simp only [marginPair5, marginFactors, pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub,
    pairValue_pairSmul, pairValue_pairOfNat]
  push_cast
  ring

/-- The six lower controls of panel `i` at the shared factors, as natural comparisons. -/
def panelPairs (F : MarginFactors) (i : ℕ) (a b da db d : ℕ × ℕ) : Bool :=
  pairNonneg (marginPair0 F i a b da db d) && pairNonneg (marginPair1 F i a b da db d) &&
    pairNonneg (marginPair2 F i a b da db d) && pairNonneg (marginPair3 F i a b da db d) &&
    pairNonneg (marginPair4 F i a b da db d) && pairNonneg (marginPair5 F i a b da db d)

/-- The six lower controls of panel `i`, as natural comparisons. -/
def panelPairCheck (i : ℕ) : Bool :=
  panelPairs (marginFactors i) i (valuePair i) (valuePair (i + 1))
    (pairSub (slopePair i) (pairOfNat residualBudget))
    (pairAdd (slopePair (i + 1)) (pairOfNat residualBudget)) (pairOfNat denominator)

/-- For `i < 8000`, a true `panelPairCheck i` proves `PanelCheck i`. -/
theorem panelCheck_of_pair {i : ℕ} (hi : i < 8000) (h : panelPairCheck i = true) :
    PanelCheck i := by
  simp only [panelPairCheck, panelPairs, Bool.and_eq_true, pairNonneg_iff, pairValue_marginPair0,
    pairValue_marginPair1, pairValue_marginPair2, pairValue_marginPair3, pairValue_marginPair4,
    pairValue_marginPair5, pairValue_pairSub, pairValue_pairAdd, pairValue_pairOfNat,
    pairValue_slopePair (by omega : i < 8001), pairValue_slopePair (by omega : i + 1 < 8001),
    pairValue_valuePair (by omega : i < 8001), pairValue_valuePair (by omega : i + 1 < 8001)] at h
  intro k
  fin_cases k
  exacts [h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2]

end DeGregorio.Profiles.PsiFloorCertificate
