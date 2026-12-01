/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Pairs
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Coefficients
public import CAS.Numerics.SignedPolynomial
public import CAS.Numerics.GridBall

/-!
# Source numerators on pairs of natural numbers

`sourcePairs i` evaluates the four numerators `sourceNumerator r i` of panel `i` on pairs of
natural numbers from the stored nodal numerators (`pairValue_sourcePairs`). A signed table
entry stored as `2 |c| + [c < 0]` is compared with a pair `x` through `pairZigzag x`, the
encoding of `pairValue x` computed in natural numbers (`signedCoefficient_pairZigzag`).
`pairFracBall P x d` is the ball of the rational `pairValue x / d` at precision `P`
(`pairFracBall_encloses`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

open CAS.Numerics DeGregorio.Profiles
open DeGregorio.Profiles.GlobalReplay (valuePair slopePair pairValue_valuePair
  pairValue_slopePair)

/-- The signed encoding `2 |v| + [v < 0]` of the value `v` of a pair. -/
def pairZigzag (x : ℕ × ℕ) : ℕ :=
  cond (Nat.ble x.2 x.1) (Nat.mul 2 (Nat.sub x.1 x.2)) (Nat.add (Nat.mul 2 (Nat.sub x.2 x.1)) 1)

/-- `pairZigzag x` has signed coefficient `pairValue x`. -/
theorem signedCoefficient_pairZigzag (x : ℕ × ℕ) :
    signedCoefficient (pairZigzag x) = pairValue x := by
  unfold pairZigzag signedCoefficient pairValue
  by_cases h : x.2 ≤ x.1
  · rw [show Nat.ble x.2 x.1 = true from Nat.ble_eq.mpr h, Bool.cond_true, Nat.mul_eq, Nat.sub_eq,
      ite_eq_left (by omega), show 2 * (x.1 - x.2) / 2 = x.1 - x.2 by omega, Nat.cast_sub h]
  · rw [show Nat.ble x.2 x.1 = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),
      Bool.cond_false, Nat.mul_eq, Nat.sub_eq, Nat.add_eq, ite_eq_right (by omega),
      show (2 * (x.2 - x.1) + 1) / 2 = x.2 - x.1 by omega, Nat.cast_sub (by omega)]
    ring

/-- The four source numerators of a panel, on pairs. -/
structure SourcePairs where
  /-- The numerator of degree `0`. -/
  n0 : ℕ × ℕ
  /-- The numerator of degree `1`. -/
  n1 : ℕ × ℕ
  /-- The numerator of degree `2`. -/
  n2 : ℕ × ℕ
  /-- The numerator of degree `3`. -/
  n3 : ℕ × ℕ

/-- The source numerators of panel `i`, from the stored values `a, b` and slopes `da, db`. -/
def sourcePairs (i : ℕ) : SourcePairs :=
  let a := valuePair i
  let b := valuePair (i + 1)
  let da := slopePair i
  let db := slopePair (i + 1)
  ⟨pairSub (pairAdd (pairSmul 3200 (pairAdd a b)) da) db,
    pairSub (pairSmul 7680000 (pairSub b a)) (pairSmul 1600 (pairAdd da db)),
    pairSmul 2560000 (pairSub db da),
    pairAdd (pairSmul 6553600000000 (pairSub a b)) (pairSmul 4096000000 (pairAdd da db))⟩

/-- The pairs of a panel are its source numerators. -/
theorem pairValue_sourcePairs {i : ℕ} (hi : i < 8000) :
    pairValue (sourcePairs i).n0 = sourceNumerator 0 i ∧
      pairValue (sourcePairs i).n1 = sourceNumerator 1 i ∧
      pairValue (sourcePairs i).n2 = sourceNumerator 2 i ∧
      pairValue (sourcePairs i).n3 = sourceNumerator 3 i := by
  have h0 : sourceNumerator 0 i = 3200 * (GlobalReplay.valueInteger i +
      GlobalReplay.valueInteger (i + 1)) + GlobalReplay.slopeInteger i -
      GlobalReplay.slopeInteger (i + 1) := rfl
  have h1 : sourceNumerator 1 i = 7680000 * (GlobalReplay.valueInteger (i + 1) -
      GlobalReplay.valueInteger i) - 1600 * (GlobalReplay.slopeInteger i +
      GlobalReplay.slopeInteger (i + 1)) := rfl
  have h2 : sourceNumerator 2 i = 2560000 * (GlobalReplay.slopeInteger (i + 1) -
      GlobalReplay.slopeInteger i) := rfl
  have h3 : sourceNumerator 3 i = 6553600000000 * (GlobalReplay.valueInteger i -
      GlobalReplay.valueInteger (i + 1)) + 4096000000 * (GlobalReplay.slopeInteger i +
      GlobalReplay.slopeInteger (i + 1)) := rfl
  simp only [sourcePairs, h0, h1, h2, h3, pairValue_pairAdd, pairValue_pairSub,
    pairValue_pairSmul, pairValue_valuePair (by omega : i < 8001),
    pairValue_valuePair (by omega : i + 1 < 8001),
    pairValue_slopePair (by omega : i < 8001),
    pairValue_slopePair (by omega : i + 1 < 8001)]
  push_cast
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The ball of the rational `pairValue a / d` at precision `P`. -/
def pairFracBall (P : ℕ) (a : ℕ × ℕ) (d : ℕ) : GridBall :=
  GridBall.ofFrac P (Nat.blt a.1 a.2) (pairAbs a) d

/-- `pairFracBall P a d` encloses `pairValue a / d`. -/
theorem pairFracBall_encloses (P : ℕ) (a : ℕ × ℕ) (d : ℕ) :
    (pairFracBall P a d).Encloses P ((pairValue a : ℚ) / d) := by
  rw [DeGregorio.Certificates.Residual.pairValue_div_eq_signedFrac]
  exact GridBall.ofFrac_encloses_signedFrac P _ _ _

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
