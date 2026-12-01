/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.JetRangesBalls
public import DeGregorio.Stability.Refined.Canonical.ReserveRanges

/-!
# Balls for the refined reserve on the regular panels

The enclosures `coefficientRange`, `coefficientDerivRange`, `bulkRange` and `reserveRange` are
evaluated on `IntervalBalls` by the same expressions (`coefficientBalls` and its neighbours),
and each mirror encloses its exact interval. `regularPanelBallCheck i` decides
`RegularPanelCheck i` from balls of precision `64` (`regularPanelCheck_of_ballCheck`): the
reserve margins are at least two, far above the truncation errors.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum
open Profiles.NonlinearWeightBounds (cond_encloses)

/-- The balls of `coefficientRange X FXX IU` at precision `P`. -/
def coefficientBalls (P : ℕ) (X FXX IU : IntervalBalls) : IntervalBalls :=
  constMul (1 / 100) ((FXX.mul P ((const P 100).sub (X.powNat P 2))).mul P IU)

/-- The balls of `coefficientDerivRange X F FX FXX FXXX IU` at precision `P`. -/
def coefficientDerivBalls (P : ℕ) (X F FX FXX FXXX IU : IntervalBalls) : IntervalBalls :=
  let V := (const P 100).sub (X.powNat P 2)
  let R := (((X.mul P F.neg).mul P V).mul P FXXX).add
    (FXX.mul P (((X.mul P V).mul P FX).sub (((X.powNat P 2).add (const P 100)).mul P F.neg)))
  constMul (1 / 100) (R.mul P (IU.powNat P 2))

/-- The balls of `bulkRange X A B IP ID left` at precision `P`. -/
def bulkBalls (P : ℕ) (X A B IP ID : IntervalBalls) (left : Bool) : IntervalBalls :=
  let R := (const P 10).sub X
  let H := (A.sub (const P (11 / 100))).add (constMul (13 / 10000) (X.powNat P 2))
  let t₀ := constMul (1 / 2500) ((X.powNat P 4).mul P (R.powNat P 2))
  let t₁ := ((constMul 625 (H.powNat P 2)).mul P (X.powNat P 2)).mul P (R.powNat P 2)
  let t₂ := ((const P 2).add (constMul (1 / 20) (X.powNat P 2))).mul P (R.powNat P 2)
  let t₃ := (constMul (3 / 100) (X.powNat P 4)).mul P
    ((const P 1).add ((R.powNat P 2).mul P (IP.powNat P 2)))
  let t₄ := cond left
    ((((constMul (20 / 9) (B.powNat P 2)).mul P (R.powNat P 2)).mul P (X.powNat P 6)).mul P ID)
    ((constMul (100 / 27) (B.powNat P 2)).mul P (R.powNat P 6))
  (((t₀.add t₁).add t₂).add t₃).add t₄

/-- The balls of `reserveRange X F FX E origin` at precision `P`. -/
def reserveBalls (P : ℕ) (X F FX E : IntervalBalls) (origin : Bool) : IntervalBalls :=
  let R := (const P 10).sub X
  let N := ((const P 100).sub (constMul (1 / 2) (X.powNat P 2))).add
    (constMul (3 / 1000) (X.powNat P 4))
  let H := cond origin (F.sub (constMul (1 / 5) (X.mul P FX)))
    (F.add (constMul (1 / 3) (R.mul P FX)))
  (((constMul (137 / 20) N).mul P X).mul P R).sub ((E.mul P (X.add (const P 10))).mul P H.neg)

/-- The reserve of one profile factor and one step branch on panel `i`, decided on balls of
precision `64`. -/
def regularCornerBallCheck (i : ℕ) (origin left : Bool) : Bool :=
  let X := coordinateBalls 64 i
  let F := valueBalls 64 i
  let IU := invPositive 64 F.neg
  let A := coefficientBalls 64 X (secondBalls 64 i) IU
  let B := coefficientDerivBalls 64 X F (firstBalls 64 i) (secondBalls 64 i) (thirdBalls 64 i) IU
  GridBall.nonnegCertain (reserveBalls 64 X F (firstBalls 64 i)
    (bulkBalls 64 X A B (invPositive 64 ((const 64 10).add X))
      (invPositive 64 ((const 64 250).add (X.powNat 64 2))) left) origin).lo

/-- The denominators and the applicable reserves of `RegularPanelCheck i`, decided on balls of
precision `64`. -/
def regularPanelBallCheck (i : ℕ) : Bool :=
  let X := coordinateBalls 64 i
  GridBall.posCertain (valueBalls 64 i).neg.lo && GridBall.posCertain ((const 64 10).add X).lo &&
    GridBall.posCertain ((const 64 250).add (X.powNat 64 2)).lo &&
    (Nat.ble 4800 i || ((Nat.blt 5200 i || regularCornerBallCheck i true true) &&
      (Nat.blt i 5200 || regularCornerBallCheck i true false))) &&
    (Nat.blt i 3200 || ((Nat.blt 5200 i || regularCornerBallCheck i false true) &&
      (Nat.blt i 5200 || regularCornerBallCheck i false false)))

/-! ### Enclosures -/

variable {P : ℕ}

/-- `coefficientBalls P SX SFXX SIU` encloses `coefficientRange X FXX IU` when each ball
encloses its interval. -/
theorem coefficientBalls_encloses {SX SFXX SIU : IntervalBalls} {X FXX IU : RationalInterval}
    (hX : SX.Encloses P X) (hFXX : SFXX.Encloses P FXX) (hIU : SIU.Encloses P IU) :
    (coefficientBalls P SX SFXX SIU).Encloses P (coefficientRange X FXX IU) :=
  mulConst_encloses (mul_encloses (mul_encloses hFXX
    (sub_encloses (const_encloses 100) (powNat_encloses hX 2))) hIU) (1 / 100)

/-- `coefficientDerivBalls P SX SF SFX SFXX SFXXX SIU` encloses
`coefficientDerivRange X F FX FXX FXXX IU` when each ball encloses its interval. -/
theorem coefficientDerivBalls_encloses {SX SF SFX SFXX SFXXX SIU : IntervalBalls}
    {X F FX FXX FXXX IU : RationalInterval} (hX : SX.Encloses P X) (hF : SF.Encloses P F)
    (hFX : SFX.Encloses P FX) (hFXX : SFXX.Encloses P FXX) (hFXXX : SFXXX.Encloses P FXXX)
    (hIU : SIU.Encloses P IU) :
    (coefficientDerivBalls P SX SF SFX SFXX SFXXX SIU).Encloses P
      (coefficientDerivRange X F FX FXX FXXX IU) := by
  have hV := sub_encloses (const_encloses 100) (powNat_encloses hX 2)
  have hR := add_encloses (mul_encloses (mul_encloses (mul_encloses hX (neg_encloses hF)) hV)
    hFXXX) (mul_encloses hFXX (sub_encloses (mul_encloses (mul_encloses hX hV) hFX)
      (mul_encloses (add_encloses (powNat_encloses hX 2) (const_encloses 100))
        (neg_encloses hF))))
  exact mulConst_encloses (mul_encloses hR (powNat_encloses hIU 2)) (1 / 100)

/-- `bulkBalls P SX SA SB SIP SID left` encloses `bulkRange X A B IP ID left` when each ball
encloses its interval. -/
theorem bulkBalls_encloses {SX SA SB SIP SID : IntervalBalls} {X A B IP ID : RationalInterval}
    (hX : SX.Encloses P X) (hA : SA.Encloses P A) (hB : SB.Encloses P B)
    (hIP : SIP.Encloses P IP) (hID : SID.Encloses P ID) (left : Bool) :
    (bulkBalls P SX SA SB SIP SID left).Encloses P (bulkRange X A B IP ID left) := by
  have hR := sub_encloses (const_encloses 10) hX
  have hX₂ := powNat_encloses hX 2
  have hX₄ := powNat_encloses hX 4
  have hR₂ := powNat_encloses hR 2
  have hB₂ := powNat_encloses hB 2
  have hH := add_encloses (sub_encloses hA (const_encloses (11 / 100)))
    (constMul_encloses hX₂ (13 / 10000))
  have ht₀ := mulConst_encloses (mul_encloses hX₄ hR₂) (1 / 2500)
  have ht₁ := mul_encloses (mul_encloses (constMul_encloses (powNat_encloses hH 2) 625) hX₂) hR₂
  have ht₂ := mul_encloses (add_encloses (const_encloses 2) (mulConst_encloses hX₂ (1 / 20))) hR₂
  have ht₃ := mul_encloses (constMul_encloses hX₄ (3 / 100))
    (add_encloses (const_encloses 1) (mul_encloses hR₂ (powNat_encloses hIP 2)))
  have ht₄ := cond_encloses (b := left)
    (mul_encloses (mul_encloses (mul_encloses (constMul_encloses hB₂ (20 / 9)) hR₂)
      (powNat_encloses hX 6)) hID)
    (mul_encloses (constMul_encloses hB₂ (100 / 27)) (powNat_encloses hR 6))
  exact add_encloses (add_encloses (add_encloses (add_encloses ht₀ ht₁) ht₂) ht₃) ht₄

private theorem reserveBalls_encloses {SX SF SFX SE : IntervalBalls} {X F FX E : RationalInterval}
    (hX : SX.Encloses P X) (hF : SF.Encloses P F) (hFX : SFX.Encloses P FX)
    (hE : SE.Encloses P E) (origin : Bool) :
    (reserveBalls P SX SF SFX SE origin).Encloses P (reserveRange X F FX E origin) := by
  have hR := sub_encloses (const_encloses 10) hX
  have hN := add_encloses (sub_encloses (const_encloses 100)
    (mulConst_encloses (powNat_encloses hX 2) (1 / 2)))
    (constMul_encloses (powNat_encloses hX 4) (3 / 1000))
  have hH := cond_encloses (b := origin)
    (sub_encloses hF (mulConst_encloses (mul_encloses hX hFX) (1 / 5)))
    (add_encloses hF (mulConst_encloses (mul_encloses hR hFX) (1 / 3)))
  exact sub_encloses (mul_encloses (mul_encloses (constMul_encloses hN (137 / 20)) hX) hR)
    (mul_encloses (mul_encloses hE (add_encloses hX (const_encloses 10))) (neg_encloses hH))

/-- A panel passing the ball check passes the refined reserve check. -/
theorem regularPanelCheck_of_ballCheck {i : ℕ} (hi : i < 8000)
    (h : regularPanelBallCheck i = true) : RegularPanelCheck i := by
  have hX := coordinateBalls_encloses 64 i
  have hF := valueBalls_encloses 64 hi
  have hFX := firstBalls_encloses 64 hi
  have hFXX := secondBalls_encloses 64 hi
  have hFXXX := thirdBalls_encloses 64 hi
  have hPb := add_encloses (const_encloses 10) hX
  have hDb := add_encloses (const_encloses 250) (powNat_encloses hX 2)
  simp only [regularPanelBallCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have hF₀ := lo_pos_of (neg_encloses hF) h₁
  have hP₀ := lo_pos_of hPb h₂
  have hD₀ := lo_pos_of hDb h₃
  have hIU := invPositive_encloses (neg_encloses hF) hF₀
  have hA := coefficientBalls_encloses hX hFXX hIU
  have hB := coefficientDerivBalls_encloses hX hF hFX hFXX hFXXX hIU
  unfold RegularPanelCheck
  simp only [dite_eq_left hF₀, dite_eq_left hP₀, dite_eq_left hD₀]
  intro origin left ho hl
  have hc : regularCornerBallCheck i origin left = true := by
    cases origin <;> cases left <;>
      simp only [↓reduceIte, Bool.false_eq_true] at ho hl
    · rcases h₅ with h | ⟨_, h | h⟩
      · omega
      · omega
      · exact h
    · rcases h₅ with h | ⟨h | h, _⟩
      · omega
      · omega
      · exact h
    · rcases h₄ with h | ⟨_, h | h⟩
      · omega
      · omega
      · exact h
    · rcases h₄ with h | ⟨h | h, _⟩
      · omega
      · omega
      · exact h
  exact GridBall.nonneg_of_nonnegCertain (reserveBalls_encloses hX hF hFX
    (bulkBalls_encloses hX hA hB (invPositive_encloses hPb hP₀)
      (invPositive_encloses hDb hD₀) left) origin).1 hc

end DeGregorio.Stability.Refined.Canonical
