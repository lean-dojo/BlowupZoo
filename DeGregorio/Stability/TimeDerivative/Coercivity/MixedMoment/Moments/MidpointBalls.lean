/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.CurvatureBoundsBalls
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Data
public import CAS.Numerics.GridBallLog

/-!
# Ball checks of the midpoint kernel bounds

`kernelRangesBalls P X L` evaluates `kernelRanges` on balls with the same expression
(`kernelRangesBalls_encloses`). At the midpoint `(2 i + 1) / 1600` the endpoint ratio is the
fraction `(16001 + 2 i) / (15999 - 2 i)`, so its logarithm has exact point balls, and
`midpointBallCheck i` decides `MidpointRowCheck i` from balls of precision `128` and the slot
tables of the proposed bounds (`midpointRowCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics IntervalBalls CAS.Continuum RationalInterval

/-- Both regularized kernels of `kernelRanges`, on balls. -/
def kernelRangesBalls (P : ℕ) (X L : IntervalBalls) : IntervalBalls × IntervalBalls :=
  let R := (const P 10).sub X
  let Y := (const P 10).add X
  ((curvatureQuotientBalls P X 0).mul P (((X.mul P L).sub (const P 20)).powNat P 2),
    (curvatureQuotientBalls P X 3).mul P
      ((((R.mul P Y).mul P L).add (constMul 20 X)).powNat P 2))

private theorem kernelRangesBalls_encloses {P : ℕ} {S T : IntervalBalls} {X L : RationalInterval}
    (hX : S.Encloses P X) (hL : T.Encloses P L) :
    (kernelRangesBalls P S T).1.Encloses P (kernelRanges X L).1 ∧
      (kernelRangesBalls P S T).2.Encloses P (kernelRanges X L).2 := by
  have hR := sub_encloses (const_encloses (P := P) 10) hX
  have hY := add_encloses (const_encloses (P := P) 10) hX
  exact ⟨mul_encloses (curvatureQuotientBalls_encloses hX 0)
      (powNat_encloses (sub_encloses (mul_encloses hX hL) (const_encloses 20)) 2),
    mul_encloses (curvatureQuotientBalls_encloses hX 3) (powNat_encloses
      (add_encloses (mul_encloses (mul_encloses hR hY) hL) (constMul_encloses hX 20)) 2)⟩

/-- The balls of the midpoint `(2 i + 1) / 1600` at precision `P`. -/
def midpointBalls (P i : ℕ) : IntervalBalls :=
  ofFracs P false (2 * i + 1) 1600 false (2 * i + 1) 1600

/-- The balls of the logarithm of the endpoint ratio at the midpoint `i`. -/
def midpointLogBalls (P i : ℕ) : IntervalBalls :=
  logPointFrac P logSeriesTerms (16001 + 2 * i) (15999 - 2 * i)

/-- `MidpointRowCheck i` on balls of precision `128` and the slot tables. -/
def midpointBallCheck (i : ℕ) : Bool :=
  let X := midpointBalls 128 i
  let K := kernelRangesBalls 128 X (midpointLogBalls 128 i)
  Nat.blt i 7999 && GridBall.posCertain (curvatureDenominatorBalls 128 X 0).lo &&
    GridBall.posCertain (curvatureDenominatorBalls 128 X 3).lo &&
    GridBall.leCertain K.1.hi
      (GridBall.ofFrac 128 false (blockSlot 32 128 kernelOriginUpperBlocks i) 1000000) &&
    GridBall.leCertain K.2.hi
      (GridBall.ofFrac 128 false (blockSlot 32 128 kernelEndpointUpperBlocks i) 1000000)

private theorem midpointBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 7999) :
    (midpointBalls P i).Encloses P (const (referenceMidpoint ⟨i, hi⟩)) :=
  ofFracs_encloses (by simp only [const_lo, referenceMidpoint, signedFrac_false]; push_cast; rfl)
    (by simp only [const_hi, referenceMidpoint, signedFrac_false]; push_cast; rfl)

private theorem midpointLogBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 7999) :
    (midpointLogBalls P i).Encloses P (midpointLogRange ⟨i, hi⟩) := by
  have h₁ : (0 : ℚ) < ((15999 - 2 * i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 15999 - 2 * i)
  have hpos : 0 < ((16001 + 2 * i : ℕ) : ℚ) / ((15999 - 2 * i : ℕ) : ℚ) :=
    div_pos (by positivity) h₁
  have hq : midpointRatio ⟨i, hi⟩ = ((16001 + 2 * i : ℕ) : ℚ) / ((15999 - 2 * i : ℕ) : ℚ) := by
    have h₂ : (16000 : ℚ) - (2 * i + 1) ≠ 0 := by
      have : (i : ℚ) < 7999 := by exact_mod_cast hi
      linarith
    unfold midpointRatio referenceMidpoint
    rw [Nat.cast_sub (by omega : 2 * i ≤ 15999)]
    push_cast
    field_simp
    ring
  unfold midpointLogRange logPointInterval
  rw [logPointIntervalWith_congr hq _ hpos]
  exact logPointFrac_encloses P logSeriesTerms _ _ hpos

private theorem ofFrac_encloses_intCast_div (P n : ℕ) :
    (GridBall.ofFrac P false n 1000000).Encloses P (((n : ℤ) : ℚ) / 1000000) := by
  have h := GridBall.ofFrac_encloses_signedFrac P false n 1000000
  simpa only [signedFrac_false, Int.cast_natCast, Nat.cast_ofNat] using h

/-- A midpoint passing the ball check passes `MidpointRowCheck`. -/
theorem midpointRowCheck_of_ball {i : ℕ} (h : midpointBallCheck i = true) :
    MidpointRowCheck i := by
  simp only [midpointBallCheck, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hi, h₀⟩, h₃⟩, h₁⟩, h₂⟩ := h
  have hX := midpointBalls_encloses 128 hi
  have hK := kernelRangesBalls_encloses hX (midpointLogBalls_encloses 128 hi)
  have hr : kernelRow i = ⟨blockSlot 32 128 kernelOriginUpperBlocks i,
      blockSlot 32 128 kernelEndpointUpperBlocks i⟩ := by
    rw [kernelRow, ite_eq_left hi]
  unfold MidpointRowCheck
  rw [dite_eq_left hi, hr]
  unfold MidpointCheck
  intro X K
  exact ⟨lo_pos_of (curvatureTermsBalls_encloses hX 0).2 h₀,
    lo_pos_of (curvatureTermsBalls_encloses hX 3).2 h₃,
    GridBall.le_of_leCertain hK.1.2 (ofFrac_encloses_intCast_div 128 _) h₁,
    GridBall.le_of_leCertain hK.2.2 (ofFrac_encloses_intCast_div 128 _) h₂⟩

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
