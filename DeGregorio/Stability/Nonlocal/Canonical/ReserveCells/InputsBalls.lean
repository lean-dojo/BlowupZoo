/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.SpatialBalls
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityCellsBalls
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.ArithmeticBalls
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs

/-!
# Balls for the canonical inputs of the reserve computation

`inputsBalls P i` holds balls of the seven input intervals `inputs i` of cell `i` at precision
`P`: the cell endpoints, the scaled transition ranges of the profile jets, the velocity cells
and the normalization, all from natural numbers (`inputsBalls_encloses`). `cellBallCheck i
origin` decides the region, the denominators and the reserve sign of a constant-cutoff cell
from balls of precision `128`.
-/

@[expose] public section

open CAS.Numerics IntervalBalls CAS.Continuum
open DeGregorio.Profiles DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

/-- The balls of `normalization` at precision `P`. -/
def normalizationBalls (P : ℕ) : IntervalBalls :=
  ofFracs P true 699137110468374 (10 ^ 15) true 699137110468371 (10 ^ 15)

/-- The balls of `inputs i` at precision `P`. -/
def inputsBalls (P i : ℕ) : InputsBalls where
  x := Convolution.referencePanelBalls P i
  f := constMulFrac false 1 (2400 * GlobalReplay.denominator) (transitionValueBalls P i)
  p := constMulFrac false 1 (3 * GlobalReplay.denominator) (transitionFirstBalls P i)
  q := constMulFrac false 800 (3 * GlobalReplay.denominator) (transitionSecondBalls P i)
  u := Convolution.velocityCellBalls P i
  v := Convolution.firstCellBalls P i
  c := normalizationBalls P

/-- The constant-cutoff region of `InRegion`, on a natural index. -/
def inRegionBool (i : ℕ) (origin : Bool) : Bool :=
  cond origin (Nat.blt 0 i && Nat.blt i 3200) (Nat.ble 4800 i && Nat.blt i 7999)

/-- The region, the denominators and the reserve sign of `CellCheck`, decided on balls of
precision `128`. -/
def cellBallCheck (i : ℕ) (origin : Bool) : Bool :=
  inRegionBool i origin && (inputsBalls 128 i).validCertain 128 origin &&
    GridBall.posCertain ((inputsBalls 128 i).reserve 128 origin).lo

/-- `cellBallCheck` on the origin plateau. -/
def originCellBallCheck (i : ℕ) : Bool := cellBallCheck i true

/-- `cellBallCheck` on the right plateau. -/
def rightCellBallCheck (i : ℕ) : Bool := cellBallCheck i false

/-! ### Enclosures -/

/-- `normalizationBalls P` encloses `normalization`. -/
theorem normalizationBalls_encloses (P : ℕ) : (normalizationBalls P).Encloses P normalization :=
  ofFracs_encloses (by norm_num [normalization, signedFrac, neg_div])
    (by norm_num [normalization, signedFrac, neg_div])

/-- `inputsBalls P i` encloses the seven input intervals `inputs i` of cell `i`. -/
theorem inputsBalls_encloses (P : ℕ) (i : Fin 8000) :
    (inputsBalls P i.val).Encloses P (inputs i) :=
  ⟨Convolution.referencePanelBalls_encloses P i,
    constMulFrac_encloses (transitionValueBalls_encloses P i.isLt) (by simp),
    constMulFrac_encloses (transitionFirstBalls_encloses P i.isLt) (by simp),
    constMulFrac_encloses (transitionSecondBalls_encloses P i.isLt) (by simp),
    Convolution.velocityCellBalls_encloses P i, Convolution.firstCellBalls_encloses P i,
    normalizationBalls_encloses P⟩

private theorem inRegion_of_inRegionBool {i : Fin 8000} {origin : Bool}
    (h : inRegionBool i.val origin = true) : InRegion i origin := by
  cases origin <;>
    simp only [inRegionBool, Bool.cond_true, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq,
      Nat.ble_eq] at h <;>
    simp only [InRegion, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A cell passing the ball check passes `CellCheck`. -/
theorem cellCheck_of_cellBallCheck {i : Fin 8000} {origin : Bool}
    (h : cellBallCheck i.val origin = true) :
    InRegion i origin ∧ (inputs i).Valid origin ∧ 0 < ((inputs i).reserve origin).lo := by
  simp only [cellBallCheck, Bool.and_eq_true] at h
  have hin := inputsBalls_encloses 128 i
  exact ⟨inRegion_of_inRegionBool h.1.1, InputsBalls.valid_of_validCertain hin h.1.2,
    lo_pos_of (InputsBalls.reserve_encloses hin origin) h.2⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
