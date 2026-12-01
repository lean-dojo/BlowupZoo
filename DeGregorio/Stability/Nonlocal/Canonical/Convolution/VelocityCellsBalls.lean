/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityCells
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValuesBalls

/-!
# Balls for the velocity enclosures on closed cells

The mean-value propagation `meanValueCellInterval` of a midpoint enclosure over a closed cell has
the ball mirror `meanValueCellBalls`, and the cell enclosures `candidateFirstCell`,
`candidateVelocityCell`, `firstCell` and `velocityCell` have mirrors built from the midpoint
balls `candidateFirstBalls` and `candidateVelocityBalls`. The cell endpoints, the midpoints and
the error radii are fractions of natural numbers, so their balls are computed without rational
arithmetic. Each mirror encloses its exact interval (`velocityCellBalls_encloses` and its
neighbours).
-/

@[expose] public section

open CAS.Numerics IntervalBalls CAS.Continuum
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The balls of `referencePanelCell i` at precision `P`. -/
def referencePanelBalls (P i : ℕ) : IntervalBalls := ofFracs P false i 800 false (i + 1) 800

/-- The balls of `interiorCurvatureRange` at precision `P`. -/
def interiorCurvatureBalls (P : ℕ) : IntervalBalls := ofFracs P true 3 2 false 5 2

/-- The balls of `meanValueCellInterval R D X m`, for a ball `m` of the anchor. -/
def meanValueCellBalls (P : ℕ) (R D X : IntervalBalls) (m : GridBall) : IntervalBalls :=
  R.add (D.mul P (X.sub ⟨m, m⟩))

/-- The balls of `candidateFirstCell i` at precision `P`. -/
def candidateFirstCellBalls (P i : ℕ) : IntervalBalls :=
  meanValueCellBalls P (candidateFirstBalls P i) (interiorCurvatureBalls P)
    (referencePanelBalls P i) (midpointBall P i)

/-- The balls of `candidateVelocityCell i` at precision `P`. -/
def candidateVelocityCellBalls (P i : ℕ) : IntervalBalls :=
  meanValueCellBalls P (candidateVelocityBalls P i) (candidateFirstCellBalls P i)
    (referencePanelBalls P i) (midpointBall P i)

/-- The balls of `firstCell i` at precision `P`. -/
def firstCellBalls (P i : ℕ) : IntervalBalls :=
  let S := candidateFirstCellBalls P i
  ⟨S.lo.sub (slopeErrorBall P 3), S.hi.add (slopeErrorBall P 3)⟩

/-- The balls of `velocityCell i` at precision `P`. -/
def velocityCellBalls (P i : ℕ) : IntervalBalls :=
  let S := candidateVelocityCellBalls P i
  ⟨S.lo.sub (slopeErrorBall P 30), S.hi.add (slopeErrorBall P 30)⟩

/-! ### Enclosures -/

/-- `referencePanelBalls P i.val` encloses the reference panel `referencePanelCell i`. -/
theorem referencePanelBalls_encloses (P : ℕ) (i : Fin 8000) :
    (referencePanelBalls P i.val).Encloses P (referencePanelCell i) :=
  ofFracs_encloses (by simp [referencePanelCell, panelLeftQ])
    (by simp [referencePanelCell, panelRightQ])

private theorem interiorCurvatureBalls_encloses (P : ℕ) :
    (interiorCurvatureBalls P).Encloses P interiorCurvatureRange :=
  ofFracs_encloses (by norm_num [interiorCurvatureRange, signedFrac])
    (by norm_num [interiorCurvatureRange, signedFrac])

private theorem meanValueCellBalls_encloses {P : ℕ} {SR SD SX : IntervalBalls} {m : GridBall}
    {R D X : RationalInterval} {q : ℚ} (hR : SR.Encloses P R) (hD : SD.Encloses P D)
    (hX : SX.Encloses P X) (hm : m.Encloses P q) :
    (meanValueCellBalls P SR SD SX m).Encloses P (meanValueCellInterval R D X q) :=
  add_encloses hR (mul_encloses hD (sub_encloses hX ⟨hm, hm⟩))

private theorem candidateFirstCellBalls_encloses (P : ℕ) (i : Fin 8000) :
    (candidateFirstCellBalls P i.val).Encloses P (candidateFirstCell i) :=
  meanValueCellBalls_encloses (candidateFirstBalls_encloses P i)
    (interiorCurvatureBalls_encloses P) (referencePanelBalls_encloses P i)
    (midpointBall_encloses P i)

private theorem candidateVelocityCellBalls_encloses (P : ℕ) (i : Fin 8000) :
    (candidateVelocityCellBalls P i.val).Encloses P (candidateVelocityCell i) :=
  meanValueCellBalls_encloses (candidateVelocityBalls_encloses P i)
    (candidateFirstCellBalls_encloses P i) (referencePanelBalls_encloses P i)
    (midpointBall_encloses P i)

/-- `firstCellBalls P i.val` encloses `firstCell i`. -/
theorem firstCellBalls_encloses (P : ℕ) (i : Fin 8000) :
    (firstCellBalls P i.val).Encloses P (firstCell i) := by
  have h := candidateFirstCellBalls_encloses P i
  have he := slopeErrorBall_encloses P 3
  push_cast at he
  exact ⟨GridBall.sub_encloses h.1 he, GridBall.add_encloses h.2 he⟩

/-- `velocityCellBalls P i.val` encloses `velocityCell i`. -/
theorem velocityCellBalls_encloses (P : ℕ) (i : Fin 8000) :
    (velocityCellBalls P i.val).Encloses P (velocityCell i) := by
  have h := candidateVelocityCellBalls_encloses P i
  have he := slopeErrorBall_encloses P 30
  push_cast at he
  exact ⟨GridBall.sub_encloses h.1 he, GridBall.add_encloses h.2 he⟩

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
