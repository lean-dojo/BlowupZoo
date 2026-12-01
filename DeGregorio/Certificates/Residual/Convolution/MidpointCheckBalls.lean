/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.MidpointCheck
public import DeGregorio.Certificates.Residual.Convolution.ResidualValuesBalls

/-!
# Ball tests of the midpoint square rows

`squareBallCheck P i upper` decides `squareCheck i upper` from the balls of the residual at
precision `P` (`squareCheck_of_ball`): the ball of the upper endpoint of the squared residual lies
below the stored bound `upper / 2 ^ 100`, exact on the grid for `100 ≤ P`.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution

/-- The ball test of the row `i` of the midpoint square table at precision `P`, from the table
entries of the midpoint. -/
def squareBallCheckOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries) (upper : ℕ) :
    Bool :=
  !(Nat.blt i 8000) ||
    GridBall.leCertain ((residualBallsOf P i D R N).powNat P 2).hi
      (GridBall.ofFrac P false upper squareDenominator)

/-- The ball test of the row `i` of the midpoint square table at precision `P`. -/
def squareBallCheck (P i upper : ℕ) : Bool :=
  squareBallCheckOf P i (directEntries i) (reflectedEntries i) (nodalEntries i) upper

/-- A true ball test `squareBallCheck P i upper` proves `squareCheck i upper`. -/
theorem squareCheck_of_ball {P i upper : ℕ} (h : squareBallCheck P i upper = true) :
    squareCheck i upper = true := by
  unfold squareCheck
  split_ifs with hi
  · simp only [squareBallCheck, squareBallCheckOf,
      show Nat.blt i 8000 = true from Nat.blt_eq.mpr hi, Bool.not_true, Bool.false_or] at h
    exact decide_eq_true (GridBall.le_of_leCertain
      (IntervalBalls.powNat_encloses (residualBalls_encloses P ⟨i, hi⟩) 2).2
      (ofFrac_encloses_div P upper squareDenominator) h)
  · rfl

end DeGregorio.Certificates.Residual.Convolution
