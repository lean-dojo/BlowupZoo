/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.DerivativeCheck
public import DeGregorio.Certificates.Residual.Convolution.RemainderCheckBalls

/-!
# Ball tests of the derivative square rows

`derivativeSquareBallCheck P i upper` decides `derivativeSquareCheck i upper` from the balls of
the residual derivative at precision `P` (`derivativeSquareCheck_of_ball`).
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution

/-- The ball test of the row `i` of the derivative square table at precision `P`, from the
table entries of the midpoint. -/
def derivativeSquareBallCheckOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (lp lm upper : ℕ) : Bool :=
  !(Nat.blt i 8000) ||
    GridBall.leCertain ((midpointResidualDerivBallsOf P i D R N lp lm).powNat P 2).hi
      (GridBall.ofFrac P false upper squareDenominator)

/-- The ball test of the row `i` of the derivative square table at precision `P`. -/
def derivativeSquareBallCheck (P i upper : ℕ) : Bool :=
  derivativeSquareBallCheckOf P i (directEntries i) (reflectedEntries i) (nodalEntries i)
    (logPlusEntry i) (logMinusEntry i) upper

/-- A true ball test `derivativeSquareBallCheck P i upper` proves
`derivativeSquareCheck i upper`. -/
theorem derivativeSquareCheck_of_ball {P i upper : ℕ}
    (h : derivativeSquareBallCheck P i upper = true) : derivativeSquareCheck i upper = true := by
  unfold derivativeSquareCheck
  split_ifs with hi
  · simp only [derivativeSquareBallCheck, derivativeSquareBallCheckOf,
      show Nat.blt i 8000 = true from Nat.blt_eq.mpr hi, Bool.not_true, Bool.false_or] at h
    exact decide_eq_true (GridBall.le_of_leCertain
      (IntervalBalls.powNat_encloses (midpointResidualDerivBalls_encloses P ⟨i, hi⟩) 2).2
      (ofFrac_encloses_div P upper squareDenominator) h)
  · rfl

end DeGregorio.Certificates.Residual.Convolution
