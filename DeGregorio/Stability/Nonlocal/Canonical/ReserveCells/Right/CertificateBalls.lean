/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.NormalizedInputs
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.InputsBalls

/-!
# Balls for the normalized reserve evaluation at the support endpoint

The definitions of `Right.Certificate` used by the normalized Gram rows (`distance`, `factor`,
`factorDerivative`, `scaledKernelTerms` and the stored tail ranges) have mirrors on the input
balls `S` of the collar cell at precision `P`, with the same expressions, enclosing their exact
intervals when `S` encloses the inputs of the cell (`factorBalls_encloses` and its neighbours).
The numerator and its derivative are the kernel and its derivative of the cell inputs, so their
balls are `S.kernel P` and `S.kernelDerivative P` (`numeratorBalls_encloses`,
`numeratorDerivativeBalls_encloses`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

open CAS.Numerics IntervalBalls CAS.Continuum

/-- The balls of `distance j`. -/
def distanceBalls (P : ℕ) (S : InputsBalls) : IntervalBalls := S.x.sub (const P 10)

/-- The balls of `positiveDistance j`. -/
def positiveDistanceBalls (P : ℕ) (S : InputsBalls) : IntervalBalls := (distanceBalls P S).neg

/-- The balls of `profileTail j`. -/
def profileTailBalls (P j : ℕ) : IntervalBalls :=
  (const P (profileLower[j]?.getD 0 / (1000000 : ℚ))).hull
    (const P (profileUpper[j]?.getD 0 / (1000000 : ℚ)))

/-- The balls of `velocityTail j`. -/
def velocityTailBalls (P j : ℕ) : IntervalBalls :=
  (const P (velocityLower[j]?.getD 0 / (1000000 : ℚ))).hull
    (const P (velocityUpper[j]?.getD 0 / (1000000 : ℚ)))

/-- The balls of `factor j`. -/
def factorBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  (profileTailBalls P j).sub (constMul (1 / 3) S.p)

/-- The balls of `factorDerivative j`. -/
def factorDerivativeBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  (constMul (2 / 3) S.p).sub ((constMul (1 / 3) (distanceBalls P S)).mul P S.q)

/-- The balls of `scaledKernelTerms j`. -/
def scaledKernelTermsBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  ((divPositiveOrZero P (constMul (1 / 6) ((distanceBalls P S).powNat P 2)) (S.x.powNat P 4)).add
    (const P (7 / 1250))).add
    (divPositiveOrZero P (constMul (7 / 1250) ((distanceBalls P S).powNat P 2))
      ((S.x.add (const P 10)).powNat P 2))

/-! ### Enclosures -/

variable {P : ℕ} {S : InputsBalls} {j : Fin 64}

/-- `distanceBalls P S` encloses `distance j` when `S` encloses `inputs (cellIndex j)`. -/
theorem distanceBalls_encloses (h : S.Encloses P (inputs (cellIndex j))) :
    (distanceBalls P S).Encloses P (distance j) :=
  sub_encloses h.1 (const_encloses 10)

/-- `positiveDistanceBalls P S` encloses `positiveDistance j` when `S` encloses
`inputs (cellIndex j)`. -/
theorem positiveDistanceBalls_encloses (h : S.Encloses P (inputs (cellIndex j))) :
    (positiveDistanceBalls P S).Encloses P (positiveDistance j) :=
  neg_encloses (distanceBalls_encloses h)

private theorem profileTailBalls_encloses (P j : ℕ) :
    (profileTailBalls P j).Encloses P (profileTail j) :=
  hull_encloses (const_encloses _) (const_encloses _)

/-- `velocityTailBalls P j` encloses `velocityTail j`. -/
theorem velocityTailBalls_encloses (P j : ℕ) :
    (velocityTailBalls P j).Encloses P (velocityTail j) :=
  hull_encloses (const_encloses _) (const_encloses _)

/-- `factorBalls P S j.val` encloses `factor j` when `S` encloses `inputs (cellIndex j)`. -/
theorem factorBalls_encloses (h : S.Encloses P (inputs (cellIndex j))) :
    (factorBalls P S j.val).Encloses P (factor j) :=
  sub_encloses (profileTailBalls_encloses P j.val) (constMul_encloses h.2.2.1 _)

/-- `factorDerivativeBalls P S` encloses `factorDerivative j` when `S` encloses
`inputs (cellIndex j)`. -/
theorem factorDerivativeBalls_encloses (h : S.Encloses P (inputs (cellIndex j))) :
    (factorDerivativeBalls P S).Encloses P (factorDerivative j) :=
  sub_encloses (constMul_encloses h.2.2.1 _)
    (mul_encloses (constMul_encloses (distanceBalls_encloses h) _) h.2.2.2.1)

/-- `S.kernel P` encloses `numerator j` when `S` encloses `inputs (cellIndex j)`. -/
theorem numeratorBalls_encloses (h : S.Encloses P (inputs (cellIndex j))) :
    (S.kernel P).Encloses P (numerator j) :=
  InputsBalls.kernel_encloses h

/-- `S.kernelDerivative P` encloses `numeratorDerivative j` when `S` encloses
`inputs (cellIndex j)`. -/
theorem numeratorDerivativeBalls_encloses (h : S.Encloses P (inputs (cellIndex j))) :
    (S.kernelDerivative P).Encloses P (numeratorDerivative j) :=
  InputsBalls.kernelDerivative_encloses h

/-- `scaledKernelTermsBalls P S` encloses `scaledKernelTerms j` when `S` encloses
`inputs (cellIndex j)`. -/
theorem scaledKernelTermsBalls_encloses (h : S.Encloses P (inputs (cellIndex j))) :
    (scaledKernelTermsBalls P S).Encloses P (scaledKernelTerms j) :=
  add_encloses (add_encloses (divPositiveOrZero_encloses
      (constMul_encloses (powNat_encloses (distanceBalls_encloses h) 2) _)
      (powNat_encloses h.1 4)) (const_encloses _))
    (divPositiveOrZero_encloses (constMul_encloses (powNat_encloses (distanceBalls_encloses h) 2) _)
      (powNat_encloses (add_encloses h.1 (const_encloses 10)) 2))

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
