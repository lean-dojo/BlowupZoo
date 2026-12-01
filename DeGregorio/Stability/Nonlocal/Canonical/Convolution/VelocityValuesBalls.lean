/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValues
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Products.ValuesBalls

/-!
# Balls of the frozen velocity enclosures

The ball mirrors of `sourceSumInterval`, `candidateVelocity` and `candidateFirst` at precision
`P`: the same operations on `IntervalBalls`, with the checked source sums from
`Products.valueBall`, the moment error as a ball of a natural fraction, and `piBalls P` for the
division by `π`. Each mirror encloses the exact interval at every target midpoint
(`candidateVelocityBalls_encloses` and its neighbours). The mirrors take the midpoint index as a
natural number, so that certificates can run over ranges of indices; the variants ending in `Of`
take the product entries at the direct and the reflected address instead (`directEntries`,
`reflectedEntries`). `slopeErrorBall P c` encloses the slope radius `c * slopeErrorQ`.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum RationalInterval
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The balls of the endpoints of `piInterval`. -/
def piBalls (P : ℕ) : IntervalBalls :=
  IntervalBalls.ofFracs P false 314159265358979323846 100000000000000000000 false
    314159265358979323847 100000000000000000000

/-- `piBalls P` encloses `piInterval`. -/
theorem piBalls_encloses (P : ℕ) : (piBalls P).Encloses P piInterval :=
  IntervalBalls.ofFracs_encloses (by norm_num [piInterval, piLower, signedFrac])
    (by norm_num [piInterval, piUpper, signedFrac])

/-- The ball of the paper midpoint `referenceMidpointQ j` at precision `P`. -/
def midpointBall (P j : ℕ) : GridBall := GridBall.ofFrac P false (2 * j + 1) 1600

/-- `midpointBall P j.val` encloses the midpoint `referenceMidpointQ j`. -/
theorem midpointBall_encloses (P : ℕ) (j : Fin 8000) :
    (midpointBall P j.val).Encloses P (referenceMidpointQ j) := by
  have h := GridBall.ofFrac_encloses_signedFrac P false (2 * j.val + 1) 1600
  rwa [show signedFrac false (2 * j.val + 1) 1600 = referenceMidpointQ j by
    simp [referenceMidpointQ]] at h

/-- The ball of the moment error radius `10⁻¹⁵`. -/
def momentErrorBall (P : ℕ) : GridBall := GridBall.ofFrac P false 1 1000000000000000

/-- `momentErrorBall P` encloses `10⁻¹⁵`. -/
theorem momentErrorBall_encloses (P : ℕ) : (momentErrorBall P).Encloses P (1 / 10 ^ 15) := by
  have h := GridBall.ofFrac_encloses_signedFrac P false 1 1000000000000000
  rwa [show signedFrac false 1 1000000000000000 = (1 / 10 ^ 15 : ℚ) by
    norm_num [signedFrac]] at h

/-- The balls of the source sum of order `k` from the product entries at its address. -/
def sourceSumBallsOf (P : ℕ) (k : Fin 3) (E : Products.ProductEntries) : IntervalBalls :=
  let v := Products.valueBallOf P k E
  ⟨v.sub (momentErrorBall P), v.add (momentErrorBall P)⟩

/-- The balls of `sourceSumInterval k reflected j`. -/
def sourceSumBalls (P : ℕ) (k : Fin 3) (reflected : Bool) (j : ℕ) : IntervalBalls :=
  sourceSumBallsOf P k (Products.productEntries (momentIndex reflected j))

/-- `sourceSumBalls P k reflected j.val` encloses `sourceSumInterval k reflected j`. -/
theorem sourceSumBalls_encloses (P : ℕ) (k : Fin 3) (reflected : Bool) (j : Fin 8000) :
    (sourceSumBalls P k reflected j.val).Encloses P (sourceSumInterval k reflected j) :=
  ⟨GridBall.sub_encloses (Products.valueBall_encloses P k reflected j)
      (momentErrorBall_encloses P),
    GridBall.add_encloses (Products.valueBall_encloses P k reflected j)
      (momentErrorBall_encloses P)⟩

/-- The balls of the candidate velocity from the product entries `D` and `R` at the direct and
the reflected address of the midpoint. -/
def candidateVelocityBallsOf (P : ℕ) (D R : Products.ProductEntries) : IntervalBalls :=
  IntervalBalls.divPositive P ((sourceSumBallsOf P 0 D).sub (sourceSumBallsOf P 0 R)) (piBalls P)

/-- The direct product entries of the midpoint `j`. -/
def directEntries (j : ℕ) : Products.ProductEntries :=
  Products.productEntries (momentIndex false j)

/-- The reflected product entries of the midpoint `j`. -/
def reflectedEntries (j : ℕ) : Products.ProductEntries :=
  Products.productEntries (momentIndex true j)

/-- The balls of `candidateVelocity j`. -/
def candidateVelocityBalls (P j : ℕ) : IntervalBalls :=
  candidateVelocityBallsOf P (directEntries j) (reflectedEntries j)

/-- `candidateVelocityBalls P j.val` encloses `candidateVelocity j`. -/
theorem candidateVelocityBalls_encloses (P : ℕ) (j : Fin 8000) :
    (candidateVelocityBalls P j.val).Encloses P (candidateVelocity j) :=
  IntervalBalls.divPositive_encloses
    (IntervalBalls.sub_encloses (sourceSumBalls_encloses P 0 false j)
      (sourceSumBalls_encloses P 0 true j)) (piBalls_encloses P) piInterval_lo_pos

/-- The balls of the candidate first derivative from the product entries at the direct and the
reflected address of the midpoint. -/
def candidateFirstBallsOf (P : ℕ) (D R : Products.ProductEntries) : IntervalBalls :=
  IntervalBalls.divPositive P ((sourceSumBallsOf P 1 D).add (sourceSumBallsOf P 1 R)) (piBalls P)

/-- The balls of `candidateFirst j`. -/
def candidateFirstBalls (P j : ℕ) : IntervalBalls :=
  candidateFirstBallsOf P (directEntries j) (reflectedEntries j)

/-- `candidateFirstBalls P j.val` encloses `candidateFirst j`. -/
theorem candidateFirstBalls_encloses (P : ℕ) (j : Fin 8000) :
    (candidateFirstBalls P j.val).Encloses P (candidateFirst j) :=
  IntervalBalls.divPositive_encloses
    (IntervalBalls.add_encloses (sourceSumBalls_encloses P 1 false j)
      (sourceSumBalls_encloses P 1 true j)) (piBalls_encloses P) piInterval_lo_pos

/-- The ball of `c * slopeErrorQ` for a natural factor `c`. -/
def slopeErrorBall (P c : ℕ) : GridBall :=
  GridBall.ofFrac P false (c * Profiles.GlobalReplay.residualBudget)
    Profiles.GlobalReplay.denominator

/-- `slopeErrorBall P c` encloses `c * slopeErrorQ`. -/
theorem slopeErrorBall_encloses (P c : ℕ) :
    (slopeErrorBall P c).Encloses P (c * slopeErrorQ) := by
  have h := GridBall.ofFrac_encloses_signedFrac P false (c * Profiles.GlobalReplay.residualBudget)
    Profiles.GlobalReplay.denominator
  rwa [show signedFrac false (c * Profiles.GlobalReplay.residualBudget)
      Profiles.GlobalReplay.denominator = c * slopeErrorQ by
    simp only [signedFrac_false, slopeErrorQ, Nat.cast_mul]
    ring] at h

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
