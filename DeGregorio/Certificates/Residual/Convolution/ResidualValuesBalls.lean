/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ResidualValues
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValuesBalls

/-!
# Balls of the canonical midpoint residuals

The ball mirror of `residualInterval` at precision `P`. The midpoint, the normalization
enclosure, the profile coefficients and the error radii are balls of natural fractions
(the shared `midpointBall`, `normalizationBalls`, `jetValueBall`, `symmetricBalls`), and the
velocity jets come from the shared velocity mirrors; `residualBalls_encloses` follows the
definition of `residualInterval` one operation at a time. The variants ending in `Of` take the
table entries of the midpoint as arguments.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution

/-- `GridBall.ofFrac P false a b` encloses the rational `a / b`. -/
theorem ofFrac_encloses_div (P a b : ℕ) :
    (GridBall.ofFrac P false a b).Encloses P ((a : ℚ) / b) :=
  (GridBall.ofFrac_encloses P a b).1

/-- The balls of `normalizationInterval`. -/
def normalizationBalls (P : ℕ) : IntervalBalls :=
  IntervalBalls.ofFracs P true 699137110468373 1000000000000000 true 699137110468372
    1000000000000000

private theorem normalizationBalls_encloses (P : ℕ) :
    (normalizationBalls P).Encloses P normalizationInterval :=
  IntervalBalls.ofFracs_encloses (by norm_num [normalizationInterval, signedFrac])
    (by norm_num [normalizationInterval, signedFrac])

/-- The balls `[-r, r]` of a symmetric error interval, from a ball of its radius `r`. -/
def symmetricBalls (s : GridBall) : IntervalBalls := ⟨s.neg, s⟩

private theorem symmetricBalls_encloses {P : ℕ} {s : GridBall} {r : ℚ} (h : s.Encloses P r)
    (hr : 0 ≤ r) : (symmetricBalls s).Encloses P (symmetricErrorInterval r hr) :=
  ⟨GridBall.neg_encloses h, h⟩

/-- The balls of `reactionErrorInterval`. -/
def reactionErrorBalls (P : ℕ) : IntervalBalls := symmetricBalls (slopeErrorBall P 6)

private theorem reactionErrorBalls_encloses (P : ℕ) :
    (reactionErrorBalls P).Encloses P reactionErrorInterval := by
  have h := slopeErrorBall_encloses P 6
  push_cast at h
  exact symmetricBalls_encloses h _

/-- The ball of the profile value error radius `slopeErrorQ / 400`. -/
def profileValueErrorBall (P : ℕ) : GridBall :=
  GridBall.ofFrac P false GlobalReplay.residualBudget (400 * GlobalReplay.denominator)

/-- The balls of `profileValueErrorInterval`. -/
def profileValueErrorBalls (P : ℕ) : IntervalBalls := symmetricBalls (profileValueErrorBall P)

private theorem profileValueErrorBalls_encloses (P : ℕ) :
    (profileValueErrorBalls P).Encloses P profileValueErrorInterval := by
  have h := GridBall.ofFrac_encloses_signedFrac P false GlobalReplay.residualBudget
    (400 * GlobalReplay.denominator)
  rw [show signedFrac false GlobalReplay.residualBudget (400 * GlobalReplay.denominator) =
      slopeErrorQ / 400 by
    simp only [signedFrac_false, slopeErrorQ, Nat.cast_mul, Nat.cast_ofNat]
    ring] at h
  exact symmetricBalls_encloses h _

/-- The balls of `profileFirstErrorInterval`. -/
def profileFirstErrorBalls (P : ℕ) : IntervalBalls := symmetricBalls (slopeErrorBall P 2)

private theorem profileFirstErrorBalls_encloses (P : ℕ) :
    (profileFirstErrorBalls P).Encloses P profileFirstErrorInterval := by
  have h := slopeErrorBall_encloses P 2
  push_cast at h
  exact symmetricBalls_encloses h _

/-- The distance of the midpoint `j` to the nearer support endpoint, in units of `1 / 1600`. -/
def supportDistanceUnits (j : ℕ) : ℕ := cond (Nat.blt j 4000) (2 * j + 1) (15999 - 2 * j)

private theorem supportDistanceUpper_midpoint (j : Fin 8000) :
    supportDistanceUpper (RationalInterval.const (referenceMidpointQ j)) =
      (supportDistanceUnits j.val : ℚ) / 1600 := by
  have hj := j.isLt
  have hj0 : (0 : ℚ) ≤ j.val := Nat.cast_nonneg _
  simp only [supportDistanceUpper, RationalInterval.const_lo, RationalInterval.const_hi,
    referenceMidpointQ, supportDistanceUnits]
  by_cases h : j.val < 4000
  · have hq : (j.val : ℚ) ≤ 3999 := by exact_mod_cast (show j.val ≤ 3999 by omega)
    rw [show Nat.blt j.val 4000 = true from Nat.blt_eq.mpr h, Bool.cond_true,
      min_eq_left (by linarith), max_eq_right (by positivity)]
    push_cast
    ring
  · have hq : (4000 : ℚ) ≤ j.val := by exact_mod_cast (show 4000 ≤ j.val by omega)
    have hq' : (j.val : ℚ) ≤ 7999 := by exact_mod_cast (show j.val ≤ 7999 by omega)
    rw [show Nat.blt j.val 4000 = false from
        Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e), Bool.cond_false,
      min_eq_right (by linarith), max_eq_right (by linarith),
      Nat.cast_sub (by omega)]
    push_cast
    ring

/-- The balls of `transportCellErrorInterval (const (referenceMidpointQ j))`. -/
def transportCellErrorBalls (P j : ℕ) : IntervalBalls :=
  symmetricBalls (GridBall.ofFrac P false
    (6 * GlobalReplay.residualBudget * supportDistanceUnits j) (1600 * GlobalReplay.denominator))

private theorem transportCellErrorBalls_encloses (P : ℕ) (j : Fin 8000) :
    (transportCellErrorBalls P j.val).Encloses P
      (transportCellErrorInterval (RationalInterval.const (referenceMidpointQ j))) := by
  have h := GridBall.ofFrac_encloses_signedFrac P false
    (6 * GlobalReplay.residualBudget * supportDistanceUnits j.val)
    (1600 * GlobalReplay.denominator)
  rw [show signedFrac false (6 * GlobalReplay.residualBudget * supportDistanceUnits j.val)
      (1600 * GlobalReplay.denominator) = 6 * slopeErrorQ *
        supportDistanceUpper (RationalInterval.const (referenceMidpointQ j)) by
    rw [supportDistanceUpper_midpoint]
    simp only [signedFrac_false, slopeErrorQ, Nat.cast_mul, Nat.cast_ofNat]
    ring] at h
  exact symmetricBalls_encloses h _

/-- The balls of the reaction coefficient from the product entries of the midpoint. -/
def reactionBallsOf (P : ℕ) (D R : Products.ProductEntries) : IntervalBalls :=
  (normalizationBalls P).add (candidateFirstBallsOf P D R)

/-- The balls of the reaction coefficient `normalizationInterval.add (candidateFirst j)`. -/
def reactionBalls (P j : ℕ) : IntervalBalls :=
  reactionBallsOf P (directEntries j) (reflectedEntries j)

/-- `reactionBalls P j.val` encloses `normalizationInterval.add (candidateFirst j)`. -/
theorem reactionBalls_encloses (P : ℕ) (j : Fin 8000) :
    (reactionBalls P j.val).Encloses P (normalizationInterval.add (candidateFirst j)) :=
  IntervalBalls.add_encloses (normalizationBalls_encloses P) (candidateFirstBalls_encloses P j)

/-- The balls of the transport coefficient at the midpoint `j`, from its product entries. -/
def transportBallsOf (P j : ℕ) (D R : Products.ProductEntries) : IntervalBalls :=
  ((normalizationBalls P).mul P (pointBalls (midpointBall P j))).add
    (candidateVelocityBallsOf P D R)

/-- The balls of the transport coefficient at the midpoint `j`. -/
def transportBalls (P j : ℕ) : IntervalBalls :=
  transportBallsOf P j (directEntries j) (reflectedEntries j)

/-- `transportBalls P j.val` encloses the normalization interval times the midpoint
`referenceMidpointQ j`, plus `candidateVelocity j`. -/
theorem transportBalls_encloses (P : ℕ) (j : Fin 8000) :
    (transportBalls P j.val).Encloses P
      ((normalizationInterval.mul (RationalInterval.const (referenceMidpointQ j))).add
        (candidateVelocity j)) :=
  IntervalBalls.add_encloses
    (IntervalBalls.mul_encloses (normalizationBalls_encloses P)
      (pointBalls_encloses (midpointBall_encloses P j)))
    (candidateVelocityBalls_encloses P j)

/-- The balls of the midpoint residual `j` from its product and nodal entries. -/
def residualBallsOf (P j : ℕ) (D R : Products.ProductEntries) (N : NodalEntries) :
    IntervalBalls :=
  (((reactionBallsOf P D R).add (reactionErrorBalls P)).mul P
      ((pointBalls (jetValueBallOf P 0 N)).add (profileValueErrorBalls P))).sub
    (((transportBallsOf P j D R).add (transportCellErrorBalls P j)).mul P
      ((pointBalls (jetValueBallOf P 1 N)).add (profileFirstErrorBalls P)))

/-- The balls of `residualInterval j`. -/
def residualBalls (P j : ℕ) : IntervalBalls :=
  residualBallsOf P j (directEntries j) (reflectedEntries j) (nodalEntries j)

/-- `residualBalls P j.val` encloses `residualInterval j`. -/
theorem residualBalls_encloses (P : ℕ) (j : Fin 8000) :
    (residualBalls P j.val).Encloses P (residualInterval j) :=
  IntervalBalls.sub_encloses
    (IntervalBalls.mul_encloses
      (IntervalBalls.add_encloses (reactionBalls_encloses P j) (reactionErrorBalls_encloses P))
      (IntervalBalls.add_encloses (pointBalls_encloses (jetValueBall_encloses_zero P j))
        (profileValueErrorBalls_encloses P)))
    (IntervalBalls.mul_encloses
      (IntervalBalls.add_encloses (transportBalls_encloses P j)
        (transportCellErrorBalls_encloses P j))
      (IntervalBalls.add_encloses (pointBalls_encloses (jetValueBall_encloses_one P j))
        (profileFirstErrorBalls_encloses P)))

end DeGregorio.Certificates.Residual.Convolution
