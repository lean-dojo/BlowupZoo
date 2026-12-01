/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.RemainderCheck
public import DeGregorio.Certificates.Residual.Convolution.ResidualValuesBalls
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.CurvatureBalls

/-!
# Balls of the numerical controls of the residual remainder

The ball mirrors of `midpointReaction`, `midpointTransport`, `midpointResidualDeriv` and
`midpointTransportThird` at precision `P`, with their enclosure lemmas. The two integer source
controls of `sharpSourceCheck` run on pairs of natural numbers (`sharpSourcePairCheck`), and
`remainderBallCheck P j`, natural-number arithmetic only, decides `remainderCheck j`
(`remainderCheck_of_balls`). The variants ending in `Of` take the table entries of the midpoint as
arguments.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution

/-- The balls of the residual derivative at the midpoint `j`, from its table entries. -/
def midpointResidualDerivBallsOf (P j : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (lp lm : ℕ) : IntervalBalls :=
  ((candidateCurvatureBallsOf P D R lp lm).mul P (pointBalls (jetValueBallOf P 0 N))).sub
    ((transportBallsOf P j D R).mul P (pointBalls (jetValueBallOf P 2 N)))

/-- The balls of `midpointResidualDeriv j`. -/
def midpointResidualDerivBalls (P j : ℕ) : IntervalBalls :=
  midpointResidualDerivBallsOf P j (directEntries j) (reflectedEntries j) (nodalEntries j)
    (logPlusEntry j) (logMinusEntry j)

/-- `midpointResidualDerivBalls P j.val` encloses `midpointResidualDeriv j`. -/
theorem midpointResidualDerivBalls_encloses (P : ℕ) (j : Fin 8000) :
    (midpointResidualDerivBalls P j.val).Encloses P (midpointResidualDeriv j) :=
  IntervalBalls.sub_encloses
    (IntervalBalls.mul_encloses (candidateCurvatureBalls_encloses P j)
      (pointBalls_encloses (jetValueBall_encloses_zero P j)))
    (IntervalBalls.mul_encloses (transportBalls_encloses P j)
      (pointBalls_encloses (jetValueBall_encloses_two P j)))

/-- The balls of the transport times the third jet at the midpoint `j`, from its entries. -/
def midpointTransportThirdBallsOf (P j : ℕ) (D R : Products.ProductEntries) (N : NodalEntries) :
    IntervalBalls :=
  (transportBallsOf P j D R).mul P (pointBalls (jetValueBallOf P 3 N))

/-- The balls of `midpointTransportThird j`. -/
def midpointTransportThirdBalls (P j : ℕ) : IntervalBalls :=
  midpointTransportThirdBallsOf P j (directEntries j) (reflectedEntries j) (nodalEntries j)

/-- `midpointTransportThirdBalls P j.val` encloses `midpointTransportThird j`. -/
theorem midpointTransportThirdBalls_encloses (P : ℕ) (j : Fin 8000) :
    (midpointTransportThirdBalls P j.val).Encloses P (midpointTransportThird j) :=
  IntervalBalls.mul_encloses (transportBalls_encloses P j)
    (pointBalls_encloses (jetValueBall_encloses_three P j))

/-- The two integer source controls of a panel with nodal entries `N`, on pairs. -/
def sharpSourcePairCheckOf (N : NodalEntries) : Bool :=
  let S := sourcePairsOf N
  Nat.ble (1000 * pairAbs S.n0) (3009 * sourceDenominator) &&
    Nat.ble (3200 * pairAbs S.n2 + 6 * pairAbs S.n3) (832 * sourceDenominator)

/-- The two integer source controls of `sharpSourceCheck i`, on pairs of natural numbers. -/
def sharpSourcePairCheck (i : ℕ) : Bool := sharpSourcePairCheckOf (nodalEntries i)

private theorem sharpSourceCheck_of_pair {i : ℕ} (hi : i < 8000)
    (h : sharpSourcePairCheck i = true) :
    sharpSourceCheck i = true := by
  obtain ⟨h0, -, h2, h3⟩ := pairValue_sourcePairs hi
  simp only [sharpSourcePairCheck, sharpSourcePairCheckOf, ← sourcePairs_eq, Bool.and_eq_true,
    Nat.ble_eq] at h
  simp only [sharpSourceCheck, decide_eq_true_eq, ← h0, ← h2, ← h3, ← cast_pairAbs]
  exact_mod_cast h

/-- All numerical controls of the panel `j`, decided from balls at precision `P` and from its
table entries. -/
def remainderBallCheckOf (P j : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (lp lm : ℕ) : Bool :=
  sharpSourcePairCheckOf N &&
    (GridBall.leCertain (reactionBallsOf P D R).absMax (GridBall.ofFrac P false 29 10) &&
      (GridBall.leCertain (transportBallsOf P j D R).absMax (GridBall.ofNat P 9) &&
        (GridBall.leCertain (midpointResidualDerivBallsOf P j D R N lp lm).absMax
            (GridBall.ofFrac P false 13 10000) &&
          GridBall.leCertain (midpointTransportThirdBallsOf P j D R N).absMax
            (GridBall.ofFrac P false 3 5))))

/-- All numerical controls of `remainderCheck j`, decided from balls at precision `P`. -/
def remainderBallCheck (P j : ℕ) : Bool :=
  remainderBallCheckOf P j (directEntries j) (reflectedEntries j) (nodalEntries j)
    (logPlusEntry j) (logMinusEntry j)

/-- A true ball test `remainderBallCheck P j.val` proves `remainderCheck j`. -/
theorem remainderCheck_of_balls (P : ℕ) (j : Fin 8000) (h : remainderBallCheck P j.val = true) :
    remainderCheck j = true := by
  simp only [remainderBallCheck, remainderBallCheckOf, Bool.and_eq_true] at h
  obtain ⟨hs, ha, hb, hc, hd⟩ := h
  have h29 := ofFrac_encloses_div P 29 10
  have h9 := GridBall.ofNat_encloses P 9
  have h13 := ofFrac_encloses_div P 13 10000
  have h3 := ofFrac_encloses_div P 3 5
  simp only [Nat.cast_ofNat] at h29 h9 h13 h3
  simp only [remainderCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨sharpSourceCheck_of_pair j.isLt hs,
    GridBall.le_of_leCertain
      (IntervalBalls.absMax_encloses (reactionBalls_encloses P j)) h29 ha,
    GridBall.le_of_leCertain
      (IntervalBalls.absMax_encloses (transportBalls_encloses P j)) h9 hb,
    GridBall.le_of_leCertain
      (IntervalBalls.absMax_encloses (midpointResidualDerivBalls_encloses P j)) h13 hc,
    GridBall.le_of_leCertain
      (IntervalBalls.absMax_encloses (midpointTransportThirdBalls_encloses P j)) h3 hd⟩

end DeGregorio.Certificates.Residual.Convolution
