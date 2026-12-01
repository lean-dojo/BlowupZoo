/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.RightRefinementBalls
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.RightRanges
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.ReplayBalls

/-!
# Ball checks of the normalized right-collar Gram rows

The six normalized moment ranges of `RightRanges` have mirrors on the input balls `S` of collar
cell `j` at precision `P` (`rightCorrectedEndpointMomentBalls_encloses` and its neighbours). The
two products of a compact moment with the endpoint distance `[(63 - j) / 800, (64 - j) / 800]`
can fall exactly on the outward-rounding grid, so they are formed exactly (`mulFracExact`).
`rightBallCheck j` decides `RightCheck j (rightRow j)` from balls of precision `128`
(`rightCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics IntervalBalls CAS.Continuum ReserveCells

/-- The balls of `rightEndpointMoment j`. -/
def rightEndpointMomentBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  dyadicHull P 40 (divPositiveOrZero P (constMul 2 S.x) ((piBalls P).mul P (S.x.add (const P 10))))

/-- The ball of `x * (a / b)` from a ball of `x` of radius zero, exact when the product lies on
the grid; a ball of nonzero radius gives an invalid ball. -/
def mulFracExact (P a b : ℕ) (s : GridBall) : GridBall :=
  GridBall.guard (s.ok && Nat.beq s.e 0)
    (Convolution.pairFracBall P (Nat.mul s.p a, Nat.mul s.n a) (Nat.mul b (Nat.shiftLeft 1 P)))

/-- The balls of `rightOriginMoment j`: the positive endpoint distance is the exact fraction
`[(63 - j) / 800, (64 - j) / 800]`, so the product with the compact negative moment is exact
before its outward rounding. -/
def rightOriginMomentBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  guard (GridBall.nonposCertain (originMomentBalls P S).hi)
    (dyadicHull P 40 ⟨mulFracExact P (64 - j) 800 (originMomentBalls P S).lo,
      mulFracExact P (63 - j) 800 (originMomentBalls P S).hi⟩)

/-- The balls of `rightMeanMoment j`, by the same exact product with the positive moment. -/
def rightMeanMomentBalls (P : ℕ) (j : ℕ) : IntervalBalls :=
  guard (GridBall.nonnegCertain (meanMomentBalls P (7936 + j)).lo)
    (dyadicHull P 40 ⟨mulFracExact P (63 - j) 800 (meanMomentBalls P (7936 + j)).lo,
      mulFracExact P (64 - j) 800 (meanMomentBalls P (7936 + j)).hi⟩)

/-- The balls of `rightCorrectedOriginMoment j`. -/
def rightCorrectedOriginMomentBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  dyadicHull P 40 (((divPositiveOrZero P (Right.positiveDistanceBalls P S) (S.x.powNat P 3)).add
    (divPositiveOrZero P (constMul (1 / 400) (Right.positiveDistanceBalls P S)) S.x)).neg)

/-- The balls of `rightCorrectedMeanMoment j`. -/
def rightCorrectedMeanMomentBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 (((divPositiveOrZero P (ProfileCells.rightCellBalls P (7936 + j))
    (Right.positiveDistanceBalls P S)).mul P (Refinement.scaledWeightBalls P S j)).sub
      (constMul (6 / 3125) (rightMeanMomentBalls P j)))

/-- The balls of `rightCorrectedEndpointMoment j`. -/
def rightCorrectedEndpointMomentBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 (((((rightCorrectedMeanMomentBalls P S j).sub
    (rightCorrectedOriginMomentBalls P S)).sub
      ((constMul (1 / 800) (piBalls P)).mul P (rightOriginMomentBalls P S j))).add
        (((constMul (1 / 500) (piBalls P)).sub (const P (6 / 3125))).mul P
          (rightEndpointMomentBalls P S))).sub (constMul (6 / 3125) (rightMeanMomentBalls P j)))

/-- The normalized row on one of the sixty-three right-collar panels. -/
def rightRow (i : Fin 63) : Array ℤ := rightRows[i.val]?.getD #[]

/-- The balls of entries `c` and `c + 1` of the normalized row `j`. -/
def rightStoredBalls (P j c : ℕ) : IntervalBalls :=
  storedIntervalBalls P 48 (blockSlot 48 128 (rightColumnBlocks c) j)
    (blockSlot 48 128 (rightColumnBlocks (c + 1)) j)

private theorem rightStoredBalls_encloses (P : ℕ) {j : ℕ} (hj : j < 63) {c : ℕ} (hc : c + 1 < 14) :
    (rightStoredBalls P j c).Encloses P (storedInterval (rightRow ⟨j, hj⟩) c) := by
  have hrow : rightRow ⟨j, hj⟩ = rightCandidateRow j := rightRows_getD hj
  rw [hrow]
  exact storedIntervalBalls_encloses P 48
    (by rw [rightCandidateRow_getD j (by omega)]; exact blockSignedSlot_eq _ _ _ _)
    (by rw [rightCandidateRow_getD j hc]; exact blockSignedSlot_eq _ _ _ _)

/-- The checks of `RightCheck j (rightRow j)` on balls of precision `128`. -/
def rightBallCheck (j : ℕ) : Bool :=
  let S := inputsBalls 128 (7936 + j)
  let Dw := dyadicHull 128 40
    ((Refinement.reserveBalls 128 S j).mul 128 (Refinement.scaledWeightBalls 128 S j))
  Nat.blt j 63 && momentsValidCertain 128 S &&
    GridBall.posCertain ((piBalls 128).mul 128 (S.x.add (const 128 10))).lo &&
    GridBall.posCertain (S.x.powNat 128 3).lo && GridBall.posCertain S.x.lo &&
    GridBall.posCertain (Right.positiveDistanceBalls 128 S).lo && GridBall.posCertain Dw.lo &&
    Refinement.validCertain 128 S j && GridBall.posCertain (rightStoredBalls 128 j 0).lo &&
    coversCertain Dw (rightStoredBalls 128 j 0) &&
    coversCertain (rightOriginMomentBalls 128 S j) (rightStoredBalls 128 j 2) &&
    coversCertain (rightCorrectedOriginMomentBalls 128 S) (rightStoredBalls 128 j 4) &&
    coversCertain (rightMeanMomentBalls 128 j) (rightStoredBalls 128 j 6) &&
    coversCertain (rightCorrectedMeanMomentBalls 128 S j) (rightStoredBalls 128 j 8) &&
    coversCertain (rightEndpointMomentBalls 128 S) (rightStoredBalls 128 j 10) &&
    coversCertain (rightCorrectedEndpointMomentBalls 128 S j) (rightStoredBalls 128 j 12)

/-! ### Enclosures -/

variable {P : ℕ} {S : InputsBalls} {j : Fin 64}

private theorem rightEndpointMomentBalls_encloses (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (rightEndpointMomentBalls P S).Encloses P (rightEndpointMoment j) :=
  dyadicHull_encloses (divPositiveOrZero_encloses (constMul_encloses h.1 2)
    (mul_encloses (piBalls_encloses P) (add_encloses h.1 (const_encloses 10))))

private theorem mulFracExact_encloses {P a b : ℕ} {s : GridBall} {x : ℚ} (hs : s.Encloses P x)
    (hb : 0 < b) : (mulFracExact P a b s).Encloses P (x * ((a : ℚ) / b)) := by
  apply GridBall.guard_encloses
  intro hg
  simp only [Bool.and_eq_true, Nat.beq_eq] at hg
  obtain ⟨hok, he⟩ := hg
  have h := hs hok
  rw [he, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero, GridBall.cast_center] at h
  have hP : (0 : ℚ) < 2 ^ P := by positivity
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hx : x = ((s.p : ℚ) - s.n) / 2 ^ P := by rw [eq_div_iff hP.ne']; exact h
  have e : x * ((a : ℚ) / b) = (pairValue (Nat.mul s.p a, Nat.mul s.n a) : ℚ) /
      ((Nat.mul b (Nat.shiftLeft 1 P) : ℕ) : ℚ) := by
    rw [hx, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    simp only [pairValue, Nat.mul_eq]
    push_cast
    field_simp
  rw [e]
  exact Convolution.pairFracBall_encloses P _ _

/-- The endpoints of the positive distance on collar cell `j`. -/
private theorem positiveDistance_ends {j : Fin 64} :
    (Right.positiveDistance j).lo = ((63 - j.val : ℕ) : ℚ) / (800 : ℕ) ∧
      (Right.positiveDistance j).hi = ((64 - j.val : ℕ) : ℚ) / (800 : ℕ) := by
  have hx : (Right.coordinate j).lo = ((7936 + j.val : ℕ) : ℚ) / 800 := rfl
  have hx' : (Right.coordinate j).hi = ((7936 + j.val : ℕ) + 1 : ℚ) / 800 := rfl
  unfold Right.positiveDistance Right.distance
  simp only [RationalInterval.neg_lo, RationalInterval.neg_hi, RationalInterval.sub_lo,
    RationalInterval.sub_hi, RationalInterval.const_lo, RationalInterval.const_hi, hx, hx',
    Nat.cast_sub (by have := j.isLt; omega : j.val ≤ 63),
    Nat.cast_sub (by have := j.isLt; omega : j.val ≤ 64)]
  push_cast
  constructor <;> ring

private theorem rightOriginMomentBalls_encloses
    (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (rightOriginMomentBalls P S j.val).Encloses P (rightOriginMoment j) := by
  have hO := originMomentBalls_encloses (i := 7936 + j.val) (by have := j.isLt; omega) h
  apply guard_encloses
  intro hn
  have hJ := GridBall.nonpos_of_nonposCertain hO.2 hn
  obtain ⟨hlo, hhi⟩ := positiveDistance_ends (j := j)
  have hI : 0 ≤ (Right.positiveDistance j).lo := by rw [hlo]; positivity
  obtain ⟨e₁, e₂⟩ := corners_of_nonneg_nonpos (Right.positiveDistance j).hle
    (originMoment (Right.cellIndex j)).hle hI hJ
  apply dyadicHull_encloses
  refine ⟨?_, ?_⟩
  · rw [RationalInterval.mul_lo, e₁, hhi, mul_comm]
    exact mulFracExact_encloses hO.1 (by norm_num)
  · rw [RationalInterval.mul_hi, e₂, hlo, mul_comm]
    exact mulFracExact_encloses hO.2 (by norm_num)

private theorem rightMeanMomentBalls_encloses (hj : j.val < 63) :
    (rightMeanMomentBalls P j.val).Encloses P (rightMeanMoment j) := by
  have hM := meanMomentBalls_encloses (P := P) (i := 7936 + j.val) (by omega)
  apply guard_encloses
  intro hn
  have hJ := GridBall.nonneg_of_nonnegCertain hM.1 hn
  obtain ⟨hlo, hhi⟩ := positiveDistance_ends (j := j)
  have hI : 0 ≤ (Right.positiveDistance j).lo := by rw [hlo]; positivity
  obtain ⟨e₁, e₂⟩ := corners_of_nonneg_nonneg (Right.positiveDistance j).hle
    (meanMoment (Right.cellIndex j)).hle hI hJ
  apply dyadicHull_encloses
  refine ⟨?_, ?_⟩
  · rw [RationalInterval.mul_lo, e₁, hlo, mul_comm]
    exact mulFracExact_encloses hM.1 (by norm_num)
  · rw [RationalInterval.mul_hi, e₂, hhi, mul_comm]
    exact mulFracExact_encloses hM.2 (by norm_num)

private theorem rightCorrectedOriginMomentBalls_encloses
    (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (rightCorrectedOriginMomentBalls P S).Encloses P (rightCorrectedOriginMoment j) :=
  dyadicHull_encloses (neg_encloses (add_encloses (divPositiveOrZero_encloses
    (Right.positiveDistanceBalls_encloses h) (powNat_encloses h.1 3))
    (divPositiveOrZero_encloses (constMul_encloses (Right.positiveDistanceBalls_encloses h) _)
      h.1)))

private theorem rightCorrectedMeanMomentBalls_encloses (hj : j.val < 63)
    (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (rightCorrectedMeanMomentBalls P S j.val).Encloses P (rightCorrectedMeanMoment j) :=
  dyadicHull_encloses (sub_encloses (mul_encloses (divPositiveOrZero_encloses
    (ProfileCells.rightCellBalls_encloses P (by omega)) (Right.positiveDistanceBalls_encloses h))
    (Refinement.scaledWeightBalls_encloses h))
    (constMul_encloses (rightMeanMomentBalls_encloses hj) _))

private theorem rightCorrectedEndpointMomentBalls_encloses (hj : j.val < 63)
    (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (rightCorrectedEndpointMomentBalls P S j.val).Encloses P (rightCorrectedEndpointMoment j) :=
  dyadicHull_encloses (sub_encloses (add_encloses (sub_encloses (sub_encloses
    (rightCorrectedMeanMomentBalls_encloses hj h) (rightCorrectedOriginMomentBalls_encloses h))
    (mul_encloses (constMul_encloses (piBalls_encloses P) _)
      (rightOriginMomentBalls_encloses h)))
    (mul_encloses (sub_encloses (constMul_encloses (piBalls_encloses P) _) (const_encloses _))
      (rightEndpointMomentBalls_encloses h)))
    (constMul_encloses (rightMeanMomentBalls_encloses hj) _))

/-- A normalized row passing the ball check passes `RightCheck`. -/
theorem rightCheck_of_ball {k : ℕ} (hk : k < 63) (h : rightBallCheck k = true) :
    RightCheck ⟨k, by omega⟩ (rightRow ⟨k, hk⟩) := by
  simp only [rightBallCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hm⟩, hpi⟩, hx3⟩, hx⟩, hd⟩, hdw⟩, hv⟩, hw⟩, hcw⟩, h₀⟩, h₁⟩, h₂⟩, h₃⟩,
    h₄⟩, h₅⟩ := h
  have hS := inputsBalls_encloses 128 (Right.cellIndex ⟨k, by omega⟩)
  have hk' : (⟨k, by omega⟩ : Fin 64).val < 63 := hk
  have hDw := dyadicHull_encloses (bits := 40) (mul_encloses
    (Refinement.reserveBalls_encloses hk' hS) (Refinement.scaledWeightBalls_encloses hS))
  have hst := fun (c : ℕ) (hc : c + 1 < 14) ↦ rightStoredBalls_encloses 128 hk hc
  refine ⟨⟨momentsValid_of_certain (i := 7936 + k) (by omega) hS hm,
    lo_pos_of (mul_encloses (piBalls_encloses 128) (add_encloses hS.1 (const_encloses 10))) hpi,
    lo_pos_of (powNat_encloses hS.1 3) hx3, lo_pos_of hS.1 hx,
    lo_pos_of (Right.positiveDistanceBalls_encloses hS) hd, lo_pos_of hDw hdw,
    Refinement.valid_of_validCertain hS hv⟩, lo_pos_of (hst 0 (by omega)) hw,
    covers_of_coversCertain hDw (hst 0 (by omega)) hcw, ?_⟩
  rintro ⟨j₁, j₂⟩
  fin_cases j₁ <;> cases j₂
  · exact covers_of_coversCertain (rightOriginMomentBalls_encloses hS) (hst 2 (by omega)) h₀
  · exact covers_of_coversCertain (rightCorrectedOriginMomentBalls_encloses hS)
      (hst 4 (by omega)) h₁
  · exact covers_of_coversCertain (rightMeanMomentBalls_encloses hk') (hst 6 (by omega)) h₂
  · exact covers_of_coversCertain (rightCorrectedMeanMomentBalls_encloses hk' hS)
      (hst 8 (by omega)) h₃
  · exact covers_of_coversCertain (rightEndpointMomentBalls_encloses hS) (hst 10 (by omega)) h₄
  · exact covers_of_coversCertain (rightCorrectedEndpointMomentBalls_encloses hk' hS)
      (hst 12 (by omega)) h₅

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
