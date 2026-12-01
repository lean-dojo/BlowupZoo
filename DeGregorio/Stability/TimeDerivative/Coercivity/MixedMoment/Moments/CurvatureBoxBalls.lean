/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.CurvatureBoundsBalls
public import CAS.Numerics.GridBallLog

/-!
# Curvature boxes and their ball checks

The first 99 curvature boxes have length 1/10; the remaining 79 are reference panels ending at
7999/800. `CurvatureCheck j` collects the signs and bounds of the interval curvature evaluation
on box `j`. The endpoints of the box and of its endpoint ratio are fractions of natural numbers
(`curvatureBox_ends`, `traceRatioRange_ends`), so the logarithm of the ratio has exact point
balls (`traceLogBalls_encloses`), and `curvatureBallCheck j` decides `CurvatureCheck j` from
balls of precision `128` (`curvatureCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics CAS.Continuum RationalInterval

/-- The rational intervals used for the curvature remainder. -/
def curvatureBox (j : ℕ) : RationalInterval :=
  if j < 99 then (const ((j : ℚ) / 10)).hull (const ((j + 1 : ℚ) / 10))
  else (const ((j + 7821 : ℚ) / 800)).hull (const ((j + 7822 : ℚ) / 800))

/-- The endpoint curvature budget is larger on the last 79 regular panels. -/
def endpointCurvatureBudget (j : ℕ) : ℚ := if j < 99 then 10000 else 500000

/-- The finite signs and upper and lower bounds needed for both curvature functions. -/
def CurvatureCheck (j : ℕ) : Prop :=
  let X := curvatureBox j
  let C := curvatureRanges X (traceLogRange X)
  0 < ((const 10).sub X).lo ∧ 0 < (traceRatioRange X).lo ∧
    (∀ k : Fin 9, 0 < ((curvatureTerms X) k).2.lo) ∧
    (-10000 : ℚ) ≤ C.1.lo ∧ C.1.hi ≤ 10000 ∧
    -endpointCurvatureBudget j ≤ C.2.lo ∧ C.2.hi ≤ endpointCurvatureBudget j

instance (j : ℕ) : Decidable (CurvatureCheck j) := by
  unfold CurvatureCheck
  infer_instance

/-- The natural numerators and the common denominator of the endpoints of `curvatureBox j`. -/
def curvatureBoxEnds (j : ℕ) : ℕ × ℕ × ℕ :=
  cond (Nat.blt j 99) (j, j + 1, 10) (j + 7821, j + 7822, 800)

private theorem curvatureBox_ends (j : ℕ) :
    (curvatureBox j).lo = ((curvatureBoxEnds j).1 : ℚ) / (curvatureBoxEnds j).2.2 ∧
      (curvatureBox j).hi = ((curvatureBoxEnds j).2.1 : ℚ) / (curvatureBoxEnds j).2.2 := by
  unfold curvatureBox curvatureBoxEnds
  by_cases h : j < 99
  · rw [ite_eq_left h, show Nat.blt j 99 = true from Nat.blt_eq.mpr h]
    simp only [hull_lo, hull_hi, const_lo, const_hi, Bool.cond_true]
    have hle : (j : ℚ) / 10 ≤ (j + 1 : ℚ) / 10 := by gcongr; linarith
    rw [min_eq_left hle, max_eq_right hle]
    push_cast
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e)]
    simp only [hull_lo, hull_hi, const_lo, const_hi, Bool.cond_false]
    have hle : (j + 7821 : ℚ) / 800 ≤ (j + 7822 : ℚ) / 800 := by gcongr; linarith
    rw [min_eq_left hle, max_eq_right hle]
    push_cast
    exact ⟨rfl, rfl⟩

/-- The box lies in `[0, 10)`. -/
private theorem curvatureBox_bounds {j : ℕ} (hj : j < 178) :
    0 ≤ (curvatureBox j).lo ∧ (curvatureBox j).hi < 10 := by
  obtain ⟨hlo, hhi⟩ := curvatureBox_ends j
  rw [hlo, hhi]
  unfold curvatureBoxEnds
  by_cases h : j < 99
  · rw [show Nat.blt j 99 = true from Nat.blt_eq.mpr h]
    have : (j : ℚ) + 1 < 100 := by exact_mod_cast (by omega : j + 1 < 100)
    simp only [Bool.cond_true]
    push_cast
    constructor
    · positivity
    · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e)]
    have : (j : ℚ) + 7822 < 8000 := by exact_mod_cast (by omega : j + 7822 < 8000)
    simp only [Bool.cond_false]
    push_cast
    constructor
    · positivity
    · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- The endpoint ratio of an interval in `[0, 10)` has the endpoints `(10 ± x) / (10 ∓ x)`. -/
private theorem traceRatioRange_ends {X : RationalInterval} (ha : 0 ≤ X.lo) (hb : X.hi < 10) :
    (traceRatioRange X).lo = (10 + X.lo) / (10 - X.lo) ∧
      (traceRatioRange X).hi = (10 + X.hi) / (10 - X.hi) := by
  have hle := X.hle
  have hJ : 0 < ((const 10).sub X).lo := by
    simp only [sub_lo, const_lo]; linarith
  have e : traceRatioRange X = ((const 10).add X).divPositive ((const 10).sub X) hJ := by
    unfold traceRatioRange divPositiveOrZero
    rw [dite_eq_left hJ]
  obtain ⟨hlo, hhi⟩ :=
    IntervalBalls.divPositive_endpoints ((const 10).add X) ((const 10).sub X) hJ
  rw [e, hlo, hhi]
  simp only [add_lo, add_hi, sub_lo, sub_hi, const_lo, const_hi]
  have h₁ : (0 : ℚ) < 10 - X.hi := by linarith
  have h₂ : 10 - X.hi ≤ 10 - X.lo := by linarith
  constructor
  · exact min_eq_left (div_le_div_of_nonneg_left (by linarith) h₁ h₂)
  · exact max_eq_right (div_le_div_of_nonneg_left (by linarith) h₁ h₂)

/-- The natural numerators and denominators of the endpoints of the ratio on box `j`. -/
def traceRatioEnds (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  cond (Nat.blt j 99) (100 + j, 100 - j, 101 + j, 99 - j)
    (15821 + j, 179 - j, 15822 + j, 178 - j)

private theorem traceRatioRange_box {j : ℕ} (hj : j < 178) :
    (traceRatioRange (curvatureBox j)).lo =
        ((traceRatioEnds j).1 : ℚ) / (traceRatioEnds j).2.1 ∧
      (traceRatioRange (curvatureBox j)).hi =
        ((traceRatioEnds j).2.2.1 : ℚ) / (traceRatioEnds j).2.2.2 := by
  obtain ⟨hb₁, hb₂⟩ := curvatureBox_bounds hj
  obtain ⟨hlo, hhi⟩ := traceRatioRange_ends hb₁ hb₂
  obtain ⟨e₁, e₂⟩ := curvatureBox_ends j
  rw [hlo, hhi, e₁, e₂]
  unfold curvatureBoxEnds traceRatioEnds
  by_cases h : j < 99
  · rw [show Nat.blt j 99 = true from Nat.blt_eq.mpr h]
    simp only [Bool.cond_true]
    rw [Nat.cast_sub (by omega : j ≤ 100), Nat.cast_sub (by omega : j ≤ 99)]
    have hj' : (j : ℚ) < 99 := by exact_mod_cast h
    push_cast
    constructor
    · rw [div_eq_div_iff (by linarith : (0 : ℚ) < 10 - (j : ℚ) / 10).ne'
        (by linarith : (0 : ℚ) < 100 - j).ne']
      ring
    · rw [div_eq_div_iff (by linarith : (0 : ℚ) < 10 - ((j : ℚ) + 1) / 10).ne'
        (by linarith : (0 : ℚ) < 99 - j).ne']
      ring
  · rw [show Nat.blt j 99 = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e)]
    simp only [Bool.cond_false]
    rw [Nat.cast_sub (by omega : j ≤ 179), Nat.cast_sub (by omega : j ≤ 178)]
    have hj' : (j : ℚ) < 178 := by exact_mod_cast hj
    push_cast
    constructor
    · rw [div_eq_div_iff (by linarith : (0 : ℚ) < 10 - ((j : ℚ) + 7821) / 800).ne'
        (by linarith : (0 : ℚ) < 179 - j).ne']
      ring
    · rw [div_eq_div_iff (by linarith : (0 : ℚ) < 10 - ((j : ℚ) + 7822) / 800).ne'
        (by linarith : (0 : ℚ) < 178 - j).ne']
      ring

/-- The endpoint ratio of every box is positive. -/
private theorem traceRatioRange_box_pos {j : ℕ} (hj : j < 178) :
    0 < (traceRatioRange (curvatureBox j)).lo := by
  rw [(traceRatioRange_box hj).1]
  unfold traceRatioEnds
  by_cases h : j < 99
  · rw [show Nat.blt j 99 = true from Nat.blt_eq.mpr h]
    simp only [Bool.cond_true]
    exact div_pos (by positivity) (by exact_mod_cast (by omega : 0 < 100 - j))
  · rw [Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e)]
    simp only [Bool.cond_false]
    exact div_pos (by positivity) (by exact_mod_cast (by omega : 0 < 179 - j))

/-- The balls of `curvatureBox j` at precision `P`. -/
def curvatureBoxBalls (P j : ℕ) : IntervalBalls :=
  IntervalBalls.ofFracs P false (curvatureBoxEnds j).1 (curvatureBoxEnds j).2.2 false
    (curvatureBoxEnds j).2.1 (curvatureBoxEnds j).2.2

/-- The balls of `traceLogRange (curvatureBox j)` at precision `P`. -/
def traceLogBalls (P j : ℕ) : IntervalBalls :=
  IntervalBalls.logRangeFrac P 8 (traceRatioEnds j).1 (traceRatioEnds j).2.1
    (traceRatioEnds j).2.2.1 (traceRatioEnds j).2.2.2

private theorem curvatureBoxBalls_encloses (P j : ℕ) :
    (curvatureBoxBalls P j).Encloses P (curvatureBox j) :=
  IntervalBalls.ofFracs_encloses (by rw [(curvatureBox_ends j).1]; rfl)
    (by rw [(curvatureBox_ends j).2]; rfl)

private theorem traceLogBalls_encloses (P : ℕ) {j : ℕ} (hj : j < 178) :
    (traceLogBalls P j).Encloses P (traceLogRange (curvatureBox j)) := by
  unfold traceLogRange
  rw [dite_eq_left (traceRatioRange_box_pos hj)]
  exact IntervalBalls.logRangeFrac_encloses (traceRatioRange_box hj).1
    (traceRatioRange_box hj).2 _

/-- The ball of the endpoint curvature budget of box `j`. -/
def budgetBall (P j : ℕ) : GridBall :=
  cond (Nat.blt j 99) (GridBall.ofNat P 10000) (GridBall.ofNat P 500000)

private theorem budgetBall_encloses (P j : ℕ) :
    (budgetBall P j).Encloses P (endpointCurvatureBudget j) := by
  unfold budgetBall endpointCurvatureBudget
  by_cases h : j < 99
  · rw [show Nat.blt j 99 = true from Nat.blt_eq.mpr h, ite_eq_left h]
    simpa using GridBall.ofNat_encloses P 10000
  · rw [Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e), ite_eq_right h]
    simpa using GridBall.ofNat_encloses P 500000

/-- `CurvatureCheck j` without its two exact sign conditions, decided on balls of precision
`128`. -/
def curvatureBallCheck (j : ℕ) : Bool :=
  let X := curvatureBoxBalls 128 j
  let C := curvatureRangesBalls 128 X (traceLogBalls 128 j)
  natAll 9 (fun k ↦ GridBall.posCertain (curvatureDenominatorBalls 128 X k).lo) &&
    GridBall.leCertain (GridBall.ofNat 128 10000).neg C.1.lo &&
    GridBall.leCertain C.1.hi (GridBall.ofNat 128 10000) &&
    GridBall.leCertain (budgetBall 128 j).neg C.2.lo &&
    GridBall.leCertain C.2.hi (budgetBall 128 j)

/-- A box passing the ball check passes `CurvatureCheck`. -/
theorem curvatureCheck_of_ball {j : ℕ} (hj : j < 178) (h : curvatureBallCheck j = true) :
    CurvatureCheck j := by
  simp only [curvatureBallCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hD, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := h
  have hX := curvatureBoxBalls_encloses 128 j
  have hC := curvatureRangesBalls_encloses hX (traceLogBalls_encloses 128 hj)
  have hB := budgetBall_encloses 128 j
  have h10 : (GridBall.ofNat 128 10000).Encloses 128 10000 := by
    simpa using GridBall.ofNat_encloses 128 10000
  obtain ⟨hb₁, hb₂⟩ := curvatureBox_bounds hj
  unfold CurvatureCheck
  intro X C
  refine ⟨?_, traceRatioRange_box_pos hj, fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < ((const 10).sub (curvatureBox j)).lo
    simp only [sub_lo, const_lo]
    linarith
  · exact IntervalBalls.lo_pos_of (curvatureTermsBalls_encloses hX k).2 (natAll_spec hD k.isLt)
  · exact GridBall.le_of_leCertain (GridBall.neg_encloses h10) hC.1.1 h₁
  · exact GridBall.le_of_leCertain hC.1.2 h10 h₂
  · exact GridBall.le_of_leCertain (GridBall.neg_encloses hB) hC.2.1 h₃
  · exact GridBall.le_of_leCertain hC.2.2 hB h₄

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
