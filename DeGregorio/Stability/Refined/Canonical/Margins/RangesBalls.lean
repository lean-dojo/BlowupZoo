/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.Ranges
public import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureCellsBalls
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCellsBalls

/-!
# Balls for the two comparison margins

The ranges `weightedCurvatureRange`, `coefficientRange`, `marginRange`, `originFactorRange` and
`rightFactorRange` are evaluated on `IntervalBalls` by the same expressions
(`weightedCurvatureBalls`, `coefficientBalls`, `marginBalls`, `originFactorBalls`,
`rightFactorBalls`); inside the comparison region the coefficient balls reuse the curvature
balls of the cell. `marginCellBallCheck j` decides `marginCellCheck j` on the cells
`1 ≤ j < 7999` from balls of precision `80` (`marginCellCheck_of_ballCheck`).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open CAS.Numerics IntervalBalls CAS.Continuum
open Nonlocal.Canonical.GramIntegration.ProfileCells

/-- The weighting of `weightedCurvatureRange i` applied to curvature balls `U` of panel `i`. -/
def weightBalls (P i : ℕ) (U : IntervalBalls) : IntervalBalls :=
  let X := coordinateBalls P i
  dyadicHull P 32 (U.mul P ((invPositive P (valueBalls P i).neg).mul P
    ((invPositive P X).sub (constMul (1 / 100) X))))

/-- The denominator tests of the weighting of panel `i`, decided at precision `P`. -/
def weightBallsValid (P i : ℕ) : Bool :=
  GridBall.posCertain (coordinateBalls P i).lo && GridBall.posCertain (valueBalls P i).neg.lo

/-- The balls of `weightedCurvatureRange i` at precision `P`. -/
def weightedCurvatureBalls (P i : ℕ) : IntervalBalls := weightBalls P i (curvatureBalls P i)

/-- The denominator tests of `weightedCurvatureRange i`, decided at precision `P`. -/
def weightedCurvatureBallsValid (P i : ℕ) : Bool := curvatureBallsValid P i && weightBallsValid P i

/-- The balls of `coefficientRange j`, from the curvature balls `U` of panel `j`: the clamped
panels `400` and `7599` outside the comparison region, the weighting of `U` inside it. -/
def coefficientBalls (P j : ℕ) (U : IntervalBalls) : IntervalBalls :=
  cond (Nat.blt j 400) (weightedCurvatureBalls P 400)
    (cond (Nat.ble 7600 j) (weightedCurvatureBalls P 7599) (weightBalls P j U))

/-- The denominator tests of `coefficientRange j` beyond those of `curvatureRange j`. -/
def coefficientBallsValid (P j : ℕ) : Bool :=
  cond (Nat.blt j 400) (weightedCurvatureBallsValid P 400)
    (cond (Nat.ble 7600 j) (weightedCurvatureBallsValid P 7599) (weightBallsValid P j))

/-- The balls of `marginRange X F D U K` at precision `P`. -/
def marginBalls (P : ℕ) (X F D U K : IntervalBalls) : IntervalBalls :=
  let X₂ := X.powNat P 2
  let Q := ((const P 100).sub (constMul (1 / 2) X₂)).add (constMul (3 / 1000) (X.powNat P 4))
  let R := (U.mul P ((const P 100).sub X₂)).add (((constMul 100 X).mul P K).mul P F)
  (Q.mul P F.neg).sub ((D.neg.mul P X₂).mul P (R.powNat P 2))

/-- The balls of `originFactorRange i` at precision `P`. -/
def originFactorBalls (P i : ℕ) : IntervalBalls :=
  dyadicHull P 40 (correctedCellBalls P i 0 1 5)

/-- The balls of `rightFactorRange i` at precision `P`. -/
def rightFactorBalls (P i : ℕ) : IntervalBalls :=
  dyadicHull P 40 (correctedCellBalls P i 16000 1 3)

/-- The tests of `marginCellCheck j` on a cell `1 ≤ j < 7999`, decided on balls of precision
`80`. -/
def marginCellBallCheck (j : ℕ) : Bool :=
  let X := coordinateBalls 80 j
  let F := valueBalls 80 j
  let U := curvatureBalls 80 j
  let K := coefficientBalls 80 j U
  curvatureBallsValid 80 j && coefficientBallsValid 80 j &&
    (Nat.ble 4800 j ||
      GridBall.nonnegCertain (marginBalls 80 X F (originFactorBalls 80 j) U K).lo) &&
    (Nat.blt j 3200 ||
      GridBall.nonnegCertain (marginBalls 80 X F (rightFactorBalls 80 j) U K).lo)

/-! ### Enclosures -/

variable {P : ℕ}

/-- Curvature balls of a valid weighting enclose the weighted curvature range. -/
private theorem weightedCurvatureRange_of_curvature (i : Fin 8000) {U : RationalInterval}
    {S : IntervalBalls} (hU : curvatureRange i = some U) (hS : S.Encloses P U)
    (h : weightBallsValid P i.val = true) :
    ∃ K, weightedCurvatureRange i = some K ∧ (weightBalls P i.val S).Encloses P K := by
  simp only [weightBallsValid, Bool.and_eq_true] at h
  have hX := coordinateBalls_encloses P i.val
  have hF := valueBalls_encloses P i.isLt
  have hX₀ := lo_pos_of hX h.1
  have hF₀ := lo_pos_of (neg_encloses hF) h.2
  refine ⟨_, ?_, dyadicHull_encloses (mul_encloses hS (mul_encloses
    (invPositive_encloses (neg_encloses hF) hF₀)
    (sub_encloses (invPositive_encloses hX hX₀) (constMul_encloses hX (1 / 100)))))⟩
  simp only [weightedCurvatureRange, hU, Option.bind_eq_bind, Option.bind_some, hX₀, hF₀,
    ↓reduceDIte, Option.pure_def]

/-- Valid balls give the exact weighted curvature range of panel `i` and enclose it. -/
private theorem weightedCurvatureRange_of_balls (i : Fin 8000)
    (h : weightedCurvatureBallsValid P i.val = true) :
    ∃ K, weightedCurvatureRange i = some K ∧ (weightedCurvatureBalls P i.val).Encloses P K := by
  simp only [weightedCurvatureBallsValid, Bool.and_eq_true] at h
  obtain ⟨U, hU, hUb⟩ := curvatureRange_of_balls i h.1
  exact weightedCurvatureRange_of_curvature i hU hUb h.2

/-- Valid balls give the exact comparison coefficient range of panel `j` and enclose it. -/
private theorem coefficientRange_of_balls {j : ℕ} (hj : j < 8000) {U : RationalInterval}
    (hU : curvatureRange ⟨j, hj⟩ = some U) (hS : (curvatureBalls P j).Encloses P U)
    (h : coefficientBallsValid P j = true) :
    ∃ K, coefficientRange ⟨j, hj⟩ = some K ∧
      (coefficientBalls P j (curvatureBalls P j)).Encloses P K := by
  unfold coefficientRange coefficientPanel
  unfold coefficientBallsValid at h
  unfold coefficientBalls
  by_cases h₁ : j < 400
  · have hb : Nat.blt j 400 = true := Nat.blt_eq.mpr h₁
    rw [hb, Bool.cond_true] at h ⊢
    simp only [h₁, ↓reduceIte]
    exact weightedCurvatureRange_of_balls ⟨400, by norm_num⟩ h
  · have hb : Nat.blt j 400 = false := Bool.eq_false_iff.mpr fun e ↦ h₁ (Nat.blt_eq.mp e)
    rw [hb, Bool.cond_false] at h ⊢
    by_cases h₂ : 7600 ≤ j
    · have hb' : Nat.ble 7600 j = true := Nat.ble_eq.mpr h₂
      rw [hb', Bool.cond_true] at h ⊢
      simp only [h₁, h₂, ↓reduceIte]
      exact weightedCurvatureRange_of_balls ⟨7599, by norm_num⟩ h
    · have hb' : Nat.ble 7600 j = false := Bool.eq_false_iff.mpr fun e ↦ h₂ (Nat.ble_eq.mp e)
      rw [hb', Bool.cond_false] at h ⊢
      simp only [h₁, h₂, ↓reduceIte]
      exact weightedCurvatureRange_of_curvature ⟨j, hj⟩ hU hS h

private theorem marginBalls_encloses {SX SF SD SU SK : IntervalBalls} {X F D U K : RationalInterval}
    (hX : SX.Encloses P X) (hF : SF.Encloses P F) (hD : SD.Encloses P D)
    (hU : SU.Encloses P U) (hK : SK.Encloses P K) :
    (marginBalls P SX SF SD SU SK).Encloses P (marginRange X F D U K) := by
  have hX₂ := powNat_encloses hX 2
  have hQ := add_encloses (sub_encloses (const_encloses 100) (constMul_encloses hX₂ (1 / 2)))
    (constMul_encloses (powNat_encloses hX 4) (3 / 1000))
  have hR := add_encloses (mul_encloses hU (sub_encloses (const_encloses 100) hX₂))
    (mul_encloses (mul_encloses (constMul_encloses hX 100) hK) hF)
  exact sub_encloses (mul_encloses hQ (neg_encloses hF))
    (mul_encloses (mul_encloses (neg_encloses hD) hX₂) (powNat_encloses hR 2))

private theorem originFactorBalls_encloses (P : ℕ) (i : Fin 8000) :
    (originFactorBalls P i.val).Encloses P (originFactorRange i) :=
  dyadicHull_encloses
    (correctedCellBalls_encloses P i.isLt (by norm_num) (by norm_num) (by norm_num))

private theorem rightFactorBalls_encloses (P : ℕ) (i : Fin 8000) :
    (rightFactorBalls P i.val).Encloses P (rightFactorRange i) :=
  dyadicHull_encloses
    (correctedCellBalls_encloses P i.isLt (by norm_num) (by norm_num) (by norm_num))

/-- A cell outside `1 ≤ j < 7999` passes `marginCellCheck`. -/
theorem marginCellCheck_of_not_mem {j : ℕ} (h : ¬(1 ≤ j ∧ j < 7999)) :
    marginCellCheck j = true := by
  unfold marginCellCheck
  simp [h]

/-- A cell passing the ball check passes `marginCellCheck`. -/
theorem marginCellCheck_of_ballCheck {j : ℕ} (hj : j < 8000)
    (h : marginCellBallCheck j = true) : marginCellCheck j = true := by
  simp only [marginCellBallCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hU, hK⟩, ho⟩, hr⟩ := h
  obtain ⟨U, hUe, hUb⟩ := curvatureRange_of_balls ⟨j, hj⟩ hU
  obtain ⟨K, hKe, hKb⟩ := coefficientRange_of_balls hj hUe hUb hK
  have hX := coordinateBalls_encloses 80 j
  have hF := valueBalls_encloses 80 hj
  unfold marginCellCheck
  simp only [hj, ↓reduceDIte, hUe, hKe]
  by_cases h₁ : 1 ≤ j ∧ j < 7999
  · rw [ite_eq_left h₁, Bool.and_eq_true]
    constructor
    · by_cases h₂ : j < 4800
      · rw [ite_eq_left h₂, decide_eq_true_eq]
        exact GridBall.nonneg_of_nonnegCertain (marginBalls_encloses hX hF
          (originFactorBalls_encloses 80 ⟨j, hj⟩) hUb hKb).1 (ho.resolve_left (by omega))
      · rw [ite_eq_right h₂]
    · by_cases h₃ : 3200 ≤ j
      · rw [ite_eq_left h₃, decide_eq_true_eq]
        exact GridBall.nonneg_of_nonnegCertain (marginBalls_encloses hX hF
          (rightFactorBalls_encloses 80 ⟨j, hj⟩) hUb hKb).1 (hr.resolve_left (by omega))
      · rw [ite_eq_right h₃]
  · rw [ite_eq_right h₁]

end DeGregorio.Stability.Refined.Canonical.Margins
