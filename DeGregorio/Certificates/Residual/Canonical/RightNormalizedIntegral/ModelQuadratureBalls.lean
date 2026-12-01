/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelQuadrature
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntervalsBalls

/-!
# Balls of the subcell bounds of the normalized model

The ball mirrors of `displacementCell`, `subcellModelIntegralBound` and `modelIntegralBound` at
precision `P` (`panelBoundBall_encloses`). The variants ending in `Of` take the table entries of
the panel as arguments.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The balls of `displacementCell n j`, with endpoints `(2 j - n) / (1600 n)` and
`(2 j + 2 - n) / (1600 n)`. -/
def displacementCellBalls (P n j : ℕ) : IntervalBalls :=
  ⟨pairFracBall P (2 * j, n) (1600 * n), pairFracBall P (2 * j + 2, n) (1600 * n)⟩

private theorem displacementCellBalls_encloses (P n : ℕ) (j : Fin n) :
    (displacementCellBalls P n j.val).Encloses P (displacementCell n j) := by
  have hn : (n : ℚ) ≠ 0 := by
    have : 0 < n := Nat.zero_lt_of_lt j.isLt
    exact_mod_cast this.ne'
  have e1 : (displacementCell n j).lo = (pairValue (2 * j.val, n) : ℚ) / ((1600 * n : ℕ) : ℚ) := by
    change -1 / 1600 + (j.val : ℚ) / (800 * n) = _
    simp only [pairValue]
    push_cast
    field_simp
    ring
  have e2 : (displacementCell n j).hi =
      (pairValue (2 * j.val + 2, n) : ℚ) / ((1600 * n : ℕ) : ℚ) := by
    change -1 / 1600 + ((j.val : ℚ) + 1) / (800 * n) = _
    simp only [pairValue]
    push_cast
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact pairFracBall_encloses P _ _
  · rw [e2]
    exact pairFracBall_encloses P _ _

/-- The ball of the subcell bound `j` of `n` of the panel `i`, from its table entries. -/
def subcellBoundBallOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries)
    (lp lm n j : ℕ) : GridBall :=
  let T := displacementCellBalls P n j
  let q := GridBall.divPos P (modelRangeBallsOf P i D R N lp lm T).absMax
    (((GridBall.ofNat P 10).sub (midpointBall P i)).sub T.hi)
  GridBall.mul P (T.hi.sub T.lo) (GridBall.mul P q q)

/-- The ball of `subcellModelIntegralBound i n j`. -/
def subcellBoundBall (P i n j : ℕ) : GridBall :=
  subcellBoundBallOf P i (directEntries i) (reflectedEntries i) (nodalEntries i)
    (logPlusEntry i) (logMinusEntry i) n j

/-- The ball `subcellBoundBall P i n j` encloses the exact bound `subcellModelIntegralBound i n j`.
The proof follows the definition: the balls of the displacement cell, of the model range on it and
of the distance to `10` enclose their values, and division, squaring and multiplication keep the
enclosure. -/
private theorem subcellBoundBall_encloses (P : ℕ) (i : Fin 8000) (n : ℕ) (j : Fin n) :
    (subcellBoundBall P i.val n j.val).Encloses P (subcellModelIntegralBound i n j) := by
  have hT := displacementCellBalls_encloses P n j
  have h10 := GridBall.ofNat_encloses P 10
  simp only [Nat.cast_ofNat] at h10
  have hq := GridBall.divPos_encloses
    (IntervalBalls.absMax_encloses (modelRangeBalls_encloses i hT))
    (GridBall.sub_encloses (GridBall.sub_encloses h10 (midpointBall_encloses P i)) hT.2)
  have h := GridBall.mul_encloses (GridBall.sub_encloses hT.2 hT.1) (GridBall.mul_encloses hq hq)
  simp only [subcellModelIntegralBound, sq]
  exact h

/-- The ball of the panel bound of the panel `i`, from its table entries. -/
def panelBoundBallOf (P i : ℕ) (D R : Products.ProductEntries) (N : NodalEntries) (lp lm : ℕ) :
    GridBall :=
  cond (Nat.blt i 7967) (GridBall.sumNat P 2 (subcellBoundBallOf P i D R N lp lm 2))
    (GridBall.sumNat P 64 (subcellBoundBallOf P i D R N lp lm 64))

/-- The ball of `modelIntegralBound i`. -/
def panelBoundBall (P i : ℕ) : GridBall :=
  panelBoundBallOf P i (directEntries i) (reflectedEntries i) (nodalEntries i) (logPlusEntry i)
    (logMinusEntry i)

private theorem sumNat_encloses_fin {P n : ℕ} {f : ℕ → GridBall} {g : Fin n → ℚ}
    (h : ∀ j : Fin n, (f j.val).Encloses P (g j)) :
    (GridBall.sumNat P n f).Encloses P (∑ j, g j) := by
  have heq : (∑ j, g j) = ∑ j ∈ Finset.range n, (if hj : j < n then g ⟨j, hj⟩ else 0) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [dite_eq_left j.isLt])
  rw [heq]
  exact GridBall.sumNat_encloses (fun j hj ↦ by simpa only [hj, ↓reduceDIte] using h ⟨j, hj⟩)

/-- `panelBoundBall P i.val` encloses `modelIntegralBound i`. -/
theorem panelBoundBall_encloses (P : ℕ) (i : Fin 8000) :
    (panelBoundBall P i.val).Encloses P (modelIntegralBound i) := by
  unfold panelBoundBall panelBoundBallOf modelIntegralBound
  by_cases h : i.val < 7967
  · rw [show Nat.blt i.val 7967 = true from Nat.blt_eq.mpr h, Bool.cond_true, ite_eq_left h]
    exact sumNat_encloses_fin fun j ↦ subcellBoundBall_encloses P i 2 j
  · rw [show Nat.blt i.val 7967 = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e),
      Bool.cond_false, ite_eq_right h]
    exact sumNat_encloses_fin fun j ↦ subcellBoundBall_encloses P i 64 j

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
