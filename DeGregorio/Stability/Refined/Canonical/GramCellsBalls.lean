/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramCells
public import DeGregorio.Stability.Refined.Canonical.JetRangesBalls
public import DeGregorio.Stability.Refined.Canonical.CutoffRangesBalls

/-!
# Balls for the grouped Gram cells

`gramCellCoordinateBalls P k` and `gramCellHullBalls S k` mirror `gramCellCoordinate k` and the
hull `gramCellHull F k` of consecutive panel ranges, from balls `S` of the panel ranges
(`gramCellHullBalls_encloses`). The coordinate range of a grouped cell has the exact endpoints
`gramCellStart k / 800` and `gramCellStart (k + 1) / 800` (`gramCellCoordinate_lo`,
`gramCellCoordinate_hi`).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum
open Profiles.NonlinearWeightBounds (encloses_of_eq)

/-- The balls of `gramCellCoordinate k` at precision `P`. -/
def gramCellCoordinateBalls (P k : ℕ) : IntervalBalls :=
  constMulFrac false 1 800 (Profiles.NonlinearWeightBounds.integerHullBalls
    (GridBall.ofNat P (gramCellStart k)) (GridBall.ofNat P (gramCellStart (k + 1))))

/-- The hull of the balls `S base, …, S (base + n)`. -/
def panelBallsHull (S : ℕ → IntervalBalls) (base : ℕ) : ℕ → IntervalBalls :=
  Nat.rec (motive := fun _ ↦ IntervalBalls) (S base) (fun n acc ↦ acc.hull (S (base + n + 1)))

/-- The balls of `gramCellHull F k` from balls `S` of the panel ranges. -/
def gramCellHullBalls (S : ℕ → IntervalBalls) (k : ℕ) : IntervalBalls :=
  panelBallsHull S (gramCellStart k) (gramCellStart (k + 1) - gramCellStart k - 1)

/-! ### Enclosures -/

variable {P : ℕ}

/-- `gramCellCoordinateBalls P k` encloses `gramCellCoordinate k`. -/
theorem gramCellCoordinateBalls_encloses (P k : ℕ) :
    (gramCellCoordinateBalls P k).Encloses P (gramCellCoordinate k) :=
  constMulFrac_encloses (Profiles.NonlinearWeightBounds.integerHullBalls_encloses
    (encloses_of_eq (GridBall.ofNat_encloses P _) (by simp))
    (encloses_of_eq (GridBall.ofNat_encloses P _) (by simp))) (by simp)

private theorem panelBallsHull_encloses {S : ℕ → IntervalBalls} {F : ℕ → RationalInterval}
    {base : ℕ} (count : ℕ) (h : ∀ i, base ≤ i → i ≤ base + count → (S i).Encloses P (F i)) :
    (panelBallsHull S base count).Encloses P (panelRangeHull F base count) := by
  induction count with
  | zero => exact h base le_rfl (by omega)
  | succ n ih =>
    exact hull_encloses (ih fun i h₁ h₂ ↦ h i h₁ (by omega)) (h _ (by omega) (by omega))

/-- For `k < 1026`, `gramCellHullBalls S k` encloses `gramCellHull F k` when every `S i` with
`i < 8000` encloses `F i`. -/
theorem gramCellHullBalls_encloses {S : ℕ → IntervalBalls} {F : ℕ → RationalInterval} {k : ℕ}
    (hk : k < 1026) (h : ∀ i < 8000, (S i).Encloses P (F i)) :
    (gramCellHullBalls S k).Encloses P (gramCellHull F k) := by
  have hg := gramCell_geometry ⟨k, hk⟩
  exact panelBallsHull_encloses _ fun i _ h₂ ↦ h i (by simp only at hg; omega)

/-- `gramCellCoordinate k` starts at `gramCellStart k / 800` when the cell starts are ordered. -/
theorem gramCellCoordinate_lo {k : ℕ} (hk : gramCellStart k ≤ gramCellStart (k + 1)) :
    (gramCellCoordinate k).lo = (gramCellStart k : ℚ) / 800 := by
  have h : (gramCellStart k : ℚ) ≤ gramCellStart (k + 1) := by exact_mod_cast hk
  have h' : 1 / 800 * (gramCellStart k : ℚ) ≤ 1 / 800 * (gramCellStart (k + 1) : ℚ) := by
    linarith
  simp only [gramCellCoordinate, Profiles.NonlinearWeightBounds.integerHull,
    RationalInterval.mul_lo, RationalInterval.const_lo, RationalInterval.const_hi,
    RationalInterval.hull_lo, RationalInterval.hull_hi, Int.cast_natCast, min_eq_left h,
    max_eq_right h, min_self, min_eq_left h']
  ring

/-- `gramCellCoordinate k` ends at `gramCellStart (k + 1) / 800` when the cell starts are
ordered. -/
theorem gramCellCoordinate_hi {k : ℕ} (hk : gramCellStart k ≤ gramCellStart (k + 1)) :
    (gramCellCoordinate k).hi = (gramCellStart (k + 1) : ℚ) / 800 := by
  have h : (gramCellStart k : ℚ) ≤ gramCellStart (k + 1) := by exact_mod_cast hk
  have h' : 1 / 800 * (gramCellStart k : ℚ) ≤ 1 / 800 * (gramCellStart (k + 1) : ℚ) := by
    linarith
  simp only [gramCellCoordinate, Profiles.NonlinearWeightBounds.integerHull,
    RationalInterval.mul_hi, RationalInterval.const_lo, RationalInterval.const_hi,
    RationalInterval.hull_lo, RationalInterval.hull_hi, Int.cast_natCast, min_eq_left h,
    max_eq_right h, max_self, max_eq_right h']
  ring

end DeGregorio.Stability.Refined.Canonical
