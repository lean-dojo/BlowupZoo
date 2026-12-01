/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.DensityRange
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.RightRanges
public import CAS.Continuum.Interval.Rational.Bounds

/-!
# Compact certificates for signed Gram cells

A row records seven dyadic intervals: the density weight and the six signed
moments. Replay compares each proposed interval with the exact evaluator.
The integers are data; continuum soundness follows only after these comparisons
and every denominator check have passed the configured CEGA evaluator.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

/-- Decode an outward dyadic interval from two integer endpoints. -/
def storedInterval (row : Array ℤ) (offset : ℕ) : RationalInterval :=
  let a : ℚ := row[offset]?.getD 0 / (2 : ℚ) ^ 40
  let b : ℚ := row[offset + 1]?.getD 0 / (2 : ℚ) ^ 40
  ⟨⟨min a b, max a b⟩, min_le_max⟩

/-- The first two entries enclose the positive density weight. -/
def storedWeight (row : Array ℤ) : RationalInterval := storedInterval row 0

/-- The remaining entries follow the paper's paired moment order. -/
def storedMoment (row : Array ℤ) (j : Fin 3 × Bool) : RationalInterval :=
  storedInterval row (2 + 4 * j.1.val + if j.2 then 2 else 0)

/-- An exact rational inclusion check, with the proposed enclosure on the right. -/
def Covers (source target : RationalInterval) : Prop :=
  target.lo ≤ source.lo ∧ source.hi ≤ target.hi

instance (source target : RationalInterval) : Decidable (Covers source target) := by
  unfold Covers
  infer_instance

/-- A checked interval inclusion transfers every real member. -/
private theorem Covers.memReal {source target : RationalInterval} (h : Covers source target)
    {x : ℝ} (hx : source.MemReal x) : target.MemReal x :=
  memReal_of_bounds h.1 h.2 hx

/-- Replay obligations for an ordinary closed cell and its proposed compact row. -/
def OrdinaryCheck (i : Fin 8000) (row : Array ℤ) : Prop :=
  CellValid i ∧ 0 < (storedWeight row).lo ∧
    Covers (densityWeight i) (storedWeight row) ∧
      ∀ j : Fin 3 × Bool, Covers (momentRange i j) (storedMoment row j)

instance (i : Fin 8000) (row : Array ℤ) : Decidable (OrdinaryCheck i row) := by
  unfold OrdinaryCheck
  infer_instance

/-- The eighty paper panels belonging to one ordinary replay block. -/
def blockCell (b : Fin 99) (k : Fin 80) : Fin 8000 :=
  ⟨16 + 80 * b.val + k.val, by omega⟩

/-- Every stored row in one block satisfies the complete ordinary-cell check. -/
def OrdinaryBlockCheck (b : Fin 99) (rows : Array (Array ℤ)) : Prop :=
  ∀ k : Fin 80, OrdinaryCheck (blockCell b k) (rows[k.val]?.getD #[])

instance (b : Fin 99) (rows : Array (Array ℤ)) :
    Decidable (OrdinaryBlockCheck b rows) := by
  unfold OrdinaryBlockCheck
  infer_instance

/-- Replay obligations for a normalized right-collar cell. -/
def RightCheck (i : Fin 64) (row : Array ℤ) : Prop :=
  RightValid i ∧ 0 < (storedWeight row).lo ∧
    Covers (rightDensityWeight i) (storedWeight row) ∧
      ∀ j : Fin 3 × Bool, Covers (rightMomentRange i j) (storedMoment row j)

instance (i : Fin 64) (row : Array ℤ) : Decidable (RightCheck i row) := by
  unfold RightCheck
  infer_instance

/-- The final signed density range has one common, compact dyadic denominator. -/
def storedDensity (row : Array ℤ) (j k : Fin 3 × Bool) : RationalInterval :=
  (divPositiveOrZero ((storedMoment row j).mul (storedMoment row k))
    (storedWeight row)).dyadicHull 20

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
end

/-!
# Soundness of the compact signed-cell certificates

Seven stored intervals suffice for all thirty-six entries. Each finite replay
checks their inclusions against the exact evaluator. The continuum theorems
then transfer the real moments and positive density denominator to these
compact intervals before division.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ

/-- A checked compact row encloses every signed density entry on its ordinary panel. -/
theorem storedDensity_mem_of_ordinaryCheck {i : Fin 8000} (hlo : 0 < i.val)
    (hhi : i.val < 7999) {row : Array ℤ} (hc : OrdinaryCheck i row)
    (j k : Fin 3 × Bool) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (storedDensity row j k).MemReal (n₀ j x * n₀ k x / (R₀ x * φ x)) :=
  dyadicHull_sound 20 (divPositiveOrZero_sound hc.2.1
    (mul_sound
      ((hc.2.2.2 j).memReal (momentRange_mem hlo hhi hc.1.1 hc.1.2.1 j hx))
      ((hc.2.2.2 k).memReal (momentRange_mem hlo hhi hc.1.1 hc.1.2.1 k hx)))
    (hc.2.2.1.memReal (densityWeight_mem hlo hhi hc.1.1 hx)))

/-- Normalized row replay gives the same density after cancelling the endpoint factors. -/
theorem storedDensity_mem_of_rightCheck {i : Fin 64} {row : Array ℤ}
    (hc : RightCheck i row) (j k : Fin 3 × Bool) {x : ℝ}
    (hx : (Right.coordinate i).MemReal x) (hx10 : x < 10) :
    (storedDensity row j k).MemReal (n₀ j x * n₀ k x / (R₀ x * φ x)) := by
  have h := dyadicHull_sound 20 (divPositiveOrZero_sound hc.2.1
    (mul_sound ((hc.2.2.2 j).memReal (rightMomentRange_mem hc.1 j hx hx10))
      ((hc.2.2.2 k).memReal (rightMomentRange_mem hc.1 k hx hx10)))
    (hc.2.2.1.memReal (rightDensityWeight_mem hc.1 hx hx10)))
  change (storedDensity row j k).MemReal _ at h
  convert h using 1
  generalize n₀ j x = a, n₀ k x = b, R₀ x = r, φ x = w
  cas using (sub_pos.mpr hx10).ne'

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
end
end
