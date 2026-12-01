/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Fields

/-!
# The angular rows in slots of width 300

The stored rows `thetaWideStored κ l` are the widened angular rows, so they inherit
`AngularRowsSound` (`evenAngularRowsSoundWide`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- The stored chunks of kind `κ`. -/
def thetaWideChunks (κ : ℕ) : List ℕ :=
  cond (Nat.beq κ 0) (thetaWideChunks0) <|
  cond (Nat.beq κ 1) (thetaWideChunks1) <|
  cond (Nat.beq κ 2) (thetaWideChunks2) <|
  cond (Nat.beq κ 3) (thetaWideChunks3) <|
  cond (Nat.beq κ 4) (thetaWideChunks4) <|
  cond (Nat.beq κ 5) (thetaWideChunks5) <|
  thetaWideChunks6

/-- The stored angular row of kind `κ` and index `l`, width `300`. -/
def thetaWideStored (κ l : ℕ) : ℕ :=
  slot (300 * 613) (l % 8) ((thetaWideChunks κ).getD (l / 8) 0)

/-- For `κ < 7` and `l < 150`, the stored angular row preserves all 613 signed values when widened
from 233 to 300 bits. -/
theorem thetaWideStored_eq {κ l : ℕ} (hκ : κ < 7) (hl : l < 150) :
    thetaWideStored κ l = DecayingCoefficients.widenRow 233 300 10 613 (thetaRow κ l) := by
  have h : ∀ κ < 7, natAll 150 (fun l ↦ Nat.beq
      (slot (300 * 613) (l % 8) ((thetaWideChunks κ).getD (l / 8) 0))
      (thetaWideRow κ l)) = true := by
    intro κ hκ
    interval_cases κ
    exacts [thetaWideStored0_check, thetaWideStored1_check, thetaWideStored2_check,
      thetaWideStored3_check, thetaWideStored4_check, thetaWideStored5_check,
      thetaWideStored6_check]
  exact Nat.eq_of_beq_eq_true (natAll_spec (h κ hκ) hl)

set_option exponentiation.threshold 4096 in
/-- The angular rows of the even fields on the rule `P = 612`, width `300`. -/
theorem evenAngularRowsSoundWide : AngularRowsSound 150 612 82 300 (2 ^ 99)
    (fun κ ↦ (angularT κ : ℝ))
    (fun κ ↦ (angularT κ : ℝ) / 2 ^ 62 +
      2 * ((4 * (2 * 150) * (2 * 150 + 1) : ℕ) : ℝ) / 2 ^ 82 +
      2 * (150 + 1) * (2 ^ angularShift 400 κ - 1) / 2 ^ angularDenExp 150 κ)
    thetaWideStored :=
  DecayingCoefficients.angularRowsSound_widen evenAngularRowsSound (by norm_num)
    (by norm_num) fun _ hκ _ hl ↦ thetaWideStored_eq hκ hl

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
