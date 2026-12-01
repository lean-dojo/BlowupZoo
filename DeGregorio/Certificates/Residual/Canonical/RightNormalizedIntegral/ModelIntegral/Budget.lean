/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Range0
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Range1
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Range2
public import CAS.CEGA

/-!
# Total integer budget for the ordinary model panels

The exact checker sums the upward-rounded bounds of all 3999 ordinary panels.
The final analytic estimate converts those integer units back to real integrals.
Each upward-rounded bound is bounded by the balls of its subcell bounds at precision `192`
(`modelUnitsBound`, `fastPanelUnits`), and these bounds are summed block by block.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The ball bounds of the blocks `31` to `62` of panels sum to at most `6180414829065194`. -/
private theorem natSum_fastPanelUnits_le :
    natSum 32 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (31 + b) k)) ≤ 6180414829065194 := by
  let F : ℕ → ℕ := fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 b k)
  exact (natSum_le_add_of_split (f := F) (s := 31) (a := 4) (b := 28)
      units_range_0 (natSum_le_add_of_split (f := F) (s := 35) (a := 4) (b := 24)
      units_range_1 (natSum_le_add_of_split (f := F) (s := 39) (a := 3) (b := 21)
      units_range_2 (natSum_le_add_of_split (f := F) (s := 42) (a := 4) (b := 17)
      units_range_3 (natSum_le_add_of_split (f := F) (s := 46) (a := 4) (b := 13)
      units_range_4 (natSum_le_add_of_split (f := F) (s := 50) (a := 3) (b := 10)
      units_range_5 (natSum_le_add_of_split (f := F) (s := 53) (a := 4) (b := 6)
      units_range_6 (natSum_le_add_of_split (f := F) (s := 57) (a := 3) (b := 3)
      units_range_7 (natSum_le_add_of_split (f := F) (s := 60) (a := 2) (b := 1)
      units_range_8 units_range_9)))))))))

/-- The ball bounds of all ordinary panels sum to at most `6180414829065194`. -/
private theorem natSum_modelUnitsBound_le : natSum 3999 (modelUnitsBound 192) ≤ 6180414829065194 :=
  (natSum_le_natSum_blocks (modelUnitsBound 192) (fastPanelUnits 192) fun j hj ↦
    (fastPanelUnits_eq (Nat.mod_lt _ (by norm_num)) (Nat.div_add_mod _ _) hj).symm).trans
    natSum_fastPanelUnits_le

/-- Exact summed budget for all 3999 nonsingular right panels. -/
private theorem modelIntegralUnits_sum_le :
    (∑ j : Fin 3999, modelIntegralUnits j.val) ≤ 6180414829065194 := by
  have htot := natSum_modelUnitsBound_le
  have hU (j : ℕ) (hj : j < 3999) : modelUnitsBound 192 j < unitsSentinel :=
    lt_of_le_of_lt ((le_natSum (modelUnitsBound 192) hj).trans htot)
      (by norm_num [unitsSentinel])
  calc (∑ j : Fin 3999, modelIntegralUnits j.val)
      ≤ ∑ j : Fin 3999, modelUnitsBound 192 j.val :=
        Finset.sum_le_sum fun j _ ↦ modelIntegralUnits_le j.isLt (hU j.val j.isLt)
    _ = natSum 3999 (modelUnitsBound 192) := by
        rw [natSum_eq_sum, Finset.sum_range]
    _ ≤ 6180414829065194 := htot.trans (by norm_num)

/-- The sum of the rational panel enclosures is at most `6.2 · 10⁻⁹`. -/
theorem modelIntegralBound_sum_le :
    (∑ j : Fin 3999,
      (modelIntegralBound ((Fin.natAdd 4000 j).castAdd 1) : ℝ)) ≤
        62 / 10000000000 := by
  calc
    _ ≤ ∑ j : Fin 3999, (modelIntegralUnits j.val : ℝ) / 10 ^ 24 :=
      Finset.sum_le_sum fun j _ ↦ modelIntegralBound_le_units j
    _ = ((∑ j : Fin 3999, modelIntegralUnits j.val : ℕ) : ℝ) / 10 ^ 24 := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (6180414829065194 : ℝ) / 10 ^ 24 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr modelIntegralUnits_sum_le) (by positivity)
    _ ≤ _ := by norm_num

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
