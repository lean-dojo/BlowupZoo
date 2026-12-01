/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyShardsStored
public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredEnclosure
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.PackedJsonLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Determinant.EnergyShardsStored -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.EnergyStoredEnclosure -- shake: keep

/-!
# The stored energy data of the frozen odd fields

The checked data of the energy enclosure of the frozen odd fields: rational bounds
`[capSqrtLo j, capSqrtHi j]` of `√μ_j` at `2^-40` (`capSqrt_check`, `capSqrt_pos`), the dyadic
centers `energyCenterVal` at `2^-30`, stored in `Computation/Determinant/Data/energy-center.json`,
and their matrix `frozenEnergyCenter`, the totals of the checked node sums read from one packed
number (`energyTotalLit`, `gradTotal_eq_fast`, `massTotal_eq_fast`), the entry checks of the
centers (`energyEntries_check`) and the bound `storedNodeErr (2^344) (2^374) ≤ 0.0204`
(`storedNodeErr_le`). With the energy enclosure of a family they give
`Determinant.frozenEnergy_enclosure` (`Eigenvalue/Shifted/Zero/Energy`). Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics FiniteRank

/-- The numerators of the lower bounds of `√μ_j` at `2^-40`. -/
def capSqrtLoNum : List ℕ :=
  [7198391994113, 4438138260304, 3207048229278, 2544074173663, 2135152127618, 1838727076859,
   1615896221086, 1548367002958, 1430211353330, 1291516802260, 1185987776740, 1134154147895,
   1077518472239, 1036056625990, 1010011144717, 978899649007, 951568223503, 927553467816,
   892733587910, 875947652520, 841792748099, 820627951957, 799353774326, 768383541276,
   760588550485]

/-- A lower bound of `√μ_a`. -/
def capSqrtLo (a : ℕ) : ℚ := (capSqrtLoNum.getD a 0 : ℚ) / ((2 ^ 40 : ℕ) : ℚ)

/-- An upper bound of `√μ_a`. -/
def capSqrtHi (a : ℕ) : ℚ := ((capSqrtLoNum.getD a 0 + 1 : ℕ) : ℚ) / ((2 ^ 40 : ℕ) : ℚ)

/-- The bounds bracket the square roots: `capSqrtLo j ^ 2 ≤ μ_j ≤ capSqrtHi j ^ 2`. -/
theorem capSqrt_check : ∀ j : Fin 25, capSqrtLo j ^ 2 ≤ Ball.oddCaptureEigenvalueRat j ∧
    Ball.oddCaptureEigenvalueRat j ≤ capSqrtHi j ^ 2 := by
  decide +kernel

/-- The bounds are positive and `1 / capSqrtLo a ≤ 1.4457`. -/
theorem capSqrt_pos : ∀ a < 25, 0 < capSqrtLo a ∧ 0 < capSqrtHi a ∧
    1 / capSqrtLo a ≤ 14457 / 10000 := by
  decide +kernel

/-- The stored centers, pairs `a ≤ b` in turn. -/
def energyCenterLit : ℕ :=
  packed_int_literal% 56 325
    (include_str "../Computation/Determinant/Data/energy-center.json") "center"

/-- The center of the pair `(a, b)`. -/
def energyCenterVal (a b : ℕ) : ℚ :=
  (signedSlot 56 (pairIndex (min a b) (max a b)) energyCenterLit : ℚ) / ((2 ^ 30 : ℕ) : ℚ)

/-- The centers are symmetric in the pair. -/
theorem energyCenterVal_symm (a b : ℕ) : energyCenterVal a b = energyCenterVal b a := by
  unfold energyCenterVal
  rw [min_comm, max_comm]

/-- The rounding tolerance of the stored node values is at most `2^374`. -/
theorem shardTol_le : shardTol energyShardScaleN ≤ 2 ^ 374 := by
  decide +kernel

/-- The rounding scales of the stored node values sum to at most `2^372`. -/
theorem scaleSum_le : scaleSum energyShardScaleN ≤ 2 ^ 372 := by
  decide +kernel

/-- The stored node literals fit `2^11` slots of `48` bits. -/
theorem energyShardLitN_lt : ∀ j < 305, energyShardLitN j < 2 ^ (48 * 2 ^ 11) := by
  decide +kernel

/-- The packed totals of the stored values of all nodes. -/
def energyTotalLit : ℕ :=
  nat_literal% (totalPack energyShardScaleN energyShardLitN)

/-- The sum of the rounding scales of the stored values. -/
def energyScaleLit : ℕ :=
  nat_literal% (scaleSum energyShardScaleN)

/-- The packed totals and the sum of the scales are those of the stored node values. -/
theorem energyTotalLit_eq : energyTotalLit = totalPack energyShardScaleN energyShardLitN ∧
    energyScaleLit = scaleSum energyShardScaleN := by
  decide +kernel

/-- The total of group `g` read from the packed totals. -/
def groupTotalFast (g a b : ℕ) : ℤ :=
  (slot 424 (4 * pairIndex a b + g) energyTotalLit : ℤ) - ((2 ^ 47 * energyScaleLit : ℕ) : ℤ)

/-- `gradTotal` read from the packed totals. -/
def gradTotalFast (a b : ℕ) : ℤ :=
  groupTotalFast 1 a b + groupTotalFast 2 a b + groupTotalFast 3 a b

/-- `massTotal` read from the packed totals. -/
def massTotalFast (a b : ℕ) : ℤ := groupTotalFast 0 a b

/-- The total of the group `g` of a pair is read from the packed totals. -/
private theorem groupTotal_eq_fast {g : ℕ} (hg : g < 4) {a b : ℕ} (hb : b < 25) :
    groupTotal energyShardScaleN energyShardLitN g a b = groupTotalFast g a b := by
  rw [groupTotal_eq_totalPack energyShardLitN_lt scaleSum_le hg hb, groupTotalFast,
    energyTotalLit_eq.1, energyTotalLit_eq.2]
  push_cast
  rfl

/-- The gradient total of a pair is read from the packed totals. -/
theorem gradTotal_eq_fast {a b : ℕ} (hb : b < 25) :
    gradTotal energyShardScaleN energyShardLitN a b = gradTotalFast a b := by
  rw [gradTotal, gradTotalFast, groupTotal_eq_fast (by norm_num) hb,
    groupTotal_eq_fast (by norm_num) hb, groupTotal_eq_fast (by norm_num) hb]

/-- The mass total of a pair is read from the packed totals. -/
theorem massTotal_eq_fast {a b : ℕ} (hb : b < 25) :
    massTotal energyShardScaleN energyShardLitN a b = massTotalFast a b := by
  rw [massTotal, massTotalFast, groupTotal_eq_fast (by norm_num) hb]

/-- Every center passes the entry check against the totals of its pair, within `10^-6`. -/
theorem energyEntries_check (a : Fin 25) : ∀ b < 25, (a : ℕ) ≤ b →
    energyEntryOk capSqrtLo capSqrtHi (1 / 1000000)
      (energyKernelValue (gradTotalFast a b) (massTotalFast a b)) (energyCenterVal a b) a b := by
  revert a
  cega [batch := 1]

set_option exponentiation.threshold 1000 in
/-- The node error at square sums `2^344` and rounding tolerance `2^374` is at most
`0.0204`. -/
theorem storedNodeErr_le : storedNodeErr (2 ^ 344) (2 ^ 374) ≤ 204 / 10000 := by
  have hX : √(601 * 2 ^ 344) / 2 ^ 163 ≤ (12552 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc √(601 * 2 ^ 344) ≤ √((12552 * 2 ^ 163) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := Real.sqrt_sq (by positivity)
  have hX0 : (0 : ℝ) ≤ √(601 * 2 ^ 344) / 2 ^ 163 := by positivity
  have hXE : (0 : ℝ) ≤ storedXiErr := by unfold storedXiErr; positivity
  have hg : gramErr (√(601 * 2 ^ 344) / 2 ^ 163) storedXiErr (1 / 2 ^ 64) ≤
      gramErr 12552 storedXiErr (1 / 2 ^ 64) := by
    unfold gramErr
    gcongr
  have hpi := Real.pi_lt_d20
  have hpi0 := Real.pi_pos
  unfold storedNodeErr
  have hg0 : 0 ≤ gramErr (√(601 * 2 ^ 344) / 2 ^ 163) storedXiErr (1 / 2 ^ 64) := by
    unfold gramErr; positivity
  calc _ ≤ 3.14159265358979323847 / 2 * (27 / (4 * 22 ^ 2) + 3 * (Frozen.energyWeight : ℝ)) *
          gramErr 12552 storedXiErr (1 / 2 ^ 64) +
        3.14159265358979323847 / (4 * 304) * (1 / (4 * 22 ^ 2) + (Frozen.energyWeight : ℝ)) *
          ((2 : ℝ) ^ 374) / 2 ^ 390 := by
        have hc : (0 : ℝ) ≤ Frozen.energyWeight := by norm_num [Frozen.energyWeight]
        gcongr
    _ ≤ _ := by norm_num [gramErr, storedXiErr, Frozen.energyWeight]

/-- The centers of the energy Gram matrix of the frozen odd fields. -/
def frozenEnergyCenter : Matrix (Fin 25) (Fin 25) ℝ := fun a b ↦ (energyCenterVal a b : ℝ)

end NavierStokes.Nonuniqueness.Determinant
