/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S0
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S1
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S2
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S3
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S4
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S5
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S6
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S7
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S8
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S9
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S10
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S11
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S12
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S13
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S14
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC0S15
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S0
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S1
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S2
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S3
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S4
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S5
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S6
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S7
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S8
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S9
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S10
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S11
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S12
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S13
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S14
public import NavierStokes.Nonuniqueness.Ball.RadialRows.OddC1S15

/-!
# The stored radial coefficient rows of the odd modes

`oddRadialRow c j` reads row `j` (the power `2j`) of component `c` from the shard
literals; `oddRadialRow_eq` identifies it with `radialCoeffRow`. The powers of the other parity
have the bias row (`radialCoeffRow_eq_biasRow`), since every odd mode has parity `0`. Hence
`oddRadialNodeRowStored`, the packed evaluation from the stored rows, equals `radialNodeRow`
(`oddRadialNodeRowStored_eq`), and the bounds of `abs_oddRadialNodeRow_sub_le` hold for it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Row `j` of component `0` of the odd radial coefficients, from the shard literals. -/
def oddRadialRow0 (j : ℕ) : ℕ :=
  if j < 10 then slot (radialSlotWidth * 1260) (j - 0) oddRadialRowsC0S0 else
  if j < 20 then slot (radialSlotWidth * 1260) (j - 10) oddRadialRowsC0S1 else
  if j < 30 then slot (radialSlotWidth * 1260) (j - 20) oddRadialRowsC0S2 else
  if j < 40 then slot (radialSlotWidth * 1260) (j - 30) oddRadialRowsC0S3 else
  if j < 50 then slot (radialSlotWidth * 1260) (j - 40) oddRadialRowsC0S4 else
  if j < 60 then slot (radialSlotWidth * 1260) (j - 50) oddRadialRowsC0S5 else
  if j < 70 then slot (radialSlotWidth * 1260) (j - 60) oddRadialRowsC0S6 else
  if j < 80 then slot (radialSlotWidth * 1260) (j - 70) oddRadialRowsC0S7 else
  if j < 90 then slot (radialSlotWidth * 1260) (j - 80) oddRadialRowsC0S8 else
  if j < 100 then slot (radialSlotWidth * 1260) (j - 90) oddRadialRowsC0S9 else
  if j < 110 then slot (radialSlotWidth * 1260) (j - 100) oddRadialRowsC0S10 else
  if j < 120 then slot (radialSlotWidth * 1260) (j - 110) oddRadialRowsC0S11 else
  if j < 130 then slot (radialSlotWidth * 1260) (j - 120) oddRadialRowsC0S12 else
  if j < 140 then slot (radialSlotWidth * 1260) (j - 130) oddRadialRowsC0S13 else
  if j < 150 then slot (radialSlotWidth * 1260) (j - 140) oddRadialRowsC0S14 else
  slot (radialSlotWidth * 1260) (j - 150) oddRadialRowsC0S15

/-- Row `j` of component `1` of the odd radial coefficients, from the shard literals. -/
def oddRadialRow1 (j : ℕ) : ℕ :=
  if j < 10 then slot (radialSlotWidth * 1260) (j - 0) oddRadialRowsC1S0 else
  if j < 20 then slot (radialSlotWidth * 1260) (j - 10) oddRadialRowsC1S1 else
  if j < 30 then slot (radialSlotWidth * 1260) (j - 20) oddRadialRowsC1S2 else
  if j < 40 then slot (radialSlotWidth * 1260) (j - 30) oddRadialRowsC1S3 else
  if j < 50 then slot (radialSlotWidth * 1260) (j - 40) oddRadialRowsC1S4 else
  if j < 60 then slot (radialSlotWidth * 1260) (j - 50) oddRadialRowsC1S5 else
  if j < 70 then slot (radialSlotWidth * 1260) (j - 60) oddRadialRowsC1S6 else
  if j < 80 then slot (radialSlotWidth * 1260) (j - 70) oddRadialRowsC1S7 else
  if j < 90 then slot (radialSlotWidth * 1260) (j - 80) oddRadialRowsC1S8 else
  if j < 100 then slot (radialSlotWidth * 1260) (j - 90) oddRadialRowsC1S9 else
  if j < 110 then slot (radialSlotWidth * 1260) (j - 100) oddRadialRowsC1S10 else
  if j < 120 then slot (radialSlotWidth * 1260) (j - 110) oddRadialRowsC1S11 else
  if j < 130 then slot (radialSlotWidth * 1260) (j - 120) oddRadialRowsC1S12 else
  if j < 140 then slot (radialSlotWidth * 1260) (j - 130) oddRadialRowsC1S13 else
  if j < 150 then slot (radialSlotWidth * 1260) (j - 140) oddRadialRowsC1S14 else
  slot (radialSlotWidth * 1260) (j - 150) oddRadialRowsC1S15

/-- Row `j` of component `c` of the odd radial coefficients. -/
def oddRadialRow (c j : ℕ) : ℕ := if c = 0 then oddRadialRow0 j else oddRadialRow1 j

/-- For `j < 158` the stored row `oddRadialRow0 j` is the coefficient row `radialCoeffRow` of
component `0` of the odd modes at the power `2j`. The proof finds the shard that holds row `j`, one
of sixteen (ten rows each, eight in the last), and applies the kernel check of that shard, one of
the theorems `oddRadialRowsC0S0_spec` to `oddRadialRowsC0S15_spec`. -/
private theorem oddRadialRow0_eq {j : ℕ} (hj : j < 158) :
    oddRadialRow0 j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1260
      oddRadialMode 0 (2 * j) := by
  unfold oddRadialRow0
  by_cases h0 : j < 10
  · simp only [h0, ↓reduceIte]
    have h := oddRadialRowsC0S0_spec ⟨j - 0, by omega⟩
    simp only at h
    rw [h, show 0 + (j - 0) = j by omega]
  simp only [h0, ↓reduceIte]
  by_cases h1 : j < 20
  · simp only [h1, ↓reduceIte]
    have h := oddRadialRowsC0S1_spec ⟨j - 10, by omega⟩
    simp only at h
    rw [h, show 10 + (j - 10) = j by omega]
  simp only [h1, ↓reduceIte]
  by_cases h2 : j < 30
  · simp only [h2, ↓reduceIte]
    have h := oddRadialRowsC0S2_spec ⟨j - 20, by omega⟩
    simp only at h
    rw [h, show 20 + (j - 20) = j by omega]
  simp only [h2, ↓reduceIte]
  by_cases h3 : j < 40
  · simp only [h3, ↓reduceIte]
    have h := oddRadialRowsC0S3_spec ⟨j - 30, by omega⟩
    simp only at h
    rw [h, show 30 + (j - 30) = j by omega]
  simp only [h3, ↓reduceIte]
  by_cases h4 : j < 50
  · simp only [h4, ↓reduceIte]
    have h := oddRadialRowsC0S4_spec ⟨j - 40, by omega⟩
    simp only at h
    rw [h, show 40 + (j - 40) = j by omega]
  simp only [h4, ↓reduceIte]
  by_cases h5 : j < 60
  · simp only [h5, ↓reduceIte]
    have h := oddRadialRowsC0S5_spec ⟨j - 50, by omega⟩
    simp only at h
    rw [h, show 50 + (j - 50) = j by omega]
  simp only [h5, ↓reduceIte]
  by_cases h6 : j < 70
  · simp only [h6, ↓reduceIte]
    have h := oddRadialRowsC0S6_spec ⟨j - 60, by omega⟩
    simp only at h
    rw [h, show 60 + (j - 60) = j by omega]
  simp only [h6, ↓reduceIte]
  by_cases h7 : j < 80
  · simp only [h7, ↓reduceIte]
    have h := oddRadialRowsC0S7_spec ⟨j - 70, by omega⟩
    simp only at h
    rw [h, show 70 + (j - 70) = j by omega]
  simp only [h7, ↓reduceIte]
  by_cases h8 : j < 90
  · simp only [h8, ↓reduceIte]
    have h := oddRadialRowsC0S8_spec ⟨j - 80, by omega⟩
    simp only at h
    rw [h, show 80 + (j - 80) = j by omega]
  simp only [h8, ↓reduceIte]
  by_cases h9 : j < 100
  · simp only [h9, ↓reduceIte]
    have h := oddRadialRowsC0S9_spec ⟨j - 90, by omega⟩
    simp only at h
    rw [h, show 90 + (j - 90) = j by omega]
  simp only [h9, ↓reduceIte]
  by_cases h10 : j < 110
  · simp only [h10, ↓reduceIte]
    have h := oddRadialRowsC0S10_spec ⟨j - 100, by omega⟩
    simp only at h
    rw [h, show 100 + (j - 100) = j by omega]
  simp only [h10, ↓reduceIte]
  by_cases h11 : j < 120
  · simp only [h11, ↓reduceIte]
    have h := oddRadialRowsC0S11_spec ⟨j - 110, by omega⟩
    simp only at h
    rw [h, show 110 + (j - 110) = j by omega]
  simp only [h11, ↓reduceIte]
  by_cases h12 : j < 130
  · simp only [h12, ↓reduceIte]
    have h := oddRadialRowsC0S12_spec ⟨j - 120, by omega⟩
    simp only at h
    rw [h, show 120 + (j - 120) = j by omega]
  simp only [h12, ↓reduceIte]
  by_cases h13 : j < 140
  · simp only [h13, ↓reduceIte]
    have h := oddRadialRowsC0S13_spec ⟨j - 130, by omega⟩
    simp only at h
    rw [h, show 130 + (j - 130) = j by omega]
  simp only [h13, ↓reduceIte]
  by_cases h14 : j < 150
  · simp only [h14, ↓reduceIte]
    have h := oddRadialRowsC0S14_spec ⟨j - 140, by omega⟩
    simp only at h
    rw [h, show 140 + (j - 140) = j by omega]
  simp only [h14, ↓reduceIte]
  have h := oddRadialRowsC0S15_spec ⟨j - 150, by omega⟩
  simp only at h
  rw [h, show 150 + (j - 150) = j by omega]

/-- For `j < 158` the stored row `oddRadialRow1 j` is the coefficient row `radialCoeffRow` of
component `1` of the odd modes at the power `2j`. The proof finds the shard that holds row `j`, one
of sixteen (ten rows each, eight in the last), and applies the kernel check of that shard, one of
the theorems `oddRadialRowsC1S0_spec` to `oddRadialRowsC1S15_spec`. -/
private theorem oddRadialRow1_eq {j : ℕ} (hj : j < 158) :
    oddRadialRow1 j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1260
      oddRadialMode 1 (2 * j) := by
  unfold oddRadialRow1
  by_cases h0 : j < 10
  · simp only [h0, ↓reduceIte]
    have h := oddRadialRowsC1S0_spec ⟨j - 0, by omega⟩
    simp only at h
    rw [h, show 0 + (j - 0) = j by omega]
  simp only [h0, ↓reduceIte]
  by_cases h1 : j < 20
  · simp only [h1, ↓reduceIte]
    have h := oddRadialRowsC1S1_spec ⟨j - 10, by omega⟩
    simp only at h
    rw [h, show 10 + (j - 10) = j by omega]
  simp only [h1, ↓reduceIte]
  by_cases h2 : j < 30
  · simp only [h2, ↓reduceIte]
    have h := oddRadialRowsC1S2_spec ⟨j - 20, by omega⟩
    simp only at h
    rw [h, show 20 + (j - 20) = j by omega]
  simp only [h2, ↓reduceIte]
  by_cases h3 : j < 40
  · simp only [h3, ↓reduceIte]
    have h := oddRadialRowsC1S3_spec ⟨j - 30, by omega⟩
    simp only at h
    rw [h, show 30 + (j - 30) = j by omega]
  simp only [h3, ↓reduceIte]
  by_cases h4 : j < 50
  · simp only [h4, ↓reduceIte]
    have h := oddRadialRowsC1S4_spec ⟨j - 40, by omega⟩
    simp only at h
    rw [h, show 40 + (j - 40) = j by omega]
  simp only [h4, ↓reduceIte]
  by_cases h5 : j < 60
  · simp only [h5, ↓reduceIte]
    have h := oddRadialRowsC1S5_spec ⟨j - 50, by omega⟩
    simp only at h
    rw [h, show 50 + (j - 50) = j by omega]
  simp only [h5, ↓reduceIte]
  by_cases h6 : j < 70
  · simp only [h6, ↓reduceIte]
    have h := oddRadialRowsC1S6_spec ⟨j - 60, by omega⟩
    simp only at h
    rw [h, show 60 + (j - 60) = j by omega]
  simp only [h6, ↓reduceIte]
  by_cases h7 : j < 80
  · simp only [h7, ↓reduceIte]
    have h := oddRadialRowsC1S7_spec ⟨j - 70, by omega⟩
    simp only at h
    rw [h, show 70 + (j - 70) = j by omega]
  simp only [h7, ↓reduceIte]
  by_cases h8 : j < 90
  · simp only [h8, ↓reduceIte]
    have h := oddRadialRowsC1S8_spec ⟨j - 80, by omega⟩
    simp only at h
    rw [h, show 80 + (j - 80) = j by omega]
  simp only [h8, ↓reduceIte]
  by_cases h9 : j < 100
  · simp only [h9, ↓reduceIte]
    have h := oddRadialRowsC1S9_spec ⟨j - 90, by omega⟩
    simp only at h
    rw [h, show 90 + (j - 90) = j by omega]
  simp only [h9, ↓reduceIte]
  by_cases h10 : j < 110
  · simp only [h10, ↓reduceIte]
    have h := oddRadialRowsC1S10_spec ⟨j - 100, by omega⟩
    simp only at h
    rw [h, show 100 + (j - 100) = j by omega]
  simp only [h10, ↓reduceIte]
  by_cases h11 : j < 120
  · simp only [h11, ↓reduceIte]
    have h := oddRadialRowsC1S11_spec ⟨j - 110, by omega⟩
    simp only at h
    rw [h, show 110 + (j - 110) = j by omega]
  simp only [h11, ↓reduceIte]
  by_cases h12 : j < 130
  · simp only [h12, ↓reduceIte]
    have h := oddRadialRowsC1S12_spec ⟨j - 120, by omega⟩
    simp only at h
    rw [h, show 120 + (j - 120) = j by omega]
  simp only [h12, ↓reduceIte]
  by_cases h13 : j < 140
  · simp only [h13, ↓reduceIte]
    have h := oddRadialRowsC1S13_spec ⟨j - 130, by omega⟩
    simp only at h
    rw [h, show 130 + (j - 130) = j by omega]
  simp only [h13, ↓reduceIte]
  by_cases h14 : j < 150
  · simp only [h14, ↓reduceIte]
    have h := oddRadialRowsC1S14_spec ⟨j - 140, by omega⟩
    simp only at h
    rw [h, show 140 + (j - 140) = j by omega]
  simp only [h14, ↓reduceIte]
  have h := oddRadialRowsC1S15_spec ⟨j - 150, by omega⟩
  simp only at h
  rw [h, show 150 + (j - 150) = j by omega]

/-- The 158 stored rows of each component equal the 1260-mode coefficient program at powers `2j`. -/
theorem oddRadialRow_eq {c j : ℕ} (hc : c ≤ 1) (hj : j < 158) :
    oddRadialRow c j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1260
      oddRadialMode c (2 * j) := by
  unfold oddRadialRow
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp only [↓reduceIte]; exact oddRadialRow0_eq hj
  · simp only [one_ne_zero, ↓reduceIte]; exact oddRadialRow1_eq hj

/-- The rows of all powers from the stored literals: the bias row at powers of parity
`1`. -/
def oddRadialRowAt (c p : ℕ) : ℕ :=
  if p % 2 = 0 then oddRadialRow c (p / 2) else biasRow radialSlotWidth 1260

/-- The stored odd row selector agrees with the coefficient program at every active power, using a
bias row for the opposite parity. -/
theorem oddRadialRowAt_eq {c p : ℕ} (hc : c ≤ 1) (hp : p < radialPowerCount) :
    oddRadialRowAt c p = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1260
      oddRadialMode c p := by
  unfold oddRadialRowAt
  split_ifs with h
  · rw [oddRadialRow_eq hc (by unfold radialPowerCount at hp; omega)]
    congr 1
    omega
  · refine (radialCoeffRow_eq_biasRow (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
    · exact one_le_degree_of_radialModeCheck (oddRadialMode_check ⟨k, hk⟩)
    · have hpar : (oddRadialMode k).parity = 0 := oddRadialMode_parity ⟨k, hk⟩
      rw [hpar]
      omega

/-- The packed radial values of the odd modes at `s = u / v` from the stored rows. -/
def oddRadialNodeRowStored (c u v : ℕ) : ℕ :=
  packedPowerRow radialSlotWidth 1260 radialPowerBits u v radialPowerCount (oddRadialRowAt c)

/-- Packed evaluation of the stored odd coefficient rows equals the 1260-mode radial node program at
`u/v`. -/
theorem oddRadialNodeRowStored_eq {c : ℕ} (hc : c ≤ 1) (u v : ℕ) :
    oddRadialNodeRowStored c u v = radialNodeRow radialRootExponent radialCoeffBits
      radialPowerBits radialSlotWidth radialPowerCount 1260 oddRadialMode c u v :=
  packedPowerRow_eq_radialNodeRow (fun _ hp ↦ oddRadialRowAt_eq hc hp) u v

end NavierStokes.Nonuniqueness.Ball
