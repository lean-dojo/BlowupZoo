/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S0
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S1
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S2
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S3
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S4
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S5
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S6
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S7
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S8
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S9
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S10
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S11
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S12
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S13
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S14
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC0S15
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S0
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S1
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S2
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S3
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S4
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S5
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S6
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S7
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S8
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S9
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S10
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S11
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S12
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S13
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S14
public import NavierStokes.Nonuniqueness.Ball.RadialRows.EvenC1S15

/-!
# The stored radial coefficient rows of the even modes

`evenRadialRow c j` reads row `j` (the power `2j + 1`) of component `c` from the shard
literals; `evenRadialRow_eq` identifies it with `radialCoeffRow`. The powers of the other parity
have the bias row (`radialCoeffRow_eq_biasRow`), since every even mode has parity `1`. Hence
`evenRadialNodeRowStored`, the packed evaluation from the stored rows, equals `radialNodeRow`
(`evenRadialNodeRowStored_eq`), and the bounds of `abs_evenRadialNodeRow_sub_le` hold for it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Row `j` of component `0` of the even radial coefficients, from the shard literals. -/
def evenRadialRow0 (j : ℕ) : ℕ :=
  if j < 10 then slot (radialSlotWidth * 1257) (j - 0) evenRadialRowsC0S0 else
  if j < 20 then slot (radialSlotWidth * 1257) (j - 10) evenRadialRowsC0S1 else
  if j < 30 then slot (radialSlotWidth * 1257) (j - 20) evenRadialRowsC0S2 else
  if j < 40 then slot (radialSlotWidth * 1257) (j - 30) evenRadialRowsC0S3 else
  if j < 50 then slot (radialSlotWidth * 1257) (j - 40) evenRadialRowsC0S4 else
  if j < 60 then slot (radialSlotWidth * 1257) (j - 50) evenRadialRowsC0S5 else
  if j < 70 then slot (radialSlotWidth * 1257) (j - 60) evenRadialRowsC0S6 else
  if j < 80 then slot (radialSlotWidth * 1257) (j - 70) evenRadialRowsC0S7 else
  if j < 90 then slot (radialSlotWidth * 1257) (j - 80) evenRadialRowsC0S8 else
  if j < 100 then slot (radialSlotWidth * 1257) (j - 90) evenRadialRowsC0S9 else
  if j < 110 then slot (radialSlotWidth * 1257) (j - 100) evenRadialRowsC0S10 else
  if j < 120 then slot (radialSlotWidth * 1257) (j - 110) evenRadialRowsC0S11 else
  if j < 130 then slot (radialSlotWidth * 1257) (j - 120) evenRadialRowsC0S12 else
  if j < 140 then slot (radialSlotWidth * 1257) (j - 130) evenRadialRowsC0S13 else
  if j < 150 then slot (radialSlotWidth * 1257) (j - 140) evenRadialRowsC0S14 else
  slot (radialSlotWidth * 1257) (j - 150) evenRadialRowsC0S15

/-- Row `j` of component `1` of the even radial coefficients, from the shard literals. -/
def evenRadialRow1 (j : ℕ) : ℕ :=
  if j < 10 then slot (radialSlotWidth * 1257) (j - 0) evenRadialRowsC1S0 else
  if j < 20 then slot (radialSlotWidth * 1257) (j - 10) evenRadialRowsC1S1 else
  if j < 30 then slot (radialSlotWidth * 1257) (j - 20) evenRadialRowsC1S2 else
  if j < 40 then slot (radialSlotWidth * 1257) (j - 30) evenRadialRowsC1S3 else
  if j < 50 then slot (radialSlotWidth * 1257) (j - 40) evenRadialRowsC1S4 else
  if j < 60 then slot (radialSlotWidth * 1257) (j - 50) evenRadialRowsC1S5 else
  if j < 70 then slot (radialSlotWidth * 1257) (j - 60) evenRadialRowsC1S6 else
  if j < 80 then slot (radialSlotWidth * 1257) (j - 70) evenRadialRowsC1S7 else
  if j < 90 then slot (radialSlotWidth * 1257) (j - 80) evenRadialRowsC1S8 else
  if j < 100 then slot (radialSlotWidth * 1257) (j - 90) evenRadialRowsC1S9 else
  if j < 110 then slot (radialSlotWidth * 1257) (j - 100) evenRadialRowsC1S10 else
  if j < 120 then slot (radialSlotWidth * 1257) (j - 110) evenRadialRowsC1S11 else
  if j < 130 then slot (radialSlotWidth * 1257) (j - 120) evenRadialRowsC1S12 else
  if j < 140 then slot (radialSlotWidth * 1257) (j - 130) evenRadialRowsC1S13 else
  if j < 150 then slot (radialSlotWidth * 1257) (j - 140) evenRadialRowsC1S14 else
  slot (radialSlotWidth * 1257) (j - 150) evenRadialRowsC1S15

/-- Row `j` of component `c` of the even radial coefficients. -/
def evenRadialRow (c j : ℕ) : ℕ := if c = 0 then evenRadialRow0 j else evenRadialRow1 j

/-- For `j < 158` the stored row `evenRadialRow0 j` is the coefficient row `radialCoeffRow` of
component `0` of the even modes at the power `2j + 1`. The proof finds the shard that holds row `j`,
one of sixteen (ten rows each, eight in the last), and applies the kernel check of that shard, one
of the theorems `evenRadialRowsC0S0_spec` to `evenRadialRowsC0S15_spec`. -/
private theorem evenRadialRow0_eq {j : ℕ} (hj : j < 158) :
    evenRadialRow0 j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257
      evenRadialMode 0 (2 * j + 1) := by
  unfold evenRadialRow0
  by_cases h0 : j < 10
  · simp only [h0, ↓reduceIte]
    have h := evenRadialRowsC0S0_spec ⟨j - 0, by omega⟩
    simp only at h
    rw [h, show 0 + (j - 0) = j by omega]
  simp only [h0, ↓reduceIte]
  by_cases h1 : j < 20
  · simp only [h1, ↓reduceIte]
    have h := evenRadialRowsC0S1_spec ⟨j - 10, by omega⟩
    simp only at h
    rw [h, show 10 + (j - 10) = j by omega]
  simp only [h1, ↓reduceIte]
  by_cases h2 : j < 30
  · simp only [h2, ↓reduceIte]
    have h := evenRadialRowsC0S2_spec ⟨j - 20, by omega⟩
    simp only at h
    rw [h, show 20 + (j - 20) = j by omega]
  simp only [h2, ↓reduceIte]
  by_cases h3 : j < 40
  · simp only [h3, ↓reduceIte]
    have h := evenRadialRowsC0S3_spec ⟨j - 30, by omega⟩
    simp only at h
    rw [h, show 30 + (j - 30) = j by omega]
  simp only [h3, ↓reduceIte]
  by_cases h4 : j < 50
  · simp only [h4, ↓reduceIte]
    have h := evenRadialRowsC0S4_spec ⟨j - 40, by omega⟩
    simp only at h
    rw [h, show 40 + (j - 40) = j by omega]
  simp only [h4, ↓reduceIte]
  by_cases h5 : j < 60
  · simp only [h5, ↓reduceIte]
    have h := evenRadialRowsC0S5_spec ⟨j - 50, by omega⟩
    simp only at h
    rw [h, show 50 + (j - 50) = j by omega]
  simp only [h5, ↓reduceIte]
  by_cases h6 : j < 70
  · simp only [h6, ↓reduceIte]
    have h := evenRadialRowsC0S6_spec ⟨j - 60, by omega⟩
    simp only at h
    rw [h, show 60 + (j - 60) = j by omega]
  simp only [h6, ↓reduceIte]
  by_cases h7 : j < 80
  · simp only [h7, ↓reduceIte]
    have h := evenRadialRowsC0S7_spec ⟨j - 70, by omega⟩
    simp only at h
    rw [h, show 70 + (j - 70) = j by omega]
  simp only [h7, ↓reduceIte]
  by_cases h8 : j < 90
  · simp only [h8, ↓reduceIte]
    have h := evenRadialRowsC0S8_spec ⟨j - 80, by omega⟩
    simp only at h
    rw [h, show 80 + (j - 80) = j by omega]
  simp only [h8, ↓reduceIte]
  by_cases h9 : j < 100
  · simp only [h9, ↓reduceIte]
    have h := evenRadialRowsC0S9_spec ⟨j - 90, by omega⟩
    simp only at h
    rw [h, show 90 + (j - 90) = j by omega]
  simp only [h9, ↓reduceIte]
  by_cases h10 : j < 110
  · simp only [h10, ↓reduceIte]
    have h := evenRadialRowsC0S10_spec ⟨j - 100, by omega⟩
    simp only at h
    rw [h, show 100 + (j - 100) = j by omega]
  simp only [h10, ↓reduceIte]
  by_cases h11 : j < 120
  · simp only [h11, ↓reduceIte]
    have h := evenRadialRowsC0S11_spec ⟨j - 110, by omega⟩
    simp only at h
    rw [h, show 110 + (j - 110) = j by omega]
  simp only [h11, ↓reduceIte]
  by_cases h12 : j < 130
  · simp only [h12, ↓reduceIte]
    have h := evenRadialRowsC0S12_spec ⟨j - 120, by omega⟩
    simp only at h
    rw [h, show 120 + (j - 120) = j by omega]
  simp only [h12, ↓reduceIte]
  by_cases h13 : j < 140
  · simp only [h13, ↓reduceIte]
    have h := evenRadialRowsC0S13_spec ⟨j - 130, by omega⟩
    simp only at h
    rw [h, show 130 + (j - 130) = j by omega]
  simp only [h13, ↓reduceIte]
  by_cases h14 : j < 150
  · simp only [h14, ↓reduceIte]
    have h := evenRadialRowsC0S14_spec ⟨j - 140, by omega⟩
    simp only at h
    rw [h, show 140 + (j - 140) = j by omega]
  simp only [h14, ↓reduceIte]
  have h := evenRadialRowsC0S15_spec ⟨j - 150, by omega⟩
  simp only at h
  rw [h, show 150 + (j - 150) = j by omega]

/-- For `j < 158` the stored row `evenRadialRow1 j` is the coefficient row `radialCoeffRow` of
component `1` of the even modes at the power `2j + 1`. The proof finds the shard that holds row `j`,
one of sixteen (ten rows each, eight in the last), and applies the kernel check of that shard, one
of the theorems `evenRadialRowsC1S0_spec` to `evenRadialRowsC1S15_spec`. -/
private theorem evenRadialRow1_eq {j : ℕ} (hj : j < 158) :
    evenRadialRow1 j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257
      evenRadialMode 1 (2 * j + 1) := by
  unfold evenRadialRow1
  by_cases h0 : j < 10
  · simp only [h0, ↓reduceIte]
    have h := evenRadialRowsC1S0_spec ⟨j - 0, by omega⟩
    simp only at h
    rw [h, show 0 + (j - 0) = j by omega]
  simp only [h0, ↓reduceIte]
  by_cases h1 : j < 20
  · simp only [h1, ↓reduceIte]
    have h := evenRadialRowsC1S1_spec ⟨j - 10, by omega⟩
    simp only at h
    rw [h, show 10 + (j - 10) = j by omega]
  simp only [h1, ↓reduceIte]
  by_cases h2 : j < 30
  · simp only [h2, ↓reduceIte]
    have h := evenRadialRowsC1S2_spec ⟨j - 20, by omega⟩
    simp only at h
    rw [h, show 20 + (j - 20) = j by omega]
  simp only [h2, ↓reduceIte]
  by_cases h3 : j < 40
  · simp only [h3, ↓reduceIte]
    have h := evenRadialRowsC1S3_spec ⟨j - 30, by omega⟩
    simp only at h
    rw [h, show 30 + (j - 30) = j by omega]
  simp only [h3, ↓reduceIte]
  by_cases h4 : j < 50
  · simp only [h4, ↓reduceIte]
    have h := evenRadialRowsC1S4_spec ⟨j - 40, by omega⟩
    simp only at h
    rw [h, show 40 + (j - 40) = j by omega]
  simp only [h4, ↓reduceIte]
  by_cases h5 : j < 60
  · simp only [h5, ↓reduceIte]
    have h := evenRadialRowsC1S5_spec ⟨j - 50, by omega⟩
    simp only at h
    rw [h, show 50 + (j - 50) = j by omega]
  simp only [h5, ↓reduceIte]
  by_cases h6 : j < 70
  · simp only [h6, ↓reduceIte]
    have h := evenRadialRowsC1S6_spec ⟨j - 60, by omega⟩
    simp only at h
    rw [h, show 60 + (j - 60) = j by omega]
  simp only [h6, ↓reduceIte]
  by_cases h7 : j < 80
  · simp only [h7, ↓reduceIte]
    have h := evenRadialRowsC1S7_spec ⟨j - 70, by omega⟩
    simp only at h
    rw [h, show 70 + (j - 70) = j by omega]
  simp only [h7, ↓reduceIte]
  by_cases h8 : j < 90
  · simp only [h8, ↓reduceIte]
    have h := evenRadialRowsC1S8_spec ⟨j - 80, by omega⟩
    simp only at h
    rw [h, show 80 + (j - 80) = j by omega]
  simp only [h8, ↓reduceIte]
  by_cases h9 : j < 100
  · simp only [h9, ↓reduceIte]
    have h := evenRadialRowsC1S9_spec ⟨j - 90, by omega⟩
    simp only at h
    rw [h, show 90 + (j - 90) = j by omega]
  simp only [h9, ↓reduceIte]
  by_cases h10 : j < 110
  · simp only [h10, ↓reduceIte]
    have h := evenRadialRowsC1S10_spec ⟨j - 100, by omega⟩
    simp only at h
    rw [h, show 100 + (j - 100) = j by omega]
  simp only [h10, ↓reduceIte]
  by_cases h11 : j < 120
  · simp only [h11, ↓reduceIte]
    have h := evenRadialRowsC1S11_spec ⟨j - 110, by omega⟩
    simp only at h
    rw [h, show 110 + (j - 110) = j by omega]
  simp only [h11, ↓reduceIte]
  by_cases h12 : j < 130
  · simp only [h12, ↓reduceIte]
    have h := evenRadialRowsC1S12_spec ⟨j - 120, by omega⟩
    simp only at h
    rw [h, show 120 + (j - 120) = j by omega]
  simp only [h12, ↓reduceIte]
  by_cases h13 : j < 140
  · simp only [h13, ↓reduceIte]
    have h := evenRadialRowsC1S13_spec ⟨j - 130, by omega⟩
    simp only at h
    rw [h, show 130 + (j - 130) = j by omega]
  simp only [h13, ↓reduceIte]
  by_cases h14 : j < 150
  · simp only [h14, ↓reduceIte]
    have h := evenRadialRowsC1S14_spec ⟨j - 140, by omega⟩
    simp only at h
    rw [h, show 140 + (j - 140) = j by omega]
  simp only [h14, ↓reduceIte]
  have h := evenRadialRowsC1S15_spec ⟨j - 150, by omega⟩
  simp only at h
  rw [h, show 150 + (j - 150) = j by omega]

/-- The 158 stored rows of each component equal the 1257-mode coefficient program at powers
`2j + 1`. -/
theorem evenRadialRow_eq {c j : ℕ} (hc : c ≤ 1) (hj : j < 158) :
    evenRadialRow c j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257
      evenRadialMode c (2 * j + 1) := by
  unfold evenRadialRow
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp only [↓reduceIte]; exact evenRadialRow0_eq hj
  · simp only [one_ne_zero, ↓reduceIte]; exact evenRadialRow1_eq hj

/-- The rows of all powers from the stored literals: the bias row at powers of parity
`0`. -/
def evenRadialRowAt (c p : ℕ) : ℕ :=
  if p % 2 = 1 then evenRadialRow c (p / 2) else biasRow radialSlotWidth 1257

/-- The stored even row selector agrees with the coefficient program at every active power, using a
bias row for the opposite parity. -/
theorem evenRadialRowAt_eq {c p : ℕ} (hc : c ≤ 1) (hp : p < radialPowerCount) :
    evenRadialRowAt c p = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257
      evenRadialMode c p := by
  unfold evenRadialRowAt
  split_ifs with h
  · rw [evenRadialRow_eq hc (by unfold radialPowerCount at hp; omega)]
    congr 1
    omega
  · refine (radialCoeffRow_eq_biasRow (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
    · exact one_le_degree_of_radialModeCheck (evenRadialMode_check ⟨k, hk⟩)
    · have hpar : (evenRadialMode k).parity = 1 := evenRadialMode_parity ⟨k, hk⟩
      rw [hpar]
      omega

/-- The packed radial values of the even modes at `s = u / v` from the stored rows. -/
def evenRadialNodeRowStored (c u v : ℕ) : ℕ :=
  packedPowerRow radialSlotWidth 1257 radialPowerBits u v radialPowerCount (evenRadialRowAt c)

/-- Packed evaluation of the stored even coefficient rows equals the 1257-mode radial node program
at `u/v`. -/
theorem evenRadialNodeRowStored_eq {c : ℕ} (hc : c ≤ 1) (u v : ℕ) :
    evenRadialNodeRowStored c u v = radialNodeRow radialRootExponent radialCoeffBits
      radialPowerBits radialSlotWidth radialPowerCount 1257 evenRadialMode c u v :=
  packedPowerRow_eq_radialNodeRow (fun _ hp ↦ evenRadialRowAt_eq hc hp) u v

end NavierStokes.Nonuniqueness.Ball
