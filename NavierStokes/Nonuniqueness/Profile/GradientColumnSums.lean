/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientCells
public import CAS.Numerics.PackedJsonLiteral

/-!
# Stored column sums of the gradient certificate

`Data/GradientColumnSums.json`, written by `Computation/Gradient/gradient-column-sums.py`, holds
the proposed weighted column sums `∑_{i < 1203} |cell| i ^ a`, `a ≤ 2`: for the radial output
columns `j ≤ 150` and the entries `(0,0), (1,0), (0,1), (1,1), (2,2)` at index `15 j + 3 e + a`,
for the swirl output columns `l < 150` and the entries `(2,0), (0,2), (1,2)` at index
`9 l + 3 e + a`. The kernel recomputes the sums of a column in `gradientRadialColumnCheck` and
`gradientSwirlColumnCheck`; a passing check makes the stored values the sums
(`sum_eq_gradientRadialStoredSum`, `sum_eq_gradientSwirlStoredSum`).

The shard modules `Profile/Certificates/GradientRadialColumns*` and `GradientSwirlColumns*` that
run these checks are written by `Computation/Gradient/generate-column-shards.py`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-- The proposed radial column sums in signed slots of `1200` bits. -/
def gradientRadialSumsLiteral : ℕ :=
  packed_int_literal% 1200 2265 (include_str "Data/GradientColumnSums.json") "radial"

/-- The proposed swirl column sums in signed slots of `1200` bits. -/
def gradientSwirlSumsLiteral : ℕ :=
  packed_int_literal% 1200 1350 (include_str "Data/GradientColumnSums.json") "swirl"

/-- The stored radial sum of the column `j`, entry number `e` and weight `i ^ a`. -/
def gradientRadialStoredSum (j e a : ℕ) : ℤ :=
  signedSlot 1200 (15 * j + (3 * e + a)) gradientRadialSumsLiteral

/-- The stored swirl sum of the column `l`, entry number `e` and weight `i ^ a`. -/
def gradientSwirlStoredSum (l e a : ℕ) : ℤ :=
  signedSlot 1200 (9 * l + (3 * e + a)) gradientSwirlSumsLiteral

/-- The fifteen sums of the radial column `j` equal the stored ones. -/
def gradientRadialColumnCheck (j : ℕ) : Bool :=
  let x := gradientXiColumn j
  let y := gradientSigmaColumn j
  let z := gradientSigmaZColumn j
  let row := slot (1200 * 15) j gradientRadialSumsLiteral
  natAll 15 fun q ↦
    Nat.beq (Nat.add (radialColumnSum polarScale j x y z (q / 3) (q % 3)) (slotBias 1200))
      (slot 1200 q row)

/-- The nine sums of the swirl column `l` equal the stored ones. -/
def gradientSwirlColumnCheck (l : ℕ) : Bool :=
  let x := refinedSwirlSuffixColumn l
  let y := gradientOmegaColumn l
  let row := slot (1200 * 9) l gradientSwirlSumsLiteral
  natAll 9 fun q ↦
    Nat.beq (Nat.add (swirlColumnSum x y (q / 3) (q % 3)) (slotBias 1200)) (slot 1200 q row)

/-- A passing radial column check at `j ≤ 150` identifies each of the five entry sums with the
stored signed integer at weight exponent `a < 3`. The sum is exactly `∑ i < 1203, |cell e i| *
i^a`, before any real scale conversion. -/
theorem sum_eq_gradientRadialStoredSum {j : ℕ} (hj : j ≤ 150)
    (h : gradientRadialColumnCheck j = true) {e a : ℕ} (he : e < 5) (ha : a < 3) :
    ((∑ i ∈ range 1203, (radialCellValue e j i).natAbs * i ^ a : ℕ) : ℤ) =
      gradientRadialStoredSum j e a := by
  simp only [gradientRadialColumnCheck] at h
  have hq := Nat.eq_of_beq_eq_true (natAll_spec h (show 3 * e + a < 15 by omega))
  rw [show (3 * e + a) / 3 = e by omega, show (3 * e + a) % 3 = a by omega,
    radialColumnSum_eq hj e a, slot_slot_mul (by omega : 3 * e + a < 15), Nat.add_eq] at hq
  rw [gradientRadialStoredSum, signedSlot, ← hq]
  push_cast
  ring

/-- A passing swirl column check at `l < 150` identifies each of the three entry sums with the
stored signed integer at weight exponent `a < 3`. The sum is exactly `∑ i < 1203, |cell e i| *
i^a`, before any real scale conversion. -/
theorem sum_eq_gradientSwirlStoredSum {l : ℕ} (hl : l < 150)
    (h : gradientSwirlColumnCheck l = true) {e a : ℕ} (he : e < 3) (ha : a < 3) :
    ((∑ i ∈ range 1203, (swirlCellValue e l i).natAbs * i ^ a : ℕ) : ℤ) =
      gradientSwirlStoredSum l e a := by
  simp only [gradientSwirlColumnCheck] at h
  have hq := Nat.eq_of_beq_eq_true (natAll_spec h (show 3 * e + a < 9 by omega))
  rw [show (3 * e + a) / 3 = e by omega, show (3 * e + a) % 3 = a by omega,
    swirlColumnSum_eq hl e a, slot_slot_mul (by omega : 3 * e + a < 9), Nat.add_eq] at hq
  rw [gradientSwirlStoredSum, signedSlot, ← hq]
  push_cast
  ring

end NavierStokes.SpectralProfile
