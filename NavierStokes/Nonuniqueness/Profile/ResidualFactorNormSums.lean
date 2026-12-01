/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualFactorTables
public import NavierStokes.Nonuniqueness.Profile.ResidualNormWeights

/-!
# The norms of the factor tables as sums over the data rows

The `ℓ¹` bound of each factor table (`ResidualFactorNorms`) is a sum over the coefficients of
`|a m l|` times a weight `w_β(m) w_θ(l)`: a power of `2m + 1` and a power of the angular
frequency times the numerator of the angular norm over `2 ^ 600` for the radial and polar
tables (`residualNormWeightβ`, `residualNormWeightθ`, `residualNormShift`). For the stored data
rows this is the natural-number sum `weightedAbsSum` over `2 ^ (120 + shift)`
(`l1Norm_residualFactorTable_le`), and for arrays within `η` of zero it is at most `η` times
the product of the weight sums over `2 ^ shift` (`l1Norm_residualFactorTable_delta_le`). Both are
computable, so a certificate states them as checked bounds.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

variable {M : ℕ}

/-- The weight in `m` of the norm of factor `t`. -/
def residualNormWeightβ (t m : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 2 * m + 1
  | 2 => (2 * m + 1) * (2 * m + 1)
  | 3 => 1
  | 4 => 2 * m + 1
  | 5 => 2 * m + 1
  | 6 => 2 * m + 1
  | 7 => 2 * m + 1
  | 8 => 1
  | 9 => 2 * m + 1
  | 10 => (2 * m + 1) * (2 * m + 1)
  | 11 => 1
  | 12 => 2 * m + 1
  | 13 => 2 * m + 1
  | 14 => 2 * m + 1
  | 15 => 1
  | 16 => 2 * m + 1
  | 17 => (2 * m + 1) * (2 * m + 1)
  | 18 => 1
  | 19 => 1
  | 20 => 2 * m + 1
  | 21 => 2 * m + 1
  | 22 => 2 * m + 1
  | 23 => 1
  | 24 => 2 * m + 1
  | 25 => 1
  | _ => 0

/-- The weight in `l` of the norm of factor `t`, over `2 ^ residualNormShift t`. -/
def residualNormWeightθ (t l : ℕ) : ℕ :=
  match t with
  | 0 => radialAngularNumerator l
  | 1 => radialAngularNumerator l
  | 2 => radialAngularNumerator l
  | 3 => (2 * (l + 1)) * radialAngularNumerator l
  | 4 => radialAngularNumerator l
  | 5 => (2 * (l + 1)) * radialAngularNumerator l
  | 6 => (2 * (l + 1)) * (2 * (l + 1)) * radialAngularNumerator l
  | 7 => (2 * (l + 1)) * (2 * (l + 1)) * (2 * (l + 1)) * radialAngularNumerator l
  | 8 => polarAngularNumerator l
  | 9 => polarAngularNumerator l
  | 10 => polarAngularNumerator l
  | 11 => (2 * (l + 1)) * polarAngularNumerator l
  | 12 => (2 * (l + 1)) * polarAngularNumerator l
  | 13 => (2 * (l + 1)) * (2 * (l + 1)) * polarAngularNumerator l
  | 14 => (2 * (l + 1)) * (2 * (l + 1)) * (2 * (l + 1)) * polarAngularNumerator l
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => (2 * l + 1)
  | 19 => (2 * l + 1)
  | 20 => (2 * l + 1)
  | 21 => (2 * l + 1) * (2 * l + 1)
  | 22 => (2 * l + 1) * (2 * l + 1) * (2 * l + 1)
  | 23 => 1
  | 24 => 1
  | 25 => (2 * l)
  | _ => 0

/-- The power of two under the weight in `l`: `600` for the radial and polar factors. -/
def residualNormShift (t : ℕ) : ℕ := if t < 15 then 600 else 0

/-- The number of data rows of factor `t`. -/
def residualNormRows (M t : ℕ) : ℕ := if 8 ≤ t ∧ t < 15 then M + 1 else M

/-- The data rows of factor `t`. -/
def residualNormData (radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) : ℕ → ℕ :=
  if t < 8 then radRow else if t < 15 then polRow else if t < 23 then swRow else prRow

/-- The numerator of the norm bound of factor `t` over `2 ^ (120 + residualNormShift t)`. -/
def residualNormNumerator (M : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) : ℕ :=
  weightedAbsSum (residualNormRows M t) 150 224 (residualNormData radRow polRow swRow prRow t)
    (residualNormWeightβ t) (residualNormWeightθ t)

/-- `residualNormNumerator` with the weights in `l` stored in an array and each data row read
once, for compiled code. -/
def residualNormNumeratorFast (M : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) : ℕ :=
  let a := Array.ofFn (n := 150) fun l ↦ residualNormWeightθ t l
  let row := residualNormData radRow polRow swRow prRow t
  natSum (residualNormRows M t) fun m ↦
    let r := row m
    Nat.mul (residualNormWeightβ t m) (natSum 150 fun l ↦
      Nat.mul (slotAbs 224 l r) (if h : l < a.size then a[l] else residualNormWeightθ t l))

/-- Compiled code evaluates `residualNormNumerator` as `residualNormNumeratorFast`; proofs and
kernel checks are unchanged. -/
@[csimp] theorem residualNormNumerator_eq_residualNormNumeratorFast :
    @residualNormNumerator = @residualNormNumeratorFast := by
  funext M radRow polRow swRow prRow t
  unfold residualNormNumeratorFast residualNormNumerator weightedAbsSum
  simp only [Array.size_ofFn, Array.getElem_ofFn, dite_eq_ite, ite_self]

/-- The product of the weight sums of factor `t`, the numerator of the norm bound of its table
for arrays within `1` of zero, over `2 ^ residualNormShift t`. -/
def residualNormDelta (M t : ℕ) : ℕ :=
  Nat.mul (natSum (residualNormRows M t) (residualNormWeightβ t))
    (natSum 150 (residualNormWeightθ t))

/-- The bound of the changes of the component of factor `t`. -/
noncomputable def residualNormEta (ηR ηP ηS ηA : ℝ) (t : ℕ) : ℝ :=
  if t < 8 then ηR else if t < 15 then ηP else if t < 23 then ηS else ηA

set_option exponentiation.threshold 1024 in
/-- The norm of every factor table of the data rows is at most its weighted sum. -/
theorem l1Norm_residualFactorTable_le {radRow polRow swRow prRow : ℕ → ℕ} {t : ℕ} (ht : t < 26) :
    (residualFactorTable (rowArray M radRow) (rowArray (M + 1) polRow) (rowArray M swRow)
        (rowArray M prRow) t).2.2.l1Norm ≤
      (residualNormNumerator M radRow polRow swRow prRow t : ℝ) /
        2 ^ (120 + residualNormShift t) := by
  interval_cases t
  · refine (l1Norm_radial_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 0 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 0)
          (residualNormWeightθ 0) from rfl,
      show residualNormShift 0 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 0 m : ℝ))
        (fun l ↦ (residualNormWeightθ 0 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_radial_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 1 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 1)
          (residualNormWeightθ 1) from rfl,
      show residualNormShift 1 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 1 m : ℝ))
        (fun l ↦ (residualNormWeightθ 1 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
  · refine (l1Norm_dβ_dβ_radial_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 2 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 2)
          (residualNormWeightθ 2) from rfl,
      show residualNormShift 2 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 2 m : ℝ))
        (fun l ↦ (residualNormWeightθ 2 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_radial_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 3 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 3)
          (residualNormWeightθ 3) from rfl,
      show residualNormShift 3 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 3 m : ℝ))
        (fun l ↦ (residualNormWeightθ 3 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_divSinβ_radial_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 4 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 4)
          (residualNormWeightθ 4) from rfl,
      show residualNormShift 4 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 4 m : ℝ))
        (fun l ↦ (residualNormWeightθ 4 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
  · refine (l1Norm_dθ_divSinβ_radial_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 5 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 5)
          (residualNormWeightθ 5) from rfl,
      show residualNormShift 5 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 5 m : ℝ))
        (fun l ↦ (residualNormWeightθ 5 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_radialDθDivSinβθ_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 6 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 6)
          (residualNormWeightθ 6) from rfl,
      show residualNormShift 6 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 6 m : ℝ))
        (fun l ↦ (residualNormWeightθ 6 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_radialDθDivSinβθ_le (rowArray M radRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 7 =
        weightedAbsSum M 150 224 radRow (residualNormWeightβ 7)
          (residualNormWeightθ 7) from rfl,
      show residualNormShift 7 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow (fun m l ↦ ((rowArray M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 7 m : ℝ))
        (fun l ↦ (residualNormWeightθ 7 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_polar_le (rowArray (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 8 =
        weightedAbsSum (M + 1) 150 224 polRow (residualNormWeightβ 8)
          (residualNormWeightθ 8) from rfl,
      show residualNormShift 8 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow (fun m l ↦ ((rowArray (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 8 m : ℝ))
        (fun l ↦ (residualNormWeightθ 8 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_polar_le (rowArray (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 9 =
        weightedAbsSum (M + 1) 150 224 polRow (residualNormWeightβ 9)
          (residualNormWeightθ 9) from rfl,
      show residualNormShift 9 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow (fun m l ↦ ((rowArray (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 9 m : ℝ))
        (fun l ↦ (residualNormWeightθ 9 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
  · refine (l1Norm_dβ_dβ_polar_le (rowArray (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 10 =
        weightedAbsSum (M + 1) 150 224 polRow (residualNormWeightβ 10)
          (residualNormWeightθ 10) from rfl,
      show residualNormShift 10 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow (fun m l ↦ ((rowArray (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 10 m : ℝ))
        (fun l ↦ (residualNormWeightθ 10 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_polar_le (rowArray (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 11 =
        weightedAbsSum (M + 1) 150 224 polRow (residualNormWeightβ 11)
          (residualNormWeightθ 11) from rfl,
      show residualNormShift 11 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow (fun m l ↦ ((rowArray (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 11 m : ℝ))
        (fun l ↦ (residualNormWeightθ 11 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_polarDivSinβθ_le (rowArray (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 12 =
        weightedAbsSum (M + 1) 150 224 polRow (residualNormWeightβ 12)
          (residualNormWeightθ 12) from rfl,
      show residualNormShift 12 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow (fun m l ↦ ((rowArray (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 12 m : ℝ))
        (fun l ↦ (residualNormWeightθ 12 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_polarDivSinβθ_le (rowArray (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 13 =
        weightedAbsSum (M + 1) 150 224 polRow (residualNormWeightβ 13)
          (residualNormWeightθ 13) from rfl,
      show residualNormShift 13 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow (fun m l ↦ ((rowArray (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 13 m : ℝ))
        (fun l ↦ (residualNormWeightθ 13 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_dθ_polarDivSinβθ_le (rowArray (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 14 =
        weightedAbsSum (M + 1) 150 224 polRow (residualNormWeightβ 14)
          (residualNormWeightθ 14) from rfl,
      show residualNormShift 14 = 600 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow (fun m l ↦ ((rowArray (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 14 m : ℝ))
        (fun l ↦ (residualNormWeightθ 14 l : ℝ) / 2 ^ 600) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_swirl_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 15 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 15)
          (residualNormWeightθ 15) from rfl,
      show residualNormShift 15 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 15 m : ℝ))
        (fun l ↦ (residualNormWeightθ 15 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_swirl_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 16 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 16)
          (residualNormWeightθ 16) from rfl,
      show residualNormShift 16 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 16 m : ℝ))
        (fun l ↦ (residualNormWeightθ 16 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_dβ_swirl_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 17 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 17)
          (residualNormWeightθ 17) from rfl,
      show residualNormShift 17 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 17 m : ℝ))
        (fun l ↦ (residualNormWeightθ 17 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_swirl_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 18 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 18)
          (residualNormWeightθ 18) from rfl,
      show residualNormShift 18 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 18 m : ℝ))
        (fun l ↦ (residualNormWeightθ 18 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_swirlDivSinθ_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 19 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 19)
          (residualNormWeightθ 19) from rfl,
      show residualNormShift 19 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 19 m : ℝ))
        (fun l ↦ (residualNormWeightθ 19 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_swirlDivSinβθ_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 20 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 20)
          (residualNormWeightθ 20) from rfl,
      show residualNormShift 20 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 20 m : ℝ))
        (fun l ↦ (residualNormWeightθ 20 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_swirlDivSinβθ_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 21 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 21)
          (residualNormWeightθ 21) from rfl,
      show residualNormShift 21 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 21 m : ℝ))
        (fun l ↦ (residualNormWeightθ 21 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_dθ_swirlDivSinβθ_le (rowArray M swRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 22 =
        weightedAbsSum M 150 224 swRow (residualNormWeightβ 22)
          (residualNormWeightθ 22) from rfl,
      show residualNormShift 22 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow (fun m l ↦ ((rowArray M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 22 m : ℝ))
        (fun l ↦ (residualNormWeightθ 22 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_pressure_le (rowArray M prRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 23 =
        weightedAbsSum M 150 224 prRow (residualNormWeightβ 23)
          (residualNormWeightθ 23) from rfl,
      show residualNormShift 23 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum prRow (fun m l ↦ ((rowArray M prRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 23 m : ℝ))
        (fun l ↦ (residualNormWeightθ 23 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_pressure_le (rowArray M prRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 24 =
        weightedAbsSum M 150 224 prRow (residualNormWeightβ 24)
          (residualNormWeightθ 24) from rfl,
      show residualNormShift 24 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum prRow (fun m l ↦ ((rowArray M prRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 24 m : ℝ))
        (fun l ↦ (residualNormWeightθ 24 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_pressure_le (rowArray M prRow)).trans (le_of_eq ?_)
    rw [show residualNormNumerator M radRow polRow swRow prRow 25 =
        weightedAbsSum M 150 224 prRow (residualNormWeightβ 25)
          (residualNormWeightθ 25) from rfl,
      show residualNormShift 25 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum prRow (fun m l ↦ ((rowArray M prRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_rowArray m l) _ _ (fun m ↦ (residualNormWeightβ 25 m : ℝ))
        (fun l ↦ (residualNormWeightθ 25 l : ℝ) / 2 ^ 0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring

set_option exponentiation.threshold 1024 in
/-- The norm of the factor tables of arrays within `ηR`, `ηP`, `ηS` and `ηA` of zero. -/
theorem l1Norm_residualFactorTable_delta_le {ΔR ΔS ΔA : Fin M → Fin 150 → ℚ}
    {ΔP : Fin (M + 1) → Fin 150 → ℚ} {ηR ηP ηS ηA : ℝ} (hR : ∀ m l, |(ΔR m l : ℝ)| ≤ ηR)
    (hP : ∀ m l, |(ΔP m l : ℝ)| ≤ ηP) (hS : ∀ m l, |(ΔS m l : ℝ)| ≤ ηS)
    (hA : ∀ m l, |(ΔA m l : ℝ)| ≤ ηA) {t : ℕ} (ht : t < 26) :
    (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤
      residualNormEta ηR ηP ηS ηA t * (residualNormDelta M t : ℝ) / 2 ^ residualNormShift t := by
  have key : ∀ {M' : ℕ} (Δ : Fin M' → Fin 150 → ℚ) (η : ℝ), (∀ m l, |(Δ m l : ℝ)| ≤ η) →
      ∀ (W : Fin M' → Fin 150 → ℝ) (wβ wθ : ℕ → ℕ) (d : ℕ),
      (∀ m l, W m l = (wβ m : ℝ) * ((wθ l : ℝ) / 2 ^ d)) →
      ∑ m : Fin M', ∑ l : Fin 150, |(Δ m l : ℝ)| * W m l ≤
        η * (Nat.mul (natSum M' wβ) (natSum 150 wθ) : ℝ) / 2 ^ d := by
    intro M' Δ η hη W wβ wθ d hW
    calc ∑ m : Fin M', ∑ l : Fin 150, |(Δ m l : ℝ)| * W m l
        ≤ ∑ m : Fin M', ∑ l : Fin 150, η * W m l := by
          refine sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_
          have hw : 0 ≤ W m l := by rw [hW]; positivity
          exact mul_le_mul_of_nonneg_right (hη m l) hw
      _ = _ := by
          rw [Nat.mul_eq, Nat.cast_mul, natSum_eq_sum, natSum_eq_sum, Nat.cast_sum, Nat.cast_sum,
            sum_mul_sum, ← Fin.sum_univ_eq_sum_range, mul_sum, sum_div]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [← Fin.sum_univ_eq_sum_range, mul_sum, sum_div]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [hW]
          field_simp
  interval_cases t
  · rw [show residualNormEta ηR ηP ηS ηA 0 = ηR by simp [residualNormEta],
      show residualNormShift 0 = 600 from rfl]
    refine (l1Norm_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 0)
      (residualNormWeightθ 0) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 1 = ηR by simp [residualNormEta],
      show residualNormShift 1 = 600 from rfl]
    refine (l1Norm_dβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 1)
      (residualNormWeightθ 1) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
  · rw [show residualNormEta ηR ηP ηS ηA 2 = ηR by simp [residualNormEta],
      show residualNormShift 2 = 600 from rfl]
    refine (l1Norm_dβ_dβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 2)
      (residualNormWeightθ 2) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 3 = ηR by simp [residualNormEta],
      show residualNormShift 3 = 600 from rfl]
    refine (l1Norm_dθ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 3)
      (residualNormWeightθ 3) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 4 = ηR by simp [residualNormEta],
      show residualNormShift 4 = 600 from rfl]
    refine (l1Norm_divSinβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 4)
      (residualNormWeightθ 4) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
  · rw [show residualNormEta ηR ηP ηS ηA 5 = ηR by simp [residualNormEta],
      show residualNormShift 5 = 600 from rfl]
    refine (l1Norm_dθ_divSinβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 5)
      (residualNormWeightθ 5) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 6 = ηR by simp [residualNormEta],
      show residualNormShift 6 = 600 from rfl]
    refine (l1Norm_radialDθDivSinβθ_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 6)
      (residualNormWeightθ 6) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 7 = ηR by simp [residualNormEta],
      show residualNormShift 7 = 600 from rfl]
    refine (l1Norm_dθ_radialDθDivSinβθ_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 7)
      (residualNormWeightθ 7) 600 fun m l ↦ ?_)
    rw [radialAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 8 = ηP by simp [residualNormEta],
      show residualNormShift 8 = 600 from rfl]
    refine (l1Norm_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 8)
      (residualNormWeightθ 8) 600 fun m l ↦ ?_)
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 9 = ηP by simp [residualNormEta],
      show residualNormShift 9 = 600 from rfl]
    refine (l1Norm_dβ_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 9)
      (residualNormWeightθ 9) 600 fun m l ↦ ?_)
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
  · rw [show residualNormEta ηR ηP ηS ηA 10 = ηP by simp [residualNormEta],
      show residualNormShift 10 = 600 from rfl]
    refine (l1Norm_dβ_dβ_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 10)
      (residualNormWeightθ 10) 600 fun m l ↦ ?_)
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 11 = ηP by simp [residualNormEta],
      show residualNormShift 11 = 600 from rfl]
    refine (l1Norm_dθ_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 11)
      (residualNormWeightθ 11) 600 fun m l ↦ ?_)
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 12 = ηP by simp [residualNormEta],
      show residualNormShift 12 = 600 from rfl]
    refine (l1Norm_polarDivSinβθ_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 12)
      (residualNormWeightθ 12) 600 fun m l ↦ ?_)
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 13 = ηP by simp [residualNormEta],
      show residualNormShift 13 = 600 from rfl]
    refine (l1Norm_dθ_polarDivSinβθ_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 13)
      (residualNormWeightθ 13) 600 fun m l ↦ ?_)
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 14 = ηP by simp [residualNormEta],
      show residualNormShift 14 = 600 from rfl]
    refine (l1Norm_dθ_dθ_polarDivSinβθ_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 14)
      (residualNormWeightθ 14) 600 fun m l ↦ ?_)
    rw [polarAngularNorm_eq l.isLt]
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 15 = ηS by simp [residualNormEta],
      show residualNormShift 15 = 0 from rfl]
    refine (l1Norm_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 15)
      (residualNormWeightθ 15) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 16 = ηS by simp [residualNormEta],
      show residualNormShift 16 = 0 from rfl]
    refine (l1Norm_dβ_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 16)
      (residualNormWeightθ 16) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 17 = ηS by simp [residualNormEta],
      show residualNormShift 17 = 0 from rfl]
    refine (l1Norm_dβ_dβ_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 17)
      (residualNormWeightθ 17) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 18 = ηS by simp [residualNormEta],
      show residualNormShift 18 = 0 from rfl]
    refine (l1Norm_dθ_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 18)
      (residualNormWeightθ 18) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 19 = ηS by simp [residualNormEta],
      show residualNormShift 19 = 0 from rfl]
    refine (l1Norm_swirlDivSinθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 19)
      (residualNormWeightθ 19) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 20 = ηS by simp [residualNormEta],
      show residualNormShift 20 = 0 from rfl]
    refine (l1Norm_swirlDivSinβθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 20)
      (residualNormWeightθ 20) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 21 = ηS by simp [residualNormEta],
      show residualNormShift 21 = 0 from rfl]
    refine (l1Norm_dθ_swirlDivSinβθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 21)
      (residualNormWeightθ 21) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 22 = ηS by simp [residualNormEta],
      show residualNormShift 22 = 0 from rfl]
    refine (l1Norm_dθ_dθ_swirlDivSinβθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 22)
      (residualNormWeightθ 22) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 23 = ηA by simp [residualNormEta],
      show residualNormShift 23 = 0 from rfl]
    refine (l1Norm_pressure_le ΔA).trans (key _ _ hA _ (residualNormWeightβ 23)
      (residualNormWeightθ 23) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 24 = ηA by simp [residualNormEta],
      show residualNormShift 24 = 0 from rfl]
    refine (l1Norm_dβ_pressure_le ΔA).trans (key _ _ hA _ (residualNormWeightβ 24)
      (residualNormWeightθ 24) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 25 = ηA by simp [residualNormEta],
      show residualNormShift 25 = 0 from rfl]
    refine (l1Norm_dθ_pressure_le ΔA).trans (key _ _ hA _ (residualNormWeightβ 25)
      (residualNormWeightθ 25) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, residualNormWeightθ]
    push_cast
    ring

end NavierStokes.SpectralProfile
