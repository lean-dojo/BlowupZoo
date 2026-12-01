/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.FactorTables
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorNormSums

/-!
# The norms of the factor tables as sums over the data rows, for every number of modes

## Motivation

The chain from the row checks to the energy needs a bound of the `ℓ¹` norm of each of the 26 factor
tables, for the stored data rows and for arrays close to zero. Can the kernel compute such bounds
for `L` angular modes?

## The idea

The `ℓ¹` bound of each factor table (level 8's `l1Norm_*_le`, which hold for every `L`) is a sum
over the coefficients of `|a m l|` times a weight `w_β(m) w_θ(l)`: a power of `2m + 1`, and a power
of the angular frequency times the numerator of the angular norm over `2^(4L)` for the radial and
polar tables (`residualNormWeightβ`, `normWeightθ`, `normShift`). The numerators of the angular
norms enter as two functions `radNum` and `polNum` with the hypothesis that they are the norms;
`radialAngularNumeratorOf` and `polarAngularNumeratorOf` compute them from a table of central
binomial coefficients. For the stored data rows the bound is the natural-number sum `weightedAbsSum`
over `2^(120 + shift)` (`l1Norm_factorTable_le`), and for arrays within `η` of zero it is at most
`η` times the product of the weight sums over `2^shift` (`l1Norm_factorTable_delta_le`). Both are
computable, so a certificate states them as checked bounds.

## Main results

All for every `M` and `L` and all numerators `radNum`, `polNum` of the angular norms (scope: all).

* `radialAngularNumeratorOf`, `polarAngularNumeratorOf`, `radialAngularNorm_eq_of`,
  `polarAngularNorm_eq_of`: the angular norms as natural numbers.
* `normWeightθ`, `normShift`, `normNumerator`, `normDelta`: the sums.
* `l1Norm_factorTable_le`: the norm of every factor table of the data rows.
* `l1Norm_factorTable_delta_le`: the norm of the factor tables of small arrays.

## Relations

This is the general form of level 8's `radialAngularNumerator`, `polarAngularNumerator`,
`residualNormWeightθ`, `residualNormShift`, `residualNormNumerator`, `residualNormDelta`,
`l1Norm_residualFactorTable_le` and `l1Norm_residualFactorTable_delta_le`
(`Profile/ResidualNormWeights.lean`, `Profile/ResidualFactorNormSums.lean`), which are the case
`L = 150`. `residualNormWeightβ`, `residualNormRows`, `residualNormData` and `residualNormEta` are
level 8's and do not depend on `L`. The sums are `CAS.Numerics.sum_abs_mul_eq_weightedAbsSum`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

variable {M L : ℕ}

/-- The numerator of `radialAngularNorm L l` over `2^(4L)`, from a table `lit` of central
binomial coefficients in slots of `wb` bits. -/
def radialAngularNumeratorOf (wb lit L l : ℕ) : ℕ :=
  natSum (L + 1) fun j ↦ conversionNumeratorOf wb lit L l j

/-- The numerator of `polarAngularNorm L l` over `2^(4L)`, from a table `lit` of central
binomial coefficients in slots of `wb` bits. -/
def polarAngularNumeratorOf (wb lit L l : ℕ) : ℕ :=
  natSum (L + 1) fun j ↦ Nat.mul (Nat.mul 2 j) (conversionNumeratorOf wb lit L l j)

/-- If the table holds the central binomial coefficients below `nb > 2 L`, the radial angular
norm of the index `l < L` is its natural numerator over `2^(4L)`. -/
theorem radialAngularNorm_eq_of {wb lit nb L l : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L < nb) (hl : l < L) :
    radialAngularNorm L l = (radialAngularNumeratorOf wb lit L l : ℝ) / 2 ^ (4 * L) := by
  rw [radialAngularNorm, radialAngularNumeratorOf, natSum_eq_sum, Nat.cast_sum, sum_div,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ((conversionNumeratorOf wb lit L l j : ℕ) : ℝ) /
      2 ^ (4 * L)) (L + 1)]
  exact sum_congr rfl fun j _ ↦ by
    rw [conversionNumeratorOf_eq hcb (by have := j.isLt; omega)]

/-- If the table holds the central binomial coefficients below `nb > 2 L`, the polar angular
norm of the index `l < L` is its natural numerator over `2^(4L)`. -/
theorem polarAngularNorm_eq_of {wb lit nb L l : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L < nb) (hl : l < L) :
    polarAngularNorm L l = (polarAngularNumeratorOf wb lit L l : ℝ) / 2 ^ (4 * L) := by
  rw [polarAngularNorm, polarAngularNumeratorOf, natSum_eq_sum, Nat.cast_sum, sum_div,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ((Nat.mul (Nat.mul 2 j)
      (conversionNumeratorOf wb lit L l j) : ℕ) : ℝ) / 2 ^ (4 * L)) (L + 1)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [conversionNumeratorOf_eq hcb (by have := j.isLt; omega), Nat.mul_eq, Nat.mul_eq]
  generalize (2 : ℝ) ^ (4 * L) = D
  push_cast
  ring

/-- The weight in `l` of the norm of factor `t`, over `2 ^ normShift L t`, for the numerators
`radNum` and `polNum` of the radial and polar angular norms. -/
def normWeightθ (radNum polNum : ℕ → ℕ) (t l : ℕ) : ℕ :=
  match t with
  | 0 => radNum l
  | 1 => radNum l
  | 2 => radNum l
  | 3 => (2 * (l + 1)) * radNum l
  | 4 => radNum l
  | 5 => (2 * (l + 1)) * radNum l
  | 6 => (2 * (l + 1)) * (2 * (l + 1)) * radNum l
  | 7 => (2 * (l + 1)) * (2 * (l + 1)) * (2 * (l + 1)) * radNum l
  | 8 => polNum l
  | 9 => polNum l
  | 10 => polNum l
  | 11 => (2 * (l + 1)) * polNum l
  | 12 => (2 * (l + 1)) * polNum l
  | 13 => (2 * (l + 1)) * (2 * (l + 1)) * polNum l
  | 14 => (2 * (l + 1)) * (2 * (l + 1)) * (2 * (l + 1)) * polNum l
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

/-- The power of two under the weight in `l`: `4 L` for the radial and polar factors. -/
def normShift (L t : ℕ) : ℕ := if t < 15 then 4 * L else 0

/-- The numerator of the norm bound of factor `t` over `2 ^ (120 + normShift L t)`, for data
rows of `L` slots. -/
def normNumerator (L M : ℕ) (radNum polNum radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) : ℕ :=
  weightedAbsSum (residualNormRows M t) L 224 (residualNormData radRow polRow swRow prRow t)
    (residualNormWeightβ t) (normWeightθ radNum polNum t)

/-- `normNumerator` with the weights in `l` stored in an array and each data row read once, for
compiled code. -/
def normNumeratorFast (L M : ℕ) (radNum polNum radRow polRow swRow prRow : ℕ → ℕ) (t : ℕ) :
    ℕ :=
  let a := Array.ofFn (n := L) fun l ↦ normWeightθ radNum polNum t l
  let row := residualNormData radRow polRow swRow prRow t
  natSum (residualNormRows M t) fun m ↦
    let r := row m
    Nat.mul (residualNormWeightβ t m) (natSum L fun l ↦
      Nat.mul (slotAbs 224 l r) (if h : l < a.size then a[l] else normWeightθ radNum polNum t l))

/-- Compiled code evaluates `normNumerator` as `normNumeratorFast`; proofs and kernel checks are
unchanged. -/
@[csimp] theorem normNumerator_eq_normNumeratorFast :
    @normNumerator = @normNumeratorFast := by
  funext L M radNum polNum radRow polRow swRow prRow t
  unfold normNumeratorFast normNumerator weightedAbsSum
  simp only [Array.size_ofFn, Array.getElem_ofFn, dite_eq_ite, ite_self]

/-- The product of the weight sums of factor `t`, the numerator of the norm bound of its table
for arrays within `1` of zero, over `2 ^ normShift L t`. -/
def normDelta (L M : ℕ) (radNum polNum : ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.mul (natSum (residualNormRows M t) (residualNormWeightβ t))
    (natSum L (normWeightθ radNum polNum t))

/-- The norm of every factor table of the data rows is at most its weighted sum, for every `M`
and `L` and numerators `radNum`, `polNum` of the angular norms. -/
theorem l1Norm_factorTable_le {radNum polNum : ℕ → ℕ}
    (hrad : ∀ l < L, radialAngularNorm L l = (radNum l : ℝ) / 2 ^ (4 * L))
    (hpol : ∀ l < L, polarAngularNorm L l = (polNum l : ℝ) / 2 ^ (4 * L))
    {radRow polRow swRow prRow : ℕ → ℕ} {t : ℕ} (ht : t < 26) :
    (factorTable (dataArray L M radRow) (dataArray L (M + 1) polRow) (dataArray L M swRow)
        (dataArray L M prRow) t).2.2.l1Norm ≤
      (normNumerator L M radNum polNum radRow polRow swRow prRow t : ℝ) /
        2 ^ (120 + normShift L t) := by
  interval_cases t
  · refine (l1Norm_radial_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 0 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 0)
          (normWeightθ radNum polNum 0) from rfl,
      show normShift L 0 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 0 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 0 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_radial_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 1 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 1)
          (normWeightθ radNum polNum 1) from rfl,
      show normShift L 1 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 1 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 1 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
  · refine (l1Norm_dβ_dβ_radial_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 2 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 2)
          (normWeightθ radNum polNum 2) from rfl,
      show normShift L 2 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 2 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 2 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_radial_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 3 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 3)
          (normWeightθ radNum polNum 3) from rfl,
      show normShift L 3 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 3 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 3 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_divSinβ_radial_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 4 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 4)
          (normWeightθ radNum polNum 4) from rfl,
      show normShift L 4 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 4 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 4 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
  · refine (l1Norm_dθ_divSinβ_radial_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 5 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 5)
          (normWeightθ radNum polNum 5) from rfl,
      show normShift L 5 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 5 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 5 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_radialDθDivSinβθ_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 6 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 6)
          (normWeightθ radNum polNum 6) from rfl,
      show normShift L 6 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 6 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 6 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_radialDθDivSinβθ_le (dataArray L M radRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 7 =
        weightedAbsSum M L 224 radRow (residualNormWeightβ 7)
          (normWeightθ radNum polNum 7) from rfl,
      show normShift L 7 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum radRow
        (fun m l ↦ ((dataArray L M radRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 7 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 7 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_polar_le (dataArray L (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 8 =
        weightedAbsSum (M + 1) L 224 polRow (residualNormWeightβ 8)
          (normWeightθ radNum polNum 8) from rfl,
      show normShift L 8 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow
        (fun m l ↦ ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 8 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 8 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_polar_le (dataArray L (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 9 =
        weightedAbsSum (M + 1) L 224 polRow (residualNormWeightβ 9)
          (normWeightθ radNum polNum 9) from rfl,
      show normShift L 9 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow
        (fun m l ↦ ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 9 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 9 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
  · refine (l1Norm_dβ_dβ_polar_le (dataArray L (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 10 =
        weightedAbsSum (M + 1) L 224 polRow (residualNormWeightβ 10)
          (normWeightθ radNum polNum 10) from rfl,
      show normShift L 10 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow
        (fun m l ↦ ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 10 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 10 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_polar_le (dataArray L (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 11 =
        weightedAbsSum (M + 1) L 224 polRow (residualNormWeightβ 11)
          (normWeightθ radNum polNum 11) from rfl,
      show normShift L 11 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow
        (fun m l ↦ ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 11 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 11 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_polarDivSinβθ_le (dataArray L (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 12 =
        weightedAbsSum (M + 1) L 224 polRow (residualNormWeightβ 12)
          (normWeightθ radNum polNum 12) from rfl,
      show normShift L 12 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow
        (fun m l ↦ ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 12 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 12 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_polarDivSinβθ_le (dataArray L (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 13 =
        weightedAbsSum (M + 1) L 224 polRow (residualNormWeightβ 13)
          (normWeightθ radNum polNum 13) from rfl,
      show normShift L 13 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow
        (fun m l ↦ ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 13 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 13 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_dθ_polarDivSinβθ_le (dataArray L (M + 1) polRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 14 =
        weightedAbsSum (M + 1) L 224 polRow (residualNormWeightβ 14)
          (normWeightθ radNum polNum 14) from rfl,
      show normShift L 14 = 4 * L from rfl,
      ← sum_abs_mul_eq_weightedAbsSum polRow
        (fun m l ↦ ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 14 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 14 l : ℝ) / 2 ^ (4 * L))
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_swirl_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 15 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 15)
          (normWeightθ radNum polNum 15) from rfl,
      show normShift L 15 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 15 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 15 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_swirl_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 16 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 16)
          (normWeightθ radNum polNum 16) from rfl,
      show normShift L 16 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 16 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 16 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_dβ_swirl_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 17 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 17)
          (normWeightθ radNum polNum 17) from rfl,
      show normShift L 17 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 17 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 17 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_swirl_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 18 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 18)
          (normWeightθ radNum polNum 18) from rfl,
      show normShift L 18 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 18 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 18 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_swirlDivSinθ_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 19 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 19)
          (normWeightθ radNum polNum 19) from rfl,
      show normShift L 19 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 19 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 19 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_swirlDivSinβθ_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 20 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 20)
          (normWeightθ radNum polNum 20) from rfl,
      show normShift L 20 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 20 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 20 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_swirlDivSinβθ_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 21 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 21)
          (normWeightθ radNum polNum 21) from rfl,
      show normShift L 21 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 21 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 21 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_dθ_swirlDivSinβθ_le (dataArray L M swRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 22 =
        weightedAbsSum M L 224 swRow (residualNormWeightβ 22)
          (normWeightθ radNum polNum 22) from rfl,
      show normShift L 22 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum swRow
        (fun m l ↦ ((dataArray L M swRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 22 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 22 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_pressure_le (dataArray L M prRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 23 =
        weightedAbsSum M L 224 prRow (residualNormWeightβ 23)
          (normWeightθ radNum polNum 23) from rfl,
      show normShift L 23 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum prRow
        (fun m l ↦ ((dataArray L M prRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 23 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 23 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dβ_pressure_le (dataArray L M prRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 24 =
        weightedAbsSum M L 224 prRow (residualNormWeightβ 24)
          (normWeightθ radNum polNum 24) from rfl,
      show normShift L 24 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum prRow
        (fun m l ↦ ((dataArray L M prRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 24 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 24 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · refine (l1Norm_dθ_pressure_le (dataArray L M prRow)).trans (le_of_eq ?_)
    rw [show normNumerator L M radNum polNum radRow polRow swRow prRow 25 =
        weightedAbsSum M L 224 prRow (residualNormWeightβ 25)
          (normWeightθ radNum polNum 25) from rfl,
      show normShift L 25 = 0 from rfl,
      ← sum_abs_mul_eq_weightedAbsSum prRow
        (fun m l ↦ ((dataArray L M prRow m l : ℚ) : ℝ))
        (fun m l ↦ cast_dataArray m l) _ _ (fun m ↦ (residualNormWeightβ 25 m : ℝ))
        (fun l ↦ (normWeightθ radNum polNum 25 l : ℝ) / 2 ^ 0)
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring

/-- The norm of the factor tables of arrays within `ηR`, `ηP`, `ηS` and `ηA` of zero, for every
`M` and `L` and numerators `radNum`, `polNum` of the angular norms. -/
theorem l1Norm_factorTable_delta_le {radNum polNum : ℕ → ℕ}
    (hrad : ∀ l < L, radialAngularNorm L l = (radNum l : ℝ) / 2 ^ (4 * L))
    (hpol : ∀ l < L, polarAngularNorm L l = (polNum l : ℝ) / 2 ^ (4 * L))
    {ΔR ΔS ΔA : Fin M → Fin L → ℚ} {ΔP : Fin (M + 1) → Fin L → ℚ} {ηR ηP ηS ηA : ℝ}
    (hR : ∀ m l, |(ΔR m l : ℝ)| ≤ ηR) (hP : ∀ m l, |(ΔP m l : ℝ)| ≤ ηP)
    (hS : ∀ m l, |(ΔS m l : ℝ)| ≤ ηS) (hA : ∀ m l, |(ΔA m l : ℝ)| ≤ ηA) {t : ℕ}
    (ht : t < 26) :
    (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤
      residualNormEta ηR ηP ηS ηA t * (normDelta L M radNum polNum t : ℝ) /
        2 ^ normShift L t := by
  have key : ∀ {M' : ℕ} (Δ : Fin M' → Fin L → ℚ) (η : ℝ), (∀ m l, |(Δ m l : ℝ)| ≤ η) →
      ∀ (W : Fin M' → Fin L → ℝ) (wβ wθ : ℕ → ℕ) (d : ℕ),
      (∀ m l, W m l = (wβ m : ℝ) * ((wθ l : ℝ) / 2 ^ d)) →
      ∑ m : Fin M', ∑ l : Fin L, |(Δ m l : ℝ)| * W m l ≤
        η * (Nat.mul (natSum M' wβ) (natSum L wθ) : ℝ) / 2 ^ d := by
    intro M' Δ η hη W wβ wθ d hW
    calc ∑ m : Fin M', ∑ l : Fin L, |(Δ m l : ℝ)| * W m l
        ≤ ∑ m : Fin M', ∑ l : Fin L, η * W m l := by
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
      show normShift L 0 = 4 * L from rfl]
    refine (l1Norm_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 0)
      (normWeightθ radNum polNum 0) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 1 = ηR by simp [residualNormEta],
      show normShift L 1 = 4 * L from rfl]
    refine (l1Norm_dβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 1)
      (normWeightθ radNum polNum 1) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
  · rw [show residualNormEta ηR ηP ηS ηA 2 = ηR by simp [residualNormEta],
      show normShift L 2 = 4 * L from rfl]
    refine (l1Norm_dβ_dβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 2)
      (normWeightθ radNum polNum 2) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 3 = ηR by simp [residualNormEta],
      show normShift L 3 = 4 * L from rfl]
    refine (l1Norm_dθ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 3)
      (normWeightθ radNum polNum 3) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 4 = ηR by simp [residualNormEta],
      show normShift L 4 = 4 * L from rfl]
    refine (l1Norm_divSinβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 4)
      (normWeightθ radNum polNum 4) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
  · rw [show residualNormEta ηR ηP ηS ηA 5 = ηR by simp [residualNormEta],
      show normShift L 5 = 4 * L from rfl]
    refine (l1Norm_dθ_divSinβ_radial_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 5)
      (normWeightθ radNum polNum 5) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 6 = ηR by simp [residualNormEta],
      show normShift L 6 = 4 * L from rfl]
    refine (l1Norm_radialDθDivSinβθ_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 6)
      (normWeightθ radNum polNum 6) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 7 = ηR by simp [residualNormEta],
      show normShift L 7 = 4 * L from rfl]
    refine (l1Norm_dθ_radialDθDivSinβθ_le ΔR).trans (key _ _ hR _ (residualNormWeightβ 7)
      (normWeightθ radNum polNum 7) (4 * L) fun m l ↦ ?_)
    rw [hrad l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 8 = ηP by simp [residualNormEta],
      show normShift L 8 = 4 * L from rfl]
    refine (l1Norm_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 8)
      (normWeightθ radNum polNum 8) (4 * L) fun m l ↦ ?_)
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 9 = ηP by simp [residualNormEta],
      show normShift L 9 = 4 * L from rfl]
    refine (l1Norm_dβ_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 9)
      (normWeightθ radNum polNum 9) (4 * L) fun m l ↦ ?_)
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
  · rw [show residualNormEta ηR ηP ηS ηA 10 = ηP by simp [residualNormEta],
      show normShift L 10 = 4 * L from rfl]
    refine (l1Norm_dβ_dβ_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 10)
      (normWeightθ radNum polNum 10) (4 * L) fun m l ↦ ?_)
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 11 = ηP by simp [residualNormEta],
      show normShift L 11 = 4 * L from rfl]
    refine (l1Norm_dθ_polar_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 11)
      (normWeightθ radNum polNum 11) (4 * L) fun m l ↦ ?_)
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 12 = ηP by simp [residualNormEta],
      show normShift L 12 = 4 * L from rfl]
    refine (l1Norm_polarDivSinβθ_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 12)
      (normWeightθ radNum polNum 12) (4 * L) fun m l ↦ ?_)
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 13 = ηP by simp [residualNormEta],
      show normShift L 13 = 4 * L from rfl]
    refine (l1Norm_dθ_polarDivSinβθ_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 13)
      (normWeightθ radNum polNum 13) (4 * L) fun m l ↦ ?_)
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 14 = ηP by simp [residualNormEta],
      show normShift L 14 = 4 * L from rfl]
    refine (l1Norm_dθ_dθ_polarDivSinβθ_le ΔP).trans (key _ _ hP _ (residualNormWeightβ 14)
      (normWeightθ radNum polNum 14) (4 * L) fun m l ↦ ?_)
    rw [hpol l l.isLt]
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 15 = ηS by simp [residualNormEta],
      show normShift L 15 = 0 from rfl]
    refine (l1Norm_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 15)
      (normWeightθ radNum polNum 15) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 16 = ηS by simp [residualNormEta],
      show normShift L 16 = 0 from rfl]
    refine (l1Norm_dβ_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 16)
      (normWeightθ radNum polNum 16) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 17 = ηS by simp [residualNormEta],
      show normShift L 17 = 0 from rfl]
    refine (l1Norm_dβ_dβ_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 17)
      (normWeightθ radNum polNum 17) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 18 = ηS by simp [residualNormEta],
      show normShift L 18 = 0 from rfl]
    refine (l1Norm_dθ_swirl_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 18)
      (normWeightθ radNum polNum 18) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 19 = ηS by simp [residualNormEta],
      show normShift L 19 = 0 from rfl]
    refine (l1Norm_swirlDivSinθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 19)
      (normWeightθ radNum polNum 19) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 20 = ηS by simp [residualNormEta],
      show normShift L 20 = 0 from rfl]
    refine (l1Norm_swirlDivSinβθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 20)
      (normWeightθ radNum polNum 20) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 21 = ηS by simp [residualNormEta],
      show normShift L 21 = 0 from rfl]
    refine (l1Norm_dθ_swirlDivSinβθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 21)
      (normWeightθ radNum polNum 21) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 22 = ηS by simp [residualNormEta],
      show normShift L 22 = 0 from rfl]
    refine (l1Norm_dθ_dθ_swirlDivSinβθ_le ΔS).trans (key _ _ hS _ (residualNormWeightβ 22)
      (normWeightθ radNum polNum 22) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 23 = ηA by simp [residualNormEta],
      show normShift L 23 = 0 from rfl]
    refine (l1Norm_pressure_le ΔA).trans (key _ _ hA _ (residualNormWeightβ 23)
      (normWeightθ radNum polNum 23) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 24 = ηA by simp [residualNormEta],
      show normShift L 24 = 0 from rfl]
    refine (l1Norm_dβ_pressure_le ΔA).trans (key _ _ hA _ (residualNormWeightβ 24)
      (normWeightθ radNum polNum 24) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring
  · rw [show residualNormEta ηR ηP ηS ηA 25 = ηA by simp [residualNormEta],
      show normShift L 25 = 0 from rfl]
    refine (l1Norm_dθ_pressure_le ΔA).trans (key _ _ hA _ (residualNormWeightβ 25)
      (normWeightθ radNum polNum 25) 0 fun m l ↦ ?_)
    simp only [residualNormWeightβ, normWeightθ]
    push_cast
    ring

end NavierStokes.Nonuniqueness.Exact.Residual
