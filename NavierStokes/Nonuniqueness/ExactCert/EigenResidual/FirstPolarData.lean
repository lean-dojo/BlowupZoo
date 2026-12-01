/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstPolarRound
public import NavierStokes.Nonuniqueness.Profile.PolarStencil

/-!
# The polar coefficients of column 0 of a stored odd field against the rounded polar rows

## Motivation

`EigenResidual.FirstScalars` asks, for the five polar numbers of column 0, that the overwritten
polar coefficients of the stored odd field are within `ε_d` of the numbers of the polar rows.
The polar rows are not data: they are the rounded stencil of the radial rows. Which `ε_d` do
the polar rows have, given the one of the radial rows?

## The idea

At the first spherical column the divergence stencil of the odd layout has the coefficients of
the stencil of the profile, so level 8's row form applies: the overwritten polar coefficient
`m` is `((m+1) c_(m+1) - 3 c_m - m c_(m-1)) / 4`, with `c` the radial coefficients of column 0
and zero outside the modes. The stencil of the numbers of the radial rows differs from it by at
most `(2m + 4) / 4` times the distance of the radial coefficients from the radial rows, and the
rounded polar row is within `2^-121` of that stencil (`EigenResidual.FirstPolarRound`).

## Main results

All for every stored odd field `B` with `L > 0` (scope: all).

* `divergenceCoefficients_zero`: at `l = 0` the divergence coefficients of the odd layout are
  those of `div_mat(M, "01")`.
* `overwrittenPolar_zero`: the overwritten polar coefficient of column 0 as the stencil of
  the radial coefficients over four.
* `abs_overwrittenPolar_zero_sub_firstData_le`: for radial rows that fit, polar rows that are
  their rounded stencils, and radial coefficients within `ε_d` of the radial rows, the polar
  coefficient `m` of column 0 is within `(2m + 4) / 4 · ε_d + 2^-121` of the polar row `m`.
* `abs_overwrittenPolar_zero_sub_firstData_eigenB0_le` (the stored rows of the November
  eigenfunction, every `B` with 300 radial rows): the same bound for the rows `eigenA0` and
  `eigenB0`, whose hypotheses on the rows are proved.

## Relations

The row form is level 8's `CompactifiedTrig.divergenceCoefficientsOf_apply`
(`Profile/PolarStencil.lean`), with `radialExtend`. The overwrite is level 8's
`Eigenpair.CandidateCoefficients.overwrittenPolar` and `Eigenpair.polarCoefficients`. The last
theorem gives the hypothesis `hdata` of `abs_eigenExactVars_firstPolar_sub_le`
(`EigenResidual.FirstScalars`) from the one of `abs_eigenExactVars_firstRadial_sub_le`; for the
November rows its hypothesis on the polar rows is `eigenB0_eq_firstPolarRound`
(`EigenResidual.PolarRowChecks`).

## What stays open

Nothing here. The distance of the radial coefficients of column 0 of the stored November
eigenpair from the rows `eigenA0`, the hypothesis `hdata` of the last theorem, is
`abs_rawEigenfunction_radial_zero_sub_firstData_le` (`EigenResidual.EigenArrays`). The same
statements for the later columns are in `EigenResidual.LaterPolarData`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig (radialExtend divergenceCoefficientsOf
  divergenceCoefficientsOf_apply)

variable {M L : ℕ}

/-- At the first spherical column, the divergence coefficients of the odd layout are those of
`div_mat(M, "01")`, for every column of coefficients. -/
theorem divergenceCoefficients_zero (c : Fin M → ℝ) :
    Eigenpair.divergenceCoefficients 0 c = divergenceCoefficientsOf c := by
  unfold Eigenpair.divergenceCoefficients divergenceCoefficientsOf
  refine sum_congr rfl fun m _ ↦ ?_
  have hu : Eigenpair.upperCoefficient 0 m = ((m : ℝ) + 1) / 2 := by
    rw [Eigenpair.upperCoefficient, ite_eq_left rfl]
  have hl : Eigenpair.lowerCoefficient 0 m = (m : ℝ) / 2 := by
    unfold Eigenpair.lowerCoefficient
    by_cases h : (m : ℕ) = 0
    · rw [ite_eq_left h, h, Nat.cast_zero, zero_div]
    · rw [ite_eq_right h, ite_eq_left rfl]
  rw [Eigenpair.divergenceColumn, hu, hl]

/-- **The overwritten polar coefficient of column 0 as a stencil of the radial coefficients**:
`((m+1) c_(m+1) - 3 c_m - m c_(m-1)) / 4`, with `c` column 0 of the radial array, zero outside
the modes, for every stored odd field with `L > 0`. -/
theorem overwrittenPolar_zero (B : Eigenpair.CandidateCoefficients M L) (hL : 0 < L)
    (m : Fin (M + 1)) :
    B.overwrittenPolar m ⟨0, hL⟩ =
      (((m : ℝ) + 1) * radialExtend (fun k ↦ B.radial k ⟨0, hL⟩) (m + 1) -
        3 * radialExtend (fun k ↦ B.radial k ⟨0, hL⟩) m -
        (m : ℝ) * radialExtend (fun k ↦ B.radial k ⟨0, hL⟩) (m - 1)) / 4 := by
  have hμ : Eigenpair.angularEigenvalue (⟨0, hL⟩ : Fin L) = 2 := by
    rw [Eigenpair.angularEigenvalue]
    norm_num
  rw [Eigenpair.CandidateCoefficients.overwrittenPolar, Eigenpair.polarCoefficients,
    Pi.smul_apply, smul_eq_mul, hμ]
  change -(2 : ℝ)⁻¹ * Eigenpair.divergenceCoefficients 0 (fun k ↦ B.radial k ⟨0, hL⟩) m = _
  rw [divergenceCoefficients_zero, divergenceCoefficientsOf_apply]
  ring

/-- **The polar coefficients of column 0 against the rounded polar rows.** Let `B` be a stored
odd field with `L > 0`, let the `M` radial rows `a0Row` fit with the size `D` and
`(2M + 4) D < 2^224`, let the polar rows be their rounded stencils, and let the radial
coefficients of column 0 be within `ε_d` of the numbers of the radial rows. Then the
overwritten polar coefficient `m` of column 0 is within `(2m + 4) / 4 · ε_d + 2^-121` of the
number of the polar row `m`. -/
theorem abs_overwrittenPolar_zero_sub_firstData_le (B : Eigenpair.CandidateCoefficients M L)
    (hL : 0 < L) {M' D : ℕ} {a0Row b0Row : ℕ → ℕ} (hrows : FirstRows M M' a0Row D)
    (hD : (2 * M + 4) * D < 2 ^ 224)
    (hb : ∀ m < M + 1, b0Row m = firstPolarRoundRowOf M a0Row m) {εd : ℝ} (hε : 0 ≤ εd)
    (hdata : ∀ m : Fin M, |B.radial m ⟨0, hL⟩ - firstData a0Row m| ≤ εd) (m : Fin (M + 1)) :
    |B.overwrittenPolar m ⟨0, hL⟩ - firstData b0Row m| ≤
      (2 * (m : ℝ) + 4) / 4 * εd + 1 / 2 ^ 121 := by
  have hcy : ∀ i : ℕ, |radialExtend (fun k ↦ B.radial k ⟨0, hL⟩) i -
      (firstSigned M a0Row i : ℝ) / 2 ^ 120| ≤ εd := fun i ↦ by
    by_cases hi : i < M
    · have e₁ : radialExtend (fun k ↦ B.radial k ⟨0, hL⟩) i = B.radial ⟨i, hi⟩ ⟨0, hL⟩ := by
        rw [radialExtend, dite_eq_left hi]
      rw [e₁, firstSigned_of_lt hi (hrows.lt i hi)]
      exact hdata ⟨i, hi⟩
    · have e₁ : radialExtend (fun k ↦ B.radial k ⟨0, hL⟩) i = 0 := by
        rw [radialExtend, dite_eq_right hi]
      rw [e₁, firstSigned_of_ge a0Row (not_lt.mp hi), Int.cast_zero, zero_div, sub_zero,
        abs_zero]
      exact hε
  have hN : (firstPolarStencil M a0Row m).natAbs < 2 ^ 224 :=
    (natAbs_firstPolarStencil_le hrows m).trans_lt
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by have := m.isLt; omega)) hD)
  have h₁ := abs_firstData_firstPolarRound_sub_le hN
  have eb : firstData b0Row m = firstData (firstPolarRoundRowOf M a0Row) m := by
    rw [firstData, firstData, hb m m.isLt]
  have eA : (firstPolarStencil M a0Row m : ℝ) / 4 / 2 ^ 120 =
      (((m : ℝ) + 1) * ((firstSigned M a0Row (m + 1) : ℝ) / 2 ^ 120) -
        3 * ((firstSigned M a0Row m : ℝ) / 2 ^ 120) -
        (m : ℝ) * ((firstSigned M a0Row (m - 1) : ℝ) / 2 ^ 120)) / 4 := by
    rw [firstPolarStencil]
    push_cast
    ring
  rw [eA, ← eb] at h₁
  have t₁ := abs_le.mp (hcy (m + 1))
  have t₂ := abs_le.mp (hcy m)
  have t₃ := abs_le.mp (hcy (m - 1))
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have p₁ := mul_le_mul_of_nonneg_left t₁.2 (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)
  have p₂ := mul_le_mul_of_nonneg_left t₁.1 (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)
  have p₃ := mul_le_mul_of_nonneg_left t₃.2 hm
  have p₄ := mul_le_mul_of_nonneg_left t₃.1 hm
  have h₂ := abs_le.mp h₁
  rw [overwrittenPolar_zero B hL m, abs_le]
  constructor <;> linarith [t₂.1, t₂.2, h₂.1, h₂.2]

/-- **The stored polar rows of column 0 of the November eigenfunction**: for every stored odd
field `B` with 300 radial rows and `L > 0` whose radial coefficients of column 0 are within
`ε_d` of the numbers of the stored rows `eigenA0`, the overwritten polar coefficient `m` of
column 0 is within `(2m + 4) / 4 · ε_d + 2^-121` of the number of the stored row `eigenB0 m`.
The hypotheses of `abs_overwrittenPolar_zero_sub_firstData_le` on the rows hold for the stored
rows. -/
theorem abs_overwrittenPolar_zero_sub_firstData_eigenB0_le
    (B : Eigenpair.CandidateCoefficients 300 L) (hL : 0 < L) {εd : ℝ} (hε : 0 ≤ εd)
    (hdata : ∀ m : Fin 300, |B.radial m ⟨0, hL⟩ - firstData eigenA0 m| ≤ εd)
    (m : Fin (300 + 1)) :
    |B.overwrittenPolar m ⟨0, hL⟩ - firstData eigenB0 m| ≤
      (2 * (m : ℝ) + 4) / 4 * εd + 1 / 2 ^ 121 :=
  abs_overwrittenPolar_zero_sub_firstData_le B hL eigenA0_firstRows (by norm_num)
    (fun m hm ↦ eigenB0_eq_firstPolarRound ⟨m, hm⟩) hε hdata m

end NavierStokes.Nonuniqueness.Exact.EigenResidual
