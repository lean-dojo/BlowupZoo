/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FactorJoin
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstNorms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstPolarData
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddSound
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddFits
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenNorms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenArrays
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Energy
import FloatLib.Tactic.Interval

/-!
# The 53 program variables of the November eigenpair against the exact ones

## Motivation

The two theorems that turn the row checks into a bound of the residual and of the mass take a size
`X v` and an error `e v` for each of the 53 program variables, at every node. Which numbers hold for
the November eigenpair, and how far can they move the node formulas?

## The idea

The variables fall into four groups, and each group has its own theorem for all data. The words of
the four angles are within `2^-62` of the sines and cosines
(`abs_eigenExactVars_sub_eigenProgramVars_trig`). The ten variables of the profile are those of the
certificate of (4.65), with its checked norms (`abs_eigenExactVars_sub_eigenProgramVars_profile`).
The 29 variables of the columns `l ≥ 1`, of the swirl and of the pressure of the stored
eigenfunction come from the checked norms of their tables and from the distance of the stored
coefficients to the data rows (`OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_later`). The
ten numbers of column 0 come from the three norms of its rows
(`abs_eigenExactVars_firstRadial_sub_le`, `abs_eigenExactVars_firstPolar_sub_le`). Each bound is
then rounded up to a decimal number of three digits, which gives the two tables `eigenNodeBound` and
`eigenNodeErr`. With these tables the perturbation bounds of the node formulas are sums of at most
39 products of decimals: the residual moves by at most `δ = 2 / 10 ^ 15` at a node and the weighted
velocity by at most `1 / 10 ^ 13`.

## Main results

All for one example, the November eigenpair with the November profile, at every row `j` and every
node `n ≤ 1410`.

* `eigenVars`, `eigenExact`: the program variables and the exact variables at a node.
* `eigenνΔRows`, `eigenTableNorm_sub_le`: the norms of the tables of the differences of the arrays
  of the stored eigenfunction and of its data rows.
* `eigenNodeBound`, `eigenNodeErr`: the two decimal tables.
* `abs_eigenExact_sub_eigenVars_le`: for `v < 53`, the program variable `v` is within
  `eigenNodeErr v` of the exact one and at most `eigenNodeBound v` in absolute value.
* `comboErr_eigenNode_le`, `massErr_eigenNode_le`: the perturbation bounds
  `968 · 2^55 · 2 / 10 ^ 15` and `1 / 10 ^ 13`.
* `eigenPick_eigenVars`, `eigenExactVars_eq_eigenExact`: the two changes of form that
  `EigenResidual.Assembly` needs.

## Relations

The four group theorems are in `EigenResidual.FactorRows`, `FactorJoin` and `FirstScalars`. The
instance facts are `Residual.tables_sound`, `oddTables_sound`, `oddTables_fits`,
`trigTableWords2008_eq`, the data rows and norms of the profile
(`ExactCert/Residual/ProfileRows.lean`, `Energy.lean`), the arrays of the stored eigenfunction
(`EigenResidual.EigenArrays`), the norms of its 29 tables (`EigenResidual.EigenNorms`), and the rows
and norms of column 0 (`FirstRowsCheck`, `FirstNorms`, `FirstPolarData`). The statements are the
hypotheses `hX`, `he`, `hXe` of `integral_inner_rawResidual_le_of_rowChecks` and
`le_integral_inner_cartesianVelocity_of_rowChecks` (`EigenResidual.Assembly`); `EigenResidual.Final`
uses them. The certificate of (4.65) has the same step in `profileChainBound_le`,
`profileChainErr_le` and `profilePairPolyErr_le`.

## What stays open

Nothing here. The decimal tables are not sharp: each entry is a bound over all nodes.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node variables of the row program of the November eigenpair at the row `j`: the
function of the node `n` and of the index `v < 53`. -/
def eigenVars (j : ℕ) : ℕ → ℕ → ℕ × ℕ :=
  eigenProgramVars tables oddTables 2008 700 300 trigTableLiteral2008 profileRad profilePol
    profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0 eigenB0 j

/-- The exact node variables of the November eigenpair and profile at the node
`(β_j, θ_n) = (j π / 4016, n π / 2820)` of the rule. -/
noncomputable def eigenExact (j n : ℕ) : ℕ → ℝ :=
  eigenExactVars November.rawEigenfunction November.profile
    ((j : ℝ) * Real.pi / (2 * ((2008 : ℕ) : ℝ))) ((n : ℝ) * Real.pi / (2 * ((1410 : ℕ) : ℝ)))

/-- Reading the row constants of the program at the node `0` changes nothing: the form of the
program variables in `integral_inner_rawResidual_le_of_rowChecks`. -/
theorem eigenPick_eigenVars (j n : ℕ) :
    eigenPick (eigenVars j 0) (eigenVars j n) = eigenVars j n := by
  unfold eigenVars eigenProgramVars
  exact eigenPick_eigenNodeVars _ _ _ _ _ _ n

/-- The exact variables with the angles written as in `EigenResidual.Assembly`
(`j π / (2 · 2008 : ℕ)`) are `eigenExact`. -/
theorem eigenExactVars_eq_eigenExact (j n : ℕ) :
    eigenExactVars November.rawEigenfunction November.profile
      ((j : ℕ) * Real.pi / ((2 * 2008 : ℕ) : ℝ)) (n * Real.pi / (2 * (1410 : ℕ))) =
      eigenExact j n := by
  unfold eigenExact
  rw [Nat.cast_mul, Nat.cast_ofNat]

/-! ### The four groups -/

/-- The words of the four angles: the variables `0` to `3` are within `2^-62` of
`sin β_j`, `cos β_j`, `sin θ_n`, `cos θ_n` and at most `1 + 2^-62` in absolute value. -/
theorem eigenVars_trig (j n : ℕ) {v : ℕ} (hv : v < 4) :
    |eigenExact j n v - scaledVars (eigenVars j n) v| ≤ 1 / 2 ^ 62 ∧
      |scaledVars (eigenVars j n) v| ≤ 1 + 1 / 2 ^ 62 :=
  abs_eigenExactVars_sub_eigenProgramVars_trig tables_sound November.rawEigenfunction
    November.profile oddTables (by norm_num) trigTableWords2008_ofPacked trigTableWords2008_eq
    700 _ _ _ _ _ _ _ _ _ _ j n hv

/-- The ten variables of the profile: the variable `t + 4`, `t < 10`, is within the error of
the factor `profileFactor t` of the certificate of (4.65) of the exact variable, and at most
its bound in absolute value. -/
theorem eigenVars_profile (j : ℕ) {n : ℕ} (hn : n < 1410 + 1) {t : ℕ} (ht : t < 10) :
    |eigenExact j n (t + 4) - scaledVars (eigenVars j n) (t + 4)| ≤
        (profileNodeErr (profileFactor t + 4) : ℝ) ∧
      |scaledVars (eigenVars j n) (t + 4)| ≤ (profileNodeBound (profileFactor t + 4) : ℝ) := by
  have h := abs_eigenExactVars_sub_eigenProgramVars_profile tables_sound
    November.rawEigenfunction November.profile oddTables (N := 2008) (by norm_num)
    trigTableWords2008_ofPacked trigTableWords2008_eq (by norm_num) (by norm_num)
    packedData_profileRad packedData_profilePol packedData_profileSw packedData_profilePr
    (aR := fun m l ↦ Data.value Data.Profile.u1 m l)
    (aS := fun m l ↦ Data.value Data.Profile.u3 m l)
    (aP := fun m l ↦ Data.value Data.Profile.p m l) rfl rfl rfl
    abs_u1_sub_profileRad_le abs_u3_sub_profileSw_le abs_p_sub_profilePr_le profilePol_stencil
    tables_rowErr_le profileν profileνΔ (fun _ ht ↦ profile_l1Norm_factorTable_le ht)
    (fun _ ht ΔR ΔS ΔA ΔP ↦ profile_l1Norm_factorTable_delta_le ht ΔR ΔS ΔA ΔP)
    eigenRad eigenPol eigenSw eigenPr eigenA0 eigenB0 j hn ht
  have hv : profileFactor t + 4 < 30 := by interval_cases t <;> decide
  exact ⟨h.1.trans (profileChainErr_le hv), h.2.trans (profileChainBound_le hv)⟩

/-- The bounds of the norms of the 29 factor tables of the differences of the arrays of the
stored eigenfunction and of its data rows: `eigenνΔ` at the distances `2^-120` (radial, swirl,
pressure) and `26 · 2^-120` (later polar) of `EigenResidual.EigenArrays`. -/
noncomputable def eigenνΔRows (t : ℕ) : ℝ :=
  eigenνΔ (1 / 2 ^ 120) (26 / 2 ^ 120) (1 / 2 ^ 120) (1 / 2 ^ 120) t

/-- The norm of the factor table `t < 29` of the differences of the four arrays of the stored
eigenfunction and of the arrays of its data rows is at most `eigenνΔRows t`. -/
theorem eigenTableNorm_sub_le : ∀ t < 29,
    eigenTableNorm (eigenRadArray - dataArray 150 300 eigenRad)
      (eigenPolArray - dataArray 150 (300 + 1) eigenPol)
      (eigenSwArray - dataArray 150 300 eigenSw) (eigenPrArray - dataArray 150 300 eigenPr) t ≤
      eigenνΔRows t :=
  fun t ht ↦ eigenTableNorm_le_eigenνΔ t ht _ _ _ _ abs_eigenRadArray_sub_le
    abs_eigenPolArray_sub_le abs_eigenSwArray_sub_le abs_eigenPrArray_sub_le

/-- The 29 variables of the columns `l ≥ 1`, of the swirl and of the pressure of the stored
eigenfunction: the variable `laterVar t`, `t < 29`, is within
`ν t (2 · 2^-62 + 2^-124) + νΔ t + 2^-153` of the exact variable, with the checked norms
`eigenν`, `eigenνΔRows` of its table. -/
theorem eigenVars_later (j : ℕ) {n : ℕ} (hn : n < 1410 + 1) {t : ℕ} (ht : t < 29) :
    |eigenExact j n (laterVar t) - scaledVars (eigenVars j n) (laterVar t)| ≤
        eigenν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + eigenνΔRows t + 1 / 2 ^ 153 ∧
      |scaledVars (eigenVars j n) (laterVar t)| ≤
        eigenν t + eigenνΔRows t +
          (eigenν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + eigenνΔRows t + 1 / 2 ^ 153) :=
  oddTables_sound.abs_eigenExactVars_sub_eigenProgramVars_later tables_sound (by norm_num)
    oddTables_fits (by norm_num) (by norm_num) (by norm_num)
    trigTableWords2008_ofPacked trigTableWords2008_eq
    packedData_eigenRad packedData_eigenPol packedData_eigenSw
    packedData_eigenPr tables_rowErr_le November.rawEigenfunction November.profile
    rawEigenfunction_laterRadial rawEigenfunction_laterPolar
    rawEigenfunction_swirl rawEigenfunction_pressure 700 profileRad profilePol profileSw profilePr
    eigenA0 eigenB0 j hn eigenTableNorm_eigenRows_le eigenTableNorm_sub_le ht

/-- The five numbers of the radial column 0, the variables `40`, `41`, `42`, `46`, `48`:
errors and sizes from the three norms of the stored rows `eigenA0` and the distance `2^-120`
of the stored coefficients to the rows. -/
theorem eigenVars_firstRadial (j n : ℕ) :
    (|eigenExact j n 40 - scaledVars (eigenVars j n) 40| ≤ 308 / 10 ^ 24 ∧
      |scaledVars (eigenVars j n) 40| ≤ 142 / 10 ^ 5) ∧
    (|eigenExact j n 41 - scaledVars (eigenVars j n) 41| ≤ 557 / 10 ^ 23 ∧
      |scaledVars (eigenVars j n) 41| ≤ 257 / 10 ^ 4) ∧
    (|eigenExact j n 42 - scaledVars (eigenVars j n) 42| ≤ 192 / 10 ^ 21 ∧
      |scaledVars (eigenVars j n) 42| ≤ 884 / 10 ^ 3) ∧
    (|eigenExact j n 46 - scaledVars (eigenVars j n) 46| ≤ 186 / 10 ^ 21 ∧
      |scaledVars (eigenVars j n) 46| ≤ 858 / 10 ^ 3) ∧
    (|eigenExact j n 48 - scaledVars (eigenVars j n) 48| ≤ 557 / 10 ^ 23 ∧
      |scaledVars (eigenVars j n) 48| ≤ 257 / 10 ^ 4) := by
  obtain ⟨n₀, n₁, n₂⟩ := eigenA0_norms
  obtain ⟨h0, h1, h2, h6, h8⟩ := abs_eigenExactVars_firstRadial_sub_le
    November.rawEigenfunction November.profile (by norm_num) eigenB0 eigenA0_firstRows
    (by norm_num) j ((n : ℝ) * Real.pi / (2 * ((1410 : ℕ) : ℝ)))
    (fun i k ↦ abs_betaModesOf_sub_le (by norm_num) trigTableWords2008_ofPacked
      trigTableWords2008_eq j i k)
    (abs_rawEigenfunction_radial_zero_sub_firstData_le (by norm_num))
    n₀ n₁ n₂ (by positivity)
  simp only [eigenVars, eigenExact,
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 0 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 1 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 2 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 6 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 8 < 10 by norm_num)]
  simp only [sum_const, card_range, nsmul_eq_mul] at h0 h6
  refine ⟨⟨h0.1.trans ?_, h0.2.trans ?_⟩, ⟨h1.1.trans ?_, h1.2.trans ?_⟩,
    ⟨h2.1.trans ?_, h2.2.trans ?_⟩, ⟨h6.1.trans ?_, h6.2.trans ?_⟩,
    ⟨h8.1.trans ?_, h8.2.trans ?_⟩⟩
  all_goals interval

/-- The five numbers of the polar column 0, the variables `43`, `44`, `45`, `47`, `49`: errors
and sizes from the three norms of the stored rows `eigenB0` and the distance `152 · 2^-120` of
the overwritten polar coefficients to the rows. -/
theorem eigenVars_firstPolar (j n : ℕ) :
    (|eigenExact j n 43 - scaledVars (eigenVars j n) 43| ≤ 141 / 10 ^ 23 ∧
      |scaledVars (eigenVars j n) 43| ≤ 647 / 10 ^ 5) ∧
    (|eigenExact j n 44 - scaledVars (eigenVars j n) 44| ≤ 479 / 10 ^ 22 ∧
      |scaledVars (eigenVars j n) 44| ≤ 221 / 10 ^ 3) ∧
    (|eigenExact j n 45 - scaledVars (eigenVars j n) 45| ≤ 247 / 10 ^ 20 ∧
      |scaledVars (eigenVars j n) 45| ≤ 114 / 10 ^ 1) ∧
    (|eigenExact j n 47 - scaledVars (eigenVars j n) 47| ≤ 847 / 10 ^ 21 ∧
      |scaledVars (eigenVars j n) 47| ≤ 391 / 10 ^ 2) ∧
    (|eigenExact j n 49 - scaledVars (eigenVars j n) 49| ≤ 479 / 10 ^ 22 ∧
      |scaledVars (eigenVars j n) 49| ≤ 221 / 10 ^ 3) := by
  obtain ⟨n₀, n₁, n₂⟩ := eigenB0_norms
  obtain ⟨h3, h4, h5, h7, h9⟩ := abs_eigenExactVars_firstPolar_sub_le
    November.rawEigenfunction November.profile (by norm_num) eigenA0 eigenB0_firstRows
    (by norm_num) j ((n : ℝ) * Real.pi / (2 * ((1410 : ℕ) : ℝ)))
    (fun i k ↦ abs_betaModesOf_sub_le (by norm_num) trigTableWords2008_ofPacked
      trigTableWords2008_eq j i k)
    (abs_rawEigenfunction_overwrittenPolar_zero_sub_firstData_le (by norm_num))
    n₀ n₁ n₂ (by positivity)
  simp only [eigenVars, eigenExact,
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 3 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 4 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 5 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 7 < 10 by norm_num),
    scaledVars_eigenProgramVars_first tables oddTables 2008 700 300 trigTableLiteral2008
      profileRad profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0
      eigenB0 j n (show 9 < 10 by norm_num)]
  simp only [sum_const, card_range, nsmul_eq_mul] at h3 h7
  refine ⟨⟨h3.1.trans ?_, h3.2.trans ?_⟩, ⟨h4.1.trans ?_, h4.2.trans ?_⟩,
    ⟨h5.1.trans ?_, h5.2.trans ?_⟩, ⟨h7.1.trans ?_, h7.2.trans ?_⟩,
    ⟨h9.1.trans ?_, h9.2.trans ?_⟩⟩
  all_goals interval

/-! ### The decimal tables -/

/-- Decimal bounds of the 53 scaled program variables of the November eigenpair, over all rows and
nodes. -/
def eigenNodeBound (v : ℕ) : ℚ :=
  List.getD
    [101 / 10 ^ 2, 101 / 10 ^ 2, 101 / 10 ^ 2, 101 / 10 ^ 2, 164, 1990, 2390, 551 / 10 ^ 1, 1140,
     642, 257 / 10 ^ 1, 111, 119, 119, 349 / 10 ^ 3, 875 / 10 ^ 2, 384, 578 / 10 ^ 2,
     875 / 10 ^ 2, 164, 4800, 187000, 131 / 10 ^ 3, 519 / 10 ^ 2, 305, 221 / 10 ^ 2, 960 / 10 ^ 1,
     2720, 103000, 231 / 10 ^ 5, 564 / 10 ^ 4, 292 / 10 ^ 2, 654 / 10 ^ 4, 654 / 10 ^ 4,
     190 / 10 ^ 2, 943 / 10 ^ 1, 5850, 875 / 10 ^ 2, 519 / 10 ^ 2, 564 / 10 ^ 4, 142 / 10 ^ 5,
     257 / 10 ^ 4, 884 / 10 ^ 3, 647 / 10 ^ 5, 221 / 10 ^ 3, 114 / 10 ^ 1, 858 / 10 ^ 3,
     391 / 10 ^ 2, 257 / 10 ^ 4, 221 / 10 ^ 3, 394 / 10 ^ 3, 118 / 10 ^ 1, 664 / 10 ^ 2] v 0

/-- Decimal bounds of the distance of the 53 scaled program variables of the November eigenpair to
the exact variables, over all rows and nodes. -/
def eigenNodeErr (v : ℕ) : ℚ :=
  List.getD
    [217 / 10 ^ 21, 217 / 10 ^ 21, 217 / 10 ^ 21, 217 / 10 ^ 21, 711 / 10 ^ 19, 862 / 10 ^ 18,
     104 / 10 ^ 17, 239 / 10 ^ 19, 491 / 10 ^ 18, 279 / 10 ^ 18, 112 / 10 ^ 19, 478 / 10 ^ 19,
     516 / 10 ^ 19, 516 / 10 ^ 19, 152 / 10 ^ 21, 380 / 10 ^ 20, 167 / 10 ^ 18, 251 / 10 ^ 20,
     380 / 10 ^ 20, 710 / 10 ^ 19, 208 / 10 ^ 17, 811 / 10 ^ 16, 567 / 10 ^ 22, 226 / 10 ^ 20,
     133 / 10 ^ 18, 955 / 10 ^ 21, 417 / 10 ^ 19, 118 / 10 ^ 17, 446 / 10 ^ 16, 101 / 10 ^ 23,
     245 / 10 ^ 22, 127 / 10 ^ 20, 284 / 10 ^ 22, 284 / 10 ^ 22, 821 / 10 ^ 21, 409 / 10 ^ 19,
     254 / 10 ^ 17, 380 / 10 ^ 20, 226 / 10 ^ 20, 245 / 10 ^ 22, 308 / 10 ^ 24, 557 / 10 ^ 23,
     192 / 10 ^ 21, 141 / 10 ^ 23, 479 / 10 ^ 22, 247 / 10 ^ 20, 186 / 10 ^ 21, 847 / 10 ^ 21,
     557 / 10 ^ 23, 479 / 10 ^ 22, 171 / 10 ^ 21, 511 / 10 ^ 20, 288 / 10 ^ 20] v 0

/-- The words of the angles against the tables. -/
theorem eigenNode_trig {v : ℕ} (hv : v < 4) :
    (1 : ℝ) / 2 ^ 62 ≤ eigenNodeErr v ∧ (1 : ℝ) + 1 / 2 ^ 62 ≤ eigenNodeBound v := by
  interval_cases v <;> norm_num [eigenNodeErr, eigenNodeBound]

/-- The variables of the profile against the tables: the entries `4` to `13` are the entries of
the tables of (4.65) at the factors `profileFactor t`. -/
theorem eigenNode_profile {t : ℕ} (ht : t < 10) :
    (profileNodeErr (profileFactor t + 4) : ℝ) ≤ eigenNodeErr (t + 4) ∧
      (profileNodeBound (profileFactor t + 4) : ℝ) ≤ eigenNodeBound (t + 4) := by
  interval_cases t <;>
    norm_num [profileNodeErr, profileNodeBound, profileFactor, eigenNodeErr, eigenNodeBound]

-- The norm bounds are natural numbers over powers of two with exponents up to 720, above the
-- default limit 256 up to which `norm_num` evaluates a power.
set_option exponentiation.threshold 2000 in
/-- The 29 variables of the stored eigenfunction against the tables: the error and the size
that `eigenVars_later` gives are at most the entries `laterVar t`. -/
theorem eigenNode_later {t : ℕ} (ht : t < 29) :
    eigenν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + eigenνΔRows t + 1 / 2 ^ 153 ≤
        eigenNodeErr (laterVar t) ∧
      eigenν t + eigenνΔRows t +
          (eigenν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + eigenνΔRows t + 1 / 2 ^ 153) ≤
        eigenNodeBound (laterVar t) := by
  interval_cases t <;>
    norm_num [eigenν, eigenνΔRows, eigenνΔ, eigenNormBound, eigenDeltaBound, eigenNormShift,
      oddNormShift, eigenNormEta, oddNormEta, eigenNormShape,
      laterVar, eigenNodeErr, eigenNodeBound, Nat.shiftLeft_eq]

/-! ### All 53 variables -/

/-- **The 53 program variables of the November eigenpair against the exact ones.** At every
row `j` and every node `n ≤ 1410`, the scaled program variable `v < 53` is within
`eigenNodeErr v` of the exact node variable of the stored eigenfunction and of the November
profile, and at most `eigenNodeBound v` in absolute value. -/
theorem abs_eigenExact_sub_eigenVars_le (j : ℕ) {n : ℕ} (hn : n < 1410 + 1) {v : ℕ}
    (hv : v < 53) :
    |eigenExact j n v - scaledVars (eigenVars j n) v| ≤ (eigenNodeErr v : ℝ) ∧
      |scaledVars (eigenVars j n) v| ≤ (eigenNodeBound v : ℝ) := by
  have key : ∀ {a b ea xa e x : ℝ}, a ≤ ea ∧ b ≤ xa → ea ≤ e ∧ xa ≤ x → a ≤ e ∧ b ≤ x :=
    fun h h' ↦ ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  by_cases h4 : v < 4
  · exact key (eigenVars_trig j n h4) (eigenNode_trig h4)
  by_cases h14 : v < 14
  · obtain ⟨t, rfl⟩ : ∃ t, v = t + 4 := ⟨v - 4, by omega⟩
    exact key (eigenVars_profile j hn (by omega)) (eigenNode_profile (by omega))
  by_cases h40 : v < 40
  · have hb : Nat.blt (v - 14) 26 = true := Nat.blt_eq.mpr (by omega)
    obtain ⟨t, rfl, ht⟩ : ∃ t, v = laterVar t ∧ t < 29 := ⟨v - 14, by
      rw [laterVar, hb, Bool.cond_true]
      omega, by omega⟩
    exact key (eigenVars_later j hn ht) (eigenNode_later ht)
  by_cases h50 : v < 50
  · obtain ⟨r0, r1, r2, r6, r8⟩ := eigenVars_firstRadial j n
    obtain ⟨p3, p4, p5, p7, p9⟩ := eigenVars_firstPolar j n
    interval_cases v
    · exact key r0 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key r1 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key r2 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key p3 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key p4 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key p5 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key r6 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key p7 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key r8 (by norm_num [eigenNodeErr, eigenNodeBound])
    · exact key p9 (by norm_num [eigenNodeErr, eigenNodeBound])
  · have hb : Nat.blt (v - 24) 26 = false :=
      Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
    obtain ⟨t, rfl, ht⟩ : ∃ t, v = laterVar t ∧ t < 29 := ⟨v - 24, by
      rw [laterVar, hb, Bool.cond_false]
      omega, by omega⟩
    exact key (eigenVars_later j hn ht) (eigenNode_later ht)

/-! ### The perturbation bounds -/

/-- The perturbation bound of component `0` of the velocity part of column 0 with the decimal
tables: a sum of 15 products of decimals. -/
theorem pairPolyErr_firstMonomials0_le :
    pairPolyErr firstMonomials0 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 4865 / 10 ^ 2 := by
  norm_num [pairPolyErr, prodErr, firstMonomials0, eigenNodeBound, eigenNodeErr]

/-- The perturbation bound of component `0` of the pressure part with the decimal tables: a sum of 2
products of decimals. -/
theorem pairPolyErr_pressureMonomials0_le :
    pairPolyErr pressureMonomials0 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 1702 / 10 ^ 2 := by
  norm_num [pairPolyErr, prodErr, pressureMonomials0, eigenNodeBound, eigenNodeErr]

/-- The perturbation bound of component `0` of the part of the columns `l ≥ 1` and of the swirl with
the decimal tables: a sum of 19 products of decimals. -/
theorem pairPolyErr_laterMonomials0_le :
    pairPolyErr laterMonomials0 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 19720 := by
  norm_num [pairPolyErr, prodErr, laterMonomials0, eigenNodeBound, eigenNodeErr]

/-- The perturbation bound of component `1` of the velocity part of column 0 with the decimal
tables: a sum of 17 products of decimals. -/
theorem pairPolyErr_firstMonomials1_le :
    pairPolyErr firstMonomials1 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 1128 / 10 ^ 1 := by
  norm_num [pairPolyErr, prodErr, firstMonomials1, eigenNodeBound, eigenNodeErr]

/-- The perturbation bound of component `1` of the pressure part with the decimal tables: one
product of decimals. -/
theorem pairPolyErr_pressureMonomials1_le :
    pairPolyErr pressureMonomials1 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 4566 / 10 ^ 3 := by
  norm_num [pairPolyErr, prodErr, pressureMonomials1, eigenNodeBound, eigenNodeErr]

/-- The perturbation bound of component `1` of the part of the columns `l ≥ 1` and of the swirl with
the decimal tables: a sum of 21 products of decimals. -/
theorem pairPolyErr_laterMonomials1_le :
    pairPolyErr laterMonomials1 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 10830 := by
  norm_num [pairPolyErr, prodErr, laterMonomials1, eigenNodeBound, eigenNodeErr]

/-- The perturbation bound of component `2` of the velocity part of column 0 with the decimal
tables: a sum of 5 products of decimals. -/
theorem pairPolyErr_firstMonomials2_le :
    pairPolyErr firstMonomials2 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 3523 / 10 ^ 3 := by
  norm_num [pairPolyErr, prodErr, firstMonomials2, eigenNodeBound, eigenNodeErr]

/-- The perturbation bound of component `2` of the part of the columns `l ≥ 1` and of the swirl with
the decimal tables: a sum of 20 products of decimals. -/
theorem pairPolyErr_laterMonomials2_le :
    pairPolyErr laterMonomials2 (fun v ↦ (eigenNodeBound v : ℝ))
        (fun v ↦ (eigenNodeErr v : ℝ)) ≤ 6224 / 10 ^ 1 := by
  norm_num [pairPolyErr, prodErr, laterMonomials2, eigenNodeBound, eigenNodeErr]

/-- **The perturbation bound of the residual at a node**: with the sizes `eigenNodeBound` and
the errors `eigenNodeErr`, each of the three perturbation bounds of the node formula is at most
`968 · 2^55 · δ` with `δ = 2 / 10 ^ 15`. Each part is a sum of products of decimals. -/
theorem comboErr_eigenNode_le (c : Fin 3) :
    comboErr (fun v ↦ (eigenNodeBound v : ℝ)) (fun v ↦ (eigenNodeErr v : ℝ)) c ≤
      968 * 2 ^ 55 * (2 / 10 ^ 15) := by
  fin_cases c
  · change pairPolyErr firstMonomials0 _ _ +
        pairPolyErr pressureMonomials0 _ _ +
        pairPolyErr laterMonomials0 _ _ ≤ _
    have hf := pairPolyErr_firstMonomials0_le
    have hp := pairPolyErr_pressureMonomials0_le
    have hl := pairPolyErr_laterMonomials0_le
    have hs : (4865 / 10 ^ 2 + 1702 / 10 ^ 2 + 19720 : ℝ) ≤
        968 * 2 ^ 55 * (2 / 10 ^ 15) := by norm_num
    linarith
  · change pairPolyErr firstMonomials1 _ _ +
        pairPolyErr pressureMonomials1 _ _ +
        pairPolyErr laterMonomials1 _ _ ≤ _
    have hf := pairPolyErr_firstMonomials1_le
    have hp := pairPolyErr_pressureMonomials1_le
    have hl := pairPolyErr_laterMonomials1_le
    have hs : (1128 / 10 ^ 1 + 4566 / 10 ^ 3 + 10830 : ℝ) ≤
        968 * 2 ^ 55 * (2 / 10 ^ 15) := by norm_num
    linarith
  · change pairPolyErr firstMonomials2 _ _ +
        pairPolyErr laterMonomials2 _ _ ≤ _
    have hf := pairPolyErr_firstMonomials2_le
    have hl := pairPolyErr_laterMonomials2_le
    have hs : (3523 / 10 ^ 3 + 6224 / 10 ^ 1 : ℝ) ≤
        968 * 2 ^ 55 * (2 / 10 ^ 15) := by norm_num
    linarith

/-- **The perturbation bound of the weighted velocity at a node**: with the sizes
`eigenNodeBound` and the errors `eigenNodeErr`, each component of the weighted velocity moves by
at most `1 / 10 ^ 13`. -/
theorem massErr_eigenNode_le (c : Fin 3) :
    massErr (fun v ↦ (eigenNodeBound v : ℝ)) (fun v ↦ (eigenNodeErr v : ℝ)) c ≤ 1 / 10 ^ 13 := by
  fin_cases c <;> norm_num [massErr, eigenNodeBound, eigenNodeErr]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
