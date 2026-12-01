/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Sound
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ProfileRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Deltas
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Chain
public import NavierStokes.Nonuniqueness.Exact.Candidates.Profile
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# The residual of the November profile: (4.65) of Hou, Wang and Yang

## Motivation

(4.65) of arXiv:2509.25116v3 (p. 42) says `‖E^U‖_{L²(ℝ³)} ≤ ε_U = 4.97·10⁻⁶` for the residual of the
approximate profile in the equation of Assumption 1. Is it true for the profile of the authors'
November file, 700 radial by 350 angular modes?

## The idea

Yes. In the compactified variables the squared residual, with its weights, is a trigonometric
polynomial, so its integral is a finite sum over the nodes of a rule that is exact for it: 1411
nodes in `β` and 1411 in `θ`. The rule has no remainder. At each node `β_j` the kernel has run the
row program and checked that the weighted sum of the squared node formulas is at most a stored bound
(`profileRows_check`); the bounds add up, with the trapezoid weights, to `rowBoundTotal`. The
program works with stored tables and rounded data. Its distance to the residual of the profile is
bounded once and for all: the stored modes are within `2^-62` of the exact ones, the data rows
within `2^-120` of the coefficients, a packed row within `2^-153` of its factor, and the norms of
the 26 factor tables are checked (`normBounds_check`, `deltaBounds_check`). This gives the
perturbation bound `δ = 14 / 10 ^ 14` of the node formulas (`profilePairPolyErr_le`). The chain
`ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks` then bounds the compactified energy
by `4π (√Q + δ √(3π/2))²`, where `Q` is the node sum. With `√Q ≤ 134054 / 10 ^ 13` the bound is
`2.2583e-15`, against `ε_U² / 22³ = 2.3198e-15`: a margin of 2.6 percent.

## Main results

All for one example, the November profile.

* `rowBoundTotal`, `rowBound_sum`: the trapezoid sum of the row bounds.
* `profileν`, `profileνΔ`, `profileNodeBound`, `profileNodeErr`, `profileChainBound_le`,
  `profileChainErr_le`, `profilePairPolyErr_le`: the perturbation bound.
* `profile_l1Norm_factorTable_le`, `profile_l1Norm_factorTable_delta_le`: the norms of the 26 factor
  tables of the stored rows and of arrays close to zero are at most the checked bounds.
* `profile_compactifiedResidualEnergy_le`: the compactified residual energy is at most `ε_U² / 22³`.
* `profile_residual_le`: the statement `November.ProfileResidualLe`, with no hypothesis.

## Relations

The chain is `ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks` of `Residual.Chain`,
applied to `tables` with `tables_sound`, the data rows of `Residual.ProfileRows` and the row checks
of `Residual.Rows`. The statement and the step from the energy are `November.ProfileResidualLe` and
`November.profile_residual_le_of_energy` (`Exact/Candidates/Profile.lean`). Level 8 proves the same
for its refined candidate of 1200 by 150 modes (`refinedCandidate_compactifiedResidualEnergy_le` in
`Profile/RefinedResidualEnergy.lean`).

## What stays open

The row bounds, the norm bounds, `δ` and the bound of `√Q` were computed outside Lean; the kernel
checks every one of them, so they are not trusted. The residual is that of the profile as
`November.profile` reads the file; the other statements of Assumption 1 are not proved here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The trapezoid sum of the stored row bounds. -/
def rowBoundTotal : ℕ :=
  331962738804897404343592906677974 * 10 ^ 400 +
    83509003475099497233885079137481826412248329168437652950089246369899134812418967 * 10 ^ 320 +
    89600078712030071979570171431047701660199140868799906489545199717645367367434624 * 10 ^ 240 +
    55180956270647125610056352603329432412622890544691321441136201642875370940502863 * 10 ^ 160 +
    84324275911334223666312813428412903767474262213411201570029770572324115486754204 * 10 ^ 80 +
    47120810001733470506924450513123413867732141941377581658780651400232911597731840

/-- The doubled trapezoid sum of all 1411 row bounds is at most the stored total, with weight one at
the two end nodes and two inside. -/
theorem rowBound_sum :
    natSum (1410 + 1) (fun j ↦ trapezoidDouble 1410 j * rowBound j) ≤ rowBoundTotal := by
  cega [fast]

/-- The norm bounds of the factor tables of the stored rows of the profile. -/
noncomputable def profileν (t : ℕ) : ℝ :=
  (normBound t : ℝ) / 2 ^ (120 + normShift 350 t)

/-- The norm bounds of the factor tables of the changes: radial, swirl and pressure within
`2 ^ -120`, polar within `703 · 2 ^ -120`. -/
noncomputable def profileνΔ (t : ℕ) : ℝ :=
  residualNormEta (1 / 2 ^ 120) ((700 + 3) / 2 ^ 120) (1 / 2 ^ 120) (1 / 2 ^ 120) t *
    (deltaBound t : ℝ) / 2 ^ normShift 350 t

/-- Decimal bounds of the node variables. -/
def profileNodeBound (v : ℕ) : ℚ :=
  List.getD
    [101 / 10 ^ 2, 101 / 10 ^ 2, 101 / 10 ^ 2, 101 / 10 ^ 2, 164, 1990, 67400, 2390, 1990, 43300,
     1330000, 53200000, 551 / 10 ^ 1, 1140, 52600, 642, 21100, 575000, 20700000, 257 / 10 ^ 1, 111,
     1650, 119, 119, 1030, 29000, 1290000, 220, 3030, 1120] v 0

/-- Decimal bounds of the errors of the node variables. -/
def profileNodeErr (v : ℕ) : ℚ :=
  List.getD
    [217 / 10 ^ 21, 217 / 10 ^ 21, 217 / 10 ^ 21, 217 / 10 ^ 21, 711 / 10 ^ 19, 862 / 10 ^ 18,
     293 / 10 ^ 16, 104 / 10 ^ 17, 862 / 10 ^ 18, 188 / 10 ^ 16, 576 / 10 ^ 15, 231 / 10 ^ 13,
     239 / 10 ^ 19, 491 / 10 ^ 18, 229 / 10 ^ 16, 279 / 10 ^ 18, 915 / 10 ^ 17, 249 / 10 ^ 15,
     895 / 10 ^ 14, 112 / 10 ^ 19, 478 / 10 ^ 19, 714 / 10 ^ 18, 516 / 10 ^ 19, 516 / 10 ^ 19,
     443 / 10 ^ 18, 126 / 10 ^ 16, 559 / 10 ^ 15, 954 / 10 ^ 19, 132 / 10 ^ 17, 485 / 10 ^ 18] v 0

/-- Every norm bound of the stored rows is nonnegative. -/
theorem profileν_nonneg (t : ℕ) : 0 ≤ profileν t := by unfold profileν; positivity

/-- Every norm bound of the changes is nonnegative. -/
theorem profileνΔ_nonneg (t : ℕ) : 0 ≤ profileνΔ t := by
  unfold profileνΔ residualNormEta
  split_ifs <;> positivity

/-- The row error of the tables is at most `2^-153`. -/
theorem tables_rowErr_le : tables.rowErr ≤ 1 / 2 ^ 153 := by
  change ((350 + 1 : ℕ) : ℝ) * (((2 ^ 19 : ℕ) : ℝ) * 2 ^ 63) / 2 ^ 244 ≤ 1 / 2 ^ 153
  norm_num

-- The bounds below have powers of two with exponents above 256, the default limit up to which
-- `norm_num` evaluates a power. All of them are below 2000.
set_option exponentiation.threshold 2000 in
/-- Each of the 30 bounds of the node variables of the program is at most its stored decimal bound.
-/
theorem profileChainBound_le {v : ℕ} (hv : v < 30) :
    chainBoundOf (1 / 2 ^ 153) profileν profileνΔ v ≤ profileNodeBound v := by
  interval_cases v <;>
    norm_num [chainBoundOf, chainErrOf, profileν, profileνΔ, normBound, deltaBound, normShift,
      residualNormEta, profileNodeBound, Nat.shiftLeft_eq]

set_option exponentiation.threshold 2000 in
/-- Each of the 30 errors of the node variables of the program is at most its stored decimal bound.
-/
theorem profileChainErr_le {v : ℕ} (hv : v < 30) :
    chainErrOf (1 / 2 ^ 153) profileν profileνΔ v ≤ profileNodeErr v := by
  interval_cases v <;>
    norm_num [chainErrOf, profileν, profileνΔ, normBound, deltaBound, normShift,
      residualNormEta, profileNodeErr, Nat.shiftLeft_eq]

/-- Each residual component has polynomial perturbation error at most `968 * (14 / 10 ^ 14)` under
the node bounds of the profile. -/
theorem profilePairPolyErr_le (c : Fin 3) :
    pairPolyErr (residualMonomials c) (chainBoundOf (1 / 2 ^ 153) profileν profileνΔ)
      (chainErrOf (1 / 2 ^ 153) profileν profileνΔ) ≤
      968 * (14 / 10 ^ 14) := by
  refine (pairPolyErr_mono (residualMonomials c)
    (X' := fun v ↦ (profileNodeBound v : ℝ)) (e' := fun v ↦ (profileNodeErr v : ℝ))
    (fun _ _ v _ ↦ chainBoundOf_nonneg (by positivity) profileν_nonneg profileνΔ_nonneg v)
    (fun _ _ v _ ↦ chainErrOf_nonneg (by positivity) profileν_nonneg profileνΔ_nonneg v)
    (fun μ hμ v hv ↦ profileChainBound_le (residualMonomials_vars_lt c μ hμ v hv))
    (fun μ hμ v hv ↦ profileChainErr_le (residualMonomials_vars_lt c μ hμ v hv))).trans ?_
  fin_cases c <;>
    norm_num [pairPolyErr, prodErr, residualMonomials, residualMonomials0, residualMonomials1,
      residualMonomials2, profileNodeBound, profileNodeErr]

/-- The `ℓ¹` norm of each of the 26 factor tables of the stored rows of the November profile is at
most its checked bound `profileν`. -/
theorem profile_l1Norm_factorTable_le {t : ℕ} (ht : t < 26) :
    (factorTable (dataArray 350 700 profileRad) (dataArray 350 (700 + 1) profilePol)
      (dataArray 350 700 profileSw) (dataArray 350 700 profilePr) t).2.2.l1Norm ≤
      profileν t :=
  (l1Norm_factorTable_le profileRadNum_spec profilePolNum_spec ht).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast normBounds_check ⟨t, ht⟩) (by positivity))

/-- The `ℓ¹` norm of each of the 26 factor tables of arrays close to zero (radial, swirl and
pressure within `2^-120`, polar within `703 · 2^-120`) is at most its checked bound `profileνΔ`. -/
theorem profile_l1Norm_factorTable_delta_le {t : ℕ} (ht : t < 26)
    (ΔR ΔS ΔA : Fin 700 → Fin 350 → ℚ) (ΔP : Fin (700 + 1) → Fin 350 → ℚ)
    (hR : ∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hP : ∀ m l, |(ΔP m l : ℝ)| ≤ ((700 : ℕ) + 3) / 2 ^ 120)
    (hS : ∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) (hA : ∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) :
    (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ profileνΔ t := by
  refine (l1Norm_factorTable_delta_le profileRadNum_spec profilePolNum_spec hR
    (by simpa using hP) hS hA ht).trans ?_
  have hη : 0 ≤ residualNormEta (1 / 2 ^ 120) ((700 + 3) / 2 ^ 120) (1 / 2 ^ 120)
      (1 / 2 ^ 120) t := by
    unfold residualNormEta
    split_ifs <;> positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast deltaBounds_check ⟨t, ht⟩) hη) (by positivity)

set_option exponentiation.threshold 2000 in
/-- **The residual energy of the November profile**: the squared residual, integrated over the
sphere and the compactified radius, is at most `ε_U² / 22³`. The kernel has checked the 1411 rows of
the exact rule; the bound that comes out is `2.2583e-15`, against `2.3198e-15`. -/
theorem profile_compactifiedResidualEnergy_le :
    November.profile.compactifiedResidualEnergy ≤ ENNReal.ofReal (epsU ^ 2 / 22 ^ 3) := by
  refine tables_sound.compactifiedResidualEnergy_le_of_rowChecks November.profile
    November.profile_scale (N := 1410) (lit := trigTableLiteral1410) (by norm_num) (by norm_num)
    (words := trigTableWords1410) rfl trigTableWords1410_eq (by norm_num) (by norm_num)
    packedData_profileRad packedData_profilePol packedData_profileSw packedData_profilePr
    (aR := fun m l ↦ Data.value Data.Profile.u1 m l)
    (aS := fun m l ↦ Data.value Data.Profile.u3 m l)
    (aP := fun m l ↦ Data.value Data.Profile.p m l) rfl rfl rfl
    abs_u1_sub_profileRad_le abs_u3_sub_profileSw_le abs_p_sub_profilePr_le profilePol_stencil
    tables_rowErr_le profileν profileνΔ (fun _ ht ↦ profile_l1Norm_factorTable_le ht)
    (fun _ ht ΔR ΔS ΔA ΔP ↦ profile_l1Norm_factorTable_delta_le ht ΔR ΔS ΔA ΔP)
    (δ := 14 / 10 ^ 14) (by norm_num) profilePairPolyErr_le rowBound
    (fun j hj ↦ profileRows_check ⟨j, by omega⟩) rowBound_sum le_rfl ?_
  refine (residualEnergy_final_le (q := 134054 / 10 ^ 13) (by norm_num) ?_ (by norm_num)).trans ?_
  · have hnat : 3141593 * rowBoundTotal * (10 ^ 13) ^ 2 ≤
        134054 ^ 2 * (4000000 * 1410 * (1410 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)) := by
      cega
    rw [div_le_iff₀ (by positivity), div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hnat
  · norm_num [epsU]

/-- **(4.65), p. 42, for the November data**: `‖E^U‖_{L²(ℝ³)} ≤ ε_U = 4.97·10⁻⁶` for the residual
`E^U` of the profile `(Ū, P̄)` of `UP.mat`, 700 radial by 350 angular modes, in the equation of
Assumption 1. -/
theorem profile_residual_le : November.ProfileResidualLe :=
  November.profile_residual_le_of_energy profile_compactifiedResidualEnergy_le

end NavierStokes.Nonuniqueness.Exact.Residual
