/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms0
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms1
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms2
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms3
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms4
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms5
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms6
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms7
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms8
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualDeltas
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406
public import NavierStokes.Nonuniqueness.Profile.ResidualNodes
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.RefinedResidualProgram -- shake: keep

/-!
# The residual energy of the refined candidate

The residual certificate applied to the refined candidate with `M = 1200`, `N = 2406` nodes
intervals in `β` and `612` in `θ`: the checked data rows, the `2407` row checks, the norm
bounds of the factor tables, the decimal node bounds `refinedNodeBound` and errors
`refinedNodeErr`, the perturbation bound `δ = 1.4e-13` and the final inequality give
the compactified residual energy at most `ε_U² / 22³` with `ε_U = 7 / 5000000`
(`refinedCandidate_compactifiedResidualEnergy_le`), hence the Euclidean bound of the frozen
stationary residual (`SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert`) and its
pairing with zero-boundary fields (`abs_integral_inner_frozenStationaryResidual_le`). The
certified energy is `1.531e-16` against `1.841e-16`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis CAS.Numerics CompactifiedTrig

/-- The trapezoid sum of the stored row bounds. -/
def refinedRowBoundTotal : ℕ :=
  16668826402445037760040363722342 * 10 ^ 400 +
    528762013743464493601553014363951828116187820984137640977250931584633519129883 * 10 ^ 320 +
    88347487626586426650019997261603750993843447017201026134472383901757721938231295 * 10 ^ 240 +
    74488190374373248932033270148008329848882369452373185423963426325334090802668393 * 10 ^ 160 +
    54172712738149940855716413785234956321452690526011852348859583470706547303649365 * 10 ^ 80 +
    968653520113128266052982969090629694333579367726711488067763810777984890044416

/-- The doubled trapezoid sum of all 2407 residual row bounds is at most the stored total, with
weight one at the endpoints and two in the interior. -/
theorem refinedRowBound_sum :
    natSum (2406 + 1) (fun j ↦ trapezoidDouble 2406 j * refinedRowBound j) ≤
      refinedRowBoundTotal := by
  cega [fast]

/-- The norm bounds of the factor tables of the refined rows. -/
noncomputable def refinedν (t : ℕ) : ℝ :=
  (refinedNormBound t : ℝ) / 2 ^ (120 + residualNormShift t)

/-- The norm bounds of the factor tables of the changes: radial, swirl and pressure within
`2 ^ -120`, polar within `1203 · 2 ^ -120`. -/
noncomputable def refinedνΔ (t : ℕ) : ℝ :=
  residualNormEta (1 / 2 ^ 120) ((1200 + 3) / 2 ^ 120) (1 / 2 ^ 120) (1 / 2 ^ 120) t *
    (refinedDeltaBound t : ℝ) / 2 ^ residualNormShift t

/-- Decimal bounds of the node variables. -/
def refinedNodeBound (v : ℕ) : ℚ :=
  List.getD
    [101 / 10 ^ 2, 101 / 10 ^ 2, 101 / 10 ^ 2, 101 / 10 ^ 2, 164, 1990, 67400, 2390, 1990, 43300,
     1330000, 53200000, 551 / 10 ^ 1, 1140, 52600, 642, 21100, 575000, 20700000, 257 / 10 ^ 1, 111,
     1650, 119, 119, 1030, 29000, 1290000, 220, 3030, 1120] v 0

/-- Decimal bounds of the node errors. -/
def refinedNodeErr (v : ℕ) : ℚ :=
  List.getD
    [217 / 10 ^ 21, 217 / 10 ^ 21, 217 / 10 ^ 21, 217 / 10 ^ 21, 711 / 10 ^ 19, 862 / 10 ^ 18,
     293 / 10 ^ 16, 104 / 10 ^ 17, 862 / 10 ^ 18, 188 / 10 ^ 16, 576 / 10 ^ 15, 231 / 10 ^ 13,
     239 / 10 ^ 19, 491 / 10 ^ 18, 229 / 10 ^ 16, 279 / 10 ^ 18, 915 / 10 ^ 17, 249 / 10 ^ 15,
     895 / 10 ^ 14, 112 / 10 ^ 19, 478 / 10 ^ 19, 714 / 10 ^ 18, 516 / 10 ^ 19, 516 / 10 ^ 19,
     443 / 10 ^ 18, 126 / 10 ^ 16, 559 / 10 ^ 15, 954 / 10 ^ 19, 132 / 10 ^ 17, 485 / 10 ^ 18] v 0

/-- Every refined factor norm budget is nonnegative. -/
theorem refinedν_nonneg (t : ℕ) : 0 ≤ refinedν t := by unfold refinedν; positivity

/-- Every refined coefficient-perturbation norm budget is nonnegative. -/
theorem refinedνΔ_nonneg (t : ℕ) : 0 ≤ refinedνΔ t := by
  unfold refinedνΔ residualNormEta
  split_ifs <;> positivity

set_option exponentiation.threshold 1024 in
/-- Each of the 30 propagated residual-node magnitude bounds is at most its stored decimal
budget. -/
theorem refinedChainBound_le {v : ℕ} (hv : v < 30) :
    chainBound refinedν refinedνΔ v ≤ refinedNodeBound v := by
  interval_cases v <;>
    norm_num [chainBound, chainErr, refinedν, refinedνΔ, refinedNormBound, refinedDeltaBound,
      residualNormShift, residualNormEta, refinedNodeBound, Nat.shiftLeft_eq]

set_option exponentiation.threshold 1024 in
/-- Each of the 30 propagated residual-node error bounds is at most its stored decimal budget. -/
theorem refinedChainErr_le {v : ℕ} (hv : v < 30) :
    chainErr refinedν refinedνΔ v ≤ refinedNodeErr v := by
  interval_cases v <;>
    norm_num [chainErr, refinedν, refinedνΔ, refinedNormBound, refinedDeltaBound,
      residualNormShift, residualNormEta, refinedNodeErr, Nat.shiftLeft_eq]

/-- Each residual component has polynomial perturbation error at most `968 * 14/10^14` under the
refined node budgets. -/
theorem refinedPairPolyErr_le (c : Fin 3) :
    pairPolyErr (residualMonomials c) (chainBound refinedν refinedνΔ)
      (chainErr refinedν refinedνΔ) ≤
      968 * (14 / 10 ^ 14) := by
  refine (pairPolyErr_mono (residualMonomials c) (X' := fun v ↦ (refinedNodeBound v : ℝ))
    (e' := fun v ↦ (refinedNodeErr v : ℝ))
    (fun _ _ v _ ↦ chainBound_nonneg refinedν_nonneg refinedνΔ_nonneg v)
    (fun _ _ v _ ↦ chainErr_nonneg refinedν_nonneg refinedνΔ_nonneg v)
    (fun μ hμ v hv ↦ refinedChainBound_le (residualMonomials_vars_lt c μ hμ v hv))
    (fun μ hμ v hv ↦ refinedChainErr_le (residualMonomials_vars_lt c μ hμ v hv))).trans ?_
  fin_cases c <;>
    norm_num [pairPolyErr, prodErr, residualMonomials, residualMonomials0, residualMonomials1,
      residualMonomials2, refinedNodeBound, refinedNodeErr]

set_option exponentiation.threshold 2000 in
/-- **The residual energy of the refined candidate.** -/
theorem refinedCandidate_compactifiedResidualEnergy_le :
    refinedCandidate.compactifiedResidualEnergy ≤
      ENNReal.ofReal (Nonuniqueness.Frozen.residualEnergyBound : ℝ) := by
  have hν : ∀ t < 26, (residualFactorTable (rowArray 1200 refinedRadialRow)
      (rowArray (1200 + 1) refinedPolarRow) (rowArray 1200 refinedSwirlRow)
      (rowArray 1200 refinedPressureRow) t).2.2.l1Norm ≤ refinedν t := fun t ht ↦
    (l1Norm_residualFactorTable_le ht).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast forall_of_rangeAll (show RangeAll _ 0 (12 + 14) from rangeAll_append
        (rangeAll_append (rangeAll_append refinedNormBounds_range0 refinedNormBounds_range1)
          (rangeAll_append refinedNormBounds_range2 refinedNormBounds_range3))
        (rangeAll_append (rangeAll_append refinedNormBounds_range4 refinedNormBounds_range5)
          (rangeAll_append refinedNormBounds_range6
            (rangeAll_append refinedNormBounds_range7 refinedNormBounds_range8)))) ⟨t, ht⟩)
      (by positivity))
  have hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin 1200 → Fin 150 → ℚ)
      (ΔP : Fin (1200 + 1) → Fin 150 → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (∀ m l, |(ΔP m l : ℝ)| ≤ ((1200 : ℕ) + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ refinedνΔ t := by
    intro t ht ΔR ΔS ΔA ΔP hR hP hS hA
    refine (l1Norm_residualFactorTable_delta_le hR (by simpa using hP) hS hA ht).trans ?_
    have hη : 0 ≤ residualNormEta (1 / 2 ^ 120) ((1200 + 3) / 2 ^ 120) (1 / 2 ^ 120)
        (1 / 2 ^ 120) t := by
      unfold residualNormEta
      split_ifs <;> positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast forall_of_rangeAll refinedDeltaBounds_check ⟨t, ht⟩) hη) (by positivity)
  refine compactifiedResidualEnergy_le_of_residualRowChecks refinedCandidate refinedCandidate_scale
    (N := 2406) (lit := trigTableLiteral2406) (by norm_num) (words := trigTableWords2406)
    trigTableWords2406_eq_ofPacked trigTableWords2406_eq (by norm_num) (by norm_num)
    packedRows_refinedRadialRow packedRows_refinedPolarRow packedRows_refinedSwirlRow
    packedRows_refinedPressureRow (aR := fun m l ↦ publishedCoefficient refinedRadialWords m l)
    (aS := fun m l ↦ publishedCoefficient refinedSwirlWords m l)
    (aP := fun m l ↦ publishedCoefficient refinedPressureWords m l) rfl rfl rfl
    abs_refinedRadial_sub_rowArray_le abs_refinedSwirl_sub_rowArray_le
    abs_refinedPressure_sub_rowArray_le refinedPolarRows_stencil refinedν refinedνΔ hν hΔ
    (δ := 14 / 10 ^ 14) (by norm_num) refinedPairPolyErr_le refinedRowBound
    (fun j hj ↦ refinedResidualRows_check ⟨j, by omega⟩) refinedRowBound_sum le_rfl ?_
  refine (residualEnergy_final_le (q := 349046 / 10 ^ 14) (by norm_num) ?_ (by norm_num)).trans ?_
  · have hnat : 3141593 * refinedRowBoundTotal * (10 ^ 14) ^ 2 ≤
        349046 ^ 2 * (4000000 * 2406 * (612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)) := by
      decide +kernel
    rw [div_le_iff₀ (by positivity), div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hnat
  · norm_num [Nonuniqueness.Frozen.residualEnergyBound, Nonuniqueness.Frozen.epsU]

end NavierStokes.SpectralProfile

namespace NavierStokes

open Nonuniqueness MeasureTheory

/-- **The frozen stationary residual is small in the Euclidean volume.** -/
theorem SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert :
    (∫⁻ x, ENNReal.ofReal (‖frozenStationaryResidual x‖ ^ 2)) ≤
      ENNReal.ofReal ((Frozen.epsU : ℝ) ^ 2) :=
  lintegral_sq_frozenStationaryResidual_le_of_energy (by
    rw [frozenCandidate_eq]
    exact SpectralProfile.refinedCandidate_compactifiedResidualEnergy_le)

end NavierStokes

namespace NavierStokes.Nonuniqueness

open MeasureTheory SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace

/-- The pairing of the frozen stationary residual with zero-boundary fields on a bounded open
set. -/
theorem abs_integral_inner_frozenStationaryResidual_le {Ω : Set (ℝ^3)}
    (v : H¹₀(Ω; ℝ^3)) :
    |∫ x in Ω, ⟪frozenStationaryResidual x,
        (ZeroBoundaryVectorSpace.toLp v : ℝ^3 → ℝ^3) x⟫_ℝ| ≤
      (Frozen.epsU : ℝ) * ‖ZeroBoundaryVectorSpace.toLp v‖ :=
  abs_integral_inner_frozenStationaryResidual_le_of_lintegral
    SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert v

end NavierStokes.Nonuniqueness
