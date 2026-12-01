/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Normalization
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.UnitProjection
import CAS.Numerics.Tactic

/-!
# The eigenvalue correction of the November eigenpair: (4.66) and (4.67) from one bound

## Motivation

Assumption 1 of arXiv:2509.25116v3 (p. 6) says that the orthogonality `⟨E^v, v̄⟩ = 0` "is
satisfied upon a possible modification of `λ̄`", and Section 4.5.1 (p. 42) then prints two numbers
for the modified pair: `‖E^v‖ ≤ 4.81·10⁻⁶` ((4.66)) and `λ̄ ≤ -0.1131` ((4.67)). How many
numbers does a computation have to certify for these two, and for the orthogonality?

## The idea

One. Let `E_raw` be the residual of the normalized candidate at the raw eigenvalue `λ_raw` of
the authors' file. The corrected eigenvalue is `λ̄ = λ_raw + ⟨E_raw, v̄⟩`, and the corrected
residual is `E^v = E_raw - ⟨E_raw, v̄⟩ v̄`, the projection of `E_raw` off the unit vector `v̄`.
So `E^v` is orthogonal to `v̄`, `‖E^v‖ ≤ ‖E_raw‖`, and `|λ̄ - λ_raw| ≤ ‖E_raw‖`. If
`‖E_raw‖ ≤ ε_v = 4.81·10⁻⁶`, then (4.66) holds and
`λ̄ ≤ -0.1131624892… + 4.81·10⁻⁶ < -0.1131`, which is (4.67). This is how Step 2 of the authors'
computation reads its own output: it integrates the residual at the raw eigenvalue and uses
that the corrected one is not larger.

## Main results

All for the November data (one example).

* `November.rawResidual`, `November.RawResidualBound`: `E_raw`, and the statement
  `‖E_raw‖_{L²} ≤ ε_v` that a certificate has to prove.
* `November.eigenResidual_lambdaBar`: `E^v = E_raw - ⟨E_raw, v̄⟩ v̄`.
* `November.rawEigenvalue_eq`: `λ_raw = -4077108353970909 / 2^55`, the stored word.
* `November.rawEigenvalue_add_epsV_le`: `λ_raw + ε_v ≤ -0.1131`, read off the stored word.
* `November.orthogonal`: `⟨E^v, v̄⟩ = 0`, with no hypothesis.
* `November.eigenpair_residual_le_of_raw`, `November.eigenvalue_le_of_raw`: (4.66) and (4.67) from
  `RawResidualBound` alone.

## Relations

The projection facts are `PDE.Analysis.integral_inner_sub_integral_smul`,
`eLpNorm_sub_integral_smul_le` and `abs_integral_inner_le_eLpNorm` (`Upstream/`). The pointwise
identity is `November.eigenResidual_add`. That `v̄` and `E_raw` are in `L²` and that
`‖v̄‖_{L²} = 1` are `November.memLp_vbar`, `memLp_eigenResidual` and `eLpNorm_vbar` of
`Candidates/Normalization.lean`.

## What stays open

`RawResidualBound` itself is not proved here. Its certificate is the family
`ExactCert/EigenResidual`: `EigenResidual.rawResidualBound_of_rowChecks` proves it from the
2009 row checks of the kernel, and the last module of the family states
`EigenResidual.eigenpair_residual_le` and `eigenvalue_le` with no hypothesis. The authors' check of
the corrected eigenvalue is sharper (`-0.1131623`); the printed (4.67) needs only what is proved
here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory CAS.Numerics
open scoped ENNReal RealInnerProductSpace

/-- The residual `E_raw` of the normalized November eigenpair at the raw eigenvalue of the
authors' file, before the correction of the eigenvalue. -/
abbrev rawResidual : ℝ^3 → ℝ^3 := eigenResidual vbar qbar rawEigenvalue

/-- **The one bound behind (4.66) and (4.67)**: `‖E_raw‖_{L²(ℝ³)} ≤ ε_v = 4.81·10⁻⁶`, for the
residual at the raw eigenvalue. Step 2 of the authors' computation bounds this norm. -/
def RawResidualBound : Prop := eLpNorm rawResidual 2 volume ≤ ENNReal.ofReal epsV

/-- **The corrected residual is the raw residual without its component along `v̄`**:
`E^v = E_raw - ⟨E_raw, v̄⟩ v̄`, by the definition of `λ̄`. -/
theorem eigenResidual_lambdaBar : eigenResidual vbar qbar lambdaBar =
    fun x ↦ rawResidual x - (∫ y, ⟪rawResidual y, vbar y⟫) • vbar x :=
  funext fun x ↦ eigenResidual_add vbar qbar rawEigenvalue _ x

/-- The raw eigenvalue of `up_eig.mat` is exactly `-4077108353970909 / 2⁵⁵ = -0.11316248921…`:
the kernel reads the stored word. -/
theorem rawEigenvalue_eq : rawEigenvalue = -4077108353970909 / 2 ^ 55 := by
  have h : binary64DyadicValue Data.Eigenpair.eigenvalue = -4077108353970909 / 2 ^ 55 := by
    cega
  rw [rawEigenvalue, h]
  norm_num

/-- `λ_raw + ε_v ≤ -0.1131`, from the value of the raw eigenvalue. -/
theorem rawEigenvalue_add_epsV_le : rawEigenvalue + epsV ≤ -(1131 / 10000) := by
  rw [rawEigenvalue_eq, epsV]
  norm_num

/-- **The orthogonality of Assumption 1**: `⟨E^v, v̄⟩ = 0` for the corrected eigenvalue. The
corrected residual is the raw one without its component along the unit field `v̄`. -/
theorem orthogonal : ∫ x, ⟪eigenResidual vbar qbar lambdaBar x, vbar x⟫ = 0 := by
  rw [eigenResidual_lambdaBar]
  exact PDE.Analysis.integral_inner_sub_integral_smul (memLp_eigenResidual rawEigenvalue)
    memLp_vbar eLpNorm_vbar

/-- **(4.66) from the raw residual**: the corrected residual is not larger than the raw one, so
`‖E_raw‖ ≤ ε_v` gives `‖E^v‖ ≤ ε_v`. -/
theorem eigenpair_residual_le_of_raw (h : RawResidualBound) : EigenpairResidualLe := by
  rw [EigenpairResidualLe, eigenResidual_lambdaBar]
  exact (PDE.Analysis.eLpNorm_sub_integral_smul_le (memLp_eigenResidual rawEigenvalue)
    memLp_vbar eLpNorm_vbar).trans h

/-- **(4.67) from the raw residual**: `λ̄ = λ_raw + ⟨E_raw, v̄⟩ ≤ λ_raw + ‖E_raw‖ ≤
λ_raw + ε_v ≤ -0.1131`. -/
theorem eigenvalue_le_of_raw (h : RawResidualBound) : EigenvalueLe := by
  have h1 := (le_abs_self _).trans (PDE.Analysis.abs_integral_inner_le_eLpNorm
    (memLp_eigenResidual rawEigenvalue) memLp_vbar eLpNorm_vbar)
  have h2 : (eLpNorm rawResidual 2 volume).toReal ≤ epsV :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num [epsV]) h
  have h3 := rawEigenvalue_add_epsV_le
  rw [EigenvalueLe, lambdaBar]
  linarith

end NavierStokes.Nonuniqueness.Exact.November
