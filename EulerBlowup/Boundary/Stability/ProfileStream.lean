/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.TruncatedProfile
public import EulerBlowup.Boundary.LocalTheory.CellStreamLower
public import EulerBlowup.Boundary.Normalization.Scaling

/-!
# The stream functions of the truncated profile

## Motivation

The velocity of the truncated profile in the cylinder comes from a stream function of the cell,
which depends on the scale `C_l`. Does the truncated profile have such a stream function at
every small scale? (step 3 of the Euler outline, Part I (6.64); question `bb-euler`)

## The idea

The truncated profile `ω̄₀ = χ_ν ω̄` of Part I (6.64) is `C⁴` up to the boundary, odd in `x` and
supported in the half-disk `|x| < 2ν`. At a scale `C_l` with `8 C_l ν ≤ 1` its physical
rescaling `ω̄₀(· / C_l)` is supported in the half-disk of radius `2 C_l ν ≤ 1/4 < 1/2` of the cell,
so it has a stream function of the cell at the scale one
(`exists_isRescaledStream_of_contDiffOn_two`), and its dilation is a rescaled stream function of
`ω̄₀` at the scale `C_l` (`exists_isRescaledStream_truncatedProfile`). These are the profile
streams `Ψ̄(t)` of the bootstrap histories. The same dilation gives a rescaled stream at the scale
`C_l` of every `C²` odd source vanishing outside a disc of radius `R` with `C_l R < 1/2`
(`exists_isRescaledStream_of_mul_lt`).

## Main results

* `exists_isRescaledStream_truncatedProfile`: the truncated vorticity has a rescaled stream
  function at every scale `C_l > 0` with `8 C_l ν ≤ 1` (all profiles with `P.Spec`, all
  truncation cutoffs, all `ν > 0`; an existence statement).
* `exists_isRescaledStream_of_mul_lt`: a source of class `C²` within the closed upper
  half-plane, odd in `x` and vanishing outside the disc of radius `R`, has a rescaled stream
  function at every scale `c > 0` with `c R < 1/2` (all such sources).
* `contDiffOn_truncatedProfile_fst`, `contDiffOn_truncatedProfile_snd`: both components of the
  truncated profile are `C⁴` within the closed upper half-plane (all profiles with `P.Spec`,
  all truncation cutoffs, all `ν > 0`).

## Relations

The stream function of the cell at the scale one is
`exists_isRescaledStream_of_contDiffOn_two` (`LocalTheory/CellStreamLower.lean`), and the
dilation is `IsRescaledStream.const_mul_comp_smul` (`Normalization/Scaling.lean`). The cutoff is
smooth by `IsTruncationCutoff.contDiff_truncation`, and the truncated vorticity is odd and
supported in `|x| < 2ν` by `isTangentiallyOdd_truncatedProfile_fst` and
`truncatedProfile_eq_zero` (`TruncatedProfile.lean`).

`WallHistory.lean` uses `exists_isRescaledStream_truncatedProfile` for the profile streams of
the history of a solution. `ScaleContinuity.lean` and `SplitConstruction.lean` use
`exists_isRescaledStream_of_mul_lt`. The two regularity lemmas are used in seven modules each,
among them `OperatorJets.lean`, `ResidualComparison.lean` and `Conclusions.lean`.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The stream functions exist; they are not
given by a formula here.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open scoped ContDiff

set_option linter.missingDocs true

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ}

/-- The truncated vorticity is `C⁴` within the closed upper half-plane. -/
theorem contDiffOn_truncatedProfile_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν) :
    ContDiffOn ℝ 4 (truncatedProfile P χ ν).1 {x | 0 ≤ x 1} :=
  ((hχ.contDiff_truncation hν).of_le (by norm_cast)).contDiffOn.mul
    hP.vorticity_regular.contDiffOn

/-- The truncated temperature is `C⁴` within the closed upper half-plane. -/
theorem contDiffOn_truncatedProfile_snd (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν) :
    ContDiffOn ℝ 4 (truncatedProfile P χ ν).2 {x | 0 ≤ x 1} :=
  ((hχ.contDiff_truncation hν).of_le (by norm_cast)).contDiffOn.mul
    (contDiffOn_const.add hP.temperature_regular.contDiffOn)

/-- **Rescaled streams at small scales.** For `c > 0`, a source `f` of class `C²` within the
closed upper half-plane, odd in `x` there and vanishing there outside the disc of radius `R`, with
`c R < 1/2`, has a rescaled stream function at the scale `c`: the dilated source `f(· / c)`
vanishes outside the disc of radius `c R` of the cell at the scale one
(`exists_isRescaledStream_of_contDiffOn_two`), and the dilation of its stream is a stream at the
scale `c` (`IsRescaledStream.const_mul_comp_smul`). -/
theorem exists_isRescaledStream_of_mul_lt {c R : ℝ} {f : ℝ^2 → ℝ} (hc : 0 < c)
    (hf : ContDiffOn ℝ 2 f {x | 0 ≤ x 1}) (hodd : IsTangentiallyOdd f) (hcR : c * R < 1 / 2)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → f x = 0) :
    ∃ φ : ℝ^2 → ℝ, IsRescaledStream c f φ := by
  set f' : ℝ^2 → ℝ := fun y ↦ f (c⁻¹ • y) with hf'
  have hmaps : MapsTo (fun y : ℝ^2 ↦ c⁻¹ • y) {y | 0 ≤ y 1} {x | 0 ≤ x 1} := fun y hy ↦ by
    simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hy ⊢
    exact mul_nonneg (inv_nonneg.2 hc.le) hy
  have hreg : ContDiffOn ℝ 2 f' {y | 0 ≤ y 1} :=
    hf.comp (contDiff_const_smul c⁻¹).contDiffOn hmaps
  have hodd' : IsTangentiallyOdd f' := fun y hy ↦ by
    have hsm : coordinateReflection (0 : Fin 2) (c⁻¹ • y) =
        c⁻¹ • coordinateReflection (0 : Fin 2) y :=
      (coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).map_smul c⁻¹ y
    simp only [hf']
    rw [← hsm]
    exact hodd _ (by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hc.le) hy)
  have hsupp' : ∀ y : ℝ^2, 0 ≤ y 1 → c * R ≤ ‖y‖ → f' y = 0 := fun y hy hyR ↦ by
    refine hsupp _ (by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hc.le) hy) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith
  obtain ⟨φ, hφ⟩ := exists_isRescaledStream_of_contDiffOn_two hreg hodd' hcR hsupp'
  refine ⟨fun x ↦ 1 / c ^ 2 * φ (c • x), ?_⟩
  have h := hφ.const_mul_comp_smul 1 one_pos hc (one_mul c)
  have heq : (fun x ↦ 1 * f' (c • x)) = f := by
    funext x
    simp only [hf', one_mul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rwa [heq] at h

/-- **The truncated profile has a rescaled stream function at every scale `C_l` with
`8 C_l ν ≤ 1`.** -/
theorem exists_isRescaledStream_truncatedProfile (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) {c : ℝ} (hc : 0 < c) (hcν : 8 * c * ν ≤ 1) :
    ∃ φ : ℝ^2 → ℝ, IsRescaledStream c (truncatedProfile P χ ν).1 φ :=
  exists_isRescaledStream_of_mul_lt hc ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le
    (by norm_num)) (isTangentiallyOdd_truncatedProfile_fst hP) (by nlinarith)
    fun _ _ hx ↦ (truncatedProfile_eq_zero hχ hν hx).1

end Euler.BoundaryBlowup
