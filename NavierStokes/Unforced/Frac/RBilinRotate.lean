/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.FreqTr.BilinRotate
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear term of the fractional realization commutes with rotations

## Motivation

The orbit of a rotating profile is periodic only up to a rotation about the axis. The
transfer theorem therefore needs an isometry of `Freq.X` that commutes with the heat flow,
the bilinear term and the dilation. This module proves the part for the bilinear term. It
serves the realization of the fractional equations, in the analogue with fractional
dissipation (question `unforced`).

## The idea

`rotX R` acts on a field by `f ↦ R f(R⁻¹ ·)`. The multiplier
`2π|ξ| e^{-τ(2π|ξ|)^{2α}}` is radial, so the test operator `fracPhiX α τ` commutes with the
rotation. The trilinear form is invariant when its three arguments are rotated together.
So the form `fracBilinForm α τ` is invariant, and since `rotX R` is an isometry of `X`, the
operator defined by duality commutes with it.

## Main results

* **all** `Breakdown.Freq.fracBilinRotate`: `FracBilinExists α` implies `FracBilinRotate α`:
  for every linear isometry `R` of `ℝ³`, `τ` and `u`, `v` in `X`,
  `rotX R (fracBilinX α τ u v) = fracBilinX α τ (rotX R u) (rotX R v)`. The hypothesis
  `FracRotationAlgebra α` of the theorem is not used.

The 4 private declarations are the rule for a radial multiplier under a rotation, the
invariance of `fracPhiFactor`, and the rules for `fracPhiX` and for the form.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StRealize`; the module uses
`NavierStokes.Unforced.FreqTr.BilinRotate`. The theorem is used by
`NavierStokes.Unforced.Frac.RExports` for `Breakdown.Freq.fracFramework_holds`.

## What stays open

Nothing beyond `Breakdown.Freq.FracBilinExists`, which `Breakdown.Freq.fracBilin_holds`
proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

open Internal.BilinRotate

private theorem radialOp_rot (c : Space → ℝ) (hc : ∀ (R : Space ≃ₗᵢ[ℝ] Space) ξ, c (R.symm ξ) = c ξ)
    (R : Space ≃ₗᵢ[ℝ] Space) (g : L2C) :
    fieldOp id (fun ξ => c ξ • ContinuousLinearMap.id ℝ Coef) (rotL2 R g) =
      rotL2 R (fieldOp id (fun ξ => c ξ • ContinuousLinearMap.id ℝ Coef) g) := by
  by_cases h : ∃ T, IsRealizedBy T id (fun ξ => c ξ • ContinuousLinearMap.id ℝ Coef)
  · have e : fieldOp id (fun ξ => c ξ • ContinuousLinearMap.id ℝ Coef) = h.choose := dite_eq_left h
    have hs := h.choose_spec
    rw [e]
    apply Lp.ext
    filter_upwards [hs (rotL2 R g), rotL2_ae Breakdown.Freq.fieldOpRealized R g,
      rotL2_ae Breakdown.Freq.fieldOpRealized R (h.choose g), ae_comp_symm R (hs g)] with ξ h1 h2 h4 h5
    rw [h1, h4, id, h2, h5]
    simp [hc R ξ, map_smul]
  · have e : fieldOp id (fun ξ => c ξ • ContinuousLinearMap.id ℝ Coef) = 0 := dite_eq_right h
    rw [e]
    simp

private theorem fracPhiFactor_rot (α τ : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (ξ : Space) :
    fracPhiFactor α τ (R.symm ξ) = fracPhiFactor α τ ξ := by
  simp [fracPhiFactor]

private theorem fracPhiX_rot (α τ : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (ψ : X) :
    (fracPhiX α τ (rotX R ψ) : Space → Space) =ᵐ[volume]
      pushForward R (fracPhiX α τ ψ : Space → Space) := by
  have e : fracPhiX α τ (rotX R ψ) = toPhys (rotL2 R
      (fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef) (ψ : L2C))) := by
    rw [← radialOp_rot (fracPhiFactor α τ) (fracPhiFactor_rot α τ) R]
    simp only [fracPhiX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      (rotation_holds R).1 ψ]
  rw [e]
  exact toPhys_rotL2 Breakdown.Freq.fieldOpRealized R _

private theorem fracBilinForm_rot (α τ : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (u v ψ : X) :
    fracBilinForm α τ (rotX R u) (rotX R v) (rotX R ψ) = fracBilinForm α τ u v ψ := by
  unfold fracBilinForm
  rw [trilinear_congr _ _ (fracPhiX_rot α τ R ψ), trilinear_congr _ _ (fracPhiX_rot α τ R ψ),
    trilinear_rot rotation_holds Breakdown.Freq.fieldOpRealized velocityCov_holds.1,
    trilinear_rot rotation_holds Breakdown.Freq.fieldOpRealized velocityCov_holds.1]

theorem fracBilinRotate (α : ℝ) (h1 : FracBilinExists α) (_h2 : FracRotationAlgebra α) :
    FracBilinRotate α := by
  intro R τ u v
  by_cases hτ : 0 < τ
  · have h : 0 < τ ∧ ∃ B, FracBilinSpec α τ B := ⟨hτ, h1 τ hτ⟩
    have hs : FracBilinSpec α τ (fracBilinX α τ) := by
      have e : fracBilinX α τ = h.2.choose := dite_eq_left h
      rw [e]
      exact h.2.choose_spec
    refine ext_inner_right ℝ fun ψ => ?_
    obtain ⟨φ, rfl⟩ : ∃ φ, rotX R φ = ψ := ⟨(rotX R).symm ψ, (rotX R).apply_symm_apply ψ⟩
    rw [LinearIsometryEquiv.inner_map_map, hs, hs, fracBilinForm_rot]
  · have h0 : fracBilinX α τ = 0 := dite_eq_right (fun h => hτ h.1)
    simp [h0]

end Breakdown.Freq
