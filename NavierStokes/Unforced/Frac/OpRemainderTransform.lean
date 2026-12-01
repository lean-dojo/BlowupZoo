/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSymbol
public import PDE.Analysis.Complex.Definitions

/-!
# The Fourier transform of the second-order remainder of a Schwartz field

## Motivation

To find the symbol of `(-Δ)^α` one takes the Fourier transform in `x` under the integral over
the increment `z`. This module computes the transform of the integrand for a fixed `z`. It
serves the symbol of the operator, in the analogue with fractional dissipation
(question `unforced`). The cell layer of the unforced equations also reaches it.

## The idea

The remainder is `φ(x + z) - φ(x) - ∂_z φ(x) - ½ ∂_z∂_z φ(x)`. On the Fourier side a
translation by `z` multiplies by `e^{2πi z·ξ}` and a derivative in the direction `z`
multiplies by `2πi z·ξ`. So the transform of the remainder is the transform of `φ` times
`e^{2πi z·ξ} - 1 - 2πi z·ξ + 2π²(z·ξ)²`, which is `phaseRemainder ξ z`. The proof lifts the
real field to a complex Schwartz map and uses the rules of Mathlib for the transform of a
translate and of a directional derivative.

## Main results

* **all** `Breakdown.remainderTransform`: `RemainderTransformStatement`: for a Schwartz field
  `φ` and all `z`, `ξ`, the Fourier transform of `x ↦ secondOrderRemainder φ x z`
  (complexified) at `ξ` is `phaseRemainder ξ z` times the transform of `φ` at `ξ`.
* **definition** `Breakdown.FracInternal.RemainderTransform.lift`: a real Schwartz field as a
  Schwartz map with values in `ℂ³`.
* **general lemma** `Breakdown.FracInternal.RemainderTransform.pointwise`: the complexified
  remainder is `lift φ (x + z)` minus the value at `x` of
  `lift φ + ∂_z (lift φ) + ½ ∂_z ∂_z (lift φ)`.
* **general lemma** `Breakdown.FracInternal.RemainderTransform.transform_translate`,
  `Breakdown.FracInternal.RemainderTransform.transform_deriv_apply`: the transform of a
  translate and of a directional derivative of a Schwartz map.
* **general lemma** `Breakdown.FracInternal.RemainderTransform.scalar_identity`: the algebraic
  identity that collects the three multipliers into `phaseRemainder ξ z`.

The other 6 public declarations are rewriting lemmas for `lift` and its derivatives and the
transform of the combination `S + ∂_z S + ½ ∂_z ∂_z S`.

## Relations

`Breakdown.RemainderTransformStatement` and `Breakdown.phaseRemainder` are defined in
`NavierStokes.Unforced.Frac.StSymbol`. The theorem is used by
`NavierStokes.Unforced.Frac.OpExports`, where it is a hypothesis of
`Breakdown.symbolExchange_of`.

## What stays open

Nothing: the identity is proved for all Schwartz fields.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Real LineDeriv FourierTransform SchwartzMap
open scoped RealInnerProductSpace

noncomputable section

namespace Breakdown

namespace FracInternal.RemainderTransform

def lift (φ : 𝓢(Space, Space)) : 𝓢(Space, Coef) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Freq.complexifyVec φ

theorem lift_apply (φ : 𝓢(Space, Space)) (x : Space) :
    lift φ x = Freq.complexifyVec (φ x) := rfl

theorem coe_lift (φ : 𝓢(Space, Space)) : (⇑(lift φ)) = Freq.complexifyVec ∘ ⇑φ := rfl

theorem fderiv_lift (φ : 𝓢(Space, Space)) (x z : Space) :
    fderiv ℝ (lift φ) x z = Freq.complexifyVec (fderiv ℝ φ x z) := by
  rw [coe_lift, ((Freq.complexifyVec.hasFDerivAt).comp x (φ.differentiableAt.hasFDerivAt)).fderiv]
  rfl

theorem iteratedFDeriv_lift (φ : 𝓢(Space, Space)) (x z : Space) :
    iteratedFDeriv ℝ 2 (lift φ) x ![z, z] =
      Freq.complexifyVec (iteratedFDeriv ℝ 2 φ x ![z, z]) := by
  rw [coe_lift, Freq.complexifyVec.iteratedFDeriv_comp_left (f := ⇑φ) (φ.smooth ⊤).contDiffAt
    (WithTop.coe_le_coe.2 le_top)]
  rfl

theorem second_eq (S : 𝓢(Space, Coef)) (x z : Space) :
    (∂_{z} (∂_{z} S)) x = iteratedFDeriv ℝ 2 S x ![z, z] := by
  rw [← iteratedLineDerivOp_eq_iteratedFDeriv]
  simp [iteratedLineDerivOp_succ_left]

theorem pointwise (φ : 𝓢(Space, Space)) (x z : Space) :
    Freq.complexifyVec (secondOrderRemainder φ x z) =
      lift φ (x + z) - (lift φ + ∂_{z} (lift φ) + (1 / 2 : ℝ) • ∂_{z} (∂_{z} (lift φ))) x := by
  rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply, second_eq,
    iteratedFDeriv_lift, lineDerivOp_apply_eq_fderiv, fderiv_lift, lift_apply, lift_apply]
  simp only [secondOrderRemainder, map_sub, map_smul]
  abel

theorem transform_translate (S : 𝓢(Space, Coef)) (z ξ : Space) :
    𝓕 (fun x => S (x + z)) ξ = 𝐞 (⟪z, ξ⟫) • 𝓕 (⇑S) ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ Space) (⇑S) z) ξ
  exact h

theorem transform_deriv_apply (S : 𝓢(Space, Coef)) (z ξ : Space) :
    𝓕 (⇑(∂_{z} S : 𝓢(Space, Coef))) ξ = (2 * π * Complex.I) • (⟪ξ, z⟫ • 𝓕 (⇑S) ξ) := by
  have : (inner ℝ · z).HasTemperateGrowth := ((innerSL ℝ).flip z).hasTemperateGrowth
  rw [← fourier_coe, fourier_lineDerivOp_eq, _root_.smul_apply, smulLeftCLM_apply_apply this,
    fourier_coe]

theorem transform_lincomb (S : 𝓢(Space, Coef)) (z ξ : Space) :
    𝓕 (⇑(S + ∂_{z} S + (1 / 2 : ℝ) • ∂_{z} (∂_{z} S))) ξ =
      𝓕 (⇑S) ξ + (2 * π * Complex.I) • (⟪ξ, z⟫ • 𝓕 (⇑S) ξ) +
        (1 / 2 : ℝ) • ((2 * π * Complex.I) • (⟪ξ, z⟫ • ((2 * π * Complex.I) • (⟪ξ, z⟫ • 𝓕 (⇑S) ξ)))) := by
  rw [← fourier_coe, FourierAdd.fourier_add, FourierAdd.fourier_add, FourierSMul.fourier_smul]
  simp only [_root_.add_apply, _root_.smul_apply, fourier_coe, transform_deriv_apply]

theorem scalar_identity (ξ z : Space) (v : Coef) :
    𝐞 (⟪z, ξ⟫) • v - (v + (2 * π * Complex.I) • (⟪ξ, z⟫ • v) +
      (1 / 2 : ℝ) • ((2 * π * Complex.I) • (⟪ξ, z⟫ • ((2 * π * Complex.I) • (⟪ξ, z⟫ • v))))) =
    phaseRemainder ξ z • v := by
  have hc : 𝐞 (⟪z, ξ⟫) • v - (v + (2 * π * Complex.I) • (⟪ξ, z⟫ • v) +
      (1 / 2 : ℝ) • ((2 * π * Complex.I) • (⟪ξ, z⟫ • ((2 * π * Complex.I) • (⟪ξ, z⟫ • v))))) =
      ((𝐞 (⟪z, ξ⟫) : ℂ) - 1 - (2 * π * Complex.I) * (⟪ξ, z⟫ : ℂ) -
        (1 / 2 : ℂ) * ((2 * π * Complex.I) * (⟪ξ, z⟫ : ℂ)) ^ 2) • v := by
    rw [Circle.smul_def]
    simp only [← Complex.coe_smul, smul_smul]
    push_cast
    module
  rw [hc]
  congr 1
  rw [Real.fourierChar_apply]
  unfold phaseRemainder
  rw [real_inner_comm ξ z]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end FracInternal.RemainderTransform

open FracInternal.RemainderTransform in
theorem remainderTransform : RemainderTransformStatement := by
  intro φ z ξ
  have hf : (fun x => Freq.complexifyVec (secondOrderRemainder φ x z)) =
      fun x => lift φ (x + z) -
        (lift φ + ∂_{z} (lift φ) + (1 / 2 : ℝ) • ∂_{z} (∂_{z} (lift φ))) x :=
    funext fun x => pointwise φ x z
  have h1 : Integrable (fun x => lift φ (x + z)) := (lift φ).integrable.comp_add_right z
  have h2 : Integrable
      ⇑(lift φ + ∂_{z} (lift φ) + (1 / 2 : ℝ) • ∂_{z} (∂_{z} (lift φ)) : 𝓢(Space, Coef)) :=
    SchwartzMap.integrable _
  have hS : (fun x => Freq.complexifyVec (φ x)) = ⇑(lift φ) := rfl
  rw [hf, hS, Real.fourier_eq]
  simp_rw [smul_sub]
  rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 h1)
    ((Real.fourierIntegral_convergent_iff ξ).2 h2), ← Real.fourier_eq, ← Real.fourier_eq,
    transform_translate, transform_lincomb, scalar_identity]

end Breakdown
