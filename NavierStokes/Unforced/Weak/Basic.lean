/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# Definitions for the passage from a weak profile to an orbit

A slice is one time of a weak profile: a field `f` on `ℝ³` with a weak gradient `g` of zero trace,
`∫ |f|⁶ ≤ C` and `∫ |g|² ≤ C`. This is `Breakdown.WeakProfile.IsSlice`, and next to it we define the
physical curve `Breakdown.WeakProfile.physicalCurve`, `t ↦ dilX (1 - t)⁻¹ (x (s₀ - log (1 - t)))`,
the weak rates and the Duhamel expression `Breakdown.WeakProfile.varConst`.
`NavierStokes.Unforced.Weak.StatementsSlice` and `NavierStokes.Unforced.Weak.StatementsTime` state
the passage from a weak profile to an orbit with these definitions.

## Motivation

A weak profile is a family of fields in self-similar variables. The transfer theorem needs an
orbit of the self-similar flow in a Hilbert space. This module fixes the vocabulary of the
passage: slices, the physical curve, the weak rates and the Duhamel expression. It serves the
breakdown on `ℝ³` from a weak profile (question `unforced`); the certificate and fractional
chains reuse the notion of a slice.

## The idea

A slice is one time of a weak profile: a field `f` in `L⁶` with a weak gradient `g` in `L²` of
zero trace. Each slice is an element of the Hilbert space `X` of the Fourier realization, whose
inner product with an embedded test field `φ` is `∫ v · (-Δφ)`. In self-similar variables `σ`
the curve `x(σ)` in `X` corresponds to the curve
`y(t) = D((1 - t)⁻¹) x(s₀ - log(1 - t))` in physical time `t < 1`, where `D` is the dilation. The
weak form of the Navier–Stokes equations for `y`, tested with `φ`, has the rate
`⟨y, embed(-Δφ)⟩ + b(y, y, -Δφ)` with the trilinear form `b`. A curve that satisfies this weak
form is compared with the Duhamel expression
`heat(t - t₀) y(t₀) + ∫ bilin(t - τ)(y(τ), y(τ)) dτ` of the mild framework.

## Main results

Apart from the basic lemmas of its last section, the module contains only definitions.

* **definition** `Breakdown.WeakProfile.IsSlice`: `f` has the weak gradient `g`, the trace of
  `g` vanishes almost everywhere, `∫ |f|⁶ ≤ C` and `∫ |g|² ≤ C`.
* **definition** `Breakdown.WeakProfile.IsSliceCurve`: a curve `x(s)` in `X` whose velocity is
  `W(s)` and whose partial derivatives are the columns of `G(s)` almost everywhere, with
  `‖x(s)‖ ≤ M`.
* **definition** `Breakdown.WeakProfile.physicalCurve`: the curve
  `t ↦ D((1 - t)⁻¹) x(s₀ - log(1 - t))`.
* **definition** `Breakdown.WeakProfile.weakRate`, `Breakdown.WeakProfile.sspRate`: the rates
  `⟨u, embed(-Δφ)⟩ + b(u, u, -Δφ)` for a field `φ`, and `⟨u, h⟩ + b(u, u, velocity(h))` for `h`
  in `X`.
* **definition** `Breakdown.WeakProfile.similarityRate`: the integrand in `σ` of the weak
  profile equations tested with `α(σ) φ(λ y)`, `λ = e^{-(σ-s₀)/2}`.
* **definition** `Breakdown.WeakProfile.IsTensorWeak`: for all smooth `θ` with compact support
  in `(l, r)` and all test fields `φ`, `∫ θ'(t) ⟨y(t), embed φ⟩ dt = ∫ θ(t) weakRate(y(t), φ) dt`.
* **definition** `Breakdown.WeakProfile.IsGoodSet`: a subset `E` of `(l, r)` of full measure such
  that for `s ≤ t` in `E` and all `χ`, `h` in `X` with `h = (-Δ)χ` on the Fourier side,
  `⟨y(t), χ⟩ - ⟨y(s), χ⟩ = -∫ₛᵗ sspRate(y(τ), h) dτ`.
* **definition** `Breakdown.WeakProfile.varConst`: the Duhamel expression of a curve `y` from
  the time `t₀`.
* And 4 further definitions: `Breakdown.WeakProfile.spaceScale`,
  `Breakdown.WeakProfile.gradComponent`, `Breakdown.WeakProfile.similarityScale` and
  `Breakdown.WeakProfile.scaledTest`.
* **general lemma** `Breakdown.WeakProfile.isTestField_scale`, `Breakdown.WeakProfile.scale_pos`,
  `Breakdown.WeakProfile.contDiff_spaceScale`, `Breakdown.WeakProfile.fderiv_spaceScale`, in the
  last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

Uses `NavierStokes.Unforced.Defs` and the Fourier realization of
`NavierStokes.Unforced.FreqTr.Realization`. Imported by
`NavierStokes.Unforced.Weak.StatementsSlice` and `NavierStokes.Unforced.Weak.OrbitBreakdown`;
`Breakdown.WeakProfile.IsSlice` and `Breakdown.WeakProfile.gradComponent` are also used by
modules of the folders `Cert`, `FracCert` and `FracCell`.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed: the module has no other
theorem. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

def spaceScale (b : ℝ) (φ : Space → Space) : Space → Space := fun y => φ (b • y)

def gradComponent (g : Space → (Space →L[ℝ] Space)) (j : Fin 3) : Space → Space :=
  fun y => g y (unitVector j)

def similarityScale (s₀ σ : ℝ) : ℝ := Real.exp (-(σ - s₀) / 2)

/-- The physical curve `t ↦ dilX (1 - t)⁻¹ (x (s₀ - log (1 - t)))` of a curve `x` in `X` in
self-similar time. -/
def physicalCurve (x : ℝ → X) (s₀ t : ℝ) : X := dilX (1 - t)⁻¹ (x (s₀ - Real.log (1 - t)))

def scaledTest (α : ℝ → ℝ) (s₀ : ℝ) (φ : Space → Space) : ℝ → Space → Space :=
  fun σ y => (α σ * similarityScale s₀ σ ^ 2) • negSsp φ (similarityScale s₀ σ • y)

def weakRate (u : X) (φ : Space → Space) : ℝ :=
  inner ℝ u (embedX (negSsp φ)) + trilinear u u (negSsp φ)

def sspRate (u h : X) : ℝ := inner ℝ u h + trilinear u u (velocity h)

/-- The rate `-α'(σ) ⟨x σ, embedX φ_λ⟩ + α(σ) weakRate (x σ) φ_λ`, with `φ_λ(y) = φ(λ y)` and
`λ = e^(-(σ-s₀)/2)`. It is the integrand in `σ` of the weak profile equations tested with
`α(σ) φ(λ y)`. -/
def similarityRate (x : ℝ → X) (α : ℝ → ℝ) (s₀ : ℝ) (φ : Space → Space) (σ : ℝ) : ℝ :=
  -deriv α σ * inner ℝ (x σ) (embedX (spaceScale (similarityScale s₀ σ) φ)) +
    α σ * weakRate (x σ) (spaceScale (similarityScale s₀ σ) φ)

/-- The Duhamel expression `heatX (t - t₀) (y t₀) + ∫ τ in t₀..t, bilinX (t - τ) (y τ) (y τ)` of a
curve `y` in `X` from the time `t₀`. -/
def varConst (y : ℝ → X) (t₀ t : ℝ) : X :=
  heatX (t - t₀) (y t₀) + ∫ τ in t₀..t, bilinX (t - τ) (y τ) (y τ)

/-- `f` has the weak gradient `g`, the trace of `g` vanishes almost everywhere, `∫ |f|⁶ ≤ C` and
`∫ |g|² ≤ C`. -/
structure IsSlice (f : Space → Space) (g : Space → (Space →L[ℝ] Space)) (C : ℝ) : Prop where
  grad : IsWeakGradient f g
  div : ∀ᵐ y, ∑ i : Fin 3, (g y (unitVector i)) i = 0
  six : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 6) ≤ ENNReal.ofReal C
  two : ∫⁻ y, ENNReal.ofReal (‖g y‖ ^ 2) ≤ ENNReal.ofReal C

/-- A curve `x(s)` in `X` whose velocity is `W(s)` and whose partial derivatives are the columns of
`G(s)` almost everywhere, with `‖x(s)‖ ≤ M`. -/
structure IsSliceCurve (x : ℝ → X) (W : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (M : ℝ) : Prop where
  vel : ∀ s, (velocity (x s) : Space → Space) =ᵐ[volume] W s
  part : ∀ s j, (partialX j (x s) : Space → Space) =ᵐ[volume] gradComponent (G s) j
  bound : ∀ s, ‖x s‖ ≤ M

/-- The curve `y` in `X` is a weak solution on `(l, r)`, tested with a function of time times a test
field. That is, for all smooth `θ` with compact support in `(l, r)` and all test fields `φ`,
`∫ θ'(t) ⟨y(t), embedX φ⟩ dt = ∫ θ(t) weakRate (y t) φ dt`. -/
def IsTensorWeak (y : ℝ → X) (l r : ℝ) : Prop :=
  ∀ (θ : ℝ → ℝ) (φ : Space → Space), ContDiff ℝ ∞ θ → HasCompactSupport θ →
    tsupport θ ⊆ Ioo l r → IsTestField φ →
      ∫ t, deriv θ t * inner ℝ (y t) (embedX φ) = ∫ t, θ t * weakRate (y t) φ

/-- A subset `E` of `(l, r)` of full measure between any two times of which the curve `y` satisfies
the weak equation in integrated form. For `s ≤ t` in `E` and all `χ`, `h` in `X` with `IsSspOf χ h`
(`h = (-Δ)χ` on the Fourier side), `τ ↦ sspRate (y τ) h` is integrable on `[s, t]` and
`⟨y(t), χ⟩ - ⟨y(s), χ⟩ = -∫ₛᵗ sspRate (y τ) h dτ`. -/
structure IsGoodSet (y : ℝ → X) (l r : ℝ) (E : Set ℝ) : Prop where
  sub : E ⊆ Ioo l r
  null : volume (Ioo l r \ E) = 0
  weak : ∀ s ∈ E, ∀ t ∈ E, s ≤ t → ∀ χ h : X, IsSspOf χ h →
    IntervalIntegrable (fun τ => sspRate (y τ) h) volume s t ∧
      inner ℝ (y t) χ - inner ℝ (y s) χ = -∫ τ in s..t, sspRate (y τ) h

end Breakdown.WeakProfile

/-! ### Lemmas shared by several modules -/

namespace Breakdown.WeakProfile

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- If a field `f` on `ℝ³` is smooth, then for every real `b` the field
`spaceScale b f = fun y => f (b • y)` is smooth. -/
theorem contDiff_spaceScale {f : Space → Space} (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    ContDiff ℝ ∞ (spaceScale b f) :=
  hf.comp (contDiff_id.const_smul b)

/-- For a differentiable field `f` on `ℝ³`, a real `b` and `y`, `v` in `ℝ³`,
`fderiv ℝ (spaceScale b f) y v = b • fderiv ℝ f (b • y) v`. By the chain rule. -/
theorem fderiv_spaceScale {f : Breakdown.Space → Breakdown.Space} (hf : Differentiable ℝ f) (b : ℝ)
    (y v : Breakdown.Space) : fderiv ℝ (spaceScale b f) y v = b • fderiv ℝ f (b • y) v := by
  have h : HasFDerivAt (fun z : Breakdown.Space => f (b • z))
      ((fderiv ℝ f (b • y)).comp (b • ContinuousLinearMap.id ℝ Breakdown.Space)) y :=
    (hf (b • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul b)
  rw [show spaceScale b f = fun z : Breakdown.Space => f (b • z) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]

/-- For all real `s₀` and `σ`, `0 < similarityScale s₀ σ`, where
`similarityScale s₀ σ = exp (-(σ - s₀) / 2)`. -/
theorem scale_pos (s₀ σ : ℝ) : 0 < similarityScale s₀ σ := Real.exp_pos _

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- If `φ` is a test field on `ℝ³` and `b ≠ 0`, then `spaceScale b φ` is a test field.
Smoothness and compact support pass to the composition with `y ↦ b • y`, and the divergence
of the scaled field at `y` is `b` times the divergence of `φ` at `b • y`. -/
theorem isTestField_scale {φ : Space → Space} (hφ : IsTestField φ) {b : ℝ}
    (hb : b ≠ 0) : IsTestField (spaceScale b φ) := by
  refine ⟨contDiff_spaceScale hφ.1 b, hφ.2.1.comp_smul hb, fun y => ?_⟩
  have hdf : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have h0 := hφ.2.2 (b • y)
  simp only [divergenceAt] at h0 ⊢
  simp only [fderiv_spaceScale hdf, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0,
    mul_zero]

end Breakdown.WeakProfile
