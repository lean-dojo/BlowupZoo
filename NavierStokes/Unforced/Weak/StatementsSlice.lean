/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# Statements about one slice of a weak profile

The eight propositions stated here connect one slice of a weak profile with the Hilbert space `X` of
the Fourier realization: how an element of `X` is read as a field, and how a slice becomes an
element of `X`. The first is `Breakdown.WeakProfile.PairingVelocity`: `⟨x, embedX φ⟩ = ∫ v · (-Δφ)`
for every `x` in `X` with velocity `v` and every test field `φ`. Each is proved in the module of the
same name, except `ZeroGradientSix` in `NavierStokes.Unforced.Weak.ZeroGradient`, and all are
hypotheses of `Breakdown.WeakProfile.WeakOrbitOfParts`.

## Motivation

The proof that a weak profile gives an orbit is split into propositions that are proved
separately. This module states the eight that concern a single time slice and the Hilbert space
of the Fourier realization. It serves the breakdown on `ℝ³` from a weak profile
(question `unforced`); the certificate and fractional chains use several of them.

## The idea

Each definition is a proposition, not a proof. The first four say how an element of the
Hilbert space `X` is read as a field: its inner product with a test field is a pairing with its
velocity, its partial derivatives are weak derivatives of its velocity, a field in `L⁶` with
zero weak gradient vanishes, and every slice has an element of `X` with the right gradient.
Some propositions are implications from earlier ones, so that the module that proves them does
not import the proofs of the others.

## Main results

The module contains only definitions.

* **definition** `Breakdown.WeakProfile.PairingVelocity`: `⟨x, embed φ⟩ = ∫ v · (-Δφ)` for every
  `x` in `X` with velocity `v` and every test field `φ`.
* **definition** `Breakdown.WeakProfile.VelocityWeakGradient`: the `j`-th partial derivative of
  `x` is the weak derivative `∂ⱼ` of the velocity of `x`, tested against scalar test functions.
* **definition** `Breakdown.WeakProfile.ZeroGradientSix`: a field in `L⁶` that is orthogonal to
  all derivatives of scalar test functions vanishes almost everywhere.
* **definition** `Breakdown.WeakProfile.GradientFreqTr`: for every slice `(f, g)` there is `x` in
  `X` whose partial derivatives are the columns of `g`.
* **definition** `Breakdown.WeakProfile.SliceEmbedding`: from the four propositions above, every
  slice is the velocity of an element `x` of `X` with `‖x‖² ≤ 3 max(C, 0)`.
* **definition** `Breakdown.WeakProfile.AdvectionByParts`: `∫ ∑ᵢ vᵢ (v · ∂ᵢψ)` equals minus the
  trilinear form of `x`, `x` and `ψ`.
* **definition** `Breakdown.WeakProfile.PairingDilate`,
  `Breakdown.WeakProfile.TrilinearDilate`: the pairing with a test field, and the trilinear
  form on the diagonal, of a dilated element equal those of the element with the test field
  rescaled.

## Relations

Uses the definitions of `NavierStokes.Unforced.Weak.Basic`. Each proposition is proved in the
module of this folder with the same name, except `ZeroGradientSix`, which is proved in
`NavierStokes.Unforced.Weak.ZeroGradient`. The propositions are hypotheses of
`Breakdown.WeakProfile.WeakOrbitOfParts`.

## What stays open

Nothing is claimed: the module has no theorem.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

/-- The proposition that `⟨x, embedX φ⟩ = ∫ v · (-Δφ)` for every `x` in `X` with velocity
`v = velocity x` and every test field `φ`. -/
def PairingVelocity : Prop :=
  ∀ (x : X) (φ : Space → Space), IsTestField φ →
    inner ℝ x (embedX φ) = ∫ y, inner ℝ ((velocity x : Space → Space) y) (negSsp φ y)

/-- The proposition that for every `x` in `X` the `j`-th partial derivative `partialX j x` is the
weak derivative `∂ⱼ` of the velocity of `x`. That is, `∫ φ partialX j x = -∫ ∂ⱼφ velocity x` for
every scalar test function `φ` and every `j`. -/
def VelocityWeakGradient : Prop :=
  ∀ (x : X) (φ : Space → ℝ), IsTestFunction φ → ∀ j : Fin 3,
    ∫ y, φ y • (partialX j x : Space → Space) y =
      -∫ y, fderiv ℝ φ y (unitVector j) • (velocity x : Space → Space) y

/-- The proposition that a field `f` in `L⁶` with `∫ ∂ⱼφ f = 0` for all scalar test functions `φ`
and all `j` vanishes almost everywhere. -/
def ZeroGradientSix : Prop :=
  ∀ f : Space → Space, MemLp f 6 volume →
    (∀ φ : Space → ℝ, IsTestFunction φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) • f y = 0) →
    f =ᵐ[volume] 0

/-- The proposition that for every slice `(f, g)` there is `x` in `X` whose partial derivatives
`partialX j x` equal the columns of `g` almost everywhere. -/
def GradientFreqTr : Prop :=
  ∀ (f : Space → Space) (g : Space → (Space →L[ℝ] Space)) (C : ℝ), IsSlice f g C →
    ∃ x : X, ∀ j, (partialX j x : Space → Space) =ᵐ[volume] gradComponent g j

/-- The proposition that four propositions imply that every slice `(f, g)` with constant `C` is the
velocity of an element `x` of `X` with `‖x‖² ≤ 3 max(C, 0)`. The four are `PairingVelocity`,
`VelocityWeakGradient`, `ZeroGradientSix` and `GradientFreqTr`. The element `x` has `velocity x = f`
and `partialX j x` equal to the `j`-th column of `g`, both almost everywhere. -/
def SliceEmbedding : Prop :=
  PairingVelocity → VelocityWeakGradient → ZeroGradientSix → GradientFreqTr →
  ∀ (f : Space → Space) (g : Space → (Space →L[ℝ] Space)) (C : ℝ), IsSlice f g C →
    ∃ x : X, (velocity x : Space → Space) =ᵐ[volume] f ∧
      (∀ j, (partialX j x : Space → Space) =ᵐ[volume] gradComponent g j) ∧
      ‖x‖ ^ 2 ≤ 3 * max C 0

/-- The proposition that `∫ ∑ᵢ vᵢ (v · ∂ᵢψ) = -trilinear x x ψ` for every `x` in `X` with velocity
`v = velocity x` and every test field `ψ`. -/
def AdvectionByParts : Prop :=
  ∀ (x : X) (ψ : Space → Space), IsTestField ψ →
    ∫ y, ∑ i : Fin 3, (velocity x : Space → Space) y i *
      inner ℝ ((velocity x : Space → Space) y) (fderiv ℝ ψ y (unitVector i)) = -trilinear x x ψ

def PairingDilate : Prop :=
  PairingVelocity → ∀ μ : ℝ, 0 < μ → ∀ (x : X) (φ : Space → Space), IsTestField φ →
    inner ℝ (dilX μ x) (embedX φ) = inner ℝ x (embedX (spaceScale (Real.sqrt μ)⁻¹ φ))

def TrilinearDilate : Prop :=
  VelocityWeakGradient → ∀ μ : ℝ, 0 < μ → ∀ (x : X) (ψ : Space → Space), IsTestField ψ →
    trilinear (dilX μ x) (dilX μ x) ψ = trilinear x x (spaceScale (Real.sqrt μ)⁻¹ ψ)

end Breakdown.WeakProfile
