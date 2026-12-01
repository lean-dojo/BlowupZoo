/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsSlice
public import PDE.Analysis.Complex.Definitions

/-!
# Statements about the curve of slices in time

The twelve propositions stated here follow the curve of embedded slices in time: that it is
measurable, that in physical time it is a weak solution, and that at almost every time it equals its
Duhamel expression. The last is `Breakdown.WeakProfile.MildFromGood`: a continuous Duhamel
expression that agrees with the curve on a set of times of full measure is a mild solution. Each is
proved in the module of the same name, and all are hypotheses of
`Breakdown.WeakProfile.WeakOrbitOfParts`.

## Motivation

The proof that a weak profile gives an orbit is split into propositions that are proved
separately. This module states the twelve that concern the dependence on time: measurability,
the change to physical time, and the passage from the weak form to the Duhamel formula. It
serves the breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

Each definition is a proposition, not a proof. They follow the argument in order. The curve of
embedded slices is measurable. The weak profile equations, tested with scaled test fields,
give an identity for the curve. In physical time the curve is a weak solution. A weak solution
has a set of good times of full measure. On good times it equals its Duhamel expression, first
tested against the heat flow of an element and then as an identity in the Hilbert space. The
Duhamel expression is continuous and is a mild solution.

## Main results

The module contains only definitions.

* **definition** `Breakdown.WeakProfile.SliceMeasurable`: a curve of slices of a jointly
  measurable profile is measurable.
* **definition** `Breakdown.WeakProfile.SimilarityIdentity`: for a curve of slices that
  satisfies the weak profile equations, the similarity rate is integrable in `σ` with integral
  zero.
* **definition** `Breakdown.WeakProfile.PhysicalIdentity`: under that identity the physical
  curve is a weak solution on `(-1, 1)`.
* **definition** `Breakdown.WeakProfile.ConstOfWeakDeriv`: if `∫ θ' a = ∫ θ b` for all test
  functions `θ` on `(l, r)`, then `a = c - ∫ₗᵗ b` almost everywhere.
* **definition** `Breakdown.WeakProfile.GoodTimes`: a bounded measurable weak solution has a good
  set of times.
* **definition** `Breakdown.WeakProfile.VarConstInner`, `Breakdown.WeakProfile.VarConstGood`: on
  good times `t₀ ≤ t`, the Duhamel formula holds after pairing with `heat(ε) ψ` for every `ε > 0`
  and `ψ`, and then as an identity in `X`.
* **definition** `Breakdown.WeakProfile.ContinuousVarConst`: the Duhamel expression of a bounded
  measurable curve is continuous on `[t₀, r)`.
* **definition** `Breakdown.WeakProfile.MildFromGood`: a continuous Duhamel expression that
  agrees with the curve on a set of full measure is a mild solution.
* And 3 further definitions: `Breakdown.WeakProfile.ScaledTestField`,
  `Breakdown.WeakProfile.SliceIntegrand` and `Breakdown.WeakProfile.BilinIntegrable`.

## Relations

Uses the propositions of `NavierStokes.Unforced.Weak.StatementsSlice`. Each proposition is
proved in the module of this folder with the same name. The propositions are hypotheses of
`Breakdown.WeakProfile.WeakOrbitOfParts` in `NavierStokes.Unforced.Weak.StatementsOrbit`.

## What stays open

Nothing is claimed: the module has no theorem.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

/-- The proposition that, if `PairingVelocity` holds, a curve of slices `x` of a jointly measurable
profile `W` is measurable. That is, `IsSliceCurve x W G M` and `(s, y) ↦ W s y` measurable up to a
null set imply that `x` is measurable up to a null set as a curve in `X`. `PairingVelocity` says
that `⟨x, embedX φ⟩ = ∫ v · (-Δφ)` for `x` in `X` with velocity `v` and every test field `φ`. -/
def SliceMeasurable : Prop :=
  PairingVelocity →
  ∀ (x : ℝ → X) (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (M : ℝ),
    IsSliceCurve x W G M → AEStronglyMeasurable (fun z : ℝ × Space => W z.1 z.2) volume →
    AEStronglyMeasurable x volume

def ScaledTestField : Prop :=
  ∀ (α : ℝ → ℝ) (s₀ : ℝ) (φ : Space → Space), ContDiff ℝ ∞ α → HasCompactSupport α →
    IsTestField φ → IsSpaceTimeTestField (scaledTest α s₀ φ)

def SliceIntegrand : Prop :=
  PairingVelocity → AdvectionByParts →
  ∀ (w : X) (f : Space → Space) (g : Space → (Space →L[ℝ] Space)) (C : ℝ), IsSlice f g C →
    (velocity w : Space → Space) =ᵐ[volume] f →
    (∀ j, (partialX j w : Space → Space) =ᵐ[volume] gradComponent g j) →
    ∀ (α : ℝ → ℝ) (s₀ σ : ℝ) (φ : Space → Space), ContDiff ℝ ∞ α → HasCompactSupport α →
      IsTestField φ →
      ∫ y, weakSimilarityIntegrand (fun _ => f) (fun _ => g) (scaledTest α s₀ φ) (σ, y) =
        similarityRate (fun _ => w) α s₀ φ σ

/-- The proposition that, under four propositions, a curve of slices that satisfies the weak profile
equations has similarity rates of integral zero. The four are `SliceIntegrand`, `ScaledTestField`,
`PairingVelocity` and `AdvectionByParts`. For `IsSliceCurve x W G M` with every `(W s, G s)` a slice
and `weakSimilarityIntegrand W G φ` integrable with integral zero for all space-time test fields
`φ`, `σ ↦ similarityRate x α s₀ φ σ` is integrable with integral zero, for all smooth `α` with
compact support and all test fields `φ`. -/
def SimilarityIdentity : Prop :=
  SliceIntegrand → ScaledTestField → PairingVelocity → AdvectionByParts →
  ∀ (x : ℝ → X) (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (M C : ℝ),
    IsSliceCurve x W G M → (∀ s, IsSlice (W s) (G s) C) →
    (∀ φ, IsSpaceTimeTestField φ →
      Integrable (weakSimilarityIntegrand W G φ) ∧ ∫ z, weakSimilarityIntegrand W G φ z = 0) →
    ∀ (α : ℝ → ℝ) (s₀ : ℝ) (φ : Space → Space), ContDiff ℝ ∞ α → HasCompactSupport α →
      IsTestField φ →
      Integrable (similarityRate x α s₀ φ) ∧ ∫ σ, similarityRate x α s₀ φ σ = 0

/-- The proposition that, under `PairingDilate` and `TrilinearDilate`, a curve `x` whose similarity
rates have integral zero is a weak solution in physical time. That is, if `‖x σ‖ ≤ M` for all `σ`,
`x` is measurable up to a null set, and `σ ↦ similarityRate x α s₀ φ σ` is integrable with integral
zero for all smooth `α` with compact support and all test fields `φ`, then
`IsTensorWeak (physicalCurve x s₀) (-1) 1`. `PairingDilate` and `TrilinearDilate` say that the
pairing with a test field and the trilinear form on the diagonal of a dilated element equal those of
the element with the test field rescaled. -/
def PhysicalIdentity : Prop :=
  PairingDilate → TrilinearDilate →
  ∀ (x : ℝ → X) (M s₀ : ℝ), (∀ σ, ‖x σ‖ ≤ M) → AEStronglyMeasurable x volume →
    (∀ (α : ℝ → ℝ) (φ : Space → Space), ContDiff ℝ ∞ α → HasCompactSupport α → IsTestField φ →
      Integrable (similarityRate x α s₀ φ) ∧ ∫ σ, similarityRate x α s₀ φ σ = 0) →
    IsTensorWeak (physicalCurve x s₀) (-1) 1

/-- The proposition that a function on `(l, r)` with an integrable weak derivative is a primitive of
it up to a constant, almost everywhere. For `l < r` and `a`, `b` integrable on `(l, r)`, if
`∫ θ' a = ∫ θ b` for all smooth `θ` with compact support in `(l, r)`, there is `c` with
`a t = c - ∫ₗᵗ b` for almost every `t` in `(l, r)`. -/
def ConstOfWeakDeriv : Prop :=
  ∀ (a b : ℝ → ℝ) (l r : ℝ), l < r → IntegrableOn a (Ioo l r) → IntegrableOn b (Ioo l r) →
    (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo l r →
      ∫ t, deriv θ t * a t = ∫ t, θ t * b t) →
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo l r)), a t = c - ∫ τ in l..t, b τ

/-- The proposition that, if `ConstOfWeakDeriv` holds, a bounded measurable weak solution `y` on
`(l, r)` has a good set of times. That is, for `l < r`, `‖y t‖ ≤ M` on `(l, r)`, `y` measurable up
to a null set there and `IsTensorWeak y l r`, there is `E` with `IsGoodSet y l r E`: a set of full
measure in `(l, r)` between any two times of which the integrated weak form holds.
`ConstOfWeakDeriv` says that `∫ θ' a = ∫ θ b` for all test functions `θ` on `(l, r)` gives
`a = c - ∫ₗᵗ b` almost everywhere. -/
def GoodTimes : Prop :=
  ConstOfWeakDeriv →
  ∀ (y : ℝ → X) (l r M : ℝ), l < r → (∀ t ∈ Ioo l r, ‖y t‖ ≤ M) →
    AEStronglyMeasurable y (volume.restrict (Ioo l r)) → IsTensorWeak y l r →
    ∃ E, IsGoodSet y l r E

def BilinIntegrable : Prop :=
  ∀ (y : ℝ → X) (l r M : ℝ), (∀ t ∈ Ioo l r, ‖y t‖ ≤ M) →
    AEStronglyMeasurable y (volume.restrict (Ioo l r)) →
    ∀ t₀ t ε : ℝ, l < t₀ → t₀ ≤ t → t < r → 0 ≤ ε →
      IntervalIntegrable (fun τ => bilinX (t - τ + ε) (y τ) (y τ)) volume t₀ t

def VarConstInner : Prop :=
  BilinIntegrable →
  ∀ (y : ℝ → X) (l r M : ℝ) (E : Set ℝ), (∀ t ∈ Ioo l r, ‖y t‖ ≤ M) →
    AEStronglyMeasurable y (volume.restrict (Ioo l r)) → IsGoodSet y l r E →
    ∀ t₀ ∈ E, ∀ t ∈ E, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ∀ ψ : X,
      inner ℝ (y t) (heatX ε ψ) = inner ℝ (y t₀) (heatX (t - t₀ + ε) ψ) +
        ∫ τ in t₀..t, inner ℝ (bilinX (t - τ + ε) (y τ) (y τ)) ψ

def VarConstGood : Prop :=
  BilinIntegrable → VarConstInner →
  ∀ (y : ℝ → X) (l r M : ℝ) (E : Set ℝ), (∀ t ∈ Ioo l r, ‖y t‖ ≤ M) →
    AEStronglyMeasurable y (volume.restrict (Ioo l r)) → IsGoodSet y l r E →
    ∀ t₀ ∈ E, ∀ t ∈ E, t₀ ≤ t → varConst y t₀ t = y t

/-- The proposition that, if `BilinIntegrable` holds, the Duhamel expression of a bounded measurable
curve is continuous on `[t₀, r)`. That is, if `‖y t‖ ≤ M` on `(l, r)` and `y` is measurable up to a
null set there, then `varConst y t₀` is continuous on `[t₀, r)` for every `t₀` in `(l, r)`.
`BilinIntegrable` says that `τ ↦ bilinX (t - τ + ε) (y τ) (y τ)` is integrable on `[t₀, t]` for such
`y`, `l < t₀ ≤ t < r` and `ε ≥ 0`. -/
def ContinuousVarConst : Prop :=
  BilinIntegrable →
  ∀ (y : ℝ → X) (l r M : ℝ), (∀ t ∈ Ioo l r, ‖y t‖ ≤ M) →
    AEStronglyMeasurable y (volume.restrict (Ioo l r)) →
    ∀ t₀ ∈ Ioo l r, ContinuousOn (varConst y t₀) (Ico t₀ r)

/-- The proposition that, if `BilinIntegrable` holds, a continuous Duhamel expression that agrees
with its curve on a set of full measure is a mild solution. Let `y` be bounded on `(l, r)` and
measurable up to a null set, `E` of full measure in `(l, r)` and `t₀` in `(l, r)`, with
`varConst y t₀` continuous on `[t₀, r)` and equal to `y` at `t ≥ t₀` in `E`. Then
`IsMildX (varConst y t₀) a b` for all `t₀ ≤ a < b < r`, and `BilinIntegrable` says that
`τ ↦ bilinX (t - τ + ε) (y τ) (y τ)` is integrable on `[t₀, t]` for `ε ≥ 0`. -/
def MildFromGood : Prop :=
  BilinIntegrable →
  ∀ (y : ℝ → X) (l r M t₀ : ℝ) (E : Set ℝ), (∀ t ∈ Ioo l r, ‖y t‖ ≤ M) →
    AEStronglyMeasurable y (volume.restrict (Ioo l r)) → E ⊆ Ioo l r →
    volume (Ioo l r \ E) = 0 → t₀ ∈ Ioo l r → ContinuousOn (varConst y t₀) (Ico t₀ r) →
    (∀ t ∈ E, t₀ ≤ t → varConst y t₀ t = y t) →
    ∀ a b, t₀ ≤ a → a < b → b < r → IsMildX (varConst y t₀) a b

end Breakdown.WeakProfile
