/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FreqTr.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the free linear problem of the steady certificate

## Motivation

The free problem of the steady fractional certificate is `drift v + (-Δ)^α v = F` for a
divergence-free `F` in `L²`, where the drift is the scaling and rotation term
`(1 - 1/(2α)) v + (1/(2α)) (∇v) y + a ((∇v)(Jy) - Jv)`. This module states its theory:
identities on the Fourier side, uniqueness, bounds, existence, and the compactness needed for
the full linear problem. It serves the step "a certificate gives a weak rotating profile" of
the analogue with fractional dissipation (question `unforced`); the cell layer uses it too.

## The idea

A perturbation is a field of second order `(v, G, H)`; its symbol is the Fourier transform
`secondSymbol H` of minus the trace of `H`, the weak form of `-Δv`. The energy of the gradient
and of the second derivative are integrals of this symbol. Pairing the drift with `-Δv` gives
`(1 - 3/(4α)) ∫ |∇v|²`, a positive multiple because `α > 3/4`, and pairing it with the
fractional power gives a positive multiple of `∫ (2π|ξ|)^{2α-4} |ŝ|²`. These two signs give
uniqueness and the bounds of the free problem.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.SteadyCert.secondSymbol`, `Breakdown.SteadyCert.fieldSymbol`,
  `Breakdown.SteadyCert.freqPow`, `Breakdown.SteadyCert.fullSecondSq`: the transform of
  `-trace H`; the transform of a field (zero if it is not in `L²`); `(2π|ξ|)^s`; the sum of
  the squares of the entries of a second derivative.
* **definition** `Breakdown.SteadyCert.SecondSymbolEnergyStatement`,
  `Breakdown.SteadyCert.WeakPowerSymbolStatement`: the energy identities on the Fourier side;
  the symbol of a weak fractional power is `(2π|ξ|)^{2α-2}` times the symbol of `-Δv`, for
  `1 < α < 3/2`.
* **definition** `Breakdown.SteadyCert.DriftEnergyStatement`,
  `Breakdown.SteadyCert.DriftPowerStatement`: for `1 < α < 5/4` and a drift in `L²`, the
  pairing of the drift with `-trace H` is `(1 - 3/(4α)) ∫ ∑ᵢ |G eᵢ|²`, and its pairing with
  the weak power is `(3/2 - 5/(4α)) ∫ (2π|ξ|)^{2α-4} |ŝ|²`.
* **definition** `Breakdown.SteadyCert.SecondOrderCompleteStatement`,
  `Breakdown.SteadyCert.SecondOrderLinearStatement`: fields of second order are complete for a
  weighted energy and closed under linear combinations.
* **definition** `Breakdown.SteadyCert.FreeUniqueStatement`,
  `Breakdown.SteadyCert.FreeBoundsStatement`, `Breakdown.SteadyCert.FreeExistsStatement`: a
  solution of the free problem with zero right side vanishes; a solution with right side `F`
  has `‖P‖, ‖drift v‖ ≤ ‖F‖` in `L²` and `‖trace H‖ + ‖G‖ ≤ C₀ ‖F‖`; a solution exists for
  every divergence-free `F` in `L²` of the symmetry class.
* **definition** `Breakdown.SteadyCert.InverseSquareBoundStatement`: the inequality of Hardy
  `∫ |v|²/|y|² ≤ 4 ∫ ∑ᵢ |G eᵢ|²`.
* **definition** `Breakdown.SteadyCert.ProfileProductCompactStatement`: products of a bounded
  sequence of fields of second order with a decaying `C¹` field have a subsequence that
  converges in `L²`.
* **general lemma** `Breakdown.SteadyCert.freqPow_two`, `Breakdown.SteadyCert.freqPow_two_nonneg`,
  in the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses the definitions of `NavierStokes.Unforced.FracCert.Defs` and the Fourier
transform on `L²` of `NavierStokes.Unforced.FreqTr.Basic`. The propositions are proved in
`NavierStokes.Unforced.FracCert.SecondSymbol`, `NavierStokes.Unforced.FracCert.PowerSymbol`,
`NavierStokes.Unforced.FracCert.DriftEnergy`, `NavierStokes.Unforced.FracCert.DriftPower`,
`NavierStokes.Unforced.FracCert.SecondOrderComplete`, `NavierStokes.Unforced.FracCert.FreeUnique`,
`NavierStokes.Unforced.FracCert.FreeBounds`, `NavierStokes.Unforced.FracCert.FreeExists`,
`NavierStokes.Unforced.FracCert.InverseSquare` and
`NavierStokes.Unforced.FracCert.ProductCompact`. Fifteen modules import this one, among them
`NavierStokes.Unforced.FracCell.StClauses`.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only defines and
states. -/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

def secondSymbol (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Freq.L2C :=
  Freq.freqTrR (Freq.complexify (Freq.toLpOrZero 2 (negSecondTrace H)))

def fieldSymbol (P : Space → Space) : Freq.L2C := Freq.freqTrR (Freq.complexify (Freq.toLpOrZero 2 P))

def freqPow (s : ℝ) (ξ : Space) : ℝ := (2 * π * ‖ξ‖) ^ s

def fullSecondSq (H : Space →L[ℝ] Space →L[ℝ] Space) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ‖H (unitVector i) (unitVector j)‖ ^ 2

def SecondSymbolEnergyStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    Integrable (fun ξ => ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 / freqPow 2 ξ) ∧
    ∫ y, entrySq (G y) = ∫ ξ, ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 / freqPow 2 ξ ∧
    ∫ y, fullSecondSq (H y) = ∫ ξ, ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 ∧
    ∫ y, ‖secondTrace (H y)‖ ^ 2 = ∫ ξ, ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2

def WeakPowerSymbolStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space), IsSecondOrderField m v G H →
    IsWeakFractionalPower α v P →
    (fieldSymbol P : Space → Coef) =ᵐ[volume]
      fun ξ => freqPow (2 * α - 2) ξ • (secondSymbol H : Space → Coef) ξ

def DriftEnergyStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    MemLp (driftField α a v G) 2 volume →
    l2Pair (driftField α a v G) (negSecondTrace H) = (1 - 3 / (4 * α)) * ∫ y, entrySq (G y)

def DriftPowerStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space), IsSecondOrderField m v G H →
    IsWeakFractionalPower α v P → MemLp (driftField α a v G) 2 volume →
    Integrable (fun ξ => freqPow (2 * α - 4) ξ * ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2) ∧
    l2Pair (driftField α a v G) P =
      (3 / 2 - 5 / (4 * α)) * ∫ ξ, freqPow (2 * α - 4) ξ * ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2

def SecondOrderCompleteStatement : Prop :=
  ∀ (m : ℕ) (w : Space → ℝ) (wmin : ℝ), 0 < wmin → Measurable w → (∀ y, wmin ≤ w y) →
    (∃ wmax : ℝ, ∀ y, w y ≤ wmax) →
    ∀ (v : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
      (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)), (∀ n, IsSecondOrderField m (v n) (G n) (H n)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ n' ≥ N,
        weightedEnergy w (fun y => G n y - G n' y) (fun y => H n y - H n' y) < ε) →
      ∃ (v₀ : Space → Space) (G₀ : Space → (Space →L[ℝ] Space))
        (H₀ : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v₀ G₀ H₀ ∧
        Filter.Tendsto (fun n => weightedEnergy w (fun y => G n y - G₀ y) (fun y => H n y - H₀ y))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => ∫ y, ‖v n y - v₀ y‖ ^ 6) Filter.atTop (nhds 0)

def SecondOrderLinearStatement : Prop :=
  ∀ (m : ℕ) (v u : Space → Space) (G K : Space → (Space →L[ℝ] Space))
    (H L : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (c : ℝ),
    IsSecondOrderField m v G H → IsSecondOrderField m u K L →
    IsSecondOrderField m (fun y => v y + c • u y) (fun y => G y + c • K y) (fun y => H y + c • L y)

def FreeUniqueStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space), IsSecondOrderField m v G H →
    IsWeakFractionalPower α v P → MemLp (driftField α a v G) 2 volume →
    (∀ᵐ y ∂volume, driftField α a v G y + P y = 0) →
    (∀ᵐ y ∂volume, v y = 0) ∧ (∀ᵐ y ∂volume, G y = 0) ∧ (∀ᵐ y ∂volume, H y = 0) ∧ ∀ᵐ y ∂volume, P y = 0

def FreeBoundsStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∃ C₀ : ℝ, ∀ (a : ℝ) (m : ℕ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P F : Space → Space),
    IsSecondOrderField m v G H → IsWeakFractionalPower α v P → MemLp (driftField α a v G) 2 volume →
    MemLp F 2 volume → (∀ᵐ y ∂volume, driftField α a v G y + P y = F y) →
    l2Norm P ≤ l2Norm F ∧ l2Norm (driftField α a v G) ≤ l2Norm F ∧
    (1 - 3 / (4 * α)) * (∫ y, entrySq (G y)) + l2Pair P (negSecondTrace H) = l2Pair F (negSecondTrace H) ∧
    Real.sqrt (∫ y, ‖secondTrace (H y)‖ ^ 2) + Real.sqrt (∫ y, entrySq (G y)) ≤ C₀ * l2Norm F

def FreeExistsStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (F : Space → Space), IsSolenoidalL2 F → IsClassField m F →
    ∃ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
      (P : Space → Space), IsSecondOrderField m v G H ∧ IsWeakFractionalPower α v P ∧
      MemLp (driftField α a v G) 2 volume ∧ ∀ᵐ y ∂volume, driftField α a v G y + P y = F y

/-- The inequality of Hardy as a proposition: `∫ |v|²/|y|² ≤ 4 ∫ entrySq G` for every `v` in `L⁶`
with weak gradient `G` and `entrySq G` integrable. It includes that `|v|²/|y|²` is integrable. -/
def InverseSquareBoundStatement : Prop :=
  ∀ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)), AEStronglyMeasurable v volume →
    MemLp v 6 volume → Integrable (fun y => entrySq (G y)) → IsWeakGradientOf v G →
    Integrable (fun y => ‖v y‖ ^ 2 / ‖y‖ ^ 2) ∧ ∫ y, ‖v y‖ ^ 2 / ‖y‖ ^ 2 ≤ 4 * ∫ y, entrySq (G y)

def ProfileProductCompactStatement : Prop :=
  ∀ (m : ℕ) (W : Space → Space) (C : ℝ), ContDiff ℝ 1 W →
    (∀ y, ‖W y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧ ‖fderiv ℝ W y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ))) →
    ∀ (v : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
      (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (B : ℝ), (∀ n, IsSecondOrderField m (v n) (G n) (H n)) →
      (∀ n, (∫ y, entrySq (G n y)) + (∫ y, ‖secondTrace (H n y)‖ ^ 2) ≤ B) →
      ∃ (φ : ℕ → ℕ) (L : Space → Space), StrictMono φ ∧ MemLp L 2 volume ∧
        Filter.Tendsto (fun n => ∫ y, ‖symProduct W (fun z => fderiv ℝ W z) (v (φ n)) (G (φ n)) y - L y‖ ^ 2)
          Filter.atTop (nhds 0)

end SteadyCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SteadyCert

open MeasureTheory Real LineDeriv in
open scoped ContDiff ENNReal SchwartzMap FourierTransform in
/-- For every `ξ` in `ℝ³`, `freqPow 2 ξ = (2 * π) ^ 2 * ‖ξ‖ ^ 2`, where
`freqPow s ξ = (2 * π * ‖ξ‖) ^ s` with a real exponent `s`. -/
theorem freqPow_two (ξ : Space) : freqPow 2 ξ = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
  unfold freqPow
  rw [Real.rpow_two, mul_pow]

open MeasureTheory Real Set in
open scoped ContDiff ENNReal in
/-- For every `ξ` in `ℝ³`, the weight `freqPow 2 ξ = (2 * π * ‖ξ‖) ^ 2` is nonnegative. -/
theorem freqPow_two_nonneg (ξ : Space) : 0 ≤ freqPow 2 ξ := by
  unfold freqPow
  positivity

end Breakdown.SteadyCert
