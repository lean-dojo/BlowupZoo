/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StFree
public import NavierStokes.Unforced.Frac.StRealize
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the symbol of the weak fractional power

## Motivation

The identity for the Fourier symbol of a weak fractional power is proved in several modules.
This module states the steps as propositions, so that each proof module imports the statements
and not the other proofs. It serves the linear estimates of the steady certificate in the
analogue with fractional dissipation (question `unforced`); the cell chain reaches it too.

## The idea

A band symbol is a smooth symbol `m : ℝ³ → ℂ³` with compact support that vanishes near zero
and satisfies `m(-ξ) = conj m(ξ)`; unlike a nice symbol it need not be orthogonal to `ξ`. Its
field is a Schwartz field. The propositions say how weak objects pair with Schwartz fields and
with fields of band symbols, and that band symbols determine a symbol.

## Main results

The module has definitions only.

* **definition** `Breakdown.SteadyCert.IsBandSymbol`: the class of band symbols.
* **definition** `Breakdown.SteadyCert.RapidWeakPowerStatement`,
  `Breakdown.SteadyCert.BandWeakPowerStatement`: for `1 < α < 3/2`, a measurable `v` in `L⁶`
  and a weak fractional power `P` of `v`, `∫ ⟨P, φ⟩ = ∫ ⟨v, (-Δ)^α φ⟩` for every Schwartz field
  `φ`; and for the field of every band symbol.
* **definition** `Breakdown.SteadyCert.RapidSecondPairStatement`,
  `Breakdown.SteadyCert.BandSecondPairStatement`: for a field of second order `(v, G, H)`,
  `∫ ⟨v, -Δφ⟩ = ∫ ⟨-trace H, φ⟩` for every Schwartz field `φ`; and, for a band symbol `m`,
  `∫ ⟨v, -Δ(field m)⟩` is the pairing of the symbol of `-trace H` with `m`.
* **definition** `Breakdown.SteadyCert.BandPairStatement`: for `F` in `L²` and a band symbol
  `m`, `∫ ⟨F, field m⟩ = ∫ ⟨F̂, m⟩`.
* **definition** `Breakdown.SteadyCert.BandScaleStatement`,
  `Breakdown.SteadyCert.BandPowerTraceStatement`: a band symbol times `(2π|ξ|)^s`, `s > 0`, is
  a band symbol; for `1 < α < 3/2` the fractional power of the field of `m` is `-Δ` of the
  field of `(2π|ξ|)^{2α-2} m`.
* **definition** `Breakdown.SteadyCert.SymbolConjSymStatement`,
  `Breakdown.SteadyCert.BandUniqueStatement`: the symbol of a real field has the symmetry
  `F̂(-ξ) = conj F̂(ξ)` almost everywhere; two locally integrable symbols with this symmetry
  and the same pairings with all band symbols are equal almost everywhere.

## Relations

The module uses `secondSymbol`, `fieldSymbol` and `freqPow` of
`NavierStokes.Unforced.FracCert.StFree` and `Breakdown.Freq.niceField` of
`NavierStokes.Unforced.Frac.StRealize`. The propositions are proved in
`NavierStokes.Unforced.FracCert.PowerSymbol`, `NavierStokes.Unforced.FracCert.PowerSymbolRapid`
and `NavierStokes.Unforced.FracCert.SecondPairRapid`.

## What stays open

Nothing is claimed here: the module only states propositions. The modules named above prove
all ten.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

def IsBandSymbol (m : Space → Coef) : Prop :=
  ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧ (∃ r > 0, ∀ ξ : Space, ‖ξ‖ < r → m ξ = 0) ∧
    ∀ ξ, m (-ξ) = Freq.conjVec (m ξ)

def RapidWeakPowerStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ v P : Space → Space, AEStronglyMeasurable v volume →
    MemLp v 6 volume → IsWeakFractionalPower α v P → ∀ φ : SchwartzMap Space Space,
    ∫ y, inner ℝ (P y) (φ y) = ∫ y, inner ℝ (v y) (fractionalPowerAt α φ y)

def RapidSecondPairStatement : Prop :=
  ∀ (k : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField k v G H →
    ∀ φ : SchwartzMap Space Space,
    ∫ y, inner ℝ (v y) (Freq.negSsp φ y) = ∫ y, inner ℝ (negSecondTrace H y) (φ y)

def BandWeakPowerStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ v P : Space → Space, AEStronglyMeasurable v volume →
    MemLp v 6 volume → IsWeakFractionalPower α v P → ∀ m, IsBandSymbol m →
    ∫ y, inner ℝ (P y) (Freq.niceField m y) = ∫ y, inner ℝ (v y) (fractionalPowerAt α (Freq.niceField m) y)

def BandSecondPairStatement : Prop :=
  ∀ (k : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField k v G H →
    ∀ m, IsBandSymbol m →
    ∫ y, inner ℝ (v y) (Freq.negSsp (Freq.niceField m) y) =
      ∫ ξ, inner ℝ ((secondSymbol H : Space → Coef) ξ) (m ξ)

def BandPairStatement : Prop :=
  ∀ F : Space → Space, MemLp F 2 volume → ∀ m, IsBandSymbol m →
    ∫ y, inner ℝ (F y) (Freq.niceField m y) = ∫ ξ, inner ℝ ((fieldSymbol F : Space → Coef) ξ) (m ξ)

def BandScaleStatement : Prop :=
  ∀ s : ℝ, 0 < s → ∀ m, IsBandSymbol m → IsBandSymbol (fun ξ => freqPow s ξ • m ξ)

def BandPowerTraceStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ m, IsBandSymbol m →
    fractionalPowerAt α (Freq.niceField m) = Freq.negSsp (Freq.niceField (fun ξ => freqPow (2 * α - 2) ξ • m ξ))

def SymbolConjSymStatement : Prop :=
  ∀ F : Space → Space, ∀ᵐ ξ ∂volume,
    (fieldSymbol F : Space → Coef) (-ξ) = Freq.conjVec ((fieldSymbol F : Space → Coef) ξ)

def BandUniqueStatement : Prop :=
  ∀ g₁ g₂ : Space → Coef, LocallyIntegrable g₁ volume → LocallyIntegrable g₂ volume →
    (∀ᵐ ξ ∂volume, g₁ (-ξ) = Freq.conjVec (g₁ ξ)) → (∀ᵐ ξ ∂volume, g₂ (-ξ) = Freq.conjVec (g₂ ξ)) →
    (∀ m, IsBandSymbol m → ∫ ξ, inner ℝ (g₁ ξ) (m ξ) = ∫ ξ, inner ℝ (g₂ ξ) (m ξ)) →
    g₁ =ᵐ[volume] g₂

end SteadyCert

end Breakdown
