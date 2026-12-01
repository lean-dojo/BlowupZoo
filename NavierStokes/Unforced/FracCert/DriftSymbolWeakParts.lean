/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.DriftPower
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the parts of the weak transport identity of the drift field

## Motivation

The weak identity for the Fourier transform of the drift field is proved in steps. This
module states each step as a proposition and defines the adjoint of the drift on test
fields. It serves the analogue with fractional dissipation of the step "a certificate
gives a weak profile" (question `unforced`); the cell layer of the unforced equations also
reaches it.

## The idea

In all statements `(v, G, H)` is a second order field and the test objects are Schwartz
maps. The drift is moved to the test field in physical space, with the adjoint
`A χ = (1 - 2/α) χ - (1/(2α)) (y·∇)χ - a ((e₃×y)·∇)χ + a e₃×χ`. The adjoint in physical
space corresponds to `flowAdjoint α a` on symbols. The field `v` is replaced by `-Δv`
through `∫ v·(-Δφ) = ∫ (-Δv)·φ`. The base of all of it is an integration by parts for a
linear vector field `W y`.

## Main results

The module has only definitions: six propositions and one operator.

* **definition** `Breakdown.SteadyCert.transportAdjoint`: the operator `A` above.
* **definition** `Breakdown.SteadyCert.LinearTransportPairStatement`: for a Schwartz field
  `θ` and a continuous linear map `W`, the three integrands are integrable and
  `∫ G(y)(W y)·θ = -∫ v·(Dθ(y)(W y) + (tr W) θ)`.
* **definition** `Breakdown.SteadyCert.DriftTransportPairingStatement`: for `1 < α < 5/4`
  and `driftField α a v G` in `L²`, `∫ driftField α a v G · χ = ∫ v · A χ`.
* **definition** `Breakdown.SteadyCert.FlowAdjointInverseStatement`: for Schwartz symbols
  with `Φ = flowAdjoint α a ψ`, `Re 𝓕⁻Φ = A (Re 𝓕⁻ψ)` at every point.
* **definition** `Breakdown.SteadyCert.DriftAdjointPhysicalStatement`: under the same
  conditions, `∫ driftField α a v G · Re 𝓕⁻ψ = ∫ v · Re 𝓕⁻Φ`.
* **definition** `Breakdown.SteadyCert.SecondTracePairingStatement`: for a Schwartz field
  `φ`, `∫ v·(-Δφ) = ∫ negSecondTrace H · φ`.
* **definition** `Breakdown.SteadyCert.VelocitySecondPhysicalStatement`: for Schwartz
  symbols with `Φ = (2π|ξ|)² Ψ`, `∫ v · Re 𝓕⁻Φ = ∫ negSecondTrace H · Re 𝓕⁻Ψ`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.DriftPower` for
`Breakdown.SteadyCert.flowAdjoint`. All six propositions are proved or closed in
`NavierStokes.Unforced.FracCert.DriftSymbolWeak`, which derives
`Breakdown.SteadyCert.driftSymbolWeak`. `NavierStokes.Unforced.FracCert.ResidualGradient`
uses `transportAdjoint`.

## What stays open

Nothing is proved here: the module has definitions only. The importing module proves the
propositions without further hypotheses.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal SchwartzMap FourierTransform
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

def DriftAdjointPhysicalStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    MemLp (driftField α a v G) 2 volume → ∀ ψ Φ : 𝓢(Space, Coef),
    (∀ ξ, Φ ξ = flowAdjoint α a ψ ξ) →
    ∫ y, inner ℝ (driftField α a v G y) (Freq.realVec ((𝓕⁻ ψ) y)) =
      ∫ y, inner ℝ (v y) (Freq.realVec ((𝓕⁻ Φ) y))

def VelocitySecondPhysicalStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ Ψ Φ : 𝓢(Space, Coef), (∀ ξ, Φ ξ = freqPow 2 ξ • Ψ ξ) →
    ∫ y, inner ℝ (v y) (Freq.realVec ((𝓕⁻ Φ) y)) =
      ∫ y, inner ℝ (negSecondTrace H y) (Freq.realVec ((𝓕⁻ Ψ) y))

def SecondTracePairingStatement : Prop :=
  ∀ (k : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField k v G H →
    ∀ φ : SchwartzMap Space Space,
    ∫ y, inner ℝ (v y) (Freq.negSsp φ y) = ∫ y, inner ℝ (negSecondTrace H y) (φ y)

def transportAdjoint (α a : ℝ) (χ : Space → Space) (y : Space) : Space :=
  (1 - 4 * (1 / (2 * α))) • χ y - (1 / (2 * α)) • fderiv ℝ χ y y - a • fderiv ℝ χ y (axialTurn y)
    + a • axialTurn (χ y)

def DriftTransportPairingStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    MemLp (driftField α a v G) 2 volume → ∀ χ : 𝓢(Space, Space),
    ∫ y, inner ℝ (driftField α a v G y) (χ y) = ∫ y, inner ℝ (v y) (transportAdjoint α a χ y)

def FlowAdjointInverseStatement : Prop :=
  ∀ (α a : ℝ) (ψ Φ : 𝓢(Space, Coef)), (∀ ξ, Φ ξ = flowAdjoint α a ψ ξ) →
    ∀ y, Freq.realVec ((𝓕⁻ Φ) y) = transportAdjoint α a (fun x => Freq.realVec ((𝓕⁻ ψ) x)) y

def LinearTransportPairStatement : Prop :=
  ∀ (k : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField k v G H →
    ∀ (θ : 𝓢(Space, Space)) (W : Space →L[ℝ] Space),
    Integrable (fun y => inner ℝ (v y) (θ y)) ∧ Integrable (fun y => inner ℝ (G y (W y)) (θ y)) ∧
    Integrable (fun y => inner ℝ (v y) (fderiv ℝ θ y (W y)
      + (∑ j : Fin 3, inner ℝ (W (unitVector j)) (unitVector j)) • θ y)) ∧
    ∫ y, inner ℝ (G y (W y)) (θ y) = -∫ y, inner ℝ (v y) (fderiv ℝ θ y (W y)
      + (∑ j : Fin 3, inner ℝ (W (unitVector j)) (unitVector j)) • θ y)

end SteadyCert

end Breakdown
