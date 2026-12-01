/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StDecay
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the parts of the pairing of the far field operator with a nice field

## Motivation

The pairing of `T(V ⊗ V)` with a nice field is a Duhamel integral of the trilinear form.
The proof moves the heat kernel to the test field and then integrates by parts. This
module states the four parts as propositions. It serves the analogue with fractional
dissipation of the step "a weak profile is a profile" (question `unforced`).

## The idea

`heatDivConv α t F` is the fractional heat flow at the time `t` applied to the Leray
projection of the divergence of the tensor `F`. Against a nice field `χ`, which is
divergence free, the projection drops out and the kernel acts on `χ` as the derivative of
the heat flow `heatField α t χ`. This gives the pairing in terms of `F` and of
`∂_k (heatField α t χ)_j`. For `F = V ⊗ V` the same expression is the trilinear form of
`U` after an integration by parts.

## Main results

The module has only definitions: four propositions.

* **definition** `Breakdown.FracCert.KernelTransposeStatement`: for `1 < α < 5/4`,
  `0 < t < 1`, a nice field `χ`, indices `j`, `k` and a point `z`,
  `∑ᵢ ∫ Re (projDivKernel α t i j k (y - z)) χᵢ(y) dy = -∂_k (heatField α t χ)_j(z)`.
* **definition** `Breakdown.FracCert.HeatDivTransposeStatement`: for a bounded continuous
  tensor `F` and a nice `χ`,
  `∫ heatDivConv α t F · χ = -∑_jk ∫ F_jk ∂_k (heatField α t χ)_j`.
* **definition** `Breakdown.FracCert.TrilinearByPartsStatement`: for `U` with all moments
  and a nice `ψ`, `trilinear U U ψ = -∑_jk ∫ (V ⊗ V)_jk ∂_k ψ_j` with
  `V = profileField U`.
* **definition** `Breakdown.FracCert.HeatDivPairingStatement`: for `U` with all moments,
  `0 < t < 1` and a nice `χ`,
  `∫ heatDivConv α t (V ⊗ V) · χ = trilinear U U (heatField α t χ)`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.StDecay`. All four propositions are
proved in `NavierStokes.Unforced.FracCert.FarFieldPairing`
(`Breakdown.FracCert.kernelTranspose`, `Breakdown.FracCert.heatDivTranspose_of`,
`Breakdown.FracCert.trilinearByParts`, `Breakdown.FracCert.heatDivPairing_of`), which
derives `Breakdown.FracCert.farFieldPairing_of_regular` from them.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

def HeatDivPairingStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ U : X, HasAllMoments U → ∀ t : ℝ, 0 < t → t < 1 →
    ∀ χ, IsNiceField χ → ∫ y, inner ℝ (heatDivConv α t (tensorSq (profileField U)) y) (χ y) =
      trilinear U U (heatField α t χ)

def HeatDivTransposeStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ t : ℝ, 0 < t → t < 1 →
    ∀ F : Space → Fin 3 → Fin 3 → ℝ, Continuous F → (∃ B : ℝ, ∀ y, ‖F y‖ ≤ B) →
    ∀ χ, IsNiceField χ → ∫ y, inner ℝ (heatDivConv α t F y) (χ y) =
      -∑ j : Fin 3, ∑ k : Fin 3, ∫ z, F z j k * partialField (heatField α t χ) k z j

def TrilinearByPartsStatement : Prop :=
  ∀ U : X, HasAllMoments U → ∀ ψ, IsNiceField ψ →
    trilinear U U ψ = -∑ j : Fin 3, ∑ k : Fin 3, ∫ z, tensorSq (profileField U) z j k * partialField ψ k z j

def KernelTransposeStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ t : ℝ, 0 < t → t < 1 → ∀ χ, IsNiceField χ → ∀ (j k : Fin 3) (z : Space),
    ∑ i : Fin 3, ∫ y, (projDivKernel α t i j k (y - z)).re * χ y i = -partialField (heatField α t χ) k z j

end Breakdown.FracCert
