/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointStatements

/-!
# A remainder with an azimuthal part and a plain part is bounded in the dual norm

A remainder `R = R₁ + R₂` with an azimuthal bound `ρ₁` for `R₁`, a plain bound `ρ₂` for `R₂` and
`ρ₁ + ρ₂ ≤ ρ` (`DualBounded R ρ`) satisfies `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ ‖∇v‖`.
`Breakdown.AdjointDefect.dualBoundedBound_of_parts` proves this, the proposition
`DualBoundedBoundHolds`, from the two cases `RemainderPlainHolds` and `RemainderAzimuthalHolds` by
the triangle inequality. `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` applies it
to the proofs of the two cases.

## Motivation

A cell system bounds each remainder field `R` of the adjoint defect by the predicate
`DualBounded R ρ`: `R` is the sum of a part given by finitely many azimuthal modes and a part
with a weighted `L²` bound. The estimates of the folder need `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ ‖∇v‖` for all
fields `v`. This module joins the two cases. It serves the cell chain, in the step from a cell
system to an extended certificate (question `unforced`).

## The idea

Let `R = R₁ + R₂` with an azimuthal bound `ρ₁` for `R₁`, a plain bound `ρ₂` for `R₂` and
`ρ₁ + ρ₂ ≤ ρ`. On almost every time slice the pairing of `v` with `R` is the sum of the two
pairings, and both slice integrals are integrable in time. The triangle inequality gives
`|∫₀¹ ∫ ⟨v, R⟩| ≤ (ρ₁ + ρ₂) ‖∇v‖ ≤ ρ ‖∇v‖`.

## Main results

* **general lemma** `Breakdown.AdjointDefect.dualBoundedBound_of_parts`: `RemainderPlainHolds` and
  `RemainderAzimuthalHolds` imply `DualBoundedBoundHolds`. That is: every `R` with
  `DualBounded R ρ` satisfies `RemainderDualBound R ρ`: for all measurable `v` with `v σ` in
  `L⁶` and weak gradient `G` in `L²` over a period, the slice pairings `⟨v σ, R σ⟩` are
  integrable, their integrals are integrable over `[0, 1]`, and
  `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ · gradientNorm G`.

This is the only declaration of the module.

## Relations

`Breakdown.AdjointDefect.remainderPlainHolds_proof` and
`Breakdown.AdjointDefect.remainderAzimuthalHolds_proof` prove the two hypotheses. The predicate
`Breakdown.AdjointDefect.DualBounded` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs` and `Breakdown.AdjointDefect.RemainderDualBound`
in `NavierStokes.Unforced.CellReduction.AdjointEntryDefs`.
`Breakdown.AdjointDefect.adjointDefectBridge_of_pieces` takes the conclusion as a hypothesis;
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` composes them.

## What stays open

Nothing: the implication is proved as stated. That a given remainder satisfies `DualBounded` is
a condition of a cell system, in `Breakdown.AdjointDefect.AdjointDefectBounded`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace AdjointDefect

/-- If `RemainderPlainHolds` and `RemainderAzimuthalHolds`, then `DualBoundedBoundHolds`: every `R`
with `DualBounded R ρ` satisfies `RemainderDualBound R ρ`. The hypotheses say the same of
`RemainderBounded R ρ` and of `AzimuthalBounded R ρ`, and `DualBounded R ρ` splits `R` as `R₁ + R₂`
with `AzimuthalBounded R₁ ρ₁`, `RemainderBounded R₂ ρ₂` and `ρ₁ + ρ₂ ≤ ρ`. `RemainderDualBound R ρ`
says that `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ · gradientNorm G` for all measurable `v` with `v σ` in `L⁶` and weak
gradient `G` in `L²` over a period. -/
theorem dualBoundedBound_of_parts (h1 : RemainderPlainHolds) (h2 : RemainderAzimuthalHolds) :
    DualBoundedBoundHolds := by
  intro R ρ hR
  obtain ⟨R₁, R₂, ρ₁, ρ₂, hsplit, hA, hP, hρ⟩ := hR
  intro v G hv hG hweak hsix hfin
  obtain ⟨hi₁, ho₁, hb₁⟩ := h2 R₁ ρ₁ hA v G hv hG hweak hsix hfin
  obtain ⟨hi₂, ho₂, hb₂⟩ := h1 R₂ ρ₂ hP v G hv hG hweak hsix hfin
  have hpt : ∀ σ y, inner ℝ (v σ y) (R σ y) = inner ℝ (v σ y) (R₁ σ y) + inner ℝ (v σ y) (R₂ σ y) := by
    intro σ y
    rw [hsplit σ y, inner_add_right]
  have hae : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun y => inner ℝ (v σ y) (R σ y)) ∧
        ∫ y, inner ℝ (v σ y) (R σ y) =
          (∫ y, inner ℝ (v σ y) (R₁ σ y)) + ∫ y, inner ℝ (v σ y) (R₂ σ y) := by
    filter_upwards [hi₁, hi₂] with σ hσ₁ hσ₂
    have hfun : (fun y => inner ℝ (v σ y) (R σ y)) =
        fun y => inner ℝ (v σ y) (R₁ σ y) + inner ℝ (v σ y) (R₂ σ y) := funext (hpt σ)
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hσ₁.add hσ₂
    · rw [hfun]
      exact integral_add hσ₁ hσ₂
  have hsum : IntegrableOn (fun σ => (∫ y, inner ℝ (v σ y) (R₁ σ y)) + ∫ y, inner ℝ (v σ y) (R₂ σ y))
      (Set.Icc (0 : ℝ) 1) := ho₁.add ho₂
  have heq : (fun σ => ∫ y, inner ℝ (v σ y) (R σ y)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun σ => (∫ y, inner ℝ (v σ y) (R₁ σ y)) + ∫ y, inner ℝ (v σ y) (R₂ σ y) := by
    filter_upwards [hae] with σ hσ
    exact hσ.2
  refine ⟨hae.mono fun σ hσ => hσ.1, hsum.congr_fun_ae heq.symm, ?_⟩
  have hsplitInt : periodInnerIntegral v R = periodInnerIntegral v R₁ + periodInnerIntegral v R₂ := by
    unfold periodInnerIntegral
    rw [integral_congr_ae heq]
    exact integral_add ho₁ ho₂
  have hnn : 0 ≤ gradientNorm G := Real.sqrt_nonneg _
  rw [hsplitInt]
  calc |periodInnerIntegral v R₁ + periodInnerIntegral v R₂|
      ≤ |periodInnerIntegral v R₁| + |periodInnerIntegral v R₂| := abs_add_le _ _
    _ ≤ ρ₁ * gradientNorm G + ρ₂ * gradientNorm G := add_le_add hb₁ hb₂
    _ = (ρ₁ + ρ₂) * gradientNorm G := by ring
    _ ≤ ρ * gradientNorm G := mul_le_mul_of_nonneg_right hρ hnn

end AdjointDefect

end Breakdown
