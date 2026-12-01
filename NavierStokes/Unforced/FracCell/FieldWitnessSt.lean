/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SpectralBlocksField

/-!
# Statements: the smoothing of a block field, off the axis and on the axis

## Motivation

The spectral bound of the rows is proved block by block. For one block, what does it mean
that a polynomial field can be smoothed at the cost `bound · ‖φ‖²`, and which bound do the
certificates give? This module defines the notion and states the two core propositions. It
serves the analogue with fractional dissipation, in the spectral bound of the rows
(question `unforced`).

## The idea

A block is a body of revolution of a rectangle in `(r, z)`, with its mirror image, together
with an angular mode and a polynomial degree. A block field is a polynomial in `(r, z)`
times `cos` or `sin` of the mode times the angle, in the moving frame, supported in the
block. It is smoothed at the level `λ` with the constant `bound` if there is a field `ψ`
with a weak gradient, of the same angular form, with
`∫ |φ - ψ|² + λ⁻¹ ∫ |∇ψ|² ≤ bound · ∫ |φ|²`. Off the axis the constant is
`(R₂/R₁) (v_r + v_z + a/(λ + a))` with `a = (mode + 1)²/R₁²`: the ratio of the radii
compares the measure `r dr dz` with `dr dz`. On the axis the mode is zero and the constant is
`v_a + v_z`.

## Main results

The module has three definitions.

* **definition** `Breakdown.CellCert.Spectral.BlockSmoothing`: for a block `g`, numbers `λ`,
  `bound` and a field `φ`: there are `ψ` in `L²` and a square integrable weak gradient `Dψ`
  of `ψ` such that `Dψ` is a mode gradient of `g`, `φ - ψ` is a mode field of `g`, and the
  inequality above holds.
* **definition** `Breakdown.CellCert.Spectral.OffAxisCoreStatement`: for a block off the
  axis with `0 < R₁ < R₂` and `0 ≤ z₁ < z₂`, `λ > 0` and interval certificates of its degree
  with values `v_r`, `v_z`, every square integrable block field is smoothed with the constant
  `(R₂/R₁) (v_r + v_z + ratioFn λ ((mode + 1)²/R₁²))`.
* **definition** `Breakdown.CellCert.Spectral.OnAxisCoreStatement`: for a block on the axis
  with inner radius zero and mode zero, `λ > 0`, `ν ≤ λ R₂²`, an axis certificate at `ν` with
  value `v_a` and an interval certificate with value `v_z`, every square integrable block
  field is smoothed with the constant `v_a + v_z`.
* **general lemma** `Breakdown.CellCert.Spectral.smoothing_of_everywhere`,
  `Breakdown.CellCert.Spectral.smoothing_congr`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

Blocks, block fields and the mode forms are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`, `NavierStokes.Unforced.FracCell.SpectralDefs`
and `NavierStokes.Unforced.FracCell.SpectralBlocksFamily`. The core statements are proved in
`NavierStokes.Unforced.FracCell.OffAxisCore` and `NavierStokes.Unforced.FracCell.OnAxisCore`,
and used by `Breakdown.CellCert.Spectral.fieldWitness_of_cores`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest is definitions. -/

@[expose] public section

open MeasureTheory Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def BlockSmoothing (g : CellBlock) (lam bound : ℝ) (φ : Space → Space) : Prop :=
  ∃ (ψ : Space → Space) (Dψ : Space → (Space →L[ℝ] Space)),
    MemLp ψ 2 volume ∧ AEStronglyMeasurable Dψ volume ∧ Integrable (fun y => entrySq (Dψ y)) ∧
    IsWeakGradientOf ψ Dψ ∧ ModeGradient g Dψ ∧ ModeField g (fun y => φ y - ψ y) ∧
    (∫ y, ‖φ y - ψ y‖ ^ 2) + (1 / lam) * ∫ y, entrySq (Dψ y) ≤ bound * ∫ y, ‖φ y‖ ^ 2

def OffAxisCoreStatement : Prop :=
  ∀ (g : CellBlock) (lam vr vz : ℝ), 0 < lam → g.onAxis = false → 0 < g.innerRadius →
    g.innerRadius < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    IntervalCertificate g.degree (lam * (g.outerRadius - g.innerRadius) ^ 2 / 4) vr →
    IntervalCertificate g.degree (lam * (g.upperHeight - g.lowerHeight) ^ 2 / 4) vz →
    ∀ φ : Space → Space, IsBlockField g φ → MemLp φ 2 volume →
      BlockSmoothing g lam (g.outerRadius / g.innerRadius
        * (vr + vz + ratioFn lam ((g.mode + 1 : ℝ) ^ 2 / g.innerRadius ^ 2))) φ

def OnAxisCoreStatement : Prop :=
  ∀ (g : CellBlock) (lam ν va vz : ℝ) (χ : ℝ → ℝ), 0 < lam → g.onAxis = true → g.innerRadius = 0 →
    g.mode = 0 → g.innerRadius < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    ν ≤ lam * (g.outerRadius - g.innerRadius) ^ 2 → AxisCertificate g.degree ν va χ →
    IntervalCertificate g.degree (lam * (g.upperHeight - g.lowerHeight) ^ 2 / 4) vz →
    ∀ φ : Space → Space, IsBlockField g φ → MemLp φ 2 volume → BlockSmoothing g lam (va + vz) φ

end Spectral

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.Spectral

open MeasureTheory Polynomial in
/-- The property `BlockSmoothing g lam bound` is stable under almost everywhere equality: if it
holds for `φ₀` and `φ = φ₀` almost everywhere on `ℝ³`, then it holds for `φ`. The witness `ψ`
is replaced by `ψ + (φ - φ₀)`, so that the new difference equals `φ₀ - ψ` at every point. -/
theorem smoothing_congr {g : CellBlock} {lam bound : ℝ} {φ φ₀ : Breakdown.Space → Breakdown.Space}
    (h : BlockSmoothing g lam bound φ₀) (he : φ =ᵐ[volume] φ₀) : BlockSmoothing g lam bound φ := by
  obtain ⟨ψ, Dψ, k1, k2, k3, k4, k5, ⟨f, hf, hF⟩, k7⟩ := h
  have hz : (0 : Breakdown.Space → Breakdown.Space) =ᵐ[volume] fun y => φ y - φ₀ y := he.mono fun y hy => by simp [hy]
  refine ⟨fun y => ψ y + (φ y - φ₀ y), Dψ, k1.add (MemLp.zero.ae_eq hz), k2, k3, fun T hT j => ?_, k5,
    ⟨f, hf, fun y => ?_⟩, ?_⟩
  · rw [← k4 T hT j]
    refine integral_congr_ae (he.mono fun y hy => ?_)
    simp [hy]
  · refine Eq.trans ?_ (hF y)
    show φ y - (ψ y + (φ y - φ₀ y)) = φ₀ y - ψ y
    abel
  · have e1 : (fun y => ‖φ y - (ψ y + (φ y - φ₀ y))‖ ^ 2) = fun y => ‖φ₀ y - ψ y‖ ^ 2 := by
      funext y
      congr 2
      abel
    have e2 : ∫ y, ‖φ y‖ ^ 2 = ∫ y, ‖φ₀ y‖ ^ 2 := integral_congr_ae (he.mono fun y hy => by simp [hy])
    rw [e1, e2]
    exact k7

open MeasureTheory Polynomial in
/-- Suppose `BlockSmoothing g lam bound φ` holds for every `φ` in `L²` that is given at every point
of `ℝ³` by the block formula of `IsBlockField g`, with the same degree and axis conditions on
the polynomials. Then it holds for every `φ` in `L²` with `IsBlockField g φ`, where the formula
is only required almost everywhere. -/
theorem smoothing_of_everywhere {g : CellBlock} {lam bound : ℝ}
    (H : ∀ φ : Space → Space, (∃ A : Fin 2 → Fin 3 → Fin 2 → ℝ[X][X],
      (∀ s c t, (A s c t).natDegree ≤ g.degree ∧ ∀ j, ((A s c t).coeff j).natDegree ≤ g.degree) ∧
      (g.onAxis = true → ∀ s t, X ∣ A s 0 t ∧ X ∣ A s 1 t) ∧
      ∀ y, φ y = ∑ s : Fin 2, Set.indicator (cellSolid g s)
        (fun w => ∑ c : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord w)
          * twoVarEval (A s c t) (radialCoord w) (w 2)) • frameVector c w) y) →
      MemLp φ 2 volume → BlockSmoothing g lam bound φ)
    (φ : Space → Space) (hφ : IsBlockField g φ) (hL : MemLp φ 2 volume) : BlockSmoothing g lam bound φ := by
  obtain ⟨A, h1, h2, h3⟩ := hφ
  exact smoothing_congr (H _ ⟨A, h1, h2, fun y => rfl⟩ (hL.ae_eq h3)) h3

end Breakdown.CellCert.Spectral
