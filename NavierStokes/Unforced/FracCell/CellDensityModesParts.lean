/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCellBound
public import NavierStokes.Unforced.FracCell.CellDensityModesSolid

/-!
# The three parts of the mode formula for the density on a cell

## Motivation

The mode formula for the density of the form on a cell (`CellDensityModesStatement`) has three
ingredients of different kinds: integrability, a symmetry, and an identity on circles. This
module states each as a proposition and proves that together they give the formula. It serves
the analogue with fractional dissipation (question `unforced`).

## The idea

Let `f` be the density `localDensity c α x`, or one of the pairings `⟨G, modelPinField_i⟩`. If
`f` is integrable on the solid of the cell and takes the same value at `y` and at `mirror y`,
then `∫_{K.solid} f = 2 ∫_{K.rect} r ∫_0^{2π} f(cylPoint r θ z) dθ`. If on almost every circle
the inner integral is `2π` times the sum over the modes, the formula follows by integration
over the rectangle.

## Main results

* **definition** `Breakdown.CellCert.CellAnalysis.DensityIntegrableStatement`: for
  `1 < α < 5/4`, form data `c`, a cell box `K` with an axisymmetric weight and a mirror
  symmetric model, `K.solid ⊆ c.cellRegion`, and an admissible tuple `x`, the density and the
  pairings `⟨G, modelPinField_i⟩` are integrable on `K.solid`.
* **definition** `Breakdown.CellCert.CellAnalysis.DensityMirrorStatement`: for the same data,
  at almost every `y` of `K.solid` they take the same value at `mirror y` and at `y`.
* **definition** `Breakdown.CellCert.CellAnalysis.DensitySliceStatement`: for the same data, at
  almost every `p = (r, z)` of `K.rect`,
  `∫_0^{2π} localDensity (cylPoint r θ z) dθ = 2π (∑_n modeLocalDensity n p + modeCoupling p + A p)`
  with `A = ∑_i κ_i · modeFieldPair c G (c.modelActuatorGrad i)`, and for each `i`
  `∫_0^{2π} ⟨G, modelPinField_i⟩ dθ = 2π · modeFieldPair c G (c.modelPinField i) p`.
* **all** `Breakdown.CellCert.CellAnalysis.cellDensityModes_of_parts`: the three propositions
  together imply `CellDensityModesStatement`.

## Relations

The module uses `Breakdown.FracInternal.CellDensityModesSolid.solid_formula` and the
definitions of `NavierStokes.Unforced.FracCell.StCellBound`
(`Breakdown.CellCert.CellAnalysis.modeLocalDensity`,
`Breakdown.CellCert.CellAnalysis.modeCoupling`,
`Breakdown.CellCert.CellAnalysis.modeFieldPair`). It is imported by
`NavierStokes.Unforced.FracCell.CellDensityModesMirror` and
`NavierStokes.Unforced.FracCell.DensitySliceParts`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellDensityModes`.

## What stays open

The three propositions are only stated here. The first two are proved in
`NavierStokes.Unforced.FracCell.CellDensityModesBound` and
`NavierStokes.Unforced.FracCell.CellDensityModesMirror`, and the third is closed in
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def DensityIntegrableStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox), IsCellBox K → IsAxisymmetricWeight c K → IsModelMirror c K → K.solid ⊆ c.cellRegion →
    ∀ x : FieldTuple k, IsAdmissible c x →
      IntegrableOn (CellSplit.localDensity c α x) K.solid ∧
        ∀ i, IntegrableOn (fun y => entryInner (x.2.1 y) (c.modelPinField i y)) K.solid

def DensityMirrorStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox), IsCellBox K → IsAxisymmetricWeight c K → IsModelMirror c K → K.solid ⊆ c.cellRegion →
    ∀ x : FieldTuple k, IsAdmissible c x →
      (∀ᵐ y ∂volume, y ∈ K.solid → CellSplit.localDensity c α x (mirror y) = CellSplit.localDensity c α x y) ∧
        ∀ i, ∀ᵐ y ∂volume, y ∈ K.solid → entryInner (x.2.1 (mirror y)) (c.modelPinField i (mirror y))
          = entryInner (x.2.1 y) (c.modelPinField i y)

def DensitySliceStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox), IsCellBox K → IsAxisymmetricWeight c K → IsModelMirror c K → K.solid ⊆ c.cellRegion →
    ∀ x : FieldTuple k, IsAdmissible c x →
      (∀ᵐ p ∂(volume.restrict K.rect),
        (∫ θ in (0 : ℝ)..(2 * π), CellSplit.localDensity c α x (cylPoint p.1 θ p.2))
          = 2 * π * ((∑' n : ℤ, modeLocalDensity c α x n p) + modeCoupling c x p
            + ∑ i, x.2.2.2.1 i * modeFieldPair c x.2.1 (c.modelActuatorGrad i) p)) ∧
      ∀ i, ∀ᵐ p ∂(volume.restrict K.rect),
        (∫ θ in (0 : ℝ)..(2 * π), entryInner (x.2.1 (cylPoint p.1 θ p.2)) (c.modelPinField i (cylPoint p.1 θ p.2)))
          = 2 * π * modeFieldPair c x.2.1 (c.modelPinField i) p

theorem cellDensityModes_of_parts (h₁ : DensityIntegrableStatement) (h₂ : DensityMirrorStatement)
    (h₃ : DensitySliceStatement) : CellDensityModesStatement := by
  intro α hα₁ hα₂ k N c hc K hK hw hmm hsub x hx
  obtain ⟨hi₁, hi₂⟩ := h₁ α hα₁ hα₂ c hc K hK hw hmm hsub x hx
  obtain ⟨hm₁, hm₂⟩ := h₂ α hα₁ hα₂ c hc K hK hw hmm hsub x hx
  obtain ⟨hs₁, hs₂⟩ := h₃ α hα₁ hα₂ c hc K hK hw hmm hsub x hx
  refine ⟨?_, fun i => ?_⟩
  · rw [FracInternal.CellDensityModesSolid.solid_formula K hK _ hi₁ hm₁,
      integral_congr_ae (hs₁.mono fun p hp => congrArg (fun t => p.1 * t) hp)]
    have e : ∀ p : ℝ × ℝ, ∀ t : ℝ, p.1 * (2 * π * t) = 2 * π * (p.1 * t) := fun p t => by ring
    simp only [e]
    rw [integral_const_mul]
    ring
  · rw [FracInternal.CellDensityModesSolid.solid_formula K hK _ (hi₂ i) (hm₂ i),
      integral_congr_ae ((hs₂ i).mono fun p hp => congrArg (fun t => p.1 * t) hp)]
    have e : ∀ p : ℝ × ℝ, ∀ t : ℝ, p.1 * (2 * π * t) = 2 * π * (p.1 * t) := fun p t => by ring
    simp only [e]
    rw [integral_const_mul]
    ring


end CellAnalysis

end CellCert

end Breakdown
