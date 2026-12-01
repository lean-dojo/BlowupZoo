/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StSpectral

/-!
# Statements on approximants of the block parts of a combination of rows

## Motivation

The spectral bound of the rows of a cell certificate is proved block by block. This module
defines the part of a combination of rows that belongs to one block and states two
propositions on approximants of these parts: the one that the bound uses, and a weaker one
that is easier to prove. It serves the analogue with fractional dissipation, in the spectral
clauses of the cell certificate (question `unforced`); the cell layer of the unforced
equations reaches it too.

## The idea

`blockPart c x β` is the sum of `x_b e_b` over the rows `e_b` with block index `β`. Both
propositions ask, for spectral data, `λ > 0` and coefficients `x`, for fields `ψ_β` in `L²`
with square integrable weak gradients `Dψ_β`. `BlockPieceStatement` asks that the differences
`φ_β - ψ_β` and the gradients are pairwise orthogonal, and that
`∫ |φ_β - ψ_β|² + λ⁻¹ ∫ |Dψ_β|² ≤ sd.blockSpectral β λ · ∑ x_b²` for every `β`.
`BlockApproxStatement` asks the orthogonality of `φ_β` with `ψ_β'`, of `ψ_β` with `ψ_β'` and of
the gradients for `β ≠ β'`, and the error bound with `blockInnerValue · ∫ |φ_β|²` only for the
blocks that have a row and an inner value below `1`. The spectral value is the minimum of `1`
and the inner value.

## Main results

* **definition** `Breakdown.CellCert.Spectral.blockPart`: the part of the combination of the
  rows in the block `β`.
* **definition** `Breakdown.CellCert.Spectral.BlockPieceStatement`,
  `Breakdown.CellCert.Spectral.BlockApproxStatement`: the two propositions above.
* **definition** `Breakdown.CellCert.Spectral.blockInnerValue`: on the axis,
  `axisUpper(q, λ (R - R₀)²) + intervalUpper(q, λ h²/4)`; off the axis,
  `(R/R₀) (intervalUpper(q, λ (R - R₀)²/4) + intervalUpper(q, λ h²/4) + ratioFn λ μ)` with
  `μ = (m + 1)²/R₀²`; here `R₀ < R` are the radii, `h` the height, `q` the degree and `m` the
  mode of the block.
* **general lemma** `Breakdown.CellCert.Spectral.blockSpectral_eq_min_inner`:
  `sd.blockSpectral β λ = min 1 (blockInnerValue sd β λ)`.

## Relations

The module builds on `NavierStokes.Unforced.FracCell.StSpectral`.
`NavierStokes.Unforced.FracCell.SpectralBlocks` derives `BlockPieceStatement` from
`BlockApproxStatement` and the bound of all blocks from it;
`NavierStokes.Unforced.FracCell.SpectralBlocksSplit` derives `BlockApproxStatement` from a
statement on one block; `NavierStokes.Unforced.FracCell.BlockLocal` uses the block part and
the inner value.

## What stays open

The two propositions are stated here and not proved here. The lemma is an identity of the
definitions.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def blockPart {k N : ℕ} (c : FracCellData k N) (x : Fin N → ℝ) (β : ℕ) (y : Space) : Space :=
  ∑ b ∈ Finset.univ.filter (fun b => c.blockIndex b = β), x b • c.row b y

def BlockPieceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (sd : SpectralData), IsSpectralData c sd →
    ∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
      ∃ (ψ : ℕ → Space → Space) (Dψ : ℕ → Space → (Space →L[ℝ] Space)),
        (∀ β, MemLp (ψ β) 2 volume ∧ AEStronglyMeasurable (Dψ β) volume ∧
          Integrable (fun y => entrySq (Dψ β y)) ∧ IsWeakGradientOf (ψ β) (Dψ β) ∧
          MemLp (fun y => blockPart c x β y - ψ β y) 2 volume) ∧
        (∀ β β', β ≠ β' →
          (∫ y, inner ℝ (blockPart c x β y - ψ β y) (blockPart c x β' y - ψ β' y)) = 0 ∧
            ∫ y, entryInner (Dψ β y) (Dψ β' y) = 0) ∧
        ∀ β, (∫ y, ‖blockPart c x β y - ψ β y‖ ^ 2) + (1 / lam) * ∫ y, entrySq (Dψ β y)
          ≤ sd.blockSpectral β lam * ∑ b ∈ Finset.univ.filter (fun b => c.blockIndex b = β), x b ^ 2


def blockInnerValue (sd : SpectralData) (β : ℕ) (lam : ℝ) : ℝ :=
  if (sd.block β).onAxis then
    sd.axisUpper (sd.block β).degree (lam * ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2)
      + sd.intervalUpper (sd.block β).degree
          (lam * ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2 / 4)
  else
    (sd.block β).outerRadius / (sd.block β).innerRadius
      * (sd.intervalUpper (sd.block β).degree
            (lam * ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2 / 4)
        + sd.intervalUpper (sd.block β).degree
            (lam * ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2 / 4)
        + ratioFn lam (((sd.block β).mode + 1 : ℝ) ^ 2 / (sd.block β).innerRadius ^ 2))

theorem blockSpectral_eq_min_inner (sd : SpectralData) (β : ℕ) (lam : ℝ) :
    sd.blockSpectral β lam = min 1 (blockInnerValue sd β lam) := by
  unfold SpectralData.blockSpectral blockInnerValue
  split <;> rfl

def BlockApproxStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (sd : SpectralData), IsSpectralData c sd →
    ∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
      ∃ (ψ : ℕ → Space → Space) (Dψ : ℕ → Space → (Space →L[ℝ] Space)),
        (∀ β, MemLp (ψ β) 2 volume ∧ AEStronglyMeasurable (Dψ β) volume ∧
          Integrable (fun y => entrySq (Dψ β y)) ∧ IsWeakGradientOf (ψ β) (Dψ β)) ∧
        (∀ β β', β ≠ β' →
          (∫ y, inner ℝ (blockPart c x β y) (ψ β' y)) = 0 ∧ (∫ y, inner ℝ (ψ β y) (ψ β' y)) = 0 ∧
            ∫ y, entryInner (Dψ β y) (Dψ β' y) = 0) ∧
        ∀ β ∈ Finset.univ.image c.blockIndex, blockInnerValue sd β lam < 1 →
          (∫ y, ‖blockPart c x β y - ψ β y‖ ^ 2) + (1 / lam) * ∫ y, entrySq (Dψ β y)
            ≤ blockInnerValue sd β lam * ∫ y, ‖blockPart c x β y‖ ^ 2

end Spectral

end CellCert

end Breakdown
