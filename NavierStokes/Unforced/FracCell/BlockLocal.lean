/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SpectralBlocksMode
public import NavierStokes.Unforced.FracCell.SpectralBlocksField

/-!
# The local bound for one block of rows, from the witness for a block field

## Motivation

The spectral bound of the rows (`BlockBoundStatement`) bounds the smoothing form of a
combination of rows by a sum over the blocks. It is assembled block by block. For one block it
needs a competitor with a weak gradient for the part of the combination that lies in the
block (`BlockLocalStatement`). This module derives that statement from the witness for a
single block field (`FieldWitnessStatement`). It serves the analogue with fractional
dissipation (question `unforced`).

## The idea

Fix a block `β` and coefficients `x`. The part `∑_{b in β} x_b row_b` of the combination is a
block field, because the rows of the block are block fields and finite combinations of block
fields are block fields. It is square integrable. The witness statement gives a field `ψ` with
a square integrable weak gradient `Dψ` of the mode form of the block, such that `φ - ψ` has the
mode form and
`∫ |φ - ψ|² + λ⁻¹ ∫ entrySq Dψ ≤ blockInner · ∫ |φ|²`. A field of the mode form is block
shaped, and so are the columns of a mode gradient in the cylindrical frame. The difference of
two shape fields is a shape field, so `ψ` itself is block shaped. The constants `blockInner`
and `blockInnerValue` are the same expression.

## Main results

* **all** `Breakdown.CellCert.Spectral.blockLocal_of_field`: `FieldWitnessStatement` implies
  `BlockLocalStatement`: for spectral data, `λ > 0`, coefficients `x` and a block `β` of the
  data with `blockInnerValue sd β λ < 1`, there are `ψ` and `Dψ`, with `ψ` square integrable,
  `Dψ` measurable and square integrable, `Dψ` the weak gradient of `ψ`, `ψ` and the frame
  columns of `Dψ` block shaped, and
  `∫ |blockPart c x β - ψ|² + λ⁻¹ ∫ entrySq Dψ ≤ blockInnerValue sd β λ · ∫ |blockPart c x β|²`.
* **all** `Breakdown.CellCert.Spectral.blockBound_of_field_cyl`: `BlockBoundStatement` follows
  from the four statements on the interval (`IntervalIdentityStatement`,
  `IntervalMinimalStatement`, `IntervalMonotoneStatement`, `IntervalClosedStatement`), from
  `AxisClosedStatement`, `FieldWitnessStatement` and `CylStatement` (the integral in cylindrical
  coordinates).
* **general lemma** `Breakdown.CellCert.Spectral.Internal.BlockLocal.mode_shaped`,
  `Breakdown.CellCert.Spectral.Internal.BlockLocal.gradient_shaped`: a field of the mode form
  of a block is block shaped, and so is each frame column of a matrix field of the mode form.
* **general lemma** `Breakdown.CellCert.Spectral.shape_sub` (in
  `NavierStokes.Unforced.FracCell.SpectralBlocksSplit`),
  `Breakdown.CellCert.Spectral.Internal.BlockLocal.inner_eq`,
  `Breakdown.CellCert.Spectral.frameVector_inner` (in
  `NavierStokes.Unforced.FracCell.SpectralDefs`): the difference of two shape fields is a shape
  field; `blockInner = blockInnerValue`; the frame vectors are orthonormal.

## Relations

The statements are in `NavierStokes.Unforced.FracCell.SpectralBlocksField`
(`Breakdown.CellCert.Spectral.FieldWitnessStatement`) and in the other `SpectralBlocks` modules
(`Breakdown.CellCert.Spectral.BlockLocalStatement`). The second theorem applies
`Breakdown.CellCert.Spectral.blockBound_of_cyl` and is used by
`NavierStokes.Unforced.FracCell.SpectralAssembly`.

## What stays open

`FieldWitnessStatement` and the other statements are hypotheses here. The module
`NavierStokes.Unforced.FracCell.SpectralAssembly` supplies them.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

namespace Internal.BlockLocal

theorem mode_shaped {g : CellBlock} {F : Space → Space} (h : ModeField g F) : IsBlockShaped g F := by
  obtain ⟨f, hf, hF⟩ := h
  exact ⟨f, hf, Filter.Eventually.of_forall fun y => hF y⟩

theorem gradient_shaped {g : CellBlock} {D : Space → (Space →L[ℝ] Space)} (h : ModeGradient g D)
    (c' : Fin 3) : IsBlockShaped g (fun y => D y (frameVector c' y)) := by
  obtain ⟨f, hf, hD⟩ := h
  refine ⟨fun s c t r z => f s c c' t r z, fun s c t => hf s c c' t, Filter.Eventually.of_forall fun y => ?_⟩
  simp only []
  rw [hD y]
  unfold shapeField
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hy : y ∈ cellSolid g s
  · simp only [Set.indicator_of_mem hy]
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [_root_.sum_apply]
    simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      frameVector_inner, ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' Finset.univ c']
    simp
  · simp [Set.indicator_of_notMem hy]

theorem inner_eq (sd : SpectralData) (β : ℕ) (lam : ℝ) : blockInner sd β lam = blockInnerValue sd β lam := by
  unfold blockInner blockInnerValue
  rfl

end Internal.BlockLocal

open Internal.BlockLocal Internal.SpectralBlocksSplit Internal.SpectralBlocksField in
theorem blockLocal_of_field (hW : FieldWitnessStatement) : BlockLocalStatement := by
  intro k N c sd hsd lam hlam x β hβ _
  classical
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hβ
  subst ha
  have hrowL : ∀ b, MemLp (c.row b) 2 volume := fun b =>
    row_memLp (hsd.rows_in_blocks b) (by rw [hsd.rows_orthonormal b b, ite_eq_left rfl])
  have hpart : blockPart c x (c.blockIndex a)
      = fun y => ∑ b, (if c.blockIndex b = c.blockIndex a then x b else 0) • c.row b y := by
    funext y
    unfold blockPart
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hblk : IsBlockField (sd.block (c.blockIndex a)) (blockPart c x (c.blockIndex a)) := by
    rw [hpart]
    refine comb_blockField _ _ _ fun b hb => ?_
    have hb' : c.blockIndex b = c.blockIndex a := by
      by_contra hne
      exact hb (ite_eq_right hne)
    rw [← hb']
    exact hsd.rows_in_blocks b
  have hφL : MemLp (blockPart c x (c.blockIndex a)) 2 volume := by
    rw [hpart]
    exact memLp_finsetSum _ fun b _ => (hrowL b).const_smul (if c.blockIndex b = c.blockIndex a then x b else 0)
  obtain ⟨ψ, Dψ, h1, h2, h3, h4, h5, h6, h7⟩ := hW c sd hsd lam hlam a _ hblk hφL
  refine ⟨ψ, Dψ, h1, h2, h3, h4, ?_, fun c' => gradient_shaped h5 c', ?_⟩
  · obtain ⟨f, hf, hF⟩ := mode_shaped h6
    obtain ⟨p, hp, hP⟩ := part_shaped hsd x (c.blockIndex a)
    refine ⟨fun s c t r z => p s c t r z - f s c t r z, fun s c t => (hp s c t).sub (hf s c t), ?_⟩
    filter_upwards [hF, hP] with y e1 e2
    rw [← shape_sub, ← e1, ← e2]
    abel
  · rw [← inner_eq]
    exact h7

theorem blockBound_of_field_cyl (h1 : IntervalIdentityStatement) (h2 : IntervalMinimalStatement)
    (h3 : IntervalMonotoneStatement) (h4 : IntervalClosedStatement) (h5 : AxisClosedStatement)
    (hW : FieldWitnessStatement) (hC : CylStatement) : BlockBoundStatement :=
  blockBound_of_cyl h1 h2 h3 h4 h5 (blockLocal_of_field hW) hC

end Spectral

end CellCert

end Breakdown
