/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SpectralBlocksPiece
public import NavierStokes.Unforced.FracCert.DefsLemmas
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The smoothing form of a combination of rows is bounded block by block

## Motivation

The clause `spectral_bound` of a cell certificate bounds the smoothing form of a combination
`φ = ∑ x_b e_b` of the rows by `∑ s(β(b), λ) x_b²`, with a spectral value `s` for each block
of rows. This module reduces the bound to a statement about the blocks one by one: each block
part of `φ` has an approximant, and the approximants of different blocks are orthogonal. It
serves the analogue with fractional dissipation, in the spectral clauses of the cell
certificate (question `unforced`); the cell layer of the unforced equations reaches it too.

## The idea

`smoothingForm λ φ` is the infimum of `∫ |φ - ψ|² + λ⁻¹ ∫ |Dψ|²` over fields `ψ` in `L²` with a
square integrable weak gradient `Dψ`. Write `φ = ∑ φ_β`, with `φ_β` the part of the rows of the
block `β`, and take `ψ = ∑ ψ_β`. If the differences `φ_β - ψ_β` are pairwise orthogonal in
`L²` and the gradients `Dψ_β` are pairwise orthogonal, the expression splits into the sum over
the blocks of `∫ |φ_β - ψ_β|² + λ⁻¹ ∫ |Dψ_β|²`. Each term is to be at most
`s(β, λ) ∑ x_b²` over the rows of the block. The spectral value is `min(1, inner value)`. When
the inner value is at least `1`, or the block has no row, the choice `ψ_β = 0` works, because
the rows are orthonormal and `∫ |φ_β|² = ∑ x_b²`. Otherwise the approximant of the block is
used.

## Main results

* **all** `Breakdown.CellCert.Spectral.blockBound_of`: `IntervalIdentityStatement`,
  `IntervalMinimalStatement`, `IntervalMonotoneStatement`, `IntervalClosedStatement`,
  `AxisClosedStatement` and `BlockApproxStatement` imply `BlockBoundStatement`. The proof uses
  only the last hypothesis.
* **all** `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.piece_of_approx`:
  `BlockApproxStatement` implies `BlockPieceStatement`.
* **definition** `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.Adm`: `ψ` is in `L²`,
  `Dψ` is measurable with columns in `L²`, and `Dψ` is the weak gradient of `ψ`.
* **general lemma** `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.form_le`: for `λ > 0` and
  `Adm ψ Dψ`, `smoothingForm λ φ ≤ ∫ |φ - ψ|² + λ⁻¹ ∫ |Dψ|²`.
* **general lemma** `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.sq_sum`,
  `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.grad_sum`: the theorem of Pythagoras
  for finite families of fields, and of matrix fields, that are pairwise orthogonal in `L²`.
* **all** `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.part_orth`,
  `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.part_norm`: for spectral data, the parts
  of two different blocks are orthogonal, and `∫ |φ_β|² = ∑ x_b²` over the rows of the block.
* **general lemma** `MeasureTheory.integrable_inner_of_memLp_two` (in
  `PDE.Analysis.MeasureTheory.Integral.CollarEstimate`),
  `Breakdown.CellCert.Spectral.Internal.SpectralBlocks.comp_memLp`: the inner product of two fields
  in `L²` is integrable; a matrix field with `|D|²` integrable has columns in `L²`.

The module has 21 further lemmas: sums of admissible pairs, and continuity and measurability
of the cylinder coordinates, of the frame and of block fields.

## Relations

`Breakdown.CellCert.Spectral.BlockApproxStatement`,
`Breakdown.CellCert.Spectral.BlockPieceStatement` and the block part are defined in
`NavierStokes.Unforced.FracCell.SpectralBlocksPiece`,
`Breakdown.CellCert.Spectral.BlockBoundStatement` in `NavierStokes.Unforced.FracCell.StSpectral`.
`NavierStokes.Unforced.FracCell.SpectralBlocksSplit` supplies `BlockApproxStatement` and uses
`blockBound_of`; lemmas of this module are used by
`NavierStokes.Unforced.FracCell.SpectralBlocksMode`,
`NavierStokes.Unforced.FracCell.OffAxisCoreNorm` and
`NavierStokes.Unforced.FracCell.OffAxisCoreGrad`.

## What stays open

`BlockApproxStatement` is a hypothesis; this module does not prove it. That the rows are
orthonormal and lie in their blocks are clauses of the spectral data.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

namespace Internal.SpectralBlocks

def Adm (ψ : Space → Space) (Dψ : Space → (Space →L[ℝ] Space)) : Prop :=
  MemLp ψ 2 volume ∧ AEStronglyMeasurable Dψ volume ∧
    (∀ j : Fin 3, MemLp (fun y => Dψ y (unitVector j)) 2 volume) ∧ IsWeakGradientOf ψ Dψ

theorem comp_memLp {Dψ : Space → (Space →L[ℝ] Space)} (hD : AEStronglyMeasurable Dψ volume)
    (hE : Integrable (fun y => entrySq (Dψ y))) (j : Fin 3) :
    MemLp (fun y => Dψ y (unitVector j)) 2 volume := by
  have hm : AEStronglyMeasurable (fun y => Dψ y (unitVector j)) volume :=
    (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable hD
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine hE.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_)
  have h0 : 0 ≤ ‖Dψ y (unitVector j)‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg h0]
  unfold entrySq
  exact Finset.single_le_sum (f := fun i => ‖Dψ y (unitVector i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j)

theorem weak_add {f₁ f₂ : Space → Space} {g₁ g₂ : Space → (Space →L[ℝ] Space)}
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    (hg₁ : ∀ j : Fin 3, MemLp (fun y => g₁ y (unitVector j)) 2 volume)
    (hg₂ : ∀ j : Fin 3, MemLp (fun y => g₂ y (unitVector j)) 2 volume)
    (h₁ : IsWeakGradientOf f₁ g₁) (h₂ : IsWeakGradientOf f₂ g₂) :
    IsWeakGradientOf (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  intro φ hφ j
  have hφc : Continuous φ := hφ.1.continuous
  have hφd : Continuous fun y => fderiv ℝ φ y (unitVector j) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφs : HasCompactSupport fun y => fderiv ℝ φ y (unitVector j) :=
    hφ.2.fderiv_apply (𝕜 := ℝ) (unitVector j)
  have hA : ∀ f : Space → Space, MemLp f 2 volume →
      Integrable fun y => fderiv ℝ φ y (unitVector j) • f y :=
    fun f hf => (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφd hφs
  have hB : ∀ f : Space → Space, MemLp f 2 volume → Integrable fun y => φ y • f y :=
    fun f hf => (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφc hφ.2
  simp only [add_apply, smul_add]
  rw [integral_add (hA _ hf₁) (hA _ hf₂), integral_add (hB _ (hg₁ j)) (hB _ (hg₂ j)), h₁ φ hφ j,
    h₂ φ hφ j, neg_add]

theorem adm_zero : Adm (fun _ => 0) (fun _ => 0) := by
  refine ⟨MemLp.zero', aestronglyMeasurable_const, fun j => ?_, fun φ _ j => ?_⟩
  · simp
  · simp

theorem adm_add {f₁ f₂ : Space → Space} {g₁ g₂ : Space → (Space →L[ℝ] Space)}
    (h₁ : Adm f₁ g₁) (h₂ : Adm f₂ g₂) : Adm (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun j => (h₁.2.2.1 j).add (h₂.2.2.1 j),
    weak_add h₁.1 h₂.1 h₁.2.2.1 h₂.2.2.1 h₁.2.2.2 h₂.2.2.2⟩

theorem adm_sum (ψ : ℕ → Space → Space) (Dψ : ℕ → Space → (Space →L[ℝ] Space)) :
    ∀ B : Finset ℕ, (∀ β ∈ B, Adm (ψ β) (Dψ β)) →
      Adm (fun y => ∑ β ∈ B, ψ β y) (fun y => ∑ β ∈ B, Dψ β y) := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _; simp only [Finset.sum_empty]; exact adm_zero
  | @insert a s ha ih =>
    intro h
    simp only [Finset.sum_insert ha]
    exact adm_add (h a (Finset.mem_insert_self a s)) (ih fun β hβ => h β (Finset.mem_insert_of_mem hβ))

theorem diag_integral (B : Finset ℕ) (w : ℕ → ℕ → Space → ℝ)
    (hi : ∀ β ∈ B, ∀ β' ∈ B, Integrable (w β β'))
    (ho : ∀ β ∈ B, ∀ β' ∈ B, β ≠ β' → ∫ y, w β β' y = 0) :
    ∫ y, ∑ β ∈ B, ∑ β' ∈ B, w β β' y = ∑ β ∈ B, ∫ y, w β β y := by
  rw [integral_finsetSum _ (fun β hβ => integrable_finsetSum _ fun β' hβ' => hi β hβ β' hβ')]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [integral_finsetSum _ fun β' hβ' => hi β hβ β' hβ', Finset.sum_eq_single β]
  · intro b hb hne
    exact ho β hβ b hb (Ne.symm hne)
  · intro h
    exact absurd hβ h

theorem normSq_sum (B : Finset ℕ) (u : ℕ → Space) :
    ‖∑ β ∈ B, u β‖ ^ 2 = ∑ β ∈ B, ∑ β' ∈ B, inner ℝ (u β) (u β') := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]

theorem sq_sum (B : Finset ℕ) (u : ℕ → Space → Space) (hu : ∀ β ∈ B, MemLp (u β) 2 volume)
    (ho : ∀ β ∈ B, ∀ β' ∈ B, β ≠ β' → ∫ y, inner ℝ (u β y) (u β' y) = 0) :
    ∫ y, ‖∑ β ∈ B, u β y‖ ^ 2 = ∑ β ∈ B, ∫ y, ‖u β y‖ ^ 2 := by
  simp only [normSq_sum]
  rw [diag_integral B (fun β β' y => inner ℝ (u β y) (u β' y))
    (fun β hβ β' hβ' => MeasureTheory.integrable_inner_of_memLp_two (hu β hβ) (hu β' hβ')) ho]
  simp only [real_inner_self_eq_norm_sq]

theorem entrySq_sum (B : Finset ℕ) (D : ℕ → Space →L[ℝ] Space) :
    entrySq (∑ β ∈ B, D β) = ∑ β ∈ B, ∑ β' ∈ B, entryInner (D β) (D β') := by
  unfold entrySq entryInner
  simp only [sum_apply, normSq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]

theorem entryInner_self (D : Space →L[ℝ] Space) : entryInner D D = entrySq D := by
  unfold entrySq entryInner
  simp only [real_inner_self_eq_norm_sq]

theorem grad_sum (B : Finset ℕ) (D : ℕ → Space → (Space →L[ℝ] Space))
    (hD : ∀ β ∈ B, ∀ j : Fin 3, MemLp (fun y => D β y (unitVector j)) 2 volume)
    (ho : ∀ β ∈ B, ∀ β' ∈ B, β ≠ β' → ∫ y, entryInner (D β y) (D β' y) = 0) :
    ∫ y, entrySq (∑ β ∈ B, D β y) = ∑ β ∈ B, ∫ y, entrySq (D β y) := by
  simp only [entrySq_sum]
  rw [diag_integral B (fun β β' y => entryInner (D β y) (D β' y)) (fun β hβ β' hβ' => ?_) ho]
  · simp only [entryInner_self]
  · unfold entryInner
    exact integrable_finsetSum _ fun j _ => MeasureTheory.integrable_inner_of_memLp_two (hD β hβ j) (hD β' hβ' j)

theorem form_le {lam : ℝ} (hlam : 0 < lam) {φ ψ : Space → Space} {Dψ : Space → (Space →L[ℝ] Space)}
    (h : Adm ψ Dψ) :
    smoothingForm lam φ ≤ (∫ y, ‖φ y - ψ y‖ ^ 2) + (1 / lam) * ∫ y, entrySq (Dψ y) := by
  unfold smoothingForm
  refine csInf_le ⟨0, ?_⟩ ⟨ψ, Dψ, h.1, h.2.1, SteadyCert.entry_int_of h.2.2.1, h.2.2.2, rfl⟩
  rintro r ⟨ψ', Dψ', -, -, -, -, rfl⟩
  exact add_nonneg (integral_nonneg fun y => sq_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _))


variable {k N : ℕ} {c : FracCellData k N} {sd : SpectralData}

theorem row_memLp (hsd : IsSpectralData c sd) (a : Fin N) : MemLp (c.row a) 2 volume := by
  have hm := blockField_meas (hsd.rows_in_blocks a)
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have h1 := hsd.rows_orthonormal a a
  simp only [ite_true, l2Pair] at h1
  have hi : Integrable fun y => inner ℝ (c.row a y) (c.row a y) := by
    by_contra hn
    rw [integral_undef hn] at h1
    norm_num at h1
  simpa only [real_inner_self_eq_norm_sq] using hi

theorem part_memLp (hsd : IsSpectralData c sd) (x : Fin N → ℝ) (β : ℕ) :
    MemLp (blockPart c x β) 2 volume := by
  unfold blockPart
  exact memLp_finsetSum _ fun b _ => (row_memLp hsd b).const_smul (x b)

theorem pairingMat (hsd : IsSpectralData c sd) (x : Fin N → ℝ) (S T : Finset (Fin N)) :
    ∫ y, inner ℝ (∑ a ∈ S, x a • c.row a y) (∑ b ∈ T, x b • c.row b y)
      = ∑ a ∈ S, ∑ b ∈ T, x a * x b * (if a = b then 1 else 0) := by
  have e : ∀ y, inner ℝ (∑ a ∈ S, x a • c.row a y) (∑ b ∈ T, x b • c.row b y)
      = ∑ a ∈ S, ∑ b ∈ T, x a * x b * inner ℝ (c.row a y) (c.row b y) := by
    intro y
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [e]
  have hi : ∀ a b, Integrable fun y => x a * x b * inner ℝ (c.row a y) (c.row b y) :=
    fun a b => (MeasureTheory.integrable_inner_of_memLp_two (row_memLp hsd a) (row_memLp hsd b)).const_mul _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, ← hsd.rows_orthonormal a b, l2Pair]

theorem part_orth (hsd : IsSpectralData c sd) (x : Fin N → ℝ) {β β' : ℕ} (h : β ≠ β') :
    ∫ y, inner ℝ (blockPart c x β y) (blockPart c x β' y) = 0 := by
  unfold blockPart
  rw [pairingMat hsd]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have hab : a ≠ b := by
    rintro rfl
    exact h ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  simp [hab]

theorem part_norm (hsd : IsSpectralData c sd) (x : Fin N → ℝ) (β : ℕ) :
    ∫ y, ‖blockPart c x β y‖ ^ 2 = ∑ b ∈ Finset.univ.filter (fun b => c.blockIndex b = β), x b ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  unfold blockPart
  rw [pairingMat hsd]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_eq_left ha]
  ring

theorem piece_of_approx (h6 : BlockApproxStatement) : BlockPieceStatement := by
  intro k N c sd hsd lam hlam x
  classical
  obtain ⟨ψ, Dψ, hadm, horth, hbd⟩ := h6 c sd hsd lam hlam x
  set B : Finset ℕ := Finset.univ.image c.blockIndex with hB
  let P : ℕ → Prop := fun β => β ∈ B ∧ blockInnerValue sd β lam < 1
  let ψ' : ℕ → Space → Space := fun β => if P β then ψ β else fun _ => 0
  let D' : ℕ → Space → (Space →L[ℝ] Space) := fun β => if P β then Dψ β else fun _ => 0
  have eψ : ∀ β, P β → ψ' β = ψ β := fun β hp => ite_eq_left hp
  have eψ0 : ∀ β, ¬P β → ψ' β = fun _ => 0 := fun β hp => ite_eq_right hp
  have eD : ∀ β, P β → D' β = Dψ β := fun β hp => ite_eq_left hp
  have eD0 : ∀ β, ¬P β → D' β = fun _ => 0 := fun β hp => ite_eq_right hp
  have hadm' : ∀ β, MemLp (ψ' β) 2 volume ∧ AEStronglyMeasurable (D' β) volume ∧
      Integrable (fun y => entrySq (D' β y)) ∧ IsWeakGradientOf (ψ' β) (D' β) := by
    intro β
    by_cases hp : P β
    · rw [eψ β hp, eD β hp]
      exact hadm β
    · rw [eψ0 β hp, eD0 β hp]
      refine ⟨MemLp.zero', aestronglyMeasurable_const, ?_, fun φ _ j => by simp⟩
      simp [entrySq]
  have o1 : ∀ β β', β ≠ β' → ∫ y, inner ℝ (blockPart c x β y) (ψ' β' y) = 0 := by
    intro β β' h
    by_cases hp : P β'
    · rw [eψ β' hp]
      exact (horth β β' h).1
    · rw [eψ0 β' hp]
      simp
  have o2 : ∀ β β', β ≠ β' → ∫ y, inner ℝ (ψ' β y) (ψ' β' y) = 0 := by
    intro β β' h
    by_cases hp : P β
    · by_cases hq : P β'
      · rw [eψ β hp, eψ β' hq]
        exact (horth β β' h).2.1
      · rw [eψ0 β' hq]
        simp
    · rw [eψ0 β hp]
      simp
  have o3 : ∀ β β', β ≠ β' → ∫ y, entryInner (D' β y) (D' β' y) = 0 := by
    intro β β' h
    by_cases hp : P β
    · by_cases hq : P β'
      · rw [eD β hp, eD β' hq]
        exact (horth β β' h).2.2
      · rw [eD0 β' hq]
        simp [entryInner]
    · rw [eD0 β hp]
      simp [entryInner]
  refine ⟨ψ', D', fun β => ⟨(hadm' β).1, (hadm' β).2.1, (hadm' β).2.2.1, (hadm' β).2.2.2,
    (part_memLp hsd x β).sub (hadm' β).1⟩, fun β β' h => ⟨?_, o3 β β' h⟩, fun β => ?_⟩
  · have I1 := MeasureTheory.integrable_inner_of_memLp_two (part_memLp hsd x β) (part_memLp hsd x β')
    have I2 := MeasureTheory.integrable_inner_of_memLp_two (part_memLp hsd x β) (hadm' β').1
    have I3 := MeasureTheory.integrable_inner_of_memLp_two (hadm' β).1 (part_memLp hsd x β')
    have I4 := MeasureTheory.integrable_inner_of_memLp_two (hadm' β).1 (hadm' β').1
    have ec : (fun y => inner ℝ (ψ' β y) (blockPart c x β' y)) =
        fun y => inner ℝ (blockPart c x β' y) (ψ' β y) := funext fun y => real_inner_comm _ _
    simp only [inner_sub_left, inner_sub_right]
    rw [integral_sub, integral_sub I1 I3, integral_sub I2 I4, ec,
      part_orth hsd x h, o1 β β' h, o1 β' β (Ne.symm h), o2 β β' h]
    · ring
    · exact I1.sub I3
    · exact I2.sub I4
  · rw [blockSpectral_eq_min_inner, ← part_norm hsd x β]
    by_cases hp : P β
    · rw [eψ β hp, eD β hp, min_eq_right hp.2.le]
      exact hbd β hp.1 hp.2
    · rw [eψ0 β hp, eD0 β hp]
      have ez : (fun y : Space => entrySq ((fun _ : Space => (0 : Space →L[ℝ] Space)) y)) = fun _ => 0 := by
        funext y
        simp [entrySq]
      simp only [sub_zero]
      rw [ez, integral_zero, mul_zero, add_zero]
      by_cases hβ : β ∈ B
      · have hn : ¬ blockInnerValue sd β lam < 1 := fun h => hp ⟨hβ, h⟩
        rw [min_eq_left (not_lt.1 hn), one_mul]
      · have hz : ∀ y, blockPart c x β y = 0 := by
          intro y
          unfold blockPart
          refine Finset.sum_eq_zero fun b hb => ?_
          exact absurd ((Finset.mem_filter.1 hb).2 ▸ Finset.mem_image_of_mem c.blockIndex (Finset.mem_univ b)) hβ
        simp [hz]

end Internal.SpectralBlocks

open Internal.SpectralBlocks

theorem blockBound_of (_h1 : IntervalIdentityStatement) (_h2 : IntervalMinimalStatement)
    (_h3 : IntervalMonotoneStatement) (_h4 : IntervalClosedStatement) (_h5 : AxisClosedStatement)
    (h6 : BlockApproxStatement) : BlockBoundStatement := by
  intro k N c sd hsd lam hlam x
  obtain ⟨ψ, Dψ, hadm, horth, hbd⟩ := piece_of_approx h6 c sd hsd lam hlam x
  set B : Finset ℕ := Finset.univ.image c.blockIndex with hB
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Fin N)), c.blockIndex b ∈ B :=
    fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hA : ∀ β ∈ B, Adm (ψ β) (Dψ β) := fun β _ =>
    ⟨(hadm β).1, (hadm β).2.1, comp_memLp (hadm β).2.1 (hadm β).2.2.1, (hadm β).2.2.2.1⟩
  have hle := form_le (φ := fun y => ∑ b, x b • c.row b y) hlam (adm_sum ψ Dψ B hA)
  have ephi : ∀ y, (∑ b, x b • c.row b y) - ∑ β ∈ B, ψ β y = ∑ β ∈ B, (blockPart c x β y - ψ β y) := by
    intro y
    rw [Finset.sum_sub_distrib]
    congr 1
    unfold blockPart
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  simp only [ephi] at hle
  rw [sq_sum B (fun β y => blockPart c x β y - ψ β y) (fun β _ => (hadm β).2.2.2.2)
      (fun β _ β' _ hne => (horth β β' hne).1),
    grad_sum B Dψ (fun β hβ => (hA β hβ).2.2.1) (fun β _ β' _ hne => (horth β β' hne).2),
    Finset.mul_sum, ← Finset.sum_add_distrib] at hle
  refine hle.trans ((Finset.sum_le_sum fun β _ => hbd β).trans (le_of_eq ?_))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.1 hb).2]

end Spectral

end CellCert

end Breakdown
