/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshDefs

/-!
# The delay forms of a mesh vanish on the states of admissible fields

## Motivation

The cells of a mesh exchange finitely many moments of the field, one per slot of a `CellSplit`.
A delay slot carries no datum of its own: its moment is a fixed linear combination of other
moments, and the split has one quadratic form per delay slot. This module proves the clause
`delay_vanish` of `IsCellSplit`: each delay form is zero on the state of every admissible
field. It serves the analogue with fractional dissipation (question `unforced`), in the
passage from the cells to the cell certificate.

## The idea

By the field `delay_form` of `IsMeshData`, the delay form of the slot `j` is the square of a
linear functional: the entry of the state at the delay slot minus the combination `delayRow j`
of the other entries. The state of a field is its vector of moments plus `freeMap ζ`. The
canonical moment of a delay slot is defined by the expansion `delayExpansion` into moments of
slots that are not delay slots, and the field `expansion_consistent` says that this expansion
agrees with `delayRow`. The field `delay_free` gives the same relation for the rows of
`freeMap`. So the functional vanishes on the state, and its square too.

## Main results

* **all** `Breakdown.CellCert.CellCoordinates.delayVanish_of`: let `M` be mesh data with
  `IsMeshData α c Sp M`, and let the moments of the split be the canonical moments of the mesh,
  `Sp.moment x = M.canonicalMoment c x` for all `x`. Then for every delay index `j`, every
  admissible `x` and every `ζ`, the value of `Sp.delayForm j` at `Sp.stateOf x ζ` is zero.

## Relations

`Breakdown.CellCert.CellCoordinates.MeshData` and `Breakdown.CellCert.CellCoordinates.IsMeshData`
are defined in `NavierStokes.Unforced.FracCell.StatementDefs`, and
`Breakdown.CellCert.Assembly.CellSplit.IsCellSplit` in
`NavierStokes.Unforced.FracCell.AssemblyDefs`. The theorem is used by
`NavierStokes.Unforced.FracCell.FinalChain`.

The module uses the shared lemma `Breakdown.CellCert.CellCoordinates.sum_rowEntries` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`.

## What stays open

That the moments of the split are the canonical moments of the mesh is a hypothesis.
`IsMeshData` is a hypothesis too; a cell system supplies it.
-/

@[expose] public section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula Matrix

namespace MeshDelayVanishInternal

end MeshDelayVanishInternal

open MeshDelayVanishInternal in
open Classical in
theorem delayVanish_of (α : ℝ) {k N : ℕ} (c : FracCellData k N) (Sp : CellSplit k N) (M : MeshData k N Sp)
    (hM : IsMeshData α c Sp M) (hmom : ∀ x, Sp.moment x = M.canonicalMoment c x) :
    ∀ j x, IsAdmissible c x → ∀ ζ : Fin k → ℝ, Finite.quadValue (Sp.delayForm j) (Sp.stateOf x ζ) = 0 := by
  intro j x _ ζ
  set m := M.canonicalMoment c x with hm
  set F := Sp.freeMap *ᵥ ζ with hFdef
  set g : Fin Sp.slots → ℝ := fun l => if M.IsDelaySlot l then 0 else M.baseMoment c x l with hg
  set E : Fin Sp.slots → Fin Sp.slots → ℝ := fun i l =>
    if M.IsDelaySlot i then rowEntries (M.delayExpansion i) l else if i = l then 1 else 0 with hE
  have hzero : ∀ i l, M.IsDelaySlot l → rowEntries (M.delayExpansion i) l = 0 := by
    intro i l hl
    unfold rowEntries
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    rw [ite_eq_right]
    rintro rfl
    exact hM.expansion_base i p hp hl
  have hmE : ∀ i, m i = ∑ l, E i l * g l := by
    intro i
    by_cases hi : M.IsDelaySlot i
    · have h1 : m i = ((M.delayExpansion i).map (fun p => p.2 * M.baseMoment c x p.1)).sum := by
        rw [hm]
        unfold MeshData.canonicalMoment
        rw [ite_eq_left hi]
      rw [h1]
      simp only [hE, ite_eq_left hi]
      rw [sum_rowEntries]
      congr 1
      apply List.map_congr_left
      intro p hp
      simp only [hg, ite_eq_right (hM.expansion_base i p hp)]
    · have h1 : m i = M.baseMoment c x i := by
        rw [hm]
        unfold MeshData.canonicalMoment
        rw [ite_eq_right hi]
      rw [h1]
      simp only [hE, ite_eq_right hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hg]
  have hmomrow : m (M.delaySlot j) = ((M.delayRow j).map (fun p => p.2 * m p.1)).sum := by
    have hds : M.IsDelaySlot (M.delaySlot j) := ⟨j, rfl⟩
    rw [hmE (M.delaySlot j)]
    have hstep : ∀ l, E (M.delaySlot j) l * g l = (∑ i, rowEntries (M.delayRow j) i * E i l) * g l := by
      intro l
      by_cases hl : M.IsDelaySlot l
      · simp only [hg, ite_eq_left hl, mul_zero]
      · congr 1
        rw [sum_rowEntries]
        simp only [hE, ite_eq_left hds]
        rw [hM.expansion_consistent j l hl]
    rw [Finset.sum_congr rfl (fun l _ => hstep l), ← sum_rowEntries]
    simp only [hmE, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfreerow : F (M.delaySlot j) = ((M.delayRow j).map (fun p => p.2 * F p.1)).sum := by
    rw [← sum_rowEntries]
    simp only [hFdef, Matrix.mulVec, dotProduct]
    have : ∀ i, Sp.freeMap (M.delaySlot j) i = ∑ l, rowEntries (M.delayRow j) l * Sp.freeMap l i := by
      intro i
      rw [hM.delay_free j i, sum_rowEntries]
    simp only [this, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdot : M.delayVector j ⬝ᵥ Sp.stateOf x ζ = 0 := by
    have hs : Sp.stateOf x ζ = Sum.elim (m + F) ζ := by
      unfold CellSplit.stateOf
      rw [hmom x]
    rw [hs]
    unfold MeshData.delayVector
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [sum_rowEntries, sum_rowEntries, hmomrow, hfreerow]
    ring
  unfold Finite.quadValue
  rw [hM.delay_form j, Matrix.vecMulVec_mulVec, hdot]
  simp

end CellCoordinates

end CellCert

end Breakdown
