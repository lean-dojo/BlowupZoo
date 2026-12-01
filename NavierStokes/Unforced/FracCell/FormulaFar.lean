/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StFormulaProof

/-!
# The far part of the cell form as a matrix on the augmented vector

## Motivation

The far part of the form of a cell is a Hermitian form, given by a kernel, of the low
coefficients with index in the far support and of the multipliers. The exact formula of the
cell works with the augmented vector, indexed by the whole low support. Is the far part the
value of a matrix on that vector? This module proves it. It serves the analogue with
fractional dissipation, in the cell calculus (question `unforced`).

## The idea

The far form is the real part of the double sum of `conj(v_i) K(i, i') v_i'` over the far
support together with the multiplier indices, where `v` lists the low coefficients, `κ` and
`ζ`. The far matrix has the entry `K(i, i')` when both indices are in the far support or are
multiplier indices, and zero otherwise. If the far support is contained in the low support,
the sum over the augmented indices of a function that vanishes outside the far support is
the sum over the far support. This identifies the two expressions.

## Main results

* **all** `Breakdown.CellCert.CellFormula.farIdentity`: the proposition
  `FarIdentityStatement`: for all data of a cell (box, scalars, bases, rows) with far support
  inside the low support, and every field tuple `x` and vector `ζ`, the far form of `x` equals
  the value of the far matrix at the augmented vector of `x` and `ζ`.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaFarInternal.farMatrix_eq`: the entry of
  the far matrix as the kernel on the indices of the far support, and zero elsewhere.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaFarInternal.sum_aug`: the reindexing of a
  sum over the augmented indices as a sum over the far support.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCell.FormulaDefs`, the far matrix in
`NavierStokes.Unforced.FracCell.StatementDefs` and the far form in
`NavierStokes.Unforced.FracCell.CellDataDefs`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, as a hypothesis of
`Breakdown.CellCert.CellFormula.exactFormula_represents_of`.

## What stays open

Nothing: the identity is algebra on finite sums and is proved as stated. It has no hypothesis
on the field.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

open CellAnalysis CellAnalysis.CellScalars

namespace FormulaFarInternal

open Classical

variable {k N slots : ℕ} (S : CellScalars) (R : CellRows N slots k)

theorem farMatrix_eq (e e' : Aug S k) :
    farMatrix S R e e' =
      if augToFar S e ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)) ∧ augToFar S e' ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)) then
        R.farKernel (augToFar S e) (augToFar S e') else 0 := by
  have key : ∀ e : Aug S k, (∀ i, e = Sum.inl i → i.1 ∈ R.farSupport) ↔
      augToFar S e ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)) := by
    rintro (i | j)
    · simp [augToFar, Finset.inl_mem_disjSum]
    · simp [augToFar, Finset.inr_mem_disjSum]
  unfold farMatrix
  by_cases h : augToFar S e ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)) ∧ augToFar S e' ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k))
  · rw [ite_eq_left ((and_congr (key e) (key e')).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((and_congr (key e) (key e')).mp h')), ite_eq_right h]

theorem sum_aug (hsub : R.farSupport ⊆ lowSupport S) (h : LowIndex ⊕ (Fin k ⊕ Fin k) → ℂ) :
    ∑ e : Aug S k, (if augToFar S e ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)) then h (augToFar S e) else 0) =
      ∑ i ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)), h i := by
  rw [Fintype.sum_sum_type, Finset.sum_disjSum]
  congr 1
  · have h1 : ∀ i : LowSupp S,
        (if augToFar S (Sum.inl i : Aug S k) ∈ R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)) then h (augToFar S (Sum.inl i : Aug S k)) else 0) =
          (fun j : LowIndex => if j ∈ R.farSupport then h (Sum.inl j) else 0) i.1 := by
      intro i
      simp [augToFar, Finset.inl_mem_disjSum]
    rw [Finset.sum_congr rfl (fun i _ => h1 i),
      Finset.sum_coe_sort (lowSupport S) (fun j : LowIndex => if j ∈ R.farSupport then h (Sum.inl j) else 0),
      ← Finset.sum_subset hsub (f := fun j : LowIndex => if j ∈ R.farSupport then h (Sum.inl j) else 0)
        (fun j _ hj => ite_eq_right hj)]
    exact Finset.sum_congr rfl (fun j hj => ite_eq_left hj)
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [augToFar, Finset.inr_mem_disjSum]

end FormulaFarInternal

open Classical FormulaFarInternal in
theorem farIdentity : FarIdentityStatement := by
  intro k N slots c K S B R hsub x ζ
  set T := R.farSupport.disjSum (Finset.univ : Finset (Fin k ⊕ Fin k)) with hT
  set fv := farVector c K S B x ζ with hfv
  have hu : augVector c K S B x ζ = fun e => fv (augToFar S e) := by
    funext e
    rcases e with i | i | i <;> rfl
  have step : ∀ e : Aug S k,
      star (fv (augToFar S e)) * ∑ e' : Aug S k, farMatrix S R e e' * fv (augToFar S e') =
        if augToFar S e ∈ T then
          ∑ i' ∈ T, star (fv (augToFar S e)) * R.farKernel (augToFar S e) i' * fv i' else 0 := by
    intro e
    by_cases he : augToFar S e ∈ T
    · rw [ite_eq_left he, ← sum_aug S R hsub (fun i' => star (fv (augToFar S e)) * R.farKernel (augToFar S e) i' * fv i'),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [farMatrix_eq]
      by_cases he' : augToFar S e' ∈ T
      · rw [ite_eq_left ⟨he, he'⟩, ite_eq_left he']
        ring
      · rw [ite_eq_right (fun h => he' h.2), ite_eq_right he']
        ring
    · rw [ite_eq_right he]
      have : ∀ e' : Aug S k, farMatrix S R e e' * fv (augToFar S e') = 0 := by
        intro e'
        rw [farMatrix_eq, ite_eq_right (fun h => he h.1), zero_mul]
      simp [this]
  unfold farFormValue quadFormValue
  rw [hu]
  simp only [dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_congr rfl (fun e _ => step e),
    sum_aug S R hsub (fun i => ∑ i' ∈ T, star (fv i) * R.farKernel i i' * fv i')]
  rfl

end Breakdown.CellCert.CellFormula
