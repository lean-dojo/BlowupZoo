/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements

/-!
# A `C¹` field with zero divergence has zero divergence in the weak sense

An extended certificate asks that its adjoint fields be divergence free in the weak sense, and shape
data give `C¹` fields with zero divergence at every point.
`Breakdown.CellReduction.Instantiation.classicalDivergenceWeak_holds` links the two: for every `C¹`
field `v` on `ℝ³` with `div v = 0` and every test function `φ`, `∫ ∇φ · v = 0`. The proof integrates
by parts in each coordinate.
`Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition` passes it to
`Breakdown.CellReduction.Instantiation.adjointField_holds_of`.

## Motivation

The adjoint fields of an extended certificate must be divergence free in the weak sense:
`∫ ∇φ · ζ = 0` for every test function `φ`. The fields defined by shape data are `C¹` and
divergence free pointwise. Does the weak statement follow? This module proves the general
fact. It serves the instantiation of the extended certificate by shape data, a step of the
cell layer (question `unforced`).

## The idea

Write `∇φ · v = ∑ᵢ vᵢ ∂ᵢφ`. For each `i` the functions `vᵢ ∂ᵢφ`, `∂ᵢvᵢ φ` and `vᵢ φ` are
continuous with compact support, so integration by parts gives `∫ vᵢ ∂ᵢφ = -∫ ∂ᵢvᵢ φ`. The
sum over `i` is `-∫ (div v) φ`, which is zero.

## Main results

* **general lemma** `Breakdown.CellReduction.Instantiation.classicalDivergenceWeak_holds`: the
  proposition `ClassicalDivergenceWeakHolds`: for every `C¹` field `v` on `ℝ³` with
  `div v = 0` at every point and every smooth `φ` with compact support, `∫ ∇φ · v = 0`.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstanceStatements`, which states
`Breakdown.CellReduction.Instantiation.ClassicalDivergenceWeakHolds`; the divergence is
`Breakdown.divergenceAt` and the test functions are `Breakdown.IsTestFunction`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes the result to
`Breakdown.CellReduction.Instantiation.adjointField_holds_of`;
`NavierStokes.Unforced.CertTorus.CertificateCorollary` uses it too.

The module uses the shared lemmas `Breakdown.lin_expand` of `NavierStokes.Unforced.Space.Coord`, and
`Breakdown.coord_fderiv` of `NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

namespace Internal

end Internal

open Internal

/-- For every `C¹` field `v` on `ℝ³` with `div v = 0` at every point and every smooth `φ` with
compact support, `∫ ∇φ · v = 0`. This is the proposition `ClassicalDivergenceWeakHolds`. -/
theorem classicalDivergenceWeak_holds : ClassicalDivergenceWeakHolds := by
  intro v hv hdiv φ hφ
  obtain ⟨hφs, hφc⟩ := hφ
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hvc : Continuous v := hv.continuous
  have hv' : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hφ' : Continuous (fderiv ℝ φ) := hφs.continuous_fderiv (by simp)
  have hcoord : ∀ i : Fin 3, Continuous fun y => v y i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp hvc
  have hcoordd : ∀ i : Fin 3, Differentiable ℝ fun y => v y i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiable.comp hvd
  have hdcoord : ∀ i : Fin 3, Continuous fun y => fderiv ℝ v y (unitVector i) i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp (hv'.clm_apply continuous_const)
  have hintA : ∀ i : Fin 3, Integrable (fun y => v y i * fderiv ℝ φ y (unitVector i)) :=
    fun i => ((hcoord i).mul (hφ'.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun y => v y i) (hφc.fderiv_apply (𝕜 := ℝ) (unitVector i)))
  have hintB : ∀ i : Fin 3, Integrable (fun y => fderiv ℝ v y (unitVector i) i * φ y) :=
    fun i => ((hdcoord i).mul hφs.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun y => fderiv ℝ v y (unitVector i) i) hφc)
  have hterm : ∀ i : Fin 3,
      ∫ y, v y i * fderiv ℝ φ y (unitVector i) = - ∫ y, fderiv ℝ v y (unitVector i) i * φ y := by
    intro i
    have h1 : Integrable (fun y => fderiv ℝ (fun x => v x i) y (unitVector i) * φ y) := by
      simp_rw [coord_fderiv hvd i]
      exact hintB i
    have h3 : Integrable (fun y => v y i * φ y) :=
      ((hcoord i).mul hφs.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left (f := fun y => v y i) hφc)
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 (hintA i) h3
      (fun x _ => hcoordd i x) (fun x _ => hφd x)
    simpa only [coord_fderiv hvd i] using this
  have hexp : ∀ y, fderiv ℝ φ y (v y) = ∑ i : Fin 3, v y i * fderiv ℝ φ y (unitVector i) :=
    fun y => lin_expand _ _
  calc ∫ y, fderiv ℝ φ y (v y) = ∑ i : Fin 3, ∫ y, v y i * fderiv ℝ φ y (unitVector i) := by
        simp_rw [hexp]
        exact integral_finsetSum _ fun i _ => hintA i
    _ = - ∑ i : Fin 3, ∫ y, fderiv ℝ v y (unitVector i) i * φ y := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hterm i
    _ = - ∫ y, divergenceAt v y * φ y := by
        rw [← integral_finsetSum _ fun i _ => hintB i]
        congr 2
        ext y
        simp only [divergenceAt, Finset.sum_mul]
    _ = 0 := by simp [hdiv]

end Instantiation

end CellReduction

end Breakdown
