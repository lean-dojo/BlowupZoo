/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Transfer.StatementsAbstract
public import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# A section of a projection of finite rank with values in a dense subspace

A bounded projection `Pu` with range of finite dimension maps every dense subspace `C'` onto its
range, so it has a section with values in `C'`. The main result is `Breakdown.exists_section`, the
proposition `SectionStatement`: there is a bounded linear `J` with `Pu J = Pu` and `J x` in `C'` for
all `x`. `Breakdown.stepData` in `NavierStokes.Unforced.Transfer.Exports` passes it to
`Breakdown.stepData_of`, and `NavierStokes.Unforced.Frac.ScaledExports` reuses it.

## Motivation

The transfer theorem asks for initial data in a prescribed dense subspace, for example the
test fields. The correction of the initial value lies in the finite-dimensional unstable
space of the period map. Can it be taken in the dense subspace? (question `unforced`) The
module proves a statement of linear algebra that allows this, for the transfer theorem.

## The idea

Let `Pu` be a bounded projection with range of finite dimension and `C'` a dense subspace.
The image `Pu C'` is a subspace of the range, hence closed, and it is dense in the range
because `Pu` is continuous. So `Pu C'` is the whole range. Choose for each vector of a basis
of the range a preimage in `C'`, extend linearly to a map `J₀` from the range to `C'`, and
put `J = J₀ ∘ Pu`. Then `Pu J = Pu` and `J` has values in `C'`.

## Main results

* **general lemma** `Breakdown.exists_section`: the proposition `SectionStatement`: for every Banach
  space, every bounded `Pu` with `Pu Pu = Pu` and range of finite dimension, and every dense
  subspace `C'`, there is a bounded linear `J` with `Pu J = Pu` and `J x` in `C'` for all `x`.

## Relations

The statement is defined in `NavierStokes.Unforced.Transfer.StatementsAbstract`.
`Breakdown.stepData_of` applies it to the projection of the spectral dichotomy, and
`NavierStokes.Unforced.Frac.ScaledExports` reuses it.

The module uses the shared lemmas `PDE.Analysis.exists_preimage_of_dense` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing: the statement is about normed spaces and does not mention the equations.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

/-- A projection with range of finite dimension has a section with values in a given dense subspace.
In full: for every Banach space, every bounded `Pu` with `Pu Pu = Pu` and range of finite dimension,
and every dense subspace `C'`, there is a bounded linear `J` with `Pu J = Pu` and `J x` in `C'` for
all `x`. The proof chooses with `PDE.Analysis.exists_preimage_of_dense` a preimage in `C'` of each
vector of a basis of the range, extends linearly to a map `J₀` on the range, and takes
`J = J₀ ∘ Pu`. -/
theorem exists_section : SectionStatement := by
  intro X _ _ _ Pu C' _ hfin hd
  set V := LinearMap.range (Pu : X →ₗ[ℝ] X)
  have : FiniteDimensional ℝ V := hfin
  let b := Module.finBasis ℝ V
  have hpre : ∀ i, ∃ c ∈ C', Pu c = (b i : X) := fun i =>
    exists_preimage_of_dense Pu C' hfin hd (b i) (b i).2
  choose c hcC hcP using hpre
  let J₀ : V →ₗ[ℝ] X := b.constr ℝ c
  have hJ₀ : ∀ v : V, Pu (J₀ v) = v := by
    have h : (Pu : X →ₗ[ℝ] X).comp J₀ = V.subtype := by
      refine b.ext fun i => ?_
      simp [J₀, hcP]
    intro v
    exact LinearMap.congr_fun h v
  have hJ₀C : ∀ v : V, J₀ v ∈ C' := by
    intro v
    have hr : LinearMap.range J₀ ≤ C' := by
      rw [Module.Basis.constr_range]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hcC i)
    exact hr (LinearMap.mem_range_self J₀ v)
  let R : X →L[ℝ] V := Pu.codRestrict V (fun x => LinearMap.mem_range_self (Pu : X →ₗ[ℝ] X) x)
  refine ⟨(LinearMap.toContinuousLinearMap J₀).comp R, ?_, ?_⟩
  · ext x
    change Pu ((LinearMap.toContinuousLinearMap J₀) (R x)) = Pu x
    rw [LinearMap.coe_toContinuousLinearMap', hJ₀]
    rfl
  · intro x
    exact hJ₀C _

end Breakdown
