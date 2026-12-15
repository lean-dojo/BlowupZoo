module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Sampling a family in a finitely generated space

## Motivation
Can a family be tested using only its actual values rather than an enclosing list of generators?

## The idea
Choose a basis for the smaller span from the family and lift each basis vector to an index.
Monotonicity of dimension bounds the number of indices by the size of the enclosing list.

## Main results
* `exists_samples_span_eq` (all): a finite subfamily with the original span.

## Relations
Uses `Submodule.exists_fun_fin_finrank_span_eq` for `SeparatedSolution.exists_modeError_samples`.

## What stays open
The indices are not computed. A proposed selection must still span the family.
-/

@[expose] public section

namespace PDE.Analysis

/-- A family contained in the span of a finite list has a spanning subfamily no larger than
the list. Its indices are chosen from the family itself, not from the enclosing list. -/
theorem exists_samples_span_eq {K V I J : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Fintype J] (family : I → V) (generators : J → V)
    (hspan : Submodule.span K (Set.range family) ≤ Submodule.span K (Set.range generators)) :
    ∃ n ≤ Fintype.card J, ∃ sample : Fin n → I,
      Submodule.span K (Set.range (family ∘ sample)) = Submodule.span K (Set.range family) := by
  classical
  let _ : FiniteDimensional K (Submodule.span K (Set.range generators)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  let _ := Submodule.finiteDimensional_of_le hspan
  obtain ⟨basis, hb, hbs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range family)
  choose sample hs using hb
  refine ⟨_, (Submodule.finrank_mono hspan).trans (finrank_range_le_card generators), sample, ?_⟩
  have heq : family ∘ sample = basis := funext hs
  rwa [heq]

end PDE.Analysis
