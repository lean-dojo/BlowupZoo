module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Reconstructing spatial fields from time samples

## Motivation
When do the same sample times recover a polynomial evolution at every spatial point?

## The idea
Interpolate the scalar polynomial at each point. The cardinal weights depend on the nodes,
not on the point, so the result is an identity of fields.

## Main results
* `PDE.Analysis.eq_sum_smul_samples_of_polynomial` (all): reconstruction on an arbitrary set.

## Relations
Uses `Lagrange.eq_interpolate`; the Poisson-error slab calculation uses the field identity.

## What stays open
The degree and the polynomial representation of any computed field have to be supplied.
-/

public section

namespace PDE.Analysis

/-- A field polynomial in time at each point is a combination of its nodal fields with the
same cardinal weights. Only the restriction of each scalar polynomial to `S` matters. -/
theorem eq_sum_smul_samples_of_polynomial {K X : Type*} [Field K] {n : ℕ} {S : Set K}
    (F : K → X → K) (node : Fin n → K) (hinj : Function.Injective node)
    (hin : ∀ i, node i ∈ S) (hF : ∀ x, ∃ p : Polynomial K, p.degree < n ∧
      ∀ t ∈ S, F t x = p.eval t) {t : K} (ht : t ∈ S) :
    F t = ∑ i, (Lagrange.basis Finset.univ node i).eval t • F (node i) := by
  classical
  funext x
  obtain ⟨p, hdeg, h⟩ := hF x
  have hp := Lagrange.eq_interpolate (s := Finset.univ) (v := node) (f := p) hinj.injOn
    (by simpa using hdeg)
  rw [h t ht]
  conv_lhs => rw [hp]
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Finset.sum_apply, h _ (hin _),
    mul_comm]

end PDE.Analysis
