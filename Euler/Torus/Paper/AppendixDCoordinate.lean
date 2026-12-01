/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixDCoordinate.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.AppendixD

/-!
# Appendix D: the power bound (D.6) with sums of coordinate derivatives

## Motivation

In Appendix D of the paper the size of the label derivatives of order `m` of a coefficient is
`|c|_m`, a sum of suprema of coordinate derivatives, and (D.6) asks `|c|_m ≤ C_m 𝖣^{C(m+1)}`.
The module `Euler.Torus.Paper.AppendixD` states Lemma D.2 with the operator norm of the full
derivative of order `m` in place of `|c|_m`. Is that the same hypothesis? This module proves
that it is, for the sum over all ordered lists of `m` coordinates: the two forms of (D.6) are
equivalent with the same exponent, only the constants `C_m` change. It is a step towards the
statements of Lemma D.2 in the notation of the paper, which Proposition 5.1 applies to the
coefficients of a parent. Neither main theorem uses this module.

## The idea

A derivative of order `m` at a point is a multilinear map of `m` vectors of `ℝ³`. Each of its
`3^m` coordinate components is its value on a list of basis vectors, so it is at most the
operator norm. Conversely, expanding each of the `m` vectors in the basis shows that the
operator norm is at most the sum of the `3^m` components. So a bound for the operator norm
gives the same bound for each component, and `3^m` times it for their sum; and a bound for
the sum gives the same bound for the operator norm. The power of `𝖣` is not touched.

## Main results

* **definition** `TorusEuler.appendixCoefficientCoordinateNorm`: the sum, over all ordered
  lists `β` of `m` coordinates, of the supremum over `(t, x)` of `|∂_β c(t, x)|`.
* **definition** `TorusEuler.FiniteCoefficientCoordinatePower`: the bound (D.6) for these sums:
  `c(t, ·)` is smooth, each coordinate derivative is bounded, and the sum of order `m` is at
  most `C_m D^{a(m+1)}`, with constants `C_m ≥ 1`.
* **lemma** `TorusEuler.finiteCoefficientPower_iff_coordinate`: for `D ≥ 1` and every family `c`
  with values in a normed algebra, `FiniteCoefficientPower D a c` holds exactly when
  `FiniteCoefficientCoordinatePower D a c` holds.

## Relations

`TorusEuler.FiniteCoefficientPower` and the three parts of Lemma D.2 for it are in
`Euler.Torus.Paper.AppendixD`. `Euler.Torus.Paper.AppendixDMultiIndex` uses the equivalence
proved here to pass to sums with one term for each multi-index, which is the quantity `|c|_m`
of the paper, and restates Lemma D.2 for them.

## What stays open

The sum here runs over ordered lists, so a multi-index is counted several times; the sum
over multi-indices is in `Euler.Torus.Paper.AppendixDMultiIndex`. The constants of the two
forms differ by the factor `3^m`. Nothing is proved here about a particular coefficient.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {I A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The exact-order coordinate sum, using all ordered coordinate words:
`appendixCoefficientCoordinateNorm m c` is the sum, over all lists `β` of `m` coordinates, of
the supremum over the index `t` and the point `x` of the norm of the coordinate derivative
`∂_β c(t, x)`. A supremum over an unbounded set counts as zero here, so the definition is used
together with the boundedness clause of `FiniteCoefficientCoordinatePower`. -/
def appendixCoefficientCoordinateNorm (m : ℕ) (c : I → Vec3 → A) : ℝ :=
  ∑ β : Fin m → Fin 3, sSup (insert 0 (range fun p : I × Vec3 =>
    ‖iteratedFDeriv ℝ m (c p.1) p.2 (fun j => coordinateDirection (β j))‖))

/-- Bounds on all actual coordinate components, by order. Finite sums
over the distinct multi-indices obey the same bound after changing the
order-dependent prefactor. `FiniteCoefficientCoordinatePower D a c` says that every `c(t, ·)` is
smooth and that there are constants `C_m ≥ 1` such that each coordinate derivative of order `m`
is bounded in `(t, x)` and `appendixCoefficientCoordinateNorm m c ≤ C_m D^{a(m+1)}` for every
`m`. This is (D.6) with the sum over ordered lists of coordinates. -/
def FiniteCoefficientCoordinatePower (D : ℝ) (a : ℕ) (c : I → Vec3 → A) : Prop :=
  (∀ t, ContDiff ℝ ∞ (c t)) ∧ ∃ C : ℕ → ℝ, (∀ m, 1 ≤ C m) ∧
    (∀ (m : ℕ) (β : Fin m → Fin 3), BddAbove (insert 0 (range fun p : I × Vec3 =>
      ‖iteratedFDeriv ℝ m (c p.1) p.2 (fun j : Fin m => coordinateDirection (β j))‖))) ∧
    ∀ m, appendixCoefficientCoordinateNorm m c ≤ C m * D ^ (a * (m + 1))

private theorem appendixOpNorm_le_coordinateSum {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec3) A) :
    ‖D‖ ≤ ∑ β : Fin m → Fin 3, ‖D (fun i => coordinateDirection (β i))‖ := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro p
  have h := D.toMultilinearMap.map_sum (fun j i => p j i • coordinateDirection i)
  have hsum : (fun j => ∑ i, p j i • coordinateDirection i) = p :=
    funext fun j => sum_coordinateDirection (p j)
  rw [hsum] at h
  change D p = ∑ β : Fin m → Fin 3, D (fun j => p j (β j) • coordinateDirection (β j)) at h
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [show D (fun j => p j (β j) • coordinateDirection (β j)) =
    (∏ j, p j (β j)) • D (fun j => coordinateDirection (β j)) from
      D.toMultilinearMap.map_smul_univ _ _, norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun j _ => PiLp.norm_apply_le (p j) (β j))) (norm_nonneg _)

/-- The two formulations of (D.6) have the same slope in derivative order: for `D ≥ 1`, a
family `c` satisfies `FiniteCoefficientPower D a c`, the bound for the operator norms of the
derivatives, exactly when it satisfies `FiniteCoefficientCoordinatePower D a c`, the bound for
the sums of coordinate derivatives, with the same exponent `a`. The module on multi-indices
builds on this equivalence. From operator norms to coordinates each component is at most the
norm, and the constants grow by `3^m`; from coordinates to operator norms the norm of a
multilinear map is at most the sum of its components on the basis vectors. -/
theorem finiteCoefficientPower_iff_coordinate {D : ℝ} (hD : 1 ≤ D) {a : ℕ} {c : I → Vec3 → A} :
    FiniteCoefficientPower D a c ↔ FiniteCoefficientCoordinatePower D a c := by
  constructor
  · rintro ⟨hs, C, hC, h⟩
    have hpoint (m : ℕ) (β : Fin m → Fin 3) (p : I × Vec3) :
        ‖iteratedFDeriv ℝ m (c p.1) p.2 (fun j => coordinateDirection (β j))‖ ≤
          C m * D ^ (a * (m + 1)) := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simpa [coordinateDirection] using h m p.1 p.2
    have hupper (m : ℕ) (β : Fin m → Fin 3) :
        C m * D ^ (a * (m + 1)) ∈ upperBounds (insert 0 (range fun p : I × Vec3 =>
          ‖iteratedFDeriv ℝ m (c p.1) p.2 (fun j => coordinateDirection (β j))‖)) := by
      rintro y (rfl | ⟨p, rfl⟩)
      · have := zero_le_one.trans hD
        exact mul_nonneg (zero_le_one.trans (hC m)) (by positivity)
      · exact hpoint m β p
    refine ⟨hs, fun m => (3 : ℝ) ^ m * C m, fun m =>
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hC m),
      fun m β => ⟨_, hupper m β⟩, fun m => ?_⟩
    unfold appendixCoefficientCoordinateNorm
    calc
      _ ≤ ∑ _β : Fin m → Fin 3, C m * D ^ (a * (m + 1)) :=
        Finset.sum_le_sum fun β _ => csSup_le ⟨0, mem_insert _ _⟩ (hupper m β)
      _ = _ := by simp [mul_assoc]
  · rintro ⟨hs, C, hC, hb, h⟩
    refine ⟨hs, C, hC, fun m t x => ?_⟩
    refine (appendixOpNorm_le_coordinateSum _).trans
      ((Finset.sum_le_sum fun β _ => le_csSup (hb m β) (mem_insert_of_mem _ (mem_range_self (t, x)))).trans ?_)
    exact h m

end

end TorusEuler
