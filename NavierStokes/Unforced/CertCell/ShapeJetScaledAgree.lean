/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeJetScaled
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Sums

/-!
# Scaled jets and plain jets define the same spline

The scaled form of the jets of a spline is converted to plain jet coefficients by a matrix, which
must not change the spline. `Breakdown.CertCell.GivenShape.scaledSplineAgreementHolds` proves it:
for every scaled jet spline `H` whose base axes are jet axes on `[0, 1]` and `[-1, 1]`, the spline
of the converted jets and that of `H` have the same mesh and pieces. On each cell the polynomial of
a scaled degree of freedom is a combination of the plain basis polynomials, with the coefficients
`convert`. `NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses the theorem.

## Motivation

The scaled form of the jets of a spline is converted to plain jet coefficients by a
matrix. This module proves that the conversion does not change the spline
(`ScaledSplineAgreementHolds`). It serves the given field of the cell layer (question
`unforced`).

## The idea

On each cell the polynomial of a scaled degree of freedom is a combination of the plain
basis polynomials with the coefficients `convert`. For a node this is the factor
`scale^(-p)`. For a bubble, `(1 - ξ²)^n` with `ξ` the cell variable is
`(4/(b - a)²)^n ((X - a)(b - X))^n`, and `P_j(ξ)` expanded in powers of
`ξ = (2/(b - a))(X - (a + b)/2)` gives the plain bubbles `((X - a)(b - X))^n (X - (a+b)/2)^s`
with the coefficients of `symmetricJacobi (2n) j`; the degree of that polynomial is at
most `j`, below the number of bubbles. Inserting the expansion in both variables of a
piece and exchanging the order of the four sums gives the piece of the spline with the
converted coefficients.

## Main results

* **all** `Breakdown.CertCell.GivenShape.scaledSplineAgreementHolds`: the proposition
  `ScaledSplineAgreementHolds`. For every scaled jet spline `H` whose base axes are jet axes
  on `[0, 1]` and `[-1, 1]`, `H.toJet.toSpline` and `H.toSpline` have the same mesh and the
  same pieces.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.scaledAxis_dofPoly_sum`: for a scaled
  axis with increasing breaks, a cell `i` and a degree of freedom `d'`, the sum over the
  plain degrees of freedom `d` of `convert d d'` times the plain polynomial of `d` on the
  cell is the scaled polynomial of `d'`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.jacobiBubble_expand`: for `b ≠ a` and
  `j < bc`, the sum over `s < bc` of the stated coefficients times `bubblePoly n s a b` is
  `jacobiBubble n j c a b`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.symmetricJacobi_natDegree_le`: the
  degree of `symmetricJacobi α j` is at most `j`.

There are 6 further public declarations: the real form of the bubble expansion, embedded
sums, and an exchange of four sums.

## Relations

The statement and the scaled polynomials are defined in
`NavierStokes.Unforced.CertCell.ShapeJetScaled`, the conversion matrix in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is used by
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`, where it is one field of
`Breakdown.CertCell.GivenShape.ScaledJetParts`.

## What stays open

Nothing: the statement holds for all scaled jet splines on the two reference intervals.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount)
open Polynomial

namespace Internal

/-- The degree of `symmetricJacobi α j` is at most `j`. -/
theorem symmetricJacobi_natDegree_le (α j : ℕ) : (symmetricJacobi α j).natDegree ≤ j := by
  unfold symmetricJacobi
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : ((X : ℝ[X]) - 1).natDegree ≤ 1 := by
    rw [← C_1]; exact natDegree_X_sub_C_le _
  have h2 : ((X : ℝ[X]) + 1).natDegree ≤ 1 := by
    rw [← C_1]; exact natDegree_add_le_of_degree_le (by simp) (by simp)
  refine natDegree_mul_le.trans ?_
  refine (Nat.add_le_add ((natDegree_C_mul_le _ _).trans natDegree_pow_le) natDegree_pow_le).trans ?_
  have h3 : (j - i) * ((X : ℝ[X]) - 1).natDegree ≤ j - i := by
    simpa using Nat.mul_le_mul_left (j - i) h1
  have h4 : i * ((X : ℝ[X]) + 1).natDegree ≤ i := by
    simp
  omega

theorem jacobiBubble_real_expand (n j bc : ℕ) (c a b : ℝ) (hh : b - a ≠ 0) (hj : j < bc) :
    ∑ s ∈ Finset.range bc, C (c * (4 / (b - a) ^ 2) ^ n * (2 / (b - a)) ^ s * (symmetricJacobi (2 * n) j).coeff s) *
      (((X - C a) * (C b - X)) ^ n * (X - C ((a + b) / 2)) ^ s) =
      C c * (1 - cellVariable a b ^ 2) ^ n * (symmetricJacobi (2 * n) j).comp (cellVariable a b) := by
  have hdeg : (symmetricJacobi (2 * n) j).natDegree < bc :=
    lt_of_le_of_lt (symmetricJacobi_natDegree_le _ _) hj
  apply Polynomial.funext
  intro x
  have hv : (cellVariable a b).eval x = 2 / (b - a) * (x - (a + b) / 2) := by
    simp only [cellVariable, eval_sub, eval_mul, eval_C, eval_X]
    field_simp
  have h1 : 1 - (2 / (b - a) * (x - (a + b) / 2)) ^ 2 = 4 / (b - a) ^ 2 * ((x - a) * (b - x)) := by
    field_simp
    ring
  rw [eval_mul, eval_comp, eval_eq_sum_range' hdeg, eval_mul, eval_pow, eval_sub, eval_one, eval_pow, hv, h1,
    eval_C, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  simp only [mul_pow]
  ring

theorem bubblePoly_eq_map (n s : ℕ) (a b : ℝ) :
    bubblePoly n s a b = ((((X - C a) * (C b - X)) ^ n * (X - C ((a + b) / 2)) ^ s : ℝ[X])).map (algebraMap ℝ ℂ) := by
  simp [bubblePoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]

/-- For `b ≠ a` and `j < bc`, `jacobiBubble n j c a b` is a combination of the plain bubbles
`bubblePoly n s a b` with `s < bc`. The coefficient of `bubblePoly n s a b` is
`c (4/(b - a)^2)^n (2/(b - a))^s` times the coefficient of degree `s` of
`symmetricJacobi (2 * n) j`. -/
theorem jacobiBubble_expand (n j bc : ℕ) (c a b : ℝ) (hh : b - a ≠ 0) (hj : j < bc) :
    ∑ s ∈ Finset.range bc, C (((c * (4 / (b - a) ^ 2) ^ n * (2 / (b - a)) ^ s *
      (symmetricJacobi (2 * n) j).coeff s : ℝ) : ℂ)) * bubblePoly n s a b = jacobiBubble n j c a b := by
  unfold jacobiBubble
  rw [← jacobiBubble_real_expand n j bc c a b hh hj, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, bubblePoly_eq_map]
  rfl

/-- On a cell `i` of a scaled axis `A` with increasing breaks, the scaled polynomial of a degree of
freedom `d'` is a combination of the plain polynomials. Precisely, `A.dofPoly i d'` is the sum over
`d` in `A.base.dofs` of `A.convert d d'` times `A.base.dofPoly i d`. -/
theorem scaledAxis_dofPoly_sum (A : ScaledJetAxis) (hA : A.breaks.Pairwise (· < ·)) (i : ℕ)
    (hi : i < cellCount A.breaks) (d' : JetDof) (hd' : d' ∈ A.base.dofs) :
    ∑ d ∈ A.base.dofs, C (A.convert d d') * A.base.dofPoly i d = A.dofPoly i d' := by
  cases d' with
  | node k' p' =>
    rw [Finset.sum_eq_single_of_mem (JetDof.node k' p') hd']
    · simp [ScaledJetAxis.convert, ScaledJetAxis.dofPoly]
    · intro d _ hne
      cases d with
      | node k p =>
        have : ¬ (k = k' ∧ p = p') := by
          rintro ⟨rfl, rfl⟩; exact hne rfl
        simp [ScaledJetAxis.convert, this]
      | bubble i s => simp [ScaledJetAxis.convert]
  | bubble i' j =>
    have hmem := hd'
    simp only [JetAxis.dofs, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      reduceCtorEq, and_false, exists_false, false_or, JetDof.bubble.injEq] at hmem
    obtain ⟨⟨i'', s''⟩, ⟨hi'', hs''⟩, rfl, rfl⟩ := hmem
    have hdisj : Disjoint
        (((Finset.range (cellCount A.base.breaks + 1)) ×ˢ (Finset.range A.base.depth)).image
          (fun kp => JetDof.node kp.1 kp.2))
        (((Finset.range (cellCount A.base.breaks)) ×ˢ (Finset.range A.base.bubbleCount)).image
          (fun is => JetDof.bubble is.1 is.2)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_image] at hd1 hd2
      obtain ⟨_, _, rfl⟩ := hd1
      obtain ⟨_, _, h⟩ := hd2
      exact JetDof.noConfusion h
    rw [JetAxis.dofs, Finset.sum_union hdisj, Finset.sum_eq_zero (fun d hd => by
      simp only [Finset.mem_image] at hd
      obtain ⟨_, _, rfl⟩ := hd
      simp [ScaledJetAxis.convert]), zero_add,
      Finset.sum_image (fun x _ y _ h => by
        simp only [JetDof.bubble.injEq] at h
        exact Prod.ext h.1 h.2),
      Finset.sum_product, Finset.sum_eq_single_of_mem i'' (Finset.mem_range.mpr hi'')]
    · simp only [ScaledJetAxis.convert, ite_true]
      by_cases hii : i'' = i
      · subst hii
        have hsub : A.breaks.getD (i'' + 1) 0 - A.breaks.getD i'' 0 ≠ 0 := by
          have hlen : i'' + 1 < A.breaks.length := by unfold cellCount at hi; omega
          exact sub_ne_zero.mpr (getD_lt_getD_of_pairwise_lt hA (Nat.lt_succ_self _) hlen).ne'
        have hs : s'' < A.bubbleCount := hs''
        simp only [ScaledJetAxis.dofPoly, JetAxis.dofPoly, ScaledJetAxis.base, true_and, hs, and_self,
          ite_true]
        rw [← jacobiBubble_expand A.depth s'' A.bubbleCount _ _ _ hsub hs]
        refine Finset.sum_congr rfl fun s hs' => ?_
        have : s < A.bubbleCount := Finset.mem_range.mp hs'
        simp [this]
      · simp [ScaledJetAxis.dofPoly, JetAxis.dofPoly, hii]
    · intro b _ hb
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [ScaledJetAxis.convert, hb]

theorem embedFirst_sum_C_mul (s : Finset JetDof) (c : JetDof → ℂ) (P : JetDof → ℂ[X]) :
    embedFirst (∑ d ∈ s, C (c d) * P d) = ∑ d ∈ s, MvPolynomial.C (c d) * embedFirst (P d) := by
  unfold embedFirst
  simp [map_sum, map_mul, MvPolynomial.algebraMap_eq]

theorem embedSecond_sum_C_mul (s : Finset JetDof) (c : JetDof → ℂ) (P : JetDof → ℂ[X]) :
    embedSecond (∑ d ∈ s, C (c d) * P d) = ∑ d ∈ s, MvPolynomial.C (c d) * embedSecond (P d) := by
  unfold embedSecond
  simp [map_sum, map_mul, MvPolynomial.algebraMap_eq]

end Internal

open Internal in
/-- The proposition `ScaledSplineAgreementHolds`. For every scaled jet spline `H` whose base axes
are jet axes on `[0, 1]` and `[-1, 1]`, `H.toJet.toSpline` and `H.toSpline` have the same mesh and
the same pieces. -/
theorem scaledSplineAgreementHolds : ScaledSplineAgreementHolds := by
  intro H hT hX
  refine ⟨rfl, ?_⟩
  intro i hi j hj
  have hi' : i < cellCount H.tAxis.breaks := hi
  have hj' : j < cellCount H.xAxis.breaks := hj
  show ∑ d ∈ H.tAxis.base.dofs, ∑ e ∈ H.xAxis.base.dofs,
      MvPolynomial.C (∑ d' ∈ H.tAxis.base.dofs, ∑ e' ∈ H.xAxis.base.dofs,
        H.tAxis.convert d d' * H.xAxis.convert e e' * H.coef d' e') *
        embedFirst (H.tAxis.base.dofPoly i d) * embedSecond (H.xAxis.base.dofPoly j e) =
    ∑ d' ∈ H.tAxis.base.dofs, ∑ e' ∈ H.xAxis.base.dofs,
      MvPolynomial.C (H.coef d' e') * embedFirst (H.tAxis.dofPoly i d') * embedSecond (H.xAxis.dofPoly j e')
  have hR : ∀ d' ∈ H.tAxis.base.dofs, ∀ e' ∈ H.xAxis.base.dofs,
      MvPolynomial.C (H.coef d' e') * embedFirst (H.tAxis.dofPoly i d') * embedSecond (H.xAxis.dofPoly j e') =
        ∑ d ∈ H.tAxis.base.dofs, ∑ e ∈ H.xAxis.base.dofs,
          MvPolynomial.C (H.tAxis.convert d d' * H.xAxis.convert e e' * H.coef d' e') *
            embedFirst (H.tAxis.base.dofPoly i d) * embedSecond (H.xAxis.base.dofPoly j e) := by
    intro d' hd' e' he'
    rw [← scaledAxis_dofPoly_sum H.tAxis hT.sorted i hi' d' hd',
      ← scaledAxis_dofPoly_sum H.xAxis hX.sorted j hj' e' he',
      embedFirst_sum_C_mul, embedSecond_sum_C_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [map_mul]
    ring
  rw [Finset.sum_congr rfl fun d' hd' => Finset.sum_congr rfl fun e' he' => hR d' hd' e' he']
  rw [← sum_sum_comm_sum_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [map_sum, Finset.sum_mul]

end GivenShape

end CertCell

end Breakdown
