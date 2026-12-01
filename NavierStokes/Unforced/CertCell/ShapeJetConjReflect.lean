/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Complex.Numbers

/-!
# Jet splines fixed by reflection with conjugation agree with their conjugate reflection

A key fixed by the flip followed by negation needs amplitudes that agree with the reflection of
their conjugate, which for a jet spline is a condition on the coefficients.
`Breakdown.CertCell.GivenShape.jetConjReflection_of_jetReflection` shows that the statement without
conjugation, `JetReflection`, implies the one with conjugation, `JetConjReflection`. The proof
applies `JetReflection` to the sum and to the difference of the coefficients and their conjugates
and adds the two identities. `NavierStokes.Unforced.CertCell.ShapeJetValid` and
`NavierStokes.Unforced.CertCell.CellLayerJunctions` apply the theorem to
`Breakdown.CertCell.GivenShape.jetReflection`.

## Motivation

A key that is its own image under the flip followed by negation needs amplitudes that
agree with the reflection of their conjugate. For splines given by jets this is a
condition on the coefficients. This module derives the statement with conjugation
(`JetConjReflection`) from the one without (`JetReflection`). It serves the validity of
the shape data of the cell layer (question `unforced`).

## The idea

A jet spline is linear in its coefficients `c`. Let `c'` be the conjugate coefficients.
The condition `IsConjReflectFixed odd` says that `c` at a reflected degree of freedom is a
sign times the conjugate of `c`. Then `c + c'` satisfies the condition without conjugation
for the same parity, and `c - c'` satisfies it for the opposite parity. The statement
without conjugation applies to both. Adding the two identities, and using that the spline
with coefficients `c'` is the conjugate of the spline with coefficients `c` because the
basis polynomials have real coefficients, gives twice the claimed identity.

## Main results

* **all** `Breakdown.CertCell.GivenShape.jetConjReflection_of_jetReflection`: `JetReflection`
  implies `JetConjReflection`: for a jet spline `H` whose axes are jet axes on `[0, 1]` and
  `[-1, 1]`, with a symmetric second axis and `H.IsConjReflectFixed odd`, the spline
  `H.toSpline` agrees with `reflectSpline odd H.toSpline.conj`.

The module has 17 private declarations: conjugation of the basis polynomials, the jet
spline with other coefficients, and sign rules.

## Relations

The two statements are defined in `NavierStokes.Unforced.CertCell.ShapeStatements`;
`Breakdown.CertCell.GivenShape.jetReflection` of
`NavierStokes.Unforced.CertCell.ShapeJetReflect` proves the hypothesis. The theorem is used
by `NavierStokes.Unforced.CertCell.ShapeJetValid` and
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## What stays open

Nothing beyond the hypothesis `JetReflection`, which the module named above proves.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount)

namespace Internal

private theorem jetUnit_map_conj (n p : ℕ) : (jetUnit n p).map (starRingEnd ℂ) = jetUnit n p := by
  simp [jetUnit, Polynomial.map_sum, map_inv₀, map_natCast]

private theorem nodalLeft_map_conj (n p : ℕ) (a b : ℝ) : (nodalLeft n p a b).map (starRingEnd ℂ) = nodalLeft n p a b := by
  rw [nodalLeft, Polynomial.map_mul, Polynomial.map_comp, jetUnit_map_conj]
  simp

private theorem nodalRight_map_conj (n p : ℕ) (a b : ℝ) :
    (nodalRight n p a b).map (starRingEnd ℂ) = nodalRight n p a b := by
  rw [nodalRight, Polynomial.map_mul, Polynomial.map_comp, jetUnit_map_conj]
  simp

private theorem bubblePoly_map_conj (n s : ℕ) (a b : ℝ) :
    (bubblePoly n s a b).map (starRingEnd ℂ) = bubblePoly n s a b := by
  simp only [bubblePoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Complex.conj_ofReal]

private theorem dofPoly_map_conj (A : JetAxis) (i : ℕ) (d : JetDof) :
    (A.dofPoly i d).map (starRingEnd ℂ) = A.dofPoly i d := by
  cases d with
  | node k p =>
    simp only [JetAxis.dofPoly]
    split_ifs <;> simp [nodalLeft_map_conj, nodalRight_map_conj]
  | bubble i' s =>
    simp only [JetAxis.dofPoly]
    split_ifs <;> simp [bubblePoly_map_conj]

private theorem embedFirst_map_conj (P : Polynomial ℂ) (hP : P.map (starRingEnd ℂ) = P) :
    MvPolynomial.map (starRingEnd ℂ) (embedFirst P) = embedFirst P := by
  unfold embedFirst
  conv_rhs => rw [← hP]
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  ext c
  simp [MvPolynomial.algebraMap_eq]

private theorem embedSecond_map_conj (P : Polynomial ℂ) (hP : P.map (starRingEnd ℂ) = P) :
    MvPolynomial.map (starRingEnd ℂ) (embedSecond P) = embedSecond P := by
  unfold embedSecond
  conv_rhs => rw [← hP]
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  ext c
  simp [MvPolynomial.algebraMap_eq]

private def withCoef (H : JetSpline) (c : JetDof → JetDof → ℂ) : JetSpline := ⟨H.tAxis, H.xAxis, c⟩

private theorem toSpline_conj_piece (H : JetSpline) (i j : ℕ) :
    H.toSpline.conj.piece i j = (withCoef H (fun d e => starRingEnd ℂ (H.coef d e))).toSpline.piece i j := by
  simp only [Spline.conj, JetSpline.toSpline, withCoef, map_sum, map_mul, MvPolynomial.map_C,
    embedFirst_map_conj _ (dofPoly_map_conj _ _ _), embedSecond_map_conj _ (dofPoly_map_conj _ _ _)]

private theorem withCoef_add_piece (H : JetSpline) (c c' : JetDof → JetDof → ℂ) (i j : ℕ) :
    (withCoef H (fun d e => c d e + c' d e)).toSpline.piece i j =
      (withCoef H c).toSpline.piece i j + (withCoef H c').toSpline.piece i j := by
  simp only [JetSpline.toSpline, withCoef, map_add, add_mul, Finset.sum_add_distrib]

private theorem withCoef_sub_piece (H : JetSpline) (c c' : JetDof → JetDof → ℂ) (i j : ℕ) :
    (withCoef H (fun d e => c d e - c' d e)).toSpline.piece i j =
      (withCoef H c).toSpline.piece i j - (withCoef H c').toSpline.piece i j := by
  simp only [JetSpline.toSpline, withCoef, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem withCoef_self (H : JetSpline) : withCoef H H.coef = H := rfl

private theorem reflectPoly_add (P Q : MvPolynomial (Fin 2) ℂ) : reflectPoly (P + Q) = reflectPoly P + reflectPoly Q := by
  simp [reflectPoly]

private theorem reflectPoly_sub (P Q : MvPolynomial (Fin 2) ℂ) : reflectPoly (P - Q) = reflectPoly P - reflectPoly Q := by
  simp [reflectPoly]

private theorem dofSign_conj (e : JetDof) : starRingEnd ℂ (JetAxis.dofSign e) = JetAxis.dofSign e := by
  cases e <;> simp [JetAxis.dofSign]

end Internal

open Internal in
/-- The reflection rule for jet splines implies its version with conjugation. That is,
`JetReflection` implies `JetConjReflection`: for a jet spline `H` with jet axes on `[0, 1]` and
`[-1, 1]`, a symmetric second axis and `H.IsConjReflectFixed odd`, the spline `H.toSpline` agrees
with `reflectSpline odd H.toSpline.conj`. The proof takes the conjugate coefficients `c'`, applies
`JetReflection` to the jet splines with coefficients `c + c'` (same parity) and `c - c'` (opposite
parity), and adds the two identities, using that the spline with coefficients `c'` is the conjugate
spline (`toSpline_conj_piece`). -/
theorem jetConjReflection_of_jetReflection (hR : JetReflection) : JetConjReflection := by
  intro odd H ht hx hsym hfix
  set σ : ℂ := (if odd then -1 else 1 : ℂ) with hσ
  set c' : JetDof → JetDof → ℂ := fun d e => starRingEnd ℂ (H.coef d e) with hc'
  have hfix' : ∀ d, ∀ e ∈ H.xAxis.dofs, c' d (H.xAxis.reflectDof e) = σ * JetAxis.dofSign e * H.coef d e := by
    intro d e he
    simp only [hc', hfix d e he, map_mul, conj_ite_neg_one_one, dofSign_conj, Complex.conj_conj, hσ]
  set K := withCoef H (fun d e => H.coef d e + c' d e) with hK
  set L := withCoef H (fun d e => H.coef d e - c' d e) with hL
  have hKfix : K.IsReflectFixed odd := by
    intro d e he
    change H.coef d (H.xAxis.reflectDof e) + c' d (H.xAxis.reflectDof e) =
      σ * JetAxis.dofSign e * (H.coef d e + c' d e)
    rw [hfix d e he, hfix' d e he]
    ring
  have hLfix : L.IsReflectFixed (!odd) := by
    intro d e he
    change H.coef d (H.xAxis.reflectDof e) - c' d (H.xAxis.reflectDof e) =
      (if !odd then -1 else 1 : ℂ) * JetAxis.dofSign e * (H.coef d e - c' d e)
    rw [hfix d e he, hfix' d e he, ite_not_neg_one_eq_neg_ite]
    ring
  have hKa := hR odd K ht hx hsym hKfix
  have hLa := hR (!odd) L ht hx hsym hLfix
  refine ⟨hKa.mesh_eq, ?_⟩
  intro i hi j hj
  have e1 := hKa.piece_eq i hi j hj
  have e2 := hLa.piece_eq i hi j hj
  set n := cellCount H.xAxis.breaks - 1 - j with hn
  change K.toSpline.piece i j = MvPolynomial.C σ * reflectPoly (K.toSpline.piece i n) at e1
  change L.toSpline.piece i j = MvPolynomial.C (if !odd then -1 else 1 : ℂ) * reflectPoly (L.toSpline.piece i n) at e2
  change H.toSpline.piece i j = MvPolynomial.C σ * reflectPoly (H.toSpline.conj.piece i n)
  rw [toSpline_conj_piece]
  rw [hK, withCoef_add_piece, withCoef_add_piece, withCoef_self, reflectPoly_add] at e1
  rw [hL, withCoef_sub_piece, withCoef_sub_piece, withCoef_self, reflectPoly_sub, ite_not_neg_one_eq_neg_ite, map_neg, ← hσ] at e2
  have h2 : (2 : MvPolynomial (Fin 2) ℂ) * H.toSpline.piece i j =
      2 * (MvPolynomial.C σ * reflectPoly ((withCoef H c').toSpline.piece i n)) := by
    linear_combination e1 + e2
  exact mul_left_cancel₀ two_ne_zero h2

end GivenShape

end CertCell

end Breakdown
