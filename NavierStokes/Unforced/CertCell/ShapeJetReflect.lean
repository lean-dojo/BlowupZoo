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
public import PDE.Analysis.Scalar.Discrete

/-!
# Jet splines with reflection-fixed coefficients are even or odd in `x`

The stream and swirl amplitudes of an axisymmetric key must be odd in `x = y₂/|y|`, which for a jet
spline is a condition on the coefficients. `Breakdown.CertCell.GivenShape.jetReflection` proves
`JetReflection`: for a jet spline `H` with jet axes on `[0, 1]` and `[-1, 1]`, a symmetric second
axis and `H.IsReflectFixed odd`, `H.toSpline` agrees with `reflectSpline odd H.toSpline`. By
`Breakdown.CertCell.GivenShape.Internal.dofPoly_reflect`, the polynomial of a degree of freedom on
the mirrored cell, composed with `-X`, is a sign times that of the reflected degree of freedom.
`NavierStokes.Unforced.CertCell.ShapeJetValid` and
`NavierStokes.Unforced.CertCell.CellLayerJunctions` use the theorem.

## Motivation

The stream and swirl amplitudes of an axisymmetric key must be odd in the chart variable
`x = y₂/|y|`, so that the field commutes with the flip. For a spline given by jets on a
symmetric mesh this is a condition on the coefficients. This module proves that the
condition gives the symmetry of the spline (`JetReflection`). It serves the validity of
the shape data of the cell layer (question `unforced`).

## The idea

Reflect `x ↦ -x`. On a mesh that is symmetric about zero, the cell `j` is mapped to the
cell `N - 1 - j`. Composing with `-X` turns `nodalLeft` on the mirrored cell into
`(-1)^p` times `nodalRight` on the cell, and a bubble into `(-1)^s` times the bubble. So
the polynomial of a degree of freedom `e` on the mirrored cell, composed with `-X`, is the
sign `dofSign e` times the polynomial of the reflected degree of freedom on the cell
(`dofPoly_reflect`). If the coefficients satisfy
`coef d (reflectDof e) = ± dofSign e · coef d e`, a change of the summation index by the
reflection, which is an involution of the degrees of freedom, shows that each piece of the
spline equals `±` the reflection of the mirrored piece.

## Main results

* **all** `Breakdown.CertCell.GivenShape.jetReflection`: the proposition `JetReflection`.
  For a jet spline `H` whose axes are jet axes on `[0, 1]` and `[-1, 1]`, with a symmetric
  second axis and `H.IsReflectFixed odd`, the spline `H.toSpline` agrees with
  `reflectSpline odd H.toSpline`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.dofPoly_reflect`: for a symmetric jet
  axis `A`, a cell `j` and a degree of freedom `e`, the polynomial of `e` on the cell
  `cellCount A.breaks - 1 - j` composed with `-X` is `dofSign e` times the polynomial of
  `A.reflectDof e` on the cell `j`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.nodalLeft_comp_neg`,
  `Breakdown.CertCell.GivenShape.Internal.nodalRight_comp_neg`,
  `Breakdown.CertCell.GivenShape.Internal.bubblePoly_comp_neg`: the three rules for the
  basis polynomials on `[-b, -a]` composed with `-X`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.mem_dofs`,
  `Breakdown.CertCell.GivenShape.Internal.reflectDof_mem`,
  `Breakdown.CertCell.GivenShape.Internal.reflectDof_reflectDof`: the degrees of freedom of
  an axis are the nodes `(k, p)` with `k ≤ cellCount`, `p < depth` and the bubbles `(i, s)`
  with `i < cellCount`, `s < bubbleCount`; the reflection maps them to themselves and is an
  involution on them.

The other 7 public declarations are rules for `reflectPoly` on constants, embedded
polynomials, products, sums and product terms.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.ShapeStatements`.
`jetReflection` is used by `NavierStokes.Unforced.CertCell.ShapeJetValid` and
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, and it is the hypothesis of
`Breakdown.CertCell.GivenShape.jetConjReflection_of_jetReflection`. The lemmas on degrees
of freedom are used by `NavierStokes.Unforced.CertCell.ShapeJetScaledValid`.

The module uses the shared lemmas `PDE.Analysis.getD_length_sub_of_reverse_map_neg` of
`PDE.Analysis.Scalar.Discrete`.

## What stays open

Nothing: the statement holds for all jet splines with a symmetric second axis.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount)

namespace Internal

theorem reflectPoly_embedFirst (P : Polynomial ℂ) : reflectPoly (embedFirst P) = embedFirst P := by
  unfold reflectPoly embedFirst
  rw [← Polynomial.aeval_algHom_apply]
  simp [MvPolynomial.bind₁]

theorem reflectPoly_embedSecond (Q : Polynomial ℂ) :
    reflectPoly (embedSecond Q) = embedSecond (Q.comp (-Polynomial.X)) := by
  unfold reflectPoly embedSecond
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_comp]
  simp [MvPolynomial.bind₁]

theorem reflectPoly_C (c : ℂ) : reflectPoly (MvPolynomial.C c) = MvPolynomial.C c := by
  unfold reflectPoly
  simp

theorem embedSecond_C_mul (c : ℂ) (Q : Polynomial ℂ) :
    embedSecond (Polynomial.C c * Q) = MvPolynomial.C c * embedSecond Q := by
  unfold embedSecond
  simp [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]

theorem nodalLeft_comp_neg (n p : ℕ) (a b : ℝ) :
    (nodalLeft n p (-b) (-a)).comp (-Polynomial.X) = Polynomial.C ((-1 : ℂ) ^ p) * nodalRight n p a b := by
  unfold nodalLeft nodalRight
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
  have h1 : (Polynomial.C (((-a - -b)⁻¹ : ℝ) : ℂ) * (Polynomial.X - Polynomial.C ((-b : ℝ) : ℂ))).comp
      (-Polynomial.X) = Polynomial.C (((b - a)⁻¹ : ℝ) : ℂ) * (Polynomial.C (b : ℂ) - Polynomial.X) := by
    have : (-a - -b) = b - a := by ring
    rw [this]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp]
    push_cast
    simp only [map_neg]
    ring
  rw [h1, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have : (-a - -b) = (-1) * (a - b) := by ring
  rw [this]
  push_cast
  rw [mul_pow]

theorem nodalRight_comp_neg (n p : ℕ) (a b : ℝ) :
    (nodalRight n p (-b) (-a)).comp (-Polynomial.X) = Polynomial.C ((-1 : ℂ) ^ p) * nodalLeft n p a b := by
  unfold nodalLeft nodalRight
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
  have h1 : (Polynomial.C (((-a - -b)⁻¹ : ℝ) : ℂ) * (Polynomial.C ((-a : ℝ) : ℂ) - Polynomial.X)).comp
      (-Polynomial.X) = Polynomial.C (((b - a)⁻¹ : ℝ) : ℂ) * (Polynomial.X - Polynomial.C (a : ℂ)) := by
    have : (-a - -b) = b - a := by ring
    rw [this]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp]
    push_cast
    simp only [map_neg]
    ring
  rw [h1, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have : (-b - -a) = (-1) * (b - a) := by ring
  rw [this]
  push_cast
  rw [mul_pow]

theorem bubblePoly_comp_neg (n s : ℕ) (a b : ℝ) :
    (bubblePoly n s (-b) (-a)).comp (-Polynomial.X) = Polynomial.C ((-1 : ℂ) ^ s) * bubblePoly n s a b := by
  unfold bubblePoly
  have hm : ((-b + -a) / 2 : ℝ) = -((a + b) / 2) := by ring
  rw [hm]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.neg_comp, Polynomial.C_comp, Complex.ofReal_neg, map_neg, map_pow, map_one]
  have hq : ∀ q : Polynomial ℂ, (-Polynomial.X - -q) ^ s = (-1) ^ s * (Polynomial.X - q) ^ s := fun q => by
    rw [← mul_pow]
    ring
  rw [hq]
  ring

theorem reflectPoly_mul (x y : MvPolynomial (Fin 2) ℂ) : reflectPoly (x * y) = reflectPoly x * reflectPoly y := by
  unfold reflectPoly
  exact map_mul _ x y

theorem reflectPoly_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    reflectPoly (∑ x ∈ s, f x) = ∑ x ∈ s, reflectPoly (f x) := by
  unfold reflectPoly
  exact map_sum _ f s

theorem reflectPoly_term (c : ℂ) (P Q : Polynomial ℂ) :
    reflectPoly (MvPolynomial.C c * embedFirst P * embedSecond Q) =
      MvPolynomial.C c * embedFirst P * embedSecond (Q.comp (-Polynomial.X)) := by
  rw [reflectPoly_mul, reflectPoly_mul, reflectPoly_C, reflectPoly_embedFirst, reflectPoly_embedSecond]

theorem mem_dofs (A : JetAxis) (e : JetDof) : e ∈ A.dofs ↔
    (∃ k p, k ≤ cellCount A.breaks ∧ p < A.depth ∧ e = JetDof.node k p) ∨
      (∃ i s, i < cellCount A.breaks ∧ s < A.bubbleCount ∧ e = JetDof.bubble i s) := by
  simp only [JetAxis.dofs, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro (⟨k, p, ⟨hk, hp⟩, rfl⟩ | ⟨i, s, ⟨hi, hs⟩, rfl⟩)
    · exact Or.inl ⟨k, p, by omega, hp, rfl⟩
    · exact Or.inr ⟨i, s, hi, hs, rfl⟩
  · rintro (⟨k, p, hk, hp, rfl⟩ | ⟨i, s, hi, hs, rfl⟩)
    · exact Or.inl ⟨k, p, ⟨by omega, hp⟩, rfl⟩
    · exact Or.inr ⟨i, s, ⟨hi, hs⟩, rfl⟩

theorem reflectDof_mem (A : JetAxis) (e : JetDof) (he : e ∈ A.dofs) : A.reflectDof e ∈ A.dofs := by
  rw [mem_dofs] at he ⊢
  rcases he with ⟨k, p, hk, hp, rfl⟩ | ⟨i, s, hi, hs, rfl⟩
  · exact Or.inl ⟨cellCount A.breaks - k, p, by omega, hp, rfl⟩
  · exact Or.inr ⟨cellCount A.breaks - 1 - i, s, by omega, hs, rfl⟩

theorem reflectDof_reflectDof (A : JetAxis) (e : JetDof) (he : e ∈ A.dofs) :
    A.reflectDof (A.reflectDof e) = e := by
  rw [mem_dofs] at he
  rcases he with ⟨k, p, hk, hp, rfl⟩ | ⟨i, s, hi, hs, rfl⟩
  · simp only [JetAxis.reflectDof, JetDof.node.injEq, and_true]
    omega
  · simp only [JetAxis.reflectDof, JetDof.bubble.injEq, and_true]
    omega

/-- For a symmetric jet axis `A`, the polynomial of `e` on the mirror cell, composed with `-X`, is
`dofSign e` times the polynomial of `A.reflectDof e`. Precisely, for a cell `j < cellCount A.breaks`
and a degree of freedom `e ∈ A.dofs`, `(A.dofPoly (cellCount A.breaks - 1 - j) e).comp (-X) = C
(JetAxis.dofSign e) * A.dofPoly j (A.reflectDof e)`. -/
theorem dofPoly_reflect (A : JetAxis) (hS : IsSymmetricAxis A) (j : ℕ) (hj : j < cellCount A.breaks)
    (e : JetDof) (he : e ∈ A.dofs) :
    (A.dofPoly (cellCount A.breaks - 1 - j) e).comp (-Polynomial.X) =
      Polynomial.C (JetAxis.dofSign e) * A.dofPoly j (A.reflectDof e) := by
  have hlen : j + 1 < A.breaks.length := by unfold cellCount at hj; omega
  have h0 : A.breaks.getD (cellCount A.breaks - 1 - j) 0 = -A.breaks.getD (j + 1) 0 := by
    rw [← getD_length_sub_of_reverse_map_neg A.breaks hS (j + 1) hlen]
    congr 1
    unfold cellCount
    omega
  have h1 : A.breaks.getD (cellCount A.breaks - 1 - j + 1) 0 = -A.breaks.getD j 0 := by
    rw [← getD_length_sub_of_reverse_map_neg A.breaks hS j (by omega)]
    congr 1
    unfold cellCount
    omega
  rw [mem_dofs] at he
  rcases he with ⟨k, p, hk, hp, rfl⟩ | ⟨i, s, hi, hs, rfl⟩
  · simp only [JetAxis.dofPoly, JetAxis.reflectDof, JetAxis.dofSign, ite_eq_left hp]
    rw [h0, h1]
    by_cases hk1 : k = cellCount A.breaks - 1 - j
    · rw [ite_eq_left hk1, ite_eq_right (by omega), ite_eq_left (by omega), nodalLeft_comp_neg]
    · rw [ite_eq_right hk1]
      by_cases hk2 : k = cellCount A.breaks - 1 - j + 1
      · rw [ite_eq_left hk2, ite_eq_left (by omega), nodalRight_comp_neg]
      · rw [ite_eq_right hk2, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
  · simp only [JetAxis.dofPoly, JetAxis.reflectDof, JetAxis.dofSign]
    rw [h0, h1]
    by_cases hi1 : i = cellCount A.breaks - 1 - j
    · rw [ite_eq_left ⟨hi1, hs⟩, ite_eq_left ⟨by omega, hs⟩, bubblePoly_comp_neg]
    · rw [ite_eq_right (fun h => hi1 h.1), ite_eq_right (fun h => hi1 (by omega))]
      simp

end Internal

open Internal in
/-- A jet spline with reflection-fixed coefficients agrees with its reflection: `JetReflection`. For
a jet spline `H` whose axes are jet axes on `[0, 1]` and `[-1, 1]`, with a symmetric second axis and
`H.IsReflectFixed odd`, the spline `H.toSpline` agrees with `reflectSpline odd H.toSpline`. The
proof reflects each piece term by term (`reflectPoly_term`), rewrites the polynomial on the mirrored
cell with `dofPoly_reflect`, and changes the summation index by `H.xAxis.reflectDof`, an involution
of the degrees of freedom, so that the hypothesis on the coefficients gives the sign. -/
theorem jetReflection : JetReflection := by
  intro odd H _ _ hS hfix
  unfold IsSymmetricAxis at hS
  refine ⟨?_, ?_⟩
  · simp only [JetSpline.toSpline, reflectSpline]
    rw [hS]
  · intro i _ j hj
    change j < cellCount H.xAxis.breaks at hj
    simp only [JetSpline.toSpline, reflectSpline]
    rw [reflectPoly_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [reflectPoly_sum, Finset.mul_sum]
    symm
    refine Finset.sum_nbij' H.xAxis.reflectDof H.xAxis.reflectDof (fun e he => reflectDof_mem _ _ he)
      (fun e he => reflectDof_mem _ _ he) (fun e he => reflectDof_reflectDof _ _ he)
      (fun e he => reflectDof_reflectDof _ _ he) (fun e he => ?_)
    rw [reflectPoly_term, dofPoly_reflect H.xAxis hS j hj e he, embedSecond_C_mul, hfix d e he]
    simp only [map_mul]
    ring

end GivenShape

end CertCell

end Breakdown
