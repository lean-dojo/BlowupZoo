/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Scalar.ElementaryBounds

import Euler.LocalTheory.Energy.L2Integration
public import Euler.LocalTheory.Sobolev.H3.Products

/-!
# Transport cancellation and the commutator

For a divergence-free smooth `L²` field `A`, the advection `(A·∇)B` is orthogonal to `B` in
`L²`. The proof integrates by parts on all of `ℝ³`, with every product an `L²` or `L¹`
object, so no compact support is needed. Word derivatives of `(A·∇)B` split into
`(A·∇)∂_w B` plus the commutator `transportCommutator A B w`, whose terms carry at least one
derivative on `A`. The commutator and the outer word derivatives of the advection are
bounded by `h3ProductConstant` times the word bounds of `A` and `B`. This is the
cancellation behind the energy inequality (5.2) in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

section

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Finset
open scoped ContDiff

/-- A smooth `L²` field that vanishes pointwise has zero `L²` class. -/
private theorem field_toLp_zero (A : SmoothL2Field ℝ^3) (hA : A.field = 0) : A.toLp = 0 := by
  apply Lp.ext
  filter_upwards [A.toLp_ae, Lp.coeFn_zero ℝ^3 2 (volume : Measure ℝ^3)] with x ha hz
  rw [ha, hA, hz]

/-- `⟪aB, C⟫ = ⟪aC, B⟫` for a scalar field `a`. -/
private theorem scalarProduct_inner_shift (A : SmoothL2Field ℝ) (B C : SmoothL2Field ℝ^3) :
    ⟪(scalarProduct A B).toLp, C.toLp⟫_ℝ = ⟪(scalarProduct A C).toLp, B.toLp⟫_ℝ := by
  rw [field_inner, field_inner]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [scalarProduct_field, real_inner_smul_left]
  rw [real_inner_comm (B.field x) (C.field x)]

/-- Integration by parts `2⟪a∂ᵥB, B⟫ = -⟪(∂ᵥa)B, B⟫`. -/
private theorem scalar_transport_pair (A : SmoothL2Field ℝ) (B : SmoothL2Field ℝ^3) (v : ℝ^3) :
    2 * ⟪(scalarProduct A (B.directionalField v)).toLp, B.toLp⟫_ℝ =
      -⟪(scalarProduct (A.directionalField v) B).toLp, B.toLp⟫_ℝ := by
  have h := field_directional_inner (scalarProduct A B) B v
  rw [scalarProduct_directional, toLp_addField, inner_add_left, scalarProduct_inner_shift A B] at h
  linarith

/-- The directional derivative of the `i`-th coordinate is the `i`-th coordinate of the
directional derivative. -/
private theorem coordinate_directional_field (A : SmoothL2Field ℝ^3) (i : Fin 3) (v x : ℝ^3) :
    ((mapField (EuclideanSpace.proj i) A).directionalField v).field x =
      (fderiv ℝ A.field x v) i := by
  change fderiv ℝ (fun y ↦ A.field y i) x v = (fderiv ℝ A.field x v) i
  exact PDE.Analysis.fderiv_coordinate (A.smooth.differentiable (by simp) x) i v

/-- Transport cancellation: `⟪(A·∇)B, B⟫ = 0` when `div A = 0`. -/
theorem advection_inner_zero (A B : SmoothL2Field ℝ^3)
    (hdiv : ∀ x, EulerSmoothLimit.divergence A.field x = 0) :
    ⟪(advectionField A B).toLp, B.toLp⟫_ℝ=0 := by
  let a := fun i : Fin 3 ↦ mapField (EuclideanSpace.proj i) A
  let c := fun i : Fin 3 ↦ scalarProduct ((a i).directionalField (basisVector i)) B
  have hcf : (sumField univ c).field = 0 := by
    funext x
    simp only [sumField_field, c, scalarProduct_field, ← Finset.sum_smul]
    have hs : (∑ i : Fin 3, ((a i).directionalField (basisVector i)).field x) = 0 := by
      simp only [a, coordinate_directional_field]
      simpa only [divergence_eq_coordinate_sum, basisVector] using hdiv x
    rw [hs, zero_smul]
    rfl
  have hc : (∑ i : Fin 3, ⟪(c i).toLp, B.toLp⟫_ℝ) = 0 := by
    rw [← sum_inner, ← toLp_sumField, field_toLp_zero _ hcf, inner_zero_left]
  have hp (i : Fin 3) := scalar_transport_pair (a i) B (basisVector i)
  have hsum := congrArg (fun f : Fin 3 → ℝ ↦ ∑ i, f i) (funext hp)
  simp only [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
  change
    2 *
        (∑ i : Fin 3, ⟪(coordinateProduct i A (B.directionalField (basisVector i))).toLp,
        B.toLp⟫_ℝ) =
    -(∑ i : Fin 3, ⟪(c i).toLp, B.toLp⟫_ℝ) at hsum
  rw [hc] at hsum
  rw [advectionField, toLp_sumField, sum_inner]
  linarith

end EulerOrdinarySobolev

end

end

section

/-! The ordinary H³ transport commutator, without derivative loss. -/

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.TransportDerivatives Finset
open scoped ContDiff

/-- Product rule `∂ᵥ((A·∇)B) = (A·∇)∂ᵥB + (∂ᵥA·∇)B`. -/
private theorem advection_directional (A B : SmoothL2Field ℝ^3) (v : ℝ^3) :
    (advectionField A B).directionalField v =
      addField (advectionField A (B.directionalField v))
        (advectionField (A.directionalField v) B) := by
  apply field_ext
  funext x
  have he : (advectionField A B).field = transport A.field B.field :=
    funext (advectionField_field A B)
  rw [directionalField_field, he, addField_field, advectionField_field, advectionField_field]
  exact directional_transport_commutator v A.field B.field A.smooth B.smooth x

/-- The commutator `∂_w((A·∇)B) - (A·∇)∂_w B`. -/
@[expose] def transportCommutator (A B : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    SmoothL2Field ℝ^3 :=
  fieldSub (wordField (advectionField A B) w) (advectionField A (wordField B w))

/-- The commutator of the empty word vanishes. -/
theorem transportCommutator_zero (A B : SmoothL2Field ℝ^3) (w : Fin 0 → Fin 3) :
    (transportCommutator A B w).toLp = 0 := by
  rw [transportCommutator, toLp_fieldSub, wordField_zero, wordField_zero, sub_self]

/-- Recurrence for the commutator when a letter is appended to the word. -/
private theorem transportCommutator_snoc (A B : SmoothL2Field ℝ^3)
    {n : ℕ} (w : Fin n → Fin 3) (j : Fin 3) :
    transportCommutator A B (Fin.snoc w j) =
      addField (wordField (advectionField (A.directionalField (basisVector j)) B) w)
        (transportCommutator A (B.directionalField (basisVector j)) w) := by
  apply field_ext
  funext x
  simp only [transportCommutator, wordField_snoc, advection_directional, wordField_add,
    fieldSub_field, addField_field]
  abel

/-- If the outer word derivatives `∂_a(Aᵢ∂ᵢB)` of the three coordinate products have `L²` norm
at most `b`, the outer word derivative `∂_a((A·∇)B)` has `L²` norm at most `3b`. -/
theorem advection_outer_le (A B : SmoothL2Field ℝ^3) {n : ℕ} (a : Fin n → Fin 3) (b : ℝ)
    (hb : ∀ i : Fin 3,
      ‖(wordField (coordinateProduct i A (B.directionalField (basisVector i))) a).toLp‖ ≤ b) :
    ‖(wordField (advectionField A B) a).toLp‖ ≤ 3 * b := by
  rw [advectionField, wordField_sum, toLp_sumField]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 3, b := sum_le_sum fun i _ ↦ hb i
    _ = _ := by simp

/-- Outer word derivatives of `(∂_w A·∇)∂_v B` with total order at most three, bounded by the
three-word bounds. -/
private theorem gradient_advection_outer (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 3 M A) (hB : WordBound 3 N B)
    {n k l : ℕ} (hk : 1 ≤ k) (horder : n + k + l ≤ 3)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) :
    ‖(wordField (advectionField (wordField A w) (wordField B v)) a).toLp‖ ≤
      3 * (2 : ℝ) ^ n * h3ProductConstant * M * N :=
  (advection_outer_le (wordField A w) (wordField B v) a
    ((2 : ℝ) ^ n * h3ProductConstant * M * N) fun i ↦ by
      simpa only [wordField_cons] using gradient_outer_product A B M N hA hB hk
        (by omega : 1 ≤ l + 1) (by omega : n + k + (l + 1) ≤ 4) a w (Fin.cons i v) i).trans_eq
    (by ring)

/-- Outer word derivatives of `(A·∇)B` of order at most three, bounded by a three-word bound on
`A` and a four-word bound on `B`. -/
theorem source_advection_outer (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 3 M A) (hB : WordBound 4 N B)
    {n : ℕ} (hn : n ≤ 3) (a : Fin n → Fin 3) :
    ‖(wordField (advectionField A B) a).toLp‖ ≤
      3 * (2 : ℝ) ^ n * h3ProductConstant * M * N :=
  (advection_outer_le A B a ((2 : ℝ) ^ n * h3ProductConstant * M * N) fun i ↦ by
      simpa only [wordField_cons, wordField_zero] using source_outer_product A B M N hA hB
        (by omega : n + 0 ≤ 3) (by omega : n + 0 + 1 ≤ 4) a Fin.elim0
        (Fin.cons i Fin.elim0) i).trans_eq
    (by ring)

/-- The commutator recurrence depends only on the bounds for differentiated advection,
so the same induction applies at every Sobolev order. -/
theorem transportCommutator_word_bound_of_advection (A B : SmoothL2Field ℝ^3)
    (m : ℕ) (C : ℝ)
    (hbound : ∀ {n l : ℕ}, n + 1 + l ≤ m →
      ∀ (a : Fin n → Fin 3) (i : Fin 3) (v : Fin l → Fin 3),
        ‖(wordField (advectionField (A.directionalField (basisVector i)) (wordField B v)) a).toLp‖ ≤
          (2 : ℝ) ^ n * C)
    {n l : ℕ} (horder : n + l ≤ m) (a : Fin n → Fin 3) (v : Fin l → Fin 3) :
    ‖(transportCommutator A (wordField B v) a).toLp‖ ≤
      ((2 : ℝ) ^ n - 1) * C := by
  induction n generalizing l with
  | zero => simp only [transportCommutator_zero, norm_zero, pow_zero, sub_self, zero_mul, le_refl]
  | succ n ih =>
    have he : transportCommutator A (wordField B v) a =
        addField
          (wordField
              (advectionField (A.directionalField (basisVector (a (Fin.last n)))) (wordField B v))
              (Fin.init a))
          (transportCommutator A (wordField B (Fin.cons (a (Fin.last n)) v)) (Fin.init a)) := by
      simpa only [Fin.snoc_init_self, wordField_cons] using
        transportCommutator_snoc A (wordField B v) (Fin.init a) (a (Fin.last n))
    rw [he, toLp_addField]
    apply (norm_add_le _ _).trans
    have h1 := hbound (by omega : n + 1 + l ≤ m) (Fin.init a) (a (Fin.last n)) v
    have h2 := ih (by omega : n + (l + 1) ≤ m) (Fin.init a) (Fin.cons (a (Fin.last n)) v)
    exact (add_le_add h1 h2).trans_eq (by rw [pow_succ]; ring)

/-- The commutator of a word of length at most three is bounded by the three-word bounds of `A`
and `B`. -/
theorem transportCommutator_bound (A B : SmoothL2Field ℝ^3) (M N : ℝ)
    (hA : WordBound 3 M A) (hB : WordBound 3 N B)
    {n : ℕ} (hn : n ≤ 3) (w : Fin n → Fin 3) :
    ‖(transportCommutator A B w).toLp‖ ≤ 3 * ((2 : ℝ) ^ n - 1) * h3ProductConstant * M * N := by
  have h := transportCommutator_word_bound_of_advection A B 3 (3 * h3ProductConstant * M * N)
    (fun {k l} horder a i v ↦ by
      simpa only [wordField_cons, wordField_zero, mul_assoc, mul_left_comm, mul_comm] using
        gradient_advection_outer A B M N hA hB (by norm_num : 1 ≤ 1)
          horder a (Fin.cons i Fin.elim0) v)
    (by simpa only [Nat.add_zero] using hn) w Fin.elim0
  simpa only [wordField_zero, mul_assoc, mul_left_comm, mul_comm] using h

end EulerOrdinarySobolev

end

end
