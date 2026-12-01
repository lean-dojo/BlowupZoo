/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Energy.L2Integration
public import Euler.LocalTheory.Sobolev.Field.Algebra

/-!
# Middle-derivative interpolation by cubic testing

The `H³` energy estimate needs the product `D²u·D²u` in `L²` with a constant linear in
`‖∇u‖_∞`. For a scalar smooth field `a` and a direction `v`, integration by parts gives
`‖(∂ᵥa)²‖₂² = -3⟪a(∂ᵥa)², ∂ᵥ²a⟫`, hence `‖(∂ᵥa)²‖₂ ≤ 3K‖∂ᵥ²a‖₂` when `|a| ≤ K`. The
argument tests against a cubic and needs no support or interpolation hypothesis. Mixed
products then follow from the square bounds by Cauchy-Schwarz. This is the `L⁴` step behind
(5.2) in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerLpTranslation
  EulerLpTranslation.SmoothL2Field

/-- `‖ab‖₂² = ⟪a², b²⟫`. -/
private theorem scalarProduct_norm_square (A B : SmoothL2Field ℝ) :
    ‖(scalarProduct A B).toLp‖ ^ 2 =
      ⟪(scalarProduct A A).toLp, (scalarProduct B B).toLp⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, field_inner, field_inner]
  apply integral_congr_ae
  filter_upwards with x
  simp only [scalarProduct_field, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- Integration by parts `‖(∂ᵥa)²‖₂² = -3⟪a(∂ᵥa)², ∂ᵥ²a⟫`. -/
private theorem directional_square_identity (A : SmoothL2Field ℝ) (v : ℝ^3) :
    ‖(scalarProduct (A.directionalField v) (A.directionalField v)).toLp‖ ^ 2 =
      -3 * ⟪(scalarProduct A
        (scalarProduct (A.directionalField v) (A.directionalField v))).toLp,
        ((A.directionalField v).directionalField v).toLp⟫_ℝ := by
  let B := A.directionalField v
  let S := scalarProduct B B
  let C := scalarProduct B S
  have hs : ⟪B.toLp, C.toLp⟫_ℝ = ‖S.toLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, field_inner, field_inner]
    apply integral_congr_ae
    filter_upwards with x
    simp only [C, S, scalarProduct_field, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hd : ⟪A.toLp, (C.directionalField v).toLp⟫_ℝ =
      3 * ⟪(scalarProduct A S).toLp, (B.directionalField v).toLp⟫_ℝ := by
    rw [field_inner, field_inner, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [C, S, scalarProduct_directional, addField_field, scalarProduct_field,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hi := field_directional_inner A C v
  change ⟪B.toLp, C.toLp⟫_ℝ = -⟪A.toLp, (C.directionalField v).toLp⟫_ℝ at hi
  rw [hs, hd] at hi
  change ‖S.toLp‖ ^ 2 = -3 * ⟪(scalarProduct A S).toLp, (B.directionalField v).toLp⟫_ℝ
  linarith

/-- `‖(∂ᵥa)²‖₂ ≤ 3K‖∂ᵥ²a‖₂` when `|a| ≤ K`. -/
theorem directional_square_norm (A : SmoothL2Field ℝ) (v : ℝ^3)
    (K : ℝ) (hK : ∀ x, ‖A.field x‖ ≤ K) :
    ‖(scalarProduct (A.directionalField v) (A.directionalField v)).toLp‖ ≤
      3 * K * ‖((A.directionalField v).directionalField v).toLp‖ := by
  let S := scalarProduct (A.directionalField v) (A.directionalField v)
  let Z := (A.directionalField v).directionalField v
  have hK0 : 0 ≤ K := (norm_nonneg (A.field 0)).trans (hK 0)
  have hb := scalarProduct_norm_left A S K hK
  have hi := directional_square_identity A v
  change ‖S.toLp‖ ^ 2 = -3 * ⟪(scalarProduct A S).toLp, Z.toLp⟫_ℝ at hi
  have hs : ‖S.toLp‖ ^ 2 ≤ (3 * K * ‖Z.toLp‖) * ‖S.toLp‖ := by
    calc
      _ ≤ 3*|⟪(scalarProduct A S).toLp, Z.toLp⟫_ℝ| := by
        rw [hi]
        have h := neg_le_abs ⟪(scalarProduct A S).toLp, Z.toLp⟫_ℝ
        linarith
      _ ≤ 3 * (‖(scalarProduct A S).toLp‖ * ‖Z.toLp‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 3 * ((K * ‖S.toLp‖) * ‖Z.toLp‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (by norm_num)
      _ = _ := by ring
  change ‖S.toLp‖ ≤ 3 * K * ‖Z.toLp‖
  have hc : 0 ≤ 3 * K * ‖Z.toLp‖ := by positivity
  nlinarith [norm_nonneg S.toLp]

/-- `‖ab‖₂ ≤ C` when `‖a²‖₂ ≤ C` and `‖b²‖₂ ≤ C`. -/
theorem scalarProduct_norm_of_square_bounds (A B : SmoothL2Field ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hA : ‖(scalarProduct A A).toLp‖ ≤ C)
    (hB : ‖(scalarProduct B B).toLp‖ ≤ C) :
    ‖(scalarProduct A B).toLp‖ ≤ C := by
  have hs : ‖(scalarProduct A B).toLp‖ ^ 2 ≤ C ^ 2 := by
    rw [scalarProduct_norm_square]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul hA hB (norm_nonneg _) hC).trans_eq (by ring))
  nlinarith [norm_nonneg (scalarProduct A B).toLp]

end EulerOrdinarySobolev
