/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

public import Euler.Analysis.Gevrey.Basic
public import Euler.Packets.Coefficients.Cofactor.Operator

/-!
# Gevrey bounds for the inverse, strain and curvature of a deformation

For a determinant-one deformation `F` the inverse is the adjugate, a
quadratic expression in the entries of `F`. Gevrey bounds on `F` therefore
give Gevrey bounds on `F⁻¹` with a polynomial constant. The strain
`M = Ḟ F⁻¹` and curvature `H = -F̈ F⁻¹` are recovered the same way from the
first two time jets of `F`, which gives the constants `27 C² C₁` and
`27 C² C₂` used for the parent coefficient bounds.

## Main results

* `adjugate_bound`: Gevrey constant `C` for `F` gives `9C²` for its adjugate.
* `inverse_bound`: the same bound for the inverse of a determinant-one field.
* `recovered_strain_eq`, `recovered_curvature_eq`: `M = Ḟ adj F` and `H = -F̈ adj F`.
* `strain_bound`, `curvature_bound`: the Gevrey constants `27 C² C₁` and `27 C² C₂`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCofactor

open Set ContinuousLinearMap InnerProductSpace Euler.PacketPiola Euler.OperatorGevreyCalculus
  Euler.Gevrey
open scoped ContDiff

private local instance : NormedAddCommGroup EndSpace := inferInstance
private local instance : NormedSpace ℝ EndSpace := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) :=
    inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The adjugate of a smooth matrix field is smooth, since it is a bilinear
expression in the entries. -/
private theorem adjugate_contDiff (F : P → EndSpace) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ adjugate (F x)) :=
  (cofactorBilinear.contDiff.comp hF).clm_apply hF

/-- Gevrey bounds with constant `C` on a matrix field give Gevrey bounds
with constant `9C²` on its adjugate. -/
private theorem adjugate_bound (F : P → EndSpace) (hF : ContDiff ℝ ∞ F)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C * majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ adjugate (F y)) x‖ ≤ (9*C^2)*majorant R 0 n := by
  have hp := sequence_product_majorant R C C hR hC hC 0 0
    (fun k ↦ ‖iteratedFDeriv ℝ k F x‖) (fun k ↦ ‖iteratedFDeriv ℝ k F x‖)
    (fun k ↦ by simpa only [abs_norm] using hFb k x)
    (fun k ↦ by simpa only [abs_norm] using hFb k x) n
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
      ‖iteratedFDeriv ℝ i F x‖*‖iteratedFDeriv ℝ (n-i) F x‖) ≤
      (3*C*C)*majorant R 0 n := (le_abs_self _).trans (by simpa only [zero_add] using hp)
  calc
    _ ≤ ‖cofactorBilinear‖*(∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i F x‖*‖iteratedFDeriv ℝ (n-i) F x‖) :=
      cofactorBilinear.norm_iteratedFDeriv_le_of_bilinear hF hF x (by simp)
    _ ≤ ‖cofactorBilinear‖*((3*C*C)*majorant R 0 n) :=
      mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ ≤ 3*((3*C*C)*majorant R 0 n) :=
      mul_le_mul_of_nonneg_right cofactorBilinear_norm
        (mul_nonneg (by positivity) (majorant_nonneg R hR 0 n))
    _ = (9*C^2)*majorant R 0 n := by ring

/-- The inverse of a determinant-one matrix field inherits the adjugate
bound `9C²`. -/
theorem inverse_bound (F I : P → EndSpace) (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (hI : ∀ x v, I x (F x v) = v)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C * majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n I x‖ ≤ (9*C^2)*majorant R 0 n := by
  have he : I = fun x ↦ adjugate (F x) :=
    funext (fun x ↦ inverse_eq_adjugate (F x) (I x) (hdet x) (hI x))
  rw [he]
  exact adjugate_bound F hF R C hR hC hFb n x

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `Ḟ = M F` and `det F = 1`, the strain is recovered as `M = Ḟ adj F`.
-/
private theorem recovered_strain_eq (F F₁ M : P → EndSpace)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₁ : ∀ x v, F₁ x v = M x (F x v)) :
    M = fun x ↦ (F₁ x).comp (adjugate (F x)) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  have hv : F x (adjugate (F x) v) = v :=
    congrArg (fun L : EndSpace ↦ L v) (comp_adjugate (F x) (hdet x))
  change M x v = F₁ x (adjugate (F x) v)
  rw [h₁, hv]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `F̈ = -H F` and `det F = 1`, the curvature is recovered as `H = -F̈
adj F`. -/
private theorem recovered_curvature_eq (F F₂ H : P → EndSpace)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₂ : ∀ x v, F₂ x v = -(H x (F x v))) :
    H = fun x ↦ -((F₂ x).comp (adjugate (F x))) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  have hv : F x (adjugate (F x) v) = v :=
    congrArg (fun L : EndSpace ↦ L v) (comp_adjugate (F x) (hdet x))
  change H x v = -(F₂ x (adjugate (F x) v))
  rw [h₂, hv, neg_neg]

/-- The recovered strain `Ḟ adj F` has Gevrey constant `27 C² C₁`. -/
theorem strain_bound (F F₁ M : P → EndSpace)
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₁ : ∀ x v, F₁ x v = M x (F x v))
    (R C C₁ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C * majorant R 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n M x‖ ≤ (27*C^2*C₁)*majorant R 0 n := by
  rw [recovered_strain_eq F F₁ M hdet h₁]
  have h := clm_comp_bound F₁ (fun y ↦ adjugate (F y)) hF₁ (adjugate_contDiff F hF)
    R C₁ (9*C^2) hR hC₁ (by positivity) 0 0 hF₁b
    (adjugate_bound F hF R C hR hC hFb) n x
  exact h.trans_eq (by rw [zero_add]; ring)

/-- The recovered curvature `-F̈ adj F` has Gevrey constant `27 C² C₂`. -/
theorem curvature_bound (F F₂ H : P → EndSpace)
    (hF : ContDiff ℝ ∞ F) (hF₂ : ContDiff ℝ ∞ F₂)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₂ : ∀ x v, F₂ x v = -(H x (F x v)))
    (R C C₂ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C * majorant R 0 n)
    (hF₂b : ∀ n x, ‖iteratedFDeriv ℝ n F₂ x‖ ≤ C₂ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n H x‖ ≤ (27*C^2*C₂)*majorant R 0 n := by
  rw [recovered_curvature_eq F F₂ H hdet h₂]
  have h := neg_bound (fun y ↦ (F₂ y).comp (adjugate (F y))) R (3*C₂*(9*C^2)) 0
    (fun n x ↦ by
      simpa only [zero_add] using clm_comp_bound F₂ (fun y ↦ adjugate (F y))
        hF₂ (adjugate_contDiff F hF) R C₂ (9*C^2) hR hC₂ (by positivity) 0 0 hF₂b
        (adjugate_bound F hF R C hR hC hFb) n x) n x
  exact h.trans_eq (by ring)

end Euler.PacketCofactor
