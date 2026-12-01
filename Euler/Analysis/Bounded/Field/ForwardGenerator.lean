/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

import Euler.Analysis.Gevrey.Basic
public import Euler.Analysis.Bounded.Field.GramGevrey
import Euler.Transverse.Forward.CoefficientGevrey

/-!
# The forward generator of the mean inverse

After the Lax-Milgram step of §3.3, the mean displacement solves an evolution equation whose
coefficients involve the Gram operator `Q*Q` of the frame `Q`. The Gram inverse is built in the
Banach algebra of bounded fields, which gives the coefficient `-2(Q*Q)⁻¹Q*Q₁` and the
projected-forcing coefficient `(Q*Q)⁻¹Q*`. Their smoothness and factorial estimates are proved in
the uniform space-time norm.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.BoundedFieldForwardGenerator

open Set ContinuousLinearMap Euler.BoundedFieldCalculus Euler.BoundedFieldGramInverse
  Euler.TransverseGramInverse Euler.OperatorGevreyCalculus Euler.Gevrey Euler.TimeLpGramGevrey
  Euler.TransverseForwardCoefficientGevrey
open scoped BoundedContinuousFunction ContDiff

variable {α K U E : Type*} [TopologicalSpace α] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The canonical normed additive group of frame operators. -/
public local instance frameOperatorNormedAddCommGroup :
    NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
/-- The canonical normed additive group of operators back to the frame space. -/
public local instance adjointOperatorNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
/-- The canonical normed additive group of endomorphisms of the frame space. -/
public local instance generatorOperatorNormedAddCommGroup :
    NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
/-- The uniform normed additive group of bounded frame fields. -/
public local instance frameFieldNormedAddCommGroup :
    NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
/-- The uniform normed additive group of bounded adjoint fields. -/
public local instance adjointFieldNormedAddCommGroup :
    NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
/-- The uniform normed additive group of bounded generator fields. -/
public local instance generatorFieldNormedAddCommGroup :
    NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The projected-forcing coefficient field. -/
@[expose] def leftInversePath (c : ℝ) (hc : 0 < c) (Q : C(K, α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q t x v‖ ^ 2) : C(K, α →ᵇ E →L[ℝ] U) :=
  pathCompositionMap (inversePath c hc Q hQ) (pathAdjointMap Q)

/-- The coefficient `-2(Q*Q)⁻¹Q*Q₁` of the forward generator. -/
@[expose] def generatorPath (c : ℝ) (hc : 0 < c) (Q Q₁ : C(K, α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q t x v‖ ^ 2) : C(K, α →ᵇ U →L[ℝ] U) :=
  (-2 : ℝ) • pathCompositionMap (leftInversePath c hc Q hQ) Q₁

/-- The left inverse path at `(t, x)` is `(Q* Q)⁻¹ Q*`, all at `(t, x)`. -/
@[simp] theorem leftInversePath_apply (c : ℝ) (hc : 0 < c) (Q : C(K, α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q t x v‖ ^ 2) (t : K) (x : α) :
    leftInversePath c hc Q hQ t x = (gramInverse (Q t x) c hc (hQ t x)).comp (Q t x).adjoint := by
  rfl

/-- The generator path at `(t, x)` is `-2 (Q* Q)⁻¹ Q* Q₁`, all at `(t, x)`. -/
@[simp] theorem generatorPath_apply (c : ℝ) (hc : 0 < c) (Q Q₁ : C(K, α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q t x v‖ ^ 2) (t : K) (x : α) :
    generatorPath c hc Q Q₁ hQ t x =
      (-2 : ℝ) • (gramInverse (Q t x) c hc (hQ t x)).comp ((Q t x).adjoint.comp (Q₁ t x)) := by rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Parameter regularity of the projected-forcing coefficient. -/
theorem leftInversePath_contDiff (c : ℝ) (hc : 0 < c) (Q : P → C(K, α →ᵇ U →L[ℝ] E))
    (hQ : ∀ y t x v, c * ‖v‖ ^ 2 ≤ ‖Q y t x v‖ ^ 2) {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) :
    ContDiff ℝ n (fun y ↦ leftInversePath c hc (Q y) (hQ y)) :=
  pathComposition_contDiff _ _ (inversePath_contDiff c hc Q hQ hQr)
      ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQr)

/-- Parameter regularity of the forward generator. -/
theorem generatorPath_contDiff (c : ℝ) (hc : 0 < c) (Q Q₁ : P → C(K, α →ᵇ U →L[ℝ] E))
    (hQ : ∀ y t x v, c * ‖v‖ ^ 2 ≤ ‖Q y t x v‖ ^ 2) {n : ℕ∞ω}
    (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun y ↦ generatorPath c hc (Q y) (Q₁ y) (hQ y)) :=
  (pathComposition_contDiff _ Q₁ (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r).const_smul (-2 : ℝ)

variable (Q Q₁ : P → C(K, α →ᵇ U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ y t x v, c * ‖v‖ ^ 2 ≤ ‖Q y t x v‖ ^ 2)
  (hQr : ContDiff ℝ ∞ Q) (hQ₁r : ContDiff ℝ ∞ Q₁)
  (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2 * gramCost c C₀ 1 * (Rc + 1) ≤ Ri)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)

include hQr hRc hC₀ hRi hbQ in
/-- The projected-forcing coefficient has a polynomial shift-zero amplitude. -/
theorem leftInversePath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ leftInversePath c hc (Q y) (hQ y)) x‖ ≤
      (3 * Ri * C₀) * majorant (4 * Ri) 0 n := by
  obtain ⟨hi, hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4 * Ri := by positivity
  have hbQ' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q y‖ ≤ C₀ * majorant (4 * Ri) 0 j :=
    (hbQ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4 * Ri) hRc hbase 0 j) hC₀)
  have hbAdj := contraction_bound (pathAdjointMap (α := α) (K := K) (U := U) (E := E))
    pathAdjointMap_norm Q hQr (4 * Ri) C₀ hrad hC₀ 0 hbQ'
  exact pathComposition_bound (fun y ↦ inversePath c hc (Q y) (hQ y))
    (fun y ↦ pathAdjointMap (Q y)) (inversePath_contDiff c hc Q hQ hQr)
    ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQr) (4 * Ri) Ri C₀ hrad hi
        hC₀ 0 0
    (Euler.BoundedFieldGramInverse.inversePath_coefficient_bound Q c hc hQ hQr Rc C₀ hRc hC₀ hbQ Ri
        hi hRi)
    hbAdj n x

include hQr hQ₁r hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The forward generator satisfies a polynomial bound on its parameter derivatives. -/
theorem generatorPath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ generatorPath c hc (Q y) (Q₁ y) (hQ y)) x‖ ≤
      (18 * Ri * C₀ * C₁) * majorant (4 * Ri) 0 n := by
  obtain ⟨hi, hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4 * Ri := by positivity
  have hbQ₁' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q₁ y‖ ≤ C₁ * majorant (4 * Ri) 0 j :=
    (hbQ₁ j y).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4 * Ri) hRc hbase 0 j) hC₁)
  let A := fun y ↦ pathCompositionMap (leftInversePath c hc (Q y) (hQ y)) (Q₁ y)
  have hAr : ContDiff ℝ ∞ A := pathComposition_contDiff _ Q₁
    (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r
  have hAb : ‖iteratedFDeriv ℝ n A x‖ ≤ (3 * (3 * Ri * C₀) * C₁) * majorant (4 * Ri) 0 n :=
    pathComposition_bound _ Q₁ (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r
      (4 * Ri) (3 * Ri * C₀) C₁ hrad (by positivity) hC₁ 0 0
      (leftInversePath_bound Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ) hbQ₁' n x
  change ‖iteratedFDeriv ℝ n (fun y ↦ (-2 : ℝ) • A y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hAr.contDiffAt.of_le (by simp)), norm_smul]
  norm_num only [norm_neg, Real.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hAb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end Euler.BoundedFieldForwardGenerator
