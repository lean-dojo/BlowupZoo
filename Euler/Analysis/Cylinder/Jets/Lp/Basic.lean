/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Cover.Tensor
public import Euler.Analysis.Cylinder.Cover.Descent.Jets

/-!
# Descended derivative tensors in cylinder L²

The `n`-th derivative tensor of a smooth cylinder field is the iterated derivative of its lift to
the covering space, which is deck periodic and so descends to the cylinder. The tensor lies in
cylinder L² whenever every ordered coordinate word does. The norm bound is the ordered-word sum
times `‖coordinateEquiv⁻¹‖ⁿ`, with no extra alphabet factor.

## Main definitions

* `tensor`: the `n`-th derivative tensor of a cylinder field, descended from the covering space

## Main results

* `cover_periodic`: a field on the cylinder, pulled back to the cover, is invariant under the deck
  translations
* `tensor_continuous`: the derivative tensor of a smooth field is continuous
* `tensor_memLp`: the derivative tensor lies in L² whenever every coordinate word of order `n` does

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderJetLp

open Set MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderCoordinates
  Euler.CylinderSobolev Euler.CylinderSmoothOrbit Euler.CylinderCoverDescent
open scoped ContDiff ENNReal NNReal

variable (P : ℝ) [Fact (0 < P)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A field on the cylinder, pulled back to the cover, is invariant under the deck translations. -/
theorem cover_periodic (f : LiftDomain P → V) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    f (coveringMap P (z.1,(c : ℝ)+z.2)) = f (coveringMap P z) :=
  congrArg f (Euler.CylinderMeasureDescent.coveringMap_deck P c z)

/-- The `n`-th derivative tensor of a cylinder field, descended from the covering space. -/
@[expose] def tensor (f : LiftDomain P → V) (n : ℕ) (q : LiftDomain P) : LiftTangent [×n]→L[ℝ] V :=
  jetSeries P (fun z ↦ f (coveringMap P z)) q n

/-- The derivative tensor of a smooth field is continuous. -/
private theorem tensor_continuous (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ) :
    Continuous (tensor P f n) :=
  descend_continuous P _
    ((coverField_contDiff P f hf).continuous_iteratedFDeriv (by simp))
    (fiber_constant_of_deck P _ (iteratedFDeriv_deck P _ (cover_periodic P f) n))

/-- Pointwise, the derivative tensor is bounded by the ordered-word sum times
`‖coordinateEquiv⁻¹‖ⁿ`. -/
private theorem tensor_norm_le (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ) (q : LiftDomain P) :
    ‖tensor P f n q‖ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
      ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖ := by
  have h := coverField_tensor_norm_le P n f hf (sectionPoint P q)
  simpa only [tensor, jetSeries, descend, coveringMap_sectionPoint] using h

/-- The derivative tensor lies in L² whenever every coordinate word of order `n` does. -/
theorem tensor_memLp (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ)
    (hLp : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative P w f) 2 (liftMeasure P)) :
    MemLp (tensor P f n) 2 (liftMeasure P) := by
  have hs : MemLp (fun q ↦ ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖)
      2 (liftMeasure P) := memLp_finsetSum _ (fun w _ ↦ (hLp w).norm)
  apply (hs.const_mul (‖coordinateEquiv.symm.toContinuousLinearMap‖^n)).of_le
    (tensor_continuous P f hf n).aestronglyMeasurable
  filter_upwards [] with q
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) n)
    (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)))]
  exact tensor_norm_le P f hf n q

/-- L² bound for the derivative tensor by the sum of the L² norms of the coordinate words. -/
theorem tensor_eLpNorm_le (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ)
    (hLp : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative P w f) 2 (liftMeasure P)) :
    (eLpNorm (tensor P f n) 2 (liftMeasure P)).toReal ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        ∑ w : Fin n → Fin 4,
        (eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P)).toReal := by
  let C : ℝ≥0 := ⟨‖coordinateEquiv.symm.toContinuousLinearMap‖^n, pow_nonneg (norm_nonneg _) n⟩
  have hA : eLpNorm (tensor P f n) 2 (liftMeasure P) ≤
      (C : ℝ≥0∞) * eLpNorm
        (fun q ↦ ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖) 2 (liftMeasure P) := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (tensor_continuous P f hf n).aestronglyMeasurable
    filter_upwards [] with q
    apply NNReal.coe_le_coe.mp
    change ‖tensor P f n q‖ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
      ‖∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))]
    exact tensor_norm_le P f hf n q
  have he : (fun q ↦ ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖) =
      ∑ w : Fin n → Fin 4, (fun q ↦ ‖iteratedFieldDerivative P w f q‖) := by
    funext q
    simp only [Finset.sum_apply]
  rw [he] at hA
  have hB := eLpNorm_sum_le (μ := liftMeasure P) (s := Finset.univ)
    (f := fun w : Fin n → Fin 4 ↦ fun q ↦ ‖iteratedFieldDerivative P w f q‖)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hnorm (w : Fin n → Fin 4) :
      eLpNorm (fun q ↦ ‖iteratedFieldDerivative P w f q‖) 2 (liftMeasure P) =
        eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P) :=
    eLpNorm_norm _ (hLp w).aestronglyMeasurable
  simp_rw [hnorm] at hB
  have hC : (C : ℝ≥0∞) * ∑ w : Fin n → Fin 4,
      eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.sum_ne_top.mpr (fun w _ ↦ (hLp w).eLpNorm_ne_top)
  have hm : (C : ℝ≥0∞) * eLpNorm
      (∑ w : Fin n → Fin 4, (fun q ↦ ‖iteratedFieldDerivative P w f q‖)) 2 (liftMeasure P) ≤
      (C : ℝ≥0∞) * ∑ w : Fin n → Fin 4,
        eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P) := by gcongr
  have h := ENNReal.toReal_mono hC (hA.trans hm)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_sum (fun w _ ↦ (hLp w).eLpNorm_ne_top)] at h
  exact h

end Euler.CylinderJetLp
