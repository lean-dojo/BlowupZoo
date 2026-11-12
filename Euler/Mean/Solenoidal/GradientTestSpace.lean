/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Mean.Solenoidal.Space
import Mathlib.Analysis.Normed.Operator.Extend
import PDE.FDeriv.PartialDeriv.Energy
import PDE.FDeriv.PartialDeriv.Support
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# The homogeneous gradient space

The boundary operator (3.20) is built on the homogeneous space `Ḣ¹` of vector fields on ℝ³,
modelled as the closure of the gradients of compactly supported smooth vector tests inside L²
gradient tensors. The pairing estimate (3.22) is proved on tests and extended by density. The
bound of an operator norm by its columns is LeanPDE's `norm_le_sum_norm_apply_single`.

## Main definitions

* `Test`: compactly supported smooth vector fields.
* `GradientTensor`: L² gradient tensors.
* `homogeneousSpace`: the homogeneous space `Ḣ¹`.
* `homogeneousGradient`: the gradient map from tests into `Ḣ¹`.

## Main results

* `homogeneousGradient_dense`: test gradients are dense in `Ḣ¹`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanGradientTest

open MeasureTheory EulerMeanSolenoidal PDE
open scoped ContDiff ENNReal NNReal

/-- Smooth compactly supported vector fields, as a function submodule. -/
@[expose] def testSpace : Submodule ℝ (ℝ^3 → ℝ^3) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, by
    change IsCompact (tsupport (0 : ℝ^3 → ℝ^3))
    simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

/-- Smooth compactly supported vector fields on ℝ³. -/
abbrev Test := ↥testSpace

/-- Tests are smooth. -/
theorem Test.smooth (f : Test) : ContDiff ℝ ∞ (f : ℝ^3 → ℝ^3) := f.property.1

/-- Tests have compact support. -/
theorem Test.compact (f : Test) : HasCompactSupport (f : ℝ^3 → ℝ^3) := f.property.2

/-- Each derivative column of a test is in L². -/
theorem Test.column_memLp (f : Test) (i : Fin 3) :
    MemLp (fun x ↦ fderiv ℝ (f : ℝ^3 → ℝ^3) x (EuclideanSpace.single i 1)) 2 volume := by
  exact (contDiff_top_partialDeriv (i := i) f.smooth).continuous.memLp_of_hasCompactSupport
    (f.compact.partialDeriv i)

/-- The derivative `∂ᵢ f` of a vector test as an L² field. -/
def derivativeColumn (f : Test) (i : Fin 3) : L2 :=
  (f.column_memLp i).toLp _

/-- The derivative column is almost everywhere the directional derivative. -/
theorem derivativeColumn_ae (f : Test) (i : Fin 3) :
    derivativeColumn f i =ᵐ[volume]
      fun x ↦ fderiv ℝ (f : ℝ^3 → ℝ^3) x (EuclideanSpace.single i 1) :=
  (f.column_memLp i).coeFn_toLp

/-- Derivative columns are additive. -/
private theorem derivativeColumn_add (f g : Test) (i : Fin 3) :
    derivativeColumn (f + g) i = derivativeColumn f i + derivativeColumn g i := by
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (f+g) i, derivativeColumn_ae f i,
    derivativeColumn_ae g i, Lp.coeFn_add (derivativeColumn f i) (derivativeColumn g i)]
    with x hfg hf hg ha
  simp only [Pi.add_apply] at ha
  rw [hfg, ha, hf, hg]
  change fderiv ℝ ((f : ℝ^3 → ℝ^3) + (g : ℝ^3 → ℝ^3)) x _ = _
  rw [fderiv_add ((f.smooth.differentiable (by simp)).differentiableAt)
    ((g.smooth.differentiable (by simp)).differentiableAt)]
  rfl

/-- Derivative columns are homogeneous. -/
private theorem derivativeColumn_smul (c : ℝ) (f : Test) (i : Fin 3) :
    derivativeColumn (c • f) i = c • derivativeColumn f i := by
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (c • f) i, derivativeColumn_ae f i,
    Lp.coeFn_smul c (derivativeColumn f i)] with x hcf hf hs
  simp only [Pi.smul_apply] at hs
  rw [hcf, hs, hf]
  change fderiv ℝ (c • (f : ℝ^3 → ℝ^3)) x _ = _
  rw [fderiv_const_smul ((f.smooth.differentiable (by simp)).differentiableAt) c]
  rfl

/-- The Hilbert space of three L² derivative columns, with the Frobenius norm. -/
abbrev GradientTensor := PiLp 2 (fun _ : Fin 3 ↦ L2)

/-- The gradient map on compact smooth vector tests. -/
@[expose] def testGradient : Test →ₗ[ℝ] GradientTensor where
  toFun f := WithLp.toLp 2 (fun i ↦ derivativeColumn f i)
  map_add' f g := by ext i : 1; exact derivativeColumn_add f g i
  map_smul' c f := by ext i : 1; exact derivativeColumn_smul c f i

/-- The gradient tensor of a test has the derivative columns as components. -/
theorem testGradient_apply (f : Test) (i : Fin 3) :
    testGradient f i = derivativeColumn f i := by rfl

/-- The derivative norm used by the cutoff bound is controlled by the Hilbert gradient norm. -/
theorem lpNorm_fderiv_le_gradient (f : Test) :
    lpNorm (fderiv ℝ (f : ℝ^3 → ℝ^3)) 2 volume ≤ 3 * ‖testGradient f‖ := by
  let a : Fin 3 → ℝ^3 → ℝ := fun i x ↦
    ‖fderiv ℝ (f : ℝ^3 → ℝ^3) x (EuclideanSpace.single i 1)‖
  have ha (i : Fin 3) : MemLp (a i) 2 volume := (f.column_memLp i).norm
  have hsum : MemLp (∑ i : Fin 3, a i) 2 volume := memLp_finsetSum' Finset.univ (fun i _ ↦ ha i)
  calc
    lpNorm (fderiv ℝ (f : ℝ^3 → ℝ^3)) 2 volume ≤ lpNorm (∑ i : Fin 3, a i) 2 volume :=
      lpNorm_mono_real hsum (fun x ↦ by
        simpa [a] using (fderiv ℝ (f : ℝ^3 → ℝ^3) x).norm_le_sum_norm_apply_single)
    _ ≤ ∑ i : Fin 3, lpNorm (a i) 2 volume := lpNorm_sum_le (fun i _ ↦ ha i) (by norm_num)
    _ = ∑ i : Fin 3, ‖derivativeColumn f i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [derivativeColumn, Lp.norm_toLp, toReal_eLpNorm]
      exact lpNorm_norm (f.column_memLp i).aestronglyMeasurable 2
    _ ≤ ∑ _i : Fin 3, ‖testGradient f‖ :=
      Finset.sum_le_sum (fun i _ ↦ PiLp.norm_apply_le (testGradient f) i)
    _ = 3 * ‖testGradient f‖ := by simp

/-- Homogeneous H¹ is the closed subspace generated by compact test gradients. -/
@[expose] def homogeneousSpace : Submodule ℝ GradientTensor := testGradient.range.topologicalClosure

/-- The homogeneous space is complete. -/
instance : CompleteSpace homogeneousSpace :=
  testGradient.range.isClosed_topologicalClosure.completeSpace_coe

/-- The dense map from tests into the homogeneous Hilbert space. -/
@[expose] def homogeneousGradient : Test →ₗ[ℝ] homogeneousSpace :=
  testGradient.codRestrict homogeneousSpace
    (fun f ↦ testGradient.range.le_topologicalClosure (LinearMap.mem_range_self _ f))

/-- Test gradients are dense in the homogeneous space. -/
theorem homogeneousGradient_dense : DenseRange homogeneousGradient := by
  rw [DenseRange, Subtype.dense_iff]
  rw [← Set.range_comp]
  exact fun _ hx ↦ hx

end Euler.MeanGradientTest
