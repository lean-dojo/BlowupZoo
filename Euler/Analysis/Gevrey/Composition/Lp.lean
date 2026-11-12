/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Composition.Basic
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Composition with outer derivatives in L²

The derivatives of `g ∘ f` are bounded when the positive derivatives of `f` satisfy sup bounds `B Rʲ
(j!)²` and the derivatives of `g` are measured in L². The L² norm of the outer factor is transported
by a measure-preserving map, so it is neither replaced by a pointwise bound nor by the volume of the
domain. §3.8 uses this with the volume-preserving flow `Φ` of the transport field, where `‖(∂b) ∘
Φ‖₂ = ‖∂b‖₂`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

namespace Euler.GevreyCompositionLp

open Euler.GevreyComposition

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The product of the inner bounds `B R^{jᵢ} (jᵢ!)²` over the parts of an ordered partition. -/
@[expose] def innerPartitionBound {n : ℕ} (B R : ℝ) (c : OrderedFinpartition n) : ℝ :=
  ∏ i, B * R ^ (c.partSize i) * ((c.partSize i).factorial : ℝ) ^ 2

/-- The inner partition bound is nonnegative. -/
lemma innerPartitionBound_nonneg {n : ℕ} (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (c : OrderedFinpartition n) : 0 ≤ innerPartitionBound B R c := by cas

/-- Pointwise Faà di Bruno bound for `g ∘ f` as a partition sum of inner bounds times outer
derivatives. -/
private theorem composition_partition_bound (f : E → E) (g : E → F)
    (n : ℕ) (x : E) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (B R : ℝ)
    (hfjet : ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * R ^ j * (j.factorial : ℝ) ^ 2) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      ∑ c : OrderedFinpartition n,
        innerPartitionBound B R c * ‖iteratedFDeriv ℝ c.length g (f x)‖ := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  calc
    _ ≤ ‖iteratedFDeriv ℝ c.length g (f x)‖ *
        ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ :=
      c.norm_compAlongOrderedFinpartition_le _ _
    _ ≤ ‖iteratedFDeriv ℝ c.length g (f x)‖ * innerPartitionBound B R c := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
        (fun i _ ↦ hfjet _ (c.partSize_pos i) (c.partSize_le i))
    _ = _ := mul_comm _ _

variable [MeasurableSpace E]

/-- The L² composition estimate `composition_memLp_and_bound` for nonnegative constants `A` and
`S`. -/
private theorem composition_memLp_and_bound_of_nonneg
    (μ : Measure E) (f : E → E) (g : E → F)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hmp : MeasurePreserving f μ μ) (n : ℕ)
    (hfg : AEStronglyMeasurable (iteratedFDeriv ℝ n (g ∘ f)) μ)
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hgLp : ∀ j ≤ n, MemLp (iteratedFDeriv ℝ j g) 2 μ)
    (hgjet : ∀ j ≤ n,
      (eLpNorm (iteratedFDeriv ℝ j g) 2 μ).toReal ≤ A * S ^ j * (j.factorial : ℝ) ^ 2)
    (hfjet : ∀ j, 0 < j → j ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * R ^ j * (j.factorial : ℝ) ^ 2) :
    MemLp (iteratedFDeriv ℝ n (g ∘ f)) 2 μ ∧
      (eLpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 μ).toReal ≤
        A * (R * (B * S + 2)) ^ n * (n.factorial : ℝ) ^ 2 := by
  let H : OrderedFinpartition n → E → ℝ := fun c x ↦
    innerPartitionBound B R c * ‖iteratedFDeriv ℝ c.length g (f x)‖
  have hHpos (c : OrderedFinpartition n) (x : E) : 0 ≤ H c x :=
    mul_nonneg (innerPartitionBound_nonneg B R hB hR c) (norm_nonneg _)
  have hHLp (c : OrderedFinpartition n) : MemLp (H c) 2 μ :=
    (((hgLp c.length c.length_le).norm).comp_measurePreserving hmp).const_mul _
  have hsumLp : MemLp (fun x ↦ ∑ c : OrderedFinpartition n, H c x) 2 μ :=
    memLp_finsetSum _ (fun c _ ↦ hHLp c)
  have hdom (x : E) : ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ ∑ c : OrderedFinpartition n, H c x :=
    composition_partition_bound f g n x
      (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
      B R (fun j hj hjn ↦ hfjet j hj hjn x)
  have hcompLp : MemLp (iteratedFDeriv ℝ n (g ∘ f)) 2 μ := by
    apply hsumLp.of_le hfg
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun c _ ↦ hHpos c x))]
    exact hdom x
  refine ⟨hcompLp, ?_⟩
  have he : (fun x ↦ ∑ c : OrderedFinpartition n, H c x) = ∑ c : OrderedFinpartition n, H c := by
    funext x
    simp only [Finset.sum_apply]
  have hsumNorm := eLpNorm_sum_le (f := H) (s := Finset.univ) (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hLpNorm : eLpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 μ ≤
      ∑ c : OrderedFinpartition n, eLpNorm (H c) 2 μ := by
    apply (eLpNorm_mono_ae_real hfg (Filter.Eventually.of_forall hdom)).trans
    rw [he]
    exact hsumNorm
  have hreal := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr (fun c _ ↦ (hHLp c).eLpNorm_ne_top)) hLpNorm
  rw [ENNReal.toReal_sum (fun c _ ↦ (hHLp c).eLpNorm_ne_top)] at hreal
  have hHnorm (c : OrderedFinpartition n) :
      (eLpNorm (H c) 2 μ).toReal = innerPartitionBound B R c *
        (eLpNorm (iteratedFDeriv ℝ c.length g) 2 μ).toReal := by
    have hfun : H c = innerPartitionBound B R c •
        ((fun y ↦ ‖iteratedFDeriv ℝ c.length g y‖) ∘ f) := rfl
    rw [hfun, eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving (hgLp c.length c.length_le).aestronglyMeasurable.norm hmp,
      eLpNorm_norm _ (hgLp c.length c.length_le).aestronglyMeasurable,
      ENNReal.toReal_mul, toReal_enorm,
      Real.norm_of_nonneg (innerPartitionBound_nonneg B R hB hR c)]
  simp_rw [hHnorm] at hreal
  calc
    _ ≤ ∑ c : OrderedFinpartition n, innerPartitionBound B R c *
        (eLpNorm (iteratedFDeriv ℝ c.length g) 2 μ).toReal := hreal
    _ ≤ ∑ c : OrderedFinpartition n, innerPartitionBound B R c *
        (A * S ^ c.length * (c.length.factorial : ℝ) ^ 2) := by
      exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
        (hgjet c.length c.length_le) (innerPartitionBound_nonneg B R hB hR c)
    _ = A * R ^ n * partitionSum n (B * S) := by
      rw [partitionSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [mul_comm]
      exact partition_bound_factorization c A B R S
    _ ≤ A * R ^ n * ((B * S + 2) ^ n * (n.factorial : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (partitionSum_le n (B * S) (mul_nonneg hB hS))
        (mul_nonneg hA (pow_nonneg hR n))
    _ = _ := by rw [mul_pow]; ring

/-- An L² composition estimate with factorial-square growth.
The measurability premise is automatic for smooth finite-dimensional
fields with the Borel measurable structure, and no L² premise is required
for the composed derivative. -/
theorem composition_memLp_and_bound
    (μ : Measure E) (f : E → E) (g : E → F)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hmp : MeasurePreserving f μ μ) (n : ℕ)
    (hfg : AEStronglyMeasurable (iteratedFDeriv ℝ n (g ∘ f)) μ)
    (A B R S : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hgLp : ∀ j ≤ n, MemLp (iteratedFDeriv ℝ j g) 2 μ)
    (hgjet : ∀ j ≤ n,
      (eLpNorm (iteratedFDeriv ℝ j g) 2 μ).toReal ≤ A * S ^ j * (j.factorial : ℝ) ^ 2)
    (hfjet : ∀ j, 0 < j → j ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * R ^ j * (j.factorial : ℝ) ^ 2) :
    MemLp (iteratedFDeriv ℝ n (g ∘ f)) 2 μ ∧
      (eLpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 μ).toReal ≤
        A * (R * (B * S + 2)) ^ n * (n.factorial : ℝ) ^ 2 := by
  have hA : 0 ≤ A := ENNReal.toReal_nonneg.trans (by simpa using hgjet 0 (Nat.zero_le n))
  rcases le_or_gt 0 S with hS | hS
  · exact composition_memLp_and_bound_of_nonneg μ f g hf hg hmp n hfg A B R S hA hB hR hS hgLp
      hgjet hfjet
  -- A negative `S`: the zeroth jet bound does not see `S`, and from order one on the bounds force
  -- `A = 0`; in both cases the bound with `S = 0` is the claim.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using composition_memLp_and_bound_of_nonneg μ f g hf hg hmp 0 hfg A B R 0 hA hB hR le_rfl
      hgLp (fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simpa using hgjet 0 le_rfl) hfjet
  have hAS : 0 ≤ A * S := by simpa using ENNReal.toReal_nonneg.trans (hgjet 1 hn)
  obtain rfl : A = 0 := le_antisymm (nonpos_of_mul_nonneg_left hAS hS) hA
  simpa using composition_memLp_and_bound_of_nonneg μ f g hf hg hmp n hfg 0 B R 0 le_rfl hB hR
    le_rfl hgLp (fun j hj ↦ by simpa using hgjet j hj) hfjet

end Euler.GevreyCompositionLp
