/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.LocalTheory.Limits.Smooth
public import Euler.Packets.Field.Bounds.PhysicalSobolev
import Euler.Analysis.Smooth.L2.ScalingContinuity

/-!
# Series of smooth L² fields

A series of smooth L² fields that is absolutely summable in every Sobolev norm has a smooth L² sum.
The partial sums converge to it in every Sobolev norm, pointwise, and in each L² jet, and a common
closed support contains the support of the sum.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SmoothL2Series

open Set Filter Finset MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerOrdinarySobolev Euler.PhysicalL2Scaling Euler.SmoothFieldSobolevTime
  Euler.MeanSmoothRepresentative
open scoped Topology ContDiff

/-- The tensor norm is the sum of the L² norms of the derivatives. -/
theorem tensorNorm_eq_derivativeSum (A : SmoothL2Field ℝ^3) (s : ℕ) :
    tensorNorm s A = derivativeSum s A.field := by
  unfold tensorNorm derivativeSum
  apply sum_congr rfl
  intro n _
  rw [norm_jetLp, toReal_eLpNorm]

/-- Triangle inequality for the tensor norm. -/
theorem tensorNorm_add_le (A B : SmoothL2Field ℝ^3) (s : ℕ) :
    tensorNorm s (addField A B) ≤ tensorNorm s A + tensorNorm s B := by
  simp only [tensorNorm, ← sum_add_distrib]
  exact sum_le_sum (fun n _ ↦ by rw [jetLp_addField]; exact norm_add_le _ _)

/-- The jets of the zero field vanish. -/
private theorem zeroField_jet (n : ℕ) : (zeroField : SmoothL2Field ℝ^3).jetLp n = 0 := by
  apply norm_eq_zero.mp
  simp only [norm_jetLp, zeroField, iteratedFDeriv_zero, eLpNorm_zero, ENNReal.toReal_zero]

/-- The partial sums of a series of smooth L² fields. -/
def partialSum (A : ℕ → SmoothL2Field ℝ^3) : ℕ → SmoothL2Field ℝ^3
  | 0 => zeroField
  | n + 1 => addField (partialSum A n) (A n)

/-- The partial sum evaluates to the finite sum. -/
theorem partialSum_field (A : ℕ → SmoothL2Field ℝ^3) (n : ℕ) (x : ℝ^3) :
    (partialSum A n).field x=∑ i ∈ range n, (A i).field x := by
  induction n with
  | zero => simp only [partialSum, zeroField, sum_range_zero]; rfl
  | succ n ih => simp only [partialSum, addField_field, ih, sum_range_succ]

/-- The L² class of a partial sum is the finite sum of the classes. -/
private theorem partialSum_value (A : ℕ → SmoothL2Field ℝ^3) (n : ℕ) :
    (partialSum A n).toLp=∑ i ∈ range n, (A i).toLp := by
  induction n with
  | zero => simp only [partialSum, toLp_zeroField, sum_range_zero]
  | succ n ih => simp only [partialSum, toLp_addField, ih, sum_range_succ]

/-- The tensor norm of a partial sum is at most the sum of the tensor norms. -/
private theorem partialSum_norm (A : ℕ → SmoothL2Field ℝ^3) (n q : ℕ) :
    tensorNorm q (partialSum A n) ≤ ∑ i ∈ range n, tensorNorm q (A i) := by
  induction n with
  | zero =>
      simp only [partialSum, tensorNorm, zeroField_jet, norm_zero, sum_const_zero, sum_range_zero,
      le_refl]
  | succ n ih =>
    exact (tensorNorm_add_le _ _ q).trans
      (by simpa only [sum_range_succ] using add_le_add ih (le_refl (tensorNorm q (A n))))

/-- The order-zero tensor norm is the L² norm. -/
theorem tensorNorm_zero (A : SmoothL2Field ℝ^3) : tensorNorm 0 A = ‖A.toLp‖ := by
  simp only [tensorNorm, Nat.zero_add, sum_range_one, norm_jetLp_zero]

variable (A : ℕ → SmoothL2Field ℝ^3) (hA : ∀ q, Summable (fun n ↦ tensorNorm q (A n)))

include hA

/-- The partial sums are bounded by the full series of tensor norms. -/
private theorem partialSum_uniform_bound (n q : ℕ) :
    tensorNorm q (partialSum A n) ≤ ∑' i, tensorNorm q (A i) :=
  (partialSum_norm A n q).trans
    (Summable.sum_le_tsum (range n) (fun i _ ↦ tensorNorm_nonneg q (A i)) (hA q))

/-- The L² classes of the partial sums form a Cauchy sequence. -/
private theorem partialSum_value_cauchy : CauchySeq (fun n ↦ (partialSum A n).toLp) := by
  have hs : Summable (fun n ↦ ‖(A n).toLp‖) := by simpa only [tensorNorm_zero] using hA 0
  simpa only [partialSum_value] using hs.of_norm.hasSum.tendsto_sum_nat.cauchySeq

/-- The partial sums, as constant paths, form a Cauchy sequence. -/
private theorem partialSum_path_cauchy :
    CauchySeq (fun n ↦ fieldPath (fun _ : Icc (0 : ℝ) 0 ↦ partialSum A n)
      (fun _ ↦ continuous_const)) := by
  let C : EulerMeanSolenoidal.L2 →L[ℝ] C(Icc (0 : ℝ) 0, EulerMeanSolenoidal.L2) :=
    ContinuousLinearMap.const ℝ _
  have hc : CauchySeq (fun n ↦ C ((partialSum A n).toLp)) := by
    simpa only [CauchySeq, Filter.map_map, Function.comp_def] using
      (partialSum_value_cauchy A hA).map C.uniformContinuous
  exact hc

/-- The limit data for the sequence of partial sums. -/
def limitData : SmoothLimitData (fun (n : ℕ) (_ : Icc (0 : ℝ) 0) ↦ partialSum A n)
    (fun _ _ ↦ continuous_const) :=
  smoothLimitData (by norm_num) _ _
    (fun q ↦ ⟨∑' i, tensorNorm q (A i), fun n _ ↦ partialSum_uniform_bound A hA n q⟩)
    (partialSum_path_cauchy A hA)

/-- The sum of the series, as a smooth L² field. -/
@[expose] def sumField : SmoothL2Field ℝ^3 := (limitData A hA).field ⟨0, le_rfl, le_rfl⟩

/-- The jets of the partial sums converge to the jets of the sum. -/
private theorem sumField_jet_tendsto (q : ℕ) :
    Tendsto (fun n ↦ (partialSum A n).jetLp q) atTop (𝓝 ((sumField A hA).jetLp q)) :=
  (limitData A hA).jet_convergence q ⟨0, le_rfl, le_rfl⟩

/-- The partial sums converge to the sum in every `H^q` jet norm. -/
private theorem sumField_Hm_tendsto (q : ℕ) :
    Tendsto (fun n ↦ ∑ j ∈ range (q + 1),
      ‖(partialSum A n).jetLp j - (sumField A hA).jetLp j‖) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range (q + 1)) (fun j _ ↦
    ((sumField_jet_tendsto A hA j).sub
      (tendsto_const_nhds (x := (sumField A hA).jetLp j))).norm)
  simpa only [sub_self, norm_zero, sum_const_zero] using h

/-- The derivative sums of the differences converge to zero. -/
theorem sumField_derivativeSum_tendsto (q : ℕ) :
    Tendsto (fun n ↦ derivativeSum q ((partialSum A n).field - (sumField A hA).field))
      atTop (𝓝 0) := by
  have he (n : ℕ) : derivativeSum q ((partialSum A n).field - (sumField A hA).field) =
      ∑ j ∈ range (q + 1), ‖(partialSum A n).jetLp j - (sumField A hA).jetLp j‖ := by
    change derivativeSum q (subField (partialSum A n) (sumField A hA)).field= _
    rw [← tensorNorm_eq_derivativeSum]
    simp only [tensorNorm, jetLp_subField]
  simpa only [he] using sumField_Hm_tendsto A hA q

/-- The partial sums converge to the sum in every Sobolev space. -/
private theorem sumField_sobolev_tendsto (q : ℕ) :
    Tendsto (fun n ↦ ordinarySobolev q (partialSum A n).toLp (partialSum A n).translation_contDiff)
      atTop (𝓝 (ordinarySobolev q (sumField A hA).toLp (sumField A hA).translation_contDiff)) := by
  let t : Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
  have h := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto _).comp
    ((limitData A hA).sobolev_convergence q)
  have he := (limitData A hA).tower.smoothField_realization q t
  simp only [ContinuousMap.evalCLM_apply, Function.comp_def] at h
  rw [← he] at h
  exact h

/-- The partial sums converge pointwise to the sum. -/
private theorem sumField_pointwise_tendsto (x : ℝ^3) :
    Tendsto (fun n ↦ (partialSum A n).field x) atTop (𝓝 ((sumField A hA).field x)) := by
  have h := ((observation 3 (le_refl 3) (x, 0)).continuous.tendsto _).comp
    (sumField_sobolev_tendsto A hA 3)
  simpa only [Function.comp_def, observation_apply] using h

/-- A common closed support contains the support of the sum. -/
theorem sumField_support (S : Set ℝ^3) (hS : IsClosed S)
    (hs : ∀ n, tsupport (A n).field ⊆ S) : tsupport (sumField A hA).field ⊆ S := by
  apply closure_minimal ?_ hS
  intro x hx
  by_contra hn
  have hzero (n : ℕ) : (partialSum A n).field x = 0 := by
    rw [partialSum_field]
    exact sum_eq_zero (fun i _ ↦ image_eq_zero_of_notMem_tsupport (fun hi ↦ hn (hs i hi)))
  have ht := sumField_pointwise_tendsto A hA x
  simp only [hzero] at ht
  have he : (sumField A hA).field x = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact hx he

end Euler.SmoothL2Series
