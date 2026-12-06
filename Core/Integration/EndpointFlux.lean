/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Analysis.Evolution.Time.WeakDerivative.IntegralIdentity
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Endpoint flux from a square-integrable weak derivative

A continuous representative with an `L²` weak derivative satisfies the interval
Cauchy–Schwarz bound. Its squared increment divided by the endpoint distance
therefore vanishes. Pointwise differentiability of the representative is unnecessary.

## Main results

* `HasWeakTimeDerivativeOn.sub_sq_div_le_integral_right`: the endpoint increment bound.
* `HasWeakTimeDerivativeOn.tendsto_sub_sq_div_right`: vanishing simple-pole flux.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PDE.Analysis.Evolution.HasWeakTimeDerivativeOn

/-- A squared difference divided by the distance to the right endpoint is
bounded by the weak derivative energy on the remaining interval. -/
theorem sub_sq_div_le_integral_right
    {f f' : ℝ → ℝ} {a b x : ℝ}
    (hweak : HasWeakTimeDerivativeOn (Ioo a b) f f')
    (hc : ContinuousOn f (Icc a b))
    (hmem : MemLp f' 2 (volume.restrict (Ioo a b)))
    (hx : x ∈ Ioo a b) :
    (f x - f b) ^ 2 / (b - x) ≤ ∫ y in Ioo x b, f' y ^ 2 := by
  have hs : Ioo x b ⊆ Ioo a b := Ioo_subset_Ioo hx.1.le le_rfl
  have hq : MemLp f' 2 (volume.restrict (Ioo x b)) :=
    hmem.mono_measure (Measure.restrict_mono hs le_rfl)
  have hone : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo x b)) :=
    memLp_const 1
  have hFTC := hweak.integral_eq_sub_of_continuousOn (hx.1.trans hx.2) hc
    (hmem.integrable (by norm_num)) ⟨hx.1.le, hx.2.le⟩ ⟨hx.1.le.trans hx.2.le, le_rfl⟩
  rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo] at hFTC
  have hlength : (∫ _ in Ioo x b, (1 : ℝ) ^ 2) = b - x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2.le]
    simp
  have hcs := (abs_integral_le_integral_abs
    (f := fun y ↦ f' y * 1) (μ := volume.restrict (Ioo x b))).trans
    (integral_abs_mul_le_sqrt_integral_sq hq hone)
  simp only [mul_one, hFTC, hlength] at hcs
  have hsq := (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hcs
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hx.2.le), sub_sq_comm] at hsq
  exact (div_le_iff₀ (sub_pos.mpr hx.2)).mpr hsq

/-- Finite derivative energy makes the simple-pole endpoint flux vanish.
Only a weak derivative in the open interval is required. -/
theorem tendsto_sub_sq_div_right
    {f f' : ℝ → ℝ} {a b : ℝ}
    (hweak : HasWeakTimeDerivativeOn (Ioo a b) f f') (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hmem : MemLp f' 2 (volume.restrict (Ioo a b))) :
    Tendsto (fun x ↦ (f x - f b) ^ 2 / (b - x)) (𝓝[<] b) (𝓝 0) := by
  have hsq : IntegrableOn (fun y ↦ f' y ^ 2) (Ioo a b) :=
    MemLp.integrable_sq hmem
  have hint : IntegrableOn (fun y ↦ f' y ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioo).mpr hsq
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hint
  have ht := hcont b right_mem_uIcc
  have hleft : Icc a b ∈ 𝓝[<] b := by
    exact mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self
  have hmass : Tendsto (fun x ↦ ∫ y in Ioo x b, f' y ^ 2) (𝓝[<] b) (𝓝 0) := by
    have h := ht.tendsto.mono_left (nhdsWithin_le_of_mem
      (by simpa only [uIcc_of_le hab.le] using hleft))
    simp only [intervalIntegral.integral_same] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
  apply squeeze_zero' _ _ hmass
  · filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2.le)
  · filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact hweak.sub_sq_div_le_integral_right hc hmem hx

end PDE.Analysis.Evolution.HasWeakTimeDerivativeOn
