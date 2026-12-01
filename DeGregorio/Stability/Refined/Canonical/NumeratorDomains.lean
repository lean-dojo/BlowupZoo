/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.VelocityMoments.Normalization
public import DeGregorio.Stability.Refined.Canonical.Measurability
public import DeGregorio.Stability.Refined.Canonical.NumeratorBounds

/-!
# The six refined boundary vectors belong to L²

The proved reserve floors cancel the normalization kernels. Its completed
Hilbert square controls the first remainder, and the endpoint factorizations
control the other two. No vector-domain hypothesis is required for the fixed
canonical profile.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, the six vectors `η₁, ..., η₆` of (8.23), which are the
  numerators divided by `(S₃ φ)^{1/2}`.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set MeasureTheory Filter
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ
local notation "n₀" => Refined.numerators 10 A₀ refinedCoefficientRightDeriv
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The logarithmic normalization kernel belongs to reciprocal-reserve `L²`. -/
private theorem memLp_gc_div_sqrt_boundaryWeight :
    MemLp (fun x ↦ VelocityMoments.gc 10 x / √(W₀ x)) 2 ν :=
  VelocityMoments.memLp_gc_div_sqrt_of_endpoint_floor (by norm_num)
    (by norm_num : (0 : ℝ) < 3 / 1400) measurable_boundaryWeight.aestronglyMeasurable
    (fun _ hx ↦ boundaryWeight_endpoint_floor hx)

/-- The origin normalization kernel belongs to reciprocal-reserve `L²`. -/
private theorem memLp_g0_div_sqrt_boundaryWeight :
    MemLp (fun x ↦ VelocityMoments.g0 x / √(W₀ x)) 2 ν :=
  VelocityMoments.memLp_g0_div_sqrt_of_origin_floor (by norm_num : (0 : ℝ) < 1 / 7)
    measurable_boundaryWeight.aestronglyMeasurable
    (fun _ hx ↦ boundaryWeight_origin_floor hx)

/-- The endpoint normalization kernel belongs to reciprocal-reserve `L²`. -/
private theorem memLp_gL_div_sqrt_boundaryWeight :
    MemLp (fun x ↦ VelocityMoments.gL 10 x / √(W₀ x)) 2 ν :=
  VelocityMoments.memLp_gL_div_sqrt_of_endpoint_floor (by norm_num)
    (by norm_num : (0 : ℝ) < 3 / 1400) measurable_boundaryWeight.aestronglyMeasurable
    (fun _ hx ↦ boundaryWeight_endpoint_floor hx)

private theorem memLp_coord_div_sqrt :
    MemLp (fun x ↦ x / √(W₀ x)) 2 ν := by
  apply memLp_div_sqrt_of_sq_le_mul measurable_id.aestronglyMeasurable
    measurable_boundaryWeight.aestronglyMeasurable ae_boundaryWeight_pos (C := 3500000)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hfloor := boundaryWeight_constant_floor hx
  have hx2 : x ^ 2 ≤ 100 := by nlinarith [hx.1, hx.2]
  change x ^ 2 ≤ 3500000 * W₀ x
  linarith

private theorem memLp_hilbertRemainder_div_sqrt :
    MemLp (fun x ↦ Refined.hilbertRemainder A₀ x / √(W₀ x)) 2 ν := by
  apply memLp_div_sqrt_of_sq_le_mul measurable_hilbertRemainder.aestronglyMeasurable
    measurable_boundaryWeight.aestronglyMeasurable ae_boundaryWeight_pos (C := 14 / 625)
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
    hilbertRemainder_sq_le_boundaryWeight hx

/-- The completed-square identity gives the first refined remainder domain. -/
private theorem memLp_r1_div_sqrt_boundaryWeight :
    MemLp (fun x ↦ Refined.r1 10 A₀ x / √(W₀ x)) 2 ν := by
  have h := ((memLp_hilbertRemainder_div_sqrt.add
    (memLp_g0_div_sqrt_boundaryWeight.const_mul (-Real.pi / 50))).sub
    (memLp_coord_div_sqrt.const_mul (13 / 10000))).add
    (memLp_gc_div_sqrt_boundaryWeight.const_mul (49 * Real.pi / 4400))
  apply h.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 := hx.1.ne'
  have hpi := Real.pi_ne_zero
  change Refined.hilbertRemainder A₀ x / √(W₀ x) +
      (-Real.pi / 50) * (VelocityMoments.g0 x / √(W₀ x)) -
      (13 / 10000) * (x / √(W₀ x)) +
      (49 * Real.pi / 4400) * (VelocityMoments.gc 10 x / √(W₀ x)) =
    Refined.r1 10 A₀ x / √(W₀ x)
  unfold Refined.hilbertRemainder Refined.r1 VelocityMoments.g0
  cas using hx0 hpi

/-- The left derivative remainder is in reciprocal-reserve `L²`. -/
private theorem memLp_r2_div_sqrt_boundaryWeight :
    MemLp (fun x ↦ Refined.r2 refinedCoefficientRightDeriv x / √(W₀ x)) 2 ν := by
  apply memLp_div_sqrt_of_sq_le_mul
    (measurable_numerators (1, true)).aestronglyMeasurable
    measurable_boundaryWeight.aestronglyMeasurable ae_boundaryWeight_pos (C := 10 ^ 24)
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ r2_sq_le_boundaryWeight hx

/-- The right derivative remainder is in reciprocal-reserve `L²`. -/
private theorem memLp_r3_div_sqrt_boundaryWeight :
    MemLp (fun x ↦ Refined.r3 10 refinedCoefficientRightDeriv x / √(W₀ x)) 2 ν := by
  apply memLp_div_sqrt_of_sq_le_mul
    (measurable_numerators (2, true)).aestronglyMeasurable
    measurable_boundaryWeight.aestronglyMeasurable ae_boundaryWeight_pos (C := 1000000)
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ r3_sq_le_boundaryWeight hx

/-- All six normalized numerators satisfy the fixed refined vector-domain field. -/
theorem memLp_numerators_div_sqrt_boundaryWeight (i : Fin 3 × Bool) :
    MemLp (fun x ↦ n₀ i x / √(W₀ x)) 2 ν := by
  obtain ⟨i, b⟩ := i
  fin_cases i <;> cases b
  · exact memLp_gc_div_sqrt_boundaryWeight
  · exact memLp_r1_div_sqrt_boundaryWeight
  · apply (memLp_gc_div_sqrt_boundaryWeight.add
      memLp_g0_div_sqrt_boundaryWeight).ae_eq
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply, Refined.numerators]
      rw [add_div]
  · exact memLp_r2_div_sqrt_boundaryWeight
  · apply (memLp_gc_div_sqrt_boundaryWeight.add
      memLp_gL_div_sqrt_boundaryWeight).ae_eq
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply, Refined.numerators]
      rw [add_div]
  · exact memLp_r3_div_sqrt_boundaryWeight

end DeGregorio.Stability.Refined.Canonical
