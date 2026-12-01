/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.FiniteEnergy
import NavierStokes.R3.Integration.Compact.TimeIntegral
import NavierStokes.R3.Comparison.Cutoffs

/-!
# Constants supplied by the compactly supported comparison solution

These bounds follow from joint smoothness and one fixed compact spatial support of the
comparison solution.

## Main results

* `exists_gradient_bound`: a uniform bound on the first spatial derivative.
* `uniformFiniteEnergy_of_compact_slab`: compact support gives uniform finite energy.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NavierStokesR3.CompactComparisonBounds

open ProblemStatement Comparison
open NavierStokes.ProblemStatement (spatialDerivative)

/-- The shared compact support contains the support of every spatial slice. -/
private theorem hasCompactSupport_slice {T : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasCompactSupport (fun x : ℝ^3 ↦ u (t, x)) :=
  hK.of_isClosed_subset isClosed_closure (hsupp t ht)

/-- The candidate's first spatial derivative is bounded on all of space and
uniformly over the closed comparison interval. -/
theorem exists_gradient_bound {T : ℝ} (hT : 0 < T) {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) {K : Set ℝ^3} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      ‖spatialDerivative u t x‖ ≤ G := by
  obtain ⟨G, hG, hbound⟩ := NavierStokes.PeriodicUniqueness.exists_gradient_bound hT hu hK
  refine ⟨G, hG.le, ?_⟩
  intro t ht x
  by_cases hx : x ∈ K
  · exact hbound t ht x hx
  · have hzero : spatialDerivative u t x = 0 :=
      fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h ↦ hx (hsupp t ht h))
    rw [hzero, norm_zero]
    exact hG.le

/-- One finite `L³` bound works at every time in the comparison interval. -/
theorem exists_lpNorm_three_bound {T : ℝ} {u : VelocityField}
    (hu : ContinuousOn u (slab 0 T)) {K : Set ℝ^3} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (fun x : ℝ^3 ↦ u (t, x)) 3 volume ∧
        comparisonLpNorm 3 (fun x ↦ u (t, x)) ≤ U := by
  have hcont : ContinuousOn (fun t ↦ ∫ x : ℝ^3, ‖u (t, x)‖ ^ 3) (Icc (0 : ℝ) T) := by
    apply CompactTimeIntegral.continuousOn_integral
      (F := fun z : SpaceTime ↦ ‖u z‖ ^ 3) hK (hu.norm.pow 3)
    intro t ht x hx
    have hzero : u (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y : ℝ^3 ↦ u (t, y))
        (fun h ↦ hx (hsupp t ht h))
    simp only [hzero, norm_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨(max C 0) ^ (3 : ℝ)⁻¹, by positivity, fun t ht ↦ ?_⟩
  have hLp : MemLp (fun x : ℝ^3 ↦ u (t, x)) 3 volume :=
    (Core.ParameterIntegral.continuous_slice hu ht).memLp_of_hasCompactSupport
      (hasCompactSupport_slice hK hsupp ht)
  have hnorm : comparisonLpNorm 3 (fun x ↦ u (t, x)) =
      (∫ x : ℝ^3, ‖u (t, x)‖ ^ 3) ^ (3 : ℝ)⁻¹ := by
    rw [comparisonLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hLp.aestronglyMeasurable]
    norm_num
  refine ⟨hLp, hnorm ▸ ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg (fun x ↦ by positivity)) _ (by positivity)
  exact (le_abs_self _).trans ((hC t ht).trans (le_max_left _ _))

/-- Sufficiently large cutoffs have exactly zero derivative in the direction
of the compactly supported candidate, at every spatial point. -/
theorem exists_radius_weight_derivative_zero {T : ℝ} {u : VelocityField}
    {K : Set ℝ^3} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      fderiv ℝ (ComparisonCutoffs.weight R) x (u (t, x)) = 0 := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max 1 (C + 1), le_max_left _ _, ?_⟩
  intro R hR t ht x
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  by_cases hx : x ∈ K
  · have hxR : ‖x‖ < R :=
      lt_of_le_of_lt (hC x hx) ((lt_add_one C).trans_le ((le_max_right _ _).trans hR))
    have heq : ComparisonCutoffs.weight R =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxR] with y hy
      exact ComparisonCutoffs.weight_eq_one hRpos hy.le
    rw [heq.fderiv_eq, fderiv_const_apply]
    rfl
  · have hzero : u (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y : ℝ^3 ↦ u (t, y))
        (fun h ↦ hx (hsupp t ht h))
    rw [hzero, map_zero]

/-- On a compact time interval, smoothness and one fixed compact spatial
support already imply the target's uniform finite-energy condition. -/
theorem uniformFiniteEnergy_of_compact_slab {T : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) {K : Set ℝ^3} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K) :
    UniformFiniteEnergy (Icc (0 : ℝ) T) u := by
  have hcont : ContinuousOn (fun t ↦ ∫ x : ℝ^3, ‖u (t, x)‖ ^ 2)
      (Icc (0 : ℝ) T) := by
    apply CompactTimeIntegral.continuousOn_integral
      (F := fun z : SpaceTime ↦ ‖u z‖ ^ 2) hK (hu.continuousOn.norm.pow 2)
    intro t ht x hx
    have hzero : u (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y : ℝ^3 ↦ u (t, y))
        (fun h ↦ hx (hsupp t ht h))
    simp only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨(1 / 2 : ℝ) * max C 0, by positivity, ?_⟩
  intro t ht
  have hLp : MemLp (fun x : ℝ^3 ↦ u (t, x)) 2 volume :=
    (Core.ParameterIntegral.continuous_slice hu.continuousOn ht).memLp_of_hasCompactSupport
      (hasCompactSupport_slice hK hsupp ht)
  refine ⟨(memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp, ?_⟩
  have hbound : (∫ x : ℝ^3, ‖u (t, x)‖ ^ 2) ≤ max C 0 :=
    (le_abs_self _).trans ((hC t ht).trans (le_max_left _ _))
  exact mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)

end NavierStokesR3.CompactComparisonBounds
