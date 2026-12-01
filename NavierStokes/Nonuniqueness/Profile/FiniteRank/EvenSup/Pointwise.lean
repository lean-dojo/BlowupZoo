/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Defs
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.SupNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields
import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant

/-!
# The pointwise form of the frozen even fields from the combined fields

Off the symmetry axis the combinations `∑ⱼ Zⱼₖ ⟪φⱼ(x), u⟫` of the frozen even fields are
`-(4π)^(-1/2)` times the frame combinations of the physical tables `cos β · Uᵢ` of the combined
fields, so a bound `m` of the sum of their squares bounds the pointwise form by `m / (4π)`
(`pointwise_frozenEvenFields_le`). By continuity the bound extends to the axis.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open Finset Set PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
  NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.EvenMass
open scoped RealInnerProductSpace

/-- The supremum combination matrix is the transpose of the stored even mass-map matrix. -/
theorem supZ_val (j k : Fin 19) : supZ k j = evenMapZ j k := by
  simp only [supZ, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt k.isLt]

/-- **The pointwise form of the frozen even fields.** -/
theorem pointwise_frozenEvenFields_le {m : ℝ}
    (hS : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi, ∑ k ∈ range 19, ∑ i : Fin 3,
      (Real.cos β * ((combinedEvenField k).velocityTrig i).eval β θ) ^ 2 ≤ m)
    {x : ℝ^3} (u : ℝ^3) :
    ∑ k, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 * ⟪(frozenEvenFields j).cartesianVelocity x, u⟫) ^ 2 ≤
      (√(m / (4 * Real.pi))) ^ 2 * ‖u‖ ^ 2 := by
  -- Off the axis the bound comes from the tables; on the axis it follows by continuity.
  have off : ∀ x : ℝ^3, x ∉ symmetryAxis →
      ∑ k, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 * ⟪(frozenEvenFields j).cartesianVelocity x, u⟫) ^ 2 ≤
        (√(m / (4 * Real.pi))) ^ 2 * ‖u‖ ^ 2 := by
    intro x hx
    set β := Real.arctan (‖x‖ / 22)
    set θ := polarAngle x
    set φ := azimuthalAngle x
    set ũ : Fin 3 → ℝ := fun i ↦ ⟪frame θ φ i, u⟫
    have hβ : β ∈ Ioo 0 (Real.pi / 2) :=
      ⟨Real.arctan_pos.mpr (div_pos (norm_pos_iff.mpr (ne_zero_of_notMem_symmetryAxis hx))
        (by norm_num)), Real.arctan_lt_pi_div_two _⟩
    have hθ : θ ∈ Ioo 0 Real.pi := polarAngle_mem_Ioo hx
    set G : ℕ → Fin 3 → ℝ := fun k i ↦ Real.cos β * ((combinedEvenField k).velocityTrig i).eval β θ
    have hcomb : ∀ k : Fin 19, ∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 *
        ⟪(frozenEvenFields j).cartesianVelocity x, u⟫ =
          -eigenvectorNormalization * ∑ i, ũ i * G k i := by
      intro k
      have hst : ∀ j, (storedEvenField j).scale = 22 := storedEvenField_scale
      simp only [cartesianVelocity_frozenEvenFields, Pi.smul_apply, real_inner_smul_left]
      simp only [G, combinedEvenField, DecayingCoefficients.eval_velocityTrig_combine,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [inner_eq_sum_frame θ φ, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have h := (storedEvenField j).inner_frame_cartesianVelocity (by rw [hst]; norm_num) hx i
      rw [hst] at h
      rw [h, supZ_val]
      ring
    have hν : eigenvectorNormalization ^ 2 = (4 * Real.pi)⁻¹ := by
      rw [eigenvectorNormalization, inv_pow, Real.sq_sqrt (by positivity)]
    have hu : ∑ i, ũ i ^ 2 = ‖u‖ ^ 2 := by
      rw [← norm_sq_frameVector θ φ ũ, frameVector_inner_frame]
    have hcs : ∀ k : Fin 19, (∑ i, ũ i * G k i) ^ 2 ≤ (∑ i, ũ i ^ 2) * ∑ i, G k i ^ 2 :=
      fun k ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hm0 : 0 ≤ m := (sum_nonneg fun k _ ↦ sum_nonneg fun i _ ↦ sq_nonneg _).trans (hS β hβ θ hθ)
    rw [Real.sq_sqrt (by positivity)]
    calc ∑ k, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 *
          ⟪(frozenEvenFields j).cartesianVelocity x, u⟫) ^ 2
        = (4 * Real.pi)⁻¹ * ∑ k : Fin 19, (∑ i, ũ i * G k i) ^ 2 := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [hcomb k, mul_pow, neg_sq, hν]
      _ ≤ (4 * Real.pi)⁻¹ * ∑ k : Fin 19, (∑ i, ũ i ^ 2) * ∑ i, G k i ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ hcs k) (by positivity)
      _ = (4 * Real.pi)⁻¹ * (‖u‖ ^ 2 * ∑ k ∈ range 19, ∑ i, G k i ^ 2) := by
          rw [← Finset.mul_sum, hu, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ i, G k i ^ 2) 19]
      _ ≤ (4 * Real.pi)⁻¹ * (‖u‖ ^ 2 * m) := by
          gcongr
          exact hS β hβ θ hθ
      _ = m / (4 * Real.pi) * ‖u‖ ^ 2 := by ring
  by_cases hx : x ∈ symmetryAxis
  swap
  · exact off x hx
  obtain ⟨hx0, -⟩ := (mem_symmetryAxis_iff x).1 hx
  have hV : ∀ j, Continuous (frozenEvenFields j).cartesianVelocity :=
    fun j ↦ (frozenEvenFields j).continuous_cartesianVelocity
  have hcont : Continuous fun y : ℝ^3 ↦ ∑ k : Fin 19, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 *
      ⟪(frozenEvenFields j).cartesianVelocity y, u⟫) ^ 2 :=
    continuous_finsetSum _ fun k _ ↦ (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((hV j).inner continuous_const)).pow 2
  set v : ℝ^3 := EuclideanSpace.single 0 1
  have hlim : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (nhdsWithin 0 {0}ᶜ) (nhds x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  -- The limit is taken for an arbitrary continuous function: with the fields in place,
  -- `filter_upwards` makes the kernel evaluate them, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have key : ∀ g : ℝ^3 → ℝ, Continuous g → (∀ y : ℝ^3, y ∉ symmetryAxis →
      g y ≤ (√(m / (4 * Real.pi))) ^ 2 * ‖u‖ ^ 2) → g x ≤ (√(m / (4 * Real.pi))) ^ 2 * ‖u‖ ^ 2 := by
    intro g hg hoff
    refine le_of_tendsto ((hg.tendsto x).comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine hoff _ fun h ↦ ht ?_
    have h0 := ((mem_symmetryAxis_iff _).1 h).1
    simpa [v, hx0] using h0
  exact key _ hcont off

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
