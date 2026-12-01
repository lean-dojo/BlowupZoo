/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.Iteration.Derivative.Evolution
public import PDE.Fluid.DeGregorio.Iteration.Derivative.FirstOrder
public import DeGregorio.Dynamics.LocalTrajectory.Derivative

/-!
# Identification of the higher-regularity spatial derivative

The H² derivative evolution and the derivative of the Picard solution
satisfy the same characteristic equation. Uniqueness in H¹ identifies them,
so higher regularity belongs to the original trajectory.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis PDE.Analysis.Evolution
open scoped Topology Sobolev
open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

private theorem intervalIntegrable_firstDerivativeSource_along_flow
    {T : ℝ} {hT : 0 ≤ T} {X : ℝ → ℝ → ℝ}
    (hX : Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦ X p.1 p.2))
    {W : Icc (0 : ℝ) T → W^{2,2}(ℝ^1)} (hW : StronglyMeasurable W)
    {B : ℝ} (hB : 0 ≤ B) (hWnorm : ∀ t, ‖W t‖ ≤ B)
    {q : Icc (0 : ℝ) T → W^{1,2}(ℝ^1)} (hq : StronglyMeasurable q)
    (hqbound : ∃ D ≥ 0, ∀ t, ‖q t‖ ≤ D) (a : ℝ) (t : Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s ↦
      realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2)
        (W (projIcc 0 T hT s))) (X a s) *
      realLineRepresentative (realHilbertH1 (q (projIcc 0 T hT s))) (X a s))
      volume 0 t := by
  choose S hSrep hSnorm using fun t ↦ exists_h1_firstDerivativeSource (W t) (q t)
  have hSm : StronglyMeasurable S :=
    stronglyMeasurable_h1_firstDerivativeSource hW hq hSrep
  obtain ⟨D, hD, hqnorm⟩ := hqbound
  have hbound (s : Icc (0 : ℝ) T) : ‖S s‖ ≤ 12 * B * D := by
    apply (hSnorm s).trans
    gcongr
    · exact hWnorm s
    · exact hqnorm s
  have hi := intervalIntegrable_h1_along_flow (hT := hT) hX hSm hbound a t
  apply hi.congr
  intro s _
  dsimp only
  rw [hSrep]

/-- Two bounded measurable families `q` and `r` in `W^{1,2}` that solve the same integral equation
along the characteristics `X` are equal at every time. The equation has the same initial value `q₀`
and the same coefficient `W` for both, where `W` is a measurable family in `W^{2,2}` with
`‖W t‖ ≤ B`. The proof subtracts the two equations: the difference solves the equation with zero
initial value, and PDEAtlas's lemma `eq_zero_of_h1_firstDerivative_integral` for `HkCharacteristics`
shows that it vanishes. -/
private theorem eq_of_h1_firstDerivative_integral
    {A : Set (ℝ^1)} {B : NNReal} {T : ℝ} {hT : 0 ≤ T}
    {f : C(Icc (0 : ℝ) T, supportedHkBaseBall 1 2 univ A B)}
    {c X Y : ℝ → ℝ → ℝ} (hchar : HkCharacteristics hT f c X Y)
    {W : Icc (0 : ℝ) T → W^{2,2}(ℝ^1)} (hW : StronglyMeasurable W)
    (hWnorm : ∀ t, ‖W t‖ ≤ B)
    {q r : Icc (0 : ℝ) T → W^{1,2}(ℝ^1)}
    (hq : StronglyMeasurable q) (hr : StronglyMeasurable r)
    (hqbound : ∃ D ≥ 0, ∀ t, ‖q t‖ ≤ D)
    (hrbound : ∃ D ≥ 0, ∀ t, ‖r t‖ ≤ D) {q₀ : ℝ → ℝ}
    (heq : ∀ a (t : Icc (0 : ℝ) T),
      realLineRepresentative (q t) (X a t) = q₀ a +
        ∫ s in 0..(t : ℝ),
          realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2)
            (W (projIcc 0 T hT s))) (X a s) *
          realLineRepresentative (realHilbertH1 (q (projIcc 0 T hT s))) (X a s))
    (her : ∀ a (t : Icc (0 : ℝ) T),
      realLineRepresentative (r t) (X a t) = q₀ a +
        ∫ s in 0..(t : ℝ),
          realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2)
            (W (projIcc 0 T hT s))) (X a s) *
          realLineRepresentative (realHilbertH1 (r (projIcc 0 T hT s))) (X a s)) :
    ∀ t, q t = r t := by
  have hbound : ∃ D ≥ 0, ∀ t, ‖q t - r t‖ ≤ D := by
    obtain ⟨D, hD, hqD⟩ := hqbound
    obtain ⟨E, hE, hrE⟩ := hrbound
    exact ⟨D + E, add_nonneg hD hE, fun t ↦
      (norm_sub_le _ _).trans (add_le_add (hqD t) (hrE t))⟩
  have hz := hchar.eq_zero_of_h1_firstDerivative_integral hW hWnorm
    (hq.sub hr) hbound (fun a t ↦ ?_)
  · exact fun t ↦ sub_eq_zero.mp (hz t)
  simp only [Pi.sub_apply]
  rw [realLineRepresentative_sub, Pi.sub_apply, heq, her, add_sub_add_left_eq_sub]
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_firstDerivativeSource_along_flow hchar.flow_continuous
      hW B.coe_nonneg hWnorm hq hqbound a t)
    (intervalIntegrable_firstDerivativeSource_along_flow hchar.flow_continuous
      hW B.coe_nonneg hWnorm hr hrbound a t)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [realHilbertH1_sub, realLineRepresentative_sub, Pi.sub_apply]
  ring

/-- An H² initial first derivative propagates along the fixed-point
trajectory on its entire closed local interval. The conclusion identifies the
constructed H² graphs pointwise with the derivative of the existing solution. -/
theorem IsHkFrozenOutput.exists_h2_spatialDerivative
    {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
    {f : C(Icc (0 : ℝ) T, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
    {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w X Y : ℝ → ℝ → ℝ}
    (h : IsHkFrozenOutput hT f f W₀ w₀ c w) (hpos : 0 < T)
    (hchar : HkCharacteristics hT f c X Y) (Q₀ : W^{2,2}(ℝ^1))
    (hQ₀ : realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2) Q₀) = deriv w₀) :
    ∃ q : Icc (0 : ℝ) T → W^{2,2}(ℝ^1),
      StronglyMeasurable q ∧ (∃ C ≥ 0, ∀ t, ‖q t‖ ≤ C) ∧
      ∀ t, realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2) (q t)) =
        deriv (fun x ↦ w x t) := by
  obtain ⟨W, hW, hWnorm, hWbase, hWrep⟩ := h.exists_measurable_h2_graph
  obtain ⟨q, hq, hqbound, hqeq⟩ := h.exists_h2_firstDerivative_evolution hchar Q₀
  let D (t : Icc (0 : ℝ) T) : W^{1,2}(ℝ^1) := ∂[0] (W t)
  let L (t : Icc (0 : ℝ) T) := lowerOrderCLM (by decide : 1 ≤ 2) (q t)
  have hD : StronglyMeasurable D :=
    (partialDerivCLM 0).continuous.comp_stronglyMeasurable hW
  have hL : StronglyMeasurable L :=
    (lowerOrderCLM (by decide : 1 ≤ 2)).continuous.comp_stronglyMeasurable hq
  have hDbound : ∃ C ≥ 0, ∀ t, ‖D t‖ ≤ C :=
    ⟨B, B.coe_nonneg, fun t ↦ (norm_partialDeriv_le 0 (W t)).trans (hWnorm t)⟩
  have hLbound : ∃ C ≥ 0, ∀ t, ‖L t‖ ≤ C := by
    obtain ⟨C, hC, hqC⟩ := hqbound
    exact ⟨C, hC, fun t ↦ (norm_lowerOrderCLM_apply_le _ _).trans (hqC t)⟩
  have hDrep (t : Icc (0 : ℝ) T) :
      realLineRepresentative (D t) = deriv (fun x ↦ w x t) := by
    rw [← hWrep t]
    exact (deriv_realLineRepresentative_lowerOrder (W t)).symm
  have hcd (t : Icc (0 : ℝ) T) (x : ℝ) :
      deriv (fun y ↦ c y t) x = realLineRepresentative (realHilbertH1 (D t)) x := by
    apply HasDerivAt.deriv
    apply hasDerivAt_hilbert_coefficient_of_h2 (W t) (c := fun y ↦ c y t)
      (h.coefficient_continuous.comp (continuous_id.prodMk continuous_const))
    rw [hWbase]
    simpa only [projIcc_of_mem hT t.property] using h.hilbert_pair t
  have hDL : ∀ t, D t = L t := by
    apply eq_of_h1_firstDerivative_integral hchar hW hWnorm hD hL hDbound hLbound
      (q₀ := deriv w₀)
    · intro a t
      rw [hDrep, h.spatial_deriv_characteristic_eq_integral hpos
        hchar.toHkForwardCharacteristics a t.property]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) T := (uIcc_subset_Icc ⟨le_rfl, hT⟩ t.property) hs
      simp only [projIcc_of_mem hT hsI, hWrep, hcd ⟨s, hsI⟩]
    · intro a t
      change realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2) (q t)) (X a t) = _
      rw [hqeq, hQ₀]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) T := (uIcc_subset_Icc ⟨le_rfl, hT⟩ t.property) hs
      simp only [L, projIcc_of_mem hT hsI, hWrep]
  exact ⟨q, hq, hqbound, fun t ↦ by rw [← hDrep t, hDL t]⟩

/-- Smooth compact data supply the H² initial derivative. The characteristics
and the propagated derivative graphs are both constructed from the Picard solution. -/
theorem IsHkFrozenOutput.exists_h2_spatialDerivative_of_contDiff
    {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
    {f : C(Icc (0 : ℝ) T, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
    {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}
    (h : IsHkFrozenOutput hT f f W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀) :
    ∃ q : Icc (0 : ℝ) T → W^{2,2}(ℝ^1),
      StronglyMeasurable q ∧ (∃ C ≥ 0, ∀ t, ‖q t‖ ≤ C) ∧
      ∀ t, realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2) (q t)) =
        deriv (fun x ↦ w x t) := by
  have hd₀ : ContDiff ℝ (⊤ : ℕ∞) (deriv w₀) :=
    (show ContDiff ℝ ((⊤ : ℕ∞) + 1) w₀ by simpa using hw₀).deriv'
  obtain ⟨_, g, _, hg⟩ := exists_supportedHkBaseBall_real_of_contDiff
    (k := 2) hd₀ hc₀.deriv MeasurableSet.univ (subset_univ _)
  obtain ⟨Q₀, _, hQbase⟩ := g.property.1
  have hQ₀ : realLineRepresentative (lowerOrderCLM (by decide : 1 ≤ 2) Q₀) = deriv w₀ := by
    apply (Continuous.ae_eq_iff_eq volume (continuous_realLineRepresentative _)
      hd₀.continuous).mp
    apply (realLineRepresentative_lowerOrder_ae Q₀).symm.trans
    rw [hQbase]
    exact hg
  obtain ⟨X, Y, hX₀, hX', hXc, hYc, hYX, hXY, hYLip, _⟩ :=
    exists_hkCurve_hilbert_eulerian_coordinates hT f
  have hchar : HkCharacteristics hT f c X Y :=
    ⟨⟨h.coefficient_continuous, h.hilbert_pair, h.velocity_derivative,
      h.coefficient_bound, hX₀, hX', hXc⟩, hYc, hYX, hXY, hYLip⟩
  exact h.exists_h2_spatialDerivative hpos hchar Q₀ hQ₀

/-- The original local trajectory from smooth compact data has C² spatial
vorticity slices, including the initial and terminal time. -/
theorem IsHkFrozenOutput.contDiff_two_vorticity_on_Icc
    {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
    {f : C(Icc (0 : ℝ) T, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
    {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}
    (h : IsHkFrozenOutput hT f f W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun x ↦ w x t) := by
  obtain ⟨q, _, _, hqrep⟩ := h.exists_h2_spatialDerivative_of_contDiff hpos hw₀ hc₀
  have hd : ContDiff ℝ 1 (deriv (fun x ↦ w x t)) := by
    rw [← hqrep ⟨t, ht⟩]
    exact (contDiff_and_bounds_of_h2_representative (q ⟨t, ht⟩)
      (continuous_realLineRepresentative _) (realLineRepresentative_lowerOrder_ae _)).1
  exact contDiff_succ_iff_deriv.mpr
    ⟨(h.contDiff_vorticity_on_Icc ht).differentiable one_ne_zero, by simp, hd⟩

end DeGregorio.Iteration
