/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Time.Continuity
public import PDE.Hyperbolic.Transport.EndpointBounds

/-!
# Weighted second-time production of the constructed trajectory

On every compact interval of positive times, continuity bounds the
coefficients. The origin remainders and endpoint normalization then give the
same quadratic-linear envelope for both terms of the differentiated transport
equation. This constructs its weighted L² majorant.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles

local notation "f" => interpolatedProfile exactSlopes
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The second time production has the canonical endpoint orders on
every compact subinterval of positive local times. -/
private theorem LocalInitialization.exists_time_production_bound
    {ε : ℝ} (p : LocalInitialization ε) {a b : ℝ}
    (ha : 0 < a) (hb : b < p.duration) :
    ∃ K ≥ 0, ∀ τ ∈ Icc a b, ∀ x ∈ Icc (0 : ℝ) 10,
      ‖timeTransportProduction 1 p.fields p.rate p.rate x τ‖ ≤
        K * x ^ 2 * (10 - x) := by
  have htime (τ : ℝ) (hτ : τ ∈ Icc a b) : τ ∈ Ioo 0 p.duration :=
    ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
  let inc : ℝ × Icc a b → ℝ × Ioo (0 : ℝ) p.duration :=
    fun z ↦ (z.1, ⟨z.2, htime z.2 z.2.property⟩)
  have hi : Continuous inc :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let incClosed : ℝ × Icc a b → ℝ × Icc (0 : ℝ) p.duration :=
    fun z ↦ (z.1, ⟨z.2, Ioo_subset_Icc_self (htime z.2 z.2.property)⟩)
  have hic : Continuous incClosed :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hr : Continuous (fun z : ℝ × Icc a b ↦ p.rate z.2) :=
    (continuousOn_iff_continuous_domRestrict.mp p.trajectory.continuous_rate).comp hic.snd
  have hrd : Continuous (fun z : ℝ × Icc a b ↦ deriv p.rate z.2) :=
    p.continuous_deriv_rate.comp hi.snd
  have hc := ((((p.continuous_spatial_deriv.comp hic).norm.add
    ((hr.add (p.continuous_velocity_deriv.comp hic)).norm)).add
      ((p.continuous_spatial_deriv_time_vorticity.comp hi).norm)).add
        ((hrd.add (p.continuous_spatial_deriv_time_velocity.comp hi)).norm)).add
          (p.continuous_velocity_second_deriv.comp hic).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 10 ×ˢ univ) hc.continuousOn
  obtain ⟨C, hC, hremG⟩ := p.origin_deriv_bound
  obtain ⟨Q, hremQ⟩ := p.exists_spatial_deriv_time_origin_bound
  obtain ⟨V, hV, hremV⟩ := p.exists_time_velocity_origin_bound
  let M : ℝ := C + Q + V + |B|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCM : C ≤ M := by dsimp [M]; linarith [Q.coe_nonneg, abs_nonneg B]
  have hQM : (Q : ℝ) ≤ M := by dsimp [M]; linarith [Q.coe_nonneg, abs_nonneg B]
  have hVM : V ≤ M := by dsimp [M]; linarith [Q.coe_nonneg, abs_nonneg B]
  have hcoeff (τ : ℝ) (hτ : τ ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 10) :
      ‖deriv (fun y ↦ p.fields.vorticity y τ) x‖ ≤ M ∧
      ‖p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x‖ ≤ M ∧
      ‖deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x‖ ≤ M ∧
      ‖deriv p.rate τ + deriv (fun y ↦ deriv (p.fields.velocity y) τ) x‖ ≤ M ∧
      ‖deriv (deriv (fun y ↦ p.fields.velocity y τ)) x‖ ≤ M := by
    have hh := hB (x, (⟨τ, hτ⟩ : Icc a b)) ⟨hx, mem_univ _⟩
    change ‖‖deriv (fun y ↦ p.fields.vorticity y τ) x‖ +
      ‖p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x‖ +
      ‖deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x‖ +
      ‖deriv p.rate τ + deriv (fun y ↦ deriv (p.fields.velocity y) τ) x‖ +
      ‖deriv (deriv (fun y ↦ p.fields.velocity y τ)) x‖‖ ≤ B at hh
    have hh' := (le_abs_self _).trans (hh.trans (le_abs_self B))
    have hn₁ := norm_nonneg (deriv (fun y ↦ p.fields.vorticity y τ) x)
    have hn₂ := norm_nonneg (p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x)
    have hn₃ := norm_nonneg (deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x)
    have hn₄ := norm_nonneg
      (deriv p.rate τ + deriv (fun y ↦ deriv (p.fields.velocity y) τ) x)
    have hn₅ := norm_nonneg (deriv (deriv (fun y ↦ p.fields.velocity y τ)) x)
    simp only [Real.norm_eq_abs] at hh' hn₁ hn₂ hn₃ hn₄ hn₅ ⊢
    dsimp [M]
    exact ⟨by linarith [Q.coe_nonneg], by linarith [Q.coe_nonneg],
      by linarith [Q.coe_nonneg], by linarith [Q.coe_nonneg], by linarith [Q.coe_nonneg]⟩
  refine ⟨8 * M ^ 2, by positivity, fun τ hτ x hx ↦ ?_⟩
  have ht := htime τ hτ
  have htClosed := Ioo_subset_Icc_self ht
  have hfirst :
      ‖(deriv p.rate τ + deriv (fun y ↦ deriv (p.fields.velocity y) τ) x) *
        p.fields.vorticity x τ -
        (deriv p.rate τ * x + deriv (p.fields.velocity x) τ) *
          deriv (fun y ↦ p.fields.vorticity y τ) x‖ ≤
        (4 * M ^ 2) * x ^ 2 * (10 - x) := by
    apply PDE.Hyperbolic.Transport.norm_equal_rate_transport_le_endpoint_envelope
      (a := deriv f 0) (by norm_num) hM
      (p.trajectory.spatial_vorticity τ htClosed) (p.contDiff_one_time_velocity ht)
      (p.trajectory.odd τ htClosed).1.map_zero
    · rw [(p.hasDerivAt_time_velocity ht 0).deriv, hilbertPVVelocity_zero]
    · exact p.eq_zero_of_ten_le htClosed le_rfl
    · rw [(p.hasDerivAt_rate ht).deriv]
      ring
    · intro y hy
      have hh := hremG τ htClosed y
      rw [abs_of_nonneg hy.1] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hCM hy.1)
    · intro y hy
      exact (hremV τ ht y hy).trans (mul_le_mul_of_nonneg_right hVM hy.1)
    · intro y hy
      exact ⟨(hcoeff τ hτ y hy).1, (hcoeff τ hτ y hy).2.2.2.1⟩
    · exact hx
  have hsecond :
      ‖(p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x) *
        deriv (p.fields.vorticity x) τ -
        (p.rate τ * x + p.fields.velocity x τ) *
          deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x‖ ≤
        (4 * M ^ 2) * x ^ 2 * (10 - x) := by
    apply PDE.Hyperbolic.Transport.norm_equal_rate_transport_le_endpoint_envelope
      (a := 0) (by norm_num) hM
      (p.contDiff_one_time_vorticity ht) ((p.spatial_velocity τ htClosed).of_le (by norm_num))
      (p.odd_time_vorticity ht).map_zero (p.trajectory.origin τ htClosed)
      (p.time_vorticity_eq_zero_of_ten_le ht le_rfl)
    · rw [p.trajectory.endpoint τ htClosed]
      ring
    · intro y hy
      simpa only [sub_zero, abs_of_nonneg hy.1] using
        (hremQ τ ht y).trans (mul_le_mul_of_nonneg_right hQM (abs_nonneg y))
    · intro y hy
      have hh := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (p.spatial_velocity τ htClosed).differentiable_deriv_two z)
        (fun z hz ↦ (hcoeff τ hτ z ⟨And.left hz, (And.right hz).trans hy.2⟩).2.2.2.2)
        (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1)
      simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hy.1] using hh
    · intro y hy
      exact ⟨(hcoeff τ hτ y hy).2.2.1, (hcoeff τ hτ y hy).2.1⟩
    · exact hx
  calc
    _ = ‖((deriv p.rate τ + deriv (fun y ↦ deriv (p.fields.velocity y) τ) x) *
          p.fields.vorticity x τ -
          (deriv p.rate τ * x + deriv (p.fields.velocity x) τ) *
            deriv (fun y ↦ p.fields.vorticity y τ) x) +
        ((p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x) *
          deriv (p.fields.vorticity x) τ -
          (p.rate τ * x + p.fields.velocity x τ) *
            deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x)‖ := by
      congr 1
      simp only [timeTransportProduction, linearizedTransport, timeDifferentiatedFields, one_mul]
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hfirst hsecond) |>.trans_eq (by ring)

/-- The weighted second time production has a common L² majorant on each
compact positive-time interval. -/
theorem LocalInitialization.exists_time_production_majorant
    {ε : ℝ} (p : LocalInitialization ε) {a b : ℝ}
    (ha : 0 < a) (hb : b < p.duration) :
    ∃ A : ℝ → ℝ, MemLp A 2 ν ∧ ∀ x ∈ Ioo (0 : ℝ) 10, ∀ τ ∈ Icc a b,
      |timeTransportProduction 1 p.fields p.rate p.rate x τ * √(φ x)| ≤ A x := by
  obtain ⟨K, _, hK⟩ := p.exists_time_production_bound ha hb
  refine ⟨fun x ↦ K * (x ^ 2 * (10 - x) * √(φ x)),
    memLp_endpoint_envelope_energyWeight.const_mul K, fun x hx τ hτ ↦ ?_⟩
  have hh := mul_le_mul_of_nonneg_right
    (hK τ hτ x (Ioo_subset_Icc_self hx)) (Real.sqrt_nonneg (φ x))
  simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (φ x)), Real.norm_eq_abs,
    mul_assoc] using hh

end DeGregorio.Dynamics
