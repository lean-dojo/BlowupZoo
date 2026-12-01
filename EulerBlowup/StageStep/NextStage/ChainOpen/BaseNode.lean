/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.TowerEstimates.Conclusion.Propagators
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.ChainClosed
import CAS.CEGA

/-!
# The base node and the planar carried facts near `ts`

We bound the velocity of the base node through the phase offset of the centre
(`Lnode0_vel_pointwise`, `base_nodeline_offset_le`). Strict bounds and signs of continuous data at
`ts` persist on squares and triangles up to times near `ts` (`chainR_open_aux_sqOpen`,
`chainR_open_aux_triOpen`). From the Theorem R inputs, every layer keeps its frequency window and
frames near `ts` (`chainR_open_aux_layer`), and the planar carried conditions
`BoussinesqBlowup.Tower.StageCarried` hold near `ts` (`chainR_open_aux_planar`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Velocity of the base node: when the base phase plus the normal offset of the base node is at
most half of `N 1 ^ (-4 + 4 betaL 1) gaugeL Cout 1`, the node velocity is at most `|Om0 u|` times
that scale. -/
theorem Lnode0_vel_pointwise {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Cn Cout : ℝ → ℝ) (b : RingBaseParams g) (T' : TowerData g κc Pr) (k : ℕ) (t₁ : ℝ)
    (hB : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k t₁)
    (ρ : ℝ) (hf1 : ∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) (u : ℝ) (hu : u ∈ Icc 0 t₁)
    (D : ℝ) (hxc : ‖T'.xc u‖ ≤ D) (hnode0 : ‖T'.nodeRel 0 u‖ ≤ 2 * D)
    (hcore : 3 * D ≤ ρ * b.ell0 ∧ 2 * D ≤ g.R₀ / 2)
    (hphase : |inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel 0 u) + T'.basePhaseOff u| ≤
      T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cout 1 / 2) :
    ‖T'.vNode 0 u‖ ≤ |T'.pl.Om0 u| * (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cout 1) := by
  have hr := g.r₀_pos
  have hR := g.R₀_le
  have hR0 := g.R₀_pos
  have hℓ := b.ell0_pos
  obtain ⟨y, hy⟩ : ∃ y : R2, y = T'.node 0 u := ⟨_, rfl⟩
  have hrel : T'.nodeRel 0 u = y - T'.xc u := by rw [hy]; rfl
  have hyn : ‖y‖ ≤ 3 * D := by
    have h1 : y = T'.xc u + T'.nodeRel 0 u := by rw [hrel]; abel
    rw [h1]
    exact (norm_add_le _ _).trans (by linarith)
  have hyR : ‖y‖ ≤ g.R₀ / 2 := by
    have htIn : T'.pl.tIn 0 = 0 := by change T'.pl.t (0 - 1) = 0; exact hB.t_zero
    have h := hreg.nodesOK 0 (Nat.zero_le _) u ⟨by rw [htIn]; exact hu.1, hu.2⟩
    rwa [← hy] at h
  have hl := hB.layer0 u hu.1
  dsimp only at hl
  obtain ⟨-, hvel, -⟩ := hl
  have hv : T'.vNode 0 u = vOfPsi g (fun z ↦ T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (z - T'.xc u) + T'.basePhaseOff u)) *
      Pr.f (b.ell0⁻¹ • z)) y := by
    change T'.pl.uL 0 u (T'.nodeRel 0 u) = _
    rw [hrel]
    exact hvel y
  have hFd : Differentiable ℝ (fun z : R2 ↦ Pr.f (b.ell0⁻¹ • z)) :=
    (Pr.hf.smooth.smooth.differentiable (by simp)).comp
      ((differentiable_id (𝕜 := ℝ) (E := R2)).const_smul b.ell0⁻¹)
  have hF1 : Pr.f (b.ell0⁻¹ • y) = 1 := by
    refine hf1 _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ]
    rw [inv_mul_le_iff₀ hℓ]
    linarith [hcore.1]
  have hgrad : perpGrad (fun z : R2 ↦ Pr.f (b.ell0⁻¹ • z)) y = 0 := by
    have hmax : IsLocalMax (fun z : R2 ↦ Pr.f (b.ell0⁻¹ • z)) y :=
      Filter.Eventually.of_forall fun z ↦ by
        change Pr.f (b.ell0⁻¹ • z) ≤ Pr.f (b.ell0⁻¹ • y); rw [hF1]; exact (Pr.hf.range _).2
    have hfd : fderiv ℝ (fun z : R2 ↦ Pr.f (b.ell0⁻¹ • z)) y = 0 := hmax.fderiv_eq_zero
    unfold perpGrad pd
    rw [hfd]
    simp
  have hξ : ‖T'.pl.xiN 0 u‖ = 1 := by
    have e1 : T'.pl.xiN 0 u = Layer.frameE2 (T'.pl.ψ u) := by rfl
    rw [e1]
    have hsq : ‖Layer.frameE2 (T'.pl.ψ u)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [Layer.frameE2, e, Real.sin_sq_add_cos_sq]
    have h0 : 0 ≤ ‖Layer.frameE2 (T'.pl.ψ u)‖ := norm_nonneg _
    nlinarith
  have hrad : g.r₀ / 2 ≤ g.rad y := by
    change g.r₀ / 2 ≤ Ring3D.rr g.r₀ y
    unfold Ring3D.rr
    have h1 : |y 1| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 1
      rwa [Real.norm_eq_abs] at this
    have := (abs_le.mp (h1.trans hyR)).1
    linarith
  have hrad0 : 0 < g.rad y := lt_of_lt_of_le (by linarith) hrad
  have hradinv : |g.rad y|⁻¹ ≤ 2 / g.r₀ := by
    rw [abs_of_pos hrad0, inv_eq_one_div, div_le_div_iff₀ hrad0 hr]
    linarith
  obtain ⟨-, hbd⟩ :=
    row11_Lnode0_ring_aux_vOfPsi g (T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀) T'.pl.base.N0
    (T'.basePhaseOff u) (T'.pl.xiN 0 u) (T'.xc u) (fun z : R2 ↦ Pr.f (b.ell0⁻¹ • z)) hFd y
  rw [hv]
  refine hbd.trans ?_
  rw [hgrad, norm_zero, mul_zero, add_zero, hF1, abs_one, mul_one, hξ, mul_one, ← hrel]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel 0 u) + T'.basePhaseOff u :=
    ⟨_, rfl⟩
  rw [← hX] at hphase ⊢
  have hsin : |Real.sin (T'.pl.base.N0 * X)| ≤ |T'.pl.base.N0| * |X| := by
    rw [← abs_mul]; exact Real.abs_sin_le_abs
  have hAN : |T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀| * |T'.pl.base.N0| * (|T'.pl.base.N0| * |X|) =
      |T'.pl.Om0 u| * g.r₀ * |X| ∨ T'.pl.base.N0 = 0 := by
    by_cases hN : T'.pl.base.N0 = 0
    · exact Or.inr hN
    · left
      rw [abs_mul, abs_div, abs_of_pos hr, abs_pow]
      field_simp
  have hX0 : 0 ≤ |X| := abs_nonneg _
  rcases hAN with hAN | hN0
  · calc |g.rad y|⁻¹ * (|T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀| * |T'.pl.base.N0| *
        |Real.sin (T'.pl.base.N0 * X)|)
        ≤ (2 / g.r₀) * (|T'.pl.Om0 u / T'.pl.base.N0 ^ 2 * g.r₀| * |T'.pl.base.N0| *
          (|T'.pl.base.N0| * |X|)) :=
          mul_le_mul hradinv (mul_le_mul_of_nonneg_left hsin (by positivity)) (by positivity)
            (by positivity)
      _ = (2 / g.r₀) * (|T'.pl.Om0 u| * g.r₀ * |X|) := by rw [hAN]
      _ = 2 * |T'.pl.Om0 u| * |X| := by field_simp
      _ ≤ 2 * |T'.pl.Om0 u| * (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cout 1 / 2) := by
        gcongr
      _ = |T'.pl.Om0 u| * (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cout 1) := by ring
  · rw [hN0]
    simp only [abs_zero, mul_zero, zero_mul]
    have hrhs : 0 ≤ T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cout 1 := by linarith
    positivity

/-- The base node stays near its line: with total steering `∫ |ψ'| ≤ Θ` and the centre in the core,
`|⟨xiN 0, nodeRel 0⟩ + basePhaseOff| ≤ 8 (1 + N0 + 1/r₀) Θ dTot 0 u²`. -/
theorem base_nodeline_offset_le {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hB : T'.BaseOKRing Cn b) (u : ℝ) (hu : u ∈ Icc 0 t₁)
    (Θ : ℝ) (hΘ : 0 ≤ Θ) (hTV : ∫ v in (0 : ℝ)..u, |deriv T'.pl.ψ v| ≤ Θ)
    (hcoreu : ∀ v ∈ Icc 0 u, 2 * T'.dTot 0 v ≤ g.R₀ / 2) :
    |inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel 0 u) + T'.basePhaseOff u| ≤
      8 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * Θ * T'.dTot 0 u ^ 2 := by
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hRle := g.R₀_le
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hηcut, hvst⟩ : T'.SteerAlongRun η t₁ := hst
  have hsmooth : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht0 : T'.pl.t 0 = 0 := hB.t_zero
  have htIn0 : T'.pl.tIn 0 = 0 := by change T'.pl.t (0 - 1) = 0; simpa using ht0
  have hxc0 : T'.xc 0 = 0 := hB.xc_zero
  have hn0 : T'.nodeRel 0 0 = 0 := by unfold TowerData.nodeRel; rw [hB.node_zero, hxc0, sub_zero]
  set V : ℝ → R2 := fun t' ↦ ∑ m ∈ Finset.range (k + 2), if T'.pl.tIn m ≤
      t' then T'.cwt m t' • T'.pl.uL m t' 0 else 0
  have hxc' : ∀ v ∈ Icc 0 t₁, HasDerivWithinAt T'.xc (V v) (Icc 0 t₁) v := hNK.centre
  have hxcDot : ∀ v ∈ Icc 0 t₁, T'.xcDot v = V v := by
    intro v hv
    change derivWithin T'.xc (Ici 0) v = V v
    rcases hv.2.lt_or_eq with hlt | heq
    · have hmem : Icc 0 t₁ ∈ 𝓝[Ici 0] v := by
        rw [← Ici_inter_Iic]; exact inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))
      have h1 : HasDerivWithinAt T'.xc (V v) (Ici 0) v := (hxc' v hv).mono_of_mem_nhdsWithin hmem
      exact h1.derivWithin (uniqueDiffOn_Ici 0 v hv.1)
    · rw [heq]; exact hNK.centre_at.derivWithin (uniqueDiffOn_Ici 0 t₁ (heq ▸ hv.1))
  have hnode' : ∀ v ∈ Icc 0 t₁,
      HasDerivWithinAt (T'.node 0) (T'.Vlt 0 v (T'.nodeRel 0 v)) (Icc 0 t₁) v := by
    intro v hv
    have h := hNK.nodes 0 (Nat.zero_le _) v (by rw [htIn0]; exact hv) hv.1
    rwa [htIn0] at h
  have hn' : ∀ v ∈ Icc 0 t₁, HasDerivWithinAt (T'.nodeRel 0) (T'.Vlt 0 v (T'.nodeRel 0 v) - V v)
      (Icc 0 t₁) v :=
    fun v hv ↦ (hnode' v hv).sub (hxc' v hv)
  have hncont : ContinuousOn (T'.nodeRel 0) (Icc 0 t₁) := fun v hv ↦ (hn' v hv).continuousWithinAt
  have hVlt : ∀ v x, T'.Vlt 0 v x = T'.vSt v (T'.xc v + x) := by
    intro v x; unfold TowerData.Vlt TowerData.vStS; simp
  have hspeed_cont : ContinuousOn (fun v ↦ ‖T'.xcDot v‖) (Icc 0 t₁) := hNK.centre_cont.norm
  have hDint : ∀ a' b', a' ∈ Icc 0 t₁ → b' ∈ Icc 0 t₁ →
      IntervalIntegrable (fun v ↦ ‖T'.xcDot v‖) volume a' b' := by
    intro a' b' ha hb
    exact (hspeed_cont.mono (by
      rcases le_total a' b' with h | h
      · rw [uIcc_of_le h]; exact Icc_subset_Icc ha.1 hb.2
      · rw [uIcc_of_ge h]; exact Icc_subset_Icc hb.1 ha.2)).intervalIntegrable
  have hDmono : ∀ v w, 0 ≤ v → v ≤ w → w ≤ t₁ → T'.dTot 0 v ≤ T'.dTot 0 w := by
    intro v w hv hvw hw
    unfold TowerData.dTot
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hDint 0 v ⟨le_rfl, hv.trans (hvw.trans hw)⟩ ⟨hv, hvw.trans hw⟩)
      (hDint v w ⟨hv, hvw.trans hw⟩ ⟨hv.trans hvw, hw⟩)]
    have : 0 ≤ ∫ x in v..w, ‖T'.xcDot x‖ :=
      intervalIntegral.integral_nonneg hvw (fun x _ ↦ norm_nonneg _)
    linarith
  have hDnn : ∀ v, 0 ≤ v → v ≤ t₁ → 0 ≤ T'.dTot 0 v := fun v hv _ ↦ by
    unfold TowerData.dTot; exact intervalIntegral.integral_nonneg hv (fun x _ ↦ norm_nonneg _)
  have hxcD : ∀ v ∈ Icc 0 t₁, ‖T'.xc v‖ ≤ T'.dTot 0 v := by
    intro v hv
    have hderiv : ∀ x ∈ Ioo 0 v, HasDerivAt T'.xc (T'.xcDot x) x := by
      intro x hx
      have hxI : x ∈ Icc 0 t₁ := ⟨hx.1.le, hx.2.le.trans hv.2⟩
      have h := hxc' x hxI
      rw [← hxcDot x hxI] at h
      exact h.hasDerivAt (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 hv.2))
    have hcont : ContinuousOn T'.xc (Icc 0 v) := fun x hx ↦
      ((hxc' x ⟨hx.1, hx.2.trans hv.2⟩).continuousWithinAt).mono (Icc_subset_Icc_right hv.2)
    have hint : IntervalIntegrable T'.xcDot volume 0 v :=
      (hNK.centre_cont.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc hv.1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1 hcont hderiv hint
    rw [hxc0, sub_zero] at hFTC
    rw [← hFTC]; unfold TowerData.dTot
    exact intervalIntegral.norm_integral_le_integral_norm hv.1
  have hform : ∀ v ∈ Icc 0 t₁, ‖T'.xc v‖ ≤ g.r₀ / 2 → ‖T'.nodeRel 0 v‖ ≤ g.R₀ / 2 →
      T'.Vlt 0 v (T'.nodeRel 0 v) =
        (deriv T'.pl.ψ v * (g.rc T'.xc v / (g.rc T'.xc v + (T'.nodeRel 0 v) 1))) •
          perp (T'.nodeRel 0 v) := by
    intro v hv hxc hn
    rw [hVlt, (hvst v hv).1,
        (ReducedSystem.vSt_eq_rotation_near_node g η hηcut T'.xc T'.pl.ψ v hxc).1 _ hn,
        base_nodeline_offset_le_aux_rotJ]
  set n : ℝ → R2 := fun v ↦ T'.nodeRel 0 v with hn_def
  have huI : Icc 0 u ⊆ Icc 0 t₁ := Icc_subset_Icc_right hu.2
  have hmemIci : ∀ x ∈ Ico 0 u, Icc 0 u ∈ 𝓝[Ici x] x := fun x hx ↦
    inter_mem (s := Ici 0) (mem_of_superset self_mem_nhdsWithin (fun y hy ↦ hx.1.trans hy))
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx.2))
  have hDder : ∀ x ∈ Ico 0 u, HasDerivWithinAt (fun v ↦ T'.dTot 0 v) (‖T'.xcDot x‖) (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 u := ⟨hx.1, hx.2.le⟩
    have : Fact (x ∈ Icc 0 u) := ⟨hxI⟩
    have hc : ContinuousWithinAt (fun v ↦ ‖T'.xcDot v‖) (Icc 0 u) x :=
      (hspeed_cont.mono huI).continuousWithinAt hxI
    have hm : StronglyMeasurableAtFilter (fun v ↦ ‖T'.xcDot v‖) (𝓝[Icc 0 u] x) volume :=
      (hspeed_cont.mono huI).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have h : HasDerivWithinAt (fun v ↦ ∫ w in (0 : ℝ)..v, ‖T'.xcDot w‖)
        (‖T'.xcDot x‖) (Icc 0 u) x :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hDint 0 x ⟨le_rfl, hu.1.trans hu.2⟩ (huI hxI)) hm hc
    exact h.mono_of_mem_nhdsWithin (hmemIci x hx)
  have hDc : ContinuousOn (fun v ↦ T'.dTot 0 v) (Icc 0 u) := by
    have := intervalIntegral.continuousOn_primitive_interval'
        (hDint 0 u ⟨le_rfl, hu.1.trans hu.2⟩ hu) left_mem_uIcc
    rw [uIcc_of_le hu.1] at this; exact this
  have hnD : ∀ v ∈ Icc 0 u, ‖n v‖ ≤ T'.dTot 0 v := by
    have hnIci : ∀ x ∈ Ico 0 u, HasDerivWithinAt n (T'.Vlt 0 x (n x) - V x) (Ici x) x := fun x hx ↦
      ((hn' x (huI ⟨hx.1, hx.2.le⟩)).mono huI).mono_of_mem_nhdsWithin (hmemIci x hx)
    have hε : ∀ ε : ℝ, 0 < ε → ε * (1 + u) ≤ g.R₀ / 4 → ∀ v ∈ Icc 0 u, ‖n v‖ ≤
        T'.dTot 0 v + ε * (1 + v) := by
      intro ε hε hεu
      have hBder : ∀ x ∈ Ico 0 u,
          HasDerivWithinAt (fun v ↦ T'.dTot 0 v + ε * (1 + v)) (‖T'.xcDot x‖ + ε) (Ici x) x := by
        intro x hx
        have h2 : HasDerivWithinAt (fun v ↦ ε * (1 + v)) ε (Ici x) x := by cas
        exact (hDder x hx).add h2
      have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun v ↦ inner ℝ (n v) (n v))
        (f' := fun v ↦ inner ℝ (n v) (T'.Vlt 0 v (n v) - V v) +
          inner ℝ (T'.Vlt 0 v (n v) - V v) (n v))
        (a := 0) (b := u) (B := fun v ↦ (T'.dTot 0 v + ε * (1 + v)) * (T'.dTot 0 v + ε * (1 + v)))
        (B' := fun v ↦ (‖T'.xcDot v‖ + ε) * (T'.dTot 0 v + ε * (1 + v)) +
          (T'.dTot 0 v + ε * (1 + v)) * (‖T'.xcDot v‖ + ε))
        ((hncont.mono huI).inner (hncont.mono huI))
        (fun x hx ↦ (hnIci x hx).inner ℝ (hnIci x hx))
        (by simp only [hn_def, hn0, inner_self_eq_norm_sq_to_K, norm_zero, ringHom_apply, ne_eq,
             OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, TowerData.dTot,
             intervalIntegral.integral_same, add_zero, mul_one, zero_add]; positivity)
        ((hDc.add (by fun_prop : ContinuousOn (fun v : ℝ ↦ ε * (1 + v)) (Icc 0 u))).mul
          (hDc.add (by fun_prop : ContinuousOn (fun v : ℝ ↦ ε * (1 + v)) (Icc 0 u))))
        (fun x hx ↦ (hBder x hx).mul (hBder x hx))
        (fun x hx heq ↦ by
          have hxI : x ∈ Icc 0 t₁ := huI ⟨hx.1, hx.2.le⟩
          have hDx : 0 ≤ T'.dTot 0 x := hDnn x hx.1 hxI.2
          set m := T'.dTot 0 x + ε * (1 + x) with hm
          have hmpos : 0 < m := by
            have h0 : 0 < ε * (1 + x) := by nlinarith [hx.1]
            linarith
          have h1 : ‖n x‖ ^ 2 = m ^ 2 := by rw [← real_inner_self_eq_norm_sq]; simpa [sq] using heq
          have hnx : ‖n x‖ = m := (pow_left_inj₀ (norm_nonneg _) hmpos.le two_ne_zero).mp h1
          have hDR : T'.dTot 0 x ≤ g.R₀ / 4 := by have := hcoreu x ⟨hx.1, hx.2.le⟩; linarith
          have hεx : ε * (1 + x) ≤ g.R₀ / 4 := by nlinarith [hx.2.le, hx.1]
          have hxc : ‖T'.xc x‖ ≤ g.r₀ / 2 := (hxcD x hxI).trans (by linarith)
          have hf := hform x hxI hxc (by rw [hnx, hm]; linarith)
          change inner ℝ (n x) (T'.Vlt 0 x (n x) - V x) + inner ℝ (T'.Vlt 0 x (n x) - V x) (n x) <
            (‖T'.xcDot x‖ + ε) * m + m * (‖T'.xcDot x‖ + ε)
          rw [real_inner_comm (n x) (T'.Vlt 0 x (n x) - V x), hf, inner_sub_right,
              real_inner_smul_right,
            Tower.frame2D_facts_aux_inner_self_perp, mul_zero, zero_sub, ← hxcDot x hxI]
          have h1 : |inner ℝ (n x) (T'.xcDot x)| ≤ ‖n x‖ * ‖T'.xcDot x‖ :=
            abs_real_inner_le_norm _ _
          have h2 := neg_abs_le (inner ℝ (n x) (T'.xcDot x))
          rw [hnx] at h1
          nlinarith [norm_nonneg (T'.xcDot x)])
      intro v hv
      have h := key hv
      have hmv : 0 ≤ T'.dTot 0 v + ε * (1 + v) := by
        have := hDnn v hv.1 (hv.2.trans hu.2)
        nlinarith [hv.1]
      have h1 : ‖n v‖ ^ 2 ≤ (T'.dTot 0 v + ε * (1 + v)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]; simpa [sq] using h
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hmv two_ne_zero).mp h1
    intro v hv
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := min (g.R₀ / (4 * (1 + u))) (δ / (1 + v))
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1v : 0 < 1 + v := by linarith [hv.1]
    have hεpos : 0 < ε := lt_min (div_pos hR0 (by linarith)) (div_pos hδ h1v)
    have hεu : ε * (1 + u) ≤ g.R₀ / 4 := by
      have : ε ≤ g.R₀ / (4 * (1 + u)) := min_le_left _ _
      rw [le_div_iff₀ (by linarith)] at this; linarith
    have hεv : ε * (1 + v) ≤ δ := by
      have : ε ≤ δ / (1 + v) := min_le_right _ _
      rwa [le_div_iff₀ h1v] at this
    linarith [hε ε hεpos hεu v hv]
  rcases hu.1.eq_or_lt with hu0 | hu0
  · have hb0 : T'.basePhaseOff 0 = 0 := by unfold TowerData.basePhaseOff; simp
    rw [← hu0, hb0, add_zero, show T'.nodeRel 0 0 = 0 from hn0, inner_zero_right, abs_zero]
    have := T'.pl.base.N0_pos
    positivity
  have ht₁ : 0 < t₁ := lt_of_lt_of_le hu0 hu.2
  set ψw : ℝ → ℝ := fun v ↦ derivWithin T'.pl.ψ (Icc 0 t₁) v
  have hψw : ∀ v ∈ Icc 0 t₁, HasDerivWithinAt T'.pl.ψ (ψw v) (Icc 0 t₁) v := fun v hv ↦
    ((hsmooth.differentiableOn (by simp)) v hv).hasDerivWithinAt
  have hψw_eq : ∀ v ∈ Ioo 0 t₁, ψw v = deriv T'.pl.ψ v := fun v hv ↦
    (((hsmooth.differentiableOn (by simp)) v ⟨hv.1.le, hv.2.le⟩).differentiableAt
      (Icc_mem_nhds hv.1 hv.2)).derivWithin
      (uniqueDiffOn_Icc ht₁ v ⟨hv.1.le, hv.2.le⟩)
  have hψwc : ContinuousOn ψw (Icc 0 t₁) :=
    hsmooth.continuousOn_derivWithin (uniqueDiffOn_Icc ht₁) (by simp)
  have hξ : ∀ v, T'.pl.xiN 0 v = frameE2 (T'.pl.ψ v) := fun v ↦ by simp [Tower.TowerData.xiN]
  have hξ1 : ∀ v, ‖T'.pl.xiN 0 v‖ = 1 := fun v ↦ by
    rw [hξ]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 t₁) := hsmooth.continuousOn
  have hξc : ContinuousOn (fun v ↦ T'.pl.xiN 0 v) (Icc 0 t₁) := by
    have : (fun v ↦ T'.pl.xiN 0 v) = fun v ↦ frameE2 (T'.pl.ψ v) := funext hξ
    rw [this]; unfold frameE2
    exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
      ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
  have hIc : ContinuousOn (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 t₁) :=
    hξc.inner hNK.centre_cont
  have hmemIci' : ∀ x ∈ Ico 0 u, Icc 0 t₁ ∈ 𝓝[Ici x] x :=
    fun x hx ↦ mem_of_superset (hmemIci x hx) huI
  have hξd : ∀ x ∈ Ico 0 u, HasDerivWithinAt (fun s ↦ T'.pl.xiN 0 s) (ψw x • perp (T'.pl.xiN 0 x))
      (Ici x) x := by
    intro x hx
    have h := (hψw x (huI ⟨hx.1, hx.2.le⟩)).mono_of_mem_nhdsWithin (hmemIci' x hx)
    have hs := (Real.hasDerivAt_sin _).comp_hasDerivWithinAt x h
    have hc := (Real.hasDerivAt_cos _).comp_hasDerivWithinAt x h
    have h' := (hs.neg.smul_const (e 0 : R2)).add (hc.smul_const (e 1 : R2))
    have heq : (fun s ↦ T'.pl.xiN 0 s) = fun s ↦
        -(Real.sin (T'.pl.ψ s)) • (e 0 : R2) + Real.cos (T'.pl.ψ s) • (e 1 : R2) :=
      funext fun s ↦ by rw [hξ]; rfl
    rw [heq]
    refine h'.congr_deriv ?_
    rw [hξ]
    ext i
    fin_cases i <;> simp [perp, e, frameE2] <;> ring
  have hcder : ∀ x ∈ Ico 0 u,
      HasDerivWithinAt (fun w ↦ T'.basePhaseOff w) (inner ℝ (T'.pl.xiN 0 x) (T'.xcDot x))
      (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 u := ⟨hx.1, hx.2.le⟩
    have : Fact (x ∈ Icc 0 u) := ⟨hxI⟩
    have hc : ContinuousWithinAt (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 u) x :=
      (hIc.mono huI).continuousWithinAt hxI
    have hm : StronglyMeasurableAtFilter (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s))
        (𝓝[Icc 0 u] x) volume :=
      (hIc.mono huI).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hint : IntervalIntegrable (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) volume 0 x :=
      (hIc.mono (Icc_subset_Icc_right (hx.2.le.trans hu.2))).intervalIntegrable_of_Icc hx.1
    have h : HasDerivWithinAt (fun w ↦ ∫ s in (0 : ℝ)..w, inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s))
        (inner ℝ (T'.pl.xiN 0 x) (T'.xcDot x)) (Icc 0 u) x :=
          intervalIntegral.integral_hasDerivWithinAt_right hint hm hc
    exact h.mono_of_mem_nhdsWithin (hmemIci x hx)
  set Q : ℝ → ℝ := fun v ↦ inner ℝ (T'.pl.xiN 0 v) (n v) + T'.basePhaseOff v with hQ
  set Q' : ℝ → ℝ := fun v ↦ (ψw v - deriv T'.pl.ψ v * (g.rc T'.xc v / (g.rc T'.xc v + (n v) 1))) *
      inner ℝ (perp (T'.pl.xiN 0 v)) (n v) with hQ'
  have hDu : T'.dTot 0 u ≤ g.R₀ / 4 := by have := hcoreu u ⟨hu.1, le_rfl⟩; linarith
  have hfacts : ∀ v ∈ Ico 0 u, ‖n v‖ ≤ T'.dTot 0 u ∧ ‖T'.xc v‖ ≤ T'.dTot 0 u ∧
      g.r₀ / 2 ≤ g.rc T'.xc v + (n v) 1 := by
    intro v hv
    have hvI : v ∈ Icc 0 t₁ := huI ⟨hv.1, hv.2.le⟩
    have hnv : ‖n v‖ ≤ T'.dTot 0 u := (hnD v ⟨hv.1, hv.2.le⟩).trans (hDmono v u hv.1 hv.2.le hu.2)
    have hxcv : ‖T'.xc v‖ ≤ T'.dTot 0 u := (hxcD v hvI).trans (hDmono v u hv.1 hv.2.le hu.2)
    have h1 := abs_le.mp ((abs_apply_le_norm (T'.xc v) 1).trans hxcv)
    have h2 := abs_le.mp ((abs_apply_le_norm (n v) 1).trans hnv)
    refine ⟨hnv, hxcv, ?_⟩
    change g.r₀ / 2 ≤ g.r₀ + (T'.xc v) 1 + (n v) 1
    linarith
  have hQder : ∀ x ∈ Ico 0 u, HasDerivWithinAt Q (Q' x) (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 t₁ := huI ⟨hx.1, hx.2.le⟩
    obtain ⟨hnx, hxcx, _⟩ := hfacts x hx
    have hraw :=
      ((hξd x hx).inner ℝ (((hn' x hxI).mono huI).mono_of_mem_nhdsWithin (hmemIci x hx))).add
          (hcder x hx)
    refine hraw.congr_deriv ?_
    have hf := hform x hxI (by linarith) (by linarith)
    have e1 : inner ℝ (T'.pl.xiN 0 x) (perp (n x)) = -inner ℝ (perp (T'.pl.xiN 0 x)) (n x) := by
      have := Layer.inner_perp_left (T'.pl.xiN 0 x) (n x); linarith
    simp only [hQ']
    rw [hf, hxcDot x hxI, inner_sub_right, real_inner_smul_right, real_inner_smul_left, e1]
    ring
  set Cst : ℝ := 2 / g.r₀ * T'.dTot 0 u ^ 2 with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  have hQ'le : ∀ x ∈ Ico 0 u, |Q' x| ≤ Cst * |ψw x| := by
    intro x hx
    rcases hx.1.eq_or_lt with hx0 | hx0
    · subst hx0
      have : n 0 = 0 := hn0
      simp only [hQ', this, inner_zero_right, mul_zero, abs_zero]
      positivity
    obtain ⟨hnx, _, hden⟩ := hfacts x hx
    have hxo : x ∈ Ioo 0 t₁ := ⟨hx0, lt_of_lt_of_le hx.2 hu.2⟩
    have hdenpos : 0 < g.rc T'.xc x + (n x) 1 := by linarith
    have hQ'eq : Q' x = ψw x * ((n x) 1 / (g.rc T'.xc x + (n x) 1)) *
        inner ℝ (perp (T'.pl.xiN 0 x)) (n x) := by
      simp only [hQ']; rw [← hψw_eq x hxo]; field_simp; ring
    rw [hQ'eq, abs_mul, abs_mul, abs_div, abs_of_pos hdenpos]
    have hi : |inner ℝ (perp (T'.pl.xiN 0 x)) (n x)| ≤ ‖n x‖ := by
      have := abs_real_inner_le_norm (perp (T'.pl.xiN 0 x)) (n x)
      rwa [Tower.frame2D_facts_aux_norm_perp, hξ1, one_mul] at this
    have hm1 : |(n x) 1| ≤ ‖n x‖ := abs_apply_le_norm (n x) 1
    have hfrac : |(n x) 1| / (g.rc T'.xc x + (n x) 1) ≤ ‖n x‖ / (g.r₀ / 2) :=
      div_le_div₀ (norm_nonneg _) hm1 (by positivity) hden
    calc |ψw x| * (|(n x) 1| / (g.rc T'.xc x + (n x) 1)) * |inner ℝ (perp (T'.pl.xiN 0 x)) (n x)|
        ≤ |ψw x| * (‖n x‖ / (g.r₀ / 2)) * ‖n x‖ := by gcongr
      _ = 2 / g.r₀ * ‖n x‖ ^ 2 * |ψw x| := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ 2 / g.r₀ * T'.dTot 0 u ^ 2 * |ψw x| := by gcongr
  have hψwI : ContinuousOn (fun v ↦ |ψw v|) (Icc 0 u) := (hψwc.mono huI).abs
  have hBint : ∀ x ∈ Icc 0 u, IntervalIntegrable (fun v ↦ |ψw v|) volume 0 x := fun x hx ↦
    (hψwI.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hBder : ∀ x ∈ Ico 0 u,
      HasDerivWithinAt (fun w ↦ Cst * ∫ v in (0 : ℝ)..w, |ψw v|) (Cst * |ψw x|) (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 u := ⟨hx.1, hx.2.le⟩
    have : Fact (x ∈ Icc 0 u) := ⟨hxI⟩
    have hc : ContinuousWithinAt (fun v ↦ |ψw v|) (Icc 0 u) x := hψwI.continuousWithinAt hxI
    have hm : StronglyMeasurableAtFilter (fun v ↦ |ψw v|) (𝓝[Icc 0 u] x) volume :=
      hψwI.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have h : HasDerivWithinAt (fun w ↦ ∫ v in (0 : ℝ)..w, |ψw v|) (|ψw x|) (Icc 0 u) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (hBint x hxI) hm hc
    exact (h.mono_of_mem_nhdsWithin (hmemIci x hx)).const_mul Cst
  have hBc : ContinuousOn (fun w ↦ Cst * ∫ v in (0 : ℝ)..w, |ψw v|) (Icc 0 u) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hBint u ⟨hu.1, le_rfl⟩) left_mem_uIcc
    rw [uIcc_of_le hu.1] at this
    exact continuousOn_const.mul this
  have hcont_c : ContinuousOn (fun w ↦ T'.basePhaseOff w) (Icc 0 u) := by
    have hIint : IntervalIntegrable (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) volume 0 u :=
      (hIc.mono huI).intervalIntegrable_of_Icc hu.1
    have := intervalIntegral.continuousOn_primitive_interval' hIint left_mem_uIcc
    rw [uIcc_of_le hu.1] at this
    exact this
  have hQc : ContinuousOn Q (Icc 0 u) := ((hξc.mono huI).inner (hncont.mono huI)).add hcont_c
  have hQ0 : Q 0 = 0 := by
    have : n 0 = 0 := hn0
    simp [hQ, this, TowerData.basePhaseOff]
  have hup := image_le_of_deriv_right_le_deriv_boundary hQc hQder (by rw [hQ0]; simp) hBc hBder
    (fun x hx ↦ (le_abs_self _).trans (hQ'le x hx))
  have hdn := image_le_of_deriv_right_le_deriv_boundary (f := fun v ↦ -Q v)
      (f' := fun v ↦ -Q' v) hQc.neg
    (fun x hx ↦ (hQder x hx).neg) (by rw [hQ0]; simp) hBc hBder (fun x hx ↦
      (neg_le_abs _).trans (hQ'le x hx))
  have hQu : |Q u| ≤ Cst * ∫ v in (0 : ℝ)..u, |ψw v| :=
    abs_le.mpr ⟨by have := hdn (right_mem_Icc.mpr hu.1); linarith, hup (right_mem_Icc.mpr hu.1)⟩
  have hIeq : ∫ v in (0 : ℝ)..u, |ψw v| = ∫ v in (0 : ℝ)..u, |deriv T'.pl.ψ v| := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ v ∂volume, v ≠ u := by
      have : ({u} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton u)
      filter_upwards [this] with v hv using hv
    filter_upwards [hne] with v hv hvI
    rw [uIoc_of_le hu.1] at hvI
    rw [hψw_eq v ⟨hvI.1, lt_of_lt_of_le (lt_of_le_of_ne hvI.2 hv) hu.2⟩]
  have hN0 := T'.pl.base.N0_pos
  have hC : 2 / g.r₀ ≤ 8 * (1 + T'.pl.base.N0 + g.r₀⁻¹) := by
    rw [div_eq_mul_inv]; have := inv_pos.mpr hr0; nlinarith [hN0.le, this.le]
  change |Q u| ≤ _
  calc |Q u| ≤ Cst * ∫ v in (0 : ℝ)..u, |ψw v| := hQu
    _ ≤ Cst * Θ := by rw [hIeq]; exact mul_le_mul_of_nonneg_left hTV hCst0
    _ = 2 / g.r₀ * (Θ * T'.dTot 0 u ^ 2) := by simp only [hCst]; ring
    _ ≤ 8 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (Θ * T'.dTot 0 u ^ 2) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = 8 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * Θ * T'.dTot 0 u ^ 2 := by ring

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- A strict bound `f (u, ts) < B`, `f (ts, u) < B` for a continuous `f` gives `f ≤ B` on a square
`[a, t]²` for all `t` near `ts`. -/
theorem chainR_open_aux_sqOpen {f : ℝ × ℝ → ℝ} {a ts t₁ B : ℝ} (ha : a ≤ ts) (ht : ts ≤ t₁)
    (hf : ContinuousOn f (Icc a t₁ ×ˢ Icc a t₁))
    (hold : ∀ u ∈ Icc a ts, ∀ s ∈ Icc a ts, f (u, s) ≤ B)
    (hX : ∀ u ∈ Icc a ts, f (u, ts) < B ∧ f (ts, u) < B) :
    ∀ᶠ t in 𝓝[Icc ts t₁] ts, ∀ u ∈ Icc a t, ∀ s ∈ Icc a t, f (u, s) ≤ B := by
  set S : Set (ℝ × ℝ) := Icc a t₁ ×ˢ Icc a t₁
  set K : Set (ℝ × ℝ) := (Icc a ts ×ˢ {ts}) ∪ ({ts} ×ˢ Icc a ts)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_singleton).union (isCompact_singleton.prod isCompact_Icc)
  have hKS : K ⊆ S := by grind
  have hKlt : ∀ p ∈ K, f p < B := by grind
  have hts : (ts, ts) ∈ K := Or.inl ⟨⟨ha, le_rfl⟩, rfl⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hKc.exists_isMaxOn ⟨(ts, ts), hts⟩ (hf.mono hKS)
  have hm : 0 < B - f p₀ := by linarith [hKlt p₀ hp₀]
  obtain ⟨δ, hδ, hδf⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous hf) (B - f p₀) hm
  have hnb : Icc ts t₁ ∩ Iio (ts + δ) ∈ 𝓝[Icc ts t₁] ts :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  filter_upwards [hnb] with t ht
  obtain ⟨⟨_, htt₁⟩, htδ⟩ := ht
  have htδ' : t < ts + δ := htδ
  intro u hu s hs
  by_cases hu' : u ≤ ts
  · by_cases hs' : s ≤ ts
    · exact hold u ⟨hu.1, hu'⟩ s ⟨hs.1, hs'⟩
    · push Not at hs'
      have hq : ((u, ts) : ℝ × ℝ) ∈ K := Or.inl ⟨⟨hu.1, hu'⟩, rfl⟩
      have hpS : ((u, s) : ℝ × ℝ) ∈ S := ⟨⟨hu.1, hu.2.trans htt₁⟩, ⟨hs.1, hs.2.trans htt₁⟩⟩
      have hd : dist ((u, s) : ℝ × ℝ) (u, ts) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (by linarith)]
        exact max_lt hδ (by linarith [hs.2])
      have := hδf _ hpS _ (hKS hq) hd
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2, isMaxOn_iff.1 hmax _ hq]
  · push Not at hu'
    by_cases hs' : s ≤ ts
    · have hq : ((ts, s) : ℝ × ℝ) ∈ K := Or.inr ⟨rfl, ⟨hs.1, hs'⟩⟩
      have hpS : ((u, s) : ℝ × ℝ) ∈ S := ⟨⟨hu.1, hu.2.trans htt₁⟩, ⟨hs.1, hs.2.trans htt₁⟩⟩
      have hd : dist ((u, s) : ℝ × ℝ) (ts, s) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (by linarith)]
        exact max_lt (by linarith [hu.2]) hδ
      have := hδf _ hpS _ (hKS hq) hd
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2, isMaxOn_iff.1 hmax _ hq]
    · push Not at hs'
      have hpS : ((u, s) : ℝ × ℝ) ∈ S := ⟨⟨hu.1, hu.2.trans htt₁⟩, ⟨hs.1, hs.2.trans htt₁⟩⟩
      have hd : dist ((u, s) : ℝ × ℝ) (ts, ts) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith),
            abs_of_pos (by linarith)]
        exact max_lt (by linarith [hu.2]) (by linarith [hs.2])
      have := hδf _ hpS _ (hKS hts) hd
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2, isMaxOn_iff.1 hmax _ hts]

/-- A strict sign `f (u, s) < 0` on the triangle up to `ts` gives `f ≤ 0` on the triangle up to `t`
for all `t` near `ts`. -/
theorem chainR_open_aux_triOpen {f : ℝ × ℝ → ℝ} {a ts t₁ : ℝ} (ha : a ≤ ts) (ht : ts ≤ t₁)
    (hf : ContinuousOn f (Icc a t₁ ×ˢ Icc a t₁))
    (hX : ∀ s ∈ Icc a ts, ∀ u ∈ Icc s ts, f (u, s) < 0) :
    ∀ᶠ t in 𝓝[Icc ts t₁] ts, ∀ s ∈ Icc a t, ∀ u ∈ Icc s t, f (u, s) ≤ 0 := by
  set S : Set (ℝ × ℝ) := Icc a t₁ ×ˢ Icc a t₁
  set K : Set (ℝ × ℝ) := (Icc a ts ×ˢ Icc a ts) ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)
  have hKS : K ⊆ S := fun p hp ↦ ⟨⟨hp.1.1.1, hp.1.1.2.trans ht⟩, ⟨hp.1.2.1, hp.1.2.2.trans ht⟩⟩
  have hKlt : ∀ p ∈ K, f p < 0 := by grind
  have hts : (ts, ts) ∈ K := ⟨⟨⟨ha, le_rfl⟩, ⟨ha, le_rfl⟩⟩, show ts ≤ ts from le_rfl⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hKc.exists_isMaxOn ⟨(ts, ts), hts⟩ (hf.mono hKS)
  have hm : 0 < -f p₀ := by linarith [hKlt p₀ hp₀]
  obtain ⟨δ, hδ, hδf⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous hf) (-f p₀) hm
  have hnb : Icc ts t₁ ∩ Iio (ts + δ) ∈ 𝓝[Icc ts t₁] ts :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  filter_upwards [hnb] with t ht
  obtain ⟨⟨_, htt₁⟩, htδ⟩ := ht
  have htδ' : t < ts + δ := htδ
  intro s hs u hu
  have hq : ((min u ts, min s ts) : ℝ × ℝ) ∈ K :=
    ⟨⟨⟨le_min (hs.1.trans hu.1) ha, min_le_right _ _⟩, ⟨le_min hs.1 ha, min_le_right _ _⟩⟩,
      show min s ts ≤ min u ts from min_le_min hu.1 le_rfl⟩
  have hpS : ((u, s) : ℝ × ℝ) ∈ S :=
    ⟨⟨hs.1.trans hu.1, hu.2.trans htt₁⟩, ⟨hs.1, (hu.1.trans hu.2).trans htt₁⟩⟩
  have h1 : dist u (min u ts) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [min_le_left u ts])]
    rcases le_total u ts with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hu.2]
  have h2 : dist s (min s ts) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [min_le_left s ts])]
    rcases le_total s ts with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hu.1, hu.2]
  have hd : dist ((u, s) : ℝ × ℝ) (min u ts, min s ts) < δ := by
    rw [Prod.dist_eq]; exact max_lt h1 h2
  have := hδf _ hpS _ (hKS hq) hd
  rw [Real.dist_eq] at this
  linarith [(abs_lt.1 this).2, isMaxOn_iff.1 hmax _ hq]

/-- A row bound with constant `C₀` at `ts` gives the bound with any larger `C` near `ts`, for
continuous data. -/
theorem chainR_open_aux_rowOpen {ts t₁ C₀ C : ℝ} (F : ℝ → (R2 →L[ℝ] R2)) (w : ℝ → R2)
    (h0 : 0 ≤ C₀) (hC : C₀ < C)
    (hF : ContinuousWithinAt F (Icc ts t₁) ts) (hw : ContinuousWithinAt w (Icc ts t₁) ts)
    (h : ∀ v : R2, |inner ℝ (w ts) (F ts v)| ≤ C₀ * ‖v‖) :
    ∀ᶠ s in 𝓝[Icc ts t₁] ts, ∀ v : R2, |inner ℝ (w s) (F s v)| ≤ C * ‖v‖ := by
  set L : ℝ → (R2 →L[ℝ] ℝ) := fun s ↦ (innerSL ℝ (w s)).comp (F s) with hL
  have hLapp : ∀ s v, L s v = inner ℝ (w s) (F s v) := fun s v ↦ by simp [hL]
  have hwL : ContinuousWithinAt (fun s ↦ innerSL ℝ (w s)) (Icc ts t₁) ts :=
    (innerSL ℝ (E := R2)).continuous.continuousAt.comp_continuousWithinAt hw
  have hLc : ContinuousWithinAt L (Icc ts t₁) ts :=
    ((ContinuousLinearMap.compL ℝ R2 R2 ℝ).continuous₂.continuousAt.comp_continuousWithinAt
      (hwL.prodMk hF) :)
  have hL0 : ‖L ts‖ ≤ C₀ := ContinuousLinearMap.opNorm_le_bound _ h0 fun v ↦ by cas
  have hev : ∀ᶠ s in 𝓝[Icc ts t₁] ts, ‖L s‖ < C :=
    (hLc.norm.tendsto).eventually_lt_const (lt_of_le_of_lt hL0 hC)
  filter_upwards [hev] with s hs v
  rw [← hLapp, ← Real.norm_eq_abs]
  exact (L s).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

/-- Along a regular run the gradient at the centre of each layer velocity and the conjugation factor
are continuous. -/
theorem chainR_open_aux_rowCont {Tr : TowerData g κc Pr} {kk : ℕ} {t₁ : ℝ}
    (hreg : Tr.RunRegular kk t₁) (j : ℕ) (hj : j ≤ kk + 1) :
    ContinuousOn (fun s ↦ fderiv ℝ (Tr.pl.uL j s) 0) (Icc (Tr.pl.tIn j) t₁) ∧
    ContinuousOn (Tr.conjFactor j) (Icc (Tr.pl.tIn j) t₁) := by
  refine ⟨?_, ?_⟩
  · have hΩo : IsOpen {x : R2 | -(g.r₀ / 2) < x 1} := isOpen_lt continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    have h0Ω : (0 : R2) ∈ {x : R2 | -(g.r₀ / 2) < x 1} := by
      change -(g.r₀ / 2) < (0 : R2) 1
      simp only [Fin.isValue, PiLp.zero_apply, Left.neg_neg_iff, Nat.ofNat_pos,
          div_pos_iff_of_pos_right]; exact g.r₀_pos
    have hG : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ Tr.pl.uL j p.1 p.2)
        (Icc (Tr.pl.tIn j) t₁ ×ˢ {x : R2 | -(g.r₀ / 2) < x 1}) :=
      (hreg.uL j hj).mono (fun p hp ↦ ⟨hp.1, (Lnode_quantities_continuousOn_s_cyl_7_aux_slab g _ _
        (hreg.siteOK p.1 ⟨(hreg.tIn_nonneg j hj).trans hp.1.1, hp.1.2⟩) hp.2).1⟩)
    have hF :=
      (nbg_regular_along_run_s_cyl_7_aux_fderiv (Icc (Tr.pl.tIn j) t₁) _ hΩo
          (fun s x ↦ Tr.pl.uL j s x) hG).continuousOn
    exact hF.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, h0Ω⟩)
  · have hn : ContinuousOn (Tr.node j) (Icc (Tr.pl.tIn j) t₁) := (hreg.nodes j hj).continuousOn
    have hrc : Continuous fun x : R2 ↦ g.rad x := by
      change Continuous fun x : R2 ↦ g.r₀ + x 1
      fun_prop
    change ContinuousOn (fun s ↦ g.rad (Tr.node j s) / g.rad (Tr.node j (Tr.pl.tIn j)))
        (Icc (Tr.pl.tIn j) t₁)
    exact (hrc.comp_continuousOn hn).div_const _

/-- Layer bounds near `ts` from the Theorem R inputs: for `t` near `ts` every layer has
`N m < ‖xi m u‖ < 6.5 N m / psi0 m`, its frames close to the identity, its growth within `1.01` of
its value at `ts`, and `Theta m` within `exp (±2·10⁻⁸)` of its parking value. -/
private theorem chainR_open_aux_layer {pde : PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    {T₀ Tr : TowerData g κc Pr}
    {bb : RingBaseParams g} {Kth : ThrConsts} {kk : ℕ} {cc : Tower.ControlMember Tower.flatScheme}
    {βn Λn aPn ts : ℝ} {Cg' Cε' : ℝ → ℝ} {C : ℕ → ℝ} {εr : ℝ}
    (H : RInputsRing pde Kop T₀ Tr bb Kth kk cc βn Λn aPn ts Cg' Cε' C εr) {t₁ : ℝ}
    (m : ℕ) (hm : m ≤ kk) (htk : Tr.pl.t kk ≤ ts) (htm : Tr.pl.t m ≤ ts)
    (hNP : 1 ≤ m → 1e-8 * (1 + 1.1e-5) + Tr.pl.N m ^ (-(1 : ℝ)) * Tr.pl.gaugeJ Cg' m < 2e-8)
    (hAc : ContinuousWithinAt (fun u ↦ Tr.pl.Agrad m u / Tr.pl.Aflat m) (Icc ts t₁) ts)
    (hclc : ContinuousWithinAt (Tr.pl.clock m) (Icc ts t₁) ts)
    (hτc : m + 1 ≤ kk → ContinuousWithinAt (Tr.pl.tauTilt m) (Icc ts t₁) ts)
    (hδc : ∀ j, j + 1 ≤ kk → ContinuousWithinAt (Tr.pl.delta j) (Icc ts t₁) ts)
    (hxic : ContinuousWithinAt (fun u ↦ ‖Tr.pl.xi m u‖) (Icc ts t₁) ts)
    (hpc : 1 ≤ m → ContinuousWithinAt (fun u ↦ ‖Tr.pl.Phi m u ts‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (fun u ↦ ‖Tr.pl.Phi m ts u‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (fun u ↦ ‖Tr.pl.Rhat m u ts‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (fun u ↦ ‖Tr.pl.Rhat m ts u‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (Tr.pl.growth m) (Icc ts t₁) ts)
    (hid : 1 ≤ m → Tr.pl.Phi m ts ts = 1 ∧ Tr.pl.Rhat m ts ts = 1 ∧ 0 < Tr.pl.growth m ts) :
    ∀ᶠ u in 𝓝[Icc ts t₁] ts,
      (Real.exp (-(1e-6 : ℝ)) < Tr.pl.Agrad m u / Tr.pl.Aflat m ∧
        Tr.pl.Agrad m u / Tr.pl.Aflat m < Real.exp 0.123) ∧
      (m + 1 ≤ kk → Tr.pl.clock m u < 2.467 ∧ 0.1538 * Tr.pl.psi0 (m + 1) < Tr.pl.delta m u ∧
        Tr.pl.delta m u < 0.312 * Tr.pl.psi0 (m + 1) ∧
        Tr.pl.delta m u < Tr.pl.delta m ts + 4e-5 * Tr.pl.psi0 (m + 1) ∧
        Tr.pl.delta m ts - 4e-5 * Tr.pl.psi0 (m + 1) < Tr.pl.delta m u ∧ 0 < Tr.pl.tauTilt m u ∧
        Tr.pl.tauTilt m u < 0.312 * Tr.pl.psi0 (m + 1)) ∧
      (m + 2 ≤ kk → 0.49 * Tr.pl.rho (m + 1) ^ (1 / 3 : ℝ) <
        Tr.pl.delta m u / Tr.pl.delta (m + 1) u) ∧
      (1 ≤ m → Tr.pl.N m < ‖Tr.pl.xi m u‖ ∧ ‖Tr.pl.xi m u‖ < 6.5 * Tr.pl.N m / Tr.pl.psi0 m ∧
        ‖Tr.pl.Phi m u ts‖ < 1.2 ∧ ‖Tr.pl.Phi m ts u‖ < 1.2 ∧ ‖Tr.pl.Rhat m u ts‖ < 1.01 ∧
        ‖Tr.pl.Rhat m ts u‖ < 1.01 ∧
        Tr.pl.growth m u < 1.01 * Tr.pl.growth m ts ∧ Tr.pl.growth m ts < 1.01 * Tr.pl.growth m u ∧
        Real.exp (-2e-8) < Tr.pl.Theta m u / Tr.pl.Theta m (Tr.pl.t m) ∧
        Tr.pl.Theta m u / Tr.pl.Theta m (Tr.pl.t m) < Real.exp 2e-8) := by
  have hSR := H.state.1
  obtain ⟨hang, -⟩ := H.angles
  have hψ := H.durations.2.2.2.2.1
  have htsI : ts ∈ Icc (Tr.pl.t kk) ts := ⟨htk, le_rfl⟩
  have hNm : 0 < Tr.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos Tr.pl m
  have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) := by cega
  obtain ⟨hglo, hghi, -⟩ := (H.orr m hm).1 ts htsI
  have eg1 := Tower.chain_open_aux_monotone_aux_gt hAc
    (lt_of_lt_of_le (Real.exp_lt_exp.2 (by norm_num)) hglo : Real.exp (-(1e-6 : ℝ)) < _)
  have eg2 := Tower.chain_open_aux_monotone_aux_lt hAc
    (lt_of_le_of_lt hghi (Real.exp_lt_exp.2 (by norm_num)) : _ < Real.exp 0.123)
  have eab : ∀ᶠ u in 𝓝[Icc ts t₁] ts, m + 1 ≤ kk → Tr.pl.clock m u < 2.467 ∧
      0.1538 * Tr.pl.psi0 (m + 1) < Tr.pl.delta m u ∧ Tr.pl.delta m u < 0.312 * Tr.pl.psi0 (m + 1) ∧
      Tr.pl.delta m u < Tr.pl.delta m ts + 4e-5 * Tr.pl.psi0 (m + 1) ∧
      Tr.pl.delta m ts - 4e-5 * Tr.pl.psi0 (m + 1) < Tr.pl.delta m u ∧ 0 < Tr.pl.tauTilt m u ∧
      Tr.pl.tauTilt m u < 0.312 * Tr.pl.psi0 (m + 1) := by
    by_cases hm1 : m + 1 ≤ kk
    · have hψm := hψ (m + 1) (by omega) hm1
      have hτc' := hτc hm1
      have hδc' := hδc m hm1
      obtain ⟨-, -, -, hchi, -⟩ := H.torque m hm1 ts htsI
      obtain ⟨hδlo, hδhi, -, -, hτ0, hτhi, -⟩ := hang m hm1 ts htsI
      have hh := mul_le_mul_of_nonneg_right hexplo hψm.1.le
      have a1 := Tower.chain_open_aux_monotone_aux_lt hclc (show Tr.pl.clock m ts <
          2.467 by norm_num at hchi ⊢; linarith)
      have a2 := Tower.chain_open_aux_monotone_aux_gt hδc'
        (show 0.1538 * Tr.pl.psi0 (m + 1) < Tr.pl.delta m ts by nlinarith [hψm.1])
      have a3 := Tower.chain_open_aux_monotone_aux_lt hδc'
        (show Tr.pl.delta m ts < 0.312 *
          Tr.pl.psi0 (m + 1) by norm_num at hδhi ⊢; nlinarith [hψm.1])
      have a4 := Tower.chain_open_aux_monotone_aux_lt hδc'
        (show Tr.pl.delta m ts < Tr.pl.delta m ts + 4e-5 * Tr.pl.psi0 (m + 1) by linarith)
      have a5 := Tower.chain_open_aux_monotone_aux_gt hδc'
        (show Tr.pl.delta m ts - 4e-5 * Tr.pl.psi0 (m + 1) < Tr.pl.delta m ts by linarith)
      have a6 := Tower.chain_open_aux_monotone_aux_gt hτc' hτ0
      have a7 := Tower.chain_open_aux_monotone_aux_lt hτc'
        (show Tr.pl.tauTilt m ts <
          0.312 * Tr.pl.psi0 (m + 1) by norm_num at hτhi ⊢; nlinarith [hψm.1])
      filter_upwards [a1, a2, a3, a4, a5, a6, a7] with u h1 h2 h3 h4 h5 h6 h7 _
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact Filter.Eventually.of_forall fun u h ↦ absurd h hm1
  have erat : ∀ᶠ u in 𝓝[Icc ts t₁] ts,
      m + 2 ≤ kk → 0.49 * Tr.pl.rho (m + 1) ^ (1 / 3 : ℝ) <
        Tr.pl.delta m u / Tr.pl.delta (m + 1) u := by
    by_cases hm2 : m + 2 ≤ kk
    · have hδm := hδc m (by omega)
      have hδm' := hδc (m + 1) (by omega)
      obtain ⟨-, -, hpos', -, -, -, -⟩ := hang (m + 1) (by omega) ts htsI
      obtain ⟨-, -, -, -, -, -, hrat⟩ := hang m (by omega) ts htsI
      have hρ : 0 < Tr.pl.rho (m + 1) ^ (1 / 3 : ℝ) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num)
          (hSR.S7_rho (m + 1) (by omega) (by omega))) _
      have hqc : ContinuousWithinAt (fun u ↦ Tr.pl.delta m u / Tr.pl.delta (m + 1) u)
          (Icc ts t₁) ts :=
        hδm.div hδm' hpos'.ne'
      have hv := hrat hm2
      have a1 := Tower.chain_open_aux_monotone_aux_gt hqc
        (show 0.49 * Tr.pl.rho (m + 1) ^ (1 / 3 : ℝ) <
          Tr.pl.delta m ts / Tr.pl.delta (m + 1) ts by nlinarith)
      filter_upwards [a1] with u h1 _
      exact h1
    · exact Filter.Eventually.of_forall fun u h ↦ absurd h hm2
  have erec : ∀ᶠ u in 𝓝[Icc ts t₁] ts, 1 ≤ m → Tr.pl.N m < ‖Tr.pl.xi m u‖ ∧
      ‖Tr.pl.xi m u‖ < 6.5 * Tr.pl.N m / Tr.pl.psi0 m ∧
      ‖Tr.pl.Phi m u ts‖ < 1.2 ∧ ‖Tr.pl.Phi m ts u‖ < 1.2 ∧ ‖Tr.pl.Rhat m u ts‖ < 1.01 ∧
      ‖Tr.pl.Rhat m ts u‖ < 1.01 ∧
      Tr.pl.growth m u < 1.01 * Tr.pl.growth m ts ∧ Tr.pl.growth m ts < 1.01 * Tr.pl.growth m u ∧
      Real.exp (-2e-8) < Tr.pl.Theta m u / Tr.pl.Theta m (Tr.pl.t m) ∧
      Tr.pl.Theta m u / Tr.pl.Theta m (Tr.pl.t m) < Real.exp 2e-8 := by
    by_cases h1 : 1 ≤ m
    · have hψm := hψ m h1 hm
      obtain ⟨hΦ1, hΦ2, hR1, hR2, hGc⟩ := hpc h1
      obtain ⟨hΦid, hRid, hG0⟩ := hid h1
      have hxlo : Tr.pl.N m < ‖Tr.pl.xi m ts‖ := by
        obtain ⟨hlo, -⟩ := (H.orr m hm).2 (Tr.pl.t m) ⟨le_rfl, htm⟩ ts ⟨htm, le_rfl⟩
        have hW := hSR.W3_stretch m h1 hm
        have hpark : ‖Tr.pl.xi m (Tr.pl.t m)‖ = Tr.pl.N m * ‖Tr.pl.xiN m (Tr.pl.t m)‖ := by
          simp only [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hNm.le]
        have he2 : (0.999 : ℝ) ≤ (Real.exp 1e-6)⁻¹ := by cega
        have h3 : 3.2 * Tr.pl.N m / Tr.pl.psi0 m ≤ ‖Tr.pl.xi m (Tr.pl.t m)‖ := by
          rw [hpark, div_le_iff₀ hψm.1]; nlinarith [hW.1]
        have h4 : (463 : ℝ) * Tr.pl.N m ≤ 3.2 * Tr.pl.N m / Tr.pl.psi0 m := by
          rw [le_div_iff₀ hψm.1]; nlinarith [hψm.2]
        have h5 : (Real.exp 1e-6)⁻¹ * ‖Tr.pl.xi m (Tr.pl.t m)‖ ≤ ‖Tr.pl.xi m ts‖ := by
          rw [inv_mul_le_iff₀ (Real.exp_pos _)]; exact hlo
        have h6 := mul_le_mul_of_nonneg_right he2 (norm_nonneg (Tr.pl.xi m (Tr.pl.t m)))
        linarith
      have hxhi : ‖Tr.pl.xi m ts‖ < 6.5 * Tr.pl.N m / Tr.pl.psi0 m := by
        have h := (H.strainH2 m h1 hm).2.2.2 ts htsI
        have h17 : 6.46 * (1 + 1e-7) * Tr.pl.N m / Tr.pl.psi0 m < 6.5 * Tr.pl.N m / Tr.pl.psi0 m :=
          div_lt_div_of_pos_right (by nlinarith) hψm.1
        linarith
      have b1 := Tower.chain_open_aux_monotone_aux_gt hxic hxlo
      have b2 := Tower.chain_open_aux_monotone_aux_lt hxic hxhi
      have hn1 : ‖Tr.pl.Phi m ts ts‖ < 1.2 := by rw [hΦid, norm_one]; norm_num
      have hn2 : ‖Tr.pl.Rhat m ts ts‖ < 1.01 := by rw [hRid, norm_one]; norm_num
      have b3 := Tower.chain_open_aux_monotone_aux_lt hΦ1 hn1
      have b4 := Tower.chain_open_aux_monotone_aux_lt hΦ2 hn1
      have b5 := Tower.chain_open_aux_monotone_aux_lt hR1 hn2
      have b6 := Tower.chain_open_aux_monotone_aux_lt hR2 hn2
      have b7 := Tower.chain_open_aux_monotone_aux_lt hGc (show Tr.pl.growth m ts <
          1.01 * Tr.pl.growth m ts by linarith)
      have b8 := Tower.chain_open_aux_monotone_aux_gt (continuousWithinAt_const.mul hGc)
        (show Tr.pl.growth m ts < 1.01 * Tr.pl.growth m ts by linarith)
      have hΘc : ContinuousWithinAt (fun u ↦ Tr.pl.Theta m u / Tr.pl.Theta m (Tr.pl.t m))
          (Icc ts t₁) ts := by
        have heq : Tr.pl.Theta m = fun s ↦
            Tower.TowerData.sgnAmp * (Tr.pl.ramp m s *
              (Tr.pl.P m).thetaSeed * Tr.pl.growth m s) := by
          funext s; simp [Tower.TowerData.Theta, show m ≠ 0 by omega]
        have hramp : Continuous (Tr.pl.ramp m) :=
          Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
        have hΘ : ContinuousWithinAt (Tr.pl.Theta m) (Icc ts t₁) ts := by
          rw [heq]
          exact continuousWithinAt_const.mul
              ((hramp.continuousWithinAt.mul continuousWithinAt_const).mul hGc)
        exact hΘ.div_const _
      obtain ⟨hΘts, hflo, hfhi⟩ := H.feed m hm ts ⟨htm, le_rfl⟩
      obtain ⟨hΘtm, -, -⟩ := H.feed m hm (Tr.pl.t m) ⟨le_rfl, htm⟩
      have habs : |Tr.pl.Theta m ts| / |Tr.pl.Theta m (Tr.pl.t m)| =
          Tr.pl.Theta m ts / Tr.pl.Theta m (Tr.pl.t m) := by
        rw [abs_of_neg hΘts, abs_of_neg hΘtm, neg_div_neg_eq]
      rw [habs] at hflo hfhi
      have hNP' := hNP h1
      simp only [show ¬ (m = 0) from by omega, ite_false] at hflo hfhi
      have b9 := Tower.chain_open_aux_monotone_aux_gt hΘc
        (lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) hflo : Real.exp (-2e-8) < _)
      have b10 := Tower.chain_open_aux_monotone_aux_lt hΘc
        (lt_of_le_of_lt hfhi (Real.exp_lt_exp.2 (by linarith)) : _ < Real.exp 2e-8)
      filter_upwards [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] with u c1 c2 c3 c4 c5
          c6 c7 c8 c9 c10 _
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    · exact Filter.Eventually.of_forall fun u h ↦ absurd h h1
  filter_upwards [eg1, eg2, eab, erat, erec] with u h1 h2 h3 h4 h5
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

/-- From the Theorem R inputs and `|ψ ts| ≤ 1/4 + ∑_j 2 psi0Sched j`, the steering satisfies
`|ψ ts| < 1/4`, the bound `1/4 + ∑_j 2 psi0Sched j` is below 1, and the sum is nonnegative. -/
theorem chainR_open_aux_psits {pde : PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    {T₀ Tr : TowerData g κc Pr}
    {bb : RingBaseParams g} {Kth : ThrConsts} {kk : ℕ} {cc : Tower.ControlMember Tower.flatScheme}
    {βn Λn aPn ts : ℝ} {Cg' Cε' : ℝ → ℝ} {C : ℕ → ℝ} {εr : ℝ}
    (H : RInputsRing pde Kop T₀ Tr bb Kth kk cc βn Λn aPn ts Cg' Cε' C εr)
    (htk : Tr.pl.t kk ≤ ts)
    (hsup : |Tr.pl.ψ ts| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (kk + 1), 2 * Tr.pl.psi0Sched j) :
    |Tr.pl.ψ ts| < 1 / 4 ∧ (1 : ℝ) / 4 + ∑ j ∈ Finset.Icc 1 (kk + 1), 2 * Tr.pl.psi0Sched j < 1 ∧
      0 ≤ ∑ j ∈ Finset.Icc 1 (kk + 1), 2 * Tr.pl.psi0Sched j := by
  have hk1 : 1 ≤ kk := H.hk
  obtain ⟨hang, -⟩ := H.angles
  have hψ := H.durations.2.2.2.2.1
  obtain ⟨-, hψS, hψr, -⟩ := schedule_sizes_ring pde Tr Cg' kk H.state
  have hB1 : (1 : ℝ) / 4 + ∑ j ∈ Finset.Icc 1 (kk + 1), 2 * Tr.pl.psi0Sched j < 1 := by
    have hsum : ∑ j ∈ Finset.Icc 1 (kk + 1), 2 * Tr.pl.psi0Sched j ≤
        2 * (2 * Tr.pl.psi0Sched 1) := by
      obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j ↦ if 1 ≤ j ∧
          j ≤ kk + 1 then 2 * Tr.pl.psi0Sched j else 0 := ⟨_, rfl⟩
      have ha0 : ∀ j, 1 ≤ j → 0 ≤ a j := fun j _ ↦ by grind
      have har : ∀ j, 1 ≤ j → a (j + 1) ≤ (1 / 2) * a j := by
        intro j hj
        by_cases hjk : j ≤ kk
        · have hjcap : j ≤ kk + 1 := by omega
          have hnext : 1 ≤ j + 1 ∧ j + 1 ≤ kk + 1 := by omega
          have hcurr : 1 ≤ j ∧ j ≤ kk + 1 := ⟨hj, hjcap⟩
          simp only [ha, ite_eq_left hnext, ite_eq_left hcurr]
          have hratio := hψr j hj hjk
          have hpos := (hψS j hj hjcap).1
          linarith only [hratio, hpos]
        · have hnext : ¬(1 ≤ j + 1 ∧ j + 1 ≤ kk + 1) := by omega
          have hzero : a (j + 1) = 0 := by rw [ha]; exact ite_eq_right hnext
          rw [hzero]
          exact mul_nonneg (by norm_num) (ha0 j hj)
      have h := Tower.chain_closed_aux_geom a ha0 har (kk + 1)
      have hre : ∑ j ∈ Finset.Icc 1 (kk + 1), 2 * Tr.pl.psi0Sched j =
          ∑ j ∈ Finset.Icc 1 (kk + 1), a j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [ha, hj.1, hj.2]
      rw [hre]
      refine h.trans ?_
      have ha1 : a 1 = 2 * Tr.pl.psi0Sched 1 := by simp [ha, show 1 ≤ kk + 1 from by omega]
      have hak : 0 ≤ a (kk + 1) := ha0 (kk + 1) (by omega)
      simp only [Nat.succ_ne_zero, ite_false, mul_one]
      linarith
    have h1 := (hψS 1 le_rfl (by omega)).2
    linarith
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Icc 1 (kk + 1), 2 * Tr.pl.psi0Sched j :=
    Finset.sum_nonneg fun j hj ↦ by grind
  refine ⟨?_, hB1, hsum0⟩
  have hm1 : |Tr.pl.ψ ts| < 1 := hsup.trans_lt hB1
  have htilt0 : Tr.pl.tauTilt 0 ts = Tr.pl.ψ ts :=
    Tower.chain_closed_aux_base_tilt Tr.pl ts ⟨by linarith [(abs_lt.1 hm1).1, Real.pi_gt_three],
      by linarith [(abs_lt.1 hm1).2, Real.pi_gt_three]⟩
  obtain ⟨-, -, -, -, hτ0, hτ0hi, -⟩ := hang 0 (by omega) ts ⟨htk, le_rfl⟩
  have hψ1 := hψ 1 le_rfl hk1
  rw [htilt0] at hτ0 hτ0hi
  rw [abs_of_pos hτ0]
  norm_num at hτ0hi ⊢; nlinarith [hψ1.1, hψ1.2]

/-- The planar carried conditions `BoussinesqBlowup.Tower.StageCarried` hold near `ts`, from the
Theorem R inputs, the continuity of the layer quantities and the monotone clocks. -/
theorem chainR_open_aux_planar {pde : PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    {T₀ Tr : TowerData g κc Pr}
    {bb : RingBaseParams g} {Kth : ThrConsts} {kk : ℕ} {cc : Tower.ControlMember Tower.flatScheme}
    {βn Λn aPn ts : ℝ} {Cg' Cε' : ℝ → ℝ} {C : ℕ → ℝ} {εr : ℝ}
    (H : RInputsRing pde Kop T₀ Tr bb Kth kk cc βn Λn aPn ts Cg' Cε' C εr) {t₁ : ℝ}
    (hts : ts ∈ Icc (T₀.pl.t kk) t₁) (hlt1 : ts < t₁) (hκ : 0 < κc)
    (hprop : ∀ m, 1 ≤ m → m ≤ kk + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Phi m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Rhat m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) ∧
      (∀ s ∈ Icc (Tr.pl.tIn m) t₁, ∀ t' ∈ Icc (Tr.pl.tIn m) t₁,
        IsUnit (Tr.pl.Phi m s (Tr.pl.tIn m)) ∧
        Tr.pl.Phi m t' s = (Tr.pl.Phi m t' (Tr.pl.tIn m)).comp
          (Ring.inverse (Tr.pl.Phi m s (Tr.pl.tIn m))) ∧
        IsUnit (Tr.pl.Rhat m s (Tr.pl.tIn m)) ∧
        Tr.pl.Rhat m t' s = (Tr.pl.Rhat m t' (Tr.pl.tIn m)).comp
          (Ring.inverse (Tr.pl.Rhat m s (Tr.pl.tIn m)))))
    (hsmooth : ContDiffOn ℝ ∞ Tr.pl.ψ (Icc 0 t₁))
    (hcar : BoussinesqBlowup.Tower.StageCarried Cg' T₀.pl Tr.pl kk ts)
    (hNP : ∀ m, 1 ≤ m → m ≤ kk →
      1e-8 * (1 + 1.1e-5) + Tr.pl.N m ^ (-(1 : ℝ)) * Tr.pl.gaugeJ Cg' m < 2e-8)
    (hc1 : ∀ m, m ≤ kk →
      ContinuousOn (Tr.pl.Omega m) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (Tr.pl.Agrad m) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) (Icc (T₀.pl.t kk) t₁))
    (hc2 : ∀ m, m + 1 ≤ kk → ContinuousWithinAt (Tr.pl.tauTilt m) (Icc ts t₁) ts ∧
      ContinuousWithinAt (Tr.pl.delta m) (Icc ts t₁) ts)
    (hGW : ∀ m, 1 ≤ m → m ≤ kk + 1 → ContinuousOn (Tr.pl.growth m) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (Tr.pl.whatD m) (Icc (T₀.pl.t kk) t₁))
    (E0 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, ∀ m, m + 1 ≤ kk → Tr.pl.clock m ts ≤ Tr.pl.clock m u)
    (hdmono : ∀ m, m + 1 ≤ kk → ∀ v ∈ Icc (Tr.pl.t (m + 1)) ts, Tr.pl.delta m ts ≤
      Tr.pl.delta m v + 5e-5 * Tr.pl.psi0 (m + 1))
    (hdψ : |deriv Tr.pl.ψ ts| < 1)
    (hwin : ts < Tr.pl.manStart (kk + 1) → ts - T₀.pl.t kk < 1.09 / T₀.pl.sigmaFlat (kk - 1))
    (hGpos : ∀ m, 1 ≤ m → m ≤ kk → 0 < Tr.pl.growth m ts) :
    ∀ᶠ s in 𝓝[Icc ts t₁] ts, BoussinesqBlowup.Tower.StageCarried Cg' T₀.pl Tr.pl kk s := by
  have hSR := H.state.1
  have hk1 : 1 ≤ kk := H.hk
  have hA := H.run.1.pl
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T₀.pl Tr.pl kk hA (by
    intro i hi j hj hij
    have hi' : Tr.pl.t i = T₀.pl.t i := (hA.times i hi).1
    have hj' : Tr.pl.t j = T₀.pl.t j := (hA.times j hj).1
    rw [← hi', ← hj']; exact hSR.t_mono hi hj hij)
  have htk' : Tr.pl.t kk = T₀.pl.t kk := (hsc1 kk le_rfl).1
  have hle : ∀ i j, i ≤ j → j ≤ kk → Tr.pl.t i ≤ Tr.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (by simp; omega) (by simpa using hj) hij
  have htk : Tr.pl.t kk ≤ ts := htk' ▸ hts.1
  have ht0 : 0 ≤ T₀.pl.t kk := by rw [← htk', ← hSR.t_zero]; exact hle 0 kk (Nat.zero_le _) le_rfl
  have htk0 : 0 < T₀.pl.t kk := by
    rw [← htk', ← hSR.t_zero]; exact hSR.t_mono (by simp) (by simp) (by omega)
  have htin : ∀ m, m ≤ kk + 1 → Tr.pl.tIn m ≤ T₀.pl.t kk := fun m hm ↦ by
    change Tr.pl.t (m - 1) ≤ T₀.pl.t kk; rw [← htk']; exact hle (m - 1) kk (by omega) le_rfl
  have htinT : ∀ m, m ≤ kk + 1 → Tr.pl.tIn m ≤ ts := fun m hm ↦ (htin m hm).trans hts.1
  obtain ⟨hang, hnz⟩ := H.angles
  have htsI : ts ∈ Icc (Tr.pl.t kk) ts := ⟨htk, le_rfl⟩
  have hψ := H.durations.2.2.2.2.1
  have hN : ∀ m, 0 < Tr.pl.N m := fun m ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos Tr.pl m
  have hAflat : ∀ m, m ≤ kk → 0 < Tr.pl.Aflat m := fun m hm ↦ hSR.Aflat_pos m hm
  obtain ⟨hSC, -, hH1c, hH2c, hAmpc, hLenc⟩ := id hcar
  obtain ⟨-, hψS, hψr, -⟩ := schedule_sizes_ring pde Tr Cg' kk H.state
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
  have h8 : Real.exp 0.123 ≤ 8 := by cega
  have hexp46 : Real.exp 0.0046 ≤ 1.00462 := by cega
  have hrt2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hcoc : ∀ m, 1 ≤ m → m ≤ kk →
      ((∀ s ∈ Icc (Tr.pl.tIn m) t₁, Tr.pl.Phi m s s = 1) ∧
        ∀ r ∈ Icc (Tr.pl.tIn m) t₁, ∀ s ∈ Icc (Tr.pl.tIn m) t₁, ∀ t' ∈ Icc (Tr.pl.tIn m) t₁,
          (Tr.pl.Phi m t' s).comp (Tr.pl.Phi m s r) = Tr.pl.Phi m t' r) ∧
      ((∀ s ∈ Icc (Tr.pl.tIn m) t₁, Tr.pl.Rhat m s s = 1) ∧
        ∀ r ∈ Icc (Tr.pl.tIn m) t₁, ∀ s ∈ Icc (Tr.pl.tIn m) t₁, ∀ t' ∈ Icc (Tr.pl.tIn m) t₁,
          (Tr.pl.Rhat m t' s).comp (Tr.pl.Rhat m s r) = Tr.pl.Rhat m t' r) := by
    intro m h1 hm
    obtain ⟨-, -, hcl⟩ := hprop m h1 (by omega)
    exact ⟨Tower.chain_open_aux_cocycle fun s hs t' ht' ↦
        ⟨(hcl s hs t' ht').1, (hcl s hs t' ht').2.1⟩,
      Tower.chain_open_aux_cocycle fun s hs t' ht' ↦
        ⟨(hcl s hs t' ht').2.2.1, (hcl s hs t' ht').2.2.2⟩⟩
  have hΦc : ∀ m, 1 ≤ m → m ≤ kk →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Phi m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) :=
    fun m h1 hm ↦ (hprop m h1 (by omega)).1
  have hRc : ∀ m, 1 ≤ m → m ≤ kk →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Rhat m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) :=
    fun m h1 hm ↦ (hprop m h1 (by omega)).2.1
  have h212 : ∀ m, m + 1 ≤ kk → 2.12 ≤ Tr.pl.clock m ts := fun m hm ↦ by
    obtain ⟨-, -, hl, -, -⟩ := H.torque m hm ts htsI
    exact (hSR.S2_land m (by omega)).1.trans hl
  have hψc : ContinuousOn Tr.pl.ψ (Icc (T₀.pl.t kk) t₁) :=
    hsmooth.continuousOn.mono (Icc_subset_Icc ht0 le_rfl)
  obtain ⟨hψts, hB1, hsum0⟩ := chainR_open_aux_psits H htk (hSC.2.2.2.2.2 ts ⟨hts.1, le_rfl⟩)
  have cwa : ∀ {f : ℝ → ℝ} {a : ℝ}, ContinuousOn f (Icc a t₁) → a ≤ ts →
      ContinuousWithinAt f (Icc ts t₁) ts :=
    fun hf ha ↦ Tower.chain_open_aux_monotone_aux_cwa hf ha hts.2
  have hσk1 : 0 < T₀.pl.sigmaFlat (kk - 1) := by
    rw [← (hsc1 (kk - 1) (by omega)).2.2.2.2.2.2.2.1]
    exact Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos (kk - 1) (by omega)))
  have hσk' : Tr.pl.sigmaFlat kk = T₀.pl.sigmaFlat kk := (hsc1 kk le_rfl).2.2.2.2.2.2.2.1
  have hσk : 0 < T₀.pl.sigmaFlat kk := by
    rw [← hσk']; exact Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos kk le_rfl))
  have E1 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, |Tr.pl.ψ u| < 1 / 4 ∧ |deriv Tr.pl.ψ u| < 1 ∧
      (ts < Tr.pl.manStart (kk + 1) → u < Tr.pl.manStart (kk + 1) ∧
        u - T₀.pl.t kk < 1.09 / T₀.pl.sigmaFlat (kk - 1)) ∧
      -(1e-6 * T₀.pl.sigmaFlat kk) < Tr.pl.Omega kk u ∧
      Tr.pl.Omega kk u < 3.3 * T₀.pl.sigmaFlat kk := by
    have e1 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, |Tr.pl.ψ u| < 1 / 4 :=
      Tower.chain_open_aux_monotone_aux_lt
        (continuous_abs.continuousAt.comp_continuousWithinAt (cwa hψc hts.1)) hψts
    have e2 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, |deriv Tr.pl.ψ u| < 1 := by
      have hdc : ContinuousOn (deriv Tr.pl.ψ) (Ioo 0 t₁) :=
        (hsmooth.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
      have hca : ContinuousWithinAt (fun u ↦ |deriv Tr.pl.ψ u|) (Icc ts t₁) ts :=
        continuous_abs.continuousAt.comp_continuousWithinAt
          ((hdc.continuousAt (Ioo_mem_nhds (htk0.trans_le hts.1) hlt1)).continuousWithinAt)
      exact Tower.chain_open_aux_monotone_aux_lt hca hdψ
    have e3 : ∀ᶠ u in 𝓝[Icc ts t₁] ts,
        ts < Tr.pl.manStart (kk + 1) → u < Tr.pl.manStart (kk + 1) ∧
        u - T₀.pl.t kk < 1.09 / T₀.pl.sigmaFlat (kk - 1) := by
      by_cases hms : ts < Tr.pl.manStart (kk + 1)
      · have hw := hwin hms
        have a1 :=
          Tower.chain_open_aux_monotone_aux_lt
            (continuousWithinAt_id (s := Icc ts t₁) (x := ts)) hms
        have a2 := Tower.chain_open_aux_monotone_aux_lt
          ((continuousWithinAt_id (s := Icc ts t₁) (x := ts)).sub continuousWithinAt_const) hw
        filter_upwards [a1, a2] with u hu1 hu2 _
        exact ⟨hu1, hu2⟩
      · exact Filter.Eventually.of_forall fun u h ↦ absurd h hms
    have hΩkc : ContinuousWithinAt (Tr.pl.Omega kk) (Icc ts t₁) ts := cwa (hc1 kk le_rfl).1 hts.1
    obtain ⟨hΩ0, hΩ3⟩ := H.cls.leverClock ts ⟨htk, le_rfl⟩
    rw [hσk'] at hΩ3
    have e4 := Tower.chain_open_aux_monotone_aux_gt hΩkc (show -(1e-6 * T₀.pl.sigmaFlat kk) <
        Tr.pl.Omega kk ts by nlinarith)
    have e5 := Tower.chain_open_aux_monotone_aux_lt hΩkc (show Tr.pl.Omega kk ts <
        3.3 * T₀.pl.sigmaFlat kk by nlinarith)
    filter_upwards [e1, e2, e3, e4, e5] with u h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have E2 := Tower.chain_open_aux_monotone_aux_fin fun m (hmk : m < kk + 1) ↦ by
    have hm : m ≤ kk := by omega
    have htm : Tr.pl.t m ≤ ts := (hle m kk hm le_rfl).trans htk
    refine chainR_open_aux_layer H (t₁ := t₁) m hm htk htm (fun h1 ↦ hNP m h1 hm)
        ((cwa (hc1 m hm).2.1 hts.1).div_const _)
      ((cwa (hc1 m hm).1 hts.1).div_const _) (fun hm1 ↦ (hc2 m hm1).1) (fun j hj ↦ (hc2 j hj).2)
      (cwa (hc1 m hm).2.2 hts.1) (fun h1 ↦ ?_) (fun h1 ↦ ?_)
    · have htsJ : ts ∈ Icc (Tr.pl.tIn m) t₁ := ⟨htinT m (by omega), hts.2⟩
      obtain ⟨hΦ1, hΦ2⟩ := Tower.chain_closed_aux_slices (hΦc m h1 hm) (v := ts) htsJ
      obtain ⟨hR1, hR2⟩ := Tower.chain_closed_aux_slices (hRc m h1 hm) (v := ts) htsJ
      exact ⟨cwa hΦ1 htsJ.1, cwa hΦ2 htsJ.1, cwa hR1 htsJ.1, cwa hR2 htsJ.1,
          cwa (hGW m h1 (by omega)).1 hts.1⟩
    · have htsJ : ts ∈ Icc (Tr.pl.tIn m) t₁ := ⟨htinT m (by omega), hts.2⟩
      obtain ⟨⟨hΦid, -⟩, ⟨hRid, -⟩⟩ := hcoc m h1 hm
      exact ⟨hΦid ts htsJ, hRid ts htsJ, hGpos m h1 hm⟩
  have hall := Tower.chain_open_aux_monotone_aux_Icc ((E0.and E1).and E2)
  filter_upwards [hall, self_mem_nhdsWithin] with s hs hsI
  have hsS : s ∈ Icc ts s := ⟨hsI.1, le_rfl⟩
  have hst1 : s ≤ t₁ := hsI.2
  have F0 : ∀ u ∈ Icc ts s, ∀ m, m + 1 ≤ kk → Tr.pl.clock m ts ≤ Tr.pl.clock m u :=
    fun u hu ↦ (hs u hu).1.1
  have F2 := fun u (hu : u ∈ Icc ts s) m (hm : m ≤ kk) ↦ (hs u hu).2 m (Nat.lt_succ_of_le hm)
  have hΦsq : ∀ m, 1 ≤ m → m ≤ kk → ∀ u ∈ Icc (Tr.pl.tIn m) s, ∀ v ∈ Icc (Tr.pl.tIn m) s,
      ‖Tr.pl.Phi m u v‖ ≤ 10 / Tr.pl.psi0 m := by
    intro m h1 hm
    have hψm := hψ m h1 hm
    obtain ⟨⟨-, hco⟩, -⟩ := hcoc m h1 hm
    have hsub : Icc (Tr.pl.tIn m) s ⊆ Icc (Tr.pl.tIn m) t₁ := Icc_subset_Icc_right hst1
    have hB0 : 0 ≤ (7.3 + 6.7 / Tr.pl.psi0 m) * (1 + 1e-7) :=
      mul_nonneg (add_nonneg (by norm_num) (div_nonneg (by norm_num) hψm.1.le)) (by norm_num)
    have hBM : 1.2 * ((7.3 + 6.7 / Tr.pl.psi0 m) * (1 + 1e-7)) ≤ 10 / Tr.pl.psi0 m := by
      have h1 : (144 : ℝ) ≤ (Tr.pl.psi0 m)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hψm.1]; linarith [hψm.2]
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith
    have hM : 1.44 ≤ 10 / Tr.pl.psi0 m := by
      rw [le_div_iff₀ hψm.1]; nlinarith [hψm.2]
    exact Tower.chain_open_aux_square (fun r hr s' hs' t' ht' ↦
        hco r (hsub hr) s' (hsub hs') t' (hsub ht'))
      ⟨htinT m (by omega), hsI.1⟩ (H.strainH2 m h1 hm).2.2.1 hB0 hBM hM
      fun u hu ↦ ⟨((F2 u hu m hm).2.2.2 h1).2.2.1.le, ((F2 u hu m hm).2.2.2 h1).2.2.2.1.le⟩
  have hcore : ∀ m, m + 1 ≤ kk → Tr.pl.WindowsBcore m (Tr.pl.tIn m) ts →
      Tr.pl.WindowsBcore m (Tr.pl.tIn m) s := by
    intro m hm hW
    have hψm := hψ (m + 1) (by omega) hm
    have hmk : m ≤ kk := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Tower.chain_open_aux_split hW.clock fun u hu _ ↦ ⟨(h212 m hm).trans (F0 u hu m hm), ?_⟩
      exact ((F2 u hu m hmk).2.1 hm).1.le
    · refine Tower.chain_open_aux_split hW.angle fun u hu _ ↦ ?_
      obtain ⟨-, hlo, hhi, -⟩ := (F2 u hu m hmk).2.1 hm
      exact ⟨hlo.le, hhi.le⟩
    · refine Tower.chain_open_aux_split hW.angle_mono fun u hu v hv ↦ ?_
      obtain ⟨-, -, -, h4, -⟩ := (F2 u hu m hmk).2.1 hm
      rcases le_or_gt v ts with hv' | hv'
      · have hmono := hdmono m hm v ⟨hv.1, hv'⟩
        linarith [hψm.1]
      · obtain ⟨-, -, -, -, h5, -⟩ := (F2 v ⟨hv'.le, hv.2.trans hu.2⟩ m hmk).2.1 hm
        linarith [hψm.1]
    · refine Tower.chain_open_aux_split hW.grad fun u hu _ ↦ ?_
      obtain ⟨hlo, hhi⟩ := (F2 u hu m hmk).1
      exact ⟨hlo.le, hhi.le⟩
    · refine Tower.chain_open_aux_split hW.tilt fun u hu _ ↦ ?_
      exact ((F2 u hu m hmk).2.1 hm).2.2.2.2.2.2.le
    · intro h1 u hu v hv _
      exact hΦsq m h1 hmk u hu v hv
  have hLs : ∀ m, 1 ≤ m → m ≤ kk → Tr.pl.IntervalL m (Tr.pl.tIn m) ts →
      Tr.pl.IntervalL m (Tr.pl.tIn m) s := by
    intro m h1 hm hL
    have hψm := hψ m h1 hm
    have hAf := hAflat m hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Tower.chain_open_aux_split hL.A_window fun u hu _ ↦ ?_
      obtain ⟨hlo, hhi⟩ := (F2 u hu m hm).1
      rw [lt_div_iff₀ hAf] at hlo
      rw [div_lt_iff₀ hAf] at hhi
      have k1 := mul_le_mul_of_nonneg_right hhalf hAf.le
      have k2 := mul_le_mul_of_nonneg_right h8 hAf.le
      constructor
      · linarith
      · linarith
    · refine Tower.chain_open_aux_split hL.Omega_le fun u hu _ ↦ ?_
      rcases Nat.lt_or_ge m kk with hmk | hmk
      · obtain ⟨hcl, -⟩ := (F2 u hu m hm).2.1 hmk
        have hclo := (h212 m hmk).trans (F0 u hu m hmk)
        obtain ⟨hσle, hσpos⟩ := H.past.2.1 m hmk
        have hσF0 : 0 ≤ Tr.pl.sigmaFlat m := Real.sqrt_nonneg _
        have hΩeq : Tr.pl.Omega m u = Tr.pl.clock m u * Tr.pl.sigmaS2 m := by
          unfold Tower.TowerData.clock; field_simp
        have hΩpos : 0 < Tr.pl.Omega m u := by rw [hΩeq]; exact mul_pos (by linarith) hσpos
        rw [abs_of_pos hΩpos, hΩeq]
        calc Tr.pl.clock m u * Tr.pl.sigmaS2 m ≤ 2.467 * (Real.exp 0.0046 * Tr.pl.sigmaFlat m) :=
              mul_le_mul hcl.le hσle hσpos.le (by norm_num)
          _ ≤ 3.3 * Tr.pl.sigmaFlat m := by
              have k1 := mul_le_mul_of_nonneg_right hexp46 hσF0; linarith
      · have hmk2 : m = kk := le_antisymm hm hmk
        subst hmk2
        obtain ⟨-, -, -, hΩlo, hΩhi⟩ := (hs u hu).1.2
        rw [hσk']
        rw [abs_le]; constructor <;> linarith
    · refine Tower.chain_open_aux_split hL.stretch fun u hu ↦ ?_
      have h := ((F2 u hu m hm).2.2.2 h1).2.1
      have hγ : (Tr.pl.P m).gammaStar * Tr.pl.N m = 10 * Tr.pl.N m / Tr.pl.psi0 m := by
        unfold LayerParams.gammaStar Tower.TowerData.psi0; ring
      rw [hγ]
      have : 6.5 * Tr.pl.N m / Tr.pl.psi0 m ≤ 10 * Tr.pl.N m / Tr.pl.psi0 m :=
        div_le_div_of_nonneg_right (by linarith [hN m]) hψm.1.le
      linarith
    · intro u hu v hv
      have hγ : (Tr.pl.P m).gammaStar = 10 / Tr.pl.psi0 m := rfl
      rw [hγ]; exact hΦsq m h1 hm v hv u hu
  obtain ⟨hWB, hWc, hL, hΩk, hAk, hsup⟩ := hSC
  have hSCs : Tower.StageCond T₀.pl Tr.pl kk s := by
    refine ⟨fun m hm2 ↦ ?_, fun m hm1 ↦ hcore m (by omega) (hWc m hm1), fun m h1 hm ↦
        ⟨?_, fun hm1 ↦ ?_⟩,
      ?_, ?_, ?_⟩
    · refine ⟨hcore m (by omega) (hWB m hm2).toWindowsBcore, ?_⟩
      refine Tower.chain_open_aux_split (hWB m hm2).ratio fun u hu _ ↦ ?_
      exact ((F2 u hu m (by omega)).2.2.1 hm2).le
    · exact hLs m h1 hm (hL m h1 hm).1
    · refine ⟨Tower.chain_open_aux_split ((hL m h1 hm).2 hm1).tilt fun u hu ↦ ?_⟩
      obtain ⟨-, -, -, -, -, hτ0, hτ1⟩ := (F2 u hu m hm).2.1 hm1
      exact ⟨hτ0.le, hτ1.le⟩
    · exact Tower.chain_open_aux_split hΩk fun u hu ↦ ((hs u hu).1.2).2.2.2.1.le
    · refine Tower.chain_open_aux_split hAk fun u hu ↦ ?_
      obtain ⟨hlo, hhi⟩ := (F2 u hu kk le_rfl).1
      exact ⟨hlo.le, hhi.le⟩
    · exact Tower.chain_open_aux_split hsup fun u hu ↦ ((hs u hu).1.2).1.le.trans (by linarith)
  refine ⟨hSCs, ((hs s hsS).1.2).2.1.le, ?_, ?_, ?_, ?_⟩
  · intro m h1 hm C₀ hC₀ hCg hH1T hH1Tk
    have htsJ : ts ∈ Icc (Tr.pl.tIn m) t₁ := ⟨htinT m (by omega), hts.2⟩
    obtain ⟨-, ⟨hRid, hRco⟩⟩ := hcoc m h1 hm
    have htm' : Tr.pl.t m = T₀.pl.t m := (hsc1 m hm).1
    have hH1' : Tr.pl.H1m m C₀ (Tr.pl.t m) := by
      intro s' hs' u hu
      have htmk : T₀.pl.t m ≤ T₀.pl.t kk := by rw [← htm', ← htk']; exact hle m kk hm le_rfl
      have hsk : s' ≤ T₀.pl.t kk := (hs'.2.trans (le_of_eq htm')).trans htmk
      have huk : u ≤ T₀.pl.t kk := (hu.2.trans (le_of_eq htm')).trans htmk
      have htinE : Tr.pl.tIn m = T₀.pl.tIn m := by
        change Tr.pl.t (m - 1) = T₀.pl.t (m - 1); exact (hsc1 (m - 1) (by omega)).1
      have hg : ∀ w, w ≤ T₀.pl.t kk → Tr.pl.growth m w = T₀.pl.growth m w := fun w hw ↦ by
        unfold Tower.TowerData.growth
        rw [(hA.kin m (by omega) (Tr.pl.tIn m) (htin m (by omega)) w hw).2, htinE]
      have hR' : Tr.pl.Rhat m u s' = T₀.pl.Rhat m u s' := (hA.kin m (by omega) s' hsk u huk).2
      rw [hR', hg s' hsk, hg u huk]
      exact hH1T s' ⟨by rw [← htinE]; exact hs'.1, by rw [← htm']; exact hs'.2⟩ u ⟨hu.1,
          by rw [← htm']; exact hu.2⟩
    have hH1own' : ∀ m', 1 ≤ m' → m' ≤ kk →
        Tr.pl.H1m m' (Function.update C m C₀ m') (Tr.pl.t m') := by
      intro m' hm1' hmk'
      rcases eq_or_ne m' m with h | h
      · subst h; rw [Function.update_self]; exact hH1'
      · rw [Function.update_of_ne h]; exact H.H1own m' hm1' hmk'
    have H' : RInputsRing pde Kop T₀ Tr bb Kth kk cc βn Λn aPn ts Cg' Cε'
        (Function.update C m C₀) εr :=
      { H with H1own := hH1own' }
    have h105 := (H'.h1m_of_landed m h1 hm).2
    rw [Function.update_self] at h105
    have hsub : Icc (Tr.pl.tIn m) s ⊆ Icc (Tr.pl.tIn m) t₁ := Icc_subset_Icc_right hst1
    exact Tower.chain_open_aux_corner (fun r hr s' hs' t' ht' ↦
        hRco r (hsub hr) s' (hsub hs') t' (hsub ht'))
      (hRid ts htsJ) ⟨htinT m (by omega), hsI.1⟩ (hGpos m h1 hm) h105
        (hH1c m h1 hm C₀ hC₀ hCg hH1T hH1Tk)
      fun u hu ↦ by
        obtain ⟨-, -, -, -, h5, h6, h7, h8, -⟩ := (F2 u hu m hm).2.2.2 h1
        exact ⟨h5.le, h6.le, h7.le, h8.le⟩
  · intro m h1 hm
    refine ⟨fun s' hs' u hu ↦ hΦsq m h1 hm u hu s' hs',
        Tower.chain_open_aux_split (hH2c m h1 hm).2 fun u hu ↦ ?_⟩
    obtain ⟨hlo, hhi, -⟩ := (F2 u hu m hm).2.2.2 h1
    have k1 := mul_le_mul_of_nonneg_right hrt2 (hN m).le
    exact ⟨by linarith, hhi.le⟩
  · intro m h1 hm
    refine Tower.chain_open_aux_split (hAmpc m h1 hm) fun u hu ↦ ?_
    obtain ⟨-, -, -, -, -, -, -, -, hlo, hhi⟩ := (F2 u hu m hm).2.2.2 h1
    exact ⟨hlo.le, hhi.le⟩
  · by_cases hms : ts < Tr.pl.manStart (kk + 1)
    · obtain ⟨hs1, hs2⟩ := ((hs s hsS).1.2).2.2.1 hms
      refine ⟨by rw [min_eq_left hs1.le]; exact hs2.le, fun h ↦ absurd h (not_le.2 hs1)⟩
    · have hms0 : Tr.pl.manStart (kk + 1) ≤ ts := not_lt.1 hms
      have hms' : Tr.pl.manStart (kk + 1) ≤ s := hms0.trans hsI.1
      refine ⟨?_, fun _ ↦ hLenc.2 hms0⟩
      have h := hLenc.1
      rw [min_eq_right hms0] at h
      rw [min_eq_right hms']; exact h

end Chain
end Tower
end EulerBlowup.Ring
