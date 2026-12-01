/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Layer.Stage.NodeLip

public import EulerBlowup.StageStep.NextStage.StateNext
import CAS.CEGA

/-!
# The accumulated stretching at the nodes

Along the run the accumulated stretching of the child background is at most `1e-7`
(`mu_L1_small_along`), and the stretching rates at consecutive nodes differ in `L^1` by an explicit
multiple of the gauge and frequency of the older layer (`mu_diff_along`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The accumulated stretching of the child background is small: with the background velocity at the
child node at most `V_n` and `2V_n/(r₀/2) ≤ 10⁻⁷`, `∫ |μ| ≤ 10⁻⁷` for every horizon of the run. -/
theorem mu_L1_small_along
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁)
    (hlen : t₁ - T.pl.t k ≤ 2)
    (Vn : ℝ) (hVn : ∀ u ∈ Icc (T.pl.t k) t₁, ‖T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u)‖ ≤ Vn)
    (hthrμ : Vn * 2 / (g.r₀ / 2) ≤ 1e-7) :
    ∀ w ∈ Ioc (T.pl.t k) t₁, ∫ t in (T'.nbg (k + 1) w).tIn..(T'.nbg (k + 1) w).τ,
      |(T'.nbg (k + 1) w).mu t| ≤ 1e-7 := by
  intro w hw
  have hk := hD.hk
  have hSR := hD.state.1
  have htInk1 : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = T.pl.t k
    rw [Nat.add_sub_cancel]
    exact (hrun.1.pl.times k le_rfl).1
  have ht0 : 0 ≤ T.pl.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (show 0 ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
        (Nat.zero_le _)
  have hlt : T'.pl.tIn (k + 1) < w := by rw [htInk1]; exact hw.1
  have h0 : 0 ≤ T'.pl.tIn (k + 1) := by rw [htInk1]; exact ht0
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w,
      HasDerivWithinAt (T'.node (k + 1)) (T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u))
        (Icc (T'.pl.tIn (k + 1)) w) u :=
    fun u hu ↦ (hNK.nodes (k + 1) le_rfl u ⟨hu.1, hu.2.trans hw.2⟩ (h0.trans hu.1)).mono
      (Icc_subset_Icc_right hw.2)
  have hxc : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, (T'.nbg (k + 1) w).xc u = T'.node (k + 1) u := by
    intro u hu
    change T'.node (k + 1) (max (min u w) (T'.pl.tIn (k + 1))) +
        (u - max (min u w) (T'.pl.tIn (k + 1))) •
      derivWithin (T'.node (k + 1)) (Icc (T'.pl.tIn (k + 1)) w)
        (max (min u w) (T'.pl.tIn (k + 1))) = _
    rw [min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]
  have hvel : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, nodeVel (T'.nbg (k + 1) w).xc u =
      T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u) := by
    intro u hu
    have hd := Tower.TowerData.nbg_mu_eq_aux_clampExt (T'.node (k + 1)) (fun u ↦
        T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u))
      (T'.pl.tIn (k + 1)) w hlt hD u hu
    change derivWithin (fun s ↦ T'.node (k + 1) (max (min s w) (T'.pl.tIn (k + 1))) +
        (s - max (min s w) (T'.pl.tIn (k + 1))) •
      derivWithin (T'.node (k + 1)) (Icc (T'.pl.tIn (k + 1)) w)
        (max (min s w) (T'.pl.tIn (k + 1)))) (Ici 0) u = _
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u (Set.mem_Ici.2 (h0.trans hu.1)))
  have hmu : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w,
      (T'.nbg (k + 1) w).mu u = (T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u)) 1 /
        (g.r₀ + (T'.node (k + 1) u) 1) := by
    intro u hu
    change (nodeVel (T'.nbg (k + 1) w).xc u) 1 / g.rc (T'.nbg (k + 1) w).xc u = _
    rw [hvel u hu]
    unfold RingGeom.rc
    rw [hxc u hu]
    rfl
  have htIn1_lt : T'.pl.tIn (k + 1) < t₁ := hlt.trans_le hw.2
  obtain ⟨hWF, -, -, -⟩ := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext
      aPrevNext t₁ hrun hreg (k + 1) (by omega)
    le_rfl htIn1_lt
  have hok : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, ‖T'.node (k + 1) u‖ ≤ g.R₀ / 2 := by
    intro u hu
    have h := hWF.node_ok u ⟨hu.1, hu.2.trans hw.2⟩
    have hxc1 : (T'.nbg (k + 1) t₁).xc u = T'.node (k + 1) u := by
      change T'.node (k + 1) (max (min u t₁) (T'.pl.tIn (k + 1))) +
          (u - max (min u t₁) (T'.pl.tIn (k + 1))) •
        derivWithin (T'.node (k + 1)) (Icc (T'.pl.tIn (k + 1)) t₁)
          (max (min u t₁) (T'.pl.tIn (k + 1))) = _
      rw [min_eq_left (hu.2.trans hw.2), max_eq_left hu.1, sub_self, zero_smul, add_zero]
    unfold RingGeom.NodeOK at h; rw [hxc1] at h; exact h
  have hr0 := g.r₀_pos
  have hRle := g.R₀_le
  have hVn0 : 0 ≤ Vn := (norm_nonneg _).trans (hVn (T.pl.t k) ⟨le_rfl, hw.1.le.trans hw.2⟩)
  have hpt : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, |(T'.nbg (k + 1) w).mu u| ≤ Vn / (g.r₀ / 2) := by
    intro u hu
    rw [hmu u hu]
    have h1 : |T'.node (k + 1) u 1| ≤ ‖T'.node (k + 1) u‖ := by
      have := PiLp.norm_apply_le (T'.node (k + 1) u) 1; rwa [Real.norm_eq_abs] at this
    have hden : g.r₀ / 2 ≤ g.r₀ + (T'.node (k + 1) u) 1 := by grind
    have hdenpos : 0 < g.r₀ + (T'.node (k + 1) u) 1 := lt_of_lt_of_le (by linarith) hden
    have hnum : |(T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u)) 1| ≤ Vn := by
      have := PiLp.norm_apply_le (T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u)) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hVn u ⟨by rw [← htInk1]; exact hu.1, hu.2.trans hw.2⟩)
    rw [abs_div, abs_of_pos hdenpos]
    calc |(T'.Vlt (k + 1) u (T'.nodeRel (k + 1) u)) 1| / (g.r₀ + (T'.node (k + 1) u) 1)
        ≤ Vn / (g.r₀ + (T'.node (k + 1) u) 1) := div_le_div_of_nonneg_right hnum hdenpos.le
      _ ≤ Vn / (g.r₀ / 2) := div_le_div_of_nonneg_left hVn0 (by linarith) hden
  have hI : (T'.nbg (k + 1) w).tIn = T'.pl.tIn (k + 1) := rfl
  have hτ : (T'.nbg (k + 1) w).τ = w := rfl
  rw [hI, hτ]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T'.pl.tIn (k + 1)) (b := w)
      (C := Vn / (g.r₀ / 2))
    (f := fun t ↦ |(T'.nbg (k + 1) w).mu t|) (fun x hx ↦ by
      rw [uIoc_of_le hlt.le] at hx
      rw [Real.norm_eq_abs, abs_abs]; exact hpt x ⟨hx.1.le, hx.2⟩)
  have hnn : 0 ≤ ∫ t in T'.pl.tIn (k + 1)..w, |(T'.nbg (k + 1) w).mu t| :=
    intervalIntegral.integral_nonneg hlt.le (fun t _ ↦ abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ w - T'.pl.tIn (k + 1))] at hb
  have hlen' : w - T'.pl.tIn (k + 1) ≤ 2 := by rw [htInk1]; linarith [hw.2]
  calc ∫ t in T'.pl.tIn (k + 1)..w, |(T'.nbg (k + 1) w).mu t| ≤
        Vn / (g.r₀ / 2) * (w - T'.pl.tIn (k + 1)) := hb
    _ ≤ Vn / (g.r₀ / 2) * 2 := mul_le_mul_of_nonneg_left hlen' (div_nonneg hVn0 (by linarith))
    _ = Vn * 2 / (g.r₀ / 2) := by ring
    _ ≤ 1e-7 := hthrμ

/-- Under the node kinematics the stretching rate of node background `j` is the radial velocity at
the node over its radius. -/
private theorem mu_diff_along_aux_mu {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (k j : ℕ) (hj : j ≤ k + 1)
    (t₁ t : ℝ) (hNK : T'.NodeKinematics k t₁) (h0 : 0 ≤ T'.pl.tIn j) (hlt : T'.pl.tIn j < t)
    (ht : t ≤ t₁) :
    ∀ u ∈ Icc (T'.pl.tIn j) t, (T'.nbg j t).mu u =
      (T'.Vlt j u (T'.nodeRel j u)) 1 / (g.r₀ + (T'.node j u) 1) := by
  have hD : ∀ u ∈ Icc (T'.pl.tIn j) t,
      HasDerivWithinAt (T'.node j) (T'.Vlt j u (T'.nodeRel j u)) (Icc (T'.pl.tIn j) t) u :=
    fun u hu ↦ (hNK.nodes j hj u ⟨hu.1, hu.2.trans ht⟩ (h0.trans hu.1)).mono
      (Icc_subset_Icc_right ht)
  intro u hu
  have hxc : (T'.nbg j t).xc u = T'.node j u := by
    change T'.node j (max (min u t) (T'.pl.tIn j)) + (u - max (min u t) (T'.pl.tIn j)) •
      derivWithin (T'.node j) (Icc (T'.pl.tIn j) t) (max (min u t) (T'.pl.tIn j)) = _
    rw [min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]
  have hvel : nodeVel (T'.nbg j t).xc u = T'.Vlt j u (T'.nodeRel j u) := by
    have hd := Tower.TowerData.nbg_mu_eq_aux_clampExt (T'.node j) (fun u ↦
        T'.Vlt j u (T'.nodeRel j u))
      (T'.pl.tIn j) t hlt hD u hu
    change derivWithin (fun s ↦ T'.node j (max (min s t) (T'.pl.tIn j)) +
        (s - max (min s t) (T'.pl.tIn j)) •
      derivWithin (T'.node j) (Icc (T'.pl.tIn j) t) (max (min s t) (T'.pl.tIn j))) (Ici 0) u = _
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u (Set.mem_Ici.2 (h0.trans hu.1)))
  change (nodeVel (T'.nbg j t).xc u) 1 / g.rc (T'.nbg j t).xc u = _
  rw [hvel]
  unfold RingGeom.rc
  rw [hxc]
  rfl

/-- The norm of a map on `R2` is at most the sum of the norms of its two coordinate rows. -/
private theorem mu_diff_along_aux_opnorm (L : R2 →L[ℝ] R2) :
    ‖L‖ ≤ ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).comp L‖ +
      ‖(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).comp L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h0 := ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).comp L).le_opNorm w
  have h1 := ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).comp L).le_opNorm w
  have e0 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).comp L) w = L w 0 := rfl
  have e1 : ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).comp L) w = L w 1 := rfl
  rw [e0, Real.norm_eq_abs] at h0
  rw [e1, Real.norm_eq_abs] at h1
  have h := BoussinesqBlowup.norm_le_abs_add_abs (L w)
  rw [add_mul]; linarith

/-- Lipschitz bound `‖f y - f x‖ ≤ L ‖y - x‖` on the closed ball of radius `r`. -/
private theorem mu_diff_along_aux_mvt (f : R2 → R2) (r L : ℝ) (x y : R2)
    (hf : ∀ z ∈ Metric.closedBall (0 : R2) r, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ L)
    (hx : x ∈ Metric.closedBall (0 : R2) r) (hy : y ∈ Metric.closedBall (0 : R2) r) :
    ‖f y - f x‖ ≤ L * ‖y - x‖ :=
  (convex_closedBall (0 : R2) r).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hf z hz).1)
    (fun z hz ↦ (hf z hz).2) hx hy

/-- Lipschitz bound on the derivative `‖Df(x) - Df(0)‖ ≤ L₂ ‖x‖` on the ball of radius `r`. -/
private theorem mu_diff_along_aux_mvt2 (f : R2 → R2) (r L₂ : ℝ) (hr : 0 ≤ r) (x : R2)
    (hf : ∀ z ∈ Metric.closedBall (0 : R2) r, DifferentiableAt ℝ (fderiv ℝ f) z ∧
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L₂)
    (hx : x ∈ Metric.closedBall (0 : R2) r) :
    ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ L₂ * ‖x‖ := by
  have h := (convex_closedBall (0 : R2) r).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f)
    (fun z hz ↦ (hf z hz).1) (fun z hz ↦ (hf z hz).2) (Metric.mem_closedBall_self hr) hx
  rwa [sub_zero] at h

/-- The base shear grows at most linearly, `|Ω₀(u)| ≤ κ_c A₀ u`. -/
private theorem mu_diff_along_aux_Om0 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (hκ : 0 < κc) (u : ℝ) (hu : 0 ≤ u) :
    |T'.pl.Om0 u| ≤ κc * T'.pl.base.A0 * u := by
  unfold Tower.TowerData.Om0
  have hA0 : 0 < T'.pl.base.A0 := lt_of_lt_of_le one_pos T'.pl.base.A0_ge
  have hI : ‖∫ τ in (0 : ℝ)..u, Real.sin (T'.pl.ψ τ)‖ ≤ 1 * |u - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  rw [Real.norm_eq_abs, sub_zero, one_mul, abs_of_nonneg hu] at hI
  rw [abs_mul, abs_of_pos (mul_pos hκ hA0)]
  exact mul_le_mul_of_nonneg_left hI (mul_pos hκ hA0).le

/-- `|A/r_m - B/r_n| ≤ (|A - B| + |B/r_n| |r_n - r_m|)/r_m`. -/
private theorem mu_diff_along_aux_frac (A B rm rn : ℝ) (hm : 0 < rm) (hn : 0 < rn) :
    |A / rm - B / rn| ≤ (|A - B| + |B / rn| * |rn - rm|) / rm := by
  have h : A / rm - B / rn = ((A - B) + (B / rn) * (rn - rm)) / rm := by grind
  rw [h, abs_div, abs_of_pos hm]
  refine div_le_div_of_nonneg_right ?_ hm.le
  calc |A - B + B / rn * (rn - rm)| ≤ |A - B| + |B / rn * (rn - rm)| := abs_add_le _ _
    _ = |A - B| + |B / rn| * |rn - rm| := by rw [abs_mul]

set_option maxHeartbeats 2000000 in
-- 1138925 heartbeats: 53 `linarith`, 26 `positivity`, 23 `omega`; 603-line proof, 37-line statement

/-- Stretching at consecutive nodes: for `2 ≤ m ≤ k` the stretching rates of node backgrounds `m`
and `m - 1` differ in `L¹` by at most an explicit multiple of the node offset scale of layer
`m - 1`, and the first node background has `∫|μ| ≤ 100 N₁^(-2+2β₁) P₁² (log N₁)²`. -/
theorem mu_diff_along
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s)
    (hC2 : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
        DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
          8 * T'.gaugeL Cr m ^ 3)
    (hψdot : ∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1)
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β))
    (hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL Cn m)
    (hage : ∀ m, 2 ≤ m → m ≤ k → t₁ - T'.pl.tIn m ≤ 2.4 / T'.pl.sigmaFlat (m - 2))
    (hera1 : t₁ ≤ 2 * Real.log (T'.pl.N 1))
    (hcore0 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.R₀ / 20) :
    (∀ m, 2 ≤ m → m ≤ k → ∀ t ∈ Icc (T.pl.t k) t₁,
      ∫ u in T'.pl.tIn m..t, |(T'.nbg m t).mu u - (T'.nbg (m - 1) t).mu u| ≤
        2 * ((2.4 / T'.pl.sigmaFlat (m - 2)) * (60 / g.r₀) *
          (T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn (m - 1)) *
          T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * T'.gaugeL Cn (m - 1) ^ 2)) ∧
    (1 ≤ k → ∀ t ∈ Icc (T.pl.t k) t₁,
      ∫ u in T'.pl.tIn 1..t, |(T'.nbg 1 t).mu u| ≤
        2 * (50 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 *
          Real.log (T'.pl.N 1) ^ 2)) := by
  classical
  have hκ := hD.kpos
  have hk := hD.hk
  have hSR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, -, -, hbase⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htIn0 : ∀ j, j ≤ k + 1 → 0 ≤ T'.pl.tIn j := fun j hj ↦ hreg.tIn_nonneg j hj
  have htInmono : ∀ i j, i ≤ j → j ≤ k + 1 → T'.pl.tIn i ≤ T'.pl.tIn j :=
    fun i j hij hj ↦ hreg.tIn_mono i j hij hj
  have ht' : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hsc i hi).1
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (show i ∈ {x : ℕ | x ≤ k} from hij.trans hjk) (show j ∈
      {x : ℕ | x ≤ k} from hjk) hij
  have hr0 := g.r₀_pos
  have hRle := g.R₀_le
  have htInS : ∀ n, T'.pl.tIn (n + 1) = T'.pl.t n := fun n ↦ by rfl
  have hden : ∀ j, j ≤ k + 1 → ∀ u ∈ Icc (T'.pl.tIn j) t₁, g.r₀ / 2 ≤ g.r₀ + (T'.node j u) 1 := by
    intro j hj u hu
    have h1 : |T'.node j u 1| ≤ ‖T'.node j u‖ := by
      have := PiLp.norm_apply_le (T'.node j u) 1; rwa [Real.norm_eq_abs] at this
    have := (abs_le.mp (h1.trans (hreg.nodesOK j hj u hu))).1; linarith
  refine ⟨fun m hm2 hmk t ht ↦ ?_, fun _ t ht ↦ ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hnk : n ≤ k := by omega
    have e1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have e2 : n + 1 - 2 = n - 1 := by omega
    simp only [e1, e2]
    obtain ⟨htn, -, hPn, hNn, _, -, -, hσn, -⟩ := hsc n hnk
    obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic n n hn1 le_rfl hnk
    rw [← hPn] at hβ0 hβ1
    have hCg : 0 < Cr (T'.pl.P n).β := by
      have h1 := hD.cg _ hβ0 hβ1
      have h2 : 0 < 8 / (T'.pl.P n).β := by positivity
      linarith
    have hn0 : n ≠ 0 := by omega
    have hNP : T'.pl.N n = (T'.pl.P n).N := by
      change (if n = 0 then T'.pl.base.N0 else (T'.pl.P n).N) = _; rw [ite_eq_right hn0]
    have hNpos : 0 < T'.pl.N n := by rw [hNP]; unfold Layer.LayerParams.N; exact Real.exp_pos _
    obtain ⟨hRt, hCt⟩ := hrec t ht
    have hLn : T'.Lnode Cn n (T'.pl.tIn n) t := hCt.2.1 n hn1 hnk
    obtain ⟨R, hKin, hAmp, Kc', hRec, -, εr, -, hDress⟩ := (hRt.2.2.1 n hn1 hnk).1
    have hsz : T'.StageSizesAtRing K hK χ₀ hχ Cr n t := hRt.2.2.2.1 n hn1 hnk
    obtain ⟨R', hKin', tv, -, -, hΩeq, -, -, hu', -⟩ := hsz
    have hcong := layerR_congr_of_isKinOnRing K T' n t (T'.pl.N (n - 1)) χ₀ R R' hKin hKin'
    have hNst : NStar (T'.pl.P n).β ≤ T'.pl.N n := by rw [hPn, hNn]; exact hD.thr n hn1 hnk
    set N := T'.pl.N n
    set G := T'.gaugeL Cn n
    set Gr := T'.gaugeL Cr n with hGrdef
    set σ := T'.pl.sigmaFlat n
    set σ' := T'.pl.sigmaFlat (n - 1)
    set Ne := N ^ (-2 + 2 * T'.betaL n) with hNedef
    have hβL : T'.betaL n = (T'.pl.P n).β := rfl
    have hGr1 : 1 ≤ Gr := (hP1 n hn1 hnk).1
    have hGrG : Gr ≤ G := (hP1 n hn1 hnk).2
    have hG1 : 1 ≤ G := hGr1.trans hGrG
    have hG0 : 0 < G := by linarith
    have hGr0 : 0 < Gr := by linarith
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ'pos : 0 < σ' := by
      have hA : 0 < T'.pl.Aflat (n - 1) := by
        rw [(hsc (n - 1) (by omega)).2.2.2.2.1]; exact hSR.Aflat_pos (n - 1) (by omega)
      exact Real.sqrt_pos.2 (mul_pos hκ hA)
    have hN1 : 1 ≤ N := by
      rw [hNP]; have := Real.add_one_le_exp (1 : ℝ); linarith [hRec.gauge.N_ge]
    have hNe0 : 0 ≤ Ne := Real.rpow_nonneg hNpos.le _
    have hNe1 : Ne ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by rw [hβL]; linarith)
    have hNeG : Ne * G ≤ N ^ (-2 + 9 / 4 * (T'.pl.P n).β) := hgap n hn1 hnk
    have hGq : G ≤ N ^ ((T'.pl.P n).β / 4) := by
      have hsplit : N ^ (-2 + 9 / 4 * (T'.pl.P n).β) = Ne * N ^ ((T'.pl.P n).β / 4) := by
        rw [hNedef, hβL, ← Real.rpow_add hNpos]; congr 1; ring
      have hNe0' : 0 < Ne := Real.rpow_pos_of_pos hNpos _
      exact le_of_mul_le_mul_left (by rw [← hsplit]; exact hNeG) hNe0'
    have htInm : T'.pl.tIn (n + 1) = T'.pl.t n := htInS n
    have htn_tk : T'.pl.t n ≤ T.pl.t k := by rw [htn]; exact htmono n k hnk le_rfl
    have htInm_t : T'.pl.tIn (n + 1) ≤ t := by rw [htInm]; exact htn_tk.trans ht.1
    have htInn : T'.pl.tIn n ≤ T'.pl.tIn (n + 1) := htInmono n (n + 1) (by omega) (by omega)
    have ht1 : t ≤ t₁ := ht.2
    have hRHS0 : 0 ≤ 2 * ((2.4 / σ') * (60 / g.r₀) * (σ + G) * Ne * G ^ 2) := by positivity
    rcases eq_or_lt_of_le htInm_t with heq | hlt
    · rw [← heq, intervalIntegral.integral_same]; exact hRHS0
    have hspec := Classical.choose_spec (Classical.choose_spec
      (Layer.vLayer_nodeLip_struct_ring g K hK Pr (T'.pl.P n).β (max (Cr (T'.pl.P n).β) 0)
        (le_max_right (Cr (T'.pl.P n).β) 0) χ₀ hχ))
    have hRec' : Layer.RecipeHyp (T'.pl.P n) R Kc' (T'.pl.N (n - 1))
        (max (Cr (T'.pl.P n).β) 0) := by
      rw [max_eq_left hCg.le]; exact hRec
    have hthr' : NvlNthrRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤
        (T'.pl.P n).N := by
      rw [← hNP]; exact hthrvlR T' n hn1 hNst
    have hCl : NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ *
        Real.log N ^ NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ ≤
          N ^ ((T'.pl.P n).β / 2) := hvlCR T' n hn1 hNst
    have hgaugeR : (T'.pl.P n).gauge (max (Cr (T'.pl.P n).β) 0) = Gr := by
      rw [max_eq_left hCg.le, hGrdef]; rfl
    set Rt : ℝ := (2 / g.r₀) * ((7 * G + 5 * σ) * G ^ 2 * Ne) with hRtdef
    have hRt0 : 0 ≤ Rt := by positivity
    have hpt : ∀ u ∈ Ioc (T'.pl.tIn (n + 1)) t,
        |(T'.nbg (n + 1) t).mu u - (T'.nbg n t).mu u| ≤ Rt := by
      intro u hu
      have hum : u ∈ Icc (T'.pl.tIn (n + 1)) t := ⟨hu.1.le, hu.2⟩
      have hun : u ∈ Icc (T'.pl.tIn n) t := ⟨htInn.trans hu.1.le, hu.2⟩
      have hut1 : u ≤ t₁ := hu.2.trans ht1
      have htnu : T'.pl.t n ≤ u := by rw [← htInm]; exact hu.1.le
      have htnt : T'.pl.t n ≤ t := htnu.trans hu.2
      rw [mu_diff_along_aux_mu T' k (n + 1) (by omega) t₁ t hNK (htIn0 _ (by omega)) hlt ht1 u hum,
        mu_diff_along_aux_mu T' k n (by omega) t₁ t hNK (htIn0 n (by omega))
          (lt_of_le_of_lt htInn hlt) ht1 u hun]
      have hrm : g.r₀ / 2 ≤ g.r₀ + (T'.node (n + 1) u) 1 := hden (n + 1) (by omega) u ⟨hum.1, hut1⟩
      have hrn : g.r₀ / 2 ≤ g.r₀ + (T'.node n u) 1 := hden n (by omega) u ⟨hun.1, hut1⟩
      have hrm0 : 0 < g.r₀ + (T'.node (n + 1) u) 1 := by linarith
      have hrn0 : 0 < g.r₀ + (T'.node n u) 1 := by linarith
      refine (mu_diff_along_aux_frac _ _ _ _ hrm0 hrn0).trans ?_
      set d : R2 := T'.sepVec n u with hddef
      have hd : ‖d‖ ≤ Ne * G := hLn.sep u hun (by exact hum.1)
      have hdist : ‖T'.nodeRel n u‖ ≤ Ne * G := hLn.dist u hun
      have hvel : ‖T'.vNode n u‖ ≤ σ * N ^ (-2 + 3 / 2 * T'.betaL n) * G := hLn.vel htnt u hun
      have hvel' : ‖T'.vNode n u‖ ≤ σ * Ne * G := by
        refine hvel.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hσ0) hG0.le)
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hβL]; linarith)
      have hnRm : T'.nodeRel (n + 1) u = T'.nodeRel n u + d := by
        simp only [hddef, TowerData.nodeRel, TowerData.sepVec]; abel
      have hrdiff : |g.r₀ + (T'.node n u) 1 - (g.r₀ + (T'.node (n + 1) u) 1)| ≤ ‖d‖ := by
        have h1 : g.r₀ + (T'.node n u) 1 - (g.r₀ + (T'.node (n + 1) u) 1) = -(d 1) := by
          simp only [hddef, TowerData.sepVec, PiLp.sub_apply]; ring
        rw [h1, abs_neg]
        have := PiLp.norm_apply_le d 1; rwa [Real.norm_eq_abs] at this
      have hμn : |(T'.Vlt n u (T'.nodeRel n u)) 1 / (g.r₀ + (T'.node n u) 1)| ≤ Gr := by
        rw [← mu_diff_along_aux_mu T' k n (by omega) t₁ t hNK (htIn0 n (by omega))
            (lt_of_le_of_lt htInn hlt) ht1 u hun]
        exact hRec.mu_gauge u hun
      have hAB : |(T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u)) 1 - (T'.Vlt n u (T'.nodeRel n u)) 1| ≤
          ‖T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u) - T'.Vlt n u (T'.nodeRel n u)‖ := by
        have := PiLp.norm_apply_le (T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u) -
            T'.Vlt n u (T'.nodeRel n u)) 1
        rwa [Real.norm_eq_abs, PiLp.sub_apply] at this
      have hVsplit : ∀ x, T'.Vlt (n + 1) u x = T'.Vlt n u x + T'.pl.uL n u x := fun x ↦ by
        simp only [TowerData.Vlt, Finset.sum_range_succ]; abel
      have hdecomp : T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u) - T'.Vlt n u (T'.nodeRel n u) =
          (T'.Vlt n u (T'.nodeRel (n + 1) u) - T'.Vlt n u (T'.nodeRel n u)) +
          (T'.pl.uL n u (T'.nodeRel (n + 1) u) - T'.pl.uL n u (T'.nodeRel n u)) + T'.vNode n u := by
        rw [hVsplit]; unfold TowerData.vNode; abel
      have hball : ∀ x : R2, ‖x‖ ≤ 2 * (Ne * G) →
          x ∈ Metric.closedBall (0 : R2) (2 * N ^ (-2 + 9 / 4 * (T'.pl.P n).β)) := by
        intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hNG0 : 0 ≤ Ne * G := mul_nonneg hNe0 hG0.le
      have hxn : T'.nodeRel n u ∈
          Metric.closedBall (0 : R2) (2 * N ^ (-2 + 9 / 4 * (T'.pl.P n).β)) := hball _ (by linarith)
      have hxm : T'.nodeRel (n + 1) u ∈
          Metric.closedBall (0 : R2) (2 * N ^ (-2 + 9 / 4 * (T'.pl.P n).β)) :=
        hball _ (by rw [hnRm]; exact (norm_add_le _ _).trans (by linarith))
      have hii : ‖T'.Vlt n u (T'.nodeRel (n + 1) u) - T'.Vlt n u (T'.nodeRel n u)‖ ≤
          4 * Gr ^ 2 * ‖d‖ := by
        have h := mu_diff_along_aux_mvt (T'.Vlt n u) _ (4 * Gr ^ 2) (T'.nodeRel n u)
            (T'.nodeRel (n + 1) u)
          (fun z hz ↦ ⟨(hC2 n hn1 hnk u ⟨hun.1, hut1⟩ z hz).1,
            (hC2 n hn1 hnk u ⟨hun.1, hut1⟩ z hz).2.2.1⟩) hxn hxm
        have hdd : T'.nodeRel (n + 1) u - T'.nodeRel n u = d := by rw [hnRm, add_sub_cancel_left]
        rw [hdd] at h; exact h
      have huL : T'.pl.uL n u (T'.nodeRel (n + 1) u) - T'.pl.uL n u (T'.nodeRel n u) =
          Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d -
            Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0 := by
        rw [hu' u hun, hu' u hun, (hcong u hun d).2.2.1, (hcong u hun 0).2.2.1, hnRm,
            add_sub_cancel_left, sub_self]
      have hdsmall : ‖d‖ ≤ (T'.pl.P n).N ^ (-2 + 9 / 4 * (T'.pl.P n).β) := by
        rw [← hNP]; exact hd.trans hNeG
      obtain ⟨-, -, -, hstruct⟩ :=
        hspec (T'.pl.P n) rfl hthr' R Kc' (T'.pl.N (n - 1)) hRec' hAmp u hun
      have hrem := hstruct d hdsmall
      rw [hgaugeR] at hrem
      set NC : ℝ := NvlCRingOf g K hK Pr (T'.pl.P n).β (Cr (T'.pl.P n).β) χ₀ hχ
      set ΩR : ℝ := R.Omega (T'.pl.P n).N (Layer.ramp Pr (T'.nbg n t) (T'.pl.N (n - 1)))
          (T'.pl.P n).thetaSeed u
      have hΩpl : |T'.pl.Omega n u| ≤ 3.3 * σ := (hRt.1.2.2.1 n hn1 hnk).1.Omega_le u hun htnu
      have hΩid := hΩeq hn1 u hun
      rw [← (hcong u hun 0).2.2.2.2.2.2] at hΩid
      have himu : |(T'.nbg n t).imu u| ≤ 1e-7 := R1primeRowRing_above_s_pot_0_aux_imu R hDress hun
      have hΩR : |ΩR| ≤ 3.4 * σ := by
        have hsg : |Tower.TowerData.sgnAmp| = 1 := by unfold Tower.TowerData.sgnAmp; norm_num
        have hexp : Real.exp (-(T'.nbg n t).imu u) ≥ Real.exp (-1e-7) :=
          Real.exp_le_exp.2 (by linarith [(abs_le.1 himu).2])
        have he0 : 0 < Real.exp (-(T'.nbg n t).imu u) := Real.exp_pos _
        have h1 : |T'.pl.Omega n u| = Real.exp (-(T'.nbg n t).imu u) * |ΩR| := by
          rw [hΩid, abs_mul, abs_mul, hsg, one_mul, abs_of_pos he0]
        have h2 : Real.exp (-1e-7) * |ΩR| ≤ 3.3 * σ := by
          refine le_trans (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)) ?_
          rw [← h1]; exact hΩpl
        have he7 : (0.99 : ℝ) ≤ Real.exp (-1e-7) := by cega
        have h3 : 0.99 * |ΩR| ≤ 3.3 * σ :=
          le_trans (mul_le_mul_of_nonneg_right he7 (abs_nonneg _)) h2
        linarith [abs_nonneg ΩR, hσ0]
      have hS1 : ‖Layer.shearCLM (R.xi (T'.pl.P n).N u)‖ ≤ 1 :=
        Layer.norm_shearCLM_le_one _
      have hremB : NC * Real.log (T'.pl.P n).N ^ NC * ((T'.pl.P n).N ^ (T'.pl.P n).β * Gr) *
          ((T'.pl.P n).N ^ (-(2 * (T'.pl.P n).β)) * ‖d‖ + (T'.pl.P n).N * ‖d‖ ^ 2) ≤
            2 * Gr * ‖d‖ := by
        rw [← hNP]
        have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
        have ha0 : 0 ≤ N ^ ((T'.pl.P n).β / 2) := Real.rpow_nonneg hNpos.le _
        have hb0 : 0 ≤ N ^ (T'.pl.P n).β := Real.rpow_nonneg hNpos.le _
        have hc0 : 0 ≤ N ^ (-(2 * (T'.pl.P n).β)) := Real.rpow_nonneg hNpos.le _
        have hGd0 : 0 ≤ Gr * ‖d‖ := mul_nonneg hGr0.le hd0
        have hlin : N ^ ((T'.pl.P n).β / 2) * N ^ (T'.pl.P n).β * N ^
            (-(2 * (T'.pl.P n).β)) ≤ 1 := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
        have hquad : N ^ ((T'.pl.P n).β / 2) * N ^ (T'.pl.P n).β * (N * ‖d‖) ≤ 1 := by
          have h1 : N * ‖d‖ ≤ N ^ (1 : ℝ) * N ^ (-2 + 9 / 4 * (T'.pl.P n).β) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (hd.trans hNeG) hNpos.le
          have h2 : N ^ ((T'.pl.P n).β / 2) * N ^ (T'.pl.P n).β *
              (N ^ (1 : ℝ) * N ^ (-2 + 9 / 4 * (T'.pl.P n).β)) ≤ 1 := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
          exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hb0)) h2
        have hsum0 : 0 ≤ N ^ (-(2 * (T'.pl.P n).β)) * ‖d‖ + N * ‖d‖ ^ 2 :=
          add_nonneg (mul_nonneg hc0 hd0) (mul_nonneg hNpos.le (sq_nonneg _))
        have hbG0 : 0 ≤ N ^ (T'.pl.P n).β * Gr := mul_nonneg hb0 hGr0.le
        calc NC * Real.log N ^ NC * (N ^ (T'.pl.P n).β * Gr) * (N ^
            (-(2 * (T'.pl.P n).β)) * ‖d‖ + N * ‖d‖ ^ 2)
            ≤ N ^ ((T'.pl.P n).β / 2) * (N ^ (T'.pl.P n).β * Gr) *
              (N ^ (-(2 * (T'.pl.P n).β)) * ‖d‖ + N * ‖d‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCl hbG0) hsum0
          _ = Gr * ‖d‖ * (N ^ ((T'.pl.P n).β / 2) * N ^ (T'.pl.P n).β * N ^
              (-(2 * (T'.pl.P n).β))) +
              Gr * ‖d‖ * (N ^ ((T'.pl.P n).β / 2) * N ^ (T'.pl.P n).β * (N * ‖d‖)) := by ring
          _ ≤ Gr * ‖d‖ * 1 + Gr * ‖d‖ * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hlin hGd0)
                (mul_le_mul_of_nonneg_left hquad hGd0)
          _ = 2 * Gr * ‖d‖ := by ring
      have hiii : ‖T'.pl.uL n u (T'.nodeRel (n + 1) u) - T'.pl.uL n u (T'.nodeRel n u)‖ ≤
          3.4 * σ * ‖d‖ + 2 * Gr * ‖d‖ := by
        rw [huL]
        have hsplit : Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d -
            Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0 =
            (Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u d -
              Layer.vLayer K Pr (T'.pl.P n) R (T'.pl.N (n - 1)) χ₀ u 0 +
              ΩR • Layer.shearCLM (R.xi (T'.pl.P n).N u) d) -
                ΩR • Layer.shearCLM (R.xi (T'.pl.P n).N u) d := by abel
        rw [hsplit]
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖ΩR • Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ ≤ 3.4 * σ * ‖d‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |ΩR| * ‖Layer.shearCLM (R.xi (T'.pl.P n).N u) d‖ ≤
                |ΩR| * (‖Layer.shearCLM (R.xi (T'.pl.P n).N u)‖ * ‖d‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
            _ ≤ (3.4 * σ) * (1 * ‖d‖) :=
              mul_le_mul hΩR (mul_le_mul_of_nonneg_right hS1 (norm_nonneg _))
                (by positivity) (by positivity)
            _ = 3.4 * σ * ‖d‖ := by ring
        linarith [hrem.trans hremB, h1]
      have hABle : |(T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u)) 1 - (T'.Vlt n u (T'.nodeRel n u)) 1| ≤
          (4 * Gr ^ 2 + 3.4 * σ + 2 * Gr) * ‖d‖ + σ * Ne * G := by
        refine hAB.trans ?_
        rw [hdecomp]
        calc ‖T'.Vlt n u (T'.nodeRel (n + 1) u) - T'.Vlt n u (T'.nodeRel n u) +
              (T'.pl.uL n u (T'.nodeRel (n + 1) u) - T'.pl.uL n u (T'.nodeRel n u)) + T'.vNode n u‖
            ≤ ‖T'.Vlt n u (T'.nodeRel (n + 1) u) - T'.Vlt n u (T'.nodeRel n u)‖ +
              ‖T'.pl.uL n u (T'.nodeRel (n + 1) u) - T'.pl.uL n u (T'.nodeRel n u)‖ +
                ‖T'.vNode n u‖ := norm_add₃_le
          _ ≤ 4 * Gr ^ 2 * ‖d‖ + (3.4 * σ * ‖d‖ + 2 * Gr * ‖d‖) + σ * Ne * G :=
            add_le_add (add_le_add hii hiii) hvel'
          _ = (4 * Gr ^ 2 + 3.4 * σ + 2 * Gr) * ‖d‖ + σ * Ne * G := by ring
      have hX : |(T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u)) 1 - (T'.Vlt n u (T'.nodeRel n u)) 1| +
          |(T'.Vlt n u (T'.nodeRel n u)) 1 / (g.r₀ + (T'.node n u) 1)| * |g.r₀ + (T'.node n u) 1 -
              (g.r₀ + (T'.node (n + 1) u) 1)| ≤
          (7 * G + 5 * σ) * G ^ 2 * Ne := by
        have h2 : |(T'.Vlt n u (T'.nodeRel n u)) 1 / (g.r₀ + (T'.node n u) 1)| * |g.r₀ +
            (T'.node n u) 1 - (g.r₀ + (T'.node (n + 1) u) 1)| ≤
            Gr * (Ne * G) := mul_le_mul hμn (hrdiff.trans hd) (abs_nonneg _) hGr0.le
        have hc0 : 0 ≤ 4 * Gr ^ 2 + 3.4 * σ + 2 * Gr := by have := sq_nonneg Gr; linarith
        have h1 : |(T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u)) 1 - (T'.Vlt n u (T'.nodeRel n u)) 1| ≤
            (4 * Gr ^ 2 + 3.4 * σ + 2 * Gr) * (Ne * G) + σ * Ne * G :=
          hABle.trans (add_le_add (mul_le_mul_of_nonneg_left hd hc0) le_rfl)
        have hGr2 : Gr ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hGr0.le hGrG 2
        have hGG : G ≤ G ^ 2 := by nlinarith [hG1]
        have hNG0' : 0 ≤ Ne * G := mul_nonneg hNe0 hG0.le
        calc |(T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u)) 1 - (T'.Vlt n u (T'.nodeRel n u)) 1| +
              |(T'.Vlt n u (T'.nodeRel n u)) 1 / (g.r₀ + (T'.node n u) 1)| * |g.r₀ +
                  (T'.node n u) 1 - (g.r₀ + (T'.node (n + 1) u) 1)|
            ≤ (4 * Gr ^ 2 + 3.4 * σ + 2 * Gr) * (Ne * G) + σ * Ne * G + Gr * (Ne * G) :=
                add_le_add h1 h2
          _ = (Ne * G) * (4 * Gr ^ 2 + 3 * Gr) + σ * (Ne * G) * 4.4 := by ring
          _ ≤ (Ne * G) * (7 * G ^ 2) + σ * (Ne * G) * (5 * G) :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith [hGr2, hGrG, hGG]) hNG0')
                (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hσ0 hNG0'))
          _ = (7 * G + 5 * σ) * G ^ 2 * Ne := by ring
      calc (|(T'.Vlt (n + 1) u (T'.nodeRel (n + 1) u)) 1 - (T'.Vlt n u (T'.nodeRel n u)) 1| +
            |(T'.Vlt n u (T'.nodeRel n u)) 1 / (g.r₀ + (T'.node n u) 1)| * |g.r₀ + (T'.node n u) 1 -
                (g.r₀ + (T'.node (n + 1) u) 1)|) /
            (g.r₀ + (T'.node (n + 1) u) 1)
          ≤ ((7 * G + 5 * σ) * G ^ 2 * Ne) / (g.r₀ / 2) :=
              div_le_div₀ (by positivity) hX (by positivity) hrm
        _ = Rt := by rw [hRtdef]; field_simp
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T'.pl.tIn (n + 1))
        (b := t) (C := Rt)
      (f := fun u ↦ |(T'.nbg (n + 1) t).mu u - (T'.nbg n t).mu u|) (fun x hx ↦ by
        rw [uIoc_of_le hlt.le] at hx
        rw [Real.norm_eq_abs, abs_abs]; exact hpt x hx)
    have hnn : 0 ≤ ∫ u in T'.pl.tIn (n + 1)..t, |(T'.nbg (n + 1) t).mu u - (T'.nbg n t).mu u| :=
      intervalIntegral.integral_nonneg hlt.le (fun u _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - T'.pl.tIn (n + 1))] at hb
    have hage' : t - T'.pl.tIn (n + 1) ≤ 2.4 / σ' := by
      have := hage (n + 1) hm2 hmk; rw [show n + 1 - 2 = n - 1 by omega] at this; linarith
    calc ∫ u in T'.pl.tIn (n + 1)..t, |(T'.nbg (n + 1) t).mu u - (T'.nbg n t).mu u| ≤
          Rt * (t - T'.pl.tIn (n + 1)) := hb
      _ ≤ Rt * (2.4 / σ') := mul_le_mul_of_nonneg_left hage' hRt0
      _ = ((2.4 / σ') * ((1 / g.r₀) * (G ^ 2 * Ne))) * (2 * (7 * G + 5 * σ)) := by rw [hRtdef]; ring
      _ ≤ ((2.4 / σ') * ((1 / g.r₀) * (G ^ 2 * Ne))) * (120 * (σ + G)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hG1, hσ0]) (by positivity)
      _ = 2 * ((2.4 / σ') * (60 / g.r₀) * (σ + G) * Ne * G ^ 2) := by ring
  · obtain ⟨hRt, hCt⟩ := hrec t ht
    have hLn0 : T'.Lnode0 Cn 0 t := hCt.2.2.2.2.1
    have hLn1 : T'.Lnode Cn 1 (T'.pl.tIn 1) t := hCt.2.1 1 le_rfl hk
    have hLj1 : T'.Ljets Cn 1 (T'.pl.tIn 1) t := hCt.2.2.2.1 1 le_rfl (by omega) (Or.inl hk)
    obtain ⟨R, _, _, Kc', hRec, -, εr, -, _⟩ := (hRt.2.2.1 1 le_rfl hk).1
    obtain ⟨_, -, hP1e, hN1e, -, -, -, -, -⟩ := hsc 1 hk
    obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic 1 1 le_rfl le_rfl hk
    rw [← hP1e] at hβ0 hβ1
    have hNP : T'.pl.N 1 = (T'.pl.P 1).N := by rfl
    have hNpos : 0 < T'.pl.N 1 := by rw [hNP]; unfold Layer.LayerParams.N; exact Real.exp_pos _
    set N := T'.pl.N 1
    set G := T'.gaugeL Cn 1
    set Gr := T'.gaugeL Cr 1
    set L := Real.log N with hLdef
    set Ne := N ^ (-2 + 2 * T'.betaL 1) with hNedef
    have hβL : T'.betaL 1 = (T'.pl.P 1).β := rfl
    have hGr1 : 1 ≤ Gr := (hP1 1 le_rfl hk).1
    have hGrG : Gr ≤ G := (hP1 1 le_rfl hk).2
    have hG1 : 1 ≤ G := hGr1.trans hGrG
    have hG0 : 0 < G := by linarith
    have hGr0 : 0 < Gr := by linarith
    have hN1 : 1 ≤ N := by
      rw [hNP]; have := Real.add_one_le_exp (1 : ℝ); linarith [hRec.gauge.N_ge]
    have hNe0 : 0 ≤ Ne := Real.rpow_nonneg hNpos.le _
    have hNe1 : Ne ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by rw [hβL]; linarith)
    have hNeG : Ne * G ≤ N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) := hgap 1 le_rfl hk
    have hGq : G ≤ N ^ ((T'.pl.P 1).β / 4) := by
      have hsplit : N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) = Ne * N ^ ((T'.pl.P 1).β / 4) := by
        rw [hNedef, hβL, ← Real.rpow_add hNpos]; congr 1; ring
      have hNe0' : 0 < Ne := Real.rpow_pos_of_pos hNpos _
      exact le_of_mul_le_mul_left (by rw [← hsplit]; exact hNeG) hNe0'
    have hbase' : T'.pl.base = T.pl.base := hbase
    have hL158 : 158 ≤ L := by
      have h1 : T.pl.base.N0 ≤ Real.log (T.pl.N 1) := hD.basesmall.1
      rw [← hN1e, ← hbase'] at h1
      have h2 : Real.sqrt (κc * T'.pl.base.A0) / 2 ≤ T'.pl.base.N0 := hB'.N0_ge
      have h3 : κc * T'.pl.base.A0 = 1e5 := hB'.normalisation
      rw [h3] at h2
      have h4 : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega
      linarith
    have hL0 : 0 ≤ L := by linarith
    have hN16 : 16 ≤ N := by
      have h1 : Real.exp L = N := by rw [hLdef]; exact Real.exp_log hNpos
      have h2 := Real.add_one_le_exp L
      linarith
    have htIn1 : T'.pl.tIn 1 = 0 := by rw [htInS 0, ht' 0 (Nat.zero_le _), hSR.t_zero]
    have htkpos : 0 < T.pl.t k := by
      have := hSR.t_mono (show (0 : ℕ) ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
        (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
      rw [hSR.t_zero] at this; exact this
    have hlt : T'.pl.tIn 1 < t := by rw [htIn1]; exact htkpos.trans_le ht.1
    have ht1 : t ≤ t₁ := ht.2
    have htL : t ≤ 2 * L := ht1.trans hera1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, -, -⟩ := hrun
    obtain ⟨hηc, hst⟩ := hsteer
    have hr4 : 4 ≤ g.r₀ := g.four_le_r₀
    have hM1 : 1 ≤ (T'.pl.P 1).M := by
      unfold Layer.LayerParams.M
      exact Nat.one_le_ceil_iff.2 (by have := (T'.pl.P 1).β_pos; positivity)
    have h16 : 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) ≤ 1 := by
      have hG3 : Gr ^ 3 ≤ N ^ (3 * ((T'.pl.P 1).β / 4)) := by
        calc Gr ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hGr0.le hGrG 3
          _ ≤ (N ^ ((T'.pl.P 1).β / 4)) ^ 3 := pow_le_pow_left₀ hG0.le hGq 3
          _ = N ^ (3 * ((T'.pl.P 1).β / 4)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num; ring_nf
      have hprod : N ^ (3 * ((T'.pl.P 1).β / 4)) * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) ≤
          N ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hinv : N ^ (-(1 : ℝ)) = N⁻¹ := Real.rpow_neg_one N
      have hinv16 : N⁻¹ ≤ 1 / 16 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hN16
      have hNe' : 0 ≤ N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) := Real.rpow_nonneg hNpos.le _
      calc 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) ≤
            16 * (N ^ (3 * ((T'.pl.P 1).β / 4)) * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG3 hNe') (by norm_num)
        _ ≤ 16 * (1 / 16) := mul_le_mul_of_nonneg_left (hprod.trans (hinv ▸ hinv16)) (by norm_num)
        _ = 1 := by norm_num
    have h2e5 : 2e5 * L * (Ne * G ^ 2) ≤ 1 := by
      have h1 : Ne * G ^ 2 ≤ N ^ (-(1 : ℝ)) := by
        have hG2 : G ^ 2 ≤ N ^ ((T'.pl.P 1).β / 2) := by
          rw [pow_two, show (T'.pl.P 1).β / 2 = (T'.pl.P 1).β / 4 +
              (T'.pl.P 1).β / 4 by ring, Real.rpow_add hNpos]
          exact mul_le_mul hGq hGq hG0.le (Real.rpow_nonneg hNpos.le _)
        calc Ne * G ^ 2 ≤ Ne * N ^ ((T'.pl.P 1).β / 2) := mul_le_mul_of_nonneg_left hG2 hNe0
          _ = N ^ (-2 + 2 * T'.betaL 1 + (T'.pl.P 1).β / 2) := by rw [hNedef, ← Real.rpow_add hNpos]
          _ ≤ N ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hβL]; linarith [hβ1])
      rw [Real.rpow_neg_one] at h1
      have hN : Real.exp L = N := by rw [hLdef]; exact Real.exp_log hNpos
      have h6 : (L / 6) ^ 6 ≤ N := by
        rw [← hN, show Real.exp L = Real.exp (L / 6) ^ 6 by rw [← Real.exp_nat_mul]; congr 1; ring]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L / 6)]) 6
      have hL5 : (158 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL158 5
      have hc : (2e5 : ℝ) ≤ 158 ^ 5 / 46656 := by norm_num
      have h2 : 2e5 * L ≤ N := by
        calc 2e5 * L ≤ (158 ^ 5 / 46656) * L := mul_le_mul_of_nonneg_right hc hL0
          _ = 158 ^ 5 * L / 46656 := by ring
          _ ≤ L ^ 5 * L / 46656 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL5 hL0) (by norm_num)
          _ = (L / 6) ^ 6 := by ring
          _ ≤ N := h6
      calc 2e5 * L * (Ne * G ^ 2) ≤ 2e5 * L * N⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 := by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h2 hNpos.le
    set Rt : ℝ := (1 / 2) * ((5 * G + 27 + L) * (G * Ne)) with hRtdef
    have hRt0 : 0 ≤ Rt := by positivity
    have hpt : ∀ u ∈ Ioc (T'.pl.tIn 1) t, |(T'.nbg 1 t).mu u| ≤ Rt := by
      intro u hu
      have hum : u ∈ Icc (T'.pl.tIn 1) t := ⟨hu.1.le, hu.2⟩
      have hu0 : 0 ≤ u := by rw [← htIn1]; exact hu.1.le
      have hu0' : u ∈ Icc (0 : ℝ) t := ⟨hu0, hu.2⟩
      have hut1 : u ≤ t₁ := hu.2.trans ht1
      have hu0t1 : u ∈ Icc (0 : ℝ) t₁ := ⟨hu0, hut1⟩
      rw [mu_diff_along_aux_mu T' k 1 (by omega) t₁ t hNK (htIn0 1 (by omega)) hlt ht1 u hum]
      have hr1 : g.r₀ / 2 ≤ g.r₀ + (T'.node 1 u) 1 := hden 1 (by omega) u ⟨hum.1, hut1⟩
      have hr10 : 0 < g.r₀ + (T'.node 1 u) 1 := by linarith
      have hA : |(T'.Vlt 1 u (T'.nodeRel 1 u)) 1| ≤ ‖T'.Vlt 1 u (T'.nodeRel 1 u)‖ := by
        have := PiLp.norm_apply_le (T'.Vlt 1 u (T'.nodeRel 1 u)) 1; rwa [Real.norm_eq_abs] at this
      set d : R2 := T'.sepVec 0 u with hddef
      have hd : ‖d‖ ≤ 2 * (Ne * G) := by
        have h := hLn0.sep u hu0' (by rw [htIn1]; exact hu0); nlinarith [mul_nonneg hNe0 hG0.le]
      have hdist0 : ‖T'.nodeRel 0 u‖ ≤ 2 * (Ne * G) := by have := hLn0.dist u hu0'; linarith
      have hdist1 : ‖T'.nodeRel 1 u‖ ≤ Ne * G := hLn1.dist u hum
      have hnR1 : T'.nodeRel 1 u = T'.nodeRel 0 u + d := by
        simp only [hddef, TowerData.nodeRel, TowerData.sepVec]; abel
      have hV1 : ∀ x, T'.Vlt 1 u x = T'.vStS u x + T'.pl.uL 0 u x := fun x ↦ by
        simp only [TowerData.Vlt, Finset.sum_range_one]
      have hdecomp : T'.Vlt 1 u (T'.nodeRel 1 u) =
          (T'.Vlt 1 u (T'.nodeRel 1 u) - T'.Vlt 1 u (T'.nodeRel 0 u)) + T'.vStS u (T'.nodeRel 0 u) +
            T'.vNode 0 u := by
        rw [hV1 (T'.nodeRel 0 u)]; unfold TowerData.vNode; abel
      have hball : ∀ x : R2, ‖x‖ ≤ 2 * (Ne * G) →
          x ∈ Metric.closedBall (0 : R2) (2 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) := by
        intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hC2u := hC2 1 le_rfl hk u ⟨hum.1, hut1⟩
      have hdiff0 : DifferentiableAt ℝ (T'.Vlt 1 u) 0 :=
        (hC2u 0 (Metric.mem_closedBall_self (by positivity))).1
      have hgrad0 : ‖fderiv ℝ (T'.Vlt 1 u) 0‖ ≤ 2 * G := by
        have hcoord : ∀ i : Fin 2,
            ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ).comp (fderiv ℝ (T'.Vlt 1 u) 0)‖ ≤ G := by
          intro i
          have hv := hLj1.vel u hum 1 hM1 i
          have hVt : (fun x ↦ T'.Vtil 1 u x i) = fun x ↦
              (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (T'.Vlt 1 u x) - T'.xcDot u i := by
            rfl
          have hfd : HasFDerivAt (fun x ↦ T'.Vtil 1 u x i)
              ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).comp (fderiv ℝ (T'.Vlt 1 u) 0)) 0 := by
            rw [hVt]
            exact (((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt).comp
                (0 : R2) hdiff0.hasFDerivAt).sub_const _
          have e2 : ‖fderiv ℝ (fun x ↦ T'.Vtil 1 u x i) 0‖ =
              ‖iteratedFDeriv ℝ 1 (fun x ↦ T'.Vtil 1 u x i) 0‖ := by
            norm_num
          rw [← hfd.fderiv, e2]; exact hv
        exact (mu_diff_along_aux_opnorm _).trans (by linarith [hcoord 0, hcoord 1])
      have hLip : ∀ z ∈ Metric.closedBall (0 : R2) (2 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β)),
          DifferentiableAt ℝ (T'.Vlt 1 u) z ∧ ‖fderiv ℝ (T'.Vlt 1 u) z‖ ≤ 2 * G + 1 := by
        intro z hz
        refine ⟨(hC2u z hz).1, ?_⟩
        have hvar := mu_diff_along_aux_mvt2 (T'.Vlt 1 u) _ (8 * Gr ^ 3) (by positivity) z
          (fun w hw ↦ ⟨(hC2u w hw).2.1, (hC2u w hw).2.2.2⟩) hz
        have hz' : ‖z‖ ≤ 2 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) := by
          rwa [Metric.mem_closedBall, dist_zero_right] at hz
        have h1 : ‖fderiv ℝ (T'.Vlt 1 u) z‖ ≤ ‖fderiv ℝ (T'.Vlt 1 u) 0‖ + ‖fderiv ℝ (T'.Vlt 1 u) z -
            fderiv ℝ (T'.Vlt 1 u) 0‖ := by
          have := norm_add_le (fderiv ℝ (T'.Vlt 1 u) 0) (fderiv ℝ (T'.Vlt 1 u) z -
              fderiv ℝ (T'.Vlt 1 u) 0)
          rwa [add_sub_cancel] at this
        have h2 : 8 * Gr ^ 3 * ‖z‖ ≤ 1 := by
          calc 8 * Gr ^ 3 * ‖z‖ ≤ 8 * Gr ^ 3 *
                (2 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) := mul_le_mul_of_nonneg_left hz'
                (by positivity)
            _ = 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β) := by ring
            _ ≤ 1 := h16
        linarith [hvar]
      have hxa : T'.nodeRel 0 u ∈
          Metric.closedBall (0 : R2) (2 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) := hball _ hdist0
      have hxb : T'.nodeRel 1 u ∈
          Metric.closedBall (0 : R2) (2 * N ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) :=
        hball _ (by linarith [mul_nonneg hNe0 hG0.le])
      have hmvt : ‖T'.Vlt 1 u (T'.nodeRel 1 u) - T'.Vlt 1 u (T'.nodeRel 0 u)‖ ≤
          (2 * G + 1) * ‖d‖ := by
        have h := mu_diff_along_aux_mvt (T'.Vlt 1 u) _ (2 * G + 1) (T'.nodeRel 0 u)
            (T'.nodeRel 1 u) hLip hxa hxb
        have hdd : T'.nodeRel 1 u - T'.nodeRel 0 u = d := by rw [hnR1, add_sub_cancel_left]
        rw [hdd] at h; exact h
      have hvst : ‖T'.vStS u (T'.nodeRel 0 u)‖ ≤ 12 * ‖T'.nodeRel 0 u‖ := by
        have hxc2 : ‖T'.xc u‖ ≤ g.r₀ / 2 := by
          have := hreg.siteOK u hu0t1; linarith [g.R₀_le, g.r₀_pos]
        obtain ⟨hpd, hv, hrc, hrad, _⟩ :=
          ReducedSystem.pd_PsiSt_near_node g η hηc T'.xc T'.pl.ψ u hxc2
        have hvSt : T'.vSt u = ReducedSystem.vSt g η T'.xc T'.pl.ψ u := (hst u hu0t1).1
        have hnRdef : T'.node 0 u - T'.xc u = T'.nodeRel 0 u := rfl
        have hcore : ‖T'.node 0 u - T'.xc u‖ ≤ g.R₀ / 2 := by
          rw [hnRdef]; linarith [hdist0, hcore0, g.R₀_pos]
        have hy : T'.xc u + T'.nodeRel 0 u = T'.node 0 u := by unfold TowerData.nodeRel; abel
        have hψ1 : |deriv T'.pl.ψ u| ≤ 1 := hψdot u hu0t1
        have hradle : g.r₀ / 4 ≤ g.rad (T'.node 0 u) := hrad _ hcore
        have hradpos : 0 < g.rad (T'.node 0 u) := lt_of_lt_of_le (by linarith) hradle
        have hrcle : g.rc T'.xc u ≤ 3 / 2 * g.r₀ := by
          have h1 : |T'.xc u 1| ≤ ‖T'.xc u‖ := by
            have := PiLp.norm_apply_le (T'.xc u) 1; rwa [Real.norm_eq_abs] at this
          have hrceq : g.rc T'.xc u = g.r₀ + (T'.xc u) 1 := rfl
          rw [hrceq]
          have := (abs_le.mp (h1.trans hxc2)).2; linarith
        have hrc0 : 0 ≤ g.rc T'.xc u := by linarith
        have hpdi : ∀ j : Fin 2, |pd j (ReducedSystem.PsiSt g η T'.xc T'.pl.ψ u) (T'.node 0 u)| ≤
            3 / 2 * g.r₀ * ‖T'.nodeRel 0 u‖ := by
          intro j
          rw [hpd _ hcore j, abs_mul, abs_mul, abs_neg, abs_of_nonneg hrc0]
          have hj : |(T'.node 0 u - T'.xc u) j| ≤ ‖T'.nodeRel 0 u‖ := by
            rw [hnRdef]
            have := PiLp.norm_apply_le (T'.nodeRel 0 u) j
            rw [Real.norm_eq_abs] at this
            exact this
          calc |deriv T'.pl.ψ u| * g.rc T'.xc u * |(T'.node 0 u - T'.xc u) j| ≤
                1 * (3 / 2 * g.r₀) * ‖T'.nodeRel 0 u‖ :=
                mul_le_mul (mul_le_mul hψ1 hrcle hrc0 zero_le_one) hj (abs_nonneg _) (by positivity)
            _ = 3 / 2 * g.r₀ * ‖T'.nodeRel 0 u‖ := by ring
        have hinv : (g.rad (T'.node 0 u))⁻¹ ≤ 4 / g.r₀ := by
          rw [inv_eq_one_div, div_le_div_iff₀ hradpos (by linarith)]; linarith
        have hinv0 : 0 ≤ (g.rad (T'.node 0 u))⁻¹ := inv_nonneg.2 hradpos.le
        have hV : T'.vStS u (T'.nodeRel 0 u) =
            ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 0 u) := by
          unfold TowerData.vStS; rw [hy, hvSt]
        have h60 : (4 / g.r₀) * (3 / 2 * g.r₀ * ‖T'.nodeRel 0 u‖) = 6 * ‖T'.nodeRel 0 u‖ := by
          field_simp; ring
        have hc0 : |(ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 0 u)) 0| ≤
            6 * ‖T'.nodeRel 0 u‖ := by
          rw [(hv (T'.node 0 u)).1, abs_mul, abs_of_nonneg hinv0, ← h60]
          exact mul_le_mul hinv (hpdi 1) (abs_nonneg _) (by positivity)
        have hc1 : |(ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 0 u)) 1| ≤
            6 * ‖T'.nodeRel 0 u‖ := by
          rw [(hv (T'.node 0 u)).2, abs_neg, abs_mul, abs_of_nonneg hinv0, ← h60]
          exact mul_le_mul hinv (hpdi 0) (abs_nonneg _) (by positivity)
        rw [hV]; exact (BoussinesqBlowup.norm_le_abs_add_abs _).trans (by linarith)
      have hv0 : ‖T'.vNode 0 u‖ ≤ L * (Ne * G) := by
        have h1 := hLn0.vel u hu0'
        have hOm : |T'.pl.Om0 u| ≤ 2e5 * L := by
          have h := mu_diff_along_aux_Om0 T' hκ u hu0
          rw [hB'.normalisation] at h
          linarith
        have h4 : N ^ (-4 + 4 * T'.betaL 1) = Ne * Ne := by
          rw [hNedef, ← Real.rpow_add hNpos]; congr 1; ring
        rw [h4] at h1
        calc ‖T'.vNode 0 u‖ ≤ |T'.pl.Om0 u| * (Ne * Ne * G ^ 3) := h1
          _ ≤ (2e5 * L) * (Ne * Ne * G ^ 3) := mul_le_mul_of_nonneg_right hOm (by positivity)
          _ = (2e5 * L * (Ne * G ^ 2)) * (Ne * G) := by ring
          _ ≤ 1 * (Ne * G) := mul_le_mul_of_nonneg_right h2e5 (by positivity)
          _ ≤ L * (Ne * G) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hxdot : ‖T'.Vlt 1 u (T'.nodeRel 1 u)‖ ≤ (5 * G + 27 + L) * (G * Ne) := by
        rw [hdecomp]
        calc ‖T'.Vlt 1 u (T'.nodeRel 1 u) - T'.Vlt 1 u (T'.nodeRel 0 u) +
              T'.vStS u (T'.nodeRel 0 u) + T'.vNode 0 u‖
            ≤ ‖T'.Vlt 1 u (T'.nodeRel 1 u) - T'.Vlt 1 u (T'.nodeRel 0 u)‖ +
              ‖T'.vStS u (T'.nodeRel 0 u)‖ + ‖T'.vNode 0 u‖ :=
              norm_add₃_le
          _ ≤ (2 * G + 1) * (2 * (Ne * G)) + 12 * (2 * (Ne * G)) + L * (Ne * G) :=
              add_le_add (add_le_add (hmvt.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
                (hvst.trans (by linarith))) hv0
          _ = (4 * G + 26 + L) * (G * Ne) := by ring
          _ ≤ (5 * G + 27 + L) * (G * Ne) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hG0.le hNe0)
      calc |(T'.Vlt 1 u (T'.nodeRel 1 u)) 1 / (g.r₀ + (T'.node 1 u) 1)|
          = |(T'.Vlt 1 u (T'.nodeRel 1 u)) 1| / (g.r₀ + (T'.node 1 u) 1) := by
            rw [abs_div, abs_of_pos hr10]
        _ ≤ ((5 * G + 27 + L) * (G * Ne)) / (g.r₀ / 2) :=
          div_le_div₀ (by positivity) (hA.trans hxdot) (by positivity) hr1
        _ = (2 / g.r₀) * ((5 * G + 27 + L) * (G * Ne)) := by field_simp
        _ ≤ (1 / 2) * ((5 * G + 27 + L) * (G * Ne)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ hr0]; linarith
        _ = Rt := by rw [hRtdef]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T'.pl.tIn 1)
        (b := t) (C := Rt)
      (f := fun u ↦ |(T'.nbg 1 t).mu u|) (fun x hx ↦ by
        rw [uIoc_of_le hlt.le] at hx
        rw [Real.norm_eq_abs, abs_abs]; exact hpt x hx)
    have hnn : 0 ≤ ∫ u in T'.pl.tIn 1..t, |(T'.nbg 1 t).mu u| :=
      intervalIntegral.integral_nonneg hlt.le (fun u _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - T'.pl.tIn 1)] at hb
    have hGL1 : L ≤ G * L := by have h := mul_le_mul_of_nonneg_right hG1 hL0; rwa [one_mul] at h
    have hGL2 : G * 158 ≤ G * L := mul_le_mul_of_nonneg_left hL158 hG0.le
    have h100 : 5 * G + 27 + L ≤ 100 * G * L := by linarith
    calc ∫ u in T'.pl.tIn 1..t, |(T'.nbg 1 t).mu u| ≤ Rt * (t - T'.pl.tIn 1) := hb
      _ ≤ Rt * (2 * L) := mul_le_mul_of_nonneg_left (by rw [htIn1, sub_zero]; exact htL) hRt0
      _ = (G * Ne * L) * (5 * G + 27 + L) := by rw [hRtdef]; ring
      _ ≤ (G * Ne * L) * (100 * G * L) := mul_le_mul_of_nonneg_left h100 (by positivity)
      _ = 2 * (50 * Ne * G ^ 2 * L ^ 2) := by ring

end Chain
end Tower
end EulerBlowup.Ring
