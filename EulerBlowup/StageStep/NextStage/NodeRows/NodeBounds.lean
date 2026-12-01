/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode

public import EulerBlowup.StageStep.NextStage.RecipeRow
import CAS.CEGA

/-!
# Rows 2 and 11

Row 2, the deformation and stretch bounds of every layer (`pdeR_row2_H2`), and row 11, the node
bounds of the older layers (`pdeR_row11_Lnode`, `pdeR_row11_Lnode_parked`), in a row context. Row
11 for a parked layer uses `C^2` bounds of the background near the node from its stage PDE row
(`pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2_at`) and a small centre speed; the base layer gets
the jet bound `LjetsBase` (`pdeR_row11_Lnode_s_pot_6_aux_LjetsBase_at`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- Row 2: in a row context layer `m` satisfies the deformation and stretch bounds `H2m` at `ts`. -/
theorem pdeR_row2_H2 (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m) :
    T'.pl.H2m m ts := by
  exact (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).1.2.2.2.1 m hm1 h.hm

/-- The wave vector of a kinematic layer is dual transported by the derivative fields of its node
backgrounds. -/
private theorem pdeR_row11_Lnode_parked_s_pot_6_aux_dual {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (m : ℕ)
    (ts : ℝ) (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts)) (hKin : T'.IsKinOnRing m ts R)
    (hwf : (T'.nbg m ts).WellFormed) :
    Tower.IsDualTransported (fun u ↦ (T'.nbg m u).D u) (Icc (T'.pl.tIn m) ts) (T'.pl.xi m) :=
  (K1_xiN_transport_ring T' m ts R hKin hwf).2.1

/-- Along a regular run the layer velocity `vLayer` at the origin is continuous on the life of layer
`m`. -/
private theorem pdeR_row11_Lnode_parked_s_pot_6_aux_cont {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr : ℝ → ℝ) (T' : TowerData g κc Pr) (k m : ℕ)
    (hmk : m ≤ k + 1)
    (t₁ ts : ℝ) (hts : ts ≤ t₁) (hreg : T'.RunRegular k t₁)
    (hsz : T'.StageSizesAtRing K hK χ₀ hχ Cr m ts)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts)) (hKin : T'.IsKinOnRing m ts R) :
    ContinuousOn (fun u ↦ Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ u 0)
      (Icc (T'.pl.tIn m) ts) := by
  obtain ⟨R₀, hKin₀, tv, -, -, -, -, -, hu, -⟩ := hsz
  have hcg := layerR_congr_of_isKinOnRing K T' m ts (T'.pl.N (m - 1)) χ₀ R₀ R hKin₀ hKin
  have hid : ∀ u ∈ Icc (T'.pl.tIn m) ts,
      Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ u 0 = T'.pl.uL m u (T'.nodeRel m u) := by
    intro u hu'
    rw [hu u hu', sub_self]
    exact ((hcg u hu' 0).2.2.1).symm
  have h0 : 0 ≤ T'.pl.tIn m := hreg.tIn_nonneg m hmk
  have hI : Icc (T'.pl.tIn m) ts ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc_right hts
  have hI0 : Icc (T'.pl.tIn m) ts ⊆ Icc 0 t₁ := fun u hu' ↦ ⟨h0.trans hu'.1, hu'.2.trans hts⟩
  have hnr : ContinuousOn (fun u ↦ T'.nodeRel m u) (Icc (T'.pl.tIn m) ts) := by
    unfold TowerData.nodeRel
    exact ((hreg.nodes m hmk).continuousOn.mono hI).sub (hreg.site.continuousOn.mono hI0)
  have hpair : ContinuousOn (fun u ↦ ((u, T'.nodeRel m u) : ℝ × R2)) (Icc (T'.pl.tIn m) ts) :=
    continuousOn_id.prodMk hnr
  have hmaps : MapsTo (fun u ↦ ((u, T'.nodeRel m u) : ℝ × R2)) (Icc (T'.pl.tIn m) ts)
      {z : ℝ × R2 | z.1 ∈ Icc (T'.pl.tIn m) t₁ ∧ z.2 ∈ Layer.halfPlaneN g (T'.xc z.1)} := by
    intro u hu'
    refine ⟨hI hu', ?_⟩
    obtain ⟨-, hball, -, -⟩ :=
      Layer.isOpen_halfPlaneN_radN_ne_zero g (T'.xc u) (hreg.siteOK u (hI0 hu'))
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hreg.nodesOK m hmk u (hI hu')
    have h2 := hreg.siteOK u (hI0 hu')
    have hR := g.R₀_pos
    calc ‖T'.nodeRel m u‖ = ‖T'.node m u - T'.xc u‖ := rfl
      _ ≤ ‖T'.node m u‖ + ‖T'.xc u‖ := norm_sub_le _ _
      _ ≤ 2 * g.R₀ := by linarith
  have hcomp : ContinuousOn (fun u ↦ T'.pl.uL m u (T'.nodeRel m u)) (Icc (T'.pl.tIn m) ts) :=
    (hreg.uL m hmk).continuousOn.comp hpair hmaps
  exact hcomp.congr (fun u hu' ↦ hid u hu')

/-- In a row context the centre speed is at most `16 N 1 ^ (-2 + 2 betaL 1) gaugeL Cn 1²` on
`[0, ts]`. -/
private theorem pdeR_row11_Lnode_parked_s_pot_6_aux_xcDot_Cn {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {K : KOp} {hK : Ring3D.KaxiFacts g.r₀ K}
    {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ}
    {NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T T' : TowerData g κc Pr} {k : ℕ} {βnext Λnext aPrevNext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme}
    {t₁ ts : ℝ} {m : ℕ}
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b
      T T' k βnext Λnext aPrevNext c t₁ ts m) :
    ∀ u ∈ Icc 0 ts, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 := by
  have hD := h.hyps
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
  have hβpos : 0 < (T'.pl.P 1).β := (T'.pl.P 1).β_pos
  have hβle : (T'.pl.P 1).β ≤ 1 / 80 := (T'.pl.P 1).β_le
  have hlog : 1 ≤ Real.log (T'.pl.N 1) := by linarith [h.logN4 1 le_rfl (by omega)]
  have hEn0 : 0 ≤ En (T'.pl.P 1).β := by
    have h1 := hD.cg _ hβpos hβle
    have h2 := hD.cd _ hβpos hβle
    have : (0 : ℝ) < 8 / (T'.pl.P 1).β := by positivity
    linarith [h2.1, h2.2]
  have hNeq : (T'.pl.P 1).N = T'.pl.N 1 := by simp [Tower.TowerData.N]
  have hG0 : 0 ≤ T'.gaugeL Cn 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [hNeq]; exact Real.rpow_nonneg
        (by linarith) _
  have hlift : T'.gaugeL (speedLetter En) 1 ≤ T'.gaugeL Cn 1 := by
    have h1 : T'.gaugeL (speedLetter En) 1 ≤ T'.gaugeL (excLetter En) 1 := by
      unfold TowerData.gaugeL Layer.LayerParams.gauge speedLetter excLetter
      rw [hNeq]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
    linarith [h.halfExc]
  have hGs0 : 0 ≤ T'.gaugeL (speedLetter En) 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [hNeq]; exact Real.rpow_nonneg
        (by linarith) _
  have hX0 : 0 ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg
      (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl 1).le _)
  have hsq : T'.gaugeL (speedLetter En) 1 ^ 2 ≤ T'.gaugeL Cn 1 ^ 2 := pow_le_pow_left₀ hGs0 hlift 2
  have hxc : ∀ t', t' ≤ T.pl.t k → T'.xc t' = T.xc t' := hA.site
  have hxcDot : ∀ u, u ≤ T.pl.t k → T'.xcDot u = T.xcDot u := by
    intro u hu
    rcases eq_or_lt_of_le hu with h0 | h0
    · rw [h0]; exact hA.site_deriv
    · unfold Tower.TowerData.xcDot nodeVel
      refine Filter.EventuallyEq.derivWithin_eq ?_ (hxc u hu)
      exact (Filter.eventuallyEq_of_mem (Iic_mem_nhds h0) fun y hy ↦ hxc y hy).filter_mono
          nhdsWithin_le_nhds
  have hβ1 : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hP1]
  have hGL : ∀ C : ℝ → ℝ, T'.gaugeL C 1 = T.gaugeL C 1 := fun C ↦ by
    unfold TowerData.gaugeL; rw [hP1]
  intro u hu
  rcases lt_or_ge u (T.pl.t k) with huk | huk
  · have hs := hD.siteSpeed u ⟨hu.1, huk.le⟩
    rw [← hxcDot u huk.le, ← hN1, ← hβ1, ← hGL] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hsq hX0)
  · obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := h.carried u ⟨huk, hu.2⟩
    exact hsp u ⟨by rw [htk]; exact huk, le_rfl⟩

/-- `C²` bounds of the background near the node from the stage PDE row: if `N m ≥ e²` and the node
offset stays at most 1, then on the ball of radius `2 N m ^ (-2 + 9β/4)` the velocity `Vlt m u` has
gradient at most `4 gaugeL Cx m ²` and Hessian at most `8 gaugeL Cx m ³`. -/
theorem pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2 (Cx : ℝ → ℝ) (Tm : TowerData g κc Pr)
    (m : ℕ) (s : ℝ)
    (hPDE : Tm.StagePDEAtRing Cx m s) (hN : Real.exp 2 ≤ Tm.pl.N m)
    (hoff : ∀ u ∈ Icc (Tm.pl.tIn m) s, ‖Tm.nodeRel m u‖ ≤ 1) :
    ∀ u ∈ Icc (Tm.pl.tIn m) s,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * Tm.pl.N m ^ (-2 + 9 / 4 * (Tm.pl.P m).β)),
      DifferentiableAt ℝ (Tm.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (Tm.Vlt m u)) x ∧
      ‖fderiv ℝ (Tm.Vlt m u) x‖ ≤ 4 * Tm.gaugeL Cx m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (Tm.Vlt m u)) x‖ ≤
        8 * Tm.gaugeL Cx m ^ 3 := by
  obtain ⟨R, _, -, Kc, hRH, -, -⟩ := hPDE
  have hP : Kc.P ≤ Tm.gaugeL Cx m := hRH.gauge.P
  have hP0 : 0 ≤ Kc.P := zero_le_one.trans Kc.P_one
  have hNpos : 0 < Tm.pl.N m := (Real.exp_pos 2).trans_le hN
  have hN4 : (4 : ℝ) ≤ Tm.pl.N m := by
    have h : (4 : ℝ) ≤ Real.exp 2 := by cega
    exact h.trans hN
  have hN1 : 1 ≤ Tm.pl.N m := by linarith
  have hρ : Tm.pl.N m ^ (-2 + 9 / 4 * (Tm.pl.P m).β) ≤ 1 / 4 := by
    have hexp : -2 + 9 / 4 * (Tm.pl.P m).β ≤ -1 := by linarith [(Tm.pl.P m).β_le]
    calc Tm.pl.N m ^ (-2 + 9 / 4 * (Tm.pl.P m).β) ≤ Tm.pl.N m ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = (Tm.pl.N m)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 4 := by rw [inv_le_comm₀ hNpos (by norm_num)]; linarith
  have hr4 := g.four_le_r₀
  have hr : ∀ u ∈ Icc (Tm.pl.tIn m) s,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * Tm.pl.N m ^ (-2 + 9 / 4 * (Tm.pl.P m).β)),
      ‖x - Tm.nodeRel m u‖ < 2 ∧ x - Tm.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro u hu x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx2 : ‖x‖ ≤ 1 / 2 := by linarith
    have hd : ‖x - Tm.nodeRel m u‖ < 2 := by
      calc ‖x - Tm.nodeRel m u‖ ≤ ‖x‖ + ‖Tm.nodeRel m u‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 := add_le_add hx2 (hoff u hu)
        _ < 2 := by norm_num
    refine ⟨hd, ?_⟩
    change -(3 * g.r₀ / 4) < (x - Tm.nodeRel m u) 1
    have h1 : |(x - Tm.nodeRel m u) 1| ≤ ‖x - Tm.nodeRel m u‖ := by
      have := PiLp.norm_apply_le (x - Tm.nodeRel m u) 1
      rw [Real.norm_eq_abs] at this; exact this
    have := (abs_le.mp h1).1
    linarith
  intro u hu x hx
  exact olderBackground_C2_near_site_aux_C2 Tm m s hRH hP hP0 hr u hu x hx

/-- `log N ≥ 4` gives `N ≥ e²`. -/
private theorem pdeR_row11_Lnode_parked_s_asm_7_aux_expTwo (N : ℝ) (hN : 0 < N)
    (h4 : 4 ≤ Real.log N) :
    Real.exp 2 ≤ N := by
  have h := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ Real.log N by linarith)
  rwa [Real.exp_log hN] at h

/-- The frequency of every layer `m ≠ 0` is positive. -/
private theorem pdeR_row11_Lnode_parked_s_asm_7_aux_Npos (Tm : TowerData g κc Pr)
    (m : ℕ) (hm : m ≠ 0) :
    0 < Tm.pl.N m := by
  have hN : Tm.pl.N m = (Tm.pl.P m).N := by simp [Tower.TowerData.N, hm]
  rw [hN]; unfold Layer.LayerParams.N; exact Real.exp_pos _

/-- The `C²` bounds near the node for a layer `m ≥ 1` in a row context, from its stage PDE row. -/
private theorem pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2_at
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (hst : T'.StagePDEAtRing Cr m ts) :
    ∀ u ∈ Icc (T'.pl.tIn m) ts,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
        8 * T'.gaugeL Cr m ^ 3 := by
  have hmk : m ≤ k := h.hm
  have hm0 : m ≠ 0 := by omega
  have hPDE : T'.StagePDEAtRing Cr m ts := hst
  have hNpos : 0 < T'.pl.N m := pdeR_row11_Lnode_parked_s_asm_7_aux_Npos T' m hm0
  have hN : Real.exp 2 ≤ T'.pl.N m :=
    pdeR_row11_Lnode_parked_s_asm_7_aux_expTwo _ hNpos (h.logN4 m hm1 (by omega))
  have hN1 : 1 ≤ T'.pl.N m := by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    exact h1.trans hN
  have hLn : T'.Lnode Cn m (T'.pl.tIn m) ts := (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).2.1 m hm1 hmk
  have hA : T.AgreesUpTo T' k := h.run.1
  have hSR := h.hyps.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have hP : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
  have hNm : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
  have habs : AbsExplicitRing (T.pl.P m).β (Cn (T.pl.P m).β) (T.pl.N m) Kc :=
    (h.hyps.absRing m hm1 hmk).2.1
  have h5 : T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    have h1 := habs.abs5R_drift.1
    unfold Tower.gaugeP at h1
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn m hm0, TowerData.betaL, hP, hNm]
    calc T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * Real.log (T.pl.N m) ^ Cn (T.pl.P m).β
        ≤ T.pl.N m ^ (-2 + 9 * (T.pl.P m).β / 4) := h1
      _ = T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by ring_nf
  have hρ : T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤ 1 := by
    have hexp : -2 + 9 / 4 * (T'.pl.P m).β ≤ 0 := by linarith [(T'.pl.P m).β_le]
    calc T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤
          T'.pl.N m ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = 1 := Real.rpow_zero _
  have hoff : ∀ u ∈ Icc (T'.pl.tIn m) ts, ‖T'.nodeRel m u‖ ≤ 1 :=
    fun u hu ↦ ((hLn.dist u hu).trans h5).trans hρ
  exact pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2 Cr T' m ts hPDE hN hoff

/-- For `N ≥ 1`, `β ≤ 1/2` and `N ^ (-β) G ≤ 10⁻⁶`, `16 N ^ (-2 + 2β) G² ≤ 1.6·10⁻¹¹`. -/
private theorem pdeR_row11_Lnode_parked_s_asm_7_aux_speedSmall (N β G : ℝ) (hN : 1 ≤ N)
    (hβ : β ≤ 1 / 2) (hG : 0 ≤ G)
    (h6 : N ^ (-β) * G ≤ 1e-6) : 16 * N ^ (-2 + 2 * β) * G ^ 2 ≤ 1.6e-11 := by
  have hN0 : 0 < N := by linarith
  have hsplit : N ^ (-2 + 2 * β) = N ^ (-2 + 4 * β) * (N ^ (-β)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]; norm_num; ring_nf
  have h1 : N ^ (-2 + 4 * β) ≤ 1 := by
    calc N ^ (-2 + 4 * β) ≤ N ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = 1 := Real.rpow_zero _
  have h0 : 0 ≤ N ^ (-β) * G := mul_nonneg (Real.rpow_nonneg hN0.le _) hG
  have hsq : (N ^ (-β) * G) ^ 2 ≤ 1e-6 ^ 2 := pow_le_pow_left₀ h0 h6 2
  calc 16 * N ^ (-2 + 2 * β) * G ^ 2 =
        16 * (N ^ (-2 + 4 * β) * (N ^ (-β) * G) ^ 2) := by rw [hsplit]; ring
    _ ≤ 16 * (1 * 1e-6 ^ 2) := by gcongr
    _ = 1.6e-11 := by norm_num

/-- A small centre speed keeps the stretching bound `muBar` below `7·10⁻⁹` on the life of layer
`m`. -/
private theorem pdeR_row11_Lnode_parked_s_asm_7_aux_muBar
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hreg : T'.RunRegular k t₁) (hm1 : 1 ≤ m)
    (hxc : ∀ u ∈ Icc (0 : ℝ) ts, ‖T'.xcDot u‖ ≤
      16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2) :
    ∀ u ∈ Icc (T'.pl.tIn m) ts, T'.muBar u ≤ 7e-9 := by
  have hmk : m ≤ k := h.hm
  have hk1 : 1 ≤ k := hm1.trans hmk
  have hA : T.AgreesUpTo T' k := h.run.1
  have hSR := h.hyps.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk1).2.2.1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk1).2.2.2.1
  have hβle : (T'.pl.P 1).β ≤ 1 / 80 := (T'.pl.P 1).β_le
  have hNpos : 0 < T'.pl.N 1 := pdeR_row11_Lnode_parked_s_asm_7_aux_Npos T' 1 one_ne_zero
  have hlog4 : 4 ≤ Real.log (T'.pl.N 1) := h.logN4 1 le_rfl (by omega)
  have hNe : Real.exp 2 ≤ T'.pl.N 1 := pdeR_row11_Lnode_parked_s_asm_7_aux_expTwo _ hNpos hlog4
  have hN1le : 1 ≤ T'.pl.N 1 := by have := Real.add_one_le_exp (2 : ℝ); linarith
  have hGdef : T'.gaugeL Cn 1 = Real.log (T'.pl.N 1) ^ Cn (T'.pl.P 1).β :=
    pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero
  have hGn : 0 ≤ T'.gaugeL Cn 1 := by rw [hGdef]; exact Real.rpow_nonneg (by linarith) _
  have habs : AbsExplicitRing (T.pl.P 1).β (Cn (T.pl.P 1).β) (T.pl.N 1) Kc :=
    (h.hyps.absRing 1 le_rfl hk1).2.1
  have h6 : T'.pl.N 1 ^ (-(T'.pl.P 1).β) * T'.gaugeL Cn 1 ≤ 1e-6 := by
    have h1 := habs.abs5R_drift.2.2.2
    unfold Tower.gaugeP at h1
    rw [hGdef, hN1, hP1]; exact h1
  have hS : 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 ≤ 1.6e-11 := by
    rw [show T'.betaL 1 = (T'.pl.P 1).β from rfl]
    exact pdeR_row11_Lnode_parked_s_asm_7_aux_speedSmall _ _ _ hN1le (by linarith) hGn h6
  have hts1 : ts ≤ t₁ := h.ts_mem.2
  intro u hu
  have htIn0 : 0 ≤ T'.pl.tIn m := hreg.tIn_nonneg m (by omega)
  have hu0 : 0 ≤ u := htIn0.trans hu.1
  have hxcu : ‖T'.xc u‖ ≤ g.R₀ / 2 := hreg.siteOK u ⟨hu0, hu.2.trans hts1⟩
  have hr4 := g.four_le_r₀
  have hR := g.R₀_le
  have hrc : 7 / 2 ≤ T'.rc u := by
    change 7 / 2 ≤ g.r₀ + T'.xc u 1
    have h1 : |T'.xc u 1| ≤ ‖T'.xc u‖ := by
      have := PiLp.norm_apply_le (T'.xc u) 1
      rw [Real.norm_eq_abs] at this; exact this
    have := (abs_le.mp (h1.trans hxcu)).1
    linarith
  have hrcpos : 0 < T'.rc u := by linarith
  have hsp : ‖T'.xcDot u‖ ≤ 1.6e-11 := (hxc u ⟨hu0, hu.2⟩).trans hS
  unfold Tower.TowerData.muBar
  rw [div_le_iff₀ hrcpos]
  nlinarith

/-- Row 11 for a parked layer `1 ≤ m < k`: in a row context the node of layer `m` satisfies
`Lnode En` from its birth to `ts`. -/
theorem pdeR_row11_Lnode_parked (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn
    Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hsz : 1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m ts)
    (hH2 : 1 ≤ m → T'.pl.H2m m ts)
    (hH1c : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧ T.pl.H1m m C (T.pl.t m) ∧
      T.pl.H1m m (1.05 * C) (T.pl.t k))
    (hAflat : 1 ≤ T'.pl.Aflat4 m ∧ T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hNprev : T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hmuS : ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7)
    (hthrκP : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hampwin : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark)
    (hreg : T'.RunRegular k t₁)
    (hγ : ∀ j, 1 ≤ j → j ≤ k → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hlife : ∀ j, 1 ≤ j → j ≤ k → ts - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j))
    (hm1 : 1 ≤ m) (hlt : m < k) :
    T'.Lnode En m (T'.pl.tIn m) ts := by
  have hmk : m ≤ k := hlt.le
  have hm1k : m + 1 ≤ k := hlt
  obtain ⟨hη, ρ, hρ, hf1, hrows, hκ', hCr', hFloor, hThr, hCd13, _, -⟩ := hNR
  have hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd (rowShareExp Cr) Nrow hrows β' ≤ En β' := by
    intro β' h0 h80; rw [← hFloor]; exact h.enFloor β' h0 h80
  have hspec := nodeRows11_parked_spec g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr)
      Nrow hrows En hEn
  have hH2m : T'.pl.H2m m ts := hH2 hm1
  have hst : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m ts :=
    pdeR_row4_interval_form _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hm1 hH2m hH1c
      hAflat hNprev hmuS hthrκP hampwin hreg
  have hpde : T'.StagePDEAtRing Cr m ts := hst
  obtain ⟨R, hKin, _, Kc', hRH, _, hDress⟩ :
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts), T'.IsKinOnRing m ts R ∧
      Layer.AmpBound (T'.pl.P m) R ∧
        ∃ Kc' : Layer.S4Const, Layer.RecipeHyp (T'.pl.P m) R Kc' (T'.pl.N (m - 1))
          (Cr (T'.pl.P m).β) ∧
          Layer.S4GlobalHypRing (T'.nbg m ts) (T'.pl.P m) Kc' ∧ ∃ ε : ℝ, ε ≤ 1e-5 ∧
          Layer.DressHyp R ε := hst
  have hrun := h.run
  have hag : T.AgreesUpTo T' k := hrun.1
  have hSR := h.hyps.state.1
  have hmonoT : ∀ a b', a ≤ b' → b' ≤ k → T.pl.t a ≤ T.pl.t b' := fun a b' hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have htkEq : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have htmEq : T'.pl.t m = T.pl.t m := (hag.pl.times m hmk).1
  have htm1Eq : T'.pl.t (m + 1) = T.pl.t (m + 1) := (hag.pl.times (m + 1) hm1k).1
  have htInEq : T'.pl.tIn m = T.pl.tIn m := (hag.pl.times (m - 1) (by omega)).1
  have hPm : T'.pl.P m = T.pl.P m := (hag.pl.params m hmk).1
  have hPm1 : T'.pl.P (m + 1) = T.pl.P (m + 1) := (hag.pl.params (m + 1) hm1k).1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 (hm1.trans hmk)).1
  have hβpos : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
  have hβle : (T'.pl.P m).β ≤ 1 / 80 := (T'.pl.P m).β_le
  have hm0 : m ≠ 0 := by omega
  have hNm : T'.pl.N m = (T'.pl.P m).N := by simp [Tower.TowerData.N, hm0]
  have hNmT : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, hm0]
  have hNmEq : T'.pl.N m = T.pl.N m := by rw [hNm, hNmT, hPm]
  have hNmpos : 0 < T'.pl.N m := by rw [hNm]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hNm1 : T'.pl.N (m + 1) = (T'.pl.P (m + 1)).N := by simp [Tower.TowerData.N]
  have hNm1T : T.pl.N (m + 1) = (T.pl.P (m + 1)).N := by simp [Tower.TowerData.N]
  have hNm1Eq : T'.pl.N (m + 1) = T.pl.N (m + 1) := by rw [hNm1, hNm1T, hPm1]
  have hNm1pos : 0 < T'.pl.N (m + 1) := by
    rw [hNm1]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hN1eq : T'.pl.N 1 = T.pl.N 1 := by simp [Tower.TowerData.N, hP1]
  have hN1pos : 0 < T.pl.N 1 := by
    simp only [Tower.TowerData.N, one_ne_zero, ↓reduceIte]; exact Real.exp_pos _
  have htIn0 : 0 ≤ T'.pl.tIn m := hreg.tIn_nonneg m (by omega)
  have htIn_tm : T'.pl.tIn m ≤ T'.pl.t m := by
    change T'.pl.t (m - 1) ≤ T'.pl.t m
    rw [htmEq, (hag.pl.times (m - 1) (by omega)).1]; exact hmonoT (m - 1) m (by omega) hmk
  have htm_tk : T'.pl.t m ≤ T'.pl.t k := by rw [htmEq, htkEq]; exact hmonoT m k hmk le_rfl
  have htm1_tk : T'.pl.t (m + 1) ≤ T'.pl.t k := by
    rw [htm1Eq, htkEq]; exact hmonoT (m + 1) k hm1k le_rfl
  have htk_ts : T'.pl.t k ≤ ts := by rw [htkEq]; exact h.ts_mem.1
  have htm_ts : T'.pl.t m ≤ ts := htm_tk.trans htk_ts
  have hts : T'.pl.tIn m ≤ ts := htIn_tm.trans htm_ts
  have htt : T'.pl.tIn m ≤ T'.pl.tIn (m + 1) := htIn_tm
  have ht0 : 0 ≤ T'.pl.t m := htIn0.trans htIn_tm
  have h0t : 0 ≤ T'.pl.tIn (m + 1) := ht0
  have ht0k : 0 ≤ T'.pl.t k := ht0.trans htm_tk
  have hβ : 0 < (T'.pl.P m).β ∧ (T'.pl.P m).β ≤ 1 / 80 := ⟨hβpos, hβle⟩
  have hthrm : nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows En
      (T'.pl.P m).β ≤ T'.pl.N m := by
    rw [← hThr]; exact h.thrEn m hm1 (by omega)
  have hthrm1 : nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows En
      (T'.pl.P (m + 1)).β ≤
      T'.pl.N (m + 1) := by
    rw [← hThr]; exact h.thrEn (m + 1) (by omega) (by omega)
  obtain ⟨_, hAbsCn, -⟩ := h.hyps.absRing m hm1 hmk
  have hGm : T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn m hm0, hNmEq, hPm]
    have hNTpos : 0 < T.pl.N m := by rw [← hNmEq]; exact hNmpos
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNTpos hAbsCn
  obtain ⟨-, hAbs1, -⟩ := h.hyps.absRing 1 le_rfl (hm1.trans hmk)
  have hG1 : T'.gaugeL Cn 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero, hN1eq, hP1]
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hN1pos hAbs1
  have hCrCn : ∀ β, Cr β ≤ Cn β := h.hyps.cn
  have hH2' : ∀ u ∈ Icc (T'.pl.tIn m) ts, T'.pl.H2m m u := by
    intro u hu
    exact ⟨fun s hs v hv ↦ hH2m.1 s ⟨hs.1, hs.2.trans hu.2⟩ v ⟨hv.1, hv.2.trans hu.2⟩, fun v hv ↦
        hH2m.2 v ⟨hv.1, hv.2.trans hu.2⟩⟩
  have hsz' : T'.StageSizesAtRing K hK χ₀ hχ Cr m ts := hsz hm1
  obtain ⟨-, -, -, _, -, -, -, -, -, -, -, -, -, -, hPhiAll, -, -, -, hNK₁, -⟩ := h.run
  have hNK : T'.NodeKinematics k ts :=
    pdeR_row4_interval_form_s_cyl_6_aux_kin_restrict T' k hNK₁ h.ts_mem.2 (ht0k.trans htk_ts)
  have hPhi : ∀ r ∈ Icc (T'.pl.tIn m) ts, ∀ t' ∈ Icc (T'.pl.tIn m) ts,
      IsUnit (T'.pl.Phi m r (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' r = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m r (T'.pl.tIn m))) := by
    intro r hr t' ht'
    have hsub : Icc (T'.pl.tIn m) ts ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc_right h.ts_mem.2
    have h4 := (hPhiAll m hm1 (by omega)).2.2 r (hsub hr) t' (hsub ht')
    exact ⟨h4.1, h4.2.1⟩
  have hdTot : ∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by
    intro u hu
    rcases le_or_gt (T'.pl.t k) u with hku | huk
    · exact (h.carried u ⟨htkEq ▸ hku, hu.2⟩).2.2.2.2.2.2.1
    · have hcar := (h.carried (T.pl.t k) ⟨le_rfl, h.ts_mem.1⟩).2.2.2.2.2.2.1
      refine le_trans ?_ hcar
      have hcont : ContinuousOn (fun x ↦ ‖T'.xcDot x‖) (Icc 0 ts) := hNK.centre_cont.norm
      have hint : IntervalIntegrable (fun x ↦ ‖T'.xcDot x‖) MeasureTheory.volume 0 (T.pl.t k) :=
        (hcont.mono (Icc_subset_Icc_right h.ts_mem.1)).intervalIntegrable_of_Icc (htkEq ▸ ht0k)
      unfold TowerData.dTot
      exact intervalIntegral.integral_mono_interval le_rfl hu.1 (htkEq ▸ huk.le)
        (Filter.Eventually.of_forall fun x ↦ norm_nonneg _) hint
  have htm : T'.pl.t m ≤ T'.pl.tIn (m + 1) := le_rfl
  have hpark : T'.pl.t (m + 1) ≤ ts := htm1_tk.trans htk_ts
  have hlifem : ts - T'.pl.tIn m ≤ 2 * Real.log (T'.pl.N m) := hlife m hm1 hmk
  have hOm : ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, |T'.pl.Omega m u| ≤ 3.3 * T'.pl.sigmaFlat m := by
    intro u hu
    have hcar := (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).1
    have hL := ((hcar.1).2.2.1 m hm1 hmk).1
    exact hL.Omega_le u ⟨htIn_tm.trans hu.1, hu.2⟩ hu.1
  have hLnC : T'.Lnode Cn m (T'.pl.tIn m) ts := (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).2.1 m hm1 hmk
  have hcontain : ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    intro u hu
    have hd := hLnC.dist u ⟨htIn_tm.trans hu.1, hu.2⟩
    have habs := hAbsCn.abs5R_drift.1
    have hgCn : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
      simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hPm, hNmT]
    have hβ' : T'.betaL m = (T'.pl.P m).β := rfl
    rw [hβ'] at hd
    calc ‖T'.nodeRel m u‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m := hd
      _ ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
          rw [hgCn, hNmEq, hPm]
          have e : -2 + 9 / 4 * (T.pl.P m).β = -2 + 9 * (T.pl.P m).β / 4 := by ring
          rw [e]; exact habs
  have hnodeEq : ∀ j, j ≤ k → ∀ u ≤ T.pl.t k, T'.node j u = T.node j u :=
    fun j hj u hu ↦ hag.nodes j hj u hu
  have hsiteEq : ∀ u ≤ T.pl.t k, T'.xc u = T.xc u := fun u hu ↦ hag.site u hu
  have hrelEq : ∀ u ≤ T.pl.t k, T'.nodeRel m u = T.nodeRel m u := fun u hu ↦ by
    unfold TowerData.nodeRel; rw [hnodeEq m hmk u hu, hsiteEq u hu]
  have hgEn : T'.gaugeL En m = T.gaugeL En m := by unfold TowerData.gaugeL; rw [hPm]
  have hgCd : T'.gaugeL Cd m = T.gaugeL Cd m := by unfold TowerData.gaugeL; rw [hPm]
  have hβT : T'.betaL m = T.betaL m := by change (T'.pl.P m).β = (T.pl.P m).β; rw [hPm]
  have htm_le_tk : T.pl.t m ≤ T.pl.t k := hmonoT m k hmk le_rfl
  have hprefix : ∀ u ∈ Icc (T'.pl.tIn m) (T'.pl.tIn (m + 1)), ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m := by
    intro u hu
    have hu2 : u ≤ T.pl.t m := by
      have := hu.2; rw [show T'.pl.tIn (m + 1) = T'.pl.t m from rfl, htmEq] at this; exact this
    have huT : u ∈ Icc (T.pl.tIn m) (T.pl.t k) := ⟨htInEq ▸ hu.1, hu2.trans htm_le_tk⟩
    have hd := (h.hyps.lnodeStrict m hm1 hm1k).dist u huT
    rw [hrelEq u huT.2, hgEn, hβT, hNmEq]; exact hd
  have hdatum : T'.pl.tIn (m + 1) ≤ ts →
      ‖T'.sepVec m (T'.pl.tIn (m + 1))‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cd m ∧
      |inner ℝ (T'.pl.xi m (T'.pl.tIn (m + 1))) (T'.sepVec m (T'.pl.tIn (m + 1)))| ≤
          T'.pl.N m ^ (-1 + (T'.pl.P m).β) * T'.gaugeL Cd m := by
    intro _
    have hins : T'.node (m + 1) (T'.pl.tIn (m + 1)) = T'.xc (T'.pl.tIn (m + 1)) :=
      hNK₁.insert (m + 1) (by omega) (by omega) (htm_ts.trans h.ts_mem.2)
    have hsep : T'.sepVec m (T'.pl.tIn (m + 1)) = -T'.nodeRel m (T'.pl.t m) := by
      change T'.node (m + 1) (T'.pl.t m) - T'.node m (T'.pl.t m) =
          -(T'.node m (T'.pl.t m) - T'.xc (T'.pl.t m))
      rw [show T'.pl.t m = T'.pl.tIn (m + 1) from rfl, hins]; abel
    have hxiEq : T'.pl.xi m (T'.pl.t m) = T.pl.xi m (T.pl.t m) := by
      have hX := (hag.pl.fields m hmk (T.pl.t m) htm_le_tk).2.2.2
      simp only [Tower.TowerData.xi, Tower.TowerData.xiN, ite_eq_right hm0, htmEq, hX, hNmEq]
    obtain ⟨hd1, hd2⟩ := h.hyps.datum m hm1 hmk
    refine ⟨?_, ?_⟩
    · rw [hsep, norm_neg, htmEq, hrelEq _ htm_le_tk, hgCd, hNmEq, hPm]
      exact hd1
    · rw [hsep, inner_neg_right, abs_neg, show T'.pl.tIn (m + 1) = T'.pl.t m from rfl, hxiEq, htmEq,
          hrelEq _ htm_le_tk, hgCd, hNmEq,
        hPm]
      exact hd2
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag.pl hSR.t_mono
  have hσk : T'.pl.sigmaFlat m = T.pl.sigmaFlat m := (hsc m hmk).2.2.2.2.2.2.2.1
  have hψk : T'.pl.psi0 m = T.pl.psi0 m := (hsc m hmk).2.2.2.2.2.2.2.2
  have hCr0 : 0 < Cr (T'.pl.P m).β := by
    have h1 := h.hyps.cg (T'.pl.P m).β hβpos hβle
    have : 0 < 8 / (T'.pl.P m).β := by positivity
    linarith
  have hNe : Real.exp 1 ≤ T'.pl.N m := by rw [hNm]; exact hRH.gauge.N_ge
  have hlog1 : 1 ≤ Real.log (T'.pl.N m) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hGCr1 : 1 ≤ T'.gaugeL Cr m := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr m hm0]
    exact Real.one_le_rpow hlog1 hCr0.le
  have hσpos : 0 < T'.pl.sigmaFlat m := by
    rw [hσk]; unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2
        (mul_pos h.hyps.kpos (hSR.Aflat_pos m hmk))
  have hσ1 : 1 ≤ T'.pl.sigmaFlat m := by rw [hσk]; exact hSR.one_le_sigmaFlat m hmk
  have hN1' : 1 ≤ T'.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hσle : T'.pl.sigmaFlat m ≤ 6 * (T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m) :=
    sigmaFlat_le_of_sizes K hK χ₀ hχ T' Cr m ts hm1 htIn_tm htm_ts hsz' hpde
  have hσle' : T'.pl.sigmaFlat m ≤ 6 * T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m := by
    rw [mul_assoc]; exact hσle
  have hψpos : 0 < T'.pl.psi0 m := by
    rw [hψk]
    have hW := (hSR.W3_stretch m hm1 hmk).1
    by_contra hneg
    push Not at hneg
    have : T.pl.psi0 m * ‖T.pl.xiN m (T.pl.t m)‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _)
    linarith
  have hψinv : (T'.pl.psi0 m)⁻¹ ≤ T'.gaugeL Cr m := by
    have h10 := hγ m hm1 hmk
    rw [inv_eq_one_div]
    have : 1 / T'.pl.psi0 m ≤ 10 / T'.pl.psi0 m := div_le_div_of_nonneg_right (by norm_num) hψpos.le
    exact this.trans h10
  have hσN : 1 ≤ T'.pl.sigmaFlat m * T'.pl.N m := one_le_mul_of_one_le_of_one_le hσ1 hN1'
  have hscal : Real.exp 1 ≤ T'.pl.N m ∧ 1 ≤ T'.gaugeL Cr m ∧ 0 < T'.pl.sigmaFlat m ∧
      1 ≤ T'.pl.sigmaFlat m * T'.pl.N m ∧
      0 < T'.pl.psi0 m ∧ T'.pl.sigmaFlat m ≤ 6 * T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m ∧
      (T'.pl.psi0 m)⁻¹ ≤ T'.gaugeL Cr m :=
    ⟨hNe, hGCr1, hσpos, hσN, hψpos, hσle', hψinv⟩
  obtain ⟨-, hAbsCn1, -⟩ := h.hyps.absRing (m + 1) (by omega) hm1k
  have hLnC1 : T'.Lnode Cn (m + 1) (T'.pl.tIn (m + 1)) ts :=
    (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).2.1 (m + 1) (by omega) hm1k
  have hchild : ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ‖T'.nodeRel (m + 1) u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) := by
    intro u hu
    have hc := hLnC1.dist u hu
    have habs' := hAbsCn1.abs5R_drift.1
    have hgCn' : T'.gaugeL Cn (m + 1) = Tower.gaugeP (Cn (T.pl.P (m + 1)).β) (T.pl.N (m + 1)) := by
      simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hPm1, hNm1T]
    have hβL : T'.betaL (m + 1) = (T.pl.P (m + 1)).β := by
      change (T'.pl.P (m + 1)).β = (T.pl.P (m + 1)).β; rw [hPm1]
    rw [hβL, hgCn', hNm1Eq] at hc
    have h1 : ‖T'.nodeRel (m + 1) u‖ ≤ T.pl.N (m + 1) ^ (-2 + 9 * (T.pl.P (m + 1)).β / 4) :=
      hc.trans habs'
    have hN'pos : 0 < T.pl.N (m + 1) := by rw [← hNm1Eq]; exact hNm1pos
    have hN'1 : 1 ≤ T.pl.N (m + 1) := by
      have h2log := (hSR.S7_gauge m hm1 hm1k).2.2.2
      have hlogm : 0 ≤ Real.log (T.pl.N m) := by rw [← hNmEq]; linarith
      have : 0 ≤ Real.log (T.pl.N (m + 1)) := by linarith
      rwa [Real.log_nonneg_iff hN'pos] at this
    have hβ1le : (T.pl.P (m + 1)).β ≤ 1 / 80 := (T.pl.P (m + 1)).β_le
    have h2 : T.pl.N (m + 1) ^ (-2 + 9 * (T.pl.P (m + 1)).β / 4) ≤ T.pl.N (m + 1) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN'1 (by linarith)
    have h3 : T.pl.N (m + 1) ^ (-(1 : ℝ)) ≤ T'.pl.N m ^ (-(2 : ℝ)) := by
      have hsq : T'.pl.N m ^ (2 : ℝ) ≤ T.pl.N (m + 1) := by
        have h2log := (hSR.S7_gauge m hm1 hm1k).2.2.2
        have e1 : T'.pl.N m ^ (2 : ℝ) = Real.exp (2 * Real.log (T.pl.N m)) := by
          rw [← hNmEq, ← Real.log_rpow hNmpos, Real.exp_log (Real.rpow_pos_of_pos hNmpos _)]
        rw [e1, ← Real.exp_log hN'pos]
        exact Real.exp_le_exp.2 h2log
      rw [Real.rpow_neg hN'pos.le, Real.rpow_neg hNmpos.le, Real.rpow_one]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNmpos _) hsq
    have h4 : T'.pl.N m ^ (-(2 : ℝ)) ≤ T'.pl.N m ^ (-2 + 2 * T'.betaL m) :=
      Real.rpow_le_rpow_of_exponent_le hN1' (by change -(2 : ℝ) ≤ -2 + 2 * (T'.pl.P m).β; linarith)
    exact h1.trans (h2.trans (h3.trans h4))
  have holderC2 : ∀ u ∈ Icc (T'.pl.tIn m) ts,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
        8 * T'.gaugeL Cr m ^ 3 :=
    pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2_at (h := h) (hm1 := hm1) (hst := hpde)
  have hdual : Tower.IsDualTransported (fun u ↦ (T'.nbg m u).D u) (Icc (T'.pl.tIn m) ts)
      (T'.pl.xi m) :=
    pdeR_row11_Lnode_parked_s_pot_6_aux_dual T' m ts R hKin hRH.wf
  have hcont : ContinuousOn (fun u ↦ Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ u 0)
      (Icc (T'.pl.tIn m) ts) :=
    pdeR_row11_Lnode_parked_s_pot_6_aux_cont K hK χ₀ hχ Cr T' k m (by omega) t₁ ts h.ts_mem.2
      hreg hsz' R hKin
  have hmu : ∀ u ∈ Icc (T'.pl.tIn m) ts, T'.muBar u ≤ 7e-9 :=
    pdeR_row11_Lnode_parked_s_asm_7_aux_muBar (h := h) (hreg := hreg) (hm1 := hm1)
      (hxc := pdeR_row11_Lnode_parked_s_pot_6_aux_xcDot_Cn h)
  exact hspec T' Cn k m hm1 hm1k ts hts htt h0t hβ hthrm hthrm1 hCrCn hGm hG1 R hKin ⟨Kc', hRH⟩
      hDress hdual hsz' hH2' hcont holderC2
    hcontain hNK hmu hdTot hdatum htm hpark hlifem hscal hPhi hOm hprefix hchild

/-- The base jet row: when the steering velocity and its vorticity have jets at most `CstJ` at the
centre and `CstJ + Gbar0 + 1 ≤ gaugeL Cx 1`, the base layer satisfies `LjetsBase Cx 0 s`. -/
theorem pdeR_row11_Lnode_s_pot_6_aux_LjetsBase {g : RingGeom} {κc : ℝ} {Pr : Profiles} (η : ℝ → ℝ)
    (Cx : ℝ → ℝ) (b : RingBaseParams g) (T : TowerData g κc Pr) (s : ℝ) (CstJ : ℝ)
    (hspec : 0 ≤ CstJ ∧ ∀ (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ), ‖xc t‖ ≤ min (g.R₀ / 4) (g.r₀ / 2) →
      |deriv ψ t| ≤ 1 →
      ∀ j ≤ (T.pl.P 1).M, ContDiff ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i)) ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) 0‖ ≤ CstJ ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun y ↦
          ReducedSystem.vSt g η xc ψ t (xc t + y) i) 0‖ ≤ CstJ)
    (hGam : T.GamBar = b.GamBar) (hsteer : T.SteerAlongRun η s)
    (hxc : ∀ u ∈ Icc 0 s, ‖T.xc u‖ ≤ g.R₀ / 4) (hψ : ∀ u ∈ Icc 0 s, |deriv T.pl.ψ u| ≤ 1)
    (hxd : ∀ u ∈ Icc 0 s, ‖T.xcDot u‖ ≤ 1)
    (hstJ : CstJ + b.Gbar0 + 1 ≤ T.gaugeL Cx 1) :
    T.LjetsBase Cx 0 s := by
  intro u hu j hj
  obtain ⟨hC0, hC⟩ := hspec
  have hR4 : g.R₀ / 4 ≤ g.r₀ / 2 := by linarith only [g.R₀_le, g.R₀_pos]
  have hxcu : ‖T.xc u‖ ≤ min (g.R₀ / 4) (g.r₀ / 2) := le_min (hxc u hu) ((hxc u hu).trans hR4)
  obtain ⟨hWcd, hVcd, hW, hV⟩ := hC T.xc T.pl.ψ u hxcu (hψ u hu) j hj
  obtain ⟨-, hst⟩ := hsteer
  obtain ⟨hv, hom, -⟩ := hst u hu
  have hG0 := b.Gbar0_pos
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · have hWeq : T.Wlt 0 u = fun y ↦ vorPhi (ReducedSystem.vSt g η T.xc T.pl.ψ u) (T.xc u + y) := by
      funext y
      simp only [TowerData.Wlt, Finset.range_zero, Finset.sum_empty, add_zero, TowerData.omStS, hom]
    rw [hWeq]
    linarith only [hW, hstJ, hG0]
  · have hGeq : T.GamFlat 0 u =ᶠ[𝓝 (0 : R2)] fun _ ↦ b.Gbar0 := by
      have hball : Metric.ball (0 : R2) (g.R₀ / 4) ∈ 𝓝 (0 : R2) :=
        Metric.ball_mem_nhds _ (by linarith only [g.R₀_pos])
      filter_upwards [hball] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp only [TowerData.GamFlat, Finset.range_zero, Finset.sum_empty, add_zero,
          TowerData.GamBarS, hGam]
      change b.Gbar0 * b.η ‖T.xc u + y‖ = b.Gbar0
      have hn : ‖T.xc u + y‖ ≤ g.R₀ / 2 := (norm_add_le _ _).trans (by linarith only [hxc u hu, hy])
      rw [b.η_one _ hn, mul_one]
    rw [(hGeq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · subst hj0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hG0]
      linarith only [hstJ, hC0]
    · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hjp), Pi.zero_apply, norm_zero]
      linarith only [hstJ, hC0, hG0]
  · have hVeq : (fun x ↦ T.Vtil 0 u x i) =
        (fun y ↦ ReducedSystem.vSt g η T.xc T.pl.ψ u (T.xc u + y) i) - fun _ ↦ T.xcDot u i := by
      funext y
      simp only [TowerData.Vtil, TowerData.Vlt, Finset.range_zero, Finset.sum_empty, add_zero,
          TowerData.vStS, hv, Pi.sub_apply,
        PiLp.sub_apply]
    rw [hVeq, iteratedFDeriv_sub_apply (hVcd i).contDiffAt contDiff_const.contDiffAt]
    have hc : ‖iteratedFDeriv ℝ j (fun _ : R2 ↦ T.xcDot u i) 0‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjp
      · subst hj0
        rw [norm_iteratedFDeriv_zero]
        exact (PiLp.norm_apply_le _ _).trans (hxd u hu)
      · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hjp), Pi.zero_apply, norm_zero];
            exact zero_le_one
    calc ‖iteratedFDeriv ℝ j (fun y ↦ ReducedSystem.vSt g η T.xc T.pl.ψ u (T.xc u + y) i) 0 -
          iteratedFDeriv ℝ j (fun _ : R2 ↦ T.xcDot u i) 0‖
        ≤ ‖iteratedFDeriv ℝ j (fun y ↦ ReducedSystem.vSt g η T.xc T.pl.ψ u (T.xc u + y) i) 0‖ +
          ‖iteratedFDeriv ℝ j (fun _ : R2 ↦ T.xcDot u i) 0‖ :=
          norm_sub_le _ _
      _ ≤ T.gaugeL Cx 1 := by linarith only [hV i, hc, hstJ, hG0]

/-- The base jet row `LjetsBase En 0 ts` in a row context, from the smoothness and jet bounds of the
steering velocity. -/
private theorem pdeR_row11_Lnode_s_pot_6_aux_LjetsBase_at {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} {K : KOp}
    {hK : Ring3D.KaxiFacts g.r₀ K}
    {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ}
    {NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T T' : TowerData g κc Pr} {k : ℕ} {βnext Λnext aPrevNext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme}
    {t₁ ts : ℝ} {m : ℕ}
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b
      T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hxd : ∀ u ∈ Icc 0 ts, ‖T'.xcDot u‖ ≤ 1)
    (CstJ : ℝ) (hstJ : CstJ + b.Gbar0 + 1 ≤ T'.gaugeL En 1)
    (hstJspec : 0 ≤ CstJ ∧ ∀ (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ), ‖xc t‖ ≤ min (g.R₀ / 4) (g.r₀ / 2) →
      |deriv ψ t| ≤ 1 →
      ∀ j ≤ (T'.pl.P 1).M, ContDiff ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i)) ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) 0‖ ≤ CstJ ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun y ↦
          ReducedSystem.vSt g η xc ψ t (xc t + y) i) 0‖ ≤ CstJ) :
    T'.LjetsBase En 0 ts := by
  have hD := h.hyps
  have hrun := h.run
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  have hts := h.ts_mem
  have htk0 : 0 < T.pl.t k := by
    have h0 := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
        (by omega : 0 < k)
    rw [hSR.t_zero] at h0; exact h0
  have hts0 : 0 ≤ ts := htk0.le.trans hts.1
  have hst : T'.SteerAlongRun η t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsteer : T'.SteerAlongRun η ts := ⟨hst.1, fun t ht ↦ hst.2 t ⟨ht.1, ht.2.trans hts.2⟩⟩
  have hag : ∀ t' ≤ T.pl.t k, T'.pl.ψ t' = T.pl.ψ t' := hA.pl.control
  have hψ : ∀ u ∈ Icc 0 ts, |deriv T'.pl.ψ u| ≤ 1 := by
    intro u hu
    rcases lt_or_ge u (T.pl.t k) with huk | huk
    · have heq : deriv T'.pl.ψ u = deriv T.pl.ψ u := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Iio_mem_nhds huk] with x hx using hag x hx.le
      rw [heq]
      by_cases hd : DifferentiableAt ℝ T.pl.ψ u
      · have hud : UniqueDiffWithinAt ℝ (Icc 0 (T.pl.t k)) u := uniqueDiffOn_Icc htk0
            u ⟨hu.1, huk.le⟩
        rw [← hd.derivWithin hud]
        exact hSR.S9_vel u ⟨hu.1, huk.le⟩
      · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact zero_le_one
    · exact (h.carried u ⟨huk, hu.2⟩).1.2.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNK' : T'.NodeKinematics k ts :=
    nodeKinematics_restrict T' k t₁ ts hNK
      ⟨by change T'.pl.t (k + 1 - 1) ≤ ts; rw [Nat.add_sub_cancel, htk]; exact hts.1, hts.2⟩ hts0
  obtain ⟨-, -, -, -, -, -, hdtot, -⟩ := h.carried ts ⟨hts.1, le_rfl⟩
  have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
  have habs1 := (hD.absRing 1 le_rfl hk).2.1
  have hsmall : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.R₀ / 20 := by
    have h0 := habs1.abs0R
    unfold Tower.gammaStarGauge Tower.gaugeP at h0
    have hRR : Kc.R₀ = g.R₀ := hD.kgeom.2
    have hell : ell0Ring Kc.R₀ (Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β) ≤ g.R₀ / 2 := by
      unfold ell0Ring; rw [hRR]; exact min_le_left _ _
    have hN1pos : 0 < T.pl.N 1 := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1
    have hN1ge : 1 ≤ T.pl.N 1 := by
      have h4 := (hD.basesmall).2.2.2.2.2
      have := g.r₀_pos
      by_contra hlt; push Not at hlt
      have : Real.log (T.pl.N 1) ≤ 0 := Real.log_nonpos hN1pos.le hlt.le
      linarith
    have hG0 : 0 ≤ Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β :=
      Real.rpow_nonneg (Real.log_nonneg hN1ge) _
    have hpow : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) ≤ T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1ge (by linarith [(T.pl.P 1).β_le, (T.pl.P 1).β_pos])
    unfold TowerData.gaugeL TowerData.betaL Layer.LayerParams.gauge
    rw [hN1, hP1, show (T.pl.P 1).N = T.pl.N 1 by simp [Tower.TowerData.N]]
    calc T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β
        ≤ T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) * Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β :=
          mul_le_mul_of_nonneg_right hpow hG0
      _ ≤ ell0Ring Kc.R₀ (Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β) / 10 := by linarith
      _ ≤ g.R₀ / 20 := by linarith [hell]
  have hxc : ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ ≤ g.R₀ / 4 := by
    intro u hu
    obtain ⟨h1, h2⟩ := chainR_burnin_aux_site T' k ts hNK' h.baseRun.xc_zero u hu
    have := g.R₀_pos
    linarith [h1, h2, hdtot, hsmall]
  exact pdeR_row11_Lnode_s_pot_6_aux_LjetsBase η En b T' ts CstJ hstJspec h.baseRun.GamBar_eq hsteer
      hxc hψ hxd hstJ

/-- Row 11 for the parent `m = k`: in a row context with the fan and cross-angle bounds of the older
layers, the parent node satisfies `Lnode En` from its birth to `ts`. -/
private theorem pdeR_row11_Lnode_s_cyl_8_aux_mk
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar
    Cr Cd Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hsz : 1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m ts)
    (hH1c : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧ T.pl.H1m m C (T.pl.t m) ∧
      T.pl.H1m m (1.05 * C) (T.pl.t k))
    (hAflat : 1 ≤ T'.pl.Aflat4 m ∧ T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hNprev : T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hmuS : ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7)
    (hthrκP : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hampwin : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark)
    (hreg : T'.RunRegular k t₁)
    (hγ : ∀ j, 1 ≤ j → j ≤ k → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hψnext : m = k → (T'.pl.psi0 (k + 1))⁻¹ ≤ T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.gaugeL Cr k)
    (hψ1 : m = k → T'.pl.psi0 (k + 1) ≤ 1)
    (εT εN LO LI : ℝ) (hεT0 : 0 ≤ εT) (hεN0 : 0 ≤ εN) (hLO0 : 0 ≤ LO) (hLI0 : 0 ≤ LI)
    (hT12 : ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) ts,
        HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
        (Icc (T.pl.t k) ts) u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
        (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖Ek u‖ * (ts - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤ εT) ∧
      (∀ u ∈ Icc (T.pl.t k) ts,
        |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u))) (Layer.perp (Tower.unitVec (T'.pl.xi k u))))
        (Layer.perp (Tower.unitVec (T'.pl.xi k u))))| ≤ εN) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, trk u = 0))
    (hSt : εT * (ts - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2)
    (hΩolder : ∀ u ∈ Icc (T.pl.t k) ts,
      (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (ts - T.pl.t k) ≤ LO)
    (hΛk : ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) ts) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, HasDerivWithinAt Λk |T'.conjFactor k u *
        T'.pl.Omega k u| (Icc (T.pl.t k) ts) u) ∧ Λk ts ≤ LI)
    (hLO : LO ≤ 4) (hLI : LI ≤ 12 / (T'.pl.P (k + 1)).psi0)
    (hSn : εN * (ts - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16)
    (hT3 : ∀ u ∈ Icc (T.pl.t k) ts, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (Layer.perp (Tower.unitVec (T'.pl.xi k u)))|) * (ts -
          T.pl.t k) ≤ 1 / 4)
    (hSW : ∀ u ∈ Icc (T.pl.t k) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
          ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0)
    (hεJ : (∑ j ∈ Finset.range (k + 1), T'.epsJRing Cε j * T'.pl.sigmaFlat j) ≤ 5e-7)
    (hm1 : 1 ≤ m) (hmk : m = k) :
    T'.Lnode En m (T'.pl.tIn m) ts := by
  subst hmk
  obtain ⟨hη, ρ, hρ, hf1, hrows, hκ', hCr', hFloor, hThr, hCd13, _, -⟩ := hNR
  have hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g κc Pr K hK χ₀ hχ η b Cr Cd (rowShareExp Cr) Nrow hrows β' ≤ En β' := by
    intro β' h0 h80; rw [← hFloor]; exact h.enFloor β' h0 h80
  have hspec := nodeRows11_spec g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows
      En hEn T' Cn Cε m m hm1
    (le_refl _) ts
  have hH2m : T'.pl.H2m m ts :=
    pdeR_row2_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hm1
  have hst : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m ts :=
    pdeR_row4_interval_form _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hm1 hH2m hH1c
      hAflat hNprev hmuS hthrκP hampwin hreg
  have hpde : T'.StagePDEAtRing Cr m ts := hst
  obtain ⟨R, hKin, _, Kc', hRH, _, hDress⟩ :
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts), T'.IsKinOnRing m ts R ∧
      Layer.AmpBound (T'.pl.P m) R ∧
        ∃ Kc' : Layer.S4Const, Layer.RecipeHyp (T'.pl.P m) R Kc' (T'.pl.N (m - 1))
          (Cr (T'.pl.P m).β) ∧
          Layer.S4GlobalHypRing (T'.nbg m ts) (T'.pl.P m) Kc' ∧ ∃ ε : ℝ, ε ≤ 1e-5 ∧
          Layer.DressHyp R ε := hst
  have hrun := h.run
  have hag : T.AgreesUpTo T' m := hrun.1
  have htkEq : T'.pl.t m = T.pl.t m := (hag.pl.times m le_rfl).1
  have hPm : T'.pl.P m = T.pl.P m := (hag.pl.params m le_rfl).1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 hm1).1
  have hSR := h.hyps.state.1
  have hmonoT : ∀ a b', a ≤ b' → b' ≤ m → T.pl.t a ≤ T.pl.t b' := fun a b' hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have hβpos : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
  have hβle : (T'.pl.P m).β ≤ 1 / 80 := (T'.pl.P m).β_le
  have hNm : T'.pl.N m = (T'.pl.P m).N := by
    have : m ≠ 0 := by omega
    simp [Tower.TowerData.N, this]
  have hNmT : T.pl.N m = (T.pl.P m).N := by
    have : m ≠ 0 := by omega
    simp [Tower.TowerData.N, this]
  have hNmEq : T'.pl.N m = T.pl.N m := by rw [hNm, hNmT, hPm]
  have hNmpos : 0 < T'.pl.N m := by rw [hNm]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hNk1 : T'.pl.N (m + 1) = (T'.pl.P (m + 1)).N := by simp [Tower.TowerData.N]
  have hNk1pos : 0 < T'.pl.N (m + 1) := by rw [hNk1]; exact Real.exp_pos _
  have hN1eq : T'.pl.N 1 = T.pl.N 1 := by simp [Tower.TowerData.N, hP1]
  have hN1pos : 0 < T.pl.N 1 := by
    simp only [Tower.TowerData.N, one_ne_zero, ↓reduceIte]; exact Real.exp_pos _
  obtain ⟨hNprev, _, _⟩ := h.burnin hm1
  have ht0 : 0 ≤ T'.pl.t m := by
    rw [htkEq, ← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le m)
  have hts : T'.pl.tIn m ≤ ts := by
    have hramp : T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ ts :=
      (h.ramp_in_era hm1).trans (by rw [htkEq]; exact h.ts_mem.1)
    exact le_trans (by have := inv_nonneg.mpr hNprev.le; linarith) hramp
  have htIn_tk : T'.pl.tIn m ≤ T'.pl.t m := by
    change T'.pl.t (m - 1) ≤ T'.pl.t m
    rw [htkEq, (hag.pl.times (m - 1) (by omega)).1]; exact hmonoT (m - 1) m (by omega) le_rfl
  have htt : T'.pl.tIn m ≤ T'.pl.tIn (m + 1) := htIn_tk
  have h0t : 0 ≤ T'.pl.tIn (m + 1) := ht0
  have htk_ts : T'.pl.t m ≤ ts := by rw [htkEq]; exact h.ts_mem.1
  have hβ : 0 < (T'.pl.P m).β ∧ (T'.pl.P m).β ≤ 1 / 80 := ⟨hβpos, hβle⟩
  have hthrm : nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows En
      (T'.pl.P m).β ≤ T'.pl.N m := by
    rw [← hThr]; exact h.thrEn m hm1 (by omega)
  have hthrm1 : nodeRowsThr g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr) Nrow hrows En
      (T'.pl.P (m + 1)).β ≤
      T'.pl.N (m + 1) := by
    rw [← hThr]; exact h.thrEn (m + 1) (by omega) le_rfl
  obtain ⟨hAbsCr, hAbsCn, -⟩ := h.hyps.absRing m hm1 le_rfl
  have hGm : T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn m (by omega), hNmEq, hPm]
    have hNTpos : 0 < T.pl.N m := by rw [← hNmEq]; exact hNmpos
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNTpos hAbsCn
  obtain ⟨-, hAbs1, -⟩ := h.hyps.absRing 1 le_rfl hm1
  have hG1 : T'.gaugeL Cn 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero, hN1eq, hP1]
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hN1pos hAbs1
  have hCrCn : ∀ β, Cr β ≤ Cn β := h.hyps.cn
  have hH2' : ∀ u ∈ Icc (T'.pl.tIn m) ts, T'.pl.H2m m u := by
    intro u hu
    exact ⟨fun s hs v hv ↦ hH2m.1 s ⟨hs.1, hs.2.trans hu.2⟩ v ⟨hv.1, hv.2.trans hu.2⟩, fun v hv ↦
        hH2m.2 v ⟨hv.1, hv.2.trans hu.2⟩⟩
  have hsz' : T'.StageSizesAtRing K hK χ₀ hχ Cr m ts := hsz hm1
  obtain ⟨-, -, -, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNK₁, -⟩ := h.run
  have hNK : T'.NodeKinematics m ts :=
    pdeR_row4_interval_form_s_cyl_6_aux_kin_restrict T' m hNK₁ h.ts_mem.2 (ht0.trans htk_ts)
  have hdTot : ∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by
    intro u hu
    rcases le_or_gt (T'.pl.t m) u with hku | huk
    · exact (h.carried u ⟨htkEq ▸ hku, hu.2⟩).2.2.2.2.2.2.1
    · have hcar := (h.carried (T.pl.t m) ⟨le_rfl, h.ts_mem.1⟩).2.2.2.2.2.2.1
      refine le_trans ?_ hcar
      have hcont : ContinuousOn (fun x ↦ ‖T'.xcDot x‖) (Icc 0 ts) := hNK.centre_cont.norm
      have hint : IntervalIntegrable (fun x ↦ ‖T'.xcDot x‖) MeasureTheory.volume 0 (T.pl.t m) :=
        (hcont.mono (Icc_subset_Icc_right h.ts_mem.1)).intervalIntegrable_of_Icc (htkEq ▸ ht0)
      unfold TowerData.dTot
      exact intervalIntegral.integral_mono_interval le_rfl hu.1 (htkEq ▸ huk.le)
        (Filter.Eventually.of_forall fun x ↦ norm_nonneg _) hint
  have htm : T'.pl.t m ≤ T'.pl.tIn (m + 1) := le_rfl
  have hlen : ts - T'.pl.tIn (m + 1) ≤ 2 := by change ts - T'.pl.t m ≤ 2; rw [htkEq]; exact h.eraLen
  have hcontain : ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    intro u hu
    have hu' : u ∈ Icc (T.pl.t m) ts := ⟨htkEq ▸ hu.1, hu.2⟩
    have hLn : T'.Lnode Cn m (T'.pl.tIn m) u := (h.carried u hu').2.1 m hm1 le_rfl
    have hd := hLn.dist u ⟨htIn_tk.trans hu.1, le_rfl⟩
    have habs := hAbsCn.abs5R_drift.1
    have hgCn : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
      simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hPm, hNmT]
    have hβ' : T'.betaL m = (T'.pl.P m).β := rfl
    rw [hβ'] at hd
    calc ‖T'.nodeRel m u‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m := hd
      _ ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
          rw [hgCn, hNmEq, hPm]
          have e : -2 + 9 / 4 * (T.pl.P m).β = -2 + 9 * (T.pl.P m).β / 4 := by ring
          rw [e]; exact habs
  have hnodeEq : ∀ u ≤ T.pl.t m, T'.node m u = T.node m u := fun u hu ↦ hag.nodes m le_rfl u hu
  have hsiteEq : ∀ u ≤ T.pl.t m, T'.xc u = T.xc u := fun u hu ↦ hag.site u hu
  have hrelEq : ∀ u ≤ T.pl.t m, T'.nodeRel m u = T.nodeRel m u := fun u hu ↦ by
    unfold TowerData.nodeRel; rw [hnodeEq u hu, hsiteEq u hu]
  have hgCd : T'.gaugeL Cd m = T.gaugeL Cd m := by
    simp only [TowerData.gaugeL, Layer.LayerParams.gauge, hPm]
  have hβT : T'.betaL m = T.betaL m := by change (T'.pl.P m).β = (T.pl.P m).β; rw [hPm]
  have htInEq : T'.pl.tIn m = T.pl.tIn m := (hag.pl.times (m - 1) (by omega)).1
  have hprefix : ∀ u ∈ Icc (T'.pl.tIn m) (T'.pl.tIn (m + 1)), ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cd m := by
    intro u hu
    have huT : u ∈ Icc (T.pl.tIn m) (T.pl.t m) := ⟨htInEq ▸ hu.1, htkEq ▸ hu.2⟩
    have hd := (h.hyps.lnodeGrowStrict hm1).dist u huT
    rw [hrelEq u huT.2, hgCd, hβT, hNmEq]; exact hd
  have hdatum : T'.pl.tIn (m + 1) ≤ ts →
      ‖T'.sepVec m (T'.pl.tIn (m + 1))‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cd m ∧
      |inner ℝ (T'.pl.xi m (T'.pl.tIn (m + 1))) (T'.sepVec m (T'.pl.tIn (m + 1)))| ≤
          T'.pl.N m ^ (-1 + (T'.pl.P m).β) * T'.gaugeL Cd m := by
    intro _
    have hins : T'.node (m + 1) (T'.pl.tIn (m + 1)) = T'.xc (T'.pl.tIn (m + 1)) :=
      hNK₁.insert (m + 1) (by omega) le_rfl (htk_ts.trans h.ts_mem.2)
    have hsep : T'.sepVec m (T'.pl.tIn (m + 1)) = -T'.nodeRel m (T'.pl.t m) := by
      change T'.node (m + 1) (T'.pl.t m) - T'.node m (T'.pl.t m) =
          -(T'.node m (T'.pl.t m) - T'.xc (T'.pl.t m))
      rw [show T'.pl.t m = T'.pl.tIn (m + 1) from rfl, hins]; abel
    have hxiEq : T'.pl.xi m (T'.pl.t m) = T.pl.xi m (T.pl.t m) := by
      have hX := (hag.pl.fields m le_rfl (T.pl.t m) le_rfl).2.2.2
      have hm0 : m ≠ 0 := by omega
      simp only [Tower.TowerData.xi, Tower.TowerData.xiN, ite_eq_right hm0, htkEq, hX, hNmEq]
    obtain ⟨hd1, hd2⟩ := h.hyps.datum m hm1 le_rfl
    refine ⟨?_, ?_⟩
    · rw [hsep, norm_neg, hrelEq _ (le_of_eq htkEq), hgCd, hNmEq, hPm, htkEq]
      exact hd1
    · rw [hsep, inner_neg_right, abs_neg, show T'.pl.tIn (m + 1) = T'.pl.t m from rfl, hxiEq,
          hrelEq _ (le_of_eq htkEq), hgCd, hNmEq, hPm, htkEq]
      exact hd2
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl m hag.pl hSR.t_mono
  have hσk : T'.pl.sigmaFlat m = T.pl.sigmaFlat m := (hsc m le_rfl).2.2.2.2.2.2.2.1
  have hψk : T'.pl.psi0 m = T.pl.psi0 m := (hsc m le_rfl).2.2.2.2.2.2.2.2
  have hCr0 : 0 < Cr (T'.pl.P m).β := by
    have h1 := h.hyps.cg (T'.pl.P m).β hβpos hβle
    have : 0 < 8 / (T'.pl.P m).β := by positivity
    linarith
  have hNe : Real.exp 1 ≤ T'.pl.N m := by rw [hNm]; exact hRH.gauge.N_ge
  have hlog1 : 1 ≤ Real.log (T'.pl.N m) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hGCr1 : 1 ≤ T'.gaugeL Cr m := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr m (by omega)]
    exact Real.one_le_rpow hlog1 hCr0.le
  have hσpos : 0 < T'.pl.sigmaFlat m := by
    rw [hσk]; unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2
        (mul_pos h.hyps.kpos (hSR.Aflat_pos m le_rfl))
  have hσ1 : 1 ≤ T'.pl.sigmaFlat m := by rw [hσk]; exact hSR.one_le_sigmaFlat m le_rfl
  have hN1' : 1 ≤ T'.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hσle : T'.pl.sigmaFlat m ≤ 6 * (T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m) :=
    sigmaFlat_le_of_sizes K hK χ₀ hχ T' Cr m ts hm1 htIn_tk htk_ts hsz' hpde
  have hσle2 : T'.pl.sigmaFlat m ≤ 6 * T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m ^ 2 := by
    calc T'.pl.sigmaFlat m ≤ 6 * (T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m) := hσle
      _ = 6 * T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m * 1 := by ring
      _ ≤ 6 * T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m * T'.gaugeL Cr m := by
          apply mul_le_mul_of_nonneg_left hGCr1; positivity
      _ = 6 * T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m ^ 2 := by ring
  have hψpos : 0 < T'.pl.psi0 m := by
    rw [hψk]
    have hW := (hSR.W3_stretch m hm1 le_rfl).1
    by_contra hneg
    push Not at hneg
    have : T.pl.psi0 m * ‖T.pl.xiN m (T.pl.t m)‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _)
    linarith
  have hψinv : (T'.pl.psi0 m)⁻¹ ≤ T'.gaugeL Cr m := by
    have h10 := hγ m hm1 le_rfl
    rw [inv_eq_one_div]
    have : 1 / T'.pl.psi0 m ≤ 10 / T'.pl.psi0 m := div_le_div_of_nonneg_right (by norm_num) hψpos.le
    exact this.trans h10
  have hψnext' : (T'.pl.psi0 (m + 1))⁻¹ ≤ T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m :=
    hψnext rfl
  have hψ1pos : 0 < T'.pl.psi0 (m + 1) := by
    have hsteer : (T'.pl.P (m + 1)).steer = T.pl.steerSched (m + 1) := hrun.2.2.1
    have hfr : 0 < T.pl.frakA m := by
      unfold Tower.TowerData.frakA; exact mul_pos h.hyps.kpos (hSR.Aflat_pos m le_rfl)
    have hρ : 0 < T.pl.rho m := by
      unfold Tower.TowerData.rho; exact div_pos (hSR.Aflat_pos m le_rfl)
          (hSR.Aflat_pos (m - 1) (by omega))
    exact (Tower.steerSched_pos T.pl m hfr hρ (T'.pl.P (m + 1)) hsteer).2
  have hσN : 1 ≤ T'.pl.sigmaFlat m * T'.pl.N m := one_le_mul_of_one_le_of_one_le hσ1 hN1'
  have hscal2 : Real.exp 1 ≤ T'.pl.N m ∧ 1 ≤ T'.gaugeL Cr m ∧ 0 < T'.pl.sigmaFlat m ∧
      1 ≤ T'.pl.sigmaFlat m * T'.pl.N m ∧
      0 < T'.pl.psi0 m ∧ 0 < T'.pl.psi0 (m + 1) ∧
      T'.pl.sigmaFlat m ≤ 6 * T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m ^ 2 ∧
      (T'.pl.psi0 m)⁻¹ ≤ T'.gaugeL Cr m ∧
      (T'.pl.psi0 (m + 1))⁻¹ ≤ T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.gaugeL Cr m :=
    ⟨hNe, hGCr1, hσpos, hσN, hψpos, hψ1pos, hσle2, hψinv, hψnext'⟩
  have hβ' : (T'.pl.P (m + 1)).β = βnext := hrun.2.1
  have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) h.hyps.betafloor
  have hβT80 : (T.pl.P m).β ≤ 1 / 80 := by rw [← hPm]; exact hβle
  have hβn80 : βnext ≤ 1 / 80 := by
    rcases h.hyps.beta with e | e <;> rw [e] <;> linarith
  have hlam := h.lamAdm
  have hCrn0 : 0 < Cr βnext := by
    have h1 := h.hyps.cg βnext hβn0 hβn80
    have : 0 < 8 / βnext := by positivity
    linarith
  have hCnn0 : 0 < Cn βnext := lt_of_lt_of_le hCrn0 (h.hyps.cn βnext)
  have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (m + 1) :=
    ((h.hyps.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact hlam.1)
  obtain ⟨-, hAbsN⟩ := nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCnn0 hNS
  have hNSr : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cr Kc βnext ≤ T'.pl.N (m + 1) :=
    ((h.hyps.ndom βnext hβn0 hβn80).1).trans (by rw [hNk1]; exact hlam.1)
  obtain ⟨-, hAbsCrN⟩ := nstarRing_spec _ Cr Kc βnext _ hβn0 hβn80 hCrn0 hNSr
  have hchild : ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts, ‖T'.nodeRel (m + 1) u‖ ≤
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) := by
    intro u hu
    have hu' : u ∈ Icc (T.pl.t m) ts := ⟨htkEq ▸ hu.1, hu.2⟩
    have hc := (h.carried u hu').2.2.1 u ⟨hu.1, le_rfl⟩
    have habs' := hAbsN.abs5R_drift.1
    have hN'pos := hNk1pos
    have hgCn' : T'.gaugeL Cn (m + 1) = Tower.gaugeP (Cn βnext) (T'.pl.N (m + 1)) := by
      simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hβ', hNk1]
    have hβL : T'.betaL (m + 1) = βnext := by change (T'.pl.P (m + 1)).β = βnext; exact hβ'
    rw [hβL, hgCn'] at hc
    have h1 : ‖T'.nodeRel (m + 1) u‖ ≤ T'.pl.N (m + 1) ^ (-2 + 9 * βnext / 4) := hc.trans habs'
    have hN'1 : 1 ≤ T'.pl.N (m + 1) := by
      have := hlam.2.2.2.1; rw [← hNk1] at this
      exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) this
    have h2 : T'.pl.N (m + 1) ^ (-2 + 9 * βnext / 4) ≤ T'.pl.N (m + 1) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN'1 (by linarith)
    have h3 : T'.pl.N (m + 1) ^ (-(1 : ℝ)) ≤ T'.pl.N m ^ (-(2 : ℝ)) := by
      have hsq : T'.pl.N m ^ (2 : ℝ) ≤ T'.pl.N (m + 1) := by
        have h2log := hlam.2.1
        rw [← hNk1] at h2log
        have e1 : T'.pl.N m ^ (2 : ℝ) = Real.exp (2 * Real.log (T.pl.N m)) := by
          rw [← hNmEq, ← Real.log_rpow hNmpos, Real.exp_log (Real.rpow_pos_of_pos hNmpos _)]
        rw [e1, ← Real.exp_log hN'pos]
        exact Real.exp_le_exp.2 h2log
      rw [Real.rpow_neg hN'pos.le, Real.rpow_neg hNmpos.le, Real.rpow_one]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNmpos _) hsq
    have h4 : T'.pl.N m ^ (-(2 : ℝ)) ≤ T'.pl.N m ^ (-2 + 2 * T'.betaL m) :=
      Real.rpow_le_rpow_of_exponent_le hN1' (by change -(2 : ℝ) ≤ -2 + 2 * (T'.pl.P m).β; linarith)
    exact h1.trans (h2.trans (h3.trans h4))
  have holderC2 : ∀ u ∈ Icc (T'.pl.tIn m) ts,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
        8 * T'.gaugeL Cr m ^ 3 :=
    pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2_at (h := h) (hm1 := hm1) (hst := hpde)
  have hdual : Tower.IsDualTransported (fun u ↦ (T'.nbg m u).D u) (Icc (T'.pl.tIn m) ts)
      (T'.pl.xi m) :=
    pdeR_row11_Lnode_parked_s_pot_6_aux_dual T' m ts R hKin hRH.wf
  have hcont : ContinuousOn (fun u ↦ Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ u 0)
      (Icc (T'.pl.tIn m) ts) :=
    pdeR_row11_Lnode_parked_s_pot_6_aux_cont K hK χ₀ hχ Cr T' m m (by omega) t₁ ts h.ts_mem.2
      hreg hsz' R hKin
  have hmu : ∀ u ∈ Icc (T'.pl.tIn m) ts, T'.muBar u ≤ 7e-9 :=
    pdeR_row11_Lnode_parked_s_asm_7_aux_muBar (h := h) (hreg := hreg) (hm1 := hm1)
      (hxc := pdeR_row11_Lnode_parked_s_pot_6_aux_xcDot_Cn h)
  have hβ1 : 0 < (T'.pl.P (m + 1)).β ∧ (T'.pl.P (m + 1)).β ≤ 1 / 80 := by
    rw [hβ']; exact ⟨hβn0, hβn80⟩
  have hNTpos : 0 < T.pl.N m := by rw [← hNmEq]; exact hNmpos
  have hGCrk : T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr m (by omega), hNmEq, hPm]
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNTpos hAbsCr
  have hGCrk1 : T'.gaugeL Cr (m + 1) ≤ T'.pl.N (m + 1) ^ ((T'.pl.P (m + 1)).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr (m + 1) (by omega), hβ']
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNk1pos hAbsCrN
  have hψk1 : (T'.pl.P m).psi0 ≤ 1 := by
    have h1 := (h.hyps.psiGamma m hm1 le_rfl).2.1
    have e : (T'.pl.P m).psi0 = T.pl.psi0 m := by cas
    rw [e]; linarith
  have hψ1' : T'.pl.psi0 (m + 1) ≤ 1 := hψ1 rfl
  have hconj : ∀ u ∈ Icc (T'.pl.t m) ts, T'.conjFactor m u = Real.exp ((T'.nbg m ts).imu u) :=
    fun u hu ↦
    conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' m c βnext Λnext aPrevNext t₁ h.run hreg m (by omega)
      ts ⟨hts, h.ts_mem.2⟩ u
      ⟨htIn_tk.trans hu.1, hu.2⟩
  have hcontain' : ∀ u ∈ Icc (T'.pl.t m) ts, ‖T'.nodeRel m u‖ ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := fun u hu ↦ hcontain u hu
  have hT12' := hT12
  rw [← htkEq] at hT12'
  have hSt' : εT * (ts - T'.pl.t m) * (T'.pl.P m).gammaStar ≤ 1 / 2 := by rw [htkEq]; exact hSt
  have hΩolder' : ∀ u ∈ Icc (T'.pl.t m) ts,
      (∑ j ∈ Finset.range m, |T'.conjFactor j u * T'.pl.Omega j u|) * (ts - T'.pl.t m) ≤ LO := by
    rw [htkEq]; exact hΩolder
  have hΛk' := hΛk
  rw [← htkEq] at hΛk'
  have hSn' : εN * (ts - T'.pl.t m) * (1 + LO + LI) * (T'.pl.P m).gammaStar ≤ 1 / 16 := by
    rw [htkEq]; exact hSn
  have hT3' : ∀ u ∈ Icc (T'.pl.t m) ts,
      (∑ j ∈ Finset.range m, |T'.conjFactor j u * T'.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (Layer.perp (Tower.unitVec (T'.pl.xi m u)))|) * (ts -
          T'.pl.t m) ≤ 1 / 4 := by
    rw [htkEq]; exact hT3
  have hSW' : ∀ u ∈ Icc (T'.pl.t m) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN m u‖ ∧
      ‖T'.pl.xiN m u‖ ≤ 6.5 / (T'.pl.P m).psi0 := by
    rw [htkEq]; exact hSW
  have hLI13 : LI ≤ 13 / (T'.pl.P (m + 1)).psi0 := by
    have hψ : 0 < (T'.pl.P (m + 1)).psi0 := by simpa [Tower.TowerData.psi0] using hψ1pos
    exact hLI.trans (div_le_div_of_nonneg_right (by norm_num) hψ.le)
  have hbridge := nodeRows11_C2_spec g κc Pr K hK χ₀ hχ η hη b ρ hρ hf1 Cr Cd (rowShareExp Cr)
      Nrow hrows En hEn
  have hC2' := hbridge T' Cε m ts hm1 htIn_tk rfl htk_ts ht0 hlen hβ hβ1 hthrm hthrm1 hGCrk hGCrk1
      hψk1 hψ1' R hKin ⟨Kc', hRH⟩ hDress hdual
    hsz' hH2' hconj holderC2 hcontain' hNK hscal2 εT εN LO LI hεT0 hεN0 hLO0 hLI0 hT12' hSt'
      hΩolder' hΛk' hLO hLI13 hSn' hT3' hSW' hεJ
  exact hspec hts htt h0t hβ hthrm hthrm1 hCrCn hGm hG1 R hKin ⟨Kc', hRH⟩ hDress hdual hsz' hH2'
      hcont holderC2 hcontain hNK hmu hdTot
    hdatum htm hlen hscal2 hC2' hprefix hchild

/-- Row 11: in a row context every layer `m ≥ 1` satisfies the node bound `Lnode En`, and the base
layer the jet bound `LjetsBase En`, at time `ts`. -/
theorem pdeR_row11_Lnode (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hsz : 1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m ts)
    (hH2 : 1 ≤ m → T'.pl.H2m m ts)
    (hH1c : 1 ≤ m → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
      T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k))
    (hAflat : 1 ≤ m → 1 ≤ T'.pl.Aflat4 m ∧ T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hNprev : 1 ≤ m → T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hmuS : 1 ≤ m → ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7)
    (hthrκP : 1 ≤ m → 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hampwin : 1 ≤ m → ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark)
    (hreg : T'.RunRegular k t₁)
    (hγ : ∀ j, 1 ≤ j → j ≤ k → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hlife : ∀ j, 1 ≤ j → j ≤ k → ts - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j))
    (hψnext : m = k → (T'.pl.psi0 (k + 1))⁻¹ ≤ T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.gaugeL Cr k)
    (hψ1 : m = k → T'.pl.psi0 (k + 1) ≤ 1)
    (εT εN LO LI : ℝ) (hεT0 : m = k → 0 ≤ εT) (hεN0 : m = k → 0 ≤ εN) (hLO0 : m = k → 0 ≤ LO)
    (hLI0 : m = k → 0 ≤ LI)
    (hT12 : m = k → ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) ts,
        HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
        (Icc (T.pl.t k) ts) u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
        (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖Ek u‖ * (ts - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤ εT) ∧
      (∀ u ∈ Icc (T.pl.t k) ts,
        |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u))) (Layer.perp (Tower.unitVec (T'.pl.xi k u))))
        (Layer.perp (Tower.unitVec (T'.pl.xi k u))))| ≤ εN) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, trk u = 0))
    (hSt : m = k → εT * (ts - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2)
    (hΩolder : m = k → ∀ u ∈ Icc (T.pl.t k) ts,
      (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (ts - T.pl.t k) ≤ LO)
    (hΛk : m = k → ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) ts) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, HasDerivWithinAt Λk |T'.conjFactor k u *
        T'.pl.Omega k u| (Icc (T.pl.t k) ts) u) ∧ Λk ts ≤ LI)
    (hLO : m = k → LO ≤ 4) (hLI : m = k → LI ≤ 12 / (T'.pl.P (k + 1)).psi0)
    (hSn : m = k → εN * (ts - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16)
    (hT3 : m = k → ∀ u ∈ Icc (T.pl.t k) ts,
      (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (Layer.perp (Tower.unitVec (T'.pl.xi k u)))|) * (ts -
          T.pl.t k) ≤ 1 / 4)
    (hSW : m = k → ∀ u ∈ Icc (T.pl.t k) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
          ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0)
    (hεJ : (∑ j ∈ Finset.range (k + 1), T'.epsJRing Cε j * T'.pl.sigmaFlat j) ≤ 5e-7)
    (CstJ : ℝ) (hstJ : m = 0 → CstJ + b.Gbar0 + 1 ≤ T'.gaugeL En 1)
    (hstJspec : m = 0 → 0 ≤ CstJ ∧ ∀ (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ), ‖xc t‖ ≤
          min (g.R₀ / 4) (g.r₀ / 2) → |deriv ψ t| ≤ 1 →
      ∀ j ≤ (T'.pl.P 1).M, ContDiff ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i)) ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) 0‖ ≤ CstJ ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun y ↦
          ReducedSystem.vSt g η xc ψ t (xc t + y) i) 0‖ ≤ CstJ) :
    (1 ≤ m → T'.Lnode En m (T'.pl.tIn m) ts) ∧ (m = 0 → T'.LjetsBase En 0 ts) := by
  refine ⟨fun hm1 ↦ ?_, fun hm0 ↦ ?_⟩
  · rcases eq_or_lt_of_le h.hm with hmk | hlt
    · exact pdeR_row11_Lnode_s_cyl_8_aux_mk (h := h) (hNR := hNR) (hsz := hsz) (hH1c := hH1c hm1)
          (hAflat := hAflat hm1)
        (hNprev := hNprev hm1) (hmuS := hmuS hm1) (hthrκP := hthrκP hm1) (hampwin := hampwin hm1)
          (hreg := hreg) (hγ := hγ) (hψnext := hψnext)
        (hψ1 := hψ1) (εT := εT) (εN := εN) (LO := LO) (LI := LI) (hεT0 := hεT0 hmk)
          (hεN0 := hεN0 hmk) (hLO0 := hLO0 hmk) (hLI0 := hLI0 hmk)
        (hT12 := hT12 hmk) (hSt := hSt hmk) (hΩolder := hΩolder hmk) (hΛk := hΛk hmk)
          (hLO := hLO hmk) (hLI := hLI hmk) (hSn := hSn hmk) (hT3 := hT3 hmk)
        (hSW := hSW hmk) (hεJ := hεJ) (hm1 := hm1) (hmk := hmk)
    · exact pdeR_row11_Lnode_parked (h := h) (hNR := hNR) (hsz := hsz) (hH2 := hH2)
          (hH1c := hH1c hm1) (hAflat := hAflat hm1) (hNprev := hNprev hm1)
        (hmuS := hmuS hm1) (hthrκP := hthrκP hm1) (hampwin := hampwin hm1) (hreg := hreg) (hγ := hγ)
          (hlife := hlife)
        (hm1 := hm1) (hlt := hlt)
  · exact pdeR_row11_Lnode_s_pot_6_aux_LjetsBase_at h h.norm_xcDot_le_one
        CstJ (hstJ hm0) (hstJspec hm0)

end Rows

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

end Chain
end Tower
end EulerBlowup.Ring
