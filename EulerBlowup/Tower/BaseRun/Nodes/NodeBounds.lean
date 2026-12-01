/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.NextStage.NodeBackgrounds
import EulerBlowup.StageStep.NextStage.NodeRows.NodeBounds

import EulerBlowup.Tower.BaseRun.Prefix
public import EulerBlowup.Tower.BaseRun.SiteJets
import CAS.CEGA
public import EulerBlowup.StageStep.NextStage.StateNext.Child
import EulerBlowup.Tower.BaseRun.Selection.Crossing

/-!
# Node and jet bounds of the first layer on the base stage

We define `BaseAlongRun`, what holds along every base run for the confinement radii, and show that
the base conditions `BaseOKRing` do not depend on the gauge exponent. From the base sizes we bound
the node radius, the conjugation factor, the base jets `LjetsBase` and the speed of the centre
(`base_nodes_ring_aux_xcDot_le_one_mu`). The node bound `LnodeGrow` of the first layer on the base
stage follows from row 13 with the `C²` bounds of its background (`base_nodes_ring_aux_G1`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- The base conditions `BaseOKRing` do not depend on the gauge exponent. -/
theorem baseOKRing_exponent_irrel {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (C C' : ℝ → ℝ)
    (b : RingBaseParams g) (h : T.BaseOKRing C b) : T.BaseOKRing C' b :=
  { h with }

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T₀ : TowerData g κc Pr)

/-- What holds along every base run for the confinement radii `μδ`, `ρ`, `κδ`: every partial run
from the prefix that has not overshot its crossing has the stage rows, keeps the centre and the
nodes within `ρ`, the stretching, buoyancy and phase errors small, carries the run facts
`BaseRunFactsAt`, and has the numerical budgets that put the base dressing into the additive box. -/
structure BaseAlongRun (pde : PDEIface g κc Pr) (Kop : KOp) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (μδ ρ κδ : ℝ) : Prop where
  /-- The radii `μδ`, `ρ` and `κδ` are nonnegative. -/
  nonneg : 0 ≤ μδ ∧ 0 ≤ ρ ∧ 0 ≤ κδ
  /-- The radius `ρ` is at most `min (ℓ₀ / 4) (R₀ / 2)`, where `ℓ₀ = b.ell0`. -/
  core : ρ ≤ min (b.ell0 / 4) (g.R₀ / 2)
  /-- Up to the landing: every partial base run `T'` up to a time `t₁ ≤ t_1` after the start of
  the manoeuvre of `T₀` and at most `4 / ϖ_S(0)` after its own, which satisfies `BaseOKRing`, has
  `c.D ≤ rbD2`, is regular, agrees with `T₀` before the manoeuvre and has not overshot its
  crossing at `t₁`, has the stage PDE of layer 1 at `min t₁ t_1`, a monotone growth of layer 1 up
  to `t₁` and slow time `8/5`, the confinement bounds and the continuity of `xcDot`, `μ` and `κ_C`
  on `[0, t₁]`, the run facts `BaseRunFactsAt` at `t₁`, and the budgets that put the base dressing
  into the additive box. -/
  along : ∀ (T' : TowerData g κc Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
    T₀.IsPartialRun pde Kop T' 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
    T'.BaseOKRing Cg b → c.D ≤ rbD2 →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      T'.RunRegular 0 t₁ → Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      t₁ ≤ T'.pl.t 1 →
      T₀.pl.manStart 1 ≤ t₁ →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
      pde.stagePDE T' Cg 1 (min t₁ (T'.pl.t 1)) ∧
      MonotoneOn (T'.pl.growth 1) (Icc 0 (min t₁ (T'.pl.ofSlow 0 (8 / 5)))) ∧
      (∀ s ∈ Icc 0 t₁, T'.muBar s ≤ μδ ∧ ‖T'.xc s‖ ≤ ρ ∧ T'.dTot 0 s ≤ ρ ∧
        ‖T'.node 1 s‖ ≤ ρ ∧ ‖T'.nodeRel 1 s‖ ≤ ρ ∧
        |(T'.nbg 1 t₁).mu s| ≤ μδ ∧ |(T'.nbg 1 t₁).imu s| ≤ μδ * t₁ ∧
        |(T'.nbg 1 t₁).kappaC s / κc - 1| ≤ κδ ∧
        |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤
            κδ ∧
        |inner ℝ (T'.pl.xi 1 s) (T'.nodeRel 1 s)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ ∧
        ‖T'.node 0 s‖ ≤ ρ ∧ |T'.basePhaseOff s| ≤ κδ) ∧
      ContinuousOn T'.xcDot (Icc 0 t₁) ∧ ContinuousOn (T'.nbg 1 t₁).mu (Icc 0 t₁) ∧
      ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁) ∧
      T₀.BaseRunFactsAt pde Kop Cg b T' c t₁ μδ ρ κδ κδ ∧
      ∃ μbar κbar εD : ℝ, (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
            |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁) ∧
        (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / κc - 1| ≤ κbar) ∧
        (∀ s ∈ Icc 0 t₁,
          ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
            (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
              (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) ∧
        0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
          4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
          εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
          24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
            Real.sqrt (κc * T'.pl.base.A0) ≤ 0.0002 ∧
          εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
          εD * t₁ * (1 + Real.sqrt (κc * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6
  /-- Past the landing: for every such run `T'` up to a time `tmax > t_1`, with the manoeuvre
  of `T₀` starting by `t_1`, no overshoot at `t_1` and at most `1/20` at `tmax`, there is `ε₀ > 0`
  such that `BaseRunFactsAt` holds at `t_1` and, for `t₁ ∈ [t_1, tmax]` with `t₁ < t_1 + ε₀`, the
  stage PDE of layer 1 holds at `t_1` and the confinement bounds, the continuity facts and the
  budgets of `along` hold on `[0, t₁]`. -/
  along_post : ∀ (T' : TowerData g κc Pr) (c : ControlMember flatScheme) (tmax : ℝ),
    T₀.IsPartialRun pde Kop T' 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev tmax →
            T'.BaseOKRing Cg b → c.D ≤ rbD2 →
      tmax ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      T'.RunRegular 0 tmax → Evolution.RunsAgreeUpTo T₀ T' 0 (min tmax (T₀.pl.manStart 1)) →
            T'.pl.t 1 < tmax →
      (T₀.pl.manStart 1 ≤ T'.pl.t 1) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 tmax ≤ sv + c.D + 1 / 20) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 (T'.pl.t 1) ≤ sv + c.D) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
      T₀.BaseRunFactsAt pde Kop Cg b T' c (T'.pl.t 1) μδ ρ κδ κδ ∧
      ∀ t₁ ∈ Icc (T'.pl.t 1) tmax, t₁ < T'.pl.t 1 + ε₀ →
      pde.stagePDE T' Cg 1 (T'.pl.t 1) ∧
      (∀ s ∈ Icc 0 t₁, T'.muBar s ≤ μδ ∧ ‖T'.xc s‖ ≤ ρ ∧ T'.dTot 0 s ≤ ρ ∧
        ‖T'.node 1 s‖ ≤ ρ ∧ ‖T'.nodeRel 1 s‖ ≤ ρ ∧
        |(T'.nbg 1 t₁).mu s| ≤ μδ ∧ |(T'.nbg 1 t₁).imu s| ≤ μδ * t₁ ∧
        |(T'.nbg 1 t₁).kappaC s / κc - 1| ≤ κδ ∧
        |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤
            κδ ∧
        |inner ℝ (T'.pl.xi 1 s) (T'.nodeRel 1 s)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ ∧
        ‖T'.node 0 s‖ ≤ ρ ∧ |T'.basePhaseOff s| ≤ κδ) ∧
      ContinuousOn T'.xcDot (Icc 0 t₁) ∧ ContinuousOn (T'.nbg 1 t₁).mu (Icc 0 t₁) ∧
      ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁) ∧
      ∃ μbar κbar εD : ℝ, (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
            |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁) ∧
        (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / κc - 1| ≤ κbar) ∧
        (∀ s ∈ Icc 0 t₁,
          ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
            (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
              (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) ∧
        0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
          4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
          εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
          24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
            Real.sqrt (κc * T'.pl.base.A0) ≤ 0.0002 ∧
          εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
          εD * t₁ * (1 + Real.sqrt (κc * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6

end TowerData

/-- The gauge `P_m` increases with the gauge exponent when `log N_m ≥ 1`. -/
theorem base_nodes_ring_aux_gaugeL_mono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) {C C' : ℝ → ℝ} (m : ℕ)
    (hN : 1 ≤ Real.log (T.pl.P m).N) (hC : C (T.pl.P m).β ≤ C' (T.pl.P m).β) :
      T.gaugeL C m ≤ T.gaugeL C' m := by
  unfold TowerData.gaugeL
  exact pdeR_growing_ring_s_asm_4_aux_gauge_mono _ hN hC

/-- `LnodeGrow` passes to a larger gauge. -/
theorem base_nodes_ring_aux_grow_mono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) {Cx Cy : ℝ → ℝ} {m : ℕ}
    {s t : ℝ} (h : T.LnodeGrow Cx m s t) (hg : T.gaugeL Cx m ≤ T.gaugeL Cy m) (hN : 0 ≤ T.pl.N m) :
      T.LnodeGrow Cy m s t := by
  have hσ : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hpa : ∀ a : ℝ, 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ a :=
    fun a ↦ mul_nonneg hσ (Real.rpow_nonneg hN _)
  exact ⟨fun h1 h2 u hu ↦ (h.vel h1 h2 u hu).trans (mul_le_mul_of_nonneg_left hg (hpa _)),
    fun h1 h2 u hu ↦ (h.vel_normal h1 h2 u hu).trans (mul_le_mul_of_nonneg_left hg (hpa _)),
    fun h1 h2 u hu ↦ (h.vel_normal_fine h1 h2 u hu).trans (mul_le_mul_of_nonneg_left hg (hpa _)),
    fun u hu ↦ (h.dist u hu).trans (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN _)),
    fun hp u hu ↦ (h.phase hp u hu).trans (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN _))⟩

/-- For the landed first layer with node 2 at the centre, `LnodeGrow` gives `Lnode`. -/
theorem base_nodes_ring_aux_lnode_of_grow {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (Cg : ℝ → ℝ)
    {s t : ℝ} (h : T.LnodeGrow Cg 1 s t) (hL : T.LandedR 1) (ht : T.pl.t 1 = t)
    (hins2 : T.node 2 t = T.xc t)
    (hN1 : 1 ≤ T.pl.N 1) (hβ : 0 ≤ T.betaL 1) (hg0 : 0 ≤ T.gaugeL Cg 1) : T.Lnode Cg 1 s t := by
  have htIn2 : T.pl.tIn (1 + 1) = t := by change T.pl.t (1 + 1 - 1) = t; exact ht
  have hsepV : T.sepVec 1 t = -T.nodeRel 1 t := by
    unfold TowerData.sepVec TowerData.nodeRel; rw [hins2]; abel
  refine ⟨h.vel hL, h.vel_normal hL, h.vel_normal_fine hL, fun u hu hu2 ↦
      ?_, fun u hu hu2 ↦ ?_, h.dist⟩
  · have hus : u = t := le_antisymm hu.2 (by rw [htIn2] at hu2; exact hu2)
    have hst : s ≤ t := hu.1.trans hu.2
    rw [hus]
    have hph := h.phase (le_of_eq ht) t ⟨hst, le_rfl⟩
    have hNp : T.Nprime 1 t * |T.sepPerp 1 t| = |inner ℝ (T.pl.xi 1 t) (T.nodeRel 1 t)| := by
      unfold TowerData.sepPerp TowerData.xiHat TowerData.Nprime
      rw [hsepV, inner_neg_right, abs_neg, real_inner_smul_left, abs_mul, abs_inv,
          abs_of_nonneg (norm_nonneg _)]
      by_cases h0 : ‖T.pl.xi 1 t‖ = 0
      · have : T.pl.xi 1 t = 0 := norm_eq_zero.1 h0
        simp [this]
      · field_simp
    rw [hNp]
    refine hph.trans ?_
    have h1 : T.pl.N 1 ^ (-1 + T.betaL 1) ≤ T.pl.N 1 ^ (-1 + 3 / 2 * T.betaL 1) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact mul_le_mul_of_nonneg_right h1 hg0
  · have hus : u = t := le_antisymm hu.2 (by rw [htIn2] at hu2; exact hu2)
    have hst : s ≤ t := hu.1.trans hu.2
    rw [hus, hsepV, norm_neg]
    exact h.dist t ⟨hst, le_rfl⟩

/-- Antecedents of `BaseAlongRun` for a base run at its landing: a partial run up to `t₁` that
agrees with the prefix, has started the manoeuvre, keeps the landing margins, lands at `sv + D`, and
has positive slow rate. -/
theorem base_nodes_ring_aux_alongAnte {g : RingGeom} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg Cb : ℝ → ℝ)
    (b : RingBaseParams g)
    (p : Tower.BaseParams) (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cb b) (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1)) :
    T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev (T.pl.t 1) ∧
      Evolution.RunsAgreeUpTo T₀ T 0 (min (T.pl.t 1) (T₀.pl.manStart 1)) ∧
      T₀.pl.manStart 1 ≤ T.pl.t 1 ∧
      (∀ s : ℝ, s ≤ T.pl.t 1 → ∀ sv : ℝ, Evolution.Crossed T 0 sv →
        T.pl.slow 0 s ≤ sv + c.D + 1 / 20) ∧
      (∀ s : ℝ, s ≤ T.pl.t 1 → ∀ sv : ℝ, Evolution.Crossed T 0 sv → T.pl.slow 0 s ≤ sv + c.D) ∧
      (∃ sv : ℝ, Evolution.Crossed T 0 sv ∧ T.pl.slow 0 (T.pl.t 1) = sv + c.D) ∧
      0 < T.pl.varpiS 0 := by
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hmsEq : T₀.pl.manStart 1 = T.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hmsle : T₀.pl.manStart 1 ≤ T.pl.t 1 := by rw [hmsEq]; exact hms.2.le
  have hpr : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev
      (T.pl.t 1) :=
    isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b T₀ T 0 c (1 / 80) _ _ hrun (le_of_eq ht₀0.symm)
      (le_of_eq (show (0 : ℝ) = T₀.pl.tIn 1 from htIn₀.symm))
      (fun a ha a' ha' _ ↦ by
        simp only [Set.mem_ofPred_eq, Nat.le_zero] at ha ha'; subst ha; subst ha'; exact le_rfl) _
      ⟨by rw [ht₀0]; exact ht1.le, le_rfl⟩
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hψpos : 0 < T.pl.psi0 1 := by
    change 0 < (T.pl.P 1).steer * (T.pl.P 1).aPrev ^ (-(1 / 3 : ℝ))
    rw [hB.steer1, hB.units1, hκA]; positivity
  have hϖ : T.pl.varpiS 0 = T.pl.psi0 1 * Real.sqrt (b.kapC * T.pl.base.A0) := by
    unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0]
  have hϖpos : 0 < T.pl.varpiS 0 := by rw [hϖ, hκA]; positivity
  have hslow : ∀ t', T.pl.slow 0 t' = T.pl.varpiS 0 * (t' - T.pl.manStart 1) := fun _ ↦ rfl
  have hmono : ∀ s : ℝ, s ≤ T.pl.t 1 → T.pl.slow 0 s ≤ T.pl.slow 0 (T.pl.t 1) := fun s hs ↦ by
    rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith only [hs]) hϖpos.le
  obtain ⟨ψref, -, -, hexc0⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv0, hbefore, hcross, -, -, hSD⟩ := hexc0
  have hSD' : T.pl.slow 0 (T.pl.t 1) = sv + c.D := hSD
  have hcr : Evolution.Crossed T 0 sv := ⟨hsv0, hbefore, hcross⟩
  have huniq : ∀ sv' : ℝ, Evolution.Crossed T 0 sv' → sv' = sv := by
    intro sv' h'
    obtain ⟨h0, hb, hc⟩ := hcr
    obtain ⟨h0', hb', hc'⟩ := h'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hb sv' ⟨h0'.le, hlt⟩
      rw [hc'] at h1
      exact lt_irrefl _ h1
    · have h1 := hb' sv ⟨h0.le, hlt⟩
      rw [hc] at h1
      exact lt_irrefl _ h1
  refine ⟨hpr, by rw [min_eq_right hmsle]; exact hag, hmsle, fun s hs sv' h' ↦ ?_, fun s hs sv' h' ↦
      ?_, ⟨sv, hcr, hSD'⟩, hϖpos⟩
  · rw [huniq sv' h']; linarith only [hmono s hs, hSD']
  · rw [huniq sv' h']; linarith only [hmono s hs, hSD']

/-- With `1/r₀ ≤ √(log N₁)` and `log N₁ ≥ 10⁵`, the node radius satisfies `ρ_n / r₀ ≤ 5·10⁻⁸`. -/
theorem base_nodes_ring_aux_rho_small {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (Cd : ℝ → ℝ) (ρn : ℝ)
    (hβ : T.betaL 1 = 1 / 80)
    (hρ : ρn ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1)
    (hG : T.gaugeL Cd 1 ≤ T.pl.N 1 ^ ((1 : ℝ) / 320))
    (hr : g.r₀⁻¹ ≤ Real.sqrt (Real.log (T.pl.N 1))) (hL : 1e5 ≤ Real.log (T.pl.N 1)) :
    ρn * g.r₀⁻¹ ≤ 5e-8 := by
  have hNpos : 0 < T.pl.N 1 := by
    unfold Tower.TowerData.N
    split
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  set N := T.pl.N 1
  set L := Real.log N with hLdef
  have hr0 : 0 ≤ g.r₀⁻¹ := inv_nonneg.2 g.r₀_pos.le
  have hN1 : 1 ≤ N := by
    by_contra h; push Not at h
    have := Real.log_nonpos hNpos.le h.le; linarith
  have hNa : N ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1 ≤ N ^ (-1 : ℝ) := by
    rw [hβ]
    calc N ^ (-2 + 2 * (1 / 80 : ℝ)) * T.gaugeL Cd 1 ≤
          N ^ (-2 + 2 * (1 / 80 : ℝ)) * N ^ ((1 : ℝ) / 320) :=
          mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (-2 + 2 * (1 / 80 : ℝ) + 1 / 320) := by rw [← Real.rpow_add hNpos]
      _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hsq : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h1 : ρn * g.r₀⁻¹ ≤ N ^ (-1 : ℝ) * L :=
    calc ρn * g.r₀⁻¹ ≤ (N ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1) *
          g.r₀⁻¹ := mul_le_mul_of_nonneg_right hρ hr0
      _ ≤ N ^ (-1 : ℝ) * Real.sqrt L := mul_le_mul hNa hr hr0 (Real.rpow_nonneg hNpos.le _)
      _ ≤ N ^ (-1 : ℝ) * L := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hNpos.le _)
  have hexp : N = Real.exp L := by rw [hLdef, Real.exp_log hNpos]
  have hL3 : L ^ 3 / 6 ≤ Real.exp L := by
    have h := Real.pow_div_factorial_le_exp L (by linarith) 3
    norm_num [Nat.factorial] at h; exact h
  have h2 : N ^ (-1 : ℝ) * L ≤ 6 / L ^ 2 := by
    rw [Real.rpow_neg_one, hexp]
    rw [inv_mul_le_iff₀ (Real.exp_pos L), div_eq_mul_inv]
    calc L = (6 / L ^ 2) * (L ^ 3 / 6) := by field_simp
      _ ≤ (6 / L ^ 2) * Real.exp L := mul_le_mul_of_nonneg_left hL3 (by positivity)
      _ = Real.exp L * (6 * (L ^ 2)⁻¹) := by rw [div_eq_mul_inv]; ring
  have h3 : 6 / L ^ 2 ≤ 5e-8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- With the base node within `ρ_n` and `ρ_n/r₀ ≤ 5·10⁻⁸`, the conjugation factor of the base layer
is within `e^(±10⁻⁷)`. -/
theorem base_nodes_ring_aux_conj0 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hB : T.BaseOKRing Cg b) (s ρn : ℝ) (hn : ‖T.node 0 s‖ ≤ ρn)
    (hρ : ρn * g.r₀⁻¹ ≤ 5e-8) :
    Real.exp (-1e-7) ≤ T.conjFactor 0 s ∧ T.conjFactor 0 s ≤ Real.exp 1e-7 := by
  have hr := g.r₀_pos
  have ht0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hB.t_zero
  have hcf : T.conjFactor 0 s = (g.r₀ + T.node 0 s 1) / g.r₀ := by
    unfold TowerData.conjFactor; rw [ht0, hB.node_zero]
    change (g.r₀ + T.node 0 s 1) / (g.r₀ + (0 : R2) 1) = _
    simp
  have h1 : |T.node 0 s 1| ≤ ρn := by
    have h := PiLp.norm_apply_le (T.node 0 s) 1
    rw [Real.norm_eq_abs] at h
    exact h.trans hn
  have hρ' : ρn ≤ 5e-8 * g.r₀ := by rwa [mul_inv_le_iff₀ hr] at hρ
  have hx : |T.node 0 s 1 / g.r₀| ≤ 5e-8 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  rw [hcf, add_div, div_self hr.ne']
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  constructor
  · have h2 : Real.exp (-1e-7) ≤ (1 + 1e-7 : ℝ)⁻¹ := by cega
    have h3 : (1 + 1e-7 : ℝ)⁻¹ ≤ 1 + T.node 0 s 1 / g.r₀ := by linarith
    exact h2.trans h3
  · calc 1 + T.node 0 s 1 / g.r₀ ≤ 1e-7 + 1 := by linarith
      _ ≤ Real.exp 1e-7 := Real.add_one_le_exp _

/-- Base jet bounds from the steering jet constant: `LjetsBase` holds once
`steerSiteJetsConst + Γ̄₀ + 1` is at most the gauge. -/
theorem base_nodes_ring_aux_LjetsBase {g : RingGeom} {κc : ℝ} {Pr : Profiles} (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (Cx : ℝ → ℝ) (b : RingBaseParams g) (T : TowerData g κc Pr) (s : ℝ)
    (hB : T.BaseOKRing Cx b) (hsteer : T.SteerAlongRun η s)
    (hxc : ∀ u ∈ Icc 0 s, ‖T.xc u‖ ≤ g.R₀ / 4) (hψ : ∀ u ∈ Icc 0 s, |deriv T.pl.ψ u| ≤ 1)
    (hxd : ∀ u ∈ Icc 0 s, ‖T.xcDot u‖ ≤ 1)
    (hstJ : steerSiteJetsConst g η hη (T.pl.P 1).M + b.Gbar0 + 1 ≤ T.gaugeL Cx 1) :
    T.LjetsBase Cx 0 s :=
  pdeR_row11_Lnode_s_pot_6_aux_LjetsBase η Cx b T s _ (steerSiteJetsConst_spec g η hη (T.pl.P 1).M)
    hB.GamBar_eq hsteer hxc hψ
    hxd hstJ

/-- From the base sizes squared below `log N₁`: `1/r₀ ≤ √(log N₁)`, `log N₁ ≥ 10⁵` and `N₀² ≤
N₁`. -/
theorem base_nodes_ring_aux_scalars {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (T : TowerData g b.kapC Pr)
    (hB : T.BaseOKRing Cg b)
    (hNA : (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
      g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤ Real.log (T.pl.N 1)) :
    g.r₀⁻¹ ≤ Real.sqrt (Real.log (T.pl.N 1)) ∧ 1e5 ≤ Real.log (T.pl.N 1) ∧
    T.pl.base.N0 ^ 2 ≤ T.pl.N 1 := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
      b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ = S := ⟨_, rfl⟩
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hN0 : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  have hA0 : 1 ≤ T.pl.base.A0 := T.pl.base.A0_ge
  have h5 : 0 ≤ Real.sqrt (b.kapC * T.pl.base.A0) := Real.sqrt_nonneg _
  have hG : 0 < b.Gbar0 := b.Gbar0_pos
  have hr : 0 < g.r₀ := g.r₀_pos
  have hri : 0 < g.r₀⁻¹ := inv_pos.2 hr
  have hℓ : 0 < b.ell0⁻¹ := inv_pos.2 b.ell0_pos
  have hSr : g.r₀⁻¹ ≤ S := by rw [← hS]; linarith
  have hS5 : Real.sqrt (b.kapC * T.pl.base.A0) ≤ S := by rw [← hS]; linarith
  have hSN0 : T.pl.base.N0 ≤ S := by rw [← hS]; linarith
  have hS0 : 0 ≤ S := le_trans hri.le hSr
  rw [hS] at hNA
  have hNpos : 0 < T.pl.N 1 := by
    have : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
    rw [this]; unfold LayerParams.N; exact Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · calc g.r₀⁻¹ ≤ S := hSr
      _ = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS0).symm
      _ ≤ _ := Real.sqrt_le_sqrt hNA
  · have h1 : (1e5 : ℝ) = Real.sqrt (b.kapC * T.pl.base.A0) ^
        2 := by rw [hκA, Real.sq_sqrt (by norm_num)]
    calc (1e5 : ℝ) = Real.sqrt (b.kapC * T.pl.base.A0) ^ 2 := h1
      _ ≤ S ^ 2 := pow_le_pow_left₀ h5 hS5 2
      _ ≤ _ := hNA
  · calc T.pl.base.N0 ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hN0.le hSN0 2
      _ ≤ Real.log (T.pl.N 1) := hNA
      _ ≤ T.pl.N 1 := (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)

/-- With `μ̄ ≤ μδ` and the centre within `ρ`, the centre speed is at most `16 N₁^(-2+2β₁) P₁²`. -/
theorem base_nodes_ring_aux_speed_mu {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (Cd : ℝ → ℝ) (μδ ρ t₁ : ℝ)
    (hNpos : 0 < T.pl.N 1) (hlog4 : 4 ≤ Real.log (T.pl.N 1)) (hr : g.r₀ ≤ Real.log (T.pl.N 1))
    (hCd1 : 1 ≤ Cd (T.pl.P 1).β)
    (hρ1 : ρ ≤ 1) (hρR : ρ ≤ g.r₀ / 2) (hμδ : μδ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1)
    (hmu : ∀ s ∈ Icc 0 t₁, T.muBar s ≤ μδ ∧ ‖T.xc s‖ ≤ ρ) :
    ∀ u ∈ Icc 0 t₁, ‖T.xcDot u‖ ≤ 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1 ^ 2 := by
  intro u hu
  obtain ⟨hμ, hx⟩ := hmu u hu
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hr0 := g.r₀_pos
  have hx1 : |T.xc u 1| ≤ ρ := by
    have h := PiLp.norm_apply_le (T.xc u) 1
    rw [Real.norm_eq_abs] at h
    exact h.trans hx
  have hrc : T.rc u = g.r₀ + T.xc u 1 := rfl
  have hrcpos : 0 < T.rc u := by rw [hrc]; have := (abs_le.mp hx1).1; linarith
  have hrcle : T.rc u ≤ g.r₀ + ρ := by rw [hrc]; have := (abs_le.mp hx1).2; linarith
  have hxd : ‖T.xcDot u‖ = T.muBar u * T.rc u := by
    unfold TowerData.muBar; rw [div_mul_cancel₀ _ hrcpos.ne']
  have hμ0 : 0 ≤ μδ := le_trans (by unfold TowerData.muBar; positivity) hμ
  have hL1 : 1 ≤ Real.log (T.pl.N 1) := by linarith
  have hG : Real.log (T.pl.N 1) ≤ T.gaugeL Cd 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    rw [← hN1]
    calc Real.log (T.pl.N 1) = Real.log (T.pl.N 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (T.pl.N 1) ^ Cd (T.pl.P 1).β := Real.rpow_le_rpow_of_exponent_le hL1 hCd1
  have hG0 : 0 ≤ T.gaugeL Cd 1 := by linarith
  have hpow : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) := Real.rpow_nonneg hNpos.le _
  have h16 : g.r₀ + ρ ≤ 16 * T.gaugeL Cd 1 := by linarith
  calc ‖T.xcDot u‖ = T.muBar u * T.rc u := hxd
    _ ≤ μδ * (g.r₀ + ρ) := mul_le_mul hμ hrcle hrcpos.le hμ0
    _ ≤ (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1) * (16 * T.gaugeL Cd 1) :=
        mul_le_mul hμδ h16 (by linarith) (mul_nonneg hpow hG0)
    _ = 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1 ^ 2 := by ring

/-- With `P₁ ≤ N₁^(1/320)` the centre speed is at most 1. -/
theorem base_nodes_ring_aux_xcDot_le_one_mu {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (Cx : ℝ → ℝ) (t₁ : ℝ)
    (hNpos : 0 < T.pl.N 1) (hβ : T.betaL 1 = 1 / 80) (hlog4 : 4 ≤ Real.log (T.pl.N 1))
    (hspeed : ∀ u ∈ Icc 0 t₁, ‖T.xcDot u‖ ≤
      16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cx 1 ^ 2)
    (hG0 : 0 ≤ T.gaugeL Cx 1) (hGx : T.gaugeL Cx 1 ≤ T.pl.N 1 ^ ((1 : ℝ) / 320)) :
    ∀ u ∈ Icc 0 t₁, ‖T.xcDot u‖ ≤ 1 := by
  intro u hu
  refine (hspeed u hu).trans ?_
  rw [hβ]
  have hN1 : 1 ≤ T.pl.N 1 := by
    by_contra h
    push Not at h
    have := Real.log_nonpos hNpos.le h.le
    linarith
  have hG2 : T.gaugeL Cx 1 ^ 2 ≤ (T.pl.N 1 ^ ((1 : ℝ) / 320)) ^ 2 := pow_le_pow_left₀ hG0 hGx 2
  have hsq : (T.pl.N 1 ^ ((1 : ℝ) / 320)) ^ 2 = T.pl.N 1 ^ ((1 : ℝ) / 160) := by cas
  have hp0 : 0 ≤ T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have h1 : 16 * T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * T.gaugeL Cx 1 ^ 2 ≤
      16 * T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * T.pl.N 1 ^ ((1 : ℝ) / 160) := by nlinarith
  refine h1.trans ?_
  rw [mul_assoc, ← Real.rpow_add hNpos]
  norm_num
  have hN16 : (16 : ℝ) ≤ T.pl.N 1 := by
    have h := Real.exp_le_exp.2 hlog4
    rw [Real.exp_log hNpos] at h
    refine le_trans ?_ h
    have : Real.exp 1 > 2.7 := by cega
    calc (16 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_one_rpow, ← Real.rpow_natCast]; norm_num
  have hinv : T.pl.N 1 ^ (-(63 / 32 : ℝ)) ≤ T.pl.N 1 ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  calc 16 * T.pl.N 1 ^ (-(63 / 32 : ℝ)) ≤
        16 * T.pl.N 1 ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 16 / T.pl.N 1 := by rw [Real.rpow_neg_one]; ring
    _ ≤ 1 := by rw [div_le_one hNpos]; exact hN16

/-- The ring site jet bounds of the base layer at `s` when the base node stays within
`2 N₁^(-2+2β₁) P₁` of the centre. -/
theorem base_nodes_ring_aux_G1_siteJets {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Cn Cε : ℝ → ℝ)
    (b : RingBaseParams g)
    (T : TowerData g κc Pr) (hB : T.BaseOKRing Cn b) (s : ℝ) (hs0 : 0 ≤ s)
    (hψsm : ContinuousOn T.pl.ψ (Icc 0 s))
    (hOm0 : |T.pl.Om0 s| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0))
    (hxc : ContDiffOn ℝ 1 T.xc (Icc 0 s))
    (hdtot : T.dTot 0 s ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1)
    (hcore : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hroom : 8 * (1 + T.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T.gaugeL Cn 1 ≤ T.gaugeL Cε 1)
    (hconj : Real.exp (-1e-7) ≤ T.conjFactor 0 s ∧ T.conjFactor 0 s ≤ Real.exp 1e-7)
    (hnode0 : ‖T.nodeRel 0 s‖ ≤ 2 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1)) :
    SiteJetBoundsRing T (T.epsJRing Cε) 0 s :=
  base_siteJets_along_run Cn Cε b T hB s hs0 hψsm hOm0 hB.node_zero hxc hdtot hcore
    hroom hconj hnode0

/-- With the base node within `ρ ≤ 5·10⁻⁸ r₀`, the conjugation factor of the base layer is
`(r₀ + x₀,₁)/r₀`, within `ρ/r₀` of 1 and within `e^(±10⁻⁷)`. -/
private theorem base_nodes_ring_aux_G1_conj0 {g : RingGeom} {κc : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T : TowerData g κc Pr) (hB : T.BaseOKRing Cg b) (s ρ : ℝ) (hnode : ‖T.node 0 s‖ ≤ ρ)
    (hρ : ρ ≤ 5e-8 * g.r₀) :
    T.conjFactor 0 s = (g.r₀ + (T.node 0 s) 1) / g.r₀ ∧ |T.conjFactor 0 s - 1| ≤ ρ / g.r₀ ∧
      Real.exp (-1e-7) ≤ T.conjFactor 0 s ∧ T.conjFactor 0 s ≤ Real.exp 1e-7 := by
  have hr0 := g.r₀_pos
  have ht0 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0; rw [show (0 : ℕ) - 1 = 0 from rfl]; exact hB.t_zero
  have heq : T.conjFactor 0 s = (g.r₀ + (T.node 0 s) 1) / g.r₀ := by
    unfold TowerData.conjFactor RingGeom.rad Ring3D.rr
    rw [ht0, hB.node_zero]
    simp
  have hx1 : |(T.node 0 s) 1| ≤ ρ := by
    have h := PiLp.norm_apply_le (T.node 0 s) 1
    rw [Real.norm_eq_abs] at h
    exact h.trans hnode
  have hdev : T.conjFactor 0 s - 1 = (T.node 0 s) 1 / g.r₀ := by grind
  have habs : |T.conjFactor 0 s - 1| ≤ ρ / g.r₀ := by
    rw [hdev, abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_right hx1 hr0.le
  have hsmall : |T.conjFactor 0 s - 1| ≤ 5e-8 := by
    refine habs.trans ?_
    rw [div_le_iff₀ hr0]; linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hsmall
  refine ⟨heq, habs, ?_, ?_⟩
  · have h1 : Real.exp (-1e-7) ≤ 1 - 5e-8 := by cega
    linarith
  · have h2 : (1 : ℝ) + 5e-8 ≤ Real.exp 1e-7 := by cega
    linarith

/-- On the base stage the integrated conjugated base shear `Λ_k = ∫ |conjFactor Ω₀|` is monotone,
starts at 0, and is at most `13/ψ₀(1)` at `t₁`. -/
private theorem base_nodes_ring_aux_G1_Lambda {g : RingGeom} {κc : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T : TowerData g κc Pr) (hB : T.BaseOKRing Cg b) (t₁ : ℝ) (ht₁ : T.pl.manStart 1 ≤ t₁)
    (hreg : T.RunRegular 0 t₁) (hψ : ContinuousOn T.pl.ψ (Icc 0 t₁))
    (hOm : ∀ s ∈ Icc 0 t₁, |T.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (κc * T.pl.base.A0))
    (hconj : ∀ s ∈ Icc 0 t₁, Real.exp (-1e-7) ≤ T.conjFactor 0 s ∧ T.conjFactor 0 s ≤ Real.exp 1e-7)
    (hman : t₁ - T.pl.manStart 1 ≤ 3.8 / (T.pl.psi0 1 * Real.sqrt (κc * T.pl.base.A0)))
    (hψpos : 0 < T.pl.psi0 1) :
    ∃ Λk : ℝ → ℝ, Λk (T.pl.t 0) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t 0) t₁) ∧
      (∀ u ∈ Icc (T.pl.t 0) t₁, HasDerivWithinAt Λk |T.conjFactor 0 u *
        T.pl.Omega 0 u| (Icc (T.pl.t 0) t₁) u) ∧
      Λk t₁ ≤ 13 / T.pl.psi0 1 := by
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  rw [ht0]
  set ms := T.pl.manStart 1 with hms
  set σ₀ := Real.sqrt (κc * T.pl.base.A0)
  have hσpos : 0 < σ₀ := Real.sqrt_pos.2 (by rw [hB.normalisation]; norm_num)
  have hms0 : 0 ≤ ms := by
    rw [hms, hB.manStart1]; exact div_nonneg T.pl.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have h0t : (0 : ℝ) ≤ t₁ := hms0.trans ht₁
  have hΩeq : ∀ u, T.pl.Omega 0 u = T.pl.Om0 u := fun u ↦ by
    unfold Tower.TowerData.Omega; rw [ite_eq_left rfl]
  have hsin : ContinuousOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (Icc 0 t₁) :=
    Real.continuous_sin.comp_continuousOn hψ
  have hOmC : ContinuousOn T.pl.Om0 (Icc 0 t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := t₁)
      (f := fun τ ↦ Real.sin (T.pl.ψ τ)) (by rw [uIcc_of_le h0t]; exact hsin.integrableOn_Icc)
    rw [uIcc_of_le h0t] at h
    unfold Tower.TowerData.Om0
    exact continuousOn_const.mul h
  have htIn0 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0; rw [show (0 : ℕ) - 1 = 0 from rfl]; exact ht0
  have hnodeC : ContinuousOn (T.node 0) (Icc 0 t₁) := by
    have h := (hreg.nodes 0 (Nat.zero_le _)).continuousOn; rwa [htIn0] at h
  have hcC : ContinuousOn (T.conjFactor 0) (Icc 0 t₁) := by
    have hden : g.rad (T.node 0 (T.pl.tIn 0)) = g.r₀ := by
      unfold RingGeom.rad Ring3D.rr; rw [htIn0, hB.node_zero]; simp
    have e : T.conjFactor 0 = fun u ↦ (g.r₀ + (T.node 0 u) 1) / g.r₀ := by
      funext u; unfold TowerData.conjFactor; rw [hden]; rfl
    rw [e]
    refine ContinuousOn.div_const (continuousOn_const.add ?_) _
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp_continuousOn hnodeC
  set f : ℝ → ℝ := fun u ↦ |T.conjFactor 0 u * T.pl.Omega 0 u| with hf
  have hfC : ContinuousOn f (Icc 0 t₁) := by
    have e : f = fun u ↦ |T.conjFactor 0 u * T.pl.Om0 u| := by funext u; rw [hf]; simp only [hΩeq]
    rw [e]; exact continuous_abs.comp_continuousOn (hcC.mul hOmC)
  have hf0 : ∀ u, 0 ≤ f u := fun u ↦ abs_nonneg _
  have hwin : ∀ u, 0 ≤ u → u ≤ ms → T.pl.Om0 u = 0 := by
    intro u hu0 hu1
    unfold Tower.TowerData.Om0
    have e : ∫ τ in (0 : ℝ)..u, Real.sin (T.pl.ψ τ) = ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hu0] at hτ
      show Real.sin (T.pl.ψ τ) = 0
      rw [hB.free_window τ ⟨hτ.1, by rw [← hB.manStart1]; exact hτ.2.trans hu1⟩, Real.sin_zero]
    rw [e, intervalIntegral.integral_zero, mul_zero]
  have hexp : Real.exp (1e-7 : ℝ) ≤ 1.001 := by cega
  have hpt : ∀ u ∈ Icc 0 t₁, f u ≤ 1.001 * (33 / 10 * σ₀) := by
    intro u hu
    have hc : |T.conjFactor 0 u| ≤ 1.001 := by
      have h := hconj u hu
      rw [abs_le]; constructor
      · linarith [Real.exp_pos (-1e-7 : ℝ), h.1]
      · exact h.2.trans hexp
    change |T.conjFactor 0 u * T.pl.Omega 0 u| ≤ _
    rw [abs_mul, hΩeq]
    exact mul_le_mul hc (hOm u hu) (abs_nonneg _) (by norm_num)
  have hzero : ∀ u ∈ Icc 0 ms, f u = 0 := by grind
  refine ⟨fun u ↦ ∫ v in (0 : ℝ)..u, f v, by simp, ?_, ?_, ?_⟩
  · intro a ha b' hb hab
    change ∫ v in (0 : ℝ)..a, f v ≤ ∫ v in (0 : ℝ)..b', f v
    have hia : IntervalIntegrable f volume 0 a :=
      (hfC.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
    have hab' : IntervalIntegrable f volume a b' :=
      (hfC.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add_adjacent_intervals hia hab']
    have : 0 ≤ ∫ v in a..b', f v := intervalIntegral.integral_nonneg hab (fun u _ ↦ hf0 u)
    linarith
  · intro u hu
    have hint : IntervalIntegrable f volume 0 u :=
      (hfC.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
    have hmeas : StronglyMeasurableAtFilter f (𝓝[Icc 0 t₁] u) volume :=
      hfC.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
    have hcont : ContinuousWithinAt f (Icc 0 t₁) u := hfC u hu
    have : Fact (u ∈ Icc 0 t₁) := ⟨hu⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
  · change ∫ v in (0 : ℝ)..t₁, f v ≤ 13 / T.pl.psi0 1
    have hi1 : IntervalIntegrable f volume 0 ms :=
      (hfC.mono (Icc_subset_Icc_right ht₁)).intervalIntegrable_of_Icc hms0
    have hi2 : IntervalIntegrable f volume ms t₁ :=
      (hfC.mono (Icc_subset_Icc_left hms0)).intervalIntegrable_of_Icc ht₁
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : ∫ v in (0 : ℝ)..ms, f v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by
        rw [uIcc_of_le hms0] at hu; exact hzero u hu)]
      simp
    have h2 : ∫ v in ms..t₁, f v ≤ 1.001 * (33 / 10 * σ₀) * (t₁ - ms) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := ms) (b := t₁)
          (C := 1.001 * (33 / 10 * σ₀))
        (f := f) (fun x hx ↦ by
          rw [uIoc_of_le ht₁] at hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hpt x ⟨hms0.trans hx.1.le, hx.2⟩)
      have hnn : 0 ≤ ∫ v in ms..t₁, f v := intervalIntegral.integral_nonneg ht₁ (fun u _ ↦ hf0 u)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ t₁ - ms)] at hb
      exact hb
    have hlen : σ₀ * (t₁ - ms) ≤ 3.8 / T.pl.psi0 1 := by
      have h := mul_le_mul_of_nonneg_left hman hσpos.le
      have e : σ₀ * (3.8 / (T.pl.psi0 1 * σ₀)) = 3.8 / T.pl.psi0 1 := by grind
      rw [e] at h; exact h
    calc (∫ v in (0 : ℝ)..ms, f v) + ∫ v in ms..t₁, f v ≤
          0 + 1.001 * (33 / 10 * σ₀) * (t₁ - ms) := by rw [h1]; linarith [h2]
      _ = 1.001 * (33 / 10) * (σ₀ * (t₁ - ms)) := by ring
      _ ≤ 1.001 * (33 / 10) * (3.8 / T.pl.psi0 1) := mul_le_mul_of_nonneg_left hlen (by norm_num)
      _ = (1.001 * (33 / 10) * 3.8) / T.pl.psi0 1 := by ring
      _ ≤ 13 / T.pl.psi0 1 := div_le_div_of_nonneg_right (by norm_num) hψpos.le

/-- `C²` bounds for the background of layer 1 near the centre on the base stage, from the recipe
hypotheses with gauge `G`. -/
private theorem base_nodes_ring_aux_G1_C2 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (t₁ : ℝ)
    {R : Layer.NodeRecipeKin κc (T.pl.P 1).M (T.nbg 1 t₁)} {Kc : Layer.S4Const} {Nprev Cx : ℝ}
    (hRH : Layer.RecipeHyp (T.pl.P 1) R Kc Nprev Cx) (G : ℝ) (hG : Kc.P ≤ G)
    (hβ : (T.pl.P 1).β = 1 / 80) (hL : 632 ≤ Real.log (T.pl.N 1))
    (hr₀ : 1 / Real.log (T.pl.N 1) ≤ g.r₀)
    (hdist : ∀ u ∈ Icc (T.pl.t 0) t₁, ‖T.nodeRel 1 u‖ ≤ T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β)) :
    ∀ u ∈ Icc (T.pl.t 0) t₁, ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N 1 ^
      (-2 + 9 / 4 * (T.pl.P 1).β)),
      DifferentiableAt ℝ (T.Vlt 1 u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt 1 u)) x ∧
      ‖fderiv ℝ (T.Vlt 1 u) x‖ ≤ 4 * G ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt 1 u)) x‖ ≤ 8 * G ^ 3 := by
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hNpos : 0 < T.pl.N 1 := by rw [hN1]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hL0 : 0 < Real.log (T.pl.N 1) := by linarith
  have hNe : Real.exp 1 ≤ T.pl.N 1 := by
    rw [← Real.exp_log hNpos]; exact Real.exp_le_exp.2 (by linarith)
  have htIn : T.pl.tIn 1 = T.pl.t 0 := rfl
  have hNinv : T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) < 1 / (4 * Real.log (T.pl.N 1)) := by
    set L := Real.log (T.pl.N 1) with hLd
    have hN : T.pl.N 1 = Real.exp L := by rw [hLd, Real.exp_log hNpos]
    have h1 : T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) ≤ T.pl.N 1 ^ (-1 : ℝ) := by
      rw [hβ]
      exact Real.rpow_le_rpow_of_exponent_le
          (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by norm_num)
    have h2 : T.pl.N 1 ^ (-1 : ℝ) = (Real.exp L)⁻¹ := by rw [Real.rpow_neg_one, hN]
    have h3 : 4 * L < Real.exp L := by
      have h4 : Real.exp L = Real.exp (L / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      have h5 : 1 + L / 2 ≤ Real.exp (L / 2) := by have := Real.add_one_le_exp (L / 2); linarith
      have h6 : (1 + L / 2) ^ 2 ≤ Real.exp (L / 2) ^ 2 := by gcongr
      nlinarith
    have h7 : (Real.exp L)⁻¹ < 1 / (4 * L) := by
      rw [inv_lt_comm₀ (Real.exp_pos L) (by positivity), one_div, inv_inv]; exact h3
    linarith [h2 ▸ h1]
  have hr : ∀ u ∈ Icc (T.pl.tIn 1) t₁,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β)),
      ‖x - T.nodeRel 1 u‖ < 2 ∧ x - T.nodeRel 1 u ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro u hu x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 := hdist u (htIn ▸ hu)
    have hy : ‖x - T.nodeRel 1 u‖ ≤ 3 * T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) := by
      calc ‖x - T.nodeRel 1 u‖ ≤ ‖x‖ + ‖T.nodeRel 1 u‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have h4L : 3 * (1 / (4 * Real.log (T.pl.N 1))) ≤ 3 * g.r₀ / 4 := by
      have : 1 / (4 * Real.log (T.pl.N 1)) = (1 / Real.log (T.pl.N 1)) / 4 := by field_simp
      rw [this]; linarith
    have hquarter : 1 / (4 * Real.log (T.pl.N 1)) ≤ 1 / (4 * 632) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine ⟨by linarith, ?_⟩
    change -(3 * g.r₀ / 4) < (x - T.nodeRel 1 u) 1
    have h5 : |(x - T.nodeRel 1 u) 1| ≤ ‖x - T.nodeRel 1 u‖ := abs_apply_le_norm _ 1
    have h6 := (abs_le.mp h5).1
    nlinarith
  intro u hu
  exact olderBackground_C2_near_site_aux_C2 T 1 t₁ hRH (P := G) hG (by linarith [Kc.P_one])
      hr u (htIn ▸ hu)

/-- `1/157 ≤ 0.45/√2 · (10⁵)^(-1/3)`. -/
private theorem base_nodes_ring_aux_G1_psi0_lb :
    (1 : ℝ) / 157 ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hs2 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans
      (le_of_eq (Real.sqrt_sq (by norm_num)))
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h1 : (0.3 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ hspos]; nlinarith
  set y : ℝ := (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) with hy
  have hypos : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hy3 : y ^ 3 = (1e5 : ℝ)⁻¹ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hy47 : (1 : ℝ) / 47 ≤ y := by
    by_contra h
    push Not at h
    have h2 : y ^ 3 < ((1 : ℝ) / 47) ^ 3 := pow_lt_pow_left₀ h hypos.le (by norm_num)
    rw [hy3] at h2; norm_num at h2
  calc (1 : ℝ) / 157 ≤ 0.3 * (1 / 47) := by norm_num
    _ ≤ 0.45 / Real.sqrt 2 * y := mul_le_mul h1 hy47 (by norm_num) (by positivity)

/-- Numerical facts for row 13 on the base stage with `log N ≥ 10⁵` and `ψ ≥ 1/157`: the error
budgets are at most `1/2` and `1/16`, and `σ ≤ N^(1/320)`. -/
private theorem base_nodes_ring_aux_G1_num (N G σ t ψ : ℝ) (hN : 0 < N)
    (hL : (1e5 : ℝ) ≤ Real.log N)
    (hG : G ≤ N ^ ((1 : ℝ) / 320)) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 317) (ht0 : 0 ≤ t) (ht : t ≤ Real.log N)
    (hψ : 0 < ψ) (hψ' : 1 / ψ ≤ 157) :
    N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * σ * t * (10 / ψ) ≤ 1 / 2 ∧
    N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * σ * t * (1 + 0 + 13 / ψ) * (10 / ψ) ≤ 1 / 16 ∧
    σ ≤ N ^ ((1 / 80 : ℝ) / 4) := by
  set L := Real.log N with hLdef
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have hNL : N = Real.exp L := by rw [hLdef, Real.exp_log hN]
  have hN1 : 1 ≤ N := by rw [hNL]; exact Real.one_le_exp hL0
  have hε : N ^ (-2 + 2 * (1 / 80 : ℝ)) * G ≤ N⁻¹ := by
    calc N ^ (-2 + 2 * (1 / 80 : ℝ)) * G ≤ N ^ (-2 + 2 * (1 / 80 : ℝ)) * N ^ ((1 : ℝ) / 320) :=
          mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hN.le _)
      _ = N ^ (-2 + 2 * (1 / 80 : ℝ) + 1 / 320) := by rw [← Real.rpow_add hN]
      _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N⁻¹ := Real.rpow_neg_one N
  have hL4 : L ^ 4 / 24 ≤ N := by
    have h24 : L ^ 4 / 24 = L ^ 4 / (Nat.factorial 4 : ℕ) := by norm_num [Nat.factorial]
    rw [h24, hNL]; exact Real.pow_div_factorial_le_exp L hL0 4
  have hNinv : N⁻¹ ≤ 24 / L ^ 4 := by
    rw [inv_le_comm₀ hN (by positivity), inv_div]; exact hL4
  have hψ10 : 10 / ψ ≤ 1570 := by grind
  have hψ13 : 1 + 0 + 13 / ψ ≤ 2042 := by grind
  have hψ10' : 0 ≤ 10 / ψ := by positivity
  have hψ13' : 0 ≤ 1 + 0 + 13 / ψ := by positivity
  have hA : N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * σ * t ≤ 24 / L ^ 4 * 317 * L := by
    have h1 : N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * σ * t ≤ N⁻¹ * 317 * L :=
      mul_le_mul (mul_le_mul hε hσ hσ0 (by positivity)) ht ht0 (by positivity)
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNinv (by norm_num)) hL0
  have hL3 : (1e5 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : 24 / L ^ 4 * 317 * L = 24 * 317 / L ^ 3 := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · calc N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * σ * t * (10 / ψ) ≤
          (24 / L ^ 4 * 317 * L) * 1570 := mul_le_mul hA hψ10 hψ10' (by positivity)
      _ = 24 * 317 * 1570 / L ^ 3 := by rw [key]; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [hL3]
  · calc N ^ (-2 + 2 * (1 / 80 : ℝ)) * G * σ * t * (1 + 0 + 13 / ψ) * (10 / ψ) ≤
          (24 / L ^ 4 * 317 * L) * 2042 * 1570 :=
          mul_le_mul (mul_le_mul hA hψ13 hψ13' (by positivity)) hψ10 hψ10' (by positivity)
      _ = 24 * 317 * 2042 * 1570 / L ^ 3 := by rw [key]; ring
      _ ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; nlinarith [hL3]
  · have h1 : N ^ ((1 / 80 : ℝ) / 4) = Real.exp (L / 320) := by
      rw [hNL, ← Real.exp_mul]; ring_nf
    have h2 : (317 : ℝ) ≤ Real.exp (L / 320) := by
      have h3 : 1 + L / 320 + (L / 320) ^ 2 / 2 ≤ Real.exp (L / 320) :=
        Real.quadratic_le_exp_of_nonneg (by positivity)
      nlinarith
    rw [h1]; exact hσ.trans h2

/-- `LnodeGrow` for the first layer on the base stage, from row 13 with the base data, the recipe
hypotheses, the next rate bound and `BaseAlongRun`. -/
theorem base_nodes_ring_aux_G1 (g : RingGeom) (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cr Cb Cd Cg Cε : ℝ → ℝ) (hCr : ∀ β : ℝ, Cr β ≤ Cg β) (hCε : ∀ β : ℝ, Cg β ≤ Cε β)
    (hCbCd : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 →
      Cr β + Cb β + max (NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ) 0 + 2 ≤ Cd β)
    (hCdg : ∀ β : ℝ, Cd β + 1 ≤ Cg β)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme) (hcD : c.D ≤ rbD2)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase : T.pl.base = T₀.pl.base) (hreg : T.RunRegular 0 (T.pl.t 1))
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (hβ : (T.pl.P 1).β = 1 / 80)
    (hlogT : T.pl.t 1 ≤ Real.log (T.pl.N 1))
    (Nrow : ℝ → ℝ)
    (EnFloor NEn NCd : ℝ → ℝ)
    (hNR : NodeRowsBound g b.kapC Pr K hK χ₀ hχ η b Cr Cd Cg EnFloor NEn NCd Nrow)
    (hthrCd : NCd (1 / 80) ≤ T.pl.N 1)
    (hvlip1 : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ x : R2, T.pl.uL 1 u x =
        Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u (x - T.nodeRel 1 u)) ∧
        (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ‖Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
            NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ *
            6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^
              (-2 + 3 / 2 * (T.pl.P 1).β)) ∧
        (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ δ : R2, ‖δ‖ ≤ T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) →
          |inner ℝ ((‖R.xi (T.pl.P 1).N u‖)⁻¹ • R.xi (T.pl.P 1).N u)
            (Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
              NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ *
            6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^
              (-2 + (T.pl.P 1).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), |ωk1 u| ≤
              6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^ ((T.pl.P 1).β / 2) *
            (NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
              NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ δ : R2, ‖δ‖ ≤
              T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) →
            ‖Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u δ -
              Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi 1 u)))
                  (Layer.perp (Tower.unitVec (T.pl.xi 1 u))) δ‖ ≤
              6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) *
                (NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
                  NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ) *
                (T.pl.N 1 ^ (-(3 / 2 * (T.pl.P 1).β)) * ‖δ‖ +
                  T.pl.N 1 ^ (1 + (T.pl.P 1).β / 2) * ‖δ‖ ^ 2))))
    (hσw1 : ∀ (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1))),
              T.IsKinOnRing 1 (T.pl.t 1) R →
      Layer.sigmaNext b.kapC Pr (T.pl.P 1) R (T.pl.N 0) (T.pl.t 1) ≤
              T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1)
    (μδ ρ κδ : ℝ)
              (hAlong : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cr b μδ ρ κδ)
    (hρ : ρ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1)
    (hsizes : (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).sizes T Cr 1 (T.pl.t 1))
    (hman : T.pl.t 1 - T.pl.manStart 1 ≤ 3.8 / (T.pl.psi0 1 * Real.sqrt (b.kapC * T.pl.base.A0)))
    (hroom : 8 * (1 + T.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T.gaugeL Cg 1 ≤ T.gaugeL Cε 1)
    (hNA : (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
              g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤ Real.log (T.pl.N 1))
    (hgaugeN : T.gaugeL Cε 1 ≤ T.pl.N 1 ^ ((1 : ℝ) / 320))
    (hcore : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
 :
    T.LnodeGrow Cd 1 (T.pl.tIn 1) (T.pl.t 1) := by
  have hP0 : (T.pl.P 0).psi0 = (T.pl.P 1).psi0 := by
    have hP0eq : T.pl.P 0 = T₀.pl.P 0 := (hrun.agrees.pl.params 0 le_rfl).1
    obtain ⟨hs0, ha0⟩ := hT₀.sched0
    unfold Layer.LayerParams.psi0
    rw [hP0eq, hs0, ha0, hB.steer1, hB.units1, hbase, hT₀.base]
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hNpos : 0 < T.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hβ1 : T.betaL 1 = 1 / 80 := hβ
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hr2 : 2 ≤ g.r₀ + g.r₀⁻¹ := by
    have h0 := g.r₀_pos
    have : g.r₀ + g.r₀⁻¹ - 2 = (g.r₀ - 1) ^ 2 / g.r₀ := by field_simp; ring
    have h1 : 0 ≤ (g.r₀ - 1) ^ 2 / g.r₀ := by positivity
    linarith
  have hσ316 : (316 : ℝ) ≤ Real.sqrt (b.kapC * T.pl.base.A0) := by
    rw [hκA]; exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hlogBig : (1e5 : ℝ) ≤ Real.log (T.pl.N 1) := by
    have h1 : Real.sqrt (b.kapC * T.pl.base.A0) / 2 ≤ T.pl.base.N0 := hB.N0_ge
    have h2 := T.pl.base.A0_ge
    have h4 := b.Gbar0_pos
    have h5 : 0 ≤ b.ell0⁻¹ := inv_nonneg.2 b.ell0_pos.le
    have hsum : (475 : ℝ) ≤ T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
        b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ := by
      linarith
    have hsq := pow_le_pow_left₀ (by norm_num) hsum 2
    have : (1e5 : ℝ) ≤ (475 : ℝ) ^ 2 := by norm_num
    linarith
  have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by linarith
  have hlog1' : 1 ≤ Real.log (T.pl.P 1).N := by rwa [← hN1]
  have hNge1 : 1 ≤ T.pl.N 1 := by
    by_contra h
    push Not at h
    have := Real.log_nonpos hNpos.le h.le
    linarith
  have hNe : Real.exp 1 ≤ T.pl.N 1 := by
    rw [← Real.exp_log hNpos]; exact Real.exp_le_exp.2 hlog1
  have hgpos : ∀ C : ℝ → ℝ, 0 < T.gaugeL C 1 := fun C ↦ by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; exact Real.rpow_pos_of_pos (by linarith) _
  have hgmono : ∀ C C' : ℝ → ℝ, C (1 / 80) ≤ C' (1 / 80) → T.gaugeL C 1 ≤ T.gaugeL C' 1 :=
    fun C C' h ↦ by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [hβ];
        exact Real.rpow_le_rpow_of_exponent_le hlog1' h
  have hgdg : T.gaugeL Cd 1 ≤ T.gaugeL Cg 1 := hgmono Cd Cg (by linarith [hCdg (1 / 80)])
  have hgge : T.gaugeL Cg 1 ≤ T.gaugeL Cε 1 := hgmono Cg Cε (hCε _)
  have hgde : T.gaugeL Cd 1 ≤ T.gaugeL Cε 1 := hgdg.trans hgge
  obtain ⟨hη', ρ', hρ', hf1', hrows', hκ', hCr', _, _, hCd13, hNCd, -⟩ := hNR
  have hCr644 : (644 : ℝ) ≤ Cr (1 / 80) := by
    have h := hCr' (1 / 80) (by norm_num) le_rfl; norm_num at h; linarith
  have hgbd : T.gaugeL Cb 1 ≤ T.gaugeL Cd 1 := hgmono Cb Cd (by
    have h := hCbCd (1 / 80) (by norm_num) le_rfl
    linarith [le_max_right (NvlCRingOf g K hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ) 0])
  have hgr1 : 1 ≤ T.gaugeL Cr 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [hβ]; exact Real.one_le_rpow
        hlog1' (by linarith)
  have hthr : row13Thr g b.kapC Pr K hK χ₀ hχ Cr Cd hCd13 (T.pl.P 1).β ≤ T.pl.N 1 := by
    rw [hβ, show row13Thr g b.kapC Pr K hK χ₀ hχ Cr Cd hCd13 = NCd from hNCd.symm]; exact hthrCd
  have hβr : 0 < (T.pl.P 1).β ∧ (T.pl.P 1).β ≤ 1 / 80 := by rw [hβ]; norm_num
  have hγ : T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) := by grind
  obtain ⟨hpr, hagm, hmsle, hov, hsl, -, _⟩ :=
    base_nodes_ring_aux_alongAnte K hK χ₀ hχ η Cg Cg b p T₀ T Λ₁ hT₀ c hrun hB hag
  have hB' : T.BaseOKRing Cr b := baseOKRing_exponent_irrel T Cg Cr b hB
  have hhor : T.pl.t 1 ≤ T.pl.manStart 1 + 4 / T.pl.varpiS 0 := hdrive.2
  have halong := hAlong.along T c (T.pl.t 1) hpr hB' hcD hhor hreg hagm le_rfl hmsle
      (hov _ le_rfl) (hsl _ le_rfl)
  obtain ⟨hpde, -, hconf, -, -, -, _, μb, κb, εD, _, _, _, _⟩ := halong
  have hpde' : T.StagePDEAtRing Cr 1 (T.pl.t 1) := by have h := hpde; rwa [min_self] at h
  obtain ⟨R, hR, -, Kc, hRH, -, -⟩ := hpde'
  have hρg : ρ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 :=
    hρ.trans (mul_le_mul_of_nonneg_left (hgbd.trans hgdg) (Real.rpow_nonneg hNpos.le _))
  have hdtot : ∀ u ∈ Icc 0 (T.pl.t 1), T.dTot 0 u ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 :=
    fun u hu ↦ (hconf u hu).2.2.1.trans hρg
  have hkin : T.NodeKinematics 0 (T.pl.t 1) := hrun.nodeKin
  have hψsm : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t 1)) := hrun.smooth
  have hLgr : Real.log (T.pl.N 1) ≤ 2 * T.gaugeL Cr 1 := by
    have h1 : Real.log (T.pl.N 1) ≤ T.gaugeL Cr 1 := by
      unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [hβ, ← hN1]
      have := Real.rpow_le_rpow_of_exponent_le hlog1 (show (1 : ℝ) ≤ Cr (1 / 80) by linarith)
      rwa [Real.rpow_one] at this
    linarith [hgpos Cr]
  have hera27 : T.pl.t 1 - T.pl.t 0 ≤ 2 * T.gaugeL Cr (0 + 1) := by
    rw [ht0, sub_zero]; exact hlogT.trans hLgr
  have hord : ∀ m, m ≤ 0 → T.pl.tIn m ≤ T.pl.t 0 := by
    intro m hm; obtain rfl := Nat.le_zero.mp hm; exact le_rfl
  have hLN : Real.log (T.pl.N 1) ^ 4 / 24 ≤ T.pl.N 1 := by
    have h24 : Real.log (T.pl.N 1) ^ 4 / 24 = Real.log (T.pl.N 1) ^ 4 / (Nat.factorial 4 : ℕ) := by
      norm_num [Nat.factorial]
    have h := Real.pow_div_factorial_le_exp (Real.log (T.pl.N 1)) (by linarith) 4
    rw [Real.exp_log hNpos] at h; rw [h24]; exact h
  have hNinv : T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) ≤ (T.pl.N 1)⁻¹ := by
    rw [hβ, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
  have hρpow : ρ ≤ T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) := by
    refine hρ.trans ?_
    have h1 : T.gaugeL Cb 1 ≤ T.pl.N 1 ^ ((1 : ℝ) / 320) := (hgbd.trans hgde).trans hgaugeN
    calc T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1 ≤
          T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.pl.N 1 ^ ((1 : ℝ) / 320) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
      _ = T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) := by rw [← Real.rpow_add hNpos, hβ1, hβ]; norm_num
  have hr₀L : 1 / Real.log (T.pl.N 1) ≤ g.r₀ := by
    have h1 : g.r₀⁻¹ ≤ Real.log (T.pl.N 1) := by
      set S : ℝ := T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
          g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ with hSdef
      have h2 := T.pl.base.N0_pos; have h3 := T.pl.base.A0_ge; have h4 := b.Gbar0_pos
      have h5 : 0 ≤ b.ell0⁻¹ := inv_nonneg.2 b.ell0_pos.le; have h6 :=
        Real.sqrt_nonneg (b.kapC * T.pl.base.A0); have h7 := g.r₀_pos
      have hs : g.r₀⁻¹ ≤ S := by rw [hSdef]; linarith
      have hs1 : 1 ≤ S := by rw [hSdef]; linarith
      exact hs.trans ((le_self_pow₀ hs1 two_ne_zero).trans hNA)
    rw [one_div, inv_le_comm₀ (by linarith) g.r₀_pos]; exact h1
  have hρr : ρ ≤ 5e-8 * g.r₀ := by
    have h1 : ρ ≤ (T.pl.N 1)⁻¹ := hρpow.trans hNinv
    have h2 : (T.pl.N 1)⁻¹ ≤ 24 / Real.log (T.pl.N 1) ^ 4 := by
      rw [inv_le_comm₀ hNpos (by positivity), inv_div]; exact hLN
    have h3 : 24 / Real.log (T.pl.N 1) ^ 4 ≤ 5e-8 * (1 / Real.log (T.pl.N 1)) := by
      rw [div_le_iff₀ (by positivity)]
      have hL3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1e5) hlogBig 3
      have : 5e-8 * (1 / Real.log (T.pl.N 1)) * Real.log (T.pl.N 1) ^ 4 =
          5e-8 * Real.log (T.pl.N 1) ^ 3 := by
        field_simp
      rw [this]; linarith [show ((1e5 : ℝ)) ^ 3 = 1e15 by norm_num]
    linarith [mul_le_mul_of_nonneg_left hr₀L (by norm_num : (0 : ℝ) ≤ 5e-8)]
  have hψc : ContinuousOn T.pl.ψ (Icc 0 (T.pl.t 1)) := hψsm.continuousOn
  have hOm33 : ∀ s ∈ Icc 0 (T.pl.t 1), |T.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T.pl.base.A0) :=
    fun s hs ↦ (hdrive.1 s hs).2.2.2.1
  have hconj : ∀ s ∈ Icc 0 (T.pl.t 1), Real.exp (-1e-7) ≤ T.conjFactor 0 s ∧
      T.conjFactor 0 s ≤ Real.exp 1e-7 := fun s hs ↦ by
    have h := base_nodes_ring_aux_G1_conj0 T hB s ρ (hconf s hs).2.2.2.2.2.2.2.2.2.2.1 hρr
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hSJ : ∀ s ∈ Icc 0 (T.pl.t 1), SiteJetBoundsRing T (T.epsJRing Cε) 0 s := fun s hs ↦ by
    refine base_nodes_ring_aux_G1_siteJets Cg Cε b T hB s hs.1
        (hψc.mono (Icc_subset_Icc_right hs.2))
      (by have := hOm33 s hs; norm_num at this ⊢; exact this)
        ((hreg.site.of_le (by norm_num)).mono (Icc_subset_Icc_right hs.2))
      (hdtot s hs) hcore hroom (hconj s hs) ?_
    have e : T.nodeRel 0 s = T.node 0 s - T.xc s := rfl
    rw [e]; refine (norm_sub_le _ _).trans ?_
    linarith [(hconf s hs).2.2.2.2.2.2.2.2.2.2.1, (hconf s hs).2.1, hρg]
  have hRR' : ∀ R' : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R' →
      (∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), ∀ x : R2, T.pl.uL 1 u x =
        Layer.vLayer K Pr (T.pl.P 1) R' (T.pl.N 0) χ₀ u (x - T.nodeRel 1 u)) ∧
        (∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), ‖Layer.vLayer K Pr (T.pl.P 1) R' (T.pl.N 0) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
            NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ *
            6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^
              (-2 + 3 / 2 * (T.pl.P 1).β)) ∧
        (∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), ∀ δ : R2, ‖δ‖ ≤ T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) →
          |inner ℝ ((‖R'.xi (T.pl.P 1).N u‖)⁻¹ • R'.xi (T.pl.P 1).N u)
            (Layer.vLayer K Pr (T.pl.P 1) R' (T.pl.N 0) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
              NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ *
            6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^
              (-2 + (T.pl.P 1).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), |ωk1 u| ≤
              6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^ ((T.pl.P 1).β / 2) *
            (NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
              NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), ∀ δ : R2, ‖δ‖ ≤ T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) →
            ‖Layer.vLayer K Pr (T.pl.P 1) R' (T.pl.N 0) χ₀ u δ -
              Layer.vLayer K Pr (T.pl.P 1) R' (T.pl.N 0) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi 1 u)))
                  (Layer.perp (Tower.unitVec (T.pl.xi 1 u))) δ‖ ≤
              6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) *
                (NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
                  NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ) *
                (T.pl.N 1 ^ (-(3 / 2 * (T.pl.P 1).β)) * ‖δ‖ +
                  T.pl.N 1 ^ (1 + (T.pl.P 1).β / 2) * ‖δ‖ ^ 2))) ∧
        Layer.sigmaNext b.kapC Pr (T.pl.P 1) R' (T.pl.N 0) (T.pl.t 1) ≤
              T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1 :=
    fun R' hR' ↦ ⟨(hvlip1 R' hR').1, (hvlip1 R' hR').2.1, (hvlip1 R' hR').2.2.1,
              (hvlip1 R' hR').2.2.2, hσw1 R' hR'⟩
  have hC2 : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1),
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β)),
      DifferentiableAt ℝ (T.Vlt 1 u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt 1 u)) x ∧
      ‖fderiv ℝ (T.Vlt 1 u) x‖ ≤ 4 * T.gaugeL Cr 1 ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt 1 u)) x‖ ≤
        8 * T.gaugeL Cr 1 ^ 3 :=
    base_nodes_ring_aux_G1_C2 T (T.pl.t 1) hRH (T.gaugeL Cr 1) hRH.gauge.P hβ (by linarith) hr₀L
      (fun u hu ↦ ((hconf u (by rw [ht0] at hu; exact hu)).2.2.2.2.1).trans hρpow)
  obtain ⟨hηc, hst⟩ := hrun.steering
  have hxcr : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.xc u‖ ≤ g.r₀ / 2 := fun u hu ↦ by
    have := hreg.siteOK u hu; linarith [g.R₀_le, g.r₀_pos]
  have hvSt0 : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), T.vSt u (T.xc u) = 0 := by
    intro u hu
    have hu' : u ∈ Icc 0 (T.pl.t 1) := by rw [ht0] at hu; exact hu
    rw [(hst u hu').1]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hηc T.xc T.pl.ψ u (hxcr u hu')).2.1
  have hstJet : ∀ u ∈ Icc (0 : ℝ) (T.pl.t 1),
      HasFDerivAt (T.vStS u) ((deriv T.pl.ψ u) • Tower.Jop) 0 :=
    nbg_D_le_along_run_aux_steerJet K hK χ₀ hχ η b T₀ T 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev
      (T.pl.t 1) hpr hreg
  have hψd : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1),
      HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc (T.pl.t 0) (T.pl.t 1)) u := by
    intro u hu
    have hu' : u ∈ Icc 0 (T.pl.t 1) := by rw [ht0] at hu; exact hu
    exact ((hdrive.1 u hu').2.2.1.1).hasDerivAt.hasDerivWithinAt
  set εT : ℝ := T.epsJRing Cε 0 * T.pl.sigmaFlat 0 with hεT
  have hσf0 : 0 ≤ T.pl.sigmaFlat 0 := Real.sqrt_nonneg _
  have hε0 : 0 ≤ T.epsJRing Cε 0 := by
    simp only [Tower.TowerData.epsJRing]; exact mul_nonneg
        (Real.rpow_nonneg hNpos.le _) (hgpos Cε).le
  have hεT0 : 0 ≤ εT := mul_nonneg hε0 hσf0
  have hxiT0 : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), HasDerivWithinAt (T.pl.xi 0)
      (-(ContinuousLinearMap.adjoint ((deriv T.pl.ψ u) • Tower.Jop)) (T.pl.xi 0 u))
        (Icc (T.pl.t 0) (T.pl.t 1)) u := by
    intro u hu
    obtain ⟨hd, heq, -⟩ := TowerEstimates.TowerData.xiN_base_hasDeriv T.pl (hψd u hu)
    have hN : T.pl.xi 0 = fun s ↦ T.pl.N 0 • T.pl.xiN 0 s := rfl
    rw [hN]
    refine (hd.const_smul (T.pl.N 0)).congr_deriv ?_
    rw [heq]
    simp only [map_smul, smul_apply, smul_neg, smul_smul, mul_comm]
  have hxiT1 : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), HasDerivWithinAt (T.pl.xi 1)
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T.Vlt 1 u) (T.nodeRel 1 u))) (T.pl.xi 1 u))
        (Icc (T.pl.t 0) (T.pl.t 1)) u := by
    intro u hu
    have hM : 1 ≤ (T.pl.P 1).M := by
      have : 0 < (T.pl.P 1).M := by
        unfold Layer.LayerParams.M; exact Nat.ceil_pos.2 (by rw [hβ]; norm_num)
      omega
    have h43 := Layer.hasDerivWithinAt_xiN (T.nbg 1 (T.pl.t 1)) hRH.wf (T.pl.P 1).M hM
        R.Xt R.phase u hu
    have hD : (T.nbg 1 (T.pl.t 1)).D u = fderiv ℝ (T.Vlt 1 u) (T.nodeRel 1 u) := by
      have hl : T.pl.tIn 1 ≤ u := hu.1
      simp only [Tower.TowerData.nbg, Layer.Background.D, min_eq_left hu.2, max_eq_left hl]
      rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]
    have hxi : ∀ s ∈ Icc (T.pl.t 0) (T.pl.t 1), T.pl.xi 1 s = T.pl.N 1 • Layer.xiN R.Xt s :=
      fun s hs ↦ by
      change T.pl.N 1 • T.pl.xiN 1 s = _; rw [hR.xiN_eq s hs]; rfl
    have h2 := (h43.const_smul (T.pl.N 1)).congr_of_mem (fun s hs ↦ hxi s hs) hu
    refine h2.congr_deriv ?_
    rw [← hD, hxi u hu, map_smul, smul_neg]
  have hxi0 : ∀ u, T.pl.xi 0 u = T.pl.base.N0 • frameE2 (T.pl.ψ u) := fun u ↦ by rfl
  have hN0pos : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  have hfr1 : ∀ u, ‖frameE2 (T.pl.ψ u)‖ = 1 :=
    fun u ↦ BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hunit : ∀ u, Tower.unitVec (T.pl.xi 0 u) = frameE2 (T.pl.ψ u) := fun u ↦ by
    rw [Tower.unitVec, hxi0, norm_smul, Real.norm_eq_abs, abs_of_pos hN0pos, hfr1, mul_one,
        smul_smul, one_div,
      inv_mul_cancel₀ hN0pos.ne', one_smul]
  have hunit' : ∀ u, (‖T.pl.xi 0 u‖)⁻¹ • T.pl.xi 0 u = frameE2 (T.pl.ψ u) := fun u ↦ by
    rw [hxi0, norm_smul, Real.norm_eq_abs, abs_of_pos hN0pos, hfr1, mul_one, smul_smul,
        inv_mul_cancel₀ hN0pos.ne', one_smul]
  have hV0 : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1),
      fderiv ℝ (T.Vlt 1 u) 0 = (deriv T.pl.ψ u) • Tower.Jop + fderiv ℝ (T.pl.uL 0 u) 0 := by
    intro u hu
    have hu' : u ∈ Icc 0 (T.pl.t 1) := by rw [ht0] at hu; exact hu
    have hVt : T.Vlt 1 u = fun x ↦ T.vStS u x + T.pl.uL 0 u x := by
      funext x; simp [Tower.TowerData.Vlt]
    rw [hVt, fderiv_fun_add (hstJet u hu').differentiableAt (hSJ u hu').diffu,
        (hstJet u hu').fderiv]
  have hres : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1),
      ‖fderiv ℝ (T.Vlt 1 u) 0 - (deriv T.pl.ψ u) • Tower.Jop -
        (T.conjFactor 0 u * T.pl.Omega 0 u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T.pl.xi 0 u)))
          (Layer.perp (Tower.unitVec (T.pl.xi 0 u)))‖ ≤ εT := by
    intro u hu
    have hu' : u ∈ Icc 0 (T.pl.t 1) := by rw [ht0] at hu; exact hu
    have hv := (hSJ u hu').vel
    rw [hunit'] at hv
    rw [hV0 u hu, hunit, add_sub_cancel_left]
    exact hv
  have hresN : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1),
      |inner ℝ (Tower.unitVec (T.pl.xi 0 u))
          ((fderiv ℝ (T.Vlt 1 u) 0 - (deriv T.pl.ψ u) • Tower.Jop -
        (T.conjFactor 0 u * T.pl.Omega 0 u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T.pl.xi 0 u)))
          (Layer.perp (Tower.unitVec (T.pl.xi 0 u)))) (Layer.perp (Tower.unitVec (T.pl.xi 0 u))))| ≤
            εT := by
    intro u hu
    set A := fderiv ℝ (T.Vlt 1 u) 0 - (deriv T.pl.ψ u) • Tower.Jop -
        (T.conjFactor 0 u * T.pl.Omega 0 u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T.pl.xi 0 u)))
          (Layer.perp (Tower.unitVec (T.pl.xi 0 u)))
    have h1 : ‖Tower.unitVec (T.pl.xi 0 u)‖ = 1 := by rw [hunit]; exact hfr1 u
    have h2 : ‖Layer.perp (Tower.unitVec (T.pl.xi 0 u))‖ = 1 := by
      rw [frame2D_facts_aux_norm_perp, h1]
    calc |inner ℝ (Tower.unitVec (T.pl.xi 0 u)) (A (Layer.perp (Tower.unitVec (T.pl.xi 0 u))))|
        ≤ ‖Tower.unitVec (T.pl.xi 0 u)‖ * ‖A (Layer.perp (Tower.unitVec (T.pl.xi 0 u)))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖A‖ * 1) := by
          rw [h1]; refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          have := A.le_opNorm (Layer.perp (Tower.unitVec (T.pl.xi 0 u))); rwa [h2] at this
      _ = ‖A‖ := by ring
      _ ≤ εT := hres u hu
  have hψpos : 0 < T.pl.psi0 1 := by
    obtain ⟨hψeq, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T hB
    rw [hψeq]; positivity
  have hψval : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    (base_drive_ring_s_cyl_5_aux_scalars T hB).1
  have hψ100 : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψval]; exact Tower.base_drive_aux_psi0_small
  have hΛk := base_nodes_ring_aux_G1_Lambda T hB (T.pl.t 1) hms.2.le hreg hψc hOm33 hconj hman hψpos
  have hLI0 : 0 ≤ 13 / T.pl.psi0 1 := by positivity
  have hLI13 : 13 / T.pl.psi0 1 ≤ 13 / (T.pl.P (0 + 1)).psi0 := le_rfl
  have hΩolder : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1),
      (∑ j ∈ Finset.range 0, |T.conjFactor j u * T.pl.Omega j u|) * (T.pl.t 1 - T.pl.t 0) ≤ 0 := by
    intro u _; simp
  have hT3 : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1),
      (∑ j ∈ Finset.range 0, |T.conjFactor j u * T.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T.pl.xi j u)) (Layer.perp (Tower.unitVec (T.pl.xi 0 u)))|) *
          (T.pl.t 1 -
          T.pl.t 0) ≤ 1 / 4 := by
    intro u _; simp
  have hSW : ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN 0 u‖ ∧
      ‖T.pl.xiN 0 u‖ ≤ 6.5 / (T.pl.P 0).psi0 := by
    intro u _
    have hx : T.pl.xiN 0 u = frameE2 (T.pl.ψ u) := by simp [Tower.TowerData.xiN]
    rw [hx, hfr1, hP0]
    refine ⟨Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num), ?_⟩
    rw [le_div_iff₀ (show 0 < (T.pl.P 1).psi0 from hψpos)]
    have : (T.pl.P 1).psi0 ≤ 1 / 100 := hψ100
    linarith
  have hψmono : (T.pl.P (0 + 1)).psi0 ≤ (T.pl.P 0).psi0 := by rw [hP0]
  have hcwt : ∀ m, 1 ≤ m → m ≤ 0 → ∀ u ∈ Icc (T.pl.t 0) (T.pl.t 1), T.cwt m u = 1 := by
    intro m h1 h0; omega
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := by
    unfold Tower.TowerData.Aflat; exact chain_drive_man_budget_aux_Agrad0 T.pl _
  have hσ0 : T.pl.sigmaFlat 0 = Real.sqrt (b.kapC * T.pl.base.A0) := by
    unfold Tower.TowerData.sigmaFlat; rw [hA0]
  have hσpos : 0 < T.pl.sigmaFlat 0 := by rw [hσ0, hκA]; positivity
  have hσ317 : T.pl.sigmaFlat 0 ≤ 317 := by
    rw [hσ0, hκA]; exact (Real.sqrt_le_sqrt (by norm_num : (1e5 : ℝ) ≤ 317 ^ 2)).trans
        (le_of_eq (Real.sqrt_sq (by norm_num)))
  have hψinv : 1 / T.pl.psi0 1 ≤ 157 := by
    rw [div_le_iff₀ hψpos]; have := base_nodes_ring_aux_G1_psi0_lb; rw [← hψval] at this
    have h := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 157); linarith
  have hγP0 : (T.pl.P 0).gammaStar = 10 / T.pl.psi0 1 := by
    unfold Layer.LayerParams.gammaStar; rw [hP0]; rfl
  have hεTeq : εT = T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * T.gaugeL Cε 1 * T.pl.sigmaFlat 0 := by
    rw [hεT]; simp [Tower.TowerData.epsJRing, hβ1]
  obtain ⟨hnum1, hnum2, hnum3⟩ :=
    base_nodes_ring_aux_G1_num (T.pl.N 1) (T.gaugeL Cε 1) (T.pl.sigmaFlat 0)
        (T.pl.t 1) (T.pl.psi0 1)
    hNpos hlogBig hgaugeN hσpos.le hσ317 ht1.le hlogT hψpos hψinv
  have hSt : εT * (T.pl.t 1 - T.pl.t 0) * (T.pl.P 0).gammaStar ≤ 1 / 2 := by
    rw [ht0, sub_zero, hγP0, hεTeq]; exact hnum1
  have hSn : εT * (T.pl.t 1 - T.pl.t 0) * (1 + 0 + 13 / T.pl.psi0 1) * (T.pl.P 0).gammaStar ≤
      1 / 16 := by
    rw [ht0, sub_zero, hγP0, hεTeq]; exact hnum2
  have hnum : Real.exp 1 ≤ T.pl.N (0 + 1) ∧ 1 ≤ T.gaugeL Cr (0 + 1) ∧ 0 < T.pl.sigmaFlat 0 ∧
      T.pl.sigmaFlat 0 ≤ T.pl.N (0 + 1) ^ ((T.pl.P (0 + 1)).β / 4) ∧
      T.pl.N 0 ^ 2 ≤ T.pl.N (0 + 1) := by
    refine ⟨hNe, hgr1, hσpos, by rw [hβ]; exact hnum3, ?_⟩
    have hN0 : T.pl.N 0 = T.pl.base.N0 := by simp [Tower.TowerData.N]
    rw [hN0]
    have h1 : T.pl.base.N0 ≤ T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
        b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ := by
      have h3 := T.pl.base.A0_ge; have h4 := b.Gbar0_pos; have h5 := g.r₀_pos; have h6 :=
        Real.sqrt_nonneg (b.kapC * T.pl.base.A0)
      have h8 : 0 ≤ b.ell0⁻¹ := inv_nonneg.2 b.ell0_pos.le
      linarith
    have h2 := (pow_le_pow_left₀ T.pl.base.N0_pos.le h1 2).trans hNA
    exact h2.trans ((Real.log_le_sub_one_of_pos hNpos).trans (by linarith))
  have hspec := nodeRows13_spec g b.kapC Pr K hK χ₀ hχ Cr Cd hCd13 T Cg 0 (T.pl.t 1)
  exact hspec (by rw [ht0]; exact ht1.le) hβr hthr hCr hγ hγ rfl (by rw [ht0]) hera27 hord R hR
      ⟨Kc, hRH⟩ (fun _ _ ↦ hsizes)
    hRR' hC2 hvSt0 εT εT 0 (13 / T.pl.psi0 1) hεT0 hεT0 le_rfl hLI0 hxiT1
    ⟨fun u ↦ (deriv T.pl.ψ u) • Tower.Jop, fun _ ↦ 0, fun _ ↦ 0, hxiT0,
      fun u _ ↦ by
        simp only [Finset.sum_range_zero, add_zero, zero_smul ℝ (ContinuousLinearMap.id ℝ R2)],
            fun u _ ↦ by simp,
      fun u hu ↦ by simpa using hres u hu, fun u hu ↦ by simpa using hresN u hu, fun _ _ ↦ rfl⟩
    hSt hΩolder hΛk (by norm_num) hLI13 hSn hT3 hSW hkin hcwt hψmono hdtot hnum

end EulerBlowup.Ring.Tower
