/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.StageStep.Landing.Selection.SlopeFloor
import EulerBlowup.Evolution.MemberRuns.PostCrossing
import EulerBlowup.StageStep.NextStage.CentreRows
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.StepFacts
import CAS.CEGA
import EulerBlowup.Tower.BaseRun.Prefix

/-!
# The base numbers and the gain at 8/5

We choose the base numbers for buoyancy `κ_c ≤ 10⁵` (`base_numbers_of_b_ring`) and define the angle
`basePsi0` of the first layer, the gain ceiling `LamHi0` and the constants of the base frame step
facts. Runs whose prefixes agree at stage zero agree before slow time `8/5`
(`base_preCoupling_indep_ring`), so the growth at slow time 8/5 is the same for all of them
(`base_gain85_ring`). Before and after the crossing the recipe coefficients of layer one have the
signs and sizes that the pattern `HabRing` needs (`base_hab_ring_aux_pre`,
`base_hab_ring_aux_post_b`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- `1/(N₀ G) ≤ N₀^(-1/80)` when `N₀ ≥ 1` and `G⁻² ≤ N₀`. -/
private theorem base_numbers_ring_aux (N0 G : ℝ) (hG : 0 < G) (h1 : 1 ≤ N0) (h2 : G⁻¹ ^ 2 ≤ N0) :
    1 / (N0 * G) ≤ N0 ^ (-(1 / 80 : ℝ)) := by
  have hN0 : 0 < N0 := by linarith
  have hsq : G⁻¹ ≤ Real.sqrt N0 := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hG.le)]
    exact Real.sqrt_le_sqrt h2
  have hs0 : 0 < Real.sqrt N0 := Real.sqrt_pos.mpr hN0
  have hkey : Real.sqrt N0 ≤ N0 * G := by
    have h3 : 1 ≤ Real.sqrt N0 * G := by
      have := mul_le_mul_of_nonneg_right hsq hG.le
      rwa [inv_mul_cancel₀ hG.ne'] at this
    calc Real.sqrt N0 = Real.sqrt N0 * 1 := (mul_one _).symm
      _ ≤ Real.sqrt N0 * (Real.sqrt N0 * G) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = N0 * G := by rw [← mul_assoc, Real.mul_self_sqrt hN0.le]
  have hhalf : N0 ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt N0 := by cas
  calc 1 / (N0 * G) ≤ 1 / Real.sqrt N0 := one_div_le_one_div_of_le hs0 hkey
    _ = N0 ^ (-(1 / 2 : ℝ)) := hhalf.symm
    _ ≤ N0 ^ (-(1 / 80 : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- Choice of the base numbers for buoyancy `κ_c ≤ 10⁵`: there is `N₀ > 0` with `A₀ = 10⁵/κ_c ≥ 1`,
`√(κ_c A₀)/2 ≤ N₀`, `N₀ r₀ ≥ 3·10⁴` and the first base inequality, and for every threshold and every
`L` there are `L₁ ≥ 2` and `N₁` with `N₀ ≤ (log N₁)⁵`, `N₁ ≥ 139 √(κ_c A₀)` and `log N₁ ≥ L`. -/
theorem base_numbers_of_b_ring (g : RingGeom) (b : RingBaseParams g) (hb : b.kapC ≤ 1e5) :
    ∃ N0 : ℝ, 0 < N0 ∧ 1 ≤ 1e5 / b.kapC ∧
      Real.sqrt (b.kapC * (1e5 / b.kapC)) / 2 ≤ N0 ∧ 3e4 ≤ N0 * g.r₀ ∧
      (1e5 / b.kapC) / (N0 * b.Gbar0) ≤ N0 ^ (-(1 / 80 : ℝ)) ∧
      ∀ Nthr L : ℝ, ∃ L1 N1 : ℝ, 2 ≤ L1 ∧ 1 < N1 ∧ N0 ≤ Real.log N1 ^ 5 ∧
        Nthr ≤ N1 ∧ 139 * Real.sqrt (b.kapC * (1e5 / b.kapC)) ≤ N1 ∧ L ≤ Real.log N1 := by
  have hr := g.r₀_pos
  have hG := b.Gbar0_pos
  have hκ : 0 < b.kapC := by
    change 0 < kappa0 g b.Gbar0
    unfold kappa0; positivity
  set A0 : ℝ := 1e5 / b.kapC with hA0def
  have hA01 : 1 ≤ A0 := by rw [hA0def, le_div_iff₀ hκ, one_mul]; exact hb
  have hκA : b.kapC * A0 = 1e5 := by rw [hA0def]; field_simp
  set G : ℝ := b.Gbar0 / A0
  have hGp : 0 < G := by positivity
  set N0 : ℝ := max (max 1e5 (3e4 / g.r₀)) (G⁻¹ ^ 2)
  have hN0a : (1e5 : ℝ) ≤ N0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN0b : 3e4 / g.r₀ ≤ N0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN0c : G⁻¹ ^ 2 ≤ N0 := le_max_right _ _
  have hN01 : 1 ≤ N0 := by linarith
  set σ : ℝ := Real.sqrt (b.kapC * A0) with hσ
  refine ⟨N0, by linarith, hA01, ?_, ?_, ?_, fun Nthr L ↦ ?_⟩
  · have hσv : σ = Real.sqrt 1e5 := by rw [hσ, hκA]
    have : Real.sqrt (1e5 : ℝ) ≤ 1e5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hσv]; linarith
  · have := (div_le_iff₀ hr).mp hN0b
    linarith
  · have h := base_numbers_ring_aux N0 G hGp hN01 hN0c
    have e : A0 / (N0 * b.Gbar0) = 1 / (N0 * G) := by grind
    rw [e]; exact h
  · set M : ℝ := max (max L 1) (max Nthr (max (139 * σ) N0))
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hML : L ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hMN : Nthr ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hMσ : 139 * σ ≤ M :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hMN0 : N0 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _)
    have hMexp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    refine ⟨2, Real.exp M, le_rfl, Real.one_lt_exp_iff.mpr (by linarith), ?_,
        hMN.trans hMexp, hMσ.trans hMexp, ?_⟩
    · rw [Real.log_exp]
      exact hMN0.trans (le_self_pow₀ hM1 (by norm_num))
    · rw [Real.log_exp]; exact hML

/-- The angle `0.45/√2 · (10⁵)^(-1/3)` of the first layer. -/
@[expose] noncomputable def basePsi0 : ℝ := 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))

/-- Gain ceiling of the base stage, `10 (L1free + 4/ψ₀)/ψ₀`. -/
@[expose] noncomputable def LamHi0 (p : Tower.BaseParams) : ℝ :=
  10 * (p.firstFreeLength + 4 / basePsi0) / basePsi0

/-- The tolerance `ε_ℓ` of the base frame step facts, chosen from `base_stepFacts_frame_ring`. -/
@[expose] noncomputable def baseStepFrameEpsEll {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (N₀ A₀ : ℝ) : ℝ :=
  Classical.choose (base_stepFacts_frame_ring Pr Cg b K hK χ₀ hχ η hη hηb N₀ A₀)

/-- The node radius of the base frame step facts, chosen from `base_stepFacts_frame_ring` for the
slope bound, the budgets and the base parameters. -/
@[expose] noncomputable def baseStepFrameRhoDen {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀)) (N₀ A₀ : ℝ)
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd)
    (Kμ : ℝ) (hKμ : 0 ≤ Kμ) (hKμ1 : Kμ ≤ 1) (Kφ : ℝ) (hKφ : 0 ≤ Kφ) (hKφ1 : Kφ ≤ 1)
    (b₀ : Tower.BaseParams) (hN0 : b₀.N0 = N₀) (hA0 : b₀.A0 = A₀) : ℝ :=
  Classical.choose
    ((Classical.choose_spec
      ((Classical.choose_spec (base_stepFacts_frame_ring Pr Cg b K hK χ₀ hχ η hη hηb N₀ A₀)).2 Bd
        hBd)).2 Kμ hKμ hKμ1 Kφ hKφ hKφ1 b₀ hN0 hA0)

/-- Agreement of towers through stage `k` is transitive. -/
private theorem base_preCoupling_indep_ring_aux_agreeTrans {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₀ T₀' T' : TowerData g κc Pr) (k : ℕ)
    (h : T₀.AgreesUpTo T₀' k) (h' : T₀'.AgreesUpTo T' k) : T₀.AgreesUpTo T' k := by
  have ht : T₀'.pl.t k = T₀.pl.t k := (h.pl.times k le_rfl).1
  have htIn : ∀ m, m ≤ k → T₀'.pl.tIn m = T₀.pl.tIn m := fun m hm ↦ by
    change T₀'.pl.t (m - 1) = T₀.pl.t (m - 1); exact (h.pl.times (m - 1) (by omega)).1
  refine ⟨⟨h'.pl.base.trans h.pl.base, fun m hm ↦ ?_, fun m hm ↦ ?_, fun t' ht' ↦
      ?_, ?_, fun m hm t' ht' ↦ ?_, fun m hm s hs t' ht' ↦ ?_⟩,
    h'.gamBar.trans h.gamBar, fun t' ht' ↦ ?_, fun t' ht' ↦ ?_, ?_, fun m hm t' ht' ↦
      ?_, fun m hm hlt ↦ ?_, ?_⟩
  · exact ⟨(h'.pl.params m hm).1.trans (h.pl.params m hm).1, fun hmk ↦
        ((h'.pl.params m hm).2 hmk).trans ((h.pl.params m hm).2 hmk)⟩
  · exact ⟨(h'.pl.times m hm).1.trans (h.pl.times m hm).1,
        (h'.pl.times m hm).2.trans (h.pl.times m hm).2⟩
  · exact (h'.pl.control t' (by rw [ht]; exact ht')).trans (h.pl.control t' ht')
  · have := h'.pl.control_deriv; rw [ht] at this; exact this.trans h.pl.control_deriv
  · obtain ⟨a1, a2, a3, a4⟩ := h'.pl.fields m hm t' (by rw [ht]; exact ht')
    obtain ⟨b1, b2, b3, b4⟩ := h.pl.fields m hm t' ht'
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  · obtain ⟨a1, a2⟩ := h'.pl.kin m hm s (by rw [ht]; exact hs) t' (by rw [ht]; exact ht')
    obtain ⟨b1, b2⟩ := h.pl.kin m hm s hs t' ht'
    exact ⟨a1.trans b1, a2.trans b2⟩
  · obtain ⟨a1, a2⟩ := h'.steer t' (by rw [ht]; exact ht')
    obtain ⟨b1, b2⟩ := h.steer t' ht'
    exact ⟨a1.trans b1, a2.trans b2⟩
  · exact (h'.site t' (by rw [ht]; exact ht')).trans (h.site t' ht')
  · have := h'.site_deriv; rw [ht] at this; exact this.trans h.site_deriv
  · exact (h'.nodes m hm t' (by rw [ht]; exact ht')).trans (h.nodes m hm t' ht')
  · have :=
      h'.nodes_deriv m hm (by rw [htIn m hm, ht]; exact hlt); rw [ht] at this; exact this.trans
          (h.nodes_deriv m hm hlt)
  · have := h'.node_succ; rw [ht] at this; exact this.trans h.node_succ

/-- A partial run from `T₀'` is a partial run from any `T₀`, since only stage 0 data enter. -/
theorem base_preCoupling_indep_ring_aux_runTransfer {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr) (Kop : KOp)
    (T₀ T₀' T' : TowerData g κc Pr) (k : ℕ) (c : ControlMember flatScheme) (β Λ a t : ℝ)
    (hag : T₀.AgreesUpTo T₀' k) (hss : T₀.pl.steerSched (k + 1) = T₀'.pl.steerSched (k + 1))
    (h : T₀'.IsPartialRun pde Kop T' k c β Λ a t) : T₀.IsPartialRun pde Kop T' k c β Λ a t := by
  have ht : T₀'.pl.t k = T₀.pl.t k := (hag.pl.times k le_rfl).1
  obtain ⟨hA, hβ, hst, hkt, hlt, hland, hΛ, haP, h6, h7, h8, h9, h10, h11, h12, h13,
      hsteer, hreal, hnode, hK'⟩ := h
  refine ⟨base_preCoupling_indep_ring_aux_agreeTrans T₀ T₀' T' k hag hA, hβ, hst.trans hss.symm, ?_,
      ?_, hland, hΛ, haP, ?_, ?_, h8, ?_,
    h10, ?_, h12, h13, hsteer, hreal, hnode, hK'⟩
  · rw [← ht]; exact hkt
  · rw [← ht]; exact hlt
  · rw [← ht]; exact h6
  · rw [← ht]; exact h7
  · rw [← ht]; exact h9
  · rw [← ht]; exact h11

/-- Agreement of runs up to `τ` is transitive. -/
theorem base_preCoupling_indep_ring_aux_runsAgreeTrans {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    (T₁ T₂ T₃ : TowerData g κc Pr) (k : ℕ) (τ : ℝ)
    (htIn : ∀ m, m ≤ k + 1 → T₁.pl.tIn m = T₂.pl.tIn m)
    (h : Evolution.RunsAgreeUpTo T₁ T₂ k τ) (h' : Evolution.RunsAgreeUpTo T₂ T₃ k τ) :
      Evolution.RunsAgreeUpTo T₁ T₃ k τ := by
  obtain ⟨⟨a1, a2, a3, a4⟩, aG, aR⟩ := h
  obtain ⟨⟨b1, b2, b3, b4⟩, bG, bR⟩ := h'
  refine ⟨⟨fun t' ht' ↦ (a1 t' ht').trans (b1 t' ht'), fun m hm t' ht' x ↦
      ?_, fun m hm1 hm t' ht' ↦ ?_, fun hms ↦ ?_⟩, aG.trans bG,
    fun t ht ↦ ?_⟩
  · obtain ⟨c1, c2, c3⟩ := a2 m hm t' ht' x
    obtain ⟨d1, d2, d3⟩ := b2 m hm t' (by rw [← htIn m (by omega)]; exact ht') x
    exact ⟨c1.trans d1, c2.trans d2, c3.trans d3⟩
  · obtain ⟨cX, cK⟩ := a3 m hm1 hm t' ht'
    obtain ⟨dX, dK⟩ := b3 m hm1 hm t' (by rw [← htIn m hm]; exact ht')
    refine ⟨fun x ↦ (cX x).trans (dX x), fun s hs ↦ ?_⟩
    obtain ⟨e1, e2⟩ := cK s hs
    obtain ⟨f1, f2⟩ := dK s (by rw [← htIn m hm]; exact hs)
    exact ⟨e1.trans f1, e2.trans f2⟩
  · have hm12 : T₁.pl.manStart (k + 1) = T₂.pl.manStart (k + 1) := by grind
    rw [hm12]
    exact b4 (by rw [← hm12]; exact hms)
  · obtain ⟨c1, c2, c3, c4⟩ := aR t ht
    obtain ⟨d1, d2, d3, d4⟩ := bR t ht
    exact ⟨c1.trans d1, c2.trans d2, c3.trans d3, fun j hj hle ↦
        (c4 j hj hle).trans (d4 j hj (by rw [← htIn j hj]; exact hle))⟩

/-- The base drive transfers between prefixes with the same start time. -/
theorem base_preCoupling_indep_ring_aux_baseDriveTransfer {κ : ℝ} {Pr : Profiles}
    (P₀ P₀' T' : BoussinesqBlowup.Tower.TowerData κ Pr) (t₁ : ℝ)
    (ht0 : P₀'.t 0 = P₀.t 0) (h : Tower.BaseDrive P₀' T' t₁) : Tower.BaseDrive P₀ T' t₁ := by
  refine ⟨fun s hs ↦ ?_, h.2⟩
  obtain ⟨hSD, hrest⟩ := h.1 s hs
  refine ⟨?_, hrest⟩
  obtain ⟨_, d2, d3, d4, d5, _, d7, d8, d9⟩ := hSD
  refine ⟨fun hk ↦ absurd hk (by omega), d2, d3, d4, d5, fun hk ↦ absurd hk (by omega), ?_, ?_, ?_⟩
  · rw [← ht0]; exact d7
  · rw [← ht0]; exact d8
  · rw [← ht0]; exact d9

/-- Layer parameters are determined by `β`, `Λ`, the steering and the units. -/
private theorem base_preCoupling_indep_ring_aux_lpExt (p p' : LayerParams) (hβ : p.β = p'.β)
    (hΛ : p.Λ = p'.Λ) (hs : p.steer = p'.steer)
    (ha : p.aPrev = p'.aPrev) : p = p' := by
  cases p; cases p'
  simp only at hβ hΛ hs ha
  subst hβ hΛ hs ha
  rfl

/-- Base runs from agreeing prefixes agree before slow time `8/5`: up to the earlier of their end
times, when both end before `ofSlow(8/5)`. -/
theorem base_preCoupling_indep_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (b : RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (T₀ T₀' : TowerData g b.kapC Pr) (p : Tower.BaseParams) (Λ₁ Λ₂ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ ηc b) Kop Cg b p Λ₁)
    (hT₀' : T₀'.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ ηc b) Kop Cg b p Λ₂)
    (hag0 : T₀.AgreesUpTo T₀' 0) (hst : (T₀.pl.P 1).steer = (T₀'.pl.P 1).steer)
    (hap : (T₀.pl.P 1).aPrev = (T₀'.pl.P 1).aPrev)
    (Γ : Evolution.StepConsts 0)
    (T₁ T₂ : TowerData g b.kapC Pr) (c₁ c₂ : ControlMember flatScheme) (t₁ t₂ : ℝ)
    (h₁ : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ ηc b) Kop T₁ 0 c₁ (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB₁ : T₁.BaseOKRing Cg b)
    (hΓ₁ : Evolution.StepFactsCore Kop χ₀ hχ T₀ T₁ b 0 (T₀.pl.P 1) c₁ t₁ Γ)
    (h₂ : T₀'.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ ηc b) Kop T₂ 0 c₂ (1 / 80)
      (T₀'.pl.P 1).Λ (T₀'.pl.P 1).aPrev t₂)
    (hB₂ : T₂.BaseOKRing Cg b)
    (hΓ₂F : Evolution.StepFactsFrame Kop χ₀ hχ T₀ T₂ b 0 (T₀.pl.P 1) c₂ t₂ Γ)
    (hnoX₁ : ∀ sv : ℝ, Evolution.Crossed T₁ 0 sv → T₁.pl.ofSlow 0 sv ≤ t₁ → 8 / 5 ≤ sv)
    (hcap₁ : min t₁ t₂ ≤ T₁.pl.ofSlow 0 (8 / 5)) (hcap₂ : min t₁ t₂ ≤ T₂.pl.ofSlow 0 (8 / 5)) :
    Evolution.RunsAgreeUpTo T₁ T₂ 0 (min t₁ t₂) := by
  have hss : T₀.pl.steerSched (0 + 1) = T₀'.pl.steerSched (0 + 1) := by
    rw [← (hT₀.prefixRun c₁).2.2.1, ← (hT₀'.prefixRun c₁).2.2.1]; exact hst
  have h₁' : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ ηc b) Kop T₁ 0 c₁
      (T₀.pl.P 1).β (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ := by
    rw [hT₀.beta1]; exact h₁
  have h₂T : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ ηc b) Kop T₂ 0 c₂
      (T₀.pl.P 1).β (T₀'.pl.P 1).Λ (T₀.pl.P 1).aPrev t₂ := by
    rw [hT₀.beta1, hap]
    exact base_preCoupling_indep_ring_aux_runTransfer _ Kop T₀ T₀' T₂ 0 c₂ _ _ _ _ hag0 hss h₂
  have hpn₂ : T₂.pl.P (0 + 1) = {T₀.pl.P 1 with Λ := (T₀'.pl.P 1).Λ} :=
    base_preCoupling_indep_ring_aux_lpExt _ _
      (by change (T₂.pl.P (0 + 1)).β = (T₀.pl.P 1).β; rw [h₂.2.1, hT₀.beta1]) h₂.2.2.2.2.2.2.1
      (by change (T₂.pl.P (0 + 1)).steer =
           (T₀.pl.P 1).steer; rw [h₂.2.2.1, ← hss]; exact ((hT₀.prefixRun c₁).2.2.1).symm)
      (by change (T₂.pl.P (0 + 1)).aPrev = (T₀.pl.P 1).aPrev; rw [h₂.2.2.2.2.2.2.2.1, hap])
  have hψ₁ : 0 < T₁.pl.psi0 (0 + 1) := hΓ₁.boxOK.psi.trans_le hΓ₁.psi_box.1
  have hϖ₁ : 0 ≤ T₁.pl.varpiS 0 := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψ₁.le (Real.sqrt_nonneg _)
  have hnoX : ∀ sv : ℝ, Evolution.Crossed T₁ 0 sv → min t₁ t₂ ≤ T₁.pl.ofSlow 0 sv := by
    intro sv hX
    by_contra hlt
    push Not at hlt
    have h85 := hnoX₁ sv hX (hlt.le.trans (min_le_left _ _))
    have hmono : T₁.pl.ofSlow 0 (8 / 5) ≤ T₁.pl.ofSlow 0 sv := by
      unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right h85 hϖ₁]
    linarith [hcap₁]
  have htmono : StrictMonoOn T₀.pl.t {i | i ≤ 0} := fun a ha b hb hab ↦ by grind
  have hmanle : ∀ m, 1 ≤ m → m ≤ 0 → T₀.pl.manStart m ≤ T₀.pl.t 0 := fun m hm1 hm0 ↦ by omega
  exact Evolution.preCrossing_indep_upTo Cg Kop hK χ₀ hχ ηc T₀ T₁ T₂ b hηb 0 htmono
      hmanle (T₀.pl.P 1)
      (T₀'.pl.P 1).Λ c₁ c₂ t₁ t₂ Γ h₁' hB₁ hΓ₁ h₂T hB₂
    hpn₂ hΓ₂F hcap₂ hnoX

/-- On a tower with the base conditions, `ofSlow(8/5) = L1free/√10⁵ + (8/5)/ϖ₀`, the manoeuvre
starts at `L1free/√10⁵` and layer 1 is inserted at 0. -/
private theorem base_gain85_ring_aux_ofSlow {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (p : Tower.BaseParams)
    (hbase : T'.pl.base = p) :
    T'.pl.ofSlow 0 (8 / 5) = p.firstFreeLength / Real.sqrt 1e5 +
      (8 / 5) / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5) ∧
    T'.pl.manStart 1 = p.firstFreeLength / Real.sqrt 1e5 ∧ T'.pl.tIn 1 = 0 := by
  obtain ⟨-, hϖ, -, -, hms, htIn⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  rw [hbase] at hms
  refine ⟨?_, hms, htIn⟩
  change T'.pl.manStart 1 + 8 / 5 / T'.pl.varpiS 0 = _
  rw [hms, hϖ]

/-- The gain at slow time `8/5` is common to all base runs: there is `G85` such that every base run
with the run facts has growth at most `G85` before `ofSlow(8/5)` and growth `G85` at that time once
it reaches it. -/
theorem base_gain85_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (hL : 2 ≤ p.firstFreeLength)
    (Λ₀ : ℝ) (Tref : TowerData g b.kapC Pr)
    (hTref : Tref.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₀)
    (ρmax Nlo : ℝ)
    (hmono : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ μδ ρ κδ Kφ : ℝ),
      Tref.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c
        t₁ μδ ρ κδ Kφ →
      MonotoneOn (T'.pl.growth 1) (Icc 0 (min t₁ (T'.pl.ofSlow 0 (8 / 5)))) ∧
        Real.cosh p.firstFreeLength ≤ T'.pl.growth 1 (T'.pl.manStart 1))
    (hindep : ∀ (Λ₁ : ℝ) (T₀ : TowerData g b.kapC Pr),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
      T₀.AgreesUpTo Tref 0 → Evolution.RunsAgreeUpTo T₀ Tref 0 (T₀.pl.manStart 1) →
      (Tref.pl.P 1).steer = (T₀.pl.P 1).steer → (Tref.pl.P 1).aPrev = (T₀.pl.P 1).aPrev →
      Nlo ≤ T₀.pl.N 1 →
      ∀ (T₁ T₂ : TowerData g b.kapC Pr) (c₁ c₂ : ControlMember flatScheme) (t₁ t₂ μ₁ ρ₁
        κ₁ Kφ₁ μδ ρ κδ Kφ : ℝ),
      Tref.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T₁ c₁ t₁ μ₁ ρ₁ κ₁
        Kφ₁ → ρ₁ ≤ ρmax →
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T₂ c₂ t₂ μδ ρ κδ Kφ →
      ρ ≤ ρmax →
      min t₁ t₂ ≤ T₁.pl.ofSlow 0 (8 / 5) → min t₁ t₂ ≤ T₂.pl.ofSlow 0 (8 / 5) →
      Evolution.RunsAgreeUpTo T₁ T₂ 0 (min t₁ t₂))
    (href : ∃ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ μδ ρ κδ Kφ : ℝ),
      Tref.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ
        Kφ ∧ ρ ≤ ρmax ∧ T'.pl.ofSlow 0 (8 / 5) = t₁) :
    ∃ G85 : ℝ, Real.cosh p.firstFreeLength ≤ G85 ∧
    ∀ (Λ₁ : ℝ) (T₀ : TowerData g b.kapC Pr),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
      T₀.AgreesUpTo Tref 0 →
    Evolution.RunsAgreeUpTo T₀ Tref 0 (T₀.pl.manStart 1) → Nlo ≤ T₀.pl.N 1 →
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ μδ ρ κδ Kφ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ρ ≤ ρmax →
      (∀ u ∈ Icc 0 t₁, u ≤ T'.pl.ofSlow 0 (8 / 5) → T'.pl.growth 1 u ≤ G85) ∧
      (T'.pl.ofSlow 0 (8 / 5) ≤ t₁ → G85 = T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5))) := by
  classical
  set ϖ : ℝ := 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5
  set ms : ℝ := p.firstFreeLength / Real.sqrt 1e5 with hmsdef
  set S : ℝ := ms + (8 / 5) / ϖ
  have hmspos : 0 < ms := by rw [hmsdef]; positivity
  have hmsS : ms ≤ S := le_add_of_nonneg_right (by positivity)
  have hSpos : 0 < S := hmspos.trans_le hmsS
  obtain ⟨Tr, cr, tr, μr, ρr, κr, Kφr, hFr, hρr, hofr⟩ := href
  subst hofr
  have hBr : Tr.BaseOKRing Cg b := hFr.pre.baseOK
  have hbaser : Tr.pl.base = p := hFr.pre.run.1.pl.base.trans hTref.base
  obtain ⟨hofSr, hmsr, htInr⟩ := base_gain85_ring_aux_ofSlow Tr hBr p hbaser
  have hofSrS : Tr.pl.ofSlow 0 (8 / 5) = S := hofSr
  have hmsrS : Tr.pl.manStart 1 = ms := hmsr
  obtain ⟨hmonr, hfloorr⟩ := hmono Tr cr (Tr.pl.ofSlow 0 (8 / 5)) μr ρr κr Kφr hFr
  rw [min_self, hofSrS] at hmonr
  rw [hmsrS] at hfloorr
  refine ⟨Tr.pl.growth 1 S, hfloorr.trans (hmonr ⟨hmspos.le, hmsS⟩ ⟨hSpos.le, le_rfl⟩ hmsS), ?_⟩
  intro Λ₁ T₀ hT₀ hAg hAgR hNlo T' c t₁ μδ ρ κδ Kφ hF hρ
  have hB : T'.BaseOKRing Cg b := hF.pre.baseOK
  have hbase' : T'.pl.base = p := hF.pre.run.1.pl.base.trans hT₀.base
  obtain ⟨hofS', -, htIn'⟩ := base_gain85_ring_aux_ofSlow T' hB p hbase'
  have hofS'S : T'.pl.ofSlow 0 (8 / 5) = S := hofS'
  have hsteer : (Tref.pl.P 1).steer = (T₀.pl.P 1).steer := by
    rw [hTref.baseOK.steer1, hT₀.baseOK.steer1]
  have haPrev : (Tref.pl.P 1).aPrev = (T₀.pl.P 1).aPrev := by
    rw [hTref.baseOK.units1, hT₀.baseOK.units1, hTref.base, hT₀.base]
  have hRA := hindep Λ₁ T₀ hT₀ hAg hAgR hsteer haPrev hNlo Tr T' cr c (Tr.pl.ofSlow 0 (8 / 5)) t₁ μr
      ρr κr Kφr μδ ρ κδ Kφ
    hFr hρr hF hρ (min_le_left _ _) (by rw [hofS'S, hofSrS]; exact min_le_left _ _)
  rw [hofSrS] at hRA
  have hgr : ∀ u ∈ Icc 0 (min S t₁), T'.pl.growth 1 u = Tr.pl.growth 1 u := by
    intro u hu
    have h0 : (0 : ℝ) ≤ min S t₁ := hu.1.trans hu.2
    have hk := (hRA.1).2.2.1 1 le_rfl le_rfl u (by rw [htInr]; exact hu)
    have h2 := (hk.2 (Tr.pl.tIn 1) (by rw [htInr]; exact ⟨le_rfl, h0⟩)).2
    rw [htInr] at h2
    unfold Tower.TowerData.growth
    rw [htIn', htInr, h2]
  refine ⟨fun u hu hule ↦ ?_, fun hle ↦ ?_⟩
  · rw [hofS'S] at hule
    rw [hgr u ⟨hu.1, le_min hule hu.2⟩]
    exact hmonr ⟨hu.1, hule⟩ ⟨hSpos.le, le_rfl⟩ hule
  · rw [hofS'S] at hle ⊢
    exact (hgr S ⟨hSpos.le, by rw [min_eq_left hle]⟩).symm

/-- During the free window a run that agrees with the prefix has zero steering angle and child
slope, level 1, and growth and drive `cosh` and `sinh` of `√(κ_c A₀) u`. -/
theorem base_hab_ring_aux_free {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    {pde : PDEIface g b.kapC Pr} {K : KOp} (p : Tower.BaseParams) (T₀ T : TowerData g b.kapC Pr)
    (Λ₁ : ℝ) (hT₀ : T₀.IsBasePrefixRing pde K Cg b p Λ₁) (hB : T.BaseOKRing Cg b)
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1)) :
    ∀ u ∈ Icc 0 (T.pl.manStart 1), T.pl.ψ u = 0 ∧ T.pl.childC 0 u = 0 ∧
      inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) = 1 ∧
      T.pl.growth 1 u = Real.cosh (Real.sqrt (b.kapC * T.pl.base.A0) * u) ∧
      T.pl.whatD 1 u = Real.sinh (Real.sqrt (b.kapC * T.pl.base.A0) * u) := by
  have hagpl := hag.1
  have hmsEq : T₀.pl.manStart 1 = T.pl.manStart 1 := hagpl.2.2.2 (Or.inl le_rfl)
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact hT₀.t_zero
  intro u hu
  have hu₀ : u ∈ Icc 0 (T₀.pl.manStart 1) := ⟨hu.1, by rw [hmsEq]; exact hu.2⟩
  have hψ : T.pl.ψ u = 0 := by rw [← hagpl.1 u hu₀.2]; exact (hT₀.psi_zero u hu₀).1
  obtain ⟨-, -, -, hX₀, -⟩ := hT₀.frozen u hu₀
  have hX : ∀ x, T.pl.X 1 u x = x 0 := fun x ↦ by
    rw [← (hagpl.2.2.1 1 le_rfl le_rfl u ⟨by rw [htIn₀]; exact hu.1, hu₀.2⟩).1 x]; exact hX₀ x
  have hXf : T.pl.X 1 u = fun x : R2 ↦ x 0 := funext hX
  have hpd0 : pd 0 (T.pl.X 1 u) 0 = 1 := by
    rw [hXf, pd, show (fun x : R2 ↦ x 0) = ⇑(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]; simp [e]
  have hpd1 : pd 1 (T.pl.X 1 u) 0 = 0 := by
    rw [hXf, pd, show (fun x : R2 ↦ x 0) = ⇑(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]; simp [e]
  have hxi1 : T.pl.xiN 1 u = e 0 := by
    unfold Tower.TowerData.xiN; rw [ite_eq_right one_ne_zero, hpd0, hpd1]; simp
  have hxi0 : T.pl.xiN 0 u = e 1 := by
    have h : T.pl.xiN 0 u = frameE2 (T.pl.ψ u) := by simp [Tower.TowerData.xiN]
    rw [h, hψ]; ext i; fin_cases i <;> simp [frameE2, e]
  have hperp : perp (e 0 : R2) = e 1 := by ext i; fin_cases i <;> simp [perp, e]
  have hin : ∀ a b' : R2, inner ℝ a b' = a 0 * b' 0 + a 1 * b' 1 := fun a b' ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
  have hlev : inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) = 1 := by
    rw [hxi1, hxi0, hperp, hin]; simp [e]
  have hC : T.pl.childC 0 u = 0 := by
    unfold Tower.TowerData.childC
    rw [hxi1, hxi0]
    have : inner ℝ (e 0 : R2) ((‖(e 1 : R2)‖)⁻¹ • (e 1 : R2)) = 0 := by
      rw [inner_smul_right, hin]; simp [e]
    rw [this]; simp
  obtain ⟨hg, hw⟩ := hB.free_growth u hu
  exact ⟨hψ, hC, hlev, hg, hw⟩

/-- Scalars of the base stage: `0.0057 ≤ ψ₀(1) ≤ 0.01`, the rate of node background 1 is `√10⁵`, and
the numerical conditions of `HabRing` for `ρ = (10⁴/ψ₀)²`. -/
theorem base_hab_ring_aux_scalars {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (hB : T.BaseOKRing Cg b) (t₁ : ℝ) (hAflat : (T.nbg 1 t₁).Aflat = T.pl.base.A0) :
    0 < T.pl.psi0 1 ∧ (0.0057 : ℝ) ≤ T.pl.psi0 1 ∧ T.pl.psi0 1 ≤ 0.01 ∧
    0 < (T.nbg 1 t₁).sigma b.kapC ∧ (T.nbg 1 t₁).sigma b.kapC = Real.sqrt (b.kapC * T.pl.base.A0) ∧
    Real.sqrt (b.kapC * T.pl.base.A0) = Real.sqrt 1e5 ∧
    (42 : ℝ) ≤ (1e4 / T.pl.psi0 1) ^ 2 ∧
    36 * ((1e4 / T.pl.psi0 1) ^ 2) ^ (-(1 / 2 : ℝ)) / T.pl.psi0 1 + 0.018 * T.pl.psi0 1 ≤
      Real.log 2 / 2 := by
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hψ' : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.pl.psi0 1 := by rw [hψ']; positivity
  have hψge : (0.0057 : ℝ) ≤ T.pl.psi0 1 := by rw [hψ']; exact Tower.base_child_records_aux_psi0_ge
  have hψle : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  have hsig : (T.nbg 1 t₁).sigma b.kapC = Real.sqrt (b.kapC * T.pl.base.A0) := by
    change Real.sqrt (b.kapC * Layer.Background.Aflat (T.nbg 1 t₁).toBackground) = _
    rw [show Layer.Background.Aflat (T.nbg 1 t₁).toBackground = T.pl.base.A0 from hAflat]
  have hσpos : 0 < (T.nbg 1 t₁).sigma b.kapC := by rw [hsig, hκA]; positivity
  have hq : 1e6 ≤ 1e4 / T.pl.psi0 1 := by rw [le_div_iff₀ hψpos]; nlinarith
  have hq0 : 0 < 1e4 / T.pl.psi0 1 := by positivity
  have hrpow : ((1e4 / T.pl.psi0 1) ^ 2) ^ (-(1 / 2 : ℝ)) = T.pl.psi0 1 / 1e4 := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hq0.le, inv_div]
  refine ⟨hψpos, hψge, by linarith, hσpos, hsig, by rw [hκA], by nlinarith, ?_⟩
  rw [hrpow]
  have h1 : 36 * (T.pl.psi0 1 / 1e4) / T.pl.psi0 1 = 0.0036 := by field_simp; ring
  rw [h1]
  have hlog := Real.log_two_gt_d9
  nlinarith

/-- On the base stage the growth of layer 1 has derivative `σ a_c whatD`. -/
theorem base_hab_ring_aux_growth_deriv {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (t₁ : ℝ) (htIn : T.pl.tIn 1 = 0) (ht : 0 ≤ t₁)
    (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 t₁)) (hK : T.IsKinOnRing 1 t₁ R)
    (hμ : ContinuousOn (T.nbg 1 t₁).mu (Icc 0 t₁)) :
    ∀ τ ∈ Icc 0 t₁, HasDerivWithinAt (T.pl.growth 1)
      ((T.nbg 1 t₁).sigma b.kapC * (R.ac τ * T.pl.whatD 1 τ)) (Icc 0 t₁) τ := by
  have hJ : Icc (T.nbg 1 t₁).tIn (T.nbg 1 t₁).τ = Icc 0 t₁ := by
    change Icc (T.pl.tIn 1) t₁ = _; rw [htIn]
  have hprop := Layer.Rtil_prop R (by rw [hJ]; exact hμ)
  have hsJ : T.pl.tIn 1 ∈ Icc (T.pl.tIn 1) t₁ := ⟨le_rfl, by rw [htIn]; exact ht⟩
  have hReq : ∀ s ∈ Icc 0 t₁, R.Rtil s (T.pl.tIn 1) = T.pl.Rhat 1 s (T.pl.tIn 1) :=
    fun s hs ↦ hK.Rtil_eq (T.pl.tIn 1) hsJ s (by rw [htIn]; exact hs)
  intro τ hτ
  have heqn := hprop.eqn (T.pl.tIn 1) (by rw [hJ, htIn]; exact ⟨le_rfl, ht⟩) τ
      (by rw [hJ]; exact hτ)
  rw [hJ] at heqn
  have h1 : HasDerivWithinAt (fun s ↦ T.pl.Rhat 1 s (T.pl.tIn 1))
      ((((T.nbg 1 t₁).sigma b.kapC • ampGen (R.ac τ) (R.bc τ)).comp (T.pl.Rhat 1 τ (T.pl.tIn 1))))
        (Icc 0 t₁) τ := by
    rw [← hReq τ hτ]
    exact heqn.congr_of_mem (fun s hs ↦ (hReq s hs).symm) hτ
  have hvec : HasDerivWithinAt (fun s ↦ T.pl.Rhat 1 s (T.pl.tIn 1) (e 0))
      ((((T.nbg 1 t₁).sigma b.kapC • ampGen (R.ac τ) (R.bc τ)).comp (T.pl.Rhat 1 τ (T.pl.tIn 1)))
        (e 0)) (Icc 0 t₁) τ := by
    simpa using h1.clm_apply (hasDerivWithinAt_const τ _ (e 0))
  have h2 := Tower.hasDerivWithinAt_apply_coord hvec 0
  refine h2.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
    (ampGen_opNorm_apply_aux _ _ _).1]
  rfl

/-- On a well-formed node background the coefficients `a_c` and `b_c` of a recipe of layer 1 are
continuous. -/
theorem base_hab_ring_aux_cont {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (t₁ : ℝ) (htIn : T.pl.tIn 1 = 0) (hκ : 0 < b.kapC)
    (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 t₁)) (hK : T.IsKinOnRing 1 t₁ R)
    (hwf : (T.nbg 1 t₁).WellFormed) :
    ContinuousOn R.ac (Icc 0 t₁) ∧ ContinuousOn R.bc (Icc 0 t₁) := by
  have h := manR_laws_aux_coefCont T 1 le_rfl hκ t₁ R hK hwf
  rw [htIn] at h
  exact h

/-- Before the crossing the base run has positive growth, `ψ₀ whatD ≤ 0.32 growth`,
`0.63 growth ≤ whatD`, and steering angle `ψ₀ flatStep(s)`. -/
theorem base_hab_ring_aux_run {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (c : ControlMember flatScheme) (hψpos : 0 < T.pl.psi0 1) (hψle : T.pl.psi0 1 ≤ 1 / 100)
    (hGms : T.pl.growth 1 (T.pl.manStart 1) =
      Real.cosh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1))
    (hσms : 2 ≤ Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1) (hlam : T.pl.levelScale 0 = 1)
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (εR ηR : ℝ) (hbox : dR.InAdditiveBox εR ηR)
    (hεR : εR ≤ 0.0008) (hηR : ηR ≤ 0.0002)
    (hsol : ReducedSystem.SolvesDressedRs (T.pl.psi0 1) dR (fun s ↦
      T.pl.ψ (T.pl.ofSlow 0 s) / T.pl.psi0 1)
      (T.pl.zOf 0) 0 (T.pl.slow 0 (T.pl.t 1)))
    (hinit : T.pl.zOf 0 0 = rsInit (T.pl.psi0 1) 0 (T.pl.growth 1 (T.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1) *
        T.pl.growth 1 (T.pl.manStart 1)))
    (sv σv : ℝ) (hcr : Evolution.Crossed T 0 sv)
    (hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.pl.ψ (T.pl.ofSlow 0 s) =
      T.pl.psi0 1 * ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
        T.pl.childC 0 (T.pl.ofSlow 0 s')) s)
    (hSD : T.pl.slow 0 (T.pl.t 1) = sv + c.D)
    (hW6 : ∀ s ∈ Icc 0 sv, (T.pl.zOf 0 s).V / (T.pl.zOf 0 s).Θ ≤ 0.3012) :
    ∀ s ∈ Icc 0 sv, 0 < T.pl.growth 1 (T.pl.ofSlow 0 s) ∧
      T.pl.psi0 1 * T.pl.whatD 1 (T.pl.ofSlow 0 s) ≤ 0.32 * T.pl.growth 1 (T.pl.ofSlow 0 s) ∧
      0.63 * T.pl.growth 1 (T.pl.ofSlow 0 s) ≤ T.pl.whatD 1 (T.pl.ofSlow 0 s) ∧
      T.pl.ψ (T.pl.ofSlow 0 s) = T.pl.psi0 1 * flatStep s := by
  obtain ⟨hsv0, hbefore, hcross⟩ := hcr
  have hD : 0 < c.D := c.pos
  have hzC : ∀ s, (T.pl.zOf 0 s).C = T.pl.childC 0 (T.pl.ofSlow 0 s) := fun s ↦ rfl
  have hzΘ : ∀ s, (T.pl.zOf 0 s).Θ = T.pl.growth 1 (T.pl.ofSlow 0 s) := fun s ↦ rfl
  have hzV : ∀ s, (T.pl.zOf 0 s).V =
      T.pl.psi0 1 * T.pl.levelScale 0 * T.pl.whatD 1 (T.pl.ofSlow 0 s) := fun s ↦ rfl
  have hG0 : 0 < T.pl.growth 1 (T.pl.manStart 1) := by rw [hGms]; exact Real.cosh_pos _
  have hw0 : 0 ≤ Real.tanh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) (Real.cosh_pos _).le
  have hw96 : 0.96 ≤ Real.tanh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1) :=
    Tower.base_hab_aux_tanh_two _ hσms
  have hw1 : Real.tanh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1) ≤ 1 :=
    (Real.tanh_lt_one _).le
  have hbx : IsBoxPoint (T.pl.psi0 1) 0 (T.pl.growth 1 (T.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1)) :=
    ⟨⟨hψpos, hψle, ⟨le_rfl, zero_le_one⟩, ⟨hw0, by linarith⟩, by norm_num⟩, hG0⟩
  have heps : ∀ s, |dR.ε₁ s| ≤ 0.0015 ∧ |dR.ε₂ s| ≤ 0.0015 ∧ |dR.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hbox.eps1 s).trans (by linarith), (hbox.eps2 s).trans (by linarith),
      (hbox.eps3 s).trans (by linarith)⟩
  have hsvD : sv ≤ sv + c.D := by linarith
  have hctl : ∀ s ∈ Icc 0 sv, T.pl.ψ (T.pl.ofSlow 0 s) / T.pl.psi0 1 = flatControl s := by
    intro s hs
    rw [hψeq s ⟨hs.1, hs.2.trans hsvD⟩, mul_div_cancel_left₀ _ hψpos.ne']
    unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left hs.2]
  have hsolv : ReducedSystem.SolvesDressedRs (T.pl.psi0 1) dR flatControl (T.pl.zOf 0) 0 sv := by
    refine ⟨hsol.1.mono (Icc_subset_Icc le_rfl (by rw [hSD]; exact hsvD)), fun s hs ↦ ?_⟩
    have h := hsol.2 s ⟨hs.1, by rw [hSD]; linarith [hs.2]⟩
    simp only at h
    rwa [hctl s ⟨hs.1.le, hs.2.le⟩] at h
  let Rpc : ReducedSystem.DressedPreCrossingRun (T.pl.psi0 1) 0 (T.pl.growth 1 (T.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1)) flatControl dR :=
    { x := T.pl.zOf 0, sv := sv, Θ₀_pos := hG0, sv_pos := hsv0, solves := hsolv,
      init := hinit,
      before := fun s hs ↦ by rw [hzC]; exact hbefore s hs,
      crossing := by rw [hzC]; exact hcross }
  have hfloor := flat_dressed_slope_floor (T.pl.psi0 1) 0 _ _ hbx dR hdR εR ηR hbox (by linarith)
      (by linarith) Rpc
  have hr0 : 0.63 * T.pl.psi0 1 ≤ (Rpc.x 0).V / (Rpc.x 0).Θ := by
    change 0.63 * T.pl.psi0 1 ≤ (T.pl.zOf 0 0).V / (T.pl.zOf 0 0).Θ
    rw [hinit]
    simp only [rsInit, St.V, St.Θ, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons]
    rw [show T.pl.psi0 1 * (Real.tanh (Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.manStart 1) *
        T.pl.growth 1 (T.pl.manStart 1)) /
        T.pl.growth 1 (T.pl.manStart 1) =
          T.pl.psi0 1 * Real.tanh (Real.sqrt
            (b.kapC * T.pl.base.A0) * T.pl.manStart 1) by field_simp]
    nlinarith
  have hposz := dressedRun_pos_unique_a_aux (T.pl.psi0 1) 0 _ _ ⟨hbx.1, hG0⟩ dR hdR heps Rpc
  have hx : Rpc.x = T.pl.zOf 0 := rfl
  intro s hs
  have hGs : 0 < T.pl.growth 1 (T.pl.ofSlow 0 s) := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, show T.pl.ofSlow 0 0 =
          T.pl.manStart 1 by unfold Tower.TowerData.ofSlow; simp]; exact hG0
    · have := (hposz s ⟨h, hs.2⟩).1; rwa [hx, hzΘ] at this
  refine ⟨hGs, ?_, ?_, ?_⟩
  · have h6 := hW6 s hs
    rw [hzV, hzΘ, hlam, mul_one, div_le_iff₀ hGs] at h6
    linarith
  · have hf := le_trans (le_min hr0 le_rfl) (hfloor s hs)
    rw [hx, hzV, hzΘ, hlam, mul_one, le_div_iff₀ hGs] at hf
    nlinarith
  · have := hctl s hs
    rw [div_eq_iff hψpos.ne'] at this
    rw [this, mul_comm]; rfl

/-- Arithmetic of the dressing factors: with `x, y` within `10⁻⁴` of 1 and `|z| ≤ 10⁻⁴`, `x e^z/y`
and `x y e^(-z)` are positive and within `10⁻³` of 1. -/
theorem base_hab_ring_aux_dress (x y z : ℝ) (hx : |x - 1| ≤ 1e-4) (hy : |y - 1| ≤ 1e-4)
    (hz : |z| ≤ 1e-4) :
    |x / y * Real.exp z - 1| ≤ 1e-3 ∧ |y * x * Real.exp (-z) - 1| ≤ 1e-3 ∧ 0 < x / y * Real.exp z ∧
        0 < y * x * Real.exp (-z) := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hez : |Real.exp z - 1| ≤ 2 * |z| :=
    Real.abs_exp_sub_one_le (by linarith [abs_nonneg z] : |z| ≤ 1)
  have hez' : |Real.exp (-z) - 1| ≤ 2 * |-z| :=
    Real.abs_exp_sub_one_le (by rw [abs_neg]; linarith [abs_nonneg z] : |-z| ≤ 1)
  rw [abs_neg] at hez'
  obtain ⟨he1, he2⟩ := abs_le.1 hez
  obtain ⟨he3, he4⟩ := abs_le.1 hez'
  have hypos : 0 < y := by linarith
  have hxpos : 0 < x := by linarith
  have hE0 : 0 < Real.exp z := Real.exp_pos _
  have hE1 : 0 < Real.exp (-z) := Real.exp_pos _
  have hy1' : (1 : ℝ) - 1e-4 ≤ y := by linarith
  have hx1' : (1 : ℝ) - 1e-4 ≤ x := by linarith
  refine ⟨?_, ?_, by positivity, by positivity⟩
  · rw [abs_le]
    constructor
    · have h1 : (1 - 1e-4) / (1 + 1e-4) * (1 - 2e-4) ≤ x / y * Real.exp z := by
        have ha : (1 - 1e-4) / (1 + 1e-4) ≤ x / y := by
          rw [div_le_div_iff₀ (by norm_num) hypos]; nlinarith
        have hb : (1 : ℝ) - 2e-4 ≤ Real.exp z := by linarith [abs_nonneg z]
        exact mul_le_mul ha hb (by norm_num) (div_nonneg hxpos.le hypos.le)
      linarith
    · have h1 : x / y * Real.exp z ≤ (1 + 1e-4) / (1 - 1e-4) * (1 + 2e-4) := by
        have ha : x / y ≤ (1 + 1e-4) / (1 - 1e-4) := by
          rw [div_le_div_iff₀ hypos (by norm_num)]; nlinarith
        have hb : Real.exp z ≤ 1 + 2e-4 := by linarith [abs_nonneg z]
        exact mul_le_mul ha hb hE0.le (by positivity)
      linarith
  · rw [abs_le]
    constructor
    · have h1 : (1 - 1e-4) * (1 - 1e-4) * (1 - 2e-4) ≤ y * x * Real.exp (-z) := by
        have hb : (1 : ℝ) - 2e-4 ≤ Real.exp (-z) := by linarith [abs_nonneg z]
        have hab : (1 - 1e-4) * (1 - 1e-4) ≤ y * x := mul_le_mul hy1' hx1' (by norm_num) hypos.le
        exact mul_le_mul hab hb (by norm_num) (by positivity)
      linarith
    · have h1 : y * x * Real.exp (-z) ≤ (1 + 1e-4) * (1 + 1e-4) * (1 + 2e-4) := by
        have hb : Real.exp (-z) ≤ 1 + 2e-4 := by linarith [abs_nonneg z]
        have hab : y * x ≤ (1 + 1e-4) * (1 + 1e-4) :=
          mul_le_mul (by linarith) (by linarith) hxpos.le (by norm_num)
        exact mul_le_mul hab hb hE1.le (by positivity)
      linarith

/-- Recipe facts before the crossing: positive growth, `b_c > 0` until the crossing where it
vanishes, `whatD ≤ 0.32 growth/ψ₀`, `0.619 growth ≤ whatD` after the burn-in, and `a_c, |b_c| ≤ 3/2`
during it. -/
theorem base_hab_ring_aux_pre {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (c : ControlMember flatScheme) (hψpos : 0 < T.pl.psi0 1) (hψle : T.pl.psi0 1 ≤ 1 / 100)
    (hϖpos : 0 < T.pl.varpiS 0)
    (hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1)
    (hσpos : 0 < Real.sqrt (b.kapC * T.pl.base.A0))
    (hms2 : 2 / Real.sqrt (b.kapC * T.pl.base.A0) ≤ T.pl.manStart 1)
    (hfree : ∀ u ∈ Icc 0 (T.pl.manStart 1), T.pl.ψ u = 0 ∧ T.pl.childC 0 u = 0 ∧
      inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) = 1 ∧
      T.pl.growth 1 u = Real.cosh (Real.sqrt (b.kapC * T.pl.base.A0) * u) ∧
      T.pl.whatD 1 u = Real.sinh (Real.sqrt (b.kapC * T.pl.base.A0) * u))
    (sv : ℝ) (hcr : Evolution.Crossed T 0 sv) (hSD : T.pl.slow 0 (T.pl.t 1) = sv + c.D)
    (hrunz : ∀ s ∈ Icc 0 sv, 0 < T.pl.growth 1 (T.pl.ofSlow 0 s) ∧
      T.pl.psi0 1 * T.pl.whatD 1 (T.pl.ofSlow 0 s) ≤ 0.32 * T.pl.growth 1 (T.pl.ofSlow 0 s) ∧
      0.63 * T.pl.growth 1 (T.pl.ofSlow 0 s) ≤ T.pl.whatD 1 (T.pl.ofSlow 0 s) ∧
      T.pl.ψ (T.pl.ofSlow 0 s) = T.pl.psi0 1 * flatStep s)
    (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)))
    (hreads : ∀ u ∈ Icc 0 (T.pl.t 1), ∃ fa fb : ℝ, |fa - 1| ≤ 1e-3 ∧ |fb - 1| ≤ 1e-3 ∧ 0 < fb ∧
      R.ac u = fa * (T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 u)) ∧
      R.bc u = fb * (Real.cos (T.pl.ψ u) - T.pl.childC 0 u / T.pl.psi0 1 * Real.sin (T.pl.ψ u)) ∧
      R.growth u = T.pl.growth 1 u ∧ R.whatDc u = T.pl.whatD 1 u) :
    (0 < T.pl.ofSlow 0 sv ∧ T.pl.manStart 1 < T.pl.ofSlow 0 sv ∧ T.pl.ofSlow 0 sv < T.pl.t 1) ∧
    (∀ t ∈ Icc 0 (T.pl.ofSlow 0 sv), 0 < R.growth t) ∧
    ((∀ t ∈ Ico 0 (T.pl.ofSlow 0 sv), 0 < R.bc t) ∧ R.bc (T.pl.ofSlow 0 sv) = 0) ∧
    (∀ t ∈ Icc 0 (T.pl.ofSlow 0 sv), R.whatDc t ≤ (0.32 / T.pl.psi0 1) * R.growth t) ∧
    (∀ t ∈ Icc (0 + 2 / Real.sqrt (b.kapC * T.pl.base.A0)) (T.pl.ofSlow 0 sv),
      0.619 * R.growth t ≤ R.whatDc t) ∧
    (∀ t ∈ Icc 0 (0 + 2 / Real.sqrt (b.kapC * T.pl.base.A0)), R.ac t ≤
      3 / 2 ∧ |R.bc t| ≤ 3 / 2) := by
  have hslow : ∀ t', T.pl.slow 0 t' = T.pl.varpiS 0 * (t' - T.pl.manStart 1) := fun _ ↦ rfl
  have hsof : ∀ t', T.pl.ofSlow 0 (T.pl.slow 0 t') = t' := fun t' ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖpos.ne']; ring
  have hofsmono : StrictMono (T.pl.ofSlow 0) := fun a a' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_lt_div_of_pos_right hab hϖpos]
  obtain ⟨hsv0, hbefore, hcross⟩ := hcr
  have hD : 0 < c.D := c.pos
  set tv := T.pl.ofSlow 0 sv with htv
  have htvms : T.pl.manStart 1 < tv := by
    have := hofsmono hsv0
    rwa [show T.pl.ofSlow 0 0 = T.pl.manStart 1 by unfold Tower.TowerData.ofSlow; simp] at this
  have htv1 : tv < T.pl.t 1 := by
    have h : T.pl.t 1 = T.pl.ofSlow 0 (sv + c.D) := by rw [← hSD, hsof]
    rw [htv, h]; exact hofsmono (by linarith)
  have htv0 : 0 < tv := hms.1.trans htvms
  have hread : ∀ t ∈ Icc (T.pl.manStart 1) tv, T.pl.slow 0 t ∈ Icc 0 sv ∧
      T.pl.ofSlow 0 (T.pl.slow 0 t) = t := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, hsof t⟩
    · rw [hslow]; exact mul_nonneg hϖpos.le (by linarith [ht.1])
    · by_contra hlt; push Not at hlt
      have := hofsmono hlt; rw [hsof] at this; exact absurd ht.2 (not_le.2 this)
  refine ⟨⟨htv0, htvms, htv1⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨fa, fb, -, -, -, -, -, hg, -⟩ := hreads t ⟨ht.1, ht.2.trans htv1.le⟩
    rw [hg]
    rcases le_or_gt t (T.pl.manStart 1) with h | h
    · rw [(hfree t ⟨ht.1, h⟩).2.2.2.1]; exact Real.cosh_pos _
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2⟩
      have := (hrunz _ hsI).1; rwa [hts] at this
  · intro t ht
    have htI : t ∈ Icc 0 (T.pl.t 1) := ⟨ht.1, ht.2.le.trans htv1.le⟩
    obtain ⟨fa, fb, -, -, hfb, -, hb, -, -⟩ := hreads t htI
    rw [hb]
    refine mul_pos hfb ?_
    rcases le_or_gt t (T.pl.manStart 1) with h | h
    · obtain ⟨hψ0, hC0, -⟩ := hfree t ⟨ht.1, h⟩
      rw [hψ0, hC0]; simp
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2.le⟩
      have hslt : T.pl.slow 0 t < sv := by grind
      have hψt : T.pl.ψ t = T.pl.psi0 1 * flatStep (T.pl.slow 0 t) := by grind
      have hβ := hbefore (T.pl.slow 0 t) ⟨hsI.1, hslt⟩
      rw [hts] at hβ
      obtain ⟨hrepr, hcos⟩ := Tower.base_hab_aux_torque (C := T.pl.childC 0 t) hψpos hψle
        (ReducedSystem.flatRealizedControl_smooth_step_aux (T.pl.slow 0 t))
      rw [hψt, hrepr]
      exact mul_pos hcos (by unfold flatControl at hβ; linarith)
  · have htvI : tv ∈ Icc 0 (T.pl.t 1) := ⟨htv0.le, htv1.le⟩
    obtain ⟨fa, fb, -, -, -, -, hb, -, -⟩ := hreads tv htvI
    rw [hb]
    have hψt : T.pl.ψ tv = T.pl.psi0 1 * flatStep sv := (hrunz sv ⟨hsv0.le, le_rfl⟩).2.2.2
    obtain ⟨hrepr, -⟩ := Tower.base_hab_aux_torque (C := T.pl.childC 0 tv) hψpos hψle
      (ReducedSystem.flatRealizedControl_smooth_step_aux sv)
    rw [hψt, hrepr]
    unfold flatControl at hcross
    rw [htv, hcross, sub_self, mul_zero, mul_zero]
  · intro t ht
    have htI : t ∈ Icc 0 (T.pl.t 1) := ⟨ht.1, ht.2.trans htv1.le⟩
    obtain ⟨fa, fb, -, -, -, -, -, hg, hw⟩ := hreads t htI
    rw [hg, hw]
    rcases le_or_gt t (T.pl.manStart 1) with h | h
    · obtain ⟨-, -, -, hgr, hwh⟩ := hfree t ⟨ht.1, h⟩
      rw [hgr, hwh]
      have hc : 0 < Real.cosh (Real.sqrt (b.kapC * T.pl.base.A0) * t) := Real.cosh_pos _
      have hth : Real.sinh (Real.sqrt (b.kapC * T.pl.base.A0) * t) ≤
          Real.cosh (Real.sqrt (b.kapC * T.pl.base.A0) * t) :=
        (Real.sinh_lt_cosh _).le
      have h32 : (1 : ℝ) ≤ 0.32 / T.pl.psi0 1 := by rw [le_div_iff₀ hψpos]; linarith
      nlinarith
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2⟩
      obtain ⟨hGt, h6, -, -⟩ := hrunz _ hsI
      rw [hts] at hGt h6
      rw [div_mul_eq_mul_div, le_div_iff₀ hψpos]
      linarith
  · intro t ht
    rw [zero_add] at ht
    have ht0' : 0 ≤ t := le_trans (by positivity) ht.1
    have htI : t ∈ Icc 0 (T.pl.t 1) := ⟨ht0', ht.2.trans htv1.le⟩
    obtain ⟨fa, fb, -, -, -, -, -, hg, hw⟩ := hreads t htI
    rw [hg, hw]
    rcases le_or_gt t (T.pl.manStart 1) with h | h
    · obtain ⟨-, -, -, hgr, hwh⟩ := hfree t ⟨ht0', h⟩
      rw [hgr, hwh]
      have h2 : 2 ≤ Real.sqrt (b.kapC * T.pl.base.A0) * t := by
        have := mul_le_mul_of_nonneg_left ht.1 hσpos.le
        rwa [mul_div_cancel₀ _ hσpos.ne'] at this
      have hth := Tower.base_hab_aux_tanh_two _ h2
      rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)] at hth
      linarith [Real.cosh_pos (Real.sqrt (b.kapC * T.pl.base.A0) * t)]
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2⟩
      obtain ⟨hGt, -, hf, -⟩ := hrunz _ hsI
      rw [hts] at hGt hf
      linarith
  · intro t ht
    rw [zero_add] at ht
    have htms : t ≤ T.pl.manStart 1 := ht.2.trans hms2
    have htI : t ∈ Icc 0 (T.pl.t 1) := ⟨ht.1, htms.trans hms.2.le⟩
    obtain ⟨hψ0, hC0, -⟩ := hfree t ⟨ht.1, htms⟩
    obtain ⟨fa, fb, hfa, hfb, -, ha, hb, -, -⟩ := hreads t htI
    rw [ha, hb, hψ0, hC0]
    unfold feedDen
    simp only [Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, zero_div, mul_one]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, div_self (pow_ne_zero 2 hψpos.ne'), mul_one]
    obtain ⟨_, h2⟩ := abs_le.1 hfa
    constructor
    · linarith
    · rw [abs_le]; obtain ⟨h3, h4⟩ := abs_le.1 hfb; constructor <;> linarith

/-- The flat factor `flatBeta` stays at most `1.35` when `C` grows at most quadratically from the
crossing value. -/
private theorem base_hab_ring_aux_betacap {ψ₀ σv D u C Cv Φv : ℝ} (hτ : Cv * (Real.tan ψ₀ / ψ₀) = 1)
    (hτ1 : 1 ≤ Real.tan ψ₀ / ψ₀)
    (hτ2 : Real.tan ψ₀ / ψ₀ ≤ 1.0001) (hσ0 : 0 ≤ σv) (hσ1 : σv ≤ 1.4112) (hD : 0 < D)
    (hD1 : D ≤ 1.60)
    (hu0 : 0 ≤ u) (huD : u ≤ D) (hΦ1 : Φv ≤ 1.4115)
    (hCle : C ≤ Cv + (Φv + 0.0043) * u + 0.6765 * u ^ 2) :
    ReducedSystem.flatBeta ψ₀ σv D u C ≤ 1.35 := by
  obtain ⟨hH0, hH1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux (u / ReducedSystem.u0)
  obtain ⟨hH0', _⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
      ((u - D + ReducedSystem.u0) / ReducedSystem.u0)
  have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ0 hu0
  have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ0 hD hu0 huD
  have hσD : σv * D ≤ 1.4112 * 1.60 := mul_le_mul hσ1 hD1 hD.le (by norm_num)
  have hhump : ReducedSystem.flatHump σv D u ≤ 0.335 := by
    unfold ReducedSystem.flatHump
    have h1 : bProfile σv D u * (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0)) ≤
        4 * σv * D / 27 :=
      (mul_le_of_le_one_right hb0 (by linarith)).trans hb1
    linarith
  have hcoast : (C * Real.tan ψ₀ / ψ₀) * (1 - flatStep (u / ReducedSystem.u0)) ≤
      1.32 * (1 - flatStep (u / ReducedSystem.u0)) := by
    rcases le_or_gt ReducedSystem.u0 u with hbig | hsmall
    · have : flatStep (u / ReducedSystem.u0) = 1 :=
        ReducedSystem.flatStep_of_one_le _
          ((one_le_div (by unfold ReducedSystem.u0; norm_num)).mpr hbig)
      rw [this]; simp
    · apply mul_le_mul_of_nonneg_right _ (by linarith)
      have hu2 : u ≤ 0.2 := by unfold ReducedSystem.u0 at hsmall; linarith
      have hp1 : (Φv + 0.0043) * u ≤ 1.4158 * 0.2 := mul_le_mul (by linarith) hu2 hu0 (by norm_num)
      have hp2 : u ^ 2 ≤ 0.2 * 0.2 := by rw [sq]; exact mul_le_mul hu2 hu2 hu0 (by norm_num)
      have hCu : C ≤ Cv + 0.311 := by linarith
      have ht0 : 0 ≤ Real.tan ψ₀ / ψ₀ := by linarith
      calc C * Real.tan ψ₀ / ψ₀ = C * (Real.tan ψ₀ / ψ₀) := by ring
        _ ≤ (Cv + 0.311) * (Real.tan ψ₀ / ψ₀) := mul_le_mul_of_nonneg_right hCu ht0
        _ = 1 + 0.311 * (Real.tan ψ₀ / ψ₀) := by rw [add_mul, hτ]
        _ ≤ 1.32 := by linarith
  have hprod := mul_le_mul_of_nonneg_right hhump hH0
  have e : ReducedSystem.flatBeta ψ₀ σv D u C =
      (C * Real.tan ψ₀ / ψ₀) * (1 - flatStep (u / ReducedSystem.u0)) +
      flatStep (u / ReducedSystem.u0) +
      ReducedSystem.flatHump σv D u * flatStep (u / ReducedSystem.u0) := by
        unfold ReducedSystem.flatBeta; ring
  rw [e]; nlinarith

/-- Recipe facts after the crossing: `b_c ≤ 0`, `|b_c| ≤ 0.36`, `a_c ≤ 1.3 ψ₀²`, and `b_c` vanishes
at landing. -/
theorem base_hab_ring_aux_post_b {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T₀ T : TowerData g b.kapC Pr)
    (c : ControlMember flatScheme) (hψpos : 0 < T.pl.psi0 1) (hψle : T.pl.psi0 1 ≤ 1 / 100)
    (hϖpos : 0 < T.pl.varpiS 0)
    (hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1)
    (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (dR : ReducedSystem.Dressing) (εR ηR : ℝ) (hbox : dR.InAdditiveBox εR ηR) (hεR : εR ≤ 0.0008)
    (hηR : ηR ≤ 0.0002)
    (hsol : ReducedSystem.SolvesDressedRs (T.pl.psi0 1) dR (fun s ↦
      T.pl.ψ (T.pl.ofSlow 0 s) / T.pl.psi0 1)
      (T.pl.zOf 0) 0 (T.pl.slow 0 (T.pl.t 1)))
    (sv σv : ℝ) (hcr : Evolution.Crossed T 0 sv)
    (hσ : HasDerivWithinAt (fun s ↦
      overTilt (T.pl.psi0 1) (flatControl s) (T.pl.childC 0 (T.pl.ofSlow 0 s))) σv (Iic sv) sv)
    (hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.pl.ψ (T.pl.ofSlow 0 s) =
      T.pl.psi0 1 * ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
        T.pl.childC 0 (T.pl.ofSlow 0 s')) s)
    (hSD : T.pl.slow 0 (T.pl.t 1) = sv + c.D)
    (hσI : ReducedSystem.dressedCoastSigma (T.pl.psi0 1) dR sv (T.pl.zOf 0 sv) ∈
      Icc (1.3965 : ℝ) 1.4112)
    (hσpin : ∀ σv' : ℝ, HasDerivWithinAt (fun s ↦
      overTilt (T.pl.psi0 1) (flatControl s) (T.pl.childC 0 (T.pl.ofSlow 0 s))) σv'
        (Iic sv) sv → σv' = ReducedSystem.dressedCoastSigma (T.pl.psi0 1) dR sv (T.pl.zOf 0 sv))
    (hCsv : (T.pl.zOf 0 sv).C = T.pl.psi0 1 / Real.tan (T.pl.psi0 1))
    (hΦsv1 : 1 ≤ (T.pl.zOf 0 sv).Φ)
    (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)))
    (hreads : ∀ u ∈ Icc 0 (T.pl.t 1), ∃ fa fb : ℝ, |fa - 1| ≤ 1e-3 ∧ |fb - 1| ≤ 1e-3 ∧ 0 < fb ∧
      R.ac u = fa * (T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 u)) ∧
      R.bc u = fb * (Real.cos (T.pl.ψ u) - T.pl.childC 0 u / T.pl.psi0 1 * Real.sin (T.pl.ψ u)) ∧
      R.growth u = T.pl.growth 1 u ∧ R.whatDc u = T.pl.whatD 1 u) :
    (∀ t ∈ Icc (T.pl.ofSlow 0 sv) (T.pl.t 1), R.bc t ≤ 0 ∧ |R.bc t| ≤ 0.36 ∧
      R.ac t ≤ 1.3 * T.pl.psi0 1 ^ 2) ∧
    R.bc (T.pl.t 1) = 0 := by
  have hslow : ∀ t, T.pl.slow 0 t = T.pl.varpiS 0 * (t - T.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T.pl.ofSlow 0 s = T.pl.manStart 1 + s / T.pl.varpiS 0 := fun s ↦ rfl
  have hof_slow : ∀ t, T.pl.ofSlow 0 (T.pl.slow 0 t) = t := by
    intro t; rw [hofSlow, hslow]; field_simp; ring
  have hslow_of : ∀ s, T.pl.slow 0 (T.pl.ofSlow 0 s) = s := by
    intro s; rw [hslow, hofSlow]; field_simp; ring
  have hD : 0 < c.D := c.pos
  have hDle : c.D ≤ 1.60 := by have h := c.le; rw [flatScheme.Dhi_eq] at h; exact h
  have hDlo : (0.2 : ℝ) ≤ c.D := by have h := c.lo; rw [flatScheme.u0_eq] at h; exact h
  obtain ⟨hsvpos, _, hcrx⟩ := hcr
  set tv := T.pl.ofSlow 0 sv with htvdef
  have ht1 : T.pl.t 1 = T.pl.ofSlow 0 (sv + c.D) := by rw [← hSD, hof_slow]
  have htv_ms : T.pl.manStart 1 < tv := by
    rw [htvdef, hofSlow]; linarith [div_pos hsvpos hϖpos]
  have htv_t1 : tv < T.pl.t 1 := by
    rw [ht1, htvdef, hofSlow, hofSlow]
    have : sv / T.pl.varpiS 0 < (sv + c.D) / T.pl.varpiS 0 :=
      div_lt_div_of_pos_right (by linarith) hϖpos
    linarith
  have hsl : ∀ t ∈ Icc tv (T.pl.t 1), T.pl.slow 0 t ∈ Icc sv (sv + c.D) ∧
      t = T.pl.ofSlow 0 (T.pl.slow 0 t) := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, (hof_slow t).symm⟩
    · have h := ht.1; rw [htvdef, hofSlow] at h
      have h2 : sv / T.pl.varpiS 0 ≤ t - T.pl.manStart 1 := by linarith
      rw [div_le_iff₀ hϖpos] at h2
      rw [hslow, mul_comm]; exact h2
    · rw [← hSD, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hϖpos.le
  have hfloor : ∀ s ∈ Icc sv (sv + c.D), T.pl.psi0 1 / Real.tan (T.pl.psi0 1) ≤
      T.pl.childC 0 (T.pl.ofSlow 0 s) ∧
      T.pl.childC 0 (T.pl.ofSlow 0 s) ≤ 7 := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hts : T.pl.ofSlow 0 s ∈ Icc 0 (T.pl.t 1) := by
      refine ⟨by rw [hofSlow]; linarith [hms.1, div_nonneg hs0 hϖpos.le], ?_⟩
      rw [ht1, hofSlow, hofSlow]
      have : s / T.pl.varpiS 0 ≤ (sv + c.D) / T.pl.varpiS 0 :=
        div_le_div_of_nonneg_right hs.2 hϖpos.le
      linarith
    have hmsle : T.pl.manStart 1 ≤ T.pl.ofSlow 0 s := by
      rw [hofSlow]; linarith [div_nonneg hs0 hϖpos.le]
    obtain ⟨hSDr, -, -, -, -⟩ := hdrive.1 _ hts
    obtain ⟨-, -, hfl, -, hcap, -⟩ := hSDr
    exact ⟨hfl hmsle ⟨sv, ⟨hsvpos.le, by rw [hslow_of]; exact hs.1⟩, hcrx⟩, hcap hmsle⟩
  obtain ⟨htan, hτ1, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψpos hψle
  have hCv0 : 0 < T.pl.psi0 1 / Real.tan (T.pl.psi0 1) := div_pos hψpos htan
  have hτ : T.pl.psi0 1 / Real.tan (T.pl.psi0 1) * (Real.tan (T.pl.psi0 1) / T.pl.psi0 1) =
      1 := by field_simp
  have htanle : Real.tan (T.pl.psi0 1) ≤ 1.0001 * T.pl.psi0 1 := (div_le_iff₀ hψpos).1 hτ2
  have hCvlo : 0.999 ≤ T.pl.psi0 1 / Real.tan (T.pl.psi0 1) := by
    rw [le_div_iff₀ htan]; linarith
  have hσv : σv = ReducedSystem.dressedCoastSigma (T.pl.psi0 1) dR sv (T.pl.zOf 0 sv) := hσpin σv hσ
  have hσv0 : 0 ≤ σv := by rw [hσv]; linarith [hσI.1]
  have hσv1 : σv ≤ 1.4112 := by rw [hσv]; exact hσI.2
  have hηsv : |dR.η sv (T.pl.zOf 0 sv).C| ≤ 0.0002 := by
    unfold ReducedSystem.Dressing.η; rw [hbox.lam sv, zero_mul, zero_add];
        exact (hbox.eta sv).trans hηR
  have hΦsv' : (T.pl.zOf 0 sv).Φ ≤ 1.4115 := by
    have h1 : ((T.pl.zOf 0 sv).Φ + dR.η sv (T.pl.zOf 0 sv).C) ≤
        ((T.pl.zOf 0 sv).Φ + dR.η sv (T.pl.zOf 0 sv).C) * (Real.tan (T.pl.psi0 1) / T.pl.psi0 1) :=
      le_mul_of_one_le_right (by linarith [(abs_le.1 hηsv).1]) hτ1
    have h2 : ((T.pl.zOf 0 sv).Φ + dR.η sv (T.pl.zOf 0 sv).C) *
        (Real.tan (T.pl.psi0 1) / T.pl.psi0 1) =
        ReducedSystem.dressedCoastSigma (T.pl.psi0 1) dR sv (T.pl.zOf 0 sv) := by
      unfold ReducedSystem.dressedCoastSigma; ring
    linarith [hσI.2, (abs_le.1 hηsv).1]
  have hzC : ∀ s, (T.pl.zOf 0 s).C = T.pl.childC 0 (T.pl.ofSlow 0 s) := fun s ↦ rfl
  have heps : ∀ s, |dR.ε₁ s| ≤ 0.0015 ∧ |dR.ε₂ s| ≤ 0.0015 ∧ |dR.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hbox.eps1 s).trans (by linarith), (hbox.eps2 s).trans (by linarith),
      (hbox.eps3 s).trans (by linarith)⟩
  have hΛ : ∀ s, |dR.Λ s| ≤ 0.00032 := fun s ↦ by rw [hbox.lam s]; norm_num
  have hηb : ∀ s, |dR.ηadd s| ≤ 0.002 := fun s ↦ (hbox.eta s).trans (by linarith)
  have hSsub : Icc sv (sv + c.D) ⊆ Icc 0 (T.pl.slow 0 (T.pl.t 1)) := by
    rw [hSD]; exact Icc_subset_Icc hsvpos.le le_rfl
  have hyc : ContinuousOn (T.pl.zOf 0) (Icc sv (sv + c.D)) := hsol.1.mono hSsub
  have hyd : ∀ s ∈ Ioo sv (sv + c.D), HasDerivAt (T.pl.zOf 0)
      (ReducedSystem.dressedRsField (T.pl.psi0 1) dR s
        (ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
          T.pl.childC 0 (T.pl.ofSlow 0 s')) s) (T.pl.zOf 0 s)) s := by
    intro s hs
    have h := hsol.2 s ⟨by linarith [hs.1], by rw [hSD]; exact hs.2⟩
    have hp : T.pl.ψ (T.pl.ofSlow 0 s) / T.pl.psi0 1 =
        ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
          T.pl.childC 0 (T.pl.ofSlow 0 s')) s := by
      rw [hψeq s ⟨by linarith [hs.1], hs.2.le⟩, mul_div_cancel_left₀ _ hψpos.ne']
    simp only [hp] at h
    exact h
  have hcapI := dressed_post_cap (T.pl.psi0 1) σv c.D sv (sv + c.D) hψpos (by linarith)
      ⟨hσv0, hσv1⟩ ⟨hD, hDle⟩
    hsvpos (by linarith) dR heps hΛ hηb (T.pl.zOf 0) hyc (fun s' ↦ T.pl.childC 0 (T.pl.ofSlow 0 s'))
    (fun s _ ↦ (hzC s).symm) hyd (fun s hs ↦ by rw [hzC]; exact (hfloor s hs).1)
    (fun s hs ↦ by rw [hzC, abs_le]; exact ⟨by linarith [(hfloor s hs).1], (hfloor s hs).2⟩)
  have hβ : ∀ s ∈ Icc sv (sv + c.D), 1 ≤
      ReducedSystem.flatBeta (T.pl.psi0 1) σv c.D (s - sv) (T.pl.childC 0 (T.pl.ofSlow 0 s)) ∧
      ReducedSystem.flatBeta (T.pl.psi0 1) σv c.D (s - sv) (T.pl.childC 0 (T.pl.ofSlow 0 s)) ≤
        1.35 := by
    intro s hs
    have hu0 : 0 ≤ s - sv := by linarith [hs.1]
    have huD : s - sv ≤ c.D := by linarith [hs.2]
    obtain ⟨hβ1, -, -⟩ := ReducedSystem.flat_parking_exists_beta_aux (σv := σv)
        (u := s - sv) hτ (by linarith) hσv0 hD hu0 huD
      (hfloor s hs).1
    obtain ⟨-, hCle⟩ := hcapI s hs
    rw [hCsv, hzC] at hCle
    exact ⟨hβ1, base_hab_ring_aux_betacap hτ hτ1 hτ2 hσv0 hσv1 hD hDle hu0 huD hΦsv' hCle⟩
  have hbt : ∀ t ∈ Icc tv (T.pl.t 1), R.bc t ≤ 0 ∧ |R.bc t| ≤ 0.36 ∧
      R.ac t ≤ 1.3 * T.pl.psi0 1 ^ 2 := by
    intro t ht
    obtain ⟨hsI, hteq⟩ := hsl t ht
    have ht0 : t ∈ Icc 0 (T.pl.t 1) := ⟨by linarith [ht.1, hms.1, htv_ms], ht.2⟩
    obtain ⟨fa, fb, hfa, hfb, hfbpos, ha, hb, -, -⟩ := hreads t ht0
    obtain ⟨_, hfa2⟩ := abs_le.1 hfa
    obtain ⟨_, hfb2⟩ := abs_le.1 hfb
    have hψt : T.pl.ψ t = T.pl.psi0 1 * ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv
        c.D sv (fun s' ↦
        T.pl.childC 0 (T.pl.ofSlow 0 s')) (T.pl.slow 0 t) := by
      have h := hψeq (T.pl.slow 0 t) ⟨by linarith [hsI.1], hsI.2⟩
      rw [← hteq] at h; exact h
    have hCt : T.pl.childC 0 (T.pl.ofSlow 0 (T.pl.slow 0 t)) = T.pl.childC 0 t := by rw [← hteq]
    have hCge : T.pl.psi0 1 / Real.tan (T.pl.psi0 1) ≤ T.pl.childC 0 t := by
      rw [← hCt]; exact (hfloor _ hsI).1
    have haux : R.ac t ≤ 1.3 * T.pl.psi0 1 ^ 2 := by
      rw [ha]
      have hC' : 0.999 ≤ T.pl.childC 0 t := hCvlo.trans hCge
      have hC2 : 0.998 ≤ T.pl.childC 0 t ^ 2 := by
        have := mul_le_mul hC' hC' (by norm_num) (by linarith); nlinarith
      have hq1 : T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 t) ≤
          T.pl.psi0 1 ^ 2 / T.pl.childC 0 t ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by unfold feedDen; linarith [sq_nonneg (T.pl.psi0 1)])
      have hq2 : T.pl.psi0 1 ^ 2 / T.pl.childC 0 t ^ 2 ≤ T.pl.psi0 1 ^ 2 / 0.998 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hC2
      have h0 : 0 ≤ T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 t) := by
        unfold feedDen; positivity
      have h3 : fa * (T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 t)) ≤
          1.001 * (T.pl.psi0 1 ^ 2 / 0.998) :=
        mul_le_mul (by linarith) (hq1.trans hq2) h0 (by norm_num)
      have h4 : 1.001 * (T.pl.psi0 1 ^ 2 / 0.998) ≤ 1.3 * T.pl.psi0 1 ^ 2 := by
        have hx : 0 ≤ T.pl.psi0 1 ^ 2 := sq_nonneg _
        rw [mul_div_assoc', div_le_iff₀ (by norm_num : (0 : ℝ) < 0.998)]; linarith
      linarith
    rcases eq_or_lt_of_le hsI.1 with hsv' | hsv'
    · have hctl : ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
          T.pl.childC 0 (T.pl.ofSlow 0 s')) (T.pl.slow 0 t) =
          flatControl sv := by
        rw [show T.pl.slow 0 t = sv from hsv'.symm]
        simp only [ReducedSystem.flatRealizedControl, ite_eq_left (le_refl sv)]
      have hteq' : t = tv := by rw [hteq, ← hsv']
      obtain ⟨hst0, hst1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux sv
      have hfc : flatControl sv = flatStep sv := rfl
      have hφlo : 0 ≤ T.pl.psi0 1 * flatControl sv := by rw [hfc]; exact mul_nonneg hψpos.le hst0
      have hφhi : T.pl.psi0 1 * flatControl sv < Real.pi / 2 := by
        have hm := mul_le_mul hψle hst1 hst0 (by norm_num : (0 : ℝ) ≤ 1 / 100)
        rw [hfc]; linarith [Real.pi_gt_three]
      have hcos : 0 < Real.cos (T.pl.psi0 1 * flatControl sv) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hφhi⟩
      have hC1 : T.pl.childC 0 t * Real.tan (T.pl.psi0 1 * flatControl sv) / T.pl.psi0 1 = 1 := by
        have hx := hcrx; unfold overTilt at hx; rw [hteq']; exact hx
      have hbeq : R.bc t = 0 := by
        rw [hb, hψt, hctl, Tower.base_hab_aux_bcross _ _ _ (ne_of_gt hcos) hC1, mul_zero]
      rw [hbeq]; exact ⟨le_rfl, by norm_num, haux⟩
    · have hctl : ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
          T.pl.childC 0 (T.pl.ofSlow 0 s')) (T.pl.slow 0 t) =
          ReducedSystem.flatOverTiltControl (T.pl.psi0 1) σv c.D (T.pl.slow 0 t - sv)
            (T.pl.childC 0 (T.pl.ofSlow 0 (T.pl.slow 0 t))) := by
        simp only [ReducedSystem.flatRealizedControl,
            ite_eq_right (not_le.2 hsv'), ite_eq_left hsI.2]
      have hCpos : 0 < T.pl.childC 0 t := lt_of_lt_of_le hCv0 hCge
      have hψt' : T.pl.ψ t = Real.arctan
          (T.pl.psi0 1 * ReducedSystem.flatBeta (T.pl.psi0 1) σv c.D (T.pl.slow 0 t - sv)
            (T.pl.childC 0 t) /
          T.pl.childC 0 t) := by
        rw [hψt, hctl, hCt]
        unfold ReducedSystem.flatOverTiltControl
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hψpos.ne']
      obtain ⟨hβ1, hβ2⟩ := hβ _ hsI
      rw [hCt] at hβ1 hβ2
      obtain ⟨hle0, habs⟩ := Tower.base_hab_aux_bform (T.pl.psi0 1) _ _ hψpos hCpos hβ1
      rw [hb, hψt']
      refine ⟨mul_nonpos_of_nonneg_of_nonpos hfbpos.le hle0, ?_, haux⟩
      rw [abs_mul, abs_of_pos hfbpos]
      calc fb * |Real.cos (Real.arctan
            (T.pl.psi0 1 * ReducedSystem.flatBeta (T.pl.psi0 1) σv c.D (T.pl.slow 0 t - sv)
              (T.pl.childC 0 t) / T.pl.childC 0 t)) -
            T.pl.childC 0 t / T.pl.psi0 1 *
              Real.sin (Real.arctan (T.pl.psi0 1 * ReducedSystem.flatBeta (T.pl.psi0 1) σv c.D
                (T.pl.slow 0 t - sv) (T.pl.childC 0 t) / T.pl.childC 0 t))|
          ≤ 1.001 * 0.35 := mul_le_mul (by linarith) (habs.trans (by linarith))
            (abs_nonneg _) (by linarith)
        _ ≤ 0.36 := by norm_num
  have hbt1 : R.bc (T.pl.t 1) = 0 := by
    have ht0 : T.pl.t 1 ∈ Icc 0 (T.pl.t 1) := ⟨by linarith [hms.1, hms.2], le_rfl⟩
    obtain ⟨fa, fb, -, -, -, -, hb, -, -⟩ := hreads (T.pl.t 1) ht0
    have hψt : T.pl.ψ (T.pl.t 1) =
        T.pl.psi0 1 * ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv
        (fun s' ↦ T.pl.childC 0 (T.pl.ofSlow 0 s')) (sv + c.D) := by
      rw [ht1]; exact hψeq (sv + c.D) ⟨by linarith, le_rfl⟩
    have hn : ¬ (sv + c.D ≤ sv) := by linarith
    have hctl : ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
        T.pl.childC 0 (T.pl.ofSlow 0 s')) (sv + c.D) =
        ReducedSystem.flatOverTiltControl (T.pl.psi0 1) σv c.D c.D (T.pl.childC 0 (T.pl.t 1)) := by
      simp only [ReducedSystem.flatRealizedControl, ite_eq_right hn,
          ite_eq_left (le_refl (sv + c.D)),
          add_sub_cancel_left, ← ht1]
    have hβD : ReducedSystem.flatBeta (T.pl.psi0 1) σv c.D c.D (T.pl.childC 0 (T.pl.t 1)) = 1 := by
      unfold ReducedSystem.flatBeta ReducedSystem.flatHump
      have h1 : flatStep (c.D / ReducedSystem.u0) = 1 :=
        ReducedSystem.flatStep_of_one_le _ ((one_le_div (by unfold ReducedSystem.u0; norm_num)).mpr
          (by unfold ReducedSystem.u0; linarith))
      have h2 : flatStep ((c.D - c.D + ReducedSystem.u0) / ReducedSystem.u0) = 1 :=
        ReducedSystem.flatStep_of_one_le _
          (by rw [sub_self, zero_add, div_self (by unfold ReducedSystem.u0; norm_num)])
      rw [h1, h2]; ring
    have hCpos : 0 < T.pl.childC 0 (T.pl.t 1) := by
      have h := (hfloor (sv + c.D) ⟨by linarith, le_rfl⟩).1
      rw [← ht1] at h
      exact lt_of_lt_of_le hCv0 h
    rw [hb, hψt, hctl]
    unfold ReducedSystem.flatOverTiltControl
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hψpos.ne', hβD]
    have h :=
      (Tower.base_hab_aux_bform (T.pl.psi0 1) 1 (T.pl.childC 0 (T.pl.t 1)) hψpos hCpos le_rfl).2
    rw [sub_self] at h
    rw [abs_eq_zero.mp (le_antisymm h (abs_nonneg _)), mul_zero]
  exact ⟨hbt, hbt1⟩

end EulerBlowup.Ring.Tower
