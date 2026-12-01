/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.RunFacts.History
import EulerBlowup.Evolution.HistoryDict
import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import EulerBlowup.StageStep.NextStage.StateNext.Child

public import EulerBlowup.Tower.BaseRun.StepFacts.Kinematics

/-!
# Step constants of the base stage

For runs that agree with a base prefix and stay near the node, `base_stepFacts_frame_ring` and
`base_stepFacts_ring` give uniform step constants for which the step facts of the local step hold.
The site and node gradients of the base frame stay inside the clamp cell along the history
(`base_stepFacts_ring_s_cyl_0_aux_S4J`), and the run reads bounded levels, slopes and shears
(`base_stepFacts_frame_ring_s_pot_3_aux_S1a`). We also define the denominator floors `baseStepCden`
and `baseStepFrameCden`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- `‖e₂(ψ)‖ ≤ 1`. -/
private theorem base_stepFacts_ring_s_cyl_0_aux_frameE2_norm (ψ : ℝ) : ‖frameE2 ψ‖ ≤ 1 := by
  have h5 := (WindowKit.child_sweep_band_aux_frame (frameE2 ψ)).2.2.2.2
  have h2 : ‖frameE2 ψ‖ ^ 2 = 1 := by
    rw [h5]; simp [frameE2, e, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (frameE2 ψ)]

/-- The gradient of the base layer velocity of a frame is at most `B |Ω₀|`. -/
private theorem base_stepFacts_ring_s_cyl_0_aux_v0grad_at {g : RingGeom} {F : Evolution.Frame g}
    (Pr : Profiles)
    (Z : ℝ → Evolution.E F) (B : ℝ)
    (hB : ∀ (Ω c : ℝ) (e xc y : R2), ‖e‖ ≤ 1 →
      ‖fderiv ℝ (vOfPsi g (F.rbase.Psi0 F.base Pr.f Ω (fun y ↦ inner ℝ e (y - xc) + c))) y‖ ≤
        B * |Ω|)
    (s : ℝ) (x : R2) :
    ‖fderiv ℝ ((Evolution.baseLF F Pr Z).v s) x‖ ≤ B * |Evolution.Om0Of F Z s| := by
  have e1 : (Evolution.baseLF F Pr Z).v s = fun x ↦ vOfPsi g
      (F.rbase.Psi0 F.base Pr.f (Evolution.Om0Of F Z s) (fun y ↦
        inner ℝ (frameE2 (Evolution.ψOf F Z s)) (y - Evolution.xcOf F Z s) + Evolution.cOf F Z s))
      (Evolution.nodeOf F Z ⟨0, by omega⟩ s + x) := rfl
  rw [e1, fderiv_comp_add_left]
  exact hB _ _ _ _ _ (base_stepFacts_ring_s_cyl_0_aux_frameE2_norm _)

/-- Clamp cell of the base step: the site and node gradients of the base frame along the history
stay below `RJ - ρ'`. -/
private theorem base_stepFacts_ring_s_cyl_0_aux_S4J {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T₀ : TowerData g b.kapC Pr) (ht0 : 0 ≤ T₀.pl.t 0) :
    ∃ RJ ρ' : ℝ, 0 < ρ' ∧ 0 ≤ RJ - ρ' ∧
      ∀ (T' : TowerData g b.kapC Pr) (t₁ Te : ℝ), Tower.BaseDrive T₀.pl T'.pl t₁ →
      T'.pl.base = T₀.pl.base →
        ∀ s ∈ Icc (T₀.pl.t 0) t₁, ∀ i : Fin (0 + 1),
          ‖Evolution.siteGrads (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
            (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
              (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) (Evolution.rateHist T') s i‖ ≤
                RJ - ρ' ∧
          ‖Evolution.nodeGrads (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
            (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
              (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) (Evolution.rateHist T') s i‖ ≤
                RJ - ρ' := by
  obtain ⟨B, hB0, hB⟩ := base_stepFacts_ring_s_asm_1_aux_v0grad b Pr T₀.pl.base
  obtain ⟨Ω, hΩ⟩ : ∃ x : ℝ, x = 33 / 10 * Real.sqrt (b.kapC * T₀.pl.base.A0) := ⟨_, rfl⟩
  have hΩ0 : 0 ≤ Ω := by rw [hΩ]; positivity
  refine ⟨B * Ω + 1, 1, one_pos, by nlinarith [mul_nonneg hB0 hΩ0], ?_⟩
  intro T' t₁ Te hdrive hbase s hs i
  have hs0 : s ∈ Icc 0 t₁ := ⟨ht0.trans hs.1, hs.2⟩
  have hOm : |T'.pl.Om0 s| ≤ Ω := by
    rw [hΩ, ← hbase]; exact (hdrive.1 s hs0).2.2.2.1
  have hF0 := Evolution.tower_layers_reg_aux_fieldOf_zero
      (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
      (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
    (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) (Evolution.rateHist T')
  have hpt : ∀ x : R2, ‖fderiv ℝ
      ((Evolution.fieldOf (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
        (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
      (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) (Evolution.rateHist T') 0).v s) x‖ ≤
        B * Ω + 1 - 1 := by
    intro x
    rw [hF0]
    have h := base_stepFacts_ring_s_cyl_0_aux_v0grad_at
        (F := Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) Pr
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) B hB s x
    have hOm' : |Evolution.Om0Of (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) s| ≤ Ω := hOm
    calc _ ≤ B * |Evolution.Om0Of (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
          (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) s| := h
      _ ≤ B * Ω := mul_le_mul_of_nonneg_left hOm' hB0
      _ = B * Ω + 1 - 1 := by ring
  obtain ⟨iv, hiv⟩ := i
  have hi0 : iv = 0 := by omega
  subst hi0
  refine ⟨?_, ?_⟩
  · unfold Evolution.siteGrads
    exact hpt _
  · unfold Evolution.nodeGrads
    rw [Fin.sum_univ_one]
    exact hpt _

/-- Half-size region bounds for the history of a base run. -/
private theorem base_stepFacts_frame_ring_s_pot_4_aux_half {g : RingGeom} {Pr : Profiles}
    {b : RingBaseParams g} (T₀ T' : TowerData g b.kapC Pr)
    (Te t₁ R c : ℝ) (r₀ : Fin (0 + 1) → ℝ) (ht0 : T₀.pl.tIn 1 = 0) (ht00 : T₀.pl.tIn 0 = 0)
    (hP : (T'.pl.P 1).M = (T₀.pl.P 1).M)
    (ht1' : T'.pl.tIn 1 = 0)
    (hsc : ∀ s ∈ Icc 0 t₁, |T'.pl.ψ s| ≤ R / 2 ∧ |T'.pl.Om0 s| ≤ R / 2 ∧ |T'.basePhaseOff s| ≤
      R / 2 ∧ ‖T'.xc s‖ ≤ g.R₀ / 4 ∧
      ‖T'.node 0 s‖ ≤ g.R₀ / 4 ∧ ‖T'.node 1 s‖ ≤ g.R₀ / 4)
    (Rw : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 t₁)) (hRw : T'.IsKinOnRing 1 t₁ Rw)
    (hkin : ∀ t ∈ Icc 0 t₁, ‖Rw.Xt t‖ ≤ R / 2 ∧
      (IsUnit (Rw.Phi t 0) ∧ ‖Rw.Phi t 0‖ ≤
        Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ 0 / 2 ∧
        ‖Ring.inverse (Rw.Phi t 0)‖ ≤
          Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ 0 / 2) ∧
      (IsUnit (Rw.Rtil t 0) ∧ ‖Rw.Rtil t 0‖ ≤ R / 2 ∧ ‖Ring.inverse (Rw.Rtil t 0)‖ ≤ R / 2) ∧
      (∀ x ∈ ball (0 : R2) (r₀ 0), 2 * c ≤ gradSq (Rw.X t) x) ∧
      2 * c ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖) :
    ∀ s ∈ Icc 0 t₁, let z₀ := Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s
      |z₀.1| ≤ R / 2 ∧ |z₀.2.1| ≤ R / 2 ∧ |z₀.2.2.1| ≤ R / 2 ∧ ‖z₀.2.2.2.1‖ ≤ g.R₀ / 4 ∧
        (∀ j : Fin (0 + 2), ‖z₀.2.2.2.2.1 j‖ ≤ g.R₀ / 4) ∧
        ∀ i : Fin (0 + 1),
          ‖(z₀.2.2.2.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z₀.2.2.2.2.2 i).2.1 ∧
          ‖(z₀.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ i / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.1‖ ≤
            Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ i / 2 ∧
          IsUnit (z₀.2.2.2.2.2 i).2.2 ∧ ‖(z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          (∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Analysis.Poly.eval (z₀.2.2.2.2.2 i).1) x) ∧
          2 * c ≤ ‖Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1‖ := by
  intro s hs
  obtain ⟨hψ, hΩ, hc0, hxc, hn0, hn1⟩ := hsc s hs
  have hs' : s ∈ Icc (T'.pl.tIn 1) t₁ := by rw [ht1']; exact hs
  have h0' : (0 : ℝ) ∈ Icc (T'.pl.tIn 1) t₁ := by rw [ht1']; exact ⟨le_rfl, hs.1.trans hs.2⟩
  have hmax1 : max s (T₀.pl.tIn 1) = s := by rw [ht0]; exact max_eq_left hs.1
  have hmax0 : max s (T₀.pl.tIn 0) = s := by rw [ht00]; exact max_eq_left hs.1
  refine ⟨hψ, hΩ, hc0, hxc, fun j ↦ ?_, fun i ↦ ?_⟩
  · change ‖T'.node j.val (max s (T₀.pl.tIn j.val))‖ ≤ g.R₀ / 4
    obtain ⟨j, hj⟩ := j
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · rw [show ((⟨0, hj⟩ : Fin (0 + 2)).val) = 0 from rfl, hmax0]; exact hn0
    · rw [show ((⟨1, hj⟩ : Fin (0 + 2)).val) = 1 from rfl, hmax1]; exact hn1
  obtain ⟨i, hi⟩ := i
  have hi0 : i = 0 := by omega
  subst hi0
  obtain ⟨hXt, ⟨hPu, hPb, hPi⟩, ⟨hRu, hRb, hRi⟩, hgs, hlv⟩ := hkin s hs
  have hXe : T'.pl.X 1 s = Analysis.Poly.eval (Rw.Xt s) := funext fun x ↦ (hRw.X_eq s hs' x).symm
  have hPhie : T'.pl.Phi 1 s 0 = Rw.Phi s 0 := (hRw.Phi_eq 0 h0' s hs').symm
  have hRte : T'.pl.Rhat 1 s 0 = Rw.Rtil s 0 := (hRw.Rtil_eq 0 h0' s hs').symm
  have hjet : ∀ (M : ℕ) (_ : (T'.pl.P 1).M = M),
      ‖Analysis.jet M (T'.pl.X 1 s)‖ ≤ R / 2 ∧
      (∀ x ∈ ball (0 : R2) (r₀ ⟨0, hi⟩), 2 * c ≤
        gradSq (Analysis.Poly.eval (Analysis.jet M (T'.pl.X 1 s))) x) ∧
      2 * c ≤ ‖Analysis.Poly.linVec (Analysis.jet M (T'.pl.X 1 s))‖ := by
    intro M hMM
    subst hMM
    rw [hXe, Analysis.D3_1_jet_eval]
    exact ⟨hXt, hgs, hlv⟩
  have hM : (T'.pl.P 1).M = ((if (0 : ℕ) + 1 ≤ 0 then T₀.pl.P (0 + 1) else T₀.pl.P 1)).M := by cas
  obtain ⟨j1, j2, j3⟩ := hjet _ hM
  change ‖Analysis.jet ((if (0 : ℕ) + 1 ≤ 0 then T₀.pl.P (0 + 1) else T₀.pl.P 1)).M
      (T'.pl.X (0 + 1) (max s (T₀.pl.tIn (0 + 1))))‖ ≤ R / 2 ∧
    IsUnit (T'.pl.Phi (0 + 1) (max s (T₀.pl.tIn (0 + 1))) (T₀.pl.tIn (0 + 1))) ∧
    ‖T'.pl.Phi (0 + 1) (max s (T₀.pl.tIn (0 + 1))) (T₀.pl.tIn (0 + 1))‖ ≤
      Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ ⟨0, hi⟩ / 2 ∧
    ‖Ring.inverse (T'.pl.Phi (0 + 1) (max s (T₀.pl.tIn (0 + 1))) (T₀.pl.tIn (0 + 1)))‖ ≤
      Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ ⟨0, hi⟩ / 2 ∧
    IsUnit (T'.pl.Rhat (0 + 1) (max s (T₀.pl.tIn (0 + 1))) (T₀.pl.tIn (0 + 1))) ∧
    ‖T'.pl.Rhat (0 + 1) (max s (T₀.pl.tIn (0 + 1))) (T₀.pl.tIn (0 + 1))‖ ≤ R / 2 ∧
    ‖Ring.inverse (T'.pl.Rhat (0 + 1) (max s (T₀.pl.tIn (0 + 1))) (T₀.pl.tIn (0 + 1)))‖ ≤ R / 2 ∧
    (∀ x ∈ ball (0 : R2) (r₀ ⟨0, hi⟩),
      2 * c ≤
        gradSq
        (Analysis.Poly.eval (Analysis.jet
          ((if (0 : ℕ) + 1 ≤ 0 then T₀.pl.P (0 + 1) else T₀.pl.P 1)).M
        (T'.pl.X (0 + 1) (max s (T₀.pl.tIn (0 + 1)))))) x) ∧
    2 * c ≤ ‖Analysis.Poly.linVec
      (Analysis.jet ((if (0 : ℕ) + 1 ≤ 0 then T₀.pl.P (0 + 1) else T₀.pl.P 1)).M
        (T'.pl.X (0 + 1) (max s (T₀.pl.tIn (0 + 1)))))‖
  simp only [show (0 : ℕ) + 1 = 1 from rfl, ht0, max_eq_left hs.1, hPhie, hRte]
  exact ⟨j1, hPu, hPb, hPi, hRu, hRb, hRi, j2, j3⟩

/-- Read bounds along the base run: positive level, `|ψ'| ≤ 1`, `|ψ| ≤ 1/4 + 2ψ₁`, `|Ω₀| ≤ 3.3 σ₀`
and `t₁ ≤ manStart + 4/ϖ`. -/
private theorem base_stepFacts_frame_ring_s_pot_3_aux_S1a {g : RingGeom}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ : TowerData g b.kapC Pr) (hB₀ : T₀.BaseOKRing Cg b) (hL : 2 ≤ T₀.pl.base.firstFreeLength)
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1) :
    ∃ (ψ1 ϖ σ₀ Dlo Dhi : ℝ), 0 < ψ1 ∧ ψ1 ≤ 1 / 100 ∧ 0 < ϖ ∧ 0 < σ₀ ∧ 0 < Dlo ∧
    ReducedSystem.u0 ≤ Dlo ∧ Dlo ≤ Dhi ∧
      ψ1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
      ψ1 = (T₀.pl.P 1).steer * (b.kapC * T₀.pl.base.A0) ^ (-(1 / 3 : ℝ)) ∧
      σ₀ = Real.sqrt (b.kapC * T₀.pl.base.A0) ∧ ϖ = ψ1 * σ₀ ∧
      T₀.pl.psi0 1 = ψ1 ∧ T₀.pl.varpiS 0 = ϖ ∧ 0 < (T₀.pl.P 1).steer ∧ T₀.pl.t 0 = 0 ∧
      0 < T₀.pl.manStart 1 ∧
      T₀.pl.manStart 1 = T₀.pl.base.firstFreeLength / σ₀ ∧
    ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g b.kapC Pr) (t₁ Λn : ℝ),
      T₀.pl.manStart 1 ≤ t₁ →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80) Λn
        (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
      (T'.pl.P 1).steer = (T₀.pl.P 1).steer ∧ T'.pl.psi0 1 = ψ1 ∧ T'.pl.varpiS 0 = ϖ ∧
      T'.pl.manStart 1 = T₀.pl.manStart 1 ∧ T'.pl.tIn 1 = 0 ∧
      Dlo ≤ c.D ∧ c.D ≤ Dhi ∧
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) ∧
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → ∀ s ∈ Icc (T'.pl.ofSlow 0 sv) t₁, 3 / 4 ≤
        T'.pl.childC 0 s ∧
        T'.pl.childC 0 s ≤ 7) ∧
      (∀ s ∈ Icc 0 t₁, |T'.pl.childC 0 s| ≤ 7) ∧
      (∀ s ∈ Icc 0 t₁, s ≤ T₀.pl.manStart 1 → T'.pl.childC 0 s = 0 ∧
        inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) = 1) ∧
      (∀ s ∈ Icc 0 t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 s‖ ∧ ‖T'.pl.xiN 1 s‖ ≤ 8 / ψ1 ∧
        ‖T'.pl.xiN 0 s‖ = 1 ∧
        0 < inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s)) ∧
      (∀ s ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ s ∧ |deriv T'.pl.ψ s| ≤ 1 ∧
        |T'.pl.ψ s| ≤ 1 / 4 + 2 * ψ1 ∧
        |T'.pl.Om0 s| ≤ 33 / 10 * σ₀) ∧
      t₁ ≤ T₀.pl.manStart 1 + 4 / ϖ := by
  have hκA : b.kapC * T₀.pl.base.A0 = 1e5 := hB₀.normalisation
  obtain ⟨ψ1, hψ1⟩ : ∃ x : ℝ, x = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨σ₀, hσ₀⟩ : ∃ x : ℝ, x = Real.sqrt (b.kapC * T₀.pl.base.A0) := ⟨_, rfl⟩
  have hψ1pos : 0 < ψ1 := by rw [hψ1]; positivity
  have hψ1le : ψ1 ≤ 1 / 100 := by rw [hψ1]; exact base_drive_aux_psi0_small
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀, hκA]; positivity
  have hψ1' : ψ1 = (T₀.pl.P 1).steer * (b.kapC * T₀.pl.base.A0) ^ (-(1 / 3 : ℝ)) := by
    rw [hψ1, hB₀.steer1, hκA]
  have hψT : T₀.pl.psi0 1 = ψ1 := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB₀.units1, hψ1']
  have hA00 : T₀.pl.Agrad 0 (T₀.pl.manStart 1) = T₀.pl.base.A0 :=
    chain_drive_man_budget_aux_Agrad0 _ _
  have hϖT : T₀.pl.varpiS 0 = ψ1 * σ₀ := by
    unfold Tower.TowerData.varpiS; rw [hψT, hA00, hσ₀]
  have hmsT : T₀.pl.manStart 1 = T₀.pl.base.firstFreeLength / σ₀ := by rw [hB₀.manStart1, hσ₀]
  have hms_pos : 0 < T₀.pl.manStart 1 := by rw [hmsT]; exact div_pos (by linarith) hσ₀pos
  refine ⟨ψ1, ψ1 * σ₀, σ₀, Tower.flatScheme.u0, Tower.flatScheme.Dhi, hψ1pos, hψ1le,
      mul_pos hψ1pos hσ₀pos, hσ₀pos, ?_, ?_, ?_,
    hψ1, hψ1', hσ₀, rfl, hψT, hϖT, by rw [hB₀.steer1]; positivity, hB₀.t_zero, hms_pos, hmsT, ?_⟩
  · show (0 : ℝ) < Tower.flatScheme.u0; rw [show Tower.flatScheme.u0 = (0.2 : ℝ) from rfl]; norm_num
  · show ReducedSystem.u0 ≤
        Tower.flatScheme.u0; unfold ReducedSystem.u0;
          rw [show Tower.flatScheme.u0 = (0.2 : ℝ) from rfl]; norm_num
  · rw [show Tower.flatScheme.u0 = (0.2 : ℝ) from rfl,
        show Tower.flatScheme.Dhi = (1.60 : ℝ) from rfl]; norm_num
  intro c T' t₁ Λn _ hrun hB' hag hdrive
  have hAg := hrun.1
  have hbase' : T'.pl.base = T₀.pl.base := hAg.pl.base
  have hκA' : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hψ' : T'.pl.psi0 1 = ψ1 := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB'.units1, hB'.steer1, hκA', hψ1]
  have hA00' : T'.pl.Agrad 0 (T'.pl.manStart 1) = T'.pl.base.A0 :=
    chain_drive_man_budget_aux_Agrad0 _ _
  have hϖ' : T'.pl.varpiS 0 = ψ1 * σ₀ := by
    unfold Tower.TowerData.varpiS; rw [hψ', hA00', hbase', hσ₀]
  have hms' : T'.pl.manStart 1 = T₀.pl.manStart 1 := by rw [hB'.manStart1, hbase', hmsT, hσ₀]
  have htIn' : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have hP : (T'.pl.P 1).steer = (T₀.pl.P 1).steer := by rw [hB'.steer1, hB₀.steer1]
  have ht₀ : T₀.pl.t 0 = 0 := hB₀.t_zero
  have hϖrun : 0 < T'.pl.varpiS 0 := by rw [hϖ']; exact mul_pos hψ1pos hσ₀pos
  have hψrun : 0 < T'.pl.psi0 1 := by rw [hψ']; exact hψ1pos
  have hψrun' : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact hψ1le
  have hSD : ∀ s ∈ Icc 0 t₁, Tower.StageDrive T₀.pl T'.pl 0 s := fun s hs ↦ (hdrive.1 s hs).1
  have hψabs : ∀ s ∈ Icc 0 t₁, |T'.pl.ψ s| ≤ 1 / 4 + 2 * ψ1 := fun s hs ↦ by
    have h := (hdrive.1 s hs).2.1
    have hψS : T'.pl.psi0Sched 1 = ψ1 := by
      unfold Tower.TowerData.psi0Sched Tower.TowerData.steerSched Tower.Schedule.steerR
          Tower.TowerData.frakA
          Tower.TowerData.Aflat
      rw [ite_eq_left (by norm_num), chain_drive_man_budget_aux_Agrad0, hκA', hψ1]
    rwa [hψS] at h
  have hψdiff : ∀ s ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ s ∧ |deriv T'.pl.ψ s| ≤ 1 :=
    fun s hs ↦ (hdrive.1 s hs).2.2.1
  have hΩabs : ∀ s ∈ Icc 0 t₁, |T'.pl.Om0 s| ≤ 33 / 10 * σ₀ := fun s hs ↦ by
    have h := (hdrive.1 s hs).2.2.2.1; rwa [hbase', ← hσ₀] at h
  have hstretch : ∀ s ∈ Icc 0 t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 s‖ ∧
      ‖T'.pl.xiN 1 s‖ ≤ 8 / ψ1 := fun s hs ↦ by
    have h := (hdrive.1 s hs).2.2.2.2; rwa [hψ'] at h
  have hxiN0 : ∀ s, ‖T'.pl.xiN 0 s‖ = 1 := fun s ↦ by
    unfold Tower.TowerData.xiN
    rw [ite_eq_left rfl]
    exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hlev : ∀ s ∈ Icc 0 t₁, 0 < inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) := fun s hs ↦
    (hSD s hs).2.2.2.1
  have hX0 : Tower.TowerData.entryXOf 1 = 0 := by unfold Tower.TowerData.entryXOf; simp
  have hClow : ∀ s ∈ Icc 0 t₁, -1 ≤ T'.pl.childC 0 s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := (hSD s hs).2.2.2.2.2.2.1 s ⟨by rw [ht₀]; exact hs.1, le_rfl⟩
    rcases lt_or_ge s (T'.pl.manStart 1) with hlt | hge
    · have h := h1 hlt
      rw [hX0] at h
      linarith
    · exact h2 hge
  have hCcap : ∀ s ∈ Icc 0 t₁, T₀.pl.manStart 1 ≤ s → T'.pl.childC 0 s ≤ 7 := fun s hs hm ↦
    (hSD s hs).2.2.2.2.1 (by rw [hms']; exact hm)
  have hfree : ∀ s ∈ Icc 0 t₁, s ≤ T₀.pl.manStart 1 →
      T'.pl.childC 0 s = 0 ∧ inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) = 1 := by
    intro s hs hsm
    have hsI : s ∈ Icc 0 (T₀.pl.manStart 1) := ⟨hs.1, hsm⟩
    obtain ⟨_, hC0, hL1⟩ := hfw₀ s hsI
    have hψeq : T'.pl.ψ s = T₀.pl.ψ s := (hag.1.1 s hsm).symm
    have hXeq : T'.pl.X 1 s = T₀.pl.X 1 s := by
      funext x
      have htI0 : T₀.pl.tIn 1 = 0 := ht₀
      exact ((hag.1.2.2.1 1 le_rfl le_rfl s ⟨by rw [htI0]; exact hs.1, hsm⟩).1 x).symm
    have hxi1 : T'.pl.xiN 1 s = T₀.pl.xiN 1 s := by
      unfold Tower.TowerData.xiN; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hXeq]
    have hxi0 : T'.pl.xiN 0 s = T₀.pl.xiN 0 s := by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hψeq]
    refine ⟨?_, by rw [hxi1, hxi0]; exact hL1⟩
    have h := hC0
    unfold Tower.TowerData.childC at h ⊢
    rw [hxi1, hxi0, hψ', ← hψT]; exact h
  have hCabs : ∀ s ∈ Icc 0 t₁, |T'.pl.childC 0 s| ≤ 7 := fun s hs ↦
    abs_le.2 ⟨by linarith [hClow s hs], by grind⟩
  have hslow_eq : ∀ u, T'.pl.slow 0 u = T'.pl.varpiS 0 * (u - T'.pl.manStart (0 + 1)) := fun u ↦ by
    rfl
  have hso : ∀ s, T'.pl.slow 0 (T'.pl.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow_eq]; unfold Tower.TowerData.ofSlow; field_simp; ring
  have hofs_ge : ∀ s, 0 ≤ s → T₀.pl.manStart 1 ≤ T'.pl.ofSlow 0 s := fun s hs ↦ by
    rw [← hms']; unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right
        (div_nonneg hs hϖrun.le)
  have hslow_mono : ∀ a b', a ≤ b' → T'.pl.slow 0 a ≤ T'.pl.slow 0 b' := fun a b' hab ↦ by
    rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖrun.le
  have hCpost : ∀ sv, Evolution.Crossed T' 0 sv → ∀ u ∈ Icc (T'.pl.ofSlow 0 sv) t₁,
      3 / 4 ≤ T'.pl.childC 0 u ∧ T'.pl.childC 0 u ≤ 7 := by
    intro sv hsv u hu
    have hofs := hofs_ge sv hsv.1.le
    have hu' : u ∈ Icc 0 t₁ := ⟨hms_pos.le.trans (hofs.trans hu.1), hu.2⟩
    have hmu : T'.pl.manStart 1 ≤ u := by rw [hms']; exact hofs.trans hu.1
    refine ⟨?_, hCcap u hu' (hofs.trans hu.1)⟩
    have hsl : sv ≤ T'.pl.slow 0 u := by have := hslow_mono _ _ hu.1; rwa [hso] at this
    have hfl := (hSD u hu').2.2.1 hmu ⟨sv, ⟨hsv.1.le, hsl⟩, hsv.2.2⟩
    exact (Tower.stepFacts_suppliers_aux_tan _ hψrun hψrun').trans hfl
  have hsvC : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv :=
    Tower.base_stepFacts_aux_svCoast T₀.pl T'.pl t₁ ht₀ hSD (by rw [hms']; exact hms_pos)
      hϖrun hψrun hψrun'
  have hTm : t₁ ≤ T₀.pl.manStart 1 + 4 / (ψ1 * σ₀) := by have h := hdrive.2; rwa [hms', hϖ'] at h
  exact ⟨hP, hψ', hϖ', hms', htIn', c.lo, c.le, hsvC, hCpost, hCabs, hfree,
    fun s hs ↦ ⟨(hstretch s hs).1, (hstretch s hs).2, hxiN0 s, hlev s hs⟩,
    fun s hs ↦ ⟨(hψdiff s hs).1, (hψdiff s hs).2, hψabs s hs, hΩabs s hs⟩, hTm⟩

/-- The frame background of layer 1 has the flat amplitude of the node background of layer 1. -/
private theorem base_stepFacts_frame_ring_s_pot_7_aux_S3Aflat {g : RingGeom}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ Te : ℝ)
    {Λn : ℝ} (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      Λn (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) :
    (Evolution.bg (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
      (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) (Evolution.rateHist T')
          1).toBackground.Aflat =
          (T'.nbg 1 t₁).Aflat := by
  obtain ⟨hA, -, -, hkt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNK, -⟩ := hrun
  set F := Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te with hF
  set Z : ℝ → Evolution.E F := Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te with hZ
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ht00 : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  have ht10 : T₀.pl.tIn 1 = 0 := by change T₀.pl.t (1 - 1) = 0; exact ht00
  have ht0z : T₀.pl.tIn 0 = 0 := by change T₀.pl.t (0 - 1) = 0; exact ht00
  have ht1' : T'.pl.tIn 1 = 0 := by
    change T'.pl.t (1 - 1) = 0; rw [show (1 : ℕ) - 1 = 0 from rfl, ht0', ht00]
  rw [ht00] at hkt
  obtain ⟨-, hTh, -, -, -, -, _, -, -⟩ :=
    Evolution.history_fields_succ_aux F K Pr (Evolution.recipeOps g Pr b.kapC χ₀ hχ) Z
      (Evolution.rateHist T') 0
      (by change 0 < 0 + 1; omega)
  have htb :
      (Evolution.bg F K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ) Z
        (Evolution.rateHist T') 1).toBackground.tIn =
      0 := by
    cas
  have htn : (T'.nbg 1 t₁).toBackground.tIn = 0 := ht1'
  have hxc0 : T'.xc 0 = 0 := hB'.xc_zero
  have hn1 : T'.node 1 0 = 0 := by
    have h := hNK.insert 1 le_rfl le_rfl (by rw [ht1']; exact hkt); rw [ht1', hxc0] at h; exact h
  have hN1 : Evolution.nodeN F Z 1 0 = 0 := by
    unfold Evolution.nodeN; rw [dite_eq_left (by change 1 < 0 + 2; omega)]
    change T'.node 1 (max 0 (T₀.pl.tIn 1)) = 0; rw [ht10, max_self]; exact hn1
  have hN0 : Evolution.nodeN F Z 0 0 = T'.node 0 0 := by
    unfold Evolution.nodeN; rw [dite_eq_left (by change 0 < 0 + 2; omega)]
    change T'.node 0 (max 0 (T₀.pl.tIn 0)) = T'.node 0 0; rw [ht0z, max_self]
  have hbase0 :=
    (Evolution.baseLF_eq_base F K Pr (Evolution.recipeOps g Pr b.kapC χ₀ hχ) T' b Cg hB' Z
      (Evolution.rateHist T')
        hA.pl.base.symm rfl
    0 le_rfl rfl rfl rfl rfl
      (by change T'.node 0 (max 0 (T₀.pl.tIn 0)) = T'.node 0 0; rw [ht0z, max_self])).1
  have hslice :
      (Evolution.bg F K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
        Z (Evolution.rateHist T') 1).toBackground.Th 0 =
      (T'.nbg 1 t₁).toBackground.Th 0 := by
    funext x
    change (Evolution.bg F K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ) Z
        (Evolution.rateHist T') 1).Th 0 x =
      T'.GamFlat 1 (min 0 t₁) (T'.nodeRel 1 (max (min 0 t₁) (T'.pl.tIn 1)) + x)
    rw [hTh 0 x, Finset.sum_range_one, hbase0, hN1, hN0, min_eq_left hkt, ht1', max_self]
    unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS Tower.TowerData.nodeRel
    rw [Finset.sum_range_one, hn1, hxc0, hB'.GamBar_eq]
    change F.rbase.GamBar (0 + x) + T'.pl.θL 0 0 (0 + x - T'.node 0 0 + (T'.node 0 0 - 0)) =
      b.GamBar (0 + (0 - 0 + x)) + T'.pl.θL 0 0 (0 - 0 + x)
    have hrb : F.rbase = b := rfl
    rw [hrb]
    congr 1
    · congr 1; abel
    · congr 1; abel
  unfold Layer.Background.Aflat Layer.Background.G
  rw [htb, htn, hslice]

/-- The history of a partial base run is continuous. -/
private theorem base_stepFacts_frame_ring_s_pot_7_aux_S3cont {g : RingGeom}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ Te : ℝ)
    (hβ₀ : (T₀.pl.P 1).β = 1 / 80)
    {Λn : ℝ} (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      Λn (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) :
    ContinuousOn (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) (Icc 0 t₁) := by
  obtain ⟨hA, hβ', -, hkt, -, -, -, -, -, -, -, -, hcd, -, hkin, -, -, hreal, hNK, -⟩ := hrun
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ht00 : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  have ht10 : T₀.pl.tIn 1 = 0 := by change T₀.pl.t (1 - 1) = 0; exact ht00
  have ht0z : T₀.pl.tIn 0 = 0 := by change T₀.pl.t (0 - 1) = 0; exact ht00
  have ht1' : T'.pl.tIn 1 = 0 := by
    change T'.pl.t (1 - 1) = 0; rw [show (1 : ℕ) - 1 = 0 from rfl, ht0', ht00]
  have ht0'' : T'.pl.tIn 0 = 0 := by
    change T'.pl.t (0 - 1) = 0; rw [show (0 : ℕ) - 1 = 0 from rfl, ht0', ht00]
  rw [ht00] at hkt
  have hM : (T'.pl.P 1).M = (T₀.pl.P 1).M := by unfold LayerParams.M; rw [hβ', hβ₀]
  have hψ : ContinuousOn T'.pl.ψ (Icc 0 t₁) := hcd.continuousOn
  have hsin : ContinuousOn (fun τ ↦ Real.sin (T'.pl.ψ τ)) (Icc 0 t₁) :=
    Real.continuous_sin.comp_continuousOn hψ
  have hOm : ContinuousOn T'.pl.Om0 (Icc 0 t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := t₁)
      (f := fun τ ↦ Real.sin (T'.pl.ψ τ)) (by rw [uIcc_of_le hkt]; exact hsin.integrableOn_Icc)
    rw [uIcc_of_le hkt] at h
    unfold Tower.TowerData.Om0
    exact continuousOn_const.mul h
  have hc0 : ContinuousOn T'.basePhaseOff (Icc 0 t₁) := by
    have hint : ContinuousOn (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 t₁) := by
      have e : (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) = fun s ↦
          inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s) := by
        rfl
      rw [e]
      exact (BoussinesqBlowup.Evolution.Tower.lawU_smooth_aux_frameE2.continuous.comp_continuousOn
          hψ).inner
          hNK.centre_cont
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := t₁)
      (f := fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s))
        (by rw [uIcc_of_le hkt]; exact hint.integrableOn_Icc)
    rw [uIcc_of_le hkt] at h
    exact h
  have hxc : ContinuousOn T'.xc (Icc 0 t₁) := fun t ht ↦ (hNK.centre t ht).continuousWithinAt
  have hnode : ∀ j : Fin (0 + 2), ContinuousOn (fun s ↦ T'.node j.val (max s (T₀.pl.tIn j.val)))
      (Icc 0 t₁) := by
    intro j
    have hj : j.val ≤ 1 := by have := j.isLt; omega
    have htInj : T'.pl.tIn j.val = 0 := by grind
    have htInj₀ : T₀.pl.tIn j.val = 0 := by grind
    have hn : ContinuousOn (T'.node j.val) (Icc 0 t₁) := fun t ht ↦
      (hNK.nodes j.val (by omega) t (by rw [htInj]; exact ht) ht.1).continuousWithinAt.mono
        (by rw [htInj])
    exact hn.congr fun s hs ↦ by
      show T'.node j.val (max s (T₀.pl.tIn j.val)) = T'.node j.val s; rw [htInj₀, max_eq_left hs.1]
  obtain ⟨R, hKin, -⟩ := hreal 1 le_rfl le_rfl
  have hXt : ContinuousOn R.Xt (Icc 0 t₁) := fun t ht ↦ by
    have h := R.phase.solves t (by change t ∈ Icc (T'.pl.tIn 1) t₁; rw [ht1']; exact ht)
    exact h.continuousWithinAt.mono (by change Icc 0 t₁ ⊆ Icc (T'.pl.tIn 1) t₁; rw [ht1'])
  have hjet : ∀ {M' : ℕ} (_ : (T'.pl.P 1).M = M'),
      ContinuousOn (fun s ↦ Analysis.jet M' (T'.pl.X 1 s)) (Icc 0 t₁) := by
    intro M' hM'
    subst hM'
    refine hXt.congr fun s hs ↦ ?_
    have hX : T'.pl.X 1 s = Analysis.Poly.eval (R.Xt s) := by
      funext x; exact (hKin.X_eq s (by rw [ht1']; exact hs) x).symm
    change Analysis.jet (T'.pl.P 1).M (T'.pl.X 1 s) = R.Xt s
    rw [hX, Analysis.D3_1_jet_eval]
  obtain ⟨hPhic, hRhatc, -⟩ := hkin 1 le_rfl le_rfl
  rw [ht1'] at hPhic hRhatc
  have h0mem : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, hkt⟩
  have hpair : ContinuousOn (fun s : ℝ ↦ (s, (0 : ℝ))) (Icc 0 t₁) :=
    (continuousOn_id).prodMk continuousOn_const
  have hmaps : MapsTo (fun s : ℝ ↦ (s, (0 : ℝ))) (Icc 0 t₁) (Icc 0 t₁ ×ˢ Icc 0 t₁) :=
    fun s hs ↦ ⟨hs, h0mem⟩
  have hPhi : ContinuousOn (fun s ↦ T'.pl.Phi 1 s 0) (Icc 0 t₁) := hPhic.comp hpair hmaps
  have hRh : ContinuousOn (fun s ↦ T'.pl.Rhat 1 s 0) (Icc 0 t₁) := hRhatc.comp hpair hmaps
  unfold Evolution.historyOf
  refine hψ.prodMk (hOm.prodMk
      (hc0.prodMk (hxc.prodMk ((continuousOn_pi.2 hnode).prodMk (continuousOn_pi.2 fun i ↦ ?_)))))
  obtain ⟨iv, hiv⟩ := i
  have hiv0 : iv = 0 := by have h' : iv < 0 + 1 := hiv; omega
  subst hiv0
  change ContinuousOn (fun s ↦ (Analysis.jet (T₀.pl.P 1).M (T'.pl.X 1 (max s (T₀.pl.tIn 1))),
    T'.pl.Phi 1 (max s (T₀.pl.tIn 1)) (T₀.pl.tIn 1),
      T'.pl.Rhat 1 (max s (T₀.pl.tIn 1)) (T₀.pl.tIn 1))) (Icc 0 t₁)
  simp only [ht10]
  refine ((hjet hM).congr fun s hs ↦ ?_).prodMk
      ((hPhi.congr fun s hs ↦ ?_).prodMk (hRh.congr fun s hs ↦ ?_))
  · show Analysis.jet (T₀.pl.P 1).M (T'.pl.X 1 (max s 0)) = _; rw [max_eq_left hs.1]
  · show T'.pl.Phi 1 (max s 0) 0 = _; rw [max_eq_left hs.1]
  · show T'.pl.Rhat 1 (max s 0) 0 = _; rw [max_eq_left hs.1]

/-- Every run agrees with itself. -/
theorem base_stepFacts_frame_ring_s_for_2_aux_runsAgree_refl {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (k : ℕ) (τ : ℝ) : Evolution.RunsAgreeUpTo T T k τ := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ ↦
      ⟨fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩,
    fun _ ↦ rfl⟩, rfl, fun _ _ ↦ ⟨rfl, rfl, rfl, fun _ _ _ ↦ rfl⟩⟩

/-- A partial run from the prefix is a partial run of itself, with its own gain and units. -/
private theorem base_stepFacts_frame_ring_s_for_2_aux_selfRun {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    (pde : PDEIface g κc Pr) (K : KOp)
    (T₀ T' : TowerData g κc Pr) (c : Tower.ControlMember Tower.flatScheme) (βn Λn an t₁ : ℝ)
    (hrun : T₀.IsPartialRun pde K T' 0 c βn Λn an t₁) :
    T'.IsPartialRun pde K T' 0 c βn (T'.pl.P 1).Λ (T'.pl.P 1).aPrev t₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20⟩ := hrun
  have ht : T'.pl.t 0 = T₀.pl.t 0 := (h1.pl.times 0 le_rfl).1
  -- Both sides unfold to the same constant: closing this by `rfl` makes the kernel compare the two
  -- towers, which does not end when the bodies of Mathlib's definitions are visible.
  have hst : T'.pl.steerSched (0 + 1) = T₀.pl.steerSched (0 + 1) := by
    unfold BoussinesqBlowup.Tower.TowerData.steerSched BoussinesqBlowup.Tower.Schedule.steerR
    simp
  refine ⟨theoremHR_selfRun_aux_refl T' 0, h2, ?_, ?_, ?_, h6, rfl, rfl, ?_, ?_, h11, ?_, h13, ?_,
    h15, h16, h17, h18, h19, h20⟩
  · rw [hst]; exact h3
  · rw [ht]; exact h4
  · rw [ht]; exact h5
  · rw [ht]; exact h9
  · rw [ht]; exact h10
  · rw [ht]; exact h12
  · rw [ht]; exact h14

set_option maxHeartbeats 1000000 in
-- 498631 heartbeats: 55 `linarith`, 31 `positivity`; 700-line proof, 51-line statement
/-- The frame step facts of the base stage: there are uniform step constants such that every partial
base run near the node, with the run facts and room before the era, satisfies the frame step facts,
and the base step facts when its gain is the prefix gain. -/
theorem base_stepFacts_frame_ring {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (N₀ A₀ : ℝ) :
    ∃ εℓ : ℝ, 0 < εℓ ∧
    ∀ (Bd : ℝ), (∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd) →
    ∃ cden : ℝ, 0 < cden ∧
    ∀ (Kμ : ℝ), 0 ≤ Kμ → Kμ ≤ 1 → ∀ (Kφ : ℝ), 0 ≤ Kφ → Kφ ≤ 1 →
    ∀ (b₀ : Tower.BaseParams), b₀.N0 = N₀ → b₀.A0 = A₀ →
    ∃ ρden : ℝ, cden * Real.exp (-8 * b₀.firstFreeLength) ≤ ρden ∧
    ∀ (T₀ : TowerData g b.kapC Pr), T₀.BaseOKRing Cg b → T₀.pl.base = b₀ →
      (∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0) → 2 ≤ T₀.pl.base.firstFreeLength →
      1 ≤ T₀.pl.base.A0 → (T₀.pl.P 1).β = 1 / 80 →
      (∀ c : Tower.ControlMember Tower.flatScheme,
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T₀ 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1)) →
      (∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
        inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1) → T₀.xc 0 = 0 →
      T₀.pl.manStart 1 = b₀.firstFreeLength / Real.sqrt (b.kapC * b₀.A0) →
      (∀ t' ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.Phi 1 t' s =
        ContinuousLinearMap.id ℝ R2) →
      (∀ u ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1),
        T₀.pl.Rhat 1 u s = Tower.hypRot (Real.sqrt (b.kapC * b₀.A0) * (u - s))) →
      (T₀.pl.P 1).ell ≤ εℓ →
    ∃ ΓOf : ℝ → Evolution.StepConsts 0,
      (∀ Te Te' : ℝ, (ΓOf Te).R = (ΓOf Te').R ∧ (ΓOf Te).γ = (ΓOf Te').γ ∧
        (ΓOf Te).c = (ΓOf Te').c ∧ (ΓOf Te).r₀ = (ΓOf Te').r₀) ∧
      (∀ Te : ℝ, 0 < (ΓOf Te).r ∧ (0 ≤ Te → (ΓOf Te).box.Tera = Te ∧ (ΓOf Te).box.Valid)) ∧
      (∀ Te : ℝ, (ΓOf Te).r ≤ 1) ∧
      ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g b.kapC Pr)
      (t₁ Te ρ Λ' : ℝ), ρ ≤
        ρden → 4 * ρ ≤ g.R₀ →
        T₀.pl.manStart 1 ≤ t₁ →
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80) Λ'
          (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b →
        T'.RunRegular 0 t₁ →
        Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
        Tower.BaseDrive T₀.pl T'.pl t₁ →
        (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
        (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
        (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-3) →
        (∀ t' ∈ Icc 0 t₁, ‖T'.node 1 t'‖ ≤ ρ ∧ ‖T'.nodeRel 1 t'‖ ≤ ρ) →
        (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ Kμ ∧ |(T'.nbg 1 t₁).imu t'| ≤ Kμ * t₁) →
        ContinuousOn (T'.nbg 1 t₁).mu (Icc 0 t₁) →
        (∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ ρ ∧ ‖T'.node 0 s‖ ≤ ρ ∧ |T'.basePhaseOff s| ≤ Kφ) →
        t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFactsFrame K χ₀ hχ T₀ T' b 0 (T₀.pl.P 1) c t₁ (ΓOf Te) ∧
          (Λ' = (T₀.pl.P 1).Λ → BaseStepFactsRing K χ₀ hχ T₀ T' b (T₀.pl.P 1) c t₁ (ΓOf Te)) := by
  classical
  have hκ : 0 < b.kapC := by
    change 0 < kappa0 g b.Gbar0
    unfold kappa0
    exact div_pos (by linarith [b.Gbar0_pos]) (pow_pos g.r₀_pos 3)
  set Mb : ℕ := (Evolution.Tower.pNorm (1 / 80)).M with hMb
  obtain ⟨σb, hσb⟩ : ∃ x : ℝ, x = Real.sqrt 1e5 := ⟨_, rfl⟩
  have hσbpos : 0 < σb := by rw [hσb]; exact Real.sqrt_pos.2 (by norm_num)
  have hσb100 : 100 ≤ σb := by rw [hσb]; exact Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨ψb, hψb⟩ : ∃ x : ℝ, x = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  have hψbpos : 0 < ψb := by rw [hψb]; positivity
  obtain ⟨Tman, hTmandef⟩ : ∃ x : ℝ, x = 4 / (ψb * σb) := ⟨_, rfl⟩
  have hTman0 : 0 ≤ Tman := by rw [hTmandef]; positivity
  set ρv : ℝ := min (b.ell0 / 4) (g.R₀ / 4) with hρv
  have hρv0 : 0 ≤ ρv := by
    rw [hρv]; exact le_min (by linarith [b.ell0_pos]) (by linarith [g.R₀_pos])
  have hρvR : 4 * ρv ≤ g.R₀ := by rw [hρv]; linarith [min_le_right (b.ell0 / 4) (g.R₀ / 4)]
  have hcore : ∀ y : R2, ‖y‖ ≤ 2 * ρv → Pr.f (b.ell0⁻¹ • y) = 1 := by
    intro y hy
    refine Pr.hf.eq_one _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 b.ell0_pos)]
    rw [inv_mul_le_iff₀ b.ell0_pos]
    linarith [min_le_left (b.ell0 / 4) (g.R₀ / 4)]
  obtain ⟨KJ, hKJ0, hKJ⟩ :=
    base_velocity_siteJets_ring Pr Cg b N₀ A₀ K hK χ₀ hχ η Mb ρv hρv0 hρvR hcore
  obtain ⟨KX, γΦ, KD, CR, hKX, _, _, hCR0, hkinK⟩ :=
    base_stepFacts_aux_kin_ring Pr Cg b N₀ A₀ K hK χ₀ hχ η hη hηb Mb KJ Tman hKJ0 hTman0
      (g.R₀ / 4) (by linarith)
  obtain ⟨cst, hcst⟩ : ∃ x : ℝ, x = (1 : ℝ) / 16 := ⟨_, rfl⟩
  have hcst0 : (0 : ℝ) < cst := by rw [hcst]; norm_num
  obtain ⟨γ', hγ'⟩ : ∃ x : ℝ, x = max γΦ 1 := ⟨_, rfl⟩
  have hγ'1 : 1 ≤ γ' := by rw [hγ']; exact le_max_right _ _
  obtain ⟨γ₀, hγ₀def⟩ : ∃ x : ℝ, x = 2 * γ' := ⟨_, rfl⟩
  have hγ₀1 : 1 ≤ γ₀ := by rw [hγ₀def]; linarith
  obtain ⟨Cg2, hCg20, hCg2⟩ := sfR_kin_s_for_2_aux_grad_ball Mb 1
  have hR₀ := g.R₀_pos
  have hγ'pos : 0 < γ' := one_pos.trans_le hγ'1
  obtain ⟨Dn, hDn⟩ : ∃ x : ℝ, x = 64 * KX * (Cg2 + 1) * (KX + 1) + 1 := ⟨_, rfl⟩
  have hDn1 : 1 ≤ Dn := by
    rw [hDn]; have : 0 ≤ 64 * KX * (Cg2 + 1) * (KX + 1) := by positivity
    linarith
  obtain ⟨εℓ, hεℓ⟩ : ∃ x : ℝ, x =
      min (g.R₀ / (2 * γ₀)) (min (1 / (8 * γ' ^ 2))
        (min (g.R₀ / (8 * γ' ^ 2)) (1 / (8 * γ' ^ 2 * Dn)))) := ⟨_, rfl⟩
  have hεℓ0 : 0 < εℓ := by
    rw [hεℓ]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨εℓ, hεℓ0, ?_⟩
  intro Bd hBd
  have hψbsmall : ψb ≤ 1 / 100 := by rw [hψb]; exact base_drive_aux_psi0_small
  obtain ⟨Bψ, hBψb⟩ : ∃ x : ℝ, x = (1 / 4 + 2 * ψb) + 33 / 10 * σb := ⟨_, rfl⟩
  have hBψ0 : 0 ≤ Bψ := by rw [hBψb]; positivity
  obtain ⟨c₁, hc₁, c₂, hc₂, hden⟩ := denEps_exists g b ψb (1 / 2) (by linarith) (by norm_num) Bd
  obtain ⟨D₀, hD₀⟩ : ∃ x : ℝ, x = 1 + 2 * (KX + CR + (|A₀| + 1) + Bψ + 1) := ⟨_, rfl⟩
  have hD₀pos : 0 < D₀ := by rw [hD₀]; positivity
  obtain ⟨cden, hcdendef⟩ : ∃ x : ℝ, x = min (c₁ / (D₀ ^ 4 * Real.exp (8 * Tman))) ρv := ⟨_, rfl⟩
  have hcden0 : 0 < cden := by
    rw [hcdendef, hρv]
    exact lt_min (by positivity) (lt_min (by linarith [b.ell0_pos]) (by linarith [g.R₀_pos]))
  refine ⟨cden, hcden0, ?_⟩
  intro Kμ hKμ hKμ1 Kφ _ hKφ1 b₀ hN0 hA0p
  obtain ⟨γR, hγR, hγRle, hkinall⟩ := hkinK Kμ hKμ hKμ1 b₀ hN0 hA0p
  have hA0b : 1 ≤ b₀.A0 := b₀.A0_ge
  have hL1 : 0 ≤ b₀.firstFreeLength := b₀.firstFreeLength_pos.le
  obtain ⟨Tm, hTmdef⟩ : ∃ x : ℝ, x = b₀.firstFreeLength / σb + Tman := ⟨_, rfl⟩
  have hTm0 : 0 ≤ Tm := by rw [hTmdef]; positivity
  obtain ⟨γRt, hγRt⟩ : ∃ x : ℝ, x = Real.exp (Kμ * Tm) * γR * Real.exp (Kμ * Tm) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ x : ℝ, x = 2 * max (max KX γRt) (max b₀.A0 (max Bψ 1)) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have : KX ≤ max (max KX γRt) (max b₀.A0 (max Bψ 1)) := (le_max_left _ _).trans (le_max_left _ _)
    rw [hRdef]; linarith
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hRpos : 0 < R := one_pos.trans_le hR1
  obtain ⟨ρden, hρdendef⟩ : ∃ x : ℝ, x = min (c₁ / (1 + R) ^ 4) ρv := ⟨_, rfl⟩
  have hfloor : cden * Real.exp (-8 * b₀.firstFreeLength) ≤ ρden := by
    rw [hρdendef]
    exact base_stepFacts_ring_s_pot_4_aux_floor Kμ σb Tman b₀.firstFreeLength KX CR γR
        b₀.A0 A₀ Bψ c₁ ρv
        Tm γRt R D₀ cden
      hKμ1 hσb100 hTman0 hL1 hKX hCR0 hγR hγRle hA0p hA0b hBψ0 hc₁
      (by rw [hρv]; exact lt_min (by linarith [b.ell0_pos]) (by linarith [g.R₀_pos])) hTmdef hγRt
        hRdef hD₀ hcdendef
  refine ⟨ρden, hfloor, ?_⟩
  intro T₀ hB₀ hbase _ hL _ hβ _ hfw₀ _ hms₀ hholdΦ hholdR hℓ
  obtain ⟨ψ1, ϖ, σ₀, Dlo, Dhi, hψ1pos, hψ1small, hϖpos, hσ₀pos, hDlo, hDu0, _, hψ1def,
      hψ1units, hσ₀def, hϖdef,
    _, _, hsteerT, ht0, hmspos, _, hS1⟩ :=
    base_stepFacts_frame_ring_s_pot_3_aux_S1a Cg b K hK χ₀ hχ η T₀ hB₀ hL hfw₀
  have eψ : ψ1 = ψb := by rw [hψ1def, hψb]
  have eσ : σ₀ = σb := by rw [hσ₀def, hσb, hB₀.normalisation]
  have hmsσ : T₀.pl.manStart 1 = b₀.firstFreeLength / σb := by
    rw [hms₀, ← hbase, hB₀.normalisation, ← hσb]
  have hTmanϖ : 4 / ϖ = Tman := by rw [hTmandef, hϖdef, eψ, eσ]
  have hTmeq : T₀.pl.manStart 1 + 4 / ϖ = Tm := by rw [hTmdef, hmsσ, hTmanϖ]
  have htIn₀ : T₀.pl.tIn 1 = 0 := by unfold Tower.TowerData.tIn; exact ht0
  have htIn₀0 : T₀.pl.tIn 0 = 0 := by unfold Tower.TowerData.tIn; exact ht0
  have hBψ : Bψ = (1 / 4 + 2 * ψ1) + 33 / 10 * σ₀ := by rw [hBψb, eψ, eσ]
  obtain ⟨RJ, ρ', hρ'0, hRJρ, hS4⟩ :=
    base_stepFacts_ring_s_cyl_0_aux_S4J b K χ₀ hχ T₀ (le_of_eq ht0.symm)
  obtain ⟨KD', hKD'⟩ : ∃ x : ℝ, x = max KD 1 := ⟨_, rfl⟩
  have hKD'1 : 1 ≤ KD' := by rw [hKD']; exact le_max_right _ _
  have hKD'ge : KD ≤ KD' := by rw [hKD']; exact le_max_left _ _
  obtain ⟨BC, hBC⟩ : ∃ x : ℝ, x = 8 / ψ1 := ⟨_, rfl⟩
  have hBCpos : 0 < BC := by rw [hBC]; positivity
  obtain ⟨ℓv, hℓv⟩ : ∃ x : ℝ, x = (0.999 : ℝ) := ⟨_, rfl⟩
  have hℓv0 : 0 < ℓv := by rw [hℓv]; norm_num
  obtain ⟨Cσ, hCσ⟩ : ∃ x : ℝ, x = 1 * (KD' + KD') * (BC * 1 / ℓv) * (1 + BC * 1 / ℓv) / ϖ *
      (4 / 3) + 7 * (Real.exp (-4) / flatZ) * 2 :=
    ⟨_, rfl⟩
  have hZ := ReducedSystem.flatZ_pos
  have hCσ0 : 0 ≤ Cσ := by rw [hCσ]; positivity
  set box : ℝ → Evolution.Tower.PhaseBox := fun Te ↦
    { psiLo := ψ1, psiHi := ψ1, varpiLo := ϖ, varpiHi := ϖ, Tera := Te, sigLo := -Cσ, sigHi := Cσ,
      Dlo := Dlo, Dhi := Dhi, Cfloor := 1 / 4, Chi := 9, levFloor := 1 / 2,
      TcrossHi := Te + 1 / ϖ } with hboxdef
  have hboxOK : ∀ Te, 0 ≤ Te → (box Te).Valid := by
    intro Te hTe
    exact
      { psi := by change 0 < ψ1; exact hψ1pos
        psiHi := by change ψ1 ≤ 1; linarith
        varpi := by change 0 < ϖ; exact hϖpos
        D := by change 0 < Dlo; exact hDlo
        Du0 := by change ReducedSystem.u0 ≤ Dlo; exact hDu0
        C := by change (0 : ℝ) < 1 / 4; norm_num
        CC := by change (1 / 4 : ℝ) ≤ 9; norm_num
        lev := by change (0 : ℝ) < 1 / 2; norm_num
        T := hTe
        sig := by change -Cσ ≤ Cσ; linarith
        varpiLoHi := by change ϖ ≤ ϖ; exact le_rfl
        Tx := by change Te + 1 / ϖ ≤ Te + 1 / ϖ; exact le_rfl }
  obtain ⟨r₀, hr₀⟩ : ∃ f : Fin (0 + 1) → ℝ, f = fun _ ↦ 8 * εℓ * γ' ^ 2 := ⟨_, rfl⟩
  have hell : 0 < (T₀.pl.P 1).ell := by
    unfold LayerParams.ell
    exact Real.rpow_pos_of_pos (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hr₀pos : ∀ i, 0 < r₀ i := fun i ↦ by rw [hr₀]; positivity
  obtain ⟨γ, hγdef⟩ : ∃ x : ℝ, x = Real.sqrt (8 * εℓ * γ' ^ 2 / (2 * (T₀.pl.P 1).ell)) := ⟨_, rfl⟩
  obtain ⟨hγge', hγℓ'⟩ := base_stepFacts_ring_s_pot_4_aux_gamma γ' εℓ (T₀.pl.P 1).ell
      hγ'pos hell hℓ
  have hγge : 2 * γ' ≤ γ := by rw [hγdef]; exact hγge'
  have hγ1 : 1 ≤ γ := by linarith
  have hγL : ∀ Te, ∀ i : Fin (0 + 1),
      Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ i = γ := by
    intro Te i
    unfold Evolution.γL
    change Real.sqrt
        (r₀ i / (2 * ((if i.val + 1 ≤ 0 then T₀.pl.P (i.val + 1) else T₀.pl.P 1)).ell)) = γ
    rw [ite_eq_right (by omega), hr₀, hγdef]
  have hε1 : εℓ ≤ g.R₀ / (2 * γ₀) := by rw [hεℓ]; exact min_le_left _ _
  have hε2 : εℓ ≤ 1 / (8 * γ' ^ 2) := by rw [hεℓ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : εℓ ≤ g.R₀ / (8 * γ' ^ 2) := by
    rw [hεℓ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 : εℓ ≤ 1 / (8 * γ' ^ 2 * Dn) := by
    rw [hεℓ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ'2 : 0 < 8 * γ' ^ 2 := by positivity
  have hr₀v : r₀ 0 = 8 * εℓ * γ' ^ 2 := by rw [hr₀]
  have hr₀1 : r₀ 0 ≤ 1 := by
    rw [hr₀v]; have h := hε2; rw [le_div_iff₀ hγ'2] at h; linarith
  have hr₀R : ∀ i, r₀ i ≤ g.R₀ := fun i ↦ by
    rw [show r₀ i = 8 * εℓ * γ' ^ 2 by rw [hr₀]]
    have h := hε3; rw [le_div_iff₀ hγ'2] at h; linarith
  have hsupp : γ * (T₀.pl.P 1).ell ≤ g.R₀ / 2 := by
    have h1 : γ * (T₀.pl.P 1).ell ≤ 2 * γ' * εℓ := by rw [hγdef]; exact hγℓ'
    have h2 : 2 * γ' * εℓ ≤ g.R₀ / 2 := by
      have h := hε1; rw [hγ₀def, le_div_iff₀ (by positivity)] at h; linarith
    exact h1.trans h2
  have hr₀small : KX * (2 * Cg2 * KX * r₀ 0) ≤ 1 / 32 := by
    have h := hε4; rw [le_div_iff₀ (by positivity)] at h
    have h1 : r₀ 0 * Dn ≤ 1 := by
      calc r₀ 0 * Dn = εℓ * (8 * γ' ^ 2 * Dn) := by rw [hr₀v]; ring
        _ ≤ 1 := h
    have h2 : KX * (2 * Cg2 * KX) * 32 ≤ Dn := by
      have e1 : (Cg2 + 1) * (KX + 1) = KX * Cg2 + Cg2 + KX + 1 := by ring
      have h3 : KX * Cg2 ≤ (Cg2 + 1) * (KX + 1) := by rw [e1]; linarith
      have h4 : 64 * KX * (KX * Cg2) ≤ 64 * KX * ((Cg2 + 1) * (KX + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      rw [hDn]
      calc KX * (2 * Cg2 * KX) * 32 = 64 * KX * (KX * Cg2) := by ring
        _ ≤ 64 * KX * ((Cg2 + 1) * (KX + 1)) := h4
        _ = 64 * KX * (Cg2 + 1) * (KX + 1) := by ring
        _ ≤ 64 * KX * (Cg2 + 1) * (KX + 1) + 1 := by linarith
    have hr00 : 0 ≤ r₀ 0 := (hr₀pos 0).le
    calc KX * (2 * Cg2 * KX * r₀ 0) = (KX * (2 * Cg2 * KX) * 32) * r₀ 0 / 32 := by ring
      _ ≤ Dn * r₀ 0 / 32 := by gcongr
      _ ≤ 1 / 32 := by rw [mul_comm]; linarith
  obtain ⟨ρm, hρm0, hρm⟩ :=
    sfR_region_slit32_aux_margin (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) 0) r₀ hRpos hcst0
    (fun i ↦ by rw [hγL 0 i]; linarith)
  obtain ⟨ℓr, hℓr⟩ : ∃ x : ℝ, x = ℓv / 2 := ⟨_, rfl⟩
  have hℓr0 : 0 < ℓr := by rw [hℓr]; positivity
  obtain ⟨ra1, hra1⟩ : ∃ x : ℝ, x = (ℓv - 1 / 2) / (2 * (BC + 1 + 2) + 1) := ⟨_, rfl⟩
  obtain ⟨ra2, hra2⟩ : ∃ x : ℝ, x = (ℓr / 8) / (2 * (BC + 1 + 2)) := ⟨_, rfl⟩
  obtain ⟨ra3, hra3⟩ : ∃ x : ℝ, x = (ℓr ^ 2 / 8) / (2 * (BC * 1) * (BC + 1 + 2)) := ⟨_, rfl⟩
  obtain ⟨rden, hrdendef⟩ : ∃ x : ℝ, x = c₂ / (1 + R) ^ 4 := ⟨_, rfl⟩
  have hrden0 : 0 < rden := by rw [hrdendef]; positivity
  obtain ⟨rO, hrdef⟩ : ∃ x : ℝ, x = min 1 (min ρm (min ra1 (min ra2 (min ra3 rden)))) := ⟨_, rfl⟩
  have hrO0 : 0 < rO := by
    rw [hrdef]; simp only [lt_min_iff]
    refine ⟨one_pos, hρm0, ?_, ?_, ?_, hrden0⟩
    · rw [hra1, hℓv]; have : 0 < 2 * (BC + 1 + 2) + 1 := by positivity
      exact div_pos (by norm_num) this
    · rw [hra2]; positivity
    · rw [hra3]; positivity
  have hRJ0 : 0 ≤ RJ := by linarith
  have hlaw : ∀ Te : ℝ, ∃ Mφ : ℝ, 0 ≤ Mφ ∧
      (0 ≤ Te → ∀ pd : Evolution.Tower.PhaseData, pd.InBox (box Te) → 1 ≤ Evolution.Tower.svOf pd →
      ∀ t ∈ Icc 0 Te, ∀ z ∈ Evolution.Region (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) R γ cst r₀,
        ∀ J D : Fin (0 + 1) → (R2 →L[ℝ] R2),
        |Evolution.lawU (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) pd RJ t z J D| ≤ Mφ) := by
    intro Te
    by_cases hTe : 0 ≤ Te
    · obtain ⟨Lφ, Mφ, -, hM0, hreg⟩ :=
        Evolution.lawU_reg (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) (box Te)
          (hboxOK Te hTe) R γ cst
            r₀ hR0 hcst0 hRJ0
      exact ⟨Mφ, hM0, fun _ pd hpd hsv t ht z hz J D ↦ (hreg pd hpd hsv).bound t ht z hz J D⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hTe⟩
  choose Mφf hMφ0 hMφ using hlaw
  obtain ⟨Mυ, hMυdef⟩ : ∃ x : ℝ, x = max (ϖ * ψ1 * Bd) 1 + 2 := ⟨_, rfl⟩
  have hMυ3 : 3 ≤ Mυ := by rw [hMυdef]; have := le_max_right (ϖ * ψ1 * Bd) 1; linarith
  have hgrad : ∀ Te : ℝ, ∃ Rb : ℝ, 0 ≤ Rb ∧ (0 ≤ Te →
      ∀ (s₀ T₁ : ℝ) (h Z : ℝ → Evolution.E (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te))
      (υh υ : ℝ → ℝ), 0 ≤ s₀ →
      s₀ ≤ T₁ → T₁ ≤ Te →
        ContinuousOn h (Icc 0 s₀) →
        (∀ s ∈ Icc 0 s₀, h s ∈ Evolution.Region
          (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) R γ cst r₀) →
        Evolution.HistOK (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
          (Evolution.recipeOps g Pr b.kapC χ₀ hχ) h υh s₀ R →
        Kit.VolterraAdm 0 s₀ T₁ h
          (Evolution.Region (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) R γ cst r₀) Z →
        ContinuousOn υ (Icc 0 T₁) → (∀ s ∈ Icc 0 s₀, υ s = υh s) → (∀ s ∈ Icc 0 T₁, |υ s| ≤ Mυ) →
        ∀ i : Fin (0 + 1), ∀ t ∈ Icc s₀ T₁,
          ‖Evolution.siteGrads (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
            (Evolution.recipeOps g Pr b.kapC χ₀ hχ) Z υ t i‖ ≤ Rb ∧
          ‖Evolution.nodeGrads (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
            (Evolution.recipeOps g Pr b.kapC χ₀ hχ) Z υ t i‖ ≤ Rb) := by
    intro Te
    by_cases hTe : 0 ≤ Te
    · have hFOK := base_stepFacts_ring_s_pot_4_aux_frameOK T₀ (T₀.pl.P 1) Te R γ cst r₀ ht0 hTe hκ
          hR0 hγ1 hcst0 hr₀pos
        (fun i ↦ by rw [hγL Te i]; exact hγ1) (fun i ↦ by rw [hγL Te i])
          T₀.pl.base.N0_pos hsupp hr₀R
      obtain ⟨Rb, hRb0, hRb⟩ :=
        Evolution.tower_layers_reg (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) K Pr b.kapC
            (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
        hK Te R γ cst r₀ hFOK Mυ
      refine ⟨Rb, hRb0, fun _ s₀ T₁ h Z υh υ hs₀ hsT hT₁ hhc hhR hH hVA hυc hυe hυb i t ht ↦ ?_⟩
      obtain ⟨-, -, -, hS, -, hN, -, -⟩ := hRb s₀ T₁ h Z υh υ hs₀ hsT hT₁ hhc hhR hH hVA hυc hυe hυb
      exact ⟨hS i t ht, hN i t ht⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hTe⟩
  choose Rbf hRbf0 hRbf using hgrad
  have hRJT0 : ∀ Te, 0 ≤ max RJ (Rbf Te + 1) := fun Te ↦ hRJ0.trans (le_max_left _ _)
  have hlip : ∀ Te : ℝ, ∃ Lc : ℝ, 0 ≤ Lc ∧
      (0 ≤ Te → ∀ pd : Evolution.Tower.PhaseData, pd.InBox (box Te) → 1 ≤ Evolution.Tower.svOf pd →
      ∀ w ∈ Icc 0 (box Te).Tera ×ˢ Evolution.Region (Evolution.frameOf
        T₀ b 0 (T₀.pl.P 1) Te) R γ cst r₀ ×ˢ
          (univ : Set (Fin (0 + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (0 + 1) → (R2 →L[ℝ] R2))),
      ∀ w' ∈ Icc 0 (box Te).Tera ×ˢ Evolution.Region (Evolution.frameOf
        T₀ b 0 (T₀.pl.P 1) Te) R γ cst r₀ ×ˢ
          (univ : Set (Fin (0 + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (0 + 1) → (R2 →L[ℝ] R2))),
        |Evolution.lawU (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) pd (max RJ (Rbf Te + 1)) w.1 w.2.1
            w.2.2.1 w.2.2.2 -
          Evolution.lawU (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) pd (max RJ (Rbf Te + 1)) w'.1
            w'.2.1 w'.2.2.1
            w'.2.2.2| ≤ Lc * ‖w - w'‖) := by
    intro Te
    by_cases hTe : 0 ≤ Te
    · obtain ⟨Lc, hL0, hL⟩ :=
        Evolution.lawU_reg_aux_jointLip (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) (box Te)
          (hboxOK Te hTe) R γ
            cst r₀ hR0 hcst0
        (hRJT0 Te)
      exact ⟨Lc, hL0, fun _ ↦ hL⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hTe⟩
  choose Lf hLf0 hLf using hlip
  set rT : ℝ → ℝ := fun Te ↦ min rO (1 / (4 * (Lf Te + 1))) with hrT
  have hrT0 : ∀ Te, 0 < rT Te := fun Te ↦ by
    rw [hrT]; exact lt_min hrO0 (by have := hLf0 Te; positivity)
  have hrO1 : rO ≤ 1 := by rw [hrdef]; exact min_le_left _ _
  refine ⟨fun Te ↦ ⟨R, γ, cst, r₀, rT Te, box Te, max RJ (Rbf Te + 1), ρ', Mυ,
      1 / (12 * (Lf Te + 1))⟩,
    fun Te Te' ↦ ⟨rfl, rfl, rfl, rfl⟩, fun Te ↦ ⟨hrT0 Te, fun hTe ↦ ⟨rfl, hboxOK Te hTe⟩⟩,
    fun Te ↦ (min_le_left _ _).trans hrO1, ?_⟩
  intro c T' t₁ Te ρ Λ' hρle hρR4 hmst hrun hB' hreg hag hdrive hland hsl hlev hnode hμ
      hμc hsite hroom
  have ht₁pos : 0 < t₁ := hmspos.trans_le hmst
  have hTe : 0 ≤ Te := by have := hrT0 Te; linarith
  obtain ⟨hsteer1, hψ₀', hϖ', hms', htIn', hDlo', hDhi', hsvC, hCwin, hCabs, hfree,
      hcov, hψfacts, ht₁hor⟩ :=
    hS1 c T' t₁ Λ' hmst hrun hB' hag hdrive
  have ht₁Tm : t₁ ≤ Tm := by rw [← hTmeq]; exact ht₁hor
  have ht₁T : t₁ ≤ T₀.pl.manStart 1 + Tman := by rw [← hTmanϖ]; exact ht₁hor
  have hA : T₀.AgreesUpTo T' 0 := hrun.1
  have hbase0 : T'.pl.base = T₀.pl.base := hA.pl.base
  have hbase' : T'.pl.base = b₀ := hbase0.trans hbase
  have hβ' : (T'.pl.P 1).β = 1 / 80 := hrun.2.1
  have hM : (T'.pl.P 1).M = Mb := by
    rw [hMb]; unfold LayerParams.M Evolution.Tower.pNorm;
        rw [dite_eq_left ⟨by norm_num, le_rfl⟩, hβ']
  have hM0 : (T₀.pl.P 1).M = Mb := by
    rw [hMb]; unfold LayerParams.M Evolution.Tower.pNorm;
        rw [dite_eq_left ⟨by norm_num, le_rfl⟩, hβ]
  have hρv' : ρ ≤ ρv := hρle.trans (by rw [hρdendef]; exact min_le_right _ _)
  have hρε : ρ ≤ c₁ / (1 + R) ^ 4 := hρle.trans (by rw [hρdendef]; exact min_le_left _ _)
  have hρ4 : ρ ≤ g.R₀ / 4 := by linarith
  have hxiN0 : ∀ s, ‖T'.pl.xiN 0 s‖ = 1 := fun s ↦ by
    have : T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) := by simp [Tower.TowerData.xiN]
    rw [this]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  obtain ⟨-, -, -, hψc, -, -⟩ := base_stepFacts_ring_s_tr_1_aux_S3easy
    (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b T₀ T' c (1 / 80) Λ' (T₀.pl.P 1).aPrev
      t₁ Te (T₀.pl.P 1)
    hB₀ hrun hdrive hreg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNK, -⟩ := id hrun
  obtain ⟨hc00, hcOff⟩ := base_stepFacts_ring_s_pot_4_aux_basePhaseOff T' t₁ hψc hNK.centre_cont
  have hcOff' : ∀ u ∈ Icc (0 : ℝ) t₁,
      HasDerivWithinAt T'.basePhaseOff (inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)) (Icc 0 t₁) u := hcOff
  have hbN0 : T'.pl.base.N0 = N₀ := by rw [hbase']; exact hN0
  have hbA0 : T'.pl.base.A0 = A₀ := by rw [hbase']; exact hA0p
  have hrunS := base_stepFacts_frame_ring_s_for_2_aux_selfRun
      (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T₀ T' c (1 / 80) Λ'
    (T₀.pl.P 1).aPrev t₁ hrun
  obtain ⟨hjets, hG, hAfl⟩ :=
    hKJ T' T' c (1 / 80) t₁ hrunS hB' hbN0 hbA0 htIn' hreg T'.basePhaseOff hc00 hcOff'
    (fun t' ht' y ↦ (hB'.layer0 t' ht').1 y)
  have hjets' : ∀ t ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ t → (T'.nbg 1 t₁).U t 0 = 0 ∧
      ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mb → ContDiff ℝ ∞ (fun x ↦ (T'.nbg 1 t₁).U t x q) ∧
        |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg 1 t₁).U t x q) 0| ≤
            KJ * (|deriv T'.pl.ψ t| + |T'.pl.Om0 t|) :=
    fun t ht hd ↦ hjets t ht (((hsite t ht).1).trans hρv') (((hnode t ht).1).trans hρv') hd
  have hG' : ∀ t ∈ Icc 0 t₁, ‖(T'.nbg 1 t₁).G t‖ ≤ b₀.A0 := fun t ht ↦ by
    rw [hA0p]; exact hG t ht (((hnode t ht).1).trans hρv')
  have hAf : 1 ≤ (T'.nbg 1 t₁).Aflat ∧ (T'.nbg 1 t₁).Aflat ≤ b₀.A0 := by
    rw [hAfl, ← hA0p]; exact ⟨hA0b, le_rfl⟩
  have hnodek : ∀ t' ∈ Icc 0 t₁, ‖T'.node 1 t'‖ ≤ g.R₀ / 4 ∧ ‖T'.nodeRel 1 t'‖ ≤
      g.R₀ / 4 := fun t' ht' ↦
    ⟨((hnode t' ht').1).trans hρ4, ((hnode t' ht').2).trans hρ4⟩
  have hdrv : ∀ s ∈ Icc 0 t₁, (DifferentiableAt ℝ T'.pl.ψ s ∧ |deriv T'.pl.ψ s| ≤ 1) ∧
      |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) ∧
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 s‖ ∧ ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1) :=
        fun s hs ↦
    ⟨(hdrive.1 s hs).2.2.1, (hdrive.1 s hs).2.2.2.1, (hdrive.1 s hs).2.2.2.2⟩
  have hagX := (hag.1).2.2.1 1 le_rfl le_rfl
  have hhold' : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T'.pl.X 1 t' x = x 0) ∧
      (∀ s ∈ Icc 0 (T₀.pl.manStart 1), T'.pl.Phi 1 t' s = ContinuousLinearMap.id ℝ R2) := by
    intro t' ht'
    have ht'' : t' ∈ Icc (T₀.pl.tIn 1) (T₀.pl.manStart 1) := by rw [htIn₀]; exact ht'
    obtain ⟨hX, hPR⟩ := hagX t' ht''
    refine ⟨fun x ↦ by rw [← hX x]; exact (hfw₀ t' ht').1 x, fun s hs ↦ ?_⟩
    rw [← (hPR s (by rw [htIn₀]; exact hs)).1]; exact hholdΦ t' ht' s hs
  have hholdR' : ∀ u ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1),
      T'.pl.Rhat 1 u s = Tower.hypRot (Real.sqrt (b.kapC * b₀.A0) * (u - s)) := by
    intro u hu s hs
    have hu' : u ∈ Icc (T₀.pl.tIn 1) (T₀.pl.manStart 1) := by rw [htIn₀]; exact hu
    rw [← ((hagX u hu').2 s (by rw [htIn₀]; exact hs)).2]; exact hholdR u hu s hs
  have hminms : min t₁ (T₀.pl.manStart 1) = T₀.pl.manStart 1 := min_eq_right hmst
  have hagm : Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) := by
    rw [hminms]; exact hag
  have hholdm : ∀ t' ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), (∀ x, T'.pl.X 1 t' x = x 0) ∧
      (∀ s ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), T'.pl.Phi 1 t' s =
        ContinuousLinearMap.id ℝ R2) := by
    rw [hminms]; exact hhold'
  have hholdRm : ∀ u ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), ∀ s ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)),
      T'.pl.Rhat 1 u s = Tower.hypRot (Real.sqrt (b.kapC * b₀.A0) * (u - s)) := by
    rw [hminms]; exact hholdR'
  obtain ⟨Rw, hRw, hbg, hkin⟩ :=
    hkinall T' T' c t₁ hB' hbase' hM ht₁pos (by rw [hms']; exact ht₁T) hrunS hreg
    (base_stepFacts_frame_ring_s_for_2_aux_runsAgree_refl T' 0 _) (by rw [hms']; exact hms₀)
      (by rw [hms']; exact hholdm)
    (by rw [hms']; exact hholdRm) hjets' hG' hAf hnodek hμ hμc hdrv
  rw [htIn'] at hbg hkin
  have hM1 : 1 ≤ (T'.pl.P 1).M := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M (T'.pl.P 1)
  have hcont := base_stepFacts_frame_ring_s_pot_7_aux_S3cont Cg b K hK χ₀ hχ η T₀ T' c
      t₁ Te hβ hrun hB'
  obtain ⟨htInle, hrate_c, hrate_b, -, -, -⟩ := base_stepFacts_ring_s_tr_1_aux_S3easy
    (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b T₀ T' c (1 / 80) Λ' (T₀.pl.P 1).aPrev
      t₁ Te (T₀.pl.P 1)
    hB₀ hrun hdrive hreg
  have hAflat1 := base_stepFacts_frame_ring_s_pot_7_aux_S3Aflat Cg b K hK χ₀ hχ η T₀ T'
      c t₁ Te hrun hB'
  have hgradJ := hS4 T' t₁ Te hdrive hbase0
  have hBψR : Bψ ≤ R / 2 := by
    have := le_max_right (max KX γRt) (max b₀.A0 (max Bψ 1)); have := le_max_left Bψ (1 : ℝ)
    have := le_max_right b₀.A0 (max Bψ 1); linarith
  have hKφR : Kφ ≤ R / 2 := by
    have := le_max_right (max KX γRt) (max b₀.A0 (max Bψ 1)); have := le_max_right Bψ (1 : ℝ)
    have := le_max_right b₀.A0 (max Bψ 1); linarith [hKφ1]
  have hA0R : b₀.A0 ≤ R / 2 := by
    have := le_max_right (max KX γRt) (max b₀.A0 (max Bψ 1))
    have := le_max_left b₀.A0 (max Bψ 1)
    linarith
  have hKXR : KX ≤ R / 2 := by
    have := le_max_left (max KX γRt) (max b₀.A0 (max Bψ 1)); have := le_max_left KX γRt; linarith
  have hγRR : γRt ≤ R / 2 := by
    have := le_max_left (max KX γRt) (max b₀.A0 (max Bψ 1)); have := le_max_right KX γRt; linarith
  set r : ℝ := rT Te with hrTe
  have hr0 : 0 < r := hrT0 Te
  have hrle : r ≤ rO := by rw [hrTe, hrT]; exact min_le_left _ _
  have hr1 : r ≤ 1 := hrle.trans (by rw [hrdef]; exact min_le_left _ _)
  have hrρm : r ≤ ρm := hrle.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hr_a1 : r ≤ ra1 :=
    hrle.trans
        (by rw [hrdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_a2 : r ≤ ra2 := hrle.trans (by
    rw [hrdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hr_a3 : r ≤ ra3 := hrle.trans (by
    rw [hrdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hr_den : r ≤ rden := hrle.trans (by
    rw [hrdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hBC0 : 0 ≤ BC := hBCpos.le
  have hδ1 : 2 * r * (BC + 1 + 2) ≤ ℓr / 8 := by
    have h := hr_a2; rw [hra2, le_div_iff₀ (by positivity)] at h; linarith
  have hδ2 : BC * 1 * (2 * r * (BC + 1 + 2)) ≤ ℓr ^ 2 / 8 := by
    have h := hr_a3; rw [hra3, le_div_iff₀ (by positivity)] at h
    calc BC * 1 * (2 * r * (BC + 1 + 2)) = r * (2 * (BC * 1) * (BC + 1 + 2)) := by ring
      _ ≤ ℓr ^ 2 / 8 := h
  have hreads : ∀ s ∈ Icc (0 : ℝ) t₁,
      Evolution.childXi (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s) =
        T'.pl.xiN 1 s ∧
      Evolution.parentXi (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s) =
        T'.pl.xiN 0 s ∧
      Evolution.level (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s) =
        inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) ∧
      Evolution.Cof (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) (T'.pl.psi0 1)
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s) = T'.pl.childC 0 s :=
    fun s hs ↦ Evolution.historyOf_reads T₀ T' b 0 (T₀.pl.P 1) Te s (by rw [htIn₀]; exact hs.1)
      (by rw [htIn₀0]; exact hs.1)
  have hlev999 : ∀ s ∈ Icc (0 : ℝ) t₁, ℓv ≤ inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) :=
    fun s hs ↦ by
    have h := hlev s hs; rw [abs_le] at h; rw [hℓv]; linarith [h.1]
  have hlevBall : ∀ s ∈ Icc (0 : ℝ) t₁,
      ∀ z ∈ closedBall (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s) r,
      ℓv - ℓr / 8 ≤ Evolution.level (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) z := by
    intro s hs z hz
    obtain ⟨hcX, hpX, hL, -⟩ := hreads s hs
    have hzr : ‖z - Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s‖ ≤ r := by
      rwa [mem_closedBall, dist_eq_norm] at hz
    obtain ⟨hD, -⟩ := sfR_reads_s_tr_1_aux_level_ball (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
        _ z hr0 hr1 hBC0
      (by rw [hcX, hBC, ← hψ₀']; exact (hdrv s hs).2.2.2) (by rw [hpX, hxiN0]) hzr
    rw [abs_le] at hD
    have := hlev999 s hs
    rw [hL] at hD
    linarith [hD.1]
  have hB1 : 1 / 4 + 2 * ψ1 ≤ R / 2 := by
    have : 1 / 4 + 2 * ψ1 ≤ Bψ := by rw [hBψ]; linarith [hσ₀pos.le]
    exact this.trans hBψR
  have hB2 : 33 / 10 * σ₀ ≤ R / 2 := by
    have : 33 / 10 * σ₀ ≤ Bψ := by rw [hBψ]; linarith [hψ1pos.le]
    exact this.trans hBψR
  have hsc : ∀ s ∈ Icc 0 t₁, |T'.pl.ψ s| ≤ R / 2 ∧ |T'.pl.Om0 s| ≤ R / 2 ∧ |T'.basePhaseOff s| ≤
      R / 2 ∧ ‖T'.xc s‖ ≤ g.R₀ / 4 ∧
      ‖T'.node 0 s‖ ≤ g.R₀ / 4 ∧ ‖T'.node 1 s‖ ≤ g.R₀ / 4 := by
    intro s hs
    obtain ⟨-, -, hψb, hΩb⟩ := hψfacts s hs
    obtain ⟨hx, hn0, hc0⟩ := hsite s hs
    exact ⟨hψb.trans hB1, hΩb.trans hB2, hc0.trans hKφR, hx.trans hρ4, hn0.trans hρ4,
        ((hnode s hs).1).trans hρ4⟩
  have hCg2' : ∀ (G : Analysis.Poly (T'.pl.P 1).M) (j : Fin 2), ∀ x ∈ ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * Cg2 * ‖G‖ * ‖x‖ := by
    have h := hCg2; rw [← hM] at h; exact h
  have h18 : 2 * cst ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hcst, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num,
        le_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 (by norm_num))]
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
      _ ≤ (1 / 8)⁻¹ := by norm_num
  have himu0 : (T'.nbg 1 t₁).imu 0 = 0 := by
    have : (T'.nbg 1 t₁).tIn = 0 := htIn'
    simp [Layer.NodeBackground.imu, this]
  have hKT : 0 ≤ Kμ * Tm := by positivity
  have hkin' : ∀ t ∈ Icc 0 t₁, ‖Rw.Xt t‖ ≤ R / 2 ∧
      (IsUnit (Rw.Phi t 0) ∧ ‖Rw.Phi t 0‖ ≤
        Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ 0 / 2 ∧
        ‖Ring.inverse (Rw.Phi t 0)‖ ≤
          Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ 0 / 2) ∧
      (IsUnit (Rw.Rtil t 0) ∧ ‖Rw.Rtil t 0‖ ≤ R / 2 ∧ ‖Ring.inverse (Rw.Rtil t 0)‖ ≤ R / 2) ∧
      (∀ x ∈ ball (0 : R2) (r₀ 0), 2 * cst ≤ gradSq (Rw.X t) x) ∧
      2 * cst ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
    intro t ht
    obtain ⟨hX, ⟨hPu, hPn, hPin⟩, ⟨hRu, hRn, hRin⟩, hlv⟩ := hkin t ht
    have hγL2 : γΦ ≤ Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ 0 / 2 := by
      have e : Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ 0 = γ := hγL Te 0
      rw [e]; have := le_max_left γΦ 1; rw [← hγ'] at this; linarith [hγge]
    have hIt : |(T'.nbg 1 t₁).imu t| ≤ Kμ * Tm :=
      ((hμ t ht).2).trans (mul_le_mul_of_nonneg_left ht₁Tm hKμ)
    have hI0 : |(T'.nbg 1 t₁).imu 0| ≤ Kμ * Tm := by rw [himu0, abs_zero]; exact hKT
    obtain ⟨hTu, hTn, hTin⟩ :=
      base_stepFacts_ring_s_pot_4_aux_Rtil Rw t 0 γR (Kμ * Tm) hRu hRn hRin hIt hI0
    rw [← hγRt] at hTn hTin
    refine ⟨hX.trans hKXR, ⟨hPu, hPn.trans hγL2, hPin.trans hγL2⟩,
        ⟨hTu, hTn.trans hγRR, hTin.trans hγRR⟩, fun x hx ↦ ?_, h18.trans hlv⟩
    have hg := sfR_kin_s_for_2_aux_gradSq_ball hM1 hCg20 (zero_le_one.trans hKX) hCg2' hr₀1 hr₀small
        (Rw.Xt t) hX hlv
      x hx
    rw [hcst]; change 2 * (1 / 16 : ℝ) ≤ gradSq (Analysis.Poly.eval (Rw.Xt t)) x; linarith
  have hρT : ∀ z₀ : Evolution.E (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te),
      (|z₀.1| ≤ R / 2 ∧ |z₀.2.1| ≤ R / 2 ∧ |z₀.2.2.1| ≤ R / 2 ∧ ‖z₀.2.2.2.1‖ ≤ g.R₀ / 4 ∧
        (∀ j : Fin (0 + 2), ‖z₀.2.2.2.2.1 j‖ ≤ g.R₀ / 4) ∧
        ∀ i : Fin (0 + 1),
          ‖(z₀.2.2.2.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z₀.2.2.2.2.2 i).2.1 ∧
          ‖(z₀.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ i / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.1‖ ≤
            Evolution.γL (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) r₀ i / 2 ∧
          IsUnit (z₀.2.2.2.2.2 i).2.2 ∧ ‖(z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          (∀ x ∈ ball (0 : R2) (r₀ i), 2 * cst ≤ gradSq (Analysis.Poly.eval (z₀.2.2.2.2.2 i).1) x) ∧
          2 * cst ≤ ‖Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1‖) →
      ∀ r', 0 < r' → r' ≤ ρm → closedBall z₀ r' ⊆
        Evolution.Region (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) R γ cst r₀ :=
    hρm γ (fun i ↦ by rw [hγL 0 i])
  have hmem : ∀ s ∈ Icc (0 : ℝ) t₁, closedBall (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s) r ⊆
      Evolution.Region (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) R γ cst r₀ := fun s hs ↦
    hρT _ (base_stepFacts_frame_ring_s_pot_4_aux_half T₀ T' Te t₁ R cst r₀ htIn₀ htIn₀0
      (hM.trans hM0.symm) htIn' hsc Rw hRw hkin' s hs) r hr0 hrρm
  have hFr : Evolution.StepFactsFrame K χ₀ hχ T₀ T' b 0 (T₀.pl.P 1) c t₁
      (⟨R, γ, cst, r₀, rT Te, box Te, max RJ (Rbf Te + 1), ρ', Mυ,
        1 / (12 * (Lf Te + 1))⟩ : Evolution.StepConsts 0) :=
    { boxOK := hboxOK Te hTe
      r_pos := hrT0 Te
      frameOK := base_stepFacts_ring_s_pot_4_aux_frameOK T₀ (T₀.pl.P 1) Te R γ cst r₀ ht0 hTe hκ hR0
          hγ1 hcst0 hr₀pos
        (fun i ↦ by rw [hγL Te i]; exact hγ1) (fun i ↦ by rw [hγL Te i])
          T₀.pl.base.N0_pos hsupp hr₀R
      tk_nonneg := by show 0 ≤ T₀.pl.t 0; rw [ht0]
      room := hroom
      cont := hcont
      mem := fun s hs ↦ hmem s hs
      histOK := by
        refine ⟨fun n hn ↦ (htInle n (by have h2 : n ≤ 0 + 1 := hn; omega)).trans le_rfl,
            fun n hn1 hn ↦ ?_, hrate_c,
          fun s hs ↦ (hrate_b s hs).trans hR1⟩
        have hn2 : n ≤ 0 + 1 := hn
        have hn' : n = 1 := by omega
        subst hn'
        rw [hAflat1, hAfl, ← hA0p]
        exact ⟨hA0b, by linarith⟩
      psi0 := fun _ ↦ by
        change ψ1 ≤ T'.pl.psi0 1 ∧ T'.pl.psi0 1 ≤ ψ1; rw [hψ₀']; exact ⟨le_rfl, le_rfl⟩
      psi_box := by change ψ1 ≤ T'.pl.psi0 1 ∧ T'.pl.psi0 1 ≤ ψ1; rw [hψ₀']; exact ⟨le_rfl, le_rfl⟩
      ρ_pos := hρ'0
      gradJ := fun s hs i ↦ by
        obtain ⟨h1, h2⟩ := hgradJ s hs i
        have hm : RJ ≤ max RJ (Rbf Te + 1) := le_max_left _ _
        exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩
      den := fun s hs z hz pd hpd u ↦
        hden R hR0 (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) rfl rfl γ cst r₀ (box Te)
          (hboxOK Te hTe)
          (by change ψ1 = ψb; exact eψ) rfl
          (fun pd' hpd' u' C hC ↦ hBd (box Te) (hboxOK Te hTe)
            (by norm_num [hboxdef]) pd' hpd' u' C hC)
          (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te) (Icc (T₀.pl.t 0) t₁) ρ r hρε
            (by rw [← hrdendef]; exact hr_den)
          (fun s' hs' ↦ by
            have hs0 : s' ∈ Icc (0 : ℝ) t₁ := by rw [ht0] at hs'; exact hs'
            have hmax : max s' (T₀.pl.tIn 1) = s' := by rw [htIn₀]; exact max_eq_left hs0.1
            refine ⟨?_, ?_⟩
            · change ‖T'.node 1 (max s' (T₀.pl.tIn 1)) - T'.xc s'‖ ≤ ρ
              rw [hmax]; exact (hnode s' hs0).2
            · change ‖T'.xc s'‖ ≤ 2 * ρ
              have h1 := (hsite s' hs0).1; have : 0 ≤ ρ := (norm_nonneg _).trans h1; linarith)
          (fun s' hs' ↦ hmem s' (by rw [ht0] at hs'; exact hs')) s hs z hz pd hpd u
      hist_rate := fun s hs ↦ by
        change |Evolution.rateHist T' s| ≤ Mυ - 2
        have := hrate_b s hs; linarith
      lipSmall := by
        refine ⟨Lf Te, hLf0 Te, fun pd hpd hsv w hw w' hw' ↦ hLf Te hTe pd hpd hsv w hw w' hw', ?_⟩
        change Lf Te * (rT Te + 3 * (1 / (12 * (Lf Te + 1)))) ≤ 1
        have hL := hLf0 Te
        have h1 : rT Te ≤ 1 / (4 * (Lf Te + 1)) := by rw [hrT]; exact min_le_right _ _
        have h2 : Lf Te * (1 / (4 * (Lf Te + 1)) + 3 * (1 / (12 * (Lf Te + 1)))) ≤ 1 := by
          rw [show 1 / (4 * (Lf Te + 1)) + 3 * (1 / (12 * (Lf Te + 1))) =
              1 / (2 * (Lf Te + 1)) by field_simp; ring]
          rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_left (by linarith) hL).trans h2
      ρJ_pos := by change (0 : ℝ) < 1 / (12 * (Lf Te + 1)); have := hLf0 Te; positivity
      sigW_ok := fun s _ z _ ↦ by
        change (3 : ℝ) / 4 < Evolution.sigW (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) z
        rw [base_stepFacts_ring_s_pot_4_aux_sigW _ rfl z]; norm_num
      gradBound := fun s₀ T₁ h Z υh υ hs₀ hsT hT₁ hhc hhR hH hVA hυc hυe hυb i t ht ↦ by
        obtain ⟨h1, h2⟩ := hRbf Te hTe s₀ T₁ h Z υh υ hs₀ hsT hT₁ hhc hhR hH hVA hυc hυe hυb i t ht
        have hm : Rbf Te + 1 ≤ max RJ (Rbf Te + 1) := le_max_right _ _
        exact ⟨lt_of_le_of_lt h1 (by linarith), lt_of_le_of_lt h2 (by linarith)⟩
      varpi := fun _ ↦ by
        change ϖ ≤ T'.pl.varpiS 0 ∧ T'.pl.varpiS 0 ≤ ϖ; rw [hϖ']; exact ⟨le_rfl, le_rfl⟩
      manStart := fun _ ↦ by rw [hms']; exact hmspos.le
      D := ⟨hDlo', hDhi'⟩
      level := fun s hs z hz ↦ by
        change (1 : ℝ) / 2 < Evolution.level (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) z
        have hs0 : s ∈ Icc (0 : ℝ) t₁ := by rw [ht0] at hs; exact hs
        have := hlevBall s hs0 z hz
        rw [hℓr, hℓv] at this; rw [hℓv] at hℓr; linarith
      growth := fun s _ z _ ↦ by
        change 0 < Evolution.growthOf (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) z
        have hk0 : (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te).k = 0 := rfl
        unfold Evolution.growthOf; rw [dite_eq_left hk0]; exact one_pos
      steer_pos := by rw [hsteer1]; exact hsteerT
      tmono := by show T₀.pl.t (0 - 1) ≤ T₀.pl.t 0; exact le_rfl
      svCoast := hsvC
      psiAtSwitch := fun s _ z _ ↦ by
        have hAg : Evolution.AgradOf (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) z =
            T₀.pl.base.A0 := by rfl
        change ψ1 ≤ (T'.pl.P 1).steer * (b.kapC * Evolution.AgradOf _ z) ^ (-(1 / 3 : ℝ)) ∧
          (T'.pl.P 1).steer * (b.kapC * Evolution.AgradOf _ z) ^ (-(1 / 3 : ℝ)) ≤ ψ1
        rw [hAg, hsteer1, ← hψ1units]; exact ⟨le_rfl, le_rfl⟩
      reads := fun sv hsv _ s hs z hz ↦ by
        change (1 : ℝ) / 4 < Evolution.Cof (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
            (T'.pl.psi0 1) z ∧
          Evolution.Cof (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) (T'.pl.psi0 1) z < 9
        have hof : 0 ≤ T'.pl.ofSlow 0 sv := by
          simp only [Tower.TowerData.ofSlow]; rw [hms', hϖ']; have := hsv.1; positivity
        have hs0 : s ∈ Icc (0 : ℝ) t₁ := ⟨hof.trans hs.1, hs.2⟩
        obtain ⟨hcX, hpX, hL, hCf⟩ := hreads s hs0
        have hzr : ‖z - Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s‖ ≤ r := by
          rwa [mem_closedBall, dist_eq_norm] at hz
        have hDz : ℓr ≤ Evolution.level (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) z := by
          have := hlevBall s hs0 z hz; rw [hℓr] at this ⊢; linarith
        have hDh : ℓr ≤ Evolution.level (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
            (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s) := by
          rw [hL, hℓr]; linarith [hlev999 s hs0]
        have hq := sfR_reads_s_tr_1_aux_reads_core (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te) _ z
            hℓr0 hr0 hr1 hBC0
          zero_le_one (show 0 < T'.pl.psi0 1 ∧
            T'.pl.psi0 1 ≤ 1 by rw [hψ₀']; exact ⟨hψ1pos, by linarith⟩)
          (show ‖Evolution.childXi (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Te)
            (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Te s)‖ ≤ BC by
            rw [hcX, hBC, ← hψ₀']; exact (hdrv s hs0).2.2.2) (by rw [hpX, hxiN0])
          hDz hDh hzr (by rw [hCf]; exact hCwin sv hsv s hs) hδ1 hδ2
        constructor <;> linarith [hq.1, hq.2]
      slope := fun sv σv hsv hsvt hβd ↦ by
        change -Cσ ≤ σv ∧ σv ≤ Cσ
        have hof : T₀.pl.manStart 1 ≤ T'.pl.ofSlow 0 sv := by
          simp only [Tower.TowerData.ofSlow]; rw [hms', hϖ']; have := hsv.1
          have : 0 ≤ sv / ϖ := by positivity
          linarith
        have htx0 : T'.pl.ofSlow 0 sv ∈ Icc (0 : ℝ) t₁ := ⟨hmspos.le.trans hof, hsvt⟩
        have hsl := base_stepFacts_ring_s_pot_3_aux_S1b_slope T' t₁ (T'.pl.ofSlow 0 sv)
            (by rw [htIn']; exact hmspos.trans_le hof)
          hsvt Rw hRw hM1 hKD'1 hKD'ge hℓv0 (by rw [htIn']; exact hbg) ((hψfacts _ htx0).1)
            ((hψfacts _ htx0).2.1)
          (hlev999 _ htx0) (show ‖T'.pl.xiN 1 (T'.pl.ofSlow 0 sv)‖ ≤
            BC by rw [hBC, ← hψ₀']; exact (hdrv _ htx0).2.2.2)
          (by rw [hψ₀']; exact hψ1pos)
          (by rw [hψ₀']; exact hψ1small) (by rw [hϖ']; exact hϖpos) (hCabs _ htx0) rfl hβd
        rw [hϖ', ← hCσ] at hsl
        exact abs_le.1 hsl
      manStart_le := fun m hm hm0 ↦ by omega }
  refine ⟨hFr, fun hΛ ↦ ?_⟩
  have hP1 : T'.pl.P 1 = T₀.pl.P 1 := by
    have h1 : (T'.pl.P 1).β = (T₀.pl.P 1).β := by rw [hβ', hβ]
    have h2 : (T'.pl.P 1).Λ = (T₀.pl.P 1).Λ := by rw [← hΛ]; exact hrun.2.2.2.2.2.2.1
    have h3 : (T'.pl.P 1).steer = (T₀.pl.P 1).steer := hsteer1
    have h4 : (T'.pl.P 1).aPrev = (T₀.pl.P 1).aPrev := by rw [hB'.units1, hB₀.units1, hbase0]
    rcases hq : T'.pl.P 1 with ⟨β1, Λ1, s1, a1, p1, p2, p3⟩
    rcases hq0 : T₀.pl.P 1 with ⟨β0, Λ0, s0, a0, q1, q2, q3⟩
    rw [hq, hq0] at h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl
  exact
    { boxOK := hFr.boxOK
      r_pos := hFr.r_pos
      frameOK := hFr.frameOK
      tk_nonneg := hFr.tk_nonneg
      room := hFr.room
      cont := hFr.cont
      mem := hFr.mem
      histOK := hFr.histOK
      psi0 := hFr.psi0
      psi_box := hFr.psi_box
      pn_eq := hP1
      ρ_pos := hFr.ρ_pos
      gradJ := hFr.gradJ
      den := hFr.den
      sigW_ok := hFr.sigW_ok
      hist_rate := hFr.hist_rate
      lipSmall := hFr.lipSmall
      ρJ_pos := hFr.ρJ_pos
      gradBound := hFr.gradBound
      varpi := hFr.varpi
      manStart := hFr.manStart
      D := hFr.D
      level := hFr.level
      growth := hFr.growth
      steer_pos := hFr.steer_pos
      tmono := hFr.tmono
      svCoast := hFr.svCoast
      psiAtSwitch := hFr.psiAtSwitch
      reads := hFr.reads
      slope := hFr.slope
      manStart_le := hFr.manStart_le }

/-- The step facts of the base stage: uniform step constants for which every partial base run near
the node with the run facts satisfies `BaseStepFactsRing`. -/
theorem base_stepFacts_ring {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (N₀ A₀ : ℝ) :
    ∃ εℓ : ℝ, 0 < εℓ ∧
    ∀ (Bd : ℝ), (∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd) →
    ∃ cden : ℝ, 0 < cden ∧
    ∀ (Kμ : ℝ), 0 ≤ Kμ → Kμ ≤ 1 → ∀ (Kφ : ℝ), 0 ≤ Kφ → Kφ ≤ 1 →
    ∀ (b₀ : Tower.BaseParams), b₀.N0 = N₀ → b₀.A0 = A₀ →
    ∃ ρden : ℝ, cden * Real.exp (-8 * b₀.firstFreeLength) ≤ ρden ∧
    ∀ (T₀ : TowerData g b.kapC Pr), T₀.BaseOKRing Cg b → T₀.pl.base = b₀ →
      (∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0) → 2 ≤ T₀.pl.base.firstFreeLength →
      1 ≤ T₀.pl.base.A0 → (T₀.pl.P 1).β = 1 / 80 →
      (∀ c : Tower.ControlMember Tower.flatScheme,
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T₀ 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1)) →
      (∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
        inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1) → T₀.xc 0 = 0 →
      T₀.pl.manStart 1 = b₀.firstFreeLength / Real.sqrt (b.kapC * b₀.A0) →
      (∀ t' ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.Phi 1 t' s =
        ContinuousLinearMap.id ℝ R2) →
      (∀ u ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1),
        T₀.pl.Rhat 1 u s = Tower.hypRot (Real.sqrt (b.kapC * b₀.A0) * (u - s))) →
      (T₀.pl.P 1).ell ≤ εℓ →
    ∃ ΓOf : ℝ → Evolution.StepConsts 0,
      (∀ Te Te' : ℝ, (ΓOf Te).R = (ΓOf Te').R ∧ (ΓOf Te).γ = (ΓOf Te').γ ∧
        (ΓOf Te).c = (ΓOf Te').c ∧ (ΓOf Te).r₀ = (ΓOf Te').r₀) ∧
      (∀ Te : ℝ, 0 < (ΓOf Te).r ∧ (0 ≤ Te → (ΓOf Te).box.Tera = Te ∧ (ΓOf Te).box.Valid)) ∧
      (∀ Te : ℝ, (ΓOf Te).r ≤ 1) ∧
      ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g b.kapC Pr) (t₁ Te ρ : ℝ), ρ ≤
        ρden → 4 * ρ ≤ g.R₀ →
        T₀.pl.manStart 1 ≤ t₁ →
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80) (T₀.pl.P 1).Λ
          (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b →
        T'.RunRegular 0 t₁ →
        Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
        Tower.BaseDrive T₀.pl T'.pl t₁ →
        (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
        (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
        (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-3) →
        (∀ t' ∈ Icc 0 t₁, ‖T'.node 1 t'‖ ≤ ρ ∧ ‖T'.nodeRel 1 t'‖ ≤ ρ) →
        (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ Kμ ∧ |(T'.nbg 1 t₁).imu t'| ≤ Kμ * t₁) →
        ContinuousOn (T'.nbg 1 t₁).mu (Icc 0 t₁) →
        (∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ ρ ∧ ‖T'.node 0 s‖ ≤ ρ ∧ |T'.basePhaseOff s| ≤ Kφ) →
        t₁ + (ΓOf Te).r ≤ Te →
        BaseStepFactsRing K χ₀ hχ T₀ T' b (T₀.pl.P 1) c t₁ (ΓOf Te) := by
  obtain ⟨εℓ, hεℓ, H⟩ := base_stepFacts_frame_ring Pr Cg b K hK χ₀ hχ η hη hηb N₀ A₀
  refine ⟨εℓ, hεℓ, fun Bd hBd ↦ ?_⟩
  obtain ⟨cden, hcden, H⟩ := H Bd hBd
  refine ⟨cden, hcden, fun Kμ hKμ₀ hKμ₁ Kφ hKφ₀ hKφ₁ b₀ hN hA ↦ ?_⟩
  obtain ⟨ρden, hρden, H⟩ := H Kμ hKμ₀ hKμ₁ Kφ hKφ₀ hKφ₁ b₀ hN hA
  refine ⟨ρden, hρden, fun T₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ ↦ ?_⟩
  obtain ⟨ΓOf, hR, hr, hr₁, H⟩ := H T₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  exact ⟨ΓOf, hR, hr, hr₁, fun c T' t₁ Te ρ hρ hρR hms hrun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ ↦
    (H c T' t₁ Te ρ _ hρ hρR hms hrun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂).2 rfl⟩

/-- The denominator floor of `base_stepFacts_ring` for the slope bound `B_d`. -/
@[expose]
noncomputable def baseStepCden {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀)) (N₀ A₀ : ℝ)
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd) : ℝ :=
  Classical.choose
    ((Classical.choose_spec (base_stepFacts_ring Pr Cg b K hK χ₀ hχ η hη hηb N₀ A₀)).2 Bd hBd)

/-- The denominator floor of `base_stepFacts_frame_ring` for the slope bound `B_d`. -/
@[expose] noncomputable def baseStepFrameCden {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀)) (N₀ A₀ : ℝ)
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd) : ℝ :=
  Classical.choose
    ((Classical.choose_spec (base_stepFacts_frame_ring Pr Cg b K hK χ₀ hχ η hη hηb N₀ A₀)).2 Bd hBd)

end EulerBlowup.Ring.Tower
