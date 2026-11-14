/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Evolution.LocalStep
import EulerBlowup.Evolution.Repack.Phases
import EulerBlowup.StageStep.GrowthTailRing.DressedCoeffs
import EulerBlowup.Tower.BaseRun.Drive.CrossingWindow
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.Nodes
public import EulerBlowup.Tower.BaseRun.StepFacts
import CAS.CEGA

/-!
# The local step of a base run

We define the tolerance `baseStepEpsEll` and the node radius `baseStepRhoDen` of the base step
facts. From a partial base run with the step facts at `t₀` there is a tower that agrees with it up
to `t₀` and extends it (`base_local_step_ring_aux_main`), after classifying the phase of `t₀`
(`base_local_step_ring_aux_phase`). Along a partial base run the base step facts hold
(`base_extend_ring_s_bx_1_aux_SF`), with its clock and scalars fixed by the prefix.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- The tolerance `ε_ℓ` of the base step facts, chosen from `base_stepFacts_ring`. -/
@[expose]
noncomputable def baseStepEpsEll {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (N₀ A₀ : ℝ) : ℝ :=
  Classical.choose (base_stepFacts_ring Pr Cg b K hK χ₀ hχ η hη hηb N₀ A₀)

/-- The node radius `ρ` of the base step facts, chosen from `base_stepFacts_ring` for the slope
bound `B_d`, the stretching and phase budgets and the base parameters. -/
@[expose]
noncomputable def baseStepRhoDen {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ) (b : RingBaseParams g)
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
      ((Classical.choose_spec (base_stepFacts_ring Pr Cg b K hK χ₀ hχ η hη hηb N₀ A₀)).2 Bd hBd)).2
    Kμ hKμ hKμ1 Kφ hKφ hKφ1 b₀ hN0 hA0)

/-- Phase classification of a time `t₀` of a run: before the manoeuvre with slope below the entry
value, in the manoeuvre before the crossing, on the over-tilt segment, or after the landing. -/
private theorem base_local_step_ring_aux_phase {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : Evolution.StepConsts k) (t₀ η : ℝ) (hη : 0 < η)
    (ht₀ : T.pl.t k ≤ t₀)
    (hroom : t₀ + η < Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hSF : Evolution.StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hms : T'.pl.manStart (k + 1) ≤ t₀)
    (hdich : (∀ t' ∈ Icc (T.pl.t k) t₀,
      inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0) →
      0 < T'.pl.psi0 (k + 1) → T'.pl.psi0 (k + 1) < Real.pi / 2 → 0 < T'.pl.varpiS k →
      (∀ s' ∈ Icc 0 (T'.pl.slow k t₀),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) ∨
      (∃ sv : ℝ, Evolution.Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t₀)) :
    ∃ pd : Evolution.Tower.PhaseData, pd.InBox Γ.box ∧ 1 ≤ Evolution.Tower.svOf pd ∧
    Evolution.PhaseConsistent T' k c t₀ η Γ.box pd ∧ 0 < pd.varpi ∧
      0 < pd.psi0 ∧ pd.psi0 < Real.pi / 2 ∧ pd.manStart ≤ pd.tCross ∧
      (pd.tCross ≤ t₀ → ∃ sv : ℝ, Evolution.Crossed T' k sv ∧ pd.tCross = T'.pl.ofSlow k sv ∧
        Evolution.Tower.svOf pd = sv) ∧
      ((t₀ + η < pd.manStart ∧ t₀ < T'.pl.manStart (k + 1) ∧
          T'.pl.childC k t₀ < Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∨
        (pd.manStart ≤ t₀ ∧ t₀ + η < pd.tCross ∧ T'.pl.manStart (k + 1) ≤ t₀ ∧
          overTilt pd.psi0 (flatControl (Evolution.Tower.slowOf pd t₀)) (T'.pl.childC k t₀) < 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ < pd.tCross + pd.D / pd.varpi) ∨
        (pd.tCross + pd.D / pd.varpi ≤ t₀)) := by
  have hOK := hSF.boxOK
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k := hSF.tmono
  have hstpos : 0 < (T'.pl.P (k + 1)).steer := hSF.steer_pos
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hDpos : 0 < c.D := c.pos
  set B := Γ.box with hBdef
  set ms := T'.pl.manStart (k + 1) with hms_def
  have ht₀T : t₀ < B.Tera := by linarith
  have hψrun : 0 < T'.pl.psi0 (k + 1) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0
    exact mul_pos hstpos (Real.rpow_pos_of_pos (T'.pl.P (k + 1)).aPrev_pos _)
  have hϖnn : 0 ≤ T'.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψrun.le (Real.sqrt_nonneg _)
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.pl.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖnn; rw [hms_def]; linarith
  obtain ⟨hψlo, hψhi⟩ := hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ _ (mem_closedBall_self hSF.r_pos.le)
  set ψsw := (T'.pl.P (k + 1)).steer *
    (κc * Evolution.AgradOf (Evolution.frameOf T b k pn B.Tera)
      (Evolution.historyOf T T' b k pn B.Tera t₀)) ^
      (-(1 / 3 : ℝ)) with hψsw
  have hvlo : 0 < B.varpiLo := hOK.varpi
  have hivlo : 0 < 1 / B.varpiLo := one_div_pos.mpr hvlo
  have hW : ms ≤ t₀ := hms
  obtain ⟨hψb1, hψb2⟩ := hSF.psi0 hW
  obtain ⟨hϖb1, hϖb2⟩ := hSF.varpi hW
  have hms0 : 0 ≤ ms := hSF.manStart hW
  have hϖ : 0 < T'.pl.varpiS k := lt_of_lt_of_le hvlo hϖb1
  have hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [hOK.psiHi]
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
        s / T'.pl.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.pl.ofSlow k (T'.pl.slow k u) = u := by grind
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.pl.ofSlow k s ≤ T'.pl.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hlev : ∀ t' ∈ Icc (T.pl.t k) t₀,
      inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0 := by
    intro t' ht'
    have h := hSF.level t' ht' _ (mem_closedBall_self hSF.r_pos.le)
    have hr := Evolution.historyOf_reads T T' b k pn B.Tera t'
        (by unfold Tower.TowerData.tIn; simpa using ht'.1)
      (by unfold Tower.TowerData.tIn; exact hmono.trans ht'.1)
    rw [hr.2.2.1] at h
    exact (hOK.lev.trans h).ne'
  have hdich := hdich hlev hψrun hψ' hϖ
  have hTxb : B.Tera + 1 / T'.pl.varpiS k ≤ B.TcrossHi := by
    have : 1 / T'.pl.varpiS k ≤ 1 / B.varpiLo := one_div_le_one_div_of_le hvlo hϖb1
    linarith [hOK.Tx]
  by_cases hX : ∃ sv, Evolution.Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t₀
  · obtain ⟨sv, hcr, hsvle⟩ := hX
    have hcoast : 1 ≤ sv := hSF.svCoast sv hcr hsvle
    obtain ⟨ψref, pe, C, SD, h0, hder, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hW
    have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
        (∀ s ∈ Ico 0 sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s) < 1) ∧
        overTilt (T'.pl.psi0 (k + 1)) (flatControl sv') (C sv') = 1 ∧
        HasDerivWithinAt (fun s ↦ overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s)) σv
          (Iic sv') sv' ∧
        (∀ s, 0 ≤ s → pe s = T'.pl.psi0 (k + 1) * ReducedSystem.flatRealizedControl
          (T'.pl.psi0 (k + 1)) σv c.D sv' C s) ∧
        SD = sv' + c.D := hexc
    obtain ⟨sv', σv, hsv'0, hb', h1', hd', -, -⟩ := hexc'
    have hCC : ∀ s, 0 ≤ s → T'.pl.ofSlow k s ≤ t₀ → C s = T'.pl.childC k (T'.pl.ofSlow k s) := by
      grind
    have hsv_eq : sv' = sv := by
      rcases lt_trichotomy sv' sv with h | h | h
      · have a := hcr.2.1 sv' ⟨hsv'0.le, h⟩
        rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvle)] at a
        linarith [h1']
      · exact h
      · have a := hb' sv ⟨hcr.1.le, h⟩
        rw [hCC sv hcr.1.le hsvle] at a
        linarith [hcr.2.2]
    subst hsv_eq
    have hslope : HasDerivWithinAt (fun s ↦
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
        σv (Iic sv') sv' := by
      refine hd'.congr_of_eventuallyEq ?_ (by rw [← hCC sv' hsv'0.le hsvle])
      have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
      filter_upwards [hmem] with s hs
      rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvle)]
    obtain ⟨hσ1, hσ2⟩ := hSF.slope sv' σv hcr hsvle hslope
    have hsvOf : T'.pl.varpiS k * (T'.pl.ofSlow k sv' - ms) = sv' := by grind
    refine ⟨⟨T'.pl.psi0 (k + 1), T'.pl.varpiS k, ms, T'.pl.ofSlow k sv', σv, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', hofSlow_ge sv' hsv'0.le, fun _ ↦ ⟨sv', hcr, rfl, hsvOf⟩, ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩,
        ⟨hms0.trans (hofSlow_ge sv' hsv'0.le), by linarith [hOK.Tx]⟩, ⟨hσ1, hσ2⟩,
          hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.pl.varpiS k * (T'.pl.ofSlow k sv' - ms); rw [hsvOf]; exact hcoast
    · refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv₂ σv₂ hcr₂ hle₂ hder₂ ↦ ?_, fun h ↦ absurd (h sv' hcr) (not_lt.mpr hsvle)⟩
      have hsv₂ : sv' = sv₂ := Evolution.crossed_unique T' k hcr hcr₂
      subst hsv₂
      exact ⟨rfl, (uniqueDiffOn_Iic sv' sv' self_mem_Iic).eq_deriv _ hslope hder₂⟩
    · by_cases hV : t₀ < T'.pl.ofSlow k sv' + c.D / T'.pl.varpiS k
      · exact Or.inr (Or.inr (Or.inl ⟨hsvle, hV⟩))
      · exact Or.inr (Or.inr (Or.inr (not_lt.mp hV)))
  · push Not at hX
    have hivpos : 0 < 1 / T'.pl.varpiS k := one_div_pos.mpr hϖ
    have hβ : overTilt (T'.pl.psi0 (k + 1)) (flatControl (T'.pl.varpiS k * (t₀ - ms)))
        (T'.pl.childC k t₀) < 1 := by
      rcases hdich with hno | ⟨sv, hcr, hle⟩
      · have h := hno (T'.pl.slow k t₀)
            ⟨by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith), le_rfl⟩
        rw [hos, hslow_eq] at h
        exact h
      · exact absurd hle (not_le.mpr (hX sv hcr))
    refine ⟨⟨T'.pl.psi0 (k + 1), T'.pl.varpiS k, ms, B.Tera + 1 / T'.pl.varpiS k, B.sigLo, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', by change ms ≤ B.Tera + 1 / T'.pl.varpiS k; linarith,
      fun h ↦ absurd h (by change ¬ (B.Tera + 1 / T'.pl.varpiS k ≤ t₀); push Not; linarith), ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩, ⟨by linarith [hOK.T], hTxb⟩,
          ⟨le_rfl, hOK.sig⟩,
        hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.pl.varpiS k * (B.Tera + 1 / T'.pl.varpiS k - ms)
      have e : T'.pl.varpiS k * (B.Tera + 1 / T'.pl.varpiS k - ms) =
          T'.pl.varpiS k * (B.Tera - ms) + 1 := by
        rw [mul_sub, mul_add, mul_one_div_cancel hϖ.ne']; ring
      rw [e]
      have : 0 ≤ T'.pl.varpiS k * (B.Tera - ms) := mul_nonneg hϖ.le (by linarith)
      linarith
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv σv hcr hle _ ↦ absurd hle (not_le.mpr (hX sv hcr)),
        fun _ ↦ by change t₀ + η ≤ B.Tera + 1 / T'.pl.varpiS k; linarith⟩
    · refine Or.inr (Or.inl ⟨hW, by change t₀ + η < B.Tera + 1 / T'.pl.varpiS k; linarith, hW, ?_⟩)
      change overTilt (T'.pl.psi0 (k + 1)) (flatControl (T'.pl.varpiS k * (t₀ - ms)))
          (T'.pl.childC k t₀) < 1
      exact hβ

set_option maxHeartbeats 800000 in
-- 232454 heartbeats: 63 `linarith`, 4 `nlinarith`, 2 `grind`; 571-line proof, 21-line statement
/-- Local step of the base run: from a partial base run with the step facts at `t₀`, there is a
tower `T''` that agrees up to `t₀`, extends the run regularly by `δ'` (the full step or up to a
switch), keeps the base conditions and parameters, and parks new nodes at the centre. -/
theorem base_local_step_ring_aux_main (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (c : ControlMember flatScheme) (Γ : Evolution.StepConsts 0) :
    ∃ δ > 0, ∀ (T' : TowerData g b.kapC Pr) (t₀ ηs : ℝ), 0 < ηs → ηs ≤ δ → T₀.pl.manStart 1 ≤ t₀ →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₀ → T'.BaseOKRing Cg b →
      T'.RunRegular 0 t₀ → (∀ j, 2 ≤ j → ∀ t, T₀.pl.t 0 < t → t ≤ t₀ → T'.node j t = T'.xc t) →
      BaseStepFactsRing Kop χ₀ hχ T₀ T' b (T₀.pl.P 1) c t₀ Γ →
      Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
      ∃ (T'' : TowerData g b.kapC Pr) (δ' : ℝ), 0 < δ' ∧ δ' ≤ ηs ∧
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T'' 0 c (1 / 80)
          (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (t₀ + δ') ∧
        T''.BaseOKRing Cg b ∧
        T''.RunRegular 0 (t₀ + δ') ∧
        (∀ j, 2 ≤ j → ∀ t, T₀.pl.t 0 < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
        Evolution.RunsAgreeUpTo T'' T' 0 t₀ ∧ (δ' = ηs ∨ Evolution.SwitchAt T'' 0 c (t₀ + δ')) ∧
        t₀ + δ' ≤ T''.pl.t (0 + 1) ∧ T''.pl.P = T'.pl.P := by
  classical
  by_cases hOK : Evolution.FrameOK (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) b.kapC
      Γ.box.Tera Γ.R Γ.γ Γ.c
      Γ.r₀ ∧ Γ.box.Valid ∧ 0 < Γ.r ∧ 0 ≤ Γ.RJ ∧ 0 < Γ.ρJ
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro T' t₀ ηs hηpos hηδ hms0 hrun0 hB' hreg hfree hSF hRA
    have ht₀ : T₀.pl.t 0 ≤ t₀ := by rw [hT₀.t_zero]; exact hT₀.manStart_pos.le.trans hms0
    have hRJ : 0 ≤ Γ.RJ := by
      have h := (hSF.gradJ (T₀.pl.t 0) ⟨le_rfl, ht₀⟩ ⟨0, by omega⟩).1
      linarith [(norm_nonneg _).trans h, hSF.ρ_pos]
    exact absurd ⟨hSF.frameOK, hSF.boxOK, hSF.r_pos, hRJ, hSF.ρJ_pos⟩ hOK
  obtain ⟨hFr, hbox, hr, hRJ, hρJ⟩ := hOK
  set F := Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera with hFdef
  set ops := Evolution.recipeOps g Pr b.kapC χ₀ hχ with hopsdef
  obtain ⟨Lg, Mg, hL, hM, hfield⟩ :=
    Evolution.local_step_aux_field Kop hK χ₀ hχ T₀ b 0 (T₀.pl.P 1) Γ hFr hbox
      hFr.R_nonneg hFr.c_pos hRJ
  obtain ⟨LφU, MφU, -, -, hregU⟩ :=
    Evolution.lawU_reg F Γ.box hbox Γ.R Γ.γ Γ.c Γ.r₀ hFr.R_nonneg hFr.c_pos hRJ
  obtain ⟨ΛJ, hΛJ0, htlip⟩ :=
    Evolution.tower_J_tlip F Kop Pr b.kapC ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr Γ.Mυ
  refine ⟨min (min (Γ.r / (Mg + 1)) (min (1 / (2 * (Lg + 1))) (Γ.r / 2)))
      (Γ.ρJ / ((ΛJ + 1) * (Mg + 2))), by positivity, ?_⟩
  intro T' t₀ ηs hηpos hηδ hms0 hrun0 hB' hreg hfree hSF hRA
  have ht₀ : T₀.pl.t 0 ≤ t₀ := by rw [hT₀.t_zero]; exact hT₀.manStart_pos.le.trans hms0
  have hBT : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (T₀.pl.P 1).β
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₀ := by
    rw [hT₀.beta1]; exact hrun0
  have hms1T : T'.pl.manStart (0 + 1) ≤ t₀ := by
    have h1 := hB'.manStart1
    have h2 := hBT.manStart1
    have hb : T'.pl.base = T₀.pl.base := hrun.1.pl.base
    change T'.pl.manStart 1 ≤ t₀
    rw [h1, hb, ← h2]; exact hms0
  have hman : t₀ < T'.pl.manStart (0 + 1) → t₀ + ηs ≤ T'.pl.manStart (0 + 1) :=
    fun h ↦ absurd h (not_lt.2 hms1T)
  have ht₀pos' : 0 < t₀ := hT₀.manStart_pos.trans_le hms0
  have hfirst : t₀ = T₀.pl.t 0 →
      T₀.SelfRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop 0 := fun h ↦
    absurd h (by rw [hT₀.t_zero]; exact ht₀pos'.ne')
  have hpre : Evolution.SolvesStagePre Kop χ₀ hχ T₀ T' b 0 (T₀.pl.P 1) c t₀ Γ :=
    Evolution.run_solvesStagePre Cg Kop hK χ₀ hχ η T₀ T' b hηb 0 (T₀.pl.P 1) c t₀ Γ hrun hB' hSF
      (fun t ht i ↦ lt_of_le_of_lt (hSF.gradJ t ht i).2 (by linarith [hSF.ρ_pos]))
  have hwfc : ∀ s ∈ Ioo (T₀.pl.t 0) t₀, (T'.nbg (0 + 1) s).WellFormed ∧
      (1 ≤ 0 → (T'.nbg 0 s).WellFormed) := by
    intro s hs
    have hsm : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₀) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdiff : DifferentiableAt ℝ T'.pl.ψ s :=
      (hsm.differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds (by rw [hT₀.t_zero] at hs; exact hs.1) hs.2)
    have hmono : MonotoneOn T₀.pl.t {i | i ≤ 0} := fun i hi j hj _ ↦ by grind
    have h0 : 0 ≤ T₀.pl.tIn 1 := by
      change 0 ≤ T₀.pl.t (1 - 1); rw [show (1 : ℕ) - 1 = 0 from rfl, hT₀.t_zero]
    have hrunS := Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₀ s hrun hmono h0
        ⟨hs.1.le, hs.2.le⟩ hdiff
    have hregS : T'.RunRegular 0 s := by
      have hI : ∀ a : ℝ, Icc a s ⊆ Icc a t₀ := fun a ↦ Icc_subset_Icc_right hs.2.le
      exact
        { uL := fun m hm ↦ (hreg.uL m hm).mono fun z hz ↦ ⟨hI _ hz.1, hz.2⟩
          omL := fun m hm ↦ (hreg.omL m hm).mono (Set.prod_mono (hI _) le_rfl)
          thL := fun m hm ↦ (hreg.thL m hm).mono (Set.prod_mono (hI _) le_rfl)
          vSt := hreg.vSt.mono fun z hz ↦ ⟨hI _ hz.1, hz.2⟩
          omSt := hreg.omSt.mono (Set.prod_mono (hI _) le_rfl)
          gamBar := hreg.gamBar
          site := hreg.site.mono (hI _)
          siteOK := fun u hu ↦ hreg.siteOK u (hI _ hu)
          nodes := fun m hm ↦ (hreg.nodes m hm).mono (hI _)
          nodesOK := fun m hm u hu ↦ hreg.nodesOK m hm u (hI _ hu)
          xi := fun m h1 hm ↦ (hreg.xi m h1 hm).mono (hI _)
          tIn_nonneg := hreg.tIn_nonneg
          tIn_mono := hreg.tIn_mono
          t_next := hreg.t_next
          adm := fun m hm t ht ↦ hreg.adm m hm t (hI _ ht)
          admSt := fun t ht ↦ hreg.admSt t (hI _ ht)
          X2 := fun m h1 hm ↦ (hreg.X2 m h1 hm).mono fun z hz ↦ hI _ hz }
    have hnbg := Tower.nbg_regular_along_run g b.kapC Pr Kop hK χ₀ hχ η b T₀ T' 0 c (T₀.pl.P 1).β
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s hrunS hregS
    have htIn1 : T'.pl.tIn (0 + 1) = T₀.pl.t 0 := by
      change T'.pl.t (0 + 1 - 1) =
          _; rw [show 0 + 1 - 1 = 0 from rfl]; exact (hrun.1.pl.times 0 le_rfl).1
    exact ⟨(hnbg (0 + 1) (by omega) le_rfl (by rw [htIn1]; exact hs.1)).1,
        fun h ↦ absurd h (by omega)⟩
  have hclampP : ∀ sv σv : ℝ, Evolution.Crossed T' 0 sv → Evolution.CrossSlope T' 0 sv σv →
      T'.pl.ofSlow 0 sv ≤ t₀ →
      Evolution.ClampsInactive (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) Kop Pr b.kapC
        (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
        (Evolution.phaseDataOf T' 0 sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
        (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Γ.box.Tera) (Evolution.rateHist T')
          (T'.pl.ofSlow 0 sv) t₀ := by
    intro sv σv hcr hsl hle t ht
    have hBOK := hSF.boxOK
    have hψ : 0 < T'.pl.psi0 (0 + 1) := hBOK.psi.trans_le hSF.psi_box.1
    have hϖ0 : 0 ≤ T'.pl.varpiS 0 := by
      unfold Tower.TowerData.varpiS; exact mul_nonneg hψ.le (Real.sqrt_nonneg _)
    have hofs : T'.pl.manStart (0 + 1) ≤ T'.pl.ofSlow 0 sv := by
      unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hcr.1.le hϖ0)
    have hms : T'.pl.manStart (0 + 1) ≤ t₀ := hofs.trans hle
    have ht₁ : t₀ ≤ Γ.box.Tera := by linarith [hSF.room, hSF.r_pos]
    have hTx : Γ.box.Tera ≤ Γ.box.TcrossHi :=
      (le_add_of_nonneg_right (div_nonneg zero_le_one hBOK.varpi.le)).trans hBOK.Tx
    have hm0 : 0 ≤ T'.pl.manStart (0 + 1) := hSF.manStart hms
    have hin : (Evolution.phaseDataOf T' 0 sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor).InBox
        Γ.box :=
      ⟨hSF.psi_box, hSF.varpi hms, ⟨hm0, hms.trans ht₁⟩,
        ⟨hm0.trans hofs, hle.trans (ht₁.trans hTx)⟩,
        hSF.slope sv σv hcr hle hsl, hSF.D, rfl, rfl, rfl⟩
    have htkm : T₀.pl.t 0 < T'.pl.manStart (0 + 1) := hrun.2.2.2.2.1
    have ht' : t ∈ Icc (T₀.pl.t 0) t₀ := ⟨(htkm.le.trans hofs).trans ht.1, ht.2⟩
    refine ⟨fun i ↦ ⟨lt_of_le_of_lt (hSF.gradJ t ht' i).1 (by linarith [hSF.ρ_pos]),
        lt_of_le_of_lt (hSF.gradJ t ht' i).2 (by linarith [hSF.ρ_pos])⟩, ?_⟩
    have hz : Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Γ.box.Tera t ∈
        closedBall (Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Γ.box.Tera t) Γ.r :=
      mem_closedBall_self hSF.r_pos.le
    have hden :=
      hSF.den t ht' _ hz _ hin (Evolution.Tower.slowOf
          (Evolution.phaseDataOf T' 0 sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) t)
    have hsig := hSF.sigW_ok t ht' _ hz
    have h1 := (abs_le.1 hden).2
    change 1 / 2 < _
    linarith
  have hpost : Evolution.SolvesStagePost Kop χ₀ hχ T₀ T' b 0 (T₀.pl.P 1) c t₀ Γ :=
    Evolution.run_solvesStagePost Kop hK χ₀ hχ η Cg T₀ T' b hηb 0 (T₀.pl.P 1) c t₀ Γ hrun hB' hSF
      hwfc hclampP
  set Z := Evolution.historyOf T₀ T' b 0 (T₀.pl.P 1) Γ.box.Tera with hZdef
  have hSFc : Evolution.StepFactsCore Kop χ₀ hχ T₀ T' b 0 (T₀.pl.P 1) c t₀ Γ := hSF
  have hcwOK : Evolution.CentreWeightOK (Tower.TowerData.cwt T') := Evolution.cwt_centreWeightOK T'
  have hϖ0 : 0 ≤ T'.pl.varpiS 0 := by
    unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
    exact mul_nonneg (mul_nonneg hSF.steer_pos.le
        (Real.rpow_nonneg (T'.pl.P (0 + 1)).aPrev_pos.le _)) (Real.sqrt_nonneg _)
  have hηδ₀ : ηs ≤ min (Γ.r / (Mg + 1)) (min (1 / (2 * (Lg + 1))) (Γ.r / 2)) :=
    hηδ.trans (min_le_left _ _)
  have hη4 : ηs ≤ Γ.ρJ / ((ΛJ + 1) * (Mg + 2)) := hηδ.trans (min_le_right _ _)
  have hη1 : ηs ≤ Γ.r / (Mg + 1) := hηδ₀.trans (min_le_left _ _)
  have hη2 : ηs ≤ 1 / (2 * (Lg + 1)) := hηδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : ηs ≤ Γ.r / 2 := hηδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηρ : ηs ≤ Γ.ρJ := hη4.trans (div_le_self hρJ.le (by nlinarith))
  have hηΛ : ΛJ * ((Mg + 1) * ηs) ≤ Γ.ρJ := by
    have h1 : ΛJ * ((Mg + 1) * ηs) ≤ (ΛJ + 1) * (Mg + 2) * ηs := by nlinarith [hηpos.le]
    have h2 : (ΛJ + 1) * (Mg + 2) * ηs ≤ Γ.ρJ := by
      have := mul_le_mul_of_nonneg_left hη4 (by positivity : (0 : ℝ) ≤ (ΛJ + 1) * (Mg + 2))
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact h1.trans h2
  have hηM : Mg * ηs ≤ Γ.r := by
    have h1 : Mg * ηs ≤ Mg * (Γ.r / (Mg + 1)) := mul_le_mul_of_nonneg_left hη1 hM
    have h2 : Mg * (Γ.r / (Mg + 1)) ≤ Γ.r := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    exact h1.trans h2
  have hηL : Lg * ηs < 1 := by
    have h1 : Lg * ηs ≤ Lg * (1 / (2 * (Lg + 1))) := mul_le_mul_of_nonneg_left hη2 hL
    have h2 : Lg * (1 / (2 * (Lg + 1))) < 1 := by grind
    exact h1.trans_lt h2
  have hroom : t₀ + ηs < Γ.box.Tera := by linarith [hSF.room]
  have hroom' : t₀ + ηs ≤ Γ.box.Tera := hroom.le
  have ht0 : 0 ≤ t₀ := hSF.tk_nonneg.trans ht₀
  have htk0 : 0 ≤ T₀.pl.t 0 := hSF.tk_nonneg
  have hFtIn : ∀ j, j ≤ 0 + 1 → F.tIn j = T₀.pl.tIn j := fun j hj ↦ by
    change T₀.pl.tIn (min j (0 + 1)) = T₀.pl.tIn j; rw [min_eq_left hj]
  have htInF : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ T₀.pl.t 0 := fun m hm ↦ by
    have hm' : m ≤ 0 + 1 := hm
    have h1 := hFr.tIn_mono m (0 + 1) hm'
    rw [hFtIn (0 + 1) le_rfl, show T₀.pl.tIn (0 + 1) = T₀.pl.t 0 from by rfl] at h1
    exact h1
  have htInF' : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t₀ := fun m hm ↦ (htInF m hm).trans ht₀
  have hmemZ : ∀ s ∈ Icc 0 t₀, Z s ∈ Evolution.Region F Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun s hs ↦ hSF.mem s hs (mem_closedBall_self hr.le)
  obtain ⟨pd, hpd, hsv, hcons, hϖ, hψ0, hψ1, hmc, hcrossW, hcase⟩ :=
    Tower.base_local_step_ring_aux_phase Kop hK χ₀ hχ η T₀ T' b 0 (T₀.pl.P 1) c Γ t₀ ηs hηpos ht₀
      hroom hrun hSF hms1T
      (fun hlev hψ hψ' hϖ ↦ Tower.base_cross_dichotomy_ring b Kop hK χ₀ hχ η T₀ T' c _ t₀ hrun
        (by rw [hT₀.t_zero]) hψ hψ' hϖ t₀ ⟨hms1T, le_rfl⟩ hlev)
  have hφU := hregU pd hpd hsv
  have hmanb : pd.tCross ≤ t₀ → T'.pl.manStart (0 + 1) ≤ t₀ := fun htc ↦ by linarith
  have hregion0 : ∀ t ∈ Icc (T₀.pl.t 0) t₀, Z t ∈ Evolution.Region F Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun t ht ↦ hmemZ t ⟨htk0.trans ht.1, ht.2⟩
  have htrajZ : ∀ t ∈ Icc (T₀.pl.t 0) t₀,
      (Evolution.Tower.slowOf pd t < Evolution.Tower.svOf pd ∧ Evolution.parentXi F (Z t) ≠ 0) ∨
      (pd.levFloor < Evolution.level F (Z t) ∧ pd.Cfloor < Evolution.Cof F pd.psi0 (Z t) ∧
        Evolution.Cof F pd.psi0 (Z t) < pd.Chi) := by
    intro t ht
    rcases lt_or_ge t pd.tCross with hlt | hge
    · left
      refine ⟨?_, Evolution.local_step_aux_parentXi_ne F _ _ _ _ hFr.c_pos _ (hregion0 t ht)⟩
      unfold BoussinesqBlowup.Evolution.Tower.slowOf BoussinesqBlowup.Evolution.Tower.svOf
      exact mul_lt_mul_of_pos_left (by linarith) hϖ
    · right
      have htc0 : pd.tCross ≤ t₀ := hge.trans ht.2
      obtain ⟨sv, hcr, htceq, -⟩ := hcrossW htc0
      have hms := hmanb htc0
      rw [hcons.psi0 hms, hcons.clamps.1, hcons.clamps.2.1, hcons.clamps.2.2]
      have hs : t ∈ Icc (T'.pl.ofSlow 0 sv) t₀ := ⟨htceq ▸ hge, ht.2⟩
      have hz : Z t ∈ closedBall (Z t) Γ.r := mem_closedBall_self hr.le
      exact ⟨hSF.level t ht _ hz, hSF.reads sv hcr (htceq ▸ htc0) t hs _ hz⟩
  have hclampZ : Evolution.ClampsInactive F Kop Pr b.kapC ops pd Γ.RJ Z (Evolution.rateHist T')
      (T₀.pl.t 0) t₀ := by
    intro t ht
    refine ⟨fun i ↦ ⟨by linarith [(hSF.gradJ t ht i).1, hSF.ρ_pos],
        by linarith [(hSF.gradJ t ht i).2, hSF.ρ_pos]⟩, ?_⟩
    have h := hSF.den t ht (Z t) (mem_closedBall_self hr.le) pd hpd (Evolution.Tower.slowOf pd t)
    have h' := (abs_le.mp h).2
    have h2 := hSF.sigW_ok t ht (Z t) (mem_closedBall_self hr.le)
    linarith
  have hcompat : Evolution.rateHist T' t₀ =
      Evolution.rateMap F Kop Pr b.kapC ops (Evolution.lawU F pd Γ.RJ) Z
        (Evolution.rateHist T') t₀ :=
    Evolution.local_step_aux_lawIdent Cg Kop hK χ₀ hχ η T₀ T' b hηb 0 (T₀.pl.P 1) c Γ
      t₀ ηs hηpos ht₀
      hroom' hrun hB' hSFc pd hpd hsv hcons hpre hpost
      hclampZ htrajZ t₀ ⟨ht₀, le_rfl⟩
  have hVF := hfield (Tower.TowerData.cwt T') hcwOK pd hpd hsv t₀ (t₀ + ηs) Z
      (Evolution.rateHist T') ht0
      (by linarith) hroom'
    hSF.cont hmemZ hSF.histOK hcompat
  obtain ⟨f, hadm, hball, hode⟩ :=
    Evolution.local_step_aux_solve Kop χ₀ hχ T₀ T' b 0 (T₀.pl.P 1) c Γ t₀ ηs Lg Mg hL
      hM hηpos hηM hηL
      ht₀ hSFc pd hVF
  set υf : ℝ → ℝ := Evolution.rateOf F Kop Pr b.kapC ops (Evolution.lawU F pd Γ.RJ) t₀
      (Evolution.rateHist T') f with hυfdef
  obtain ⟨hυfc, hυfh, hυff⟩ :=
    Evolution.rate_spec F Kop Pr b.kapC ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr LφU MφU
        (Evolution.lawU F pd Γ.RJ) hφU
    t₀ (t₀ + ηs) Z f (Evolution.rateHist T') ht0 (by linarith) hroom' hSF.cont hmemZ
      hSF.histOK hcompat hadm
  have hυfb : ∀ s ∈ Icc 0 (t₀ + ηs), |υf s| ≤ Γ.Mυ := by
    have hhist : ∀ s ∈ Icc 0 t₀, |υf s| ≤ Γ.Mυ - 1 := fun s hs ↦ by
      rw [show υf s = Evolution.rateHist T' s from hυfh s hs]; linarith [hSF.hist_rate s hs]
    by_contra hbad
    push Not at hbad
    obtain ⟨s₁, hs₁, hs₁b⟩ := hbad
    have hs₁t : t₀ < s₁ := by
      by_contra hle
      have := hhist s₁ ⟨hs₁.1, le_of_not_gt hle⟩
      linarith
    set Bad : Set ℝ := {s | s ∈ Icc t₀ (t₀ + ηs) ∧ Γ.Mυ < |υf s|} with hBad
    have hs₁B : s₁ ∈ Bad := ⟨⟨hs₁t.le, hs₁.2⟩, hs₁b⟩
    have hBne : Bad.Nonempty := ⟨s₁, hs₁B⟩
    have hBbdd : BddBelow Bad := ⟨t₀, fun s hs ↦ hs.1.1⟩
    set σ := sInf Bad with hσ
    have hσt₀ : t₀ ≤ σ := le_csInf hBne fun s hs ↦ hs.1.1
    have hσs₁ : σ ≤ s₁ := csInf_le hBbdd hs₁B
    have hσT₀ : σ ≤ t₀ + ηs := hσs₁.trans hs₁.2
    have hgood : ∀ u ∈ Icc 0 (t₀ + ηs), u < σ → |υf u| ≤ Γ.Mυ := by
      intro u hu hlt
      by_contra h
      push Not at h
      have hut : t₀ ≤ u := by
        by_contra hle
        have := hhist u ⟨hu.1, le_of_not_ge hle⟩
        linarith
      exact absurd (csInf_le hBbdd ⟨⟨hut, hu.2⟩, h⟩) (not_le.2 hlt)
    have hgc : ContinuousOn (fun u ↦ |υf u|) (Icc 0 (t₀ + ηs)) :=
      continuous_abs.comp_continuousOn hυfc
    have hσgood : |υf σ| ≤ Γ.Mυ := by
      rcases eq_or_lt_of_le hσt₀ with h | h
      · rw [← h]; linarith [hhist t₀ ⟨ht0, le_rfl⟩]
      · have hcw : ContinuousWithinAt (fun u ↦ |υf u|) (Ioo t₀ σ) σ :=
          (hgc σ ⟨ht0.trans hσt₀, hσT₀⟩).mono fun u hu ↦ ⟨ht0.trans hu.1.le, hu.2.le.trans hσT₀⟩
        rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT h] at hcw
        refine le_of_tendsto hcw ?_
        have hmem : Ioo t₀ σ ∈ 𝓝[<] σ := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT h]; exact self_mem_nhdsWithin
        filter_upwards [hmem] with u hu
        exact hgood u ⟨ht0.trans hu.1.le, hu.2.le.trans hσT₀⟩ hu.2
    have hall : ∀ u ∈ Icc 0 σ, |υf u| ≤ Γ.Mυ := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with h | h
      · rw [h]; exact hσgood
      · exact hgood u ⟨hu.1, h.le.trans hσT₀⟩ h
    have hadmσ : Kit.VolterraAdm 0 t₀ σ Z (Evolution.Region F Γ.R Γ.γ Γ.c Γ.r₀) f :=
      ⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right hσT₀), fun s hs ↦
        hadm.mem s ⟨hs.1, hs.2.trans hσT₀⟩⟩
    have hmove : ∀ t ∈ Icc t₀ (t₀ + ηs), ‖f t - f t₀‖ ≤ Mg * (t - t₀) :=
      norm_image_sub_le_of_norm_deriv_le_segment' hode fun t ht ↦
        hVF.bounded f hadm t ⟨ht.1, ht.2.le⟩
    obtain ⟨-, -, hgr0⟩ := Evolution.tower_causal F Kop Pr b.kapC ops Γ.box.Tera Γ.R Γ.γ
        Γ.c Γ.r₀ hFr Z f
        (Evolution.rateHist T') υf t₀
      (fun s hs ↦ (hadm.hist s hs).symm) (fun s hs ↦ (hυfh s hs).symm)
    obtain ⟨hJ0, hD0⟩ := hgr0 t₀ ⟨ht0, le_rfl⟩ fun m hm ↦ (htInF m hm).trans ht₀
    have hprox := htlip t₀ σ Z f (Evolution.rateHist T') υf ht0 hσt₀
        (hσT₀.trans hroom') hSF.cont hmemZ
        hSF.histOK hadmσ
      (hυfc.mono (Icc_subset_Icc_right hσT₀)) hυfh hall
    have hstrict : ∀ t ∈ Icc t₀ σ, |υf t| ≤ Γ.Mυ - 1 := by
      intro t ht
      have ht' : t ∈ Icc t₀ (t₀ + ηs) := ⟨ht.1, ht.2.trans hσT₀⟩
      rw [show υf t = Evolution.rateMap F Kop Pr b.kapC ops (Evolution.lawU F pd Γ.RJ) f
          υf t from hυff t ht']
      refine Evolution.local_step_law_rate Cg Kop hK χ₀ hχ η T₀ T' b hηb 0 (T₀.pl.P 1) c Γ
          t₀ ηs hηpos ht₀
          hroom' hrun hB' hSFc pd hpd hsv hcons hpre hpost
        hclampZ htrajZ σ f υf hσt₀ (hσT₀.trans hroom') hadmσ t ht
        (by linarith [ht'.2]) (hball t ht') fun i ↦ ?_
      have hb := hprox i t₀ ⟨le_rfl, hσt₀⟩ t ht
      have hsmall : ΛJ * (|t - t₀| + ‖f t - f t₀‖) ≤ Γ.ρJ := by
        rw [abs_of_nonneg (show 0 ≤ t - t₀ by linarith [ht.1])]
        have h1 : t - t₀ + ‖f t - f t₀‖ ≤ (Mg + 1) * ηs := by
          have := hmove t ht'
          nlinarith [ht'.2, ht.1, hM]
        exact (mul_le_mul_of_nonneg_left h1 hΛJ0).trans hηΛ
      rw [hJ0, hD0]
      exact ⟨hb.1.trans hsmall, hb.2.trans hsmall⟩
    have hσstrict : |υf σ| ≤ Γ.Mυ - 1 := hstrict σ ⟨hσt₀, le_rfl⟩
    have hcσ := hgc σ ⟨ht0.trans hσt₀, hσT₀⟩
    have hev : ∀ᶠ u in 𝓝[Icc 0 (t₀ + ηs)] σ, |υf u| < Γ.Mυ :=
      hcσ (Iio_mem_nhds (by linarith : |υf σ| < Γ.Mυ))
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    have hlt : sInf Bad < σ + δ := by linarith
    obtain ⟨b', hb'B, hb'lt⟩ := exists_lt_of_csInf_lt hBne hlt
    have hb'ge : σ ≤ b' := csInf_le hBbdd hb'B
    have hb'near : dist b' σ < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have := hδball hb'near ⟨ht0.trans hb'B.1.1, hb'B.1.2⟩
    exact absurd hb'B.2 (not_lt.2 this.le)
  have hlevf : ∀ t ∈ Icc t₀ (t₀ + ηs), Γ.box.levFloor < Evolution.level F (f t) := fun t ht ↦
    hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
  have hlevne : ∀ t ∈ Icc t₀ (t₀ + ηs), Evolution.level F (f t) ≠ 0 :=
    fun t ht ↦ (hbox.lev.trans (hlevf t ht)).ne'
  have hfcont : ContinuousOn f (Icc t₀ (t₀ + ηs)) := hadm.cont.mono (Icc_subset_Icc_left ht0)
  have hregion : ∀ t ∈ Icc (T₀.pl.t 0) (t₀ + ηs), f t ∈ Evolution.Region F Γ.R Γ.γ Γ.c Γ.r₀ := by
    intro t ht
    rcases le_or_gt t t₀ with h | h
    · rw [hadm.hist t ⟨htk0.trans ht.1, h⟩]; exact hmemZ t ⟨htk0.trans ht.1, h⟩
    · exact hadm.mem t ⟨h.le, ht.2⟩
  have htraj : ∀ t ∈ Icc (T₀.pl.t 0) (t₀ + ηs),
      (Evolution.Tower.slowOf pd t < Evolution.Tower.svOf pd ∧ Evolution.parentXi F (f t) ≠ 0) ∨
      (pd.levFloor < Evolution.level F (f t) ∧ pd.Cfloor < Evolution.Cof F pd.psi0 (f t) ∧
        Evolution.Cof F pd.psi0 (f t) < pd.Chi) := by
    intro t ht
    rcases lt_or_ge t pd.tCross with hlt | hge
    · left
      refine ⟨?_, Evolution.local_step_aux_parentXi_ne F _ _ _ _ hFr.c_pos _ (hregion t ht)⟩
      unfold BoussinesqBlowup.Evolution.Tower.slowOf BoussinesqBlowup.Evolution.Tower.svOf
      exact mul_lt_mul_of_pos_left (by linarith) hϖ
    · right
      have htc0 : pd.tCross ≤ t₀ := by
        rcases hcase with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h3, -⟩ | h4
        · linarith [ht.2, hmc]
        · linarith [ht.2]
        · exact h3
        · have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
          linarith
      obtain ⟨sv, hcr, htceq, -⟩ := hcrossW htc0
      have hms := hmanb htc0
      rw [hcons.psi0 hms, hcons.clamps.1, hcons.clamps.2.1, hcons.clamps.2.2]
      rcases le_or_gt t t₀ with h | h
      · have hs : t ∈ Icc (T'.pl.ofSlow 0 sv) t₀ := ⟨htceq ▸ hge, h⟩
        have hz : f t ∈ closedBall (Z t) Γ.r := by
          rw [hadm.hist t ⟨htk0.trans ht.1, h⟩]; exact mem_closedBall_self hr.le
        exact ⟨hSF.level t ⟨ht.1, h⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t hs _ hz⟩
      · have hs : t₀ ∈ Icc (T'.pl.ofSlow 0 sv) t₀ := ⟨htceq ▸ htc0, le_rfl⟩
        have hz := hball t ⟨h.le, ht.2⟩
        exact ⟨hSF.level t₀ ⟨ht₀, le_rfl⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t₀ hs _ hz⟩
  have hclamp : Evolution.ClampsInactive F Kop Pr b.kapC ops pd Γ.RJ f υf (T₀.pl.t 0)
      (t₀ + ηs) := by
    intro t ht
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases le_or_gt t t₀ with h | h
      · have ht' : 0 ≤ t := htk0.trans ht.1
        obtain ⟨-, -, hgr⟩ := Evolution.tower_causal F Kop Pr b.kapC ops Γ.box.Tera Γ.R
            Γ.γ Γ.c Γ.r₀ hFr f
            Z υf (Evolution.rateHist T') t
          (fun s hs ↦ hadm.hist s ⟨hs.1, hs.2.trans h⟩) (fun s hs ↦ hυfh s ⟨hs.1, hs.2.trans h⟩)
        obtain ⟨hJ, hD⟩ := hgr t ⟨ht', le_rfl⟩ (fun m hm ↦ (htInF m hm).trans ht.1)
        rw [hJ, hD]
        exact (hclampZ t ⟨ht.1, h⟩).1 i
      · exact hSF.gradBound t₀ (t₀ + ηs) Z f (Evolution.rateHist T') υf ht0 (by linarith)
            hroom' hSF.cont
            hmemZ hSF.histOK hadm hυfc hυfh hυfb
          i t ⟨h.le, ht.2⟩
    · have hz : f t ∈ closedBall (Z (min t t₀)) Γ.r := by
        rcases le_or_gt t t₀ with h | h
        · rw [min_eq_left h, hadm.hist t ⟨htk0.trans ht.1, h⟩]; exact mem_closedBall_self hr.le
        · rw [min_eq_right h.le]; exact hball t ⟨h.le, ht.2⟩
      have h := hSF.den (min t t₀) ⟨le_min ht.1 ht₀, min_le_right _ _⟩ (f t) hz pd hpd
          (Evolution.Tower.slowOf pd t)
      have h' := (abs_le.mp h).2
      have h2 := hSF.sigW_ok (min t t₀) ⟨le_min ht.1 ht₀, min_le_right _ _⟩ (f t) hz
      linarith
  have ht₀pos : 0 < t₀ := hT₀.manStart_pos.trans_le hms0
  have hjoin : t₀ = T₀.pl.t 0 → ∃ ε > 0, T₀.pl.t 0 + ε ≤ t₀ + ηs ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (T₀.pl.t 0 + ε)) ∧
      ContDiffOn ℝ ∞ (Evolution.xcOf F f) (Icc 0 (T₀.pl.t 0 + ε)) ∧
      ContDiffOn ℝ ∞ (Evolution.cOf F f) (Icc 0 (T₀.pl.t 0 + ε)) := by
    intro heq
    exact absurd heq (by rw [hT₀.t_zero]; exact ht₀pos.ne')
  have hsm := Evolution.local_step_aux_smooth Cg Kop hK χ₀ hχ η T₀ T' b hηb 0 (T₀.pl.P 1)
      c Γ t₀ ηs hηpos
      ht₀ hroom' hrun hB' hreg hSFc ht₀pos hpre hpost pd hpd hsv hcons f hadm hode
      hjoin hclamp htraj
  have hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + ηs)) := hsm.1.ψ
  have hread0 : Evolution.Cof F (T'.pl.psi0 (0 + 1)) (f t₀) = T'.pl.childC 0 t₀ := by
    rw [hadm.hist t₀ ⟨ht0, le_rfl⟩]
    have hs : T₀.pl.tIn (0 + 1) ≤ t₀ := by change T₀.pl.t (0 + 1 - 1) ≤ t₀; simpa using ht₀
    have hs' : T₀.pl.tIn 0 ≤ t₀ := by change T₀.pl.t (0 - 1) ≤ t₀; exact hSF.tmono.trans ht₀
    exact (Evolution.historyOf_reads T₀ T' b 0 (T₀.pl.P 1) Γ.box.Tera t₀ hs hs').2.2.2
  have hlam : 0 < pd.levFloor := by rw [hcons.clamps.2.2]; exact hbox.lev
  have hrestr : ∀ δ' : ℝ, 0 < δ' → δ' ≤ ηs →
      Kit.VolterraAdm 0 t₀ (t₀ + δ') Z (Evolution.Region F Γ.R Γ.γ Γ.c Γ.r₀) f ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall (Z t₀) Γ.r) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt f
        (Evolution.G F Kop Pr b.kapC ops (Evolution.lawU F pd Γ.RJ) (Tower.TowerData.cwt T') t₀
          (Evolution.rateHist T') t f) (Icc t₀ (t₀ + δ')) t) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')) ∧
      Evolution.ClampsInactive F Kop Pr b.kapC ops pd Γ.RJ f υf t₀ (t₀ + δ') := by
    intro δ' hδ' hδ'η
    have hsub : Icc t₀ (t₀ + δ') ⊆ Icc t₀ (t₀ + ηs) := Icc_subset_Icc_right (by linarith)
    exact ⟨⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right (by linarith)), fun t ht ↦
        hadm.mem t (hsub ht)⟩,
      fun t ht ↦ hball t (hsub ht), fun t ht ↦ (hode t (hsub ht)).mono hsub,
      hψC.mono (Icc_subset_Icc_right (by linarith)), fun t ht ↦
        hclamp t ⟨ht₀.trans ht.1, ht.2.trans (by linarith)⟩⟩
  have hwrap : ∀ δ' : ℝ, 0 < δ' → δ' ≤ ηs →
      (t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
        T'.pl.psi0 (0 + 1) * Evolution.Cof F 1 (f t) <
          Tower.TowerData.entryXOf (0 + 1) * T'.pl.psi0 (0 + 1)) →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
        overTilt pd.psi0 (flatControl (Evolution.Tower.slowOf pd t))
          (pd.psi0 * Evolution.Cof F 1 (f t)) < 1) →
      (t₀ < pd.manStart → T'.pl.psi0 (0 + 1) * Evolution.Cof F 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (0 + 1) * T'.pl.psi0 (0 + 1)) →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross →
        overTilt pd.psi0 (flatControl (Evolution.Tower.slowOf pd (t₀ + δ')))
          (pd.psi0 * Evolution.Cof F 1 (f (t₀ + δ'))) ≤ 1) →
      (pd.tCross ≤ t₀ → t₀ < pd.tCross + pd.D / pd.varpi → t₀ + δ' ≤ pd.tCross + pd.D / pd.varpi) →
      (δ' = ηs ∨
        (t₀ < pd.manStart ∧ T'.pl.psi0 (0 + 1) * Evolution.Cof F 1 (f (t₀ + δ')) =
          Tower.TowerData.entryXOf (0 + 1) * T'.pl.psi0 (0 + 1)) ∨
        (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
          overTilt pd.psi0 (flatControl (Evolution.Tower.slowOf pd (t₀ + δ')))
            (pd.psi0 * Evolution.Cof F 1 (f (t₀ + δ'))) = 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi)) →
      ∃ (T'' : Tower.TowerData g b.kapC Pr),
        T₀.IsPartialRun (Tower.PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T'' 0
          c (T₀.pl.P 1).β
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (t₀ + δ') ∧
        T''.BaseOKRing Cg b ∧ T''.RunRegular 0 (t₀ + δ') ∧
        (∀ j, 0 + 2 ≤ j → ∀ t, T₀.pl.t 0 < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
        (t₀ + δ' < T''.pl.manStart (0 + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (0 + 1)) ∧
        Evolution.RunsAgreeUpTo T'' T' 0 t₀ ∧ (δ' = ηs ∨ Evolution.SwitchAt T'' 0 c (t₀ + δ')) ∧
        t₀ + δ' ≤ T''.pl.t (0 + 1) ∧ T''.pl.P = T'.pl.P := by
    intro δ' hδ' hδ'η hwin hnocross hwinEnd hnocrossEnd hnoland hend
    obtain ⟨hadm', hball', hode', hψC', hclamp'⟩ := hrestr δ' hδ' hδ'η
    have hδT₀ : t₀ + δ' ≤ Γ.box.Tera := by linarith
    have hslice := Evolution.local_step_aux_Uslice F Kop Pr b.kapC ops hK Γ.box.Tera Γ.R
        Γ.γ Γ.c Γ.r₀ hFr
        Γ.Mυ t₀ (t₀ + δ') Z f (Evolution.rateHist T') υf
      ht0 (by linarith) hδT₀ hSF.cont hmemZ hSF.histOK hadm'
        (hυfc.mono (Icc_subset_Icc_right (by linarith))) hυfh
      (fun s hs ↦ hυfb s ⟨hs.1, hs.2.trans (by linarith)⟩) htInF'
    have hN : ∀ t ∈ Icc t₀ (t₀ + δ'), g.NodeOK (Evolution.xcOf F f t) ∧ ∀ j : Fin (F.k + 2),
        g.NodeOK (Evolution.nodeOf F f j t) := by
      intro t ht
      have hz := hadm'.mem t ht
      exact ⟨hz.2.2.2.1, fun j ↦ hz.2.2.2.2.1 j⟩
    have hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
        HasDerivWithinAt (fun t ↦ Evolution.Cof F pd.psi0 (f t))
          (Evolution.CdotAt F pd.psi0 pd.levFloor (f t)
            (Evolution.nodeGrads F Kop Pr b.kapC ops f υf t) (υf t))
            (Icc t₀ (t₀ + δ')) t :=
      fun t ht _ ↦ Evolution.Cof_deriv_along F Kop Pr b.kapC ops (Evolution.lawU F pd Γ.RJ)
        (Tower.TowerData.cwt T')
        (Evolution.rateHist T') f t₀ (t₀ + δ') pd.psi0 pd.levFloor hlam hode'
        (fun s hs ↦ hυff s ⟨hs.1, hs.2.trans (by linarith)⟩)
        (fun s hs ↦ by rw [hcons.clamps.2.2]; exact (hlevf s ⟨hs.1, hs.2.trans (by linarith)⟩).le)
          hslice hN t ht
    have hχ0' : t₀ < T'.pl.manStart (0 + 1) → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.chiK T' 0 t =
        0 := fun hlt t ht ↦
      T'.chiK_eq_zero_of_le_manStart 0 t hϖ0
        (ht.2.trans ((by linarith : t₀ + δ' ≤ t₀ + ηs).trans (hman hlt)))
    have hAm : T'.pl.manStart (0 + 1) ≤ t₀ := hms1T
    obtain ⟨T'', h1, h2, h3, -, h4, hRR, hfreeOut, hmargin, -, hτ1, hP⟩ :
        ∃ T'' : Tower.TowerData g b.kapC Pr,
        T₀.IsPartialRun (Tower.PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T'' 0
          c (T₀.pl.P 1).β
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (t₀ + δ') ∧ T''.BaseOKRing Cg b ∧
        Evolution.RunsAgreeUpTo T'' T' 0 t₀ ∧
      Evolution.RingRepack (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) T' T'' f
        (Evolution.rateOf (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) Kop Pr b.kapC
          (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
          (Evolution.lawU (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) pd Γ.RJ) t₀
            (Evolution.rateHist T') f)
        t₀ (t₀ + δ') ∧
      (δ' = ηs ∨ Evolution.SwitchAt T'' 0 c (t₀ + δ')) ∧
      (T'.RunRegular 0 t₀ → Evolution.PathClass (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera)
        ⊤ f (t₀ + δ') →
        ContDiffOn ℝ ∞ (Evolution.rateOf
          (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) Kop Pr b.kapC
          (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
          (Evolution.lawU (Evolution.frameOf T₀ b 0 (T₀.pl.P 1) Γ.box.Tera) pd Γ.RJ) t₀
            (Evolution.rateHist T') f)
          (Icc 0 (t₀ + δ')) →
        T''.RunRegular 0 (t₀ + δ')) ∧
      (∀ j, 0 + 2 ≤ j → ∀ t, T₀.pl.t 0 < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
      (t₀ + δ' < T''.pl.manStart (0 + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (0 + 1)) ∧
      (∀ m, m ≤ 0 + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.cwt T'' m t =
        Tower.TowerData.cwt T' m t) ∧
      t₀ + δ' ≤ T''.pl.t (0 + 1) ∧ T''.pl.P = T'.pl.P := by
      by_cases hcr : ∃ sv : ℝ, Evolution.Crossed T' 0 sv ∧ T'.pl.ofSlow 0 sv ≤ t₀
      · exact Evolution.local_step_repack_man_crossed Cg Kop hK χ₀ hχ η T₀ T' b hηb 0
            (T₀.pl.P 1) c Γ t₀ ηs
            δ' hδ' hδ'η ht₀ hroom' hrun hB' hSF hms1T pd hpd hsv hcons f
          LφU MφU hφU hcompat hadm' hball' hode' hψC' hclamp' hslice hfree hSFc.manStart_le hcwOK
            hCdot hend hAm hcr
      · push Not at hcr
        have hpdB : pd.manStart ≤ t₀ := (hcons.man_begun hAm).trans_le hAm
        have htc : t₀ < pd.tCross := by have := hcons.uncrossed hcr; linarith
        rcases (hnocrossEnd hpdB htc).lt_or_eq with hlt | heq
        · exact Evolution.local_step_repack_man_pre Cg Kop hK χ₀ hχ η T₀ T' b hηb 0
              (T₀.pl.P 1) c Γ t₀ ηs
              δ' hδ' hδ'η ht₀ hroom' hrun hB' hSF hms1T hfirst pd hpd hsv hcons f
            LφU MφU hφU hcompat hadm' hball' hode' hψC' hclamp' hslice hfree hSFc.manStart_le hcwOK
              hCdot hwin hnocross hwinEnd hnocrossEnd hend hAm hcr hlt
        · exact Evolution.local_step_repack_man_atCross Cg Kop hK χ₀ hχ η T₀ T' b hηb 0
              (T₀.pl.P 1) c Γ t₀
              ηs δ' hδ' hδ'η ht₀ hroom' hrun hB' hSF hms1T pd hpd hsv hcons f
            LφU MφU hφU hcompat hadm' hball' hode' hψC' hclamp' hslice hfree hSFc.manStart_le hcwOK
              hnocross hAm hcr heq
    have hle' : t₀ + δ' ≤ t₀ + ηs := by linarith
    have hPC : Evolution.PathClass F ⊤ f (t₀ + δ') := Evolution.PathClass.mono F hsm.1 hle'
    have hRC :
        ContDiffOn ℝ ∞ (Evolution.rateOf F Kop Pr b.kapC ops (Evolution.lawU F pd Γ.RJ) t₀
          (Evolution.rateHist T') f)
        (Icc 0 (t₀ + δ')) :=
      hsm.2.mono (Icc_subset_Icc_right hle')
    exact ⟨T'', h1, h2, hRR hreg hPC hRC, hfreeOut, hmargin, h3, h4, hτ1, hP⟩
  have hC1 : ContinuousOn (fun t ↦ Evolution.Cof F 1 (f t)) (Icc t₀ (t₀ + ηs)) :=
    (Evolution.local_step_aux_Cof_continuousOn F 1).comp hfcont fun t ht ↦ hlevne t ht
  rcases hcase with ⟨hW1, hW2, hW3⟩ | ⟨hO1, hO2, hO3, hO4⟩ | ⟨hV1, hV2⟩ | hH
  · exact absurd hW2 (not_lt.2 hms1T)
  · have hψeq : pd.psi0 = T'.pl.psi0 (0 + 1) := hcons.psi0 hO3
    obtain ⟨δ', hδ', hδ'η, hneg, hend⟩ :=
      BoussinesqBlowup.Evolution.Tower.local_step_aux_cut t₀ ηs hηpos
      (fun t ↦ overTilt pd.psi0 (flatControl (Evolution.Tower.slowOf pd t))
        (pd.psi0 * Evolution.Cof F 1 (f t)) - 1)
      ((Evolution.local_step_aux_overTilt_cont F pd hψ0 hψ1 f _ hfcont hlevne).sub
        continuousOn_const)
      (by rw [← Evolution.local_step_repack_man_crossed_aux_Cof_oneR,
           hψeq, hread0, ← hψeq]; linarith)
    obtain ⟨T'', h1, h2, h5, h6, h7, h3, h4, hτ1, hP⟩ := hwrap δ' hδ' hδ'η
      (fun h ↦ absurd h (by linarith))
      (fun _ _ t ht ↦ by linarith [hneg t ht])
      (fun h ↦ absurd h (by linarith))
      (fun _ _ ↦ by
        rcases hend with ⟨heq, h⟩ | h
        · subst heq; exact (sub_neg.mp h).le
        · exact (sub_eq_zero.mp h).le)
      (fun h ↦ absurd h (by linarith))
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦
              Or.inr (Or.inr (Or.inl ⟨hO1, by linarith, by linarith⟩)))
    exact ⟨T'', δ', hδ', hδ'η, by rw [← hT₀.beta1]; exact h1, h2, h5, h6, h3, h4, hτ1, hP⟩
  · obtain ⟨δ', hδ', hδ'η, hneg, hend⟩ :=
      BoussinesqBlowup.Evolution.Tower.local_step_aux_cut t₀ ηs hηpos
      (fun t ↦ t - (pd.tCross + pd.D / pd.varpi)) (by fun_prop) (by linarith)
    obtain ⟨T'', h1, h2, h5, h6, h7, h3, h4, hτ1, hP⟩ := hwrap δ' hδ' hδ'η
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun _ _ ↦ by
        rcases hend with ⟨-, h⟩ | h
        · linarith
        · linarith)
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr (Or.inr (Or.inr ⟨hV1, by linarith⟩)))
    exact ⟨T'', δ', hδ', hδ'η, by rw [← hT₀.beta1]; exact h1, h2, h5, h6, h3, h4, hτ1, hP⟩
  · have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
    obtain ⟨T'', h1, h2, h5, h6, h7, h3, h4, hτ1, hP⟩ := hwrap ηs hηpos le_rfl
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun _ h ↦ absurd h (by linarith)) (Or.inl rfl)
    exact ⟨T'', ηs, hηpos, le_rfl, by rw [← hT₀.beta1]; exact h1, h2, h5, h6, h3, h4, hτ1, hP⟩

/-- Along a regular base run the node background of layer 1 is well formed. -/
theorem base_runs_compare_ring_s_pot_6_aux_nbgWF (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T₀ T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (T₀.pl.P 1).β
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hreg : T'.RunRegular 0 t₁) (ht0 : 0 ≤ T₀.pl.t 0) :
    ∀ s ∈ Ioo (T₀.pl.t 0) t₁, (T'.nbg (0 + 1) s).WellFormed ∧
    (1 ≤ 0 → (T'.nbg 0 s).WellFormed) := by
  intro s hs
  have hmono : MonotoneOn T₀.pl.t {i | i ≤ 0} := fun i hi j hj _ ↦ by grind
  have h0 : 0 ≤ T₀.pl.tIn 1 := by change 0 ≤ T₀.pl.t (1 - 1); simpa using ht0
  have hψ : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs0 : 0 < s := lt_of_le_of_lt ht0 hs.1
  have hdiff : DifferentiableAt ℝ T'.pl.ψ s :=
    ((hψ.differentiableOn (by simp)) s ⟨hs0.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs0 hs.2)
  have hrun_s := Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₁ s hrun hmono h0
      ⟨hs.1.le, hs.2.le⟩ hdiff
  have hreg_s := hreg.mono hs.2.le
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hrun.1.pl.times 0 le_rfl).1
  have htIn : T'.pl.tIn 1 < s := by change T'.pl.t (1 - 1) < s; simpa [ht0'] using hs.1
  have hW := Tower.nbg_regular_along_run g b.kapC Pr Kop hK χ₀ hχ η b T₀ T' 0 c _ _ _
      _ hrun_s hreg_s
      1 le_rfl le_rfl htIn
  exact ⟨hW.1, fun h ↦ absurd h (by omega)⟩

/-- The steering angle of a partial run is smooth on `[0, t₁]`. -/
theorem base_extend_ring_s_unq_2_aux_pr_smooth {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp} {T T' : TowerData g κc Pr} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {β Λ a t₁ : ℝ}
    (h : T.IsPartialRun pde K' T' k c β Λ a t₁) :
    ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Scalars of a tower with the base conditions: `ψ₀(1)`, `ϖ₀`, the manoeuvre start `L1free/√10⁵`,
and `t_0 = 0` with `ϖ₀`, `ψ₀(1)` positive. -/
theorem base_extend_ring_s_bx_1_aux_scalars {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) :
    T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
    T'.pl.varpiS 0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 ∧
    T'.pl.manStart 1 = T'.pl.base.firstFreeLength / Real.sqrt 1e5 ∧ T'.pl.t 0 = 0 ∧
    0 < T'.pl.varpiS 0 ∧
    0 < T'.pl.psi0 1 := by
  have hκA : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hψ : T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB'.steer1, hB'.units1, hκA]
  have hϖ : T'.pl.varpiS 0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 := by
    unfold Tower.TowerData.varpiS; rw [hψ, chain_drive_man_budget_aux_Agrad0, hκA]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hψ, hϖ, by rw [hB'.manStart1, hκA], hB'.t_zero, by rw [hϖ]; positivity,
      by rw [hψ]; positivity⟩

/-- A partial base run has the same manoeuvre start, slow rate and `ψ₀(1)` as the prefix, and these
are positive. -/
theorem base_extend_ring_s_bx_1_aux_clock {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    {pde : PDEIface g b.kapC Pr} {K' : KOp} (T₀ T' : TowerData g b.kapC Pr)
    {c : ControlMember flatScheme} {β Λ a t : ℝ}
    (hB₀ : T₀.BaseOKRing Cg b) (hrun : T₀.IsPartialRun pde K' T' 0 c β Λ a t)
    (hB' : T'.BaseOKRing Cg b) :
    T'.pl.manStart 1 = T₀.pl.manStart 1 ∧ T'.pl.varpiS 0 = T₀.pl.varpiS 0 ∧
    T'.pl.psi0 1 = T₀.pl.psi0 1 ∧
      0 < T₀.pl.varpiS 0 ∧ 0 < T₀.pl.manStart 1 := by
  obtain ⟨hψ', hϖ', hms', -, -, -⟩ := base_extend_ring_s_bx_1_aux_scalars T' hB'
  obtain ⟨hψ₀, hϖ₀, hms₀, -, hϖpos, -⟩ := base_extend_ring_s_bx_1_aux_scalars T₀ hB₀
  have hbase : T'.pl.base = T₀.pl.base := (stageSystemR_window_aux_pr hrun).1.base
  refine ⟨by rw [hms', hms₀, hbase], by rw [hϖ', hϖ₀], by rw [hψ', hψ₀], hϖpos, ?_⟩
  rw [hms₀]; exact div_pos T₀.pl.base.firstFreeLength_pos (Real.sqrt_pos.mpr (by norm_num))

/-- Transitivity of agreement of runs, with the shorter of the two horizons. -/
theorem base_extend_ring_s_bx_1_aux_agree_trans {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K' : KOp}
    (T₀ T₁ T₂ : TowerData g κc Pr) {c : ControlMember flatScheme} {β Λ a t₂ : ℝ} {τ τ' : ℝ}
    (h₂ : T₀.IsPartialRun pde K' T₂ 0 c β Λ a t₂)
    (hττ' : τ ≤ τ') (hag₁ : Evolution.RunsAgreeUpTo T₀ T₁ 0 τ)
    (hag₂ : Evolution.RunsAgreeUpTo T₂ T₁ 0 τ') :
    Evolution.RunsAgreeUpTo T₀ T₂ 0 τ := by
  obtain ⟨⟨aψ, af, aX, ams⟩, aG, apt⟩ := hag₁
  obtain ⟨⟨bψ, bf, bX, bms⟩, bG, bpt⟩ := hag₂
  have htIn : ∀ m, m ≤ 1 → T₂.pl.tIn m = T₀.pl.tIn m := by
    intro m hm; unfold Tower.TowerData.tIn;
        rw [((stageSystemR_window_aux_pr h₂).1.times (m - 1) (by omega)).1]
  refine ⟨⟨fun t' ht' ↦ (aψ t' ht').trans (bψ t' (ht'.trans hττ')).symm, fun m hm t' ht' x ↦ ?_,
    fun m hm1 hm2 t' ht' ↦ ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩, fun h ↦
      ?_⟩, aG.trans bG.symm, fun t ht ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := af m hm t' ht' x
    have ht'' : t' ∈ Icc (T₂.pl.tIn m) τ' := by
      rw [htIn m (by omega)]; exact ⟨ht'.1, ht'.2.trans hττ'⟩
    obtain ⟨b1, b2, b3⟩ := bf m hm t' ht'' x
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  · have ht'' : t' ∈ Icc (T₂.pl.tIn m) τ' := by rw [htIn m hm2]; exact ⟨ht'.1, ht'.2.trans hττ'⟩
    exact ((aX m hm1 hm2 t' ht').1 x).trans ((bX m hm1 hm2 t' ht'').1 x).symm
  · have ht'' : t' ∈ Icc (T₂.pl.tIn m) τ' := by rw [htIn m hm2]; exact ⟨ht'.1, ht'.2.trans hττ'⟩
    have hs'' : s ∈ Icc (T₂.pl.tIn m) τ' := by rw [htIn m hm2]; exact ⟨hs.1, hs.2.trans hττ'⟩
    obtain ⟨a1, a2⟩ := (aX m hm1 hm2 t' ht').2 s hs
    obtain ⟨b1, b2⟩ := (bX m hm1 hm2 t' ht'').2 s hs''
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  · rcases h with h | h
    · have e1 := ams (Or.inl h)
      have e2 := bms (Or.inr (by rw [← e1]; exact h.trans hττ'))
      exact e1.trans e2.symm
    · have e2 := bms (Or.inl (h.trans hττ'))
      have e1 := ams (Or.inr (by rw [← e2]; exact h))
      exact e1.trans e2.symm
  · obtain ⟨a1, a2, a3, a4⟩ := apt t ht
    obtain ⟨b1, b2, b3, b4⟩ := bpt t (ht.trans hττ')
    refine ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, fun j hj hjt ↦ ?_⟩
    exact (a4 j hj hjt).trans (b4 j hj (by rw [htIn j (by omega)]; exact hjt)).symm

/-- The base step facts along a partial base run: the run, base conditions, regularity, agreement
with the prefix, base drive, landing margins and level within `10⁻³` give `BaseStepFactsRing`. -/
theorem base_extend_ring_s_bx_1_aux_SF (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (μδ ρ κδ : ℝ)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b μδ ρ κδ)
    (Kφ : ℝ) (hKφ : 0 ≤ Kφ) (hμδ : 0 ≤ μδ) (hρR : 4 * ρ ≤ g.R₀)
    (hκφ : κδ ≤ Kφ)
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd)
    (hℓ : (T₀.pl.P 1).ell ≤ baseStepEpsEll Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)
    (hμδ1 : μδ ≤ 1) (hKφ1 : Kφ ≤ 1)
    (hρden : ρ ≤ baseStepRhoDen Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd μδ hμδ hμδ1
      Kφ hKφ hKφ1 p rfl rfl) :
    ∃ ΓOf : ℝ → Evolution.StepConsts 0,
      (∀ Te Te' : ℝ, (ΓOf Te).R = (ΓOf Te').R ∧ (ΓOf Te).γ = (ΓOf Te').γ ∧
        (ΓOf Te).c = (ΓOf Te').c ∧ (ΓOf Te).r₀ = (ΓOf Te').r₀) ∧
      (∀ Te : ℝ, 0 < (ΓOf Te).r ∧ (0 ≤ Te → (ΓOf Te).box.Tera = Te ∧ (ΓOf Te).box.Valid)) ∧
      (∀ Te : ℝ, (ΓOf Te).r ≤ 1) ∧
      ∀ (c : ControlMember flatScheme) (T' : TowerData g b.kapC Pr) (t₁ Te : ℝ),
        T₀.pl.manStart 1 ≤ t₁ →
        T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
          (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b → c.D ≤ rbD2 →
        T'.RunRegular 0 t₁ → t₁ ≤ T'.pl.t 1 →
        Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) → Tower.BaseDrive T₀.pl T'.pl t₁ →
        (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
        (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
        (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-3) →
        t₁ + (ΓOf Te).r ≤ Te → BaseStepFactsRing Kop χ₀ hχ T₀ T' b (T₀.pl.P 1) c t₁ (ΓOf Te) := by
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hbase₀ : T₀.pl.base = p := hT₀.base
  have hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0 := fun t' ht' ↦ (hT₀.psi_zero t' ht').1
  have hL : 2 ≤ T₀.pl.base.firstFreeLength := by rw [hT₀.base]; exact hT₀.two_le
  have hA0 : 1 ≤ T₀.pl.base.A0 := T₀.pl.base.A0_ge
  have hβ₀ : (T₀.pl.P 1).β = 1 / 80 := hT₀.beta1
  have hpr₀ : ∀ c : Tower.ControlMember Tower.flatScheme,
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₀ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1) := fun c ↦ by
    rw [hT₀.lam1]; exact hT₀.prefixRun c
  have hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧
      T₀.pl.childC 0 t' = 0 ∧ inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1 := fun t' ht' ↦
    ⟨(hT₀.frozen t' ht').2.2.2.1, (hT₀.frozen t' ht').2.1, (hT₀.frozen t' ht').1⟩
  have hxc0 : T₀.xc 0 = 0 := hT₀.xc_zero
  have hmsId : T₀.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := hT₀.manStart
  have hPhi : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.Phi 1 t' s =
      ContinuousLinearMap.id ℝ R2 :=
    fun t' ht' ↦ (hT₀.frozen t' ht').2.2.2.2
  have hRhat : ∀ u ∈ Icc 0 (T₀.pl.manStart 1), ∀ s ∈ Icc 0 (T₀.pl.manStart 1),
      T₀.pl.Rhat 1 u s = Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (u - s)) := hT₀.rhat_free
  have H := base_stepFacts_ring Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0
  have H1 := (Classical.choose_spec H).2 Bd hBd
  have H2 := (Classical.choose_spec H1).2 μδ hμδ hμδ1 Kφ hKφ hKφ1 p rfl rfl
  obtain ⟨ΓOf, huni, hbox, hr1, hΓ⟩ :=
    (Classical.choose_spec H2).2 T₀ hB₀ hbase₀ hψ₀ hL hA0 hβ₀ hpr₀ hfw₀ hxc0 hmsId hPhi hRhat hℓ
  refine ⟨ΓOf, huni, hbox, hr1,
      fun c T' t₁ Te hms hrun hB' hcD hreg hle hag hdr hov hpin hlev hTe ↦ ?_⟩
  have hhor : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 := hdr.2
  obtain ⟨-, -, hpt, -, hμc, -⟩ :=
    hAR.along T' c t₁ hrun hB' hcD hhor hreg (by rw [min_eq_right hms]; exact hag) hle hms hov hpin
  exact hΓ c T' t₁ Te ρ hρden hρR hms hrun hB' hreg hag hdr hov hpin hlev
    (fun t' ht' ↦ ⟨(hpt t' ht').2.2.2.1, (hpt t' ht').2.2.2.2.1⟩)
    (fun t' ht' ↦ ⟨(hpt t' ht').2.2.2.2.2.1, (hpt t' ht').2.2.2.2.2.2.1⟩) hμc
    (fun s hs ↦ ⟨(hpt s hs).2.1, (hpt s hs).2.2.2.2.2.2.2.2.2.2.1,
      ((hpt s hs).2.2.2.2.2.2.2.2.2.2.2).trans hκφ⟩) hTe

end EulerBlowup.Ring.Tower
