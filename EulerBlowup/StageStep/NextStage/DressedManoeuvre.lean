/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.NextStage.ManoeuvreLaws

public import EulerBlowup.StageStep.NextStage.DressedManoeuvre.ReducedEquation
public import BoussinesqBlowup.StageStep.Landing.PreCrossing

/-!
# The dressed manoeuvre and its realised box

`chainR_drive_manoeuvre` proves the dressed manoeuvre `DressedManoeuvreRing` from the box in which
the manoeuvre starts, and the realised dressing lies in its box
(`realisedBox_of_dressedManoeuvreRing`), from the jump of the velocity gradient between layers
and numerical bounds on the dressing coefficients. The dressed reduced equation on the manoeuvre
(`manR_sweep`, `reduced_dressed_prefixR`) is in
`EulerBlowup.StageStep.NextStage.DressedManoeuvre.ReducedEquation`.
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

/-- The dressed manoeuvre from its starting box: if the manoeuvre starts in the box of
`childR_window_box` and the free-window facts hold, then `DressedManoeuvreRing T' k ts t₁` holds. -/
theorem chainR_drive_manoeuvre
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (δE δM : ℝ)
    (hδM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δM ∧
      δM ≤ δE ∧ δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧ δM ≤ 1e-12 * T'.pl.psi0 (k + 1))
    (hEsep : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEk : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δM)
    (hhessΓ : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Ioc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.GamFlat m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m' u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hκC : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hcross : ∀ s ∈ Ioc (T.pl.t k) ts, T'.pl.LeverCross (T'.epsJRing Cε) k s)
    (hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11)
    (hwinF : ∀ s ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))),
      T'.pl.tauTilt k s = 0 ∧ T'.pl.Omega k s = 0 ∧ T'.pl.xiN k s = (T'.pl.xiN k s 1) • e 1 ∧
          0 < T'.pl.xiN k s 1 ∧
      0 < inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) ∧ -1 ≤ T'.pl.childZ k s ∧
          T'.pl.childZ k s ≤ 1 ∧
      0.993 ≤ T'.pl.khat k s ∧ T'.pl.khat k s ≤ 1.0001)
    (hbox : T'.pl.manStart (k + 1) ≤ ts →
      0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
      |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))
          - Real.sqrt 2| ≤ 1 / 50 ∧
      T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧ T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
          Real.exp 0.0064 * T.pl.Aflat k ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ∈
        Icc (0 : ℝ) (3 / 2)) :
    DressedManoeuvreRing T' k ts t₁ := by
  obtain ⟨_, hk, _, ht0D, _, htst, _, _, _, _, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  set ms := T'.pl.manStart (k + 1) with hms_def
  have hmst1 : ms ≤ t₁ := hms.trans htst
  have hminms : min ts ms = ms := min_eq_right hms
  have hL := manR_laws K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T'
      t₁ hrun hB' hreg ts hts htk
    hrec hcar hgrow hms hexc δE δM hδM hhessΓ hκC hthrConj
  obtain ⟨-, -, -, -, htIn_le, -, -, -, -, -, -, -, -, -, -, hxik, -, -, -, -, hψ01, -, -, -, -, -,
      -, -, -, -, -, -, hξkC1, hξcC1, -⟩ := hL
  have hξc : ContinuousOn (T'.pl.xiN (k + 1)) (Icc (T.pl.t k) ts) := hξcC1.continuousOn
  have hηc : ContinuousOn (T'.pl.xiN k) (Icc (T.pl.t k) ts) := hξkC1.continuousOn
  have hηne : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.xiN k u ≠ 0 :=
    fun u hu ↦ hxik u ⟨htIn_le.trans hu.1, hu.2.trans htst⟩
  have hW : ∀ u ∈ Icc (T.pl.t k) ms, _ := fun u hu ↦ hwinF u (by rw [hminms]; exact hu)
  have hkhat0 : 0.993 ≤ T'.pl.khat k ms ∧ T'.pl.khat k ms ≤ 1.0001 :=
    ⟨(hW ms ⟨ht0D.le, le_rfl⟩).2.2.2.2.2.2.2.1, (hW ms ⟨ht0D.le, le_rfl⟩).2.2.2.2.2.2.2.2⟩
  set lev : ℝ → ℝ := fun u ↦ inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) with hlev
  have hkhat_eq : ∀ u, T'.pl.khat k u = lev u / ‖T'.pl.xiN k u‖ := by
    intro u; unfold Tower.TowerData.khat; rw [real_inner_smul_right]; change _ =
        inner ℝ _ _ / _; ring
  have hperp_c : Continuous (fun v : R2 ↦ perp v) := by
    have : (fun v : R2 ↦ perp v) = fun v ↦ Tower.Jop v := by
      funext v; exact (TowerEstimates.classM_rates_J_aux v).symm
    rw [this]; exact Tower.Jop.continuous
  have hlevc : ContinuousOn lev (Icc (T.pl.t k) ts) :=
    ContinuousOn.inner (hperp_c.comp_continuousOn hξc) hηc
  have hnc : ContinuousOn (fun u ↦ ‖T'.pl.xiN k u‖) (Icc (T.pl.t k) ts) := hηc.norm
  have hCc : ContinuousOn (T'.pl.childC k) {u ∈ Icc (T.pl.t k) ts | lev u ≠ 0} := by
    have hnum : ContinuousOn (fun u ↦
        T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) u) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u))
        (Icc (T.pl.t k) ts) :=
      continuousOn_const.mul (ContinuousOn.inner hξc
        ((hnc.inv₀ (fun u hu ↦ (norm_pos_iff.2 (hηne u hu)).ne')).smul hηc))
    have hden : ContinuousOn (fun u ↦
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u))
        (Icc (T.pl.t k) ts) :=
      ContinuousOn.inner (hperp_c.comp_continuousOn hξc)
        ((hnc.inv₀ (fun u hu ↦ (norm_pos_iff.2 (hηne u hu)).ne')).smul hηc)
    have hdenne : ∀ u ∈ {u ∈ Icc (T.pl.t k) ts | lev u ≠ 0},
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) ≠ 0 := by
      intro u hu
      rw [real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero (norm_pos_iff.2 (hηne u hu.1)).ne') hu.2
    unfold Tower.TowerData.childC
    exact (hnum.mono (fun _ ↦ And.left)).div (hden.mono (fun u hu ↦ hu.1)) hdenne
  let P : ℝ → Prop := fun U ↦ ∀ u ∈ Icc ms U, |T'.pl.childC k u| ≤ 7 ∧
      (1 / 2) * ‖T'.pl.xiN k u‖ ≤ lev u
  have hlev_win : ∀ u ∈ Icc (T.pl.t k) ms, 0 < lev u := fun u hu ↦ (hW u hu).2.2.2.2.1
  have hP_lev : ∀ U ∈ Icc ms ts, P U → ∀ u ∈ Icc (T.pl.t k) U, 0 < lev u := by
    intro U hU hPU u hu
    rcases le_or_gt u ms with h | h
    · exact hlev_win u ⟨hu.1, h⟩
    · have := (hPU u ⟨h.le, hu.2⟩).2
      have hn : 0 < ‖T'.pl.xiN k u‖ := norm_pos_iff.2 (hηne u ⟨hu.1, hu.2.trans hU.2⟩)
      linarith
  have hP_khat : ∀ U ∈ Icc ms ts, P U → ∀ u ∈ Icc ms U, 1 / 2 ≤ T'.pl.khat k u := by
    intro U hU hPU u hu
    have hn : 0 < ‖T'.pl.xiN k u‖ := norm_pos_iff.2 (hηne u ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩)
    rw [hkhat_eq, le_div_iff₀ hn]; linarith [(hPU u hu).2]
  have hstep : ∀ U (hU : U ∈ Icc ms ts), P U →
      (∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
        (2 ≤ k → d.InRealizedSmallBox) ∧
        ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
          T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
          (T'.pl.zOf k) 0 (T'.pl.slow k U) ∧
        (∀ s ∈ Ioc 0 (T'.pl.slow k U), 1 + d.ε₂ s =
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) (T'.pl.ofSlow k s) *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)))
          ((T'.nbg (k + 1) (T'.pl.ofSlow k s)).G (T'.pl.ofSlow k s))) /
          (‖T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k (T'.pl.ofSlow k s)) /
          (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k))) ∧
      (∀ u ∈ Icc ms U, |T'.pl.childC k u| ≤ 6.4) ∧
      (∀ u ∈ Icc ms U, 0.991 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.002) ∧
      ((∀ s' ∈ Icc 0 (T'.pl.slow k U),
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) →
          T'.pl.slow k U ≤ 2.1) ∧
      (∀ u ∈ Icc ms U, (∃ s' ∈ Icc 0 (T'.pl.slow k u),
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
        T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u) ∧
      (∀ u ∈ Icc ms U, T'.pl.slow k u ≤ 1 → T'.pl.childC k u ≤ 3 / 5) ∧
      (∀ u ∈ Icc ms U, -1 ≤ T'.pl.childC k u) ∧
      (∀ u ∈ Icc ms U, |T'.pl.Agrad k u / T'.pl.Agrad k ms - 1| ≤ 0.0014) ∧
      (∃ ψref pe : ℝ → ℝ,
        ψref ms = T'.pl.ψ ms ∧
        (∀ t' ∈ Icc ms t₁, HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc ms t₁) t') ∧
        (∀ t' ∈ Icc ms U, T'.pl.ψ t' = ψref t' + pe (T'.pl.slow k t')) ∧
        (∀ s ∈ Icc 0 (T'.pl.slow k U), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.pl.psi0 (k + 1)) ∧
        (∀ s ∈ Icc 0 (T'.pl.slow k U), DifferentiableAt ℝ pe s ∧
          |deriv pe s| ≤ 50 * T'.pl.psi0 (k + 1)) ∧
        (∀ u ∈ Icc ms U, T'.pl.Omega k u ≤ 2.8 * Real.sqrt (κc * T'.pl.Agrad k ms))) ∧
      (∀ u ∈ Icc ms U, (∃ s' ∈ Icc 0 (T'.pl.slow k u),
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
        1 ≤ (T'.pl.zOf k (T'.pl.slow k u)).Φ) := by
    intro U hU hPU
    have hcapU : ∀ u ∈ Icc ms U, |T'.pl.childC k u| ≤ 7 := fun u hu ↦ (hPU u hu).1
    have hlevU := hP_lev U hU hPU
    have hkhatU := hP_khat U hU hPU
    have hd := reduced_dressed_prefixR K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext hD c T' t₁ hrun
      hB' hreg ts hts htk helapsed hov hrec hcar hgrow hms haman hexc δE δM hδM hEsep hEk hhessΓ hκC
        hcross hthrConj U hU hcapU
      hlevU hkhatU hkhat0
    have hM5 := manR_eps K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c
        T' t₁ hrun hB' hreg ts hts
      htk helapsed hov hrec hcar hgrow hms haman hexc δE δM hδM hEsep hEk hhessΓ hκC hcross hthrConj
        U hU hcapU hlevU hkhatU hkhat0
    obtain ⟨hcap', hcross', hfloor', hcoast', hlow', hbundle', hΦ'⟩ :=
      manR_dressed K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow
      Kc b T k βnext Λnext aPrevNext hD c T' t₁ hrun hreg ts hts helapsed hov hrec hms
      hwinF hbox U hU hcapU
      (by obtain ⟨d, hd1, hdb, hds, hdsol, -⟩ := hd; exact ⟨d, hd1, hdb, hds, hdsol⟩)
      ((manR_sched_aux_link2 (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
        (haman := haman) (hms := hms)).1.2.trans (by norm_num))
    exact ⟨hd, hcap', fun u hu ↦ (hM5 u hu).2.2.1, hcross', hfloor', hcoast', hlow', fun u hu ↦
        (hM5 u hu).1, hbundle', hΦ'⟩
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hCms : T'.pl.childC k ms = T'.pl.psi0 (k + 1) := by
    have hrun' := hrun
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hpin, -, -, -, -, -, -, -, -, -⟩ := hrun'
    have h := hpin hmst1; rw [hX, one_mul] at h; exact h
  have hP0 : P ms := by
    intro u hu
    have hueq : u = ms := le_antisymm hu.2 hu.1
    rw [hueq]
    constructor
    · rw [hCms, abs_of_pos hψ0]; linarith
    · have hk1 := hkhat0.1
      have hn : 0 < ‖T'.pl.xiN k ms‖ := norm_pos_iff.2 (hηne ms ⟨ht0D.le, hms⟩)
      rw [hkhat_eq, le_div_iff₀ hn] at hk1
      change (1 / 2) * ‖T'.pl.xiN k ms‖ ≤ lev ms
      linarith
  set Z : Set ℝ :=
    {u ∈ Icc (T.pl.t k) ts | |T'.pl.childC k u| ≤ 7 ∧ (1 / 2) * ‖T'.pl.xiN k u‖ ≤ lev u} with hZ
  have hZ2 : IsClosed {u ∈ Icc (T.pl.t k) ts | (1 / 2) * ‖T'.pl.xiN k u‖ ≤ lev u} := by
    have hg : ContinuousOn (fun u ↦ lev u - (1 / 2) * ‖T'.pl.xiN k u‖) (Icc (T.pl.t k) ts) :=
      hlevc.sub (continuousOn_const.mul hnc)
    have := hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    convert this using 1
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ici, sub_nonneg]
  have hZclosed : IsClosed Z := by
    have hsub : {u ∈ Icc (T.pl.t k) ts | (1 / 2) * ‖T'.pl.xiN k u‖ ≤ lev u} ⊆
        {u ∈ Icc (T.pl.t k) ts | lev u ≠ 0} := by
      intro u hu
      have hn : 0 < ‖T'.pl.xiN k u‖ := norm_pos_iff.2 (hηne u hu.1)
      exact ⟨hu.1, by linarith [hu.2]⟩
    have hCa : ContinuousOn (fun u ↦ |T'.pl.childC k u|)
        {u ∈ Icc (T.pl.t k) ts | (1 / 2) * ‖T'.pl.xiN k u‖ ≤ lev u} :=
      (hCc.mono hsub).abs
    have := hCa.preimage_isClosed_of_isClosed hZ2 (isClosed_Iic (a := (7 : ℝ)))
    convert this using 1
    ext u
    simp only [hZ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    tauto
  have hSet : {U ∈ Icc ms ts | ∀ s ∈ Icc ms U, P s} = Icc ms ts ∩ ⋂ u ∈ Icc ms ts,
      (fun U ↦ min u U) ⁻¹' Z := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨hUI, hPs⟩
      refine ⟨hUI, fun u hu ↦ ?_⟩
      have hm : min u U ∈ Icc ms U := ⟨le_min hu.1 hUI.1, min_le_right _ _⟩
      have hQ := hPs U ⟨hUI.1, le_rfl⟩ (min u U) hm
      exact ⟨⟨ht0D.le.trans hm.1, (min_le_left _ _).trans hu.2⟩, hQ⟩
    · rintro ⟨hUI, hall⟩
      refine ⟨hUI, fun s hs u' hu' ↦ ?_⟩
      have hu'I : u' ∈ Icc ms ts := ⟨hu'.1, (hu'.2.trans hs.2).trans hUI.2⟩
      have h := hall u' hu'I
      rw [min_eq_left (hu'.2.trans hs.2)] at h
      exact h.2
  have hclosed : IsClosed {U ∈ Icc ms ts | ∀ s ∈ Icc ms U, P s} := by
    rw [hSet]
    exact isClosed_Icc.inter (isClosed_biInter fun u _ ↦
        hZclosed.preimage (continuous_const.min continuous_id))
  have hopen : ∀ t ∈ Ico ms ts, (∀ s ∈ Icc ms t, P s) → ∃ ε > 0, ∀ s ∈ Ico t (t + ε),
      s ≤ ts → P s := by
    intro t ht hPs
    have hPt : P t := hPs t ⟨ht.1, le_rfl⟩
    have htI : t ∈ Icc ms ts := ⟨ht.1, ht.2.le⟩
    obtain ⟨-, hcap', hkhat', -⟩ := hstep t htI hPt
    have htI' : t ∈ Icc (T.pl.t k) ts := ⟨ht0D.le.trans ht.1, ht.2.le⟩
    have hnt : 0 < ‖T'.pl.xiN k t‖ := norm_pos_iff.2 (hηne t htI')
    have hlevt : 0.991 * ‖T'.pl.xiN k t‖ ≤ lev t := by
      have := (hkhat' t ⟨ht.1, le_rfl⟩).1; rw [hkhat_eq, le_div_iff₀ hnt] at this; linarith
    have hCt : |T'.pl.childC k t| ≤ 6.4 := hcap' t ⟨ht.1, le_rfl⟩
    have hg : ContinuousWithinAt (fun u ↦ lev u - 0.7 * ‖T'.pl.xiN k u‖) (Icc (T.pl.t k) ts) t :=
      (hlevc.sub (continuousOn_const.mul hnc)) t htI'
    rw [Metric.continuousWithinAt_iff] at hg
    obtain ⟨δ₁, hδ₁, hg₁⟩ := hg (0.29 * ‖T'.pl.xiN k t‖) (by positivity)
    have hCw : ContinuousWithinAt (T'.pl.childC k) {u ∈ Icc (T.pl.t k) ts | lev u ≠ 0} t :=
      hCc t ⟨htI', by linarith⟩
    rw [Metric.continuousWithinAt_iff] at hCw
    obtain ⟨δ₂, hδ₂, hC₂⟩ := hCw 0.1 (by norm_num)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hsts u hu ↦ ?_⟩
    rcases le_or_gt u t with hut | hut
    · exact hPt u ⟨hu.1, hut⟩
    · have huI : u ∈ Icc (T.pl.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hsts⟩
      have hdist : dist u t < min δ₁ δ₂ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2, hu.2]
      have h1 := hg₁ huI (lt_of_lt_of_le hdist (min_le_left _ _))
      rw [Real.dist_eq] at h1
      have hlevu : 0.7 * ‖T'.pl.xiN k u‖ < lev u := by
        have := (abs_lt.1 h1).1; linarith
      have hlevne : lev u ≠ 0 := by
        have hnu' : 0 < ‖T'.pl.xiN k u‖ := norm_pos_iff.2 (hηne u huI); linarith
      have h2 := hC₂ ⟨huI, hlevne⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Real.dist_eq] at h2
      constructor
      · have := abs_sub_abs_le_abs_sub (T'.pl.childC k u) (T'.pl.childC k t); linarith [le_of_lt h2]
      · have hnu : 0 ≤ ‖T'.pl.xiN k u‖ := norm_nonneg _; linarith
  have hall := BoussinesqBlowup.Kit.continuity_induction ms ts hms P hP0 hclosed hopen
  have hPts : P ts := hall ts ⟨hms, le_rfl⟩
  obtain ⟨hdF, hcapF, hkhatF, hcrossF, hfloorF, hcoastF, hlowF, hAratF, hbundleF, hthetaF⟩ :=
    hstep ts ⟨hms, le_rfl⟩ hPts
  have hlevF := hP_lev ts ⟨hms, le_rfl⟩ hPts
  have hcapF7 : ∀ u ∈ Icc ms ts, |T'.pl.childC k u| ≤ 7 := fun u hu ↦ (hPts u hu).1
  obtain ⟨hΩ0, Λf, ηf, hΛC, hηC, hidF, hbdF⟩ :=
    manR_sweep K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
    aPrevNext hD c T' t₁ hrun hB' hreg ts hts htk helapsed hov hrec hcar hgrow hms haman hexc δE δM
      hδM hEsep hEk hhessΓ hκC hcross
    hthrConj ts ⟨hms, le_rfl⟩ hcapF7 hlevF (hP_khat ts ⟨hms, le_rfl⟩ hPts)
  refine ⟨hbundleF, hcrossF, hfloorF, ?_, fun s hs ↦ hlevF s ⟨ht0D.le.trans hs.1, hs.2⟩, hAratF,
      hkhatF, hcoastF, hlowF, hdF, hthetaF,
    hΩ0, Λf, ηf, hΛC, hηC, hidF, fun u hu ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
  · have := hcapF ts ⟨hms, le_rfl⟩
    linarith [(abs_le.1 this).2]
  · obtain ⟨h1a, h1b⟩ := (hbdF u hu).1 h1; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h2a, h2b⟩ := (hbdF u hu).2 h2; exact ⟨by linarith, by linarith⟩

/-- With the site jet bounds of the layers up to `k`, `Dlt (k + 1) - Dlt k` is the gradient at the
centre of the layer velocity `uL k`. -/
private theorem realisedBox_of_dressedManoeuvreRing_aux_DltSucc (Tr : TowerData g κc Pr)
    (eps : ℕ → ℝ)
    (k : ℕ) (t : ℝ)
    (h : ∀ i, i ≤ k → SiteJetBoundsRing Tr eps i t) :
    Tr.pl.Dlt (k + 1) t - Tr.pl.Dlt k t = fderiv ℝ (Tr.pl.uL k t) 0 := by
  have hdSt : DifferentiableAt ℝ (Tr.pl.uSt t) 0 := by
    have hev : Tr.pl.uSt t =ᶠ[nhds 0] ⇑((deriv Tr.pl.ψ t) • Tower.Jop) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    exact ((deriv Tr.pl.ψ t) • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev
  have hD : ∀ m, m ≤ k + 1 → Tr.pl.Dlt m t = fderiv ℝ (Tr.pl.uSt t) 0 + ∑ i' ∈ Finset.range m,
      fderiv ℝ (Tr.pl.uL i' t) 0 := by
    intro m hm
    have hdu : ∀ i' ∈ Finset.range m, DifferentiableAt ℝ (Tr.pl.uL i' t) 0 := fun i' hi' ↦
      (h i' (by have := Finset.mem_range.mp hi'; omega)).diffu
    have hU : (Tr.pl.bg m t).U t = fun x ↦ Tr.pl.uSt t x + ∑ i' ∈ Finset.range m,
        Tr.pl.uL i' t x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
    rw [Tower.TowerData.Dlt, Layer.Background.D, hU,
        fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu]
  rw [hD (k + 1) le_rfl, hD k (by omega), Finset.sum_range_succ]; abel

/-- For `Am ≥ exp (-10⁻⁶) Af`, `ψ √(κ Af) ≤ (1 + 10⁻⁶) ψ √(κ Am)`. -/
private theorem realisedBox_of_dressedManoeuvreRing_aux_sigflat (ψ κ Af Am : ℝ)
    (hκ : 0 < κ) (hAf : 0 < Af)
    (hAm : 0 < Am) (hψ : 0 < ψ)
    (h : Real.exp (-(1e-6 : ℝ)) * Af ≤ Am) : ψ * Real.sqrt (κ * Af) ≤
      (1 + 1e-6) * (ψ * Real.sqrt (κ * Am)) := by
  have he6 : (1 : ℝ) ≤ (1 + 1e-6) ^ 2 * Real.exp (-(1e-6 : ℝ)) := by cega
  have hκA : κ * Af ≤ (1 + 1e-6) ^ 2 * (κ * Am) := by
    have h0 : 0 ≤ κ * Af := (mul_pos hκ hAf).le
    calc κ * Af ≤
          κ * Af * ((1 + 1e-6) ^ 2 * Real.exp (-(1e-6 : ℝ))) := le_mul_of_one_le_right h0 he6
      _ = (1 + 1e-6) ^ 2 * (κ * (Real.exp (-(1e-6 : ℝ)) * Af)) := by ring
      _ ≤ (1 + 1e-6) ^ 2 * (κ * Am) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hκ.le) (by positivity)
  have hσ2 : (ψ * Real.sqrt (κ * Af)) ^ 2 ≤ ((1 + 1e-6) * (ψ * Real.sqrt (κ * Am))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hκ hAf).le,
        Real.sq_sqrt (mul_pos hκ hAm).le]
    have hψ2 : 0 ≤ ψ ^ 2 := sq_nonneg _
    calc ψ ^ 2 * (κ * Af) ≤ ψ ^ 2 * ((1 + 1e-6) ^ 2 * (κ * Am)) := mul_le_mul_of_nonneg_left hκA hψ2
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hσ2

/-- `|X q - 1| ≤ 1.41·10⁻³` and `|q - 1| ≤ 10⁻⁶` give `|X - 1| ≤ 0.0015`. -/
private theorem realisedBox_of_dressedManoeuvreRing_aux_ratio (X q : ℝ) (hE : |X * q - 1| ≤ 1.41e-3)
    (hq : |q - 1| ≤ 1e-6) :
    |X - 1| ≤ 0.0015 := by
  have h3 : 1 - 1e-6 ≤ q := by have := (abs_le.mp hq).1; linarith
  have hqpos : 0 < q := by linarith
  have hid : X - 1 = ((X * q - 1) + (1 - q)) / q := by field_simp; ring
  rw [hid, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  have h1 : |X * q - 1 + (1 - q)| ≤ |X * q - 1| + |1 - q| := abs_add_le _ _
  have h2 : |1 - q| ≤ 1e-6 := by rw [abs_sub_comm]; exact hq
  nlinarith

/-- `|Q - 1| ≤ 1.41·10⁻³`, `|c - 1| ≤ 10⁻⁶` and `|R - Q / c| ≤ 10⁻¹²` give `|R - 1| ≤ 0.0015`. -/
private theorem realisedBox_of_dressedManoeuvreRing_aux_ratio2 (R Q c : ℝ) (hQ : |Q - 1| ≤ 1.41e-3)
    (hc : |c - 1| ≤ 1e-6)
    (hT : |R - Q / c| ≤ 1e-12) : |R - 1| ≤ 0.0015 := by
  have h3 : 1 - 1e-6 ≤ c := by have := (abs_le.mp hc).1; linarith
  have hcpos : 0 < c := by linarith
  have hsplit : R - 1 = ((Q - 1) + (1 - c)) / c + (R - Q / c) := by field_simp; ring
  rw [hsplit]
  have h1c : |((Q - 1) + (1 - c)) / c| ≤ 0.00142 := by
    rw [abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
    have h1 : |Q - 1 + (1 - c)| ≤ |Q - 1| + |1 - c| := abs_add_le _ _
    have h2 : |1 - c| ≤ 1e-6 := by rw [abs_sub_comm]; exact hc
    nlinarith
  calc |((Q - 1) + (1 - c)) / c + (R - Q / c)| ≤ |((Q - 1) + (1 - c)) / c| + |R -
        Q / c| := abs_add_le _ _
    _ ≤ 0.00142 + 1e-12 := add_le_add h1c hT
    _ ≤ 0.0015 := by norm_num

/-- Algebraic identity for the difference of the two forms of the second dressing coefficient. -/
private theorem realisedBox_of_dressedManoeuvreRing_aux_T2id (σc σ c kms ψ ξ2 Af fD ipn ips : ℝ)
    (hc : c ≠ 0) (hσc : σc ≠ 0)
    (hkms : kms ≠ 0) (hψ : ψ ≠ 0) (hσ : σ ≠ 0) (hξ : ξ2 ≠ 0) (hAf : Af ≠ 0) :
    σc * (-ips / (ξ2 * Af)) * fD / (ψ * (σ / (σc * kms)) * (ψ * σ)) -
        σc * c * (-ipn / (ξ2 * Af)) * fD / (ψ * (σ / (σc * kms)) * (ψ * σ)) / c =
      σc ^ 2 * kms * (ipn - ips) * fD / (ξ2 * Af * ψ ^ 2 * σ ^ 2) := by grind

/-- The difference term of the second dressing coefficient is at most `10⁻¹²` when the residual `δ`
is at most `10⁻¹⁴ ψ (ψ σ)`. -/
private theorem realisedBox_of_dressedManoeuvreRing_aux_T2num (kms ip fD ξ ψ A σ δ : ℝ) (hψ : 0 < ψ)
    (hψ1 : ψ ≤ 1 / 100)
    (hξ : 0.7 ≤ ξ) (hip : |ip| ≤ ξ * δ) (hfD0 : 0 ≤ fD) (hfD : fD ≤ ψ ^ 2 + 49) (hk0 : 0 < kms)
    (hk1 : kms ≤ 1.0001)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1e-14 * ψ * (ψ * σ)) (hσA : σ ≤ A) (hA : 0 < A) :
    |kms * ip * fD / (ξ ^ 2 * ψ ^ 2 * A)| ≤ 1e-12 := by
  have hξpos : 0 < ξ := by linarith
  have hden : 0 < ξ ^ 2 * ψ ^ 2 * A := by positivity
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul, abs_mul,
      abs_of_pos hk0, abs_of_nonneg hfD0]
  have h1 : kms * |ip| * fD ≤ 1.0001 * (ξ * δ) * (ψ ^ 2 + 49) :=
    mul_le_mul (mul_le_mul hk1 hip (abs_nonneg _) (by norm_num)) hfD hfD0 (by positivity)
  have h49 : ψ ^ 2 + 49 ≤ 50 := by nlinarith
  have h2 : ξ * δ ≤ ξ * (1e-14 * ψ * (ψ * A)) :=
    mul_le_mul_of_nonneg_left (hδ.trans (by nlinarith [mul_pos hψ hψ])) hξpos.le
  have h3 : 1.0001 * (ξ * δ) * (ψ ^ 2 + 49) ≤ 1.0001 * (ξ * (1e-14 * ψ * (ψ * A))) * 50 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h49 (by positivity) (by positivity)
  have h4 : 1.0001 * (ξ * (1e-14 * ψ * (ψ * A))) * 50 ≤ 1e-12 * (ξ ^ 2 * ψ ^ 2 * A) := by
    nlinarith [hden]
  linarith

/-- The realised dressing lies in its box: on a dressed manoeuvre up to `ts`, the realised
coefficients satisfy `|realEps1|, |realEps2|, |realEps3| ≤ 0.0015`, `|realLam| ≤ 3.2·10⁻⁴` and
`|realEta| ≤ 10⁻¹⁰` at every slow time. -/
theorem realisedBox_of_dressedManoeuvreRing
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (δE δM : ℝ)
    (hδM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δM ∧
      δM ≤ δE ∧ δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧ δM ≤ 1e-12 * T'.pl.psi0 (k + 1))
    (hEsep : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEk : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δM)
    (hhessΓ : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Ioc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.GamFlat m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m' u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hκC : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hcross : ∀ s ∈ Ioc (T.pl.t k) ts, T'.pl.LeverCross (T'.epsJRing Cε) k s)
    (hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11)
    (hwinF : ∀ s ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))),
      T'.pl.tauTilt k s = 0 ∧ T'.pl.Omega k s = 0 ∧ T'.pl.xiN k s = (T'.pl.xiN k s 1) • e 1 ∧
          0 < T'.pl.xiN k s 1 ∧
      0 < inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) ∧ -1 ≤ T'.pl.childZ k s ∧
          T'.pl.childZ k s ≤ 1 ∧
      0.993 ≤ T'.pl.khat k s ∧ T'.pl.khat k s ≤ 1.0001)
    (hdmAll : ∀ U ∈ Icc (T'.pl.manStart (k + 1)) ts, DressedManoeuvreRing T' k U t₁) :
    ∀ s ∈ Icc 0 (T'.pl.slow k ts),
      |T'.pl.realEps1 k s| ≤ 0.0015 ∧ |T'.pl.realEps2 k s| ≤ 0.0015 ∧
          |T'.pl.realEps3 k s| ≤ 0.0015 ∧
        |T'.pl.realLam k s| ≤ 3.2e-4 ∧ |T'.pl.realEta k s| ≤ 1e-10 := by
  intro s hs
  obtain ⟨hκ, hk, htk', ht0D, _, _, htInk1, _, _, hlay, -, -, hψ0, -, -, hAflat0⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hSR := hD.state.1
  set ms := T'.pl.manStart (k + 1)
  obtain ⟨-, -, -, htms, hink, _, -, -, -, -, hAf4, -, -, -, -, hxik, -, -, hAms, hψ₀, hψ1, hϖpos,
      -, -, hconjB, hGres, hΩms,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -, -⟩ :=
    manR_laws K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁ hrun
      hB' hreg ts hts htk hrec
      hcar hgrow hms hexc δE δM hδM hhessΓ hκC hthrConj
  set σ : ℝ := Real.sqrt (κc * T'.pl.Agrad k ms) with hσ_def
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hϖ : T'.pl.varpiS k = T'.pl.psi0 (k + 1) * σ := rfl
  have hslow : T'.pl.slow k ts = T'.pl.varpiS k * (ts - ms) := by rfl
  have hms : ms ≤ ts := by linarith
  set u := T'.pl.ofSlow k s
  have huq : u = ms + s / T'.pl.varpiS k := rfl
  have hu : u ∈ Icc ms ts := by
    refine ⟨by rw [huq]; have := div_nonneg hs.1 hϖpos.le; linarith only [this], ?_⟩
    rw [huq]
    have h2 : s / T'.pl.varpiS k ≤ ts - ms := by
      rw [div_le_iff₀ hϖpos]; have := hs.2; rw [hslow] at this; linarith only [this]
    linarith only [h2]
  have huS : u ∈ Icc (T.pl.t k) ts := ⟨htms.le.trans hu.1, hu.2⟩
  have huIoc : u ∈ Ioc (T.pl.t k) ts := ⟨lt_of_lt_of_le htms hu.1, hu.2⟩
  have hmsS : ms ∈ Icc (T.pl.t k) ts := ⟨htms.le, hms⟩
  have hcapU : ∀ v ∈ Icc ms ts, |T'.pl.childC k v| ≤ 7 := by
    intro v hv
    obtain ⟨-, -, -, hcap, -, -, -, -, hlow, -, -, -⟩ := hdmAll v hv
    have h1 := hlow v ⟨hv.1, le_rfl⟩
    rw [abs_le]; exact ⟨by linarith only [h1, hψ1, hψ₀], hcap⟩
  have hlevU : ∀ v ∈ Icc (T.pl.t k) ts, 0 <
      inner ℝ (perp (T'.pl.xiN (k + 1) v)) (T'.pl.xiN k v) := by
    intro v hv
    rcases le_or_gt v ms with hle | hgt
    · exact (hwinF v ⟨hv.1, le_min hv.2 hle⟩).2.2.2.2.1
    · exact (hdmAll v ⟨hgt.le, hv.2⟩).2.2.2.2.1 v ⟨hgt.le, le_rfl⟩
  have hkhatU : ∀ v ∈ Icc ms ts, 1 / 2 ≤ T'.pl.khat k v := fun v hv ↦ by
    have := ((hdmAll v hv).2.2.2.2.2.2.1 v ⟨hv.1, le_rfl⟩).1; linarith only [this]
  obtain ⟨-, -, -, -, -, -, -, hkhat0⟩ := hwinF ms ⟨htms.le, le_min hms le_rfl⟩
  obtain ⟨hA1, -, _, hE⟩ :=
    manR_eps K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD
        c T' t₁ hrun hB'
    hreg ts hts htk helapsed hov hrec hcar hgrow hms haman hexc δE δM hδM hEsep hEk hhessΓ hκC
      hcross hthrConj ts ⟨hms, le_rfl⟩
    hcapU hlevU hkhatU hkhat0 u hu
  dsimp only at hE
  have hEu : |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) *
      (T'.pl.Agrad k u / T'.pl.Agrad k ms) - 1| ≤ 1.41e-3 ∧
      |Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1| ≤ 1.41e-3 ∧
      |T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
            ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) *
            T'.pl.khat k u / T'.pl.varpiS k - 1| ≤ 1.41e-3 := by
    rcases Nat.lt_or_ge k 2 with h1 | h2
    · exact hE.1 (by omega)
    · obtain ⟨a, b', c'⟩ := hE.2 h2; exact ⟨a.trans (by norm_num), b'.trans (by norm_num),
          c'.trans (by norm_num)⟩
  obtain ⟨-, hE2, hE3⟩ := hEu
  have hq := (hκC u huS).2
  have hc := manR_conjChild K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD
      c T' t₁ hrun hreg ts hts htk
    hgrow u huS
  have hqpos : 0 < (T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) := by
    have := (abs_le.mp hq).1; linarith only [this]
  have hcpos : 0 < T'.conjFactor (k + 1) u := by have := (abs_le.mp hc).1; linarith only [this]
  obtain ⟨hbud, -, -, -, -⟩ :=
    manR_budget K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁
      hrun hB' hreg ts hts htk helapsed hov
      hrec hcar hgrow hms haman hexc ts ⟨hms, le_rfl⟩ hcapU hlevU hkhatU
  obtain ⟨hcapu, hxi0, hlin, hadd⟩ := hbud u hu
  obtain ⟨hcondu, -, hjets⟩ := hrec u huS
  have hwu : T'.pl.xiN k u ≠ 0 := hxik u ⟨hink.trans huS.1, huS.2.trans hts.2⟩
  have hDu : inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ≠ 0 := (hlevU u huS).ne'
  have hCu : T'.pl.childC k u = T'.pl.psi0 (k + 1) *
      (inner ℝ (T'.pl.xiN (k + 1) u) (T'.pl.xiN k u) /
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) := by
    have hr : (‖T'.pl.xiN k u‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hwu)
    change T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) u)
        ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) /
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) = _
    rw [inner_smul_right, inner_smul_right, mul_div_assoc, mul_div_mul_left _ _ hr]
  have hΩk : |T'.pl.Omega k u| ≤ 3.3 * T'.pl.sigmaFlat k :=
    (hcondu.2.2.1 k hk le_rfl).1.Omega_le u ⟨hink.trans huS.1, le_rfl⟩ (by rw [htk']; exact huS.1)
  have hAf : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
  obtain ⟨hcondms, -, -⟩ := hrec ms hmsS
  have hAw := (hcondms.2.2.2.2.1 ms ⟨htms.le, le_rfl⟩).1
  have hA1ms : Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat k ≤ T'.pl.Agrad k ms := by
    rw [le_div_iff₀ hAf] at hAw; exact hAw
  have hσflat : T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k ≤ (1 + 1e-6) * T'.pl.varpiS k :=
    realisedBox_of_dressedManoeuvreRing_aux_sigflat _ κc _ _ hκ hAf hAms hψ₀ hA1ms
  have hDlt : T'.pl.Dlt (k + 1) u - T'.pl.Dlt k u = fderiv ℝ (T'.pl.uL k u) 0 :=
    realisedBox_of_dressedManoeuvreRing_aux_DltSucc T' (T'.epsJRing Cε) k u hjets
  obtain ⟨hΛfin, hηfin⟩ := realisedBox_of_dressedManoeuvreRing_aux_bound T' k hκ (T'.epsJRing Cε) u
      0 (T'.pl.Dlt k u)
    (T'.pl.Dlt (k + 1) u) hψ₀ hψ1 hAms hϖpos hΩms hwu hDu hCu hcapu hxi0 hlin hadd hjets
    (by rw [hDlt, sub_self, norm_zero]) (by rw [sub_self, norm_zero]) (hcross u huIoc)
      (hconjB u huS) hΩk hσflat
    (mul_pos (mul_pos (by norm_num) hψ₀) hϖpos).le
  have hΛb : |T'.pl.realLam k s| ≤ 3.2e-4 := by
    have hle : (1 + 2e-7) * (if k = 1 then (3.0e-4 : ℝ) else 3.5e-12) + 4e-16 ≤ 3.2e-4 := by
      split_ifs <;> norm_num
    exact hΛfin.trans hle
  have hηb : |T'.pl.realEta k s| ≤ 1e-10 := by
    have hle : (1 + 2e-7) * (if k = 1 then (5e-11 : ℝ) else 6e-12) + 3.4e-11 ≤ 1e-10 := by
      split_ifs <;> norm_num
    exact hηfin.trans hle
  have h1b : |T'.pl.realEps1 k s| ≤ 0.0015 := by
    unfold Tower.TowerData.realEps1
    exact hA1.trans (by norm_num)
  set q : ℝ := (T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) with hq_def
  set X3 : ℝ := T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
      T'.pl.khat k u / T'.pl.varpiS k
    with hX3
  have h3b : |T'.pl.realEps3 k s| ≤ 0.0015 := by
    unfold Tower.TowerData.realEps3
    have hXeq : T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) /
          T'.pl.varpiS k = X3 := rfl
    rw [hXeq]
    have hprod : T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
        q * T'.pl.khat k u /
        T'.pl.varpiS k = X3 * q := by rw [hX3]; ring
    rw [hprod] at hE3
    exact realisedBox_of_dressedManoeuvreRing_aux_ratio X3 q hE3 hq
  have h2b : |T'.pl.realEps2 k s| ≤ 0.0015 := by
    unfold Tower.TowerData.realEps2
    set ξf : R2 := T'.pl.xiN (k + 1) u
    set Gn : R2 := (T'.nbg (k + 1) u).G u
    set Gs : R2 := T'.pl.Glt (k + 1) u
    set Af : ℝ := T'.pl.Aflat4 (k + 1)
    set σc : ℝ := Real.sqrt (κc * Af)
    set ψ₀ : ℝ := T'.pl.psi0 (k + 1)
    set fD : ℝ := feedDen ψ₀ (T'.pl.childC k u)
    set lam : ℝ := T'.pl.levelScale k
    set c : ℝ := T'.conjFactor (k + 1) u
    set kms : ℝ := T'.pl.khat k ms
    set Dn : ℝ := ψ₀ * lam * T'.pl.varpiS k with hDn
    have hAfpos : 0 < Af := hAf4
    have hσcpos : 0 < σc := Real.sqrt_pos.2 (mul_pos hκ hAfpos)
    have hkmspos : 0 < kms := by linarith only [hkhat0.1]
    have hlam_eq : lam = σ / (σc * kms) := rfl
    obtain ⟨Rg, hKg, -, Kg, hRHg, -⟩ := (hgrow ts ⟨htk, le_rfl⟩).1
    have huE : u ∈ Icc (T'.pl.tIn (k + 1)) ts := ⟨by rw [htInk1]; exact huS.1, hu.2⟩
    have hξn : (0.7 : ℝ) ≤ ‖ξf‖ := by
      have h := (hRHg.stretch u huE).1
      rw [← hKg.xiN_eq u huE] at h
      have h2 : (0.7 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
      exact h2.trans h
    have hG : ‖Gn - Gs‖ ≤ δM := (hGres u huIoc).2
    have hinner : |inner ℝ (perp ξf) (Gn - Gs)| ≤ ‖ξf‖ * δM := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Tower.frame2D_facts_aux_norm_perp]
      exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
    have hfDle : fD ≤ ψ₀ ^ 2 + 49 := by
      change ψ₀ ^ 2 + T'.pl.childC k u ^ 2 ≤ ψ₀ ^ 2 + 49
      have : T'.pl.childC k u ^ 2 ≤ 7 ^ 2 := by cega
      linarith only [this]
    have hfD0 : 0 ≤ fD := by change 0 ≤ ψ₀ ^ 2 + T'.pl.childC k u ^ 2; positivity
    have hσc2 : σc ^ 2 = κc * Af := Real.sq_sqrt (mul_pos hκ hAfpos).le
    have hσ2 : σ ^ 2 = κc * T'.pl.Agrad k ms := Real.sq_sqrt (mul_pos hκ hAms).le
    have hT2 : σc * (-(inner ℝ (perp ξf) Gs) / (‖ξf‖ ^ 2 * Af)) * fD / Dn -
        (σc * c * (-(inner ℝ (perp ξf) Gn) / (‖ξf‖ ^ 2 * Af)) * fD / Dn) / c =
        kms * inner ℝ (perp ξf) (Gn - Gs) * fD / (‖ξf‖ ^ 2 * ψ₀ ^ 2 * T'.pl.Agrad k ms) := by
      rw [hDn, hlam_eq, hϖ, realisedBox_of_dressedManoeuvreRing_aux_T2id σc σ c kms _
          (‖ξf‖ ^ 2) Af fD
        (inner ℝ (perp ξf) Gn) (inner ℝ (perp ξf) Gs) hcpos.ne' hσcpos.ne' hkmspos.ne' hψ₀.ne'
          hσpos.ne' (by positivity)
        hAfpos.ne', inner_sub_right, hσc2, hσ2]
      field_simp
    have hA0ge : 1 ≤ T.pl.base.A0 := T.pl.base.A0_ge
    have hnorm : κc * T.pl.base.A0 = 1e5 := hD.base.normalisation
    have hκle : κc ≤ 1e5 := by
      have := mul_le_mul_of_nonneg_left hA0ge hκ.le; linarith only [this, hnorm]
    obtain ⟨hchain, -, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
    have hAflk : (1e10 : ℝ) ≤ T'.pl.Aflat k := by
      have h := hchain 0 k (Nat.zero_le _) le_rfl
      rw [Nat.sub_zero, hAflat0] at h
      rw [(hlay k le_rfl).2.1]
      have h10 : (1e10 : ℝ) ≤ (1e10 : ℝ) ^ k := by
        calc (1e10 : ℝ) = (1e10 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (1e10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have h11 : (1e10 : ℝ) ^ k ≤ T.pl.base.A0 * (1e10 : ℝ) ^ k :=
        le_mul_of_one_le_left (by positivity) hA0ge
      linarith only [h, h10, h11]
    have he6 : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
      have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith only [this]
    have hAmsge : (1e5 : ℝ) ≤ T'.pl.Agrad k ms := by
      have h1 : 0.999 * T'.pl.Aflat k ≤ T'.pl.Agrad k ms :=
        le_trans (mul_le_mul_of_nonneg_right he6 hAf.le) hA1ms
      linarith only [h1, hAflk]
    have hσle : σ ≤ T'.pl.Agrad k ms := by
      rw [hσ_def, Real.sqrt_le_left (by linarith)]
      have h1 : κc ≤ T'.pl.Agrad k ms := by linarith only [hκle, hAmsge]
      have h2 := mul_le_mul_of_nonneg_right h1 hAms.le
      rw [sq]; exact h2
    have hδ : δM ≤ 1e-14 * ψ₀ * (ψ₀ * σ) := by have := hδM.2.2.1; rwa [hϖ] at this
    have hδ0 : 0 ≤ δM := (norm_nonneg _).trans hG
    have hT2b : |kms * inner ℝ (perp ξf) (Gn - Gs) * fD / (‖ξf‖ ^ 2 * ψ₀ ^ 2 * T'.pl.Agrad k ms)| ≤
        1e-12 :=
      realisedBox_of_dressedManoeuvreRing_aux_T2num kms _ fD ‖ξf‖ ψ₀ _ σ δM hψ₀ hψ1 hξn hinner hfD0
        hfDle hkmspos hkhat0.2 hδ0 hδ
        hσle hAms
    set R : ℝ := σc * (-(inner ℝ (perp ξf) Gs) / (‖ξf‖ ^ 2 * Af)) * fD / Dn with hR
    set Q : ℝ := σc * c * (-(inner ℝ (perp ξf) Gn) / (‖ξf‖ ^ 2 * Af)) * fD / Dn with hQ
    have hT : |R - Q / c| ≤ 1e-12 := by rw [hR, hQ, hT2]; exact hT2b
    exact realisedBox_of_dressedManoeuvreRing_aux_ratio2 R Q c hE2 hc hT
  exact ⟨h1b, h2b, h3b, hΛb, hηb⟩

end Chain
end Tower
end EulerBlowup.Ring
