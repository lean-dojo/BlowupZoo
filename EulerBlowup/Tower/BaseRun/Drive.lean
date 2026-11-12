/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Tower.BaseRun.Selection.Crossing

public import EulerBlowup.Tower.BaseRun.Drive.BaseDrive

/-!
# The reference run cell

There is a base run with the run facts relative to the reference prefix, with radius at most
`ρ_max`, that reaches slow time `8/5` exactly at its end (`base_exists_cell_href`). The level drift
and the crossing window are in `EulerBlowup.Tower.BaseRun.Drive.CrossingWindow`, and the base
drive in `EulerBlowup.Tower.BaseRun.Drive.BaseDrive`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Reference run cell: there is a base run with the run facts relative to the reference prefix,
with radius at most `ρ_max`, that reaches slow time `8/5` exactly at its end. -/
theorem base_exists_cell_href (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW)
    (p : Tower.BaseParams)
    (Tref : TowerData g b.kapC Pr) (Λ₀ : ℝ)
    (hTref : Tref.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₀)
    (run : ControlMember flatScheme → TowerData g b.kapC Pr) (εR ηR : ℝ)
    (hfam : 0 ≤ εR ∧ εR ≤ 0.0008 ∧ 0 ≤ ηR ∧ ηR ≤ 0.0002 ∧
            (∀ c, c.D ≤ rbD2 → (run c).pl.base = p ∧ (run c).BaseOKRing Cg b ∧
              ((run c).pl.P 1).β = 1 / 80 ∧
              (run c).IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c
                (1 / 80) ((run c).pl.P 1).Λ ((run c).pl.P 1).aPrev) ∧
            (∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1),
              Tower.BaseDrive (run c).pl (run c).pl s ∧
              |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-4) ∧
            (∀ c, c.D ≤ rbD2 → Tower.TowerData.landingFn flatScheme 0 (fun _ ↦ (run c).pl) c.D = 0 →
              ∃ ε > 0, (run c).IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop
                  (run c) 0 c (1 / 80) ((run c).pl.P 1).Λ ((run c).pl.P 1).aPrev
                  ((run c).pl.t 1 + ε) ∧
              (run c).RunRegular 0 ((run c).pl.t 1 + ε) ∧
              ContDiffOn ℝ ∞ (run c).pl.ψ (Icc 0 ((run c).pl.t 1 + ε)) ∧
              ∀ t' ∈ Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε),
                HasDerivWithinAt (run c).pl.ψ (-((run c).StrueR 1 t'))
                  (Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε)) t') ∧
            (∀ c, c.D ≤ rbD2 → ∃ dR : ReducedSystem.Dressing, dR.IsC1 ∧ dR.InAdditiveBox εR ηR ∧
              ReducedSystem.SolvesDressedRs ((run c).pl.psi0 1) dR (fun s ↦
                  (run c).pl.ψ ((run c).pl.ofSlow 0 s) / (run c).pl.psi0 1)
                ((run c).pl.zOf 0) 0 ((run c).pl.slow 0 ((run c).pl.t 1)) ∧
              (run c).pl.zOf 0 0 = rsInit ((run c).pl.psi0 1) 0
                  ((run c).pl.growth 1 ((run c).pl.manStart 1))
                (Real.tanh (Real.sqrt (b.kapC * p.A0) * (run c).pl.manStart 1) * (run c).pl.growth 1
                  ((run c).pl.manStart 1))) ∧
            ContinuousOn (Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl))
                  (Icc flatScheme.u0 rbD2) ∧
            (∀ c, c.D ≤ rbD2 → Tref.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop
                  (run c) 0 c (1 / 80) (Tref.pl.P 1).Λ (Tref.pl.P 1).aPrev ∧
              Evolution.RunsAgreeUpTo Tref (run c) 0 (Tref.pl.manStart 1) ∧
              (run c).node 2 ((run c).pl.t 1) = (run c).xc ((run c).pl.t 1) ∧
                  (run c).RunRegular 0 ((run c).pl.t 1) ∧
              Tower.BaseDrive Tref.pl (run c).pl ((run c).pl.t 1) ∧
              ∀ u ∈ Icc ((run c).pl.manStart 1) ((run c).pl.t 1), 0 ≤ (run c).pl.ψ u ∧
                  (run c).pl.ψ u ≤ 1.35 * (run c).pl.psi0 1))
    (cstar : ControlMember flatScheme)
    (hsel : cstar.D ∈ Icc rbZlo rbZhi ∧
            Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl) cstar.D = 0 ∧
            (∀ D, flatScheme.u0 ≤ D → D < cstar.D →
                  0 < Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl) D) ∧
            (run cstar).pl.whatD 1 ((run cstar).pl.t 1) = 0 ∧
            (∀ u ∈ Ico ((run cstar).pl.manStart 1) ((run cstar).pl.t 1), 0 <
                  (run cstar).pl.whatD 1 u) ∧
            (run cstar).pl.clock 0 ((run cstar).pl.t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
            (run cstar).pl.delta 0 ((run cstar).pl.t 1) ∈
                  Icc (0.175 * (run cstar).pl.psi0 1) (0.311 * (run cstar).pl.psi0 1) ∧
            (run cstar).pl.psi0 1 * ‖(run cstar).pl.xiN 1 ((run cstar).pl.t 1)‖ ∈
                  Icc (3.2 : ℝ) 5.7 ∧
            (run cstar).pl.slow 0 ((run cstar).pl.t 1) ≤ 3.8 ∧
            (run cstar).pl.t 1 - (run cstar).pl.manStart 1 ≤
                  3.8 / ((run cstar).pl.psi0 1 * Real.sqrt (b.kapC * p.A0)) ∧
            0 < (run cstar).pl.growth 1 ((run cstar).pl.t 1) ∧
            ((run cstar).pl.xiN 1 ((run cstar).pl.t 1) =
                  ((run cstar).pl.xiN 1 ((run cstar).pl.t 1) 1) • e 1 ∧
              0 < (run cstar).pl.xiN 1 ((run cstar).pl.t 1) 1))
    (μr ρr κr : ℝ) (ρmax : ℝ) (hρr : ρr ≤ ρmax)
    (hfacts : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      Tref.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
                  (Tref.pl.P 1).Λ (Tref.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b → c.D ≤ rbD2 →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      T'.RunRegular 0 t₁ → Evolution.RunsAgreeUpTo Tref T' 0 (min t₁ (Tref.pl.manStart 1)) →
                  t₁ ≤ T'.pl.t 1 → Tref.pl.manStart 1 ≤ t₁ →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
      (∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D) →
      Tref.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c
                  t₁ μr ρr κr κr) :
    ∃ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ μδ ρ κδ Kφ : ℝ),
      Tref.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ
                  Kφ ∧ ρ ≤ ρmax ∧ T'.pl.ofSlow 0 (8 / 5) = t₁ := by
  have hZ : rbZhi ≤ rbD2 := by unfold rbZhi rbD2; norm_num
  have hDhi : cstar.D ≤ rbD2 := hsel.1.2.trans hZ
  have hDlo : (0.2 : ℝ) ≤ cstar.D := cstar.lo
  obtain ⟨-, hεR, -, hηR, hmem, -, -, hdress, -, hlast⟩ := hfam
  obtain ⟨hbase, hB', -, -⟩ := hmem cstar hDhi
  obtain ⟨hStage, hag, -, hreg1, -, -⟩ := hlast cstar hDhi
  obtain ⟨dR, hdR, hbox, hsol, hinit⟩ := hdress cstar hDhi
  have ht00 : Tref.pl.t 0 = 0 := hTref.t_zero
  have ht0 : 0 ≤ Tref.pl.t 0 := le_of_eq ht00.symm
  have hmono0 : MonotoneOn Tref.pl.t {i | i ≤ 0} := fun i hi j hj _ ↦ by grind
  have htD := hStage.tD_gt
  have ht1 : Tref.pl.t 0 < (run cstar).pl.t 1 := htD.1.trans htD.2
  have hmsT : (run cstar).pl.manStart 1 ≤ (run cstar).pl.t 1 := htD.2.le
  have hprT : Tref.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run cstar) 0
      cstar (1 / 80) (Tref.pl.P 1).Λ
      (Tref.pl.P 1).aPrev ((run cstar).pl.t 1) :=
    isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b Tref (run cstar) 0 cstar _ _ _ hStage ht0 ht0
      hmono0 _ ⟨ht1.le, le_rfl⟩
  have hmsEq : Tref.pl.manStart 1 = (run cstar).pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hmsref : Tref.pl.manStart 1 ≤ (run cstar).pl.t 1 := by rw [hmsEq]; exact hmsT
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars (run cstar) hB'
  have hψpos : 0 < (run cstar).pl.psi0 1 := by rw [hψeq]; positivity
  have hψ1 : (run cstar).pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < (run cstar).pl.varpiS 0 := by rw [hϖeq]; positivity
  have hslowdef : ∀ t, (run cstar).pl.slow 0 t =
      (run cstar).pl.varpiS 0 * (t - (run cstar).pl.manStart 1) := fun _ ↦ rfl
  have hofSlow : ∀ s, (run cstar).pl.ofSlow 0 s = (run cstar).pl.manStart 1 +
      s / (run cstar).pl.varpiS 0 := fun _ ↦ rfl
  have hofs : ∀ s, (run cstar).pl.slow 0 ((run cstar).pl.ofSlow 0 s) = s := fun s ↦ by grind
  have hofle : ∀ s, s ≤ (run cstar).pl.slow 0 ((run cstar).pl.t 1) → (run cstar).pl.ofSlow 0 s ≤
      (run cstar).pl.t 1 := fun s hs ↦ by
    rw [hslowdef] at hs; rw [hofSlow]
    have h2 : s / (run cstar).pl.varpiS 0 ≤ (run cstar).pl.t 1 - (run cstar).pl.manStart 1 := by
      rw [div_le_iff₀ hϖ, mul_comm]; exact hs
    linarith
  obtain ⟨ψref₀, -, -, hexc₀⟩ := hStage.manoeuvre
  obtain ⟨sv₀, σv₀, hsv₀, hbefore₀, hcross₀, -, -, hSD₀⟩ := hexc₀
  have hcr₀ : Evolution.Crossed (run cstar) 0 sv₀ := ⟨hsv₀, hbefore₀, hcross₀⟩
  have hpin : ∀ sv : ℝ, Evolution.Crossed (run cstar) 0 sv →
      (run cstar).pl.slow 0 ((run cstar).pl.t 1) ≤
      sv + cstar.D := by
    intro sv hcr
    have hsv_eq : sv₀ = sv := by
      rcases lt_trichotomy sv₀ sv with h | h | h
      · have a := hcr.2.1 sv₀ ⟨hsv₀.le, h⟩
        linarith [hcross₀]
      · exact h
      · have a := hbefore₀ sv ⟨hcr.1.le, h⟩
        linarith [hcr.2.2]
    rw [hSD₀, hsv_eq]
  have hsvt : (run cstar).pl.ofSlow 0 sv₀ ≤ (run cstar).pl.t 1 := hofle sv₀ (by rw [hSD₀]; linarith)
  have hinit' : (run cstar).pl.zOf 0 0 =
      rsInit ((run cstar).pl.psi0 1) 0 ((run cstar).pl.growth 1 ((run cstar).pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * (run cstar).pl.base.A0) * (run cstar).pl.manStart 1) *
        (run cstar).pl.growth 1 ((run cstar).pl.manStart 1)) := by grind
  obtain ⟨hsvI, -⟩ := base_sv_window_ring Cg b Kop hK χ₀ hχ η Tref (run cstar) cstar hW
      ((run cstar).pl.t 1)
    hprT hB' hmsref hag hϖ hψpos hψ1 dR hdR εR ηR hbox hεR hηR hsol hinit' sv₀ hcr₀ hsvt
  have h85 : 8 / 5 ≤ (run cstar).pl.slow 0 ((run cstar).pl.t 1) := by rw [hSD₀]; linarith [hsvI.1]
  have ht85le : (run cstar).pl.ofSlow 0 (8 / 5) ≤ (run cstar).pl.t 1 := hofle _ h85
  have hms85 : (run cstar).pl.manStart 1 ≤ (run cstar).pl.ofSlow 0 (8 / 5) := by
    rw [hofSlow]; have := div_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) hϖ.le; linarith
  have hmsref85 : Tref.pl.manStart 1 ≤ (run cstar).pl.ofSlow 0 (8 / 5) := by rw [hmsEq]; exact hms85
  have hslow85 : (run cstar).pl.slow 0 ((run cstar).pl.ofSlow 0 (8 / 5)) = 8 / 5 := hofs _
  have hhor : (run cstar).pl.ofSlow 0 (8 / 5) ≤ (run cstar).pl.manStart 1 +
      4 / (run cstar).pl.varpiS 0 := by
    grind
  have hpr85 : Tref.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run cstar) 0
      cstar (1 / 80) (Tref.pl.P 1).Λ
      (Tref.pl.P 1).aPrev ((run cstar).pl.ofSlow 0 (8 / 5)) :=
    isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b Tref (run cstar) 0 cstar _ _ _ hStage
      ht0 ht0 hmono0 _
      ⟨by rw [ht00]; linarith [hTref.manStart_pos], ht85le⟩
  have hreg85 : (run cstar).RunRegular 0 ((run cstar).pl.ofSlow 0 (8 / 5)) := hreg1.mono ht85le
  have hag85 : Evolution.RunsAgreeUpTo Tref (run cstar) 0
      (min ((run cstar).pl.ofSlow 0 (8 / 5)) (Tref.pl.manStart 1)) := by
    rw [min_eq_right hmsref85]; exact hag
  have hland85 : ∀ sv : ℝ, Evolution.Crossed (run cstar) 0 sv →
      (run cstar).pl.slow 0 ((run cstar).pl.ofSlow 0 (8 / 5)) ≤ sv + cstar.D :=
    fun sv hsv ↦ by rw [hslow85]; exact h85.trans (hpin sv hsv)
  have hmargin85 : ∀ sv : ℝ, Evolution.Crossed (run cstar) 0 sv →
      (run cstar).pl.slow 0 ((run cstar).pl.ofSlow 0 (8 / 5)) ≤ sv + cstar.D + 1 / 20 :=
    fun sv hsv ↦ by linarith [hland85 sv hsv]
  have hF := hfacts (run cstar) cstar ((run cstar).pl.ofSlow 0 (8 / 5)) hpr85 hB' hDhi hhor hreg85
      hag85 ht85le hmsref85
    hmargin85 hland85
  exact ⟨run cstar, cstar, (run cstar).pl.ofSlow 0 (8 / 5), μr, ρr, κr, κr, hF, hρr, rfl⟩

end EulerBlowup.Ring.Tower
