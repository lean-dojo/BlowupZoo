/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import EulerBlowup.Evolution.Repack.Phases
import EulerBlowup.Evolution.StageLaws.RecipeSmooth
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Evolution.LocalStep.Junction

/-!
# The local step of a ring stage

`local_step` is the local step of a ring stage. Given a partial run of stage `k` of the ring tower
up to `t₀` and the step facts `StepFacts`, it extends the run by a requested amount up to `η`,
solving the tower system as a Volterra equation, and falls short only at a time where the stage law
switches phase (`SwitchAt`). The extended tower keeps the base, the regularity of the run and the
agreement with the old run up to `t₀`.

The glued path is in the smooth path class up to `t₀ + η` (`local_step_aux_smooth`), and the
coefficient `Cof` and the over-tilt control are continuous while the level stays nonzero
(`local_step_aux_Cof_continuousOn`, `local_step_aux_overTilt_cont`). The history rows
`local_step_aux_histRows` and the identification of the steering law are in
`EulerBlowup.Evolution.LocalStep.History`, the rate bound `local_step_law_rate` and the glued
rows in `EulerBlowup.Evolution.LocalStep.Glue`, and the smoothness at the junction
`local_step_aux_join` in `EulerBlowup.Evolution.LocalStep.Junction`.

## The step: the ring tower in time

The sixth step evolves the ring tower through a stage: it extends a partial run in time, and proves
the rows that the PDE predicates of the tower stand for.

### Main definitions of the step

* `EulerBlowup.Ring.Evolution.StepFacts`: the step facts of a stage `k ≥ 1`.
* `EulerBlowup.Ring.Tower.PDEIface.ofPDE`: the interface `PDEIface` through which the ring tower
  reads the facts that the rows supply: the stage PDE, the smallness of the force, the realised
  fields and the built child.

### Main results of the step

* `EulerBlowup.Ring.Evolution.local_step`: a partial run of a stage up to `t₀` with the step facts
  extends to a partial run up to `t₀ + δ'` with `0 < δ' ≤ η`. The extension keeps the base and the
  regularity of the run, parks the unborn nodes at the centre, agrees with the old run up to `t₀`,
  and stops short of `η` only at a phase switch.
* `EulerBlowup.Ring.Tower.PDEIface.ofPDE_isLocal`: the predicates of `PDEIface.ofPDE` pass to any
  tower that agrees through the stage.

### How the step works

`EulerBlowup.Evolution.LocalStep` is the ring form of the planar local step: it solves the tower
system as a Volterra equation and glues the solution to the old run, and
`EulerBlowup/Evolution/Repack/` writes the solved step back into the tower data, phase by phase.
`EulerBlowup/Evolution/StageLaws/` holds the steering laws of a stage and its initial run;
`EulerBlowup.Evolution.RawRecipe` and `EulerBlowup/Evolution/RecipeRegR/` the ring recipe on raw
kinematic data and its regularity; `EulerBlowup/Evolution/Tower/` the smoothness and the Lipschitz
dependence of the tower layers on the path; `EulerBlowup/Evolution/MemberRuns/` the agreement of the
runs of different control members before the crossing; and `EulerBlowup.Evolution.HistoryDict` the
dictionary between the recorded tower and the fields rebuilt from its history.

`EulerBlowup/Evolution/PDE/` proves the rows: the background rows above the threshold, the node and
jet rows, the row of the growing layer and the `C^2` bridge of the parked layers, and defines
`PDEIface.ofPDE` from them.

### Earlier and later steps

Evolution takes the steering flow from `EulerBlowup/Steering/`, the layers from `EulerBlowup/Layer/`
and the tower data and runs from `EulerBlowup/TowerData/`. `EulerBlowup/StageStep/` uses the local
step, the stage laws, the member runs and the rows; `EulerBlowup/Tower/` uses the local step, the
background and jet rows and the initial run; `EulerBlowup/SolutionConstruction/` uses
`PDEIface.ofPDE`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- The glued path is in the smooth path class up to `t₀ + η` and its rate is smooth there. -/
theorem local_step_aux_smooth {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η : ℝ)
    (hη : 0 < η) (ht₀ : T.pl.t k ≤ t₀)
    (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular k t₀)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (ht₀0 : 0 < t₀)
    (hpre : SolvesStagePre Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hpost : SolvesStagePost Kop χ₀ hχ T T' b k pn c t₀ Γ) (pd : PhaseData)
    (hpd : pd.InBox Γ.box) (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + η) (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + η)) t)
    (hjoin : t₀ = T.pl.t k →
      ∃ ε > 0, T.pl.t k + ε ≤ t₀ + η ∧ ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (T.pl.t k + ε)) ∧
        ContDiffOn ℝ ∞ (xcOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 (T.pl.t k + ε)) ∧
        ContDiffOn ℝ ∞ (cOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 (T.pl.t k + ε)))
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ f
      (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (T.pl.t k) (t₀ + η))
    (htraj : ∀ t ∈ Icc (T.pl.t k) (t₀ + η),
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T b k pn Γ.box.Tera) (f t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T b k pn Γ.box.Tera) (f t) ∧
        pd.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) ∧
        Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) < pd.Chi)) :
    PathClass (frameOf T b k pn Γ.box.Tera) ⊤ f (t₀ + η) ∧
      ContDiffOn ℝ ∞ (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (Icc 0 (t₀ + η)) := by
  classical
  set ops := recipeOps g Pr κc χ₀ hχ
  set Z := historyOf T T' b k pn Γ.box.Tera
  set tk := T.pl.t k
  have hFr := hSF.frameOK
  have hbox := hSF.boxOK
  have opsN : RingRecipeOpsN Pr κc ops := recipeOpsN Pr κc χ₀ hχ
  have htk0 : 0 ≤ tk := hSF.tk_nonneg
  have ht0 : 0 < t₀ := ht₀0
  have hT' : t₀ < t₀ + η := by linarith
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htIn : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 → (frameOf T b k pn Γ.box.Tera).tIn m ≤
      tk := fun m hm ↦ by
    have hm' : m ≤ k + 1 := hm
    have h1 := hFr.tIn_mono m (k + 1) hm'
    rw [hFtIn (k + 1) le_rfl, show T.pl.tIn (k + 1) = T.pl.t k from by rfl] at h1
    exact h1
  have htIn' : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
      (frameOf T b k pn Γ.box.Tera).tIn m < t₀ + η :=
    fun m hm ↦ (htIn m hm).trans_lt (ht₀.trans_lt hT')
  obtain ⟨gψ, gυh, gυc, glaw, gOm, gc0, gxc, gnode, gX, gY, gR⟩ :=
    local_step_aux_gluedRows Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η hη ht₀ hroom hrun hB' hSF
      ht₀0 hpre hpost pd hpd hsv hcons f hadm hode
      htraj
  set υf : ℝ → ℝ := rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f
  obtain ⟨ε, hε, hεT, hψ0, hxc0, hc00⟩ : ∃ ε > 0, tk + ε ≤ t₀ + η ∧
      ContDiffOn ℝ ∞ (ψOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 (tk + ε)) ∧
      ContDiffOn ℝ ∞ (xcOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 (tk + ε)) ∧
      ContDiffOn ℝ ∞ (cOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 (tk + ε)) := by
    rcases eq_or_lt_of_le ht₀ with heq | hlt
    · obtain ⟨ε, hε, h1, h2, h3, h4⟩ := hjoin heq.symm
      exact ⟨ε, hε, h1, h2, h3, h4⟩
    · set e := tk + (t₀ - tk) / 2 with hedef
      have het : e < t₀ := by rw [hedef]; linarith
      have hIe : Icc 0 e ⊆ Icc 0 t₀ := Icc_subset_Icc_right het.le
      have hψs : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₀) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hxcS : ContDiffOn ℝ ∞ T'.xc (Icc 0 t₀) := hreg.site
      have hc0S : ContDiffOn ℝ ∞ T'.basePhaseOff (Icc 0 e) := by
        have hxd : ContDiffOn ℝ ∞ T'.xcDot (Icc 0 e) := by
          have hd := hxcS.derivWithin (uniqueDiffOn_Icc ht0) (m := ∞) (by simp)
          refine (hd.mono hIe).congr fun s hs ↦ ?_
          change derivWithin T'.xc (Ici 0) s = derivWithin T'.xc (Icc 0 t₀) s
          rw [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds (by linarith [hs.2]))]
        have hg : ContDiffOn ℝ ∞ (fun τ ↦ inner ℝ (T'.pl.xiN 0 τ) (T'.xcDot τ)) (Icc 0 e) := by
          have hxi : ContDiffOn ℝ ∞ (fun τ ↦ T'.pl.xiN 0 τ) (Icc 0 e) := by
            simp only [Tower.TowerData.xiN, ite_true]
            exact Evolution.Tower.lawU_smooth_aux_frameE2.comp_contDiffOn (hψs.mono hIe)
          exact hxi.inner ℝ hxd
        refine Kit.linearODE_contDiffOn (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun τ ↦
            inner ℝ (T'.pl.xiN 0 τ) (T'.xcDot τ)) _ _
          contDiffOn_const hg T'.basePhaseOff (fun u hu ↦ ?_)
        have hgc : ContinuousOn (fun τ ↦ inner ℝ (T'.pl.xiN 0 τ) (T'.xcDot τ)) (Icc 0 e) :=
          hg.continuousOn
        have : Fact (u ∈ Icc 0 e) := ⟨hu⟩
        have h := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := u)
          ((hgc.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1) (s := Icc 0 e)
          (t := Icc 0 e) (hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
            (hgc.continuousWithinAt hu)
        have e' : T'.basePhaseOff = fun u ↦
            ∫ s in (0 : ℝ)..u, inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s) := rfl
        rw [e']; simpa using h
      refine ⟨(t₀ - tk) / 2, by linarith, by show tk + (t₀ - tk) / 2 ≤ t₀ + η; linarith, ?_⟩
      refine ⟨(hψs.mono hIe).congr fun s hs ↦ ?_, (hxcS.mono hIe).congr fun s hs ↦
          ?_, hc0S.congr fun s hs ↦ ?_⟩
      · change (f s).1 = T'.pl.ψ s; rw [hadm.hist s (hIe hs)]; rfl
      · change (f s).2.2.2.1 = T'.xc s; rw [hadm.hist s (hIe hs)]; rfl
      · change (f s).2.2.1 = T'.basePhaseOff s; rw [hadm.hist s (hIe hs)]; rfl
  obtain ⟨hreg', _⟩ := tower_layers_reg_aux_path (frameOf T b k pn Γ.box.Tera)
    (fun s hs ↦ hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)) hadm
  have hψpos : 0 < pd.psi0 := hbox.psi.trans_le hpd.psi.1
  have hψlt : pd.psi0 < Real.pi / 2 := by
    have := hpd.psi.2.trans hbox.psiHi; linarith [Real.pi_gt_three]
  have hDne : pd.D ≠ 0 := (hbox.D.trans_le hpd.D.1).ne'
  have hlevf : 0 < pd.levFloor := by rw [hpd.lev]; exact hbox.lev
  have hCf : 0 < pd.Cfloor := by rw [hpd.Cfloor]; exact hbox.C
  set U :
      Set (ℝ × E (frameOf T b k pn Γ.box.Tera) ×
        (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ×
        (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2))) :=
    {w | parentXi (frameOf T b k pn Γ.box.Tera) w.2.1 ≠ 0 ∧
      (((∀ i, ‖w.2.2.1 i‖ < Γ.RJ) ∧ (∀ i, ‖w.2.2.2 i‖ < Γ.RJ) ∧
            1 / 2 < sigW (frameOf T b k pn Γ.box.Tera) w.2.1 -
              Evolution.Tower.dPsiC pd (slowOf pd w.1)
                (clampC (frameOf T b k pn Γ.box.Tera) pd w.2.1) *
              Cdot1 (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor w.2.1 ∧
            (∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2), 0 < g.rad (w.2.1.2.2.2.2.1 j))) ∧
          ((slowOf pd w.1 < svOf pd ∧ parentXi (frameOf T b k pn Γ.box.Tera) w.2.1 ≠ 0) ∨
            (pd.levFloor < level (frameOf T b k pn Γ.box.Tera) w.2.1 ∧
              pd.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 w.2.1 ∧
              Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 w.2.1 < pd.Chi)))}
  have hφ :
      ContDiffOn ℝ ∞
      (fun w : ℝ × E (frameOf T b k pn Γ.box.Tera) × (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) →
        (R2 →L[ℝ] R2)) × (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ↦
      lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2) U :=
    (lawU_smooth (frameOf T b k pn Γ.box.Tera) pd Γ.RJ hψpos hψlt hsv hDne hlevf hCf).mono
      fun w hw ↦ hw.2
  have htrajU : ∀ t ∈ Icc tk (t₀ + η),
      (t, f t, siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t,
      nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t) ∈ U := by
    intro t ht
    obtain ⟨hgr, hden⟩ := hclamp t ht
    have halt := htraj t ht
    have hrad : ∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2), 0 < g.rad ((f t).2.2.2.2.1 j) :=
      fun j ↦ by
      have hz := (hreg' t ⟨htk0.trans ht.1, ht.2⟩).2.2.2.2.1 j
      have := (tower_layers_reg_aux_rad_bounds (g := g) hz).1
      linarith [g.r₀_pos]
    have hn : parentXi (frameOf T b k pn Γ.box.Tera) (f t) ≠ 0 := by
      rcases halt with hA | hS
      · exact hA.2
      · intro h0
        have : level (frameOf T b k pn Γ.box.Tera) (f t) = 0 := by
          simp only [level, h0, inner_zero_right]
        linarith [hS.1]
    exact ⟨hn, ⟨fun i ↦ (hgr i).1, fun i ↦ (hgr i).2, hden, hrad⟩, halt⟩
  have hPC := stage_path_smooth (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops hK opsN Γ.box.Tera Γ.R
      Γ.γ Γ.c Γ.r₀ hFr
    (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ tk ε (t₀ + η) Z f (rateHist T') ht0.le hT' hroom
      ht₀ hε hεT htIn htIn'
    hSF.cont (fun s hs ↦ hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)) hSF.histOK hadm hψ0 hxc0
      hc00 υf gψ gυh gυc
    U hφ htrajU (Tower.TowerData.cwt T') (cwt_centreWeightOK T') glaw gOm gc0 gxc gnode gX gY gR
  refine ⟨hPC, ?_⟩
  have hUD : UniqueDiffOn ℝ (Icc 0 (t₀ + η)) := uniqueDiffOn_Icc (by linarith)
  have hd := hPC.ψ.derivWithin hUD (m := ∞) (by simp)
  exact hd.congr fun t ht ↦ ((gψ t ht).derivWithin (hUD t ht)).symm

/-- The child wave vector, the parent wave vector and the level are continuous on states. -/
private theorem local_step_aux_cont_reads {g : RingGeom} (F : Frame g) :
    Continuous (fun z : E F ↦ childXi F z) ∧ Continuous (fun z : E F ↦ parentXi F z) ∧
    Continuous (fun z : E F ↦ level F z) := by
  have hlin : ∀ M : ℕ, Continuous (fun G : Analysis.Poly M ↦ Analysis.Poly.linVec G) := fun M ↦ by
    refine continuous_iff_continuousAt.2 fun G ↦ ?_
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun G₁ G₂ ↦ ?_).continuous.continuousAt
    rw [dist_eq_norm, dist_eq_norm]
    simpa using (Evolution.linVec_sub_le G₁ G₂).1
  have hperp : Continuous (fun v : R2 ↦ perp v) := by
    change Continuous fun v : R2 ↦ (-(v 1)) • (e 0 : R2) + (v 0) • e 1
    exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.neg).smul
        continuous_const).add
      (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous).smul continuous_const)
  have hproj : ∀ i : Fin (F.k + 1), Continuous (fun z : E F ↦ (z.2.2.2.2.2 i).1) := fun i ↦
    continuous_fst.comp ((continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))))
  have hchild : Continuous (fun z : E F ↦ childXi F z) := (hlin _).comp (hproj _)
  have hpar : Continuous (fun z : E F ↦ parentXi F z) := by
    unfold parentXi
    split_ifs with h
    · have h1 : Continuous (fun ψ : ℝ ↦ frameE2 ψ) := by
        unfold frameE2
        exact ((Real.continuous_sin.neg).smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)
      exact h1.comp continuous_fst
    · exact (hlin _).comp (hproj _)
  refine ⟨hchild, hpar, ?_⟩
  unfold level
  exact (hperp.comp hchild).inner hpar

/-- The coefficient `Cof` is continuous where the level is nonzero. -/
theorem local_step_aux_Cof_continuousOn {g : RingGeom} (F : Frame g) (ψ₀ : ℝ) :
    ContinuousOn (fun z : E F ↦ Cof F ψ₀ z) {z | level F z ≠ 0} := by
  obtain ⟨hc, hp, hl⟩ := local_step_aux_cont_reads F
  unfold Cof
  exact ((continuous_const.mul (hc.inner hp)).continuousOn).div hl.continuousOn fun z hz ↦ hz

/-- The over-tilt control along a continuous path is continuous while the level stays nonzero. -/
theorem local_step_aux_overTilt_cont {g : RingGeom} (F : Frame g) (pd : PhaseData)
    (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (f : ℝ → E F) (S : Set ℝ) (hf : ContinuousOn f S) (hlev : ∀ t ∈ S, level F (f t) ≠ 0) :
    ContinuousOn (fun t ↦
      overTilt pd.psi0 (flatControl (BoussinesqBlowup.Evolution.Tower.slowOf pd t))
      (pd.psi0 * Cof F 1 (f t))) S := by
  have hC : ContinuousOn (fun t ↦ Cof F 1 (f t)) S :=
    (local_step_aux_Cof_continuousOn F 1).comp hf fun t ht ↦ hlev t ht
  have hslow : Continuous (fun t ↦ BoussinesqBlowup.Evolution.Tower.slowOf pd t) := by
    unfold BoussinesqBlowup.Evolution.Tower.slowOf; fun_prop
  have hp : Continuous (fun t ↦ flatControl (BoussinesqBlowup.Evolution.Tower.slowOf pd t)) := by
    unfold flatControl; exact flatStep_contDiff.continuous.comp hslow
  have htan : ContinuousOn (fun t ↦
      Real.tan (pd.psi0 * flatControl (BoussinesqBlowup.Evolution.Tower.slowOf pd t))) S := by
    refine fun t _ ↦ (Real.continuousAt_tan.mpr ?_).comp_continuousWithinAt
      ((continuous_const.mul hp).continuousWithinAt)
    have hm := ReducedSystem.flatRealizedControl_smooth_step_aux
        (BoussinesqBlowup.Evolution.Tower.slowOf pd t)
    have hnn : 0 ≤ pd.psi0 * flatControl (BoussinesqBlowup.Evolution.Tower.slowOf pd t) :=
      mul_nonneg hψ.le hm.1
    have hub : pd.psi0 * flatControl (BoussinesqBlowup.Evolution.Tower.slowOf pd t) < Real.pi / 2 :=
      calc pd.psi0 * flatControl (BoussinesqBlowup.Evolution.Tower.slowOf pd t) ≤ pd.psi0 * 1 := by
            unfold flatControl; exact mul_le_mul_of_nonneg_left hm.2 hψ.le
        _ < Real.pi / 2 := by linarith
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hub⟩).ne'
  unfold overTilt
  exact ((continuousOn_const.mul hC).mul htan).div_const _

/-- The parent wave vector of a state in the region is nonzero. -/
theorem local_step_aux_parentXi_ne {g : RingGeom} (F : Frame g) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hc : 0 < c) (z : E F)
    (hz : z ∈ Region F R γ c r₀) : parentXi F z ≠ 0 := by
  unfold parentXi
  split_ifs with h
  · intro h0
    have := congrArg (fun v : R2 ↦ v 1 ^ 2 + v 0 ^ 2) h0
    simp [frameE2, e] at this
  · intro h0
    have hcl := (hz.2.2.2.2.2 ⟨F.k - 1, by omega⟩).2.2.2.2.2.2.2.2.1
    rw [h0, norm_zero] at hcl
    exact absurd hcl (not_le.mpr hc)

/-- For admissible paths the background velocities are smooth on the disc of radius `r₀ / 2` at
every time after `t₀`. -/
theorem local_step_aux_Uslice {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ)
    (ht₀ : 0 ≤ t₀) (hT' : t₀ ≤ T') (hT : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) (hυc : ContinuousOn υ (Icc 0 T'))
    (hυh : ∀ s ∈ Icc 0 t₀, υ s = υh s)
    (hυb : ∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t₀) :
    ∀ n, n ≤ F.k + 1 → ∀ t ∈ Icc t₀ T', ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ (bg F Kop Pr κc ops Z υ n).U t x q)
        (Metric.ball (0 : R2) (g.r₀ / 2)) := by
  classical
  set Mx : ℕ := (Finset.range (F.k + 2)).sup (fun m ↦ (F.P m).M + 1)
  have hMxle : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx := fun m hm ↦
    Finset.le_sup (f := fun m ↦ (F.P m).M + 1) (Finset.mem_range.2 (by omega))
  obtain ⟨C, -, hmain⟩ := tower_layers_reg_aux_main F Kop Pr κc ops hK T R γ c r₀ hF Mυ Mx
      hMxle (F.k + 2)
  have hfacts := hmain t₀ T' h Z υh υ ht₀ hT' hT hh hhR hH hZ hυc hυh hυb
  obtain ⟨-, hok⟩ := tower_layers_reg_aux_path F hhR hZ
  obtain ⟨Cst, -, hst⟩ := tower_layers_reg_aux_steerPath F (g := g) Mυ Mx
  have hxc : ContinuousOn (xcOf F Z) (Icc 0 T') := continuousOn_xcOf F hZ.cont
  obtain ⟨hstV, -, -⟩ := hst (Icc 0 T') υ (xcOf F Z) hυc hxc hυb (fun t ht ↦ (hok t ht).1)
  intro n hn t ht q
  have ht0 : t ∈ Icc 0 T' := ⟨ht₀.trans ht.1, ht.2⟩
  have hxnH : ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2), nodeN F Z n t + x ∈ g.halfPlane := by
    intro x hx
    have h1 : ‖nodeN F Z n t‖ ≤ g.R₀ / 2 := (hok t ht0).2 n
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    have h3 : |(nodeN F Z n t) 1| ≤ ‖nodeN F Z n t‖ := abs_apply_le_norm _ 1
    change -g.r₀ < (nodeN F Z n t + x) 1
    rw [PiLp.add_apply]
    have h4 := g.R₀_le
    have := (abs_le.mp (h2.trans hx.le)).1
    have := (abs_le.mp (h3.trans h1)).1
    linarith [g.r₀_pos]
  have hU_eq : (fun x ↦ (bg F Kop Pr κc ops Z υ n).U t x q) = fun x ↦
      vSt F (υ t) (g.rad (xcOf F Z t)) (nodeN F Z n t + x - xcOf F Z t) q +
        ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).v t
          (nodeN F Z n t + x - nodeN F Z i.val t) q -
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q := by
    funext x
    change (UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t (nodeN F Z n t + x) -
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t) q = _
    rw [PiLp.sub_apply, tower_layers_reg_aux_UltAt_eq, PiLp.add_apply,
        tower_layers_reg_aux_sumApplyFin]
  rw [hU_eq]
  refine ContDiffOn.sub (ContDiffOn.add ?_ (ContDiffOn.sum fun i _ ↦ ?_)) contDiffOn_const
  · have hs : ContDiffOn ℝ ∞ (fun y ↦ vSt F (υ t) (g.rad (xcOf F Z t)) y q) univ :=
      (hstV q).1.smooth t ht0
    exact (hs.comp ((contDiffOn_const.add contDiffOn_id).sub contDiffOn_const)
        (fun _ _ ↦ Set.mem_univ _))
  · have hi : i.val < F.k + 2 := by omega
    have hfi := ((hfacts i.val hi (by omega)).1.2.2.1 q).smooth t
        ⟨(htIn i.val (by omega)).trans ht.1, ht.2⟩
    have hcomp :=
      hfi.comp (contDiffOn_const.add contDiffOn_id : ContDiffOn ℝ ∞ (fun x : R2 ↦ nodeN F Z n t + x)
          (Metric.ball (0 : R2) (g.r₀ / 2)))
      (fun x hx ↦ hxnH x hx)
    refine hcomp.congr fun x _ ↦ ?_
    simp only [Function.comp]
/-- The local step of stage `k` on the ring: a partial run up to `t₀` with the step facts extends to
a partial run up to `t₀ + δ'` with `0 < δ' ≤ η`. The extension keeps the base and the run regular,
parks the unborn nodes at the centre, agrees with the old run up to `t₀`, and stops short of `η`
only at a phase switch. -/
theorem local_step {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) :
    ∃ δ > 0, ∀ (T' : Tower.TowerData g κc Pr) (t₀ η : ℝ), 0 < η → η ≤ δ → T.pl.t k ≤ t₀ →
    T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c pn.β
      pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cg b → T.BaseOKRing Cg b → T'.RunRegular k t₀ →
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t) →
      (t₀ < T'.pl.manStart (k + 1) → t₀ + η ≤ T'.pl.manStart (k + 1)) →
      StepFacts Kop χ₀ hχ T T' b k pn c t₀ Γ →
      (t₀ = T.pl.t k → T.SelfRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop k) →
      SolvesStagePre Kop χ₀ hχ T T' b k pn c t₀ Γ → SolvesStagePost Kop χ₀ hχ T T' b k pn c t₀ Γ →
      ∃ (T'' : Tower.TowerData g κc Pr) (δ' : ℝ), 0 < δ' ∧ δ' ≤ η ∧
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T'' k c pn.β pn.Λ
      pn.aPrev (t₀ + δ') ∧
        T''.BaseOKRing Cg b ∧ T''.RunRegular k (t₀ + δ') ∧
        (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
        (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
        RunsAgreeUpTo T'' T' k t₀ ∧ (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
  classical
  by_cases hOK : FrameOK (frameOf T b k pn Γ.box.Tera) κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ ∧
      Γ.box.Valid ∧
      0 < Γ.r ∧ 0 ≤ Γ.RJ ∧ 0 < Γ.ρJ
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro T' t₀ η _ _ ht₀ _ _ _ _ _ _ hSF _ _ _
    have hRJ : 0 ≤ Γ.RJ := by
      have h := (hSF.gradJ (T.pl.t k) ⟨le_rfl, ht₀⟩ ⟨0, by omega⟩).1
      linarith [(norm_nonneg _).trans h, hSF.ρ_pos]
    exact absurd ⟨hSF.frameOK, hSF.boxOK, hSF.r_pos, hRJ, hSF.ρJ_pos⟩ hOK
  obtain ⟨hFr, hbox, hr, hRJ, hρJ⟩ := hOK
  set F := frameOf T b k pn Γ.box.Tera
  set ops := recipeOps g Pr κc χ₀ hχ
  obtain ⟨Lg, Mg, hL, hM, hfield⟩ :=
    local_step_aux_field Kop hK χ₀ hχ T b k pn Γ hFr hbox hFr.R_nonneg hFr.c_pos hRJ
  obtain ⟨LφU, MφU, -, -, hregU⟩ :=
    lawU_reg F Γ.box hbox Γ.R Γ.γ Γ.c Γ.r₀ hFr.R_nonneg hFr.c_pos hRJ
  obtain ⟨ΛJ, hΛJ0, htlip⟩ := tower_J_tlip F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr Γ.Mυ
  refine ⟨min (min (Γ.r / (Mg + 1)) (min (1 / (2 * (Lg + 1))) (Γ.r / 2)))
      (Γ.ρJ / ((ΛJ + 1) * (Mg + 2))), by positivity, ?_⟩
  intro T' t₀ η hη hηδ ht₀ hrun hB' hBT hreg hfree hman hSF hfirst hpre hpost
  set Z := historyOf T T' b k pn Γ.box.Tera
  have hSFc : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ := hSF.toStepFactsCore
  have hcwOK : CentreWeightOK (Tower.TowerData.cwt T') := cwt_centreWeightOK T'
  have hϖ0 : 0 ≤ T'.pl.varpiS k := by
    unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
    exact mul_nonneg (mul_nonneg hSF.steer_pos.le
        (Real.rpow_nonneg (T'.pl.P (k + 1)).aPrev_pos.le _)) (Real.sqrt_nonneg _)
  have hηδ₀ : η ≤ min (Γ.r / (Mg + 1)) (min (1 / (2 * (Lg + 1))) (Γ.r / 2)) :=
    hηδ.trans (min_le_left _ _)
  have hη4 : η ≤ Γ.ρJ / ((ΛJ + 1) * (Mg + 2)) := hηδ.trans (min_le_right _ _)
  have hη1 : η ≤ Γ.r / (Mg + 1) := hηδ₀.trans (min_le_left _ _)
  have hη2 : η ≤ 1 / (2 * (Lg + 1)) := hηδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : η ≤ Γ.r / 2 := hηδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηρ : η ≤ Γ.ρJ := hη4.trans (div_le_self hρJ.le (by nlinarith))
  have hηΛ : ΛJ * ((Mg + 1) * η) ≤ Γ.ρJ := by
    have h1 : ΛJ * ((Mg + 1) * η) ≤ (ΛJ + 1) * (Mg + 2) * η := by nlinarith [hη.le]
    have h2 : (ΛJ + 1) * (Mg + 2) * η ≤ Γ.ρJ := by
      have := mul_le_mul_of_nonneg_left hη4 (by positivity : (0 : ℝ) ≤ (ΛJ + 1) * (Mg + 2))
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact h1.trans h2
  have hηM : Mg * η ≤ Γ.r := by
    have h1 : Mg * η ≤ Mg * (Γ.r / (Mg + 1)) := mul_le_mul_of_nonneg_left hη1 hM
    have h2 : Mg * (Γ.r / (Mg + 1)) ≤ Γ.r := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    exact h1.trans h2
  have hηL : Lg * η < 1 := by
    have h1 : Lg * η ≤ Lg * (1 / (2 * (Lg + 1))) := mul_le_mul_of_nonneg_left hη2 hL
    have h2 : Lg * (1 / (2 * (Lg + 1))) < 1 := by grind
    exact h1.trans_lt h2
  have hroom : t₀ + η < Γ.box.Tera := by linarith [hSF.room]
  have hroom' : t₀ + η ≤ Γ.box.Tera := hroom.le
  have ht0 : 0 ≤ t₀ := hSF.tk_nonneg.trans ht₀
  have htk0 : 0 ≤ T.pl.t k := hSF.tk_nonneg
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInF : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have hm' : m ≤ k + 1 := hm
    have h1 := hFr.tIn_mono m (k + 1) hm'
    rw [hFtIn (k + 1) le_rfl, show T.pl.tIn (k + 1) = T.pl.t k from by rfl] at h1
    exact h1
  have htInF' : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t₀ := fun m hm ↦ (htInF m hm).trans ht₀
  have hmemZ : ∀ s ∈ Icc 0 t₀, Z s ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun s hs ↦ hSF.mem s hs (mem_closedBall_self hr.le)
  obtain ⟨pd, hpd, hsv, hcons, hϖ, hψ0, hψ1, hmc, hcrossW, hcase⟩ :=
    local_step_aux_phase Kop hK χ₀ hχ ηc T T' b k pn c Γ t₀ η hη ht₀ hroom hrun hSF
  have hφU := hregU pd hpd hsv
  have hmanb : pd.tCross ≤ t₀ → T'.pl.manStart (k + 1) ≤ t₀ := fun htc ↦ by
    by_contra hcon
    have := hcons.man_future (not_le.mp hcon)
    linarith [hmc]
  have hregion0 : ∀ t ∈ Icc (T.pl.t k) t₀, Z t ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun t ht ↦ hmemZ t ⟨htk0.trans ht.1, ht.2⟩
  have htrajZ : ∀ t ∈ Icc (T.pl.t k) t₀,
      (slowOf pd t < svOf pd ∧ parentXi F (Z t) ≠ 0) ∨
      (pd.levFloor < level F (Z t) ∧ pd.Cfloor < Cof F pd.psi0 (Z t) ∧
        Cof F pd.psi0 (Z t) < pd.Chi) := by
    intro t ht
    rcases lt_or_ge t pd.tCross with hlt | hge
    · left
      refine ⟨?_, local_step_aux_parentXi_ne F _ _ _ _ hFr.c_pos _ (hregion0 t ht)⟩
      unfold BoussinesqBlowup.Evolution.Tower.slowOf BoussinesqBlowup.Evolution.Tower.svOf
      exact mul_lt_mul_of_pos_left (by linarith) hϖ
    · right
      have htc0 : pd.tCross ≤ t₀ := hge.trans ht.2
      obtain ⟨sv, hcr, htceq, -⟩ := hcrossW htc0
      have hms := hmanb htc0
      rw [hcons.psi0 hms, hcons.clamps.1, hcons.clamps.2.1, hcons.clamps.2.2]
      have hs : t ∈ Icc (T'.pl.ofSlow k sv) t₀ := ⟨htceq ▸ hge, ht.2⟩
      have hz : Z t ∈ closedBall (Z t) Γ.r := mem_closedBall_self hr.le
      exact ⟨hSF.level t ht _ hz, hSF.reads sv hcr (htceq ▸ htc0) t hs _ hz⟩
  have hclampZ : ClampsInactive F Kop Pr κc ops pd Γ.RJ Z (rateHist T') (T.pl.t k) t₀ := by
    intro t ht
    refine ⟨fun i ↦ ⟨by linarith [(hSF.gradJ t ht i).1, hSF.ρ_pos],
        by linarith [(hSF.gradJ t ht i).2, hSF.ρ_pos]⟩, ?_⟩
    have h := hSF.den t ht (Z t) (mem_closedBall_self hr.le) pd hpd (slowOf pd t)
    have h' := (abs_le.mp h).2
    have h2 := hSF.sigW_ok t ht (Z t) (mem_closedBall_self hr.le)
    linarith
  have hcompat : rateHist T' t₀ = rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) Z (rateHist T') t₀ :=
    local_step_aux_lawIdent Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η hη ht₀ hroom' hrun hB' hSFc
      pd hpd hsv hcons hpre hpost
      hclampZ htrajZ t₀ ⟨ht₀, le_rfl⟩
  have hVF := hfield (Tower.TowerData.cwt T') hcwOK pd hpd hsv t₀ (t₀ + η) Z (rateHist T') ht0
      (by linarith) hroom'
    hSF.cont hmemZ hSF.histOK hcompat
  obtain ⟨f, hadm, hball, hode⟩ :=
    local_step_aux_solve Kop χ₀ hχ T T' b k pn c Γ t₀ η Lg Mg hL hM hη hηM hηL ht₀ hSFc pd hVF
  set υf : ℝ → ℝ := rateOf F Kop Pr κc ops (lawU F pd Γ.RJ) t₀ (rateHist T') f
  obtain ⟨hυfc, hυfh, hυff⟩ :=
    rate_spec F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr LφU MφU (lawU F pd Γ.RJ) hφU
    t₀ (t₀ + η) Z f (rateHist T') ht0 (by linarith) hroom' hSF.cont hmemZ hSF.histOK hcompat hadm
  have hυfb : ∀ s ∈ Icc 0 (t₀ + η), |υf s| ≤ Γ.Mυ := by
    have hhist : ∀ s ∈ Icc 0 t₀, |υf s| ≤ Γ.Mυ - 1 := fun s hs ↦ by
      rw [show υf s = rateHist T' s from hυfh s hs]; linarith [hSF.hist_rate s hs]
    by_contra hbad
    push Not at hbad
    obtain ⟨s₁, hs₁, hs₁b⟩ := hbad
    have hs₁t : t₀ < s₁ := by
      by_contra hle
      have := hhist s₁ ⟨hs₁.1, le_of_not_gt hle⟩
      linarith
    set Bad : Set ℝ := {s | s ∈ Icc t₀ (t₀ + η) ∧ Γ.Mυ < |υf s|}
    have hs₁B : s₁ ∈ Bad := ⟨⟨hs₁t.le, hs₁.2⟩, hs₁b⟩
    have hBne : Bad.Nonempty := ⟨s₁, hs₁B⟩
    have hBbdd : BddBelow Bad := ⟨t₀, fun s hs ↦ hs.1.1⟩
    set σ := sInf Bad
    have hσt₀ : t₀ ≤ σ := le_csInf hBne fun s hs ↦ hs.1.1
    have hσs₁ : σ ≤ s₁ := csInf_le hBbdd hs₁B
    have hσT : σ ≤ t₀ + η := hσs₁.trans hs₁.2
    have hgood : ∀ u ∈ Icc 0 (t₀ + η), u < σ → |υf u| ≤ Γ.Mυ := by
      intro u hu hlt
      by_contra h
      push Not at h
      have hut : t₀ ≤ u := by
        by_contra hle
        have := hhist u ⟨hu.1, le_of_not_ge hle⟩
        linarith
      exact absurd (csInf_le hBbdd ⟨⟨hut, hu.2⟩, h⟩) (not_le.2 hlt)
    have hgc : ContinuousOn (fun u ↦ |υf u|) (Icc 0 (t₀ + η)) :=
      continuous_abs.comp_continuousOn hυfc
    have hσgood : |υf σ| ≤ Γ.Mυ := by
      rcases eq_or_lt_of_le hσt₀ with h | h
      · rw [← h]; linarith [hhist t₀ ⟨ht0, le_rfl⟩]
      · have hcw : ContinuousWithinAt (fun u ↦ |υf u|) (Ioo t₀ σ) σ :=
          (hgc σ ⟨ht0.trans hσt₀, hσT⟩).mono fun u hu ↦ ⟨ht0.trans hu.1.le, hu.2.le.trans hσT⟩
        rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT h] at hcw
        refine le_of_tendsto hcw ?_
        have hmem : Ioo t₀ σ ∈ 𝓝[<] σ := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT h]; exact self_mem_nhdsWithin
        filter_upwards [hmem] with u hu
        exact hgood u ⟨ht0.trans hu.1.le, hu.2.le.trans hσT⟩ hu.2
    have hall : ∀ u ∈ Icc 0 σ, |υf u| ≤ Γ.Mυ := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with h | h
      · rw [h]; exact hσgood
      · exact hgood u ⟨hu.1, h.le.trans hσT⟩ h
    have hadmσ : Kit.VolterraAdm 0 t₀ σ Z (Region F Γ.R Γ.γ Γ.c Γ.r₀) f :=
      ⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right hσT), fun s hs ↦
        hadm.mem s ⟨hs.1, hs.2.trans hσT⟩⟩
    have hmove : ∀ t ∈ Icc t₀ (t₀ + η), ‖f t - f t₀‖ ≤ Mg * (t - t₀) :=
      norm_image_sub_le_of_norm_deriv_le_segment' hode fun t ht ↦
        hVF.bounded f hadm t ⟨ht.1, ht.2.le⟩
    obtain ⟨-, -, hgr0⟩ := tower_causal F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr Z f
        (rateHist T') υf t₀
      (fun s hs ↦ (hadm.hist s hs).symm) (fun s hs ↦ (hυfh s hs).symm)
    obtain ⟨hJ0, hD0⟩ := hgr0 t₀ ⟨ht0, le_rfl⟩ fun m hm ↦ (htInF m hm).trans ht₀
    have hprox := htlip t₀ σ Z f (rateHist T') υf ht0 hσt₀ (hσT.trans hroom') hSF.cont hmemZ
        hSF.histOK hadmσ
      (hυfc.mono (Icc_subset_Icc_right hσT)) hυfh hall
    have hstrict : ∀ t ∈ Icc t₀ σ, |υf t| ≤ Γ.Mυ - 1 := by
      intro t ht
      have ht' : t ∈ Icc t₀ (t₀ + η) := ⟨ht.1, ht.2.trans hσT⟩
      rw [show υf t = rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) f υf t from hυff t ht']
      refine local_step_law_rate Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η hη ht₀ hroom' hrun hB'
          hSFc pd hpd hsv hcons hpre hpost
        hclampZ htrajZ σ f υf hσt₀ (hσT.trans hroom') hadmσ t ht
        (by linarith [ht'.2]) (hball t ht') fun i ↦ ?_
      have hb := hprox i t₀ ⟨le_rfl, hσt₀⟩ t ht
      have hsmall : ΛJ * (|t - t₀| + ‖f t - f t₀‖) ≤ Γ.ρJ := by
        rw [abs_of_nonneg (show 0 ≤ t - t₀ by linarith [ht.1])]
        have h1 : t - t₀ + ‖f t - f t₀‖ ≤ (Mg + 1) * η := by
          have := hmove t ht'
          nlinarith [ht'.2, ht.1, hM]
        exact (mul_le_mul_of_nonneg_left h1 hΛJ0).trans hηΛ
      rw [hJ0, hD0]
      exact ⟨hb.1.trans hsmall, hb.2.trans hsmall⟩
    have hσstrict : |υf σ| ≤ Γ.Mυ - 1 := hstrict σ ⟨hσt₀, le_rfl⟩
    have hcσ := hgc σ ⟨ht0.trans hσt₀, hσT⟩
    have hev : ∀ᶠ u in 𝓝[Icc 0 (t₀ + η)] σ, |υf u| < Γ.Mυ :=
      hcσ (Iio_mem_nhds (by linarith : |υf σ| < Γ.Mυ))
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    have hlt : sInf Bad < σ + δ := by linarith
    obtain ⟨b', hb'B, hb'lt⟩ := exists_lt_of_csInf_lt hBne hlt
    have hb'ge : σ ≤ b' := csInf_le hBbdd hb'B
    have hb'near : dist b' σ < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have := hδball hb'near ⟨ht0.trans hb'B.1.1, hb'B.1.2⟩
    exact absurd hb'B.2 (not_lt.2 this.le)
  have hlevf : ∀ t ∈ Icc t₀ (t₀ + η), Γ.box.levFloor < level F (f t) := fun t ht ↦
    hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
  have hlevne : ∀ t ∈ Icc t₀ (t₀ + η), level F (f t) ≠ 0 :=
    fun t ht ↦ (hbox.lev.trans (hlevf t ht)).ne'
  have hfcont : ContinuousOn f (Icc t₀ (t₀ + η)) := hadm.cont.mono (Icc_subset_Icc_left ht0)
  have hregion : ∀ t ∈ Icc (T.pl.t k) (t₀ + η), f t ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ := by
    intro t ht
    rcases le_or_gt t t₀ with h | h
    · rw [hadm.hist t ⟨htk0.trans ht.1, h⟩]; exact hmemZ t ⟨htk0.trans ht.1, h⟩
    · exact hadm.mem t ⟨h.le, ht.2⟩
  have htraj : ∀ t ∈ Icc (T.pl.t k) (t₀ + η),
      (slowOf pd t < svOf pd ∧ parentXi F (f t) ≠ 0) ∨
      (pd.levFloor < level F (f t) ∧ pd.Cfloor < Cof F pd.psi0 (f t) ∧
        Cof F pd.psi0 (f t) < pd.Chi) := by
    intro t ht
    rcases lt_or_ge t pd.tCross with hlt | hge
    · left
      refine ⟨?_, local_step_aux_parentXi_ne F _ _ _ _ hFr.c_pos _ (hregion t ht)⟩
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
      · have hs : t ∈ Icc (T'.pl.ofSlow k sv) t₀ := ⟨htceq ▸ hge, h⟩
        have hz : f t ∈ closedBall (Z t) Γ.r := by
          rw [hadm.hist t ⟨htk0.trans ht.1, h⟩]; exact mem_closedBall_self hr.le
        exact ⟨hSF.level t ⟨ht.1, h⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t hs _ hz⟩
      · have hs : t₀ ∈ Icc (T'.pl.ofSlow k sv) t₀ := ⟨htceq ▸ htc0, le_rfl⟩
        have hz := hball t ⟨h.le, ht.2⟩
        exact ⟨hSF.level t₀ ⟨ht₀, le_rfl⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t₀ hs _ hz⟩
  have hclamp : ClampsInactive F Kop Pr κc ops pd Γ.RJ f υf (T.pl.t k) (t₀ + η) := by
    intro t ht
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases le_or_gt t t₀ with h | h
      · have ht' : 0 ≤ t := htk0.trans ht.1
        obtain ⟨-, -, hgr⟩ := tower_causal F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr f Z υf
            (rateHist T') t
          (fun s hs ↦ hadm.hist s ⟨hs.1, hs.2.trans h⟩) (fun s hs ↦ hυfh s ⟨hs.1, hs.2.trans h⟩)
        obtain ⟨hJ, hD⟩ := hgr t ⟨ht', le_rfl⟩ (fun m hm ↦ (htInF m hm).trans ht.1)
        rw [hJ, hD]
        exact (hclampZ t ⟨ht.1, h⟩).1 i
      · exact hSF.gradBound t₀ (t₀ + η) Z f (rateHist T') υf ht0 (by linarith) hroom' hSF.cont hmemZ
            hSF.histOK hadm hυfc hυfh hυfb
          i t ⟨h.le, ht.2⟩
    · have hz : f t ∈ closedBall (Z (min t t₀)) Γ.r := by
        rcases le_or_gt t t₀ with h | h
        · rw [min_eq_left h, hadm.hist t ⟨htk0.trans ht.1, h⟩]; exact mem_closedBall_self hr.le
        · rw [min_eq_right h.le]; exact hball t ⟨h.le, ht.2⟩
      have h := hSF.den (min t t₀) ⟨le_min ht.1 ht₀, min_le_right _ _⟩ (f t) hz pd hpd (slowOf pd t)
      have h' := (abs_le.mp h).2
      have h2 := hSF.sigW_ok (min t t₀) ⟨le_min ht.1 ht₀, min_le_right _ _⟩ (f t) hz
      linarith
  have htkpos : 0 < T.pl.t k := by
    by_contra hle
    have h0 : T.pl.t k = 0 := le_antisymm (le_of_not_gt hle) htk0
    have h1 : 0 ≤ T.pl.t (k - 1) := by
      have := (hFr.tIn_mem k (by change k ≤ k + 1; omega)).1
      rw [hFtIn k (by omega)] at this
      exact this
    have h2 : T.pl.t (k - 1) = 0 := le_antisymm (h0 ▸ hSF.tmono) h1
    have h3 := hSF.rampEnded
    rw [h0, h2, sub_self, mul_zero] at h3
    linarith
  have ht₀pos : 0 < t₀ := htkpos.trans_le ht₀
  have hjoin : t₀ = T.pl.t k → ∃ ε > 0, T.pl.t k + ε ≤ t₀ + η ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (T.pl.t k + ε)) ∧
      ContDiffOn ℝ ∞ (xcOf F f) (Icc 0 (T.pl.t k + ε)) ∧
      ContDiffOn ℝ ∞ (cOf F f) (Icc 0 (T.pl.t k + ε)) := by
    intro heq
    exact local_step_aux_join Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η hη heq hroom' hrun hB' hSF
        hpre hpost (hfirst heq) hBT pd hpd hsv hcons f
      hadm hode (by rw [← heq]; exact hcompat) hclamp htraj
  have hsm := local_step_aux_smooth Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η hη ht₀ hroom' hrun
      hB' hreg hSFc ht₀pos hpre hpost pd hpd hsv hcons f hadm hode
      hjoin hclamp htraj
  have hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + η)) := hsm.1.ψ
  have hread0 : Cof F (T'.pl.psi0 (k + 1)) (f t₀) = T'.pl.childC k t₀ := by
    rw [hadm.hist t₀ ⟨ht0, le_rfl⟩]
    have hs : T.pl.tIn (k + 1) ≤ t₀ := by change T.pl.t (k + 1 - 1) ≤ t₀; simpa using ht₀
    have hs' : T.pl.tIn k ≤ t₀ := by change T.pl.t (k - 1) ≤ t₀; exact hSF.tmono.trans ht₀
    exact (historyOf_reads T T' b k pn Γ.box.Tera t₀ hs hs').2.2.2
  have hlam : 0 < pd.levFloor := by rw [hcons.clamps.2.2]; exact hbox.lev
  have hrestr : ∀ δ' : ℝ, 0 < δ' → δ' ≤ η →
      Kit.VolterraAdm 0 t₀ (t₀ + δ') Z (Region F Γ.R Γ.γ Γ.c Γ.r₀) f ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall (Z t₀) Γ.r) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt f
        (G F Kop Pr κc ops (lawU F pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
        (Icc t₀ (t₀ + δ')) t) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')) ∧
      ClampsInactive F Kop Pr κc ops pd Γ.RJ f υf t₀ (t₀ + δ') := by
    intro δ' _ hδ'η
    have hsub : Icc t₀ (t₀ + δ') ⊆ Icc t₀ (t₀ + η) := Icc_subset_Icc_right (by linarith)
    exact ⟨⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right (by linarith)), fun t ht ↦
        hadm.mem t (hsub ht)⟩,
      fun t ht ↦ hball t (hsub ht), fun t ht ↦ (hode t (hsub ht)).mono hsub,
      hψC.mono (Icc_subset_Icc_right (by linarith)), fun t ht ↦
        hclamp t ⟨ht₀.trans ht.1, ht.2.trans (by linarith)⟩⟩
  have hwrap : ∀ δ' : ℝ, 0 < δ' → δ' ≤ η →
      (t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
        T'.pl.psi0 (k + 1) * Cof F 1 (f t) <
          Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
        overTilt pd.psi0 (flatControl (slowOf pd t)) (pd.psi0 * Cof F 1 (f t)) < 1) →
      (t₀ < pd.manStart → T'.pl.psi0 (k + 1) * Cof F 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross →
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof F 1 (f (t₀ + δ'))) ≤ 1) →
      (pd.tCross ≤ t₀ → t₀ < pd.tCross + pd.D / pd.varpi → t₀ + δ' ≤ pd.tCross + pd.D / pd.varpi) →
      (δ' = η ∨
        (t₀ < pd.manStart ∧ T'.pl.psi0 (k + 1) * Cof F 1 (f (t₀ + δ')) =
          Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∨
        (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
          overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
            (pd.psi0 * Cof F 1 (f (t₀ + δ'))) = 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi)) →
      ∃ (T'' : Tower.TowerData g κc Pr),
        T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b)
        Kop T'' k c pn.β pn.Λ pn.aPrev (t₀ + δ') ∧
        T''.BaseOKRing Cg b ∧ T''.RunRegular k (t₀ + δ') ∧
        (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
        (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
        RunsAgreeUpTo T'' T' k t₀ ∧ (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
    intro δ' hδ' hδ'η hwin hnocross hwinEnd hnocrossEnd _ hend
    obtain ⟨hadm', hball', hode', hψC', hclamp'⟩ := hrestr δ' hδ' hδ'η
    have hδT : t₀ + δ' ≤ Γ.box.Tera := by linarith
    have hslice := local_step_aux_Uslice F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr Γ.Mυ t₀
        (t₀ + δ') Z f (rateHist T') υf
      ht0 (by linarith) hδT hSF.cont hmemZ hSF.histOK hadm'
        (hυfc.mono (Icc_subset_Icc_right (by linarith))) hυfh
      (fun s hs ↦ hυfb s ⟨hs.1, hs.2.trans (by linarith)⟩) htInF'
    have hN : ∀ t ∈ Icc t₀ (t₀ + δ'), g.NodeOK (xcOf F f t) ∧ ∀ j : Fin (F.k + 2),
        g.NodeOK (nodeOf F f j t) := by
      intro t ht
      have hz := hadm'.mem t ht
      exact ⟨hz.2.2.2.1, fun j ↦ hz.2.2.2.2.1 j⟩
    have hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
        HasDerivWithinAt (fun t ↦ Cof F pd.psi0 (f t))
          (CdotAt F pd.psi0 pd.levFloor (f t) (nodeGrads F Kop Pr κc ops f υf t) (υf t))
            (Icc t₀ (t₀ + δ')) t :=
      fun t ht _ ↦ Cof_deriv_along F Kop Pr κc ops (lawU F pd Γ.RJ) (Tower.TowerData.cwt T')
        (rateHist T') f t₀ (t₀ + δ') pd.psi0 pd.levFloor hlam hode'
        (fun s hs ↦ hυff s ⟨hs.1, hs.2.trans (by linarith)⟩)
        (fun s hs ↦ by rw [hcons.clamps.2.2]; exact (hlevf s ⟨hs.1, hs.2.trans (by linarith)⟩).le)
          hslice hN t ht
    have hχ0' : t₀ < T'.pl.manStart (k + 1) → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.chiK T' k t =
        0 := fun hlt t ht ↦
      T'.chiK_eq_zero_of_le_manStart k t hϖ0
        (ht.2.trans ((by linarith : t₀ + δ' ≤ t₀ + η).trans (hman hlt)))
    obtain ⟨T'', h1, h2, h3, -, h4, hRR, hfreeOut, hmargin, -⟩ :=
      local_step_repack Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η δ' hδ' hδ'η ht₀ hroom' hrun hB'
          hSF hfirst pd hpd hsv hcons f
      LφU MφU hφU hcompat hadm' hball' hode' hψC' hclamp' hslice hfree hχ0' hSFc.manStart_le hcwOK
        hCdot hwin hnocross hwinEnd hnocrossEnd hend
    have hle' : t₀ + δ' ≤ t₀ + η := by linarith
    have hPC : PathClass F ⊤ f (t₀ + δ') := PathClass.mono F hsm.1 hle'
    have hRC : ContDiffOn ℝ ∞ (rateOf F Kop Pr κc ops (lawU F pd Γ.RJ) t₀ (rateHist T') f)
        (Icc 0 (t₀ + δ')) :=
      hsm.2.mono (Icc_subset_Icc_right hle')
    exact ⟨T'', h1, h2, hRR hreg hPC hRC, hfreeOut, hmargin, h3, h4⟩
  have hC1 : ContinuousOn (fun t ↦ Cof F 1 (f t)) (Icc t₀ (t₀ + η)) :=
    (local_step_aux_Cof_continuousOn F 1).comp hfcont fun t ht ↦ hlevne t ht
  rcases hcase with ⟨hW1, _, hW3⟩ | ⟨hO1, hO2, hO3, hO4⟩ | ⟨hV1, hV2⟩ | hH
  · obtain ⟨δ', hδ', hδ'η, hneg, hend⟩ :=
      BoussinesqBlowup.Evolution.Tower.local_step_aux_cut t₀ η hη
      (fun t ↦ T'.pl.psi0 (k + 1) * Cof F 1 (f t) -
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
      ((continuousOn_const.mul hC1).sub continuousOn_const)
      (by rw [← local_step_repack_man_crossed_aux_Cof_oneR, hread0]; linarith)
    obtain ⟨T'', h1, h2, h5, h6, h7, h3, h4⟩ := hwrap δ' hδ' hδ'η
      (fun _ t ht ↦ by linarith [hneg t ht])
      (fun h ↦ absurd h (by linarith))
      (fun _ ↦ by
        rcases hend with ⟨heq, h⟩ | h
        · subst heq; exact (sub_neg.mp h).le
        · exact (sub_eq_zero.mp h).le)
      (fun h ↦ absurd h (by linarith)) (fun h ↦ absurd h (by linarith [hmc]))
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h5, h6, h7, h3, h4⟩
  · have hψeq : pd.psi0 = T'.pl.psi0 (k + 1) := hcons.psi0 hO3
    obtain ⟨δ', hδ', hδ'η, hneg, hend⟩ :=
      BoussinesqBlowup.Evolution.Tower.local_step_aux_cut t₀ η hη
      (fun t ↦ overTilt pd.psi0 (flatControl (slowOf pd t)) (pd.psi0 * Cof F 1 (f t)) - 1)
      ((local_step_aux_overTilt_cont F pd hψ0 hψ1 f _ hfcont hlevne).sub continuousOn_const)
      (by rw [← local_step_repack_man_crossed_aux_Cof_oneR, hψeq, hread0, ← hψeq]; linarith)
    obtain ⟨T'', h1, h2, h5, h6, h7, h3, h4⟩ := hwrap δ' hδ' hδ'η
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
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h5, h6, h7, h3, h4⟩
  · obtain ⟨δ', hδ', hδ'η, _, hend⟩ := BoussinesqBlowup.Evolution.Tower.local_step_aux_cut t₀ η hη
      (fun t ↦ t - (pd.tCross + pd.D / pd.varpi)) (by fun_prop) (by linarith)
    obtain ⟨T'', h1, h2, h5, h6, h7, h3, h4⟩ := hwrap δ' hδ' hδ'η
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun _ _ ↦ by
        rcases hend with ⟨-, h⟩ | h
        · linarith
        · linarith)
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr (Or.inr (Or.inr ⟨hV1, by linarith⟩)))
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h5, h6, h7, h3, h4⟩
  · have hD : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
    obtain ⟨T'', h1, h2, h5, h6, h7, h3, h4⟩ := hwrap η hη le_rfl
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun h ↦ absurd h (by linarith [hmc])) (fun _ h ↦ absurd h (by linarith))
      (fun _ h ↦ absurd h (by linarith)) (Or.inl rfl)
    exact ⟨T'', η, hη, le_rfl, h1, h2, h5, h6, h7, h3, h4⟩

end Evolution
end Ring
end EulerBlowup
