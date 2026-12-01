/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.ProfilesExist
import EulerBlowup.Evolution.MemberRuns.TopLayer.FlatPieces
import EulerBlowup.Evolution.PDE.BackgroundRows
import EulerBlowup.Evolution.Repack.Kinematics
import EulerBlowup.Layer.TimeRates.BraceParts.PieceVelocity
import EulerBlowup.SolutionConstruction.TimeRegularity.Readout.Amplitudes
import EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds
import EulerBlowup.StageStep.StageFamily.GainCeiling.Caps
import EulerBlowup.StageStep.NextStage.NodeRows
import EulerBlowup.StageStep.NextStage.OlderLayerInputs
import EulerBlowup.StageStep.NextStage.Statement
import EulerBlowup.TowerEstimates.Conclusion
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.SolutionConstruction.TimeRegularity.VelocityForce
import EulerBlowup.Tower.BaseRun.Existence
public import EulerBlowup.StageStep.StageFamily.Family
import CAS.CEGA

/-!
# A ring design exists

The thresholds, the smooth start, the burn in and the steering cutoff of the tower, the gauge bound
(`gaugeRows_div_add_cszSum_div_le`), and the existence of a ring design from the landing windows
(`ringDesignExists`).

## How it works

`ringDesignExists` takes the core radius `R₀ = 1`, the profiles of `profiles_exist`, a corrector
bump (`correctorBumpN_exists`), the steering cutoff of `steerCutoff_exists` and the background swirl
`Gbar0 = 10⁵ r₀³ / 2`, so that the effective buoyancy `kapC = 2 Gbar0 / r₀³` is `10⁵` at every ring
radius. `Tower.base_exists_ring` builds the first stage from the landing windows. The gauge
exponents and the threshold `NStar` are then chosen large enough for the row bounds, the node bounds
and `RingThresholdHyps`, and `Tower.hStep_of_theoremH_ring` turns them into the step `HStepRing`.
`Tower.towerExists_ring` builds the tower from the first stage and the step, and
`ringDesignOutput_of_tower` reads the design off it.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- The raw ring piece of index `0` is the zero presentation. -/
private theorem raw_piece_zero (Pr : Layer.Profiles) (p : Layer.LayerParams) {g : RingGeom}
    (B : Evolution.BgR g) (κc : ℝ) (D : Evolution.KinData p.M) (Nprev : ℝ) :
    Evolution.Raw.piece Pr p B κc D Nprev 0 = Layer.Pres2.zero := by rfl

/-- The swirl layer and the vorticity pieces of a node recipe are the raw ring layer and pieces of
its kinematic data over the background `BgR.ofNode B`. -/
private theorem gamLayer_omegaPiecesR_eq_raw (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B) (Nprev t : ℝ)
    (x : R2) :
    Layer.gamLayer Pr p R Nprev t x =
      Evolution.Raw.GamLayer Pr p (Evolution.BgR.ofNode B) κ R.kd Nprev t x ∧
    Layer.omegaPiecesR Pr p R Nprev t x =
      Evolution.Raw.omPieces Pr p (Evolution.BgR.ofNode B) κ R.kd Nprev t x := by
  have hp : ∀ j, Layer.piece Pr p R Nprev j =
      Evolution.Raw.piece Pr p (Evolution.BgR.ofNode B) κ R.kd Nprev j :=
    fun j ↦ (Evolution.piece_Ftilde_kd (fun _ _ ↦ 0) Pr p R Nprev j).1
  have hX : R.X = R.kd.X := rfl
  constructor
  · unfold Layer.gamLayer Layer.gamUpTo Evolution.Raw.GamLayer
    rw [Finset.sum_range_succ', raw_piece_zero,
      (Evolution.local_step_repack_core_aux_realTh_zero _ _ _ _).1, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hp, hX]
  · unfold Layer.omegaPiecesR Layer.omUpTo Evolution.Raw.omPieces
    rw [Finset.sum_range_succ', raw_piece_zero,
      (Evolution.local_step_repack_core_aux_realTh_zero _ _ _ _).2, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hp, hX]

/-- Raw ring layers and pieces built from agreeing backgrounds and kinematic data agree at time
`t`. -/
private theorem raw_layers_eq_of_dataAgreeR (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc Nprev : ℝ) {g : RingGeom}
    (B₁ B₂ : Evolution.BgR g) (D₁ D₂ : Evolution.KinData p.M) (t : ℝ) (ht : B₁.tIn ≤ t)
    (hA : Evolution.DataAgreeR B₁ B₂ D₁ D₂ t) :
    Evolution.Raw.GamLayer Pr p B₁ κc D₁ Nprev t = Evolution.Raw.GamLayer Pr p B₂ κc D₂ Nprev t ∧
    Evolution.Raw.omPieces Pr p B₁ κc D₁ Nprev t =
      Evolution.Raw.omPieces Pr p B₂ κc D₂ Nprev t := by
  have htt : t ∈ Icc B₁.tIn t := ⟨ht, le_rfl⟩
  obtain ⟨-, -, hdat⟩ := Evolution.raw_causal_aux_data hA ht κc p.N
  obtain ⟨hX, -⟩ := hdat t htt
  have hfam := fun j ↦ Evolution.raw_causal_aux_fam Pr p κc Nprev B₁ B₂ D₁ D₂ t hA ht j j t htt
  constructor
  · funext x
    unfold Evolution.Raw.GamLayer
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨⟨hL, hg⟩, -⟩ := hfam j
    simp only [Evolution.Raw.piece, Layer.Pres2.realTh, Layer.Pres2.phase, hL, hg, hX]
  · funext x
    unfold Evolution.Raw.omPieces
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨-, ⟨hL, hg⟩⟩ := hfam j
    simp only [Evolution.Raw.piece, Layer.Pres2.realOm, Layer.Pres2.phase, hL, hg, hX]

/-- Flatness at the birth time: when the recipe data agree with data carrying `RegDataR`, the `C^m`
norms of the swirl layer and of the vorticity pieces are `O((t - tIn)^n)` for every `n`. -/
private theorem layers_flat_of_dataAgreeR (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ) {B' : Evolution.BgR g} {D : Evolution.KinData p.M}
    {τ Rb γ c r₀ : ℝ}
    (h : Evolution.RegDataR Pr p κ B' D τ Rb γ c r₀) (htin : B.tIn = B'.tIn)
    (hag : ∀ t ∈ Icc B.tIn τ, Evolution.DataAgreeR (Evolution.BgR.ofNode B) B' R.kd D t) (n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc B.tIn τ,
      Analysis.cnorm m (fun x ↦ Layer.gamLayer Pr p R Nprev t x) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ n) ∧
      Analysis.cnorm m (fun x ↦ Layer.omegaPiecesR Pr p R Nprev t x) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ n) := by
  obtain ⟨C, hC0, hC⟩ := Evolution.top_layer_flat_ring_s_pot_6_aux_layerR_flat g Pr p κ Nprev
      (τ - B'.tIn) Rb γ c r₀ m n
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  obtain ⟨hG', hO'⟩ := raw_layers_eq_of_dataAgreeR Pr p κ Nprev
      (Evolution.BgR.ofNode B) B' R.kd D t ht.1 (hag t ht)
  have hG : (fun x ↦ Layer.gamLayer Pr p R Nprev t x) =
      Evolution.Raw.GamLayer Pr p B' κ D Nprev t :=
    (funext fun x ↦ (gamLayer_omegaPiecesR_eq_raw Pr p R Nprev t x).1).trans hG'
  have hO : (fun x ↦ Layer.omegaPiecesR Pr p R Nprev t x) =
      Evolution.Raw.omPieces Pr p B' κ D Nprev t :=
    (funext fun x ↦ (gamLayer_omegaPiecesR_eq_raw Pr p R Nprev t x).2).trans hO'
  rw [hG, hO, htin]
  exact hC B' D τ le_rfl h t (htin ▸ ht)

/-- A `C^k` bound on a set bounds every mixed partial of order at most `k` at its points. -/
private theorem abs_mixedPartial_le_of_cnormOn_le {S : Set R2} {k : ℕ} {f : R2 → ℝ}
    {r : ℝ} (h : Analysis.cnormOn S k f ≤ ENNReal.ofReal r) (a b : ℕ) (hab : a + b ≤ k)
    {x : R2} (hx : x ∈ S) : |Analysis.mixedPartial a b f x| ≤ max r 0 := by
  unfold Analysis.mixedPartial
  set w : List (Fin 2) := List.replicate a (0 : Fin 2) ++ List.replicate b (1 : Fin 2) with hw
  have hwl : w.length ≤ k := by simp [hw, hab]
  have h1 : ((‖iteratedPartialDeriv w f x‖₊ : ℝ≥0) : ℝ≥0∞) ≤ Analysis.cnormOn S k f :=
    le_iSup_of_le w (le_iSup_of_le hwl (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
  have h2 := ENNReal.toReal_le_of_le_ofReal (le_max_right r 0)
    (h1.trans (h.trans (ENNReal.ofReal_le_ofReal (le_max_left r 0))))
  simpa [Real.norm_eq_abs] using h2

/-- `gradSize X ≥ 1/3` gives `gradSq X ≥ 1/18`. -/
private theorem gradSq_ge_of_gradSize_ge (X : R2 → ℝ) (x : R2)
    (h : 1 / 3 ≤ gradSize X x) :
    1 / 18 ≤ Layer.gradSq X x := by
  have hop : gradSize X x ≤ |pd 0 X x| + |pd 1 X x| := by
    unfold gradSize
    exact (fderiv ℝ X x).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)
  unfold Layer.gradSq
  nlinarith [sq_abs (pd 0 X x), sq_abs (pd 1 X x), sq_nonneg (|pd 0 X x| - |pd 1 X x|),
      abs_nonneg (pd 0 X x), abs_nonneg (pd 1 X x)]

/-- The velocity jets of a well formed node background are smooth in time on `[tIn, τ]`. -/
private theorem contDiffOn_jU {g : RingGeom} (B : Layer.NodeBackground g) (hwf : B.WellFormed)
    (i : Fin 2) (a b : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ B.toBackground.jU i a b t) (Icc B.tIn B.τ) := by
  obtain ⟨-, -, -, hsubB, -⟩ := Layer.pjw_s_pot_6_aux10_Dgeom B hwf
  have hr := g.r₀_pos
  have hUi : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) :=
    ((Layer.pjw_s_pot_6_aux2_bg B hwf).2.1 i).mono hsubB
  let χ : ContDiffBump (0 : R2) := ⟨g.r₀ / 8, g.r₀ / 4, by positivity, by linarith⟩
  set F : ℝ → R2 → ℝ := fun t x ↦ (χ : R2 → ℝ) x * B.U t x i with hF
  have hFs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    intro z hz
    by_cases hx : ‖z.2‖ < g.r₀ / 2
    · have hb : Metric.ball (0 : R2) (g.r₀ / 2) ∈ 𝓝 z.2 :=
        Metric.isOpen_ball.mem_nhds (by simpa using hx)
      refine ((χ.contDiff.comp contDiff_snd).contDiffOn.mul hUi z
        ⟨(mem_prod.1 hz).1, mem_of_mem_nhds hb⟩).mono_of_mem_nhdsWithin ?_
      rw [← Prod.mk.eta (p := z), nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hb)
    · push Not at hx
      have hev : (fun w : ℝ × R2 ↦ F w.1 w.2) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        have ho : IsOpen {w : ℝ × R2 | g.r₀ / 4 < ‖w.2‖} :=
          isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
        filter_upwards [ho.mem_nhds (show g.r₀ / 4 < ‖z.2‖ by linarith)] with w hw
        have : (χ : R2 → ℝ) w.2 = 0 := χ.zero_of_le_dist (by simpa [dist_zero_right] using hw.le)
        simp [hF, this]
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
  have hJ := (Kit.iterPartial_slice_contDiffOn F B.tIn B.τ hFs []).2 a b
  refine hJ.congr (fun t _ ↦ ?_)
  change Analysis.mixedPartial a b (fun x ↦ B.U t x i) 0 = Analysis.mixedPartial a b (F t) 0
  unfold Analysis.mixedPartial
  apply Layer.pjw_s_pot_6_aux10_iter_congr_pt
  filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (show (0 : ℝ) < g.r₀ / 8 by positivity))] with x hx
  have : (χ : R2 → ℝ) x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  simp [hF, this]

/-- A node recipe satisfying the recipe hypotheses, with continuous and bounded node velocity,
carries regularity data `RegDataR` for some constants. -/
private theorem regDataR_of_recipeHyp {g : RingGeom} (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B) {K : Layer.S4Const}
    {Nprev Cg : ℝ} (hH : Layer.RecipeHyp p R K Nprev Cg) (hGl : Layer.S4GlobalHypRing B p K)
    (hxd : ContinuousOn (nodeVel B.xc) (Icc B.tIn B.τ))
    (hxdb : ∃ Rb : ℝ, ∀ t ∈ Icc B.tIn B.τ, ‖nodeVel B.xc t‖ ≤ Rb) :
    ∃ Rr γ c r₀ : ℝ, Evolution.RegDataR Pr p κ (Evolution.BgR.ofNode B) R.kd B.τ Rr γ c r₀ := by
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hr := g.r₀_pos
  have hph0 := hH.phase B.tIn (left_mem_Icc.2 hab.le)
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'
  have hℓ'pos : 0 < ℓ' := hph0.ℓ'_pos
  have hℓ'le : ℓ' ≤ g.R₀ / 2 := hph0.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_, _, hsubH, _, _⟩ := Layer.pjw_s_pot_6_aux10_Dgeom B hwf
  have hballH : Metric.ball (0 : R2) (3 * g.r₀ / 4) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) :=
    fun x hx ↦ (abs_lt.1 ((Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans_lt
      (mem_ball_zero_iff.1 hx))).1
  obtain ⟨hThD, hUD, hOmD, -, -, -, -, -, -⟩ := Layer.pjw_s_pot_6_aux2_bg B hwf
  have hUH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := hwf.smoothU.mono hsubH
  have hxcC : ContinuousOn B.xc (Icc B.tIn B.τ) := hwf.smoothxc.continuousOn
  have hThS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Th :=
    Layer.time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Th hxcC hwf.node_ok
      hThD hGl.thSupp
  have hOmS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om :=
    Layer.time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Om hxcC hwf.node_ok
      hOmD hGl.omSupp
  obtain ⟨hΦs, hRs⟩ := Layer.pjw_s_pot_6_auxdProps R hwf hH.coefSmooth.1 hH.coefSmooth.2.1
      hH.coefSmooth.2.2
  have hXt : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) := Layer.pjw_s_pot_6_aux10_XtSmooth B
    (hUH.mono (Set.prod_mono le_rfl hballH)) R.Xt R.phase.solves
  have hGen : ContinuousOn (fun t ↦
      Layer.ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)) (Icc B.tIn B.τ) := by
    have := hH.coefSmooth.1.continuousOn
    have := hH.coefSmooth.2.1.continuousOn
    have := hH.coefSmooth.2.2.continuousOn
    simp only [Layer.ampGenRing_eq]
    fun_prop
  obtain ⟨CX, hCX⟩ := isCompact_Icc.exists_bound_of_continuousOn hXt.continuousOn
  obtain ⟨CR, hCR⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hRs.continuousOn
  obtain ⟨Rb, hRb⟩ := hxdb
  have hjTh : ∀ a b : ℕ, ContDiffOn ℝ ∞ (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn B.τ) :=
    (Kit.iterPartial_slice_contDiffOn B.Th B.tIn B.τ hThS []).2
  have hjOm : ∀ a b : ℕ, ContDiffOn ℝ ∞ (fun t ↦ B.toBackground.jOm a b t) (Icc B.tIn B.τ) :=
    (Kit.iterPartial_slice_contDiffOn B.Om B.tIn B.τ hOmS []).2
  set Rj : ℝ := (|K.P| + 1) ^ (p.M + 2) with hRj
  have hRj0 : 0 ≤ Rj := by rw [hRj]; positivity
  have hRj1 : ∀ k ≤ p.M + 1, max (K.P ^ (k + 1)) 0 ≤ Rj := fun k hk ↦ max_le
    ((le_abs_self _).trans ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _)
      (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (abs_nonneg _)) (by omega))))) hRj0
  have h02 : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self (by norm_num)
  have hjets : ∀ t ∈ Icc B.tIn B.τ, ∀ a b : ℕ, a + b ≤ p.M + 1 →
      |B.toBackground.jTh a b t| ≤ Rj ∧ (∀ i : Fin 2, |B.toBackground.jU i a b t| ≤ Rj) ∧
        |B.toBackground.jOm a b t| ≤ Rj := fun t ht a b hab' ↦ by
    have hk : a + b ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) :=
      hab'.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _))
    exact ⟨(abs_mixedPartial_le_of_cnormOn_le (hH.taylorTh t ht _ hk) a b le_rfl h02).trans
      (hRj1 _ hab'), fun i ↦ (abs_mixedPartial_le_of_cnormOn_le (hH.taylorU t ht i _ hk) a b le_rfl
        h02).trans (hRj1 _ hab'),
      (abs_mixedPartial_le_of_cnormOn_le (hH.taylorOm t ht _ hk) a b le_rfl h02).trans
        (hRj1 _ hab')⟩
  refine ⟨max (max CX CR) (max Rb Rj), p.gammaStar, 1 / 18, 2 * ℓ', ?_⟩
  have hRjle : Rj ≤ max (max CX CR) (max Rb Rj) := (le_max_right _ _).trans (le_max_right _ _)
  exact
    { planar :=
        { tIn_le := hab.le
          κ_pos := hH.gauge.kappa.1
          Aflat := hH.gauge.Aflat.1
          R_nonneg := hRj0.trans hRjle
          γ_one := hph0.one_le_γ
          c_pos := by norm_num
          radii := by linarith
          Xt_cont := hXt.continuousOn
          Xt_bd := fun t ht ↦ (hCX t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
          Phi_cont := hΦs.continuousOn
          Phi_bd := fun s hs t ht ↦ hH.deform t ht s hs
          Phi_id := fun t ht ↦ R.flow.init t ht
          Phi_cocycle := fun s hs t ht u hu ↦ Layer.linPropagator_cocycle _ _ _
            (Layer.continuousOn_D_of_contDiffOn B.toBackground hab
              (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
              (hballH (Metric.mem_ball_self (by positivity))) hUH) R.Phi R.flow u hu t ht s hs
          Rhat_cont := hRs.continuousOn
          Rhat_bd := fun s hs t ht ↦
            (hCR (s, t) ⟨hs, ht⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
          nondeg := fun t ht x hx ↦
            gradSq_ge_of_gradSize_ge (R.X t) x
              (Layer.phaseRing_grad_band_X g (R.X t) p.M p.gammaStar K.CX ℓ' (hH.phase t ht) x hx).1
          xiN_bd := fun t ht ↦
            (show (1 : ℝ) / 18 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) by cega).trans (hH.stretch t ht).1
          jTh_cont := fun a b _ ↦ (hjTh a b).continuousOn
          jU_cont := fun i a b _ ↦ (contDiffOn_jU B hwf i a b).continuousOn
          jOm_cont := fun a b _ ↦ (hjOm a b).continuousOn
          jets_bd := fun t ht a b hab' ↦ by
            obtain ⟨h1, h2, h3⟩ := hjets t ht a b (by omega)
            exact ⟨h1.trans hRjle, fun i ↦ (h2 i).trans hRjle, h3.trans hRjle⟩ }
      node_ok := hwf.node_ok
      xc_cont := hxcC
      xcdot_cont := hxd
      xcdot_bd := fun t ht ↦ (hRb t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
      smooth_bg := fun t ht ↦ by
        refine ⟨?_, ?_, fun i ↦ ?_⟩
        · exact contDiffOn_univ.1
              (hThS.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x _ ↦ ⟨ht, mem_univ x⟩))
        · exact contDiffOn_univ.1
              (hOmS.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x _ ↦ ⟨ht, mem_univ x⟩))
        · have hsub : Metric.ball (0 : R2) g.R₀ ⊆ Layer.halfPlaneN g (B.xc t) := fun x hx ↦
            Layer.time_rates_force_good_brace_ring_s_asm_5_aux_closedBall_sub_halfPlaneN
              (hwf.node_ok t ht)
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
          exact (hUD i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨ht, hsub hx⟩)
      r₀_le := by linarith
      Rhat_id := fun s hs ↦ R.prop.init s hs
      Rhat_cocycle := fun t ht s hs σ hσ ↦
        (Layer.linPropagator_cocycle _ _ _ hGen R.Rhat R.prop σ hσ s hs t ht).symm
      jTh_hi_cont := fun a b _ ↦ (hjTh a b).continuousOn
      jTh_hi_bd := fun t ht a b hab' ↦ (hjets t ht a b (by omega)).1.trans hRjle }

/-- The node velocity of the background `nbg m` is continuous and bounded. -/
private theorem nodeVel_nbg_continuousOn_bounded {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) (k m : ℕ)
    (hNK : T.NodeKinematics k (T.pl.t (k + 1))) (hm : m ≤ k + 1) (h0 : 0 ≤ T.pl.tIn m)
    (hlt : T.pl.tIn m < T.pl.t (k + 1)) :
    ContinuousOn (nodeVel (T.nbg m (T.pl.t (k + 1))).xc)
      (Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ) ∧
    ∃ Rb : ℝ, ∀ t ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ,
      ‖nodeVel (T.nbg m (T.pl.t (k + 1))).xc t‖ ≤ Rb := by
  set τ' := T.pl.t (k + 1)
  have hd := Tower.TowerData.nbg_mu_eq_aux_clampExt (T.node m) (fun u ↦ T.Vlt m u (T.nodeRel m u))
      (T.pl.tIn m) τ' hlt
    (fun u hu ↦ hNK.nodes m hm u hu (h0.trans hu.1))
  have hcont : ContinuousOn (nodeVel (T.nbg m τ').xc) (Icc (T.pl.tIn m) τ') :=
    (hNK.nodes_cont m hm).congr fun u hu ↦ by
      change derivWithin (fun s ↦ T.node m (max (min s τ') (T.pl.tIn m)) +
          (s - max (min s τ') (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) τ') (max (min s τ') (T.pl.tIn m))) (Ici 0) u = _
      exact (hd u hu).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 u (Set.mem_Ici.2 (h0.trans hu.1)))
  exact ⟨hcont, isCompact_Icc.exists_bound_of_continuousOn hcont⟩

/-- Two kinematic recipes on the ring for the same layer have agreeing data from the birth time
on. -/
private theorem dataAgreeR_of_isKinOnRing {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (R₁ R₂ : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (h₁ : T.IsKinOnRing m τ' R₁)
    (h₂ : T.IsKinOnRing m τ' R₂) :
    ∀ t ∈ Icc (T.pl.tIn m) τ',
      Evolution.DataAgreeR (Evolution.BgR.ofNode (T.nbg m τ')) (Evolution.BgR.ofNode (T.nbg m τ'))
        R₁.kd R₂.kd t := by
  intro t ht
  have hI : ∀ s ∈ Icc (T.nbg m τ').tIn t, s ∈ Icc (T.pl.tIn m) τ' :=
    fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨⟨rfl, rfl, rfl, fun s _ ↦ ⟨rfl, rfl, rfl⟩⟩, ⟨fun s hs ↦ ?_, fun s hs s' hs' ↦ ⟨?_, ?_⟩⟩,
      fun s _ ↦ ⟨rfl, rfl⟩⟩
  · have e : Analysis.Poly.eval (R₁.Xt s) = Analysis.Poly.eval (R₂.Xt s) := by
      funext x; change R₁.X s x = R₂.X s x; rw [h₁.X_eq s (hI s hs) x, h₂.X_eq s (hI s hs) x]
    change R₁.Xt s = R₂.Xt s
    rw [← Analysis.D3_1_jet_eval _ (R₁.Xt s), ← Analysis.D3_1_jet_eval _ (R₂.Xt s), e]
  · change R₁.Phi s s' = R₂.Phi s s'
    rw [h₁.Phi_eq s' (hI s' hs') s (hI s hs), h₂.Phi_eq s' (hI s' hs') s (hI s hs)]
  · change R₁.Rhat s s' = R₂.Rhat s s'
    exact (Tower.layerR_congr_of_isKinOnRing_aux_Rhat R₂ R₁ s s'
      (by rw [h₁.Rtil_eq s' (hI s' hs') s (hI s hs), h₂.Rtil_eq s' (hI s' hs') s (hI s hs)]))

/-- Every layer of the ring tower is flat at its birth: the swirl layer and the vorticity pieces of
any kinematic recipe on the ring have all `C^m` norms of size `O((t - tIn)^n)`. -/
private theorem thresholds_flat_of_tower (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∀ k m : ℕ, 1 ≤ m → m ≤ k →
    ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m (T.pl.t (k + 1)))),
      T.IsKinOnRing m (T.pl.t (k + 1)) R →
        (∀ n' m' : ℕ, ∃ C : ℝ,
          ∀ t ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ,
          Analysis.cnorm m' (fun x ↦ Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t x) ≤
            ENNReal.ofReal (C * (t - (T.nbg m (T.pl.t (k + 1))).tIn) ^ n')) ∧
        (∀ n' m' : ℕ, ∃ C : ℝ,
          ∀ t ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ,
          Analysis.cnorm m' (fun x ↦ Layer.omegaPiecesR Pr (T.pl.P m) R (T.pl.N (m - 1)) t x) ≤
            ENNReal.ofReal (C * (t - (T.nbg m (T.pl.t (k + 1))).tIn) ^ n')) := by
  intro k m hm hmk R hR
  have hk : 1 ≤ k := hm.trans hmk
  have hred := fun k (hk : 1 ≤ k) ↦ (hT.state k hk).1
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    (hred (c + 1) (by omega)).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have ht0 : T.pl.t 0 = 0 := (hred 1 le_rfl).t_zero
  have h0 : 0 ≤ T.pl.tIn m := ht0 ▸ hsm.monotone (Nat.zero_le (m - 1))
  have hlt : T.pl.tIn m < T.pl.t (k + 1) := hsm (by omega : m - 1 < k + 1)
  have hI : T.pl.t (k + 1) ∈ T.pl.I k := ⟨hsm.monotone (Nat.le_succ k), le_rfl⟩
  obtain ⟨-, -, ⟨R₂, hR₂, -, Kc, hH, hGl, -⟩, -⟩ := hT.older k hk (T.pl.t (k + 1)) hI m hm hmk
  obtain ⟨_, hrun⟩ := hT.run k hk
  obtain ⟨hxd, hxdb⟩ := nodeVel_nbg_continuousOn_bounded T k m hrun.nodeKin (by omega) h0 hlt
  obtain ⟨Rr, γ, c, r₀, hReg⟩ := regDataR_of_recipeHyp Pr (T.pl.P m) R₂ hH hGl hxd hxdb
  have hag := dataAgreeR_of_isKinOnRing T m (T.pl.t (k + 1)) R R₂ hR hR₂
  have key := fun n' m' ↦
    layers_flat_of_dataAgreeR Pr (T.pl.P m) R (T.pl.N (m - 1)) hReg rfl hag n' m'
  exact ⟨fun n' m' ↦ by obtain ⟨C, -, hC⟩ := key n' m'; exact ⟨C, fun t ht ↦ (hC t ht).1⟩,
    fun n' m' ↦ by obtain ⟨C, -, hC⟩ := key n' m'; exact ⟨C, fun t ht ↦ (hC t ht).2⟩⟩

/-- The base node is smooth on `[tIn 0, Tstar)`. -/
private theorem node0_smooth_of_tower (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ContDiffOn ℝ ∞ (T.node 0) (Ici (T.pl.tIn 0) ∩ Iio T.pl.Tstar) := by
  rintro x ⟨hx1, hx2⟩
  have hx0 : T.pl.t 0 ≤ x := hx1
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup (show x < ⨆ k, T.pl.t k from hx2)
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h ↦ by subst h; linarith
  obtain ⟨c, t₁, ht₁, -, hreg⟩ := hT.self k hk1
  refine ((hreg.nodes 0 (Nat.zero_le _)) x ⟨hx1, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, by change x < t₁; linarith,
    fun y ⟨hy1, hy2, _⟩ ↦ ⟨hy2, hy1.le⟩⟩

/-- The burn in of the tower: for a time `1/N_(m-1)` after the birth of layer `m` the propagator
`Rtil` has norm at most `e^3`, and `1/N_(m-1) ≤ 2/σ`. -/
private theorem burn_of_tower (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
 :
    ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, T.pl.t m ≤ s → s < T.pl.Tstar →
      ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
        (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
          ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
        (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc := by
  intro m hm s hs hsT R hR
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hs0 : 0 ≤ s := by linarith [hSF.t_zero, hSF.t_strictMono.monotone (Nat.zero_le m)]
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT s ⟨hs0, hsT⟩
  have hmn : m ≤ n + 1 := by
    by_contra h
    linarith [hSF.t_strictMono.monotone (show n + 1 ≤ m by omega)]
  refine ⟨fun t ht htr ↦ ?_, hT.burnin n m hm hmn s hnI⟩
  obtain ⟨tv, -, -, hbirth, -⟩ := (hT.state (n + 1) (by omega)).2.birth m hm hmn
  rw [hR.Rtil_eq (T.pl.tIn m)
    ⟨le_rfl, (hSF.t_strictMono.monotone (Nat.sub_le m 1)).trans hs⟩ t ht]
  exact hbirth t ⟨ht.1, htr⟩

/-- A steering cutoff exists. -/
theorem steerCutoff_exists : ∃ η : ℝ → ℝ, ReducedSystem.SteerCutoff η := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  exact ⟨f, f.contDiff, fun r hr ↦ f.one_of_mem_closedBall (by simpa [f, Real.dist_eq] using hr),
    fun r hr ↦ f.zero_of_le_dist (by simpa [f, Real.dist_eq] using hr)⟩

/-- `N^(-2+2/80) (log N)^C ≤ c` for all large `N`. -/
private theorem core0_threshold_eventually (C c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → N ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log N ^ C ≤ c := by
  have h := (isLittleO_log_rpow_rpow_atTop C (show (0 : ℝ) < 2 - 2 * (1 / 80 : ℝ) by norm_num))
    |>.tendsto_div_nhds_zero
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [h.eventually (eventually_le_nhds hc), eventually_gt_atTop 0] with N hN hN0
  rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, mul_comm] at hN
  convert hN using 4
  norm_num

/-- `(log N)^a ≤ (log N)^(a + d) / 2` when `N ≥ e^2` and `d ≥ 1`. -/
private theorem gauge_half_of_gap (N a d : ℝ) (hN : Real.exp 2 ≤ N) (ha : 0 ≤ a) (hd : 1 ≤ d) :
    Real.log N ^ a ≤ Real.log N ^ (a + d) / 2 := by
  have _ := ha
  have hlog : 2 ≤ Real.log N := (Real.le_log_iff_exp_le ((Real.exp_pos 2).trans_le hN)).2 hN
  have h1 : 2 ≤ Real.log N ^ d := hlog.trans (Real.self_le_rpow_of_one_le (by linarith) hd)
  rw [Real.rpow_add (by linarith), le_div_iff₀ two_pos]
  nlinarith [Real.rpow_nonneg (show 0 ≤ Real.log N by linarith) a]

/-- The radial cutoff `s ↦ η(max s 0 / R₀)` built from a steering cutoff is smooth, equal to `1` for
`s ≤ R₀/2` and to `0` for `s ≥ R₀`. -/
private theorem radialCutoff_of_steerCutoff (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ η (max s 0 / g.R₀)) ∧ (∀ s, s ≤ g.R₀ / 2 → η (max s 0 / g.R₀) = 1) ∧
    (∀ s, g.R₀ ≤ s → η (max s 0 / g.R₀) = 0) ∧
    (∀ s : ℝ, 0 ≤ s → η (max s 0 / g.R₀) = η (s / g.R₀)) := by
  have hR := g.R₀_pos
  have hone : ∀ s, s ≤ g.R₀ / 2 → η (max s 0 / g.R₀) = 1 := fun s hs ↦ hη.one_on _ (by
    rw [abs_of_nonneg (div_nonneg (le_max_right _ _) hR.le), div_le_iff₀ hR]
    exact max_le (by linarith) (by linarith))
  refine ⟨contDiff_iff_contDiffAt.2 fun s ↦ ?_, hone, fun s hs ↦ hη.zero_off _ ?_,
    fun s hs ↦ by rw [max_eq_left hs]⟩
  · rcases lt_or_ge s (g.R₀ / 2) with hs | hs
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun s' hs' ↦ hone s' hs'.le)
    · have hev : (fun s : ℝ ↦ η (max s 0 / g.R₀)) =ᶠ[𝓝 s] fun s ↦ η (s / g.R₀) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : (0 : ℝ) < s))
          fun s' (hs' : 0 < s') ↦ by rw [max_eq_left hs'.le]
      exact (hη.smooth.comp (contDiff_id.div_const _)).contDiffAt.congr_of_eventuallyEq hev
  · rw [max_eq_left (hR.le.trans hs), abs_of_nonneg (div_nonneg (hR.le.trans hs) hR.le),
      le_div_iff₀ hR]
    linarith

/-- If `4 ≤ N_j` and `N_j^2 ≤ N_(j+1)` up to `n ≥ 1`, then `∑_(j=1)^n N_j^(-1/2) ≤ 2 N_1^(-1/2)`. -/
private theorem sum_rpow_neg_half_le (N : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (h4 : ∀ j, 1 ≤ j → j ≤ n → 4 ≤ N j) (hsq : ∀ j, 1 ≤ j → j + 1 ≤ n → N j ^ 2 ≤ N (j + 1)) :
    ∑ j ∈ Finset.Icc 1 n, N j ^ (-(1 / 2 : ℝ)) ≤ 2 * N 1 ^ (-(1 / 2 : ℝ)) := by
  have hhalf : ∀ j, 1 ≤ j → j + 1 ≤ n →
      2 * N (j + 1) ^ (-(1 / 2 : ℝ)) ≤ N j ^ (-(1 / 2 : ℝ)) := fun j hj hjn ↦ by
    have hNp : 0 < N j := by linarith [h4 j hj (by omega)]
    have hh := Real.rpow_le_rpow_of_nonpos (by norm_num) (h4 j hj (by omega))
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by norm_num] at hh
    have h1 : N (j + 1) ^ (-(1 / 2 : ℝ)) ≤ (N j ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (hsq j hj hjn) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le] at h1
    nlinarith [Real.rpow_nonneg hNp.le (-(1 / 2 : ℝ)), Real.rpow_add hNp (-(1 / 2 : ℝ)) (-(1 / 2))]
  have key : ∀ m, 1 ≤ m → m ≤ n → ∑ j ∈ Finset.Icc 1 m, N j ^ (-(1 / 2 : ℝ)) +
      N m ^ (-(1 / 2 : ℝ)) ≤ 2 * N 1 ^ (-(1 / 2 : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; rw [Finset.Icc_self, Finset.sum_singleton]; linarith
    | succ m hm ih =>
      intro hmn
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith [ih (by omega), hhalf m hm hmn]
  linarith [key n hn le_rfl,
    Real.rpow_nonneg (by linarith [h4 n hn le_rfl] : 0 ≤ N n) (-(1 / 2 : ℝ))]

/-- Numerical step of the threshold check in `ringDesignExists`: the gauge rows over `r₀` plus the
amplitude and corrector sums over `Gbar0` stay below `5e-7`. -/
private theorem rows_div_add_sum_div_le (N c : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (G1 Gk Gk1 A0 r0 Gbar0 : ℝ)
    (hN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ N j) (hlad : ∀ j, 1 ≤ j → j ≤ k → N j ^ 2 ≤ N (j + 1))
    (hc : ∀ i ∈ Finset.Icc 1 k, 0 ≤ c i ∧ c i ≤ N i ^ (-(1 / 2 : ℝ)))
    (hN1 : N 1 ^ (-(1 / 2 : ℝ)) ≤ 5e-8)
    (e1 : G1 * r0⁻¹ ≤ 1e-13) (ek : Gk * r0⁻¹ ≤ 1e-13) (ek1 : Gk1 * r0⁻¹ ≤ 1e-13)
    (eA : A0 * (2 * G1 + Gk + Gk1) ≤ 4e-13)
    (hGb : 1 ≤ Gbar0) :
    12 * (G1 + Gk + Gk1) / r0 + (A0 * (2 * G1 + Gk + Gk1) + ∑ i ∈ Finset.Icc 1 k, c i) /
      Gbar0 ≤ 5e-7 := by
  have hsum : ∑ i ∈ Finset.Icc 1 k, c i ≤ 2 * N 1 ^ (-(1 / 2 : ℝ)) :=
    (Finset.sum_le_sum fun i hi ↦ (hc i hi).2).trans (sum_rpow_neg_half_le N hk
      (fun j hj hjk ↦ hN4 j hj (by omega)) fun j hj hjk ↦ hlad j hj (by omega))
  have hfirst : 12 * (G1 + Gk + Gk1) / r0 ≤ 3.6e-12 := by
    rw [div_eq_mul_inv]
    nlinarith only [e1, ek, ek1]
  have hsecond : (A0 * (2 * G1 + Gk + Gk1) + ∑ i ∈ Finset.Icc 1 k, c i) / Gbar0 ≤ 2e-7 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- For a tower with `N_i ≥ 4` and `N_i² ≤ N_(i+1)`, terms below `N_i^(-1/2)` sum to at most `1`. -/
private theorem sum_Ico_le_one_of_le_rpow_neg_half (P : ℕ → Layer.LayerParams) (a : ℕ → ℝ)
    (h4 : ∀ i, 1 ≤ i → 4 ≤ (P i).N) (hsq : ∀ i, 1 ≤ i → (P i).N ^ 2 ≤ (P (i + 1)).N)
    (ha : ∀ i, 1 ≤ i → a i ≤ (P i).N ^ (-(1 / 2 : ℝ))) :
    ∀ l, ∑ i ∈ Finset.Ico 1 l, a i ≤ 1 := by
  intro l
  rcases Nat.lt_or_ge l 2 with hl | hl
  · rw [Finset.Ico_eq_empty_of_le (by omega)]; simp
  have e : Finset.Ico 1 l = Finset.Icc 1 (l - 1) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num) (h4 1 le_rfl)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by norm_num] at h1
  rw [e]
  linarith [(Finset.sum_le_sum fun i hi ↦ ha i (Finset.mem_Icc.1 hi).1).trans
    (sum_rpow_neg_half_le (fun i ↦ (P i).N) (n := l - 1) (by omega) (fun j hj _ ↦ h4 j hj)
      fun j hj _ ↦ hsq j hj)]

/-- The parked amplitudes times their gauges sum to at most `G` over any range of layers. -/
private theorem sum_thetaPark_mul_gauge_le (P : ℕ → Layer.LayerParams) (Cg : ℝ → ℝ)
    (G : ℝ) (hG : 1 ≤ G)
    (h4 : ∀ i, 1 ≤ i → 4 ≤ (P i).N) (hsq : ∀ i, 1 ≤ i → (P i).N ^ 2 ≤ (P (i + 1)).N)
    (hgauge : ∀ i, 1 ≤ i → (P i).gauge (Cg (P i).β) ≤ (P i).N ^ ((P i).β / 4)) :
    ∀ l, ∑ i ∈ Finset.Ico 1 l, (P i).thetaPark * (P i).gauge (Cg (P i).β) ≤ G := by
  refine fun l ↦ (sum_Ico_le_one_of_le_rpow_neg_half P _ h4 hsq (fun i hi ↦ ?_) l).trans hG
  have hN1 : (1 : ℝ) ≤ (P i).N := by linarith [h4 i hi]
  have hN0 : (0 : ℝ) < (P i).N := by linarith
  have hβ := (P i).β_le
  unfold Layer.LayerParams.thetaPark
  calc (P i).N ^ (-1 + (P i).β) * (P i).gauge (Cg (P i).β) ≤
        (P i).N ^ (-1 + (P i).β) * (P i).N ^ ((P i).β / 4) :=
        mul_le_mul_of_nonneg_left (hgauge i hi) (Real.rpow_nonneg hN0.le _)
    _ = (P i).N ^ (-1 + (P i).β + (P i).β / 4) := by rw [← Real.rpow_add hN0]
    _ ≤ (P i).N ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- Away from the base, the tower frequency `N j` is the frequency of layer `j`. -/
private theorem N_eq_of_one_le {κ : ℝ} {Pr : Profiles} (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    {j : ℕ} (hj : 1 ≤ j) : T.N j = (T.P j).N :=
  ite_eq_right (by omega)

/-- The gauge bounds of `ringDesignExists` give `N_j^(-2+2β) gaugeL Cn j ≤ 1e-13`. -/
private theorem row_le_of_gauge_bounds {g : RingGeom} {κc : ℝ} {Pr : Profiles} {Cn : ℝ → ℝ}
    {T : Tower.TowerData g κc Pr} {j : ℕ}
    (h : T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * T.gaugeL Cn j * Real.log (T.pl.N j) ≤ 1e-13 ∧
      Real.log (T.pl.N j) ≤ T.gaugeL Cn j ∧ 1 ≤ Real.log (T.pl.N j) ∧ 0 < T.pl.N j ∧
      1e13 * T.gaugeL Cn j ^ 4 ≤ T.pl.N j ^ ((T.pl.P j).β / 4)) :
    T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * T.gaugeL Cn j ≤ 1e-13 :=
  (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg h.2.2.2.1.le _)
    (by linarith [h.2.1, h.2.2.1])) h.2.2.1).trans h.1

/-- Above a threshold `NStar ≥ e^4` that forces the drift condition `AbsDrift 1e13 4`, layer `j`
has `1 ≤ log N_j ≤ gaugeL Cn j`, `1e13 gaugeL^4 ≤ N_j^(β/4)` and
`N_j^(-2+2β) gaugeL log N_j ≤ 1e-13`. -/
private theorem gauge_bounds_of_threshold {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Cn NStar : ℝ → ℝ) (hCn1 : ∀ β, 1 ≤ Cn β) (he4 : ∀ β, Real.exp 4 ≤ NStar β)
    (hdr : ∀ β, 0 < β → ∀ N, NStar β ≤ N → Tower.AbsDrift 1e13 4 β (Cn β) N)
    (T : Tower.TowerData g κc Pr) (j : ℕ) (hj : 1 ≤ j) (hN : NStar (T.pl.P j).β ≤ T.pl.N j) :
    T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * T.gaugeL Cn j * Real.log (T.pl.N j) ≤ 1e-13 ∧
      Real.log (T.pl.N j) ≤ T.gaugeL Cn j ∧ 1 ≤ Real.log (T.pl.N j) ∧ 0 < T.pl.N j ∧
      1e13 * T.gaugeL Cn j ^ 4 ≤ T.pl.N j ^ ((T.pl.P j).β / 4) := by
  have he : Real.exp 4 ≤ T.pl.N j := (he4 _).trans hN
  have hNpos : 0 < T.pl.N j := (Real.exp_pos 4).trans_le he
  have hlog : 4 ≤ Real.log (T.pl.N j) := (Real.le_log_iff_exp_le hNpos).2 he
  have hG : T.gaugeL Cn j = Real.log (T.pl.N j) ^ Cn (T.pl.P j).β :=
    Tower.pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T Cn j (by omega)
  have hlogG : Real.log (T.pl.N j) ≤ T.gaugeL Cn j :=
    hG ▸ Real.self_le_rpow_of_one_le (by linarith) (hCn1 _)
  have hdrift : 1e13 * T.gaugeL Cn j ^ 4 ≤ T.pl.N j ^ ((T.pl.P j).β / 4) := by
    have h := hdr _ (T.pl.P j).β_pos _ hN
    rwa [Tower.AbsDrift, Tower.gaugeP, ← hG, Real.rpow_ofNat] at h
  refine ⟨?_, hlogG, by linarith, hNpos, hdrift⟩
  have hG1 : 1 ≤ T.gaugeL Cn j := by linarith
  calc T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * T.gaugeL Cn j * Real.log (T.pl.N j)
      ≤ T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * (1e-13 * T.pl.N j ^ ((T.pl.P j).β / 4)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
        calc T.gaugeL Cn j * Real.log (T.pl.N j) ≤ T.gaugeL Cn j ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_left hlogG (by linarith)
          _ ≤ T.gaugeL Cn j ^ 4 := pow_le_pow_right₀ hG1 (by norm_num)
          _ ≤ _ := by linarith
    _ = 1e-13 * T.pl.N j ^ (-2 + 2 * (T.pl.P j).β + (T.pl.P j).β / 4) := by
        rw [mul_left_comm, ← Real.rpow_add hNpos]
    _ ≤ 1e-13 := mul_le_of_le_one_right (by norm_num)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.add_one_le_exp (4 : ℝ)])
          (by linarith [(T.pl.P j).β_le]))

/-- Above `e^2`, a gauge exponent larger by at least one gives at least twice the gauge. -/
private theorem gaugeL_le_half_of_gap {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) {j : ℕ} (hj : 1 ≤ j) {C D : ℝ → ℝ}
    (hN : Real.exp 2 ≤ T.pl.N j) (hC : 0 ≤ C (T.pl.P j).β)
    (hCD : C (T.pl.P j).β + 1 ≤ D (T.pl.P j).β) : T.gaugeL C j ≤ T.gaugeL D j / 2 := by
  have h := gauge_half_of_gap _ _ _ (N_eq_of_one_le T.pl hj ▸ hN) hC (le_sub_iff_add_le'.2 hCD)
  rwa [add_sub_cancel] at h

/-- A coefficient `c ≥ 0` with `(c + 1) (log N)^c ≤ N^(1/4)` gives
`0 ≤ c (log N)^c thetaPark ≤ N^(-1/2)` for a layer with `N ≥ 1`. -/
private theorem csz_mul_thetaPark_le (P : Layer.LayerParams) {c : ℝ} (hc : 0 ≤ c) (hN : 1 ≤ P.N)
    (h : (c + 1) * Real.log P.N ^ c ≤ P.N ^ (1 / 4 : ℝ)) :
    0 ≤ c * Real.log P.N ^ c * P.thetaPark ∧
      c * Real.log P.N ^ c * P.thetaPark ≤ P.N ^ (-(1 / 2 : ℝ)) := by
  have hL : 0 ≤ Real.log P.N ^ c := Real.rpow_nonneg (Real.log_nonneg hN) _
  have hθ : 0 ≤ P.thetaPark := Real.rpow_nonneg (by linarith) _
  refine ⟨mul_nonneg (mul_nonneg hc hL) hθ, ?_⟩
  calc c * Real.log P.N ^ c * P.thetaPark ≤ P.N ^ (1 / 4 : ℝ) * P.N ^ (-1 + P.β) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by linarith) hL).trans h) hθ
    _ = P.N ^ (1 / 4 + (-1 + P.β)) := (Real.rpow_add (by linarith) _ _).symm
    _ ≤ P.N ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith [P.β_le])

/-- With `N_i ≥ e^17` and the gauge ladder `2 log N_i ≤ log N_(i+1)`, the layer frequencies are at
least `4` and `N_i^2 ≤ N_(i+1)`. -/
private theorem four_le_N_and_sq_le {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr) (h17 : ∀ i, 1 ≤ i → Real.exp 17 ≤ T.N i)
    (hlad : ∀ i, 1 ≤ i → 2 * Real.log (T.N i) ≤ Real.log (T.N (i + 1))) :
    (∀ i, 1 ≤ i → 4 ≤ (T.P i).N) ∧ ∀ i, 1 ≤ i → (T.P i).N ^ 2 ≤ (T.P (i + 1)).N := by
  have hpos : ∀ i, 1 ≤ i → 0 < T.N i := fun i hi ↦ (Real.exp_pos 17).trans_le (h17 i hi)
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [← N_eq_of_one_le T hi]; linarith [h17 i hi, Real.add_one_le_exp (17 : ℝ)]
  · rw [← N_eq_of_one_le T hi, ← N_eq_of_one_le T (by omega : 1 ≤ i + 1),
      ← Real.log_le_log_iff (pow_pos (hpos i hi) 2) (hpos _ (by omega)), Real.log_pow]
    push_cast
    exact hlad i hi

/-- For a layer with `1 ≤ log N_m ≤ gaugeL Cn m` and the tilt floor
`N_m^(-β/2) ≤ psi0 (m + 1) gaugeJ Cn m`, the displacement scale `Snd` is below `SndGrow`. -/
private theorem snd_le_sndGrow {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (hl1 : 1 ≤ Real.log (T.pl.N m))
    (hlG : Real.log (T.pl.N m) ≤ T.gaugeL Cn m)
    (hfl : T.pl.N m ^ (-(T.pl.P m).β / 2) ≤ T.pl.psi0 (m + 1) * T.pl.gaugeJ Cn m) :
    Snd Cn T n m ≤ SndGrow Cn T n m := by
  have hJ : T.pl.gaugeJ Cn m = T.gaugeL Cn m := by
    rw [BoussinesqBlowup.Tower.TowerData.gaugeJ, N_eq_of_one_le T.pl hm]; rfl
  rw [hJ] at hfl
  have hNp := BoussinesqBlowup.TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hNp' := BoussinesqBlowup.TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (m - 1)
  have hN1 : 1 ≤ T.pl.N m := by
    linarith [Real.add_one_le_exp (Real.log (T.pl.N m)), Real.exp_log hNp]
  have hG0 : 0 ≤ T.gaugeL Cn m := by linarith
  have hβ := (T.pl.P m).β_pos
  have hlog0 : 0 ≤ Real.log (T.pl.N m) := by linarith
  have hE0 : 0 ≤ envU Cn T n m := by unfold envU Layer.Kreg; positivity
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hψG : 1 ≤ T.pl.psi0 (m + 1) * T.pl.N m ^ (T.pl.P m).β * T.gaugeL Cn m := by
    have e : T.pl.N m ^ (-(T.pl.P m).β / 2) * T.pl.N m ^ (T.pl.P m).β =
        T.pl.N m ^ ((T.pl.P m).β / 2) := by
      rw [← Real.rpow_add hNp]; ring_nf
    linarith [Real.one_le_rpow hN1 (by positivity : 0 ≤ (T.pl.P m).β / 2),
      mul_le_mul_of_nonneg_right hfl (Real.rpow_nonneg hNp.le (T.pl.P m).β)]
  have hZ : T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) =
      T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.pl.N m ^ (T.pl.P m).β := by
    rw [← Real.rpow_add hNp]; ring_nf
  have hX : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  unfold Snd SndGrow Rnd
  calc _ ≤ envU Cn T n m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cn m ^ 2 +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cn m *
          (T.pl.psi0 (m + 1) * T.pl.N m ^ (T.pl.P m).β * T.gaugeL Cn m) := by
        gcongr ?_ + ?_
        · gcongr
          exact le_self_pow₀ (hl1.trans hlG) two_ne_zero
        · exact le_mul_of_one_le_right (by positivity) hψG
    _ = _ := by rw [hZ]; ring

/-- The steering part of the stage length: `3.75 / (θ (e^(-1e-6) A)^(1/6)) ≤ 3.8 θ⁻¹ A^(-1/6)`. -/
private theorem steer_div_rpow_le {θ A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    3.75 / (θ * (Real.exp (-(1e-6 : ℝ)) * A) ^ (1 / 6 : ℝ)) ≤ 3.8 * θ⁻¹ * A ^ (-(1 / 6 : ℝ)) := by
  have hc : 0.999 ≤ Real.exp (-(1e-6 : ℝ)) ^ (1 / 6 : ℝ) := by
    rw [← Real.exp_mul]
    have := Real.add_one_le_exp (-(1e-6 : ℝ) * (1 / 6))
    norm_num at this ⊢
    linarith
  have ha : 0 < A ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hA _
  rw [Real.mul_rpow (Real.exp_pos _).le hA.le, Real.rpow_neg hA.le, div_le_iff₀ (by positivity)]
  calc (3.75 : ℝ) ≤ 3.8 * Real.exp (-(1e-6 : ℝ)) ^ (1 / 6 : ℝ) := by linarith
    _ = 3.8 * θ⁻¹ * (A ^ (1 / 6 : ℝ))⁻¹ *
        (θ * (Real.exp (-(1e-6 : ℝ)) ^ (1 / 6 : ℝ) * A ^ (1 / 6 : ℝ))) := by
      field_simp

/-- Three gauge rows at layers `1`, `m` and `m'` plus the corrector sum up to `k` stay below `5e-7`
once every layer up to `k + 1` is above `NStar`. -/
private theorem gaugeRows_div_add_cszSum_div_le {g : RingGeom} (K : (R2 → ℝ) → R2 → R2)
    (hKg : Ring3D.KaxiFacts g.r₀ K) (Pr : Layer.Profiles)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : Tower.RingBaseParams g)
    (Cr Cn NStar : ℝ → ℝ)
    (hsmallCn : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j * Real.log (T'.pl.N j) ≤ 1e-13 ∧
      Real.log (T'.pl.N j) ≤ T'.gaugeL Cn j ∧ 1 ≤ Real.log (T'.pl.N j) ∧ 0 < T'.pl.N j ∧
      1e13 * T'.gaugeL Cn j ^ 4 ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4))
    (hN_e4 : ∀ β : ℝ, Real.exp 4 ≤ NStar β)
    (hcsz : ∀ β N : ℝ, NStar β ≤ N → (|Tower.CszRingOf g K hKg Pr β (Cr β) χ₀ hχ 0| + 1) *
      Real.log N ^ |Tower.CszRingOf g K hKg Pr β (Cr β) χ₀ hχ 0| ≤ N ^ (1 / 4 : ℝ))
    (habs14 : ∀ β N : ℝ, 0 < β → NStar β ≤ N → 32 * Real.log (1 / β) + 80 ≤ β * Real.log N) :
    ∀ (T' : Tower.TowerData g b.kapC Pr) (k m m' : ℕ), 1 ≤ k → 1 ≤ m → m ≤ k + 1 →
    1 ≤ m' → m' ≤ k + 1 →
      (∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j) →
      (∀ j, 1 ≤ j → j ≤ k → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1)) →
      g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → T'.pl.base.A0 ≤ Real.log (T'.pl.N 1) → 1 ≤ b.Gbar0 →
      12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 + T'.pl.N m ^ (-2 + 2 * T'.betaL m) *
        T'.gaugeL Cn m +
      T'.pl.N m' ^ (-2 + 2 * T'.betaL m') * T'.gaugeL Cn m') / g.r₀ +
      (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m +
      T'.pl.N m' ^ (-2 + 2 * T'.betaL m') * T'.gaugeL Cn m') +
      ∑ i ∈ Finset.Icc 1 k, |Tower.CszRingOf g K hKg Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
      Real.log (T'.pl.P i).N ^ |Tower.CszRingOf g K hKg Pr (T'.pl.P i).β
        (Cr (T'.pl.P i).β) χ₀ hχ 0| *
        (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7 := by
  intro T' k m m' hk hm hmk hm' hm'k hNall hlad hr0 hA0 hGb
  simp only [Tower.TowerData.betaL]
  have h4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ T'.pl.N j := fun j hj hjk ↦ by
    linarith [(hN_e4 _).trans (hNall j hj hjk), Real.add_one_le_exp (4 : ℝ)]
  have hmono : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.pl.N 1 ≤ T'.pl.N j := by
    intro j hj hjk
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (ih (by omega)).trans ((le_self_pow₀ (by linarith [h4 j hj (by omega)])
        two_ne_zero).trans (hlad j hj (by omega)))
  have hrow : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ x ≤ Real.log (T'.pl.N 1),
      T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j * x ≤ 1e-13 := by
    intro j hj hjk x hx
    obtain ⟨h1, hlP, hl1, hNp, -⟩ := hsmallCn T' j hj (hNall j hj hjk)
    have hG0 : 0 ≤ T'.gaugeL Cn j := by linarith
    refine le_trans ?_ h1
    gcongr
    exact hx.trans (Real.log_le_log (by linarith [h4 1 le_rfl (by omega)]) (hmono j hj hjk))
  have hlog40 : 40 ≤ Real.log (T'.pl.N 1) := by
    have hl1 := (hsmallCn T' 1 le_rfl (hNall 1 le_rfl (by omega))).2.2.1
    have hl : 0 ≤ Real.log (1 / (T'.pl.P 1).β) :=
      Real.log_nonneg (by rw [le_div_iff₀ (T'.pl.P 1).β_pos]; linarith [(T'.pl.P 1).β_le])
    linarith [habs14 _ _ (T'.pl.P 1).β_pos (hNall 1 le_rfl (by omega)),
      mul_le_mul_of_nonneg_right (T'.pl.P 1).β_le (by linarith : (0 : ℝ) ≤ Real.log (T'.pl.N 1))]
  have hsmallN1 : T'.pl.N 1 ^ (-(1 / 2 : ℝ)) ≤ 5e-8 := calc
    _ ≤ Real.exp 40 ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _)
      ((Real.le_log_iff_exp_le (by linarith [h4 1 le_rfl (by omega)])).1 hlog40) (by norm_num)
    _ = Real.exp (-20) := by rw [← Real.exp_mul]; norm_num
    _ ≤ 5e-8 := by cega
  refine rows_div_add_sum_div_le T'.pl.N _ k hk _ _ _ _ _ _ h4 hlad (fun i hi ↦ ?_) hsmallN1
    (hrow 1 le_rfl (by omega) _ hr0) (hrow m hm hmk _ hr0) (hrow m' hm' hm'k _ hr0)
    (by linarith [hrow 1 le_rfl (by omega) _ hA0, hrow m hm hmk _ hA0, hrow m' hm' hm'k _ hA0]) hGb
  rw [Finset.mem_Icc] at hi
  have hNi := N_eq_of_one_le T'.pl hi.1
  have hc := hcsz _ _ (hNall i hi.1 (by omega))
  rw [hNi] at hc ⊢
  exact csz_mul_thetaPark_le _ (abs_nonneg _) (by linarith [h4 i hi.1 (by omega)]) hc

/-- A stage end `t₁` within the stage length budget after `t_k` satisfies `t₁ - t_k ≤ ς_k`. -/
private theorem sub_le_varsigma_of_le_budget {T : Tower.TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    {t₁ : ℝ} (hκ : 0 < κc) (hSR : T.StateRed Cn k)
    (hlen : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) + 3.75 / (T.pl.steerSched (k + 1) *
      (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) :
    t₁ - T.pl.t k ≤ T.pl.varsigma k := by
  have hF : 0 < T.pl.frakA k := mul_pos hκ (hSR.Aflat_pos k le_rfl)
  have hσ : 1.09 / T.pl.sigmaFlat (k - 1) = 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
    unfold Tower.TowerData.sigmaFlat Tower.TowerData.frakA
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (mul_nonneg hκ.le (hSR.Aflat_pos (k - 1) (by omega)).le),
      div_eq_mul_inv]
  have e : κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k = Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k := by
    unfold Tower.TowerData.frakA; ring
  rw [e, hσ] at hlen
  unfold Tower.TowerData.varsigma
  linarith [steer_div_rpow_le (Tower.sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl)
    hF]

/-- On a run agreeing with `T` up to `k`, centre speed bounds on `[0, t_k]` and `[t_k, s]` glue. -/
private theorem norm_xcDot_le_of_agreesUpTo {T T' : Tower.TowerData g κc Pr} {Cn En : ℝ → ℝ}
    {k : ℕ} {s : ℝ} (hag : T.AgreesUpTo T' k) (hP : T'.pl.P 1 = T.pl.P 1)
    (hN : T'.pl.N 1 = T.pl.N 1) (hl1 : 1 ≤ Real.log (T.pl.P 1).N)
    (hEC : Tower.speedLetter En (T.pl.P 1).β ≤ Cn (T.pl.P 1).β)
    (hsp : ∀ u ∈ Icc 0 (T.pl.t k), ‖T.xcDot u‖ ≤
      16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (Tower.speedLetter En) 1 ^ 2)
    (hcar : ∀ u ∈ Icc (T.pl.t k) s,
      ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2) :
    ∀ u ∈ Icc 0 s, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 := by
  intro u hu
  rcases le_or_gt u (T.pl.t k) with hle | hlt
  swap; · exact hcar u ⟨hlt.le, hu.2⟩
  have hxd : T'.xcDot u = T.xcDot u := by
    rcases hle.eq_or_lt with h | h
    · rw [h]; exact hag.site_deriv
    · unfold Tower.TowerData.xcDot nodeVel
      exact Filter.EventuallyEq.derivWithin_eq ((Filter.eventually_of_mem (Iio_mem_nhds h)
        fun v hv ↦ hag.site v hv.le).filter_mono nhdsWithin_le_nhds) (hag.site u hle)
  have hNp := BoussinesqBlowup.TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1
  have hS0 : 0 ≤ T.gaugeL (Tower.speedLetter En) 1 := Real.rpow_nonneg (by linarith) _
  have hSC : T.gaugeL (Tower.speedLetter En) 1 ≤ T.gaugeL Cn 1 :=
    Real.rpow_le_rpow_of_exponent_le hl1 hEC
  calc ‖T'.xcDot u‖ = ‖T.xcDot u‖ := by rw [hxd]
    _ ≤ 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (Tower.speedLetter En) 1 ^ 2 :=
      hsp u ⟨hu.1, hle⟩
    _ ≤ 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1 ^ 2 := by gcongr
    _ = _ := by simp only [Tower.TowerData.betaL, Tower.TowerData.gaugeL, hP, hN]

/-- The landing windows step of `ringDesignExists`: a partial run of the next stage inside its time
budget evaluates the ring windows at each time of the stage. -/
private theorem windowsEvalRing_of_partialRun {g : RingGeom} (K : (R2 → ℝ) → R2 → R2)
    (hKg : Ring3D.KaxiFacts g.r₀ K) (Pr : Layer.Profiles)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : Tower.RingBaseParams g)
    (Cr Cd Cn Cε En EnFloor NEn NCd NStar Nrow : ℝ → ℝ) (Kc : Tower.ThrConsts) {CM : ℕ → ℝ}
    (hκpos : 0 < b.kapC) (hEn0 : ∀ β, 0 ≤ En β) (hCn4En : ∀ β, 4 * En β + 45 ≤ Cn β)
    (hCr1 : ∀ β : ℝ, 1 ≤ Cr β) (hR0 : g.R₀ = 1)
    (hNR : Tower.NodeRowsBound g b.kapC Pr K hKg χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hthr : Tower.RingThresholdHyps b.kapC Pr K hKg χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
    (hHALF : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hsmallCn : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j * Real.log (T'.pl.N j) ≤ 1e-13 ∧
      Real.log (T'.pl.N j) ≤ T'.gaugeL Cn j ∧ 1 ≤ Real.log (T'.pl.N j) ∧ 0 < T'.pl.N j ∧
      1e13 * T'.gaugeL Cn j ^ 4 ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4))
    (hthrEn : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j → 4 ≤ Real.log (T'.pl.N j)) : open EulerBlowup.Ring.Tower in
      ∀ (T : TowerData g b.kapC Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g b.kapC Pr)
      (t₁ : ℝ), HStageHyps (PDEIface.ofPDE g b.kapC Pr K hKg χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
        (thr4RingOf g K hKg Pr Cr χ₀ hχ) Kc b T k βnext →
      T.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hKg χ₀ hχ η b) K T' k c βnext Λnext aPrevNext
        t₁ → T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (b.kapC * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrevNext = T'.pl.frakAman k) →
      (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g b.kapC Pr K hKg χ₀ hχ η b) Cr Cε En T
        T' k s' ∧ StageCarried Cn T T' k s') →
      TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s := by
  intro T k βnext Λnext aPrevNext c T' t₁ hD hrun hB hregT hlam hlenS s hs haman hrec hcls
  have hk := hD.hk
  have hSR := hD.state.1
  obtain ⟨hsc, -⟩ := Tower.state_transport_aux_dict T.pl T'.pl k hrun.1.pl hk hSR.t_zero hSR.t_mono
  have ht0 : 0 ≤ T.pl.t k :=
    hSR.t_zero.symm.trans_le (hSR.t_mono.monotoneOn (Nat.zero_le k) (le_refl k) (Nat.zero_le k))
  have hrunS : T.IsPartialRun (Tower.PDEIface.ofPDE g b.kapC Pr K hKg χ₀ hχ η b) K T' k c βnext
      Λnext aPrevNext s :=
    Tower.isPartialRun_restrict_Icc K hKg χ₀ hχ η T T' b k c t₁ hrun hSR.t_mono.monotoneOn
      hSR.t_zero s hs
  have hreg : T'.RunRegular k s := hregT.mono hs.2
  have hthrNext : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    obtain ⟨hag, hβpin, -⟩ := hrun
    intro j hj hjk
    rw [N_eq_of_one_le T'.pl hj]
    rcases hjk.lt_or_eq with hjk' | rfl
    · rw [(hag.pl.params j (by omega)).1, ← N_eq_of_one_le T.pl hj]
      exact hD.thr j hj (by omega)
    · rw [hβpin]; exact hlam.1
  have hcoreNew : ∀ u ∈ Icc (T.pl.t k) s, ‖T'.nodeRel (k + 1) u‖ ≤ g.R₀ / 10 := fun u hu ↦
    ((hrec s ⟨hs.1, le_rfl⟩).2.2.2.1 u ⟨(hrun.1.pl.times k le_rfl).1.trans_le hu.1, hu.2⟩).trans <|
      (row_le_of_gauge_bounds (hsmallCn T' (k + 1) (by omega) (hthrNext _ (by omega) le_rfl))).trans
        (by rw [hR0]; norm_num)
  have hera : t₁ - T.pl.t k ≤ T.pl.varsigma k := sub_le_varsigma_of_le_budget hκpos hSR hlenS
  have hlogN4k : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) :=
    fun j hj hjk ↦ hlogN4 T' j hj (hthrNext j hj hjk)
  have hlinH2R := Tower.hCH_of_chain_at_aux_linH2R (hD := hD) (habsLinR := hthr.habsLinR)
    (habsLin1R := hthr.habsLin1R) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB)
    (hlenS := hlenS) (hlamR := hlam) (hlogN4' := hlogN4k) (hera := hera) (ts := s)
    (hts := hs)
  have hmuDiffR : (1 ≤ k → (∫ u in T'.pl.tIn 1..s, |(T'.nbg 1 s).mu u|) ≤ 2 * DmuR Cn T' 1 s) ∧
      ∀ m, 2 ≤ m → m ≤ k → (∫ u in T'.pl.tIn m..s, |(T'.nbg m s).mu u - (T'.nbg (m - 1) s).mu u|) ≤
        2 * DmuR Cn T' m s := by
    have hψdot : ∀ v ∈ Icc 0 s, |deriv T'.pl.ψ v| ≤ 1 :=
      Tower.psiDot_le_one_of_carried (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (w := s) (hw := hs) (hrate := fun s' hs' ↦ (hrec s' ⟨hs'.1, hs'.2.le⟩).2.1.2.1)
    have hC2 := Tower.olderBackground_C2_along_run (hD := hD) (hNR := hNR) (c := c) (T' := T')
      (t₁ := s) (hrun := hrunS) (hB' := hB) (hreg := hreg) (hcar := fun s' hs' ↦ (hrec s' hs').2)
      (hpre := fun s' hs' ↦ ⟨(hrec s' hs').1.2.2.1, (hrec s' hs').1.2.2.2.1⟩)
      (hLnEn := fun hlt j hj hjk ↦ ((hrec s ⟨hs.1, le_rfl⟩).1.2.2.2.2.2.1 hlt).1 j hj hjk)
      (hgrow := fun hlt ↦ (hrec s ⟨hs.1, le_rfl⟩).1.2.2.2.2.2.2.1 hlt) (hψdot := hψdot)
      (hhalf := fun j hj hjk ↦ hHALF T' j hj (hthrNext j hj hjk)) (henf := hthr.henf)
      (hthrEn := fun T'' j hj _ hN ↦ hthrEn T'' j hj hN) (hlam := hlam) (hCrCn := hthr.hCrCn)
    have hgap : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m ≤
        T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := fun m hm hmk ↦ by
      have hNp := BoussinesqBlowup.TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m
      calc _ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.pl.N m ^ ((T'.pl.P m).β / 4) := by
            gcongr; exact hthr.hslackCn T' m hm (hthrNext m hm (by omega))
        _ = _ := by rw [← Real.rpow_add hNp]; ring_nf
    have hP1 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL Cn m := by
      intro m hm hmk
      have hl1 := (hsmallCn T' m hm (hthrNext m hm (by omega))).2.2.1
      rw [N_eq_of_one_le T'.pl hm] at hl1
      exact ⟨Real.one_le_rpow hl1 (by linarith [hCr1 (T'.pl.P m).β]),
        Real.rpow_le_rpow_of_exponent_le hl1 (hthr.hCrCn _)⟩
    have hage : ∀ m, 2 ≤ m → m ≤ k → s - T'.pl.tIn m ≤ 2.4 / T'.pl.sigmaFlat (m - 2) := by
      intro m hm hmk
      rw [(hsc (m - 2) (by omega)).2.2.2.2.2.2.2.1]
      exact (Tower.sigma_life_le (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hlenS := hlenS)) m hm (by omega) s hs
    have hera1 : s ≤ 2 * Real.log (T'.pl.N 1) := by
      have htk : T.pl.t k ≤ Real.log (T.pl.N 1) + 2 := Tower.chainAt_binders_of_hyps_aux_tk T
        (Tower.PDEIface.ofPDE g b.kapC Pr K hKg χ₀ hχ η b) Cn b k hD.state hD.base hκpos hD.free
      have hlen2 := Tower.hfam_of_Lr_aux_len2 K hKg χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
        βnext hD t₁ hlenS
      have hlogN1 := hlogN4k 1 le_rfl (by omega)
      rw [(hsc 1 hk).2.2.2.1] at hlogN1 ⊢
      linarith [hs.2]
    obtain ⟨hge2, h1⟩ := Tower.mu_diff_along (hD := hD) (c := c) (T' := T') (t₁ := s)
      (hrun := hrunS) (hB' := hB) (hreg := hreg) (hrec := hrec)
      (hC2 := fun m hm hmk u hu x hx ↦ hC2 m hm (by omega) (fun h ↦ absurd h (by omega)) u hu x hx)
      (hψdot := hψdot) (hthrvlR := hthr.hthrvlR) (hvlCR := hthr.hvlCR) (hgap := hgap) (hP1 := hP1)
      (hage := hage) (hera1 := hera1) (hcore0 := by
        rw [hR0]
        exact (row_le_of_gauge_bounds (hsmallCn T' 1 le_rfl (hthrNext 1 le_rfl (by omega)))).trans
          (by norm_num))
    exact ⟨fun hk1 ↦ by rw [Tower.DmuR, ite_eq_left le_rfl]; exact h1 hk1 s ⟨hs.1, le_rfl⟩,
      fun m hm hmk ↦ by
        rw [Tower.DmuR, ite_eq_right (by omega)]; exact hge2 m hm hmk s ⟨hs.1, le_rfl⟩⟩
  have hoffH2 := Tower.hCH_of_chain_at_aux_offH2 (hD := hD) (habsH2R := hthr.habsH2R) (c := c)
    (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB) (hlamR := hlam)
    (hlogN4' := hlogN4k) (hera := hera) (ts := s) (hts := hs)
  have hoffAng := Tower.hCH_of_chain_at_aux_offAng (hD := hD) (habsAngR := hthr.habsAngR)
    (habsAng0R := hthr.habsAng0R) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
    (hlenS := hlenS) (hlamR := hlam) (ts := s) (hts := hs)
  obtain ⟨hhess, hhessPar⟩ := Tower.hCH_of_chain_at_aux_hessAt (hD := hD) (hNR := hNR)
    (hCrCn := hthr.hCrCn) (hCn3 := hthr.hCn3) (hslackCn := hthr.hslackCn) (c := c) (T' := T')
    (t₁ := t₁) (hrun := hrun) (hB' := hB) (hreg := hregT) (hlamR := hlam) (hlogN4' := hlogN4k)
    (w := s) (hw := hs) (hrec := hrec)
  have hspeed : ∀ u ∈ Icc 0 s, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
      T'.gaugeL Cn 1 ^ 2 :=
    norm_xcDot_le_of_agreesUpTo hrun.1 (hsc 1 hk).2.2.1 (hsc 1 hk).2.2.2.1
      (N_eq_of_one_le T.pl le_rfl ▸ (hsmallCn T 1 le_rfl (hD.thr 1 le_rfl hk)).2.2.1)
      (by unfold Tower.speedLetter; linarith [hCn4En (T.pl.P 1).β, hEn0 (T.pl.P 1).β])
      hD.siteSpeed fun u hu ↦ (hrec s ⟨hs.1, le_rfl⟩).2.2.2.2.2.2.2.2.1 u
        ⟨(hrun.1.pl.times k le_rfl).1.trans_le hu.1, hu.2⟩
  obtain ⟨C, εring, hRI⟩ :=
    Tower.rInputsRing_at_ofPDE K hKg χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k
    βnext Λnext aPrevNext c s hD hrunS hB hreg haman
    hrec hcls hcoreNew hlinH2R hmuDiffR hoffH2 hoffAng hhess hhessPar hspeed
  exact (Tower.theoremR_ring _ K T T' b Kc k c βnext Λnext aPrevNext s Cn Cε C εring hRI.1).2.1

/-- If `e^c ≤ N_j`, `1 ≤ log N_j` and `1 ≤ C β_j`, then `c ≤ gaugeL C j`. -/
private theorem le_gaugeL_of_exp_le (T : Tower.TowerData g κc Pr) {j : ℕ} (hj : 1 ≤ j)
    {C : ℝ → ℝ} {c : ℝ} (h : Real.exp c ≤ T.pl.N j) (hl1 : 1 ≤ Real.log (T.pl.N j))
    (hC : 1 ≤ C (T.pl.P j).β) : c ≤ T.gaugeL C j := by
  rw [N_eq_of_one_le T.pl hj] at h hl1
  exact ((Real.le_log_iff_exp_le ((Real.exp_pos c).trans_le h)).2 h).trans
    (Real.self_le_rpow_of_one_le hl1 hC)

/-- On a specified tower, each background velocity is `C²`-bounded near its node after birth. -/
private theorem vlt_C2_le_of_towerSpec {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ} {NStar Cr Cn : ℝ → ℝ}
    {T : Tower.TowerData g κc Pr}
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cn b T)
    (he2 : ∀ m, 1 ≤ m → Real.exp 2 ≤ T.pl.N m)
    (hrow : ∀ m, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cn m ≤ 1e-13) :
    ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧
        ‖fderiv ℝ (T.Vlt m t) x‖ ≤ 4 * T.gaugeL Cn m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          8 * T.gaugeL Cn m ^ 3 := by
  intro m hm t ht htIn
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show t < ⨆ k, T.pl.t k from ht.2)
  have hSt := hT.state (max n m) (hm.trans (le_max_right _ _))
  have htK : t ≤ T.pl.t (max n m) :=
    hn.le.trans (hSt.1.t_mono.monotoneOn (le_max_left n m) (le_refl (max n m)) (le_max_left n m))
  exact pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2 Cn T m (T.pl.t (max n m))
    (hSt.2.recipes m hm (le_max_right _ _)).1 (he2 m hm)
    (fun u hu ↦ ((hSt.2.Lnode m hm (le_max_right _ _)).dist u hu).trans <|
      (hrow m hm).trans (by norm_num)) t ⟨htIn, htK⟩

/-- Above the thresholds, the three `μ` rows of layer `j` are at most `1e-9`. -/
private theorem muRows_le_of_gauge_bounds {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {Cr Cn : ℝ → ℝ} (T' : Tower.TowerData g κc Pr) {j : ℕ}
    (hj : 1 ≤ j) (h : T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j * Real.log (T'.pl.N j) ≤
      1e-13 ∧ Real.log (T'.pl.N j) ≤ T'.gaugeL Cn j ∧ 1 ≤ Real.log (T'.pl.N j) ∧ 0 < T'.pl.N j ∧
      1e13 * T'.gaugeL Cn j ^ 4 ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4))
    (h17 : Real.exp 17 ≤ T'.pl.N j) (hsh : NthrShRing g K hK Pr Cr χ₀ hχ (T'.pl.P j).β ≤ T'.pl.N j)
    (hCr0 : 0 ≤ Cr (T'.pl.P j).β) (hCrCn : Cr (T'.pl.P j).β ≤ Cn (T'.pl.P j).β) :
    Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
        (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
            (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
      Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
        (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
      Real.log (T'.pl.N j) ^ 2 * (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤
        1e-9 := by
  obtain ⟨hsm, hlP, hl1, hNp, hG4⟩ := h
  have hβ := (T'.pl.P j).β_pos
  rw [show T'.betaL j = (T'.pl.P j).β from rfl, ← N_eq_of_one_le T'.pl hj]
  have hl1' : 1 ≤ Real.log (T'.pl.P j).N := N_eq_of_one_le T'.pl hj ▸ hl1
  exact ringDesignExists_muThrP_aux (T'.pl.N j) (T'.pl.P j).β (T'.gaugeL Cn j) (T'.gaugeL Cr j) _
    (by linarith [Real.add_one_le_exp (17 : ℝ)]) hβ.le (T'.pl.P j).β_le hl1 hlP hsm hG4
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hl1' hCrCn)
    ((le_or_gt _ 0).imp_right fun hY ↦ (le_mul_of_one_le_right hY.le
      (one_le_pow₀ (Real.one_le_rpow hl1 hCr0))).trans
        (SolutionConstruction.nthrShRing_spec g K hK Pr Cr χ₀ hχ _ hβ _ hsh))

/-- Above the thresholds, the gauge rows of layers `k`, `k + 1` sum to at most `1e-12 ψ₀(k+1)`. -/
private theorem gaugeRows_add_le_psi0 {Cn : ℝ → ℝ} (T' : Tower.TowerData g κc Pr) {k : ℕ}
    (hk : 1 ≤ k) (hgk : T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k * Real.log (T'.pl.N k)
      ≤ 1e-13 ∧ Real.log (T'.pl.N k) ≤ T'.gaugeL Cn k ∧ 1 ≤ Real.log (T'.pl.N k) ∧ 0 < T'.pl.N k ∧
      1e13 * T'.gaugeL Cn k ^ 4 ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4))
    (hgk1 : T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1) *
      Real.log (T'.pl.N (k + 1)) ≤ 1e-13 ∧ Real.log (T'.pl.N (k + 1)) ≤ T'.gaugeL Cn (k + 1) ∧
      1 ≤ Real.log (T'.pl.N (k + 1)) ∧ 0 < T'.pl.N (k + 1) ∧
      1e13 * T'.gaugeL Cn (k + 1) ^ 4 ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 4))
    (hlad : T'.pl.N k ^ 2 ≤ T'.pl.N (k + 1))
    (hψfl : T'.pl.N k ^ (-((T'.pl.P k).β / 2)) ≤ T'.pl.psi0 (k + 1) * T'.pl.gaugeJ Cn k) :
    T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1) := by
  obtain ⟨-, hlPk, hlk1, hNkpos, hdk⟩ := hgk
  obtain ⟨-, hlP1, hl11, hN1pos, hd1⟩ := hgk1
  have hJ : T'.pl.gaugeJ Cn k = T'.gaugeL Cn k := by
    rw [BoussinesqBlowup.Tower.TowerData.gaugeJ, N_eq_of_one_le T'.pl hk]; rfl
  rw [hJ] at hψfl
  exact (ringDesignExists_thrM_aux _ _ _ _ _ _ _ (316 * T'.pl.psi0 (k + 1))
    ((Real.one_le_exp zero_le_one).trans ((Real.le_log_iff_exp_le hNkpos).1 hlk1))
    ((Real.one_le_exp zero_le_one).trans ((Real.le_log_iff_exp_le hN1pos).1 hl11))
    (hlk1.trans hlPk) (hl11.trans hlP1) (T'.pl.P k).β_pos (T'.pl.P k).β_le
    (T'.pl.P (k + 1)).β_le hdk hd1 hlad hψfl le_rfl).2

/-- Above the thresholds, eligible tower and stage data at stage `k` satisfy `HStageHyps`. -/
private theorem hStageHyps_of_thresholds {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ} {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {Kc : Tower.ThrConsts}
    (hNr : ∀ β, Tower.NStarRing (Tower.thr4RingOf g K hK Pr Cr χ₀ hχ) Cr Kc β ≤ NStar β)
    (hNn : ∀ β, Tower.NStarRing (Tower.thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc β ≤ NStar β)
    (hNa : ∀ β, Tower.NthrAbs β (Cε β) ≤ NStar β) (hNθ : ∀ β, Tower.NthrAbsTheta Cn β ≤ NStar β)
    (hNd : ∀ β, Tower.NStar (Tower.thr4Of Pr Cn 1) Cn β ≤ NStar β)
    (hdr : ∀ β, 0 < β → ∀ N, NStar β ≤ N → Tower.AbsDrift Tower.driftC Tower.driftK β (Cr β) N)
    (hCr8 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCn0 : ∀ β : ℝ, 0 < β → 0 < Cn β) (hCrCn : ∀ β, Cr β ≤ Cn β) (hCnCε : ∀ β, Cn β ≤ Cε β)
    (hcd : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cd β ∧ Cd β ≤ En β)
    (hrows : (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).rows Cr Cε Nrow NStar)
    (hNrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β)
    (hBump : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1) (hW : LandingWindowsW)
    (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀) (hκ : 0 < κc) (hklog : |Real.log κc| ≤ 30) :
    open EulerBlowup.Ring.Tower in
    ∀ (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ), 1 ≤ k → T.BaseOKRing Cn b →
      T.Ineq911At Cn b →
      T.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k → T.UsesKOn K (k - 1) (T.pl.t k) →
      T.SelfRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K k →
      T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) →
      (T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
        Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
        g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)) →
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).childBuilt T Cr m) →
      (βnext = (T.pl.P k).β ∨ βnext = (T.pl.P k).β / 2) → (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ βnext →
      (∀ m, 1 ≤ m → m ≤ k → NStar (T.pl.P m).β ≤ T.pl.N m) →
      SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho k βnext →
      T.pl.Abs10Sched Cε (k + 1) →
      (∀ i, i ≤ k → ∀ s ∈ Icc (T.pl.t i) (T.pl.t k), SiteJetBoundsRing T (T.epsJRing Cε) i s) →
      (0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
        T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2) →
      (∀ m, 1 ≤ m → m ≤ k → ‖T.nodeRel m (T.pl.t m)‖ ≤
        T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m ∧
        |inner ℝ (T.pl.xi m (T.pl.t m)) (T.nodeRel m (T.pl.t m))| ≤
          T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cd m) →
      (∀ m, 1 ≤ m → m ≤ k → T.pl.H2m m (T.pl.t k)) →
      T.LjetsBase Cn 0 (T.pl.t k) →
      (∀ m, 1 ≤ m → m + 1 ≤ k → T.Lnode En m (T.pl.tIn m) (T.pl.t k)) →
      (1 ≤ k → T.LnodeGrow Cd k (T.pl.tIn k) (T.pl.t k)) →
      (∀ m, 1 ≤ m → m ≤ k → T.Ljets En m (T.pl.tIn m) (T.pl.t k)) →
      (∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.N j ^ (-((T.pl.P j).β) / 2) ≤
        T.pl.psi0 (j + 1) * T.pl.gaugeJ Cn j) →
      (∀ u ∈ Icc 0 (T.pl.t k), ‖T.xcDot u‖ ≤
        16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (speedLetter En) 1 ^ 2) →
      (∀ u ∈ Icc 0 (T.pl.t k), |T.basePhaseOff u| ≤
        u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)) →
      (∀ u ∈ Icc 0 (T.pl.t k), T.dTot 0 u ≤
        T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1) →
      (∀ m, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧ (T.pl.P m).gammaStar ≤
        Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)) →
      (∀ m, 1 ≤ m → m ≤ k → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
        T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k)) →
      HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext := by
  intro T k βnext hk base ineq911 state _ self free basesmall built beta betafloor thr esc abs10
    jetsPrefix eps0 datum h2Park ljetsBase0 lnodeStrict lnodeGrowStrict ljetsStrict psi0Floor
    siteSpeed phase excStrict psiGamma h1Cr
  exact
    { kfacts := hK, ndom := fun β _ _ ↦ ⟨hNr β, hNn β⟩, nabs := fun β _ ↦ hNa β, cg := hCr8,
      cn := hCrCn, ceps := hCnCε, rows := hrows, nrow := hNrow, bump := hBump, lw := hW,
      kgeom := hKc, kpos := hκ, klog := hklog, cd := hcd, hk, state, base,
      baseInequalities := ineq911, free,
      basesmall, beta, betafloor, esc, thr, built, self, jetsPrefix, eps0, datum, h2Park,
      ljetsBase0, psi0Floor, ljetsStrict, lnodeStrict, lnodeGrowStrict, siteSpeed, abs10,
      phase, excStrict, psiGamma, h1Cr
      absRing := fun m hm hmk ↦ by
        have hβ := (T.pl.P m).β_pos
        have hN := thr m hm hmk
        exact ⟨(Tower.nstarRing_spec _ Cr Kc _ _ hβ (T.pl.P m).β_le (hCr0 _ hβ)
            ((hNr _).trans hN)).2, (Tower.nstarRing_spec _ Cn Kc _ _ hβ
            (T.pl.P m).β_le (hCn0 _ hβ) ((hNn _).trans hN)).2, hdr _ hβ _ hN⟩
      absTheta := fun m hm hmk ↦ by
        rw [Real.rpow_neg_one]
        exact Tower.nthrAbsTheta_spec Cn _ (T.pl.P m).β_pos _ ((hNθ _).trans (thr m hm hmk))
      psi0Mono := Tower.psi0Mono_of_state T _ Cn k state
      sigmaSmall := Tower.sigmaSmall_of_state T _ Cn k state fun m hm hmk ↦
        (Tower.nstar_spec (Tower.thr4Of Pr Cn 1) Cn _ _ (T.pl.P m).β_pos
          (hCn0 _ (T.pl.P m).β_pos).le ((hNd _).trans (thr m hm hmk))).2.abs14 }

/-- A ring design exists, given the landing windows `LandingWindowsW`. This is the input that
`theorem01prime_of_design'` turns into the Euler blowup statement. -/
theorem ringDesignExists (hW : LandingWindowsW) :
    Ring3D.RingDesignExists := by
  intro r₀ hr₀ K hK
  let g : RingGeom := ⟨r₀, 0, 1, by linarith, one_pos, by linarith, le_rfl⟩
  have hR0 : g.R₀ = 1 := rfl
  have hKg : Ring3D.KaxiFacts g.r₀ K := hK
  obtain ⟨Pr, hBump⟩ := BoussinesqBlowup.Layer.profiles_exist
  obtain ⟨χ₀, hχ⟩ := Layer.correctorBumpN_exists g
  obtain ⟨η, hη⟩ := steerCutoff_exists
  obtain ⟨hηs, hη1, hη0, hηeq⟩ := radialCutoff_of_steerCutoff g η hη
  let b : Tower.RingBaseParams g :=
    { Gbar0 := 1e5 * r₀ ^ 3 / 2, ell0 := g.R₀ / 4, η := fun s ↦ η (max s 0 / g.R₀),
      Gbar0_pos := by positivity, ell0_pos := by change (0 : ℝ) < 1 / 4; norm_num,
      ell0_le := le_rfl, η_smooth := hηs, η_one := hη1, η_zero := hη0 }
  have hκ : b.kapC = 1e5 := by
    change 2 * (1e5 * r₀ ^ 3 / 2) / r₀ ^ 3 = 1e5
    field_simp
  have hκpos : 0 < b.kapC := by rw [hκ]; norm_num
  have hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀) := hηeq
  obtain ⟨C₁, N₀b, A₀b, hbase⟩ := Tower.base_exists_ring g Pr K hKg χ₀ hχ η hη b hηb hκ.le hW
  -- the gauge exponents `Cr ≤ Cv ≤ Cb ≤ Cd ≤ En ≤ Cn ≤ Cε`
  obtain ⟨Cr, hCrE, hCr1, hCrL, N₂, hbg⟩ := Tower.backgroundRowsRing_above g b.kapC hκpos Pr K hKg
    χ₀ hχ η hη b fun β ↦ max C₁ (max (8 / β + 5) (Tower.CgLowerR (fun β ↦ 4 / β + 20) β))
  have hCr9 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 5 ≤ Cr β := fun β _ _ ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hCrE β)
  have hCgR' : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ 4 / β + 20 ∧
      Tower.CgLowerR (fun β ↦ 4 / β + 20) β ≤ Cr β := fun β hβ _ ↦
    ⟨by positivity, ((le_max_right _ _).trans (le_max_right _ _)).trans (hCrE β)⟩
  have hCr8 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β := fun β hβ hβ' ↦ by
    linarith [hCr9 β hβ hβ']
  obtain ⟨Cε₀, _, N₁, hR1⟩ := Tower.R1primeRowRing_above g b.kapC Pr K hKg χ₀ hχ Cr
  set Nrow : ℝ → ℝ := fun β ↦ max (max (N₁ β) (N₂ β)) (Real.exp 1) with hNrow
  have hNrowe : ∀ β, Real.exp 1 ≤ Nrow β := fun β ↦ le_max_right _ _
  obtain ⟨hrows, htaylor⟩ := hbg Nrow fun β ↦ (le_max_right _ _).trans (le_max_left _ _)
  set cV : ℝ := max (max (Tower.CshRingOf g K hKg Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)
      (Tower.NvlCRingOf g K hKg Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)) 0 + 4 with hcV
  have hcV0 : 0 ≤ cV := by positivity
  set Cv : ℝ → ℝ := fun β ↦ Cr β + cV with hCv
  have hCrCv : ∀ β, Cr β ≤ Cv β := fun β ↦ le_add_of_nonneg_right hcV0
  have hCvpos : ∀ β, 0 < Cv β := fun β ↦ by linarith [hCr1 β, hCrCv β]
  set Cb : ℝ → ℝ := fun β ↦
      max (max (Cr β) (Cr β + Tower.CshRingOf g K hKg Pr β (Cr β) χ₀ hχ + 3))
      (4 * Cv β + 3 * |Cv β| + 8) with hCb
  have hCvEb : ∀ β, 4 * Cv β + 3 * |Cv β| + 8 ≤ Cb β := fun β ↦ le_max_right _ _
  have hCvCb : ∀ β, Cv β ≤ Cb β := fun β ↦ by
    linarith [hCvEb β, abs_nonneg (Cv β), hCvpos β]
  have hCrCb : ∀ β, Cr β ≤ Cb β := fun β ↦ (hCrCv β).trans (hCvCb β)
  set Cd : ℝ → ℝ := fun β ↦
      max (max (Tower.row13Floor g b.kapC Pr K hKg χ₀ hχ Cr β)
        (Tower.censusRoom g K hKg Pr χ₀ hχ Cr β))
      (max (Cr β + Cb β + max (Tower.NvlCRingOf g K hKg Pr β (Cr β) χ₀ hχ) 0 + 2)
        (4 * Cb β + 3 * |Cb β| + 8)) with hCd
  have hCd13 : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 →
      Tower.row13Floor g b.kapC Pr K hKg χ₀ hχ Cr β' ≤ Cd β' :=
    fun β' _ _ ↦ (le_max_left _ _).trans (le_max_left _ _)
  have hCdcR : ∀ β' : ℝ, 0 < β' → β' ≤ 1 / 80 → Tower.censusRoom g K hKg Pr χ₀ hχ Cr β' ≤ Cd β' :=
    fun β' _ _ ↦ (le_max_right _ _).trans (le_max_left _ _)
  have hCbE4 : ∀ β, 4 * Cb β + 3 * |Cb β| + 8 ≤ Cd β :=
    fun β ↦ (le_max_right _ _).trans (le_max_right _ _)
  have hCbCd1 : ∀ β, Cb β + 1 ≤ Cd β := fun β ↦ by
    linarith [hCbE4 β, abs_nonneg (Cb β), hCr1 β, hCrCb β]
  have hCv80 : Cv (1 / 80) = Cr (1 / 80) + cV := rfl
  rw [hcV] at hCv80
  have hf1 : ∀ y : R2, ‖y‖ ≤ 1 / 2 → Pr.f y = 1 := fun y hy ↦ Pr.hf.eq_one y hy
  set EnFloor : ℝ → ℝ := Tower.nodeRowsFloor g b.kapC Pr K hKg χ₀ hχ η b Cr Cd
      (Tower.rowShareExp Cr) Nrow hrows
  set En : ℝ → ℝ := fun β ↦ max (max (EnFloor β) (Cd β + 1)) (max C₁ 0) with hEn
  have hEn0 : ∀ β, 0 ≤ En β := fun β ↦ (le_max_right _ _).trans (le_max_right _ _)
  have henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β :=
    fun β _ _ ↦ (le_max_left _ _).trans (le_max_left _ _)
  have hCdEn1 : ∀ β, Cd β + 1 ≤ En β := fun β ↦ (le_max_right _ _).trans (le_max_left _ _)
  have hCdEn : ∀ β, Cd β ≤ En β := fun β ↦ by linarith [hCdEn1 β]
  have hCrCd : ∀ β, Cr β ≤ Cd β := fun β ↦ by linarith [hCrCb β, hCbCd1 β]
  obtain ⟨Cn, hCnE, hCn1, hCnL, N₂', hbg'⟩ :=
    Tower.backgroundRowsRing_above g b.kapC hκpos Pr K hKg χ₀ hχ η hη b (fun β ↦
      max (En β + max (1 / β) 1) (max (3 * Cr β + 4) (4 * En β + 45)))
  obtain ⟨Cε₃, _, N₁', hR1'⟩ := Tower.R1primeRowRing_above g b.kapC Pr K hKg χ₀ hχ Cn
  set Cε : ℝ → ℝ := fun β ↦ max (max (Cε₀ β) (Cε₃ β)) (Cn β + 3) with hCε
  have hEnCn1 : ∀ β, En β + max (1 / β) 1 ≤ Cn β := fun β ↦ (le_max_left _ _).trans (hCnE β)
  have hEnCn : ∀ β, En β ≤ Cn β := fun β ↦ by linarith [hEnCn1 β, le_max_right (1 / β) 1]
  have hEnCn' : ∀ β, En β + 1 / β ≤ Cn β := fun β ↦ by
    linarith [hEnCn1 β, le_max_left (1 / β) 1]
  have hCrCn3 : ∀ β, 3 * Cr β + 4 ≤ Cn β :=
    fun β ↦ ((le_max_left _ _).trans (le_max_right _ _)).trans (hCnE β)
  have hCn4En : ∀ β, 4 * En β + 45 ≤ Cn β :=
    fun β ↦ ((le_max_right _ _).trans (le_max_right _ _)).trans (hCnE β)
  have hCrCn : ∀ β, Cr β ≤ Cn β := fun β ↦ ((hCrCd β).trans (hCdEn β)).trans (hEnCn β)
  have hCnCε3 : ∀ β, Cn β + 3 ≤ Cε β := fun β ↦ le_max_right _ _
  have hCnCε : ∀ β, Cn β ≤ Cε β := fun β ↦ by linarith [hCnCε3 β]
  have hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β := fun β _ ↦ by linarith [hCr1 β]
  have hCn0 : ∀ β : ℝ, 0 < β → 0 < Cn β := fun β _ ↦ by linarith [hCn1 β]
  have hCr0' : ∀ β : ℝ, 0 ≤ Cr β := fun β ↦ by linarith [hCr1 β]
  -- the thresholds
  set Nrow' : ℝ → ℝ := fun β ↦ max (max (N₁' β) (N₂' β)) (Real.exp 1) with hNrow'
  set NEn : ℝ → ℝ := Tower.nodeRowsThr g b.kapC Pr K hKg χ₀ hχ η hη b (1 / 2)
      (by norm_num) hf1 Cr Cd (Tower.rowShareExp Cr) Nrow hrows En
  set NCd : ℝ → ℝ := Tower.row13Thr g b.kapC Pr K hKg χ₀ hχ Cr Cd hCd13
  set thr4 : ℝ → ℝ := Tower.thr4RingOf g K hKg Pr Cr χ₀ hχ
  set thr4b : ℝ → ℝ := fun β ↦ max (thr4 β) (Tower.thr4RingOf g K hKg Pr Cn χ₀ hχ β) with hthr4b
  let Kc : Tower.ThrConsts := ⟨g.r₀, g.R₀, 0, 0, 1, 2e-4,
      [(Tower.sfRcDen g b)⁻¹, (Tower.sfRcSig g b)⁻¹], g.r₀_pos, g.R₀_pos, le_rfl, le_rfl,
      one_pos, by norm_num, rfl⟩
  have hKfix : (Tower.sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (Tower.sfRcSig g b)⁻¹ ∈ Kc.fixed :=
    ⟨by simp [Kc], by simp [Kc]⟩
  obtain ⟨N₀c, hN₀c⟩ := core0_threshold_eventually (Cn (1 / 80)) (b.ell0 / 4)
    (by change (0 : ℝ) < 1 / 4 / 4; norm_num)
  have hdc : 0 < Tower.driftC :=
    (Classical.choose_spec (Classical.choose_spec Tower.node_separation_le)).1
  choose! Ndrift hNdrift_spec using fun (β : ℝ) (hβ : 0 < β) ↦
    Tower.absDrift_eventually Tower.driftC Tower.driftK β (Cr β) hdc hβ
  choose! NdrCn hNdrCn_spec using fun (β : ℝ) (hβ : 0 < β) ↦
    Tower.absDrift_eventually 1e13 4 β (Cn β) (by norm_num) hβ
  choose! NdrCε hNdrCε_spec using fun (β : ℝ) (hβ : 0 < β) ↦
    Tower.absDrift_eventually 1 1 β (Cε β) one_pos hβ
  choose Ncsz hNcsz_spec using fun β ↦ Filter.eventually_atTop.1 <|
    absExplicit_eventually_evt_aux |Tower.CszRingOf g K hKg Pr β (Cr β) χ₀ hχ 0| (1 / 4)
      (|Tower.CszRingOf g K hKg Pr β (Cr β) χ₀ hχ 0| + 1) (by norm_num) (by positivity)
  choose NcszCn hNcszCn_spec using fun β ↦ Filter.eventually_atTop.1 <|
    absExplicit_eventually_evt_aux |Tower.CszRingOf g K hKg Pr β (Cn β) χ₀ hχ 0| (1 / 4)
      (|Tower.CszRingOf g K hKg Pr β (Cn β) χ₀ hχ 0| + 1) (by norm_num) (by positivity)
  choose NncrA hNncrA_spec using fun β ↦ Filter.eventually_atTop.1 <|
    absExplicit_eventually_evt_aux (|Tower.NcrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + max (Cr β) 0)
      (1 / 4) (6 * (|Tower.NcrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + 1)) (by norm_num) (by positivity)
  choose! NnrA hNnrA_spec using fun (β : ℝ) (hβ : 0 < β) ↦ Filter.eventually_atTop.1 <|
    absExplicit_eventually_evt_aux (|Tower.NnrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + max (Cr β) 0)
      (β / 2) (6 * (|Tower.NnrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + 1)) (by positivity)
      (by positivity)
  choose! NvlA hNvlA_spec using fun (β : ℝ) (hβ : 0 < β) ↦ Filter.eventually_atTop.1 <|
    absExplicit_eventually_evt_aux |Tower.NvlCRingOf g K hKg Pr β (Cr β) χ₀ hχ| (β / 2)
      (|Tower.NvlCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + 1) (by positivity) (by positivity)
  choose! NSA hNSA using fun (β : ℝ) (hβ : 0 < β) ↦ bddAbove_def.1
    ((Set.finite_Iic (Tower.m0β β + 2)).image (NthrSiteAmpsRing g Pr β (Cr β) hβ)).bddAbove
  set Ncut : ℝ → ℝ :=
    fun β ↦ Classical.choose (Layer.layer_cut_jointSmooth_ring g K hKg Pr β (Cr β) χ₀ hχ)
  -- a threshold `NStar` above each threshold of the construction
  obtain ⟨NStar, hNStar⟩ : ∃ NStar : ℝ → ℝ, ∀ β,
    (max (Nrow β) <| max (Nrow' β) <| max (Tower.NStarRing thr4 Cr Kc β) <|
    max (Tower.NStarRing thr4 Cn Kc β) <| max (Tower.NStarRing thr4b Cn Kc β) <|
    max (Tower.NthrAbs β (Cε β)) <| max (NEn β) <| max (NCd β) <| max (Real.exp 2) <|
    max (Tower.NStar (Tower.thr4Of Pr Cn 1) Cn β) <| max (Layer.NthrUniform Pr β (Cn β)) <|
    max (SolutionConstruction.NthrReg Pr Cn β) <|
    max (Layer.NthrRatesRing g K hKg Pr β (Cr β) (hCr0' β) χ₀ hχ) <|
    max (Layer.NthrForceRing g K hKg Pr β (Cr β) (hCr0' β) χ₀ hχ) <|
    max (Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hKg Pr χ₀ hχ) β (Cr β)
      (hCr0' β)) <|
    max (Ncut β) <|
    max (Layer.NthrKinRing g β (Cr β) (hCr0' β)) <| max (NthrSizeRing g K hKg Pr Cr χ₀ hχ β) <|
    max (NthrShRing g K hKg Pr Cr χ₀ hχ β) <| max (NthrRegR g K hKg Pr Cr χ₀ hχ β) <|
    max (Tower.NthrAbsTheta Cn β) <| max (NthrDispRing g K hKg Pr Cr Cn χ₀ hχ β) <|
    max (Ndrift β) <| max (Real.exp 4) <| max N₀c <|
    max (Tower.NthrNondeg (fun M ↦ Tower.sfRGradC M) Cr β) <|
    max (Layer.NthrNodeThRing g Pr Cn β) <| max (Tower.NcrNthrRingOf g K hKg Pr β (Cr β) χ₀ hχ) <|
    max (NthrProfR Pr g b N₀b (fun j' k ↦ CsteerKinR g η j' k) β) <| max (NdrCn β) <|
    max (Ncsz β) <| max (NncrA β) <| max (NdrCε β) <|
    max (Tower.NnrNthrRingOf g K hKg Pr β (Cr β) χ₀ hχ) <|
    max (Tower.NvlNthrRingOf g K hKg Pr β (Cr β) χ₀ hχ) <| max (NnrA β) <| max (NvlA β) <|
    max (NthrDispValRing g K hKg Pr β (max (Cr β) 0) (max (Cn β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ (Layer.structuredShearTimeRows_ring g K hKg Pr χ₀ hχ)) <|
    max (NthrNodeNormalRing g K hKg Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ) <|
    max (NSA β) <| max (Real.exp 17) <|
    max (NthrDispVal0Ring g K hKg Pr β (Cr β) (hCr0' β) χ₀ hχ) <| max (NcszCn β) <|
    Real.exp (Tower.steerSiteJetsConstR g η ⌈1 / β ^ 2⌉₊ + b.Gbar0 + 1)) ≤ NStar β :=
    ⟨_, fun _ ↦ le_rfl⟩
  simp only [max_le_iff, forall_and] at hNStar
  obtain ⟨hN_nrow, hN_nrow2, hN_ringCr, hN_ringCn, hN_ringB, hN_abs, hN_en, hN_cd, hN_e2, hN_dom,
    hN_uni, hN_reg, hN_rate, hN_force, hN_ss, hN_cut, hN_kin, hN_size, hN_sh, hN_regR, hN_absTheta,
    hN_disp, hN_drift, hN_e4, hN_core0c, hN_nondeg, hN_nodeTh, hN_ncr, hN_profR, hN_drCn, hN_csz,
    hN_ncrA, hN_drCε, hN_nnr, hN_nvl, hN_nnrA, hN_nvlA, hN_dv, hN_nn, hN_sa, hN_e17, hN_dv0,
    hN_cszCn, hN_stJ⟩ := hNStar
  have hNrowNS : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β := fun β _ ↦ hN_nrow β
  have hRowsCr : Tower.RowsRing g b.kapC Pr K hKg χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Cε
      Nrow NStar :=
    ⟨hrows, Tower.R1primeRowRing_mono_Ceps g b.kapC Pr K hKg χ₀ hχ Cr Cε₀ Cε Nrow
      (fun β ↦ (le_max_left _ _).trans (le_max_left _ _)) hNrowe
      (hR1 Nrow fun β ↦ (le_max_left _ _).trans (le_max_left _ _)),
      ⟨fun β ↦ 4 / β + 20, fun β hβ hβ' ↦ ⟨by positivity, hCrL β hβ hβ'⟩, htaylor⟩, hNrowNS⟩
  have hRowsCn : Tower.RowsRing g b.kapC Pr K hKg χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cn Cε
      Nrow' NStar := by
    obtain ⟨hbgCn, htayCn⟩ := hbg' Nrow' fun β ↦ (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨hbgCn, Tower.R1primeRowRing_mono_Ceps g b.kapC Pr K hKg χ₀ hχ Cn Cε₃ Cε Nrow'
      (fun β ↦ (le_max_right _ _).trans (le_max_left _ _)) (fun β ↦ le_max_right _ _)
      (hR1' Nrow' fun β ↦ (le_max_left _ _).trans (le_max_left _ _)),
      ⟨fun β ↦ 4 / β + 20, fun β hβ hβ' ↦ ⟨by positivity, hCnL β hβ hβ'⟩, htayCn⟩,
      fun β _ ↦ hN_nrow2 β⟩
  have hNR : Tower.NodeRowsBound g b.kapC Pr K hKg χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow :=
    ⟨hη, 1 / 2, by norm_num, hf1, hrows, hκpos, hCr8, rfl, rfl, hCd13, rfl, hCdcR⟩
  have hHALF : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2 :=
    fun T' j hj hN ↦ gaugeL_le_half_of_gap T' hj ((hN_e2 _).trans hN) (hEn0 _) <| by
      have h80 : 80 ≤ 1 / (T'.pl.P j).β := by
        rw [le_div_iff₀ (T'.pl.P j).β_pos]; linarith [(T'.pl.P j).β_le]
      linarith [hEnCn' (T'.pl.P j).β]
  have hNR' : Tower.NodeRowsBound g b.kapC Pr K hKg χ₀ hχ η b Cr Cd Cn EnFloor
      (Tower.nodeRowsThr g b.kapC Pr K hKg χ₀ hχ η hη b (1 / 2) (by norm_num) hf1 Cr Cd
        (Tower.rowShareExp Cr) Nrow hrows Cn) NCd Nrow :=
    ⟨hη, 1 / 2, by norm_num, hf1, hrows, hκpos, hCr8, rfl, rfl, hCd13, rfl, hCdcR⟩
  obtain ⟨T₁, hT₁N0, _, hBF, hβ₁, _, _, _, _, _, _, _, _⟩ :=
    hbase Cr Cv Cb Cd Cn Cε En ((le_max_left _ _).trans (hCrE _))
      ((le_max_left _ _).trans (le_max_right _ _)) hCrCn
      (by linarith [hCr1 (1 / 80), hCvEb (1 / 80), abs_nonneg (Cv (1 / 80)),
        le_max_right (max (Tower.CshRingOf g K hKg Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)
          (Tower.NvlCRingOf g K hKg Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)) (0 : ℝ)])
      hCrCv hCvCb (by linarith) (fun β _ _ ↦ hCvEb β)
      (fun β _ _ ↦ (le_max_left _ _).trans (le_max_right _ _)) hCbCd1 (fun β _ _ ↦ hCbE4 β)
      hCdEn1 hEnCn hCnCε (by linarith [hCnCε3 (1 / 80)]) Nrow Nrow' thr4b Kc NStar
      hNrowNS (fun β _ ↦ hN_nrow2 β) (fun β _ ↦ hN_ringB β) hRowsCr hRowsCn EnFloor _
      NCd hNR' NEn hNR henf 0
  have hklog : |Real.log b.kapC| ≤ 30 := by
    rw [hκ, abs_of_nonneg (Real.log_nonneg (by norm_num))]; cega
  have hsmallCn : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j * Real.log (T'.pl.N j) ≤ 1e-13 ∧
      Real.log (T'.pl.N j) ≤ T'.gaugeL Cn j ∧ 1 ≤ Real.log (T'.pl.N j) ∧ 0 < T'.pl.N j ∧
      1e13 * T'.gaugeL Cn j ^ 4 ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) :=
    gauge_bounds_of_threshold Cn NStar hCn1 hN_e4 fun β hβ N hN ↦
      hNdrCn_spec β hβ N ((hN_drCn β).trans hN)
  have hthrEn' : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j :=
    fun T' j _ hN ↦ (hN_en _).trans hN
  have hthrCd' : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j :=
    fun T' j _ hN ↦ (hN_cd _).trans hN
  obtain ⟨hlogN4', hnondeg, habs14, hthrCn, hthrNcrR, hthrNcrAbsR, hthrMR, hthrConjR,
      hslackCn, hslackCεR, hthr4n, hthrNnrAbsR, hStR, hSnR, habsH2R, habsAngR, habsAng0R,
      habsLinR, habsLin1R, hcoreL0R, hroomR, hL0coreR, hL0roomR, hμthrR, hvlCR⟩ :=
    ringDesignExists_raws_aux K hKg Pr χ₀ hχ b Cr Cn Cε En NStar NncrA NdrCε NnrA NvlA
      thr4b Kc rfl rfl
      hCr1 hCn1 hEn0 hEnCn hCn4En hCrCn hCnCε hCnCε3 hCn0 hCr0' hNncrA_spec hNdrCε_spec hNnrA_spec
        hNvlA_spec hN_ringB hN_dom hN_sh hN_e4 hN_nondeg hN_ncr hN_ncrA hN_drCε
        hN_nnrA hN_nvlA hN_e17
      (fun β ↦ le_max_right _ _) hsmallCn
  have hGb1 : 1 ≤ b.Gbar0 := by
    change (1 : ℝ) ≤ 1e5 * r₀ ^ 3 / 2
    linarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ r₀ by linarith)]
  have hrows5 := gaugeRows_div_add_cszSum_div_le K hKg Pr χ₀ hχ b Cr Cn NStar hsmallCn hN_e4
    (fun β N hN ↦ hNcsz_spec β N ((hN_csz _).trans hN)) fun β N hβ hN ↦
      (Tower.nstar_spec (Tower.thr4Of Pr Cn 1) Cn β N hβ (hCn0 _ hβ).le
        ((hN_dom _).trans hN)).2.abs14
  have hthrRing : Tower.RingThresholdHyps b.kapC Pr K hKg χ₀ hχ η NStar Cr Cn Cε En EnFloor b
      Tower.sfRGradC :=
    { hCM := Tower.sfR_gradC_spec, henf, hnondeg, habs14, hCrCn, hCn3 := hCrCn3, hCr5 := hCr9,
      hGb1, hthrCn, hthrNcrR, hthrNcrAbsR, hthrMR, hthrConjR, hslackCn, hslackCεR, hthr4n,
      hthrNnrAbsR, hStR, hSnR, habsH2R, habsAngR, habsAng0R, habsLinR, habsLin1R, hcoreL0R,
      hroomR, hL0coreR, hL0roomR, hμthrR, hvlCR
      hhalfExc := fun T' hN ↦ gaugeL_le_half_of_gap T' le_rfl ((hN_e2 _).trans hN)
        (by unfold Tower.excLetter; linarith [hEn0 (T'.pl.P 1).β])
        (by unfold Tower.excLetter; linarith [hCn4En (T'.pl.P 1).β, hEn0 (T'.pl.P 1).β])
      hthrκR := fun T' k hk ↦ hrows5 T' k k (k + 1) hk hk (by omega) (by omega) le_rfl
      hthrκPR := fun T' k m hm hmk hNall hlad hr0 hA0 hGb ↦ by
        have h := hrows5 T' k m m (hm.trans hmk) hm (by omega) hm (by omega) hNall hlad hr0 hA0 hGb
        obtain ⟨-, hlP, hl1, hNp, -⟩ := hsmallCn T' m hm (hNall m hm (by omega))
        have hX : 0 ≤ T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m :=
          mul_nonneg (Real.rpow_nonneg hNp.le _) (by linarith)
        have hA0' : 0 ≤ T'.pl.base.A0 := by linarith [T'.pl.base.A0_ge]
        refine le_trans (add_le_add (div_le_div_of_nonneg_right (by linarith) g.r₀_pos.le)
          (div_le_div_of_nonneg_right (by linarith [mul_nonneg hA0' hX]) (by linarith))) h
      hthrMpR := fun T' k hk hNk hNk1 ↦ gaugeRows_add_le_psi0 T' hk (hsmallCn T' k hk hNk)
        (hsmallCn T' (k + 1) (by omega) hNk1)
      hthrNnrR := fun T' k _ hN ↦ (hN_nnr _).trans hN
      hμthrP := fun T' j hj hN ↦ muRows_le_of_gauge_bounds T' hj (hsmallCn T' j hj hN)
        ((hN_e17 _).trans hN) ((hN_sh _).trans hN) (hCr0' _) (hCrCn _)
      hthrvlR := fun T' j _ hN ↦ (hN_nvl _).trans hN
      hstJR := fun T' hN ↦ le_gaugeL_of_exp_le T' le_rfl ((hN_stJ _).trans hN)
        (hsmallCn T' 1 le_rfl hN).2.2.1
        (by linarith [hCdEn1 (T'.pl.P 1).β, hCrCd (T'.pl.P 1).β, hCr1 (T'.pl.P 1).β]) }
  have hR' := windowsEvalRing_of_partialRun K hKg Pr χ₀ hχ η b Cr Cd Cn Cε En EnFloor NEn NCd NStar
    Nrow Kc hκpos hEn0 hCn4En hCr1 hR0 hNR hthrRing hHALF hsmallCn hthrEn' hlogN4'
  have hFam := Tower.hfam_of_Lr Pr K hKg χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b hNR
    (fun β ↦ 4 / β + 20) htaylor hCgR' hηb Tower.sfRGradC hthrRing hHALF hthrEn' hthrCd' hlogN4'
    hR'
  have hH : Tower.HStepRing Pr b.kapC (Tower.PDEIface.ofPDE g b.kapC Pr K hKg χ₀ hχ η b) K NStar Cr
      Cd Cn Cε En b :=
    Tower.hStep_of_theoremH_ring Pr K hKg χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b
      Tower.sfRGradC hthrRing hHALF hthrEn' hthrCd' hlogN4' (hFam hKfix) hR'
      (hglob := hStageHyps_of_thresholds hN_ringCr hN_ringCn hN_abs hN_absTheta hN_dom
        (fun β hβ N hN ↦ hNdrift_spec β hβ N ((hN_drift β).trans hN)) hCr8 hCr0 hCn0 hCrCn hCnCε
        (fun β _ _ ↦ ⟨hCrCd β, hCdEn β⟩) hRowsCr hNrowNS hBump hW ⟨rfl, rfl⟩ hκpos hklog)
  -- the tower and its estimates
  obtain ⟨T, hT, hTbase⟩ :=
    Tower.towerExists_ring (Tower.PDEIface.ofPDE g b.kapC Pr K hKg χ₀ hχ η b)
    (Tower.PDEIface.ofPDE_isLocal g b.kapC Pr K hKg χ₀ hχ η b) K NStar Cr Cd Cn Cε En b hκpos hH T₁
      hBF hβ₁ (fun β _ _ ↦ (hCdEn β).trans (hEnCn β)) (fun β _ _ ↦ (hNrowe β).trans (hN_nrow β))
      fun β _ _ ↦ by change En β + 10 ≤ Cn β; linarith [hCn4En β, hEn0 β]
  have hΘ : ThresholdsR NStar Cr Cn K hKg χ₀ hχ b T :=
    thresholdsR_of_tower NStar Cr Cn 1 (fun β _ ↦ hN_dom β) (fun β _ ↦ hN_uni β)
      (fun β _ ↦ hN_reg β) K hKg χ₀ hχ η (fun β _ ↦ hN_size β) (fun β _ ↦ hN_regR β) thr4 Kc
      ⟨rfl, rfl⟩ (fun β _ _ ↦ hN_ringCn β) hCn0 hCr0 (fun β _ _ ↦ hCrCn β) (fun β _ ↦ hN_rate β)
      (fun β _ ↦ hN_kin β) (fun β _ ↦ hN_cut β)
      (fun N hN ↦ hN₀c N ((hN_core0c (1 / 80)).trans hN)) T hT
      (node0_smooth_of_tower NStar Cr Cn K hKg χ₀ hχ η T hT)
      (burn_of_tower NStar Cr Cn K hKg χ₀ hχ η T hT)
      (thresholds_flat_of_tower NStar Cr Cn K hKg χ₀ hχ η T hT)
  obtain ⟨h4, hsq⟩ := four_le_N_and_sq_le T.pl (fun i hi ↦ (hN_e17 _).trans (hT.thresholds i hi))
    fun i hi ↦ ((hT.state (i + 1) (by omega)).1.S7_gauge i hi le_rfl).2.2.2
  have hθΓ' : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cn i) ≤ b.Gbar0 :=
    sum_thetaPark_mul_gauge_le T.pl.P Cn b.Gbar0 hGb1 h4 hsq fun i hi ↦ by
      rw [← N_eq_of_one_le T.pl hi]; exact hslackCn T i hi (hT.thresholds i hi)
  have hθΓsz' : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hKg Pr (T.pl.P i).β (Cn (T.pl.P i).β) χ₀ hχ 0| *
      Real.log (T.pl.P i).N ^ |Tower.CszRingOf g K hKg Pr (T.pl.P i).β (Cn (T.pl.P i).β) χ₀ hχ 0| *
        (T.pl.P i).thetaPark) ≤ b.Gbar0 := fun l ↦
    (sum_Ico_le_one_of_le_rpow_neg_half T.pl.P _ h4 hsq (fun i hi ↦ (csz_mul_thetaPark_le _
      (abs_nonneg _) (by linarith [h4 i hi]) (N_eq_of_one_le T.pl hi ▸
        hNcszCn_spec _ _ ((hN_cszCn _).trans (hT.thresholds i hi)))).2) l).trans hGb1
  have hSndle' : ∀ n m : ℕ, 1 ≤ m → Snd Cn T n m ≤ SndGrow Cn T n m := fun n m hm ↦
    have hsm := hsmallCn T m hm (hT.thresholds m hm)
    snd_le_sndGrow Cn T n hm hsm.2.2.1 hsm.2.1 (hT.psi0Floor m hm)
  have hrowT : ∀ m, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cn m ≤ 1e-13 :=
    fun m hm ↦ row_le_of_gauge_bounds (hsmallCn T m hm (hT.thresholds m hm))
  have hC2T : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧
        ‖fderiv ℝ (T.Vlt m t) x‖ ≤ 4 * T.gaugeL Cn m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          8 * T.gaugeL Cn m ^ 3 :=
    vlt_C2_le_of_towerSpec hT (fun m hm ↦ (hN_e2 _).trans (hT.thresholds m hm)) hrowT
  have hbox' : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cn m ≤
      min (1 / 8) (g.R₀ / 16) := fun m hm ↦ by
    rw [hR0]; exact le_min (by linarith [hrowT m hm]) (by linarith [hrowT m hm])
  obtain ⟨D, -⟩ := ringDesignOutput_of_tower NStar Cr Cn 1 (fun β _ ↦ hN_dom β) (fun β _ ↦ hN_uni β)
    (fun β _ ↦ hN_reg β) K hKg χ₀ hχ η (fun β _ ↦ hN_sh β) (fun β _ ↦ hN_size β)
    (fun β _ ↦ hN_regR β) thr4 Kc ⟨rfl, rfl⟩ (fun β _ _ ↦ hN_ringCn β) hCn0 hCr0
    (fun β _ _ ↦ hCrCn β) (fun β _ ↦ hN_rate β) (fun β _ ↦ hN_force β) (fun β _ ↦ hN_ss β) T hT hΘ
    (fun β _ ↦ hN_disp β) (fun β _ ↦ hN_nodeTh β)
    (fun β _ ↦ by rw [hTbase, hT₁N0]; exact hN_profR β) hSndle' hθΓ' hθΓsz'
    ⟨4, by norm_num, fun m hm t ht htIn x hx ↦
      ⟨(hC2T m hm t ht htIn x hx).1, (hC2T m hm t ht htIn x hx).2.2.1⟩⟩
    ⟨8, by norm_num, fun m hm t ht htIn x hx ↦
      ⟨(hC2T m hm t ht htIn x hx).2.1, (hC2T m hm t ht htIn x hx).2.2.2⟩⟩
    (fun β _ ↦ hN_dv β) (fun β _ ↦ hN_nn β) (fun β _ ↦ hN_dv0 β)
    (fun n β hβ hn ↦ (hNSA β hβ _ ⟨n, hn, rfl⟩).trans (hN_sa β)) hbox'
    (nodeSpeed_le_ring NStar Cr Cn K hKg χ₀ hχ η (fun β _ ↦ hN_sh β) T hT hΘ)
  exact ⟨D⟩

end SolutionConstruction
end Ring
end EulerBlowup
