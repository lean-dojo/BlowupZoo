/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.RawCongr
import BoussinesqBlowup.Original.StageStep.WindowKit
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.Original.StageStep.NextStage.StageHyps
import CAS.CEGA

/-!
# Jets and the crossing of a run

The jets of a partial run at `ts` satisfy their bounds (`chain_jets`), from its conditions and
partial differential equation records, using that each built layer has `Aflat i ≥ 400 N i^β_i`
(`chain_jets_aux_aflat`). `chain_cross` gives the lever cross bound of the parent at `ts` from the
cross row. `chain_drive_window_aux_core` gives the rate of the child's slope on the free window:
the older shear times a bracket near `1` plus a small remainder.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The layers of a run at `ts` are the layers of any recipe matching them up to `ts`. -/
private theorem chain_jets_aux_realised {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (i : ℕ) {ts t₁ : ℝ}
    (hts : ts ∈ Icc (T'.tIn i) t₁) (Np : ℝ) (R₁ : RecipeKin κ (T'.P i).M (T'.bg i t₁))
    (hR₁ : T'.IsKinOn i t₁ R₁)
    (hreal : ∀ t' ∈ Icc (T'.tIn i) t₁, ∀ x,
      T'.θL i t' x = Layer.thetaLayer Pr (T'.P i) R₁ Np t' x ∧
      T'.omL i t' x = Layer.omegaLayer Pr (T'.P i) R₁ Np t' x ∧
      T'.uL i t' x = Layer.uLayer Pr (T'.P i) R₁ Np t' x)
    (R : RecipeKin κ (T'.P i).M (T'.bg i ts)) (hR : T'.IsKinOn i ts R) :
    (∀ x, T'.θL i ts x = Layer.thetaLayer Pr (T'.P i) R Np ts x) ∧
    (T'.uL i ts = Layer.uLayer Pr (T'.P i) R Np ts) ∧
      (∀ x, T'.omL i ts x = Layer.omegaLayer Pr (T'.P i) R Np ts x) := by
  obtain ⟨R₁', hR₁', hXt, hPhi, hRhat⟩ := isKinOn_restrict T' i t₁ ts hts R₁ hR₁
  have hB : Evolution.BgAgree (T'.bg i t₁) (T'.bg i ts) ts := by
    refine ⟨rfl, rfl, rfl, fun s hs ↦ ?_⟩
    have hs1 : min s t₁ = s := min_eq_left (hs.2.trans hts.2)
    have hs2 : min s ts = s := min_eq_left hs.2
    refine ⟨?_, ?_, ?_⟩
    · change T'.Thlt i (min s t₁) = T'.Thlt i (min s ts); rw [hs1, hs2]
    · change T'.Ult i (min s t₁) = T'.Ult i (min s ts); rw [hs1, hs2]
    · change T'.Omlt i (min s t₁) = T'.Omlt i (min s ts); rw [hs1, hs2]
  have hD : Evolution.KinAgree (T'.bg i t₁).tIn R₁.kd R₁'.kd ts := by
    refine ⟨fun s _ ↦ ?_, fun s _ s' _ ↦ ⟨?_, ?_⟩⟩
    · change R₁.Xt s = R₁'.Xt s; rw [hXt]
    · change R₁.Phi s s' = R₁'.Phi s s'; rw [hPhi]
    · change R₁.Rhat s s' = R₁'.Rhat s s'; rw [hRhat]
  have hcg := Evolution.raw_fields_congr Pr (T'.P i) κ Np (T'.bg i t₁) (T'.bg i ts) R₁.kd
      R₁'.kd ts hB hD
      hts.1 ts ⟨hts.1, le_rfl⟩
  obtain ⟨hθ, -, -, hω, hu⟩ := hcg
  have hlc := layer_congr_of_isKinOn T' i ts Np R₁' R hR₁' hR ts ⟨hts.1, le_rfl⟩
  have hθ1 : ∀ x, Layer.thetaLayer Pr (T'.P i) R₁ Np ts x =
      Layer.thetaLayer Pr (T'.P i) R Np ts x :=
    fun x ↦ by
    rw [← (hlc x).1, Evolution.thetaLayer_kd, Evolution.thetaLayer_kd, hθ]
  have hω1 : ∀ x, Layer.omegaLayer Pr (T'.P i) R₁ Np ts x =
      Layer.omegaLayer Pr (T'.P i) R Np ts x :=
    fun x ↦ by
    rw [← (hlc x).2.1, Evolution.omegaLayer_kd, Evolution.omegaLayer_kd, hω]
  have hu1 : Layer.uLayer Pr (T'.P i) R₁ Np ts = Layer.uLayer Pr (T'.P i) R Np ts := by
    funext x
    rw [← (hlc x).2.2.1, Evolution.uLayer_kd, Evolution.uLayer_kd, hu]
  refine ⟨fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [(hreal ts hts x).1, hθ1]
  · funext x; rw [(hreal ts hts x).2.2, hu1]
  · rw [(hreal ts hts x).2.1, hω1]

/-- Each built layer has `Aflat i ≥ 400 N i^β_i`. -/
private theorem chain_jets_aux_aflat {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hS : T.State Cg k)
    (hbuilt : ∀ m, 1 ≤ m → m ≤ k → T.ChildBuiltAt Cg m) (i : ℕ) (hi : 1 ≤ i)
    (hik : i ≤ k) :
    400 * T.N i ^ (T.P i).β ≤ T.Aflat i := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hi0 : i ≠ 0 := by omega
  have htIn : T.tIn i ≤ T.t i := by
    change T.t (i - 1) ≤ T.t i
    exact (hS.1.t_mono.le_iff_le (by simp; omega) (by simpa using hik)).2 (Nat.sub_le i 1)
  have htik : T.t i ≤ T.t k := (hS.1.t_mono.le_iff_le (by simpa using hik) (by simp)).2 hik
  obtain ⟨R₀, hK₀, -⟩ := hS.2.kin i hi hik
  obtain ⟨R₂, hK₂, -, -, -⟩ := isKinOn_restrict T i (T.t k) (T.t i) ⟨htIn, htik⟩ R₀ hK₀
  obtain ⟨tv, hSO⟩ := hbuilt i hi hik R₂ hK₂
  have hpark := hSO.parked_amp
  have hgrowth : R₂.growth (T.t i) = T.growth i (T.t i) := by
    change R₂.Rhat (T.t i) (T.tIn i) (e 0) 0 = T.Rhat i (T.t i) (T.tIn i) (e 0) 0
    rw [hK₂.Rhat_eq (T.tIn i) ⟨le_rfl, htIn⟩ (T.t i) ⟨htIn, le_rfl⟩]
  have hramp : Layer.ramp Pr (T.bg i (T.t i)) (T.N (i - 1)) (T.t i) = T.ramp i (T.t i) := rfl
  have hθ : |T.Theta i (T.t i)| = (T.P i).thetaPark := by
    have hfun : T.Theta i (T.t i) =
        TowerData.sgnAmp * (T.ramp i (T.t i) * (T.P i).thetaSeed * T.growth i (T.t i)) := by
      simp [TowerData.Theta, hi0]
    have hR : Layer.RecipeKin.Theta R₂ (Layer.ramp Pr (T.bg i (T.t i)) (T.N (i - 1)))
        (T.P i).thetaSeed (T.t i) =
        T.ramp i (T.t i) * (T.P i).thetaSeed * T.growth i (T.t i) := by
      change Layer.ramp Pr (T.bg i (T.t i)) (T.N (i - 1)) (T.t i) * (T.P i).thetaSeed *
          R₂.growth (T.t i) = _
      rw [hramp, hgrowth]
    rw [hfun, ← hR, hpark, TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos]
    unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos (Real.exp_pos _ : 0 < (T.P i).N) _
  have hW3 := (hS.1.W3_stretch i hi hik).1
  obtain ⟨hψ, -⟩ := TowerEstimates.TowerData.schedule_sizes T k Cg hS
  obtain ⟨hψpos, hψle, -⟩ := hψ i hi hik
  have hN : T.N i = (T.P i).N := by simp [TowerData.N, hi0]
  have hNpos : 0 < (T.P i).N := (Real.exp_pos _ : 0 < (T.P i).N)
  have hξ : 3.2 / T.psi0 i ≤ ‖T.xiN i (T.t i)‖ := by rw [div_le_iff₀ hψpos]; nlinarith
  have hA : T.Aflat i = (T.P i).thetaPark * (T.N i * ‖T.xiN i (T.t i)‖) := by
    change |T.Theta i (T.t i)| * ‖T.N i • T.xiN i (T.t i)‖ = _
    rw [hθ, norm_smul, Real.norm_of_nonneg (by rw [hN]; exact hNpos.le)]
  rw [hA, hN]
  have hpark_eq : (T.P i).thetaPark * (T.P i).N = (T.P i).N ^ (T.P i).β := by
    unfold LayerParams.thetaPark
    rw [show (T.P i).N ^ (-1 + (T.P i).β) * (T.P i).N =
        (T.P i).N ^ (-1 + (T.P i).β) * (T.P i).N ^ (1 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_add hNpos]
    ring_nf
  have hθpos : 0 < (T.P i).thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos hNpos _
  have h1 : 400 ≤ 3.2 / T.psi0 i := by rw [le_div_iff₀ hψpos]; nlinarith
  calc 400 * (T.P i).N ^ (T.P i).β = ((T.P i).thetaPark * (T.P i).N) * 400 := by rw [hpark_eq]; ring
    _ ≤ ((T.P i).thetaPark * (T.P i).N) * ‖T.xiN i (T.t i)‖ :=
        mul_le_mul_of_nonneg_left (h1.trans hξ) (by positivity)
    _ = (T.P i).thetaPark * ((T.P i).N * ‖T.xiN i (T.t i)‖) := by ring

/-- The comparison of the layer's vorticity scale and rate with the gauge, used by the jet row. -/
theorem chain_jets_aux_cmp {κ : ℝ} (hκ : 0 < κ) {A4 G N β θ Af park : ℝ}
    (hA4 : 1 ≤ A4 ∧ A4 ≤ G) (hN : 0 < N) (hAf : 4 * N ^ β ≤ Af) (hAf1 : 1 ≤ Af)
    (hθle : |θ| ≤ 2 * park) (hpark : park = N ^ (-1 + β)) :
    N * Real.sqrt (κ / A4) * |θ| ≤ N ^ (β / 2) * G * Real.sqrt (κ * Af) ∧
      Real.sqrt (κ * A4) ≤ G * Real.sqrt (κ * Af) := by
  obtain ⟨hA41, hA4G⟩ := hA4
  have hG1 : 1 ≤ G := hA41.trans hA4G
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hsA : 1 ≤ Real.sqrt Af := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAf1
  constructor
  · have h1 : Real.sqrt (κ / A4) ≤ Real.sqrt κ := Real.sqrt_le_sqrt (div_le_self hκ.le hA41)
    have hNb : Real.sqrt (N ^ β) = N ^ (β / 2) := by cas
    have h2 : 2 * N ^ (β / 2) * Real.sqrt κ ≤ Real.sqrt (κ * Af) := by
      rw [Real.sqrt_mul hκ.le]
      have : Real.sqrt (4 * N ^ β) ≤ Real.sqrt Af := Real.sqrt_le_sqrt hAf
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 =
          2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hNb] at this
      nlinarith [hsk]
    have hNβ : N * park = N ^ β := by
      rw [hpark, show N * N ^ (-1 + β) =
          N ^ (1 : ℝ) * N ^ (-1 + β) by rw [Real.rpow_one], ← Real.rpow_add hN]
      ring_nf
    have hNβ2 : N ^ β = N ^ (β / 2) * N ^ (β / 2) := by rw [← Real.rpow_add hN]; ring_nf
    calc N * Real.sqrt (κ / A4) * |θ| ≤ N * Real.sqrt κ * (2 * park) := by gcongr
      _ = 2 * N ^ β * Real.sqrt κ := by rw [← hNβ]; ring
      _ = N ^ (β / 2) * 1 * (2 * N ^ (β / 2) * Real.sqrt κ) := by rw [hNβ2]; ring
      _ ≤ N ^ (β / 2) * G * Real.sqrt (κ * Af) := by gcongr
  · have h1 : Real.sqrt (κ * A4) ≤ Real.sqrt (κ * G) := Real.sqrt_le_sqrt (by nlinarith [hκ.le])
    have h2 : Real.sqrt (κ * G) = Real.sqrt κ * Real.sqrt G := Real.sqrt_mul hκ.le G
    have h3 : Real.sqrt G ≤ G := by cas
    have h4 : Real.sqrt κ ≤ Real.sqrt (κ * Af) := by rw [Real.sqrt_mul hκ.le]; nlinarith [hsk]
    calc Real.sqrt (κ * A4) ≤ Real.sqrt κ * Real.sqrt G := h1.trans h2.le
      _ ≤ Real.sqrt (κ * Af) * G := by gcongr
      _ = G * Real.sqrt (κ * Af) := by ring

/-- The jet records of a partial run at `ts`, from its conditions and partial differential equation
records. -/
theorem chain_jets {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Icc (T.t k) t₁)
    (hcond : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s)
    (hpde : StagePDE Cg T' k ts ∧ StageSizes Cg T' k ts) :
    StageJets Cε T' k ts := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, hkin⟩ := hrun
  have hSR : T.StateRed k := hD.state.1
  have hS' : T'.State Cg k := state_transport Cg T T' k hA hD.state
  obtain ⟨hsc, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hle_tk : ∀ m, m ≤ k → T'.t m ≤ T.t k := fun m hm ↦ by
    rw [(hsc m hm).1]; exact hmonoT m k hm le_rfl
  have h0tk : 0 ≤ T.t k := by rw [← hSR.t_zero]; exact hmonoT 0 k (Nat.zero_le _) le_rfl
  intro i hik
  rcases Nat.eq_zero_or_pos i with h0 | hi
  · subst h0
    exact TowerEstimates.TowerData.siteJets_base T' hB' (T'.epsJ Cε) (by simp [TowerData.epsJ]) ts
        (h0tk.trans hts.1)
  have hi0 : i ≠ 0 := by omega
  obtain ⟨⟨R, hK, hAmp, K, hS4, hG, hGl⟩, -⟩ := hpde.1 i hi hik
  obtain ⟨R₁, hK₁, hreal⟩ := hkin i hi (by omega)
  have htIn : T'.tIn i ≤ ts := (hle_tk (i - 1) (by omega)).trans hts.1
  have hti : T'.t i ≤ ts := (hle_tk i hik).trans hts.1
  obtain ⟨hθL, huL, homL⟩ :=
    chain_jets_aux_realised T' i ⟨htIn, hts.2⟩ (T'.N (i - 1)) R₁ hK₁ hreal R hK
  obtain ⟨-, -, hP', hN', hAflat', -⟩ := hsc i hik
  have hβ : 0 < (T'.P i).β := (T'.P i).β_pos
  have hβle : (T'.P i).β ≤ 1 / 80 := (T'.P i).β_le
  have hNrow : Nrow (T'.P i).β ≤ T'.N i := by
    rw [hP', hN']; exact (hD.nrow _ (T.P i).β_pos).trans (hD.thr i hi hik)
  have hNprev : 0 < T'.N (i - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T' (i - 1)
  have hramp : T'.tIn i + (T'.N (i - 1))⁻¹ ≤ ts := (hS'.1.ramp_end i hi hik).trans hti
  have hOm : |T'.Omega i ts| ≤ 3.3 * T'.sigmaFlat i :=
    ((hcond ts ⟨hts.1, le_rfl⟩).2.2.1 i hi hik).1.Omega_le ts ⟨htIn, le_rfl⟩ hti
  have hNi : T'.N i = (T'.P i).N := by simp [TowerData.N, hi0]
  have hNpos : 0 < T'.N i := TowerEstimates.TowerData.amp_ode_aux_N_pos T' i
  have hAf : 4 * T'.N i ^ (T'.P i).β ≤ T'.Aflat i := by
    rw [hAflat', hN', hP']
    have h := chain_jets_aux_aflat Cg T k hD.state hD.built i hi hik
    nlinarith [Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T i).le (T.P i).β]
  have hAf1 : 1 ≤ T'.Aflat i := by
    have hN1 : 1 ≤ T'.N i := by
      rw [hNi]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
    have : 1 ≤ T'.N i ^ (T'.P i).β := Real.one_le_rpow hN1 hβ.le
    linarith
  have hgrowth : R.growth ts = T'.growth i ts := by
    change R.Rhat ts (T'.tIn i) (e 0) 0 = T'.Rhat i ts (T'.tIn i) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn i) ⟨le_rfl, htIn⟩ ts ⟨htIn, le_rfl⟩]
  obtain ⟨hg0, hg2⟩ := hAmp ts (show ts ∈ Icc (T'.bg i ts).tIn (T'.bg i ts).τ from ⟨htIn, le_rfl⟩)
  rw [hgrowth] at hg0 hg2
  have hseed : 0 < (T'.P i).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hw : 0 ≤ T'.ramp i ts ∧ T'.ramp i ts ≤ 1 :=
    Layer.wb_mem_Icc Pr (T'.N (i - 1) * (ts - T'.tIn i))
  have hθle : |T'.Theta i ts| ≤ 2 * (T'.P i).thetaPark := by
    have hfun : T'.Theta i ts =
        TowerData.sgnAmp * (T'.ramp i ts * (T'.P i).thetaSeed * T'.growth i ts) := by
      simp [TowerData.Theta, hi0]
    rw [hfun, TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg hw.1 hseed.le) hg0)]
    calc T'.ramp i ts * (T'.P i).thetaSeed * T'.growth i ts ≤
          1 * (T'.P i).thetaSeed * T'.growth i ts :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw.2 hseed.le) hg0
      _ = T'.growth i ts * (T'.P i).thetaSeed := by ring
      _ ≤ 2 * (T'.P i).thetaPark := hg2
  have hgauge : (T'.P i).gauge (Cg (T'.P i).β) = T'.gaugeJ Cg i := by
    unfold LayerParams.gauge TowerData.gaugeJ; rw [hNi]
  have hA4 : 1 ≤ (T'.bg i ts).Aflat ∧ (T'.bg i ts).Aflat ≤ T'.gaugeJ Cg i := by
    rw [← hgauge]; exact hG.Aflat
  obtain ⟨hc1, hc2⟩ := chain_jets_aux_cmp (θ := T'.Theta i ts) hD.kpos hA4 hNpos hAf hAf1 hθle
    (by rw [hNi]; rfl : (T'.P i).thetaPark = T'.N i ^ (-1 + (T'.P i).β))
  have hc1' : (T'.bg i ts).nu κ (T'.N i) * |T'.Theta i ts| ≤
      T'.N i ^ ((T'.P i).β / 2) * T'.gaugeJ Cg i * T'.sigmaFlat i := by
    unfold Background.nu TowerData.sigmaFlat; exact hc1
  have hc2' : (T'.bg i ts).sigma κ ≤ T'.gaugeJ Cg i * T'.sigmaFlat i := by
    unfold Background.sigma TowerData.sigmaFlat; exact hc2
  exact hD.rows.2 T' i ts ts R K hi hβ hβle hNrow hNprev ⟨htIn, le_rfl⟩ hramp hK hS4 hG hGl hAmp
      hD.pot hθL huL homL
    hOm hc1' hc2'

/-- The lever cross bound of the parent at `ts`, from the cross row. -/
theorem chain_cross {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hpde : StagePDE Cg T' k ts ∧ StageSizes Cg T' k ts) :
    T'.LeverCross (T'.epsJ Cε) k ts := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, hkin⟩ := hrun
  have hk := hD.hk
  have hk0 : k ≠ 0 := by omega
  have hSR : T.StateRed k := hD.state.1
  obtain ⟨hsc, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hle_tk : ∀ m, m ≤ k → T'.t m ≤ T.t k := fun m hm ↦ by
    rw [(hsc m hm).1]; exact hmonoT m k hm le_rfl
  obtain ⟨⟨R, hK, hAmp, K, hS4, hG, -⟩, -⟩ := hpde.1 k hk le_rfl
  obtain ⟨R₁, hK₁, hreal⟩ := hkin k hk (by omega)
  have htIn : T'.tIn k ≤ ts := (hle_tk (k - 1) (by omega)).trans hts.1
  obtain ⟨-, huL, -⟩ := chain_jets_aux_realised T' k ⟨htIn, hts.2⟩ (T'.N (k - 1)) R₁ hK₁ hreal R hK
  obtain ⟨-, -, hP', hN', hAflat', -⟩ := hsc k le_rfl
  have hβ : 0 < (T'.P k).β := (T'.P k).β_pos
  have hβle : (T'.P k).β ≤ 1 / 80 := (T'.P k).β_le
  have hNi : T'.N k = (T'.P k).N := by simp [TowerData.N, hk0]
  have hNpos : 0 < T'.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T' k
  have hNst : NStar (T'.P k).β ≤ (T'.P k).N := by rw [← hNi, hP', hN']; exact hD.thr k hk le_rfl
  have hspec := hD.cross (T'.P k) hβ hNst R K (T'.N (k - 1)) hG hS4 hAmp
    ts (show ts ∈ Icc (T'.bg k ts).tIn (T'.bg k ts).τ from ⟨htIn, le_rfl⟩)
  have hX : Analysis.Poly.eval (R.Xt ts) = T'.X k ts := by
    funext x; exact hK.X_eq ts ⟨htIn, le_rfl⟩ x
  have hxiN : Layer.xiN R.Xt ts = T'.xiN k ts := by
    rw [TowerData.xiN, ite_eq_right hk0, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hxi : R.xi (T'.P k).N ts = T'.xi k ts := by
    change (T'.P k).N • Layer.xiN R.Xt ts = T'.N k • T'.xiN k ts
    rw [hxiN, hNi]
  rw [← huL, hxi] at hspec
  unfold TowerData.LeverCross
  refine hspec.trans ?_
  have hgrowth : R.growth ts = T'.growth k ts := by
    change R.Rhat ts (T'.tIn k) (e 0) 0 = T'.Rhat k ts (T'.tIn k) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn k) ⟨le_rfl, htIn⟩ ts ⟨htIn, le_rfl⟩]
  obtain ⟨hg0, hg2⟩ := hAmp ts (show ts ∈ Icc (T'.bg k ts).tIn (T'.bg k ts).τ from ⟨htIn, le_rfl⟩)
  rw [hgrowth] at hg0 hg2
  rw [hgrowth]
  have hseed : 0 < (T'.P k).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hθle : |T'.growth k ts * (T'.P k).thetaSeed| ≤ 2 * (T'.P k).thetaPark := by
    rw [abs_of_nonneg (mul_nonneg hg0 hseed.le)]; exact hg2
  have hAf : 4 * T'.N k ^ (T'.P k).β ≤ T'.Aflat k := by
    rw [hAflat', hN', hP']
    have h := chain_jets_aux_aflat Cg T k hD.state hD.built k hk le_rfl
    nlinarith [Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T k).le (T.P k).β]
  have hAf1 : 1 ≤ T'.Aflat k := by
    have hN1 : 1 ≤ T'.N k := by
      rw [hNi]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
    have : 1 ≤ T'.N k ^ (T'.P k).β := Real.one_le_rpow hN1 hβ.le
    linarith
  have hgauge : (T'.P k).gauge (Cg (T'.P k).β) = T'.gaugeJ Cg k := by
    unfold LayerParams.gauge TowerData.gaugeJ; rw [hNi]
  have hA4 : 1 ≤ (T'.bg k ts).Aflat ∧ (T'.bg k ts).Aflat ≤ T'.gaugeJ Cg k := by
    rw [← hgauge]; exact hG.Aflat
  obtain ⟨hc1, -⟩ := chain_jets_aux_cmp (θ := T'.growth k ts * (T'.P k).thetaSeed) hD.kpos hA4
      hNpos hAf hAf1 hθle
    (by rw [hNi]; rfl : (T'.P k).thetaPark = T'.N k ^ (-1 + (T'.P k).β))
  have hc1' : (T'.bg k ts).nu κ (T'.N k) * |T'.growth k ts * (T'.P k).thetaSeed| ≤
      T'.N k ^ ((T'.P k).β / 2) * T'.gaugeJ Cg k * T'.sigmaFlat k := by
    unfold Background.nu TowerData.sigmaFlat; exact hc1
  rw [abs_of_nonneg (mul_nonneg hg0 hseed.le)] at hc1'
  have hNe : Real.exp 1 ≤ T'.N k := by rw [hNi]; exact hG.N_ge
  have hN1 : 1 ≤ T'.N k := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog1 : 1 ≤ Real.log (T'.N k) := by
    rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hgJ : T'.gaugeJ Cg k ≤ T'.gaugeJ Cε k := by
    unfold TowerData.gaugeJ
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (hD.ceps _)
  have hgJ0 : 0 ≤ T'.gaugeJ Cg k := by
    unfold TowerData.gaugeJ; exact Real.rpow_nonneg (by linarith) _
  have hσ0 : 0 ≤ T'.sigmaFlat k := Real.sqrt_nonneg _
  have hpow : T'.N k ^ (-(1 - 2 * (T'.P k).β)) * T'.N k ^ ((T'.P k).β / 2) ≤
      T'.N k ^ (-(3 * (T'.P k).β / 2)) * T'.N k ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hε : T'.epsJ Cε k = T'.N k ^ (-(3 * (T'.P k).β / 2)) * T'.gaugeJ Cε k := by
    unfold TowerData.epsJ; rw [ite_eq_right hk0]
  rw [hε, ← hNi]
  calc T'.N k ^ (-(1 - 2 * (T'.P k).β)) * ((T'.bg k ts).nu κ (T'.N k) *
      (T'.growth k ts * (T'.P k).thetaSeed))
      ≤ T'.N k ^ (-(1 - 2 * (T'.P k).β)) *
        (T'.N k ^ ((T'.P k).β / 2) * T'.gaugeJ Cg k * T'.sigmaFlat k) :=
        mul_le_mul_of_nonneg_left hc1' (Real.rpow_nonneg hNpos.le _)
    _ = (T'.N k ^ (-(1 - 2 * (T'.P k).β)) * T'.N k ^ ((T'.P k).β / 2)) *
        (T'.gaugeJ Cg k * T'.sigmaFlat k) := by ring
    _ ≤ (T'.N k ^ (-(3 * (T'.P k).β / 2)) * T'.N k ^ (-(1 / 2 : ℝ))) *
        (T'.gaugeJ Cε k * T'.sigmaFlat k) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_right hgJ hσ0) (mul_nonneg hgJ0 hσ0) (by positivity)
    _ = T'.N k ^ (-(3 * (T'.P k).β / 2)) * T'.gaugeJ Cε k * T'.sigmaFlat k * T'.N k ^
        (-(1 / 2 : ℝ)) := by ring

set_option maxHeartbeats 400000 in
-- 229501 heartbeats: 3 `positivity`, 3 `linarith`, 1 `nlinarith`; 111-line proof, 19-line statement
/-- The rate of the child's slope on the free window: the older shear times a bracket near `1` plus
a small remainder, with the older vorticity at least `2.1199 sigmaFlat (k - 1)`. -/
theorem chain_drive_window_aux_core {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (ht : t ∈ Ioo (T.t k) (min ts (T'.manStart (k + 1)))) (hξ0 : 0 < T'.xiN (k + 1) t 0)
    (Z : ℝ) (hZ1 : 1 ≤ Z) (hzZ : |T'.childZ k t| ≤ Z) :
    ∃ br R : ℝ,
      ((-(ContinuousLinearMap.adjoint ((T'.bg (k + 1) ts).D t) (T'.xiN (k + 1) t))) 1 *
        T'.xiN (k + 1) t 0 -
        T'.xiN (k + 1) t 1 *
          (-(ContinuousLinearMap.adjoint ((T'.bg (k + 1) ts).D t) (T'.xiN (k + 1) t))) 0) /
        (T'.xiN (k + 1) t 0) ^ 2 = T'.Omega (k - 1) t * br + R ∧
      1 - 2 * (0.00312 : ℝ) ^ 2 - 2 * 0.00312 * Z ≤ br ∧ br ≤ 1 + 2 * 0.00312 ∧
      |R| ≤ ((1 + Z) * 2.904e-5 + (2 + 2 * Z) * 2.71e-8 + (1 + Z) ^ 2 * 1e-5) *
          T'.sigmaFlat (k - 1) ∧
      2.1199 * T'.sigmaFlat (k - 1) ≤ T'.Omega (k - 1) t ∧ 0 ≤ T'.sigmaFlat (k - 1) := by
  obtain ⟨_, hk, _, _, _, htst, _, _, _, _, hsumσ, hεk, hψk, _, hσpos, hεold, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have htI : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))) := Ioo_subset_Icc_self ht
  obtain ⟨-, hvert, hy, hsplit, _, hEk', hErr, ⟨-, hΩlo⟩, hΩold, hτ, ⟨hv1, hv0⟩, hz1, -, hz'⟩ :=
    chain_drive_window_aux_facts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t htI
  obtain ⟨-, hΩk0, -⟩ := chain_drive_window_aux_shear NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec t htI
  have hEk := hEk' hΩk0
  have hz := hz' hξ0
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hlaw :=
    hrun.2.2.2.2.2.2.2.2.1 t ⟨ht.1.le, le_min ((le_trans ht.2.le (min_le_left _ _)).trans htst)
    (le_trans ht.2.le (min_le_right _ _))⟩
  have htint : t ∈ Ioo (T.t k) (min t₁ (T'.manStart (k + 1))) :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_min htst le_rfl)⟩
  have hhold :=
    (WindowKit.child_sweep_band_aux_hold T' k (T.t k) (min t₁ (T'.manStart (k + 1))) t hlaw
        htint _ hy.ne' hvert).1
  have hZ0 : 0 ≤ Z := le_trans zero_le_one hZ1
  have hσ0 : 0 ≤ T'.sigmaFlat (k - 1) := hσpos.le
  obtain ⟨hm11, -, hm01, hm00, hm10⟩ := WindowKit.child_sweep_band_aux_DM_entries T' k t
  have hDc : (T'.bg (k + 1) ts).D t =
      TowerEstimates.TowerData.DM T' k t + (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) +
        fderiv ℝ (T'.uL k t) 0 := by
    cas
  have hhold' :
      ((TowerEstimates.TowerData.DM T' k t +
        (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t)) (e 0)) 1 = 0 := by
    cas
  obtain ⟨Rest, hq, hRest⟩ :=
    WindowKit.child_sweep_band_aux_abstract _ _ _ _ (T'.xiN (k + 1) t) (T'.childZ k t) Z
    (deriv T'.ψ t) _ _ _ _ _ hDc hhold' hz.symm hξ0.ne' hm11 hm01 hm00 hm10 hErr hEk hzZ hZ0
  have hmain : (∑ i' ∈ Finset.range k, T'.Omega i' t * (unitVec (T'.xi i' t)) 1 ^ 2) -
      (∑ i' ∈ Finset.range k, T'.Omega i' t * (unitVec (T'.xi i' t)) 0 ^ 2) -
      2 * T'.childZ k t * (∑ i' ∈ Finset.range k,
        T'.Omega i' t * ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1)) =
      ∑ i' ∈ Finset.range k, T'.Omega i' t *
        ((unitVec (T'.xi i' t)) 1 ^ 2 - (unitVec (T'.xi i' t)) 0 ^ 2 -
        2 * T'.childZ k t * ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  have hsplit_sum : ∀ f : ℕ → ℝ, ∑ i' ∈ Finset.range k, f i' = (∑ i' ∈ Finset.range (k - 1), f i') +
      f (k - 1) := by
    intro f
    conv_lhs => rw [← hk1]
    exact Finset.sum_range_succ _ _
  have hErsum : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i' ≤
      2.71e-8 * T'.sigmaFlat (k - 1) := by
    have h1 : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i' ≤
        ∑ i' ∈ Finset.range k, 2.7e-8 * T'.sigmaFlat i' :=
      Finset.sum_le_sum fun i' hi' ↦
        mul_le_mul_of_nonneg_right (hεold i' (Finset.mem_range.1 hi')).2
        (Real.sqrt_nonneg _)
    calc ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i'
        ≤ ∑ i' ∈ Finset.range k, 2.7e-8 * T'.sigmaFlat i' := h1
      _ = 2.7e-8 * ((∑ i' ∈ Finset.range (k - 1), T'.sigmaFlat i') + T'.sigmaFlat (k - 1)) := by
          rw [← Finset.mul_sum, hsplit_sum]
      _ ≤ 2.7e-8 * (1.1e-5 * T'.sigmaFlat (k - 1) + T'.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsumσ le_rfl) (by norm_num)
      _ ≤ 2.71e-8 * T'.sigmaFlat (k - 1) := by linarith
  have hdeep : |∑ i' ∈ Finset.range (k - 1), T'.Omega i' t * ((unitVec (T'.xi i' t)) 1 ^ 2 -
      (unitVec (T'.xi i' t)) 0 ^ 2 - 2 * T'.childZ k t *
        ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1))| ≤
      (1 + Z) * 2.904e-5 * T'.sigmaFlat (k - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i' ∈ Finset.range (k - 1), |T'.Omega i' t * ((unitVec (T'.xi i' t)) 1 ^ 2 -
        (unitVec (T'.xi i' t)) 0 ^ 2 - 2 * T'.childZ k t *
          ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1))| ≤
        2.64 * (1 + Z) * T'.sigmaFlat i' := by
      intro i' hi'
      have hi2 : i' + 2 ≤ k := by have := Finset.mem_range.1 hi'; omega
      rw [abs_mul]
      calc |T'.Omega i' t| * _ ≤ (2.64 * T'.sigmaFlat i') * (1 + Z) :=
            mul_le_mul (hΩold i' hi2) (WindowKit.child_sweep_band_aux_brbound _ _ _ Z
              (WindowKit.child_sweep_band_aux_unit_le _) hzZ) (abs_nonneg _)
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _ : 0 ≤ T'.sigmaFlat i'))
        _ = 2.64 * (1 + Z) * T'.sigmaFlat i' := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc 2.64 * (1 + Z) * ∑ i' ∈ Finset.range (k - 1), T'.sigmaFlat i'
        ≤ 2.64 * (1 + Z) * (1.1e-5 * T'.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left hsumσ (by positivity)
      _ = (1 + Z) * 2.904e-5 * T'.sigmaFlat (k - 1) := by ring
  have hzle1 : T'.childZ k t ≤ 1 := (hz1 (lt_of_lt_of_le ht.2 (min_le_right _ _))).le
  have hzge : -Z ≤ T'.childZ k t := by have := (abs_le.1 hzZ).1; linarith
  obtain ⟨hbr1, hbr2⟩ := WindowKit.child_sweep_band_aux_bracket (T'.tauTilt (k - 1) t)
      (T'.childZ k t) Z _ _ hτ.1 hτ.2 hZ0
    hzge hzle1 hv1 hv0
  refine ⟨(unitVec (T'.xi (k - 1) t)) 1 ^ 2 - (unitVec (T'.xi (k - 1) t)) 0 ^ 2 -
      2 * T'.childZ k t * ((unitVec (T'.xi (k - 1) t)) 0 * (unitVec (T'.xi (k - 1) t)) 1),
    (∑ i' ∈ Finset.range (k - 1), T'.Omega i' t * ((unitVec (T'.xi i' t)) 1 ^ 2 -
      (unitVec (T'.xi i' t)) 0 ^ 2 - 2 * T'.childZ k t *
        ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1))) + Rest,
    ?_, ?_, ?_, ?_, hΩlo, hσ0⟩
  · rw [hq, hmain, hsplit_sum]; ring
  · refine le_trans ?_ hbr1
    nlinarith [hτ.1, hτ.2, hZ0, mul_nonneg hτ.1 hZ0]
  · refine hbr2.trans ?_
    linarith [hτ.2]
  · refine (abs_add_le _ _).trans ?_
    have h2 : |Rest| ≤ (2 + 2 * Z) * (2.71e-8 * T'.sigmaFlat (k - 1)) + (1 + 2 * Z + Z ^ 2) *
        (1e-5 * T'.sigmaFlat (k - 1)) :=
      hRest.trans (add_le_add (mul_le_mul_of_nonneg_left hErsum (by positivity))
        (mul_le_mul_of_nonneg_left hεk (by positivity)))
    calc _ ≤ (1 + Z) * 2.904e-5 * T'.sigmaFlat (k - 1) +
          ((2 + 2 * Z) * (2.71e-8 * T'.sigmaFlat (k - 1)) + (1 + 2 * Z + Z ^ 2) *
            (1e-5 * T'.sigmaFlat (k - 1))) :=
          add_le_add hdeep h2
      _ = ((1 + Z) * 2.904e-5 + (2 + 2 * Z) * 2.71e-8 + (1 + Z) ^ 2 * 1e-5) *
          T'.sigmaFlat (k - 1) := by ring

end Tower
end BoussinesqBlowup
