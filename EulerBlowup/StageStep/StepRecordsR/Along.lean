/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.GrowingLayer
import EulerBlowup.StageStep.NextStage.Statement.Hypotheses
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.StepRecordsR.Suppliers
import CAS.CEGA

/-!
# The step facts along a run

The step facts hold along a partial run (`stepFactsR_along`), as do the growing facts
(`growingFactsR_along`), and the phase regime holds along the run (`phaseRegime_along`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer
open EulerBlowup.Ring.Evolution

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

set_option maxHeartbeats 400000 in
-- 276356 heartbeats: 13 `linarith`, 3 `nlinarith`, 5 `omega`; 113-line proof, 15-line statement
/-- The flat amplitude of the child layer along a partial run satisfies
`1 ≤ A_flat4(k + 1) ≤ P_{k+1}`, from the admissible next layer parameters. -/
theorem stepFactsR_suppliers_aux_Aflat4_child
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hpnβ : pn.β = βnext) (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
      T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
    (hcar : StageCarried Cn T T' k t₁) :
    1 ≤ T'.pl.Aflat4 (k + 1) ∧ T'.pl.Aflat4 (k + 1) ≤
      (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  have hκ : 0 < κc := hD.kpos
  have hA := hrun.1
  have hP : T'.pl.P (k + 1) = pn := sfR_book_aux_pn_eq _ K T T' k c pn t₁ hrun hpns
  have hNn : T'.pl.N (k + 1) = pn.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega), hP]
  have hrun' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext pn.Λ pn.aPrev
      t₁ := by rw [← hpnβ]; exact hrun
  obtain ⟨hAeq, h1, hup, -⟩ :=
    sfR_adapt_p15_aux_Aflat_child K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext pn.Λ
        pn.aPrev hD c T' t₁ hrun' hB' hcar
  have ht₁ : T.pl.t k ≤ t₁ := hrun.2.2.2.1
  have htIn' : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hA.pl.times k le_rfl).1
  have htIn : T.pl.tIn (k + 1) = T.pl.t k := by
    change T.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]
  have hA4eq : T'.pl.Aflat4 (k + 1) = T.pl.Aflat4 (k + 1) := by
    have hbg := Tower.bg_eq_of_agrees T.pl T'.pl k hA.pl (k + 1) le_rfl (by rw [htIn])
        (T.pl.tIn (k + 1)) (by rw [htIn])
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt; rw [htIn', ← htIn, hbg]
  rw [hA4eq, ← hAeq]
  refine ⟨h1, hup.trans ?_⟩
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hA hD.state
  have hthr : NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1) := by rw [hP, hNn]; exact hlam.1
  have hρ' : T'.pl.rho k = T.pl.rho k := by
    unfold Tower.TowerData.rho
    have hs := (TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono).1
    rw [(hs k le_rfl).2.2.2.2.1, (hs (k - 1) (Nat.sub_le k 1)).2.2.2.2.1]
  have hL507 : 5.07 * (T'.pl.P (k + 1)).β * T'.pl.rho k ^ (1 / 2 : ℝ) ≤
      Real.log (T'.pl.N (k + 1)) := by
    grind
  have hfrak := frakA_le_logN_pow K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD T'
      hS'.1 hB' hthr hL507
  rw [hP, hNn] at hfrak
  have hfrak' : T.pl.frakA k = T'.pl.frakA k := by
    unfold Tower.TowerData.frakA;
        rw [((TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono).1 k
          le_rfl).2.2.2.2.1]
  have hβk' : (T.pl.P k).β ≤ 1 / 80 := (hSR.beta_dyadic k k hk le_rfl le_rfl).2.1
  have hβ1 : pn.β ≤ 1 / 80 := by
    rcases hD.beta with h | h <;> rw [hpnβ, h] <;> linarith [(T.pl.P k).β_pos]
  set L := Real.log pn.N
  set β' := pn.β
  have hβ0 : 0 < β' := pn.β_pos
  have hNn1 : 1 < pn.N := by
    have h1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    linarith [hlam.2.2.2.1]
  have hlogk : 4 ≤ Real.log (T.pl.N k) := hlogN4 k hk le_rfl
  have hL8 : 8 ≤ L := by linarith [hlam.2.1]
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨-, habsCn⟩ := sfR_adapt_aux_absChild K hD pn hpnβ hlam.1
  have hPn1 : 1 ≤ pn.gauge (Cn β') := by
    have hCn : 0 ≤ Cn β' := by
      have h1 := hD.cg _ hβ0 hβ1; have h2 : (0 : ℝ) < 8 / β' := by positivity
      linarith [hD.cn β']
    unfold LayerParams.gauge; exact Real.one_le_rpow hL1 hCn
  obtain ⟨-, hβL⟩ := chainR_pde_layer_aux_aflat_beta_of_abs hNn1 hPn1 habsCn.abs5R_drift.2.2.2
  have hA0 : T.pl.base.A0 ≤ L := by
    have h1 := hD.basesmall.2.1
    have h2 : Real.log (T.pl.N 1) ≤ Real.log (T.pl.N k) := by
      rcases Nat.lt_or_ge 1 k with _ | hle
      · have step : ∀ n, 1 ≤ n → n + 1 ≤ k → Real.log (T.pl.N n) ≤
            Real.log (T.pl.N (n + 1)) := fun n hn hnk ↦ by
          have := (hSR.S7_gauge n hn hnk).2.2.2; linarith [hlogN4 n hn (by omega)]
        have : ∀ j, 1 ≤ j → j ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N j) := by
          intro j hj hjk
          induction j with
          | zero => omega
          | succ n ih =>
            rcases Nat.eq_zero_or_pos n with h0 | hn
            · subst h0; exact le_rfl
            · exact (ih hn (by omega)).trans (step n hn hjk)
        exact this k hk le_rfl
      · have : k = 1 := by omega
        subst this; exact le_rfl
    linarith [hlam.2.1]
  have hκA0 : κc * T.pl.base.A0 = 1e5 := hD.base.normalisation
  have hA0pos : 0 < T.pl.base.A0 := by
    by_contra h; push Not at h
    have : κc * T.pl.base.A0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le h
    linarith
  have hAf : T.pl.Aflat k = T.pl.frakA k * T.pl.base.A0 / 1e5 := by
    unfold Tower.TowerData.frakA
    rw [show κc * T.pl.Aflat k * T.pl.base.A0 / 1e5 =
        T.pl.Aflat k * (κc * T.pl.base.A0) / 1e5 by ring, hκA0]; ring
  have hfrakT : T.pl.frakA k ≤ (L / (5 * β')) ^ (3.1 : ℝ) := by rw [hfrak']; exact hfrak
  have hx : L / (5 * β') ≤ L ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hx0 : 0 ≤ L / (5 * β') := by positivity
  have h62 : (L / (5 * β')) ^ (3.1 : ℝ) ≤ L ^ (6.2 : ℝ) := by
    calc (L / (5 * β')) ^ (3.1 : ℝ) ≤ (L ^ 2) ^ (3.1 : ℝ) := Real.rpow_le_rpow hx0 hx (by norm_num)
      _ = L ^ (6.2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hL72 : L ^ (6.2 : ℝ) * L = L ^ (7.2 : ℝ) := by
    rw [show (7.2 : ℝ) = 6.2 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have hCr : (7.2 : ℝ) ≤ Cr β' := by
    have h1 := hD.cg _ hβ0 hβ1
    have h2 : (640 : ℝ) ≤ 8 / β' := by rw [le_div_iff₀ hβ0]; nlinarith
    linarith
  have hgauge : L ^ (7.2 : ℝ) ≤ pn.gauge (Cr β') := by
    unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hL1 hCr
  rw [hP]
  calc 1.1 * T.pl.Aflat k = 1.1 * (T.pl.frakA k * T.pl.base.A0 / 1e5) := by rw [hAf]
    _ ≤ 1.1 * ((L / (5 * β')) ^ (3.1 : ℝ) * L / 1e5) := by
        gcongr
    _ ≤ 1.1 * (L ^ (6.2 : ℝ) * L / 1e5) := by gcongr
    _ = (1.1 / 1e5) * L ^ (7.2 : ℝ) := by rw [← hL72]; ring
    _ ≤ L ^ (7.2 : ℝ) := by
        have : 0 ≤ L ^ (7.2 : ℝ) := Real.rpow_nonneg (by linarith) _
        nlinarith
    _ ≤ pn.gauge (Cr β') := hgauge

/-- From the frame suppliers, the step facts at the start `t_k` of the stage and, for every later
time and every gain `Λ' ≤ Λ` with admissible parameters, the frame step facts along the run. -/
private theorem stepFactsR_along_aux_of_suppliers_frame (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (NStar Cr Cn Cε En : ℝ → ℝ) (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ)
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (pn : LayerParams) (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (c : Tower.ControlMember Tower.flatScheme) (ΓOf : ℝ → Evolution.StepConsts k)
    (hU : StepConstsUniformR k ΓOf)
    (hA : ∀ (T' : TowerData g κc Pr) (t₁ Te : ℝ), T.pl.t k < t₁ →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
        T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
        (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₁ → t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFacts K χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
          Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
          Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₁ (ΓOf Te))
    (hB : ∀ (T' : TowerData g κc Pr) (Te : ℝ),
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
          (T.pl.t k) → T'.BaseOKRing Cn b →
        T'.RunRegular k (T.pl.t k) →
        (∀ v ∈ Icc 0 (T.pl.t k), |deriv T'.pl.ψ v| ≤ 1) →
        (StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k (T.pl.t k) ∧
          StageCarried Cn T T' k (T.pl.t k)) →
        T.pl.t k + (ΓOf Te).r ≤ Te →
        Evolution.StepFacts K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
          Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
          Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te))
    (hC : ∀ (T' : TowerData g κc Pr) (t₁ Te Λ' : ℝ), T.pl.t k < t₁ → Λ' ≤ pn.Λ →
        (NStar pn.β ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.sigmaFlat k ≤ ({ pn with Λ := Λ' } : LayerParams).N ^ (pn.β / 4) ∧
          Real.exp 1 ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.N k ≤ (Real.log ({ pn with Λ := Λ' } : LayerParams).N / (2 * pn.β)) ^
            (4 / (T.pl.P k).β) ∧ 5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
            Real.log ({ pn with Λ := Λ' } : LayerParams).N) →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁ →
        T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
        (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₁ → t₁ ≤ T'.pl.ofSlow k (8 / 5) → t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₁ (ΓOf Te)) :
    ∃ Γ : Evolution.StepConsts k, (∀ (T' : TowerData g κc Pr) (t₀ : ℝ), T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₀ →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ ∧
      Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ) ∧
      (∀ (T' : TowerData g κc Pr) (t₀ Λ' : ℝ), T.pl.t k < t₀ → Λ' ≤ pn.Λ →
        (NStar pn.β ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.sigmaFlat k ≤ ({ pn with Λ := Λ' } : LayerParams).N ^ (pn.β / 4) ∧
          Real.exp 1 ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.N k ≤ (Real.log ({ pn with Λ := Λ' } : LayerParams).N / (2 * pn.β)) ^
            (4 / (T.pl.P k).β) ∧ 5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
            Real.log ({ pn with Λ := Λ' } : LayerParams).N) →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₀ →
        T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
        (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₀ → t₀ ≤ T'.pl.ofSlow k (8 / 5) →
        Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₀ Γ) := by
  have hk : 1 ≤ k := hSR.hk
  have hmono' : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k :=
    sfR_book_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
  have htk : 0 < T.pl.t k := by
    have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hSR.t_zero] at this
  have h0 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; rw [Nat.sub_self, hSR.t_zero]
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hAf : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  set ϖlo : ℝ := T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) *
    Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) with hϖlo
  have hϖlo0 : 0 < ϖlo := by positivity
  set B : ℝ := 1.09 / T.pl.sigmaFlat (k - 1) + 3.7 / ϖlo with hBdef
  set Te : ℝ := T.pl.t k + B + 1 with hTe
  have hr1 : (ΓOf Te).r ≤ 1 := (hU.2 Te).2.1
  refine ⟨ΓOf Te, fun T' t₀ hkt hrun hB' hreg hψ1 hrc hκC hnl ↦
      ?_, fun T' t₀ Λ' hlt hΛle hlam' hrun hB' hreg hψ1 hrc hκC hnl h85 ↦ ?_⟩
  swap
  · set pn' : LayerParams := { pn with Λ := Λ' }
    have hrun' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn'.β pn'.Λ
        pn'.aPrev t₀ := hrun
    have hpns' : pn'.steer = T.pl.steerSched (k + 1) := hpns
    have hpa' : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn'.aPrev ∧
        pn'.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) := hpa
    have ht := stepFactsR_suppliers_aux_tlen K hK χ₀ hχ η Cr Cn Cε En b hSR hκ pn' hpns' hpa' c
        hlt hrun' hrc hnl
    have hvl : sfRVarpiLo T k pn' = ϖlo := by rw [hϖlo]; unfold sfRVarpiLo; rw [hpns']
    rw [hvl] at ht
    exact hC T' t₀ Te Λ' hlt hΛle hlam' hrun hB' hreg hψ1 hrc hκC hnl h85
        (by linarith [ht, hr1, hTe, hBdef])
  rcases hkt.eq_or_lt with heq | hlt
  · subst heq
    have hB0 : 0 ≤ B := by
      rw [hBdef]; exact add_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (div_nonneg (by norm_num) hϖlo0.le)
    exact hB T' Te hrun hB' hreg hψ1 (hrc _ ⟨le_rfl, le_rfl⟩) (by linarith [hr1, hTe])
  have htkm : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have hsm : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₀) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiffAt : ∀ u, T.pl.t k < u → u < t₀ → DifferentiableAt ℝ T'.pl.ψ u := fun u hu hut ↦
    (hsm.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (htk.trans hu) hut)
  obtain ⟨⟨_, _⟩, hψlo, hψhi⟩ := sfR_book_aux_psi_box hSR hκ _ K pn hrun hpns hpa
    (psiLo := 0) (psiHi := 1) (by positivity)
      ((sfR_book_aux_psiHi_09 hk hSR hκ).trans (by norm_num))
  have hψpos : 0 < T'.pl.psi0 (k + 1) := lt_of_lt_of_le (by positivity) hψlo
  have hψsmall : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψhi.trans (sfR_book_aux_psiHi_exp hk hSR hκ)
  have hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hdich : ∀ t' ∈ Ico (T'.pl.manStart (k + 1)) t₀, 0 < T'.pl.varpiS k →
      (∀ s' ∈ Icc 0 (T'.pl.slow k t'),
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t') := by
    intro t' ht' hϖ
    have hlt' : T.pl.t k < t' := lt_of_lt_of_le htkm ht'.1
    have hrun' := Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c t₀ t' hrun hmono' h0
        ⟨hlt'.le, ht'.2.le⟩ (hdiffAt t' hlt' ht'.2)
    exact Evolution.cross_dichotomy K hK χ₀ hχ η T T' b k hk pn c t' hrun' hmono hψpos hψ' hϖ t'
        ⟨ht'.1, le_rfl⟩
      (fun t'' ht'' ↦
        (Tower.stepFacts_suppliers_aux_sd_level
          (hrc t'' ⟨ht''.1, ht''.2.trans ht'.2.le⟩).1.2.1).ne')
  have hϖ : T'.pl.manStart (k + 1) < t₀ → ϖlo ≤ T'.pl.varpiS k := by
    intro hms
    have hAflat' : T'.pl.Aflat k = T.pl.Aflat k :=
      ((TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono).1 k
        le_rfl).2.2.2.2.1
    have hAw := sfR_rec_aux_Awindow (hrc _ ⟨htkm.le, hms.le⟩).1 (T'.pl.manStart (k + 1))
        ⟨htkm.le, le_rfl⟩
    exact (sfR_book_aux_varpi hSR hκ hψlo hψhi hAflat' hAw (varpiLo := ϖlo)
      (varpiHi := T.pl.steerSched (k + 1) * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^
        (-(1 / 3 : ℝ)) *
        Real.sqrt (κc * (Real.exp 0.123 * T.pl.Aflat k))) le_rfl le_rfl).1
  have hap :=
    (sfR_rec_aux_apriori hk c t₀ ϖlo hϖlo0 hkt htkm (fun s hs ↦
        (hrc s ⟨hs.1, hs.2.le⟩).1.2.1) hnl hϖ hdich).1
  exact hA T' t₀ Te hlt hrun hB' hreg hψ1 hrc hκC hnl (by linarith [hap, hr1, hTe, hBdef])

/-- The step facts hold along a partial run: at every time `t₀` of a regular run with `|ψ'| ≤ 1`,
the stage records, carried bounds and `|κ_C| ≤ 2κ_c`, that has not landed before `t₀`, the local
step facts and the pre- and post-conditions of the local step hold, and for smaller gains with
admissible parameters the frame step facts hold. -/
theorem stepFactsR_along
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (CM : ℕ → ℝ)
    (hCM : ∀ M : ℕ, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ Metric.ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hnondeg : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 m →
      1 ≤ (T'.pl.P m).M ∧ 8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell ≤ 1 ∧
      (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
        (2 * CM (T'.pl.P m).M * (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
          (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell)) ≤ 1 / 32)
    (habs14 : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      32 * Real.log (1 / (T'.pl.P m).β) + 80 ≤ (T'.pl.P m).β * Real.log (T'.pl.N m))
    (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 →
          NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2) (henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
          T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed)
    (pn : LayerParams) (hpnβ : pn.β = βnext) (hpnΛ : pn.Λ = Λnext)
          (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
          pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
          T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
      T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
          5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
    (c : Tower.ControlMember Tower.flatScheme) :
    ∃ Γ : Evolution.StepConsts k, (∀ (T' : TowerData g κc Pr) (t₀ : ℝ), T.pl.t k ≤ t₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
          s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₀ →
      Evolution.StepFacts K χ₀ hχ T T' b k pn c t₀ Γ ∧
          Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₀ Γ ∧
          Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₀ Γ) ∧
      (∀ (T' : TowerData g κc Pr) (t₀ Λ' : ℝ), T.pl.t k < t₀ → Λ' ≤ pn.Λ →
        (NStar pn.β ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.sigmaFlat k ≤ ({ pn with Λ := Λ' } : LayerParams).N ^ (pn.β / 4) ∧
          Real.exp 1 ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.N k ≤ (Real.log ({ pn with Λ := Λ' } : LayerParams).N / (2 * pn.β)) ^
            (4 / (T.pl.P k).β) ∧ 5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
            Real.log ({ pn with Λ := Λ' } : LayerParams).N) →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₀ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
        (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₀ → t₀ ≤ T'.pl.ofSlow k (8 / 5) →
        Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₀ Γ) := by
  obtain ⟨ΓOf, hU, hA, hB, hC⟩ :=
    stepFactsR_suppliers K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k βnext Λnext
    hD hNR hηb CM hCM hnondeg habs14 hhalf henf hthrEn hlogN4 hKfix pn hpnβ hpnΛ hpns hpa hlam
      c.D c.D c.lo c.le
  exact stepFactsR_along_aux_of_suppliers_frame K hK χ₀ hχ η NStar Cr Cn Cε En b T k hD.state.1
      hD.kpos pn hpns hpa c ΓOf hU
    (fun T' t₁ Te ↦ hA c T' t₁ Te le_rfl le_rfl) (fun T' Te ↦ hB c T' Te le_rfl le_rfl)
      (fun T' t₁ Te Λ' ↦ hC c T' t₁ Te Λ' le_rfl le_rfl)

/-- The `H1m` bound of layer `m` at time `t'` implies the same bound at any earlier time `s`. -/
private theorem growingFactsR_along_s_asm_4_aux_H1m_mono {κ : ℝ} {Pr' : Profiles}
    (T₀ : BoussinesqBlowup.Tower.TowerData κ Pr')
    (m : ℕ) (C s t' : ℝ)
    (hst : s ≤ t') (h : T₀.H1m m C t') : T₀.H1m m C s := by
  unfold Tower.TowerData.H1m at h ⊢
  exact fun a ha u hu ↦ h a ⟨ha.1, ha.2.trans hst⟩ u ⟨hu.1, hu.2.trans hst⟩

/-- The `H2m` bound of layer `m` at time `t'` implies the same bound at any earlier time `s`. -/
private theorem growingFactsR_along_s_asm_4_aux_H2m_mono {κ : ℝ} {Pr' : Profiles}
    (T₀ : BoussinesqBlowup.Tower.TowerData κ Pr')
    (m : ℕ) (s t' : ℝ)
    (hst : s ≤ t') (h : T₀.H2m m t') : T₀.H2m m s := by
  unfold Tower.TowerData.H2m at h ⊢
  exact ⟨fun a ha u hu ↦ h.1 a ⟨ha.1, ha.2.trans hst⟩ u ⟨hu.1, hu.2.trans hst⟩, fun u hu ↦
      h.2 u ⟨hu.1, hu.2.trans hst⟩⟩

/-- The growing facts along a run: at every time `w` after `t_k` with carried bounds and PDE, size,
jet and `H2` records, the layer proposition `layerPropOn` holds for layer `k + 1` with both gauge
exponents `Cr` and `Cn`. -/
theorem growingFactsR_along
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hthr4n : ∀ (β N : ℝ), 0 < β → β ≤ 1 / 80 → NStar β ≤ N → thr4RingOf g K hK Pr Cn χ₀ hχ β ≤ N)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (pn : LayerParams) (hpnβ : pn.β = βnext)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
      T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlen : t₁ - T.pl.t k ≤ 2)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hmuS : ∀ w ∈ Ioc (T.pl.t k) t₁, ∫ t in (T'.nbg (k + 1) w).tIn..(T'.nbg (k + 1) w).τ,
      |(T'.nbg (k + 1) w).mu t| ≤ 1e-7)
    (hthrκ : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
          T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
            T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hAflat : 1 ≤ T'.pl.Aflat4 (k + 1) ∧ T'.pl.Aflat4 (k + 1) ≤
      (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β))
    (hphase : ∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
      ∀ s ∈ Icc (T.pl.t k) t₁,
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
          (T'.pl.P (k + 1)).gammaStar CX
          ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell))
    (hAmpWin : ∀ u ∈ Icc (T.pl.t k) t₁, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
      32 * (T'.pl.P (k + 1)).thetaPark)
    (hgrowthPos : ∀ u ∈ Icc (T.pl.t k) t₁, 0 < T'.pl.growth (k + 1) u) :
    (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k w) := by
  classical
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hAgree, hβeq, hsteq, htk1, -, -, hΛeq, haPeq, -, -, -, -,
      _, -, -, -, -, -, _, -⟩ := id hrun
  have htmono : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have ht0D : 0 ≤ T.pl.tIn 1 := by
    have h1 : T.pl.tIn 1 = T.pl.t 0 := by unfold Tower.TowerData.tIn; simp
    rw [h1, hSR.t_zero]
  have hsc := (TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAgree.pl hSR.t_mono).1
  have hNeq : (T'.pl.P (k + 1)).N = pn.N := by
    unfold Layer.LayerParams.N Layer.LayerParams.m0; rw [hβeq, hΛeq, hpnβ]
  have hσk : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := (hsc k le_rfl).2.2.2.2.2.2.2.1
  have hlamT : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N) := by
    grind
  have hNk1 : T'.pl.N (k + 1) = pn.N := by cas
  have hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) := by grind
  have hCrpos : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 < Cr β := fun β h0 h1 ↦ by
    have h := hD.cg β h0 h1
    have : 0 < 8 / β := by positivity
    linarith
  have hthr4 : ∀ (β N : ℝ), 0 < β → β ≤ 1 / 80 → NStar β ≤ N →
      thr4RingOf g K hK Pr Cr χ₀ hχ β ≤ N :=
    fun β N h0 h1 hN ↦
      (nstarRing_spec _ Cr Kc _ _ h0 h1 (hCrpos β h0 h1) ((hD.ndom β h0 h1).1.trans hN)).1
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hsteq, haPeq]
  have hrun' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext pn.Λ pn.aPrev
      t₁ := hpnβ ▸ hrun
  have hpsi0 := psi0_next_facts (aPrevNext := pn.aPrev) (hD := hD) (T' := T')
    (hlam := hlamT) (hpa := hpa) (hCr := hD.cg) (hψpin := hψpin)
  have hsq := psi0_sq_facts (aPrevNext := pn.aPrev) (hD := hD) (T' := T')
    (hlam := hlamT) (hpa := hpa) (hCr := hD.cg) (hψpin := hψpin)
  have hrestrict : ∀ t₁' ∈ Icc (T.pl.t k) t₁, DifferentiableAt ℝ T'.pl.ψ t₁' →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁' :=
    fun t₁' ht hd ↦ Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c t₁ t₁' hrun
      htmono ht0D ht hd
  intro w hw hlt0 hcarW hrecW
  have hlt1 : T.pl.t k < t₁ := hlt0.trans_le hw.2
  have hH1c : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
      ∀ s ∈ Icc (T.pl.t k) t₁, T'.pl.H1m (k + 1) C s := by
    have hψ0 : 0 < (T'.pl.P (k + 1)).psi0 := hpsi0.1
    refine ⟨1000 / T'.pl.psi0 (k + 1) ^ 2,
        by have : 0 < T'.pl.psi0 (k + 1) := hpsi0.1; positivity, ?_, fun s hs ↦ ?_⟩
    · have h := hsq.2.2
      have : T'.pl.psi0 (k + 1) = (T'.pl.P (k + 1)).psi0 := rfl
      rw [this]
      have hrew : 2 * (1000 / (T'.pl.P (k + 1)).psi0 ^ 2) =
          2000 / (T'.pl.P (k + 1)).psi0 ^ 2 := by ring
      rw [hrew]; exact h
    · exact growingFactsR_along_s_asm_4_aux_H1m_mono T'.pl (k + 1) _ s t₁ hs.2
          ((hcar t₁ ⟨htk1, le_rfl⟩).2.2.2.2.2.2.2.2.2.1 hlt1)
  have hbuiltW : ∀ s ∈ Icc (T.pl.t k) w, ∀ j, 1 ≤ j → j ≤ k →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j s ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j s ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j s :=
    fun s hs j hj hjk ↦ ⟨((hrecW s hs).1 j hj hjk).1, ((hrecW s hs).1 j hj hjk).2,
      (hrecW s hs).2.1 j hj hjk⟩
  have hH2W : ∀ s ∈ Icc (T.pl.t k) w, T'.pl.H2m (k + 1) s := fun s hs ↦
    growingFactsR_along_s_asm_4_aux_H2m_mono T'.pl (k + 1) s w hs.2
      ((hcarW w ⟨hw.1, le_rfl⟩).2.2.2.2.2.2.2.2.1 hlt0)
  have hrestrict' : ∀ t₁' ∈ Icc (T.pl.t k) t₁, DifferentiableAt ℝ T'.pl.ψ t₁' →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext pn.Λ pn.aPrev t₁' :=
        fun t₁' ht hd ↦ hpnβ ▸ hrestrict t₁' ht hd
  have hgrow := fun (Cg : ℝ → ℝ) (hCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
      (hthr4g : ∀ (β N : ℝ), 0 < β → β ≤ 1 / 80 → NStar β ≤ N →
        thr4RingOf g K hK Pr Cg χ₀ hχ β ≤ N) ↦
    pdeR_growing_ring (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η) (NStar := NStar) (Cr := Cr)
      (Cd := Cd) (Cn := Cn) (Cε := Cε) (En := En)
      (Nrow := Nrow) (Kc := Kc) (b := b) (T := T) (k := k)
      (βnext := βnext) (Λnext := pn.Λ) (aPrevNext := pn.aPrev) (hD := hD) (c := c)
      (T' := T') (t₁ := t₁)
      (hrun := hrun') (hB' := hB') (hreg := hreg) (hrestrict := hrestrict') (hlam := hlamT)
      (hlogN4 := hlogN4') (hlen := hlen)
      (Cg := Cg) (hCg := hCg) (hthr4g := hthr4g) (hpsi0 := hpsi0) (hAflat := hAflat) (hmuS := hmuS)
      (hthrκ := hthrκ)
      (hH1c := hH1c) (hphase := hphase) (hampwin := hAmpWin) (hgrowth := hgrowthPos)
      w hw hlt0 hcarW hbuiltW hH2W
  exact ⟨hgrow Cr (fun _ _ _ ↦ le_rfl) hthr4, hgrow Cn (fun β _ _ ↦ hD.cn β) hthr4n⟩

/-- For a kinematic recipe of layer `m`, the normalised wave vector stays between `2^(-1/2)` and
`γ*` over its window. -/
private theorem phaseRegime_along_s_pr_1_aux_stretch_core (T' : TowerData g κc Pr) (m : ℕ)
    (hm : 1 ≤ m) (s : ℝ)
    (hH2 : T'.pl.H2m m s) (hψ0 : 0 < T'.pl.psi0 m)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m s)) (hKin : T'.IsKinOnRing m s R) :
    ∀ t ∈ Icc (T'.pl.tIn m) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧
    ‖R.xiN t‖ ≤ (T'.pl.P m).gammaStar := by
  intro t ht
  have hm0 : m ≠ 0 := by omega
  have hN : 0 < T'.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right hm0]; exact Real.exp_pos _
  obtain ⟨hlo, hhi⟩ := hH2.2 t ht
  have hxi : ‖T'.pl.xi m t‖ = T'.pl.N m * ‖R.xiN t‖ := by
    unfold Tower.TowerData.xi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN, hKin.xiN_eq t ht]
  rw [hxi] at hlo hhi
  have hψ : T'.pl.psi0 m = (T'.pl.P m).psi0 := rfl
  refine ⟨?_, ?_⟩
  · have h' : T'.pl.N m * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ T'.pl.N m * ‖R.xiN t‖ :=
      calc T'.pl.N m * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N m := mul_comm _ _
        _ ≤ _ := hlo
    exact le_of_mul_le_mul_left h' hN
  · have h1 : ‖R.xiN t‖ ≤ 6.5 / T'.pl.psi0 m := by
      have h' : T'.pl.N m * ‖R.xiN t‖ ≤ T'.pl.N m * (6.5 / T'.pl.psi0 m) :=
        calc T'.pl.N m * ‖R.xiN t‖ ≤ 6.5 * T'.pl.N m / T'.pl.psi0 m := hhi
          _ = T'.pl.N m * (6.5 / T'.pl.psi0 m) := by
            rw [mul_comm (6.5 : ℝ) (T'.pl.N m), mul_div_assoc]
      exact le_of_mul_le_mul_left h' hN
    refine h1.trans ?_
    change 6.5 / T'.pl.psi0 m ≤ 10 / (T'.pl.P m).psi0
    rw [← hψ]
    exact div_le_div_of_nonneg_right (by norm_num) hψ0.le

/-- Along a partial run, the normalised wave vectors of every kinematic recipe of layer `k + 1` stay
between `2^(-1/2)` and `γ*`. -/
private theorem phaseRegime_along_s_pr_1_aux_stretch (pde : PDEIface g κc Pr)
    (T' : TowerData g κc Pr)
    (c : Tower.ControlMember Tower.flatScheme) (βn Λn an t₁ : ℝ)
    (hrun : T.IsPartialRun pde K T' k c βn Λn an t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s) (hψ0 : 0 < T'.pl.psi0 (k + 1)) :
    ∀ s ∈ Icc (T.pl.t k) t₁, T.pl.t k < s →
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        ∀ t ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧
        ‖R.xiN t‖ ≤ (T'.pl.P (k + 1)).gammaStar := by
  intro s hs hks R hKin t ht
  have htIn1 : T'.pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel]; exact (hrun.1.pl.times k le_rfl).1
  have hH2 : T'.pl.H2m (k + 1) s := (hcar s hs).2.2.2.2.2.2.2.2.1 hks
  exact phaseRegime_along_s_pr_1_aux_stretch_core T' (k + 1) (by omega) s hH2 hψ0 R hKin t
      (by rw [htIn1]; exact ht)

/-- Taylor rows of the node background along a run: the `C^n` norms of its velocity, swirl and
vorticity on the ball of radius 2 are at most `((log N)^(C_t))^(n+1)` for all orders `n` the phase
regime needs. -/
private theorem phaseRegime_along_s_pr_1_aux_rows
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (pn : LayerParams) (hpnβ : pn.β = βnext)
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
      T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpre : ∀ s ∈ Icc (T.pl.t k) t₁, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageJets Cε T' k s)
    (Ct : ℝ → ℝ)
    (hCt : TaylorRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Ct Nrow) :
    ∀ s ∈ Ioc (T.pl.t k) t₁, ∀ u ∈ Icc (T'.pl.tIn (k + 1)) s,
      ∀ n ≤ (T'.pl.P (k + 1)).m0 + 2 + ((T'.pl.P (k + 1)).M + 1) * (2 * (T'.pl.P (k + 1)).M + 2),
        (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
          Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u)) n
            (fun x ↦ (T'.nbg (k + 1) s).U u x i) ≤
              ENNReal.ofReal ((Real.log (T'.pl.N (k + 1)) ^ Ct (T'.pl.P (k + 1)).β) ^ (n + 1))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2) n ((T'.nbg (k + 1) s).Th u) ≤
          ENNReal.ofReal ((Real.log (T'.pl.N (k + 1)) ^ Ct (T'.pl.P (k + 1)).β) ^ (n + 1)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u)) n
          ((T'.nbg (k + 1) s).Om u) ≤
          ENNReal.ofReal ((Real.log (T'.pl.N (k + 1)) ^ Ct (T'.pl.P (k + 1)).β) ^ (n + 1)) := by
  intro s hs
  have hs' : s ∈ Icc (T.pl.t k) t₁ := ⟨hs.1.le, hs.2⟩
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hAgree, hβeq, _, _, -, -, hΛeq, _, -, -, -, -, _, -, -, -, -, -, _, -⟩ := id hrun
  have hsc := (TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAgree.pl hSR.t_mono).1
  have hNeq : (T'.pl.P (k + 1)).N = pn.N := by
    unfold Layer.LayerParams.N Layer.LayerParams.m0; rw [hβeq, hΛeq, hpnβ]
  have hσk : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := (hsc k le_rfl).2.2.2.2.2.2.2.1
  have hlamT : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
        (4 / (T.pl.P k).β) := by
    grind
  have hNk1 : T'.pl.N (k + 1) = pn.N := by cas
  have hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) := by grind
  have hrun' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext pn.Λ pn.aPrev
      t₁ := hpnβ ▸ hrun
  have hbuilt : ∀ u ∈ Icc (T.pl.t k) s, ∀ j, 1 ≤ j → j ≤ k →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j u := by
    intro u hu j hj hjk
    have hP := hpre u ⟨hu.1, hu.2.trans hs.2⟩
    exact ⟨(hP.2.1 j hj hjk).1, (hP.2.1 j hj hjk).2, hP.2.2.1 j hj hjk⟩
  have hA := pdeR_growing_ring_s_pot_8_aux_rowAnte (hhyps := hD) (hrunP := hrun') (hbaseRun := hB')
      (hts_mem := hs')
    (hcarried := fun s' hs'' ↦ hcar s' ⟨hs''.1, hs''.2.trans hs.2⟩)
    (hlamAdm := hlamT) (hlogN4c := hlogN4')
    (hlower1 := fun j hj hjk ↦ hbuilt s ⟨hs.1.le, le_rfl⟩ j hj (le_of_lt hjk))
    (hkout := fun u hu ↦ hbuilt u hu k hk le_rfl)
  have h := hCt T' Cn k (k + 1) s hA
  intro u hu n hn
  exact h u hu n hn

/-- Clock facts of a partial run: layer `k + 1` is inserted at `t_k > 0`, `t_k ≤ t₁`, and the stage
time `t_k` is that of `T`. -/
private theorem phaseRegime_along_s_pr_2_aux_clocks
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁) :
    T'.pl.tIn (k + 1) = T.pl.t k ∧ 0 < T.pl.t k ∧ T.pl.t k ≤ t₁ ∧ T'.pl.t k = T.pl.t k := by
  have hSR := hD.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  refine ⟨by unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel, htk], ?_, hrun.2.2.2.1, htk⟩
  have h := hSR.t_mono (show 0 ≤ k by omega) (le_refl k) (by linarith [hD.hk] : 0 < k)
  rwa [hSR.t_zero] at h

/-- At every time of the run the node background of layer `k + 1` is well formed and its stretching
rate is continuous. -/
private theorem phaseRegime_along_s_pr_2_aux_wf
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hreg : T'.RunRegular k t₁) :
    ∀ s ∈ Ioc (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧
    ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.pl.tIn (k + 1)) s) := by
  intro s hs
  obtain ⟨htIn, htk0, -, -⟩ :=
    phaseRegime_along_s_pr_2_aux_clocks K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
        pn c T' t₁ hrun
  have hSR := hD.state.1
  rcases eq_or_lt_of_le hs.2 with h | h
  · subst h
    have hn := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c pn.β pn.Λ pn.aPrev s hrun hreg
        (k + 1) (by omega) le_rfl
      (by rw [htIn]; exact hs.1)
    exact ⟨hn.1, hn.2.1⟩
  · have hmono : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
    have h0 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; rw [Nat.sub_self, hSR.t_zero]
    have hsm : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdiff : DifferentiableAt ℝ T'.pl.ψ s :=
      (hsm.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (htk0.trans hs.1) h)
    have hrun' := Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c t₁ s hrun hmono h0
        ⟨hs.1.le, h.le⟩ hdiff
    have hreg' : T'.RunRegular k s := hreg.mono h.le
    have hn := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c pn.β pn.Λ pn.aPrev s hrun'
        hreg' (k + 1) (by omega) le_rfl
      (by rw [htIn]; exact hs.1)
    exact ⟨hn.1, hn.2.1⟩

/-- At the insertion time every recipe of layer `k + 1` starts from the phase datum of its
background: the phase vanishes at the node, `‖X_t‖ ≤ √2`, and for `M ≥ 1` its normalised wave vector
has length `√(1 + X_in²) ∈ [1, √2]`. -/
private theorem phaseRegime_along_s_pr_2_aux_datum
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
      R.Xt (T.pl.t k) = Layer.phaseDatum (T'.nbg (k + 1) s).toBackground (T'.pl.P (k + 1)).M ∧
      R.X (T.pl.t k) 0 = 0 ∧ ‖R.Xt (T.pl.t k)‖ ≤ Real.sqrt 2 ∧
      (1 ≤ (T'.pl.P (k + 1)).M →
        ‖R.xiN (T.pl.t k)‖ = Real.sqrt (1 + (T'.nbg (k + 1) s).Xin ^ 2) ∧ 1 ≤ ‖R.xiN (T.pl.t k)‖ ∧
        ‖R.xiN (T.pl.t k)‖ ≤ Real.sqrt 2) := by
  intro s _ R
  obtain ⟨htIn, -, -, -⟩ :=
    phaseRegime_along_s_pr_2_aux_clocks K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
        pn c T' t₁ hrun
  have htB : (T'.nbg (k + 1) s).toBackground.tIn = T.pl.t k := by rw [← htIn]; rfl
  have hdat : R.Xt (T.pl.t k) =
      Layer.phaseDatum (T'.nbg (k + 1) s).toBackground (T'.pl.P (k + 1)).M := by
    rw [← htB]; exact R.phase.datum
  have hXin : (T'.nbg (k + 1) s).toBackground.Xin = 0 ∨ (T'.nbg (k + 1) s).toBackground.Xin = 1 :=
    (T'.nbg (k + 1) s).toBackground.hXin
  have hsq1 : 1 ≤ Real.sqrt (1 + (T'.nbg (k + 1) s).toBackground.Xin ^ 2) := by cas
  have hsq2 : Real.sqrt (1 + (T'.nbg (k + 1) s).toBackground.Xin ^ 2) ≤ Real.sqrt 2 := by
    refine Real.sqrt_le_sqrt ?_
    rcases hXin with h | h <;> rw [h] <;> norm_num
  refine ⟨hdat, ?_, ?_, fun hM1 ↦ ?_⟩
  · change Analysis.Poly.eval (R.Xt (T.pl.t k)) 0 = 0
    rw [hdat, timeRows_X_node_aux_eval0
        (Layer.phaseDatum (T'.nbg (k + 1) s).toBackground (T'.pl.P (k + 1)).M)
      ⟨((0 : Fin ((T'.pl.P (k + 1)).M + 1)), (0 : Fin ((T'.pl.P (k + 1)).M + 1))), by simp⟩
        (by simp)]
    have hc : Layer.phaseDatum (T'.nbg (k + 1) s).toBackground (T'.pl.P (k + 1)).M
        ⟨((0 : Fin ((T'.pl.P (k + 1)).M + 1)), (0 : Fin ((T'.pl.P (k + 1)).M + 1))), by simp⟩ =
        (Analysis.jet (T'.pl.P (k + 1)).M
          (Analysis.linForm (T'.nbg (k + 1) s).toBackground.seedDir)).coeff
          0 0 := by
      rfl
    rw [hc, Analysis.jet_linForm]; simp
  · rw [hdat]
    by_cases hM1 : 1 ≤ (T'.pl.P (k + 1)).M
    · exact (Tower.stepFacts_suppliers_aux_phaseDatum_facts
          (T'.nbg (k + 1) s).toBackground _ hM1).1.trans hsq2
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun ij ↦ ?_
      have hc : Layer.phaseDatum (T'.nbg (k + 1) s).toBackground (T'.pl.P (k + 1)).M ij =
          (Analysis.jet (T'.pl.P (k + 1)).M
            (Analysis.linForm (T'.nbg (k + 1)
                s).toBackground.seedDir)).coeff ij.val.1 ij.val.2 := by
        unfold Layer.phaseDatum Analysis.Poly.coeff; rw [dite_eq_left ij.property]
      rw [hc, Analysis.jet_linForm]
      simp only [hM1, and_false, ite_false, norm_zero]
      exact Real.sqrt_nonneg _
  · obtain ⟨-, hlin, hsd⟩ := Tower.stepFacts_suppliers_aux_phaseDatum_facts
        (T'.nbg (k + 1) s).toBackground _ hM1
    have hxi : R.xiN (T.pl.t k) = (T'.nbg (k + 1) s).toBackground.seedDir := by
      change Analysis.Poly.linVec (R.Xt (T.pl.t k)) = _; rw [hdat, hlin]
    rw [hxi, hsd]; exact ⟨rfl, hsq1, hsq2⟩

/-- From Taylor rows with gauge `P`, every kinematic recipe of layer `k + 1` satisfies the ring
phase hypothesis `KinBoundsHypRing` with constant `(M + 1) P^(M+1)`. -/
private theorem phaseRegime_along_s_pr_2_aux_L43
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hreg : T'.RunRegular k t₁)
    (hlen : t₁ - T.pl.t k ≤ 2) (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpsi0 : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (P : ℝ) (hP : 1 ≤ P)
    (hrows : ∀ s ∈ Ioc (T.pl.t k) t₁, ∀ u ∈ Icc (T'.pl.tIn (k + 1)) s,
      ∀ n ≤ (T'.pl.P (k + 1)).m0 + 2 + ((T'.pl.P (k + 1)).M + 1) * (2 * (T'.pl.P (k + 1)).M + 2),
        (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
          Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u)) n
            (fun x ↦ (T'.nbg (k + 1) s).U u x i) ≤ ENNReal.ofReal (P ^ (n + 1))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2) n ((T'.nbg (k + 1) s).Th u) ≤
          ENNReal.ofReal (P ^ (n + 1)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u)) n
          ((T'.nbg (k + 1) s).Om u) ≤
          ENNReal.ofReal (P ^ (n + 1))) :
    ∀ s ∈ Ioc (T.pl.t k) t₁, ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
      T'.IsKinOnRing (k + 1) s R →
      Layer.KinBoundsHypRing R (T'.pl.P (k + 1)).gammaStar
        ((((T'.pl.P (k + 1)).M : ℝ) + 1) * P ^ ((T'.pl.P (k + 1)).M + 1)) 2 := by
  intro s hs R hKin
  obtain ⟨htIn, -, -, -⟩ :=
    phaseRegime_along_s_pr_2_aux_clocks K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
        pn c T' t₁ hrun
  have hwf :=
    (phaseRegime_along_s_pr_2_aux_wf K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD pn c
        T' t₁ hrun hreg s hs).1
  have hH2 : T'.pl.H2m (k + 1) s := (hcar s ⟨hs.1.le, hs.2⟩).2.2.2.2.2.2.2.2.1 hs.1
  have hdef : ∀ s' ∈ Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ,
      ∀ t ∈ Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ,
      ‖R.Phi t s'‖ ≤ (T'.pl.P (k + 1)).gammaStar := by
    intro s' hs' t ht
    rw [hKin.Phi_eq s' hs' t ht]
    have h := hH2.1 s' hs' t ht
    simpa [Layer.LayerParams.gammaStar, Tower.TowerData.psi0] using h
  have hγ : 1 ≤ (T'.pl.P (k + 1)).gammaStar := by
    have h1 : 0 < (T'.pl.P (k + 1)).psi0 := hpsi0.1
    have h2 : (T'.pl.P (k + 1)).psi0 ≤ 1 / 100 := hpsi0.2
    unfold Layer.LayerParams.gammaStar; rw [le_div_iff₀ h1]; linarith
  have hS0 : ∀ u ∈ Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ,
      (0 : R2) ∈ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u) := by
    intro u hu
    refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
    have hu' : u ∈ Icc (T'.pl.tIn (k + 1)) s := hu
    have hcl : max (min u s) (T'.pl.tIn (k + 1)) = u := by rw [min_eq_left hu'.2, max_eq_left hu'.1]
    have hxc : (T'.nbg (k + 1) s).xc u = T'.node (k + 1) u := by
      simp only [TowerData.nbg, hcl, sub_self, zero_smul, add_zero]
    have hn : ‖T'.node (k + 1) u‖ ≤ g.R₀ / 2 :=
      hreg.nodesOK (k + 1) le_rfl u ⟨hu'.1, hu'.2.trans hs.2⟩
    change 0 < g.radN ((T'.nbg (k + 1) s).xc u) 0
    unfold RingGeom.radN; rw [add_zero, hxc]
    exact (nbg_regular_along_run_s_cyl_7_aux_rad_pos g _ hn).1
  have hera : (T'.nbg (k + 1) s).τ - (T'.nbg (k + 1) s).tIn ≤ 2 := by
    change s - T'.pl.tIn (k + 1) ≤ 2; rw [htIn]; linarith [hs.2]
  have hMle : (T'.pl.P (k + 1)).M ≤ (T'.pl.P (k + 1)).m0 + 2 + ((T'.pl.P (k + 1)).M + 1) *
      (2 * (T'.pl.P (k + 1)).M + 2) := by
    nlinarith
  exact pdeR_row4_interval_form_s_asm_4_aux_L43_of_rows R _ P 2 hwf hdef hγ hP
    (fun u ↦ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u)) hS0
    (fun u hu n hn i ↦ (hrows s hs u hu n (hn.trans hMle)).1 i) hera

/-- At the insertion time every recipe of layer `k + 1` satisfies the phase hypothesis
`PhaseHypRing` for any `γ' ≥ √2` and any `C_X, ℓ' ≥ 0`. -/
private theorem phaseRegime_along_s_pr_2_aux_phaseHyp_datum
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
      1 ≤ (T'.pl.P (k + 1)).M → ∀ γ' CX ℓ' : ℝ, Real.sqrt 2 ≤ γ' → 0 ≤ CX → 0 ≤ ℓ' →
        Layer.PhaseHypRing (R.X (T.pl.t k)) (T'.pl.P (k + 1)).M γ' CX ℓ' := by
  intro s hs R hM1 γ' CX ℓ' hγ' hCX hℓ'
  obtain ⟨hdat, h0, -, hxi⟩ :=
    phaseRegime_along_s_pr_2_aux_datum K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD pn c
      T' t₁ hrun s hs R
  obtain ⟨-, hlo, hhi⟩ := hxi hM1
  have hcoef : ∀ ij : Analysis.Idx (T'.pl.P (k + 1)).M, (ij.val.1 : ℕ) + ij.val.2 ≠ 1 →
      R.Xt (T.pl.t k) ij = 0 := by
    intro ij hij
    rw [hdat]
    have hc : Layer.phaseDatum (T'.nbg (k + 1) s).toBackground (T'.pl.P (k + 1)).M ij =
        (Analysis.jet (T'.pl.P (k + 1)).M
          (Analysis.linForm (T'.nbg (k + 1) s).toBackground.seedDir)).coeff
          ij.val.1 ij.val.2 := by
      unfold Layer.phaseDatum Analysis.Poly.coeff; rw [dite_eq_left ij.property]
    rw [hc, Analysis.jet_linForm]
    split_ifs with h1 h2
    · exfalso; omega
    · exfalso; omega
    · rfl
  have hR0 : (fun x ↦ R.X (T.pl.t k) x - Analysis.taylorTrunc 1 (R.X (T.pl.t k)) x) =
      fun _ ↦ 0 := by
    funext x
    change Analysis.Poly.eval (R.Xt (T.pl.t k)) x -
        Analysis.taylorTrunc 1 (Analysis.Poly.eval (R.Xt (T.pl.t k))) x = 0
    rw [Layer.poly_eval_sub_taylorTrunc_one]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    split_ifs with h
    · rw [zero_mul]
    · rw [hcoef ij (by omega), zero_div, zero_mul]
  have hXeq : R.X (T.pl.t k) = Analysis.taylorTrunc 1 (R.X (T.pl.t k)) := by
    funext y; have := congrFun hR0 y; exact sub_eq_zero.mp this
  refine ⟨h0, ⟨R.Xt (T.pl.t k), fun x ↦ rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [Layer.gradSize_X_zero]
    exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) hlo
  · rw [Layer.gradSize_X_zero]; exact hhi.trans hγ'
  · intro j _
    rw [hR0]
    refine Analysis.cnormOn_le_of_forall fun w _ x _ ↦ ?_
    rw [Analysis.iterPartial_zero w, abs_zero]; positivity
  · intro x _
    have h1 : fderiv ℝ (R.X (T.pl.t k)) x = fderiv ℝ (R.X (T.pl.t k)) 0 := by
      conv_lhs => rw [hXeq]
      exact Layer.fderiv_taylorTrunc_one_poly (R.Xt (T.pl.t k)) x
    rw [h1, sub_self, norm_zero]; positivity

/-- Propagation of the phase hypothesis: from the datum and the `L43` hypothesis, every kinematic
recipe of layer `k + 1` satisfies `PhaseHypRing` with `γ*` and an explicit constant at every time of
the run. -/
private theorem phaseRegime_along_s_pr_2_aux_phaseHyp_along
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hreg : T'.RunRegular k t₁)
    (hlen : t₁ - T.pl.t k ≤ 2) (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpsi0 : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100) (hM : 1 ≤ (T'.pl.P (k + 1)).M)
    (hℓ : 0 < (T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell ∧
      (T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell ≤ 1)
    (P : ℝ) (hP : 1 ≤ P)
    (hrows : ∀ s ∈ Ioc (T.pl.t k) t₁, ∀ u ∈ Icc (T'.pl.tIn (k + 1)) s,
      ∀ n ≤ (T'.pl.P (k + 1)).m0 + 2 + ((T'.pl.P (k + 1)).M + 1) * (2 * (T'.pl.P (k + 1)).M + 2),
        (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
          Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u)) n
            (fun x ↦ (T'.nbg (k + 1) s).U u x i) ≤ ENNReal.ofReal (P ^ (n + 1))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2) n ((T'.nbg (k + 1) s).Th u) ≤
          ENNReal.ofReal (P ^ (n + 1)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (k + 1) s).xc u)) n
          ((T'.nbg (k + 1) s).Om u) ≤
          ENNReal.ofReal (P ^ (n + 1)))
    (hstretch : ∀ s ∈ Icc (T.pl.t k) t₁, T.pl.t k < s →
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        ∀ t ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧
        ‖R.xiN t‖ ≤ (T'.pl.P (k + 1)).gammaStar)
    (C : ℝ) (e : ℕ) (hC1 : 1 ≤ C)
    (hspec : ∀ (κ : ℝ) (g' : RingGeom) (B : Layer.NodeBackground g') (R : Layer.NodeRecipeKin κ
      (T'.pl.P (k + 1)).M B) (γ P' Te : ℝ),
      Layer.KinBoundsHypRing R γ P' Te →
      ∀ γ' : ℝ, (∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ γ') →
      ∀ t ∈ Icc B.tIn B.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 →
        Layer.PhaseHypRing (R.X t) (T'.pl.P (k + 1)).M γ' (C * (γ * (1 + Te) * P') ^ e) ℓ') :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
      T'.IsKinOnRing (k + 1) s R →
      ∀ t ∈ Icc (T.pl.t k) s,
        Layer.PhaseHypRing (R.X t) (T'.pl.P (k + 1)).M (T'.pl.P (k + 1)).gammaStar
          (C * ((T'.pl.P (k + 1)).gammaStar * (1 + 2) *
            ((((T'.pl.P (k + 1)).M : ℝ) + 1) * P ^ ((T'.pl.P (k + 1)).M + 1))) ^ e)
          ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell) := by
  intro s hs R hKin t ht
  obtain ⟨htIn, -, -, -⟩ :=
    phaseRegime_along_s_pr_2_aux_clocks K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
        pn c T' t₁ hrun
  have hγ2 : Real.sqrt 2 ≤ (T'.pl.P (k + 1)).gammaStar := by
    have h1 : 0 < (T'.pl.P (k + 1)).psi0 := hpsi0.1
    have h2 : (T'.pl.P (k + 1)).psi0 ≤ 1 / 100 := hpsi0.2
    have hs2 : Real.sqrt 2 ≤ 2 := by norm_num
    refine hs2.trans ?_
    unfold Layer.LayerParams.gammaStar; rw [le_div_iff₀ h1]; linarith
  have hγ0 : 0 ≤ (T'.pl.P (k + 1)).gammaStar := (Real.sqrt_nonneg 2).trans hγ2
  have hCX0 :
      0 ≤ C * ((T'.pl.P (k + 1)).gammaStar * (1 + 2) *
        ((((T'.pl.P (k + 1)).M : ℝ) + 1) * P ^ ((T'.pl.P (k + 1)).M + 1))) ^ e := by
    positivity
  rcases eq_or_lt_of_le hs.1 with heq | hlt
  · have ht' : t = T.pl.t k := le_antisymm (heq ▸ ht.2) ht.1
    rw [ht']
    exact phaseRegime_along_s_pr_2_aux_phaseHyp_datum K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T
        k βnext hD pn c T' t₁ hrun
      s hs R hM _ _ _ hγ2 hCX0 hℓ.1.le
  · have hs' : s ∈ Ioc (T.pl.t k) t₁ := ⟨hlt, hs.2⟩
    have hL43 := phaseRegime_along_s_pr_2_aux_L43 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
        βnext hD pn c T' t₁ hrun hreg
      hlen hcar hpsi0 P hP hrows s hs' R hKin
    have hst : ∀ u ∈ Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ,
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧ ‖R.xiN u‖ ≤ (T'.pl.P (k + 1)).gammaStar := by
      intro u hu
      have hu1 : T'.pl.tIn (k + 1) ≤ u := hu.1
      rw [htIn] at hu1
      exact hstretch s hs hlt R hKin u ⟨hu1, hu.2⟩
    have htB : t ∈ Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ :=
      ⟨by change T'.pl.tIn (k + 1) ≤ t; rw [htIn]; exact ht.1, ht.2⟩
    exact hspec κc g (T'.nbg (k + 1) s) R _ _ _ hL43 _ hst t htB _ hℓ.1 hℓ.2

/-- The phase regime along a run: there is `0 < C_X ≤ P_{k+1}` such that every kinematic recipe of
layer `k + 1` stays in the ring phase regime with constants `γ*`, `C_X` and support `γ* ℓ` at every
time of the run. -/
theorem phaseRegime_along
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (pn : LayerParams) (hpnβ : pn.β = βnext)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
      T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlen : t₁ - T.pl.t k ≤ 2)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hpre : ∀ s ∈ Icc (T.pl.t k) t₁, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧
      StageJets Cε T' k s)
    (Ct : ℝ → ℝ)
    (hCt : TaylorRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Ct Nrow)
    (hCgR : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ CgLowerR Ct β ≤ Cr β)
    :
    ∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
    ∀ s ∈ Icc (T.pl.t k) t₁,
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
          (T'.pl.P (k + 1)).gammaStar CX
          ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell) := by
  classical
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hAgree, hβeq, hsteq, _, -, -, hΛeq, haPeq, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id hrun
  have hsc := (TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAgree.pl hSR.t_mono).1
  have hNeq : (T'.pl.P (k + 1)).N = pn.N := by
    unfold Layer.LayerParams.N Layer.LayerParams.m0; rw [hβeq, hΛeq, hpnβ]
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hσk : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := (hsc k le_rfl).2.2.2.2.2.2.2.1
  have hlamT : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N) := by
    grind
  have hβ0 : 0 < βnext := by rw [← hpnβ, ← hβeq]; exact (T'.pl.P (k + 1)).β_pos
  have hβ1 : βnext ≤ 1 / 80 := by rw [← hpnβ, ← hβeq]; exact (T'.pl.P (k + 1)).β_le
  have hβe : (T'.pl.P (k + 1)).β = βnext := hβeq.trans hpnβ
  have h8β : 0 < 8 / βnext := by positivity
  have hCrpos : 0 < Cr βnext := by have h := hD.cg βnext hβ0 hβ1; linarith
  have hNpos : 0 < (T'.pl.P (k + 1)).N := lt_of_lt_of_le (Real.exp_pos 1) hlamT.2.2.2.1
  have hlogNk : 4 ≤ Real.log (T.pl.N k) := hlogN4 k hk le_rfl
  have hlogN8 : 8 ≤ Real.log ((T'.pl.P (k + 1)).N) := by linarith [hlamT.2.1]
  set L : ℝ := Real.log (T'.pl.N (k + 1)) with hLdef
  have hLeq : L = Real.log ((T'.pl.P (k + 1)).N) := by rw [hLdef, hNk1]
  have hL3 : 3 ≤ L := by rw [hLeq]; linarith
  have hL1 : 1 ≤ L := by linarith
  have hrun' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext pn.Λ pn.aPrev
      t₁ := hpnβ ▸ hrun
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hsteq, haPeq]
  have hpsi0 := psi0_next_facts (aPrevNext := pn.aPrev) (hD := hD) (T' := T')
    (hlam := hlamT) (hpa := hpa) (hCr := hD.cg) (hψpin := hψpin)
  have hγlog := gammaStar_next_le_logpow (hD := hD) (T' := T') (hlam := hlamT) (hpa := hpa)
    (hψpin := hψpin)
  have hψ0 : 0 < T'.pl.psi0 (k + 1) := hpsi0.1
  have hγdef : (T'.pl.P (k + 1)).gammaStar = 10 / (T'.pl.P (k + 1)).psi0 := rfl
  have hγgauge : (T'.pl.P (k + 1)).gammaStar ≤
      (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := by rw [hγdef]; exact hpsi0.2.2
  have hγ1 : 1 ≤ (T'.pl.P (k + 1)).gammaStar := by
    rw [hγdef]
    have h100 : (T'.pl.P (k + 1)).psi0 ≤ 1 / 100 := hpsi0.2.1
    have hp0 : 0 < (T'.pl.P (k + 1)).psi0 := hψ0
    rw [le_div_iff₀ hp0]; linarith
  have hγ0 : 0 ≤ (T'.pl.P (k + 1)).gammaStar := by linarith
  have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cr Kc βnext ≤ T'.pl.N (k + 1) := by
    rw [hNk1]; exact (hD.ndom βnext hβ0 hβ1).1.trans hlamT.1
  have hAbs := (nstarRing_spec _ Cr Kc _ _ hβ0 hβ1 hCrpos hNS).2
  obtain ⟨hCt0, hCgR'⟩ := hCgR (T'.pl.P (k + 1)).β (T'.pl.P (k + 1)).β_pos (T'.pl.P (k + 1)).β_le
  set P : ℝ := Real.log (T'.pl.N (k + 1)) ^ Ct (T'.pl.P (k + 1)).β with hPdef
  have hP1 : 1 ≤ P := by rw [hPdef]; exact Real.one_le_rpow hL1 hCt0
  obtain ⟨hC1, hspec⟩ := c43R_spec (T'.pl.P (k + 1)).β
  have hMeq : (T'.pl.P (k + 1)).M = Nat.ceil (1 / (T'.pl.P (k + 1)).β ^ 2) := rfl
  set CX : ℝ := C43R (T'.pl.P (k + 1)).β * ((T'.pl.P (k + 1)).gammaStar * (1 + 2) *
      ((((T'.pl.P (k + 1)).M : ℝ) + 1) * P ^ ((T'.pl.P (k + 1)).M + 1))) ^
        e43R (T'.pl.P (k + 1)).β with hCXdef
  have hCXpos : 0 < CX := by positivity
  have hCXle : CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := by
    have habsorb := pdeR_row4_interval_form_s_asm_4_aux_CX_absorb (C43R (T'.pl.P (k + 1)).β)
        (e43R (T'.pl.P (k + 1)).β) hC1
      (T'.pl.P (k + 1)).M L (T'.pl.P (k + 1)).gammaStar 2 (Ct (T'.pl.P (k + 1)).β)
        (T'.pl.P (k + 1)).β
      (Cr (T'.pl.P (k + 1)).β - 2) hL3 hCt0 hγ0 hγlog (by norm_num)
      (by
        have h9 : (9 : ℝ) ≤ L ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.rpow_natCast]; nlinarith
        linarith)
      (by
        have h := hCgR'
        unfold CgLowerR at h
        have hM' : ((Nat.ceil (1 / (T'.pl.P (k + 1)).β ^ 2) : ℕ) : ℝ) =
            (((T'.pl.P (k + 1)).M : ℕ) : ℝ) := by rw [hMeq]
        rw [hM'] at h
        linarith)
    have hPe : (L ^ Ct (T'.pl.P (k + 1)).β) = P := by rw [hPdef]
    rw [hPe] at habsorb
    have hfold : C43R (T'.pl.P (k + 1)).β * ((T'.pl.P (k + 1)).gammaStar * (1 + 2) *
        ((((T'.pl.P (k + 1)).M : ℝ) + 1) * P ^ ((T'.pl.P (k + 1)).M + 1))) ^
          e43R (T'.pl.P (k + 1)).β = CX := by rw [hCXdef]
    rw [hfold] at habsorb
    refine habsorb.trans ?_
    unfold Layer.LayerParams.gauge
    rw [← hLeq]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  obtain ⟨h8, hsmall, hM⟩ :=
    pdeR_row4_interval_form_s_asm_4_aux_ell_small (T'.pl.P (k + 1)) (Cr (T'.pl.P (k + 1)).β)
        (T'.pl.N (k + 1)) Kc CX
    hNk1.symm (hβe ▸ hAbs) hγgauge hγ1 hCXle
  have hell0 : 0 < (T'.pl.P (k + 1)).ell := (T'.pl.P (k + 1)).ell_pos
  obtain ⟨hℓpos, hℓle⟩ := pdeR_row4_interval_form_s_asm_4_aux_ell_le g (T'.pl.P (k + 1)).gammaStar
      CX (T'.pl.P (k + 1)).ell hγ1 hCXpos hell0 h8 hsmall
  have hℓ1 : (T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell ≤ 1 :=
    hℓle.trans (by unfold Layer.ell0Ring; exact min_le_left _ _)
  have hrows := phaseRegime_along_s_pr_1_aux_rows (hD := hD) (hlogN4 := hlogN4) (pn := pn)
      (hpnβ := hpnβ) (hlam := hlam) (c := c) (T' := T')
    (t₁ := t₁) (hrun := hrun) (hB' := hB') (hcar := hcar) (hpre := hpre) (Ct := Ct) (hCt := hCt)
  have hstretch :=
    phaseRegime_along_s_pr_1_aux_stretch (pde := PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) (T' := T')
        (c := c) (βn := pn.β)
    (Λn := pn.Λ) (an := pn.aPrev) (t₁ := t₁) (hrun := hrun) (hcar := hcar) (hψ0 := hψ0)
  have hHX := phaseRegime_along_s_pr_2_aux_phaseHyp_along (hD := hD) (pn := pn) (c := c) (T' := T')
      (t₁ := t₁) (hrun := hrun)
    (hreg := hreg) (hlen := hlen) (hcar := hcar) (hpsi0 := ⟨hψ0, hpsi0.2.1⟩) (hM := hM)
      (hℓ := ⟨hℓpos, hℓ1⟩) (P := P) (hP := hP1)
    (hrows := hrows) (hstretch := hstretch) (C := C43R (T'.pl.P (k + 1)).β)
      (e := e43R (T'.pl.P (k + 1)).β) (hC1 := hC1)
    (hspec := hspec)
  refine ⟨CX, hCXpos, hCXle, fun s hs R hKin t ht ↦ ?_⟩
  exact pdeR_row4_interval_form_s_asm_4_aux_regime g (R.X t) (T'.pl.P (k + 1)).M
      (T'.pl.P (k + 1)).gammaStar CX _
    (hCXdef ▸ hHX s hs R hKin t ht) hγ1 hCXpos hℓpos hℓle

end Chain
end Tower
end EulerBlowup.Ring
