/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.TowerEstimates.StrainH2
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.NextStage.StateNext.Child

/-!
# The clock, gradient, amplitude, strain and tilt rows of the next state

We prove the rows of the state at stage `k + 1` for the older layers: the ramp of the child fits in
its era, the clock row (`theoremHR_state_next_aux_S2_incr`), the lower bound on `delta`, the
gradient row (`theoremHR_state_next_aux_S4_grad`), the amplitude row
(`theoremHR_state_next_aux_S5_amp`), the strain row (`theoremHR_state_next_aux_S6_strain`) and the
tilt row (`theoremHR_state_next_aux_lever_tilt`). The wave vectors barely shrink along the way
(`theoremHR_state_next_aux_stretch_mono`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Main
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

/-- The ramp of layer `k + 1` fits in its era: `tIn (k + 1) + 1 / N k ≤ t (k + 1)`. -/
theorem theoremHR_state_next_aux_ramp (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hrec : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hSR : T'.StateRed Cn k) :
    T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have htk : T'.pl.t k = T.pl.t k := (hrun.agrees.pl.times k le_rfl).1
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  obtain ⟨hsc', -, -, hbase⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl hD.state.1.t_mono
  have hmem : T'.pl.t (k + 1) ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)) := ⟨(hms1.trans hms2).le, le_rfl⟩
  obtain ⟨-, -, -, -, -, hwin, -⟩ := (hrec (T'.pl.t (k + 1)) hmem).2.1
  have hlow := hwin hk hms2.le
  have hσeq : T.pl.sigmaFlat (k - 1) = T'.pl.sigmaFlat (k - 1) :=
    ((hsc' (k - 1) (by omega)).2.2.2.2.2.2.2.1).symm
  have hσpos : 0 < T'.pl.sigmaFlat (k - 1) :=
    Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega)))
  have hNpos : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hσN : T'.pl.sigmaFlat (k - 1) ≤ 0.7 * T'.pl.N k := by
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      subst hk1'
      have hb := hD.basesmall.2.2
      have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc' 1 le_rfl).2.2.2.1
      have hσ0 : T'.pl.sigmaFlat 0 = Real.sqrt (κc * T.pl.base.A0) := by
        unfold Tower.TowerData.sigmaFlat;
            rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0, hbase]
      rw [show (1 - 1 : ℕ) = 0 from rfl, hσ0, hN1]
      have hNpos' : 0 < T.pl.N 1 := by rw [← hN1]; exact hNpos
      have hlog : Real.log (T.pl.N 1) ≤ T.pl.N 1 / Real.exp 1 := by
        have h1 : Real.log (T.pl.N 1) = Real.log (T.pl.N 1 / Real.exp 1) + 1 := by cas
        have h2 := Real.log_le_sub_one_of_pos (div_pos hNpos' (Real.exp_pos 1))
        linarith
      have he : (2.5 : ℝ) ≤ Real.exp 1 := by cega
      have h3 : T.pl.N 1 / Real.exp 1 ≤ 0.7 * T.pl.N 1 := by
        rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
      linarith
    · obtain ⟨-, -, hA31, -⟩ := hSR.S7_gauge (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at hA31
      set p := T'.pl.P k with hp
      have hNk : T'.pl.N k = p.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
      have hβpos := p.β_pos
      have hβle := p.β_le
      have hPk : T'.pl.P k = T.pl.P k := (hsc' k le_rfl).2.2.1
      have hthr : NStar p.β ≤ p.N := by
        have := hD.thr k hk le_rfl
        rw [← hPk, ← (hsc' k le_rfl).2.2.2.1, hNk] at this
        exact this
      have hnabs := hD.nabs p.β hβpos
      obtain ⟨hNe, -, hsmall⟩ := Tower.nthrAbs_spec p.β (Cε p.β) p.N (hnabs.trans hthr) hβpos hβle
      have hN1 : 1 < p.N := lt_of_lt_of_le (by have := Real.exp_one_gt_d9; linarith) hNe
      have hNpos' : 0 < p.N := by linarith
      have hlogpos : 0 < Real.log p.N := Real.log_pos hN1
      have hlog1 : 1 ≤ Real.log p.N := by
        rw [Real.le_log_iff_exp_le hNpos']; exact hNe
      have hC0 : 0 ≤ Cε p.β := by
        have h1 := hD.cg p.β hβpos hβle
        have h2 := hD.ceps p.β
        have h3 := hD.cn p.β
        have : 0 ≤ 8 / p.β + 4 := by positivity
        linarith
      have hPge : 1 ≤ Real.log p.N ^ Cε p.β := Real.one_le_rpow hlog1 hC0
      have hsq : (Real.log p.N / p.β) ^ 2 ≤ 1e-6 * p.N ^ (p.β / 2) := by
        have hx : 0 ≤ (Real.log p.N / p.β) ^ 2 := sq_nonneg _
        have h1 : p.N ^ (-(p.β / 2)) * (Real.log p.N / p.β) ^ 2 ≤ 1e-6 := by
          calc p.N ^ (-(p.β / 2)) * (Real.log p.N / p.β) ^ 2
              ≤ p.N ^ (-(p.β / 2)) * Real.log p.N ^ Cε p.β * (Real.log p.N / p.β) ^ 2 := by
                have := Real.rpow_nonneg hNpos'.le (-(p.β / 2))
                nlinarith [mul_nonneg this hx]
            _ ≤ 1e-6 := hsmall
        have hpow : p.N ^ (-(p.β / 2)) * p.N ^ (p.β / 2) = 1 := by cas
        have hpos2 : 0 < p.N ^ (p.β / 2) := Real.rpow_pos_of_pos hNpos' _
        have := mul_le_mul_of_nonneg_right h1 hpos2.le
        calc (Real.log p.N / p.β) ^ 2 = p.N ^ (-(p.β / 2)) * (Real.log p.N / p.β) ^ 2 * p.N ^
              (p.β / 2) := by
              grind
          _ ≤ 1e-6 * p.N ^ (p.β / 2) := this
      set y := p.N ^ (p.β / 4) with hy
      have hy0 : 0 < y := Real.rpow_pos_of_pos hNpos' _
      have hy1 : 1 ≤ y := Real.one_le_rpow hN1.le (by positivity)
      have h4 : p.N ^ (p.β / 2) = y ^ 2 := by
        rw [sq, hy, ← Real.rpow_add hNpos']; ring_nf
      have hL0 : 0 ≤ Real.log p.N / (5 * p.β) := by positivity
      have hL : Real.log p.N / (5 * p.β) ≤ y := by
        have h6 : Real.log p.N / p.β ≤ y := by
          by_contra hc; push Not at hc
          nlinarith [hc, hy0]
        have h7 : Real.log p.N / (5 * p.β) ≤ Real.log p.N / p.β := by
          rw [div_le_div_iff₀ (by positivity) hβpos]; nlinarith
        linarith
      have hfr : T'.pl.frakA (k - 1) ≤ y ^ (3.1 : ℝ) := by
        rw [hNk] at hA31
        exact hA31.trans (Real.rpow_le_rpow hL0 hL (by norm_num))
      have hσy : T'.pl.sigmaFlat (k - 1) ≤ y ^ (1.55 : ℝ) := by
        unfold Tower.TowerData.sigmaFlat
        rw [show κc * T'.pl.Aflat (k - 1) = T'.pl.frakA (k - 1) from rfl, Real.sqrt_eq_rpow]
        calc T'.pl.frakA (k - 1) ^ (1 / 2 : ℝ) ≤ (y ^ (3.1 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega))).le hfr (by norm_num)
          _ = y ^ (1.55 : ℝ) := by rw [← Real.rpow_mul hy0.le]; norm_num
      have hexp : y ^ (1.55 : ℝ) = p.N ^ (1.55 * p.β / 4) := by
        rw [hy, ← Real.rpow_mul hNpos'.le]; ring_nf
      have hsmallexp : p.N ^ (1.55 * p.β / 4) ≤ p.N ^ (0.0049 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith)
      have hsplit : p.N = p.N ^ (0.0049 : ℝ) * p.N ^ (0.9951 : ℝ) := by cas
      have hbig : (1.99 : ℝ) ≤ p.N ^ (0.9951 : ℝ) := by
        have h1 : Real.exp 1 ^ (0.9951 : ℝ) ≤ p.N ^ (0.9951 : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le hNe (by norm_num)
        rw [Real.exp_one_rpow] at h1
        have h2 : (1.9951 : ℝ) ≤ Real.exp 0.9951 := by cega
        linarith
      have hq : 0 ≤ p.N ^ (0.0049 : ℝ) := Real.rpow_nonneg hNpos'.le _
      rw [hNk]
      calc T'.pl.sigmaFlat (k - 1) ≤ p.N ^ (0.0049 : ℝ) := by linarith [hσy, hexp ▸ hsmallexp]
        _ ≤ 0.7 * (p.N ^ (0.0049 : ℝ) * p.N ^ (0.9951 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hbig hq
            linarith
        _ = 0.7 * p.N := by rw [← hsplit]
  have h1 : (T'.pl.N k)⁻¹ ≤ 0.7 / T'.pl.sigmaFlat (k - 1) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hNpos hσpos]; linarith
  unfold Tower.TowerData.tIn
  rw [Nat.add_sub_cancel, htk]
  rw [hσeq] at hlow
  linarith

/-- Parking facts of layer `k` in the state: `N k` is the profile frequency,
`N k ^ β ‖xiN k‖ ≤ Aflat k` with `‖xiN k‖ ≥ 1`, `psi0 k ∈ (0, 0.0069]`, and
`log N k = Λ / (m0 + β)`. -/
theorem theoremHR_state_next_aux_parkedK (T' : TowerData g κc Pr) (Cn : ℝ → ℝ)
    (k : ℕ) (hk : 1 ≤ k)
    (pde : PDEIface g κc Pr) (hSR : T'.StateRed Cn k) (hSP : T'.StatePDE pde Cn k) :
    0 < T'.pl.N k ∧ T'.pl.N k = (T'.pl.P k).N ∧
    T'.pl.N k ^ (T'.pl.P k).β * ‖T'.pl.xiN k (T'.pl.t k)‖ ≤ T'.pl.Aflat k ∧
    1 ≤ ‖T'.pl.xiN k (T'.pl.t k)‖ ∧
    T'.pl.N k ^ (T'.pl.P k).β ≤ T'.pl.Aflat k ∧ 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.0069 ∧
    Real.log (T'.pl.N k) = (T'.pl.P k).Λ / ((T'.pl.P k).m0 + (T'.pl.P k).β) := by
  have hk0 : k ≠ 0 := by omega
  have hNk : T'.pl.N k = (T'.pl.P k).N := by simp [Tower.TowerData.N, hk0]
  have hNpos : 0 < T'.pl.N k := by rw [hNk]; unfold LayerParams.N; exact Real.exp_pos _
  have hNall : ∀ i, 0 < T'.pl.N i := fun i ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl i
  obtain ⟨tv, -, -, -, -, -, -, hexpΛ, -⟩ := hSP.birth k hk le_rfl
  obtain ⟨hψpos, hψle, -, -⟩ := (schedule_sizes_ring pde T' Cn k ⟨hSR, hSP⟩).1 k hk le_rfl
  have hramp : T'.pl.ramp k (T'.pl.t k) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end k hk le_rfl
    have hNp := hNall (k - 1)
    have hdt : (T'.pl.N (k - 1))⁻¹ ≤ T'.pl.t k - T'.pl.tIn k := by linarith
    calc (1 : ℝ) = T'.pl.N (k - 1) * (T'.pl.N (k - 1))⁻¹ := by field_simp
      _ ≤ T'.pl.N (k - 1) * (T'.pl.t k - T'.pl.tIn k) := mul_le_mul_of_nonneg_left hdt hNp.le
  set p := T'.pl.P k
  have hβ := p.β_pos
  have hD : 0 < (p.m0 : ℝ) + p.β := by positivity
  have hNp : 0 < p.N := p.N_pos
  have hexpN : Real.exp p.Λ = p.N ^ ((p.m0 : ℝ) + p.β) := by
    unfold LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hD.ne']
  have hseed : 0 < p.thetaSeed := p.thetaSeed_pos
  have hseedN : p.thetaSeed * Real.exp p.Λ = T'.pl.N k ^ (p.β - 1) := by
    rw [hexpN, hNk]
    unfold LayerParams.thetaSeed
    rw [← Real.rpow_add hNp]
    congr 1; ring
  have hTheta : T'.pl.N k ^ (p.β - 1) ≤ |T'.pl.Theta k (T'.pl.t k)| := by
    unfold Tower.TowerData.Theta
    rw [ite_eq_right hk0, hramp, one_mul, abs_mul, show |Tower.TowerData.sgnAmp| =
        1 by norm_num [Tower.TowerData.sgnAmp], one_mul,
      ← hseedN, abs_of_nonneg (mul_nonneg hseed.le (le_trans (Real.exp_pos _).le hexpΛ))]
    exact mul_le_mul_of_nonneg_left hexpΛ hseed.le
  have hAf : T'.pl.N k ^ p.β * ‖T'.pl.xiN k (T'.pl.t k)‖ ≤ T'.pl.Aflat k := by
    change _ ≤ |T'.pl.Theta k (T'.pl.t k)| * ‖T'.pl.N k • T'.pl.xiN k (T'.pl.t k)‖
    rw [norm_smul, Real.norm_of_nonneg hNpos.le, ← mul_assoc,
      show T'.pl.N k ^ p.β = T'.pl.N k ^ (p.β - 1) * T'.pl.N k by
        rw [show p.β = (p.β - 1) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]; ring_nf]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTheta hNpos.le) (norm_nonneg _)
  have hxi : 1 ≤ ‖T'.pl.xiN k (T'.pl.t k)‖ := by
    have hW := (hSR.W3_stretch k hk le_rfl).1
    by_contra h; push Not at h
    have : T'.pl.psi0 k * ‖T'.pl.xiN k (T'.pl.t k)‖ < 0.0069 * 1 :=
      calc T'.pl.psi0 k * ‖T'.pl.xiN k (T'.pl.t k)‖ ≤ 0.0069 * ‖T'.pl.xiN k (T'.pl.t k)‖ :=
            mul_le_mul_of_nonneg_right hψle (norm_nonneg _)
        _ < 0.0069 * 1 := by nlinarith
    linarith
  refine ⟨hNpos, hNk, hAf, hxi, ?_, hψpos, hψle, ?_⟩
  · nlinarith [Real.rpow_nonneg hNpos.le p.β]
  · rw [hNk]; unfold LayerParams.N; rw [Real.log_exp]

/-- Clock row of the next state: on `[t (m + 1), t (k + 1)]` the clock of each layer `m` advances by
at most `(1 + ηrelR)` times the sum of its scheduled increments plus `10⁻⁷`. -/
theorem theoremHR_state_next_aux_S2_incr (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) (hSP : T'.StatePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k) :
    ∀ m, m < k + 1 → ∀ t' ∈ Icc (T'.pl.t (m + 1)) (T'.pl.t (k + 1)),
      0 ≤ T'.pl.clock m t' - T'.pl.clock m (T'.pl.t (m + 1)) ∧
      T'.pl.clock m t' - T'.pl.clock m (T'.pl.t (m + 1)) ≤
        (1 + TowerData.ηrelR) * (∑ k' ∈ Finset.Ico (m + 1) (k + 1), T'.pl.incrC m k') + 1e-7 := by
  have hk : 1 ≤ k := hD.hk
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  have hlt : T'.pl.t k < T'.pl.t (k + 1) := by rw [htk]; exact hrun.tD_gt.1.trans hrun.tD_gt.2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  have hη : (1 + TowerData.ηrelR : ℝ) = 1 + 1.1e-5 := by unfold TowerData.ηrelR; norm_num
  have hincrC : ∀ m, m + 1 ≤ k → 0 ≤ (1 + 1.1e-5) * T'.pl.incrC m k := by
    intro m hm
    have h := (HR.torque m hm (T'.pl.t k) ⟨le_rfl, hlt.le⟩).2.1
    simp only [sub_self] at h; exact h
  intro m hm t' ht'
  rw [hη]
  rcases Nat.lt_or_ge m k with hmk | hmk
  · rcases le_or_gt t' (T'.pl.t k) with h1 | h1
    · obtain ⟨hlo, hhi⟩ := hSR.S2_incr m hmk t' ⟨ht'.1, h1⟩
      rw [hη] at hhi
      refine ⟨hlo, hhi.trans ?_⟩
      rw [Finset.sum_Ico_succ_top (by omega : m + 1 ≤ k), mul_add]
      linarith [hincrC m (by omega)]
    · obtain ⟨-, hΔ, hland, -, -⟩ := HR.torque m (by omega) t' ⟨h1.le, ht'.2⟩
      obtain ⟨_, hhi0⟩ := hSR.S2_incr m hmk (T'.pl.t k) ⟨hle (m + 1) k (by omega) le_rfl, le_rfl⟩
      rw [hη] at hhi0
      refine ⟨by linarith, ?_⟩
      rw [Finset.sum_Ico_succ_top (by omega : m + 1 ≤ k), mul_add]
      linarith
  · have hm' : m = k := by omega
    subst hm'
    have ht1 : t' = T'.pl.t (m + 1) := le_antisymm ht'.2 ht'.1
    subst ht1
    simp only [sub_self, le_refl, true_and]
    have : 0 ≤ (1 + 1.1e-5) * ∑ k' ∈ Finset.Ico (m + 1) (m + 1), T'.pl.incrC m k' := by simp
    linarith

/-- The next state keeps the lower bound on `delta` and the bound on how much `delta` can grow along
an era. -/
theorem theoremHR_state_next_aux_S3_lower_mono (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hW : T'.pl.clock k (T'.pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T'.pl.delta k (T'.pl.t (k + 1)) ∈
        Icc (0.175 * T'.pl.psi0 (k + 1)) (0.311 * T'.pl.psi0 (k + 1)) ∧
      T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      T'.pl.slow k (T'.pl.t (k + 1)) ≤ 3.8)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) (hSP : T'.StatePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k) :
    (∀ m, m < k + 1 → ∀ t' ∈ Icc (T'.pl.t (m + 1)) (T'.pl.t (k + 1)),
        (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) - 1e-4) * T'.pl.psi0 (m + 1) ≤
          T'.pl.delta m t') ∧
    ∀ m, m < k + 1 → ∀ t' ∈ Icc (T'.pl.t (m + 1)) (T'.pl.t (k + 1)),
      ∀ t'' ∈ Icc (T'.pl.t (m + 1)) t',
      T'.pl.delta m t' ≤ T'.pl.delta m t'' + 1e-4 * T'.pl.psi0 (m + 1) := by
  have hk : 1 ≤ k := hD.hk
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  have hlt : T'.pl.t k < T'.pl.t (k + 1) := by rw [htk]; exact hrun.tD_gt.1.trans hrun.tD_gt.2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  obtain ⟨-, hW2, -, -⟩ := hW
  have hψ1 : 0 ≤ T'.pl.psi0 (k + 1) := by nlinarith [hW2.1, hW2.2]
  refine ⟨fun m hm t' ht' ↦ ?_, fun m hm t' ht' t'' ht'' ↦ ?_⟩
  · rcases Nat.lt_or_ge m k with hmk | hmk
    · rcases le_or_gt t' (T'.pl.t k) with h1 | h1
      · exact hSR.S3_lower m hmk t' ⟨ht'.1, h1⟩
      · exact (HR.angles.1 m (by omega) t' ⟨h1.le, ht'.2⟩).1
    · have hm' : m = k := by omega
      subst hm'
      have ht1 : t' = T'.pl.t (m + 1) := le_antisymm ht'.2 ht'.1
      subst ht1
      have he : Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      nlinarith [hW2.1, Real.exp_pos (-(0.008 * (1 + 1.1e-5) + 1e-7))]
  · rcases Nat.lt_or_ge m k with hmk | hmk
    · rcases le_or_gt t' (T'.pl.t k) with h1 | h1
      · exact hSR.S3_mono m hmk t' ⟨ht'.1, h1⟩ t'' ht''
      · exact (HR.angles.1 m (by omega) t' ⟨h1.le, ht'.2⟩).2.2.2.1 t'' ht''
    · have hm' : m = k := by omega
      subst hm'
      have ht1 : t' = T'.pl.t (m + 1) := le_antisymm ht'.2 ht'.1
      subst ht1
      have ht2 : t'' = T'.pl.t (m + 1) := le_antisymm ht''.2 ht''.1
      subst ht2
      nlinarith

/-- Gradient row of the next state: the ratio `Agrad m / Aflat m` stays between `exp (-10⁻⁶)` and
the exponential of the scheduled amplitude increments plus `ηabs`. -/
theorem theoremHR_state_next_aux_S4_grad (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hAf1 : 0 < T'.pl.Aflat (k + 1))
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) (hSP : T'.StatePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k) :
    ∀ m, m ≤ k + 1 → ∀ t' ∈ Icc (T'.pl.t m) (T'.pl.t (k + 1)),
      Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad m t' / T'.pl.Aflat m ∧
      T'.pl.Agrad m t' / T'.pl.Aflat m ≤
        Real.exp ((1 + TowerData.ηrelR) *
          (∑ k' ∈ Finset.Ico m (k + 1), T'.pl.incrA m k') + Tower.TowerData.ηabs) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hη : (1 + TowerData.ηrelR : ℝ) = 1 + 1.1e-5 := by unfold TowerData.ηrelR; norm_num
  intro m hm t' ht'
  rw [hη]
  rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
  · have hmk' : m ≤ k := by omega
    rcases le_or_gt t' (T'.pl.t k) with h1 | h1
    · obtain ⟨hlo, hhi⟩ := hSR.S4_grad m hmk' t' ⟨ht'.1, h1⟩
      rw [hη] at hhi
      refine ⟨hlo, hhi.trans (Real.exp_le_exp.2 ?_)⟩
      have hnn : 0 ≤ T'.pl.incrA m k := by
        unfold Tower.TowerData.incrA
        split_ifs with h0
        · exact le_rfl
        · obtain ⟨fA, ρ', hG, -, -, hst⟩ :=
            TowerEstimates.TowerData.schedule_prefix T'.pl k hSR.toStateCore
          have hsteer : 0 < T'.pl.steer m := by
            change 0 < (T'.pl.P m).steer
            rw [(hSR.sched m (by omega) hmk').1, ← hst m (by omega)]
            exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 m
          obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
            schedule_sizes_ring _ T' Cn k ⟨hSR, hSP⟩
          have hς := (hlast k hk le_rfl).1
          have hfr : 0 ≤ T'.pl.frakA (m - 1) ^ (1 / 6 : ℝ) :=
            Real.rpow_nonneg (mul_pos hκ (hSR.Aflat_pos (m - 1) (by omega))).le _
          positivity
      rw [Finset.sum_Ico_succ_top hmk', mul_add]
      nlinarith
    · obtain ⟨hlo, -, hlog⟩ := (HR.orr m hmk').1 t' ⟨h1.le, ht'.2⟩
      have hpos : 0 < T'.pl.Agrad m t' / T'.pl.Aflat m := lt_of_lt_of_le (Real.exp_pos _) hlo
      refine ⟨le_trans (Real.exp_le_exp.2 (by norm_num)) hlo, ?_⟩
      rw [← Real.exp_log hpos]
      apply Real.exp_le_exp.2
      refine hlog.trans ?_
      unfold Tower.TowerData.ηabs; linarith
  · have hm' : m = k + 1 := by omega
    subst hm'
    have ht1 : t' = T'.pl.t (k + 1) := le_antisymm ht'.2 ht'.1
    subst ht1
    have hratio1 : T'.pl.Agrad (k + 1) (T'.pl.t (k + 1)) / T'.pl.Aflat (k + 1) = 1 :=
      div_self hAf1.ne'
    rw [hratio1]
    refine ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp ?_⟩
    simp only [Std.le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty, mul_zero, zero_add];
        unfold Tower.TowerData.ηabs; norm_num

/-- Amplitude row of the next state: `|Theta m t'| / |Theta m (t m)|` stays within
`exp (± (10⁻⁸ (1 + 1.1·10⁻⁵) + N m ^ (-1) gaugeL Cn m))`, without the second term for the base
layer. -/
theorem theoremHR_state_next_aux_S5_amp (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hΘ1 : T'.pl.Theta (k + 1) (T'.pl.t (k + 1)) ≠ 0) (hN1 : Real.exp 1 ≤ (T'.pl.P (k + 1)).N)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring) :
    ∀ m, m ≤ k + 1 → ∀ t' ∈ Icc (T'.pl.t m) (T'.pl.t (k + 1)),
      Real.exp (-(1e-8 * (1 + 1.1e-5) +
        (if m = 0 then 0 else T'.pl.N m ^ (-(1 : ℝ)) * T'.gaugeL Cn m))) ≤
          |T'.pl.Theta m t'| / |T'.pl.Theta m (T'.pl.t m)| ∧
      |T'.pl.Theta m t'| / |T'.pl.Theta m (T'.pl.t m)| ≤
          Real.exp (1e-8 * (1 + 1.1e-5) +
            (if m = 0 then 0 else T'.pl.N m ^ (-(1 : ℝ)) * T'.gaugeL Cn m)) := by
  have hk : 1 ≤ k := hD.hk
  have hgauge : ∀ m, (if m = 0 then (0 : ℝ) else T'.pl.N m ^ (-(1 : ℝ)) * T'.gaugeL Cn m) =
      (if m = 0 then (0 : ℝ) else T'.pl.N m ^ (-(1 : ℝ)) * T'.pl.gaugeJ Cn m) := by
    intro m
    split_ifs with h0
    · rfl
    · unfold TowerData.gaugeL Tower.TowerData.gaugeJ Layer.LayerParams.gauge Tower.TowerData.N
      rw [ite_eq_right h0]
  intro m hm t' ht'
  rw [hgauge]
  rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
  · exact (HR.feed m (by omega) t' ht').2
  · have hm' : m = k + 1 := by omega
    subst hm'
    have ht1 : t' = T'.pl.t (k + 1) := le_antisymm ht'.2 ht'.1
    subst ht1
    rw [div_self (abs_ne_zero.2 hΘ1)]
    constructor
    · apply Real.exp_le_one_iff.2
      rw [ite_eq_right (by omega)]
      have : 0 ≤ T'.pl.N (k + 1) ^ (-(1 : ℝ)) * T'.pl.gaugeJ Cn (k + 1) := by
        unfold Tower.TowerData.gaugeJ
        have hN : 0 < T'.pl.N (k + 1) := by
          unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
        have hlog : 0 ≤ Real.log (T'.pl.N (k + 1)) := by
          unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
          have h1 : (1 : ℝ) ≤ (T'.pl.P (k + 1)).N :=
            le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN1
          exact Real.log_nonneg h1
        exact mul_nonneg (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hlog _)
      linarith
    · apply Real.one_le_exp
      rw [ite_eq_right (by omega)]
      have : 0 ≤ T'.pl.N (k + 1) ^ (-(1 : ℝ)) * T'.pl.gaugeJ Cn (k + 1) := by
        unfold Tower.TowerData.gaugeJ
        have hN : 0 < T'.pl.N (k + 1) := by
          unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
        have hlog : 0 ≤ Real.log (T'.pl.N (k + 1)) := by
          unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
          have h1 : (1 : ℝ) ≤ (T'.pl.P (k + 1)).N :=
            le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN1
          exact Real.log_nonneg h1
        exact mul_nonneg (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hlog _)
      linarith

/-- Strain row of the next state: the strain of layer `m` over its life is at most
`2.2 + 5.7 / psi0 m` plus the scheduled strain increments plus `10⁻⁷`. -/
theorem theoremHR_state_next_aux_S6_strain (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn Cε : ℝ → ℝ) (Kc : ThrConsts)
    (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hstrain : T'.pl.strain (k + 1) (T.pl.t k) (T'.pl.t (k + 1)) ≤ 2.2 + 5.7 / T'.pl.psi0 (k + 1))
    (hcontΩ : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range m, |T'.pl.Omega i τ|)
      (Icc (T'.pl.tIn m) (T'.pl.t (k + 1))))
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) :
    ∀ m, 1 ≤ m → m ≤ k + 1 →
      T'.pl.strain m (T'.pl.tIn m) (T'.pl.t (k + 1)) ≤
        2.2 + 5.7 / T'.pl.psi0 m + (1 + TowerData.ηrelR) * (∑ k' ∈ Finset.Ico m (k + 1),
          T'.pl.incrLambda m k') + 1e-7 := by
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  have hlt : T'.pl.t k < T'.pl.t (k + 1) := by rw [htk]; exact hrun.tD_gt.1.trans hrun.tD_gt.2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  have hη : (1 + TowerData.ηrelR : ℝ) = 1 + 1.1e-5 := by unfold TowerData.ηrelR; norm_num
  intro m hm hmk
  rw [hη]
  rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
  · have hmk2 : m ≤ k := by omega
    have hcont := hcontΩ m hm hmk2
    have hstage := (HR.strainH2 m hm hmk2).1
    have hprefix := hSR.S6_strain m hm hmk2
    rw [hη] at hprefix
    have htin : T'.pl.tIn m ≤ T'.pl.t k := hle (m - 1) k (by omega) (by omega)
    have hadd : T'.pl.strain m (T'.pl.tIn m) (T'.pl.t (k + 1)) =
        T'.pl.strain m (T'.pl.tIn m) (T'.pl.t k) +
          T'.pl.strain m (T'.pl.t k) (T'.pl.t (k + 1)) := by
      unfold Tower.TowerData.strain
      rw [intervalIntegral.integral_add_adjacent_intervals]
      · exact (hcont.mono (Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc htin
      · exact (hcont.mono (Icc_subset_Icc_left htin)).intervalIntegrable_of_Icc hlt.le
    rw [hadd, Finset.sum_Ico_succ_top hmk2, mul_add]
    linarith
  · have hm' : m = k + 1 := by omega
    subst hm'
    have htin : T'.pl.tIn (k + 1) = T.pl.t k := by unfold Tower.TowerData.tIn; simpa using htk
    rw [htin]; simp
    linarith [hstrain]

/-- The wave vectors barely shrink: `‖xi m s‖ ≤ exp (10⁻⁶) ‖xi m u‖` for `s ≤ u` in
`[t m, t (k + 1)]`. -/
theorem theoremHR_state_next_aux_stretch_mono (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn Cε : ℝ → ℝ) (Kc : ThrConsts)
    (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.t m) (T'.pl.t (k + 1)), ∀ u ∈ Icc s (T'.pl.t (k + 1)),
      ‖T'.pl.xi m s‖ ≤ Real.exp 1e-6 * ‖T'.pl.xi m u‖ := by
  intro m hm hmk s hs u hu
  rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
  · exact ((HR.orr m (by omega)).2 s hs u hu).1
  · have hm' : m = k + 1 := by omega
    subst hm'
    have hs1 : s = T'.pl.t (k + 1) := le_antisymm hs.2 hs.1
    subst hs1
    have hu1 : u = T'.pl.t (k + 1) := le_antisymm hu.2 hu.1
    subst hu1
    nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1e-6 by norm_num),
        norm_nonneg (T'.pl.xi (k + 1) (T'.pl.t (k + 1)))]

/-- Tilt row of the next state: the tilt of layer `m` is zero before the manoeuvre start of layer
`m + 1` and at most `1.35 psi0 (m + 1)` after it. -/
theorem theoremHR_state_next_aux_lever_tilt (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hclass : TowerEstimates.TowerData.ClassFacts T'.pl k (T'.pl.t (k + 1)))
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) (hSP : T'.StatePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k) :
    ∀ m, m + 1 ≤ k + 1 → ∀ t' ∈ Icc (T'.pl.t m) (T'.pl.t (m + 1)),
      (t' ≤ T'.pl.manStart (m + 1) → T'.pl.tauTilt m t' = 0) ∧
      (T'.pl.manStart (m + 1) ≤ t' → |T'.pl.tauTilt m t'| ≤ 1.35 * T'.pl.psi0 (m + 1)) := by
  have hk : 1 ≤ k := hD.hk
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  have hlt : T'.pl.t k < T'.pl.t (k + 1) := by rw [htk]; exact hrun.tD_gt.1.trans hrun.tD_gt.2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  intro m hm t' ht'
  rcases Nat.lt_or_ge (m + 1) (k + 1) with hmk | hmk
  · exact hSR.lever_tilt m (by omega) t' ht'
  · have hm' : m = k := by omega
    subst hm'
    exact hclass.excursion t' ht'

end Main
end Tower
end EulerBlowup.Ring
