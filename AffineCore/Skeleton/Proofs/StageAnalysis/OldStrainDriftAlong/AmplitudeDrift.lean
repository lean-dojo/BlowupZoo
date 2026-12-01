/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AmplitudeDrift.OlderLayers

/-!
# Amplitude drift and the closed recovery

We bound the drift of the logarithm of the amplitude `P` and of the amplitude `A` of the layer below
across the stage (`c3p_logP_drift`, `c3p_aDrift`) and the floor of `ζ₂` (`c3z_zeta2_floor`,
`c3z_Zeta2Dom_of`). With the windows of the other modules this closes the recovery of Lemma 4.13(d)
(`full_main_of`, `proof`), and proves part (d) itself (`OldStrainDriftStatement.proof`). The drift
bounds for the older layers are in
`AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AmplitudeDrift.OlderLayers`.
-/

public section

noncomputable section
open Set

namespace AffineCore.StageAnalysis
namespace OldStrainDriftAlongStatement
open Skeleton.StageAux Protocol
open AffineCore.Protocol AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.CarriedDrift
open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGrowth AffineCore.Skeleton.StageAux.OldStrainState
  AffineCore.Skeleton.StageAux.CarriedDrift

/-- Part (d) of Lemma 4.13 for the older layers in a recovery context: along the curve the
vorticity, gradient ratio and log amplitude of every layer `1 ≤ j ≤ n - 1` drift only as the letters
allow, `log |ζ_j|` of every landed layer does not fall below its planting value and exceeds its
landing value by at most `kRhoRate s_j σ_{j-1} (t - t_b(j))`, the relative tilts `ϑ_j` with
`2 ≤ j ≤ n` stay between `(2/3 - kVarthetaFloor εs) s_j` and their planting values, and `ϑ_1 = s*`.
It assembles `e_Omega_family`, `e_rho_family`, `c3v_vartheta_of`, `c3d_APL_of` and
`c3d_A_layerOne`. -/
theorem main_of (Q : RecCtx) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
    (∀ j : ℕ, 1 ≤ j → j + 1 ≤ Q.n →
      Q.c3S.Omega j (Q.c3S.tIn (Q.n + 1)) ≤ Q.c3R.Omega j t ∧
      Q.c3R.Omega j t - Q.c3S.Omega j (Q.c3S.tB (j + 1)) ≤
        Q.L.kOmRate * Q.c3S.sigma j ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (j + 1) *
          (t - Q.c3S.tB (j + 1)) ∧
      (1 / 3 - Q.L.kOmegaLand * Q.epsS) * Q.c3S.sigma j ≤ Q.c3R.Omega j t ∧
      Q.c3R.Omega j t ≤
        (1 + Q.W.vbar + Q.L.kOmegaLand * Q.epsS) * Q.c3S.sigma j +
          Q.L.kOmRate * Q.c3S.sigma j ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (j + 1) *
            (t - Q.c3S.tB (j + 1)) ∧
      1 - Q.L.kAmpHold * Q.epsS ≤ Q.c3R.Aamp Q.P Q.N1 j t / Q.c3S.sigma j ^ 2 ∧
      Q.c3R.Aamp Q.P Q.N1 j t / Q.c3S.sigma j ^ 2 ≤ 1 + Q.L.kAmpHold * Q.epsS ∧
      0 < Q.c3R.Pamp j t ∧
      |Real.log (Q.c3R.Pamp j t / Q.c3S.Pamp j (Q.c3S.tB j))| ≤
        Q.L.kLogPRate * (Q.c3S.sigma (j - 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k j / Q.c3S.sigma j) *
          (t - Q.c3S.tB j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ Q.n →
      0 ≤ Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tIn (Q.n + 1)) ∧
      Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tB j) ≤
        Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k j * Q.c3S.sigma (j - 1) * (t - Q.c3S.tB j)) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ Q.n →
      (2 / 3 - Q.L.kVarthetaFloor * Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k j ≤ Q.c3R.vartheta j t ∧
      Q.c3R.vartheta j t ≤ Q.c3S.vartheta j (Q.c3S.tIn (Q.n + 1))) ∧
    Q.c3R.vartheta 1 t = Q.P.sStar := by
  have hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i :=
    fun i hi ↦ StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH i hi
  have hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by omega)).1
  have hsε : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n + 1 → Q.c3S.sTilt Q.P Q.N1 Q.k q ≤ Q.epsS :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 hq).2
  have hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q := by
    intro q h1 hq
    rcases Nat.lt_or_ge q 2 with hlt | hge
    · rw [show q = 1 by omega, StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one];
          exact Q.hP.sStar_pos.le
    · exact (c3s_sTilt Q.hH Q.hsched q hge hq).1.le
  have hsep : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n → Q.c3S.sigma (q - 1) ≤ Q.epsS * Q.c3S.sigma q :=
    fun q h1 hq ↦ StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep Q.hH Q.hsched q h1 hq
  have hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i := fun i ↦ by
    rw [Q.Sn_Nlay]; linarith [c3s_one_lt_N Q.hH Q.hsched (i.val + 1) (by omega) (by omega)]
  have hel : ∀ i : Fin (Q.n + 1), i.val + 2 ≤ Q.n →
      (Q.c - Q.c3S.tIn (i.val + 2)) * Q.c3S.sigma i.val ≤ Q.W.CT := by
    intro i hi
    have h : Q.c - Q.c3S.tIn (i.val + 2) ≤ Q.W.CT / Q.c3S.sigma (i.val + 2 - 2) :=
      StageAnalysis.OldStrainDriftStatement.c3s_elapsed Q.hH Q.hsched Q.hW Q.hεs Q.hsmall Q.hεle
        Q.hlen
        (i.val + 2) (by omega) (by omega)
    rw [show i.val + 2 - 2 = i.val by omega, le_div_iff₀ (hσ i.val (by omega))] at h
    exact h
  have hchart := Q.charts_along (fun q h2 hq ↦ hsε q h2 (by omega))
      (fun q h1 hq ↦ hs0 q h1 (by omega))
    (fun q m h1 hqm hm ↦ c3s_sTilt_tail Q.hH Q.hsched q m h1 hqm (by omega))
  have hΩ := Q.e_Omega_family hN hsq (fun i hi ↦ by
    unfold RecCtx.eTiltCap
    exact c3s_Omega_dom Q.hH Q.hsched Q.hW Q.hDom Q.hε Q.hεs Q.hsmall Q.hεle i hi)
  have hρ := Q.e_rho_family hsq (fun t ht k hk ↦ hchart t (Ioo_subset_Icc_self ht) k hk)
    (fun kk i hki hi ↦ by
      unfold RecCtx.eThetaCap
      exact c3s_thetaCap_le_half_pi Q.hH Q.hsched Q.hW Q.hP Q.hεs Q.hsmall Q.hεle kk i hki hi)
    (fun i hi ↦ by
      unfold RecCtx.eThetaCap
      exact c3s_rho_dom Q.hH Q.hsched Q.hW Q.hDom Q.hP Q.hεs Q.hsmall i hi)
  have hidx := c3v_hidx_of Q.hW Q.one_le Q.hH Q.hsched
  have hϑ := c3v_vartheta_of Q.W Q.L Q.P Q.eps Q.epsS Q.N1 Q.k Q.hW Q.hL Q.hDom Q.hP Q.hPW
      Q.hεle Q.hεs Q.hsmall
    Q.hsched Q.n Q.lam Q.x Q.c Q.one_le hidx Q.hx0 Q.hx Q.hH
    (fun i hi ↦ c3s_vth_rate Q.hH Q.hsched Q.hW Q.hDom Q.hεs Q.hsmall Q.hεle i hi)
    (fun i hi ↦ c3s_vth_span Q.hH Q.hsched Q.hW Q.hεs Q.hsmall Q.hεle Q.hlen i hi) Q.hbox
  intro t ht
  refine ⟨?_, hρ t ht, (hϑ t ht).1, (hϑ t ht).2⟩
  intro j hj1 hjn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΩ t ht (i + 1) hj1 hjn
  set ii : Fin (Q.n + 1) := ⟨i, by omega⟩ with hii
  have hAPL := c3d_APL_of Q hN hσ hs0 hchart (Rρ := fun i' ↦ Q.dRhoRate i')
    (fun i' _ ↦ Q.d_rhoRate_nonneg hs0 i') (fun i' hi' t' ht' ↦
      Q.d_rho_drift hsq hchart i' (by omega) ht')
    (fun i' hi' ↦ by
      have h : (∑ kk : Fin (Q.n + 1), if kk < i' then
          (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (kk.val + 1)) *
            (∑ l : Fin (Q.n + 1),
              if kk < l ∧ l ≤ i' then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0)
          else 0) ≤ Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i'.val + 1) * Q.c3S.sigma i'.val :=
        c3s_rho_dom Q.hH Q.hsched Q.hW Q.hDom Q.hP Q.hεs Q.hsmall i' (by omega)
      have e : Q.dRhoRate i' = ∑ kk : Fin (Q.n + 1), if kk < i' then
          (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (kk.val + 1)) *
            (∑ l : Fin (Q.n + 1),
              if kk < l ∧ l ≤ i' then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0)
          else 0 := rfl
      rw [e]; exact h.trans (le_of_eq (by ring)))
    (fun i' hi' ↦ c3d_logPRate_le Q i' (by omega)) hel hsε hsep ii (by simp [hii]; omega) ht
  have eP : Q.c3R.Pamp (i + 1) t = Readings.Pamp (Q.x t) ii := Q.R_Pamp ii t
  have eA : Q.c3R.Aamp Q.P Q.N1 (i + 1) t = Readings.Aamp Q.Sn.P (Q.x t) ii := Q.R_Aamp ii t
  rw [eP, eA, Nat.add_sub_cancel]
  refine ⟨h1, h2, h3, h4, ?_, ?_, hAPL.1, hAPL.2.1⟩
  · rcases Nat.eq_zero_or_pos i with hz | hpos
    · subst hz; exact (c3d_A_layerOne Q hN hσ hs0 hsq hchart (by omega) ht).1
    · exact (hAPL.2.2 hpos).1
  · rcases Nat.eq_zero_or_pos i with hz | hpos
    · subst hz; exact (c3d_A_layerOne Q hN hσ hs0 hsq hchart (by omega) ht).2
    · exact (hAPL.2.2 hpos).2

namespace FullCtx

/-- Along the curve of a full context the amplitude of the layer below, layer `n - 1` of the curve,
stays positive, and its log moves from the planting value by at most `c3dLogPNum` times the
vorticity cap `2 CWall σ_n` over the gradient floor `(1 - 2ε) σ_n²`, per unit time. The caps come
from both bootstrap boxes. -/
private theorem c3p_logP_drift (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    (∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, 0 <
      Readings.Pamp (Q.x s) ⟨Q.n - 1, by have := Q.one_le; omega⟩) ∧
    |Real.log (Readings.Pamp (Q.x t) ⟨Q.n - 1, by have := Q.one_le; omega⟩ /
        Readings.Pamp (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨Q.n - 1, by have := Q.one_le; omega⟩)| ≤
      c3dLogPNum Q.toRec ⟨Q.n - 1, by have := Q.one_le; change Q.n - 1 < Q.n + 1; omega⟩ *
        (2 * Q.W.CWall * Q.c3S.sigma Q.n) /
        ((1 - 2 * Q.eps) * Q.c3S.sigma Q.n ^ 2) * (t - Q.c3S.tIn (Q.n + 1)) := by
  have h1 := Q.one_le
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, by omega⟩ with hp
  have hpv : p.val = Q.n - 1 := by simp [hp]
  have hp1 : p.val + 1 = Q.n := by simp [hp]; omega
  have hε14 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCW1 : 1 ≤ Q.W.CWall := Q.eA_one_le_CWall
  have hCv : 1 < Q.W.Cvth := Q.hW.Cvth_gt
  have hA0 : 0 ≤ Q.P.A0 := by linarith [Q.hP.one_le_A0]
  have hA0e : Q.Sn.P.A0 = Q.P.A0 := by
    unfold FullCtx.Sn FullCtx.c3pd
    rw [← InitGeneric.stageOut_P_eq, Skeleton.ReadoutDict.stageOut_P_A0_eq]
  have hσ : ∀ q : ℕ, q ≤ Q.n → 0 < Q.c3S.sigma q :=
    fun q hq ↦ StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH q hq
  have hσn : 0 < Q.c3S.sigma Q.n := hσ Q.n le_rfl
  have hσ2 : 0 < Q.c3S.sigma Q.n ^ 2 := by positivity
  have hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i := fun i ↦ by
    rw [show Q.Sn.P.Nlay i = N Q.P Q.N1 (i.val + 1) from Q.toRec.Sn_Nlay i]
    linarith [c3s_one_lt_N Q.hH Q.hsched (i.val + 1) (by omega) (by omega)]
  have hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q := by
    intro q hq1 hq
    rcases Nat.lt_or_ge q 2 with hlt | hge
    · rw [show q = 1 by omega, StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one];
          exact Q.hP.sStar_pos.le
    · exact (c3s_sTilt Q.hH Q.hsched q hge hq).1.le
  have hsε : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n → Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q ≤
      Q.toRec.epsS :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by change q ≤ Q.n at hq; omega)).2
  have hchart := Q.toRec.charts_along hsε (fun q hq1 hq ↦
      hs0 q hq1 (by change q ≤ Q.n at hq; omega))
    (fun q m hq1 hqm hm ↦ c3s_sTilt_tail Q.hH Q.hsched q m hq1 hqm (by change m ≤ Q.n at hm; omega))
  have hboxP : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
      1 - 2 * Q.eps ≤ Readings.Aamp Q.Sn.P (Q.x s) p / Q.c3S.sigma Q.n ^ 2 ∧
      Readings.Aamp Q.Sn.P (Q.x s) p / Q.c3S.sigma Q.n ^ 2 ≤ 1 + 2 * Q.eps ∧
      |(Q.x s).Omega p| ≤ 2 * Q.W.CWall * Q.c3S.sigma Q.n := by
    intro s hs
    have h2 : (Window.relTol (2 * Q.eps)).Mem
        (Q.c3R.Aamp Q.P Q.N1 (Q.n + 1 - 1) s / Q.c3R.sigma (Q.n + 1 - 1) ^ 2) :=
      (Q.bootB2_at hs).2.2
    have hb1 := Q.bootB1_at hs
    have hΩlo : -(2 * Q.eps * Q.c3R.sigma (Q.n + 1 - 1)) ≤ Q.c3R.Omega (Q.n + 1 - 1) s :=
      hb1.2.2.2.2.1
    have hΩhi : Q.c3R.Omega (Q.n + 1 - 1) s ≤ 2 * Q.W.CWall * Q.c3R.sigma (Q.n + 1 - 1) :=
      hb1.2.2.2.2.2.1
    rw [show Q.n + 1 - 1 = p.val + 1 by omega, Q.R_sigma] at h2 hΩlo hΩhi
    have eA : Q.c3R.Aamp Q.P Q.N1 (p.val + 1) s = Readings.Aamp Q.Sn.P (Q.x s) p :=
      Q.toRec.R_Aamp p s
    have eΩ : Q.c3R.Omega (p.val + 1) s = (Q.x s).Omega p := Q.toRec.R_Omega p s
    rw [eA, hp1] at h2
    rw [eΩ, hp1] at hΩlo hΩhi
    refine ⟨h2.1, h2.2, ?_⟩
    rw [abs_le]; constructor <;> nlinarith [hσn.le]
  have hP : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, 0 < Readings.Pamp (Q.x s) p := fun s hs ↦
    CarriedDrift.c3_Pamp_pos Q.Sn.P (fun l ↦ Q.c3S.sigma (l.val + 1)) (Q.x s) p
      (a := 2 * Q.eps) (by linarith)
      (by show 0 < Q.c3S.sigma (p.val + 1); rw [hp1]; exact hσn) (hN p)
      (by unfold ampRatio; change 1 - 2 * Q.eps ≤
           Readings.Aamp Q.Sn.P (Q.x s) p / Q.c3S.sigma (p.val + 1) ^
           2; rw [hp1]; exact (hboxP s hs).1)
  have hxI : ODE.SolvesOn _ _ (Q.c3S.tIn (Q.n + 1)) t Q.x := Q.toRec.hx'.mono le_rfl ht.2
  have hrate : ∀ s ∈ Ioo (Q.c3S.tIn (Q.n + 1)) t,
      |Readings.acoef Q.c3pd.pr.eta Q.Sn.P s (Q.x s) p * Readings.slope (Q.x s) p| ≤
        c3dLogPNum Q.toRec p * (2 * Q.W.CWall * Q.c3S.sigma (p.val + 1)) /
          ((1 - 2 * Q.eps) * Q.c3S.sigma (p.val + 1) ^ 2) := by
    intro s hs
    have hsI : s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    obtain ⟨hAlo, hAhi, hΩ⟩ := hboxP s hsI
    have hB0 : |Q.Sn.P.A0 * Real.sin
        (Real.arcsin (Readings.ehat Q.Sn.P (Q.x s) p 0) + (Q.x s).psi)| ≤
        Q.P.A0 * (2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q.toRec 0 p) := by
      rw [hA0e, abs_mul, abs_of_nonneg hA0]
      refine mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs).trans ?_) hA0
      have hrel : relTilt Q.Sn.P (Q.x s) 0 = tiltChart Q.Sn.P (Q.x s) 0 + (Q.x s).psi :=
        InitGrowth.relTilt_of_eq_zero _ _ rfl
      have e : Real.arcsin (Readings.ehat Q.Sn.P (Q.x s) p 0) + (Q.x s).psi =
          relTilt Q.Sn.P (Q.x s) 0 + OldStrainState.thetaIdx Q.Sn.P (Q.x s) 0 p := by
        rw [hrel]; unfold OldStrainState.thetaIdx tiltChart; ring
      rw [e]
      refine (abs_add_le _ _).trans
          (add_le_add ?_ (c3d_thetaIdx_of Q.toRec hsI 0 p (Fin.zero_le _)
            (by change p.val + 1 ≤ Q.n; omega)).2)
      obtain ⟨hlo, hhi⟩ :=
        Q.toRec.box_vth hsI 0 (by change (0 : Fin (Q.n + 1)).val + 1 ≤ Q.n; simp; omega)
      simp only [Fin.val_zero, zero_add] at hlo hhi
      change 1 / 2 * Q.W.cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 ≤ relTilt Q.Sn.P (Q.x s) 0 at hlo
      change relTilt Q.Sn.P (Q.x s) 0 ≤ 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 at hhi
      have hcoef : 0 < 2 * Q.W.Cvth - Q.W.cvth / 2 := by linarith [Q.hW.Cvth_gt, Q.hW.cvth_lt]
      have hprod : 0 ≤ (2 * Q.W.Cvth - Q.W.cvth / 2) * Q.c3S.sTilt Q.P Q.N1 Q.k 1 := by linarith
      have hs1 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k 1 := (mul_nonneg_iff_of_pos_left hcoef).1 hprod
      rw [abs_le]
      constructor <;> nlinarith [Q.hW.cvth_pos]
    have hb := c3d_abs_acoef_slope_le Q.c3pd.pr.eta Q.Sn.P s (Q.x s) p
        (hchart s hsI p (by change p.val + 1 ≤ Q.n; omega))
      (fun l hl ↦ hchart s hsI l (by have := Fin.lt_def.1 hl; change l.val + 1 ≤ Q.n; omega))
        (hP s hsI) hB0
      (capA := fun l ↦ (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2)
      (capθ := fun l ↦ RecCtx.eThetaCap Q.toRec l p)
      (capΩ := 2 * Q.W.CWall * Q.c3S.sigma Q.n)
      (Alo := (1 - 2 * Q.eps) * Q.c3S.sigma Q.n ^ 2)
      (mul_pos (by linarith) hσ2) ?_ ?_ ?_ ?_ hΩ ?_
    · refine hb.trans (le_of_eq ?_)
      rw [hp1]; rfl
    · intro l _
      have h := RecoverGParentCore.eta_mem_unit Q.hP (Q.Sn.P.Gam l * (s - Q.Sn.P.tin l))
      have e : Readings.ramp Q.c3pd.pr.eta Q.Sn.P s l =
          Q.P.eta (Q.Sn.P.Gam l * (s - Q.Sn.P.tin l)) := rfl
      rw [e, abs_le]
      exact ⟨by linarith [h.1], h.2⟩
    · intro l hl
      have hl2 : l.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hl; omega
      unfold Readings.Aamp
      exact mul_nonneg (mul_nonneg (hN l).le (norm_nonneg _))
          (c3d_Pamp_pos_of Q.toRec hN hσ hsI l hl2).le
    · intro l hl
      have hl2 : l.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hl; omega
      have h := (Q.toRec.box_old hsI l hl2).2.2.2
      have hσl : 0 < Q.c3S.sigma (l.val + 1) ^ 2 := by have := hσ (l.val + 1) (by omega); positivity
      change Readings.Aamp Q.Sn.P (Q.x s) l / Q.c3S.sigma (l.val + 1) ^ 2 ≤ 1 + 2 * Q.eps at h
      rwa [div_le_iff₀ hσl] at h
    · intro l hl
      exact (c3d_thetaIdx_of Q.toRec hsI l p hl.le (by change p.val + 1 ≤ Q.n; omega)).2
    · rwa [le_div_iff₀ hσ2] at hAlo
  have hdrift := c3d_abs_log_Pamp_le hxI p (fun s hs ↦ hP s ⟨hs.1, hs.2.trans ht.2⟩) hrate
      t ⟨ht.1, le_rfl⟩
  rw [hp1] at hdrift
  exact ⟨hP, hdrift⟩

/-- The log amplitude clause of part (d) for the layer below: along the curve its amplitude stays
positive, and its log moves from the landing value at `t_b(n) = t_in(n + 1)` by at most
`kLogPRate σ_{n-1}² s_n / σ_n` per unit time, by `c3d_logPRate_le_of_cap` with `C = CWall`. -/
private theorem c3p_parentP (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    0 < Q.c3R.Pamp Q.n t ∧
    |Real.log (Q.c3R.Pamp Q.n t / Q.c3S.Pamp Q.n (Q.c3S.tB Q.n))| ≤
      Q.L.kLogPRate * (Q.c3S.sigma (Q.n - 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n / Q.c3S.sigma Q.n) *
        (t - Q.c3S.tB Q.n) := by
  have h1 := Q.one_le
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, by omega⟩ with hp
  have hpv : p.val = Q.n - 1 := by simp [hp]
  have hp1 : p.val + 1 = Q.n := by simp [hp]; omega
  have H := Q.toRec.hHyp
  have hCW1 : 1 ≤ Q.W.CWall := Q.eA_one_le_CWall
  obtain ⟨hP, hdrift⟩ := Q.c3p_logP_drift ht
  have hkL : 2 * Q.W.CWall + 30 * Q.W.CWall * Q.W.Cvth ≤ Q.L.kLogPRate := by
    have hd1 := Q.hDom.kLogPRate_dom
    have hd2 := Q.hDom.kCalG_dom
    have h3 : 2 * Q.W.CWall ≤ max (2 * Q.W.CW) (max (2 * Q.W.CWall) (Q.W.vbar + 3 / 2)) :=
      le_max_of_le_right (le_max_left _ _)
    have h4 : 0 ≤ Q.L.kCalG := Q.hL.kCalG_pos.le
    nlinarith
  have hdom := c3d_logPRate_le_of_cap Q.toRec p (by rw [hp1]; exact le_rfl) Q.W.CWall hCW1 hkL
  change c3dLogPNum Q.toRec p * (2 * Q.W.CWall * Q.c3S.sigma (p.val + 1)) /
      ((1 - 2 * Q.eps) * Q.c3S.sigma (p.val + 1) ^ 2) ≤
      Q.L.kLogPRate * (Q.c3S.sigma p.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (p.val + 1) /
        Q.c3S.sigma (p.val + 1)) at hdom
  rw [hp1, hpv] at hdom
  have htB : Q.c3S.tB Q.n = Q.c3S.tIn (Q.n + 1) :=
    (H.times Q.n h1 (by change Q.n < Q.n + 1; omega)).2.2.2
  have ePt : Q.c3R.Pamp (p.val + 1) t = Readings.Pamp (Q.x t) p := Q.toRec.R_Pamp p t
  have eP0 : Readings.Pamp (Q.x (Q.c3S.tIn (Q.n + 1))) p =
      Q.c3S.Pamp (p.val + 1) (Q.c3S.tIn (Q.n + 1)) :=
    Q.toRec.x_tIn_Pamp p
  rw [hp1] at ePt eP0
  rw [htB, ePt, ← eP0]
  refine ⟨hP t ht, hdrift.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hdom (by linarith [ht.1])

/-- The gradient clause of part (d) for the layer below: along the curve its gradient ratio
`A_n / σ_n²` differs from its landing value by at most the gradient rate of (H) at stage `n` times
`t - t_b(n)`. -/
private theorem c3p_aDrift (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    |Q.c3R.Aamp Q.P Q.N1 Q.n t / Q.c3S.sigma Q.n ^ 2 - Q.c3S.Aamp Q.P Q.N1 Q.n (Q.c3S.tB Q.n) /
        Q.c3S.sigma Q.n ^ 2| ≤
      (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma (Q.c3S.sTilt Q.P Q.N1 Q.k) Q.n *
        (t - Q.c3S.tB Q.n) := by
  have h1 := Q.one_le
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, by omega⟩ with hp
  have hpv : p.val = Q.n - 1 := by simp [hp]
  have hp1 : p.val + 1 = Q.n := by simp [hp]; omega
  have H := Q.toRec.hHyp
  have hRate2 : ∀ q : ℕ, 2 ≤ q →
      (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma (Q.c3S.sTilt Q.P Q.N1 Q.k) q =
      Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k q * Q.c3S.sigma (q - 1) :=
        fun q hq ↦ (c3d_C_letters Q.toRec).2.1 q hq
  have hR1 : (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma
      (Q.c3S.sTilt Q.P Q.N1 Q.k) 1 =
      Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k 1 * Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1 :=
        c3d_aRate_one Q.toRec
  have hε0 : 0 ≤ Q.epsS := Q.hεs.le
  have hε14 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : Q.epsS ≤ 1 / 4 := Q.hsmall.epss_le_eps.trans hε14
  have hkC : 0 ≤ Q.L.kClock := Q.hL.kClock_pos.le
  have hkA : 0 ≤ Q.L.kARate := Q.hL.kARate_pos.le
  have hkL : 0 ≤ Q.L.kLogPRate := Q.hL.kLogPRate_pos.le
  have hkR : 0 ≤ Q.L.kRhoRate := Q.hL.kRhoRate_pos.le
  have hdomA := Q.hDom.kARate_dom
  have hdomH := Q.hDom.kAmpHold_dom2
  have hamp := Q.hsmall.ampHold_eps
  have hCW1 : 1 ≤ Q.W.CWall := Q.eA_one_le_CWall
  have hσ : ∀ q : ℕ, q ≤ Q.n → 0 < Q.c3S.sigma q :=
    fun q hq ↦ StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH q hq
  have hσn : 0 < Q.c3S.sigma Q.n := hσ Q.n le_rfl
  have hσp : 0 < Q.c3S.sigma (Q.n - 1) := hσ (Q.n - 1) (by omega)
  have hσ2 : 0 < Q.c3S.sigma Q.n ^ 2 := by positivity
  have hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i := fun i ↦ by
    rw [show Q.Sn.P.Nlay i = N Q.P Q.N1 (i.val + 1) from Q.toRec.Sn_Nlay i]
    linarith [c3s_one_lt_N Q.hH Q.hsched (i.val + 1) (by omega) (by omega)]
  have hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q := by
    intro q hq1 hq
    rcases Nat.lt_or_ge q 2 with hlt | hge
    · rw [show q = 1 by omega, StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one];
          exact Q.hP.sStar_pos.le
    · exact (c3s_sTilt Q.hH Q.hsched q hge hq).1.le
  have hsn : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := hs0 Q.n h1 (by omega)
  have hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n →
      0 < Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by change q ≤ Q.n at hq; omega)).1
  have hsε : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n → Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q ≤
      Q.toRec.epsS :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by change q ≤ Q.n at hq; omega)).2
  have hchart := Q.toRec.charts_along hsε (fun q hq1 hq ↦
      hs0 q hq1 (by change q ≤ Q.n at hq; omega))
    (fun q m hq1 hqm hm ↦ c3s_sTilt_tail Q.hH Q.hsched q m hq1 hqm (by change m ≤ Q.n at hm; omega))
  have htin : Q.c3S.tIn (Q.n + 1) ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨le_rfl, Q.hJ'.1⟩
  have htt : 0 ≤ t - Q.c3S.tIn (Q.n + 1) := by linarith [ht.1]
  have htB : Q.c3S.tB Q.n = Q.c3S.tIn (Q.n + 1) :=
    (H.times Q.n h1 (by change Q.n < Q.n + 1; omega)).2.2.2
  have hanch := H.A_anchor Q.n h1 (by change Q.n ≤ Q.n + 1 - 1; omega)
  change 1 - (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aTolLand ≤
      Q.c3S.Aamp Q.P Q.N1 Q.n (Q.c3S.tB Q.n) / Q.c3S.sigma Q.n ^ 2 ∧
    Q.c3S.Aamp Q.P Q.N1 Q.n (Q.c3S.tB Q.n) / Q.c3S.sigma Q.n ^ 2 ≤ 1 at hanch
  rw [htB] at hanch ⊢
  have eA0 : Q.c3S.Aamp Q.P Q.N1 (p.val + 1) (Q.c3S.tIn (Q.n + 1)) =
      Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p :=
    (Q.toRec.x_tIn_Aamp p).symm
  have eAt : Q.c3R.Aamp Q.P Q.N1 (p.val + 1) t = Readings.Aamp Q.Sn.P (Q.x t) p :=
    Q.toRec.R_Aamp p t
  rw [hp1] at eA0 eAt
  rw [eA0] at hanch ⊢
  rw [eAt]
  set r0 := Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p / Q.c3S.sigma Q.n ^ 2 with hr0
  obtain ⟨hP, hlogP⟩ := Q.c3p_logP_drift ht
  have hrho : |Readings.rho Q.Sn.P (Q.x t) p - Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p| ≤
      Q.toRec.dRhoRate p * (t - Q.c3S.tIn (Q.n + 1)) :=
    Q.toRec.d_rho_drift hsq hchart p (by change p.val + 1 ≤ Q.n; omega) ht
  set Dp := c3dLogPNum Q.toRec p * (2 * Q.W.CWall * Q.c3S.sigma Q.n) /
      ((1 - 2 * Q.eps) * Q.c3S.sigma Q.n ^ 2) with hDp
  set D := Q.toRec.dRhoRate p + Dp with hD
  obtain ⟨w, hrw, hw⟩ := c3d_ratio_exp_of Q.toRec p ht (hP t ht) (hP _ htin) hrho hlogP
  change Readings.Aamp Q.Sn.P (Q.x t) p / Q.c3S.sigma (p.val + 1) ^ 2 =
      Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p / Q.c3S.sigma (p.val + 1) ^ 2 *
        Real.exp w at hrw
  rw [hp1, ← hr0] at hrw
  replace hw : |w| ≤ D * (t - Q.c3S.tIn (Q.n + 1)) := by rw [hD, hDp]; exact hw
  have hkLd : 2 * Q.W.CWall + 30 * Q.W.CWall * Q.W.Cvth ≤ Q.L.kLogPRate := by
    have hd1 := Q.hDom.kLogPRate_dom
    have hd2 := Q.hDom.kCalG_dom
    have h3 : 2 * Q.W.CWall ≤ max (2 * Q.W.CW) (max (2 * Q.W.CWall) (Q.W.vbar + 3 / 2)) :=
      le_max_of_le_right (le_max_left _ _)
    have h4 : 0 ≤ Q.L.kCalG := Q.hL.kCalG_pos.le
    nlinarith
  have hDp : Dp ≤ Q.L.kLogPRate *
      (Q.c3S.sigma (Q.n - 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n / Q.c3S.sigma Q.n) := by
    have h := c3d_logPRate_le_of_cap Q.toRec p (by change p.val + 1 ≤ Q.n; omega)
        Q.W.CWall hCW1 hkLd
    change c3dLogPNum Q.toRec p * (2 * Q.W.CWall * Q.c3S.sigma (p.val + 1)) /
        ((1 - 2 * Q.eps) * Q.c3S.sigma (p.val + 1) ^ 2) ≤
      Q.L.kLogPRate * (Q.c3S.sigma p.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (p.val + 1) /
        Q.c3S.sigma (p.val + 1)) at h
    rw [hp1, hpv] at h
    rw [hDp]; exact h
  have hrhoD : Q.toRec.dRhoRate p ≤ Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n *
      Q.c3S.sigma (Q.n - 1) := by
    have h : (∑ kk : Fin (Q.n + 1), if kk < p then
        (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (kk.val + 1)) *
          (∑ l : Fin (Q.n + 1),
            if kk < l ∧ l ≤ p then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0)
        else 0) ≤ Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (p.val + 1) * Q.c3S.sigma p.val :=
      c3s_rho_dom Q.hH Q.hsched Q.hW Q.hDom Q.hP Q.hεs Q.hsmall p (by omega)
    rw [hp1, hpv] at h
    exact h
  have hlen : t - Q.c3S.tIn (Q.n + 1) ≤ Q.W.CS / Q.c3S.sigma (Q.n - 1) := by
    have h := Q.hJ'.2.2
    rw [show Q.n + 1 - 2 = Q.n - 1 by omega] at h
    linarith [ht.2]
  obtain ⟨B, hB0, haB, hDB, hBt⟩ : ∃ B : ℝ, 0 ≤ B ∧
      (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma (Q.c3S.sTilt Q.P Q.N1 Q.k) Q.n =
        Q.L.kARate * B ∧
      D ≤ Q.L.kARate / 2 * B ∧ B * (t - Q.c3S.tIn (Q.n + 1)) ≤ Q.epsS * Q.W.CS := by
    rcases Nat.lt_or_ge Q.n 2 with hn1 | hn2
    · have hn : Q.n = 1 := by omega
      have hp0 : Q.toRec.dRhoRate p = 0 := by
        have : p = 0 := Fin.ext (by rw [hpv, hn]; rfl)
        rw [this]; exact Q.toRec.d_rhoRate_zero
      refine ⟨Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1), ?_, ?_, ?_, ?_⟩
      · exact mul_nonneg (hs0 1 le_rfl (by omega)) (div_nonneg (sq_nonneg _) (hσ 1 (by omega)).le)
      · rw [hn, hR1]; ring
      · rw [hD, hp0, zero_add]
        rw [hn, show (1 : ℕ) - 1 = 0 by rfl] at hDp
        have hw0 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1) :=
          mul_nonneg (hs0 1 le_rfl (by omega)) (div_nonneg (sq_nonneg _) (hσ 1 (by omega)).le)
        have e : Q.L.kLogPRate * (Q.c3S.sigma 0 ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k 1 / Q.c3S.sigma 1) =
            Q.L.kLogPRate * (Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1)) := by
              ring
        have h3 : Q.L.kLogPRate *
            (Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1)) ≤
            Q.L.kARate / 2 * (Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hdomA, hkR]) hw0
        linarith only [hDp, e, h3]
      · have hσ0 := hσ 0 (by omega)
        have hσ1 := hσ 1 (by omega)
        have hsep1 : Q.c3S.sigma 0 ≤ Q.epsS * Q.c3S.sigma 1 := by
          have := StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep Q.hH Q.hsched 1
              le_rfl (by omega)
          rwa [Nat.sub_self] at this
        have hq : Q.c3S.sigma 0 / Q.c3S.sigma 1 ≤ Q.epsS := by rw [div_le_iff₀ hσ1]; exact hsep1
        have hq0 : 0 ≤ Q.c3S.sigma 0 / Q.c3S.sigma 1 := div_nonneg hσ0.le hσ1.le
        have hs1le : Q.c3S.sTilt Q.P Q.N1 Q.k 1 ≤ 1 := by
          rw [StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one]; exact Q.hP.sStar_lt_one.le
        have hel : (t - Q.c3S.tIn (Q.n + 1)) * Q.c3S.sigma 0 ≤ Q.W.CS := by
          have h := hlen
          rw [show Q.n - 1 = 0 by omega, le_div_iff₀ hσ0] at h; exact h
        have e2 : Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1) *
            (t - Q.c3S.tIn (Q.n + 1)) =
            Q.c3S.sTilt Q.P Q.N1 Q.k 1 *
              ((Q.c3S.sigma 0 / Q.c3S.sigma 1) * ((t - Q.c3S.tIn (Q.n + 1)) * Q.c3S.sigma 0)) := by
          ring
        rw [e2]
        have h4 : (Q.c3S.sigma 0 / Q.c3S.sigma 1) * ((t - Q.c3S.tIn (Q.n + 1)) * Q.c3S.sigma 0) ≤
            Q.epsS * Q.W.CS :=
          mul_le_mul hq hel (mul_nonneg htt hσ0.le) hε0
        calc Q.c3S.sTilt Q.P Q.N1 Q.k 1 * ((Q.c3S.sigma 0 / Q.c3S.sigma 1) *
            ((t - Q.c3S.tIn (Q.n + 1)) * Q.c3S.sigma 0))
            ≤ 1 * (Q.epsS * Q.W.CS) :=
              mul_le_mul hs1le h4 (mul_nonneg hq0 (mul_nonneg htt hσ0.le)) zero_le_one
          _ = Q.epsS * Q.W.CS := one_mul _
    · refine ⟨Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1),
          mul_nonneg hsn hσp.le, ?_, ?_, ?_⟩
      · rw [hRate2 Q.n hn2]; ring
      · have hsepn : Q.c3S.sigma (Q.n - 1) ≤ Q.epsS * Q.c3S.sigma Q.n :=
          StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep Q.hH Q.hsched Q.n h1 le_rfl
        have hX : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1) := mul_nonneg hsn hσp.le
        have hq : Q.c3S.sigma (Q.n - 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n / Q.c3S.sigma Q.n ≤
            Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1) := by
          rw [div_le_iff₀ hσn]
          have hσσ : Q.c3S.sigma (Q.n - 1) ≤ Q.c3S.sigma Q.n :=
            hsepn.trans (mul_le_of_le_one_left hσn.le (by linarith only [hε4]))
          have := mul_le_mul_of_nonneg_right hσσ hX
          linear_combination this
        have h2' := hDp.trans (mul_le_mul_of_nonneg_left hq hkL)
        have h3 : (Q.L.kRhoRate + Q.L.kLogPRate) *
            (Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1)) ≤
            Q.L.kARate / 2 * (Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hdomA]) hX
        rw [hD]; linarith only [hrhoD, h2', h3]
      · have hsεn : Q.c3S.sTilt Q.P Q.N1 Q.k Q.n ≤ Q.epsS :=
          (c3s_sTilt Q.hH Q.hsched Q.n hn2 (by omega)).2
        have hel : (t - Q.c3S.tIn (Q.n + 1)) * Q.c3S.sigma (Q.n - 1) ≤ Q.W.CS := by
          rw [le_div_iff₀ hσp] at hlen; exact hlen
        calc Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1) * (t - Q.c3S.tIn (Q.n + 1))
            = Q.c3S.sTilt Q.P Q.N1 Q.k Q.n *
              ((t - Q.c3S.tIn (Q.n + 1)) * Q.c3S.sigma (Q.n - 1)) := by ring
          _ ≤ Q.epsS * Q.W.CS := mul_le_mul hsεn hel (mul_nonneg htt hσp.le) hε0
  have hK4 : Q.L.kARate * Q.W.CT * Q.epsS ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hdomH hε0
    have hcε := mul_nonneg hkC hε0
    have e : (Q.L.kClock + Q.L.kARate * Q.W.CT) * Q.epsS = Q.L.kClock * Q.epsS +
        Q.L.kARate * Q.W.CT * Q.epsS := by ring
    linarith only [h, hcε, hamp, hε14, e]
  have hCT : Q.W.CT = 2 * Q.W.CS := rfl
  set v := D * (t - Q.c3S.tIn (Q.n + 1)) with hv
  have hvle : v ≤ Q.L.kARate / 2 * B * (t - Q.c3S.tIn (Q.n + 1)) := by
    rw [hv]; exact mul_le_mul_of_nonneg_right hDB htt
  have hv8 : v ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hBt (by linarith only [hkA] : 0 ≤ Q.L.kARate / 2)
    have e : Q.L.kARate / 2 * B * (t - Q.c3S.tIn (Q.n + 1)) =
        Q.L.kARate / 2 * (B * (t - Q.c3S.tIn (Q.n + 1))) := by ring
    have e2 : Q.L.kARate / 2 * (Q.epsS * Q.W.CS) = (Q.L.kARate * Q.W.CT * Q.epsS) / 4 := by
      rw [hCT]; ring
    linarith only [hvle, h, e, e2, hK4]
  have hr0' : r0 ≤ 5 / 4 := by linarith [hanch.2]
  have hr00 : 0 ≤ r0 := by
    rw [hr0]
    exact div_nonneg
        (by unfold Readings.Aamp; exact mul_nonneg
             (mul_nonneg (hN p).le (norm_nonneg _)) (hP _ htin).le) hσ2.le
  refine c3d_ratio_drift_abs hrw hr00 hr0' hw hv8 ?_
  rw [haB]
  have h0 : 0 ≤ Q.L.kARate * B * (t - Q.c3S.tIn (Q.n + 1)) := mul_nonneg (mul_nonneg hkA hB0) htt
  have e : Q.L.kARate / 2 * B * (t - Q.c3S.tIn (Q.n + 1)) =
      (Q.L.kARate * B * (t - Q.c3S.tIn (Q.n + 1))) / 2 := by ring
  linarith only [hvle, h0, e]

/-- Along the curve of a full context, `log |ζ_j|` of every landed layer `1 ≤ j ≤ n` rises from its
planting value at most at the rate `kRhoRate s_j σ_{j-1}`. -/
private theorem d_rhoTin (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (j : ℕ)
    (hj1 : 1 ≤ j) (hjn : j ≤ Q.n) :
    Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tIn (Q.n + 1)) ≤
      Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k j * Q.c3S.sigma (j - 1) *
        (t - Q.c3S.tIn (Q.n + 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  have hin : i < Q.n + 1 := by omega
  have hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n →
      0 < Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by change q ≤ Q.n at hq; omega)).1
  have hsε : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n → Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q ≤
      Q.toRec.epsS :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by change q ≤ Q.n at hq; omega)).2
  have hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.toRec.n →
      0 ≤ Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q := by
    intro q h1 hq
    change q ≤ Q.n at hq
    rcases Nat.lt_or_ge q 2 with hlt | hge
    · rw [show q = 1 by omega]
      change 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k 1
      rw [StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one]; exact Q.hP.sStar_pos.le
    · exact (c3s_sTilt Q.hH Q.hsched q hge (by omega)).1.le
  have hchart := Q.toRec.charts_along hsε hs0
    (fun q m h1 hqm hm ↦ c3s_sTilt_tail Q.hH Q.hsched q m h1 hqm (by change m ≤ Q.n at hm; omega))
  have hd : |Readings.rho Q.Sn.P (Q.x t) ⟨i, hin⟩ -
      Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨i, hin⟩| ≤
      Q.toRec.dRhoRate ⟨i, hin⟩ * (t - Q.c3S.tIn (Q.n + 1)) :=
    Q.toRec.d_rho_drift hsq hchart ⟨i, hin⟩ (by change i + 1 ≤ Q.n; omega) (t := t) ht
  have hdom : Q.toRec.dRhoRate ⟨i, hin⟩ ≤ Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i + 1) *
      Q.c3S.sigma i := by
    have h : (∑ kk : Fin (Q.n + 1), if kk < ⟨i, hin⟩ then
          (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (kk.val + 1)) *
            (∑ l : Fin (Q.n + 1), if kk < l ∧ l ≤ ⟨i, hin⟩ then
              2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0)
          else 0) ≤ Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i + 1) * Q.c3S.sigma i :=
      c3s_rho_dom Q.hH Q.hsched Q.hW Q.hDom Q.hP Q.hεs Q.hsmall ⟨i, hin⟩
              (by change i + 1 ≤ Q.n; omega)
    exact h
  have e1 : Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨i, hin⟩ =
      Q.c3S.rho (i + 1) (Q.c3S.tIn (Q.n + 1)) :=
    Q.toRec.x_tIn_rho ⟨i, hin⟩
  have e2 : Q.c3R.rho (i + 1) t = Readings.rho Q.Sn.P (Q.x t) ⟨i, hin⟩ := Q.toRec.R_rho ⟨i, hin⟩ t
  rw [e1, ← e2] at hd
  have htt : 0 ≤ t - Q.c3S.tIn (Q.n + 1) := by linarith [ht.1]
  have := (abs_le.1 hd).2
  rw [Nat.add_sub_cancel]
  exact this.trans (mul_le_mul_of_nonneg_right hdom htt)

end FullCtx

namespace FullCtx

/-- The letter condition `1 - kZeta2 εs ≤ (1 - kZetaLen εs)(1 - (3 Cϑ εs)² / 2)`: a covector of
length at least `1 - kZetaLen εs` and tilt at most `3 Cϑ εs` has vertical component at least
`1 - kZeta2 εs`. -/
def C3zZeta2Dom (W : StageWindows) (L : StageLetters) (εs : ℝ) : Prop :=
  1 - L.kZeta2 * εs ≤ (1 - L.kZetaLen * εs) * (1 - (3 * W.Cvth * εs) ^ 2 / 2)

/-- The landing clause for the length of the layer below: along the curve `|ζ_n| ≥ 1 - kRhoLand εs`,
since `log |ζ_n|` does not fall below its planting value and that value is at least `-kRhoLand εs`
by (H). -/
private theorem c3z_parent_len (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    1 - Q.L.kRhoLand * Q.epsS ≤ ‖Q.c3R.zeta Q.n t‖ := by
  have h1 := Q.one_le
  have hρ := ((main_of Q.toRec t ht).2.1 Q.n h1 le_rfl).1
  rw [toRec_S, toRec_R, toRec_n] at hρ
  have hland := (Q.toRec.hHyp).land_rho.1
  rw [toRec_S, toRec_n, toRec_W, toRec_L, toRec_P, toRec_epsS,
      show Q.n + 1 - 1 = Q.n by omega] at hland
  have hlo : -(Q.L.kRhoLand * Q.epsS) ≤ Q.c3R.rho Q.n t := by
    have : (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).rhoLandLo = -(Q.L.kRhoLand * Q.epsS) := rfl
    linarith
  have hpos : 0 < ‖Q.c3R.zeta Q.n t‖ := by
    have h := (Q.bootB1_at ht).2.2.2.2.2.2.1
    rw [show Q.n + 1 - 1 = Q.n by omega] at h
    linarith
  have heq : ‖Q.c3R.zeta Q.n t‖ = Real.exp (Q.c3R.rho Q.n t) := by
    unfold SkeletonReadout.rho; rw [Real.exp_log hpos]
  rw [heq]
  calc 1 - Q.L.kRhoLand * Q.epsS ≤ -(Q.L.kRhoLand * Q.epsS) + 1 := by linarith
    _ ≤ Real.exp (-(Q.L.kRhoLand * Q.epsS)) := Real.add_one_le_exp _
    _ ≤ Real.exp (Q.c3R.rho Q.n t) := Real.exp_le_exp.2 hlo

/-- Along the curve every landed layer `1 ≤ j ≤ n` keeps `|ζ_j| ≥ 1 - kZetaLen εs`: its length does
not decrease from planting, and (H) gives the floor at planting. -/
private theorem c3z_len_floor (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ Q.n) : 1 - Q.L.kZetaLen * Q.epsS ≤ ‖Q.c3R.zeta j t‖ := by
  have hρ := ((main_of Q.toRec t ht).2.1 j hj1 hjn).1
  rw [toRec_S, toRec_R, toRec_n] at hρ
  have hlen := ((Q.toRec.hHyp).zeta_len j hj1 (by rw [toRec_n]; omega)).1
  rw [toRec_S, toRec_n, toRec_W, toRec_L, toRec_P, toRec_epsS] at hlen
  have hlenLo : (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).lenLo = 1 - Q.L.kZetaLen * Q.epsS := rfl
  rw [hlenLo] at hlen
  obtain ⟨i, rfl⟩ : ∃ i : Fin (Q.n + 1), j = i.val + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
  have hzR : Q.c3R.zeta (i.val + 1) t = Readings.zeta Q.Sn.P (Q.x t) i := Q.toRec.R_zeta i t
  have hz : Q.c3R.zeta (i.val + 1) t ≠ 0 := by
    rw [hzR]; exact Q.toRec.c3_zeta_ne_zero ht i
  have hpos : 0 < ‖Q.c3R.zeta (i.val + 1) t‖ := norm_pos_iff.2 hz
  by_cases h0 : ‖Q.c3S.zeta (i.val + 1) (Q.c3S.tIn (Q.n + 1))‖ ≤ 0
  · linarith [norm_nonneg (Q.c3R.zeta (i.val + 1) t)]
  · have hpos0 : 0 < ‖Q.c3S.zeta (i.val + 1) (Q.c3S.tIn (Q.n + 1))‖ := lt_of_not_ge h0
    have e1 : ‖Q.c3R.zeta (i.val + 1) t‖ = Real.exp (Q.c3R.rho (i.val + 1) t) := by
      unfold SkeletonReadout.rho; rw [Real.exp_log hpos]
    have e2 : ‖Q.c3S.zeta (i.val + 1) (Q.c3S.tIn (Q.n + 1))‖ =
        Real.exp (Q.c3S.rho (i.val + 1) (Q.c3S.tIn (Q.n + 1))) := by
      unfold SkeletonReadout.rho; rw [Real.exp_log hpos0]
    rw [e1]; rw [e2] at hlen
    exact hlen.trans (Real.exp_le_exp.2 (by linarith))

/-- The vertical component clause of part (d): under `C3zZeta2Dom` and the tilt cap `3 Cϑ εs`,
every landed layer `1 ≤ j ≤ n` keeps `ζ_j(1) ≥ 1 - kZeta2 εs` along the curve, since
`ζ_j(1) ≥ |ζ_j| cos` of the tilt. -/
private theorem c3z_zeta2_floor (Q : FullCtx) (hZ : C3zZeta2Dom Q.W Q.L Q.epsS)
    (htilt : ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ i : Fin (Q.n + 1), i.val + 1 ≤ Q.n →
      |tiltChart Q.Sn.P (Q.x t) i| ≤ 3 * Q.W.Cvth * Q.epsS)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ Q.n) :
    1 - Q.L.kZeta2 * Q.epsS ≤ (Q.c3R.zeta j t) 1 := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin (Q.n + 1), j = i.val + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
  have hlen := c3z_len_floor Q ht (i.val + 1) hj1 hjn
  have hzR : Q.c3R.zeta (i.val + 1) t = Readings.zeta Q.Sn.P (Q.x t) i := Q.toRec.R_zeta i t
  rw [hzR] at hlen ⊢
  have h2 : 0 < Readings.zeta Q.Sn.P (Q.x t) i 1 := Q.c3_charts t ht i (by omega)
  have hΦ : |tiltChart Q.Sn.P (Q.x t) i| ≤ 3 * Q.W.Cvth * Q.epsS := htilt t ht i (by omega)
  have hCv : 3 * Q.W.Cvth * Q.epsS ≤ 3 / 8 := by
    have := Q.toRec.Cvth_epss_small; rw [toRec_W, toRec_epsS] at this; linarith
  have hΦlt : 3 * Q.W.Cvth * Q.epsS < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos := RecoverGParent.zeta2_ge_norm_mul_cos Q.Sn.P (Q.x t) i h2 hΦ hΦlt
  have hcos2 : 1 - (3 * Q.W.Cvth * Q.epsS) ^ 2 / 2 ≤ Real.cos (3 * Q.W.Cvth * Q.epsS) :=
    Real.one_sub_sq_div_two_le_cos
  have hΦ0 : 0 ≤ 3 * Q.W.Cvth * Q.epsS := (abs_nonneg _).trans hΦ
  have hc0 : 0 ≤ 1 - (3 * Q.W.Cvth * Q.epsS) ^ 2 / 2 := by nlinarith
  have hl0 : 0 ≤ 1 - Q.L.kZetaLen * Q.epsS ∨ 1 - Q.L.kZetaLen * Q.epsS < 0 := le_or_gt 0 _
  unfold C3zZeta2Dom at hZ
  rcases hl0 with _ | hl0
  · calc 1 - Q.L.kZeta2 * Q.epsS ≤
          (1 - Q.L.kZetaLen * Q.epsS) * (1 - (3 * Q.W.Cvth * Q.epsS) ^ 2 / 2) := hZ
      _ ≤ ‖Readings.zeta Q.Sn.P (Q.x t) i‖ * Real.cos (3 * Q.W.Cvth * Q.epsS) :=
          mul_le_mul hlen hcos2 hc0 (norm_nonneg _)
      _ ≤ Readings.zeta Q.Sn.P (Q.x t) i 1 := hcos
  · have : (1 - Q.L.kZetaLen * Q.epsS) * (1 - (3 * Q.W.Cvth * Q.epsS) ^ 2 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hl0.le hc0
    linarith

/-- The letter condition `C3zZeta2Dom` follows from `kZetaLen + T + 5 Cϑ ≤ kZeta2` with `T ≥ 0`,
`kZetaLen ≥ 0` and `8 Cϑ εs ≤ 1`. -/
private theorem c3z_Zeta2Dom_of {W : StageWindows} {L : StageLetters} {εs T : ℝ}
    (hCvth : 0 ≤ W.Cvth)
    (hlen : 0 ≤ L.kZetaLen) (hεs : 0 ≤ εs) (hCv : 8 * W.Cvth * εs ≤ 1) (hT : 0 ≤ T)
    (h : L.kZetaLen + T + 5 * W.Cvth ≤ L.kZeta2) : C3zZeta2Dom W L εs := by
  unfold C3zZeta2Dom
  have h1 : (9 / 2) * W.Cvth ^ 2 * εs ≤ 5 * W.Cvth := by nlinarith
  have h2 : (1 - L.kZetaLen * εs) * (1 - (3 * W.Cvth * εs) ^ 2 / 2) =
      1 - L.kZetaLen * εs - (9 / 2) * W.Cvth ^ 2 * εs * εs +
        L.kZetaLen * εs * ((9 / 2) * W.Cvth ^ 2 * εs * εs) := by
    linarith
  rw [h2]
  have h3 : 0 ≤ L.kZetaLen * εs * ((9 / 2) * W.Cvth ^ 2 * εs * εs) := by positivity
  have h4 : (L.kZetaLen + (9 / 2) * W.Cvth ^ 2 * εs) * εs ≤ L.kZeta2 * εs :=
    mul_le_mul_of_nonneg_right (by linarith) hεs
  nlinarith

end FullCtx

/-- Every clause of `OldStrainDriftAlong` in a full context: the drift of the older vorticities, of
`log |ζ_j|`, of the amplitudes and of the gradient ratios of all landed layers, the hold of the
older gradient ratios, the floors of the relative tilts and of the vertical components, and the
landing values `|ζ_n| ≥ 1 - kRhoLand εs`, `|A_n / σ_n² - 1| ≤ kEpsA εs` and the `κ` window of the
layer below. The older layers come from `main_of` on `toRec`, the layer below from `c3p_parentP`,
`c3p_aDrift`, `c3z_parent_len`, `c3k_parent_epsA` and `c3k_kappa_of`. -/
private theorem full_main_of (Q : FullCtx) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
    (∀ j : ℕ, 1 ≤ j → j + 1 ≤ Q.n →
      Q.c3S.Omega j (Q.c3S.tIn (Q.n + 1)) ≤ Q.c3R.Omega j t ∧
      Q.c3R.Omega j t - Q.c3S.Omega j (Q.c3S.tB (j + 1)) ≤
        Q.L.kOmRate * Q.c3S.sigma j ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (j + 1) *
          (t - Q.c3S.tB (j + 1)) ∧
      (1 / 3 - Q.L.kOmegaLand * Q.epsS) * Q.c3S.sigma j ≤ Q.c3R.Omega j t ∧
      Q.c3R.Omega j t ≤
        (1 + Q.W.vbar + Q.L.kOmegaLand * Q.epsS) * Q.c3S.sigma j +
          Q.L.kOmRate * Q.c3S.sigma j ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (j + 1) *
            (t - Q.c3S.tB (j + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ Q.n →
      0 ≤ Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tIn (Q.n + 1)) ∧
      Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tIn (Q.n + 1)) ≤
        Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k j * Q.c3S.sigma (j - 1) *
          (t - Q.c3S.tIn (Q.n + 1)) ∧
      Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tB j) ≤
        Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k j * Q.c3S.sigma (j - 1) * (t - Q.c3S.tB j) ∧
      0 < Q.c3R.Pamp j t ∧
      |Real.log (Q.c3R.Pamp j t / Q.c3S.Pamp j (Q.c3S.tB j))| ≤
        Q.L.kLogPRate * (Q.c3S.sigma (j - 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k j / Q.c3S.sigma j) *
          (t - Q.c3S.tB j) ∧
      |Q.c3R.Aamp Q.P Q.N1 j t / Q.c3S.sigma j ^ 2 - Q.c3S.Aamp Q.P Q.N1 j (Q.c3S.tB j) /
          Q.c3S.sigma j ^ 2| ≤
        (if j = 1 then Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k 1 * Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1
          else Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k j * Q.c3S.sigma (j - 1)) * (t - Q.c3S.tB j)) ∧
    (∀ j : ℕ, 1 ≤ j → j + 1 ≤ Q.n →
      1 - Q.L.kAmpHold * Q.epsS ≤ Q.c3R.Aamp Q.P Q.N1 j t / Q.c3S.sigma j ^ 2 ∧
      Q.c3R.Aamp Q.P Q.N1 j t / Q.c3S.sigma j ^ 2 ≤ 1 + Q.L.kAmpHold * Q.epsS) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ Q.n →
          (2 / 3 - Q.L.kVarthetaFloor * Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k j ≤ Q.c3R.vartheta j t) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ Q.n → 1 - Q.L.kZeta2 * Q.epsS ≤ (Q.c3R.zeta j t) 1) ∧
    1 - Q.L.kRhoLand * Q.epsS ≤ ‖Q.c3R.zeta Q.n t‖ ∧
    |Q.c3R.Aamp Q.P Q.N1 Q.n t / Q.c3S.sigma Q.n ^ 2 - 1| ≤ Q.L.kEpsA * Q.epsS ∧
    (1 - Q.L.kKappa * Q.epsS) * sinTilt Q.P Q.N1 Q.k Q.c3S (Q.n + 1) ≤ kappa Q.c3R (Q.n + 1) t ∧
    kappa Q.c3R (Q.n + 1) t ≤ sinTilt Q.P Q.N1 Q.k Q.c3S (Q.n + 1) := by
  have hnn : Q.toRec.n = Q.n := rfl
  have hO := main_of Q.toRec
  have hN : ∀ i : Fin (Q.toRec.n + 1), 0 < Q.toRec.Sn.P.Nlay i := fun i ↦ by
    rw [Q.toRec.Sn_Nlay]
    exact lt_trans one_pos (c3s_one_lt_N Q.hH Q.hsched (i.val + 1) (by omega)
        (by have := i.isLt; omega))
  have hσ : ∀ i : ℕ, i ≤ Q.toRec.n → 0 < Q.toRec.c3S.sigma i :=
    fun i hi ↦ StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH i hi
  have hs0' : ∀ q : ℕ, 1 ≤ q → q ≤ Q.toRec.n + 1 →
      0 ≤ Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q := by
    intro q hq1 hq
    rcases Nat.lt_or_ge q 2 with hlt | hge
    · rw [show q = 1 by omega]
      change 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k 1
      rw [StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one]; exact Q.hP.sStar_pos.le
    · exact (c3s_sTilt Q.hH Q.hsched q hge (by omega)).1.le
  have hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n →
      0 < Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by change q ≤ Q.n at hq; omega)).1
  have hsε : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n → Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q ≤
      Q.toRec.epsS :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by change q ≤ Q.n at hq; omega)).2
  have hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.toRec.n →
      0 ≤ Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q := by
    grind
  have hchart := Q.toRec.charts_along hsε hs0
    (fun q m h1 hqm hm ↦ c3s_sTilt_tail Q.hH Q.hsched q m h1 hqm (by change m ≤ Q.n at hm; omega))
  have hang : ∀ kk i : Fin (Q.toRec.n + 1), kk < i → i.val + 1 ≤ Q.toRec.n →
      Q.toRec.eThetaCap kk i ≤ Real.pi / 2 :=
    fun kk i hki hi ↦ by
      unfold RecCtx.eThetaCap
      exact c3s_thetaCap_le_half_pi Q.hH Q.hsched Q.hW Q.hP Q.hεs Q.hsmall Q.hεle kk i hki
          (by change i.val + 1 ≤ Q.n at hi; omega)
  have hdom : ∀ i : Fin (Q.toRec.n + 1), i.val + 1 ≤ Q.toRec.n →
      (∑ kk : Fin (Q.toRec.n + 1), if kk < i then
          (1 : ℝ) * (2 * Q.toRec.W.CW * Q.toRec.c3S.sigma (kk.val + 1)) *
              Q.toRec.eThetaCap kk i else 0) ≤
        Q.toRec.L.kRhoRate * Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k (i.val + 1) *
              Q.toRec.c3S.sigma i.val :=
    fun i hi ↦ by
      unfold RecCtx.eThetaCap
      exact c3s_rho_dom Q.hH Q.hsched Q.hW Q.hDom Q.hP Q.hεs Q.hsmall i
          (by change i.val + 1 ≤ Q.n at hi; omega)
  have hZ : FullCtx.C3zZeta2Dom Q.W Q.L Q.epsS :=
    FullCtx.c3z_Zeta2Dom_of (lt_trans one_pos Q.hW.Cvth_gt).le Q.hL.kZetaLen_pos.le Q.hεs.le
      Q.toRec.Cvth_epss_small
      (sq_nonneg ((Q.L.kTheta0 + Q.L.kPsi) * Q.P.sStar)) Q.hDom.kZeta2_dom3
  intro t ht
  have hOt := hO t ht
  have hG := hOt.1
  have hρ := hOt.2.1
  have hϑ := hOt.2.2.1
  refine ⟨fun j hj1 hjn ↦ ?_, fun j hj1 hjn ↦ ?_, fun j hj1 hjn ↦ ?_, fun j hj2 hjn ↦
      (hϑ j hj2 hjn).1,
    fun j hj1 hjn ↦ Q.c3z_zeta2_floor hZ Q.c3t_tilt_cap ht j hj1 hjn, Q.c3z_parent_len ht,
      Q.c3k_parent_epsA ht,
    Q.toRec.c3k_kappa_of hsq hchart hang hdom ht⟩
  · obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := hG j hj1 hjn
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨hρ0, hρB⟩ := hρ j hj1 hjn
    refine ⟨hρ0, Q.d_rhoTin ht j hj1 hjn, hρB, ?_, ?_, ?_⟩
    rotate_left 2
    · change _ ≤ (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma
          (Q.c3S.sTilt Q.P Q.N1 Q.k)
          j * (t - Q.c3S.tB j)
      rcases Nat.lt_or_ge (j + 1) (Q.n + 1) with hOld' | hpar
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
        have h := c3d_aDrift_of Q.toRec hN hσ hs0' hsq hchart ⟨i, by omega⟩
            (by change i + 2 ≤ Q.n; omega) ht
        have eA : Q.c3R.Aamp Q.P Q.N1 (i + 1) t = Readings.Aamp Q.Sn.P (Q.x t) ⟨i, by omega⟩ :=
          Q.toRec.R_Aamp ⟨i, by omega⟩ t
        rw [eA]; exact h
      · have : j = Q.n := by omega
        subst this; exact Q.c3p_aDrift ht
    · rcases Nat.lt_or_ge (j + 1) (Q.n + 1) with hOld' | hpar
      · exact (hG j hj1 (by omega)).2.2.2.2.2.2.1
      · have : j = Q.n := by omega
        subst this; exact (Q.c3p_parentP ht).1
    · rcases Nat.lt_or_ge (j + 1) (Q.n + 1) with hOld' | hpar
      · exact (hG j hj1 (by omega)).2.2.2.2.2.2.2
      · have : j = Q.n := by omega
        subst this; exact (Q.c3p_parentP ht).2
  · obtain ⟨-, -, -, -, h5, h6, -, -⟩ := hG j hj1 hjn
    exact ⟨h5, h6⟩

end OldStrainDriftAlongStatement

open StageAnalysis.OldStrainDriftAlongStatement in
/-- Part (d) of Lemma 4.13 along an arbitrary solution of the stage field. Under the standing
hypotheses, for every stage `n + 1 ≥ 2`, kick `λ ∈ [0, λmax]` and curve `x` that starts at the
planted state, agrees with the protocol readout at planting, solves the stage field on
`[t_in(n + 1), c]`, satisfies (H) at planting and keeps both bootstrap boxes, the readout of `x`
obeys the drift bounds of `OldStrainDriftAlong`. -/
theorem OldStrainDriftAlongStatement.proof : OldStrainDriftAlongStatement := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hk hsched n lam hlam x c h1
      hsig htIn htA htOne
    htB hx0 hagree hpsi hx hH hJ hB _ t ht
  exact full_main_of ⟨⟨W, L, P, ε, εs, N1, k, hW, hL, hDom, hP, hPW, hε, hεle, hεs, hsmall, hk,
      hsched, n, lam, hlam, x,
    c, h1, hsig, htIn, htA, htOne, htB, hx0, hagree, hpsi, hx, hH⟩, hJ, hB⟩ t ht

open StageAnalysis.OldStrainDriftStatement in
/-- Part (d) of Lemma 4.13 on the kick family: the older vorticities, lengths, amplitudes and tilts
drift at most as the letters allow, the layer below keeps `|ζ| ≥ 1 - kRhoLand εs` and
`|epsA| ≤ kEpsA εs`, and the newest layer has `(1 - kKappa εs) sin s_m ≤ κ ≤ sin s_m`. From the
drift bounds along arbitrary solutions (`OldStrainDriftAlongStatement.proof`) and
`c3_closed_main`. -/
theorem OldStrainDriftStatement.proof : OldStrainDriftStatement := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hk hsched m hnd lam hlam t' h2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hnd
  exact c3_closed_main OldStrainDriftAlongStatement.proof W L P ε εs N1 k hW hL hDom hP hPW hε
    hεle hεs hsmall hk hsched n hnd lam hlam t' h2

end AffineCore.StageAnalysis
end
