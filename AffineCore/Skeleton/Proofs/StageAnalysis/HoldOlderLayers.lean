/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Skeleton.Framework.StageAux.ReadoutRates
import AffineCore.Skeleton.Framework.StageAux.FamilyWindow
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline
import BoussinesqBlowup.ReducedSystem.Prufer
import CAS.CEGA

/-!
# Step H (ii), the older layers during a stage

We prove `HoldOlderLayersStatement`. During stage `m ≥ 2` the polar angles of the older layers stay
negative and below `3 Cϑ s_{j+1}`, their vorticities increase by at most the letter rates and by
`ε σ_j`, `log |ζ_j|`, the log amplitudes and the gradient ratios drift at most at the letter rates
and by `ε`, and the relative tilts stay below `(1 + kVarthetaHi εs) s_j` and decrease, at most at an
exponential rate. The first layer keeps the tilt `s_*` from the base.

`core` derives these bounds for any readout from (H), the bootstrap and Lemma 4.13
(a), (c) and (d), using the derivative laws `Ω_j' = -A_j sin φ_j` and `ϑ_j' = Σ_{j-1} - Σ_j`. The
proof applies it to the member of the kick family at the landing root and carries the result to the
protocol of record with `transport`, since the two agree on the stage and before it.
-/

public section

noncomputable section

open Set
open scoped ContDiff
open BoussinesqBlowup

namespace AffineCore.StageAnalysis

namespace HoldOlderLayersStatement

/-- A Grönwall bound in reverse time. If `f` is continuous on `[a, b]` with `f' ≥ -R f` inside, then
`f(t) ≤ f(t') e^{R (t' - t)}` for `a ≤ t ≤ t' ≤ b`. It gives the exponential clause on the decrease
of the relative tilts. -/
private theorem exp_bound {f f' : ℝ → ℝ} {a b R : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hR : ∀ t ∈ Ioo a b, -(R * f t) ≤ f' t) :
    ∀ t t' : ℝ, a ≤ t → t ≤ t' → t' ≤ b → f t ≤ f t' * Real.exp (R * (t' - t)) := by
  intro t t' hat htt htb
  have hgc : ContinuousOn (fun s ↦ f s * Real.exp (R * s)) (Icc a b) :=
    hc.mul (Continuous.continuousOn (by fun_prop))
  have hgd : ∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ f s * Real.exp (R * s))
      (f' s * Real.exp (R * s) + f s * (Real.exp (R * s) * R)) s := by
    intro s hs
    have he : HasDerivAt (fun s ↦ Real.exp (R * s)) (Real.exp (R * s) * R) s := by cas
    exact (hd s hs).mul he
  have hmono := ReducedSystem.monotoneOn_of_hasDerivAt_nonneg hgc hgd (fun s hs ↦ by
    have hpos : 0 < Real.exp (R * s) := Real.exp_pos _
    nlinarith [hR s hs])
  have h : f t * Real.exp (R * t) ≤ f t' * Real.exp (R * t') :=
    hmono ⟨hat, htt.trans htb⟩ ⟨hat.trans htt, htb⟩ htt
  have hsplit : Real.exp (R * t') = Real.exp (R * (t' - t)) * Real.exp (R * t) := by cas
  rw [hsplit] at h
  have hpos : 0 < Real.exp (R * t) := Real.exp_pos _
  nlinarith

/-- Step H (ii) for a readout at stage `m ≥ 2`. The inputs are (H), the bootstrap boxes and Lemma
4.13 (a), (c) and (d) up to `t_b(m)`, the schedule bounds `0 ≤ s_j ≤ εs`, a constant `log |ζ_1|`,
continuity and the derivative laws of `Ω_j`, `ρ_j` and `ϑ_j` on the stage, the bound on the top tilt
and the base tilt `ϑ_1 = s_*`. -/
theorem core (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (hm : 2 ≤ m)
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hSE : SmallEnough W L P ε εs)
    (hε : 0 < ε) (hεs : 0 < εs)
    (hJ : BootBJ W S m (S.tB m)) (hH : hypH W L P ε εs N1 k S m)
    (hboot : BootB W P ε N1 k S m (S.tB m))
    (h13a : OldStrainAngles W L P ε εs N1 k S m (S.tB m))
    (h13c : OldStrainCoeffs W L P ε εs N1 k S m (S.tB m))
    (h13d : OldStrainDrift W L P ε εs N1 k S m (S.tB m))
    (hSched_s : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 ≤ S.sTilt P N1 k j ∧ S.sTilt P N1 k j ≤ εs)
    (hs1 : 0 ≤ S.sTilt P N1 k 1) (hsmall1 : L.kLogPHold * εs * S.sTilt P N1 k 1 ≤ ε)
    (hρ1 : ∀ t ∈ S.Wwin m, S.rho 1 t = S.rho 1 (S.tB 1))
    (hΩc : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → ContinuousOn (S.Omega j) (S.Wwin m))
    (hΩd : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Ioo (S.tIn m) (S.tB m),
      HasDerivAt (S.Omega j) (-(S.Aamp P N1 j t * Real.sin (S.phi j t))) t)
    (hρc : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → ContinuousOn (S.rho j) (S.Wwin m))
    (hρd : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Ioo (S.tIn m) (S.tB m),
      HasDerivAt (S.rho j) (S.rhoDotExpr P N1 k j t) t)
    (hϑc : ∀ j : ℕ, 2 ≤ j → j ≤ m - 1 → ContinuousOn (S.vartheta j) (S.Wwin m))
    (hϑd : ∀ j : ℕ, 2 ≤ j → j ≤ m - 1 → ∀ t ∈ Ioo (S.tIn m) (S.tB m),
      HasDerivAt (S.vartheta j) (S.SigmaK P N1 k (j - 1) t - S.SigmaK P N1 k j t) t)
    (htop : ∀ t ∈ S.Wwin m, S.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m)
    (hbase : ∀ t ∈ S.Wwin m, S.vartheta 1 t = P.sStar) :
    HoldOlderLayers W L P ε εs N1 k S m := by
  have HH := hH.1
  have hA := h13a hm hJ hH hboot
  have hC := h13c hm hJ hH hboot
  have hD := h13d hm hJ hH hboot
  have hwin : S.tIn m ≤ S.tB m := hJ.1
  have hIoo : ∀ t ∈ Ioo (S.tIn m) (S.tB m), t ∈ Icc (S.tIn m) (S.tB m) := fun t ht ↦
    Ioo_subset_Icc_self ht
  have hεsε : εs ≤ ε := hSE.epss_le_eps
  have hCT : W.CS ≤ W.CT := by
    unfold StageWindows.CT; linarith [hW.CS_gt]
  refine ⟨?_, ?_, ?_, htop, hbase⟩
  · intro j hj hjm
    have hσ : 0 < S.sigma j := HH.sigma_pos j (by omega)
    obtain ⟨_, hsε⟩ := hSched_s (j + 1) (by omega) (by omega)
    refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · obtain ⟨-, hneg, -, hle⟩ := (hA t ht).2.2.2.1 j hj hjm
      refine ⟨hneg, ?_⟩
      rw [abs_of_neg hneg]
      exact hle
    · exact ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (hΩc j hj hjm) (hΩd j hj hjm)
        (fun t ht ↦ ((hC t (hIoo t ht)).1 j hj hjm).1)
    · obtain ⟨-, hrate, -, hincr, -⟩ := (hD t ht).1 j hj hjm
      refine ⟨hrate, hincr, hincr.trans ?_⟩
      have h1 : L.kOmegaIncr * S.sTilt P N1 k (j + 1) ≤ L.kOmegaIncr * εs :=
        mul_le_mul_of_nonneg_left hsε hL.kOmegaIncr_pos.le
      have h2 : L.kOmegaIncr * εs ≤ ε := hSE.omegaIncr_eps
      nlinarith
  · intro j hj hjm
    have hs0 : 0 ≤ S.sTilt P N1 k j := by
      rcases Nat.lt_or_ge j 2 with hlt | hge
      · rw [show j = 1 by omega]; exact hs1
      · exact (hSched_s j hge (by omega)).1
    refine ⟨?_, fun t ht ↦ ?_⟩
    · exact ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (hρc j hj hjm) (hρd j hj hjm)
        (fun t ht ↦ ((hC t (hIoo t ht)).2 j hj hjm).2.2.1)
    · have hP0 : 0 < S.Pamp j (S.tB j) := by
        rcases Nat.lt_or_ge j (m - 1) with hlt | hge
        · exact HH.P_pos_after j hj (by omega) (S.tB j)
            ⟨le_rfl, Skeleton.StageAux.CloseCarry.tB_le_tIn HH j hj (by omega)⟩
        · have hjeq : j = m - 1 := le_antisymm hjm hge
          rw [hjeq, Skeleton.StageAux.CloseCarry.tB_pred_eq HH]
          exact HH.P_pos (m - 1) (by omega) (by omega)
      have hlogε : L.kLogPHold * εs * S.sTilt P N1 k j ≤ ε := by
        rcases Nat.lt_or_ge j 2 with hlt | hge
        · rw [show j = 1 by omega]; exact hsmall1
        · have hsε := (hSched_s j hge (by omega)).2
          have h1 : L.kLogPHold * εs * S.sTilt P N1 k j ≤ 1 * S.sTilt P N1 k j :=
            mul_le_mul_of_nonneg_right hSE.logPHold_eps hs0
          linarith
      have hrhoε : S.rho j t - S.rho j (S.tB j) ≤ L.kRhoIncr * S.sTilt P N1 k j →
          S.rho j t - S.rho j (S.tB j) ≤ ε := by
        intro hrho
        rcases Nat.lt_or_ge j 2 with hlt | hge
        · have hj1 : j = 1 := by omega
          subst hj1
          rw [hρ1 t ht, sub_self]; exact hε.le
        · have hsε := (hSched_s j hge (by omega)).2
          have h1 : L.kRhoIncr * S.sTilt P N1 k j ≤ L.kRhoIncr * εs :=
            mul_le_mul_of_nonneg_left hsε hL.kRhoIncr_pos.le
          linarith [hSE.rhoIncr_eps]
      obtain ⟨-, -, hρrate, hP, hlograte, hArate⟩ := (hD t ht).2.1 j hj hjm
      rcases Nat.lt_or_ge j (m - 1) with hlt | hge
      · have hjm2 : j ≤ m - 2 := by omega
        obtain ⟨hrho, hlog, hAlo, hAhi⟩ := (hD t ht).2.2.1 j hj hjm2
        exact ⟨hρrate, hrho, hrhoε hrho, hP, hP0, hlograte, hlog, hlog.trans hlogε, hArate,
          fun _ ↦ ⟨hAlo, hAhi⟩⟩
      · have hjeq : j = m - 1 := le_antisymm hjm hge
        have htB : S.tB j = S.tIn m := by
          rw [hjeq]; exact Skeleton.StageAux.CloseCarry.tB_pred_eq HH
        have hσ2 : 0 < S.sigma (m - 2) := HH.sigma_pos (m - 2) (by omega)
        have hσ1 : 0 < S.sigma (m - 1) := HH.sigma_pos (m - 1) (by omega)
        have hlen : t - S.tB j ≤ W.CS / S.sigma (m - 2) := by
          rw [htB]; linarith [hJ.2.2, ht.2]
        have hsep : S.sigma (m - 2) ≤ εs * S.sigma (m - 1) := by
          have := (HH.clock_sep (m - 1) (by omega) le_rfl).1
          rw [show m - 1 - 1 = m - 2 by omega] at this
          exact this
        have hjm1 : j - 1 = m - 2 := by omega
        have hrho : S.rho j t - S.rho j (S.tB j) ≤ L.kRhoIncr * S.sTilt P N1 k j := by
          refine hρrate.trans ?_
          rw [hjm1]
          calc L.kRhoRate * S.sTilt P N1 k j * S.sigma (m - 2) * (t - S.tB j)
              ≤ L.kRhoRate * S.sTilt P N1 k j * S.sigma (m - 2) * (W.CS / S.sigma (m - 2)) :=
                mul_le_mul_of_nonneg_left hlen (by
                  have := hL.kRhoRate_pos.le; positivity)
            _ = L.kRhoRate * W.CS * S.sTilt P N1 k j := by field_simp
            _ ≤ L.kRhoRate * W.CT * S.sTilt P N1 k j := by
                have := hL.kRhoRate_pos.le
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCT this) hs0
            _ ≤ L.kRhoIncr * S.sTilt P N1 k j :=
                mul_le_mul_of_nonneg_right hDom.kRhoIncr_dom hs0
        have hlog : |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
            L.kLogPHold * εs * S.sTilt P N1 k j := by
          refine hlograte.trans ?_
          have hσj : S.sigma j = S.sigma (m - 1) := by rw [hjeq]
          rw [hjm1, hσj]
          have hkp := hL.kLogPRate_pos.le
          have hCTpos : 0 < W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
          calc L.kLogPRate * (S.sigma (m - 2) ^ 2 * S.sTilt P N1 k j / S.sigma (m - 1)) *
                (t - S.tB j)
              ≤ L.kLogPRate * (S.sigma (m - 2) ^ 2 * S.sTilt P N1 k j / S.sigma (m - 1)) *
                (W.CS / S.sigma (m - 2)) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = L.kLogPRate * W.CS * S.sTilt P N1 k j * (S.sigma (m - 2) / S.sigma (m - 1)) := by
                field_simp
            _ ≤ L.kLogPRate * W.CT * S.sTilt P N1 k j * εs := by
                have hr : S.sigma (m - 2) / S.sigma (m - 1) ≤ εs := by
                  rw [div_le_iff₀ hσ1]; exact hsep
                have hr0 : 0 ≤ S.sigma (m - 2) / S.sigma (m - 1) := by positivity
                have h1 : L.kLogPRate * W.CS * S.sTilt P N1 k j ≤
                    L.kLogPRate * W.CT * S.sTilt P N1 k j :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCT hkp) hs0
                exact mul_le_mul h1 hr hr0 (mul_nonneg (mul_nonneg hkp hCTpos.le) hs0)
            _ ≤ L.kLogPHold * S.sTilt P N1 k j * εs :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hDom.kLogPHold_dom2 hs0) hεs.le
            _ = L.kLogPHold * εs * S.sTilt P N1 k j := by ring
        exact ⟨hρrate, hrho, hrhoε hrho, hP, hP0, hlograte, hlog, hlog.trans hlogε, hArate,
          fun h ↦ absurd h (by omega)⟩
  · intro j hj2 hjm
    have hanti : AntitoneOn (S.vartheta j) (S.Wwin m) :=
      ReducedSystem.antitoneOn_of_hasDerivAt_nonpos (hϑc j hj2 hjm) (hϑd j hj2 hjm)
        (fun t ht ↦ ((hC t (hIoo t ht)).2 j (by omega) hjm).2.2.2.2.1)
    refine ⟨fun t ht ↦ ?_, hanti, ?_⟩
    · have hup := HH.vartheta_upper j hj2 hjm (S.tIn m)
        ⟨Skeleton.StageAux.CloseCarry.tIn_le_tIn HH j m (by omega) (by omega) le_rfl, le_rfl⟩
      exact (hanti ⟨le_rfl, hwin⟩ ht ht.1).trans hup
    · refine exp_bound (hϑc j hj2 hjm) (hϑd j hj2 hjm) fun t ht ↦ ?_
      have hb := ((hC t (hIoo t ht)).2 j (by omega) hjm).2.2.2.2.2
      have hfr : L.kVarthetaRate * (S.sigma (j - 1) * S.sTilt P N1 k j + frakS P N1 k S j) =
          L.kVarthetaRate * S.sigma (j - 1) * S.sTilt P N1 k j +
            (if 3 ≤ j then L.kVarthetaRate * S.sTilt P N1 k (j - 1) * S.sigma (j - 2) else 0) := by
        unfold frakS
        by_cases h3 : 3 ≤ j
        · rw [ite_eq_right (by omega), ite_eq_left h3]
          ring
        · rw [ite_eq_left (by omega), ite_eq_right h3]
          ring
      rw [← hfr]
      have := (abs_le.1 hb).1
      linarith

open Skeleton.StageAux

/-- The planting and landing times of stage `n + 1` of the readout are those of the stage setup of
index `n` of the protocol data. -/
private theorem window_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) :
    (Protocol.readout W P N1 k).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ∧
      (Protocol.readout W P N1 k).tB (n + 1) =
        Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n :=
  ⟨Bridge.readout_tIn_succ W P N1 k n, Bridge.readout_tB_succ W P N1 k n⟩

/-- With nonzero frequencies, nonnegative rates and blend length, no default, and the landing root
in `[0, λmax]`, the member of the kick family at the root solves the stage field on
`[t_in, t_b]`. -/
theorem hsol (W : StageWindows) {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hΓ : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hΛ : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam)
    (hbl : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hlam : ((Protocol.readout W P N1 k).lam (n + 1)) ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1))) :
    ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.readout W P N1 k).lam (n + 1)))
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.readout W P N1 k).lam (n + 1))) := by
  rw [Skeleton.ReadoutDict.readout_lamMax_succ] at hlam
  exact FamilyWindow.solvesOn_family_protocolData W hP N1 k n hN hΓ hΛ hbl hnd hlam

/-- Along a solution of the stage field with kick `l`, the polar angle `φ_{j+1}` of the family
readout is continuous on the stage window. -/
theorem fam_continuousOn_phi (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ} (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (j : Fin (n + 1)) :
    ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).phi (j.val + 1) τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := by
  have hz := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k l hsol j).1
  have hne :
      ∀ τ ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)),
      (Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) τ ≠ 0 := fun τ hτ ↦
    ReadoutRates.zeta_ne_zero W P N1 k l hsol j hτ
  have hu : ContinuousOn (fun τ ↦
      Mat2.unitVec ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) τ))
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) :=
    (Mat2.contDiffOn_unitVec).continuousOn.comp hz hne
  have hc : ContinuousOn (fun τ ↦
      (Mat2.unitVec ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) τ)) 0)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp_continuousOn hu
  exact Real.continuous_arcsin.comp_continuousOn hc

/-- Along a solution of the stage field with kick `l`, the log length `ρ_{j+1} = log |ζ_{j+1}|` of
the family readout is continuous on the stage window. -/
private theorem fam_continuousOn_rho (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ} (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (j : Fin (n + 1)) :
    ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).rho (j.val + 1) τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := by
  have hz := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k l hsol j).1
  unfold SkeletonReadout.rho
  exact hz.norm.log fun τ hτ ↦ norm_ne_zero_iff.2 (ReadoutRates.zeta_ne_zero W P N1 k l hsol j hτ)

/-- Along a solution of the stage field with kick `l`, at an interior time where `ζ_{j+1}` has
positive vertical component, the vorticity satisfies `Ω_{j+1}' = -A_{j+1} sin φ_{j+1}`. -/
private theorem fam_hasDerivAt_Omega (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ} (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (j : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ (Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)))
    (h2 : 0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) s 1) :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).Omega (j.val + 1) τ)
      (-((Protocol.familyReadout W P N1 k (n + 1) l).Aamp P N1 (j.val + 1) s *
        Real.sin ((Protocol.familyReadout W P N1 k (n + 1) l).phi (j.val + 1) s))) s := by
  refine (ReadoutAlong.familyReadout_hasDerivAt_Omega W P N1 k l hsol j hs).congr_deriv ?_
  have hpol := ReadoutAlong.familyReadout_zeta_chart W P N1 k (n + 1) l (j.val + 1) s h2
  have hz0 : (Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) s 0 =
      ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) s‖ *
        Real.sin ((Protocol.familyReadout W P N1 k (n + 1) l).phi (j.val + 1) s) := by
    conv_lhs => rw [hpol]
    rw [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1]
  unfold SkeletonReadout.bcoef SkeletonReadout.Aamp SkeletonReadout.Pamp
  rw [ite_eq_right (Nat.succ_ne_zero _), hz0]
  ring

/-- If the protocol is at stage index `m - 1` at the planting time `t_in(m) ≥ 1`, then at every
earlier time each member of the kick family of stage `m` agrees with the protocol of record: same
angle `ψ`, flow maps and their inverses, covectors, polar angles and amplitudes `Θ_j`, `Ω_j`. -/
private theorem agree_le_tIn (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 1 ≤ m) (l : ℝ)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn m) = m - 1)
    (h1 : 1 ≤ (Protocol.readout W P N1 k).tIn m) {t : ℝ}
    (ht : t ≤ (Protocol.readout W P N1 k).tIn m) :
    (Protocol.familyReadout W P N1 k m l).psi t = (Protocol.readout W P N1 k).psi t ∧
    ∀ j : ℕ, (Protocol.familyReadout W P N1 k m l).M j t = (Protocol.readout W P N1 k).M j t ∧
    (Protocol.familyReadout W P N1 k m l).Minv j t = (Protocol.readout W P N1 k).Minv j t ∧
      (Protocol.familyReadout W P N1 k m l).zeta j t = (Protocol.readout W P N1 k).zeta j t ∧
      (Protocol.familyReadout W P N1 k m l).phi j t = (Protocol.readout W P N1 k).phi j t ∧
      (Protocol.familyReadout W P N1 k m l).Theta j t = (Protocol.readout W P N1 k).Theta j t ∧
      (Protocol.familyReadout W P N1 k m l).Omega j t = (Protocol.readout W P N1 k).Omega j t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have htin : (Protocol.readout W P N1 k).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1 - 1) := by
    rfl
  rw [htin] at hidx h1 ht
  rw [show n + 1 - 1 = n + 1 - 1 from rfl] at hidx
  have hL := fun j ↦ HypHTransport.layerWith_agree_le_tIn
      (Protocol.protocolData W.CS P N1 k) l hidx ht j
  have hψ := HypHTransport.psiWith_agree_le_tIn (Protocol.protocolData W.CS P N1 k) l hidx
    (by rw [Bridge.protocolData_tin]; exact h1) ht
  refine ⟨hψ, fun j ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change (Protocol.layerWith _ (n + 1) l j t).M = (Protocol.layerWith _ 0 0 j t).M
    rw [hL j]
  · change Mat2.transpose (Mat2.cotrans (Protocol.layerWith _ (n + 1) l j t).M) =
      Mat2.transpose (Mat2.cotrans (Protocol.layerWith _ 0 0 j t).M)
    rw [hL j]
  · change Mat2.cotrans (Protocol.layerWith _ (n + 1) l j t).M _ =
      Mat2.cotrans (Protocol.layerWith _ 0 0 j t).M _
    rw [hL j]
  · change Real.arcsin ((Mat2.unitVec (Mat2.cotrans (Protocol.layerWith _ (n + 1) l j t).M _)) 0) =
      Real.arcsin ((Mat2.unitVec (Mat2.cotrans (Protocol.layerWith _ 0 0 j t).M _)) 0)
    rw [hL j]
  · change (Protocol.layerWith _ (n + 1) l j t).Theta = (Protocol.layerWith _ 0 0 j t).Theta
    rw [hL j]
  · change (Protocol.layerWith _ (n + 1) l j t).Omega = (Protocol.layerWith _ 0 0 j t).Omega
    rw [hL j]

/-- Step H (ii) passes from a member of the kick family to the protocol of record. It suffices that
the two agree on the stage in `ψ` and the layers `1 ≤ j ≤ m`, agree before the stage in `ζ`, `Θ` and
`Ω`, and that the earlier landings `t_b(j)` come before `t_in(m)`. -/
private theorem transport (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (l : ℝ)
    (hagW : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      (Protocol.familyReadout W P N1 k m l).psi t = (Protocol.readout W P N1 k).psi t ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        (Protocol.familyReadout W P N1 k m l).zeta j t = (Protocol.readout W P N1 k).zeta j t ∧
        (Protocol.familyReadout W P N1 k m l).phi j t = (Protocol.readout W P N1 k).phi j t ∧
        (Protocol.familyReadout W P N1 k m l).Theta j t = (Protocol.readout W P N1 k).Theta j t ∧
        (Protocol.familyReadout W P N1 k m l).Omega j t = (Protocol.readout W P N1 k).Omega j t)
    (hagB : ∀ t : ℝ, t ≤ (Protocol.readout W P N1 k).tIn m → ∀ j : ℕ,
      (Protocol.familyReadout W P N1 k m l).zeta j t = (Protocol.readout W P N1 k).zeta j t ∧
      (Protocol.familyReadout W P N1 k m l).Theta j t = (Protocol.readout W P N1 k).Theta j t ∧
      (Protocol.familyReadout W P N1 k m l).Omega j t = (Protocol.readout W P N1 k).Omega j t)
    (htB : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → (Protocol.readout W P N1 k).tB j ≤
      (Protocol.readout W P N1 k).tIn m)
    (h : HoldOlderLayers W L P ε εs N1 k (Protocol.familyReadout W P N1 k m l) m) :
    HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) m := by
  obtain ⟨h1, h2, h3, h5, h4⟩ := h
  have eΩ : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      (Protocol.familyReadout W P N1 k m l).Omega j t = (Protocol.readout W P N1 k).Omega j t :=
    fun j hj hjm t ht ↦ ((hagW t ht).2 j hj hjm).2.2.2
  have eφ : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      (Protocol.familyReadout W P N1 k m l).phi j t = (Protocol.readout W P N1 k).phi j t :=
    fun j hj hjm t ht ↦ ((hagW t ht).2 j hj hjm).2.1
  have eρ : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      (Protocol.familyReadout W P N1 k m l).rho j t = (Protocol.readout W P N1 k).rho j t := by
    intro j hj hjm t ht; unfold SkeletonReadout.rho; rw [((hagW t ht).2 j hj hjm).1]
  have eP : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      (Protocol.familyReadout W P N1 k m l).Pamp j t = (Protocol.readout W P N1 k).Pamp j t := by
    intro j hj hjm t ht; unfold SkeletonReadout.Pamp; rw [((hagW t ht).2 j hj hjm).2.2.1]
  have eA : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      (Protocol.familyReadout W P N1 k m l).Aamp P N1 j t =
        (Protocol.readout W P N1 k).Aamp P N1 j t := by
    intro j hj hjm t ht
    unfold SkeletonReadout.Aamp SkeletonReadout.Pamp
    rw [((hagW t ht).2 j hj hjm).1, ((hagW t ht).2 j hj hjm).2.2.1]
  have eϑ : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      (Protocol.familyReadout W P N1 k m l).vartheta j t =
      (Protocol.readout W P N1 k).vartheta j t := by
    intro j hj hjm t ht
    rcases Nat.lt_or_ge j 2 with hlt | hge
    · have hj1 : j = 1 := by omega
      subst hj1
      rw [Bridge.vartheta_one, Bridge.vartheta_one, (hagW t ht).1, ((hagW t ht).2 1 le_rfl hjm).2.1]
    · rw [ReadoutAlong.readout_vartheta_eq_phi_sub _ hge,
          ReadoutAlong.readout_vartheta_eq_phi_sub _ hge,
        eφ j hj hjm t ht, eφ (j - 1) (by omega) (by omega) t ht]
  have aΩ : ∀ j, 1 ≤ j → j ≤ m - 2 →
      (Protocol.familyReadout W P N1 k m l).Omega j
        ((Protocol.familyReadout W P N1 k m l).tB (j + 1)) =
        (Protocol.readout W P N1 k).Omega j ((Protocol.readout W P N1 k).tB (j + 1)) :=
    fun j hj hjm ↦
      (hagB ((Protocol.readout W P N1 k).tB (j + 1)) (htB (j + 1) (by omega) (by omega)) j).2.2
  have aρ : ∀ j, 1 ≤ j → j ≤ m - 1 →
      (Protocol.familyReadout W P N1 k m l).rho j ((Protocol.familyReadout W P N1 k m l).tB j) =
      (Protocol.readout W P N1 k).rho j ((Protocol.readout W P N1 k).tB j) := by
    intro j hj hjm
    change (Protocol.familyReadout W P N1 k m l).rho j ((Protocol.readout W P N1 k).tB j) = _
    unfold SkeletonReadout.rho; rw [(hagB _ (htB j hj hjm) j).1]
  have aP : ∀ j, 1 ≤ j → j ≤ m - 1 →
      (Protocol.familyReadout W P N1 k m l).Pamp j ((Protocol.familyReadout W P N1 k m l).tB j) =
      (Protocol.readout W P N1 k).Pamp j ((Protocol.readout W P N1 k).tB j) := by
    intro j hj hjm
    change (Protocol.familyReadout W P N1 k m l).Pamp j ((Protocol.readout W P N1 k).tB j) = _
    unfold SkeletonReadout.Pamp; rw [(hagB _ (htB j hj hjm) j).2.1]
  have aA : ∀ j, 1 ≤ j → j ≤ m - 1 →
      (Protocol.familyReadout W P N1 k m l).Aamp P N1 j
        ((Protocol.familyReadout W P N1 k m l).tB j) =
        (Protocol.readout W P N1 k).Aamp P N1 j ((Protocol.readout W P N1 k).tB j) := by
    intro j hj hjm
    change (Protocol.familyReadout W P N1 k m l).Aamp P N1 j ((Protocol.readout W P N1 k).tB j) = _
    unfold SkeletonReadout.Aamp SkeletonReadout.Pamp
    rw [(hagB _ (htB j hj hjm) j).1, (hagB _ (htB j hj hjm) j).2.1]
  refine ⟨fun j hj hjm ↦ ?_, fun j hj hjm ↦ ?_, fun j hj hjm ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨g1, g2, g3⟩ := h1 j hj hjm
    refine ⟨fun t ht ↦ ?_, g2.congr fun t ht ↦ eΩ j hj (by omega) t ht, fun t ht ↦ ?_⟩
    · have := g1 t ht
      rw [eφ j hj (by omega) t ht] at this
      exact this
    · have := g3 t ht
      rw [eΩ j hj (by omega) t ht, aΩ j hj hjm] at this
      exact this
  · obtain ⟨g1, g2⟩ := h2 j hj hjm
    refine ⟨g1.congr fun t ht ↦ eρ j hj (by omega) t ht, fun t ht ↦ ?_⟩
    have := g2 t ht
    rw [eρ j hj (by omega) t ht, aρ j hj hjm, eP j hj (by omega) t ht, aP j hj hjm,
      eA j hj (by omega) t ht, aA j hj hjm] at this
    exact this
  · obtain ⟨g1, g2, g3⟩ := h3 j hj hjm
    refine ⟨fun t ht ↦ ?_, g2.congr fun t ht ↦ eϑ j (by omega) (by omega) t ht,
      fun t t' h0 htt' h1' ↦ ?_⟩
    · have := g1 t ht
      rw [eϑ j (by omega) (by omega) t ht] at this
      exact this
    · have := g3 t t' h0 htt' h1'
      rw [eϑ j (by omega) (by omega) t ⟨h0, htt'.trans h1'⟩,
        eϑ j (by omega) (by omega) t' ⟨h0.trans htt', h1'⟩] at this
      exact this
  · have := h5 t ht
    rw [eϑ m hm le_rfl t ht] at this
    exact this
  · have := h4 t ht
    rw [eϑ 1 le_rfl (by omega) t ht] at this
    exact this

/-- Along a solution of the stage field with kick `l` whose covectors keep a positive vertical
component, the family readout `S` has continuous `Ω_j`, `ρ_j` and `ϑ_j` on the stage window,
with the derivative laws inside it. -/
private theorem fam_rates (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (S : SkeletonReadout) (hS : S = Protocol.familyReadout W P N1 k (n + 1) l)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (hchart : ∀ t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n), ∀ a : Fin (n + 1),
      0 < S.zeta (a.val + 1) t 1) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 → ContinuousOn (S.Omega j) (S.Wwin (n + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 → ∀ t ∈ Ioo (S.tIn (n + 1)) (S.tB (n + 1)),
      HasDerivAt (S.Omega j) (-(S.Aamp P N1 j t * Real.sin (S.phi j t))) t) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 → ContinuousOn (S.rho j) (S.Wwin (n + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 → ∀ t ∈ Ioo (S.tIn (n + 1)) (S.tB (n + 1)),
      HasDerivAt (S.rho j) (S.rhoDotExpr P N1 k j t) t) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n + 1 - 1 → ContinuousOn (S.vartheta j) (S.Wwin (n + 1))) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n + 1 - 1 → ∀ t ∈ Ioo (S.tIn (n + 1)) (S.tB (n + 1)),
      HasDerivAt (S.vartheta j) (S.SigmaK P N1 k (j - 1) t - S.SigmaK P N1 k j t) t) := by
  subst hS
  obtain ⟨e1, e2⟩ := window_eq W P N1 k n
  have hWin :
      (Protocol.familyReadout W P N1 k (n + 1) l).Wwin
      (n + 1) = (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := by
    rfl
  have hIoo :
      ∀ t, t ∈
      Ioo ((Protocol.familyReadout W P N1 k (n + 1) l).tIn
        (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB
        (n + 1)) →
      t ∈ (Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := by
    intro t ht
    have ht' : t ∈ Ioo ((Protocol.readout W P N1 k).tIn (n + 1))
        ((Protocol.readout W P N1 k).tB (n + 1)) := ht
    rw [e1, e2] at ht'; exact ht'
  have hΩc : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 →
      ContinuousOn
      ((Protocol.familyReadout W P N1 k (n + 1) l).Omega j)
      ((Protocol.familyReadout W P N1 k (n + 1) l).Wwin (n + 1)) := by
    intro j hj hjm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hWin]
    exact (ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k _ hsol ⟨i, by omega⟩).1
  have hΩd : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 →
      ∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) l).tIn (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB (n + 1)),
      HasDerivAt
        ((Protocol.familyReadout W P N1 k (n + 1) l).Omega
          j)
        (-((Protocol.familyReadout W P N1 k (n + 1) l).Aamp
          P N1 j t *
          Real.sin
          ((Protocol.familyReadout W P N1 k (n + 1) l).phi j t))) t := by
    intro j hj hjm t ht
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact fam_hasDerivAt_Omega W P N1 k _ hsol ⟨i, by omega⟩ (hIoo t ht)
      (hchart t (Ioo_subset_Icc_self (hIoo t ht)) ⟨i, by omega⟩)
  have hρc : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 →
      ContinuousOn
      ((Protocol.familyReadout W P N1 k (n + 1) l).rho j)
      ((Protocol.familyReadout W P N1 k (n + 1) l).Wwin (n + 1)) := by
    intro j hj hjm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hWin]
    exact fam_continuousOn_rho W P N1 k _ hsol ⟨i, by omega⟩
  have hρd : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 →
      ∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) l).tIn (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB (n + 1)),
      HasDerivAt
        ((Protocol.familyReadout W P N1 k (n + 1) l).rho j)
        ((Protocol.familyReadout W P N1 k (n + 1) l).rhoDotExpr P N1 k j t) t := by
    intro j hj hjm t ht
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ReadoutRates.hasDerivAt_rho W P N1 k _ hsol ⟨i, by omega⟩ (hIoo t ht)
      (hchart t (Ioo_subset_Icc_self (hIoo t ht)))
  have hφc : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
      ContinuousOn
      ((Protocol.familyReadout W P N1 k (n + 1) l).phi j)
      ((Protocol.familyReadout W P N1 k (n + 1) l).Wwin (n + 1)) := by
    intro j hj hjm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hWin]
    exact fam_continuousOn_phi W P N1 k _ hsol ⟨i, by omega⟩
  have hϑc : ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 - 1 →
      ContinuousOn
      ((Protocol.familyReadout W P N1 k (n + 1) l).vartheta
        j)
      ((Protocol.familyReadout W P N1 k (n + 1) l).Wwin (n + 1)) := by
    intro j hj hjm
    refine ((hφc j (by omega) (by omega)).sub (hφc (j - 1) (by omega) (by omega))).congr ?_
    intro t _
    exact ReadoutAlong.readout_vartheta_eq_phi_sub _ hj t
  have hϑd : ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 - 1 →
      ∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) l).tIn (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB (n + 1)),
      HasDerivAt
        ((Protocol.familyReadout W P N1 k (n + 1) l).vartheta j)
        ((Protocol.familyReadout W P N1 k (n + 1) l).SigmaK
          P N1 k (j - 1) t - (Protocol.familyReadout W P N1 k (n + 1) l).SigmaK P N1 k j t) t := by
    intro j hj hjm t ht
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have h := ReadoutRates.hasDerivAt_vartheta W P N1 k _ hsol ⟨i, by omega⟩ (by simp; omega)
      (hIoo t ht) (hchart t (Ioo_subset_Icc_self (hIoo t ht)))
    rw [show i + 2 - 1 = i + 1 by omega]
    exact h
  exact ⟨hΩc, hΩd, hρc, hρd, hϑc, hϑd⟩

/-- Along a solution of the stage field with kick `l`, the log length `ρ_1` of the family
readout `S` keeps its value at `t_b(1)` on the stage window. -/
private theorem fam_rho_one_eq
    (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n)
    (l : ℝ) (S : SkeletonReadout) (hS : S = Protocol.familyReadout W P N1 k (n + 1) l)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (hchart : ∀ t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n), ∀ a : Fin (n + 1),
      0 < S.zeta (a.val + 1) t 1)
    (HHR : HypH (HypConsts.ofLetters W L P εs) P N1 k S (n + 1)) :
    ∀ t ∈ S.Wwin (n + 1), S.rho 1 t = S.rho 1 (S.tB 1) := by
  obtain ⟨-, -, hρc, hρd, -, -⟩ := fam_rates W P N1 k l S hS hsol hchart
  subst hS
  have htIn1 :
      (Protocol.familyReadout W P N1 k (n + 1) l).tIn 1 ≤
      (Protocol.familyReadout W P N1 k (n + 1) l).tIn
      (n + 1) := CloseCarry.tIn_le_tIn HHR 1 (n + 1) le_rfl (by omega) le_rfl
  have hρ1c := hρc 1 le_rfl (by omega)
  have hρ1d :
      ∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) l).tIn (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB
        (n + 1)),
      HasDerivAt
      ((Protocol.familyReadout W P N1 k (n + 1) l).rho 1)
      0 t := by
    intro t ht
    have h := hρd 1 le_rfl (by omega) t ht
    have h0 :
        (Protocol.familyReadout W P N1 k (n + 1) l).rhoDotExpr P N1 k 1 t = 0 := by
      rfl
    rw [h0] at h; exact h
  have hρ1 :
      ∀ t ∈ (Protocol.familyReadout W P N1 k (n + 1) l).Wwin (n + 1),
      (Protocol.familyReadout W P N1 k (n + 1) l).rho 1 t =
      (Protocol.familyReadout W P N1 k (n + 1) l).rho 1
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB 1) := by
    intro t ht
    have hc := ODE.eq_of_hasDerivAt_zero hρ1c hρ1d t ht
    have hB :
        (Protocol.familyReadout W P N1 k (n + 1) l).rho 1
        ((Protocol.familyReadout W P N1 k (n + 1) l).tB 1) =
        0 := by
      unfold SkeletonReadout.rho
      rw [HHR.rigid_base _ ⟨(HHR.times 1 le_rfl (by omega)).1.le.trans
        (((HHR.times 1 le_rfl (by omega)).2.1.le).trans (HHR.times 1 le_rfl (by omega)).2.2.1.le),
        CloseCarry.tB_le_tIn HHR 1 le_rfl (by omega)⟩, Real.log_one]
    have hI :
        (Protocol.familyReadout W P N1 k (n + 1) l).rho 1
        ((Protocol.familyReadout W P N1 k (n + 1) l).tIn
          (n + 1)) = 0 := by
      unfold SkeletonReadout.rho
      rw [HHR.rigid_base _ ⟨htIn1, le_rfl⟩, Real.log_one]
    rw [hc, hI, hB]
  exact hρ1

/-- Along a solution of the stage field with kick `l`, the base tilt `ϑ_1` of the family
readout `S` stays `s_*` on the stage window. -/
private theorem fam_vartheta_one_eq
    (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n)
    (l : ℝ) (S : SkeletonReadout) (hS : S = Protocol.familyReadout W P N1 k (n + 1) l)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (hchart : ∀ t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n), ∀ a : Fin (n + 1),
      0 < S.zeta (a.val + 1) t 1)
    (HHR : HypH (HypConsts.ofLetters W L P εs) P N1 k S (n + 1)) :
    ∀ t ∈ S.Wwin (n + 1), S.vartheta 1 t = P.sStar := by
  subst hS
  obtain ⟨e1, e2⟩ := window_eq W P N1 k n
  have hWin :
      (Protocol.familyReadout W P N1 k (n + 1) l).Wwin
      (n + 1) = (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := by
    rfl
  have hIoo :
      ∀ t, t ∈
      Ioo ((Protocol.familyReadout W P N1 k (n + 1) l).tIn
        (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB
        (n + 1)) →
      t ∈ (Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := by
    intro t ht
    have ht' : t ∈ Ioo ((Protocol.readout W P N1 k).tIn (n + 1))
        ((Protocol.readout W P N1 k).tB (n + 1)) := ht
    rw [e1, e2] at ht'; exact ht'
  have htIn1 :
      (Protocol.familyReadout W P N1 k (n + 1) l).tIn 1 ≤
      (Protocol.familyReadout W P N1 k (n + 1) l).tIn
      (n + 1) := CloseCarry.tIn_le_tIn HHR 1 (n + 1) le_rfl (by omega) le_rfl
  have hc1 :
      ContinuousOn
      ((Protocol.familyReadout W P N1 k (n + 1) l).vartheta 1)
      ((Protocol.familyReadout W P N1 k (n + 1) l).Wwin (n + 1)) := by
    rw [hWin]
    have hψ := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k _ hsol ⟨0, by omega⟩).2.2
    have hφ := fam_continuousOn_phi W P N1 k _ hsol ⟨0, by omega⟩
    refine (hφ.add hψ).congr fun t _ ↦ ?_
    exact Bridge.vartheta_one _ t
  have hd1 :
      ∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) l).tIn (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1) l).tB
        (n + 1)),
      HasDerivAt
      ((Protocol.familyReadout W P N1 k (n + 1) l).vartheta 1) 0 t := by
    intro t ht
    have ht' := hIoo t ht
    set a : Fin (n + 1) := ⟨0, by omega⟩ with ha
    have h2 :
        0 < Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          l t) a 1 := by
      rw [← ReadoutRates.zeta_state_eq W P N1 k _ (Ioo_subset_Icc_self ht') a]
      exact hchart t (Ioo_subset_Icc_self ht') a
    have hφ' := Along.hasDerivAt_tilt hsol ht' a h2
    have hψ' := Along.hasDerivAt_psi hsol ht'
    have hsum : Readings.SigmaIdx (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          l t) a = 0 := by
      unfold Readings.SigmaIdx
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [ite_eq_right (by rw [ha]; exact fun h ↦ (Nat.not_lt_zero _ (Fin.lt_def.1 h)))]
    have hsum' : HasDerivAt (fun s ↦
        Real.arcsin (Readings.ehat
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            l s) a 0) +
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            l s).psi) 0 t := by
      refine (hφ'.add hψ').congr_deriv ?_
      rw [hsum]; ring
    have heq :
        ∀ τ ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
          (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)),
        (Protocol.familyReadout W P N1 k (n + 1) l).vartheta 1 τ =
        Real.arcsin (Readings.ehat
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            l τ) a 0) +
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            l τ).psi := by
      intro τ hτ
      rw [Bridge.vartheta_one, ReadoutRates.phi_state_eq W P N1 k _ hτ a,
        Bridge.familyReadout_psi_eq W P N1 k _ hτ]
    exact ReadoutAlong.hasDerivAt_of_eqOn_Icc heq ht' hsum'
  intro t ht
  rw [ODE.eq_of_hasDerivAt_zero hc1 hd1 t ht]
  exact HHR.vartheta_one _ ⟨htIn1, le_rfl⟩

/-- Step H (ii) at a stage `m ≥ 2` of the protocol of record, from the standing hypotheses, the
schedule facts, no default, (H), the stage index, Lemma 4.13 along the kick family, the closure, the
landing root, the landing values and Step H (iv). -/
theorem main (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hP : P.Admissible) (hε : 0 < ε) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hSE : SmallEnough W L P ε εs)
    (hsf : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (m : ℕ) (hm : 2 ≤ m)
    (hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m - 1)
    (h13 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (hclos : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m)
    (hland : LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m)
    (hiv : HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m) :
    HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have HH := hH.1
  obtain ⟨hIA, hA1, h1B, -, hΓpos, -, -, hlenCS⟩ := hiv
  have hIB : (Protocol.readout W P N1 k).tIn (n + 1) < (Protocol.readout W P N1 k).tB (n + 1) :=
    hIA.trans (hA1.trans h1B)
  obtain ⟨e1, e2⟩ := window_eq W P N1 k n
  have hJ :
      BootBJ W (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1)))
      (n + 1)
      ((Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).tB
        (n + 1)) := ⟨hIB.le, le_rfl, hlenCS⟩
  have hlam : ((Protocol.readout W P N1 k).lam (n + 1)) ∈
      Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) := hroot.2.2.2.2.1.1
  have hfal : FamilyAtLam W P N1 k (n + 1) := hroot.2.2.2.2.2.2
  have hidx0 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 1)) = n + 1 - 1 :=
    hidx _ ⟨le_rfl, hIB⟩
  have h1 := HypHTransport.one_le_tIn W L P ε εs N1 k hH
  have hHR : hypH W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))) (n + 1) :=
    HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (by omega) _ hidx0 h1 hH
  have HHR := hHR.1
  have hbootR :
      BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 1)
        ((Protocol.readout W P N1 k).lam (n + 1))) (n + 1)
      ((Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).tB
        (n + 1)) := (hclos _ hlam).1
  have h13R := h13 _ hlam ((Protocol.readout W P N1 k).tB (n + 1))
  have hcl : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (n + 1 - 1) := by
    refine ⟨HH.sigma_zero, fun j hj hjm ↦ ⟨HH.sigma_pos j (by omega), ?_⟩⟩
    exact HH.clock_all j hj (by omega)
  have hS := hsf (n + 1) hcl
  have hS3 := hS.2.2.1
  have hS5 := hS.2.2.2.2.1
  have hS15 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hN1 : N1 ≠ 0 := by
    have := (hS15 1 le_rfl (by omega)).1
    have hN : N P N1 1 = N1 := rfl
    rw [hN] at this
    exact ne_of_gt (zero_lt_one.trans this)
  have hSched_s : ∀ j : ℕ, 2 ≤ j → j ≤ n + 1 →
      0 ≤ (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).sTilt
        P N1 k j ∧
        (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).sTilt P
        N1 k j ≤ εs := fun j hj hjm ↦
    ⟨(hS3.1 j hj hjm).1.le, (hS3.1 j hj hjm).2.1⟩
  have hsStar :
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).sTilt P N1
      k 1 = P.sStar := by
    rfl
  have hs1 :
      0 ≤ (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).sTilt
      P N1 k 1 := by
    grind
  have hsmall : L.kLogPHold * εs *
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).sTilt P
      N1 k 1 ≤ ε := by
    rw [hsStar]; exact hSE.logPHold_eps1
  have hΓ' : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam
    rw [← Skeleton.ReadoutDict.readout_Gam_succ]; exact hΓpos.le
  have hΛ' : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam := by
    change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam
    rw [← Skeleton.ReadoutDict.readout_Lam_succ]
    unfold SkeletonReadout.Lam steerRate
    rw [ite_eq_right (by omega)]
    exact (hS5.1 (n + 1) (by omega) le_rfl).1.le
  have hbl' : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).blendLen /
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam
    rw [Skeleton.ReadoutDict.inputs_blendLen]
    exact div_nonneg zero_le_one hΓ'
  have hsol :=
    hsol W hP N1 k n (StageAnalysis.HoldTimelineStatement.N_ne_zero P hN1) hΓ'
        hΛ' hbl' hnd hlam
  have hIcc :
      ∀ t, t ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) →
      t ∈
      Icc ((Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).tIn
        (n + 1))
      ((Protocol.familyReadout W P N1 k (n + 1)
        ((Protocol.readout W P N1 k).lam (n + 1))).tB (n + 1)) := by
    intro t ht
    change t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
        ((Protocol.readout W P N1 k).tB (n + 1));
        rw [e1, e2]; exact ht
  have hchart :
      ∀ t, t ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) → ∀ a : Fin (n + 1), 0 <
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).zeta
      (a.val + 1) t 1 := by
    intro t ht a
    rcases Nat.lt_or_ge (a.val + 1) (n + 1) with hlt | hge
    · have hB2 := (hbootR.2 t (hIcc t ht)).2.1 (a.val + 1) (by omega) (by omega)
      linarith
    · have hth :
          (0 : ℝ) ≤
          (Protocol.protocolData W.CS P N1 k).th.z2Lo := (ReadoutAlong.thresholds_protocolData
            W.CS P N1 k).z2
      rw [ReadoutRates.zeta_state_eq W P N1 k _ ht a]
      exact lt_of_le_of_lt hth (((hsol.mem t ht) a).2.2 (by omega))
  obtain ⟨hΩc, hΩd, hρc, hρd, hϑc, hϑd⟩ := fam_rates W P N1 k _ _ rfl hsol hchart
  have hρ1 := fam_rho_one_eq W L P εs N1 k (by omega) _ _ rfl hsol hchart HHR
  have hbase := fam_vartheta_one_eq W L P εs N1 k (by omega) _ _ rfl hsol hchart HHR
  have htop :
      ∀ t ∈ (Protocol.familyReadout W P N1 k (n + 1)
        ((Protocol.readout W P N1 k).lam (n + 1))).Wwin (n + 1),
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).vartheta
        (n + 1) t ≤ (1 + L.kVarthetaHi * εs) *
        (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).sTilt P
        N1 k (n + 1) := by
    intro t ht
    have ht' : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
        ((Protocol.readout W P N1 k).tB (n + 1)) := ht
    obtain ⟨-, hrest⟩ := hfal.2 t ht'
    have hϑ :
        (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).vartheta
        (n + 1) t = (Protocol.readout W P N1 k).vartheta (n + 1) t := by
      rw [ReadoutAlong.readout_vartheta_eq_phi_sub _ (by omega),
        ReadoutAlong.readout_vartheta_eq_phi_sub _ (by omega),
        (hrest (n + 1) (by omega) le_rfl).2.2.2.1,
        show n + 1 - 1 = n by omega, (hrest n (by omega) (by omega)).2.2.2.1]
    rw [hϑ]
    exact (hland.2.2.2.1.2.2 t ht').2.1
  have hcoreR : HoldOlderLayers W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))) (n + 1) :=
    core W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))) (n + 1)
      (by omega) hW hL hDom hSE hε hεs hJ hHR hbootR
      h13R.1 h13R.2.2.1 h13R.2.2.2 hSched_s hs1 hsmall hρ1 hΩc hΩd hρc hρd hϑc hϑd htop hbase
  refine transport W L P ε εs N1 k (by omega)
      ((Protocol.readout W P N1 k).lam (n + 1)) (fun t ht ↦ ?_) (fun t ht j ↦ ?_)
    (fun j hj hjm ↦ CloseCarry.tB_le_tIn HH j hj (by omega)) hcoreR
  · obtain ⟨hψ, hrest⟩ := hfal.2 t ht
    exact ⟨hψ, fun j hj hjm ↦ ⟨(hrest j hj hjm).2.2.1, (hrest j hj hjm).2.2.2.1,
      (hrest j hj hjm).2.2.2.2.1, (hrest j hj hjm).2.2.2.2.2⟩⟩
  · have hag := (agree_le_tIn W P N1 k (m := n + 1) (by omega)
        ((Protocol.readout W P N1 k).lam (n + 1)) hidx0 h1 ht).2 j
    exact ⟨hag.2.2.1, hag.2.2.2.2.1, hag.2.2.2.2.2⟩

end HoldOlderLayersStatement

open StageAnalysis.HoldOlderLayersStatement in
/-- Step H (ii) holds at every later stage under the standing hypotheses, (H), the stage index
facts, the family facts, the landing conclusions and Step H (iv). -/
theorem HoldOlderLayersStatement.proof : HoldOlderLayersStatement := by
  intro W L P ε εs N1 k hW hL hDom hP _ hε hεle hεs hSE _ hsf m hm hnd _ _ hH hidx
  exact fun _ _ _ _ _ h13 _ _ _ hclos hroot _ hland _ _ hiv ↦
    main W L P ε εs N1 k hW hL hDom hP hε hεle hεs hSE hsf m hm hnd hH hidx h13
      hclos hroot hland hiv

end AffineCore.StageAnalysis
