/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

import AffineCore.Skeleton.Leaves.R05Extra
public import AffineCore.Skeleton.Framework.StageAux.CarriedDrift
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Design.Statement.Protocol.CurveReadout
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Skeleton.Framework.StageAux.HoldMassLetters
public import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDrift

/-!
# The closing stage and the tilt rates

We bundle the data and hypotheses of one closing stage that both recovery contexts share
(`StageCtx`, `RecCtx`, `FullCtx`) with short names for the readouts along it. We also prove the span
and the rate of the tilt `vth` (`c3s_vth_span`, `c3s_vth_rate`) and the domination of `Ω` at the
start of the stage (`c3s_Omega_dom`).
-/

public section

noncomputable section

open Set


namespace AffineCore.StageAnalysis
namespace OldStrainDriftAlongStatement

open Skeleton.StageAux Protocol

/-- The data and hypotheses of one closing stage that both recovery contexts share. -/
structure StageCtx where
  /-- The windows of Lemma S. -/
  W : StageWindows
  /-- The stage letters. -/
  L : StageLetters
  /-- The design parameters. -/
  P : DesignParams
  /-- The error size `ε`. -/
  eps : ℝ
  /-- The second error size `εs`, which scales every tolerance of hypothesis (H). -/
  epsS : ℝ
  /-- The first frequency `N₁`. -/
  N1 : ℝ
  /-- The derivative counts `k_m` of the schedule. -/
  k : ℕ → ℕ
  /-- The windows are valid. -/
  hW : W.Valid
  /-- The letters are valid. -/
  hL : L.Valid
  /-- The letters dominate the windows and the design. -/
  hDom : L.Dominates W P
  /-- The design is admissible. -/
  hP : P.Admissible
  /-- The design is compatible with the windows. -/
  hPW : P.Compatible W
  /-- `ε` is positive. -/
  hε : 0 < eps
  /-- `ε ≤ min (1/4, s*, Ctl)`. -/
  hεle : eps ≤ min (min (1 / 4) P.sStar) W.Ctl
  /-- `εs` is positive. -/
  hεs : 0 < epsS
  /-- `εs` satisfies the conditions of the smallness range `SmallEnough`. -/
  hsmall : SmallEnough W L P eps epsS
  /-- The derivative counts are admissible. -/
  hk : KAdmissible P k
  /-- The schedule facts hold for the gradient scales of the protocol readout. -/
  hsched : ScheduleFacts W P epsS N1 k (Protocol.readout W P N1 k).sigma
  /-- The index of the stage setup that is running, the one that plants layer `n + 1`. -/
  n : ℕ
  /-- The kick strength of the stage. -/
  lam : ℝ
  /-- The kick lies in `[0, λmax]` of stage `n + 1`. -/
  hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1))
  /-- The curve of stage states with `n + 1` layers along which the bounds are proved. -/
  x : ℝ → StageState (n + 1)
  /-- The end time of the interval `[t_in(n + 1), c]`. -/
  c : ℝ
  /-- At least one layer has landed before this stage: `1 ≤ n`. -/
  one_le : 1 ≤ n
  /-- The protocol readout has the gradient scales of the protocol frame. -/
  hsig : (Protocol.readout W P N1 k).sigma =
    (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).sigma
  /-- The protocol readout has the planting times of the protocol frame. -/
  htIn : (Protocol.readout W P N1 k).tIn =
    (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tIn
  /-- The protocol readout has the target times of the protocol frame. -/
  htA : (Protocol.readout W P N1 k).tA = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tA
  /-- The protocol readout has the blend end times of the protocol frame. -/
  htOne : (Protocol.readout W P N1 k).tOne =
    (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tOne
  /-- The protocol readout has the landing times of the protocol frame. -/
  htB : (Protocol.readout W P N1 k).tB = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tB
  /-- The curve starts at the planted state of stage `n` at the planting time `t_in(n + 1)`. -/
  hx0 : x ((Protocol.readout W P N1 k).tIn (n + 1)) =
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).x0
  /-- At the planting time the readout of the curve has the flow maps, temperature amplitudes and
  vorticities of the protocol readout, for every layer `j ≤ n + 1`. -/
  hagree : ∀ j : ℕ, j ≤ n + 1 →
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).M j
        ((Protocol.readout W P N1 k).tIn (n + 1)) =
          (Protocol.readout W P N1 k).M j ((Protocol.readout W P N1 k).tIn (n + 1)) ∧
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Theta j
        ((Protocol.readout W P N1 k).tIn (n + 1)) =
          (Protocol.readout W P N1 k).Theta j ((Protocol.readout W P N1 k).tIn (n + 1)) ∧
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Omega j
        ((Protocol.readout W P N1 k).tIn (n + 1)) =
          (Protocol.readout W P N1 k).Omega j ((Protocol.readout W P N1 k).tIn (n + 1))
  /-- At the planting time the stirring angle of the curve is that of the protocol readout. -/
  hpsi : (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).psi
        ((Protocol.readout W P N1 k).tIn (n + 1)) =
    (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 1))
  /-- The curve solves the stage field with kick `λ` on `[t_in(n + 1), c]` inside the allowed
  states. -/
  hx : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.readout W P N1 k).tIn (n + 1)) c x
  /-- Hypothesis (H) holds for the protocol readout at stage `n + 1`. -/
  hH : hypH W L P eps epsS N1 k (Protocol.readout W P N1 k) (n + 1)

/-- The data of `StageCtx` with the hypotheses of the recovery of the older layers,
`OlderLayersDriftAlongStatement`: the interval is short, and along the curve the older layers stay
in their bootstrap bands. -/
structure RecCtx extends StageCtx where
  /-- The interval `[t_in(n + 1), c]` is not empty. -/
  htinc : (Protocol.readout W P N1 k).tIn (n + 1) ≤ c
  /-- The interval lasts at most `2 CS / σ_{n-1}`. -/
  hlen : c - (Protocol.readout W P N1 k).tIn (n + 1) ≤
    2 * (W.CS / (Protocol.readout W P N1 k).sigma (n + 1 - 2))
  /-- On `[t_in(n + 1), c]` the readout of the curve keeps the vorticities of the layers `j ≤ n - 1`
  in `[cW σ_j/2, 2 CW σ_j]` with gradient ratios within `2ε` of `1`, the relative tilts of the
  layers `j ≤ n` in `[cϑ s_j/2, 2 Cϑ s_j]`, and for `n ≥ 2` the polar angle of layer `n` within
  `cϑ s_n/4` of `0`. -/
  hbox : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1)) c,
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 →
      1 / 2 * W.cW * (Protocol.readoutOfCurve
        (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).sigma j ≤
        (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Omega j t ∧
      (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Omega j t ≤
        2 * W.CW * (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).sigma j ∧
      (Window.relTol (2 * eps)).Mem
        ((Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Aamp P N1 j t /
          (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).sigma j ^ 2)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 →
      1 / 2 * W.cvth * (Protocol.readoutOfCurve
        (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).sTilt P N1 k j ≤
        (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).vartheta j t ∧
      (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).vartheta j t ≤
        2 * W.Cvth * (Protocol.readoutOfCurve
          (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).sTilt P N1 k j) ∧
    (2 ≤ n → |(Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).phi
          (n + 1 - 1) t| ≤
      W.cvth / 4 * (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).sTilt P
          N1 k (n + 1 - 1))

namespace RecCtx

/-- The protocol data of the construction for the design, `N₁` and `k` of the context. -/
@[expose] def c3pd (Q : RecCtx) : ProtocolData := Protocol.protocolData Q.W.CS Q.P Q.N1 Q.k

/-- The protocol readout `S`, against whose landing values the drifts are measured. -/
@[expose] def c3S (Q : RecCtx) : SkeletonReadout := Protocol.readout Q.W Q.P Q.N1 Q.k

/-- The stage setup of stage `n`, which plants layer `n + 1`. -/
@[expose] def Sn (Q : RecCtx) : Protocol.StageSetup Q.n := Protocol.Readout.stageSetup Q.c3pd Q.n

/-- The readout `R` of the curve `x`, with the protocol frame and the planting of stage `n`. -/
@[expose] def c3R (Q : RecCtx) : SkeletonReadout :=
  Protocol.readoutOfCurve (Protocol.frameOf Q.P Q.c3pd) Q.Sn.P Q.x

/-- The vorticity numbered `i + 1` in `R` is the vorticity of layer `i` of the curve. -/
theorem R_Omega (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) : Q.c3R.Omega (i.val + 1) t =
    (Q.x t).Omega i :=
  Protocol.readoutOfCurve_Omega _ _ _ _ i t

/-- The temperature amplitude numbered `i + 1` in `R` is that of layer `i` of the curve. -/
theorem R_Theta (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) : Q.c3R.Theta (i.val + 1) t =
    (Q.x t).Theta i :=
  Protocol.readoutOfCurve_Theta _ _ _ _ i t

/-- The covector numbered `i + 1` in `R` is the covector `ζ_i` of the curve for the planting of
stage `n`. -/
theorem R_zeta (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) : Q.c3R.zeta (i.val + 1) t =
    Readings.zeta Q.Sn.P (Q.x t) i :=
  Protocol.readoutOfCurve_zeta _ _ _ _ i t

/-- The polar angle numbered `i + 1` in `R` is the tilt chart of layer `i` of the curve. -/
theorem R_phi (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) :
    Q.c3R.phi (i.val + 1) t = BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i :=
  Protocol.readoutOfCurve_phi _ _ _ _ i t

/-- The stirring angle of `R` is that of the curve. -/
private theorem R_psi (Q : RecCtx) (t : ℝ) : Q.c3R.psi t = (Q.x t).psi := rfl

/-- `R` and `S` have the same gradient scales. -/
theorem R_sigma (Q : RecCtx) : Q.c3R.sigma = Q.c3S.sigma := by rfl

/-- `R` and `S` have the same planting tilts `s_m`. -/
private theorem R_sTilt (Q : RecCtx) (m : ℕ) :
    Q.c3R.sTilt Q.P Q.N1 Q.k m = Q.c3S.sTilt Q.P Q.N1 Q.k m := by
  rfl

/-- The amplitude `-Θ` numbered `i + 1` in `R` is that of layer `i` of the curve. -/
theorem R_Pamp (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) : Q.c3R.Pamp (i.val + 1) t =
    Readings.Pamp (Q.x t) i := by
  unfold SkeletonReadout.Pamp Readings.Pamp; rw [Q.R_Theta]

/-- `log |ζ|` numbered `i + 1` in `R` is that of layer `i` of the curve. -/
theorem R_rho (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) : Q.c3R.rho (i.val + 1) t =
    Readings.rho Q.Sn.P (Q.x t) i := by
  unfold SkeletonReadout.rho Readings.rho; rw [Q.R_zeta]

/-- The frequency of layer `i` in the planting of stage `n` is `N_{i+1}`. -/
theorem Sn_Nlay (Q : RecCtx) (i : Fin (Q.n + 1)) : Q.Sn.P.Nlay i = N Q.P Q.N1 (i.val + 1) :=
  ReadoutAlong.stageSetup_P_Nlay Q.W Q.P Q.N1 Q.k Q.n i

/-- The gradient amplitude numbered `i + 1` in `R` is the gradient amplitude of layer `i` of the
curve. -/
theorem R_Aamp (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) :
    Q.c3R.Aamp Q.P Q.N1 (i.val + 1) t = Readings.Aamp Q.Sn.P (Q.x t) i := by
  unfold SkeletonReadout.Aamp Readings.Aamp
  rw [ite_eq_right (Nat.succ_ne_zero _), Q.R_zeta, Q.Sn_Nlay, ← Q.R_Pamp i t]

/-- The relative tilt `ϑ_{i+1}` of `R` is the relative tilt of layer `i` of the curve, measured from
`-ψ` for the lowest layer. -/
private theorem R_vartheta (Q : RecCtx) (i : Fin (Q.n + 1)) (t : ℝ) :
    Q.c3R.vartheta (i.val + 1) t = BoxesGrowth.relTilt Q.Sn.P (Q.x t) i := by
  unfold SkeletonReadout.vartheta SkeletonReadout.tilt BoxesGrowth.relTilt
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, Q.R_phi]
  by_cases h : i.val = 0
  · rw [ite_eq_left h, dite_eq_left h, Q.R_psi]; ring
  · rw [ite_eq_right h, dite_eq_right h]
    have e : i.val = (i.val - 1) + 1 := by omega
    have := Q.R_phi ⟨i.val - 1, by omega⟩ t
    simp only at this
    rw [← e] at this
    rw [this]

/-- At the planting time the vorticity of layer `i` of the curve is the vorticity numbered `i + 1`
of the protocol readout. -/
theorem x_tIn_Omega (Q : RecCtx) (i : Fin (Q.n + 1)) :
    (Q.x (Q.c3S.tIn (Q.n + 1))).Omega i = Q.c3S.Omega (i.val + 1) (Q.c3S.tIn (Q.n + 1)) := by
  rw [← Q.R_Omega]; exact (Q.hagree (i.val + 1) (by omega)).2.2

/-- The thresholds of record are nonnegative. -/
theorem c3_thNonneg (Q : RecCtx) : Q.c3pd.th.Nonneg := Protocol.thresholdsOfRecord_nonneg

/-- The relative tilt window of `hbox` in the coordinates of the curve: for `i + 1 ≤ n` the relative
tilt of layer `i` lies in `[cϑ s_{i+1}/2, 2 Cϑ s_{i+1}]`. -/
theorem box_vth (Q : RecCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (i : Fin (Q.n + 1))
    (hi : i.val + 1 ≤ Q.n) :
    1 / 2 * Q.W.cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) ≤ BoxesGrowth.relTilt Q.Sn.P (Q.x t) i ∧
    BoxesGrowth.relTilt Q.Sn.P (Q.x t) i ≤ 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) := by
  have h : 1 / 2 * Q.W.cvth * Q.c3R.sTilt Q.P Q.N1 Q.k (i.val + 1) ≤ Q.c3R.vartheta (i.val + 1) t ∧
      Q.c3R.vartheta (i.val + 1) t ≤ 2 * Q.W.Cvth * Q.c3R.sTilt Q.P Q.N1 Q.k (i.val + 1) :=
    (Q.hbox t ht).2.1 (i.val + 1) (by omega) (by omega)
  rw [Q.R_vartheta, Q.R_sTilt] at h
  exact h

/-- The polar angle cap of `hbox` in the coordinates of the curve: for `n ≥ 2` the tilt chart of
layer `n - 1` of the curve, the layer numbered `n` in `R`, is at most `cϑ s_n / 4` in size. -/
theorem box_cap (Q : RecCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (h2 : 2 ≤ Q.n) :
    |BoxesGrowth.tiltChart Q.Sn.P (Q.x t) ⟨Q.n - 1, by omega⟩| ≤
        Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := by
  have h : |Q.c3R.phi (Q.n + 1 - 1) t| ≤ Q.W.cvth / 4 * Q.c3R.sTilt Q.P Q.N1 Q.k (Q.n + 1 - 1) :=
    (Q.hbox t ht).2.2 h2
  have e : Q.n + 1 - 1 = (Q.n - 1) + 1 := by omega
  rw [e, Q.R_sTilt] at h
  rw [← Q.R_phi ⟨Q.n - 1, by omega⟩ t]
  have e2 : (Q.n - 1) + 1 = Q.n := by omega
  have e3 : Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n - 1 + 1) = Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := congrArg _ e2
  rw [e3] at h
  exact h

/-- The solution hypothesis written with the stage field `fieldWith` and the control of stage `n` at
kick `λ`. -/
theorem hx' (Q : RecCtx) :
    ODE.SolvesOn (StageField.fieldWith Q.c3pd.pr.eta Q.Sn.P
        (StageField.control Q.c3pd.pr Q.Sn.P Q.Sn.clock (Q.Sn.frozenAt Q.c3pd.pr Q.c3pd.th Q.lam)))
      (Q.Sn.U Q.c3pd.th) (Q.c3S.tIn (Q.n + 1)) Q.c Q.x :=
  Q.hx

/-- The abstract part `HypH` of hypothesis (H) at stage `n + 1`, with the constants from the
letters. -/
theorem hHyp (Q : RecCtx) :
    HypH (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS) Q.P Q.N1 Q.k Q.c3S (Q.n + 1) := Q.hH.1

/-- Along the curve every covector is nonzero, since the curve stays in the allowed states, where
every covector is longer than the nonnegative threshold. -/
theorem c3_zeta_ne_zero (Q : RecCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c)
    (i : Fin (Q.n + 1)) :
    Readings.zeta Q.Sn.P (Q.x t) i ≠ 0 :=
  norm_pos_iff.1 (Q.c3_thNonneg.len.trans_lt (Q.hx.mem t ht i).2.1)

/-- Along the curve the covectors of the two newest layers point upward, `ζ_i(1) > 0`, by the
threshold of the allowed states. -/
theorem chart_top_two (Q : RecCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c)
    (i : Fin (Q.n + 1))
    (hi : Q.n + 1 ≤ i.val + 2) : 0 < Readings.zeta Q.Sn.P (Q.x t) i 1 :=
  Q.c3_thNonneg.z2.trans_lt ((Q.hx.mem t ht i).2.2 hi)

/-- At the planting time the covector of layer `i` of the curve is the covector numbered `i + 1` of
the protocol readout. -/
theorem zeta_tIn (Q : RecCtx) (i : Fin (Q.n + 1)) :
    Readings.zeta Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i =
      Q.c3S.zeta (i.val + 1) (Q.c3S.tIn (Q.n + 1)) := by
  rw [← Q.R_zeta]
  have hM := (Q.hagree (i.val + 1) (by omega)).1
  have hp : Protocol.pOfPlanting Q.Sn.P (i.val + 1) = Protocol.pCovNo Q.c3pd (i.val + 1) := by
    rw [Protocol.pOfPlanting_eq]
    change (Protocol.Readout.stageSetup Q.c3pd Q.n).P.p i = _
    rw [← InitGeneric.stageOut_P_eq, Bridge.stageOut_P_p_eq_pCov' Q.c3pd Q.n i.val i.isLt]
    unfold Protocol.pCovNo
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  change Mat2.cotrans (Q.c3R.M (i.val + 1) (Q.c3S.tIn (Q.n + 1)))
      (Protocol.pOfPlanting Q.Sn.P (i.val + 1)) =
    Mat2.cotrans (Q.c3S.M (i.val + 1) (Q.c3S.tIn (Q.n + 1))) (Protocol.pCovNo Q.c3pd (i.val + 1))
  rw [hp]
  exact congrArg (fun M ↦ Mat2.cotrans M (Protocol.pCovNo Q.c3pd (i.val + 1))) hM

/-- At the planting time the covector of every landed layer `i + 1 ≤ n` points upward, by the floor
on `ζ(1)` in hypothesis (H). -/
private theorem chart_tIn (Q : RecCtx) (i : Fin (Q.n + 1)) (hi : i.val + 1 ≤ Q.n) :
    0 < Readings.zeta Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i 1 := by
  rw [Q.zeta_tIn]
  have h := Q.hHyp.zeta2_floor (i.val + 1) (by omega) (by omega)
  exact lt_of_lt_of_le Q.hW.zeta2Lo_pos h

/-- A sum over `Fin m` of `f q` guarded by `k < q ≤ l` is the sum of `f` over `Ioc k l`. -/
private theorem sum_Ioc_guard {m : ℕ} (k l : Fin m) (f : ℕ → ℝ) :
    (∑ q : Fin m, if k < q ∧ q ≤ l then f q.val else 0) = ∑ q ∈ Finset.Ioc k.val l.val, f q := by
  have h1 : (∑ q : Fin m, if k < q ∧ q ≤ l then f q.val else 0) =
      ∑ q : Fin m, (fun n : ℕ ↦ if k.val < n ∧ n ≤ l.val then f n else 0) q.val :=
    Finset.sum_congr rfl fun q _ ↦ by simp only [Fin.lt_def, Fin.le_def]
  rw [h1, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if k.val < n ∧ n ≤ l.val then f n else 0) m,
    ← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro h; exact ⟨lt_of_le_of_lt h.2 l.isLt, h⟩

/-- `8 Cϑ εs ≤ 1`, from the smallness of `εs` against `kVarthetaRate` and the domination of that
letter. -/
theorem Cvth_epss_small (Q : RecCtx) : 8 * Q.W.Cvth * Q.epsS ≤ 1 := by
  have h1 := Q.hsmall.vthRate_small
  have h2 := Q.hDom.kVarthetaRate_dom
  have hCW : (5 : ℝ) / 2 < Q.W.CW := by linarith [Q.hW.CW_gt, Q.hW.vbar_gt]
  have hCv : (1 : ℝ) < Q.W.Cvth := Q.hW.Cvth_gt
  have hCT : (2 : ℝ) < Q.W.CT := by change (2 : ℝ) < 2 * Q.W.CS; linarith [Q.hW.CS_gt]
  have hεs : 0 ≤ Q.epsS := Q.hεs.le
  have h5 : 50 * Q.W.Cvth ≤ Q.L.kVarthetaRate := by nlinarith
  have h4 : 80 * Q.W.Cvth ≤ Q.L.kVarthetaRate * Q.W.CT := by nlinarith
  nlinarith

/-- Along the curve every older layer `i` with `i + 2 ≤ n` keeps its tilt chart below `π/2` in size.
Its tilt is the polar angle of layer `n - 1`, at most `cϑ s_n / 4` by `hbox`, minus the angle
between the two layers, at most `2 Cϑ` times the sum of the tilts `s_q` above it. The hypotheses
`s_q ≤ εs`, `s_q ≥ 0` and the tail sums `Σ s_l ≤ εs s_q` keep the total small. -/
private theorem abs_tiltChart_old_lt (Q : RecCtx)
    (hsle : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → Q.c3S.sTilt Q.P Q.N1 Q.k q ≤ Q.epsS)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (htail : ∀ q m : ℕ, 1 ≤ q → q ≤ m → m ≤ Q.n →
      ∑ l ∈ Finset.Ioc q m, Q.c3S.sTilt Q.P Q.N1 Q.k l ≤ Q.epsS * Q.c3S.sTilt Q.P Q.N1 Q.k q)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) :
    |BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i| < Real.pi / 2 := by
  have hn2 : 2 ≤ Q.n := by omega
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, by omega⟩ with hp
  have hip : i ≤ p := Fin.le_def.2 (by simp [hp]; omega)
  obtain ⟨-, hvth, hcap⟩ := Q.hbox t ht
  have hpar : |BoxesGrowth.tiltChart Q.Sn.P (Q.x t) p| ≤
      Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := by
    have h := hcap hn2
    have e : Q.n + 1 - 1 = p.val + 1 := by simp [hp]; omega
    rw [e] at h
    change |Q.c3R.phi (p.val + 1) t| ≤ Q.W.cvth / 4 * Q.c3R.sTilt Q.P Q.N1 Q.k (p.val + 1) at h
    rw [Q.R_phi, Q.R_sTilt] at h
    have e2 : p.val + 1 = Q.n := by simp [hp]; omega
    rwa [e2] at h
  have hwin : ∀ q : Fin (Q.n + 1), i < q → q ≤ p →
      0 ≤ BoxesGrowth.relTilt Q.Sn.P (Q.x t) q ∧
        BoxesGrowth.relTilt Q.Sn.P (Q.x t) q ≤
          2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (q.val + 1) := by
    intro q _ hqp
    have hq1 : 1 ≤ q.val + 1 := by omega
    have hqn : q.val + 1 ≤ Q.n + 1 - 1 := by have := Fin.le_def.1 hqp; simp [hp] at this; omega
    have h := hvth (q.val + 1) hq1 hqn
    change 1 / 2 * Q.W.cvth * Q.c3R.sTilt Q.P Q.N1 Q.k (q.val + 1) ≤ Q.c3R.vartheta (q.val + 1) t ∧
      Q.c3R.vartheta (q.val + 1) t ≤ 2 * Q.W.Cvth * Q.c3R.sTilt Q.P Q.N1 Q.k (q.val + 1) at h
    rw [Q.R_vartheta, Q.R_sTilt] at h
    have hs : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (q.val + 1) := hs0 _ hq1 (by omega)
    exact ⟨le_trans (by nlinarith [Q.hW.cvth_pos]) h.1, h.2⟩
  have hθ := (OldStrainState.abs_thetaIdx_le Q.Sn.P (Q.x t) i p hip hwin).2
  rw [sum_Ioc_guard i p (fun q ↦ 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (q + 1)),
      ← Finset.mul_sum] at hθ
  have hsum : ∑ q ∈ Finset.Ioc i.val p.val, Q.c3S.sTilt Q.P Q.N1 Q.k (q + 1) ≤ 2 * Q.epsS := by
    have hpv : p.val = Q.n - 1 := by simp [hp]
    rw [hpv]
    rcases Nat.eq_or_lt_of_le (show i.val ≤ Q.n - 1 by omega) with heq | _
    · rw [heq]; simp [Q.hεs.le]
    · have e1 : ∑ q ∈ Finset.Ioc i.val (Q.n - 1), Q.c3S.sTilt Q.P Q.N1 Q.k (q + 1) =
          ∑ q ∈ (Finset.Ioc i.val (Q.n - 1)).map (addRightEmbedding 1),
            Q.c3S.sTilt Q.P Q.N1 Q.k q := by
        grind
      rw [e1, Finset.map_add_right_Ioc, ← Finset.Icc_add_one_left_eq_Ioc,
          show Q.n - 1 + 1 = Q.n by omega,
        Finset.Icc_eq_cons_Ioc (by omega), Finset.sum_cons]
      have h1 := hsle (i.val + 1 + 1) (by omega) (by omega)
      have h2 := htail (i.val + 1 + 1) Q.n (by omega) (by omega) le_rfl
      have h0 := hs0 (i.val + 1 + 1) (by omega) (by omega)
      have h3 : Q.epsS ≤ 1 := by linarith [Q.hsmall.epss_le_half]
      nlinarith
  have hdec : BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i = BoxesGrowth.tiltChart Q.Sn.P (Q.x t) p -
      OldStrainState.thetaIdx Q.Sn.P (Q.x t) i p := by unfold OldStrainState.thetaIdx; ring
  rw [hdec]
  have habs := (abs_sub _ _).trans (add_le_add hpar hθ)
  have hsm := Q.Cvth_epss_small
  have hsn : Q.c3S.sTilt Q.P Q.N1 Q.k Q.n ≤ Q.epsS := hsle Q.n hn2 le_rfl
  have hsn0 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := hs0 Q.n (by omega) le_rfl
  have hcv := Q.hW.cvth_pos
  have hcv' := Q.hW.cvth_lt
  have hε4 : Q.epsS ≤ 1 / 2 := Q.hsmall.epss_le_half
  have hCv := Q.hW.Cvth_gt
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpv' : p.val = Q.n - 1 := by simp [hp]
  have hS0 : 0 ≤ ∑ q ∈ Finset.Ioc i.val p.val, Q.c3S.sTilt Q.P Q.N1 Q.k (q + 1) :=
    Finset.sum_nonneg fun q hq ↦ hs0 (q + 1) (by omega) (by grind)
  nlinarith [habs, hsum, hsm, hsn, hsn0, hS0]

/-- Along the curve the covector of every landed layer `i + 1 ≤ n` keeps pointing upward. The older
layers keep their tilt below `π/2` (`abs_tiltChart_old_lt`) and start upward (`chart_tIn`), so they
stay upward, and the top two layers point upward by `chart_top_two`. -/
theorem charts_along (Q : RecCtx)
    (hsle : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → Q.c3S.sTilt Q.P Q.N1 Q.k q ≤ Q.epsS)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (htail : ∀ q m : ℕ, 1 ≤ q → q ≤ m → m ≤ Q.n →
      ∑ l ∈ Finset.Ioc q m, Q.c3S.sTilt Q.P Q.N1 Q.k l ≤ Q.epsS * Q.c3S.sTilt Q.P Q.N1 Q.k q) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ i : Fin (Q.n + 1), i.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x t) i 1 := by
  intro t ht i hi
  rcases Nat.lt_or_ge (i.val + 2) (Q.n + 1) with hOld | hpar
  · exact RecoverGParentCore.zeta2_persist_along Q.hx' i (fun s hs ↦ Q.c3_zeta_ne_zero hs i)
      (fun s hs ↦ Q.abs_tiltChart_old_lt hsle hs0 htail hs i (by omega)) (Q.chart_tIn i hi) t ht
  · exact Q.chart_top_two ht i hpar

end RecCtx

open AffineCore.Protocol AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.CarriedDrift

/-- Under (H) at stage `n + 1` and the schedule facts, the planting tilts satisfy `0 < s_q ≤ εs` for
`2 ≤ q ≤ n + 1`. -/
theorem c3s_sTilt {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (q : ℕ) (h2 : 2 ≤ q) (hq : q ≤ n + 1) :
    0 < S.sTilt P N1 k q ∧ S.sTilt P N1 k q ≤ εs :=
  ⟨SchedS3.s_pos (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.1 h2 hq,
    SchedS3.s_le (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.1 h2 hq⟩

/-- The tilts above a stage are small against it: `Σ_{q < l ≤ n'} s_l ≤ εs s_q` for
`1 ≤ q ≤ n' ≤ n + 1`. -/
theorem c3s_sTilt_tail {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (q n' : ℕ) (h1 : 1 ≤ q) (hqn : q ≤ n')
    (hn : n' ≤ n + 1) :
    ∑ l ∈ Finset.Ioc q n', S.sTilt P N1 k l ≤ εs * S.sTilt P N1 k q :=
  SchedS4.tail (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.2.1 h1 hqn hn

/-- The rate scales grow by a factor at least `1/εs` from stage to stage:
`σ_{q-1} s_q ≤ εs σ_q s_{q+1}` for `2 ≤ q ≤ n`. -/
theorem c3s_sigma_s_step {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (q : ℕ) (h2 : 2 ≤ q) (hq : q ≤ n) :
    S.sigma (q - 1) * S.sTilt P N1 k q ≤ εs * (S.sigma q * S.sTilt P N1 k (q + 1)) :=
  sched_S14.sigma_s_step (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.2.2 h2
      (by omega)

/-- The rate scales of the earlier stages sum to about the last one:
`(1 - εs) Σ_{1 ≤ i ≤ q-2} σ_i s_{i+1} ≤ s_{q-1} σ_{q-2}` for `3 ≤ q ≤ n + 1`. -/
theorem c3s_sum_sigma_s {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (q : ℕ) (h3 : 3 ≤ q) (hq : q ≤ n + 1) :
    (1 - εs) * (∑ i ∈ Finset.Icc 1 (q - 2), S.sigma i * S.sTilt P N1 k (i + 1)) ≤
      S.sTilt P N1 k (q - 1) * S.sigma (q - 2) :=
  sched_S14.sum_sigma_s (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.2.2 h3 hq

/-- The total drift budget of the relative tilt of an older layer: for `0 < i < n`, its rate scale
`σ_i s_{i+1}`, plus `s_i σ_{i-1}` when `i ≥ 2`, times the time `c - t_b(i + 1)` since the next
landing is at most `2 CT εs`. It combines the elapsed time bound `c3s_elapsed` with
`c3s_sigma_s_step`, and supplies the span hypothesis of `c3v_vartheta_of`. -/
theorem c3s_vth_span {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hW : W.Valid) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    {c : ℝ} (hlen : c - S.tIn (n + 1) ≤ 2 * (W.CS / S.sigma (n + 1 - 2)))
    (i : Fin n) (hi : 0 < i.val) :
    (S.sigma i.val * S.sTilt P N1 k (i.val + 1) +
        (if 3 ≤ i.val + 1 then S.sTilt P N1 k i.val * S.sigma (i.val - 1) else 0)) *
      (c - S.tB (i.val + 1)) ≤ 2 * W.CT * εs := by
  have h1 : 1 ≤ n := by omega
  have htB : S.tB (i.val + 1) = S.tIn (i.val + 1 + 1) :=
    (hH.1.times (i.val + 1) (by omega) (by omega)).2.2.2
  have hel := StageAnalysis.OldStrainDriftStatement.c3s_elapsed hH hsched hW hεs hsmall hεle hlen
      (i.val + 1 + 1)
      (by omega) (by omega)
  rw [show i.val + 1 + 1 - 2 = i.val by omega] at hel
  rw [htB]
  have hσ : 0 < S.sigma i.val := StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos hH _ (by omega)
  obtain ⟨hspos, hsle⟩ := c3s_sTilt hH hsched (i.val + 1) (by omega) (by omega)
  have hCT : 0 ≤ W.CT := by change 0 ≤ 2 * W.CS; linarith [hW.CS_gt]
  have hε1 : εs ≤ 1 := by linarith [hsmall.epss_le_half]
  have hA : S.sigma i.val * S.sTilt P N1 k (i.val + 1) +
      (if 3 ≤ i.val + 1 then S.sTilt P N1 k i.val * S.sigma (i.val - 1) else 0) ≤
      S.sigma i.val * S.sTilt P N1 k (i.val + 1) * (1 + εs) := by
    split_ifs with h3
    · have hstep := c3s_sigma_s_step hH hsched i.val (by omega) (by omega)
      nlinarith [hstep]
    · nlinarith [mul_nonneg hσ.le hspos.le]
  have hA0 : 0 ≤ S.sigma i.val * S.sTilt P N1 k (i.val + 1) +
      (if 3 ≤ i.val + 1 then S.sTilt P N1 k i.val * S.sigma (i.val - 1) else 0) := by
    split_ifs
    · have hσ' : 0 < S.sigma (i.val - 1) :=
        StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos hH _ (by omega)
      obtain ⟨hs', -⟩ := c3s_sTilt hH hsched i.val (by omega) (by omega)
      positivity
    · rw [add_zero]; positivity
  calc _ ≤ (S.sigma i.val * S.sTilt P N1 k (i.val + 1) +
          (if 3 ≤ i.val + 1 then S.sTilt P N1 k i.val * S.sigma (i.val - 1) else 0)) * (W.CT /
            S.sigma i.val) :=
        mul_le_mul_of_nonneg_left hel hA0
    _ ≤ S.sigma i.val * S.sTilt P N1 k (i.val + 1) * (1 + εs) * (W.CT / S.sigma i.val) :=
        mul_le_mul_of_nonneg_right hA (div_nonneg hCT hσ.le)
    _ = W.CT * (S.sTilt P N1 k (i.val + 1) * (1 + εs)) := by field_simp
    _ ≤ W.CT * (εs * 2) := by
        apply mul_le_mul_of_nonneg_left _ hCT
        nlinarith
    _ = 2 * W.CT * εs := by ring

/-- A sum over `Fin m` of `f k` guarded by `k < b`, with `b ≤ m`, is the sum of `f` over
`range b`. -/
theorem c3s_sum_guard_lt {m : ℕ} (b : ℕ) (hb : b ≤ m) (f : ℕ → ℝ) :
    (∑ k : Fin m, if k.val < b then f k.val else 0) = ∑ p ∈ Finset.range b, f p := by
  rw [Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ if q < b then f q else 0) m, ← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by omega, h⟩

/-- A sum over `Fin m` of `f l` guarded by `k < l ≤ q` is the sum of `f` over
`Ico (k + 1) (q + 1)`. -/
theorem c3s_sum_guard_Ico {m : ℕ} (k q : Fin m) (f : ℕ → ℝ) :
    (∑ l : Fin m, if k < l ∧ l ≤ q then f l.val else 0) =
      ∑ r ∈ Finset.Ico (k.val + 1) (q.val + 1), f r := by
  rw [RecCtx.sum_Ioc_guard, Finset.Ico_add_one_add_one_eq_Ioc]

/-- The sum of the tilt caps `2 Cϑ s_{l+1}` over the layers `kk < l ≤ i` is at most
`2 Cϑ (1 + εs) s_{kk+2}`. -/
theorem c3s_thetaCap_le {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hW : W.Valid)
    (kk i : Fin (n + 1)) (hki : kk < i) (hi : i.val + 1 ≤ n) :
    (∑ l : Fin (n + 1), if kk < l ∧ l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0) ≤
      2 * W.Cvth * ((1 + εs) * S.sTilt P N1 k (kk.val + 2)) := by
  rw [show (∑ l : Fin (n + 1), if kk < l ∧
      l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0) =
      2 * W.Cvth * ∑ r ∈ Finset.Ico (kk.val + 1) (i.val + 1), S.sTilt P N1 k (r + 1) by
    rw [Finset.mul_sum, ← c3s_sum_guard_Ico kk i (fun r ↦ 2 * W.Cvth * S.sTilt P N1 k (r + 1))]]
  rw [Finset.sum_Ico_add' (fun r ↦ S.sTilt P N1 k r) (kk.val + 1) (i.val + 1) 1,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hCv : 0 ≤ 2 * W.Cvth := by linarith [hW.Cvth_gt]
  apply mul_le_mul_of_nonneg_left _ hCv
  have hIco : Finset.Ico (kk.val + 1 + 1 + 1) (i.val + 1 + 1) =
      Finset.Ioc (kk.val + 2) (i.val + 1) := by
    grind
  rw [hIco, show kk.val + 1 + 1 = kk.val + 2 by omega]
  have htail := c3s_sTilt_tail hH hsched (kk.val + 2) (i.val + 1) (by omega) (by omega) (by omega)
  linarith

/-- The sum `c3TiltSum` of the tilt caps `2 Cϑ s` over the layers between `kk` and `q` is at most
`2 Cϑ (1 + εs) s_{kk+2}`, its first term up to the tail sum of the tilts. -/
private theorem c3s_tiltSum_le {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (hW : W.Valid)
    (kk q : Fin (n + 1)) (hkq : kk < q) (hq : q.val + 1 ≤ n) :
    c3TiltSum (2 * W.Cvth) (Protocol.protocolData W.CS P N1 k) n kk q ≤
      2 * W.Cvth * ((1 + εs) * (Protocol.readout W P N1 k).sTilt P N1 k (kk.val + 2)) := by
  unfold c3TiltSum
  simp only [show ∀ l : ℕ, tiltScaleAt (Protocol.protocolData W.CS P N1 k) l =
      (Protocol.readout W P N1 k).sTilt P N1 k (l + 1) from
    fun l ↦ (Skeleton.ReadoutDict.readout_sTilt_succ W P N1 k l).symm]
  exact c3s_thetaCap_le hH hsched hW kk q hkq hq

/-- The rate bound `c3VthRate` for the relative tilt of the older layer `i`, built from the
vorticity caps `2 CW σ` and the tilt caps `2 Cϑ s` of the layers below, is at most
`kVarthetaRate (σ_i s_{i+1} + s_i σ_{i-1})`, the second term only for `i ≥ 2`. The tilt sums are cut
by `c3s_tiltSum_le`, the earlier rate scales by `c3s_sum_sigma_s`, and `20 CW Cϑ ≤ kVarthetaRate`.
It supplies the rate hypothesis of `c3v_vartheta_of`. -/
theorem c3s_vth_rate {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (hW : W.Valid)
    (hDom : L.Dominates W P) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (i : Fin n) (hi : 0 < i.val) :
    c3VthRate (2 * W.CW) (2 * W.Cvth) (Protocol.protocolData W.CS P N1 k) n i ≤
      L.kVarthetaRate * ((Protocol.readout W P N1 k).sigma i.val * (Protocol.readout W P N1 k).sTilt
        P N1 k (i.val + 1) +
        (if 3 ≤
          i.val +
          1 then
          (Protocol.readout W P N1 k).sTilt P N1 k i.val *
           (Protocol.readout W P N1 k).sigma (i.val - 1)
          else 0)) := by
  have hε4 := StageAnalysis.OldStrainDriftStatement.c3s_epss_le hsmall hεle
  have hCW : 1 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hkR := hDom.kVarthetaRate_dom
  have hK : 0 ≤ W.CW * W.Cvth := by positivity
  have hσe : ∀ q : ℕ, sigAt (Protocol.protocolData W.CS P N1 k) q =
      (Protocol.readout W P N1 k).sigma (q + 1) :=
    fun q ↦ (Bridge.readout_sigma_succ W P N1 k q).symm
  have hse : ∀ l : ℕ, tiltScaleAt (Protocol.protocolData W.CS P N1 k) l =
      (Protocol.readout W P N1 k).sTilt P N1 k (l + 1) :=
    fun l ↦ (Skeleton.ReadoutDict.readout_sTilt_succ W P N1 k l).symm
  set S := Protocol.readout W P N1 k
  have hσi : 0 < S.sigma i.val := StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos
      hH _ (by omega)
  obtain ⟨hspos, -⟩ := c3s_sTilt hH hsched (i.val + 1) (by omega) (by omega)
  set M := S.sigma i.val * S.sTilt P N1 k (i.val + 1) with hM
  set T := (if 3 ≤ i.val + 1 then S.sTilt P N1 k i.val * S.sigma (i.val - 1) else 0) with hT
  have hmain : 0 ≤ M := by positivity
  have hlast : 2 * W.CW * sigAt (Protocol.protocolData W.CS P N1 k) (i.val - 1) *
      (2 * W.Cvth * tiltScaleAt (Protocol.protocolData W.CS P N1 k) i.val) =
        4 * (W.CW * W.Cvth) * M := by
    grind
  have hterm : ∀ kk : Fin (n + 1), kk.val + 1 < i.val →
      2 * W.CW * sigAt (Protocol.protocolData W.CS P N1 k) kk *
          (c3TiltSum (2 * W.Cvth) (Protocol.protocolData W.CS P N1 k) n kk i.castSucc +
            c3TiltSum (2 * W.Cvth) (Protocol.protocolData W.CS P N1 k) n kk
              ⟨i.val - 1, by omega⟩) ≤
        (8 * (W.CW * W.Cvth) * (1 + εs)) *
          (S.sigma (kk.val + 1) * S.sTilt P N1 k (kk.val + 1 + 1)) := by
    intro kk hk
    rw [hσe]
    have hσk : 0 < S.sigma (kk.val + 1) :=
      StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos hH _ (by omega)
    have h1 := c3s_tiltSum_le hH hsched hW kk i.castSucc
        (by rw [Fin.lt_def, Fin.val_castSucc]; omega)
      (by rw [Fin.val_castSucc]; omega)
    have h2 := c3s_tiltSum_le hH hsched hW kk ⟨i.val - 1, by omega⟩
        (by rw [Fin.lt_def]; change kk.val < i.val - 1; omega)
      (by change i.val - 1 + 1 ≤ n; omega)
    have h0 : 0 ≤ 2 * W.CW * S.sigma (kk.val + 1) := by positivity
    calc _ ≤ 2 * W.CW * S.sigma (kk.val + 1) * (2 * W.Cvth *
        ((1 + εs) * S.sTilt P N1 k (kk.val + 2)) +
            2 * W.Cvth * ((1 + εs) * S.sTilt P N1 k (kk.val + 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) h0
      _ = (8 * (W.CW * W.Cvth) * (1 + εs)) *
          (S.sigma (kk.val + 1) * S.sTilt P N1 k (kk.val + 1 + 1)) := by ring
  have hsumK : c3VthK (2 * W.CW) (2 * W.Cvth) (Protocol.protocolData W.CS P N1 k) n i ≤
      (8 * (W.CW * W.Cvth) * (1 + εs)) *
        ∑ kk : Fin (n + 1), (if kk.val <
          i.val - 1 then S.sigma (kk.val + 1) * S.sTilt P N1 k (kk.val + 1 + 1) else 0) := by
    unfold c3VthK
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun kk _ ↦ ?_
    by_cases hk : kk.val + 1 < i.val
    · rw [ite_eq_left hk, ite_eq_left (by omega)]; exact hterm kk hk
    · rw [ite_eq_right hk, ite_eq_right (by omega)]; simp
  rw [c3s_sum_guard_lt (i.val - 1) (by omega) (fun p ↦
      S.sigma (p + 1) * S.sTilt P N1 k (p + 1 + 1))] at hsumK
  have hshift : ∑ p ∈ Finset.range (i.val - 1), S.sigma (p + 1) * S.sTilt P N1 k (p + 1 + 1) =
      ∑ p ∈ Finset.Ico 1 i.val, S.sigma p * S.sTilt P N1 k (p + 1) := by
    have h' := Finset.sum_Ico_add' (fun p ↦ S.sigma p * S.sTilt P N1 k (p + 1)) 0 (i.val - 1) 1
    simp only [zero_add, show i.val - 1 + 1 = i.val from by omega] at h'
    rw [Finset.range_eq_Ico]; exact h'
  rw [hshift] at hsumK
  set Sold := ∑ p ∈ Finset.Ico 1 i.val, S.sigma p * S.sTilt P N1 k (p + 1) with hSold
  have hold0 : 0 ≤ Sold := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    rw [Finset.mem_Ico] at hp
    have := StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos hH p (by omega)
    obtain ⟨hs', -⟩ := c3s_sTilt hH hsched (p + 1) (by omega) (by omega)
    positivity
  have hOld : (1 - εs) * Sold ≤ T := by
    rw [hT]
    split_ifs with h3
    · have hIcc : Finset.Ico 1 i.val = Finset.Icc 1 (i.val + 1 - 2) := by rfl
      rw [hSold, hIcc]
      have := c3s_sum_sigma_s hH hsched (i.val + 1) h3 (by omega)
      rwa [show i.val + 1 - 1 = i.val by omega, show i.val + 1 - 2 = i.val - 1 by omega] at this
    · have he : Finset.Ico 1 i.val = ∅ := by grind
      rw [hSold, he, Finset.sum_empty, mul_zero]
  have hT0 : 0 ≤ T := le_trans (mul_nonneg (by linarith) hold0) hOld
  have hcore : 4 * M + 8 * (1 + εs) * Sold ≤ 20 * (M + T) := by nlinarith
  unfold c3VthRate
  calc _ ≤ (8 * (W.CW * W.Cvth) * (1 + εs)) * Sold + 4 * (W.CW * W.Cvth) *
        M := by rw [← hlast]; linarith
    _ = (W.CW * W.Cvth) * (4 * M + 8 * (1 + εs) * Sold) := by ring
    _ ≤ (W.CW * W.Cvth) * (20 * (M + T)) := mul_le_mul_of_nonneg_left hcore hK
    _ = (20 * W.CW * W.Cvth) * (M + T) := by ring
    _ ≤ L.kVarthetaRate * (M + T) := mul_le_mul_of_nonneg_right hkR (add_nonneg hmain hT0)

/-- The sum of the tilt caps over the layers `kk < l ≤ i` is at most `π/2`, by `c3s_thetaCap_le` and
the cone bound `2 Cϑ s ≤ εs s*`. It supplies the angle hypothesis of `e_rho_family`, which needs the
angles below `π/2` for `log |ζ|` to be nondecreasing. -/
theorem c3s_thetaCap_le_half_pi {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hW : W.Valid) (hP : P.Admissible) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (kk i : Fin (n + 1)) (hki : kk < i) (hi : i.val + 1 ≤ n) :
    (∑ l : Fin (n + 1), if kk < l ∧ l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0) ≤
      Real.pi / 2 := by
  have h1 := c3s_thetaCap_le hH hsched hW kk i hki hi
  have hcone : 2 * W.Cvth * S.sTilt P N1 k (kk.val + 2) ≤ εs * P.sStar :=
    SchedS3.cone_s (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.1 (by omega)
        (by omega)
  have hε4 := StageAnalysis.OldStrainDriftStatement.c3s_epss_le hsmall hεle
  have hε0 := hεs.le
  have hs1 := hP.sStar_lt_one
  have hs0 := hP.sStar_pos
  have hπ := Real.pi_gt_three
  have h2 : 2 * W.Cvth * ((1 + εs) * S.sTilt P N1 k (kk.val + 2)) =
      (1 + εs) * (2 * W.Cvth * S.sTilt P N1 k (kk.val + 2)) := by
    linarith
  rw [h2] at h1
  have h3 : (1 + εs) * (2 * W.Cvth * S.sTilt P N1 k (kk.val + 2)) ≤ (1 + εs) * (εs * P.sStar) :=
    mul_le_mul_of_nonneg_left hcone (by linarith)
  nlinarith [mul_nonneg hε0 hs0.le]

/-- The vorticity rate cap of the older layer `i + 1` is dominated by its letter:
`(1 + 2ε) σ_{i+1}²` times the angle cap `cϑ s_n / 4 + Σ 2 Cϑ s_{l+1}` is at most
`kOmRate σ_{i+1}² s_{i+2}`. It supplies the tilt cap hypothesis of `e_Omega_family`. -/
theorem c3s_Omega_dom {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hW : W.Valid)
    (hDom : L.Dominates W P) (hε : 0 < ε)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (i : Fin (n + 1)) (hi : i.val + 2 ≤ n) :
    (1 + 2 * ε) * S.sigma (i.val + 1) ^ 2 *
        (W.cvth / 4 * S.sTilt P N1 k n +
          ∑ l : Fin (n + 1), if i < l ∧
          l.val + 1 ≤ n then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0) ≤
      L.kOmRate * S.sigma (i.val + 1) ^ 2 * S.sTilt P N1 k (i.val + 2) := by
  have hε4 := StageAnalysis.OldStrainDriftStatement.c3s_epss_le hsmall hεle
  have hε14 : ε ≤ 1 / 4 := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hcv : W.cvth < 2 / 3 := hW.cvth_lt
  have hcv0 : 0 < W.cvth := hW.cvth_pos
  have hkO := hDom.kOmRate_dom
  obtain ⟨hs0, _⟩ := c3s_sTilt hH hsched (i.val + 2) (by omega) (by omega)
  have hq : (⟨n - 1, by omega⟩ : Fin (n + 1)).val = n - 1 := rfl
  have hsumEq : (∑ l : Fin (n + 1), if i < l ∧
      l.val + 1 ≤ n then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0) =
      ∑ l : Fin (n + 1), if i < l ∧
      l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1)) then
      2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0 := by
    grind
  rw [hsumEq]
  have htc := c3s_thetaCap_le hH hsched hW i ⟨n - 1, by omega⟩
      (by rw [Fin.lt_def]; change i.val < n - 1; omega)
    (by change n - 1 + 1 ≤ n; omega)
  have hsn : S.sTilt P N1 k n ≤ S.sTilt P N1 k (i.val + 2) := by
    rcases Nat.lt_or_ge (i.val + 2) n with hlt | hge
    · have htail := c3s_sTilt_tail hH hsched (i.val + 2) n (by omega) hlt.le (by omega)
      have hmem : S.sTilt P N1 k n ≤ ∑ l ∈ Finset.Ioc (i.val + 2) n, S.sTilt P N1 k l := by
        refine Finset.single_le_sum (fun l hl ↦ ?_) (Finset.mem_Ioc.2 ⟨hlt, le_rfl⟩)
        rw [Finset.mem_Ioc] at hl
        exact (c3s_sTilt hH hsched l (by omega) (by omega)).1.le
      nlinarith
    · exact le_of_eq (congrArg (S.sTilt P N1 k) (by omega))
  have hσ2 : 0 ≤ S.sigma (i.val + 1) ^ 2 := sq_nonneg _
  have h12 : 0 ≤ 1 + 2 * ε := by linarith
  have hcap : W.cvth / 4 * S.sTilt P N1 k n +
      (∑ l : Fin (n + 1), if i < l ∧
        l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1)) then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0) ≤
      3 * W.Cvth * S.sTilt P N1 k (i.val + 2) := by
    have h1 : W.cvth / 4 * S.sTilt P N1 k n ≤ W.cvth / 4 * S.sTilt P N1 k (i.val + 2) :=
      mul_le_mul_of_nonneg_left hsn (by linarith)
    have h2 : W.cvth / 4 * S.sTilt P N1 k (i.val + 2) ≤ W.Cvth / 4 * S.sTilt P N1 k (i.val + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have h3 : 2 * W.Cvth * ((1 + εs) * S.sTilt P N1 k (i.val + 2)) ≤
        2 * W.Cvth * ((5 / 4) * S.sTilt P N1 k (i.val + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hs0.le) (by linarith)
    have h4 : 0 ≤ W.Cvth * S.sTilt P N1 k (i.val + 2) := mul_nonneg (by linarith) hs0.le
    linarith [htc, h1, h2, h3, h4]
  calc (1 + 2 * ε) * S.sigma (i.val + 1) ^ 2 * _
      ≤ (1 + 2 * ε) * S.sigma (i.val + 1) ^ 2 * (3 * W.Cvth * S.sTilt P N1 k (i.val + 2)) :=
        mul_le_mul_of_nonneg_left hcap (mul_nonneg h12 hσ2)
    _ ≤ (3 / 2) * S.sigma (i.val + 1) ^ 2 * (3 * W.Cvth * S.sTilt P N1 k (i.val + 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hσ2
    _ = ((9 / 2) * W.Cvth) * S.sigma (i.val + 1) ^ 2 * S.sTilt P N1 k (i.val + 2) := by ring
    _ ≤ L.kOmRate * S.sigma (i.val + 1) ^ 2 * S.sTilt P N1 k (i.val + 2) := by
        apply mul_le_mul_of_nonneg_right _ hs0.le
        exact mul_le_mul_of_nonneg_right hkO hσ2

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BoxesGrowth
  AffineCore.Skeleton.StageAux.OldStrainState AffineCore.Skeleton.StageAux.CarriedDrift

/-- The data of `StageCtx` with the hypotheses of `OldStrainDriftAlong`: the end time `c` is an
admissible bootstrap time, and the readout of the curve satisfies both bootstrap boxes on
`[t_in(n + 1), c]`. -/
structure FullCtx extends StageCtx where
  /-- The end time `c` is an admissible bootstrap time for the readout of the curve. -/
  hJ : BootBJ W (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x) (n + 1) c
  /-- The readout of the curve satisfies both bootstrap boxes on `[t_in(n + 1), c]`. -/
  hB :
    BootB W P eps N1 k (Protocol.readoutOfCurve
      (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x) (n + 1) c

namespace FullCtx

/-- The protocol readout `S`. -/
@[expose] def c3S (Q : FullCtx) : SkeletonReadout := Protocol.readout Q.W Q.P Q.N1 Q.k

/-- The protocol data of the construction for the design, `N₁` and `k` of the context. -/
@[expose] def c3pd (Q : FullCtx) : ProtocolData := Protocol.protocolData Q.W.CS Q.P Q.N1 Q.k

/-- The stage setup of stage `n`, which plants layer `n + 1`. -/
@[expose] def Sn (Q : FullCtx) : Protocol.StageSetup Q.n := Protocol.Readout.stageSetup Q.c3pd Q.n

/-- The readout `R` of the curve, with the protocol frame and the planting of stage `n`. -/
@[expose] def c3R (Q : FullCtx) : SkeletonReadout :=
  Protocol.readoutOfCurve (Protocol.frameOf Q.P Q.c3pd) Q.Sn.P Q.x

/-- `R` and `S` have the same gradient scales. -/
theorem R_sigma (Q : FullCtx) : Q.c3R.sigma = Q.c3S.sigma := by unfold c3R c3S; rw [Q.hsig]; rfl

/-- `R` and `S` have the same planting times. -/
private theorem R_tIn (Q : FullCtx) : Q.c3R.tIn = Q.c3S.tIn := by unfold c3R c3S; rw [Q.htIn]; rfl

/-- `R` and `S` have the same planting tilts. -/
private theorem R_sTilt (Q : FullCtx) (m : ℕ) : Q.c3R.sTilt Q.P Q.N1 Q.k m =
    Q.c3S.sTilt Q.P Q.N1 Q.k m := by
  rfl

/-- `R` and `S` have the same tilt amplitudes `ϖ_m`. -/
theorem R_varpi (Q : FullCtx) (m : ℕ) : Q.c3R.varpi Q.P Q.N1 Q.k m =
    Q.c3S.varpi Q.P Q.N1 Q.k m := by
  rfl

/-- The box `BootBB1` of the newest two layers holds for `R` at every time of `[t_in(n + 1), c]`,
with the planting time of `S`. -/
theorem bootB1_at (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    BootBB1 Q.W Q.P Q.eps Q.N1 Q.k Q.c3R (Q.n + 1) t := by
  have h : ∀ t ∈ Icc (Q.c3R.tIn (Q.n + 1)) Q.c,
      BootBB1 Q.W Q.P Q.eps Q.N1 Q.k Q.c3R (Q.n + 1) t := Q.hB.1
  rw [Q.R_tIn] at h; exact h t ht

/-- The box `BootBB2` of the older layers holds for `R` at every time of `[t_in(n + 1), c]`, with
the planting time of `S`. -/
theorem bootB2_at (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    BootBB2 Q.W Q.P Q.eps Q.N1 Q.k Q.c3R (Q.n + 1) t := by
  have h : ∀ t ∈ Icc (Q.c3R.tIn (Q.n + 1)) Q.c,
      BootBB2 Q.W Q.P Q.eps Q.N1 Q.k Q.c3R (Q.n + 1) t := Q.hB.2
  rw [Q.R_tIn] at h; exact h t ht

/-- The bootstrap time condition with the times and scales of `S`: `t_in(n + 1) ≤ c ≤ t_b(n + 1)`
and `c - t_in(n + 1) ≤ CS / σ_{n-1}`. -/
theorem hJ' (Q : FullCtx) : Q.c3S.tIn (Q.n + 1) ≤ Q.c ∧ Q.c ≤ Q.c3S.tB (Q.n + 1) ∧
    Q.c - Q.c3S.tIn (Q.n + 1) ≤ Q.W.CS / Q.c3S.sigma (Q.n + 1 - 2) := by
  have h : Q.c3R.tIn (Q.n + 1) ≤ Q.c ∧ Q.c ≤ Q.c3R.tB (Q.n + 1) ∧ Q.c - Q.c3R.tIn (Q.n + 1) ≤
      Q.W.CS / Q.c3R.sigma (Q.n + 1 - 2) := Q.hJ
  have eB : Q.c3R.tB = Q.c3S.tB := by unfold c3R c3S; rw [Q.htB]; rfl
  rw [Q.R_tIn, Q.R_sigma, eB] at h; exact h

/-- The recovery context of a full context. The interval length bound follows from `hJ'`, the older
bands from `BootBB2`, and the cap on the polar angle of layer `n` from `BootBB1`, which gives
`|φ_n| ≤ 2 (Cφ + Cϑ) ϖ_{n+1}`, at most `cϑ s_n / 4` by the smallness condition `oldTilt_neg`. -/
@[expose] def toRec (Q : FullCtx) : RecCtx where
  toStageCtx := Q.toStageCtx
  htinc := Q.hJ'.1
  hlen := by
    have h := Q.hJ'.2.2
    have hσ : 0 < Q.c3S.sigma (Q.n + 1 - 2) :=
      StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH _ (by omega)
    have hCS : 0 ≤ Q.W.CS := by linarith [Q.hW.CS_gt]
    change Q.c - Q.c3S.tIn (Q.n + 1) ≤ 2 * (Q.W.CS / Q.c3S.sigma (Q.n + 1 - 2))
    exact h.trans (by have := div_nonneg hCS hσ.le; linarith)
  hbox := by
    intro t ht
    have ht' : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ht
    have h2 := Q.bootB2_at ht'
    have h1 := Q.bootB1_at ht'
    refine ⟨fun j hj hjn ↦ ⟨(h2.1 j hj hjn).1, (h2.1 j hj hjn).2.1, (h2.1 j hj hjn).2.2⟩,
      fun j hj hjn ↦ ⟨(h2.2.1 j hj hjn).1, (h2.2.1 j hj hjn).2.1⟩, fun hn2 ↦ ?_⟩
    have hcap := h1.1
    change |Q.c3R.phi (Q.n + 1 - 1) t| ≤ Q.W.cvth / 4 * Q.c3R.sTilt Q.P Q.N1 Q.k (Q.n + 1 - 1)
    rw [Q.R_varpi] at hcap
    rw [Q.R_sTilt, show Q.n + 1 - 1 = Q.n by omega]
    rw [show Q.n + 1 - 1 = Q.n by omega] at hcap
    refine hcap.trans ?_
    have hS3 := (StageAnalysis.OldStrainDriftStatement.c3s_facts Q.hH Q.hsched).2.1
    have hϖ : Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) ≤
        Q.epsS * Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n + 1 - 1) :=
      SchedS3.varpi_le_s_prev hS3 (by omega) le_rfl
    rw [show Q.n + 1 - 1 = Q.n by omega] at hϖ
    have hϖeq : Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) =
        logGain Q.P Q.N1 Q.k (Q.n + 1) * Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n + 1) :=
      SchedS3.varpi_eq hS3 (by omega) le_rfl
    have hL : 0 < logGain Q.P Q.N1 Q.k (Q.n + 1) :=
      SchedS5.L_pos (Q.hsched (Q.n + 1) (HoldMassLetters.clockLaw_of_hypH Q.hH)).2.2.2.2.1
        (by omega) le_rfl
    have hsn1 : 0 < Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n + 1) :=
      (c3s_sTilt Q.hH Q.hsched (Q.n + 1) (by omega) le_rfl).1
    have hϖ0 : 0 ≤ Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) := by rw [hϖeq]; positivity
    have hsn : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := (c3s_sTilt Q.hH Q.hsched Q.n hn2 (by omega)).1.le
    have hneg := Q.hsmall.oldTilt_neg
    have hε0 := Q.hεs.le
    rcases le_or_gt 0 (Q.W.Cphi + Q.W.Cvth) with hp | hng
    · have h1' : 2 * (Q.W.Cphi + Q.W.Cvth) * Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) ≤
          2 * (Q.W.Cphi + Q.W.Cvth) * (Q.epsS * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n) :=
            mul_le_mul_of_nonneg_left hϖ (by linarith)
      have h2' : 8 * (Q.W.Cphi + Q.W.Cvth) * Q.epsS * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n ≤
          Q.W.cvth * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n :=
        mul_le_mul_of_nonneg_right hneg hsn
      linarith
    · have : 2 * (Q.W.Cphi + Q.W.Cvth) * Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hϖ0
      have : 0 ≤ Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n :=
        mul_nonneg (by linarith [Q.hW.cvth_pos]) hsn
      linarith

/-- Along the curve of a full context the covector of every landed layer `i + 1 ≤ n` points
upward. -/
theorem c3_charts (Q : FullCtx) : ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ i : Fin (Q.n + 1),
    i.val + 1 ≤ Q.n →
    0 < Readings.zeta Q.Sn.P (Q.x t) i 1 := by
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
  exact Q.toRec.charts_along hsε hs0
    (fun q m h1 hqm hm ↦ c3s_sTilt_tail Q.hH Q.hsched q m h1 hqm (by change m ≤ Q.n at hm; omega))

/-- The recovery context has the same stage index. -/
theorem toRec_n (Q : FullCtx) : Q.toRec.n = Q.n := by rfl

/-- The recovery context has the same curve. -/
theorem toRec_x (Q : FullCtx) : Q.toRec.x = Q.x := by rfl

/-- The recovery context has the same windows. -/
theorem toRec_W (Q : FullCtx) : Q.toRec.W = Q.W := by rfl

/-- The recovery context has the same letters. -/
theorem toRec_L (Q : FullCtx) : Q.toRec.L = Q.L := by rfl

/-- The recovery context has the same design. -/
theorem toRec_P (Q : FullCtx) : Q.toRec.P = Q.P := by rfl

/-- The recovery context has the same first frequency. -/
theorem toRec_N1 (Q : FullCtx) : Q.toRec.N1 = Q.N1 := by rfl

/-- The recovery context has the same `ε`. -/
theorem toRec_eps (Q : FullCtx) : Q.toRec.eps = Q.eps := by rfl

/-- The recovery context has the same `εs`. -/
theorem toRec_epsS (Q : FullCtx) : Q.toRec.epsS = Q.epsS := by rfl

/-- The recovery context has the same protocol readout. -/
theorem toRec_S (Q : FullCtx) : Q.toRec.c3S = Q.c3S := by rfl

/-- The recovery context has the same stage setup. -/
theorem toRec_Sn (Q : FullCtx) : Q.toRec.Sn = Q.Sn := by rfl

/-- The recovery context has the same readout of the curve. -/
theorem toRec_R (Q : FullCtx) : Q.toRec.c3R = Q.c3R := by rfl

end FullCtx
end OldStrainDriftAlongStatement
end AffineCore.StageAnalysis
end
