/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Leaves.R05Extra
import AffineCore.Skeleton.Framework.IndexFacts
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.ReadoutAt
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.LemmaS.SchedFacets
import AffineCore.Design.Statement.Protocol.CurveReadout
import AffineCore.Skeleton.Framework.StageAux.HoldMassLetters
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import AffineCore.Skeleton.Framework.StageSchema

/-!
# Lemma 4.13 (d), the drift of the older layers, on the kick family

We reduce `OldStrainDriftStatement` to `OldStrainDriftAlongStatement`, the same drift bounds along
an arbitrary solution of the stage field (`c3_closed_main`; the closed form
`OldStrainDriftStatement.proof` is in the module
`AffineCore.Skeleton.Proofs.LemmaS.Lem413DRecoverClosed.AmplitudeDrift`, after the proof of
`OldStrainDriftAlongStatement`). On the window of stage `n` the family readout with kick `λ` is the
readout of the family trajectory (`c3_fam_Omega` and the lemmas after it), so the bootstrap boxes
pass to that readout (`c3_bootB_transfer`), and up to the planting time it agrees with the protocol
readout (`c3_anchor_fields`, `c3_anchor_derived`). `c3_closed_main` applies the recovery and carries
the bounds back.

We also prove schedule facts that the recovery modules share: the positivity and separation of the
scales `σ_q` (`c3s_sigma_pos`, `c3s_sigma_sep`), the order of the stage times, and the bound
`c - t_in(a) ≤ CT / σ_{a-2}` on the time elapsed since an earlier planting (`c3s_elapsed`). The last
one turns the rate bounds of part (d) into the increments bounded by `kOmegaIncr`, `kRhoIncr` and
`kLogPHold`.
-/

public section

noncomputable section

open Set


namespace AffineCore.LemmaS

namespace OldStrainDriftStatement

open Protocol Skeleton.StageAux

/-- At a time in the window of stage `n`, the layer numbered `i + 1` of the protocol run with kick
`λ` for that stage is layer `i` of the family trajectory of stage `n` with kick `λ`. -/
private theorem c3_fam_layer (pd : ProtocolData) (n : ℕ) (lam : ℝ) {t : ℝ}
    (ht : FamActive pd (n + 1) t) (i : Fin (n + 1)) :
    layerWith pd (n + 1) lam (i.val + 1) t =
      layerOfState ((Readout.stageSetup pd n).family pd.pr pd.th lam t) (i.val + 1) := by
  rw [layerWith_fam pd ht (i.val + 1) (Nat.succ_pos _) (by simp [i.isLt]), layerOfState_eq]
  rfl

/-- On the window of stage `n`, the vorticity of layer `i + 1` in the family readout with kick `λ`
equals its vorticity in the readout of the family trajectory. -/
private theorem c3_fam_Omega (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) (i : Fin (n + 1)) :
    (familyReadout W P N1 k (n + 1) lam).Omega (i.val + 1) t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).Omega (i.val + 1) t := by
  change (layerWith _ (n + 1) lam (i.val + 1) t).Omega = (layerOfState _ (i.val + 1)).Omega
  rw [c3_fam_layer _ n lam ht i]

/-- On the window of stage `n`, the temperature amplitude of layer `i + 1` in the family readout
equals its amplitude in the readout of the family trajectory. -/
private theorem c3_fam_Theta (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) (i : Fin (n + 1)) :
    (familyReadout W P N1 k (n + 1) lam).Theta (i.val + 1) t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).Theta (i.val + 1) t := by
  change (layerWith _ (n + 1) lam (i.val + 1) t).Theta = (layerOfState _ (i.val + 1)).Theta
  rw [c3_fam_layer _ n lam ht i]

/-- The planted unit vector of the protocol numbered `i + 1` is the planted vector `p_i` of the
planting of stage `n`. -/
private theorem c3_pCovNo_eq (pd : ProtocolData) (n : ℕ) (i : Fin (n + 1)) :
    pCovNo pd (i.val + 1) = pOfPlanting (Readout.stageSetup pd n).P (i.val + 1) := by
  rw [pOfPlanting_eq]
  show _ = (Readout.stageSetup pd n).P.p i
  rw [← Skeleton.StageAux.InitGeneric.stageOut_P_eq,
      Skeleton.StageAux.Bridge.stageOut_P_p_eq_pCov' pd n i.val i.isLt]
  unfold pCovNo
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]

/-- On the window of stage `n`, the covector of layer `i + 1` in the family readout equals its
covector in the readout of the family trajectory. -/
private theorem c3_fam_zeta (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) (i : Fin (n + 1)) :
    (familyReadout W P N1 k (n + 1) lam).zeta (i.val + 1) t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).zeta (i.val + 1) t := by
  change Mat2.cotrans (layerWith _ (n + 1) lam (i.val + 1) t).M (pCovNo _ (i.val + 1)) =
    Mat2.cotrans (layerOfState _ (i.val + 1)).M (pOfPlanting _ (i.val + 1))
  rw [c3_fam_layer _ n lam ht i, c3_pCovNo_eq _ n i]

/-- On the window of stage `n`, the polar angle of layer `i + 1` in the family readout equals its
angle in the readout of the family trajectory. -/
private theorem c3_fam_phi (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) (i : Fin (n + 1)) :
    (familyReadout W P N1 k (n + 1) lam).phi (i.val + 1) t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).phi (i.val + 1) t := by
  change Real.arcsin
      ((Mat2.unitVec (Mat2.cotrans (layerWith _ (n + 1) lam (i.val + 1) t).M
        (pCovNo _ (i.val + 1)))) 0) =
    Real.arcsin
      ((Mat2.unitVec (Mat2.cotrans (layerOfState _ (i.val + 1)).M (pOfPlanting _ (i.val + 1)))) 0)
  rw [c3_fam_layer _ n lam ht i, c3_pCovNo_eq _ n i]

/-- On the window of stage `n`, the stirring angle of the family readout equals the angle of the
family trajectory. -/
private theorem c3_fam_psi (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) :
    (familyReadout W P N1 k (n + 1) lam).psi t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).psi t := by
  change psiWith _ (n + 1) lam t = _
  rw [psiWith_fam _ ht, readoutOfCurve_psi]
  rfl

/-- `c3_fam_Omega` for a layer number `j` with `1 ≤ j ≤ n + 1`. -/
private theorem c3_fam_Omega' (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n + 1) : (familyReadout W P N1 k (n + 1) lam).Omega j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).Omega j t := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  exact c3_fam_Omega W P N1 k n lam ht ⟨i, by omega⟩

/-- `c3_fam_Theta` for a layer number `j` with `1 ≤ j ≤ n + 1`. -/
private theorem c3_fam_Theta' (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n + 1) : (familyReadout W P N1 k (n + 1) lam).Theta j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).Theta j t := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  exact c3_fam_Theta W P N1 k n lam ht ⟨i, by omega⟩

/-- `c3_fam_zeta` for a layer number `j` with `1 ≤ j ≤ n + 1`. -/
private theorem c3_fam_zeta' (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n + 1) : (familyReadout W P N1 k (n + 1) lam).zeta j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).zeta j t := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  exact c3_fam_zeta W P N1 k n lam ht ⟨i, by omega⟩

/-- `c3_fam_phi` for a layer number `j` with `1 ≤ j ≤ n + 1`. -/
private theorem c3_fam_phi' (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n + 1) : (familyReadout W P N1 k (n + 1) lam).phi j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).phi j t := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  exact c3_fam_phi W P N1 k n lam ht ⟨i, by omega⟩

/-- On the window of stage `n`, the tilt of every layer `j ≤ n + 1`, the base included, is the same
in the family readout and in the readout of the family trajectory. -/
private theorem c3_fam_tilt (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ)
    {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hjn : j ≤ n + 1) :
    (familyReadout W P N1 k (n + 1) lam).tilt j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).tilt j t := by
  unfold SkeletonReadout.tilt
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [ite_eq_left hj, ite_eq_left hj, c3_fam_psi W P N1 k n lam ht]
  · rw [ite_eq_right (Nat.pos_iff_ne_zero.1 hj), ite_eq_right (Nat.pos_iff_ne_zero.1 hj),
        c3_fam_phi' W P N1 k n lam ht hj hjn]

/-- On the window of stage `n`, the relative tilt `ϑ_j` of every layer `j ≤ n + 1` is the same in
the family readout and in the readout of the family trajectory. -/
private theorem c3_fam_vartheta (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ}
    (hjn : j ≤ n + 1) :
    (familyReadout W P N1 k (n + 1) lam).vartheta j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).vartheta j t := by
  unfold SkeletonReadout.vartheta
  rw [c3_fam_tilt W P N1 k n lam ht hjn,
      c3_fam_tilt W P N1 k n lam ht (le_trans (Nat.sub_le j 1) hjn)]

/-- On the window of stage `n`, the gradient amplitude `A_j` of every layer `1 ≤ j ≤ n + 1` is the
same in the family readout and in the readout of the family trajectory. -/
private theorem c3_fam_Aamp (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n + 1) : (familyReadout W P N1 k (n + 1) lam).Aamp P N1 j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).Aamp P N1 j t := by
  unfold SkeletonReadout.Aamp SkeletonReadout.Pamp
  rw [c3_fam_zeta' W P N1 k n lam ht hj hjn, c3_fam_Theta' W P N1 k n lam ht hj hjn]

/-- On the window of stage `n`, the amplitude `-Θ_j` of every layer `1 ≤ j ≤ n + 1` is the same in
the family readout and in the readout of the family trajectory. -/
private theorem c3_fam_Pamp (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n + 1) : (familyReadout W P N1 k (n + 1) lam).Pamp j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).Pamp j t := by
  unfold SkeletonReadout.Pamp
  rw [c3_fam_Theta' W P N1 k n lam ht hj hjn]

/-- On the window of stage `n`, `log |ζ_j|` of every layer `1 ≤ j ≤ n + 1` is the same in the family
readout and in the readout of the family trajectory. -/
private theorem c3_fam_rho (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n + 1) : (familyReadout W P N1 k (n + 1) lam).rho j t =
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)).rho j t := by
  unfold SkeletonReadout.rho
  rw [c3_fam_zeta' W P N1 k n lam ht hj hjn]

/-- A time in `[t_in(n + 1), t']` with `t' ≤ t_b(n + 1)` lies in the window of stage `n`. -/
private theorem c3_famActive_of (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ) {t t' : ℝ} (ht' : t' ≤ (familyReadout W P N1 k (n + 1) lam).tB (n + 1))
    (ht : t ∈ Icc ((familyReadout W P N1 k (n + 1) lam).tIn (n + 1)) t') :
    FamActive (protocolData W.CS P N1 k) (n + 1) t := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · have := ht.1
    rw [show (familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
        Readout.tIn (protocolData W.CS P N1 k) (n + 1 - 1)
      from by rw [Nat.add_sub_cancel]; exact Bridge.readout_tIn_succ W P N1 k n] at this
    exact this
  · have := ht.2.trans ht'
    rw [show (familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
        Readout.tB (protocolData W.CS P N1 k) (n + 1 - 1)
      from by rw [Nat.add_sub_cancel]; exact Bridge.readout_tB_succ W P N1 k n] at this
    exact this

/-- At a time in the window of stage `n`, the box `BootBB1` of the newest two layers for the family
readout gives the same box for the readout of the family trajectory. -/
private theorem c3_bootB_B1_transfer (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ)
    (lam : ℝ) (hn : 1 ≤ n) (ε : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t)
    (h : BootBB1 W P ε N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1) t) :
      BootBB1 W P ε N1 k (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)) (n + 1) t := by
  unfold BootBB1 at h ⊢
  rw [c3_fam_phi' W P N1 k n lam ht (j := n + 1 - 1) (by omega) (Nat.sub_le _ _),
    c3_fam_phi' W P N1 k n lam ht (j := n + 1) (by omega) le_rfl,
    c3_fam_vartheta W P N1 k n lam ht (j := n + 1) le_rfl,
    c3_fam_Omega' W P N1 k n lam ht (j := n + 1 - 1) (by omega) (Nat.sub_le _ _),
    c3_fam_zeta' W P N1 k n lam ht (j := n + 1 - 1) (by omega) (Nat.sub_le _ _),
    c3_fam_zeta' W P N1 k n lam ht (j := n + 1) (by omega) le_rfl] at h
  exact h

/-- At a time in the window of stage `n`, the box `BootBB2` of the older layers for the family
readout gives the same box for the readout of the family trajectory. -/
private theorem c3_bootB_B2_transfer (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ)
    (lam : ℝ) (hn : 1 ≤ n) (ε : ℝ) {t : ℝ} (ht : FamActive (protocolData W.CS P N1 k) (n + 1) t)
    (h : BootBB2 W P ε N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1) t) :
      BootBB2 W P ε N1 k (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)) (n + 1) t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj hjm ↦ ?_, fun j hj hjm ↦ ?_, ?_⟩
  · have h := h1 j hj hjm
    rw [c3_fam_Omega' W P N1 k n lam ht hj (by omega),
        c3_fam_Aamp W P N1 k n lam ht hj (by omega)] at h
    exact h
  · have h := h2 j hj hjm
    rw [c3_fam_vartheta W P N1 k n lam ht (by omega),
        c3_fam_zeta' W P N1 k n lam ht hj (by omega)] at h
    exact h
  · rw [c3_fam_Aamp W P N1 k n lam ht (j := n + 1 - 1) (by omega) (Nat.sub_le _ _)] at h3
    exact h3

/-- An admissible bootstrap time `t'` and both bootstrap boxes on `[t_in(n + 1), t']` pass from the
family readout to the readout of the family trajectory, the form in which
`OldStrainDriftAlongStatement` takes them. -/
private theorem c3_bootB_transfer (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (lam : ℝ) (hn : 1 ≤ n) (ε : ℝ) {t' : ℝ}
    (hJ : BootBJ W (familyReadout W P N1 k (n + 1) lam) (n + 1) t')
    (h : BootB W P ε N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1) t') :
    BootBJ W (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
      (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)) (n + 1) t' ∧
          BootB W P ε N1 k (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th lam)) (n + 1) t' := by
  refine ⟨hJ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact c3_bootB_B1_transfer W P N1 k n lam hn ε
        (c3_famActive_of W P N1 k n lam hJ.2.1 ht) (h.1 t ht)
  · exact c3_bootB_B2_transfer W P N1 k n lam hn ε
        (c3_famActive_of W P N1 k n lam hJ.2.1 ht) (h.2 t ht)

/-- Up to the planting time `t_in(n + 1)` the family readout with any kick agrees with the protocol
readout: the vorticities, temperature amplitudes, covectors and polar angles of all layers and the
stirring angle coincide. The hypotheses are that `t_in(n + 1) ≥ 1` and that `t_in(n + 1)` lies in
stage `n`. -/
private theorem c3_anchor_fields (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (lam : ℝ)
    (hidx : Protocol.Readout.stageIndex (protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 1)) = n + 1 - 1)
    (h1 : 1 ≤ (Protocol.readout W P N1 k).tIn (n + 1)) {t : ℝ}
    (ht : t ≤ (Protocol.readout W P N1 k).tIn (n + 1)) (j : ℕ) :
    (familyReadout W P N1 k (n + 1) lam).Omega j t = (Protocol.readout W P N1 k).Omega j t ∧
    (familyReadout W P N1 k (n + 1) lam).Theta j t = (Protocol.readout W P N1 k).Theta j t ∧
    (familyReadout W P N1 k (n + 1) lam).zeta j t = (Protocol.readout W P N1 k).zeta j t ∧
    (familyReadout W P N1 k (n + 1) lam).phi j t = (Protocol.readout W P N1 k).phi j t ∧
    (familyReadout W P N1 k (n + 1) lam).psi t = (Protocol.readout W P N1 k).psi t := by
  obtain ⟨hψ, hL⟩ := HypHTransport.agree_le_tIn W P N1 k (m := n + 1) (by omega) lam hidx h1 ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (layerWith _ (n + 1) lam j t).Omega = (layerWith _ 0 0 j t).Omega; rw [hL j]
  · change (layerWith _ (n + 1) lam j t).Theta = (layerWith _ 0 0 j t).Theta; rw [hL j]
  · change Mat2.cotrans (layerWith _ (n + 1) lam j t).M (pCovNo _ j) =
        Mat2.cotrans (layerWith _ 0 0 j t).M (pCovNo _ j)
    rw [hL j]
  · change Real.arcsin
        ((Mat2.unitVec (Mat2.cotrans (layerWith _ (n + 1) lam j t).M (pCovNo _ j))) 0) =
      Real.arcsin ((Mat2.unitVec (Mat2.cotrans (layerWith _ 0 0 j t).M (pCovNo _ j))) 0)
    rw [hL j]
  · exact hψ

/-- Up to the planting time `t_in(n + 1)` the family readout and the protocol readout also share
`log |ζ_j|`, the amplitudes `-Θ_j` and `A_j`, and the relative tilts `ϑ_j`. -/
private theorem c3_anchor_derived (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (lam : ℝ)
    (hidx : Protocol.Readout.stageIndex (protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 1)) = n + 1 - 1)
    (h1 : 1 ≤ (Protocol.readout W P N1 k).tIn (n + 1)) {t : ℝ}
    (ht : t ≤ (Protocol.readout W P N1 k).tIn (n + 1)) (j : ℕ) :
    (familyReadout W P N1 k (n + 1) lam).rho j t = (Protocol.readout W P N1 k).rho j t ∧
    (familyReadout W P N1 k (n + 1) lam).Pamp j t = (Protocol.readout W P N1 k).Pamp j t ∧
    (familyReadout W P N1 k (n + 1) lam).Aamp P N1 j t = (Protocol.readout W P N1 k).Aamp P N1 j t ∧
    (familyReadout W P N1 k (n + 1) lam).vartheta j t =
      (Protocol.readout W P N1 k).vartheta j t := by
  have h := c3_anchor_fields W P N1 k n lam hidx h1 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SkeletonReadout.rho; rw [(h j).2.2.1]
  · unfold SkeletonReadout.Pamp; rw [(h j).2.1]
  · unfold SkeletonReadout.Aamp SkeletonReadout.Pamp; rw [(h j).2.2.1, (h j).2.1]
  · unfold SkeletonReadout.vartheta SkeletonReadout.tilt
    rw [(h j).2.2.2.1, (h (j - 1)).2.2.2.1, (h j).2.2.2.2]

/-- The protocol readout has the scales and stage times of the protocol frame `frameOf`, by
definition. -/
theorem c3_frame_eqs (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).sigma =
      (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).sigma ∧
    (Protocol.readout W P N1 k).tIn = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tIn ∧
    (Protocol.readout W P N1 k).tA = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tA ∧
    (Protocol.readout W P N1 k).tOne =
      (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tOne ∧
    (Protocol.readout W P N1 k).tB = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tB :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A curve that starts at the planted state of stage `n` at `t_in(n + 1)` has, at that time, the
flow maps, temperature amplitudes and vorticities of the protocol readout for every layer
`j ≤ n + 1`, and its stirring angle, provided the protocol runs stage `n` at its own planting time.
This is the agreement at planting that the recovery leaves assume. -/
theorem c3_agree_tIn (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n) = n)
    (hle : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
    {y : ℝ → StageState (n + 1)}
    (hy : y ((Protocol.readout W P N1 k).tIn (n + 1)) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).x0) :
    (∀ j : ℕ, j ≤ n + 1 →
      (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P y).M j
          ((Protocol.readout W P N1 k).tIn (n + 1)) =
        (Protocol.readout W P N1 k).M j ((Protocol.readout W P N1 k).tIn (n + 1)) ∧
      (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P y).Theta j
          ((Protocol.readout W P N1 k).tIn (n + 1)) =
        (Protocol.readout W P N1 k).Theta j ((Protocol.readout W P N1 k).tIn (n + 1)) ∧
      (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P y).Omega j
          ((Protocol.readout W P N1 k).tIn (n + 1)) =
        (Protocol.readout W P N1 k).Omega j ((Protocol.readout W P N1 k).tIn (n + 1))) ∧
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P y).psi
        ((Protocol.readout W P N1 k).tIn (n + 1)) =
      (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 1)) := by
  have htIn := Bridge.readout_tIn_succ W P N1 k n
  have hx0 := InitGeneric.traj_tIn_eq_x0 (Protocol.protocolData W.CS P N1 k) n
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      refine ⟨?_, ?_, ?_⟩ <;>
      · show _ = _
        unfold Protocol.readoutOfCurve Protocol.layerOfState Protocol.readout Protocol.readoutWith
          Protocol.layerWith
        simp
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i < n + 1 := by omega
      have hM := Bridge.readout_M_eq W P N1 k hidx ⟨i, hi⟩
      have hΘ := Bridge.readout_Theta_eq W P N1 k hidx ⟨i, hi⟩
      have hΩ := Bridge.readout_Omega_eq W P N1 k hidx ⟨i, hi⟩
      rw [hx0] at hM hΘ hΩ
      rw [htIn] at hy ⊢
      simp only at hM hΘ hΩ
      rw [hM, hΘ, hΩ]
      refine ⟨?_, ?_, ?_⟩
      · change (Protocol.layerOfState (y _) (i + 1)).M = _
        rw [hy, Protocol.layerOfState_eq _ ⟨i, hi⟩]; rfl
      · change (Protocol.layerOfState (y _) (i + 1)).Theta = _
        rw [hy, Protocol.layerOfState_eq _ ⟨i, hi⟩]; rfl
      · change (Protocol.layerOfState (y _) (i + 1)).Omega = _
        rw [hy, Protocol.layerOfState_eq _ ⟨i, hi⟩]; rfl
  · rw [htIn] at hy ⊢
    rw [Bridge.readout_psi_eq W P N1 k hle hidx, hx0]
    change (y _).psi = _
    rw [hy]

/-- Hypothesis (H) for a family readout at stage `n + 1` puts the planting time `t_in(n + 1)` of the
protocol at or after `1`, since `t_in(1) = 1` and the planting times increase. -/
private theorem c3_one_le_tIn (W : LemmaSWindows) (L : StageLetters) (P : DesignParams)
    (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (h : hypH W L P eps epsS N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1)) :
    1 ≤ (Protocol.readout W P N1 k).tIn (n + 1) := by
  have H := h.1
  have tIn_lt : ∀ j, 1 ≤ j → j < n + 1 → (Protocol.readout W P N1 k).tIn j <
      (Protocol.readout W P N1 k).tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨a, b, c, d⟩ := H.times j hj hjm
    have d' : (Protocol.readout W P N1 k).tB j = (Protocol.readout W P N1 k).tIn (j + 1) := d
    rw [← d']; exact a.trans (b.trans c)
  have tIn_le : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → (Protocol.readout W P N1 k).tIn 1 ≤
      (Protocol.readout W P N1 k).tIn m := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ m ih =>
        rcases Nat.lt_or_ge 1 (m + 1) with hlt | hge
        · exact (ih (by omega) (by omega)).trans (tIn_lt m (by omega) (by omega)).le
        · rw [show m + 1 = 1 by omega]
  have h11 : (Protocol.readout W P N1 k).tIn 1 = 1 := H.tIn_one
  rw [← h11]
  exact tIn_le (n + 1) (by omega) le_rfl

/-- Under (H) for a family readout at stage `n + 1` the planting times are nondecreasing:
`t_in(i) ≤ t_in(l)` for `1 ≤ i ≤ l ≤ n + 1`. -/
private theorem c3_tIn_le (W : LemmaSWindows) (L : StageLetters) (P : DesignParams)
    (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (h : hypH W L P eps epsS N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1)) :
    ∀ i l : ℕ, 1 ≤ i → i ≤ l → l ≤ n + 1 → (Protocol.readout W P N1 k).tIn i ≤
      (Protocol.readout W P N1 k).tIn l := by
  have H := h.1
  have tIn_lt : ∀ j, 1 ≤ j → j < n + 1 → (Protocol.readout W P N1 k).tIn j <
      (Protocol.readout W P N1 k).tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨a, b, c, d⟩ := H.times j hj hjm
    have d' : (Protocol.readout W P N1 k).tB j = (Protocol.readout W P N1 k).tIn (j + 1) := d
    rw [← d']; exact a.trans (b.trans c)
  intro i l hi hil hl
  induction l with
  | zero => omega
  | succ l ih =>
      rcases Nat.lt_or_ge i (l + 1) with hlt' | hge
      · exact (ih (by omega) (by omega)).trans (tIn_lt l (by omega) (by omega)).le
      · rw [le_antisymm hil hge]

/-- Under (H) for a family readout at stage `n + 1`, if `t_in(n + 1) < t_b(n + 1)` then the protocol
runs stage `n` at the time `t_in(n + 1)`. -/
private theorem c3_stageIndex_tIn (W : LemmaSWindows) (L : StageLetters) (P : DesignParams)
    (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (h : hypH W L P eps epsS N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1))
    (hlt : (Protocol.readout W P N1 k).tIn (n + 1) < (Protocol.readout W P N1 k).tB (n + 1)) :
    Protocol.Readout.stageIndex (protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 1)) = n := by
  refine Protocol.stageIndex_eq_of_chain (protocolData W.CS P N1 k) (fun i hi ↦ ?_) ?_
  · rw [← Bridge.readout_tIn_succ]
    exact c3_tIn_le W L P eps epsS N1 k n lam h (i + 1) (n + 1) (by omega) (by omega) le_rfl
  · rw [← Bridge.readout_tIn_succ, ← Bridge.readout_tB_eq_tIn_succ]
    exact hlt

/-- Under (H) for a family readout at stage `n + 1`, every landing time `t_b(j)` with `1 ≤ j ≤ n`
equals the next planting time `t_in(j + 1)` and comes no later than `t_in(n + 1)`. -/
private theorem c3_tB_le_tIn (W : LemmaSWindows) (L : StageLetters) (P : DesignParams)
    (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (h : hypH W L P eps epsS N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1))
    (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (Protocol.readout W P N1 k).tB j = (Protocol.readout W P N1 k).tIn (j + 1) ∧
      (Protocol.readout W P N1 k).tB j ≤ (Protocol.readout W P N1 k).tIn (n + 1) := by
  have d : (Protocol.readout W P N1 k).tB j = (Protocol.readout W P N1 k).tIn (j + 1) :=
    (h.1.times j hj (by omega)).2.2.2
  exact ⟨d, d ▸ c3_tIn_le W L P eps epsS N1 k n lam h (j + 1) (n + 1) (by omega) (by omega) le_rfl⟩

/-- Hypothesis (H) at stage `n + 1` and the schedule facts give the facts `SchedS1` (separation of
the scales), `SchedS3` (smallness of the tilts), `SchedS4` (tail sums of the tilts) and
`sched_S14` (the rate scales `σ_i s_{i+1}` and their sums) at that stage. -/
theorem c3s_facts {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) :
    SchedS1 εs S.sigma (n + 1) ∧
      SchedS3 W P εs N1 k (tiltAlong P N1 k S.sigma) (tiltAmpAlong P N1 k S.sigma) (n + 1) ∧
      SchedS4 εs (tiltAlong P N1 k S.sigma) (n + 1) ∧
      sched_S14 P εs N1 k S.sigma (tiltAlong P N1 k S.sigma) (rateAlong P N1 k S.sigma)
        (steerRateAlong P N1 k) (n + 1) := by
  have h := hsched (n + 1) (HoldMassLetters.clockLaw_of_hypH hH)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Under (H) at stage `n + 1` the scales `σ_q` with `q ≤ n` are positive. -/
theorem c3s_sigma_pos {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (q : ℕ) (hq : q ≤ n) : 0 < S.sigma q :=
  hH.1.sigma_pos q (by omega)

/-- Under (H) at stage `n + 1` the scales are separated: `σ_{q-1} ≤ εs σ_q` for `1 ≤ q ≤ n`. -/
theorem c3s_sigma_sep {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (q : ℕ) (h1 : 1 ≤ q) (hq : q ≤ n) :
    S.sigma (q - 1) ≤ εs * S.sigma q :=
  SchedS1.ratio (c3s_facts hH hsched).1 h1 (by omega)

/-- In the smallness range, `εs ≤ ε ≤ 1/4`, so `εs ≤ 1/4`. -/
theorem c3s_epss_le {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hsmall : SmallEnough W L P ε εs) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) :
      εs ≤ 1 / 4 := by
  have h1 := hsmall.epss_le_eps
  have h2 : ε ≤ 1 / 4 := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  linarith

/-- The planting tilt of the first stage is `s*`. -/
theorem c3s_sTilt_one {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} (S : SkeletonReadout) :
    S.sTilt P N1 k 1 = P.sStar := by rfl

/-- The inverse scales sum like a geometric series: `Σ_{p ≤ i ≤ m} 1/σ_i ≤ 1/((1 - εs) σ_p)` for
`p ≤ m ≤ n`, by the separation `σ_{i-1} ≤ εs σ_i`. -/
private theorem c3s_inv_sigma_sum {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (p m : ℕ) (hpm : p ≤ m) (hm : m ≤ n) :
    ∑ i ∈ Finset.Ico p (m + 1), 1 / S.sigma i ≤ 1 / ((1 - εs) * S.sigma p) := by
  have hε1 : εs < 1 := by linarith [hsmall.epss_le_half]
  have hε0 : 0 ≤ εs := hεs.le
  have key : ∀ t : ℕ, p + t ≤ n →
      (1 - εs) * ∑ i ∈ Finset.Ico p (p + t + 1), 1 / S.sigma i + εs * (1 / S.sigma (p + t)) ≤
        1 / S.sigma p := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [add_zero]
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      linarith
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have hσ : 0 < S.sigma (p + t) := c3s_sigma_pos hH _ (by omega)
      have hσ' : 0 < S.sigma (p + t + 1) := c3s_sigma_pos hH _ (by omega)
      have hsep : S.sigma (p + t) ≤ εs * S.sigma (p + t + 1) := by
        have := c3s_sigma_sep hH hsched (p + t + 1) (by omega) (by omega)
        simpa using this
      rw [show p + (t + 1) = p + t + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hstep : 1 / S.sigma (p + t + 1) ≤ εs * (1 / S.sigma (p + t)) := by
        rw [mul_one_div, div_le_div_iff₀ hσ' hσ, one_mul]
        exact hsep
      nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, m = p + t := ⟨m - p, by omega⟩
  have h := key t hm
  have hσn : 0 < S.sigma (p + t) := c3s_sigma_pos hH _ (by omega)
  have hcn : 0 ≤ εs * (1 / S.sigma (p + t)) := mul_nonneg hε0 (by positivity)
  rw [mul_comm (1 - εs), ← div_div, le_div_iff₀ (by linarith)]
  linarith

/-- Stage `j` lasts at most `CS / σ_{j-2}` by (H), so `t_in(a + t) - t_in(a)` is at most `CS` times
the sum of `1/σ_i` over `a - 2 ≤ i < a - 2 + t`. It supplies the earlier stages in `c3s_elapsed`. -/
theorem c3s_tIn_sub_le {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (a : ℕ) (ha : 2 ≤ a) :
    ∀ t : ℕ, a + t ≤ n + 1 → S.tIn (a + t) - S.tIn a ≤ W.CS * ∑ i ∈ Finset.Ico (a - 2) (a - 2 + t),
      1 / S.sigma i := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hlen := hH.1.stage_len (a + t) (by omega) (by omega)
    have htimes := (hH.1.times (a + t) (by omega) (by omega)).2.2.2
    have hCS : (LemmaS.HypConsts.ofLetters W L P εs).lenStage = W.CS := rfl
    rw [hCS] at hlen
    have e1 : a + (t + 1) = a + t + 1 := by omega
    have e2 : a - 2 + (t + 1) = a - 2 + t + 1 := by omega
    have e3 : a + t - 2 = a - 2 + t := by omega
    rw [e3] at hlen
    rw [e1, e2, Finset.sum_Ico_succ_top (by omega), mul_add, ← htimes]
    have : W.CS * (1 / S.sigma (a - 2 + t)) = W.CS / S.sigma (a - 2 + t) := by ring
    linarith

/-- If the current stage has run for at most `2 CS / σ_{n-1}`, then at the end time `c` the time
since any earlier planting `t_in(a)`, `2 ≤ a ≤ n + 1`, is at most `CT / σ_{a-2}`. The earlier stages
add at most `CS / ((1 - εs) σ_{a-2})` by `c3s_inv_sigma_sum` and the current one at most
`2 CS εs / σ_{a-2}`. -/
theorem c3s_elapsed {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hW : W.Valid) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    {c : ℝ} (hlen : c - S.tIn (n + 1) ≤ 2 * (W.CS / S.sigma (n + 1 - 2)))
    (a : ℕ) (ha : 2 ≤ a) (han : a ≤ n + 1) :
    c - S.tIn a ≤ W.CT / S.sigma (a - 2) := by
  have h1 : 1 ≤ n := by omega
  have hCS : 0 ≤ W.CS := by linarith [hW.CS_gt]
  have hε0 : 0 ≤ εs := hεs.le
  have hε4 := c3s_epss_le hsmall hεle
  have e0 : n + 1 - 2 = n - 1 := by omega
  rw [e0] at hlen
  have hσa : 0 < S.sigma (a - 2) := c3s_sigma_pos hH _ (by omega)
  have hσj : 0 < S.sigma (n - 1) := c3s_sigma_pos hH _ (by omega)
  rcases Nat.lt_or_ge (a - 2) (n - 1) with hlt | hge
  · obtain ⟨t, ht⟩ : ∃ t, n + 1 = a + t := ⟨n + 1 - a, by omega⟩
    have htel := c3s_tIn_sub_le hH a ha t (by omega)
    rw [← ht] at htel
    have e : a - 2 + t = n - 1 := by omega
    rw [e] at htel
    have hsum := c3s_inv_sigma_sum hH hsched hεs hsmall (a - 2) (n - 2) (by omega) (by omega)
    have e2 : n - 2 + 1 = n - 1 := by omega
    rw [e2] at hsum
    have hlast : 1 / S.sigma (n - 1) ≤ εs * (1 / S.sigma (a - 2)) := by
      have hsep := c3s_sigma_sep hH hsched (n - 1) (by omega) (by omega)
      have hmono : S.sigma (a - 2) ≤ S.sigma (n - 1 - 1) := by
        have key : ∀ u : ℕ, a - 2 + u ≤ n - 2 → S.sigma (a - 2) ≤ S.sigma (a - 2 + u) := by
          intro u
          induction u with
          | zero => intro _; simp
          | succ u ih =>
            intro hu
            have h1' := ih (by omega)
            have hs := c3s_sigma_sep hH hsched (a - 2 + u + 1) (by omega) (by omega)
            have hp : 0 < S.sigma (a - 2 + u + 1) := c3s_sigma_pos hH _ (by omega)
            rw [show a - 2 + u + 1 - 1 = a - 2 + u by omega] at hs
            rw [show a - 2 + (u + 1) = a - 2 + u + 1 by omega]
            nlinarith
        have := key (n - 2 - (a - 2)) (by omega)
        rwa [show a - 2 + (n - 2 - (a - 2)) = n - 1 - 1 by omega] at this
      rw [mul_one_div, div_le_div_iff₀ hσj hσa, one_mul]
      exact hmono.trans hsep
    have hcoef : 1 / (1 - εs) + 2 * εs ≤ 2 := by cega
    have hx : 0 ≤ W.CS / S.sigma (a - 2) := div_nonneg hCS hσa.le
    calc c - S.tIn a = (c - S.tIn (n + 1)) + (S.tIn (n + 1) - S.tIn a) := by ring
      _ ≤ 2 * (W.CS * (1 / S.sigma (n - 1))) + W.CS * ∑ i ∈ Finset.Ico (a - 2) (n - 1),
          1 / S.sigma i := by
          grind
      _ ≤ 2 * (W.CS * (εs * (1 / S.sigma (a - 2)))) +
          W.CS * (1 / ((1 - εs) * S.sigma (a - 2))) := by
          have := mul_le_mul_of_nonneg_left hsum hCS
          have := mul_le_mul_of_nonneg_left hlast hCS
          linarith
      _ = (W.CS / S.sigma (a - 2)) * (1 / (1 - εs) + 2 * εs) := by grind
      _ ≤ (W.CS / S.sigma (a - 2)) * 2 := mul_le_mul_of_nonneg_left hcoef hx
      _ = W.CT / S.sigma (a - 2) := by change _ = 2 * W.CS / S.sigma (a - 2); ring
  · have haj : a = n + 1 := by omega
    subst haj
    have e : n + 1 - 2 = n - 1 := by omega
    rw [e]
    calc c - S.tIn (n + 1) ≤ 2 * (W.CS / S.sigma (n - 1)) := hlen
      _ = W.CT / S.sigma (n - 1) := by change _ = 2 * W.CS / S.sigma (n - 1); ring

/-- Part (d) of Lemma 4.13 on the family readout of stage `n + 1` with kick `λ`, given
`OldStrainDriftAlongStatement`. The family trajectory solves the stage field and starts at the
planted state, (H) passes to the protocol readout and the boxes to the readout of the trajectory,
the recovery gives the drift bounds there, and they move back to the family readout. The elapsed
time bound `c3s_elapsed` turns the rate bounds into the increments of the vorticity, of `log |ζ_j|`
and of the log amplitude. -/
theorem c3_closed_main (hrec : OldStrainDriftAlongStatement)
    (W : LemmaSWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ)
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hPW : P.Compatible W)
    (hε : 0 < ε) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs)
    (hk : KAdmissible P k) (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (n : ℕ)
    (hnd : NoDefaultRuns (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) n))
    (lam : ℝ) (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1))) (t' : ℝ) :
    OldStrainDrift W L P ε εs N1 k (familyReadout W P N1 k (n + 1) lam) (n + 1) t' := by
  intro h2' hJ hHF hBF
  set pd := protocolData W.CS P N1 k
  set S : SkeletonReadout := Protocol.readout W P N1 k
  set F : SkeletonReadout := familyReadout W P N1 k (n + 1) lam
  set Sn := Readout.stageSetup pd n
  set x : ℝ → StageState (n + 1) := Sn.family pd.pr pd.th lam
  have hHH := hHF.1
  have h2 : 2 ≤ n + 1 := hHH.two_le
  have hn : 1 ≤ n := by omega
  have hσpos : ∀ j : ℕ, j < n + 1 → 0 < S.sigma j := fun j hj ↦ by
    have h := hHH.sigma_pos j hj; exact h
  have hclk : SchedClockLaw W P N1 S.sigma n := by
    have h := HoldMassLetters.clockLaw_of_hypH hHF; exact h
  obtain ⟨-, -, hS3, -, hS5, -⟩ := hsched (n + 1) hclk
  have hs : 0 < S.sTilt P N1 k (n + 1) ∧ S.sTilt P N1 k (n + 1) ≤ εs := by
    have h := hS3.1 (n + 1) h2 le_rfl; exact ⟨h.1, h.2.1⟩
  have hsin : 0 < sinTilt P N1 k S (n + 1) := by
    unfold sinTilt
    exact Real.sin_pos_of_pos_of_lt_pi hs.1
        (by linarith [Real.pi_gt_three, hs.2, hsmall.epss_le_half])
  have hGam : S.Gam P N1 k (n + 1) = S.sigma n * sinTilt P N1 k S (n + 1) := by rfl
  have hGam0 : 0 < S.Gam P N1 k (n + 1) := by
    rw [hGam]; exact mul_pos (hσpos n (Nat.lt_succ_self n)) hsin
  have hL5 := hS5.1 (n + 1) (by omega) le_rfl
  have hLam : 0 < SkeletonReadout.Lam P N1 k (n + 1) := by
    unfold SkeletonReadout.Lam steerRate; rw [ite_eq_right (by omega)]; exact hL5.1
  have hN1 : N P N1 1 ≠ 0 := by
    intro h0
    have h := (hS5.1 1 le_rfl (by omega)).1
    unfold logGain at h
    rw [h0, Real.log_zero, mul_zero] at h
    exact lt_irrefl _ h
  have hN := SteerClosedFacts.N_ne_zero_of_one hN1
  have hinpGam : Sn.inp.Gam = S.Gam P N1 k (n + 1) :=
    (Skeleton.ReadoutDict.readout_Gam_succ W P N1 k n).symm
  have hinpLam : Sn.inp.Lam = SkeletonReadout.Lam P N1 k (n + 1) :=
    (Skeleton.ReadoutDict.readout_Lam_succ W P N1 k n).symm
  have hinpMax : Sn.inp.lamMax = S.lamMax P N1 k (n + 1) :=
    (Skeleton.ReadoutDict.readout_lamMax_succ W P N1 k n).symm
  have hinpBl : Sn.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k n
  have hinpSt : Sn.inp.steerLen = 1 + 1 / Sn.inp.Lam :=
    Skeleton.ReadoutDict.inputs_steerLen W P N1 k n
  have hΓ : 0 < Sn.inp.Gam := by rw [hinpGam]; exact hGam0
  have hΛ : 0 < Sn.inp.Lam := by rw [hinpLam]; exact hLam
  have hbl : 0 ≤ Sn.inp.blendLen / Sn.inp.Gam := by rw [hinpBl]; exact div_nonneg zero_le_one hΓ.le
  have hst0 : 0 ≤ Sn.inp.steerLen := by rw [hinpSt]; positivity
  have hinpHor : Sn.inp.horizon = W.CS / S.sigma (n - 1) := by
    change (Readout.inputs pd n).horizon = _
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change (if n + 1 ≤ 1 then _ else _) = _
    rw [ite_eq_right (by omega)]
  have hhor0 : 0 ≤ Sn.inp.horizon := by
    rw [hinpHor]; exact div_nonneg (by linarith [hW.CS_gt]) (hσpos (n - 1) (by omega)).le
  have htIn : S.tIn (n + 1) = Sn.tin := by rw [Bridge.readout_tIn_succ]; rfl
  have htB : S.tB (n + 1) = Sn.tb pd.pr pd.th := by rw [Bridge.readout_tB_succ]; rfl
  have hlt : S.tIn (n + 1) < S.tB (n + 1) := by
    rw [htIn, htB]; exact Protocol.tin_lt_tb_of_pos pd.pr pd.th Sn hΓ
        (by rw [hinpBl]; exact one_pos) hst0 hhor0
  have hidx := c3_stageIndex_tIn W L P ε εs N1 k n lam hHF hlt
  have h1 := c3_one_le_tIn W L P ε εs N1 k n lam hHF
  have hlam' : lam ∈ Icc 0 Sn.inp.lamMax := by rw [hinpMax]; exact hlam
  have hreg := ReadoutAlong.regularInputs_protocolData W hP N1 k n hN hΓ.le hΛ.le hbl
  have hsol : ODE.SolvesOn (Sn.fieldAt pd.pr pd.th lam) (Sn.U pd.th) Sn.tin (Sn.tb pd.pr pd.th) x :=
    ODE.flow_solvesOn (RunGlue.uniqueSolutions_fieldAt hreg lam _ _) (hnd.2.2.2 lam hlam')
  have ht' : t' ≤ S.tB (n + 1) := hJ.2.1
  have hsol' : ODE.SolvesOn (Sn.fieldAt pd.pr pd.th lam) (Sn.U pd.th) (S.tIn (n + 1)) t' x := by
    rw [htIn]; exact hsol.mono le_rfl (by rw [← htB]; exact ht')
  have hx0 : x (S.tIn (n + 1)) = Sn.x0 := by
    rw [htIn]
    exact Protocol.StageSetup.StageLeaves.family_self (pr := pd.pr) (th := pd.th) (S := Sn) lam
  have hidx' : Protocol.Readout.stageIndex pd (S.tIn (n + 1)) = n + 1 - 1 := by
    rw [Nat.add_sub_cancel]; exact hidx
  have hHS : hypH W L P ε εs N1 k S (n + 1) :=
    Skeleton.StageAux.HypHTransport.hypH_readout_of_familyReadout W L P ε εs N1 k (by omega)
      lam hidx' h1 hHF
  have hidx0 : Protocol.Readout.stageIndex pd (Readout.tIn pd n) = n := by cas
  have hle0 : pd.H0.tin ≤ Readout.tIn pd n := by
    rw [Bridge.protocolData_tin, ← Bridge.readout_tIn_succ]; exact h1
  have hagree := c3_agree_tIn W P N1 k n hidx0 hle0 hx0
  have hBootR := c3_bootB_transfer W P N1 k n lam hn ε hJ hBF
  have hfr := c3_frame_eqs W P N1 k
  have hR := hrec W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hk hsched n lam hlam x t' hn
    hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2 hx0 hagree.1 hagree.2 hsol' hHS
      hBootR.1 hBootR.2
  intro t ht
  have htS : t ∈ Icc (S.tIn (n + 1)) t' := ht
  have hfa : FamActive pd (n + 1) t := c3_famActive_of W P N1 k n lam hJ.2.1 ht
  obtain ⟨hΩc, hρc, hAc, hϑc, hζc, hζn, hεA, hκ1, hκ2⟩ := hR t htS
  have hA0 := fun j ↦ c3_anchor_fields W P N1 k n lam hidx' h1 (le_refl _) j
  have hD0 := fun j ↦ c3_anchor_derived W P N1 k n lam hidx' h1 (le_refl _) j
  have hDB := fun (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) ↦
    c3_anchor_derived W P N1 k n lam hidx' h1 (c3_tB_le_tIn W L P ε εs N1 k n lam hHF j hj hjn).2 j
  have hABs := fun (j : ℕ) (hj : 1 ≤ j) (hjn : j + 1 ≤ n) ↦
    c3_anchor_fields W P N1 k n lam hidx' h1
      (c3_tB_le_tIn W L P ε εs N1 k n lam hHF (j + 1) (by omega) hjn).2 j
  have hlenS : t' - S.tIn (n + 1) ≤ 2 * (W.CS / S.sigma (n + 1 - 2)) := by
    have h := hJ.2.2
    have hpos : 0 ≤ W.CS / S.sigma (n + 1 - 2) :=
      div_nonneg (by linarith [hW.CS_gt]) (hσpos (n + 1 - 2) (by omega)).le
    have h' : t' - S.tIn (n + 1) ≤ W.CS / S.sigma (n + 1 - 2) := h
    linarith
  have hel : ∀ a : ℕ, 2 ≤ a → a ≤ n + 1 → t - S.tIn a ≤ W.CT / S.sigma (a - 2) := fun a ha han ↦
    le_trans (by linarith [ht.2]) (c3s_elapsed hHS hsched hW hεs hsmall hεle hlenS a ha han)
  have hCT0 : 0 ≤ W.CT := by change 0 ≤ 2 * W.CS; linarith [hW.CS_gt]
  refine ⟨fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦
      ?_, fun j hj hjn ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hjn' : j + 1 ≤ n := by omega
    obtain ⟨q1, q2, q3, q4⟩ := hΩc j hj hjn'
    have eΩ : F.Omega j t = (readoutOfCurve (frameOf P pd) Sn.P x).Omega j t :=
      c3_fam_Omega' W P N1 k n lam hfa hj (by omega)
    have eΩ0 : F.Omega j (F.tIn (n + 1)) = S.Omega j (S.tIn (n + 1)) := (hA0 j).1
    have eΩB : F.Omega j (F.tB (j + 1)) = S.Omega j (S.tB (j + 1)) := (hABs j hj hjn').1
    have eσ : F.sigma j = S.sigma j := rfl
    have es : F.sTilt P N1 k (j + 1) = S.sTilt P N1 k (j + 1) := rfl
    have etB : F.tB (j + 1) = S.tB (j + 1) := rfl
    rw [eΩ, eΩ0, eΩB, eσ, es, etB]
    have htBeq := (c3_tB_le_tIn W L P ε εs N1 k n lam hHF (j + 1) (by omega) hjn').1
    have hspan : t - S.tB (j + 1) ≤ W.CT / S.sigma j := by
      have := hel (j + 2) (by omega) (by omega)
      rw [show j + 2 - 2 = j by omega] at this
      rw [htBeq]; exact this
    have hσj : 0 < S.sigma j := hσpos j (by omega)
    have hsj := hS3.1 (j + 1) (by omega) (by omega)
    have hkR : 0 ≤ L.kOmRate := by have h1 := hDom.kOmRate_dom; have h2 := hW.Cvth_gt; linarith
    have hdom := hDom.kOmegaIncr_dom2
    have hincr : L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1)) ≤
        L.kOmegaIncr * S.sTilt P N1 k (j + 1) * S.sigma j := by
      have h1 : S.sigma j * (t - S.tB (j + 1)) ≤ W.CT := by
        have := (le_div_iff₀ hσj).1 hspan; linarith [mul_comm (S.sigma j) (t - S.tB (j + 1))]
      have hc0 : 0 ≤ L.kOmRate * S.sigma j * S.sTilt P N1 k (j + 1) :=
        mul_nonneg (mul_nonneg hkR hσj.le) hsj.1.le
      calc L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1))
          = (L.kOmRate * S.sigma j * S.sTilt P N1 k (j + 1)) *
            (S.sigma j * (t - S.tB (j + 1))) := by ring
        _ ≤ (L.kOmRate * S.sigma j * S.sTilt P N1 k (j + 1)) * W.CT :=
          mul_le_mul_of_nonneg_left h1 hc0
        _ = (L.kOmRate * W.CT) * S.sTilt P N1 k (j + 1) * S.sigma j := by ring
        _ ≤ L.kOmegaIncr * S.sTilt P N1 k (j + 1) * S.sigma j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hsj.1.le) hσj.le
    have hmono : S.Omega j (S.tB (j + 1)) ≤ S.Omega j (S.tIn (n + 1)) := by
      have hle := (c3_tB_le_tIn W L P ε εs N1 k n lam hHF (j + 1) (by omega) hjn').2
      exact hHS.1.Omega_monotone j hj (by omega) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    refine ⟨q1, q2, ?_, q2.trans hincr, q3, ?_⟩
    · linarith [q2.trans hincr]
    · calc (readoutOfCurve (frameOf P pd) Sn.P x).Omega j t
          ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma j + L.kOmRate * S.sigma j ^ 2 *
            S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1)) := q4
        _ ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma j + L.kOmegaIncr * S.sTilt P N1 k (j + 1) *
            S.sigma j := by linarith
        _ = (1 + W.vbar + L.kOmegaLand * εs + L.kOmegaIncr * S.sTilt P N1 k (j + 1)) *
            S.sigma j := by ring
  · obtain ⟨r1, r6, r2, r3, r4, r5⟩ := hρc j hj hjn
    have eρ : F.rho j t = (readoutOfCurve (frameOf P pd) Sn.P x).rho j t :=
      c3_fam_rho W P N1 k n lam hfa hj (by omega)
    have eP : F.Pamp j t = (readoutOfCurve (frameOf P pd) Sn.P x).Pamp j t :=
      c3_fam_Pamp W P N1 k n lam hfa hj (by omega)
    have eA : F.Aamp P N1 j t = (readoutOfCurve (frameOf P pd) Sn.P x).Aamp P N1 j t :=
      c3_fam_Aamp W P N1 k n lam hfa hj (by omega)
    have eρ0 : F.rho j (F.tIn (n + 1)) = S.rho j (S.tIn (n + 1)) := (hD0 j).1
    have eρB : F.rho j (F.tB j) = S.rho j (S.tB j) := (hDB j hj hjn).1
    have ePB : F.Pamp j (F.tB j) = S.Pamp j (S.tB j) := (hDB j hj hjn).2.1
    have eAB : F.Aamp P N1 j (F.tB j) = S.Aamp P N1 j (S.tB j) := (hDB j hj hjn).2.2.1
    have eσ : ∀ q, F.sigma q = S.sigma q := fun q ↦ rfl
    have es : F.sTilt P N1 k j = S.sTilt P N1 k j := rfl
    have etB : F.tB j = S.tB j := rfl
    have etI : F.tIn (n + 1) = S.tIn (n + 1) := rfl
    rw [eρ, eP, eA, eρ0, eρB, ePB, eAB, eσ, eσ, es, etB, etI]
    exact ⟨r1, r6, r2, r3, r4, r5⟩
  · have hjn' : j ≤ n := by omega
    obtain ⟨-, -, r2, -, r4, -⟩ := hρc j hj hjn'
    obtain ⟨a1, a2⟩ := hAc j hj (by omega)
    have eρ : F.rho j t = (readoutOfCurve (frameOf P pd) Sn.P x).rho j t :=
      c3_fam_rho W P N1 k n lam hfa hj (by omega)
    have eP : F.Pamp j t = (readoutOfCurve (frameOf P pd) Sn.P x).Pamp j t :=
      c3_fam_Pamp W P N1 k n lam hfa hj (by omega)
    have eA : F.Aamp P N1 j t = (readoutOfCurve (frameOf P pd) Sn.P x).Aamp P N1 j t :=
      c3_fam_Aamp W P N1 k n lam hfa hj (by omega)
    have eρB : F.rho j (F.tB j) = S.rho j (S.tB j) := (hDB j hj hjn').1
    have ePB : F.Pamp j (F.tB j) = S.Pamp j (S.tB j) := (hDB j hj hjn').2.1
    have eσ : F.sigma j = S.sigma j := rfl
    have es : F.sTilt P N1 k j = S.sTilt P N1 k j := rfl
    rw [eρ, eP, eA, eρB, ePB, eσ, es]
    have htBeq := (c3_tB_le_tIn W L P ε εs N1 k n lam hHF j hj hjn').1
    have hspan : t - S.tB j ≤ W.CT / S.sigma (j - 1) := by
      have := hel (j + 1) (by omega) (by omega)
      rw [show j + 1 - 2 = j - 1 by omega] at this
      rw [htBeq]; exact this
    have hσ1 : 0 < S.sigma (j - 1) := hσpos (j - 1) (by omega)
    have hσj : 0 < S.sigma j := hσpos j (by omega)
    have hsj : 0 < S.sTilt P N1 k j := by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · have : j = 1 := by omega
        subst this
        have e1 : S.sTilt P N1 k 1 = P.sStar := c3s_sTilt_one S
        rw [e1]; exact hP.sStar_pos
      · exact (hS3.1 j hj2 (by omega)).1
    have h1 : S.sigma (j - 1) * (t - S.tB j) ≤ W.CT := by
      have := (le_div_iff₀ hσ1).1 hspan; linarith [mul_comm (S.sigma (j - 1)) (t - S.tB j)]
    have hkρ : 0 ≤ L.kRhoRate := by
      have h := hDom.kRhoRate_dom
      have hCW : 0 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
      have hCv : 0 ≤ W.Cvth := by linarith [hW.Cvth_gt]
      have : 0 ≤ 10 * W.CW * W.Cvth := by positivity
      linarith
    have hkP : 0 ≤ L.kLogPRate := by
      have h := hDom.kLogPRate_dom
      have hG : 0 ≤ L.kCalG := hL.kCalG_pos.le
      have hM : 0 ≤ max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)) :=
        le_trans (by linarith [hW.CW_gt, hW.vbar_gt]) (le_max_left _ _)
      have : 0 ≤ 2 * L.kCalG * max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)) := by positivity
      linarith
    refine ⟨?_, ?_, a1, a2⟩
    · calc (readoutOfCurve (frameOf P pd) Sn.P x).rho j t - S.rho j (S.tB j)
          ≤ L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) * (t - S.tB j) := r2
        _ = (L.kRhoRate * S.sTilt P N1 k j) * (S.sigma (j - 1) * (t - S.tB j)) := by ring
        _ ≤ (L.kRhoRate * S.sTilt P N1 k j) * W.CT :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hkρ hsj.le)
        _ = (L.kRhoRate * W.CT) * S.sTilt P N1 k j := by ring
        _ ≤ L.kRhoIncr * S.sTilt P N1 k j := mul_le_mul_of_nonneg_right hDom.kRhoIncr_dom hsj.le
    · have hsep : S.sigma (j - 1) ≤ εs * S.sigma j := c3s_sigma_sep hHS hsched j hj hjn'
      calc |Real.log ((readoutOfCurve (frameOf P pd) Sn.P x).Pamp j t / S.Pamp j (S.tB j))|
          ≤ L.kLogPRate * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j / S.sigma j) * (t - S.tB j) := r4
        _ = (L.kLogPRate * S.sTilt P N1 k j * (S.sigma (j - 1) / S.sigma j)) *
            (S.sigma (j - 1) * (t - S.tB j)) := by
          ring
        _ ≤ (L.kLogPRate * S.sTilt P N1 k j * (S.sigma (j - 1) / S.sigma j)) * W.CT :=
          mul_le_mul_of_nonneg_left h1
            (mul_nonneg (mul_nonneg hkP hsj.le) (div_nonneg hσ1.le hσj.le))
        _ = (L.kLogPRate * W.CT) * (S.sigma (j - 1) / S.sigma j) * S.sTilt P N1 k j := by ring
        _ ≤ L.kLogPHold * εs * S.sTilt P N1 k j := by
          have hq : S.sigma (j - 1) / S.sigma j ≤ εs := by rw [div_le_iff₀ hσj]; exact hsep
          have hq0 : 0 ≤ S.sigma (j - 1) / S.sigma j := div_nonneg hσ1.le hσj.le
          have hH0 : 0 ≤ L.kLogPHold := le_trans (mul_nonneg hkP hCT0) hDom.kLogPHold_dom2
          exact mul_le_mul_of_nonneg_right (mul_le_mul hDom.kLogPHold_dom2 hq hq0 hH0) hsj.le
  · have eϑ : F.vartheta j t =
        (readoutOfCurve (frameOf P pd) Sn.P x).vartheta j t := c3_fam_vartheta W P N1 k n
        lam hfa (by omega)
    have es : F.sTilt P N1 k j = S.sTilt P N1 k j := rfl
    rw [eϑ, es]
    exact hϑc j hj (by omega)
  · have eζ : F.zeta j t = (readoutOfCurve (frameOf P pd) Sn.P x).zeta j t := c3_fam_zeta' W P N1 k
        n lam hfa hj (by omega)
    rw [eζ]; exact hζc j hj (by omega)
  · have eζ : F.zeta (n + 1 - 1) t = (readoutOfCurve (frameOf P pd) Sn.P x).zeta n t := by
      rw [Nat.add_sub_cancel]; exact c3_fam_zeta' W P N1 k n lam hfa hn (Nat.le_succ n)
    rw [eζ]; exact hζn
  · unfold epsA
    have eA : F.Aamp P N1 (n + 1 - 1) t = (readoutOfCurve (frameOf P pd) Sn.P x).Aamp P N1 n t := by
      rw [Nat.add_sub_cancel]; exact c3_fam_Aamp W P N1 k n lam hfa hn (by omega)
    have eσ : F.sigma (n + 1 - 1) = S.sigma n := by rw [Nat.add_sub_cancel]; rfl
    rw [eA, eσ]; exact hεA
  · have eκ : kappa F (n + 1) t = kappa (readoutOfCurve (frameOf P pd) Sn.P x) (n + 1) t := by
      unfold kappa
      rw [c3_fam_rho W P N1 k n lam hfa (by omega) le_rfl,
          c3_fam_vartheta W P N1 k n lam hfa le_rfl]
    have eS : sinTilt P N1 k F (n + 1) = sinTilt P N1 k S (n + 1) := rfl
    rw [eκ, eS]; exact hκ1
  · have eκ : kappa F (n + 1) t = kappa (readoutOfCurve (frameOf P pd) Sn.P x) (n + 1) t := by
      unfold kappa
      rw [c3_fam_rho W P N1 k n lam hfa (by omega) le_rfl,
          c3_fam_vartheta W P N1 k n lam hfa le_rfl]
    have eS : sinTilt P N1 k F (n + 1) = sinTilt P N1 k S (n + 1) := rfl
    rw [eκ, eS]; exact hκ2

end OldStrainDriftStatement

end AffineCore.LemmaS

end
