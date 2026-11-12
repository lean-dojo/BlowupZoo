/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.PlantBridge
public import AffineCore.Skeleton.Framework.FamilyFacts

/-!
# Dictionary between the readout and the protocol stages

The skeleton readout `Protocol.readout W P N1 k` numbers layers from `1`, while protocol stage `m`
carries layers `0, ..., m`. At a time `t` whose stage index is `m`, readout layer `j + 1` is layer
`j` of the trajectory of stage `m`. The translation holds field by field (`ψ`, `Θ`, `Ω`, `M`,
`Minv`, `ζ`, `phi`, `ρ`, `Pamp`, `slope`, `Aamp`, `psidot`), together with the index shift of the
stage times, `σ`, `lam` and `p`. The same facts hold for `familyReadout` with an arbitrary kick, and
at the hand-over time `tB m` the next stage starts from the end state of the previous one.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Bridge

/-- The readout times, the kick `lam`, the trajectory and the planting of stage `m` are those of its
stage setup. -/
theorem stage_times_eq (pd : Protocol.ProtocolData) (m : ℕ) :
    Protocol.Readout.tIn pd m = (Protocol.Readout.stageSetup pd m).tin ∧
    Protocol.Readout.tA pd m = (Protocol.Readout.stageSetup pd m).ta pd.pr pd.th ∧
    Protocol.Readout.tOne pd m = (Protocol.Readout.stageSetup pd m).t1 pd.pr pd.th ∧
    Protocol.Readout.tB pd m = (Protocol.Readout.stageSetup pd m).tb pd.pr pd.th ∧
    Protocol.Readout.lam pd m = (Protocol.Readout.stageSetup pd m).lam pd.pr pd.th ∧
    (Protocol.Readout.stageOut pd m).traj = (Protocol.Readout.stageSetup pd m).traj pd.pr pd.th ∧
    (Protocol.Readout.stageOut pd m).P = (Protocol.Readout.stageSetup pd m).P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Layer `j` keeps its planted `p`, `Nlay`, `tin` and `Gam` in every later stage. -/
theorem stageOut_P_layer_eq (pd : Protocol.ProtocolData) (j n : ℕ) (h : j < j + n + 1) :
    (Protocol.Readout.stageOut pd (j + n)).P.p ⟨j, h⟩ = Protocol.Readout.pCov pd j ∧
      (Protocol.Readout.stageOut pd (j + n)).P.Nlay ⟨j, h⟩ = (Protocol.Readout.inputs pd j).Nlay ∧
      (Protocol.Readout.stageOut pd (j + n)).P.tin ⟨j, h⟩ = Protocol.Readout.tIn pd j ∧
      (Protocol.Readout.stageOut pd (j + n)).P.Gam ⟨j, h⟩ = (Protocol.Readout.inputs pd j).Gam := by
  induction n with
  | zero => exact ⟨rfl, Fin.snoc_last (α := fun _ ↦ ℝ) _ _, Fin.snoc_last (α := fun _ ↦ ℝ) _ _,
      Fin.snoc_last (α := fun _ ↦ ℝ) _ _⟩
  | succ n ih =>
    have hc : (⟨j, h⟩ : Fin (j + (n + 1) + 1)) = (⟨j, by omega⟩ : Fin (j + n + 1)).castSucc := rfl
    obtain ⟨h0, h1, h2, h3⟩ := ih (by omega)
    rw [hc]
    exact ⟨(Fin.snoc_castSucc (α := fun _ ↦ R2) _ _ _).trans h0,
      (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _).trans h1,
      (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _).trans h2,
      (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _).trans h3⟩

/-- The unit vector of layer `j` in the planting of stage `m ≥ j` is the covector seed `pCov j`. -/
theorem stageOut_P_p_eq_pCov' (pd : Protocol.ProtocolData) (m j : ℕ) (h : j < m + 1) :
    (Protocol.Readout.stageOut pd m).P.p ⟨j, h⟩ = Protocol.Readout.pCov pd j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = j + n := ⟨m - j, by omega⟩
  exact (stageOut_P_layer_eq pd j n h).1

/-- The frequency of layer `j` in the planting of every later stage is `N (j + 1)` of the
schedule. -/
theorem stageOut_P_Nlay_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    ∀ n : ℕ, ∀ h : j < j + n + 1,
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) (j + n)).P.Nlay ⟨j, h⟩ =
        N P N1 (j + 1) :=
  fun n h ↦ (stageOut_P_layer_eq _ j n h).2.1

/-- `layerWith pd 0 l`, the layer readout without a family stage, is the layer of the stage
trajectory. -/
private theorem layerWith_zero_eq (pd : Protocol.ProtocolData) (l : ℝ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex pd t = m) (j : Fin (m + 1)) :
    Protocol.layerWith pd 0 l (j.val + 1) t =
      ((Protocol.Readout.stageOut pd m).traj t).layer j := by
  rw [Protocol.layerWith_plain pd l (j.val + 1) (Nat.succ_pos _) t, Nat.add_sub_cancel]
  exact Protocol.layerAt_eq pd hidx j.val j.isLt

/-- After the start time, the readout angle `ψ` at time `t` of stage index `m` is `ψ` of the
trajectory of stage `m`. -/
theorem readout_psi_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) :
    (Protocol.readout W P N1 k).psi t =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t).psi := by
  change Protocol.psiWith _ 0 0 t = _
  rw [Protocol.psiWith_plain]
  exact Protocol.psi_eq _ hidx ht

/-- Before the start time the readout angle `ψ` is zero. -/
theorem readout_psi_eq_of_lt (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (ht : t < (Protocol.protocolData W.CS P N1 k).H0.tin) :
    (Protocol.readout W P N1 k).psi t = 0 := by
  change Protocol.psiWith _ 0 0 t = _
  rw [Protocol.psiWith_plain]
  unfold Protocol.psi
  rw [ite_eq_left ht]
  rfl

/-- At a time of stage index `m`, readout `Θ (j + 1)` is `Θ j` of the trajectory of stage `m`. -/
theorem readout_Theta_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Theta (j.val + 1) t =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t).Theta j := by
  change (Protocol.layerWith _ 0 0 (j.val + 1) t).Theta = _
  rw [layerWith_zero_eq _ _ hidx j]
  rfl

/-- At a time of stage index `m`, readout `Ω (j + 1)` is `Ω j` of the trajectory of stage `m`. -/
theorem readout_Omega_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Omega (j.val + 1) t =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t).Omega j := by
  change (Protocol.layerWith _ 0 0 (j.val + 1) t).Omega = _
  rw [layerWith_zero_eq _ _ hidx j]
  rfl

/-- At a time of stage index `m`, readout `M (j + 1)` is the flow map of layer `j` of the
trajectory. -/
theorem readout_M_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).M (j.val + 1) t =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t).M j := by
  change (Protocol.layerWith _ 0 0 (j.val + 1) t).M = _
  rw [layerWith_zero_eq _ _ hidx j]
  rfl

/-- At a time of stage index `m`, readout `Minv (j + 1)` is the transposed cotransform of the flow
map of layer `j`. -/
theorem readout_Minv_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Minv (j.val + 1) t =
      Mat2.transpose (Mat2.cotrans
        (((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t).M j)) := by
  change Mat2.transpose (Mat2.cotrans (Protocol.layerWith _ 0 0 (j.val + 1) t).M) = _
  rw [layerWith_zero_eq _ _ hidx j]
  rfl

/-- At a time of stage index `m`, readout `ζ (j + 1)` is the covector of layer `j` of the
trajectory. -/
theorem readout_zeta_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).zeta (j.val + 1) t =
      Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j := by
  obtain ⟨jv, hj⟩ := j
  change Mat2.cotrans (Protocol.layerWith _ 0 0 (jv + 1) t).M
      (Protocol.pCovNo (Protocol.protocolData W.CS P N1 k) (jv + 1)) = _
  rw [layerWith_zero_eq _ _ hidx ⟨jv, hj⟩]
  unfold Readings.zeta Protocol.pCovNo
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, stageOut_P_p_eq_pCov']
  rfl

/-- At a time of stage index `m`, readout `phi (j + 1)` is the tilt `arcsin (ehat_j 0)` of layer
`j`. -/
theorem readout_phi_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).phi (j.val + 1) t =
      Real.arcsin
        ((Readings.ehat (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
          ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j) 0) := by
  have hz := readout_zeta_eq W P N1 k hidx j
  obtain ⟨jv, hj⟩ := j
  change Real.arcsin ((Mat2.unitVec (Mat2.cotrans (Protocol.layerWith _ 0 0 (jv + 1) t).M
      (Protocol.pCovNo (Protocol.protocolData W.CS P N1 k) (jv + 1)))) 0) = _
  unfold Readings.ehat
  rw [← hz]
  rfl

/-- `psidotWith pd 0 l` is the `ψ` component of the stage field at the selected kick along the
trajectory. -/
private theorem psidotWith_zero_eq (pd : Protocol.ProtocolData) (l : ℝ) {m : ℕ} {t : ℝ}
    (ht : pd.H0.tin ≤ t) (hidx : Protocol.Readout.stageIndex pd t = m) :
    Protocol.psidotWith pd 0 l t =
      ((Protocol.Readout.stageSetup pd m).fieldAt pd.pr pd.th
        ((Protocol.Readout.stageSetup pd m).lam pd.pr pd.th) t
        ((Protocol.Readout.stageOut pd m).traj t)).psi := by
  subst hidx
  unfold Protocol.psidotWith
  rw [ite_eq_right (Protocol.not_famActive_zero pd t), ite_eq_right (not_lt.2 ht)]
  rfl

/-- After the start time, the readout `psidot` is the `ψ` component of the stage field at the
selected kick along the trajectory of stage `m`. -/
theorem readout_psidot_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    {t : ℝ} (ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) :
    (Protocol.readout W P N1 k).psidot t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) t
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t)).psi :=
  psidotWith_zero_eq _ 0 ht hidx

/-- Before the start time the readout `psidot` is zero. -/
theorem readout_psidot_eq_of_lt (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {t : ℝ}
    (ht : t < (Protocol.protocolData W.CS P N1 k).H0.tin) :
    (Protocol.readout W P N1 k).psidot t = 0 := by
  change Protocol.psidotWith _ 0 0 t = 0
  unfold Protocol.psidotWith
  rw [ite_eq_right (Protocol.not_famActive_zero _ t), ite_eq_left ht]

/-- The protocol starts at time `1`. -/
theorem protocolData_tin (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.protocolData W.CS P N1 k).H0.tin = 1 := by rfl

/-- Readout `tIn (m + 1)` is the planting time of protocol stage `m`. -/
theorem readout_tIn_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).tIn (m + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m := by rfl

/-- Readout `tA (m + 1)` is the hit time of protocol stage `m`. -/
theorem readout_tA_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).tA (m + 1) =
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) m := by rfl

/-- Readout `tOne (m + 1)` is the end of the blend of protocol stage `m`. -/
theorem readout_tOne_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).tOne (m + 1) =
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) m := by rfl

/-- Readout `tB (m + 1)` is the end of protocol stage `m`. -/
theorem readout_tB_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).tB (m + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m := by rfl

/-- Readout `lam (m + 1)` is the kick of protocol stage `m`. -/
theorem readout_lam_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).lam (m + 1) =
      Protocol.Readout.lam (Protocol.protocolData W.CS P N1 k) m := by rfl

/-- Readout `σ (m + 1)` is `σ` of protocol stage `m`. -/
theorem readout_sigma_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    (Protocol.readout W P N1 k).sigma (m + 1) =
      Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) m := by rfl

/-- Readout `σ 0` is the design value `σ0`. -/
theorem readout_sigma_zero (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).sigma 0 = P.sigma0 := by rfl

/-- Readout `p (j + 1)` is the covector seed of protocol stage `j`. -/
theorem readout_p_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    (Protocol.readout W P N1 k).p (j + 1) =
      Protocol.Readout.pCov (Protocol.protocolData W.CS P N1 k) j := by rfl

/-- Each readout stage ends when the next begins: `tB (m + 1) = tIn (m + 2)`. -/
theorem readout_tB_eq_tIn_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) : (Protocol.readout W P N1 k).tB (m + 1) = (Protocol.readout W P N1 k).tIn (m + 2) := by
  rfl

/-- The first readout stage starts at time `1`. -/
theorem readout_tIn_one (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.readout W P N1 k).tIn 1 = 1 := by rfl

/-- The family stage `m + 1` is active at `t` exactly when `t ∈ [tIn m, tB m]`. -/
private theorem famActive_succ_iff (pd : Protocol.ProtocolData) (m : ℕ) (t : ℝ) :
    Protocol.FamActive pd (m + 1) t ↔
      Protocol.Readout.tIn pd m ≤ t ∧ t ≤ Protocol.Readout.tB pd m := by
  unfold Protocol.FamActive
  rw [Nat.add_sub_cancel]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.succ_pos m, h⟩⟩

/-- On `[tIn m, tB m]`, `layerWith pd (m + 1) l` reads layer `j` of the family trajectory with kick
`l`. -/
private theorem layerWith_succ_eq (pd : Protocol.ProtocolData) (l : ℝ) {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn pd m ≤ t ∧ t ≤ Protocol.Readout.tB pd m) (j : Fin (m + 1)) :
    Protocol.layerWith pd (m + 1) l (j.val + 1) t =
      ((Protocol.Readout.stageSetup pd m).family pd.pr pd.th l t).layer j := by
  rw [Protocol.layerWith_fam pd ((famActive_succ_iff pd m t).2 hw) (j.val + 1) (Nat.succ_pos _)
    (by simpa using j.isLt)]
  rfl

/-- On `[tIn m, tB m]`, `Θ (j + 1)` of `familyReadout` at kick `l` is `Θ j` of the family
trajectory. -/
theorem familyReadout_Theta_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).Theta (j.val + 1) t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).Theta
        j := by
  change (Protocol.layerWith _ (m + 1) l (j.val + 1) t).Theta = _
  rw [layerWith_succ_eq _ _ hw j]
  rfl

/-- On `[tIn m, tB m]`, `Ω (j + 1)` of `familyReadout` is `Ω j` of the family trajectory. -/
theorem familyReadout_Omega_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).Omega (j.val + 1) t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).Omega
        j := by
  change (Protocol.layerWith _ (m + 1) l (j.val + 1) t).Omega = _
  rw [layerWith_succ_eq _ _ hw j]
  rfl

/-- On `[tIn m, tB m]`, `M (j + 1)` of `familyReadout` is the flow map of layer `j` of the
family. -/
theorem familyReadout_M_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).M (j.val + 1) t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).M
        j := by
  change (Protocol.layerWith _ (m + 1) l (j.val + 1) t).M = _
  rw [layerWith_succ_eq _ _ hw j]
  rfl

/-- On `[tIn m, tB m]`, `Minv (j + 1)` of `familyReadout` is the transposed cotransform of that flow
map. -/
theorem familyReadout_Minv_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).Minv (j.val + 1) t =
      Mat2.transpose (Mat2.cotrans
        (((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).M
          j)) := by
  change Mat2.transpose (Mat2.cotrans (Protocol.layerWith _ (m + 1) l (j.val + 1) t).M) = _
  rw [layerWith_succ_eq _ _ hw j]
  rfl

/-- On `[tIn m, tB m]`, `ζ (j + 1)` of `familyReadout` is the covector of layer `j` of the
family. -/
theorem familyReadout_zeta_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).zeta (j.val + 1) t =
      Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j := by
  obtain ⟨jv, hj⟩ := j
  change Mat2.cotrans (Protocol.layerWith _ (m + 1) l (jv + 1) t).M
      (Protocol.pCovNo (Protocol.protocolData W.CS P N1 k) (jv + 1)) = _
  rw [layerWith_succ_eq _ _ hw ⟨jv, hj⟩]
  unfold Readings.zeta Protocol.pCovNo
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, stageOut_P_p_eq_pCov']
  rfl

/-- On `[tIn m, tB m]`, `phi (j + 1)` of `familyReadout` is the tilt of layer `j` of the family. -/
theorem familyReadout_phi_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).phi (j.val + 1) t =
      Real.arcsin
        ((Readings.ehat (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j)
          0) := by
  have hz := familyReadout_zeta_eq W P N1 k l hw j
  obtain ⟨jv, hj⟩ := j
  change Real.arcsin ((Mat2.unitVec (Mat2.cotrans (Protocol.layerWith _ (m + 1) l (jv + 1) t).M
      (Protocol.pCovNo (Protocol.protocolData W.CS P N1 k) (jv + 1)))) 0) = _
  unfold Readings.ehat
  rw [← hz]
  rfl

/-- On `[tIn m, tB m]`, `ψ` of `familyReadout` is `ψ` of the family trajectory. -/
theorem familyReadout_psi_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) :
    (Protocol.familyReadout W P N1 k (m + 1) l).psi t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi := by
  change Protocol.psiWith _ (m + 1) l t = _
  rw [Protocol.psiWith_fam _ ((famActive_succ_iff _ m t).2 hw)]
  rfl

/-- On `[tIn m, tB m]`, `psidot` of `familyReadout` is the `ψ` component of the field at kick
`l`. -/
theorem familyReadout_psidot_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) :
    (Protocol.familyReadout W P N1 k (m + 1) l).psidot t =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
          t)).psi := by
  change Protocol.psidotWith _ (m + 1) l t = _
  unfold Protocol.psidotWith
  rw [ite_eq_left ((famActive_succ_iff _ m t).2 hw)]
  rfl

/-- With nonnegative horizon and phase lengths, the times of stage `m` are ordered
`tIn ≤ tA ≤ tOne ≤ tB`. -/
theorem tIn_le_tB (pd : Protocol.ProtocolData) (m : ℕ)
    (h0 : 0 ≤ (Protocol.Readout.inputs pd m).horizon)
    (h1 : 0 ≤ (Protocol.Readout.inputs pd m).blendLen / (Protocol.Readout.inputs pd m).Gam)
    (h2 : 0 ≤ (Protocol.Readout.inputs pd m).steerLen / (Protocol.Readout.inputs pd m).Gam) :
    Protocol.Readout.tIn pd m ≤ Protocol.Readout.tA pd m ∧
      Protocol.Readout.tA pd m ≤ Protocol.Readout.tOne pd m ∧
      Protocol.Readout.tOne pd m ≤ Protocol.Readout.tB pd m := by
  obtain ⟨e0, e1, e2, e3, -, -, -⟩ := stage_times_eq pd m
  rw [e0, e1, e2, e3]
  have hh : (Protocol.Readout.stageSetup pd m).tin ≤ (Protocol.Readout.stageSetup pd m).thor := by
    change (Protocol.Readout.stageSetup pd m).tin ≤
      (Protocol.Readout.stageSetup pd m).tin + (Protocol.Readout.stageSetup pd m).inp.horizon
    have : 0 ≤ (Protocol.Readout.stageSetup pd m).inp.horizon := h0
    linarith
  have hta := (ODE.hitTime_mem (P := (Protocol.Readout.stageSetup pd m).growthAmp pd.pr pd.th)
    (c := (Protocol.Readout.stageSetup pd m).inp.target) hh).1
  refine ⟨hta, ?_, ?_⟩
  · change (Protocol.Readout.stageSetup pd m).ta pd.pr pd.th ≤
      (Protocol.Readout.stageSetup pd m).ta pd.pr pd.th +
        (Protocol.Readout.stageSetup pd m).inp.blendLen / (Protocol.Readout.stageSetup pd m).inp.Gam
    have : 0 ≤ (Protocol.Readout.stageSetup pd m).inp.blendLen /
        (Protocol.Readout.stageSetup pd m).inp.Gam := h1
    linarith
  · change (Protocol.Readout.stageSetup pd m).t1 pd.pr pd.th ≤
      (Protocol.Readout.stageSetup pd m).t1 pd.pr pd.th +
        (Protocol.Readout.stageSetup pd m).inp.steerLen / (Protocol.Readout.stageSetup pd m).inp.Gam
    have : 0 ≤ (Protocol.Readout.stageSetup pd m).inp.steerLen /
        (Protocol.Readout.stageSetup pd m).inp.Gam := h2
    linarith

/-- The tilt of layer `0` in the readout is `-ψ`, the tilt of the base. -/
theorem tilt_zero (S : SkeletonReadout) (t : ℝ) : S.tilt 0 t = -S.psi t := by rfl

/-- The tilt of readout layer `j + 1` is its angle `phi (j + 1)`. -/
theorem tilt_succ (S : SkeletonReadout) (j : ℕ) (t : ℝ) : S.tilt (j + 1) t = S.phi (j + 1) t := by
  rfl

/-- The relative tilt of the first layer is `phi 1 + ψ`. -/
theorem vartheta_one (S : SkeletonReadout) (t : ℝ) : S.vartheta 1 t = S.phi 1 t + S.psi t := by
  unfold SkeletonReadout.vartheta
  rw [show (1 : ℕ) - 1 = 0 from rfl, tilt_zero, show (1 : ℕ) = 0 + 1 from rfl, tilt_succ]
  ring

/-- The relative tilt of layer `m + 2` is `phi (m + 2) - phi (m + 1)`. -/
theorem vartheta_succ_succ (S : SkeletonReadout) (m : ℕ) (t : ℝ) :
    S.vartheta (m + 2) t = S.phi (m + 2) t - S.phi (m + 1) t := by rfl

/-- The angle between the base and layer `j + 1` is `phi (j + 1) + ψ`. -/
theorem thetaPair_zero_succ (S : SkeletonReadout) (j : ℕ) (t : ℝ) :
    S.thetaPair 0 (j + 1) t = S.phi (j + 1) t + S.psi t := by
  unfold SkeletonReadout.thetaPair
  rw [tilt_zero, tilt_succ]
  ring

/-- At a time of stage index `m`, readout `ρ (j + 1)` is `ρ` of layer `j` of the trajectory. -/
theorem readout_rho_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).rho (j.val + 1) t =
      Readings.rho (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j := by
  unfold SkeletonReadout.rho Readings.rho
  rw [readout_zeta_eq W P N1 k hidx j]

/-- At a time of stage index `m`, readout `Pamp (j + 1)` is `Pamp` of layer `j` of the
trajectory. -/
theorem readout_Pamp_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Pamp (j.val + 1) t =
      Readings.Pamp ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t)
        j := by
  unfold SkeletonReadout.Pamp Readings.Pamp
  rw [readout_Theta_eq W P N1 k hidx j]

/-- At a time of stage index `m`, readout `slope (j + 1)` is the slope of layer `j` of the
trajectory. -/
theorem readout_slope_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} {t : ℝ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).slope (j.val + 1) t =
      Readings.slope ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t)
        j := by
  unfold SkeletonReadout.slope Readings.slope
  rw [readout_Theta_eq W P N1 k hidx j, readout_Omega_eq W P N1 k hidx j]

/-- At a time of stage index `m`, readout `Aamp (j + 1)` is `N (j + 1) |ζ_j| Pamp_j` along the
trajectory. -/
private theorem readout_Aamp_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    {t : ℝ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Aamp P N1 (j.val + 1) t =
      N P N1 (j.val + 1) *
        ‖Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
          ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j‖ *
        Readings.Pamp ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t)
          j := by
  unfold SkeletonReadout.Aamp
  rw [ite_eq_right (Nat.succ_ne_zero _), readout_zeta_eq W P N1 k hidx j,
      readout_Pamp_eq W P N1 k hidx j]

/-- At a time of stage index `m`, readout `Aamp (j + 1)` is `Readings.Aamp` of layer `j` along the
trajectory. -/
theorem readout_Aamp_eq_Aamp (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    {t : ℝ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m)
    (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Aamp P N1 (j.val + 1) t =
      Readings.Aamp (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj t) j := by
  rw [readout_Aamp_eq W P N1 k hidx j]
  unfold Readings.Aamp
  obtain ⟨jv, hj⟩ := j
  obtain ⟨n, rfl⟩ : ∃ n, m = jv + n := ⟨m - jv, by omega⟩
  rw [stageOut_P_Nlay_eq W P N1 k jv n hj]

/-- The next stage starts with the angle `ψ` that the previous stage ends with. -/
private theorem traj_succ_tIn_psi (pd : Protocol.ProtocolData) (m : ℕ) :
    ((Protocol.Readout.stageOut pd (m + 1)).traj (Protocol.Readout.tIn pd (m + 1))).psi =
      ((Protocol.Readout.stageOut pd m).traj (Protocol.Readout.tB pd m)).psi := by
  change ((Protocol.Readout.stageSetup pd (m + 1)).traj pd.pr pd.th
      (Protocol.Readout.stageSetup pd (m + 1)).tin).psi = _
  rw [Protocol.traj_tin, Protocol.stageSetup_succ_x0]
  rfl

/-- The next stage starts with the old layers as the previous stage ends them. -/
private theorem traj_succ_tIn_layer (pd : Protocol.ProtocolData) (m : ℕ) (j : Fin (m + 1)) :
    ((Protocol.Readout.stageOut pd (m + 1)).traj (Protocol.Readout.tIn pd (m + 1))).layer
        j.castSucc =
      ((Protocol.Readout.stageOut pd m).traj (Protocol.Readout.tB pd m)).layer j := by
  change ((Protocol.Readout.stageSetup pd (m + 1)).traj pd.pr pd.th
      (Protocol.Readout.stageSetup pd (m + 1)).tin).layer j.castSucc = _
  rw [Protocol.traj_tin, Protocol.stageSetup_succ_x0]
  exact StageState.layer_plant_castSucc _ _ j

/-- If the stage index at `tB m` is `m + 1`, the readout `ψ` there is that of stage `m` at its
end. -/
private theorem psi_at_tB (pd : Protocol.ProtocolData) {m : ℕ}
    (ht : pd.H0.tin ≤ Protocol.Readout.tB pd m)
    (hidx : Protocol.Readout.stageIndex pd (Protocol.Readout.tB pd m) = m + 1) :
    Protocol.Readout.psi pd (Protocol.Readout.tB pd m) =
      ((Protocol.Readout.stageOut pd m).traj (Protocol.Readout.tB pd m)).psi := by
  have h := Protocol.psi_eq pd hidx ht
  have h2 := traj_succ_tIn_psi pd m
  rw [Protocol.tIn_succ] at h2
  exact h.trans h2

/-- If the stage index at `tB m` is `m + 1`, the readout layers there are those of stage `m` at its
end. -/
theorem layer_at_tB (pd : Protocol.ProtocolData) {m : ℕ}
    (hidx : Protocol.Readout.stageIndex pd (Protocol.Readout.tB pd m) = m + 1) (j : Fin (m + 1)) :
    Protocol.layerAt pd.pr pd.th pd.schedule pd.H0 j.val (Protocol.Readout.tB pd m) =
      ((Protocol.Readout.stageOut pd m).traj (Protocol.Readout.tB pd m)).layer j := by
  have h := Protocol.layerAt_eq pd hidx j.val (Nat.lt_succ_of_lt j.isLt)
  have hc : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1 + 1)) = j.castSucc := rfl
  rw [hc] at h
  have h2 := traj_succ_tIn_layer pd m j
  rw [Protocol.tIn_succ] at h2
  exact h.trans h2

/-- At `tB m` readout `Θ (j + 1)` is `Θ j` of stage `m` at its end. -/
theorem readout_Theta_at_tB (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) = m + 1) (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Theta (j.val + 1)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)).Theta j := by
  change (Protocol.layerWith _ 0 0 (j.val + 1) _).Theta = _
  rw [Protocol.layerWith_plain _ 0 (j.val + 1) (Nat.succ_pos _), Nat.add_sub_cancel,
    layer_at_tB _ hidx j]
  rfl

/-- At `tB m` readout `Ω (j + 1)` is `Ω j` of stage `m` at its end. -/
theorem readout_Omega_at_tB (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) = m + 1) (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).Omega (j.val + 1)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)).Omega j := by
  change (Protocol.layerWith _ 0 0 (j.val + 1) _).Omega = _
  rw [Protocol.layerWith_plain _ 0 (j.val + 1) (Nat.succ_pos _), Nat.add_sub_cancel,
    layer_at_tB _ hidx j]
  rfl

/-- At `tB m` readout `M (j + 1)` is the flow map of layer `j` of stage `m` at its end. -/
theorem readout_M_at_tB (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) = m + 1) (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).M (j.val + 1)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)).M j := by
  change (Protocol.layerWith _ 0 0 (j.val + 1) _).M = _
  rw [Protocol.layerWith_plain _ 0 (j.val + 1) (Nat.succ_pos _), Nat.add_sub_cancel,
    layer_at_tB _ hidx j]
  rfl

/-- At `tB m` readout `ζ (j + 1)` is the covector of layer `j` of stage `m` at its end. -/
theorem readout_zeta_at_tB (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) = m + 1) (j : Fin (m + 1)) :
    (Protocol.readout W P N1 k).zeta (j.val + 1)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) =
      Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj
          (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)) j := by
  obtain ⟨jv, hj⟩ := j
  change Mat2.cotrans (Protocol.layerWith _ 0 0 (jv + 1) _).M
      (Protocol.pCovNo (Protocol.protocolData W.CS P N1 k) (jv + 1)) = _
  rw [Protocol.layerWith_plain _ 0 (jv + 1) (Nat.succ_pos _), Nat.add_sub_cancel,
    layer_at_tB _ hidx ⟨jv, hj⟩]
  unfold Readings.zeta Protocol.pCovNo
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, stageOut_P_p_eq_pCov']
  rfl

/-- At `tB m` the readout `ψ` is that of stage `m` at its end. -/
theorem readout_psi_at_tB (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (ht : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) = m + 1) :
    (Protocol.readout W P N1 k).psi (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) =
      ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).traj
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)).psi := by
  change Protocol.psiWith _ 0 0 _ = _
  rw [Protocol.psiWith_plain]
  exact psi_at_tB _ ht hidx

end Bridge
end StageAux
end Skeleton
end AffineCore
