/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Framework.ODE.Hitting
import AffineCore.Framework.ODE.Flow
public import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import CAS.CEGA

/-!
# Step H (iv), the timeline of a stage

We prove `HoldTimelineStatement`. For a later stage `m ≥ 2` of the protocol of record the times are
ordered, `t_in < t_a < t₁ < t_b` with `t_b(m) = t_in(m + 1)`, the rate `Γ_m` is positive, growth
lasts at least the ramp time `1/Γ_m`, and the stage lasts at most
`(1 + kStageLen εs)(1 + 2/L + 1/L²)/σ_{m-2}` and at most `CS / σ_{m-2}`.

The hitting time `t_a` comes from `hitting`, where the member of the kick family is
the virtual growth run on the growth phase and the amplitude reaches its target before the horizon
`CS / σ_{m-2}`. The main proof checks that the control in growth is the feedback of the layer below
and applies the hit of Step G in box form. `core` turns its bound into the length
bound with the schedule identity `s_m σ_{m-1} = L_m σ_{m-2}` (`len_of_tau_upper`).
-/

public section

noncomputable section

open Set

namespace AffineCore

namespace StageAnalysis

namespace HoldTimelineStatement

open Protocol

/-- Each stage starts where the previous one lands: `t_in(n + 2) = t_b(n + 1)` in the protocol of
record. -/
theorem tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) : (Protocol.readout W P N1 k).tIn (n + 1 + 1) =
      (Protocol.readout W P N1 k).tB (n + 1) := by
  rfl

/-- The blend of stage `n + 1` lasts one clock unit: `t₁ = t_a + 1/Γ`, with `Γ` the rate of the
inputs of stage index `n`. -/
theorem tOne (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) : (Protocol.readout W P N1 k).tOne (n + 1) =
      (Protocol.readout W P N1 k).tA (n + 1) +
        1 / (Readout.inputs (protocolData W.CS P N1 k) n).Gam := by
  rfl

/-- The steer of stage `n + 1` lasts `(1 + 1/Λ)/Γ`, with the steering rate `Λ` of the schedule and
the rate `Γ` of the inputs of stage index `n`. -/
theorem tB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) : (Protocol.readout W P N1 k).tB (n + 1) =
      (Protocol.readout W P N1 k).tOne (n + 1) +
        (1 + 1 / steerRate P (n + 1) (logGain P N1 k (n + 1))) /
          (Readout.inputs (protocolData W.CS P N1 k) n).Gam := by rfl

/-- The bootstrap of the older layers `BootBJ` holds for a member of the kick family exactly when
it holds for the protocol of record. -/
theorem bootB_J_family (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ)
    (l t' : ℝ) :
    BootBJ W (Protocol.familyReadout W P N1 k m l) m t' ↔
    BootBJ W (Protocol.readout W P N1 k) m t' :=
  Iff.rfl

/-- If a member of the kick family agrees with the protocol of record on `[t_in(m), t']` in `ψ` and
in the covectors, polar angles and amplitudes of the layers `1 ≤ j ≤ m`, then its bootstrap boxes up
to `t'` are those of the record. -/
private theorem bootB_of_agree (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 2 ≤ m) (l : ℝ) {t' : ℝ}
    (hag : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) t',
      (Protocol.familyReadout W P N1 k m l).psi t = (Protocol.readout W P N1 k).psi t ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m →
          (Protocol.familyReadout W P N1 k m l).zeta j t = (Protocol.readout W P N1 k).zeta j t ∧
          (Protocol.familyReadout W P N1 k m l).phi j t = (Protocol.readout W P N1 k).phi j t ∧
          (Protocol.familyReadout W P N1 k m l).Theta j t = (Protocol.readout W P N1 k).Theta j t ∧
          (Protocol.familyReadout W P N1 k m l).Omega j t = (Protocol.readout W P N1 k).Omega j t)
    (h : BootB W P ε N1 k (Protocol.familyReadout W P N1 k m l) m t') :
    BootB W P ε N1 k (Protocol.readout W P N1 k) m t' := by
  have evarpi : (Protocol.familyReadout W P N1 k m l).varpi P N1 k =
      (Protocol.readout W P N1 k).varpi P N1 k := rfl
  have esT : (Protocol.familyReadout W P N1 k m l).sTilt P N1 k =
      (Protocol.readout W P N1 k).sTilt P N1 k := rfl
  have esig : (Protocol.familyReadout W P N1 k m l).sigma = (Protocol.readout W P N1 k).sigma := rfl
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨_, hj⟩ := hag t ht
    have h1 := h.1 t ht
    obtain ⟨ezm, epm, _, _⟩ := hj m (by omega) le_rfl
    obtain ⟨ezp, epp, _, eOp⟩ := hj (m - 1) (by omega) (by omega)
    have evm : (Protocol.familyReadout W P N1 k m l).vartheta m t =
        (Protocol.readout W P N1 k).vartheta m t := by
      simp only [SkeletonReadout.vartheta, SkeletonReadout.tilt, show m ≠ 0 by omega,
        show m - 1 ≠ 0 by omega, ite_false, epm, epp]
    unfold BootBB1 at h1 ⊢
    rw [← epp, ← epm, ← evm, ← eOp, ← ezm, ← ezp, ← evarpi, ← esT, ← esig]
    exact h1
  · obtain ⟨epsi, hj⟩ := hag t ht
    have h2 := h.2 t ht
    have eA : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        (Protocol.familyReadout W P N1 k m l).Aamp P N1 j t =
          (Protocol.readout W P N1 k).Aamp P N1 j t := by
      intro j hj1 hjm
      obtain ⟨ez, -, eT, -⟩ := hj j hj1 hjm
      simp only [SkeletonReadout.Aamp, SkeletonReadout.Pamp, show j ≠ 0 by omega, ite_false, ez, eT]
    have ev : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        (Protocol.familyReadout W P N1 k m l).vartheta j t =
          (Protocol.readout W P N1 k).vartheta j t := by
      intro j hj1 hjm
      obtain ⟨-, ep, -, -⟩ := hj j hj1 hjm
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · have hj1' : j = 1 := by omega
        subst hj1'
        simp only [SkeletonReadout.vartheta, SkeletonReadout.tilt, one_ne_zero,
            ite_false, Nat.sub_self,
          ite_true, ep, epsi]
      · obtain ⟨-, ep', -, -⟩ := hj (j - 1) (by omega) (by omega)
        simp only [SkeletonReadout.vartheta, SkeletonReadout.tilt, show j ≠ 0 by omega,
          show j - 1 ≠ 0 by omega, ite_false, ep, ep']
    obtain ⟨hold, hmid, hlast⟩ := h2
    refine ⟨fun j hj1 hjm ↦ ?_, fun j hj1 hjm ↦ ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := hold j hj1 hjm
      obtain ⟨-, -, -, eO⟩ := hj j hj1 (by omega)
      rw [← eO, ← eA j hj1 (by omega), ← esig]
      exact ⟨a, b, c⟩
    · obtain ⟨a, b, c⟩ := hmid j hj1 hjm
      obtain ⟨ez, -, -, -⟩ := hj j hj1 (by omega)
      rw [← ev j hj1 (by omega), ← ez, ← esT]
      exact ⟨a, b, c⟩
    · rw [← eA (m - 1) (by omega) (by omega), ← esig]
      exact hlast

/-- The bootstrap boxes of the member at the landing root, up to a time `t' ≤ t_b(m)`, hold for the
protocol of record. -/
theorem bootB_of_family (W : StageWindows) (P : DesignParams)
    (ε N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 2 ≤ m) {t' : ℝ} (ht' : t' ≤ (Protocol.readout W P N1 k).tB m)
    (hfal : FamilyAtLam W P N1 k m)
    (h : BootB W P ε N1 k
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)) m t') :
    BootB W P ε N1 k (Protocol.readout W P N1 k) m t' := by
  refine bootB_of_agree W P ε N1 k hm _ (fun t ht ↦ ?_) h
  obtain ⟨epsi, hj⟩ := hfal.2 t ⟨ht.1, ht.2.trans ht'⟩
  exact ⟨epsi, fun j hj1 hjm ↦ by grind⟩

/-- On the growth phase `[t_in, t_a]` of a setup with regular inputs and no default, every member of
the kick family with `λ ∈ [0, λmax]` coincides with the virtual growth run. -/
theorem family_eq_virtualGrowth {pr : SteerProfiles}
    {th : StageField.Thresholds} {n : ℕ}
    {S : Protocol.StageSetup n} (H : S.RegularInputs pr th) (hnd : S.NoDefault pr th)
    {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) (hhor : S.tin ≤ S.thor) (hta : S.ta pr th ≤ S.tb pr th) :
    EqOn (S.family pr th l) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) := by
  have hta_thor : S.ta pr th ≤ S.thor := by
    have h := ODE.hitTime_mem (P := S.growthAmp pr th) (c := S.inp.target) hhor
    exact h.2
  have hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.ta pr th)
      (S.family pr th l) :=
    (Skeleton.StageAux.RunGlue.solvesOn_family_restrict H hnd hl hta).congr_field
      fun t ht ↦ Protocol.StageSetup.agree_growth_of H l t _ ht.2.le
  have hy : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.ta pr th)
      (S.virtualGrowth pr th) :=
    (Skeleton.StageAux.RunGlue.solvesOn_virtualGrowth H hnd).mono le_rfl hta_thor
  have h0 : S.family pr th l S.tin = S.virtualGrowth pr th S.tin := by
    unfold Protocol.StageSetup.family Protocol.StageSetup.virtualGrowth
    rw [ODE.flow_self, ODE.flow_self]
  exact Skeleton.StageAux.RunGlue.uniqueSolutions_growthField H S.tin (S.ta pr th)
      (S.ta pr th) le_rfl
    _ _ hx hy h0

/-- If `N1 ≠ 0` then every frequency `N_j` with `j ≥ 1` is nonzero, by induction up the tower. -/
theorem N_ne_zero (P : DesignParams) {N1 : ℝ} (hN1 : N1 ≠ 0) : ∀ j : ℕ, 1 ≤ j →
    N P N1 j ≠ 0 := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      simpa [N] using hN1
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      change N P N1 (i + 1) ^ Q P (i + 2) ≠ 0
      exact pow_ne_zero _ (ih (by omega))

/-- The steering rate in the inputs of stage index `n + 1` is the steering rate `Λ` of stage `n + 2`
of the readout. -/
theorem inputs_Lam (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) :
    (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam =
      SkeletonReadout.Lam P N1 k (n + 2) := by rfl

/-- The rate in the inputs of stage index `n + 1` is the rate `Γ` of stage `n + 2` of the
readout. -/
theorem inputs_Gam (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) :
    (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam =
      (Protocol.readout W P N1 k).Gam P N1 k (n + 2) := by
  simp only [SkeletonReadout.Gam, Protocol.readout, Protocol.readoutWith]
  simp only [show n + 2 - 2 = n from by omega]
  cases n with
  | zero => rfl
  | succ n => rfl

/-- The kick range `λmax` in the inputs of stage index `n + 1` is that of stage `n + 2` of the
readout. -/
theorem inputs_lamMax (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) :
    (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).lamMax =
      (Protocol.readout W P N1 k).lamMax P N1 k (n + 2) := by
  simp only [SkeletonReadout.lamMax, Protocol.readout, Protocol.readoutWith]
  simp only [show n + 2 - 2 = n from by omega]
  cases n with
  | zero => rfl
  | succ n => rfl

/-- The horizon in the inputs of stage index `n + 1` is `CS / σ_n`. -/
theorem inputs_horizon (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) :
    (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).horizon =
      W.CS / (Protocol.readout W P N1 k).sigma n := by
  simp only [Protocol.readout, Protocol.readoutWith]
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rfl

/-- At the planting time the growth amplitude of the stage equals minus the seed. -/
theorem growthAmp_tin (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) :
    (Readout.stageSetup (protocolData W.CS P N1 k) n).growthAmp (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) n).tin =
      -(Readout.inputs (protocolData W.CS P N1 k) n).seed := by
  unfold Protocol.StageSetup.growthAmp Protocol.StageSetup.virtualGrowth
  rw [ODE.flow_self]
  change Readings.Pamp (Protocol.plantState _ _ _ _ _) (Fin.last n) = _
  unfold Protocol.plantState
  rw [Readings.Pamp_plant_last]
  rfl

/-- The hit of the growth phase at a stage `m ≥ 2` of the protocol of record. With `N_m > 1`,
positive rates, no default and the protocol at stage `m - 1` on the stage, the hitting time
satisfies `t_in < t_a ≤ t_in + CS / σ_{m-2}`, the amplitude equals `N_m^{β-1}` at `t_a` and stays
below it before. -/
private theorem hitting (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hP : P.Admissible)
    (hCS : 0 < W.CS) (hN1 : N1 ≠ 0) {m : ℕ} (hm : 2 ≤ m) (hNm : 1 < N P N1 m)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k m) (hΛ : 0 < SkeletonReadout.Lam P N1 k m)
    (hmax : 0 ≤ (Protocol.readout W P N1 k).lamMax P N1 k m)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 2))
    (hnd : Protocol.StageSetup.NoDefault (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (m - 1)))
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      Readout.stageIndex (protocolData W.CS P N1 k) t = m - 1) :
    (Protocol.readout W P N1 k).tIn m < (Protocol.readout W P N1 k).tA m ∧
    (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tIn m +
      W.CS / (Protocol.readout W P N1 k).sigma (m - 2) ∧
    (Protocol.readout W P N1 k).Pamp m ((Protocol.readout W P N1 k).tA m) = N P N1 m ^ (-1 + beta) ∧
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
        (Protocol.readout W P N1 k).Pamp m t < N P N1 m ^ (-1 + beta) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn : n + 2 - 1 = n + 1 := by omega
  rw [hn] at hnd hidx
  have hn2 : n + 2 - 2 = n := by omega
  rw [hn2] at hσ
  have hGam := inputs_Gam W P N1 k n
  have hLam := inputs_Lam W P N1 k n
  have hhorz := inputs_horizon W P N1 k n
  have H : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).RegularInputs
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := by
    refine Skeleton.StageAux.ReadoutAlong.regularInputs_protocolData W hP N1 k (n + 1)
      (N_ne_zero P hN1) ?_ ?_ ?_
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
      rw [hGam]
      exact hΓ.le
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam
      rw [hLam]
      exact hΛ.le
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).blendLen /
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
      rw [hGam]
      exact div_nonneg zero_le_one hΓ.le
  have hhor : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).thor := by
    change _ ≤ _ + (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).horizon
    rw [hhorz]
    exact le_add_of_nonneg_right (div_nonneg hCS.le hσ.le)
  have hseed : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).growthAmp
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin <
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target := by
    rw [growthAmp_tin]
    change -thetaSeed P N1 k (n + 2) < N P N1 (n + 2) ^ (beta - 1)
    unfold thetaSeed
    rw [neg_neg]
    refine Real.rpow_lt_rpow_of_exponent_lt hNm ?_
    unfold seedSlack beta
    linarith
  obtain ⟨hta_mem, hhit, hbelow⟩ := Skeleton.StageAux.RunGlue.growthAmp_hits H hnd hseed
  have hta_tb : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th <
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th := by
    have hGam' : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.Gam =
        (Protocol.readout W P N1 k).Gam P N1 k (n + 2) := hGam
    change _ < _ + _ / _ + _ / _
    rw [hGam']
    have h1 : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.blendLen /
        (Protocol.readout W P N1 k).Gam P N1 k (n + 2) := div_pos zero_lt_one hΓ
    have h2 : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.steerLen /
        (Protocol.readout W P N1 k).Gam P N1 k (n + 2) := by
      refine div_pos ?_ hΓ
      change 0 < 1 + 1 / steerRate P (n + 1 + 1) (logGain P N1 k (n + 1 + 1))
      have : 0 < steerRate P (n + 1 + 1) (logGain P N1 k (n + 1 + 1)) := hΛ
      positivity
    linarith
  have hlam_mem : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈
      Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax :=
    Skeleton.StageAux.RunGlue.selected_lam_mem _ (by
      change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).lamMax
      rw [inputs_lamMax]
      exact hmax)
  have hfam := family_eq_virtualGrowth H hnd hlam_mem hhor hta_tb.le
  have hPamp :
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tA (n + 2)),
      (Protocol.readout W P N1 k).Pamp (n + 2) t =
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).growthAmp
          (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t := by
    intro t ht
    have ht' : t ∈ Ico ((Protocol.readout W P N1 k).tIn (n + 2))
        ((Protocol.readout W P N1 k).tB (n + 2)) :=
      ⟨ht.1, lt_of_le_of_lt ht.2 hta_tb⟩
    have hP := Skeleton.StageAux.Bridge.readout_Pamp_eq W P N1 k (hidx t ht') (Fin.last (n + 1))
    rw [Fin.val_last] at hP
    rw [hP]
    change Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).family
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) t) (Fin.last (n + 1)) = _
    rw [hfam ht]
    rfl
  refine ⟨hta_mem.1, ?_, ?_, fun t ht ↦ ?_⟩
  · have h := hta_mem.2
    rw [hn2, ← hhorz]
    exact h
  · have hhit' : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).growthAmp
        (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Protocol.readout W P N1 k).tA (n + 2)) =
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target := hhit
    rw [hPamp ((Protocol.readout W P N1 k).tA (n + 2)) ⟨hta_mem.1.le, le_rfl⟩, hhit']
    change N P N1 (n + 2) ^ (beta - 1) = _
    rw [show beta - 1 = -1 + beta by ring]
  · rw [hPamp t ⟨ht.1, ht.2.le⟩]
    have := hbelow t ht
    rwa [show (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target =
      N P N1 (n + 2) ^ (-1 + beta) from by cas] at this

/-- With `N1 ≠ 0`, `Γ_{n+2} > 0` and `Λ_{n+2} ≥ 0`, the setup of stage index `n + 1` of the protocol
data has regular inputs. -/
theorem regularInputs (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hP : P.Admissible)
    (hN1 : N1 ≠ 0) (n : ℕ) (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (n + 2))
    (hΛ : 0 ≤ SkeletonReadout.Lam P N1 k (n + 2)) :
    (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).RegularInputs
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := by
  have hGam := inputs_Gam W P N1 k n
  have hLam := inputs_Lam W P N1 k n
  refine Skeleton.StageAux.ReadoutAlong.regularInputs_protocolData W hP N1 k (n + 1)
    (N_ne_zero P hN1) ?_ ?_ ?_
  · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
    rw [hGam]
    exact hΓ.le
  · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam
    rw [hLam]
    exact hΛ
  · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).blendLen /
      (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
    rw [hGam]
    exact div_nonneg zero_le_one hΓ.le

/-- During growth, at a time after the first planting and at most `t_a` where the protocol is at
stage `m - 1` and the older covectors have positive vertical components, the angle rate `ψ̇` is the
feedback of layer `m - 1`. -/
theorem growth_control (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hP : P.Admissible) (hN1 : N1 ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k m) (hΛ : 0 ≤ SkeletonReadout.Lam P N1 k m)
    {t : ℝ} (ht1 : (protocolData W.CS P N1 k).H0.tin ≤ t)
    (hta : t ≤ (Protocol.readout W P N1 k).tA m)
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k) t = m - 1)
    (hchart : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m - 1 → 0 < ((Protocol.readout W P N1 k).zeta i t) 1) :
    (Protocol.readout W P N1 k).psidot t =
      (Protocol.readout W P N1 k).feedback P N1 k (m - 1) t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn : n + 2 - 1 = n + 1 := by omega
  rw [hn] at hidx hchart ⊢
  have H := regularInputs W P N1 k hP hN1 n hΓ hΛ
  rw [Skeleton.StageAux.Bridge.readout_psidot_eq W P N1 k ht1 hidx,
    Protocol.StageSetup.agree_growth_of H _ t _ hta]
  have hsign : ∀ i : Fin (n + 1 + 1), i < (⟨n, by omega⟩ : Fin (n + 1 + 1)) →
      0 < (Readings.zeta (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj t) i) 1 := by
    intro i hi
    rw [← Skeleton.StageAux.Bridge.readout_zeta_eq W P N1 k hidx i]
    have hi' : i.val < n := hi
    exact hchart (i.val + 1) (by omega) (by omega)
  have hfb := (Skeleton.ReadoutDict.readout_feedback_succ W P N1 k hidx ⟨n, by omega⟩ hsign).2
  rw [hfb]
  rfl

/-- The hitting time of stage `n + 1` lies between `t_in` and `t_in` plus the horizon, when the
horizon is nonnegative. -/
private theorem tA_mem (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (h : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) n).horizon) :
    (Protocol.readout W P N1 k).tIn (n + 1) ≤ (Protocol.readout W P N1 k).tA (n + 1) ∧
      (Protocol.readout W P N1 k).tA (n + 1) ≤
        (Protocol.readout W P N1 k).tIn (n + 1) +
          (Readout.inputs (protocolData W.CS P N1 k) n).horizon := by
  have hmem := ODE.hitTime_mem
    (P := (Readout.stageSetup (protocolData W.CS P N1 k) n).growthAmp (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th)
    (c := (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.target)
    (a := (Readout.stageSetup (protocolData W.CS P N1 k) n).tin)
    (b := (Readout.stageSetup (protocolData W.CS P N1 k) n).thor) (by
      change _ ≤ _ + _
      exact le_add_of_nonneg_right h)
  simp only [Protocol.readout, Protocol.readoutWith]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
  exact hmem

/-- Under (H) at a stage `m ≥ 2` and the schedule facts: `Γ_m > 0`, `Λ_m > 0`, `L_m > 0`,
`sin s_m > 0`, `1 ≤ εs L_m`, `N1 ≠ 0` and `N_m > 1`. -/
theorem rates_pos (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hse : SmallEnough W L P ε εs)
    (hsf : ScheduleFacts W P εs N1 k S.sigma) (m : ℕ) (hm : 2 ≤ m)
    (hH : hypH W L P ε εs N1 k S m) :
    0 < S.Gam P N1 k m ∧ 0 < SkeletonReadout.Lam P N1 k m ∧ 0 < logGain P N1 k m ∧
      0 < Real.sin (S.sTilt P N1 k m) ∧ 1 ≤ εs * logGain P N1 k m ∧ N1 ≠ 0 ∧ 1 < N P N1 m := by
  have hfacts := hsf m (Skeleton.StageAux.OldStrainErrorsCore.clockLaw W L P ε εs N1 k S m hH)
  obtain ⟨-, -, hS3, -, hS5, -, -, -, -, -, -, -, -, -, hS15⟩ := hfacts
  obtain ⟨hs_pos, hs_le, -⟩ := hS3.1 m hm le_rfl
  obtain ⟨hL, hL1, -⟩ := hS5.1 m (by omega) le_rfl
  have hN1 : 1 < N P N1 1 := (hS15 1 le_rfl (by omega)).1
  have hNm : 1 < N P N1 m := (hS15 m (by omega) le_rfl).1
  have hσ : 0 < S.sigma (m - 1) := hH.1.sigma_pos (m - 1) (by omega)
  have hhalf : εs ≤ 1 / 2 := hse.epss_le_half
  have hsin : 0 < Real.sin (tiltAlong P N1 k S.sigma m) :=
    Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [Real.pi_gt_three])
  refine ⟨?_, ?_, hL, hsin, hL1, ?_, hNm⟩
  · change 0 < stageRate P m (logGain P N1 k m) (S.sigma (m - 2)) (S.sigma (m - 1))
    unfold stageRate
    exact mul_pos hσ hsin
  · change 0 < steerRate P m (logGain P N1 k m)
    unfold steerRate
    rw [ite_eq_right (by omega)]
    exact hL
  · have h : (1 : ℝ) < N1 := hN1
    exact ne_of_gt (zero_lt_one.trans h)

/-- For `0 < s ≤ 1`, `1/sin s ≤ (1 + s²/2)/s`. -/
private theorem inv_sin_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (Real.sin s)⁻¹ ≤ (1 + s ^ 2 / 2) / s := by
  have hsin := Real.sin_gt_sub_cube hs
  have hsinpos : 0 < Real.sin s := by
    refine lt_trans ?_ hsin
    nlinarith [sq_nonneg s, hs, pow_le_one₀ hs.le hs1 (n := 2)]
  rw [inv_eq_one_div, div_le_div_iff₀ hsinpos hs]
  have h1 : (1 + s ^ 2 / 2) * (s - s ^ 3 / 6) ≤ (1 + s ^ 2 / 2) * Real.sin s :=
    mul_le_mul_of_nonneg_left hsin.le (by positivity)
  nlinarith [h1, pow_pos hs 3, pow_pos hs 5, pow_le_one₀ hs.le hs1 (n := 2)]

/-- The arithmetic of the stage length. If growth lasts at most `(1 + kTau εs) L/Γ` with
`Γ = σ' sin s`, `s σ' = L σ''`, `0 < s ≤ εs ≤ 1/2` and `2 kTau + 2 ≤ kSL`, then growth plus blend
and steer, `τ + (2 + 1/L)/Γ`, is at most `(1 + kSL εs)(1 + 2/L + 1/L²)/σ''`. -/
private theorem len_of_tau_upper {L s εs σ' σ'' Γ τ kTau kSL : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hsε : s ≤ εs) (hε2 : εs ≤ 1 / 2) (hσ' : 0 < σ') (hσ'' : 0 < σ'')
    (hΓ : Γ = σ' * Real.sin s) (hsched : s * σ' = L * σ'') (hkTau : 0 ≤ kTau)
    (hτ : τ ≤ (1 + kTau * εs) * L / Γ) (hdom : 2 * kTau + 2 ≤ kSL) :
    τ + (2 + L⁻¹) / Γ ≤ (1 + kSL * εs) * (1 + 2 / L + (L ^ 2)⁻¹) / σ'' := by
  have hs1 : s ≤ 1 := by linarith
  have hεs : 0 < εs := lt_of_lt_of_le hs hsε
  have hsinv := inv_sin_le hs hs1
  have hsinpos : 0 < Real.sin s := by
    have := Real.sin_gt_sub_cube hs
    refine lt_trans ?_ this
    nlinarith [sq_nonneg s, hs, pow_le_one₀ hs.le hs1 (n := 2)]
  have hΓpos : 0 < Γ := by rw [hΓ]; exact mul_pos hσ' hsinpos
  have hinvΓ : Γ⁻¹ ≤ (1 + s ^ 2 / 2) / (L * σ'') := by
    rw [hΓ, mul_inv, ← hsched]
    calc σ'⁻¹ * (Real.sin s)⁻¹ ≤ σ'⁻¹ * ((1 + s ^ 2 / 2) / s) :=
          mul_le_mul_of_nonneg_left hsinv (by positivity)
      _ = (1 + s ^ 2 / 2) / (s * σ') := by field_simp
  have hnum0 : 0 ≤ (1 + kTau * εs) * (L + 2 + L⁻¹) := by positivity
  have hLHS : τ + (2 + L⁻¹) / Γ ≤ (1 + kTau * εs) * (L + 2 + L⁻¹) * Γ⁻¹ := by
    have h1 : τ + (2 + L⁻¹) / Γ ≤ ((1 + kTau * εs) * L + 2 + L⁻¹) / Γ := by grind
    have h2 : (1 + kTau * εs) * L + 2 + L⁻¹ ≤ (1 + kTau * εs) * (L + 2 + L⁻¹) := by
      have : 0 ≤ kTau * εs * (2 + L⁻¹) := by positivity
      nlinarith
    calc τ + (2 + L⁻¹) / Γ ≤ ((1 + kTau * εs) * L + 2 + L⁻¹) / Γ := h1
      _ ≤ (1 + kTau * εs) * (L + 2 + L⁻¹) / Γ := div_le_div_of_nonneg_right h2 hΓpos.le
      _ = (1 + kTau * εs) * (L + 2 + L⁻¹) * Γ⁻¹ := by rw [div_eq_mul_inv]
  have hfac : (1 + kTau * εs) * (1 + s ^ 2 / 2) ≤ 1 + kSL * εs := by
    have hs2 : s ^ 2 ≤ εs / 2 := by nlinarith
    nlinarith [mul_nonneg hkTau hεs.le, hs2, sq_nonneg s]
  calc τ + (2 + L⁻¹) / Γ ≤ (1 + kTau * εs) * (L + 2 + L⁻¹) * Γ⁻¹ := hLHS
    _ ≤ (1 + kTau * εs) * (L + 2 + L⁻¹) * ((1 + s ^ 2 / 2) / (L * σ'')) :=
        mul_le_mul_of_nonneg_left hinvΓ hnum0
    _ = ((1 + kTau * εs) * (1 + s ^ 2 / 2)) * ((1 + 2 / L + (L ^ 2)⁻¹) / σ'') := by cas
    _ ≤ (1 + kSL * εs) * ((1 + 2 / L + (L ^ 2)⁻¹) / σ'') :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (1 + kSL * εs) * (1 + 2 / L + (L ^ 2)⁻¹) / σ'' := by ring

/-- At the landing root, the member of the kick family has the same feedback of every layer
`1 ≤ j ≤ m` as the protocol of record at every time of stage `m`. -/
theorem feedback_agree (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hfal : FamilyAtLam W P N1 k m) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m)) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).feedback P N1 k j t =
      (Protocol.readout W P N1 k).feedback P N1 k j t := by
  obtain ⟨-, hag⟩ := hfal.2 t ht
  obtain ⟨-, -, ezj, -, -, -⟩ := hag j hj1 hjm
  unfold SkeletonReadout.feedback
  rw [ezj]
  congr 2
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  obtain ⟨hi1, hij⟩ := Finset.mem_Ico.1 hi
  obtain ⟨-, -, -, epi, -, eOi⟩ := hag i hi1 (by omega)
  have eh : (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).ehat i t =
      (Protocol.readout W P N1 k).ehat i t := by
    simp only [SkeletonReadout.ehat, show i ≠ 0 by omega, ite_false, epi]
  rw [eOi, eh]
  rfl

/-- Step H (iv) at a stage `m ≥ 2` of the protocol of record once growth is known to last at least
the ramp time and at most `(1 + kTau εs) Λ_m/Γ_m`, and the stage at most `CS / σ_{m-2}`. -/
theorem core (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hLv : L.Valid) (hLD : L.Dominates W P)
    (hse : SmallEnough W L P ε εs)
    (hsf : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (m : ℕ) (hm : 2 ≤ m)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hramp : (Protocol.readout W P N1 k).tIn m + ((Protocol.readout W P N1 k).Gam P N1 k m)⁻¹ ≤
      (Protocol.readout W P N1 k).tA m)
    (hτ : (Protocol.readout W P N1 k).tA m - (Protocol.readout W P N1 k).tIn m ≤
      (1 + L.kTau * εs) * (SkeletonReadout.Lam P N1 k m / (Protocol.readout W P N1 k).Gam P N1 k m))
    (hlen8 : (Protocol.readout W P N1 k).tB m - (Protocol.readout W P N1 k).tIn m ≤
      W.CS / (Protocol.readout W P N1 k).sigma (m - 2)) :
    HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨hΓ, hΛ, hL, -, hL1, -, -⟩ :=
    rates_pos W L P ε εs N1 k (Protocol.readout W P N1 k) hse hsf (n + 2) hm hH
  have hσ2 : 0 < (Protocol.readout W P N1 k).sigma n := hH.1.sigma_pos n (by omega)
  have hGam := inputs_Gam W P N1 k n
  have hOne : (Protocol.readout W P N1 k).tOne (n + 2) =
      (Protocol.readout W P N1 k).tA (n + 2) + 1 / (Protocol.readout W P N1 k).Gam P N1
        k (n + 2) := by
    rw [← hGam]
    exact tOne W P N1 k (n + 1)
  have hB' : (Protocol.readout W P N1 k).tB (n + 2) =
      (Protocol.readout W P N1 k).tOne (n + 2) +
        (1 + 1 / SkeletonReadout.Lam P N1 k (n + 2)) / (Protocol.readout W P N1 k).Gam P N1
          k (n + 2) := by
    rw [← hGam]
    exact tB W P N1 k (n + 1)
  have hsucc := tIn_succ W P N1 k (n + 1)
  have hhor := inputs_horizon W P N1 k n
  have hCS : 0 < W.CS := zero_lt_one.trans hW.CS_gt
  have hhor0 : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).horizon := by
    rw [hhor]
    exact div_nonneg hCS.le hσ2.le
  obtain ⟨hinA, hAhor⟩ := tA_mem W P N1 k (n + 1) hhor0
  rw [hhor] at hAhor
  have hAOne : (Protocol.readout W P N1 k).tA (n + 2) <
      (Protocol.readout W P N1 k).tOne (n + 2) := by
    cas
  have hOneB : (Protocol.readout W P N1 k).tOne (n + 2) <
      (Protocol.readout W P N1 k).tB (n + 2) := by
    rw [hB']
    exact lt_add_of_pos_right _ (by positivity)
  have hlenB : (Protocol.readout W P N1 k).tB (n + 2) - (Protocol.readout W P N1 k).tIn (n + 2) =
      (Protocol.readout W P N1 k).tA (n + 2) - (Protocol.readout W P N1 k).tIn (n + 2) +
        (2 + (SkeletonReadout.Lam P N1 k (n + 2))⁻¹) / (Protocol.readout W P N1 k).Gam P N1
          k (n + 2) := by
    grind
  have hLdef : SkeletonReadout.L P N1 k (n + 2) = logGain P N1 k (n + 2) := rfl
  have hfacts :=
    hsf (n + 2) (Skeleton.StageAux.OldStrainErrorsCore.clockLaw W L P ε εs N1 k
        (Protocol.readout W P N1 k) (n + 2) hH)
  obtain ⟨-, -, hS3, -⟩ := hfacts
  obtain ⟨hs_pos, hs_le, -⟩ := hS3.1 (n + 2) hm le_rfl
  have hσ1 : 0 < (Protocol.readout W P N1 k).sigma (n + 1) := hH.1.sigma_pos (n + 1) (by omega)
  have hΛL : SkeletonReadout.Lam P N1 k (n + 2) = logGain P N1 k (n + 2) := by rfl
  have hΓdef : (Protocol.readout W P N1 k).Gam P N1 k (n + 2) =
      (Protocol.readout W P N1 k).sigma (n + 1) *
        Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 2)) := rfl
  have hsσ : (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) *
      (Protocol.readout W P N1 k).sigma (n + 1) =
      logGain P N1 k (n + 2) * (Protocol.readout W P N1 k).sigma n := by
    change stageTilt P (n + 2) (logGain P N1 k (n + 2))
        ((Protocol.readout W P N1 k).sigma (n + 2 - 2))
        ((Protocol.readout W P N1 k).sigma (n + 2 - 1)) *
          (Protocol.readout W P N1 k).sigma (n + 1) = _
    unfold stageTilt
    rw [ite_eq_right (by omega), show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega]
    field_simp
  have hτ' : (Protocol.readout W P N1 k).tA (n + 2) - (Protocol.readout W P N1 k).tIn (n + 2) ≤
      (1 + L.kTau * εs) * logGain P N1 k (n + 2) / (Protocol.readout W P N1 k).Gam P N1
        k (n + 2) := by
    grind
  have hreal : (Protocol.readout W P N1 k).tB (n + 2) - (Protocol.readout W P N1 k).tIn (n + 2) ≤
      (1 + L.kStageLen * εs) *
          (1 + 2 / SkeletonReadout.L P N1 k (n + 2) + (SkeletonReadout.L P N1 k (n + 2) ^ 2)⁻¹) /
        (Protocol.readout W P N1 k).sigma (n + 2 - 2) := by
    rw [hlenB, hLdef, hΛL, show n + 2 - 2 = n by omega]
    exact len_of_tau_upper hL hs_pos hs_le hse.epss_le_half hσ1 hσ2 hΓdef hsσ
      hLv.kTau_pos.le hτ' hLD.kStageLen_dom2
  refine ⟨?_, hAOne, hOneB, hsucc.symm, hΓ, hramp, hreal, ?_⟩
  · exact lt_of_lt_of_le (lt_add_of_pos_right _ (inv_pos.2 hΓ)) hramp
  · rw [show n + 2 - 2 = n by omega]
    exact hlen8

end HoldTimelineStatement

namespace HoldTimelineStatement

open Protocol in
/-- Step H (iv) at a stage `m ≥ 2` of the protocol of record, from the standing hypotheses, no
default, (H), the stage index, the hit of Step G in box form along the kick family, the closure and
the landing root. -/
theorem main (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hLv : L.Valid) (hLD : L.Dominates W P)
    (hP : P.Admissible)
    (hse : SmallEnough W L P ε εs)
    (hsf : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (m : ℕ) (hm : 2 ≤ m)
    (hND : Protocol.StageSetup.NoDefault (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) (m - 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      Readout.stageIndex (protocolData W.CS P N1 k) t = m - 1)
    (hHit : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) →
      GrowthHitBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m)
    (hcl : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m) :
    HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m := by
  obtain ⟨hΓ, hΛ, hL, hsin, hL1, hN1, hNm⟩ :=
    rates_pos W L P ε εs N1 k (Protocol.readout W P N1 k) hse hsf m hm hH
  have hσ2 : 0 < (Protocol.readout W P N1 k).sigma (m - 2) := hH.1.sigma_pos (m - 2) (by omega)
  have hCS : 0 < W.CS := zero_lt_one.trans hW.CS_gt
  have hmax : 0 ≤ (Protocol.readout W P N1 k).lamMax P N1 k m := by cas
  obtain ⟨htinA, hAhor, hhit, hbelow⟩ :=
    hitting W P N1 k hP hCS hN1 hm hNm hΓ hΛ hmax hσ2
    hND hidx
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨-, -, -, -, hr4, -, hfal⟩ := hroot
  have hGam := inputs_Gam W P N1 k n
  have hOne : (Protocol.readout W P N1 k).tOne (n + 2) =
      (Protocol.readout W P N1 k).tA (n + 2) + 1 / (Protocol.readout W P N1 k).Gam P N1
        k (n + 2) := by
    rw [← hGam]
    exact tOne W P N1 k (n + 1)
  have hB' : (Protocol.readout W P N1 k).tB (n + 2) =
      (Protocol.readout W P N1 k).tOne (n + 2) +
        (1 + 1 / SkeletonReadout.Lam P N1 k (n + 2)) / (Protocol.readout W P N1 k).Gam P N1
          k (n + 2) := by
    rw [← hGam]
    exact tB W P N1 k (n + 1)
  have hABlt : (Protocol.readout W P N1 k).tA (n + 2) < (Protocol.readout W P N1 k).tB (n + 2) := by
    rw [hB', hOne]
    have h1 : 0 < 1 / (Protocol.readout W P N1 k).Gam P N1 k (n + 2) := by positivity
    have h2 : 0 < (1 + 1 / SkeletonReadout.Lam P N1 k (n + 2)) / (Protocol.readout W P N1 k).Gam P
        N1 k (n + 2) := by
      positivity
    linarith
  have hAB : (Protocol.readout W P N1 k).tA (n + 2) ≤ (Protocol.readout W P N1 k).tB (n + 2) :=
    hABlt.le
  have hHR : hypH W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2) :=
    Skeleton.StageAux.HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (by omega) _
      (hidx _ ⟨le_rfl, lt_of_lt_of_le htinA hAB⟩)
      (Skeleton.StageAux.HypHTransport.one_le_tIn W L P ε εs N1 k hH) hH
  have hJ :
      BootBJ W (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2)))
      (n + 2) ((Protocol.readout W P N1 k).tA (n + 2)) := by
    rw [bootB_J_family]
    refine ⟨htinA.le, hAB, ?_⟩
    have : n + 2 - 2 = n := by omega
    rw [this] at hAhor ⊢
    linarith
  have hBR :
      BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 2)
        ((Protocol.readout W P N1 k).lam (n + 2)))
      (n + 2) ((Protocol.readout W P N1 k).tA (n + 2)) :=
    Skeleton.StageAux.HypHTransport.bootB_mono (hcl _ hr4.1).1 hAB
  have h1tin : 1 ≤ (Protocol.readout W P N1 k).tIn (n + 2) :=
    Skeleton.StageAux.HypHTransport.one_le_tIn W L P ε εs N1 k hH
  have hbootS : BootB W P ε N1 k (Protocol.readout W P N1 k) (n + 2)
      ((Protocol.readout W P N1 k).tB (n + 2)) :=
    bootB_of_family W P ε N1 k hm le_rfl hfal (hcl _ hr4.1).1
  have hctrlR :
      ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 2)
        ((Protocol.readout W P N1 k).lam (n + 2))).tIn (n + 2))
      ((Protocol.familyReadout W P N1 k (n + 2)
        ((Protocol.readout W P N1 k).lam (n + 2))).tA (n + 2)),
      (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))).psidot t =
        (Protocol.familyReadout W P N1 k (n + 2)
          ((Protocol.readout W P N1 k).lam (n + 2))).feedback P N1 k
          (n + 2 - 1) t := by
    intro t ht
    have htB : t < (Protocol.readout W P N1 k).tB (n + 2) := lt_of_le_of_lt ht.2 hABlt
    have hchart : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n + 2 - 1 →
        0 < ((Protocol.readout W P N1 k).zeta i t) 1 := by
      intro i hi1 him
      have h := ((hbootS.2 t ⟨ht.1, htB.le⟩).2.1 i hi1 (by omega)).2.2
      linarith [h]
    have hS := growth_control W P N1 k hP hN1 hm hΓ hΛ.le
      (show (protocolData W.CS P N1 k).H0.tin ≤ t from by
        rw [Skeleton.StageAux.Bridge.protocolData_tin]; exact h1tin.trans ht.1)
      ht.2 (hidx t ⟨ht.1, htB⟩) hchart
    rw [hfal.1 t ⟨ht.1, htB⟩,
        feedback_agree W P N1 k hfal (by omega) (by omega) ⟨ht.1, htB.le⟩]
    exact hS
  obtain ⟨hτ, -, hlen8, -, hramp⟩ := hHit _ hr4.1 hm hJ hHR hBR hctrlR
  exact core W L P ε εs N1 k hW hLv hLD hse hsf (n + 2) hm hH hramp hτ hlen8

end HoldTimelineStatement

open Protocol in
/-- Step H (iv) holds at every later stage under the standing hypotheses, (H), the protocol at stage
`m - 1` on `[t_in(m), t_b(m))`, the family facts and the landing conclusions. -/
theorem HoldTimelineStatement.proof : HoldTimelineStatement := by
  intro W L P ε εs N1 k hW hLv hLD hP _ _ _ _hεs hse _ hsf m hm hND _hHpast _hNDpast hH
      hidx _hG hHit _
    _ _ _ _ _ hcl hroot _ _ _ _
  exact StageAnalysis.HoldTimelineStatement.main W L P ε εs N1 k hW hLv hLD hP hse hsf m hm
      hND hH hidx hHit
    hcl hroot

end StageAnalysis

end AffineCore
