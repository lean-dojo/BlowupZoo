/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Framework.StageAux.HoldGeneric
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue

import AffineCore.Skeleton.Framework.StageAux.CloseInstances
public import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB
import AffineCore.Skeleton.Framework.StageAux.StepHiSlot
import AffineCore.Skeleton.Framework.StageAux.FamilyDict
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldStrainMass

/-!
# The selected kick: family readout facts at `lam`

At the selected kick `lam m` the family readout of stage `m` agrees with the readout itself on the
stage window (`familyAtLam`), so slopes, ramps, gradient sizes, `Gbelow`, the coefficients and
`calG` agree there (`atLam_*_eq`). `SelectedAt d m` collects what the closing argument knows at the
selected kick: `lam ∈ [0, lamMax]`, `hypH` and the bootstrap `BootB` for both readouts, the growth
control, the hit of the target and the time bounds of the stage. `selectedAt_of` builds it from
`LiveAt`, `LowerAt` and `familyAtLam`.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseInstancesC

open Leaves StageAnalysis

/-- At the selected kick, the family readout and the readout have the same slope for layers
`1 ≤ j ≤ m` on the stage window. -/
theorem atLam_slope_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).slope j t =
      (Protocol.readout W P N1 k).slope j t := by
  unfold SkeletonReadout.slope
  rw [FamilyAtLam.atLam_Theta_eq h ht hj hjm, FamilyAtLam.atLam_Omega_eq h ht hj hjm]

/-- The ramps of the family readout and of the readout agree for every kick, since the ramps do not
depend on the trajectory. -/
theorem atLam_ramp_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (l : ℝ)
    (i : ℕ) (t : ℝ) :
    (Protocol.familyReadout W P N1 k m l).ramp P N1 k i t =
      (Protocol.readout W P N1 k).ramp P N1 k i t := by rfl

/-- At the selected kick, `Gbelow` of the family readout and of the readout agree on the stage
window. -/
private theorem atLam_Gbelow_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hjm : j ≤ m + 1) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Gbelow P N1 k j t =
      (Protocol.readout W P N1 k).Gbelow P N1 k j t := by
  unfold SkeletonReadout.Gbelow
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := by have := Finset.mem_range.1 hi; omega
  rw [atLam_ramp_eq, FamilyAtLam.atLam_Aamp_eq h ht him,
      StageAnalysis.HoldStrainMassStatement.atLam_ehat_eq h ht him]

/-- At the selected kick, the coefficients `acoef` of the two readouts agree on the stage window. -/
theorem atLam_acoef_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).acoef P N1 k j t =
      (Protocol.readout W P N1 k).acoef P N1 k j t := by
  unfold SkeletonReadout.acoef
  rw [FamilyAtLam.atLam_zeta_eq h ht hj hjm, atLam_Gbelow_eq h ht (by omega)]

/-- At the selected kick, the coefficients `bcoef` of the two readouts agree on the stage window. -/
theorem atLam_bcoef_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).bcoef P N1 j t =
      (Protocol.readout W P N1 k).bcoef P N1 j t := by
  unfold SkeletonReadout.bcoef
  rw [FamilyAtLam.atLam_zeta_eq h ht hj hjm]

/-- At the selected kick, the growth rates `calG` of the two readouts agree on the stage window. -/
theorem atLam_calG_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).calG P N1 k j t =
      (Protocol.readout W P N1 k).calG P N1 k j t := by
  unfold SkeletonReadout.calG
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := by have := Finset.mem_range.1 hi; omega
  rw [atLam_ramp_eq, FamilyAtLam.atLam_Aamp_eq h ht him,
      FamilyAtLam.atLam_thetaPair_eq h ht him hjm]

/-- Facts at the selected kick of stage `m`: `lam ∈ [0, lamMax]`, `hypH` and `BootB` for the family
readout, `BootB` for the readout, the control equals the feedback of layer `m - 1` on the growth
window, the amplitude hits `N^{β - 1}` first at `tA`, the hit time and stage length bounds, and the
ordering of the stage times. -/
structure SelectedAt (d : LeafData) (m : ℕ) : Prop where

  /-- The selected kick lies in the closed admissible interval `[0,lamMax]`. -/
  lam_mem : (Protocol.readout d.W d.P d.N1 d.k).lam m ∈
    Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k m)

  /-- The family readout at the selected kick satisfies hypothesis (H) at stage `m`. -/
  hypH_fam : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k
    (Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)) m

  /-- On `[tIn m,tB m]`, the selected family readout satisfies the stage-local bootstrap
  `BootBJ`. -/
  bootBJ :
    ∀ t' ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
    ((Protocol.readout d.W d.P d.N1 d.k).tB m),
    BootBJ d.W (Protocol.familyReadout d.W d.P d.N1 d.k m
      ((Protocol.readout d.W d.P d.N1 d.k).lam m)) m t'

  /-- At every time no later than `tB m`, the selected family readout satisfies the global
  bootstrap `BootB`. -/
  bootB_fam : ∀ t' : ℝ, t' ≤ (Protocol.readout d.W d.P d.N1 d.k).tB m →
    BootB d.W d.P d.eps d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)) m t'

  /-- At every time no later than `tB m`, the protocol readout satisfies the global bootstrap
  `BootB`. -/
  bootB_sel : ∀ t' : ℝ, t' ≤ (Protocol.readout d.W d.P d.N1 d.k).tB m →
    BootB d.W d.P d.eps d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m t'

  /-- On the closed growth interval, the protocol angle rate equals the feedback of layer `m-1`. -/
  control_sel :
    ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
    ((Protocol.readout d.W d.P d.N1 d.k).tA m),
    (Protocol.readout d.W d.P d.N1 d.k).psidot t =
      (Protocol.readout d.W d.P d.N1 d.k).feedback d.P d.N1 d.k (m - 1) t

  /-- On the closed growth interval, the selected family angle rate equals its feedback of layer
  `m-1`. -/
  control_fam :
    ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
    ((Protocol.readout d.W d.P d.N1 d.k).tA m),
    (Protocol.familyReadout d.W d.P d.N1 d.k m
      ((Protocol.readout d.W d.P d.N1 d.k).lam m)).psidot t =
      (Protocol.familyReadout d.W d.P d.N1 d.k m
        ((Protocol.readout d.W d.P d.N1 d.k).lam m)).feedback
        d.P d.N1 d.k (m - 1) t

  /-- The family amplitude first hits `N_m^(-1+beta)` at `tA m`, staying strictly below it on
  `[tIn m,tA m)`. -/
  hit_fam :
    (Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)).Pamp m
      ((Protocol.readout d.W d.P d.N1 d.k).tA m) = N d.P d.N1 m ^ (-1 + beta) ∧
    ∀ t ∈ Ico ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
      ((Protocol.readout d.W d.P d.N1 d.k).tA m),
      (Protocol.familyReadout d.W d.P d.N1 d.k m
        ((Protocol.readout d.W d.P d.N1 d.k).lam m)).Pamp m t <
        N d.P d.N1 m ^ (-1 + beta)

  /-- The family amplitude increases strictly through the growth hit; its duration has the
  relative `logGain/Gam` window, positive rate and stage-length bounds. -/
  hitG :
    StrictMonoOn
    ((Protocol.familyReadout d.W d.P d.N1 d.k m ((Protocol.readout d.W d.P d.N1 d.k).lam m)).Pamp m)
      (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn m) ((Protocol.readout d.W d.P d.N1 d.k).tA m)) ∧
    (Window.relTol (d.L.kTau * d.epsS)).MemScaled
      (logGain d.P d.N1 d.k m / (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m)
      ((Protocol.readout d.W d.P d.N1 d.k).tA m - (Protocol.readout d.W d.P d.N1 d.k).tIn m) ∧
    0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m ∧
    (Protocol.readout d.W d.P d.N1 d.k).tIn m +
      ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m)⁻¹ ≤
      (Protocol.readout d.W d.P d.N1 d.k).tA m ∧
    (Protocol.readout d.W d.P d.N1 d.k).tA m - (Protocol.readout d.W d.P d.N1 d.k).tIn m +
        (2 + (SkeletonReadout.Lam d.P d.N1 d.k m)⁻¹) / (Protocol.readout d.W d.P d.N1 d.k).Gam
          d.P d.N1 d.k m ≤
      (1 + d.L.kStageLen * d.epsS) *
        (1 + 2 / logGain d.P d.N1 d.k m + 1 / logGain d.P d.N1 d.k m ^ 2) /
        (Protocol.readout d.W d.P d.N1 d.k).sigma (m - 2)

  /-- The hit duration and subsequent time allowances fit in `CS/sigma_(m-2)`, with positive
  `Gam` and at least one inverse-rate unit before the hit. -/
  hitBox : (Protocol.readout d.W d.P d.N1 d.k).tA m - (Protocol.readout d.W d.P d.N1 d.k).tIn m ≤
      (1 + d.L.kTau * d.epsS) *
        (SkeletonReadout.Lam d.P d.N1 d.k m /
          (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m) ∧
    (1 + d.L.kTau * d.epsS) *
      (SkeletonReadout.Lam d.P d.N1 d.k m /
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m) +
        ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m)⁻¹ +
        (1 + (SkeletonReadout.Lam d.P d.N1 d.k m)⁻¹) *
          ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m)⁻¹ ≤
      d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (m - 2) ∧
    (Protocol.readout d.W d.P d.N1 d.k).tB m - (Protocol.readout d.W d.P d.N1 d.k).tIn m ≤
      d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (m - 2) ∧
    0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m ∧
    (Protocol.readout d.W d.P d.N1 d.k).tIn m +
    ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k m)⁻¹ ≤
    (Protocol.readout d.W d.P d.N1 d.k).tA m

  /-- The selected stage times satisfy the strict order `tIn m < tA m < tOne m < tB m`. -/
  times : (Protocol.readout d.W d.P d.N1 d.k).tIn m < (Protocol.readout d.W d.P d.N1 d.k).tA m ∧
    (Protocol.readout d.W d.P d.N1 d.k).tA m < (Protocol.readout d.W d.P d.N1 d.k).tOne m ∧
    (Protocol.readout d.W d.P d.N1 d.k).tOne m < (Protocol.readout d.W d.P d.N1 d.k).tB m

/-- For leaf data in standing with the time facts, every stage `2 ≤ m ≤ j + 1` lasts at most
`CS / σ_{m-2}`. -/
theorem stageLen_at (d : LeafData) (hst : GenStanding d)
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1))
    {m : ℕ} (hm : 2 ≤ m) (hmj : m ≤ d.j + 1) :
    (Protocol.readout d.W d.P d.N1 d.k).tB m - (Protocol.readout d.W d.P d.N1 d.k).tIn m ≤
      d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (m - 2) := by
  have hC : d.C.lenStage = d.W.CS := by rw [hst.hCdef]; rfl
  rcases Nat.lt_or_ge m (d.j + 1) with hlt | hge
  · have h := hst.hH.stage_len m hm hlt
    rwa [hC] at h
  · have : m = d.j + 1 := le_antisymm hmj hge
    subst this
    have h := hT.stage_len_new
    rwa [hC] at h

/-- With positive rates `Γ`, `Λ` and `N₁ ≠ 0`, the inputs of stage `n + 1` are regular. -/
private theorem regularInputs_of_rates (d : LeafData) (hst : GenStanding d) (n : ℕ)
    (hΓ : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (n + 2))
    (hΛ : 0 < SkeletonReadout.Lam d.P d.N1 d.k (n + 2)) (hN1 : d.N1 ≠ 0) :
    (Protocol.Readout.stageSetup
      (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).RegularInputs
    (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
    (Protocol.protocolData d.W.CS d.P d.N1 d.k).th := by
  have hGam := StageAnalysis.HoldTimelineStatement.inputs_Gam d.W d.P d.N1 d.k n
  have hLam := StageAnalysis.HoldTimelineStatement.inputs_Lam d.W d.P d.N1 d.k n
  refine ReadoutAlong.regularInputs_protocolData d.W hst.hP d.N1 d.k (n + 1)
      (StageAnalysis.HoldTimelineStatement.N_ne_zero d.P hN1) ?_ ?_ ?_
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).Gam
    rw [hGam]
    exact hΓ.le
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).Lam
    rw [hLam]
    exact hΛ.le
  · change 0 ≤
        (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).blendLen /
        (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).Gam
    rw [hGam]
    exact div_nonneg zero_le_one hΓ.le

/-- With a positive steering rate and a positive tilt sine, the kick range of stage `n + 1` is
nonnegative. -/
private theorem lamMax_nonneg_of_rates (d : LeafData) (hst : GenStanding d) (n : ℕ)
    (hΛ : 0 < SkeletonReadout.Lam d.P d.N1 d.k (n + 2))
    (hsin : 0 < Real.sin ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (n + 2))) :
    0 ≤
    (Protocol.Readout.stageSetup
      (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).inp.lamMax := by
  change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).lamMax
  rw [StageAnalysis.HoldTimelineStatement.inputs_lamMax]
  change 0 ≤ steerRange d.P (n + 2) (logGain d.P d.N1 d.k (n + 2))
      ((Protocol.readout d.W d.P d.N1 d.k).sigma (n + 2 - 2))
    ((Protocol.readout d.W d.P d.N1 d.k).sigma (n + 2 - 1))
  unfold steerRange
  rw [ite_eq_right (by omega)]
  have := hst.hP.cLam_pos
  exact (mul_pos (mul_pos this hΛ) hsin).le

/-- Once `N_{n+2} > 1`, the growth amplitude of stage `n + 1` starts below its target. -/
private theorem growthAmp_tin_lt_target (d : LeafData) (n : ℕ) (hNm : 1 < N d.P d.N1 (n + 2)) :
    (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).growthAmp
    (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
    (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).tin <
      (Protocol.Readout.stageSetup
        (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).inp.target := by
  rw [StageAnalysis.HoldTimelineStatement.growthAmp_tin]
  change -thetaSeed d.P d.N1 d.k (n + 2) < N d.P d.N1 (n + 2) ^ (beta - 1)
  unfold thetaSeed
  rw [neg_neg]
  refine Real.rpow_lt_rpow_of_exponent_lt hNm ?_
  unfold seedSlack beta
  linarith

/-- On `[tIn, tA]` of stage `n + 2`, the family amplitude at the selected kick is the growth
amplitude of the stage setup `n + 1`. -/
private theorem selectedAt_Pamp_eq (d : LeafData) (n : ℕ)
    (H : (Protocol.Readout.stageSetup
        (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).RegularInputs
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).th)
    (hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)))
    (hmax : 0 ≤
      (Protocol.Readout.stageSetup
        (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).inp.lamMax)
    (haB : (Protocol.readout d.W d.P d.N1 d.k).tA (n + 2) ≤
      (Protocol.readout d.W d.P d.N1 d.k).tB (n + 2)) :
    ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2))
    ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2)),
    (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
      ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).Pamp (n + 2) t =
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).growthAmp
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th t := by
  have hlamS := RunGlue.selected_lam_mem (pr := (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr)
      (th := (Protocol.protocolData d.W.CS d.P d.N1 d.k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)) hmax
  have hta_tb : (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).ta
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).tb
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th := by
    have h := haB
    rw [Bridge.readout_tA_succ, Bridge.readout_tB_succ] at h
    exact h
  have hfam := StepHiSlot.family_eq_virtualGrowth H hnd hlamS hta_tb
  have htB : (Protocol.readout d.W d.P d.N1 d.k).tB (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) := by
    rw [Bridge.readout_tB_succ]
    rfl
  have htBIn : (Protocol.readout d.W d.P d.N1 d.k).tB (n + 1) =
      (Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2) :=
    Bridge.readout_tB_eq_tIn_succ d.W d.P d.N1 d.k n
  have htB2 : (Protocol.readout d.W d.P d.N1 d.k).tB (n + 2) =
      Protocol.Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) :=
    Bridge.readout_tB_succ d.W d.P d.N1 d.k (n + 1)
  have hl : (Protocol.readout d.W d.P d.N1 d.k).lam (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).lam
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th :=
        Bridge.readout_lam_succ d.W d.P d.N1 d.k (n + 1)
  intro t ht
  have hw : Protocol.Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) := by
    refine ⟨?_, ?_⟩
    · rw [← htB, htBIn]; exact ht.1
    · rw [← htB2]; exact ht.2.trans haB
  have hT :
      (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).Theta (n + 2) t = _ :=
    Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k _ hw (Fin.last (n + 1))
  unfold SkeletonReadout.Pamp
  rw [hT, hl]
  have ht' :
      t ∈
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).ta
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ] at ht
    exact ht
  rw [hfam ht']
  rfl

/-- `SelectedAt d m` from `LiveAt`, `LowerAt`, `FamilyAtLam` and the stage length bound. -/
theorem selectedAt_of (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 2 ≤ m) (hmj : m ≤ d.j + 1)
    (lv : CloseInstancesB.LiveAt d m) (lo : CloseInstances.LowerAt d m)
    (hfal : FamilyAtLam d.W d.P d.N1 d.k m)
    (hlen : (Protocol.readout d.W d.P d.N1 d.k).tB m - (Protocol.readout d.W d.P d.N1 d.k).tIn m ≤
      d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (m - 2)) :
    SelectedAt d m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hnd : Protocol.StageSetup.NoDefault (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)) := by
    have h := lv.noDefault
    rwa [show n + 2 - 1 = n + 1 from rfl] at h
  have hH := lv.hyp
  obtain ⟨hΓ, hΛ, -, hsin, -, hN1, hNm⟩ :=
    StageAnalysis.HoldTimelineStatement.rates_pos d.W d.L d.P d.eps d.epsS d.N1 d.k
    (Protocol.readout d.W d.P d.N1 d.k) hst.hsmall hst.hschedF (n + 2) (by omega) hH
  have hGam := StageAnalysis.HoldTimelineStatement.inputs_Gam d.W d.P d.N1 d.k n
  have H := regularInputs_of_rates d hst n hΓ hΛ hN1
  have htB : (Protocol.readout d.W d.P d.N1 d.k).tB (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) := by
    rw [Bridge.readout_tB_succ]
    rfl
  have htBIn : (Protocol.readout d.W d.P d.N1 d.k).tB (n + 1) =
      (Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2) :=
    Bridge.readout_tB_eq_tIn_succ d.W d.P d.N1 d.k n
  have htB2 : (Protocol.readout d.W d.P d.N1 d.k).tB (n + 2) =
      Protocol.Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) :=
    Bridge.readout_tB_succ d.W d.P d.N1 d.k (n + 1)
  have hAOne : (Protocol.readout d.W d.P d.N1 d.k).tA (n + 2) <
      (Protocol.readout d.W d.P d.N1 d.k).tOne (n + 2) := by
    rw [StageAnalysis.HoldTimelineStatement.tOne d.W d.P d.N1 d.k (n + 1), hGam]
    exact lt_add_of_pos_right _ (by positivity)
  have hOneB : (Protocol.readout d.W d.P d.N1 d.k).tOne (n + 2) <
      (Protocol.readout d.W d.P d.N1 d.k).tB (n + 2) := by
    rw [StageAnalysis.HoldTimelineStatement.tB d.W d.P d.N1 d.k (n + 1), hGam]
    have : 0 < steerRate d.P (n + 1 + 1) (logGain d.P d.N1 d.k (n + 1 + 1)) := hΛ
    exact lt_add_of_pos_right _ (by positivity)
  have haB : (Protocol.readout d.W d.P d.N1 d.k).tA (n + 2) ≤
      (Protocol.readout d.W d.P d.N1 d.k).tB (n + 2) :=
    (hAOne.trans hOneB).le
  have hab : (Protocol.readout d.W d.P d.N1 d.k).tB (n + 1) ≤
      (Protocol.readout d.W d.P d.N1 d.k).tA (n + 2) := by
    rw [htB]
    exact (HoldGeneric.ta_mem hnd).1
  have hinA : (Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2) ≤
      (Protocol.readout d.W d.P d.N1 d.k).tA (n + 2) := by
    rw [← htBIn]; exact hab
  have hl : (Protocol.readout d.W d.P d.N1 d.k).lam (n + 2) =
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).lam
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th :=
        Bridge.readout_lam_succ d.W d.P d.N1 d.k (n + 1)
  have hmax := lamMax_nonneg_of_rates d hst n hΛ hsin
  have hlamS := RunGlue.selected_lam_mem (pr := (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr)
      (th := (Protocol.protocolData d.W.CS d.P d.N1 d.k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)) hmax
  have hlamR : (Protocol.readout d.W d.P d.N1 d.k).lam (n + 2) ∈
      Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (n + 2)) := by
    rw [hl, ← StageAnalysis.HoldTimelineStatement.inputs_lamMax]
    exact hlamS
  obtain ⟨hboot, -, -⟩ := lo.clos _ hlamR
  have h1tin : 1 ≤ (Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2) :=
    HypHTransport.one_le_tIn d.W d.L d.P d.eps d.epsS d.N1 d.k hH
  have hidxT : Protocol.Readout.stageIndex (Protocol.protocolData d.W.CS d.P d.N1 d.k)
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2)) = n + 2 - 1 :=
    lv.hidx0 _ ⟨le_rfl, by rw [← htBIn]; exact lt_of_le_of_lt hab (hAOne.trans hOneB)⟩
  have hHfam := HypHTransport.hypH_familyReadout_of_readout d.W d.L d.P d.eps d.epsS d.N1 d.k
      (m := n + 2) (by omega)
    ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2)) hidxT h1tin hH
  have hbootF : ∀ t' : ℝ, t' ≤ (Protocol.readout d.W d.P d.N1 d.k).tB (n + 2) →
      BootB d.W d.P d.eps d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
          ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))) (n + 2) t' :=
    fun t' ht' ↦ ⟨fun t ht ↦ hboot.1 t ⟨ht.1, ht.2.trans ht'⟩, fun t ht ↦
      hboot.2 t ⟨ht.1, ht.2.trans ht'⟩⟩
  have hJ :
      ∀ t' ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2))
      ((Protocol.readout d.W d.P d.N1 d.k).tB (n + 2)),
      BootBJ d.W (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2)))
        (n + 2) t' := by
    intro t' ht'
    refine ⟨ht'.1, ht'.2, ?_⟩
    change t' - (Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2) ≤
        d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (n + 2 - 2)
    linarith [ht'.2, hlen]
  have hsign :
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tB (n + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2)),
      ∀ i : Fin (n + 2), i.val < n →
        0 <
          (Readings.zeta (Protocol.Readout.stageOut
            (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).P
          ((Protocol.Readout.stageOut (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).traj t)
            i) 1 := by
    intro t ht i hi
    have hw : Protocol.Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) ≤ t ∧
        t ≤ Protocol.Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) :=
      ⟨htB.ge.trans ht.1, by rw [← htB2]; exact ht.2.trans haB⟩
    obtain ⟨-, hmid, -⟩ := hboot.2 t
      ⟨(show (Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2) ≤ t from by rw [← htBIn]; exact ht.1),
        ht.2.trans haB⟩
    obtain ⟨-, -, hfloor⟩ := hmid (i.val + 1) (by omega) (by omega)
    rw [hl, Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k _ hw i] at hfloor
    exact (by norm_num : (0 : ℝ) < 1 / 16).trans hfloor
  have h0 : (Protocol.protocolData d.W.CS d.P d.N1 d.k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1) := by
    rw [Bridge.protocolData_tin, ← Bridge.readout_tIn_one d.W d.P d.N1 d.k,
        ← Bridge.readout_tIn_succ d.W d.P d.N1 d.k (n + 1)]
    exact HoldGeneric.tIn_one_le_of_times hH.1.times (n + 1) le_rfl
  have hidxH :
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tB (n + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData d.W.CS d.P d.N1 d.k) t = n + 1 := by
    intro t ht
    have h := lv.hidx0 t ⟨by rw [← htBIn]; exact ht.1, lt_of_le_of_lt ht.2 (hAOne.trans hOneB)⟩
    rwa [show n + 2 - 1 = n + 1 from rfl] at h
  have hhold := HoldGeneric.hold_pointwise d.W d.P d.N1 d.k n H hnd h0 hidxH hH.1.land_zeta1
    hH.1.land_Omega hsign
  have hcontrol :
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2)),
      (Protocol.readout d.W d.P d.N1 d.k).psidot t =
        (Protocol.readout d.W d.P d.N1 d.k).feedback d.P d.N1 d.k (n + 2 - 1) t := by
    intro t ht
    rw [show n + 2 - 1 = n + 1 from rfl]
    exact (hhold t ⟨by rw [htBIn]; exact ht.1, ht.2⟩).1
  have hcontrolF :
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2)),
      (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).psidot t =
        (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
          ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).feedback
          d.P d.N1 d.k (n + 2 - 1) t := by
    intro t ht
    have htw : t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2))
        ((Protocol.readout d.W d.P d.N1 d.k).tB (n + 2)) :=
      ⟨ht.1, ht.2.trans haB⟩
    rw [FamilyAtLam.atLam_psidot_eq hfal ⟨ht.1, lt_of_le_of_lt ht.2 (hAOne.trans hOneB)⟩,
      show n + 2 - 1 = n + 1 from rfl,
        StageAnalysis.HoldTimelineStatement.feedback_agree _ _ _ _ hfal (by omega) (by omega) htw]
    exact (hhold t ⟨by rw [htBIn]; exact ht.1, ht.2⟩).1
  have hseed := growthAmp_tin_lt_target d n hNm
  obtain ⟨hta_mem, hhit, hbelow⟩ := RunGlue.growthAmp_hits H hnd hseed
  have hPamp := selectedAt_Pamp_eq d n H hnd hmax haB
  have htarget :
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).inp.target =
      N d.P d.N1 (n + 2) ^ (-1 + beta) := by
    change N d.P d.N1 (n + 2) ^ (beta - 1) = _
    rw [show beta - 1 = -1 + beta by ring]
  have hhitR :
      (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).Pamp (n + 2)
      ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2)) = N d.P d.N1 (n + 2) ^ (-1 + beta) := by
    rw [hPamp _ ⟨hinA, le_rfl⟩, ← htarget]
    exact hhit
  have hbelowR :
      ∀ t ∈ Ico ((Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2))
      ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2)),
      (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).Pamp (n + 2) t <
        N d.P d.N1 (n + 2) ^ (-1 + beta) := by
    intro t ht
    rw [hPamp t ⟨ht.1, ht.2.le⟩, ← htarget]
    exact hbelow t (by rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ] at ht; exact ht)
  have htinA : (Protocol.readout d.W d.P d.N1 d.k).tIn (n + 2) <
      (Protocol.readout d.W d.P d.N1 d.k).tA (n + 2) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ]
    exact hta_mem.1
  obtain ⟨-, -, -, -, htight⟩ := lo.stepG _ hlamR ((Protocol.readout d.W d.P d.N1 d.k).tA (n + 2))
  obtain ⟨-, -, -, -, -, hGhit⟩ := htight
  have hitG := hGhit (by omega) (hJ _ ⟨hinA, haB⟩) hHfam (hbootF _ haB) hhitR hbelowR
  have hitBox := lo.stepGhitbox _ hlamR (by omega) (hJ _ ⟨hinA, haB⟩) hHfam (hbootF _ haB) hcontrolF
  exact
    { lam_mem := hlamR
      hypH_fam := hHfam
      bootBJ := hJ
      bootB_fam := hbootF
      bootB_sel := fun t' ht' ↦
          (FamilyAtLam.atLam_bootB hfal (by omega) d.eps ht').1 (hbootF t' ht')
      control_sel := hcontrol
      control_fam := hcontrolF
      hit_fam := ⟨hhitR, hbelowR⟩
      hitG := hitG
      hitBox := hitBox
      times := ⟨htinA, hAOne, hOneB⟩ }

/-- For leaf data in standing, the inputs of every stage `m - 1` with `2 ≤ m ≤ j + 1` are
regular. -/
theorem regularInputs_at (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 2 ≤ m)
    (hmj : m ≤ d.j + 1) :
    (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) (m - 1)).RegularInputs
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl]
  obtain ⟨hΓ, hΛ, -, -, -, hN1, -⟩ :=
    StageAnalysis.HoldTimelineStatement.rates_pos d.W d.L d.P d.eps d.epsS d.N1 d.k
    (Protocol.readout d.W d.P d.N1 d.k) hst.hsmall hst.hschedF (n + 2) (by omega)
      (CloseInstances.hypH_at d hst hm hmj)
  have hGam := StageAnalysis.HoldTimelineStatement.inputs_Gam d.W d.P d.N1 d.k n
  have hLam := StageAnalysis.HoldTimelineStatement.inputs_Lam d.W d.P d.N1 d.k n
  refine ReadoutAlong.regularInputs_protocolData d.W hst.hP d.N1 d.k (n + 1)
      (StageAnalysis.HoldTimelineStatement.N_ne_zero d.P hN1) ?_ ?_ ?_
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).Gam
    rw [hGam]
    exact hΓ.le
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).Lam
    rw [hLam]
    exact hΛ.le
  · change 0 ≤
        (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).blendLen /
      (Protocol.Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) (n + 1)).Gam
    rw [hGam]
    exact div_nonneg zero_le_one hΓ.le

/-- At the top stage `j + 1`, from the closed statements, the stage conclusions, the time facts
and the stage index at `tIn (j + 1)`: `2 ≤ j + 1`, and `LiveAt`, `LowerAt`, `UpperAt`,
`FamilyAtLam` and `SelectedAt` hold at `j + 1`. -/
theorem instances_top (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1))
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1) :
    2 ≤ d.j + 1 ∧ CloseInstancesB.LiveAt d (d.j + 1) ∧ CloseInstances.LowerAt d (d.j + 1) ∧
      CloseInstancesB.UpperAt d (d.j + 1) ∧ FamilyAtLam d.W d.P d.N1 d.k (d.j + 1) ∧
      SelectedAt d (d.j + 1) := by
  have hm : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  have lv := CloseInstancesB.liveAt_top d hst hC hidxB
  have lo := CloseInstances.lowerAt_top' d hst hC hCS
  have up := CloseInstancesB.upperAt_of d hst hCS hm lv lo
  have hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1) := up.root.2.2.2.2.2.2
  exact ⟨hm, lv, lo, up, hfal,
    selectedAt_of d hst hm le_rfl lv lo hfal (stageLen_at d hst hT hm le_rfl)⟩

end CloseInstancesC
end StageAux
end Skeleton
end AffineCore
