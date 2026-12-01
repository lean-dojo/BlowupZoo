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

public import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates

/-!
# Rates along the family readouts

On the window `[tIn n, tB n]` of stage `n`, the family readout with kick `l` reads the run of the
stage field with that kick: its covectors, tilts, unit covectors, angles between layers and strain
sums `SigmaK` are those of the run. Along a solution these give the rate identities of Lemma 4.1:
`rho` of each layer has derivative `rhoDotExpr`, the relative tilt `vartheta` has derivative
`SigmaK (c + 1) - SigmaK (c + 2)`, and the first covector keeps its length, which stays `1`.
-/

public section

noncomputable section

open Set
open scoped ContDiff


namespace AffineCore.Skeleton.StageAux.ReadoutRates

open ReadoutAlong

/-- On the window of stage `n`, the covector of layer `j + 1` in the family readout is the covector
of layer `j` of the run with kick `l`. -/
theorem zeta_state_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) {n : ℕ}
    {t : ℝ}
    (ht : t ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n))) (j : Fin (n + 1)) :
    (Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) t =
      Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j := by
  rw [Bridge.familyReadout_zeta_eq W P N1 k l ht j]
  rfl

/-- On the window of stage `n`, the tilt of layer `j + 1` in the family readout is the arcsine of
the horizontal unit covector of the run. -/
theorem phi_state_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ) {n : ℕ}
    {t : ℝ}
    (ht : t ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n))) (j : Fin (n + 1)) :
    (Protocol.familyReadout W P N1 k (n + 1) l).phi (j.val + 1) t =
      Real.arcsin
        ((Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j)
        0) := by
  rw [Bridge.familyReadout_phi_eq W P N1 k l ht j]
  rfl

/-- Along a solution of the stage field with kick `l`, the covectors of the family readout do not
vanish on the window. -/
theorem zeta_ne_zero (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ} (l : ℝ)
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
    (j : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n))) :
    (Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) s ≠ 0 := by
  rw [Bridge.familyReadout_zeta_eq W P N1 k l hs j]
  have hU := (hsol.mem s hs) j
  have hth : (0 : ℝ) ≤ (Protocol.protocolData W.CS P N1 k).th.lenLo :=
    (thresholds_protocolData W.CS P N1 k).len
  exact norm_pos_iff.1 (lt_of_le_of_lt hth hU.2.1)

/-- The step profile of the protocol instance is the design step `eta`. -/
private theorem pr_eta_eq (CS : ℝ) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.protocolData CS P N1 k).pr.eta = P.eta := by rfl

/-- The ramp of layer `a` in stage `n` is the readout ramp of layer `a + 1`. -/
private theorem ramp_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (l : ℝ)
    (a : Fin (n + 1)) (s : ℝ) :
    Readings.ramp (Protocol.protocolData W.CS P N1 k).pr.eta
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P s a =
      (Protocol.familyReadout W P N1 k (n + 1) l).ramp P N1 k (a.val + 1) s := by
  rw [pr_eta_eq]
  have h := ReadoutDict.readout_ramp_succ W P N1 k n a s
  exact h.symm

/-- For an upward covector, the unit covector of the run is `unitAt` of the readout tilt. -/
private theorem ehat_state_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (a : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)))
    (h2 : 0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (a.val + 1) s 1) :
    Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) a =
      Mat2.unitAt ((Protocol.familyReadout W P N1 k (n + 1) l).phi (a.val + 1) s) := by
  have hz := zeta_state_eq W P N1 k l hs a
  unfold Readings.ehat
  rw [← hz]
  exact (ReadoutDict.unitAt_arcsin_unitVec h2).symm

/-- For upward covectors, the inner product of two unit covectors of the run is the cosine of the
readout angle between the layers. -/
private theorem inner_ehat_ehat (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (a c : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)))
    (ha : 0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (a.val + 1) s 1)
    (hc : 0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (c.val + 1) s 1) :
    inner ℝ (Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) a)
      (Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) c) =
      Real.cos ((Protocol.familyReadout W P N1 k (n + 1) l).thetaPair
        (a.val + 1) (c.val + 1) s) := by
  rw [ehat_state_eq W P N1 k l a hs ha, ehat_state_eq W P N1 k l c hs hc,
    inner_unitAt_unitAt_eq_cos, AffineCore.StageAnalysis.TiltRatesStatement.thetaPair_eq _
      (by omega) (by omega),
    ← Real.cos_neg]
  congr 1
  ring

/-- For upward covectors, `⟨perp ehat a, ehat c⟩` of the run is minus the sine of the readout
angle. -/
theorem inner_perp_ehat_ehat (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (a c : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)))
    (ha : 0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (a.val + 1) s 1)
    (hc : 0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (c.val + 1) s 1) :
    inner ℝ
      (Mat2.perp (Readings.ehat
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) a))
      (Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) c) =
      -Real.sin ((Protocol.familyReadout W P N1 k (n + 1) l).thetaPair
        (a.val + 1) (c.val + 1) s) := by
  rw [ehat_state_eq W P N1 k l a hs ha, ehat_state_eq W P N1 k l c hs hc,
    inner_perp_unitAt_unitAt_eq_sin, AffineCore.StageAnalysis.TiltRatesStatement.thetaPair_eq _
      (by omega) (by omega),
    ← Real.sin_neg]
  congr 1
  ring

/-- For upward covectors, the strain sum of the run on layer `c` is the readout strain sum `SigmaK`
on layer `c + 1`. -/
private theorem SigmaIdx_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (c : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)))
    (hch : ∀ a : Fin (n + 1), 0 <
      (Protocol.familyReadout W P N1 k (n + 1) l).zeta (a.val + 1) s 1) :
    Readings.SigmaIdx (Protocol.protocolData W.CS P N1 k).pr.eta
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P s
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) c =
      (Protocol.familyReadout W P N1 k (n + 1) l).SigmaK P N1 k (c.val + 1) s := by
  unfold Readings.SigmaIdx SkeletonReadout.SigmaK
  rw [← ReadoutDict.sum_fin_ite_succ_lt_eq_sum_Ico (N := n + 1) (jn := c.val + 1) (by omega)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hguard : (a < c) = (a.val + 1 < c.val + 1) := by norm_num
  simp only [hguard]
  split_ifs
  · rw [ramp_eq W P N1 k n l a s, Bridge.familyReadout_Omega_eq W P N1 k l hs a,
      inner_perp_ehat_ehat W P N1 k l a c hs (hch a) (hch c), neg_sq]
  · rfl

/-- Along a solution with upward covectors, `rho = log ‖zeta‖` of layer `c + 1` has derivative
`rhoDotExpr` inside the window. -/
theorem hasDerivAt_rho (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (c : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ (Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)))
    (hch : ∀ a : Fin (n + 1), 0 <
      (Protocol.familyReadout W P N1 k (n + 1) l).zeta (a.val + 1) s 1) :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).rho (c.val + 1) τ)
      ((Protocol.familyReadout W P N1 k (n + 1) l).rhoDotExpr P N1 k (c.val + 1) s) s := by
  have hsI :
      s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := Ioo_subset_Icc_self hs
  have hζ : Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s)
      c ≠ 0 := by
    rw [← zeta_state_eq W P N1 k l hsI c]
    exact zeta_ne_zero W P N1 k l hsol c hsI
  have h1 := Along.hasDerivAt_rho_ehat hsol hs c hζ
  have hwin :
      ∀ τ ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)),
      (Protocol.familyReadout W P N1 k (n + 1) l).rho (c.val + 1) τ =
      Readings.rho (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l τ) c := by
    intro τ hτ
    unfold SkeletonReadout.rho Readings.rho
    rw [zeta_state_eq W P N1 k l hτ c]
  refine (hasDerivAt_of_eqOn_Icc hwin hs h1).congr_deriv ?_
  unfold SkeletonReadout.rhoDotExpr
  rw [← ReadoutDict.sum_fin_ite_succ_lt_eq_sum_Ico (N := n + 1) (jn := c.val + 1) (by omega),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hguard : (a < c) = (a.val + 1 < c.val + 1) := by norm_num
  simp only [hguard]
  split_ifs
  · rw [ramp_eq W P N1 k n l a s, Bridge.familyReadout_Omega_eq W P N1 k l hsI a,
      inner_ehat_ehat W P N1 k l a c hsI (hch a) (hch c),
      inner_perp_ehat_ehat W P N1 k l a c hsI (hch a) (hch c)]
    ring
  · simp

/-- Along a solution with upward covectors, the relative tilt `vartheta (c + 2)` has derivative
`SigmaK (c + 1) - SigmaK (c + 2)`. -/
theorem hasDerivAt_vartheta (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (c : Fin (n + 1)) (hc : c.val + 2 ≤ n + 1) {s : ℝ}
    (hs : s ∈ (Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)))
    (hch : ∀ a : Fin (n + 1), 0 <
      (Protocol.familyReadout W P N1 k (n + 1) l).zeta (a.val + 1) s 1) :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).vartheta (c.val + 2) τ)
      ((Protocol.familyReadout W P N1 k (n + 1) l).SigmaK P N1 k (c.val + 1) s -
        (Protocol.familyReadout W P N1 k (n + 1) l).SigmaK P N1 k (c.val + 2) s) s := by
  have hsI :
      s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := Ioo_subset_Icc_self hs
  set c' : Fin (n + 1) := ⟨c.val + 1, by omega⟩
  have h2c : 0 < Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s) c 1 := by
    rw [← zeta_state_eq W P N1 k l hsI c]; exact hch c
  have h2c' :
      0 < Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s)
      c' 1 := by
    rw [← zeta_state_eq W P N1 k l hsI c']; exact hch c'
  have h1 := Along.hasDerivAt_tilt_sub hsol hs c c' h2c h2c'
  have hwin :
      ∀ τ ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)),
      (Protocol.familyReadout W P N1 k (n + 1) l).vartheta (c.val + 2) τ =
      Real.arcsin (Readings.ehat
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l τ) c' 0) -
        Real.arcsin (Readings.ehat
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
            (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th l τ) c 0) := by
    intro τ hτ
    rw [readout_vartheta_eq_phi_sub _ (by omega) τ,
      show c.val + 2 = c'.val + 1 from rfl, show c.val + 2 - 1 = c.val + 1 by omega,
      phi_state_eq W P N1 k l hτ c', phi_state_eq W P N1 k l hτ c]
  refine (hasDerivAt_of_eqOn_Icc hwin hs h1).congr_deriv ?_
  rw [SigmaIdx_eq W P N1 k l c hsI hch, SigmaIdx_eq W P N1 k l c' hsI hch]

/-- Along a solution, `rho` of the first layer has zero derivative inside the window. -/
private theorem hasDerivAt_rho_one (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    {s : ℝ}
    (hs : s ∈ (Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n))) :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).rho 1 τ) 0 s := by
  have hsI :
      s ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := Ioo_subset_Icc_self hs
  set c : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩ with hc
  have hζ : Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l s)
      c ≠ 0 := by
    rw [← zeta_state_eq W P N1 k l hsI c]
    exact zeta_ne_zero W P N1 k l hsol c hsI
  have h1 := Along.hasDerivAt_rho_ehat hsol hs c hζ
  have hwin :
      ∀ τ ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)),
      (Protocol.familyReadout W P N1 k (n + 1) l).rho 1 τ =
      Readings.rho (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l τ) c := by
    intro τ hτ
    change Real.log ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta (c.val + 1) τ‖ =
      Real.log ‖Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l τ) c‖
    rw [zeta_state_eq W P N1 k l hτ c]
  refine (hasDerivAt_of_eqOn_Icc hwin hs h1).congr_deriv ?_
  rw [Finset.sum_eq_zero fun a _ ↦
      ite_eq_right (by rw [hc]; exact fun h ↦ Nat.not_lt_zero _ (Fin.lt_def.1 h)),
    neg_zero]

/-- Along a solution, the first covector keeps its length on the window. -/
private theorem norm_zeta_one_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    {t : ℝ}
    (ht : t ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n))) :
    ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta 1 t‖ =
      ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta 1
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)‖ := by
  have hne :
      ∀ τ ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)),
      (Protocol.familyReadout W P N1 k (n + 1) l).zeta 1 τ ≠ 0 := fun τ hτ ↦
    zeta_ne_zero W P N1 k l hsol ⟨0, Nat.succ_pos n⟩ hτ
  have hc : ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).rho 1 τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := by
    unfold SkeletonReadout.rho
    exact (familyReadout_continuousOn_zeta W P N1 k l hsol ⟨0, Nat.succ_pos n⟩).1.norm.log
      fun τ hτ ↦ norm_ne_zero_iff.2 (hne τ hτ)
  have hd :
      ∀ τ ∈ (Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)),
      HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (n + 1) l).rho 1 τ) 0 τ := fun τ hτ ↦
    hasDerivAt_rho_one W P N1 k l hsol hτ
  have h0 : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ∈
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)) := ⟨le_rfl, ht.1.trans ht.2⟩
  have hρ : (Protocol.familyReadout W P N1 k (n + 1) l).rho 1 t =
      (Protocol.familyReadout W P N1 k (n + 1) l).rho 1
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n) :=
    ODE.eq_of_hasDerivAt_zero hc hd t ht
  unfold SkeletonReadout.rho at hρ
  exact Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 (hne t ht)))
    (Set.mem_Ioi.2 (norm_pos_iff.2 (hne _ h0))) hρ

/-- Along a solution, a first covector of length `1` at the planting time keeps length `1` on the
window. -/
theorem norm_zeta_one_eq_one (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (l : ℝ) (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (h0 : ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta 1
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)‖ = 1) {t : ℝ}
      (ht : t ∈ (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n))) :
    ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta 1 t‖ = 1 := by
  rw [norm_zeta_one_eq W P N1 k l hsol ht, h0]

end AffineCore.Skeleton.StageAux.ReadoutRates
