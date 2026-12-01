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
import AffineCore.Skeleton.Framework.StageAux.GrowthExact
import AffineCore.Skeleton.Framework.StageAux.RecoverG

public import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
public import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Rates of the older layers during growth

During the growth phase of a later stage the older layers have finished their ramps, and their
gradient amplitudes `Aamp` change at a relative rate at most `alphaCapG`, the drift rate of `rho`
plus the fine tilt rate of the older layers. `oldLayerRates_of` proves this along every growth run
in standing, packaged as `OldLayerRatesAt`. The last lemmas compare the tilt sums and rates with
uniform bounds over the older layers.
-/

public section

noncomputable section

open Set


namespace AffineCore.Skeleton.StageAux.RecoverGOldRates

open BoxesGrowth GrowthRates RecoverGParentCore RecoverGParent Protocol Protocol.StageSetup
  Protocol.StageSetup.Boxes Leaves

/-- The bound on the relative rate of the gradient amplitude of an older layer `k`: its `rho` rate
plus, below the layer under the newest, its fine tilt rate. -/
@[expose] def alphaCapG (d : LeafData) (k : Fin (d.j + 1)) : ℝ :=
  rhoRateAt d.cG d.pd d.j k + (if k < prevIdx d.j then thetaOldRateFine d.cG d.pd d.j k else 0)

/-- The rates of the older layers at time `t` along a run: their ramps are flat and their gradient
amplitudes change at relative rate at most `αcap`. -/
structure OldLayerRatesAt (d : LeafData) (x : ℝ → StageState (d.j + 1)) (αcap : Fin (d.j + 1) → ℝ)
    (t : ℝ) : Prop where
  /-- The ramp of every older layer has zero derivative. -/
  ramp_flat : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
    HasDerivAt (fun s ↦ Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k) 0 t
  /-- The gradient amplitude of every older layer changes at most at rate `αcap k · Aamp`. -/
  amp_rate : ∀ k : Fin (d.j + 1), k < Fin.last d.j →
    |deriv (fun s ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k) t| ≤
      αcap k * Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) k
  /-- The rate bounds are nonnegative. -/
  αcap_nonneg : ∀ k : Fin (d.j + 1), k < Fin.last d.j → 0 ≤ αcap k

/-- In standing, every layer up to the one under the newest has ramp `1` from the planting time
on. -/
theorem ramp_old_eq_one_of (d : LeafData) (hst : GenStanding d) (k : Fin (d.j + 1))
    (hk : k ≤ prevIdx d.j) {t : ℝ} (ht : (Readout.stageSetup d.pd d.j).tin ≤ t) :
    Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t k = 1 := by
  have hj := hst.one_le
  have hkj : k.val + 1 ≤ d.j := by have := hk; simp [Fin.le_def, prevIdx] at this; omega
  have hP : (Readout.stageSetup d.pd d.j).P = (Readout.stageOut d.pd d.j).P := rfl
  have htin : (Readout.stageOut d.pd d.j).P.tin ⟨k.val, by omega⟩ = Readout.tIn d.pd k.val :=
    ReadoutDict.stageOut_P_tin_eq d.pd d.j k.val (by omega)
  have hGam : (Readout.stageOut d.pd d.j).P.Gam ⟨k.val, by omega⟩ =
      (Readout.inputs d.pd k.val).Gam :=
    ReadoutDict.stageOut_P_Gam_eq d.pd d.j k.val (by omega)
  have hSd : d.S = Protocol.readout d.W d.P d.N1 d.k := rfl
  obtain ⟨hΓ, hdone⟩ := hst.hH.ramp_done (k.val + 1) (by omega) (by omega)
  obtain ⟨ha, hb, hc, hd⟩ := hst.hH.times (k.val + 1) (by omega) (by omega)
  rw [hSd] at hΓ hdone ha hb hc hd
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tIn (k.val + 1) = Readout.tIn d.pd k.val :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k k.val
  have e2 : (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (k.val + 1) =
      (Readout.inputs d.pd k.val).Gam :=
    ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k k.val
  have e3 :
      (Protocol.readout d.W d.P d.N1 d.k).tIn (k.val + 1 + 1) = Readout.tIn d.pd (k.val + 1) :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k (k.val + 1)
  have hchain : ∀ i, i < d.j → Readout.tIn d.pd i < Readout.tIn d.pd (i + 1) := by
    intro i hi
    have h := CloseCarry.tIn_lt_succ hst.hH (i + 1) (by omega) (by omega)
    rw [show d.S.tIn (i + 1) = Readout.tIn d.pd i from Bridge.readout_tIn_succ d.W d.P d.N1 d.k i,
      show d.S.tIn (i + 1 + 1) = Readout.tIn d.pd (i + 1) from
        Bridge.readout_tIn_succ d.W d.P d.N1 d.k (i + 1)] at h
    exact h
  have hmono : ∀ n : ℕ, k.val + 1 + n ≤ d.j →
      Readout.tIn d.pd (k.val + 1) ≤ Readout.tIn d.pd (k.val + 1 + n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have := hchain (k.val + 1 + n) (by omega)
      have := ih (by omega)
      rw [show k.val + 1 + (n + 1) = k.val + 1 + n + 1 by omega]
      linarith
  have hle : Readout.tIn d.pd (k.val + 1) ≤ (Readout.stageSetup d.pd d.j).tin := by
    have := hmono (d.j - (k.val + 1)) (by omega)
    rw [show k.val + 1 + (d.j - (k.val + 1)) = d.j by omega] at this
    exact this
  rw [hP]
  refine ramp_eq_one_of_le hst.hP.eta_one (Readout.stageOut d.pd d.j).P ⟨k.val, by omega⟩
    (by rw [hGam, ← e2]; exact hΓ) ?_
  rw [htin, hGam, ← e1, ← e2, one_div]
  linarith [hdone, ha, hb, hc, hd, e3, ht, hle]

/-- In standing with the chart budget, along every growth run the older layers satisfy
`OldLayerRatesAt` with the bounds `alphaCapG`. -/
theorem oldLayerRates_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {c : ℝ} {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x) :
    ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c, OldLayerRatesAt d x (alphaCapG d) t := by
  have ⟨hx, hx0, hass⟩ := hrun
  intro t ht
  have hj := hst.one_le
  have htb : OldAmpConsts d := oldAmpConsts_of d hst
  have hth0 : d.pd.th.Nonneg := hst.thNonneg
  have htI := Ioo_subset_Icc_self ht
  have hlast : ∀ k : Fin (d.j + 1), k < Fin.last d.j → k ≤ prevIdx d.j := fun k hk ↦ by
    have := Fin.lt_def.1 hk; simp [Fin.le_def, prevIdx, Fin.val_last] at this ⊢; omega
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by omega⟩
  have pf := plantingFacts_of_standing d hst hn
  have hz0 : Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
      (prevIdx d.j) 0 = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → Readings.zeta (Readout.stageSetup d.pd j').P
        (Readout.stageSetup d.pd j').x0 (prevIdx j') 0 = 0 := by
      intro j' h; subst h; exact pf.land_zeta1
    exact key d.j hn
  have hΩ0 : (Readout.stageSetup d.pd d.j).x0.Omega (prevIdx d.j) = 0 := by
    have key : ∀ j' : ℕ, j' = n + 1 → (Readout.stageSetup d.pd j').x0.Omega (prevIdx j') = 0 := by
      intro j' h; subst h; exact pf.land_Omega
    exact key d.j hn
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 := fun s hs ↦
    ne_of_gt (lt_of_le_of_lt hth0.det (hx.mem s hs _).1)
  have hζ2prev : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := by
    intro s hs
    have h := (hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2 (by simp; omega)
    exact ne_of_gt (lt_of_le_of_lt hth0.z2 h)
  have hΩprev : (x t).Omega (prevIdx d.j) = 0 :=
    GrowthExact.Omega_prev_eq_zero hx hj hdet hζ2prev (by rw [hx0]; exact hz0)
      (by rw [hx0]; exact hΩ0) t htI
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hev : ∀ᶠ s in nhds t,
        Readings.ramp d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s k = (fun _ ↦ (1 : ℝ)) s :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht.1)
        (fun s hs ↦ ramp_old_eq_one_of d hst k (hlast k hk) (le_of_lt hs))
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · have hkp := hlast k hk
    have hζ : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
        Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k ≠ 0 := by
      intro s hs h0
      have h := (hx.mem s hs k).2.1
      rw [h0, norm_zero] at h
      exact absurd h (not_lt.2 hth0.len)
    obtain ⟨ρd, hρ, hρdot⟩ : ∃ ρd : ℝ,
        HasDerivAt (fun s ↦ Readings.rho (Readout.stageSetup d.pd d.j).P (x s) k) ρd t ∧
          |ρd| ≤ rhoRateAt d.cG d.pd d.j k :=
      ⟨_, Along.hasDerivAt_rho_ehat hx ht k (hζ t htI),
        rhoDot_abs_le_of d hst hcb hrun k hkp htI⟩
    have hnorm : HasDerivAt (fun s ↦ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k‖)
        (‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k‖ * ρd) t := by
      have hexp := hρ.exp
      have hev : ∀ᶠ s in nhds t, Real.exp (Readings.rho (Readout.stageSetup d.pd d.j).P (x s) k) =
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k‖ :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
          (fun s hs ↦
            (RecoverG.Readings.norm_zeta_eq_exp_rho _ _ _ (hζ s (Ioo_subset_Icc_self hs))).symm)
      have h := hexp.congr_of_eventuallyEq (hev.mono fun s hs ↦ hs.symm)
      rw [← RecoverG.Readings.norm_zeta_eq_exp_rho _ _ _ (hζ t htI)] at h
      exact h
    have hP := Along.hasDerivAt_Pamp hx ht k
    have hA : HasDerivAt (fun s ↦ Readings.Aamp (Readout.stageSetup d.pd d.j).P (x s) k) _ t :=
      ((hnorm.const_mul ((Readout.stageSetup d.pd d.j).P.Nlay k)).mul hP)
    rw [hA.deriv]
    have hN : 0 ≤ (Readout.stageSetup d.pd d.j).P.Nlay k :=
      zero_le_one.trans (one_le_Nlay_of d hst k)
    have hzn : 0 ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k‖ := norm_nonneg _
    by_cases hko : k < prevIdx d.j
    · have hk2 : k.val + 2 ≤ d.j := by have := Fin.lt_def.1 hko; simp [prevIdx] at this; omega
      obtain ⟨-, -, hPpos⟩ := Aamp_old_window_of d hst htb (hass t htI) k hk2
      have hlog := logPDot_abs_le_fine_of d hst hcb htb hrun k hko htI
      have hslope : |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k *
          Readings.slope (x t) k| =
          |Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k| * |(x t).Omega k| /
            Readings.Pamp (x t) k := by
        unfold Readings.slope Readings.Pamp
        rw [abs_mul, abs_div, show |(x t).Theta k| = -((x t).Theta k) from abs_of_neg (by
          have : 0 < -((x t).Theta k) := hPpos; linarith)]
        ring
      rw [hslope, div_le_iff₀ hPpos] at hlog
      have hα : alphaCapG d k = rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k := by
        cas
      rw [hα]
      unfold Readings.Aamp
      have hPnn := hPpos.le
      calc |(Readout.stageSetup d.pd d.j).P.Nlay k *
            (‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k‖ * ρd) * Readings.Pamp (x t) k +
            (Readout.stageSetup d.pd d.j).P.Nlay k *
              ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k‖ *
              -(Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k *
                (x t).Omega k)|
          ≤ (Readout.stageSetup d.pd d.j).P.Nlay k *
              ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k‖ * Readings.Pamp (x t) k *
              rhoRateAt d.cG d.pd d.j k +
            (Readout.stageSetup d.pd d.j).P.Nlay k *
              ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k‖ *
              (|Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) k| *
                |(x t).Omega k|) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hN, abs_of_nonneg hzn,
                abs_of_nonneg hPnn]
              have := mul_le_mul_of_nonneg_left hρdot (mul_nonneg (mul_nonneg hN hzn) hPnn)
              nlinarith [this]
            · rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg hN, abs_of_nonneg hzn]
        _ ≤ (rhoRateAt d.cG d.pd d.j k + thetaOldRateFine d.cG d.pd d.j k) *
            ((Readout.stageSetup d.pd d.j).P.Nlay k *
              ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k‖ * Readings.Pamp (x t) k) := by
            have := mul_le_mul_of_nonneg_left hlog (mul_nonneg hN hzn)
            nlinarith [this]
    · have hkeq : k = prevIdx d.j := le_antisymm hkp (not_lt.1 hko)
      have hα : alphaCapG d k = rhoRateAt d.cG d.pd d.j k := by cas
      rw [hα]
      have hΩk : (x t).Omega k = 0 := by rw [hkeq]; exact hΩprev
      have hP0 : 0 < Readings.Pamp (Readout.stageSetup d.pd d.j).x0 (prevIdx d.j) := by
        have key : ∀ j' : ℕ, j' = n + 1 →
            0 < Readings.Pamp (Readout.stageSetup d.pd j').x0 (prevIdx j') := by
          intro j' h; subst h; exact pf.P_pos _ (by simp [prevIdx])
        exact key d.j hn
      have hΘc := GrowthExact.Theta_prev_const hx hj hdet hζ2prev (by rw [hx0]; exact hz0)
        (by rw [hx0]; exact hΩ0) t htI
      have hPt : 0 ≤ Readings.Pamp (x t) k := by
        rw [hkeq]; unfold Readings.Pamp
        have e :
            (x t).Theta (prevIdx d.j) = (Readout.stageSetup d.pd d.j).x0.Theta (prevIdx d.j) := by
          rw [← hx0]; exact hΘc
        rw [e]; unfold Readings.Pamp at hP0; exact hP0.le
      unfold Readings.Aamp
      rw [hΩk, mul_zero, neg_zero, mul_zero, add_zero, abs_mul, abs_mul, abs_mul, abs_of_nonneg hN,
        abs_of_nonneg hzn, abs_of_nonneg hPt]
      have := mul_le_mul_of_nonneg_left hρdot (mul_nonneg (mul_nonneg hN hzn) hPt)
      nlinarith [this]
  · have hkp := hlast k hk
    have h1 : 0 ≤ rhoRateAt d.cG d.pd d.j k :=
      (abs_nonneg _).trans (rhoDot_abs_le_of d hst hcb hrun k hkp htI)
    unfold alphaCapG
    split_ifs with hko
    · exact add_nonneg h1 ((abs_nonneg _).trans
        (logPDot_abs_le_fine_of d hst hcb htb hrun k hko htI))
    · rw [add_zero]; exact h1

/-- The tilt sum between layers `k` and `i` is at most the older tilt sum from `k`, for `i` up to
the layer under the newest. -/
private theorem tiltSumBetween_le_oldTiltSum (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hv : 0 ≤ c.box.vthOldHiA) (hs : ∀ l : Fin (j + 1), l.val + 1 ≤ j → 0 < Readout.tiltS pd l.val)
    (k i : Fin (j + 1)) (hi : i ≤ prevIdx j) :
    tiltSumBetween c pd j k i ≤ oldTiltSum c pd j k := by
  unfold tiltSumBetween oldTiltSum
  refine Finset.sum_le_sum fun l _ ↦ ?_
  by_cases h1 : k < l ∧ l ≤ i
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans hi⟩]
  · rw [ite_eq_right h1]
    split_ifs with h2
    · have hl : l.val + 1 ≤ j := by
        have := Fin.le_def.1 h2.2; simp [prevIdx] at this; omega
      exact mul_nonneg hv (hs l hl).le
    · exact le_rfl

/-- The `rho` rate bound of a layer up to the one under the newest is at most the uniform sum over
the older layers of their vorticity bounds times their tilt sums. -/
theorem rhoRateAt_le_unif (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hv : 0 ≤ c.box.vthOldHiA) (hs : ∀ l : Fin (j + 1), l.val + 1 ≤ j → 0 < Readout.tiltS pd l.val)
    (hσ : ∀ l : Fin (j + 1), l.val + 1 ≤ j → 0 ≤ Readout.sigma pd l.val) (k : Fin (j + 1))
    (hk : k ≤ prevIdx j) :
    rhoRateAt c pd j k ≤
      ∑ l : Fin (j + 1), if l < prevIdx j then
        (omOldAbs c * Readout.sigma pd l.val) * oldTiltSum c pd j l else 0 := by
  unfold rhoRateAt
  have hO : 0 ≤ omOldAbs c := le_trans (abs_nonneg _) (le_max_left _ _)
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hlj : ∀ l : Fin (j + 1), l < prevIdx j → l.val + 1 ≤ j := fun l hl ↦ by omega
  by_cases hl : l < k
  · have hlp : l < prevIdx j := lt_of_lt_of_le hl hk
    rw [ite_eq_left hl, one_mul, ite_eq_left hlp]
    exact mul_le_mul_of_nonneg_left (tiltSumBetween_le_oldTiltSum c pd j hv hs l k hk)
      (mul_nonneg hO (hσ l (hlj l hlp)))
  · rw [ite_eq_right hl]
    split_ifs with hlp
    · exact mul_nonneg (mul_nonneg hO (hσ l (hlj l hlp))) (oldTiltSum_nonneg c pd j l hv hs)
    · exact le_rfl

/-- `sigma k ^ 2` times the fine tilt rate of layer `k` is at most the base term plus the sum of the
older gradient bounds times their tilt sums. -/
theorem sigmaSq_mul_thetaOldRateFine_le (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hv : 0 ≤ c.box.vthOldHiA) (hs : ∀ l : Fin (j + 1), l.val + 1 ≤ j → 0 < Readout.tiltS pd l.val)
    (hσ : ∀ l : Fin (j + 1), l.val + 1 ≤ j → 0 < Readout.sigma pd l.val) (ha0 : 0 ≤ c.box.aOldA)
    (ha1 : c.box.aOldA < 1) (k : Fin (j + 1)) (hk : k < prevIdx j) :
    Readout.sigma pd k.val ^ 2 * thetaOldRateFine c pd j k ≤
      omOldAbs c / (1 - c.box.aOldA) * Readout.sigma pd k.val *
        (|(Readout.stageSetup pd j).P.A0| *
            (c.box.vthOldHiA * Readout.tiltS pd 0 + oldTiltSum c pd j ⟨0, by omega⟩) +
          ∑ l : Fin (j + 1), if l < k then
            (1 + c.box.aOldA) * Readout.sigma pd l.val ^ 2 * oldTiltSum c pd j l else 0) := by
  have hO : 0 ≤ omOldAbs c := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1a : 0 < 1 - c.box.aOldA := by linarith
  have hσk := hσ k (by have := Fin.lt_def.1 hk; simp [prevIdx] at this; omega)
  have hnum : |(Readout.stageSetup pd j).P.A0| *
        (c.box.vthOldHiA * Readout.tiltS pd 0 + tiltSumBetween c pd j ⟨0, by omega⟩ k) +
      (∑ l : Fin (j + 1), if l < k then
        1 * ((1 + c.box.aOldA) * Readout.sigma pd l.val ^ 2) * tiltSumBetween c pd j l k else 0) ≤
      |(Readout.stageSetup pd j).P.A0| *
        (c.box.vthOldHiA * Readout.tiltS pd 0 + oldTiltSum c pd j ⟨0, by omega⟩) +
      ∑ l : Fin (j + 1), if l < k then
        (1 + c.box.aOldA) * Readout.sigma pd l.val ^ 2 * oldTiltSum c pd j l else 0 := by
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (tiltSumBetween_le_oldTiltSum c pd j hv hs _ k hk.le)) (abs_nonneg _))
      (Finset.sum_le_sum fun l _ ↦ ?_)
    split_ifs with hl
    · rw [one_mul]
      have h0 : 0 ≤ (1 + c.box.aOldA) * Readout.sigma pd l.val ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (tiltSumBetween_le_oldTiltSum c pd j hv hs l k hk.le) h0
    · exact le_rfl
  unfold thetaOldRateFine
  rw [show Readout.sigma pd k.val ^ 2 * ((|(Readout.stageSetup pd j).P.A0| *
      (c.box.vthOldHiA * Readout.tiltS pd 0 + tiltSumBetween c pd j ⟨0, by omega⟩ k) +
      ∑ l : Fin (j + 1), if l < k then
        1 * ((1 + c.box.aOldA) * Readout.sigma pd l.val ^ 2) * tiltSumBetween c pd j l k else 0) *
      (omOldAbs c * Readout.sigma pd k.val) / ((1 - c.box.aOldA) * Readout.sigma pd k.val ^ 2)) =
      omOldAbs c / (1 - c.box.aOldA) * Readout.sigma pd k.val *
      (|(Readout.stageSetup pd j).P.A0| *
        (c.box.vthOldHiA * Readout.tiltS pd 0 + tiltSumBetween c pd j ⟨0, by omega⟩ k) +
      ∑ l : Fin (j + 1), if l < k then
        1 * ((1 + c.box.aOldA) * Readout.sigma pd l.val ^ 2) * tiltSumBetween c pd j l k else 0) by
    field_simp]
  exact mul_le_mul_of_nonneg_left hnum (by positivity)

end AffineCore.Skeleton.StageAux.RecoverGOldRates
