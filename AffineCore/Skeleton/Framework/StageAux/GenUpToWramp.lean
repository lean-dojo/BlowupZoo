/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Framework.StageAux.UpToGlue
import AffineCore.Skeleton.Framework.StageAux.Conclusions
public import AffineCore.Skeleton.Framework.StageAux.CloseStep
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.StageAux.GenUpToWc
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma S (ramp) across a generic stage

The ramp part of Lemma S controls a new layer while its ramp switches on, on `[tIn m, tIn m + 1/Γ]`:
`Θ < 0`, `|Θ| ≤ e^{1 + ε} |seed|` and `|Ω| ≤ (1 + ε) (N / σ) |Θ|`. This is the item `RampItem`.
`ramp_continue` extends the induction form `RampUpBoundsUpTo` across stage `j + 1`, from the item
for the new layer (`rampItem_new`), which follows from the stage conclusions and the rate window of
`a · slope` around `Γ`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWramp

open Protocol Protocol.StageSetup Leaves

/-- The ramp clauses for layer `m` on `[tIn m, tIn m + 1/Γ]`: `Θ < 0`, `|Θ| ≤ e^{1 + ε} |thetaSeed|`
and `|Ω| ≤ (1 + ε) (N / σ_{m-1}) |Θ|`. -/
def RampItem (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ t ∈ Icc (S.tIn m) (S.tIn m + (S.Gam P N1 k m)⁻¹),
    S.Theta m t < 0 ∧ |S.Theta m t| ≤ Real.exp (1 + ε) * |thetaSeed P N1 k m| ∧
    |S.Omega m t| ≤ (1 + ε) * (N P N1 m / S.sigma (m - 1)) * |S.Theta m t|

/-- `RampUpBoundsUpTo` up to `T` holds exactly when every layer planted before `T` satisfies
`RampItem`. -/
private theorem rampUpTo_iff (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (T : ℝ) :
    StageAnalysis.RampUpBoundsUpTo P ε N1 k S T ↔
      ∀ m : ℕ, 1 ≤ m → StageAnalysis.PlantedBefore S T m → RampItem P ε N1 k S m :=
  Iff.rfl

/-- Extends `RampUpBoundsUpTo` from `T₀` to `T₁` by checking `RampItem` for the newly planted
layers. -/
private theorem ramp_upTo_extend {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {T₀ T₁ : ℝ} (hprev : StageAnalysis.RampUpBoundsUpTo P ε N1 k S T₀)
    (hnew : ∀ m : ℕ, 1 ≤ m → StageAnalysis.PlantedBefore S T₁ m → ¬
        StageAnalysis.PlantedBefore S T₀ m →
      RampItem P ε N1 k S m) :
    StageAnalysis.RampUpBoundsUpTo P ε N1 k S T₁ := by
  rw [rampUpTo_iff] at hprev ⊢
  intro m hm hp
  by_cases h0 : StageAnalysis.PlantedBefore S T₀ m
  · exact hprev m hm h0
  · exact hnew m hm hp h0

/-- Under `HypH` at stage `m`, `RampUpBoundsUpTo` up to `tIn m` and `RampItem` for layer `m` give it
up to `tB m`. -/
private theorem ramp_upTo_tB_of_item {C : StageAnalysis.HypConsts} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m)
    (hnew : S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1))
    (hprev : StageAnalysis.RampUpBoundsUpTo P ε N1 k S (S.tIn m)) (hitem : RampItem P ε N1 k S m) :
    StageAnalysis.RampUpBoundsUpTo P ε N1 k S (S.tB m) := by
  refine ramp_upTo_extend hprev fun n _ hp h0 ↦ ?_
  rcases UpToGlue.plantedBefore_tB_cases H hnew hp with h | h
  · exact (h0 h).elim
  · subst h; exact hitem

/-- The planted state of every stage `n ≥ 1` has the seed as the amplitude `Θ` of its new layer. -/
private theorem x0_Theta_top (pd : ProtocolData) :
    ∀ n : ℕ, 1 ≤ n →
      (Readout.stageSetup pd n).x0.Theta (Fin.last n) = (Readout.stageSetup pd n).inp.seed
  | 0, h => absurd h (by omega)
  | _ + 1, _ => Protocol.Theta_plantState_last _ _ _ _ _

/-- The seed of protocol stage `n` is `thetaSeed` of readout stage `n + 1`. -/
theorem inp_seed_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    ∀ n : ℕ, (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.seed = thetaSeed P N1 k (n + 1)
  | 0 => rfl
  | _ + 1 => rfl

/-- For leaf data in standing with the stage conclusions and the rate of `a · slope` within
`1 ± kGrowthRate εs` of `Γ`, the new layer satisfies `RampItem`. -/
private theorem rampItem_new (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hrampDone : d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤ d.S.tA (d.j + 1))
    (hTop : ∀ t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹),
      d.S.Theta (d.j + 1) t < 0 ∧ d.S.Omega (d.j + 1) t < 0 ∧
      |d.S.Omega (d.j + 1) t| ≤ (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
        d.S.Pamp (d.j + 1) t / d.S.sigma (d.j + 1 - 1))
    (hRate : ∀ t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹),
      (Window.relTol (d.L.kGrowthRate * d.epsS)).MemScaled (d.S.Gam d.P d.N1 d.k (d.j + 1))
        (d.S.acoef d.P d.N1 d.k (d.j + 1) t * d.S.slope (d.j + 1) t)) :
    RampItem d.P d.eps d.N1 d.k d.S (d.j + 1) := by
  intro t ht
  have hj : 1 ≤ d.j := hst.one_le
  have hΓ : 0 < d.S.Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
  have hΛ : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hst.sched.Lam_pos
  have hσ : 0 < d.S.sigma (d.j + 1 - 1) := hst.hH.sigma_pos (d.j + 1 - 1) (by omega)
  have hN : 0 ≤ N d.P d.N1 (d.j + 1) :=
    zero_le_one.trans (ScheduleAux.one_le_N d.P d.N1
      (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0) hst.hN1.le (d.j + 1))
  have hKtop : d.L.kTopPair * d.epsS ≤ d.eps := hst.hsmall.topPair_eps
  have hKgr : d.L.kGrowthRate * d.epsS ≤ d.eps := by
    have h := hst.hsmall.ramp_eps
    have h1 := hst.hL.kEigen_pos
    have h2 := hst.hL.kTrack_pos
    have h3 := hst.hεs
    nlinarith
  obtain ⟨hΘ, _, hΩle⟩ := hTop t ht
  have hPabs : d.S.Pamp (d.j + 1) t = |d.S.Theta (d.j + 1) t| := by
    unfold SkeletonReadout.Pamp; rw [abs_of_neg hΘ]
  refine ⟨hΘ, ?_, ?_⟩
  swap
  · rw [hPabs] at hΩle
    have h0 : 0 ≤ N d.P d.N1 (d.j + 1) / d.S.sigma (d.j + 1 - 1) * |d.S.Theta (d.j + 1) t| :=
      mul_nonneg (div_nonneg hN hσ.le) (abs_nonneg _)
    calc |d.S.Omega (d.j + 1) t|
        ≤ (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) * |d.S.Theta (d.j + 1) t| /
            d.S.sigma (d.j + 1 - 1) := hΩle
      _ = (1 + d.L.kTopPair * d.epsS) *
            (N d.P d.N1 (d.j + 1) / d.S.sigma (d.j + 1 - 1) * |d.S.Theta (d.j + 1) t|) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (1 + d.eps) *
            (N d.P d.N1 (d.j + 1) / d.S.sigma (d.j + 1 - 1) * |d.S.Theta (d.j + 1) t|) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ = (1 + d.eps) * (N d.P d.N1 (d.j + 1) / d.S.sigma (d.j + 1 - 1)) *
            |d.S.Theta (d.j + 1) t| := by ring
  · obtain ⟨etIn, etA, -, etB, -, etraj, eP⟩ := Bridge.stage_times_eq d.pd d.j
    have etraj' : (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).traj =
        (Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th := etraj
    have eP' : (Readout.stageOut (protocolData d.W.CS d.P d.N1 d.k) d.j).P =
        (Readout.stageSetup d.pd d.j).P := eP
    have htin : d.S.tIn (d.j + 1) = (Readout.stageSetup d.pd d.j).tin := by
      rw [← etIn]; exact Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
    have hta : d.S.tA (d.j + 1) = (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th := by
      rw [← etA]; exact Bridge.readout_tA_succ d.W d.P d.N1 d.k d.j
    have htb : d.S.tB (d.j + 1) = (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := by
      rw [← etB]; exact Bridge.readout_tB_succ d.W d.P d.N1 d.k d.j
    obtain ⟨_, hc2, hc3, _⟩ := GenUpToWc.genC_times_new d.W d.P d.N1 d.k hC hΓ hΛ
    have hb_ta : (Readout.stageSetup d.pd d.j).tin + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤
        (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th := by
      rw [← htin, ← hta]; exact hrampDone
    have hta_tb : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th <
        (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := by
      rw [← hta, ← htb]; exact hc2.trans hc3
    have hidx_of : ∀ s, (Readout.stageSetup d.pd d.j).tin ≤ s →
        s ≤ (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th → Readout.stageIndex d.pd s = d.j := by
      intro s h1 h2
      refine (hst.idx d.j (Nat.lt_succ_self _)).1 s ⟨?_, ?_⟩
      · rw [etIn]; exact h1
      · rw [Protocol.tIn_succ, etB]; exact h2.trans_lt hta_tb
    have hconf : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
        (Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s ∈
          BoxesGrowth.confining d.cG.box (Readout.stageSetup d.pd d.j).P
            (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j) := by
      intro s hs
      have h : ((recordOf d).gBoxes d.pd d.j).toRunData.Recovered
          ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s) := traj_recovered_G hC s hs
      rw [Boxes.toRunData_recovered, HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj,
        BoxesGrowth.inRecovered_iff] at h
      exact h.1
    have hzeta : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th), ∀ i : Fin (d.j + 1),
        0 < (Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s) i) 1 := by
      intro s hs i
      obtain ⟨-, -, -, -, hz2C, -, -⟩ := (hconf s hs).2 i
      rw [BoxesGrowth.zeta_eq_adjT_of_mem_confining (hconf s hs) i]
      exact lt_of_lt_of_le (by norm_num) hz2C.1
    have hH0 : d.pd.H0.tin ≤ d.S.tIn (d.j + 1) := by
      have h1 : d.S.tIn 1 < d.S.tIn (d.j + 1) :=
        (UpToGlue.plantedBefore_tIn_iff_of_hypH hst.hH).2 (Nat.lt_succ_self d.j) 1 le_rfl hj
      have h2 : d.S.tIn 1 = d.pd.H0.tin := by
        rw [← tIn_zero]; exact Bridge.readout_tIn_succ d.W d.P d.N1 d.k 0
      linarith
    have hΘs : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
        d.S.Theta (d.j + 1) s =
          ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s).Theta (Fin.last d.j) := by
      intro s hs
      have h := Bridge.readout_Theta_eq d.W d.P d.N1 d.k (hidx_of s hs.1 hs.2) (Fin.last d.j)
      rw [etraj'] at h; exact h
    have hPs : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
        d.S.Pamp (d.j + 1) s =
          Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s) (Fin.last d.j) := by
      intro s hs
      have h := Bridge.readout_Pamp_eq d.W d.P d.N1 d.k (hidx_of s hs.1 hs.2) (Fin.last d.j)
      rw [etraj'] at h; exact h
    have hrate : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).tin + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹),
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s
            ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s) (Fin.last d.j) *
          Readings.slope ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s) (Fin.last d.j) ≤
          (Window.relTol (d.L.kGrowthRate * d.epsS)).hi * d.S.Gam d.P d.N1 d.k (d.j + 1) := by
      intro s hs
      have hs' : s ∈ Icc (Readout.stageSetup d.pd d.j).tin
          ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) := ⟨hs.1.le, hs.2.le.trans hb_ta⟩
      have hidx := hidx_of s hs'.1 hs'.2
      have ha := ReadoutDict.readout_acoef_succ d.W d.P d.N1 d.k (hH0.trans (htin ▸ hs'.1)) hidx
        (Fin.last d.j) (fun i _ ↦ by rw [etraj', eP']; exact hzeta s hs' i)
      have hsl := Bridge.readout_slope_eq d.W d.P d.N1 d.k hidx (Fin.last d.j)
      rw [etraj', eP'] at ha
      rw [etraj'] at hsl
      have ha' : d.S.acoef d.P d.N1 d.k (d.j + 1) s = Readings.acoef d.P.eta
          (Readout.stageSetup d.pd d.j).P s ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s)
          (Fin.last d.j) := ha
      have hsl' : d.S.slope (d.j + 1) s =
          Readings.slope ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s) (Fin.last d.j) :=
        hsl
      have h := (hRate s ⟨htin ▸ hs'.1, by rw [htin]; exact hs.2.le⟩).2
      rw [ha', hsl'] at h
      exact h
    have hsol := (traj_solves hC).mono le_rfl (hb_ta.trans hta_tb.le)
    have hPpos : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).tin + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹),
        0 < Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th s)
          (Fin.last d.j) := by
      intro s hs
      have hs' : s ∈ Icc (Readout.stageSetup d.pd d.j).tin
          ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th) := ⟨hs.1, hs.2.trans hb_ta⟩
      rw [← hPs s hs']
      unfold SkeletonReadout.Pamp
      have := (hTop s ⟨htin ▸ hs.1, by rw [htin]; exact hs.2⟩).1
      linarith
    have ht' : t ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).tin + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹) := by
      rw [← htin]; exact ht
    have hcap := Pamp_le_mul_exp_of_solvesOn hsol (Fin.last d.j) hPpos hrate ht'
    have hseed : (Readout.stageSetup d.pd d.j).inp.seed = thetaSeed d.P d.N1 d.k (d.j + 1) :=
      inp_seed_eq d.W d.P d.N1 d.k d.j
    rw [Protocol.traj_tin] at hcap
    unfold Readings.Pamp at hcap
    rw [x0_Theta_top d.pd d.j hj, hseed, ← hΘs t ⟨ht'.1, ht'.2.trans hb_ta⟩] at hcap
    have hexp : (Window.relTol (d.L.kGrowthRate * d.epsS)).hi * d.S.Gam d.P d.N1 d.k (d.j + 1) *
        (t - (Readout.stageSetup d.pd d.j).tin) ≤ 1 + d.eps := by
      have hdt : t - (Readout.stageSetup d.pd d.j).tin ≤ (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ := by
        linarith [ht'.2]
      have hhi : (Window.relTol (d.L.kGrowthRate * d.epsS)).hi = 1 + d.L.kGrowthRate * d.epsS := rfl
      have hhi0 : 0 ≤ 1 + d.L.kGrowthRate * d.epsS := by
        have := hst.hL.kGrowthRate_pos; have := hst.hεs; positivity
      rw [hhi]
      calc (1 + d.L.kGrowthRate * d.epsS) * d.S.Gam d.P d.N1 d.k (d.j + 1) *
            (t - (Readout.stageSetup d.pd d.j).tin)
          ≤ (1 + d.L.kGrowthRate * d.epsS) * d.S.Gam d.P d.N1 d.k (d.j + 1) *
              (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hdt (mul_nonneg hhi0 hΓ.le)
        _ = 1 + d.L.kGrowthRate * d.epsS := by
            rw [mul_assoc, mul_inv_cancel₀ hΓ.ne', mul_one]
        _ ≤ 1 + d.eps := by linarith
    have hseed0 : 0 ≤ -thetaSeed d.P d.N1 d.k (d.j + 1) := by
      have h := hst.growthFacts.seed_neg
      rw [inp_seed_eq d.W d.P d.N1 d.k d.j] at h
      linarith
    calc |d.S.Theta (d.j + 1) t| = -d.S.Theta (d.j + 1) t := abs_of_neg hΘ
      _ ≤ -thetaSeed d.P d.N1 d.k (d.j + 1) *
            Real.exp ((Window.relTol (d.L.kGrowthRate * d.epsS)).hi *
              d.S.Gam d.P d.N1 d.k (d.j + 1) * (t - (Readout.stageSetup d.pd d.j).tin)) := hcap
      _ ≤ -thetaSeed d.P d.N1 d.k (d.j + 1) * Real.exp (1 + d.eps) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hseed0
      _ = Real.exp (1 + d.eps) * |thetaSeed d.P d.N1 d.k (d.j + 1)| := by
          rw [abs_of_nonpos (by linarith), mul_comm]

/-- Extends `RampUpBoundsUpTo` from `tIn (j + 1)` to `tB (j + 1)` for leaf data in standing. -/
theorem ramp_continue (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hTop : ∀ t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹),
      d.S.Theta (d.j + 1) t < 0 ∧ d.S.Omega (d.j + 1) t < 0 ∧
      |d.S.Omega (d.j + 1) t| ≤ (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
        d.S.Pamp (d.j + 1) t / d.S.sigma (d.j + 1 - 1))
    (hRate : ∀ t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹),
      (Window.relTol (d.L.kGrowthRate * d.epsS)).MemScaled (d.S.Gam d.P d.N1 d.k (d.j + 1))
        (d.S.acoef d.P d.N1 d.k (d.j + 1) t * d.S.slope (d.j + 1) t))
    (hprev : StageAnalysis.RampUpBoundsUpTo d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    StageAnalysis.RampUpBoundsUpTo d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1)) :=
  ramp_upTo_tB_of_item hst.hH hT.times_new hprev
    (rampItem_new d hst hC hT.ramp_done_new.2 hTop hRate)

end GenUpToWramp
end StageAux
end Skeleton
end AffineCore
