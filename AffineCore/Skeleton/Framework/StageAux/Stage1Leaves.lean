/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Protocol.Protocol
import AffineCore.Skeleton.Framework.StageSchema
import AffineCore.Skeleton.Framework.RunBoxes
import AffineCore.Skeleton.Framework.StageAux.Stage1GrowthSet
import AffineCore.Skeleton.Framework.StageAux.Stage1Plant
import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
public import AffineCore.Skeleton.Framework.StageAux.BoxesStage1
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
# The leaves of the first stage from its explicit growth

In the first stage the growth and blend runs stay on the arc of growing-mode states, so its growth
and blend boxes can be empty lists with the arcs as compact sets. Under `GrowthData` (planting
direction `unitAt s`, positive `A0`, `N` and `sin s`, the rate `γ`, slope `u0`, the planted arc
state and a negative seed) the growth amplitude is explicit, `-seed e^{γ (t - tin)}`, every growth
and blend run stays on its arc, and the leaf heads of the growth and blend phases follow: the
initial state, the compact recoveries, the hit of the target and the initial blend state.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Leaves

open Protocol Protocol.StageSetup Stage1GrowthSet

/-- The data of the explicit growth of the first stage: planting direction `unitAt s`, `A0 > 0`,
`N > 0`, `sin s > 0`, the rate `γ = sqrt A0 sin s`, slope `u0 = N / sqrt A0`, the planted arc state
and a negative seed. -/
structure GrowthData (pr : SteerProfiles) (S : StageSetup 0) (s γ u0 : ℝ) : Prop where

  /-- The planting direction is `unitAt s`. -/
  p_eq : S.P.p 0 = Mat2.unitAt s

  /-- `A0 > 0`. -/
  A0_pos : 0 < S.P.A0

  /-- `N > 0`. -/
  N_pos : 0 < S.P.Nlay 0

  /-- `sin s > 0`. -/
  sin_pos : 0 < Real.sin s

  /-- `γ = sqrt A0 sin s`. -/
  gam_eq : Real.sqrt S.P.A0 * Real.sin s = γ

  /-- `u0 = N / sqrt A0`. -/
  u0_eq : S.P.Nlay 0 / Real.sqrt S.P.A0 = u0

  /-- The planted state is the arc state with `Theta = seed`. -/
  x0_eq : S.x0 = arcState u0 S.inp.seed

  /-- The seed is negative. -/
  seed_neg : S.inp.seed < 0

namespace GrowthData

/-- The growth rate `γ` is positive. -/
private theorem gamma_pos {pr : SteerProfiles} {S : StageSetup 0} {s γ u0 : ℝ}
    (h : GrowthData pr S s γ u0) :
    0 < γ := by
  rw [← h.gam_eq]
  exact mul_pos (Real.sqrt_pos.2 h.A0_pos) h.sin_pos

end GrowthData

/-- With positive rate and kick range and nonnegative lengths, the length leaf holds. -/
theorem lengths_of_pos (S : StageSetup 0) (hGam : 0 < S.inp.Gam) (hb : 0 ≤ S.inp.blendLen)
    (hst : 0 ≤ S.inp.steerLen) (hl : 0 < S.inp.lamMax) :
    0 ≤ S.inp.blendLen / S.inp.Gam ∧ 0 ≤ S.inp.steerLen / S.inp.Gam ∧ 0 < S.inp.lamMax :=
  ⟨div_nonneg hb hGam.le, div_nonneg hst hGam.le, hl⟩

/-- With slack `0 ≤ slack ≤ CS - 1`, the three phases with growth length `(1 + slack) L / Gam` fit
in the horizon `CS (L + 1 + (1 + 1/Lam)) / Gam`. -/
private theorem fit_of_slack {L Gam Lam CS slack : ℝ} (hL : 0 < L) (hGam : 0 < Gam) (hLam : 0 < Lam)
    (hs0 : 0 ≤ slack) (hs1 : slack ≤ CS - 1) :
    0 < (1 + slack) * L / Gam ∧
      (1 + slack) * L / Gam + 1 / Gam + (1 + 1 / Lam) / Gam ≤
        CS * (L + 1 + (1 + 1 / Lam)) / Gam := by
  refine ⟨div_pos (mul_pos (by linarith) hL) hGam, ?_⟩
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hGam]
  have hLam' : 0 ≤ 1 / Lam := (div_pos one_pos hLam).le
  nlinarith

/-- The planted state lies on the growth arc. -/
private theorem x0_mem_arc {pr : SteerProfiles} {S : StageSetup 0} {s γ u0 : ℝ}
    (h : GrowthData pr S s γ u0) {hG : ℝ} (hh : 0 ≤ hG) : S.x0 ∈ arc u0 S.inp.seed γ hG := by
  rw [h.x0_eq]
  exact plant_mem_arc h.seed_neg.le h.gamma_pos.le hh

/-- Every growth solution from the planted state stays on the growth arc up to the horizon. -/
private theorem growth_mem_arc {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : GrowthData pr S s γ u0) :
    ∀ c ∈ Icc S.tin S.thor, ∀ x : ℝ → StageState 1,
      ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c x → x S.tin = S.x0 →
        ∀ t ∈ Icc S.tin c, x t ∈ arc u0 S.inp.seed γ S.inp.horizon := by
  intro c hc x hsol hx0
  refine Stage1Plant.run_mem_arc pr S.P h.p_eq h.A0_pos h.N_pos.ne' h.gam_eq h.u0_eq h.gamma_pos.le
    hsol h.seed_neg.le (hx0.trans h.x0_eq) ?_
  exact hc.2

/-- Along the virtual growth run, the growth amplitude is `-seed e^{γ (t - tin)}`. -/
private theorem growthAmp_explicit {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 0} {s γ u0 : ℝ} (h : GrowthData pr S s γ u0)
    (hsol : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin S.thor
      (S.virtualGrowth pr th)) :
    ∀ t ∈ Icc S.tin S.thor, S.growthAmp pr th t = -S.inp.seed * Real.exp (γ * (t - S.tin)) := by
  intro t ht
  have := Stage1Plant.run_Pamp_eq pr S.P h.p_eq h.A0_pos h.N_pos.ne' h.gam_eq h.u0_eq hsol
    S.inp.seed
      ((Protocol.StageSetup.StageLeaves.virtualGrowth_self (pr := pr) (th := th)
        (S := S)).trans h.x0_eq) t ht
  unfold growthAmp
  rw [show (Fin.last 0 : Fin 1) = 0 from rfl]
  exact this

/-- If the target is reached by `-seed e^{γ taMax}` within the horizon, the growth amplitude starts
below the target, reaches it by `tin + taMax` and is strictly increasing. -/
private theorem hits_core {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : GrowthData pr S s γ u0) {taMax : ℝ}
    (hsol : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin S.thor
      (S.virtualGrowth pr th))
    (hlow : -S.inp.seed < S.inp.target)
    (hreach : S.inp.target ≤ -S.inp.seed * Real.exp (γ * taMax))
    (h0 : 0 ≤ taMax) (hfit : S.tin + taMax ≤ S.thor) :
    S.growthAmp pr th S.tin < S.inp.target ∧ S.inp.target ≤ S.growthAmp pr th (S.tin + taMax) ∧
      StrictMonoOn (S.growthAmp pr th) (Icc S.tin S.thor) := by
  have htin : S.tin ∈ Icc S.tin S.thor := ⟨le_rfl, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [growthAmp_explicit h hsol S.tin htin, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact hlow
  · rw [growthAmp_explicit h hsol (S.tin + taMax) ⟨by linarith, hfit⟩, add_sub_cancel_left]
    exact hreach
  · have := Stage1Plant.run_Pamp_strictMonoOn pr S.P h.p_eq h.A0_pos h.N_pos.ne' h.gam_eq h.u0_eq
      h.gamma_pos hsol h.seed_neg
        ((Protocol.StageSetup.StageLeaves.virtualGrowth_self (pr := pr) (th := th)
          (S := S)).trans h.x0_eq)
    refine this.congr (fun t _ ↦ ?_)
    unfold growthAmp
    rw [show (Fin.last 0 : Fin 1) = 0 from rfl]

/-- At the hit time the virtual growth run is the arc state with `Theta = -target`. -/
private theorem virtualGrowth_ta_eq {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 0}
    {u0 seed G hG : ℝ} (hrec : S.virtualGrowth pr th (S.ta pr th) ∈ arc u0 seed G hG)
    (hhit : S.growthAmp pr th (S.ta pr th) = S.inp.target) :
    S.virtualGrowth pr th (S.ta pr th) = arcState u0 (-S.inp.target) := by
  obtain ⟨θ, _, hθ⟩ := hrec
  rw [← hθ]
  have : θ = -S.inp.target := by
    unfold growthAmp at hhit
    rw [← hθ, show (Fin.last 0 : Fin 1) = 0 from rfl, Readings.Pamp, Theta_arcState] at hhit
    linarith
  rw [this]

/-- At the hit time the virtual growth run lies on the blend arc starting at `-target`. -/
private theorem virtualGrowth_ta_mem_arc {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 0}
    {u0 seed G hG hB : ℝ} (hrec : S.virtualGrowth pr th (S.ta pr th) ∈ arc u0 seed G hG)
    (hhit : S.growthAmp pr th (S.ta pr th) = S.inp.target) (htarget : 0 ≤ S.inp.target)
    (hG : 0 ≤ G) (hh : 0 ≤ hB) :
    S.virtualGrowth pr th (S.ta pr th) ∈ arc u0 (-S.inp.target) G hB := by
  rw [virtualGrowth_ta_eq hrec hhit]
  exact plant_mem_arc (by linarith) hG hh

/-- Every blend solution from the state at the hit stays on the blend arc up to `t1`. -/
private theorem blend_mem_arc {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : GrowthData pr S s γ u0) (htarget : 0 ≤ S.inp.target)
    (hta : S.virtualGrowth pr th (S.ta pr th) = arcState u0 (-S.inp.target)) :
    ∀ c ∈ Icc (S.ta pr th) (S.t1 pr th), ∀ x : ℝ → StageState 1,
      ODE.SolvesOn (S.preField pr th) (S.U th) (S.ta pr th) c x →
        x (S.ta pr th) = S.virtualGrowth pr th (S.ta pr th) →
          ∀ t ∈ Icc (S.ta pr th) c, x t ∈
            arc u0 (-S.inp.target) γ (S.inp.blendLen / S.inp.Gam) := by
  intro c hc x hsol hx0
  rw [Stage1Controls.preField_eq_growthField] at hsol
  refine Stage1Plant.run_mem_arc pr S.P h.p_eq h.A0_pos h.N_pos.ne' h.gam_eq h.u0_eq h.gamma_pos.le
    hsol (by linarith) (hx0.trans hta) ?_
  exact hc.2

/-- A box list with no observables has no index. -/
private theorem noIndex {B : Boxes 0} (hn : B.n = 0) (i : Fin B.n) : False := by
  have := i.isLt
  omega

/-- For a box list with no observables, being recovered means lying in the compact set. -/
private theorem inRecovered_of_mem {B : Boxes 0} (hn : B.n = 0) {x : StageState 1} (hx : x ∈ B.C) :
    B.InRecovered x :=
  ⟨hx, fun i ↦ (noIndex hn i).elim⟩

/-- A box list with no observables whose compact set is an arc is well formed on the admissible
states. -/
theorem wellFormed_of_arc {B : Boxes 0} (hn : B.n = 0) {u0 seed G hG : ℝ}
    (hC : B.C = arc u0 seed G hG) {th : StageField.Thresholds} {P : Planting 1} {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hdet : th.detLo < 1) (hlen : th.lenLo < 1)
    (hz2 : th.z2Lo < Real.cos s) : B.WellFormed (StageField.Uopen th P) where
  cont := fun i ↦ (noIndex hn i).elim
  lo_strict := fun i ↦ (noIndex hn i).elim
  hi_strict := fun i ↦ (noIndex hn i).elim
  compact := by rw [hC]; exact isCompact_arc u0 seed G hG
  subset := by rw [hC]; exact arc_subset_Uopen hp hdet hlen hz2 u0 seed G hG

/-- With `CS ≥ 1`, the three phases with growth length `L / Gam` fit in the horizon. -/
theorem fit_exact {L Gam Lam CS : ℝ} (hL : 0 < L) (hGam : 0 < Gam) (hLam : 0 < Lam) (hCS : 1 ≤ CS) :
    0 < L / Gam ∧ L / Gam + 1 / Gam + (1 + 1 / Lam) / Gam ≤ CS * (L + 1 + (1 + 1 / Lam)) / Gam := by
  have := fit_of_slack (slack := 0) hL hGam hLam le_rfl (by linarith)
  simpa only [add_zero, one_mul] using this

/-- The planted state lies in the recovered growth box. -/
theorem initG_head {pr : SteerProfiles} {S : StageSetup 0} {s γ u0 : ℝ} (h : GrowthData pr S s γ u0)
    {B : Boxes 0} (hn : B.n = 0) (hC : B.C = arc u0 S.inp.seed γ S.inp.horizon)
    (hh : 0 ≤ S.inp.horizon) : B.InRecovered S.x0 :=
  inRecovered_of_mem hn (hC.symm ▸ x0_mem_arc h hh)

/-- Compact recovery of the growth box: growth runs stay on the growth arc. -/
theorem recoverG_compact_head {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : GrowthData pr S s γ u0) {B : Boxes 0}
    (hC : B.C = arc u0 S.inp.seed γ S.inp.horizon) :
    B.RecoverCompact (StageField.growthField pr S.P) (S.U th) S.tin S.thor S.x0 := by
  intro c hc x hsol hx0 _ t ht
  rw [hC]
  exact growth_mem_arc h c hc x hsol hx0 t ht

/-- The hit leaf: along a recovered growth run the amplitude starts below the target, reaches it by
`tin + taMax` and increases strictly. -/
theorem hits_head {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : GrowthData pr S s γ u0) (B : Boxes 0) {taMax : ℝ}
    (hlow : -S.inp.seed < S.inp.target) (hreach : S.inp.target ≤ -S.inp.seed * Real.exp (γ * taMax))
    (h0 : 0 ≤ taMax) (hfit : S.tin + taMax ≤ S.thor) :
    (∀ t ∈ Icc S.tin S.thor, B.InRecovered (S.virtualGrowth pr th t)) →
      ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin S.thor (S.virtualGrowth pr th) →
        S.growthAmp pr th S.tin < S.inp.target ∧ S.inp.target ≤ S.growthAmp pr th (S.tin + taMax) ∧
          StrictMonoOn (S.growthAmp pr th) (Icc S.tin S.thor) :=
  fun _ hsol ↦ hits_core h hsol hlow hreach h0 hfit

/-- The initial blend leaf: the state at the hit lies in the recovered blend box. -/
theorem initB_head {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : GrowthData pr S s γ u0) {BG BB : Boxes 0}
    (hCG : BG.C = arc u0 S.inp.seed γ S.inp.horizon) (hnB : BB.n = 0)
    (hCB : BB.C = arc u0 (-S.inp.target) γ (S.inp.blendLen / S.inp.Gam))
    (hta : S.ta pr th ∈ Icc S.tin S.thor) (htarget : 0 ≤ S.inp.target)
    (hbl : 0 ≤ S.inp.blendLen / S.inp.Gam) :
    (∀ t ∈ Icc S.tin S.thor, BG.InRecovered (S.virtualGrowth pr th t)) →
      S.growthAmp pr th (S.ta pr th) = S.inp.target →
        BB.InRecovered (S.virtualGrowth pr th (S.ta pr th)) := by
  intro hrec hhit
  have hmem : S.virtualGrowth pr th (S.ta pr th) ∈ arc u0 S.inp.seed γ S.inp.horizon := by
    rw [← hCG]
    exact (hrec _ hta).1
  refine inRecovered_of_mem hnB ?_
  rw [hCB]
  exact virtualGrowth_ta_mem_arc hmem hhit htarget h.gamma_pos.le hbl

/-- Compact recovery of the blend box: blend runs stay on the blend arc. -/
theorem recoverB_compact_head {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : GrowthData pr S s γ u0) {BG BB : Boxes 0}
    (hCG : BG.C = arc u0 S.inp.seed γ S.inp.horizon)
    (hCB : BB.C = arc u0 (-S.inp.target) γ (S.inp.blendLen / S.inp.Gam))
    (hta : S.ta pr th ∈ Icc S.tin S.thor) (htarget : 0 ≤ S.inp.target) :
    (∀ t ∈ Icc S.tin S.thor, BG.InRecovered (S.virtualGrowth pr th t)) →
      S.growthAmp pr th (S.ta pr th) = S.inp.target →
        BB.RecoverCompact (S.preField pr th) (S.U th) (S.ta pr th) (S.t1 pr th)
          (S.virtualGrowth pr th (S.ta pr th)) := by
  intro hrec hhit c hc x hsol hx0 _ t ht
  have hmem : S.virtualGrowth pr th (S.ta pr th) ∈ arc u0 S.inp.seed γ S.inp.horizon := by
    rw [← hCG]
    exact (hrec _ hta).1
  rw [hCB]
  exact blend_mem_arc h htarget (virtualGrowth_ta_eq hmem hhit) c hc x hsol hx0 t ht

end Stage1Leaves
end StageAux
end Skeleton
end AffineCore
