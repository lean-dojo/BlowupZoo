/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GenRowsPlus
public import AffineCore.Skeleton.Framework.StageAux.GenRowsH4
public import AffineCore.Skeleton.Framework.StageAux.CloseStep
import AffineCore.Skeleton.Framework.StageAux.CloseTimes
public import AffineCore.Skeleton.Leaves.R05
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Continuing Lemma S (+) and (H4) across a generic stage

The parts `LandingBounds` and `CoefficientBounds` of Lemma S are proved by induction on the stages,
as statements `LandingBoundsUpTo` and `CoefficientBoundsUpTo` up to a time. `continue_plus` and
`continue_H4` extend them from `tIn m` to `tB m`, given the stage statements `PlusStatements`
(closure, root, landing values, the top pair bound) and `H4Statements` (coefficient windows,
tracking, rates, hit time, planting, steer masses, tails), and the sign facts `StageSigns` and
`HoldSigns` of the stage.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenContinue

/-- The statements at stage `m` that give the (+) clauses of Lemma S: closure, the family at the
selected kick, the root and landing values, and `Θ < 0` with `|Ω| ≤ (1 + kTopPair εs) N Pamp / σ` up
to `tOne`. -/
structure PlusStatements (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : Prop where
  /-- Every admissible kick satisfies the stage bootstrap and the recovered blend and steer
  bounds. -/
  closure : StageAnalysis.Closure W L P ε εs N1 k m
  /-- At the selected kick, the family trajectory agrees with the protocol readout on the stage
  interval. -/
  familyAtLam : StageAnalysis.FamilyAtLam W P N1 k m
  /-- The selected kick is the least landing-vorticity zero, with the endpoint signs, continuity
  and kick-size bounds of `Root`. -/
  root : StageAnalysis.Root W L P εs N1 k m
  /-- The newest layer lands flat with zero vorticity and the stated angle, length, gain and
  previous-layer vorticity bounds. -/
  landingValues : StageAnalysis.LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m
  /-- Through `tOne m`, `Theta_m < 0` and `|Omega|` is at most
  `(1+kTopPair*εs)*N*Pamp/sigma_(m-1)`. -/
  topPair : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tOne m),
    (Protocol.readout W P N1 k).Theta m t < 0 ∧ |(Protocol.readout W P N1 k).Omega m t| ≤
      (1 + L.kTopPair * εs) * N P N1 m * (Protocol.readout W P N1 k).Pamp m t /
      (Protocol.readout W P N1 k).sigma (m - 1)

/-- The statements at stage `m` that give the (H4) clauses of Lemma S: the coefficient windows,
slope tracking and coefficient rates on the growth window, the hit time, the planted slope, the
steer masses of `ahat` and `bhat`, and the tails `HoldTails`. -/
structure H4Statements (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : Prop where
  /-- On `[tIn m,tA m]`, both coefficients are positive, `sqrt(a*b)` lies in the scaled window
  `(1±kGamma*εs)*Gam`, and `(N/sigma_(m-1))/sqrt(b/a)` lies within `kEigen*εs` of one. -/
  coeff : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
    0 < (Protocol.readout W P N1 k).acoef P N1 k m t ∧
    0 < (Protocol.readout W P N1 k).bcoef P N1 m t ∧
    (Window.relTol (L.kGamma * εs)).MemScaled ((Protocol.readout W P N1 k).Gam P N1 k m)
      (Real.sqrt ((Protocol.readout W P N1 k).acoef P N1 k m t *
        (Protocol.readout W P N1 k).bcoef P N1 m t)) ∧
    (Window.relTol (L.kEigen * εs)).Mem
      ((N P N1 m / (Protocol.readout W P N1 k).sigma (m - 1)) /
        Real.sqrt ((Protocol.readout W P N1 k).bcoef P N1 m t /
          (Protocol.readout W P N1 k).acoef P N1 k m t))
  /-- On `[tIn m,tA m]`, the slope divided by `sqrt(b/a)` lies within `kTrack*εs` of one. -/
  track : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
    (Window.relTol (L.kTrack * εs)).Mem ((Protocol.readout W P N1 k).slope m t /
      Real.sqrt ((Protocol.readout W P N1 k).bcoef P N1 m t /
        (Protocol.readout W P N1 k).acoef P N1 k m t))
  /-- On the growth interval, derivatives within that interval satisfy `|a′/a|+|b′/b| ≤
  2*kLogCoef*εs*Gam/logGain`; both derivatives vanish when `m ≤ 2`. -/
  rates : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
    ∃ da db : ℝ,
    HasDerivWithinAt ((Protocol.readout W P N1 k).acoef P N1 k m) da
      (Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m)) t ∧
    HasDerivWithinAt ((Protocol.readout W P N1 k).bcoef P N1 m) db
      (Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m)) t ∧
    |da / (Protocol.readout W P N1 k).acoef P N1 k m t| + |db / (Protocol.readout W P N1 k).bcoef P
        N1 m t| ≤ 2 * L.kLogCoef * εs * (Protocol.readout W P N1 k).Gam P N1 k m /
        logGain P N1 k m ∧
    (m ≤ 2 → da = 0 ∧ db = 0)
  /-- The growth duration is at most `(1+kTau*εs)*logGain/Gam`. -/
  hit : (Protocol.readout W P N1 k).tA m - (Protocol.readout W P N1 k).tIn m ≤
        (1 + L.kTau * εs) * (logGain P N1 k m / (Protocol.readout W P N1 k).Gam P N1 k m)
  /-- At planting, `Omega` equals `sqrt(b/a)*Theta` for the newest layer. -/
  plant : (Protocol.readout W P N1 k).Omega m ((Protocol.readout W P N1 k).tIn m) =
    Real.sqrt ((Protocol.readout W P N1 k).bcoef P N1 m ((Protocol.readout W P N1 k).tIn m) /
        (Protocol.readout W P N1 k).acoef P N1 k m ((Protocol.readout W P N1 k).tIn m)) *
        (Protocol.readout W P N1 k).Theta m ((Protocol.readout W P N1 k).tIn m)
  /-- On `[tA m,tB m]`, the absolute coefficient masses are integrable and bounded by
  `2+kSteerMass*εs` and `2+cLam*(1+kSteerMass*εs)`. -/
  mass : IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).ahat P N1 k m t|) volume
        ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) ∧
    IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).bhat m t|) volume
        ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) ∧
    (∫ t in ((Protocol.readout W P N1 k).tA m)..((Protocol.readout W P N1 k).tB m),
        |(Protocol.readout W P N1 k).ahat P N1 k m t|) ≤ 2 + L.kSteerMass * εs ∧
    (∫ t in ((Protocol.readout W P N1 k).tA m)..((Protocol.readout W P N1 k).tB m),
        |(Protocol.readout W P N1 k).bhat m t|) ≤ 2 + P.cLam * (1 + L.kSteerMass * εs)
  /-- The older-layer coefficient tails are interval integrable and satisfy the per-stage and
  cumulative integral bounds of Step H (vii). -/
  tails : StageAnalysis.HoldTails L P N1 k (Protocol.readout W P N1 k) m

/-- Order and sign facts of stage `m`: ordered times, the earlier layers planted, positive length,
`tB ≤ tIn (m + 1)`, `σ_{m-1} > 0` and nonnegative scales. -/
structure StageSigns (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) : Prop where
  /-- The stage times satisfy `tIn m ≤ tA m ≤ tOne m ≤ tB m`. -/
  times : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
    (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
    (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m
  /-- Every layer `1 ≤ i ≤ m-1` was planted strictly before the current planting time. -/
  chain : StageAnalysis.PlantedBefore (Protocol.readout W P N1 k)
    ((Protocol.readout W P N1 k).tIn m) (m - 1)
  /-- The stage interval from planting to landing has positive length. -/
  nondeg : (Protocol.readout W P N1 k).tIn m < (Protocol.readout W P N1 k).tB m
  /-- The current landing occurs no later than the next planting. -/
  next : (Protocol.readout W P N1 k).tB m ≤ (Protocol.readout W P N1 k).tIn (m + 1)
  /-- The previous layer's clock scale is positive. -/
  sigma_pos : 0 < (Protocol.readout W P N1 k).sigma (m - 1)
  /-- The current steering scale is nonnegative. -/
  varpi_nonneg : 0 ≤ (Protocol.readout W P N1 k).varpi P N1 k m
  /-- The log gain times the sine of the current tilt is nonnegative. -/
  Lsin_nonneg : 0 ≤ logGain P N1 k m * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k m)
  /-- The current layer's frequency scale is nonnegative. -/
  N_nonneg : 0 ≤ N P N1 m
  /-- The top-vorticity comparison constant is nonnegative. -/
  cv_nonneg : 0 ≤ W.cv
  /-- The current tilt scale is nonnegative. -/
  sTilt_nonneg : 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k m
  /-- The current growth rate is nonnegative. -/
  Gam_nonneg : 0 ≤ (Protocol.readout W P N1 k).Gam P N1 k m
  /-- The current log gain is positive. -/
  L_pos : 0 < logGain P N1 k m

/-- Facts about the holds of the earlier stages: their times, `sin s_i ≥ 0` and
`(1 + kHoldMass εs) sin s_i ≤ Ch`, the hold step `HoldAfterLanding`, and the schedule bound on the
tails. -/
structure HoldSigns (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) : Prop where
  /-- For each `1 ≤ i` with `i+1 ≤ m`, the hold interval `[tB i,tA(i+1)]` ends no later than `tB
  m`. -/
  hold_times : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m → (Protocol.readout W P N1 k).tB i ≤
    (Protocol.readout W P N1 k).tA (i + 1) ∧ (Protocol.readout W P N1 k).tA (i + 1) ≤
    (Protocol.readout W P N1 k).tB m
  /-- The sine of each earlier layer's tilt is nonnegative. -/
  sin_nonneg : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m →
    0 ≤ Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i)
  /-- Each earlier hold-mass allowance `(1+kHoldMass*εs)*sin(sTilt_i)` is at most `Ch`. -/
  sin_Ch : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m →
    (1 + L.kHoldMass * εs) * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i) ≤ W.Ch
  /-- Each earlier layer remains flat under feedback with the coefficient-mass bound of Step H
  (i). -/
  holds : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m → StageAnalysis.HoldAfterLanding L P εs N1 k
      (Protocol.readout W P N1 k) i
  /-- For every earlier layer, the tilt and inverse-clock tail allowance is at most
  `4*kTail*εs`. -/
  tail_sched : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m →
    L.kTail * ((Protocol.readout W P N1 k).sTilt P N1 k i / SkeletonReadout.L P N1 k (i + 1) +
      (Protocol.readout W P N1 k).sTilt P N1 k (i + 1)) +
      L.kTail * ((Protocol.readout W P N1 k).sTilt P N1 k i +
        (Protocol.readout W P N1 k).sTilt P N1 k (i + 1)) *
        (Protocol.readout W P N1 k).sigma (i - 1) *
        ∑ n ∈ Finset.Ico (i + 2) (m + 1), ((Protocol.readout W P N1 k).sigma (n - 2))⁻¹ ≤
          4 * L.kTail * εs

/-- The steer mass clauses of `H4Statements` from the statement `steerMasses`. -/
theorem mass_of_steerMasses {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (hsm : StageAnalysis.SteerMasses W L P εs N1 k m)
    (hlam : (Protocol.readout W P N1 k).lam m ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m))
    (hab : (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tB m)
    (heq : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).ahat P N1 k m t =
        (Protocol.readout W P N1 k).ahat P N1 k m t ∧
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).bhat m t =
        (Protocol.readout W P N1 k).bhat m t) :
    IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).ahat P N1 k m t|) volume
      ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) ∧
    IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).bhat m t|) volume
      ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) ∧
    (∫ t in ((Protocol.readout W P N1 k).tA m)..((Protocol.readout W P N1 k).tB m),
      |(Protocol.readout W P N1 k).ahat P N1 k m t|) ≤ 2 + L.kSteerMass * εs ∧
    (∫ t in ((Protocol.readout W P N1 k).tA m)..((Protocol.readout W P N1 k).tB m),
      |(Protocol.readout W P N1 k).bhat m t|) ≤ 2 + P.cLam * (1 + L.kSteerMass * εs) := by
  obtain ⟨hIa, hIb, -, hA, hB, -⟩ := hsm _ hlam
  have hIcc : uIcc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) =
      Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) := uIcc_of_le hab
  have hea :
      EqOn (fun t ↦
        |(Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).ahat P N1 k m t|)
      (fun t ↦ |(Protocol.readout W P N1 k).ahat P N1 k m t|)
        (uIcc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m)) :=
        fun t ht ↦ by
    grind
  have heb :
      EqOn (fun t ↦
        |(Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).bhat m t|)
      (fun t ↦ |(Protocol.readout W P N1 k).bhat m t|)
        (uIcc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m)) :=
        fun t ht ↦ by
    grind
  have hIoc : ∀ {f g : ℝ → ℝ},
      EqOn f g (uIcc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m)) →
      IntervalIntegrable f volume ((Protocol.readout W P N1 k).tA m)
      ((Protocol.readout W P N1 k).tB m) →
      IntervalIntegrable g volume ((Protocol.readout W P N1 k).tA m)
        ((Protocol.readout W P N1 k).tB m) := fun hfg hf ↦
    hf.congr (hfg.mono uIoc_subset_uIcc)
  refine ⟨hIoc hea hIa, hIoc heb hIb, ?_, ?_⟩
  · rw [← intervalIntegral.integral_congr hea]; exact hA
  · rw [← intervalIntegral.integral_congr heb]; exact hB

/-- Every frequency `N (m + 1)` of the tower is positive when `N1 > 0`. -/
theorem N_succ_pos (P : DesignParams) {N1 : ℝ} (hN1 : 0 < N1) : ∀ m : ℕ, 0 < N P N1 (m + 1)
  | 0 => by change 0 < N1; exact hN1
  | m + 1 => by
      change 0 < N P N1 (m + 1) ^ Q P (m + 2)
      exact pow_pos (N_succ_pos P hN1 m) _

/-- For `m ≥ 2` the steering scale is `ϖ = logGain s`. -/
private theorem varpi_eq (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 2 ≤ m) :
    S.varpi P N1 k m = logGain P N1 k m * S.sTilt P N1 k m := by
  unfold SkeletonReadout.varpi SkeletonReadout.sTilt tiltAmplitude
  rw [ite_eq_right (by omega)]

/-- `StageSigns` at stage `m ≥ 2` from `HypH`, the time facts and the schedule facts. -/
theorem stageSigns_of (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m) (C : StageAnalysis.HypConsts)
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) m)
    (hT : CloseStep.TimesFacts C P N1 k (Protocol.readout W P N1 k) m)
    (hsched : Leaves.SchedFacts P N1 k (Protocol.readout W P N1 k) (m - 1))
    (hschedBelow : ∀ n : ℕ, n < m - 1 → Leaves.SchedFacts P N1 k (Protocol.readout W P N1 k) n)
    (hN1 : 0 < N1) (hcv : 0 ≤ W.cv) :
    StageSigns W L P εs N1 k m := by
  obtain ⟨h1, h2, h3, h4⟩ := hT.times_new
  have hsch : Leaves.SchedFacts P N1 k (Protocol.readout W P N1 k) (m - 1) := hsched
  have hm1 : m - 1 + 1 = m := by omega
  have hL0 : 0 < logGain P N1 k m := by have := hsch.logGain_pos; rwa [hm1] at this
  have hs0 : 0 < (Protocol.readout W P N1 k).sTilt P N1 k m := by
    have := hsch.sTilt_pos; rwa [hm1] at this
  have hsπ : (Protocol.readout W P N1 k).sTilt P N1 k m < Real.pi / 2 := by
    have := hsch.sTilt_lt; rwa [hm1] at this
  have hΓ0 : 0 < (Protocol.readout W P N1 k).Gam P N1 k m := by
    have := hsch.Gam_pos; rwa [hm1] at this
  have hsin : 0 < Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k m) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (hsπ.trans (by linarith [Real.pi_pos]))
  have htilt : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m → 0 < (Protocol.readout W P N1 k).sTilt P N1 k i ∧
      (Protocol.readout W P N1 k).sTilt P N1 k i < Real.pi / 2 := by
    intro i hi him
    rcases Nat.lt_or_ge i (m - 1) with hlt | hge
    · have hsf := hschedBelow (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      exact ⟨by have := hsf.sTilt_pos; rwa [e] at this, by have := hsf.sTilt_lt; rwa [e] at this⟩
    · have : i = m - 1 := by omega
      subst this
      have hsf := hschedBelow (m - 1 - 1) (by omega)
      have e : m - 1 - 1 + 1 = m - 1 := by omega
      exact ⟨by have := hsf.sTilt_pos; rwa [e] at this, by have := hsf.sTilt_lt; rwa [e] at this⟩
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ m → (Protocol.readout W P N1 k).tIn a ≤
      (Protocol.readout W P N1 k).tIn b := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact (CloseTimes.tIn_lt_tIn_of_lt hH a b ha h hb).le
  refine
    { times := ⟨h1.le, h2.le, h3.le⟩
      chain := fun i hi him ↦ CloseTimes.tIn_lt_tIn_of_lt hH i m hi (by omega) le_rfl
      nondeg := h1.trans (h2.trans h3)
      next := h4.le
      sigma_pos := hH.sigma_pos (m - 1) (by omega)
      varpi_nonneg := by rw [varpi_eq _ P N1 k hm]; exact mul_nonneg hL0.le hs0.le
      Lsin_nonneg := mul_nonneg hL0.le hsin.le
      N_nonneg := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        exact (N_succ_pos P hN1 j).le
      cv_nonneg := hcv
      sTilt_nonneg := hs0.le
      Gam_nonneg := hΓ0.le
      L_pos := hL0 }

/-- `HoldSigns` at stage `m ≥ 2` from `HypH`, the hold steps of the earlier stages and the schedule
bounds. -/
theorem holdSigns_of (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m) (C : StageAnalysis.HypConsts)
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) m)
    (hT : CloseStep.TimesFacts C P N1 k (Protocol.readout W P N1 k) m)
    (hschedBelow : ∀ n : ℕ, n < m - 1 → Leaves.SchedFacts P N1 k (Protocol.readout W P N1 k) n)
    (hSE : StageAnalysis.SmallEnough W L P ε εs) (hL : L.Valid) (hεs : 0 ≤ εs)
    (hs_eps : ∀ i : ℕ, 2 ≤ i → i + 1 ≤ m →
      Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i) ≤ εs)
    (hholds : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m → StageAnalysis.HoldAfterLanding L P εs N1 k
        (Protocol.readout W P N1 k) i)
    (htail : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m →
      L.kTail * ((Protocol.readout W P N1 k).sTilt P N1 k i / SkeletonReadout.L P N1 k (i + 1) +
        (Protocol.readout W P N1 k).sTilt P N1 k (i + 1)) +
        L.kTail * ((Protocol.readout W P N1 k).sTilt P N1 k i +
          (Protocol.readout W P N1 k).sTilt P N1 k (i + 1)) *
          (Protocol.readout W P N1 k).sigma (i - 1) *
          ∑ n ∈ Finset.Ico (i + 2) (m + 1), ((Protocol.readout W P N1 k).sigma (n - 2))⁻¹ ≤
            4 * L.kTail * εs) :
    HoldSigns W L P εs N1 k m := by
  obtain ⟨h1, h2, h3, _⟩ := hT.times_new
  have htilt : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m → 0 < (Protocol.readout W P N1 k).sTilt P N1 k i ∧
      (Protocol.readout W P N1 k).sTilt P N1 k i < Real.pi / 2 := by
    intro i hi him
    have hsf := hschedBelow (i - 1) (by omega)
    have e : i - 1 + 1 = i := by omega
    exact ⟨by have := hsf.sTilt_pos; rwa [e] at this, by have := hsf.sTilt_lt; rwa [e] at this⟩
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ m → (Protocol.readout W P N1 k).tIn a ≤
      (Protocol.readout W P N1 k).tIn b := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact (CloseTimes.tIn_lt_tIn_of_lt hH a b ha h hb).le
  refine
    { hold_times := fun i hi him ↦ ?_
      sin_nonneg := fun i hi him ↦ ?_
      sin_Ch := fun i hi him ↦ ?_
      holds := hholds
      tail_sched := htail }
  · obtain ⟨-, -, -, hBi⟩ := hH.times i hi (by omega)
    rcases Nat.lt_or_ge (i + 1) m with hlt | hge
    · obtain ⟨a1, a2, a3, a4⟩ := hH.times (i + 1) (by omega) hlt
      refine ⟨by rw [hBi]; exact a1.le, ?_⟩
      have : (Protocol.readout W P N1 k).tIn (i + 1 + 1) ≤ (Protocol.readout W P N1 k).tIn m :=
        hmono _ _ (by omega) (by omega) le_rfl
      linarith
    · have : i + 1 = m := by omega
      rw [this] at hBi ⊢
      exact ⟨by rw [hBi]; exact h1.le, (h2.trans h3).le⟩
  · obtain ⟨p, q⟩ := htilt i hi him
    exact (Real.sin_pos_of_pos_of_lt_pi p (q.trans (by linarith [Real.pi_pos]))).le
  · rcases Nat.lt_or_ge i 2 with hi1 | hi2
    · have : i = 1 := by omega
      subst this
      have e : (Protocol.readout W P N1 k).sTilt P N1 k 1 = P.sStar := by rfl
      rw [e]; exact hSE.holdMass1_window
    · have hK : 0 ≤ 1 + L.kHoldMass * εs := by have := mul_nonneg hL.kHoldMass_pos.le hεs; linarith
      exact (mul_le_mul_of_nonneg_left (hs_eps i hi2 him) hK).trans hSE.holdMass_window

/-- Extends `LandingBoundsUpTo` from `tIn m` to `tB m` with the stage signs and the plus
statements. -/
theorem continue_plus {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ} (hm : 2 ≤ m) (hSE : StageAnalysis.SmallEnough W L P ε εs)
    (hS : StageSigns W L P εs N1 k m) (hCS : PlusStatements W L P ε εs N1 k m)
    (hprev : StageAnalysis.LandingBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn m)) :
    StageAnalysis.LandingBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tB m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hchain : StageAnalysis.PlantedBefore (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (j + 1)) j := by
    have := hS.chain; rwa [show j + 1 - 1 = j from rfl] at this
  exact GenUpToB.plus_upTo_succ_of_items hprev hchain hS.nondeg hS.next
    (GenRowsPlus.plusItem_of_statements W L P ε εs N1 k (j + 1) hm hSE hS.times hS.sigma_pos
      hS.varpi_nonneg
      hS.Lsin_nonneg hS.N_nonneg hS.cv_nonneg hS.sTilt_nonneg hCS.closure hCS.familyAtLam hCS.root
      hCS.landingValues hCS.topPair)

/-- Extends `CoefficientBoundsUpTo` from `tIn m` to `tB m` with the stage and hold signs and the
(H4) statements. -/
theorem continue_H4 {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {m : ℕ} (hm : 2 ≤ m) (hSE : StageAnalysis.SmallEnough W L P ε εs)
    (hΛ1 : 0 < P.Lambda1) (hS : StageSigns W L P εs N1 k m) (hHd : HoldSigns W L P εs N1 k m)
    (hCS : H4Statements W L P ε εs N1 k m)
    (hprev : StageAnalysis.CoefficientBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn m)) :
    StageAnalysis.CoefficientBoundsUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tB m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hchain : StageAnalysis.PlantedBefore (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (j + 1)) j := by
    have := hS.chain; rwa [show j + 1 - 1 = j from rfl] at this
  refine GenUpToB.H4_upTo_succ_of_items hprev hchain hS.nondeg hS.next
    (GenRowsH4.h4Static_of_statements W L P ε εs N1 k (j + 1) hm hSE hΛ1 ⟨hS.times.1,
      hS.times.2.1.trans hS.times.2.2⟩
      hS.Gam_nonneg hS.L_pos hCS.coeff hCS.track hCS.rates hCS.hit hCS.plant hCS.mass) ?_
  intro i hi hij
  exact GenRowsH4.h4Tail_of_statements W L P ε εs N1 k (j + 1) i hi (by omega) hSE
      (hHd.hold_times i hi (by omega))
    (hHd.sin_nonneg i hi (by omega)) (hHd.sin_Ch i hi (by omega))
      (hHd.holds i hi (by omega)) hCS.tails
    (hHd.tail_sched i hi (by omega))

end GenContinue
end StageAux
end Skeleton
end AffineCore
