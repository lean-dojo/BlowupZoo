/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
public import AffineCore.Skeleton.Framework.StageSchema
public import AffineCore.Skeleton.Framework.StageAux.ReadoutNumbering
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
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
import Mathlib.Topology.Sheaves.Init

/-!
# Time facts of `HypH` at the next stage

The time clauses of `HypH` (ordering of the stage times, stage length, ramp done, positive clock
sizes) extend from stage `m` to stage `m + 1` once they hold for the new stage (`times_succ`,
`stage_len_succ`, `ramp_done_succ`, `sigma_pos_succ`, all by `forall_lt_succ_of_forall_lt`). For
the new stage they come from the stage conclusions of the protocol (`times_new_of_conclusions`,
`stage_len_new`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseTimes

/-- A property of the stages `a ≤ n < m` that also holds at `m` holds for `a ≤ n < m + 1`. -/
theorem forall_lt_succ_of_forall_lt {Q : ℕ → Prop} {a m : ℕ} (hold : ∀ n, a ≤ n → n < m → Q n)
    (hnew : Q m) : ∀ n, a ≤ n → n < m + 1 → Q n := by
  intro n hn hnm
  rcases Nat.lt_or_ge n m with h | h
  · exact hold n hn h
  · obtain rfl : n = m := by omega
    exact hnew

/-- Extends the ordering `tIn < tA < tOne < tB = tIn (n + 1)` from the stages below `m` to stage
`m`. -/
theorem times_succ {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m)
    (hnew : S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1)) :
    ∀ n, 1 ≤ n → n < m + 1 →
      S.tIn n < S.tA n ∧ S.tA n < S.tOne n ∧ S.tOne n < S.tB n ∧ S.tB n = S.tIn (n + 1) :=
  forall_lt_succ_of_forall_lt H.times hnew

/-- Extends the stage length bound `tB n - tIn n ≤ lenStage / σ_{n-2}` to stage `m`. -/
theorem stage_len_succ {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m)
    (hnew : S.tB m - S.tIn m ≤ C.lenStage / S.sigma (m - 2)) :
    ∀ n, 2 ≤ n → n < m + 1 → S.tB n - S.tIn n ≤ C.lenStage / S.sigma (n - 2) :=
  forall_lt_succ_of_forall_lt H.stage_len hnew

/-- Extends `Γ_n > 0` and `tIn n + 1/Γ_n ≤ tA n` to stage `m`. -/
theorem ramp_done_succ {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m)
    (hnew : 0 < S.Gam P N1 k m ∧ S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ S.tA m) :
    ∀ n, 1 ≤ n → n < m + 1 → 0 < S.Gam P N1 k n ∧ S.tIn n + (S.Gam P N1 k n)⁻¹ ≤ S.tA n :=
  forall_lt_succ_of_forall_lt H.ramp_done hnew

/-- Extends the positivity of the clock sizes to `σ_m`. -/
theorem sigma_pos_succ {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m) (hnew : 0 < S.sigma m) :
    ∀ n, n < m + 1 → 0 < S.sigma n :=
  fun n hn ↦ forall_lt_succ_of_forall_lt (fun n _ ↦ H.sigma_pos n) hnew n n.zero_le hn

/-- Under `HypH` at stage `m`, the planting times increase strictly up to `m`. -/
theorem tIn_lt_tIn_of_lt {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : StageAnalysis.HypH C P N1 k S m) :
    ∀ i j, 1 ≤ i → i < j → j ≤ m → S.tIn i < S.tIn j := by
  intro i j hi hij hjm
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i n with h | h
    · exact (ih h (Nat.le_of_succ_le hjm)).trans (CloseCarry.tIn_lt_succ H n (by omega) (by omega))
    · have : i = n := by omega
      subst this
      exact CloseCarry.tIn_lt_succ H i hi (by omega)

/-- From the stage conclusions of protocol stage `m - 1` and positive phase lengths, the readout
times of stage `m` are ordered and `tB m = tIn (m + 1)`. -/
theorem times_new_of_conclusions (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 1 ≤ m) {D : Protocol.StageSetup.StageRunData (m - 1)}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)) D)
    (hb : 0 <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.blendLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.Gam)
    (hs : 0 <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.steerLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.Gam) :
    (Protocol.readout W P N1 k).tIn m < (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m < (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m < (Protocol.readout W P N1 k).tB m ∧
      (Protocol.readout W P N1 k).tB m = (Protocol.readout W P N1 k).tIn (m + 1) := by
  have hm0 : 0 < m := hm
  rw [ReadoutNumbering.readout_tIn_setup W P N1 k hm0,
      ReadoutNumbering.readout_tA_setup W P N1 k hm0,
    ReadoutNumbering.readout_tOne_setup W P N1 k hm0,
      ReadoutNumbering.readout_tB_setup W P N1 k hm0,
    ← ReadoutNumbering.readout_tB_eq_tIn_next W P N1 k hm0,
      ReadoutNumbering.readout_tB_setup W P N1 k hm0]
  refine ⟨hC.ta_mem.1, ?_, ?_, rfl⟩
  · change _ < _ + _
    linarith
  · change _ < _ + _
    linarith

/-- From the stage conclusions, if `taMax` plus the blend and steer lengths is at most `B`, the
readout stage `m` lasts at most `B`. -/
theorem stage_len_new (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 1 ≤ m) {D : Protocol.StageSetup.StageRunData (m - 1)}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)) D)
    {B : ℝ}
    (hB : D.taMax +
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.blendLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.Gam +
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.steerLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).inp.Gam ≤ B) :
    (Protocol.readout W P N1 k).tB m - (Protocol.readout W P N1 k).tIn m ≤ B := by
  have hm0 : 0 < m := hm
  rw [ReadoutNumbering.readout_tIn_setup W P N1 k hm0,
      ReadoutNumbering.readout_tB_setup W P N1 k hm0]
  have hta := hC.ta_mem.2
  change _ + _ + _ - _ ≤ B
  linarith

end CloseTimes
end StageAux
end Skeleton
end AffineCore
