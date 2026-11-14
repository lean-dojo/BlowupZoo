/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Instance
import AffineCore.Skeleton.Framework.PlantBridge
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
# Readout layers and protocol stages

The readout numbers layers from `1` and the protocol numbers stages from `0`: for `m ≥ 1` the times
`tIn`, `tA`, `tOne`, `tB` and the scale `sigma` of readout layer `m` are those of stage `m - 1`,
either as readouts of the protocol data or as the times `tin`, `ta`, `t1`, `tb` and scale of its
setup. The steer of layer `m` ends when layer `m + 1` is planted.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ReadoutNumbering

/-- For `m ≥ 1`, layer `m` is planted at the planting time of stage `m - 1`. -/
private theorem readout_tIn (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tIn m =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (m - 1) := by
  change (if m = 0 then (0 : ℝ) else _) = _
  rw [ite_eq_right hm.ne']

/-- For `m ≥ 1`, the hit time of layer `m` is that of stage `m - 1`. -/
theorem readout_tA (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tA m =
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) (m - 1) := by
  change (if m = 0 then (0 : ℝ) else _) = _
  rw [ite_eq_right hm.ne']

/-- For `m ≥ 1`, the blend of layer `m` ends when that of stage `m - 1` does. -/
theorem readout_tOne (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tOne m =
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) (m - 1) := by
  change (if m = 0 then (0 : ℝ) else _) = _
  rw [ite_eq_right hm.ne']

/-- For `m ≥ 1`, the steer of layer `m` ends when that of stage `m - 1` does. -/
theorem readout_tB (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tB m =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) (m - 1) := by
  change (if m = 0 then (0 : ℝ) else _) = _
  rw [ite_eq_right hm.ne']

/-- For `m ≥ 1`, the scale of layer `m` is the scale of stage `m - 1`. -/
private theorem readout_sigma (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).sigma m =
      Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) (m - 1) := by
  change (if m = 0 then P.sigma0 else _) = _
  rw [ite_eq_right hm.ne']

/-- For `m ≥ 1`, layer `m` is planted at the start `tin` of the setup of stage `m - 1`. -/
theorem readout_tIn_setup (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tIn m =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).tin := by
  rw [readout_tIn W P N1 k hm]
  rfl

/-- For `m ≥ 1`, the hit time of layer `m` is `ta` of the setup of stage `m - 1`. -/
theorem readout_tA_setup (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tA m =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
  rw [readout_tA W P N1 k hm]
  rfl

/-- For `m ≥ 1`, the end of the blend of layer `m` is `t1` of the setup of stage `m - 1`. -/
theorem readout_tOne_setup (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tOne m =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
  rw [readout_tOne W P N1 k hm]
  rfl

/-- For `m ≥ 1`, the end of the steer of layer `m` is `tb` of the setup of stage `m - 1`. -/
theorem readout_tB_setup (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).tB m =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
  rw [readout_tB W P N1 k hm]
  rfl

/-- For `m ≥ 1`, the scale of layer `m` is the scale `sigma` of the setup of stage `m - 1`. -/
theorem readout_sigma_setup (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (Protocol.readout W P N1 k).sigma m =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)).sigma
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
  rw [readout_sigma W P N1 k hm]
  rfl

/-- For `m ≥ 1`, the steer of layer `m` ends when layer `m + 1` is planted. -/
theorem readout_tB_eq_tIn_next (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hm : 0 < m) : (Protocol.readout W P N1 k).tB m = (Protocol.readout W P N1 k).tIn (m + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [readout_tB W P N1 k hm, readout_tIn W P N1 k (Nat.succ_pos _), Nat.succ_sub_one,
    Nat.succ_sub_one, Protocol.tIn_succ]

end ReadoutNumbering
end StageAux
end Skeleton
end AffineCore
