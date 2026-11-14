/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.ReadoutAt
import AffineCore.Framework.ODE.Flow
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
# Unfolding the planting of each stage

Equations that unfold the protocol one stage at a time: stage `n + 1` starts at the end `tB` of
stage `n`, from the planted state built on the final state of stage `n`, with the planting `P`
extended by the new layer and the inputs read off the schedule at the scales of the history. The
zero stage starts from the initial history `H0`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Protocol

/-- The stage trajectory starts at the planted state. -/
theorem traj_tin (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) :
    S.traj pr th S.tin = S.x0 := ODE.flow_self

/-- The setup of stage `n` starts at the planting time `tIn n`. -/
theorem stageSetup_tin (pd : ProtocolData) (n : ℕ) : (Readout.stageSetup pd n).tin =
    Readout.tIn pd n := by rfl

/-- The setup of stage `n + 1` is built from the history advanced by the output of stage `n`. -/
theorem stageSetup_succ (pd : ProtocolData) (n : ℕ) :
    Readout.stageSetup pd (n + 1) =
      setupFrom pd.pr pd.schedule (advance (Readout.hist pd n) (Readout.stageOut pd n)) := by rfl

/-- Stage `n + 1` is planted when stage `n` ends. -/
theorem tIn_succ (pd : ProtocolData) (n : ℕ) : Readout.tIn pd (n + 1) = Readout.tB pd n := by rfl

/-- The initial state of stage `n + 1` is the planted state on top of the final state of stage `n`
at its end `tb`. -/
theorem stageSetup_succ_x0 (pd : ProtocolData) (n : ℕ) :
    (Readout.stageSetup pd (n + 1)).x0 =
      plantState pd.pr (Readout.stageSetup pd (n + 1)).inp (Readout.stageSetup pd (n + 1)).P
        (Readout.tIn pd (n + 1))
        ((Readout.stageSetup pd n).traj pd.pr pd.th
          ((Readout.stageSetup pd n).tb pd.pr pd.th)) := by rfl

/-- The planting of stage `n + 1` extends that of stage `n` by a layer with direction
`unitAt sAngle`, frequency `Nlay`, planting time `tIn (n + 1)` and rate `Gam`, all from the inputs
of stage `n + 1`. -/
theorem stageSetup_succ_P (pd : ProtocolData) (n : ℕ) :
    (Readout.stageSetup pd (n + 1)).P =
      (Readout.stageSetup pd n).P.plant (Mat2.unitAt (Readout.stageSetup pd (n + 1)).inp.sAngle)
        (Readout.stageSetup pd (n + 1)).inp.Nlay (Readout.tIn pd (n + 1))
          (Readout.stageSetup pd (n + 1)).inp.Gam := by rfl

/-- The last scale stored in the history after stage `n` is the scale `sigma` of stage `n`. -/
theorem hist_succ_sigmaLast (pd : ProtocolData) (n : ℕ) :
    (Readout.hist pd (n + 1)).sigmaLast = Readout.sigma pd n := by rfl

/-- The previous scale stored in the history after stage `n` is the last scale before it. -/
theorem hist_succ_sigmaPrev (pd : ProtocolData) (n : ℕ) :
    (Readout.hist pd (n + 1)).sigmaPrev = (Readout.hist pd n).sigmaLast := by rfl

/-- The first stage starts at the start time of the initial history. -/
theorem stageSetup_zero_tin (pd : ProtocolData) : (Readout.stageSetup pd 0).tin = pd.H0.tin := by
  rfl

/-- The planting of the first stage extends the initial planting by the first layer. -/
theorem stageSetup_zero_P (pd : ProtocolData) :
    (Readout.stageSetup pd 0).P =
      pd.H0.P.plant (Mat2.unitAt (Readout.stageSetup pd 0).inp.sAngle)
        (Readout.stageSetup pd 0).inp.Nlay
        pd.H0.tin (Readout.stageSetup pd 0).inp.Gam := by rfl

/-- The initial state of the first stage is the planted state on top of the initial state. -/
theorem stageSetup_zero_x0 (pd : ProtocolData) :
    (Readout.stageSetup pd 0).x0 =
      plantState pd.pr (Readout.stageSetup pd 0).inp (Readout.stageSetup pd 0).P pd.H0.tin
        pd.H0.state := by rfl

/-- The first planting time is the start time of the initial history. -/
theorem tIn_zero (pd : ProtocolData) : Readout.tIn pd 0 = pd.H0.tin := by rfl

end Protocol
end AffineCore
