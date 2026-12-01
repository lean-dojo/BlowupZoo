/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.ClosureOfLeaf
import AffineCore.Skeleton.Framework.StageAux.Stage2QuietBlend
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
# The closure statement at the top stage from the model and sign parts

`closure_of_leaf` gives the closure statement `closure` at stage `j + 1` for leaf data in standing,
from the stage conclusions and the model and sign parts of Lemma 4.14 on the family readouts.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ClosureOfLeafS2

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- For leaf data in standing with the stage conclusions, the model and sign parts of Lemma 4.14 at
every kick give `closure` at stage `j + 1`. -/
theorem closure_of_leaf (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hB : ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ, BlendBox d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hGain : ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ, BlendGain d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (h13 : ∀ lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ, OldStrain d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (h14 : ∀ lam t' : ℝ, SteerReduction d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) lam t')
    (hmodel : ∀ lam t' : ℝ, SteerReductionModel d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) lam t')
    (hsigns : ∀ lam t' : ℝ, SteerReductionSigns d.W d.L d.P d.eps d.epsS d.N1 d.k
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) lam t') :
    Closure d.W d.L d.P d.eps d.epsS d.N1 d.k (d.j + 1) :=
  ClosureOfLeaf.closure_of_leaf d hst hC hB hGain h13 h14 hmodel hsigns
    (fun h2 ↦ Stage2QuietBlend.parent_quiet_blend d hst (by omega) hC)

end ClosureOfLeafS2
end StageAux
end Skeleton
end AffineCore
