/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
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
# Standing assumptions and slots of a generic stage

A generic stage `n + 1 ≥ 2` of the induction of Lemma S is entered with the pre-standing assumptions
`GenPreStanding` (letters in range and dominated, `ε` and `εs` small, model links, admissible `k`,
schedule facts, `hypH` up to `n + 1` and no defaults below). `GenClosedStanding` adds what the
closing argument provides at that stage: no default, the stage index on the window, the instances of
the step statements at every kick and the closure statement. A slot is a proposition quantified over
all letters that a later module proves once: `GenDictSlot`, `GenModelHypSlot`, `GenSteerHypSlot`
here.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenSlots

/-- The standing assumptions at a generic stage `n + 1` once it is closed: those of
`GenPreStanding`, no default at stage `n`, the stage index on `[tIn, tB]`, the instances of the
growth, blend and steer steps and of Lemmas 4.13 and 4.14 on the family readouts, and the closure
statement. -/
structure GenClosedStanding (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The window letters satisfy their range conditions. -/
  hW : W.Valid
  /-- The stage estimate constants satisfy their positivity conditions. -/
  hL : L.Valid
  /-- The stage constants dominate the required expressions in the window and design letters. -/
  hDom : L.Dominates W P
  /-- The design profiles, supports, sizes and derivative bounds satisfy Admissible. -/
  hP : P.Admissible
  /-- The design and window letters satisfy their compatibility inequalities. -/
  hPW : P.Compatible W
  /-- The global error ε is positive. -/
  hε : 0 < ε
  /-- The global error is at most each of 1/4, s_*, and Ctl. -/
  hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl
  /-- The stage error εs is positive. -/
  hεs : 0 < εs
  /-- The two errors satisfy the stage smallness inequalities against the letters. -/
  hsmall : StageAnalysis.SmallEnough W L P ε εs
  /-- The steering model links are available for the chosen letters and stage error. -/
  ml : StageAnalysis.ModelLinks W L P εs
  /-- At every stage m ≥ 1, the derivative count k_m is at most Q_m/120. -/
  hk : KAdmissible P k
  /-- The protocol readout gradient scales satisfy the schedule inequalities. -/
  hschedF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma
  /-- The protocol stage index n is at least one, so readout stage n+1 is generic. -/
  hn : 1 ≤ n
  /-- Protocol stage n uses its constructed trajectory rather than a default. -/
  noDefault : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
    (Protocol.protocolData W.CS P N1 k).th
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n)
  /-- The induction hypothesis hypH holds at every readout stage 2 ≤ j ≤ n. -/
  hHbelow : ∀ j : ℕ, 2 ≤ j → j ≤ n → StageAnalysis.hypH W L P ε εs N1 k
      (Protocol.readout W P N1 k) j
  /-- No protocol stage j < n falls back to a default trajectory. -/
  noDefaultBelow : ∀ j : ℕ, j < n →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j)
  /-- The induction hypothesis hypH holds at the current readout stage n+1. -/
  hH : StageAnalysis.hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1)
  /-- On [tIn(n+1), tB(n+1)), the protocol stage index is n. -/
  hidx0 :
    ∀ t ∈ Set.Ico ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB
      (n + 1)), Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n
  /-- At tB(n+1), the protocol stage index advances to n+1. -/
  hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
    ((Protocol.readout W P N1 k).tB (n + 1)) = n + 1
  /-- For every kick in [0, lamMax] and every t′, the family satisfies the exact and box growth
  implications at readout stage n+1. -/
  stepG : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) → ∀ t' : ℝ,
    StageAnalysis.GrowthExact W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      t' ∧ StageAnalysis.GrowthBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam)
      (n + 1) t'
  /-- For every kick in [0, lamMax], the family satisfies the growth hit-time and stage-length
  bounds at stage n+1. -/
  stepGhit : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) →
    StageAnalysis.GrowthHitBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
  /-- For every kick in [0, lamMax] and every t′, the family satisfies the blend box implication
  at stage n+1. -/
  stepB : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) → ∀ t' : ℝ,
    StageAnalysis.BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t'
  /-- For every real kick and t′, the family satisfies the conditional steer prescription at
  stage n+1. -/
  stepS : ∀ lam t' : ℝ, StageAnalysis.SteerPrescription W L P ε εs N1 k
    (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t'
  /-- For every kick in [0, lamMax] and t′, the family satisfies the old-strain angle, error,
  coefficient and drift implications. -/
  oldStrain : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) → ∀ t' : ℝ,
    StageAnalysis.OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t'
  /-- For every real kick and t′, the family satisfies the conditional normalized steer
  reduction. -/
  steerReduction : ∀ lam t' : ℝ, StageAnalysis.SteerReduction W L P ε εs N1 k
    (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t'
  /-- For every real kick and t′, the family satisfies the conditional comparison-model bounds
  for the steer. -/
  model : ∀ lam t' : ℝ, StageAnalysis.SteerReductionModel W L P ε εs N1 k
    (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t'
  /-- For every real kick and t′, the family satisfies the conditional negative-temperature,
  positive initial slope and normalized slope lower bounds. -/
  signs : ∀ lam t' : ℝ, StageAnalysis.SteerReductionSigns W L P ε εs N1 k
    (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t'
  /-- At readout stage n+1, every kick in [0, lamMax] satisfies the full bootstrap to tB,
  recovered blend bands and recovered steer length, angle, gain and vorticity bands. -/
  clos : StageAnalysis.Closure W L P ε εs N1 k (n + 1)

/-- The standing assumptions before a generic stage `n + 1`: the letter ranges, `Dominates`,
compatibility, the bounds on `ε`, `SmallEnough`, the model links, admissible `k`, the schedule
facts, `hypH` up to `n + 1` and no defaults below `n`. -/
structure GenPreStanding (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The window letters satisfy their range conditions. -/
  hW : W.Valid
  /-- The stage estimate constants satisfy their positivity conditions. -/
  hL : L.Valid
  /-- The stage constants dominate the required expressions in the window and design letters. -/
  hDom : L.Dominates W P
  /-- The design profiles, supports, sizes and derivative bounds satisfy Admissible. -/
  hP : P.Admissible
  /-- The design and window letters satisfy their compatibility inequalities. -/
  hPW : P.Compatible W
  /-- The global error ε is positive. -/
  hε : 0 < ε
  /-- The global error is at most each of 1/4, s_*, and Ctl. -/
  hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl
  /-- The stage error εs is positive. -/
  hεs : 0 < εs
  /-- The two errors satisfy the stage smallness inequalities against the letters. -/
  hsmall : StageAnalysis.SmallEnough W L P ε εs
  /-- The steering model links are available for the chosen letters and stage error. -/
  ml : StageAnalysis.ModelLinks W L P εs
  /-- At every stage m ≥ 1, the derivative count k_m is at most Q_m/120. -/
  hk : KAdmissible P k
  /-- The protocol readout gradient scales satisfy the schedule inequalities. -/
  hschedF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma
  /-- The protocol stage index n is at least one, so readout stage n+1 is generic. -/
  hn : 1 ≤ n
  /-- The induction hypothesis hypH holds at every readout stage 2 ≤ j ≤ n. -/
  hHbelow : ∀ j : ℕ, 2 ≤ j → j ≤ n → StageAnalysis.hypH W L P ε εs N1 k
      (Protocol.readout W P N1 k) j
  /-- No protocol stage j < n falls back to a default trajectory. -/
  noDefaultBelow : ∀ j : ℕ, j < n →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j)
  /-- The induction hypothesis hypH holds at the current readout stage n+1. -/
  hH : StageAnalysis.hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1)

/-- The closed standing assumptions contain the pre-standing ones. -/
theorem GenClosedStanding.pre {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenClosedStanding W L P ε εs N1 k n) :
    GenPreStanding W L P ε εs N1 k n :=
  ⟨s.hW, s.hL, s.hDom, s.hP, s.hPW, s.hε, s.hεle, s.hεs, s.hsmall, s.ml, s.hk, s.hschedF,
    s.hn, s.hHbelow,
    s.noDefaultBelow, s.hH⟩

/-- The slot that under the closed standing assumptions the inputs of stage `n` are regular, the
stage starts after time one, and its rates `Γ`, `Λ` are positive with the listed time facts. -/
@[expose] def GenDictSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenClosedStanding W L P ε εs N1 k n →
      Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n) ∧
      (Protocol.protocolData W.CS P N1 k).H0.tin ≤
        Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ∧
      0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam ∧
      0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam ∧
      0 < SkeletonReadout.L P N1 k (n + 1) *
        Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 1)) ∧
      0 < (Protocol.readout W P N1 k).sigma n ∧ 0 < N P N1 (n + 1)

/-- The slot that under the closed standing assumptions the steer system of every family readout
satisfies the model hypothesis `ModelHyp` with deviation `boxDev` and the matching end signs. -/
@[expose] def GenModelHypSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenClosedStanding W L P ε εs N1 k n →
      ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)),
        (StageAnalysis.steerSystemOf P N1 k
            (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
          ((Protocol.readout W P N1 k).tB (n + 1))).ModelHyp
            (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) ∧
          (StageAnalysis.steerSystemOf P N1 k
              (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
            ((Protocol.readout W P N1 k).tB (n + 1))).tauEnd =
            (StageAnalysis.steerSystemOf P N1 k
                (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
              ((Protocol.readout W P N1 k).tB (n + 1))).steerEnd ∧
          0 < StageAnalysis.chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)

/-- The slot that under the closed standing assumptions the hypothesis `SteerReductionHyp` of
Lemma 4.14 holds at `tB` for every family readout with a kick in `[0, lamMax]`. -/
@[expose] def GenSteerHypSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenClosedStanding W L P ε εs N1 k n →
      ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)),
        StageAnalysis.SteerReductionHyp W L P ε εs N1 k
          (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
          ((Protocol.readout W P N1 k).tB (n + 1))

end GenSlots
end StageAux
end Skeleton
end AffineCore
