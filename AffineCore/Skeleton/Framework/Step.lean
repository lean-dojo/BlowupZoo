/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Export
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
# One induction step of Lemma S

We turn the leaves of the stage schema into the induction step `InductionStep` of Lemma S. At a
datum in standing, `conclusions_at` applies the schema `StageLeaves.conclusions` to the leaves that
`stageLeaves_of_genHeads` builds, and `noDefault_at` reads off that the stage setup takes no default
branch.

`Closes` is what remains of a step once the stage has its conclusions: the hypotheses `hypH` at the
next stage and the facts of Lemma S up to the end of the steer. `closes_of` proves it from the rows
`CloseRows`, and `inductionStep_of_obligations` assembles `InductionStep` from the `Obligations` of
a box record and a choice of box constants.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace Step

open Leaves StageAnalysis Protocol Protocol.StageSetup

/-- At a leaf datum in standing, a box record with all its heads gives the stage conclusions of
stage `d.j`: the stage schema applied to the leaves built by `stageLeaves_of_genHeads`. -/
theorem conclusions_at (R : LeafData → StageBoxLists) (hR : GenHeads R) (d : LeafData)
    (hst : GenStanding d) :
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) :=
  (stageLeaves_of_genHeads R hR d hst).conclusions

/-- The closing implication at a leaf datum: in standing, with the facts of Lemma S up to the
planting time of layer `d.j + 1` and the conclusions of stage `d.j`, the hypotheses `hypH` hold at
stage `d.j + 2` and the facts of Lemma S extend to the end `tB` of the steer of layer `d.j + 1`. -/
def Closes (R : LeafData → StageBoxLists) (d : LeafData) : Prop :=
  GenStanding d →
    ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    hypH d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1 + 1) ∧
      ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- At a leaf datum in standing, the setup of stage `d.j` takes no default branch. -/
theorem noDefault_at (R : LeafData → StageBoxLists) (hR : GenHeads R) (d : LeafData)
    (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).NoDefault d.pd.pr d.pd.th :=
  (conclusions_at R hR d hst).noDefault

/-- One step at a leaf datum: given the closing implication `Closes`, the facts of Lemma S up to the
planting time of layer `d.j + 1` give `hypH` at stage `d.j + 2` and the facts up to
`tB (d.j + 1)`. -/
private theorem step_at (R : LeafData → StageBoxLists) (hR : GenHeads R) (d : LeafData)
    (hcl : Closes R d) (hst : GenStanding d)
    (hfacts : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    hypH d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1 + 1) ∧
      ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1)) :=
  hcl hst hfacts (conclusions_at R hR d hst)

/-- A choice of the deviation size and of the growth, blend, steer and core box constants, each as a
function of the windows, the stage letters, the design and the two error sizes `ε` and `εs`. -/
structure Choices where
  /-- The deviation allowed for the steering model. -/
  dev : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ
  /-- The growth box constants. -/
  cG : StageWindows → StageLetters → DesignParams → ℝ → ℝ → StageAux.BoxesGrowth.GrowthBoxConsts
  /-- The blend box constants. -/
  cB : StageWindows → StageLetters → DesignParams → ℝ → ℝ → StageAux.BoxesGeneric.BlendBoxConsts
  /-- The steer box constants. -/
  cS : StageWindows → StageLetters → DesignParams → ℝ → ℝ → StageAux.BoxesGeneric.SteerBoxConsts
  /-- The core constants of the boxes. -/
  K : StageWindows → StageLetters → DesignParams → ℝ → ℝ → StageAux.BoxesGeneric.CoreConsts

/-- The leaf datum of stage `j` built from a choice of box constants, with the hypothesis constants
`HypConsts.ofLetters` and the first-stage letters
`StageAux.BoxesStage1.FirstStageLetters.ofLetters`. -/
@[expose] def datum (ch : Choices) (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) : LeafData :=
  { W := W, L := L, P := P, eps := ε, epsS := εs, dev := ch.dev W L P ε εs, N1 := N1, k := k
    C := HypConsts.ofLetters W L P εs
    cG := ch.cG W L P ε εs
    cB := ch.cB W L P ε εs
    cS := ch.cS W L P ε εs
    K := ch.K W L P ε εs
    k1 := StageAux.BoxesStage1.FirstStageLetters.ofLetters P
    j := j }

/-- Under the lemma S hypotheses up to stage `m`, the datum of stage `m - 1` is standing. -/
@[expose] def DatumStanding (ch : Choices) : Prop :=
  ForallStageUpTo fun W L P ε εs N1 k m ↦ GenStanding (datum ch W L P ε εs N1 k (m - 1))

/-- The clock of layer `d.j + 1` is positive and its square `sigma ^ 2` lies between `cSig` and
`CSig` times `N ^ beta` at that layer. -/
@[expose] def ClockPos (d : LeafData) : Prop :=
  0 < d.S.sigma (d.j + 1) ∧ d.W.cSig * N d.P d.N1 (d.j + 1) ^ beta ≤ d.S.sigma (d.j + 1) ^ 2 ∧
    d.S.sigma (d.j + 1) ^ 2 ≤ d.W.CSig * N d.P d.N1 (d.j + 1) ^ beta

/-- The first group of facts needed to close a step: the start time `H0.tin` of the protocol is at
most the planting time of layer `d.j + 1`, the time and schedule facts hold at that layer, its
clock is positive, and the next layer is planted strictly later. -/
structure CloseFactsA (R : LeafData → StageBoxLists) (d : LeafData) : Prop where
  /-- The protocol's initial time is no later than the planting time of layer `j+1`. -/
  tin_le : d.pd.H0.tin ≤ Readout.tIn d.pd (d.j + 1)
  /-- The time order, stage-length bound, completed ramp and positive clock hold for closing
  layer `j+1`. -/
  times : StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1)
  /-- The new clock is positive and its square lies in the window scaled by `N_(j+1)^beta`. -/
  clockPos : ClockPos d

  /-- The log gain, tilt, rates and kick ceiling of the next stage are positive, with tilt below
  `π/2`. -/
  schedNext : SchedFacts d.P d.N1 d.k d.S (d.j + 1)

  /-- The next planting occurs strictly after the planting of layer `j+1`. -/
  nextLen : Readout.tIn d.pd (d.j + 1) < Readout.tIn d.pd (d.j + 1 + 1)

/-- The second group of facts needed to close a step: the landing facts of the stage trajectory at
`tb`, the carry facts at layer `d.j + 1`, and the extra hypotheses `HypHExtra` at stage
`d.j + 2`. -/
structure CloseFactsB (R : LeafData → StageBoxLists) (d : LeafData) : Prop where
  /-- The terminal state of stage `j` has the determinant, geometric, amplitude and clock
  landing bounds. -/
  landing : StageAux.CloseLanding.LandingFacts d.C d.P d.N1 d.k d.S (Readout.stageSetup d.pd d.j).P
    ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
  /-- The carried layers satisfy the stagewise tilt, vorticity, amplitude, gradient and
  shear-mass bounds needed for the next hypothesis (H). -/
  carry : StageAux.CloseStep.CarryFacts d.C d.P d.N1 d.k d.S (d.j + 1)
  /-- At the next stage, older-layer drift and coefficient tails satisfy the smallness part of
  hypothesis (H). -/
  extra : HypHExtra d.L d.P d.eps d.N1 d.k d.S (d.j + 1 + 1)

/-- The rows that close every step for a box record: the closed statements of Section 4, the export
heads, and the two groups of closing facts at each datum in standing. -/
structure CloseRows (R : LeafData → StageBoxLists) : Prop where
  /-- The identities, growth, blend, steer and landing statements used to close a stage hold in
  their closed forms. -/
  statements : CloseStatements
  /-- All thirteen export leaves extend the corresponding conclusions of Lemma S through the
  stage. -/
  exports : ExportHeads R
  /-- Standing, the prior Lemma S facts and the stage conclusions imply the time, schedule and
  new-clock closing facts. -/
  factsA : ∀ d : LeafData, GenStanding d → CloseStatements →
    ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    CloseFactsA R d
  /-- With the time, schedule and next-stage-index facts, the prior hypotheses and stage
  conclusions imply landing, carried and smallness bounds. -/
  factsB : ∀ d : LeafData, GenStanding d → CloseStatements →
    ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1) →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
    Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 →
    CloseFactsB R d

/-- Under `HypH` at stage `j + 1`, the planting times of the protocol increase strictly through the
first `j + 1` stages. -/
private theorem chain_of_hypH {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {W : StageWindows} {j : ℕ}
    (hH : HypH C P N1 k (Protocol.readout W P N1 k) (j + 1)) :
    ∀ i, i < j → Readout.tIn (Protocol.protocolData W.CS P N1 k) i <
      Readout.tIn (Protocol.protocolData W.CS P N1 k) (i + 1) := by
  intro i hi
  have h := hH.times (i + 1) (by omega) (by omega)
  have e1 : (Protocol.readout W P N1 k).tIn (i + 1) =
      Readout.tIn (Protocol.protocolData W.CS P N1 k) i := by
    rfl
  have e2 : (Protocol.readout W P N1 k).tIn (i + 1 + 1) =
      Readout.tIn (Protocol.protocolData W.CS P N1 k) (i + 1) := by
    rfl
  rw [← e1, ← e2, ← h.2.2.2]
  exact h.1.trans (h.2.1.trans h.2.2.1)

/-- In standing, with the time facts at layer `d.j + 1` and a next stage that starts strictly later,
the stage index of the planting time of layer `d.j + 1` is `d.j + 1`. -/
private theorem idx_next_of (d : LeafData) (hst : GenStanding d)
    (hT : StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hlen : Readout.tIn d.pd (d.j + 1) < Readout.tIn d.pd (d.j + 1 + 1)) :
    Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 := by
  have hchain : ∀ i, i < d.j + 1 → Readout.tIn d.pd i < Readout.tIn d.pd (i + 1) := by
    intro i hi
    rcases Nat.lt_or_ge i d.j with h | h
    · exact chain_of_hypH hst.hH i h
    · have hij : i = d.j := by omega
      subst hij
      have hn := hT.times_new
      have e1 : d.S.tIn (d.j + 1) = Readout.tIn d.pd d.j := by rfl
      have e2 : d.S.tIn (d.j + 1 + 1) = Readout.tIn d.pd (d.j + 1) := by rfl
      rw [← e1, ← e2, ← hn.2.2.2]
      exact hn.1.trans (hn.2.1.trans hn.2.2.1)
  exact (stageIndex_on_window d.pd hchain hlen).2

/-- The closing rows of a box record give the closing implication `Closes` at every datum built from
a choice of box constants. -/
theorem closes_of (R : LeafData → StageBoxLists) (hc : CloseRows R) (ch : Choices)
    (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    Closes R (datum ch W L P ε εs N1 k j) := by
  intro hst hF hC
  set d := datum ch W L P ε εs N1 k j
  have cfA := hc.factsA d hst hc.statements hF hC
  have hidx : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 :=
    idx_next_of d hst cfA.times cfA.nextLen
  have cfB := hc.factsB d hst hc.statements hF hC cfA.times cfA.schedNext hidx
  have hH1 : HypH d.C d.P d.N1 d.k d.S (d.j + 1 + 1) :=
    StageAux.CloseStep.hypH_succ d.W d.P d.N1 d.k d.C hst.hH hidx cfA.times
      cfB.landing cfB.carry
  refine ⟨⟨?_, cfB.extra⟩, upTo_of_exports R hc.exports hc.statements d hst hC cfA.times
      cfA.schedNext hidx hF⟩
  exact hH1

/-- What the induction step of Lemma S asks of a box record and a choice of box constants: all heads
of the record, standing of every datum built from the choice, and the closing implication at every
stage `m ≥ 2`. -/
structure Obligations (R : LeafData → StageBoxLists) (ch : Choices) : Prop where

  /-- The chosen box record satisfies all generic stage-schema leaves. -/
  heads : GenHeads R

  /-- Under the induction hypotheses, the datum built from the chosen constants is in standing. -/
  standing : DatumStanding ch

  /-- For every `m ≥ 2`, the datum of stage `m-1` advances hypothesis (H) and extends Lemma S
  facts to the current landing. -/
  closes :
    ∀ (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ),
    2 ≤ m → Closes R (datum ch W L P ε εs N1 k (m - 1))

/-- The induction step `InductionStep` of Lemma S follows from the obligations of any box record and
any choice of box constants. At stage `m` it applies `step_at` to the datum of stage `m - 1`. -/
theorem inductionStep_of_obligations {R : LeafData → StageBoxLists} {ch : Choices}
    (O : Obligations R ch) :
    InductionStep := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hML hk hsched m hm hND hH hfacts
  have hst := O.standing W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hML hk hsched m
      hm hND hH hfacts
  have hj : m - 1 + 1 = m := by omega
  have h := step_at R O.heads _ (O.closes W L P ε εs N1 k m hm) hst (by
    change ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tIn (m - 1 + 1))
    rw [hj]; exact hfacts)
  have hj2 : m - 1 + 1 + 1 = m + 1 := by omega
  refine ⟨noDefault_at R O.heads _ hst, ?_, ?_⟩
  · have := h.1
    change hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (m + 1)
    rw [← hj2]; exact this
  · have := h.2
    change ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tB m)
    rw [← hj]; exact this

end Step
end Skeleton
end AffineCore
