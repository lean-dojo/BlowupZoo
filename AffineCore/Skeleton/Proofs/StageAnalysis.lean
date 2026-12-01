/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis
import AffineCore.Skeleton.Statement.StageAnalysis.Letters
import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Statement.StageAnalysis.ModelLinks
import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.Tstar
import AffineCore.Skeleton.Framework.UpToBridgeH4

/-!
# Lemma S

We prove `Statement` from the induction (`Induction`, `InductionBase`, `InductionStep`), the stage
letters of `ModelLinksInhabited`, the cap of `SmallEnoughInhabited`, the schedule facts
`ScheduleFactsClosed` and the parts of Lemma 4.15. For valid windows and an admissible compatible
design the cap `ε₀ = min(1/4, s_*, C_tl)` works: for every `0 < ε ≤ ε₀` all large `N₁` and
admissible `k` give a protocol with no failed step whose readout satisfies `ReadoutFacts`.

## How it works

Lemma S is proved by induction over the stages. Hypothesis (H) at the planting time `t_in(m)`
(`hypH`) says that stage `m - 1` has landed with `ζ₀ = 0`, `φ = 0` and `Ω = 0` and with its
length, amplitude and gradient in the landing bands, and that every older layer has drifted at
most at the rates of the letters since its landing. We analyze a stage once, for an abstract stage
(`Protocol.StageSetup.StageLeaves.conclusions`): a bootstrap for each of the growth, blend and
steer phases, the time `t_a` at which the growth target is hit, and the kick strength as the least
root of the landing function. `InductionStep.proof` applies this schema to the leaves of stage `m`,
so that the stage takes no default branch, and the close leaves give the facts up to `t_b(m)` and
(H) at stage `m + 1`; `InductionBase.proof` starts at the first stage, and `factsUpTo_of_base_step`
combines base and step. The parts of Lemma 4.15 are estimates on a reduced steer model.
`ModelLinksInhabited` turns them into stage letters large enough to absorb the model error, and
`SmallEnoughInhabited` gives a cap on the error size `εs` below which the bands of the boxes nest.
From (H) at every stage the planting times increase to `T*` (`tstar_of_hypH`, through
`Statement.globals_of_lemS`), and `lemmaSFacts_of_upTo` turns the facts up to every `T < T*` into
`ReadoutFacts`.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore.StageAnalysis

namespace Statement

/-- For valid windows and an admissible design the cap `min(1/4, s_*, C_tl)` is positive. -/
private theorem eps0_pos_of_lemS {W : StageWindows} {P : DesignParams} (hW : W.Valid)
    (hP : P.Admissible) :
    0 < min (min (1 / 4 : ℝ) P.sStar) W.Ctl :=
  lt_min (lt_min (by norm_num) hP.sStar_pos) hW.Ctl_pos

/-- The global facts of Lemma S: the `T_*` facts and the global bound `GlobalB` of the readout,
from `SmallEnough` and the hypothesis (H) at every stage `m ≥ 2`. -/
private theorem globals_of_lemS {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (hW : W.Valid) (hsmall : SmallEnough W L P ε εs)
    (hHyp : ∀ m : ℕ, 2 ≤ m → hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m) :
    TstarFacts (Protocol.readout W P N1 k) ∧ GlobalB W (Protocol.readout W P N1 k) := by
  have hsep : (HypConsts.ofLetters W L P εs).sigmaSep ≤ 1 / 2 := hsmall.epss_le_half
  have hlen : 0 ≤ (HypConsts.ofLetters W L P εs).lenStage := le_of_lt (lt_trans one_pos hW.CS_gt)
  obtain ⟨hT, -, htend, htail, htimes⟩ := tstar_of_hypH (fun m hm ↦ (hHyp m hm).1) hsep hlen
  have htB : ∀ m : ℕ, 1 ≤ m → (Protocol.readout W P N1 k).tB m <
      (Protocol.readout W P N1 k).Tstar :=
    fun m hm ↦ (htimes m hm).2.2.2 ▸ hT.lt (m + 1) (by omega)
  have htailCT : ∀ j : ℕ, 1 ≤ j →
      (Protocol.readout W P N1 k).Tstar - (Protocol.readout W P N1 k).tIn (j + 1) ≤
      W.CT / (Protocol.readout W P N1 k).sigma (j - 1) := fun j hj ↦ by
    change _ ≤ 2 * W.CS / _
    exact htail j hj
  exact ⟨hT, ⟨hT.pos, (Filter.tendsto_add_atTop_iff_nat 1).1 htend, htailCT, htB⟩⟩

end Statement

open StageAnalysis.Statement

/-- Lemma S. Derived from the induction, the letters and their smallness, and the parts of Lemma
4.15. -/
theorem Statement.proof (hsteps : Induction) (hbase : InductionBase) (hstep : InductionStep)
    (hlinks : ModelLinksInhabited) (hsmallI : SmallEnoughInhabited)
    (hsched : ScheduleFactsClosed)
    (l1 : ReducedLandedVorticityStatement) (l2 : ReducedLogLengthStatement)
    (l3 : ReducedSteerGainStatement)
    (l4 : ReducedKickStrengthStatement) (l5 : ReducedLandingSignsStatement)
    (l6 : ReducedRampVorticityLowerStatement) (l7 : ReducedRampLengthLowerStatement)
    (l8 : ReducedRampVorticityUpperStatement) (l9 : ReducedSteerCoeffBoundsStatement)
    (l10 : ReducedRampSlopeUpperStatement) (l11 : ReducedKickVorticityMonoStatement)
    (l12 : ReducedKickVorticityUpperStatement) (l13 : ReducedKickLengthBoundsStatement)
    (l14 : ReducedKickSlopeAntitoneStatement) (l15 : ReducedKickGainStatement)
    (l16 : ReducedSteerMassStatement) : Statement := by
  intro W hW P hP hPW
  refine ⟨min (min (1 / 4) P.sStar) W.Ctl, eps0_pos_of_lemS hW hP, le_rfl, fun ε hε hεle ↦ ?_⟩
  obtain ⟨L, hL, hDom, εs₀, hεs₀, hML⟩ :=
    hlinks W P hW hP hPW l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16
  obtain ⟨εs₁, hεs₁, hSE⟩ := hsmallI W hW P hP hPW L hL hDom ε hε
  have hεspos : 0 < min εs₀ εs₁ := lt_min hεs₀ hεs₁
  have hsmall : SmallEnough W L P ε (min εs₀ εs₁) := hSE _ hεspos (min_le_right _ _)
  have hml : ModelLinks W L P (min εs₀ εs₁) := hML _ hεspos (min_le_left _ _)
  obtain ⟨Nstar, hNstar⟩ := hsched W hW P hP (min εs₀ εs₁) hεspos hsmall.epss_le_half
  refine ⟨Nstar, fun N1 hN1 k hk ↦ ?_⟩
  have hschedF : ScheduleFacts W P (min εs₀ εs₁) N1 k (Protocol.readout W P N1 k).sigma :=
    hNstar N1 hN1 k hk _
  obtain ⟨hNDB, hHyp, hUpTo⟩ :=
    hsteps hbase hstep W L P ε (min εs₀ εs₁) N1 k hW hL hDom hP hPW hε hεle hεspos
      hsmall hml hk hschedF
  obtain ⟨hT, hg⟩ := globals_of_lemS hW hsmall hHyp
  exact ⟨hNDB, lemmaSFacts_of_upTo hT hg hUpTo⟩

end AffineCore.StageAnalysis
