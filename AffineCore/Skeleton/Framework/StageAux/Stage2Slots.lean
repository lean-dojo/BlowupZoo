/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Slots
public import AffineCore.Skeleton.Framework.StageAux.Stage2Letters
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
# The second-stage slots of the first stage

We fill two of the slots that the first-stage closing argument leaves open, both in the first-stage
standing `Stage1Closed.Standing`. `secondStageExistsSlot_of_standing` gives the explicit growth data
of the second stage and its regular inputs, and `secondStageTimesSlot_of_standing` orders its times,
`tIn 2 ≤ tA 2 ≤ tOne 2 < tIn 3` with `tIn 2 < tOne 2`.

Both start from `conclusions_of_standing`, the conclusions of the first stage with the stirring
angle kept near `sStar` on its steer, and use `rates_pos` for the positivity of the second growth
rate and of the slope `a · ustar` of the second layer at its planting.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2Slots

open Protocol Protocol.StageSetup StageAnalysis

/-- In the first-stage standing, the first stage has run data with its stage conclusions, and along
its steer `[t1, tb]` the stirring angle `psi` stays in `[sStar - 1, sStar + 1]`. -/
theorem conclusions_of_standing {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) :
    ∃ D : StageRunData 0, StageConclusions (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th (Readout.stageSetup (protocolData W.CS P N1 k) 0) D ∧
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1) := by
  obtain ⟨hC, hfam⟩ := Stage1Slots.conclusions_of_standing s (HypConsts.ofLetters W L P εs)
    (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
    (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
      (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs)
    (BoxesGeneric.CoreConsts.ofLetters W L)
  refine ⟨_, hC, fun t ht ↦ ?_⟩
  rw [traj_eq_family hC t]
  exact hfam _ (lam_mem_Icc hC) t ht

/-- In the first-stage standing, given the conclusions of the first stage and the `TrajPsiBox` bound
on its steer, the growth rate `Gam` of the second stage is positive, and so is the product
`a · ustar` of the second layer at its planting time. -/
theorem rates_pos {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : Stage1Terminal.TrajPsiBox W P N1 k) :
    0 < (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Gam ∧
    0 < Readings.acoef (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.ustar (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by
  obtain ⟨hs0, hsε, hL, -, -, -, -, hlo, -⟩ := Stage2Letters.two_facts s hC hbox
  obtain ⟨-, hGam, -, -, -, -, -, -, -⟩ := Stage2Letters.inp_one_fields W P N1 k
  obtain ⟨-, -, -, -, -, hfloor⟩ := Stage2Letters.planting_two_facts s hC hbox
  have hhalf := s.hSE.epss_le_half
  have hσ0 : 0 < P.sigma0 := Real.sqrt_pos.2 (zero_lt_one.trans_le s.hP.one_le_A0)
  constructor
  · rw [hGam]
    refine lt_of_lt_of_le ?_ hlo
    have : tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 ≤ 1 := by nlinarith
    have : 0 < 1 - tiltAlong P N1 k (readout W P N1 k).sigma 2 ^ 2 / 6 := by linarith
    positivity
  · refine lt_of_lt_of_le ?_ hfloor
    have : 0 < 1 - εs ^ 2 := by nlinarith
    positivity

/-- The slot `Stage1Slots.SecondStageExistsSlot` holds: in the first-stage standing, the second
stage has the explicit growth data of `Stage2GrowthExists` and regular inputs. -/
theorem secondStageExistsSlot_of_standing : Stage1Slots.SecondStageExistsSlot := by
  intro W L P ε εs N1 k s
  obtain ⟨D, hC, hbox⟩ := conclusions_of_standing s
  have hN1 : 1 ≤ N1 := s.growthHyps.one_lt_N1.le
  obtain ⟨hcos, ha, hb, -, -, -⟩ := Stage2Letters.planting_two_facts s hC hbox
  exact ⟨⟨_, _, Stage2Rows.existsData_two W P s.hP s.hPW N1 hN1 k
      (Stage2Letters.one_le_logGain_one s)
      D hC hbox hcos ha hb.le⟩, Stage2Letters.regularInputs_two_of_standing s hC hbox⟩

/-- The slot `Stage1Slots.SecondStageTimesSlot` holds: in the first-stage standing,
`tIn 2 ≤ tA 2 ≤ tOne 2`, `tIn 2 < tOne 2` and `tOne 2 < tIn 3`. The hit time comes from
`Stage2GrowthExists.ta_eq_of_fit` and the blend lasts `blendLen / Gam ≥ 0`. -/
theorem secondStageTimesSlot_of_standing : Stage1Slots.SecondStageTimesSlot := by
  intro W L P ε εs N1 k s
  obtain ⟨D, hC, hbox⟩ := conclusions_of_standing s
  have hN1 : 1 ≤ N1 := s.growthHyps.one_lt_N1.le
  have hI := Stage2Letters.secondStageInputs_of_standing s hC hbox
  obtain ⟨hcos, ha, hb, -, -, -⟩ := Stage2Letters.planting_two_facts s hC hbox
  obtain ⟨hΓ, hγ⟩ := rates_pos s hC hbox
  have hE := Stage2Rows.existsData_two W P s.hP s.hPW N1 hN1 k (Stage2Letters.one_le_logGain_one s)
    D hC hbox hcos ha hb.le
  have H := Stage2Letters.regularInputs_two_of_standing s hC hbox
  have hx0 : (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.seed :=
    Stage2Rows.x0_one_Theta_one (protocolData W.CS P N1 k)
  obtain ⟨hta, -, -⟩ := Stage2GrowthExists.ta_eq_of_fit hE H (by rw [hx0]; exact hI.seed_neg) hγ
    hI.logGain_pos (by rw [hx0]; exact hI.target_eq) hI.fit
  obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := Stage2Letters.inp_one_fields W P N1 k
  have hLγ : 0 < logGain P N1 k 2 /
      (Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
        (Readout.tIn (protocolData W.CS P N1 k) 1)
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
        Readings.ustar (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
          (Readout.tIn (protocolData W.CS P N1 k) 1)
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) := div_pos hI.logGain_pos hγ
  have hblG : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.blendLen /
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Gam := by
    rw [hbl]; exact (one_div_pos.2 hΓ).le
  refine ⟨?_, ?_, ?_, Stage2Letters.tOne_two_lt_tIn_three s hC hbox⟩
  · change (Readout.stageSetup (protocolData W.CS P N1 k) 1).tin ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
    rw [hta]; exact le_add_of_nonneg_right hLγ.le
  · change (Readout.stageSetup (protocolData W.CS P N1 k) 1).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ≤
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th +
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.blendLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Gam
    exact le_add_of_nonneg_right hblG
  · change (Readout.stageSetup (protocolData W.CS P N1 k) 1).tin <
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th +
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.blendLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.Gam
    rw [hta]; linarith

end Stage2Slots
end StageAux
end Skeleton
end AffineCore
