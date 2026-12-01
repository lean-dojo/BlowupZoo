/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1

public import AffineCore.Skeleton.Construction.StageAnalysis.BlendStanding

/-!
# The top pair of Step B from the stage conclusions

Glue for the top-pair clause of Step B. The printed bound `|Ω| ≤ (1 + kTopPair εs) N P / σ` is
derived from the stage conclusions (`topPair_printed_of_conclusions`), after the product of the
three box factors is dominated by a single factor (`topPair_dom_of_product`), and
`blendTopPair_of_conclusions` packages it as `StageAnalysis.BlendTopPair`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendTopPairOfConclusions

open AffineCore AffineCore.Leaves AffineCore.StageAnalysis AffineCore.Protocol
    AffineCore.Protocol.StageSetup
open AffineCore.Skeleton AffineCore.Skeleton.StageAux
open AffineCore.Construction.StageAnalysis.BlendStanding

/-- For `0 ≤ εs ≤ 1` and nonnegative letters with `(1 + kL)(1 + kE)(1 + kG) ≤ 1 + kT`, the product
`(1 + kL εs)(1 + kE εs)(1 + kG εs)` is at most `1 + kT εs`. -/
private theorem topPair_dom_of_product {kL kE kG kT εs : ℝ} (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1)
    (hL0 : 0 ≤ kL) (hE0 : 0 ≤ kE) (hG0 : 0 ≤ kG)
    (hdomP : (1 + kL) * (1 + kE) * (1 + kG) ≤ 1 + kT) :
    (1 + kL * εs) * (1 + kE * εs) * (1 + kG * εs) ≤ 1 + kT * εs := by
  have h1 : (1 + kL * εs) * (1 + kE * εs) * (1 + kG * εs)
      = 1 + εs * ((kL + kE + kG) + (kL * kE + kL * kG + kE * kG) * εs +
        kL * kE * kG * εs ^ 2) := by ring
  have h2 : (kL + kE + kG) + (kL * kE + kL * kG + kE * kG) * εs + kL * kE * kG * εs ^ 2
      ≤ (kL + kE + kG) + (kL * kE + kL * kG + kE * kG) + kL * kE * kG := by
    have hε2 : εs ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hL0 hE0, mul_nonneg hL0 hG0, mul_nonneg hE0 hG0,
      mul_nonneg (mul_nonneg hL0 hE0) hG0]
  have h3 : (kL + kE + kG) + (kL * kE + kL * kG + kE * kG) + kL * kE * kG ≤ kT := by nlinarith
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) hεs]

/-- The printed top-pair bound on the blend window for every member of the kick family, from the
stage conclusions and `(1 + k_logcoef)(1 + k_eigen)(1 + k_gyr) ≤ 1 + kTopPair`. -/
private theorem topPair_printed_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hdomP : (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + d.L.kGyr) ≤ 1 + d.L.kTopPair) :
    ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Theta (d.j + 1) t < 0 ∧
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1) t < 0 ∧
        |(familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1) t| ≤
          (1 + d.L.kTopPair * d.epsS) * N d.P d.N1 (d.j + 1) *
            (familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Pamp (d.j + 1) t /
            Readout.sigma d.pd (d.j - 1) := by
  have hεs1 : d.epsS ≤ 1 := hst.steerData.epsS_le.trans hst.steerData.dev_le
  have hdom := topPair_dom_of_product hst.hεs.le hεs1 hst.hL.kLogCoef_pos.le hst.hL.kEigen_pos.le
    hst.hL.kGyr_pos.le hdomP
  exact topPair_of_conclusions d hst hC (zero_lt_one.trans_le
    (Skeleton.StageAux.ScheduleItemsS1.schedB1_N_ge d.P d.N1 hst.hN1.le (d.j + 1) (by omega)).1)
    (sigma_prev_pos_sbs d hst) (us0_window_kgyr d hst) hdom

/-- The top-pair clause `BlendTopPair` for every member of the kick family, from the stage
conclusions. -/
theorem blendTopPair_of_conclusions (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ∀ l ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax, ∀ t' : ℝ,
      BlendTopPair d.W d.L d.P d.eps d.epsS d.N1 d.k
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) l) (d.j + 1) t' := by
  have hTP := topPair_printed_of_conclusions d hst hC hst.hDom.kTopPair_domP
  intro l hl t' hm _ _ _ _ ht1' _ t ht
  obtain ⟨j, hj⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have eA : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) = Readout.tA d.pd d.j :=
    Bridge.readout_tA_succ d.W d.P d.N1 d.k d.j
  have e1 : (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) = Readout.tOne d.pd d.j :=
    Bridge.readout_tOne_succ d.W d.P d.N1 d.k d.j
  have eσ : (familyReadout d.W d.P d.N1 d.k (d.j + 1) l).sigma (d.j + 1 - 1) =
      Readout.sigma d.pd (d.j - 1) := by
    change (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1 - 1) = Readout.sigma d.pd (d.j - 1)
    rw [Nat.add_sub_cancel, hj, Nat.add_sub_cancel]
    exact Bridge.readout_sigma_succ d.W d.P d.N1 d.k j
  have htw : t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j) := by
    refine ⟨?_, ?_⟩
    · have := ht.1; rw [← eA]; exact this
    · have := ht.2.trans ht1'; rw [← e1]; exact this
  rw [eσ]
  exact hTP l hl t htw

end AffineCore.Construction.StageAnalysis.BlendTopPairOfConclusions
