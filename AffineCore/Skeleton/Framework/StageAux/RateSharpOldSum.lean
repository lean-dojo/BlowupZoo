/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.RateSharpSched

public import AffineCore.Skeleton.Framework.StageAux.RateSharpLineB
import AffineCore.Skeleton.Framework.StageAux.BlendAcoefRate
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux

/-!
# The older layers in the sharp blend rate

`old_sum_le` bounds, in standing at a stage `j ≥ 2`, the sum over the layers below the one under the
newest of their contributions to the sharp blend rate by explicit sums of their scales and squared
scales. `parent_eq` writes the contribution of the layer under the newest itself, and
`oldTiltSumB_prevIdx` notes that its older tilt sum is empty.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RateSharpSched

open Protocol BoxesGeneric

/-- In standing at `j ≥ 2`, the contribution to the sharp blend rate of one older layer `kk`
(below the one under the newest) is at most explicit multiples of `sigAt kk ^ 2` and
`sigAt kk`. -/
private theorem old_term_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j)
    (Wp : ℝ) (hWp0 : 0 ≤ Wp) (hH1p : 0 ≤ d.P.H1p)
    (hGam : ∀ kk : Fin (d.j + 1), kk < prevIdx d.j →
      |(setupAt d.pd d.j).P.Gam kk| ≤ (sigAt d.pd (d.j - 2)))
    (kk : Fin (d.j + 1)) (hk : kk < prevIdx d.j) :
    BlendAcoefRate.AcapB d.cB d.pd d.j kk *
        (BlendAcoefRate.omegaB d.P d.pd d.j kk * BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
          BlendAcoefRate.alphaSharpB d.cB d.pd d.j Wp kk *
            BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
          BlendAcoefRate.sigDiffCapB d.cG d.cB d.pd d.j Wp kk) ≤
    3 / 2 * ((sigAt d.pd (d.j - 2)) * d.P.H1p * (5 / 2 * d.W.Cvth * d.epsS +
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
        (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) * (5 / 2 * d.W.Cvth * d.epsS +
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
        + ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
        (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp))) *
          sigAt d.pd kk.val ^ 2 +
        3 * (BlendRates.gOldCeilB d.cB d.pd d.j) * (BlendRates.omOldAbsB d.cB) * (5 / 2
            * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
            * sigAt d.pd kk.val := by
  have hεs := hst.hεs
  obtain ⟨hω0, _⟩ := omOldAbsB_le d hst
  obtain ⟨hε16, hs0, _, hVlo, _⟩ := cap_window d hst
  have hV0 : 0 ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := hs0.trans hVlo
  have hCv := hst.hW.Cvth_gt
  have haO : d.cB.carried.aOldTolA = 2 * d.eps := by rw [hst.hcBeq]; rfl
  have hε := hst.hε
  have hε4 : d.eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hvth : 0 ≤ d.cB.carried.vthOldHiA := by
    rw [show d.cB.carried.vthOldHiA = 2 * d.W.Cvth by rw [hst.hcBeq]; rfl]; linarith
  have hσnn : ∀ i : ℕ, i + 2 ≤ d.j → 0 ≤ sigAt d.pd i := fun i hi ↦ by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
        exact (hst.hH.sigma_pos _ (by omega)).le
  have hsc : ∀ l : ℕ, l ≤ d.j → 0 ≤ tiltScaleAt d.pd l := by
    intro l hl
    rw [tiltScaleAt_eq_tiltAlong]
    rcases Nat.lt_or_ge (l + 1) 2 with hlt | hge
    · have : l + 1 = 1 := by omega
      rw [this]
      change 0 ≤ stageTilt d.P 1 (logGain d.P d.N1 d.k 1) (d.S.sigma (1 - 2)) (d.S.sigma (1 - 1))
      unfold stageTilt; rw [ite_eq_left le_rfl]; exact hst.hP.sStar_pos.le
    · exact (tilt_window d hst (l + 1) hge (by omega)).1.le
  have hrho0 : 0 ≤ (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) :=
    BlendRates.rhoOldRateSharpB_nonneg d.cB d.pd d.j hσnn hvth hsc le_rfl
  have hrhoV : 0 ≤ BlendRates.rhoOldRateSharpB d.cB d.pd d.j
      (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) :=
    BlendRates.rhoOldRateSharpB_nonneg d.cB d.pd d.j hσnn hvth hsc hV0
  have hSig0 : 0 ≤ (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp) := by
    unfold BlendAcoefRate.SigCapSharpB; positivity
  have hgold0 : 0 ≤ (BlendRates.gOldCeilB d.cB d.pd d.j) := by
    unfold BlendRates.gOldCeilB
    refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun q _ ↦ ?_)
    split_ifs
    · rw [haO]; positivity
    · exact le_rfl
  have hσpp : 0 ≤ (sigAt d.pd (d.j - 2)) := hσnn (d.j - 2) (by omega)
  have hkval : kk.val < d.j - 1 := by have := Fin.lt_def.1 hk; simp [prevIdx] at this; omega
  have hkne : kk ≠ prevIdx d.j := ne_of_lt hk
  have hσk : 0 < sigAt d.pd kk.val := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
        exact hst.hH.sigma_pos _ (by omega)
  have hA : BlendAcoefRate.AcapB d.cB d.pd d.j kk = (1 + 2 * d.eps) * sigAt d.pd kk.val ^ 2 := by
    unfold BlendAcoefRate.AcapB; rw [ite_eq_right hkne, haO]
  have hL : BlendAcoefRate.LfloorB d.cB d.pd d.j kk = (1 - 2 * d.eps) * sigAt d.pd kk.val ^ 2
      := by
    unfold BlendAcoefRate.LfloorB; rw [ite_eq_right hkne, haO]
  have hWc : BlendAcoefRate.WcapB d.cB d.pd d.j Wp kk = (BlendRates.omOldAbsB d.cB)
      * sigAt d.pd kk.val := by
    unfold BlendAcoefRate.WcapB; rw [ite_eq_right hkne]
  have hom : BlendAcoefRate.omegaB d.P d.pd d.j kk = |(setupAt d.pd d.j).P.Gam kk| * d.P.H1p := by
    unfold BlendAcoefRate.omegaB; rw [ite_eq_right hkne]
  have hsd : BlendAcoefRate.sigDiffCapB d.cG d.cB d.pd d.j Wp kk =
      (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
      (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp) := by
    unfold BlendAcoefRate.sigDiffCapB; rw [ite_eq_right hkne]
  have hth : BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk =
      BlendRates.oldTiltSumB d.cB d.pd d.j kk + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := rfl
  obtain ⟨hT0, hT, hsq⟩ := oldTiltSumB_le d hst kk hkval
  have hthle : BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk ≤ (5 / 2 * d.W.Cvth * d.epsS +
      (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) := by
    rw [hth]
    have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 5 / 2 * d.W.Cvth by positivity)
    linarith
  have hth0 : 0 ≤ BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk := by rw [hth]; positivity
  have homle : BlendAcoefRate.omegaB d.P d.pd d.j kk ≤ (sigAt d.pd (d.j - 2)) * d.P.H1p := by
    rw [hom]; exact mul_le_mul_of_nonneg_right (hGam kk hk) hH1p
  have hom0 : 0 ≤ BlendAcoefRate.omegaB d.P d.pd d.j kk := by rw [hom]; positivity
  have hal : BlendAcoefRate.alphaSharpB d.cB d.pd d.j Wp kk ≤
      (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) + 2 * (BlendRates.gOldCeilB d.cB d.pd d.j)
          * (BlendRates.omOldAbsB d.cB) / sigAt d.pd kk.val := by
    unfold BlendAcoefRate.alphaSharpB
    rw [hWc, hL]
    have hfl : 0 < (1 - 2 * d.eps) * sigAt d.pd kk.val ^ 2 := by
      have : 0 < 1 - 2 * d.eps := by linarith
      positivity
    have : (BlendRates.gOldCeilB d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB)
        * sigAt d.pd kk.val) / ((1 - 2 * d.eps) * sigAt d.pd kk.val ^ 2) ≤
        2 * (BlendRates.gOldCeilB d.cB d.pd d.j) *
            (BlendRates.omOldAbsB d.cB) / sigAt d.pd kk.val := by
      rw [div_le_div_iff₀ hfl hσk]
      have h12 : 1 / 2 ≤ 1 - 2 * d.eps := by linarith
      have hp : 0 ≤ (BlendRates.gOldCeilB d.cB d.pd d.j) * (BlendRates.omOldAbsB d.cB)
          * sigAt d.pd kk.val ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h12 hp]
    linarith
  have hal0 : 0 ≤ BlendAcoefRate.alphaSharpB d.cB d.pd d.j Wp kk := by
    unfold BlendAcoefRate.alphaSharpB
    rw [hWc, hL]
    have : 0 < 1 - 2 * d.eps := by linarith
    positivity
  have hbr : BlendAcoefRate.omegaB d.P d.pd d.j kk
      * BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
        BlendAcoefRate.alphaSharpB d.cB d.pd d.j Wp kk
            * BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
        BlendAcoefRate.sigDiffCapB d.cG d.cB d.pd d.j Wp kk ≤
      ((sigAt d.pd (d.j - 2)) * d.P.H1p * (5 / 2 * d.W.Cvth * d.epsS +
          (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
          (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) * (5 / 2 * d.W.Cvth * d.epsS +
          (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
          + ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
          (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp))) +
        2 * (BlendRates.gOldCeilB d.cB d.pd d.j) *
            (BlendRates.omOldAbsB d.cB) / sigAt d.pd kk.val * (5 / 2 * d.W.Cvth * d.epsS +
            (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) := by
    rw [hsd]
    have h1 := mul_le_mul homle hthle hth0 (by positivity)
    have h2 := mul_le_mul hal hthle hth0 (hrho0.trans (by
      have : 0 ≤ 2 * (BlendRates.gOldCeilB d.cB d.pd d.j) * (BlendRates.omOldAbsB d.cB) /
          sigAt d.pd kk.val := by positivity
      linarith))
    have e : ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
        2 * (BlendRates.gOldCeilB d.cB d.pd d.j) *
            (BlendRates.omOldAbsB d.cB) / sigAt d.pd kk.val) *
        (5 / 2 * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) =
      (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) *
          (5 / 2 * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
        2 * (BlendRates.gOldCeilB d.cB d.pd d.j) *
            (BlendRates.omOldAbsB d.cB) / sigAt d.pd kk.val *
          (5 / 2 * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) := by ring
    linarith only [h1, h2, e]
  have hbr0 : 0 ≤ BlendAcoefRate.omegaB d.P d.pd d.j kk
      * BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
        BlendAcoefRate.alphaSharpB d.cB d.pd d.j Wp kk
            * BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
        BlendAcoefRate.sigDiffCapB d.cG d.cB d.pd d.j Wp kk := by
    rw [hsd]; positivity
  have hAle : BlendAcoefRate.AcapB d.cB d.pd d.j kk ≤ 3 / 2 * sigAt d.pd kk.val ^ 2 := by
    rw [hA]
    have := mul_le_mul_of_nonneg_right (show 1 + 2 * d.eps ≤ 3 / 2 by linarith)
      (sq_nonneg (sigAt d.pd kk.val))
    linarith only [this]
  calc BlendAcoefRate.AcapB d.cB d.pd d.j kk * _
      ≤ (3 / 2 * sigAt d.pd kk.val ^ 2) *
          (((sigAt d.pd (d.j - 2)) * d.P.H1p * (5 / 2 * d.W.Cvth * d.epsS +
              (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
              (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) * (5 / 2 * d.W.Cvth * d.epsS +
              (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
              + ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
              (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp))) +
            2 * (BlendRates.gOldCeilB d.cB d.pd d.j) *
                (BlendRates.omOldAbsB d.cB) / sigAt d.pd kk.val * (5 / 2 * d.W.Cvth * d.epsS +
                (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))) :=
        mul_le_mul hAle hbr hbr0 (by positivity)
    _ = 3 / 2 * ((sigAt d.pd (d.j - 2)) * d.P.H1p * (5 / 2 * d.W.Cvth * d.epsS +
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
        (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) * (5 / 2 * d.W.Cvth * d.epsS +
        (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
        + ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
        (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp))) *
          sigAt d.pd kk.val ^ 2 +
        3 * (BlendRates.gOldCeilB d.cB d.pd d.j) * (BlendRates.omOldAbsB d.cB) * (5 / 2
            * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
            * sigAt d.pd kk.val := by grind

/-- In standing at `j ≥ 2`, for a nonnegative vorticity parameter `Wp`, the summed contribution of
the older layers to the sharp blend rate is at most explicit multiples of the sums of `sigAt` and
`sigAt^2` over them. -/
theorem old_sum_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) (Wp : ℝ)
    (hWp0 : 0 ≤ Wp) (hH1p : 0 ≤ d.P.H1p)
    (hGam : ∀ kk : Fin (d.j + 1), kk < prevIdx d.j →
      |(setupAt d.pd d.j).P.Gam kk| ≤ (sigAt d.pd (d.j - 2))) :
    (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then
        BlendAcoefRate.AcapB d.cB d.pd d.j kk *
          (BlendAcoefRate.omegaB d.P d.pd d.j kk * BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
            BlendAcoefRate.alphaSharpB d.cB d.pd d.j Wp kk *
              BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j kk +
            BlendAcoefRate.sigDiffCapB d.cG d.cB d.pd d.j Wp kk) else 0) ≤
      3 / 2 * ((sigAt d.pd (d.j - 2)) * d.P.H1p * (5 / 2 * d.W.Cvth * d.epsS +
          (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
          (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) * (5 / 2 * d.W.Cvth * d.epsS +
          (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
          + ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
          (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp))) * (∑ q : Fin (d.j
          + 1), if q < prevIdx d.j then sigAt d.pd q.val ^ 2 else 0) +
        3 * (BlendRates.gOldCeilB d.cB d.pd d.j) * (BlendRates.omOldAbsB d.cB) * (5 / 2
            * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) * (∑ q : Fin (d.j
            + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) := by
  have hrhs : 3 / 2 * ((sigAt d.pd (d.j - 2)) * d.P.H1p * (5 / 2 * d.W.Cvth * d.epsS +
      (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) + (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0)
      * (5 / 2 * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
      + ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
      (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp))) * (∑ q : Fin (d.j
      + 1), if q < prevIdx d.j then sigAt d.pd q.val ^ 2 else 0) +
        3 * (BlendRates.gOldCeilB d.cB d.pd d.j) * (BlendRates.omOldAbsB d.cB) * (5 / 2
            * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) * (∑ q : Fin (d.j
            + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) =
      ∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then
        3 / 2 * ((sigAt d.pd (d.j - 2)) * d.P.H1p * (5 / 2 * d.W.Cvth * d.epsS +
            (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) +
            (BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) * (5 / 2 * d.W.Cvth * d.epsS +
            (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
            + ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0) +
            (BlendAcoefRate.SigCapSharpB d.cG d.cB d.pd d.j Wp))) *
            sigAt d.pd kk.val ^ 2 +
          3 * (BlendRates.gOldCeilB d.cB d.pd d.j) * (BlendRates.omOldAbsB d.cB) * (5 / 2
              * d.W.Cvth * d.epsS + (BlendCaps.vthTopCap d.cG d.cB d.pd d.j))
              * sigAt d.pd kk.val else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun kk _ ↦ ?_
    by_cases hk : kk < prevIdx d.j
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, mul_zero, mul_zero, add_zero]
  rw [hrhs]
  refine Finset.sum_le_sum fun kk _ ↦ ?_
  by_cases hk : kk < prevIdx d.j
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact old_term_le d hst hj2 Wp hWp0 hH1p hGam kk hk
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- The older tilt sum from the layer under the newest is `0`. -/
private theorem oldTiltSumB_prevIdx (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    BlendRates.oldTiltSumB c pd j (prevIdx j) = 0 := by
  unfold BlendRates.oldTiltSumB
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

/-- The contribution of the layer under the newest to the sharp blend rate, written out. -/
theorem parent_eq (d : Leaves.LeafData) (Wp : ℝ) :
    BlendAcoefRate.AcapB d.cB d.pd d.j (prevIdx d.j) *
        (BlendAcoefRate.omegaB d.P d.pd d.j (prevIdx d.j) *
            BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j (prevIdx d.j) +
          BlendAcoefRate.alphaSharpB d.cB d.pd d.j Wp (prevIdx d.j) *
            BlendAcoefRate.thetaCapB d.cG d.cB d.pd d.j (prevIdx d.j) +
          BlendAcoefRate.sigDiffCapB d.cG d.cB d.pd d.j Wp (prevIdx d.j)) =
      (1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2 *
        ((BlendRates.rhoOldRateSharpB d.cB d.pd d.j 0 +
            BlendRates.gOldCeilB d.cB d.pd d.j * Wp /
              ((1 - d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2)) *
                  (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) +
          BlendAcoefRate.SigDiffSharpB d.cG d.cB d.pd d.j Wp) := by
  unfold BlendAcoefRate.AcapB BlendAcoefRate.omegaB BlendAcoefRate.thetaCapB
    BlendAcoefRate.alphaSharpB BlendAcoefRate.sigDiffCapB BlendAcoefRate.WcapB
    BlendAcoefRate.LfloorB
  simp only [ite_true, oldTiltSumB_prevIdx, zero_mul, zero_add]

end AffineCore.Skeleton.StageAux.RateSharpSched
