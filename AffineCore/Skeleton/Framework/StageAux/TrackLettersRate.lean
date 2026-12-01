/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Framework.StageAux.TrackLettersOfStanding
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters
import AffineCore.Skeleton.Framework.StageAux.BlendAcoefRate
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.StageAux.RateSharpLineB
import AffineCore.Skeleton.Framework.StageAux.BlendGammaOfStanding
import CAS.CEGA
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The rate letter of the tracking

The track letters ask that the rate of the coefficient `a` of the newest layer in the blend be
small: the sharp rate `raBlendSharp` plus the feedback difference `feedbackDiffCap / sin(phiTopLo)`
must stay below `2 kLogCoef εs` times the floor of the growth rate `a · u`. `budget_of_raBound`
proves this in standing once `raBlendSharp ≤ εs σ_{j-1} s_j Ra` and `18 (Ra + ...) ≤ kLogCoef`.

We bound every piece of the sharp rate in standing, in units of `εs σ_{j-1} s_j`: the rate of `rho`
of the previous layer (`rhoOldRateSharpB_le`), the caps on the gradient differences and the rate of
`rho` of the top layer (`SigDiffSharpB_le`, `RhoCapSharpB_le`, `SigCapSharpB_le`), the log rate of
the previous amplitude (`alphaSharpB_prev_le`), the parent line (`parent_line_le`) and the feedback
difference (`feedbackDiffCapWith_le`, `feedbackDiffCap_div_le`). The schedule enters through the
sums of older clocks and tilts, which are dominated by `εs` times the last term.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.TrackLettersRate

open Leaves Protocol BoxesGeneric StageAnalysis BlendRates BlendAcoefRate TrackLettersOfStanding

/-- In standing the carried upper window of the old relative tilts is `2 Cvth`. -/
theorem vthOldHiA_val (d : LeafData) (hst : GenStanding d) : d.cB.carried.vthOldHiA =
    2 * d.W.Cvth :=
  GrowthFactsBRatesOfLetters.vthOldHiA_eqB hst.hcBeq

/-- In standing `CW > 0`. -/
theorem CW_pos (d : LeafData) (hst : GenStanding d) : 0 < d.W.CW := by
  have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith

/-- In standing the cap `vthTopCap` on the top tilt gap in the blend lies in `[s_j, (5/4) s_j]` and
is nonnegative. -/
theorem vthTopCap_window (d : LeafData) (hst : GenStanding d) :
    0 ≤ BlendCaps.vthTopCap d.cG d.cB d.pd d.j ∧
      tiltScaleAt d.pd d.j ≤ BlendCaps.vthTopCap d.cG d.cB d.pd d.j ∧
      BlendCaps.vthTopCap d.cG d.cB d.pd d.j ≤ 5 / 4 * tiltScaleAt d.pd d.j := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨h1, h2, h3, h4⟩ := drift_small d hst
  have hlo : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by
    rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hhi : d.cG.box.vthTopHiR = 1 := by rw [RecoverGParent.box_eq_ofLetters d hst]; rfl
  have hdr : d.cB.vthTopDriftA = 2 * (d.L.blendInnerDrift d.W * d.epsS) := by rw [cB_eq d hst]; rfl
  unfold BlendCaps.vthTopCap
  rw [hlo, hhi, hdr, abs_one, abs_of_nonneg (by linarith)]
  have hmax : max (1 - d.L.kGrowthDrift * d.epsS) 1 = 1 := max_eq_right (by linarith)
  rw [hmax]
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith
  · exact mul_le_mul_of_nonneg_right (by linarith) hs0.le

/-- In standing the clocks of the layers below the previous one add up to at most
`(21/20) εs σ_{j-1}`. -/
private theorem sum_old_sigma_le (d : LeafData) (hst : GenStanding d) :
    (∑ kk : Fin (d.j + 1), if kk < BoxesGrowth.prevIdx d.j then Readout.sigma d.pd kk.val else 0) ≤
      21 / 20 * (d.epsS * sigAt d.pd (d.j - 1)) := by
  have hpre := GrowthPlanting.PreStanding.of hst
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hεs := hst.hεs
  have h := GrowthFactsBRatesOfLetters.sum_old_sigma_le hpre
  have hp := GrowthFactsBRatesOfLetters.sigma_pred_le hpre
  have hσ := sigAt_prev_pos d hst
  rw [sigAt_prev_eq d hst] at hσ ⊢
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hc : 1 ≤ 21 / 20 * (1 - d.epsS) := by nlinarith
  have h2 : d.S.sigma (d.j - 1) / (1 - d.epsS) ≤ 21 / 20 * (d.epsS * d.S.sigma d.j) := by
    rw [div_le_iff₀ h1ε]
    have h0 : 0 ≤ d.epsS * d.S.sigma d.j := by positivity
    calc d.S.sigma (d.j - 1) ≤ d.epsS * d.S.sigma d.j := hp
      _ = d.epsS * d.S.sigma d.j * 1 := by ring
      _ ≤ d.epsS * d.S.sigma d.j * (21 / 20 * (1 - d.epsS)) := mul_le_mul_of_nonneg_left hc h0
      _ = 21 / 20 * (d.epsS * d.S.sigma d.j) * (1 - d.epsS) := by ring
  exact h.trans h2

/-- `Γ_{n+1} = σ_n sin s_{n+1}` on the readout. -/
theorem Gam_succ_eq (d : LeafData) (n : ℕ) :
    d.S.Gam d.P d.N1 d.k (n + 1) = d.S.sigma n * Real.sin (d.S.sTilt d.P d.N1 d.k (n + 1)) := by rfl

/-- In standing `Σ_{2 ≤ i ≤ j} s_i σ_{i-1} ≤ (11/10) εs^2 s_j σ_{j-1}`. -/
private theorem sum_sTilt_sigma_le (d : LeafData) (hst : GenStanding d) :
    (∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) ≤
      11 / 10 * (d.epsS ^ 2 * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) := by
  have hpre := GrowthPlanting.PreStanding.of hst
  have hj := hst.one_le
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hεs := hst.hεs
  have hσ := sigAt_prev_pos d hst
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have : Finset.Icc 2 d.j = ∅ := by ext i; simp; omega
    rw [this, Finset.sum_empty]; positivity
  have h := GrowthFactsBRatesOfLetters.sum_sTilt_sigma_le hpre hst.one_le (Nat.le_succ _)
  have hclock : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
    have hH := hst.hH
    rw [hst.hCdef] at hH
    rw [Nat.add_sub_cancel]
    refine ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), ?_⟩⟩
    exact hH.clock_all n hn (by omega)
  obtain ⟨-, -, hS3, -, hS5, -, -, -, hS9, -⟩ := hst.hschedF (d.j + 1) hclock
  obtain ⟨hsj0, hsjε, -⟩ := hS3.1 d.j hj2 (Nat.le_succ _)
  have hS9' := (hS9.1 (d.j + 1) (by omega) le_rfl).1
  rw [Nat.add_sub_cancel, show d.j + 1 - 2 = d.j - 1 from by omega] at hS9'
  obtain ⟨hLpos, hL1, -⟩ := hS5.1 (d.j + 1) (by omega) le_rfl
  have hΓj : d.S.Gam d.P d.N1 d.k d.j ≤
      d.S.sigma (d.j - 1) * tiltAlong d.P d.N1 d.k d.S.sigma d.j := by
    have e := Gam_succ_eq d (d.j - 1)
    rw [show d.j - 1 + 1 = d.j from by omega] at e
    rw [e]
    have hσp : 0 ≤ d.S.sigma (d.j - 1) := (hst.hH.sigma_pos (d.j - 1) (by omega)).le
    exact mul_le_mul_of_nonneg_left (Real.sin_le hsj0.le) hσp
  have eσ : sigAt d.pd (d.j - 1) = d.S.sigma d.j := sigAt_prev_eq d hst
  have es : tiltScaleAt d.pd d.j = tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := by
    rw [tiltScaleAt_eq]; rfl
  rw [eσ, es]
  rw [es] at hs0 hsε
  rw [eσ] at hσ
  set σ := d.S.sigma d.j
  set sN := tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1)
  set L := logGain d.P d.N1 d.k (d.j + 1)
  have hσp : d.S.sigma (d.j - 1) = sN * σ / L := by grind
  have hσp_le : d.S.sigma (d.j - 1) ≤ d.epsS * (sN * σ) := by
    rw [hσp, div_le_iff₀ hLpos]
    have : 0 ≤ sN * σ := by positivity
    nlinarith
  have hΓj' : d.S.Gam d.P d.N1 d.k d.j ≤ d.epsS ^ 2 * (sN * σ) := by
    calc d.S.Gam d.P d.N1 d.k d.j ≤
          d.S.sigma (d.j - 1) * tiltAlong d.P d.N1 d.k d.S.sigma d.j := hΓj
      _ ≤ d.epsS * (sN * σ) * d.epsS :=
          mul_le_mul hσp_le hsjε hsj0.le (by positivity)
      _ = d.epsS ^ 2 * (sN * σ) := by ring
  have h1ε : 0 < 1 - d.epsS := by linarith
  have hX : 0 ≤ d.epsS ^ 2 * (sN * σ) := by positivity
  have hc : (1 + d.epsS) ≤ 11 / 10 * (1 - d.epsS) := by nlinarith
  have h2 : (1 - d.epsS) * (∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) ≤
      (1 - d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sN * σ))) := by
    calc (1 - d.epsS) * (∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1))
        ≤ (1 + d.epsS) * d.S.Gam d.P d.N1 d.k d.j := h
      _ ≤ (1 + d.epsS) * (d.epsS ^ 2 * (sN * σ)) := mul_le_mul_of_nonneg_left hΓj' (by linarith)
      _ ≤ 11 / 10 * (1 - d.epsS) * (d.epsS ^ 2 * (sN * σ)) := mul_le_mul_of_nonneg_right hc hX
      _ = (1 - d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sN * σ))) := by ring
  exact le_of_mul_le_mul_left h2 h1ε

/-- In standing, for `V ≥ 0`, the sharp rate of `rho` of the previous layer is at most
`CW εs ((23/5) Cvth εs s_j σ_{j-1} + (21/10) V σ_{j-1})`. -/
theorem rhoOldRateSharpB_le (d : LeafData) (hst : GenStanding d) {Vv : ℝ} (hV : 0 ≤ Vv) :
    rhoOldRateSharpB d.cB d.pd d.j Vv ≤
      d.W.CW * d.epsS * (23 / 5 * d.W.Cvth *
        (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
        21 / 10 * Vv * sigAt d.pd (d.j - 1)) := by
  have hpre := GrowthPlanting.PreStanding.of hst
  obtain ⟨hs0, _, h28⟩ := scale_window d hst
  obtain ⟨hom0, hom⟩ := RateSharpSched.omOldAbsB_le d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hCv := hst.hW.Cvth_gt
  have hσ := sigAt_prev_pos d hst
  have hsum := GrowthFactsBRatesOfLetters.vthTop_oldSum_le hpre (C := 2 * Vv)
    (vthOldHiA_val d hst) hom0
  have heq : rhoOldRateSharpB d.cB d.pd d.j Vv =
      1 / 2 * ∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then
        omOldAbsB d.cB * sigAt d.pd kk.val *
            (2 * BlendRates.oldTiltSumB d.cB d.pd d.j kk + 2 * Vv) else 0 := by
    unfold rhoOldRateSharpB
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun kk _ ↦ ?_)
    split_ifs
    · show omOldAbsB d.cB * sigAt d.pd kk.val * (BlendRates.oldTiltSumB d.cB d.pd d.j kk + Vv) = _
      ring
    · simp
  have h1 := sum_sTilt_sigma_le d hst
  have h2 := sum_old_sigma_le d hst
  rw [heq]
  set X := d.epsS ^ 2 * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) with hX
  set Y := d.epsS * sigAt d.pd (d.j - 1) with hY
  have hS : (∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then
        omOldAbsB d.cB * sigAt d.pd kk.val *
            (2 * BlendRates.oldTiltSumB d.cB d.pd d.j kk + 2 * Vv) else 0) ≤
      2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * X) + 2 * Vv * (21 / 20 * Y)) := by
    refine hsum.trans ?_
    have hin : 4 * d.W.Cvth * (1 + d.epsS) *
          (∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) +
        2 * Vv * (∑ kk : Fin (d.j + 1), if kk <
          BoxesGrowth.prevIdx d.j then Readout.sigma d.pd kk.val else 0) ≤
        4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * X) + 2 * Vv * (21 / 20 * Y) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hpos : 0 ≤ 4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * X) + 2 * Vv * (21 / 20 * Y) := by
      positivity
    exact (mul_le_mul_of_nonneg_left hin hom0).trans (mul_le_mul_of_nonneg_right hom hpos)
  have hXe : X = d.epsS * (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) := by
    rw [hX]; ring
  have hYe : Y = d.epsS * sigAt d.pd (d.j - 1) := hY
  have hA : 4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * X) ≤ 23 / 5 * d.W.Cvth * X := by
    have : 0 ≤ d.W.Cvth * X := by positivity
    nlinarith
  calc 1 / 2 * (∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then
        omOldAbsB d.cB * sigAt d.pd kk.val *
            (2 * BlendRates.oldTiltSumB d.cB d.pd d.j kk + 2 * Vv) else 0)
      ≤ 1 / 2 * (2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * X) +
            2 * Vv * (21 / 20 * Y))) :=
        mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 1 / 2 * (2 * d.W.CW * (23 / 5 * d.W.Cvth * X + 2 * Vv * (21 / 20 * Y))) := by
        have : 0 ≤ d.W.CW := hCW.le
        nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * d.W.CW)]
    _ = d.W.CW * d.epsS * (23 / 5 * d.W.Cvth *
        (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
        21 / 10 * Vv * sigAt d.pd (d.j - 1)) := by rw [hXe, hYe]; ring

/-- In standing the old-gradient ceiling `gOldCeilB` lies in `[0, 2 εs σ_{j-1}^2 s_j]`. -/
theorem gOldCeilB_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ gOldCeilB d.cB d.pd d.j ∧
      gOldCeilB d.cB d.pd d.j ≤
        2 * (d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j)) := by
  have hj := hst.one_le
  obtain ⟨_, hA0⟩ := A0_le d hst
  have hold := oldMassB_le d hst
  have hold0 := oldMassB_nonneg d hst
  have heq : gOldCeilB d.cB d.pd d.j = |(setupAt d.pd d.j).P.A0| +
      RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
    unfold gOldCeilB RecoverBPampBoxes.oldMassB
    congr 1
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have : (k < BoxesGeneric.prevIdx d.j) ↔ (k.val + 2 ≤ d.j) := by
      rw [Fin.lt_def]; simp [BoxesGeneric.prevIdx]; omega
    by_cases hk : k.val + 2 ≤ d.j
    · rw [ite_eq_left (this.2 hk), ite_eq_left hk]
    · rw [ite_eq_right (fun h ↦ hk (this.1 h)), ite_eq_right hk]
  rw [heq]
  exact ⟨by positivity, by linarith⟩

/-- In standing `omPrevR σ_{j-1} = kBlendPrev εs σ_{j-1}`. -/
private theorem Wp_eq (d : LeafData) (hst : GenStanding d) :
    d.cB.omPrevR * sigAt d.pd (d.j - 1) = d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) := by
  rw [cB_eq d hst]; rfl

/-- A constant factor comes out of the sum over the layers below the previous one. -/
private theorem sum_old_mul_const {j : ℕ} (f : Fin (j + 1) → ℝ) (c : ℝ) :
    (∑ kk : Fin (j + 1), if kk < BoxesGeneric.prevIdx j then f kk * c else 0) =
      (∑ kk : Fin (j + 1), if kk < BoxesGeneric.prevIdx j then f kk else 0) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun kk _ ↦ ?_)
  split_ifs <;> simp

/-- In standing the sharp cap on the gradient difference between the top two layers is at most
`εs σ_{j-1} s_j^2 ((25/16) kBlendPrev + 12 CW Cvth εs + (7/2) CW)`. -/
private theorem SigDiffSharpB_le (d : LeafData) (hst : GenStanding d) :
    SigDiffSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j ^ 2 *
        (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth * d.epsS + 7 / 2 * d.W.CW) := by
  have hpre := GrowthPlanting.PreStanding.of hst
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨hV0, hVlo, hVhi⟩ := vthTopCap_window d hst
  obtain ⟨hom0, hom⟩ := RateSharpSched.omOldAbsB_le d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hCv := hst.hW.Cvth_gt
  have hσ := sigAt_prev_pos d hst
  have hkBP := hst.hL.kBlendPrev_pos
  set V := BlendCaps.vthTopCap d.cG d.cB d.pd d.j
  set sc := tiltScaleAt d.pd d.j
  set σ := sigAt d.pd (d.j - 1)
  have hsum := GrowthFactsBRatesOfLetters.vthTop_oldSum_le hpre (C := V) (vthOldHiA_val d hst) hom0
  have h1 := sum_sTilt_sigma_le d hst
  have h2 := sum_old_sigma_le d hst
  unfold SigDiffSharpB
  rw [Wp_eq d hst]
  have hold : (∑ k : Fin (d.j + 1), if k < BoxesGeneric.prevIdx d.j then
      omOldAbsB d.cB * sigAt d.pd k.val * (V * (2 * oldTiltSumB d.cB d.pd d.j k + V)) else 0) ≤
      2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ))) +
        V * (21 / 20 * (d.epsS * σ))) * V := by
    have hre : (∑ k : Fin (d.j + 1), if k < BoxesGeneric.prevIdx d.j then
        omOldAbsB d.cB * sigAt d.pd k.val * (V * (2 * oldTiltSumB d.cB d.pd d.j k + V)) else 0) =
        (∑ k : Fin (d.j + 1), if k < BoxesGeneric.prevIdx d.j then
          omOldAbsB d.cB * sigAt d.pd k.val *
              (2 * BlendRates.oldTiltSumB d.cB d.pd d.j k + V) else 0) * V := by
      rw [← sum_old_mul_const]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      split_ifs
      · show omOldAbsB d.cB * sigAt d.pd k.val *
            (V * (2 * BlendRates.oldTiltSumB d.cB d.pd d.j k + V)) = _
        ring
      · rfl
    rw [hre]
    refine mul_le_mul_of_nonneg_right (hsum.trans ?_) hV0
    have hin : 4 * d.W.Cvth * (1 + d.epsS) *
          (∑ i ∈ Finset.Icc 2 d.j, d.S.sTilt d.P d.N1 d.k i * d.S.sigma (i - 1)) +
        V * (∑ kk : Fin (d.j + 1), if kk <
          BoxesGrowth.prevIdx d.j then Readout.sigma d.pd kk.val else 0) ≤
        4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ))) +
          V * (21 / 20 * (d.epsS * σ)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 hV0)
    have hpos : 0 ≤ 4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ))) +
        V * (21 / 20 * (d.epsS * σ)) := by positivity
    exact (mul_le_mul_of_nonneg_left hin hom0).trans (mul_le_mul_of_nonneg_right hom hpos)
  have hV2 : V ^ 2 ≤ 25 / 16 * sc ^ 2 := by nlinarith
  have hWV : d.L.kBlendPrev * d.epsS * σ * V ^ 2 ≤
      d.L.kBlendPrev * d.epsS * σ * (25 / 16 * sc ^ 2) :=
    mul_le_mul_of_nonneg_left hV2 (by positivity)
  have hA : 2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ))) +
        V * (21 / 20 * (d.epsS * σ))) * V ≤
      d.epsS * σ * sc ^ 2 * (12 * d.W.CW * d.W.Cvth * d.epsS + 7 / 2 * d.W.CW) := by
    have hT1 :
        2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ)))) * V ≤
        12 * d.W.CW * d.W.Cvth * d.epsS * (d.epsS * σ * sc ^ 2) := by
      have h0 : 0 ≤ d.W.CW * d.W.Cvth * (d.epsS ^ 2 * (sc * σ)) := by positivity
      calc 2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ)))) * V
          = (8 * ((1 + d.epsS) * (11 / 10))) *
            (d.W.CW * d.W.Cvth * (d.epsS ^ 2 * (sc * σ))) * V := by ring
        _ ≤ (8 * (23 / 20)) * (d.W.CW * d.W.Cvth * (d.epsS ^ 2 * (sc * σ))) * (5 / 4 * sc) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) h0) hVhi hV0 (by positivity)
        _ = 23 / 2 * d.W.CW * d.W.Cvth * d.epsS * (d.epsS * σ * sc ^ 2) := by ring
        _ ≤ 12 * d.W.CW * d.W.Cvth * d.epsS * (d.epsS * σ * sc ^ 2) := by
            have : 0 ≤ d.W.CW * d.W.Cvth * d.epsS * (d.epsS * σ * sc ^ 2) := by positivity
            nlinarith
    have hT2 : 2 * d.W.CW * (V * (21 / 20 * (d.epsS * σ))) * V ≤
        7 / 2 * d.W.CW * (d.epsS * σ * sc ^ 2) := by
      calc 2 * d.W.CW * (V * (21 / 20 * (d.epsS * σ))) * V =
            21 / 10 * d.W.CW * (d.epsS * σ) * V ^ 2 := by ring
        _ ≤ 21 / 10 * d.W.CW * (d.epsS * σ) * (25 / 16 * sc ^ 2) :=
            mul_le_mul_of_nonneg_left hV2 (by positivity)
        _ ≤ 7 / 2 * d.W.CW * (d.epsS * σ * sc ^ 2) := by
            have : 0 ≤ d.W.CW * (d.epsS * σ * sc ^ 2) := by positivity
            nlinarith
    have hsplit : 2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ))) +
        V * (21 / 20 * (d.epsS * σ))) * V =
        2 * d.W.CW * (4 * d.W.Cvth * (1 + d.epsS) * (11 / 10 * (d.epsS ^ 2 * (sc * σ)))) * V +
          2 * d.W.CW * (V * (21 / 20 * (d.epsS * σ))) * V := by ring
    rw [hsplit]
    have : 12 * d.W.CW * d.W.Cvth * d.epsS * (d.epsS * σ * sc ^ 2) +
        7 / 2 * d.W.CW * (d.epsS * σ * sc ^ 2) =
        d.epsS * σ * sc ^ 2 * (12 * d.W.CW * d.W.Cvth * d.epsS + 7 / 2 * d.W.CW) := by ring
    linarith
  nlinarith

/-- In standing every tilt scale up to stage `j` is positive. -/
theorem tiltScaleAt_pos_all (d : LeafData) (hst : GenStanding d) (i : ℕ) (hi : i ≤ d.j) :
    0 < tiltScaleAt d.pd i := by
  have h := GrowthPlanting.sTilt_pos (GrowthPlanting.PreStanding.of hst) i hi
  have heq : tiltScaleAt d.pd i = d.S.sTilt d.P d.N1 d.k (i + 1) :=
    (ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k i).symm
  rw [heq]; exact h

/-- In standing the sharp cap on the rate of `rho` of the top layer is at most
`εs σ_{j-1} s_j ((23/5) CW Cvth εs + (21/8) CW + (5/4) kBlendPrev)`. -/
theorem RhoCapSharpB_le (d : LeafData) (hst : GenStanding d) :
    RhoCapSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j *
        (23 / 5 * d.W.CW * d.W.Cvth * d.epsS + 21 / 8 * d.W.CW + 5 / 4 * d.L.kBlendPrev) := by
  obtain ⟨hV0, _, hVhi⟩ := vthTopCap_window d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hσ := sigAt_prev_pos d hst
  have hkBP := hst.hL.kBlendPrev_pos
  have hρ := rhoOldRateSharpB_le d hst hV0
  unfold RhoCapSharpB
  rw [Wp_eq d hst]
  have h1 : d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG
      d.cB d.pd d.j ≤
      d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) * (5 / 4 * tiltScaleAt d.pd d.j) :=
    mul_le_mul_of_nonneg_left hVhi (by positivity)
  have h2 : d.W.CW * d.epsS *
      (23 / 5 * d.W.Cvth * (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
        21 / 10 * BlendCaps.vthTopCap d.cG d.cB d.pd d.j * sigAt d.pd (d.j - 1)) ≤
      d.W.CW * d.epsS * (23 / 5 * d.W.Cvth *
        (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
        21 / 10 * (5 / 4 * tiltScaleAt d.pd d.j) * sigAt d.pd (d.j - 1)) := by nlinarith
  nlinarith

/-- In standing the sharp cap on the gradient rate of the top layer is nonnegative and at most
`εs σ_{j-1} s_j ((23/5) CW Cvth εs + (21/8) CW + (25/16) kBlendPrev s_j)`. -/
theorem SigCapSharpB_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ SigCapSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ∧
    SigCapSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j *
        (23 / 5 * d.W.CW * d.W.Cvth * d.epsS + 21 / 8 * d.W.CW + 25 / 16 * d.L.kBlendPrev *
          tiltScaleAt d.pd d.j) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨hV0, _, hVhi⟩ := vthTopCap_window d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hCv := hst.hW.Cvth_gt
  have hσ := sigAt_prev_pos d hst
  have hkBP := hst.hL.kBlendPrev_pos
  have hρ := rhoOldRateSharpB_le d hst hV0
  have hρ0 : 0 ≤ rhoOldRateSharpB d.cB d.pd d.j (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by
    refine rhoOldRateSharpB_nonneg _ _ _ (fun i hi ↦ ?_) ?_ (fun l hl ↦ ?_) hV0
    · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
          exact (hst.hH.sigma_pos (i + 1) (by omega)).le
    · rw [vthOldHiA_val d hst]; linarith
    · exact (tiltScaleAt_pos_all d hst l hl).le
  unfold SigCapSharpB
  rw [Wp_eq d hst]
  have hV2 : BlendCaps.vthTopCap d.cG d.cB d.pd d.j ^ 2 ≤ 25 / 16 * tiltScaleAt d.pd d.j ^ 2 := by
    nlinarith
  have h1 : d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) * BlendCaps.vthTopCap d.cG
      d.cB d.pd d.j ^ 2 ≤
      d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1) * (25 / 16 * tiltScaleAt d.pd d.j ^ 2) :=
    mul_le_mul_of_nonneg_left hV2 (by positivity)
  have h2 : d.W.CW * d.epsS *
      (23 / 5 * d.W.Cvth * (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
        21 / 10 * BlendCaps.vthTopCap d.cG d.cB d.pd d.j * sigAt d.pd (d.j - 1)) ≤
      d.W.CW * d.epsS * (23 / 5 * d.W.Cvth *
        (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
        21 / 10 * (5 / 4 * tiltScaleAt d.pd d.j) * sigAt d.pd (d.j - 1)) := by cas
  constructor
  · positivity
  · nlinarith

/-- In standing the log rate of the gradient size of the previous layer is nonnegative and at most
`εs^2 σ_{j-1} s_j ((23/5) CW Cvth + 4 kBlendPrev)`. -/
private theorem alphaSharpB_prev_le (d : LeafData) (hst : GenStanding d) :
    0 ≤ alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) (BoxesGeneric.prevIdx d.j) ∧
    alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) (BoxesGeneric.prevIdx d.j) ≤
      d.epsS ^ 2 * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j *
        (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨_, ha1⟩ := aPrevTolA_window d hst
  obtain ⟨hg0, hg⟩ := gOldCeilB_le d hst
  have hεs := hst.hεs
  have hCv := hst.hW.Cvth_gt
  have hσ := sigAt_prev_pos d hst
  have hkBP := hst.hL.kBlendPrev_pos
  have hρ := rhoOldRateSharpB_le d hst (le_refl (0 : ℝ))
  have hρ0 : 0 ≤ rhoOldRateSharpB d.cB d.pd d.j 0 := by
    refine rhoOldRateSharpB_nonneg _ _ _ (fun i hi ↦ ?_) ?_ (fun l hl ↦ ?_) le_rfl
    · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
          exact (hst.hH.sigma_pos (i + 1) (by omega)).le
    · rw [vthOldHiA_val d hst]; linarith
    · exact (tiltScaleAt_pos_all d hst l hl).le
  unfold alphaSharpB WcapB LfloorB
  rw [ite_eq_left rfl, ite_eq_left rfl, Wp_eq d hst]
  have hL : 0 < (1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 := by nlinarith
  have hfrac : gOldCeilB d.cB d.pd d.j * (d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1)) /
      ((1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2) ≤
      4 * d.L.kBlendPrev * (d.epsS ^ 2 * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by
    rw [div_le_iff₀ hL]
    calc gOldCeilB d.cB d.pd d.j * (d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1))
        ≤ 2 * (d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j)) *
            (d.L.kBlendPrev * d.epsS * sigAt d.pd (d.j - 1)) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 4 * d.L.kBlendPrev * (d.epsS ^ 2 * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) *
            (1 / 2 * sigAt d.pd (d.j - 1) ^ 2) := by ring
      _ ≤ 4 * d.L.kBlendPrev * (d.epsS ^ 2 * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) *
            ((1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
            (by positivity)
  constructor
  · positivity
  · nlinarith

/-- The angle cap between the previous and the top layer is `vthTopCap`. -/
private theorem thetaCapB_prev_eq (d : LeafData) :
    thetaCapB d.cG d.cB d.pd d.j (BoxesGeneric.prevIdx d.j) =
      BlendCaps.vthTopCap d.cG d.cB d.pd d.j := by
  unfold thetaCapB oldTiltSumB
  have : (∑ l : Fin (d.j + 1), if BoxesGeneric.prevIdx d.j < l ∧ l ≤ BoxesGeneric.prevIdx d.j then
      d.cB.carried.vthOldHiA * tiltScaleAt d.pd l else 0) = 0 := by
    refine Finset.sum_eq_zero (fun l _ ↦ ?_)
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  rw [this, zero_add]

/-- In standing the contribution of the previous layer to the rate of `a`, its gradient cap times
the rates of its gradient and of the gradient difference, is at most `(3/2) εs σ_{j-1}^3 s_j^2`
times the constants of `alphaSharpB_prev_le` and `SigDiffSharpB_le`. -/
theorem parent_line_le (d : LeafData) (hst : GenStanding d) :
    AcapB d.cB d.pd d.j (BoxesGeneric.prevIdx d.j) *
        (omegaB d.P d.pd d.j (BoxesGeneric.prevIdx d.j) * thetaCapB d.cG d.cB d.pd d.j
          (BoxesGeneric.prevIdx d.j) +
          alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1))
            (BoxesGeneric.prevIdx d.j) *
            thetaCapB d.cG d.cB d.pd d.j (BoxesGeneric.prevIdx d.j) +
          sigDiffCapB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1))
            (BoxesGeneric.prevIdx d.j)) ≤
      3 / 2 * (d.epsS * sigAt d.pd (d.j - 1) ^ 3 * tiltScaleAt d.pd d.j ^ 2) *
        (5 / 4 * d.epsS * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) +
          (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth * d.epsS + 7 / 2 * d.W.CW)) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨_, ha1⟩ := aPrevTolA_window d hst
  obtain ⟨hV0, hVlo, hVhi⟩ := vthTopCap_window d hst
  obtain ⟨hα0, hα⟩ := alphaSharpB_prev_le d hst
  have hSD := SigDiffSharpB_le d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hCv := hst.hW.Cvth_gt
  have hσ := sigAt_prev_pos d hst
  have hkBP := hst.hL.kBlendPrev_pos
  rw [thetaCapB_prev_eq d]
  have hω : omegaB d.P d.pd d.j (BoxesGeneric.prevIdx d.j) = 0 := by
    unfold omegaB; rw [ite_eq_left rfl]
  have hsd : sigDiffCapB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1))
      (BoxesGeneric.prevIdx d.j) =
      SigDiffSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) := by
    unfold sigDiffCapB; rw [ite_eq_left rfl]
  have hAc : AcapB d.cB d.pd d.j (BoxesGeneric.prevIdx d.j) =
      (1 + d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 := by
    unfold AcapB; rw [ite_eq_left rfl]
  rw [hω, hsd, hAc, zero_mul, zero_add]
  set σ := sigAt d.pd (d.j - 1)
  set sc := tiltScaleAt d.pd d.j
  set V := BlendCaps.vthTopCap d.cG d.cB d.pd d.j
  have hαV : alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * σ) (BoxesGeneric.prevIdx d.j) * V ≤
      d.epsS ^ 2 * σ * sc * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) * (5 / 4 * sc) :=
    mul_le_mul hα hVhi hV0 (by positivity)
  have hsum0 : 0 ≤ alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * σ) (BoxesGeneric.prevIdx d.j) * V +
      SigDiffSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * σ) := by
    have hSD0 : 0 ≤ SigDiffSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * σ) := by
      unfold SigDiffSharpB
      refine add_nonneg (by rw [Wp_eq d hst]; positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
      split_ifs with hk
      · have hσk : 0 ≤ sigAt d.pd k.val := by
          rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
              exact (hst.hH.sigma_pos (k.val + 1) (by omega)).le
        have hot : 0 ≤ oldTiltSumB d.cB d.pd d.j k :=
          oldTiltSumB_nonneg _ _ _ (by rw [vthOldHiA_val d hst]; linarith)
            (fun l hl ↦ (tiltScaleAt_pos_all d hst l hl).le) k
        have := (RateSharpSched.omOldAbsB_le d hst).1
        positivity
      · exact le_rfl
    positivity
  calc (1 + d.cB.carried.aPrevTolA) * σ ^ 2 *
        (alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * σ) (BoxesGeneric.prevIdx d.j) * V +
          SigDiffSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * σ))
      ≤ 3 / 2 * σ ^ 2 *
        (d.epsS ^ 2 * σ * sc * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) * (5 / 4 * sc) +
          d.epsS * σ * sc ^ 2 * (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth *
            d.epsS + 7 / 2 * d.W.CW)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (add_le_add hαV hSD)
          hsum0 (by positivity)
    _ = 3 / 2 * (d.epsS * σ ^ 3 * sc ^ 2) *
        (5 / 4 * d.epsS * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) +
          (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth * d.epsS + 7 / 2 * d.W.CW)) := by ring

/-- In standing `Cvth εs ≤ 1/880`. -/
private theorem Cvth_epsS_small (d : LeafData) (hst : GenStanding d) :
    d.W.Cvth * d.epsS ≤ 1 / 880 := by
  obtain ⟨_, -, -, h4⟩ := drift_small d hst
  have hdom := hst.hDom.kGrowthDrift_dom
  have hεs := hst.hεs
  have hCW : 5 / 2 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCS := hst.hW.CS_gt
  have hCv := hst.hW.Cvth_gt
  have hkε : d.L.kGrowthDrift * d.epsS ≤ 1 / 4 := by
    obtain ⟨-, h2, h3, -⟩ := drift_small d hst; linarith
  have hA : 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS * d.epsS ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_right hdom hεs.le) hkε
  have hB : 220 * (d.W.Cvth * d.epsS) ≤ 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS * d.epsS := by
    have e : 88 * d.W.CW * d.W.Cvth ^ 2 * d.W.CS * d.epsS =
        (88 * (d.W.CW * d.W.CS * d.W.Cvth)) * (d.W.Cvth * d.epsS) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul (le_of_lt hCW) (le_of_lt hCS) zero_le_one
        (by linarith : (0 : ℝ) ≤ d.W.CW)]
  linarith

/-- In standing, for `j ≥ 2`, the readout clock `S.sigma (j - 1)`, which is `sigAt (j - 2)`, is at
most `εs s_j sigAt (j - 1)`. -/
private theorem sigma_pred_le_eps_s (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    d.S.sigma (d.j - 1) ≤ d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hεs := hst.hεs
  have hσ := sigAt_prev_pos d hst
  have hclock : SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
    have hH := hst.hH
    rw [hst.hCdef] at hH
    rw [Nat.add_sub_cancel]
    refine ⟨hH.sigma_zero, fun n hn hnj ↦ ⟨hH.sigma_pos n (by omega), ?_⟩⟩
    exact hH.clock_all n hn (by omega)
  obtain ⟨-, -, -, -, hS5, -, -, -, hS9, -⟩ := hst.hschedF (d.j + 1) hclock
  have hS9' := (hS9.1 (d.j + 1) (by omega) le_rfl).1
  rw [Nat.add_sub_cancel, show d.j + 1 - 2 = d.j - 1 from by omega] at hS9'
  obtain ⟨hLpos, hL1, -⟩ := hS5.1 (d.j + 1) (by omega) le_rfl
  have eσ : sigAt d.pd (d.j - 1) = d.S.sigma d.j := sigAt_prev_eq d hst
  have es : tiltScaleAt d.pd d.j = tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) := by
    rw [tiltScaleAt_eq]; rfl
  rw [eσ, es]
  rw [es] at hs0
  rw [eσ] at hσ
  have hσp : d.S.sigma (d.j - 1) = tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) * d.S.sigma d.j /
      logGain d.P d.N1 d.k (d.j + 1) := by grind
  rw [hσp, div_le_iff₀ hLpos]
  have : 0 ≤ tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 1) * d.S.sigma d.j := by positivity
  nlinarith

/-- In standing each layer below the previous one has a positive clock at most `εs s_j σ_{j-1}`. -/
theorem sigAt_old_le (d : LeafData) (hst : GenStanding d) (kk : Fin (d.j + 1))
    (hk : kk < BoxesGeneric.prevIdx d.j) :
    0 < sigAt d.pd kk.val ∧ sigAt d.pd kk.val ≤
      d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) := by
  have hj := hst.one_le
  have hk' : kk.val + 2 ≤ d.j := by rw [Fin.lt_def] at hk; simp [BoxesGeneric.prevIdx] at hk; omega
  have hmono := RecoverGTop.sigmaClock_mono d hst (p := kk.val + 1)
      (q := d.j - 1) (by omega) (by omega)
  rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]
  refine ⟨hst.hH.sigma_pos (kk.val + 1) (by omega), ?_⟩
  exact hmono.trans (sigma_pred_le_eps_s d hst (by omega))

/-- `omOldAbsB` times the sum of `σ_k thetaCapB k` over the older layers is the sharp rate
`rhoOldRateSharpB` at `vthTopCap`. -/
private theorem sum_sigma_thetaCap_eq (d : LeafData) :
    omOldAbsB d.cB * (∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then
        sigAt d.pd kk.val * thetaCapB d.cG d.cB d.pd d.j kk else 0) =
      rhoOldRateSharpB d.cB d.pd d.j (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by
  unfold rhoOldRateSharpB thetaCapB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun kk _ ↦ ?_)
  split_ifs <;> ring

/-- In standing the sum of `σ_k thetaCapB k` over the older layers is at most
`(4/3) εs σ_{j-1} s_j`. -/
theorem sum_sigma_thetaCap_le (d : LeafData) (hst : GenStanding d) :
    (∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then
        sigAt d.pd kk.val * thetaCapB d.cG d.cB d.pd d.j kk else 0) ≤
      4 / 3 * (d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j)) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨hV0, _, hVhi⟩ := vthTopCap_window d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hσ := sigAt_prev_pos d hst
  have hCvε := Cvth_epsS_small d hst
  have hom : omOldAbsB d.cB = 2 * d.W.CW :=
    GrowthFactsBRatesOfLetters.omOldAbsB_eq hst.hW
      (GrowthFactsBRatesOfLetters.omOldHiA_eqB hst.hcBeq)
      (GrowthFactsBRatesOfLetters.omOldLoA_eqB hst.hcBeq)
  have heq := sum_sigma_thetaCap_eq d
  have hρ := rhoOldRateSharpB_le d hst hV0
  rw [hom] at heq
  have h2 : 2 * d.W.CW * (∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then
        sigAt d.pd kk.val * thetaCapB d.cG d.cB d.pd d.j kk else 0) ≤
      2 * d.W.CW * (4 / 3 * (d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j))) := by
    rw [heq]
    refine hρ.trans ?_
    have hx : 0 ≤ d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hVhi
        (by positivity : (0 : ℝ) ≤ d.W.CW * d.epsS * sigAt d.pd (d.j - 1)),
      mul_le_mul_of_nonneg_right hCvε
        (by positivity : (0 : ℝ) ≤ d.W.CW * d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)))]
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- In standing the sum of `σ_k^2` over the older layers is at most `εs σ_{j-1}^2 s_j`. -/
theorem sum_sigma_sq_old_le (d : LeafData) (hst : GenStanding d) :
    (∑ kk : Fin (d.j + 1), if kk < BoxesGeneric.prevIdx d.j then sigAt d.pd kk.val ^ 2 else 0) ≤
      d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) := by
  have hold := oldMassB_le d hst
  have ha : d.cB.carried.aOldTolA = 2 * d.eps := by rw [cB_eq d hst]; rfl
  have hε := hst.hε
  refine le_trans ?_ hold
  unfold RecoverBPampBoxes.oldMassB
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  have : (k < BoxesGeneric.prevIdx d.j) ↔ (k.val + 2 ≤ d.j) := by
    rw [Fin.lt_def]; simp [BoxesGeneric.prevIdx]; omega
  by_cases hk : k.val + 2 ≤ d.j
  · rw [ite_eq_left (this.2 hk), ite_eq_left hk, ha]
    nlinarith [sq_nonneg (sigAt d.pd k.val)]
  · rw [ite_eq_right (fun h ↦ hk (this.1 h)), ite_eq_right hk]

/-- In standing `0 ≤ phiPrevR s_j ≤ s_j / 4`. -/
private theorem PhiP_window (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.cB.phiPrevR * tiltScaleAt d.pd d.j ∧ d.cB.phiPrevR * tiltScaleAt d.pd d.j ≤
      1 / 4 * tiltScaleAt d.pd d.j := by
  obtain ⟨hs0, -, -⟩ := scale_window d hst
  obtain ⟨h1, h2, h3, h4⟩ := drift_small d hst
  have h : d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS := by rw [cB_eq d hst]; rfl
  rw [h]
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) hs0.le⟩

/-- In standing `cos x ≥ 19/20` for `0 ≤ x ≤ (5/4) s_j`. -/
private theorem cos_ge_of_small (d : LeafData) (hst : GenStanding d) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 5 / 4 * tiltScaleAt d.pd d.j) : 19 / 20 ≤ Real.cos x := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  nlinarith

/-- The arithmetic of the feedback difference: the two terms of the cap are at most
`ε σ s^2 (7 cw cv ε + 9 cw kF ε + (21/5) kBP kF ε)`. -/
private theorem fb_arith {cw cv kBP kF ε σ sc : ℝ} (hcw : 0 ≤ cw) (hcv : 0 ≤ cv)
    (hkBP : 0 ≤ kBP) (hkF : 0 ≤ kF)
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) :
    cw * ε * (23 / 5 * cv * (ε * (sc * σ)) + 21 / 10 * (3 * (kF * ε) * sc) * σ) *
      (11 / 10 * (5 / 4 * sc)) +
        20 / 19 * (kBP * ε * σ * (3 * (kF * ε) * sc) * (5 / 4 * sc)) ≤
      ε * σ * sc ^ 2 * (7 * cw * cv * ε + 9 * cw * (kF * ε) + 21 / 5 * kBP * (kF * ε)) := by
  have h1 : 0 ≤ cw * cv * ε * (ε * σ * sc ^ 2) := by positivity
  have h2 : 0 ≤ cw * (kF * ε) * (ε * σ * sc ^ 2) := by positivity
  have h3 : 0 ≤ kBP * (kF * ε) * (ε * σ * sc ^ 2) := by positivity
  nlinarith

/-- In standing the cap on the feedback difference at the previous vorticity and tilt windows is at
most `εs σ_{j-1} s_j^2 (7 CW Cvth εs + 9 CW kF εs + (21/5) kBlendPrev kF εs)`. -/
private theorem feedbackDiffCapWith_le (d : LeafData) (hst : GenStanding d) :
    BlendReadings.feedbackDiffCapWith d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1))
        (d.cB.phiPrevR * tiltScaleAt d.pd d.j) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j ^ 2 *
        (7 * d.W.CW * d.W.Cvth * d.epsS + 9 * d.W.CW * (d.L.kF * d.epsS) +
          21 / 5 * d.L.kBlendPrev * (d.L.kF * d.epsS)) := by
  have hpre := GrowthPlanting.PreStanding.of hst
  have hj := hst.one_le
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨hV0, hVlo, hVhi⟩ := vthTopCap_window d hst
  obtain ⟨hΦ0, hΦ⟩ := PhiP_window d hst
  obtain ⟨hom0, _⟩ := RateSharpSched.omOldAbsB_le d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hCv := hst.hW.Cvth_gt
  have hσ := sigAt_prev_pos d hst
  have hkBP := hst.hL.kBlendPrev_pos
  have hkF := hst.hL.kF_pos
  have hCvε := Cvth_epsS_small d hst
  set V := BlendCaps.vthTopCap d.cG d.cB d.pd d.j
  set sc := tiltScaleAt d.pd d.j
  set σ := sigAt d.pd (d.j - 1)
  set Φ := d.cB.phiPrevR * sc with hΦdef
  have hφhi := (phiTopHiBlend_le d hst).1
  have hφlo : 0 ≤ BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j :=
    le_trans (phiTopLoBlend_ge d hst).2.le (phiTopLoBlend_le_hi d hst)
  have hc1 : 19 / 20 ≤ Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) :=
    cos_ge_of_small d hst hφlo hφhi
  have hc2 : 19 / 20 ≤ Real.cos Φ := cos_ge_of_small d hst hΦ0 (by linarith)
  have hc1p : 0 < Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) := by linarith
  have hc2p : 0 < Real.cos Φ := by linarith
  have hθ : ∀ k : Fin (d.j + 1), k < BoxesGeneric.prevIdx d.j →
      0 ≤ BlendRates.oldTiltSumB d.cB d.pd d.j k ∧
      BlendRates.oldTiltSumB d.cB d.pd d.j k ≤ 1 / 400 := by
    intro k hk
    have hk' : k.val + 2 ≤ d.j := by rw [Fin.lt_def] at hk; simp [BoxesGeneric.prevIdx] at hk; omega
    have hv : 0 ≤ d.cB.carried.vthOldHiA := by rw [vthOldHiA_val d hst]; linarith
    have hle := GrowthFactsBRatesOfLetters.oldTiltSumB_le hpre hv k hk'
    rw [vthOldHiA_val d hst] at hle
    obtain ⟨-, hsk⟩ := GrowthPlanting.sTilt_pos_le_of_pre hpre (m := k.val + 2)
        (by omega) (by omega)
    have h0 : 0 ≤ BlendRates.oldTiltSumB d.cB d.pd d.j k := by
      unfold BlendRates.oldTiltSumB
      refine Finset.sum_nonneg (fun l _ ↦ ?_)
      split_ifs with hl
      · exact mul_nonneg hv (tiltScaleAt_pos_all d hst l.val (by have := l.isLt; omega)).le
      · exact le_rfl
    refine ⟨h0, hle.trans ?_⟩
    calc 2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2))
        ≤ 2 * d.W.Cvth * ((1 + d.epsS) * d.epsS) := by
          refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsk (by linarith)) (by linarith)
      _ = 2 * (1 + d.epsS) * (d.W.Cvth * d.epsS) := by ring
      _ ≤ 1 / 400 := by nlinarith
  have hbr : ∀ k : Fin (d.j + 1), k < BoxesGeneric.prevIdx d.j →
      V / Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) +
        BlendRates.oldTiltSumB d.cB d.pd d.j k * V /
          (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) * Real.cos Φ) ≤
            11 / 10 * V := by
    intro k hk
    obtain ⟨_, hθ1⟩ := hθ k hk
    have hA : V / Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) ≤ 20 / 19 * V := by
      rw [div_le_iff₀ hc1p]; nlinarith
    have hB : BlendRates.oldTiltSumB d.cB d.pd d.j k * V /
        (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) * Real.cos Φ) ≤ 1 / 300 * V := by
      rw [div_le_iff₀ (mul_pos hc1p hc2p)]
      have : (19 / 20) * (19 / 20) ≤
          Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) * Real.cos Φ :=
        mul_le_mul hc1 hc2 (by norm_num) hc1p.le
      nlinarith
    linarith
  have hsum : (∑ k : Fin (d.j + 1), if k < BoxesGeneric.prevIdx d.j then
      omOldAbsB d.cB * sigAt d.pd k * (Φ + BlendRates.oldTiltSumB d.cB d.pd d.j k) *
        (V / Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) +
          BlendRates.oldTiltSumB d.cB d.pd d.j k * V /
            (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) * Real.cos Φ)) else 0) ≤
      rhoOldRateSharpB d.cB d.pd d.j Φ * (11 / 10 * V) := by
    unfold rhoOldRateSharpB
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k _ ↦ ?_)
    by_cases hk : k < BoxesGeneric.prevIdx d.j
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hσk : 0 ≤ sigAt d.pd k := by
        rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
            exact (hst.hH.sigma_pos (k.val + 1) (by omega)).le
      obtain ⟨hθ0, -⟩ := hθ k hk
      have hpre0 : 0 ≤ omOldAbsB d.cB * sigAt d.pd k *
          (Φ + BlendRates.oldTiltSumB d.cB d.pd d.j k) := by positivity
      calc omOldAbsB d.cB * sigAt d.pd k * (Φ + BlendRates.oldTiltSumB d.cB d.pd d.j k) *
            (V / Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) +
              BlendRates.oldTiltSumB d.cB d.pd d.j k * V /
                (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) * Real.cos Φ))
          ≤ omOldAbsB d.cB * sigAt d.pd k * (Φ + BlendRates.oldTiltSumB d.cB d.pd d.j k) *
            (11 / 10 * V) :=
            mul_le_mul_of_nonneg_left (hbr k hk) hpre0
        _ = omOldAbsB d.cB * sigAt d.pd k.val * (oldTiltSumB d.cB d.pd d.j k + Φ) *
            (11 / 10 * V) := by
            linarith
    · rw [ite_eq_right hk, ite_eq_right hk]; simp
  have hρ := rhoOldRateSharpB_le d hst hΦ0
  have hWp := Wp_eq d hst
  have hpar : d.cB.omPrevR * σ * Φ * V / Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) ≤
      20 / 19 * (d.L.kBlendPrev * d.epsS * σ * Φ * V) := by
    rw [hWp, div_le_iff₀ hc1p]
    have : 0 ≤ d.L.kBlendPrev * d.epsS * σ * Φ * V := by positivity
    nlinarith
  unfold BlendReadings.feedbackDiffCapWith
  have hΦ' : Φ ≤ 3 * (d.L.kF * d.epsS) * sc := by
    have h : d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS := by rw [cB_eq d hst]; rfl
    have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    rw [hΦdef, h]
    have : 0 ≤ d.L.kF * d.epsS * sc := by positivity
    nlinarith
  have hρ' : rhoOldRateSharpB d.cB d.pd d.j Φ * (11 / 10 * V) ≤
      d.W.CW * d.epsS * (23 / 5 * d.W.Cvth * (d.epsS * (sc * σ)) +
        21 / 10 * (3 * (d.L.kF * d.epsS) * sc) * σ) *
        (11 / 10 * (5 / 4 * sc)) := by
    refine mul_le_mul (hρ.trans ?_) (mul_le_mul_of_nonneg_left hVhi (by norm_num)) (by positivity)
        (by positivity)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦ' (by norm_num)) hσ.le
  have hpar' : 20 / 19 * (d.L.kBlendPrev * d.epsS * σ * Φ * V) ≤
      20 / 19 * (d.L.kBlendPrev * d.epsS * σ * (3 * (d.L.kF * d.epsS) * sc) * (5 / 4 * sc)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΦ' (by positivity)) hVhi hV0 (by positivity)
  have hfin := fb_arith (cw := d.W.CW) (cv := d.W.Cvth) (kBP := d.L.kBlendPrev) (kF := d.L.kF)
    (ε := d.epsS) (σ := σ) (sc := sc) hCW.le (by linarith) hkBP.le hkF.le hεs.le hσ.le
  exact (add_le_add (hsum.trans hρ') (hpar.trans hpar')).trans hfin

/-- In standing `feedbackDiffCap / sin(phiTopLo)` is at most
`εs σ_{j-1} s_j (10 CW Cvth εs + 13 CW kF εs + 6 kBlendPrev kF εs)`. -/
private theorem feedbackDiffCap_div_le (d : LeafData) (hst : GenStanding d) :
    BlendReadings.feedbackDiffCap d.cG d.cB d.pd d.j /
      Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j *
        (10 * d.W.CW * d.W.Cvth * d.epsS + 13 * d.W.CW * (d.L.kF * d.epsS) +
          6 * d.L.kBlendPrev * (d.L.kF * d.epsS)) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  obtain ⟨-, -, hsinφ⟩ := sin_angles_window d hst
  have hsinφ0 := sin_phiTopLoBlend_pos d hst
  have hεs := hst.hεs
  have hCW := CW_pos d hst
  have hCv := hst.hW.Cvth_gt
  have hσ := sigAt_prev_pos d hst
  have hkBP := hst.hL.kBlendPrev_pos
  have hkF := hst.hL.kF_pos
  have hfb := feedbackDiffCapWith_le d hst
  have heq : BlendReadings.feedbackDiffCap d.cG d.cB d.pd d.j =
      BlendReadings.feedbackDiffCapWith d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1))
        (d.cB.phiPrevR * tiltScaleAt d.pd d.j) := rfl
  have hsins : 19 / 20 * tiltScaleAt d.pd d.j ≤ Real.sin (tiltScaleAt d.pd d.j) := by
    have h := Real.sin_gt_sub_cube hs0
    nlinarith
  have hden : 57 / 80 * tiltScaleAt d.pd d.j ≤
      Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by
    linarith
  rw [heq, div_le_iff₀ hsinφ0]
  refine hfb.trans ?_
  have hx : 0 ≤ d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j *
      (10 * d.W.CW * d.W.Cvth * d.epsS + 13 * d.W.CW * (d.L.kF * d.epsS) +
        6 * d.L.kBlendPrev * (d.L.kF * d.epsS)) := by
    positivity
  calc d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j ^ 2 *
        (7 * d.W.CW * d.W.Cvth * d.epsS + 9 * d.W.CW * (d.L.kF * d.epsS) +
          21 / 5 * d.L.kBlendPrev * (d.L.kF * d.epsS))
      ≤ d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j *
        (10 * d.W.CW * d.W.Cvth * d.epsS + 13 * d.W.CW * (d.L.kF * d.epsS) +
          6 * d.L.kBlendPrev * (d.L.kF * d.epsS)) *
        (57 / 80 * tiltScaleAt d.pd d.j) := by
          have h0 : 0 ≤ d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j ^ 2 := by positivity
          nlinarith [mul_nonneg h0 (by positivity : (0 : ℝ) ≤ d.W.CW * d.W.Cvth * d.epsS),
            mul_nonneg h0 (by positivity : (0 : ℝ) ≤ d.W.CW * (d.L.kF * d.epsS)),
            mul_nonneg h0 (by positivity : (0 : ℝ) ≤ d.L.kBlendPrev * (d.L.kF * d.epsS))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hx

/-- The rate letter in standing: if `raBlendSharp ≤ εs σ_{j-1} s_j Ra` and
`18 (Ra + 10 CW Cvth εs + 13 CW kF εs + 6 kBlendPrev kF εs) ≤ kLogCoef`, then
`raBlendSharp + feedbackDiffCap / sin(phiTopLo) ≤ 2 kLogCoef εs · acoefLoBlend · usLoBlend`. -/
theorem budget_of_raBound (d : LeafData) (hst : GenStanding d) {Ra : ℝ}
    (hra : raBlendSharp d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j * Ra)
    (hdom : 18 * (Ra + (10 * d.W.CW * d.W.Cvth * d.epsS + 13 * d.W.CW * (d.L.kF * d.epsS) +
      6 * d.L.kBlendPrev * (d.L.kF * d.epsS))) ≤ d.L.kLogCoef) :
    raBlendSharp d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) +
        BlendReadings.feedbackDiffCap d.cG d.cB d.pd d.j /
          Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ≤
      2 * (d.L.kLogCoef * d.epsS) * (RecoverBPampBoxes.acoefLoBlend d.cG d.cB d.pd d.j *
        BlendReadings.usLoBlend d.cG d.cB d.pd d.j
          (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j)) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hεs := hst.hεs
  have hσ := sigAt_prev_pos d hst
  have hfloor := track_floor d hst (oldMassB_le d hst)
  have hfb := feedbackDiffCap_div_le d hst
  have hΓ := Gam_eq_sigma_mul_sin d hst
  have hsin := BlendGammaOfStanding.sin_scale_ge' d hst
  set F := 10 * d.W.CW * d.W.Cvth * d.epsS + 13 * d.W.CW * (d.L.kF * d.epsS) +
      6 * d.L.kBlendPrev * (d.L.kF * d.epsS) with hF
  have h1 : raBlendSharp d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) +
      BlendReadings.feedbackDiffCap d.cG d.cB d.pd d.j /
        Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j * (Ra + F) := by linarith
  have hRaF : 0 ≤ Ra + F ∨ Ra + F < 0 := le_or_gt 0 (Ra + F)
  have h2 : d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j * (Ra + F) ≤
      d.L.kLogCoef * d.epsS * (setupAt d.pd d.j).inp.Gam / 17 := by
    rw [hΓ]
    rcases hRaF with hp | hn
    · have hx : 0 ≤ d.epsS * sigAt d.pd (d.j - 1) := by positivity
      have step : tiltScaleAt d.pd d.j * (Ra + F) ≤
          d.L.kLogCoef * Real.sin (tiltScaleAt d.pd d.j) / 17 := by
        have : (Ra + F) ≤ d.L.kLogCoef / 18 := by linarith
        nlinarith
      calc d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j * (Ra + F)
          = d.epsS * sigAt d.pd (d.j - 1) * (tiltScaleAt d.pd d.j * (Ra + F)) := by ring
        _ ≤ d.epsS * sigAt d.pd (d.j - 1) * (d.L.kLogCoef * Real.sin (tiltScaleAt d.pd d.j) / 17) :=
            mul_le_mul_of_nonneg_left step hx
        _ = d.L.kLogCoef * d.epsS *
            (sigAt d.pd (d.j - 1) * Real.sin (tiltScaleAt d.pd d.j)) / 17 := by ring
    · have hneg : d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j * (Ra + F) ≤ 0 := by
        have : 0 ≤ d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j := by positivity
        nlinarith
      have hpos : 0 ≤ d.L.kLogCoef * d.epsS *
          (sigAt d.pd (d.j - 1) * Real.sin (tiltScaleAt d.pd d.j)) / 17 := by
        have := hst.hL.kLogCoef_pos
        have : 0 ≤ Real.sin (tiltScaleAt d.pd d.j) := by linarith
        positivity
      linarith
  exact h1.trans (h2.trans hfloor)

end AffineCore.Skeleton.StageAux.TrackLettersRate

end
