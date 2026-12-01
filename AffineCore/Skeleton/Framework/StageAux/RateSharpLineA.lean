/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows

import AffineCore.Skeleton.Framework.StageAux.RateSharpSched
import AffineCore.Skeleton.Framework.StageAux.BlendAcoefRate
import AffineCore.Skeleton.Framework.StageAux.RateSharpGloB
import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.StageAux.RateSharpOldSum
public import AffineCore.Skeleton.Framework.StageAux.BlendParentSharpSizes
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRatesOfLetters

/-!
# Line A of the sharp blend rate

In standing at a stage `j ≥ 2`, bounds the sharp blend rate `raBlendSharp` of the layer below the
newest by `kLogCoef · frakSAt j` (`line_a_of_standing`), where `frakSAt j = sTilt j sigma (j - 1)`.
`line_a_param` proves `raBlendSharp ≤ (431 CW Cvth + 37 w) frakSAt` for any vorticity parameter `Wp`
with `Wp tiltScale ≤ w frakSAt`. The `la_*` lemmas are its arithmetic steps, and the first lemmas
read the schedule: older scales are small against `sigma (j - 1) tiltScale`, the base amplitude is
below `sigma (j - 2)^2 / 100`, and the sums over the older layers are bounded by the last of them.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RateSharpSched

open Protocol BoxesGeneric Leaves BlendRates BlendAcoefRate

/-- In standing at `j ≥ 2`, `sigma (j - 2) logGain (j + 1) = sigma (j - 1) tiltScale j`. -/
private theorem sig_pp_mul_L_eq (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    sigAt d.pd (d.j - 2) * logGain d.P d.N1 d.k (d.j + 1) =
      sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j := by
  have h := RecoverGTop.sigJsq_sAng_eq d hst
  have hσ : 0 < RecoverGTop.sigJ d := by
    unfold RecoverGTop.sigJ; exact hst.hH.sigma_pos d.j (by omega)
  have e1 : sigAt d.pd (d.j - 1) = RecoverGTop.sigJ d := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
        show d.j - 1 + 1 = d.j by omega]; rfl
  have e2 : sigAt d.pd (d.j - 2) = (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1) := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
        show d.j - 2 + 1 = d.j - 1 by omega]; rfl
  have e3 : tiltScaleAt d.pd d.j = RecoverGTop.sAngG d := by
    rw [tiltScaleAt_eq_tiltAlong]; rfl
  have e4 : logGain d.P d.N1 d.k (d.j + 1) = RecoverGTop.LTopG d := rfl
  rw [e1, e2, e3, e4]
  have : RecoverGTop.sigJ d * (RecoverGTop.sigJ d * RecoverGTop.sAngG d) =
      RecoverGTop.sigJ d * (RecoverGTop.LTopG d *
        (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) := by linarith
  have := mul_left_cancel₀ hσ.ne' this
  linarith

/-- In standing at `j ≥ 2`, `sigma (j - 2) ≤ εs sigma (j - 1) tiltScale j`. -/
private theorem sig_pp_le_eps_sig_s (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    sigAt d.pd (d.j - 2) ≤ d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by
  have h := sig_pp_mul_L_eq d hst hj2
  have hL1 := (GrowthPlanting.sTilt_le_epsS (GrowthPlanting.PreStanding.of hst)).2
  have hσpp : 0 ≤ sigAt d.pd (d.j - 2) := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
        exact (hst.hH.sigma_pos (d.j - 2 + 1) (by omega)).le
  calc sigAt d.pd (d.j - 2) = sigAt d.pd (d.j - 2) * 1 := (mul_one _).symm
    _ ≤ sigAt d.pd (d.j - 2) * (d.epsS * logGain d.P d.N1 d.k (d.j + 1)) :=
        mul_le_mul_of_nonneg_left hL1 hσpp
    _ = d.epsS * (sigAt d.pd (d.j - 2) * logGain d.P d.N1 d.k (d.j + 1)) := by ring
    _ = d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by rw [h]

/-- A sum over the layers below the one under the newest is a sum over `range (j - 1)`. -/
private theorem sum_lt_prev_eq_range (j : ℕ) (f : ℕ → ℝ) :
    (∑ q : Fin (j + 1), if q < prevIdx j then f q.val else 0) =
      ∑ p ∈ Finset.range (j - 1), f p := by
  rw [Finset.sum_fin_eq_sum_range]
  rw [← Finset.sum_subset (Finset.range_mono (show j - 1 ≤ j + 1 by omega))]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    rw [dite_eq_left (by omega), ite_eq_left (Fin.lt_def.2 (by simp [prevIdx]; omega))]
  · intro p hp hpn
    have hp1 := Finset.mem_range.1 hp
    have hp2 : ¬ p < j - 1 := fun h ↦ hpn (Finset.mem_range.2 h)
    rw [dite_eq_left hp1, ite_eq_right (fun h ↦
        hp2 (by have := Fin.lt_def.1 h; simpa [prevIdx] using this))]

/-- A layer is below the one under the newest exactly when its index is below `j - 1`. -/
private theorem lt_prev_iff {j : ℕ} (q : Fin (j + 1)) : q < prevIdx j ↔ q.val < j - 1 := by rfl

/-- In standing at `j ≥ 2`, the base amplitude is at most `εs sigma (j - 2)^2 tiltScale (j - 1)`. -/
private theorem A0_le_sig_pp (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    |(setupAt d.pd d.j).P.A0| ≤
      d.epsS * (sigAt d.pd (d.j - 2) ^ 2 * tiltScaleAt d.pd (d.j - 1)) := by
  have hA0 : (setupAt d.pd d.j).P.A0 = d.P.A0 := ReadoutDict.stageOut_P_A0_eq d.W d.P d.N1 d.k d.j
  rw [hA0, abs_of_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_A0)]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hS14, -⟩ :=
    hst.hschedF (d.j + 1) (RecoverGTop.clockLaw_of d hst hst.hCdef)
  have h := hS14.2.2.2.1 d.j hj2 (Nat.le_succ _)
  rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, tiltScaleAt_eq_tiltAlong,
      show d.j - 2 + 1 = d.j - 1 by omega,
    show d.j - 1 + 1 = d.j by omega]
  exact h

/-- In standing at `j ≥ 2`, the squared older scales sum to at most `16/15 sigma (j - 2)^2`. -/
private theorem sum_sig_sq_le (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val ^ 2 else 0) ≤
      16 / 15 * sigAt d.pd (d.j - 2) ^ 2 := by
  rw [sum_lt_prev_eq_range d.j (fun p ↦ sigAt d.pd p ^ 2)]
  have h := RecoverGTop.oldSqSum_le d hst
  have e : ∀ p : ℕ, sigAt d.pd p = (Protocol.readout d.W d.P d.N1 d.k).sigma (p + 1) :=
    fun p ↦ Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq d p
  simp only [e]
  rw [show d.j - 2 + 1 = d.j - 1 by omega]
  exact h

/-- In standing, the scales of the layers below `j` are nonnegative. -/
private theorem sigAt_nonneg (d : LeafData) (hst : GenStanding d) (i : ℕ) (hi : i < d.j) :
    0 ≤ sigAt d.pd i := by
  rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
      exact (hst.hH.sigma_pos (i + 1) (by omega)).le

/-- In standing, the rate `Gam` of every older layer is at most `sigma (j - 2)`. -/
private theorem abs_Gam_old_le (d : LeafData) (hst : GenStanding d) (kk : Fin (d.j + 1))
    (hkk : kk < prevIdx d.j) :
    |(setupAt d.pd d.j).P.Gam kk| ≤ sigAt d.pd (d.j - 2) := by
  rw [lt_prev_iff] at hkk
  have hj := hst.one_le
  have eP : (setupAt d.pd d.j).P = (Readout.stageOut d.pd d.j).P :=
    ((Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2).symm
  have hG : (setupAt d.pd d.j).P.Gam kk = d.S.Gam d.P d.N1 d.k (kk.val + 1) := by
    rw [eP, show kk = ⟨kk.val, kk.isLt⟩ from rfl,
      ReadoutDict.stageOut_P_Gam_eq d.pd d.j kk.val kk.isLt]
    exact (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k kk.val).symm
  rw [hG]
  have hform : d.S.Gam d.P d.N1 d.k (kk.val + 1) =
      d.S.sigma kk.val * Real.sin (d.S.sTilt d.P d.N1 d.k (kk.val + 1)) := by rfl
  rw [hform, abs_mul]
  have hσ0 : 0 ≤ d.S.sigma kk.val := (hst.hH.sigma_pos kk.val (by omega)).le
  rw [abs_of_nonneg hσ0, Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq,
      show d.j - 2 + 1 = d.j - 1 by omega]
  calc d.S.sigma kk.val * |Real.sin (d.S.sTilt d.P d.N1 d.k (kk.val + 1))|
      ≤ d.S.sigma kk.val * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hσ0
    _ = d.S.sigma kk.val := mul_one _
    _ ≤ d.S.sigma (d.j - 1) := RecoverGTop.sigmaClock_mono d hst (by omega) (by omega)

/-- The sharp old rotation rate written out: the older vorticity bound times the older tilt sums and
the parameter `V` times the older scales. -/
private theorem rhoOldRateSharpB_eq (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (V : ℝ) :
    rhoOldRateSharpB c pd j V =
      omOldAbsB c *
        ((∑ q : Fin (j + 1), if q < prevIdx j then sigAt pd q.val * oldTiltSumB c pd j q else 0) +
        V * ∑ q : Fin (j + 1), if q < prevIdx j then sigAt pd q.val else 0) := by
  unfold rhoOldRateSharpB
  rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> ring

/-- The sharp strain difference bound written out in terms of the top tilt cap, the older tilt sums
and the older scales. -/
private theorem SigDiffSharpB_eq (cG : BoxesGrowth.GrowthBoxConsts) (c : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) (Wp : ℝ) :
    SigDiffSharpB cG c pd j Wp = Wp * BlendCaps.vthTopCap cG c pd j ^ 2 +
      omOldAbsB c * BlendCaps.vthTopCap cG c pd j *
        (2 * (∑ q : Fin (j + 1),
            if q < prevIdx j then sigAt pd q.val * oldTiltSumB c pd j q else 0) +
          BlendCaps.vthTopCap cG c pd j *
            ∑ q : Fin (j + 1), if q < prevIdx j then sigAt pd q.val else 0) := by
  unfold SigDiffSharpB
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> ring

/-- The ceiling on the older gradient: `|A0|` plus `1 + aOldTolA` times the squared older scales. -/
private theorem gOldCeilB_eq (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    gOldCeilB c pd j = |(setupAt pd j).P.A0| +
      (1 + c.carried.aOldTolA) *
        ∑ q : Fin (j + 1), if q < prevIdx j then sigAt pd q.val ^ 2 else 0 := by
  unfold gOldCeilB
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> ring

/-- Arithmetic step: `ω (ST + V SS) ≤ 11 CW Cv X` under the bounds on its factors. -/
private theorem la_rv_le {ω ST SS V σpp s εs X CW Cv : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 2 * CW)
    (hCv : 1 ≤ Cv) (hST0 : 0 ≤ ST) (hST : ST ≤ 5 * Cv * X) (hSS0 : 0 ≤ SS)
    (hSS : SS ≤ 4 / 3 * σpp) (hV0 : 0 ≤ V) (hV : V ≤ 5 / 4 * s)
    (hpps : σpp * s ≤ εs * X) (hεs : εs ≤ 1 / 16) (hX : 0 ≤ X) :
    ω * (ST + V * SS) ≤ 11 * CW * Cv * X := by
  have hCW : 0 ≤ CW := by linarith
  have h1 : ω * ST ≤ 2 * CW * (5 * Cv * X) := mul_le_mul hω hST hST0 (by linarith)
  have h2 : V * SS ≤ 5 / 4 * s * (4 / 3 * σpp) := mul_le_mul hV hSS hSS0 (by linarith)
  have h5 : εs * X ≤ 1 / 16 * X := mul_le_mul_of_nonneg_right hεs hX
  have hCX : 0 ≤ CW * X := mul_nonneg hCW hX
  nlinarith [mul_le_mul_of_nonneg_left hCv hCX]

/-- Arithmetic step: `A0 + (1 + aO) SQ ≤ 17/10 σpp^2`. -/
private theorem la_gold_le {A0 aO SQ σpp : ℝ} (hA0 : A0 ≤ σpp ^ 2 / 100)
    (haO : 1 + aO ≤ 3 / 2) (hSQ0 : 0 ≤ SQ) (hSQ : SQ ≤ 16 / 15 * σpp ^ 2) :
    A0 + (1 + aO) * SQ ≤ 17 / 10 * σpp ^ 2 := by nlinarith

/-- Arithmetic step: the older gradient fraction `gO W / ((1 - aP) σ^2)` is at most
`17/5 εs^2 s (w X)`. -/
private theorem la_parent_frac {aP σ gO W w s εs σpp X : ℝ} (haP : aP ≤ 1 / 2) (hσ : 0 < σ)
    (hs : 0 < s) (hsε : s ≤ εs) (hX : 0 ≤ X) (hgO : gO ≤ 17 / 10 * σpp ^ 2) (hσpp0 : 0 ≤ σpp)
    (hppσ : σpp ≤ εs * (σ * s)) (hW0 : 0 ≤ W) (hWs : W * s ≤ w * X) (hw : 0 ≤ w) :
    gO * W / ((1 - aP) * σ ^ 2) ≤ 17 / 5 * εs ^ 2 * s * (w * X) := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hden : 0 < (1 - aP) * σ ^ 2 := mul_pos (by linarith) hσ2
  rw [div_le_iff₀ hden]
  have hpp2 : σpp ^ 2 ≤ εs ^ 2 * (σ * s) ^ 2 := by
    have hε0 : 0 ≤ εs := by linarith
    have := mul_le_mul hppσ hppσ hσpp0 (mul_nonneg hε0 (mul_nonneg hσ.le hs.le))
    nlinarith
  have h1 : gO * W ≤ 17 / 10 * (εs ^ 2 * (σ * s) ^ 2) * W :=
    mul_le_mul_of_nonneg_right (hgO.trans (by nlinarith)) hW0
  have h3 : εs ^ 2 * σ ^ 2 * s * (W * s) ≤ εs ^ 2 * σ ^ 2 * s * (w * X) :=
    mul_le_mul_of_nonneg_left hWs (by positivity)
  have h1aP : 1 / 2 ≤ 1 - aP := by linarith
  have hE : 0 ≤ εs ^ 2 * σ ^ 2 * s * (w * X) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h1aP hE
  calc gO * W ≤ 17 / 10 * (εs ^ 2 * (σ * s) ^ 2) * W := h1
    _ = 17 / 10 * (εs ^ 2 * σ ^ 2 * s * (W * s)) := by ring
    _ ≤ 17 / 10 * (εs ^ 2 * σ ^ 2 * s * (w * X)) := by linarith [h3]
    _ ≤ 17 / 5 * εs ^ 2 * s * (w * X) * ((1 - aP) * σ ^ 2) := by nlinarith [h4]

/-- Arithmetic step: the numeric inequality that closes the parent-layer bound. -/
private theorem la_parent_key {CW Cv εs s w : ℝ} (hCW : 0 ≤ CW) (hCv : 1 ≤ Cv) (hs : 0 < s)
    (hsε : s ≤ εs) (hεs : εs ≤ 1 / 16) (hw : 0 ≤ w) :
    3 / 2 * ((10 * CW * Cv + 17 / 5 * εs ^ 2 * s * w) * (5 / 4) +
        (25 / 16 * w + 2 * CW * (5 / 4) * (10 * Cv + 5 / 3 * εs))) ≤ 58 * CW * Cv + 3 * w := by
  have hεs2 : εs ^ 2 * s ≤ 1 / 4096 := by nlinarith
  have hε2w : εs ^ 2 * s * w ≤ 1 / 4096 * w := mul_le_mul_of_nonneg_right hεs2 hw
  have hCε : CW * εs ≤ CW * (1 / 16) := mul_le_mul_of_nonneg_left hεs hCW
  have hCC : CW ≤ CW * Cv := by nlinarith
  nlinarith [hε2w, hCε, hCC]

/-- Arithmetic step: the parent-layer part of the sharp rate is at most
`(58 CW Cv + 3 w) X σ^2 s`. -/
private theorem la_parent_le {aP σ R0 gO W w V s εs ω ST SS σpp X CW Cv : ℝ}
    (haP : aP ≤ 1 / 2) (hσ : 0 < σ) (hs : 0 < s) (hsε : s ≤ εs) (hεs : εs ≤ 1 / 16)
    (hX : 0 ≤ X) (hCv : 1 ≤ Cv)
    (hR00 : 0 ≤ R0) (hR0 : R0 ≤ 10 * CW * Cv * X) (hgO0 : 0 ≤ gO) (hgO : gO ≤ 17 / 10 * σpp ^ 2)
    (hppσ : σpp ≤ εs * (σ * s)) (hpps : σpp * s ≤ εs * X)
    (hW0 : 0 ≤ W) (hWs : W * s ≤ w * X) (hw : 0 ≤ w)
    (hV0 : s ≤ V) (hV : V ≤ 5 / 4 * s) (hω0 : 0 ≤ ω) (hω : ω ≤ 2 * CW)
    (hST0 : 0 ≤ ST) (hST : ST ≤ 5 * Cv * X) (hSS0 : 0 ≤ SS) (hSS : SS ≤ 4 / 3 * σpp) :
    (1 + aP) * σ ^ 2 * ((R0 + gO * W / ((1 - aP) * σ ^ 2)) * V +
        (W * V ^ 2 + ω * V * (2 * ST + V * SS))) ≤ (58 * CW * Cv + 3 * w) * X * (σ ^ 2 * s) := by
  have hσpp0 : 0 ≤ σpp := by linarith
  have hCW : 0 ≤ CW := by linarith
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hV00 : 0 ≤ V := hs.le.trans hV0
  have hden : 0 < (1 - aP) * σ ^ 2 := mul_pos (by linarith) hσ2
  have hfrac := la_parent_frac haP hσ hs hsε hX hgO hσpp0 hppσ hW0 hWs hw
  have hpos1 : 0 ≤ 10 * CW * Cv * X + 17 / 5 * εs ^ 2 * s * (w * X) := by positivity
  have hαV : (R0 + gO * W / ((1 - aP) * σ ^ 2)) * V ≤
      (10 * CW * Cv * X + 17 / 5 * εs ^ 2 * s * (w * X)) * (5 / 4 * s) :=
    mul_le_mul (add_le_add hR0 hfrac) hV hV00 hpos1
  have hWV : W * V ^ 2 ≤ 25 / 16 * s * (w * X) := by
    have : V ^ 2 ≤ (5 / 4 * s) ^ 2 := pow_le_pow_left₀ hV00 hV 2
    nlinarith [mul_le_mul_of_nonneg_left this hW0]
  have hrest : ω * V * (2 * ST + V * SS) ≤
      2 * CW * (5 / 4 * s) * (10 * Cv * X + 5 / 3 * (εs * X)) := by
    have hin : 2 * ST + V * SS ≤ 10 * Cv * X + 5 / 3 * (εs * X) := by
      have : V * SS ≤ 5 / 4 * s * (4 / 3 * σpp) := mul_le_mul hV hSS hSS0 (by positivity)
      nlinarith
    exact mul_le_mul (mul_le_mul hω hV hV00 (by linarith)) hin (by positivity) (by positivity)
  have hsum := add_le_add hαV (add_le_add hWV hrest)
  have h1aP : (1 + aP) * σ ^ 2 ≤ 3 / 2 * σ ^ 2 := by nlinarith
  have hinner0 :
      0 ≤ (R0 + gO * W / ((1 - aP) * σ ^ 2)) * V + (W * V ^ 2 + ω * V * (2 * ST + V * SS)) := by
    positivity
  have hkey := la_parent_key hCW hCv hs hsε hεs hw
  calc (1 + aP) * σ ^ 2 * ((R0 + gO * W / ((1 - aP) * σ ^ 2)) * V +
        (W * V ^ 2 + ω * V * (2 * ST + V * SS)))
      ≤ (3 / 2 * σ ^ 2) * ((10 * CW * Cv * X + 17 / 5 * εs ^ 2 * s * (w * X)) * (5 / 4 * s) +
          (25 / 16 * s * (w * X) + 2 * CW * (5 / 4 * s) * (10 * Cv * X + 5 / 3 * (εs * X)))) :=
        mul_le_mul h1aP hsum hinner0 (by positivity)
    _ = (σ ^ 2 * s * X) * (3 / 2 * ((10 * CW * Cv + 17 / 5 * εs ^ 2 * s * w) * (5 / 4) +
          (25 / 16 * w + 2 * CW * (5 / 4) * (10 * Cv + 5 / 3 * εs)))) := by ring
    _ ≤ (σ ^ 2 * s * X) * (58 * CW * Cv + 3 * w) := mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (58 * CW * Cv + 3 * w) * X * (σ ^ 2 * s) := by ring

/-- Arithmetic step: `σpp^2 ≤ εs^2 σ^2 s^2` and `σpp^3 ≤ εs^3 σ^2 s X`. -/
private theorem la_old_pp3 {σpp σ s εs X : ℝ} (hσpp0 : 0 ≤ σpp) (hppσ : σpp ≤ εs * (σ * s))
    (hpps : σpp * s ≤ εs * X) (hσ : 0 < σ) (hs : 0 < s) (hsε : s ≤ εs) :
    σpp ^ 2 ≤ εs ^ 2 * σ ^ 2 * s ^ 2 ∧ σpp ^ 3 ≤ εs ^ 3 * (σ ^ 2 * s) * X := by
  have hε0 : 0 ≤ εs := hs.le.trans hsε
  have hpp2 : σpp ^ 2 ≤ εs ^ 2 * σ ^ 2 * s ^ 2 := by nlinarith
  refine ⟨hpp2, ?_⟩
  have h2 : σpp ^ 2 * σpp ≤ εs ^ 2 * σ ^ 2 * s ^ 2 * σpp := mul_le_mul_of_nonneg_right hpp2 hσpp0
  have h4 : εs ^ 2 * σ ^ 2 * s * (σpp * s) ≤ εs ^ 2 * σ ^ 2 * s * (εs * X) :=
    mul_le_mul_of_nonneg_left hpps (by positivity)
  calc σpp ^ 3 = σpp ^ 2 * σpp := by ring
    _ ≤ εs ^ 2 * σ ^ 2 * s ^ 2 * σpp := h2
    _ = εs ^ 2 * σ ^ 2 * s * (σpp * s) := by ring
    _ ≤ εs ^ 2 * σ ^ 2 * s * (εs * X) := h4
    _ = εs ^ 3 * (σ ^ 2 * s) * X := by ring

/-- Arithmetic step: the older-layer part of the sharp rate is at most a sum of five explicit
groups. -/
private theorem la_old_groups {Old SQ SS σpp X Hp R0 SC gO ω Θ w CW Cv εs s : ℝ}
    (hOld : Old ≤ 3 / 2 * (σpp * Hp * Θ + R0 * Θ + (R0 + SC)) * SQ + 3 * gO * ω * Θ * SS)
    (hSQ0 : 0 ≤ SQ) (hSQ : SQ ≤ 16 / 15 * σpp ^ 2) (hSS0 : 0 ≤ SS) (hSS : SS ≤ 4 / 3 * σpp)
    (hσpp0 : 0 ≤ σpp) (hX : 0 ≤ X) (hs : 0 ≤ s) (hε0 : 0 ≤ εs) (hHp0 : 0 ≤ Hp)
    (hR0 : R0 ≤ 10 * CW * Cv * X) (hSC : SC ≤ 11 * CW * Cv * X + 25 / 16 * s * (w * X))
    (hgO : gO ≤ 17 / 10 * σpp ^ 2) (hω0 : 0 ≤ ω) (hω : ω ≤ 2 * CW)
    (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ 4 * Cv * εs) (hw : 0 ≤ w) (hCW : 0 ≤ CW) (hCv : 0 ≤ Cv) :
    Old ≤ (32 / 5 * Cv) * (Hp * εs) * σpp ^ 3 + 64 * (CW * Cv ^ 2 * εs) * X * σpp ^ 2 +
        168 / 5 * CW * Cv * X * σpp ^ 2 + 5 / 2 * s * (w * X) * σpp ^ 2 +
        272 / 5 * CW * Cv * εs * σpp ^ 3 := by
  have hcoef1 : σpp * Hp * Θ + R0 * Θ + (R0 + SC) ≤
      σpp * Hp * (4 * Cv * εs) + 10 * CW * Cv * X * (4 * Cv * εs) +
        (21 * CW * Cv * X + 25 / 16 * s * (w * X)) := by
    have t1 := mul_le_mul_of_nonneg_left hΘ (mul_nonneg hσpp0 hHp0)
    have t2 := mul_le_mul hR0 hΘ hΘ0 (by positivity)
    linarith
  have hgrp1 : 3 / 2 * (σpp * Hp * Θ + R0 * Θ + (R0 + SC)) * SQ ≤
      3 / 2 * (σpp * Hp * (4 * Cv * εs) + 10 * CW * Cv * X * (4 * Cv * εs) +
        (21 * CW * Cv * X + 25 / 16 * s * (w * X))) * (16 / 15 * σpp ^ 2) :=
    mul_le_mul (by linarith) hSQ hSQ0 (by positivity)
  have hgrp2 : 3 * gO * ω * Θ * SS ≤
      3 * (17 / 10 * σpp ^ 2) * (2 * CW) * (4 * Cv * εs) * (4 / 3 * σpp) := by
    have a1 : 3 * gO * ω ≤ 3 * (17 / 10 * σpp ^ 2) * (2 * CW) := by
      have := mul_le_mul hgO hω hω0 (by positivity); nlinarith
    have a2 : 3 * gO * ω * Θ ≤ 3 * (17 / 10 * σpp ^ 2) * (2 * CW) * (4 * Cv * εs) :=
      mul_le_mul a1 hΘ hΘ0 (by positivity)
    exact mul_le_mul a2 hSS hSS0 (by positivity)
  linarith

/-- Arithmetic step: the five groups sum to at most `(CW Cv + w) X σ^2 s`. -/
private theorem la_old_terms {σpp σ s εs X Hp w CW Cv : ℝ} (hσpp0 : 0 ≤ σpp)
    (hpp2 : σpp ^ 2 ≤ εs ^ 2 * σ ^ 2 * s ^ 2) (hpp3 : σpp ^ 3 ≤ εs ^ 3 * (σ ^ 2 * s) * X)
    (hσ : 0 < σ) (hs : 0 < s) (hsε : s ≤ εs) (hεs : εs ≤ 1 / 16) (hX : 0 ≤ X)
    (hHp : Hp * εs ≤ 1 / 2880) (hw : 0 ≤ w) (hCW : 3 / 2 ≤ CW) (hCv : 1 ≤ Cv)
    (hCv2 : CW * Cv ^ 2 * εs ≤ 1 / 65536) :
    (32 / 5 * Cv) * (Hp * εs) * σpp ^ 3 + 64 * (CW * Cv ^ 2 * εs) * X * σpp ^ 2 +
        168 / 5 * CW * Cv * X * σpp ^ 2 + 5 / 2 * s * (w * X) * σpp ^ 2 +
        272 / 5 * CW * Cv * εs * σpp ^ 3 ≤ (CW * Cv + w) * X * (σ ^ 2 * s) := by
  have hε0 : 0 ≤ εs := hs.le.trans hsε
  have hCW0 : 0 ≤ CW := by linarith
  have hCv0 : 0 ≤ Cv := by linarith
  have hCWCv : 1 ≤ CW * Cv := by nlinarith
  have hU : 0 ≤ X * (σ ^ 2 * s) := by positivity
  have hε3 : εs ^ 3 ≤ 1 / 4096 := by nlinarith
  have q1 : (32 / 5 * Cv) * (Hp * εs) * σpp ^ 3 ≤ 1 / 100 * (CW * Cv) * (X * (σ ^ 2 * s)) := by
    have a : (32 / 5 * Cv) * (Hp * εs) * σpp ^ 3 ≤
        (32 / 5 * Cv) * (1 / 2880) * (εs ^ 3 * (σ ^ 2 * s) * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hHp (by positivity)) hpp3 (by positivity)
        (by positivity)
    have b : (32 / 5 * Cv) * (1 / 2880) * (εs ^ 3 * (σ ^ 2 * s) * X) =
        (32 / 5 / 2880 * εs ^ 3) * (Cv * (X * (σ ^ 2 * s))) := by ring
    have c : (32 / 5 / 2880 * εs ^ 3) * (Cv * (X * (σ ^ 2 * s))) ≤
        (1 / 100) * (Cv * (X * (σ ^ 2 * s))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have dd : Cv * (X * (σ ^ 2 * s)) ≤ (CW * Cv) * (X * (σ ^ 2 * s)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hU
    linarith
  have q2 : 64 * (CW * Cv ^ 2 * εs) * X * σpp ^ 2 ≤ 1 / 100 * (CW * Cv) * (X * (σ ^ 2 * s)) := by
    have a : 64 * (CW * Cv ^ 2 * εs) * X * σpp ^ 2 ≤
        64 * (1 / 65536) * X * (εs ^ 2 * σ ^ 2 * s ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCv2 (by norm_num)) hX) hpp2
        (by positivity) (by positivity)
    have c : 64 * (1 / 65536) * X * (εs ^ 2 * σ ^ 2 * s ^ 2) ≤ 1 / 100 * (X * (σ ^ 2 * s)) := by
      have : 64 * (1 / 65536) * X * (εs ^ 2 * σ ^ 2 * s ^ 2) =
          (1 / 1024 * (εs ^ 2 * s)) * (X * (σ ^ 2 * s)) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ hU
      nlinarith [pow_le_pow_left₀ hε0 hεs 2]
    have dd : (X * (σ ^ 2 * s)) ≤ (CW * Cv) * (X * (σ ^ 2 * s)) := le_mul_of_one_le_left hU hCWCv
    linarith
  have q3 : 168 / 5 * CW * Cv * X * σpp ^ 2 ≤ 1 / 100 * (CW * Cv) * (X * (σ ^ 2 * s)) := by
    have a : 168 / 5 * CW * Cv * X * σpp ^ 2 ≤ 168 / 5 * CW * Cv * X * (εs ^ 2 * σ ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hpp2 (by positivity)
    have c : (168 / 5 * (εs ^ 2 * s)) * ((CW * Cv) * (X * (σ ^ 2 * s))) ≤
        1 / 100 * ((CW * Cv) * (X * (σ ^ 2 * s))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [pow_le_pow_left₀ hε0 hεs 2]
    linarith
  have q4 : 5 / 2 * s * (w * X) * σpp ^ 2 ≤ 1 / 100 * w * (X * (σ ^ 2 * s)) := by
    have hε2s2 : εs ^ 2 * s ^ 2 ≤ 1 / 65536 := by
      have h1 : εs ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hε0 hεs 2
      have h2 : s ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hs.le (hsε.trans hεs) 2
      have := mul_le_mul h1 h2 (sq_nonneg s) (by positivity)
      norm_num at this; linarith
    have a : 5 / 2 * s * (w * X) * σpp ^ 2 ≤ 5 / 2 * s * (w * X) * (εs ^ 2 * σ ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hpp2 (by positivity)
    have c : (5 / 2 * (εs ^ 2 * s ^ 2)) * (w * (X * (σ ^ 2 * s))) ≤
        1 / 100 * (w * (X * (σ ^ 2 * s))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have q5 : 272 / 5 * CW * Cv * εs * σpp ^ 3 ≤ 1 / 100 * (CW * Cv) * (X * (σ ^ 2 * s)) := by
    have a : 272 / 5 * CW * Cv * εs * σpp ^ 3 ≤
        272 / 5 * CW * Cv * εs * (εs ^ 3 * (σ ^ 2 * s) * X) :=
      mul_le_mul_of_nonneg_left hpp3 (by positivity)
    have c : (272 / 5 * (εs * εs ^ 3)) * ((CW * Cv) * (X * (σ ^ 2 * s))) ≤
        1 / 100 * ((CW * Cv) * (X * (σ ^ 2 * s))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_le_mul hεs hε3 (by positivity) (by norm_num)]
    linarith
  have n1 := mul_nonneg hw hU
  have n2 := mul_nonneg (mul_nonneg hCW0 hCv0) hU
  linarith [q1, q2, q3, q4, q5]

/-- Arithmetic step: the older-layer part of the sharp rate is at most `(CW Cv + w) X σ^2 s`. -/
private theorem la_old_le {Old SQ SS σpp σ s εs X Hp R0 SC gO ω Θ w CW Cv : ℝ}
    (hOld : Old ≤ 3 / 2 * (σpp * Hp * Θ + R0 * Θ + (R0 + SC)) * SQ + 3 * gO * ω * Θ * SS)
    (hSQ0 : 0 ≤ SQ) (hSQ : SQ ≤ 16 / 15 * σpp ^ 2) (hSS0 : 0 ≤ SS) (hSS : SS ≤ 4 / 3 * σpp)
    (hσpp0 : 0 ≤ σpp) (hppσ : σpp ≤ εs * (σ * s)) (hpps : σpp * s ≤ εs * X)
    (hσ : 0 < σ) (hs : 0 < s) (hsε : s ≤ εs) (hεs : εs ≤ 1 / 16) (hX : 0 ≤ X)
    (hHp0 : 0 ≤ Hp) (hHp : Hp * εs ≤ 1 / 2880) (hR0 : R0 ≤ 10 * CW * Cv * X)
    (hSC : SC ≤ 11 * CW * Cv * X + 25 / 16 * s * (w * X))
    (hgO : gO ≤ 17 / 10 * σpp ^ 2) (hω0 : 0 ≤ ω) (hω : ω ≤ 2 * CW)
    (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ 4 * Cv * εs) (hw : 0 ≤ w) (hCW : 3 / 2 ≤ CW) (hCv : 1 ≤ Cv)
    (hCv2 : CW * Cv ^ 2 * εs ≤ 1 / 65536) :
    Old ≤ (CW * Cv + w) * X * (σ ^ 2 * s) := by
  obtain ⟨hpp2, hpp3⟩ := la_old_pp3 hσpp0 hppσ hpps hσ hs hsε
  have hg := la_old_groups hOld hSQ0 hSQ hSS0 hSS hσpp0 hX hs.le (hs.le.trans hsε) hHp0 hR0 hSC hgO
    hω0 hω hΘ0 hΘ hw (by linarith) (by linarith)
  exact hg.trans (la_old_terms hσpp0 hpp2 hpp3 hσ hs hsε hεs hX hHp hw hCW hCv hCv2)

/-- Arithmetic step: the base term `A0 SC` is at most `(CW Cv + w) X σ^2 s / 100`. -/
private theorem la_A0_le {A0 SC σpp σ s εs X w CW Cv : ℝ} (hA0 : A0 ≤ σpp ^ 2 / 100)
    (hSC0 : 0 ≤ SC) (hSC : SC ≤ 11 * CW * Cv * X + 25 / 16 * s * (w * X))
    (hσpp0 : 0 ≤ σpp) (hppσ : σpp ≤ εs * (σ * s)) (hσ : 0 < σ) (hs : 0 < s) (hsε : s ≤ εs)
    (hεs : εs ≤ 1 / 16) (hX : 0 ≤ X) (hw : 0 ≤ w) (hCW : 0 ≤ CW) (hCv : 0 ≤ Cv) :
    A0 * SC ≤ 1 / 100 * (CW * Cv + w) * X * (σ ^ 2 * s) := by
  have hε0 : 0 ≤ εs := hs.le.trans hsε
  have hpp2 : σpp ^ 2 ≤ εs ^ 2 * σ ^ 2 * s ^ 2 := by nlinarith
  have h1 : A0 * SC ≤ (εs ^ 2 * σ ^ 2 * s ^ 2 / 100) * (11 * CW * Cv * X + 25 / 16 * s * (w * X)) :=
    mul_le_mul (hA0.trans (by linarith)) hSC hSC0 (by positivity)
  have e : (εs ^ 2 * σ ^ 2 * s ^ 2 / 100) * (11 * CW * Cv * X + 25 / 16 * s * (w * X)) =
      (1 / 100) * ((11 * (εs ^ 2 * s)) * (CW * Cv * (X * (σ ^ 2 * s))) +
        (25 / 16 * (εs ^ 2 * s ^ 2)) * (w * (X * (σ ^ 2 * s)))) := by ring
  have s1 : 11 * (εs ^ 2 * s) ≤ 1 := by nlinarith [pow_le_pow_left₀ hε0 hεs 2]
  have s2 : 25 / 16 * (εs ^ 2 * s ^ 2) ≤ 1 := by
    nlinarith [pow_le_pow_left₀ hε0 hεs 2, pow_le_pow_left₀ hs.le (hsε.trans hεs) 2]
  have t1 := mul_le_mul_of_nonneg_right s1 (by positivity : (0 : ℝ) ≤ CW * Cv * (X * (σ ^ 2 * s)))
  have t2 := mul_le_mul_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ w * (X * (σ ^ 2 * s)))
  nlinarith [h1, e, t1, t2]

/-- Arithmetic step: with the ceiling at most `(60 CW Cv + 5 w) X σ^2 s` and the floor at least
`σ^2 s / 7`, `Ghi / G + Rho ≤ (431 CW Cv + 37 w) X`. -/
private theorem la_final {Ghi G Rho σ s X w CW Cv : ℝ}
    (hGhi : Ghi ≤ (60 * CW * Cv + 5 * w) * X * (σ ^ 2 * s)) (hG : σ ^ 2 * s / 7 ≤ G)
    (hσs : 0 < σ ^ 2 * s) (hRho : Rho ≤ 11 * CW * Cv * X + 5 / 4 * (w * X)) (hX : 0 ≤ X)
    (hw : 0 ≤ w) (hCW : 0 ≤ CW) (hCv : 0 ≤ Cv) :
    Ghi / G + Rho ≤ (431 * CW * Cv + 37 * w) * X := by
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hBX : 0 ≤ (60 * CW * Cv + 5 * w) * X := by positivity
  have hsG : σ ^ 2 * s ≤ 7 * G := by linarith
  have hq : Ghi / G ≤ (60 * CW * Cv + 5 * w) * X * 7 := by
    rw [div_le_iff₀ hG0]
    have := mul_le_mul_of_nonneg_left hsG hBX
    nlinarith
  nlinarith [mul_nonneg hw hX, mul_nonneg (mul_nonneg hCW hCv) hX, hq]

/-- In standing, `H1p ≥ 0` and `H1p εs ≤ 1/2880`. -/
private theorem la_H1p_small (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.P.H1p ∧ d.P.H1p * d.epsS ≤ 1 / 2880 := by
  have hεs := hst.hεs
  have hHp0 : 0 ≤ d.P.H1p := (abs_nonneg _).trans (hst.hP.eta_deriv_bound 0)
  have hCW0 : 0 ≤ d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv0 : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  refine ⟨hHp0, ?_⟩
  have hb := hst.hDom.kLogCoef_domB
  have hr := hst.hsmall.ramp_small
  have h1 := hst.hL.kClock_pos; have h2 := hst.hL.kRhoIncr_pos; have h3 := hst.hL.kEigen_pos
  have h4 := hst.hL.kGrowthDrift_pos; have h5 := hst.hL.kBlendPrev_pos
  have hk : d.L.kLogCoef * d.epsS ≤ 1 / 4 := by nlinarith
  have := mul_le_mul_of_nonneg_right hb hεs.le
  nlinarith [mul_nonneg hCW0 hεs.le, mul_nonneg h5.le hεs.le,
    mul_nonneg (mul_nonneg hCW0 hCv0) hεs.le]

/-- In standing at `j ≥ 2`, the base amplitude is at most `sigma (j - 2)^2 / 100`. -/
private theorem la_A0_small (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    |(setupAt d.pd d.j).P.A0| ≤ sigAt d.pd (d.j - 2) ^ 2 / 100 := by
  have hεs := hst.hεs
  have hε16 := (cap_window d hst).1
  have h := A0_le_sig_pp d hst hj2
  have hsj := (tilt_window d hst d.j hj2 (Nat.le_succ _)).2
  have e := tiltScaleAt_eq_tiltAlong d (d.j - 1)
  rw [show d.j - 1 + 1 = d.j by have := hst.one_le; omega] at e
  rw [← e] at hsj
  have t0 := mul_le_mul_of_nonneg_left hsj (sq_nonneg (sigAt d.pd (d.j - 2)))
  have t1 := mul_le_mul_of_nonneg_left t0 hεs.le
  have v : d.epsS ^ 2 ≤ 1 / 256 := by nlinarith
  have t2 := mul_le_mul_of_nonneg_right v (sq_nonneg (sigAt d.pd (d.j - 2)))
  have hnn := sq_nonneg (sigAt d.pd (d.j - 2))
  linarith

/-- In standing at `j ≥ 2`, the sums over the older layers of `sigAt · oldTiltSumB`, `sigAt` and
`sigAt^2` are nonnegative and bounded by `5 Cvth frakSAt`, `4/3 sigma (j - 2)` and
`16/15 sigma (j - 2)^2`. -/
private theorem la_sums (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    (0 ≤ ∑ q : Fin (d.j + 1),
      (if q < prevIdx d.j then sigAt d.pd q.val * oldTiltSumB d.cB d.pd d.j q else 0)) ∧
    (∑ q : Fin (d.j + 1),
      (if q < prevIdx d.j then sigAt d.pd q.val * oldTiltSumB d.cB d.pd d.j q else 0)) ≤
      5 * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j ∧
    (0 ≤ ∑ q : Fin (d.j + 1), (if q < prevIdx d.j then sigAt d.pd q.val else 0)) ∧
    (∑ q : Fin (d.j + 1), (if q < prevIdx d.j then sigAt d.pd q.val else 0)) ≤
      4 / 3 * sigAt d.pd (d.j - 2) ∧
    (0 ≤ ∑ q : Fin (d.j + 1), (if q < prevIdx d.j then sigAt d.pd q.val ^ 2 else 0)) ∧
    (∑ q : Fin (d.j + 1), (if q < prevIdx d.j then sigAt d.pd q.val ^ 2 else 0)) ≤
      16 / 15 * sigAt d.pd (d.j - 2) ^ 2 := by
  refine ⟨?_, sum_sig_oldTiltSumB_le d hst hj2, ?_, sum_sig_prev_le d hst hj2, ?_,
    sum_sig_sq_le d hst hj2⟩
  · refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · exact mul_nonneg (sigAt_nonneg d hst q.val (by rw [lt_prev_iff] at hq; omega))
        (oldTiltSumB_le d hst q (by rw [lt_prev_iff] at hq; exact hq)).1
    · exact le_rfl
  · refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · exact sigAt_nonneg d hst q.val (by rw [lt_prev_iff] at hq; omega)
    · exact le_rfl
  · refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

/-- In standing at `j ≥ 2`, the sharp ceiling of the blend is at most
`(60 CW Cvth + 5 w) frakSAt sigma (j - 1)^2 tiltScale` and the sharp old rotation rate at most
`11 CW Cvth frakSAt`. -/
private theorem line_a_Ghi_le (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) {Wp w : ℝ}
    (hWp0 : 0 ≤ Wp) (hWs : Wp * tiltScaleAt d.pd d.j ≤ w * BlendTrackReadback.frakSAt d.pd d.j)
    (hw : 0 ≤ w) :
    GhiSharpB d.P d.cG d.cB d.pd d.j Wp ≤
      (60 * d.W.CW * d.W.Cvth + 5 * w) * BlendTrackReadback.frakSAt d.pd d.j *
        (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) ∧
    rhoOldRateSharpB d.cB d.pd d.j (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤
      11 * d.W.CW * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j := by
  have hj := hst.one_le
  have hεs := hst.hεs
  obtain ⟨hε16, -, hsε, hVlo, hVhi⟩ := cap_window d hst
  have hσ : 0 < sigAt d.pd (d.j - 1) := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 +
        1 = d.j by omega];
        exact hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < tiltScaleAt d.pd d.j := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq]; exact hst.sched.sTilt_pos
  have hσpp0 : 0 ≤ sigAt d.pd (d.j - 2) := sigAt_nonneg d hst (d.j - 2) (by omega)
  have hX : 0 < BlendTrackReadback.frakSAt d.pd d.j := frakSAt_pos d hst hj2
  have hppσ := sig_pp_le_eps_sig_s d hst hj2
  have hpps := sig_pp_mul_s_le d hst hj2
  have hCW : 3 / 2 ≤ d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCW0 : 0 ≤ d.W.CW := by linarith
  have hCv : 1 ≤ d.W.Cvth := hst.hW.Cvth_gt.le
  have hCv0 : 0 ≤ d.W.Cvth := by linarith
  have hCv2 : d.W.CW * d.W.Cvth ^ 2 * d.epsS ≤ 1 / 65536 := by
    have := CW_Cvth_sq_eps_le d hst; linarith
  obtain ⟨hHp0, hHp⟩ := la_H1p_small d hst
  obtain ⟨hω0, hω⟩ := omOldAbsB_le d hst
  obtain ⟨_, haP, haO, hε0, hε4⟩ := carried_tol_window d hst
  have haO1 : 1 + d.cB.carried.aOldTolA ≤ 3 / 2 := by rw [haO]; linarith
  have haO0 : 0 ≤ 1 + d.cB.carried.aOldTolA := by rw [haO]; linarith
  obtain ⟨hST0, hST, hSS0, hSS, hSQ0, hSQ⟩ := la_sums d hst hj2
  have hA0 := la_A0_small d hst hj2
  have hCε : d.epsS ≤ d.W.Cvth * d.epsS := le_mul_of_one_le_left hεs.le hCv
  have hΘ0 : 0 ≤ 5 / 2 * d.W.Cvth * d.epsS + BlendCaps.vthTopCap d.cG d.cB d.pd d.j := by linarith
  have hΘ : 5 / 2 * d.W.Cvth * d.epsS + BlendCaps.vthTopCap d.cG d.cB d.pd d.j ≤
      4 * d.W.Cvth * d.epsS := by linarith
  have hR0eq : rhoOldRateSharpB d.cB d.pd d.j 0 =
      omOldAbsB d.cB * ∑ q : Fin (d.j + 1),
        (if q < prevIdx d.j then sigAt d.pd q.val * oldTiltSumB d.cB d.pd d.j q else 0) := by
    rw [rhoOldRateSharpB_eq]; ring
  have hR00 : 0 ≤ rhoOldRateSharpB d.cB d.pd d.j 0 := by rw [hR0eq]; exact mul_nonneg hω0 hST0
  have hR0 : rhoOldRateSharpB d.cB d.pd d.j 0 ≤
      10 * d.W.CW * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j := by
    rw [hR0eq]
    have := mul_le_mul hω hST hST0 (by linarith)
    linarith
  have hRV : rhoOldRateSharpB d.cB d.pd d.j (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤
      11 * d.W.CW * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j := by
    rw [rhoOldRateSharpB_eq]
    exact la_rv_le hω0 hω hCv hST0 hST hSS0 hSS (hs0.le.trans hVlo) hVhi hpps hε16 hX.le
  refine ⟨?_, hRV⟩
  have hWV2 : Wp * BlendCaps.vthTopCap d.cG d.cB d.pd d.j ^ 2 ≤
      25 / 16 * tiltScaleAt d.pd d.j * (w * BlendTrackReadback.frakSAt d.pd d.j) := by
    have hV2 : BlendCaps.vthTopCap d.cG d.cB d.pd d.j ^ 2 ≤ (5 / 4 * tiltScaleAt d.pd d.j) ^ 2 :=
      pow_le_pow_left₀ (hs0.le.trans hVlo) hVhi 2
    have a := mul_le_mul_of_nonneg_left hV2 hWp0
    have c := mul_le_mul_of_nonneg_left hWs
      (by positivity : (0 : ℝ) ≤ 25 / 16 * tiltScaleAt d.pd d.j)
    linarith
  have hSC : SigCapSharpB d.cG d.cB d.pd d.j Wp ≤
      11 * d.W.CW * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j +
      25 / 16 * tiltScaleAt d.pd d.j * (w * BlendTrackReadback.frakSAt d.pd d.j) := by
    unfold SigCapSharpB; exact add_le_add hRV hWV2
  have hSC0 : 0 ≤ SigCapSharpB d.cG d.cB d.pd d.j Wp := by
    unfold SigCapSharpB
    have hRV0 : 0 ≤ rhoOldRateSharpB d.cB d.pd d.j (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by
      rw [rhoOldRateSharpB_eq]
      exact mul_nonneg hω0 (add_nonneg hST0 (mul_nonneg (hs0.le.trans hVlo) hSS0))
    positivity
  have hgO : gOldCeilB d.cB d.pd d.j ≤ 17 / 10 * sigAt d.pd (d.j - 2) ^ 2 := by
    rw [gOldCeilB_eq]; exact la_gold_le hA0 haO1 hSQ0 hSQ
  have hgO0 : 0 ≤ gOldCeilB d.cB d.pd d.j := by
    rw [gOldCeilB_eq]; exact add_nonneg (abs_nonneg _) (mul_nonneg haO0 hSQ0)
  have hOld := la_old_le
    (old_sum_le d hst hj2 Wp hWp0 hHp0 (fun kk hkk ↦ abs_Gam_old_le d hst kk hkk))
    hSQ0 hSQ hSS0 hSS hσpp0 hppσ hpps hσ hs0 hsε hε16 hX.le hHp0 hHp hR0 hSC hgO hω0 hω hΘ0 hΘ hw
    hCW hCv hCv2
  have hPar : (1 + d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
      ((rhoOldRateSharpB d.cB d.pd d.j 0 +
          gOldCeilB d.cB d.pd d.j * Wp /
            ((1 - d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2)) *
        BlendCaps.vthTopCap d.cG d.cB d.pd d.j + SigDiffSharpB d.cG d.cB d.pd d.j Wp) ≤
      (58 * d.W.CW * d.W.Cvth + 3 * w) * BlendTrackReadback.frakSAt d.pd d.j *
        (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) := by
    rw [SigDiffSharpB_eq]
    have h := la_parent_le haP hσ hs0 hsε hε16 hX.le hCv hR00 hR0 hgO0 hgO hppσ hpps
      hWp0 hWs hw hVlo hVhi hω0 hω hST0 hST hSS0 hSS
    convert h using 2
  have hA0SC := la_A0_le hA0 hSC0 hSC hσpp0 hppσ hσ hs0 hsε hε16 hX.le hw hCW0 hCv0
  unfold GhiSharpB
  rw [sum_lt_last_eq hj, parent_eq]
  have hU : 0 ≤ BlendTrackReadback.frakSAt d.pd d.j *
      (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) := by positivity
  have n := mul_nonneg (by positivity : 0 ≤ 99 / 100 * (d.W.CW * d.W.Cvth + w)) hU
  linarith [hA0SC, hOld, hPar]

/-- In standing at `j ≥ 2`, for a vorticity parameter `Wp` with `Wp tiltScale ≤ w frakSAt`,
`raBlendSharp ≤ (431 CW Cvth + 37 w) frakSAt`. -/
private theorem line_a_param (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) {Wp w : ℝ}
    (hWp0 : 0 ≤ Wp) (hWs : Wp * tiltScaleAt d.pd d.j ≤ w * BlendTrackReadback.frakSAt d.pd d.j)
    (hw : 0 ≤ w) :
    raBlendSharp d.P d.cG d.cB d.pd d.j Wp ≤
      (431 * d.W.CW * d.W.Cvth + 37 * w) * BlendTrackReadback.frakSAt d.pd d.j := by
  obtain ⟨hGhi, hRV⟩ := line_a_Ghi_le d hst hj2 hWp0 hWs hw
  obtain ⟨-, -, -, _, hVhi⟩ := cap_window d hst
  have hσ : 0 < sigAt d.pd (d.j - 1) := by
    rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq, show d.j - 1 +
        1 = d.j by omega];
        exact hst.hH.sigma_pos d.j (by omega)
  have hs0 : 0 < tiltScaleAt d.pd d.j := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq]; exact hst.sched.sTilt_pos
  have hσs : 0 < sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j := by positivity
  have hX : 0 < BlendTrackReadback.frakSAt d.pd d.j := frakSAt_pos d hst hj2
  have hCW0 : 0 ≤ d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv0 : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  have hRho : RhoCapSharpB d.cG d.cB d.pd d.j Wp ≤
      11 * d.W.CW * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j +
      5 / 4 * (w * BlendTrackReadback.frakSAt d.pd d.j) := by
    unfold RhoCapSharpB
    have a := mul_le_mul_of_nonneg_left hVhi hWp0
    linarith
  unfold raBlendSharp
  exact la_final hGhi (GloB_ge7 d hst) hσs hRho hX.le hw hCW0 hCv0

/-- Line A in standing at `j ≥ 2`: the sharp blend rate at the sharp vorticity `OmSharp` is at most
`kLogCoef frakSAt j`. -/
theorem line_a_of_standing (d : LeafData) (hst : GenStanding d) (hj2 : 2 ≤ d.j) :
    raBlendSharp d.P d.cG d.cB d.pd d.j (BlendParentSharp.OmSharp d.cG d.cB d.pd d.j) ≤
      d.L.kLogCoef * BlendTrackReadback.frakSAt d.pd d.j := by
  have hW0 := (OmSharp_le d hst hj2).1
  have hW := OmSharp_le_sharp d hst hj2
  have hX : 0 < BlendTrackReadback.frakSAt d.pd d.j := frakSAt_pos d hst hj2
  have hs0 : 0 < tiltScaleAt d.pd d.j := by
    rw [GrowthFactsBRatesOfLetters.tiltScaleAt_eq]; exact hst.sched.sTilt_pos
  have hCW0 : 0 ≤ d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv0 : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  have heq : BlendParentSharp.OmSharp d.cG d.cB d.pd d.j =
      (1 + d.cB.carried.aPrevTolA) * sigAt d.pd (d.j - 1) ^ 2 *
        (BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j * (1 / (setupAt d.pd d.j).inp.Gam) *
          Real.exp 1) * (1 / (setupAt d.pd d.j).inp.Gam) := rfl
  have hWs : BlendParentSharp.OmSharp d.cG d.cB d.pd d.j * tiltScaleAt d.pd d.j ≤
      (259 * d.W.CW * d.W.Cvth) * BlendTrackReadback.frakSAt d.pd d.j := by
    rw [heq]
    have := mul_le_mul_of_nonneg_right hW hs0.le
    rwa [show (259 : ℝ) * d.W.CW * d.W.Cvth *
        (BlendTrackReadback.frakSAt d.pd d.j / tiltScaleAt d.pd d.j) * tiltScaleAt d.pd d.j =
        259 * d.W.CW * d.W.Cvth * BlendTrackReadback.frakSAt d.pd d.j by field_simp] at this
  have h := line_a_param d hst hj2 (by rw [heq]; exact hW0) hWs (by positivity)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hX.le)
  have hdom := hst.hDom.kLogCoef_dom
  have hCv1 : 1 ≤ d.W.Cvth := hst.hW.Cvth_gt.le
  nlinarith [mul_le_mul_of_nonneg_left hCv1 (mul_nonneg hCW0 hCv0)]

end AffineCore.Skeleton.StageAux.RateSharpSched
