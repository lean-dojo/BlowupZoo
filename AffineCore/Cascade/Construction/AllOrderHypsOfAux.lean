/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.HypFacets
public import AffineCore.Cascade.Construction.LevelDataAllOrders

/-!
# All order smoothness of the skeleton from the cascade hypotheses

`allOrderHyps_of` reads the hypotheses `AllOrderHyps` of `LevelDataAllOrders` (smoothness with
bounded derivatives of every order of the ramp, the amplitude vector, the amplitude coefficients and
the readout coefficients on the stage window) off the smoothness hypothesis `H8` in the base cascade
hypotheses.
-/

public section

noncomputable section

namespace AffineCore.Construction.Cascade.AllOrderHypsOfAux

open AffineCore AffineCore.Cascade

/-- For valid windows, the base cascade hypotheses of stage `m` give `AllOrderHyps`. -/
theorem allOrderHyps_of {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} (hW : W.Valid)
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
    LevelDataAllOrders.AllOrderHyps W P N1 k S m where
  aoW := h.smooth_ramp
  aoY := h.smooth_ytop
  aoA := h.smooth_aHat
  aoB := h.smooth_bhat
  aoK := h.smooth_kap
  aoM := h.smooth_metric
  aoP := h.smooth_metricP
  aoG := h.smooth_gTil
  aoE := h.smooth_eOneTilde
  hzhi := lt_trans (by norm_num) hW.zetaHi_gt

end AffineCore.Construction.Cascade.AllOrderHypsOfAux
