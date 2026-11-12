/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Base
import AffineCore.Assembly.Construction.BaseFacts

/-!
# Proposition 7.1 (a): the base temperature and stream function

Part (a) of Proposition 7.1, which lists what the base fields do, for every readout in standing with
Theorem A (`BaseProfileSwapStatement.proof`). The work is in `BaseFacts`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

namespace AffineCore.Assembly

open AffineCore.Planar AffineCore.Fields BaseFacts

/-- Proposition 7.1 (a). For every readout in standing with Theorem A, the base temperature is
smooth, odd, supported in the ball of radius `R₀`, equals `θ_in` at `t = 0`, swaps `θ_in` for the
profile form during `[0, 1]`, and the base stream function vanishes for `t ≤ 1`. -/
theorem BaseProfileSwapStatement.proof : BaseProfileSwapStatement := by
  intro W A C P B ε N1 k S h
  have hA : P.Admissible := h.skel.admissible
  have hH : ProfileBounds.Holds P B := h.skel.holds
  have hD : IsBoundedStirring S := isBoundedStirring_of_stdHypA h
  have hB : IsStirring S := isStirring_of_isBoundedStirring hD
  have hF : ∀ s : ℝ, |P.F s| ≤ B.FN 0 := fun s ↦ by
    have h0 := hH.2.2.1 0 s
    rwa [iteratedDeriv_zero, Real.norm_eq_abs] at h0
  refine ⟨baseTheta_contDiffOn hA hB, fun t _ x ↦ baseTheta_odd hA S t x,
    fun t _ ↦ baseTheta_tsupport hA S t, baseTheta_zero hA hB,
    fun t ht ht1 x ↦ baseTheta_of_le_one hB ht ht1 x,
    fun t _ ht1 x ↦ baseTheta_of_one_le hA S ht1 x,
    fun Cχ hχ t _ x ↦ abs_baseTheta_le hA S hχ hF t x, basePsi_contDiffOn hA hB,
    fun _ _ _ ↦ rfl, fun t _ x ↦ basePsi_even hA S t x,
    fun t ht ht1 x ↦ basePsi_eq_zero_of_le_one hB ht ht1 x, fun j ↦ ?_⟩
  rcases le_or_gt S.Tstar 0 with hT | hT
  · have he : Ico 0 S.Tstar = ∅ := Ico_eq_empty (not_lt.2 hT)
    simp [he, Planar.cnormST]
  constructor
  · have hfun : baseTheta P S = fun t x ↦
        -(P.A0 / P.N0) * P.F (P.N0 * inner ℝ (Mat2.unitAt (-S.psi t)) x) * P.chi0 x
          + (1 - P.eta t) * (thetaIn P.A0 P.chi0 x -
            -(P.A0 / P.N0) * P.F (P.N0 * x 1) * P.chi0 x) := by
      rfl
    rw [hfun]
    exact cnormST_baseTheta_lt_top hA hT hD.1 hD.2.2.2 j
  · exact cnormST_basePsi_lt_top hA hT hD.1 hD.2.2.2 hD.2.1 j

end AffineCore.Assembly
