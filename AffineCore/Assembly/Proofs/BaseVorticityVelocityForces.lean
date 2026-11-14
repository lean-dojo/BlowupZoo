/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Planar.SlabCalculus

public import AffineCore.Assembly.Statement.Base
import AffineCore.Assembly.Construction.BaseFacts

/-!
# Proposition 7.1 (d): the vorticity and velocity forces of the base

The vorticity force of the base is `ψ'' ΔH - ∂₀ θ_base`, smooth, even, of integral zero and
supported in the ball of radius `R_H`, and the velocity force of the base is odd, smooth, supported
in the closed ball of radius `R_H` and of finite `C^j` norm
(`BaseVorticityVelocityForcesStatement.proof`). The base is a substituted pair in the sense of
Proposition 3.3, so parts (b) and (e) of that proposition apply.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

namespace AffineCore.Assembly

open BoussinesqBlowup AffineCore.Planar AffineCore.Fields BaseFacts

namespace BaseVorticityVelocityForcesStatement

/-- The space-time norm over the empty time set is zero. -/
private theorem prop_7_1_d_cnormST_empty (j : ℕ) (g : ℝ → R2 → ℝ) :
    Planar.cnormST (∅ : Set ℝ) j g = 0 := by
  simp [Planar.cnormST]

end BaseVorticityVelocityForcesStatement

open Assembly.BaseVorticityVelocityForcesStatement

/-- Proposition 7.1 (d), from Proposition 3.3 (b) and (e), for every readout in standing with
Theorem A. -/
theorem BaseVorticityVelocityForcesStatement.proof (hb : SubstForcesStatement)
    (he : SubstNormBoundsStatement) : BaseVorticityVelocityForcesStatement := by
  intro W A C P B ε N1 k S h
  have hA : P.Admissible := h.skel.admissible
  have hD : IsBoundedStirring S := isBoundedStirring_of_stdHypA h
  have hB : IsStirring S := isStirring_of_isBoundedStirring hD
  rcases le_or_gt S.Tstar 0 with hT | hT
  · have hem : Ico 0 S.Tstar = ∅ := Ico_eq_empty (not_lt.2 hT)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hem, Planar.EvenOn, contDiffOn_empty, prop_7_1_d_cnormST_empty,
        forceOmegaBase, forceUBase]
  have hSD := substData_base hA hB hT
  have ha : ∀ j : ℕ, Planar.cnormST (Ico 0 S.Tstar) j (baseTheta P S) < (⊤ : ℝ≥0∞) ∧
      Planar.cnormST (Ico 0 S.Tstar) j (basePsi P S) < (⊤ : ℝ≥0∞) := fun j ↦ by
    constructor
    · have hfun : baseTheta P S = fun t x ↦
          -(P.A0 / P.N0) * P.F (P.N0 * inner ℝ (Mat2.unitAt (-S.psi t)) x) * P.chi0 x
            + (1 - P.eta t) * (thetaIn P.A0 P.chi0 x -
              -(P.A0 / P.N0) * P.F (P.N0 * x 1) * P.chi0 x) := by
        rfl
      rw [hfun]
      exact cnormST_baseTheta_lt_top hA hT hD.1 hD.2.2.2 j
    · exact cnormST_basePsi_lt_top hA hT hD.1 hD.2.2.2 hD.2.1 j
  have hnorm : ∀ j : ℕ, Planar.cnormST (Ico 0 S.Tstar) j (forceOmegaBase P S) < (⊤ : ℝ≥0∞) ∧
      ∀ i : Fin 2, Planar.cnormST (Ico 0 S.Tstar) j (fun t x ↦ (forceUBase P S t x) i) <
        (⊤ : ℝ≥0∞) :=
    fun j ↦ by
      obtain ⟨-, -, -, hΩ, hU, -, -⟩ := (he _ _ _ _ _ hSD j).2.2.2.2.2.2.2 ha j
      exact ⟨hΩ, hU⟩
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := hb _ _ _ _ _ hSD
  have hcont : ∀ t ∈ Ico 0 S.Tstar, Continuous (forceOmegaBase P S t) := fun t ht ↦
    (AffineCore.Planar.Slab.slice_contDiff h5 ht).continuous
  refine ⟨fun t ht ↦ forceOmegaBase_eq hA hB ht, h5, h4, fun t ht ↦ ⟨?_, h7 t ht⟩,
    fun t ht ↦ forceOmegaBase_tsupport hA hB ht, h8, h9, fun t ht ↦ ?_, hnorm⟩
  · exact (hcont t ht).integrable_of_hasCompactSupport
      (AffineCore.Planar.Slab.hasCompactSupport_of_vanish (fun y hy ↦ h6 t ht y hy))
  · refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    exact hy (h10 t ht y (lt_of_not_ge hlt))

end AffineCore.Assembly
