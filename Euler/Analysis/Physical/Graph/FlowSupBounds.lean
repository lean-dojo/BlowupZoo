/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod

public import Euler.Analysis.Physical.Graph.FlowBounds
public import Euler.Analysis.Smooth.L2.GevreyCalculus
import Euler.Analysis.Smooth.Flow.Derivatives.CoefficientPaths

/-!
# Sup bounds for the physical graph flow

Composition with the physical graph flow needs sup bounds on the derivatives of its displacement and
velocity, not only L² bounds. The displacement has derivatives at most
`B T (ℓ⁻¹·4R(1 + |k|‖m‖))ⁿ (n!)²` and the velocity at most
`B (ℓ⁻¹·flowRadius B R T R·(1 + |k|‖m‖))ⁿ (n!)²`. Both come from the smallness `B R T ≤ 1/8` of the
lifted velocity, with no Grönwall bound at the physical frequency.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.PhysicalGraphFlowBounds.Data

open Set MeasureTheory ContinuousLinearMap Euler.SmoothBanachFlow Euler.SmoothFlowGevrey
  Euler.PhysicalGraphGevrey Euler.CylinderGraphGevrey Euler.Gevrey
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (G : Data P T)

/-- For `ℓ ≤ 1`, the physical displacement has sup bound with amplitude `B T` and radius
`ℓ⁻¹·4R(1 + |k|‖m‖)`. -/
theorem displacement_sup_bound (k : ℝ) (m : ℝ^3) (ell : ℝ)
    (hell : 0 < ell) (hell1 : ell ≤ 1) (t : Icc (0 : ℝ) T) :
    HasSupBound (G.displacementField k m ell hell t).field (G.B*T)
      (ell⁻¹*(4*G.R*graphFactor k m)) := by
  intro n x
  apply physicalField_sup_bound P _ _ _ k m (T*G.C) G.velocityRadius _ _ ell hell hell1
    (fst ℝ (ℝ^3) ℝ) (norm_fst_le ..) (G.B*T) (4*G.R)
  intro j z
  have he : (fun y ↦ displacementFamily T G.time_nonneg G.A y t) =
      displacement T G.time_nonneg G.A t := by
    funext y
    simp only [displacement,Euler.VolterraConvolution.extendPath,projIcc_of_mem G.time_nonneg
        t.property]
  rw [← he]
  exact displacementFamily_jet_bound T G.time_nonneg G.A G.B G.R G.B_nonneg G.R_pos G.small
    G.sup_bound j t z

/-- For `ℓ ≤ 1`, the physical velocity has sup bound with amplitude `B` and radius
`ℓ⁻¹·flowRadius B R T R·(1 + |k|‖m‖)`. -/
theorem velocity_sup_bound (k : ℝ) (m : ℝ^3) (ell : ℝ)
    (hell : 0 < ell) (hell1 : ell ≤ 1) (t : Icc (0 : ℝ) T) :
    HasSupBound (G.velocityField k m ell hell t).field G.B
      (ell⁻¹*(flowRadius G.B G.R T G.R*graphFactor k m)) := by
  intro n x
  apply physicalField_sup_bound P _ _ _ k m G.C G.velocityRadius _ _ ell hell hell1
    (fst ℝ (ℝ^3) ℝ) (norm_fst_le ..) G.B (flowRadius G.B G.R T G.R)
  exact fun j z ↦ materialVelocity_bound T G.time_nonneg G.A G.B G.R
    G.B_nonneg G.R_pos G.small G.sup_bound j t z

end Euler.PhysicalGraphFlowBounds.Data
