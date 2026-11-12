/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.Cylinder.Weight
public import Euler.Transverse.Source.Normal.ResidualBounds

/-!
# The pressure estimate is for the normalized PDE pressure

The normal residual and the pressure commute with multiplication by a scalar time weight.
These are algebraic identities of continuous L² paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceNormalResidualBounds

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderRectangular
  Euler.SourceNormalCoefficient Euler.CylinderScalarPrimitive Euler.ContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (M : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)) (m : SmoothTimeField K ℝ^3 ℝ^3)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖ ^ 2)
  (g : C(K, ℝ)) (f v : C(K, CylinderL2 P ℝ^3))

/-- The normal residual commutes with multiplication by a scalar time weight. -/
private theorem sourceResidual_weight :
    sourceResidual P M m cm hcm hm (weight g f) (weight g v) =
      weight g (sourceResidual P M m cm hcm hm f v) := by
  apply ContinuousMap.ext
  intro t
  change fullOperatorMap P (normalFunctional m cm hcm hm t)
      (g t • f t - (2 : ℝ) • fullOperatorMap P (M.field t) (g t • v t)) =
    g t • fullOperatorMap P (normalFunctional m cm hcm hm t)
      (f t - (2 : ℝ) • fullOperatorMap P (M.field t) (v t))
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  rw [mul_comm (2 : ℝ) (g t)]

/-- The pressure commutes with multiplication by a scalar time weight. -/
theorem sourcePressure_weight :
    sourcePressure P M m cm hcm hm (weight g f) (weight g v) =
      weight g (sourcePressure P M m cm hcm hm f v) := by
  unfold sourcePressure
  rw [sourceResidual_weight]
  apply ContinuousMap.ext
  intro t
  exact (primitive P).map_smul (g t) (sourceResidual P M m cm hcm hm f v t)

end Euler.SourceNormalResidualBounds
