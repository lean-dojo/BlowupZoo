/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Gradient.Bounds
public import Euler.Analysis.Cylinder.Potential.Weight

/-!
# The pressure gradient after division by a time profile

The gradient commutes with multiplication by a time profile, so the normalized gradient bound
follows from the normalized scalar bound, without extrema or time derivatives of the profile.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set ContinuousLinearMap Finset Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.CylinderConstantMap Euler.CylinderScalarPrimitive
  Euler.CylinderPotential Euler.CylinderSobolev Euler.ParameterWordGevrey Euler.Gevrey
  Euler.ContinuousTimeWeight
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Mapping a path through `L` commutes with a time weight. -/
private theorem pathMap_timeWeight
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (g : C(K, ℝ)) (p : C(K, CylinderL2 P E)) :
    pathMap P L (weight g p) = weight g (pathMap P L p) := by
  apply ContinuousMap.ext
  intro t
  exact (map P L).map_smul (g t) (p t)

variable (p : C(K, CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

include hp in
/-- A weighted scalar path keeps a smooth translation orbit. -/
theorem contDiff_pathTranslate_weight (g : C(K, ℝ)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (weight g p)) := by
  have he : (fun a : LiftTangent ↦ pathTranslate P a (weight g p)) =
      weight g ∘ (fun a : LiftTangent ↦ pathTranslate P a p) :=
    funext (fun a ↦ translate_weight P g a p)
  rw [he]
  exact (weight g).contDiff.comp hp

include hp in
/-- The gradient path commutes with a time weight. -/
private theorem scalarGradientPath_weight (g : C(K, ℝ)) :
    scalarGradientPath (weight g p) = weight g (scalarGradientPath p) := by
  unfold scalarGradientPath
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [pathMap_timeWeight, derivativePath_weight P g (pathMap P scalarEmbed p)
    (pathMap_orbit_contDiff P scalarEmbed p hp) i.succ, pathMap_timeWeight]

include hp in
/-- The gradient path commutes with normalization. -/
private theorem scalarGradientPath_normalize (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) :
    scalarGradientPath (normalize g hg p) = normalize g hg (scalarGradientPath p) :=
  scalarGradientPath_weight p hp (reciprocal g hg)

include hp in
/-- Normalized word bound for the gradient path. -/
theorem scalarGradientPath_normalized_majorant (g : C(K, ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg p)) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (scalarGradientPath p))) n 0 ≤
        (3*A)*majorant R (d+1) n := by
  rw [← scalarGradientPath_normalize p hp g hg]
  exact scalarGradientPath_majorant (normalize g hg p)
    (contDiff_pathTranslate_weight p hp (reciprocal g hg)) q R A d hb n

end Euler.PacketCylinderField
