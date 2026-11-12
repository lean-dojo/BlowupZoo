/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Dirichlet.Symmetry.Naturality
public import Euler.Analysis.Cylinder.Reflection.Field

/-!
# Joint parity of the cylinder history

Even coefficient fields commute with the spatial-angular reflection of the cylinder. The coercive
inverse therefore commutes with reflection and with negation, and maps odd forcing to odd
velocities, accelerations and physical fields.

## Main results

* `reflection_adjoint`: the cylinder reflection is self-adjoint
* `Euler.CylinderDirichlet.Coefficients.continuousVelocity_reflection`: the velocity of reflected
  forcing is the reflected velocity
* `Euler.CylinderDirichlet.Coefficients.velocityPath_odd`: odd forcing gives an odd velocity
* `Euler.CylinderDirichlet.Coefficients.physicalVelocity_odd`: odd forcing gives an odd physical
  velocity

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderFieldReflection

open ContinuousLinearMap InnerProductSpace Euler.LpCylinderTranslation

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The cylinder reflection is self-adjoint. -/
private theorem reflection_adjoint : (reflection (V := V) P).toContinuousLinearMap.adjoint =
    (reflection P).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  change ⟪u,reflection P v⟫_ℝ = ⟪reflection P u,v⟫_ℝ
  simpa only [reflection_involutive] using
    (reflection (V := V) P).inner_map_map (reflection P u) v

end Euler.CylinderFieldReflection

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.CylinderFieldReflection

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)
  (hQ : ∀ t x, D.Q t (-x) = D.Q t x)
  (hQ₁ : ∀ t x, D.Q₁ t (-x) = D.Q₁ t x)
  (hH : ∀ t x, D.H t (-x) = D.H t x)

include hQ hQ₁ hH

/-- The velocity of reflected forcing is the reflected velocity. -/
private theorem continuousVelocity_reflection (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (t : Icc (0 : ℝ) T) :
    D.velocityPath P (pathLp T D.time_pos.le (pathReflection P f)) t =
      reflection P (D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  apply D.continuousVelocity_intertwines P D
    (reflection P).toContinuousLinearMap (reflection P).toContinuousLinearMap
    (fun s u ↦ (reflection_fullOperator P (D.Q s) (hQ s) u).symm)
    (fun s u ↦ (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm)
    _ _ (fun s u ↦ (reflection_fullOperator P (D.H s) (hH s) u).symm) f t
  · intro s u
    rw [reflection_adjoint,reflection_adjoint]
    exact (reflection_fullOperator P (D.Q s) (hQ s) u).symm
  · intro s u
    rw [reflection_adjoint,reflection_adjoint]
    exact (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm

/-- Odd forcing gives an odd velocity. -/
theorem velocityPath_odd (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (hf : ∀ t, reflection P (f t) = -f t) (t : Icc (0 : ℝ) T) :
    reflection P (D.velocityPath P (pathLp T D.time_pos.le f) t) =
      -(D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  have he : pathReflection P f = -f := ContinuousMap.ext hf
  rw [← D.continuousVelocity_reflection P hQ hQ₁ hH f t,he]
  have hn : pathLp T D.time_pos.le (-f) = -(pathLp T D.time_pos.le f) :=
    map_neg (pathLpOperator T D.time_pos.le) f
  rw [hn,map_neg,ContinuousMap.neg_apply]

/-- Odd forcing gives an odd physical velocity. -/
theorem physicalVelocity_odd (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (hf : ∀ t, reflection P (f t) = -f t) (t : Icc (0 : ℝ) T) :
    reflection P (D.physicalVelocity P f t) = -(D.physicalVelocity P f t) := by
  change reflection P (fullOperatorMap P (D.Q t) (D.velocityPath P (pathLp T D.time_pos.le f) t)) =
      _
  rw [reflection_fullOperator P (D.Q t) (hQ t),D.velocityPath_odd P hQ hQ₁ hH f hf t,map_neg]
  rfl

end Euler.CylinderDirichlet.Coefficients
