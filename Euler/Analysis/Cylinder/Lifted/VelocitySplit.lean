/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Normed.PiLp.CompareExp

public import Euler.Analysis.Sobolev.Transport.Drift.Norm
public import Euler.Packets.Cylinder.Field.Algebra.Advection
public import Euler.Analysis.Cylinder.Lifted.Transport.Components

/-!
# Splitting the lifted transport vector

The four-component transport vector `velocityMap (velocityComponents κ m)` sends a velocity `v` to
`(m · v, κ v)`. It is `κ` times the spatial part plus the angular part applied to the normal
component `normalComponentMap m v`; the two maps are bounded by `3` and `1`, which gives the L²
bound `‖V u‖ ≤ 3 |κ| ‖u‖ + ‖normalComponentMap m u‖`. Keeping the angular component separate lets
the small normal component be estimated on its own. The bound `‖v‖ ≤ ∑ᵢ ‖vᵢ‖` is LeanPDE's
`PiLp.norm_le_sum_norm`.

## Main definitions

* `spatialVelocityMap`: the spatial part of the transport vector, `v ↦ (0, v)`
* `normalVelocityMap`: the angular part of the transport vector, the scalar projection placed in
  coordinate `0`

## Main results

* `spatialVelocityMap_norm`: the spatial part has operator norm at most `3`
* `normalVelocityMap_norm`: the angular part has operator norm at most `1`
* `velocityMap_split`: the transport vector is `κ` times the spatial part plus the angular part
  applied to `normalComponentMap m`
* `velocityMap_L2_bound`: L² bound for the transport vector field: `3 |κ| ‖u‖` plus the L² norm of
  the normal component

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LiftedVelocitySplit

open MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.SobolevTransport Euler.FunctionalVelocity Euler.VectorCylinder Euler.CylinderConstantMap
  Euler.CylinderScalarPrimitive Euler.PacketCylinderField

/-- The spatial part of the transport vector, `v ↦ (0, v)`. -/
def spatialVelocityMap : ℝ^3 →L[ℝ] ℝ^4 :=
  velocityMap (Fin.cons 0 (fun i : Fin 3 ↦ coordinate 3 i))

/-- The angular part of the transport vector, the scalar projection placed in coordinate `0`. -/
def normalVelocityMap : ℝ^3 →L[ℝ] ℝ^4 :=
  (toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).comp scalarProject

/-- The spatial part has operator norm at most `3`. -/
private theorem spatialVelocityMap_norm : ‖spatialVelocityMap‖ ≤ 3 := by
  apply opNorm_le_bound _ (by norm_num)
  intro z
  calc
    ‖spatialVelocityMap z‖ ≤ ∑ i : Fin 4, ‖spatialVelocityMap z i‖ :=
      PiLp.norm_le_sum_norm _
    _ = ∑ i : Fin 3, ‖coordinate 3 i z‖ := by
      rw [Fin.sum_univ_succ]
      simp only [spatialVelocityMap,velocityMap_apply,Fin.cons_zero,zero_apply,
        norm_zero,Fin.cons_succ,zero_add]
    _ ≤ ∑ _i : Fin 3, ‖z‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact ((coordinate 3 i).le_opNorm z).trans
        ((mul_le_mul_of_nonneg_right (coordinate_norm_le 3 i) (norm_nonneg z)).trans_eq
          (one_mul _))
    _ = 3*‖z‖ := by simp

/-- The angular part has operator norm at most `1`. -/
private theorem normalVelocityMap_norm : ‖normalVelocityMap‖ ≤ 1 := by
  calc
    ‖normalVelocityMap‖ ≤ ‖toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖*
        ‖scalarProject‖ := opNorm_comp_le _ _
    _ = 1 := by simp [norm_toSpanSingleton,scalarProject_norm]

/-- The transport vector is `κ` times the spatial part plus the angular part applied to
`normalComponentMap m`. -/
private theorem velocityMap_split (κ : ℝ) (m : ℝ^3) :
    velocityMap (velocityComponents κ m) =
      κ • spatialVelocityMap + normalVelocityMap.comp (normalComponentMap m) := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [velocityMap_apply,velocityComponents,spatialVelocityMap,normalVelocityMap,
      toSpanSingleton_apply]
  · simp [velocityMap_apply,velocityComponents,spatialVelocityMap,normalVelocityMap,
      toSpanSingleton_apply]

variable (P : ℝ) [Fact (0 < P)]

/-- L² bound for the transport vector field: `3 |κ| ‖u‖` plus the L² norm of the normal component.
-/
theorem velocityMap_L2_bound (κ : ℝ) (m : ℝ^3) (u : LiftL2 P) :
    ‖(velocityMap (velocityComponents κ m)).compLpL 2 (liftMeasure P) u‖ ≤
      3 * |κ| * ‖u‖ + ‖(normalComponentMap m).compLpL 2 (liftMeasure P) u‖ := by
  rw [velocityMap_split,add_compLpL,smul_compLpL,add_apply,smul_apply]
  have he : (normalVelocityMap.comp (normalComponentMap m)).compLpL 2 (liftMeasure P) u =
      normalVelocityMap.compLpL 2 (liftMeasure P)
        ((normalComponentMap m).compLpL 2 (liftMeasure P) u) := by
    exact congrArg (fun L ↦ L u) (map_comp P normalVelocityMap (normalComponentMap m))
  rw [he]
  calc
    _ ≤ |κ| * ‖spatialVelocityMap.compLpL 2 (liftMeasure P) u‖ +
        ‖normalVelocityMap.compLpL 2 (liftMeasure P)
          ((normalComponentMap m).compLpL 2 (liftMeasure P) u)‖ := by
      simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le
        (κ • spatialVelocityMap.compLpL 2 (liftMeasure P) u)
        (normalVelocityMap.compLpL 2 (liftMeasure P)
          ((normalComponentMap m).compLpL 2 (liftMeasure P) u))
    _ ≤ |κ| * (3*‖u‖) + 1*‖(normalComponentMap m).compLpL 2 (liftMeasure P) u‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (((spatialVelocityMap.compLpL 2 (liftMeasure P)).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right
              (spatialVelocityMap.norm_compLpL_le.trans spatialVelocityMap_norm) (norm_nonneg u)))
          (abs_nonneg κ)
      · exact ((normalVelocityMap.compLpL 2 (liftMeasure P)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (normalVelocityMap.norm_compLpL_le.trans normalVelocityMap_norm) (norm_nonneg _))
    _ = _ := by ring

end Euler.LiftedVelocitySplit
