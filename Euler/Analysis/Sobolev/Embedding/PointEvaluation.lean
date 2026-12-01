/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Mollification.Mollifier.Uniform
public import Euler.Analysis.Cylinder.Sobolev.Embedding.Basic
import Euler.Analysis.Curl.Classical.PressureCurl

/-!
# Point evaluation on cylinder `H³`

On the four-dimensional cylinder `ℝ³ × 𝕋`, the Sobolev embedding `H³ ⊂ C⁰` gives every field a
continuous representative, unique because continuous functions agreeing a.e. agree everywhere. That
representative is linear in the field and satisfies the pointwise embedding bound, and evaluation at
a point is the bounded linear functional `pointEvaluation`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SobolevPointEvaluation

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.MollifierUniform
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The continuous representative of a cylinder `H³` field. -/
@[expose] def representative (u : SobolevSpace period 3) : LiftDomain period → ℝ^3 :=
  Classical.choose (show ∃ g : LiftDomain period → ℝ^3,
      Continuous g ∧
        (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g from by
    exact exists_continuous_representative period (value period u) (toJet period u))

/-- The chosen representative is continuous. -/
theorem representative_continuous (u : SobolevSpace period 3) :
    Continuous (representative period u) :=
  (Classical.choose_spec
        (exists_continuous_representative period (value period u) (toJet period u))).1

/-- The chosen representative agrees almost everywhere with the L² field. -/
theorem representative_ae (u : SobolevSpace period 3) :
    (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] representative period u :=
  (Classical.choose_spec
        (exists_continuous_representative period (value period u) (toJet period u))).2

/-- Continuous representatives of the same L² field agree pointwise. -/
theorem representative_eq (u : SobolevSpace period 3) (g : LiftDomain period → ℝ^3)
    (hg : Continuous g)
    (hrep : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g) :
    representative period u = g :=
  MeasureTheory.Measure.eq_of_ae_eq ((representative_ae period u).symm.trans hrep)
    (representative_continuous period u) hg

/-- The representative obeys the pointwise `H³` evaluation bound at every point. -/
theorem representative_bound (u : SobolevSpace period 3) (x : LiftDomain period) :
    ‖representative period u x‖ ≤ sobolevEmbeddingConstant period 3*‖u‖ := by
  have hb : ∀ᵐ y ∂liftMeasure period, ‖representative period u y‖ ≤
      sobolevEmbeddingConstant period 3 * ‖u‖ := by
    filter_upwards [value_ae_bound period (le_refl 3) u,representative_ae period u] with y hy he
    rwa [← he]
  have hc : IsClosed {y | ‖representative period u y‖ ≤ sobolevEmbeddingConstant period 3*‖u‖} :=
    isClosed_le (representative_continuous period u).norm continuous_const
  have hx := MeasureTheory.Measure.dense_of_ae hb x
  rwa [hc.closure_eq] at hx

/-- Addition of `H³` fields gives pointwise addition of their continuous representatives. -/
private theorem representative_add (u v : SobolevSpace period 3) :
    representative period (u+v) = fun x ↦ representative period u x+representative period v x := by
  apply representative_eq period (u + v) _
      ((representative_continuous period u).add (representative_continuous period v))
  filter_upwards [Lp.coeFn_add (value period u) (value period v), representative_ae period u,
        representative_ae period v] with x ha hu hv
  change (value period u+value period v) x = _
  simpa only [Pi.add_apply,hu,hv] using ha

/-- Scalar multiplication of `H³` fields gives pointwise scalar multiplication of their
continuous representatives. -/
private theorem representative_smul (c : ℝ) (u : SobolevSpace period 3) :
    representative period (c • u) = fun x ↦ c • representative period u x := by
  apply representative_eq period (c • u) _ ((representative_continuous period u).const_smul c)
  filter_upwards [Lp.coeFn_smul c (value period u),representative_ae period u] with x hs hu
  change (c • value period u) x = _
  simpa only [Pi.smul_apply,hu] using hs

/-- Evaluation of the continuous representative is a bounded linear map on cylinder `H³`. -/
@[expose] def pointEvaluation (x : LiftDomain period) : SobolevSpace period 3 →L[ℝ] ℝ^3 :=
  ({ toFun := fun u ↦ representative period u x
     map_add' := fun u v ↦ by exact congrFun (representative_add period u v) x
     map_smul' := fun c u ↦ by exact congrFun (representative_smul period c u) x } :
    SobolevSpace period 3 →ₗ[ℝ] ℝ^3).mkContinuous (sobolevEmbeddingConstant period 3)
      (fun u ↦ representative_bound period u x)

/-- The bounded evaluation operator returns the value of every continuous representative. -/
theorem pointEvaluation_eq (x : LiftDomain period) (u : SobolevSpace period 3)
    (g : LiftDomain period → ℝ^3) (hg : Continuous g)
    (hrep : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g) :
    pointEvaluation period x u = g x := congrFun (representative_eq period u g hg hrep) x

end Euler.SobolevPointEvaluation
