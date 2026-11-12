/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Translation.OrbitSobolev
import Euler.Analysis.Calculus.Injective.PathDerivativeWithin

/-!
# Smooth cylinder fields from paths with smooth orbits

A continuous path in cylinder L² with a smooth mixed translation orbit has a jointly continuous
representative, obtained by bounded H³ point evaluation, which is smooth in the spatial and angular
variables. If the path has a continuous L² time derivative, the derivative lifts through the
injective Sobolev inclusion to every `H^q` and gives the pointwise time derivative on the closed
interval, including both endpoints.

## Main definitions

* `pointField`: the continuous representative obtained by bounded H³ point evaluation

## Main results

* `pointField_eq_representative`: the point field at each time is the smooth representative of the
  L² slice
* `pointField_smooth`: every time slice is smooth in the spatial and angular variables
* `pointField_ae`: the reconstructed field represents the original, rather than a separate chosen
  solution
* `sobolevPath_hasDerivWithinAt`: the time equation holds in each Sobolev space `H^q`, by
  injectivity of its L² inclusion
* `pointField_hasDerivWithinAt`: the pointwise PDE time derivative holds within the closed interval
  at every cylinder point

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderSobolevSpace Euler.MetricTransport Euler.VolterraConvolution
  Euler.InjectivePathDerivative
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The continuous representative obtained by bounded H³ point evaluation. -/
@[expose] def pointField (p : C(K, LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a p))
    (t : K) (x : LiftDomain period) : ℝ^3 :=
  Euler.SobolevPointEvaluation.pointEvaluation period x (sobolevPath period 3 p hp t)

/-- The point field at each time is the smooth representative of the L² slice. -/
theorem pointField_eq_representative (p : C(K, LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a p)) (t : K) :
    pointField period p hp t =
      representative period (p t) (path_evaluation_smooth period p hp t) := by
  funext x
  apply Euler.SobolevPointEvaluation.pointEvaluation_eq
  · exact smoothField_continuous period _ (representative_smooth period _ _)
  · simpa only [sobolevPath_value] using representative_ae period (p t)
        (path_evaluation_smooth period p hp t)

/-- Every time slice is smooth in the spatial and angular variables. -/
theorem pointField_smooth (p : C(K, LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a p))
    (t : K) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (pointField period p hp t) x) := by
  rw [pointField_eq_representative]
  exact representative_smooth period _ _ x

/-- The reconstructed field represents the original, rather than a separate chosen solution. -/
theorem pointField_ae (p : C(K, LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a p)) (t : K) :
    (p t : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] pointField period p hp t := by
  rw [pointField_eq_representative]
  exact representative_ae period _ _

section Derivative

variable (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T, LiftL2 period))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd in
/-- The time equation holds in each Sobolev space `H^q`, by injectivity of its L² inclusion. -/
theorem sobolevPath_hasDerivWithinAt (q : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (sobolevPath period q p hp))
      (sobolevPath period q f hf t) (Icc (0 : ℝ) T) t := by
  apply hasDerivWithinAt_of_injective_map (valueOperator period q) (value_injective period)
    T hT (sobolevPath period q p hp) (sobolevPath period q f hf)
  intro r hr
  have hdr := (hd ⟨r,hr.1.le,hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  convert hdr using 1
  · funext s
    exact sobolevPath_value period q p hp (projIcc 0 T hT s)
  · change value period (sobolevPath period q f hf (projIcc 0 T hT r)) = f ⟨r,hr.1.le,hr.2.le⟩
    rw [sobolevPath_value,projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩]

include hd in
/-- The pointwise PDE time derivative holds within the closed interval at every cylinder point. -/
theorem pointField_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    HasDerivWithinAt (fun s ↦ pointField period p hp (projIcc 0 T hT s) x)
      (pointField period f hf t x) (Icc (0 : ℝ) T) t := by
  have h :=
    (Euler.SobolevPointEvaluation.pointEvaluation period x).hasFDerivAt.comp_hasDerivWithinAt
    (t : ℝ) (sobolevPath_hasDerivWithinAt period T hT p f hp hf hd 3 t)
  exact h

end Derivative

end Euler.CylinderSmoothOrbit
