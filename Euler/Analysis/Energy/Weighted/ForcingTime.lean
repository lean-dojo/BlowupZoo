/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Calculus.FamilyNormTime
import Euler.Analysis.Time.Lp.Multiplier

/-!
# Weighted forcing norms in L² time

Finite weighted sums of forcing norms as elements of the Bochner space `L²(0, T)`. They agree
almost everywhere with the pointwise family norms, converge strongly with the forcing fields,
and for continuous paths coincide with the pointwise path norm.

## Main definitions

* `scalarTimeMultiplier`, `weightedForcingTime`, `weightedForcingPath`

## Main results

* `weightedForcingTime_ae`, `weightedForcingTime_tendsto`, `weightedForcingTime_pathLp`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.WeightedForcingTime

open MeasureTheory Set Euler.TimeLp Euler.VolterraConvolution Euler.FamilyNormTime
  Euler.FiniteMetricEnergy
open scoped Topology

variable {A I H : Type*} [Fintype A] [Fintype I] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Multiplication by a continuous scalar time weight as a Bochner operator. -/
def scalarTimeMultiplier (T : ℝ) (hT : 0 ≤ T) (w : C(Icc (0 : ℝ) T, ℝ)) :
    TimeLp T ℝ →L[ℝ] TimeLp T ℝ :=
  timeMultiplier T hT (⟨fun t ↦ w t • ContinuousLinearMap.id ℝ ℝ,
    w.continuous.smul continuous_const⟩ : C(Icc (0 : ℝ) T, ℝ →L[ℝ] ℝ))

/-- The scalar multiplier has its weighted representative. -/
private theorem scalarTimeMultiplier_ae (T : ℝ) (hT : 0 ≤ T) (w : C(Icc (0 : ℝ) T, ℝ))
    (u : TimeLp T ℝ) :
    (scalarTimeMultiplier T hT w u : ℝ → ℝ) =ᵐ[timeMeasure T] fun t ↦
    extendPath T hT w t * u t := by
  exact timeMultiplier_ae T hT
    (⟨fun t ↦ w t • ContinuousLinearMap.id ℝ ℝ, w.continuous.smul continuous_const⟩ :
      C(Icc (0 : ℝ) T, ℝ →L[ℝ] ℝ)) u

/-- The finite weighted sum of forcing norms represented in L² time. -/
def weightedForcingTime (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → TimeLp T (I → H)) : TimeLp T ℝ :=
  ∑ i, scalarTimeMultiplier T hT (w i) (familyNormTime T (F i))

/-- The Bochner forcing sum is the finite weighted family norm almost everywhere. -/
theorem weightedForcingTime_ae (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → TimeLp T (I → H)) :
    (weightedForcingTime T hT w F : ℝ → ℝ) =ᵐ[timeMeasure T]
      fun t ↦ ∑ i, extendPath T hT (w i) t * familyNorm (F i t) := by
  have hsingle (i : A) :
      (scalarTimeMultiplier T hT (w i) (familyNormTime T (F i)) : ℝ → ℝ) =ᵐ[timeMeasure T]
        fun t ↦ extendPath T hT (w i) t * familyNorm (F i t) := by
    filter_upwards [scalarTimeMultiplier_ae T hT (w i) (familyNormTime T (F i)),
          familyNormTime_ae T (F i)]
      with t h1 h2
    rw [h1, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset A)
    (fun i ↦ scalarTimeMultiplier T hT (w i) (familyNormTime T (F i))), ae_all_iff.mpr hsingle]
    with t ht hh
  rw [weightedForcingTime, ht]
  exact Finset.sum_congr rfl (fun i _ ↦ hh i)

/-- Finite weighted forcing sums converge strongly with the L² forcing fields. -/
theorem weightedForcingTime_tendsto (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : ℕ → A → TimeLp T (I → H)) (f : A → TimeLp T (I → H))
    (hF : ∀ i, Filter.Tendsto (fun n ↦ F n i) Filter.atTop (𝓝 (f i))) :
    Filter.Tendsto (fun n ↦ weightedForcingTime T hT w (F n)) Filter.atTop
      (𝓝 (weightedForcingTime T hT w f)) := by
  exact tendsto_finsetSum Finset.univ (fun i _ ↦
    (scalarTimeMultiplier T hT (w i)).continuous.continuousAt.tendsto.comp
      (familyNormTime_tendsto T (fun n ↦ F n i) (f i) (hF i)))

/-- The weighted forcing norm along continuous time paths. -/
@[expose] def weightedForcingPath (T : ℝ) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → C(Icc (0 : ℝ) T, I → H)) : C(Icc (0 : ℝ) T, ℝ) :=
  ∑ i, w i * ⟨fun t ↦ familyNorm (F i t), familyNorm_lipschitz.continuous.comp (F i).continuous⟩

/-- The bundled weighted forcing path evaluates to its finite norm sum. -/
theorem weightedForcingPath_apply (T : ℝ) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → C(Icc (0 : ℝ) T, I → H)) (t : Icc (0 : ℝ) T) :
    weightedForcingPath T w F t = ∑ i, w i t * familyNorm (F i t) := by
  simp only [weightedForcingPath, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
        ContinuousMap.coe_mk]

/-- For continuous forcing paths the Bochner weighted norm is the path norm. -/
theorem weightedForcingTime_pathLp (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → C(Icc (0 : ℝ) T, I → H)) :
    weightedForcingTime T hT w (fun i ↦ pathLp T hT (F i)) =
      pathLp T hT (weightedForcingPath T w F) := by
  apply Lp.ext
  filter_upwards [weightedForcingTime_ae T hT w (fun i ↦ pathLp T hT (F i)),
    ae_all_iff.mpr (fun i ↦ pathLp_ae T hT (F i)), pathLp_ae T hT (weightedForcingPath T w F)]
    with t h1 h2 h3
  rw [h1, h3]
  change (∑ i, extendPath T hT (w i) t * familyNorm (pathLp T hT (F i) t)) =
    weightedForcingPath T w F (projIcc 0 T hT t)
  rw [weightedForcingPath_apply]
  exact Finset.sum_congr rfl
      (fun i _ ↦ congrArg (fun x ↦ extendPath T hT (w i) t * familyNorm x) (h2 i))

end Euler.WeightedForcingTime
