/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Pressure.Regularity.JetIdentities
import Mathlib.Analysis.Calculus.FDeriv.Extend

public import Euler.Analysis.Cylinder.Heat.Equation
public import Euler.Analysis.Energy.Metric.HeatEnergy

/-!
# The heat generator is half the Laplacian

The cylinder heat operator transports strong Sobolev jets and commutes with the jet Laplacian. Its
generator is `Δ/2`, with a one-sided derivative at variance zero. The viscous heat evolution
`viscousCylinderHeat ν t`, at variance `2νt`, solves `u_t = ν Δ u`. `realCylinderHeat` clamps
negative variances to zero, so it is constant for `t ≤ 0`.

## Main definitions

* `cylinderHeatJet`: the strong Sobolev jet of a heated field, obtained by heating every coordinate
* `realCylinderHeat`: the real-time heat operator, with negative variances clamped to zero
* `viscousCylinderHeat`: heat evolution with viscosity `ν`, at variance `2νt`

## Main results

* `cylinderHeatJet_word`: heat acts on each derivative coordinate of a jet
* `cylinderHeatJet_laplacian`: heat commutes with the jet Laplacian
* `viscousCylinderHeat_equation`: the viscous heat evolution solves `u_t = ν Δ u` with the strong
  jet Laplacian

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GaussianCylinderHeat

open MeasureTheory Euler.LiftedGradientSpace Euler.SpatialSobolevInverse Euler.CylinderSobolev
  Euler.MetricHeatEnergy
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The strong Sobolev jet of a heated field, obtained by heating every coordinate. -/
def cylinderHeatJet {q : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection q f)
    (v : ℝ≥0) :
    SpatialJet period standardDirection q (cylinderHeat period v f) :=
  Euler.PressureJetIdentities.SpatialJet.map (cylinderHeat period v)
    (fun a f ↦ (cylinderHeat_translation period v a f).symm) J

/-- Heat acts on each derivative coordinate of a jet. -/
private theorem cylinderHeatJet_word {q n : ℕ} {f : LiftL2 period}
    (J : SpatialJet period standardDirection q f) (v : ℝ≥0) (w : Fin n → Fin 4) :
    (cylinderHeatJet period J v).word w = cylinderHeat period v (J.word w) :=
  Euler.PressureJetIdentities.SpatialJet.map_word J (cylinderHeat period v) _ w

/-- Heat commutes with the jet Laplacian. -/
theorem cylinderHeatJet_laplacian {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f)
    (v : ℝ≥0) :
    jetLaplacian period (cylinderHeatJet period J v) =
      cylinderHeat period v (jetLaplacian period J) := by
  simp only [jetLaplacian, cylinderHeatJet_word, map_sum]

/-- The real-time heat operator, with negative variances clamped to zero. -/
@[expose]
def realCylinderHeat (t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period := cylinderHeat period t.toNNReal

/-- The real-time heat operator is the heat product over the cylinder directions. -/
private theorem realCylinderHeat_apply (t : ℝ) (f : LiftL2 period) :
    realCylinderHeat period t f = realHeatList period cylinderDirections t f :=
  (realHeatList_eq_toNNReal period cylinderDirections t f).symm

/-- At positive variance the heat generator is half the Laplacian. -/
theorem realCylinderHeat_generator_pos {f : LiftL2 period}
    (J : SpatialJet period standardDirection 2 f)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ realCylinderHeat period s f)
      ((1/2 : ℝ) • realCylinderHeat period t (jetLaplacian period J)) t := by
  let df : Fin 4 → LiftL2 period := fun i ↦ J.word (fun _ : Fin 1 ↦ i)
  let ddf : Fin 4 → LiftL2 period := fun i ↦ J.word (fun _ : Fin 2 ↦ i)
  have hD (i : Fin 4) : HasDerivAt (lineOrbit period (standardDirection i) f) (df i) 0 := by
    have h := J.word_hasDerivAt (show 0 < 2 by omega) Fin.elim0 i
    have he : Fin.cons i Fin.elim0 = (fun _ : Fin 1 ↦ i) := by
      funext j
      fin_cases j
      rfl
    rw [he, SpatialJet.word_zero] at h
    exact h
  have hDD (i : Fin 4) : HasDerivAt (lineOrbit period (standardDirection i) (df i)) (ddf i) 0 := by
    have h := J.word_hasDerivAt (show 1 < 2 by omega) (fun _ : Fin 1 ↦ i) i
    have he : Fin.cons i (fun _ : Fin 1 ↦ i) = (fun _ : Fin 2 ↦ i) := by
      funext j
      fin_cases j <;> rfl
    rw [he] at h
    exact h
  have h := realHeatList_generator_pos period
    (List.ofFn (fun i : Fin 4 ↦ i)) standardDirection f df ddf
    (fun i _ ↦ hD i) (fun i _ ↦ hDD i) ht
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn, realCylinderHeat_apply,
    cylinderDirections, jetLaplacian, ddf] using h

/-- At variance zero the heat generator is half the Laplacian, as a right derivative. -/
theorem realCylinderHeat_generator_zero {f : LiftL2 period}
    (J : SpatialJet period standardDirection 2 f) :
    HasDerivWithinAt (fun s ↦ realCylinderHeat period s f)
      ((1/2 : ℝ) • jetLaplacian period J) (Set.Ici 0) 0 := by
  have hc : Continuous (fun t : ℝ ↦ realCylinderHeat period t (jetLaplacian period J)) :=
    (cylinderHeat_continuous period _).comp continuous_real_toNNReal
  have hlim : Filter.Tendsto
      (fun s ↦ (1/2 : ℝ) • realCylinderHeat period s (jetLaplacian period J))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1/2 : ℝ) • jetLaplacian period J)) := by
    have h := (hc.const_smul (1/2 : ℝ)).continuousAt (x := 0)
    simpa only [Pi.smul_def, realCylinderHeat, Real.toNNReal_zero, cylinderHeat_zero]
        using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
    (fun t ht ↦
        (realCylinderHeat_generator_pos period J ht).differentiableAt.differentiableWithinAt)
    (((cylinderHeat_continuous period f).comp
        continuous_real_toNNReal).continuousAt.continuousWithinAt)
    self_mem_nhdsWithin
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (realCylinderHeat_generator_pos period J ht).deriv.symm

/-- Heat evolution with viscosity `ν`, at variance `2νt`. -/
@[expose] def viscousCylinderHeat (ν t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period :=
  realCylinderHeat period (2*ν*t)

/-- The viscous heat evolution solves `u_t = ν Δ u` with the strong jet Laplacian. -/
theorem viscousCylinderHeat_equation {f : LiftL2 period}
    (J : SpatialJet period standardDirection 2 f)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun s ↦ viscousCylinderHeat period ν s f)
      (ν • jetLaplacian period (cylinderHeatJet period J (2*ν*t).toNNReal)) t := by
  have hp : 0 < 2*ν*t := by positivity
  have h := (realCylinderHeat_generator_pos period J hp).scomp t
    ((hasDerivAt_id t).const_mul (2*ν))
  simp only [mul_one] at h
  change HasDerivAt (fun s ↦ viscousCylinderHeat period ν s f)
    ((2*ν) • ((1/2 : ℝ) • realCylinderHeat period (2*ν*t) (jetLaplacian period J))) t at h
  rw [smul_smul, show (2*ν)*(1/2 : ℝ)=ν by ring] at h
  rw [cylinderHeatJet_laplacian]
  exact h

end Euler.GaussianCylinderHeat
