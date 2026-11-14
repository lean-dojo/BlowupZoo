/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local

public import Euler.Comparator.Truncation.EnergyTruncation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Time dependence of the radial truncation

The radial average and the potential truncation of a jointly smooth family `v(x, t)` are jointly
smooth. A solution in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` is smooth only on
`ℝ³ × [0, ∞)`, but its pullback `v(x, t²)` is smooth on all of `ℝ³ × ℝ`. Pulling the truncated
square-time family back along the square root recovers the truncation at each time, with spatial
jets continuous in time, as `SmoothTimeField` requires.
`Euler.Comparator.Recovery.TruncationFamily` builds the truncation family this way, with the
square root `Euler.ComparatorBridge.unitSqrtTime` of `[0, 1]`.

## Main results

* `Euler.ComparatorBridge.radialAverage_family_smooth`
* `Euler.ComparatorBridge.potentialTruncation_family_smooth`
* `Euler.ComparatorBridge.nonnegative_time_square_smooth`: a field smooth on `ℝ³ × [0, ∞)` has a
  smooth pullback by `t ↦ t²`
* `Euler.ComparatorBridge.potentialTruncation_square_family_smooth`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

open Set MeasureTheory Filter EulerVectorCalculus
open scoped ContDiff Topology

namespace Euler.ComparatorBridge

/-- Radial integration preserves joint smoothness with an auxiliary parameter. -/
private theorem radialAverage_family_smooth (v : ℝ^3 × ℝ → ℝ^3)
    (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦ radialAverage (fun y ↦ v (y, xt.2)) xt.1) := by
  let F : (ℝ^3 × ℝ) × ℝ → ℝ^3 := fun p ↦ p.2 • v (p.2 • p.1.1, p.1.2)
  have hF : ContDiff ℝ ∞ F := by fun_prop
  exact PDE.Analysis.contDiff_intervalIntegral hF 0 1

/-- The radial vector potential is jointly smooth in space and the parameter. -/
private theorem radialPotential_family_smooth (v : ℝ^3 × ℝ → ℝ^3)
    (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦ radialPotential (fun y ↦ v (y, xt.2)) i xt.1) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ x j) :=
    (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).contDiff
  have hb := radialAverage_family_smooth v hv
  exact ((hc _).comp contDiff_fst |>.mul ((hc _).comp hb)).sub
    ((hc _).comp contDiff_fst |>.mul ((hc _).comp hb))

/-- Spatial derivatives of a smooth joint family are jointly smooth. -/
private theorem spatial_fderiv_family_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ^3 × ℝ → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦ fderiv ℝ (fun y ↦ f (y, xt.2)) xt.1) := by fun_prop

/-- Curl, applied in the spatial variables only, preserves joint smoothness. -/
private theorem curl_family_smooth (ψ : Fin 3 → ℝ^3 × ℝ → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦ curl (fun i y ↦ ψ i (y, xt.2)) xt.1) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact ((spatial_fderiv_family_smooth (ψ (i + 2)) (hψ _)).clm_apply
    (contDiff_const (c := EuclideanSpace.single (i + 1) (1 : ℝ)))).sub
    ((spatial_fderiv_family_smooth (ψ (i + 1)) (hψ _)).clm_apply
      (contDiff_const (c := EuclideanSpace.single (i + 2) (1 : ℝ))))

/-- A fixed smooth cutoff gives a jointly smooth family of solenoidal truncations. -/
private theorem potentialTruncation_family_smooth (v : ℝ^3 × ℝ → ℝ^3)
    (hv : ContDiff ℝ ∞ v) (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦ potentialTruncation (fun y ↦ v (y, xt.2)) χ xt.1) := by
  apply curl_family_smooth (fun i xt ↦ χ xt.1 * radialPotential (fun y ↦ v (y, xt.2)) i xt.1)
  intro i
  exact (hχ.comp contDiff_fst).mul (radialPotential_family_smooth v hv i)

/-- Squaring the time parameter turns smoothness on the closed half-space into
global smoothness, including at time zero. -/
private theorem nonnegative_time_square_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ^3 × ℝ → E) (hv : ContDiffOn ℝ ∞ v (univ ×ˢ Ici 0)) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦ v (xt.1, xt.2 ^ 2)) := by
  apply contDiffOn_univ.mp
  apply hv.comp (contDiff_fst.prodMk (contDiff_snd.pow 2)).contDiffOn
  intro xt _
  exact ⟨mem_univ _, show 0 ≤ xt.2 ^ 2 from sq_nonneg _⟩

/-- The radial truncation of a Comparator-smooth field has a globally smooth
square-time parametrization. -/
theorem potentialTruncation_square_family_smooth (v : ℝ^3 × ℝ → ℝ^3)
    (hv : ContDiffOn ℝ ∞ v (univ ×ˢ Ici 0))
    (χ : ℝ^3 → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun xt : ℝ^3 × ℝ ↦
      potentialTruncation (fun y ↦ v (y, xt.2 ^ 2)) χ xt.1) :=
  potentialTruncation_family_smooth _ (nonnegative_time_square_smooth v hv) χ hχ

end Euler.ComparatorBridge
