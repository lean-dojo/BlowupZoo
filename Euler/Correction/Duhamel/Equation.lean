/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Duhamel.Differentiation

/-!
# The Duhamel integral solves the heat equation

The Duhamel integral is differentiable in `L²` and solves `w' = ν Δ w + f`. Adding the free
heat flow gives the inhomogeneous heat equation for the mild candidate used in §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.DuhamelDifferentiation

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeatGenerator
  Euler.VolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The Sobolev Duhamel integral is differentiable in L² and solves w′=νΔw+f. -/
private theorem duhamel_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ value period (duhamel period ν T hT f r))
      (ν • laplacianEvaluation period q hq (duhamel period ν T hT f t) +
        value period (extendPath T hT f t)) t := by
  rw [duhamel_eq_semigroup period hν.le]
  exact (sobolevHeatSemigroup period q ν).hasDerivAt_map_duhamel (l2HeatSemigroup period ν)
    (valueOperator period q) (ν • laplacianEvaluation period q hq) (fun _ _ ↦ rfl)
    (l2HeatSemigroup_hasGeneratorAt period hq hν.le) (extendPath_continuous T hT f) ht.1

/-- The free heat plus Duhamel candidate satisfies the inhomogeneous L² PDE. -/
theorem inhomogeneous_heat_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u₀ : SobolevSpace period q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ value period (heatFlow period q ν r u₀ + duhamel period ν T hT f r))
      (ν • laplacianEvaluation period q hq (heatFlow period q ν t u₀ + duhamel period ν T hT f t) +
        value period (extendPath T hT f t)) t := by
  have hh := heatFlow_value_hasDerivAt period hq ν hν u₀ t ht.1
  have hd := duhamel_value_hasDerivAt period hq ν hν T hT f t ht
  have h := hh.fun_add hd
  change HasDerivAt
      (fun r ↦ value period (heatFlow period q ν r u₀) +
      value period (duhamel period ν T hT f r)) _ t
  simpa only [map_add, smul_add, add_assoc] using h

end Euler.DuhamelDifferentiation
