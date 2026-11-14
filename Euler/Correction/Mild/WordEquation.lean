/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Volterra.FixedPoint

public import Euler.Correction.Mild.EquationBridge

/-!
# Differentiated equations for the viscous mild solution

For every derivative word `J` available at order `q`, the word derivative `∂^J e^ν` of the
viscous mild solution satisfies the differentiated equation in `L²`. This gives
`∂^λ ∂^J e^ν ∈ L²(I; H¹)` and `∂^λ ∂^J ∂ₜe^ν ∈ L²(I; H⁻¹)`, which justifies the energy
estimate of §3.6 through the `H⁻¹`-`H¹` pairing.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.MildWordEquation

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.SobolevHeatGenerator
  Euler.VolterraConvolution Euler.DuhamelDifferentiation Euler.MildEquationBridge
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Applying a bounded linear spatial map to a continuous Sobolev time path. -/
@[expose] def mapPath {p q : ℕ} (T : ℝ) (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) : C(Icc (0 : ℝ) T, SobolevSpace period p) :=
  ⟨fun t ↦ A (u t), A.continuous.comp u.continuous⟩

/-- Every bounded heat-commuting spatial map commutes with the Duhamel integral. -/
theorem map_duhamel {p q : ℕ} (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (hA : ∀ v u, A (heatOperator period q v u) = heatOperator period p v (A u))
    (ν T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    A (duhamel period ν T hT f t) = duhamel period ν T hT (mapPath period T A f) t := by
  unfold duhamel
  rw [← A.intervalIntegral_comp_comm
      ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  exact hA _ _

/-- Truncating a mild solution gives the mild solution one Sobolev order lower, with the truncated
datum and the truncated source. -/
theorem truncate_mild {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1 + 1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1 + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1 + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period (q + 1) ν hν r (extendPath T hT f (t.val - r)))
    (t : Icc (0 : ℝ) T) :
    truncateOperator period (q + 1) (u t) =
      heatOperator period (q + 1) (2 * ν * t.val).toNNReal (truncateOperator period (q + 1) u₀) +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (mapPath period T (truncateOperator period q) f) (t.val - r)) := by
  have hinj : Function.Injective (truncateOperator period q) := fun x y h ↦
    value_injective period
      (show value period x = value period y from congrArg (value period (q := q)) h)
  have h1 : truncateOperator period (q + 1) (u t) =
      heatOperator period (q + 1) (2 * ν * t.val).toNNReal (truncateOperator period (q + 1) u₀) +
        duhamel period ν T hT f t.val := by
    rw [hsol t, map_add, truncate_heatOperator, truncate_mild_integral]
  have h2 : truncateOperator period q
      (heatOperator period (q + 1) (2 * ν * t.val).toNNReal (truncateOperator period (q + 1) u₀) +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (mapPath period T (truncateOperator period q) f) (t.val - r))) =
      heatOperator period q (2 * ν * t.val).toNNReal
          (truncateOperator period q (truncateOperator period (q + 1) u₀)) +
        duhamel period ν T hT (mapPath period T (truncateOperator period q) f) t.val := by
    rw [map_add]
    exact congrArg (fun x ↦ heatOperator period q (2 * ν * t.val).toNNReal
        (truncateOperator period q (truncateOperator period (q + 1) u₀)) + x)
      (truncate_mild_integral period ν hν T hT (mapPath period T (truncateOperator period q) f) t)
  apply hinj
  calc truncateOperator period q (truncateOperator period (q + 1) (u t))
      = truncateOperator period q (heatOperator period (q + 1) (2 * ν * t.val).toNNReal
          (truncateOperator period (q + 1) u₀)) +
        truncateOperator period q (duhamel period ν T hT f t.val) :=
      (congrArg (truncateOperator period q) h1).trans (map_add _ _ _)
    _ = heatOperator period q (2 * ν * t.val).toNNReal
          (truncateOperator period q (truncateOperator period (q + 1) u₀)) +
        duhamel period ν T hT (mapPath period T (truncateOperator period q) f) t.val :=
      congrArg (fun x ↦ heatOperator period q (2 * ν * t.val).toNNReal
          (truncateOperator period q (truncateOperator period (q + 1) u₀)) + x)
        (map_duhamel period (truncateOperator period q)
          (fun v x ↦ truncate_heatOperator period v x) ν T hT f t.val)
    _ = _ := h2.symm

/-- The gained-kernel mild formula implies the ordinary Duhamel formula at the lower Sobolev order.
-/
private theorem viscous_mild_truncated_formula {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) ↦ F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : Icc (0 : ℝ) T) :
    truncateOperator period q (u t) = heatFlow period q ν t.val (truncateOperator period q u₀) +
      duhamel period ν T hT (pathNonlinearity T F hF u) t.val := by
  let f := pathNonlinearity T F hF u
  have hc := truncate_mild_integral period ν hν T hT f t
  rw [hsol t, map_add, truncate_heatOperator]
  change heatFlow period q ν t.val (truncateOperator period q u₀) +
    truncateOperator period q (∫ r in (0 : ℝ)..t.val,
      heatKernel period q ν hν r (extendPath T hT f (t.val - r))) = _
  rw [hc]

/-- Any bounded heat-commuting derivative block of the constructed mild solution satisfies its L²
evolution. -/
theorem viscous_mild_block_hasDerivAt {p q : ℕ} (hp : 2 ≤ p)
    (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (hA : ∀ v u, A (heatOperator period q v u) = heatOperator period p v (A u))
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T) (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) ↦ F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ value period (A (truncateOperator period q (extendPath T hT u r))))
      (ν •
          laplacianEvaluation period p hp
          (A (truncateOperator period q (u ⟨t, ht.1.le, ht.2.le⟩))) +
        value period (A (F ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩)))) t := by
  let f := pathNonlinearity T F hF u
  let v := mapPath period T (A.comp (truncateOperator period q)) u
  have hv : ∀ s : Icc (0 : ℝ) T, v s =
      heatFlow period p ν s.val (A (truncateOperator period q u₀)) +
      duhamel period ν T hT (mapPath period T A f) s.val := by
    intro s
    change A (truncateOperator period q (u s)) = _
    rw [viscous_mild_truncated_formula period ν hν T hT u₀ F hF u hsol s, map_add,
        map_duhamel period A hA]
    congr 1
    exact hA _ _
  exact ordinary_mild_hasDerivAt period hp ν hν T hT (A (truncateOperator period q u₀))
    (mapPath period T A f) v hv t ht

end Euler.MildWordEquation
