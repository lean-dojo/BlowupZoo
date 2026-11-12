/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Viscosity.Cauchy

/-!
# Closed constraints under uniform Sobolev limits

The limit correction in §3.6 must keep the properties of the viscous approximations. This
file shows that uniform norm bounds, a prescribed zero trace at a fixed time, and the
lifted divergence constraint `div_D e = 0` all pass to limits in the uniform Sobolev
path norm.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevPathLimits

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Sobolev restriction is contractive for the uniform time-path norm. -/
theorem restrict_path_norm {s q : ℕ} (hq : q ≤ s) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s)) :
    ‖(restrictOperator period hq).compLeftContinuous ℝ (Icc (0 : ℝ) T) u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  exact (restrictOperator_bound period hq (u t)).trans (u.norm_coe_le_norm t)

/-- Uniform state bounds persist at the strong Sobolev limit. -/
theorem limit_norm_bound {q : ℕ} (T R : ℝ)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period q)) (v : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (h : Filter.Tendsto u Filter.atTop (𝓝 v)) (hu : ∀ n, ‖u n‖ ≤ R) : ‖v‖ ≤ R := by
  have hh : Filter.Tendsto (fun n ↦ ‖u n‖) Filter.atTop (𝓝 ‖v‖) :=
    (continuous_norm.tendsto v).comp h
  exact le_of_tendsto hh (Filter.Eventually.of_forall hu)

/-- A fixed zero trace is preserved by uniform Sobolev convergence. -/
theorem limit_zero_trace {q : ℕ} (T : ℝ) (t : Icc (0 : ℝ) T)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period q)) (v : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (h : Filter.Tendsto u Filter.atTop (𝓝 v)) (hu : ∀ n, u n t = 0) : v t = 0 := by
  have hv := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp h
  have hz : Filter.Tendsto (fun n ↦ u n t) Filter.atTop (𝓝 (0 : SobolevSpace period q)) :=
    tendsto_const_nhds.congr (fun n ↦ (hu n).symm)
  exact tendsto_nhds_unique hv hz

/-- The lifted divergence constraint is closed under uniform Sobolev convergence. -/
theorem limit_divergenceFree {q : ℕ} (T : ℝ) (κ : ℝ) (m : ℝ^3)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period q)) (v : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (h : Filter.Tendsto u Filter.atTop (𝓝 v))
    (hu : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period κ m) (t : Icc (0 : ℝ) T) :
    value period (v t) ∈ divergenceFreeSpace period κ m := by
  have hv := (valueOperator period q).continuous.tendsto (v t) |>.comp
    (((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp h)
  exact (Submodule.isClosed_orthogonal (gradientSpace period κ m)).mem_of_tendsto hv
    (Filter.Eventually.of_forall (fun n ↦ hu n t))

end Euler.SobolevPathLimits
