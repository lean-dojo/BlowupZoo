/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Heat.Generator
import Mathlib.Analysis.SpecificLimits.Basic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The viscous term vanishes in the limit

In §3.6 the viscous term satisfies `ν_l Δe^{ν_l} → 0` in `L^∞([0, S]; H^j)`. For
a fixed viscosity sequence `ν_n ∈ (0, 1]` tending to zero, the viscous defect is
`ν_n Δ u_n`. For a family bounded uniformly in Sobolev norm, the defect is at most
`4 ν_n` times the bound, so it tends to zero uniformly.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.ViscosityDefect

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevHeatGenerator
open scoped Topology

/-- A concrete strictly positive sequence of viscosities tending to zero. -/
def viscositySequence (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Each concrete approximation viscosity is strictly positive. -/
theorem viscositySequence_pos (n : ℕ) : 0 < viscositySequence n := by cas

/-- Each concrete approximation viscosity lies in the fixed unit interval. -/
theorem viscositySequence_le_one (n : ℕ) : viscositySequence n ≤ 1 := by
  unfold viscositySequence
  apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  linarith

/-- The chosen viscosity sequence converges to zero. -/
theorem viscositySequence_tendsto : Filter.Tendsto viscositySequence Filter.atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable (period : ℝ) [Fact (0 < period)]

/-- The viscosity times the spatial Laplacian, as a continuous L² time path. -/
@[expose] def viscousDefect {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period q)) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  ν • (laplacianEvaluation period q hq).compLeftContinuous ℝ (Icc (0 : ℝ) T) e

/-- The viscous PDE term is uniformly bounded by the complete Sobolev path norm. -/
private theorem viscousDefect_bound {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    ‖viscousDefect period hq ν T e‖ ≤ 4 * |ν| * ‖e‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 4 * |ν| * ‖e‖)).mpr
  intro t
  change ‖ν • laplacianEvaluation period q hq (e t)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |ν| * (4 * ‖e t‖) :=
        mul_le_mul_of_nonneg_left (laplacianEvaluation_bound period hq (e t)) (abs_nonneg ν)
    _ ≤ |ν| * (4 * ‖e‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e.norm_coe_le_norm t) (by norm_num))
        (abs_nonneg ν)
    _ = _ := by ring

/-- Every uniformly bounded Sobolev approximation family has a uniformly vanishing viscous PDE
defect. -/
theorem viscousDefect_tendsto_zero {q : ℕ} (hq : 2 ≤ q) (T M : ℝ)
    (e : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period q)) (he : ∀ n, ‖e n‖ ≤ M) :
    Filter.Tendsto (fun n ↦ viscousDefect period hq (viscositySequence n) T (e n)) Filter.atTop
      (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (show Filter.Tendsto (fun n ↦ 4 * viscositySequence n * M) Filter.atTop (𝓝 0) from by
      simpa only [mul_zero, zero_mul] using (viscositySequence_tendsto.const_mul 4).mul_const M)
  have h := viscousDefect_bound period hq (viscositySequence n) T (e n)
  rw [abs_of_pos (viscositySequence_pos n)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (he n)
    (mul_nonneg (by norm_num) (viscositySequence_pos n).le))

end Euler.ViscosityDefect
