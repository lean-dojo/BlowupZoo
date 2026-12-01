/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.HigherOrder
import Mathlib.Analysis.Calculus.Deriv.Slope
import CAS.ExactTactic

/-!
# Right-endpoint trace of the derivative weight

For an arbitrary profile with a simple zero at the right endpoint, the numerator
of (4.37) cancels that zero. Its left trace is `2/(L² s)`, where `s` is the
nonzero left slope.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, equation (4.37).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DeGregorio.LinearStability

/-- A nonzero left slope determines the finite right trace of the derivative
weight, although its totalized value at the endpoint is zero. -/
theorem tendsto_derivativeEnergyWeight_left
    {f : ℝ → ℝ} {L s : ℝ}
    (hL : L ≠ 0) (hs : s ≠ 0) (hfL : f L = 0)
    (hf : HasDerivWithinAt f s (Iio L) L) :
    Tendsto (derivativeEnergyWeight L f) (𝓝[<] L) (𝓝 (2 / (L ^ 2 * s))) := by
  have hquot : Tendsto (fun x ↦ f x / (x - L)) (𝓝[<] L) (𝓝 s) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : L ∉ Iio L)).mp hf
    apply ht.congr'
    exact Eventually.of_forall fun x ↦ by rw [slope_def_field, hfL, sub_zero]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] L) (𝓝 L) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x : ℝ ↦ (x + L) / (L ^ 2 * x))
      (𝓝[<] L) (𝓝 ((L + L) / (L ^ 2 * L))) :=
    (hid.add_const L).div (tendsto_const_nhds.mul hid)
      (mul_ne_zero (pow_ne_zero _ hL) hL)
  have hlimit := hnum.div hquot hs
  have hvalue : (L + L) / (L ^ 2 * L) / s = 2 / (L ^ 2 * s) := by cas
  rw [hvalue] at hlimit
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_ne_nhds hL).filter_mono nhdsWithin_le_nhds] with x hx hx0
  have hxL : x - L ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx)
  by_cases hfx : f x = 0
  · simp [derivativeEnergyWeight, hfx]
  · unfold derivativeEnergyWeight
    cas

end DeGregorio.LinearStability
