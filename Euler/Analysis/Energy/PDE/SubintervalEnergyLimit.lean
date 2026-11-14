/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Subinterval.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Splitting the energy integral on a subinterval

On any time subinterval, the integral of a sum of three products of continuous weighted paths
splits into the three separate integrals. This is the bookkeeping step of the finite-Sobolev
PDE energy passage.

## Main results

* `integral_eq_three_subinterval_paths`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.PDESubintervalEnergyLimit

open MeasureTheory Set Real InnerProductSpace Euler.VolterraConvolution
open scoped Topology

/-- On a subinterval, the integral of a sum of three products of continuous paths is the sum
of the three integrals. -/
theorem integral_eq_three_subinterval_paths (T : ℝ) (hT : 0 ≤ T) (s t : ℝ) (hst : s ≤ t)
    (a b c X Y Z : C(Icc (0 : ℝ) T, ℝ)) (f : ℝ → ℝ)
    (hf : ∀ r ∈ Icc s t, f r = extendPath T hT a r * extendPath T hT X r +
      extendPath T hT b r * extendPath T hT Y r + extendPath T hT c r * extendPath T hT Z r) :
    (∫ r in s..t, f r) =
      (∫ r in s..t, extendPath T hT a r * extendPath T hT X r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT Y r) +
      ∫ r in s..t, extendPath T hT c r * extendPath T hT Z r := by
  have ha :=
      ((extendPath_continuous T hT a).mul (extendPath_continuous T hT X)).intervalIntegrable
      (μ := volume) s t
  have hb :=
      ((extendPath_continuous T hT b).mul (extendPath_continuous T hT Y)).intervalIntegrable
      (μ := volume) s t
  have hc :=
      ((extendPath_continuous T hT c).mul (extendPath_continuous T hT Z)).intervalIntegrable
      (μ := volume) s t
  change IntervalIntegrable (fun r ↦ extendPath T hT a r * extendPath T hT X r) volume s t at ha
  change IntervalIntegrable (fun r ↦ extendPath T hT b r * extendPath T hT Y r) volume s t at hb
  change IntervalIntegrable (fun r ↦ extendPath T hT c r * extendPath T hT Z r) volume s t at hc
  rw [← intervalIntegral.integral_add ha hb, ← intervalIntegral.integral_add (ha.add hb) hc]
  apply intervalIntegral.integral_congr
  intro r hr
  exact hf r (by simpa only [uIcc_of_le hst] using hr)

variable (period : ℝ) [Fact (0 < period)]

end Euler.PDESubintervalEnergyLimit
