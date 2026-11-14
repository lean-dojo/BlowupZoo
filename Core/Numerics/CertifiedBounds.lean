/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import FloatLib.Numerics.Automation.Interval

/-!
# Certified constants for the chart, pulse, and Euler growth estimates

We check six numerical constants of OpenAI's NavierStokesAndEuler proofs: the reduction
integral of the Euler proof and the chart, pulse and exterior constants of the Navier–Stokes
proof. The Euler and chart bounds are proved by FloatLib's `interval` tactic
(https://github.com/lean-dojo/FloatLib), which encloses each side with certified elementary
functions on a grid of dyadic endpoints and checks the strict comparison in the kernel; the chart
bound needs Taylor degree 32 for its twelve digits. The pulse and exterior bounds are `cega`
certificates of SymLean (https://github.com/Robertboy18/SymLean). The six public bounds state the
certified rational constants directly.
-/

public section

namespace Core.CertifiedBounds

/-- The integral of `(256/257) / cosh(√2 t)^2` over `0 ≤ t ≤ 1` exceeds
`0.6257391613`. Euler's reduction-of-order integrand dominates this comparison for
`0 < ε ≤ 1/4`. -/
theorem euler_reduction_integral_lower :
    (6257391613 / 10000000000 : ℝ) <
      (256 / 257) * Real.tanh (Real.sqrt 2) / Real.sqrt 2 := by
  interval

/-- The chart logarithm ratio lies in `(0.562471372415, 0.562471372417)`. -/
theorem chart_log_ratio_mem_Ioo :
    Real.log (4 - Real.sqrt 2) / Real.log (4 + Real.sqrt 2) ∈
      Set.Ioo (562471372415 / 1000000000000 : ℝ) (562471372417 / 1000000000000) := by
  constructor <;> interval (degree := 32)

/-- The pulse energy debt is within `1.3 · 10⁻¹²` of its upper limit `1/4`. -/
theorem pulse_energy_debt_lower :
    (2499999999987 / 10000000000000 : ℝ) < (1 - Real.exp (-26)) / 4 := by cega

/-- Integrating the exact pulse ramp over `[1/50, 10]` gives a lower bound
of `0.24504923279`. -/
theorem pulse_integral_lower :
    (24504923279 / 100000000000 : ℝ) <
      (5101 / 20000) * Real.exp (-1 / 25) - (1102901 / 20000) * Real.exp (-20) := by cega

/-- Treating the initial ramp separately from its affine continuation gives
`1/4 - (103/20000) e^{-1/25} < 0.24505193439`. -/
theorem pulse_integral_upper :
    (1 / 4 : ℝ) - (103 / 20000) * Real.exp (-1 / 25) < 24505193439 / 100000000000 := by cega

/-- The exterior heat radius factor satisfies `e^{1/5} < 1.22140275817`. -/
theorem exterior_exp_upper :
    Real.exp (1 / 5 : ℝ) < 122140275817 / 100000000000 := by cega

end Core.CertifiedBounds
