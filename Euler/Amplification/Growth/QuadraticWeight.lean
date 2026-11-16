/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic horizon bound for the Liouville weight

The fourth-root substitution introduces the factor `√(1 + ε⁴t⁴)` into physical
norm estimates. Under the existing parameter range this costs only `Θ²`.
-/

public section

namespace Euler.PacketGrowth

open Real

/-- The square of the Liouville weight has only a quadratic horizon loss. -/
theorem sqrt_flux_le_quadratic {ε Θ t : ℝ}
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ht : 0 ≤ t) (htΘ : t ≤ Θ) :
    √(1 + (ε ^ 2 * t ^ 2) ^ 2) ≤ (17 / 16 : ℝ) * Θ ^ 2 := by
  have ht4 : t ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ ht htΘ 4
  have hΘ4 : 1 ≤ Θ ^ 4 := one_le_pow₀ hΘ
  have hε4 : ε ^ 4 ≤ 1 / 256 :=
    (pow_le_pow_left₀ hε hεsmall 4).trans (by norm_num)
  have hprod : ε ^ 4 * t ^ 4 ≤ 1 / 256 * Θ ^ 4 :=
    mul_le_mul hε4 ht4 (by positivity) (by norm_num)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have halg : (ε ^ 2 * t ^ 2) ^ 2 = ε ^ 4 * t ^ 4 := by ring
  nlinarith

end Euler.PacketGrowth
