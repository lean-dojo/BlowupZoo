/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Quadrature.Gaussian.HermiteRule
public import CAS.Numerics.Json
public import CAS.Numerics.Tactic
public import CAS.Numerics.VectorLookup
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The radial quadrature rule of the ball pairings

`radialRule` is a `HermiteRule 32` on `[-1, 1]`. Its nodes are the Gauss-Legendre nodes of
order 32 rounded to the grid `2 ^ (-96)`, and its value and slope weights are the exact rational
solution of the 64 moment equations, so it integrates every polynomial of degree below 64
exactly (`radialRule_valid`). The table `Data/RadialRule/rule.json` holds the exact rationals and
is written by `Computation/Ball/hermite-rule.py`.

Since the nodes lie within `2 ^ (-97)` of the Gauss nodes, the slope weights are small:
`∑ |vᵢ| ≤ 10 ^ (-29)` (`radialRule_slopeMass_le`), and the remainder constant
`∫₋₁¹ ∏ (x - ξᵢ)²` is at most `17 · 10 ^ (-20)` (`radialRule_nodalSquareIntegral_le`), against
`1.69 · 10 ^ (-19)` for the exact Gauss nodes. All value weights are positive.

The 24 equal panels of `[0, 32]` of the compensation pairing `⟪ψ, Q ψ'⟫` were chosen with
`Computation/Ball/plan-ball-quadrature.py`: in float64, 24 is the largest number of panels that
any pair of modes needs for a Hermite remainder below `10⁻¹⁰` times the entry.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Continuum

/-- The nodes of the radial rule. -/
def radialRuleNodes : Array ℚ :=
  json_data% (include_str "Data/RadialRule/rule.json") "node"

/-- The value weights of the radial rule. -/
def radialRuleWeights : Array ℚ :=
  json_data% (include_str "Data/RadialRule/rule.json") "weight"

/-- The slope weights of the radial rule. -/
def radialRuleSlopes : Array ℚ :=
  json_data% (include_str "Data/RadialRule/rule.json") "slope"

/-- The 32-point rational Hermite rule of the radial quadrature on the ball. -/
def radialRule : HermiteRule 32 where
  node i := radialRuleNodes.getD i 0
  weight i := radialRuleWeights.getD i 0
  slope i := radialRuleSlopes.getD i 0

/-- The radial rule integrates every polynomial of degree below 64 exactly and has strictly
increasing nodes in `[-1, 1]`. -/
theorem radialRule_valid : radialRule.Valid := by
  cega [fast]

/-- The slope weights of the radial rule have absolute sum at most `10 ^ (-29)`. -/
theorem radialRule_slopeMass_le : radialRule.slopeMass ≤ 1 / 10 ^ 29 := by
  cega [fast]

/-- The remainder constant of the radial rule: `∫₋₁¹ ∏ (x - ξᵢ)² ≤ 17 · 10 ^ (-20)`. -/
theorem radialRule_nodalSquareIntegral_le :
    radialRule.nodalSquareIntegral ≤ 17 / 10 ^ 20 := by
  cega [fast]

/-- The value weights of the radial rule are positive. -/
theorem radialRule_weight_pos : ∀ i, 0 < radialRule.weight i := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
