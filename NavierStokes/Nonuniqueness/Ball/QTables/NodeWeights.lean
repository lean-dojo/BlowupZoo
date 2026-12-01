/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CompensationNodeModes
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigMomentsFixed

/-!
# Node weights and weighted radial modes of the compensation pairing

The composite radial rule on `[0, 32]` with `24` panels weights the value at node `i` of a panel
by `h wᵢ`, `h = 2 / 3`, and the integrand of the compensation pairing carries the factor `x²`.
`nodeWeight p i` is `2 ^ 64 h wᵢ x²` rounded to the nearest integer, computed from
`x = 32 u / v` as `2 ^ 75 wᵢ u² / (3 v²)` (`abs_nodeWeight_sub_le`).

`rhoWeighted t m p i` is the radial mode `cos ((2m + 1) π x / 64)` (`t = 0`) or
`sin ((2m + 2) π x / 64)` (`t = 1`) at the node, times the node weight, on the grid `2 ^ (-72)`:
the product of `nodeWeight` and `compensationModeApprox 72` shifted by `64` bits and rounded.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis

/-- `2 ^ 64` times the weight `h wᵢ x²` of node `i` of panel `p`, rounded. -/
def nodeWeight (p i : ℕ) : ℕ :=
  (2 ^ 75 * (radialRuleWeights.getD i 0).num.toNat * radialNodeU p i ^ 2 +
      3 * (radialRuleWeights.getD i 0).den * radialNodeV i ^ 2 / 2) /
    (3 * (radialRuleWeights.getD i 0).den * radialNodeV i ^ 2)

/-- The node weight is within `1/2` of `2 ^ 64 h wᵢ x²`. -/
theorem abs_nodeWeight_sub_le {p : ℕ} (hp : p < 24) (i : Fin 32) :
    |(nodeWeight p i : ℝ) -
        2 ^ 64 * (32 / 24 / 2 * radialRule.weight i * radialRule.panelNode 0 32 24 p i ^ 2)| ≤
      1 / 2 := by
  obtain ⟨hnode, hv, -⟩ := radialNode_spec hp i
  set w : ℚ := radialRuleWeights.getD i 0 with hw
  have hwq : radialRule.weight i = w := rfl
  have hwpos : 0 < w := hwq ▸ radialRule_weight_pos i
  have hnum : 0 < w.num := Rat.num_pos.mpr hwpos
  set u := radialNodeU p i
  set v := radialNodeV i
  set D := 3 * w.den * v ^ 2 with hD
  have hDpos : 0 < D := by
    have := w.den_pos
    positivity
  have hround := abs_nat_div_round_sub_le (2 ^ 75 * w.num.toNat * u ^ 2) D hDpos
  have hcast : (nodeWeight p i : ℝ) = (((2 ^ 75 * w.num.toNat * u ^ 2 + D / 2) / D : ℕ) : ℚ) := by
    rw [Rat.cast_natCast]
    rfl
  have hval : (((2 ^ 75 * w.num.toNat * u ^ 2 : ℕ) : ℚ) / (D : ℚ) : ℝ) =
      2 ^ 64 * (32 / 24 / 2 * radialRule.weight i * radialRule.panelNode 0 32 24 p i ^ 2) := by
    have hx : radialRule.panelNode 0 32 24 p i = 32 * ((u : ℝ) / v) := by
      rw [hnode]
      ring
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    have hwR : (w : ℝ) = (w.num : ℝ) / w.den := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have hnumR : ((w.num.toNat : ℕ) : ℝ) = (w.num : ℝ) := by
      rw [show ((w.num.toNat : ℕ) : ℝ) = ((w.num.toNat : ℤ) : ℝ) by push_cast; rfl,
        Int.toNat_of_nonneg hnum.le]
    have hden : (0 : ℝ) < w.den := by exact_mod_cast w.den_pos
    rw [hx, hwq, hwR, hD]
    push_cast
    rw [hnumR]
    field_simp
    ring
  rw [hcast, ← hval]
  have h2 := (Rat.cast_le (K := ℝ)).mpr hround
  push_cast at h2 ⊢
  exact h2

/-- The radial mode of type `t` (`0`: `cos ((2m + 1) t)`, `1`: `sin ((2m + 2) t)`) at node `i` of
panel `p`, times the node weight, on the grid `2 ^ (-72)`. -/
def rhoWeighted (t m p i : ℕ) : ℤ :=
  roundShift 64 (nodeWeight p i * compensationModeApprox 72 (if t = 0 then 0 else 2) m
    (radialNodeU p i) (radialNodeV i))

end NavierStokes.Nonuniqueness.Ball
