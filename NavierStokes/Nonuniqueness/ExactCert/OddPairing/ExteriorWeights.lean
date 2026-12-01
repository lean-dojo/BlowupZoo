/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothAll
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothWeights
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008

/-!
# The weights of the rule off the ball that ends at the node 1238, between stored integers

## Motivation

The norms off the ball for (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) are sums
over the 8032 nodes of the period with the weights of the interval from `1238 π / 4016` to
`π / 2`: the ball of radius `22 tan (1238 π / 4016)` lies in the ball of radius `32`
(`tan_exteriorNode_le`, `ExteriorSums.lean`; the radius is about `31.9959` in floating point),
and its edge is a node of the mesh `2008`. The weights have both signs. Between which integers
over one denominator does each of them lie?

## The idea

The weight of the node `j` is `(1/N) ((a₂ - a₁) π / (2N) + S(m₂ π / N) - S(m₁ π / N))` with
`N = 4016`, `a₁ = 1238`, `a₂ = 2008` and the points `m_i ≡ a_i - j` modulo `8032`
(`intervalPeriodWeight_nodes`). The two sawtooth sums are read from the stored row
`sawtoothRow`, whose 8032 numbers the kernel has tested, so the weight lies between
`intervalWeightLow` and `intervalWeightUp` of the two stored numbers, the 770 mesh steps of
the interval and the error bound `15283` of a difference of two word sums
(`intervalPeriodWeight_nodes_mem`).

## Main results

One example: the mesh `2008` (the rule with `N = 4016`), the interval from the node `1238` to
the node `2008`.

* `periodPoint`, `periodPoint_lt`, `periodPoint_add_mod` (every period `P > 0`): the point
  `m < P` with `m + j ≡ a` modulo `P`.
* `sawtoothErr_le`: `sawtoothErr 4016 8 ≤ 15283` (kernel).
* `exteriorWeightLow`, `exteriorWeightUp`, `exteriorWeightDenQ`: the two integer ends of the
  weight of a node and their denominator `2 · 4016² · 10^20 · 2^71`.
* `intervalPeriodWeight_mem_exteriorWeight` (every node `j < 8032`, no hypothesis): the weight
  `intervalPeriodWeight 4016 (1238 π / 4016) (π / 2) j` lies between the two ends.

## Relations

`intervalPeriodWeight_nodes_mem`, `intervalWeightLow`, `intervalWeightUp`, `intervalWeightDen`,
`sawtoothErr` (`SawtoothWeights.lean`); `sawtoothRow` (`SawtoothRow.lean`),
`sawtoothWordSum_eq_sawtoothRow` (`SawtoothAll.lean`);
`EigenResidual.trigTableWords2008_ofPacked`, `trigTableWords2008_eq`
(`ExactCert/EigenResidual/TrigTable2008.lean`). The weights of the whole quarter period are
`weightLow`, `weightUp` (`StoredEnds.lean`), from the family of the raw residual.

## What stays open

Nothing here. An enclosure is `2 · 15283 / (4016 · 2^71)`, about `3.2 · 10⁻²¹`, wide, plus
`770 / (2 · 4016² · 10^20)` for `π`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open PDE.Analysis CAS.Numerics NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- The point `m < P` of a period of `P` points with `m + j ≡ a` modulo `P`, for a node `a` and
an index `j ≤ a + P`. -/
def periodPoint (P a j : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add a P) j) P

/-- The point of a node is on the period, for every period `P > 0`. -/
theorem periodPoint_lt {P : ℕ} (hP : 0 < P) (a j : ℕ) : periodPoint P a j < P :=
  Nat.mod_lt _ hP

/-- The point of the node `a` and the index `j < P` differs from `a - j` by a multiple of the
period `P`. -/
theorem periodPoint_add_mod (P a : ℕ) {j : ℕ} (hj : j < P) :
    (periodPoint P a j + j) % P = a % P := by
  change ((a + P - j) % P + j) % P = a % P
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]

/-- The error of a difference of two word sums of the mesh `2008` with 8 guard bits, in units
of `2^-71`, is at most `15283`. -/
theorem sawtoothErr_le : sawtoothErr 4016 8 ≤ 15283 := by
  cega

/-- The integer lower end of the weight of the node `j` of the rule for the interval from the
node `1238` to the node `2008`, over `exteriorWeightDenQ`. -/
def exteriorWeightLow (j : ℕ) : ℤ :=
  intervalWeightLow 4016 8 770 15283 (sawtoothRow (periodPoint 8032 2008 j))
    (sawtoothRow (periodPoint 8032 1238 j))

/-- The integer upper end of the weight of the node `j` of the rule for the interval from the
node `1238` to the node `2008`, over `exteriorWeightDenQ`. -/
def exteriorWeightUp (j : ℕ) : ℤ :=
  intervalWeightUp 4016 8 770 15283 (sawtoothRow (periodPoint 8032 2008 j))
    (sawtoothRow (periodPoint 8032 1238 j))

/-- The denominator `2 · 4016² · 10^20 · 2^71` of the ends of the weights, a rational number. -/
def exteriorWeightDenQ : ℚ := 2 * 4016 ^ 2 * 10 ^ 20 * 2 ^ 71

/-- The rational denominator is `intervalWeightDen 4016 8`. -/
theorem cast_exteriorWeightDenQ : ((exteriorWeightDenQ : ℚ) : ℝ) = intervalWeightDen 4016 8 := by
  unfold exteriorWeightDenQ intervalWeightDen
  push_cast
  norm_num

/-- **Every weight of the rule off the ball between its two stored integer ends.** For every
node `j < 8032`, the weight `intervalPeriodWeight 4016 (1238 π / 4016) (π / 2) j` of the rule
for the interval from the node `1238` to `π / 2` lies between `exteriorWeightLow j` and
`exteriorWeightUp j` over `exteriorWeightDenQ`. No hypothesis: the stored sawtooth sums of all
points are tested by the kernel. -/
theorem intervalPeriodWeight_mem_exteriorWeight {j : ℕ} (hj : j < 2 * 4016) :
    (exteriorWeightLow j : ℝ) / (exteriorWeightDenQ : ℝ) ≤
        intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) j ∧
      intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) j ≤
        (exteriorWeightUp j : ℝ) / (exteriorWeightDenQ : ℝ) := by
  have h := intervalPeriodWeight_nodes_mem (NB := 2008) (lit := trigTableLiteral2008)
    (by norm_num) trigTableWords2008_ofPacked trigTableWords2008_eq (g := 8) sawtoothErr_le
    (row := sawtoothRow) (a₁ := 1238) (a₂ := 2008) (j := j) (by norm_num)
    (periodPoint_add_mod 8032 1238 hj) (periodPoint_add_mod 8032 2008 hj)
    (sawtoothWordSum_eq_sawtoothRow (periodPoint_lt (by norm_num) 1238 j))
    (sawtoothWordSum_eq_sawtoothRow (periodPoint_lt (by norm_num) 2008 j))
  have e1 : ((1238 : ℕ) : ℝ) * Real.pi / ((2 * 2008 : ℕ) : ℝ) = 1238 * Real.pi / 4016 := by
    norm_num
  have e2 : ((2008 : ℕ) : ℝ) * Real.pi / ((2 * 2008 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [e1, e2] at h
  rw [cast_exteriorWeightDenQ]
  exact h

end NavierStokes.Nonuniqueness.Exact.OddPairing
