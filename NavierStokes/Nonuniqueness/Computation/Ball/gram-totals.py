#!/usr/bin/env python3
"""Generate QGram/{Odd,Even}GramEnclosure.lean and QGram/{Odd,Even}Gram.lean: the totals of the
weighted pair rows over the 1280 nodes and the Gram enclosure of each sector.

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Ball/gram-totals.py
"""
import os
DEV = 'NavierStokes/Nonuniqueness/Ball/QGram'
B = 'NavierStokes.Nonuniqueness.Ball.QGram'
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
SEC = {'odd': dict(n=25, N=1260, Sec='Odd', modes=1260, amp=2000, err='1 / 10 ^ 6', M=1260, nerr='11 / 10 ^ 10'),
       'even': dict(n=19, N=1257, Sec='Even', modes=1257, amp=20000, err='4 / 10 ^ 6', M=1257, nerr='43 / 10 ^ 10')}
for sec, d in SEC.items():
    n = d['n']; np2 = n * (n + 1); M = d['modes']
    imps = "".join(f"public import {B}.Shards.Panel{p}\n" for p in range(40)) + \
        "".join(f"public meta import {B}.Shards.Panel{p}\n" for p in range(40))
    lit = "\n      ".join(f"(({sec}PanelLitP{p} : ℤ) - zBias 256 {np2}) +" for p in range(40))
    hs = "".join(f"  have h{p} := {sec}PanelP{p}\n" for p in range(40))
    hsum = " +\n    ".join(" + ".join(f"h{p}" for p in range(r, min(r + 10, 40))) for r in range(0, 40, 10))
    flags = ",\n      ".join(", ".join(f"{sec}FlagsP{p}" for p in range(r, min(r + 6, 40))) for r in range(0, 40, 6))
    Sec = d['Sec']; amp = d['amp']
    L = [HDR + f"public import {B}.{Sec}GramEnclosure\n" + imps, f"""
/-!
# The Gram matrix of the {sec} fields `Q ψ̄_j` on `B(0, 32)`

The kernel outputs at the `1280` nodes of the rule with `40` panels (`Shards`), weighted by
`gramNodeWeight` and summed (`{sec}Total_eq`, `{sec}Total_slot`), give for every pair `a ≤ b` the
two integers `{sec}PairSum (2 k)` and `{sec}PairSum (2 k + 1)`, `k = pairIdx {n} a b`. Every node
passes its guards (`{sec}Flags`), so its two parts are within `{sec}NodeErr` of `8 π²` times the
angular integral of `⟪Q ψ̄_a, Q ψ̄_b⟫` at the node (`{sec}Node_sub_le`), and the radial rule with
its remainder (`abs_integral_ball_gram_{sec}Combination_sub_le'`) and the rounding of the weights
give the ball integral within `{sec}GramErr ≤ {d['err']}` of
`({sec}PairSum (2 k) + (π / 2) {sec}PairSum (2 k + 1)) / (4 π 2 ^ 168)` (`{sec}Gram_pair_sub_le_of`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open MeasureTheory Set Metric PDE.Analysis CAS.Continuum
open scoped RealInnerProductSpace

/-! ### The totals over the nodes -/

/-- The weighted pair rows of all nodes, {sec} sector, plus the bias. -/
def {sec}TotalLit : ℕ :=
  computed_nat% (Int.toNat (
      {lit}
      zBias 256 {np2}))

/-- The stored {sec} total, cast to `ℤ`, is the sum of the `40` weighted panel pair rows
plus `zBias 256 {np2}`. The `{np2}` pair slots have width `256` and node weights use scale `2^64`. -/
theorem {sec}Total_eq : ({sec}TotalLit : ℤ) = ∑ p ∈ range 40, {sec}PanelSum p + zBias 256 {np2} := by
  have hlit : ({sec}TotalLit : ℤ) =
      {lit}
      zBias 256 {np2} := by decide +kernel
{hs}  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + {hsum}

/-- At all `1280` nodes (`p < 40`, `i < 32`), the {sec} Gram output has `1` in its `128`-bit
flag slot `{np2}`, certifying its packed row guards and caps on sums of absolute values. -/
theorem {sec}Flags : ∀ p < 40, ∀ i < 32, slot 128 ({n} * ({n} + 1)) ({sec}Out p i) = 1 := by
  intro p hp
  interval_cases p
  exacts [{flags}]

/-- For `j < {np2}`, signed slot `j` of the stored {sec} total is the weighted sum
`{sec}PairSum j` of that pair component over all `40 * 32` nodes, in `256`-bit slots. -/
theorem {sec}Total_slot {{j : ℕ}} (hj : j < {np2}) : signedSlot 256 j {sec}TotalLit = {sec}PairSum j := by
  exact gramTotal_slot (out := {sec}Out) (by norm_num) {sec}Total_eq hj

/-- Every weighted pair component `{sec}PairSum j`, `j < {np2}`, has absolute value at most
`2^180`, the integer bound used when rounding the Gram centres. -/
theorem {sec}PairSum_le : ∀ j < {np2}, |{sec}PairSum j| ≤ 2 ^ 180 := by
  have h : ∀ j < {np2}, |signedSlot 256 j {sec}TotalLit| ≤ 2 ^ 180 := by decide +kernel
  intro j hj
  rw [← {sec}Total_slot hj]
  exact h j hj

/-- The centre of the Gram entry `(i, j)` of the {sec} sector, on the grid `2 ^ (-60)`. -/
def {sec}GramCenterNum (i j : Fin {n}) : ℤ :=
  gramCenter (signedSlot 256 (2 * pairIdx {n} (min i j) (max i j)) {sec}TotalLit)
    (signedSlot 256 (2 * pairIdx {n} (min i j) (max i j) + 1) {sec}TotalLit)

/-- The {sec} Gram centre numerators on the `2^(-60)` grid are symmetric under exchanging
any two field indices below `{n}`. -/
theorem {sec}GramCenterNum_comm (i j : Fin {n}) :
    {sec}GramCenterNum i j = {sec}GramCenterNum j i := by
  unfold {sec}GramCenterNum
  rw [min_comm, max_comm]

/-- **The Gram enclosure of the {sec} sector.** For roots with rates at most `25 / 4` (the
published roots, `{sec}Rate_le`), every entry `∫_{{B(0,32)}} ⟪Q ψ̄_i, Q ψ̄_j⟫` lies within
`{d['err']} + 2 ^ (-58)` of `{sec}GramCenterNum i j / 2 ^ 60`. -/
theorem {sec}Gram_mem_of
    (hr : ∀ i, basisRadialRate 32 ({sec}Mode i).degree ({sec}Root i) ≤ 25 / 4) (i j : Fin {n}) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction i x),
          publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction j x)⟫) -
      ({sec}GramCenterNum i j : ℝ) / 2 ^ 60| ≤ {d['err']} + 1 / 2 ^ 58 := by
  refine abs_symmetric_gram_sub_center_le
    (A := fun a b ↦ ∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction a x),
        publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction b x)⟫)
    (S := {sec}PairSum) ?_ {sec}GramCenterNum_comm ?_ {sec}PairSum_le
    (fun a b hab ↦ {sec}Gram_pair_sub_le_of {sec}Flags hr hab) {sec}GramErr_le i j
  · intro a b
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  · intro a b hab
    have hlt : 2 * pairIdx {n} a b + 1 < {np2} := by
      have := pairIdx_lt (n := {n}) hab b.isLt
      omega
    unfold {sec}GramCenterNum
    have hab' : (a : ℕ) ≤ b := hab
    rw [min_eq_left hab', max_eq_right hab', {sec}Total_slot (by omega), {sec}Total_slot hlt]


end NavierStokes.Nonuniqueness.Ball
"""]
    E = [HDR + f"public import {B}.GramAssembly\n", f"""
/-!
# The Gram entries of the {sec} fields from the node outputs

`{sec}PairSum j = ∑ₚ ∑ᵢ cₚᵢ Pairⱼ(p, i)` is slot `j` of the weighted pair rows of the node outputs
`{sec}Out p i`. If every node passes its guards, then for every pair `a ≤ b` the ball integral of
`⟪Q ψ̄_a, Q ψ̄_b⟫` is within `{sec}GramErr` of
`({sec}PairSum (2 k) + (π / 2) {sec}PairSum (2 k + 1)) / (4 π 2 ^ 168)`, `k = pairIdx {n} a b`
(`{sec}Gram_pair_sub_le_of`): each node output is within `{sec}NodeErr` of `8 π²` times the
angular integral (`{sec}Node_sub_le`), the weights are within `2 ^ (-65)` of the rule weights
(`abs_gramNodeWeight_sub_le`), and the radial rule has the remainder
`abs_integral_ball_gram_{sec}Combination_sub_le'`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open MeasureTheory Set Metric PDE.Analysis CAS.Continuum
open scoped RealInnerProductSpace

/-- Slot `j` of the weighted pair rows: `∑ₚ ∑ᵢ cₚᵢ Pairⱼ(p, i)`. -/
def {sec}PairSum (j : ℕ) : ℤ :=
  ∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * signedSlot 128 j ({sec}Out p i)


/-! ### The enclosure -/

/-- The error of the Gram entries of the {sec} sector. -/
def {sec}GramErr : ℝ :=
  {sec}NodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) + 2 * π * ({amp} ^ 2 / 2 ^ 64) +
    1280 * (3 * 2 ^ 23) / (4 * π * 2 ^ 65)

/-- For arbitrary panel, node and slot indices, two adjacent signed {sec} output slots,
combined as the rational and `π/2` parts at scale `2^(-104)`, have absolute value at most
`3 * 2^23`. -/
theorem abs_{sec}T_le (p i k : ℕ) :
    |(signedSlot 128 k ({sec}Out p i) : ℝ) / 2 ^ 104 +
      π / 2 * (signedSlot 128 (k + 1) ({sec}Out p i) : ℝ) / 2 ^ 104| ≤ 3 * 2 ^ 23 := by
  have h1 : |(signedSlot 128 k ({sec}Out p i) : ℝ)| ≤ 2 ^ 127 := by
    exact_mod_cast abs_signedSlot_le 128 k _ (by norm_num)
  have h2 : |(signedSlot 128 (k + 1) ({sec}Out p i) : ℝ)| ≤ 2 ^ 127 := by
    exact_mod_cast abs_signedSlot_le 128 (k + 1) _ (by norm_num)
  have hπ := pi_pos
  have hπ4 := pi_le_four
  have ha : |(signedSlot 128 k ({sec}Out p i) : ℝ) / 2 ^ 104| ≤ 2 ^ 23 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 104), div_le_iff₀ (by positivity)]
    linarith
  have hb : |π / 2 * (signedSlot 128 (k + 1) ({sec}Out p i) : ℝ) / 2 ^ 104| ≤ 2 * 2 ^ 23 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 104),
      abs_of_pos (by positivity : (0 : ℝ) < π / 2), div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (signedSlot 128 (k + 1) ({sec}Out p i) : ℝ)]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 ^ 23 + 2 * 2 ^ 23 := add_le_add ha hb
    _ = 3 * 2 ^ 23 := by ring

/-- **The Gram entries of the {sec} fields.** For `a ≤ b` the ball integral of
`⟪Q ψ̄_a, Q ψ̄_b⟫` is within `{sec}GramErr` of the value of the weighted pair sums. -/
theorem {sec}Gram_pair_sub_le_of
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 ({n} * ({n} + 1)) ({sec}Out p i) = 1)
    (hr : ∀ i, basisRadialRate 32 ({sec}Mode i).degree ({sec}Root i) ≤ 25 / 4)
    {{a b : Fin {n}}} (hab : a ≤ b) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction a x),
          publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction b x)⟫) -
      (({sec}PairSum (2 * pairIdx {n} a b) : ℝ) +
        π / 2 * {sec}PairSum (2 * pairIdx {n} a b + 1)) / (4 * π * 2 ^ 168)| ≤ {sec}GramErr := by
  have hπ := pi_pos
  set k := 2 * pairIdx {n} a b with hk
  set wa : Fin {M} → ℝ := fun m ↦ eigenvectorNormalization * {sec}Eigenvectors m a
  set wb : Fin {M} → ℝ := fun m ↦ eigenvectorNormalization * {sec}Eigenvectors m b
  set T : ℕ → Fin 32 → ℝ := fun p i ↦ (signedSlot 128 k ({sec}Out p i) : ℝ) / 2 ^ 104 +
    π / 2 * (signedSlot 128 (k + 1) ({sec}Out p i) : ℝ) / 2 ^ 104 with hT
  set y : ℕ → Fin 32 → ℝ :=
    fun p i ↦ radialRule.panelNode 0 32 40 p i ^ 2 * T p i / (8 * π ^ 2) with hy
  set e : ℕ → Fin 32 → ℝ :=
    fun p i ↦ radialRule.panelNode 0 32 40 p i ^ 2 * {sec}NodeErr / (8 * π ^ 2) with he
  have hnode : ∀ p < 40, ∀ i, |gramRadialFunction publishedCompensation
      ({sec}CombinationFrame wa {sec}Root) ({sec}CombinationFrame wb {sec}Root)
        (radialRule.panelNode 0 32 40 p i) - y p i| ≤ e p i := by
    intro p hp i
    obtain ⟨-, hv, huv⟩ := gramNode_spec (P := 40) hp i
    have hflag := hflags p hp i i.isLt
    have hkk := {sec}Node_sub_le (u := gramNodeU p i) (v := gramNodeV 40 i) hv huv hflag hab
    rw [show (4 : ℝ) * psiScale ^ 2 = 8 * π ^ 2 by rw [psiScale_sq]; ring] at hkk
    set X := ∫ θ in (0 : ℝ)..π,
        (∑ i_1, (∑ j, publishedCompensation.normalizedEntry (compensationSlot i_1 j)
            ((gramNodeU p i : ℝ) * π / (2 * (gramNodeV 40 i : ℝ))) θ *
              {sec}Frame a (32 * (gramNodeU p i : ℝ) / (gramNodeV 40 i : ℝ)) θ j) *
          (∑ k_1, publishedCompensation.normalizedEntry (compensationSlot i_1 k_1)
            ((gramNodeU p i : ℝ) * π / (2 * (gramNodeV 40 i : ℝ))) θ *
              {sec}Frame b (32 * (gramNodeU p i : ℝ) / (gramNodeV 40 i : ℝ)) θ k_1)) * sin θ
      with hX
    have hg : gramRadialFunction publishedCompensation ({sec}CombinationFrame wa {sec}Root)
        ({sec}CombinationFrame wb {sec}Root) (radialRule.panelNode 0 32 40 p i) =
        radialRule.panelNode 0 32 40 p i ^ 2 * X := by
      rw [panelNode_eq p hp i, gramRadialFunction_node_eq]
      rfl
    have hTk : T p i - 8 * π ^ 2 * X = _ := rfl
    rw [hg]
    simp only [hy, he]
    set r := radialRule.panelNode 0 32 40 p i
    have h8 : (0 : ℝ) < 8 * π ^ 2 := by positivity
    have hid : r ^ 2 * X - r ^ 2 * T p i / (8 * π ^ 2) =
        -(r ^ 2 / (8 * π ^ 2)) * (T p i - 8 * π ^ 2 * X) := by field_simp; ring
    have hkk' : |T p i - 8 * π ^ 2 * X| ≤ {sec}NodeErr := hkk
    rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / (8 * π ^ 2))]
    calc r ^ 2 / (8 * π ^ 2) * |T p i - 8 * π ^ 2 * X| ≤ r ^ 2 / (8 * π ^ 2) * {sec}NodeErr :=
          mul_le_mul_of_nonneg_left hkk' (by positivity)
      _ = r ^ 2 * {sec}NodeErr / (8 * π ^ 2) := by ring
  have hq := abs_integral_ball_gram_{sec}Combination_sub_le' basisParameters_{sec}Root hr wa wb y e
    hnode
  have hI : (∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction a x),
        publishedCompensation.cartesianOperator x ({sec}ApproximateEigenfunction b x)⟫) =
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x ({sec}BasisCombination wa {sec}Root x),
          publishedCompensation.cartesianOperator x ({sec}BasisCombination wb {sec}Root x)⟫ := rfl
  rw [hI]
  -- the weights
  have hw : ∀ p < 40, ∀ i : Fin 32, |32 / 40 / 2 * (radialRule.weight i : ℝ) *
      radialRule.panelNode 0 32 40 p i ^ 2 - (gramNodeWeight p i : ℝ) / 2 ^ 64| ≤ 1 / 2 ^ 65 := by
    intro p hp i
    rw [abs_sub_comm, panelNode_eq p hp i]
    exact abs_gramNodeWeight_sub_le p i i.isLt
  have hwpos : ∀ i : Fin 32, (0 : ℝ) < radialRule.weight i := fun i ↦ by
    exact_mod_cast radialRule_weight_pos i
  have hTle : ∀ p (i : Fin 32), |T p i| ≤ 3 * 2 ^ 23 := fun p i ↦ abs_{sec}T_le p i k
  -- the value of the rule
  have hBQV : ballQuadratureValue radialRule 32 40 y = ∑ p ∈ range 40, ∑ i : Fin 32,
      32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 *
        T p i / (8 * π ^ 2) := by
    unfold ballQuadratureValue
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hy]
    push_cast
    ring
  have hC : ((({sec}PairSum k : ℤ) : ℝ) + π / 2 * ({sec}PairSum (k + 1) : ℤ)) / (4 * π * 2 ^ 168) =
      ∑ p ∈ range 40, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) *
        (2 * π) := by
    unfold {sec}PairSum
    push_cast
    have e1 : ∀ p, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) *
        (2 * π) = ∑ i ∈ range 32, ((gramNodeWeight p i : ℝ) *
          (signedSlot 128 k ({sec}Out p i) : ℝ) + π / 2 * ((gramNodeWeight p i : ℝ) *
            (signedSlot 128 (k + 1) ({sec}Out p i) : ℝ))) / (4 * π * 2 ^ 168) := by
      intro p
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64 *
        ((signedSlot 128 k ({sec}Out p i) : ℝ) / 2 ^ 104 +
          π / 2 * (signedSlot 128 (k + 1) ({sec}Out p i) : ℝ) / 2 ^ 104) / (8 * π ^ 2) *
            (2 * π)) 32]
      refine sum_congr rfl fun i _ ↦ ?_
      field_simp
      ring
    rw [sum_congr rfl fun p _ ↦ e1 p]
    simp only [← sum_div, sum_add_distrib, ← mul_sum]
  -- the rule against the weights
  have hval : |2 * π * ballQuadratureValue radialRule 32 40 y -
      ((({sec}PairSum k : ℤ) : ℝ) + π / 2 * ({sec}PairSum (k + 1) : ℤ)) / (4 * π * 2 ^ 168)| ≤
      1280 * (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
    rw [hBQV, hC, mul_sum, ← sum_sub_distrib]
    have hpt : ∀ p ∈ range 40, ∀ i : Fin 32,
        |2 * π * (32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 *
          T p i / (8 * π ^ 2)) - (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) *
            (2 * π)| ≤ (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
      intro p hp i
      have h1 := hw p (mem_range.mp hp) i
      have h2 := hTle p i
      have hid : 2 * π * (32 / 40 / 2 * (radialRule.weight i : ℝ) *
          radialRule.panelNode 0 32 40 p i ^ 2 * T p i / (8 * π ^ 2)) -
          (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) * (2 * π) =
          (32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
            (gramNodeWeight p i : ℝ) / 2 ^ 64) * T p i / (4 * π) := by
        field_simp; ring
      rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : |32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
          (gramNodeWeight p i : ℝ) / 2 ^ 64| * |T p i| ≤ 1 / 2 ^ 65 * (3 * 2 ^ 23) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      nlinarith
    calc |∑ p ∈ range 40, (2 * π * ∑ i : Fin 32, 32 / 40 / 2 * (radialRule.weight i : ℝ) *
          radialRule.panelNode 0 32 40 p i ^ 2 * T p i / (8 * π ^ 2) -
          ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) * (2 * π))|
        ≤ ∑ p ∈ range 40, ∑ i : Fin 32, (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
          rw [mul_sum, ← sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hpt p hp i)
      _ = 1280 * (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
          simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- the error of the rule
  have herr : 2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
      {sec}GramAmplitude wa {sec}Root * {sec}GramAmplitude wb {sec}Root / 2 ^ 64) ≤
      {sec}NodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) + 2 * π * ({amp} ^ 2 / 2 ^ 64) := by
    have hE0 : 0 ≤ {sec}NodeErr := by
      have hs : 0 ≤ {sec}NodeS := by
        unfold {sec}NodeS
        have := qRowsError_nonneg
        have := {sec}PsiError_nonneg
        positivity
      have hg : 0 ≤ gramNodeErr 2 2 12 := by
        unfold gramNodeErr
        have := pi_pos
        positivity
      unfold {sec}NodeErr
      positivity
    have hsum : ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i ≤
        {sec}NodeErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2) := by
      have hpt : ∀ p ∈ range 40, ∀ i : Fin 32, 32 / 40 / 2 * (|(radialRule.weight i : ℝ)| *
          e p i) ≤ ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) * {sec}NodeErr /
            (8 * π ^ 2) := by
        intro p hp i
        have h1 := hw p (mem_range.mp hp) i
        rw [abs_le] at h1
        rw [abs_of_pos (hwpos i)]
        simp only [he]
        rw [show 32 / 40 / 2 * ((radialRule.weight i : ℝ) * (radialRule.panelNode 0 32 40 p i ^ 2 *
            {sec}NodeErr / (8 * π ^ 2))) = 32 / 40 / 2 * (radialRule.weight i : ℝ) *
              radialRule.panelNode 0 32 40 p i ^ 2 * {sec}NodeErr / (8 * π ^ 2) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE0)
          (by positivity)
      calc ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i
          ≤ ∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) *
              {sec}NodeErr / (8 * π ^ 2) := by
            refine sum_le_sum fun p hp ↦ ?_
            rw [mul_sum]
            exact sum_le_sum fun i _ ↦ hpt p hp i
        _ = (∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65)) *
              {sec}NodeErr / (8 * π ^ 2) := by
            simp only [← sum_div, ← sum_mul]
        _ ≤ (10923 + 1280 / 2 ^ 65) * {sec}NodeErr / (8 * π ^ 2) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE0) (by positivity)
            have hs := sum_gramNodeWeight_le
            have hs' : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) ≤
                10923 * 2 ^ 64 := by exact_mod_cast hs
            have h1 : ∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 +
                1 / 2 ^ 65) = (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) /
                  2 ^ 64 + 1280 / 2 ^ 65 := by
              simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, card_range,
                nsmul_eq_mul]
              rw [sum_div]
              congr 1
              · refine sum_congr rfl fun p _ ↦ ?_
                rw [sum_div,
                  ← Fin.sum_univ_eq_sum_range (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64) 32]
              · norm_num
            rw [h1]
            have : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) / 2 ^ 64 ≤ 10923 := by
              rw [div_le_iff₀ (by positivity)]; exact hs'
            linarith
        _ = {sec}NodeErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2) := by ring
    have hA := {sec}GramAmplitude_le a
    have hB := {sec}GramAmplitude_le b
    have hA0 : 0 ≤ {sec}GramAmplitude wa {sec}Root := gramAmplitude_nonneg _ _ _ _
    have hB0 : 0 ≤ {sec}GramAmplitude wb {sec}Root := gramAmplitude_nonneg _ _ _ _
    have hAB : {sec}GramAmplitude wa {sec}Root * {sec}GramAmplitude wb {sec}Root ≤ {amp} ^ 2 := by
      rw [sq]; exact mul_le_mul hA hB hB0 (by norm_num)
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have : 2 * π * ({sec}NodeErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2)) =
        {sec}NodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hsum h2π.le,
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAB (by positivity : (0 : ℝ) ≤ 2 ^ 64))
        h2π.le]
  unfold {sec}GramErr
  calc _ ≤ |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x ({sec}BasisCombination wa {sec}Root x),
          publishedCompensation.cartesianOperator x ({sec}BasisCombination wb {sec}Root x)⟫) -
        2 * π * ballQuadratureValue radialRule 32 40 y| +
      |2 * π * ballQuadratureValue radialRule 32 40 y -
        ((({sec}PairSum k : ℤ) : ℝ) + π / 2 * ({sec}PairSum (k + 1) : ℤ)) / (4 * π * 2 ^ 168)| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith [hq.trans herr]

/-- **The size of the error.** -/
theorem {sec}GramErr_le : {sec}GramErr ≤ {d['err']} := by
  have h1 := {sec}NodeErr_le
  have hlo := pi_gt_d2
  have hhi := pi_lt_d2
  have hE0 : 0 ≤ {sec}NodeErr := by
    have hs : 0 ≤ {sec}NodeS := by
      unfold {sec}NodeS
      have := qRowsError_nonneg
      have := {sec}PsiError_nonneg
      positivity
    have hg : 0 ≤ gramNodeErr 2 2 12 := by
      unfold gramNodeErr
      have := pi_pos
      positivity
    unfold {sec}NodeErr
    positivity
  have hA : {sec}NodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) ≤
      {d['nerr']} * (10923 + 1280 / 2 ^ 65) / (4 * 3.14) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      (by linarith)
  have hB : 2 * π * ({amp} ^ 2 / 2 ^ 64) ≤ 2 * 3.15 * ({amp} ^ 2 / 2 ^ 64) := by
    have : (0 : ℝ) ≤ {amp} ^ 2 / 2 ^ 64 := by positivity
    nlinarith
  have hC : (1280 : ℝ) * (3 * 2 ^ 23) / (4 * π * 2 ^ 65) ≤
      1280 * (3 * 2 ^ 23) / (4 * 3.14 * 2 ^ 65) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  unfold {sec}GramErr
  have : {d['nerr']} * (10923 + 1280 / 2 ^ 65) / (4 * 3.14) + 2 * 3.15 * ({amp} ^ 2 / 2 ^ 64) +
      1280 * (3 * 2 ^ 23) / (4 * 3.14 * 2 ^ 65) ≤ ({d['err']} : ℝ) := by norm_num
  linarith

end NavierStokes.Nonuniqueness.Ball
"""]
    open(os.path.join(DEV, f"{d['Sec']}GramEnclosure.lean"), 'w').write("".join(E))
    open(os.path.join(DEV, f"{d['Sec']}Gram.lean"), 'w').write("".join(L))
print('ok')
