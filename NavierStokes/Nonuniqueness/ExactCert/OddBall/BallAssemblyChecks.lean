/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.BallAssembly
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.TotalTests
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.OddValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BallEnclosures` from the tests of the totals

## Motivation

`ballEnclosures_of_pair_enclosures_of_bounds` (`BallAssembly.lean`) gives
`OddMatrix.BallEnclosures` from the pair enclosures of the rule over the nodes and statements
about the values of the pairs: two bounds of the diagonal values, and the comparisons with
the stored centres of `G_BR` and `GR`. The values are slots of the five totals of the blocks.
Which kernel checks on five natural numbers, and which inequalities between the numbers of
the proof, are left of the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)?

## The idea

Let `Tot g` be a natural number whose signed slots of `256` bits are the weighted sums of the
pair slots of the block `g` over the `2048` nodes. When the second slots vanish
(`piSlotsVanish`), the value of the pair `(a, b)` is the rational number `R / 2^168` for the
first slot `R` of the pair. The statements are then comparisons of integers:

* `R / 2^168 ≤ vn / vd` is `slot · vd ≤ vn · 2^168 + bias · vd` (`diagSlotsLe`, once for the
  columns and once for all entries);
* with the eigenvalue `ν_i = K / 2^54`, `|ν_i⁻¹ R / 2^168 - c / 2^30| ≤ tn / td` is
  `|R · 2^30 - c K · 2^114| · td ≤ tn · K · 2^144` (`crossSlotsNear`), because
  `|ν⁻¹ G - C| ≤ τ` follows from `|G - ν C| ≤ τ ν`;
* `|R / 2^168 - c / 2^30| ≤ tn / td` is `|R · 2^30 - c · 2^168| · td ≤ tn · 2^198`
  (`gramSlotsNear`).

In the two conditions on the radii the factors `|ν_i⁻¹|` and `|μ_j|` are replaced by the
bounds `1000 / 478` and `21`, so that what is left are two inequalities between the errors,
`ρ`, the bounds `sc`, `sq` of the norms, the tolerances and the radii.

## Main results

All for one example, the ball family of the November data; the totals, the bounds and the
tolerances are arbitrary.

* `ballGramValue_eq_signedSlot_div` (all blocks `g < 5`, all pairs `a ≤ b < 30`): the value of
  a pair is its first slot over `2^168`.
* `ballGramValue_self_le`, `abs_inv_eigenvalue_mul_ballGramValue_sub_centerBR_le`,
  `abs_ballGramValue_sub_centerR_le`: what the three tests give.
* `ballEnclosures_of_total_tests` (all `ρ ≤ 1/2`, all radii): `BallEnclosures r₁₂ r_Ω` from
  the slots of the totals, the tests (the diagonal test twice), the pair enclosures of the
  rule and inequalities between numbers.

## Relations

Uses `BallRule.panelGramValue_eq_totalSlot_div`, `panelGramError_mono`
(`Exact/BallRule/PanelRule.lean`), `ballEnclosures_of_pair_enclosures_of_bounds`
(`BallAssembly.lean`), `pairIdx_lt` (`Ball/QGram/NodeSound.lean`),
`November.oddEigenTable_eigenvalue_eq`,
`oddEigenTable_eigenvalue_ge`, `zero_lt_oddK6Lam` (`ExactCert/Forcing/OddValues.lean`),
`OddMatrix.abs_multiplier_le` (`ExactCert/OddMatrix/BallEnclosures.lean`) and SymLean's
`natAll_spec`. The hypothesis on
the slots is `signedSlot_total_eq` (`TotalSums.lean`) for the totals of the stored panel sums.
`November.gramQOdd_enclosure` (`ExactCert/OddQGram/Bound.lean`) is the statement of this kind
for the matrix `GQ`.

## What stays open

The totals, the tests on them, the pair enclosures of the rule, the bound of
`‖v_raw‖⁻¹ - 1` and the inequalities between the numbers are hypotheses. No number is
evaluated here: `TotalEnclosure.lean` chooses the numbers and proves the inequalities.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open MeasureTheory CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (pairIdx pairIdx_lt)
open NavierStokes.Nonuniqueness.Exact.BallRule (panelSlotSum panelGramError panelGramError_mono
  panelGramValue_eq_totalSlot_div)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (BallEnclosures centerBR centerR centerBRRows
  centerRRows abs_multiplier_le)
open NavierStokes.Nonuniqueness.Exact.November (multiplier rawNorm oddEigenTable oddK6Lam
  oddValLit oddEigenTable_eigenvalue_eq oddEigenTable_eigenvalue_ge zero_lt_oddK6Lam)
open scoped Real RealInnerProductSpace

/-! ### Steps with real numbers -/

/-- For real numbers with `ν > 0`: `|ν⁻¹ G - C| ≤ τ` if `|G - ν C| ≤ τ ν`. -/
private theorem abs_inv_mul_sub_le_of_abs_sub_mul_le {ν G C τ : ℝ} (hν : 0 < ν)
    (h : |G - ν * C| ≤ τ * ν) : |ν⁻¹ * G - C| ≤ τ := by
  have e : ν⁻¹ * G - C = ν⁻¹ * (G - ν * C) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr hν)]
  calc ν⁻¹ * |G - ν * C| ≤ ν⁻¹ * (τ * ν) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr hν).le
    _ = τ := by rw [mul_comm τ ν, ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]

/-- For real numbers with `td > 0`: if `|R · 2^30 - c K · 2^114| · td ≤ tn · K · 2^144`, then
`|R / 2^168 - (K / 2^54) (c / 2^30)| ≤ (tn / td) (K / 2^54)`. -/
private theorem abs_div_sub_mul_div_le {R c K tn td : ℝ} (htd : 0 < td)
    (h : |R * 2 ^ 30 - c * K * 2 ^ 114| * td ≤ tn * (K * 2 ^ 144)) :
    |R / 2 ^ 168 - K / 2 ^ 54 * (c / 2 ^ 30)| ≤ tn / td * (K / 2 ^ 54) := by
  have e1 : R / 2 ^ 168 - K / 2 ^ 54 * (c / 2 ^ 30) =
      (R * 2 ^ 30 - c * K * 2 ^ 114) / 2 ^ 198 := by ring
  have e2 : tn / td * (K / 2 ^ 54) = tn * (K * 2 ^ 144) / td / 2 ^ 198 := by ring
  rw [e1, e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 198)]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ htd).mpr h) (by positivity)

/-- For real numbers with `td > 0`: if `|R · 2^30 - c · 2^168| · td ≤ tn · 2^198`, then
`|R / 2^168 - c / 2^30| ≤ tn / td`. -/
private theorem abs_div_sub_div_le {R c tn td : ℝ} (htd : 0 < td)
    (h : |R * 2 ^ 30 - c * 2 ^ 168| * td ≤ tn * 2 ^ 198) :
    |R / 2 ^ 168 - c / 2 ^ 30| ≤ tn / td := by
  have e : R / 2 ^ 168 - c / 2 ^ 30 = (R * 2 ^ 30 - c * 2 ^ 168) / 2 ^ 198 := by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 198)]
  exact (div_le_div_iff₀ (by positivity) htd).mpr h

/-- For real numbers with `vd > 0`: if `s · vd ≤ vn · 2^168 + b · vd`, then
`(s - b) / 2^168 ≤ vn / vd`. -/
private theorem sub_div_le_div_of_mul_le {s b vn vd : ℝ} (hvd : 0 < vd)
    (h : s * vd ≤ vn * 2 ^ 168 + b * vd) : (s - b) / 2 ^ 168 ≤ vn / vd := by
  rw [div_le_div_iff₀ (by positivity) hvd]
  have e : (s - b) * vd = s * vd - b * vd := by ring
  rw [e]
  linarith

/-- The cast step of the tests: a comparison of natural numbers with the absolute value of an
integer `R p - c q` is the comparison of the real numbers, where `P`, `Q`, `B` are the real
values of the natural numbers `p`, `q`, `b`. -/
private theorem abs_cast_sub_mul_le {R c : ℤ} {p q a b : ℕ} {P Q B : ℝ}
    (h : (R * (p : ℤ) - c * (q : ℤ)).natAbs * a ≤ b) (hp : (p : ℝ) = P) (hq : (q : ℝ) = Q)
    (hb : (b : ℝ) = B) : |(R : ℝ) * P - (c : ℝ) * Q| * a ≤ B := by
  have h1 : |((R * (p : ℤ) - c * (q : ℤ) : ℤ) : ℝ)| * (a : ℝ) ≤ (b : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h
  rw [← hp, ← hq, ← hb]
  push_cast at h1
  exact h1

/-! ### What the tests give -/

/-- **The value of a pair is its first slot of the total over `2^168`.** Let the signed slots
`k < 930` of `Tot g` be the weighted sums of the pair slots of the block `g`, for every
`g < 5`, and let the totals pass `piSlotsVanish`. Then for every block `g < 5` and all
`a ≤ b < 30` the value of the pair is `R / 2^168` with `R` the signed slot
`2 · pairIdx 30 a b` of `Tot g`. -/
theorem ballGramValue_eq_signedSlot_div {Tot : ℕ → ℕ}
    (hslot : ∀ g < 5, ∀ k < 930,
      signedSlot 256 k (Tot g) = panelSlotSum panelScale 64 (ballBlockOut g) k)
    (hpi : piSlotsVanish Tot = true) {g : ℕ} (hg : g < 5) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 30) :
    ballGramValue g a b = (signedSlot 256 (2 * pairIdx 30 a b) (Tot g) : ℝ) / 2 ^ 168 := by
  have hk : pairIdx 30 a b < 465 := (pairIdx_lt hab hb).trans_le (by decide)
  have h1 : slot 256 (2 * pairIdx 30 a b + 1) (Tot g) = slotBias 256 :=
    Nat.eq_of_beq_eq_true (natAll_spec (natAll_spec hpi hg) hk)
  have h0 : signedSlot 256 (2 * pairIdx 30 a b + 1) (Tot g) = 0 := by
    rw [signedSlot, h1, sub_self]
  have hmn : 30 * (30 + 1) ≤ 930 := by decide
  unfold ballGramValue
  exact panelGramValue_eq_totalSlot_div hmn (hslot g hg) hab hb h0

/-- **The diagonal values of the first `n` entries are at most `vn / vd`** when the totals
pass `piSlotsVanish` and `diagSlotsLe n vn vd`, for `n ≤ 30`, `vd > 0`, every block `g < 5`
and every entry `a < n`. -/
theorem ballGramValue_self_le {Tot : ℕ → ℕ} {n vn vd : ℕ} (hn : n ≤ 30) (hvd : 0 < vd)
    (hslot : ∀ g < 5, ∀ k < 930,
      signedSlot 256 k (Tot g) = panelSlotSum panelScale 64 (ballBlockOut g) k)
    (hpi : piSlotsVanish Tot = true) (hdiag : diagSlotsLe n vn vd Tot = true) {g : ℕ}
    (hg : g < 5) {a : ℕ} (ha : a < n) : ballGramValue g a a ≤ (vn : ℝ) / vd := by
  have ha30 : a < 30 := lt_of_lt_of_le ha hn
  have h := Nat.le_of_ble_eq_true (natAll_spec (natAll_spec hdiag hg) ha)
  have h' : ((slot 256 (2 * pairIdx 30 a a) (Tot g) : ℕ) : ℝ) * (vd : ℝ) ≤
      (vn : ℝ) * 2 ^ 168 + ((slotBias 256 : ℕ) : ℝ) * (vd : ℝ) := by
    exact_mod_cast h
  rw [ballGramValue_eq_signedSlot_div hslot hpi hg le_rfl ha30, signedSlot, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast]
  exact sub_div_le_div_of_mul_le (Nat.cast_pos.mpr hvd) h'

/-- **The entries of the cross matrix are within `tn / td` of the centre of `G_BR`** when the
totals pass `piSlotsVanish` and `crossSlotsNear tn td`, for `td > 0`: for all `i`, `j < 25`,

`|ν_i⁻¹ G(⌊i / 5⌋, j, 25 + i mod 5) - centerBR i j / 2^30| ≤ tn / td`,

with `G = ballGramValue` and `ν_i` the retained odd eigenvalue. The eigenvalue is its
numerator over `2^54` (`November.oddEigenTable_eigenvalue_eq`), and the numerator is
positive. -/
theorem abs_inv_eigenvalue_mul_ballGramValue_sub_centerBR_le {Tot : ℕ → ℕ} {tn td : ℕ}
    (htd : 0 < td)
    (hslot : ∀ g < 5, ∀ k < 930,
      signedSlot 256 k (Tot g) = panelSlotSum panelScale 64 (ballBlockOut g) k)
    (hpi : piSlotsVanish Tot = true) (hcross : crossSlotsNear tn td Tot = true)
    (i j : Fin 25) :
    |(oddEigenTable.eigenvalue i)⁻¹ * ballGramValue ((i : ℕ) / 5) j (25 + (i : ℕ) % 5) -
        (centerBR i j : ℝ) / 2 ^ 30| ≤ (tn : ℝ) / td := by
  have hg : (i : ℕ) / 5 < 5 := by
    have h := i.isLt
    omega
  have hab : (j : ℕ) ≤ 25 + (i : ℕ) % 5 := by
    have h := j.isLt
    omega
  have hb : 25 + (i : ℕ) % 5 < 30 := by omega
  have hK : 0 < oddK6Lam i := zero_lt_oddK6Lam i
  have hKR : (0 : ℝ) < (oddK6Lam i : ℝ) := Int.cast_pos.mpr hK
  have hK' : oddK6Lam i = signedSlot 61 (i : ℕ) oddValLit := rfl
  have hc : centerBR i j = (centerBRRows.getD (i : ℕ) []).getD (j : ℕ) 0 := rfl
  have h := Nat.le_of_ble_eq_true (natAll_spec (natAll_spec hcross i.isLt) j.isLt)
  rw [← hK', ← hc] at h
  have hb' : ((tn * ((oddK6Lam i).natAbs * 2 ^ 144) : ℕ) : ℝ) =
      (tn : ℝ) * ((oddK6Lam i : ℝ) * 2 ^ 144) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_pos hK]
    norm_num
  have hp : ((2 ^ 30 : ℕ) : ℝ) = 2 ^ 30 := by norm_num
  have hq : ((2 ^ 114 : ℕ) : ℝ) = 2 ^ 114 := by norm_num
  have h1 := abs_cast_sub_mul_le h hp hq hb'
  rw [Int.cast_mul] at h1
  rw [oddEigenTable_eigenvalue_eq i, ballGramValue_eq_signedSlot_div hslot hpi hg hab hb]
  exact abs_inv_mul_sub_le_of_abs_sub_mul_le (div_pos hKR (by positivity))
    (abs_div_sub_mul_div_le (Nat.cast_pos.mpr htd) h1)

/-- **The entries of the Gram matrix of the columns are within `tn / td` of the centre of
`GR`** when the totals pass `piSlotsVanish` and the total of the block `0` passes
`gramSlotsNear tn td`, for `td > 0`: for all `i ≤ j < 25`,

`|G(0, i, j) - centerR i j / 2^30| ≤ tn / td`, with `G = ballGramValue`. -/
theorem abs_ballGramValue_sub_centerR_le {Tot : ℕ → ℕ} {tn td : ℕ} (htd : 0 < td)
    (hslot : ∀ g < 5, ∀ k < 930,
      signedSlot 256 k (Tot g) = panelSlotSum panelScale 64 (ballBlockOut g) k)
    (hpi : piSlotsVanish Tot = true) (hgram : gramSlotsNear tn td (Tot 0) = true)
    {i j : Fin 25} (hij : i ≤ j) :
    |ballGramValue 0 i j - (centerR i j : ℝ) / 2 ^ 30| ≤ (tn : ℝ) / td := by
  have hc : centerR i j = (centerRRows.getD (i : ℕ) []).getD (j : ℕ) 0 := rfl
  have hij' : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
  have hj30 : (j : ℕ) < 30 := j.isLt.trans (by norm_num)
  have h05 : (0 : ℕ) < 5 := by norm_num
  have h := Nat.le_of_ble_eq_true
    (natAll_spec (natAll_spec hgram j.isLt) (Nat.lt_succ_of_le hij'))
  rw [← hc] at h
  have hp : ((2 ^ 30 : ℕ) : ℝ) = 2 ^ 30 := by norm_num
  have hq : ((2 ^ 168 : ℕ) : ℝ) = 2 ^ 168 := by norm_num
  have hb : ((tn * 2 ^ 198 : ℕ) : ℝ) = (tn : ℝ) * 2 ^ 198 := by norm_num
  have h1 := abs_cast_sub_mul_le h hp hq hb
  rw [ballGramValue_eq_signedSlot_div hslot hpi h05 hij' hj30]
  exact abs_div_sub_div_le (Nat.cast_pos.mpr htd) h1

/-! ### The assembly -/

/-- **`BallEnclosures` from the tests of the totals.** Let `Tot g`, `g < 5`, be natural
numbers whose signed slots `k < 930` are the weighted sums of the pair slots of the block `g`
over the nodes, and let them pass the tests `piSlotsVanish`, `diagSlotsLe 25 cn cd` (the
columns), `diagSlotsLe 30 qn qd` (all entries), `crossSlotsNear an ad` and, for `Tot 0`,
`gramSlotsNear wn wd`, with positive denominators. Let the rule over the nodes enclose every
pair `a ≤ b < 30` of every block as in `ballEnclosures_of_pair_enclosures_of_bounds`, with
one set of numbers `δ`, `Z`, `R ≥ 0`, `η`. With `Vc = cn / cd` and `Vq = qn / qd`, let `εc`,
`εq` and `εqq` bound the error of a pair at `(Vc, Vc)`, `(Vc, Vq)` and `(Vq, Vq)`, let
`‖v_raw‖⁻¹` be within `ρ ≤ 1/2` of `1`, and let `sc`, `sq ≥ 0` satisfy `Vc + εc ≤ sc²` and
`Vq + εqq ≤ sq²`. Then `BallEnclosures r₁₂ rΩ` holds for all radii with

* `1000 / 478 · (εq + 2 · 21 · ρ sq) + an / ad ≤ r₁₂`,
* `εc + (2 ρ (21 + 21) sc + 4 ρ² · 21 · 21) + wn / wd ≤ rΩ`.

The numbers `1000 / 478` and `21` bound `|ν_i⁻¹|` and `|μ_j|`
(`November.oddEigenTable_eigenvalue_ge`, `OddMatrix.abs_multiplier_le`), and `sc`, `sq` bound
the norms
on the ball of the columns and of the fields `Q ψ̄_i`. -/
theorem ballEnclosures_of_total_tests {Tot : ℕ → ℕ} {cn cd qn qd an ad wn wd : ℕ}
    {δ Z R η εc εq εqq ρ sc sq r₁₂ rΩ : ℝ} (hcd : 0 < cd) (hqd : 0 < qd) (had : 0 < ad)
    (hwd : 0 < wd)
    (hslot : ∀ g < 5, ∀ k < 930,
      signedSlot 256 k (Tot g) = panelSlotSum panelScale 64 (ballBlockOut g) k)
    (hpi : piSlotsVanish Tot = true) (hdiagc : diagSlotsLe 25 cn cd Tot = true)
    (hdiagq : diagSlotsLe 30 qn qd Tot = true) (hcross : crossSlotsNear an ad Tot = true)
    (hgram : gramSlotsNear wn wd (Tot 0) = true) (hR : 0 ≤ R)
    (hpair : ∀ g < 5, ∀ a b, a ≤ b → b < 30 →
      |(∫ y in Metric.ball (0 : ℝ^3) 32,
          ⟪blockField columnTableField g a y, blockField columnTableField g b y⟫) -
        ballGramValue g a b| ≤
        panelGramError δ Z R R (ballGramValue g a a) (ballGramValue g b b) + 2 * π * η)
    (hεc : panelGramError δ Z R R ((cn : ℝ) / cd) ((cn : ℝ) / cd) + 2 * π * η ≤ εc)
    (hεq : panelGramError δ Z R R ((cn : ℝ) / cd) ((qn : ℝ) / qd) + 2 * π * η ≤ εq)
    (hεqq : panelGramError δ Z R R ((qn : ℝ) / qd) ((qn : ℝ) / qd) + 2 * π * η ≤ εqq)
    (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hρ2 : ρ ≤ 1 / 2)
    (hsc0 : 0 ≤ sc) (hsc : (cn : ℝ) / cd + εc ≤ sc ^ 2)
    (hsq0 : 0 ≤ sq) (hsq : (qn : ℝ) / qd + εqq ≤ sq ^ 2)
    (h₁₂ : 1000 / 478 * (εq + 2 * 21 * ρ * sq) + (an : ℝ) / ad ≤ r₁₂)
    (hΩ : εc + (2 * ρ * (21 + 21) * sc + 4 * ρ ^ 2 * 21 * 21) + (wn : ℝ) / wd ≤ rΩ) :
    BallEnclosures r₁₂ rΩ := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have h2ρ : 0 ≤ 2 * ρ := mul_nonneg (by norm_num) hρ0
  have h4ρ : 0 ≤ 4 * ρ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ρ)
  have h25 : (25 : ℕ) ≤ 30 := by norm_num
  -- the error of the pair of the column `0` and the entry `25` of the block `0` is nonnegative
  have hεq0 : 0 ≤ εq :=
    ((abs_nonneg _).trans (hpair 0 (by norm_num) 0 25 (by norm_num) (by norm_num))).trans
      ((add_le_add (panelGramError_mono le_rfl le_rfl hR le_rfl hR le_rfl
        (ballGramValue_self_le h25 hcd hslot hpi hdiagc (by norm_num) (by norm_num))
        (ballGramValue_self_le le_rfl hqd hslot hpi hdiagq (by norm_num) (by norm_num)))
        le_rfl).trans hεq)
  refine ballEnclosures_of_pair_enclosures_of_bounds hR hpair
    (fun g hg a ha ↦ ballGramValue_self_le h25 hcd hslot hpi hdiagc hg ha)
    (fun g hg a ha ↦ ballGramValue_self_le le_rfl hqd hslot hpi hdiagq hg ha) hεc hεq hεqq
    hρ hρ2 hsc0 hsc hsq0 hsq (fun i j ↦ ?_) (fun i j hij ↦ ?_)
  · -- the comparison with the centre of `G_BR`
    have hge := oddEigenTable_eigenvalue_ge i
    have hpos : (0 : ℝ) < oddEigenTable.eigenvalue i := lt_of_lt_of_le (by norm_num) hge
    have hν : |(oddEigenTable.eigenvalue i)⁻¹| ≤ 1000 / 478 := by
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact (inv_anti₀ (by norm_num) hge).trans_eq (by norm_num)
    have hX : εq + 2 * |multiplier j| * ρ * sq ≤ εq + 2 * 21 * ρ * sq :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_multiplier_le j) (by norm_num)) hρ0) hsq0)
    have hX0 : 0 ≤ εq + 2 * |multiplier j| * ρ * sq :=
      add_nonneg hεq0
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hρ0) hsq0)
    exact (add_le_add (mul_le_mul hν hX hX0 (by norm_num))
      (abs_inv_eigenvalue_mul_ballGramValue_sub_centerBR_le had hslot hpi hcross i j)).trans
      h₁₂
  · -- the comparison with the centre of `GR`
    have t1 : 2 * ρ * (|multiplier j| + |multiplier i|) * sc ≤ 2 * ρ * (21 + 21) * sc :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (abs_multiplier_le j) (abs_multiplier_le i)) h2ρ) hsc0
    have t2 : 4 * ρ ^ 2 * |multiplier i| * |multiplier j| ≤ 4 * ρ ^ 2 * 21 * 21 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_multiplier_le i) h4ρ) (abs_multiplier_le j)
        (abs_nonneg _) (mul_nonneg h4ρ (by norm_num))
    exact (add_le_add (add_le_add le_rfl (add_le_add t1 t2))
      (abs_ballGramValue_sub_centerR_le hwd hslot hpi hgram hij)).trans hΩ

end NavierStokes.Nonuniqueness.Exact.OddBall
