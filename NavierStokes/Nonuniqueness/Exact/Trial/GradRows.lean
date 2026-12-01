/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientRowChecks
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRows
public import NavierStokes.Nonuniqueness.Exact.Trial.GradRowPrograms
public import Upstream.SymLean.Numerics.PackedRowSlotBound

/-!
# The gradient factors from the rounded first stages

## Motivation

The gradient rows of the even inverse fields (`Exact/Trial/GradRowPrograms.lean`) round the first
stage `∑ₘ (Rₘ - α) Dₘ` of a gradient factor from slots of 186 bits into slots of 127 bits. The
rounding is sound when every slot of the first stage is below `2¹⁸⁴` in absolute value. The
bound from the sizes alone, `(∑ₘ ρₘ) d` with the bounds `ρₘ = 16 (m + 1) (2⁶² + 1)` of the
coefficients and `d = 2¹⁰³` of the data, is `2¹⁸⁴·⁴⁷`: half a bit too large. Which bound follows
from the data, and how far is a factor value from the number that the rounded stage gives?

## The idea

A slot of the first stage is `∑ₘ (Rₘ - α) Dₘₗ`, so it is at most `∑ₘ ρₘ |Dₘₗ|`. With
`ρₘ = 8 (2⁶² + 1) (2m + 2)` this is `8 (2⁶² + 1)` times a weighted sum of one column of the data,
which is at most the weighted sum `rowsWeightedSum` of all columns. Level 8 already checks that
sum against a bound `C` in the kernel (`coeffSumCheck`), for its error estimates. For the
November data `8 (2⁶² + 1) C` is about `2¹⁸¹`.

With this fit, a gradient factor `∑ₗ (∑ₘ cₘₗ βₘ) τₗ` at a node is the sum of the rounded slots
of the first stage against the stored angular slots, on the grid `2^-(D - r)`, up to two errors:
level 8's error of the words and of the angular rows, and `1/2 + 2⁻⁶³` units of the grid for
each of the 150 slots, times a bound `Φ` of the stored angular slots over `2^q`.

The ten factors of a decaying field use the three coefficient arrays, the two `β` parts and the
seven angular kinds; the array and the `β` part of factor `v` are those of the stage
`gradFactorStage v` of the kernel programs. The weighted coefficient sum in level 8's error is
at most `8 C / 2^D`, again by the checked weighted sum of the rows, so the bound of every factor
is a number.

## Main results

* `natAbs_signedSlot_gradientFirstStage_le` (scope: all data rows of 150 slots, all widths,
  both `β` parts, at most 301 rows): a slot of the first stage of a gradient factor is at most
  `8 (2⁶² + 1) C` when the weighted sum of the rows is at most `C`.
* `abs_gradientFactor_sub_rounded_le` (all coefficient arrays with at most 301 rows of 150
  slots of width `w = r + 127` on a grid `2^-D`, both `β` parts, all seven angular kinds, all
  sound angular rows): the error of one gradient factor from the rounded first stage.
* `sum_abs_mul_gradientWeight_le` (all coefficient arrays `c m l = D_{ml} / (λ_l 2^D)` with
  `λ_l ≥ 1`, all numbers of rows and slots): `∑ₗ ∑ₘ |cₘₗ| 16 (m + 1) ≤ 8 C / 2^D` when the
  weighted sum of the rows is at most `C`.
* `gradFactorStage` (definition) and `abs_gradientFactorValue_sub_rounded_le` (all decaying
  fields with 300 by 150 modes and data rows `FieldRows B D w d`, `w = r + 127`, `r ≤ D`, whose
  coefficient check passes with `8 (2⁶² + 1) C < 2^(r + 125)`; all sound angular rows; all
  nodes; the ten factors): the factor value `v` is within
  `8 (C / 2^D) (2⁻⁶² T + (1 + 2⁻⁶²) e) + 150 Φ (1/2 + 2⁻⁶³) / 2^(D - r)` of the sum of the
  rounded slots of `gradStage` against the stored angular slots.

## Relations

The first step is `CAS.Numerics.natAbs_signedSlot_packedRowCombination_le` (staged for SymLean,
`Upstream/SymLean/Numerics/PackedRowSlotBound.lean`): a slot of a packed combination is at most
`∑ⱼ ρⱼ |rowsⱼₖ|`. `gradientRho`, `natAbs_gradientBetaCoef_sub_le`, `rowsWeightedSum` and
`coeffSumCheck` are level 8's (`Profile/FiniteRank/GradientRowChecks.lean`,
`GradientFactorRows.lean`, `InteractionTables.lean`). `abs_gradientFactor_sub_rounded_le` is
`abs_sepSum_sub_roundRow_le` (`Exact/Trial/MassRows.lean`) for the gradient parts, with the fit
above as its hypothesis `hfit`; it is the twin of level 8's `abs_gradientFactor_sub_le`, which
reads the factor from the second packed stage instead of the rounded first stage.
`sum_abs_mul_gradientWeight_le` follows from level 8's `cast_rowsWeightedSum`.
`abs_gradientFactorValue_sub_rounded_le` is the twin of level 8's
`abs_gradientFactorValue_sub_le` (`gradientFactorValue`, `gradFactorArray`,
`gradFactorAngular`, `FieldRows`, `AngularRowsSound` are level 8's), with the row `gradStage` of
`Exact/Trial/GradRowPrograms.lean`; the twin for the velocity factors of the mass is
`abs_transportedValue_sub_roundedValue_le` (`Exact/Trial/MassRows.lean`).

## What stays open

Nothing here. The nine entries of the frame matrix from the ten factors are in
`Exact/Trial/GradEntries.lean`, the form of the integer row Gram matrix in
`Exact/Trial/GradNodes.lean` and the bound of the gradient form in `Exact/Trial/GradFinal.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-- **The first stage of a gradient factor is small when the weighted sum of its data is.** For
`n₁ ≤ 301` data rows of 150 slots of width `w` with slots of at most `d`, with
`2 (∑_{m < 301} gradientRho m) d < 2^w` and the weighted sum `rowsWeightedSum` at most `C`,
every slot of the first stage `∑ₘ (gradientBetaCoef m - gradientOffset) rowsₘ` is at most
`8 (2⁶² + 1) C` in absolute value, at every node `a` and for both `β` parts `k`. -/
theorem natAbs_signedSlot_gradientFirstStage_le {w d C N lit n₁ : ℕ} {rows : ℕ → ℕ}
    (hN : 0 < N) (hlit : WordsSound N lit) (k : Bool) (a : ℕ) (hn₁ : n₁ ≤ 301)
    (hD : ∀ m < n₁, rows m < 2 ^ (w * 150))
    (hDb : ∀ m < n₁, ∀ l < 150, (signedSlot w l (rows m)).natAbs ≤ d)
    (h₁ : 2 * (∑ m ∈ range 301, gradientRho m) * d < 2 ^ w)
    (hC : rowsWeightedSum n₁ 150 w rows ≤ C) {l : ℕ} (hl : l < 150) :
    (signedSlot w l (packedRowCombination w 150 n₁ (gradientOffset 300)
      (gradientBetaCoef k N 300 lit a) rows)).natAbs ≤ 8 * (2 ^ 62 + 1) * C := by
  have h₁' : 2 * (∑ m ∈ range n₁, gradientRho m) * d < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right d
      (Nat.mul_le_mul_left 2 (sum_range_gradientRho_mono hn₁))) h₁
  have hR : ∀ m < n₁,
      ((gradientBetaCoef k N 300 lit a m : ℤ) - (gradientOffset 300 : ℕ)).natAbs ≤
        gradientRho m :=
    fun m hm ↦ natAbs_gradientBetaCoef_sub_le hN hlit k (by omega)
  have habs : ∀ m, (signedSlot w l (rows m)).natAbs = slotAbs w l (rows m) := fun m ↦ by
    have h := cast_slotAbs w l (rows m)
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h.symm
  have hW : rowsWeightedSum n₁ 150 w rows =
      ∑ m ∈ range n₁, (2 * m + 2) * ∑ l' ∈ range 150, slotAbs w l' (rows m) := by
    rw [rowsWeightedSum, natSum_eq_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Nat.mul_eq, natSum_eq_sum]
  have hterm : ∀ m ∈ range n₁, gradientRho m * (signedSlot w l (rows m)).natAbs ≤
      8 * (2 ^ 62 + 1) * ((2 * m + 2) * ∑ l' ∈ range 150, slotAbs w l' (rows m)) := by
    intro m _
    have hle : (signedSlot w l (rows m)).natAbs ≤ ∑ l' ∈ range 150, slotAbs w l' (rows m) := by
      rw [habs m]
      exact single_le_sum (f := fun l' ↦ slotAbs w l' (rows m)) (fun _ _ ↦ Nat.zero_le _)
        (mem_range.mpr hl)
    calc gradientRho m * (signedSlot w l (rows m)).natAbs
        = 8 * (2 ^ 62 + 1) * ((2 * m + 2) * (signedSlot w l (rows m)).natAbs) := by
          rw [gradientRho]
          ring
      _ ≤ 8 * (2 ^ 62 + 1) * ((2 * m + 2) * ∑ l' ∈ range 150, slotAbs w l' (rows m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
  calc (signedSlot w l (packedRowCombination w 150 n₁ (gradientOffset 300)
        (gradientBetaCoef k N 300 lit a) rows)).natAbs
      ≤ ∑ m ∈ range n₁, gradientRho m * (signedSlot w l (rows m)).natAbs :=
        natAbs_signedSlot_packedRowCombination_le gradientRho hD hR hDb h₁' hl
    _ ≤ ∑ m ∈ range n₁,
          8 * (2 ^ 62 + 1) * ((2 * m + 2) * ∑ l' ∈ range 150, slotAbs w l' (rows m)) :=
        sum_le_sum hterm
    _ = 8 * (2 ^ 62 + 1) * rowsWeightedSum n₁ 150 w rows := by
        rw [hW, mul_sum]
    _ ≤ 8 * (2 ^ 62 + 1) * C := Nat.mul_le_mul_left _ hC

/-- **The error of one gradient factor from the rounded first stage.** For at most 301 data rows
of 150 slots of width `w = r + 127` on the grid `2^-D`, whose weighted sum is at most `C` with
`8 (2⁶² + 1) C < 2^(r + 125)`, and sound angular rows whose slots of kind `κ` are at most
`Φ 2^q` in absolute value: at the node `(a π / (2N), b π / (2P))` the factor
`∑ₗ (∑ₘ cₘₗ βₘ) τₗ` is within level 8's error of the words and the rows, plus
`150 Φ (1/2 + 2⁻⁶³) / 2^(D - r)`, of the sum of the rounded slots of the first stage against the
stored angular slots over `2^q`, on the grid `2^-(D - r)`. -/
theorem abs_gradientFactor_sub_rounded_le {n₁ D w r d C : ℕ} (hn₁ : n₁ ≤ 301)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (hfit₁ : 2 * (∑ m ∈ range 301, gradientRho m) * d < 2 ^ w)
    (hfitC : 8 * (2 ^ 62 + 1) * C < 2 ^ (r + 125))
    (c : Fin n₁ → Fin 150 → ℝ) (k : Bool) {κ : ℕ} (hκ : κ < 7) (rows : ℕ → ℕ)
    (hc : ∀ m l, c m l = (signedSlot w l (rows m) : ℝ) / (angularScale κ l * 2 ^ D))
    (hrows : ∀ m < n₁, rows m < 2 ^ (w * 150))
    (hrowsb : ∀ m < n₁, ∀ l < 150, (signedSlot w l (rows m)).natAbs ≤ d)
    (hC : rowsWeightedSum n₁ 150 w rows ≤ C)
    {P q w₂ t : ℕ} {T e : ℕ → ℝ} {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound 150 P q w₂ t T e Θ)
    {Φ : ℝ} (hΦ : ∀ l < 150, ∀ b ≤ P, |(signedSlot w₂ b (Θ κ l) : ℝ)| ≤ Φ * 2 ^ q)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {b : ℕ} (hb : b ≤ P) :
    |∑ l : Fin 150, (∑ m : Fin n₁, c m l *
        gradientBetaPart k (trigModes ((a : ℕ) * Real.pi / (2 * N))) m) *
        angularPart 150 κ (trigModes ((b : ℝ) * Real.pi / (2 * P))) l -
      (∑ l : Fin 150, (massRounded (roundRow w r (packedRowCombination w 150 n₁
        (gradientOffset 300) (gradientBetaCoef k N 300 lit a) rows)) l : ℝ) *
          ((signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q)) / 2 ^ (D - r)| ≤
      (∑ l : Fin 150, ∑ m : Fin n₁, |c m l| * (16 * ((m : ℝ) + 1))) *
          (1 / 2 ^ 62 * T κ + (1 + 1 / 2 ^ 62) * e κ) +
        150 * Φ * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  have h₁ : 2 * (∑ m ∈ range n₁, gradientRho m) * d < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right d
      (Nat.mul_le_mul_left 2 (sum_range_gradientRho_mono hn₁))) hfit₁
  have hlam : ∀ l : Fin 150, (angularScale κ l : ℝ) ≠ 0 := fun l ↦ by
    have : 0 < angularScale κ l := by
      unfold angularScale; cases (Nat.beq κ 2 || Nat.beq κ 3) <;> simp
    positivity
  have het : ∀ l : Fin 150,
      |angularPart 150 κ (trigModes ((b : ℝ) * Real.pi / (2 * P))) l -
        (angularScale κ l : ℝ) * ((signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q)| ≤ e κ := fun l ↦ by
    have h := hΘ.row_le κ hκ l b hb
    rwa [mul_div_assoc (angularScale κ l : ℝ) (signedSlot w₂ b (Θ κ l) : ℝ) (2 ^ q)] at h
  have hφ : ∀ l : Fin 150, |(signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q| ≤ Φ := fun l ↦ by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q), div_le_iff₀ (by positivity)]
    exact hΦ l l.isLt b hb
  exact abs_sepSum_sub_roundRow_le c (gradientBetaPart k) (angularPart 150 κ)
    (trigModes ((a : ℕ) * Real.pi / (2 * N))) (wordModes N lit a)
    (trigModes ((b : ℝ) * Real.pi / (2 * P))) (fun m ↦ 16 * ((m : ℝ) + 1))
    (fun m ↦ abs_gradientBetaPart_trigModes_le k _ m)
    (fun m ↦ abs_gradientBetaPart_trigModes_sub_le hN hlit k a m)
    (fun l ↦ hΘ.part_le κ hκ l _) (fun l ↦ (angularScale κ l : ℝ))
    (gradientBetaCoef k N 300 lit a) rows gradientRho (fun m l ↦ hc m l) hlam
    (fun m hm ↦ gradientBetaCoef_sub k (by omega))
    (fun l ↦ (signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q) het hφ hrows
    (fun m hm ↦ natAbs_gradientBetaCoef_sub_le hN hlit k (by omega)) hrowsb hr hrw hrD h₁
    fun l hl ↦ lt_of_le_of_lt
      (natAbs_signedSlot_gradientFirstStage_le hN hlit k a hn₁ hrows hrowsb hfit₁ hC hl) hfitC

/-! ### The weighted coefficient sum -/

/-- **The weighted coefficient sum of a gradient factor is at most `8 C / 2^D`.** For
coefficients `c m l = D_{ml} / (λ_l 2^D)` with `λ_l ≥ 1` and data rows whose weighted sum
`rowsWeightedSum` is at most `C`: `∑ₗ ∑ₘ |cₘₗ| 16 (m + 1) ≤ 8 C / 2^D`. For all numbers of rows
and slots and all widths. -/
theorem sum_abs_mul_gradientWeight_le {n L w D C : ℕ} (c : Fin n → Fin L → ℝ) (rows : ℕ → ℕ)
    (lam : ℕ → ℝ) (hlam : ∀ l, 1 ≤ lam l)
    (hc : ∀ m l, c m l = (signedSlot w l (rows m) : ℝ) / (lam l * 2 ^ D))
    (hC : rowsWeightedSum n L w rows ≤ C) :
    ∑ l : Fin L, ∑ m : Fin n, |c m l| * (16 * ((m : ℝ) + 1)) ≤ 8 * ((C : ℝ) / 2 ^ D) := by
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hW : (rowsWeightedSum n L w rows : ℝ) =
      ∑ m : Fin n, (2 * (m : ℝ) + 2) * ∑ l : Fin L, |(signedSlot w l (rows m) : ℝ)| := by
    have h : (rowsWeightedSum n L w rows : ℝ) =
        ∑ m ∈ range n, (2 * (m : ℝ) + 2) * ∑ l ∈ range L, |(signedSlot w l (rows m) : ℝ)| := by
      exact_mod_cast cast_rowsWeightedSum n L w rows
    rw [h, Fin.sum_univ_eq_sum_range
      (fun m ↦ (2 * (m : ℝ) + 2) * ∑ l : Fin L, |(signedSlot w l (rows m) : ℝ)|) n]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ |(signedSlot w l (rows m) : ℝ)|) L]
  have hterm : ∀ (l : Fin L) (m : Fin n), |c m l| * (16 * ((m : ℝ) + 1)) ≤
      8 / 2 ^ D * ((2 * (m : ℝ) + 2) * |(signedSlot w l (rows m) : ℝ)|) := by
    intro l m
    have hpos : (0 : ℝ) < lam l * 2 ^ D := by have := hlam l; positivity
    have habs : |c m l| ≤ |(signedSlot w l (rows m) : ℝ)| / 2 ^ D := by
      rw [hc, abs_div, abs_of_pos hpos]
      apply div_le_div_of_nonneg_left (abs_nonneg _) hD
      have := hlam l
      nlinarith [hD]
    calc |c m l| * (16 * ((m : ℝ) + 1))
        ≤ |(signedSlot w l (rows m) : ℝ)| / 2 ^ D * (16 * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right habs (by positivity)
      _ = 8 / 2 ^ D * ((2 * (m : ℝ) + 2) * |(signedSlot w l (rows m) : ℝ)|) := by ring
  calc ∑ l : Fin L, ∑ m : Fin n, |c m l| * (16 * ((m : ℝ) + 1))
      ≤ ∑ l : Fin L, ∑ m : Fin n,
          8 / 2 ^ D * ((2 * (m : ℝ) + 2) * |(signedSlot w l (rows m) : ℝ)|) :=
        sum_le_sum fun l _ ↦ sum_le_sum fun m _ ↦ hterm l m
    _ = 8 / 2 ^ D * (rowsWeightedSum n L w rows : ℝ) := by
        rw [hW, sum_comm]
        simp only [mul_sum]
    _ ≤ 8 / 2 ^ D * (C : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hC) (by positivity)
    _ = 8 * ((C : ℝ) / 2 ^ D) := by ring

/-! ### The ten factors of a field -/

/-- The stage of the gradient factor `v`: `0` radial, `1` polar, `2` swirl with the derivative
coefficients, `3, 4, 5` the same with the quotient coefficients. Its array is
`gradFactorArray v` and its `β` part is `gradFactorBeta v`. -/
def gradFactorStage (v : ℕ) : ℕ := List.getD [0, 1, 2, 3, 4, 5, 4, 3, 5, 5] v 0

/-- **The ten gradient factors from the rounded first stages.** For a decaying field with data
rows of 150 slots of width `w = r + 127` on the grid `2^-D` whose coefficient check passes with
a bound `C`, `8 (2⁶² + 1) C < 2^(r + 125)`, and sound angular rows whose slots of kind `κ` are at
most `Φ κ 2^q` in absolute value: at every node the factor value `v` is within
`8 (C / 2^D) (2⁻⁶² T + (1 + 2⁻⁶²) e) + 150 Φ (1/2 + 2⁻⁶³) / 2^(D - r)` of the sum of the rounded
slots of the stage `gradFactorStage v` against the stored angular slots over `2^q`, on the grid
`2^-(D - r)`. The proof is `abs_gradientFactor_sub_rounded_le` for each factor, with
`sum_abs_mul_gradientWeight_le` for its coefficient sum. -/
theorem abs_gradientFactorValue_sub_rounded_le (B : DecayingCoefficients 300 150)
    {D w r d C : ℕ} (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (hfit₁ : 2 * (∑ m ∈ range 301, gradientRho m) * d < 2 ^ w)
    (hfitC : 8 * (2 ^ 62 + 1) * C < 2 ^ (r + 125))
    {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w d rad pol sw)
    (hC : coeffSumCheck 300 150 w C rad pol sw = true)
    {P q w₂ t : ℕ} {T e : ℕ → ℝ} {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound 150 P q w₂ t T e Θ)
    {Φ : ℕ → ℝ}
    (hΦ : ∀ κ < 7, ∀ l < 150, ∀ b ≤ P, |(signedSlot w₂ b (Θ κ l) : ℝ)| ≤ Φ κ * 2 ^ q)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {b : ℕ} (hb : b ≤ P) {v : ℕ}
    (hv : v < 10) :
    |gradientFactorValue B (trigModes ((a : ℕ) * Real.pi / (2 * N)))
        (trigModes ((b : ℝ) * Real.pi / (2 * P))) v -
      (∑ l : Fin 150,
        (massRounded (gradStage w r N lit a (gradFactorStage v) rad pol sw) l : ℝ) *
          ((signedSlot w₂ b (Θ (gradFactorAngular v) l) : ℝ) / 2 ^ q)) / 2 ^ (D - r)| ≤
      8 * ((C : ℝ) / 2 ^ D) *
          (1 / 2 ^ 62 * T (gradFactorAngular v) + (1 + 1 / 2 ^ 62) * e (gradFactorAngular v)) +
        150 * Φ (gradFactorAngular v) * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  simp only [coeffSumCheck, Bool.and_eq_true, Nat.ble_eq] at hC
  obtain ⟨⟨hC0, hC1⟩, hC2⟩ := hC
  -- the coefficient sums of the three arrays
  have hS0 := sum_abs_mul_gradientWeight_le B.radial rad (fun l ↦ (angularScale 0 l : ℝ))
    (fun l ↦ one_le_angularScale 0 l) hB.rad_eq hC0
  have hS1 := sum_abs_mul_gradientWeight_le B.overwrittenPolar pol
    (fun l ↦ (angularScale 2 l : ℝ)) (fun l ↦ one_le_angularScale 2 l) hB.pol_eq hC1
  have hS2 := sum_abs_mul_gradientWeight_le B.swirl sw (fun l ↦ (angularScale 4 l : ℝ))
    (fun l ↦ one_le_angularScale 4 l) hB.sw_eq hC2
  have hX : ∀ κ < 7, 0 ≤ 1 / 2 ^ 62 * T κ + (1 + 1 / 2 ^ 62) * e κ := fun κ hκ ↦
    add_nonneg (mul_nonneg (by positivity) ((abs_nonneg _).trans (hΘ.part_le κ hκ 0 0)))
      (mul_nonneg (by positivity)
        ((abs_nonneg _).trans (hΘ.row_le κ hκ 0 0 (Nat.zero_le _))))
  interval_cases v
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300) (by omega) hr hrw hrD hfit₁ hfitC
      B.radial false (κ := 0) (by norm_num) rad (fun m l ↦ by
        rw [hB.rad_eq m l, show angularScale 0 l = angularScale 0 l from rfl])
      (fun m hm ↦ hB.rad_lt m hm) (fun m hm ↦ hB.rad_le m hm) hC0 hΘ (hΦ 0 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS0 (hX 0 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300 + 1) (by omega) hr hrw hrD hfit₁
      hfitC B.overwrittenPolar false (κ := 2) (by norm_num) pol (fun m l ↦ by
        rw [hB.pol_eq m l, show angularScale 2 l = angularScale 2 l from rfl])
      (fun m hm ↦ hB.pol_lt m hm) (fun m hm ↦ hB.pol_le m hm) hC1 hΘ (hΦ 2 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS1 (hX 2 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300) (by omega) hr hrw hrD hfit₁ hfitC
      B.swirl false (κ := 4) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 4 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hC2 hΘ (hΦ 4 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS2 (hX 4 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300) (by omega) hr hrw hrD hfit₁ hfitC
      B.radial true (κ := 1) (by norm_num) rad (fun m l ↦ by
        rw [hB.rad_eq m l, show angularScale 1 l = angularScale 0 l from rfl])
      (fun m hm ↦ hB.rad_lt m hm) (fun m hm ↦ hB.rad_le m hm) hC0 hΘ (hΦ 1 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS0 (hX 1 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300 + 1) (by omega) hr hrw hrD hfit₁
      hfitC B.overwrittenPolar true (κ := 2) (by norm_num) pol (fun m l ↦ by
        rw [hB.pol_eq m l, show angularScale 2 l = angularScale 2 l from rfl])
      (fun m hm ↦ hB.pol_lt m hm) (fun m hm ↦ hB.pol_le m hm) hC1 hΘ (hΦ 2 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS1 (hX 2 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300) (by omega) hr hrw hrD hfit₁ hfitC
      B.swirl true (κ := 4) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 4 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hC2 hΘ (hΦ 4 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS2 (hX 4 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300 + 1) (by omega) hr hrw hrD hfit₁
      hfitC B.overwrittenPolar true (κ := 3) (by norm_num) pol (fun m l ↦ by
        rw [hB.pol_eq m l, show angularScale 3 l = angularScale 2 l from rfl])
      (fun m hm ↦ hB.pol_lt m hm) (fun m hm ↦ hB.pol_le m hm) hC1 hΘ (hΦ 3 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS1 (hX 3 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300) (by omega) hr hrw hrD hfit₁ hfitC
      B.radial true (κ := 0) (by norm_num) rad (fun m l ↦ by
        rw [hB.rad_eq m l, show angularScale 0 l = angularScale 0 l from rfl])
      (fun m hm ↦ hB.rad_lt m hm) (fun m hm ↦ hB.rad_le m hm) hC0 hΘ (hΦ 0 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS0 (hX 0 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300) (by omega) hr hrw hrD hfit₁ hfitC
      B.swirl true (κ := 6) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 6 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hC2 hΘ (hΦ 6 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS2 (hX 6 (by norm_num))) le_rfl)
  · have he := abs_gradientFactor_sub_rounded_le (n₁ := 300) (by omega) hr hrw hrD hfit₁ hfitC
      B.swirl true (κ := 5) (by norm_num) sw (fun m l ↦ by
        rw [hB.sw_eq m l, show angularScale 5 l = angularScale 4 l from rfl])
      (fun m hm ↦ hB.sw_lt m hm) (fun m hm ↦ hB.sw_le m hm) hC2 hΘ (hΦ 5 (by norm_num))
      hN hlit a hb
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hS2 (hX 5 (by norm_num))) le_rfl)

end NavierStokes.Nonuniqueness.FiniteRank
