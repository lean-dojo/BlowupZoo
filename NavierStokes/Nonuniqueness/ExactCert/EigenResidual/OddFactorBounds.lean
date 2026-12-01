/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddForms

/-!
# The error of a packed factor row of the stored odd field

## Motivation

The row program evaluates each factor of the stored odd field at a node `β_j` by a packed sum in
three stages (`CAS.Numerics.factorRow`): data rows against `β` coefficients, then the conversion
rows of the odd layout, then the node rows of the profile's tables. How far is slot `n` of the
result from the triple sum it stands for?

## The idea

SymLean's `abs_sub_factorRow_le` bounds the error of one factor row by the sum of its third
stage, as long as the three stages fit their slots. The conversion rows are those of sound
tables `O : OddTables L`, so their slots are the conversion numerators, the quotient numerators,
the swirl weights `2` or `0` and the identity. The node rows, the bias of the third stage and
the bound `cb` of the integer factors are those of sound tables `T : ThetaTables Lp P` of the
profile, with `L ≤ Lp`. The inequalities between the widths of `O`, the sizes `Kc`, `Kq` of its
numerators and the numbers of `T` are collected in `OddTables.Fits`; for given tables the kernel
decides them. The error is then at most `T.rowErr`, the row error of the profile's tables. There
is one statement for each of the four conversion tables.

## Main results

All for sound tables `O : OddTables L` and `T : ThetaTables Lp P` with `L ≤ Lp` and
`O.Fits T Kc Kq`, every number `M'` of data rows and every node `n ≤ P` (scope: all).

* `OddTables.Fits`: the inequalities between the widths and the sizes.
* `OddTables.Sound.natAbs_conv_le`, `natAbs_quot_le`, `natAbs_swirl_le`, `natAbs_ident_le`:
  the sizes of the slots.
* `OddTables.Sound.abs_sub_factorRow_conv_le`, `abs_sub_factorRow_quot_le`,
  `abs_sub_factorRow_swirl_le`, `abs_sub_factorRow_ident_le`: the four error bounds.

## Relations

These are the twins of `ThetaTables.Sound.abs_sub_factorRow_conv_le` and its three companions
(`ExactCert/Residual/FactorBounds.lean`), with the conversion tables of the odd layout in the
second stage. The error sum is bounded by `thirdStageSum_le`. `EigenResidual.FactorErrors`
applies one of the four to each of the 29 factor rows of `eigenSpec`.

## What stays open

The four private lemmas at the head of this module (the fits of the first two stages and the
node slots) are copies of the private lemmas of `Residual.FactorBounds`, with `Lp` for `L`.
Making those public rebuilds the certificate of (4.65); the copies should go when that
certificate is next rebuilt.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

variable {Lp L P : ℕ}

/-- The inequalities that the three stages of a factor row of the odd layout need: the sizes
`Kc`, `Kq` of the conversion and quotient numerators, the shifts below the widths of `O`, the
fit of the second stage in the slots of `O`, the fit of the third stage in 352 bits with the
bound `T.cb` of the integer factors, and the bias `T.bias` of the third stage. -/
structure OddTables.Fits (O : OddTables L) (T : ThetaTables Lp P) (Kc Kq : ℕ) : Prop where
  /-- The conversion numerators are at most `Kc`. -/
  conv_le : ∀ l < L, ∀ k < L, oddConversionNumerator L l k ≤ Kc
  /-- The quotient numerators are at most `Kq`. -/
  quot_le : ∀ l < L, ∀ s < L, oddQuotientNumerator L l s ≤ Kq
  /-- The shift `4 L` of the conversion rows is below the width of their slots. -/
  shift_conv : 4 * L < O.wc
  /-- The shift `4 L` of the quotient rows is below the width of their slots. -/
  shift_quot : 4 * L < O.wq
  /-- The second stage fits the conversion slots. -/
  fit_conv : 2 * L * (2 ^ 98 * 2 ^ 125) * Kc < 2 ^ O.wc
  /-- The second stage fits the quotient slots. -/
  fit_quot : 2 * L * (2 ^ 98 * 2 ^ 125) * Kq < 2 ^ O.wq
  /-- The second stage fits the 240-bit slots of the swirl and identity rows. -/
  fit_small : 2 * L * (2 ^ 98 * 2 ^ 125) * 2 < 2 ^ 240
  /-- The third stage fits its 352-bit slots after the conversion rows. -/
  node_conv : 2 * L * (T.cb * 2 ^ (O.wc - 1 - 4 * L)) * 2 ^ 63 < 2 ^ 352
  /-- The third stage fits its 352-bit slots after the quotient rows. -/
  node_quot : 2 * L * (T.cb * 2 ^ (O.wq - 1 - 4 * L)) * 2 ^ 63 < 2 ^ 352
  /-- The third stage fits its 352-bit slots after the swirl and identity rows. -/
  node_small : 2 * L * (T.cb * 2 ^ 239) * 2 ^ 63 < 2 ^ 352
  /-- The bias of the third stage covers its coefficients after the conversion rows. -/
  bias_conv : T.cb * 2 ^ (O.wc - 1 - 4 * L) ≤ T.bias
  /-- The bias of the third stage covers its coefficients after the quotient rows. -/
  bias_quot : T.cb * 2 ^ (O.wq - 1 - 4 * L) ≤ T.bias
  /-- The bias of the third stage covers its coefficients after the swirl and identity rows. -/
  bias_small : T.cb * 2 ^ 239 ≤ T.bias

variable {T : ThetaTables Lp P} {O : OddTables L}

/-- The first stage fits its 224-bit slots when the sum of the coefficient bounds is below
`2^98` and a data slot is at most `2^125`. -/
private theorem firstStage_lt {M' Rb : ℕ} (hRb : M' * Rb < 2 ^ 98) :
    2 * M' * Rb * 2 ^ 125 < 2 ^ 224 := by
  calc 2 * M' * Rb * 2 ^ 125 = M' * Rb * 2 ^ 126 := by ring
    _ < 2 ^ 98 * 2 ^ 126 := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
    _ = 2 ^ 224 := by norm_num

/-- The second stage fits slots of width `w` when it does for the first-stage bound
`2^98 2^125`. -/
private theorem secondStage_lt {L M' Rb Kb w : ℕ} (hRb : M' * Rb < 2 ^ 98)
    (h : 2 * L * (2 ^ 98 * 2 ^ 125) * Kb < 2 ^ w) :
    2 * L * (M' * Rb * 2 ^ 125) * Kb < 2 ^ w :=
  (Nat.mul_le_mul_right Kb (Nat.mul_le_mul_left (2 * L)
    (Nat.mul_le_mul_right (2 ^ 125) hRb.le))).trans_lt h

/-- For sound tables, the node slots `n ≤ P` of the rows `G (g k)`, where `G` is the cosine or
the sine table and `g k < 2 Lp + 2`, are at most `2^63` in absolute value. -/
private theorem natAbs_node_le (hT : T.Sound) {G g : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) {q₂ : ℕ} (hg : ∀ k < q₂, g k < 2 * Lp + 2) :
    ∀ n < P + 1, ∀ k < q₂, (signedSlot 352 n (G (g k))).natAbs ≤ 2 ^ 63 := by
  intro n hn k hk
  rcases hG with rfl | rfl
  · exact hT.natAbs_cos_le (hg k hk) hn
  · exact hT.natAbs_sin_le (hg k hk) hn

/-- For sound tables, the rows `G (g k)`, where `G` is the cosine or the sine table and
`g k < 2 Lp + 2`, fit their `P + 1` slots of 352 bits. -/
private theorem node_lt (hT : T.Sound) {G g : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) {q₂ : ℕ} (hg : ∀ k < q₂, g k < 2 * Lp + 2) :
    ∀ k < q₂, G (g k) < 2 ^ (352 * (P + 1)) := by
  intro k hk
  rcases hG with rfl | rfl
  · exact hT.cos_lt _ (hg k hk)
  · exact hT.sin_lt _ (hg k hk)

/-- For sound tables and conversion numerators at most `Kc`, every slot of a conversion row is
at most `Kc` in absolute value. -/
theorem OddTables.Sound.natAbs_conv_le (hO : O.Sound) {Kc : ℕ}
    (h : ∀ l < L, ∀ k < L, oddConversionNumerator L l k ≤ Kc) :
    ∀ l < L, ∀ k < L, (signedSlot O.wc k (O.conv l)).natAbs ≤ Kc := fun l hl k hk ↦ by
  rw [hO.conv_slot l hl k hk, Int.natAbs_natCast]
  exact h l hl k hk

/-- For sound tables and quotient numerators at most `Kq`, every slot of a quotient row is at
most `Kq` in absolute value. -/
theorem OddTables.Sound.natAbs_quot_le (hO : O.Sound) {Kq : ℕ}
    (h : ∀ l < L, ∀ s < L, oddQuotientNumerator L l s ≤ Kq) :
    ∀ l < L, ∀ s < L, (signedSlot O.wq s (O.quot l)).natAbs ≤ Kq := fun l hl s hs ↦ by
  rw [hO.quot_slot l hl s hs, Int.natAbs_natCast]
  exact h l hl s hs

/-- For sound tables, every slot of a swirl row is at most `2` in absolute value. -/
theorem OddTables.Sound.natAbs_swirl_le (hO : O.Sound) :
    ∀ l < L, ∀ t < L, (signedSlot 240 t (O.swirl l)).natAbs ≤ 2 := fun l hl t ht ↦ by
  rw [hO.swirl_slot l hl t ht]
  split_ifs <;> decide

/-- For sound tables, every slot of an identity row is at most `1` in absolute value. -/
theorem OddTables.Sound.natAbs_ident_le (hO : O.Sound) :
    ∀ l < L, ∀ t < L, (signedSlot 240 t (O.ident l)).natAbs ≤ 1 := fun l hl t ht ↦ by
  rw [hO.ident_slot l hl t ht]
  split_ifs <;> decide

/-- **The error of a factor row with the conversion rows of the odd layout**, for sound tables
`O` with `L` modes and `T` with `Lp ≥ L` modes and `P` panels: if `approx` is the triple sum of
the data slots over `2^120`, the `β` coefficients over `2^62`, the conversion slots over
`2^(4L)`, the integer factors and the node slots over `2^62`, then slot `n ≤ P` of the factor
row over `2^244` is within `T.rowErr` of `approx`. -/
theorem OddTables.Sound.abs_sub_factorRow_conv_le (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {M' α₁ Rb : ℕ} {R D cp cn g G : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L, g k < 2 * Lp + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range L, (signedSlot O.wc k (O.conv l) : ℝ) / 2 ^ (4 * L) *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D O.wc L O.conv
        (4 * L) 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := Kc) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hO.conv_lt
    (node_lt hT hG hg) hD hR (hO.natAbs_conv_le hF.conv_le)
    hc (natAbs_node_le hT hG hg) hF.shift_conv (firstStage_lt hRb)
    (secondStage_lt hRb hF.fit_conv) hF.node_conv hF.bias_conv).trans
    (thirdStageSum_le (show L ≤ Lp + 1 by omega) hc (natAbs_node_le hT hG hg n hn))

/-- **The error of a factor row with the quotient rows of the odd layout**, for sound tables
`O` with `L` modes and `T` with `Lp ≥ L` modes and `P` panels: if `approx` is the triple sum of
the data slots over `2^120`, the `β` coefficients over `2^62`, the quotient slots over
`2^(4L)`, the integer factors and the node slots over `2^62`, then slot `n ≤ P` of the factor
row over `2^244` is within `T.rowErr` of `approx`. -/
theorem OddTables.Sound.abs_sub_factorRow_quot_le (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {M' α₁ Rb : ℕ} {R D cp cn g G : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L, g k < 2 * Lp + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range L, (signedSlot O.wq k (O.quot l) : ℝ) / 2 ^ (4 * L) *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D O.wq L O.quot
        (4 * L) 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := Kq) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hO.quot_lt
    (node_lt hT hG hg) hD hR (hO.natAbs_quot_le hF.quot_le)
    hc (natAbs_node_le hT hG hg) hF.shift_quot (firstStage_lt hRb)
    (secondStage_lt hRb hF.fit_quot) hF.node_quot hF.bias_quot).trans
    (thirdStageSum_le (show L ≤ Lp + 1 by omega) hc (natAbs_node_le hT hG hg n hn))

/-- **The error of a factor row with the swirl rows of the odd layout**, for sound tables `O`
with `L` modes and `T` with `Lp ≥ L` modes and `P` panels: if `approx` is the triple sum of the
data slots over `2^120`, the `β` coefficients over `2^62`, the swirl weights, the integer
factors and the node slots over `2^62`, then slot `n ≤ P` of the factor row over `2^244` is
within `T.rowErr` of `approx`. -/
theorem OddTables.Sound.abs_sub_factorRow_swirl_le (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {M' α₁ Rb : ℕ} {R D cp cn g G : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L, g k < 2 * Lp + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range L, (signedSlot 240 k (O.swirl l) : ℝ) / 2 ^ 0 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D 240 L O.swirl
        0 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := 2) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hO.swirl_lt
    (node_lt hT hG hg) hD hR hO.natAbs_swirl_le
    hc (natAbs_node_le hT hG hg) (by norm_num) (firstStage_lt hRb)
    (secondStage_lt hRb hF.fit_small) hF.node_small hF.bias_small).trans
    (thirdStageSum_le (show L ≤ Lp + 1 by omega) hc (natAbs_node_le hT hG hg n hn))

/-- **The error of a factor row with the identity rows of the odd layout**, for sound tables
`O` with `L` modes and `T` with `Lp ≥ L` modes and `P` panels: if `approx` is the triple sum of
the data slots over `2^120`, the `β` coefficients over `2^62`, the identity, the integer
factors and the node slots over `2^62`, then slot `n ≤ P` of the factor row over `2^244` is
within `T.rowErr` of `approx`. -/
theorem OddTables.Sound.abs_sub_factorRow_ident_le (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    {Kc Kq : ℕ} (hF : O.Fits T Kc Kq) {M' α₁ Rb : ℕ} {R D cp cn g G : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L, g k < 2 * Lp + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range L, (signedSlot 240 k (O.ident l) : ℝ) / 2 ^ 0 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D 240 L O.ident
        0 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := 1) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hO.ident_lt
    (node_lt hT hG hg) hD hR hO.natAbs_ident_le
    hc (natAbs_node_le hT hG hg) (by norm_num) (firstStage_lt hRb)
    (secondStage_lt hRb ((Nat.mul_le_mul_left _ (by norm_num)).trans_lt hF.fit_small))
    hF.node_small hF.bias_small).trans
    (thirdStageSum_le (show L ≤ Lp + 1 by omega) hc (natAbs_node_le hT hG hg n hn))

end NavierStokes.Nonuniqueness.Exact.EigenResidual
