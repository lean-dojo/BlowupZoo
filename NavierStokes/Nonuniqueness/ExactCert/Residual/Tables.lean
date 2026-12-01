/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualBetaCoefficients
public import NavierStokes.Nonuniqueness.Profile.ThetaConversionRows
public import CAS.Numerics.TrigTableQuadrature

/-!
# The angular tables of a residual program

## Motivation

Level 8 bounds the residual energy of its profile with a program that the kernel runs at every
node of an exact rule. The program reads stored tables for the angle `θ`, and level 8 fixes them
at 150 angular modes and 612 panels. The November profile has 350 angular modes. What must a set
of tables satisfy so that the same program is correct for `L` angular modes and `P` panels?

## The idea

`ThetaTables L P` collects the tables. They are the packed words of the trigonometric table of
mesh `P`, the rows of the four conversions of the second stage (conversion numerators and
quotient numerators over `2^(4L)`, swirl quotient weights and the identity), the rows of cosines
and sines at the `P + 1` nodes for the frequencies below `2 L + 2`, and upper bounds of the sine
weights. The structure also fixes the widths of the conversion slots, a bound of the quotient
numerators, a bound of the integer factors of the third stage and the bias of that stage.

`ThetaTables.Sound` says that every stored slot is the number it stands for, and that the widths
are large enough for the three stages of `CAS.Numerics.factorRow`. These are the facts that
level 8 proves for its own tables by kernel checks. What the program needs from the tables
follows from `Sound`. A stored node slot over `2^62` is a stored mode (`cos_mode`, `sin_mode`).
It is at most `2^63` (`natAbs_cos_le`, `natAbs_sin_le`). The stored modes are within `2^-62` of
the exact ones (`abs_modes_sub_le`). The error of one factor row is the error sum of its third
stage, which is at most `T.rowErr` (`thirdStageSum_le`).

## Main results

All for every `L`, every `P` and every `T : ThetaTables L P` (scope: all).

* `ThetaTables`, `ThetaTables.Sound`: the tables and what they must satisfy.
* `ThetaTables.rowErr`: the bound `(L + 1) cb 2^63 / 2^244` of the error of one factor row.
* `ThetaTables.Sound.cos_mode`, `sin_mode`, `natAbs_cos_le`, `natAbs_sin_le`,
  `abs_modes_sub_le`: the stored node rows as modes.
* `ThetaTables.Sound.one_le_cb`, `le_cb`, `sq_le_cb`, `four_mul_sq_le_cb`: the integer factors
  of the 16 angular families are at most `T.cb`.
* `thirdStageSum_le`: the third-stage error sum of at most `Q` terms is at most
  `Q cb 2^63 / 2^244`.

## Relations

Level 8's tables are `conversionLiteral150`, `quotientConversionLiteral150`,
`swirlQuotientLiteral150`, `identityLiteral150`, `thetaCosLiteral`, `thetaSinLiteral` and
`thetaWeightLiteral` of `NavierStokes.SpectralProfile`, with `L = 150`, `P = 612`, slots of 840
and 856 bits, the bounds `2^618` and `2^17` and the bias `2^272`. `thirdStageSum_le` is the
general form of `NavierStokes.SpectralProfile.sum_thirdStage_le`. The modes are
`NavierStokes.SpectralProfile.betaModesOf`, and `abs_modes_sub_le` is
`NavierStokes.SpectralProfile.abs_betaModesOf_sub_le`. `Residual.ThetaForms`,
`Residual.FactorBounds` and `Residual.Program` use `Sound`. `Residual.TableRows` proves its
fields from kernel checks.

## What stays open

Level 8's own tables are not shown here to satisfy `Sound`. Level 8 does not need it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.SpectralProfile

/-- The angular tables of a residual program with `L` angular modes and the `P + 1` nodes
`θ_n = n π / (2 P)`. Rows are packed: a row is one natural number that holds its slots side by
side. Nothing is assumed here; `ThetaTables.Sound` says what the entries must be. -/
structure ThetaTables (L P : ℕ) where
  /-- The packed 64-bit words of the trigonometric table of mesh `P`: `2^62 cos` and `2^62 sin`
  of `k π / (2 P)` for `k ≤ 4 P`, each with the offset `2^63`. -/
  lit : ℕ
  /-- The width of a slot of a conversion row. -/
  wc : ℕ
  /-- The width of a slot of a quotient row. -/
  wq : ℕ
  /-- A bound of the quotient numerators. -/
  qb : ℕ
  /-- A bound of the integer factors of the third stage. -/
  cb : ℕ
  /-- The bias of the coefficients of the third stage. -/
  bias : ℕ
  /-- Row `l < L` of the conversion numerators over `2^(4L)`: `L + 1` slots of width `wc`. -/
  conv : ℕ → ℕ
  /-- Row `l < L` of the quotient numerators over `2^(4L)`: `L` slots of width `wq`. -/
  quot : ℕ → ℕ
  /-- Row `l < L` of the swirl quotient weights: `L` slots of 240 bits. -/
  swirl : ℕ → ℕ
  /-- Row `l < L` of the identity: `L` slots of 240 bits. -/
  ident : ℕ → ℕ
  /-- Row `i < 2 L + 2` of `2^62 cos (i θ_n)` at the nodes: `P + 1` slots of 352 bits. -/
  cos : ℕ → ℕ
  /-- Row `i < 2 L + 2` of `2^62 sin (i θ_n)` at the nodes: `P + 1` slots of 352 bits. -/
  sin : ℕ → ℕ
  /-- Upper bounds of the sine weights at the nodes, as numerators over `P 2^100`. -/
  weight : ℕ → ℕ

variable {L P : ℕ}

/-- The bound of the error of one factor row of the program with the tables `T`, for every `L`
and `P`: `(L + 1) cb 2^63 / 2^244`. It is `151 / 2^164` for level 8 and `351 / 2^162` for 350
modes with `cb = 2^19`. -/
noncomputable def ThetaTables.rowErr (T : ThetaTables L P) : ℝ :=
  ((L + 1 : ℕ) : ℝ) * ((T.cb : ℝ) * 2 ^ 63) / 2 ^ 244

/-- The row error bound is nonnegative, for every `L`, `P` and `T`. -/
theorem ThetaTables.rowErr_nonneg (T : ThetaTables L P) : 0 ≤ T.rowErr := by
  unfold ThetaTables.rowErr
  positivity

/-- The facts about the tables `T`, for every `L` and `P`, that make the residual program
correct. Every stored slot is the number it stands for, and the widths are large enough for the
three stages of a factor row. Each field is a finite fact that the kernel can check for given
tables. The numbers `2^98` and `2^125` are the bounds of the first stage: the sum of the `β`
coefficients and the size of a data slot. -/
structure ThetaTables.Sound (T : ThetaTables L P) : Prop where
  /-- There is at least one panel. -/
  pos : 0 < P
  /-- Every stored pair of the trigonometric literal is the entry of `trigTable P 62`. -/
  table : ∀ k : Fin (4 * P + 1),
    pairedWordEntry (Binary64WordTree.ofPacked 64 (2 * (4 * P + 1)) T.lit) k = trigTable P 62 k
  /-- A conversion row fits its `L + 1` slots. -/
  conv_lt : ∀ l < L, T.conv l < 2 ^ (T.wc * (L + 1))
  /-- Slot `k` of the conversion row `l` is the conversion numerator over `2^(4L)`. -/
  conv_slot : ∀ l < L, ∀ k < L + 1, signedSlot T.wc k (T.conv l) = conversionNumerator L l k
  /-- A quotient row fits its `L` slots. -/
  quot_lt : ∀ l < L, T.quot l < 2 ^ (T.wq * L)
  /-- Slot `s` of the quotient row `l` is the quotient numerator over `2^(4L)`. -/
  quot_slot : ∀ l < L, ∀ s < L,
    signedSlot T.wq s (T.quot l) = quotientConversionNumerator L l s
  /-- The quotient numerators are at most `qb`. -/
  quot_le : ∀ l < L, ∀ s < L, quotientConversionNumerator L l s ≤ T.qb
  /-- A swirl row fits its `L` slots. -/
  swirl_lt : ∀ l < L, T.swirl l < 2 ^ (240 * L)
  /-- Slot `t` of the swirl row `l` is the weight of `cos (2tθ)` in `sin ((2l+1)θ) / sin θ`. -/
  swirl_slot : ∀ l < L, ∀ t < L, signedSlot 240 t (T.swirl l) = swirlQuotientWeight l t
  /-- An identity row fits its `L` slots. -/
  ident_lt : ∀ l < L, T.ident l < 2 ^ (240 * L)
  /-- Slot `t` of the identity row `l` is `1` for `t = l` and `0` otherwise. -/
  ident_slot : ∀ l < L, ∀ t < L, signedSlot 240 t (T.ident l) = if t = l then 1 else 0
  /-- A cosine row fits its `P + 1` slots. -/
  cos_lt : ∀ i < 2 * L + 2, T.cos i < 2 ^ (352 * (P + 1))
  /-- Slot `n` of the cosine row `i` is the cosine word of index `i n` modulo `4 P`. -/
  cos_slot : ∀ i < 2 * L + 2, ∀ n < P + 1,
    signedSlot 352 n (T.cos i) = signedSlot 64 (2 * (i * n % (4 * P))) T.lit
  /-- A sine row fits its `P + 1` slots. -/
  sin_lt : ∀ i < 2 * L + 2, T.sin i < 2 ^ (352 * (P + 1))
  /-- Slot `n` of the sine row `i` is the sine word of index `i n` modulo `4 P`. -/
  sin_slot : ∀ i < 2 * L + 2, ∀ n < P + 1,
    signedSlot 352 n (T.sin i) = signedSlot 64 (2 * (i * n % (4 * P)) + 1) T.lit
  /-- Every sine weight is at most its stored bound over `P 2^100`. -/
  weight_le : ∀ n < P + 1, quarterSinWeight P n ≤ (T.weight n : ℝ) / (P * 2 ^ 100)
  /-- The shift `4 L` of the conversion rows is below the width of their slots. -/
  shift_conv : 4 * L < T.wc
  /-- The shift `4 L` of the quotient rows is below the width of their slots. -/
  shift_quot : 4 * L < T.wq
  /-- The second stage fits the conversion slots. -/
  fit_conv : 2 * L * (2 ^ 98 * 2 ^ 125) * 2 ^ (4 * L + 1) < 2 ^ T.wc
  /-- The second stage fits the quotient slots. -/
  fit_quot : 2 * L * (2 ^ 98 * 2 ^ 125) * T.qb < 2 ^ T.wq
  /-- The second stage fits the 240-bit slots of the swirl and identity rows. -/
  fit_small : 2 * L * (2 ^ 98 * 2 ^ 125) * 2 < 2 ^ 240
  /-- The third stage fits its 352-bit slots after the conversion rows. -/
  node_conv : 2 * (L + 1) * (T.cb * 2 ^ (T.wc - 1 - 4 * L)) * 2 ^ 63 < 2 ^ 352
  /-- The third stage fits its 352-bit slots after the quotient rows. -/
  node_quot : 2 * L * (T.cb * 2 ^ (T.wq - 1 - 4 * L)) * 2 ^ 63 < 2 ^ 352
  /-- The third stage fits its 352-bit slots after the swirl and identity rows. -/
  node_small : 2 * L * (T.cb * 2 ^ 239) * 2 ^ 63 < 2 ^ 352
  /-- The bias of the third stage covers its coefficients after the conversion rows. -/
  bias_conv : T.cb * 2 ^ (T.wc - 1 - 4 * L) ≤ T.bias
  /-- The bias of the third stage covers its coefficients after the quotient rows. -/
  bias_quot : T.cb * 2 ^ (T.wq - 1 - 4 * L) ≤ T.bias
  /-- The bias of the third stage covers its coefficients after the swirl and identity rows. -/
  bias_small : T.cb * 2 ^ 239 ≤ T.bias
  /-- The integer factors of the angular families, at most `(2 L + 1)^2`, are at most `cb`. -/
  factor_le : (2 * L + 1) ^ 2 ≤ T.cb

variable {T : ThetaTables L P}

/-- For sound tables, every `L` and `P`, the stored modes at the node `n` are within `2^-62` of
`cos (k θ_n)` and `sin (k θ_n)`, for every frequency `k` and every `n`. -/
theorem ThetaTables.Sound.abs_modes_sub_le (hT : T.Sound) (n : ℕ) (i : Fin 2) (k : ℕ) :
    |betaModesOf P T.lit n i k - trigMode i (k * (n * Real.pi / (2 * P)))| ≤ 1 / 2 ^ 62 :=
  abs_betaModesOf_sub_le hT.pos rfl hT.table n i k

/-- For sound tables, slot `n ≤ P` of the cosine row `i < 2 L + 2` over `2^62` is the stored
cosine mode of frequency `i` at the node `n`. -/
theorem ThetaTables.Sound.cos_mode (hT : T.Sound) {i n : ℕ} (hi : i < 2 * L + 2)
    (hn : n < P + 1) :
    (signedSlot 352 n (T.cos i) : ℝ) / 2 ^ 62 = betaModesOf P T.lit n 0 i := by
  rw [hT.cos_slot i hi n hn, betaModesOf]
  norm_num [betaWord, signedSlot, slotBias_succ 63]

/-- For sound tables, slot `n ≤ P` of the sine row `i < 2 L + 2` over `2^62` is the stored sine
mode of frequency `i` at the node `n`. -/
theorem ThetaTables.Sound.sin_mode (hT : T.Sound) {i n : ℕ} (hi : i < 2 * L + 2)
    (hn : n < P + 1) :
    (signedSlot 352 n (T.sin i) : ℝ) / 2 ^ 62 = betaModesOf P T.lit n 1 i := by
  rw [hT.sin_slot i hi n hn, betaModesOf]
  norm_num [betaWord, signedSlot, slotBias_succ 63]

/-- For sound tables, every slot `n ≤ P` of a cosine row `i < 2 L + 2` is at most `2^63` in
absolute value. -/
theorem ThetaTables.Sound.natAbs_cos_le (hT : T.Sound) {i n : ℕ} (hi : i < 2 * L + 2)
    (hn : n < P + 1) : (signedSlot 352 n (T.cos i)).natAbs ≤ 2 ^ 63 := by
  rw [hT.cos_slot i hi n hn]
  exact (natAbs_signedSlot_le_slotBias 64 _ _).trans_eq (slotBias_succ 63)

/-- For sound tables, every slot `n ≤ P` of a sine row `i < 2 L + 2` is at most `2^63` in
absolute value. -/
theorem ThetaTables.Sound.natAbs_sin_le (hT : T.Sound) {i n : ℕ} (hi : i < 2 * L + 2)
    (hn : n < P + 1) : (signedSlot 352 n (T.sin i)).natAbs ≤ 2 ^ 63 := by
  rw [hT.sin_slot i hi n hn]
  exact (natAbs_signedSlot_le_slotBias 64 _ _).trans_eq (slotBias_succ 63)

/-- For sound tables, the factor `1` is at most `cb`. -/
theorem ThetaTables.Sound.one_le_cb (hT : T.Sound) : 1 ≤ T.cb :=
  (Nat.one_le_pow _ _ (by omega)).trans hT.factor_le

/-- For sound tables, the square of a number `x ≤ 2 L + 1` is at most `cb`. -/
theorem ThetaTables.Sound.sq_le_cb (hT : T.Sound) {x : ℕ} (hx : x ≤ 2 * L + 1) :
    x ^ 2 ≤ T.cb :=
  (Nat.pow_le_pow_left hx 2).trans hT.factor_le

/-- For sound tables, a number `x ≤ 2 L + 1` is at most `cb`. -/
theorem ThetaTables.Sound.le_cb (hT : T.Sound) {x : ℕ} (hx : x ≤ 2 * L + 1) : x ≤ T.cb :=
  (Nat.le_self_pow (by norm_num) x).trans (hT.sq_le_cb hx)

/-- For sound tables, the factor `4 k^2` with `k ≤ L` is at most `cb`. -/
theorem ThetaTables.Sound.four_mul_sq_le_cb (hT : T.Sound) {k : ℕ} (hk : k ≤ L) :
    4 * k ^ 2 ≤ T.cb :=
  calc 4 * k ^ 2 = (2 * k) ^ 2 := by ring
    _ ≤ T.cb := hT.sq_le_cb (by omega)

/-- **The error sum of the third stage.** For `q₂ ≤ Q` terms with integer factors `c k` at most
`cb` and node slots `G k` at most `2^63` in absolute value, the sum `Σ_k |c k| |G k| / 2^244` is
at most `Q cb 2^63 / 2^244`. This holds for all `q₂`, `Q` and `cb`. -/
theorem thirdStageSum_le {q₂ Q cb : ℕ} (hq : q₂ ≤ Q) {c G : ℕ → ℤ}
    (hc : ∀ k < q₂, (c k).natAbs ≤ cb) (hG : ∀ k < q₂, (G k).natAbs ≤ 2 ^ 63) :
    ∑ k ∈ range q₂, |(c k : ℝ)| * |(G k : ℝ)| / 2 ^ 244 ≤
      (Q : ℝ) * ((cb : ℝ) * 2 ^ 63) / 2 ^ 244 := by
  calc ∑ k ∈ range q₂, |(c k : ℝ)| * |(G k : ℝ)| / 2 ^ 244
      ≤ ∑ _k ∈ range q₂, ((cb : ℝ) * 2 ^ 63) / 2 ^ 244 := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk' := mem_range.mp hk
        have h1 : |(c k : ℝ)| ≤ cb := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hc k hk'
        have h2 : |(G k : ℝ)| ≤ 2 ^ 63 := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hG k hk'
        exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          (by positivity)
    _ = (q₂ : ℝ) * ((cb : ℝ) * 2 ^ 63) / 2 ^ 244 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ (Q : ℝ) * ((cb : ℝ) * 2 ^ 63) / 2 ^ 244 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (by positivity)) (by positivity)

end NavierStokes.Nonuniqueness.Exact.Residual
