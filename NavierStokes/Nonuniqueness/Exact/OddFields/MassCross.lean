/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.FiniteRank.NodeGramCross
public import NavierStokes.Nonuniqueness.Exact.OddFields.MassRows
public import Upstream.SymLean.Numerics.SinWeightLower
public import Upstream.PDEAtlas.Analysis.Scalar.ScaledCentre
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The mass pairing of two stored odd fields from rounded rows, from both sides

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs the numbers
`b_j = ∫ ⟨Φ_j, v̄⟩` to be small and a lower bound of a squared norm. Both are single entries of
the mass Gram matrix of stored odd fields. The mass programs of this layout bound the quadratic
form of that matrix from above only (`integral_inner_sum_le_rowGramOf`,
`Exact/OddFields/MassRows.lean`), which is what (4.81) asks. How far is one entry
`∫ ⟨v_i, v_j⟩` from the number that the kernel computes from the rounded first-stage rows of
the two fields?

## The idea

The general statement is `FiniteRank.abs_sub_rowGramOf_le_of_eq_mul_nodeGramOf`
(`Exact/FiniteRank/NodeGramCross.lean`). Beyond the data of the upper bound it asks three facts
of a layout.

The row weights are close to the weights of the rule from above. Level 8's weight
`massTanWeight` is `2^64 (s + 1)² / (c - 1)²` rounded up, for the words `s`, `c` of the sine
and the cosine on the grid `2⁻⁶²`. Each word is within one unit of its value, and both values
are at least `2^62 / 606 > 2^52`. So `s + 1 ≤ (1 + 2⁻⁵⁰) 2^62 sin β` and
`c - 1 ≥ (1 - 2⁻⁵⁰) 2^62 cos β`, and the quotient is at most
`((1 + 2⁻⁵⁰) / (1 - 2⁻⁵⁰))² tan² β`. The unit of the rounding is at most `2⁻⁴¹ tan² β` on this
scale, because `tan β ≥ 1/606`. Together the weight is at most `(1 + 2⁻⁴⁰) tan² β`.

The integer matrices are close to the Gram numbers entry by entry. The radial and the polar
matrix are diagonal and rounded up, so a diagonal entry lies between `2^193` times the scaled
Gram number and that number plus `1`. A swirl entry is within `1/2` of it, and its diagonal is
raised by `75`. So every entry is within `2^8`.

The rounded slots are at most `2^66` in absolute value. This is level 8's
`FiniteRank.abs_massRounded_le`.

## Main results

* `FiniteRank.massTanWeight_le` (scope: all sound literals of the words of the rule 606, all
  interior indices `0 < a' < 606`): `massTanWeight lit a' / 2^64 ≤ (1 + 2⁻⁴⁰) tan²(a' π / 1212)`.
* `FiniteRank.massOmega_le_mul` (all sound literals, all 304 rows of the mass rule): the row
  weight `massOmega lit a` is at most `1 + 2⁻⁴⁰` times the trapezoid weight times the square
  of level 8's factor `massNodeT a`.
* `angularDiag_le_mul_angularGram_add_one` (the radial and the polar component, all columns
  `l`): a diagonal entry of the integer matrix is at most `2^193` times the scaled Gram number
  plus `1`.
* `abs_mul_angularGram_sub_angularEntry_le` (all three components, all columns `l`, `l'`):
  every entry of the integer matrix `angularEntry` is within `2^8` of `2^193` times the scaled
  Gram number.
* `abs_mul_sum_partPhi_sub_angularEntry_le` (construction: the matrix `angularEntry` on 150
  columns and the sine rule with 612 intervals; all three components, all pairs of columns):
  the same with the Gram number written as the sine rule on the scaled angular parts of the
  two tables of the component.
* `FiniteRank.abs_cast_massRounded_le` (all rows, all slots): the rounded slots are at most
  `2^66` in absolute value as real numbers, the real form of level 8's `abs_massRounded_le`.
* `abs_integral_inner_sub_rowGramOf_le` (all families of `n` stored odd fields with 300 by 150
  modes of one positive scale, all rows whose node values are within `δ j p` of
  `massNodeValue`, a sound literal of the words of the rule 606, all pairs `i`, `j`): the mass
  pairing `∫ ⟨v_i, v_j⟩` is within an explicit bound of `4π s³` times the row-weighted sum of
  the integer row Gram entries.
* `sum_parts_sq` (all real `x`): six equal squares, one for each part `p : Fin 2 × Fin 3`, add
  up to `6 x²`. It gives the hypotheses `hδi`, `hδj` of the statement above for node errors
  that do not depend on the part, with any `Δ` such that `6 x² ≤ Δ²`.
* `FiniteRank.sum_massOmega_div_mul_rowGramOf_eq`, `FiniteRank.rowSumOf_congr` (all literals,
  rows, columns and pairs): the row-weighted sum of one row Gram entry is
  `π / (606 · 2⁶⁵ K)` times the integer row sum `rowSumOf`, and `rowSumOf` depends on the rows
  of the two fields only.
* `abs_le_of_abs_sub_four_pi_mul_le`, `le_of_abs_sub_four_pi_mul_le` (all real numbers): from
  `|I - 4π q y| ≤ 4π q E`, a bound of `|I|` from a bound of `|y|`, and a lower bound of `I` from
  a lower bound of `y`, with `3.141592 < π < 3.141593`.

## Relations

`massTanWeight_le` and `massOmega_le_mul` are the other sides of level 8's
`tan_sq_le_massTanWeight` (`Profile/FiniteRank/MassGramCheck.lean`) and
`quarterTrapezoidWeight_mul_massNodeT_sq_le` (`Profile/FiniteRank/MassBound.lean`). The private
`massTanWeight_words` reads the two words as the proof of `tan_sq_le_massTanWeight` does, and
takes the rounding from `CAS.Numerics.natCast_ceilDiv_le`
(`Upstream/SymLean/Numerics/SinWeightLower.lean`, staged). The lower sides of the diagonal
entries are `angularGram_zero_div_le`, `angularGram_one_div_le`, and the swirl entries are
`abs_angularGram_sub_swirlEntry_le` (`Exact/OddFields/AngularMatrix.lean`); the sine rule on
the scaled angular parts is `sum_quarterSinWeight_mul_partPhi_mul`
(`Exact/OddFields/MassRows.lean`). The pairing `abs_integral_inner_sub_rowGramOf_le` is
`FiniteRank.abs_sub_rowGramOf_le_of_eq_mul_nodeGramOf` with `nodeGramOf_roundedTableV_self_le`
(`Exact/FiniteRank/NodeGramCross.lean`), the exact rule
`CandidateCoefficients.integral_inner_cartesianVelocity_eq_nodeGramOf`
(`Exact/Candidates/OddGramSplit.lean`) and `partNodeValue_eq_massNodeT_mul`
(`Exact/OddFields/ColumnSums.lean`), with the data of `integral_inner_sum_le_rowGramOf`.
`massOmega_le_mul`, `abs_mul_sum_partPhi_sub_angularEntry_le` and
`FiniteRank.abs_cast_massRounded_le`, the cast of level 8's `abs_massRounded_le`, are the
hypotheses `hωε`, `hdev` and `hB` of the general statement. The
hypothesis `hδ` is `abs_massNodeValue_sub_roundedPartV_le` (`Exact/OddFields/StageSound.lean`).
`abs_le_of_abs_sub_four_pi_mul_le` and `le_of_abs_sub_four_pi_mul_le` are the cases
`c = 4π q`, `c₀ = 4 · 3.141592 · q`, `c' = 4 · 3.141593 · q` of
`PDE.Analysis.abs_le_mul_add_of_abs_sub_mul_le` and
`PDE.Analysis.mul_sub_mul_le_of_abs_sub_mul_le`
(`Upstream/PDEAtlas/Analysis/Scalar/ScaledCentre.lean`), with Mathlib's `Real.pi_gt_d6` and
`Real.pi_lt_d6`.

## What stays open

The numbers `Bᵢ`, `Δᵢ`, `S` are bounds that the caller supplies, and the row-weighted sums of
the row Gram entries are not evaluated here. The instance for the 25 odd inverse fields of
November and the raw eigenfunction gets them from kernel checks: it is
`ExactCert/OddFields/CrossFinal.lean`, with `|b_j| ≤ 1.9·10⁻⁵` (`abs_massPhiVbar_le`) and
`0.999998 ≤ ‖v_raw‖² ≤ 1.000002` (`le_integral_inner_rawEigenfunction`,
`integral_inner_rawEigenfunction_le`), which the proof of (4.82) uses
(`OddMatrix.grad_amplification_le`, `ExactCert/OddMatrix/GradientTest.lean`).
`ExactCert/OddMatrix/MassEnclosure.lean` applies the same statement to the pairs of the 25 fields
and encloses the matrix `H`. (4.82) is not proved in this module. The gradient form of this layout
has no statement from both sides.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics CAS.Analysis Finset

/-! ### The row weights from above -/

/-- **A quotient of squares with small relative errors.** Let `S, C ≥ m > 0` and `0 ≤ η < 1`
with `2 ≤ η m`, let `0 ≤ x ≤ S + 2` and `y ≥ C - 2`, and let `S / C = T`. If `δ ≤ ε₂ T²` and
`((1 + η) / (1 - η))² + ε₂ ≤ 1 + ε`, then `x² / y² + δ ≤ (1 + ε) T²`. The two errors `2` are at
most `η S` and `η C`, so `x ≤ (1 + η) S` and `y ≥ (1 - η) C`. -/
private theorem sq_div_sq_add_le {x y S C m η δ ε₂ ε T : ℝ} (hx0 : 0 ≤ x) (hm : 0 < m)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hηm : 2 ≤ η * m) (hSm : m ≤ S) (hCm : m ≤ C)
    (hx : x ≤ S + 2) (hy : C - 2 ≤ y) (hT : S / C = T) (hδ : δ ≤ ε₂ * T ^ 2)
    (hnum : ((1 + η) / (1 - η)) ^ 2 + ε₂ ≤ 1 + ε) :
    x ^ 2 / y ^ 2 + δ ≤ (1 + ε) * T ^ 2 := by
  have hqC : 0 < (1 - η) * C := mul_pos (sub_pos.mpr hη1) (hm.trans_le hCm)
  have hηS : η * m ≤ η * S := mul_le_mul_of_nonneg_left hSm hη0
  have hηC : η * m ≤ η * C := mul_le_mul_of_nonneg_left hCm hη0
  have hx' : x ≤ (1 + η) * S := by linarith only [hx, hηm, hηS]
  have hy' : (1 - η) * C ≤ y := by linarith only [hy, hηm, hηC]
  have h1 : x ^ 2 / y ^ 2 ≤ ((1 + η) * S) ^ 2 / ((1 - η) * C) ^ 2 :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hx0 hx' 2) (pow_pos hqC 2)
      (pow_le_pow_left₀ hqC.le hy' 2)
  have h2 : ((1 + η) * S) ^ 2 / ((1 - η) * C) ^ 2 = ((1 + η) / (1 - η)) ^ 2 * T ^ 2 := by
    rw [← div_pow, mul_div_mul_comm, mul_pow, hT]
  calc x ^ 2 / y ^ 2 + δ ≤ ((1 + η) / (1 - η)) ^ 2 * T ^ 2 + ε₂ * T ^ 2 :=
        add_le_add (h1.trans_eq h2) hδ
    _ = (((1 + η) / (1 - η)) ^ 2 + ε₂) * T ^ 2 := (add_mul _ _ _).symm
    _ ≤ (1 + ε) * T ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg T)

/-- **The words behind a row weight.** For a sound literal of the words of the rule 606 and an
interior index `0 < a' < 606`, with `β = a' π / 1212`: the sine and the cosine of `β` are at
least `1/606`, and there are real numbers `s`, `c` within `1` of `2^62 sin β` and `2^62 cos β`
with `massTanWeight lit a' ≤ (s + 1)² 2^64 / (c - 1)² + 1`. The numbers are the two words
without their offset `2^63`. They are read as in the proof of level 8's
`tan_sq_le_massTanWeight`, and a quotient rounded up is at most the quotient plus one. -/
private theorem massTanWeight_words {lit a' : ℕ} (hlit : WordsSound 606 lit) (h0 : 0 < a')
    (h1 : a' < 606) :
    1 / 606 ≤ Real.sin (a' * Real.pi / (2 * 606)) ∧
      1 / 606 ≤ Real.cos (a' * Real.pi / (2 * 606)) ∧
      ∃ s c : ℝ, |s - 2 ^ 62 * Real.sin (a' * Real.pi / (2 * 606))| ≤ 1 ∧
        |c - 2 ^ 62 * Real.cos (a' * Real.pi / (2 * 606))| ≤ 1 ∧
        (massTanWeight lit a' : ℝ) ≤ (s + 1) ^ 2 * 2 ^ 64 / (c - 1) ^ 2 + 1 := by
  set β := (a' : ℝ) * Real.pi / (2 * 606)
  have hπ := Real.pi_pos
  have ha0 : (1 : ℝ) ≤ a' := by exact_mod_cast h0
  have ha1 : (a' : ℝ) ≤ 605 := by exact_mod_cast (by omega : a' ≤ 605)
  have hβ0 : Real.pi / 1212 ≤ β := by
    simp only [β]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have hβ1 : β ≤ Real.pi / 2 - Real.pi / 1212 := by
    simp only [β]; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hsin : 1 / 606 ≤ Real.sin β := by
    have := Real.mul_le_sin (by positivity : 0 ≤ β) (by linarith)
    calc (1 : ℝ) / 606 = 2 / Real.pi * (Real.pi / 1212) := by field_simp; ring
      _ ≤ 2 / Real.pi * β := mul_le_mul_of_nonneg_left hβ0 (by positivity)
      _ ≤ _ := this
  have hcos : 1 / 606 ≤ Real.cos β := by
    rw [← Real.sin_pi_div_two_sub]
    have := Real.mul_le_sin (by linarith : 0 ≤ Real.pi / 2 - β) (by linarith)
    calc (1 : ℝ) / 606 = 2 / Real.pi * (Real.pi / 1212) := by field_simp; ring
      _ ≤ 2 / Real.pi * (Real.pi / 2 - β) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := this
  obtain ⟨hc, hs⟩ := hlit a' (by omega)
  rw [show ((a' : ℕ) : ℝ) * Real.pi / (2 * (606 : ℕ)) = β by push_cast; rfl] at hc hs
  set sw := signedSlot 64 (2 * a' + 1) lit
  set cw := signedSlot 64 (2 * a') lit
  have hsw : sinWord 606 lit a' = sw + 2 ^ 63 := by
    simp only [sw, signedSlot, sinWord, slotBias_succ 63,
      Nat.mod_eq_of_lt (by omega : a' < 4 * 606)]
    ring
  have hcw : cosWord 606 lit a' = cw + 2 ^ 63 := by
    simp only [cw, signedSlot, cosWord, slotBias_succ 63,
      Nat.mod_eq_of_lt (by omega : a' < 4 * 606)]
    ring
  have h62 : (2 : ℝ) ^ 62 / 606 ≥ 4 := by norm_num
  have hsw0 : (3 : ℝ) ≤ sw := by have := (abs_le.mp hs).1; nlinarith
  have hcw0 : (3 : ℝ) ≤ cw := by have := (abs_le.mp hc).1; nlinarith
  -- the natural-number words
  set sN := Nat.sub (sinWord 606 lit a') (2 ^ 63)
  set cN := Nat.sub (cosWord 606 lit a') (2 ^ 63)
  have hsN : (sN : ℝ) = sw := by
    have h : (sinWord 606 lit a' : ℤ) = sw + 2 ^ 63 := hsw
    have hle : 2 ^ 63 ≤ sinWord 606 lit a' := by
      have : (3 : ℤ) ≤ sw := by exact_mod_cast hsw0
      omega
    simp only [sN, Nat.sub_eq]
    rw [Nat.cast_sub hle]
    have : ((sinWord 606 lit a' : ℕ) : ℝ) = (sw : ℝ) + 2 ^ 63 := by exact_mod_cast h
    rw [this]; push_cast; ring
  have hcN : (cN : ℝ) = cw := by
    have h : (cosWord 606 lit a' : ℤ) = cw + 2 ^ 63 := hcw
    have hle : 2 ^ 63 ≤ cosWord 606 lit a' := by
      have : (3 : ℤ) ≤ cw := by exact_mod_cast hcw0
      omega
    simp only [cN, Nat.sub_eq]
    rw [Nat.cast_sub hle]
    have : ((cosWord 606 lit a' : ℕ) : ℝ) = (cw : ℝ) + 2 ^ 63 := by exact_mod_cast h
    rw [this]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ cN := by rw [hcN]; linarith
  have hcN1 : ((Nat.sub cN 1 : ℕ) : ℝ) = cN - 1 := by
    rw [Nat.sub_eq, Nat.cast_sub (by exact_mod_cast hc1)]; push_cast; ring
  -- the weight is a quotient rounded up
  set X := (Nat.add sN 1) ^ 2 * 2 ^ 64
  set Y := (Nat.sub cN 1) ^ 2
  have hY : 0 < Y := by
    simp only [Y]
    have : (0 : ℝ) < ((Nat.sub cN 1 : ℕ) : ℝ) := by rw [hcN1, hcN]; linarith
    exact pow_pos (by exact_mod_cast this) 2
  have hw : massTanWeight lit a' = (X + Y - 1) / Y := rfl
  have hXr : (X : ℝ) = ((sN : ℝ) + 1) ^ 2 * 2 ^ 64 := by simp only [X]; push_cast; ring
  have hYr : (Y : ℝ) = ((cN : ℝ) - 1) ^ 2 := by simp only [Y]; rw [Nat.cast_pow, hcN1]
  have hup := natCast_ceilDiv_le X Y hY
  rw [← hw, hXr, hYr] at hup
  exact ⟨hsin, hcos, (sN : ℝ), (cN : ℝ), by rw [hsN]; exact hs, by rw [hcN]; exact hc, hup⟩

/-- **The words at an interior node bound `tan²` from below as well**: for a sound literal of
the words of the rule 606 and every index `0 < a' < 606`,
`massTanWeight lit a' / 2^64 ≤ (1 + 2⁻⁴⁰) tan²(a' π / 1212)`. The other side of level 8's
`tan_sq_le_massTanWeight`. The two words are within one unit of `2^62 sin β` and `2^62 cos β`,
which are at least `2^52`, and the unit of the rounding is small against `tan² β ≥ 606⁻²`
(`sq_div_sq_add_le` with `η = 2⁻⁵⁰` and `ε₂ = 2⁻⁴¹`). -/
theorem massTanWeight_le {lit a' : ℕ} (hlit : WordsSound 606 lit) (h0 : 0 < a')
    (h1 : a' < 606) :
    (massTanWeight lit a' : ℝ) / 2 ^ 64 ≤
      (1 + 1 / 2 ^ 40) * Real.tan (a' * Real.pi / (2 * 606)) ^ 2 := by
  obtain ⟨hsin, hcos, s, c, hs, hc, hW⟩ := massTanWeight_words hlit h0 h1
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = a' * Real.pi / (2 * 606) := ⟨_, rfl⟩
  rw [← hβ] at hsin hcos hs hc ⊢
  have hs1 := (abs_le.mp hs).1
  have hs2 := (abs_le.mp hs).2
  have hc1 := (abs_le.mp hc).1
  have hm : (2 : ℝ) ^ 52 ≤ 2 ^ 62 * (1 / 606) := by norm_num
  have hSm : (2 : ℝ) ^ 52 ≤ 2 ^ 62 * Real.sin β :=
    hm.trans (mul_le_mul_of_nonneg_left hsin (by positivity))
  have hCm : (2 : ℝ) ^ 52 ≤ 2 ^ 62 * Real.cos β :=
    hm.trans (mul_le_mul_of_nonneg_left hcos (by positivity))
  have hcos0 : 0 < Real.cos β := lt_of_lt_of_le (by norm_num) hcos
  have hT : 2 ^ 62 * Real.sin β / (2 ^ 62 * Real.cos β) = Real.tan β := by
    rw [Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ (by positivity)]
  have htan : 1 / 606 ≤ Real.tan β := by
    rw [Real.tan_eq_sin_div_cos]
    exact hsin.trans ((div_one _).symm.le.trans (div_le_div_of_nonneg_left
      (le_trans (by norm_num) hsin) hcos0 (Real.cos_le_one β)))
  have hδ : (1 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 41 * Real.tan β ^ 2 :=
    calc (1 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 41 * (1 / 606) ^ 2 := by norm_num
      _ ≤ 1 / 2 ^ 41 * Real.tan β ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) htan 2) (by positivity)
  have key := sq_div_sq_add_le (x := s + 1) (y := c - 1) (η := 1 / 2 ^ 50) (ε := 1 / 2 ^ 40)
    (by linarith only [hs1, hSm]) (by positivity : (0 : ℝ) < 2 ^ 52) (by positivity)
    (by norm_num) (by norm_num) hSm hCm (by linarith only [hs2]) (by linarith only [hc1]) hT hδ
    (by norm_num)
  refine le_trans ?_ key
  calc (massTanWeight lit a' : ℝ) / 2 ^ 64
      ≤ ((s + 1) ^ 2 * 2 ^ 64 / (c - 1) ^ 2 + 1) / 2 ^ 64 :=
        div_le_div_of_nonneg_right hW (by positivity)
    _ = (s + 1) ^ 2 / (c - 1) ^ 2 + 1 / 2 ^ 64 := by ring

/-- **The row weights are at most `1 + 2⁻⁴⁰` times the trapezoid weights times `tₐ²`**, for a
sound literal of the words of the rule 606 and each of the 304 rows:
`massOmega lit a ≤ (1 + 2⁻⁴⁰) τₐ tₐ²` with `τ = quarterTrapezoidWeight 303` and level 8's factor
`t = massNodeT`. The other side of level 8's `quarterTrapezoidWeight_mul_massNodeT_sq_le`. Both
sides are zero at `a = 0`, at `a = 303` the weight is exact, and the interior rows are
`massTanWeight_le` at the index `2a`. -/
theorem massOmega_le_mul {lit : ℕ} (hlit : WordsSound 606 lit) (a : Fin (303 + 1)) :
    massOmega lit a ≤ (1 + 1 / 2 ^ 40) * (quarterTrapezoidWeight 303 a * massNodeT a ^ 2) := by
  have hπ := Real.pi_pos
  have ha := a.isLt
  have hΩ : massOmega lit a =
      if (a : ℕ) = 0 then 0 else Real.pi / 606 * (massRowWeight lit a : ℝ) / 2 ^ 65 := rfl
  have ht : massNodeT a = if (a : ℕ) = 0 then 0 else if (a : ℕ) = 303 then -1
      else Real.tan ((a : ℕ) * Real.pi / (2 * 303)) := rfl
  have hq : quarterTrapezoidWeight 303 a = Real.pi / (2 * 303) * trapezoidFactor 303 a := by
    simp only [quarterTrapezoidWeight, Nat.cast_ofNat]
  by_cases h0 : (a : ℕ) = 0
  · rw [hΩ, ite_eq_left h0, ht, ite_eq_left h0]
    exact le_of_eq (by ring)
  by_cases h3 : (a : ℕ) = 303
  · have hw : (massRowWeight lit a : ℝ) = 2 ^ 64 := by
      rw [h3, massRowWeight_303, Nat.cast_pow, Nat.cast_ofNat]
    have hf : trapezoidFactor 303 a = 1 / 2 := ite_eq_left (Or.inr h3)
    have hT : massNodeT a = -1 := ht.trans ((ite_eq_right h0).trans (ite_eq_left h3))
    have hL : massOmega lit a = Real.pi * (1 / 1212) := by
      rw [hΩ, ite_eq_right h0, hw]
      ring
    have hR : (1 + 1 / 2 ^ 40) * (quarterTrapezoidWeight 303 a * massNodeT a ^ 2) =
        Real.pi * ((1 + 1 / 2 ^ 40) / 1212) := by
      rw [hq, hf, hT]
      ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (by norm_num) hπ.le
  · have hw : massRowWeight lit a = 2 * massTanWeight lit (2 * a) := by
      have hb : Nat.beq (a : ℕ) 303 = false :=
        Bool.eq_false_iff.mpr fun h ↦ h3 (Nat.eq_of_beq_eq_true h)
      unfold massRowWeight
      rw [hb, Bool.cond_false, Nat.mul_eq]
    have hf : trapezoidFactor 303 a = 1 := ite_eq_right (not_or.mpr ⟨h0, h3⟩)
    have hT : massNodeT a = Real.tan ((a : ℕ) * Real.pi / (2 * 303)) :=
      ht.trans ((ite_eq_right h0).trans (ite_eq_right h3))
    have htan := massTanWeight_le hlit (a' := 2 * a) (by omega) (by omega)
    rw [show ((2 * (a : ℕ) : ℕ) : ℝ) * Real.pi / (2 * 606) =
      ((a : ℕ) : ℝ) * Real.pi / (2 * 303) by push_cast; ring] at htan
    have hL : massOmega lit a =
        Real.pi / 606 * ((massTanWeight lit (2 * a) : ℝ) / 2 ^ 64) := by
      rw [hΩ, ite_eq_right h0, hw, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hR : (1 + 1 / 2 ^ 40) * (quarterTrapezoidWeight 303 a * massNodeT a ^ 2) =
        Real.pi / 606 *
          ((1 + 1 / 2 ^ 40) * Real.tan ((a : ℕ) * Real.pi / (2 * 303)) ^ 2) := by
      rw [hq, hf, hT]
      ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left htan (by positivity)

/-! ### The rounded slots -/

/-- **The rounded slots are at most `2^66` in absolute value**, for every row `H` and every
slot `l`, in the real numbers. It is the cast of level 8's `FiniteRank.abs_massRounded_le`,
which has no hypothesis on the row: `massRounded` reads a slot of 127 bits. This is the
hypothesis `hB` of `FiniteRank.abs_nodeGramOf_roundedTableV_sub_le` with `B = 2^66`. -/
theorem abs_cast_massRounded_le (H l : ℕ) : |(massRounded H l : ℝ)| ≤ 2 ^ 66 := by
  exact_mod_cast abs_massRounded_le H l

/-! ### Row sums -/

/-- **The row-weighted sum of one row Gram entry is a multiple of the row sum**, for every
literal, every denominator `K`, all rows and columns and every pair `i`, `j`:
`∑ₐ massOmega lit a / K · rowGramOf(a) i j = π / (606 · 2⁶⁵ · K) · rowSumOf lit X Mcol i j`. It is
`sum_massOmega_div_mul_eq_of` and the cast of the sum. The statement for a quadratic form is
`sum_massOmega_mul_form_eq_rowSumOf`. -/
theorem sum_massOmega_div_mul_rowGramOf_eq (lit : ℕ) (K : ℝ) (X : ℕ → ℕ → ℕ → ℕ)
    (Mcol : ℕ → ℕ → ℕ) (i j : ℕ) :
    ∑ a : Fin 304, massOmega lit a / K * (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) =
      Real.pi / (606 * 2 ^ 65 * K) * (rowSumOf lit X Mcol i j : ℝ) := by
  have hcast : (rowSumOf lit X Mcol i j : ℝ) = ∑ a ∈ range 303,
      (massRowWeight lit (a + 1) : ℝ) * (rowGramOf (fun j k ↦ X j k (a + 1)) Mcol i j : ℝ) := by
    rw [rowSumOf, Int.cast_sum]
    exact sum_congr rfl fun a _ ↦ by rw [Int.cast_mul, Int.cast_natCast]
  rw [sum_massOmega_div_mul_eq_of lit K (fun a ↦ (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ)),
    hcast]

/-- **The row sum of a pair depends on the rows of the two fields only**: if the rows of `X` at
`i`, `j` are the rows of `X'` at `i'`, `j'`, then
`rowSumOf lit X Mcol i j = rowSumOf lit X' Mcol i' j'`, for every literal and all columns. -/
theorem rowSumOf_congr {lit : ℕ} {X X' : ℕ → ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ} {i j i' j' : ℕ}
    (hi : ∀ c a, X i c a = X' i' c a) (hj : ∀ c a, X j c a = X' j' c a) :
    rowSumOf lit X Mcol i j = rowSumOf lit X' Mcol i' j' := by
  simp only [rowSumOf, rowGramOf, hi, hj]

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics CAS.Analysis Finset
open NavierStokes.SpectralProfile.Eigenpair NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ### The integer matrices are close to the Gram numbers, entry by entry -/

/-- **A ceiling against a scaled diagonal number, from above.** With `g q = p`, `(s t)² = p²`
and a number `D` that is at most `t² K / (p q) + 1`, `D ≤ K (g / s²) + 1`: the two quotients are
equal. The other side of the step of `angularGram_zero_div_le` and `angularGram_one_div_le`. -/
private theorem le_mul_div_mul_self_add_one {g s p q t K D : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ≠ 0) (hg : g * q = p) (hst : (s * t) ^ 2 = p ^ 2)
    (hc : D ≤ t * t * K / (p * q) + 1) : D ≤ K * (g / (s * s)) + 1 := by
  have e : K * (g / (s * s)) = t * t * K / (p * q) := by
    rw [← mul_div_assoc, div_eq_div_iff (mul_self_ne_zero.mpr hs) (mul_ne_zero hp hq)]
    linear_combination (K * p) * hg - K * hst
  rw [e]
  exact hc

/-- **A diagonal entry is at most its Gram number plus one unit**, for the radial and the polar
component and every column: `angularDiag c l ≤ 2^193 G_c(l, l) / λ_l² + 1` with the Gram number
`G = angularGram` and the scale `λ = stageScale c`. The program rounds `2^213 / (4l+3)` and
`2^211 / ((2l+1)(2l+2)(4l+3))` up, and a quotient rounded up is at most the quotient plus one.
The other side of `angularGram_zero_div_le` and `angularGram_one_div_le`. -/
theorem angularDiag_le_mul_angularGram_add_one {c : Fin 3} (hc : c ≠ 2) (l : ℕ) :
    (angularDiag c l : ℝ) ≤
      2 ^ 193 * (angularGram c l l / (stageScale c l * stageScale c l)) + 1 := by
  have hq : (0 : ℝ) < 4 * (l : ℝ) + 3 := by positivity
  -- the radial component
  have h0 : (angularDiag 0 l : ℝ) ≤
      2 ^ 193 * (angularGram 0 l l / (stageScale 0 l * stageScale 0 l)) + 1 := by
    have hG : angularGram 0 l l = 1 / (4 * (l : ℝ) + 3) :=
      (rfl : angularGram 0 l l = if l = l then 1 / (4 * (l : ℝ) + 3) else 0).trans
        (ite_eq_left rfl)
    have hs : stageScale 0 l = 1 / 2 ^ 10 := rfl
    have hD : angularDiag 0 l = (2 ^ 213 + (4 * l + 2)) / (4 * l + 3) := rfl
    have ht : (2 : ℝ) ^ 10 ≠ 0 := pow_ne_zero 10 two_ne_zero
    have e : ∀ A : ℕ, A + (4 * l + 3) - 1 = A + (4 * l + 2) := fun A ↦ by omega
    have hceil := natCast_ceilDiv_le (2 ^ 213) (4 * l + 3) (by omega)
    rw [e, ← hD] at hceil
    have hc0 : (angularDiag 0 l : ℝ) ≤
        (2 : ℝ) ^ 10 * 2 ^ 10 * 2 ^ 193 / (1 * (4 * (l : ℝ) + 3)) + 1 := by
      have h213 : (2 : ℝ) ^ 10 * 2 ^ 10 * 2 ^ 193 = 2 ^ 213 := by norm_num
      rw [h213, one_mul]
      exact_mod_cast hceil
    rw [hG, hs]
    exact le_mul_div_mul_self_add_one one_ne_zero hq.ne' (one_div_ne_zero ht)
      (one_div_mul_cancel hq.ne') (by rw [one_div_mul_cancel ht]) hc0
  -- the polar component
  have h1 : (angularDiag 1 l : ℝ) ≤
      2 ^ 193 * (angularGram 1 l l / (stageScale 1 l * stageScale 1 l)) + 1 := by
    have hG : angularGram 1 l l = (2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3) :=
      (rfl : angularGram 1 l l =
        if l = l then (2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3) else 0).trans
        (ite_eq_left rfl)
    have hs : stageScale 1 l = -((2 * (l : ℝ) + 1) * (2 * l + 2)) / 2 ^ 9 := rfl
    have hD : angularDiag 1 l = (2 ^ 211 + ((2 * l + 1) * (2 * l + 2) * (4 * l + 3) - 1)) /
        ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)) := rfl
    have hp : (0 : ℝ) < (2 * (l : ℝ) + 1) * (2 * l + 2) := by positivity
    have ht : (2 : ℝ) ^ 9 ≠ 0 := pow_ne_zero 9 two_ne_zero
    have hb : 0 < (2 * l + 1) * (2 * l + 2) * (4 * l + 3) := by positivity
    have hb1 : 1 ≤ (2 * l + 1) * (2 * l + 2) * (4 * l + 3) := Nat.succ_le_of_lt hb
    have hceil := natCast_ceilDiv_le (2 ^ 211) ((2 * l + 1) * (2 * l + 2) * (4 * l + 3)) hb
    rw [Nat.add_sub_assoc hb1, ← hD] at hceil
    have hc1 : (angularDiag 1 l : ℝ) ≤ (2 : ℝ) ^ 9 * 2 ^ 9 * 2 ^ 193 /
        ((2 * (l : ℝ) + 1) * (2 * l + 2) * (4 * l + 3)) + 1 := by
      have h211 : (2 : ℝ) ^ 9 * 2 ^ 9 * 2 ^ 193 = 2 ^ 211 := by norm_num
      rw [h211]
      exact_mod_cast hceil
    rw [hG, hs]
    exact le_mul_div_mul_self_add_one hp.ne' hq.ne' (div_ne_zero (neg_ne_zero.mpr hp.ne') ht)
      (div_mul_cancel₀ _ hq.ne') (by rw [div_mul_cancel₀ _ ht, neg_sq]) hc1
  fin_cases c
  · exact h0
  · exact h1
  · exact absurd rfl hc

/-- **Every entry of the integer matrix is within `2^8` of `2^193` times the scaled Gram
number**, for each of the three components and all columns `l`, `l'`:
`|2^193 G_c(l, l') / (λ_l λ_l') - angularEntry c l l'| ≤ 2^8` with `G = angularGram` and the
scales `λ = stageScale c`. Off the diagonal of the radial and the polar component both numbers
are zero. On their diagonal the entry is rounded up, so the distance is at most `1`
(`angularGram_zero_div_le`, `angularGram_one_div_le`,
`angularDiag_le_mul_angularGram_add_one`). A swirl entry is within `1/2` of the number
(`abs_angularGram_sub_swirlEntry_le`), and its diagonal is raised by `75`. -/
theorem abs_mul_angularGram_sub_angularEntry_le (c : Fin 3) (l l' : ℕ) :
    |2 ^ 193 * (angularGram c l l' / (stageScale c l * stageScale c l')) -
        (angularEntry c l l' : ℝ)| ≤ 2 ^ 8 := by
  by_cases hc : c = 2
  · -- the swirl: the scaled Gram number is `2^20` times the moment
    have ht : (2 : ℝ) ^ 10 ≠ 0 := pow_ne_zero 10 two_ne_zero
    have hs : ∀ l : ℕ, stageScale 2 l = 1 / 2 ^ 10 := fun _ ↦ rfl
    have hE : angularEntry ((2 : Fin 3) : ℕ) l l' = swirlEntry l l' := rfl
    have hss : (1 : ℝ) / 2 ^ 10 * (1 / 2 ^ 10) ≠ 0 :=
      mul_ne_zero (one_div_ne_zero ht) (one_div_ne_zero ht)
    have hA : ((2 ^ 213 : ℕ) : ℝ) = 2 ^ 10 * 2 ^ 10 * 2 ^ 193 := by norm_num
    have hval : 2 ^ 193 * (angularGram 2 l l' / (stageScale 2 l * stageScale 2 l')) =
        ((2 ^ 213 : ℕ) : ℝ) * angularGram 2 l l' := by
      rw [hs, hs, ← mul_div_assoc, div_eq_iff hss, hA]
      ring
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = if l = l' then 75 else 0 := ⟨_, rfl⟩
    have h := abs_angularGram_sub_swirlEntry_le l l'
    rw [← hd] at h
    have hd0 : 0 ≤ d := by rw [hd]; split_ifs <;> norm_num
    have hd1 : d ≤ 75 := by rw [hd]; split_ifs <;> norm_num
    have h8 : (2 : ℝ) ^ 8 = 256 := by norm_num
    rw [hc, hval, hE, abs_le, h8]
    -- the two large terms are named, so that the last step is linear in three numbers
    obtain ⟨A, hA'⟩ : ∃ A : ℝ, A = ((2 ^ 213 : ℕ) : ℝ) * angularGram 2 l l' := ⟨_, rfl⟩
    obtain ⟨E, hE'⟩ : ∃ E : ℝ, E = (swirlEntry l l' : ℝ) := ⟨_, rfl⟩
    rw [← hA', ← hE'] at h ⊢
    obtain ⟨h1, h2⟩ := abs_le.mp h
    constructor <;> linarith only [h1, h2, hd0, hd1]
  · have hc' : (c : ℕ) ≠ 2 := fun h ↦ hc (Fin.ext h)
    by_cases h : l = l'
    · -- the diagonal of the radial and the polar matrix
      subst h
      have hE : (angularEntry c l l : ℝ) = (angularDiag c l : ℝ) := by
        rw [angularEntry_of_ne_two hc', ite_eq_left (rfl : l = l), Int.cast_natCast]
      have hhi := angularDiag_le_mul_angularGram_add_one hc l
      have hlo : angularGram c l l / (stageScale c l * stageScale c l) ≤
          (angularDiag c l : ℝ) / 2 ^ 193 := by
        fin_cases c
        · exact angularGram_zero_div_le l
        · exact angularGram_one_div_le l
        · exact absurd rfl hc
      obtain ⟨G, hG⟩ : ∃ G : ℝ, G = angularGram c l l / (stageScale c l * stageScale c l) :=
        ⟨_, rfl⟩
      rw [← hG] at hlo hhi ⊢
      rw [le_div_iff₀ (by positivity)] at hlo
      rw [hE, abs_le]
      constructor <;> linarith only [hlo, hhi]
    · -- off the diagonal both numbers are zero
      rw [angularGram_of_ne hc h, zero_div, mul_zero, angularEntry_of_ne_two hc',
        ite_eq_right h, Int.cast_zero, sub_zero, abs_zero]
      positivity

/-- **The entries of the integer matrix against the sine rule on the scaled angular parts**,
for each component `k` and all columns `l`, `l'` of the 150: `2^193` times the sum, over the
two tables `p` of the component and the 613 nodes of the sine rule, of the weighted products of
the scaled angular parts `partPhi 150 p` of the two columns is within `2^8` of
`angularEntry k l l'`. The sum is the scaled Gram number (`sum_quarterSinWeight_mul_partPhi_mul`),
so this is `abs_mul_angularGram_sub_angularEntry_le`. It is the hypothesis `hdev` of
`FiniteRank.abs_nodeGramOf_roundedTableV_sub_le` for this layout, with `comp = Prod.snd`. -/
theorem abs_mul_sum_partPhi_sub_angularEntry_le (k : Fin 3) (l l' : Fin 150) :
    |2 ^ 193 * (∑ p : Fin 2 × Fin 3 with p.2 = k, ∑ b : Fin 613, quarterSinWeight 612 b *
          (partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612)) *
            partPhi 150 p l' ((b : ℕ) * Real.pi / (2 * 612)))) -
        (angularEntry k l l' : ℝ)| ≤ 2 ^ 8 := by
  -- the tables of the component `k` are its two parts
  have e1 : ∑ p : Fin 2 × Fin 3 with p.2 = k, ∑ b : Fin 613, quarterSinWeight 612 b *
        (partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612)) *
          partPhi 150 p l' ((b : ℕ) * Real.pi / (2 * 612))) =
      ∑ i : Fin 2, ∑ b : Fin 613, quarterSinWeight 612 b *
        (partPhi 150 (i, k) l ((b : ℕ) * Real.pi / (2 * 612)) *
          partPhi 150 (i, k) l' ((b : ℕ) * Real.pi / (2 * 612))) := by
    rw [sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ ↦ Fintype.sum_ite_eq' k fun k' ↦ ∑ b : Fin 613,
      quarterSinWeight 612 b * (partPhi 150 (i, k') l ((b : ℕ) * Real.pi / (2 * 612)) *
        partPhi 150 (i, k') l' ((b : ℕ) * Real.pi / (2 * 612)))
  have e2 := Fintype.sum_prod_type fun x : Fin 2 × Fin 613 ↦ quarterSinWeight 612 x.2 *
    (partPhi 150 (x.1, k) l ((x.2 : ℕ) * Real.pi / (2 * 612)) *
      partPhi 150 (x.1, k) l' ((x.2 : ℕ) * Real.pi / (2 * 612)))
  have h := sum_quarterSinWeight_mul_partPhi_mul (L := 150) (P := 612) (by norm_num)
    (by norm_num) k l l'
  simp only [Nat.cast_ofNat] at h
  rw [e1.trans (e2.symm.trans h)]
  exact abs_mul_angularGram_sub_angularEntry_le k l l'

/-! ### The mass pairing of two fields -/

/-- **The mass pairing of two stored odd fields from rounded rows, from both sides.** For `n`
stored odd fields with 300 by 150 modes of one scale `s > 0`, let the node values
`roundedPartV g X` of rows `X j k a` be within `δ j p` of `massNodeValue`, and let
`Ω = massOmega lit` for a sound literal of the words of the rule 606. For two fields `i`, `j`
let `Bᵢ, Bⱼ, Δᵢ, Δⱼ, S ≥ 0` with `∑ₚ δᵢₚ² ≤ Δᵢ²`, `∑ₚ δⱼₚ² ≤ Δⱼ²`, `∑ₐ Ωₐ ≤ S²` and
`∑ₐ Ωₐ / (2^193 (2^g)²) · rowGramOf(a) i i + R ≤ Bᵢ²`, the same for `j`, where
`R = (∑ₐ Ωₐ) / (2^193 (2^g)²) · 3 · 2^8 (150 · 2^66)²` is the rounding of the integer matrices.
Then `|∫ ⟨v_i, v_j⟩ - 4π s³ ∑ₐ Ωₐ / (2^193 (2^g)²) · rowGramOf(a) i j| ≤
4π s³ (2⁻⁴⁰ Bᵢ Bⱼ + S (Δᵢ Bⱼ + Δⱼ Bᵢ) + S² Δᵢ Δⱼ + R)`. The proof is one application of
`FiniteRank.abs_sub_rowGramOf_le_of_eq_mul_nodeGramOf` with the data of
`integral_inner_sum_le_rowGramOf`: the exact rule
`integral_inner_cartesianVelocity_eq_nodeGramOf`, the tables `partNodeValue_eq_massNodeT_mul`,
the row weights from both sides (`massOmega_le_mul`), the integer matrices entry by entry
(`abs_mul_sum_partPhi_sub_angularEntry_le`) and the bound `2^66` of the rounded slots. The
hypotheses on `Bᵢ`, `Bⱼ` give the diagonal node Gram entries by
`FiniteRank.nodeGramOf_roundedTableV_self_le`, and the sine weights add up to `1`. -/
theorem abs_integral_inner_sub_rowGramOf_le {F : Fin n → CandidateCoefficients 300 150} {s : ℝ}
    (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {g : ℕ} (X : ℕ → ℕ → ℕ → ℕ)
    (δ : Fin n → Fin 2 × Fin 3 → ℝ)
    (hδ : ∀ j p (a : Fin 304) (b : Fin 613),
      |(F j).massNodeValue p a b - roundedPartV g X j p a b| ≤ δ j p)
    {lit : ℕ} (hlit : WordsSound 606 lit) (i j : Fin n) {Bi Bj Δi Δj S : ℝ}
    (hBi : 0 ≤ Bi) (hBj : 0 ≤ Bj) (hΔi : 0 ≤ Δi) (hΔj : 0 ≤ Δj) (hS : 0 ≤ S)
    (hNi : (∑ a : Fin 304, massOmega lit a / (2 ^ 193 * (2 ^ g) ^ 2) *
          (rowGramOf (fun j k ↦ X j k a) massCol i i : ℝ)) +
        (∑ a : Fin 304, massOmega lit a) / (2 ^ 193 * (2 ^ g) ^ 2) *
          (3 * (2 ^ 8 * (150 * 2 ^ 66) ^ 2)) ≤ Bi ^ 2)
    (hNj : (∑ a : Fin 304, massOmega lit a / (2 ^ 193 * (2 ^ g) ^ 2) *
          (rowGramOf (fun j k ↦ X j k a) massCol j j : ℝ)) +
        (∑ a : Fin 304, massOmega lit a) / (2 ^ 193 * (2 ^ g) ^ 2) *
          (3 * (2 ^ 8 * (150 * 2 ^ 66) ^ 2)) ≤ Bj ^ 2)
    (hδi : ∑ p, δ i p ^ 2 ≤ Δi ^ 2) (hδj : ∑ p, δ j p ^ 2 ≤ Δj ^ 2)
    (hSum : ∑ a : Fin 304, massOmega lit a ≤ S ^ 2) :
    |(∫ x, ⟪(F i).cartesianVelocity x, (F j).cartesianVelocity x⟫) -
        4 * Real.pi * s ^ 3 * ∑ a : Fin 304, massOmega lit a / (2 ^ 193 * (2 ^ g) ^ 2) *
          (rowGramOf (fun j k ↦ X j k a) massCol i j : ℝ)| ≤
      4 * Real.pi * s ^ 3 * (1 / 2 ^ 40 * (Bi * Bj) + S * (Δi * Bj + Δj * Bi) +
        S ^ 2 * (Δi * Δj) + (∑ a : Fin 304, massOmega lit a) / (2 ^ 193 * (2 ^ g) ^ 2) *
          (3 * (2 ^ 8 * (150 * 2 ^ 66) ^ 2))) := by
  have hpos : (0 : ℝ) < 4 * Real.pi * s ^ 3 := by positivity
  have hK : (0 : ℝ) < 2 ^ 193 := by positivity
  have hw0 : ∀ a : Fin 304, 0 ≤ quarterTrapezoidWeight 303 a :=
    fun a ↦ (quarterTrapezoidWeight_pos (by norm_num) a).le
  have hw'0 : ∀ b : Fin 613, 0 ≤ quarterSinWeight 612 b :=
    fun b ↦ (quarterSinWeight_pos (by norm_num) b).le
  have hMlt : ∀ k < 3, ∀ l' < 150, massCol k l' < 2 ^ (massWidth * 150) :=
    fun k _ l' _ ↦ massCol_lt k l'
  have hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (massCol k l') = angularEntry k l l' :=
    fun k _ l hl l' _ ↦ signedSlot_massCol (c := k) (l := l) hl l'
  have hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (angularEntry k l l').natAbs ≤ 2 ^ 216 :=
    fun k _ l _ l' _ ↦ natAbs_angularEntry_le k l l'
  have hB : ∀ (j : Fin n) (k : Fin 3) (a : Fin (303 + 1)) (l : Fin 150),
      |(massRounded (X j k a) l : ℝ)| ≤ 2 ^ 66 :=
    fun j k a l ↦ abs_cast_massRounded_le (X j k a) l
  have h1 : ∑ b : Fin 613, quarterSinWeight 612 b = 1 := sum_quarterSinWeight (by norm_num)
  have hSum' : (∑ a : Fin 304, massOmega lit a) * (∑ b : Fin 613, quarterSinWeight 612 b) ≤
      S ^ 2 := by
    rw [h1, mul_one]
    exact hSum
  -- the diagonal node Gram entries of the rounded rows
  have hself := fun i' : Fin n ↦ nodeGramOf_roundedTableV_self_le (κ := Fin 2 × Fin 3)
    (N := 303) (P := 612) Prod.snd (fun b : Fin 613 ↦ quarterSinWeight 612 b)
    (fun (p : Fin 2 × Fin 3) (l : Fin 150) (b : Fin 613) ↦
      partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612)))
    (Mcol := massCol) (M := angularEntry) hK hMlt hM hMb
    abs_mul_sum_partPhi_sub_angularEntry_le (g := g) (massOmega lit) (massOmega_nonneg lit) X
    hB i'
  exact abs_sub_rowGramOf_le_of_eq_mul_nodeGramOf (κ := Fin 2 × Fin 3) (N := 303) (P := 612)
    (fun a : Fin 304 ↦ quarterTrapezoidWeight 303 a) (fun b : Fin 613 ↦ quarterSinWeight 612 b)
    hw0 hw'0 (fun j ↦ (F j).partNodeValue 303 612) (fun a ↦ massNodeT a)
    (fun j p a b ↦ (F j).massNodeValue p a b)
    (fun j p a b ↦ (F j).partNodeValue_eq_massNodeT_mul p a b) Prod.snd
    (fun (p : Fin 2 × Fin 3) (l : Fin 150) (b : Fin 613) ↦
      partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612)))
    (g := g) X δ hδ (massOmega lit) (quarterTrapezoidWeight_mul_massNodeT_sq_le hlit)
    (ε := 1 / 2 ^ 40) (by positivity) (massOmega_le_mul hlit) i j hBi hBj hΔi hΔj hS
    ((hself i).trans hNi) ((hself j).trans hNj) hδi hδj hSum' (Mcol := massCol)
    (M := angularEntry) hK hMlt hM hMb abs_mul_sum_partPhi_sub_angularEntry_le hB hpos.le
    (CandidateCoefficients.integral_inner_cartesianVelocity_eq_nodeGramOf F hs hF (N := 303)
      (P := 612) (by norm_num) (by norm_num) (by norm_num))

/-- **Six equal squares**: for every real `x`, `∑ₚ x² = 6 x²` with one term for each of the six
parts `p : Fin 2 × Fin 3`. For node errors `δ j p = x` that do not depend on the part this
gives the hypothesis `hδi` or `hδj` of `abs_integral_inner_sub_rowGramOf_le` for every `Δ` with
`6 x² ≤ Δ²`, for example `Δ = 49/20 · x`. -/
theorem sum_parts_sq (x : ℝ) : ∑ _p : Fin 2 × Fin 3, x ^ 2 = 6 * x ^ 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-! ### Numbers from a pairing and its centre -/

/-- **A number from a pairing with a small centre.** If `|I - 4π q y| ≤ 4π q E` with `q > 0` and
`|y| ≤ Y`, then `|I| ≤ 4 · 3.141593 · q (Y + E)`, for real numbers. It is
`PDE.Analysis.abs_le_mul_add_of_abs_sub_mul_le` with `c = 4π q` and `c' = 4 · 3.141593 · q`. -/
theorem abs_le_of_abs_sub_four_pi_mul_le {I y Y E q : ℝ} (hq : 0 < q)
    (h : |I - 4 * Real.pi * q * y| ≤ 4 * Real.pi * q * E) (hy : |y| ≤ Y) :
    |I| ≤ 4 * 3.141593 * q * (Y + E) := by
  have hP : 0 < 4 * Real.pi * q := mul_pos (mul_pos (by norm_num) Real.pi_pos) hq
  have h1 : 4 * Real.pi * q ≤ 4 * 3.141593 * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by norm_num)) hq.le
  exact PDE.Analysis.abs_le_mul_add_of_abs_sub_mul_le hP h1 h hy

/-- **A number from a pairing with a centre bounded from below.** If `|I - 4π q y| ≤ 4π q E`
with `q > 0` and `0 ≤ Y ≤ y`, then `4 · 3.141592 · q Y - 4 · 3.141593 · q E ≤ I`, for real
numbers. It is `PDE.Analysis.mul_sub_mul_le_of_abs_sub_mul_le` with `c = 4π q`,
`c₀ = 4 · 3.141592 · q` and `c' = 4 · 3.141593 · q`. -/
theorem le_of_abs_sub_four_pi_mul_le {I y Y E q : ℝ} (hq : 0 < q)
    (h : |I - 4 * Real.pi * q * y| ≤ 4 * Real.pi * q * E) (hy : Y ≤ y) (hY : 0 ≤ Y) :
    4 * 3.141592 * q * Y - 4 * 3.141593 * q * E ≤ I := by
  have hP : 0 < 4 * Real.pi * q := mul_pos (mul_pos (by norm_num) Real.pi_pos) hq
  have h0 : 4 * 3.141592 * q ≤ 4 * Real.pi * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_gt_d6.le (by norm_num)) hq.le
  have h1 : 4 * Real.pi * q ≤ 4 * 3.141593 * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by norm_num)) hq.le
  exact PDE.Analysis.mul_sub_mul_le_of_abs_sub_mul_le h0 hP h1 h hy hY

end NavierStokes.Nonuniqueness.Exact.OddFields
