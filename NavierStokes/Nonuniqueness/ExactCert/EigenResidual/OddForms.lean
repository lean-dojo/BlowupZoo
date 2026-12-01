/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Program
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularConversion
public import PDE.Analysis.SpecialFunctions.Legendre.IntegerCosineSeries
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuotientWeightParity

/-!
# The angular forms of the odd layout from sound tables

## Motivation

The residual of the stored eigenpair is a polynomial in factors of the stored odd field. Each
factor is a sum over the radial and angular modes of a coefficient, a function of `β` and a
function of `θ`. The functions of `θ` of the odd layout come in 16 families. How is each
family, at a node `θ_n`, a sum of stored slots?

## The idea

At the node `θ_n` the modes are replaced by the stored modes `betaModesOf P T.lit n` of the
tables of the profile. For each family the angular part is then a sum over the index `k` of the
second stage of three numbers: a slot of a conversion row of the odd layout over `2^e`, an
integer factor, and a slot of a node row over `2^62`. The radial and polar families use the
numerators `oddConversionNumerator` of `P_{2l+1}(cos θ)` in the cosines of the odd
frequencies. Their quotients by `sin θ` use the numerators `oddQuotientNumerator`, by a
regrouping of a double sum: `sin ((2j+1)θ) / sin θ = 1 + 2 ∑_{1 ≤ t ≤ j} cos (2tθ)`. The swirl
quotients use `sin ((2l+2)θ) / sin θ = 2 ∑_{t ≤ l} cos ((2t+1)θ)`, and the single modes use
the identity rows. Each statement has the shape that the error bound of a factor row asks for
(`FactorSpec.approx`).

## Main results

All for every `L ≤ Lp`, every `P`, sound tables `O : OddTables L` and `T : ThetaTables Lp P`,
every angular index `l < L` and every node `n ≤ P` (scope: all).

* `oddConversionNumerator`, `oddQuotientNumerator`, `angularConversion_eq_numerator`: the
  numbers that the slots stand for.
* `OddTables.Sound`: what the slots of the four families of rows must be.
* `sum_mul_odd_mul_quotient_odd`, `sum_oddConversion_derivModes_divSinModes`,
  `sum_oddConversion_odd_mul_divSinModes`, `divSinModes_oddSwirl_eq`: the regroupings.
* `OddTables.Sound.form_radialId`, `form_radialDθ`, `form_polarId`, `form_polarDθ`: the
  conversion rows.
* `form_radialQ`, `form_radialDθQ`, `form_polarQ`, `form_polarDθQ`, `form_polarDθDθQ`: the
  quotient rows.
* `form_swirlQ`, `form_swirlDθQ`, `form_swirlDθDθQ`: the swirl rows.
* `form_swirlId`, `form_swirlDθ`, `form_pressureId`, `form_pressureDθ`: the identity rows.

## Relations

These are the twins of `ThetaTables.Sound.form_radialId` and its 15 companions
(`ExactCert/Residual/ThetaForms.lean`) for the layout of `Eigenpair.CandidateCoefficients`:
`P_{2l+1}` in place of `P_{2l+2}`, the frequencies `2j+1` in place of `2j`. The regroupings are
the twins of `sum_conversion_derivModes_divSinModes`, `sum_conversion_two_mul_divSinModes` and
`divSinModes_swirl_eq` (`Profile/ThetaConversionRows.lean`) and rest on
`PDE.Analysis.sum_range_trigQuotientWeight_odd` and `sum_range_trigQuotientWeight_even`. The
families are those of `eigenSpec` (`EigenResidual.Program`), in the same order of integer
factors and node rows.

## What stays open

`OddTables.Sound` is not proved here for the stored tables `oddTables`. It is `oddTables_sound`
(`EigenResidual.OddSound`), from the tests of `EigenResidual.OddRowTests` and `OddTableSound`,
which the kernel runs on the stored rows in `EigenResidual.OddChecks`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The numbers of the slots -/

/-- The numerator over `2^(4L)` of the coefficient of `cos ((2j+1)θ)` in `P_{2l+1}(cos θ)`:
`oddCosineInt l j · 2^(4L-4l-2)`, for `l < L`. -/
def oddConversionNumerator (L l j : ℕ) : ℕ := oddCosineInt l j * 2 ^ (4 * L - 4 * l - 2)

/-- The numerator over `2^(4L)` of the coefficient of `cos (2sθ)` in
`-∂_θ P_{2l+1}(cos θ) / sin θ`: the sum of `(2j+1)` times the conversion numerators over
`j ≥ s`, doubled for `s ≥ 1`. -/
def oddQuotientNumerator (L l s : ℕ) : ℕ :=
  (if s = 0 then 1 else 2) *
    ∑ j ∈ range L, if s ≤ j then (2 * j + 1) * oddConversionNumerator L l j else 0

/-- The conversion coefficient of the odd layout is its numerator over `2^(4L)`, for all
`l, j < L`. -/
theorem angularConversion_eq_numerator {L : ℕ} (l j : Fin L) :
    (Eigenpair.angularConversion L l j : ℝ) =
      (oddConversionNumerator L l j : ℝ) / 2 ^ (4 * L) := by
  have hl : 4 * (l : ℕ) + 2 ≤ 4 * L := by
    have := l.isLt
    omega
  have h4 : (4 : ℝ) ^ (2 * (l : ℕ) + 1) = 2 ^ (4 * (l : ℕ) + 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have h2 : (2 : ℝ) ^ (4 * L) = 2 ^ (4 * (l : ℕ) + 2) * 2 ^ (4 * L - 4 * (l : ℕ) - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Eigenpair.angularConversion, oddCosineCoefficient_eq, oddConversionNumerator]
  push_cast
  rw [h4, h2, mul_div_mul_right _ _ (by positivity)]

variable {Lp L P : ℕ}

/-- The facts about the conversion rows `O` of the odd layout that the angular forms use:
every stored slot is the number it stands for, and every row fits its slots. Each field is a
finite fact that the kernel can check for given rows. -/
structure OddTables.Sound (O : OddTables L) : Prop where
  /-- A conversion row fits its `L` slots. -/
  conv_lt : ∀ l < L, O.conv l < 2 ^ (O.wc * L)
  /-- Slot `k` of the conversion row `l` is the conversion numerator over `2^(4L)`. -/
  conv_slot : ∀ l < L, ∀ k < L, signedSlot O.wc k (O.conv l) = oddConversionNumerator L l k
  /-- A quotient row fits its `L` slots. -/
  quot_lt : ∀ l < L, O.quot l < 2 ^ (O.wq * L)
  /-- Slot `s` of the quotient row `l` is the quotient numerator over `2^(4L)`. -/
  quot_slot : ∀ l < L, ∀ s < L, signedSlot O.wq s (O.quot l) = oddQuotientNumerator L l s
  /-- A swirl row fits its `L` slots. -/
  swirl_lt : ∀ l < L, O.swirl l < 2 ^ (240 * L)
  /-- Slot `t` of the swirl row `l` is the weight of `cos ((2t+1)θ)` in
  `sin ((2l+2)θ) / sin θ`. -/
  swirl_slot : ∀ l < L, ∀ t < L, signedSlot 240 t (O.swirl l) = if t ≤ l then 2 else 0
  /-- An identity row fits its `L` slots. -/
  ident_lt : ∀ l < L, O.ident l < 2 ^ (240 * L)
  /-- Slot `t` of the identity row `l` is `1` for `t = l` and `0` otherwise. -/
  ident_slot : ∀ l < L, ∀ t < L, signedSlot 240 t (O.ident l) = if t = l then 1 else 0

/-! ### Regroupings -/

/-- The quotient weights of an odd frequency as one sum: `1` at the frequency `0` and `2` at
the even frequencies `2s`, `1 ≤ s ≤ j`. For every `j` and every sequence. -/
theorem sum_range_trigQuotientWeight_odd_eq (j : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ range (2 * j + 1), (trigQuotientWeight n (2 * j + 1) : ℝ) * g n =
      ∑ s ∈ range (j + 1), (if s = 0 then (1 : ℝ) else 2) * g (2 * s) := by
  rw [sum_range_trigQuotientWeight_odd, sum_range_succ', ite_eq_left rfl, one_mul, mul_zero,
    add_comm]
  congr 1

/-- **The quotient by `sin` of the odd modes of an angular series, regrouped by the even
frequencies**: `∑_j c_j (2j+1) ∑_{n<2j+1} w(n, 2j+1) g n = ∑_{s<L} κ_s (∑_{j≥s} (2j+1) c_j) g (2s)`
with `κ_0 = 1` and `κ_s = 2` otherwise. For every `L`, all coefficients and every sequence. -/
theorem sum_mul_odd_mul_quotient_odd {L : ℕ} (c : Fin L → ℝ) (g : ℕ → ℝ) :
    ∑ j : Fin L, c j * ((2 * (j : ℝ) + 1) *
        ∑ n ∈ range (2 * j + 1), (trigQuotientWeight n (2 * j + 1) : ℝ) * g n) =
      ∑ s ∈ range L, ((if s = 0 then (1 : ℝ) else 2) *
        ∑ j : Fin L, if s ≤ (j : ℕ) then (2 * (j : ℝ) + 1) * c j else 0) * g (2 * s) := by
  simp only [sum_range_trigQuotientWeight_odd_eq]
  have h : ∀ j : Fin L, c j * ((2 * (j : ℝ) + 1) *
      ∑ s ∈ range ((j : ℕ) + 1), (if s = 0 then (1 : ℝ) else 2) * g (2 * s)) =
      ∑ s ∈ range L, (if s ≤ (j : ℕ) then
        (if s = 0 then (1 : ℝ) else 2) * ((2 * (j : ℝ) + 1) * c j) else 0) * g (2 * s) := by
    intro j
    have hj : (j : ℕ) + 1 ≤ L := j.isLt
    rw [mul_sum, mul_sum, ← sum_subset (range_subset_range.mpr hj) (fun s _ hs' ↦ by
      have hle : ¬ s ≤ (j : ℕ) := fun hle ↦ hs' (mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [ite_eq_right hle, zero_mul])]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hs))]
    ring
  rw [sum_congr rfl fun j _ ↦ h j, sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- The regrouping for the conversion coefficients of the odd layout, with the quotient
numerators. -/
private theorem sum_oddConversion_quotient {L : ℕ} (l : Fin L) (g : ℕ → ℝ) :
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) * ((2 * (j : ℝ) + 1) *
        ∑ n ∈ range (2 * j + 1), (trigQuotientWeight n (2 * j + 1) : ℝ) * g n) =
      ∑ s ∈ range L, (oddQuotientNumerator L l s : ℝ) / 2 ^ (4 * L) * g (2 * s) := by
  rw [sum_mul_odd_mul_quotient_odd (fun j ↦ (Eigenpair.angularConversion L l j : ℝ)) g]
  refine sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [oddQuotientNumerator, Nat.cast_mul, Nat.cast_sum, mul_div_assoc, sum_div,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ((if s ≤ j then
      (2 * j + 1) * oddConversionNumerator L l j else 0 : ℕ) : ℝ) / 2 ^ (4 * L))]
  congr 1
  · split_ifs <;> norm_num
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [angularConversion_eq_numerator l j]
    split_ifs <;> push_cast <;> ring

/-- The radial quotient families of the odd layout:
`∑_j c_j (derivModes (divSinModes Y)) 0 (2j+1)` regrouped by the even frequencies. -/
theorem sum_oddConversion_derivModes_divSinModes {L : ℕ} (l : Fin L) (Y : Fin 2 → ℕ → ℝ) :
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        (derivModes (divSinModes Y)) 0 (2 * j + 1) =
      -∑ s ∈ range L, (oddQuotientNumerator L l s : ℝ) / 2 ^ (4 * L) * Y 0 (2 * s) := by
  rw [← sum_oddConversion_quotient l (Y 0), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [derivModes, divSinModes, Fin.isValue, ↓reduceIte, one_ne_zero]
  push_cast
  ring

/-- The polar quotient families of the odd layout:
`∑_j c_j (2j+1) (divSinModes Y) 1 (2j+1)` regrouped by the even frequencies. -/
theorem sum_oddConversion_odd_mul_divSinModes {L : ℕ} (l : Fin L) (Y : Fin 2 → ℕ → ℝ) :
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        ((2 * (j : ℝ) + 1) * (divSinModes Y) 1 (2 * j + 1)) =
      ∑ s ∈ range L, (oddQuotientNumerator L l s : ℝ) / 2 ^ (4 * L) * Y 0 (2 * s) := by
  rw [← sum_oddConversion_quotient l (Y 0)]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]

/-- The swirl quotient families of the odd layout: `(divSinModes Y) 1 (2l+2)` regrouped by the
odd frequencies, with the weight `2` for `t ≤ l`. -/
theorem divSinModes_oddSwirl_eq {L : ℕ} (l : Fin L) (Y : Fin 2 → ℕ → ℝ) :
    (divSinModes Y) 1 (2 * l + 2) =
      ∑ t ∈ range L, (if t ≤ (l : ℕ) then (2 : ℝ) else 0) * Y 0 (2 * t + 1) := by
  have hl : (l : ℕ) + 1 ≤ L := l.isLt
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [show 2 * (l : ℕ) + 2 = 2 * ((l : ℕ) + 1) by ring, sum_range_trigQuotientWeight_even,
    ← sum_subset (range_subset_range.mpr hl) (fun t _ ht' ↦ by
      have hle : ¬ t ≤ (l : ℕ) := fun hle ↦ ht' (mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [ite_eq_right hle, zero_mul])]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp ht))]

/-! ### The conversion rows -/

variable {T : ThetaTables Lp P} {O : OddTables L}

/-- The angular part of the family `radialId` of the odd layout from the conversion rows and
the cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_radialId (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) * B 0 (2 * j + 1) =
      ∑ k ∈ range L, (signedSlot O.wc k (O.conv l) : ℝ) / 2 ^ (4 * L) *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hO.conv_slot l l.isLt k hk, hT.cos_mode (by omega) hn, angularConversion_eq_numerator]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `radialDθ` of the odd layout from the conversion rows and
the sine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_radialDθ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) * (derivModes B) 0 (2 * j + 1) =
      ∑ k ∈ range L, (signedSlot O.wc k (O.conv l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hO.conv_slot l l.isLt k hk, hT.sin_mode (by omega) hn, angularConversion_eq_numerator]
  simp only [B, derivModes_zero]
  push_cast
  ring

/-- The angular part of the family `polarId` of the odd layout from the conversion rows and
the sine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_polarId (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        ((2 * (j : ℝ) + 1) * B 1 (2 * j + 1)) =
      ∑ k ∈ range L, (signedSlot O.wc k (O.conv l) : ℝ) / 2 ^ (4 * L) *
        ((((2 * k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hO.conv_slot l l.isLt k hk, hT.sin_mode (by omega) hn, angularConversion_eq_numerator]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `polarDθ` of the odd layout from the conversion rows and
the cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_polarDθ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        ((2 * (j : ℝ) + 1) * (derivModes B) 1 (2 * j + 1)) =
      ∑ k ∈ range L, (signedSlot O.wc k (O.conv l) : ℝ) / 2 ^ (4 * L) *
        (((((2 * k + 1) ^ 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hO.conv_slot l l.isLt k hk, hT.cos_mode (by omega) hn, angularConversion_eq_numerator]
  simp only [B, derivModes_one]
  push_cast
  ring

/-! ### The quotient rows -/

/-- The angular part of the family `radialQ` of the odd layout from the quotient rows and the
cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_radialQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        (derivModes (divSinModes B)) 0 (2 * j + 1) =
      ∑ k ∈ range L, (signedSlot O.wq k (O.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_oddConversion_derivModes_divSinModes l, ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hO.quot_slot l l.isLt s hs', hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `radialDθQ` of the odd layout from the quotient rows and
the sine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_radialDθQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        (derivModes (divSinModes (derivModes B))) 0 (2 * j + 1) =
      ∑ k ∈ range L, (signedSlot O.wq k (O.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((2 * k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_oddConversion_derivModes_divSinModes l, ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hO.quot_slot l l.isLt s hs', hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

/-- The angular part of the family `polarQ` of the odd layout from the quotient rows and the
cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_polarQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        ((2 * (j : ℝ) + 1) * (divSinModes B) 1 (2 * j + 1)) =
      ∑ k ∈ range L, (signedSlot O.wq k (O.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_oddConversion_odd_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hO.quot_slot l l.isLt s hs', hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `polarDθQ` of the odd layout from the quotient rows and the
sine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_polarDθQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        ((2 * (j : ℝ) + 1) * (divSinModes (derivModes B)) 1 (2 * j + 1)) =
      ∑ k ∈ range L, (signedSlot O.wq k (O.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_oddConversion_odd_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hO.quot_slot l l.isLt s hs', hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

/-- The angular part of the family `polarDθDθQ` of the odd layout from the quotient rows and
the cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_polarDθDθQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin L, (Eigenpair.angularConversion L l j : ℝ) *
        ((2 * (j : ℝ) + 1) * (divSinModes (derivModes (derivModes B))) 1 (2 * j + 1)) =
      ∑ k ∈ range L, (signedSlot O.wq k (O.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - ((4 * k ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_oddConversion_odd_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hO.quot_slot l l.isLt s hs', hT.cos_mode (by omega) hn]
  simp only [B, derivModes_zero, derivModes_one]
  push_cast
  ring

/-! ### The swirl rows -/

/-- The angular part of the family `swirlQ` of the odd layout from the swirl rows and the
cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_swirlQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (divSinModes B) 1 (2 * l + 2) =
      ∑ k ∈ range L, (signedSlot 240 k (O.swirl l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_oddSwirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [hO.swirl_slot l l.isLt t ht', hT.cos_mode (by omega) hn]
  simp only [B]
  split_ifs <;> push_cast <;> ring

/-- The angular part of the family `swirlDθQ` of the odd layout from the swirl rows and the
sine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_swirlDθQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (divSinModes (derivModes B)) 1 (2 * l + 2) =
      ∑ k ∈ range L, (signedSlot 240 k (O.swirl l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_oddSwirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [hO.swirl_slot l l.isLt t ht', hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  split_ifs <;> push_cast <;> ring

/-- The angular part of the family `swirlDθDθQ` of the odd layout from the swirl rows and the
cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_swirlDθDθQ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (divSinModes (derivModes (derivModes B))) 1 (2 * l + 2) =
      ∑ k ∈ range L, (signedSlot 240 k (O.swirl l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - (((2 * k + 1) ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_oddSwirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [hO.swirl_slot l l.isLt t ht', hT.cos_mode (by omega) hn]
  simp only [B, derivModes_zero, derivModes_one]
  split_ifs <;> push_cast <;> ring

/-! ### The identity rows -/

/-- The angular part of the family `swirlId` of the odd layout from the identity rows and the
sine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_swirlId (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    B 1 (2 * l + 2) =
      ∑ k ∈ range L, (signedSlot 240 k (O.ident l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 2)) : ℝ) / 2 ^ 62) := by
  intro B
  have hl := l.isLt
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hO.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hO.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.sin_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `swirlDθ` of the odd layout from the identity rows and the
cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_swirlDθ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp) (l : Fin L)
    {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (derivModes B) 1 (2 * l + 2) =
      ∑ k ∈ range L, (signedSlot 240 k (O.ident l) : ℝ) / 2 ^ 0 *
        ((((2 * k + 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 2)) : ℝ) / 2 ^ 62) := by
  intro B
  have hl := l.isLt
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hO.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hO.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.cos_mode (by omega) hn]
  simp only [B, derivModes_one]
  push_cast
  ring

/-- The angular part of the family `pressureId` of the odd layout from the identity rows and
the cosine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_pressureId (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    B 0 (2 * l + 1) =
      ∑ k ∈ range L, (signedSlot 240 k (O.ident l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  have hl := l.isLt
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hO.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hO.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `pressureDθ` of the odd layout from the identity rows and
the sine rows of sound tables, for every `L ≤ Lp`, `P`, `l < L` and node `n ≤ P`. -/
theorem OddTables.Sound.form_pressureDθ (hO : O.Sound) (hT : T.Sound) (hL : L ≤ Lp)
    (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (derivModes B) 0 (2 * l + 1) =
      ∑ k ∈ range L, (signedSlot 240 k (O.ident l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  have hl := l.isLt
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hO.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hO.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Exact.EigenResidual
