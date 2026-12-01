/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.RowParts
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddForms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Cosine coefficients of the angular functions of an odd field

## Motivation

The row program of the forcing fields of (4.57) of arXiv:2509.25116v3 (p. 40) runs the columns
`l ≥ 1` and the swirl of the eigenfunction through level 8's two stages with coefficient rows of
its own (`oddLamRowOf`). Which numbers are these rows meant to hold, and which functions of `θ`
do they stand for?

## The idea

At a fixed `β` every transported value of an odd field is `sin^σ θ` times a cosine series in `θ`
(`σ = 0` or `1`), as for an even field. The angular functions of the column `l` are
`P_{2l+1}(cos θ) = ∑ⱼ c_{lj} cos ((2j+1) θ)`, its negative derivative
`∑ⱼ (2j+1) c_{lj} sin ((2j+1) θ)` and `sin ((2l+2) θ)`. They give six cosine kinds `κ`, with the
roles of level 8's six kinds and the parities exchanged; the coefficient of `cos (f θ)` is
`± oddCosNumer L κ l f / cosDenom L κ` with level 8's sign and denominator:

* `0`: the radial function, `oddConversionNumerator L l k` at `f = 2k + 1`;
* `1`: its `θ`-derivative over `sin θ`, `-oddQuotientNumerator L l s` at `f = 2s`;
* `2`: the polar function over `sin θ`, `oddQuotientNumerator L l s` at `f = 2s`;
* `3`: the `θ`-derivative of the polar function, `f² oddConversionNumerator L l k` at
  `f = 2k + 1`;
* `4`: the `θ`-derivative of the swirl function, `2l + 2` at `f = 2l + 2`;
* `5`: the swirl function over `sin θ`, `2` at `f = 2t + 1`, `t ≤ l`.

The quotients by `sin θ` are the regroupings `sin ((2j+1) θ) / sin θ = 1 + 2 ∑ cos (2tθ)` and
`sin ((2l+2) θ) / sin θ = 2 ∑ cos ((2t+1) θ)` of the certificate of the eigenpair. On the window
`T` the coefficient of `cos (f θ)` is split in two halves at `T ± f`, scaled by `2^q` and rounded
to the nearest integer (`oddLaurentCoeffInt`). The polar kinds carry no angular scale, because
the stored polar rows of an odd field are the polar coefficients themselves.

## Main results

All for every number of columns `L`, every window, every scale and every column (scope: all).

* `oddCosNumer`, `oddLaurentCoeffNat`, `oddLaurentCoeffInt`, `oddCosCoeff`, `oddLaurentExact`: the
  numerators, the rounded coefficients and the exact coefficients.
* `abs_oddLaurentCoeffInt_sub_le`: a rounded coefficient is within `1/2` of `2^q` times the exact
  one.
* `scalarAngularBasis_eq_laurent`, `neg_polarAngularBasis_eq_laurent`,
  `polarAngularBasis_eq_laurent`, `polarDeriv_eq_laurent`, `swirlDeriv_eq_laurent`,
  `swirlDivSin_eq_laurent`, `swirl_eq_laurent`: the angular functions as cosine series of the
  six kinds on the window `2L`, at every `θ`.
* `oddLaurentCoeffInt_symm`, `oddLaurentCoeffInt_parity`: the rounded rows are symmetric and
  vanish off the parity of their kind (`oddKindParity`: odd for `0, 3, 5`, even for `1, 2, 4`).
* `LaurentKernel.cosPartVal_symm_of_rows`, `cosPartVal_parity_of_rows` (all programs, all
  symmetric rows with a parity): the cosine parts of a program inherit the symmetry and the
  parity of its coefficient rows. Level 8's `cosPartVal_symm`, `cosPartVal_parity` are the even
  class (two `example`s), `cosPartVal_symm_odd`, `cosPartVal_parity_odd` the odd class
  (`OddLamRows`, `oddPartParity`).

## Relations

The twins for the even class are `cosNumer`, `laurentCoeffInt`
(`Profile/FiniteRank/Laurent/Coefficients.lean`), `laurentExact`, `cosCoeff` and the seven
`…Part_eq_laurent` (`Laurent/Angular.lean`), `abs_laurentCoeffInt_sub_le`
(`Laurent/Bridge.lean`), `laurentCoeffInt_symm`, `laurentCoeffInt_parity`, `LamRows`,
`cosPartVal_symm`, `cosPartVal_parity` (`Laurent/RowParts.lean`). `cosSign`, `cosDenom`,
`freqOf`, `roundNat`, `abs_roundNat_sub_le`, `sum_cos_eq_laurentCos`,
`sum_range_two_mul_add_one` and `trigModes_sin_eq` of level 8 are used as they are. The numerators
`oddConversionNumerator`, `oddQuotientNumerator` and the regroupings
`sum_oddConversion_odd_mul_divSinModes`, `divSinModes_oddSwirl_eq` are those of
`ExactCert/EigenResidual/OddForms.lean`. The program rows `oddLamRowOf`
(`Exact/Transport/RowPrograms.lean`) are compared with `oddLaurentCoeffInt` in
`Exact/Transport/OddRows.lean`, and the bridge to the tables of an odd field is
`Exact/Transport/OddBridge.lean`.

## What stays open

Nothing here. No bound of the size of the coefficients is proved in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (angularConversion scalarAngularBasis
  polarAngularBasis)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (oddConversionNumerator oddQuotientNumerator
  angularConversion_eq_numerator sum_oddConversion_odd_mul_divSinModes divSinModes_oddSwirl_eq)

/-! ### The numerators and the rounded coefficients -/

/-- The absolute value of the numerator of the coefficient of `cos (f θ)` in the cosine kind `κ`
of the column `l` of an odd field with `L` columns. -/
def oddCosNumer (L κ l f : ℕ) : ℕ :=
  match κ with
  | 0 => if f % 2 = 1 then oddConversionNumerator L l (f / 2) else 0
  | 1 => if f % 2 = 0 then oddQuotientNumerator L l (f / 2) else 0
  | 2 => if f % 2 = 0 then oddQuotientNumerator L l (f / 2) else 0
  | 3 => if f % 2 = 1 then f ^ 2 * oddConversionNumerator L l (f / 2) else 0
  | 4 => if f = 2 * l + 2 then 2 * l + 2 else 0
  | _ => if f % 2 = 1 ∧ f / 2 ≤ l then 2 else 0

/-- The absolute value of the rounded Laurent coefficient of index `i` on the window `T` of the
kind `κ` of the column `l` of an odd field, scaled by `2^q`. -/
def oddLaurentCoeffNat (L T q κ l i : ℕ) : ℕ :=
  roundNat (2 ^ q * oddCosNumer L κ l (freqOf T i) * (if freqOf T i = 0 then 2 else 1))
    (2 * cosDenom L κ)

/-- The rounded Laurent coefficient of index `i` on the window `T` of the kind `κ` of the column
`l` of an odd field, scaled by `2^q`. -/
def oddLaurentCoeffInt (L T q κ l i : ℕ) : ℤ := cosSign κ * oddLaurentCoeffNat L T q κ l i

/-- The coefficient of `cos (f θ)` in the kind `κ` of the column `l` of an odd field. -/
noncomputable def oddCosCoeff (L κ l f : ℕ) : ℝ :=
  (cosSign κ : ℝ) * (oddCosNumer L κ l f : ℝ) / (cosDenom L κ : ℝ)

/-- The exact Laurent coefficient of index `i` of the kind `κ` of an odd field on the window `T`:
the cosine coefficient at the frequency `0`, half of it at the frequencies `≠ 0`. -/
noncomputable def oddLaurentExact (L T κ l i : ℕ) : ℝ :=
  if freqOf T i = 0 then oddCosCoeff L κ l 0 else oddCosCoeff L κ l (freqOf T i) / 2

/-- **The rounding of the coefficients of the odd class.** A rounded Laurent coefficient is
within `1/2` of `2^q` times the exact one, for every kind, column, window and scale. -/
theorem abs_oddLaurentCoeffInt_sub_le (L T q κ l i : ℕ) :
    |(oddLaurentCoeffInt L T q κ l i : ℝ) - 2 ^ q * oddLaurentExact L T κ l i| ≤ 1 / 2 := by
  have hd := cosDenom_pos L κ
  set m : ℕ := if freqOf T i = 0 then 2 else 1 with hm
  have hex : 2 ^ q * oddLaurentExact L T κ l i = (cosSign κ : ℝ) *
      ((2 ^ q * oddCosNumer L κ l (freqOf T i) * m : ℕ) : ℝ) /
        ((2 * cosDenom L κ : ℕ) : ℝ) := by
    unfold oddLaurentExact oddCosCoeff
    by_cases h0 : freqOf T i = 0
    · rw [ite_eq_left h0, show m = 2 by rw [hm, ite_eq_left h0], h0]
      push_cast
      field_simp
    · rw [ite_eq_right h0, show m = 1 by rw [hm, ite_eq_right h0]]
      push_cast
      field_simp
  rw [hex]
  unfold oddLaurentCoeffInt oddLaurentCoeffNat
  rw [← hm]
  set N := 2 ^ q * oddCosNumer L κ l (freqOf T i) * m
  set Dd := 2 * cosDenom L κ
  have h := abs_roundNat_sub_le N (d := Dd) (by positivity)
  have e : ((cosSign κ * (roundNat N Dd : ℤ) : ℤ) : ℝ) - (cosSign κ : ℝ) * (N : ℝ) / (Dd : ℝ) =
      (cosSign κ : ℝ) * ((roundNat N Dd : ℝ) - (N : ℝ) / Dd) := by push_cast; ring
  rw [e, abs_mul, cosSign_abs, one_mul]
  exact h

/-! ### Cosine sums and Laurent series -/

/-- A cosine sum through the frequency `2L` whose coefficients vanish at the odd frequencies is
the sum over the even frequencies, for every sequence of coefficients. -/
theorem sum_mul_cos_of_odd_eq_zero {L : ℕ} {c : ℕ → ℝ} (h : ∀ f, f % 2 = 1 → c f = 0) (θ : ℝ) :
    ∑ f ∈ range (2 * L + 1), c f * Real.cos (f * θ) =
      ∑ k ∈ range (L + 1), c (2 * k) * Real.cos ((2 * k : ℕ) * θ) := by
  rw [sum_range_two_mul_add_one, add_eq_left]
  exact sum_eq_zero fun k _ ↦ by rw [h _ (by omega), zero_mul]

/-- A cosine sum through the frequency `2L` whose coefficients vanish at the even frequencies is
the sum over the odd frequencies, for every sequence of coefficients. -/
theorem sum_mul_cos_of_even_eq_zero {L : ℕ} {c : ℕ → ℝ} (h : ∀ f, f % 2 = 0 → c f = 0)
    (θ : ℝ) :
    ∑ f ∈ range (2 * L + 1), c f * Real.cos (f * θ) =
      ∑ k ∈ range L, c (2 * k + 1) * Real.cos ((2 * k + 1 : ℕ) * θ) := by
  rw [sum_range_two_mul_add_one, add_eq_right]
  exact sum_eq_zero fun k _ ↦ by rw [h _ (by omega), zero_mul]

/-- Level 8's `sum_cosCoeff_even` is the case of the coefficients of an even kind. -/
example : type_of% @sum_cosCoeff_even := by
  intro L κ l h θ
  exact sum_mul_cos_of_odd_eq_zero (c := cosCoeff L κ l) h θ

/-- Level 8's `sum_cosCoeff_odd` is the case of the coefficients of an even kind. -/
example : type_of% @sum_cosCoeff_odd := by
  intro L κ l h θ
  exact sum_mul_cos_of_even_eq_zero (c := cosCoeff L κ l) h θ

/-- The Laurent series of the exact coefficients of a kind of the odd class is the cosine series
with the coefficients `oddCosCoeff` through the frequency `T`. -/
theorem laurentCos_oddLaurentExact (L T κ l : ℕ) (θ : ℝ) :
    laurentCos T (oddLaurentExact L T κ l) θ =
      ∑ f ∈ range (T + 1), oddCosCoeff L κ l f * Real.cos (f * θ) := by
  rw [sum_cos_eq_laurentCos]
  rfl

/-- The kinds `0`, `3` and `5` of the odd class have no even frequency. -/
theorem oddCosCoeff_even_zero {L l f : ℕ} (κ : ℕ) (hκ : κ = 0 ∨ κ = 3 ∨ κ = 5)
    (hf : f % 2 = 0) : oddCosCoeff L κ l f = 0 := by
  unfold oddCosCoeff oddCosNumer
  rcases hκ with rfl | rfl | rfl <;> simp [hf]

/-- The kinds `1` and `2` of the odd class have no odd frequency. -/
theorem oddCosCoeff_odd_zero {L l f : ℕ} (κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (hf : f % 2 = 1) :
    oddCosCoeff L κ l f = 0 := by
  unfold oddCosCoeff oddCosNumer
  rcases hκ with rfl | rfl <;> simp [hf]

/-- At the odd frequencies the kind `0` has the conversion coefficients on the scale
`2^(4L)`. -/
theorem oddCosCoeff_zero_odd (L l k : ℕ) :
    oddCosCoeff L 0 l (2 * k + 1) = (oddConversionNumerator L l k : ℝ) / 2 ^ (4 * L) := by
  have h : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  have hn : oddCosNumer L 0 l (2 * k + 1) = oddConversionNumerator L l k := by
    simp only [oddCosNumer, h, h2, ↓reduceIte]
  have hs : cosSign 0 = 1 := rfl
  have hd : cosDenom L 0 = 2 ^ (4 * L) := by unfold cosDenom; rw [ite_eq_left (by norm_num)]
  unfold oddCosCoeff
  rw [hn, hs, hd]
  push_cast
  ring

/-- At the frequency `2k + 1` the kind `3` has `(2k+1)²` times the conversion coefficient. -/
theorem oddCosCoeff_three_odd (L l k : ℕ) :
    oddCosCoeff L 3 l (2 * k + 1) =
      (2 * (k : ℝ) + 1) ^ 2 * (oddConversionNumerator L l k : ℝ) / 2 ^ (4 * L) := by
  have h : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  have hn : oddCosNumer L 3 l (2 * k + 1) = (2 * k + 1) ^ 2 * oddConversionNumerator L l k := by
    simp only [oddCosNumer, h, h2, ↓reduceIte]
  have hs : cosSign 3 = 1 := rfl
  have hd : cosDenom L 3 = 2 ^ (4 * L) := by unfold cosDenom; rw [ite_eq_left (by norm_num)]
  unfold oddCosCoeff
  rw [hn, hs, hd]
  push_cast
  ring

/-- At the even frequencies the kind `2` has the quotient coefficients on the scale `2^(4L)`. -/
theorem oddCosCoeff_two_even (L l s : ℕ) :
    oddCosCoeff L 2 l (2 * s) = (oddQuotientNumerator L l s : ℝ) / 2 ^ (4 * L) := by
  have h : (2 * s) % 2 = 0 := by omega
  have h2 : 2 * s / 2 = s := by omega
  have hn : oddCosNumer L 2 l (2 * s) = oddQuotientNumerator L l s := by
    simp only [oddCosNumer, h, h2, ↓reduceIte]
  have hs : cosSign 2 = 1 := rfl
  have hd : cosDenom L 2 = 2 ^ (4 * L) := by unfold cosDenom; rw [ite_eq_left (by norm_num)]
  unfold oddCosCoeff
  rw [hn, hs, hd]
  push_cast
  ring

/-- The coefficients of the kind `1` are the negatives of those of the kind `2`. -/
theorem oddCosCoeff_one_eq_neg (L l f : ℕ) : oddCosCoeff L 1 l f = -oddCosCoeff L 2 l f := by
  have hn : oddCosNumer L 1 l f = oddCosNumer L 2 l f := rfl
  have hd : cosDenom L 1 = cosDenom L 2 := rfl
  have h1 : cosSign 1 = -1 := rfl
  have h2 : cosSign 2 = 1 := rfl
  unfold oddCosCoeff
  rw [hn, hd, h1, h2]
  push_cast
  ring

/-- The kind `4` has its one coefficient `2l + 2` at the frequency `2l + 2`. -/
theorem oddCosCoeff_four (L l f : ℕ) :
    oddCosCoeff L 4 l f = if f = 2 * l + 2 then (2 * (l : ℝ) + 2) else 0 := by
  unfold oddCosCoeff oddCosNumer cosSign cosDenom
  split_ifs <;> simp_all

/-- The kind `5` has the coefficient `2` at the odd frequencies `2t + 1`, `t ≤ l`. -/
theorem oddCosCoeff_five (L l f : ℕ) :
    oddCosCoeff L 5 l f = if f % 2 = 1 ∧ f / 2 ≤ l then 2 else 0 := by
  unfold oddCosCoeff oddCosNumer cosSign cosDenom
  split_ifs <;> simp_all

/-- The quotient numerator of the odd class vanishes at the indices from `L` on. -/
theorem oddQuotientNumerator_eq_zero {L l s : ℕ} (hs : L ≤ s) :
    oddQuotientNumerator L l s = 0 := by
  have h : ∑ j ∈ range L, (if s ≤ j then (2 * j + 1) * oddConversionNumerator L l j else 0) =
      0 :=
    sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega)
  unfold oddQuotientNumerator
  rw [h, mul_zero]

/-- The cosine sum of the kind `2`: the quotient coefficients at the even frequencies below
`2L`. -/
theorem sum_oddCosCoeff_two (L l : ℕ) (θ : ℝ) :
    ∑ f ∈ range (2 * L + 1), oddCosCoeff L 2 l f * Real.cos (f * θ) =
      ∑ s ∈ range L, (oddQuotientNumerator L l s : ℝ) / 2 ^ (4 * L) *
        Real.cos ((2 * s : ℕ) * θ) := by
  rw [sum_mul_cos_of_odd_eq_zero (c := oddCosCoeff L 2 l)
      (fun f hf ↦ oddCosCoeff_odd_zero 2 (Or.inr rfl) hf),
    sum_range_succ, oddCosCoeff_two_even, oddQuotientNumerator_eq_zero le_rfl, Nat.cast_zero,
    zero_div, zero_mul, add_zero]
  exact sum_congr rfl fun s _ ↦ by rw [oddCosCoeff_two_even]

/-- The cosine sum of the kind `5`: the coefficient `2` at the odd frequencies `2t + 1`,
`t ≤ l`. -/
theorem sum_oddCosCoeff_five (L l : ℕ) (θ : ℝ) :
    ∑ f ∈ range (2 * L + 1), oddCosCoeff L 5 l f * Real.cos (f * θ) =
      ∑ t ∈ range L, (if t ≤ l then (2 : ℝ) else 0) * Real.cos ((2 * t + 1 : ℕ) * θ) := by
  rw [sum_mul_cos_of_even_eq_zero (c := oddCosCoeff L 5 l)
    (fun f hf ↦ oddCosCoeff_even_zero 5 (Or.inr (Or.inr rfl)) hf)]
  refine sum_congr rfl fun t _ ↦ ?_
  have h : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  rw [oddCosCoeff_five, h, h2]
  -- the goal is `(if 1 = 1 ∧ t ≤ l then 2 else 0) * _ = (if t ≤ l then 2 else 0) * _`
  simp only [true_and]

/-! ### The six kinds as cosine series -/

variable {L : ℕ} (l : Fin L) (θ : ℝ)

/-- **The radial function of an odd field** is the Laurent series of the kind `0` on the window
`2L`, for every column and every `θ`. -/
theorem scalarAngularBasis_eq_laurent :
    scalarAngularBasis L l θ = laurentCos (2 * L) (oddLaurentExact L (2 * L) 0 l) θ := by
  rw [laurentCos_oddLaurentExact, sum_mul_cos_of_even_eq_zero (c := oddCosCoeff L 0 l)
    (fun f hf ↦ oddCosCoeff_even_zero 0 (Or.inl rfl) hf), scalarAngularBasis, Finset.sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [oddCosCoeff_zero_odd, angularConversion_eq_numerator]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- **The `θ`-derivative of the polar function of an odd field**,
`∑ⱼ (2j+1)² c_{lj} cos ((2j+1) θ)`, is the Laurent series of the kind `3` on the window `2L`. -/
theorem polarDeriv_eq_laurent :
    ∑ j : Fin L, (2 * (j : ℝ) + 1) ^ 2 * (angularConversion L l j : ℝ) *
        Real.cos ((2 * (j : ℝ) + 1) * θ) =
      laurentCos (2 * L) (oddLaurentExact L (2 * L) 3 l) θ := by
  rw [laurentCos_oddLaurentExact, sum_mul_cos_of_even_eq_zero (c := oddCosCoeff L 3 l)
    (fun f hf ↦ oddCosCoeff_even_zero 3 (Or.inr (Or.inl rfl)) hf), Finset.sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [oddCosCoeff_three_odd, angularConversion_eq_numerator]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The polar function of an odd field in the modes at `θ` is `sin θ` times the cosine sum of
the quotient coefficients: the regrouping `sum_oddConversion_odd_mul_divSinModes` at the exact
modes. -/
theorem sum_oddConv_mul_sin :
    ∑ j : Fin L, (angularConversion L l j : ℝ) * ((2 * (j : ℝ) + 1) *
        (trigModes θ) 1 (2 * j + 1)) =
      Real.sin θ * ∑ s ∈ range L, (oddQuotientNumerator L l s : ℝ) / 2 ^ (4 * L) *
        Real.cos ((2 * s : ℕ) * θ) := by
  have h := sum_oddConversion_odd_mul_divSinModes l (trigModes θ)
  calc _ = ∑ j : Fin L, Real.sin θ * ((angularConversion L l j : ℝ) *
          ((2 * (j : ℝ) + 1) * divSinModes (trigModes θ) 1 (2 * j + 1))) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [trigModes_sin_eq]
        ring
    _ = Real.sin θ * ∑ s ∈ range L, (oddQuotientNumerator L l s : ℝ) / 2 ^ (4 * L) *
          trigModes θ 0 (2 * s) := by rw [← mul_sum, h]
    _ = _ := rfl

/-- **The polar function of an odd field** is `sin θ` times the Laurent series of the kind `2`
on the window `2L`, for every column and every `θ`. -/
theorem polarAngularBasis_eq_laurent :
    polarAngularBasis L l θ =
      Real.sin θ * laurentCos (2 * L) (oddLaurentExact L (2 * L) 2 l) θ := by
  have h : polarAngularBasis L l θ = ∑ j : Fin L, (angularConversion L l j : ℝ) *
      ((2 * (j : ℝ) + 1) * (trigModes θ) 1 (2 * j + 1)) := by
    unfold polarAngularBasis
    refine sum_congr rfl fun j _ ↦ ?_
    change (2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ) *
        Real.sin ((2 * (j : ℝ) + 1) * θ) = (angularConversion L l j : ℝ) *
      ((2 * (j : ℝ) + 1) * Real.sin (((2 * (j : ℕ) + 1 : ℕ) : ℝ) * θ))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [h, sum_oddConv_mul_sin, laurentCos_oddLaurentExact, sum_oddCosCoeff_two]

/-- **The `θ`-derivative of the radial function of an odd field**, the negative of the polar
function, is `sin θ` times the Laurent series of the kind `1` on the window `2L`. -/
theorem neg_polarAngularBasis_eq_laurent :
    -polarAngularBasis L l θ =
      Real.sin θ * laurentCos (2 * L) (oddLaurentExact L (2 * L) 1 l) θ := by
  have h1 : laurentCos (2 * L) (oddLaurentExact L (2 * L) 1 l) θ =
      -laurentCos (2 * L) (oddLaurentExact L (2 * L) 2 l) θ := by
    rw [laurentCos_oddLaurentExact, laurentCos_oddLaurentExact, ← sum_neg_distrib]
    exact sum_congr rfl fun f _ ↦ by rw [oddCosCoeff_one_eq_neg, neg_mul]
  rw [h1, polarAngularBasis_eq_laurent, mul_neg]

/-- **The `θ`-derivative of the swirl function of an odd field**, `(2l+2) cos ((2l+2) θ)`, is
the Laurent series of the kind `4` on the window `2L`. -/
theorem swirlDeriv_eq_laurent :
    (2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) =
      laurentCos (2 * L) (oddLaurentExact L (2 * L) 4 l) θ := by
  rw [laurentCos_oddLaurentExact, sum_eq_single (2 * (l : ℕ) + 2)]
  · rw [oddCosCoeff_four, ite_eq_left rfl]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  · intro f _ hf
    rw [oddCosCoeff_four, ite_eq_right hf, zero_mul]
  · intro h
    exact absurd (mem_range.mpr (by have := l.isLt; omega)) h

/-- **The swirl function of an odd field over `sin θ`**, in the quotient modes at `θ`, is the
Laurent series of the kind `5` on the window `2L`: `sin ((2l+2) θ) / sin θ =
2 ∑_{t ≤ l} cos ((2t+1) θ)`, also where `sin θ = 0`. -/
theorem swirlDivSin_eq_laurent :
    (divSinModes (trigModes θ)) 1 (2 * l + 2) =
      laurentCos (2 * L) (oddLaurentExact L (2 * L) 5 l) θ := by
  rw [laurentCos_oddLaurentExact, sum_oddCosCoeff_five, divSinModes_oddSwirl_eq l]
  rfl

/-- **The swirl function of an odd field**, `sin ((2l+2) θ)`, is `sin θ` times the Laurent
series of the kind `5` on the window `2L`. -/
theorem swirl_eq_laurent :
    Real.sin ((2 * (l : ℝ) + 2) * θ) =
      Real.sin θ * laurentCos (2 * L) (oddLaurentExact L (2 * L) 5 l) θ := by
  rw [← swirlDivSin_eq_laurent, ← trigModes_sin_eq]
  change Real.sin ((2 * (l : ℝ) + 2) * θ) = Real.sin (((2 * (l : ℕ) + 2 : ℕ) : ℝ) * θ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-! ### Symmetry and parity of the rounded rows -/

/-- The parity of the frequencies of the kind `κ` of the odd class: the opposite of level 8's
`kindParity`. -/
def oddKindParity (κ : ℕ) : ℕ :=
  match κ with
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | _ => 1

/-- The rounded Laurent coefficients of the odd class are symmetric about the centre of the
window. -/
theorem oddLaurentCoeffInt_symm (L T q κ l : ℕ) {i : ℕ} (hi : i ≤ 2 * T) :
    oddLaurentCoeffInt L T q κ l (2 * T - i) = oddLaurentCoeffInt L T q κ l i := by
  unfold oddLaurentCoeffInt oddLaurentCoeffNat
  rw [freqOf_symm hi]

/-- A nonzero numerator of the odd class has the frequency parity of its kind. -/
theorem oddCosNumer_parity {L κ l f : ℕ} (h : oddCosNumer L κ l f ≠ 0) :
    f % 2 = oddKindParity κ := by
  unfold oddCosNumer at h
  -- level 8's proof of `cosNumer_parity`; the last kind has a conjunction as its condition
  rcases κ with _ | _ | _ | _ | _ | κ <;> simp only [oddKindParity] <;>
    split_ifs at h with hf <;> first | omega | exact absurd rfl h

/-- A nonzero rounded Laurent coefficient of the odd class has the frequency parity of its
kind. -/
theorem oddLaurentCoeffInt_parity {L T q κ l i : ℕ} (h : oddLaurentCoeffInt L T q κ l i ≠ 0) :
    freqOf T i % 2 = oddKindParity κ := by
  refine oddCosNumer_parity (L := L) (l := l) fun h0 ↦ h ?_
  unfold oddLaurentCoeffInt oddLaurentCoeffNat roundNat
  rw [h0]
  have hd : 0 < 2 * cosDenom L κ := Nat.mul_pos (by norm_num) (cosDenom_pos L κ)
  simp only [mul_zero, zero_mul, Nat.zero_add]
  rw [Nat.div_eq_of_lt (by omega)]
  simp

namespace LaurentKernel

variable {K : LaurentKernel}

/-- **Symmetric coefficient rows give symmetric cosine parts**, for every program whose
coefficient rows are a family `Λ κ l` of rows that are symmetric about the centre of the
window. -/
theorem cosPartVal_symm_of_rows {Λ : ℕ → ℕ → ℕ → ℤ}
    (hlam : ∀ g < 6, ∀ t < groupSize g, ∀ l < K.L, ∀ i < K.q,
      K.lamVal g l (K.q * t + i) = Λ (groupKind g t) l i)
    (hsymm : ∀ κ l i, i ≤ 2 * K.T → Λ κ l (2 * K.T - i) = Λ κ l i) (a v j : ℕ) {i : ℕ}
    (hi : i < K.q) : K.cosPartVal a v j (2 * K.T - i) = K.cosPartVal a v j i := by
  have hq : K.q = 2 * K.T + 1 := rfl
  obtain ⟨hg, ht⟩ := partGroup_lt v
  rw [cosPartVal_eq, cosPartVal_eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hlam _ hg _ ht l l.isLt _ (by omega), hlam _ hg _ ht l l.isLt i hi,
    hsymm _ _ _ (by omega)]

/-- **Coefficient rows with a parity give cosine parts with that parity**, for every program
with an even window whose coefficient rows are a family `Λ κ l` of rows that vanish off the
frequencies of the parity `par κ`. -/
theorem cosPartVal_parity_of_rows {Λ : ℕ → ℕ → ℕ → ℤ} {par : ℕ → ℕ}
    (hlam : ∀ g < 6, ∀ t < groupSize g, ∀ l < K.L, ∀ i < K.q,
      K.lamVal g l (K.q * t + i) = Λ (groupKind g t) l i)
    (hpar : ∀ κ l i, Λ κ l i ≠ 0 → freqOf K.T i % 2 = par κ) (hT : K.T % 2 = 0) (a v j : ℕ)
    {i : ℕ} (hi : i < K.q) (h : K.cosPartVal a v j i ≠ 0) :
    i % 2 = par (groupKind (partGroup v).1 (partGroup v).2) := by
  obtain ⟨hg, ht⟩ := partGroup_lt v
  rw [cosPartVal_eq] at h
  have hs : ∑ l : Fin K.L, K.stageOneVal a (groupArray (partGroup v).1)
      (groupBeta (partGroup v).1) (K.L * j + l) / 2 ^ K.r₁ *
        K.lamVal (partGroup v).1 l (K.q * (partGroup v).2 + i) ≠ 0 := by
    intro h0
    rw [h0, Int.zero_ediv] at h
    exact h rfl
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [hlam _ hg _ ht l l.isLt i hi] at hl
  have hp := hpar _ _ _ (right_ne_zero_of_mul hl)
  rw [← hp]
  have hq : K.q = 2 * K.T + 1 := rfl
  unfold freqOf
  split_ifs <;> omega

/-- Level 8's `cosPartVal_symm` is the case of the rows of the even class. -/
example : type_of% @cosPartVal_symm := by
  intro K qΛ hlam a v j i hi
  exact cosPartVal_symm_of_rows (Λ := laurentCoeffInt K.L K.T qΛ) hlam
    (fun κ l _ hi ↦ laurentCoeffInt_symm K.L K.T qΛ κ l hi) a v j hi

/-- Level 8's `cosPartVal_parity` is the case of the rows of the even class. -/
example : type_of% @cosPartVal_parity := by
  intro K qΛ hlam hT a v j i hi h
  exact cosPartVal_parity_of_rows (Λ := laurentCoeffInt K.L K.T qΛ) (par := kindParity) hlam
    (fun _ _ _ h ↦ laurentCoeffInt_parity h) hT a v j hi h

/-- The parity of the indices of the cosine part `v` of an odd field: `1` for the parts
`0, 3, 5, 7, 9` (and `2`), `0` for the parts `1, 4, 6, 8`. -/
def oddPartParity (v : ℕ) : ℕ := oddKindParity (groupKind (partGroup v).1 (partGroup v).2)

/-- The coefficient rows of the program are the rounded Laurent coefficients of the odd class
on the scale `2^qΛ`. -/
def OddLamRows (K : LaurentKernel) (qΛ : ℕ) : Prop :=
  ∀ g < 6, ∀ t < groupSize g, ∀ l < K.L, ∀ i < K.q,
    K.lamVal g l (K.q * t + i) = oddLaurentCoeffInt K.L K.T qΛ (groupKind g t) l i

/-- The cosine parts of a program with the coefficient rows of the odd class are symmetric about
the centre of the window. -/
theorem cosPartVal_symm_odd {qΛ : ℕ} (hlam : K.OddLamRows qΛ) (a v j : ℕ) {i : ℕ}
    (hi : i < K.q) : K.cosPartVal a v j (2 * K.T - i) = K.cosPartVal a v j i :=
  cosPartVal_symm_of_rows (Λ := oddLaurentCoeffInt K.L K.T qΛ) hlam
    (fun κ l _ hi ↦ oddLaurentCoeffInt_symm K.L K.T qΛ κ l hi) a v j hi

/-- With an even window, every nonzero slot of a cosine part of a program with the coefficient
rows of the odd class has the parity `oddPartParity` of its part. -/
theorem cosPartVal_parity_odd {qΛ : ℕ} (hlam : K.OddLamRows qΛ) (hT : K.T % 2 = 0)
    (a v j : ℕ) {i : ℕ} (hi : i < K.q) (h : K.cosPartVal a v j i ≠ 0) :
    i % 2 = oddPartParity v :=
  cosPartVal_parity_of_rows (Λ := oddLaurentCoeffInt K.L K.T qΛ) (par := oddKindParity) hlam
    (fun _ _ _ h ↦ oddLaurentCoeffInt_parity h) hT a v j hi h

/-- The parities of the parts of an odd field are the opposite of those of an even field. -/
theorem oddPartParity_add_partParity {v : ℕ} (hv : v < 10) :
    oddPartParity v + partParity v = 1 := by
  interval_cases v <;> decide

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
