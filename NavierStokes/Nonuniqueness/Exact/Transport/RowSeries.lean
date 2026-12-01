/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Product
public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsSound
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentProduct
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts

/-!
# The cosine series of the rows of the forcing program

## Motivation

The kernel program of the forcing rows (`Exact/Transport/RowPrograms.lean`) works on integer
rows, whose entries are known (`Exact/Transport/RowSpec.lean`). A row stands for a cosine series
in `θ`. Which function of `θ` is each row of a transport, in terms of the series of the rounded
products of the parts?

## The idea

A row `c` on the window `T` stands for `∑_{i ≤ 2T} c_i cos ((i - T) θ)`. Moving a row up by `k`
slots and reading it on the window `T + k` gives the same function. The row `c_q + c_{q-2}` on
the window `T + 1` is `2 cos θ` times the function, and `2 c_{q-2} - c_q - c_{q-4}` on the window
`T + 2` is `4 sin² θ` times it. The convolution of two rows of `2T + 1` slots, the second
symmetric, is the product of the two functions on the window `2T`, and rounding every entry of a
row from `2^s` to `1` moves the function by at most half a unit for every slot. So each of the
three rows of a transport is, on the window `2T + 2`, four times one fixed polynomial
(`transportPoly`) in two integer words, one more word, `sin² θ`, `cos θ` and the series of the
fourteen rounded products. This is exact: no rounding is lost in the statement, because the
products enter as they are stored.

## Main results

All for every window `T`, every shift `s ≥ 1`, all integer rows and every `θ` (scope: all).

* `laurentCos_sub`, `laurentCos_div`, `laurentCos_lin₃`, `laurentCos_lin₄`,
  `abs_laurentCos_sub_le_of_entries`: linear combinations of series and the distance of two
  series from the distance of their entries.
* `laurentCos_shiftRow`, `laurentCos_cosVal`, `laurentCos_shiftRow_cosVal`, `sinSqVal_eq`,
  `laurentCos_sinSqVal`: the series of a moved row, of `2 cos θ` times a row and of `4 sin² θ`
  times a row.
* `cast_zConv`, `laurentCos_zConv`, `prodCos`, `abs_prodCos_sub_le`: the series of a product of
  two rows and of its rounding.
* `transportPoly`, `laurentCos_transportVal`: the series of the three rows of a transport.

## Relations

`shiftRow`, `cosVal`, `sinSqVal`, `prodVal`, `transportVal`, `prodVal_eq_zero`, `cosVal_eq_zero`
(`Exact/Transport/RowSpec.lean`); `laurentCos`, `laurentCos_smul`, `laurentShift`,
`laurentCos_widen`, `abs_laurentCos_sub_le'` (PDEAtlas); `laurentConv`,
`laurentCos_mul_laurentCos`, `two_cos_mul_laurentCos`, `laurentCos_congr`
(`Profile/FiniteRank/Laurent/Product.lean`); `Ball.abs_zShift_sub_le`
(`Ball/QGram/QRowsSound.lean`); SymLean's `zConv`. `Exact/Transport/RowValues.lean` compares the
polynomial with the forcing table. `laurentCos_sub`, `laurentCos_div`, `laurentCos_lin₃`,
`laurentCos_lin₄` and `abs_laurentCos_sub_le_of_entries` are general facts about cosine series
and are candidates for PDEAtlas.

## What stays open

Nothing here. The comparison with the true transport is in `Exact/Transport/RowValues.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (shiftRow)

/-! ### Linear combinations of cosine series -/

/-- The cosine series of a difference of two rows is the difference of the series. -/
theorem laurentCos_sub (T : ℕ) (φ ψ : ℕ → ℝ) (θ : ℝ) :
    laurentCos T (fun i ↦ φ i - ψ i) θ = laurentCos T φ θ - laurentCos T ψ θ := by
  unfold laurentCos
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ sub_mul _ _ _

/-- Dividing every entry of a row by `x` divides its cosine series by `x`. -/
theorem laurentCos_div (T : ℕ) (φ : ℕ → ℝ) (x θ : ℝ) :
    laurentCos T (fun i ↦ φ i / x) θ = laurentCos T φ θ / x := by
  unfold laurentCos
  rw [sum_div]
  exact sum_congr rfl fun i _ ↦ div_mul_eq_mul_div _ _ _

/-- The cosine series of a combination of three rows with real coefficients. -/
theorem laurentCos_lin₃ (T : ℕ) (x₁ x₂ x₃ : ℝ) (f₁ f₂ f₃ : ℕ → ℝ) (θ : ℝ) :
    laurentCos T (fun q ↦ x₁ * f₁ q + x₂ * f₂ q + x₃ * f₃ q) θ =
      x₁ * laurentCos T f₁ θ + x₂ * laurentCos T f₂ θ + x₃ * laurentCos T f₃ θ := by
  unfold laurentCos
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  change (x₁ * f₁ q + x₂ * f₂ q + x₃ * f₃ q) * _ = _
  ring

/-- The cosine series of a combination of four rows with real coefficients. -/
theorem laurentCos_lin₄ (T : ℕ) (x₁ x₂ x₃ x₄ : ℝ) (f₁ f₂ f₃ f₄ : ℕ → ℝ) (θ : ℝ) :
    laurentCos T (fun q ↦ x₁ * f₁ q + x₂ * f₂ q + x₃ * f₃ q + x₄ * f₄ q) θ =
      x₁ * laurentCos T f₁ θ + x₂ * laurentCos T f₂ θ + x₃ * laurentCos T f₃ θ +
        x₄ * laurentCos T f₄ θ := by
  unfold laurentCos
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  change (x₁ * f₁ q + x₂ * f₂ q + x₃ * f₃ q + x₄ * f₄ q) * _ = _
  ring

/-- **Two rows whose entries differ by at most `ε` on the window `T` have cosine series within
`(2T + 1) ε`**, at every `θ`. -/
theorem abs_laurentCos_sub_le_of_entries (T : ℕ) {φ ψ : ℕ → ℝ} {ε : ℝ}
    (h : ∀ i < 2 * T + 1, |φ i - ψ i| ≤ ε) (θ : ℝ) :
    |laurentCos T φ θ - laurentCos T ψ θ| ≤ ((2 * T + 1 : ℕ) : ℝ) * ε := by
  refine (abs_laurentCos_sub_le' T φ ψ θ).trans ?_
  calc ∑ i ∈ range (2 * T + 1), |φ i - ψ i| ≤ ∑ _i ∈ range (2 * T + 1), ε :=
        sum_le_sum fun i hi ↦ h i (mem_range.mp hi)
    _ = ((2 * T + 1 : ℕ) : ℝ) * ε := by rw [sum_const, card_range, nsmul_eq_mul]

/-! ### Moved rows, `2 cos θ` and `4 sin² θ` -/

/-- **A row moved up by `k` slots is the same cosine series on the window `T + k`**, for a row
without entries from the slot `2T + 1` on. -/
theorem laurentCos_shiftRow (k T : ℕ) {c : ℕ → ℤ} (hc : ∀ q, 2 * T + 1 ≤ q → c q = 0) (θ : ℝ) :
    laurentCos (T + k) (fun q ↦ (shiftRow k c q : ℝ)) θ = laurentCos T (fun q ↦ (c q : ℝ)) θ := by
  rw [laurentCos_widen T k (fun q ↦ (c q : ℝ)) θ]
  refine laurentCos_congr (fun i _ ↦ ?_) θ
  change ((if k ≤ i then c (i - k) else 0 : ℤ) : ℝ) =
    if k ≤ i ∧ i - k < 2 * T + 1 then (c (i - k) : ℝ) else 0
  by_cases h : k ≤ i
  · by_cases h' : i - k < 2 * T + 1
    · rw [ite_eq_left h, ite_eq_left (show k ≤ i ∧ i - k < 2 * T + 1 from ⟨h, h'⟩)]
    · rw [ite_eq_left h, ite_eq_right (show ¬ (k ≤ i ∧ i - k < 2 * T + 1) from fun hh ↦ h' hh.2),
        hc (i - k) (by omega), Int.cast_zero]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (k ≤ i ∧ i - k < 2 * T + 1) from fun hh ↦ h hh.1),
      Int.cast_zero]

/-- **The row `c_q + c_{q-2}` on the window `T + 1` is `2 cos θ` times the cosine series of
`c`**, for a row without entries from the slot `2T + 1` on. -/
theorem laurentCos_cosVal (T : ℕ) {c : ℕ → ℤ} (hc : ∀ q, 2 * T + 1 ≤ q → c q = 0) (θ : ℝ) :
    laurentCos (T + 1) (fun q ↦ (cosVal c q : ℝ)) θ =
      2 * Real.cos θ * laurentCos T (fun q ↦ (c q : ℝ)) θ := by
  rw [two_cos_mul_laurentCos]
  refine laurentCos_congr (fun i hi ↦ ?_) θ
  change ((c i + (if 2 ≤ i then c (i - 2) else 0) : ℤ) : ℝ) =
    (if i < 2 * T + 1 then (c i : ℝ) else 0) +
      (if 2 ≤ i ∧ i - 2 < 2 * T + 1 then (c (i - 2) : ℝ) else 0)
  have h1 : (if i < 2 * T + 1 then (c i : ℝ) else 0) = (c i : ℝ) := by
    by_cases h : i < 2 * T + 1
    · exact ite_eq_left h
    · rw [ite_eq_right h, hc i (by omega), Int.cast_zero]
  have h2 : (if 2 ≤ i ∧ i - 2 < 2 * T + 1 then (c (i - 2) : ℝ) else 0) =
      ((if 2 ≤ i then c (i - 2) else 0 : ℤ) : ℝ) := by
    by_cases h : 2 ≤ i
    · rw [ite_eq_left (show 2 ≤ i ∧ i - 2 < 2 * T + 1 by omega), ite_eq_left h]
    · rw [ite_eq_right (show ¬ (2 ≤ i ∧ i - 2 < 2 * T + 1) by omega), ite_eq_right h,
        Int.cast_zero]
  rw [h1, h2, Int.cast_add]

/-- **`2 cos θ` times a row, moved up by one slot**, on the window `T + 2`: the form in which
the program multiplies by `cos θ`. -/
theorem laurentCos_shiftRow_cosVal (T : ℕ) {c : ℕ → ℤ} (hc : ∀ q, 2 * T + 1 ≤ q → c q = 0)
    (θ : ℝ) :
    laurentCos (T + 2) (fun q ↦ (shiftRow 1 (cosVal c) q : ℝ)) θ =
      2 * Real.cos θ * laurentCos T (fun q ↦ (c q : ℝ)) θ :=
  (laurentCos_shiftRow 1 (T + 1) (c := cosVal c)
    (fun _ hq ↦ cosVal_eq_zero hc (by omega)) θ).trans (laurentCos_cosVal T hc θ)

/-- The entries of `4 sin² θ` times a row are four times the row moved up by two slots, less
the entries of `(2 cos θ)²` times the row. -/
theorem sinSqVal_eq (c : ℕ → ℤ) (q : ℕ) :
    sinSqVal c q = 4 * shiftRow 2 c q - cosVal (cosVal c) q := by
  have h4 : shiftRow 2 (cosVal c) q = shiftRow 2 c q + shiftRow 4 c q := by
    change (if 2 ≤ q then c (q - 2) + (if 2 ≤ q - 2 then c (q - 2 - 2) else 0) else 0) =
      (if 2 ≤ q then c (q - 2) else 0) + (if 4 ≤ q then c (q - 4) else 0)
    by_cases h2 : 2 ≤ q
    · by_cases h4 : 4 ≤ q
      · rw [ite_eq_left h2, ite_eq_left (show 2 ≤ q - 2 by omega), ite_eq_left h2,
          ite_eq_left h4, show q - 2 - 2 = q - 4 by omega]
      · rw [ite_eq_left h2, ite_eq_right (show ¬ 2 ≤ q - 2 by omega), ite_eq_left h2,
          ite_eq_right h4]
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (show ¬ 4 ≤ q by omega), add_zero]
  change 2 * shiftRow 2 c q - c q - shiftRow 4 c q =
    4 * shiftRow 2 c q - (c q + shiftRow 2 c q + shiftRow 2 (cosVal c) q)
  rw [h4]
  ring

/-- **The row `2 c_{q-2} - c_q - c_{q-4}` on the window `T + 2` is `4 sin² θ` times the cosine
series of `c`**, for a row without entries from the slot `2T + 1` on. -/
theorem laurentCos_sinSqVal (T : ℕ) {c : ℕ → ℤ} (hc : ∀ q, 2 * T + 1 ≤ q → c q = 0) (θ : ℝ) :
    laurentCos (T + 2) (fun q ↦ (sinSqVal c q : ℝ)) θ =
      4 * Real.sin θ ^ 2 * laurentCos T (fun q ↦ (c q : ℝ)) θ := by
  have h1 := laurentCos_shiftRow 2 T hc θ
  have h2 : laurentCos (T + 2) (fun q ↦ (cosVal (cosVal c) q : ℝ)) θ =
      2 * Real.cos θ * laurentCos (T + 1) (fun q ↦ (cosVal c q : ℝ)) θ :=
    laurentCos_cosVal (T + 1) (c := cosVal c) (fun _ hq ↦ cosVal_eq_zero hc (by omega)) θ
  have h3 := laurentCos_cosVal T hc θ
  have e : (fun q ↦ (sinSqVal c q : ℝ)) =
      fun q ↦ 4 * (shiftRow 2 c q : ℝ) - (cosVal (cosVal c) q : ℝ) := by
    funext q
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (sinSqVal_eq c q)
  rw [e, laurentCos_sub, laurentCos_smul, h1, h2, h3]
  linear_combination (-4 * laurentCos T (fun q ↦ (c q : ℝ)) θ) * Real.sin_sq_add_cos_sq θ

/-! ### Products of two rows -/

/-- The convolution of two integer rows of `2T + 1` slots, as a real number, is the convolution
of the two rows of real numbers on the window `T`. -/
theorem cast_zConv (T : ℕ) (c d : ℕ → ℤ) (q : ℕ) :
    ((zConv (2 * T + 1) (2 * T + 1) c d q : ℤ) : ℝ) =
      laurentConv T (fun i ↦ (c i : ℝ)) (fun i ↦ (d i : ℝ)) q := by
  have hin : ∀ i, ∑ j ∈ range (2 * T + 1), (if i + j = q then c i * d j else 0) =
      if i ≤ q ∧ q - i < 2 * T + 1 then c i * d (q - i) else 0 := by
    intro i
    by_cases h : i ≤ q ∧ q - i < 2 * T + 1
    · rw [ite_eq_left h, sum_eq_single_of_mem (f := fun j ↦ if i + j = q then c i * d j else 0)
        (q - i) (mem_range.mpr h.2) fun j _ hj ↦ ite_eq_right (by omega)]
      exact ite_eq_left (by omega)
    · rw [ite_eq_right h]
      exact sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega)
  unfold zConv laurentConv
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hin i]
  split_ifs
  · exact Int.cast_mul _ _
  · exact Int.cast_zero

/-- **The cosine series of the convolution of two integer rows is the product of their cosine
series**, on the window `2T`, when the second row is symmetric. -/
theorem laurentCos_zConv (T : ℕ) (c : ℕ → ℤ) {d : ℕ → ℤ}
    (hd : ∀ i < 2 * T + 1, d (2 * T - i) = d i) (θ : ℝ) :
    laurentCos (2 * T) (fun q ↦ (zConv (2 * T + 1) (2 * T + 1) c d q : ℝ)) θ =
      laurentCos T (fun i ↦ (c i : ℝ)) θ * laurentCos T (fun i ↦ (d i : ℝ)) θ := by
  have hsym : IsLaurentSymm T (fun i ↦ (d i : ℝ)) := fun i hi ↦ by
    change (d (2 * T - i) : ℝ) = (d i : ℝ)
    rw [hd i hi]
  rw [laurentCos_mul_laurentCos (fun i ↦ (c i : ℝ)) hsym θ]
  exact laurentCos_congr (fun q _ ↦ cast_zConv T c d q) θ

/-- The cosine series, on the window `2T`, of the rounded product of two rows of `2T + 1`
slots. -/
def prodCos (T s : ℕ) (c d : ℕ → ℤ) (θ : ℝ) : ℝ :=
  laurentCos (2 * T) (fun q ↦ (prodVal (2 * T + 1) s c d q : ℝ)) θ

/-- **The series of a rounded product against the product of the series**: rounding every one
of the `4T + 1` entries from `2^s` to `1` moves the series by at most half a unit for every
entry. For every `s ≥ 1` and a symmetric second row. -/
theorem abs_prodCos_sub_le {s : ℕ} (hs : 1 ≤ s) (T : ℕ) (c : ℕ → ℤ) {d : ℕ → ℤ}
    (hd : ∀ i < 2 * T + 1, d (2 * T - i) = d i) (θ : ℝ) :
    |prodCos T s c d θ -
        laurentCos T (fun i ↦ (c i : ℝ)) θ * laurentCos T (fun i ↦ (d i : ℝ)) θ / 2 ^ s| ≤
      ((2 * (2 * T) + 1 : ℕ) : ℝ) * (1 / 2) := by
  rw [← laurentCos_zConv T c hd θ, ← laurentCos_div]
  exact abs_laurentCos_sub_le_of_entries (2 * T)
    (φ := fun q ↦ (prodVal (2 * T + 1) s c d q : ℝ))
    (ψ := fun q ↦ (zConv (2 * T + 1) (2 * T + 1) c d q : ℝ) / 2 ^ s) (ε := 1 / 2)
    (fun q _ ↦ Ball.abs_zShift_sub_le s hs (zConv (2 * T + 1) (2 * T + 1) c d q)) θ

/-! ### The rows of a transport -/

/-- The three polynomials of a transport in the words `ρa` (for `sin β cos² β`), `ρb` (for
`sin² β cos β`), `c` (for `cos β`), the numbers `σ` (for `sin² θ`), `t` (for `cos θ`) and the
fourteen products `S v w` of the part `v` of the transporting and the part `w` of the transported
field. With exact words and products of exact parts it is `transportPart`
(`transportPart_eq_transportPoly`, in `Exact/Transport/RowValues.lean`). -/
def transportPoly (ρa ρb c σ t : ℝ) (S : ℕ → ℕ → ℝ) (k : Fin 3) : ℝ :=
  ![ρa * S 0 3 - ρb * S 0 0 + c * σ * (S 1 6 - S 1 1 - S 9 9),
    ρa * S 0 4 - ρb * S 0 1 + c * (S 1 7 + S 1 0) - c * t * S 9 9,
    ρa * S 0 5 - ρb * S 0 9 + c * (S 1 8 + S 9 0) + c * t * S 9 1] k

section Transport

variable {s : ℕ} (hs : 1 ≤ s) (T : ℕ) (ρa ρb cb : ℤ) (a b : ℕ → ℕ → ℤ) (θ : ℝ)

include hs

/-- A rounded product of two rows of `2T + 1` slots has no entry from the slot `4T + 1` on. -/
theorem prodVal_eq_zero_of_le (v w q : ℕ) (hq : 2 * (2 * T) + 1 ≤ q) :
    prodVal (2 * T + 1) s (a v) (b w) q = 0 :=
  prodVal_eq_zero hs _ _ (by omega)

/-- The cosine series of the first row of a transport. -/
theorem laurentCos_transportVal_zero :
    laurentCos (2 * T + 2) (fun q ↦ (transportVal (2 * T + 1) s ρa ρb cb a b 0 q : ℝ)) θ =
      4 * ((ρa : ℝ) * prodCos T s (a 0) (b 3) θ - ρb * prodCos T s (a 0) (b 0) θ +
        cb * Real.sin θ ^ 2 * (prodCos T s (a 1) (b 6) θ - prodCos T s (a 1) (b 1) θ -
          prodCos T s (a 9) (b 9) θ)) := by
  have hS := prodVal_eq_zero_of_le hs T a b
  have hD : ∀ q, 2 * (2 * T) + 1 ≤ q → prodVal (2 * T + 1) s (a 1) (b 6) q -
      prodVal (2 * T + 1) s (a 1) (b 1) q - prodVal (2 * T + 1) s (a 9) (b 9) q = 0 :=
    fun q hq ↦ by rw [hS 1 6 q hq, hS 1 1 q hq, hS 9 9 q hq, sub_zero, sub_zero]
  have e : (fun q ↦ (transportVal (2 * T + 1) s ρa ρb cb a b 0 q : ℝ)) = fun q ↦
      4 * (ρa : ℝ) * (shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 3)) q : ℝ) +
        -(4 * (ρb : ℝ)) * (shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 0)) q : ℝ) +
        (cb : ℝ) * (sinSqVal (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 6) i -
          prodVal (2 * T + 1) s (a 1) (b 1) i - prodVal (2 * T + 1) s (a 9) (b 9) i) q : ℝ) := by
    funext q
    change ((4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 3)) q -
      4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 0)) q +
      cb * sinSqVal (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 6) i -
        prodVal (2 * T + 1) s (a 1) (b 1) i - prodVal (2 * T + 1) s (a 9) (b 9) i) q : ℤ) : ℝ) = _
    push_cast
    ring
  have eD : (fun q ↦ ((prodVal (2 * T + 1) s (a 1) (b 6) q -
      prodVal (2 * T + 1) s (a 1) (b 1) q - prodVal (2 * T + 1) s (a 9) (b 9) q : ℤ) : ℝ)) =
      fun q ↦ 1 * (prodVal (2 * T + 1) s (a 1) (b 6) q : ℝ) +
        -1 * (prodVal (2 * T + 1) s (a 1) (b 1) q : ℝ) +
        -1 * (prodVal (2 * T + 1) s (a 9) (b 9) q : ℝ) := by
    funext q
    push_cast
    ring
  rw [e, laurentCos_lin₃, laurentCos_shiftRow 2 (2 * T) (hS 0 3) θ,
    laurentCos_shiftRow 2 (2 * T) (hS 0 0) θ, laurentCos_sinSqVal (2 * T) hD θ, eD,
    laurentCos_lin₃]
  unfold prodCos
  ring

/-- The cosine series of the second row of a transport. -/
theorem laurentCos_transportVal_one :
    laurentCos (2 * T + 2) (fun q ↦ (transportVal (2 * T + 1) s ρa ρb cb a b 1 q : ℝ)) θ =
      4 * ((ρa : ℝ) * prodCos T s (a 0) (b 4) θ - ρb * prodCos T s (a 0) (b 1) θ +
        cb * (prodCos T s (a 1) (b 7) θ + prodCos T s (a 1) (b 0) θ) -
        cb * Real.cos θ * prodCos T s (a 9) (b 9) θ) := by
  have hS := prodVal_eq_zero_of_le hs T a b
  have hD : ∀ q, 2 * (2 * T) + 1 ≤ q → prodVal (2 * T + 1) s (a 1) (b 7) q +
      prodVal (2 * T + 1) s (a 1) (b 0) q = 0 :=
    fun q hq ↦ by rw [hS 1 7 q hq, hS 1 0 q hq, add_zero]
  have e : (fun q ↦ (transportVal (2 * T + 1) s ρa ρb cb a b 1 q : ℝ)) = fun q ↦
      4 * (ρa : ℝ) * (shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 4)) q : ℝ) +
        -(4 * (ρb : ℝ)) * (shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 1)) q : ℝ) +
        4 * (cb : ℝ) * (shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 7) i +
          prodVal (2 * T + 1) s (a 1) (b 0) i) q : ℝ) +
        -(2 * (cb : ℝ)) * (shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 9))) q : ℝ) := by
    funext q
    change ((4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 4)) q -
      4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 1)) q +
      4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 7) i +
        prodVal (2 * T + 1) s (a 1) (b 0) i) q -
      2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 9))) q : ℤ) : ℝ) = _
    push_cast
    ring
  have eD : (fun q ↦ ((prodVal (2 * T + 1) s (a 1) (b 7) q +
      prodVal (2 * T + 1) s (a 1) (b 0) q : ℤ) : ℝ)) =
      fun q ↦ 1 * (prodVal (2 * T + 1) s (a 1) (b 7) q : ℝ) +
        1 * (prodVal (2 * T + 1) s (a 1) (b 0) q : ℝ) + 0 * (0 : ℝ) := by
    funext q
    push_cast
    ring
  rw [e, laurentCos_lin₄, laurentCos_shiftRow 2 (2 * T) (hS 0 4) θ,
    laurentCos_shiftRow 2 (2 * T) (hS 0 1) θ, laurentCos_shiftRow 2 (2 * T) hD θ,
    laurentCos_shiftRow_cosVal (2 * T) (hS 9 9) θ, eD, laurentCos_lin₃]
  unfold prodCos
  ring

/-- The cosine series of the third row of a transport. -/
theorem laurentCos_transportVal_two :
    laurentCos (2 * T + 2) (fun q ↦ (transportVal (2 * T + 1) s ρa ρb cb a b 2 q : ℝ)) θ =
      4 * ((ρa : ℝ) * prodCos T s (a 0) (b 5) θ - ρb * prodCos T s (a 0) (b 9) θ +
        cb * (prodCos T s (a 1) (b 8) θ + prodCos T s (a 9) (b 0) θ) +
        cb * Real.cos θ * prodCos T s (a 9) (b 1) θ) := by
  have hS := prodVal_eq_zero_of_le hs T a b
  have hD : ∀ q, 2 * (2 * T) + 1 ≤ q → prodVal (2 * T + 1) s (a 1) (b 8) q +
      prodVal (2 * T + 1) s (a 9) (b 0) q = 0 :=
    fun q hq ↦ by rw [hS 1 8 q hq, hS 9 0 q hq, add_zero]
  have e : (fun q ↦ (transportVal (2 * T + 1) s ρa ρb cb a b 2 q : ℝ)) = fun q ↦
      4 * (ρa : ℝ) * (shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 5)) q : ℝ) +
        -(4 * (ρb : ℝ)) * (shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 9)) q : ℝ) +
        4 * (cb : ℝ) * (shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 8) i +
          prodVal (2 * T + 1) s (a 9) (b 0) i) q : ℝ) +
        2 * (cb : ℝ) * (shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 1))) q : ℝ) := by
    funext q
    change ((4 * ρa * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 5)) q -
      4 * ρb * shiftRow 2 (prodVal (2 * T + 1) s (a 0) (b 9)) q +
      4 * cb * shiftRow 2 (fun i ↦ prodVal (2 * T + 1) s (a 1) (b 8) i +
        prodVal (2 * T + 1) s (a 9) (b 0) i) q +
      2 * cb * shiftRow 1 (cosVal (prodVal (2 * T + 1) s (a 9) (b 1))) q : ℤ) : ℝ) = _
    push_cast
    ring
  have eD : (fun q ↦ ((prodVal (2 * T + 1) s (a 1) (b 8) q +
      prodVal (2 * T + 1) s (a 9) (b 0) q : ℤ) : ℝ)) =
      fun q ↦ 1 * (prodVal (2 * T + 1) s (a 1) (b 8) q : ℝ) +
        1 * (prodVal (2 * T + 1) s (a 9) (b 0) q : ℝ) + 0 * (0 : ℝ) := by
    funext q
    push_cast
    ring
  rw [e, laurentCos_lin₄, laurentCos_shiftRow 2 (2 * T) (hS 0 5) θ,
    laurentCos_shiftRow 2 (2 * T) (hS 0 9) θ, laurentCos_shiftRow 2 (2 * T) hD θ,
    laurentCos_shiftRow_cosVal (2 * T) (hS 9 1) θ, eD, laurentCos_lin₃]
  unfold prodCos
  ring

/-- **The cosine series of the three rows of a transport**: on the window `2T + 2`, the row `k`
of `transportVal` is four times the polynomial `transportPoly` in the integer words, `sin² θ`,
`cos θ` and the series of the fourteen rounded products of the parts. Exact, for all integer
parts of `2T + 1` slots, every shift `s ≥ 1` and every `θ`. -/
theorem laurentCos_transportVal (k : Fin 3) :
    laurentCos (2 * T + 2) (fun q ↦ (transportVal (2 * T + 1) s ρa ρb cb a b k q : ℝ)) θ =
      4 * transportPoly ρa ρb cb (Real.sin θ ^ 2) (Real.cos θ)
        (fun v w ↦ prodCos T s (a v) (b w) θ) k := by
  fin_cases k
  · exact laurentCos_transportVal_zero hs T ρa ρb cb a b θ
  · exact laurentCos_transportVal_one hs T ρa ρb cb a b θ
  · exact laurentCos_transportVal_two hs T ρa ρb cb a b θ

end Transport

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
