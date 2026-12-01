/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowForms

/-!
# The three forms of the rows as double sums against one rational moment

## Motivation

A kernel program for (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) computes each of
the three forms `V`, `G`, `C` of the coefficient rows at a node `β` as one integer: a slot of the
product of two rows with a stored row of moments. Which function of the two slot indices is the
exact moment, for two rows on one window and for two rows on two windows?

## The idea

The moment form of two rows `φ`, `ψ` on one window `T` is, by its definition,
`ε ∑_{i,j} φ_i ψ_j ν (i + j - 2T)` with `ε = 1` for cosine series and `ε = -1` for sine series,
and `ν (u) = 1 / (1 - u²)` at the even integers `u`: only the sum `i + j` of the two slots
occurs. A row on the window `T` moved up by `d` slots pairs with a row on the window `T + d` by
the same sum over its own slots, with the centre `2T + d`, the sum of the two windows: moving a
row only renames its slots. So the mixed form of a velocity row (window `2L + 2K + 1`) and a
pressure row (window `2L`) is `ε ∑_{i,j} x_i y_j ν (i + j - (4L + 2K + 1))`.

## Main results

* `quarterSinLaurentMoment_neg`, `quarterSinLaurentMoment_of_even` (scope: all integers, all
  even integers): the moment is even, and it is `1 / (1 - u²)` at an even `u`.
* `sum_laurentShift_mul` (scope: all rows, all windows, all shifts): a sum over the window
  `T + d` against a row moved up by `d` slots is the sum over the slots of the row.
* `laurentGram_laurentShift`, `laurentGram_widenRow` (scope: all rows, all windows; both kinds):
  the moment form with a moved second row as a double sum over the slots of both rows.
* `velRowForm_eq_sum`, `pressRowForm_eq_sum`, `mixRowForm_eq_sum` (scope: all profiles, all even
  fields, all table rows, all `β`): the three forms of `OperatorRowForms.lean` as double sums
  `∑_{i,j} x_i y_j ν (i + j - c)` with the centres `c = 2 (2L + 2K + 1)`, `2 (2L)` and
  `4L + 2K + 1`, the cosine terms with the sign `+` and the sine terms with the sign `-`.

## Relations

Uses `PDE.Analysis.quarterSinLaurentMoment` (PDEAtlas, `QuarterSinGram.lean`),
`PDE.Analysis.laurentShift` (PDEAtlas, `TrigLaurentProduct.lean`), `FiniteRank.laurentGram`
(`Profile/FiniteRank/Odd/EnergyRows.lean`), `Determinant.widenRow`
(`Determinant/ResidualLaurent.lean`), and `velRowForm`, `pressRowForm`, `mixRowForm`,
`velRowForm_eq` (`Exact/InverseResidual/OperatorRowForms.lean`). `sum_laurentShift_mul` is the
case of the private lemma `sum_ite_shift` of PDEAtlas (`TrigLaurentProduct.lean`) that the
moved rows need; it is a candidate for PDEAtlas. Level 8's weights of the moment row
(`FiniteRank.Laurent.LaurentKernel.abs_kernelWeight_sub_le`,
`Profile/FiniteRank/Laurent/PairingSpec.lean`) are within one unit of `2^r₀` times the same
moment.

## What stays open

The rows are real numbers. The comparison of these sums with the integer of a program (integer
rows, rounded moments) is not here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients laurentGram)
open NavierStokes.Nonuniqueness.Determinant (widenRow)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The moment -/

/-- The moment of the sine rule is even in the frequency. -/
theorem quarterSinLaurentMoment_neg (u : ℤ) :
    quarterSinLaurentMoment (-u) = quarterSinLaurentMoment u := by
  unfold quarterSinLaurentMoment
  rw [Int.natAbs_neg]

/-- **At an even frequency `u` the moment of the sine rule is `1 / (1 - u²)`.** -/
theorem quarterSinLaurentMoment_of_even {u : ℤ} (hu : Even u) :
    quarterSinLaurentMoment u = 1 / (1 - (u : ℝ) ^ 2) := by
  obtain ⟨k, rfl⟩ := hu
  have hk : (k + k).natAbs / 2 = k.natAbs := by omega
  have hsq : ((k.natAbs : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  unfold quarterSinLaurentMoment
  rw [hk, hsq, Int.cast_add, show ((k : ℝ) + k) ^ 2 = 4 * (k : ℝ) ^ 2 by ring]

/-! ### Sums against a moved row -/

/-- **A sum over the window `T + d` against a row moved up by `d` slots** is the sum over the
slots of the row: `∑_{j ≤ 2(T+d)} (laurentShift T d ψ)_j G_j = ∑_{j ≤ 2T} ψ_j G_{d+j}`. -/
theorem sum_laurentShift_mul (T d : ℕ) (ψ G : ℕ → ℝ) :
    ∑ j ∈ range (2 * (T + d) + 1), laurentShift T d ψ j * G j =
      ∑ j ∈ range (2 * T + 1), ψ j * G (d + j) := by
  have hfilt : (range (2 * (T + d) + 1)).filter (fun k ↦ d ≤ k ∧ k - d < 2 * T + 1) =
      (range (2 * T + 1)).image (d + ·) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨k - d, h2, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega, by omega⟩
  simp only [laurentShift, ite_mul, zero_mul]
  rw [← sum_filter, hfilt, sum_image (fun a _ b _ h ↦ by simpa using h)]
  exact sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel_left]

/-- **The moment form with a moved second row, over the slots of both rows.** For a row `φ` on
the window `T + d` and a row `ψ` on the window `T`:
`laurentGram isCos (T + d) φ (laurentShift T d ψ) = ε ∑_{i ≤ 2(T+d)} ∑_{j ≤ 2T} φ_i ψ_j
ν (i + j - (2T + d))`, `ε = 1` for cosine and `-1` for sine series. The centre `2T + d` is the
sum of the two windows. -/
theorem laurentGram_laurentShift (isCos : Bool) (T d : ℕ) (φ ψ : ℕ → ℝ) :
    laurentGram isCos (T + d) φ (laurentShift T d ψ) =
      cond isCos 1 (-1) * ∑ i ∈ range (2 * (T + d) + 1), ∑ j ∈ range (2 * T + 1),
        φ i * ψ j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - (2 * T + d)) := by
  unfold laurentGram
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have e1 : ∀ j ∈ range (2 * (T + d) + 1), φ i * laurentShift T d ψ j *
        quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * ((T + d : ℕ) : ℤ)) =
      laurentShift T d ψ j *
        (φ i * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * ((T + d : ℕ) : ℤ))) :=
    fun j _ ↦ by ring
  have h : ∑ j ∈ range (2 * (T + d) + 1), laurentShift T d ψ j *
        (φ i * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * ((T + d : ℕ) : ℤ))) =
      ∑ j ∈ range (2 * T + 1), ψ j *
        (φ i * quarterSinLaurentMoment (((i + (d + j) : ℕ) : ℤ) - 2 * ((T + d : ℕ) : ℤ))) :=
    sum_laurentShift_mul T d ψ
      (fun j ↦ φ i * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * ((T + d : ℕ) : ℤ)))
  rw [sum_congr rfl e1, h]
  refine sum_congr rfl fun j _ ↦ ?_
  have e2 : ((i + (d + j) : ℕ) : ℤ) - 2 * ((T + d : ℕ) : ℤ) =
      ((i + j : ℕ) : ℤ) - (2 * T + d) := by
    push_cast
    ring
  rw [e2]
  ring

/-- **The moment form of a row on the window `2L + 2K + 1` and a row on the window `2L`.** With
level 8's `widenRow L K ψ`, the row `ψ` moved up by `2K + 1` slots:
`laurentGram isCos (2L + 2K + 1) φ (widenRow L K ψ) = ε ∑_{i ≤ 2(2L+2K+1)} ∑_{j ≤ 4L} φ_i ψ_j
ν (i + j - (4L + 2K + 1))`. -/
theorem laurentGram_widenRow (isCos : Bool) (L K : ℕ) (φ ψ : ℕ → ℝ) :
    laurentGram isCos (2 * L + 2 * K + 1) φ (widenRow L K ψ) =
      cond isCos 1 (-1) * ∑ i ∈ range (2 * (2 * L + 2 * K + 1) + 1),
        ∑ j ∈ range (2 * (2 * L) + 1),
          φ i * ψ j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - (4 * L + 2 * K + 1)) := by
  have h := laurentGram_laurentShift isCos (2 * L) (2 * K + 1) φ ψ
  rw [← add_assoc] at h
  rw [widenRow, h]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  congr 2
  push_cast
  ring

/-! ### The three forms of the rows -/

section Forms

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)

/-- **The form `V` as double sums.** With `x_k = evVelRow B A pr k β` on the window
`W = 2L + 2K + 1`: `V = ∑_{i,j} x_{0,i} x_{0,j} ν (i + j - 2W) - ∑_{i,j} x_{1,i} x_{1,j}
ν (i + j - 2W) - ∑_{i,j} x_{2,i} x_{2,j} ν (i + j - 2W)`, the sums over the slots `0, …, 2W`. -/
theorem velRowForm_eq_sum (pr : Fin 3 → ℝ → ℕ → ℝ) (β : ℝ) :
    velRowForm B A pr β =
      ∑ i ∈ range (2 * (2 * L + 2 * K + 1) + 1), ∑ j ∈ range (2 * (2 * L + 2 * K + 1) + 1),
          evVelRow B A pr 0 β i * evVelRow B A pr 0 β j *
            quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * (2 * L + 2 * K + 1 : ℕ)) -
        ∑ i ∈ range (2 * (2 * L + 2 * K + 1) + 1), ∑ j ∈ range (2 * (2 * L + 2 * K + 1) + 1),
          evVelRow B A pr 1 β i * evVelRow B A pr 1 β j *
            quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * (2 * L + 2 * K + 1 : ℕ)) -
        ∑ i ∈ range (2 * (2 * L + 2 * K + 1) + 1), ∑ j ∈ range (2 * (2 * L + 2 * K + 1) + 1),
          evVelRow B A pr 2 β i * evVelRow B A pr 2 β j *
            quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * (2 * L + 2 * K + 1 : ℕ)) := by
  rw [velRowForm_eq]
  simp only [laurentGram, Bool.cond_true, Bool.cond_false, one_mul, neg_one_mul,
    ← sub_eq_add_neg]

/-- **The form `G` as double sums.** With `y_0 = evPressRow0 B β`, `y_1 = evPressRow1 B β` on
the window `2L`: `G = ∑_{i,j} y_{0,i} y_{0,j} ν (i + j - 4L) - ∑_{i,j} y_{1,i} y_{1,j}
ν (i + j - 4L)`, the sums over the slots `0, …, 4L`. -/
theorem pressRowForm_eq_sum (β : ℝ) :
    pressRowForm B β =
      ∑ i ∈ range (2 * (2 * L) + 1), ∑ j ∈ range (2 * (2 * L) + 1),
          evPressRow0 B β i * evPressRow0 B β j *
            quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * (2 * L : ℕ)) -
        ∑ i ∈ range (2 * (2 * L) + 1), ∑ j ∈ range (2 * (2 * L) + 1),
          evPressRow1 B β i * evPressRow1 B β j *
            quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * (2 * L : ℕ)) := by
  rw [pressRowForm]
  simp only [laurentGram, Bool.cond_true, Bool.cond_false, one_mul, neg_one_mul,
    ← sub_eq_add_neg]

/-- **The form `C` as double sums over the slots of both rows.** With `x_k = evVelRow B A pr k β`
(slots `0, …, 2(2L + 2K + 1)`) and `y_0 = evPressRow0 B β`, `y_1 = evPressRow1 B β` (slots
`0, …, 4L`): `C = ∑_{i,j} x_{0,i} y_{0,j} ν (i + j - (4L + 2K + 1)) - ∑_{i,j} x_{1,i} y_{1,j}
ν (i + j - (4L + 2K + 1))`. -/
theorem mixRowForm_eq_sum (pr : Fin 3 → ℝ → ℕ → ℝ) (β : ℝ) :
    mixRowForm B A pr β =
      ∑ i ∈ range (2 * (2 * L + 2 * K + 1) + 1), ∑ j ∈ range (2 * (2 * L) + 1),
          evVelRow B A pr 0 β i * evPressRow0 B β j *
            quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - (4 * L + 2 * K + 1)) -
        ∑ i ∈ range (2 * (2 * L + 2 * K + 1) + 1), ∑ j ∈ range (2 * (2 * L) + 1),
          evVelRow B A pr 1 β i * evPressRow1 B β j *
            quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - (4 * L + 2 * K + 1)) := by
  rw [mixRowForm, laurentGram_widenRow, laurentGram_widenRow]
  simp only [Bool.cond_true, Bool.cond_false, one_mul, neg_one_mul, ← sub_eq_add_neg]

end Forms

end NavierStokes.Nonuniqueness.Exact.InverseResidual
