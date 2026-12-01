/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeIndependence

/-!
# A row of exponential coefficients is determined by its series

## Motivation

A cosine series `laurentCos T φ` and a sine series `laurentSin T φ` are given by a row `φ` of
`2T + 1` coefficients, one for each frequency in `[-T, T]`. Two rows can have the same cosine
series: only the sums `φ (T + f) + φ (T - f)` enter it. Which rows are determined by their
series, so that an identity of two functions of `θ` gives an identity of coefficients?

## The idea

The two series of a row are the real and the imaginary part of
`∑_i φ_i e^{i (i - T) θ}`. Multiplied by `e^{i (T + 1) θ}` this is a sum of the modes
`e^{i (i + 1) θ}` with the positive frequencies `1, …, 2T + 1`, and its imaginary part is
`∑_i φ_i sin ((i + 1) θ) = cos ((T + 1) θ) · laurentSin T φ θ + sin ((T + 1) θ) · laurentCos T φ θ`.
Sines of distinct positive frequencies are independent on every interval
(`eq_of_sum_mul_sin_add_eq`). So two rows with the same cosine series and the same sine series
on an interval agree on the window. A symmetric row has no sine series and an antisymmetric
row no cosine series, so a symmetric row is determined by its cosine series and an
antisymmetric row by its sine series.

## Main results

All for every window `T`, all rows and every nonempty open interval (scope: all).

* `sum_mul_sin_succ_eq`: the sum `∑_i φ_i sin ((i + 1) θ)` from the two series of the row.
* `eq_of_laurentCos_eq_of_laurentSin_eq`: two rows whose cosine series agree and whose sine
  series agree on an interval have the same entries below `2T + 1`.
* `IsLaurentSymm.eq_of_laurentCos_eqOn`, `IsLaurentAnti.eq_of_laurentSin_eqOn`: two symmetric
  rows with the same cosine series on an interval, and two antisymmetric rows with the same
  sine series, have the same entries below `2T + 1`.
* `IsLaurentSymm.eq_of_laurentCos_eq`, `IsLaurentAnti.eq_of_laurentSin_eq`,
  `IsLaurentSymm.eq_zero_of_laurentCos_eq_zero`, `IsLaurentAnti.eq_zero_of_laurentSin_eq_zero`:
  the same for series that agree, or vanish, at every `θ`.
* `laurentCos_neg`, `laurentSin_neg`: a cosine series is even in `θ` and a sine series odd.

## Relations

`laurentCos`, `laurentSin`, `IsLaurentSymm`, `IsLaurentAnti` (PDEAtlas, `TrigLaurent.lean`);
`laurentSin_eq_zero_of_symm`, `laurentCos_eq_zero_of_anti` (PDEAtlas, `TrigLaurentParts.lean`);
`eq_of_sum_mul_sin_add_eq` (staged, `ModeIndependence.lean`). BlowupZoo uses the statements to
turn an identity of values of a row expression and of a table into an identity of rows
(`NavierStokes/Nonuniqueness/Exact/OddPrograms/ExactRows.lean`), through
`TrigPoly2RowParity.lean` of this folder.

## What stays open

The entries of a row at and past the slot `2T + 1` do not enter its series; nothing is said
about them. A row that is neither symmetric nor antisymmetric is determined only by both
series.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-! ### The series under `θ ↦ -θ` -/

/-- A cosine series is even in `θ` (all windows, all rows). -/
theorem laurentCos_neg (T : ℕ) (φ : ℕ → ℝ) (θ : ℝ) :
    laurentCos T φ (-θ) = laurentCos T φ θ := by
  unfold laurentCos
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_neg, Real.cos_neg]

/-- A sine series is odd in `θ` (all windows, all rows). -/
theorem laurentSin_neg (T : ℕ) (φ : ℕ → ℝ) (θ : ℝ) :
    laurentSin T φ (-θ) = -laurentSin T φ θ := by
  unfold laurentSin
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_neg, Real.sin_neg, mul_neg]

/-! ### Rows from both series -/

/-- **The modes of positive frequency of a row.** For every row `φ` on the window `T` and every
`θ`, `∑_{i ≤ 2T} φ_i sin ((i + 1) θ)` is
`cos ((T + 1) θ) · laurentSin T φ θ + sin ((T + 1) θ) · laurentCos T φ θ`: the frequency `i - T`
of the slot `i`, moved up by `T + 1`. -/
theorem sum_mul_sin_succ_eq (T : ℕ) (φ : ℕ → ℝ) (θ : ℝ) :
    ∑ i ∈ range (2 * T + 1), φ i * Real.sin (((i : ℝ) + 1) * θ) =
      Real.cos (((T : ℝ) + 1) * θ) * laurentSin T φ θ +
        Real.sin (((T : ℝ) + 1) * θ) * laurentCos T φ θ := by
  unfold laurentSin laurentCos
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show ((i : ℝ) + 1) * θ = ((i : ℝ) - T) * θ + ((T : ℝ) + 1) * θ by ring, Real.sin_add]
  ring

/-- **A row is determined by its two series.** If the cosine series of two rows `φ`, `ψ` on
the window `T` agree on a nonempty open interval, and their sine series agree there, then
`φ i = ψ i` for every slot `i < 2T + 1`. No symmetry of the rows is assumed. The sums
`∑_i φ_i sin ((i + 1) θ)` of the two rows agree on the interval (`sum_mul_sin_succ_eq`), and
sines of distinct positive frequencies are independent (`eq_of_sum_mul_sin_add_eq`). -/
theorem eq_of_laurentCos_eq_of_laurentSin_eq {T : ℕ} {φ ψ : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ∀ θ ∈ Set.Ioo a b, laurentCos T φ θ = laurentCos T ψ θ)
    (hs : ∀ θ ∈ Set.Ioo a b, laurentSin T φ θ = laurentSin T ψ θ) :
    ∀ i < 2 * T + 1, φ i = ψ i := by
  have hω : StrictMono fun k : ℕ ↦ (k : ℝ) + 1 := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    change (i : ℝ) + 1 < (j : ℝ) + 1
    linarith
  have hω0 : 0 < (fun k : ℕ ↦ (k : ℝ) + 1) 0 := by
    change 0 < ((0 : ℕ) : ℝ) + 1
    rw [Nat.cast_zero]
    linarith
  have hsum : ∀ θ ∈ Set.Ioo a b,
      ∑ k ∈ range (2 * T + 1), φ k * Real.sin (((k : ℝ) + 1) * θ + 0) =
        ∑ k ∈ range (2 * T + 1), ψ k * Real.sin (((k : ℝ) + 1) * θ + 0) := by
    intro θ hθ
    simp only [add_zero]
    rw [sum_mul_sin_succ_eq T φ θ, sum_mul_sin_succ_eq T ψ θ, hc θ hθ, hs θ hθ]
  exact eq_of_sum_mul_sin_add_eq hω hω0 0 (2 * T + 1) hab (c := φ) (d := ψ) hsum

/-! ### Symmetric rows from the cosine series, antisymmetric rows from the sine series -/

/-- **A symmetric row is determined by its cosine series on an interval.** Two symmetric rows
on the window `T` whose cosine series agree on a nonempty open interval have the same entries
below `2T + 1`: their sine series vanish. -/
theorem IsLaurentSymm.eq_of_laurentCos_eqOn {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : IsLaurentSymm T φ)
    (hψ : IsLaurentSymm T ψ) {a b : ℝ} (hab : a < b)
    (h : ∀ θ ∈ Set.Ioo a b, laurentCos T φ θ = laurentCos T ψ θ) :
    ∀ i < 2 * T + 1, φ i = ψ i :=
  eq_of_laurentCos_eq_of_laurentSin_eq hab h fun θ _ ↦
    (laurentSin_eq_zero_of_symm hφ θ).trans (laurentSin_eq_zero_of_symm hψ θ).symm

/-- **An antisymmetric row is determined by its sine series on an interval.** Two
antisymmetric rows on the window `T` whose sine series agree on a nonempty open interval have
the same entries below `2T + 1`: their cosine series vanish. -/
theorem IsLaurentAnti.eq_of_laurentSin_eqOn {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : IsLaurentAnti T φ)
    (hψ : IsLaurentAnti T ψ) {a b : ℝ} (hab : a < b)
    (h : ∀ θ ∈ Set.Ioo a b, laurentSin T φ θ = laurentSin T ψ θ) :
    ∀ i < 2 * T + 1, φ i = ψ i :=
  eq_of_laurentCos_eq_of_laurentSin_eq hab
    (fun θ _ ↦ (laurentCos_eq_zero_of_anti hφ θ).trans (laurentCos_eq_zero_of_anti hψ θ).symm) h

/-- Two symmetric rows on the window `T` whose cosine series agree at every `θ` have the same
entries below `2T + 1`. -/
theorem IsLaurentSymm.eq_of_laurentCos_eq {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : IsLaurentSymm T φ)
    (hψ : IsLaurentSymm T ψ) (h : ∀ θ, laurentCos T φ θ = laurentCos T ψ θ) :
    ∀ i < 2 * T + 1, φ i = ψ i :=
  hφ.eq_of_laurentCos_eqOn hψ zero_lt_one fun θ _ ↦ h θ

/-- Two antisymmetric rows on the window `T` whose sine series agree at every `θ` have the same
entries below `2T + 1`. -/
theorem IsLaurentAnti.eq_of_laurentSin_eq {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : IsLaurentAnti T φ)
    (hψ : IsLaurentAnti T ψ) (h : ∀ θ, laurentSin T φ θ = laurentSin T ψ θ) :
    ∀ i < 2 * T + 1, φ i = ψ i :=
  hφ.eq_of_laurentSin_eqOn hψ zero_lt_one fun θ _ ↦ h θ

/-- A symmetric row on the window `T` whose cosine series vanishes at every `θ` has the entries
`0` below `2T + 1`. -/
theorem IsLaurentSymm.eq_zero_of_laurentCos_eq_zero {T : ℕ} {φ : ℕ → ℝ}
    (hφ : IsLaurentSymm T φ) (h : ∀ θ, laurentCos T φ θ = 0) : ∀ i < 2 * T + 1, φ i = 0 :=
  hφ.eq_of_laurentCos_eq (ψ := fun _ ↦ 0) (fun _ _ ↦ rfl) fun θ ↦ by
    rw [h θ]
    simp [laurentCos]

/-- An antisymmetric row on the window `T` whose sine series vanishes at every `θ` has the
entries `0` below `2T + 1`. -/
theorem IsLaurentAnti.eq_zero_of_laurentSin_eq_zero {T : ℕ} {φ : ℕ → ℝ}
    (hφ : IsLaurentAnti T φ) (h : ∀ θ, laurentSin T φ θ = 0) : ∀ i < 2 * T + 1, φ i = 0 :=
  hφ.eq_of_laurentSin_eq (ψ := fun _ ↦ 0) (fun _ _ ↦ neg_zero.symm) fun θ ↦ by
    rw [h θ]
    simp [laurentSin]

end PDE.Analysis
