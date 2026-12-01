/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Calculus
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentProduct
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Rows
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigLaurentUnique

/-!
# The Laurent row that carries a table with a parity in `θ`

## Motivation

At a fixed `β` a table `p` in `(β, θ)` is the cosine series of one Laurent row plus the sine
series of another (`eval_eq_laurentCos_add_laurentSin`). A program that computes the row of a
table computes one row only. When does one of the two rows carry the whole table, and when is
a row that a program has computed that row of the table?

## The idea

A cosine series is even in `θ` and a sine series is odd. If the table is even in `θ` about
`0`, comparing its values at `θ` and `-θ` shows that the sine series vanishes at every `θ`, so
the table is the cosine series of its row `cosLaurentRowθ` on every window that holds its
degree. The sine row is antisymmetric, and an antisymmetric row with a vanishing sine series is
zero. A symmetric row is determined by its cosine series. So a symmetric row whose cosine
series is `c` times the value of the table at every `θ` is `c` times `cosLaurentRowθ`, slot by
slot. This holds on every window `T`, also below the degree of the table: the row and
`cosLaurentRowθ` are moved to the window `T + Mθ`, where the series of the first is unchanged
and the second is the cosine row of the table on that window. For a table that is odd in `θ`
about `0` the same holds with the two kinds exchanged.

## Main results

All for every table `p` over a field with an algebra map to `ℝ` with the stated parity and
every `β` (scope: all).

* `cosLaurent_add_right`, `sinLaurent_add_right`, `cosLaurentRowθ_add_right`,
  `sinLaurentRowθ_add_right` (all windows, all slots, no parity): the coefficients on the
  window `T + d` at the slot `i + d` are those on the window `T` at the slot `i`.
* `ParityAtθ.laurentSin_sinLaurentRowθ_eq_zero`, `ParityAtθ.sinLaurentRowθ_eq_zero`,
  `ParityAtθ.eval_eq_laurentCos` (tables even in `θ` about `0`, windows `T ≥ Mθ`): the sine
  series of the sine row vanishes, the sine row is zero below `2T + 1`, and the value of the
  table is the cosine series of `cosLaurentRowθ`.
* `ParityAtθ.eq_mul_cosLaurentRowθ`, `ParityAtθ.eq_cosLaurentRowθ` (tables even in `θ` about
  `0`, all windows `T`, all symmetric rows `φ`, all factors `c`): if
  `laurentCos T φ θ = c * p.eval β θ` for all `θ`, then
  `φ i = c * p.cosLaurentRowθ (trigModes β) T i` for `i < 2T + 1`; the case `c = 1`.
* `ParityAtθ.laurentCos_cosLaurentRowθ_eq_zero`, `ParityAtθ.cosLaurentRowθ_eq_zero`,
  `ParityAtθ.eval_eq_laurentSin`, `ParityAtθ.eq_mul_sinLaurentRowθ`,
  `ParityAtθ.eq_sinLaurentRowθ` (tables odd in `θ` about `0`, antisymmetric rows): the same
  with the sine row.

## Relations

`rowθ`, `cosLaurentRowθ`, `sinLaurentRowθ`, `eval_eq_laurentCos_add_laurentSin`,
`isLaurentSymm_cosLaurentRowθ`, `isLaurentAnti_sinLaurentRowθ` (staged, `TrigPoly2Rows.lean`);
`ParityAtθ`, `parityAtθ_true_iff`, `parityAtθ_false_iff` (PDEAtlas, `TrigPoly2Calculus.lean`);
`IsEvenAt.apply_neg`, `IsOddAt.apply_neg` (PDEAtlas, `TrigPoly2.lean`); `laurentShift`,
`laurentCos_widen`, `laurentSin_widen`, `IsLaurentSymm.shift`, `IsLaurentAnti.shift` (PDEAtlas,
`TrigLaurentProduct.lean`); `laurentCos_neg`, `laurentSin_neg`,
`IsLaurentSymm.eq_of_laurentCos_eq`, `IsLaurentAnti.eq_of_laurentSin_eq`,
`IsLaurentSymm.eq_zero_of_laurentCos_eq_zero`, `IsLaurentAnti.eq_zero_of_laurentSin_eq_zero`
(staged, `TrigLaurentUnique.lean`). BlowupZoo uses the statements for the residual table of a
stored odd field, whose radial component is even in `θ` and whose polar and azimuthal
components are odd (`NavierStokes/Nonuniqueness/Exact/OddPrograms/ExactRows.lean`).

## What stays open

The entries of the two rows at and past the slot `2T + 1` are not treated. A table with a
parity about `π / 2` only is not treated.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-! ### The coefficients of one mode on a wider window -/

/-- The coefficients of `a cos (f θ)` on the window `T + d` at the slot `i + d` are those on
the window `T` at the slot `i` (all `T`, `d`, `f`, `a`, `i`). -/
theorem cosLaurent_add_right (T d f : ℕ) (a : ℝ) (i : ℕ) :
    cosLaurent (T + d) f a (i + d) = cosLaurent T f a i := by
  unfold cosLaurent
  split_ifs <;> first | rfl | omega

/-- The coefficients of `a sin (f θ)` on the window `T + d` at the slot `i + d` are those on
the window `T` at the slot `i` (all `T`, `d`, `f`, `a`, `i`). -/
theorem sinLaurent_add_right (T d f : ℕ) (a : ℝ) (i : ℕ) :
    sinLaurent (T + d) f a (i + d) = sinLaurent T f a i := by
  unfold sinLaurent
  split_ifs <;> first | rfl | omega

end PDE.Analysis

namespace PDE.Analysis.TrigPoly2

open Finset

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- The cosine row of a table on the window `T + d` at the slot `i + d` is its cosine row on
the window `T` at the slot `i` (all tables, modes, windows and slots). -/
theorem cosLaurentRowθ_add_right (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T d i : ℕ) :
    p.cosLaurentRowθ A (T + d) (i + d) = p.cosLaurentRowθ A T i := by
  unfold cosLaurentRowθ
  exact sum_congr rfl fun l _ ↦ cosLaurent_add_right T d l _ i

/-- The sine row of a table on the window `T + d` at the slot `i + d` is its sine row on the
window `T` at the slot `i` (all tables, modes, windows and slots). -/
theorem sinLaurentRowθ_add_right (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T d i : ℕ) :
    p.sinLaurentRowθ A (T + d) (i + d) = p.sinLaurentRowθ A T i := by
  unfold sinLaurentRowθ
  exact sum_congr rfl fun l _ ↦ sinLaurent_add_right T d l _ i

variable {p : TrigPoly2 Mβ Mθ R}

/-! ### Tables even in `θ` about `0` -/

/-- For a table that is even in `θ` about `0`, the sine series of its sine row on a window
`T ≥ Mθ` vanishes at every `θ`: the table at `θ` and at `-θ` is the cosine series plus and
minus that sine series. -/
theorem ParityAtθ.laurentSin_sinLaurentRowθ_eq_zero (hp : ParityAtθ 0 true p) {T : ℕ}
    (hT : Mθ ≤ T) (β θ : ℝ) : laurentSin T (p.sinLaurentRowθ (trigModes β) T) θ = 0 := by
  have h1 := p.eval_eq_laurentCos_add_laurentSin hT β θ
  have h2 := p.eval_eq_laurentCos_add_laurentSin hT β (-θ)
  rw [laurentCos_neg, laurentSin_neg, (parityAtθ_true_iff.mp hp β).apply_neg θ] at h2
  linarith

/-- **The sine row of a table that is even in `θ` about `0` is zero** below the slot `2T + 1`,
on every window `T ≥ Mθ` and at every `β`. -/
theorem ParityAtθ.sinLaurentRowθ_eq_zero (hp : ParityAtθ 0 true p) {T : ℕ} (hT : Mθ ≤ T)
    (β : ℝ) {i : ℕ} (hi : i < 2 * T + 1) : p.sinLaurentRowθ (trigModes β) T i = 0 :=
  (isLaurentAnti_sinLaurentRowθ p (trigModes β) T).eq_zero_of_laurentSin_eq_zero
    (fun θ ↦ hp.laurentSin_sinLaurentRowθ_eq_zero hT β θ) i hi

/-- **A table that is even in `θ` about `0` is the cosine series of its cosine row**: for
every window `T ≥ Mθ`, `p.eval β θ = laurentCos T (p.cosLaurentRowθ (trigModes β) T) θ` at
every `(β, θ)`. -/
theorem ParityAtθ.eval_eq_laurentCos (hp : ParityAtθ 0 true p) {T : ℕ} (hT : Mθ ≤ T)
    (β θ : ℝ) : p.eval β θ = laurentCos T (p.cosLaurentRowθ (trigModes β) T) θ := by
  rw [p.eval_eq_laurentCos_add_laurentSin hT β θ,
    hp.laurentSin_sinLaurentRowθ_eq_zero hT β θ, add_zero]

/-- The cosine row from values on a window that holds the degree of the table: the case
`T ≥ Mθ` of `ParityAtθ.eq_mul_cosLaurentRowθ`, from which the general case follows. -/
private theorem ParityAtθ.eq_mul_cosLaurentRowθ_of_le (hp : ParityAtθ 0 true p) {T : ℕ}
    (hT : Mθ ≤ T) {β c : ℝ} {φ : ℕ → ℝ} (hφ : IsLaurentSymm T φ)
    (h : ∀ θ, laurentCos T φ θ = c * p.eval β θ) :
    ∀ i < 2 * T + 1, φ i = c * p.cosLaurentRowθ (trigModes β) T i :=
  hφ.eq_of_laurentCos_eq ((isLaurentSymm_cosLaurentRowθ p (trigModes β) T).smul c) fun θ ↦ by
    rw [h θ, laurentCos_smul T c _ θ, hp.eval_eq_laurentCos hT β θ]

/-- **The cosine row from values.** Let the table `p` be even in `θ` about `0` and let `φ` be
a symmetric row on a window `T` whose cosine series is `c` times the value of the table at
`β`, for every `θ`. Then `φ i = c * p.cosLaurentRowθ (trigModes β) T i` for every slot
`i < 2T + 1`. The window `T` may be smaller than the degree `Mθ` of the table: both rows are
compared on the window `T + Mθ`. -/
theorem ParityAtθ.eq_mul_cosLaurentRowθ (hp : ParityAtθ 0 true p) {T : ℕ} {β c : ℝ}
    {φ : ℕ → ℝ} (hφ : IsLaurentSymm T φ) (h : ∀ θ, laurentCos T φ θ = c * p.eval β θ) :
    ∀ i < 2 * T + 1, φ i = c * p.cosLaurentRowθ (trigModes β) T i := by
  intro i hi
  have hval : ∀ θ, laurentCos (T + Mθ) (laurentShift T Mθ φ) θ = c * p.eval β θ := fun θ ↦ by
    rw [← laurentCos_widen T Mθ φ θ, h θ]
  have key := hp.eq_mul_cosLaurentRowθ_of_le (Nat.le_add_left Mθ T) (hφ.shift Mθ) hval
    (i + Mθ) (by omega)
  rw [cosLaurentRowθ_add_right] at key
  have hc : Mθ ≤ i + Mθ ∧ i + Mθ - Mθ < 2 * T + 1 := ⟨Nat.le_add_left Mθ i, by omega⟩
  rw [← key]
  unfold laurentShift
  rw [ite_eq_left hc, Nat.add_sub_cancel]

/-- The cosine row from values, without a factor: a symmetric row on a window `T` whose cosine
series is the value at `β` of a table that is even in `θ` about `0`, for every `θ`, is the
cosine row of the table below the slot `2T + 1`. -/
theorem ParityAtθ.eq_cosLaurentRowθ (hp : ParityAtθ 0 true p) {T : ℕ} {β : ℝ} {φ : ℕ → ℝ}
    (hφ : IsLaurentSymm T φ) (h : ∀ θ, laurentCos T φ θ = p.eval β θ) {i : ℕ}
    (hi : i < 2 * T + 1) : φ i = p.cosLaurentRowθ (trigModes β) T i := by
  have h1 := hp.eq_mul_cosLaurentRowθ (c := 1) hφ (fun θ ↦ by rw [h θ, one_mul]) i hi
  rwa [one_mul] at h1

/-! ### Tables odd in `θ` about `0` -/

/-- For a table that is odd in `θ` about `0`, the cosine series of its cosine row on a window
`T ≥ Mθ` vanishes at every `θ`. -/
theorem ParityAtθ.laurentCos_cosLaurentRowθ_eq_zero (hp : ParityAtθ 0 false p) {T : ℕ}
    (hT : Mθ ≤ T) (β θ : ℝ) : laurentCos T (p.cosLaurentRowθ (trigModes β) T) θ = 0 := by
  have h1 := p.eval_eq_laurentCos_add_laurentSin hT β θ
  have h2 := p.eval_eq_laurentCos_add_laurentSin hT β (-θ)
  rw [laurentCos_neg, laurentSin_neg, (parityAtθ_false_iff.mp hp β).apply_neg θ] at h2
  linarith

/-- **The cosine row of a table that is odd in `θ` about `0` is zero** below the slot
`2T + 1`, on every window `T ≥ Mθ` and at every `β`. -/
theorem ParityAtθ.cosLaurentRowθ_eq_zero (hp : ParityAtθ 0 false p) {T : ℕ} (hT : Mθ ≤ T)
    (β : ℝ) {i : ℕ} (hi : i < 2 * T + 1) : p.cosLaurentRowθ (trigModes β) T i = 0 :=
  (isLaurentSymm_cosLaurentRowθ p (trigModes β) T).eq_zero_of_laurentCos_eq_zero
    (fun θ ↦ hp.laurentCos_cosLaurentRowθ_eq_zero hT β θ) i hi

/-- **A table that is odd in `θ` about `0` is the sine series of its sine row**: for every
window `T ≥ Mθ`, `p.eval β θ = laurentSin T (p.sinLaurentRowθ (trigModes β) T) θ` at every
`(β, θ)`. -/
theorem ParityAtθ.eval_eq_laurentSin (hp : ParityAtθ 0 false p) {T : ℕ} (hT : Mθ ≤ T)
    (β θ : ℝ) : p.eval β θ = laurentSin T (p.sinLaurentRowθ (trigModes β) T) θ := by
  rw [p.eval_eq_laurentCos_add_laurentSin hT β θ,
    hp.laurentCos_cosLaurentRowθ_eq_zero hT β θ, zero_add]

/-- The sine row from values on a window that holds the degree of the table: the case
`T ≥ Mθ` of `ParityAtθ.eq_mul_sinLaurentRowθ`, from which the general case follows. -/
private theorem ParityAtθ.eq_mul_sinLaurentRowθ_of_le (hp : ParityAtθ 0 false p) {T : ℕ}
    (hT : Mθ ≤ T) {β c : ℝ} {φ : ℕ → ℝ} (hφ : IsLaurentAnti T φ)
    (h : ∀ θ, laurentSin T φ θ = c * p.eval β θ) :
    ∀ i < 2 * T + 1, φ i = c * p.sinLaurentRowθ (trigModes β) T i :=
  hφ.eq_of_laurentSin_eq ((isLaurentAnti_sinLaurentRowθ p (trigModes β) T).smul c) fun θ ↦ by
    rw [h θ, laurentSin_smul T c _ θ, hp.eval_eq_laurentSin hT β θ]

/-- **The sine row from values.** Let the table `p` be odd in `θ` about `0` and let `φ` be an
antisymmetric row on a window `T` whose sine series is `c` times the value of the table at
`β`, for every `θ`. Then `φ i = c * p.sinLaurentRowθ (trigModes β) T i` for every slot
`i < 2T + 1`. The window `T` may be smaller than the degree `Mθ` of the table. -/
theorem ParityAtθ.eq_mul_sinLaurentRowθ (hp : ParityAtθ 0 false p) {T : ℕ} {β c : ℝ}
    {φ : ℕ → ℝ} (hφ : IsLaurentAnti T φ) (h : ∀ θ, laurentSin T φ θ = c * p.eval β θ) :
    ∀ i < 2 * T + 1, φ i = c * p.sinLaurentRowθ (trigModes β) T i := by
  intro i hi
  have hval : ∀ θ, laurentSin (T + Mθ) (laurentShift T Mθ φ) θ = c * p.eval β θ := fun θ ↦ by
    rw [← laurentSin_widen T Mθ φ θ, h θ]
  have key := hp.eq_mul_sinLaurentRowθ_of_le (Nat.le_add_left Mθ T) (hφ.shift Mθ) hval
    (i + Mθ) (by omega)
  rw [sinLaurentRowθ_add_right] at key
  have hc : Mθ ≤ i + Mθ ∧ i + Mθ - Mθ < 2 * T + 1 := ⟨Nat.le_add_left Mθ i, by omega⟩
  rw [← key]
  unfold laurentShift
  rw [ite_eq_left hc, Nat.add_sub_cancel]

/-- The sine row from values, without a factor: an antisymmetric row on a window `T` whose
sine series is the value at `β` of a table that is odd in `θ` about `0`, for every `θ`, is the
sine row of the table below the slot `2T + 1`. -/
theorem ParityAtθ.eq_sinLaurentRowθ (hp : ParityAtθ 0 false p) {T : ℕ} {β : ℝ} {φ : ℕ → ℝ}
    (hφ : IsLaurentAnti T φ) (h : ∀ θ, laurentSin T φ θ = p.eval β θ) {i : ℕ}
    (hi : i < 2 * T + 1) : φ i = p.sinLaurentRowθ (trigModes β) T i := by
  have h1 := hp.eq_mul_sinLaurentRowθ (c := 1) hφ (fun θ ↦ by rw [h θ, one_mul]) i hi
  rwa [one_mul] at h1

end PDE.Analysis.TrigPoly2
