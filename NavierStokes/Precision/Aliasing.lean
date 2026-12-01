/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Questions.NavierStokes

/-!
# Aliasing: oscillations sampled on a uniform grid

## Motivation

Question `zoom` (Hou's fifth question): what would a simulation that keeps the symmetry and zooms
into the blowup have to resolve? One part of it: can a mesh resolve the waves? The thought
experiment `precision` has three walls: precision, exponent and resolution. This module is the
general statement behind the resolution wall: which oscillations can a uniform grid of spacing
`Δ > 0` tell apart by their values at the grid points? It does not refer to a differential
equation or to the Navier–Stokes construction of this library.

## The idea

Let `Δ ≠ 0` be the spacing of the grid and let `f` be a profile of period `T`, for example the
cosine with `T = 2π`. At a grid point `x = j Δ`, `j ∈ ℤ`, the argument `k x + φ` changes by
`j m T`, a multiple of the period, when the wave number `k` is replaced by `k + T m / Δ` with an
integer `m`. So `f (k x + φ)` and
`f ((k + T m / Δ) x + φ)` have the same values at all grid points: the grid cannot see a shift of
the wave number by a multiple of `T / Δ`. For the cosine and the sine these shifts are the
multiples of `2π / Δ`, and they are the only wave numbers with the same samples.

Let `Δ > 0`. Subtracting from `k` the multiple of `2π / Δ` nearest to it gives a wave number in
`[-π/Δ, π/Δ]` with the samples of `k` (`fold`). So an oscillation with `|k| > π / Δ`, the Nyquist
wave number of the grid, has the samples of a strictly slower one, and a grid resolves `k`
exactly when `|k| ≤ π / Δ`. This is the classical aliasing statement that goes with the sampling
theorem; it is known mathematics, formalized here.

## Main results

Every statement is for every real wave number and every uniform grid of the line and, where a
profile `f` occurs, for every profile of the stated period with values in any type. No statement
is about a flow, so the scope word of every theorem is "general lemma".

* **definition** `SameSamples Δ k k'`: `cos (k' x + φ) = cos (k x + φ)` and
  `sin (k' x + φ) = sin (k x + φ)` at every grid point `x = j Δ`, `j ∈ ℤ`, for every phase `φ`.
* **definition** `fold Δ k = k - (2π/Δ) round (k Δ / (2π))`: a wave number with the samples of
  `k` and, for `Δ > 0`, with `|fold Δ k| ≤ π / Δ`; `round` is Mathlib's rounding to the nearest
  integer, with ties toward positive infinity.
* **definition** `Resolves Δ k`: every wave number with the samples of `k` is at least as large
  as `k` in absolute value. So no wave number of strictly smaller absolute value has the samples
  of `k`. It permits distinct aliases of equal absolute value, including the two Nyquist
  endpoints `π/Δ` and `-π/Δ`. It does not mean that a function can be reconstructed from its
  samples.
* **general lemma** `periodic_alias`: if `f` has period `T` and `(k' - k) Δ = m T` with `m ∈ ℤ`,
  then `f (k' (j Δ) + φ) = f (k (j Δ) + φ)` for every `j ∈ ℤ` and every `φ`.
* **general lemma** `periodic_alias_offset`: on the offset grid `x₀ + j Δ` the samples agree after
  adding `(k' - k) x₀` to the phase on the right, a shift that does not depend on `j`.
* **general lemma** `periodic_alias_add`: the wave numbers `k + T m / Δ`, for `Δ ≠ 0`. `cos_alias`,
  `sin_alias`, `exp_alias`: the cosine, the sine and `θ ↦ exp (θ i)`, with `T = 2π`.
* **general lemma** `sameSamples_iff`: `SameSamples Δ k k'` if and only if `(k' - k) Δ = 2π m` for
  an integer `m`.
* **general lemma** `SameSamples.periodic_eq`: then every profile of period `2π` has the same
  samples on the grid `x = j Δ`; on the offset grid `x₀ + j Δ` the samples agree after adding
  `(k' - k) x₀` to the phase on the right.
* **general lemma** `exists_le_nyquist`, with `abs_fold_le` and `sameSamples_fold`: for `Δ > 0`,
  every `k` has the samples of a `k'` at or below the Nyquist wave number in absolute value,
  `|k'| ≤ π / Δ`.
* **general lemma** `wall`: for `Δ > 0`, if `π / Δ < |k|`, there is `k'` with `|k'| ≤ π / Δ`,
  `|k'| < |k|`, `k' ≠ k` and the samples of `k`.
* **general lemma** `resolves_iff`: for `Δ > 0`, `Resolves Δ k` if and only if `|k| ≤ π / Δ` (for
  `k ≠ 0`: `Δ ≤ π / |k|`).
* **general lemma** `wall_of_le`: for a wave number with `|k| ≥ K > 0`, if `π / K < Δ`, then `k` has
  the samples of a `k'` with `|k'| ≤ π / Δ` and `|k'| < K`.
* **general lemma** `Resolves.spacing_le`: a grid that resolves a wave number `k` with `|k| ≥ K > 0`
  has `Δ ≤ π / K` (with `K = |k|`: `Δ ≤ π / |k|`).
* **general lemma** `le_abs_int_mul`: the harmonics `m κ`, `m ≠ 0` an integer, of a carrier of wave
  number `κ ≥ K > 0` are wave numbers with `|m κ| ≥ K`.
* **general lemma** `periodic_const`, `cos_const`: if `k Δ = m T` the samples of `f (k x + φ)` are
  all `f φ`. `sin_vanish`: if `k Δ = m π` the samples of `sin (k x)` vanish.

## Relations

* Earlier results used, all from Mathlib: `Function.Periodic.int_mul` (in `periodic_alias`),
  `Real.cos_periodic`, `Real.sin_periodic` and `Complex.exp_mul_I_periodic` (the instances),
  `Real.cos_eq_one_iff` (in `sameSamples_iff`), `abs_sub_round` (in `abs_fold_le`),
  `Real.sin_int_mul_pi` (in `sin_vanish`), `Int.one_le_abs` (in `resolves_iff` and
  `le_abs_int_mul`). Besides the tags, this module imports Mathlib only; a candidate for PDEAtlas.
* Inside the module, as Lean proofs: `periodic_alias_offset`, `periodic_alias_add` and
  `periodic_const` are proved from `periodic_alias`; `cos_alias`, `sin_alias`, `exp_alias` are
  instances of `periodic_alias_add`, and `cos_const` of `periodic_const`. `sameSamples_iff` from
  right to left is `periodic_alias` for the cosine and the sine; `SameSamples.periodic_eq` is
  `periodic_alias_offset` through `sameSamples_iff`. `exists_le_nyquist` and `wall` are
  `sameSamples_fold` with `abs_fold_le`. `wall_of_le` is proved from `wall`, and
  `Resolves.spacing_le` from `wall_of_le`, of which it is the contrapositive.
* On paper only: `wall` is the case `K = |k|` of `wall_of_le` (the Lean proof goes from `wall` to
  `wall_of_le`), and `resolves_iff` from left to right is the contrapositive of `wall` (in Lean
  both are proved from `sameSamples_fold` and `abs_fold_le`).
* The complementary regime is in PDEAtlas: `PDE.Analysis.abs_trigSum_le_sqrt_samples`, read in
  `PDE/Analysis/SpecialFunctions/Trigonometric/TrigSampling.lean`, line 191, of the revision
  `v4.36.0` that this tree pins. For a trigonometric polynomial `f` with integer frequencies
  `0 < k`, `2k < M`, it bounds `|f(β)|` by the samples of `f` at the `M` points `2πj/M` of the
  circle. Nothing of it is used here.
* Later modules: `NavierStokes.Precision.Resolution` applies `wall_of_le`,
  `Resolves.spacing_le`, `resolves_iff`, `sameSamples_iff`, `periodic_alias` and `exp_periodic`
  to the carriers of the construction.

## What stays open

Nothing is said about a numerical method, a discretization of an equation, or an error bound.
The reconstruction of a band-limited function from its samples (the other half of the sampling
theorem) is not proved. The statements are about point values in one space dimension, on the
uniform grid `x = j Δ` (or `x₀ + j Δ`) with `j` running over all integers, for real wave numbers.
`Resolves` compares `k` only with single wave numbers that have the samples of `k` for every
`j` and every phase.

## References

* C. E. Shannon, *Communication in the presence of noise*, Proc. IRE 37 (1949), 10–21. The
  sampling theorem.
-/

@[expose] public noncomputable section

namespace NavierStokes.Precision.Aliasing

open Real

variable {α : Type*} {f : ℝ → α} {T Δ k k' : ℝ} {m : ℤ}

/-! ### Periodic profiles on a uniform grid -/

/-- **Aliasing of a periodic profile.** Let `f` have period `T`. If `(k' - k) Δ = m T` for an
integer `m`, then `f (k' x + φ) = f (k x + φ)` at every point `x = j Δ`, `j ∈ ℤ`, of the grid of
spacing `Δ`, for every phase `φ`.

Why it matters: this is the family statement of the module. The cosine, the sine, the complex
exponential and every later statement are instances of it.

Idea of the proof: at `x = j Δ` the two arguments differ by `j m T`, an integer multiple of the
period. -/
@[answers zoom : lemma]
theorem periodic_alias (hf : Function.Periodic f T) (h : (k' - k) * Δ = m * T) (φ : ℝ)
    (j : ℤ) : f (k' * (j * Δ) + φ) = f (k * (j * Δ) + φ) := by
  have e : k' * (j * Δ) + φ = k * (j * Δ) + φ + (j * m : ℤ) * T := by
    push_cast
    linear_combination (j : ℝ) * h
  rw [e]
  exact hf.int_mul _ _

/-- **Aliasing on a grid with an offset.** Let `f` have period `T`. If `(k' - k) Δ = m T` for an
integer `m`, then at every point `x = x₀ + j Δ`, `j ∈ ℤ`, and for every phase `φ`,
`f (k' x + φ) = f (k x + φ + (k' - k) x₀)`: on the offset grid the samples agree after adding
`(k' - k) x₀` to the phase on the right. This shift does not depend on `j` or `φ`. For
`k' = k + T m / Δ` it is `T m x₀ / Δ`.

Why it matters: grids that do not contain the origin (cell centres) alias in the same way, up to
a constant phase.

Idea of the proof: the offset `k' x₀` is put into the phase, and `periodic_alias` applies. -/
theorem periodic_alias_offset (hf : Function.Periodic f T) (h : (k' - k) * Δ = m * T)
    (x₀ φ : ℝ) (j : ℤ) :
    f (k' * (x₀ + j * Δ) + φ) = f (k * (x₀ + j * Δ) + (φ + (k' - k) * x₀)) := by
  rw [show k' * (x₀ + j * Δ) + φ = k' * (j * Δ) + (φ + k' * x₀) by ring,
    periodic_alias hf h (φ + k' * x₀) j]
  congr 1
  ring

/-- **Aliasing of the wave numbers `k + T m / Δ`.** For `f` of period `T`, a spacing `Δ ≠ 0` and
integers `m`, `j`: `f ((k + T m / Δ) (j Δ) + φ) = f (k (j Δ) + φ)`.

Why it matters: it names wave numbers that the grid cannot tell from `k`: the shifts of `k` by
the multiples of `T / Δ`.

Idea of the proof: `periodic_alias` with `k' = k + T m / Δ`, for which `(k' - k) Δ = m T`. -/
theorem periodic_alias_add (hf : Function.Periodic f T) (hΔ : Δ ≠ 0) (k φ : ℝ) (m j : ℤ) :
    f ((k + T * m / Δ) * (j * Δ) + φ) = f (k * (j * Δ) + φ) :=
  periodic_alias (m := m) hf (by rw [add_sub_cancel_left, div_mul_cancel₀ _ hΔ, mul_comm]) φ j

/-- **Aliasing of the cosine.** For `Δ ≠ 0` and integers `m`, `j`:
`cos ((k + 2πm/Δ) (j Δ) + φ) = cos (k (j Δ) + φ)`.

Why it matters: the cosine is the profile of a real wave, so this is aliasing in its usual form.
Idea of the proof: `periodic_alias_add` for the cosine, which has period `2π`. -/
theorem cos_alias (hΔ : Δ ≠ 0) (k φ : ℝ) (m j : ℤ) :
    cos ((k + 2 * π * m / Δ) * (j * Δ) + φ) = cos (k * (j * Δ) + φ) :=
  periodic_alias_add cos_periodic hΔ k φ m j

/-- **Aliasing of the sine.** For `Δ ≠ 0` and integers `m`, `j`:
`sin ((k + 2πm/Δ) (j Δ) + φ) = sin (k (j Δ) + φ)`.

Why it matters: with `cos_alias` it covers both real components of a wave.
Idea of the proof: `periodic_alias_add` for the sine, which has period `2π`. -/
theorem sin_alias (hΔ : Δ ≠ 0) (k φ : ℝ) (m j : ℤ) :
    sin ((k + 2 * π * m / Δ) * (j * Δ) + φ) = sin (k * (j * Δ) + φ) :=
  periodic_alias_add sin_periodic hΔ k φ m j

/-- The function `θ ↦ exp (θ i)` of a real variable has period `2π`: the restriction of
`Complex.exp_mul_I_periodic` to real arguments. (`Circle.periodic_exp` is the same fact with
values in the unit circle.) -/
theorem exp_periodic : Function.Periodic (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) (2 * π) := by
  intro θ
  change Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I)
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact Complex.exp_mul_I_periodic (θ : ℂ)

/-- **Aliasing of the complex exponential.** For `Δ ≠ 0` and integers `m`, `j`:
`exp (((k + 2πm/Δ) (j Δ) + φ) i) = exp ((k (j Δ) + φ) i)`.

Why it matters: the complex exponential of a phase is the form of a carrier wave.
Idea of the proof: `periodic_alias_add` for `θ ↦ exp (θ i)`, of period `2π` (`exp_periodic`). -/
theorem exp_alias (hΔ : Δ ≠ 0) (k φ : ℝ) (m j : ℤ) :
    Complex.exp (((k + 2 * π * m / Δ) * (j * Δ) + φ : ℝ) * Complex.I) =
      Complex.exp ((k * (j * Δ) + φ : ℝ) * Complex.I) :=
  periodic_alias_add exp_periodic hΔ k φ m j

/-- **Constant samples.** Let `f` have period `T`. If `k Δ = m T` for an integer `m`, the samples
of `f (k x + φ)` at the grid points `x = j Δ` are all equal to `f φ`.

Why it matters: on such a grid the oscillation looks like a constant.
Idea of the proof: `periodic_alias` between the wave numbers `0` and `k`. -/
theorem periodic_const (hf : Function.Periodic f T) (h : k * Δ = m * T) (φ : ℝ) (j : ℤ) :
    f (k * (j * Δ) + φ) = f φ := by
  rw [periodic_alias (k := 0) (k' := k) (Δ := Δ) (m := m) hf (by rwa [sub_zero]) φ j, zero_mul,
    zero_add]

/-- If `k Δ` is an integer multiple of `2π`, the samples of `cos (k x + φ)` at the grid points
`x = j Δ` are all equal to `cos φ`.

Why it matters: the simplest case of aliasing, a wave that the grid shows as a constant.
Idea of the proof: `periodic_const` for the cosine, which has period `2π`. -/
theorem cos_const (h : k * Δ = m * (2 * π)) (φ : ℝ) (j : ℤ) : cos (k * (j * Δ) + φ) = cos φ :=
  periodic_const cos_periodic h φ j

/-- If `k Δ` is an integer multiple of `π`, the samples of `sin (k x)` at the grid points
`x = j Δ` vanish. With `m = 1` this is the Nyquist wave number `k = π / Δ` itself.

Why it matters: for `Δ > 0` the grid resolves the Nyquist wave number `π / Δ` in the sense of
`Resolves` (`resolves_iff`), yet the samples of its sine are all zero. Resolving is not
reconstruction.
Idea of the proof: at `x = j Δ` the argument is the integer multiple `j m π` of `π`. -/
theorem sin_vanish (h : k * Δ = m * π) (j : ℤ) : sin (k * (j * Δ)) = 0 := by
  rw [show k * (j * Δ) = (j * m : ℤ) * π by push_cast; linear_combination (j : ℝ) * h]
  exact sin_int_mul_pi _

/-! ### Wave numbers with the same samples -/

/-- `SameSamples Δ k k'`: the oscillations of wave numbers `k` and `k'` have the same samples on
the grid of spacing `Δ`. At every grid point `x = j Δ`, `j ∈ ℤ`, and for every phase `φ`,
`cos (k' x + φ) = cos (k x + φ)` and `sin (k' x + φ) = sin (k x + φ)`. -/
def SameSamples (Δ k k' : ℝ) : Prop :=
  ∀ (j : ℤ) (φ : ℝ), cos (k' * (j * Δ) + φ) = cos (k * (j * Δ) + φ) ∧
    sin (k' * (j * Δ) + φ) = sin (k * (j * Δ) + φ)

/-- **Which wave numbers have the same samples.** `SameSamples Δ k k'` holds if and only if
`(k' - k) Δ` is an integer multiple of `2π`.

Why it matters: it replaces the infinitely many equations between samples by one equation, and
it shows that the shifts of `k` by multiples of `2π/Δ` are the only wave numbers with the samples
of `k`.

Idea of the proof: from right to left this is `periodic_alias` for the cosine and the sine. From
left to right, the cosines at the grid point `Δ` with the phase `-k Δ` give
`cos ((k' - k) Δ) = 1`. -/
@[answers zoom : lemma]
theorem sameSamples_iff : SameSamples Δ k k' ↔ ∃ m : ℤ, (k' - k) * Δ = m * (2 * π) := by
  constructor
  · intro h
    have h1 := (h 1 (-(k * Δ))).1
    rw [Int.cast_one, one_mul, add_neg_cancel, cos_zero] at h1
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
    exact ⟨m, by linear_combination (-1 : ℝ) * hm⟩
  · rintro ⟨m, hm⟩ j φ
    exact ⟨periodic_alias cos_periodic hm φ j, periodic_alias sin_periodic hm φ j⟩

/-- **Every profile of period `2π`.** If `SameSamples Δ k k'` and `f` has period `2π`, then at
every point `x = x₀ + j Δ`, `j ∈ ℤ`, and for every phase `φ`,
`f (k' x + φ) = f (k x + φ + (k' - k) x₀)`: on the offset grid the samples agree after adding
`(k' - k) x₀` to the phase on the right. With `x₀ = 0` nothing is added: the profile has the
same samples for `k` and `k'` on the grid `x = j Δ`.

Why it matters: `SameSamples` is stated with the cosine and the sine only, and this extends it
to every profile of period `2π`.
Idea of the proof: `sameSamples_iff` gives `(k' - k) Δ = 2π m`, and `periodic_alias_offset`
applies. -/
theorem SameSamples.periodic_eq (h : SameSamples Δ k k') (hf : Function.Periodic f (2 * π))
    (x₀ φ : ℝ) (j : ℤ) :
    f (k' * (x₀ + j * Δ) + φ) = f (k * (x₀ + j * Δ) + (φ + (k' - k) * x₀)) := by
  obtain ⟨m, hm⟩ := sameSamples_iff.1 h
  exact periodic_alias_offset hf hm x₀ φ j

/-! ### The Nyquist wave number -/

/-- `fold Δ k = k - (2π/Δ) round (k Δ / (2π))`: the wave number `k` moved by an integer multiple
of `2π/Δ`. It has the samples of `k` on the grid of spacing `Δ` (`sameSamples_fold`, for `Δ ≠ 0`)
and lies in `[-π/Δ, π/Δ]` for `Δ > 0` (`abs_fold_le`).

Here `round` is Mathlib's rounding to the nearest integer, with ties toward positive infinity
(`round_eq`: `round x = ⌊x + 1/2⌋`). This file proves the closed bound `|fold Δ k| ≤ π / Δ`. -/
def fold (Δ k : ℝ) : ℝ :=
  k - 2 * π / Δ * round (k * Δ / (2 * π))

/-- For `Δ ≠ 0`, the wave numbers `k` and `fold Δ k` have the same samples on the grid of
spacing `Δ`.

Why it matters: with `abs_fold_le` it makes `fold Δ k` the witness of `exists_le_nyquist` and of
`wall`.
Idea of the proof: `fold Δ k - k` is an integer multiple of `2π/Δ`, so `sameSamples_iff`
applies. -/
theorem sameSamples_fold (hΔ : Δ ≠ 0) (k : ℝ) : SameSamples Δ k (fold Δ k) := by
  refine sameSamples_iff.2 ⟨-round (k * Δ / (2 * π)), ?_⟩
  have h : 2 * π / Δ * Δ = 2 * π := div_mul_cancel₀ _ hΔ
  rw [fold, Int.cast_neg]
  linear_combination (-(round (k * Δ / (2 * π)) : ℝ)) * h

/-- For `Δ > 0`, `|fold Δ k| ≤ π / Δ`: the folded wave number is at most the Nyquist wave number
of the grid.

Why it matters: it is the size bound of the witness of `exists_le_nyquist` and of `wall`.
Idea of the proof: `fold Δ k · Δ` is `2π` times the error of rounding `k Δ / (2π)` to the nearest
integer, and that error is at most `1/2`. -/
theorem abs_fold_le (hΔ : 0 < Δ) (k : ℝ) : |fold Δ k| ≤ π / Δ := by
  -- rounding to the nearest integer has an error of at most `1/2`
  have h := abs_sub_round (k * Δ / (2 * π))
  -- `fold Δ k * Δ` is `2π` times this rounding error
  have e : fold Δ k * Δ = 2 * π * (k * Δ / (2 * π) - round (k * Δ / (2 * π))) := by
    have h1 : 2 * π / Δ * Δ = 2 * π := div_mul_cancel₀ _ hΔ.ne'
    have h2 : k * Δ / (2 * π) * (2 * π) = k * Δ := div_mul_cancel₀ _ two_pi_pos.ne'
    rw [fold]
    linear_combination (-(round (k * Δ / (2 * π)) : ℝ)) * h1 - h2
  -- the same identity for the absolute values
  have e2 : |fold Δ k| * Δ = 2 * π * |k * Δ / (2 * π) - round (k * Δ / (2 * π))| := by
    calc |fold Δ k| * Δ = |fold Δ k * Δ| := by rw [abs_mul, abs_of_pos hΔ]
      _ = 2 * π * |k * Δ / (2 * π) - round (k * Δ / (2 * π))| := by
        rw [e, abs_mul, abs_of_pos two_pi_pos]
  -- hence `|fold Δ k| Δ ≤ 2π · (1/2) = π`
  rw [le_div_iff₀ hΔ, e2]
  calc 2 * π * |k * Δ / (2 * π) - round (k * Δ / (2 * π))| ≤ 2 * π * (1 / 2) :=
        mul_le_mul_of_nonneg_left h two_pi_pos.le
    _ = π := by ring

/-- **Every wave number has an alias at or below the Nyquist wave number in absolute value.**
For `Δ > 0` and every real `k` there is `k'` with `|k'| ≤ π / Δ` (equality can occur) such that
`cos (k' x + φ) = cos (k x + φ)` and `sin (k' x + φ) = sin (k x + φ)` at every grid point
`x = j Δ`, `j ∈ ℤ`, for every phase `φ`.

Why it matters: the samples on a grid of spacing `Δ` never show more than the wave numbers of
`[-π/Δ, π/Δ]`.

Idea of the proof: `k' = fold Δ k`. Subtract from `k` the multiple of `2π/Δ` nearest to it;
rounding to the nearest integer has an error of at most `1/2`. -/
@[answers zoom : lemma]
theorem exists_le_nyquist (hΔ : 0 < Δ) (k : ℝ) : ∃ k' : ℝ, |k'| ≤ π / Δ ∧ SameSamples Δ k k' :=
  ⟨fold Δ k, abs_fold_le hΔ k, sameSamples_fold hΔ.ne' k⟩

/-- **The resolution wall.** If the wave number `k` is above the Nyquist wave number of the grid,
`π / Δ < |k|` with `Δ > 0`, there is a wave number `k'` with `|k'| ≤ π / Δ`, hence `|k'| < |k|`
and `k' ≠ k`, that has the samples of `k`: on the grid the oscillation cannot be told from a
slower one.

Why it matters: this is the wall of the thought experiment. The two oscillations have equal
samples on the grid, so the stored samples are equal at every precision. It is a statement about
two single oscillations on a uniform grid, not about a numerical method.

Idea of the proof: the witness is `fold Δ k`, whose absolute value is at most `π / Δ < |k|`. -/
@[answers zoom : lemma]
theorem wall (hΔ : 0 < Δ) (hk : π / Δ < |k|) :
    ∃ k' : ℝ, |k'| ≤ π / Δ ∧ |k'| < |k| ∧ k' ≠ k ∧ SameSamples Δ k k' :=
  have h := abs_fold_le hΔ k
  ⟨fold Δ k, h, h.trans_lt hk, fun e ↦ (h.trans_lt hk).ne (congrArg abs e),
    sameSamples_fold hΔ.ne' k⟩

/-- `Resolves Δ k`: the grid of spacing `Δ` resolves the wave number `k`. Every wave number with
the samples of `k` is at least as large as `k` in absolute value.

`Resolves Δ k` means that no wave number of strictly smaller absolute value has the samples of
`k`. It permits distinct aliases of equal absolute value, including the two Nyquist endpoints
`π/Δ` and `-π/Δ`. It does not mean that a function can be reconstructed from its samples. -/
def Resolves (Δ k : ℝ) : Prop :=
  ∀ k' : ℝ, SameSamples Δ k k' → |k| ≤ |k'|

/-- **Which wave numbers a grid resolves.** For `Δ > 0`, the grid of spacing `Δ` resolves the
wave number `k` if and only if `|k| ≤ π / Δ`; for `k ≠ 0` this is `Δ ≤ π / |k|`.

Why it matters: the wall is sharp. At or below the Nyquist wave number no slower single wave
number has the same samples.

Idea of the proof: from left to right, apply the definition to `fold Δ k` (on paper this is the
contrapositive of `wall`). From right to left, a wave number with the samples of `k` is
`k + 2πm/Δ` for an integer `m`; if `m ≠ 0` its absolute value is at least
`2π/Δ - |k| ≥ π/Δ ≥ |k|`. -/
@[answers zoom : lemma]
theorem resolves_iff (hΔ : 0 < Δ) : Resolves Δ k ↔ |k| ≤ π / Δ := by
  constructor
  -- a grid that resolves `k` is not fooled by `fold Δ k`, so `|k| ≤ |fold Δ k| ≤ π / Δ`
  · intro h
    exact (h _ (sameSamples_fold hΔ.ne' k)).trans (abs_fold_le hΔ k)
  · intro hk k' h
    -- a wave number with the samples of `k` is `k + 2πm/Δ` for an integer `m`
    obtain ⟨m, hm⟩ := sameSamples_iff.1 h
    rw [le_div_iff₀ hΔ] at hk
    rcases eq_or_ne m 0 with rfl | hm0
    -- `m = 0`: the two wave numbers are equal
    · rw [Int.cast_zero, zero_mul] at hm
      rcases mul_eq_zero.1 hm with h1 | h1
      · exact (congrArg abs (sub_eq_zero.1 h1)).ge
      · exact absurd h1 hΔ.ne'
    -- `m ≠ 0`: `|k' - k| Δ = 2π|m| ≥ 2π` and `|k| Δ ≤ π`, so `|k'| Δ ≥ π ≥ |k| Δ`
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h2 := congrArg abs hm
      rw [abs_mul, abs_mul, abs_of_pos hΔ, abs_of_pos two_pi_pos] at h2
      have h3 : |k' - k| ≤ |k'| + |k| := abs_sub _ _
      have h4 : |k| * Δ ≤ |k'| * Δ := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hΔ.le,
          mul_le_mul_of_nonneg_right h1 pi_pos.le]
      exact le_of_mul_le_mul_right h4 hΔ

/-! ### Wave numbers with a lower bound -/

/-- **The wall for a wave number with a lower bound.** Let `|k| ≥ K > 0` and let the grid spacing
satisfy `π / K < Δ`. There is a wave number `k'` with `|k'| ≤ π / Δ` and `|k'| < K`, hence
`|k'| < |k|`, that has the samples of `k` on the grid of spacing `Δ`. The case `K = |k|` is
`wall`.

Why it matters: this is the form for a carrier of which only a lower bound `K` of the wave
number is known, as for the carriers of the construction.

Idea of the proof: `π / K < Δ` gives `π / Δ < K ≤ |k|`, so `wall` applies. -/
theorem wall_of_le {K : ℝ} (hK : 0 < K) (hk : K ≤ |k|) (hΔ : π / K < Δ) :
    ∃ k' : ℝ, |k'| ≤ π / Δ ∧ |k'| < K ∧ SameSamples Δ k k' := by
  have hΔ0 : 0 < Δ := (div_pos pi_pos hK).trans hΔ
  have h1 : π / Δ < K := by
    rw [div_lt_iff₀ hΔ0, mul_comm]
    exact (div_lt_iff₀ hK).1 hΔ
  obtain ⟨k', hk', -, -, hs⟩ := wall hΔ0 (h1.trans_le hk)
  exact ⟨k', hk', hk'.trans_lt h1, hs⟩

/-- **The spacing of a grid that resolves a wave number.** If the grid of spacing `Δ` resolves a
wave number `k` with `|k| ≥ K > 0`, then `Δ ≤ π / K`. With `K = |k|`: a grid that resolves
`k ≠ 0` has `Δ ≤ π / |k|`.

Why it matters: a lower bound of the wave number becomes an upper bound of the spacing, that is,
a lower bound of the number of grid points.

Idea of the proof: the contrapositive of `wall_of_le`. If `π / K < Δ`, a wave number below `K`
has the samples of `k`, so the grid does not resolve `k`. -/
@[answers zoom : lemma]
theorem Resolves.spacing_le {K : ℝ} (h : Resolves Δ k) (hK : 0 < K) (hk : K ≤ |k|) :
    Δ ≤ π / K := by
  by_contra hcon
  obtain ⟨k', -, hk', hs⟩ := wall_of_le hK hk (not_le.1 hcon)
  exact absurd (h k' hs) (not_le.2 (hk'.trans_le hk))

/-- **The harmonics of a carrier.** A nonzero integer multiple of `κ ≥ K > 0` is at least `K` in
absolute value.

Why it matters: `wall_of_le` and `Resolves.spacing_le` then apply to every harmonic `m κ`,
`m ≠ 0`, of a carrier of wave number `κ ≥ K`.
Idea of the proof: a nonzero integer has absolute value at least one. -/
theorem le_abs_int_mul {K κ : ℝ} (hK : 0 < K) (hκ : K ≤ κ) (hm : m ≠ 0) :
    K ≤ |(m : ℝ) * κ| := by
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [abs_mul, abs_of_pos (hK.trans_le hκ)]
  calc K ≤ 1 * κ := by rwa [one_mul]
    _ ≤ |(m : ℝ)| * κ := mul_le_mul_of_nonneg_right h1 (hK.trans_le hκ).le

end NavierStokes.Precision.Aliasing
