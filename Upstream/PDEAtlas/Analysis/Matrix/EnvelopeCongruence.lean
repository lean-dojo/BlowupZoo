/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Matrix.CenterCertificates

/-!
# Matrices known through a centre and an entry envelope, on given vectors

## Motivation

A matrix `S` of integrals is known only up to errors: every entry lies within an envelope
`∑ r, t r k * u r l` of the entry of a rational centre `c`. How far can `Xᵀ S X` and `S X` be
from `Xᵀ c X` and `c X` for given columns `X`, and what does this give for the two sums of
squares that test whether the columns are eigenvectors?

## The idea

Each rank-one term of the envelope contributes the product of two weighted sums of the absolute
values of the vectors. For columns that sit on few coordinates these sums are small, where the
norm bound of the whole matrix is not. The two tests are then monotone: every entry is replaced
by the entry at the centre plus its bound.

## Main results

All for arbitrary finite index types and real matrices (scope: all).

* `abs_sum_mul_le_of_envelope`: `|∑ l, D k l * z l| ≤ ∑ r, t r k * ∑ l, u r l * |z l|`.
* `abs_sum_sum_mul_le_of_envelope`:
  `|yᵀ D z| ≤ ∑ r, (∑ k, |y k| * t r k) * ∑ l, u r l * |z l|`.
* `sum_sq_residual_div_le`: the residual test `∑ j, (∑ k, (S X - e X μ)² / e) / μ²` at a centre,
  for energies `e` between two bounds.
* `sum_sq_gram_sub_diagonal_div_le`: the Gram test `∑ i j, (Xᵀ S X - diag μ)² / (μ i μ j)` at a
  centre.
* `abs_sub_center_div_le`: an envelope of three rank-one terms for a matrix whose entries are
  known as `ρ_a ρ_b Q_ab` up to an error with four terms, when the scales `ρ` are known to a
  relative error and the centre rounds the scaled entries.

## Relations

`bilinearBound_of_envelopes` (`PDE/Analysis/Matrix/CenterCertificates.lean`) turns the same kind
of envelope into a bound of the form on all vectors, through the norms of the envelope
vectors; the statements here keep the vectors. `residualMatrix_le_of_center` of the same
module is the residual test through that norm bound. The paper-exact proof of Hou, Wang and
Yang uses the two tests for (4.76) (`NavierStokes/Nonuniqueness/Exact/Ball/Capture/Sums.lean`)
and `abs_sub_center_div_le` for the envelope of the entries of its matrix (6.6)
(`Capture/Envelope.lean`). Level 8's `bilinearBound_shifted_sub_center`
(`NavierStokes/Nonuniqueness/Ball/CaptureCenter.lean`) makes the three steps of
`abs_sub_center_div_le` inside its proof, with one constant for all pairs, and concludes a bound
of the form on all vectors.

## What stays open

Nothing here.
-/

@[expose] public section

open Finset

namespace PDE.Analysis.Matrix

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [Fintype R]

/-- **A row of a matrix with an entry envelope, against a vector.** If
`|D k l| ≤ ∑ r, t r k * u r l` for all entries, then `|∑ l, D k l * z l|` is at most
`∑ r, t r k * ∑ l, u r l * |z l|`: every rank-one term of the envelope gives its row weight times
one weighted sum of `|z|`. The proof is the triangle inequality. -/
theorem abs_sum_mul_le_of_envelope {D : ι → ι → ℝ} {t u : R → ι → ℝ}
    (hD : ∀ k l, |D k l| ≤ ∑ r, t r k * u r l) (k : ι) (z : ι → ℝ) :
    |∑ l, D k l * z l| ≤ ∑ r, t r k * ∑ l, u r l * |z l| := by
  calc |∑ l, D k l * z l| ≤ ∑ l, |D k l| * |z l| :=
        (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ abs_mul _ _))
    _ ≤ ∑ l, (∑ r, t r k * u r l) * |z l| :=
        sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hD k l) (abs_nonneg _)
    _ = ∑ r, t r k * ∑ l, u r l * |z l| := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun r _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- **The form of a matrix with an entry envelope, on two vectors.** If
`|D k l| ≤ ∑ r, t r k * u r l` for all entries, then `|yᵀ D z|` is at most
`∑ r, (∑ k, |y k| * t r k) * ∑ l, u r l * |z l|`: a product of two weighted sums for every
rank-one term. For vectors that sit on few coordinates this is much smaller than the bound by
the norms of `y` and `z` (`bilinearBound_of_envelopes`). The proof applies
`abs_sum_mul_le_of_envelope` to every row. -/
theorem abs_sum_sum_mul_le_of_envelope {D : ι → ι → ℝ} {t u : R → ι → ℝ}
    (hD : ∀ k l, |D k l| ≤ ∑ r, t r k * u r l) (y z : ι → ℝ) :
    |∑ k, ∑ l, y k * D k l * z l| ≤ ∑ r, (∑ k, |y k| * t r k) * ∑ l, u r l * |z l| := by
  have e : ∑ k, ∑ l, y k * D k l * z l = ∑ k, y k * ∑ l, D k l * z l :=
    sum_congr rfl fun k _ ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun l _ ↦ by ring
  rw [e]
  calc |∑ k, y k * ∑ l, D k l * z l| ≤ ∑ k, |y k| * |∑ l, D k l * z l| :=
        (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ ↦ abs_mul _ _))
    _ ≤ ∑ k, |y k| * ∑ r, t r k * ∑ l, u r l * |z l| :=
        sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (abs_sum_mul_le_of_envelope hD k z) (abs_nonneg _)
    _ = ∑ r, (∑ k, |y k| * t r k) * ∑ l, u r l * |z l| := by
        rw [sum_congr rfl fun k _ ↦ mul_sum _ _ _, sum_comm]
        exact sum_congr rfl fun r _ ↦ by
          rw [sum_mul]
          exact sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm

/-- **The residual test at a centre.** Let `|S k l - c k l| ≤ ∑ r, t r k * u r l` for all
entries, let `μ` be positive and `0 < elo k ≤ e k ≤ ehi k`. Then the weighted sum of squares of
the residual `S X - diag(e) X diag(μ)`,
`∑ j, (∑ k, ((S X) k j - μ j e k X k j)² / e k) / μ j²`, is at most the same sum with every
entry replaced by
`|(c X) k j - μ j elo k X k j| + μ j (ehi k - elo k) |X k j| + ∑ r, t r k ∑ l, u r l |X l j|`
and `e k` replaced by `elo k` in the denominator. The three terms are the residual at the
centre, the width of the interval of `e k`, and the envelope of the row `k`. The proof is
`abs_sum_mul_le_of_envelope` on every row and column. -/
theorem sum_sq_residual_div_le {S c : ι → ι → ℝ} {t u : R → ι → ℝ}
    (hD : ∀ k l, |S k l - c k l| ≤ ∑ r, t r k * u r l) (X : ι → κ → ℝ) {μ : κ → ℝ}
    (hμ : ∀ j, 0 < μ j) {e elo ehi : ι → ℝ} (hlo0 : ∀ k, 0 < elo k) (hlo : ∀ k, elo k ≤ e k)
    (hhi : ∀ k, e k ≤ ehi k) :
    ∑ j, (∑ k, ((∑ l, S k l * X l j) - μ j * (e k * X k j)) ^ 2 / e k) / μ j ^ 2 ≤
      ∑ j, (∑ k, (|(∑ l, c k l * X l j) - μ j * (elo k * X k j)| +
        μ j * ((ehi k - elo k) * |X k j|) + ∑ r, t r k * ∑ l, u r l * |X l j|) ^ 2 / elo k) /
          μ j ^ 2 := by
  refine sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (sum_le_sum fun k _ ↦ ?_)
    (sq_nonneg _)
  have he0 : 0 < e k := (hlo0 k).trans_le (hlo k)
  have hH := abs_sum_mul_le_of_envelope (D := fun k l ↦ S k l - c k l) hD k (fun l ↦ X l j)
  have e1 : (∑ l, S k l * X l j) - μ j * (e k * X k j) =
      ((∑ l, c k l * X l j) - μ j * (elo k * X k j)) + (-(μ j * ((e k - elo k) * X k j))) +
        ∑ l, (S k l - c k l) * X l j := by
    simp only [sub_mul, sum_sub_distrib]
    ring
  have hw : |-(μ j * ((e k - elo k) * X k j))| ≤ μ j * ((ehi k - elo k) * |X k j|) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hμ j), abs_of_nonneg (sub_nonneg.mpr (hlo k))]
    have := hhi k
    have hμ0 : 0 ≤ μ j := (hμ j).le
    gcongr
  have habs : |(∑ l, S k l * X l j) - μ j * (e k * X k j)| ≤
      |(∑ l, c k l * X l j) - μ j * (elo k * X k j)| +
        μ j * ((ehi k - elo k) * |X k j|) + ∑ r, t r k * ∑ l, u r l * |X l j| := by
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hw)) hH)
  have hsq : ((∑ l, S k l * X l j) - μ j * (e k * X k j)) ^ 2 ≤
      (|(∑ l, c k l * X l j) - μ j * (elo k * X k j)| +
        μ j * ((ehi k - elo k) * |X k j|) + ∑ r, t r k * ∑ l, u r l * |X l j|) ^ 2 :=
    sq_le_sq.mpr (habs.trans (le_abs_self _))
  calc ((∑ l, S k l * X l j) - μ j * (e k * X k j)) ^ 2 / e k
      ≤ ((∑ l, S k l * X l j) - μ j * (e k * X k j)) ^ 2 / elo k :=
        div_le_div_of_nonneg_left (sq_nonneg _) (hlo0 k) (hlo k)
    _ ≤ _ := div_le_div_of_nonneg_right hsq (hlo0 k).le

/-- **The Gram test at a centre.** Let `|S k l - c k l| ≤ ∑ r, t r k * u r l` for all entries
and let `μ` be positive. Then the weighted sum of squares of `Xᵀ S X - diag(μ)`,
`∑ i j, ((Xᵀ S X) i j - δᵢⱼ μ i)² / (μ i μ j)`, is at most the same sum with every entry replaced
by `|(Xᵀ c X) i j - δᵢⱼ μ i| + ∑ r, (∑ k, |X k i| t r k) (∑ l, u r l |X l j|)`. So the test on
the matrix `S`, which is known only through `c` and the envelope, becomes a finite sum of
numbers that are computed from `c`, `X` and the weighted column sums. The proof is
`abs_sum_sum_mul_le_of_envelope` on every pair of columns. -/
theorem sum_sq_gram_sub_diagonal_div_le [DecidableEq κ] {S c : ι → ι → ℝ} {t u : R → ι → ℝ}
    (hD : ∀ k l, |S k l - c k l| ≤ ∑ r, t r k * u r l) (X : ι → κ → ℝ) {μ : κ → ℝ}
    (hμ : ∀ j, 0 < μ j) :
    ∑ i, ∑ j, ((∑ k, ∑ l, X k i * S k l * X l j) - if i = j then μ i else 0) ^ 2 / (μ i * μ j) ≤
      ∑ i, ∑ j, (|(∑ k, ∑ l, X k i * c k l * X l j) - if i = j then μ i else 0| +
        ∑ r, (∑ k, |X k i| * t r k) * ∑ l, u r l * |X l j|) ^ 2 / (μ i * μ j) := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  have hpos : 0 < μ i * μ j := mul_pos (hμ i) (hμ j)
  have hH := abs_sum_sum_mul_le_of_envelope (D := fun k l ↦ S k l - c k l) hD
    (fun k ↦ X k i) (fun l ↦ X l j)
  have e : (∑ k, ∑ l, X k i * S k l * X l j) - (if i = j then μ i else 0) =
      ((∑ k, ∑ l, X k i * c k l * X l j) - if i = j then μ i else 0) +
        ∑ k, ∑ l, X k i * (S k l - c k l) * X l j := by
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    ring
  have habs : |(∑ k, ∑ l, X k i * S k l * X l j) - if i = j then μ i else 0| ≤
      |(∑ k, ∑ l, X k i * c k l * X l j) - if i = j then μ i else 0| +
        ∑ r, (∑ k, |X k i| * t r k) * ∑ l, u r l * |X l j| := by
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hH)
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (habs.trans (le_abs_self _))) hpos.le

/-- **An entry within three rank-one terms of an unscaled centre.** Let `σ > 0` and
`ρ, ρ̂, μ, ν, γ, ε_A, ν₀, η ≥ 0`. Let the entry `A a b` lie within
`ρ_a ρ_b (ε_A μ_a μ_b + cc_ab ν_a ν_b + ε_N (μ_a + μ_b) + ε_B)` of `ρ_a ρ_b Q_ab`, with
`cc_ab ≤ γ_a γ_b`, `ε_N ≤ ε_A ν₀` and `ε_B ≤ ε_A ν₀²`; let `|ρ - ρ̂| ≤ η ρ̂`; and let `c_ab` be
within `τ` of `σ_a σ_b ρ̂_a ρ̂_b Q_ab`, which is at most `Γ` in absolute value. Then `A a b` lies
within

`ε_A (1 + η)² (ρ̂_a (μ_a + ν₀)) (ρ̂_b (μ_b + ν₀)) + (1 + η)² (ρ̂_a γ_a ν_a) (ρ̂_b γ_b ν_b) +
(τ + η (2 + η) Γ) / (σ_a σ_b)`

of `c_ab / (σ_a σ_b)`. Each term is a product of a number of `a` and a number of `b`. The proof
splits the difference into the entry error, the error of the frame scales and the rounding of
the centre. -/
theorem abs_sub_center_div_le {ι : Type*} {A Q c cc : ι → ι → ℝ} {σ ρ ρh μ ν γ : ι → ℝ}
    {εA εN εB η τ Γ ν₀ : ℝ} (hσ : ∀ a, 0 < σ a) (hρ0 : ∀ a, 0 ≤ ρ a) (hμ : ∀ a, 0 ≤ μ a)
    (hν : ∀ a, 0 ≤ ν a) (hγ : ∀ a, 0 ≤ γ a) (hεA : 0 ≤ εA) (hν₀ : 0 ≤ ν₀)
    (hεN : εN ≤ εA * ν₀) (hεB : εB ≤ εA * ν₀ ^ 2)
    (hA : ∀ a b, |A a b - ρ a * ρ b * Q a b| ≤
      ρ a * ρ b * (εA * μ a * μ b + cc a b * ν a * ν b + εN * (μ a + μ b) + εB))
    (hcc : ∀ a b, cc a b ≤ γ a * γ b)
    (hη : 0 ≤ η) (hρh0 : ∀ a, 0 ≤ ρh a) (hρ : ∀ a, |ρ a - ρh a| ≤ η * ρh a)
    (hc : ∀ a b, |σ a * σ b * (ρh a * ρh b * Q a b) - c a b| ≤ τ)
    (hΓ : ∀ a b, |σ a * σ b * (ρh a * ρh b * Q a b)| ≤ Γ) (a b : ι) :
    |A a b - c a b / (σ a * σ b)| ≤
      εA * (1 + η) ^ 2 * (ρh a * (μ a + ν₀)) * (ρh b * (μ b + ν₀)) +
      (1 + η) ^ 2 * (ρh a * (γ a * ν a)) * (ρh b * (γ b * ν b)) +
      (τ + η * (2 + η) * Γ) * (1 / σ a) * (1 / σ b) := by
  have hσσ : 0 < σ a * σ b := mul_pos (hσ a) (hσ b)
  have h1η : 0 ≤ 1 + η := add_nonneg zero_le_one hη
  have hρa : ρ a ≤ (1 + η) * ρh a := by
    have := abs_le.mp (hρ a)
    linarith
  have hρb : ρ b ≤ (1 + η) * ρh b := by
    have := abs_le.mp (hρ b)
    linarith
  have hμa := hμ a
  have hμb := hμ b
  have hνa := hν a
  have hνb := hν b
  have hγa := hγ a
  have hγb := hγ b
  have hF : εA * μ a * μ b + cc a b * ν a * ν b + εN * (μ a + μ b) + εB ≤
      εA * (μ a + ν₀) * (μ b + ν₀) + γ a * ν a * (γ b * ν b) := by
    have h1 : cc a b * ν a * ν b ≤ γ a * γ b * (ν a * ν b) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcc a b) (mul_nonneg hνa hνb)
    have h2 : εN * (μ a + μ b) ≤ εA * ν₀ * (μ a + μ b) :=
      mul_le_mul_of_nonneg_right hεN (add_nonneg hμa hμb)
    nlinarith [h1, h2, hεB]
  have hF0 : 0 ≤ εA * (μ a + ν₀) * (μ b + ν₀) + γ a * ν a * (γ b * ν b) := by positivity
  have e1 : |A a b - ρ a * ρ b * Q a b| ≤ (1 + η) * ρh a * ((1 + η) * ρh b) *
      (εA * (μ a + ν₀) * (μ b + ν₀) + γ a * ν a * (γ b * ν b)) := by
    refine (hA a b).trans ?_
    have hρρ : ρ a * ρ b ≤ (1 + η) * ρh a * ((1 + η) * ρh b) :=
      mul_le_mul hρa hρb (hρ0 b) (mul_nonneg h1η (hρh0 a))
    exact (mul_le_mul_of_nonneg_left hF (mul_nonneg (hρ0 a) (hρ0 b))).trans
      (mul_le_mul_of_nonneg_right hρρ hF0)
  have e2 : |(ρ a * ρ b - ρh a * ρh b) * Q a b| ≤ η * (2 + η) * Γ / (σ a * σ b) := by
    have hp : |ρ a * ρ b - ρh a * ρh b| ≤ η * (2 + η) * (ρh a * ρh b) := by
      have he : ρ a * ρ b - ρh a * ρh b = (ρ a - ρh a) * ρh b + ρh a * (ρ b - ρh b) +
          (ρ a - ρh a) * (ρ b - ρh b) := by ring
      rw [he]
      calc |(ρ a - ρh a) * ρh b + ρh a * (ρ b - ρh b) + (ρ a - ρh a) * (ρ b - ρh b)|
          ≤ |ρ a - ρh a| * ρh b + ρh a * |ρ b - ρh b| + |ρ a - ρh a| * |ρ b - ρh b| := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
            · rw [abs_mul, abs_mul, abs_of_nonneg (hρh0 b), abs_of_nonneg (hρh0 a)]
            · rw [abs_mul]
        _ ≤ η * ρh a * ρh b + ρh a * (η * ρh b) + η * ρh a * (η * ρh b) := by
            have ha := hρ a
            have hb := hρ b
            have h0a := hρh0 a
            have h0b := hρh0 b
            gcongr
        _ = η * (2 + η) * (ρh a * ρh b) := by ring
    have hq : 0 ≤ σ a * σ b * |Q a b| := mul_nonneg hσσ.le (abs_nonneg _)
    rw [le_div_iff₀ hσσ]
    calc |(ρ a * ρ b - ρh a * ρh b) * Q a b| * (σ a * σ b)
        = |ρ a * ρ b - ρh a * ρh b| * (σ a * σ b * |Q a b|) := by
          rw [abs_mul]
          ring
      _ ≤ η * (2 + η) * (ρh a * ρh b) * (σ a * σ b * |Q a b|) :=
          mul_le_mul_of_nonneg_right hp hq
      _ = η * (2 + η) * |σ a * σ b * (ρh a * ρh b * Q a b)| := by
          rw [abs_mul (σ a * σ b), abs_of_pos hσσ, abs_mul (ρh a * ρh b),
            abs_of_nonneg (mul_nonneg (hρh0 a) (hρh0 b))]
          ring
      _ ≤ η * (2 + η) * Γ := mul_le_mul_of_nonneg_left (hΓ a b) (by positivity)
  have e3 : |ρh a * ρh b * Q a b - c a b / (σ a * σ b)| ≤ τ / (σ a * σ b) := by
    rw [le_div_iff₀ hσσ]
    have e : (ρh a * ρh b * Q a b - c a b / (σ a * σ b)) * (σ a * σ b) =
        σ a * σ b * (ρh a * ρh b * Q a b) - c a b := by
      rw [sub_mul, div_mul_cancel₀ _ hσσ.ne']
      ring
    calc |ρh a * ρh b * Q a b - c a b / (σ a * σ b)| * (σ a * σ b)
        = |(ρh a * ρh b * Q a b - c a b / (σ a * σ b)) * (σ a * σ b)| := by
          rw [abs_mul, abs_of_pos hσσ]
      _ = |σ a * σ b * (ρh a * ρh b * Q a b) - c a b| := by rw [e]
      _ ≤ τ := hc a b
  have hsplit : A a b - c a b / (σ a * σ b) = (A a b - ρ a * ρ b * Q a b) +
      (ρ a * ρ b - ρh a * ρh b) * Q a b + (ρh a * ρh b * Q a b - c a b / (σ a * σ b)) := by
    ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)).trans (le_of_eq ?_)
  have hσa := (hσ a).ne'
  have hσb := (hσ b).ne'
  field_simp
  ring

end PDE.Analysis.Matrix
