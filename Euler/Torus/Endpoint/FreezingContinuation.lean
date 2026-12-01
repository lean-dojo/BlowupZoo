/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FreezingContinuation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# From a uniform a priori estimate to an inverse: continuation along a line of operators

If a bounded operator `S` on a Banach space satisfies `‖v‖ ≤ M ‖((1 - s) + s S) v‖` for all `v` and
all `s` in `[0, 1]`, then `S` is invertible and its inverse has norm at most `M`. This is
`TorusEuler.exists_freezingContinuationEquiv`, and the proof goes from the identity at `s = 0` to
`S` at `s = 1` in `n > M ‖S - 1‖` steps of the Neumann series.
`Euler.Torus.Endpoint.FreezingSolvability` applies it to the compression `v ↦ R (B v)`.

## Motivation

The proof of Lemma A.2 of the paper (Appendix A) first proves the estimate (A.5),
`‖v‖ ≤ M ‖R (B v)‖`, and then needs existence: is `v ↦ R (B v)` onto? The paper sets
`B_s = (1 - s) I + s B`, notes that the estimate is uniform in `s`, that the operator at `s = 0`
is the identity, and that the Neumann series extends the inverse in finitely many steps to
`s = 1`. This module proves that step for any bounded operator on a Banach space. Lemma A.2
gives Theorem A.1 and through it Theorem 4.2.

## The idea

Let `S_s = (1 - s) + s S` and suppose `‖v‖ ≤ M ‖S_s v‖` for all `v` and all `s` in `[0, 1]`. If
`S_s` is invertible, its inverse has norm at most `M`, by the estimate itself. If moreover
`M ‖S_s - S_t‖ < 1`, then `S_t = S_s (1 - S_s⁻¹ (S_s - S_t))` is invertible, by the Neumann
series. Since `S_s - S_t = (s - t) (S - 1)`, steps of length `1/n` with `n > M ‖S - 1‖` are
allowed. Starting from `S_0 = 1` one reaches `S_1 = S` after `n` steps.

## Main results

* **definition** `TorusEuler.freezingContinuationLine`: the operator `(1 - s) + s S` for a
  bounded operator `S` on a real normed space.
* **lemma** `TorusEuler.exists_freezingContinuationEquiv`: let `S` be a bounded operator on a
  real Banach space and `M ≥ 0`. If `‖v‖ ≤ M ‖((1 - s) + s S) v‖` for all `v` and all `s` in
  `[0, 1]`, then `S` is a continuous linear equivalence and its inverse has norm at most `M`.
* **lemma** `TorusEuler.freezingContinuationLine_isUnit` and
  `TorusEuler.norm_freezingContinuationLine_inverse_le`: under the same hypothesis every
  operator of the line is invertible, with inverse of norm at most `M`.
* **lemma** `TorusEuler.freezingContinuationLine_project`: on a vector fixed by an operator `P`,
  applying `P` to the line of `B` gives the line of `P B`.

## Relations

The module uses only Mathlib. `Euler.Torus.Endpoint.FreezingSolvability` applies
`exists_freezingContinuationEquiv` to the compression `v ↦ R (B v)` on the fields fixed by `R`,
where `freezingContinuationLine_project` identifies the line of the compression with the
compression of the deformed coefficient `(1 - s) + s B`.

## What stays open

The a priori estimate, uniform along the line, is the hypothesis. It is proved for the
compression in `Euler.Torus.Endpoint.FreezingLocalization`,
`Euler.Torus.Endpoint.FreezingInterpolation` and `Euler.Torus.Endpoint.FreezingSolvability`. The
number of steps of the continuation does not enter the conclusion.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The line joining the identity to the projected operator: for a bounded operator `S` and a
real number `s`, the operator `(1 - s) + s S`. It is the identity at `s = 0` and `S` at `s = 1`.
The proof of Lemma A.2 deforms the operator `v ↦ R (B v)` along this line, with the coefficient
`B_s = (1 - s) I + s B`, to pass from the a priori estimate to invertibility. -/
def freezingContinuationLine (S : E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  (1 - s) • (1 : E →L[ℝ] E) + s • S

/-- At the parameter zero the line is the identity. -/
@[simp] theorem freezingContinuationLine_zero (S : E →L[ℝ] E) :
    freezingContinuationLine S 0 = 1 := by simp [freezingContinuationLine]

/-- At the parameter one the line is the operator `S`. -/
@[simp] theorem freezingContinuationLine_one (S : E →L[ℝ] E) :
    freezingContinuationLine S 1 = S := by simp [freezingContinuationLine]

/-- The difference of two operators of the line is the difference of the parameters times
`S - 1`. -/
theorem freezingContinuationLine_sub (S : E →L[ℝ] E) (s t : ℝ) :
    freezingContinuationLine S s - freezingContinuationLine S t = (s - t) • (S - 1) := by
  simp only [freezingContinuationLine, sub_smul, smul_sub, one_smul]
  abel

/-- On the fixed subspace of a projection, projecting the affine line commutes with forming it:
if `P v = v`, then `P` applied to `((1 - s) + s B) v` is `((1 - s) + s P B) v`. So on the fields
fixed by `P` the deformation of the compressed operator is the compression of the deformed
coefficient, which is how `Euler.Torus.Endpoint.FreezingSolvability` reads the continuation. It
is a direct computation. -/
theorem freezingContinuationLine_project (P B : E →L[ℝ] E) (s : ℝ) {v : E} (hv : P v = v) :
    P (freezingContinuationLine B s v) = freezingContinuationLine (P * B) s v := by
  simp [freezingContinuationLine, hv]

private theorem norm_ringInverse_le_of_apriori {A : E →L[ℝ] E} {M : ℝ}
    (hA : IsUnit A) (hM : 0 ≤ M) (hbound : ∀ v, ‖v‖ ≤ M * ‖A v‖) :
    ‖Ring.inverse A‖ ≤ M := by
  apply opNorm_le_bound _ hM
  intro v
  have hright : A (Ring.inverse A v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel A hA) v
  simpa only [hright] using hbound (Ring.inverse A v)

variable [CompleteSpace E]

private theorem isUnit_of_neumann_step {A B : E →L[ℝ] E} {M : ℝ}
    (hA : IsUnit A) (hM : 0 ≤ M) (hbound : ∀ v, ‖v‖ ≤ M * ‖A v‖)
    (hstep : M * ‖A - B‖ < 1) : IsUnit B := by
  have hsmall : ‖Ring.inverse A * (A - B)‖ < 1 := calc
    ‖Ring.inverse A * (A - B)‖ ≤ ‖Ring.inverse A‖ * ‖A - B‖ := norm_mul_le _ _
    _ ≤ M * ‖A - B‖ :=
      mul_le_mul_of_nonneg_right (norm_ringInverse_le_of_apriori hA hM hbound) (norm_nonneg _)
    _ < 1 := hstep
  have hneumann : IsUnit (1 - Ring.inverse A * (A - B)) := (Units.oneSub _ hsmall).isUnit
  have heq : A * (1 - Ring.inverse A * (A - B)) = B := by
    rw [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel A hA, one_mul, sub_sub_self]
  exact heq ▸ hA.mul hneumann

/-- A subdivision satisfying the Neumann step bound reaches every parameter on the line. -/
theorem freezingContinuationLine_isUnit_of_subdivision (S : E →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ M * ‖freezingContinuationLine S s v‖)
    {n : ℕ} (hn : M * ‖S - 1‖ < (n : ℝ)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    IsUnit (freezingContinuationLine S s) := by
  have hnpos : 0 < (n : ℝ) := (mul_nonneg hM (norm_nonneg _)).trans_lt hn
  let t (k : ℕ) : ℝ := ((k : ℝ) / (n : ℝ)) * s
  have ht (k : ℕ) (hk : k ≤ n) : t k ∈ Icc (0 : ℝ) 1 := by
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnpos.le) hs.1,
      ((mul_le_mul_of_nonneg_right ((div_le_one hnpos).mpr hkn) hs.1).trans_eq
        (one_mul s)).trans hs.2⟩
  have hstep (k : ℕ) : M * ‖freezingContinuationLine S (t k) - freezingContinuationLine S (t (k + 1))‖ < 1 := by
    have hdelta : t k - t (k + 1) = -(s / (n : ℝ)) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    rw [freezingContinuationLine_sub, hdelta, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hs.1 hnpos.le)]
    calc
      _ = (M * ‖S - 1‖ * s) / (n : ℝ) := by ring
      _ ≤ (M * ‖S - 1‖) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg hM (norm_nonneg _)) hs.2) hnpos.le
      _ < 1 := (div_lt_one hnpos).mpr hn
  have hgrid (k : ℕ) (hk : k ≤ n) : IsUnit (freezingContinuationLine S (t k)) := by
    induction k with
    | zero => simpa only [t, Nat.cast_zero, zero_div, zero_mul, freezingContinuationLine_zero] using
        (isUnit_one : IsUnit (1 : E →L[ℝ] E))
    | succ k ih =>
        have hkn : k ≤ n := (Nat.le_succ k).trans hk
        exact isUnit_of_neumann_step (ih hkn) hM (hbound _ (ht k hkn)) (hstep k)
  simpa only [t, div_self hnpos.ne', one_mul] using hgrid n le_rfl

/-- The uniform a priori estimate propagates invertibility from zero along the whole line: for a
bounded operator `S` on a real Banach space and `M ≥ 0`, if `‖v‖ ≤ M ‖((1 - s) + s S) v‖` for
all `v` and all `s` in `[0, 1]`, then `(1 - s) + s S` is invertible for every `s` in `[0, 1]`.
This is the continuation step at the end of the proof of Lemma A.2. The proof subdivides `[0, s]`
into `n > M ‖S - 1‖` equal steps and applies the Neumann series at each step
(`freezingContinuationLine_isUnit_of_subdivision`). -/
theorem freezingContinuationLine_isUnit (S : E →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ M * ‖freezingContinuationLine S s v‖)
    {s : ℝ} (hs : s ∈ Icc 0 1) : IsUnit (freezingContinuationLine S s) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M * ‖S - 1‖)
  exact freezingContinuationLine_isUnit_of_subdivision S hM hbound (n := n) hn hs

/-- Under the uniform a priori estimate with the constant `M`, the inverse of every operator of
the line, for `s` in `[0, 1]`, has norm at most `M`. The estimate itself gives the bound once
the operator is known to be invertible. -/
theorem norm_freezingContinuationLine_inverse_le (S : E →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ M * ‖freezingContinuationLine S s v‖)
    {s : ℝ} (hs : s ∈ Icc 0 1) : ‖Ring.inverse (freezingContinuationLine S s)‖ ≤ M :=
  norm_ringInverse_le_of_apriori (freezingContinuationLine_isUnit S hM hbound hs) hM (hbound s hs)

/-- The terminal operator is a bounded equivalence with inverse norm at most the a priori
constant: for a bounded operator `S` on a real Banach space and `M ≥ 0`, if
`‖v‖ ≤ M ‖((1 - s) + s S) v‖` for all `v` and all `s` in `[0, 1]`, then there is a continuous
linear equivalence equal to `S` whose inverse has norm at most `M`. With `S` the compression
`v ↦ R (B v)` this turns the estimate (A.5) into the isomorphism of Lemma A.2
(`Euler.Torus.Endpoint.FreezingSolvability`). The proof is `freezingContinuationLine_isUnit` and
`norm_freezingContinuationLine_inverse_le` at `s = 1`. -/
theorem exists_freezingContinuationEquiv (S : E →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ M * ‖freezingContinuationLine S s v‖) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = S ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ M := by
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hS : IsUnit S := by simpa using freezingContinuationLine_isUnit S hM hbound hone
  obtain ⟨u, hu⟩ := hS
  refine ⟨ContinuousLinearEquiv.ofUnit u, hu, ?_⟩
  change ‖(↑(u⁻¹) : E →L[ℝ] E)‖ ≤ M
  rw [← Ring.inverse_unit, hu]
  simpa using norm_freezingContinuationLine_inverse_le S hM hbound hone

end TorusEuler
