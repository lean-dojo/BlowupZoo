/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanGainCosts.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# The power of the parent bound in the estimate for the time derivatives of the mean

The constant of the mean gain has the form `C (1 + A (1 + B))^(q+1) G`, and it is a constant times a
power of `D` when its four factors are. `TorusEuler.terminalMeanGainPolynomial_le`: for `D ≥ 1` and
nonnegative reals, if `A ≤ A₀ D^p`, `B ≤ B₀ D^a`, `G ≤ G₀ D^(a+e) Z` and `C ≤ C₀ D^a`, then the
constant is at most `C₀ (1 + A₀ (1 + B₀))^(q+1) G₀ D^((p+a)(q+1)+2a+e) Z`. The exponent depends only
on `q` and the exponents of the inputs. `Euler.Torus.Terminal.ScheduledMeanBounds` applies it.

## Motivation

The auxiliary note on terminal smoothness calls a bound an old-parent polynomial when it is a
constant times a power of the previous frequency whose exponent depends only on the time order.
Is the constant of the mean gain, equation (2.3) of the note, of this kind? This module proves the
arithmetic that says so. It serves the auxiliary theorem on terminal smoothness, through the
induction on the time order for Lemmas 1.2 and 1.3 of the note.

## The idea

The induction on the time order for the label velocity of the mean produces a constant of the
form `C (1 + A (1 + B))^(q+1) G`: `A` bounds the inverse at a fixed time, `B` the time derivatives
of the coefficients, `G` the source, and `C` the last product with the deformation. If each of
the four is a constant times a power of one number `D ≥ 1`, so is the product, because `1 ≤ D ^ k`
lets every summand `1` be absorbed. The exponent adds up to `(p + a) (q + 1) + 2 a + e`. It
depends on the time order `q` and on the exponents of the inputs, and on nothing else.

## Main results

* **lemma** `TorusEuler.terminalMeanGainPolynomial_le`: for real numbers with `D ≥ 1` and `A`,
  `B`, `G`, `Z`, `A₀`, `B₀`, `G₀`, `C₀` nonnegative: if `A ≤ A₀ D^p`, `B ≤ B₀ D^a`,
  `G ≤ G₀ D^(a+e) Z` and `C ≤ C₀ D^a`, then
  `C (1 + A (1 + B))^(q+1) G ≤ C₀ (1 + A₀ (1 + B₀))^(q+1) G₀ D^((p+a)(q+1)+2a+e) Z`.

## Relations

The lemma uses only the order properties of the real numbers. It is used once, in
`TorusEuler.ScheduledEulerConstruction.exists_scheduledMeanTimeBounds`, on the constant of
`TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps`. There `D` is
the ninth power of the parent frequency, `Z` is the norm of the source, `p` is the exponent of the
two inverses, `a` comes from the bounds for the coefficients of the parent, and `e` is the time
order plus the exponent of the radius of the envelope.

## What stays open

Nothing of interest: this is an inequality between real numbers. The four bounds that it takes
as hypotheses are proved in `TorusEuler.ScheduledEulerConstruction.exists_scheduledMeanTimeBounds`.
The exponent is the one that the proof produces; it is not optimized.
-/

@[expose] public section

namespace TorusEuler

/-- A finite triangular estimate keeps an absolute parent power when all
input rates are polynomials and the time order is fixed. Let `D ≥ 1` and let `A`, `B`, `G`, `Z`,
`A₀`, `B₀`, `G₀`, `C₀` be nonnegative. If `A ≤ A₀ * D ^ p`, `B ≤ B₀ * D ^ a`,
`G ≤ G₀ * D ^ (a + e) * Z` and `C ≤ C₀ * D ^ a`, then `C * ((1 + A * (1 + B)) ^ (q + 1) * G)` is
at most `C₀ * ((1 + A₀ * (1 + B₀)) ^ (q + 1) * G₀)` times `D ^ ((p + a) * (q + 1) + 2 * a + e)`
times `Z`. The exponent depends on `p`, `a`, `e` and `q` only.
`ScheduledEulerConstruction.exists_scheduledMeanTimeBounds` uses this to write the constant of the
mean gain as a constant times a power of the parent frequency. The proof bounds `1 + A * (1 + B)`
by `(1 + A₀ * (1 + B₀)) * D ^ (p + a)`, using `1 ≤ D ^ k`, and multiplies the powers. -/
theorem terminalMeanGainPolynomial_le {D A B G C Z A₀ B₀ G₀ C₀ : ℝ} {p a e q : ℕ}
    (hD : 1 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (_hZ : 0 ≤ Z)
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (_hG₀ : 0 ≤ G₀) (hC₀ : 0 ≤ C₀)
    (hAs : A ≤ A₀ * D ^ p) (hBs : B ≤ B₀ * D ^ a)
    (hGs : G ≤ G₀ * D ^ (a + e) * Z) (hCs : C ≤ C₀ * D ^ a) :
    C * ((1 + A * (1 + B)) ^ (q + 1) * G) ≤
      (C₀ * ((1 + A₀ * (1 + B₀)) ^ (q + 1) * G₀)) *
        D ^ ((p + a) * (q + 1) + 2 * a + e) * Z := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hBa : 1 + B ≤ (1 + B₀) * D ^ a := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hD) hBs
  have hProd : A * (1 + B) ≤ (A₀ * (1 + B₀)) * D ^ (p + a) := by
    rw [pow_add]
    calc
      _ ≤ (A₀ * D ^ p) * ((1 + B₀) * D ^ a) :=
        mul_le_mul hAs hBa (by positivity) (by positivity)
      _ = _ := by ring
  have hR : 1 + A * (1 + B) ≤ (1 + A₀ * (1 + B₀)) * D ^ (p + a) := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hD) hProd
  calc
    _ ≤ (C₀ * D ^ a) *
        ((((1 + A₀ * (1 + B₀)) * D ^ (p + a)) ^ (q + 1)) * (G₀ * D ^ (a + e) * Z)) :=
      mul_le_mul hCs (mul_le_mul (pow_le_pow_left₀ (by positivity) hR _) hGs hG (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul]
      rw [show (p + a) * (q + 1) + 2 * a + e = a + ((p + a) * (q + 1) + (a + e)) by omega]
      rw [pow_add, pow_add]
      ring

end TorusEuler
