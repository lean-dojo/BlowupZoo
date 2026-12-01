/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadial
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramRemainder

/-!
# Derivative bounds of the radial function of a cross pair, from bounds of the field factors

## Motivation

The radial rule for the cross matrix `X` of the pairings of `Q ψ̄_a` with the odd inverse fields
`Φ_b` (Hou, Wang and Yang, arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46, for
`Θ_s^v ≤ 33.6`) needs bounds of the derivatives of orders `64` and `1` of the radial function
`Forcing.crossRadialFun` on `[0, 32]`. The radial function is a finite sum of products of two
smooth factors and a constant. Which bound of its derivatives follows from bounds of the
derivatives of the factors?

## The idea

A term of the radial function is `r` times a radial factor of `Q ψ`, times a radial factor of a
column of the stored field, times an angular integral that does not depend on `r`. The first
factor has a bound of exponential type on `[0, 32]`: `r` has the bounds `32 (1/32)^k`, the
radial factor of `Q ψ` the bounds `|w| |q| a (ρ + (2m+2) π / 64)^k` of
`Expansion.iteratedDerivBoundOn_gramRadialTerm`, and rates add in a product. By the Leibniz
rule the bounds of a product are the binomial convolution of the bounds of the factors, and
bounds add along finite sums. So bounds `bF i l'` of the derivatives of the radial factors of
the columns of the field give a bound of every derivative of the radial function.

## Main results

* `Expansion.iteratedDerivBoundOn_mul_gramRadialTerm` (scope: all expansions, all finite
  families of Bessel modes with weights, all terms): the bounds of `r` times a radial factor of
  `Q ψ` on `[0, 32]`.
* `Forcing.iteratedDerivBoundOn_crossRadialFun` (all expansions, families, stored odd fields,
  all sets `s`, all bounds `bG`, `bF` of the two kinds of factors on `s`): the bounds of the
  radial function, the sum over the terms of the absolute value of the angular integral times
  the binomial convolution of `bG` and `bF`, over `2^σ`.
* `Forcing.iteratedDerivBoundOn_crossRadialFun_Icc` (the same on `[0, 32]`, with the bounds of
  the first statement for `bG`): only the bounds of the field factors are left as a
  hypothesis.

## Relations

Uses PDEAtlas's `IteratedDerivBoundOn.mul`, `mul_pow`, `const_mul`, `congr`, `mono`,
`iteratedDerivBoundOn_pow` (`PDE/Analysis/Calculus/IteratedDerivBound.lean`), level 8's
`IteratedDerivBoundOn.finsetSum` (`Ball/QMatrix/RemainderBounds.lean`),
`Expansion.iteratedDerivBoundOn_gramRadialTerm` (`Exact/Forcing/GramRemainder.lean`),
`Expansion.contDiff_gramRadialTerm` (`Exact/Forcing/GramIntegral.lean`) and
`CandidateCoefficients.contDiff_columnRadialFactor`, `crossRadialFun`
(`Exact/Forcing/CrossRadial.lean`). Level 8's twin for its own data is
`Determinant.iteratedDerivBoundOn_velCrossSum` (`Determinant/VelBallRule.lean`), where the
angular pairing of `Q ψ̄_a` is kept as one function of `r`.
`Forcing.abs_iteratedDeriv_crossRadialFun_le` (`Exact/Forcing/CrossRadialSums.lean`) uses
`iteratedDerivBoundOn_crossRadialFun_Icc` with the bounds `bF` of
`Forcing.iteratedDerivBoundOn_columnRadialFactor` (`Exact/Forcing/CrossRadialField.lean`).

## What stays open

Nothing in these statements. The bounds `bF` of the radial factors of a stored odd field of
scale `22` with data rows are in `CrossRadialField.lean`, the sum over the terms up to the
order `64` in `CrossRadialSums.lean`, and the numbers `B`, `D`, `c` of the November data are
the theorem `November.cross_rule_constants_of_rows`
(`Exact/Forcing/CrossRadialConstants.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Real
open PDE.Analysis (IteratedDerivBoundOn iteratedDerivBoundOn_pow)
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.SpectralProfile.Eigenpair
open scoped ContDiff

namespace NavierStokes.Nonuniqueness.Exact.Expansion

variable {M L : ℕ} (Q : Expansion M L) {ι : Type*}

/-- **The bounds of `r` times a radial factor of `Q ψ` on `[0, 32]`**, for every expansion,
every family of Bessel modes with weights and every term `p = (m, j, a, n)` of row `i`:
`32 |w_a| |q_mn| a_aj (1/32 + ρ_a + (2m+2) π / 64)^k`. The factor `r` has the bounds
`32 (1/32)^k`, the radial factor those of `iteratedDerivBoundOn_gramRadialTerm`, and the rates
of a product add. -/
theorem iteratedDerivBoundOn_mul_gramRadialTerm (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) :
    IteratedDerivBoundOn (fun r ↦ r * Q.gramRadialTerm k l α w i p r) (Set.Icc 0 32) fun e ↦
      32 * (|w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
        basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1) *
          (1 / 32 + (basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) +
            (2 * (p.1 : ℝ) + 2) * π / 64)) ^ e := by
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hpow := iteratedDerivBoundOn_pow h32 (s := Set.Icc 0 32)
    (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 1
  have h := hpow.mul_pow (contDiff_id.pow 1) (Q.contDiff_gramRadialTerm k l α w i p)
    (Q.iteratedDerivBoundOn_gramRadialTerm k l α w i p)
  refine (h.congr (funext fun r ↦ ?_)).mono fun e ↦ le_of_eq ?_
  · change r ^ 1 * Q.gramRadialTerm k l α w i p r = r * Q.gramRadialTerm k l α w i p r
    rw [pow_one]
  · norm_num

end NavierStokes.Nonuniqueness.Exact.Expansion

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {M L M' L' : ℕ} {ι : Type*} [Fintype ι]

/-- **The derivative bounds of the radial function of a cross pair from the bounds of its
factors.** On a set `s`, let `bG i p` bound the derivatives of `r` times the radial factor of
the term `p` of row `i` of `Q ψ`, and `bF i l'` those of the radial factor of the column `l'` of
component `i` of the stored field. Then the derivative of order `n` of
`crossRadialFun Q k l α w B σ` is at most the sum over `i`, `p`, `l'` of the absolute value of
the angular integral times `∑_{j ≤ n} (n choose j) bG i p j · bF i l' (n - j)`, over `2^σ`. It
is the Leibniz rule for each term and the additivity of bounds along the three sums. -/
theorem iteratedDerivBoundOn_crossRadialFun (Q : Expansion M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (B : CandidateCoefficients M' L') (σ : ℕ) {s : Set ℝ}
    {bG : Fin 3 → Fin M × Fin 3 × ι × Fin L → ℕ → ℝ} {bF : Fin 3 → Fin L' → ℕ → ℝ}
    (hG : ∀ i p, IteratedDerivBoundOn (fun r ↦ r * Q.gramRadialTerm k l α w i p r) s (bG i p))
    (hF : ∀ i l', IteratedDerivBoundOn (B.columnRadialFactor i l') s (bF i l')) :
    IteratedDerivBoundOn (crossRadialFun Q k l α w B σ) s fun n ↦
      |(1 : ℝ) / 2 ^ σ| * ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin L',
        |∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ| *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * bG i p j * bF i l' (n - j) := by
  have hGc : ∀ (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L),
      ContDiff ℝ ∞ fun r : ℝ ↦ r * Q.gramRadialTerm k l α w i p r :=
    fun i p ↦ contDiff_id.mul (Q.contDiff_gramRadialTerm k l α w i p)
  have hc : ∀ (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (l' : Fin L'),
      ContDiff ℝ ∞ fun r : ℝ ↦
        (∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ) *
          (r * Q.gramRadialTerm k l α w i p r * B.columnRadialFactor i l' r) :=
    fun i p l' ↦ contDiff_const.mul ((hGc i p).mul (B.contDiff_columnRadialFactor i l'))
  have hterm : ∀ (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (l' : Fin L'),
      IteratedDerivBoundOn (fun r : ℝ ↦
        (∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ) *
          (r * Q.gramRadialTerm k l α w i p r * B.columnRadialFactor i l' r)) s fun n ↦
        |∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ| *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * bG i p j * bF i l' (n - j) :=
    fun i p l' ↦ ((hG i p).mul (hGc i p) (B.contDiff_columnRadialFactor i l')
      (hF i l')).const_mul _
  have hsum : IteratedDerivBoundOn (fun r : ℝ ↦
      ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin L',
        (∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ) *
          (r * Q.gramRadialTerm k l α w i p r * B.columnRadialFactor i l' r)) s fun n ↦
      ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin L',
        |∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ| *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * bG i p j * bF i l' (n - j) :=
    Ball.IteratedDerivBoundOn.finsetSum
      (fun i _ ↦ ContDiff.sum fun p _ ↦ ContDiff.sum fun l' _ ↦ hc i p l') fun i _ ↦
      Ball.IteratedDerivBoundOn.finsetSum (fun p _ ↦ ContDiff.sum fun l' _ ↦ hc i p l')
        fun p _ ↦ Ball.IteratedDerivBoundOn.finsetSum (fun l' _ ↦ hc i p l')
          fun l' _ ↦ hterm i p l'
  refine (hsum.const_mul (1 / 2 ^ σ)).congr (funext fun r ↦ ?_)
  unfold crossRadialFun
  rw [one_div, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun l' _ ↦ mul_comm _ _

/-- **The derivative bounds of the radial function on `[0, 32]` from the bounds of the field
factors.** The statement of `iteratedDerivBoundOn_crossRadialFun` on `[0, 32]` with the bounds
`32 |w_a| |q_mn| a_aj (1/32 + ρ_a + (2m+2) π / 64)^j` of
`Expansion.iteratedDerivBoundOn_mul_gramRadialTerm` for the factors of `Q ψ`: only the bounds
`bF` of the radial factors of the columns of the stored field are a hypothesis. -/
theorem iteratedDerivBoundOn_crossRadialFun_Icc (Q : Expansion M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (B : CandidateCoefficients M' L') (σ : ℕ)
    {bF : Fin 3 → Fin L' → ℕ → ℝ}
    (hF : ∀ i l', IteratedDerivBoundOn (B.columnRadialFactor i l') (Set.Icc 0 32) (bF i l')) :
    IteratedDerivBoundOn (crossRadialFun Q k l α w B σ) (Set.Icc 0 32) fun n ↦
      |(1 : ℝ) / 2 ^ σ| * ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin L',
        |∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ| *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            (32 * (|w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
              basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1) *
                (1 / 32 + (basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) +
                  (2 * (p.1 : ℝ) + 2) * π / 64)) ^ j) * bF i l' (n - j) :=
  iteratedDerivBoundOn_crossRadialFun Q k l α w B σ
    (fun i p ↦ Q.iteratedDerivBoundOn_mul_gramRadialTerm k l α w i p) hF

end NavierStokes.Nonuniqueness.Exact.Forcing
