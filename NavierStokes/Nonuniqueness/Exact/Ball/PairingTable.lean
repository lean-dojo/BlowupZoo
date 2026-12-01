/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.MatrixProblem
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RateClass

/-!
# The entries of the matrix `A` of (6.6) for the November data

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 63-64) forms the matrix
`(A_Q)_{k,j} = ⟨ψ̃_k, Q ψ̃_j⟩_Ω` of (6.6) and solves its eigenvalue problem in floating point.
What is each entry of this matrix for the November `Q`, with an error that the kernel has
checked?

## The idea

On the raw modes the matrix is `A p q = σ_p σ_q ∫_{B(0,32)} ⟪Q ψ_p, ψ_q⟫`, where `ψ_p` is the
Bessel field of the coordinate `p` and `σ_p = ±1` is the sign of the raw mode `p` of the
authors' code relative to `ψ_p` (`-1` for the toroidal modes). The
integral is the pairing that the certificate of a sector encloses: for every two modes the
kernel has computed an integer `e` on the grid `2⁻³⁵`, and the pairing lies within an explicit
error of `2π κ_p κ_q e / 2³⁵`, with the frame weights `κ` of the two modes. So every entry of `A`
is `σ_p σ_q` times a stored value, up to the error of the certificate.

## Main results

All for one example, the November `Q` and the modes of the ball of radius `32` below the cut
`100`.

* `abs_evenMatrixQ_sub_le`: `|A p q - σ_p σ_q evenModes.value evenTileLit p q| ≤
  evenModes.error evenWeight (1 / 2 ^ 43) p q` for the `1257` even modes.
* `abs_oddMatrixQ_sub_le`: the same for the `1260` odd modes.
* `abs_evenMatrixQ_sub_le_of_rate`, `abs_oddMatrixQ_sub_le_of_rate`: the same with the remainder
  constant of the rates of the two modes in place of `2 ^ (-43)`: `2 ^ (-63)`, `2 ^ (-59)`,
  `2 ^ (-54)`, `2 ^ (-49)` when the rates `(l + α) / 32` add up to at most `4`, `6`, `8`, `10`.
* `abs_evenMatrixQ_sub_le_fine`, `abs_oddMatrixQ_sub_le_fine`: the same with the error
  `errorAt (311 / 2 ^ 48)`, whose term of the node weights is `311 / 900` of that of `error`,
  by the bound `100` of the angular integrals. The stored values are the same.
* `abs_evenMatrixQ_sub_le_class`, `abs_oddMatrixQ_sub_le_class`: the same for every pair of
  modes with no hypothesis on the pair: the remainder constant is `2 ^ (-k)` with
  `k = rateExponent` of the rate classes of the two modes, which a program computes.

## Relations

`even_certificate`, `odd_certificate` (`ExactCert/Ball/EvenTiles.lean`, `OddTiles.lean`) with
`Sector.Certificate.mem_of_rate` and `mem_of_rate_fine` enclose the pairings (`even_mem`,
`odd_mem` are the case of all pairs), `evenMatrixQ_apply`, `oddMatrixQ_apply`
(`MatrixProblem.lean`) write the entries of `A` as pairings, and
`Sector.Certificate.integral_comm` exchanges the two modes. The diagonal matrix `B` of the
energies is enclosed in `EnergyTable.lean`. Level 8's statements for its March matrix are
`evenQ_mem`, `oddQ_mem`. The rate classes are `rateClass`, `rateExponent`
(`Pairing/RatePrograms.lean`) with `evenRate_le_class`, `oddRate_le_class`
(`Pairing/RateClass.lean`), and the five budgets are `budgets_compensation` and
`budgets_compensation_rate4` to `rate10` (`ExactCert/Ball/Radial.lean`).

The pairings are computed with level 8's rule on `768` nodes in the radius, with exact angular
integrals. The paper uses the seven-point rule of Section 7.2 on `18001` nodes
(`abs_evenMatrixQ_sub_composite_le_bound` in `MatrixProblem.lean` is its remainder). The two
rules enclose the same integral, so the statement here is about the matrix of (6.6) itself.

## What stays open

Nothing about the entries. The tests (4.74), (4.75) and (4.76) on them are in
`ExactCert/Capture/`. For the printed `2.8·10⁻⁷` of (4.76) the errors `error` are too wide, also
with the constants by rate: the term `3072 · 900 / 2⁴⁸ μ_p μ_q` of the node weights remains. The
sums of (4.76) use the error `errorAt (311 / 2 ^ 48)` with the constants of the rate classes,
through `Sector.Certificate.mem_of_class` (`ExactCert/Capture/Even/Sums.lean`, `Odd/Sums.lean`),
and the diagonal of `B` from `ExactCert/BallNorms/`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing
open scoped RealInnerProductSpace

/-- The integral in an entry of the even matrix `A` is the pairing of the two modes. -/
private theorem evenIntegral_eq (p q : Fin 1257) :
    (∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪Q x (evenBasisFunction p (evenRoot p) x), evenBasisFunction q (evenRoot q) x⟫) =
      ∫ z in Metric.ball (0 : ℝ^3) 32, ⟪evenModes.basis p z, Q z (evenModes.basis q z)⟫ :=
  (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)).trans
    (Sector.Certificate.integral_comm evenModes compensation q p)

/-- The integral in an entry of the odd matrix `A` is the pairing of the two modes. -/
private theorem oddIntegral_eq (p q : Fin 1260) :
    (∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪Q x (oddBasisFunction p (oddRoot p) x), oddBasisFunction q (oddRoot q) x⟫) =
      ∫ z in Metric.ball (0 : ℝ^3) 32, ⟪oddModes.basis p z, Q z (oddModes.basis q z)⟫ :=
  (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)).trans
    (Sector.Certificate.integral_comm oddModes compensation q p)

/-- **The entries of the even matrix `A` of (6.6), by the rates of the two modes.** Let the
rates `(l + α) / 32` of the even modes `p`, `q` add up to at most `R`, and let `c` be the
remainder constant of the budgets of the November `Q` at `R`. Then the entry
`A p q = σ_p σ_q ∫_{B(0,32)} ⟪Q ψ_p, ψ_q⟫` lies within `evenModes.error evenWeight c p q` of
`σ_p σ_q` times the stored value. The constant is `2 ^ (-63)`, `2 ^ (-59)`, `2 ^ (-54)`,
`2 ^ (-49)` for `R = 4`, `6`, `8`, `10` (`budgets_compensation_rate4` and the others) and
`2 ^ (-43)` for all pairs. The proof reads the entry as a pairing and applies the certificate of
the even sector. -/
theorem abs_evenMatrixQ_sub_le_of_rate {R B c : ℝ} (hQ : Budgets compensation gNode R B c)
    (p q : Fin 1257)
    (hR : basisRadialRate 32 (evenMode p).degree (evenRoot p) +
      basisRadialRate 32 (evenMode q).degree (evenRoot q) ≤ R) :
    |evenEigenTable.matrixQ QBall p q -
        evenEigenTable.sign p * evenEigenTable.sign q * evenModes.value evenTileLit p q| ≤
      evenModes.error evenWeight c p q := by
  rw [evenMatrixQ_apply, evenIntegral_eq, ← mul_sub, abs_mul, abs_mul, abs_evenEigenTable_sign,
    abs_evenEigenTable_sign, one_mul, one_mul]
  exact even_certificate.mem_of_rate evenModes_valid hQ p q hR

/-- **The entries of the even matrix `A` of (6.6), certified.** For the November `Q` and every
two even modes `p`, `q`, the entry `A p q = σ_p σ_q ∫_{B(0,32)} ⟪Q ψ_p, ψ_q⟫` lies within
`evenModes.error evenWeight (1 / 2 ^ 43) p q` of `σ_p σ_q` times the stored value
`evenModes.value evenTileLit p q = 2π κ_p κ_q e / 2 ^ 35`, where `e` is an integer that the
kernel computed. The test (4.74) uses these numbers. For (4.76) this error is too wide;
`abs_evenMatrixQ_sub_le_fine` has the error that it needs. It is the case `R = 25 / 2` of
`abs_evenMatrixQ_sub_le_of_rate`, the bound of the rates of all pairs. -/
theorem abs_evenMatrixQ_sub_le (p q : Fin 1257) :
    |evenEigenTable.matrixQ QBall p q -
        evenEigenTable.sign p * evenEigenTable.sign q * evenModes.value evenTileLit p q| ≤
      evenModes.error evenWeight (1 / 2 ^ 43) p q := by
  have hp : basisRadialRate 32 (evenMode p).degree (evenRoot p) ≤ 25 / 4 :=
    evenModes_valid.rate_le p
  have hq : basisRadialRate 32 (evenMode q).degree (evenRoot q) ≤ 25 / 4 :=
    evenModes_valid.rate_le q
  exact abs_evenMatrixQ_sub_le_of_rate budgets_compensation p q (by linarith)

/-- **The entries of the even matrix `A` of (6.6), with the bound `100` of the angular
integrals.** Under the hypotheses of `abs_evenMatrixQ_sub_le_of_rate` the entry lies within
`evenModes.errorAt (311 / 2 ^ 48) evenWeight c p q` of `σ_p σ_q` times the same stored value.
The term of the node weights in the error is `311 / 900` of that of `evenModes.error`: it is
the largest term for the modes on which the stored eigenvectors sit, and (4.76) needs it at
this size. The proof is `Sector.Certificate.mem_of_rate_fine`. -/
theorem abs_evenMatrixQ_sub_le_fine {R B c : ℝ} (hQ : Budgets compensation gNode R B c)
    (p q : Fin 1257)
    (hR : basisRadialRate 32 (evenMode p).degree (evenRoot p) +
      basisRadialRate 32 (evenMode q).degree (evenRoot q) ≤ R) :
    |evenEigenTable.matrixQ QBall p q -
        evenEigenTable.sign p * evenEigenTable.sign q * evenModes.value evenTileLit p q| ≤
      evenModes.errorAt (311 / 2 ^ 48) evenWeight c p q := by
  rw [evenMatrixQ_apply, evenIntegral_eq, ← mul_sub, abs_mul, abs_mul, abs_evenEigenTable_sign,
    abs_evenEigenTable_sign, one_mul, one_mul]
  exact even_certificate.mem_of_rate_fine evenModes_valid hQ p q hR

/-- **The entries of the odd matrix `A` of (6.6), by the rates of the two modes**, as for the
even matrix; the mode `0` is the constant field `e_z`, with rate `1 / 32`. -/
theorem abs_oddMatrixQ_sub_le_of_rate {R B c : ℝ} (hQ : Budgets compensation gNode R B c)
    (p q : Fin 1260)
    (hR : basisRadialRate 32 (oddMode p).degree (oddRoot p) +
      basisRadialRate 32 (oddMode q).degree (oddRoot q) ≤ R) :
    |oddEigenTable.matrixQ QBall p q -
        oddEigenTable.sign p * oddEigenTable.sign q * oddModes.value oddTileLit p q| ≤
      oddModes.error oddWeight c p q := by
  rw [oddMatrixQ_apply, oddIntegral_eq, ← mul_sub, abs_mul, abs_mul, abs_oddEigenTable_sign,
    abs_oddEigenTable_sign, one_mul, one_mul]
  exact odd_certificate.mem_of_rate oddModes_valid hQ p q hR

/-- **The entries of the odd matrix `A` of (6.6), certified.** For the November `Q` and every
two odd modes `p`, `q` (the mode `0` is the constant field `e_z`), the entry
`A p q = σ_p σ_q ∫_{B(0,32)} ⟪Q ψ_p, ψ_q⟫` lies within `oddModes.error oddWeight (1 / 2 ^ 43) p q`
of `σ_p σ_q oddModes.value oddTileLit p q`. The test (4.75) uses these numbers. For (4.76)
this error is too wide; `abs_oddMatrixQ_sub_le_fine` has the error that it needs. It is the
case `R = 25 / 2` of `abs_oddMatrixQ_sub_le_of_rate`. -/
theorem abs_oddMatrixQ_sub_le (p q : Fin 1260) :
    |oddEigenTable.matrixQ QBall p q -
        oddEigenTable.sign p * oddEigenTable.sign q * oddModes.value oddTileLit p q| ≤
      oddModes.error oddWeight (1 / 2 ^ 43) p q := by
  have hp : basisRadialRate 32 (oddMode p).degree (oddRoot p) ≤ 25 / 4 :=
    oddModes_valid.rate_le p
  have hq : basisRadialRate 32 (oddMode q).degree (oddRoot q) ≤ 25 / 4 :=
    oddModes_valid.rate_le q
  exact abs_oddMatrixQ_sub_le_of_rate budgets_compensation p q (by linarith)

/-- **The entries of the even matrix `A` of (6.6), with the remainder constant of the classes of
the two modes.** For every two even modes `p`, `q` the entry lies within
`evenModes.errorAt (311 / 2 ^ 48) evenWeight (1 / 2 ^ k) p q` of `σ_p σ_q` times the stored
value, with `k = rateExponent (evenRateClass p) (evenRateClass q)`: `63`, `59`, `54`, `49` or
`43` by the rates of the two modes, which a program computes from level 8's table of the
roots. No hypothesis on the pair is left: this is the envelope of the errors of all entries.
The sums of (4.76) use the same error for the pairing without the signs, with the weight
bound `2 ^ 65` (`abs_evenPairing_sub_le_class`, `ExactCert/Capture/Even/Sums.lean`). The proof
is `Sector.Certificate.mem_of_class` with the five budgets of the November `Q`. -/
theorem abs_evenMatrixQ_sub_le_class (p q : Fin 1257) :
    |evenEigenTable.matrixQ QBall p q -
        evenEigenTable.sign p * evenEigenTable.sign q * evenModes.value evenTileLit p q| ≤
      evenModes.errorAt (311 / 2 ^ 48) evenWeight
        (1 / 2 ^ rateExponent (evenRateClass p) (evenRateClass q)) p q := by
  rw [evenMatrixQ_apply, evenIntegral_eq, ← mul_sub, abs_mul, abs_mul, abs_evenEigenTable_sign,
    abs_evenEigenTable_sign, one_mul, one_mul]
  exact even_certificate.mem_of_class evenModes_valid budgets_compensation_rate4
    budgets_compensation_rate6 budgets_compensation_rate8 budgets_compensation_rate10
    budgets_compensation (fun a ↦ evenRateClass a) evenRate_le_class p q

/-- **The entries of the odd matrix `A` of (6.6), with the bound `100` of the angular
integrals**, as for the even matrix: the error is `oddModes.errorAt (311 / 2 ^ 48)`. -/
theorem abs_oddMatrixQ_sub_le_fine {R B c : ℝ} (hQ : Budgets compensation gNode R B c)
    (p q : Fin 1260)
    (hR : basisRadialRate 32 (oddMode p).degree (oddRoot p) +
      basisRadialRate 32 (oddMode q).degree (oddRoot q) ≤ R) :
    |oddEigenTable.matrixQ QBall p q -
        oddEigenTable.sign p * oddEigenTable.sign q * oddModes.value oddTileLit p q| ≤
      oddModes.errorAt (311 / 2 ^ 48) oddWeight c p q := by
  rw [oddMatrixQ_apply, oddIntegral_eq, ← mul_sub, abs_mul, abs_mul, abs_oddEigenTable_sign,
    abs_oddEigenTable_sign, one_mul, one_mul]
  exact odd_certificate.mem_of_rate_fine oddModes_valid hQ p q hR

/-- **The entries of the odd matrix `A` of (6.6), with the remainder constant of the classes of
the two modes**, as for the even matrix: for every two odd modes the error is
`oddModes.errorAt (311 / 2 ^ 48) oddWeight (1 / 2 ^ k) p q` with
`k = rateExponent (oddRateClass p) (oddRateClass q)`. -/
theorem abs_oddMatrixQ_sub_le_class (p q : Fin 1260) :
    |oddEigenTable.matrixQ QBall p q -
        oddEigenTable.sign p * oddEigenTable.sign q * oddModes.value oddTileLit p q| ≤
      oddModes.errorAt (311 / 2 ^ 48) oddWeight
        (1 / 2 ^ rateExponent (oddRateClass p) (oddRateClass q)) p q := by
  rw [oddMatrixQ_apply, oddIntegral_eq, ← mul_sub, abs_mul, abs_mul, abs_oddEigenTable_sign,
    abs_oddEigenTable_sign, one_mul, one_mul]
  exact odd_certificate.mem_of_class oddModes_valid budgets_compensation_rate4
    budgets_compensation_rate6 budgets_compensation_rate8 budgets_compensation_rate10
    budgets_compensation (fun a ↦ oddRateClass a) oddRate_le_class p q

end NavierStokes.Nonuniqueness.Exact.November
