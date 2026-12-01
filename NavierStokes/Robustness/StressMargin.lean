/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Waves.Primary.Covariance.Bounds
import Questions.NavierStokes

/-!
# The stress of two pulses with wrong amplitudes, and the margin of the cone

## Motivation

Question `perturbation` (Hou's first question): if the force or the starting velocity is changed
a little, does the fluid still blow up? This module answers an algebraic part of it (thought
experiment `perturb`): if the two waves of a pair have wrong sizes, which stress do they
produce, when does that stress still lie in the cone of the pair, and how far can the target be
moved without leaving the cone?

## The idea

In each small box the construction has two waves. Their averaged products are the two columns
of a two-by-two matrix, and the stress that the waves produce is the combination of the columns
with the squares of the wave sizes as weights. The construction chooses the sizes so that this
combination is a given target. If each size is multiplied by `1 + e_j`, each weight is
multiplied by `(1 + e_j)²`, and the rest is linear algebra with the inverse matrix.

In the paper: in each slow box the construction of Section 7 has two pulses. The averaged
products of their radial component with their two tangential components (Section 7.3, (7.23))
are the two columns of a matrix `H` (7.27), and amplitudes `a_j` give the stress `H (a_j²)`. The
target `T` lies strictly inside the cone of the two columns, the weights `y = H⁻¹ T` are
positive, and the construction takes `a_j = √y_j`, so that the stress is `T` (Proposition 7.5,
(7.24), (7.26)).

This module computes the stress when the amplitudes are `a_j (1 + e_j)` instead, for arbitrary
real relative errors `e_j`. It is `T` plus the excess `H ((2 e_j + e_j²) y_j)`. It then states
what is true about the cone. The produced stress stays in the closed cone: its weights
`y_j (1 + e_j)²` are nonnegative (`weights_stress`). It lies in the open cone exactly when
neither amplitude vanishes. It equals the target exactly when each relative error `e_j` is `0`
or `-2`. What remains to be supplied, the target minus the produced stress, lies in the open
cone exactly when both amplitudes are too small, `(1 + e_j)² < 1`: if one amplitude is too
large, the remainder has a negative coefficient on that column and is not a combination of the
two columns with positive coefficients. And the target can be moved by any error below an
explicit multiple of the constants of `ZeroOrderBounds` without leaving the cone.

## Main results

Definitions:

* **definition** `NavierStokes.StressMargin.stress`: `stress H T e = H ((1 + e_j)² y_j)` with
  `y = SmoothCovariance.weights H T`, the stress of the two columns when the squared amplitudes
  `y_j` are multiplied by `(1 + e_j)²`.
* **definition** `NavierStokes.StressMargin.excess`: `excess H T e = H ((2 e_j + e_j²) y_j)`,
  what this stress has in excess of the target.
* **definition** `NavierStokes.StressMargin.remainder`: `remainder H T e = T - stress H T e`,
  what remains to be supplied.
* **definition** `NavierStokes.StressMargin.marginRadius`: the number
  `inverseLower · detGap · zeta / (4 entryBound)`, a radius that is sufficient for the margin of
  the cone, not the distance of the target to the boundary of the cone.

Two-by-two algebra, for every matrix `H` with nonzero determinant, every target `T` and all
real relative errors `e`:

* **general lemma** `NavierStokes.StressMargin.weights_mulVec`: the Cramer weights of `H w` are `w`.
* **general lemma** `NavierStokes.StressMargin.stress_eq_add_excess`:
  `stress H T e = T + excess H T e`.
* **general lemma** `NavierStokes.StressMargin.mulVec_sq_amplitudes`,
  `NavierStokes.StressMargin.mulVec_perturbed`: for `T` in the strict cone and
  `a = SmoothCovariance.amplitudes H T`, `H ((a_j (1 + e_j))²) = stress H T e
  = T + excess H T e`.
* **general lemma** `NavierStokes.StressMargin.weights_stress`,
  `NavierStokes.StressMargin.weights_remainder`: the Cramer weights of the stress are
  `y_j (1 + e_j)²`, those of the remainder are `y_j (1 - (1 + e_j)²)`.
* **general lemma** `NavierStokes.StressMargin.strictCone_stress_iff`: for `T` in the strict cone,
  the stress is in the strict cone if and only if `1 + e_j ≠ 0` for both `j`.
* **general lemma** `NavierStokes.StressMargin.strictCone_remainder_iff`: for `T` in the strict
  cone, the remainder is in the strict cone if and only if `(1 + e_j)² < 1` for both `j`, that is
  `-2 < e_j < 0`.
* **general lemma** `NavierStokes.StressMargin.stress_eq_iff`: for `T` in the strict cone, the
  stress equals `T` if and only if `(1 + e_j)² = 1` for both `j`.

The margin, for every matrix `H` and all targets:

* **general lemma** `NavierStokes.StressMargin.weights_add`: the Cramer weights are additive in the
  target.
* **general lemma** `NavierStokes.StressMargin.abs_weights_le`: if `detGap ≤ |det (R H)|`,
  `|R H_ij| ≤ entryBound` and `|Δ_i| ≤ m`, with `R > 0` and `detGap > 0`, then
  `|weights H Δ j| ≤ 2 R entryBound m / detGap`. With `R = √S` this is the bound
  `‖H⁻¹‖ ≤ C √S` of (7.29), with the constant `2 entryBound / detGap`.
* **general lemma** `NavierStokes.PrimaryCovarianceBounds.ZeroOrderBounds.weights_add_ge`,
  `NavierStokes.PrimaryCovarianceBounds.ZeroOrderBounds.strictCone_add`: under
  `ZeroOrderBounds R detGap entryBound inverseLower zeta H T` with `R > 0`, `detGap > 0` and
  `entryBound > 0`, and `|Δ_i| ≤ marginRadius …`, every weight of `T + Δ` is at least
  `inverseLower · R · zeta / 2`; so `T + Δ` is in the strict cone when also `inverseLower` and
  `zeta` are positive.

The averages of the library, for every pulse pair `P : PartitionedCovariance.PairData sys U`:

* **family** `NavierStokes.PartitionedCovariance.PairData.diagonal_pair_outer`: for `ε ≥ 0` and a
  target with weights `y_j ≥ 0`, with an outer factor `o j` for member `j`, the double averages
  of the radial wave times the `i`-th tangent wave, summed over the two members, are
  `ε η² ∑_j H_ij (o j)² y_j`.
* **family** `NavierStokes.PartitionedCovariance.PairData.diagonal_pair_perturbed`: for `ε ≥ 0`
  and a target `T` in the strict cone, with the outer factors `outer (1 + e_j)` the sum is
  `outer² ε η² (T_i + excess_i)`.

## Relations

* Uses the covariance algebra of the default library: `SmoothCovariance.weights`,
  `SmoothCovariance.amplitudes`, `SmoothCovariance.StrictCone`, `SmoothCovariance.reconstruct`,
  the bounds `PrimaryCovarianceBounds.ZeroOrderBounds` and the averages
  `PartitionedCovariance.PairData.diagonal_covariance`.
* Inside the module: `mulVec_perturbed` is `mulVec_sq_amplitudes` followed by
  `stress_eq_add_excess`. `strictCone_stress_iff` follows from `weights_stress`,
  `strictCone_remainder_iff` from `weights_remainder`, and `stress_eq_iff` from `weights_mulVec`.
  `ZeroOrderBounds.strictCone_add` is a corollary of `ZeroOrderBounds.weights_add_ge`, which
  follows from `abs_weights_le` and `weights_add`. `PairData.diagonal_pair_perturbed` is a
  corollary of `PairData.diagonal_pair_outer` and `stress_eq_add_excess`.
* `PairData.diagonal_pair_perturbed` generalizes
  `NavierStokes.PartitionedCovariance.PairData.diagonal_pair_reconstruct` of the library, which
  is its case `e = 0`. The link is not stated as a theorem: the two have separate proofs.
* No other module of the library imports this one.

## What stays open

* These are identities for the averaged products of the tangent pre-waves of one pair at one slow
  point, (7.23) to (7.27) of the paper. The curl corrections that make the waves divergence free
  (Lemma 7.7) and the products of different labels are not part of them.
* The produced stress is in the open cone unless an amplitude vanishes, so the cone is not what
  a wrong amplitude violates. No statement here says that a small error is harmless: every error
  with `(1 + e_j)² ≠ 1` changes the stress, and whether anything compensates the change is not
  addressed.
* The error `e_j` is one number for each member of the pair: the radial and the tangential part
  of the pulse, at all slot times and on the whole rectangle, are multiplied by the same factor
  `1 + e_j`. An error that depends on the slot time, or that changes the ratio of the tangential
  to the radial part, changes the column of `H` itself and is not covered. A wrong growth rate
  is such an error, so no statement here identifies `1 + e_j` with a ratio of two solutions of
  the amplitude equation.
* It is not proved that a wrong stress cannot be corrected, and the construction does correct
  stresses. A change of the amplitudes by `δa_j` adds to the
  stress the cross term `2 H (a_j δa_j)` with the present pulses and the square `H (δa_j²)`.
  The cross term has either sign, and it is how the construction supplies a target of either
  sign later (Proposition 7.6, (7.31) to (7.34);
  `SignedCovariance.cross_reconstruct_component`). `strictCone_remainder_iff` is a statement
  about the cone of the two columns only.
* The margin theorem moves the target with the matrix `H` fixed. It does not say that the
  construction can be carried out for the moved target.
* Nothing here is about a solution of the Navier–Stokes equations with a fixed force, about
  perturbed data, or about stability. How an amplitude error arises from a perturbation of a seed
  is the subject of the amplitude equation, not of this file.
* The constants `detGap`, `entryBound`, `inverseLower` of `ZeroOrderBounds` exist for the
  constructed pairs by compactness (`PrimaryTargetBounds.exists_constructed_bounds`) and are not
  numbers; `zeta` is the weight of the active annulus and vanishes at its edges, so the radius
  `marginRadius` is not uniform up to the edges.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.3: the averaged products (7.23), the columns (7.27), Proposition 7.5
  with the amplitudes (7.24), the lower bound (7.25) of the weights, the identity (7.26) and the
  bounds (7.29) of the determinant, the inverse and the weights; the cone condition (7.1);
  Proposition 7.6 with (7.31) to (7.34): corrections of the stress of either sign.
-/

noncomputable section

namespace NavierStokes.StressMargin

open NavierStokes.SmoothCovariance (weights amplitudes StrictCone cramerNumerator)

/-! ## The weights of a combination of the two columns -/

/-- For a matrix `H` with nonzero determinant, the Cramer weights of `H w` are `w`.

Why it matters: the coefficients of a combination of the two columns are its Cramer weights, so
the cone can be read off the weights.
Proof idea: the Cramer weights are the product with the inverse matrix. -/
theorem weights_mulVec {H : Mat2} (hdet : H.det ≠ 0) (w : Vec2) :
    weights H (H.mulVec w) = w := by
  rw [← SmoothCovariance.inverse_formula H _ hdet, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- The Cramer weights are additive in the target, for every matrix `H`.

Why it matters: a change of the target changes the weights by the weights of the change.
Proof idea: the Cramer numerators are linear in the target. -/
theorem weights_add (H : Mat2) (T Δ : Vec2) :
    weights H (T + Δ) = weights H T + weights H Δ := by
  have hc : ∀ j, cramerNumerator H (T + Δ) j =
      cramerNumerator H T j + cramerNumerator H Δ j := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · change (T 0 + Δ 0) * H 1 1 - H 0 1 * (T 1 + Δ 1) =
        T 0 * H 1 1 - H 0 1 * T 1 + (Δ 0 * H 1 1 - H 0 1 * Δ 1)
      ring
    · change H 0 0 * (T 1 + Δ 1) - (T 0 + Δ 0) * H 1 0 =
        H 0 0 * T 1 - T 0 * H 1 0 + (H 0 0 * Δ 1 - Δ 0 * H 1 0)
      ring
  funext j
  change cramerNumerator H (T + Δ) j / H.det =
    cramerNumerator H T j / H.det + cramerNumerator H Δ j / H.det
  rw [hc, add_div]

/-! ## The stress of perturbed amplitudes -/

/-- The stress of the two columns of `H` when the squared amplitudes `y_j = weights H T j` are
multiplied by `(1 + e_j)²`: the vector `H ((1 + e_j)² y_j)`. -/
def stress (H : Mat2) (T e : Vec2) : Vec2 :=
  H.mulVec fun j ↦ (1 + e j) ^ 2 * weights H T j

/-- The excess of `stress H T e` over the target: the vector `H ((2 e_j + e_j²) y_j)` with
`y = weights H T`. -/
def excess (H : Mat2) (T e : Vec2) : Vec2 :=
  H.mulVec fun j ↦ (2 * e j + e j ^ 2) * weights H T j

/-- **The stress of perturbed amplitudes.** For a matrix `H` with nonzero determinant, every
target `T` and all relative errors `e`, `stress H T e = T + excess H T e`.

Why it matters: it writes the stress of wrong amplitudes as the target plus an explicit excess.
Proof idea: `(1 + e_j)² y_j = y_j + (2 e_j + e_j²) y_j`, the linearity of `H`, and `H y = T`. -/
theorem stress_eq_add_excess {H : Mat2} (hdet : H.det ≠ 0) (T e : Vec2) :
    stress H T e = T + excess H T e := by
  have hsplit : (fun j ↦ (1 + e j) ^ 2 * weights H T j) =
      weights H T + fun j ↦ (2 * e j + e j ^ 2) * weights H T j := by
    funext j
    change (1 + e j) ^ 2 * weights H T j =
      weights H T j + (2 * e j + e j ^ 2) * weights H T j
    ring
  calc stress H T e
      = H.mulVec (weights H T + fun j ↦ (2 * e j + e j ^ 2) * weights H T j) :=
        congrArg H.mulVec hsplit
    _ = H.mulVec (weights H T) + excess H T e := Matrix.mulVec_add _ _ _
    _ = T + excess H T e := by rw [SmoothCovariance.reconstruct H T hdet]

/-- On the strict cone the squared amplitude is the weight. -/
theorem amplitudes_sq {H : Mat2} {T : Vec2} (h : StrictCone H T) (j : Fin 2) :
    amplitudes H T j ^ 2 = weights H T j :=
  Real.sq_sqrt (h.weights_pos j).le

/-- For a target `T` in the strict cone of `H`, the squares of the amplitudes
`a_j (1 + e_j)`, with `a = SmoothCovariance.amplitudes H T`, give the stress `stress H T e`.

Why it matters: it identifies `stress H T e` with the stress of the amplitudes `a_j (1 + e_j)`.
Proof idea: on the strict cone `a_j² = y_j` (`amplitudes_sq`). -/
theorem mulVec_sq_amplitudes {H : Mat2} {T : Vec2} (h : StrictCone H T) (e : Vec2) :
    H.mulVec (fun j ↦ (amplitudes H T j * (1 + e j)) ^ 2) = stress H T e :=
  congrArg H.mulVec (funext fun j ↦ (mul_pow _ _ 2).trans
    ((congrArg (fun x : ℝ ↦ x * (1 + e j) ^ 2) (amplitudes_sq h j)).trans (mul_comm _ _)))

/-- **The stress of two pulses with wrong amplitudes.** For a target `T` in the strict cone of
`H`, the squares of the amplitudes `a_j (1 + e_j)` give the stress `T + excess H T e`, that is
`T + H ((2 e_j + e_j²) y_j)` with `y = weights H T`. The statement is for every matrix `H`,
every target in its strict cone and all real relative errors `e`.

Why it matters: a wrong amplitude changes the stress by an explicit excess that is linear in
the numbers `2 e_j + e_j²`. This is an identity for the matrix of one pair, not a statement
about the perturbed fluid.
Proof idea: `mulVec_sq_amplitudes`, then `stress_eq_add_excess`. -/
@[answers perturbation : lemma]
theorem mulVec_perturbed {H : Mat2} {T : Vec2} (h : StrictCone H T) (e : Vec2) :
    H.mulVec (fun j ↦ (amplitudes H T j * (1 + e j)) ^ 2) = T + excess H T e :=
  (mulVec_sq_amplitudes h e).trans (stress_eq_add_excess h.det_ne_zero T e)

/-- The Cramer weights of the stress of perturbed amplitudes are `y_j (1 + e_j)²`, for every
matrix `H` with nonzero determinant.

Why it matters: for a target in the cone these weights are never negative, so the produced
stress stays in the closed cone.
Proof idea: `weights_mulVec`. -/
theorem weights_stress {H : Mat2} (hdet : H.det ≠ 0) (T e : Vec2) (j : Fin 2) :
    weights H (stress H T e) j = weights H T j * (1 + e j) ^ 2 :=
  (congrFun (weights_mulVec hdet fun j ↦ (1 + e j) ^ 2 * weights H T j) j).trans
    (mul_comm _ _)

/-- **The produced stress stays in the cone.** For a target `T` in the strict cone of `H`, the
stress of the amplitudes `a_j (1 + e_j)` lies in the strict cone if and only if neither
amplitude vanishes, that is `1 + e_j ≠ 0` for both `j`.

Why it matters: the cone is not what a wrong amplitude violates. The produced stress leaves
the open cone only when a pulse is absent.
Proof idea: the strict cone is the positivity of both Cramer weights, and the weights of the
stress are `y_j (1 + e_j)²` with `y_j > 0` (`weights_stress`). -/
@[answers perturbation : lemma]
theorem strictCone_stress_iff {H : Mat2} {T : Vec2} (h : StrictCone H T) (e : Vec2) :
    StrictCone H (stress H T e) ↔ ∀ j, 1 + e j ≠ 0 := by
  have hj (j : Fin 2) : 0 < weights H (stress H T e) j ↔ 1 + e j ≠ 0 := by
    rw [weights_stress h.det_ne_zero]
    have hw := h.weights_pos j
    constructor
    · intro hpos hz
      have h0 : weights H T j * (1 + e j) ^ 2 = 0 := by rw [hz]; ring
      linarith
    · intro hne
      exact mul_pos hw (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)))
  rw [← SmoothCovariance.weights_pos_iff]
  exact forall_congr' hj

/-- What remains to be supplied when the amplitudes are `a_j (1 + e_j)`: the target minus the
stress that these amplitudes produce. -/
def remainder (H : Mat2) (T e : Vec2) : Vec2 :=
  T - stress H T e

/-- The Cramer weights of the remainder are `y_j (1 - (1 + e_j)²)`, for every matrix `H` with
nonzero determinant.

Why it matters: their signs decide whether the remainder is a combination of the two columns
with positive coefficients (`strictCone_remainder_iff`).
Proof idea: `T = H y`, the linearity of `H`, and `weights_mulVec`. -/
theorem weights_remainder {H : Mat2} (hdet : H.det ≠ 0) (T e : Vec2) (j : Fin 2) :
    weights H (remainder H T e) j = weights H T j * (1 - (1 + e j) ^ 2) := by
  have hfun : (fun j ↦ (1 - (1 + e j) ^ 2) * weights H T j) =
      weights H T - fun j ↦ (1 + e j) ^ 2 * weights H T j := by
    funext j
    change (1 - (1 + e j) ^ 2) * weights H T j =
      weights H T j - (1 + e j) ^ 2 * weights H T j
    ring
  have hrem : remainder H T e = H.mulVec fun j ↦ (1 - (1 + e j) ^ 2) * weights H T j :=
    calc remainder H T e = H.mulVec (weights H T) - stress H T e :=
          congrArg (fun x : Vec2 ↦ x - stress H T e)
            (SmoothCovariance.reconstruct H T hdet).symm
      _ = H.mulVec (weights H T - fun j ↦ (1 + e j) ^ 2 * weights H T j) :=
          (Matrix.mulVec_sub _ _ _).symm
      _ = H.mulVec fun j ↦ (1 - (1 + e j) ^ 2) * weights H T j :=
          (congrArg H.mulVec hfun).symm
  exact (congrFun ((congrArg (weights H) hrem).trans (weights_mulVec hdet _)) j).trans
    (mul_comm _ _)

/-- **The remainder is in the cone only when both amplitudes are too small.** For a target `T`
in the strict cone of `H`, what remains to be supplied lies in the strict cone if and only if
`(1 + e_j)² < 1` for both `j`. If one amplitude is too large, the remainder has a negative
coefficient on that column, so no combination of the two columns with positive coefficients is
equal to it (the coefficients of a combination are its Cramer weights, `weights_mulVec`). This
is a statement about the cone of the two columns. It
does not say that the error cannot be corrected: a change of the amplitudes has a cross term
with the present pulses, and that term has either sign ((7.31) to (7.34) of the paper,
`SignedCovariance.cross_reconstruct_component`).

Proof idea: the weights of the remainder are `y_j (1 - (1 + e_j)²)` with `y_j > 0`
(`weights_remainder`). -/
theorem strictCone_remainder_iff {H : Mat2} {T : Vec2} (h : StrictCone H T) (e : Vec2) :
    StrictCone H (remainder H T e) ↔ ∀ j, (1 + e j) ^ 2 < 1 := by
  rw [← SmoothCovariance.weights_pos_iff]
  refine forall_congr' fun j ↦ ?_
  rw [weights_remainder h.det_ne_zero]
  have hw := h.weights_pos j
  constructor
  · intro hpos
    by_contra hge
    have h1 : 1 - (1 + e j) ^ 2 ≤ 0 := by linarith [not_lt.mp hge]
    nlinarith [mul_nonneg hw.le (neg_nonneg.mpr h1)]
  · intro hlt
    exact mul_pos hw (by linarith)

/-- **Exact matching.** For a target `T` in the strict cone of `H`, the stress of the amplitudes
`a_j (1 + e_j)` is the target if and only if `(1 + e_j)² = 1` for both `j`, that is if each
relative error `e_j` is `0` or `-2`.

Why it matters: every other relative error changes the stress. Whether anything in the flow
compensates the change is not addressed.
Proof idea: the Cramer weights determine the stress (`weights_mulVec`), and those of the stress
are `(1 + e_j)² y_j` with `y_j > 0`. -/
@[answers perturbation : lemma]
theorem stress_eq_iff {H : Mat2} {T : Vec2} (h : StrictCone H T) (e : Vec2) :
    stress H T e = T ↔ ∀ j, (1 + e j) ^ 2 = 1 := by
  constructor
  · intro hs j
    have hv : weights H (stress H T e) = fun j ↦ (1 + e j) ^ 2 * weights H T j :=
      weights_mulVec h.det_ne_zero fun j ↦ (1 + e j) ^ 2 * weights H T j
    have hw : (1 + e j) ^ 2 * weights H T j = weights H T j :=
      (congrFun hv j).symm.trans (congrFun (congrArg (weights H) hs) j)
    have h0 : ((1 + e j) ^ 2 - 1) * weights H T j = 0 := by
      rw [sub_mul, one_mul, hw, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 (h.weights_pos j).ne'
  · intro he
    have hfun : (fun j ↦ (1 + e j) ^ 2 * weights H T j) = weights H T :=
      funext fun j ↦ (congrArg (fun x : ℝ ↦ x * weights H T j) (he j)).trans (one_mul _)
    exact (congrArg H.mulVec hfun).trans (SmoothCovariance.reconstruct H T h.det_ne_zero)

/-! ## The margin of the cone -/

/-- A difference of two products of a factor of size at most `m` with a factor of size at most
`eb / R`. -/
private theorem abs_cross_le {x₁ x₂ y₁ y₂ eb m R : ℝ} (h₁ : |x₁| ≤ m) (h₂ : |x₂| ≤ m)
    (g₁ : |y₁| * R ≤ eb) (g₂ : |y₂| * R ≤ eb) (hR : 0 ≤ R) (hm : 0 ≤ m) (he : 0 ≤ eb) :
    |x₁ * y₁ - y₂ * x₂| * R ≤ 2 * eb * m := by
  have h : |x₁ * y₁ - y₂ * x₂| ≤ |x₁| * |y₁| + |y₂| * |x₂| := by
    rw [← abs_mul, ← abs_mul]
    exact abs_sub _ _
  have k₁ : |x₁| * (|y₁| * R) ≤ m * eb :=
    mul_le_mul h₁ g₁ (mul_nonneg (abs_nonneg _) hR) hm
  have k₂ : |y₂| * R * |x₂| ≤ eb * m := mul_le_mul g₂ h₂ (abs_nonneg _) he
  nlinarith [mul_le_mul_of_nonneg_right h hR]

/-- **The inverse of a pair matrix in the sup norm.** Let `R > 0`, `detGap > 0`,
`detGap ≤ |det (R H)|` and `|R H i j| ≤ entryBound` for all entries. If both entries of `Δ` have
absolute value at most `m`, then both Cramer weights of `Δ` have absolute value at most
`2 R entryBound m / detGap`.

Why it matters: with `R = √S` it is the bound `‖H⁻¹‖ ≤ C √S` of (7.29) with its constant, the
input of the margin of the cone.
Proof idea: Cramer's rule. Each numerator is a difference of two products of an entry of `Δ`
and an entry of `H`, and the determinant of `R H` is `R² det H`. -/
theorem abs_weights_le {R detGap entryBound m : ℝ} {H : Mat2} {Δ : Vec2} (hR : 0 < R)
    (hd : 0 < detGap) (hdet : detGap ≤ |(PrimaryPulseBounds.normalizedMatrix R H).det|)
    (hent : ∀ i j, |R * H i j| ≤ entryBound) (hΔ : ∀ i, |Δ i| ≤ m) (j : Fin 2) :
    |weights H Δ j| ≤ 2 * R * entryBound * m / detGap := by
  have hH (i k : Fin 2) : |H i k| * R ≤ entryBound := by
    have h := hent i k
    rwa [abs_mul, abs_of_pos hR, mul_comm] at h
  have hm : 0 ≤ m := (abs_nonneg _).trans (hΔ 0)
  have he : 0 ≤ entryBound := (abs_nonneg _).trans (hent 0 0)
  have hnum : ∀ k, |cramerNumerator H Δ k| * R ≤ 2 * entryBound * m := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · change |Δ 0 * H 1 1 - H 0 1 * Δ 1| * R ≤ 2 * entryBound * m
      exact abs_cross_le (hΔ 0) (hΔ 1) (hH 1 1) (hH 0 1) hR.le hm he
    · change |H 0 0 * Δ 1 - Δ 0 * H 1 0| * R ≤ 2 * entryBound * m
      rw [mul_comm (H 0 0), mul_comm (Δ 0)]
      exact abs_cross_le (hΔ 1) (hΔ 0) (hH 0 0) (hH 1 0) hR.le hm he
  have hdetR : detGap ≤ R ^ 2 * |H.det| := by
    have h := hdet
    rwa [PrimaryPulseBounds.normalizedMatrix_det, abs_mul, abs_of_pos (pow_pos hR 2)] at h
  have hdetpos : 0 < |H.det| := by
    by_contra hneg
    have h0 : |H.det| = 0 := le_antisymm (not_lt.mp hneg) (abs_nonneg _)
    rw [h0, mul_zero] at hdetR
    exact absurd hdetR (not_le.mpr hd)
  have hw : |weights H Δ j| * |H.det| = |cramerNumerator H Δ j| := by
    have hj : weights H Δ j = cramerNumerator H Δ j / H.det := rfl
    rw [hj, abs_div, div_mul_cancel₀ _ hdetpos.ne']
  rw [le_div_iff₀ hd]
  calc |weights H Δ j| * detGap ≤ |weights H Δ j| * (R ^ 2 * |H.det|) :=
        mul_le_mul_of_nonneg_left hdetR (abs_nonneg _)
    _ = |cramerNumerator H Δ j| * R * R := by rw [← hw]; ring
    _ ≤ 2 * entryBound * m * R := mul_le_mul_of_nonneg_right (hnum j) hR.le
    _ = 2 * R * entryBound * m := by ring

/-- A radius that is sufficient for the cone margin, in the constants of
`PrimaryCovarianceBounds.ZeroOrderBounds`: `inverseLower · detGap · zeta / (4 entryBound)`. It
is not the distance of the target to the boundary of the cone. -/
def marginRadius (detGap entryBound inverseLower zeta : ℝ) : ℝ :=
  inverseLower * detGap * zeta / (4 * entryBound)

end NavierStokes.StressMargin

namespace NavierStokes.PrimaryCovarianceBounds

open NavierStokes.StressMargin

/-- **The margin of the cone.** Let `H`, `T` satisfy
`ZeroOrderBounds R detGap entryBound inverseLower zeta H T` with `R > 0`, `detGap > 0` and
`entryBound > 0`. For every stress error `Δ` whose two entries have absolute value at most
`marginRadius detGap entryBound inverseLower zeta`, both Cramer weights of `T + Δ` are at least
`inverseLower · R · zeta / 2`: half of the lower bound of the weights of `T`.

Why it matters: it is the margin in numbers: the weights stay above half of their lower bound.
Proof idea: `weights_add`, the lower bound of the weights of `T`, and `abs_weights_le` for the
weights of `Δ`. -/
theorem ZeroOrderBounds.weights_add_ge {R detGap entryBound inverseLower zeta : ℝ}
    {H : Mat2} {T Δ : Vec2} (h : ZeroOrderBounds R detGap entryBound inverseLower zeta H T)
    (hR : 0 < R) (hd : 0 < detGap) (he : 0 < entryBound)
    (hΔ : ∀ i, |Δ i| ≤ marginRadius detGap entryBound inverseLower zeta) (j : Fin 2) :
    inverseLower * R * zeta / 2 ≤ SmoothCovariance.weights H (T + Δ) j := by
  have hb := abs_weights_le hR hd h.determinant h.entries hΔ j
  have hval : 2 * R * entryBound * marginRadius detGap entryBound inverseLower zeta / detGap =
      inverseLower * R * zeta / 2 := by
    rw [div_eq_iff hd.ne', marginRadius]
    have h4 : inverseLower * detGap * zeta / (4 * entryBound) * (4 * entryBound) =
        inverseLower * detGap * zeta :=
      div_mul_cancel₀ _ (mul_pos (by norm_num) he).ne'
    linear_combination (R / 2) * h4
  rw [hval] at hb
  have hlow := (abs_le.mp hb).1
  have hT := h.weights j
  rw [weights_add, Pi.add_apply]
  linarith

/-- **The target can be moved inside the cone.** Under the hypotheses of
`ZeroOrderBounds.weights_add_ge`, if moreover `inverseLower > 0` and `zeta > 0`, then `T + Δ`
lies in the strict cone of `H`. In full: `H`, `T` satisfy
`ZeroOrderBounds R detGap entryBound inverseLower zeta H T` with all five constants positive,
and each coordinate of `Δ` is at most `inverseLower · detGap · zeta / (4 entryBound)` in
absolute value.

Why it matters: a small change of the target, with the matrix fixed, keeps the target in the
strict cone, with an explicit radius. It does not say that the construction can be carried out
for the moved target.
Proof idea: both weights of `T + Δ` are at least `inverseLower · R · zeta / 2 > 0`
(`ZeroOrderBounds.weights_add_ge`). -/
@[answers perturbation : lemma]
theorem ZeroOrderBounds.strictCone_add {R detGap entryBound inverseLower zeta : ℝ}
    {H : Mat2} {T Δ : Vec2} (h : ZeroOrderBounds R detGap entryBound inverseLower zeta H T)
    (hR : 0 < R) (hd : 0 < detGap) (he : 0 < entryBound) (ha : 0 < inverseLower)
    (hz : 0 < zeta)
    (hΔ : ∀ i, |Δ i| ≤ marginRadius detGap entryBound inverseLower zeta) :
    SmoothCovariance.StrictCone H (T + Δ) :=
  (SmoothCovariance.weights_pos_iff H (T + Δ)).mp fun j ↦
    (div_pos (mul_pos (mul_pos ha hR) hz) two_pos).trans_le
      (h.weights_add_ge hR hd he hΔ j)

end NavierStokes.PrimaryCovarianceBounds

namespace NavierStokes.PartitionedCovariance

open NavierStokes.StressMargin

/-! ## The averages of a pulse pair -/

/-- **The stress of a pair with a factor on each member.** Let `P` be a pulse pair with matrix
`H`, `ε ≥ 0`, and `T` a target whose Cramer weights `y_j` are nonnegative. With the outer factor
`o j` on member `j`, the double averages of the radial wave times the `i`-th tangent wave,
summed over the two members, are `ε η² ∑_j H i j (o j)² y_j`, where `η` is the mask of the
label.

Why it matters: it gives the stress of the pair for arbitrary factors on its two members.
Proof idea: `PairData.diagonal_covariance` for each member; the square of the amplitude of
member `j` is `ε y_j η²`. -/
theorem PairData.diagonal_pair_outer {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (o : Fin 2 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {T : Vec2}
    (hw : ∀ j, 0 ≤ SmoothCovariance.weights P.matrix T j)
    (q : ℝ) (x : SlotColoring.Position) (i : Fin 2) :
    (∑ j : Fin 2, doubleAverage (fun Y θ ↦ P.radialWave hdet (o j) ε T q x j Y θ *
      P.tangentWave hdet (o j) ε T q x j i Y θ)) =
      ε * mask D U q x ^ 2 *
        ∑ j : Fin 2, P.matrix i j * (o j ^ 2 * SmoothCovariance.weights P.matrix T j) := by
  have hterm (j : Fin 2) : doubleAverage (fun Y θ ↦ P.radialWave hdet (o j) ε T q x j Y θ *
      P.tangentWave hdet (o j) ε T q x j i Y θ) =
      ε * mask D U q x ^ 2 *
        (P.matrix i j * (o j ^ 2 * SmoothCovariance.weights P.matrix T j)) := by
    have hamp : amplitude ε (mask D U q x) P.matrix T j ^ 2 =
        ε * SmoothCovariance.weights P.matrix T j * mask D U q x ^ 2 := by
      change (Real.sqrt ε * Real.sqrt (SmoothCovariance.weights P.matrix T j) *
        mask D U q x) ^ 2 = _
      rw [mul_pow, mul_pow, Real.sq_sqrt hε, Real.sq_sqrt (hw j)]
    rw [P.diagonal_covariance, mul_pow, hamp]
    ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hterm 0, hterm 1]
  ring

/-- **The stress of a pair with wrong amplitudes.** Let `P` be a pulse pair with matrix `H`,
`ε ≥ 0`, and `T` a target in the strict cone of `H`. With the outer factor `outer (1 + e_j)` on
member `j`, that is with the amplitude of member `j` multiplied by `1 + e_j`, the double averages
of the radial wave times the `i`-th tangent wave, summed over the two members, are
`outer² ε η² (T i + excess H T e i)`. For `e = 0` this is `PairData.diagonal_pair_reconstruct`.

Why it matters: this is the identity of the module for the averaged products of the waves of
the library, not only for the matrix of the pair.
Proof idea: `PairData.diagonal_pair_outer` with the factors `outer (1 + e_j)`, and
`stress_eq_add_excess`. -/
theorem PairData.diagonal_pair_perturbed {D h : ℝ} {vr vt : Plane}
    {sys : SlotSystem D h vr vt} {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer : ℝ) (e : Vec2) {ε : ℝ} (hε : 0 ≤ ε)
    {T : Vec2} (hcone : SmoothCovariance.StrictCone P.matrix T)
    (q : ℝ) (x : SlotColoring.Position) (i : Fin 2) :
    (∑ j : Fin 2, doubleAverage (fun Y θ ↦
      P.radialWave hdet (outer * (1 + e j)) ε T q x j Y θ *
        P.tangentWave hdet (outer * (1 + e j)) ε T q x j i Y θ)) =
      outer ^ 2 * ε * mask D U q x ^ 2 * (T i + excess P.matrix T e i) := by
  refine (P.diagonal_pair_outer hdet (fun j ↦ outer * (1 + e j)) hε
    (fun j ↦ (hcone.weights_pos j).le) q x i).trans ?_
  have hs : T i + excess P.matrix T e i =
      ∑ j : Fin 2, P.matrix i j * ((1 + e j) ^ 2 * SmoothCovariance.weights P.matrix T j) :=
    (congrFun (stress_eq_add_excess hcone.det_ne_zero T e) i).symm
  rw [hs]
  simp only [Fin.sum_univ_two]
  ring

end NavierStokes.PartitionedCovariance
