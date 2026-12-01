/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallTarget
public import NavierStokes.Nonuniqueness.Exact.Forcing.BallPairRule

/-!
# The Gram matrix on the ball of the fields `Q ψ̄_a + P_a` from the node family

## Motivation

`November.even_residual_le_of_tables` asks, as its hypothesis `hG`, for an enclosure of the Gram
matrix on the ball of radius `32` of the fields `P_a + Q ψ̄_a`, for (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43). The node family `ExactCert/InverseResidualBall/` gives the sums of
the pair slots over the `1280` nodes of the radial rule. How far is the number read from these
sums from the integral?

## The idea

The retained eigenfunctions are classes of `L²`; under the integral over the ball they are
replaced by their smooth functions (`psiEven_ae`), which gives the integrand
`inversePairingFun a b`. This integrand is invariant under rotations about the axis, so its
integral over the ball is `2π ∫₀^32 r² ∫₀^π (…) sin θ dθ dr`, and the radial rule of `40` panels
of `32` nodes computes the outer integral up to a remainder given by bounds of the derivatives
of orders `64` and `1` of the radial function. At a node the kernel gives the inner integral
(`sinForm_inverseBallTarget_eq`) up to the error of `inverseBall_node_cs`, and the values of
the pairs are bounded by `abs_pairValue_inverseBall_le`, which makes the rounding of the
integer node weights negligible. `Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound`
puts the three together for any integrand. The kernel has the pairs `a ≤ b`; the matrix is
symmetric, which gives the others.

## Main results

* `inversePairing a b` (one example): the integrand of `hG`, with the classes `psiEven`.
* `integral_ball_inversePairing_eq` (one example): its integral over the ball is that of
  `inversePairingFun a b`.
* `abs_sub_le_min_max_of_symm` (all symmetric families over a linear order): a bound for the
  pairs `i ≤ j` gives the bound for all pairs, at the pair `(min i j, max i j)`.
* `abs_integral_ball_inversePairing_sub_le` (one example, conditional): if the flags and the
  table tests of all `1280` nodes pass, and the integrand is invariant under the rotations and
  integrable with a smooth radial function with derivative bounds `B`, `D` and remainder
  constant `c`, then for `a ≤ b` the integral over the ball is within
  `tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
  G_bb + 2π c` of `tabGramValue 18 inverseBallOut a b`.
* `inverseBallGram`, `abs_integral_ball_sub_inverseBallGram_le` (one example, conditional): the
  statement for all pairs `(i, j)`, in the form of `hG`.

## Relations

`inverseBall_node_cs`, `abs_pairValue_inverseBall_le` (`BallNode.lean`),
`sinForm_inverseBallTarget_eq` (`BallTarget.lean`),
`Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound`, `Forcing.tabGramErrorOf`
(`Forcing/BallPairRule.lean`), `Forcing.tabGramValue` (`Forcing/GramTableRule.lean`),
`psiEven_ae` (`Forcing/NovemberFieldRows.lean`). The twin with zero tables is
`abs_integral_ball_evenQ_sub_le` with `integral_inner_qEven_eq` (`Forcing/EvenQRule.lean`,
`Candidates/FiniteRankBounds.lean`), level 8's twin `abs_integral_ball_evenTable_sub_le`
(`Profile/FiniteRank/IntermediateBallRule.lean`).

## What stays open

The hypotheses on the integrand `inversePairingFun a b` are hypotheses here: invariance under
the rotations and integrability (`BallRadial.lean`), the radial function with its smoothness
(`BallRadialFunction.lean`, `BallRadialSmooth.lean`) and the bounds `B`, `D` of its derivatives
(`BallRadialTerms.lean`, `BallRadialBudget.lean`, `BallRadialNumbers.lean`). They are proved in
the modules named; the statement without hypotheses is `inverseBall_hG`
(`ExactCert/InverseResidualBall/Bound.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (radialRule tabPairValue sinForm gramNodeU gramNodeV)
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- **A bound for the pairs `i ≤ j` of a symmetric family gives the bound for all pairs.** If
`I i j = I j i` and `|I i j - G i j| ≤ η i j` whenever `i ≤ j`, then for all `i`, `j` the number
`I i j` is within `η (min i j) (max i j)` of `G (min i j) (max i j)`. A kernel that stores the
pairs `a ≤ b` of a Gram matrix gives the whole matrix this way. -/
theorem abs_sub_le_min_max_of_symm {ι : Type*} [LinearOrder ι] {I G η : ι → ι → ℝ}
    (hI : ∀ i j, I i j = I j i) (h : ∀ i j, i ≤ j → |I i j - G i j| ≤ η i j) (i j : ι) :
    |I i j - G (min i j) (max i j)| ≤ η (min i j) (max i j) := by
  rcases le_total i j with hij | hij
  · rw [min_eq_left hij, max_eq_right hij]
    exact h i j hij
  · rw [min_eq_right hij, max_eq_left hij, hI i j]
    exact h j i hij

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing

/-- The integrand of the entry `(a, b)` of the Gram matrix on the ball of the fields
`P_c + Q ψ̄_c`, `P_c = tableField 22 (inverseTable c)`, with the retained eigenfunctions
`psiEven` as they enter (4.77). -/
def inversePairing (a b : Fin 18) (y : ℝ^3) : ℝ :=
  ⟪tableField 22 (inverseTable a) y + Q y (psiEven a y),
    tableField 22 (inverseTable b) y + Q y (psiEven b y)⟫

/-- The integrand is symmetric in the two fields. -/
theorem inversePairing_comm (a b : Fin 18) (y : ℝ^3) :
    inversePairing a b y = inversePairing b a y :=
  real_inner_comm _ _

/-- **Under the integral over the ball the retained eigenfunctions are their smooth
functions.** -/
theorem integral_ball_inversePairing_eq (a b : Fin 18) :
    ∫ y in ball (0 : ℝ^3) 32, inversePairing a b y =
      ∫ y in ball (0 : ℝ^3) 32, inversePairingFun a b y := by
  refine integral_congr_ae ?_
  filter_upwards [psiEven_ae a, psiEven_ae b] with y hya hyb
  unfold inversePairing inversePairingFun inverseYFun
  rw [hya, hyb]

/-- **The Gram entries on the ball of the fields `P_a + Q ψ̄_a` from the node family
(conditional).** Let the flag of the kernel be `1` and the test of the table sums pass at all
`1280` nodes. Let the integrand `inversePairingFun a b` be invariant under rotations about the
axis and integrable on the ball, with a smooth radial function `f`, bounds `B` and `D` of its
derivatives of orders `64` and `1` on `[0, 32]` and the remainder constant `c` of the rule for
them. Then for `a ≤ b` the integral over the ball of `inversePairing a b` is within
`tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
G_bb + 2π c` of `G_ab = tabGramValue 18 inverseBallOut a b`. -/
theorem abs_integral_ball_inversePairing_sub_le
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true) {a b : Fin 18} (hab : a ≤ b)
    (hrot : IsInvariantUnderAxisRotation (inversePairingFun a b))
    (hF : IntegrableOn (inversePairingFun a b) (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32,
      r ^ 2 * ∫ θ in (0 : ℝ)..π, inversePairingFun a b (point r θ 0) * sin θ = f r)
    {B D c : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D)
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c) :
    |(∫ y in ball (0 : ℝ^3) 32, inversePairing a b y) - tabGramValue 18 inverseBallOut a b| ≤
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho (tabGramValue 18 inverseBallOut a a)
          (tabGramValue 18 inverseBallOut b b) + 2 * π * c := by
  rw [integral_ball_inversePairing_eq]
  exact abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound hrot hF hf hfF hB hD hc 18
    inverseBallOut a b inverseBallRE_nonneg inverseBallRho_nonneg
    (fun p hp i ↦ by
      rw [← sinForm_inverseBallTarget_eq hp i a b]
      exact (inverseBall_node_cs hp i (hflags p hp i i.isLt) (habs p hp i i.isLt) hab).1)
    (fun p hp i ↦
      (inverseBall_node_cs hp i (hflags p hp i i.isLt) (habs p hp i i.isLt) hab).2.1)
    (fun p hp i ↦
      (inverseBall_node_cs hp i (hflags p hp i i.isLt) (habs p hp i i.isLt) hab).2.2)
    (fun p hp i hi ↦ abs_pairValue_inverseBall_le hp ⟨i, hi⟩ (hflags p hp i hi) hab)
    (fun p hp i hi ↦ abs_pairValue_inverseBall_le hp ⟨i, hi⟩ (hflags p hp i hi) (le_refl a))
    (fun p hp i hi ↦ abs_pairValue_inverseBall_le hp ⟨i, hi⟩ (hflags p hp i hi) (le_refl b))

/-- **The matrix read from the node family**: entry `(i, j)` is the value of the pair
`(min i j, max i j)` of the sums over the `1280` nodes. -/
def inverseBallGram (i j : Fin 18) : ℝ :=
  tabGramValue 18 inverseBallOut (min i j : Fin 18) (max i j : Fin 18)

/-- **The hypothesis `hG` of `even_residual_le_of_tables` from the pairs `a ≤ b`.** If for all
`a ≤ b` the integral over the ball of the pairing of `P_a + Q ψ̄_a` and `P_b + Q ψ̄_b` is within
`η a b` of the value of the pair `(a, b)` of the node family, then for all `i`, `j` it is within
`η (min i j) (max i j)` of `inverseBallGram i j`. -/
theorem abs_integral_ball_sub_inverseBallGram_le {η : Fin 18 → Fin 18 → ℝ}
    (h : ∀ a b : Fin 18, a ≤ b →
      |(∫ y in ball (0 : ℝ^3) 32, inversePairing a b y) -
        tabGramValue 18 inverseBallOut a b| ≤ η a b) (i j : Fin 18) :
    |(∫ y in ball (0 : ℝ^3) 32,
        ⟪tableField 22 (inverseTable i) y + Q y (psiEven i y),
          tableField 22 (inverseTable j) y + Q y (psiEven j y)⟫) - inverseBallGram i j| ≤
      η (min i j) (max i j) :=
  abs_sub_le_min_max_of_symm
    (I := fun a b : Fin 18 ↦ ∫ y in ball (0 : ℝ^3) 32, inversePairing a b y)
    (G := fun a b : Fin 18 ↦ tabGramValue 18 inverseBallOut a b)
    (fun a b ↦ by simp only [inversePairing_comm a b]) h i j

end NavierStokes.Nonuniqueness.Exact.November
