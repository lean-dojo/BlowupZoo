/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberAmplitude
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramIntegral
public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant

/-!
# The targets of the kernel of the fields `Q ψ̄_a + P_a` are the fields themselves

## Motivation

`inverseBall_node_cs` compares the value of a pair at a node with the pairing of two targets
`inverseBallTarget`, which are written with the entries of the November `Q`, the frame
components of the eigenfunctions and the angular series of the table. For the certificate of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43): is this pairing the angular integral
of `⟨Q ψ̄_a + P_a, Q ψ̄_b + P_b⟩` on the sphere of the node?

## The idea

The retained eigenfunction `psiEven a` is a representative of a class of `L²`, known almost
everywhere, so a statement at the points of one sphere needs its smooth function `evenPsiFun a`,
a combination of Bessel fields. At a meridian point `(r, θ)` with `0 < r ≤ 32`, `0 < θ < π` this
function has the frame components `evenRows.frame evenCoeff a r θ`, the operator `Q` acts on
frame components by the matrix of the expansion, whose entries are those the kernel uses, and
the table field has the frame components of `nodeTableExact_eq_inner`. So component `k` of the
target is `√(2π)` times component `k` of `P_a + Q ψ̄_a` at the point, and by Parseval in the
orthonormal frame the sum over `k` of the products of two targets is `2π ⟨·, ·⟩`.

## Main results

* `inverseYFun a` (one example): the smooth function `P_a + Q ψ̄_a`, with `evenPsiFun a`.
* `inner_frame_Q_evenPsiFun` (one example, all meridian points of the ball): the frame
  components of `Q ψ̄_a`.
* `inverseBallTarget_eq_inner` (one example, all nodes `u ≤ v`): the target is `√(2π)` times
  the frame component of `inverseYFun a`.
* `inversePairingFun a b` (one example): the pairing `⟨inverseYFun a, inverseYFun b⟩`.
* `sinForm_inverseBallTarget_eq` (one example, all nodes of the rule): the pairing of the
  targets of two fields is `2π ∫₀^π inversePairingFun a b (point r θ 0) sin θ dθ` at the radius
  `r` of the node.

## Relations

`inverseBallTarget_eq` (`BallNode.lean`); `evenPsiFun_eq`, `evenPsi_combinationFrame_eq`
(`Forcing/NovemberAmplitude.lean`); level 8's `combination_point_eq_frame`,
`basisParameters_evenRoot`, `symmetricMatrixFromSix_apply`; `Expansion.matrix_eq_smoothMatrix`
(`Forcing/GramIntegral.lean`); PDEAtlas's `frameOperator_point_frame` (staged),
`inner_eq_sum_frame`, `intervalIntegral_congr_Ioo`, `orthonormal_frame`. Level 8's twin for its
own data and the diagonal is `sum_sq_evenTabX_eq` (`Ball/QGram/EvenTableTarget.lean`).
`sinForm_inverseBallTarget_eq` is the hypothesis `hpair` of the first draft of
`BallAssembly.lean`.

## What stays open

Nothing in these statements.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The smooth function of the field `P_a + Q ψ̄_a`**: the table field plus `Q` applied to the
smooth function `evenPsiFun a` of the retained eigenfunction. On the ball of radius `32` it
agrees almost everywhere with `tableField 22 (inverseTable a) + Q psiEven a`. -/
def inverseYFun (a : Fin 18) (y : ℝ^3) : ℝ^3 :=
  tableField 22 (inverseTable a) y + Q y (evenPsiFun a y)

/-- The pairing of the smooth functions of two fields `P_c + Q ψ̄_c`. -/
def inversePairingFun (a b : Fin 18) (y : ℝ^3) : ℝ := ⟪inverseYFun a y, inverseYFun b y⟫

/-- **The frame components of `Q ψ̄_a` at a meridian point of the ball.** For `0 < r ≤ 32` and
`0 < θ < π`, component `k` of `Q (evenPsiFun a)` at `point r θ 0` is
`∑_j E_kj(π r / 64, θ) f_j(r, θ)`, with the entries `E` of the November `Q` and the frame
components `f = evenRows.frame evenCoeff a` of the eigenfunction. -/
theorem inner_frame_Q_evenPsiFun {r : ℝ} (hr0 : 0 < r) (hr32 : r ≤ 32) (a : Fin 18)
    (k : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    ⟪frame θ 0 k, Q (point r θ 0) (evenPsiFun a (point r θ 0))⟫ =
      ∑ j, compensation.normalizedEntry (compensationSlot k j) (π * r / (2 * 32)) θ *
        evenRows.frame evenCoeff a r θ j := by
  have hψ : evenPsiFun a (point r θ 0) =
      ∑ j, evenRows.frame evenCoeff a r θ j • frame θ 0 j := by
    rw [evenPsiFun_eq, ← evenPsi_combinationFrame_eq a]
    exact combination_point_eq_frame (k := fun m : Fin 1257 ↦ (evenMode m).kind)
      (l := fun m ↦ (evenMode m).degree) basisParameters_evenRoot (fun m ↦ evenCoeff m a)
      hr0.ne' θ
  have hQ : Q (point r θ 0) = frameOperator (compensation.matrix 32) (point r θ 0) := rfl
  rw [hψ, hQ, frameOperator_point_frame _ hr0 hθ, (orthonormal_frame θ 0).inner_right_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compensation.matrix_eq_smoothMatrix hr32]
  simp only [Expansion.smoothMatrix, symmetricMatrixFromSix_apply]

/-- **The target of the kernel is the field.** At the node `r = 32 u / v` with `0 < u ≤ v` and
at `0 < θ < π`, component `k` of `inverseBallTarget u v a` is `√(2π)` times component `k` of
`inverseYFun a` at the point of radius `r` and polar angle `θ` of the meridian. -/
theorem inverseBallTarget_eq_inner {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (a : Fin 18)
    (k : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    inverseBallTarget u v a k θ =
      √(2 * π) * ⟪frame θ 0 k, inverseYFun a (point (32 * u / v) θ 0)⟫ := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hr0 : (0 : ℝ) < 32 * u / v := by positivity
  have hr32 : (32 : ℝ) * u / v ≤ 32 := by
    rw [div_le_iff₀ hvR]
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have ht : π * (32 * (u : ℝ) / v) / (2 * 32) = u * π / (2 * v) := by ring
  rw [inverseBallTarget_eq hu hv a k hθ, inverseYFun, inner_add_right,
    inner_frame_Q_evenPsiFun hr0 hr32 a k hθ, ht]
  ring

/-- **The pairing of two targets at a node is `2π` times the angular integral of the pairing of
the fields.** At node `i` of panel `p` of the rule with `40` panels, of radius `r`:
`∫₀^π ∑_k X^a_k X^b_k sin θ dθ = 2π ∫₀^π ⟨P_a + Q ψ̄_a, P_b + Q ψ̄_b⟩(point r θ 0) sin θ dθ` for
the targets `X^c = inverseBallTarget u v c` of the kernel. -/
theorem sinForm_inverseBallTarget_eq {p : ℕ} (hp : p < 40) (i : Fin 32) (a b : Fin 18) :
    sinForm (inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) a)
        (inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) b) =
      2 * π * ∫ θ in (0 : ℝ)..π,
        inversePairingFun a b (point (radialRule.panelNode 0 32 40 p i) θ 0) * sin θ := by
  obtain ⟨hu, -, -⟩ := gramNode_bounds hp i
  obtain ⟨hnode, -, huv⟩ := gramNode_spec (P := 40) hp i
  have hr : radialRule.panelNode 0 32 40 p i = 32 * gramNodeU p i / gramNodeV 40 i := by
    rw [mul_div_assoc, hnode]
    ring
  have hs : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  unfold sinForm
  rw [hr, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
  have hsum : ∑ k, inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) a k θ *
      inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) b k θ =
      2 * π * inversePairingFun a b (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0) := by
    rw [inversePairingFun, inner_eq_sum_frame θ 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inverseBallTarget_eq_inner hu huv a k hθ, inverseBallTarget_eq_inner hu huv b k hθ,
      mul_mul_mul_comm, hs]
  rw [hsum]
  ring

end NavierStokes.Nonuniqueness.Exact.November
