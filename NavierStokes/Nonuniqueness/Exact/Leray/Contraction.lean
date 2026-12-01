/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Evolution.Semigroup.Semilinear.AncientAffine

/-!
# The contraction mapping of Section 2.2: (2.33) to (2.35) and the set `D_{R,η,U⁰}`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, "Contraction
mapping", pp. 18-19. With `p = 4`, `δ = ½ min{(p-3)/(2p), min_j Re λ_j}` and

`‖U‖_X := sup_{τ ≤ 0} R^{(p-3)/(2p)} e^{-δτ} ‖U(·, τ)‖_{H³}`,

the paper shows for the map `T` of (2.30), with its stable part `T(U)_s` and its unstable parts
`T(U)_j`:

> `‖T(U)_s‖_X ≲ R^{-(p-3)/(2p)} (1 + ‖U‖_X + ‖U‖²_X)`,
> `‖T(U)_s - T(V)_s‖_X ≲ R^{-(p-3)/(2p)} (1 + ‖U‖_X + ‖V‖_X) ‖U - V‖_X` (2.33),
> `‖T(U)_j‖_X ≲ R^{(p-3)/(2p)} ‖U_j⁰‖_{H³} + R^{-(p-3)/(2p)} (1 + ‖U‖_X + ‖U‖²_X)` (2.34),
> `‖T(U)_j - T(V)_j‖_X ≲ R^{-(p-3)/(2p)} (1 + ‖U‖_X + ‖V‖_X) ‖U - V‖_X` (2.35).
>
> […] consider the nonempty admissible set of the unit ball of `X` with fixed unstable
> projections at `τ = 0`: `D_{R,η,U_j⁰} := {‖U‖_X ⩽ 1 : P_j U(·, 0) = U_j⁰ ∀j}`, where
> `∑_j R^{α/2} ‖U_j⁰‖_{H³} ⩽ η`. Let `C` denote the maximal absolute constant in the inequalities
> (2.33), (2.34), and (2.35). Choose `R` so large that `C ∑_j R^{-α/2} ⩽ 1/12`, and then choose
> `η > 0` small enough so that `C η ⩽ 1/4`. For any `U ∈ D_{R,η,U_j⁰}`, we get […]
> `‖T(U)‖_X ⩽ 1/4 + 1/2 < 1` […] `‖T(U) - T(V)‖_X ⩽ ½ ‖U - V‖_X`. […] Hence, by the Banach
> fixed-point theorem, `T` has a fixed point for each sufficiently small admissible choice of
> `U_j⁰`. […] varying `U_j⁰` yields infinitely many distinct solutions, distinguished by their
> projections at `τ = 0`.

## Motivation

Why does the weight `R^{(p-3)/(2p)}` close the fixed point, and what exactly has to be small?
The answer does not depend on the Navier–Stokes equations: it uses the three bounds (2.28) on
the coefficients, and one bound on each Duhamel integral of (2.30). We want that argument on
its own, so that it can be checked now and applied to the operators of the profile when they
are there.

## The idea

Write `ρ = R^{(p-3)/(2p)}` and `u(τ) = e^{-δτ} U(τ)`, a bounded continuous path, so that
`‖U‖_X = ρ ‖u‖`. In this weight the forcing `F`, the coefficient `L_far` and the quadratic term
`N` of (2.27) are a bounded path `f`, a bounded path `L` of operators and a bilinear map `B`,
with `‖f‖, ‖L‖ ≤ K ρ⁻²` and `‖B‖ ≤ K` by (2.28): `R^{-1+3/p} = ρ⁻²`, and `2δ ≤ (p-3)/(2p)`
leaves room for the time weight. Each Duhamel integral of (2.30) is a bounded operator `G` on
paths, of norm at most `Γ`: this is the "integral computation" before (2.32) for the stable
part, and (2.29) for the unstable parts. A component of `T` is then `b + G(f + L u + B(u, u))`
with `b` the free evolution of the datum `U_j⁰` (zero for the stable part), and

`ρ ‖b + G(f + L u + B(u, u))‖ ≤ ρ ‖b‖ + Γ K ρ⁻¹ (1 + ρ‖u‖ + (ρ‖u‖)²)`

for `ρ ≥ 1`. This is (2.33) and (2.34) at once, with `C = Γ K`, and the same computation for a
difference is (2.33) and (2.35). Summing over the components, the unit ball of `X` is kept and
`T` is a contraction with factor `½` as soon as `(number of components) · C ρ⁻¹ ≤ 1/6` and the
data are small. The paper has `N` unstable components and one stable one, `N + 1 ≤ 2N`
components in all, which is its `2 C ∑_j R^{-α/2}` with `C ∑_j R^{-α/2} ≤ 1/12`.

## Main results

* `xNorm_component_le`, `xNorm_component_sub_le` (**all** paths, operators and weights
  `ρ ≥ 1`): (2.33), (2.34) and (2.35) for one component of `T`.
* `xNorm_fixedPointMap_le_of_small`, `xNorm_fixedPointMap_sub_le_of_small` (**all**):
  `T(D) ⊂ D` with `‖T(U)‖_X ≤ 3/4`, and the factor `½`.
* `existsUnique_fixedPoint` (**all**): `T` has exactly one fixed point in the unit ball of `X`.
* `existsUnique_fixedPoint_of_modes` (**all** numbers `N ≥ 1` of unstable modes): the same with
  the paper's choices `C N ρ⁻¹ ≤ 1/12` and `C η ≤ 1/4`.
* `terminal_of_fixedPoint`, `ne_of_fixedPoint_of_terminal` (**all**): the projection of a fixed
  point at the terminal time is that of its data, so fixed points with different unstable data
  are different.

## Readings

* The time weight `e^{-δτ}` is inside the path: the theorems are about bounded continuous
  paths, and `‖U‖_X` is `ρ` times their supremum norm. The Duhamel integrals enter as bounded
  operators between path spaces; their bounds are hypotheses here.
* The set `D_{R,η,U⁰}` carries the constraint `P_j U(·, 0) = U_j⁰`. We prove the fixed point
  unique in the whole unit ball, which is more, and the constraint for the fixed point is
  `terminal_of_fixedPoint`: the projection of a fixed point at the terminal time is the datum.
* "`≲`" in (2.33) to (2.35) is the constant `C = Γ K`, a bound `Γ` for the Duhamel operators
  times a bound `K` for the coefficients.

## Relations

`existsUnique_fixedPoint` is `PDE.Analysis.Evolution.existsUnique_fullPath_fixedPoint` with the
ball of radius `ρ⁻¹` and the sum of the Duhamel operators. `fullPathForcing` is the forcing
`f + L u + B(u, u)` of PDEAtlas. PDEAtlas's `UnstableProfile.existsUnique_ancientCorrection`
closes the same fixed point in a ball that does not depend on `R`, with one unstable mode.

## What stays open

The operators of the paper's splitting: the stable and unstable Duhamel integrals of (2.30)
for each Riesz projection, with their bounds from (2.29) and (2.31). `Exact.Leray.FixedPoint` and
`Exact.Leray.FixedPointLocalization` apply this module with the Green operator of PDEAtlas's
dichotomy and the paths of (2.28) of any localization.
-/

@[expose] public noncomputable section

open BoundedContinuousFunction PDE.Analysis.Evolution
open scoped BoundedContinuousFunction

namespace NavierStokes.Nonuniqueness.Exact.Contraction

set_option linter.missingDocs true

variable {X : Type*} [TopologicalSpace X] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- The norm of the space `X` of p. 18: `‖U‖_X = ρ ‖u‖` for `ρ = R^{(p-3)/(2p)}` and the bounded
continuous path `u(τ) = e^{-δτ} U(τ)`. -/
def xNorm (ρ : ℝ) (u : X →ᵇ E) : ℝ :=
  ρ * ‖u‖

omit [NormedSpace ℝ E] in
/-- The norm of `X` is nonnegative for a nonnegative weight. -/
theorem xNorm_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (u : X →ᵇ E) : 0 ≤ xNorm ρ u :=
  mul_nonneg hρ (norm_nonneg u)

/-- **The bounds (2.28) in the weights of `X`.** With `ρ = R^{(p-3)/(2p)} ≥ 1`: the coefficient
path `L` of `L_far` and the forcing path `f` of `F` have norms at most `K ρ⁻²`, and the bilinear
map `B` of `N` has norm at most `K`. -/
structure Bounds (ρ K : ℝ) (L : X →ᵇ (E →L[ℝ] F)) (B : E →L[ℝ] E →L[ℝ] F) (f : X →ᵇ F) :
    Prop where
  /-- `R ≥ 1`, so that `ρ ≥ 1`. -/
  one_le : 1 ≤ ρ
  /-- (2.28), first bound: `‖L_far f(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1-3/p} ‖f‖_{H³}`. -/
  norm_L_le : ‖L‖ ≤ K * ρ⁻¹ ^ 2
  /-- (2.28), second bound: `‖N(f, g)‖_{H²} ≲ ‖f‖_{H³} ‖g‖_{H³}`. -/
  norm_B_le : ‖B‖ ≤ K
  /-- (2.28), third bound: `‖F(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1-3/p}`. -/
  norm_f_le : ‖f‖ ≤ K * ρ⁻¹ ^ 2

/-- One component of the map `T` of (2.30): `b + G(f + L u + B(u, u))`. For the stable part `G`
is the integral from `-∞` and `b = 0`; for the unstable part `j`, `G` is minus the integral from
`τ` to `0` and `b` is the free evolution `e^{τ A_j} U_j⁰` of the datum. -/
def component (G : (X →ᵇ F) →L[ℝ] (X →ᵇ E)) (L : X →ᵇ (E →L[ℝ] F))
    (B : E →L[ℝ] E →L[ℝ] F) (f : X →ᵇ F) (b u : X →ᵇ E) : X →ᵇ E :=
  b + G (fullPathForcing L B f u)

/-- The map `T` of (2.30): the sum of its stable and unstable components. -/
def fixedPointMap (G : ι → (X →ᵇ F) →L[ℝ] (X →ᵇ E)) (L : X →ᵇ (E →L[ℝ] F))
    (B : E →L[ℝ] E →L[ℝ] F) (f : X →ᵇ F) (b : ι → X →ᵇ E) (u : X →ᵇ E) : X →ᵇ E :=
  ∑ i, component (G i) L B f (b i) u

variable {ρ K Γ : ℝ} {L : X →ᵇ (E →L[ℝ] F)} {B : E →L[ℝ] E →L[ℝ] F} {f : X →ᵇ F}

/-- The bound `K` of (2.28) is nonnegative. -/
theorem Bounds.K_nonneg (h : Bounds ρ K L B f) : 0 ≤ K :=
  (norm_nonneg B).trans h.norm_B_le

/-- The weight is positive. -/
theorem Bounds.pos (h : Bounds ρ K L B f) : 0 < ρ :=
  zero_lt_one.trans_le h.one_le

/-- The scalar inequality behind (2.33) and (2.34): for `ρ ≥ 1` and `x ≥ 0`,
`ρ (K ρ⁻² + K ρ⁻² x + K x²) ≤ K ρ⁻¹ (1 + ρ x + (ρ x)²)`. -/
theorem weight_forcing_le {ρ K x : ℝ} (hρ : 1 ≤ ρ) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    ρ * (K * ρ⁻¹ ^ 2 + K * ρ⁻¹ ^ 2 * x + K * x ^ 2) ≤
      K * ρ⁻¹ * (1 + ρ * x + (ρ * x) ^ 2) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hs : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0.ne'
  have hs1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have key : K * ρ⁻¹ * (1 + ρ * x + (ρ * x) ^ 2) -
      ρ * (K * ρ⁻¹ ^ 2 + K * ρ⁻¹ ^ 2 * x + K * x ^ 2) = K * x * (1 - ρ⁻¹) := by
    linear_combination (-K * ρ⁻¹ + K * x + K * ρ * x ^ 2 - K * x * ρ⁻¹) * hs
  linarith [mul_nonneg (mul_nonneg hK hx) (sub_nonneg.mpr hs1)]

/-- The scalar inequality behind (2.33) and (2.35): for `ρ ≥ 1` and `x, y, d ≥ 0`,
`ρ (K ρ⁻² + K (x + y)) d ≤ K ρ⁻¹ (1 + ρ x + ρ y) (ρ d)`. -/
theorem weight_difference_le {ρ K x y d : ℝ} (hρ : 1 ≤ ρ) (hK : 0 ≤ K) (hd : 0 ≤ d) :
    ρ * ((K * ρ⁻¹ ^ 2 + K * (x + y)) * d) ≤ K * ρ⁻¹ * (1 + ρ * x + ρ * y) * (ρ * d) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hs : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0.ne'
  have hs1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have key : K * ρ⁻¹ * (1 + ρ * x + ρ * y) * (ρ * d) -
      ρ * ((K * ρ⁻¹ ^ 2 + K * (x + y)) * d) = K * d * (1 - ρ⁻¹) := by
    linear_combination (K * d + K * ρ * x * d + K * ρ * y * d - K * ρ⁻¹ * d) * hs
  linarith [mul_nonneg (mul_nonneg hK hd) (sub_nonneg.mpr hs1)]

/-- **(2.33) and (2.34)** for one component of `T`. If the Duhamel operator `G` has norm at
most `Γ`, then
`‖b + G(f + L u + B(u, u))‖_X ≤ ‖b‖_X + Γ K ρ⁻¹ (1 + ‖U‖_X + ‖U‖²_X)`.
For the stable part `b = 0`, which is the first line of (2.33); for an unstable part
`‖b‖_X ≲ R^{(p-3)/(2p)} ‖U_j⁰‖_{H³}`, which is (2.34). -/
theorem xNorm_component_le (h : Bounds ρ K L B f) {G : (X →ᵇ F) →L[ℝ] (X →ᵇ E)}
    (hG : ‖G‖ ≤ Γ) (b u : X →ᵇ E) :
    xNorm ρ (component G L B f b u) ≤
      xNorm ρ b + Γ * K * ρ⁻¹ * (1 + xNorm ρ u + xNorm ρ u ^ 2) := by
  have hΓ : 0 ≤ Γ := (norm_nonneg G).trans hG
  have hforce : ‖fullPathForcing L B f u‖ ≤ K * ρ⁻¹ ^ 2 + K * ρ⁻¹ ^ 2 * ‖u‖ + K * ‖u‖ ^ 2 :=
    (norm_fullPathForcing_le L B f u).trans (add_le_add (add_le_add h.norm_f_le
      (mul_le_mul_of_nonneg_right h.norm_L_le (norm_nonneg u)))
      (mul_le_mul_of_nonneg_right h.norm_B_le (sq_nonneg _)))
  have hGu : ‖G (fullPathForcing L B f u)‖ ≤
      Γ * (K * ρ⁻¹ ^ 2 + K * ρ⁻¹ ^ 2 * ‖u‖ + K * ‖u‖ ^ 2) :=
    (G.le_of_opNorm_le hG _).trans (mul_le_mul_of_nonneg_left hforce hΓ)
  calc xNorm ρ (component G L B f b u)
      ≤ ρ * (‖b‖ + Γ * (K * ρ⁻¹ ^ 2 + K * ρ⁻¹ ^ 2 * ‖u‖ + K * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl hGu)) h.pos.le
    _ = ρ * ‖b‖ + Γ * (ρ * (K * ρ⁻¹ ^ 2 + K * ρ⁻¹ ^ 2 * ‖u‖ + K * ‖u‖ ^ 2)) := by ring
    _ ≤ ρ * ‖b‖ + Γ * (K * ρ⁻¹ * (1 + ρ * ‖u‖ + (ρ * ‖u‖) ^ 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (weight_forcing_le h.one_le h.K_nonneg (norm_nonneg u)) hΓ)
    _ = xNorm ρ b + Γ * K * ρ⁻¹ * (1 + xNorm ρ u + xNorm ρ u ^ 2) := by
        simp only [xNorm]
        ring

/-- **(2.33) and (2.35)** for one component of `T`. If the Duhamel operator `G` has norm at
most `Γ`, then
`‖T(U)_i - T(V)_i‖_X ≤ Γ K ρ⁻¹ (1 + ‖U‖_X + ‖V‖_X) ‖U - V‖_X`. -/
theorem xNorm_component_sub_le (h : Bounds ρ K L B f) {G : (X →ᵇ F) →L[ℝ] (X →ᵇ E)}
    (hG : ‖G‖ ≤ Γ) (b u v : X →ᵇ E) :
    xNorm ρ (component G L B f b u - component G L B f b v) ≤
      Γ * K * ρ⁻¹ * (1 + xNorm ρ u + xNorm ρ v) * xNorm ρ (u - v) := by
  have hΓ : 0 ≤ Γ := (norm_nonneg G).trans hG
  have hsub : component G L B f b u - component G L B f b v =
      G (fullPathForcing L B f u - fullPathForcing L B f v) := by
    simp only [component, map_sub, add_sub_add_left_eq_sub]
  have hforce : ‖fullPathForcing L B f u - fullPathForcing L B f v‖ ≤
      (K * ρ⁻¹ ^ 2 + K * (‖u‖ + ‖v‖)) * ‖u - v‖ :=
    (norm_fullPathForcing_sub_le L B f u v).trans (mul_le_mul_of_nonneg_right
      (add_le_add h.norm_L_le (mul_le_mul_of_nonneg_right h.norm_B_le (by positivity)))
      (norm_nonneg _))
  calc xNorm ρ (component G L B f b u - component G L B f b v)
      ≤ ρ * (Γ * ((K * ρ⁻¹ ^ 2 + K * (‖u‖ + ‖v‖)) * ‖u - v‖)) := by
        rw [hsub]
        exact mul_le_mul_of_nonneg_left ((G.le_of_opNorm_le hG _).trans
          (mul_le_mul_of_nonneg_left hforce hΓ)) h.pos.le
    _ = Γ * (ρ * ((K * ρ⁻¹ ^ 2 + K * (‖u‖ + ‖v‖)) * ‖u - v‖)) := by ring
    _ ≤ Γ * (K * ρ⁻¹ * (1 + ρ * ‖u‖ + ρ * ‖v‖) * (ρ * ‖u - v‖)) :=
        mul_le_mul_of_nonneg_left
          (weight_difference_le h.one_le h.K_nonneg (norm_nonneg _)) hΓ
    _ = Γ * K * ρ⁻¹ * (1 + xNorm ρ u + xNorm ρ v) * xNorm ρ (u - v) := by
        simp only [xNorm]
        ring

variable {G : ι → (X →ᵇ F) →L[ℝ] (X →ᵇ E)} {b : ι → X →ᵇ E}

omit [NormedSpace ℝ E] in
/-- The norm of `X` is subadditive over the components of `T`. -/
theorem xNorm_sum_le (hρ : 0 ≤ ρ) (w : ι → X →ᵇ E) :
    xNorm ρ (∑ i, w i) ≤ ∑ i, xNorm ρ (w i) := by
  simp only [xNorm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hρ

/-- **`T` maps the unit ball of `X` into itself**, with `‖T(U)‖_X ≤ ¼ + ½ < 1` (p. 19). The
hypotheses are the paper's choices: the data are small, `∑ ‖b_i‖_X ≤ ¼`, and `R` is so large
that `(number of components) · C ρ⁻¹ ≤ 1/6`, with `C = Γ K`. -/
theorem xNorm_fixedPointMap_le_of_small (h : Bounds ρ K L B f) (hG : ∀ i, ‖G i‖ ≤ Γ)
    (hb : ∑ i, xNorm ρ (b i) ≤ 1 / 4) (hR : Fintype.card ι * (Γ * K * ρ⁻¹) ≤ 1 / 6)
    {u : X →ᵇ E} (hu : xNorm ρ u ≤ 1) : xNorm ρ (fixedPointMap G L B f b u) ≤ 3 / 4 := by
  have hu0 := xNorm_nonneg h.pos.le u
  have hsq : xNorm ρ u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu
  calc xNorm ρ (fixedPointMap G L B f b u)
      ≤ ∑ i, xNorm ρ (component (G i) L B f (b i) u) := xNorm_sum_le h.pos.le _
    _ ≤ ∑ i, (xNorm ρ (b i) + Γ * K * ρ⁻¹ * (1 + xNorm ρ u + xNorm ρ u ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ xNorm_component_le h (hG i) (b i) u
    _ = ∑ i, xNorm ρ (b i) +
          Fintype.card ι * (Γ * K * ρ⁻¹) * (1 + xNorm ρ u + xNorm ρ u ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ 1 / 4 + 1 / 6 * 3 :=
        add_le_add hb (mul_le_mul hR (by linarith)
          (add_nonneg (add_nonneg zero_le_one hu0) (sq_nonneg _)) (by norm_num))
    _ = 3 / 4 := by norm_num

/-- **`T` is a contraction with factor `½` on the unit ball of `X`** (p. 19), when `R` is so
large that `(number of components) · C ρ⁻¹ ≤ 1/6`, with `C = Γ K`. -/
theorem xNorm_fixedPointMap_sub_le_of_small (h : Bounds ρ K L B f) (hG : ∀ i, ‖G i‖ ≤ Γ)
    (hR : Fintype.card ι * (Γ * K * ρ⁻¹) ≤ 1 / 6) {u v : X →ᵇ E} (hu : xNorm ρ u ≤ 1)
    (hv : xNorm ρ v ≤ 1) :
    xNorm ρ (fixedPointMap G L B f b u - fixedPointMap G L B f b v) ≤
      1 / 2 * xNorm ρ (u - v) := by
  have hu0 := xNorm_nonneg h.pos.le u
  have hv0 := xNorm_nonneg h.pos.le v
  have hd0 := xNorm_nonneg h.pos.le (u - v)
  calc xNorm ρ (fixedPointMap G L B f b u - fixedPointMap G L B f b v)
      = xNorm ρ (∑ i, (component (G i) L B f (b i) u - component (G i) L B f (b i) v)) := by
        rw [fixedPointMap, fixedPointMap, Finset.sum_sub_distrib]
    _ ≤ ∑ i, xNorm ρ (component (G i) L B f (b i) u - component (G i) L B f (b i) v) :=
        xNorm_sum_le h.pos.le _
    _ ≤ ∑ _i : ι, Γ * K * ρ⁻¹ * (1 + xNorm ρ u + xNorm ρ v) * xNorm ρ (u - v) :=
        Finset.sum_le_sum fun i _ ↦ xNorm_component_sub_le h (hG i) (b i) u v
    _ = Fintype.card ι * (Γ * K * ρ⁻¹) * (1 + xNorm ρ u + xNorm ρ v) * xNorm ρ (u - v) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ 1 / 6 * 3 * xNorm ρ (u - v) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hR (by linarith)
          (add_nonneg (add_nonneg zero_le_one hu0) hv0) (by norm_num)) hd0
    _ = 1 / 2 * xNorm ρ (u - v) := by ring

/-- **The fixed point of `T`** (p. 19, "by the Banach fixed-point theorem"). With the bounds
(2.28), Duhamel operators of norm at most `Γ`, data with `∑ ‖b_i‖_X ≤ ¼`, and
`(number of components) · C ρ⁻¹ ≤ 1/6` for `C = Γ K`: the map `T` has exactly one fixed point
in the unit ball of `X`.

The two hypotheses are budgets of PDEAtlas's fixed point theorem for the ball of radius `ρ⁻¹`
and the sum of the Duhamel operators, which runs the contraction argument. -/
theorem existsUnique_fixedPoint [CompleteSpace E] (h : Bounds ρ K L B f)
    (hG : ∀ i, ‖G i‖ ≤ Γ) (hb : ∑ i, xNorm ρ (b i) ≤ 1 / 4)
    (hR : Fintype.card ι * (Γ * K * ρ⁻¹) ≤ 1 / 6) :
    ∃! u : X →ᵇ E, xNorm ρ u ≤ 1 ∧ u = fixedPointMap G L B f b u := by
  have hρ := h.pos
  have hs : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  have hs0 : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hs1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.one_le
  have hK := h.K_nonneg
  have hΓ : 0 ≤ Fintype.card ι * Γ := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hG i))
  have hA : ‖∑ i, G i‖ ≤ Fintype.card ι * Γ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hG i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  -- The data in the ball of radius `ρ⁻¹`.
  have hbnorm : ‖∑ i, b i‖ ≤ ρ⁻¹ * (1 / 4) := by
    have h1 : ρ * ‖∑ i, b i‖ ≤ 1 / 4 := (xNorm_sum_le hρ.le b).trans hb
    calc ‖∑ i, b i‖ = ρ⁻¹ * (ρ * ‖∑ i, b i‖) := by rw [← mul_assoc, inv_mul_cancel₀ hρ.ne',
          one_mul]
      _ ≤ ρ⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_left h1 hs0.le
  have hcard : Fintype.card ι * Γ * (K * ρ⁻¹) ≤ 1 / 6 := by
    calc (Fintype.card ι : ℝ) * Γ * (K * ρ⁻¹) = Fintype.card ι * (Γ * K * ρ⁻¹) := by ring
      _ ≤ 1 / 6 := hR
  -- The two budgets of the fixed point theorem.
  have hsq : ρ⁻¹ ^ 2 ≤ ρ⁻¹ := by nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1)]
  have hcube : ρ⁻¹ ^ 2 * ρ⁻¹ ≤ ρ⁻¹ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg ρ⁻¹) (sub_nonneg.mpr hs1)]
  have hsource : ‖∑ i, b i‖ + Fintype.card ι * Γ * (‖f‖ + ‖L‖ * ρ⁻¹ + ‖B‖ * ρ⁻¹ ^ 2) ≤ ρ⁻¹ := by
    have h1 : ‖f‖ + ‖L‖ * ρ⁻¹ + ‖B‖ * ρ⁻¹ ^ 2 ≤ 3 * (K * ρ⁻¹) * ρ⁻¹ := by
      have hL := mul_le_mul_of_nonneg_right h.norm_L_le hs0.le
      have hB := mul_le_mul_of_nonneg_right h.norm_B_le (sq_nonneg ρ⁻¹)
      nlinarith [h.norm_f_le, mul_le_mul_of_nonneg_left hcube hK]
    have h2 := mul_le_mul_of_nonneg_left h1 hΓ
    nlinarith [mul_le_mul_of_nonneg_right hcard hs0.le]
  have hsmall : Fintype.card ι * Γ * (‖L‖ + 2 * ‖B‖ * ρ⁻¹) < 1 := by
    have h1 : ‖L‖ + 2 * ‖B‖ * ρ⁻¹ ≤ 3 * (K * ρ⁻¹) := by
      have hB := mul_le_mul_of_nonneg_right h.norm_B_le hs0.le
      nlinarith [h.norm_L_le, mul_le_mul_of_nonneg_left hsq hK]
    have h2 := mul_le_mul_of_nonneg_left h1 hΓ
    nlinarith
  obtain ⟨u, ⟨hu, hfix⟩, huniq⟩ := existsUnique_fullPath_fixedPoint (∑ i, G i) hΓ hs0.le hA L B
    f (∑ i, b i) hsource hsmall
  -- The fixed point equation of the theorem is `u = T u`, and its ball is the unit ball of `X`.
  have hT (v : X →ᵇ E) : (∑ i, b i) + (∑ i, G i) (fullPathForcing L B f v) =
      fixedPointMap G L B f b v := by
    simp only [fixedPointMap, component, Finset.sum_add_distrib, _root_.sum_apply]
  have hball (v : X →ᵇ E) : xNorm ρ v ≤ 1 ↔ ‖v‖ ≤ ρ⁻¹ := by
    rw [xNorm, ← one_div, le_div_iff₀' hρ]
  refine ⟨u, ⟨(hball u).mpr hu, hfix.trans (hT u)⟩, fun v hv ↦ ?_⟩
  exact huniq v ⟨(hball v).mp hv.1, hv.2.trans (hT v).symm⟩

/-- **The fixed point with the paper's choice of constants** (p. 19). There are `N ≥ 1`
unstable modes and one stable part, so `T` has the components `none` (stable, with `b = 0`) and
`some j`. Let `C` be at least the constant `Γ K` of (2.33) to (2.35) and the constant of
`‖b_j‖ ≤ C ‖U_j⁰‖`, the free evolution of the data. If `C ∑_j ρ⁻¹ = C N ρ⁻¹ ≤ 1/12` and
`C η ≤ 1/4`, then for all data with `∑_j ρ ‖U_j⁰‖ ≤ η` the map `T` has exactly one fixed point
in the unit ball of `X`. -/
theorem existsUnique_fixedPoint_of_modes [CompleteSpace E] {N : ℕ} (hN : 1 ≤ N)
    {G : Option (Fin N) → (X →ᵇ F) →L[ℝ] (X →ᵇ E)} {b : Option (Fin N) → X →ᵇ E}
    {U₀ : Fin N → E} {C η : ℝ} (h : Bounds ρ K L B f) (hG : ∀ i, ‖G i‖ ≤ Γ)
    (hC : Γ * K ≤ C) (hstable : b none = 0) (hdata : ∀ j, ‖b (some j)‖ ≤ C * ‖U₀ j‖)
    (hη : ∑ j, ρ * ‖U₀ j‖ ≤ η) (hRlarge : C * N * ρ⁻¹ ≤ 1 / 12) (hηsmall : C * η ≤ 1 / 4) :
    ∃! u : X →ᵇ E, xNorm ρ u ≤ 1 ∧ u = fixedPointMap G L B f b u := by
  have hρ := h.pos
  have hs0 : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hC0 : 0 ≤ C := (mul_nonneg ((norm_nonneg _).trans (hG none)) h.K_nonneg).trans hC
  refine existsUnique_fixedPoint h hG ?_ ?_
  · -- The data: `∑ ‖b_j‖_X ≤ C ∑ ρ ‖U_j⁰‖ ≤ C η ≤ ¼`.
    rw [Fintype.sum_option, hstable, xNorm, norm_zero, mul_zero, zero_add]
    calc ∑ j, xNorm ρ (b (some j)) ≤ ∑ j, C * (ρ * ‖U₀ j‖) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [xNorm, mul_left_comm]
            exact mul_le_mul_of_nonneg_left (hdata j) hρ.le
      _ = C * ∑ j, ρ * ‖U₀ j‖ := by rw [Finset.mul_sum]
      _ ≤ C * η := mul_le_mul_of_nonneg_left hη hC0
      _ ≤ 1 / 4 := hηsmall
  · -- The number of components is `N + 1 ≤ 2 N`.
    rw [Fintype.card_option, Fintype.card_fin]
    have hN' : ((N + 1 : ℕ) : ℝ) ≤ 2 * N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      linarith
    calc ((N + 1 : ℕ) : ℝ) * (Γ * K * ρ⁻¹) ≤ 2 * N * (C * ρ⁻¹) :=
          mul_le_mul hN' (mul_le_mul_of_nonneg_right hC hs0.le)
            (mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hG none)) h.K_nonneg) hs0.le)
            (by positivity)
      _ = 2 * (C * N * ρ⁻¹) := by ring
      _ ≤ 1 / 6 := by linarith

/-- **"Varying `U_j⁰` yields infinitely many distinct solutions, distinguished by their
projections at `τ = 0`"** (p. 19). Let `P` be a bounded operator and `a` a time such that
`P` annihilates every Duhamel integral at the time `a`. Then a fixed point of `T` has
`P u(a) = ∑ P b_i(a)`, the projection of its data. So two fixed points whose data have
different projections at `a` are different.

In (2.30), `a = 0` and `P = P_j`: the unstable integrals vanish at `τ = 0`, and `P_j`
annihilates the stable part and the other unstable parts. -/
theorem terminal_of_fixedPoint (P : E →L[ℝ] E) (a : X)
    (hP : ∀ i (g : X →ᵇ F), P (G i g a) = 0) {u : X →ᵇ E}
    (hu : u = fixedPointMap G L B f b u) : P (u a) = ∑ i, P (b i a) := by
  have h : u a = ∑ i, (b i a + G i (fullPathForcing L B f u) a) := by
    conv_lhs => rw [hu]
    simp only [fixedPointMap, component, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add,
      Pi.add_apply]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, hP, add_zero]

/-- Fixed points of `T` for data with different projections at the terminal time are
different. -/
theorem ne_of_fixedPoint_of_terminal (P : E →L[ℝ] E) (a : X)
    (hP : ∀ i (g : X →ᵇ F), P (G i g a) = 0) {b' : ι → X →ᵇ E} {u u' : X →ᵇ E}
    (hu : u = fixedPointMap G L B f b u) (hu' : u' = fixedPointMap G L B f b' u')
    (hne : ∑ i, P (b i a) ≠ ∑ i, P (b' i a)) : u ≠ u' := fun h ↦
  hne (by rw [← terminal_of_fixedPoint P a hP hu, ← terminal_of_fixedPoint P a hP hu', h])

end NavierStokes.Nonuniqueness.Exact.Contraction
