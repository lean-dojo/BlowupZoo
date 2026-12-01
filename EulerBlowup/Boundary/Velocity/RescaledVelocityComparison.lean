/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityBounds
public import EulerBlowup.Boundary.Velocity.RescaledVelocityEstimates
public import BoussinesqBlowup.Boundary.Stability.SplitState
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The 3D velocity against a planar velocity (Part I, Sections 6.4.4 and 6.4.9)

## Motivation

How far is the 3D velocity of the cylinder near the wall from the planar velocity of the same
vorticity? The bootstrap compares every Euler term with its Boussinesq counterpart, so the
difference of the two velocities and of their gradients must be small, of the size
`C_l S + C_l |x|` (step 2 of the Euler outline, the elliptic estimates; question `bb-euler`).

## The idea

On the disc `|x| < R₄` the 3D velocity of a rescaled stream `φ` is
`u = -P_y w + (C_l/2) P w³`, `v = P_x w` with the near stream `P = Ψ + Ψ₂` and
`w = r^{-1/2}` (`RescaledVelocity.lean`), so its difference with the planar velocity `∇^⊥ψ` of
any function `ψ` is controlled pointwise by the derivatives of `P - ψ` and by
`w - 1 = O(C_l x₁)`: Part I compares the two velocities in this way in Sections 6.4.4 (the
remainder `u_R`) and 6.4.9 (the main part `u_M - u_2D`). For example
`u - (∇^⊥ψ)₀ = -(P_y - ψ_y) w - ψ_y (w - 1) + (C_l/2) P w³`: the first term is the difference of
the streams, and the other two carry a factor `C_l`.

When `ψ` is a half-plane stream of the vorticity `ω`, the difference of the streams is known:
near every point of the open half-plane `P - ψ = (-Δ)⁻¹(Ω - ω) + Ψ₂`, where `Ω` is the main
source and `(-Δ)⁻¹` the quadrant potential, because the half-plane stream of a source is unique
and linear in the source. The estimate (6.42) gives `‖Ω - ω‖_{X₁} ≲ C_l S M`, the decay bounds
(6.59), (6.61a) of the quadrant potential apply to the three sources `ω`, `Ω` and `Ω - ω`, and
`Ψ₂` is explicit with a coefficient of size `C_l² M`.

## Main results

* `abs_rescaledVelocity_sub_planarStreamVelocity_le`: if `|∂₁(P - ψ)| ≤ A x₀`,
  `|∂₀(P - ψ)| ≤ A x₁`, `|∇²(P - ψ)| ≤ A`, and `|∂₁ψ| ≤ B x₀`, `|∂₀ψ| ≤ B x₁`, `|∇²ψ| ≤ B`,
  `|P| ≤ B x₀ x₁` at a point `x` of the quadrant in `B(0, R₄)`, then with
  `ε = 2A + 11 C_l |x| (A + B)`: `|u - (∇^⊥ψ)₀| ≤ ε x₀`, `|v - (∇^⊥ψ)₁| ≤ ε x₁` and
  `|∂ₖuⱼ - ∂ₖ(∇^⊥ψ)ⱼ| ≤ ε` (**all** `C_l > 0`, `C²` functions `φ`, functions `ψ`, points and
  numbers `A`, `B ≥ 0`).
* `nearStream_sub_eq`: with the half-plane streams of `ω`, `Ω` and `Ω - ω`, the germ of `P - ψ`
  at a point of the open half-plane is that of `(-Δ)⁻¹(Ω - ω) + Ψ₂`.
* `exists_rescaledVelocity_sub_planarStreamVelocity_le`: there are `ν > 0` and `C` such that for
  **all** supported rescaled streams with `C_l (1 + S) < ν`, `‖ω‖_{X₁} ≤ M` and
  `|ω(y)| ≤ M |y|`, and every half-plane stream `ψ` of `ω`, the three bounds hold with
  `ε = C M (C_l S + C_l |x| ⟨x⟩^{-1/32})`: `P - ψ` is the stream of `Ω - ω` plus `Ψ₂` near `x`,
  with (6.42) for `Ω - ω`.
* `exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul`: the same for the weighted class
  `‖|x|²/⟨x⟩² ω‖_{X₁} ≤ M` of the perturbation vorticity.
* `partialDeriv_sub_eq_add_of_eventuallyEq`: the first and second derivatives of `f - g` at a
  point where `f - g` has the germ of `h + k` (all functions that are `C²` at the point).
* `abs_inverseFactor_sub_one_le_of_norm_lt`, `mul_norm_le_of_norm_lt`: `|w - 1| ≤ 2 C_l x₁` and
  `C_l |x| ≤ 1/256` inside `B(0, R₄)`.

## Relations

The formulas of the velocity are in `RescaledVelocity.lean`, and the bounds of `w`, of the
profile `κ` and of the coefficient `φ_xy(0)` in `RescaledVelocityBounds.lean`. The source
transfer (6.42) enters through `exists_mainSource_chain` (`RescaledVelocityEstimates.lean`) for
`X₁` sources and through `exists_sourceNorm_weight_mainSource_sub_le`
(`MainTermsWeighted.lean`) for the weighted class. The decay bounds `exists_decay_of_source`,
`exists_decay_of_mul` and the fact that the quadrant potential is a half-plane stream
(`IsSource.isHalfPlaneStream`, `isHalfPlaneStream_quadrantPotential_of_mul`) are in
`HessianExpansion.lean`.

`Stability/InnerComparisons.lean` uses both comparisons, and
`Stability/FiniteRankNonlocalVelocity.lean` the weighted one. `nearStream_sub_eq` is used again
by `RescaledVelocityHolderComparison.lean` and `RescaledVelocityExpansion.lean`, and
`partialDeriv_sub_eq_add_of_eventuallyEq` by `Stability/ProfileVelocityHolder.lean`. The two
comparisons are the same private statement applied to the two classes of sources.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` are not computed. The bound
`|ω(y)| ≤ M |y|` is a hypothesis, as the term `‖|x|⁻¹ ω‖_∞` of (6.42). The comparison is
pointwise in the open quadrant inside `|x| < R₄`; the Hölder comparison is in
`RescaledVelocityHolderComparison.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.45)-(6.49), Sections 6.4.4 and
  6.4.9.
-/

@[expose] public section

noncomputable section

open Set Filter Metric IncompressibleFlow Boussinesq Boussinesq.BoundaryBlowup GreenFunction
open scoped Topology

open PDE (partialDeriv_congr_nhds partialDeriv_neg partialDeriv_sub)

open PDE (partialDeriv_add)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {c : ℝ} {φ : ℝ^2 → ℝ}

/-- `|r^{-1/2} - 1| ≤ 2 C_l x₁` inside `B(0, R₄)` on the closed upper half-plane. -/
theorem abs_inverseFactor_sub_one_le_of_norm_lt (hc : 0 < c) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) (hx1 : 0 ≤ x 1) :
    |inverseFactor c x - 1| ≤ 2 * (c * x 1) := by
  have hr4 : 1 / 4 ≤ radius c x := by linarith [le_radius_of_norm_lt hc hx]
  have h := abs_inverseFactor_sub_one_le hr4
  have hrad : 1 - radius c x = c * x 1 := by unfold radius; ring
  rwa [hrad, abs_of_nonneg (mul_nonneg hc.le hx1)] at h

/-- `C_l |x| ≤ 1/256` inside `B(0, R₄)`. -/
theorem mul_norm_le_of_norm_lt (hc : 0 < c) {x : ℝ^2} (hx : ‖x‖ < cutoffRadius c 4) :
    c * ‖x‖ ≤ 1 / 256 := by
  have h2 : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
  have := mul_le_mul_of_nonneg_left hx.le hc.le
  linarith

/-- The horizontal component in `abs_rescaledVelocity_sub_planarStreamVelocity_le`. -/
private theorem abs_rescaledVelocity_zero_sub_le (hc : 0 < c) (hφ : ContDiff ℝ 2 φ)
    {ψ : ℝ^2 → ℝ} {x : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx : ‖x‖ < cutoffRadius c 4)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x - (∂[(1 : Fin 2)] ψ) x| ≤ A * x 0)
    (hψ1 : |(∂[(1 : Fin 2)] ψ) x| ≤ B * x 0) (hP : |nearStream c φ x| ≤ B * x 0 * x 1) :
    |rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0| ≤
      (2 * A + 11 * (c * ‖x‖) * (A + B)) * x 0 := by
  obtain ⟨hw0, hw2, -⟩ := inverseFactor_bounds hc hx
  have hw1 := abs_inverseFactor_sub_one_le_of_norm_lt hc hx hx1.le
  have hxn1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hcx1 : c * x 1 ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hxn1 hc.le
  have hcn0 : 0 ≤ c * ‖x‖ := mul_nonneg hc.le (norm_nonneg x)
  have hw3 : inverseFactor c x ^ 3 ≤ 8 := by
    calc inverseFactor c x ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw0.le hw2 3
      _ = 8 := by norm_num
  rw [rescaledVelocity_zero_eq hc hφ hx, planarStreamVelocity_apply_zero]
  set w := inverseFactor c x with hwdef
  set p1 := (∂[(1 : Fin 2)] (nearStream c φ)) x
  set q1 := (∂[(1 : Fin 2)] ψ) x
  set P := nearStream c φ x
  have e : -p1 * w + c / 2 * P * w ^ 3 - -q1 = -(p1 - q1) * w - q1 * (w - 1) +
      c / 2 * P * w ^ 3 := by ring
  rw [e]
  have t1 : |-(p1 - q1) * w| ≤ A * x 0 * 2 := by
    rw [abs_mul, abs_neg, abs_of_pos hw0]
    exact mul_le_mul hd1 hw2 hw0.le (by positivity)
  have t2 : |q1 * (w - 1)| ≤ B * x 0 * (2 * (c * x 1)) := by
    rw [abs_mul]; exact mul_le_mul hψ1 hw1 (abs_nonneg _) (by positivity)
  have t3 : |c / 2 * P * w ^ 3| ≤ c / 2 * (B * x 0 * x 1) * 8 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c / 2),
      abs_of_pos (by positivity : 0 < w ^ 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hw3 (by positivity)
      (by positivity)
  have hsum : |-(p1 - q1) * w - q1 * (w - 1) + c / 2 * P * w ^ 3| ≤
      |-(p1 - q1) * w| + |q1 * (w - 1)| + |c / 2 * P * w ^ 3| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  have h1 : B * x 0 * (2 * (c * x 1)) ≤ 2 * B * x 0 * (c * ‖x‖) := by
    have := mul_le_mul_of_nonneg_left hcx1 (by positivity : 0 ≤ 2 * B * x 0)
    linarith
  have h2 : c / 2 * (B * x 0 * x 1) * 8 ≤ 4 * B * x 0 * (c * ‖x‖) := by
    have := mul_le_mul_of_nonneg_left hcx1 (by positivity : 0 ≤ 4 * B * x 0)
    have e2 : c / 2 * (B * x 0 * x 1) * 8 = 4 * B * x 0 * (c * x 1) := by ring
    linarith
  have hε : (2 * A + 11 * (c * ‖x‖) * (A + B)) * x 0 = A * x 0 * 2 + 6 * B * x 0 * (c * ‖x‖) +
      (11 * (c * ‖x‖) * A * x 0 + 5 * (c * ‖x‖) * B * x 0) := by ring
  have hext : 0 ≤ 11 * (c * ‖x‖) * A * x 0 + 5 * (c * ‖x‖) * B * x 0 := by positivity
  linarith

/-- The vertical component in `abs_rescaledVelocity_sub_planarStreamVelocity_le`. -/
private theorem abs_rescaledVelocity_one_sub_le (hc : 0 < c) (hφ : ContDiff ℝ 2 φ)
    {ψ : ℝ^2 → ℝ} {x : ℝ^2} (hx1 : 0 < x 1) (hx : ‖x‖ < cutoffRadius c 4)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd0 : |(∂[(0 : Fin 2)] (nearStream c φ)) x - (∂[(0 : Fin 2)] ψ) x| ≤ A * x 1)
    (hψ0 : |(∂[(0 : Fin 2)] ψ) x| ≤ B * x 1) :
    |rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1| ≤
      (2 * A + 11 * (c * ‖x‖) * (A + B)) * x 1 := by
  obtain ⟨hw0, hw2, -⟩ := inverseFactor_bounds hc hx
  have hw1 := abs_inverseFactor_sub_one_le_of_norm_lt hc hx hx1.le
  have hxn1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hcx1 : c * x 1 ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hxn1 hc.le
  have hcn0 : 0 ≤ c * ‖x‖ := mul_nonneg hc.le (norm_nonneg x)
  rw [rescaledVelocity_one_eq hc hφ hx, planarStreamVelocity_apply_one]
  set w := inverseFactor c x with hwdef
  set p0 := (∂[(0 : Fin 2)] (nearStream c φ)) x
  set q0 := (∂[(0 : Fin 2)] ψ) x
  have e : p0 * w - q0 = (p0 - q0) * w + q0 * (w - 1) := by ring
  rw [e]
  have t1 : |(p0 - q0) * w| ≤ A * x 1 * 2 := by
    rw [abs_mul, abs_of_pos hw0]
    exact mul_le_mul hd0 hw2 hw0.le (by positivity)
  have t2 : |q0 * (w - 1)| ≤ B * x 1 * (2 * (c * x 1)) := by
    rw [abs_mul]; exact mul_le_mul hψ0 hw1 (abs_nonneg _) (by positivity)
  have h1 : B * x 1 * (2 * (c * x 1)) ≤ 2 * B * x 1 * (c * ‖x‖) := by
    have := mul_le_mul_of_nonneg_left hcx1 (by positivity : 0 ≤ 2 * B * x 1)
    linarith
  have hε : (2 * A + 11 * (c * ‖x‖) * (A + B)) * x 1 = A * x 1 * 2 + 2 * B * x 1 * (c * ‖x‖) +
      (11 * (c * ‖x‖) * A * x 1 + 9 * (c * ‖x‖) * B * x 1) := by ring
  have hext : 0 ≤ 11 * (c * ‖x‖) * A * x 1 + 9 * (c * ‖x‖) * B * x 1 := by positivity
  have := abs_add_le ((p0 - q0) * w) (q0 * (w - 1))
  linarith

/-- The derivatives of the horizontal component in
`abs_rescaledVelocity_sub_planarStreamVelocity_le`. -/
private theorem abs_partialDeriv_rescaledVelocity_zero_sub_le (hc : 0 < c)
    (hφ : ContDiff ℝ 2 φ) {ψ : ℝ^2 → ℝ} {x : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hx : ‖x‖ < cutoffRadius c 4) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x| ≤ (A + B) * x 0)
    (hPk : ∀ k : Fin 2, |(∂[k] (nearStream c φ)) x| ≤ (A + B) * ‖x‖)
    (hPx : |nearStream c φ x| ≤ B * ‖x‖ * ‖x‖)
    (hdd : ∀ k l : Fin 2,
      |(∂[l] (∂[k] (nearStream c φ))) x - (∂[l] (∂[k] ψ)) x| ≤ A)
    (hψd : ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) x| ≤ B) (k : Fin 2) :
    |(∂[k] fun y ↦ rescaledVelocity c φ y 0) x - (∂[k] fun y ↦ planarStreamVelocity ψ y 0) x| ≤
      2 * A + 11 * (c * ‖x‖) * (A + B) := by
  obtain ⟨hw0, hw2, hdw⟩ := inverseFactor_bounds hc hx
  have hw1 := abs_inverseFactor_sub_one_le_of_norm_lt hc hx hx1.le
  have hcn := mul_norm_le_of_norm_lt hc hx
  have hxn0 : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hxn1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hcx1 : c * x 1 ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hxn1 hc.le
  have hcx0 : c * x 0 ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hxn0 hc.le
  have hcn0 : 0 ≤ c * ‖x‖ := mul_nonneg hc.le (norm_nonneg x)
  have hpv : (∂[k] fun y ↦ planarStreamVelocity ψ y 0) x = -(∂[k] (∂[(1 : Fin 2)] ψ)) x := by
    have : (fun y ↦ planarStreamVelocity ψ y 0) = -(∂[(1 : Fin 2)] ψ) := by
      funext y; simp
    rw [this, partialDeriv_neg]
  have hw3 : inverseFactor c x ^ 3 ≤ 8 := by
    calc inverseFactor c x ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw0.le hw2 3
      _ = 8 := by norm_num
  have hw2' : inverseFactor c x ^ 2 ≤ 4 := by
    calc inverseFactor c x ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw0.le hw2 2
      _ = 4 := by norm_num
  rw [partialDeriv_rescaledVelocity_zero hc hφ hx k, hpv]
  set w := inverseFactor c x with hwdef
  set dw := (∂[k] (inverseFactor c)) x
  set a := (∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) x
  set b := (∂[k] (∂[(1 : Fin 2)] ψ)) x
  set p1 := (∂[(1 : Fin 2)] (nearStream c φ)) x
  set pk := (∂[k] (nearStream c φ)) x
  set P := nearStream c φ x
  have e : -(a * w + p1 * dw) + c / 2 * (pk * w ^ 3 + P * (3 * w ^ 2 * dw)) - -b =
      -(a - b) * w - b * (w - 1) - p1 * dw + c / 2 * (pk * w ^ 3 + P * (3 * w ^ 2 * dw)) := by
    ring
  rw [e]
  have t1 : |-(a - b) * w| ≤ A * 2 := by
    rw [abs_mul, abs_neg, abs_of_pos hw0]
    exact mul_le_mul (hdd 1 k) hw2 hw0.le hA
  have t2 : |b * (w - 1)| ≤ B * (2 * (c * x 1)) := by
    rw [abs_mul]; exact mul_le_mul (hψd 1 k) hw1 (abs_nonneg _) hB
  have t3 : |p1 * dw| ≤ (A + B) * x 0 * (4 * c) := by
    rw [abs_mul]; exact mul_le_mul hP1 (hdw k) (abs_nonneg _) (by positivity)
  have t4a : |pk * w ^ 3| ≤ (A + B) * ‖x‖ * 8 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < w ^ 3)]
    exact mul_le_mul (hPk k) hw3 (by positivity) (by positivity)
  have t4b : |P * (3 * w ^ 2 * dw)| ≤ B * ‖x‖ * ‖x‖ * (12 * (4 * c)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by positivity : 0 < w ^ 2)]
    refine mul_le_mul hPx ?_ (by positivity) (by positivity)
    have h12 : 3 * w ^ 2 ≤ 12 := by linarith
    exact mul_le_mul h12 (hdw k) (abs_nonneg _) (by norm_num)
  have t4 : |c / 2 * (pk * w ^ 3 + P * (3 * w ^ 2 * dw))| ≤
      c / 2 * ((A + B) * ‖x‖ * 8 + B * ‖x‖ * ‖x‖ * (12 * (4 * c))) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t4a t4b))
      (by positivity)
  have hsum : |-(a - b) * w - b * (w - 1) - p1 * dw +
      c / 2 * (pk * w ^ 3 + P * (3 * w ^ 2 * dw))| ≤
      |-(a - b) * w| + |b * (w - 1)| + |p1 * dw| +
        |c / 2 * (pk * w ^ 3 + P * (3 * w ^ 2 * dw))| := by
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    exact abs_sub _ _
  have h1 : B * (2 * (c * x 1)) ≤ 2 * (c * ‖x‖) * B := by
    have := mul_le_mul_of_nonneg_left hcx1 (by positivity : 0 ≤ 2 * B)
    linarith
  have h2 : (A + B) * x 0 * (4 * c) ≤ 4 * (c * ‖x‖) * (A + B) := by
    have := mul_le_mul_of_nonneg_left hcx0 (by positivity : 0 ≤ 4 * (A + B))
    have e2 : (A + B) * x 0 * (4 * c) = 4 * (A + B) * (c * x 0) := by ring
    linarith
  have h3 : c / 2 * ((A + B) * ‖x‖ * 8) = 4 * (c * ‖x‖) * (A + B) := by ring
  have h4 : c / 2 * (B * ‖x‖ * ‖x‖ * (12 * (4 * c))) ≤ (c * ‖x‖) * B := by
    have e4 : c / 2 * (B * ‖x‖ * ‖x‖ * (12 * (4 * c))) = 24 * (c * ‖x‖) * B * (c * ‖x‖) := by
      ring
    have := mul_le_mul_of_nonneg_left hcn (by positivity : 0 ≤ 24 * (c * ‖x‖) * B)
    have : 0 ≤ c * ‖x‖ * B := by positivity
    linarith
  have hε : 2 * A + 11 * (c * ‖x‖) * (A + B) = A * 2 + 2 * (c * ‖x‖) * B +
      4 * (c * ‖x‖) * (A + B) + 4 * (c * ‖x‖) * (A + B) + (c * ‖x‖) * B +
      (3 * (c * ‖x‖) * A + 0 * B) := by ring
  have hext : 0 ≤ 3 * (c * ‖x‖) * A + 0 * B := by positivity
  have : c / 2 * ((A + B) * ‖x‖ * 8 + B * ‖x‖ * ‖x‖ * (12 * (4 * c))) =
      c / 2 * ((A + B) * ‖x‖ * 8) + c / 2 * (B * ‖x‖ * ‖x‖ * (12 * (4 * c))) := by ring
  linarith

/-- The derivatives of the vertical component in
`abs_rescaledVelocity_sub_planarStreamVelocity_le`. -/
private theorem abs_partialDeriv_rescaledVelocity_one_sub_le (hc : 0 < c)
    (hφ : ContDiff ℝ 2 φ) {ψ : ℝ^2 → ℝ} {x : ℝ^2} (hx1 : 0 < x 1)
    (hx : ‖x‖ < cutoffRadius c 4) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP0 : |(∂[(0 : Fin 2)] (nearStream c φ)) x| ≤ (A + B) * x 1)
    (hdd : ∀ k l : Fin 2,
      |(∂[l] (∂[k] (nearStream c φ))) x - (∂[l] (∂[k] ψ)) x| ≤ A)
    (hψd : ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) x| ≤ B) (k : Fin 2) :
    |(∂[k] fun y ↦ rescaledVelocity c φ y 1) x - (∂[k] fun y ↦ planarStreamVelocity ψ y 1) x| ≤
      2 * A + 11 * (c * ‖x‖) * (A + B) := by
  obtain ⟨hw0, hw2, hdw⟩ := inverseFactor_bounds hc hx
  have hw1 := abs_inverseFactor_sub_one_le_of_norm_lt hc hx hx1.le
  have hxn1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hcx1 : c * x 1 ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hxn1 hc.le
  have hcn0 : 0 ≤ c * ‖x‖ := mul_nonneg hc.le (norm_nonneg x)
  have hpv : (∂[k] fun y ↦ planarStreamVelocity ψ y 1) x = (∂[k] (∂[(0 : Fin 2)] ψ)) x := by
    have : (fun y ↦ planarStreamVelocity ψ y 1) = ∂[(0 : Fin 2)] ψ := by
      funext y; simp
    rw [this]
  rw [partialDeriv_rescaledVelocity_one hc hφ hx k, hpv]
  set w := inverseFactor c x with hwdef
  set dw := (∂[k] (inverseFactor c)) x
  set a := (∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x
  set b := (∂[k] (∂[(0 : Fin 2)] ψ)) x
  set p0 := (∂[(0 : Fin 2)] (nearStream c φ)) x
  have e : a * w + p0 * dw - b = (a - b) * w + b * (w - 1) + p0 * dw := by ring
  rw [e]
  have t1 : |(a - b) * w| ≤ A * 2 := by
    rw [abs_mul, abs_of_pos hw0]
    exact mul_le_mul (hdd 0 k) hw2 hw0.le hA
  have t2 : |b * (w - 1)| ≤ B * (2 * (c * x 1)) := by
    rw [abs_mul]; exact mul_le_mul (hψd 0 k) hw1 (abs_nonneg _) hB
  have t3 : |p0 * dw| ≤ (A + B) * x 1 * (4 * c) := by
    rw [abs_mul]; exact mul_le_mul hP0 (hdw k) (abs_nonneg _) (by positivity)
  have hsum : |(a - b) * w + b * (w - 1) + p0 * dw| ≤
      |(a - b) * w| + |b * (w - 1)| + |p0 * dw| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have h1 : B * (2 * (c * x 1)) ≤ 2 * (c * ‖x‖) * B := by
    have := mul_le_mul_of_nonneg_left hcx1 (by positivity : 0 ≤ 2 * B)
    linarith
  have h2 : (A + B) * x 1 * (4 * c) ≤ 4 * (c * ‖x‖) * (A + B) := by
    have := mul_le_mul_of_nonneg_left hcx1 (by positivity : 0 ≤ 4 * (A + B))
    have e2 : (A + B) * x 1 * (4 * c) = 4 * (A + B) * (c * x 1) := by ring
    linarith
  have hε : 2 * A + 11 * (c * ‖x‖) * (A + B) = A * 2 + 2 * (c * ‖x‖) * B +
      4 * (c * ‖x‖) * (A + B) + (7 * (c * ‖x‖) * A + 5 * (c * ‖x‖) * B) := by ring
  have hext : 0 ≤ 7 * (c * ‖x‖) * A + 5 * (c * ‖x‖) * B := by positivity
  linarith

/-- **The 3D velocity against the planar velocity of `ψ`** at a point `x` of the quadrant in
`B(0, R₄)`: if the near stream `P` of `φ` and `ψ` satisfy `|∂₁P - ∂₁ψ| ≤ A x₀`,
`|∂₀P - ∂₀ψ| ≤ A x₁`, `|∂ₗ∂ₖP - ∂ₗ∂ₖψ| ≤ A`, and `|∂₁ψ| ≤ B x₀`, `|∂₀ψ| ≤ B x₁`, `|∂ₗ∂ₖψ| ≤ B`,
`|P| ≤ B x₀ x₁` at `x`, then with `ε = 2A + 11 C_l |x| (A + B)` the 3D velocity `u` of `φ` and
`∇^⊥ψ` satisfy `|u₀ - (∇^⊥ψ)₀| ≤ ε x₀`, `|u₁ - (∇^⊥ψ)₁| ≤ ε x₁` and
`|∂ₖuⱼ - ∂ₖ(∇^⊥ψ)ⱼ| ≤ ε`.

This reduces the comparison of the velocities to a comparison of the streams, at one point and
for any `ψ`. Proof: the formulas of `u`, `v` and their gradients on the disc; each difference is
a derivative of `P - ψ` times `w ≤ 2`, a derivative of `ψ` times `w - 1 = O(C_l x₁)`, and terms
with an explicit factor `C_l`. -/
theorem abs_rescaledVelocity_sub_planarStreamVelocity_le (hc : 0 < c) (hφ : ContDiff ℝ 2 φ)
    {ψ : ℝ^2 → ℝ} {x : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx : ‖x‖ < cutoffRadius c 4)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x - (∂[(1 : Fin 2)] ψ) x| ≤ A * x 0)
    (hd0 : |(∂[(0 : Fin 2)] (nearStream c φ)) x - (∂[(0 : Fin 2)] ψ) x| ≤ A * x 1)
    (hdd : ∀ k l : Fin 2,
      |(∂[l] (∂[k] (nearStream c φ))) x - (∂[l] (∂[k] ψ)) x| ≤ A)
    (hψ1 : |(∂[(1 : Fin 2)] ψ) x| ≤ B * x 0) (hψ0 : |(∂[(0 : Fin 2)] ψ) x| ≤ B * x 1)
    (hψd : ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) x| ≤ B)
    (hP : |nearStream c φ x| ≤ B * x 0 * x 1) :
    |rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0| ≤
        (2 * A + 11 * (c * ‖x‖) * (A + B)) * x 0 ∧
      |rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1| ≤
        (2 * A + 11 * (c * ‖x‖) * (A + B)) * x 1 ∧
      ∀ k j : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y j) x -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) x| ≤
        2 * A + 11 * (c * ‖x‖) * (A + B) := by
  have hxn0 : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hxn1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hP1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x| ≤ (A + B) * x 0 := by
    have := abs_sub_abs_le_abs_sub ((∂[(1 : Fin 2)] (nearStream c φ)) x) ((∂[(1 : Fin 2)] ψ) x)
    have e : (A + B) * x 0 = A * x 0 + B * x 0 := by ring
    linarith
  have hP0 : |(∂[(0 : Fin 2)] (nearStream c φ)) x| ≤ (A + B) * x 1 := by
    have := abs_sub_abs_le_abs_sub ((∂[(0 : Fin 2)] (nearStream c φ)) x) ((∂[(0 : Fin 2)] ψ) x)
    have e : (A + B) * x 1 = A * x 1 + B * x 1 := by ring
    linarith
  have hAB : 0 ≤ A + B := add_nonneg hA hB
  have hPk : ∀ k : Fin 2, |(∂[k] (nearStream c φ)) x| ≤ (A + B) * ‖x‖ := by
    intro k
    fin_cases k
    · exact hP0.trans (mul_le_mul_of_nonneg_left hxn1 hAB)
    · exact hP1.trans (mul_le_mul_of_nonneg_left hxn0 hAB)
  have hPx : |nearStream c φ x| ≤ B * ‖x‖ * ‖x‖ := by
    have h01 : x 0 * x 1 ≤ ‖x‖ * ‖x‖ := mul_le_mul hxn0 hxn1 hx1.le (norm_nonneg x)
    have := mul_le_mul_of_nonneg_left h01 hB
    have e1 : B * x 0 * x 1 = B * (x 0 * x 1) := by ring
    have e2 : B * ‖x‖ * ‖x‖ = B * (‖x‖ * ‖x‖) := by ring
    linarith
  refine ⟨abs_rescaledVelocity_zero_sub_le hc hφ hx0 hx1 hx hA hB hd1 hψ1 hP,
    abs_rescaledVelocity_one_sub_le hc hφ hx1 hx hA hB hd0 hψ0, fun k j ↦ ?_⟩
  fin_cases j
  · exact abs_partialDeriv_rescaledVelocity_zero_sub_le hc hφ hx0 hx1 hx hA hB hP1 hPk hPx hdd
      hψd k
  · exact abs_partialDeriv_rescaledVelocity_one_sub_le hc hφ hx1 hx hA hB hP0 hdd hψd k

/-! ### The comparison for `X₁` sources -/

/-- **The first and second partial derivatives of a difference** `f - g` whose germ at `x` is the
germ of `h + k`, for functions `C²` at `x`. -/
theorem partialDeriv_sub_eq_add_of_eventuallyEq {f g h k : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (hk : ContDiffAt ℝ 2 k x) (hev : (fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ h y + k y)
    (i : Fin 2) :
    (∂[i] f) x - (∂[i] g) x = (∂[i] h) x + (∂[i] k) x ∧
      ∀ j : Fin 2, (∂[j] (∂[i] f)) x - (∂[j] (∂[i] g)) x =
        (∂[j] (∂[i] h)) x + (∂[j] (∂[i] k)) x := by
  have first : ∀ y, ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y → ContDiffAt ℝ 2 h y →
      ContDiffAt ℝ 2 k y → (fun y ↦ f y - g y) =ᶠ[𝓝 y] (fun y ↦ h y + k y) →
      (∂[i] f) y - (∂[i] g) y = (∂[i] h) y + (∂[i] k) y := by
    intro y hfy hgy hhy hky hevy
    rw [← partialDeriv_sub (hfy.differentiableAt (by norm_num))
        (hgy.differentiableAt (by norm_num)), partialDeriv_congr_nhds i hevy,
      partialDeriv_add (hhy.differentiableAt (by norm_num)) (hky.differentiableAt (by norm_num))]
  refine ⟨first x hf hg hh hk hev, fun j ↦ ?_⟩
  have hev' : (fun y ↦ (∂[i] f) y - (∂[i] g) y) =ᶠ[𝓝 x]
      fun y ↦ (∂[i] h) y + (∂[i] k) y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp),
      hk.eventually (by simp), hev.eventually_nhds] with y hfy hgy hhy hky hevy
    exact first y hfy hgy hhy hky hevy
  have d : ∀ {F : ℝ^2 → ℝ}, ContDiffAt ℝ 2 F x → DifferentiableAt ℝ (∂[i] F) x := fun hF ↦
    (hF.partialDeriv (k := 1) i (by norm_num)).differentiableAt (by norm_num)
  rw [← partialDeriv_sub (d hf) (d hg), partialDeriv_congr_nhds j hev',
    partialDeriv_add (d hh) (d hk)]

/-- `|d + s κ| ≤ (a + b K) t` from `|d| ≤ a t`, `|κ| ≤ K t` and `|s| ≤ b`. -/
private theorem abs_add_mul_le_of_le {d κ s a b K t : ℝ} (hd : |d| ≤ a * t) (hκ : |κ| ≤ K * t)
    (hs : |s| ≤ b) : |d + s * κ| ≤ (a + b * K) * t := by
  have h1 : |s * κ| ≤ b * (K * t) := by
    rw [abs_mul]; exact mul_le_mul hs hκ (abs_nonneg _) ((abs_nonneg s).trans hs)
  calc |d + s * κ| ≤ |d| + |s * κ| := abs_add_le _ _
    _ ≤ a * t + b * (K * t) := add_le_add hd h1
    _ = (a + b * K) * t := by ring

/-- The constant of the final bound in `exists_rescaledVelocity_sub_planarStreamVelocity_le`. -/
private theorem velocity_constant_le {A B C₂ C₃ M c S n ρ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hM : 0 ≤ M) (hcS : 0 ≤ c * S) (hcn0 : 0 ≤ c * n) (hcn : c * n ≤ 1 / 256) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hA : A = C₃ * M * (c * S) * ρ) (hB : B = C₂ * M * ρ) :
    2 * A + 11 * (c * n) * (A + B) ≤ (6 * C₃ + 11 * C₂) * M * (c * S + c * n * ρ) := by
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAS : A ≤ C₃ * M * (c * S) := by
    rw [hA]; exact mul_le_of_le_one_right (by positivity) hρ1
  have h11 : 11 * (c * n) * A ≤ A := by
    have : 11 * (c * n) ≤ 1 := by linarith
    calc 11 * (c * n) * A ≤ 1 * A := mul_le_mul_of_nonneg_right this hA0
      _ = A := one_mul A
  have hBn : 11 * (c * n) * B = 11 * C₂ * M * (c * n * ρ) := by rw [hB]; ring
  have hpos1 : 0 ≤ 6 * C₃ * M * (c * n * ρ) := by positivity
  have hpos2 : 0 ≤ 11 * C₂ * M * (c * S) := by positivity
  have e : (6 * C₃ + 11 * C₂) * M * (c * S + c * n * ρ) =
      6 * C₃ * M * (c * S) + 11 * C₂ * M * (c * n * ρ) +
        (6 * C₃ * M * (c * n * ρ) + 11 * C₂ * M * (c * S)) := by ring
  have e2 : 2 * A + 11 * (c * n) * (A + B) = 2 * A + 11 * (c * n) * A + 11 * (c * n) * B := by
    ring
  rw [e, e2, hBn]
  have h3 : 3 * A ≤ 6 * C₃ * M * (c * S) := by
    have : 0 ≤ C₃ * M * (c * S) := by positivity
    linarith only [hAS, this]
  linarith only [h11, h3, hpos1, hpos2]

/-- The local bounds of `exists_rescaledVelocity_sub_planarStreamVelocity_le` at one point, from
the decay bounds of the quadrant potentials of `ω`, `Ω` and `Ω - ω` and the bounds of `κ`. -/
private theorem rescaledVelocity_sub_le_of_streams {c S M Cd C₁ K : ℝ} {φ ψ D Pω PΩ : ℝ^2 → ℝ}
    (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) (hc1 : c ≤ 1) (hS1 : 1 ≤ S) (hM0 : 0 ≤ M) (hCd : 0 ≤ Cd)
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) {x : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hxR : ‖x‖ < cutoffRadius c 4)
    (hcmp : ∀ i : Fin 2, (∂[i] (nearStream c φ)) x - (∂[i] ψ) x =
        (∂[i] D) x + (∂[i] (streamCorrection c φ)) x ∧
      ∀ j : Fin 2, (∂[j] (∂[i] (nearStream c φ))) x - (∂[j] (∂[i] ψ)) x =
        (∂[j] (∂[i] D)) x + (∂[j] (∂[i] (streamCorrection c φ))) x)
    (hψd1 : ∀ i : Fin 2, (∂[i] ψ) x = (∂[i] Pω) x)
    (hψd2 : ∀ i j : Fin 2, (∂[j] (∂[i] ψ)) x = (∂[j] (∂[i] Pω)) x)
    (hPx : nearStream c φ x = PΩ x + streamCorrection c φ x)
    (hω2 : ∀ k l : Fin 2, |(∂[l] (∂[k] Pω)) x| ≤ Cd * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hω1 : |(∂[(1 : Fin 2)] Pω) x| ≤ Cd * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hω0 : |(∂[(0 : Fin 2)] Pω) x| ≤ Cd * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hΩv : |PΩ x| ≤ Cd * (C₁ * M) * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hD2 : ∀ k l : Fin 2, |(∂[l] (∂[k] D)) x| ≤
      Cd * (C₁ * c * S * M) * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hD1 : |(∂[(1 : Fin 2)] D) x| ≤ Cd * (C₁ * c * S * M) * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hD0 : |(∂[(0 : Fin 2)] D) x| ≤ Cd * (C₁ * c * S * M) * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hκ2 : ∀ k l : Fin 2, |(∂[l] (∂[k] correctionProfile)) x| ≤ K * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hκ1 : |(∂[(1 : Fin 2)] correctionProfile) x| ≤ K * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hκ0 : |(∂[(0 : Fin 2)] correctionProfile) x| ≤ K * |x 1| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hκv : |correctionProfile x| ≤ K * |x 0| * |x 1| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))
    (hφxy : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ C₁ * M) :
    |rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0| ≤
        (6 * (Cd * C₁ + C₁ * K) + 11 * (Cd * (1 + C₁) + C₁ * K)) * M *
          (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) * x 0 ∧
      |rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1| ≤
        (6 * (Cd * C₁ + C₁ * K) + 11 * (Cd * (1 + C₁) + C₁ * K)) * M *
          (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) * x 1 ∧
      ∀ k j : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y j) x -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) x| ≤
        (6 * (Cd * C₁ + C₁ * K) + 11 * (Cd * (1 + C₁) + C₁ * K)) * M *
          (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) := by
  set ρ := (1 + ‖x‖) ^ (-(1 / 32) : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hax0 : |x 0| = x 0 := abs_of_pos hx0
  have hax1 : |x 1| = x 1 := abs_of_pos hx1
  set C₂ := Cd * (1 + C₁) + C₁ * K with hC₂
  set C₃ := Cd * C₁ + C₁ * K with hC₃
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  set s := -(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0) with hsdef
  have hΨ₂ : streamCorrection c φ = fun y ↦ s * correctionProfile y := rfl
  have hs : |s| ≤ c ^ 2 * (C₁ * M) := by
    rw [hsdef, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 3 / 4 * c ^ 2)]
    have h1 := mul_le_mul_of_nonneg_left hφxy (by positivity : 0 ≤ 3 / 4 * c ^ 2)
    have h2 : 3 / 4 * c ^ 2 * (C₁ * M) ≤ c ^ 2 * (C₁ * M) := by
      have : 0 ≤ c ^ 2 * (C₁ * M) := by positivity
      linarith
    exact h1.trans h2
  have hc2 : c ^ 2 ≤ c * S := by
    have := mul_le_mul_of_nonneg_left (hc1.trans hS1) hc.le
    rw [sq]; exact this
  have hsS : |s| ≤ C₁ * M * (c * S) := by
    have := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ C₁ * M)
    linarith only [hs, this]
  have hs1 : |s| ≤ C₁ * M := by
    have : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ C₁ * M)
    linarith only [hs, this]
  have hΨd1 : ∀ i : Fin 2, (∂[i] (streamCorrection c φ)) x = s * (∂[i] correctionProfile) x := by
    intro i; rw [hΨ₂, PDE.partialDeriv_const_mul_fun]
  have hΨd2 : ∀ i j : Fin 2, (∂[j] (∂[i] (streamCorrection c φ))) x =
      s * (∂[j] (∂[i] correctionProfile)) x := by
    intro i j; rw [hΨ₂, PDE.partialDeriv_const_mul_fun, PDE.partialDeriv_const_mul_fun]
  set A := C₃ * M * (c * S) * ρ with hA
  set B := C₂ * M * ρ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hAt : ∀ t : ℝ, 0 ≤ t → (Cd * (C₁ * c * S * M) * ρ + C₁ * M * (c * S) * (K * ρ)) * t =
      A * t := by intro t _; rw [hA, hC₃]; ring
  have hd1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x - (∂[(1 : Fin 2)] ψ) x| ≤ A * x 0 := by
    rw [(hcmp 1).1, hΨd1 1, ← hAt (x 0) hx0.le]
    exact abs_add_mul_le_of_le (hD1.trans_eq (by rw [hax0]; ring))
      (hκ1.trans_eq (by rw [hax0]; ring)) hsS
  have hd0 : |(∂[(0 : Fin 2)] (nearStream c φ)) x - (∂[(0 : Fin 2)] ψ) x| ≤ A * x 1 := by
    rw [(hcmp 0).1, hΨd1 0, ← hAt (x 1) hx1.le]
    exact abs_add_mul_le_of_le (hD0.trans_eq (by ring)) (hκ0.trans_eq (by rw [hax1]; ring)) hsS
  have hdd : ∀ k l : Fin 2,
      |(∂[l] (∂[k] (nearStream c φ))) x - (∂[l] (∂[k] ψ)) x| ≤ A := by
    intro k l
    rw [(hcmp k).2 l, hΨd2 k l, ← mul_one A, ← hAt 1 zero_le_one]
    exact abs_add_mul_le_of_le ((hD2 k l).trans_eq (by ring)) ((hκ2 k l).trans_eq (by ring)) hsS
  have hCdC₂ : Cd * M * ρ ≤ B := by
    rw [hB, hC₂]
    have : Cd ≤ Cd * (1 + C₁) + C₁ * K := by
      have e : Cd * (1 + C₁) + C₁ * K = Cd + (Cd * C₁ + C₁ * K) := by ring
      have : 0 ≤ Cd * C₁ + C₁ * K := by positivity
      linarith only [e, this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hM0) hρ0
  have hψ1 : |(∂[(1 : Fin 2)] ψ) x| ≤ B * x 0 := by
    rw [hψd1 1]
    calc _ ≤ Cd * M * |x 0| * ρ := hω1
      _ = Cd * M * ρ * x 0 := by rw [hax0]; ring
      _ ≤ B * x 0 := mul_le_mul_of_nonneg_right hCdC₂ hx0.le
  have hψ0 : |(∂[(0 : Fin 2)] ψ) x| ≤ B * x 1 := by
    rw [hψd1 0]
    calc _ ≤ Cd * M * x 1 * ρ := hω0
      _ = Cd * M * ρ * x 1 := by ring
      _ ≤ B * x 1 := mul_le_mul_of_nonneg_right hCdC₂ hx1.le
  have hψd : ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) x| ≤ B := by
    intro k l
    rw [hψd2 k l]
    exact (hω2 k l).trans hCdC₂
  have hP : |nearStream c φ x| ≤ B * x 0 * x 1 := by
    rw [hPx, hΨ₂]
    have h := abs_add_mul_le_of_le (t := x 0 * x 1 * ρ) (a := Cd * (C₁ * M)) (b := C₁ * M)
      (K := K) (d := PΩ x) (κ := correctionProfile x) (s := s)
      (hΩv.trans_eq (by rw [hax0]; ring)) (hκv.trans_eq (by rw [hax0, hax1]; ring)) hs1
    refine h.trans (le_of_eq_of_le (by ring) (?_ : (Cd * C₁ + C₁ * K) * M * ρ * (x 0 * x 1) ≤
      B * x 0 * x 1))
    have hle : (Cd * C₁ + C₁ * K) * M * ρ ≤ B := by
      rw [hB, hC₂]
      have : Cd * C₁ + C₁ * K ≤ Cd * (1 + C₁) + C₁ * K := by
        have e : Cd * (1 + C₁) + C₁ * K = Cd + (Cd * C₁ + C₁ * K) := by ring
        linarith only [e, hCd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hM0) hρ0
    have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ x 0 * x 1)
    linarith only [this]
  obtain ⟨h0, h1, hk⟩ := abs_rescaledVelocity_sub_planarStreamVelocity_le hc hφ hx0 hx1 hxR hA0
    hB0 hd1 hd0 hdd hψ1 hψ0 hψd hP
  have hfin := velocity_constant_le (n := ‖x‖) hC₂0 hC₃0 hM0 (by positivity)
    (mul_nonneg hc.le (norm_nonneg x)) (mul_norm_le_of_norm_lt hc hxR) hρ0 hρ1 hA hB
  exact ⟨h0.trans (mul_le_mul_of_nonneg_right hfin hx0.le),
    h1.trans (mul_le_mul_of_nonneg_right hfin hx1.le), fun k j ↦ (hk k j).trans hfin⟩

/-- **The germ of `P - ψ`** at a point of the open upper half-plane: with the half-plane streams of
`ω`, of the main source `Ω` and of `Ω - ω`, the first and second derivatives of `P - ψ` at `x` are
those of `(-Δ)⁻¹(Ω - ω) + Ψ₂`, those of `ψ` are those of `(-Δ)⁻¹ω`, and
`P(x) = (-Δ)⁻¹Ω(x) + Ψ₂(x)`. Here `(-Δ)⁻¹` is the quadrant potential. This identifies the
difference of the streams, so that (6.42) for `Ω - ω` bounds it. Proof: `ψ` and the potential of
`ω` are two half-plane streams of `ω`, so they agree on the closed half-plane; the main stream
has the germ of the potential of `Ω`; and the difference of the potentials of `Ω` and `ω` is the
potential of `Ω - ω`, by the same uniqueness. -/
theorem nearStream_sub_eq {c S : ℝ} {ω φ ψ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hψ : IsHalfPlaneStream ω ψ)
    (hω : IsHalfPlaneStream ω (quadrantPotential ω))
    (hΩ : IsHalfPlaneStream (mainSource c ω φ) (quadrantPotential (mainSource c ω φ)))
    (hD : IsHalfPlaneStream (fun z ↦ mainSource c ω φ z - ω z)
      (quadrantPotential (fun z ↦ mainSource c ω φ z - ω z)))
    {x : ℝ^2} (hx1 : 0 < x 1) :
    (∀ i : Fin 2, (∂[i] (nearStream c φ)) x - (∂[i] ψ) x =
        (∂[i] (quadrantPotential (fun z ↦ mainSource c ω φ z - ω z))) x +
          (∂[i] (streamCorrection c φ)) x ∧
      ∀ j : Fin 2, (∂[j] (∂[i] (nearStream c φ))) x - (∂[j] (∂[i] ψ)) x =
        (∂[j] (∂[i] (quadrantPotential (fun z ↦ mainSource c ω φ z - ω z)))) x +
          (∂[j] (∂[i] (streamCorrection c φ))) x) ∧
      (∀ i : Fin 2, (∂[i] ψ) x = (∂[i] (quadrantPotential ω)) x) ∧
      (∀ i j : Fin 2, (∂[j] (∂[i] ψ)) x = (∂[j] (∂[i] (quadrantPotential ω))) x) ∧
      nearStream c φ x = quadrantPotential (mainSource c ω φ) x + streamCorrection c φ x := by
  have hc := hS.scale_pos
  have hφ := hS.stream.contDiff
  set Ω := mainSource c ω φ with hΩdef
  have hH : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show x ∈ upperHalfPlane from hx1)
  have hψq : ψ =ᶠ[𝓝 x] quadrantPotential ω :=
    Filter.mem_of_superset hH fun y hy ↦ hψ.eqOn hω hy
  have hΨq : mainStream c φ =ᶠ[𝓝 x] quadrantPotential Ω := mainStream_eventuallyEq hS hx1
  have hsub := (hΩ.sub hω).eqOn hD
  have hlin' : (fun y ↦ quadrantPotential Ω y - quadrantPotential ω y) =ᶠ[𝓝 x]
      quadrantPotential (fun z ↦ Ω z - ω z) :=
    Filter.mem_of_superset hH fun y hy ↦ hsub hy
  have hgerm : (fun y ↦ nearStream c φ y - ψ y) =ᶠ[𝓝 x]
      fun y ↦ quadrantPotential (fun z ↦ Ω z - ω z) y + streamCorrection c φ y := by
    filter_upwards [hψq, hΨq, hlin'] with y h1 h2 h3
    simp only [nearStream]
    rw [h1, h2, ← h3]
    ring
  exact ⟨partialDeriv_sub_eq_add_of_eventuallyEq (contDiff_nearStream hc hφ).contDiffAt
      (hψ.contDiffOn.contDiffAt hH) (hD.contDiffOn.contDiffAt hH)
      (contDiff_streamCorrection c φ 2).contDiffAt hgerm,
    fun i ↦ partialDeriv_congr_nhds i hψq,
    fun i j ↦ partialDeriv_congr_nhds j (hψq.partialDeriv i),
    by simp only [nearStream, hΨq.self_of_nhds]⟩

/-- **The 3D velocity of an `X₁` source against the planar velocity of its half-plane streams**,
Part I, Sections 6.4.4 and 6.4.9: there are `ν > 0` and `C` such that for a rescaled stream `φ`
of `ω` with support size `S`, `C_l (1 + S) < ν`, `‖ω‖_{X₁} ≤ M`, `|ω(y)| ≤ M |y|`, and every
half-plane stream `ψ` of `ω`, at every point `x` of the quadrant with `|x| < R₄`, the 3D velocity
`u` of `φ` and `∇^⊥ψ` differ by at most `ε x₀`, `ε x₁` and `ε` in the two components and in the
first derivatives, `ε = C M (C_l S + C_l |x| ⟨x⟩^{-1/32})`. The differences are the planar velocity
of `Ω - ω` (the main source `Ω` of (6.40), `‖Ω - ω‖_{X₁} ≲ C_l S M` by (6.42)), the correction
`Ψ₂ = O(C_l² M)` and the factor `r^{-1/2} - 1 = O(C_l x₁)`. -/
theorem exists_rescaledVelocity_sub_planarStreamVelocity_le :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ ⦃c S M : ℝ⦄ ⦃ω φ ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν → 0 ≤ M →
      sourceNorm ω ≤ ENNReal.ofReal M → (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
      IsHalfPlaneStream ω ψ → ∀ x : ℝ^2, 0 < x 0 → 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
        |rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0| ≤
            C * M * (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) * x 0 ∧
          |rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1| ≤
            C * M * (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) * x 1 ∧
          ∀ k j : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y j) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) x| ≤
            C * M * (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) := by
  obtain ⟨ν, C₁, hν, hν32, hC₁, hchain⟩ := exists_mainSource_chain
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  obtain ⟨K, hK, hκ⟩ := exists_bound_correctionProfile
  refine ⟨ν, 6 * (Cd * C₁ + C₁ * K) + 11 * (Cd * (1 + C₁) + C₁ * K), hν, by positivity,
    fun c S M ω φ ψ hS hcS hM0 hω hlin hψ x hx0 hx1 hxR ↦ ?_⟩
  have hc := hS.scale_pos
  obtain ⟨hφxy, -, hΩ, hdiff⟩ := hchain hS hcS hM0 hω
  set Ω := mainSource c ω φ with hΩdef
  have hωs : IsSource ω M := hS.isSource hM0 hω
  have hDs : IsSource (fun y ↦ Ω y - ω y) (C₁ * c * S * M) := by
    refine ⟨by have := hS.one_le; positivity,
      (continuous_mainSource hS).continuousOn.sub hS.continuous.continuousOn,
      fun y hy ↦ ?_, hdiff⟩
    simp only [hΩdef]
    rw [mainSource_coordinateReflection hS hy, hS.odd y hy]
    ring
  obtain ⟨hω2, hω1, hω0, -⟩ := hdec hωs x hx1
  obtain ⟨-, -, -, hΩv⟩ := hdec hΩ x hx1
  obtain ⟨hD2, hD1, hD0, -⟩ := hdec hDs x hx1
  obtain ⟨hκ2, hκ1, hκ0, hκv⟩ := hκ x
  obtain ⟨hcmp, hψd1, hψd2, hPx⟩ := nearStream_sub_eq hS hψ hωs.isHalfPlaneStream
    hΩ.isHalfPlaneStream hDs.isHalfPlaneStream hx1
  exact rescaledVelocity_sub_le_of_streams hc hS.stream.contDiff (hS.scale_le_one hν32 hcS)
    hS.one_le hM0 hCd hC₁ hK hx0 hx1 hxR hcmp hψd1 hψd2 hPx hω2 hω1 hω0 hΩv hD2 hD1 hD0 hκ2 hκ1
    hκ0 hκv hφxy

/-- **The 3D velocity of a source of the weighted class against the planar velocity of its
half-plane streams**: the form of `exists_rescaledVelocity_sub_planarStreamVelocity_le` for
`‖|x|²/⟨x⟩² ω‖_{X₁} ≤ M` and `|ω(y)| ≤ M |y|`, the class of the perturbation vorticity, whose
finite-rank part has the jet `x y` at the origin and so is not an `X₁` source; (6.42) holds in the
weighted form (`exists_sourceNorm_weight_mainSource_sub_le`) and the quadrant potentials obey the
weighted decay (6.59), (6.61a) (`exists_decay_of_mul`). -/
theorem exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ ⦃c S M : ℝ⦄ ⦃ω φ ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν → 0 ≤ M →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
      (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
      IsHalfPlaneStream ω ψ → ∀ x : ℝ^2, 0 < x 0 → 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
        |rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0| ≤
            C * M * (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) * x 0 ∧
          |rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1| ≤
            C * M * (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) * x 1 ∧
          ∀ k j : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y j) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) x| ≤
            C * M * (c * S + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) := by
  obtain ⟨ν, C₀, hν, hν32, hC₀, hJ⟩ := exists_sourceNorm_weight_mainSource_sub_le
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_mul
  obtain ⟨Cm, hCm, hΨ⟩ := exists_decay_mainStream_of_mul
  obtain ⟨K, hK, hκ⟩ := exists_bound_correctionProfile
  set C₁ := C₀ * (1 + Cm) with hC₁def
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨ν, 6 * (Cd * C₁ + C₁ * K) + 11 * (Cd * (1 + C₁) + C₁ * K), hν, by positivity,
    fun c S M ω φ ψ hS hcS hM0 hω hlin hψ x hx0 hx1 hxR ↦ ?_⟩
  have hc := hS.scale_pos
  obtain ⟨hdiff, hΩn⟩ := hJ hS hcS hω hlin
  set Ω := mainSource c ω φ with hΩdef
  have hCC : C₀ ≤ C₁ := le_mul_of_one_le_right hC₀ (by linarith)
  have hS1 := hS.one_le
  have hcS0 : 0 ≤ c * S := by positivity
  -- the three sources
  have hωc : ContinuousOn ω {y | 0 ≤ y 1} := hS.continuous.continuousOn
  have hΩc : ContinuousOn Ω {y | 0 ≤ y 1} := (continuous_mainSource hS).continuousOn
  have hΩo : IsTangentiallyOdd Ω := fun y hy ↦ mainSource_coordinateReflection hS hy
  have hDc : ContinuousOn (fun z ↦ Ω z - ω z) {y | 0 ≤ y 1} := hΩc.sub hωc
  have hDo : IsTangentiallyOdd fun z ↦ Ω z - ω z :=
    fun y hy ↦ by simp only [hΩo y hy, hS.odd y hy]; ring
  have hΩn' : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * Ω x) ≤ ENNReal.ofReal (C₁ * M) :=
    hΩn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC hM0))
  have hDn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (fun z ↦ Ω z - ω z) x) ≤
      ENNReal.ofReal (C₁ * c * S * M) := by
    refine hdiff.trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_right hCC (by positivity : 0 ≤ c * S * M)
    linarith only [this]
  have hM₁ : 0 ≤ C₁ * M := by positivity
  have hM₂ : 0 ≤ C₁ * c * S * M := by positivity
  obtain ⟨hω2, hω1, hω0, -⟩ := hdec hM0 hωc hS.odd hω x hx1
  obtain ⟨-, -, -, hΩv⟩ := hdec hM₁ hΩc hΩo hΩn' x hx1
  obtain ⟨hD2, hD1, hD0, -⟩ := hdec hM₂ hDc hDo hDn x hx1
  obtain ⟨hκ2, hκ1, hκ0, hκv⟩ := hκ x
  -- the coefficient of the correction
  have hφxy : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ C₁ * M := by
    refine abs_mixedDeriv_zero_le_of_bound hS fun y hy ↦ ?_
    have h := ((hΨ hS (mul_nonneg hC₀ hM0) hΩn y hy).1 1 0)
    have hρ1 : (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    have h2 : Cm * (C₀ * M) * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ Cm * (C₀ * M) :=
      mul_le_of_le_one_right (by positivity) hρ1
    have h3 : Cm * (C₀ * M) ≤ C₁ * M := by
      have : C₁ * M = C₀ * M + Cm * (C₀ * M) := by rw [hC₁def]; ring
      have : 0 ≤ C₀ * M := by positivity
      linarith only [this, ‹C₁ * M = C₀ * M + Cm * (C₀ * M)›]
    exact h.trans (h2.trans h3)
  obtain ⟨hcmp, hψd1, hψd2, hPx⟩ := nearStream_sub_eq hS hψ
    (isHalfPlaneStream_quadrantPotential_of_mul hM0 hωc hS.odd hω)
    (isHalfPlaneStream_quadrantPotential_of_mul hM₁ hΩc hΩo hΩn')
    (isHalfPlaneStream_quadrantPotential_of_mul hM₂ hDc hDo hDn) hx1
  exact rescaledVelocity_sub_le_of_streams hc hS.stream.contDiff (hS.scale_le_one hν32 hcS)
    hS.one_le hM0 hCd hC₁ hK hx0 hx1 hxR hcmp hψd1 hψd2 hPx hω2 hω1 hω0 hΩv hD2 hD1 hD0 hκ2 hκ1
    hκ0 hκv hφxy

end Euler.BoundaryBlowup
