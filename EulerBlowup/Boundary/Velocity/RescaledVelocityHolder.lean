/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityBounds
public import EulerBlowup.Boundary.Velocity.HessianHolder
public import EulerBlowup.Boundary.Velocity.MainTermsWeighted

/-!
# Hölder bounds of the 3D velocity near the origin (Part I, (6.62b), (6.62c))

## Motivation

The energy contains Hölder seminorms, so the velocity gradient must be estimated at pairs of
points. Is the gradient of the 3D velocity near the wall `1/2`-Hölder, with a constant given by
the norms of the main source? (step 2 of the Euler outline, the elliptic estimates; question
`bb-euler`)

## The idea

On `B(0, R₄)` the gradient of the 3D velocity is `∂ₖu = -(∂ₖ∂_y P) r^{-1/2} + Lₖ`,
`∂ₖv = (∂ₖ∂_x P) r^{-1/2} + L'ₖ` with `P = Ψ + Ψ₂` (`RescaledVelocity.lean`), where the
lower-order parts `Lₖ`, `L'ₖ` carry a factor `C_l` (`lowerU`, `lowerV`). Their increments between
two points of the open half-plane inside `B(0, R₄)` are `O(C_l |x - z|)`, hence
`O(|x - z|^{1/2})` there, because `C_l |x - z| ≤ |x - z|^{1/2}/8` in the disc when `C_l ≤ 1`. The
top-order term inherits the Hölder bounds of the Hessian of `Ψ`, which is the Hessian of the
quadrant potential of the main source minus a multiple of the Hessian of the smooth profile `κ`:

* (6.62c) `exists_abs_rescaledVelocity_sub_le_of_holder_of_mul`: if the main source is
  `1/2`-Hölder with constant `L` on the closed half-plane and in the weighted class
  `‖w₂ Ω‖_{X₁} ≤ M`, `w₂ = |x|²/(1 + |x|²)`, then `|∇u(x) - ∇u(z)| ≤ C (L + M) |x - z|^{1/2}` for
  `x, z` in the open half-plane with `|x|, |z| < R₄` (the top order by (6.60));
* (6.62b) `exists_abs_weighted_rescaledVelocity_sub_le` (in `RescaledVelocityWeighted.lean`): if
  `‖Ω‖_{X₁} ≤ M`, then
  `|ψ₁(x) ∇u(x) - ψ₁(z) ∇u(z)| ≤ C M |x - z|^{1/2}` for `1 ≤ |x|, |z| < R₄`, and the same for
  `∇ũ`, `ũ = (u - u_x(0) x, v + u_x(0) y)` (the top order by (6.62a)).

The source bounds are hypotheses on the main source `Ω` of (6.40); (6.42) transfers them to `ω`.

## Main results

* `lowerU`, `lowerV` (definitions): the lower-order parts `Lₖ`, `L'ₖ`, with the identities
  `partialDeriv_rescaledVelocity_zero_eq_lower` and `partialDeriv_rescaledVelocity_one_eq_lower`
  on `B(0, R₄)`.
* `NearStreamBound c φ A` (definition): `|∇²P| ≤ A`, `|P_y| ≤ A |y₀|`, `|P_x| ≤ A |y₁|` and
  `|P| ≤ A |y₀| |y₁|` on the open half-plane inside `B(0, R₄)`. `exists_nearStreamBound_of_mul`
  proves it with `A = C M` for a main source in the weighted class.
* `abs_increments_le`, `abs_lower_sub_le`, `abs_lower_le_mul_norm`: under the near-stream bound,
  the increments of `∇P`, `P`, `r^{-1/2}` and its derivative; then
  `|Lₖ(x) - Lₖ(z)| ≤ 20 A C_l |x - z|`, `|L'ₖ(x) - L'ₖ(z)| ≤ 9 A C_l |x - z|`, and
  `|Lₖ(x)|, |L'ₖ(x)| ≤ 20 A C_l |x|` (**all** `C_l > 0`, `C²` functions `φ` and points of the
  region).
* `exists_abs_rescaledVelocity_sub_le_of_holder_of_mul`: (6.62c) as above, for **all** supported
  rescaled streams with `C_l ≤ 1`.
* `exists_velocityHolder_constants_of_mul`, `exists_velocityHolder_constants`: the near-stream
  bound, the bound of `|φ_xy(0)|` and the bounds and Hölder bounds of `∇²κ` with one constant,
  for a main source in the weighted class and for an `X₁` main source.
* `exists_holder_hessian_correctionProfile`, `hessian_nearStream_eq`: `∇²κ` is bounded and
  `1/2`-Hölder, and `∇²P = ∇²Q - a C_l² φ_xy(0) ∇²κ` on the open half-plane, `Q` the quadrant
  potential of the main source.
* `exists_abs_hessian_sub_le_of_norm_le_two`: for an `X₁` source, the Hessian of its quadrant
  potential is `C M`-Hölder (exponent `1/2`) on the open half-plane inside `|x| ≤ 2` (**all**
  `X₁` sources).
* `exists_abs_weighted_hessian_sub_le_of_one_le`: the `ψ₁`-weighted Hessian is `C M`-Hölder for
  `|x|, |z| ≥ 1` (all `X₁` sources).
* `holderWeight_zero_le_two`, `abs_holderWeight_zero_sub_le_sqrt`, `mul_norm_sub_le_sqrt`:
  `ψ₁ ≤ 2` and `|ψ₁(x) - ψ₁(z)| ≤ 400 |x - z|^{1/2}` outside the unit disc, and
  `C_l |x - z| ≤ |x - z|^{1/2}/8` in `B(0, R₄)` for `C_l ≤ 1`.

## Relations

The top order uses the Hölder bound (6.60) of the Hessian of the quadrant potential
(`exists_abs_hessian_sub_le_of_holder_of_mul`, `HessianExpansion.lean`) and, for the two-point
forms, the corrected Hessian of Lemma 6.12 (`exists_abs_correctedHessian_sub_le`,
`exists_abs_hessian_sub_mixed_sub_le_of_one_le`, `HessianHolder.lean`). The bounds of the near
stream, of `κ` and of `r^{-1/2}` are in `RescaledVelocityBounds.lean`.

`RescaledVelocityEstimates.lean` states (6.62c) in terms of the vorticity.
`RescaledVelocityWeighted.lean` proves (6.62b) from the lower-order bounds of this module, and
`RescaledVelocityHolderComparison.lean` the Hölder comparison with the planar velocity. In
`Stability/`, `Stability/FarXiVelocity.lean`, `Stability/ProfileVelocityHolder.lean` and
`Stability/CouplingSourceVelocity.lean` use the two-point forms of the Hessian.

## What stays open

Nothing in this module. The constants are not computed. The Hölder constant `L` and the weighted
norm `M` of the main source are hypotheses of (6.62c).

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.45)-(6.49), (6.60), (6.62).
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup
open scoped Topology

open PDE (partialDeriv_congr_nhds partialDeriv_const partialDeriv_const_smul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Two-point algebra -/

/-- `|p q - p' q'| ≤ |p - p'| |q| + |p'| |q - q'|`. -/
theorem abs_mul_sub_mul_le' (p q p' q' : ℝ) :
    |p * q - p' * q'| ≤ |p - p'| * |q| + |p'| * |q - q'| := by
  rw [show p * q - p' * q' = (p - p') * q + p' * (q - q') by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])

/-- `|w³ - w'³| ≤ 12 |w - w'|` for `|w|, |w'| ≤ 2`. -/
theorem abs_pow_three_sub_le {w w' : ℝ} (hw : |w| ≤ 2) (hw' : |w'| ≤ 2) :
    |w ^ 3 - w' ^ 3| ≤ 12 * |w - w'| := by
  rw [show w ^ 3 - w' ^ 3 = (w - w') * (w ^ 2 + w * w' + w' ^ 2) by ring, abs_mul, mul_comm]
  gcongr
  calc |w ^ 2 + w * w' + w' ^ 2| ≤ |w ^ 2 + w * w'| + |w' ^ 2| := abs_add_le _ _
    _ ≤ |w ^ 2| + |w * w'| + |w' ^ 2| := by gcongr; exact abs_add_le _ _
    _ = |w| ^ 2 + |w| * |w'| + |w'| ^ 2 := by rw [abs_pow, abs_pow, abs_mul]
    _ ≤ 12 := by nlinarith [abs_nonneg w, abs_nonneg w']

/-! ### The lower-order parts of the velocity gradient -/

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-- The lower-order part `Lₖ = -P_y ∂ₖw + (C_l/2)(∂ₖP w³ + 3 P w² ∂ₖw)` of `∂ₖu`, `w = r^{-1/2}`,
`P = Ψ + Ψ₂`. -/
def lowerU (c : ℝ) (φ : ℝ^2 → ℝ) (k : Fin 2) (x : ℝ^2) : ℝ :=
  -((∂[(1 : Fin 2)] (nearStream c φ)) x * (∂[k] (inverseFactor c)) x) +
    c / 2 * ((∂[k] (nearStream c φ)) x * inverseFactor c x ^ 3 +
      nearStream c φ x * (3 * inverseFactor c x ^ 2 * (∂[k] (inverseFactor c)) x))

/-- The lower-order part `L'ₖ = P_x ∂ₖw` of `∂ₖv`. -/
def lowerV (c : ℝ) (φ : ℝ^2 → ℝ) (k : Fin 2) (x : ℝ^2) : ℝ :=
  (∂[(0 : Fin 2)] (nearStream c φ)) x * (∂[k] (inverseFactor c)) x

/-- `∂ₖu = -(∂ₖ∂_y P) w + Lₖ` on `B(0, R₄)`. -/
theorem partialDeriv_rescaledVelocity_zero_eq_lower (hc : 0 < c) (hφ : ContDiff ℝ 2 φ)
    {x : ℝ^2} (hx : ‖x‖ < cutoffRadius c 4) (k : Fin 2) :
    (∂[k] (fun y ↦ rescaledVelocity c φ y 0)) x =
      -((∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) x * inverseFactor c x) + lowerU c φ k x := by
  rw [partialDeriv_rescaledVelocity_zero hc hφ hx k, lowerU]; ring

/-- `∂ₖv = (∂ₖ∂_x P) w + L'ₖ` on `B(0, R₄)`. -/
theorem partialDeriv_rescaledVelocity_one_eq_lower (hc : 0 < c) (hφ : ContDiff ℝ 2 φ)
    {x : ℝ^2} (hx : ‖x‖ < cutoffRadius c 4) (k : Fin 2) :
    (∂[k] (fun y ↦ rescaledVelocity c φ y 1)) x =
      (∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x * inverseFactor c x + lowerV c φ k x := by
  rw [partialDeriv_rescaledVelocity_one hc hφ hx k, lowerV]

/-- The bounds of the near stream on the open half-plane inside `B(0, R₄)` used below. -/
def NearStreamBound (c : ℝ) (φ : ℝ^2 → ℝ) (A : ℝ) : Prop :=
  ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < cutoffRadius c 4 →
    (∀ k l : Fin 2, |(∂[l] (∂[k] (nearStream c φ))) y| ≤ A) ∧
    |(∂[(1 : Fin 2)] (nearStream c φ)) y| ≤ A * |y 0| ∧
    |(∂[(0 : Fin 2)] (nearStream c φ)) y| ≤ A * |y 1| ∧
    |nearStream c φ y| ≤ A * |y 0| * |y 1|

/-- The open half-plane inside `B(0, R₄)` is convex. -/
private theorem convex_region (c : ℝ) :
    Convex ℝ {y : ℝ^2 | 0 < y 1 ∧ ‖y‖ < cutoffRadius c 4} := by
  have h1 : Convex ℝ {y : ℝ^2 | 0 < y 1} :=
    convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0
  have h2 : Convex ℝ (ball (0 : ℝ^2) (cutoffRadius c 4)) := convex_ball _ _
  have := h1.inter h2
  convert this using 1
  ext y; simp

/-- Mean value bound on the open half-plane inside `B(0, R₄)` through the partial derivatives. -/
private theorem abs_sub_le_of_partialDeriv_le {g : ℝ^2 → ℝ} {K : ℝ}
    (hd : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < cutoffRadius c 4 → DifferentiableAt ℝ g y)
    (hb : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < cutoffRadius c 4 →
      |(∂[(0 : Fin 2)] g) y| + |(∂[(1 : Fin 2)] g) y| ≤ K)
    {x z : ℝ^2} (hx : 0 < x 1) (hxR : ‖x‖ < cutoffRadius c 4) (hz : 0 < z 1)
    (hzR : ‖z‖ < cutoffRadius c 4) : |g x - g z| ≤ K * ‖x - z‖ := by
  have h := (convex_region c).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := K)
    (fun y hy ↦ hd y (And.left hy) (And.right hy))
    (fun y hy ↦ ((PDE.norm_fderiv_le_sum_norm_partialDeriv g y).trans_eq
      (Fin.sum_univ_two _)).trans (hb y (And.left hy) (And.right hy)))
    ⟨hz, hzR⟩ ⟨hx, hxR⟩
  rwa [Real.norm_eq_abs] at h

/-- The algebra behind the increment of `Lₖ`. -/
private theorem lowerU_alg {a a' b b' P P' w w' d d' A c t s₀ s₁ R : ℝ} (hA : 0 ≤ A)
    (hc : 0 < c) (ht : 0 ≤ t) (hw : 0 < w) (hw2 : w ≤ 2) (hw' : 0 < w') (hw2' : w' ≤ 2)
    (hd : |d| ≤ 4 * c) (ha' : |a'| ≤ A * s₀) (hb' : |b'| ≤ A * (s₀ + s₁))
    (hP' : |P'| ≤ A * s₀ * s₁) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hcs₀ : c * s₀ ≤ 1 / 256)
    (hcs₁ : c * s₁ ≤ 1 / 256) (hR : c * R = 1 / 256) (hainc : |a - a'| ≤ 2 * A * t)
    (hbinc : |b - b'| ≤ 2 * A * t) (hPinc : |P - P'| ≤ 2 * A * R * t)
    (hwinc : |w - w'| ≤ 8 * c * t) (hdinc : |d - d'| ≤ 48 * c ^ 2 * t) :
    |(-(a * d) + c / 2 * (b * w ^ 3 + P * (3 * w ^ 2 * d))) -
        (-(a' * d') + c / 2 * (b' * w' ^ 3 + P' * (3 * w' ^ 2 * d')))| ≤ 20 * A * c * t := by
  have hAct : 0 ≤ A * c * t := by positivity
  have h1 : |a * d - a' * d'| ≤ (8 + 48 / 256) * A * c * t := by
    refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
    calc |a - a'| * |d| + |a'| * |d - d'|
        ≤ (2 * A * t) * (4 * c) + (A * s₀) * (48 * c ^ 2 * t) := by gcongr
      _ = 8 * (A * c * t) + 48 * (A * c * t) * (c * s₀) := by ring
      _ ≤ 8 * (A * c * t) + 48 * (A * c * t) * (1 / 256) := by gcongr
      _ = (8 + 48 / 256) * A * c * t := by ring
  have h3 : |w ^ 3 - w' ^ 3| ≤ 12 * (8 * c * t) :=
    (abs_pow_three_sub_le (by rw [abs_of_pos hw]; exact hw2)
      (by rw [abs_of_pos hw']; exact hw2')).trans (by gcongr)
  have hw3 : w ^ 3 ≤ 8 := by
    calc w ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw.le hw2 3
      _ = 8 := by norm_num
  have h2 : |b * w ^ 3 - b' * w' ^ 3| ≤ 16 * A * t + 96 * A * (c * s₀ + c * s₁) * t := by
    refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < w ^ 3)]
    calc |b - b'| * w ^ 3 + |b'| * |w ^ 3 - w' ^ 3|
        ≤ (2 * A * t) * 8 + (A * (s₀ + s₁)) * (12 * (8 * c * t)) := by gcongr
      _ = 16 * A * t + 96 * A * (c * s₀ + c * s₁) * t := by ring
  have hw2s : w ^ 2 ≤ 4 := by
    calc w ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw.le hw2 2
      _ = 4 := by norm_num
  have hw2s' : w' ^ 2 ≤ 4 := by
    calc w' ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw'.le hw2' 2
      _ = 4 := by norm_num
  have hsq : |w ^ 2 - w' ^ 2| ≤ 4 * (8 * c * t) := by
    rw [show w ^ 2 - w' ^ 2 = (w - w') * (w + w') by ring, abs_mul, mul_comm]
    gcongr
    rw [abs_of_pos (by positivity)]; linarith
  have hwd : |3 * w ^ 2 * d - 3 * w' ^ 2 * d'| ≤ 960 * c ^ 2 * t := by
    rw [show 3 * w ^ 2 * d - 3 * w' ^ 2 * d' = 3 * ((w ^ 2 - w' ^ 2) * d + w' ^ 2 * (d - d'))
      by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |(w ^ 2 - w' ^ 2) * d + w' ^ 2 * (d - d')|
        ≤ 3 * (|w ^ 2 - w' ^ 2| * |d| + w' ^ 2 * |d - d'|) := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w' ^ 2)]
      _ ≤ 3 * ((4 * (8 * c * t)) * (4 * c) + 4 * (48 * c ^ 2 * t)) := by gcongr
      _ = 960 * c ^ 2 * t := by ring
  have h3wd : |3 * w ^ 2 * d| ≤ 48 * c := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (by positivity : 0 ≤ w ^ 2)]
    calc 3 * w ^ 2 * |d| ≤ 3 * 4 * (4 * c) := by gcongr
      _ = 48 * c := by ring
  have hR0 : 0 < R := pos_of_mul_pos_right (by rw [hR]; norm_num) hc.le
  have h4 : |P * (3 * w ^ 2 * d) - P' * (3 * w' ^ 2 * d')| ≤
      2 * A * R * t * (48 * c) + A * s₀ * s₁ * (960 * c ^ 2 * t) := by
    refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
    gcongr
  have hss : c * s₀ * (c * s₁) ≤ 1 / 256 * (1 / 256) :=
    mul_le_mul hcs₀ hcs₁ (by positivity) (by norm_num)
  rw [show (-(a * d) + c / 2 * (b * w ^ 3 + P * (3 * w ^ 2 * d))) -
      (-(a' * d') + c / 2 * (b' * w' ^ 3 + P' * (3 * w' ^ 2 * d'))) =
      -(a * d - a' * d') + c / 2 * ((b * w ^ 3 - b' * w' ^ 3) +
        (P * (3 * w ^ 2 * d) - P' * (3 * w' ^ 2 * d'))) by ring]
  have hc2 : 0 < c / 2 := by positivity
  calc _ ≤ |a * d - a' * d'| + c / 2 * (|b * w ^ 3 - b' * w' ^ 3| +
        |P * (3 * w ^ 2 * d) - P' * (3 * w' ^ 2 * d')|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos hc2]
        gcongr
        exact abs_add_le _ _
    _ ≤ (8 + 48 / 256) * A * c * t + c / 2 * ((16 * A * t + 96 * A * (c * s₀ + c * s₁) * t) +
        (2 * A * R * t * (48 * c) + A * s₀ * s₁ * (960 * c ^ 2 * t))) := by gcongr
    _ = (8 + 48 / 256) * (A * c * t) + 8 * (A * c * t) +
        48 * (A * c * t) * (c * s₀ + c * s₁) + 48 * (A * c * t) * (c * R) +
        480 * (A * c * t) * (c * s₀ * (c * s₁)) := by ring
    _ ≤ (8 + 48 / 256) * (A * c * t) + 8 * (A * c * t) +
        48 * (A * c * t) * (1 / 256 + 1 / 256) + 48 * (A * c * t) * (1 / 256) +
        480 * (A * c * t) * (1 / 256 * (1 / 256)) := by
        rw [hR]; gcongr
    _ ≤ 20 * A * c * t := by nlinarith

/-- The algebra behind the size of `Lₖ`. -/
private theorem lowerU_size_alg {a b P w d A c s₀ s₁ : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hw : 0 < w) (hw2 : w ≤ 2) (hd : |d| ≤ 4 * c) (ha : |a| ≤ A * s₀)
    (hb : |b| ≤ A * (s₀ + s₁)) (hP : |P| ≤ A * s₀ * s₁) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hcs₀ : c * s₀ ≤ 1 / 256) (hcs₁ : c * s₁ ≤ 1 / 256) :
    |-(a * d) + c / 2 * (b * w ^ 3 + P * (3 * w ^ 2 * d))| ≤ A / 8 := by
  have hw3 : w ^ 3 ≤ 8 := by
    calc w ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw.le hw2 3
      _ = 8 := by norm_num
  have hw2s : w ^ 2 ≤ 4 := by
    calc w ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw.le hw2 2
      _ = 4 := by norm_num
  have t1 : |a * d| ≤ A / 64 := by
    rw [abs_mul]
    calc |a| * |d| ≤ (A * s₀) * (4 * c) := by gcongr
      _ = 4 * A * (c * s₀) := by ring
      _ ≤ 4 * A * (1 / 256) := by gcongr
      _ ≤ A / 64 := by linarith
  have e1 : |b * w ^ 3| ≤ A * (s₀ + s₁) * 8 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < w ^ 3)]; gcongr
  have e2 : |P * (3 * w ^ 2 * d)| ≤ A * s₀ * s₁ * (48 * c) := by
    rw [abs_mul]
    gcongr
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (by positivity : 0 ≤ w ^ 2)]
    calc 3 * w ^ 2 * |d| ≤ 3 * 4 * (4 * c) := by gcongr
      _ = 48 * c := by ring
  have hss : c * s₀ * (c * s₁) ≤ 1 / 256 * (1 / 256) :=
    mul_le_mul hcs₀ hcs₁ (by positivity) (by norm_num)
  have t2 : |c / 2 * (b * w ^ 3 + P * (3 * w ^ 2 * d))| ≤ A / 16 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
    calc c / 2 * |b * w ^ 3 + P * (3 * w ^ 2 * d)|
        ≤ c / 2 * (A * (s₀ + s₁) * 8 + A * s₀ * s₁ * (48 * c)) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add e1 e2)
      _ = 4 * A * (c * s₀ + c * s₁) + 24 * A * (c * s₀ * (c * s₁)) := by ring
      _ ≤ 4 * A * (1 / 256 + 1 / 256) + 24 * A * (1 / 256 * (1 / 256)) := by gcongr
      _ ≤ A / 16 := by nlinarith
  calc _ ≤ |a * d| + |c / 2 * (b * w ^ 3 + P * (3 * w ^ 2 * d))| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    _ ≤ A / 8 := by linarith

/-- Increments of the first derivatives and of `P`, `w`, `∂ₖw` on the open half-plane inside
`B(0, R₄)` under the near-stream bound. -/
theorem abs_increments_le (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {A : ℝ}
    (hN : NearStreamBound c φ A) {x z : ℝ^2} (hx : 0 < x 1) (hxR : ‖x‖ < cutoffRadius c 4)
    (hz : 0 < z 1) (hzR : ‖z‖ < cutoffRadius c 4) (k : Fin 2) :
    (∀ j : Fin 2, |(∂[j] (nearStream c φ)) x - (∂[j] (nearStream c φ)) z| ≤ 2 * A * ‖x - z‖) ∧
    |nearStream c φ x - nearStream c φ z| ≤ 2 * A * cutoffRadius c 4 * ‖x - z‖ ∧
    |inverseFactor c x - inverseFactor c z| ≤ 8 * c * ‖x - z‖ ∧
    |(∂[k] (inverseFactor c)) x - (∂[k] (inverseFactor c)) z| ≤ 48 * c ^ 2 * ‖x - z‖ := by
  have hP := contDiff_nearStream hc hφ
  have hwinc : |inverseFactor c x - inverseFactor c z| ≤ 8 * c * ‖x - z‖ := by
    refine abs_sub_le_of_partialDeriv_le (fun y hy hyR ↦ differentiableAt_inverseFactor
      (radius_pos_of_norm_lt_cutoffRadius hc hyR)) (fun y _ hyR ↦ ?_) hx hxR hz hzR
    obtain ⟨-, -, hdw⟩ := inverseFactor_bounds hc hyR
    linarith [hdw 0, hdw 1]
  refine ⟨fun j ↦ ?_, ?_, hwinc, ?_⟩
  · refine abs_sub_le_of_partialDeriv_le (fun y _ _ ↦ ?_) (fun y hy hyR ↦ ?_) hx hxR hz hzR
    · exact ((hP.partialDeriv j (k := 1)).differentiable (by norm_num)) y
    · have := (hN y hy hyR).1
      linarith [this j 0, this j 1]
  · refine abs_sub_le_of_partialDeriv_le (fun y _ _ ↦ (hP.differentiable (by norm_num)) y)
      (fun y hy hyR ↦ ?_) hx hxR hz hzR
    obtain ⟨-, h1, h0, -⟩ := hN y hy hyR
    have hy0 : |y 0| ≤ cutoffRadius c 4 :=
      ((by simpa using PiLp.norm_apply_le y 0 : |y 0| ≤ ‖y‖)).trans hyR.le
    have hy1 : |y 1| ≤ cutoffRadius c 4 :=
      ((by simpa using PiLp.norm_apply_le y 1 : |y 1| ≤ ‖y‖)).trans hyR.le
    have hA : 0 ≤ A := (abs_nonneg _).trans ((hN y hy hyR).1 0 0)
    calc |(∂[(0 : Fin 2)] (nearStream c φ)) y| + |(∂[(1 : Fin 2)] (nearStream c φ)) y|
        ≤ A * |y 1| + A * |y 0| := add_le_add h0 h1
      _ ≤ A * cutoffRadius c 4 + A * cutoffRadius c 4 := by gcongr
      _ = 2 * A * cutoffRadius c 4 := by ring
  · obtain ⟨hwx0, hwx2, -⟩ := inverseFactor_bounds hc hxR
    obtain ⟨hwz0, hwz2, -⟩ := inverseFactor_bounds hc hzR
    rw [partialDeriv_inverseFactor (radius_pos_of_norm_lt_cutoffRadius hc hxR),
      partialDeriv_inverseFactor (radius_pos_of_norm_lt_cutoffRadius hc hzR)]
    split_ifs
    · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
      have h3 := abs_pow_three_sub_le (w := inverseFactor c x) (w' := inverseFactor c z)
        (by rw [abs_of_pos hwx0]; exact hwx2) (by rw [abs_of_pos hwz0]; exact hwz2)
      calc c / 2 * |inverseFactor c x ^ 3 - inverseFactor c z ^ 3|
          ≤ c / 2 * (12 * (8 * c * ‖x - z‖)) := by gcongr; exact h3.trans (by gcongr)
        _ = 48 * c ^ 2 * ‖x - z‖ := by ring
    · simp only [sub_self, abs_zero]; positivity

/-- **Increments of the lower-order parts.** Under the near-stream bound with constant `A`, for
`x, z` in the open half-plane inside `B(0, R₄)`: `|Lₖ(x) - Lₖ(z)| ≤ 20 A C_l |x - z|` and
`|L'ₖ(x) - L'ₖ(z)| ≤ 9 A C_l |x - z|`, while `|Lₖ| ≤ A/8` and `|L'ₖ| ≤ A/64`. -/
theorem abs_lower_sub_le (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {A : ℝ} (hA : 0 ≤ A)
    (hN : NearStreamBound c φ A) {x z : ℝ^2} (hx : 0 < x 1) (hxR : ‖x‖ < cutoffRadius c 4)
    (hz : 0 < z 1) (hzR : ‖z‖ < cutoffRadius c 4) (k : Fin 2) :
    |lowerU c φ k x - lowerU c φ k z| ≤ 20 * A * c * ‖x - z‖ ∧
      |lowerV c φ k x - lowerV c φ k z| ≤ 9 * A * c * ‖x - z‖ ∧
      |lowerU c φ k x| ≤ A / 8 ∧ |lowerV c φ k x| ≤ A / 64 := by
  -- the increments of `∇P`, `P`, `w` and `∂ₖw` between `x` and `z`, and their sizes at one point
  obtain ⟨hgrad, hPinc, hwinc, hdinc⟩ := abs_increments_le hc hφ hN hx hxR hz hzR k
  have hR : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
  obtain ⟨hwx0, hwx2, hdwx⟩ := inverseFactor_bounds hc hxR
  obtain ⟨hwz0, hwz2, -⟩ := inverseFactor_bounds hc hzR
  obtain ⟨-, h1z, h0z, hPz⟩ := hN z hz hzR
  obtain ⟨-, h1x, h0x, hPx⟩ := hN x hx hxR
  have hbz (j : Fin 2) : |(∂[j] (nearStream c φ)) z| ≤ A * (|z 0| + |z 1|) := by
    fin_cases j
    · exact h0z.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (z 0)]) hA)
    · exact h1z.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (z 1)]) hA)
  have hbx (j : Fin 2) : |(∂[j] (nearStream c φ)) x| ≤ A * (|x 0| + |x 1|) := by
    fin_cases j
    · exact h0x.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (x 0)]) hA)
    · exact h1x.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (x 1)]) hA)
  refine ⟨?_, ?_, ?_, ?_⟩
  -- the increment of `Lₖ`: every term is a product, and each increment of a factor is bounded
  -- with the sizes of the other factors
  · exact lowerU_alg hA hc (norm_nonneg _) hwx0 hwx2 hwz0 hwz2 (hdwx k) h1z (hbz k) hPz
      (abs_nonneg _) (abs_nonneg _) (mul_abs_le_of_norm_lt hc hzR 0)
      (mul_abs_le_of_norm_lt hc hzR 1) hR (hgrad 1) (hgrad k) hPinc hwinc hdinc
  -- the increment of `L'ₖ = P_x ∂ₖw`
  · unfold lowerV
    refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
    have hcz := mul_abs_le_of_norm_lt hc hzR 1
    have hAct : 0 ≤ A * c * ‖x - z‖ := by positivity
    calc |(∂[(0 : Fin 2)] (nearStream c φ)) x - (∂[(0 : Fin 2)] (nearStream c φ)) z| *
          |(∂[k] (inverseFactor c)) x| + |(∂[(0 : Fin 2)] (nearStream c φ)) z| *
          |(∂[k] (inverseFactor c)) x - (∂[k] (inverseFactor c)) z|
        ≤ (2 * A * ‖x - z‖) * (4 * c) + (A * |z 1|) * (48 * c ^ 2 * ‖x - z‖) := by
          gcongr
          · exact hgrad 0
          · exact hdwx k
      _ = 8 * (A * c * ‖x - z‖) + 48 * (A * c * ‖x - z‖) * (c * |z 1|) := by ring
      _ ≤ 8 * (A * c * ‖x - z‖) + 48 * (A * c * ‖x - z‖) * (1 / 256) := by gcongr
      _ ≤ 9 * A * c * ‖x - z‖ := by nlinarith
  -- the sizes of `Lₖ` and `L'ₖ` at `x`: each term has a factor `C_l |x_j| ≤ 1/256`
  · exact lowerU_size_alg hA hc hwx0 hwx2 (hdwx k) h1x (hbx k) hPx (abs_nonneg _)
      (abs_nonneg _) (mul_abs_le_of_norm_lt hc hxR 0) (mul_abs_le_of_norm_lt hc hxR 1)
  · unfold lowerV
    rw [abs_mul]
    calc |(∂[(0 : Fin 2)] (nearStream c φ)) x| * |(∂[k] (inverseFactor c)) x|
        ≤ (A * |x 1|) * (4 * c) := by gcongr; exact hdwx k
      _ = 4 * A * (c * |x 1|) := by ring
      _ ≤ 4 * A * (1 / 256) := by gcongr; exact mul_abs_le_of_norm_lt hc hxR 1
      _ ≤ A / 64 := by linarith

/-! ### Auxiliary bounds -/

/-- Under a bound `M` of the main source in the weighted class, `‖w₂ Ω‖_{X₁} ≤ M`,
`w₂ = |x|²/(1 + |x|²)`, the near stream satisfies the near-stream bound with constant `C M`. -/
theorem exists_nearStreamBound_of_mul : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 → 0 ≤ M →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤ ENNReal.ofReal M →
      NearStreamBound c φ (C * M) := by
  obtain ⟨C₁, hC₁, hΨ⟩ := exists_decay_mainStream_of_mul
  obtain ⟨C₂, hC₂, hN⟩ := exists_abs_nearStream_le
  refine ⟨C₂ * C₁, by positivity, fun c S M ω φ hS hc1 hM hΩ y hy _ ↦ ?_⟩
  obtain ⟨hD, h1, h0, hP⟩ := hN hS hc1 (by positivity) (hΨ hS hM hΩ) y hy
  have hρ : (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  have hρ0 : 0 ≤ (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by positivity
  have hB : 0 ≤ C₂ * (C₁ * M) := by positivity
  refine ⟨fun k l ↦ (hD k l).trans ?_, h1.trans ?_, h0.trans ?_, hP.trans ?_⟩
  · calc C₂ * (C₁ * M) * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ C₂ * (C₁ * M) * 1 := by gcongr
      _ = C₂ * C₁ * M := by ring
  · calc C₂ * (C₁ * M) * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) * |y 0| ≤ C₂ * (C₁ * M) * 1 * |y 0| := by
          gcongr
      _ = C₂ * C₁ * M * |y 0| := by ring
  · calc C₂ * (C₁ * M) * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) * |y 1| ≤ C₂ * (C₁ * M) * 1 * |y 1| := by
          gcongr
      _ = C₂ * C₁ * M * |y 1| := by ring
  · calc C₂ * (C₁ * M) * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) * |y 0| * |y 1|
        ≤ C₂ * (C₁ * M) * 1 * |y 0| * |y 1| := by gcongr
      _ = C₂ * C₁ * M * |y 0| * |y 1| := by ring

/-- For `x, z` in `B(0, R₄)` and `C_l ≤ 1`: `C_l |x - z| ≤ |x - z|^{1/2}/8`. -/
theorem mul_norm_sub_le_sqrt (hc : 0 < c) (hc1 : c ≤ 1) {x z : ℝ^2}
    (hxR : ‖x‖ < cutoffRadius c 4) (hzR : ‖z‖ < cutoffRadius c 4) :
    c * ‖x - z‖ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) / 8 := by
  have ht : ‖x - z‖ ≤ 2 * cutoffRadius c 4 := by
    calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * cutoffRadius c 4 := by linarith
  have hR : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
  have h0 : 0 ≤ ‖x - z‖ := norm_nonneg _
  rw [← Real.sqrt_eq_rpow, le_div_iff₀ (by norm_num), mul_comm, ← mul_assoc]
  refine (Real.le_sqrt (by positivity) h0).mpr ?_
  have h1 : c * ‖x - z‖ ≤ 2 / 256 := by nlinarith
  calc (8 * c * ‖x - z‖) ^ 2 = 64 * (c * ‖x - z‖) * (c * ‖x - z‖) := by ring
    _ ≤ 64 * (c * ‖x - z‖) * (2 / 256) := by gcongr
    _ = (c / 2) * ‖x - z‖ := by ring
    _ ≤ ‖x - z‖ := by nlinarith

/-- `ψ₁ ≤ 2` outside the unit disc. -/
theorem holderWeight_zero_le_two {x : ℝ^2} (hx : 1 ≤ ‖x‖) : holderWeight 0 x ≤ 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have h := holderWeight_zero_mul_min_le hx0
  have hm : 1 ≤ min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) :=
    le_min (Real.one_le_rpow hx (by norm_num)) (Real.one_le_rpow hx (by norm_num))
  have hψ := holderWeight_zero_nonneg x
  nlinarith

/-- `ψ₁` is `1/2`-Hölder outside the unit disc: `|ψ₁(x) - ψ₁(z)| ≤ 400 |x - z|^{1/2}`. -/
theorem abs_holderWeight_zero_sub_le_sqrt {x z : ℝ^2} (hx : 1 ≤ ‖x‖) (hz : 1 ≤ ‖z‖) :
    |holderWeight 0 x - holderWeight 0 z| ≤ 400 * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have h0 : 0 ≤ ‖x - z‖ := norm_nonneg _
  by_cases ht : ‖x - z‖ ≤ 1 / 2
  · have h := abs_holderWeight_zero_sub_le hx0 (by linarith)
    have h3 : ‖x‖ ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have h7 : ‖x‖ ^ (-(7 / 6) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have hsq : ‖x - z‖ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    calc |holderWeight 0 x - holderWeight 0 z|
        ≤ 200 * ‖x - z‖ * (‖x‖ ^ (-3 : ℝ) + ‖x‖ ^ (-(7 / 6) : ℝ)) := h
      _ ≤ 200 * ‖x - z‖ * (1 + 1) := by gcongr
      _ ≤ 400 * ‖x - z‖ ^ (1 / 2 : ℝ) := by linarith
  · have hψx := holderWeight_zero_le_two hx
    have hψz := holderWeight_zero_le_two hz
    have hψx0 := holderWeight_zero_nonneg x
    have hψz0 := holderWeight_zero_nonneg z
    have hsq : 1 / 2 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have := lt_of_not_ge ht; nlinarith
    rw [abs_le]; constructor <;> linarith

/-- The second derivatives of the correction profile are bounded and `1/2`-Hölder. -/
theorem exists_holder_hessian_correctionProfile : ∃ K : ℝ, 0 ≤ K ∧ ∀ (k l : Fin 2) (y z : ℝ^2),
    |(∂[l] (∂[k] correctionProfile)) y| ≤ K ∧
      |(∂[l] (∂[k] correctionProfile)) y - (∂[l] (∂[k] correctionProfile)) z| ≤
        K * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨K₂, hK₂, hκ⟩ := exists_bound_correctionProfile
  have hκ4 : ContDiff ℝ 4 correctionProfile := by exact_mod_cast contDiff_correctionProfile 4
  have hd2 (k l : Fin 2) : ContDiff ℝ 2 (∂[l] (∂[k] correctionProfile)) :=
    (hκ4.partialDeriv k (k := 3)).partialDeriv l
  -- the third derivatives are continuous and vanish outside the disc of radius `2`, so they are
  -- bounded by a constant `B`
  set F : ℝ^2 → ℝ := fun y ↦ ∑ k : Fin 2, ∑ l : Fin 2, ∑ j : Fin 2,
    |(∂[j] (∂[l] (∂[k] correctionProfile))) y|
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
      continuous_finsetSum _ fun j _ ↦ ?_
    exact (((hd2 k l).partialDeriv j (k := 1)).continuous).abs
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^2) 2).exists_bound_of_continuousOn
    hF.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by norm_num)))
  have h3 (y : ℝ^2) (k l j : Fin 2) : |(∂[j] (∂[l] (∂[k] correctionProfile))) y| ≤ B := by
    by_cases hy : ‖y‖ ≤ 2
    · have hFy := hB y (mem_closedBall_zero_iff.mpr hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hFy
      refine le_trans ?_ hFy
      have e1 := Finset.single_le_sum (f := fun j' ↦ |(∂[j'] (∂[l] (∂[k] correctionProfile))) y|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have e2 := Finset.single_le_sum (f := fun l' ↦ ∑ j' : Fin 2,
          |(∂[j'] (∂[l'] (∂[k] correctionProfile))) y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
      have e3 := Finset.single_le_sum (f := fun k' ↦ ∑ l' : Fin 2, ∑ j' : Fin 2,
          |(∂[j'] (∂[l'] (∂[k'] correctionProfile))) y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k)
      exact e1.trans (e2.trans e3)
    · have hev := correctionProfile_eventuallyEq_zero (lt_of_not_ge hy)
      have hz : ∂[k] (fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ partialDeriv_const _
      have hev1 := hev.partialDeriv k
      rw [hz] at hev1
      have hev2 := hev1.partialDeriv l
      have hz' : ∂[l] (fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ partialDeriv_const _
      rw [hz'] at hev2
      rw [partialDeriv_congr_nhds j hev2, partialDeriv_const, abs_zero]
      exact hB0
  refine ⟨2 * K₂ + 2 * B, by positivity, fun k l y z ↦ ⟨?_, ?_⟩⟩
  · have hρ : (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    have := (hκ y).1 k l
    nlinarith
  -- the Hölder bound: the Lipschitz bound `2B |y - z|` when `|y - z| ≤ 1`, and the sup bound
  -- when `|y - z| > 1`
  · have hlip : |(∂[l] (∂[k] correctionProfile)) y - (∂[l] (∂[k] correctionProfile)) z| ≤
        2 * B * ‖y - z‖ := by
      have h := (convex_univ : Convex ℝ (univ : Set (ℝ^2))).norm_image_sub_le_of_norm_fderiv_le
        (f := ∂[l] (∂[k] correctionProfile)) (C := 2 * B)
        (fun w _ ↦ ((hd2 k l).differentiable (by norm_num)) w)
        (fun w _ ↦ (PDE.norm_fderiv_le_sum_norm_partialDeriv _ w).trans (by
          rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
          linarith [h3 w k l 0, h3 w k l 1])) (mem_univ z) (mem_univ y)
      rwa [Real.norm_eq_abs] at h
    have hsup (w : ℝ^2) : |(∂[l] (∂[k] correctionProfile)) w| ≤ K₂ := by
      have hρ : (1 + ‖w‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg w]) (by norm_num)
      have := (hκ w).1 k l
      nlinarith
    by_cases ht : ‖y - z‖ ≤ 1
    · have hsq : ‖y - z‖ ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (y - z)])
      have : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    · have hsq : 1 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (le_of_lt (lt_of_not_ge ht)) (by norm_num)
      have hdiff := (abs_sub _ _).trans (add_le_add (hsup y) (hsup z))
      nlinarith

/-- **The Hessian of the near stream** on the open half-plane: `∇²P = ∇²Q - a C_l² φ_xy(0) ∇²κ`,
with `Q` the grouped quadrant potential of the main source. -/
theorem hessian_nearStream_eq (hS : IsSupportedRescaledStream c S ω φ) {x : ℝ^2}
    (hx : 0 < x 1) (k l : Fin 2) :
    (∂[l] (∂[k] (nearStream c φ))) x =
      (∂[l] (∂[k] (GreenFunction.quadrantPotential (mainSource c ω φ)))) x -
        3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 *
          (∂[l] (∂[k] correctionProfile)) x := by
  have hc := hS.scale_pos
  have hΨ2 : ContDiff ℝ 2 (mainStream c φ) := contDiff_mainStream hc hS.stream.contDiff
  have hκd : ContDiff ℝ 2 (streamCorrection c φ) := by
    exact_mod_cast contDiff_streamCorrection c φ 2
  set κc := 3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0
  have hcorr : streamCorrection c φ = fun y ↦ -κc * correctionProfile y := rfl
  have hfun : ∂[k] (streamCorrection c φ) = fun y ↦ -κc * (∂[k] correctionProfile) y := by
    funext y; rw [hcorr]; exact partialDeriv_const_mul_apply _ _ _ _
  rw [show nearStream c φ = fun y ↦ mainStream c φ y + streamCorrection c φ y from rfl,
    IncompressibleFlow.partialDeriv_partialDeriv_add k l hΨ2.contDiffAt hκd.contDiffAt,
    secondPartialDeriv_congr (mainStream_eventuallyEq hS hx) l k, hfun,
    partialDeriv_const_mul_apply]
  ring

/-- The bounds that the Hölder estimates of the 3D velocity use, collected with one constant, for
a main source in the weighted class `‖w₂ Ω‖_{X₁} ≤ M`: the near-stream bound, `|φ_xy(0)|`, and the
bounds and Hölder bounds of `∇²κ`. -/
theorem exists_velocityHolder_constants_of_mul : ∃ C : ℝ, 1 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 → 0 ≤ M →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤ ENNReal.ofReal M →
      NearStreamBound c φ (C * M) ∧ |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ C * M ∧
      ∀ (k l : Fin 2) (y z : ℝ^2), |(∂[l] (∂[k] correctionProfile)) y| ≤ C ∧
        |(∂[l] (∂[k] correctionProfile)) y - (∂[l] (∂[k] correctionProfile)) z| ≤
          C * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hN⟩ := exists_nearStreamBound_of_mul
  obtain ⟨C₂, hC₂, hΨ⟩ := exists_decay_mainStream_of_mul
  obtain ⟨K, hK, hκ⟩ := exists_holder_hessian_correctionProfile
  refine ⟨1 + C₁ + C₂ + K, by linarith, fun c S M ω φ hS hc1 hM hΩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro y hy hyR
    obtain ⟨hD, h1, h0, hP⟩ := hN hS hc1 hM hΩ y hy hyR
    have hle : C₁ * M ≤ (1 + C₁ + C₂ + K) * M := by nlinarith
    refine ⟨fun k l ↦ (hD k l).trans hle, h1.trans (by gcongr), h0.trans (by gcongr),
      hP.trans (by gcongr)⟩
  · refine (abs_mixedDeriv_zero_le_of_bound hS (B := C₂ * M) fun y hy ↦ ?_).trans (by nlinarith)
    have hρ : (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    have := ((hΨ hS hM hΩ y hy).1 1 0)
    have h0 : 0 ≤ C₂ * M := by positivity
    nlinarith
  · intro k l y z
    obtain ⟨h1, h2⟩ := hκ k l y z
    have : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    exact ⟨h1.trans (by linarith), h2.trans (by nlinarith)⟩

/-- The bounds that the Hölder estimates of the 3D velocity use, collected with one constant:
the near-stream bound, `|φ_xy(0)|`, `|Ψ_xy(0)|` of the main source, and the bounds and Hölder
bounds of `∇²κ`. An `X₁` main source is in the weighted class with `28 M`
(`sourceNorm_weight_mul_le`). -/
theorem exists_velocityHolder_constants : ∃ C : ℝ, 1 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 →
      IsSource (mainSource c ω φ) M →
      NearStreamBound c φ (C * M) ∧ |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ C * M ∧
      |IncompressibleFlow.mixedCoefficient (mainSource c ω φ)| ≤ C * M ∧
      ∀ (k l : Fin 2) (y z : ℝ^2), |(∂[l] (∂[k] correctionProfile)) y| ≤ C ∧
        |(∂[l] (∂[k] correctionProfile)) y - (∂[l] (∂[k] correctionProfile)) z| ≤
          C * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hcon⟩ := exists_velocityHolder_constants_of_mul
  refine ⟨28 * C₀ + 66, by linarith, fun c S M ω φ hS hc1 hΩ ↦ ?_⟩
  have hM := hΩ.nonneg
  obtain ⟨hN, ha, hκ⟩ := hcon hS hc1 (by positivity) (sourceNorm_weight_mul_le hM hΩ.norm_le)
  have hle : C₀ * (28 * M) ≤ (28 * C₀ + 66) * M := by nlinarith
  refine ⟨fun y hy hyR ↦ ?_, ha.trans hle, ?_, fun k l y z ↦ ?_⟩
  · obtain ⟨hD, h1, h0, hP⟩ := hN y hy hyR
    refine ⟨fun k l ↦ (hD k l).trans hle, h1.trans (by gcongr), h0.trans (by gcongr),
      hP.trans (by gcongr)⟩
  · have hg : weightedNorm (mainSource c ω φ) (growWeight 0) ≤ ENNReal.ofReal M :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hΩ.norm_le
    exact (abs_coefficients_le hM hΩ.continuousOn hΩ.odd hg).1.trans (by nlinarith)
  · obtain ⟨h1, h2⟩ := hκ k l y z
    have : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    exact ⟨h1.trans (by linarith), h2.trans (by nlinarith)⟩

/-- **Part I (6.62c)**, conditional on the main source in the weighted class: there is `C` such
that, under the hypotheses of Section 6.2 with `C_l ≤ 1`, if the main source `Ω` of (6.40)
satisfies `‖w₂ Ω‖_{X₁} ≤ M`, `w₂ = |x|²/(1 + |x|²)`, and `|Ω(y) - Ω(z)| ≤ L |y - z|^{1/2}` on the
closed half-plane, then the gradient of the 3D velocity satisfies
`|∂ₖu_j(x) - ∂ₖu_j(z)| ≤ C (L + M) |x - z|^{1/2}` for `x, z` in the open half-plane with
`|x|, |z| < R₄`. The weighted class allows a quadratic jet of `Ω` at the origin; it gives the
decay and the near-stream bounds (`exists_velocityHolder_constants_of_mul`) and, with the Hölder
bound, the Hölder bound (6.60) of the Hessian of `Ψ`
(`exists_abs_hessian_sub_le_of_holder_of_mul`).

It gives the Hölder seminorm of the velocity gradient that the energy estimate needs. Proof:
`∂ₖu_j` is a second derivative of `P` times `r^{-1/2}` plus a lower-order part. The increment of
the first is bounded by (6.60), the Hölder bound of `∇²κ` and the Lipschitz bound of `r^{-1/2}`;
the increment of the second is `O(C_l |x - z|)` by `abs_lower_sub_le`. -/
theorem exists_abs_rescaledVelocity_sub_le_of_holder_of_mul : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M L : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 → 0 ≤ M →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤ ENNReal.ofReal M →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        |mainSource c ω φ y - mainSource c ω φ z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ)) →
      ∀ x z : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 → 0 < z 1 → ‖z‖ < cutoffRadius c 4 →
        ∀ k j : Fin 2, |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
          (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z| ≤ C * (L + M) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hcon⟩ := exists_velocityHolder_constants_of_mul
  obtain ⟨C₃, hC₃, hT⟩ := exists_abs_hessian_sub_le_of_holder_of_mul
  refine ⟨2 * C₃ + 2 * C₀ * C₀ + 8 * C₀, by positivity, fun c S M L ω φ hS hc1 hM hΩ hL x z hx
    hxR hz hzR k j ↦ ?_⟩
  have hc := hS.scale_pos
  have hφ := hS.stream.contDiff
  have hC₀' : 0 ≤ C₀ := by linarith
  obtain ⟨hN, ha, hκ⟩ := hcon hS hc1 hM hΩ
  have hodd : ∀ y : ℝ^2, 0 ≤ y 1 → mainSource c ω φ (PDE.Common.coordinateReflection 0 y) =
      -mainSource c ω φ y := fun y hy ↦ mainSource_coordinateReflection hS hy
  have hA : 0 ≤ C₀ * M := by positivity
  have hL0 : 0 ≤ L := by
    have h := hL 0 (EuclideanSpace.single 0 1) (by simp) (by simp)
    rw [zero_sub, norm_neg, PiLp.norm_single, norm_one, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  set t := ‖x - z‖
  have hts : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
  have hct := mul_norm_sub_le_sqrt hc hc1 hxR hzR
  obtain ⟨hLU, hLV, -, -⟩ := abs_lower_sub_le hc hφ hA hN hx hxR hz hzR k
  obtain ⟨-, -, hwinc, -⟩ := abs_increments_le hc hφ hN hx hxR hz hzR k
  obtain ⟨hwx0, hwx2, -⟩ := inverseFactor_bounds hc hxR
  set κc := 3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0
  have hκc : |κc| ≤ C₀ * M := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    calc |κc| = 3 / 4 * c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4 * c ^ 2)]
      _ ≤ 1 * (C₀ * M) := by gcongr; nlinarith
      _ = C₀ * M := one_mul _
  -- the top-order increment
  have hD (i : Fin 2) : |(∂[k] (∂[i] (nearStream c φ))) x - (∂[k] (∂[i] (nearStream c φ))) z| ≤
      (C₃ * L + C₀ * M * C₀) * t ^ (1 / 2 : ℝ) := by
    rw [hessian_nearStream_eq hS hx i k, hessian_nearStream_eq hS hz i k]
    have h1 := hT hM (continuous_mainSource hS).continuousOn hodd hΩ hL x z hx hz i k
    have h2 := (hκ i k x z).2
    calc |(∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) x -
          κc * (∂[k] (∂[i] correctionProfile)) x -
          ((∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) z -
          κc * (∂[k] (∂[i] correctionProfile)) z)|
        ≤ |(∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) x -
            (∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) z| +
          |κc| * |(∂[k] (∂[i] correctionProfile)) x - (∂[k] (∂[i] correctionProfile)) z| := by
          rw [show (∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) x -
              κc * (∂[k] (∂[i] correctionProfile)) x -
              ((∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) z -
              κc * (∂[k] (∂[i] correctionProfile)) z) =
              ((∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) x -
              (∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) z) -
              κc * ((∂[k] (∂[i] correctionProfile)) x - (∂[k] (∂[i] correctionProfile)) z)
              by ring]
          exact (abs_sub _ _).trans (le_of_eq (by rw [abs_mul]))
      _ ≤ C₃ * L * t ^ (1 / 2 : ℝ) + C₀ * M * (C₀ * t ^ (1 / 2 : ℝ)) := by gcongr
      _ = (C₃ * L + C₀ * M * C₀) * t ^ (1 / 2 : ℝ) := by ring
  have hDz (i : Fin 2) : |(∂[k] (∂[i] (nearStream c φ))) z| ≤ C₀ * M := (hN z hz hzR).1 i k
  have htop (i : Fin 2) :
      |(∂[k] (∂[i] (nearStream c φ))) x * inverseFactor c x -
        (∂[k] (∂[i] (nearStream c φ))) z * inverseFactor c z| ≤
        2 * ((C₃ * L + C₀ * M * C₀) * t ^ (1 / 2 : ℝ)) + C₀ * M * t ^ (1 / 2 : ℝ) := by
    refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
    rw [abs_of_pos hwx0]
    calc |(∂[k] (∂[i] (nearStream c φ))) x - (∂[k] (∂[i] (nearStream c φ))) z| *
          inverseFactor c x + |(∂[k] (∂[i] (nearStream c φ))) z| *
          |inverseFactor c x - inverseFactor c z|
        ≤ ((C₃ * L + C₀ * M * C₀) * t ^ (1 / 2 : ℝ)) * 2 + (C₀ * M) * (8 * c * t) := by
          gcongr
          · exact hD i
          · exact hDz i
      _ ≤ 2 * ((C₃ * L + C₀ * M * C₀) * t ^ (1 / 2 : ℝ)) + C₀ * M * t ^ (1 / 2 : ℝ) := by
          nlinarith
  fin_cases j
  · change |(∂[k] (fun y ↦ rescaledVelocity c φ y 0)) x -
      (∂[k] (fun y ↦ rescaledVelocity c φ y 0)) z| ≤ _
    rw [partialDeriv_rescaledVelocity_zero_eq_lower hc hφ hxR,
      partialDeriv_rescaledVelocity_zero_eq_lower hc hφ hzR]
    have ht1 := htop 1
    calc _ ≤ |(∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) x * inverseFactor c x -
          (∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) z * inverseFactor c z| +
          |lowerU c φ k x - lowerU c φ k z| := by
          rw [show -((∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) x * inverseFactor c x) +
              lowerU c φ k x - (-((∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) z *
              inverseFactor c z) + lowerU c φ k z) =
              -((∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) x * inverseFactor c x -
              (∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) z * inverseFactor c z) +
              (lowerU c φ k x - lowerU c φ k z) by ring]
          refine (abs_add_le _ _).trans ?_; rw [abs_neg]
      _ ≤ (2 * ((C₃ * L + C₀ * M * C₀) * t ^ (1 / 2 : ℝ)) + C₀ * M * t ^ (1 / 2 : ℝ)) +
          20 * (C₀ * M) * (t ^ (1 / 2 : ℝ) / 8) := by
          gcongr
          calc |lowerU c φ k x - lowerU c φ k z| ≤ 20 * (C₀ * M) * c * t := hLU
            _ = 20 * (C₀ * M) * (c * t) := by ring
            _ ≤ 20 * (C₀ * M) * (t ^ (1 / 2 : ℝ) / 8) := by gcongr
      _ ≤ (2 * C₃ + 2 * C₀ * C₀ + 8 * C₀) * (L + M) * t ^ (1 / 2 : ℝ) := by
          have hLt : 0 ≤ L * t ^ (1 / 2 : ℝ) := by positivity
          have hMt : 0 ≤ M * t ^ (1 / 2 : ℝ) := by positivity
          nlinarith [mul_nonneg hC₃ hMt, mul_nonneg (mul_nonneg hC₀' hC₀') hLt,
            mul_nonneg hC₀' hLt]
  · change |(∂[k] (fun y ↦ rescaledVelocity c φ y 1)) x -
      (∂[k] (fun y ↦ rescaledVelocity c φ y 1)) z| ≤ _
    rw [partialDeriv_rescaledVelocity_one_eq_lower hc hφ hxR,
      partialDeriv_rescaledVelocity_one_eq_lower hc hφ hzR]
    have ht0 := htop 0
    calc _ ≤ |(∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x * inverseFactor c x -
          (∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) z * inverseFactor c z| +
          |lowerV c φ k x - lowerV c φ k z| := by
          rw [show (∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x * inverseFactor c x +
              lowerV c φ k x - ((∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) z *
              inverseFactor c z + lowerV c φ k z) =
              ((∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x * inverseFactor c x -
              (∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) z * inverseFactor c z) +
              (lowerV c φ k x - lowerV c φ k z) by ring]
          exact abs_add_le _ _
      _ ≤ (2 * ((C₃ * L + C₀ * M * C₀) * t ^ (1 / 2 : ℝ)) + C₀ * M * t ^ (1 / 2 : ℝ)) +
          9 * (C₀ * M) * (t ^ (1 / 2 : ℝ) / 8) := by
          gcongr
          calc |lowerV c φ k x - lowerV c φ k z| ≤ 9 * (C₀ * M) * c * t := hLV
            _ = 9 * (C₀ * M) * (c * t) := by ring
            _ ≤ 9 * (C₀ * M) * (t ^ (1 / 2 : ℝ) / 8) := by gcongr
      _ ≤ (2 * C₃ + 2 * C₀ * C₀ + 8 * C₀) * (L + M) * t ^ (1 / 2 : ℝ) := by
          have hLt : 0 ≤ L * t ^ (1 / 2 : ℝ) := by positivity
          have hMt : 0 ≤ M * t ^ (1 / 2 : ℝ) := by positivity
          nlinarith [mul_nonneg hC₃ hMt, mul_nonneg (mul_nonneg hC₀' hC₀') hLt,
            mul_nonneg hC₀' hLt]

/-! ### The Hessian of an `X₁` potential in two-point form -/

/-- `ψ₁ ≥ |x|⁻²` away from the origin, so `ψ₁ > 0` and `1/ψ₁ ≤ |x|²`. -/
private theorem inv_holderWeight_zero_le {x : ℝ^2} (hx : x ≠ 0) :
    0 < holderWeight 0 x ∧ (holderWeight 0 x)⁻¹ ≤ ‖x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
  have h1 : 0 ≤ 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) := by positivity
  have h2 : 0 ≤ 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) := by positivity
  have hge : (‖x‖ ^ 2)⁻¹ ≤ holderWeight 0 x := by rw [holderWeight_zero_eq, ← e2]; linarith
  have hpos : 0 < (‖x‖ ^ 2)⁻¹ := by positivity
  refine ⟨hpos.trans_le hge, ?_⟩
  calc (holderWeight 0 x)⁻¹ ≤ ((‖x‖ ^ 2)⁻¹)⁻¹ := inv_anti₀ hpos hge
    _ = ‖x‖ ^ 2 := inv_inv _

/-- `1/ψ₁` is Lipschitz on the punctured disc of radius `2`. -/
private theorem abs_inv_holderWeight_zero_sub_le {x z : ℝ^2} (hx : x ≠ 0) (hz : z ≠ 0)
    (hx2 : ‖x‖ ≤ 2) (hz2 : ‖z‖ ≤ 2) :
    |(holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹| ≤ 7000 * ‖x - z‖ := by
  obtain ⟨hax, hqx⟩ := inv_holderWeight_zero_le hx
  obtain ⟨haz, hqz⟩ := inv_holderWeight_zero_le hz
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd0 : 0 ≤ ‖x - z‖ := norm_nonneg _
  have hzx : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
    have := norm_sub_norm_le z x
    rw [norm_sub_rev z x] at this; linarith
  have hz0 := norm_nonneg z
  by_cases hc : 4 * ‖x - z‖ ≤ 3 * ‖x‖
  · have h := abs_holderWeight_zero_sub_le hx hc
    have e : (holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹ =
        (holderWeight 0 z - holderWeight 0 x) * ((holderWeight 0 x)⁻¹ * (holderWeight 0 z)⁻¹) := by
      field_simp
    have hq0 : 0 < (holderWeight 0 x)⁻¹ * (holderWeight 0 z)⁻¹ := by positivity
    rw [e, abs_mul, abs_sub_comm, abs_of_pos hq0]
    have hz' : ‖z‖ ≤ 7 / 4 * ‖x‖ := by linarith
    have hzz : ‖z‖ ^ 2 ≤ 49 / 16 * ‖x‖ ^ 2 := by nlinarith
    have hqq : (holderWeight 0 x)⁻¹ * (holderWeight 0 z)⁻¹ ≤ 49 / 16 * ‖x‖ ^ 4 := by
      calc (holderWeight 0 x)⁻¹ * (holderWeight 0 z)⁻¹ ≤ ‖x‖ ^ 2 * (49 / 16 * ‖x‖ ^ 2) :=
            mul_le_mul hqx (hqz.trans hzz) (by positivity) (by positivity)
        _ = 49 / 16 * ‖x‖ ^ 4 := by ring
    have h4 : ‖x‖ ^ 4 = ‖x‖ ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
    have e3 : ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 4 = ‖x‖ := by
      rw [h4, ← Real.rpow_add hr]; norm_num
    have e7 : ‖x‖ ^ (-(7 / 6) : ℝ) * ‖x‖ ^ 4 ≤ 8 := by
      rw [h4, ← Real.rpow_add hr]
      calc ‖x‖ ^ (-(7 / 6) + 4 : ℝ) ≤ (2 : ℝ) ^ (-(7 / 6) + 4 : ℝ) :=
            Real.rpow_le_rpow hr.le hx2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := by norm_num
    have hp3 : 0 ≤ ‖x‖ ^ (-3 : ℝ) := by positivity
    have hp7 : 0 ≤ ‖x‖ ^ (-(7 / 6) : ℝ) := by positivity
    calc |holderWeight 0 x - holderWeight 0 z| * ((holderWeight 0 x)⁻¹ * (holderWeight 0 z)⁻¹)
        ≤ (200 * ‖x - z‖ * (‖x‖ ^ (-3 : ℝ) + ‖x‖ ^ (-(7 / 6) : ℝ))) * (49 / 16 * ‖x‖ ^ 4) :=
          mul_le_mul h hqq hq0.le (by positivity)
      _ = 200 * (49 / 16) * ‖x - z‖ *
          (‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 4 + ‖x‖ ^ (-(7 / 6) : ℝ) * ‖x‖ ^ 4) := by ring
      _ ≤ 200 * (49 / 16) * ‖x - z‖ * (2 + 8) := by
          gcongr
          rw [e3]; linarith
      _ ≤ 7000 * ‖x - z‖ := by nlinarith
  · push Not at hc
    have hd4 : ‖x - z‖ ≤ 4 := (norm_sub_le x z).trans (by linarith)
    have hsub : |(holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹| ≤ ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
      have h1 : 0 < (holderWeight 0 x)⁻¹ := inv_pos.2 hax
      have h2 : 0 < (holderWeight 0 z)⁻¹ := inv_pos.2 haz
      rw [abs_le]; constructor <;> linarith
    have hx' : ‖x‖ ≤ 4 / 3 * ‖x - z‖ := by linarith
    have hz' : ‖z‖ ≤ 7 / 3 * ‖x - z‖ := by linarith
    have : ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ 65 / 9 * ‖x - z‖ ^ 2 := by nlinarith
    nlinarith

/-- The Hessian entries of `G = (x₀³x₁ - x₀x₁³)/6` are `4`-Lipschitz on the disc of radius `2`. -/
private theorem abs_quarticHessian_sub_le {x z : ℝ^2} (hx : ‖x‖ ≤ 2) (hz : ‖z‖ ≤ 2)
    (k l : Fin 2) :
    |GreenFunction.quarticHessian k l x - GreenFunction.quarticHessian k l z| ≤ 4 * ‖x - z‖ := by
  have hc : ∀ i : Fin 2, |x i - z i| ≤ ‖x - z‖ := fun i ↦ by
    simpa using PiLp.norm_apply_le (x - z) i
  have hxi : ∀ i : Fin 2, |x i| ≤ 2 := fun i ↦
    ((by simpa using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖)).trans hx
  have hzi : ∀ i : Fin 2, |z i| ≤ 2 := fun i ↦
    ((by simpa using PiLp.norm_apply_le z i : |z i| ≤ ‖z‖)).trans hz
  have hd := norm_nonneg (x - z)
  have prod : |x 0 * x 1 - z 0 * z 1| ≤ 4 * ‖x - z‖ := by
    rw [show x 0 * x 1 - z 0 * z 1 = x 0 * (x 1 - z 1) + z 1 * (x 0 - z 0) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul (hxi 0) (hc 1) (abs_nonneg _) (by norm_num)
    have := mul_le_mul (hzi 1) (hc 0) (abs_nonneg _) (by norm_num)
    linarith
  have sq : |(x 0 ^ 2 - x 1 ^ 2) / 2 - (z 0 ^ 2 - z 1 ^ 2) / 2| ≤ 4 * ‖x - z‖ := by
    rw [show (x 0 ^ 2 - x 1 ^ 2) / 2 - (z 0 ^ 2 - z 1 ^ 2) / 2 =
      ((x 0 - z 0) * (x 0 + z 0) - (x 1 - z 1) * (x 1 + z 1)) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs : ∀ i : Fin 2, |x i + z i| ≤ 4 := fun i ↦
      (abs_add_le _ _).trans (by linarith [hxi i, hzi i])
    have e1 := mul_le_mul (hc 0) (hs 0) (abs_nonneg _) hd
    have e2 := mul_le_mul (hc 1) (hs 1) (abs_nonneg _) hd
    have := abs_sub (( x 0 - z 0) * (x 0 + z 0)) ((x 1 - z 1) * (x 1 + z 1))
    rw [abs_mul, abs_mul] at this
    linarith
  unfold GreenFunction.quarticHessian
  split_ifs
  · exact prod
  · rw [show -(x 0 * x 1) - -(z 0 * z 1) = -(x 0 * x 1 - z 0 * z 1) by ring, abs_neg]
    exact prod
  · exact sq

/-- **The Hessian of an `X₁` potential near the origin in two-point form**: for an `X₁` source,
`|∂ₗ∂ₖΨ(x) - ∂ₗ∂ₖΨ(z)| ≤ C M |x - z|^{1/2}` for `x, z` in the open upper half-plane with
`|x|, |z| ≤ 2`, `Ψ = quadrantPotential Ω`: the weighted corrected Hessian of Lemma 6.12 divided by
`ψ₁` (`1/ψ₁` is bounded and Lipschitz on the punctured disc), plus the smooth terms
`Ψ_xy(0) mₖₗ` and `∂₁₁₁₂Ψ(0) ∂ₖ∂ₗG` with `|∂₁₁₁₂Ψ(0)| ≤ 77 M`. -/
theorem exists_abs_hessian_sub_le_of_norm_le_two : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ (k l : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 →
      ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
        |(∂[l] (∂[k] (GreenFunction.quadrantPotential Ω))) x -
            (∂[l] (∂[k] (GreenFunction.quadrantPotential Ω))) z| ≤
          C * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set χ : ℝ^2 → ℝ := SobolevSpace.Approximation.radialCutoff 2 with hχdef
  have hχ : ContDiff ℝ 1 χ := SobolevSpace.Approximation.contDiff_radialCutoff 2 (k := 1)
  have h₁ : ∀ x : ℝ^2, ‖x‖ ≤ 2 → χ x = 1 := fun x hx ↦
    SobolevSpace.Approximation.radialCutoff_eq_one (by norm_num) hx
  have h₀ : ∀ x : ℝ^2, 4 ≤ ‖x‖ → χ x = 0 := fun x hx ↦
    SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num) (by linarith)
  obtain ⟨C₀, hC₀, hH⟩ := exists_abs_correctedHessian_sub_le hχ (by norm_num : (0 : ℝ) < 2) h₁ h₀
  refine ⟨4 * C₀ + 14000 * C₀ + 616, by positivity, fun Ω M h k l x z hx hz hx2 hz2 ↦ ?_⟩
  have hM := h.nonneg
  obtain ⟨hpt, hinc⟩ := hH h k l
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hx; simp at hx
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; simp at hz
  obtain ⟨hax, hqx⟩ := inv_holderWeight_zero_le hx0
  obtain ⟨haz, -⟩ := inv_holderWeight_zero_le hz0
  have hd0 : 0 ≤ ‖x - z‖ := norm_nonneg _
  have hd4 : ‖x - z‖ ≤ 4 := (norm_sub_le x z).trans (by linarith)
  have hs0 : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  have hsq : ‖x - z‖ ≤ 2 * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    have h2 : ‖x - z‖ ^ (1 / 2 : ℝ) ≤ 2 := by
      calc ‖x - z‖ ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hd0 hd4 (by norm_num)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have e : ‖x - z‖ = ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add' hd0 (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_left h2 hs0
    linarith
  have hg : weightedNorm Ω (growWeight 0) ≤ ENNReal.ofReal M :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans h.norm_le
  have hb := (abs_coefficients_le hM h.continuousOn h.odd hg).2
  set Ψ := GreenFunction.quadrantPotential Ω
  set H := correctedHessian χ Ω k l with hHdef
  set b := IncompressibleFlow.quarticCoefficient Ω
  have hΨ : ∀ y : ℝ^2, ‖y‖ ≤ 2 → (∂[l] (∂[k] Ψ)) y =
      H y + IncompressibleFlow.mixedCoefficient Ω * (if k = l then 0 else 1) +
        b * GreenFunction.quarticHessian k l y := by
    intro y hy
    simp only [hHdef, correctedHessian, h₁ y hy, one_mul]
    ring
  have hHq : ∀ y : ℝ^2, 0 < holderWeight 0 y →
      H y = (holderWeight 0 y)⁻¹ * (holderWeight 0 y * H y) := fun y hy ↦ by
    field_simp
  -- the corrected Hessian
  have hHinc : |H x - H z| ≤ (4 * C₀ + 14000 * C₀) * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    rw [hHq x hax, hHq z haz,
      show (holderWeight 0 x)⁻¹ * (holderWeight 0 x * H x) -
          (holderWeight 0 z)⁻¹ * (holderWeight 0 z * H z) =
        (holderWeight 0 x)⁻¹ * (holderWeight 0 x * H x - holderWeight 0 z * H z) +
          ((holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹) * (holderWeight 0 z * H z) by ring]
    have h1 := hinc x z hx hz
    have h2 : |holderWeight 0 z * H z| ≤ C₀ * M := by
      rw [abs_mul, abs_of_pos haz]; exact hpt z hz
    have h3 := abs_inv_holderWeight_zero_sub_le hx0 hz0 hx2 hz2
    have hqx' : (holderWeight 0 x)⁻¹ ≤ 4 := hqx.trans (by nlinarith [norm_nonneg x])
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hax)]
    have t1 : (holderWeight 0 x)⁻¹ * |holderWeight 0 x * H x - holderWeight 0 z * H z| ≤
        4 * (C₀ * M * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
      mul_le_mul hqx' h1 (abs_nonneg _) (by norm_num)
    have t2 : |(holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹| * |holderWeight 0 z * H z| ≤
        7000 * (2 * ‖x - z‖ ^ (1 / 2 : ℝ)) * (C₀ * M) :=
      mul_le_mul (h3.trans (by linarith)) h2 (abs_nonneg _) (by positivity)
    nlinarith
  have hGinc := abs_quarticHessian_sub_le hx2 hz2 k l
  rw [hΨ x hx2, hΨ z hz2,
    show H x + IncompressibleFlow.mixedCoefficient Ω * (if k = l then 0 else 1) +
          b * GreenFunction.quarticHessian k l x -
        (H z + IncompressibleFlow.mixedCoefficient Ω * (if k = l then 0 else 1) +
          b * GreenFunction.quarticHessian k l z) =
      (H x - H z) + b * (GreenFunction.quarticHessian k l x -
        GreenFunction.quarticHessian k l z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have t3 : |b| * |GreenFunction.quarticHessian k l x - GreenFunction.quarticHessian k l z| ≤
      77 * M * (4 * (2 * ‖x - z‖ ^ (1 / 2 : ℝ))) :=
    mul_le_mul hb (hGinc.trans (by linarith)) (abs_nonneg _) (by positivity)
  nlinarith

/-- **The weighted Hessian of an `X₁` potential away from the origin in two-point form**, Part I
(6.62a) with the mixed term kept: `|ψ₁ ∂ₗ∂ₖΨ(x) - ψ₁ ∂ₗ∂ₖΨ(z)| ≤ C M |x - z|^{1/2}` for
`x, z` in the open upper half-plane with `|x|, |z| ≥ 1`; the constant `Ψ_xy(0) mₖₗ` costs
`66 M |ψ₁(x) - ψ₁(z)| ≤ 66 · 400 M |x - z|^{1/2}`. -/
theorem exists_abs_weighted_hessian_sub_le_of_one_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ (k l : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 →
      1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        |holderWeight 0 x * (∂[l] (∂[k] (GreenFunction.quadrantPotential Ω))) x -
            holderWeight 0 z * (∂[l] (∂[k] (GreenFunction.quadrantPotential Ω))) z| ≤
          C * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨Ca, hCa, h62a⟩ := exists_abs_hessian_sub_mixed_sub_le_of_one_le
  refine ⟨Ca + 400 * 66, by positivity, fun Ω M h k l x z hx hz hx1 hz1 ↦ ?_⟩
  have hM := h.nonneg
  have hg : weightedNorm Ω (growWeight 0) ≤ ENNReal.ofReal M :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans h.norm_le
  have ha := (abs_coefficients_le hM h.continuousOn h.odd hg).1
  set a := IncompressibleFlow.mixedCoefficient Ω * (if k = l then 0 else 1) with hadef
  have ha' : |a| ≤ 66 * M := by
    rw [hadef]; split_ifs
    · rw [mul_zero, abs_zero]; positivity
    · rw [mul_one]; exact ha
  have hp := abs_holderWeight_zero_sub_le_sqrt hx1 hz1
  have key := h62a h k l x z hx hz hx1 hz1
  set Ψ := GreenFunction.quadrantPotential Ω
  rw [show holderWeight 0 x * (∂[l] (∂[k] Ψ)) x - holderWeight 0 z * (∂[l] (∂[k] Ψ)) z =
      (holderWeight 0 x * ((∂[l] (∂[k] Ψ)) x - a) - holderWeight 0 z * ((∂[l] (∂[k] Ψ)) z - a)) +
        a * (holderWeight 0 x - holderWeight 0 z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have t := mul_le_mul ha' hp (abs_nonneg _) (by positivity)
  have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  nlinarith

/-- **The size of the lower-order parts of the velocity gradient**: under the near-stream bound
with constant `A`, at a point of the open half-plane inside `B(0, R₄)`,
`|Lₖ(x)|, |L'ₖ(x)| ≤ 20 A C_l |x|` (each term carries `C_l` and a factor `|x|`). -/
theorem abs_lower_le_mul_norm (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A) (hN : NearStreamBound c φ A)
    {x : ℝ^2} (hx : 0 < x 1) (hxR : ‖x‖ < cutoffRadius c 4) (k : Fin 2) :
    |lowerU c φ k x| ≤ 20 * A * c * ‖x‖ ∧ |lowerV c φ k x| ≤ 20 * A * c * ‖x‖ := by
  obtain ⟨-, h1, h0, hP⟩ := hN x hx hxR
  obtain ⟨hw0, hw2, hdw⟩ := inverseFactor_bounds hc hxR
  have hx0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have hx1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  have hn := norm_nonneg x
  have hcx : c * ‖x‖ ≤ 1 / 256 := by
    have h2 : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
    nlinarith
  have hd := hdw k
  -- the near-stream bound gives `|∂ₖP| ≤ A |x|` and `|P| ≤ A |x|²`
  have hP1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x| ≤ A * ‖x‖ :=
    h1.trans (mul_le_mul_of_nonneg_left hx0 hA)
  have hP0 : |(∂[(0 : Fin 2)] (nearStream c φ)) x| ≤ A * ‖x‖ :=
    h0.trans (mul_le_mul_of_nonneg_left hx1 hA)
  have hPk : |(∂[k] (nearStream c φ)) x| ≤ A * ‖x‖ := by
    fin_cases k
    · exact hP0
    · exact hP1
  have hPx : |nearStream c φ x| ≤ A * ‖x‖ * ‖x‖ := by
    have := mul_le_mul hx0 hx1 (abs_nonneg _) hn
    calc |nearStream c φ x| ≤ A * |x 0| * |x 1| := hP
      _ = A * (|x 0| * |x 1|) := by ring
      _ ≤ A * (‖x‖ * ‖x‖) := mul_le_mul_of_nonneg_left this hA
      _ = A * ‖x‖ * ‖x‖ := by ring
  have hw3 : inverseFactor c x ^ 3 ≤ 8 := by
    calc inverseFactor c x ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw0.le hw2 3
      _ = 8 := by norm_num
  have hw2' : inverseFactor c x ^ 2 ≤ 4 := by
    calc inverseFactor c x ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw0.le hw2 2
      _ = 4 := by norm_num
  have hAx : 0 ≤ A * ‖x‖ := mul_nonneg hA hn
  constructor
  -- `Lₖ = -P_y ∂ₖw + (C_l/2)(∂ₖP w³ + 3 P w² ∂ₖw)`, with `|∂ₖw| ≤ 4 C_l`, `w ≤ 2` and
  -- `C_l |x| ≤ 1/256`
  · unfold lowerU
    have t1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x * (∂[k] (inverseFactor c)) x| ≤
        A * ‖x‖ * (4 * c) := by rw [abs_mul]; exact mul_le_mul hP1 hd (abs_nonneg _) hAx
    have t2 : |(∂[k] (nearStream c φ)) x * inverseFactor c x ^ 3| ≤ A * ‖x‖ * 8 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < inverseFactor c x ^ 3)]
      exact mul_le_mul hPk hw3 (by positivity) hAx
    have t3 : |nearStream c φ x * (3 * inverseFactor c x ^ 2 * (∂[k] (inverseFactor c)) x)| ≤
        A * ‖x‖ * ‖x‖ * (3 * 4 * (4 * c)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by positivity : 0 < inverseFactor c x ^ 2)]
      refine mul_le_mul hPx ?_ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw2' (by norm_num)) hd (abs_nonneg _)
        (by norm_num)
    have t23 : |c / 2 * ((∂[k] (nearStream c φ)) x * inverseFactor c x ^ 3 +
        nearStream c φ x * (3 * inverseFactor c x ^ 2 * (∂[k] (inverseFactor c)) x))| ≤
        c / 2 * (A * ‖x‖ * 8 + A * ‖x‖ * ‖x‖ * (3 * 4 * (4 * c))) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t2 t3)) (by positivity)
    calc _ ≤ |(∂[(1 : Fin 2)] (nearStream c φ)) x * (∂[k] (inverseFactor c)) x| +
          |c / 2 * ((∂[k] (nearStream c φ)) x * inverseFactor c x ^ 3 +
            nearStream c φ x * (3 * inverseFactor c x ^ 2 * (∂[k] (inverseFactor c)) x))| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_neg]
      _ ≤ A * ‖x‖ * (4 * c) + c / 2 * (A * ‖x‖ * 8 + A * ‖x‖ * ‖x‖ * (3 * 4 * (4 * c))) :=
          add_le_add t1 t23
      _ = A * c * ‖x‖ * (8 + 24 * (c * ‖x‖)) := by ring
      _ ≤ A * c * ‖x‖ * 20 := by
          have : 0 ≤ A * c * ‖x‖ := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) this
      _ = 20 * A * c * ‖x‖ := by ring
  -- `L'ₖ = P_x ∂ₖw`
  · unfold lowerV
    rw [abs_mul]
    calc |(∂[(0 : Fin 2)] (nearStream c φ)) x| * |(∂[k] (inverseFactor c)) x|
        ≤ A * ‖x‖ * (4 * c) := mul_le_mul hP0 hd (abs_nonneg _) hAx
      _ ≤ 20 * A * c * ‖x‖ := by nlinarith

end Euler.BoundaryBlowup
