/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocity
public import EulerBlowup.Boundary.Velocity.HessianExpansion
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.Calculus
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# Bounds of the 3D velocity near the origin (Part I, (6.61b))

## Motivation

A planar velocity with an `X₁` vorticity has a bounded gradient, vanishes on the two axes and
decays. Does the 3D velocity near the wall satisfy the same bounds, in terms of the main source?
(step 2 of the Euler outline, the elliptic estimates; question `bb-euler`)

## The idea

On the disc `|x| < R₄` the 3D velocity is `u = -P_y r^{-1/2} + (C_l/2) P r^{-3/2}`,
`v = P_x r^{-1/2}` with `P = Ψ + Ψ₂` (`RescaledVelocity.lean`), where `Ψ` is the main stream, the
grouped quadrant potential of the main source `Ω` of (6.40), and `Ψ₂ = -a C_l² φ_xy(0) κ`. The
decay bounds of `Ψ` from the two-dimensional embeddings (6.59), (6.61a) and the explicit correction
give (6.61b):

`|∇u(x)| + |u(x)/x₁| + |v(x)/x₂| ≲ ⟨x⟩^{-1/32} M`

(in the coordinates `x = (x₁, x₂)` of the paper) for `x` in the open half-plane with `|x| < R₄`,
where `M` bounds the weighted norm `‖|x|²/⟨x⟩² Ω‖_{X₁}` of the main source
(`exists_abs_rescaledVelocity_le_of_mul`) or its `X₁` norm
(`exists_abs_rescaledVelocity_le_of_source`).

The steps are these. The main stream has `|∇²Ψ| ≤ C M ρ`, `|Ψ_y| ≤ C M |x₀| ρ`,
`|Ψ_x| ≤ C M x₁ ρ` and `|Ψ| ≤ C M |x₀| x₁ ρ` with `ρ = ⟨x⟩^{-1/32}`, because it has the germ of
the quadrant potential of `Ω` at every point of the open half-plane. The profile `κ` is smooth,
vanishes on both axes and outside the disc of radius `2`, so it has the same four bounds; its
coefficient `φ_xy(0) = Ψ_xy(0)` is bounded by the limit of the Hessian bound at the origin. So
`P` has the four bounds. On the disc `0 < r^{-1/2} ≤ 2`, `|∂ₖ r^{-1/2}| ≤ 4 C_l` and
`C_l |x_j| ≤ 1/256`, and the formulas of the velocity and of its gradient give the result.

## Main results

The scope is **all** scales, vorticities and streams with `IsSupportedRescaledStream c S ω φ`
and `C_l ≤ 1`; the constants `C` do not depend on them.

* `exists_abs_rescaledVelocity_le_of_mul` ((6.61b)): if `‖|x|²/⟨x⟩² Ω‖_{X₁} ≤ M`, then at every
  `x` with `x₁ > 0` and `|x| < R₄`, `|∂ₖ(u, v)| ≤ C M ⟨x⟩^{-1/32}`,
  `|u| ≤ C M |x₀| ⟨x⟩^{-1/32}` and `|v| ≤ C M x₁ ⟨x⟩^{-1/32}`.
* `exists_abs_rescaledVelocity_le_of_source`: the same bounds from `IsSource (mainSource c ω φ) M`.
* `exists_decay_mainStream_of_mul`, `exists_decay_mainStream_of_source` ((6.61a) for the main
  stream): the four bounds of `Ψ` on the open half-plane, from the weighted norm or from the
  `X₁` norm of the main source.
* `exists_abs_nearStream_le`: the four bounds pass from `Ψ` to `P = Ψ + Ψ₂`, with a constant that
  is uniform in `C_l ≤ 1`.
* `abs_rescaledVelocity_le_of_nearStream`: at a point of `B(0, R₄)`, bounds of `P` with the
  constant `A` give `|∂ₖu_j| ≤ 3A`, `|u| ≤ 3A |x₀|` and `|v| ≤ 2A |x₁|`.
* `exists_bound_correctionProfile`: `|∂ₗ∂ₖκ| ≤ K ρ`, `|κ_y| ≤ K |y₀| ρ`, `|κ_x| ≤ K |y₁| ρ` and
  `|κ| ≤ K |y₀| |y₁| ρ` at **all** points.
* `inverseFactor_bounds`: inside `B(0, R₄)`, `0 < r^{-1/2} ≤ 2` and `|∂ₖ r^{-1/2}| ≤ 4 C_l`.
* `mainStream_eventuallyEq`, `abs_mixedDeriv_zero_le_of_bound`: the germ of the main stream on
  the open half-plane, and the bound of `φ_xy(0)` by any bound of `Ψ_xy` there.

## Relations

The decay bounds of the quadrant potential of a source are `exists_decay_of_mul` and
`exists_decay_of_source` (`HessianExpansion.lean`). The Green representation
`mainStream_eqOn_quadrantPotential` and the identity `mixedDeriv_mainStream_zero` are in
`MainTerms.lean`, and the formulas of the velocity in `RescaledVelocity.lean`.

`RescaledVelocityEstimates.lean` states (6.61b) in terms of the vorticity.
`RescaledVelocityHolder.lean` and `RescaledVelocityComparison.lean` use `inverseFactor_bounds`,
`exists_bound_correctionProfile`, `exists_decay_mainStream_of_mul` and `exists_abs_nearStream_le`
for the Hölder estimate and for the comparison with the 2D velocity. `RemainderPowerBounds.lean`
and `RescaledVelocityRemainder.lean` use `exists_decay_mainStream_of_source`. The two forms of
each result are corollaries of one private statement with a general bound of the main stream.

## What stays open

Nothing in this module. The constants are not computed. The bound of the main source is a
hypothesis here: the transfer from the main source to the vorticity `ω` is (6.42)
(`MainTermsNorm.lean`, `MainTermsWeighted.lean`), which keeps the term `‖|x|⁻¹ ω‖_∞` that the
paper drops in (6.61a).

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40)-(6.49), (6.61).
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology

open PDE (partialDeriv_add partialDeriv_congr_nhds partialDeriv_const partialDeriv_const_smul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- On the disc of radius `2`, `1 ≤ 2 (1 + |y|)^{-1/32}`. -/
theorem one_le_two_mul_rpow_of_norm_le {y : ℝ^2} (hy : ‖y‖ ≤ 2) :
    1 ≤ 2 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
  have h3 : (1 + ‖y‖) ^ (1 / 32 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow (z := ((32 : ℕ) : ℝ)⁻¹) (by positivity)
      (show 1 + ‖y‖ ≤ (2 : ℝ) ^ (32 : ℕ) by norm_num; linarith) (by positivity)
    rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h
    rw [show (1 / 32 : ℝ) = ((32 : ℕ) : ℝ)⁻¹ by norm_num]
    exact h
  have hpos : 0 < (1 + ‖y‖) ^ (1 / 32 : ℝ) := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-! ### The correction profile -/

/-- `a ≤ c₀ t` and `1 ≤ 2ρ` give `a ≤ K t ρ` for `2 c₀ ≤ K`. -/
theorem le_mul_mul_of_le {a c₀ t ρ K : ℝ} (ht : 0 ≤ t) (hc₀ : 0 ≤ c₀) (ha : a ≤ c₀ * t)
    (hρ : 1 ≤ 2 * ρ) (hK : 2 * c₀ ≤ K) : a ≤ K * t * ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  calc a ≤ c₀ * t := ha
    _ ≤ c₀ * t * (2 * ρ) := le_mul_of_one_le_right (mul_nonneg hc₀ ht) hρ
    _ = 2 * c₀ * t * ρ := by ring
    _ ≤ K * t * ρ := by gcongr

private theorem norm_sub_axis (y : ℝ^2) : ‖y - !₂[0, y 1]‖ = |y 0| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_fin_two, ← Real.sqrt_sq_eq_abs]
  simp

private theorem norm_sub_wall (y : ℝ^2) : ‖y - !₂[y 0, 0]‖ = |y 1| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_fin_two, ← Real.sqrt_sq_eq_abs]
  simp

/-- Outside the disc of radius `2` the correction profile and its first and second partial
derivatives vanish. -/
private theorem correctionProfile_derivs_eq_zero {y : ℝ^2} (hy : 2 < ‖y‖) (k l : Fin 2) :
    correctionProfile y = 0 ∧ (∂[k] correctionProfile) y = 0 ∧
      (∂[l] (∂[k] correctionProfile)) y = 0 := by
  have hev := correctionProfile_eventuallyEq_zero hy
  have hev1 : (∂[k] correctionProfile) =ᶠ[𝓝 y] ∂[k] (fun _ : ℝ^2 ↦ (0 : ℝ)) := hev.partialDeriv k
  have hz : ∂[k] (fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun z ↦ partialDeriv_const _
  rw [hz] at hev1
  refine ⟨hev.self_of_nhds, ?_, ?_⟩
  · simpa using hev1.self_of_nhds
  · rw [partialDeriv_congr_nhds l hev1]
    exact partialDeriv_const _

/-- **Bounds of the correction profile** `κ = -(x y³/6) χ`: with `ρ(y) = (1 + |y|)^{-1/32}`,
`|∂ₗ∂ₖκ| ≤ K ρ`, `|κ_y| ≤ K |y₀| ρ`, `|κ_x| ≤ K |y₁| ρ` and `|κ| ≤ K |y₀| |y₁| ρ`. The factor `ρ`
is harmless since `κ` vanishes outside the disc of radius `2`. -/
theorem exists_bound_correctionProfile : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ^2,
    (∀ k l : Fin 2, |(∂[l] (∂[k] correctionProfile)) y| ≤ K * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) ∧
    |(∂[(1 : Fin 2)] correctionProfile) y| ≤ K * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
    |(∂[(0 : Fin 2)] correctionProfile) y| ≤ K * |y 1| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
    |correctionProfile y| ≤ K * |y 0| * |y 1| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
  have hκ : ContDiff ℝ 3 correctionProfile := by exact_mod_cast contDiff_correctionProfile 3
  have hd1 (k : Fin 2) : ContDiff ℝ 2 (∂[k] correctionProfile) := hκ.partialDeriv k
  have hd2 (k l : Fin 2) : ContDiff ℝ 1 (∂[l] (∂[k] correctionProfile)) := (hd1 k).partialDeriv l
  -- the second derivatives are continuous and vanish outside the disc of radius `2`, so they are
  -- bounded by a constant `B`
  set F : ℝ^2 → ℝ := fun y ↦ ∑ k : Fin 2, ∑ l : Fin 2, |(∂[l] (∂[k] correctionProfile)) y|
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦ ?_
    exact ((hd2 k l).continuous).abs
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^2) 2).exists_bound_of_continuousOn
    hF.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by norm_num)))
  have hle (y : ℝ^2) (k l : Fin 2) : |(∂[l] (∂[k] correctionProfile)) y| ≤ B := by
    by_cases hy : ‖y‖ ≤ 2
    · have hFy := hB y (mem_closedBall_zero_iff.mpr hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hFy
      refine le_trans ?_ hFy
      have h1 : |(∂[l] (∂[k] correctionProfile)) y| ≤
          ∑ l' : Fin 2, |(∂[l'] (∂[k] correctionProfile)) y| :=
        Finset.single_le_sum (f := fun l' ↦ |(∂[l'] (∂[k] correctionProfile)) y|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
      have h2 : ∑ l' : Fin 2, |(∂[l'] (∂[k] correctionProfile)) y| ≤ F y :=
        Finset.single_le_sum (f := fun k' ↦ ∑ l' : Fin 2, |(∂[l'] (∂[k'] correctionProfile)) y|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      exact h1.trans h2
    · rw [(correctionProfile_derivs_eq_zero (lt_of_not_ge hy) k l).2.2, abs_zero]
      exact hB0
  -- hence the first derivatives are Lipschitz with the constant `2B`
  have hlip (k : Fin 2) (y z : ℝ^2) :
      |(∂[k] correctionProfile) y - (∂[k] correctionProfile) z| ≤ 2 * B * ‖y - z‖ := by
    have h := (convex_univ : Convex ℝ (univ : Set (ℝ^2))).norm_image_sub_le_of_norm_fderiv_le
      (f := ∂[k] correctionProfile) (C := 2 * B)
      (fun w _ ↦ ((hd1 k).differentiable (by norm_num)) w)
      (fun w _ ↦ (PDE.norm_fderiv_le_sum_norm_partialDeriv _ w).trans (by
        rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [hle w k 0, hle w k 1])) (mem_univ z) (mem_univ y)
    rwa [Real.norm_eq_abs] at h
  -- `κ` vanishes on the axis `y₀ = 0` and on the wall `y₁ = 0`, so `κ_y` vanishes on the axis and
  -- `κ_x` on the wall; the Lipschitz bound gives `|κ_y| ≤ 2B |y₀|` and `|κ_x| ≤ 2B |y₁|`
  have haxis : PDE.Common.VanishesOnCoordinateHyperplane (0 : Fin 2) correctionProfile := by
    intro y hy
    have : y 0 = 0 := hy
    simp [correctionProfile, this]
  have hwall : PDE.Common.VanishesOnCoordinateHyperplane (1 : Fin 2) correctionProfile := by
    intro y hy
    have : y 1 = 0 := hy
    simp [correctionProfile, this]
  have hd (w : ℝ^2) : DifferentiableAt ℝ correctionProfile w :=
    (hκ.differentiable (by norm_num)) w
  have h1 (y : ℝ^2) : |(∂[(1 : Fin 2)] correctionProfile) y| ≤ 2 * B * |y 0| := by
    have hp : (∂[(1 : Fin 2)] correctionProfile) !₂[0, y 1] = 0 :=
      PDE.Common.VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (by decide) haxis
        (by simp [PDE.Common.coordinateHyperplane]) (hd _)
    have := hlip 1 y !₂[0, y 1]
    rwa [hp, sub_zero, norm_sub_axis] at this
  have h0 (y : ℝ^2) : |(∂[(0 : Fin 2)] correctionProfile) y| ≤ 2 * B * |y 1| := by
    have hp : (∂[(0 : Fin 2)] correctionProfile) !₂[y 0, 0] = 0 :=
      PDE.Common.VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (by decide) hwall
        (by simp [PDE.Common.coordinateHyperplane]) (hd _)
    have := hlip 0 y !₂[y 0, 0]
    rwa [hp, sub_zero, norm_sub_wall] at this
  -- on the disc of radius `2`, `|κ| = |y₀| |y₁|³ χ/6 ≤ |y₀| |y₁|`
  have hκle (y : ℝ^2) (hy : ‖y‖ ≤ 2) : |correctionProfile y| ≤ |y 0| * |y 1| := by
    have h1y : |y 1| ≤ 2 := (by simpa using PiLp.norm_apply_le y 1 : |y 1| ≤ ‖y‖).trans hy
    unfold correctionProfile
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (SobolevSpace.Approximation.radialCutoff_nonneg 1 y)]
    have hχ := SobolevSpace.Approximation.radialCutoff_le_one (n := 2) 1 y
    have hsq2 : |y 1| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (y 1)]
    have hsq : |y 1| ^ 3 ≤ 4 * |y 1| := by
      rw [show |y 1| ^ 3 = |y 1| * |y 1| ^ 2 by ring, mul_comm 4]
      exact mul_le_mul_of_nonneg_left hsq2 (abs_nonneg _)
    calc |y 0| * |y 1| ^ 3 / 6 * SobolevSpace.Approximation.radialCutoff 1 y
        ≤ |y 0| * |y 1| ^ 3 / 6 * 1 := by gcongr
      _ ≤ |y 0| * (4 * |y 1|) / 6 := by
          rw [mul_one]; gcongr
      _ ≤ |y 0| * |y 1| := by
          rw [show |y 0| * (4 * |y 1|) / 6 = 2 / 3 * (|y 0| * |y 1|) by ring]
          linarith [mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1))]
  -- inside the disc the decay factor is at least `1/2`; outside it all four functions vanish
  refine ⟨2 * (2 * B + 1), by positivity, fun y ↦ ?_⟩
  by_cases hy : ‖y‖ ≤ 2
  · have hρ := one_le_two_mul_rpow_of_norm_le hy
    have hρ0 : 0 ≤ (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by positivity
    refine ⟨fun k l ↦ ?_, ?_, ?_, ?_⟩
    · have := le_mul_mul_of_le (t := 1) zero_le_one hB0 (by simpa using hle y k l) hρ
        (K := 2 * (2 * B + 1)) (by linarith)
      simpa using this
    · exact le_mul_mul_of_le (abs_nonneg _) (by positivity) (h1 y) hρ (by linarith)
    · exact le_mul_mul_of_le (abs_nonneg _) (by positivity) (h0 y) hρ (by linarith)
    · have := le_mul_mul_of_le (mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1))) zero_le_one
        (by simpa using hκle y hy) hρ (K := 2 * (2 * B + 1)) (by linarith)
      simpa [mul_assoc] using this
  · have hz := correctionProfile_derivs_eq_zero (lt_of_not_ge hy)
    have hρ0 : 0 ≤ (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by positivity
    refine ⟨fun k l ↦ ?_, ?_, ?_, ?_⟩
    · rw [(hz k l).2.2, abs_zero]; positivity
    · rw [(hz 1 0).2.1, abs_zero]; positivity
    · rw [(hz 0 0).2.1, abs_zero]; positivity
    · rw [(hz 0 0).1, abs_zero]; positivity

/-! ### The 3D velocity from bounds of the near stream -/

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-- Inside `B(0, R₄)`: `0 < r^{-1/2} ≤ 2` and `|∂ₖ r^{-1/2}| ≤ 4 C_l`. -/
theorem inverseFactor_bounds (hc : 0 < c) {x : ℝ^2} (hx : ‖x‖ < cutoffRadius c 4) :
    0 < inverseFactor c x ∧ inverseFactor c x ≤ 2 ∧
      ∀ k : Fin 2, |(∂[k] (inverseFactor c)) x| ≤ 4 * c := by
  have hr := radius_pos_of_norm_lt_cutoffRadius hc hx
  have hr4 : 1 / 4 ≤ radius c x := by linarith [le_radius_of_norm_lt hc hx]
  have hw0 := inverseFactor_pos hr
  have hw2 := inverseFactor_le_two hr4
  refine ⟨hw0, hw2, fun k ↦ ?_⟩
  rw [partialDeriv_inverseFactor hr k]
  split_ifs
  · have h3 : inverseFactor c x ^ 3 ≤ 8 := by
      calc inverseFactor c x ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw0.le hw2 3
        _ = 8 := by norm_num
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [abs_zero]; positivity

/-- **Velocity bounds from bounds of the near stream.** At a point `x` of `B(0, R₄)`, if the near
stream `P = Ψ + Ψ₂` satisfies `|P_y| ≤ A |x₀|`, `|P_x| ≤ A |x₁|`, `|P| ≤ A |x₀| |x₁|` and
`|∂ₗ∂ₖP| ≤ A`, then the 3D velocity satisfies `|∂ₖu_j| ≤ 3A`, `|u| ≤ 3A |x₀|` and
`|v| ≤ 2A |x₁|` at `x`. This is the step from the stream to the velocity in (6.61b); it is
pointwise, so it serves every bound of `P`. Proof: the formulas of the velocity and of its
gradient, with `0 < r^{-1/2} ≤ 2`, `|∂ₖ r^{-1/2}| ≤ 4 C_l` and `C_l |x_j| ≤ 1/256` on the disc. -/
theorem abs_rescaledVelocity_le_of_nearStream (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) {A : ℝ} (hA : 0 ≤ A)
    (h1 : |(∂[(1 : Fin 2)] (nearStream c φ)) x| ≤ A * |x 0|)
    (h0 : |(∂[(0 : Fin 2)] (nearStream c φ)) x| ≤ A * |x 1|)
    (hP : |nearStream c φ x| ≤ A * |x 0| * |x 1|)
    (hD : ∀ k l : Fin 2, |(∂[l] (∂[k] (nearStream c φ))) x| ≤ A) :
    (∀ k j : Fin 2, |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤ 3 * A) ∧
      |rescaledVelocity c φ x 0| ≤ 3 * A * |x 0| ∧
      |rescaledVelocity c φ x 1| ≤ 2 * A * |x 1| := by
  obtain ⟨hw0, hw2, hdw⟩ := inverseFactor_bounds hc hx
  have hc0 := mul_abs_le_of_norm_lt hc hx 0
  have hc1 := mul_abs_le_of_norm_lt hc hx 1
  set w := inverseFactor c x
  have hw3 : w ^ 3 ≤ 8 := by
    calc w ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw0.le hw2 3
      _ = 8 := by norm_num
  have hw3' : w ^ 2 ≤ 4 := by
    calc w ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw0.le hw2 2
      _ = 4 := by norm_num
  have ha0 := abs_nonneg (x 0)
  have ha1 := abs_nonneg (x 1)
  have hAx0 : 0 ≤ A * |x 0| := mul_nonneg hA ha0
  have hAx1 : 0 ≤ A * |x 1| := mul_nonneg hA ha1
  have hdk (k : Fin 2) : |(∂[k] (nearStream c φ)) x| ≤ A * (|x 0| + |x 1|) := by
    fin_cases k
    · exact h0.trans (by nlinarith)
    · exact h1.trans (by nlinarith)
  refine ⟨fun k j ↦ ?_, ?_, ?_⟩
  · fin_cases j
    -- `∂ₖu = -(∂ₖ∂_y P) w - ∂_y P ∂ₖw + (C_l/2)(∂ₖP w³ + 3 P w² ∂ₖw)`: the first term is at most
    -- `2A`, and each of the other three has a factor `C_l |x_j| ≤ 1/256`
    · change |(∂[k] (fun y ↦ rescaledVelocity c φ y 0)) x| ≤ 3 * A
      rw [partialDeriv_rescaledVelocity_zero hc hφ hx k]
      set D := (∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) x
      set a := (∂[(1 : Fin 2)] (nearStream c φ)) x
      set b := (∂[k] (nearStream c φ)) x
      set P := nearStream c φ x
      set d := (∂[k] (inverseFactor c)) x
      have hDk : |D| ≤ A := hD 1 k
      have hdk' := hdk k
      have hd := hdw k
      have t1 : |D * w| ≤ 2 * A := by
        rw [abs_mul, abs_of_pos hw0]; nlinarith [abs_nonneg D]
      have t2 : |a * d| ≤ A / 64 := by
        rw [abs_mul]
        calc |a| * |d| ≤ (A * |x 0|) * (4 * c) :=
              mul_le_mul h1 hd (abs_nonneg _) hAx0
          _ = 4 * A * (c * |x 0|) := by ring
          _ ≤ 4 * A * (1 / 256) := by gcongr
          _ ≤ A / 64 := by linarith
      have t3 : |c / 2 * (b * w ^ 3)| ≤ A / 16 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c / 2),
          abs_of_pos (by positivity : 0 < w ^ 3)]
        calc c / 2 * (|b| * w ^ 3) ≤ c / 2 * ((A * (|x 0| + |x 1|)) * 8) := by
              gcongr
          _ = 4 * A * (c * |x 0| + c * |x 1|) := by ring
          _ ≤ 4 * A * (1 / 256 + 1 / 256) := by gcongr
          _ ≤ A / 16 := by linarith
      have t4 : |c / 2 * (P * (3 * w ^ 2 * d))| ≤ A / 16 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c / 2),
          abs_of_pos (by positivity : 0 < (3 : ℝ)), abs_of_pos (by positivity : 0 < w ^ 2)]
        calc c / 2 * (|P| * (3 * w ^ 2 * |d|)) ≤
            c / 2 * ((A * |x 0| * |x 1|) * (3 * 4 * (4 * c))) := by gcongr
          _ = 24 * A * (c * |x 0|) * (c * |x 1|) := by ring
          _ ≤ 24 * A * (1 / 256) * (1 / 256) := by gcongr
          _ ≤ A / 16 := by nlinarith
      calc |-(D * w + a * d) + c / 2 * (b * w ^ 3 + P * (3 * w ^ 2 * d))|
          ≤ |D * w| + |a * d| + (|c / 2 * (b * w ^ 3)| + |c / 2 * (P * (3 * w ^ 2 * d))|) := by
            rw [mul_add]
            refine (abs_add_le _ _).trans (add_le_add ?_ (abs_add_le _ _))
            rw [abs_neg]; exact abs_add_le _ _
        _ ≤ 3 * A := by linarith
    -- `∂ₖv = (∂ₖ∂_x P) w + ∂_x P ∂ₖw`
    · change |(∂[k] (fun y ↦ rescaledVelocity c φ y 1)) x| ≤ 3 * A
      rw [partialDeriv_rescaledVelocity_one hc hφ hx k]
      have hDk : |(∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x| ≤ A := hD 0 k
      have hd := hdw k
      have t1 : |(∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x * w| ≤ 2 * A := by
        rw [abs_mul, abs_of_pos hw0]; nlinarith [abs_nonneg ((∂[k] (∂[(0 : Fin 2)]
          (nearStream c φ))) x)]
      have t2 : |(∂[(0 : Fin 2)] (nearStream c φ)) x * (∂[k] (inverseFactor c)) x| ≤ A / 64 := by
        rw [abs_mul]
        calc |(∂[(0 : Fin 2)] (nearStream c φ)) x| * |(∂[k] (inverseFactor c)) x|
            ≤ (A * |x 1|) * (4 * c) := mul_le_mul h0 hd (abs_nonneg _) hAx1
          _ = 4 * A * (c * |x 1|) := by ring
          _ ≤ 4 * A * (1 / 256) := by gcongr
          _ ≤ A / 64 := by linarith
      exact (abs_add_le _ _).trans (by linarith)
  -- `u = -P_y w + (C_l/2) P w³`, with `|P_y| ≤ A |x₀|` and `|P| ≤ A |x₀| |x₁|`
  · rw [rescaledVelocity_zero_eq hc hφ hx]
    have t1 : |-(∂[(1 : Fin 2)] (nearStream c φ)) x * w| ≤ 2 * (A * |x 0|) := by
      rw [abs_mul, abs_neg, abs_of_pos hw0]; nlinarith [abs_nonneg ((∂[(1 : Fin 2)]
        (nearStream c φ)) x)]
    have t2 : |c / 2 * nearStream c φ x * w ^ 3| ≤ A * |x 0| / 64 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c / 2),
        abs_of_pos (by positivity : 0 < w ^ 3)]
      calc c / 2 * |nearStream c φ x| * w ^ 3 ≤ c / 2 * (A * |x 0| * |x 1|) * 8 := by gcongr
        _ = 4 * (A * |x 0|) * (c * |x 1|) := by ring
        _ ≤ 4 * (A * |x 0|) * (1 / 256) := by gcongr
        _ ≤ A * |x 0| / 64 := by linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 3 * A * |x 0| := by linarith
  -- `v = P_x w`, with `|P_x| ≤ A |x₁|`
  · rw [rescaledVelocity_one_eq hc hφ hx, abs_mul, abs_of_pos hw0]
    nlinarith [abs_nonneg ((∂[(0 : Fin 2)] (nearStream c φ)) x)]

/-! ### The near stream from bounds of the main source -/

/-- On the open half-plane the main stream and the quadrant potential of the main source have the
same germ. -/
theorem mainStream_eventuallyEq (hS : IsSupportedRescaledStream c S ω φ) {x : ℝ^2}
    (hx : 0 < x 1) : mainStream c φ =ᶠ[𝓝 x] GreenFunction.quadrantPotential (mainSource c ω φ) := by
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact mainStream_eqOn_quadrantPotential hS (le_of_lt hy)

/-- **The coefficient `φ_xy(0)` of the correction** is bounded by any bound of the mixed derivative
of the main stream on the open half-plane: `φ_xy(0) = Ψ_xy(0)` (6.43) is the interior limit. -/
theorem abs_mixedDeriv_zero_le_of_bound (hS : IsSupportedRescaledStream c S ω φ) {B : ℝ}
    (hB : ∀ y : ℝ^2, 0 < y 1 → |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (mainStream c φ))) y| ≤ B) :
    |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ B := by
  have hΨ2 : ContDiff ℝ 2 (mainStream c φ) := contDiff_mainStream hS.scale_pos hS.stream.contDiff
  have hg : Continuous (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (mainStream c φ))) :=
    ((hΨ2.partialDeriv 1 (k := 1)).partialDeriv 0 (k := 0)).continuous
  have hlim : Tendsto (fun y ↦ |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (mainStream c φ))) y|)
      (𝓝[{y : ℝ^2 | 0 < y 1}] 0) (𝓝 |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0|) := by
    rw [← mixedDeriv_mainStream_zero hS]
    exact (hg.abs.tendsto 0).mono_left nhdsWithin_le_nhds
  have : (𝓝[{y : ℝ^2 | 0 < y 1}] (0 : ℝ^2)).NeBot := by
    rw [← upperHalfPlane_eq_setOf]; exact Boussinesq.neBot_upperHalfPlane
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy ↦ hB y hy)

/-- **Bounds of the near stream** `P = Ψ + Ψ₂` from bounds of the main stream `Ψ` on the open
half-plane: if `Ψ`, `Ψ_x`, `Ψ_y` and `∇²Ψ` obey the bounds of (6.59b) and (6.61a) with constant
`B` and decay factor `ρ(y) = (1 + |y|)^{-1/32}`, so does `P` with constant `C B`, uniformly in
`C_l ≤ 1`. The coefficient `φ_xy(0) = Ψ_xy(0)` of `Ψ₂` is bounded by the interior limit of the
Hessian bound. -/
theorem exists_abs_nearStream_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃c S B : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄,
    IsSupportedRescaledStream c S ω φ → c ≤ 1 → 0 ≤ B →
    (∀ y : ℝ^2, 0 < y 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (mainStream c φ))) y| ≤ B * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[(1 : Fin 2)] (mainStream c φ)) y| ≤ B * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[(0 : Fin 2)] (mainStream c φ)) y| ≤ B * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |mainStream c φ y| ≤ B * |y 0| * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) →
    ∀ x : ℝ^2, 0 < x 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (nearStream c φ))) x| ≤
        C * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[(1 : Fin 2)] (nearStream c φ)) x| ≤ C * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * |x 0| ∧
      |(∂[(0 : Fin 2)] (nearStream c φ)) x| ≤ C * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * |x 1| ∧
      |nearStream c φ x| ≤ C * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * |x 0| * |x 1| := by
  obtain ⟨K, hK, hκ⟩ := exists_bound_correctionProfile
  refine ⟨1 + K, by positivity, fun c S B ω φ hS hc1 hB hΨ x hx ↦ ?_⟩
  have hc := hS.scale_pos
  have hφ := hS.stream.contDiff
  have hΨ2 : ContDiff ℝ 2 (mainStream c φ) := contDiff_mainStream hc hφ
  set a := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 with ha
  -- the coefficient of the correction
  have hρle (y : ℝ^2) : (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  have haB : |a| ≤ B := abs_mixedDeriv_zero_le_of_bound hS fun y hy ↦
    ((hΨ y hy).1 1 0).trans (by nlinarith [hρle y])
  set κc := 3 / 4 * c ^ 2 * a
  have hκc : |κc| ≤ B := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4),
      abs_of_nonneg (by positivity : 0 ≤ c ^ 2)]
    nlinarith [abs_nonneg a]
  have hcorr : streamCorrection c φ = fun y ↦ -κc * correctionProfile y := rfl
  have hκd : ContDiff ℝ 2 (streamCorrection c φ) := by
    exact_mod_cast contDiff_streamCorrection c φ 2
  obtain ⟨hD, h1, h0, hP⟩ := hΨ x hx
  obtain ⟨kD, k1, k0, kP⟩ := hκ x
  have hρ0 : 0 ≤ (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
  have hx1 : |x 1| = x 1 := abs_of_pos hx
  -- derivatives of the correction
  have c1 : (∂[(1 : Fin 2)] (streamCorrection c φ)) x =
      -κc * (∂[(1 : Fin 2)] correctionProfile) x := by
    rw [hcorr]; exact partialDeriv_const_mul_apply _ _ _ _
  have c0 : (∂[(0 : Fin 2)] (streamCorrection c φ)) x =
      -κc * (∂[(0 : Fin 2)] correctionProfile) x := by
    rw [hcorr]; exact partialDeriv_const_mul_apply _ _ _ _
  have cD (k l : Fin 2) : (∂[l] (∂[k] (streamCorrection c φ))) x =
      -κc * (∂[l] (∂[k] correctionProfile)) x := by
    have hfun : ∂[k] (streamCorrection c φ) = fun y ↦ -κc * (∂[k] correctionProfile) y := by
      funext y; rw [hcorr]; exact partialDeriv_const_mul_apply _ _ _ _
    rw [hfun]; exact partialDeriv_const_mul_apply _ _ _ _
  have hd1 : DifferentiableAt ℝ (mainStream c φ) x := hΨ2.differentiable (by norm_num) x
  have hd2 : DifferentiableAt ℝ (streamCorrection c φ) x := hκd.differentiable (by norm_num) x
  have hsum : nearStream c φ = fun y ↦ mainStream c φ y + streamCorrection c φ y := rfl
  refine ⟨fun k l ↦ ?_, ?_, ?_, ?_⟩
  · rw [hsum, IncompressibleFlow.partialDeriv_partialDeriv_add k l hΨ2.contDiffAt hκd.contDiffAt,
      cD k l]
    calc |(∂[l] (∂[k] (mainStream c φ))) x + -κc * (∂[l] (∂[k] correctionProfile)) x|
        ≤ |(∂[l] (∂[k] (mainStream c φ))) x| + |κc| * |(∂[l] (∂[k] correctionProfile)) x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg]
      _ ≤ B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) + B * (K * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) := by
          gcongr
          · exact hD k l
          · exact kD k l
      _ = (1 + K) * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by ring
  · rw [hsum, partialDeriv_add hd1 hd2, c1]
    calc |(∂[(1 : Fin 2)] (mainStream c φ)) x + -κc * (∂[(1 : Fin 2)] correctionProfile) x|
        ≤ |(∂[(1 : Fin 2)] (mainStream c φ)) x| +
            |κc| * |(∂[(1 : Fin 2)] correctionProfile) x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg]
      _ ≤ B * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) +
          B * (K * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) := by
          gcongr
      _ = (1 + K) * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * |x 0| := by ring
  · rw [hsum, partialDeriv_add hd1 hd2, c0]
    calc |(∂[(0 : Fin 2)] (mainStream c φ)) x + -κc * (∂[(0 : Fin 2)] correctionProfile) x|
        ≤ |(∂[(0 : Fin 2)] (mainStream c φ)) x| +
            |κc| * |(∂[(0 : Fin 2)] correctionProfile) x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg]
      _ ≤ B * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) +
          B * (K * |x 1| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) := by
          gcongr
      _ = (1 + K) * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * |x 1| := by rw [hx1]; ring
  · change |mainStream c φ x + -κc * correctionProfile x| ≤ _
    calc |mainStream c φ x + -κc * correctionProfile x|
        ≤ |mainStream c φ x| + |κc| * |correctionProfile x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg]
      _ ≤ B * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) +
          B * (K * |x 0| * |x 1| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) := by
          gcongr
      _ = (1 + K) * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * |x 0| * |x 1| := by rw [hx1]; ring

/-- Bounds of the quadrant potential of the main source transfer to the main stream on the open
half-plane. -/
private theorem mainStream_bounds_of (hS : IsSupportedRescaledStream c S ω φ) {B : ℝ}
    (hQ : ∀ y : ℝ^2, 0 < y 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (GreenFunction.quadrantPotential (mainSource c ω φ)))) y| ≤
        B * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[1] (GreenFunction.quadrantPotential (mainSource c ω φ))) y| ≤
        B * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[0] (GreenFunction.quadrantPotential (mainSource c ω φ))) y| ≤
        B * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |GreenFunction.quadrantPotential (mainSource c ω φ) y| ≤
        B * |y 0| * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ))
    (y : ℝ^2) (hy : 0 < y 1) :
    (∀ k l : Fin 2, |(∂[l] (∂[k] (mainStream c φ))) y| ≤ B * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[(1 : Fin 2)] (mainStream c φ)) y| ≤ B * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[(0 : Fin 2)] (mainStream c φ)) y| ≤ B * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |mainStream c φ y| ≤ B * |y 0| * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
  have hev := mainStream_eventuallyEq hS hy
  obtain ⟨hD, h1, h0, hP⟩ := hQ y hy
  refine ⟨fun k l ↦ ?_, ?_, ?_, ?_⟩
  · rw [secondPartialDeriv_congr hev l k]; exact hD k l
  · rw [partialDeriv_congr_nhds 1 hev]; exact h1
  · rw [partialDeriv_congr_nhds 0 hev]; exact h0
  · rw [hev.self_of_nhds]; exact hP

/-- **(6.61a) for the main stream**, from the weighted norm `‖|x|²/⟨x⟩² Ω‖_{X₁} ≤ M` of the main
source `Ω`: on the open half-plane `|∇²Ψ| ≤ C M ⟨x⟩^{-1/32}`, `|Ψ_y| ≤ C M |x₀| ⟨x⟩^{-1/32}`,
`|Ψ_x| ≤ C M x₁ ⟨x⟩^{-1/32}` and `|Ψ| ≤ C M |x₀| x₁ ⟨x⟩^{-1/32}`. -/
theorem exists_decay_mainStream_of_mul : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄,
    IsSupportedRescaledStream c S ω φ → 0 ≤ M →
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤ ENNReal.ofReal M →
    ∀ y : ℝ^2, 0 < y 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (mainStream c φ))) y| ≤
        C * M * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[(1 : Fin 2)] (mainStream c φ)) y| ≤ C * M * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[(0 : Fin 2)] (mainStream c φ)) y| ≤ C * M * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |mainStream c φ y| ≤ C * M * |y 0| * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C, hC, hD⟩ := exists_decay_of_mul
  refine ⟨C, hC, fun c S M ω φ hS hM hn y hy ↦ ?_⟩
  exact mainStream_bounds_of hS (B := C * M) (fun z hz ↦ hD hM
    (continuous_mainSource hS).continuousOn (fun w hw ↦ mainSource_coordinateReflection hS hw)
    hn z hz) y hy

/-- **(6.61a) for the main stream**, from the `X₁` norm of the main source: the four bounds of
`exists_decay_mainStream_of_mul` on the open half-plane, with `M` a bound of `‖Ω‖_{X₁}`. Proof:
the decay bounds `exists_decay_of_source` of the quadrant potential, and the main stream has the
germ of this potential at every point of the open half-plane. -/
theorem exists_decay_mainStream_of_source : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄,
    IsSupportedRescaledStream c S ω φ → IsSource (mainSource c ω φ) M →
    ∀ y : ℝ^2, 0 < y 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (mainStream c φ))) y| ≤
        C * M * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[(1 : Fin 2)] (mainStream c φ)) y| ≤ C * M * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[(0 : Fin 2)] (mainStream c φ)) y| ≤ C * M * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |mainStream c φ y| ≤ C * M * |y 0| * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C, hC, hD⟩ := exists_decay_of_source
  exact ⟨C, hC, fun c S M ω φ hS hΩ y hy ↦
    mainStream_bounds_of hS (B := C * M) (fun z hz ↦ hD hΩ z hz) y hy⟩

/-- The velocity bounds from main-stream bounds with constant `B`. -/
private theorem exists_abs_rescaledVelocity_le_of_bounds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S B : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 → 0 ≤ B →
    (∀ y : ℝ^2, 0 < y 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] (mainStream c φ))) y| ≤ B * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[(1 : Fin 2)] (mainStream c φ)) y| ≤ B * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[(0 : Fin 2)] (mainStream c φ)) y| ≤ B * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
      |mainStream c φ y| ≤ B * |y 0| * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) →
    ∀ x : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
      (∀ k j : Fin 2, |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤
        C * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |rescaledVelocity c φ x 0| ≤ C * B * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |rescaledVelocity c φ x 1| ≤ C * B * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C, hC, hN⟩ := exists_abs_nearStream_le
  refine ⟨3 * C, by positivity, fun c S B ω φ hS hc1 hB hΨ x hx hxR ↦ ?_⟩
  obtain ⟨hD, h1, h0, hP⟩ := hN hS hc1 hB hΨ x hx
  have hA : 0 ≤ C * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
  obtain ⟨hgrad, hu, hv⟩ := abs_rescaledVelocity_le_of_nearStream hS.scale_pos hS.stream.contDiff
    hxR hA h1 h0 (by simpa [mul_assoc] using hP) hD
  have hx1 : |x 1| = x 1 := abs_of_pos hx
  refine ⟨fun k j ↦ (hgrad k j).trans (le_of_eq (by ring)), hu.trans (le_of_eq (by ring)),
    hv.trans ?_⟩
  rw [hx1]
  have : 0 ≤ C * B * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * x 1 := mul_nonneg hA hx.le
  nlinarith

/-- **Part I (6.61b)**, from the weighted norm of the main source: there is `C` such that, for the
3D velocity `(u, v)` of a rescaled stream function under the hypotheses of Section 6.2 with
`C_l ≤ 1` and `‖|x|²/⟨x⟩² Ω‖_{X₁} ≤ M` for the main source `Ω` of (6.40), at every point `x` of the
open half-plane with `|x| < R₄`, `|∇(u, v)| ≤ C M ⟨x⟩^{-1/32}`, `|u| ≤ C M |x₀| ⟨x⟩^{-1/32}` and
`|v| ≤ C M x₁ ⟨x⟩^{-1/32}`.

These are the bounds of a planar velocity, for the velocity of the cylinder near the wall. Proof:
the decay bounds of the main stream (`exists_decay_mainStream_of_mul`) pass to the near stream
`Ψ + Ψ₂` (`exists_abs_nearStream_le`) and then to the velocity
(`abs_rescaledVelocity_le_of_nearStream`). -/
theorem exists_abs_rescaledVelocity_le_of_mul : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 → 0 ≤ M →
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤ ENNReal.ofReal M →
    ∀ x : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
      (∀ k j : Fin 2, |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤
        C * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |rescaledVelocity c φ x 0| ≤ C * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |rescaledVelocity c φ x 1| ≤ C * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C₁, hC₁, hΨ⟩ := exists_decay_mainStream_of_mul
  obtain ⟨C₂, hC₂, hV⟩ := exists_abs_rescaledVelocity_le_of_bounds
  refine ⟨C₂ * C₁, by positivity, fun c S M ω φ hS hc1 hM hn x hx hxR ↦ ?_⟩
  have h := hV hS hc1 (by positivity) (hΨ hS hM hn) x hx hxR
  simpa only [mul_assoc] using h

/-- **Part I (6.61b)**, from the `X₁` norm of the main source: under `C_l ≤ 1` and
`IsSource (mainSource c ω φ) M` the bounds of `exists_abs_rescaledVelocity_le_of_mul` hold at
every point of the open half-plane with `|x| < R₄`. Proof: the same three steps, starting from
`exists_decay_mainStream_of_source`. -/
theorem exists_abs_rescaledVelocity_le_of_source : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 →
    IsSource (mainSource c ω φ) M →
    ∀ x : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius c 4 →
      (∀ k j : Fin 2, |(∂[k] (fun y ↦ rescaledVelocity c φ y j)) x| ≤
        C * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |rescaledVelocity c φ x 0| ≤ C * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |rescaledVelocity c φ x 1| ≤ C * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨C₁, hC₁, hΨ⟩ := exists_decay_mainStream_of_source
  obtain ⟨C₂, hC₂, hV⟩ := exists_abs_rescaledVelocity_le_of_bounds
  refine ⟨C₂ * C₁, by positivity, fun c S M ω φ hS hc1 hΩ x hx hxR ↦ ?_⟩
  have h := hV hS hc1 (by have := hΩ.nonneg; positivity) (hΨ hS hΩ) x hx hxR
  simpa only [mul_assoc] using h

end Euler.BoundaryBlowup
