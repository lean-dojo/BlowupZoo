/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolder

/-!
# The weighted Hölder bound of the 3D velocity (Part I, (6.62b))

## Motivation

Away from the origin the Hölder part of the energy carries the weight `ψ₁`. Is the weighted
gradient `ψ₁ ∇u` of the 3D velocity `1/2`-Hölder there, with a constant given by the `X₁` norm of
the main source, and does the same hold after the strain at the origin is subtracted? (step 2 of
the Euler outline, the elliptic estimates; question `bb-euler`)

## The idea

For `1 ≤ |x|, |z| < R₄` in the open half-plane the 3D velocity gradient satisfies

`|ψ₁(x) ∂ₖu_j(x) - ψ₁(z) ∂ₖu_j(z)| ≤ C M |x - z|^{1/2}`

and the same for `∇ũ`, `ũ = (u - u_x(0) x, v + u_x(0) y)`, where `M` bounds the `X₁` norm of the
main source of (6.40) (`exists_abs_weighted_rescaledVelocity_sub_le`). The top-order term
`ψ₁ ∇²Ψ` is (6.62a) for the main stream; the correction `Ψ₂`, the factor `r^{-1/2}` and the
lower-order parts contribute `O(|x - z|^{1/2})` since `ψ₁` is bounded and `1/2`-Hölder outside
the unit disc. The gradient of `ũ` differs from the gradient of `u` by the constant `±u_x(0)` on
the diagonal, and a constant times `ψ₁` is `1/2`-Hölder there for the same reason. Part I states
(6.62b) for `ν/4 ≤ |x|, |z| ≤ S` with `ν > 4`, inside this range.

## Main results

* `exists_abs_weighted_rescaledVelocity_sub_le`: (6.62b) for **all** supported rescaled streams
  with `C_l ≤ 1` and `IsSource (mainSource c ω φ) M`, at all `x`, `z` with `x₁, z₁ > 0` and
  `1 ≤ |x|, |z| < R₄`: the weighted increments of `∂ₖu_j` and of `∂ₖũ_j` are at most
  `C M |x - z|^{1/2}`.
* `strainSign j k` (definition): the sign `s_{jk}` in `∂ₖũ_j = ∂ₖu_j - s_{jk} u_x(0)`
  (`s₀₀ = 1`, `s₁₁ = -1`, zero off the diagonal); `abs_strainSign_le` is `|s_{jk}| ≤ 1`.

## Relations

The lower-order parts of the gradient with their increments (`abs_lower_sub_le`,
`abs_increments_le`), the collected constants (`exists_velocityHolder_constants`) and the bounds
of `ψ₁` outside the unit disc (`holderWeight_zero_le_two`, `abs_holderWeight_zero_sub_le_sqrt`)
are in `RescaledVelocityHolder.lean`. The top order (6.62a) with the mixed term is
`exists_abs_hessian_sub_mixed_sub_le_of_one_le` (`HessianHolder.lean`), and
`u_x(0) = -φ_xy(0)` is `partialDeriv_rescaledVelocity_zero_zero` (`RescaledVelocity.lean`).

`RescaledVelocityEstimates.lean` states the bound in terms of `‖ω‖_{X₁}`
(`exists_abs_weighted_rescaledVelocity_sub_le_of_sourceNorm`), and
`Stability/FarCouplingComparison.lean` uses that form and `strainSign`.

## What stays open

Nothing in this module. The constant is not computed. The bound of the main source in `X₁` is a
hypothesis; the pairs are restricted to `1 ≤ |x|, |z| < R₄`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.62).
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-- The sign `s_{jk}` of `∂ₖũ_j = ∂ₖu_j - s_{jk} u_x(0)`: `s₀₀ = 1`, `s₁₁ = -1`, zero off the
diagonal, for `ũ = (u - u_x(0) x, v + u_x(0) y)`. -/
def strainSign (j k : Fin 2) : ℝ :=
  if j = k then (if j = 0 then 1 else -1) else 0

/-- `|s_{jk}| ≤ 1`. -/
theorem abs_strainSign_le (j k : Fin 2) : |strainSign j k| ≤ 1 := by
  unfold strainSign; split_ifs <;> simp

/-- **Part I (6.62b)**, conditional on the main source: there is `C` such that, under the
hypotheses of Section 6.2 with `C_l ≤ 1` and `‖Ω‖_{X₁} ≤ M` for the main source of (6.40), for
`x, z` in the open half-plane with `1 ≤ |x|, |z| < R₄`, the 3D velocity satisfies
`|ψ₁(x) ∂ₖu_j(x) - ψ₁(z) ∂ₖu_j(z)| ≤ C M |x - z|^{1/2}` and the same bound for `∇ũ`, with
`u_x(0)` the strain of the 3D velocity at the origin.

This is the weighted Hölder seminorm of the velocity gradient in the far region. Proof:
`∂ₖu_j` is a second derivative of `Ψ + Ψ₂` times `r^{-1/2}` plus a lower-order part. The weighted
Hessian of `Ψ` is Hölder by (6.62a); the other factors are bounded and Lipschitz, and `ψ₁` is
bounded and `1/2`-Hölder for `|x| ≥ 1`. The term `s_{jk} u_x(0) ψ₁` is Hölder with the constant
`400 |φ_xy(0)|`. -/
theorem exists_abs_weighted_rescaledVelocity_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c ≤ 1 →
      IsSource (mainSource c ω φ) M →
      ∀ x z : ℝ^2, 0 < x 1 → 1 ≤ ‖x‖ → ‖x‖ < cutoffRadius c 4 → 0 < z 1 → 1 ≤ ‖z‖ →
        ‖z‖ < cutoffRadius c 4 → ∀ k j : Fin 2,
          |holderWeight 0 x * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
              holderWeight 0 z * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z| ≤
            C * M * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
          |holderWeight 0 x * ((∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
                strainSign j k * (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c φ y 0)) 0) -
              holderWeight 0 z * ((∂[k] (fun y ↦ rescaledVelocity c φ y j)) z -
                strainSign j k * (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c φ y 0)) 0)| ≤
            C * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hcon⟩ := exists_velocityHolder_constants
  obtain ⟨Ca, hCa, h62a⟩ := exists_abs_hessian_sub_mixed_sub_le_of_one_le
  set K := 2 * (Ca + 400 * C₀ + C₀ * (402 * C₀)) + 2 * C₀ + 55 * C₀
  refine ⟨K + 400 * C₀, by positivity, fun c S M ω φ hS hc1 hΩ x z hx hx1 hxR hz hz1 hzR k j ↦
    ?_⟩
  have hc := hS.scale_pos
  have hφ := hS.stream.contDiff
  have hM := hΩ.nonneg
  have hC₀' : 0 ≤ C₀ := by linarith
  obtain ⟨hN, ha, hcm, hκ⟩ := hcon hS hc1 hΩ
  have hA : 0 ≤ C₀ * M := by positivity
  set t := ‖x - z‖
  have hts : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
  have hct := mul_norm_sub_le_sqrt hc hc1 hxR hzR
  obtain ⟨hLU, hLV, hLUx, hLVx⟩ := abs_lower_sub_le hc hφ hA hN hx hxR hz hzR k
  obtain ⟨-, -, hwinc, -⟩ := abs_increments_le hc hφ hN hx hxR hz hzR k
  obtain ⟨hwx0, hwx2, -⟩ := inverseFactor_bounds hc hxR
  have hψx := holderWeight_zero_le_two hx1
  have hψz := holderWeight_zero_le_two hz1
  have hψx0 := holderWeight_zero_nonneg x
  have hψz0 := holderWeight_zero_nonneg z
  have hψinc := abs_holderWeight_zero_sub_le_sqrt hx1 hz1
  set a := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0
  set κc := 3 / 4 * c ^ 2 * a
  have hκc : |κc| ≤ C₀ * M := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    calc |κc| = 3 / 4 * c ^ 2 * |a| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4 * c ^ 2)]
      _ ≤ 1 * (C₀ * M) := by gcongr; nlinarith
      _ = C₀ * M := one_mul _
  set cm := IncompressibleFlow.mixedCoefficient (mainSource c ω φ)
  -- the weighted top-order term `F = ψ₁ ∂ₖ∂ᵢP`
  have hF (i : Fin 2) :
      |holderWeight 0 x * (∂[k] (∂[i] (nearStream c φ))) x -
        holderWeight 0 z * (∂[k] (∂[i] (nearStream c φ))) z| ≤
        (Ca + 400 * C₀ + C₀ * (402 * C₀)) * M * t ^ (1 / 2 : ℝ) := by
    rw [hessian_nearStream_eq hS hx i k, hessian_nearStream_eq hS hz i k]
    set m : ℝ := if i = k then 0 else 1
    have hm : |m| ≤ 1 := by simp only [m]; split_ifs <;> simp
    set Qx := (∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) x
    set Qz := (∂[k] (∂[i] (GreenFunction.quadrantPotential (mainSource c ω φ)))) z
    set Dx := (∂[k] (∂[i] correctionProfile)) x
    set Dz := (∂[k] (∂[i] correctionProfile)) z
    have hG : |holderWeight 0 x * (Qx - cm * m) - holderWeight 0 z * (Qz - cm * m)| ≤
        Ca * M * t ^ (1 / 2 : ℝ) := h62a hΩ i k x z hx hz hx1 hz1
    have hDx : |Dx| ≤ C₀ := (hκ i k x z).1
    have hDinc : |Dx - Dz| ≤ C₀ * t ^ (1 / 2 : ℝ) := (hκ i k x z).2
    have hψD : |holderWeight 0 x * Dx - holderWeight 0 z * Dz| ≤ 402 * C₀ * t ^ (1 / 2 : ℝ) := by
      refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
      rw [abs_of_nonneg hψz0]
      calc |holderWeight 0 x - holderWeight 0 z| * |Dx| + holderWeight 0 z * |Dx - Dz|
          ≤ (400 * t ^ (1 / 2 : ℝ)) * C₀ + 2 * (C₀ * t ^ (1 / 2 : ℝ)) := by gcongr
        _ = 402 * C₀ * t ^ (1 / 2 : ℝ) := by ring
    rw [show holderWeight 0 x * (Qx - κc * Dx) - holderWeight 0 z * (Qz - κc * Dz) =
        (holderWeight 0 x * (Qx - cm * m) - holderWeight 0 z * (Qz - cm * m)) +
          cm * m * (holderWeight 0 x - holderWeight 0 z) -
          κc * (holderWeight 0 x * Dx - holderWeight 0 z * Dz) by ring]
    calc _ ≤ |holderWeight 0 x * (Qx - cm * m) - holderWeight 0 z * (Qz - cm * m)| +
          |cm| * |m| * |holderWeight 0 x - holderWeight 0 z| +
          |κc| * |holderWeight 0 x * Dx - holderWeight 0 z * Dz| := by
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_mul, abs_mul]
          · rw [abs_mul]
      _ ≤ Ca * M * t ^ (1 / 2 : ℝ) + (C₀ * M) * 1 * (400 * t ^ (1 / 2 : ℝ)) +
          (C₀ * M) * (402 * C₀ * t ^ (1 / 2 : ℝ)) := by gcongr
      _ = (Ca + 400 * C₀ + C₀ * (402 * C₀)) * M * t ^ (1 / 2 : ℝ) := by ring
  have hFz (i : Fin 2) : |holderWeight 0 z * (∂[k] (∂[i] (nearStream c φ))) z| ≤ 2 * (C₀ * M) := by
    rw [abs_mul, abs_of_nonneg hψz0]
    exact mul_le_mul hψz ((hN z hz hzR).1 i k) (abs_nonneg _) (by norm_num)
  -- the weighted gradient increment
  have hmain : |holderWeight 0 x * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
      holderWeight 0 z * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z| ≤
      K * M * t ^ (1 / 2 : ℝ) := by
    have hw : |inverseFactor c x - inverseFactor c z| ≤ t ^ (1 / 2 : ℝ) := by
      have : 8 * c * t = 8 * (c * t) := by ring
      linarith
    have key (i : Fin 2) (L : ℝ^2 → ℝ) (σ : ℝ) (hσ : |σ| = 1)
        (hLinc : |L x - L z| ≤ 20 * (C₀ * M) * c * t) (hLx : |L x| ≤ C₀ * M / 8)
        (hux : (∂[k] (fun y ↦ rescaledVelocity c φ y j)) x =
          σ * ((∂[k] (∂[i] (nearStream c φ))) x * inverseFactor c x) + L x)
        (huz : (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z =
          σ * ((∂[k] (∂[i] (nearStream c φ))) z * inverseFactor c z) + L z) :
        |holderWeight 0 x * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
          holderWeight 0 z * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z| ≤
          K * M * t ^ (1 / 2 : ℝ) := by
      rw [hux, huz]
      set Fx := holderWeight 0 x * (∂[k] (∂[i] (nearStream c φ))) x
      set Fz := holderWeight 0 z * (∂[k] (∂[i] (nearStream c φ))) z
      rw [show holderWeight 0 x * (σ * ((∂[k] (∂[i] (nearStream c φ))) x * inverseFactor c x) +
          L x) - holderWeight 0 z * (σ * ((∂[k] (∂[i] (nearStream c φ))) z *
          inverseFactor c z) + L z) = σ * (Fx * inverseFactor c x - Fz * inverseFactor c z) +
          (holderWeight 0 x * L x - holderWeight 0 z * L z) by simp only [Fx, Fz]; ring]
      have h1 : |Fx * inverseFactor c x - Fz * inverseFactor c z| ≤
          2 * ((Ca + 400 * C₀ + C₀ * (402 * C₀)) * M * t ^ (1 / 2 : ℝ)) +
            2 * (C₀ * M) * t ^ (1 / 2 : ℝ) := by
        refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
        rw [abs_of_pos hwx0]
        calc |Fx - Fz| * inverseFactor c x + |Fz| * |inverseFactor c x - inverseFactor c z|
            ≤ ((Ca + 400 * C₀ + C₀ * (402 * C₀)) * M * t ^ (1 / 2 : ℝ)) * 2 +
              (2 * (C₀ * M)) * t ^ (1 / 2 : ℝ) := by
              gcongr
              · exact hF i
              · exact hFz i
          _ = _ := by ring
      have h2 : |holderWeight 0 x * L x - holderWeight 0 z * L z| ≤ 55 * (C₀ * M) *
          t ^ (1 / 2 : ℝ) := by
        refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
        rw [abs_of_nonneg hψz0]
        calc |holderWeight 0 x - holderWeight 0 z| * |L x| + holderWeight 0 z * |L x - L z|
            ≤ (400 * t ^ (1 / 2 : ℝ)) * (C₀ * M / 8) + 2 * (20 * (C₀ * M) * c * t) := by
              gcongr
          _ = 50 * (C₀ * M) * t ^ (1 / 2 : ℝ) + 40 * (C₀ * M) * (c * t) := by ring
          _ ≤ 50 * (C₀ * M) * t ^ (1 / 2 : ℝ) + 40 * (C₀ * M) * (t ^ (1 / 2 : ℝ) / 8) := by
              gcongr
          _ = 55 * (C₀ * M) * t ^ (1 / 2 : ℝ) := by ring
      calc _ ≤ |σ| * |Fx * inverseFactor c x - Fz * inverseFactor c z| +
            |holderWeight 0 x * L x - holderWeight 0 z * L z| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        _ ≤ 1 * (2 * ((Ca + 400 * C₀ + C₀ * (402 * C₀)) * M * t ^ (1 / 2 : ℝ)) +
            2 * (C₀ * M) * t ^ (1 / 2 : ℝ)) + 55 * (C₀ * M) * t ^ (1 / 2 : ℝ) := by
            rw [hσ]; gcongr
        _ = K * M * t ^ (1 / 2 : ℝ) := by simp only [K]; ring
    fin_cases j
    · refine key 1 (lowerU c φ k) (-1) (by simp) hLU hLUx ?_ ?_
      · change (∂[k] (fun y ↦ rescaledVelocity c φ y 0)) x = _
        rw [partialDeriv_rescaledVelocity_zero_eq_lower hc hφ hxR]; ring
      · change (∂[k] (fun y ↦ rescaledVelocity c φ y 0)) z = _
        rw [partialDeriv_rescaledVelocity_zero_eq_lower hc hφ hzR]; ring
    · refine key 0 (lowerV c φ k) 1 (by simp) (hLV.trans ?_) (hLVx.trans ?_) ?_ ?_
      · have : 0 ≤ C₀ * M * c * t := by positivity
        nlinarith
      · linarith
      · change (∂[k] (fun y ↦ rescaledVelocity c φ y 1)) x = _
        rw [partialDeriv_rescaledVelocity_one_eq_lower hc hφ hxR]; ring
      · change (∂[k] (fun y ↦ rescaledVelocity c φ y 1)) z = _
        rw [partialDeriv_rescaledVelocity_one_eq_lower hc hφ hzR]; ring
  refine ⟨hmain.trans ?_, ?_⟩
  · have : 0 ≤ 400 * C₀ * M * t ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  · have hux0 : (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c φ y 0)) 0 = -a :=
      partialDeriv_rescaledVelocity_zero_zero hS.stream
    rw [hux0, show holderWeight 0 x * ((∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
        strainSign j k * -a) - holderWeight 0 z * ((∂[k] (fun y ↦ rescaledVelocity c φ y j)) z -
        strainSign j k * -a) = (holderWeight 0 x * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) x -
        holderWeight 0 z * (∂[k] (fun y ↦ rescaledVelocity c φ y j)) z) +
        strainSign j k * a * (holderWeight 0 x - holderWeight 0 z) by ring]
    calc _ ≤ K * M * t ^ (1 / 2 : ℝ) + 1 * (C₀ * M) * (400 * t ^ (1 / 2 : ℝ)) := by
          refine (abs_add_le _ _).trans (add_le_add hmain ?_)
          rw [abs_mul, abs_mul]
          gcongr
          exact abs_strainSign_le j k
      _ = (K + 400 * C₀) * M * t ^ (1 / 2 : ℝ) := by ring

end Euler.BoundaryBlowup
