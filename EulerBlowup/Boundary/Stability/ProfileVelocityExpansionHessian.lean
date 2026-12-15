/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileVelocityExpansionStream
public import EulerBlowup.Boundary.Velocity.HessianHolder
import EulerBlowup.Boundary.Stability.ResidualNearTools

/-!
# The error stream of the profile velocity near the origin

## Motivation

The 3D stream of the truncated profile near the origin is the Boussinesq profile stream plus a
quadratic term plus an error stream `Ê`. How fast does `Ê` vanish at the origin, and how
regular is its Hessian, which enters the gradient of the velocity difference? (step 4 of the
Euler outline, the comparison of Part I, Sections 6.4.5 and 6.4.9; question `bb-euler`)

## The idea

For the corrected source `Ω̃` of `ProfileVelocityExpansionSource.lean` with `‖Ω̃‖_{X₁} ≤ M` and
the error stream `Ê = qP(Ω̃) - m x₀x₁ - a κ + Ψ₂` of `ProfileVelocityExpansionStream.lean`:

* `D²Ê = O((M + C_l) |x|²)` on `{x₁ > 0, |x| < 2}` (Lemma 6.11 for `Ω̃` and the explicit correction
  profile), so `DÊ = O((M + C_l) |x|³)` and `Ê = O((M + C_l) |x|⁴)` by integration from the origin
  (`exists_profileStreamError_bounds`);
* `D²Ê` is the corrected Hessian of Lemma 6.12 plus `d_q χ₀ D²G + γ D²κ`, so it has near bounds of
  order `3/2` (`exists_isNearBound_hessian_profileStreamError`);
* point bounds of order `n` (`HasOrderBounds`: `|f| ≤ a |x|ⁿ` and `‖Df‖ ≤ a |x|^{n-1}`) multiply
  with added orders and give near bounds of order `n - 1/2` (`IsNearBound.of_hasOrderBounds`).

## Main results

* `exists_profileStreamError_bounds`: for `‖Ω̃‖_{X₁} ≤ M`, `0 ≤ c ≤ 1` and `|Ψ_xy(0)| ≤ B`, on
  `{x₁ > 0, |x| < 2}`, `|D²Ê| ≤ K (M + c) |x|²`, `|DÊ| ≤ K (M + c) |x|³` and
  `|Ê| ≤ K (M + c) |x|⁴` (all profiles, all scales and streams with these hypotheses).
* `exists_isNearBound_hessian_profileStreamError`: the second derivatives of `Ê` have near
  bounds of order `3/2` with constant `K (M + c)` (the same scope).
* `exists_isNearBound_correctedHessian`: the corrected Hessian of an `X₁` source with
  `‖Ω‖_{X₁} ≤ M` has near bounds of order `3/2` (Part I, Lemmas 6.11 and 6.12; all such
  sources).
* `HasOrderBounds` (definition): point bounds of order `n` at a point, with its algebra
  `HasOrderBounds.add`, `HasOrderBounds.mul` (the orders add), `HasOrderBounds.lower`,
  `HasOrderBounds.partialDeriv_mul` and the instances `hasOrderBounds_coord`,
  `hasOrderBounds_quarticHessian`, `exists_hasOrderBounds_radialCutoff`,
  `exists_hasOrderBounds_correctionProfile`.
* `IsNearBound.of_hasOrderBounds`: point bounds of order `1 ≤ n ≤ 3` give near bounds of order
  `n - 1/2`; `IsNearBound.of_hasOrderBounds_zero`: order `0` gives `-1/2`;
  `IsNearBound.mul_bounded`: a factor of order `-1/2` keeps the order.

## Relations

The corrected Hessian and its Hölder estimate are in `Velocity/HessianHolder.lean`; the
coefficients are bounded by `abs_coefficients_le` (`Velocity/HessianExpansion.lean`). The error
stream `profileStreamError` and the corrected source `correctedProfileSource` are defined in
`ProfileVelocityExpansionStream.lean` and `ProfileVelocityExpansionSource.lean`. The near bounds
`IsNearBound` are in `NearBounds.lean`, and the bounds of the correction profile in
`ProfileVelocityExpansionFactors.lean`.

`exists_isProfileVelocityExpansion_of_isSource` (`ProfileVelocityExpansion.lean`) uses the two
bounds of the error stream and the algebra of `HasOrderBounds`. `CouplingSourceVelocity.lean`
uses `exists_isNearBound_correctedHessian` and the algebra.

## What stays open

Nothing in this module. The constant `K` is not computed; it depends on the profile through
`|ω̄_x(0)|` and on `B`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Lemmas 6.11, 6.12,
  Sections 6.4.5 and 6.4.9.
-/
@[expose] public noncomputable section

open PDE (partialDeriv_add partialDeriv_coord secondPartialDeriv_add)

open PDE (partialDeriv_sub secondPartialDeriv_sub)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow PDE.Common
open PDE (laplacian)
open GreenFunction (quadrantPotential quarticHessian)
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {c M : ℝ} {ω Ψ : ℝ^2 → ℝ}

/-! ### The error stream -/

/-- The coefficient `γ = -a - (3/4) c² Ψ_xy(0)` of `κ` in the error stream. -/
private def errorCoefficient (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) : ℝ :=
  -profileSourceCorrection P c - 3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ψ)) 0

/-- `|γ| ≤ ((3/2) |ω̄_x(0)| + (3/4) B) c` for `0 ≤ c ≤ 1` and `|Ψ_xy(0)| ≤ B`. -/
private theorem abs_errorCoefficient_le {B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hBs : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ψ)) 0| ≤ B) :
    |errorCoefficient P c Ψ| ≤ (3 / 2 * |xDerivAtOrigin P.vorticity| + 3 / 4 * B) * c := by
  simp only [errorCoefficient, profileSourceCorrection]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg (sq_nonneg c),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)]
  have : c ^ 2 ≤ c := pow_le_of_le_one hc0 hc1 (by norm_num)
  have h1 : 3 / 4 * c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ψ)) 0| ≤ 3 / 4 * c * B := by
    have := mul_le_mul this hBs (abs_nonneg _) hc0
    nlinarith
  nlinarith [abs_nonneg (xDerivAtOrigin P.vorticity)]

/-- `Ê = (qP(Ω̃) - m x₀x₁) + γ κ`. -/
private theorem profileStreamError_eq (P : FrozenProfile) (c : ℝ) (ω Ψ : ℝ^2 → ℝ) :
    profileStreamError P c ω Ψ = fun y ↦
      (quadrantPotential (correctedProfileSource P c ω Ψ) y -
        mixedCoefficient (correctedProfileSource P c ω Ψ) * (y 0 * y 1)) +
      errorCoefficient P c Ψ * correctionProfile y := by
  funext y
  simp only [profileStreamError, streamCorrection, errorCoefficient]
  ring

/-- The first derivatives of the error stream at the points of the open upper half-plane. -/
private theorem partialDeriv_profileStreamError (hsrc : IsSource (correctedProfileSource P c ω Ψ) M)
    {y : ℝ^2} (hy : y ∈ upperHalfPlane) (k : Fin 2) :
    (∂[k] (profileStreamError P c ω Ψ)) y =
      (∂[k] (quadrantPotential (correctedProfileSource P c ω Ψ))) y -
        mixedCoefficient (correctedProfileSource P c ω Ψ) * (if k = 0 then y 1 else y 0) +
      errorCoefficient P c Ψ * (∂[k] correctionProfile) y := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hq : DifferentiableAt ℝ (quadrantPotential (correctedProfileSource P c ω Ψ)) y :=
    (hsrc.isHalfPlaneStream.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (fun x : ℝ^2 ↦
      mixedCoefficient (correctedProfileSource P c ω Ψ) * (x 0 * x 1)) y :=
    (differentiableAt_const _).mul
      (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).mul
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
  have hκ : DifferentiableAt ℝ (fun x ↦ errorCoefficient P c Ψ * correctionProfile x) y :=
    (differentiableAt_const _).mul
      ((contDiff_correctionProfile 1).differentiable (by norm_num) y)
  rw [profileStreamError_eq, partialDeriv_add (f := fun x ↦
    quadrantPotential (correctedProfileSource P c ω Ψ) x -
      mixedCoefficient (correctedProfileSource P c ω Ψ) * (x 0 * x 1)) (hq.sub hp) hκ,
    partialDeriv_sub hq hp]
  simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_mul_coord]

/-- The second derivatives of the error stream at the points of the open upper half-plane. -/
private theorem partialDeriv_partialDeriv_profileStreamError
    (hsrc : IsSource (correctedProfileSource P c ω Ψ) M) {y : ℝ^2} (hy : y ∈ upperHalfPlane)
    (k l : Fin 2) :
    (∂[l] (∂[k] (profileStreamError P c ω Ψ))) y =
      ((∂[l] (∂[k] (quadrantPotential (correctedProfileSource P c ω Ψ)))) y -
        mixedCoefficient (correctedProfileSource P c ω Ψ) * (if k = l then 0 else 1)) +
      errorCoefficient P c Ψ * (∂[l] (∂[k] correctionProfile)) y := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hq : ContDiffAt ℝ 2 (quadrantPotential (correctedProfileSource P c ω Ψ)) y :=
    hsrc.isHalfPlaneStream.contDiffOn.contDiffAt hH
  have hp : ContDiffAt ℝ 2 (fun x : ℝ^2 ↦
      mixedCoefficient (correctedProfileSource P c ω Ψ) * (x 0 * x 1)) y :=
    contDiffAt_const.mul (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).contDiffAt)
  have hκ : ContDiffAt ℝ 2 (fun x ↦ errorCoefficient P c Ψ * correctionProfile x) y :=
    contDiffAt_const.mul (contDiff_correctionProfile 2).contDiffAt
  rw [profileStreamError_eq, secondPartialDeriv_add l k (f := fun x ↦
    quadrantPotential (correctedProfileSource P c ω Ψ) x -
      mixedCoefficient (correctedProfileSource P c ω Ψ) * (x 0 * x 1)) (hq.sub hp) hκ,
    secondPartialDeriv_sub l k hq hp]
  simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_partialDeriv_mul_coord]

/-- **The error stream near the origin**: for an `X₁` corrected source with `‖Ω̃‖_{X₁} ≤ M`,
`0 ≤ c ≤ 1` and `|Ψ_xy(0)| ≤ B`, on `{x₁ > 0, |x| < 2}`
`|D²Ê| ≤ K (M + c) |x|²`, `|DÊ| ≤ K (M + c) |x|³` and `|Ê| ≤ K (M + c) |x|⁴`. -/
theorem exists_profileStreamError_bounds (B : ℝ) (hB : 0 ≤ B) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃c M : ℝ⦄ ⦃ω Ψ : ℝ^2 → ℝ⦄, 0 ≤ c → c ≤ 1 →
      IsSource (correctedProfileSource P c ω Ψ) M →
      |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ψ)) 0| ≤ B →
      ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 →
        ContDiffAt ℝ 2 (profileStreamError P c ω Ψ) y ∧
        (∀ k l : Fin 2, |(∂[l] (∂[k] (profileStreamError P c ω Ψ))) y| ≤
          K * (M + c) * ‖y‖ ^ 2) ∧
        (∀ k : Fin 2, |(∂[k] (profileStreamError P c ω Ψ)) y| ≤ K * (M + c) * ‖y‖ ^ 3) ∧
        |profileStreamError P c ω Ψ y| ≤ K * (M + c) * ‖y‖ ^ 4 := by
  obtain ⟨C₁, hC₁, hE⟩ := exists_hessian_expansion
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  obtain ⟨Cκ, hCκ, hκb⟩ := exists_correctionProfile_near_bounds
  obtain ⟨hκ0, hκ1⟩ := tendsto_correctionProfile_zero
  set A := 3 / 2 * |xDerivAtOrigin P.vorticity| + 3 / 4 * B with hA
  have hA0 : 0 ≤ A := by positivity
  set K₂ := C₁ + A * Cκ with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨8 * K₂, by positivity, fun c M ω Ψ hc0 hc1 hsrc hBs ↦ ?_⟩
  have hM := hsrc.nonneg
  set Ωc := correctedProfileSource P c ω Ψ
  set E := profileStreamError P c ω Ψ
  set m := mixedCoefficient Ωc
  set γ := errorCoefficient P c Ψ
  have hγ : |γ| ≤ A * c := abs_errorCoefficient_le hc0 hc1 hBs
  have hMc : 0 ≤ M + c := by linarith
  -- the second derivatives
  have hd2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] E)) y| ≤ K₂ * (M + c) * ‖y‖ ^ 2 := by
    intro y hy1 hy2 k l
    rw [partialDeriv_partialDeriv_profileStreamError hsrc hy1]
    have h1 := (hE hsrc).2 y hy1 k l
    have h2 := (hκb y hy2.le k l).1
    have h1' : |(∂[l] (∂[k] (quadrantPotential Ωc))) y - m * (if k = l then 0 else 1)| ≤
        C₁ * M * ‖y‖ ^ 2 := h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    calc _ ≤ |(∂[l] (∂[k] (quadrantPotential Ωc))) y - m * (if k = l then 0 else 1)| +
          |γ| * |(∂[l] (∂[k] correctionProfile)) y| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ C₁ * M * ‖y‖ ^ 2 + A * c * (Cκ * ‖y‖ ^ 2) :=
          add_le_add h1' (mul_le_mul hγ h2 (abs_nonneg _) (by positivity))
      _ ≤ K₂ * (M + c) * ‖y‖ ^ 2 := by
          have hy0 : 0 ≤ ‖y‖ ^ 2 := by positivity
          have e : K₂ * (M + c) * ‖y‖ ^ 2 = C₁ * M * ‖y‖ ^ 2 + A * c * (Cκ * ‖y‖ ^ 2) +
              (C₁ * c * ‖y‖ ^ 2 + A * Cκ * M * ‖y‖ ^ 2) := by rw [hK₂]; ring
          rw [e]
          have : 0 ≤ C₁ * c * ‖y‖ ^ 2 + A * Cκ * M * ‖y‖ ^ 2 := by positivity
          linarith
  have hreg : ∀ y : ℝ^2, 0 < y 1 → ContDiffAt ℝ 2 E y := fun y hy ↦
    contDiffAt_profileStreamError hsrc hy
  -- the limits at the origin
  have hsq : ∀ f : ℝ^2 → ℝ, ∀ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∀ x ∈ upperHalfPlane, |f x| ≤ C * ‖x‖ ^ n) → Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro f C n hn hf
    have hl : Tendsto (fun x : ℝ^2 ↦ C * ‖x‖ ^ n) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ^2 ↦ C * ‖x‖ ^ n) (𝓝 0) (𝓝 (C * ‖(0 : ℝ^2)‖ ^ n)) :=
        (continuous_const.mul (continuous_norm.pow n)).tendsto 0
      rw [norm_zero, zero_pow (by omega), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hf x hx) hl
  have hcoord : ∀ x : ℝ^2, ∀ j : Fin 2, |x j| ≤ ‖x‖ := fun x j ↦ by
    simpa using PiLp.norm_apply_le x j
  have hρ1 : ∀ x : ℝ^2, (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 := fun x ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hlimq : ∀ k : Fin 2, Tendsto (∂[k] (quadrantPotential Ωc)) (𝓝[upperHalfPlane] 0)
      (𝓝 0) := by
    intro k
    refine hsq _ (Cd * M) 1 le_rfl fun x hx ↦ ?_
    rw [pow_one]
    obtain ⟨-, h1, h0, -⟩ := hdec hsrc x hx
    have hp := hρ1 x
    fin_cases k
    · calc _ ≤ Cd * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h0
        _ ≤ Cd * M * x 1 * 1 :=
            mul_le_mul_of_nonneg_left hp (by have := le_of_lt (show 0 < x 1 from hx); positivity)
        _ ≤ Cd * M * ‖x‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcoord x 1)) (by positivity)
    · calc _ ≤ Cd * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h1
        _ ≤ Cd * M * |x 0| * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ Cd * M * ‖x‖ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (hcoord x 0) (by positivity)
  have hlim1 : ∀ k : Fin 2, Tendsto (∂[k] E) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro k
    have hc : Tendsto (fun x : ℝ^2 ↦ if k = 0 then x 1 else x 0) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
      hsq _ 1 1 le_rfl fun x _ ↦ by split_ifs <;> simpa using hcoord x _
    have h := ((hlimq k).sub (hc.const_mul m)).add ((hκ1 k).mono_left nhdsWithin_le_nhds
      |>.const_mul γ)
    simp only [mul_zero, sub_zero, add_zero] at h
    exact h.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      (partialDeriv_profileStreamError hsrc hx k).symm)
  have hlim0 : Tendsto E (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have h01 : ∀ x : ℝ^2, |x 0| * |x 1| ≤ ‖x‖ ^ 2 := fun x ↦ by
      rw [sq]; exact mul_le_mul (hcoord x 0) (hcoord x 1) (abs_nonneg _) (norm_nonneg _)
    have hq : Tendsto (quadrantPotential Ωc) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      refine hsq _ (Cd * M) 2 (by norm_num) fun x hx ↦ ?_
      obtain ⟨-, -, -, hv⟩ := hdec hsrc x hx
      have hx1 : 0 < x 1 := hx
      calc _ ≤ Cd * M * |x 0| * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := hv
        _ ≤ Cd * M * |x 0| * x 1 * 1 := mul_le_mul_of_nonneg_left (hρ1 x) (by positivity)
        _ = Cd * M * (|x 0| * |x 1|) := by rw [abs_of_pos hx1]; ring
        _ ≤ Cd * M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (h01 x) (by positivity)
    have hp : Tendsto (fun x : ℝ^2 ↦ x 0 * x 1) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
      hsq _ 1 2 (by norm_num) fun x _ ↦ by rw [abs_mul, one_mul]; exact h01 x
    have h := (hq.sub (hp.const_mul m)).add ((hκ0.mono_left nhdsWithin_le_nhds).const_mul γ)
    simp only [mul_zero, sub_zero, add_zero] at h
    rw [show E = profileStreamError P c ω Ψ from rfl, profileStreamError_eq]
    exact h
  -- integration from the origin
  have hd1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ k : Fin 2,
      |(∂[k] E) y| ≤ 2 * K₂ * (M + c) * ‖y‖ ^ 3 := by
    intro y hy1 hy2 k
    have h := abs_le_mul_pow_of_tendsto (g := ∂[k] E) (B := 2 * K₂ * (M + c)) (m := 2)
      (by positivity) (fun z hz1 hz2 ↦ ⟨((hreg z hz1).partialDeriv k (k := 1)
        (by norm_num)).differentiableAt (by norm_num), (norm_fderiv_le_abs_add_abs _ z).trans
        (by linarith [hd2 z hz1 hz2 k 0, hd2 z hz1 hz2 k 1])⟩) (hlim1 k) hy1 hy2
    exact h
  have hd0 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → |E y| ≤ 4 * K₂ * (M + c) * ‖y‖ ^ 4 := by
    intro y hy1 hy2
    have h := abs_le_mul_pow_of_tendsto (g := E) (B := 4 * K₂ * (M + c)) (m := 3)
      (by positivity) (fun z hz1 hz2 ↦ ⟨(hreg z hz1).differentiableAt (by norm_num),
        (norm_fderiv_le_abs_add_abs _ z).trans
        (by linarith [hd1 z hz1 hz2 0, hd1 z hz1 hz2 1])⟩) hlim0 hy1 hy2
    exact h
  intro y hy1 hy2
  have hp2 : 0 ≤ (M + c) * ‖y‖ ^ 2 := by positivity
  have hp3 : 0 ≤ (M + c) * ‖y‖ ^ 3 := by positivity
  have hp4 : 0 ≤ (M + c) * ‖y‖ ^ 4 := by positivity
  refine ⟨hreg y hy1, fun k l ↦ (hd2 y hy1 hy2 k l).trans (by nlinarith),
    fun k ↦ (hd1 y hy1 hy2 k).trans (by nlinarith), (hd0 y hy1 hy2).trans (by nlinarith)⟩

/-! ### The Hessian of the error stream -/

/-- The weight `ψ₁` is at least `|x|⁻²`. -/
private theorem rpow_neg_two_le_holderWeight_zero (y : ℝ^2) :
    ‖y‖ ^ (-2 : ℝ) ≤ holderWeight 0 y := by
  have e : holderWeight 0 y = ‖y‖ ^ (-2 : ℝ) + 1 / 2 * ‖y‖ ^ (-(1 / 2) : ℝ) +
      1 / 5 * ‖y‖ ^ (-(1 / 6) : ℝ) + 0 * ‖y‖ ^ (0 : ℝ) := by
    simp only [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
    norm_num
  rw [e]
  have := Real.rpow_nonneg (norm_nonneg y) (-(1 / 2) : ℝ)
  have := Real.rpow_nonneg (norm_nonneg y) (-(1 / 6) : ℝ)
  linarith

/-- The variation of `ψᵢ` at a close pair: `|ψᵢ(x) - ψᵢ(z)| ≤ 1440 |x|^{-7/2} |x - z|`. -/
private theorem abs_holderWeight_sub_le_of_close (i : Fin 3) {x z : ℝ^2} (hx : x ≠ 0)
    (hx1 : ‖x‖ ≤ 1) (hxz : ‖x - z‖ ≤ ‖x‖ / 2) :
    |holderWeight i x - holderWeight i z| ≤ 1440 * ‖x‖ ^ (-(7 / 2) : ℝ) * ‖x - z‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hseg : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ (holderWeight i) w ∧
      ‖fderiv ℝ (holderWeight i) w‖ ≤ 1440 * ‖x‖ ^ (-(7 / 2) : ℝ) := by
    intro w hw
    obtain ⟨hwl, hwu⟩ := IsNearBound.norm_bounds_of_mem_segment hxz hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hwl; linarith
    obtain ⟨hd, -, hD⟩ := holderWeight_near_bounds i hw0 (by linarith)
    have hwr : ‖w‖ ^ (-(7 / 2) : ℝ) ≤ 2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) := by
      calc ‖w‖ ^ (-(7 / 2) : ℝ) ≤ (‖x‖ / 2) ^ (-(7 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hwl (by norm_num)
        _ = 2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) := by
            rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              div_inv_eq_mul]
            ring
    have h27 : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 := by
      calc (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 2 ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 16 := by norm_num
    refine ⟨hd, hD.trans ?_⟩
    have hp : 0 ≤ ‖x‖ ^ (-(7 / 2) : ℝ) := by positivity
    calc 90 * ‖w‖ ^ (-(7 / 2) : ℝ) ≤ 90 * (2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ)) := by gcongr
      _ ≤ 90 * (16 * ‖x‖ ^ (-(7 / 2) : ℝ)) := by gcongr
      _ = 1440 * ‖x‖ ^ (-(7 / 2) : ℝ) := by ring
  have hmv := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hseg w hw).1) (fun w hw ↦ (hseg w hw).2) (left_mem_segment ℝ z x)
    (right_mem_segment ℝ z x)
  rwa [Real.norm_eq_abs] at hmv

/-- **The corrected Hessian has near bounds of order `3/2`** (Part I, Lemmas 6.11 and 6.12): for
the cutoff `χ₀ = radialCutoff 1` and an `X₁` source `Ω` with `‖Ω‖_{X₁} ≤ M`. -/
theorem exists_isNearBound_correctedHessian :
    ∃ K, 0 ≤ K ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ k l : Fin 2,
      IsNearBound (3 / 2) (K * M) (correctedHessian (radialCutoff 1) Ω k l) := by
  have hχ : ContDiff ℝ 1 (radialCutoff (1 : ℝ) : ℝ^2 → ℝ) :=
    SobolevSpace.Approximation.contDiff_radialCutoff 1 (k := 1)
  have h₁ : ∀ x : ℝ^2, ‖x‖ ≤ 1 → radialCutoff 1 x = 1 := fun x hx ↦
    SobolevSpace.Approximation.radialCutoff_eq_one one_pos hx
  have h₀ : ∀ x : ℝ^2, 2 ≤ ‖x‖ → radialCutoff 1 x = 0 := fun x hx ↦
    SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm one_pos (by linarith)
  obtain ⟨C₁₂, hC₁₂, h12⟩ := exists_abs_correctedHessian_sub_le hχ one_pos h₁ h₀
  obtain ⟨C₁₁, hC₁₁, hE⟩ := exists_hessian_expansion
  set K₀ := C₁₁ + 77 with hK₀
  set K := 2 * C₁₂ + 5760 * K₀ with hK
  refine ⟨K, by positivity, fun Ω M h k l ↦ ?_⟩
  have hM := h.nonneg
  set H := correctedHessian (radialCutoff 1) Ω k l with hH
  have hd := (abs_coefficients_le hM h.continuousOn h.odd
    ((weightedNorm_growWeight_le_sourceNorm Ω).trans h.norm_le)).2
  -- the size: `|H| ≤ K₀ M |y|²`, and `|H| ≤ K₀ M |y|^{5/2}` for `|y| ≤ 3/2`
  have hsize : ∀ y : ℝ^2, 0 < y 1 → |H y| ≤ K₀ * M * ‖y‖ ^ 2 := by
    intro y hy
    have h2 := (hE h).2 y hy k l
    have hχy : |radialCutoff (1 : ℝ) y| ≤ 1 := by
      rw [abs_of_nonneg (SobolevSpace.Approximation.radialCutoff_nonneg _ _)]
      exact SobolevSpace.Approximation.radialCutoff_le_one _ _
    have hq := abs_quarticHessian_le k l y
    simp only [hH, correctedHessian]
    calc _ ≤ |(∂[l] (∂[k] (quadrantPotential Ω))) y - mixedCoefficient Ω *
            (if k = l then 0 else 1)| + |radialCutoff 1 y * quarticCoefficient Ω *
              quarticHessian k l y| := abs_sub _ _
      _ ≤ C₁₁ * M * ‖y‖ ^ 2 + 1 * (77 * M) * ‖y‖ ^ 2 := by
          refine add_le_add (h2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
            (by positivity))) ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hχy hd (abs_nonneg _) zero_le_one) hq (abs_nonneg _)
            (by positivity)
      _ = K₀ * M * ‖y‖ ^ 2 := by rw [hK₀]; ring
  have hsize' : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 3 / 2 → |H y| ≤ K₀ * M * ‖y‖ ^ (5 / 2 : ℝ) := by
    intro y hy hy3
    rcases le_or_gt ‖y‖ 1 with hy1 | hy1
    · have h1 := (hE h).1 y hy hy1 k l
      simp only [hH, correctedHessian, h₁ y hy1, one_mul]
      calc _ = |(∂[l] (∂[k] (quadrantPotential Ω))) y - (mixedCoefficient Ω *
              (if k = l then 0 else 1) + quarticCoefficient Ω * quarticHessian k l y)| := by
            ring_nf
        _ ≤ C₁₁ * M * ‖y‖ ^ (5 / 2 : ℝ) := h1
        _ ≤ K₀ * M * ‖y‖ ^ (5 / 2 : ℝ) := by
            have : C₁₁ ≤ K₀ := by rw [hK₀]; linarith
            gcongr
    · refine (hsize y hy).trans ?_
      have : ‖y‖ ^ (2 : ℝ) ≤ ‖y‖ ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_num)
      have e : ‖y‖ ^ 2 = ‖y‖ ^ (2 : ℝ) := by norm_cast
      rw [e]; gcongr
  refine ⟨fun y _ hy1 hy3 ↦ ?_, fun x z hx0 hx1 hz0 hz1 hx2 hxz ↦ ?_⟩
  · rw [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num,
      show ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ 2 by norm_cast]
    refine (hsize y hy1).trans ?_
    have : K₀ ≤ K := by rw [hK]; nlinarith
    gcongr
  · have hr := IsNearBound.norm_pos_of_pos hx1
    have hx0' : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hr; exact lt_irrefl _ hr
    obtain ⟨hzl, hzu⟩ := IsNearBound.norm_bounds_of_close hxz
    set h_ := ‖x - z‖ with hh
    have hh0 : 0 ≤ h_ := norm_nonneg _
    have hW := rpow_neg_two_le_holderWeight_zero x
    have hWpos : 0 < holderWeight 0 x := lt_of_lt_of_le (by positivity) hW
    have hpair := (h12 h k l).2 x z hx1 hz1
    have hvar := abs_holderWeight_sub_le_of_close 0 hx0' hx2 hxz
    have hHz := hsize' z hz1 (by linarith)
    -- `ψ₁(x) (H x - H z) = (ψ₁ H)(x) - (ψ₁ H)(z) + H z (ψ₁(z) - ψ₁(x))`
    have hkey : holderWeight 0 x * |H x - H z| ≤ C₁₂ * M * h_ ^ (1 / 2 : ℝ) +
        K₀ * M * ‖z‖ ^ (5 / 2 : ℝ) * (1440 * ‖x‖ ^ (-(7 / 2) : ℝ) * h_) := by
      rw [← abs_of_pos hWpos, ← abs_mul]
      calc _ = |(holderWeight 0 x * H x - holderWeight 0 z * H z) +
              H z * (holderWeight 0 z - holderWeight 0 x)| := by ring_nf
        _ ≤ |holderWeight 0 x * H x - holderWeight 0 z * H z| +
              |H z| * |holderWeight 0 z - holderWeight 0 x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ _ := by
            rw [abs_sub_comm (holderWeight 0 z)]
            exact add_le_add hpair (mul_le_mul hHz hvar (abs_nonneg _) (by positivity))
    have hinv : (holderWeight 0 x)⁻¹ ≤ ‖x‖ ^ (2 : ℝ) := by
      have := inv_anti₀ (by positivity) hW
      rwa [← Real.rpow_neg hr.le, neg_neg] at this
    have hzx : ‖z‖ ^ (5 / 2 : ℝ) ≤ 4 * ‖x‖ ^ (5 / 2 : ℝ) := by
      calc ‖z‖ ^ (5 / 2 : ℝ) ≤ (3 / 2 * ‖x‖) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hzu (by norm_num)
        _ = (3 / 2 : ℝ) ^ (5 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) := Real.mul_rpow (by norm_num) hr.le
        _ ≤ 4 * ‖x‖ ^ (5 / 2 : ℝ) := by
            have : (3 / 2 : ℝ) ^ (5 / 2 : ℝ) ≤ 4 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (5 / 2 : ℝ) ≤ 3 by
                norm_num)).trans (by norm_num)
            gcongr
    have hp7 : 0 ≤ ‖x‖ ^ (-(7 / 2) : ℝ) := by positivity
    have hs0 : 0 ≤ h_ ^ (1 / 2 : ℝ) := by positivity
    have h1 : |H x - H z| ≤ (holderWeight 0 x)⁻¹ * (C₁₂ * M * h_ ^ (1 / 2 : ℝ) +
        K₀ * M * ‖z‖ ^ (5 / 2 : ℝ) * (1440 * ‖x‖ ^ (-(7 / 2) : ℝ) * h_)) := by
      rw [le_inv_mul_iff₀ hWpos]; exact hkey
    have h2 : |H x - H z| ≤ ‖x‖ ^ (2 : ℝ) * (C₁₂ * M * h_ ^ (1 / 2 : ℝ) +
        K₀ * M * (4 * ‖x‖ ^ (5 / 2 : ℝ)) * (1440 * ‖x‖ ^ (-(7 / 2) : ℝ) * h_)) := by
      refine h1.trans (mul_le_mul hinv ?_ (by positivity) (by positivity))
      gcongr
    have e : ‖x‖ ^ (2 : ℝ) * (C₁₂ * M * h_ ^ (1 / 2 : ℝ) +
        K₀ * M * (4 * ‖x‖ ^ (5 / 2 : ℝ)) * (1440 * ‖x‖ ^ (-(7 / 2) : ℝ) * h_)) =
        C₁₂ * M * ‖x‖ ^ (2 : ℝ) * h_ ^ (1 / 2 : ℝ) + 5760 * K₀ * M * ‖x‖ * h_ := by
      have : ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) = ‖x‖ := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]; norm_num
      calc _ = C₁₂ * M * ‖x‖ ^ (2 : ℝ) * h_ ^ (1 / 2 : ℝ) + 5760 * K₀ * M * h_ *
            (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ)) := by ring
        _ = _ := by rw [this]; ring
    have hx32 : ‖x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hx2 (by norm_num)
    have hxh : ‖x‖ * h_ ≤ ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) := by
      have hhx : h_ ≤ ‖x‖ := by linarith
      have eh : h_ = h_ ^ (1 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' hh0 (by norm_num)]; norm_num
      have ex : ‖x‖ ^ (3 / 2 : ℝ) = ‖x‖ * ‖x‖ ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]
      have : h_ ^ (1 / 2 : ℝ) ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hh0 hhx (by norm_num)
      calc ‖x‖ * h_ = ‖x‖ * h_ ^ (1 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← eh]
        _ ≤ ‖x‖ * h_ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by gcongr
        _ = ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) := by rw [ex]; ring
    rw [e] at h2
    have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
    calc |H x - H z| ≤ C₁₂ * M * ‖x‖ ^ (2 : ℝ) * h_ ^ (1 / 2 : ℝ) + 5760 * K₀ * M * ‖x‖ * h_ := h2
      _ ≤ C₁₂ * M * ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) +
          5760 * K₀ * M * (‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hxh (by positivity : (0 : ℝ) ≤ 5760 * K₀ * M)
          have h' : C₁₂ * M * ‖x‖ ^ (2 : ℝ) * h_ ^ (1 / 2 : ℝ) ≤
              C₁₂ * M * ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) := by gcongr
          linarith
      _ ≤ K * M * ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) := by
          have hp : 0 ≤ M * ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) := by positivity
          have e2 : K * M * ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) =
              (C₁₂ * M * ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ) +
                5760 * K₀ * M * (‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ))) +
              C₁₂ * (M * ‖x‖ ^ (3 / 2 : ℝ) * h_ ^ (1 / 2 : ℝ)) := by rw [hK]; ring
          rw [e2]
          have := mul_nonneg hC₁₂ hp
          linarith

/-! ### Point bounds of a given order -/

/-- **Point bounds of order `n`** at `y`: `f` is differentiable at `y` with `|f y| ≤ a |y|ⁿ` and
`‖Df(y)‖ ≤ a |y|^{n-1}` (`‖Df(y)‖ ≤ a` for `n = 0`). -/
structure HasOrderBounds (f : ℝ^2 → ℝ) (y : ℝ^2) (n : ℕ) (a : ℝ) : Prop where
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ a
  /-- The value and gradient bounds. -/
  bounds : PDE.HasPointBounds f y (a * ‖y‖ ^ n) (a * ‖y‖ ^ (n - 1))

namespace HasOrderBounds

variable {f g : ℝ^2 → ℝ} {y : ℝ^2} {n m : ℕ} {a b : ℝ}

/-- `ρⁿ ρ^{m-1} ≤ 2 ρ^{n+m-1}` for `0 ≤ ρ ≤ 2`. -/
private theorem pow_mul_pow_pred_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2) (n m : ℕ) :
    ρ ^ n * ρ ^ (m - 1) ≤ 2 * ρ ^ (n + m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have e : ρ ^ n = ρ * ρ ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [Nat.zero_sub, pow_zero, mul_one, Nat.add_zero, e]
      exact mul_le_mul_of_nonneg_right hρ (pow_nonneg hρ0 _)
  · rw [show n + m - 1 = n + (m - 1) by omega, pow_add]
    have := mul_nonneg (pow_nonneg hρ0 n) (pow_nonneg hρ0 (m - 1))
    linarith

/-- Point bounds with smaller value and gradient bounds. -/
theorem of_hasPointBounds {v d : ℝ} (h : PDE.HasPointBounds f y v d) (ha : 0 ≤ a)
    (hv : v ≤ a * ‖y‖ ^ n) (hd : d ≤ a * ‖y‖ ^ (n - 1)) : HasOrderBounds f y n a :=
  ⟨ha, h.mono hv hd⟩

/-- Monotonicity in the constant. -/
theorem mono (h : HasOrderBounds f y n a) (hab : a ≤ b) : HasOrderBounds f y n b :=
  ⟨h.nonneg.trans hab, h.bounds.mono (by gcongr) (by gcongr)⟩

/-- The bounds depend only on the germ at the point. -/
theorem congr (h : HasOrderBounds f y n a) (hfg : f =ᶠ[𝓝 y] g) : HasOrderBounds g y n a :=
  ⟨h.nonneg, h.bounds.congr hfg⟩

/-- Sums. -/
theorem add (hf : HasOrderBounds f y n a) (hg : HasOrderBounds g y n b) :
    HasOrderBounds (fun z ↦ f z + g z) y n (a + b) :=
  ⟨add_nonneg hf.nonneg hg.nonneg,
    (hf.bounds.add hg.bounds).mono (le_of_eq (by ring)) (le_of_eq (by ring))⟩

/-- Differences. -/
theorem sub (hf : HasOrderBounds f y n a) (hg : HasOrderBounds g y n b) :
    HasOrderBounds (fun z ↦ f z - g z) y n (a + b) :=
  ⟨add_nonneg hf.nonneg hg.nonneg,
    (hf.bounds.sub hg.bounds).mono (le_of_eq (by ring)) (le_of_eq (by ring))⟩

/-- Negation. -/
theorem neg (hf : HasOrderBounds f y n a) : HasOrderBounds (fun z ↦ -f z) y n a :=
  ⟨hf.nonneg, hf.bounds.neg⟩

/-- Scalar multiples. -/
theorem const_mul (hf : HasOrderBounds f y n a) (r : ℝ) :
    HasOrderBounds (fun z ↦ r * f z) y n (|r| * a) :=
  ⟨mul_nonneg (abs_nonneg r) hf.nonneg,
    (hf.bounds.const_mul r).mono (le_of_eq (by ring)) (le_of_eq (by ring))⟩

/-- **Products**, for `|y| ≤ 2`: the orders add. -/
theorem mul (hf : HasOrderBounds f y n a) (hg : HasOrderBounds g y m b) (hy : ‖y‖ ≤ 2) :
    HasOrderBounds (fun z ↦ f z * g z) y (n + m) (4 * (a * b)) := by
  have hab : 0 ≤ a * b := mul_nonneg hf.nonneg hg.nonneg
  refine ⟨by positivity, (hf.bounds.mul hg.bounds).mono ?_ ?_⟩
  · have : 0 ≤ a * b * ‖y‖ ^ (n + m) := by positivity
    calc a * ‖y‖ ^ n * (b * ‖y‖ ^ m) = a * b * ‖y‖ ^ (n + m) := by rw [pow_add]; ring
      _ ≤ 4 * (a * b) * ‖y‖ ^ (n + m) := by linarith
  · have h1 := pow_mul_pow_pred_le (norm_nonneg y) hy n m
    have h2 := pow_mul_pow_pred_le (norm_nonneg y) hy m n
    rw [add_comm m n] at h2
    calc a * ‖y‖ ^ n * (b * ‖y‖ ^ (m - 1)) + b * ‖y‖ ^ m * (a * ‖y‖ ^ (n - 1)) =
          a * b * (‖y‖ ^ n * ‖y‖ ^ (m - 1)) + a * b * (‖y‖ ^ m * ‖y‖ ^ (n - 1)) := by ring
      _ ≤ a * b * (2 * ‖y‖ ^ (n + m - 1)) + a * b * (2 * ‖y‖ ^ (n + m - 1)) := by gcongr
      _ = 4 * (a * b) * ‖y‖ ^ (n + m - 1) := by ring

/-- Lowering the order by `m`, for `|y| ≤ 2`. -/
theorem lower (h : HasOrderBounds f y (n + m) a) (hy : ‖y‖ ≤ 2) :
    HasOrderBounds f y n (2 ^ m * a) := by
  have ha := h.nonneg
  have hρ := norm_nonneg y
  have hm : ‖y‖ ^ m ≤ 2 ^ m := pow_le_pow_left₀ hρ hy m
  refine ⟨by positivity, h.bounds.mono ?_ ?_⟩
  · rw [pow_add]
    calc a * (‖y‖ ^ n * ‖y‖ ^ m) = a * ‖y‖ ^ n * ‖y‖ ^ m := by ring
      _ ≤ a * ‖y‖ ^ n * 2 ^ m := by gcongr
      _ = 2 ^ m * a * ‖y‖ ^ n := by ring
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_add, Nat.zero_sub, pow_zero, mul_one]
      have : ‖y‖ ^ (m - 1) ≤ 2 ^ m := (pow_le_pow_left₀ hρ hy _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1))
      calc a * ‖y‖ ^ (m - 1) ≤ a * 2 ^ m := by gcongr
        _ = 2 ^ m * a := by ring
    · rw [show n + m - 1 = n - 1 + m by omega, pow_add]
      calc a * (‖y‖ ^ (n - 1) * ‖y‖ ^ m) = a * ‖y‖ ^ (n - 1) * ‖y‖ ^ m := by ring
        _ ≤ a * ‖y‖ ^ (n - 1) * 2 ^ m := by gcongr
        _ = 2 ^ m * a * ‖y‖ ^ (n - 1) := by ring

/-- The partial derivatives of sums. -/
theorem partialDeriv_add {k : Fin 2} (hf : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z)
    (hg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z) (h₁ : HasOrderBounds (∂[k] f) y n a)
    (h₂ : HasOrderBounds (∂[k] g) y n b) :
    HasOrderBounds (∂[k] fun z ↦ f z + g z) y n (a + b) :=
  (h₁.add h₂).congr ((hf.and hg).mono fun _ hz ↦ (PDE.partialDeriv_add hz.1 hz.2).symm)

/-- **The partial derivatives of products** by the Leibniz rule, for `|y| ≤ 2`. -/
theorem partialDeriv_mul {k : Fin 2} {n₁ n₂ n₃ n₄ : ℕ} {a₁ a₂ a₃ a₄ : ℝ}
    (hf : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) (hg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z)
    (h₁ : HasOrderBounds (∂[k] f) y n₁ a₁) (h₂ : HasOrderBounds g y n₂ a₂)
    (h₃ : HasOrderBounds f y n₃ a₃) (h₄ : HasOrderBounds (∂[k] g) y n₄ a₄)
    (hn : n₃ + n₄ = n₁ + n₂) (hy : ‖y‖ ≤ 2) :
    HasOrderBounds (∂[k] fun z ↦ f z * g z) y (n₁ + n₂) (4 * (a₁ * a₂) + 4 * (a₃ * a₄)) := by
  have h34 := h₃.mul h₄ hy
  rw [hn] at h34
  exact ((h₁.mul h₂ hy).add h34).congr ((hf.and hg).mono fun _ hz ↦
    (PDE.partialDeriv_mul hz.1 hz.2).symm)

/-- The partial derivatives of scalar multiples. -/
theorem partialDeriv_const_mul {k : Fin 2} (h : HasOrderBounds (∂[k] f) y n a) (r : ℝ) :
    HasOrderBounds (∂[k] fun z ↦ r * f z) y n (|r| * a) := by
  rw [PDE.partialDeriv_const_mul_fun]; exact h.const_mul r

end HasOrderBounds

/-- **Near bounds from point bounds of order `n`**, `1 ≤ n ≤ 3`: the order is `n - 1/2`. -/
theorem IsNearBound.of_hasOrderBounds {f : ℝ^2 → ℝ} {n : ℕ} {A : ℝ} (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (hA : 0 ≤ A)
    (h : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 → HasOrderBounds f x n A) :
    IsNearBound ((n : ℝ) - 1 / 2) (4 * A) f := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  have h' := IsNearBound.of_fderiv (p := (n : ℝ) - 1 / 2) hA
    (fun x hx0 hx1 hx3 ↦ (h x hx0 hx1 hx3).bounds.differentiableAt)
    (fun x hx0 hx1 hx3 ↦ by
      rw [show (n : ℝ) - 1 / 2 + 1 / 2 = (n : ℝ) by ring, Real.rpow_natCast]
      exact (h x hx0 hx1 hx3).bounds.abs_le)
    (fun x hx0 hx1 hx3 ↦ by
      rw [show (n : ℝ) - 1 / 2 - 1 / 2 = ((n - 1 : ℕ) : ℝ) by rw [hn1]; ring, Real.rpow_natCast]
      exact (h x hx0 hx1 hx3).bounds.norm_fderiv_le)
  refine h'.mono (mul_le_mul_of_nonneg_right ?_ hA)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3' : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have e : |(n : ℝ) - 1 / 2 - 1 / 2| ≤ 2 := by
    rw [_root_.abs_le]; constructor <;> linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) e).trans (by norm_num)

/-- **Near bounds of order `-1/2` from point bounds of order `0`**. -/
theorem IsNearBound.of_hasOrderBounds_zero {f : ℝ^2 → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 → HasOrderBounds f x 0 A) :
    IsNearBound (-(1 / 2)) (3 * A) f := by
  have h' := IsNearBound.of_fderiv (p := -(1 / 2)) (A := 3 / 2 * A) (by positivity)
    (fun x hx0 hx1 hx3 ↦ (h x hx0 hx1 hx3).bounds.differentiableAt)
    (fun x hx0 hx1 hx3 ↦ by
      have hb := (h x hx0 hx1 hx3).bounds.abs_le
      rw [pow_zero, mul_one] at hb
      rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]
      linarith)
    (fun x hx0 hx1 hx3 ↦ by
      have hb := (h x hx0 hx1 hx3).bounds.norm_fderiv_le
      rw [Nat.zero_sub, pow_zero, mul_one] at hb
      have hr := IsNearBound.norm_pos_of_pos hx1
      rw [show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
      have h1 : 1 ≤ 3 / 2 * ‖x‖⁻¹ := by
        rw [show (3 / 2 : ℝ) * ‖x‖⁻¹ = 3 / 2 / ‖x‖ by ring, le_div_iff₀ hr]; linarith
      calc ‖fderiv ℝ f x‖ ≤ A * 1 := by rw [mul_one]; exact hb
        _ ≤ A * (3 / 2 * ‖x‖⁻¹) := by gcongr
        _ = 3 / 2 * A * ‖x‖⁻¹ := by ring)
  rw [show |(-(1 / 2 : ℝ)) - 1 / 2| = 1 by norm_num, Real.rpow_one] at h'
  convert h' using 1; ring

/-- Products with a factor of order `-1/2` keep the order. -/
theorem IsNearBound.mul_bounded {p A B : ℝ} {f g : ℝ^2 → ℝ} (hf : IsNearBound p A f)
    (hg : IsNearBound (-(1 / 2)) B g) : IsNearBound p (2 * A * B) fun x ↦ f x * g x := by
  have h := hf.mul hg le_rfl
  rw [show p + -(1 / 2) + 1 / 2 = p by ring, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    Real.rpow_zero] at h
  convert h using 1; ring

/-- The coordinates have point bounds of order `1`. -/
theorem hasOrderBounds_coord (j : Fin 2) (y : ℝ^2) :
    HasOrderBounds (fun z : ℝ^2 ↦ z j) y 1 1 := by
  refine ⟨zero_le_one, ⟨(EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiableAt, ?_, ?_⟩⟩
  · rw [one_mul, pow_one]; simpa using PiLp.norm_apply_le y j
  · rw [Nat.sub_self, pow_zero, mul_one]
    refine (norm_fderiv_le_abs_add_abs _ y).trans ?_
    rw [partialDeriv_coord, partialDeriv_coord]
    fin_cases j <;> simp

/-- The quartic Hessian has point bounds of order `2`. -/
theorem hasOrderBounds_quarticHessian (k l : Fin 2) {y : ℝ^2} (hy : ‖y‖ ≤ 2) :
    HasOrderBounds (quarticHessian k l) y 2 4 := by
  have h01 := (hasOrderBounds_coord 0 y).mul (hasOrderBounds_coord 1 y) hy
  have hsq := (((hasOrderBounds_coord 0 y).mul (hasOrderBounds_coord 0 y) hy).sub
    ((hasOrderBounds_coord 1 y).mul (hasOrderBounds_coord 1 y) hy)).const_mul (1 / 2)
  fin_cases k <;> fin_cases l
  · exact (h01.mono (by norm_num)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [quarticHessian])
  · exact (hsq.mono (by norm_num)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [quarticHessian]; ring)
  · exact (hsq.mono (by norm_num)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [quarticHessian]; ring)
  · exact (h01.neg.mono (by norm_num)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [quarticHessian])

/-- The cutoff `χ₀ = radialCutoff 1` has point bounds of order `0`. -/
theorem exists_hasOrderBounds_radialCutoff :
    ∃ C, ∀ y : ℝ^2, HasOrderBounds (radialCutoff (1 : ℝ)) y 0 C := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 0
  obtain ⟨C₁, hC₁, h₁⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 1
  have hχ : ContDiff ℝ 1 (radialCutoff (1 : ℝ) : ℝ^2 → ℝ) :=
    SobolevSpace.Approximation.contDiff_radialCutoff 1 (k := 1)
  refine ⟨1 + C₀ + C₁, fun y ↦ ⟨by positivity, ⟨(hχ.differentiable (by norm_num)) y, ?_, ?_⟩⟩⟩
  · rw [pow_zero, mul_one, abs_of_nonneg (SobolevSpace.Approximation.radialCutoff_nonneg _ _)]
    have := SobolevSpace.Approximation.radialCutoff_le_one (1 : ℝ) y
    linarith
  · rw [Nat.zero_sub, pow_zero, mul_one]
    refine (norm_fderiv_le_abs_add_abs _ y).trans ?_
    have e0 := h₀ 1 one_pos y
    have e1 := h₁ 1 one_pos y
    rw [inv_one, mul_one] at e0 e1
    linarith

/-- The second derivatives of the correction profile have point bounds of order `2` on `B(0, 2)`. -/
theorem exists_hasOrderBounds_correctionProfile : ∃ C, ∀ y : ℝ^2, ‖y‖ ≤ 2 → ∀ k l : Fin 2,
    HasOrderBounds (∂[l] (∂[k] correctionProfile)) y 2 C := by
  obtain ⟨C, hC, h⟩ := exists_correctionProfile_near_bounds
  have hκ : ContDiff ℝ 4 correctionProfile := by exact_mod_cast contDiff_correctionProfile 4
  refine ⟨C, fun y hy k l ↦ ⟨hC, ⟨?_, (h y hy k l).1, ?_⟩⟩⟩
  · exact (((hκ.partialDeriv k (k := 3) (by norm_num)).partialDeriv l (k := 2)
      (by norm_num)).differentiable (by norm_num)) y
  · rw [show 2 - 1 = 1 from rfl, pow_one]; exact (h y hy k l).2

/-- **The Hessian of the error stream has near bounds of order `3/2`**, with the constant
`K (M + c)`. The gradient of the velocity difference of the profiles contains this Hessian, and
it is the only factor there that is not differentiable with bounds. Proof: on `{x₁ > 0}`,
`D²Ê = H + d_q χ₀ D²G + γ D²κ` with the corrected Hessian `H` of Lemma 6.12; `H` has near bounds
by `exists_isNearBound_correctedHessian`, the other two terms have point bounds of order `2`,
and `|d_q| ≤ 77 M`, `|γ| ≲ c`. -/
theorem exists_isNearBound_hessian_profileStreamError (B : ℝ) (hB : 0 ≤ B) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃c M : ℝ⦄ ⦃ω Ψ : ℝ^2 → ℝ⦄, 0 ≤ c → c ≤ 1 →
      IsSource (correctedProfileSource P c ω Ψ) M →
      |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ψ)) 0| ≤ B → ∀ k l : Fin 2,
        IsNearBound (3 / 2) (K * (M + c)) (∂[l] (∂[k] (profileStreamError P c ω Ψ))) := by
  obtain ⟨KH, hKH, hH⟩ := exists_isNearBound_correctedHessian
  obtain ⟨Cχ, hχ⟩ := exists_hasOrderBounds_radialCutoff
  obtain ⟨Cκ, hκ⟩ := exists_hasOrderBounds_correctionProfile
  have hCχ : 0 ≤ Cχ := (hχ 0).nonneg
  have hCκ : 0 ≤ Cκ := (hκ 0 (by simp) 0 0).nonneg
  set A := 3 / 2 * |xDerivAtOrigin P.vorticity| + 3 / 4 * B with hA
  have hA0 : 0 ≤ A := by positivity
  -- the cut-off quartic Hessian `χ₀ D²G` has point bounds of order `2`, so near bounds of `3/2`
  have hq : ∀ k l : Fin 2, IsNearBound (3 / 2) (4 * (4 * (Cχ * 4)))
      (fun x ↦ radialCutoff 1 x * quarticHessian k l x) := by
    intro k l
    have h := IsNearBound.of_hasOrderBounds (n := 0 + 2) (by norm_num) (by norm_num)
      (by positivity) fun x _ _ hx3 ↦
        (hχ x).mul (hasOrderBounds_quarticHessian k l (by linarith)) (by linarith)
    rwa [show (((0 + 2 : ℕ)) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h
  -- the second derivatives of the correction profile `κ` have point bounds of order `2`
  have hk : ∀ k l : Fin 2, IsNearBound (3 / 2) (4 * Cκ) (∂[l] (∂[k] correctionProfile)) := by
    intro k l
    have h := IsNearBound.of_hasOrderBounds (n := 2) (by norm_num) (by norm_num) hCκ
      fun x _ _ hx3 ↦ hκ x (by linarith) k l
    rwa [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h
  set K := KH + 77 * (64 * Cχ) + A * (4 * Cκ) with hK
  refine ⟨K, by positivity, fun c M ω Ψ hc0 hc1 hsrc hBs k l ↦ ?_⟩
  have hM := hsrc.nonneg
  set Ωc := correctedProfileSource P c ω Ψ
  -- the coefficients: `|d_q| ≤ 77 M` (Lemma 6.11) and `|γ| ≤ A c`
  have hd := (abs_coefficients_le hM hsrc.continuousOn hsrc.odd
    ((weightedNorm_growWeight_le_sourceNorm Ωc).trans hsrc.norm_le)).2
  have hγ : |errorCoefficient P c Ψ| ≤ A * c := abs_errorCoefficient_le hc0 hc1 hBs
  -- the sum `H + d_q χ₀ D²G + γ D²κ`, which is `D²Ê` on the open upper half-plane
  have hsum := ((hH hsrc k l).add ((hq k l).const_mul (quarticCoefficient Ωc))).add
    ((hk k l).const_mul (errorCoefficient P c Ψ))
  refine (hsum.mono ?_).congr_near fun x _ hx1 _ ↦ ?_
  · have hq0 : 0 ≤ 4 * (4 * (Cχ * 4)) := by positivity
    have e1 : |quarticCoefficient Ωc| * (4 * (4 * (Cχ * 4))) ≤ 77 * M * (4 * (4 * (Cχ * 4))) :=
      mul_le_mul_of_nonneg_right hd hq0
    have e2 : |errorCoefficient P c Ψ| * (4 * Cκ) ≤ A * c * (4 * Cκ) :=
      mul_le_mul_of_nonneg_right hγ (by positivity)
    have e3 : 0 ≤ KH * c + 77 * (64 * Cχ) * c + A * (4 * Cκ) * M := by positivity
    have e : K * (M + c) = KH * M + 77 * M * (4 * (4 * (Cχ * 4))) + A * c * (4 * Cκ) +
        (KH * c + 77 * (64 * Cχ) * c + A * (4 * Cκ) * M) := by rw [hK]; ring
    rw [e]; linarith
  · rw [partialDeriv_partialDeriv_profileStreamError hsrc hx1]
    simp only [correctedHessian]
    ring

end Euler.BoundaryBlowup
