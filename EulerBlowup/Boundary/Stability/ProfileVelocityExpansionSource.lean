/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileVelocityExpansionFactors
public import PDE.FDeriv.Laplacian.Regularity

/-!
# The corrected source of the truncated profile (Part I, Section 6.4.5)

## Motivation

The main part of the 3D velocity of the truncated profile is the planar velocity of a source
`Ω(ω̄₀)`. Is the difference of this source and the profile vorticity `ω̄` small in the norm
`X₁`, so that the velocity estimates of Part I, Lemmas 6.11 and 6.12 apply to it? It is not in
`X₁`; which correction makes it so? (step 4 of the Euler outline, the comparison of Part I,
Section 6.4.5; question `bb-euler`)

## The idea

The main source `Ω = Ω(ω̄₀)` of the 3D stream of the truncated profile (Part I (6.40)) differs from
the profile vorticity `ω̄` by `ω̄₀ (r^{3/2} - 1) - Z + (ω̄₀ - ω̄)`; the first term has the quadratic
part `-(3/2) C_l x₁ ω̄₀ ≈ -(3/2) C_l ω̄_x(0) x₀x₁` at the origin, so `Ω - ω̄` is not an `X₁` source.
With `a = (3/2) C_l ω̄_x(0)` and the profile `κ` of Proposition 6.9 (`-Δκ = x₀x₁` on the unit
disc), the corrected source

`Ω̃ = Ω - ω̄ + a (-Δκ)` (`correctedProfileSource`)

is an `X₁` source with `‖Ω̃‖_{X₁} ≲ C_l (1 + 2ν) + ν^{-1/4}`
(`exists_isSource_correctedProfileSource`): on the closed half-plane `Ω̃ = B' - Z - (ω̄ - ω̄₀)` with
`B' = ω̄₀ (r^{3/2} - 1) + a (-Δκ)` (`geometricProfileSource`), where near the origin
`B' = ω̄₀ h₂ - (3/2) C_l x₁ (ω̄₀ - a₁ x₀)`,
`h₂ = r^{3/2} - 1 + (3/2) C_l x₁ = (√r - 1)² (√r + 1/2)`, is `O(C_l x₀ |x|²)`, and away from it
`B'` is a product of `r^{3/2} - 1 = O(C_l ν)` with the decaying profile.

## Main results

* `exists_isSource_correctedProfileSource`: there are `ν₀ > 0` and `C` such that for `ν ≥ 2`
  and a rescaled stream `Ψ` of the even extension of the truncated vorticity at the scale `c`
  with `c (2ν + 2) < ν₀`, the corrected source is continuous and odd on the closed upper
  half-plane with `‖Ω̃‖_{X₁} ≤ C (c (2ν + 2) + ν^{-1/4})` (all profiles with `P.Spec`, all
  truncation cutoffs).
* `correctedProfileSource`, `profileSourceCorrection`, `geometricProfileSource` (definitions):
  `Ω̃`, the coefficient `a` and the geometric part `B'`.
* `exists_sourceNorm_geometricProfileSource_le`: `‖B'‖_{X₁} ≤ K c (2ν + 2)` for `ν ≥ 2` and
  `c (2ν + 2) ≤ 1/8`, from `exists_isNearBound_geometricProfileSource` (near the origin, order
  `5/2` with constant `K c`) and `exists_isComponentBounded_geometricProfileSource_far` (away
  from it); `geometricProfileSource_axis`: `B'` vanishes on the vertical axis (the same scope).
* `exists_truncatedProfile_near_bounds`: `|ω̄₀| ≤ C x₀`, `|∂₁ω̄₀| ≤ C x₀`,
  `|∂₀ω̄₀ - ω̄_x(0)| ≤ C |x|` and `|ω̄₀ - ω̄_x(0) x₀| ≤ C x₀ |x|` for `|x| < 2` and `ν ≥ 2` (the
  same scope).
* `hasPointBounds_radius_mul_integratingFactor_sub_one`, `hasPointBounds_geometricFactor`: the
  point bounds of `r^{3/2} - 1` and of `h₂` for `|c x₁| ≤ 1/4`.
* `sourceNorm_le_of_isComponentBounded`: a bound in the first component norm gives the bound
  of `‖·‖_{X₁}`.

## Relations

The main source `mainSource` of Part I (6.40) is defined in `Velocity/MainTerms.lean`. The
tail `ω̄ - ω̄₀` is bounded by
`exists_sourceNorm_vorticity_sub_truncatedProfile_le` (`ProfileBounds.lean`). The near bounds
and the passage to `X₁` are `IsNearBound` and `IsNearBound.isComponentBounded`
(`NearBounds.lean`); the integration lemmas and the bounds of the correction profile are in
`ProfileVelocityExpansionFactors.lean`.

`ProfileVelocityExpansionStream.lean` and `ProfileVelocityExpansionHessian.lean` use the
definitions for the error stream. `exists_isProfileVelocityExpansion`
(`ProfileVelocityExpansion.lean`) uses `exists_isSource_correctedProfileSource` at every
comparison time.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants `ν₀`, `C` and `K` are not
computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40), (6.42), Proposition 6.9,
  Section 6.4.5.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_sub)

open PDE (partialDeriv_coord)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow PDE.Common
open PDE (laplacian)
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

set_option linter.missingDocs true

/-- The coefficient `a = (3/2) C_l ω̄_x(0)` of the correction of the profile source. -/
def profileSourceCorrection (P : FrozenProfile) (c : ℝ) : ℝ :=
  3 / 2 * c * xDerivAtOrigin P.vorticity

/-- **The corrected profile source** `Ω̃ = Ω(ω) - ω̄ + a (-Δκ)` for the main source `Ω` of a
rescaled stream `Ψ` of `ω` at the scale `c`. -/
def correctedProfileSource (P : FrozenProfile) (c : ℝ) (ω Ψ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  mainSource c ω Ψ x - P.vorticity x +
    profileSourceCorrection P c * -laplacian correctionProfile x

/-- The geometric part `B' = ω̄₀ (r^{3/2} - 1) + a (-Δκ)` of the corrected profile source. -/
def geometricProfileSource (P : FrozenProfile) (χ : ℝ → ℝ) (ν c : ℝ) (x : ℝ^2) : ℝ :=
  (truncatedProfile P χ ν).1 x * (radius c x * integratingFactor c x - 1) +
    profileSourceCorrection P c * -laplacian correctionProfile x

/-- **The `X₁` norm from the bound of `X₁`**: the norm `‖f‖_{X₁}` of the main sources has the
same three seminorms as `IsComponentBounded ν 0`. -/
theorem sourceNorm_le_of_isComponentBounded {ν K : ℝ} {f : ℝ^2 → ℝ}
    (h : IsComponentBounded ν 0 f K) : sourceNorm f ≤ ENNReal.ofReal K := by
  have hK := h.nonneg
  refine sourceNorm_le_ofReal (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx z hz ↦ ?_)
  · simpa [componentDecayWeight] using h.decay x hx
  · simpa [componentGrowWeight] using h.grow x hx
  · by_cases hxz : x = z
    · subst hxz; simp [hK]
    · exact h.holder x hx z hz hxz

/-! ### The one-variable factors -/

section Factors

variable {c : ℝ}

/-- `(r^{3/2})' = -(3/2) c √r` for `r = 1 - c t > 0`. -/
private theorem hasDerivAt_radius_mul_sqrt {t : ℝ} (ht : 0 < 1 - c * t) :
    HasDerivAt (fun s ↦ (1 - c * s) * Real.sqrt (1 - c * s) - 1)
      (-(3 / 2) * c * Real.sqrt (1 - c * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
  have h2 := h1.sqrt ht.ne'
  have hq : 0 < Real.sqrt (1 - c * t) := Real.sqrt_pos.2 ht
  have hq2 : Real.sqrt (1 - c * t) ^ 2 = 1 - c * t := Real.sq_sqrt ht.le
  convert (h1.mul h2).sub_const 1 using 1
  field_simp
  rw [hq2]
  ring

/-- The bounds of `√r` for `|c t| ≤ 1/4`: `1/2 ≤ √r ≤ 2` and `|√r - 1| ≤ |c t|`. -/
private theorem sqrt_bounds {t : ℝ} (ht : |c * t| ≤ 1 / 4) :
    0 < 1 - c * t ∧ 1 / 2 ≤ Real.sqrt (1 - c * t) ∧ Real.sqrt (1 - c * t) ≤ 2 ∧
      |Real.sqrt (1 - c * t) - 1| ≤ |c * t| := by
  have h := abs_le.1 ht
  have hr : 0 < 1 - c * t := by linarith
  have hq0 := Real.sqrt_nonneg (1 - c * t)
  have hq2 : Real.sqrt (1 - c * t) ^ 2 = 1 - c * t := Real.sq_sqrt hr.le
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) hr.le]; linarith
  · rw [Real.sqrt_le_left (by norm_num)]; linarith
  · have hq1 : 1 / 2 ≤ Real.sqrt (1 - c * t) := by
      rw [Real.le_sqrt (by norm_num) hr.le]; linarith
    have e : (Real.sqrt (1 - c * t) - 1) * (Real.sqrt (1 - c * t) + 1) = -(c * t) := by
      nlinarith
    have : |Real.sqrt (1 - c * t) - 1| * (Real.sqrt (1 - c * t) + 1) = |c * t| := by
      rw [← abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt (1 - c * t) + 1), ← abs_mul, e,
        abs_neg]
    nlinarith [abs_nonneg (Real.sqrt (1 - c * t) - 1)]

/-- The factor `r^{3/2} - 1` as a function of `x₁`. -/
private theorem radius_mul_integratingFactor_eq (c : ℝ) :
    (fun y : ℝ^2 ↦ radius c y * integratingFactor c y - 1) =
      fun y : ℝ^2 ↦ (fun s ↦ (1 - c * s) * Real.sqrt (1 - c * s) - 1) (y 1) := rfl

/-- **Point bounds of `r^{3/2} - 1`** for `0 ≤ c`, `|c x₁| ≤ 1/4`: `(4 |c x₁|, 3 c)`. -/
theorem hasPointBounds_radius_mul_integratingFactor_sub_one (hc : 0 ≤ c) {x : ℝ^2}
    (hx : |c * x 1| ≤ 1 / 4) :
    PDE.HasPointBounds (fun y : ℝ^2 ↦ radius c y * integratingFactor c y - 1) x
      (4 * |c * x 1|) (3 * c) := by
  obtain ⟨hr, hq1, hq2, hq⟩ := sqrt_bounds hx
  rw [radius_mul_integratingFactor_eq]
  refine PDE.HasPointBounds.comp_coord_one (hasDerivAt_radius_mul_sqrt hr) ?_ ?_
  · set q := Real.sqrt (1 - c * x 1)
    have hqq : q ^ 2 = 1 - c * x 1 := Real.sq_sqrt hr.le
    have e : (1 - c * x 1) * q - 1 = (q - 1) * (q ^ 2 + q + 1) := by rw [← hqq]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < q ^ 2 + q + 1)]
    have : q ^ 2 + q + 1 ≤ 4 := by
      have := abs_le.1 hq
      have h2 := abs_le.1 hx
      nlinarith
    nlinarith [abs_nonneg (q - 1)]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc]
    norm_num
    nlinarith

/-- **Point bounds of `h₂ = r^{3/2} - 1 + (3/2) c x₁`** for `0 ≤ c`, `|c x₁| ≤ 1/4`:
`(3 (c x₁)², (3/2) c |c x₁|)`, from `h₂ = (√r - 1)² (√r + 1/2)` and `h₂' = (3/2) c (1 - √r)`. -/
theorem hasPointBounds_geometricFactor (hc : 0 ≤ c) {x : ℝ^2} (hx : |c * x 1| ≤ 1 / 4) :
    PDE.HasPointBounds (fun y : ℝ^2 ↦ radius c y * integratingFactor c y - 1 + 3 / 2 * c * y 1) x
      (3 * (c * x 1) ^ 2) (3 / 2 * c * |c * x 1|) := by
  obtain ⟨hr, hq1, hq2, hq⟩ := sqrt_bounds hx
  have hd : HasDerivAt (fun s ↦ (1 - c * s) * Real.sqrt (1 - c * s) - 1 + 3 / 2 * c * s)
      (3 / 2 * c * (1 - Real.sqrt (1 - c * x 1))) (x 1) := by
    have h := (hasDerivAt_radius_mul_sqrt hr).add ((hasDerivAt_id (x 1)).const_mul (3 / 2 * c))
    convert h using 1
    · funext s; simp only [Pi.add_apply, id]
    · ring
  refine PDE.HasPointBounds.comp_coord_one
    (F := fun s ↦ (1 - c * s) * Real.sqrt (1 - c * s) - 1 + 3 / 2 * c * s) hd ?_ ?_
  · set q := Real.sqrt (1 - c * x 1)
    have hqq : q ^ 2 = 1 - c * x 1 := Real.sq_sqrt hr.le
    have e : (1 - c * x 1) * q - 1 + 3 / 2 * c * x 1 = (q - 1) ^ 2 * (q + 1 / 2) := by
      have : c * x 1 = 1 - q ^ 2 := by linarith
      linear_combination (3 / 2 - q) * this
    simp only
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by linarith : 0 < q + 1 / 2)]
    have hsq : (q - 1) ^ 2 ≤ (c * x 1) ^ 2 := by
      rw [← sq_abs (q - 1), ← sq_abs (c * x 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    nlinarith [sq_nonneg (c * x 1)]
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg hc,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hq (by positivity)

end Factors

/-! ### The truncated vorticity near the origin -/

section Vorticity

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The truncated vorticity near the origin**: for `ν ≥ 2` and `x₀ ≥ 0`, `x₁ > 0`, `|x| < 2`,
`|ω̄₀| ≤ C x₀`, `|∂₁ω̄₀| ≤ C x₀`, `|∂₀ω̄₀ - ω̄_x(0)| ≤ C |x|`, `|ω̄₀ - ω̄_x(0) x₀| ≤ C x₀ |x|`, and
the point bounds `(C, C)` of `ω̄₀` and of its partial derivatives. -/
theorem exists_truncatedProfile_near_bounds (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ ν, 2 ≤ ν → ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ < 2 →
      PDE.HasPointBounds (truncatedProfile P χ ν).1 y C C ∧
      (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (truncatedProfile P χ ν).1) y C C) ∧
      |(truncatedProfile P χ ν).1 y| ≤ C * y 0 ∧
      |(∂[1] (truncatedProfile P χ ν).1) y| ≤ C * y 0 ∧
      |(∂[0] (truncatedProfile P χ ν).1) y - xDerivAtOrigin P.vorticity| ≤ C * ‖y‖ ∧
      |(truncatedProfile P χ ν).1 y - xDerivAtOrigin P.vorticity * y 0| ≤
        2 * C * (y 0 * ‖y‖) := by
  obtain ⟨C₀, hC₀, hpb⟩ := exists_hasPointBounds_truncatedProfile hP hχ
  set C := 2 * C₀ with hC
  refine ⟨C, by positivity, fun ν hν y hy0 hy1 hy2 ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  set ω₀ := (truncatedProfile P χ ν).1 with hω₀
  set a₁ := xDerivAtOrigin P.vorticity
  have hpow : ∀ z : ℝ^2, ∀ e : ℝ, e ≤ 0 → (1 + ‖z‖) ^ e ≤ 1 := fun z e he ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) he
  -- uniform point bounds on the open upper half-plane
  have hb0 : ∀ z ∈ upperHalfPlane, PDE.HasPointBounds ω₀ z C C := fun z hz ↦
    (hpb ν (by linarith) z hz).1.mono (by nlinarith [hpow z (-(1 / 3)) (by norm_num)])
      (by nlinarith [hpow z (-(4 / 3)) (by norm_num)])
  have hbi : ∀ z ∈ upperHalfPlane, ∀ i : Fin 2, PDE.HasPointBounds (∂[i] ω₀) z C C :=
    fun z hz i ↦ ((hpb ν (by linarith) z hz).2.1 i).mono
      (by nlinarith [hpow z (-(4 / 3)) (by norm_num)])
      (by nlinarith [hpow z (-(7 / 3)) (by norm_num)])
  have hd2 : ∀ z ∈ upperHalfPlane, ∀ i : Fin 2, ‖fderiv ℝ (∂[i] ω₀) z‖ ≤ C := fun z hz i ↦
    (hbi z hz i).norm_fderiv_le
  -- the foot of `y`
  have hfoot := foot_apply y
  set z := y - y 0 • EuclideanSpace.single 0 (1 : ℝ) with hzdef
  have hz1 : 0 < z 1 := by rw [hfoot.2.1]; exact hy1
  obtain ⟨hax0, hax1, -, -, -⟩ := truncatedProfile_axis (χ := χ) hP hχ hν0 hfoot.1 hz1
  -- segment points
  have hseg : ∀ w : ℝ^2, 0 ≤ w 0 → w 0 ≤ y 0 → w 1 = y 1 → w ∈ upperHalfPlane ∧ ‖w‖ ≤ ‖y‖ :=
    fun w hw0 hwy hw1 ↦ ⟨show 0 < w 1 by rw [hw1]; exact hy1,
      norm_le_of_foot_segment hw0 hwy hw1⟩
  have hC2 : 0 ≤ C := by positivity
  -- `|∂₀ω₀ - a₁| ≤ C |x|` from the limit at the origin
  have hlim : Tendsto (fun w ↦ (∂[0] ω₀) w - a₁) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have h := tendsto_partialDeriv_congr_ball hν0 (fun x hx ↦
      truncatedProfile_fst_eq hχ hν0 (mem_ball_zero_iff.1 hx.2).le) 0
      hP.tendsto_xDeriv_vorticity
    have h2 := h.sub_const a₁
    rw [sub_self] at h2
    exact h2
  have hstar : ∀ w : ℝ^2, 0 < w 1 → ‖w‖ < 2 → |(∂[0] ω₀) w - a₁| ≤ C * ‖w‖ := by
    intro w hw1 hw2
    have h := abs_le_mul_pow_of_tendsto (m := 0) hC2 (fun v hv1 hv2 ↦ ⟨
      (hbi v hv1 0).differentiableAt.sub_const a₁, by
        rw [fderiv_sub_const, pow_zero, mul_one]; exact hd2 v hv1 0⟩) hlim hw1 hw2
    rwa [zero_add, pow_one] at h
  refine ⟨hb0 y hy1, hbi y hy1, ?_, ?_, hstar y hy1 hy2, ?_⟩
  · have h := abs_le_mul_of_axis_near (g := ω₀) (B := C) hy0 (fun w hw0 hwy hw1 ↦
      ⟨(hb0 w (hseg w hw0 hwy hw1).1).differentiableAt,
        (hb0 w (hseg w hw0 hwy hw1).1).norm_fderiv_le⟩) hax0
    exact h
  · have h := abs_le_mul_of_axis_near (g := ∂[1] ω₀) (B := C) hy0 (fun w hw0 hwy hw1 ↦
      ⟨(hbi w (hseg w hw0 hwy hw1).1 1).differentiableAt,
        hd2 w (hseg w hw0 hwy hw1).1 1⟩) hax1
    exact h
  · -- `ω₀ - a₁ x₀` vanishes on the axis, with gradient `(∂₀ω₀ - a₁, ∂₁ω₀)`
    have hdiff0 : ∀ w : ℝ^2, DifferentiableAt ℝ (fun v : ℝ^2 ↦ a₁ * v 0) w := fun w ↦
      (differentiableAt_const a₁).mul
        (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
    have h := abs_le_mul_of_axis_near (g := fun v ↦ ω₀ v - a₁ * v 0) (B := 2 * C * ‖y‖) hy0
      (fun w hw0 hwy hw1 ↦ ?_) (by
        change ω₀ z - a₁ * z 0 = 0
        rw [show ω₀ z = 0 from hax0, hfoot.1]; ring)
    · calc _ ≤ 2 * C * ‖y‖ * y 0 := h
        _ = 2 * C * (y 0 * ‖y‖) := by ring
    · obtain ⟨hwH, hwn⟩ := hseg w hw0 hwy hw1
      have hdw := (hb0 w hwH).differentiableAt
      refine ⟨hdw.sub (hdiff0 w), (norm_fderiv_le_abs_add_abs _ w).trans ?_⟩
      rw [partialDeriv_sub hdw (hdiff0 w), partialDeriv_sub hdw (hdiff0 w)]
      simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_coord, ite_true, Fin.isValue,
        ite_false, mul_one, mul_zero, sub_zero, one_ne_zero]
      have e1 := hstar w hwH (by linarith)
      have e2 := abs_le_mul_of_axis_near (g := ∂[1] ω₀) (B := C) hw0 (fun v hv0 hvw hv1 ↦
        ⟨(hbi v (show 0 < v 1 by rw [hv1, hw1]; exact hy1) 1).differentiableAt,
          hd2 v (show 0 < v 1 by rw [hv1, hw1]; exact hy1) 1⟩)
        (truncatedProfile_axis (χ := χ) hP hχ hν0 (foot_apply w).1
          (by rw [(foot_apply w).2.1, hw1]; exact hy1)).2.1
      have hw0y : w 0 ≤ ‖y‖ := by
        have := PiLp.norm_apply_le y 0
        rw [Real.norm_eq_abs, abs_of_nonneg hy0] at this; linarith
      nlinarith

end Vorticity

/-! ### The geometric part of the corrected source -/

section Geometric

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- `|c y₁| ≤ c |y|`. -/
private theorem abs_mul_coord_one_le {c : ℝ} (hc : 0 ≤ c) (y : ℝ^2) : |c * y 1| ≤ c * ‖y‖ := by
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le y 1) hc

/-- Point bounds of `-Δκ`: `(C, C)` everywhere, and `0` near the points beyond `|x| = 2`. -/
private theorem exists_hasPointBounds_neg_laplacian_correctionProfile : ∃ C, 0 ≤ C ∧
    ∀ x : ℝ^2, PDE.HasPointBounds (fun y ↦ -laplacian correctionProfile y) x C C := by
  obtain ⟨C, hC, hb⟩ := exists_bound_laplacian_correctionProfile
  have hL : ContDiff ℝ 1 (laplacian correctionProfile) :=
    ContDiff.coordinate_laplacian (contDiff_correctionProfile 3) (by norm_num)
  refine ⟨C, hC, fun x ↦ ?_⟩
  have h : PDE.HasPointBounds (laplacian correctionProfile) x C C :=
    ⟨(hL.differentiable (by norm_num)) x, (hb x).1, (hb x).2⟩
  exact h.neg

/-- **The geometric part near the origin**: for `ν ≥ 2` and `0 ≤ c ≤ 1/8`, `B'` has near bounds of
order `5/2` with constant `K c`: on the unit disc `B' = ω̄₀ h₂ - (3/2) c x₁ (ω̄₀ - a₁ x₀)`. -/
theorem exists_isNearBound_geometricProfileSource (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν c : ℝ, 2 ≤ ν → 0 ≤ c → c ≤ 1 / 8 →
      IsNearBound (5 / 2) (K * c) (geometricProfileSource P χ ν c) := by
  obtain ⟨C, hC, hnb⟩ := exists_truncatedProfile_near_bounds hP hχ
  obtain ⟨Cκ, hCκ, hκ⟩ := exists_hasPointBounds_neg_laplacian_correctionProfile
  set a₁ := xDerivAtOrigin P.vorticity with ha₁
  set K' := 20 * C + 2 * |a₁| * Cκ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨2 ^ |(5 / 2 : ℝ) - 1 / 2| * K', by positivity, fun ν c hν hc0 hc8 ↦ ?_⟩
  have hpt : ∀ y : ℝ^2, 0 ≤ y 0 → 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      PDE.HasPointBounds (geometricProfileSource P χ ν c) y (K' * c * ‖y‖ ^ (3 : ℝ))
        (K' * c * ‖y‖ ^ (2 : ℝ)) := by
    intro y hy0 hy1 hy3
    have hr := IsNearBound.norm_pos_of_pos hy1
    have hcy : |c * y 1| ≤ 1 / 4 := (abs_mul_coord_one_le hc0 y).trans
      ((mul_le_mul hc8 hy3 (norm_nonneg _) (by norm_num)).trans (by norm_num))
    have hy0r : y 0 ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 0; rwa [Real.norm_eq_abs, abs_of_nonneg hy0] at this
    have hy1r : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    have hc1 : c ≤ 1 := by linarith
    have hcyr : |c * y 1| ≤ c * ‖y‖ := abs_mul_coord_one_le hc0 y
    obtain ⟨hω, hωi, hω0, -, -, hω3⟩ := hnb ν hν y hy0 hy1 (by linarith)
    have e3 : ‖y‖ ^ (3 : ℝ) = ‖y‖ ^ 3 := by norm_cast
    have e2 : ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ 2 := by norm_cast
    rw [e3, e2]
    have hρ0 := norm_nonneg y
    have hcc : c ^ 2 ≤ c := pow_le_of_le_one hc0 hc1 (by norm_num)
    have hCc : C * c ^ 2 ≤ C * c := mul_le_mul_of_nonneg_left hcc hC
    rcases lt_or_ge ‖y‖ 1 with hy | hy
    · -- the unit disc
      set G : ℝ^2 → ℝ := fun z ↦ (truncatedProfile P χ ν).1 z *
          (radius c z * integratingFactor c z - 1 + 3 / 2 * c * z 1) -
        3 / 2 * c * (z 1 * ((truncatedProfile P χ ν).1 z - a₁ * z 0)) with hG
      have hev : G =ᶠ[𝓝 y] geometricProfileSource P χ ν c := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
        rw [hG, geometricProfileSource, neg_laplacian_correctionProfile (mem_ball_zero_iff.1 hz),
          profileSourceCorrection]
        ring
      refine PDE.HasPointBounds.congr ?_ hev
      have hω' : PDE.HasPointBounds (truncatedProfile P χ ν).1 y (C * ‖y‖) C :=
        ⟨hω.differentiableAt, hω0.trans (mul_le_mul_of_nonneg_left hy0r hC),
          hω.norm_fderiv_le⟩
      have hsq : (c * y 1) ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcyr 2
      have hh := (hasPointBounds_geometricFactor hc0 hcy).mono
        (v' := 3 * (c ^ 2 * ‖y‖ ^ 2)) (d' := 2 * (c ^ 2 * ‖y‖)) (by linarith) (by
          have : 3 / 2 * c * |c * y 1| ≤ 3 / 2 * c * (c * ‖y‖) :=
            mul_le_mul_of_nonneg_left hcyr (by positivity)
          linarith [mul_nonneg (sq_nonneg c) hρ0])
      have hq : PDE.HasPointBounds (fun z ↦ (truncatedProfile P χ ν).1 z - a₁ * z 0) y
          (2 * C * ‖y‖ ^ 2) (2 * C * ‖y‖) := by
        have hd0 : DifferentiableAt ℝ (fun z : ℝ^2 ↦ a₁ * z 0) y :=
          (differentiableAt_const a₁).mul
            (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
        have hy0ρ : y 0 * ‖y‖ ≤ ‖y‖ ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hy0r hρ0
        refine ⟨hω.differentiableAt.sub hd0, hω3.trans ?_, ?_⟩
        · exact mul_le_mul_of_nonneg_left hy0ρ (by positivity)
        obtain ⟨-, -, -, h1, h2, -⟩ := hnb ν hν y hy0 hy1 (by linarith)
        refine (norm_fderiv_le_abs_add_abs _ y).trans ?_
        rw [partialDeriv_sub hω.differentiableAt hd0, partialDeriv_sub hω.differentiableAt hd0]
        simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_coord, ite_true, Fin.isValue,
          ite_false, mul_one, mul_zero, sub_zero, one_ne_zero]
        have := mul_le_mul_of_nonneg_left hy0r hC
        linarith
      have h1 := hω'.mul hh
      have h2 := ((hasPointBounds_coord 1 y).mono (v' := ‖y‖) hy1r le_rfl).mul hq
      have h3 := h1.sub (h2.const_mul (3 / 2 * c))
      have hca : |3 / 2 * c| = 3 / 2 * c := abs_of_nonneg (by positivity)
      refine h3.mono ?_ ?_
      · rw [hca]
        have e : C * ‖y‖ * (3 * (c ^ 2 * ‖y‖ ^ 2)) + 3 / 2 * c * (‖y‖ * (2 * C * ‖y‖ ^ 2)) =
            (3 * (C * c ^ 2) + 3 * (C * c)) * ‖y‖ ^ 3 := by ring
        rw [e]
        have hk : 3 * (C * c ^ 2) + 3 * (C * c) ≤ K' * c := by
          have : 6 * (C * c) ≤ K' * c := by
            rw [hK']; linarith [mul_nonneg (mul_nonneg (abs_nonneg a₁) hCκ) hc0,
              mul_nonneg hC hc0]
          linarith
        exact mul_le_mul_of_nonneg_right hk (by positivity)
      · rw [hca]
        have e : C * ‖y‖ * (2 * (c ^ 2 * ‖y‖)) + 3 * (c ^ 2 * ‖y‖ ^ 2) * C +
            3 / 2 * c * (‖y‖ * (2 * C * ‖y‖) + 2 * C * ‖y‖ ^ 2 * 1) =
            (5 * (C * c ^ 2) + 6 * (C * c)) * ‖y‖ ^ 2 := by ring
        rw [e]
        have hk : 5 * (C * c ^ 2) + 6 * (C * c) ≤ K' * c := by
          have : 11 * (C * c) ≤ K' * c := by
            rw [hK']; linarith [mul_nonneg (mul_nonneg (abs_nonneg a₁) hCκ) hc0,
              mul_nonneg hC hc0]
          linarith
        exact mul_le_mul_of_nonneg_right hk (by positivity)
    · -- the annulus `1 ≤ |y| ≤ 3/2`
      have hh := hasPointBounds_radius_mul_integratingFactor_sub_one hc0 hcy
      have h1 := hω.mul hh
      have h2 := (hκ y).const_mul (profileSourceCorrection P c)
      have h3 := h1.add h2
      have ha : |profileSourceCorrection P c| * Cκ ≤ 2 * (|a₁| * Cκ) * c := by
        rw [profileSourceCorrection, abs_mul, abs_mul, abs_of_nonneg (by positivity :
          (0 : ℝ) ≤ 3 / 2), abs_of_nonneg hc0]
        linarith [mul_nonneg (mul_nonneg (abs_nonneg a₁) hCκ) hc0]
      have hy2 : 1 ≤ ‖y‖ ^ 2 := one_le_pow₀ hy
      have hy3' : 1 ≤ ‖y‖ ^ 3 := one_le_pow₀ hy
      have hcy' : |c * y 1| ≤ 3 / 2 * c := hcyr.trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy3 hc0)
      have hKc : (9 * C + 2 * (|a₁| * Cκ)) * c ≤ K' * c :=
        mul_le_mul_of_nonneg_right (by rw [hK']; linarith) hc0
      have hCc0 := mul_nonneg hC hc0
      have h4 : C * (4 * |c * y 1|) ≤ C * (4 * (3 / 2 * c)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      refine h3.mono ?_ ?_
      · calc C * (4 * |c * y 1|) + |profileSourceCorrection P c| * Cκ
            ≤ (9 * C + 2 * (|a₁| * Cκ)) * c := by linarith
          _ ≤ K' * c := hKc
          _ ≤ K' * c * ‖y‖ ^ 3 := le_mul_of_one_le_right (by positivity) hy3'
      · calc C * (3 * c) + 4 * |c * y 1| * C + |profileSourceCorrection P c| * Cκ
            ≤ (9 * C + 2 * (|a₁| * Cκ)) * c := by linarith
          _ ≤ K' * c := hKc
          _ ≤ K' * c * ‖y‖ ^ 2 := le_mul_of_one_le_right (by positivity) hy2
  have h := IsNearBound.of_fderiv (p := 5 / 2) (A := K' * c) (f := geometricProfileSource P χ ν c)
    (by positivity) (fun y hy0 hy1 hy3 ↦ (hpt y hy0 hy1 hy3).differentiableAt)
    (fun y hy0 hy1 hy3 ↦ by
      have := (hpt y hy0 hy1 hy3).abs_le; norm_num at this ⊢; exact this)
    (fun y hy0 hy1 hy3 ↦ by
      have := (hpt y hy0 hy1 hy3).norm_fderiv_le; norm_num at this ⊢; exact this)
  rwa [← mul_assoc] at h

/-- **The geometric part away from the origin**: for `ν ≥ 2`, `0 ≤ c` and `c (2ν + 2) ≤ 1/4`,
`(1 - ζ) B'` is `K c (2ν + 2)`-bounded in `X₁`: `B'` is the product of `r^{3/2} - 1 = O(c (2ν + 2))`
with the truncated vorticity, which decays like `⟨x⟩^{-1/3}` and vanishes beyond `2ν` and on the
axis, plus `a (-Δκ)`, supported in `|x| ≤ 2` and odd. -/
theorem exists_isComponentBounded_geometricProfileSource_far (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν c : ℝ, 2 ≤ ν → 0 ≤ c → c * (2 * ν + 2) ≤ 1 / 4 →
      IsComponentBounded 2 0 (fun y ↦ (1 - radialCutoff (1 / 2) y) *
        geometricProfileSource P χ ν c y) (K * (c * (2 * ν + 2))) := by
  obtain ⟨B, hB, hη, hη0⟩ := exists_hasPointBounds_one_sub_radialCutoff
  obtain ⟨G, hG, hpb⟩ := exists_hasPointBounds_truncatedProfile hP hχ
  obtain ⟨Cκ, hCκ, hκ⟩ := exists_hasPointBounds_neg_laplacian_correctionProfile
  set a₁ := xDerivAtOrigin P.vorticity with ha₁
  set K₀ := (48 + 576 * holderGapBound 0) * (8 * (2 + B)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by have := holderGapBound_nonneg 0; positivity
  refine ⟨K₀ * (4 * G + 27 * Cκ * (2 * |a₁|)), by positivity, fun ν c hν hc0 hcν ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have he : envelopeExponent 0 = 1 / 7 := rfl
  have hv1 : ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
      PDE.HasPointBounds (fun y ↦ radius c y * integratingFactor c y - 1) x
        (4 * c * (2 * ν + 2) * (1 + ‖x‖) ^ (0 : ℝ))
        (4 * c * (2 * ν + 2) * (1 + ‖x‖) ^ ((0 : ℝ) - 1)) := by
    intro x hx hxR
    have hx1 : |c * x 1| ≤ 1 / 4 :=
      (abs_mul_coord_one_le hc0 x).trans ((mul_le_mul_of_nonneg_left hxR hc0).trans (by linarith))
    refine (hasPointBounds_radius_mul_integratingFactor_sub_one hc0 hx1).mono ?_ ?_
    · rw [Real.rpow_zero, mul_one]
      have := abs_mul_coord_one_le hc0 x
      nlinarith
    · have hpos : 0 < 1 + ‖x‖ := by positivity
      rw [show (0 : ℝ) - 1 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
        le_div_iff₀ hpos]
      nlinarith
  have hg2 : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds (fun y ↦ -laplacian correctionProfile y) x
      (27 * Cκ * (1 + ‖x‖) ^ (-2 : ℝ)) (27 * Cκ * (1 + ‖x‖) ^ ((-2 : ℝ) - 1)) := by
    intro x hx
    have hpos : 0 < 1 + ‖x‖ := by positivity
    by_cases hx2 : ‖x‖ ≤ 2
    · have h3 : (1 + ‖x‖) ^ (-(2 : ℝ)) ≥ 1 / 9 := by
        rw [Real.rpow_neg hpos.le, ge_iff_le, le_inv_comm₀ (by norm_num) (by positivity)]
        calc (1 + ‖x‖) ^ (2 : ℝ) ≤ 3 ^ (2 : ℝ) := Real.rpow_le_rpow hpos.le (by linarith)
              (by norm_num)
          _ = (1 / 9)⁻¹ := by norm_num
      have h4 : (1 + ‖x‖) ^ ((-2 : ℝ) - 1) ≥ 1 / 27 := by
        rw [show (-2 : ℝ) - 1 = -3 by norm_num, Real.rpow_neg hpos.le, ge_iff_le,
          le_inv_comm₀ (by norm_num) (by positivity)]
        calc (1 + ‖x‖) ^ (3 : ℝ) ≤ 3 ^ (3 : ℝ) := Real.rpow_le_rpow hpos.le (by linarith)
              (by norm_num)
          _ = (1 / 27)⁻¹ := by norm_num
      refine (hκ x).mono ?_ ?_
      · have := mul_le_mul_of_nonneg_left (ge_iff_le.1 h3) (by positivity : (0 : ℝ) ≤ 27 * Cκ)
        calc Cκ ≤ 27 * Cκ * (1 / 9) := by linarith
          _ ≤ _ := this
      · have := mul_le_mul_of_nonneg_left (ge_iff_le.1 h4) (by positivity : (0 : ℝ) ≤ 27 * Cκ)
        calc Cκ = 27 * Cκ * (1 / 27) := by ring
          _ ≤ _ := this
    · have hz : (fun y ↦ -laplacian correctionProfile y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (laplacian_correctionProfile_eventuallyEq_zero (by linarith)).mono fun y hy ↦ by
          simp [hy]
      exact (PDE.HasPointBounds.of_eventuallyEq_zero hz).mono (by positivity) (by positivity)
  -- the term `(1 - ζ) ((r^{3/2} - 1) ω̄₀)`
  have h1 := isComponentBounded_far_smoothTerm (ν := 2) le_rfl 0 hB hη hη0
    (v := fun y ↦ radius c y * integratingFactor c y - 1) (g := (truncatedProfile P χ ν).1)
    (V₀ := 4 * c * (2 * ν + 2)) (G := G) (p := 0) (a := -(1 / 3)) (R := 2 * ν)
    (by positivity) hG le_rfl (by norm_num) (by rw [he]; norm_num)
    hv1 (fun x hx ↦ by
      have h := (hpb ν (by linarith) x hx).1
      rwa [show -(1 / 3 : ℝ) - 1 = -(4 / 3) by norm_num])
    (fun x hx ↦ (truncatedProfile_derivatives_eq_zero (P := P) hχ hν0 x hx).1)
    (fun x hx _ _ _ ↦ Or.inr (truncatedProfile_axis (χ := χ) hP hχ hν0 (by simp)
      (by simpa using hx.2)).1)
  -- the term `(1 - ζ) (a (-Δκ))`
  have h2 := isComponentBounded_far_smoothTerm (ν := 2) le_rfl 0 hB hη hη0
    (v := fun _ ↦ profileSourceCorrection P c) (g := fun y ↦ -laplacian correctionProfile y)
    (V₀ := |profileSourceCorrection P c|) (G := 27 * Cκ) (p := 0) (a := -2) (R := 2)
    (abs_nonneg _) (by positivity) le_rfl (by norm_num) (by rw [he]; norm_num)
    (fun x _ _ ↦ (PDE.HasPointBounds.const _).mono (by simp) (by positivity))
    hg2 (fun x hx ↦ (laplacian_correctionProfile_eventuallyEq_zero hx).mono
      fun y hy ↦ by simp [hy])
    (fun x hx _ _ _ ↦ Or.inr (by
      have hR := laplacian_correctionProfile_coordinateReflection (EuclideanSpace.single 1 (x 1))
      rw [coordinateReflection_zero_eq_self (by simp)] at hR
      simp only [neg_eq_zero]; linarith))
  -- the sum
  have hsum := h1.add h2
  refine (hsum.congr fun y _ ↦ ?_).mono ?_
  · simp only [geometricProfileSource]; ring
  · have ha : |profileSourceCorrection P c| ≤ 2 * |a₁| * (c * (2 * ν + 2)) := by
      rw [profileSourceCorrection, abs_mul, abs_mul, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 3 / 2), abs_of_nonneg hc0]
      have : c ≤ c * (2 * ν + 2) := le_mul_of_one_le_right hc0 (by linarith)
      nlinarith [abs_nonneg a₁]
    have hK1 : K₀ * (4 * c * (2 * ν + 2) * G) = K₀ * (4 * G) * (c * (2 * ν + 2)) := by ring
    have hK2 : K₀ * (|profileSourceCorrection P c| * (27 * Cκ)) ≤
        K₀ * (27 * Cκ * (2 * |a₁|)) * (c * (2 * ν + 2)) := by
      have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ K₀ * (27 * Cκ))
      nlinarith
    calc (48 + 576 * holderGapBound 0) * (8 * (2 + B) * (4 * c * (2 * ν + 2)) * G) +
          (48 + 576 * holderGapBound 0) * (8 * (2 + B) * |profileSourceCorrection P c| *
            (27 * Cκ))
        = K₀ * (4 * c * (2 * ν + 2) * G) + K₀ * (|profileSourceCorrection P c| * (27 * Cκ)) :=
          by rw [hK₀]; ring
      _ ≤ _ := by rw [hK1]; nlinarith

/-- `B'` vanishes on the vertical axis: `ω̄₀` and `Δκ` are odd. -/
theorem geometricProfileSource_axis (hP : P.Spec) (hχ : IsTruncationCutoff χ) {ν c : ℝ}
    (hν : 0 < ν) {x : ℝ^2} (hx0 : x 0 = 0) (hx1 : 0 < x 1) :
    geometricProfileSource P χ ν c x = 0 := by
  have h1 := (truncatedProfile_axis (χ := χ) hP hχ hν hx0 hx1).1
  have hR := laplacian_correctionProfile_coordinateReflection x
  rw [coordinateReflection_zero_eq_self hx0] at hR
  have h2 : laplacian correctionProfile x = 0 := by linarith
  simp only [geometricProfileSource, h1, h2, zero_mul, neg_zero, mul_zero, add_zero]

/-- **The `X₁` norm of the geometric part**: for `ν ≥ 2`, `0 ≤ c`, `c (2ν + 2) ≤ 1/8`,
`‖B'‖_{X₁} ≤ K c (2ν + 2)`, from the near bounds (`ζ B'`) and the far criterion (`(1 - ζ) B'`). -/
theorem exists_sourceNorm_geometricProfileSource_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν c : ℝ, 2 ≤ ν → 0 ≤ c → c * (2 * ν + 2) ≤ 1 / 8 →
      sourceNorm (geometricProfileSource P χ ν c) ≤ ENNReal.ofReal (K * (c * (2 * ν + 2))) := by
  obtain ⟨Kn, hKn, hn⟩ := exists_isNearBound_geometricProfileSource hP hχ
  obtain ⟨Cζ, hζ⟩ := exists_isNearBound_radialCutoff
  obtain ⟨Kf, hKf, hf⟩ := exists_isComponentBounded_geometricProfileSource_far hP hχ
  have hCζ := hζ.nonneg
  set Kζ := (12 + 7000 * holderGapBound 0) * ((1 + 2 ^ ((5 / 2 : ℝ) + 1 / 2)) * Cζ * Kn)
    with hKζ
  have hKζ0 : 0 ≤ Kζ := by have := holderGapBound_nonneg 0; positivity
  refine ⟨Kζ + Kf, by positivity, fun ν c hν hc0 hcν ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hc8 : c ≤ 1 / 8 := by nlinarith
  have hm := hζ.mul (hn ν c hν hc0 hc8) (by norm_num)
  have hm' : IsNearBound (5 / 2) ((1 + 2 ^ ((5 / 2 : ℝ) + 1 / 2)) * Cζ * (Kn * c))
      (fun x ↦ radialCutoff (1 / 2) x * geometricProfileSource P χ ν c x) := by
    convert hm using 1; norm_num
  have hN := hm'.isComponentBounded (fun x hx ↦ by
      rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num)
        (by linarith), zero_mul])
    (fun x hx0 hx1 ↦ by rw [geometricProfileSource_axis hP hχ hν0 hx0 hx1, mul_zero])
    (ν := 2) le_rfl 0
  have hF := hf ν c hν hc0 (by linarith)
  have hsum := hN.add hF
  have hB := (hsum.congr (g := geometricProfileSource P χ ν c) fun x _ ↦ by ring).mono
      (L := (Kζ + Kf) * (c * (2 * ν + 2))) (by
    have hcc : c ≤ c * (2 * ν + 2) := le_mul_of_one_le_right hc0 (by linarith)
    have e : (12 + 7000 * holderGapBound 0) * ((1 + 2 ^ ((5 / 2 : ℝ) + 1 / 2)) * Cζ * (Kn * c))
        = Kζ * c := by rw [hKζ]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hcc hKζ0
    linarith)
  exact sourceNorm_le_of_isComponentBounded hB

end Geometric

/-! ### The corrected source -/

section Source

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The corrected profile source is an `X₁` source** (Part I, Section 6.4.5): there are
`ν₀ > 0` and `C` such that for `ν ≥ 2`, a rescaled stream `Ψ` of the even extension `ω̄₀'` of the
truncated vorticity at the scale `c` with support size `2ν` and `c (2ν + 2) < ν₀`, the source
`Ω̃ = Ω(ω̄₀') - ω̄ + a (-Δκ)` is continuous and odd on the closed upper half-plane with
`‖Ω̃‖_{X₁} ≤ C (c (2ν + 2) + ν^{-1/4})`. -/
theorem exists_isSource_correctedProfileSource (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ ν₀ C, 0 < ν₀ ∧ 0 ≤ C ∧ ∀ ⦃ν c : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, 2 ≤ ν →
      IsSupportedRescaledStream c (2 * ν)
        (PDE.Analysis.evenReflection (truncatedProfile P χ ν).1) Ψ →
      c * (2 * ν + 2) < ν₀ →
      IsSource (correctedProfileSource P c
          (PDE.Analysis.evenReflection (truncatedProfile P χ ν).1) Ψ)
        (C * (c * (2 * ν + 2) + ν ^ (-(1 / 4) : ℝ))) := by
  obtain ⟨νZ, CZ, hνZ, -, hCZ, hZ⟩ := exists_correctedSource_bounds
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨CT, hCT, hT⟩ := exists_sourceNorm_vorticity_sub_truncatedProfile_le hP hχ
  obtain ⟨KB, hKB, hB⟩ := exists_sourceNorm_geometricProfileSource_le hP hχ
  refine ⟨min νZ (1 / 1024), KB + 2 * CZ * MP + CT, lt_min hνZ (by norm_num), by positivity,
    fun ν c Ψ hν hS hcν ↦ ?_⟩
  have hc := hS.scale_pos
  have hν0 : 0 < ν := by linarith
  have hcν1 : c * (2 * ν + 2) < νZ := hcν.trans_le (min_le_left _ _)
  have hcν2 : c * (2 * ν + 2) < 1 / 1024 := hcν.trans_le (min_le_right _ _)
  set ω' := PDE.Analysis.evenReflection (truncatedProfile P χ ν).1 with hω'
  have he : ∀ y : ℝ^2, 0 ≤ y 1 → ω' y = (truncatedProfile P χ ν).1 y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  -- the corrected source `Z`
  obtain ⟨hPX, hPL⟩ := hPM ν (by linarith)
  have hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω' x) ≤ ENNReal.ofReal MP := by
    rw [sourceNorm_congr (g := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (truncatedProfile P χ ν).1 x)
      fun y hy ↦ by simp only [he y hy.2.le]]
    exact hPX
  have hlin : ∀ y : ℝ^2, 0 < y 1 → |ω' y| ≤ MP * ‖y‖ := fun y hy ↦ by
    rw [he y hy.le]; exact hPL y hy.le
  have hcS : c * (1 + 2 * ν) < νZ := by nlinarith
  obtain ⟨hZn, -, -⟩ := hZ hS hcS hMP hn hlin
  -- the decomposition on the closed half-plane
  have hSR : 2 * ν ≤ cutoffRadius c 4 := by
    rw [cutoffRadius, le_inv_comm₀ (by positivity) (by positivity)]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  have hdec : EqOn (correctedProfileSource P c ω' Ψ)
      (fun x ↦ (geometricProfileSource P χ ν c x - correctedSource c Ψ x) -
        (P.vorticity x - (truncatedProfile P χ ν).1 x)) quadrant := by
    intro x hx
    have h := mainSource_sub_eq hS hSR hx.2.le
    rw [he x hx.2.le] at h
    simp only [correctedProfileSource, geometricProfileSource]
    linarith
  -- the norm
  have hBn := hB ν c hν hc.le (by linarith)
  have hcS' : 0 ≤ CZ * c * (2 * ν) * MP := by positivity
  have h1 := sourceNorm_sub_le (by positivity) hcS' hBn hZn
  have h2 := sourceNorm_sub_le (by positivity) (by positivity) h1 (hT ν (by linarith))
  have hρ : 0 ≤ ν ^ (-(1 / 4) : ℝ) := by positivity
  refine ⟨by positivity, ?_, fun y hy ↦ ?_, ?_⟩
  · have hL : Continuous (laplacian correctionProfile) :=
      (ContDiff.coordinate_laplacian (k := 1) (contDiff_correctionProfile 3)
        (by norm_num)).continuous
    exact (((continuous_mainSource hS).continuousOn).sub
      hP.vorticity_regular.contDiffOn.continuousOn).add
      (continuousOn_const.mul hL.neg.continuousOn)
  · simp only [correctedProfileSource]
    rw [mainSource_coordinateReflection hS hy, hP.symmetric.vorticity_odd y hy,
      laplacian_correctionProfile_coordinateReflection]
    ring
  · rw [sourceNorm_congr hdec]
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcc : c * (2 * ν) ≤ c * (2 * ν + 2) := by nlinarith
    have h3 : CZ * c * (2 * ν) * MP ≤ 2 * CZ * MP * (c * (2 * ν + 2)) := by
      have := mul_le_mul_of_nonneg_left hcc (by positivity : (0 : ℝ) ≤ CZ * MP)
      nlinarith
    have h4 : 0 ≤ KB * ν ^ (-(1 / 4) : ℝ) := by positivity
    have h5 : 0 ≤ 2 * CZ * MP * ν ^ (-(1 / 4) : ℝ) := by positivity
    have h6 : 0 ≤ CT * (c * (2 * ν + 2)) := by positivity
    have e : (KB + 2 * CZ * MP + CT) * (c * (2 * ν + 2) + ν ^ (-(1 / 4) : ℝ)) =
        KB * (c * (2 * ν + 2)) + 2 * CZ * MP * (c * (2 * ν + 2)) + CT * ν ^ (-(1 / 4) : ℝ) +
          (KB * ν ^ (-(1 / 4) : ℝ) + 2 * CZ * MP * ν ^ (-(1 / 4) : ℝ) +
            CT * (c * (2 * ν + 2))) := by ring
    rw [e]
    linarith

end Source


end Euler.BoundaryBlowup
