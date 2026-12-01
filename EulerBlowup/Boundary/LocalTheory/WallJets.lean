/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WallRegularity
public import EulerBlowup.Boundary.Velocity.RescaledVelocity
public import EulerBlowup.Boundary.Stability.Linearization
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoff
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Congruence

/-!
# The jets at the wall point of the stream function of the cell

## Motivation

The normalization of the rescaled Euler system reads the rates from derivatives of the solution
at the wall point `0`. Which derivatives of the stream function of the cell exist there, and
what do they equal? The Boussinesq computation of the jets at the origin is for a planar stream
function; this module makes it apply to the stream function of the cell (step 1 of the Euler
outline, used in the bootstrap of step 4; question `bb-euler`).

## The idea

Let `c > 0` and `φ` be a stream function of the cell at the scale `c` for a source `ω` of class
`C³` with compact support. Near the wall point `0` the stream is `C⁴` up to the wall
(`IsRescaledStream.contDiffOn_higher`), so its localization `cutoffStream c φ = χ φ` by a radial
cutoff of inner radius `1/(8c)` is a jet stream in the sense of `Boussinesq.IsJetStream`: `C⁴`
on the closed upper half-plane, odd in `x` and zero on the wall. The jet computations of the
library for jet streams therefore apply to it, with the 3D velocity
`(u, v) = (-φ_y + (c/r) φ, φ_x)` written as the planar velocity of `φ` plus `(c/r) φ e₀`.

At the wall point (all jets are limits from the open upper half-plane):

* `φ_xy(0) = -u_x(0)` with the strain `u_x(0) = rescaledStrain c φ`;
* **the wall identity** `φ_xyy(0) = c φ_xy(0) - ω_x(0)`, that is `u_xy(0) = ω_x(0)`: the
  horizontal derivative of the elliptic equation `-Δφ + (c/r) φ_y + (c²/r²) φ = r ω` at the
  wall, where `φ_x = φ_xxx = 0`.

## Main results

* `cutoffStream`: the stream localized at the wall point (definition), equal to the stream on
  the disc of radius `1/(8c)` (`cutoffStream_eqOn`).
* `IsRescaledStream.isJetStream_cutoffStream`: the localized stream is a jet stream, for **all**
  scales `c > 0` and all cell streams of `C³` sources with compact support.
* `IsRescaledStream.tendsto_cutoffStream_xy`: `φ_xy → -u_x(0)` at the wall point (**all** scales
  and cell streams).
* `IsRescaledStream.tendsto_cutoffStream_xyy`: the wall identity, for **all** scales and all
  cell streams of `C³` sources with compact support whose `ω_x` has a limit at the wall point.
* `contDiffOn_closedUpper_of_ball`, `contDiffOn_radialCutoff_mul`, `radialCutoff_mul_eqOn`,
  `eventuallyEq_iteratedPartialDeriv_of_eqOn_ball`: a localization by a radial cutoff keeps the
  regularity up to the wall and the derivatives at the wall point (**all** functions and radii in
  the statements).
* `partialDeriv_zero_mul_of_vertical`, `radius_pos_of_mem_ball`,
  `mem_rescaledDomain_of_mem_ball`, `eventually_mem_nhds_coord_one`: calculus with factors that
  depend only on `y`, and the disc of radius `1/(8c)` inside the cell (**all** scales `c > 0`).

## Relations

The regularity up to the wall is `IsRescaledStream.contDiffOn_higher` (`WallRegularity.lean`).
The strain is `rescaledStrain` (`Stability/Linearization.lean`) with
`partialDeriv_rescaledVelocity_zero_zero` (`Velocity/RescaledVelocity.lean`). The limit of
`φ_xyy` of a jet stream from the horizontal derivative of its Laplacian is
`Boussinesq.IsJetStream.tendsto_stream_xyy` of the library.

`Stability/OperatorJets.lean` collects the three facts about the localized stream in
`IsRescaledStream.cutoffStream_jets` and uses the calculus lemmas;
`Stability/OriginJetEvolution.lean` uses `cutoffStream` and `cutoffStream_eqOn`.

## What stays open

The source is of class `C³` with compact support; lower regularity is not treated. Nothing else
in this module.
-/

@[expose] public noncomputable section

open Set Filter Metric Boussinesq PDE PDE.Common
open SobolevSpace.Approximation (radialCutoff radialCutoff_contDiff radialCutoff_even
  radialCutoff_eq_one tsupport_radialCutoff_subset)
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### Localization at the wall point -/

/-- The radial cutoff vanishes beyond twice its inner radius. -/
theorem radialCutoff_eq_zero_of_lt {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ^2} (hx : 2 * ρ < ‖x‖) :
    radialCutoff ρ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦
    (not_le.2 hx) (by simpa using tsupport_radialCutoff_subset hρ h)

/-- **Regularity up to the wall from a disc**: a function `C^k` on the closed upper half-plane
inside the disc of radius `R` that vanishes beyond a smaller radius `R'` is `C^k` on the closed
upper half-plane. -/
theorem contDiffOn_closedUpper_of_ball {k : ℕ} {f : ℝ^2 → ℝ} {R R' : ℝ} (hRR : R' < R)
    (hf : ContDiffOn ℝ k f (H̄ ∩ ball 0 R)) (h0 : ∀ x : ℝ^2, R' < ‖x‖ → f x = 0) :
    ContDiffOn ℝ k f H̄ := by
  intro x hx
  by_cases hxR : ‖x‖ < R
  · exact (contDiffWithinAt_inter (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxR))).1
      (hf x ⟨hx, mem_ball_zero_iff.2 hxR⟩)
  · have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hU : {y : ℝ^2 | R' < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by
          simp only [mem_ofPred_eq]
          linarith [not_lt.1 hxR])
      filter_upwards [hU] with y hy
      exact h0 y hy
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Localization keeps the regularity up to the wall**: a function `C^k` on the closed upper
half-plane inside the disc of radius `R`, multiplied by the radial cutoff of inner radius `ρ`
with `2ρ < R`, is `C^k` on the closed upper half-plane. -/
theorem contDiffOn_radialCutoff_mul {k : ℕ} {f : ℝ^2 → ℝ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (hf : ContDiffOn ℝ k f (H̄ ∩ ball 0 R)) :
    ContDiffOn ℝ k (fun x ↦ radialCutoff ρ x * f x) H̄ :=
  contDiffOn_closedUpper_of_ball hρR
    ((((radialCutoff_contDiff ρ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn).mul hf)
    fun y hy ↦ by rw [radialCutoff_eq_zero_of_lt hρ hy, zero_mul]

/-- The localization agrees with the function on the inner disc. -/
theorem radialCutoff_mul_eqOn {f : ℝ^2 → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    EqOn (fun x ↦ radialCutoff ρ x * f x) f (ball 0 ρ) := fun x hx ↦ by
  simp only
  rw [radialCutoff_eq_one hρ (mem_ball_zero_iff.1 hx).le, one_mul]

/-- Functions that agree near the wall point have the same derivatives there. -/
theorem eventuallyEq_iteratedPartialDeriv_of_eqOn_ball {f g : ℝ^2 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : EqOn f g (ball 0 ρ)) (l : List (Fin 2)) :
    iteratedPartialDeriv l f =ᶠ[𝓝[upperHalfPlane] 0] iteratedPartialDeriv l g :=
  ((eventuallyEq_of_mem (ball_mem_nhds (0 : ℝ^2) hρ) h).iteratedPartialDeriv l).filter_mono
    nhdsWithin_le_nhds

/-! ### The localized stream -/

/-- The stream localized at the wall point by the radial cutoff of inner radius `1/(8c)`. -/
def cutoffStream (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  radialCutoff (1 / (8 * c)) x * φ x

variable {c : ℝ} {ω φ : ℝ^2 → ℝ}

/-- The localized stream is the stream on the disc of radius `1/(8c)`. -/
theorem cutoffStream_eqOn (hc : 0 < c) : EqOn (cutoffStream c φ) φ (ball 0 (1 / (8 * c))) :=
  radialCutoff_mul_eqOn (by positivity)

/-- **The localized stream is a jet stream**: `C⁴` on the closed upper half-plane, odd in `x`
and zero on the wall. -/
theorem IsRescaledStream.isJetStream_cutoffStream (hc : 0 < c) (hφ : IsRescaledStream c ω φ)
    (hω : ContDiff ℝ 3 ω) (hωs : HasCompactSupport ω) : IsJetStream (cutoffStream c φ) where
  contDiffOn := contDiffOn_radialCutoff_mul (R := 1 / (2 * c)) (by positivity)
    (by rw [show 2 * (1 / (8 * c)) = 1 / (4 * c) by field_simp; ring]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith))
    (hφ.contDiffOn_higher hc hω hωs).2
  odd := fun x hx ↦ by
    simp only [cutoffStream]
    rw [radialCutoff_even _ 0 x, hφ.odd x (le_of_lt (show 0 < x 1 from hx))]
    ring
  boundary := fun x hx ↦ by
    simp only [cutoffStream]
    rw [hφ.boundary x (Or.inl hx), mul_zero]

/-- **The strain at the wall point**: `φ_xy → -u_x(0)`. -/
theorem IsRescaledStream.tendsto_cutoffStream_xy (hc : 0 < c) (hφ : IsRescaledStream c ω φ) :
    Tendsto (∂[0] (∂[1] (cutoffStream c φ))) (𝓝[upperHalfPlane] 0)
      (𝓝 (-rescaledStrain c φ)) := by
  have hcont : Continuous (∂[0] (∂[1] φ)) :=
    ((hφ.contDiff.partialDeriv 1 (k := 1) (by norm_num)).partialDeriv 0 (k := 0)
      (by norm_num)).continuous
  have ht : Tendsto (∂[0] (∂[1] φ)) (𝓝[upperHalfPlane] 0) (𝓝 ((∂[0] (∂[1] φ)) 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs : rescaledStrain c φ = -(∂[0] (∂[1] φ)) 0 :=
    partialDeriv_rescaledVelocity_zero_zero hφ
  rw [hs, neg_neg]
  refine ht.congr' ?_
  have := eventuallyEq_iteratedPartialDeriv_of_eqOn_ball (by positivity : (0 : ℝ) < 1 / (8 * c))
    (cutoffStream_eqOn (φ := φ) hc) [0, 1]
  exact this.symm

/-- `∂ₓ` of a product with a factor depending only on the vertical coordinate. -/
theorem partialDeriv_zero_mul_of_vertical {h : ℝ → ℝ} {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hh : DifferentiableAt ℝ h (x 1)) (hf : DifferentiableAt ℝ f x) :
    (∂[(0 : Fin 2)] (fun y ↦ h (y 1) * f y)) x = h (x 1) * (∂[(0 : Fin 2)] f) x := by
  have hc : DifferentiableAt ℝ (fun y : ℝ^2 ↦ h (y 1)) x :=
    hh.comp x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  rw [partialDeriv_mul hc hf, partialDeriv_comp_coord (0 : Fin 2) (1 : Fin 2) hh]
  simp

/-- The disc of radius `1/(8c)` in the open upper half-plane lies in the cell. -/
theorem mem_rescaledDomain_of_mem_ball (hc : 0 < c) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hxb : ‖x‖ < 1 / (8 * c)) : x ∈ rescaledDomain c := by
  have h0 : |x 0| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le (p := 2) x (0 : Fin 2)
    rwa [Real.norm_eq_abs] at this
  have h1 : |x 1| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le (p := 2) x (1 : Fin 2)
    rwa [Real.norm_eq_abs] at this
  have hρc : 1 / (8 * c) < 1 / c := one_div_lt_one_div_of_lt hc (by linarith)
  exact ⟨by linarith, hx, by linarith [le_abs_self (x 1)]⟩

/-- On the disc of radius `1/(8c)` the radius `r = 1 - c y` is positive. -/
theorem radius_pos_of_mem_ball (hc : 0 < c) {x : ℝ^2} (hxb : ‖x‖ < 1 / (8 * c)) :
    0 < radius c x := by
  have h1 : x 1 ≤ ‖x‖ := by
    have := PiLp.norm_apply_le (p := 2) x (1 : Fin 2)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have : c * x 1 < 1 / 8 := by
    calc c * x 1 ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left h1 hc.le
      _ < c * (1 / (8 * c)) := mul_lt_mul_of_pos_left hxb hc
      _ = 1 / 8 := by field_simp
  simp only [radius]
  linarith

/-- **The wall identity** `u_xy(0) = ω_x(0)`: for a stream `φ` of the cell at the scale `c > 0`
of a `C³` compactly supported source `ω` with `ω_x → ω_x(0)` at the wall point,
`φ_xyy → c φ_xy(0) - ω_x(0) = -(ω_x(0) + c u_x(0))`. It is the horizontal derivative of
`-Δφ + (c/r) φ_y + (c²/r²) φ = r ω` at the wall, where `φ_x = φ_xxx = 0`. The jet computations
at the wall point take this limit as their input. Proof: on the half-disc of radius `1/(8c)`
the Laplacian of the localized stream is given by the elliptic equation; its horizontal
derivative has the stated limit, and the limit theorem for jet streams turns it into the limit
of `φ_xyy`. -/
theorem IsRescaledStream.tendsto_cutoffStream_xyy (hc : 0 < c) (hφ : IsRescaledStream c ω φ)
    (hω : ContDiff ℝ 3 ω) (hωs : HasCompactSupport ω) {ωx : ℝ}
    (hωx : Tendsto (∂[0] ω) (𝓝[upperHalfPlane] 0) (𝓝 ωx)) :
    Tendsto (∂[0] (∂[1] (∂[1] (cutoffStream c φ)))) (𝓝[upperHalfPlane] 0)
      (𝓝 (-(ωx + c * rescaledStrain c φ))) := by
  set ρ : ℝ := 1 / (8 * c) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hψ := hφ.isJetStream_cutoffStream hc hω hωs
  set U := upperHalfPlane ∩ ball (0 : ℝ^2) ρ with hUdef
  have hUo : IsOpen U := isOpen_upperHalfPlane.inter isOpen_ball
  have hφd : Differentiable ℝ φ := hφ.contDiff.differentiable (by norm_num)
  have hφ1d : Differentiable ℝ (∂[(1 : Fin 2)] φ) :=
    (hφ.contDiff.partialDeriv 1 (k := 1) (by norm_num)).differentiable (by norm_num)
  have hωd : Differentiable ℝ ω := hω.differentiable (by norm_num)
  -- the source of the localized stream on `U`
  set F : ℝ^2 → ℝ := fun x ↦ radius c x * ω x - c / radius c x * (∂[1] φ) x -
      c ^ 2 / radius c x ^ 2 * φ x with hF
  have hEq : EqOn (fun x ↦ -laplacian (cutoffStream c φ) x) F U := by
    intro x hx
    have hloc : cutoffStream c φ =ᶠ[𝓝 x] φ :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hx.2) (cutoffStream_eqOn hc)
    have he := hφ.equation x (mem_rescaledDomain_of_mem_ball hc hx.1 (mem_ball_zero_iff.1 hx.2))
    simp only [hF]
    rw [EuclideanLaplacian.laplacian_congr_nhds hloc]
    linarith
  -- its horizontal derivative
  have hdF : ∀ x ∈ U, (∂[0] (fun x ↦ -laplacian (cutoffStream c φ) x)) x =
      radius c x * (∂[0] ω) x - c / radius c x * (∂[0] (∂[1] φ)) x -
        c ^ 2 / radius c x ^ 2 * (∂[0] φ) x := by
    intro x hx
    rw [eqOn_partialDeriv hUo hEq 0 hx]
    have hr0 : 1 - c * x 1 ≠ 0 :=
      (radius_pos_of_mem_ball hc (mem_ball_zero_iff.1 hx.2)).ne'
    have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - c * t) (x 1) := by fun_prop
    have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ c / (1 - c * t)) (x 1) :=
      (differentiableAt_const _).div (by fun_prop) hr0
    have hd3 : DifferentiableAt ℝ (fun t : ℝ ↦ c ^ 2 / (1 - c * t) ^ 2) (x 1) :=
      (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 hr0)
    have e1 := partialDeriv_zero_mul_of_vertical (f := ω) hd1 (hωd x)
    have e2 := partialDeriv_zero_mul_of_vertical (f := ∂[(1 : Fin 2)] φ) hd2 (hφ1d x)
    have e3 := partialDeriv_zero_mul_of_vertical (f := φ) hd3 (hφd x)
    have dA : DifferentiableAt ℝ (fun y : ℝ^2 ↦ (1 - c * y 1) * ω y) x :=
      (hd1.fun_comp' x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul
        (hωd x)
    have dB : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / (1 - c * y 1) * (∂[1] φ) y) x :=
      (hd2.fun_comp' x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul
        (hφ1d x)
    have dC : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c ^ 2 / (1 - c * y 1) ^ 2 * φ y) x :=
      (hd3.fun_comp' x (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).fun_mul
        (hφd x)
    have hFfun : F = fun y ↦ (1 - c * y 1) * ω y - c / (1 - c * y 1) * (∂[1] φ) y -
        c ^ 2 / (1 - c * y 1) ^ 2 * φ y := rfl
    rw [hFfun]
    have s1 : (∂[(0 : Fin 2)] (fun y ↦ (1 - c * y 1) * ω y - c / (1 - c * y 1) * (∂[1] φ) y -
        c ^ 2 / (1 - c * y 1) ^ 2 * φ y)) x =
        (∂[(0 : Fin 2)] (fun y ↦ (1 - c * y 1) * ω y - c / (1 - c * y 1) * (∂[1] φ) y)) x -
          (∂[(0 : Fin 2)] (fun y ↦ c ^ 2 / (1 - c * y 1) ^ 2 * φ y)) x :=
      partialDeriv_sub (dA.sub dB) dC
    have s2 : (∂[(0 : Fin 2)] (fun y ↦ (1 - c * y 1) * ω y - c / (1 - c * y 1) * (∂[1] φ) y)) x =
        (∂[(0 : Fin 2)] (fun y ↦ (1 - c * y 1) * ω y)) x -
          (∂[(0 : Fin 2)] (fun y ↦ c / (1 - c * y 1) * (∂[1] φ) y)) x :=
      partialDeriv_sub dA dB
    rw [s1, s2, e1, e2, e3]
    rfl
  -- the limit of the horizontal derivative of the source
  have hcont01 : Continuous (∂[0] (∂[1] φ)) :=
    ((hφ.contDiff.partialDeriv 1 (k := 1) (by norm_num)).partialDeriv 0 (k := 0)
      (by norm_num)).continuous
  have hcont0 : Continuous (∂[(0 : Fin 2)] φ) :=
    (hφ.contDiff.partialDeriv 0 (k := 0) (by norm_num)).continuous
  have hφx0 : (∂[(0 : Fin 2)] φ) 0 = 0 := by
    have hwall : VanishesOnCoordinateHyperplane (1 : Fin 2) φ := fun y hy ↦
      hφ.boundary y (Or.inl hy)
    exact VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (by decide) hwall
      (by simp [coordinateHyperplane]) (hφd 0)
  have hs : rescaledStrain c φ = -(∂[0] (∂[1] φ)) 0 := partialDeriv_rescaledVelocity_zero_zero hφ
  have tr : Tendsto (fun x : ℝ^2 ↦ radius c x) (𝓝[upperHalfPlane] 0) (𝓝 1) := by
    have := ((tendsto_coord_upperHalfPlane 1).const_mul c).const_sub 1
    simpa [radius] using this
  have t01 : Tendsto (∂[0] (∂[1] φ)) (𝓝[upperHalfPlane] 0) (𝓝 ((∂[0] (∂[1] φ)) 0)) :=
    hcont01.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t0 : Tendsto (∂[(0 : Fin 2)] φ) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have := (hcont0.continuousAt (x := (0 : ℝ^2))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := upperHalfPlane))
    rwa [hφx0] at this
  have hlim : Tendsto (∂[0] (fun x ↦ -laplacian (cutoffStream c φ) x)) (𝓝[upperHalfPlane] 0)
      (𝓝 (ωx + c * rescaledStrain c φ)) := by
    have tH : Tendsto (fun x : ℝ^2 ↦ c / radius c x) (𝓝[upperHalfPlane] 0) (𝓝 (c / 1)) :=
      (tendsto_const_nhds (x := c)).div tr one_ne_zero
    have tH2 : Tendsto (fun x : ℝ^2 ↦ c ^ 2 / radius c x ^ 2) (𝓝[upperHalfPlane] 0)
        (𝓝 (c ^ 2 / 1 ^ 2)) :=
      (tendsto_const_nhds (x := c ^ 2)).div (tr.pow 2) (by norm_num)
    have h := ((tr.mul hωx).sub (tH.mul t01)).sub (tH2.mul t0)
    have hval : 1 * ωx - c / 1 * (∂[0] (∂[1] φ)) 0 - c ^ 2 / 1 ^ 2 * 0 =
        ωx + c * rescaledStrain c φ := by rw [hs]; ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [inter_mem_nhdsWithin upperHalfPlane (ball_mem_nhds (0 : ℝ^2) hρ0)]
      with x hx
    exact (hdF x hx).symm
  exact hψ.tendsto_stream_xyy (ω := fun x ↦ -laplacian (cutoffStream c φ) x)
    (fun _ _ ↦ rfl) hlim

/-! ### Factors depending on the vertical coordinate -/

section Vertical

variable {K : ℝ → ℝ} {f : ℝ^2 → ℝ}

/-- Near the wall point, the points of the open upper half-plane have small height. -/
theorem eventually_mem_nhds_coord_one {T : Set ℝ} (hT : T ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ∀ᶠ y in 𝓝 x, y ∈ upperHalfPlane ∧ y 1 ∈ T := by
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
  have hW : IsOpen (upperHalfPlane ∩ {y : ℝ^2 | |y 1| < ε}) :=
    isOpen_upperHalfPlane.inter (isOpen_lt
      (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)
      continuous_const)
  have h0 : ∀ᶠ x in 𝓝 (0 : ℝ^2), |x 1| < ε := by
    have hc : Continuous fun x : ℝ^2 ↦ |x 1| :=
      continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
    have := hc.continuousAt (x := (0 : ℝ^2)) |>.eventually (gt_mem_nhds (by simpa using hε))
    simpa using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h0] with x hx hx1
  filter_upwards [hW.mem_nhds ⟨hx, hx1⟩] with y hy
  exact ⟨hy.1, hεT (by simpa [Real.dist_eq] using hy.2)⟩

end Vertical

end Euler.BoundaryBlowup
