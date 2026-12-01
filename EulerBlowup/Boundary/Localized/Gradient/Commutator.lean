/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Setting
public import PDE.Fluid.Incompressible.HalfPlane.SignedImageKernel
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.ProductGradient
import PDE.Analysis.MeasureTheory.Integral.PlanarRadialPower
import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.PartialDeriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import PDE.FDeriv.PartialDeriv.Energy

/-!
# The commutator term of Proposition 6.6

## Motivation

Localizing the elliptic equation of the cylinder with a cutoff produces a commutator source on
an annulus far from the origin. How large is the gradient of its Green potential near the
origin, when only the size of the stream function on the annulus is known? (step 2 of the Euler
outline, the elliptic estimates; question `bb-euler`)

## The idea

In the proof of Chen and Hou, Part I, Proposition 6.6, the gradient of the Green potential of the
commutator source `Z₁,₁ = 2 ∇φ†·∇χ₁ + φ† Δχ₁` is estimated at points `|x| ≤ R₁/2`, away from the
annulus `R₁ ≤ |y| ≤ 2R₁` that carries the source. Only the size of `φ†` on the annulus is known
there (Lemma 6.4), so the derivative is moved from `φ†` onto the kernel by an integration by
parts (`GreenFunction.partialDeriv_halfSpaceGreenPotential_partialDeriv_mul`); grouping the four
images of each point (`IncompressibleFlow.abs_integral_mul_le_of_far`) gives the factor `|x|`:

`|∇G[Z₁,₁](x)| ≤ K M C_l² S^{2-β} |x|`  for `|x| ≤ R₁/2`

(`exists_norm_fderiv_greenPotential_commutatorSource_le`), the estimate (6.29) of the paper.

To integrate by parts against a globally `C¹` function, `φ†` is replaced by `u = φ† η` with a
radial cutoff `η` equal to `1` on `|x| ≤ 5/(8 C_l)` and to `0` on `|x| ≥ 3/(4 C_l)`, where
`r = 1 - C_l y > 0`; `u = φ†` near the support of `∇χ₁`, so the source is unchanged.

The source is `2 (∂₀u ∂₀χ₁ + ∂₁u ∂₁χ₁) + u Δχ₁`. In the first two pieces the derivative of `u`
is moved onto the kernel; then every piece is `u` times a function supported in the annulus
with a known parity, integrated against a derivative of the kernel. The parities make the four
images of each point cancel at `x = 0`, so the mean value bound of the kernel gives a factor
`|x|`. On the annulus `C_l |y|` lies in `[1/4, 1/2]`, and Lemma 6.4 in its weighted form bounds
`u` there by a multiple of `M S^{2-β}`.

## Main results

* `exists_norm_fderiv_greenPotential_commutatorSource_le` ((6.29)): there is an absolute
  constant `K` such that for **all** supported rescaled streams with `C_l (1 + S) < 4⁻⁶`, all
  `α ≥ 0`, `0 < β < 1` and `M` with `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper
  half-plane, `|∇G[Z₁,₁](x)| ≤ K M C_l² S^{2-β} |x|` for `|x| ≤ R₁/2`.
* `two_mul_cutoffRadius_one`: `2 R₁ = 1/(2 C_l)`.

## Relations

The localized quantities (`weightedStream`, `localCutoff`, `commutatorSource`) and Lemma 6.4
for the stream function away from the support are in `Localized/Setting.lean`. The integration
by parts (`GreenFunction.partialDeriv_halfSpaceGreenPotential_partialDeriv_mul`) and the
grouping of the images (`IncompressibleFlow.abs_integral_mul_le_of_far`) are in PDEAtlas.

`Localized/Gradient.lean` uses the estimate for the commutator term of (6.26) in the proof of
Proposition 6.6.

## What stays open

Nothing in this module. The constant `K` is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, proof of Proposition 6.6.
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric MeasureTheory GreenFunction SobolevSpace PotentialTheory.Planar
open scoped Topology

open PDE (partialDeriv_congr_nhds)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### Two integral tools -/

/-- A kernel continuous away from the pole times a continuous compactly supported density that
vanishes near `x` is integrable. -/
private theorem integrable_kernel_sub_mul {k F : ℝ^2 → ℝ} (hk : ∀ z, z ≠ 0 → ContinuousAt k z)
    (hF : Continuous F) (hFc : HasCompactSupport F) {x : ℝ^2} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : ∀ y ∈ ball x ρ, F y = 0) : Integrable fun y ↦ k (x - y) * F y := by
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ ball x ρ
    · have h : (fun y ↦ k (x - y) * F y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        rw [hx z hz, mul_zero]
      exact continuousAt_const.congr h.symm
    · have hne : x - y ≠ 0 := by
        intro h
        apply hy
        rw [sub_eq_zero] at h
        rw [← h]
        exact mem_ball_self hρ
      exact ((hk _ hne).comp (continuousAt_const.sub continuousAt_id)).mul hF.continuousAt
  · exact hFc.mul_left

/-- **Kernel bound for a density on an annulus.** For a kernel with the mean-value bound
`‖Dk(z)‖ ≤ A |z|^{-q}` and parities for which the four images cancel at `x = 0`, and a density
`F` with the complementary parities, `|F| ≤ D`, supported in `R ≤ |y| ≤ 2R`:
`|∫ k(x - y) F(y) dy| ≤ A 2^q |x| D R^{-q} 9π R²` for `|x| ≤ R/2`. -/
private theorem abs_integral_kernel_mul_le_of_annulus {k F : ℝ^2 → ℝ} {A : ℝ} {q : ℕ}
    {σ₀ σ₁ ε₀ ε₁ : ℝ} (hk : ∀ z, z ≠ 0 → DifferentiableAt ℝ k z) (hA : 0 ≤ A)
    (hDk : ∀ z, z ≠ 0 → ‖fderiv ℝ k z‖ ≤ A / ‖z‖ ^ q)
    (hk₀ : ∀ z, k (𝐑 0 z) = σ₀ * k z) (hk₁ : ∀ z, k (𝐑 1 z) = σ₁ * k z)
    (hvan : (σ₀ + ε₀) * (σ₁ + ε₁) = 0) (hε₀ : |ε₀| = 1) (hε₁ : |ε₁| = 1)
    (hF₀ : ∀ y, F (𝐑 0 y) = ε₀ * F y) (hF₁ : ∀ y, F (𝐑 1 y) = ε₁ * F y)
    (hF : Continuous F) {R D : ℝ} (hR : 0 < R) (hFb : ∀ y, |F y| ≤ D)
    (hFs : ∀ y, F y ≠ 0 → R ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R) {x : ℝ^2} (hx : ‖x‖ ≤ R / 2) :
    |∫ y, k (x - y) * F y| ≤ A * 2 ^ q * ‖x‖ * (D / R ^ q * (9 * Real.pi * R ^ 2)) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hFb 0)
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) (2 * R)) fun y hy ↦ ?_
    by_contra h
    exact hy (by simpa using (hFs y h).2)
  have hball : ∀ y ∈ ball x (R / 2), F y = 0 := by
    intro y hy
    by_contra h
    have h1 := (hFs y h).1
    have h2 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  have hint := integrable_kernel_sub_mul (fun z hz ↦ (hk z hz).continuousAt) hF hFc
    (half_pos hR) hball
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  have hsupp : ∀ y, F y ≠ 0 → 2 * ‖x‖ ≤ ‖y‖ := fun y hy ↦ by linarith [(hFs y hy).1]
  have hmain := IncompressibleFlow.abs_integral_mul_le_of_far hk hDk hk₀ hk₁ hvan hε₀ hε₁
    hF₀ hF₁ hFi hsupp hint
  have hRq : 0 < R ^ q := pow_pos hR q
  have hgi : Integrable ((ball (0 : ℝ^2) (3 * R)).indicator fun _ ↦ D / R ^ q) :=
    (integrableOn_const (C := D / R ^ q) measure_ball_lt_top.ne).integrable_indicator
      measurableSet_ball
  have hle : ∫ y, |F y| / ‖y‖ ^ q ≤ D / R ^ q * (9 * Real.pi * R ^ 2) := by
    have hval : ∫ y, (ball (0 : ℝ^2) (3 * R)).indicator (fun _ ↦ D / R ^ q) y =
        D / R ^ q * (9 * Real.pi * R ^ 2) := by
      rw [integral_indicator_const _ measurableSet_ball,
        MeasureTheory.measureReal_ball_two 0 (by linarith : (0 : ℝ) ≤ 3 * R), smul_eq_mul]
      ring
    rw [← hval]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ by positivity) hgi
      (Eventually.of_forall fun y ↦ ?_)
    change |F y| / ‖y‖ ^ q ≤ _
    by_cases hy : F y = 0
    · rw [hy, abs_zero, zero_div]
      exact indicator_nonneg (fun _ _ ↦ by positivity) y
    · obtain ⟨h1, h2⟩ := hFs y hy
      have hmem : y ∈ ball (0 : ℝ^2) (3 * R) := by
        rw [mem_ball, dist_zero_right]; linarith
      rw [indicator_of_mem hmem]
      have hyq : R ^ q ≤ ‖y‖ ^ q := pow_le_pow_left₀ hR.le h1 q
      exact div_le_div₀ hD (hFb y) hRq hyq
  calc |∫ y, k (x - y) * F y| ≤ A * 2 ^ q * ‖x‖ * ∫ y, |F y| / ‖y‖ ^ q := hmain
    _ ≤ A * 2 ^ q * ‖x‖ * (D / R ^ q * (9 * Real.pi * R ^ 2)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)

/-- A density supported in `R ≤ |y|` vanishes on the disc of radius `R/2` around a point `x` with
`|x| ≤ R/2`. -/
private theorem eq_zero_of_mem_ball_of_annulus {F : ℝ^2 → ℝ} {R : ℝ}
    (hFs : ∀ y, F y ≠ 0 → R ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R) {x : ℝ^2} (hx : ‖x‖ ≤ R / 2) :
    ∀ y ∈ ball x (R / 2), F y = 0 := by
  intro y hy
  by_contra h
  have h1 := (hFs y h).1
  have h2 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
  rw [mem_ball, dist_eq_norm] at hy
  linarith

/-! ### Parities of the derivatives of a radial cutoff -/

/-- The first derivatives of a function even in both coordinates: `∂ⱼg` is odd in `xⱼ` and even
in the other coordinate. -/
private theorem partialDeriv_coordinateReflection_of_even {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 1 g)
    (heven : ∀ k y, g (𝐑 k y) = g y) (j k : Fin 2) (y : ℝ^2) :
    (∂[j] g) (𝐑 k y) = (if k = j then -1 else 1) * (∂[j] g) y := by
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, neg_mul, one_mul]
    exact PDE.Common.IsEvenUnderCoordinateReflection.partialDeriv_same (heven k) hg y
  · simp only [hkj, ↓reduceIte, one_mul]
    exact PDE.Common.IsEvenUnderCoordinateReflection.partialDeriv_of_ne (Ne.symm hkj)
      (heven k) hg y

/-- The pure second derivatives `∂ⱼ∂ⱼg` of a function even in both coordinates are even in both
coordinates. -/
private theorem partialDeriv_partialDeriv_coordinateReflection_of_even {g : ℝ^2 → ℝ}
    (hg : ContDiff ℝ 2 g) (heven : ∀ k y, g (𝐑 k y) = g y) (j k : Fin 2) (y : ℝ^2) :
    (∂[j] (∂[j] g)) (𝐑 k y) = (∂[j] (∂[j] g)) y := by
  have h1 : ContDiff ℝ 1 (∂[j] g) := hg.partialDeriv j
  have hpar := partialDeriv_coordinateReflection_of_even (hg.of_le (by norm_num)) heven j k
  by_cases hkj : k = j
  · subst hkj
    have hodd : PDE.Common.IsOddUnderCoordinateReflection k (∂[k] g) := fun z ↦ by
      rw [hpar z]; simp
    exact PDE.Common.IsOddUnderCoordinateReflection.partialDeriv_same hodd h1 y
  · have hev : PDE.Common.IsEvenUnderCoordinateReflection k (∂[j] g) := fun z ↦ by
      rw [hpar z]; simp [hkj]
    exact PDE.Common.IsEvenUnderCoordinateReflection.partialDeriv_of_ne (Ne.symm hkj) hev h1 y

/-- The Laplacian of a function even in both coordinates is even in both coordinates. -/
private theorem laplacian_coordinateReflection_of_even {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 2 g)
    (heven : ∀ k y, g (𝐑 k y) = g y) (k : Fin 2) (y : ℝ^2) :
    laplacian g (𝐑 k y) = laplacian g y := by
  have h := PDE.Common.laplacian_comp_coordinateReflection k g y hg
  have hfun : (fun z ↦ g (𝐑 k z)) = g := funext fun z ↦ heven k z
  rw [hfun] at h
  exact h.symm

/-! ### The integrated pieces -/

/-- The piece `∂ⱼu ∂ⱼh` of the commutator source, after integration by parts and grouping of
the images: `|∂ᵢG[∂ⱼu h](x)| ≤ (144 C₁ + 36 C₂) U_m |x| R⁻²` for `|x| ≤ R/2`, when `h` is even
in both coordinates up to the sign of `∂ⱼ`, supported with `∂ⱼh` in `R ≤ |y| ≤ 2R`,
`|h| ≤ C₁/R`, `|∂ⱼh| ≤ C₂/R²`, and the odd reflection `U` of `u` is at most `U_m` there. -/
private theorem abs_partialDeriv_greenPotential_partialDeriv_mul_le (i j : Fin 2) {u h : ℝ^2 → ℝ}
    (hu : ContDiff ℝ 1 u) (hb : ∀ y : ℝ^2, y 1 = 0 → u y = 0)
    (hodd : ∀ y : ℝ^2, 0 ≤ y 1 → u (𝐑 0 y) = -u y)
    (hh : ContDiff ℝ 2 h) (hhc : HasCompactSupport h)
    (hpar : ∀ k y, h (𝐑 k y) = (if k = j then -1 else 1) * h y)
    (hpar2 : ∀ k y, (∂[j] h) (𝐑 k y) = (∂[j] h) y)
    {R Uₘ C₁ C₂ : ℝ} (hR : 0 < R) (hUm : 0 ≤ Uₘ)
    (hU : ∀ y, R ≤ ‖y‖ → ‖y‖ ≤ 2 * R → |PDE.Common.oddReflection 1 u y| ≤ Uₘ)
    (hh1 : ∀ y, |h y| ≤ C₁ * R⁻¹) (hh2 : ∀ y, |(∂[j] h) y| ≤ C₂ * R⁻¹ ^ 2)
    (hsupp : ∀ y, ‖y‖ < R ∨ 2 * R < ‖y‖ → h y = 0 ∧ (∂[j] h) y = 0)
    {x : ℝ^2} (hx : ‖x‖ ≤ R / 2) :
    |(∂[i] (halfSpaceGreenPotential fun y ↦ (∂[j] u) y * h y)) x| ≤
      (144 * C₁ + 36 * C₂) * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
  have hpi := Real.pi_pos
  have hpar' : ∀ y, h (𝐑 1 y) = (if j = 0 then 1 else -1) * h y := fun y ↦ by
    rw [hpar 1 y]; fin_cases j <;> simp
  have hball : ∀ y ∈ ball x (R / 2), h y = 0 := by
    intro y hy
    have : ‖y‖ < R := by
      have h2 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    exact (hsupp y (Or.inl this)).1
  rw [partialDeriv_halfSpaceGreenPotential_partialDeriv_mul i j hu hb (hh.of_le (by norm_num))
    hhc hpar' (half_pos hR) hball]
  set U := PDE.Common.oddReflection 1 u with hUdef
  have hUc : Continuous U := (PDE.Common.contDiff_one_oddReflection hu hb).continuous
  have hU0 : ∀ y, U (𝐑 0 y) = -U y := fun y ↦
    PDE.Common.oddReflection_coordinateReflection_of_ne (j := 0) (k := 1) (by decide) hodd y
  have hU1 : ∀ y, U (𝐑 1 y) = -U y := fun y ↦
    PDE.Common.oddReflection_coordinateReflection_self 1 hb y
  set F₁ : ℝ^2 → ℝ := fun y ↦ U y * h y with hF₁def
  set F₂ : ℝ^2 → ℝ := fun y ↦ U y * (∂[j] h) y with hF₂def
  have hC₁ : 0 ≤ C₁ * R⁻¹ := (abs_nonneg _).trans (hh1 0)
  have hC₂ : 0 ≤ C₂ * R⁻¹ ^ 2 := (abs_nonneg _).trans (hh2 0)
  have hdh : Continuous (∂[j] h) := (hh.partialDeriv j (k := 1)).continuous
  -- the supports and bounds of the two densities
  have hF₁s : ∀ y, F₁ y ≠ 0 → R ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R := fun y hy ↦ by
    by_contra hc
    rw [not_and_or, not_le, not_le] at hc
    exact hy (by simp [F₁, (hsupp y hc).1])
  have hF₂s : ∀ y, F₂ y ≠ 0 → R ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R := fun y hy ↦ by
    by_contra hc
    rw [not_and_or, not_le, not_le] at hc
    exact hy (by simp [F₂, (hsupp y hc).2])
  have hF₁b : ∀ y, |F₁ y| ≤ Uₘ * (C₁ * R⁻¹) := fun y ↦ by
    by_cases hy : F₁ y = 0
    · rw [hy, abs_zero]; positivity
    · obtain ⟨h1, h2⟩ := hF₁s y hy
      simp only [F₁, abs_mul]
      exact mul_le_mul (hU y h1 h2) (hh1 y) (abs_nonneg _) hUm
  have hF₂b : ∀ y, |F₂ y| ≤ Uₘ * (C₂ * R⁻¹ ^ 2) := fun y ↦ by
    by_cases hy : F₂ y = 0
    · rw [hy, abs_zero]; positivity
    · obtain ⟨h1, h2⟩ := hF₂s y hy
      simp only [F₂, abs_mul]
      exact mul_le_mul (hU y h1 h2) (hh2 y) (abs_nonneg _) hUm
  have hF₁c : HasCompactSupport F₁ := hhc.mul_left
  have hF₂c : HasCompactSupport F₂ := (hhc.partialDeriv j).mul_left
  have hint₁ : Integrable fun y ↦ hessianKernel i j (x - y) * F₁ y :=
    integrable_kernel_sub_mul (fun z hz ↦
      (IncompressibleFlow.differentiableAt_hessianKernel i j hz).continuousAt)
      (hUc.mul hh.continuous) hF₁c (half_pos hR) (eq_zero_of_mem_ball_of_annulus hF₁s hx)
  have hint₂ : Integrable fun y ↦ gradientKernel i (x - y) * F₂ y :=
    integrable_kernel_sub_mul (fun z hz ↦
      (IncompressibleFlow.differentiableAt_gradientKernel i hz).continuousAt)
      (hUc.mul hdh) hF₂c (half_pos hR) (eq_zero_of_mem_ball_of_annulus hF₂s hx)
  have hsplit : (∫ y, U y * (hessianKernel i j (x - y) / Real.pi * h y -
      gradientKernel i (x - y) * (∂[j] h) y)) =
      Real.pi⁻¹ * (∫ y, hessianKernel i j (x - y) * F₁ y) -
        ∫ y, gradientKernel i (x - y) * F₂ y := by
    rw [← integral_const_mul, ← integral_sub (hint₁.const_mul _) hint₂]
    congr 1
    funext y
    simp only [F₁, F₂]
    ring
  rw [hsplit]
  -- the Hessian kernel term
  have hI₁ := abs_integral_kernel_mul_le_of_annulus (k := hessianKernel i j) (F := F₁)
    (A := 2) (q := 3) (σ₀ := if i = j then 1 else -1) (σ₁ := if i = j then 1 else -1)
    (ε₀ := if 0 = j then 1 else -1) (ε₁ := if 1 = j then 1 else -1)
    (fun z hz ↦ IncompressibleFlow.differentiableAt_hessianKernel i j hz) (by norm_num)
    (fun z hz ↦ IncompressibleFlow.norm_fderiv_hessianKernel_le i j hz)
    (fun z ↦ IncompressibleFlow.hessianKernel_coordinateReflection i j 0 z)
    (fun z ↦ IncompressibleFlow.hessianKernel_coordinateReflection i j 1 z)
    (by fin_cases i <;> fin_cases j <;> norm_num) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)
    (fun y ↦ by simp only [F₁, hU0, hpar 0 y]; split_ifs <;> ring)
    (fun y ↦ by simp only [F₁, hU1, hpar 1 y]; split_ifs <;> ring)
    (hUc.mul hh.continuous) hR hF₁b hF₁s hx
  -- the gradient kernel term
  have hI₂ := abs_integral_kernel_mul_le_of_annulus (k := gradientKernel i) (F := F₂)
    (A := 1 / Real.pi) (q := 2) (σ₀ := if 0 = i then -1 else 1)
    (σ₁ := if 1 = i then -1 else 1) (ε₀ := -1) (ε₁ := -1)
    (fun z hz ↦ IncompressibleFlow.differentiableAt_gradientKernel i hz) (by positivity)
    (fun z hz ↦ IncompressibleFlow.norm_fderiv_gradientKernel_le i hz)
    (fun z ↦ IncompressibleFlow.gradientKernel_coordinateReflection 0 i z)
    (fun z ↦ IncompressibleFlow.gradientKernel_coordinateReflection 1 i z)
    (by fin_cases i <;> norm_num) (by norm_num) (by norm_num)
    (fun y ↦ by simp only [F₂, hU0, hpar2 0 y]; ring)
    (fun y ↦ by simp only [F₂, hU1, hpar2 1 y]; ring)
    (hUc.mul hdh) hR hF₂b hF₂s hx
  have hRne : R ≠ 0 := hR.ne'
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have e₁ : Real.pi⁻¹ * (2 * 2 ^ 3 * ‖x‖ * (Uₘ * (C₁ * R⁻¹) / R ^ 3 * (9 * Real.pi * R ^ 2))) =
      144 * C₁ * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
    field_simp
    ring
  have e₂ : 1 / Real.pi * 2 ^ 2 * ‖x‖ * (Uₘ * (C₂ * R⁻¹ ^ 2) / R ^ 2 * (9 * Real.pi * R ^ 2)) =
      36 * C₂ * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
    field_simp
    ring
  calc |Real.pi⁻¹ * (∫ y, hessianKernel i j (x - y) * F₁ y) -
        ∫ y, gradientKernel i (x - y) * F₂ y|
      ≤ Real.pi⁻¹ * |∫ y, hessianKernel i j (x - y) * F₁ y| +
          |∫ y, gradientKernel i (x - y) * F₂ y| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
    _ ≤ Real.pi⁻¹ * (2 * 2 ^ 3 * ‖x‖ * (Uₘ * (C₁ * R⁻¹) / R ^ 3 * (9 * Real.pi * R ^ 2))) +
          1 / Real.pi * 2 ^ 2 * ‖x‖ *
            (Uₘ * (C₂ * R⁻¹ ^ 2) / R ^ 2 * (9 * Real.pi * R ^ 2)) := by
        gcongr
    _ = (144 * C₁ + 36 * C₂) * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by rw [e₁, e₂]; ring

/-- The piece `u Δh` of the commutator source: `|∂ᵢG[u h](x)| ≤ 36 C₃ U_m |x| R⁻²` for
`|x| ≤ R/2`, when `h` is even in both coordinates, supported in `R ≤ |y| ≤ 2R` with
`|h| ≤ C₃/R²`, and the odd reflection of `u` is at most `U_m` there. -/
private theorem abs_partialDeriv_greenPotential_mul_le (i : Fin 2) {u h : ℝ^2 → ℝ}
    (hu : ContDiff ℝ 1 u) (hb : ∀ y : ℝ^2, y 1 = 0 → u y = 0)
    (hodd : ∀ y : ℝ^2, 0 ≤ y 1 → u (𝐑 0 y) = -u y)
    (hh : Continuous h) (hhc : HasCompactSupport h) (hpar : ∀ k y, h (𝐑 k y) = h y)
    {R Uₘ C₃ : ℝ} (hR : 0 < R) (hUm : 0 ≤ Uₘ)
    (hU : ∀ y, R ≤ ‖y‖ → ‖y‖ ≤ 2 * R → |PDE.Common.oddReflection 1 u y| ≤ Uₘ)
    (hh3 : ∀ y, |h y| ≤ C₃ * R⁻¹ ^ 2) (hsupp : ∀ y, ‖y‖ < R ∨ 2 * R < ‖y‖ → h y = 0)
    {x : ℝ^2} (hx : ‖x‖ ≤ R / 2) :
    |(∂[i] (halfSpaceGreenPotential fun y ↦ u y * h y)) x| ≤ 36 * C₃ * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
  have hpi := Real.pi_pos
  rw [partialDeriv_halfSpaceGreenPotential_mul i (hu.continuous.mul hh) hhc.mul_left
    (fun y ↦ hpar 1 y) x]
  set U := PDE.Common.oddReflection 1 u with hUdef
  have hUc : Continuous U := (PDE.Common.contDiff_one_oddReflection hu hb).continuous
  have hU0 : ∀ y, U (𝐑 0 y) = -U y := fun y ↦
    PDE.Common.oddReflection_coordinateReflection_of_ne (j := 0) (k := 1) (by decide) hodd y
  have hU1 : ∀ y, U (𝐑 1 y) = -U y := fun y ↦
    PDE.Common.oddReflection_coordinateReflection_self 1 hb y
  set F : ℝ^2 → ℝ := fun y ↦ U y * h y with hFdef
  have hC₃ : 0 ≤ C₃ * R⁻¹ ^ 2 := (abs_nonneg _).trans (hh3 0)
  have hFs : ∀ y, F y ≠ 0 → R ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R := fun y hy ↦ by
    by_contra hc
    rw [not_and_or, not_le, not_le] at hc
    exact hy (by simp [F, hsupp y hc])
  have hFb : ∀ y, |F y| ≤ Uₘ * (C₃ * R⁻¹ ^ 2) := fun y ↦ by
    by_cases hy : F y = 0
    · rw [hy, abs_zero]; positivity
    · obtain ⟨h1, h2⟩ := hFs y hy
      simp only [F, abs_mul]
      exact mul_le_mul (hU y h1 h2) (hh3 y) (abs_nonneg _) hUm
  have hI := abs_integral_kernel_mul_le_of_annulus (k := gradientKernel i) (F := F)
    (A := 1 / Real.pi) (q := 2) (σ₀ := if 0 = i then -1 else 1)
    (σ₁ := if 1 = i then -1 else 1) (ε₀ := -1) (ε₁ := -1)
    (fun z hz ↦ IncompressibleFlow.differentiableAt_gradientKernel i hz) (by positivity)
    (fun z hz ↦ IncompressibleFlow.norm_fderiv_gradientKernel_le i hz)
    (fun z ↦ IncompressibleFlow.gradientKernel_coordinateReflection 0 i z)
    (fun z ↦ IncompressibleFlow.gradientKernel_coordinateReflection 1 i z)
    (by fin_cases i <;> norm_num) (by norm_num) (by norm_num)
    (fun y ↦ by simp only [F, hU0, hpar 0 y]; ring)
    (fun y ↦ by simp only [F, hU1, hpar 1 y]; ring)
    (hUc.mul hh) hR hFb hFs hx
  have e : 1 / Real.pi * 2 ^ 2 * ‖x‖ * (Uₘ * (C₃ * R⁻¹ ^ 2) / R ^ 2 * (9 * Real.pi * R ^ 2)) =
      36 * C₃ * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
    field_simp
    ring
  exact hI.trans e.le

/-! ### The truncated stream -/

variable {c : ℝ}

/-- The radial cutoff `η(x) = S((36 - 64 C_l² |x|²)/11)` with the smooth transition `S`: `η = 1`
on `|x| ≤ 5/(8 C_l)` and `η = 0` on `|x| ≥ 3/(4 C_l)`. -/
private def innerCutoff (c : ℝ) (x : ℝ^2) : ℝ :=
  Real.smoothTransition ((36 - 64 * c ^ 2 * ‖x‖ ^ 2) / 11)

/-- The truncated weighted stream `u = φ† η`, equal to `φ†` on `|x| ≤ 5/(8 C_l)` and zero on
`|x| ≥ 3/(4 C_l)`, where `r > 0`. -/
private def truncatedStream (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  weightedStream c φ x * innerCutoff c x

private theorem contDiff_innerCutoff (c : ℝ) {k : ℕ∞} : ContDiff ℝ k (innerCutoff c) := by
  have h : ContDiff ℝ k fun x : ℝ^2 ↦ (36 - 64 * c ^ 2 * ‖x‖ ^ 2) / 11 :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 11
  exact Real.smoothTransition.contDiff.comp h

private theorem innerCutoff_eq_one (hc : 0 < c) {x : ℝ^2} (hx : ‖x‖ ≤ 5 / (8 * c)) :
    innerCutoff c x = 1 := by
  unfold innerCutoff
  apply Real.smoothTransition.one_of_one_le
  have h : c * ‖x‖ ≤ 5 / 8 := by
    have := mul_le_mul_of_nonneg_left hx hc.le
    rwa [show c * (5 / (8 * c)) = 5 / 8 by field_simp] at this
  have h0 : 0 ≤ c * ‖x‖ := by positivity
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

private theorem innerCutoff_eq_zero (hc : 0 < c) {x : ℝ^2} (hx : 3 / (4 * c) ≤ ‖x‖) :
    innerCutoff c x = 0 := by
  unfold innerCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have h : 3 / 4 ≤ c * ‖x‖ := by
    have := mul_le_mul_of_nonneg_left hx hc.le
    rwa [show c * (3 / (4 * c)) = 3 / 4 by field_simp] at this
  rw [div_nonpos_iff]
  right
  constructor
  · nlinarith
  · norm_num

private theorem innerCutoff_coordinateReflection (c : ℝ) (k : Fin 2) (x : ℝ^2) :
    innerCutoff c (𝐑 k x) = innerCutoff c x := by
  unfold innerCutoff
  rw [PDE.Common.norm_coordinateReflection]

/-- The truncated stream is `C²` on the plane. -/
private theorem contDiff_truncatedStream (hc : 0 < c) {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (truncatedStream c φ) := by
  have hlt : 3 / (4 * c) < 1 / c := by
    rw [div_lt_div_iff₀ (by positivity) hc]; linarith
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball
    (isClosed_closedBall (x := (0 : ℝ^2)) (ε := 3 / (4 * c))).isOpen_compl ?_
    ((contDiffOn_weightedStream hc hφ).mul (contDiff_innerCutoff c).contDiffOn) ?_
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : ‖x‖ < 1 / c
    · exact Or.inl (by simpa using hx)
    · refine Or.inr ?_
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      linarith [not_lt.mp hx]
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    simp [truncatedStream, innerCutoff_eq_zero hc hx.le]

/-- The truncated stream vanishes on the wall. -/
private theorem truncatedStream_boundary {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ) (y : ℝ^2)
    (hy : y 1 = 0) : truncatedStream c φ y = 0 := by
  simp [truncatedStream, weightedStream, hφ.boundary y (Or.inl hy)]

/-- The truncated stream is odd in `x` on the closed upper half-plane. -/
private theorem truncatedStream_coordinateReflection {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ)
    (y : ℝ^2) (hy : 0 ≤ y 1) : truncatedStream c φ (𝐑 0 y) = -truncatedStream c φ y := by
  unfold truncatedStream
  rw [weightedStream_coordinateReflection hφ hy, innerCutoff_coordinateReflection]
  ring

/-- Near the disc of radius `5/(8 C_l)` the truncated stream is `φ†`. -/
private theorem truncatedStream_eventuallyEq (hc : 0 < c) (φ : ℝ^2 → ℝ) {y : ℝ^2}
    (hy : ‖y‖ < 5 / (8 * c)) : truncatedStream c φ =ᶠ[𝓝 y] weightedStream c φ := by
  filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball (0 : ℝ^2) (5 / (8 * c)) by simpa using hy)]
    with z hz
  rw [truncatedStream, innerCutoff_eq_one hc (le_of_lt (by simpa using hz)), mul_one]

/-- `|log t| ≤ 3` on `[1/4, 1]`. -/
private theorem abs_log_le_three {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 1) : |Real.log t| ≤ 3 := by
  have ht : 0 < t := by linarith
  rw [abs_of_nonpos (Real.log_nonpos ht.le h2), ← Real.log_inv]
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  have h4 : t⁻¹ ≤ 4 := by rw [inv_le_comm₀ ht (by norm_num)]; linarith
  linarith

/-- The outer radius of the annulus of `χ₁`: `2 R₁ = 1/(2 C_l)`. -/
theorem two_mul_cutoffRadius_one (hc : 0 < c) : 2 * cutoffRadius c 1 = 1 / (2 * c) := by
  unfold cutoffRadius
  field_simp
  ring

/-- On the annulus `R₁ ≤ |y| ≤ 2R₁` the odd reflection of the truncated stream is at most
`192π M S^{2-β}` (Lemma 6.4 in weighted form, with `C_l |y| ∈ [1/4, 1/2]`). -/
private theorem abs_oddReflection_truncatedStream_le {S α β M : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hν : c * (1 + S) < (4 ^ 6)⁻¹) (hα : 0 ≤ α)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    {y : ℝ^2} (h1 : cutoffRadius c 1 ≤ ‖y‖) (h2 : ‖y‖ ≤ 2 * cutoffRadius c 1) :
    |PDE.Common.oddReflection 1 (truncatedStream c φ) y| ≤ 192 * Real.pi * M * S ^ (2 - β) := by
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hcS : c * S < (4 ^ 6)⁻¹ := by nlinarith
  have hR1 : c * cutoffRadius c 1 = 1 / 4 := by rw [mul_cutoffRadius hc.ne']; norm_num
  have h2R := two_mul_cutoffRadius_one hc
  -- reduce to a point of the closed upper half-plane with the same norm
  obtain ⟨z, hz0, hzn, hzy⟩ : ∃ z : ℝ^2, 0 ≤ z 1 ∧ ‖z‖ = ‖y‖ ∧
      |PDE.Common.oddReflection 1 (truncatedStream c φ) y| = |truncatedStream c φ z| := by
    rcases le_or_gt 0 (y 1) with hy | hy
    · exact ⟨y, hy, rfl, by rw [PDE.Common.oddReflection_of_nonneg 1 _ hy]⟩
    · refine ⟨𝐑 1 y, ?_, PDE.Common.norm_coordinateReflection 1 y, ?_⟩
      · rw [PDE.Common.coordinateReflection_apply_same]; linarith
      · rw [PDE.Common.oddReflection_of_neg 1 _ hy, abs_neg]
  rw [hzy]
  have hzc : ‖z‖ ≤ 1 / (2 * c) := by rw [hzn, ← h2R]; exact h2
  have hη : innerCutoff c z = 1 := innerCutoff_eq_one hc (hzc.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith))
  rw [truncatedStream, hη, mul_one]
  have hSR : 2 * S < ‖z‖ := by
    rw [hzn]
    have : 8 * (c * S) < 1 := by
      have : (4 : ℝ) ^ 6 = 4096 := by norm_num
      rw [this] at hcS; linarith
    have h1' : 1 / (4 * c) ≤ ‖y‖ := by
      have : cutoffRadius c 1 = 1 / (4 * c) := by unfold cutoffRadius; field_simp
      rwa [this] at h1
    have : 2 * S < 1 / (4 * c) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hfar := abs_weightedStream_le_far hS (by linarith : c * S < 1 / 4) hα hβ hβ1 hM hz0 hSR hzc
  have hlog : |Real.log (c * ‖z‖)| ≤ 3 := by
    apply abs_log_le_three
    · rw [hzn]; nlinarith
    · rw [hzn]
      have : c * ‖y‖ ≤ c * (2 * cutoffRadius c 1) := mul_le_mul_of_nonneg_left h2 hc.le
      nlinarith
  have hSp : 0 ≤ S ^ (2 - β) := Real.rpow_nonneg (by linarith) _
  calc |weightedStream c φ z| ≤ 48 * Real.pi * M * (1 + |Real.log (c * ‖z‖)|) * S ^ (2 - β) :=
        hfar
    _ ≤ 48 * Real.pi * M * (1 + 3) * S ^ (2 - β) := by gcongr
    _ = 192 * Real.pi * M * S ^ (2 - β) := by ring

/-! ### The commutator source through the truncated stream -/

/-- Since `u = φ†` near the support of `∇χ₁` and of `Δχ₁`,
`Z₁,₁ = 2 (∂₀u ∂₀χ₁ + ∂₁u ∂₁χ₁) + u Δχ₁`. -/
private theorem commutatorSource_one_eq (hc : 0 < c) (φ : ℝ^2 → ℝ) :
    commutatorSource c 1 φ = fun y ↦
      2 * ((∂[(0 : Fin 2)] (truncatedStream c φ)) y * (∂[(0 : Fin 2)] (localCutoff c 1)) y +
        (∂[(1 : Fin 2)] (truncatedStream c φ)) y * (∂[(1 : Fin 2)] (localCutoff c 1)) y) +
      truncatedStream c φ y * laplacian (localCutoff c 1) y := by
  funext y
  unfold commutatorSource
  rw [Fin.sum_univ_two]
  by_cases hy : ‖y‖ < 5 / (8 * c)
  · have h := truncatedStream_eventuallyEq hc φ hy
    rw [partialDeriv_congr_nhds 0 h, partialDeriv_congr_nhds 1 h, h.eq_of_nhds]
  · have hR := cutoffRadius_pos hc 1
    have hlt : 2 * cutoffRadius c 1 < ‖y‖ := by
      rw [two_mul_cutoffRadius_one hc]
      have : 1 / (2 * c) < 5 / (8 * c) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith [not_lt.mp hy]
    have h0 : (∂[(0 : Fin 2)] (localCutoff c 1)) y = 0 :=
      SobolevSpace.Approximation.partialDeriv_radialCutoff_eq_zero 0 hR (Or.inr hlt)
    have h1 : (∂[(1 : Fin 2)] (localCutoff c 1)) y = 0 :=
      SobolevSpace.Approximation.partialDeriv_radialCutoff_eq_zero 1 hR (Or.inr hlt)
    have hl : laplacian (localCutoff c 1) y = 0 :=
      SobolevSpace.Approximation.laplacian_radialCutoff_eq_zero hR (Or.inr hlt)
    rw [h0, h1, hl]
    ring

/-- The odd extension of `2 (a + b) + d` is `2 (A + B) + D` for the odd extensions `A, B, D`. -/
private theorem oddHalfSpaceExtension_two_mul_add_add (a b d : ℝ^2 → ℝ) (y : ℝ^2) :
    oddHalfSpaceExtension (fun z ↦ 2 * (a z + b z) + d z) y =
      2 * (oddHalfSpaceExtension a y + oddHalfSpaceExtension b y) +
        oddHalfSpaceExtension d y := by
  simp only [oddHalfSpaceExtension, Pi.sub_apply]
  by_cases hu : y ∈ HalfSpace.upper 2 <;> by_cases hl : y ∈ HalfSpace.lower 2 <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hu, hl, not_false_eq_true] <;> ring

/-- Linearity of the Green gradient for the decomposition of the commutator source. -/
private theorem partialDeriv_greenPotential_two_mul_add_add {a b d : ℝ^2 → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (hb : Continuous b) (hbc : HasCompactSupport b)
    (hd : Continuous d) (hdc : HasCompactSupport d) (i : Fin 2) (x : ℝ^2) :
    (∂[i] (halfSpaceGreenPotential fun z ↦ 2 * (a z + b z) + d z)) x =
      2 * ((∂[i] (halfSpaceGreenPotential a)) x + (∂[i] (halfSpaceGreenPotential b)) x) +
        (∂[i] (halfSpaceGreenPotential d)) x := by
  have hf : Continuous fun z ↦ 2 * (a z + b z) + d z := by fun_prop
  have hfc : HasCompactSupport fun z ↦ 2 * (a z + b z) + d z := by
    refine HasCompactSupport.intro (hac.union (hbc.union hdc)) fun z hz ↦ ?_
    simp only [mem_union, not_or] at hz
    rw [image_eq_zero_of_notMem_tsupport hz.1, image_eq_zero_of_notMem_tsupport hz.2.1,
      image_eq_zero_of_notMem_tsupport hz.2.2]
    ring
  rw [partialDeriv_halfSpaceGreenPotential_eq_integral hf hfc,
    partialDeriv_halfSpaceGreenPotential_eq_integral ha hac,
    partialDeriv_halfSpaceGreenPotential_eq_integral hb hbc,
    partialDeriv_halfSpaceGreenPotential_eq_integral hd hdc]
  have ia := integrable_gradientKernel_sub_mul_oddHalfSpaceExtension ha hac i x
  have ib := integrable_gradientKernel_sub_mul_oddHalfSpaceExtension hb hbc i x
  have id := integrable_gradientKernel_sub_mul_oddHalfSpaceExtension hd hdc i x
  simp_rw [oddHalfSpaceExtension_two_mul_add_add]
  have hint : Integrable fun y ↦ 2 * (gradientKernel i (x - y) * oddHalfSpaceExtension a y +
      gradientKernel i (x - y) * oddHalfSpaceExtension b y) := (ia.add ib).const_mul 2
  calc ∫ y, gradientKernel i (x - y) * (2 * (oddHalfSpaceExtension a y +
        oddHalfSpaceExtension b y) + oddHalfSpaceExtension d y)
      = ∫ y, (2 * (gradientKernel i (x - y) * oddHalfSpaceExtension a y +
          gradientKernel i (x - y) * oddHalfSpaceExtension b y) +
          gradientKernel i (x - y) * oddHalfSpaceExtension d y) := by
        congr 1; funext y; ring
    _ = _ := by rw [integral_add hint id, integral_const_mul, integral_add ia ib]

/-- **The commutator term (6.29).** For `|x| ≤ R₁/2`,
`|∇G[Z₁,₁](x)| ≤ K M C_l² S^{2-β} |x|`, with an absolute constant `K`, when
`|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper half-plane and `C_l (1 + S) < 4⁻⁶`.

The factor `C_l² S^{2-β}` is what makes this term absorbable in Proposition 6.6. Proof: the
source is written with the truncated stream `u = φ† η`; the pieces with `∇u` are integrated by
parts, the four images of each point are grouped, and `u` is bounded on the annulus by
Lemma 6.4. -/
theorem exists_norm_fderiv_greenPotential_commutatorSource_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃c S α β M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
      c * (1 + S) < (4 ^ 6)⁻¹ → 0 ≤ α → 0 < β → β < 1 →
      (∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) →
      ∀ x : ℝ^2, ‖x‖ ≤ cutoffRadius c 1 / 2 →
        ‖fderiv ℝ (halfSpaceGreenPotential (commutatorSource c 1 φ)) x‖ ≤
          K * M * c ^ 2 * S ^ (2 - β) * ‖x‖ := by
  obtain ⟨A₀, hA₀, hA₀b⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 0
  obtain ⟨A₁, hA₁, hA₁b⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 1
  obtain ⟨B₀, hB₀, hB₀b⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_partialDeriv_radialCutoff_le (n := 2) 0 0
  obtain ⟨B₁, hB₁, hB₁b⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_partialDeriv_radialCutoff_le (n := 2) 1 1
  obtain ⟨L, hL, hLb⟩ := SobolevSpace.Approximation.exists_abs_laplacian_radialCutoff_le (n := 2)
  set C₁ := A₀ + A₁
  set C₂ := B₀ + B₁
  refine ⟨2 * (576 * C₁ + 144 * C₂ + 36 * L) * (192 * Real.pi) * 16, by positivity, ?_⟩
  intro c S α β M ω φ hS hν hα hβ hβ1 hM x hx
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  set R := cutoffRadius c 1 with hRdef
  have hR : 0 < R := cutoffRadius_pos hc 1
  set Uₘ := 192 * Real.pi * M * S ^ (2 - β) with hUmdef
  have hUm : 0 ≤ Uₘ := by
    have : 0 ≤ S ^ (2 - β) := Real.rpow_nonneg (by linarith) _
    positivity
  have hU : ∀ y, R ≤ ‖y‖ → ‖y‖ ≤ 2 * R →
      |PDE.Common.oddReflection 1 (truncatedStream c φ) y| ≤ Uₘ := fun y h1 h2 ↦
    abs_oddReflection_truncatedStream_le hS hν hα hβ hβ1 hM h1 h2
  have hu : ContDiff ℝ 2 (truncatedStream c φ) := contDiff_truncatedStream hc hS.stream.contDiff
  have hu1 : ContDiff ℝ 1 (truncatedStream c φ) := hu.of_le (by norm_num)
  have hb := truncatedStream_boundary hS.stream
  have hodd := truncatedStream_coordinateReflection hS.stream
  have hχdef : localCutoff c 1 = SobolevSpace.Approximation.radialCutoff R := rfl
  have hχ3 : ContDiff ℝ 3 (localCutoff c 1) := contDiff_localCutoff c 1 3
  have hχ2 : ContDiff ℝ 2 (localCutoff c 1) := contDiff_localCutoff c 1 2
  have hχc : HasCompactSupport (localCutoff c 1) :=
    SobolevSpace.Approximation.radialCutoff_hasCompactSupport hR
  have heven : ∀ k y, localCutoff c 1 (𝐑 k y) = localCutoff c 1 y := fun k y ↦
    localCutoff_coordinateReflection c 1 k y
  have hpiece (i j : Fin 2) :
      |(∂[i] (halfSpaceGreenPotential fun y ↦
          (∂[j] (truncatedStream c φ)) y * (∂[j] (localCutoff c 1)) y)) x| ≤
        (144 * C₁ + 36 * C₂) * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
    refine abs_partialDeriv_greenPotential_partialDeriv_mul_le i j hu1 hb hodd
      (hχ3.partialDeriv j) (hχc.partialDeriv j)
      (fun k y ↦ partialDeriv_coordinateReflection_of_even (hχ3.of_le (by norm_num)) heven j k y)
      (fun k y ↦ partialDeriv_partialDeriv_coordinateReflection_of_even hχ2 heven j k y)
      hR hUm hU (fun y ↦ ?_) (fun y ↦ ?_) (fun y hy ↦ ?_) hx
    · rw [hχdef]
      fin_cases j
      · exact (hA₀b R hR y).trans (by gcongr; simp [C₁, hA₁])
      · exact (hA₁b R hR y).trans (by gcongr; simp [C₁, hA₀])
    · rw [hχdef]
      fin_cases j
      · exact (hB₀b R hR y).trans (by gcongr; simp [C₂, hB₁])
      · exact (hB₁b R hR y).trans (by gcongr; simp [C₂, hB₀])
    · rw [hχdef]
      exact ⟨SobolevSpace.Approximation.partialDeriv_radialCutoff_eq_zero j hR hy,
        SobolevSpace.Approximation.partialDeriv_partialDeriv_radialCutoff_eq_zero j j hR hy⟩
  have hlap (i : Fin 2) :
      |(∂[i] (halfSpaceGreenPotential fun y ↦
          truncatedStream c φ y * laplacian (localCutoff c 1) y)) x| ≤
        36 * L * Uₘ * ‖x‖ * R⁻¹ ^ 2 :=
    abs_partialDeriv_greenPotential_mul_le i hu1 hb hodd
      (hχ3.coordinate_laplacian (k := 1) (by norm_num)).continuous hχc.coordinate_laplacian
      (fun k y ↦ laplacian_coordinateReflection_of_even hχ2 heven k y) hR hUm hU
      (fun y ↦ by rw [hχdef]; exact hLb R hR y)
      (fun y hy ↦ by
        rw [hχdef]; exact SobolevSpace.Approximation.laplacian_radialCutoff_eq_zero hR hy) hx
  -- continuity and compact support of the three pieces
  have hP (j : Fin 2) : Continuous fun y ↦
      (∂[j] (truncatedStream c φ)) y * (∂[j] (localCutoff c 1)) y :=
    (hu.partialDeriv j (k := 1)).continuous.mul (hχ2.partialDeriv j (k := 1)).continuous
  have hPc (j : Fin 2) : HasCompactSupport fun y ↦
      (∂[j] (truncatedStream c φ)) y * (∂[j] (localCutoff c 1)) y :=
    (hχc.partialDeriv j).mul_left
  have hQ : Continuous fun y ↦ truncatedStream c φ y * laplacian (localCutoff c 1) y :=
    hu.continuous.mul (hχ3.coordinate_laplacian (k := 1) (by norm_num)).continuous
  have hQc : HasCompactSupport fun y ↦ truncatedStream c φ y * laplacian (localCutoff c 1) y :=
    hχc.coordinate_laplacian.mul_left
  have hcomp (i : Fin 2) :
      |(∂[i] (halfSpaceGreenPotential (commutatorSource c 1 φ))) x| ≤
        (576 * C₁ + 144 * C₂ + 36 * L) * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
    rw [commutatorSource_one_eq hc φ, partialDeriv_greenPotential_two_mul_add_add (hP 0) (hPc 0)
      (hP 1) (hPc 1) hQ hQc i x]
    have h0 := hpiece i 0
    have h1 := hpiece i 1
    have h2 := hlap i
    calc _ ≤ 2 * (|(∂[i] (halfSpaceGreenPotential fun y ↦
              (∂[(0 : Fin 2)] (truncatedStream c φ)) y * (∂[(0 : Fin 2)] (localCutoff c 1)) y))
                x| +
            |(∂[i] (halfSpaceGreenPotential fun y ↦
              (∂[(1 : Fin 2)] (truncatedStream c φ)) y * (∂[(1 : Fin 2)] (localCutoff c 1)) y))
                x|) +
            |(∂[i] (halfSpaceGreenPotential fun y ↦
              truncatedStream c φ y * laplacian (localCutoff c 1) y)) x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_two]
          gcongr
          exact abs_add_le _ _
      _ ≤ 2 * ((144 * C₁ + 36 * C₂) * Uₘ * ‖x‖ * R⁻¹ ^ 2 +
            (144 * C₁ + 36 * C₂) * Uₘ * ‖x‖ * R⁻¹ ^ 2) + 36 * L * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by
          gcongr
      _ = (576 * C₁ + 144 * C₂ + 36 * L) * Uₘ * ‖x‖ * R⁻¹ ^ 2 := by ring
  have hRinv : R⁻¹ = 4 * c := by rw [hRdef]; unfold cutoffRadius; rw [inv_inv, pow_one]
  calc ‖fderiv ℝ (halfSpaceGreenPotential (commutatorSource c 1 φ)) x‖
      ≤ |(∂[(0 : Fin 2)] (halfSpaceGreenPotential (commutatorSource c 1 φ))) x| +
        |(∂[(1 : Fin 2)] (halfSpaceGreenPotential (commutatorSource c 1 φ))) x| :=
        (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans_eq (Fin.sum_univ_two _)
    _ ≤ 2 * ((576 * C₁ + 144 * C₂ + 36 * L) * Uₘ * ‖x‖ * R⁻¹ ^ 2) := by
        linarith [hcomp 0, hcomp 1]
    _ = 2 * (576 * C₁ + 144 * C₂ + 36 * L) * (192 * Real.pi) * 16 * M * c ^ 2 *
          S ^ (2 - β) * ‖x‖ := by
        rw [hRinv, hUmdef]; ring

end Euler.BoundaryBlowup
