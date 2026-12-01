/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocitySize
public import PDE.Analysis.Calculus.HolderProduct
import PDE.Fluid.Incompressible.StreamVelocityNorm
import PDE.Analysis.Calculus.HolderInterpolation

/-!
# Weights of the localized sources and of the velocity near the wall

## Motivation

The estimates of the half-plane Biot-Savart law need Hölder data. Are the two sources of the
localized equation Hölder, with constants linear in the norms of the vorticity, and how does a
bound of the weighted stream become a bound of the derivative of the velocity? (step 1 of the
Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

The localized vorticity and the potential source are products of smooth compactly supported
weights with the datum and with the weighted stream:

```text
χ Ω† = (χ r^{3/2}) f,     p = (3/(4 r²) χ) ψ.
```

Hence, with constants depending only on the cutoffs and the Hölder exponent,

* `χ Ω†` is `α`-Hölder on the closed upper half-plane with constant `c (M + B)` when `f` is
  `α`-Hölder with constant `M` and bounded by `B` there;
* for a second cutoff `χ'` whose inner disc contains the support of `χ`, the gradient bound of
  the stream localized by `χ'` gives `|Dp| ≤ L B` on the closed upper half-plane, so `p` is
  Lipschitz and `α`-Hölder there with constants `L B` and `c B`. The Hölder constant of `p` does
  not contain the Hölder constant of `f`.

Since `u = r^{-1/2} ∇^⊥ψ + (2 r^{3/2})⁻¹ ψ e₀` with weights smooth on the unit disc, the
derivative of the velocity there is a combination of `D∇^⊥ψ`, `∇^⊥ψ`, `Dψ` and `ψ` with smooth
coefficients, and on the disc of radius `3/8` it is at most `C (|D∇^⊥ψ| + |∇^⊥ψ| + |ψ|)`.

## Main results

* `wallVorticityWeight`, `wallPotentialWeight`: the weights `χ r^{3/2}` and `3/(4 r²) χ`
  (definitions), with the product formulas `cutoffVorticity_eq_mul`, `wallPotential_eq_mul`,
  their smoothness and compact support, and `exists_bound_wallVorticityWeight`.
* `exists_abs_cutoffVorticity_sub_le`: the Hölder bound `c (M + B)` of `χ Ω†`, for **all**
  cutoffs, `α ∈ (0, 1]` and data bounded by `B` and `α`-Hölder with constant `M`.
* `exists_norm_fderiv_wallPotential_le`, `exists_abs_wallPotential_sub_le`,
  `exists_abs_wallPotential_sub_le_rpow`: `|Dp| ≤ L B`, and `p` is Lipschitz and `α`-Hölder with
  constants `L B` and `c B`, for **all** pairs of nested cutoffs and all cell streams of
  continuous data bounded by `B`.
* `wallVelocityWeight`, `wallStreamWeight`: the weights `r^{-1/2}` and `(2 r^{3/2})⁻¹`
  (definitions), smooth on the unit disc (`contDiffOn_wallVelocityWeight`,
  `contDiffOn_wallStreamWeight`), bounded and Lipschitz with their derivatives on the disc of
  radius `3/8` (`exists_lipschitz_wallVelocityWeight`, `exists_lipschitz_wallStreamWeight`).
* `fderiv_rescaledVelocity_eq`: the formula for `Du` on the unit disc (**all** `C²` streams).
* `exists_norm_fderiv_rescaledVelocity_le`: `|Du| ≤ C (|D∇^⊥ψ| + |∇^⊥ψ| + |ψ|)` on the disc of
  radius `3/8` (**all** `C²` streams).

## Relations

The gradient bound of the localized stream and the bounds of `ψ` and `p` are
`norm_planarStreamVelocity_weightedStream_le`, `abs_weightedStream_le` and
`abs_wallPotential_le` (`NearWallVelocityStream.lean`). The formula for `u` is
`rescaledVelocity_eq_weightedStream` (`NearWallVelocitySize.lean`).

`NearWallVelocityKato.lean`, `NearWallVelocityHolder.lean`, `NearWallVelocityLogLipschitz.lean`
and `NearWallVelocityExterior.lean` feed the Hölder bounds of the sources into the estimates of
the half-plane law and use the formula for `Du`. `NearWallVelocityHigherData.lean` uses the
product formulas at higher order, and `NearWallVelocityHigher.lean` the two velocity weights.
The files `CellStreamLower.lean`, `CellStreamLowerWeights.lean` and `CellStreamLowerHolder.lean`
use `wallVorticityWeight` for the source of their Green potential.

## What stays open

The constants `c`, `L` and `C` are not computed. Nothing else in this module.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology

open PDE.Analysis (convex_closedUpperHalfPlane)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {χ χ' : ℝ^2 → ℝ} {a b a' b' : ℝ}

/-! ### Bounds of smooth weights -/

private theorem exists_bound_of_hasCompactSupport {w : ℝ^2 → ℝ} (hw : ContDiff ℝ 1 w)
    (hc : HasCompactSupport w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |w y| ≤ C ∧ ‖fderiv ℝ w y‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hw.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁, hC₁⟩ := (hw.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  refine ⟨max (max C₀ C₁) 0, le_max_right _ _, fun y ↦ ⟨?_, ?_⟩⟩
  · have := hC₀ y
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hC₁ y).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem exists_bound_on_ball {w : ℝ^2 → ℝ} {ρ : ℝ}
    (hw : ContDiffOn ℝ 1 w (ball (0 : ℝ^2) (1 / 1))) (hρ : ρ < 1 / 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ^2, ‖y‖ ≤ ρ → |w y| ≤ C ∧ ‖fderiv ℝ w y‖ ≤ C := by
  have hK : IsCompact (closedBall (0 : ℝ^2) ρ) := isCompact_closedBall _ _
  have hKU : closedBall (0 : ℝ^2) ρ ⊆ ball 0 (1 / 1) := closedBall_subset_ball hρ
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hw.continuousOn.mono hKU)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((hw.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hKU)
  refine ⟨max (max C₀ C₁) 0, le_max_right _ _, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have := hC₀ y (by simpa using hy)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hC₁ y (by simpa using hy)).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem exists_lipschitz_on_ball {w : ℝ^2 → ℝ} {ρ : ℝ}
    (hw : ContDiffOn ℝ 2 w (ball (0 : ℝ^2) (1 / 1))) (hρ : ρ < 1 / 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : ℝ^2, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
      |w y| ≤ C ∧ ‖fderiv ℝ w y‖ ≤ C ∧ |w y - w z| ≤ C * ‖y - z‖ ∧
        ‖fderiv ℝ w y - fderiv ℝ w z‖ ≤ C * ‖y - z‖ := by
  have hK : IsCompact (closedBall (0 : ℝ^2) ρ) := isCompact_closedBall _ _
  have hKU : closedBall (0 : ℝ^2) ρ ⊆ ball 0 (1 / 1) := closedBall_subset_ball hρ
  have hDw : ContDiffOn ℝ 1 (fderiv ℝ w) (ball (0 : ℝ^2) (1 / 1)) :=
    hw.fderiv_of_isOpen isOpen_ball (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hw.continuousOn.mono hKU)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hDw.continuousOn.mono hKU)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((hDw.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hKU)
  set C := max (max C₀ C₁) (max C₂ 0)
  have h0 : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 0 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hconv : Convex ℝ (closedBall (0 : ℝ^2) ρ) := convex_closedBall _ _
  have hdw : ∀ y ∈ closedBall (0 : ℝ^2) ρ, DifferentiableAt ℝ w y := fun y hy ↦
    (hw.contDiffAt (isOpen_ball.mem_nhds (hKU hy))).differentiableAt (by norm_num)
  have hdDw : ∀ y ∈ closedBall (0 : ℝ^2) ρ, DifferentiableAt ℝ (fderiv ℝ w) y := fun y hy ↦
    (hDw.contDiffAt (isOpen_ball.mem_nhds (hKU hy))).differentiableAt one_ne_zero
  refine ⟨C, hC, fun y z hy hz ↦ ?_⟩
  have hy' : y ∈ closedBall (0 : ℝ^2) ρ := by simpa using hy
  have hz' : z ∈ closedBall (0 : ℝ^2) ρ := by simpa using hz
  refine ⟨?_, (hC₁ y hy').trans h1, ?_, ?_⟩
  · have := hC₀ y hy'
    rw [Real.norm_eq_abs] at this
    exact this.trans h0
  · have := hconv.norm_image_sub_le_of_norm_fderiv_le hdw (fun x hx ↦ (hC₁ x hx).trans h1) hz'
      hy'
    rwa [Real.norm_eq_abs] at this
  · exact hconv.norm_image_sub_le_of_norm_fderiv_le hdDw (fun x hx ↦ (hC₂ x hx).trans h2) hz'
      hy'

private theorem abs_sub_le_of_norm_fderiv_le {w : ℝ^2 → ℝ} (hw : Differentiable ℝ w) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ w y‖ ≤ C) (y z : ℝ^2) : |w y - w z| ≤ C * ‖y - z‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hw x) (fun x _ ↦ hC x)
    (mem_univ z) (mem_univ y)
  rwa [Real.norm_eq_abs] at this

/-! ### The vorticity weight -/

/-- The weight `χ r^{3/2}` of the localized vorticity. -/
def wallVorticityWeight (χ : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  χ y * (radius 1 y * integratingFactor 1 y)

/-- `χ Ω† = (χ r^{3/2}) f`. -/
theorem cutoffVorticity_eq_mul (χ f : ℝ^2 → ℝ) (y : ℝ^2) :
    χ y * weightedVorticity 1 f y = wallVorticityWeight χ y * f y := by
  unfold wallVorticityWeight weightedVorticity
  ring

private theorem contDiff_radius_one {k : WithTop ℕ∞} : ContDiff ℝ k (radius 1) := by
  unfold radius
  exact contDiff_const.sub (contDiff_const.mul
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)

/-- The vorticity weight is smooth. -/
theorem contDiff_wallVorticityWeight (hχ : IsWallCutoff χ a b) :
    ContDiff ℝ (⊤ : ℕ∞) (wallVorticityWeight χ) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball isClosed_closedBall.isOpen_compl
    (ball_one_union_compl_closedBall hχ.lt_one) ?_ ?_
  · exact hχ.contDiff.contDiffOn.mul
      (contDiff_radius_one.contDiffOn.mul (contDiffOn_integratingFactor one_pos))
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    simp [wallVorticityWeight, hχ.eq_zero x hx.le]

/-- The vorticity weight has compact support. -/
theorem hasCompactSupport_wallVorticityWeight (hχ : IsWallCutoff χ a b) :
    HasCompactSupport (wallVorticityWeight χ) :=
  hχ.hasCompactSupport.mul_right

/-- The vorticity weight and its derivative are bounded. -/
theorem exists_bound_wallVorticityWeight (hχ : IsWallCutoff χ a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |wallVorticityWeight χ y| ≤ C ∧
      ‖fderiv ℝ (wallVorticityWeight χ) y‖ ≤ C :=
  exists_bound_of_hasCompactSupport ((contDiff_wallVorticityWeight hχ).of_le (by simp))
    (hasCompactSupport_wallVorticityWeight hχ)

/-! ### The potential weight -/

/-- The weight `3/(4 r²) χ` of the potential source. -/
def wallPotentialWeight (χ : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  3 / 4 / radius 1 y ^ 2 * χ y

/-- `p = (3/(4 r²) χ) ψ`. -/
theorem wallPotential_eq_mul (χ φ : ℝ^2 → ℝ) (y : ℝ^2) :
    wallPotential χ φ y = wallPotentialWeight χ y * weightedStream 1 φ y := by
  unfold wallPotential wallPotentialWeight
  ring

/-- The potential weight is smooth. -/
theorem contDiff_wallPotentialWeight (hχ : IsWallCutoff χ a b) :
    ContDiff ℝ (⊤ : ℕ∞) (wallPotentialWeight χ) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball isClosed_closedBall.isOpen_compl
    (ball_one_union_compl_closedBall hχ.lt_one) ?_ ?_
  · have hr := contDiffOn_inv_radius_sq (c := 1) one_pos (k := (⊤ : ℕ∞))
    refine ContDiffOn.congr ((contDiffOn_const.mul hr).mul hχ.contDiff.contDiffOn)
      (f := fun x ↦ 3 / 4 * (1 ^ 2 / radius 1 x ^ 2) * χ x) ?_
    intro x _
    unfold wallPotentialWeight
    ring
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    simp [wallPotentialWeight, hχ.eq_zero x hx.le]

/-- The potential weight has compact support. -/
theorem hasCompactSupport_wallPotentialWeight (hχ : IsWallCutoff χ a b) :
    HasCompactSupport (wallPotentialWeight χ) :=
  hχ.hasCompactSupport.mul_left

/-! ### Hölder bound of the localized vorticity -/

/-- **Hölder bound of the localized vorticity**: for `f` bounded by `B` and `α`-Hölder with
constant `M` on the closed upper half-plane, `χ Ω†` is `α`-Hölder there with constant
`c (M + B)`. -/
theorem exists_abs_cutoffVorticity_sub_le (hχ : IsWallCutoff χ a b) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {f : ℝ^2 → ℝ} {M B : ℝ}, 0 ≤ M → (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        |χ y * weightedVorticity 1 f y - χ z * weightedVorticity 1 f z| ≤
          c * (M + B) * ‖y - z‖ ^ α := by
  have hw := contDiff_wallVorticityWeight hχ
  obtain ⟨C, hC, hCw⟩ := exists_bound_of_hasCompactSupport (hw.of_le (by simp))
    (hasCompactSupport_wallVorticityWeight hχ)
  refine ⟨3 * C, by positivity, ?_⟩
  intro f M B hM hB hf y z hy hz
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  have hlip : ∀ y ∈ H̄, ∀ z ∈ H̄,
      ‖wallVorticityWeight χ y - wallVorticityWeight χ z‖ ≤ C * ‖y - z‖ := fun y _ z _ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_sub_le_of_norm_fderiv_le (hw.differentiable (by simp)) (fun y ↦ (hCw y).2) y z
  have hh : ∀ y ∈ H̄, ∀ z ∈ H̄,
      |wallVorticityWeight χ y - wallVorticityWeight χ z| ≤ (C + 2 * C) * ‖y - z‖ ^ α :=
    fun y hy z hz ↦ by
      have h := PDE.Analysis.norm_sub_le_max_mul_rpow (S := H̄) (f := wallVorticityWeight χ)
        (fun y hy z hz ↦ by rw [dist_eq_norm]; exact hlip y hy z hz)
        (fun y _ ↦ by rw [Real.norm_eq_abs]; exact (hCw y).1) hα.le hα1 hy hz
      rw [Real.norm_eq_abs, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg hC (by positivity))
        (by positivity))
  have h := PDE.Analysis.norm_smul_sub_smul_le (S := H̄) (F := f) (fun y _ ↦ (hCw y).1)
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hB y hy) hh
    (fun y hy z hz ↦ by rw [Real.norm_eq_abs]; exact hf y z hy hz) hy hz
  rw [cutoffVorticity_eq_mul, cutoffVorticity_eq_mul]
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
  nlinarith

/-! ### The potential source -/

/-- **The gradient of the potential source**: for a second cutoff `χ'` whose inner disc
contains the support of `χ`, `|Dp| ≤ L B` on the closed upper half-plane. -/
theorem exists_norm_fderiv_wallPotential_le (hχ : IsWallCutoff χ a b)
    (hχ' : IsWallCutoff χ' a' b') (hba : b < a') :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, Continuous f →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ y : ℝ^2, 0 ≤ y 1 → ‖fderiv ℝ (wallPotential χ φ) y‖ ≤ L * B := by
  have hw := contDiff_wallPotentialWeight hχ
  obtain ⟨C, hC, hCw⟩ := exists_bound_of_hasCompactSupport (hw.of_le (by simp))
    (hasCompactSupport_wallPotentialWeight hχ)
  set K := wallSourceConst b' + 4 * (wallSourceConst b' + 1 / 4) / (a' - b)
  have hK : 0 ≤ K := by
    have := wallSourceConst_nonneg b'
    have : 0 < a' - b := by linarith
    positivity
  refine ⟨C * (1 / 4 + K), by positivity, ?_⟩
  intro f φ B hf hB hφ y hy
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  by_cases hyb : ‖y‖ ≤ b
  · have hy1 : ‖y‖ < 1 / 1 := by linarith [hχ.lt_one]
    have hψd : DifferentiableAt ℝ (weightedStream 1 φ) y :=
      (contDiffAt_weightedStream one_pos hφ.contDiff hy1).differentiableAt (by norm_num)
    have hwd : DifferentiableAt ℝ (wallPotentialWeight χ) y := hw.differentiable (by simp) y
    have hfun : wallPotential χ φ = fun z ↦ wallPotentialWeight χ z * weightedStream 1 φ z :=
      funext (wallPotential_eq_mul χ φ)
    rw [hfun, fderiv_fun_mul hwd hψd]
    have hP := norm_planarStreamVelocity_weightedStream_le hχ' hφ hf hB hba hy hyb
    rw [norm_planarStreamVelocity_eq] at hP
    have hψ := abs_weightedStream_le hφ hB hy (by linarith [hχ.lt_one])
    obtain ⟨hw0, hw1⟩ := hCw y
    calc _ ≤ ‖wallPotentialWeight χ y • fderiv ℝ (weightedStream 1 φ) y‖ +
          ‖weightedStream 1 φ y • fderiv ℝ (wallPotentialWeight χ) y‖ := norm_add_le _ _
      _ ≤ C * (K * B) + B / 4 * C := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul hw0 hP (norm_nonneg _) hC)
          (mul_le_mul hψ hw1 (norm_nonneg _) (by positivity))
      _ = C * (1 / 4 + K) * B := by ring
  · have hzero : wallPotential χ φ =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hyb)]
        with z hz
      exact wallPotential_eq_zero hχ φ hz.le
    rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity

/-- **The potential source is Lipschitz** on the closed upper half-plane with constant `L B`. -/
theorem exists_abs_wallPotential_sub_le (hχ : IsWallCutoff χ a b)
    (hχ' : IsWallCutoff χ' a' b') (hba : b < a') :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, Continuous f →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        |wallPotential χ φ y - wallPotential χ φ z| ≤ L * B * ‖y - z‖ := by
  obtain ⟨L, hL, hDL⟩ := exists_norm_fderiv_wallPotential_le hχ hχ' hba
  refine ⟨L, hL, ?_⟩
  intro f φ B hf hB hφ y z hy hz
  have h := convex_closedUpperHalfPlane.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (contDiff_wallPotential hχ hφ.contDiff).differentiable (by norm_num) x)
    (fun x hx ↦ hDL hf hB hφ x hx) hz hy
  rwa [Real.norm_eq_abs] at h

/-- **Hölder bound of the potential source**: `p` is `α`-Hölder on the closed upper
half-plane with constant `c B`. The constant has `B` only, so the Hölder constant of the datum
does not enter the bounds of this source. Proof: `p` is bounded by `3B/(16 (1 - b)²)` and
Lipschitz with constant `L B`, and a bounded Lipschitz function is `α`-Hölder. -/
theorem exists_abs_wallPotential_sub_le_rpow (hχ : IsWallCutoff χ a b)
    (hχ' : IsWallCutoff χ' a' b') (hba : b < a') {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, Continuous f →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        |wallPotential χ φ y - wallPotential χ φ z| ≤ c * B * ‖y - z‖ ^ α := by
  obtain ⟨L, hL, hLip⟩ := exists_abs_wallPotential_sub_le hχ hχ' hba
  refine ⟨L + 2 * (3 / (16 * (1 - b) ^ 2)), by positivity, ?_⟩
  intro f φ B hf hB hφ y z hy hz
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  have h := PDE.Analysis.norm_sub_le_max_mul_rpow (S := H̄) (f := wallPotential χ φ)
    (L := L * B) (M := 3 / (16 * (1 - b) ^ 2) * B)
    (fun y hy z hz ↦ by
      rw [Real.norm_eq_abs, dist_eq_norm]; exact hLip hf hB hφ y z hy hz)
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact abs_wallPotential_le hχ hφ hB hy)
    hα.le hα1 hy hz
  rw [Real.norm_eq_abs, dist_eq_norm] at h
  exact (h.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg (by positivity)
    (by positivity)) (by positivity))).trans_eq (by ring)

/-! ### The derivative of the velocity -/

/-- The weight `r^{-1/2}` of the velocity of the weighted stream in the velocity. -/
def wallVelocityWeight (y : ℝ^2) : ℝ := (integratingFactor 1 y)⁻¹

/-- The weight `(2 r^{3/2})⁻¹` of the weighted stream in the velocity. -/
def wallStreamWeight (y : ℝ^2) : ℝ := (2 * integratingFactor 1 y ^ 3)⁻¹

private theorem integratingFactor_ne_zero {y : ℝ^2} (hy : y ∈ ball (0 : ℝ^2) (1 / 1)) :
    integratingFactor 1 y ≠ 0 :=
  (Real.sqrt_pos.mpr (radius_pos_of_norm_lt one_pos (by simpa using hy))).ne'

/-- The velocity weight is smooth on the unit disc. -/
theorem contDiffOn_wallVelocityWeight {k : WithTop ℕ∞} :
    ContDiffOn ℝ k wallVelocityWeight (ball (0 : ℝ^2) (1 / 1)) :=
  (contDiffOn_integratingFactor one_pos).inv fun _ hy ↦ integratingFactor_ne_zero hy

/-- The stream weight is smooth on the unit disc. -/
theorem contDiffOn_wallStreamWeight {k : WithTop ℕ∞} :
    ContDiffOn ℝ k wallStreamWeight (ball (0 : ℝ^2) (1 / 1)) :=
  (contDiffOn_const.mul ((contDiffOn_integratingFactor one_pos).pow 3)).inv fun y hy ↦ by
    have := integratingFactor_ne_zero hy
    positivity

/-- The velocity weight and its derivative are bounded and Lipschitz on the disc of
radius `3/8`. -/
theorem exists_lipschitz_wallVelocityWeight :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : ℝ^2, ‖y‖ ≤ 3 / 8 → ‖z‖ ≤ 3 / 8 →
      |wallVelocityWeight y| ≤ C ∧ ‖fderiv ℝ wallVelocityWeight y‖ ≤ C ∧
        |wallVelocityWeight y - wallVelocityWeight z| ≤ C * ‖y - z‖ ∧
        ‖fderiv ℝ wallVelocityWeight y - fderiv ℝ wallVelocityWeight z‖ ≤ C * ‖y - z‖ :=
  exists_lipschitz_on_ball contDiffOn_wallVelocityWeight (by norm_num)

/-- The stream weight and its derivative are bounded and Lipschitz on the disc of
radius `3/8`. -/
theorem exists_lipschitz_wallStreamWeight :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : ℝ^2, ‖y‖ ≤ 3 / 8 → ‖z‖ ≤ 3 / 8 →
      |wallStreamWeight y| ≤ C ∧ ‖fderiv ℝ wallStreamWeight y‖ ≤ C ∧
        |wallStreamWeight y - wallStreamWeight z| ≤ C * ‖y - z‖ ∧
        ‖fderiv ℝ wallStreamWeight y - fderiv ℝ wallStreamWeight z‖ ≤ C * ‖y - z‖ :=
  exists_lipschitz_on_ball contDiffOn_wallStreamWeight (by norm_num)

/-- **The derivative of the velocity** on the unit disc:
`Du = r^{-1/2} D∇^⊥ψ + D(r^{-1/2}) ⊗ ∇^⊥ψ + D((2 r^{3/2})⁻¹ ψ) ⊗ e₀`. -/
theorem fderiv_rescaledVelocity_eq {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < 1 / 1) :
    fderiv ℝ (rescaledVelocity 1 φ) x =
      wallVelocityWeight x • fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x +
        (fderiv ℝ wallVelocityWeight x).smulRight (planarStreamVelocity (weightedStream 1 φ) x) +
        (wallStreamWeight x • fderiv ℝ (weightedStream 1 φ) x +
          weightedStream 1 φ x • fderiv ℝ wallStreamWeight x).smulRight
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have hU : ball (0 : ℝ^2) (1 / 1) ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa using hx)
  set ψ := weightedStream 1 φ
  set P := planarStreamVelocity ψ
  have hψ : ContDiffAt ℝ 2 ψ x := contDiffAt_weightedStream one_pos hφ hx
  have hP : DifferentiableAt ℝ P x :=
    (contDiffAt_planarStreamVelocity (n := 1) (hψ.of_le (by norm_num))).differentiableAt
      one_ne_zero
  have hwd : DifferentiableAt ℝ wallVelocityWeight x :=
    ((contDiffOn_wallVelocityWeight (k := 1)).contDiffAt hU).differentiableAt one_ne_zero
  have hw₃d : DifferentiableAt ℝ wallStreamWeight x :=
    ((contDiffOn_wallStreamWeight (k := 1)).contDiffAt hU).differentiableAt one_ne_zero
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have heq : rescaledVelocity 1 φ =ᶠ[𝓝 x] fun y ↦ wallVelocityWeight y • P y +
      (wallStreamWeight y * ψ y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    filter_upwards [hU] with y hy
    exact rescaledVelocity_eq_weightedStream hφ (radius_pos_of_norm_lt one_pos (by simpa using hy))
  have hd1 : DifferentiableAt ℝ (fun y ↦ wallVelocityWeight y • P y) x := hwd.smul hP
  have hd3 : DifferentiableAt ℝ (fun y ↦ wallStreamWeight y * ψ y) x := hw₃d.mul hψd
  have hd2 : DifferentiableAt ℝ (fun y ↦ (wallStreamWeight y * ψ y) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := hd3.smul_const _
  rw [heq.fderiv_eq, fderiv_fun_add hd1 hd2, fderiv_fun_smul hwd hP, fderiv_smul_const hd3,
    fderiv_fun_mul hw₃d hψd]

/-- **The derivative of the velocity** on the disc of radius `3/8` is at most
`C (|D∇^⊥ψ| + |∇^⊥ψ| + |ψ|)`, for every `C²` stream `φ`. It reduces the Kato bounds of the
velocity to bounds of the weighted stream. Proof: the formula for `Du`, the bounds of the two
weights and of their derivatives on the disc, and `|Dψ| = |∇^⊥ψ|`. -/
theorem exists_norm_fderiv_rescaledVelocity_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {φ : ℝ^2 → ℝ}, ContDiff ℝ 2 φ → ∀ x : ℝ^2, ‖x‖ ≤ 3 / 8 →
      ‖fderiv ℝ (rescaledVelocity 1 φ) x‖ ≤
        C * (‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ +
          ‖planarStreamVelocity (weightedStream 1 φ) x‖ + |weightedStream 1 φ x|) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_on_ball (contDiffOn_wallVelocityWeight (k := 1))
    (by norm_num : (3 / 8 : ℝ) < 1 / 1)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_bound_on_ball (contDiffOn_wallStreamWeight (k := 1))
    (by norm_num : (3 / 8 : ℝ) < 1 / 1)
  refine ⟨2 * (C₁ + C₃), by positivity, ?_⟩
  intro φ hφ x hx
  set ψ := weightedStream 1 φ
  set P := planarStreamVelocity ψ
  rw [fderiv_rescaledVelocity_eq hφ (by linarith)]
  obtain ⟨hw0, hw1⟩ := h₁ x hx
  obtain ⟨hw30, hw31⟩ := h₃ x hx
  have hDψ : ‖fderiv ℝ ψ x‖ = ‖P x‖ := (norm_planarStreamVelocity_eq ψ x).symm
  have e1 : ‖wallVelocityWeight x • fderiv ℝ P x +
      (fderiv ℝ wallVelocityWeight x).smulRight (P x)‖ ≤
        C₁ * ‖fderiv ℝ P x‖ + C₁ * ‖P x‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hw0 (norm_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
  have e2 : ‖(wallStreamWeight x • fderiv ℝ ψ x + ψ x • fderiv ℝ wallStreamWeight x).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ≤ C₃ * ‖P x‖ + |ψ x| * C₃ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, hDψ]
      exact mul_le_mul_of_nonneg_right hw30 (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hw31 (abs_nonneg _)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (C₁ * ‖fderiv ℝ P x‖ + C₁ * ‖P x‖) + (C₃ * ‖P x‖ + |ψ x| * C₃) := add_le_add e1 e2
    _ ≤ 2 * (C₁ + C₃) * (‖fderiv ℝ P x‖ + ‖P x‖ + |ψ x|) := by
      nlinarith [norm_nonneg (fderiv ℝ P x), norm_nonneg (P x), abs_nonneg (ψ x)]

end Euler.BoundaryBlowup
