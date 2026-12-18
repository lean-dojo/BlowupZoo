/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainPairingBounds
import PDE.Analysis.Integration.QuadrantDivergence
import PDE.FDeriv.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The transport term of a strain pairing, by parts

## Motivation

How large is the strain pairing of a transport term `V·∇g` when the velocity `V` is small but
only the size of `g`, not of `∇g`, is controlled? This module bounds it by `ε` times the bound
of `g` for a velocity that is `ε`-small relative to the axes. No module of the Boussinesq
theorem uses it: it serves the comparison of the 3D and the planar velocities for 3D Euler
(step 4 of the Euler outline, the bootstrap; question `bb-euler`).

## The idea

A strain pairing `⟨V·∇g, q f_*⟩` of a transport term cannot be bounded from the size of `∇g`
alone. Integrating by parts over the quadrant moves the derivative to the kernel:
`⟨V·∇g, q f_*⟩ = -∫ g div(q f_* V)`. When `|Vₖ(y)| ≤ ε yₖ` and `|∂ⱼVₖ| ≤ ε`, the divergence is at
most `2 ε (C_f + M R + 1) |y|⁻²`, with `|∇f_*| ≤ C_f |y|⁻³` and `∇q` bounded by `M` and vanishing
beyond `R`; the velocity need not be divergence free. For `g` below the envelope of the energy,
`|g| ≤ M e`, the pairing is then at most `C ε M` (Chen and Hou, Part I, (5.69) and
Section 6.4.9, where the velocity is the difference of the 3D and the planar velocities).

The bound `|Vₖ| ≤ ε yₖ` removes the boundary terms on both axes and at the corner, and the support
of `g` the terms at infinity. The velocity is used only on a disc `|y| < R` beyond the support of
`g`; a cutoff equal to `1` near the support makes it a `C¹` field on the whole quadrant.

## Main results

* `abs_divergence_strainKernel_smul_le`: the pointwise bound of `div(q f_* V)` (all weights `q`
  with a bounded derivative of bounded support, all velocities with the two bounds at the
  point).
* `exists_abs_strainPairing_fderiv_le`: the integrability of the pairing integrand and the bound
  `|⟨∇g·V, q f_*⟩| ≤ C ε M`, with `C` depending only on `q` (all weights of the strain pairings,
  all `g` of bounded support below the envelope, all such velocities; `C` is not computed).

## Relations

The weights `IsStrainWeight` and the bound of `∇f_*` are from
`Stability/StrainIntegrability.lean`, the envelope `strainEnvelope` and its integral from
`Stability/StrainPairingBounds.lean`, and the pairing from `Stability/StrainPairing.lean`. The
integration by parts on the quadrant is of PDEAtlas
(`PDE/Analysis/Integration/QuadrantDivergence.lean`).

`EulerBlowup/Boundary/Stability/StrainForcingComparison.lean` uses
`exists_abs_strainPairing_fderiv_le`. No other module uses this module.

## What stays open

The bounds of the velocity relative to the axes and of `g` by the envelope are hypotheses. The
constant `C` exists and is not computed.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm norm_le_abs_add_abs_fin_two)
namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter Metric PDE
open scoped Topology

set_option linter.missingDocs true

/-- **The divergence of `q f_* V`** at a point `y` of the quadrant where `V` is differentiable,
`|Vₖ(y)| ≤ ε yₖ` and `|∂ₖVₖ(y)| ≤ ε`: for a weight `q` with `|q| ≤ 1` whose derivative is at most
`M` on the quadrant and vanishes there beyond `R`, and `‖D f_*‖ ≤ C_f |y|⁻³`,
`|div(q f_* V)(y)| ≤ 2 ε (C_f + M R + 1) |y|⁻²`. -/
theorem abs_divergence_strainKernel_smul_le {q : ℝ^2 → ℝ} (hq1 : ∀ y, |q y| ≤ 1)
    (hqd : Differentiable ℝ q) {Cf M R ε : ℝ}
    (hCf : ∀ y : ℝ^2, y ≠ 0 → ‖fderiv ℝ strainKernel y‖ ≤ Cf / ‖y‖ ^ 3)
    (hMR : ∀ y ∈ quadrant, ‖fderiv ℝ q y‖ ≤ M ∧ (R < ‖y‖ → fderiv ℝ q y = 0))
    (hR0 : 0 ≤ R) (hε : 0 ≤ ε) {V : ℝ^2 → ℝ^2} {y : ℝ^2} (hy : y ∈ quadrant)
    (hV : DifferentiableAt ℝ V y) (hVk : ∀ k, |V y k| ≤ ε * y k)
    (hdV : ∀ k : Fin 2, |(∂[k] fun z ↦ V z k) y| ≤ ε) :
    |divergence (fun z ↦ (q z * strainKernel z) • V z) y| ≤
      2 * ε * (Cf + M * R + 1) * (‖y‖ ^ 2)⁻¹ := by
  have hy0 : y ≠ 0 := ne_zero_of_mem_quadrant hy
  have ht : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨hqM, hqR⟩ := hMR y hy
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hqM
  have hdk : DifferentiableAt ℝ strainKernel y :=
    (contDiffOn_strainKernel (n := 1)).differentiableOn one_ne_zero y hy0 |>.differentiableAt
      (isOpen_ne.mem_nhds hy0)
  have hdq : DifferentiableAt ℝ q y := hqd y
  have hdh : DifferentiableAt ℝ (fun z ↦ q z * strainKernel z) y := hdq.mul hdk
  have hk := abs_strainKernel_le hy
  -- `‖Dq(y)‖ |y| ≤ M R`
  have hDq : ‖fderiv ℝ q y‖ * ‖y‖ ≤ M * R := by
    by_cases hyR : R < ‖y‖
    · rw [hqR hyR, norm_zero, zero_mul]; positivity
    · push Not at hyR; exact mul_le_mul hqM hyR ht.le hM0
  -- `‖D f_*(y)‖ |y| ≤ C_f |y|⁻²`
  have hDk : ‖fderiv ℝ strainKernel y‖ * ‖y‖ ≤ Cf * (‖y‖ ^ 2)⁻¹ := by
    calc ‖fderiv ℝ strainKernel y‖ * ‖y‖ ≤ Cf / ‖y‖ ^ 3 * ‖y‖ :=
          mul_le_mul_of_nonneg_right (hCf y hy0) ht.le
      _ = Cf * (‖y‖ ^ 2)⁻¹ := by field_simp
  -- `‖D(q f_*)(y)‖ |y| ≤ (C_f + M R) |y|⁻²`
  have hDh : ‖fderiv ℝ (fun z ↦ q z * strainKernel z) y‖ * ‖y‖ ≤
      (Cf + M * R) * (‖y‖ ^ 2)⁻¹ := by
    rw [fderiv_fun_mul hdq hdk]
    have hn : ‖q y • fderiv ℝ strainKernel y + strainKernel y • fderiv ℝ q y‖ ≤
        ‖fderiv ℝ strainKernel y‖ + (‖y‖ ^ 2)⁻¹ * ‖fderiv ℝ q y‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        calc |q y| * ‖fderiv ℝ strainKernel y‖ ≤ 1 * ‖fderiv ℝ strainKernel y‖ :=
              mul_le_mul_of_nonneg_right (hq1 y) (norm_nonneg _)
          _ = ‖fderiv ℝ strainKernel y‖ := one_mul _
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    calc ‖q y • fderiv ℝ strainKernel y + strainKernel y • fderiv ℝ q y‖ * ‖y‖
        ≤ (‖fderiv ℝ strainKernel y‖ + (‖y‖ ^ 2)⁻¹ * ‖fderiv ℝ q y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right hn ht.le
      _ = ‖fderiv ℝ strainKernel y‖ * ‖y‖ + (‖y‖ ^ 2)⁻¹ * (‖fderiv ℝ q y‖ * ‖y‖) := by ring
      _ ≤ Cf * (‖y‖ ^ 2)⁻¹ + (‖y‖ ^ 2)⁻¹ * (M * R) :=
          add_le_add hDk (mul_le_mul_of_nonneg_left hDq (by positivity))
      _ = (Cf + M * R) * (‖y‖ ^ 2)⁻¹ := by ring
  have hpart : ∀ i : Fin 2, |(∂[i] fun z ↦ q z * strainKernel z) y| ≤
      ‖fderiv ℝ (fun z ↦ q z * strainKernel z) y‖ := fun i ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖(∂[i] fun z ↦ q z * strainKernel z) y‖
        ≤ ‖fderiv ℝ (fun z ↦ q z * strainKernel z) y‖ *
            ‖(EuclideanSpace.single i (1 : ℝ) : ℝ^2)‖ :=
          (fderiv ℝ (fun z ↦ q z * strainKernel z) y).le_opNorm _
      _ = ‖fderiv ℝ (fun z ↦ q z * strainKernel z) y‖ := by
          rw [PiLp.norm_single, norm_one, mul_one]
  have hVi : ∀ i : Fin 2, DifferentiableAt ℝ (fun z ↦ V z i) y := fun i ↦
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp y hV
  have hcomp : ∀ i : Fin 2, (fun z ↦ ((q z * strainKernel z) • V z) i) =
      fun z ↦ (q z * strainKernel z) * V z i := fun i ↦ by
    funext z; simp only [PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin 2, |(∂[i] fun z ↦ ((q z * strainKernel z) • V z) i) y| ≤
      ε * (Cf + M * R + 1) * (‖y‖ ^ 2)⁻¹ := by
    intro i
    rw [hcomp i, partialDeriv_mul hdh (hVi i)]
    have hVt : |V y i| ≤ ε * ‖y‖ := (hVk i).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_apply_le_norm y i)) hε)
    have h1 : |(∂[i] fun z ↦ q z * strainKernel z) y * V y i| ≤
        ε * ((Cf + M * R) * (‖y‖ ^ 2)⁻¹) := by
      rw [abs_mul]
      calc |(∂[i] fun z ↦ q z * strainKernel z) y| * |V y i|
          ≤ ‖fderiv ℝ (fun z ↦ q z * strainKernel z) y‖ * (ε * ‖y‖) :=
            mul_le_mul (hpart i) hVt (abs_nonneg _) (norm_nonneg _)
        _ = ε * (‖fderiv ℝ (fun z ↦ q z * strainKernel z) y‖ * ‖y‖) := by ring
        _ ≤ ε * ((Cf + M * R) * (‖y‖ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hDh hε
    have h2 : |q y * strainKernel y * (∂[i] fun z ↦ V z i) y| ≤ ε * (‖y‖ ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul]
      calc |q y| * |strainKernel y| * |(∂[i] fun z ↦ V z i) y| ≤ 1 * (‖y‖ ^ 2)⁻¹ * ε :=
            mul_le_mul (mul_le_mul (hq1 y) hk (abs_nonneg _) zero_le_one) (hdV i)
              (abs_nonneg _) (by positivity)
        _ = ε * (‖y‖ ^ 2)⁻¹ := by ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε * ((Cf + M * R) * (‖y‖ ^ 2)⁻¹) + ε * (‖y‖ ^ 2)⁻¹ := add_le_add h1 h2
      _ = ε * (Cf + M * R + 1) * (‖y‖ ^ 2)⁻¹ := by ring
  unfold PDE.divergence
  rw [Fin.sum_univ_two]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (hterm 0) (hterm 1)
    _ = 2 * ε * (Cf + M * R + 1) * (‖y‖ ^ 2)⁻¹ := by ring

/-- A `C¹` cutoff of the plane, between `0` and `1`, equal to `1` on the closed disc of radius
`a > 0` and to `0` beyond the radius `b > a`. -/
private theorem exists_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ κ : ℝ^2 → ℝ, ContDiff ℝ 1 κ ∧ (∀ y, 0 ≤ κ y ∧ κ y ≤ 1) ∧
      (∀ y, ‖y‖ ≤ a → κ y = 1) ∧ ∀ y, b ≤ ‖y‖ → κ y = 0 := by
  let f : ContDiffBump (0 : ℝ^2) := ⟨a, b, ha, hab⟩
  refine ⟨f, f.contDiff, fun y ↦ ⟨f.nonneg, f.le_one⟩, fun y hy ↦ f.one_of_mem_closedBall ?_,
    fun y hy ↦ f.zero_of_le_dist ?_⟩
  · rw [mem_closedBall_zero_iff]; exact hy
  · rw [dist_zero_right]; exact hy

/-- The pointwise bound of the boundary term of the integration by parts in
`exists_abs_strainPairing_fderiv_le`. -/
private theorem abs_strainPairing_boundary_le {q : ℝ^2 → ℝ} (hq : IsStrainWeight q)
    (g : ℝ^2 → ℝ) (W : ℝ^2 → ℝ^2) (j : Fin 2) {y : ℝ^2} (hy : y ∈ quadrant) :
    |g y * (q y * strainKernel y) * W y j| ≤ y j * (|g y| * ‖W y‖ / ‖y‖ ^ 3) := by
  have hk := abs_strainKernel_le_div hy j
  have hWj : |W y j| ≤ ‖W y‖ := by simpa using PiLp.norm_apply_le (W y) j
  have hyj : 0 < y j := by fin_cases j; exacts [hy.1, hy.2]
  have ht : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  rw [abs_mul, abs_mul, abs_mul]
  calc |g y| * (|q y| * |strainKernel y|) * |W y j|
      ≤ |g y| * (1 * (y j / ‖y‖ ^ 3)) * ‖W y‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul (hq.abs_le y) hk (abs_nonneg _) zero_le_one) (abs_nonneg _)) hWj
          (abs_nonneg _) (mul_nonneg (abs_nonneg _)
            (mul_nonneg zero_le_one (div_nonneg hyj.le (by positivity))))
    _ = y j * (|g y| * ‖W y‖ / ‖y‖ ^ 3) := by ring

/-- **The transport term of a strain pairing, by parts**, Part I, (5.69) and Section 6.4.9. For
a weight `q` of the strain pairings there is `C` such that for every `g` that is `C¹` on the
quadrant, vanishes there beyond `r ≥ 0`, lies below `M e` and has a bounded derivative, and every
`V` that is `C¹` near the points of the quadrant with `|y| < R`, `R > r`, with `|Vₖ(y)| ≤ ε yₖ` and
`|∂ⱼVₖ(y)| ≤ ε` there, the pairing integrand of `∇g·V` is integrable and
`|⟨∇g·V, q f_*⟩| ≤ C ε M`. The proof integrates by parts against `q f_* κ V` with a cutoff `κ`
equal to `1` near the support of `g`; the velocity need not be divergence free. -/
theorem exists_abs_strainPairing_fderiv_le {q : ℝ^2 → ℝ} (hq : IsStrainWeight q) :
    ∃ C, 0 ≤ C ∧ ∀ (g : ℝ^2 → ℝ) (V : ℝ^2 → ℝ^2) (r R ε M N : ℝ), 0 ≤ r → r < R → 0 ≤ ε →
      ContDiffOn ℝ 1 g quadrant →
      (∀ y ∈ quadrant, r < ‖y‖ → g y = 0) →
      (∀ y ∈ quadrant, |g y| ≤ M * strainEnvelope y) →
      (∀ y ∈ quadrant, ‖fderiv ℝ g y‖ ≤ N) →
      (∀ y ∈ quadrant, ‖y‖ < R → ContDiffAt ℝ 1 V y) →
      (∀ y ∈ quadrant, ‖y‖ < R → ∀ k, |V y k| ≤ ε * y k) →
      (∀ y ∈ quadrant, ‖y‖ < R → ∀ j k : Fin 2, |(∂[j] fun z ↦ V z k) y| ≤ ε) →
      IntegrableOn (fun y ↦ q y * strainKernel y * fderiv ℝ g y (V y)) quadrant ∧
        |strainPairing q (fun y ↦ fderiv ℝ g y (V y))| ≤ C * ε * M := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_fderiv_strainKernel_le
  obtain ⟨Mq, Rq, hMq0, hRq0, hMR⟩ := hq.fderiv_le
  set A : ℝ := 2 * (Cf + Mq * Rq + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * strainEnvelopeIntegral, mul_nonneg hA0 strainEnvelopeIntegral_nonneg, ?_⟩
  intro g V r R ε M N hr hrR hε hg hg0 hgM hgN hV hVk hdV
  have hQo : IsOpen quadrant := isOpen_quadrant
  have hQm : MeasurableSet quadrant := hQo.measurableSet
  have hx₀ : (!₂[1, 1] : ℝ^2) ∈ quadrant := by simp [quadrant]
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hgN _ hx₀)
  have hMe : ∀ y ∈ quadrant, 0 ≤ M * strainEnvelope y := fun y hy ↦
    (abs_nonneg _).trans (hgM y hy)
  -- the cutoff `κ` and the field `W = κ V`
  obtain ⟨κ, hκc, hκ01, hκ1, hκ0⟩ := exists_cutoff (a := r + (R - r) / 3)
    (b := r + 2 * (R - r) / 3) (by linarith) (by linarith)
  set W : ℝ^2 → ℝ^2 := fun y ↦ κ y • V y with hW
  have hWat : ∀ y ∈ quadrant, ContDiffAt ℝ 1 W y := by
    intro y hy
    by_cases hyR : ‖y‖ < R
    · exact hκc.contDiffAt.smul (hV y hy hyR)
    · push Not at hyR
      have hU : IsOpen {z : ℝ^2 | r + 2 * (R - r) / 3 < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : W =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds (show r + 2 * (R - r) / 3 < ‖y‖ by linarith)] with z hz
        simp only [hW, hκ0 z (le_of_lt hz), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hWc : ContDiffOn ℝ 1 W quadrant := fun y hy ↦ (hWat y hy).contDiffWithinAt
  have hWk : ∀ y ∈ quadrant, ∀ k : Fin 2, |W y k| ≤ ε * y k := by
    intro y hy k
    have hyk : 0 < y k := by fin_cases k; exacts [hy.1, hy.2]
    by_cases hyR : ‖y‖ < R
    · obtain ⟨h0, h1⟩ := hκ01 y
      simp only [hW, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0]
      calc κ y * |V y k| ≤ 1 * (ε * y k) :=
            mul_le_mul h1 (hVk y hy hyR k) (abs_nonneg _) zero_le_one
        _ = ε * y k := one_mul _
    · push Not at hyR
      have hW0 : W y = 0 := by simp only [hW, hκ0 y (by linarith), zero_smul]
      rw [hW0, PiLp.zero_apply, abs_zero]
      exact mul_nonneg hε hyk.le
  have hWn : ∀ y ∈ quadrant, ‖W y‖ ≤ 2 * ε * ‖y‖ := by
    intro y hy
    refine (norm_le_abs_add_abs_fin_two _).trans ?_
    have h0 := (hWk y hy 0).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_apply_le_norm y 0)) hε)
    have h1 := (hWk y hy 1).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_apply_le_norm y 1)) hε)
    linarith
  -- `g` vanishes near the points of the quadrant beyond `r`
  have hgev : ∀ y ∈ quadrant, r < ‖y‖ → g =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy hyr ↦
    Filter.mem_of_superset ((hQo.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds
      ⟨hy, hyr⟩) fun z hz ↦ hg0 z hz.1 hz.2
  have hDg0 : ∀ y ∈ quadrant, r < ‖y‖ → fderiv ℝ g y = 0 := fun y hy hyr ↦ by
    rw [(hgev y hy hyr).fderiv_eq]; exact fderiv_const_apply 0
  have hGW : ∀ y ∈ quadrant, fderiv ℝ g y (W y) = fderiv ℝ g y (V y) := by
    intro y hy
    by_cases hyr : ‖y‖ ≤ r
    · simp only [hW, hκ1 y (by linarith), one_smul]
    · push Not at hyr
      rw [hDg0 y hy hyr]; rfl
  -- near the support of `g` the divergence of `q f_* W` is that of `q f_* V`
  have hdivWV : ∀ y ∈ quadrant, ‖y‖ ≤ r →
      divergence (fun z ↦ (q z * strainKernel z) • W z) y =
        divergence (fun z ↦ (q z * strainKernel z) • V z) y := by
    intro y hy hyr
    have hev : W =ᶠ[𝓝 y] V := by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball (0 : ℝ^2) (r + (R - r) / 3) by
        rw [mem_ball_zero_iff]; linarith)] with z hz
      rw [mem_ball_zero_iff] at hz
      simp only [hW, hκ1 z hz.le, one_smul]
    unfold PDE.divergence
    refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_congr_nhds i ?_
    filter_upwards [hev] with z hz
    rw [hz]
  -- the regularity of `q f_*` and of the integrands
  have hhC1 : ContDiffOn ℝ 1 (fun z ↦ q z * strainKernel z) quadrant :=
    hq.contDiff.contDiffOn.mul ((contDiffOn_strainKernel (n := 1)).mono fun y hy ↦
      ne_zero_of_mem_quadrant hy)
  have hhc : ContinuousOn (fun z ↦ q z * strainKernel z) quadrant := hhC1.continuousOn
  have hgfc : ContinuousOn (fderiv ℝ g) quadrant := hg.continuousOn_fderiv_of_isOpen hQo le_rfl
  have hWcont : ContinuousOn W quadrant := hWc.continuousOn
  have hdivc : ContinuousOn
      (fun y ↦ divergence (fun z ↦ (q z * strainKernel z) • W z) y) quadrant := by
    have hFi : ∀ i : Fin 2,
        ContinuousOn (fun y ↦ (∂[i] fun z ↦ ((q z * strainKernel z) • W z) i) y) quadrant := by
      intro i
      have hc : ContDiffOn ℝ 1 (fun z ↦ ((q z * strainKernel z) • W z) i) quadrant :=
        (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hhC1.smul hWc)
      exact (hc.continuousOn_fderiv_of_isOpen hQo le_rfl).clm_apply continuousOn_const
    have e : (fun y ↦ divergence (fun z ↦ (q z * strainKernel z) • W z) y) = fun y ↦
        (∂[0] fun z ↦ ((q z * strainKernel z) • W z) 0) y +
          (∂[1] fun z ↦ ((q z * strainKernel z) • W z) 1) y := by
      funext y; simp only [PDE.divergence, Fin.sum_univ_two]
    rw [e]
    exact (hFi 0).add (hFi 1)
  -- the three integrability conditions of the integration by parts
  have h₁ : IntegrableOn (fun y ↦ (q y * strainKernel y) * advectiveDerivative W g y)
      quadrant := by
    refine ((integrableOn_indicator_ball_inv_norm R).const_mul (2 * ε * N)).mono'
      ((hhc.mul (hgfc.clm_apply hWcont)).aestronglyMeasurable hQm)
      ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun y hy ↦ ?_))
    have ht : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    have hind0 : 0 ≤ (ball (0 : ℝ^2) R).indicator (fun z ↦ ‖z‖⁻¹) y :=
      Set.indicator_nonneg (fun z _ ↦ inv_nonneg.2 (norm_nonneg z)) y
    rw [Real.norm_eq_abs]
    simp only [PDE.advectiveDerivative]
    by_cases hyr : ‖y‖ ≤ r
    · have hyB : y ∈ ball (0 : ℝ^2) R := by rw [mem_ball_zero_iff]; linarith
      rw [Set.indicator_of_mem hyB, abs_mul]
      have hDW : |fderiv ℝ g y (W y)| ≤ N * (2 * ε * ‖y‖) := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ g y).le_opNorm _).trans
          (mul_le_mul (hgN y hy) (hWn y hy) (norm_nonneg _) hN0)
      have hh : |q y * strainKernel y| ≤ (‖y‖ ^ 2)⁻¹ := by
        rw [abs_mul]
        calc |q y| * |strainKernel y| ≤ 1 * (‖y‖ ^ 2)⁻¹ :=
              mul_le_mul (hq.abs_le y) (abs_strainKernel_le hy) (abs_nonneg _) zero_le_one
          _ = (‖y‖ ^ 2)⁻¹ := one_mul _
      calc |q y * strainKernel y| * |fderiv ℝ g y (W y)|
          ≤ (‖y‖ ^ 2)⁻¹ * (N * (2 * ε * ‖y‖)) :=
            mul_le_mul hh hDW (abs_nonneg _) (by positivity)
        _ = 2 * ε * N * ‖y‖⁻¹ := by field_simp
    · push Not at hyr
      rw [hDg0 y hy hyr, zero_apply, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) hind0
  have hgdiv : ∀ y ∈ quadrant,
      |g y * divergence (fun z ↦ (q z * strainKernel z) • W z) y| ≤
        A * ε * M * ((‖y‖ ^ 2)⁻¹ * strainEnvelope y) := by
    intro y hy
    by_cases hyr : ‖y‖ ≤ r
    · rw [hdivWV y hy hyr, abs_mul]
      have hyR : ‖y‖ < R := by linarith
      have hb := abs_divergence_strainKernel_smul_le hq.abs_le
        (hq.contDiff.differentiable one_ne_zero) hCf hMR hRq0 hε hy
        ((hV y hy hyR).differentiableAt one_ne_zero) (hVk y hy hyR)
        (fun k ↦ hdV y hy hyR k k)
      calc |g y| * |divergence (fun z ↦ (q z * strainKernel z) • V z) y|
          ≤ (M * strainEnvelope y) * (2 * ε * (Cf + Mq * Rq + 1) * (‖y‖ ^ 2)⁻¹) :=
            mul_le_mul (hgM y hy) hb (abs_nonneg _) (hMe y hy)
        _ = A * ε * M * ((‖y‖ ^ 2)⁻¹ * strainEnvelope y) := by rw [hA]; ring
    · push Not at hyr
      rw [hg0 y hy hyr, zero_mul, abs_zero]
      have e : A * ε * M * ((‖y‖ ^ 2)⁻¹ * strainEnvelope y) =
          (A * ε * (‖y‖ ^ 2)⁻¹) * (M * strainEnvelope y) := by ring
      rw [e]
      exact mul_nonneg (by positivity) (hMe y hy)
  have h₂ : IntegrableOn (fun y ↦ g y * divergence (fun z ↦ (q z * strainKernel z) • W z) y)
      quadrant :=
    (integrableOn_strainEnvelope.const_mul (A * ε * M)).mono'
      ((hg.continuousOn.mul hdivc).aestronglyMeasurable hQm)
      ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact hgdiv y hy))
  have hmc : ContinuousOn (fun y ↦ |g y| * ‖W y‖ / ‖y‖ ^ 3) quadrant :=
    (hg.continuousOn.abs.mul hWcont.norm).div (continuous_norm.pow 3).continuousOn
      fun y hy ↦ pow_ne_zero 3 (norm_ne_zero_iff.2 (ne_zero_of_mem_quadrant hy))
  have hm : IntegrableOn (fun y ↦ |g y| * ‖W y‖ / ‖y‖ ^ 3) quadrant := by
    refine (integrableOn_strainEnvelope.const_mul (2 * ε * M)).mono'
      (hmc.aestronglyMeasurable hQm)
      ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun y hy ↦ ?_))
    have ht : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc |g y| * ‖W y‖ ≤ (M * strainEnvelope y) * (2 * ε * ‖y‖) :=
          mul_le_mul (hgM y hy) (hWn y hy) (norm_nonneg _) (hMe y hy)
      _ = 2 * ε * M * ((‖y‖ ^ 2)⁻¹ * strainEnvelope y) * ‖y‖ ^ 3 := by
          field_simp
  have hbound : ∀ j, ∀ y ∈ quadrant,
      |g y * (q y * strainKernel y) * W y j| ≤ y j * (|g y| * ‖W y‖ / ‖y‖ ^ 3) :=
    fun j _ hy ↦ abs_strainPairing_boundary_le hq g W j hy
  -- the integration by parts
  have hibp : ∫ y in quadrant, (q y * strainKernel y) * advectiveDerivative W g y =
      -∫ y in quadrant, g y * divergence (fun z ↦ (q z * strainKernel z) • W z) y :=
    PDE.Analysis.integral_quadrant_mul_advectiveDerivative_eq_neg (g := g)
      (h := fun z ↦ q z * strainKernel z) (V := W) hg hhC1 hWc h₁ h₂ hm hbound
  have heq : EqOn (fun y ↦ (q y * strainKernel y) * advectiveDerivative W g y)
      (fun y ↦ q y * strainKernel y * fderiv ℝ g y (V y)) quadrant := fun y hy ↦ by
    simp only [PDE.advectiveDerivative, hGW y hy]
  refine ⟨h₁.congr_fun heq hQm, ?_⟩
  have hpair : strainPairing q (fun y ↦ fderiv ℝ g y (V y)) =
      -∫ y in quadrant, g y * divergence (fun z ↦ (q z * strainKernel z) • W z) y := by
    rw [← hibp]
    exact (setIntegral_congr_fun hQm heq).symm
  rw [hpair, abs_neg]
  have h := norm_integral_le_of_norm_le (integrableOn_strainEnvelope.const_mul (A * ε * M))
    ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact hgdiv y hy))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  calc _ ≤ _ := h
    _ = A * strainEnvelopeIntegral * ε * M := by rw [strainEnvelopeIntegral]; ring

end Boussinesq.BoundaryBlowup
