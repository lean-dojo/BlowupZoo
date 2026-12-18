/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.SourceHolder
public import PDE.Fluid.Incompressible.HalfPlane.WeightedHessianDecay
public import PDE.Fluid.Incompressible.HalfPlane.WeightedHessianHolder
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The weighted `C^{1/2}` bound of the velocity gradient (Part I, Lemma 6.12 and (6.62a))

## Motivation

The Hölder components of the energy need the gradient of the velocity in a weighted Hölder
class. Is the Hessian of the stream function of an `X₁` source, with its expansion at the origin
subtracted and with the weight `ψ₁`, bounded and `1/2`-Hölder with a constant proportional to
the norm of the source? (step 2 of the Euler outline, the elliptic estimates, Part I,
Lemma 6.12; question `bb-steps`)

## The idea

For an `X₁` source `Ω` (`IsSource Ω M`, Part I (6.33)) with stream function
`Ψ = quadrantPotential Ω`, Part I Lemma 6.12 bounds in `C^{1/2}` the weighted corrected Hessian

`ψ₁ (∂ₖ∂ₗ(Ψ - Ψ_xy(0) x₀x₁) - χ₀ ∂₁₁₁₂Ψ(0) ∂ₖ∂ₗG)`, `G(x) = (x₀³x₁ - x₀x₁³)/6`,

by `‖Ω‖_{X₁}`, where `χ₀` is a cutoff equal to `1` near the origin and vanishing outside a disc.
Here `Ψ_xy(0)` and `∂₁₁₁₂Ψ(0)` are the integral coefficients `mixedCoefficient Ω` and
`quarticCoefficient Ω` (Part I App C.3.3), and the corrected Hessian is `correctedHessian χ₀ Ω k l`.
Part I only sketches this bound ("up to absolute constants", after Part II Section 4); it is
proved here with a constant depending on `χ₀` but not on `Ω` or `M`.

The proof compares points at the scale `δ(x) = min(|x|, |x|^{-1/3})/32`. For `|x - z| ≤ δ(x)`
the Hölder increments of the Hessian come from the general weighted estimates
(`IncompressibleFlow.exists_abs_hessian_sub_quartic_sub_le` near the origin,
`IncompressibleFlow.exists_abs_hessian_sub_le_of_one_le` away from it), and the variation of `ψ₁`
is absorbed by the pointwise bound `|H(y)| ≲ M min(|y|^{5/2}, 1)` (Lemma 6.11). For
`|x - z| > δ(x)` the pointwise bound `ψ₁ |H| ≲ M min(|x|, |x|^{-1/3})^{1/2}` suffices.

## Main results

* `correctedHessian χ₀ Ω k l` (definition): the corrected Hessian `H`.
* `exists_abs_correctedHessian_sub_le`: the weighted pointwise bound `ψ₁ |H| ≤ C M` and the
  two-point bound `|ψ₁ H(x) - ψ₁ H(z)| ≤ C M |x - z|^{1/2}` for all `x, z` in the open upper
  half-plane, so also for the pairs `x, (0, x₂)` of Part I Section 6.4 (all `X₁` sources, all
  `C¹` cutoffs equal to `1` near the origin with bounded support; `C` depends on the cutoff
  and is not computed).
* `exists_abs_hessian_sub_mixed_sub_le_of_one_le`: Part I (6.62a), the same two-point bound
  without the cutoff term at points with `|x|, |z| ≥ 1` (all `X₁` sources).

## Relations

The class `IsSource` and its bounds are in `SourceBounds.lean` and `SourceHolder.lean`; the
general weighted estimates are of PDEAtlas. `Stability/LowerOperatorHolder.lean` and
`Stability/ProfileVelocityExpansionHessian.lean` use Lemma 6.12 for the corrected-Hessian
products, `RescaledVelocityHolder.lean` and `RescaledVelocityWeighted.lean` for the Hölder
estimates of the 3D velocity, and `Stability/CouplingSourceVelocity.lean` and
`Stability/CouplingTailStream.lean` use (6.62a).

## What stays open

Nothing in this module. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 6.12, (6.58), (6.62a),
  App C.3.3.
-/

@[expose] public section

noncomputable section

open Boussinesq.BoundaryBlowup Set Filter GreenFunction IncompressibleFlow
open scoped ENNReal Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- The corrected Hessian of Part I Lemma 6.12,
`∂ₖ∂ₗ(Ψ - Ψ_xy(0) x₀x₁) - χ₀ ∂₁₁₁₂Ψ(0) ∂ₖ∂ₗG` with `Ψ = quadrantPotential Ω`,
`G(x) = (x₀³x₁ - x₀x₁³)/6` and the integral coefficients `Ψ_xy(0) = mixedCoefficient Ω`,
`∂₁₁₁₂Ψ(0) = quarticCoefficient Ω`. -/
def correctedHessian (χ₀ Ω : ℝ^2 → ℝ) (k l : Fin 2) (x : ℝ^2) : ℝ :=
  (∂[l] (∂[k] (quadrantPotential Ω))) x - mixedCoefficient Ω * (if k = l then 0 else 1) -
    χ₀ x * quarticCoefficient Ω * quarticHessian k l x

variable {χ₀ : ℝ^2 → ℝ} {ρ₀ ρ₁ : ℝ}

/-! ### The cutoff -/

/-- A `C¹` cutoff equal to `1` on `B(0, ρ₀)` and vanishing outside `B(0, ρ₁)` has `ρ₁ > 0`, is
bounded and is Lipschitz. -/
private theorem cutoff_facts (hχ : ContDiff ℝ 1 χ₀) (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ x : ℝ^2, ‖x‖ ≤ ρ₀ → χ₀ x = 1) (h₀ : ∀ x : ℝ^2, ρ₁ ≤ ‖x‖ → χ₀ x = 0) :
    0 < ρ₁ ∧ ∃ K₀ K₁ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ (∀ x, |χ₀ x| ≤ K₀) ∧
      ∀ x z, |χ₀ x - χ₀ z| ≤ K₁ * ‖x - z‖ := by
  have hρ₁ : 0 < ρ₁ := by
    by_contra h
    have e1 := h₁ 0 (by simp [hρ₀.le])
    have e0 := h₀ 0 (by simp; linarith)
    rw [e1] at e0
    norm_num at e0
  refine ⟨hρ₁, ?_⟩
  have hc : HasCompactSupport χ₀ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) ρ₁) fun x hx ↦ h₀ x (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le)
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨L, hL⟩ := hχ.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  refine ⟨max K 0, L, le_max_right _ _, L.val_nonneg, fun x ↦ ?_, fun x z ↦ ?_⟩
  · have := hK x
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have := hL.dist_le_mul x z
    rwa [Real.dist_eq, dist_eq_norm] at this

/-! ### The hypotheses of the general estimates -/

/-- `X₁` sources satisfy the hypotheses of the general weighted Hessian estimates with the
exponents `(a, b, γ, ε, α) = (29/10, 1/16, 2, 1/6, 1/2)` and the bound `C M`. -/
private theorem exists_source_hyps : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
    IsHolderVorticity (1 / 2) Ω ∧
    (∀ y : ℝ^2, 0 ≤ y 1 →
      |Ω y| ≤ C * M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ))) ∧
    (∀ x : ℝ^2, x ≠ 0 → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖x - y‖ ≤ ‖x‖ / 2 →
      ‖x - z‖ ≤ ‖x‖ / 2 →
        |Ω y - Ω z| ≤ C * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * ‖y - z‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨CX, hCX, hX⟩ := exists_abs_sub_le
  refine ⟨1 + CX, by positivity, fun Ω M h ↦ ⟨h.isHolderVorticity, fun y hy ↦ ?_,
    fun x hx y z hy hz hxy hxz ↦ ?_⟩⟩
  · have hM := h.nonneg
    have hmin : 0 ≤ min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) := by positivity
    calc |Ω y| ≤ M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) := h.abs_le_min hy
      _ ≤ (1 + CX) * M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) := by
          gcongr; nlinarith
  · have hM := h.nonneg
    have hmin : 0 ≤ min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
      positivity
    calc |Ω y - Ω z| ≤ CX * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * ‖y - z‖ ^ (1 / 2 : ℝ) :=
          hX h x hx y z hy hz hxy hxz
      _ ≤ (1 + CX) * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
          rw [mul_assoc (CX * M), mul_assoc ((1 + CX) * M)]
          gcongr; nlinarith

/-- `t^{5/2} = t² t^{1/2}`. -/
private theorem rpow_five_halves {t : ℝ} (ht : 0 < t) :
    t ^ (5 / 2 : ℝ) = t ^ 2 * t ^ (1 / 2 : ℝ) := by
  rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_natCast]

/-- `ψ₁(y) ≤ 2 |y|^{-2}` for `0 < |y| ≤ 1`. -/
private theorem holderWeight_zero_le_of_le_one {y : ℝ^2} (hy : y ≠ 0) (hy1 : ‖y‖ ≤ 1) :
    holderWeight 0 y * ‖y‖ ^ 2 ≤ 2 := by
  have h := holderWeight_zero_mul_min_le hy
  rwa [min_rpow_eq_of_le_one (norm_pos_iff.mpr hy) hy1, Real.rpow_two] at h

/-- `ψ₁(y) ≤ 2 |y|^{-1/6}` for `|y| ≥ 1`. -/
private theorem holderWeight_zero_le_of_one_le {y : ℝ^2} (hy : y ≠ 0) (hy1 : 1 ≤ ‖y‖) :
    holderWeight 0 y * ‖y‖ ^ (1 / 6 : ℝ) ≤ 2 := by
  have h := holderWeight_zero_mul_min_le hy
  rwa [min_rpow_eq_of_one_le hy1] at h

/-- `|χ₀ G''| ≤ K₀ ρ₁²` for a cutoff vanishing outside `B(0, ρ₁)`. -/
private theorem abs_cutoff_mul_quarticHessian_le (h₀ : ∀ x : ℝ^2, ρ₁ ≤ ‖x‖ → χ₀ x = 0)
    {K₀ : ℝ} (hK₀ : ∀ x, |χ₀ x| ≤ K₀) (k l : Fin 2) (y : ℝ^2) :
    |χ₀ y * quarticHessian k l y| ≤ K₀ * ρ₁ ^ 2 := by
  have hK0 : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ y)
  by_cases hy : ρ₁ ≤ ‖y‖
  · rw [h₀ y hy, zero_mul, abs_zero]; positivity
  · rw [abs_mul]
    have hq := abs_quarticHessian_le k l y
    have hy' : ‖y‖ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hy) 2
    exact mul_le_mul (hK₀ y) (hq.trans hy') (abs_nonneg _) hK0

/-! ### The pointwise bound (Lemma 6.11) -/

/-- **Pointwise bounds of the corrected Hessian.** `|H(y)| ≤ P M |y|^{5/2}` for `|y| ≤ 2` and
`|H(y)| ≤ P M` for `|y| ≥ 1`; also `|∂₁₁₁₂Ψ(0)| ≤ P M`. -/
private theorem exists_abs_correctedHessian_le (hχ : ContDiff ℝ 1 χ₀) (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ x : ℝ^2, ‖x‖ ≤ ρ₀ → χ₀ x = 1) (h₀ : ∀ x : ℝ^2, ρ₁ ≤ ‖x‖ → χ₀ x = 0) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ k l : Fin 2,
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 2 → |correctedHessian χ₀ Ω k l y| ≤ P * M * ‖y‖ ^ (5 / 2 : ℝ)) ∧
      (∀ y : ℝ^2, 0 < y 1 → 1 ≤ ‖y‖ → |correctedHessian χ₀ Ω k l y| ≤ P * M) ∧
      |quarticCoefficient Ω| ≤ P * M := by
  obtain ⟨-, K₀, -, hK₀0, -, hK₀, -⟩ := cutoff_facts hχ hρ₀ h₁ h₀
  obtain ⟨Cs, hCs, hs⟩ := exists_source_hyps
  obtain ⟨C₁, hC₁, hW₁⟩ := exists_abs_hessian_sub_expansion_le (γ := 2) (ε := 1 / 6)
    (α := 1 / 2) (a := 29 / 10) (b := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hW₂⟩ := exists_abs_hessian_sub_mixed_le (γ := 2) (ε := 1 / 6)
    (α := 1 / 2) (a := 29 / 10) (b := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set Kd : ℝ := 48 * (1 / ((29 / 10 : ℝ) - 2) + 1 / (2 + 1 / 16)) with hKd
  have hKd0 : 0 ≤ Kd := by rw [hKd]; norm_num
  set A : ℝ := Cs * (2 * C₁ + Kd * (1 + K₀) / ρ₀ ^ (1 / 2 : ℝ)) with hA
  set B : ℝ := Cs * (C₂ + K₀ * Kd * ρ₁ ^ 2) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B + Cs * Kd, by positivity, fun Ω M h k l ↦ ?_⟩
  obtain ⟨hf, hS, hH⟩ := hs h
  have hM := h.nonneg
  have hd : |quarticCoefficient Ω| ≤ Kd * (Cs * M) :=
    abs_quarticCoefficient_le_of_le_min hS (by norm_num) (by norm_num)
  -- the near bound
  have hnear : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 1 →
      |correctedHessian χ₀ Ω k l y| ≤ A * M * ‖y‖ ^ (5 / 2 : ℝ) := by
    intro y hy hy1
    have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0] at hy; simp at hy
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have h1 := hW₁ hf hS hH y hy hy1 k l
    rw [show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at h1
    have hpow : ‖y‖ ^ (29 / 10 : ℝ) ≤ ‖y‖ ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hy1 (by norm_num)
    have hsplit : correctedHessian χ₀ Ω k l y =
        ((∂[l] (∂[k] (quadrantPotential Ω))) y -
          (mixedCoefficient Ω * (if k = l then 0 else 1) +
            quarticCoefficient Ω * quarticHessian k l y)) +
        (1 - χ₀ y) * (quarticCoefficient Ω * quarticHessian k l y) := by
      unfold correctedHessian; ring
    have hcut : |(1 - χ₀ y) * (quarticCoefficient Ω * quarticHessian k l y)| ≤
        Kd * (1 + K₀) / ρ₀ ^ (1 / 2 : ℝ) * (Cs * M) * ‖y‖ ^ (5 / 2 : ℝ) := by
      by_cases hyρ : ‖y‖ ≤ ρ₀
      · rw [h₁ y hyρ, sub_self, zero_mul, abs_zero]; positivity
      · have hρy : ρ₀ ≤ ‖y‖ := (le_of_not_ge hyρ)
        have hs0 : 0 < ρ₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ₀ _
        have hsq : ρ₀ ^ (1 / 2 : ℝ) ≤ ‖y‖ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hρ₀.le hρy (by norm_num)
        have h1χ : |1 - χ₀ y| ≤ 1 + K₀ := (abs_sub _ _).trans (by
          rw [abs_one]; linarith [hK₀ y])
        rw [abs_mul, abs_mul, rpow_five_halves hr]
        have hq := abs_quarticHessian_le k l y
        calc |1 - χ₀ y| * (|quarticCoefficient Ω| * |quarticHessian k l y|)
            ≤ (1 + K₀) * (Kd * (Cs * M) * ‖y‖ ^ 2) := by
              gcongr
          _ = Kd * (1 + K₀) / ρ₀ ^ (1 / 2 : ℝ) * (Cs * M) * (‖y‖ ^ 2 * ρ₀ ^ (1 / 2 : ℝ)) := by
              field_simp
          _ ≤ Kd * (1 + K₀) / ρ₀ ^ (1 / 2 : ℝ) * (Cs * M) * (‖y‖ ^ 2 * ‖y‖ ^ (1 / 2 : ℝ)) := by
              gcongr
    rw [hsplit]
    calc |((∂[l] (∂[k] (quadrantPotential Ω))) y -
          (mixedCoefficient Ω * (if k = l then 0 else 1) +
            quarticCoefficient Ω * quarticHessian k l y)) +
          (1 - χ₀ y) * (quarticCoefficient Ω * quarticHessian k l y)|
        ≤ C₁ * (Cs * M) * (‖y‖ ^ (29 / 10 : ℝ) + ‖y‖ ^ (5 / 2 : ℝ)) +
          Kd * (1 + K₀) / ρ₀ ^ (1 / 2 : ℝ) * (Cs * M) * ‖y‖ ^ (5 / 2 : ℝ) :=
        (abs_add_le _ _).trans (add_le_add h1 hcut)
      _ ≤ C₁ * (Cs * M) * (‖y‖ ^ (5 / 2 : ℝ) + ‖y‖ ^ (5 / 2 : ℝ)) +
          Kd * (1 + K₀) / ρ₀ ^ (1 / 2 : ℝ) * (Cs * M) * ‖y‖ ^ (5 / 2 : ℝ) := by
        gcongr
      _ = A * M * ‖y‖ ^ (5 / 2 : ℝ) := by rw [hA]; ring
  -- the far bound
  have hfar : ∀ y : ℝ^2, 0 < y 1 → 1 ≤ ‖y‖ → |correctedHessian χ₀ Ω k l y| ≤ B * M := by
    intro y hy hy1
    have h2 := hW₂ hf hS hH y hy k l
    have hmin : min (‖y‖ ^ 2) 1 ≤ 1 := min_le_right _ _
    have hc := abs_cutoff_mul_quarticHessian_le h₀ hK₀ k l y
    have heq : correctedHessian χ₀ Ω k l y =
        ((∂[l] (∂[k] (quadrantPotential Ω))) y - mixedCoefficient Ω * (if k = l then 0 else 1)) -
          quarticCoefficient Ω * (χ₀ y * quarticHessian k l y) := by
      unfold correctedHessian; ring
    rw [heq]
    calc |((∂[l] (∂[k] (quadrantPotential Ω))) y -
          mixedCoefficient Ω * (if k = l then 0 else 1)) -
          quarticCoefficient Ω * (χ₀ y * quarticHessian k l y)|
        ≤ C₂ * (Cs * M) * min (‖y‖ ^ 2) 1 + Kd * (Cs * M) * (K₀ * ρ₁ ^ 2) := by
          refine (abs_sub _ _).trans (add_le_add h2 ?_)
          rw [abs_mul]
          exact mul_le_mul hd hc (abs_nonneg _) (by positivity)
      _ ≤ C₂ * (Cs * M) * 1 + Kd * (Cs * M) * (K₀ * ρ₁ ^ 2) := by gcongr
      _ = B * M := by rw [hB]; ring
  have hAB : A * M ≤ (A + B + Cs * Kd) * M := by
    have := mul_nonneg (add_nonneg hB0 (mul_nonneg hCs hKd0)) hM; nlinarith
  have hBA : B * M ≤ (A + B + Cs * Kd) * M := by
    have := mul_nonneg (add_nonneg hA0 (mul_nonneg hCs hKd0)) hM; nlinarith
  refine ⟨fun y hy hy2 ↦ ?_, fun y hy hy1 ↦ (hfar y hy hy1).trans hBA, ?_⟩
  · by_cases hy1 : ‖y‖ ≤ 1
    · exact (hnear y hy hy1).trans (mul_le_mul_of_nonneg_right hAB (by positivity))
    · have h1y : 1 ≤ ‖y‖ := le_of_not_ge hy1
      have hone : 1 ≤ ‖y‖ ^ (5 / 2 : ℝ) := Real.one_le_rpow h1y (by norm_num)
      have hP0 : 0 ≤ (A + B + Cs * Kd) * M := mul_nonneg (by positivity) hM
      calc |correctedHessian χ₀ Ω k l y| ≤ B * M := hfar y hy h1y
        _ ≤ (A + B + Cs * Kd) * M * 1 := by rw [mul_one]; exact hBA
        _ ≤ (A + B + Cs * Kd) * M * ‖y‖ ^ (5 / 2 : ℝ) := by gcongr
  · calc |quarticCoefficient Ω| ≤ Kd * (Cs * M) := hd
      _ ≤ (A + B + Cs * Kd) * M := by
          have := mul_nonneg (add_nonneg hA0 hB0) hM; nlinarith

/-! ### The increments -/

/-- `t ≤ t^{1/2}` for `0 ≤ t ≤ 1`. -/
private theorem le_rpow_half {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ t ^ (1 / 2 : ℝ) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]; simp
  · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h ht1 (by norm_num)

/-- **Increment of the corrected Hessian near the origin**: for `|x| ≤ 1` and `32 |x - z| ≤ |x|`,
`|H(x) - H(z)| ≤ P M |x|² |x - z|^{1/2}`. -/
private theorem exists_abs_correctedHessian_sub_le_near (hχ : ContDiff ℝ 1 χ₀) (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ x : ℝ^2, ‖x‖ ≤ ρ₀ → χ₀ x = 1) (h₀ : ∀ x : ℝ^2, ρ₁ ≤ ‖x‖ → χ₀ x = 0) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ k l : Fin 2,
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ ≤ 1 → 32 * ‖x - z‖ ≤ ‖x‖ →
        |correctedHessian χ₀ Ω k l x - correctedHessian χ₀ Ω k l z| ≤
          P * M * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨-, K₀, K₁, hK₀0, hK₁0, hK₀, hK₁⟩ := cutoff_facts hχ hρ₀ h₁ h₀
  obtain ⟨Cs, hCs, hs⟩ := exists_source_hyps
  obtain ⟨P₀, hP₀, hpt⟩ := exists_abs_correctedHessian_le hχ hρ₀ h₁ h₀
  obtain ⟨C₅, hC₅, hW₅⟩ := exists_abs_hessian_sub_quartic_sub_le (γ := 2) (ε := 1 / 6)
    (α := 1 / 2) (a := 29 / 10) (b := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  set Kg : ℝ := (4 * (1 + K₀) + 4 * K₁) * (4 / ρ₀ ^ 2) with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  refine ⟨C₅ * Cs + P₀ * Kg, by positivity, fun Ω M h k l x z hx hz hx1 hxz ↦ ?_⟩
  obtain ⟨hf, hS, hH⟩ := hs h
  have hM := h.nonneg
  have hd := (hpt h k l).2.2
  have h5 := hW₅ hf hS hH x z hx hz hx1 hxz k l
  rw [Real.rpow_two] at h5
  have hxz1 : ‖x - z‖ ≤ 1 := by linarith [norm_nonneg (x - z)]
  have hzx : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
    have := norm_sub_norm_le z x
    rw [← norm_neg (z - x), neg_sub] at this
    linarith
  -- the cutoff part `g = (1 - χ₀) G''`
  have hg : |(1 - χ₀ x) * quarticHessian k l x - (1 - χ₀ z) * quarticHessian k l z| ≤
      Kg * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    by_cases hin : ‖x‖ ≤ ρ₀ ∧ ‖z‖ ≤ ρ₀
    · rw [h₁ x hin.1, h₁ z hin.2]; simp only [sub_self, zero_mul, abs_zero]; positivity
    · have hr : ρ₀ / 2 ≤ ‖x‖ := by
        rcases not_and_or.mp hin with h' | h'
        · linarith [le_of_not_ge h']
        · have := le_of_not_ge h'
          linarith
      have hsplit : (1 - χ₀ x) * quarticHessian k l x - (1 - χ₀ z) * quarticHessian k l z =
          (1 - χ₀ x) * (quarticHessian k l x - quarticHessian k l z) +
            (χ₀ z - χ₀ x) * quarticHessian k l z := by ring
      have h1χ : |1 - χ₀ x| ≤ 1 + K₀ := (abs_sub _ _).trans (by
        rw [abs_one]; linarith [hK₀ x])
      have hmax : max ‖x‖ ‖z‖ ≤ 2 := max_le (by linarith) (by linarith)
      have hz2 : ‖z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
      have hq := abs_quarticHessian_sub_le k l x z
      have hqz := abs_quarticHessian_le k l z
      have hlip := hK₁ z x
      rw [← norm_neg (z - x), neg_sub] at hlip
      have h1 : |(1 - χ₀ x) * quarticHessian k l x - (1 - χ₀ z) * quarticHessian k l z| ≤
          (4 * (1 + K₀) + 4 * K₁) * ‖x - z‖ := by
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc |1 - χ₀ x| * |quarticHessian k l x - quarticHessian k l z| +
              |χ₀ z - χ₀ x| * |quarticHessian k l z|
            ≤ (1 + K₀) * (2 * 2 * ‖x - z‖) + K₁ * ‖x - z‖ * 4 := by
              gcongr
              · exact hq.trans (by gcongr)
              · exact hqz.trans hz2
          _ = (4 * (1 + K₀) + 4 * K₁) * ‖x - z‖ := by ring
      have hρ : 1 ≤ 4 / ρ₀ ^ 2 * ‖x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      calc |(1 - χ₀ x) * quarticHessian k l x - (1 - χ₀ z) * quarticHessian k l z|
          ≤ (4 * (1 + K₀) + 4 * K₁) * ‖x - z‖ := h1
        _ ≤ (4 * (1 + K₀) + 4 * K₁) * (4 / ρ₀ ^ 2 * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
            gcongr
            calc ‖x - z‖ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := le_rpow_half (norm_nonneg _) hxz1
              _ = 1 * ‖x - z‖ ^ (1 / 2 : ℝ) := (one_mul _).symm
              _ ≤ 4 / ρ₀ ^ 2 * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ) := by gcongr
        _ = Kg * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ) := by rw [hKg]; ring
  have heq : correctedHessian χ₀ Ω k l x - correctedHessian χ₀ Ω k l z =
      (((∂[l] (∂[k] (quadrantPotential Ω))) x - quarticCoefficient Ω * quarticHessian k l x) -
        ((∂[l] (∂[k] (quadrantPotential Ω))) z -
          quarticCoefficient Ω * quarticHessian k l z)) +
      quarticCoefficient Ω * ((1 - χ₀ x) * quarticHessian k l x -
        (1 - χ₀ z) * quarticHessian k l z) := by
    unfold correctedHessian; ring
  rw [heq]
  calc |(((∂[l] (∂[k] (quadrantPotential Ω))) x - quarticCoefficient Ω * quarticHessian k l x) -
        ((∂[l] (∂[k] (quadrantPotential Ω))) z -
          quarticCoefficient Ω * quarticHessian k l z)) +
      quarticCoefficient Ω * ((1 - χ₀ x) * quarticHessian k l x -
        (1 - χ₀ z) * quarticHessian k l z)|
      ≤ C₅ * (Cs * M) * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ) +
        P₀ * M * (Kg * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
        refine (abs_add_le _ _).trans (add_le_add h5 ?_)
        rw [abs_mul]
        exact mul_le_mul hd hg (abs_nonneg _) (by positivity)
    _ = (C₅ * Cs + P₀ * Kg) * M * ‖x‖ ^ 2 * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-- **Increment of the corrected Hessian away from the origin**: for `|x| ≥ 1` and
`32 |x - z| ≤ |x|^{-1/3}`, `|H(x) - H(z)| ≤ P M |x|^{1/6} |x - z|^{1/2}`. -/
private theorem exists_abs_correctedHessian_sub_le_far (hχ : ContDiff ℝ 1 χ₀) (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ x : ℝ^2, ‖x‖ ≤ ρ₀ → χ₀ x = 1) (h₀ : ∀ x : ℝ^2, ρ₁ ≤ ‖x‖ → χ₀ x = 0) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ k l : Fin 2,
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → 1 ≤ ‖x‖ → 32 * ‖x - z‖ ≤ ‖x‖ ^ (-(1 / 3) : ℝ) →
        |correctedHessian χ₀ Ω k l x - correctedHessian χ₀ Ω k l z| ≤
          P * M * ‖x‖ ^ (1 / 6 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨hρ₁, K₀, K₁, hK₀0, hK₁0, hK₀, hK₁⟩ := cutoff_facts hχ hρ₀ h₁ h₀
  obtain ⟨Cs, hCs, hs⟩ := exists_source_hyps
  obtain ⟨P₀, hP₀, hpt⟩ := exists_abs_correctedHessian_le hχ hρ₀ h₁ h₀
  obtain ⟨C₆, hC₆, hW₆⟩ := exists_abs_hessian_sub_le_of_one_le (γ := 2) (ε := 1 / 6)
    (α := 1 / 2) (a := 29 / 10) (b := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set Kh : ℝ := K₁ * (ρ₁ + 1) ^ 2 + 2 * K₀ * (ρ₁ + 1) with hKh
  have hKh0 : 0 ≤ Kh := by positivity
  refine ⟨C₆ * Cs + P₀ * Kh, by positivity, fun Ω M h k l x z hx hz hx1 hxz ↦ ?_⟩
  obtain ⟨hf, hS, hH⟩ := hs h
  have hM := h.nonneg
  have hd := (hpt h k l).2.2
  have hr1 : ‖x‖ ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hxz' : ‖x - z‖ ≤ ‖x‖ ^ (-((1 : ℝ) / 6 / (1 / 2))) / 32 := by
    rw [show -((1 : ℝ) / 6 / (1 / 2)) = -(1 / 3) by norm_num]; linarith
  have h6 := hW₆ hf hS hH x z hx hz hx1 hxz' k l
  have hxz1 : ‖x - z‖ ≤ 1 := by linarith [norm_nonneg (x - z)]
  have hzx : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
    have := norm_sub_norm_le z x
    rw [← norm_neg (z - x), neg_sub] at this
    linarith
  have hxz2 : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
    have := norm_sub_norm_le x z
    linarith
  have hsix : 1 ≤ ‖x‖ ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  -- the cutoff part `h = χ₀ G''`
  have hh : |χ₀ x * quarticHessian k l x - χ₀ z * quarticHessian k l z| ≤
      Kh * ‖x‖ ^ (1 / 6 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    by_cases hout : ρ₁ ≤ ‖x‖ ∧ ρ₁ ≤ ‖z‖
    · rw [h₀ x hout.1, h₀ z hout.2]; simp only [zero_mul, sub_self, abs_zero]; positivity
    · have hbd : ‖x‖ ≤ ρ₁ + 1 ∧ ‖z‖ ≤ ρ₁ + 1 := by
        rcases not_and_or.mp hout with h' | h'
        · have := le_of_not_ge h'; constructor <;> linarith
        · have := le_of_not_ge h'; constructor <;> linarith
      have hsplit : χ₀ x * quarticHessian k l x - χ₀ z * quarticHessian k l z =
          (χ₀ x - χ₀ z) * quarticHessian k l x +
            χ₀ z * (quarticHessian k l x - quarticHessian k l z) := by ring
      have hq := abs_quarticHessian_sub_le k l x z
      have hqx := abs_quarticHessian_le k l x
      have hx2 : ‖x‖ ^ 2 ≤ (ρ₁ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd.1 2
      have hmax : max ‖x‖ ‖z‖ ≤ ρ₁ + 1 := max_le hbd.1 hbd.2
      have h1 : |χ₀ x * quarticHessian k l x - χ₀ z * quarticHessian k l z| ≤ Kh * ‖x - z‖ := by
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc |χ₀ x - χ₀ z| * |quarticHessian k l x| +
              |χ₀ z| * |quarticHessian k l x - quarticHessian k l z|
            ≤ K₁ * ‖x - z‖ * (ρ₁ + 1) ^ 2 + K₀ * (2 * (ρ₁ + 1) * ‖x - z‖) := by
              gcongr
              · exact hK₁ x z
              · exact hqx.trans hx2
              · exact hK₀ z
              · exact hq.trans (by gcongr)
          _ = Kh * ‖x - z‖ := by rw [hKh]; ring
      calc |χ₀ x * quarticHessian k l x - χ₀ z * quarticHessian k l z| ≤ Kh * ‖x - z‖ := h1
        _ ≤ Kh * (1 * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
            rw [one_mul]; gcongr; exact le_rpow_half (norm_nonneg _) hxz1
        _ ≤ Kh * (‖x‖ ^ (1 / 6 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by gcongr
        _ = Kh * ‖x‖ ^ (1 / 6 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring
  have heq : correctedHessian χ₀ Ω k l x - correctedHessian χ₀ Ω k l z =
      ((∂[l] (∂[k] (quadrantPotential Ω))) x - (∂[l] (∂[k] (quadrantPotential Ω))) z) -
      quarticCoefficient Ω * (χ₀ x * quarticHessian k l x - χ₀ z * quarticHessian k l z) := by
    unfold correctedHessian; ring
  rw [heq]
  calc |((∂[l] (∂[k] (quadrantPotential Ω))) x - (∂[l] (∂[k] (quadrantPotential Ω))) z) -
      quarticCoefficient Ω * (χ₀ x * quarticHessian k l x - χ₀ z * quarticHessian k l z)|
      ≤ C₆ * (Cs * M) * ‖x‖ ^ (1 / 6 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) +
        P₀ * M * (Kh * ‖x‖ ^ (1 / 6 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
        refine (abs_sub _ _).trans (add_le_add h6 ?_)
        rw [abs_mul]
        exact mul_le_mul hd hh (abs_nonneg _) (by positivity)
    _ = (C₆ * Cs + P₀ * Kh) * M * ‖x‖ ^ (1 / 6 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-! ### The weighted bounds -/

/-- `ψ₁(y) |h| ≤ 2 A |y|^{1/2}` from `|h| ≤ A |y|^{5/2}` for `0 < |y| ≤ 1`. -/
private theorem weighted_le_of_le_one {y : ℝ^2} (hy : y ≠ 0) (hy1 : ‖y‖ ≤ 1) {A h : ℝ}
    (hA : 0 ≤ A) (hh : |h| ≤ A * ‖y‖ ^ (5 / 2 : ℝ)) : holderWeight 0 y * |h| ≤ 2 * A * √‖y‖ := by
  have hr := norm_pos_iff.mpr hy
  have hψ := holderWeight_zero_le_of_le_one hy hy1
  have hψ0 := holderWeight_zero_nonneg y
  rw [rpow_five_halves hr, ← Real.sqrt_eq_rpow] at hh
  calc holderWeight 0 y * |h| ≤ holderWeight 0 y * (A * (‖y‖ ^ 2 * √‖y‖)) := by gcongr
    _ = (holderWeight 0 y * ‖y‖ ^ 2) * (A * √‖y‖) := by ring
    _ ≤ 2 * (A * √‖y‖) := by gcongr
    _ = 2 * A * √‖y‖ := by ring

/-- `ψ₁(y) |h| |y|^{1/6} ≤ 2 A` from `|h| ≤ A` for `|y| ≥ 1`. -/
private theorem weighted_le_of_one_le {y : ℝ^2} (hy : y ≠ 0) (hy1 : 1 ≤ ‖y‖) {A h : ℝ}
    (hh : |h| ≤ A) : holderWeight 0 y * |h| * ‖y‖ ^ (1 / 6 : ℝ) ≤ 2 * A := by
  have hψ := holderWeight_zero_le_of_one_le hy hy1
  have hψ0 := holderWeight_zero_nonneg y
  have hA : 0 ≤ A := (abs_nonneg _).trans hh
  calc holderWeight 0 y * |h| * ‖y‖ ^ (1 / 6 : ℝ)
      = (holderWeight 0 y * ‖y‖ ^ (1 / 6 : ℝ)) * |h| := by ring
    _ ≤ 2 * A := mul_le_mul hψ hh (abs_nonneg _) (by norm_num)

/-- `√(c t) ≤ 6 √t` for `0 ≤ c ≤ 36`. -/
private theorem sqrt_mul_le_six {c t : ℝ} (hc : 0 ≤ c) (hc36 : c ≤ 36) :
    √(c * t) ≤ 6 * √t := by
  rw [Real.sqrt_mul hc]
  gcongr
  rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hc36

/-- The case of close points near the origin in `exists_abs_correctedHessian_sub_le`. -/
private theorem weighted_sub_le_close_near {H : ℝ^2 → ℝ} {P Pn Pf M : ℝ} (hP : 0 ≤ P)
    (hPn : 0 ≤ Pn) (hPf : 0 ≤ Pf) (hM : 0 ≤ M) {x z : ℝ^2} (hx : 0 < x 1) (hz : 0 < z 1)
    (hr1 : ‖x‖ ≤ 1) (hcl : 32 * ‖x - z‖ ≤ ‖x‖)
    (hinc : |H x - H z| ≤ Pn * M * ‖x‖ ^ 2 * √‖x - z‖)
    (hp2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 2 → |H y| ≤ P * M * ‖y‖ ^ (5 / 2 : ℝ)) :
    |holderWeight 0 x * H x - holderWeight 0 z * H z| ≤
      (2 * Pn + 2 * Pf + 830 * P) * M * √‖x - z‖ := by
  have hne {y : ℝ^2} (hy : 0 < y 1) : y ≠ 0 := fun h0 ↦ by rw [h0] at hy; simp at hy
  have hPM : 0 ≤ P * M := mul_nonneg hP hM
  set r := ‖x‖ with hr
  set t := ‖x - z‖
  have hr0 : 0 < r := norm_pos_iff.mpr (hne hx)
  have ht0 : 0 ≤ t := norm_nonneg _
  have hψx := holderWeight_zero_nonneg x
  have hsplit : holderWeight 0 x * H x - holderWeight 0 z * H z =
      holderWeight 0 x * (H x - H z) + (holderWeight 0 x - holderWeight 0 z) * H z := by ring
  have hzx : ‖z‖ ≤ r + t := by
    have := norm_sub_norm_le z x
    rw [← norm_neg (z - x), neg_sub] at this
    linarith
  have hψ := abs_holderWeight_zero_sub_le (hne hx) (by linarith)
  have h73 : r ^ (-(7 / 6) : ℝ) ≤ r ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num)
  have hr3 : r ^ (-3 : ℝ) = 1 / r ^ 3 := by
    rw [Real.rpow_neg hr0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have hz2 : ‖z‖ ≤ 2 := by linarith
  have hHz := hp2 z hz hz2
  have hz52 : ‖z‖ ^ (5 / 2 : ℝ) ≤ 2 * (r ^ 2 * √r) := by
    have h1 : ‖z‖ ^ (5 / 2 : ℝ) ≤ (33 / 32 * r) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
    have h2 : (33 / 32 : ℝ) ^ (5 / 2 : ℝ) ≤ 2 := by
      calc (33 / 32 : ℝ) ^ (5 / 2 : ℝ) ≤ (33 / 32 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ 2 := by norm_num
    rw [Real.mul_rpow (by norm_num) hr0.le, rpow_five_halves hr0,
      ← Real.sqrt_eq_rpow] at h1
    calc ‖z‖ ^ (5 / 2 : ℝ) ≤ (33 / 32 : ℝ) ^ (5 / 2 : ℝ) * (r ^ 2 * √r) := h1
      _ ≤ 2 * (r ^ 2 * √r) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hsqr : √r * √r = r := Real.mul_self_sqrt hr0.le
  have htr : √t ≤ √r := Real.sqrt_le_sqrt (by linarith)
  have hT1 : holderWeight 0 x * |H x - H z| ≤ 2 * Pn * M * √t := by
    have hψr := holderWeight_zero_le_of_le_one (hne hx) hr1
    calc holderWeight 0 x * |H x - H z| ≤ holderWeight 0 x * (Pn * M * r ^ 2 * √t) := by
          gcongr
      _ = (holderWeight 0 x * r ^ 2) * (Pn * M * √t) := by ring
      _ ≤ 2 * (Pn * M * √t) := by gcongr
      _ = 2 * Pn * M * √t := by ring
  have hT2 : |holderWeight 0 x - holderWeight 0 z| * |H z| ≤ 800 * P * M * √t := by
    have hψ' : |holderWeight 0 x - holderWeight 0 z| ≤ 400 * t / r ^ 3 := by
      refine hψ.trans ?_
      rw [hr3] at h73 ⊢
      calc 200 * t * (1 / r ^ 3 + r ^ (-(7 / 6) : ℝ))
          ≤ 200 * t * (1 / r ^ 3 + 1 / r ^ 3) := by gcongr
        _ = 400 * t / r ^ 3 := by ring
    have hHz' : |H z| ≤ P * M * (2 * (r ^ 2 * √r)) :=
      hHz.trans (mul_le_mul_of_nonneg_left hz52 hPM)
    have htt : t ≤ √t * √r := by
      calc t = √t * √t := (Real.mul_self_sqrt ht0).symm
        _ ≤ √t * √r := by gcongr
    calc |holderWeight 0 x - holderWeight 0 z| * |H z|
        ≤ 400 * t / r ^ 3 * (P * M * (2 * (r ^ 2 * √r))) :=
          mul_le_mul hψ' hHz' (abs_nonneg _) (by positivity)
      _ = 800 * P * M * (t * √r / r) := by field_simp; ring
      _ ≤ 800 * P * M * (√t * √r * √r / r) := by gcongr
      _ = 800 * P * M * √t := by
          rw [mul_assoc (√t) (√r) (√r), hsqr, mul_div_assoc, div_self hr0.ne', mul_one]
  rw [hsplit]
  calc |holderWeight 0 x * (H x - H z) + (holderWeight 0 x - holderWeight 0 z) * H z|
      ≤ holderWeight 0 x * |H x - H z| + |holderWeight 0 x - holderWeight 0 z| * |H z| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hψx]
    _ ≤ 2 * Pn * M * √t + 800 * P * M * √t := add_le_add hT1 hT2
    _ ≤ (2 * Pn + 2 * Pf + 830 * P) * M * √t := by
        have : 0 ≤ (2 * Pf + 30 * P) * M * √t := by positivity
        have e : (2 * Pn + 2 * Pf + 830 * P) * M * √t = 2 * Pn * M * √t +
            800 * P * M * √t + (2 * Pf + 30 * P) * M * √t := by ring
        linarith

/-- The case of close points away from the origin in `exists_abs_correctedHessian_sub_le`. -/
private theorem weighted_sub_le_close_far {H : ℝ^2 → ℝ} {P Pn Pf M : ℝ} (hP : 0 ≤ P)
    (hPn : 0 ≤ Pn) (hPf : 0 ≤ Pf) (hM : 0 ≤ M) {x z : ℝ^2} (hx : 0 < x 1) (hz : 0 < z 1)
    (hr1 : 1 ≤ ‖x‖) (hxz : ‖x‖ ≤ ‖z‖) (hcl : 32 * ‖x - z‖ ≤ ‖x‖ ^ (-(1 / 3) : ℝ))
    (hinc : |H x - H z| ≤ Pf * M * ‖x‖ ^ (1 / 6 : ℝ) * √‖x - z‖)
    (hp1 : ∀ y : ℝ^2, 0 < y 1 → 1 ≤ ‖y‖ → |H y| ≤ P * M) :
    |holderWeight 0 x * H x - holderWeight 0 z * H z| ≤
      (2 * Pn + 2 * Pf + 830 * P) * M * √‖x - z‖ := by
  have hne {y : ℝ^2} (hy : 0 < y 1) : y ≠ 0 := fun h0 ↦ by rw [h0] at hy; simp at hy
  have hPM : 0 ≤ P * M := mul_nonneg hP hM
  set r := ‖x‖ with hr
  set t := ‖x - z‖
  have hr0 : 0 < r := norm_pos_iff.mpr (hne hx)
  have ht0 : 0 ≤ t := norm_nonneg _
  have hψx := holderWeight_zero_nonneg x
  have hsplit : holderWeight 0 x * H x - holderWeight 0 z * H z =
      holderWeight 0 x * (H x - H z) + (holderWeight 0 x - holderWeight 0 z) * H z := by ring
  have hz1 : 1 ≤ ‖z‖ := hr1.trans hxz
  have hr13 : r ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  have ht1 : t ≤ 1 := by linarith
  have hψ := abs_holderWeight_zero_sub_le (hne hx) (by linarith)
  have hr3 : r ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  have hr76 : r ^ (-(7 / 6) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  have hHz := hp1 z hz hz1
  have htt : t ≤ √t := by
    rw [Real.sqrt_eq_rpow]; exact le_rpow_half ht0 ht1
  have hT1 : holderWeight 0 x * |H x - H z| ≤ 2 * Pf * M * √t := by
    have hψr := holderWeight_zero_le_of_one_le (hne hx) hr1
    calc holderWeight 0 x * |H x - H z|
        ≤ holderWeight 0 x * (Pf * M * r ^ (1 / 6 : ℝ) * √t) := by gcongr
      _ = (holderWeight 0 x * r ^ (1 / 6 : ℝ)) * (Pf * M * √t) := by ring
      _ ≤ 2 * (Pf * M * √t) := by gcongr
      _ = 2 * Pf * M * √t := by ring
  have hT2 : |holderWeight 0 x - holderWeight 0 z| * |H z| ≤ 400 * P * M * √t := by
    have hψ' : |holderWeight 0 x - holderWeight 0 z| ≤ 400 * t := by
      refine hψ.trans ?_
      calc 200 * t * (r ^ (-3 : ℝ) + r ^ (-(7 / 6) : ℝ)) ≤ 200 * t * (1 + 1) := by gcongr
        _ = 400 * t := by ring
    calc |holderWeight 0 x - holderWeight 0 z| * |H z| ≤ 400 * t * (P * M) :=
          mul_le_mul hψ' hHz (abs_nonneg _) (by positivity)
      _ ≤ 400 * √t * (P * M) := by gcongr
      _ = 400 * P * M * √t := by ring
  rw [hsplit]
  calc |holderWeight 0 x * (H x - H z) + (holderWeight 0 x - holderWeight 0 z) * H z|
      ≤ holderWeight 0 x * |H x - H z| + |holderWeight 0 x - holderWeight 0 z| * |H z| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hψx]
    _ ≤ 2 * Pf * M * √t + 400 * P * M * √t := add_le_add hT1 hT2
    _ ≤ (2 * Pn + 2 * Pf + 830 * P) * M * √t := by
        have : 0 ≤ (2 * Pn + 430 * P) * M * √t := by positivity
        have e : (2 * Pn + 2 * Pf + 830 * P) * M * √t = 2 * Pf * M * √t +
            400 * P * M * √t + (2 * Pn + 430 * P) * M * √t := by ring
        linarith

/-- **Part I, Lemma 6.12 (pointwise and two-point form).** For a `C¹` cutoff `χ₀` equal to `1`
on `B(0, ρ₀)` and vanishing outside `B(0, ρ₁)` there is a constant `C` such that for every `X₁`
source `Ω` with `‖Ω‖_{X₁} ≤ M` the weighted corrected Hessian
`ψ₁ H`, `H = ∂ₖ∂ₗ(Ψ - Ψ_xy(0) x₀x₁) - χ₀ ∂₁₁₁₂Ψ(0) ∂ₖ∂ₗG` (`correctedHessian`), satisfies
`ψ₁ |H| ≤ C M` and `|ψ₁ H(x) - ψ₁ H(z)| ≤ C M |x - z|^{1/2}` on the open upper half-plane. -/
theorem exists_abs_correctedHessian_sub_le (hχ : ContDiff ℝ 1 χ₀) (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ x : ℝ^2, ‖x‖ ≤ ρ₀ → χ₀ x = 1) (h₀ : ∀ x : ℝ^2, ρ₁ ≤ ‖x‖ → χ₀ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ k l : Fin 2,
      (∀ x : ℝ^2, 0 < x 1 → holderWeight 0 x * |correctedHessian χ₀ Ω k l x| ≤ C * M) ∧
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 →
        |holderWeight 0 x * correctedHessian χ₀ Ω k l x -
            holderWeight 0 z * correctedHessian χ₀ Ω k l z| ≤
          C * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨P, hP, hpt⟩ := exists_abs_correctedHessian_le hχ hρ₀ h₁ h₀
  obtain ⟨Pn, hPn, hnear⟩ := exists_abs_correctedHessian_sub_le_near hχ hρ₀ h₁ h₀
  obtain ⟨Pf, hPf, hfar⟩ := exists_abs_correctedHessian_sub_le_far hχ hρ₀ h₁ h₀
  refine ⟨2 * Pn + 2 * Pf + 830 * P, by positivity, fun Ω M h k l ↦ ?_⟩
  have hM := h.nonneg
  set H := correctedHessian χ₀ Ω k l with hHdef
  obtain ⟨hp2, hp1, -⟩ := hpt h k l
  have hPM : 0 ≤ P * M := mul_nonneg hP hM
  have hne {y : ℝ^2} (hy : 0 < y 1) : y ≠ 0 := fun h0 ↦ by rw [h0] at hy; simp at hy
  have w1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 1 → holderWeight 0 y * |H y| ≤ 2 * (P * M) * √‖y‖ :=
    fun y hy hy1 ↦ weighted_le_of_le_one (hne hy) hy1 hPM (by
      have := hp2 y hy (by linarith); linarith)
  have w2 : ∀ y : ℝ^2, 0 < y 1 → 1 ≤ ‖y‖ →
      holderWeight 0 y * |H y| * ‖y‖ ^ (1 / 6 : ℝ) ≤ 2 * (P * M) :=
    fun y hy hy1 ↦ weighted_le_of_one_le (hne hy) hy1 (by
      have := hp1 y hy hy1; linarith)
  have hsup : ∀ y : ℝ^2, 0 < y 1 → holderWeight 0 y * |H y| ≤ 2 * (P * M) := by
    intro y hy
    rcases le_total ‖y‖ 1 with hy1 | hy1
    · have hs : √‖y‖ ≤ 1 := Real.sqrt_le_one.mpr hy1
      calc holderWeight 0 y * |H y| ≤ 2 * (P * M) * √‖y‖ := w1 y hy hy1
        _ ≤ 2 * (P * M) * 1 := by gcongr
        _ = 2 * (P * M) := mul_one _
    · have hs : 1 ≤ ‖y‖ ^ (1 / 6 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
      have h0 : 0 ≤ holderWeight 0 y * |H y| :=
        mul_nonneg (holderWeight_zero_nonneg y) (abs_nonneg _)
      calc holderWeight 0 y * |H y| ≤ holderWeight 0 y * |H y| * ‖y‖ ^ (1 / 6 : ℝ) :=
            le_mul_of_one_le_right h0 hs
        _ ≤ 2 * (P * M) := w2 y hy hy1
  -- the two-point bound for `|x| ≤ |z|`
  have key : ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ ≤ ‖z‖ →
      |holderWeight 0 x * H x - holderWeight 0 z * H z| ≤
        (2 * Pn + 2 * Pf + 830 * P) * M * √‖x - z‖ := by
    intro x z hx hz hxz
    set r := ‖x‖ with hr
    set t := ‖x - z‖
    have hr0 : 0 < r := norm_pos_iff.mpr (hne hx)
    have ht0 : 0 ≤ t := norm_nonneg _
    have hzx : ‖z‖ ≤ r + t := by
      have := norm_sub_norm_le z x
      rw [← norm_neg (z - x), neg_sub] at this
      linarith
    have hψx := holderWeight_zero_nonneg x
    have hψz := holderWeight_zero_nonneg z
    have hsplit : holderWeight 0 x * H x - holderWeight 0 z * H z =
        holderWeight 0 x * (H x - H z) + (holderWeight 0 x - holderWeight 0 z) * H z := by ring
    have hsep : |holderWeight 0 x * H x - holderWeight 0 z * H z| ≤
        holderWeight 0 x * |H x| + holderWeight 0 z * |H z| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hψx, abs_of_nonneg hψz]
    have hC : 0 ≤ (2 * Pn + 2 * Pf) * M := mul_nonneg (by positivity) hM
    have hst : 0 ≤ √t := Real.sqrt_nonneg _
    have h32 : √(32 * t) ≤ 6 * √t := sqrt_mul_le_six (by norm_num) (by norm_num)
    have h33 : √(33 * t) ≤ 6 * √t := sqrt_mul_le_six (by norm_num) (by norm_num)
    rcases le_total r 1 with hr1 | hr1
    · rcases le_total (32 * t) r with hcl | hcl
      · -- close, near the origin
        refine weighted_sub_le_close_near hP hPn hPf hM hx hz hr1 hcl ?_ hp2
        rw [Real.sqrt_eq_rpow]
        exact hnear h k l x z hx hz hr1 hcl
      · -- far apart, near the origin
        have hx' : holderWeight 0 x * |H x| ≤ 12 * (P * M) * √t := by
          calc holderWeight 0 x * |H x| ≤ 2 * (P * M) * √r := w1 x hx hr1
            _ ≤ 2 * (P * M) * √(32 * t) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
            _ ≤ 2 * (P * M) * (6 * √t) := mul_le_mul_of_nonneg_left h32 (by positivity)
            _ = 12 * (P * M) * √t := by ring
        have hz' : holderWeight 0 z * |H z| ≤ 12 * (P * M) * √t := by
          rcases le_total ‖z‖ 1 with hz1 | hz1
          · calc holderWeight 0 z * |H z| ≤ 2 * (P * M) * √‖z‖ := w1 z hz hz1
              _ ≤ 2 * (P * M) * √(33 * t) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
              _ ≤ 2 * (P * M) * (6 * √t) := mul_le_mul_of_nonneg_left h33 (by positivity)
              _ = 12 * (P * M) * √t := by ring
          · have h1t : 1 ≤ √(33 * t) := Real.one_le_sqrt.mpr (by linarith)
            calc holderWeight 0 z * |H z| ≤ 2 * (P * M) := hsup z hz
              _ ≤ 2 * (P * M) * √(33 * t) := le_mul_of_one_le_right (by positivity) h1t
              _ ≤ 2 * (P * M) * (6 * √t) := mul_le_mul_of_nonneg_left h33 (by positivity)
              _ = 12 * (P * M) * √t := by ring
        calc |holderWeight 0 x * H x - holderWeight 0 z * H z|
            ≤ holderWeight 0 x * |H x| + holderWeight 0 z * |H z| := hsep
          _ ≤ 12 * (P * M) * √t + 12 * (P * M) * √t := add_le_add hx' hz'
          _ ≤ (2 * Pn + 2 * Pf + 830 * P) * M * √t := by
              have : 0 ≤ (2 * Pn + 2 * Pf + 806 * P) * M * √t := by positivity
              have e : (2 * Pn + 2 * Pf + 830 * P) * M * √t = 12 * (P * M) * √t +
                  12 * (P * M) * √t + (2 * Pn + 2 * Pf + 806 * P) * M * √t := by ring
              linarith
    · have hz1 : 1 ≤ ‖z‖ := hr1.trans hxz
      have hs0 : 0 < r ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hr0 _
      have h13 : r ^ (1 / 3 : ℝ) = (r ^ (1 / 6 : ℝ)) ^ 2 := by
        rw [sq, ← Real.rpow_add hr0]; norm_num
      have hneg : r ^ (-(1 / 3) : ℝ) = 1 / (r ^ (1 / 6 : ℝ)) ^ 2 := by
        rw [Real.rpow_neg hr0.le, h13, inv_eq_one_div]
      rcases le_total (32 * t) (r ^ (-(1 / 3) : ℝ)) with hcl | hcl
      · -- close, away from the origin
        refine weighted_sub_le_close_far hP hPn hPf hM hx hz hr1 hxz hcl ?_ hp1
        rw [Real.sqrt_eq_rpow]
        exact hfar h k l x z hx hz hr1 hcl
      · -- far apart, away from the origin
        have hone : 1 ≤ r ^ (1 / 6 : ℝ) * √(32 * t) := by
          rw [hneg] at hcl
          have hs2 : 1 ≤ (r ^ (1 / 6 : ℝ)) ^ 2 * (32 * t) := by
            rw [div_le_iff₀ (by positivity)] at hcl; linarith
          have hsq : (r ^ (1 / 6 : ℝ) * √(32 * t)) ^ 2 = (r ^ (1 / 6 : ℝ)) ^ 2 * (32 * t) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hu0 : 0 ≤ r ^ (1 / 6 : ℝ) * √(32 * t) := by positivity
          have h1 := (one_le_sq_iff_one_le_abs _).mp (hsq ▸ hs2)
          rwa [abs_of_nonneg hu0] at h1
        have hfar1 {y : ℝ^2} (hy : 0 < y 1) (hry : r ≤ ‖y‖) :
            holderWeight 0 y * |H y| ≤ 12 * (P * M) * √t := by
          have hy1 : 1 ≤ ‖y‖ := hr1.trans hry
          have hsy : r ^ (1 / 6 : ℝ) ≤ ‖y‖ ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hr0.le hry (by norm_num)
          have h0 : 0 ≤ holderWeight 0 y * |H y| :=
            mul_nonneg (holderWeight_zero_nonneg y) (abs_nonneg _)
          calc holderWeight 0 y * |H y| ≤ holderWeight 0 y * |H y| *
                (r ^ (1 / 6 : ℝ) * √(32 * t)) := le_mul_of_one_le_right h0 hone
            _ = holderWeight 0 y * |H y| * r ^ (1 / 6 : ℝ) * √(32 * t) := by ring
            _ ≤ holderWeight 0 y * |H y| * ‖y‖ ^ (1 / 6 : ℝ) * √(32 * t) := by gcongr
            _ ≤ 2 * (P * M) * √(32 * t) :=
                mul_le_mul_of_nonneg_right (w2 y hy hy1) (Real.sqrt_nonneg _)
            _ ≤ 2 * (P * M) * (6 * √t) := mul_le_mul_of_nonneg_left h32 (by positivity)
            _ = 12 * (P * M) * √t := by ring
        calc |holderWeight 0 x * H x - holderWeight 0 z * H z|
            ≤ holderWeight 0 x * |H x| + holderWeight 0 z * |H z| := hsep
          _ ≤ 12 * (P * M) * √t + 12 * (P * M) * √t :=
              add_le_add (hfar1 hx le_rfl) (hfar1 hz hxz)
          _ ≤ (2 * Pn + 2 * Pf + 830 * P) * M * √t := by
              have : 0 ≤ (2 * Pn + 2 * Pf + 806 * P) * M * √t := by positivity
              have e : (2 * Pn + 2 * Pf + 830 * P) * M * √t = 12 * (P * M) * √t +
                  12 * (P * M) * √t + (2 * Pn + 2 * Pf + 806 * P) * M * √t := by ring
              linarith
  refine ⟨fun x hx ↦ (hsup x hx).trans ?_, fun x z hx hz ↦ ?_⟩
  · have : 0 ≤ (2 * Pn + 2 * Pf + 828 * P) * M := by positivity
    have e : (2 * Pn + 2 * Pf + 830 * P) * M = 2 * (P * M) + (2 * Pn + 2 * Pf + 828 * P) * M := by
      ring
    linarith
  rw [← Real.sqrt_eq_rpow]
  rcases le_total ‖x‖ ‖z‖ with hxz | hzx
  · exact key x z hx hz hxz
  · rw [abs_sub_comm, ← norm_neg (x - z), neg_sub]
    exact key z x hz hx hzx

/-! ### The seminorm forms and (6.62a) -/

/-- **Part I (6.62a).** For every `X₁` source `Ω` with `‖Ω‖_{X₁} ≤ M` and points `x, z` of the open
upper half-plane with `|x|, |z| ≥ 1`,
`|ψ₁(x) (∂ₖ∂ₗΨ(x) - Ψ_xy(0) mₖₗ) - ψ₁(z) (∂ₖ∂ₗΨ(z) - Ψ_xy(0) mₖₗ)| ≤ C M |x - z|^{1/2}`,
`mₖₗ = ∂ₖ∂ₗ(x₀x₁)`. In velocity form these entries are `±∇ũ₂D`,
`ũ₂D = (u - u_x(0) x, v + u_x(0) y)`, with `u_x(0) = -mixedCoefficient Ω`. -/
theorem exists_abs_hessian_sub_mixed_sub_le_of_one_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ (k l : Fin 2) (x z : ℝ^2),
      0 < x 1 → 0 < z 1 → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        |holderWeight 0 x * ((∂[l] (∂[k] (quadrantPotential Ω))) x -
              mixedCoefficient Ω * (if k = l then 0 else 1)) -
            holderWeight 0 z * ((∂[l] (∂[k] (quadrantPotential Ω))) z -
              mixedCoefficient Ω * (if k = l then 0 else 1))| ≤
          C * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set χ : ℝ^2 → ℝ := SobolevSpace.Approximation.radialCutoff (1 / 2) with hχdef
  have hχ : ContDiff ℝ 1 χ := SobolevSpace.Approximation.contDiff_radialCutoff (1 / 2) (k := 1)
  have h₁ : ∀ x : ℝ^2, ‖x‖ ≤ 1 / 2 → χ x = 1 := fun x hx ↦
    SobolevSpace.Approximation.radialCutoff_eq_one (by norm_num) hx
  have h₀ : ∀ x : ℝ^2, 1 ≤ ‖x‖ → χ x = 0 := fun x hx ↦
    SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num) (by linarith)
  obtain ⟨C, hC, hmain⟩ := exists_abs_correctedHessian_sub_le hχ (by norm_num) h₁ h₀
  refine ⟨C, hC, fun Ω M h k l x z hx hz hx1 hz1 ↦ ?_⟩
  have := (hmain h k l).2 x z hx hz
  simp only [correctedHessian, h₀ x hx1, h₀ z hz1, zero_mul, sub_zero] at this
  exact this

end Euler.BoundaryBlowup
