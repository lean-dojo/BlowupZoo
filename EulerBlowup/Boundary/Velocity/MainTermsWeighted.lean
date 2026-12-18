/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.MainTermsNorm
import PDE.FDeriv.Laplacian.Regularity
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The main source in the weighted norm and in Hölder norms (Part I, (6.42))

## Motivation

The truncated profile and the finite-rank part are not in `X₁`: their vorticity vanishes only to
first or second order at the origin. Is the main source still close to the vorticity for them,
in a weighted form of the norm and in Hölder norms, with the factor `C_l S`? (step 2 of the
Euler outline, the main terms of the velocity, Part I (6.42); question `bb-steps`)

## The idea

Chen and Hou, Part I, (6.42), compare the main source `Ω = Ω† χ₄ - Z` of (6.40) with the vorticity
`ω` in three norms. The case `i = 0` of the weighted `X₁` bound is
`exists_sourceNorm_mainSource_sub_le`; this module proves the other forms used in Section 6.4.

Within the support `χ₄ = 1`, so `Ω - ω = ω (r^{3/2} - 1) - Z`. The factor `r^{3/2} - 1` is at
most `2 C_l S` on the support and `2 C_l`-Lipschitz; `Z` is bounded by `C C_l S M` and
`C C_l M`-Lipschitz on the closed half-plane by Proposition 6.9 in the weighted Hölder form (6.36)
(`exists_correctedSource_le_of_weighted`), which the class `‖w₂ ω‖_{X₁} < ∞` satisfies with
`p = 1/6` (`exists_weighted_of_mul`). The weight `w₂` is bounded by `1` and `1`-Lipschitz, so
`‖w₂ g‖_{X₁} ≤ 28 ‖g‖_{X₁}`; in particular every `X₁` source lies in the weighted class. As in
`exists_sourceNorm_mainSource_sub_le`, the term `‖|x|⁻¹ ω‖_∞` that (6.42) keeps (and (6.61a),
(6.62c) drop) is the hypothesis `|ω(y)| ≤ M |y|`.

For the gain of one order at the wall, `r^{3/2} - 1 = x₁ h` with
`h = -C_l (r^{1/2} + 1/(1 + r^{1/2}))`, which is bounded and Lipschitz. Part I, Section 6.4.9
uses the weight `|x|/⟨x⟩` in place of the wall distance `x₁`; the multiplier
`(r^{3/2} - 1)/x₁` is Lipschitz, while `(r^{3/2} - 1) ⟨x⟩/|x|` is not Lipschitz at the origin.

## Main results

Each statement has constants `ν < 1/32` and `C` that are not computed, and holds for all
supported rescaled streams with `C_l (1 + S) < ν`.

* `exists_sourceNorm_weight_mainSource_sub_le`, (6.42) with `i = 2`: for the weight
  `w₂(x) = |x|²/(1 + |x|²) = (|x|/⟨x⟩)²`, whenever `‖w₂ ω‖_{X₁} ≤ M` and `|ω(y)| ≤ M |y|`,
  `‖w₂ (Ω - ω)‖_{X₁} ≤ C C_l S M` and `‖w₂ Ω‖_{X₁} ≤ C M`.
* `exists_sourceNorm_mainSource_sub_le_of_height`, (6.42) with the gain of one order at the
  wall: if moreover `‖x₁ ω‖_{X₁} ≤ M₁`, then `‖Ω - ω‖_{X₁} ≤ C C_l (S M + M₁)` although `ω ∉ X₁`
  may have a quadratic jet at the origin (the error source of Part I, Section 6.4.9).
* `exists_abs_mainSource_sub_holder_le`, the Hölder form of (6.42): if moreover `ω` is
  `α`-Hölder with constant `L` on the closed upper half-plane, then on the closed half-plane
  `|Ω - ω| ≤ C C_l S M`, `Ω - ω` is `α`-Hölder with constant `C C_l S (L + M)` and `Ω` is
  `α`-Hölder with constant `C (L + M)`.
* `sourceNorm_weight_mul_le`: `‖w₂ g‖_{X₁} ≤ 28 ‖g‖_{X₁}` (all `g`).
* `exists_correctedSource_bounds` and `mainSource_sub_eq`: Proposition 6.9 for the weighted
  class, and the identity `Ω - ω = ω (r^{3/2} - 1) - Z` on the closed upper half-plane when
  `S ≤ R₄`.

## Relations

The main source and the case `i = 0` are in `MainTerms.lean` and `MainTermsNorm.lean`.
`RescaledVelocityEstimates.lean`, `RescaledVelocityHolderComparison.lean` and
`StrainComparison.lean` use the weighted and the Hölder forms for the 3D velocity of a source of
the weighted class. `Stability/FiniteRankVelocity.lean` and `Stability/ModeSourceComparison.lean`
use the form with the gain at the wall for the finite-rank part,
`Stability/ProfileVelocityExpansionSource.lean` uses the bounds of the corrected source, and
`Stability/FiniteRankVorticity.lean` uses `sourceNorm_weight_mul_le`.

## What stays open

Nothing in this module. The bound `|ω(y)| ≤ M |y|` is a hypothesis of each estimate.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.33)-(6.36), (6.40)-(6.42).
-/

@[expose] public noncomputable section

open Set Filter Metric SobolevSpace Boussinesq.BoundaryBlowup
open scoped Topology ENNReal

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### The weight `w₂ = |x|²/(1 + |x|²)` -/

/-- The profile `t ↦ t²/(1 + t²)` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_sq_div_one_add_sq_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |s ^ 2 / (1 + s ^ 2) - t ^ 2 / (1 + t ^ 2)| ≤ |s - t| := by
  have hps : 0 < 1 + s ^ 2 := by positivity
  have hpt : 0 < 1 + t ^ 2 := by positivity
  have he : s ^ 2 / (1 + s ^ 2) - t ^ 2 / (1 + t ^ 2) =
      (s - t) * ((s + t) / ((1 + s ^ 2) * (1 + t ^ 2))) := by
    field_simp; ring
  rw [he, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg (t - 1 / 2), mul_nonneg (sq_nonneg s) (sq_nonneg t)]

/-- The weight `w₂` is at most `1`. -/
theorem abs_weight_two_le (y : ℝ^2) : |‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

/-- The weight `w₂` is `1`-Lipschitz. -/
theorem abs_weight_two_sub_le (y z : ℝ^2) :
    |‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)| ≤ ‖y - z‖ :=
  (abs_sq_div_one_add_sq_sub_le (norm_nonneg y) (norm_nonneg z)).trans (abs_norm_sub_norm_le y z)

/-- **Multiplying by `w₂` costs a fixed factor in `X₁`**: `‖w₂ g‖_{X₁} ≤ 28 ‖g‖_{X₁}`. -/
theorem sourceNorm_weight_mul_le {g : ℝ^2 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : sourceNorm g ≤ ENNReal.ofReal B) :
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * g x) ≤ ENNReal.ofReal (28 * B) := by
  have hm := sourceNorm_mul_le (ω := g) (h := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) (A := 1) (Λ := 1)
    hB zero_le_one zero_le_one h (fun y _ _ ↦ abs_weight_two_le y)
    (fun y _ z _ _ _ ↦ by rw [one_mul]; exact abs_weight_two_sub_le y z)
  have he : ((1 : ℝ) + 27 * √(1 * 1)) * B = 28 * B := by norm_num
  rw [he] at hm
  rw [sourceNorm_congr (g := fun y ↦ g y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) fun x _ ↦ mul_comm _ _]
  exact hm

/-! ### Elementary interpolation -/

/-- `t ≤ 2S t^α` for `0 ≤ t ≤ 2S`, `S ≥ 1`, `0 < α ≤ 1`. -/
private theorem le_two_mul_rpow {t S α : ℝ} (ht : 0 ≤ t) (htS : t ≤ 2 * S) (hS : 1 ≤ S)
    (hα : 0 < α) (hα1 : α ≤ 1) : t ≤ 2 * S * t ^ α := by
  rcases le_total t 1 with h1 | h1
  · have h := Real.rpow_le_rpow_of_exponent_ge' ht h1 hα.le hα1
    rw [Real.rpow_one] at h
    have h0 : 0 ≤ t ^ α := by positivity
    nlinarith
  · have h := Real.one_le_rpow h1 hα.le
    nlinarith

/-- A quantity bounded by `2A` and by `Λ t` with `Λ ≤ A` is at most `2A t^α` (`0 < α ≤ 1`). -/
private theorem le_two_mul_rpow_of_min {d A Λ t α : ℝ} (hA : 0 ≤ A) (hΛA : Λ ≤ A)
    (ht : 0 ≤ t) (hα : 0 < α) (hα1 : α ≤ 1) (h1 : d ≤ 2 * A) (h2 : d ≤ Λ * t) :
    d ≤ 2 * A * t ^ α := by
  rcases le_total t 1 with ht1 | ht1
  · have h := Real.rpow_le_rpow_of_exponent_ge' ht ht1 hα.le hα1
    rw [Real.rpow_one] at h
    have h0 : 0 ≤ t ^ α := by positivity
    calc d ≤ Λ * t := h2
      _ ≤ A * t ^ α := mul_le_mul hΛA h ht hA
      _ ≤ 2 * A * t ^ α := by nlinarith
  · have h := Real.one_le_rpow ht1 hα.le
    nlinarith

/-! ### The corrected source for the weighted class -/

/-- Proposition 6.9 for a vorticity of the weighted class `‖w₂ ω‖_{X₁} ≤ M`, `|ω(y)| ≤ M |y|`:
`‖Z‖_{X₁} ≤ C C_l S M`, `‖∇Z‖ ≤ C C_l M` on the closed half-plane, and `|ω| ≤ C M` there. -/
theorem exists_correctedSource_bounds :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        0 ≤ M → sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        sourceNorm (correctedSource c φ) ≤ ENNReal.ofReal (C * c * S * M) ∧
        (∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (correctedSource c φ) x‖ ≤ C * c * M) ∧
        ∀ y : ℝ^2, 0 ≤ y 1 → |ω y| ≤ C * M := by
  obtain ⟨ν, C₀, hν, hν32, hC₀, h69⟩ :=
    exists_correctedSource_le_of_weighted (α := 1 / 2) (p := 1 / 6) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨C₁, hC₁, hW⟩ := exists_weighted_of_mul
  refine ⟨ν, C₀ * (1 + 4 * C₁) + C₁, hν, hν32, by positivity,
    fun c S M ω φ hS hcS hM0 hω hlin ↦ ?_⟩
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hcSle : c * S ≤ 1 := by nlinarith [hν32]
  obtain ⟨hWd, hWh⟩ := hW hM0 hS.continuous.continuousOn hS.odd hω
  set w := fun y : ℝ^2 ↦ radius c y * integratingFactor c y with hw
  have hw1 : ∀ y : ℝ^2, 0 ≤ y 1 → |w y| ≤ 1 := fun y hy ↦
    abs_radius_mul_integratingFactor_le_one hc.le hy
  have hΩ : ∀ y, weightedVorticity c ω y = ω y * w y := fun y ↦ rfl
  have hb1 : ∀ y : ℝ^2, (1 + ‖y‖) ^ (-(1 / 16) : ℝ) ≤ 1 := fun y ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  have hωb : ∀ y : ℝ^2, 0 ≤ y 1 → |ω y| ≤ C₁ * M := fun y hy ↦
    (hWd y hy).trans (by
      calc C₁ * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) ≤ C₁ * M * 1 := by
            gcongr; exact hb1 y
        _ = C₁ * M := mul_one _)
  -- the weighted sup bound of `Ω†`
  have hsup : ∀ y : ℝ^2, 0 < y 1 →
      |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ (1 + C₁) * M := by
    intro y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hy
    have e2 : ‖y‖ * ‖y‖ ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hy0.ne']
    have hpos1 : 0 ≤ ‖y‖ ^ (-1 : ℝ) := by positivity
    have hpos2 : 0 ≤ ‖y‖ ^ (1 / 16 : ℝ) := by positivity
    have ha : |ω y| * ‖y‖ ^ (-1 : ℝ) ≤ M := by
      calc |ω y| * ‖y‖ ^ (-1 : ℝ) ≤ M * ‖y‖ * ‖y‖ ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (hlin y hy) hpos1
        _ = M := by rw [mul_assoc, e2, mul_one]
    have hb : |ω y| * ‖y‖ ^ (1 / 16 : ℝ) ≤ C₁ * M := by
      have h1 : ‖y‖ ^ (1 / 16 : ℝ) ≤ (1 + ‖y‖) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg y) (by linarith) (by norm_num)
      have e1 : (1 + ‖y‖) ^ (-(1 / 16) : ℝ) * (1 + ‖y‖) ^ (1 / 16 : ℝ) = 1 := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc |ω y| * ‖y‖ ^ (1 / 16 : ℝ)
          ≤ C₁ * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) * (1 + ‖y‖) ^ (1 / 16 : ℝ) :=
            mul_le_mul (hWd y hy.le) h1 hpos2 (by positivity)
        _ = C₁ * M := by rw [mul_assoc, e1, mul_one]
    rw [hΩ, abs_mul]
    calc |ω y| * |w y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ))
        ≤ |ω y| * 1 * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) := by
          gcongr; exact hw1 y hy.le
      _ ≤ (1 + C₁) * M := by linarith
  -- the weighted Hölder bound of `Ω†` with `p = 1/6`
  have hhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω y -
        (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω z| ≤
        3 * C₁ * M * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    set G := fun y : ℝ^2 ↦ (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * ω y with hG
    have hGz : |G z| ≤ C₁ * M := by
      have h1 : (1 + ‖z‖) ^ (-(1 / 6) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num)
      have h0 : 0 ≤ (1 + ‖z‖) ^ (-(1 / 6) : ℝ) := by positivity
      rw [hG, abs_mul, abs_of_nonneg h0]
      calc (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * |ω z| ≤ 1 * (C₁ * M) :=
            mul_le_mul h1 (hωb z hz) (abs_nonneg _) zero_le_one
        _ = C₁ * M := one_mul _
    have hwd : |w y - w z| ≤ 2 * ‖y - z‖ ^ (1 / 2 : ℝ) := by
      have hl := abs_radius_mul_integratingFactor_sub_le hc.le hy hz
      have hc1 : c ≤ 1 := by nlinarith
      have hb : |w y - w z| ≤ 2 := by
        have := abs_sub (w y) (w z)
        linarith [hw1 y hy, hw1 z hz]
      rcases le_total ‖y - z‖ 1 with ht | ht
      · have hsq : ‖y - z‖ ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (y - z)) ht
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        calc |w y - w z| ≤ 2 * c * ‖y - z‖ := hl
          _ ≤ 2 * 1 * ‖y - z‖ := by gcongr
          _ ≤ 2 * ‖y - z‖ ^ (1 / 2 : ℝ) := by linarith
      · have : 1 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
        linarith
    have heq : ∀ y, (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω y = G y * w y :=
      fun y ↦ by rw [hΩ, hG]; ring
    rw [heq, heq]
    have hsplit : |G y * w y - G z * w z| ≤ |G y - G z| * |w y| + |G z| * |w y - w z| := by
      rw [show G y * w y - G z * w z = (G y - G z) * w y + G z * (w y - w z) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (G y - G z), abs_mul (G z)]
    have hGd := hWh y z hy hz
    have hs0 : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    calc |G y * w y - G z * w z| ≤ |G y - G z| * |w y| + |G z| * |w y - w z| := hsplit
      _ ≤ C₁ * M * ‖y - z‖ ^ (1 / 2 : ℝ) * 1 + C₁ * M * (2 * ‖y - z‖ ^ (1 / 2 : ℝ)) := by
          gcongr
          · exact hw1 y hy
      _ = 3 * C₁ * M * ‖y - z‖ ^ (1 / 2 : ℝ) := by ring
  set MZ := (1 + 4 * C₁) * M with hMZ
  have hsupZ : ∀ y : ℝ^2, 0 < y 1 →
      |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ MZ := fun y hy ↦
    (hsup y hy).trans (by rw [hMZ]; nlinarith)
  have hholZ : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω y -
        (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω z| ≤ MZ * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    have h0 : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    refine (hhol y z hy hz).trans ?_
    have h1 : 0 ≤ (1 + C₁) * M * ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    rw [hMZ]; linarith
  obtain ⟨hZ1, hZ2, hZ3, hZ4⟩ := h69 hS hcS hsupZ hholZ
  have hCC : C₀ * MZ ≤ (C₀ * (1 + 4 * C₁) + C₁) * M := by
    rw [hMZ]; nlinarith [mul_nonneg hC₁ hM0]
  refine ⟨(max_le (max_le hZ1 hZ2) hZ3).trans (ENNReal.ofReal_le_ofReal ?_), fun x hx ↦ ?_,
    fun y hy ↦ (hωb y hy).trans ?_⟩
  · calc C₀ * c * S * MZ = (C₀ * MZ) * (c * S) := by ring
      _ ≤ (C₀ * (1 + 4 * C₁) + C₁) * M * (c * S) := by gcongr
      _ = (C₀ * (1 + 4 * C₁) + C₁) * c * S * M := by ring
  · refine (hZ4 x hx).trans ?_
    calc C₀ * c * MZ = (C₀ * MZ) * c := by ring
      _ ≤ (C₀ * (1 + 4 * C₁) + C₁) * M * c := by gcongr
      _ = (C₀ * (1 + 4 * C₁) + C₁) * c * M := by ring
  · nlinarith

/-- The bound `0 ≤ M` from `|ω(y)| ≤ M |y|`. -/
private theorem nonneg_of_abs_le_mul_norm {ω : ℝ^2 → ℝ} {M : ℝ}
    (hlin : ∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) : 0 ≤ M := by
  have h := hlin (EuclideanSpace.single 1 1) (by simp)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- On the closed upper half-plane the main source minus the vorticity is
`ω (r^{3/2} - 1) - Z` when `S ≤ R₄`. -/
theorem mainSource_sub_eq {c S : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hSR : S ≤ cutoffRadius c 4) {x : ℝ^2}
    (hx : 0 ≤ x 1) :
    mainSource c ω φ x - ω x =
      ω x * (radius c x * integratingFactor c x - 1) - correctedSource c φ x := by
  simp only [mainSource]
  rw [localizedVorticity_eq hS hSR hx]
  simp only [weightedVorticity]
  ring

/-! ### (6.42) with `i = 2` -/

/-- **Part I, (6.42), `i = 2`.** There are `ν < 1/32` and `C` such that, whenever `φ` is the
rescaled stream function of `ω` with support size `S`, `C_l (1 + S) < ν`, `‖w₂ ω‖_{X₁} ≤ M` for
`w₂(x) = |x|²/(1 + |x|²)` and `|ω(y)| ≤ M |y|` on the open upper half-plane, the main source `Ω` of
(6.40) satisfies `‖w₂ (Ω - ω)‖_{X₁} ≤ C C_l S M` and `‖w₂ Ω‖_{X₁} ≤ C M`. -/
theorem exists_sourceNorm_weight_mainSource_sub_le :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x)) ≤
            ENNReal.ofReal (C * c * S * M) ∧
          sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤
            ENNReal.ofReal (C * M) := by
  obtain ⟨ν₁, C₀, hν₁, hν₁32, hC₀, hZ⟩ := exists_correctedSource_bounds
  set ν := min ν₁ (1 / 256) with hν
  set C := 56 + 28 * C₀ with hC
  refine ⟨ν, C, lt_min hν₁ (by norm_num), (min_le_left _ _).trans_lt hν₁32, by positivity,
    fun c S M ω φ hS hcS hω hlin ↦ ?_⟩
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hcS1 : c * (1 + S) < ν₁ := hcS.trans_le (min_le_left _ _)
  have hcS2 : c * (1 + S) < 1 / 256 := hcS.trans_le (min_le_right _ _)
  have hM0 : 0 ≤ M := nonneg_of_abs_le_mul_norm hlin
  obtain ⟨hZn, -, -⟩ := hZ hS hcS1 hM0 hω hlin
  set w := fun y : ℝ^2 ↦ radius c y * integratingFactor c y with hw
  set W := fun x : ℝ^2 ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x with hW
  -- the product `w₂ ω (r^{3/2} - 1)`
  have hprod : sourceNorm (fun y ↦ W y * (w y - 1)) ≤ ENNReal.ofReal (56 * c * S * M) := by
    have h := sourceNorm_mul_le (ω := W) (h := fun y ↦ w y - 1) (A := 2 * c * S) (Λ := 2 * c) hM0
      (by positivity) (by positivity) hω
      (fun y hy hy0 ↦ by
        have hωy : ω y ≠ 0 := fun h' ↦ hy0 (by simp [hW, h'])
        have hyS : ‖y‖ < S := by
          by_contra h'
          exact hωy (hS.support y hy.2.le (le_of_not_gt h'))
        have hy1 : y 1 ≤ S := (le_of_lt (lt_of_le_of_lt (le_abs_self _)
          ((abs_apply_le_norm y 1).trans_lt hyS)))
        exact (abs_radius_mul_integratingFactor_sub_one_le hc.le hy.2.le).trans
          (by nlinarith))
      (fun y hy z hz _ _ ↦ by
        rw [show w y - 1 - (w z - 1) = w y - w z by ring]
        exact abs_radius_mul_integratingFactor_sub_le hc.le hy.2.le hz.2.le)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : √(2 * c * S * (2 * c)) ≤ 2 * c * S := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_pos hc hc]
    nlinarith
  -- `w₂ Z`
  have hWZ := sourceNorm_weight_mul_le (by positivity) hZn
  have hSR : S ≤ cutoffRadius c 4 := (lt_cutoffRadius_of_mul_lt hc (by norm_num; nlinarith)).le
  have hEq : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x))
      (fun x ↦ W x * (w x - 1) - ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * correctedSource c φ x) quadrant := by
    intro x hx
    simp only
    rw [mainSource_sub_eq hS hSR hx.2.le]
    simp only [hW, hw]
    ring
  have hsub : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x)) ≤
      ENNReal.ofReal (56 * c * S * M + 28 * (C₀ * c * S * M)) := by
    rw [sourceNorm_congr hEq]
    exact sourceNorm_sub_le (by positivity) (by positivity) hprod hWZ
  have hfinal : 56 * c * S * M + 28 * (C₀ * c * S * M) = C * c * S * M := by rw [hC]; ring
  rw [hfinal] at hsub
  refine ⟨hsub, ?_⟩
  have hEq2 : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x)
      (fun x ↦ W x - -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x))) quadrant :=
    fun x _ ↦ by simp only [hW]; ring
  have hneg : sourceNorm (fun x ↦ -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x))) ≤
      ENNReal.ofReal (C * c * S * M) := by
    have h := sourceNorm_sub_le (f := fun _ ↦ 0)
      (g := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x))
      le_rfl (by positivity) (by
        refine sourceNorm_le_ofReal (fun x _ ↦ by simp) (fun x _ ↦ by simp)
          (fun x _ z _ ↦ by simp)) hsub
    simpa using h
  rw [sourceNorm_congr hEq2]
  refine (sourceNorm_sub_le hM0 (by positivity) hω hneg).trans (ENNReal.ofReal_le_ofReal ?_)
  have hC2 : 2 ≤ C := by rw [hC]; nlinarith
  have hcS' : c * S ≤ 1 / 2 := by nlinarith
  have h1 : C * c * S * M ≤ C * (1 / 2) * M := by
    calc C * c * S * M = C * (c * S) * M := by ring
      _ ≤ C * (1 / 2) * M := by gcongr
  nlinarith

/-! ### (6.42) with the gain of one order at the wall -/

/-- `u³ - 1 = s h` with `h = -c (u + 1/(1 + u))` when `u² = 1 - c s`, `u ≥ 0`: the factorization of
`r^{3/2} - 1` at the wall, `u = r^{1/2}`, `s = x₁`. -/
private theorem pow_three_sub_one_eq {c s u : ℝ} (hu : u ^ 2 = 1 - c * s) (hu0 : 0 ≤ u) :
    u ^ 2 * u - 1 = s * (-c * (u + 1 / (1 + u))) := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have hcs : c * s = 1 - u ^ 2 := by linarith
  calc u ^ 2 * u - 1 = -((1 - u ^ 2) * ((u * (1 + u) + 1) / (1 + u))) := by
        field_simp; ring
    _ = -((c * s) * ((u * (1 + u) + 1) / (1 + u))) := by rw [hcs]
    _ = s * (-c * (u + 1 / (1 + u))) := by field_simp

/-- `u ↦ u + 1/(1 + u)` is `1`-Lipschitz on `[0, ∞)`. -/
private theorem abs_add_inv_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(u + 1 / (1 + u)) - (v + 1 / (1 + v))| ≤ |u - v| := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have h2 : (0 : ℝ) < 1 + v := by linarith
  have e : (u + 1 / (1 + u)) - (v + 1 / (1 + v)) =
      (u - v) * (1 - 1 / ((1 + u) * (1 + v))) := by
    field_simp; ring
  have hq0 : 0 ≤ 1 - 1 / ((1 + u) * (1 + v)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hq1 : 1 - 1 / ((1 + u) * (1 + v)) ≤ 1 := by
    have : 0 ≤ 1 / ((1 + u) * (1 + v)) := by positivity
    linarith
  rw [e, abs_mul, abs_of_nonneg hq0]
  exact mul_le_of_le_one_right (abs_nonneg _) hq1

/-- `|√a - √b| ≤ |a - b|` for `a, b ≥ 1/4`. -/
private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b) :
    |√a - √b| ≤ |a - b| := by
  have hsa : 1 / 2 ≤ √a := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ha
  have hsb : 1 / 2 ≤ √b := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hb
  have e : a - b = (√a - √b) * (√a + √b) := by
    rw [show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring,
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < √a + √b)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

/-- **Part I, (6.42) with the gain of one order at the wall.** There are `ν < 1/32` and `C` such
that, whenever `φ` is the rescaled stream function of `ω` with support size `S`, `C_l (1 + S) < ν`,
`‖w₂ ω‖_{X₁} ≤ M`, `|ω(y)| ≤ M |y|` on the open upper half-plane and `‖x₁ ω‖_{X₁} ≤ M₁`, the main
source `Ω` of (6.40) satisfies `‖Ω - ω‖_{X₁} ≤ C C_l (S M + M₁)`, although `ω` itself need not lie
in `X₁` (a quadratic jet at the origin is allowed). Within the support
`Ω - ω = ω (r^{3/2} - 1) - Z`, and `r^{3/2} - 1 = x₁ h` with
`h = -C_l (r^{1/2} + 1/(1 + r^{1/2}))`, which is bounded by `2 C_l` and `C_l²`-Lipschitz there, so
`‖ω (r^{3/2} - 1)‖_{X₁} ≲ C_l ‖x₁ ω‖_{X₁}`; `Z` is bounded by Proposition 6.9 in the weighted class.
Part I, Section 6.4.9 (the estimate `‖f_err‖_{X₁} ≲ C_l S ‖|x|/⟨x⟩ f‖_{X₁}`), uses the weight
`|x|/⟨x⟩` in place of the wall distance `x₁`; the multiplier `(r^{3/2} - 1)/x₁` is Lipschitz,
while `(r^{3/2} - 1) ⟨x⟩/|x|` is not Lipschitz at the origin. -/
theorem exists_sourceNorm_mainSource_sub_le_of_height :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M M₁ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) → 0 ≤ M₁ →
        sourceNorm (fun x ↦ x 1 * ω x) ≤ ENNReal.ofReal M₁ →
        sourceNorm (fun x ↦ mainSource c ω φ x - ω x) ≤ ENNReal.ofReal (C * c * (S * M + M₁)) := by
  obtain ⟨ν₁, C₀, hν₁, hν₁32, hC₀, hZ⟩ := exists_correctedSource_bounds
  set ν := min ν₁ (1 / 256) with hν
  refine ⟨ν, 29 + C₀, lt_min hν₁ (by norm_num), (min_le_left _ _).trans_lt hν₁32, by positivity,
    fun c S M M₁ ω φ hS hcS hω hlin hM₁ hF ↦ ?_⟩
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hcS1 : c * (1 + S) < ν₁ := hcS.trans_le (min_le_left _ _)
  have hcS2 : c * (1 + S) < 1 / 256 := hcS.trans_le (min_le_right _ _)
  have hcS3 : c * S < 1 / 256 := by nlinarith
  have hc1 : c ≤ 1 / 2 := by nlinarith
  have hM0 : 0 ≤ M := nonneg_of_abs_le_mul_norm hlin
  obtain ⟨hZn, -, -⟩ := hZ hS hcS1 hM0 hω hlin
  have hSR : S ≤ cutoffRadius c 4 := (lt_cutoffRadius_of_mul_lt hc (by norm_num; nlinarith)).le
  set u := fun y : ℝ^2 ↦ integratingFactor c y with hu
  set h := fun y : ℝ^2 ↦ -c * (u y + 1 / (1 + u y)) with hh
  set F := fun x : ℝ^2 ↦ x 1 * ω x with hFdef
  -- the radius inside the support
  have hrad : ∀ y ∈ quadrant, ω y ≠ 0 → 1 / 4 ≤ radius c y := by
    intro y hy hy0
    have hyS : ‖y‖ < S := by
      by_contra h'
      exact hy0 (hS.support y hy.2.le (le_of_not_gt h'))
    have hy1 : y 1 ≤ S := (le_abs_self _).trans ((abs_apply_le_norm y 1).trans hyS.le)
    have : c * y 1 ≤ c * S := mul_le_mul_of_nonneg_left hy1 hc.le
    simp only [radius]
    linarith
  have hu0 : ∀ y, 0 ≤ u y := fun y ↦ Real.sqrt_nonneg _
  have hu1 : ∀ y : ℝ^2, 0 ≤ y 1 → u y ≤ 1 := fun y hy ↦ by
    simp only [hu, integratingFactor]
    exact Real.sqrt_le_one.mpr (by simp only [radius]; nlinarith [mul_nonneg hc.le hy])
  -- the multiplier
  have hhA : ∀ y ∈ quadrant, F y ≠ 0 → |h y| ≤ 2 * c := by
    intro y hy _
    have hq0 : 0 ≤ u y + 1 / (1 + u y) := by have := hu0 y; positivity
    have hq1 : 1 / (1 + u y) ≤ 1 := by
      rw [div_le_one (by linarith [hu0 y])]; linarith [hu0 y]
    rw [hh, abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg hq0]
    nlinarith [hu1 y hy.2.le]
  have hhΛ : ∀ y ∈ quadrant, ∀ z ∈ quadrant, F y ≠ 0 → F z ≠ 0 →
      |h y - h z| ≤ c ^ 2 * ‖y - z‖ := by
    intro y hy z hz hFy hFz
    have hωy : ω y ≠ 0 := fun h0 ↦ hFy (by simp [hFdef, h0])
    have hωz : ω z ≠ 0 := fun h0 ↦ hFz (by simp [hFdef, h0])
    have e : h y - h z = -c * ((u y + 1 / (1 + u y)) - (u z + 1 / (1 + u z))) := by
      simp only [hh]; ring
    rw [e, abs_mul, abs_neg, abs_of_pos hc]
    have h1 := abs_add_inv_sub_le (hu0 y) (hu0 z)
    have h2 : |u y - u z| ≤ |radius c y - radius c z| :=
      abs_sqrt_sub_sqrt_le (hrad y hy hωy) (hrad z hz hωz)
    have h3 : |radius c y - radius c z| ≤ c * ‖y - z‖ := by
      have hd : radius c y - radius c z = c * (z 1 - y 1) := by simp [radius]; ring
      rw [hd, abs_mul, abs_of_pos hc, abs_sub_comm]
      gcongr
      exact (abs_apply_le_norm (y - z) 1).trans_eq' (by simp)
    calc c * |(u y + 1 / (1 + u y)) - (u z + 1 / (1 + u z))| ≤ c * (c * ‖y - z‖) := by
          gcongr; exact h1.trans (h2.trans h3)
      _ = c ^ 2 * ‖y - z‖ := by ring
  have hprod := sourceNorm_mul_le (ω := F) (h := h) (A := 2 * c) (Λ := c ^ 2) hM₁
    (by positivity) (by positivity) hF hhA hhΛ
  have hsq : √(2 * c * c ^ 2) ≤ c := by
    rw [Real.sqrt_le_left hc.le]
    nlinarith [mul_pos hc hc]
  have hprod' : sourceNorm (fun y ↦ F y * h y) ≤ ENNReal.ofReal (29 * c * M₁) :=
    hprod.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  -- `Ω - ω = (x₁ ω) h - Z` on the quadrant
  have hEq : EqOn (fun x ↦ mainSource c ω φ x - ω x)
      (fun x ↦ F x * h x - correctedSource c φ x) quadrant := by
    intro x hx
    simp only
    rw [mainSource_sub_eq hS hSR hx.2.le]
    by_cases hωx : ω x = 0
    · simp [hFdef, hωx]
    have hr := hrad x hx hωx
    have hu2 : u x ^ 2 = 1 - c * x 1 := by
      simp only [hu, integratingFactor]
      rw [Real.sq_sqrt (by linarith)]
      simp [radius]
    have hw : radius c x * integratingFactor c x = u x ^ 2 * u x := by
      rw [hu2]; simp [hu, radius]
    rw [hw, pow_three_sub_one_eq hu2 (hu0 x)]
    simp only [hFdef, hh]
    ring
  rw [sourceNorm_congr hEq]
  refine (sourceNorm_sub_le (by positivity) (by positivity) hprod' hZn).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 29 * c * M₁ ≤ 29 * c * (S * M + M₁) := by
    have : 0 ≤ S * M := by positivity
    nlinarith
  have h2 : C₀ * c * S * M ≤ C₀ * c * (S * M + M₁) := by
    have : 0 ≤ C₀ * c * M₁ := by positivity
    nlinarith
  nlinarith

/-! ### The Hölder form of (6.42) -/

/-- The Hölder bound of the factor `ω (r^{3/2} - 1)` in `exists_abs_mainSource_sub_holder_le`. -/
private theorem abs_mul_radiusFactor_sub_holder_le {α c S M L C₀ : ℝ} {ω : ℝ^2 → ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c) (hS1 : 1 ≤ S) (hC₀ : 0 ≤ C₀) (hM0 : 0 ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ω y - ω z| ≤ L * ‖y - z‖ ^ α)
    (hωb : ∀ y : ℝ^2, 0 ≤ y 1 → |ω y| ≤ C₀ * M)
    (hwS : ∀ y : ℝ^2, 0 ≤ y 1 → ω y ≠ 0 →
      ‖y‖ < S ∧ |radius c y * integratingFactor c y - 1| ≤ 2 * c * S)
    {y z : ℝ^2} (hy : 0 ≤ y 1) (hz : 0 ≤ z 1) :
    |ω y * (radius c y * integratingFactor c y - 1) -
        ω z * (radius c z * integratingFactor c z - 1)| ≤
      (2 * c * S * L + 4 * C₀ * c * S * M) * ‖y - z‖ ^ α := by
  set w := fun y : ℝ^2 ↦ radius c y * integratingFactor c y with hw
  have ht0 : 0 ≤ ‖y - z‖ ^ α := by positivity
  have hLyz := hL y z hy hz
  by_cases hωy : ω y = 0
  · by_cases hωz : ω z = 0
    · rw [hωy, hωz]; simp only [zero_mul, sub_self, abs_zero]; positivity
    · have h2 := (hwS z hz hωz).2
      calc |ω y * (w y - 1) - ω z * (w z - 1)| = |ω y - ω z| * |w z - 1| := by
            rw [hωy, zero_mul, zero_sub, abs_neg, zero_sub, abs_neg, abs_mul]
        _ ≤ L * ‖y - z‖ ^ α * (2 * c * S) :=
            mul_le_mul hLyz h2 (abs_nonneg _) (by positivity)
        _ ≤ (2 * c * S * L + 4 * C₀ * c * S * M) * ‖y - z‖ ^ α := by
            have : 0 ≤ 4 * C₀ * c * S * M * ‖y - z‖ ^ α := by positivity
            nlinarith
  · by_cases hωz : ω z = 0
    · have h2 := (hwS y hy hωy).2
      calc |ω y * (w y - 1) - ω z * (w z - 1)| = |ω y - ω z| * |w y - 1| := by
            rw [hωz, zero_mul, sub_zero, sub_zero, abs_mul]
        _ ≤ L * ‖y - z‖ ^ α * (2 * c * S) :=
            mul_le_mul hLyz h2 (abs_nonneg _) (by positivity)
        _ ≤ (2 * c * S * L + 4 * C₀ * c * S * M) * ‖y - z‖ ^ α := by
            have : 0 ≤ 4 * C₀ * c * S * M * ‖y - z‖ ^ α := by positivity
            nlinarith
    · obtain ⟨hyS, h2⟩ := hwS y hy hωy
      have hzS := (hwS z hz hωz).1
      have ht2 : ‖y - z‖ ≤ 2 * S := by
        have := norm_sub_le y z
        linarith
      have hint := le_two_mul_rpow (norm_nonneg (y - z)) ht2 hS1 hα hα1
      have hwl := abs_radius_mul_integratingFactor_sub_le hc.le hy hz
      have hsplit : |ω y * (w y - 1) - ω z * (w z - 1)| ≤
          |ω y - ω z| * |w y - 1| + |ω z| * |w y - w z| := by
        rw [show ω y * (w y - 1) - ω z * (w z - 1) =
          (ω y - ω z) * (w y - 1) + ω z * (w y - w z) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (ω y - ω z), abs_mul (ω z)]
      have hb1 : |ω y - ω z| * |w y - 1| ≤ 2 * c * S * L * ‖y - z‖ ^ α :=
        calc |ω y - ω z| * |w y - 1| ≤ L * ‖y - z‖ ^ α * (2 * c * S) :=
              mul_le_mul hLyz h2 (abs_nonneg _) (by positivity)
          _ = 2 * c * S * L * ‖y - z‖ ^ α := by ring
      have hb2 : |ω z| * |w y - w z| ≤ 4 * C₀ * c * S * M * ‖y - z‖ ^ α :=
        calc |ω z| * |w y - w z| ≤ C₀ * M * (2 * c * (2 * S * ‖y - z‖ ^ α)) := by
              refine mul_le_mul (hωb z hz) (hwl.trans ?_) (abs_nonneg _) (by positivity)
              gcongr
          _ = 4 * C₀ * c * S * M * ‖y - z‖ ^ α := by ring
      calc |ω y * (w y - 1) - ω z * (w z - 1)|
          ≤ |ω y - ω z| * |w y - 1| + |ω z| * |w y - w z| := hsplit
        _ ≤ 2 * c * S * L * ‖y - z‖ ^ α + 4 * C₀ * c * S * M * ‖y - z‖ ^ α :=
            add_le_add hb1 hb2
        _ = (2 * c * S * L + 4 * C₀ * c * S * M) * ‖y - z‖ ^ α := by ring

/-- **Part I, (6.42), the Hölder form.** There are `ν < 1/32` and `C` such that, whenever `φ` is
the rescaled stream function of `ω` with support size `S`, `C_l (1 + S) < ν`, `‖w₂ ω‖_{X₁} ≤ M`,
`|ω(y)| ≤ M |y|` on the open upper half-plane and `|ω(y) - ω(z)| ≤ L |y - z|^α` on the closed upper
half-plane (`0 < α ≤ 1`), then on the closed upper half-plane `|Ω - ω| ≤ C C_l S M`,
`|(Ω - ω)(y) - (Ω - ω)(z)| ≤ C C_l S (L + M) |y - z|^α` and
`|Ω(y) - Ω(z)| ≤ C (L + M) |y - z|^α`, `Ω` the main source of (6.40). The weighted and the
linear bounds hold for every `X₁` source `ω` (with `28 M` in place of `M`,
`sourceNorm_weight_mul_le`); the global Hölder bound does not follow from `X₁`. -/
theorem exists_abs_mainSource_sub_holder_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M L : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ω y - ω z| ≤ L * ‖y - z‖ ^ α) →
        (∀ y : ℝ^2, 0 ≤ y 1 → |mainSource c ω φ y - ω y| ≤ C * c * S * M) ∧
        (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
          |(mainSource c ω φ y - ω y) - (mainSource c ω φ z - ω z)| ≤
            C * c * S * (L + M) * ‖y - z‖ ^ α) ∧
        ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
          |mainSource c ω φ y - mainSource c ω φ z| ≤ C * (L + M) * ‖y - z‖ ^ α := by
  obtain ⟨ν₁, C₀, hν₁, hν₁32, hC₀, hZ⟩ := exists_correctedSource_bounds
  set ν := min ν₁ (1 / 256) with hν
  set K := 3 + 6 * C₀ with hK
  set C := K + 1 with hC
  refine ⟨ν, C, lt_min hν₁ (by norm_num), (min_le_left _ _).trans_lt hν₁32, by positivity,
    fun c S M L ω φ hS hcS hω hlin hL ↦ ?_⟩
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hcS1 : c * (1 + S) < ν₁ := hcS.trans_le (min_le_left _ _)
  have hcS2 : c * (1 + S) < 1 / 256 := hcS.trans_le (min_le_right _ _)
  have hcSle : c * S ≤ 1 := by nlinarith
  have hM0 : 0 ≤ M := nonneg_of_abs_le_mul_norm hlin
  have hL0 : 0 ≤ L := by
    have h := hL 0 (EuclideanSpace.single 1 1) (by simp) (by simp)
    rw [zero_sub, norm_neg, PiLp.norm_single, norm_one, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  obtain ⟨hZn, hZd, hωb⟩ := hZ hS hcS1 hM0 hω hlin
  have hSR : S ≤ cutoffRadius c 4 := (lt_cutoffRadius_of_mul_lt hc (by norm_num; nlinarith)).le
  set w := fun y : ℝ^2 ↦ radius c y * integratingFactor c y with hw
  set Z := correctedSource c φ with hZdef
  set A := C₀ * c * S * M with hA
  have hA0 : 0 ≤ A := by positivity
  -- `Z = χ₄ Ω† - Ω`: continuity and oddness
  have hZeq : ∀ x, Z x = localCutoff c 4 x * weightedVorticity c ω x - mainSource c ω φ x :=
    fun x ↦ by simp only [hZdef, mainSource]; ring
  have hZc : Continuous Z := by
    have h1 : Continuous (localCutoff c 4) := (contDiff_localCutoff c 4 0).continuous
    have hr : Continuous (radius c) := by unfold radius; fun_prop
    have h2 : Continuous (fun x ↦ radius c x * integratingFactor c x) :=
      hr.mul (Real.continuous_sqrt.comp hr)
    have h3 : Continuous (weightedVorticity c ω) := hS.continuous.mul h2
    have : Z = fun x ↦ localCutoff c 4 x * weightedVorticity c ω x - mainSource c ω φ x :=
      funext hZeq
    rw [this]
    exact (h1.mul h3).sub (continuous_mainSource hS)
  have hZodd : ∀ x : ℝ^2, 0 ≤ x 1 → Z (𝐑 0 x) = -Z x := by
    intro x hx
    rw [hZeq, hZeq, localizedVorticity_coordinateReflection hS.odd hx,
      mainSource_coordinateReflection hS hx]
    ring
  -- the sup bound of `Z` on the closed half-plane
  have hgw : ∀ x ∈ quadrant, 1 ≤ growWeight 0 x := by
    intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ by
      have h1 : 0 < x 0 := hx.1
      rw [h] at h1
      exact lt_irrefl _ h1
    rcases le_total ‖x‖ 1 with h1 | h1
    · exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 h1 (by norm_num)).trans
        (rpow_le_growWeight_zero hx)
    · exact (Real.one_le_rpow h1 (by norm_num)).trans (rpow_le_growWeight_zero' x)
  have hZQ : ∀ x ∈ quadrant, |Z x| ≤ A := by
    intro x hx
    have h := (abs_mul_le_of_sourceNorm_le (by positivity) hZn hx).2
    calc |Z x| = |Z x| * 1 := (mul_one _).symm
      _ ≤ |Z x| * growWeight 0 x := mul_le_mul_of_nonneg_left (hgw x hx) (abs_nonneg _)
      _ ≤ A := h
  have hZH : ∀ x : ℝ^2, 0 < x 1 → |Z x| ≤ A := by
    intro x hx
    rcases lt_trichotomy (x 0) 0 with h0 | h0 | h0
    · have hm : 𝐑 0 x ∈ quadrant := by
        refine ⟨?_, ?_⟩
        · rw [PDE.Common.coordinateReflection_apply_same]; linarith
        · rwa [coordinateReflection_zero_apply_one]
      have := hZQ _ hm
      rwa [hZodd x hx.le, abs_neg] at this
    · have he : 𝐑 0 x = x := coordinateReflection_zero_eq_self h0
      have h2 := hZodd x hx.le
      rw [he] at h2
      have : Z x = 0 := by linarith
      rw [this, abs_zero]; exact hA0
    · exact hZQ x ⟨h0, hx⟩
  have hZb : ∀ x : ℝ^2, 0 ≤ x 1 → |Z x| ≤ A := fun x hx ↦
    le_of_forall_upper (F := fun y ↦ |Z y|) (G := fun _ ↦ A) (hZc.abs.continuousOn) hx
      continuousAt_const hZH
  -- the Lipschitz bound of `Z` on the closed half-plane
  have hZdiff : Differentiable ℝ Z := by
    have hL : ContDiff ℝ 1 (PDE.laplacian correctionProfile) :=
      ContDiff.coordinate_laplacian (contDiff_correctionProfile 3) (by norm_num)
    have hφ := hS.stream.contDiff
    have h : ContDiff ℝ 1 (correctedSource c φ) := by
      unfold correctedSource
      exact (contDiff_commutatorSource hc (by norm_num) hφ).add
        ((contDiff_potentialSource hc (by norm_num) hφ).of_le (by norm_num)) |>.sub
          (contDiff_const.mul hL.neg)
    exact h.differentiable one_ne_zero
  have hconv : Convex ℝ {y : ℝ^2 | 0 ≤ y 1} :=
    convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0
  have hZlip : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |Z y - Z z| ≤ C₀ * c * M * ‖y - z‖ := by
    intro y z hy hz
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hZdiff x)
      (fun x hx ↦ hZd x hx) hz hy
    rwa [Real.norm_eq_abs] at h
  have hZhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |Z y - Z z| ≤ 2 * A * ‖y - z‖ ^ α := by
    intro y z hy hz
    refine le_two_mul_rpow_of_min hA0 ?_ (norm_nonneg _) hα hα1 ?_
      (hZlip y z hy hz)
    · rw [hA]
      calc C₀ * c * M = C₀ * c * M * 1 := (mul_one _).symm
        _ ≤ C₀ * c * M * S := by gcongr
        _ = C₀ * c * S * M := by ring
    · calc |Z y - Z z| ≤ |Z y| + |Z z| := abs_sub _ _
        _ ≤ A + A := add_le_add (hZb y hy) (hZb z hz)
        _ = 2 * A := by ring
  -- the factor `ω (r^{3/2} - 1)`
  have hwS : ∀ y : ℝ^2, 0 ≤ y 1 → ω y ≠ 0 → ‖y‖ < S ∧ |w y - 1| ≤ 2 * c * S := by
    intro y hy hωy
    have hyS : ‖y‖ < S := by
      by_contra h'
      exact hωy (hS.support y hy (le_of_not_gt h'))
    have hy1 : y 1 ≤ S :=
      le_of_lt (lt_of_le_of_lt (le_abs_self _) ((abs_apply_le_norm y 1).trans_lt hyS))
    exact ⟨hyS, (abs_radius_mul_integratingFactor_sub_one_le hc.le hy).trans (by nlinarith)⟩
  have hPsup : ∀ y : ℝ^2, 0 ≤ y 1 → |ω y * (w y - 1)| ≤ 2 * C₀ * c * S * M := by
    intro y hy
    by_cases hωy : ω y = 0
    · rw [hωy, zero_mul, abs_zero]; positivity
    rw [abs_mul]
    have h1 := hωb y hy
    have h2 := (hwS y hy hωy).2
    calc |ω y| * |w y - 1| ≤ C₀ * M * (2 * c * S) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * C₀ * c * S * M := by ring
  have hPhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |ω y * (w y - 1) - ω z * (w z - 1)| ≤
        (2 * c * S * L + 4 * C₀ * c * S * M) * ‖y - z‖ ^ α := fun y z hy hz ↦
    abs_mul_radiusFactor_sub_holder_le hα hα1 hc hS1 hC₀ hM0 hL0 hL hωb hwS hy hz
  -- assembling
  have hD : ∀ y : ℝ^2, 0 ≤ y 1 → mainSource c ω φ y - ω y = ω y * (w y - 1) - Z y :=
    fun y hy ↦ mainSource_sub_eq hS hSR hy
  have hDsup : ∀ y : ℝ^2, 0 ≤ y 1 → |mainSource c ω φ y - ω y| ≤ C * c * S * M := by
    intro y hy
    rw [hD y hy]
    calc |ω y * (w y - 1) - Z y| ≤ |ω y * (w y - 1)| + |Z y| := abs_sub _ _
      _ ≤ 2 * C₀ * c * S * M + C₀ * c * S * M := add_le_add (hPsup y hy) (hZb y hy)
      _ ≤ C * c * S * M := by
          rw [hC, hK]
          have : 0 ≤ C₀ * c * S * M := by positivity
          have : 0 ≤ c * S * M := by positivity
          nlinarith
  have hDhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(mainSource c ω φ y - ω y) - (mainSource c ω φ z - ω z)| ≤
        K * c * S * (L + M) * ‖y - z‖ ^ α := by
    intro y z hy hz
    rw [hD y hy, hD z hz]
    have ht0 : 0 ≤ ‖y - z‖ ^ α := by positivity
    calc |ω y * (w y - 1) - Z y - (ω z * (w z - 1) - Z z)|
        ≤ |ω y * (w y - 1) - ω z * (w z - 1)| + |Z y - Z z| := by
          rw [show ω y * (w y - 1) - Z y - (ω z * (w z - 1) - Z z) =
            (ω y * (w y - 1) - ω z * (w z - 1)) - (Z y - Z z) by ring]
          exact abs_sub _ _
      _ ≤ (2 * c * S * L + 4 * C₀ * c * S * M) * ‖y - z‖ ^ α + 2 * A * ‖y - z‖ ^ α :=
          add_le_add (hPhol y z hy hz) (hZhol y z hy hz)
      _ ≤ K * c * S * (L + M) * ‖y - z‖ ^ α := by
          rw [hA, hK]
          have h1 : 0 ≤ c * S * L * ‖y - z‖ ^ α := by positivity
          have h2 : 0 ≤ C₀ * c * S * M * ‖y - z‖ ^ α := by positivity
          have h3 : 0 ≤ c * S * M * ‖y - z‖ ^ α := by positivity
          have h4 : 0 ≤ C₀ * c * S * L * ‖y - z‖ ^ α := by positivity
          nlinarith
  have hKC : 0 ≤ K := by rw [hK]; positivity
  refine ⟨hDsup, fun y z hy hz ↦ (hDhol y z hy hz).trans ?_, fun y z hy hz ↦ ?_⟩
  · have h0 : 0 ≤ c * S * (L + M) * ‖y - z‖ ^ α := by positivity
    calc K * c * S * (L + M) * ‖y - z‖ ^ α = K * (c * S * (L + M) * ‖y - z‖ ^ α) := by ring
      _ ≤ C * (c * S * (L + M) * ‖y - z‖ ^ α) := by gcongr; rw [hC]; linarith
      _ = C * c * S * (L + M) * ‖y - z‖ ^ α := by ring
  have ht0 : 0 ≤ ‖y - z‖ ^ α := by positivity
  have h1 := hDhol y z hy hz
  have h2 := hL y z hy hz
  have hsplit : |mainSource c ω φ y - mainSource c ω φ z| ≤
      |(mainSource c ω φ y - ω y) - (mainSource c ω φ z - ω z)| + |ω y - ω z| := by
    rw [show mainSource c ω φ y - mainSource c ω φ z =
      ((mainSource c ω φ y - ω y) - (mainSource c ω φ z - ω z)) + (ω y - ω z) by ring]
    exact abs_add_le _ _
  have hcS' : K * c * S * (L + M) * ‖y - z‖ ^ α ≤ K * (L + M) * ‖y - z‖ ^ α := by
    have h0 : 0 ≤ K * (L + M) * ‖y - z‖ ^ α := by positivity
    calc K * c * S * (L + M) * ‖y - z‖ ^ α = (c * S) * (K * (L + M) * ‖y - z‖ ^ α) := by ring
      _ ≤ 1 * (K * (L + M) * ‖y - z‖ ^ α) := by gcongr
      _ = K * (L + M) * ‖y - z‖ ^ α := one_mul _
  have hM' : 0 ≤ M * ‖y - z‖ ^ α := by positivity
  calc |mainSource c ω φ y - mainSource c ω φ z|
      ≤ K * c * S * (L + M) * ‖y - z‖ ^ α + L * ‖y - z‖ ^ α :=
        hsplit.trans (add_le_add h1 h2)
    _ ≤ K * (L + M) * ‖y - z‖ ^ α + L * ‖y - z‖ ^ α := by linarith
    _ ≤ C * (L + M) * ‖y - z‖ ^ α := by rw [hC]; nlinarith

end Euler.BoundaryBlowup
