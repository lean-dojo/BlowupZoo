/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RawCongr
import BoussinesqBlowup.TowerEstimates.Reduced

public import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack

/-!
# The coefficient along a run and the initial run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `Cof_deriv_along_aux_frameE2`: `d e₂(ψ) / dψ = e₂(ψ)^⊥`.
* `initial_partialRun_aux_seed`: The gradient at the origin of the initial phase `phaseDatum B M` is
  the seed direction of the background.
* `initial_partialRun_aux_polar`: Polar form of a nonzero planar vector through `Complex.arg`.
* `initial_partialRun_aux_inner`: The inner product in coordinates:
  `(a e₀ + b e₁) · (c e₀ + d e₁) = a c + b d`.
* `initial_partialRun_aux_childC_one`: The initial child coefficient for a parent wave vector
  `v ≠ 0`, with the child frame chosen from the angle of `v`, equals `-ψ₀`.
* `initial_partialRun_aux_childC_zero`: The initial child coefficient in the case `k = 0` with the
  zero frame angle equals `0`.
* `initial_partialRun_aux_hasDerivWithinAt`: Every function has every derivative within a set with
  at most one point.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer ReducedSystem

/-- `d e₂(ψ) / dψ = e₂(ψ)^⊥`. -/
theorem Cof_deriv_along_aux_frameE2 (ψ : ℝ) :
    HasDerivAt (fun x ↦ frameE2 x) (perp (frameE2 ψ)) ψ := by
  have h : HasDerivAt (fun x ↦ frameE2 x) ((-Real.cos ψ) • (e 0 : R2) +
      (-Real.sin ψ) • (e 1 : R2)) ψ := by
    unfold frameE2
    exact ((Real.hasDerivAt_sin ψ).neg.smul_const (e 0)).add
        ((Real.hasDerivAt_cos ψ).smul_const (e 1))
  have hp : perp (frameE2 ψ) = (-Real.cos ψ) • (e 0 : R2) + (-Real.sin ψ) • (e 1 : R2) := by
    ext i
    fin_cases i <;> simp [perp, frameE2, e]
  rw [hp]
  exact h

/-- The gradient at the origin of the initial phase `phaseDatum B M` is the seed direction of the
background. -/
theorem initial_partialRun_aux_seed (B : Background) (M : ℕ) (hM : 1 ≤ M) :
    (pd 0 (Analysis.Poly.eval (phaseDatum B M)) 0) • e 0 +
      (pd 1 (Analysis.Poly.eval (phaseDatum B M)) 0) • e 1 =
      B.seedDir := by
  rw [← TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
  unfold phaseDatum Analysis.Poly.linVec
  ext i
  fin_cases i <;> simp [Analysis.jet_linForm, hM]

/-- Polar form of a nonzero planar vector through `Complex.arg`. -/
theorem initial_partialRun_aux_polar (v : R2) (hv : v ≠ 0) :
    v 0 = ‖v‖ * Real.cos (Complex.arg ⟨v 0, v 1⟩) ∧
    v 1 = ‖v‖ * Real.sin (Complex.arg ⟨v 0, v 1⟩) := by
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hnorm : ‖z‖ = ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, hz, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hz0 : z ≠ 0 := by
    intro h; apply hn; rw [← hnorm, h, norm_zero]
  have hre : z.re = v 0 := rfl
  have him : z.im = v 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [Complex.cos_arg hz0, hnorm, hre, mul_div_cancel₀ _ hn]
  · rw [Complex.sin_arg, hnorm, him, mul_div_cancel₀ _ hn]

/-- The inner product in coordinates: `(a e₀ + b e₁) · (c e₀ + d e₁) = a c + b d`. -/
theorem initial_partialRun_aux_inner (a b c d : ℝ) :
    inner ℝ (a • e 0 + b • e 1 : R2) (c • e 0 + d • e 1) = a * c + b * d := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]
  ring

/-- The initial child coefficient for a parent wave vector `v ≠ 0`, with the child frame chosen from
the angle of `v`, equals `-ψ₀`. -/
theorem initial_partialRun_aux_childC_one (v : R2) (hv : v ≠ 0) (ψ₀ : ℝ) :
    ψ₀ * inner ℝ (frameE1 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2) -
        (1 : ℝ) • frameE2 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2)) (‖v‖⁻¹ • v) /
      inner ℝ (perp (frameE1 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2) -
        (1 : ℝ) • frameE2 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2))) (‖v‖⁻¹ • v) = -(1 * ψ₀) := by
  obtain ⟨h0, h1⟩ := initial_partialRun_aux_polar v hv
  set φ := Complex.arg (⟨v 0, v 1⟩ : ℂ)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hv' : ‖v‖⁻¹ • v = Real.cos φ • e 0 + Real.sin φ • e 1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, e, PiLp.add_apply,
          PiLp.single_eq_same, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
          PiLp.single_eq_of_ne, mul_zero, add_zero]; rw [h0]; field_simp
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, e, PiLp.add_apply, ne_eq,
          one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
          PiLp.single_eq_same, mul_one, zero_add]; rw [h1]; field_simp
  have hseed : frameE1 (φ - Real.pi / 2) - (1 : ℝ) • frameE2 (φ - Real.pi / 2) =
      (Real.sin φ - Real.cos φ) • e 0 + (-Real.cos φ - Real.sin φ) • e 1 := by
    simp only [frameE1, frameE2, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, one_smul]
    module
  have hc2 := Real.sin_sq_add_cos_sq φ
  have hnum : (Real.sin φ - Real.cos φ) * Real.cos φ + (-Real.cos φ - Real.sin φ) *
      Real.sin φ = -1 := by
    linarith
  have hden : -(-Real.cos φ - Real.sin φ) * Real.cos φ + (Real.sin φ - Real.cos φ) *
      Real.sin φ = 1 := by
    linarith
  rw [hv', hseed, perp_smul_e_add_smul_e, initial_partialRun_aux_inner,
      initial_partialRun_aux_inner, hnum,
    hden]
  ring

/-- The initial child coefficient in the case `k = 0` with the zero frame angle equals `0`. -/
theorem initial_partialRun_aux_childC_zero (ψ₀ a : ℝ) (ha : a = 0) :
    ψ₀ * inner ℝ (frameE1 a - (0 : ℝ) • frameE2 a) (‖frameE2 0‖⁻¹ • frameE2 0) /
      inner ℝ (perp (frameE1 a - (0 : ℝ) • frameE2 a)) (‖frameE2 0‖⁻¹ • frameE2 0) = -(0 * ψ₀) := by
  subst ha
  simp only [frameE1, frameE2, perp, Real.cos_zero, Real.sin_zero, zero_smul, sub_zero,
      one_smul, neg_zero,
    zero_add, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [dotProduct]

/-- Every function has every derivative within a set with at most one point. -/
theorem initial_partialRun_aux_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F)
    (f' : F) {s : Set ℝ} (hs : s.Subsingleton) (x : ℝ) : HasDerivWithinAt f f' s x :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_subsingleton hs)

end Tower
end Evolution
end BoussinesqBlowup
