/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StOperator
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Complex.Exponential

/-!
# The scalar integrals behind the symbol: `∫ |z|^{-(3+2α)} (cos (z·ξ) - 1 + (z·ξ)²/2) dz`

## Motivation

After the exchange of integrals the symbol of `(-Δ)^α` is an integral over the increment `z`
that depends on the frequency `ξ`. This module evaluates it: the cosine part is
`|ξ|^{2α} c_α` and the sine part vanishes. It serves the symbol of the operator, in the
analogue with fractional dissipation (question `unforced`). The cell layer of the unforced
equations also reaches it.

## The idea

For `ξ ≠ 0` a reflection `R` maps `ξ/|ξ|` to the first basis vector, so `z·ξ = |ξ| (Rz)₁`.
The substitution `w = |ξ| R z` keeps the norm up to the factor `|ξ|` and turns the cosine
integrand into `|ξ|^{3+2α}` times the integrand of `c_α` at `w`; the volume gives `|ξ|⁻³`.
What remains is `|ξ|^{2α} c_α`. For the sine part, `|sin t - t|` is at most `2|t|³` and at
most `2|t|`, which makes the integrand integrable near zero and at infinity when
`1 < α < 3/2`; it is odd in `z`, so its integral is zero.

## Main results

* **all** `Breakdown.symbolScalar`: `NormalizerStatement` implies `SymbolScalarStatement`: for
  `1 < α < 3/2` and every `ξ`, the two integrands are integrable,
  `∫ ‖z‖^{-(3+2α)} (cos ⟨z, ξ⟩ - 1 + ⟨z, ξ⟩²/2) dz = ‖ξ‖^{2α} fractionalNormalizer α`, and
  `∫ ‖z‖^{-(3+2α)} (sin ⟨z, ξ⟩ - ⟨z, ξ⟩) dz = 0`.

The 8 private declarations are the isometry that turns `ξ` to the first axis, the rescaling
of the cosine integrand, the cosine part, the two bounds of `sin t - t`, a comparison of
powers, and the integrability and the vanishing of the sine part.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StOperator`. The theorem is used
in 9 other modules, among them `NavierStokes.Unforced.Frac.OpExports` (for `Breakdown.symbol`),
`NavierStokes.Unforced.Frac.RegPowerPhysPower` and `NavierStokes.Unforced.Frac.TorusExports`.

## What stays open

Nothing beyond the hypothesis `Breakdown.NormalizerStatement`, which `Breakdown.normalizer`
proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Real Module

noncomputable section

namespace Breakdown

namespace FracInternal

private lemma scalarCoordIsometry (ξ : Space) (hξ : ξ ≠ 0) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, ∀ z : Space, inner ℝ z ξ = ‖ξ‖ * (R z) 0 := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  set u : Space := ‖ξ‖⁻¹ • ξ with hu_def
  set e : Space := EuclideanSpace.single 0 1 with he_def
  have hue : ‖u‖ = ‖e‖ := by
    simp [hu_def, he_def, norm_smul, hn]
  obtain ⟨ρ, hρu⟩ : ∃ ρ : Space ≃ₗᵢ[ℝ] Space, ρ u = e := ⟨_, Submodule.reflection_sub hue⟩
  refine ⟨ρ, fun z => ?_⟩
  have h1 : (ρ z) 0 = inner ℝ (ρ z) e := by
    simp [he_def, EuclideanSpace.inner_single_right]
  have h2 : inner ℝ (ρ z) e = inner ℝ z u := by
    rw [← hρu, LinearIsometryEquiv.inner_map_map]
  rw [h1, h2, hu_def, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

private lemma scalarCosRescale (α : ℝ) (ξ : Space) (hξ : ξ ≠ 0) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, ∀ z : Space,
      ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (inner ℝ z ξ) - 1 + (inner ℝ z ξ) ^ 2 / 2) =
        ‖ξ‖ ^ (3 + 2 * α) * (‖‖ξ‖ • R z‖ ^ (-(3 + 2 * α)) *
          (Real.cos ((‖ξ‖ • R z) 0) - 1 + ((‖ξ‖ • R z) 0) ^ 2 / 2)) := by
  obtain ⟨R, hR⟩ := scalarCoordIsometry ξ hξ
  refine ⟨R, fun z => ?_⟩
  have hc : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hone : ‖ξ‖ ^ (3 + 2 * α) * ‖ξ‖ ^ (-(3 + 2 * α)) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  rw [hR z, norm_smul, norm_norm, R.norm_map, PiLp.smul_apply, smul_eq_mul,
    Real.mul_rpow hc.le (norm_nonneg _), mul_assoc (‖ξ‖ ^ (-(3 + 2 * α))),
    ← mul_assoc (‖ξ‖ ^ (3 + 2 * α)), hone, one_mul]

private lemma scalarCosPart (h0 : NormalizerStatement) (α : ℝ) (h1 : 1 < α) (h2 : α < 3 / 2)
    (ξ : Space) :
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) *
      (Real.cos (inner ℝ z ξ) - 1 + (inner ℝ z ξ) ^ 2 / 2)) ∧
    ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (inner ℝ z ξ) - 1 + (inner ℝ z ξ) ^ 2 / 2) =
      ‖ξ‖ ^ (2 * α) * fractionalNormalizer α := by
  obtain ⟨hint, -⟩ := h0 α h1 (by linarith)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hα : 2 * α ≠ 0 := by intro h; linarith
    simp [Real.zero_rpow hα]
  · obtain ⟨R, hR⟩ := scalarCosRescale α ξ hξ
    have hc : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    set H : Space → ℝ := fun v => ‖v‖ ^ (-(3 + 2 * α)) * (Real.cos (v 0) - 1 + (v 0) ^ 2 / 2)
      with hH
    have hfun : (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) *
        (Real.cos (inner ℝ z ξ) - 1 + (inner ℝ z ξ) ^ 2 / 2)) =
        (fun w => ‖ξ‖ ^ (3 + 2 * α) * H (‖ξ‖ • w)) ∘ R := by
      funext z
      exact hR z
    have hmp := R.measurePreserving
    rw [hfun]
    refine ⟨hmp.integrable_comp_of_integrable ((hint.comp_smul hc.ne').const_mul _), ?_⟩
    rw [Function.comp_def, hmp.integral_comp R.toHomeomorph.measurableEmbedding
      (fun w => ‖ξ‖ ^ (3 + 2 * α) * H (‖ξ‖ • w))]
    rw [integral_const_mul, Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
      abs_of_pos (by positivity)]
    show _ = ‖ξ‖ ^ (2 * α) * ∫ x, H x
    have hsplit : ‖ξ‖ ^ (3 + 2 * α) = ‖ξ‖ ^ 3 * ‖ξ‖ ^ (2 * α) := by
      rw [Real.rpow_add hc, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (‖ξ‖ ^ 3 : ℝ) ≠ 0 := by positivity
    rw [hsplit]
    field_simp

private lemma scalarSinIntegrable (α : ℝ) (h1 : 1 < α) (h2 : α < 3 / 2) (ξ : Space) :
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) *
      (Real.sin (inner ℝ z ξ) - inner ℝ z ξ)) := by
  have hcont : Continuous (fun z : Space => Real.sin (inner ℝ z ξ) - inner ℝ z ξ) :=
    (Real.continuous_sin.comp (continuous_id.inner continuous_const)).sub
      (continuous_id.inner continuous_const)
  have hmeas : AEStronglyMeasurable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) *
      (Real.sin (inner ℝ z ξ) - inner ℝ z ξ)) volume :=
    ((measurable_norm.pow_const _).mul hcont.measurable).aestronglyMeasurable
  have hbound : ∀ z : Space, ‖‖z‖ ^ (-(3 + 2 * α)) * (Real.sin (inner ℝ z ξ) - inner ℝ z ξ)‖ ≤
      ‖z‖ ^ (-(3 + 2 * α)) * |Real.sin (inner ℝ z ξ) - inner ℝ z ξ| := by
    intro z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  have hin : ∀ z : Space, |inner ℝ z ξ| ≤ ‖z‖ * ‖ξ‖ := fun z => abs_real_inner_le_norm z ξ
  have hnear : IntegrableOn (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) *
      (Real.sin (inner ℝ z ξ) - inner ℝ z ξ)) (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 2 * ‖ξ‖ ^ 3) (α := 2 * α)
      (by simp) (by simp; linarith)
      (ae_of_all _ fun z => ?_) hmeas
    have key : ‖z‖ ^ (-(3 + 2 * α)) * ‖z‖ ^ (3 : ℕ) = ‖z‖ ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg z) (by push_cast; intro h; linarith)]
      congr 1
      push_cast
      ring
    calc _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * |Real.sin (inner ℝ z ξ) - inner ℝ z ξ| := hbound z
      _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * (2 * (‖z‖ * ‖ξ‖) ^ 3) :=
          mul_le_mul_of_nonneg_left ((abs_sin_sub_self_le_cube _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hin z) 3) (by norm_num)))
            (Real.rpow_nonneg (norm_nonneg z) _)
      _ = 2 * ‖ξ‖ ^ 3 * (‖z‖ ^ (-(3 + 2 * α)) * ‖z‖ ^ (3 : ℕ)) := by ring
      _ = 2 * ‖ξ‖ ^ 3 * ‖z‖ ^ (-(2 * α)) := by rw [key]
  have hfar : IntegrableOn (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) *
      (Real.sin (inner ℝ z ξ) - inner ℝ z ξ)) (Metric.ball (0 : Space) 1)ᶜ volume := by
    have hr : (finrank ℝ Space : ℝ) < 2 + 2 * α := by
      simp; linarith
    have hg := ((integrable_one_add_norm (μ := (volume : Measure Space)) hr).const_mul
      (2 * ‖ξ‖ * 2 ^ (2 + 2 * α))).integrableOn (s := (Metric.ball (0 : Space) 1)ᶜ)
    refine hg.mono' hmeas.restrict
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet.compl fun z hz => ?_)
    have hz1 : 1 ≤ ‖z‖ := by simpa using hz
    have hz0 : 0 < ‖z‖ := by linarith
    have hpow : ‖z‖ ^ (-(2 + 2 * α)) = ‖z‖ ^ (-(3 + 2 * α)) * ‖z‖ := by
      rw [show -(2 + 2 * α) = -(3 + 2 * α) + 1 by ring, Real.rpow_add hz0, Real.rpow_one]
    calc _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * |Real.sin (inner ℝ z ξ) - inner ℝ z ξ| := hbound z
      _ ≤ ‖z‖ ^ (-(3 + 2 * α)) * (2 * (‖z‖ * ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left ((abs_sin_sub_self_le_two_mul _).trans
            (mul_le_mul_of_nonneg_left (hin z) (by norm_num))) (Real.rpow_nonneg (norm_nonneg z) _)
      _ = 2 * ‖ξ‖ * ‖z‖ ^ (-(2 + 2 * α)) := by rw [hpow]; ring
      _ ≤ 2 * ‖ξ‖ * (2 ^ (2 + 2 * α) * (1 + ‖z‖) ^ (-(2 + 2 * α))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_mul_one_add_rpow _ _ hz1 (by linarith)) (by positivity)
      _ = 2 * ‖ξ‖ * 2 ^ (2 + 2 * α) * (1 + ‖z‖) ^ (-(2 + 2 * α)) := by ring
  have hall := hnear.union hfar
  rwa [Set.union_compl_self, integrableOn_univ] at hall

private lemma scalarSinIntegral (α : ℝ) (ξ : Space) :
    ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) * (Real.sin (inner ℝ z ξ) - inner ℝ z ξ) = 0 := by
  set F : Space → ℝ := fun z => ‖z‖ ^ (-(3 + 2 * α)) * (Real.sin (inner ℝ z ξ) - inner ℝ z ξ)
    with hF
  have hodd : ∀ z, F (-z) = -F z := by
    intro z
    simp only [hF, norm_neg, inner_neg_left, Real.sin_neg]
    ring
  let N : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have hN : ∀ z, N z = -z := fun z => rfl
  have h := N.measurePreserving.integral_comp N.toHomeomorph.measurableEmbedding F
  simp only [hN, hodd, integral_neg] at h
  linarith

end FracInternal

open FracInternal in
theorem symbolScalar (h0 : NormalizerStatement) : SymbolScalarStatement := by
  intro α h1 h2 ξ
  obtain ⟨hc1, hc2⟩ := scalarCosPart h0 α h1 h2 ξ
  exact ⟨hc1, hc2, scalarSinIntegrable α h1 h2 ξ, scalarSinIntegral α ξ⟩

end Breakdown
