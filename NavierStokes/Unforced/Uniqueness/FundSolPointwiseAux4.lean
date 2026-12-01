/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux3

/-!
# Replacing the Newtonian kernel by the potential of a mollifier: the two error estimates

## Motivation

The pointwise formula for the second derivatives of a potential is proved by replacing the
singular kernel with a smooth one that agrees with it outside a small ball. How large are
the two errors of the replacement? (question `unforced`) This module bounds them, for the
uniqueness step of the chain `space`.

## The idea

Let `K_ρ` be the potential of the mollifier at the scale `ρ`. It equals the kernel for
`|z| ≥ ρ`, and inside the ball `|K_ρ| ≤ c/ρ` and `|∂ᵢ∂ⱼ K_ρ| ≤ c/ρ³`. In the near estimate the
kernel is replaced by a continuous `K` with these properties in an integral against a
bounded function; the error is an integral over the ball of radius `ρ` of `1/|z|` and of
`c/ρ`, of size `ρ²`. In the far estimate the second derivatives are replaced, in an integral
against a function with a slope bound `L |x₀ - y|`; the error is of size `L ρ`. A number that
is bounded by `P ρ² + Q ρ` for every `ρ > 0` is zero.

## Main results

* **general lemma** `Breakdown.FundSol.Internal.secondPartial_potential_mollifier_far`: for
  `|z| > ρ`, `∂ₐ∂ᵦ (potential (mollifier ρ))(z) = kernelSecondDeriv a b z`.
* **general lemma** `Breakdown.FundSol.Internal.exists_abs_potential_mollifier_le`,
  `Breakdown.FundSol.Internal.exists_abs_secondPartial_potential_mollifier_le`: the bounds
  `c/ρ` and `c/ρ³` of the potential of the mollifier and of its second derivatives for
  `|z| ≤ ρ`, with `c` independent of `ρ`.
* **general lemma** `Breakdown.FundSol.Internal.near_estimate`: the first error bound.
* **general lemma** `Breakdown.FundSol.Internal.far_estimate`: the second error bound.

And two further lemmas.

## Relations

The module uses `NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux3` and, through it,
`Breakdown.FundSol.potential_mollifier_eq_kernel`.
`NavierStokes.Unforced.Uniqueness.FundSolPointwise` combines the estimates, and
`NavierStokes.Unforced.CertTorus.HarmonicMeanValue` reuses two lemmas.

The module uses the shared lemmas `Breakdown.FundSol.hasCompactSupport_mollifier` of
`NavierStokes.Unforced.Uniqueness.FundSolDefs`, and `Breakdown.hasCompactSupport_secondPartial` of
`NavierStokes.Unforced.Uniqueness.FundSolPotential`.

The module uses the shared lemmas `PDE.Analysis.eq_of_abs_sub_le_quadratic` of
`PDE.Analysis.Scalar.Inequalities.Basic`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real Metric Filter Topology

noncomputable section

namespace Breakdown.FundSol.Internal

theorem isOpen_norm_gt (ρ : ℝ) : IsOpen {w : Space | ρ < ‖w‖} :=
  isOpen_lt continuous_const continuous_norm

theorem secondPartial_mollifier_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {t : Space} (ht : ρ < ‖t‖)
    (a b : Fin 3) : secondPartial (mollifier ρ) a b t = 0 := by
  have h : mollifier ρ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_norm_gt ρ).mem_nhds ht) fun w hw =>
      mollifier_eq_zero hρ (le_of_lt hw)
  rw [secondPartial_congr h]
  simp [secondPartial]

/-- For `ρ > 0` and `|z| > ρ`, `∂ₐ∂ᵦ (potential (mollifier ρ))(z) = kernelSecondDeriv a b z`. -/
theorem secondPartial_potential_mollifier_far {ρ : ℝ} (hρ : 0 < ρ) {z : Space} (hz : ρ < ‖z‖)
    (a b : Fin 3) : secondPartial (potential (mollifier ρ)) a b z = kernelSecondDeriv a b z := by
  have h : potential (mollifier ρ) =ᶠ[𝓝 z] kernel :=
    Filter.eventually_of_mem ((isOpen_norm_gt ρ).mem_nhds hz) fun w hw =>
      potential_mollifier_eq_kernel hρ (le_of_lt hw)
  rw [secondPartial_congr h, secondPartial_kernel]
  intro h0
  rw [h0, norm_zero] at hz
  linarith

theorem exists_abs_potential_mollifier_le : ∃ c : ℝ, ∀ ρ, 0 < ρ → ∀ z : Space, ‖z‖ ≤ ρ →
    |potential (mollifier ρ) z| ≤ c * ρ⁻¹ := by
  obtain ⟨C, hC⟩ := mollifier_le
  refine ⟨C * (4 * π)⁻¹ * (3 / 2 * volume.real (ball (0 : Space) 1) * 9), fun ρ hρ z hz => ?_⟩
  have := abs_potential_le (g := mollifier ρ) (A := C * ρ⁻¹ ^ 3) hρ
    (fun t => by rw [abs_of_nonneg (mollifier_nonneg hρ t)]; exact hC ρ hρ t)
    (fun t ht => mollifier_eq_zero hρ ht.le) hz
  refine this.trans (le_of_eq ?_)
  rw [integral_ballPow_one (by positivity)]
  field_simp
  ring

theorem exists_abs_secondPartial_potential_mollifier_le : ∃ c : ℝ, ∀ ρ, 0 < ρ → ∀ z : Space,
    ‖z‖ ≤ ρ → ∀ a b : Fin 3, |secondPartial (potential (mollifier ρ)) a b z| ≤ c * ρ⁻¹ ^ 3 := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_two_mollifier_le
  refine ⟨C * (4 * π)⁻¹ * (3 / 2 * volume.real (ball (0 : Space) 1) * 9), fun ρ hρ z hz a b => ?_⟩
  rw [secondPartial_potential (contDiff_mollifier_aux ρ) (hasCompactSupport_mollifier hρ)]
  have := abs_potential_le (g := secondPartial (mollifier ρ) a b) (A := C * ρ⁻¹ ^ 5) hρ
    (fun t => (abs_secondPartial_le _ a b t).trans (hC ρ hρ t))
    (fun t ht => secondPartial_mollifier_eq_zero hρ ht a b) hz
  refine this.trans (le_of_eq ?_)
  rw [integral_ballPow_one (by positivity)]
  field_simp
  ring

/-- Replacing the Newtonian kernel by a continuous `K` that agrees with it for `‖z‖ ≥ ρ` changes an
integral against `∂ᵢ∂ⱼf` by at most a multiple of `ρ²`. For `f` smooth with compact support,
`ρ > 0`, `|K z| ≤ c * ρ⁻¹` for `‖z‖ ≤ ρ` and `|∂ᵢ∂ⱼf| ≤ M` everywhere, `|∫ ∂ᵢ∂ⱼf(y) kernel (x₀ - y)
dy - ∫ ∂ᵢ∂ⱼf(y) K (x₀ - y) dy| ≤ M (4π)⁻¹ (3/2) |B₁| ρ² + M (c * ρ⁻¹) |B₁| ρ³`, with `|B₁|` the
volume of the unit ball. -/
theorem near_estimate {f K : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hK : Continuous K) {ρ c M : ℝ} (hρ : 0 < ρ) (hKeq : ∀ z, ρ ≤ ‖z‖ → K z = kernel z)
    (hKb : ∀ z : Space, ‖z‖ ≤ ρ → |K z| ≤ c * ρ⁻¹) (i j : Fin 3)
    (hM : ∀ y, |secondPartial f i j y| ≤ M) (x₀ : Space) :
    |(∫ y, secondPartial f i j y * kernel (x₀ - y)) - ∫ y, secondPartial f i j y * K (x₀ - y)| ≤
      M * (4 * π)⁻¹ * (3 / 2 * volume.real (ball (0 : Space) 1) * ρ ^ 2) +
        M * (c * ρ⁻¹) * (volume.real (ball (0 : Space) 1) * ρ ^ 3) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hc0 : 0 ≤ c * ρ⁻¹ := (abs_nonneg _).trans (hKb 0 (by simp [hρ.le]))
  set d : Space → ℝ := fun y => secondPartial f i j y * (kernel (x₀ - y) - K (x₀ - y)) with hd
  have hBint : Integrable (fun y => secondPartial f i j y * K (x₀ - y)) :=
    integrable_mul_of_cpt (continuous_secondPartial_of_smooth hf i j) (hK.comp (continuous_const.sub
      continuous_id)) (Or.inl (hasCompactSupport_secondPartial hf hc i j))
  set g : Space → ℝ := fun y => M * (4 * π)⁻¹ * ballPow 1 ρ (x₀ - y) +
    M * (c * ρ⁻¹) * ballPow 0 ρ (x₀ - y) with hg
  have hgint : Integrable g :=
    (((integrable_ballPow (n := 1) (by norm_num) ρ).comp_sub_left x₀).const_mul _).add
      (((integrable_ballPow (n := 0) (by norm_num) ρ).comp_sub_left x₀).const_mul _)
  have hbound : ∀ y, ‖d y‖ ≤ g y := by
    intro y
    rw [Real.norm_eq_abs]
    by_cases hz : ρ ≤ ‖x₀ - y‖
    · simp only [hd, hKeq _ hz, sub_self, mul_zero, abs_zero, hg]
      exact add_nonneg (mul_nonneg (mul_nonneg hM0 (by positivity)) (ballPow_nonneg _ _ _))
        (mul_nonneg (mul_nonneg hM0 hc0) (ballPow_nonneg _ _ _))
    · have hz' := lt_of_not_ge hz
      simp only [hd, hg, ballPow_of_lt hz', pow_one, pow_zero, mul_one, abs_mul]
      have h1 : |kernel (x₀ - y) - K (x₀ - y)| ≤ (4 * π)⁻¹ * ‖x₀ - y‖⁻¹ + c * ρ⁻¹ := by
        refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_kernel _)) (hKb _ hz'.le))
      calc |secondPartial f i j y| * |kernel (x₀ - y) - K (x₀ - y)|
          ≤ M * ((4 * π)⁻¹ * ‖x₀ - y‖⁻¹ + c * ρ⁻¹) :=
            mul_le_mul (hM y) h1 (abs_nonneg _) hM0
        _ = _ := by ring
  have hdm : AEStronglyMeasurable d :=
    ((continuous_secondPartial_of_smooth hf i j).measurable.mul
      ((measurable_kernel.comp (measurable_const.sub measurable_id)).sub
        (hK.measurable.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
  have hdint : Integrable d := hgint.mono' hdm (Eventually.of_forall hbound)
  have hsplit : ∫ y, secondPartial f i j y * kernel (x₀ - y) =
      (∫ y, secondPartial f i j y * K (x₀ - y)) + ∫ y, d y := by
    rw [← integral_add hBint hdint]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [hd]; ring)
  rw [hsplit, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgint (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [hg, integral_add (((integrable_ballPow (n := 1) (by norm_num) ρ).comp_sub_left x₀).const_mul _)
      (((integrable_ballPow (n := 0) (by norm_num) ρ).comp_sub_left x₀).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (ballPow 1 ρ) volume x₀,
    integral_sub_left_eq_self (ballPow 0 ρ) volume x₀,
    integral_ballPow_one hρ, integral_ballPow_zero hρ]

/-- Replacing `kernelSecondDeriv i j` by a continuous `H` that agrees with it for `‖z‖ > ρ` changes
an integral against `f` by at most a multiple of `L ρ`. For `f` smooth with compact support,
`f x₀ = 0`, `|f y| ≤ L * ‖x₀ - y‖` with `L ≥ 0`, `ρ > 0` and `|H z| ≤ c * ρ⁻¹ ^ 3` for `‖z‖ ≤ ρ`,
`|∫ f(y) H (x₀ - y) dy - ∫ kernelSecondDeriv i j (x₀ - y) f(y) dy| ≤ L ρ (c * ρ⁻¹ ^ 3) |B₁| (2 ρ)³ +
3 L |B₁| (2 ρ)`, with `|B₁|` the volume of the unit ball. -/
theorem far_estimate {f H : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hH : Continuous H) {x₀ : Space} (h0 : f x₀ = 0) {ρ c L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hfL : ∀ y, |f y| ≤ L * ‖x₀ - y‖) (i j : Fin 3)
    (hHeq : ∀ z, ρ < ‖z‖ → H z = kernelSecondDeriv i j z)
    (hHb : ∀ z : Space, ‖z‖ ≤ ρ → |H z| ≤ c * ρ⁻¹ ^ 3) :
    |(∫ y, f y * H (x₀ - y)) - ∫ y, kernelSecondDeriv i j (x₀ - y) * f y| ≤
      L * ρ * (c * ρ⁻¹ ^ 3) * (volume.real (ball (0 : Space) 1) * (2 * ρ) ^ 3) +
        L * (3 * volume.real (ball (0 : Space) 1) * (2 * ρ)) := by
  have hc0 : 0 ≤ c * ρ⁻¹ ^ 3 := (abs_nonneg _).trans (hHb 0 (by simp [hρ.le]))
  have hAint : Integrable (fun y => f y * H (x₀ - y)) :=
    integrable_mul_of_cpt hf.continuous (hH.comp (continuous_const.sub continuous_id)) (Or.inl hc)
  have hsub : (∫ y, f y * H (x₀ - y)) - ∫ y, kernelSecondDeriv i j (x₀ - y) * f y =
      ∫ y, (f y * H (x₀ - y) - kernelSecondDeriv i j (x₀ - y) * f y) :=
    (integral_sub hAint (integrable_kernelSecondDeriv_mul_aux hf hc h0 i j)).symm
  rw [hsub, ← Real.norm_eq_abs]
  have h2ρ : 0 < 2 * ρ := by positivity
  set g : Space → ℝ := fun y => L * ρ * (c * ρ⁻¹ ^ 3) * ballPow 0 (2 * ρ) (x₀ - y) +
    L * ballPow 2 (2 * ρ) (x₀ - y) with hg
  have hi0 := ((integrable_ballPow (n := 0) (by norm_num) (2 * ρ)).comp_sub_left x₀).const_mul
    (L * ρ * (c * ρ⁻¹ ^ 3))
  have hi2 := ((integrable_ballPow (n := 2) le_rfl (2 * ρ)).comp_sub_left x₀).const_mul L
  have hgint : Integrable g := hi0.add hi2
  have hbound : ∀ y, ‖f y * H (x₀ - y) - kernelSecondDeriv i j (x₀ - y) * f y‖ ≤ g y := by
    intro y
    rw [Real.norm_eq_abs]
    by_cases hz : ρ < ‖x₀ - y‖
    · rw [hHeq _ hz, mul_comm, sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (by positivity) (ballPow_nonneg _ _ _))
        (mul_nonneg hL (ballPow_nonneg _ _ _))
    · have hz' := le_of_not_gt hz
      have hz2 : ‖x₀ - y‖ < 2 * ρ := by linarith
      simp only [hg, ballPow_of_lt hz2, pow_zero, mul_one]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_kernelSecondDeriv_mul_le hfL i j y))
      rw [abs_mul]
      exact mul_le_mul ((hfL y).trans (mul_le_mul_of_nonneg_left hz' hL)) (hHb _ hz')
        (abs_nonneg _) (by positivity)
  refine (norm_integral_le_of_norm_le hgint (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [hg, integral_add hi0 hi2, integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (ballPow 0 (2 * ρ)) volume x₀,
    integral_sub_left_eq_self (ballPow 2 (2 * ρ)) volume x₀,
    integral_ballPow_zero h2ρ, integral_ballPow_two h2ρ]

end Breakdown.FundSol.Internal
