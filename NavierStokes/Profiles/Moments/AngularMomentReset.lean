/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Moments.Repair
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-!
# A pressure-neutral angular-moment reset

The angular moment correction of Equation (A.11) of the paper is a step
in the construction of the outer profile for Proposition A.4.
On the exponential stretch `E = e₀ exp((-1/2 - λ) y)` of Equation (A.10),
two identical translated relative bumps of width `.3` change `E` so that
the angular moment `∫ X H` moves by a prescribed amount while `∫ E^2`, the
pressure integral, is unchanged. The two-row derivative matrix at zero is
nonsingular because the angular and pressure weights have different slopes.
The nonlinear branch of Lemma A.2 and the angular moment formula are built
on these pieces in `UniformAngularReset`. Small perturbations keep the
edited profile positive with log slope at most `-λ/2`.

## Main definitions

* `template`, `bump`: the template bump and its two translates.
* `relative`: the relative perturbation `c₀ β₀ + c₁ β₁` of `E`.
* `linearMatrix`: the derivative matrix of the two integral changes.
* `baseE`, `modifiedE`: the unedited and edited exponential profiles.

## Main results

* `linearMatrix_det`: the determinant of the derivative matrix.
* `pressure_change_moment`: the pressure change as a linear plus a quadratic part.
* `pressure_integral_formula`: the change of `∫ E^2`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections A.2 and A.3: the angular moment correction (A.11) and its two linear rows.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NavierStokes.AngularMomentReset

/-- The two bump coefficients. -/
abbrev Coeff := Fin 2 → ℝ

/-- The template bump on `(-3/10, 3/10)`. Its support has width `3/10`, the bump width `.3` of the
paper. -/
@[expose] def template : ℝ → ℝ := LocalizedMomentRepair.bump (-3 / 10) (3 / 10)

/-- Bump `j`: the template translated to `2 j`. The two centers are two units apart, like the
paper's bumps three and one units before the end of the stage. -/
@[expose] def bump (j : Fin 2) (y : ℝ) : ℝ := template (y - 2 * (j.val : ℝ))

/-- The template bump is smooth. -/
theorem template_contDiff : ContDiff ℝ ∞ template :=
  LocalizedMomentRepair.bump_contDiff _ _

/-- The template bump vanishes outside `[-3/20, 3/20]`. -/
theorem template_support : support template ⊆ Icc (-3 / 20 : ℝ) (3 / 20) := by
  have h := LocalizedMomentRepair.bump_support_subset (-3 / 10) (3 / 10) (by norm_num)
  norm_num [LocalizedMomentRepair.innerLower, LocalizedMomentRepair.innerUpper] at h
  simpa [template, neg_div] using h

/-- Each bump is smooth. -/
theorem bump_contDiff (j : Fin 2) : ContDiff ℝ ∞ (bump j) :=
  template_contDiff.comp (contDiff_id.sub contDiff_const)

private theorem bump_nonneg (j : Fin 2) (y : ℝ) : 0 ≤ bump j y :=
  LocalizedMomentRepair.bump_nonneg _ _ _

private theorem bump_le_one (j : Fin 2) (y : ℝ) : bump j y ≤ 1 :=
  LocalizedMomentRepair.bump_le_one _ _ _

/-- Bump `j` is supported within `3/20` of its center `2 j`. -/
theorem bump_support (j : Fin 2) :
    support (bump j) ⊆ Icc (2 * (j.val : ℝ) - 3 / 20) (2 * (j.val : ℝ) + 3 / 20) := by
  intro y hy
  have h := template_support hy
  change (-3 : ℝ) / 20 ≤ y - 2 * (j.val : ℝ) ∧ y - 2 * (j.val : ℝ) ≤ 3 / 20 at h
  constructor <;> linarith [h.1, h.2]

private theorem bump_hasCompactSupport (j : Fin 2) : HasCompactSupport (bump j) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bump_support j)

/-- The exponential moment `∫ exp(s y) β(y)` of the template. -/
@[expose] def moment (s : ℝ) : ℝ := ∫ y, Real.exp (s * y) * template y

/-- The exponential moments of the template are positive. -/
theorem moment_pos (s : ℝ) : 0 < moment s := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        template_contDiff.continuous)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc template_support).mul_left
  · intro y
    exact mul_nonneg (Real.exp_pos _).le (LocalizedMomentRepair.bump_nonneg _ _ _)
  · have h := LocalizedMomentRepair.bump_at_center (-3 / 10) (3 / 10)
    norm_num at h
    have h0 : template 0 = 1 := by simpa [template, neg_div] using h
    exact (show Real.exp (s * 0) * template 0 ≠ 0 by simp [h0])

/-- Translating by `y₀` multiplies an exponential moment by `exp(s y₀)`. -/
theorem weighted_translate_integral (s y0 : ℝ) (f : ℝ → ℝ) :
    (∫ y, Real.exp (s * y) * f (y - y0)) =
      Real.exp (s * y0) * ∫ y, Real.exp (s * y) * f y := by
  rw [← integral_add_right_eq_self (fun y ↦ Real.exp (s * y) * f (y - y0)) y0]
  have hf : (fun y ↦ Real.exp (s * (y + y0)) * f (y + y0 - y0)) =
      (fun y ↦ Real.exp (s * y0) * (Real.exp (s * y) * f y)) := by
    funext y
    simp only [add_sub_cancel_right, mul_add, Real.exp_add]
    ring
  rw [hf, integral_const_mul]

/-- An exponential weight times a continuous compactly supported function is integrable. -/
theorem weighted_integrable (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun y ↦ Real.exp (s * y) * f y) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    hf).integrable_of_hasCompactSupport hc.mul_left

/-- The exponent `1 - λ` of the angular moment weight in the log variable. -/
@[expose] def angularSlope (lam : ℝ) : ℝ := 1 - lam
/-- The exponent `-1 - 2λ` of `E^2`, which carries the pressure integral. -/
@[expose] def pressureSlope (lam : ℝ) : ℝ := -1 - 2 * lam

/-- The derivative matrix of the two integral changes at zero coefficients. -/
@[expose] def linearMatrix (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![moment (angularSlope lam), Real.exp (2 * angularSlope lam) * moment (angularSlope lam);
      2 * moment (pressureSlope lam),
        2 * (Real.exp (2 * pressureSlope lam) * moment (pressureSlope lam))]

/-- The determinant of the derivative matrix. -/
theorem linearMatrix_det (lam : ℝ) :
    (linearMatrix lam).det = 2 * moment (angularSlope lam) * moment (pressureSlope lam) *
      (Real.exp (2 * pressureSlope lam) - Real.exp (2 * angularSlope lam)) := by cas

/-- The relative perturbation `c₀ β₀ + c₁ β₁` of `E`. -/
@[expose] def relative (c : Coeff) (y : ℝ) : ℝ := c 0 * bump 0 y + c 1 * bump 1 y

/-- The relative perturbation is smooth. -/
theorem relative_contDiff (c : Coeff) : ContDiff ℝ ∞ (relative c) :=
  (contDiff_const.mul (bump_contDiff 0)).add (contDiff_const.mul (bump_contDiff 1))

/-- The relative perturbation is at most twice the coefficient norm. -/
theorem relative_abs_le_two_norm (c : Coeff) (y : ℝ) : |relative c y| ≤ 2 * ‖c‖ := by
  have h0 : |c 0| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c 0
  have h1 : |c 1| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c 1
  have hb (j : Fin 2) : |bump j y| ≤ 1 := by
    rw [abs_of_nonneg (bump_nonneg j y)]
    exact bump_le_one j y
  calc
    _ ≤ |c 0| * |bump 0 y| + |c 1| * |bump 1 y| := by
      simpa only [relative, abs_mul] using abs_add_le (c 0 * bump 0 y) (c 1 * bump 1 y)
    _ ≤ ‖c‖ * 1 + ‖c‖ * 1 := add_le_add
      (mul_le_mul h0 (hb 0) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul h1 (hb 1) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The relative perturbation is supported in `[-3/20, 43/20]`. -/
theorem relative_support (c : Coeff) : support (relative c) ⊆ Icc (-3 / 20 : ℝ) (43 / 20) := by
  intro y hy
  by_cases h0 : bump 0 y = 0
  · have h1 : bump 1 y ≠ 0 := by intro h1; exact hy (by simp [relative, h0, h1])
    have hs := bump_support 1 h1
    norm_num at hs
    constructor <;> linarith [hs.1, hs.2]
  · have hs := bump_support 0 h0
    norm_num at hs
    constructor <;> linarith [hs.1, hs.2]

private theorem relative_hasCompactSupport (c : Coeff) : HasCompactSupport (relative c) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (relative_support c)

/-- The pressure-weighted moment of the square of bump `j`. -/
@[expose] def quadraticMoment (lam : ℝ) (j : Fin 2) : ℝ :=
  ∫ y, Real.exp (pressureSlope lam * y) * (bump j y) ^ 2

/-- The quadratic part of the pressure change, as a bilinear map in the coefficients. -/
@[expose] def quadraticBilin (lam : ℝ) : Coeff →ₗ[ℝ] Coeff →ₗ[ℝ] Coeff :=
  LinearMap.mk₂ ℝ
    (fun c d ↦ ![0, quadraticMoment lam 0 * c 0 * d 0 + quadraticMoment lam 1 * c 1 * d 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)

/-- The quadratic part of the pressure change, as a continuous bilinear map. -/
@[expose] def quadraticCLM (lam : ℝ) : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff) (F' := Coeff)).toLinearMap.comp
      (quadraticBilin lam))

/-- `quadraticCLM lam c d` has the components `0` and `q₀ c₀ d₀ + q₁ c₁ d₁`, with
`qᵢ = quadraticMoment lam i`. -/
theorem quadraticCLM_apply (lam : ℝ) (c d : Coeff) :
    quadraticCLM lam c d =
      ![0, quadraticMoment lam 0 * c 0 * d 0 + quadraticMoment lam 1 * c 1 * d 1] := by rfl

/-- The exponential moment of the relative perturbation is linear in the coefficients. -/
theorem relative_moment (s : ℝ) (c : Coeff) :
    (∫ y, Real.exp (s * y) * relative c y) =
      moment s * c 0 + Real.exp (2 * s) * moment s * c 1 := by
  have hf : (fun y ↦ Real.exp (s * y) * relative c y) =
      (fun y ↦ c 0 * (Real.exp (s * y) * bump 0 y) +
        c 1 * (Real.exp (s * y) * bump 1 y)) := by cas
  have hb (j : Fin 2) : (∫ y, Real.exp (s * y) * bump j y) =
      Real.exp (s * (2 * (j.val : ℝ))) * moment s :=
    weighted_translate_integral s _ template
  rw [hf, integral_add
    ((weighted_integrable s (bump_contDiff 0).continuous (bump_hasCompactSupport 0)).const_mul _)
    ((weighted_integrable s (bump_contDiff 1).continuous (bump_hasCompactSupport 1)).const_mul _),
    integral_const_mul, integral_const_mul, hb, hb]
  norm_num
  rw [mul_comm s 2]
  ring

/-- The pressure-weighted moment of the squared perturbation. -/
private theorem relative_square_moment (lam : ℝ) (c : Coeff) :
    (∫ y, Real.exp (pressureSlope lam * y) * (relative c y) ^ 2) =
      quadraticMoment lam 0 * (c 0) ^ 2 + quadraticMoment lam 1 * (c 1) ^ 2 := by
  have hf : (fun y ↦ Real.exp (pressureSlope lam * y) * (relative c y) ^ 2) =
      (fun y ↦ (c 0) ^ 2 * (Real.exp (pressureSlope lam * y) * (bump 0 y) ^ 2) +
        (c 1) ^ 2 * (Real.exp (pressureSlope lam * y) * (bump 1 y) ^ 2)) := by
    funext y
    have h01 : bump 0 y * bump 1 y = 0 := by
      by_cases h0 : bump 0 y = 0
      · simp [h0]
      by_cases h1 : bump 1 y = 0
      · simp [h1]
      have hs0 := bump_support 0 h0
      have hs1 := bump_support 1 h1
      norm_num at hs0 hs1
      linarith [hs0.2, hs1.1]
    dsimp only [relative]
    linear_combination (2 * c 0 * c 1 * Real.exp (pressureSlope lam * y)) * h01
  have hi (j : Fin 2) := weighted_integrable (f := fun y ↦ bump j y ^ 2) (pressureSlope lam)
    ((bump_contDiff j).continuous.pow 2)
    (by simpa only [pow_two, Pi.mul_def] using (bump_hasCompactSupport j).mul_right (f' := bump j))
  rw [hf, integral_add ((hi 0).const_mul _) ((hi 1).const_mul _), integral_const_mul,
    integral_const_mul]
  dsimp [quadraticMoment]
  ring

/-- The pressure change `∫ exp(s y) ((1 + ρ)^2 - 1)`: twice the linear moment plus the quadratic
part. -/
theorem pressure_change_moment (lam : ℝ) (c : Coeff) :
    (∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)) =
      2 * (moment (pressureSlope lam) * c 0 +
        Real.exp (2 * pressureSlope lam) * moment (pressureSlope lam) * c 1) +
      quadraticMoment lam 0 * (c 0) ^ 2 + quadraticMoment lam 1 * (c 1) ^ 2 := by
  have hf : (fun y ↦ Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)) =
      (fun y ↦ 2 * (Real.exp (pressureSlope lam * y) * relative c y) +
        Real.exp (pressureSlope lam * y) * (relative c y) ^ 2) := by funext y; ring
  have hc := relative_hasCompactSupport c
  rw [hf, integral_add
    ((weighted_integrable _ (relative_contDiff c).continuous hc).const_mul 2)
    (weighted_integrable (f := fun y ↦ relative c y ^ 2) _ ((relative_contDiff c).continuous.pow 2)
      (by simpa only [pow_two, Pi.mul_def] using hc.mul_right (f' := relative c))),
    integral_const_mul, relative_moment, relative_square_moment]
  ring

/-- The target: angular change `δ` and zero pressure change. -/
@[expose] def debt (δ : ℝ) : Coeff := ![δ, 0]

/-- The target is smooth in `δ`. -/
theorem debt_contDiff : ContDiff ℝ ∞ debt := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_const

/-- The target `debt δ` has norm at most `|δ|`. -/
theorem norm_debt_le (δ : ℝ) : ‖debt δ‖ ≤ |δ| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg δ)).mpr
  intro i
  fin_cases i <;> simp [debt]

/-- The fixed finite family controls both the relative perturbation and its first derivative. -/
theorem relative_first_jet_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (c : Coeff) (y : ℝ),
      |relative c y| ≤ D * ‖c‖ ∧ |deriv (relative c) y| ≤ D * ‖c‖ := by
  obtain ⟨D0, hD0, hb0⟩ := LocalizedMomentRepair.smooth_compact_derivative_bound
    (bump 0) (bump_contDiff 0) (bump_hasCompactSupport 0) 1
  obtain ⟨D1, hD1, hb1⟩ := LocalizedMomentRepair.smooth_compact_derivative_bound
    (bump 1) (bump_contDiff 1) (bump_hasCompactSupport 1) 1
  simp only [iteratedDeriv_one] at hb0 hb1
  refine ⟨2 + D0 + D1, by linarith, ?_⟩
  intro c y
  have hc0 : |c 0| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c 0
  have hc1 : |c 1| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c 1
  have h0 := (bump_contDiff 0).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 := (bump_contDiff 1).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  constructor
  · exact (relative_abs_le_two_norm c y).trans (by nlinarith [norm_nonneg c])
  · unfold relative
    rw [deriv_fun_add (h0.differentiableAt.const_mul _) (h1.differentiableAt.const_mul _),
      deriv_const_mul _ h0.differentiableAt, deriv_const_mul _ h1.differentiableAt]
    calc
      _ ≤ |c 0| * |deriv (bump 0) y| + |c 1| * |deriv (bump 1) y| := by
        simpa only [abs_mul] using abs_add_le (c 0 * deriv (bump 0) y) (c 1 * deriv (bump 1) y)
      _ ≤ ‖c‖ * D0 + ‖c‖ * D1 := add_le_add
        (mul_le_mul hc0 (hb0 y) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hc1 (hb1 y) (abs_nonneg _) (norm_nonneg _))
      _ ≤ (2 + D0 + D1) * ‖c‖ := by nlinarith [norm_nonneg c]

/-! ## Modified angular fields -/

/-- The unedited exponential `e₀ exp((-1/2 - λ) y)` of Equation (A.10). -/
@[expose] def baseE (lam e0 y : ℝ) : ℝ := e0 * Real.exp ((-1 / 2 - lam) * y)

/-- The first bump is centered at `y0`, and the second at `y0 + 2`. -/
@[expose] def modifiedE (lam e0 y0 : ℝ) (c : Coeff) (y : ℝ) : ℝ :=
  baseE lam e0 y * (1 + relative c (y - y0))

/-- The unedited exponential is smooth. -/
theorem baseE_contDiff (lam e0 : ℝ) : ContDiff ℝ ∞ (baseE lam e0) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).exp

/-- The change of `∫ E^2` is the normalized pressure change times `e₀^2 exp(s y₀)`. -/
theorem pressure_integral_formula (lam e0 y0 : ℝ) (c : Coeff) :
    (∫ y, (modifiedE lam e0 y0 c y) ^ 2 - (baseE lam e0 y) ^ 2) =
      e0 ^ 2 * Real.exp (pressureSlope lam * y0) *
        ∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1) := by
  have hf : (fun y ↦ (modifiedE lam e0 y0 c y) ^ 2 - (baseE lam e0 y) ^ 2) =
      (fun y ↦ e0 ^ 2 *
          (Real.exp (pressureSlope lam * y) * ((1 + relative c (y - y0)) ^ 2 - 1))) := by
    funext y
    calc
      _ = (baseE lam e0 y) ^ 2 * ((1 + relative c (y - y0)) ^ 2 - 1) := by cas
      _ = _ := by
        unfold baseE pressureSlope
        rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
        ring_nf
  rw [hf, integral_const_mul,
    weighted_translate_integral (pressureSlope lam) y0 (fun y ↦ (1 + relative c y) ^ 2 - 1)]
  ring

/-! ## Smooth dependence on the angular parameter -/

/-- The perturbation is jointly smooth in the coefficients and the variable. -/
theorem relative_joint_contDiff :
    ContDiff ℝ ∞ (fun z : Coeff × ℝ ↦ relative z.1 z.2) := by
  have h0 : ContDiff ℝ ∞ (fun z : Coeff × ℝ ↦ z.1 0) :=
    contDiff_pi.mp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Coeff × ℝ → Coeff)) 0
  have h1 : ContDiff ℝ ∞ (fun z : Coeff × ℝ ↦ z.1 1) :=
    contDiff_pi.mp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Coeff × ℝ → Coeff)) 1
  exact (h0.mul ((bump_contDiff 0).comp contDiff_snd)).add
    (h1.mul ((bump_contDiff 1).comp contDiff_snd))

end NavierStokes.AngularMomentReset
