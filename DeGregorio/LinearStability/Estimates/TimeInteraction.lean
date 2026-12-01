/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.TimeCancellation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CAS.ExactTactic

/-!
# Young estimates for the differentiated interaction

The four terms in the endpoint bound are absorbed using the two weighted
Hilbert difference estimates and the background spatial energies, with the four Young
parameters `τ₁, ..., τ₄` of supplementary Sections 12.2 and 12.3 of Chen, Hou and Huang. The
spatial coefficient is explicit.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Sections 12.2 and 12.3, equations (12.13) to (12.16) and
  the function `Q(x)` of Section 12.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace DeGregorio.LinearStability

/-- Weighted quadratic Young inequality, with a pointwise positive weight. -/
private theorem abs_mul_le_weighted_young {a b τ w : ℝ} (hτ : 0 < τ) (hw : 0 < w) :
    |a * b| ≤ τ * a ^ 2 * w + b ^ 2 / (4 * τ * w) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), abs_mul]
  have hsq := sq_nonneg (2 * τ * w * |a| - |b|)
  simp only [sub_sq, mul_pow, sq_abs] at hsq
  nlinarith [hsq]

/-- The portion of the coefficient coming from the four Young remainders.
Here `σ` denotes the full derivative weight `μ ψ`. -/
def timeInteractionRemainder (τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ : ℝ) : ℝ :=
  k₁ ^ 2 * φ / (4 * τ₁ * w₁) + k₂ ^ 2 * φ / (4 * τ₂ * w₂) +
    Q₂ ^ 2 / (4 * τ₃) + Q₃ ^ 2 * φ / (4 * τ₄ * σ)

/-- The nonlinear coefficient before multiplying by the background energy
bound. With `kᵢ = ηᵢ κ₃`, it is the part of `Q(x)` in supplementary Section 12.3 that
comes from `NT₂`. -/
def timeInteractionCoefficient (τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ : ℝ) : ℝ :=
  τ₁ * w₁ / φ + τ₂ * w₂ / φ + τ₃ + τ₄ +
    timeInteractionRemainder τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃

/-- Increasing the nonnegative amplitude and derivative coefficients increases the
interaction coefficient. The remaining terms are identical on both sides. -/
theorem timeInteractionCoefficient_mono
    {τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ Q₂' Q₃' : ℝ}
    (hτ₃ : 0 ≤ τ₃) (hτ₄ : 0 ≤ τ₄) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ)
    (hQ₂ : 0 ≤ Q₂) (hQ₃ : 0 ≤ Q₃) (h₂ : Q₂ ≤ Q₂') (h₃ : Q₃ ≤ Q₃') :
    timeInteractionCoefficient τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ ≤
      timeInteractionCoefficient τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂' Q₃' := by
  have hAsq := (sq_le_sq₀ hQ₂ (hQ₂.trans h₂)).mpr h₂
  have hDsq := (sq_le_sq₀ hQ₃ (hQ₃.trans h₃)).mpr h₃
  have hA := div_le_div_of_nonneg_right hAsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ₃)
  have hD := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDsq hφ)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ₄) hσ)
  unfold timeInteractionCoefficient timeInteractionRemainder
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl hA) hD)

/-- Four pointwise Young inequalities retain the two Hilbert differences
and the two background energies separately. -/
theorem interaction_mul_le_young_density
    {N q H₁ H₂ ω ωX τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ E Y : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (hφ : 0 < φ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hσ : 0 < σ)
    (hE : 0 < E) (hY : 0 ≤ Y)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hQ₂ : 0 ≤ Q₂) (hQ₃ : 0 ≤ Q₃)
    (hN : |N| ≤ |H₁| * k₁ * E + |H₂| * k₂ * E +
      Q₂ * |ω| * Y + Q₃ * |ωX| * Y) :
    N * q * φ ≤
      E * τ₁ * (H₁ ^ 2 * w₁) + E * τ₂ * (H₂ ^ 2 * w₂) +
        (τ₃ / E * Y ^ 2) * (ω ^ 2 * φ) +
        (τ₄ / E * Y ^ 2) * (ωX ^ 2 * σ) +
        E * (timeInteractionRemainder τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ *
          q ^ 2 * φ) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (abs_mul_le_weighted_young (a := H₁) (b := k₁ * q * φ) hτ₁ hw₁) hE.le
  have h₂ := mul_le_mul_of_nonneg_left
    (abs_mul_le_weighted_young (a := H₂) (b := k₂ * q * φ) hτ₂ hw₂) hE.le
  have h₃ := abs_mul_le_weighted_young
    (a := ω * Y) (b := Q₂ * q * φ) (div_pos hτ₃ hE) hφ
  have h₄ := abs_mul_le_weighted_young
    (a := ωX * Y) (b := Q₃ * q * φ) (div_pos hτ₄ hE) hσ
  simp only [abs_mul, abs_of_nonneg hk₁, abs_of_nonneg hk₂, abs_of_nonneg hφ.le,
    abs_of_nonneg hQ₂, abs_of_nonneg hQ₃, abs_of_nonneg hY] at h₁ h₂ h₃ h₄
  have hbound := mul_le_mul_of_nonneg_right hN (mul_nonneg (abs_nonneg q) hφ.le)
  have habs : N * q * φ ≤ |N| * |q| * φ := by
    simpa only [abs_mul, abs_of_nonneg hφ.le] using le_abs_self (N * q * φ)
  have halgebra :
      E * (τ₁ * H₁ ^ 2 * w₁ + (k₁ * q * φ) ^ 2 / (4 * τ₁ * w₁)) +
        E * (τ₂ * H₂ ^ 2 * w₂ + (k₂ * q * φ) ^ 2 / (4 * τ₂ * w₂)) +
        (τ₃ / E * (ω * Y) ^ 2 * φ + (Q₂ * q * φ) ^ 2 / (4 * (τ₃ / E) * φ)) +
        (τ₄ / E * (ωX * Y) ^ 2 * σ + (Q₃ * q * φ) ^ 2 / (4 * (τ₄ / E) * σ)) =
      E * τ₁ * (H₁ ^ 2 * w₁) + E * τ₂ * (H₂ ^ 2 * w₂) +
        (τ₃ / E * Y ^ 2) * (ω ^ 2 * φ) +
        (τ₄ / E * Y ^ 2) * (ωX ^ 2 * σ) +
        E * (timeInteractionRemainder τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ *
          q ^ 2 * φ) := by
    unfold timeInteractionRemainder
    cas
  linarith

/-- Integrating the four Young bounds gives the explicit coefficient in
supplementary Section 12.3. The analytic hypotheses are weighted Hilbert difference estimates and
background spatial energies. -/
theorem integral_interaction_le_coefficient
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N q H₁ H₂ ω ωX φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ : α → ℝ}
    {τ₁ τ₂ τ₃ τ₄ E Y : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (hE : 0 < E) (hY : 0 ≤ Y)
    (hweights : ∀ᵐ x ∂μ, 0 < φ x ∧ 0 < w₁ x ∧ 0 < w₂ x ∧ 0 < σ x)
    (hcoefficients : ∀ᵐ x ∂μ, 0 ≤ k₁ x ∧ 0 ≤ k₂ x ∧ 0 ≤ Q₂ x ∧ 0 ≤ Q₃ x)
    (hpoint : ∀ᵐ x ∂μ, |N x| ≤ |H₁ x| * k₁ x * E + |H₂ x| * k₂ x * E +
      Q₂ x * |ω x| * Y + Q₃ x * |ωX x| * Y)
    (henergy : Y ^ 2 = ∫ x, q x ^ 2 * φ x ∂μ)
    (hHilbert₁ : (∫ x, H₁ x ^ 2 * w₁ x ∂μ) ≤ ∫ x, q x ^ 2 * w₁ x ∂μ)
    (hHilbert₂ : (∫ x, H₂ x ^ 2 * w₂ x ∂μ) ≤ ∫ x, q x ^ 2 * w₂ x ∂μ)
    (hbackground : (∫ x, ω x ^ 2 * φ x ∂μ) ≤ E ^ 2)
    (hbackgroundX : (∫ x, ωX x ^ 2 * σ x ∂μ) ≤ E ^ 2)
    (hN : Integrable (fun x ↦ N x * q x * φ x) μ)
    (hq : Integrable (fun x ↦ q x ^ 2 * φ x) μ)
    (hq₁ : Integrable (fun x ↦ q x ^ 2 * w₁ x) μ)
    (hq₂ : Integrable (fun x ↦ q x ^ 2 * w₂ x) μ)
    (hH₁ : Integrable (fun x ↦ H₁ x ^ 2 * w₁ x) μ)
    (hH₂ : Integrable (fun x ↦ H₂ x ^ 2 * w₂ x) μ)
    (hω : Integrable (fun x ↦ ω x ^ 2 * φ x) μ)
    (hωX : Integrable (fun x ↦ ωX x ^ 2 * σ x) μ)
    (hR : Integrable (fun x ↦ timeInteractionRemainder τ₁ τ₂ τ₃ τ₄
      (φ x) (w₁ x) (w₂ x) (σ x) (k₁ x) (k₂ x) (Q₂ x) (Q₃ x) *
        q x ^ 2 * φ x) μ) :
    (∫ x, N x * q x * φ x ∂μ) ≤ E * ∫ x,
      timeInteractionCoefficient τ₁ τ₂ τ₃ τ₄
        (φ x) (w₁ x) (w₂ x) (σ x) (k₁ x) (k₂ x) (Q₂ x) (Q₃ x) *
          q x ^ 2 * φ x ∂μ := by
  let R := fun x ↦ timeInteractionRemainder τ₁ τ₂ τ₃ τ₄
    (φ x) (w₁ x) (w₂ x) (σ x) (k₁ x) (k₂ x) (Q₂ x) (Q₃ x)
  have hi₁ := hH₁.const_mul (E * τ₁)
  have hi₂ := hH₂.const_mul (E * τ₂)
  have hi₃ := hω.const_mul (τ₃ / E * Y ^ 2)
  have hi₄ := hωX.const_mul (τ₄ / E * Y ^ 2)
  have hiR := hR.const_mul E
  have hmono := integral_mono_ae hN ((((hi₁.add hi₂).add hi₃).add hi₄).add hiR)
    (by
      filter_upwards [hweights, hcoefficients, hpoint] with x hw hk hn
      exact interaction_mul_le_young_density hτ₁ hτ₂ hτ₃ hτ₄
        hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hE hY hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hn)
  simp only [Pi.add_apply] at hmono
  have hsum₄ := integral_add (((hi₁.add hi₂).add hi₃).add hi₄) hiR
  have hsum₃ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
  have hsum₂ := integral_add (hi₁.add hi₂) hi₃
  have hsum₁ := integral_add hi₁ hi₂
  simp only [Pi.add_apply] at hsum₄ hsum₃ hsum₂ hsum₁
  rw [hsum₄, hsum₃, hsum₂, hsum₁] at hmono
  simp only [integral_const_mul] at hmono
  have h₁ := mul_le_mul_of_nonneg_left hHilbert₁ (mul_nonneg hE.le hτ₁.le)
  have h₂ := mul_le_mul_of_nonneg_left hHilbert₂ (mul_nonneg hE.le hτ₂.le)
  have h₃ := mul_le_mul_of_nonneg_left hbackground
    (mul_nonneg (div_nonneg hτ₃.le hE.le) (sq_nonneg Y))
  have h₄ := mul_le_mul_of_nonneg_left hbackgroundX
    (mul_nonneg (div_nonneg hτ₄.le hE.le) (sq_nonneg Y))
  have hcancel₃ : (τ₃ / E * Y ^ 2) * E ^ 2 = E * τ₃ * Y ^ 2 := by cas
  have hcancel₄ : (τ₄ / E * Y ^ 2) * E ^ 2 = E * τ₄ * Y ^ 2 := by cas
  rw [hcancel₃, henergy] at h₃
  rw [hcancel₄, henergy] at h₄
  have hQ :
      (∫ x, timeInteractionCoefficient τ₁ τ₂ τ₃ τ₄
        (φ x) (w₁ x) (w₂ x) (σ x) (k₁ x) (k₂ x) (Q₂ x) (Q₃ x) *
          q x ^ 2 * φ x ∂μ) =
        τ₁ * (∫ x, q x ^ 2 * w₁ x ∂μ) + τ₂ * (∫ x, q x ^ 2 * w₂ x ∂μ) +
          (τ₃ + τ₄) * (∫ x, q x ^ 2 * φ x ∂μ) +
          ∫ x, R x * q x ^ 2 * φ x ∂μ := by
    calc
      _ = ∫ x, τ₁ * (q x ^ 2 * w₁ x) + τ₂ * (q x ^ 2 * w₂ x) +
          (τ₃ + τ₄) * (q x ^ 2 * φ x) + R x * q x ^ 2 * φ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hweights] with x hx
        dsimp [timeInteractionCoefficient, R]
        cas using hx.1.ne'
      _ = _ := by
        have hadd₃ := integral_add (((hq₁.const_mul τ₁).add (hq₂.const_mul τ₂)).add
          (hq.const_mul (τ₃ + τ₄))) hR
        have hadd₂ := integral_add ((hq₁.const_mul τ₁).add (hq₂.const_mul τ₂))
          (hq.const_mul (τ₃ + τ₄))
        have hadd₁ := integral_add (hq₁.const_mul τ₁) (hq₂.const_mul τ₂)
        simp only [Pi.add_apply] at hadd₃ hadd₂ hadd₁
        rw [hadd₃, hadd₂, hadd₁]
        simp only [integral_const_mul, R]
  rw [hQ]
  change (∫ x, N x * q x * φ x ∂μ) ≤ _ at hmono
  change (∫ x, N x * q x * φ x ∂μ) ≤
    E * τ₁ * (∫ x, H₁ x ^ 2 * w₁ x ∂μ) + E * τ₂ * (∫ x, H₂ x ^ 2 * w₂ x ∂μ) +
      (τ₃ / E * Y ^ 2) * (∫ x, ω x ^ 2 * φ x ∂μ) +
      (τ₄ / E * Y ^ 2) * (∫ x, ωX x ^ 2 * σ x ∂μ) +
      E * (∫ x, R x * q x ^ 2 * φ x ∂μ) at hmono
  rw [henergy] at hmono
  linarith

end DeGregorio.LinearStability
