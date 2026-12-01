/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Estimates
public import NavierStokes.Nonuniqueness.Exact.Appendix.SobolevStrain
public import PDE.Fluid.NavierStokes.Stationary.ConvectionHolder

/-!
# The estimates (4.49) to (4.58) of Hou, Wang and Yang for fields of `H¹(ℝ³)³`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.4, pp. 39-40:

> Since `∇·U = 0`, `⟨(U·∇)v₁, v₁⟩ = 0`; (A.2) and Lemma 6 give
> `|⟨(v₁·∇)U, v₁⟩| ≤ (1/√3) ‖∇U‖₂ ‖v₁‖₄² ≤ ‖∇U‖₂ / (2π√3) (‖v₁‖₂² + ‖∇v₁‖₂²)`. Hence
> `|⟨(U·∇)v₁ + (v₁·∇)U, v₁⟩| ≤ ‖∇U‖₂ / (2π√3) (‖v₁‖₂² + ‖∇v₁‖₂²)`, `|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂` (4.54).
> Integration by parts, (A.2), and (A.1) give
> `|⟨(U·∇)v₂ + (v₂·∇)U, v₁⟩| = 2 |⟨U ⊗ v₂, Sv₁⟩| ≤ (2/√3) ‖∇v₁‖₂ ‖U v₂‖₂
>   ≤ (2K₄/√3) ‖∇U‖₂ ‖∇v₁‖₂ ‖v₂‖₂^{1/2} ‖∇v₂‖₂^{1/2}`.
> Using (4.21) yields `… ≤ (2K₄/√3) ‖∇U‖₂ (Θ_φ^v Θ_∇φ^v)^{1/2} ‖v₁‖₂ ‖∇v₁‖₂`.

## Motivation

Which bounds of the perturbation terms of the eigenpair problem hold for all fields, before
any ball or any finite-rank data is fixed?

## The idea

Each term is a value of the convection form `b(u, v, w) = ∫ (u·∇)v·w` on `H¹(ℝ³)³`:
`⟨(U·∇)v₁, v₁⟩ = b(U, v₁, v₁)`, `⟨(v₁·∇)U, v₁⟩ = b(v₁, U, v₁)`, `λ_con = b(v̄, U, v̄)`. The form is
skew in its last two arguments for a divergence-free advecting field, so the first term
vanishes and derivatives can be moved off `v₂`. A symmetrized pair of terms sees only the
strain of the middle field, which Lemma 7 bounds with the constant `1/√3`, and Lemma 6 bounds
the `L⁴` and product norms that remain. Terms with the bounded fields `v̄` and `∇v̄` need only
the Cauchy–Schwarz inequality.

## Main results

* `lamCon`: `λ_con = ⟨v̄·∇U, v̄⟩` of (4.6). `abs_lamCon_le`, `abs_lamCon_le_of_norm_eq_one` (all
  fields): `|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂ ‖v̄‖₂`, and `≤ ‖v̄‖_∞ ‖∇U‖₂` for `‖v̄‖₂ = 1`.
* `abs_linearizedConvection_self_le` (all divergence-free `U` and all `v₁`): (4.54).
* `abs_linearizedConvection_cross_le`, `abs_linearizedConvection_cross_le_of_bounds` (all
  divergence-free `U`, `v₂`, `v₁`): the two lines of the display after (4.54).
* `lamLinU`, `abs_lamLinU_add_G_le` (all fields with `v̄`, `∇v̄` bounded): the functional
  `w ↦ ⟨-(U·∇)v̄ + (∇U)ᵀ v̄, w⟩` of (4.49) and the bound (4.52) of `g_U`.
* `abs_inner_add_inner_le_h1Norm` (all fields): (4.51) from the representation after (4.50).
* `abs_linearizedConvection_le_of_bounded` (all fields with `v̄`, `∇v̄` bounded): the first two
  terms of (4.58).
* `quadratic_le_form_fields` (all fields with the stated bounds): (4.55) without the feedback term,
  for a whole-space quadratic form.

## Readings

* `‖v̄‖_∞` and `‖∇v̄‖_∞` enter as almost everywhere bounds `S`, `L` of the length of `v̄` and of
  the Frobenius norm of its weak gradient (Section 1.7).
* (4.54) does not need `v₁` divergence-free, and the second estimate needs `U`, `v₂` and `v₁`
  divergence-free. The paper states both on `H¹_R`.
* The paper writes `|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂`, which uses the normalization `‖v̄‖₂ = 1`.
* (4.54) and the estimate after it use Lemma 6 with the constant `K₄ = 2 / (3^{3/4} π)`,
  `SobolevSpace.Inequalities.sobolevProductConstantThree`.

## Relations

Uses `Stationary.convectionTrilinear_self_eq_zero`, `Stationary.abs_convectionTrilinear_self_le`,
`Stationary.abs_convectionTrilinear_cross_le`, the bounds of
`PDE/Fluid/NavierStokes/Stationary/ConvectionHolder.lean`, and the scalar
statements `mul_add_mul_le_sqrt_mul_sqrt`, `quadratic_le_form` of `Eigenpair/Estimates.lean`.
`Coefficients` is the structure of `Constants/Defs.lean` for (4.56).

## What stays open

The forms on the balls that these estimates bound, and the identity after (4.50), which is a
hypothesis of `abs_inner_add_inner_le_h1Norm`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Inequalities
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Real

namespace NavierStokes.Nonuniqueness.Exact.Eigenpair

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **`λ_con = ⟨v̄·∇U, v̄⟩`** of (4.6), p. 29, as a value of the convection form. -/
def lamCon (U vbar : H) : ℝ := Stationary.convectionTrilinear vbar U vbar

/-- **The second part of (4.54)**, p. 39: `|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂ ‖v̄‖₂`, with `S` an almost
everywhere bound of `|v̄|`. -/
theorem abs_lamCon_le (U vbar : H) {S : ℝ}
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative vbar x‖ ≤ S) :
    |lamCon U vbar| ≤ S * ‖Stationary.gradientCLM U‖ * ‖Stationary.massCLM vbar‖ :=
  Stationary.abs_convectionTrilinear_le_of_norm_le_left vbar U vbar hS

/-- **`|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂`** (4.54), p. 39, for a normalized `v̄`. -/
theorem abs_lamCon_le_of_norm_eq_one (U vbar : H) {S : ℝ}
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative vbar x‖ ≤ S)
    (hnorm : ‖Stationary.massCLM vbar‖ = 1) :
    |lamCon U vbar| ≤ S * ‖Stationary.gradientCLM U‖ := by
  have h := abs_lamCon_le U vbar hS
  rwa [hnorm, mul_one] at h

/-- **(4.54)**, p. 39: for a divergence-free `U` and any `v₁` in `H¹(ℝ³)³`,
`|⟨(U·∇)v₁ + (v₁·∇)U, v₁⟩| ≤ ‖∇U‖₂ / (2π√3) (‖v₁‖₂² + ‖∇v₁‖₂²)`. The first term vanishes, the
second is at most `(1/√3) ‖∇U‖₂ ‖v₁‖₄²` by (A.2), and Lemma 6 bounds `‖v₁‖₄²`. -/
theorem abs_linearizedConvection_self_le {U : H} (hU : Stationary.divergenceCLM U = 0) (v₁ : H) :
    |Stationary.convectionTrilinear U v₁ v₁ + Stationary.convectionTrilinear v₁ U v₁| ≤
      ‖Stationary.gradientCLM U‖ / (2 * π * √3) *
        (‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2) := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Stationary.convectionTrilinear_self_eq_zero hU v₁, zero_add]
  calc _ ≤ 1 / √3 * ‖Stationary.gradientCLM U‖ *
        (eLpNorm (Stationary.representative v₁) 4 volume).toReal ^ 2 :=
      Stationary.abs_convectionTrilinear_self_le hU v₁
    _ ≤ 1 / √3 * ‖Stationary.gradientCLM U‖ *
        ((‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2) / (2 * π)) :=
      mul_le_mul_of_nonneg_left (Stationary.toReal_eLpNorm_four_representative_sq_le_add v₁)
        (by positivity)
    _ = _ := by
      field_simp

/-- **The display after (4.54), first line**, p. 40: for divergence-free `U`, `v₂`, `v₁`,
`|⟨(U·∇)v₂ + (v₂·∇)U, v₁⟩| ≤ (2K₄/√3) ‖∇U‖₂ ‖∇v₁‖₂ ‖v₂‖₂^{1/2} ‖∇v₂‖₂^{1/2}`, `K₄ = 2/(3^{3/4}π)`.
-/
theorem abs_linearizedConvection_cross_le {U v₂ v₁ : H}
    (hU : Stationary.divergenceCLM U = 0) (h₂ : Stationary.divergenceCLM v₂ = 0)
    (h₁ : Stationary.divergenceCLM v₁ = 0) :
    |Stationary.convectionTrilinear U v₂ v₁ + Stationary.convectionTrilinear v₂ U v₁| ≤
      2 * sobolevProductConstantThree / √3 * ‖Stationary.gradientCLM U‖ *
        ‖Stationary.gradientCLM v₁‖ * ‖Stationary.massCLM v₂‖ ^ (1 / 2 : ℝ) *
        ‖Stationary.gradientCLM v₂‖ ^ (1 / 2 : ℝ) := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  calc _ ≤ 2 / √3 * ‖Stationary.gradientCLM v₁‖ * (eLpNorm (fun x ↦
        ‖Stationary.representative U x‖ * ‖Stationary.representative v₂ x‖) 2 volume).toReal :=
      Stationary.abs_convectionTrilinear_cross_le hU h₂ h₁
    _ ≤ 2 / √3 * ‖Stationary.gradientCLM v₁‖ * (sobolevProductConstantThree *
        ‖Stationary.gradientCLM U‖ * ‖Stationary.massCLM v₂‖ ^ (1 / 2 : ℝ) *
        ‖Stationary.gradientCLM v₂‖ ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Stationary.toReal_eLpNorm_norm_mul_norm_representative_le U v₂) (by positivity)
    _ = _ := by ring

/-- **The display after (4.54), second line**, p. 40: with the bounds (4.21),
`‖v₂‖₂ ≤ Θ_φ ‖v₁‖₂` and `‖∇v₂‖₂ ≤ Θ_∇φ ‖v₁‖₂`, and `g ≥ ‖∇U‖₂`,
`|⟨(U·∇)v₂ + (v₂·∇)U, v₁⟩| ≤ (2/√3) K₄ g (Θ_φ Θ_∇φ)^{1/2} ‖v₁‖₂ ‖∇v₁‖₂`. -/
theorem abs_linearizedConvection_cross_le_of_bounds {U v₂ v₁ : H}
    (hU : Stationary.divergenceCLM U = 0) (h₂ : Stationary.divergenceCLM v₂ = 0)
    (h₁ : Stationary.divergenceCLM v₁ = 0) {g Θφ Θdφ : ℝ} (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ)
    (hg : ‖Stationary.gradientCLM U‖ ≤ g)
    (h421 : ‖Stationary.massCLM v₂‖ ≤ Θφ * ‖Stationary.massCLM v₁‖)
    (h421' : ‖Stationary.gradientCLM v₂‖ ≤ Θdφ * ‖Stationary.massCLM v₁‖) :
    |Stationary.convectionTrilinear U v₂ v₁ + Stationary.convectionTrilinear v₂ U v₁| ≤
      2 / √3 * sobolevProductConstantThree * g * √(Θφ * Θdφ) * ‖Stationary.massCLM v₁‖ *
        ‖Stationary.gradientCLM v₁‖ := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hK := sobolevProductConstantThree_pos.le
  have hx := norm_nonneg (Stationary.massCLM v₁)
  have hy := norm_nonneg (Stationary.gradientCLM v₁)
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  -- `‖v₂‖₂^{1/2} ‖∇v₂‖₂^{1/2} ≤ (Θ_φ Θ_∇φ)^{1/2} ‖v₁‖₂`.
  have hroot : ‖Stationary.massCLM v₂‖ ^ (1 / 2 : ℝ) * ‖Stationary.gradientCLM v₂‖ ^ (1 / 2 : ℝ) ≤
      √(Θφ * Θdφ) * ‖Stationary.massCLM v₁‖ := by
    have e : √(Θφ * Θdφ) * ‖Stationary.massCLM v₁‖ =
        (Θφ * ‖Stationary.massCLM v₁‖) ^ (1 / 2 : ℝ) *
          (Θdφ * ‖Stationary.massCLM v₁‖) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (mul_nonneg hΘφ hx),
        show Θφ * ‖Stationary.massCLM v₁‖ * (Θdφ * ‖Stationary.massCLM v₁‖) =
          Θφ * Θdφ * ‖Stationary.massCLM v₁‖ ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hΘφ hΘdφ), Real.sqrt_sq hx]
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h421 (by norm_num))
      (Real.rpow_le_rpow (norm_nonneg _) h421' (by norm_num))
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (mul_nonneg hΘφ hx) _)
  calc _ ≤ 2 * sobolevProductConstantThree / √3 * ‖Stationary.gradientCLM U‖ *
        ‖Stationary.gradientCLM v₁‖ * ‖Stationary.massCLM v₂‖ ^ (1 / 2 : ℝ) *
        ‖Stationary.gradientCLM v₂‖ ^ (1 / 2 : ℝ) := abs_linearizedConvection_cross_le hU h₂ h₁
    _ = 2 * sobolevProductConstantThree / √3 * ‖Stationary.gradientCLM U‖ *
        ‖Stationary.gradientCLM v₁‖ * (‖Stationary.massCLM v₂‖ ^ (1 / 2 : ℝ) *
        ‖Stationary.gradientCLM v₂‖ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 2 * sobolevProductConstantThree / √3 * g * ‖Stationary.gradientCLM v₁‖ *
        (√(Θφ * Θdφ) * ‖Stationary.massCLM v₁‖) := by
      gcongr
    _ = _ := by ring

/-- **The part of `λ_lin` that carries `U`** ((4.49), p. 39): the functional
`w ↦ ⟨-(U·∇)v̄ + (∇U)ᵀ v̄, w⟩ = b(w, U, v̄) - b(U, v̄, w)` on `H¹(ℝ³)³`. -/
def lamLinU (U vbar : H) : StrongDual ℝ H :=
  (Stationary.convectionTrilinear.flip U).flip vbar - Stationary.convectionTrilinear U vbar

/-- Evaluation of `lamLinU`. -/
theorem lamLinU_apply (U vbar w : H) : lamLinU U vbar w =
    Stationary.convectionTrilinear w U vbar - Stationary.convectionTrilinear U vbar w :=
  rfl

/-- **(4.52)**, p. 39, before the factor `1 + Θ_φ^v`: with `S ≥ |v̄|` and `L ≥ |∇v̄|` almost
everywhere, `|⟨-(U·∇)v̄ + (∇U)ᵀ v̄, w⟩| ≤ (‖∇v̄‖_∞ ‖U‖₂ + ‖v̄‖_∞ ‖∇U‖₂) ‖w‖₂`. -/
theorem abs_lamLinU_le (U vbar w : H) {S L : ℝ}
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative vbar x‖ ≤ S)
    (hL : ∀ᵐ x ∂volume,
      √(∑ k, ∑ i, Stationary.gradientRepresentative vbar x k i ^ 2) ≤ L) :
    |lamLinU U vbar w| ≤ (L * ‖Stationary.massCLM U‖ + S * ‖Stationary.gradientCLM U‖) *
      ‖Stationary.massCLM w‖ := by
  have h1 := Stationary.abs_convectionTrilinear_le_of_norm_le_right w U vbar hS
  have h2 := Stationary.abs_convectionTrilinear_le_of_gradient_le U vbar w hL
  rw [lamLinU_apply]
  calc _ ≤ |Stationary.convectionTrilinear w U vbar| +
        |Stationary.convectionTrilinear U vbar w| := abs_sub _ _
    _ ≤ S * ‖Stationary.massCLM w‖ * ‖Stationary.gradientCLM U‖ +
        L * ‖Stationary.massCLM U‖ * ‖Stationary.massCLM w‖ := add_le_add h1 h2
    _ = _ := by ring

/-- **(4.52)**, p. 39: `‖g_U‖₂ ≤ ε₅ := (1 + Θ_φ^v) (‖∇v̄‖_∞ ‖U‖₂ + ‖v̄‖_∞ ‖∇U‖₂)`, as a bound of
the functional `w ↦ ⟨g_U, w⟩ = ⟨-(U·∇)v̄ + (∇U)ᵀ v̄, (I + G^v) w⟩`, for a map `G` with
`‖G w‖₂ ≤ Θ_φ ‖w‖₂` ((4.21)). -/
theorem abs_lamLinU_add_G_le (U vbar : H) (G : H →L[ℝ] H) {S L Θφ : ℝ}
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative vbar x‖ ≤ S)
    (hL : ∀ᵐ x ∂volume,
      √(∑ k, ∑ i, Stationary.gradientRepresentative vbar x k i ^ 2) ≤ L)
    (h421 : ∀ w : H, ‖Stationary.massCLM (G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖) (w : H) :
    |lamLinU U vbar (w + G w)| ≤
      (1 + Θφ) * (L * ‖Stationary.massCLM U‖ + S * ‖Stationary.gradientCLM U‖) *
        ‖Stationary.massCLM w‖ := by
  have hL0 : 0 ≤ L := by
    obtain ⟨x, hx⟩ := hL.exists
    exact (Real.sqrt_nonneg _).trans hx
  have hS0 : 0 ≤ S := by
    obtain ⟨x, hx⟩ := hS.exists
    exact (norm_nonneg _).trans hx
  have hsum : ‖Stationary.massCLM (w + G w)‖ ≤ (1 + Θφ) * ‖Stationary.massCLM w‖ := by
    rw [map_add]
    linarith [norm_add_le (Stationary.massCLM w) (Stationary.massCLM (G w)), h421 w]
  calc _ ≤ (L * ‖Stationary.massCLM U‖ + S * ‖Stationary.gradientCLM U‖) *
        ‖Stationary.massCLM (w + G w)‖ := abs_lamLinU_le U vbar (w + G w) hS hL
    _ ≤ (L * ‖Stationary.massCLM U‖ + S * ‖Stationary.gradientCLM U‖) *
        ((1 + Θφ) * ‖Stationary.massCLM w‖) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **(4.51)**, p. 39, for a pairing: if `⟨g₀, v₁⟩ = ⟨∇w_η, ∇v₁⟩ + ⟨E_η, v₁⟩` (the identity after
(4.50)), then `|⟨g₀, v₁⟩| ≤ M₅ ‖v₁‖_{H¹,η}` with `M₅ = (‖∇w_η‖₂² + ‖E_η‖₂² / η)^{1/2}`. Here
`A = ∇w_η` and `E = E_η` are any elements of the gradient and mass spaces. -/
theorem abs_inner_add_inner_le_h1Norm {η : ℝ} (hη : 0 < η)
    (A : PiLp 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)))
    (E : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)) (v₁ : H) :
    |⟪A, Stationary.gradientCLM v₁⟫ + ⟪E, Stationary.massCLM v₁⟫| ≤
      √(‖A‖ ^ 2 + ‖E‖ ^ 2 / η) *
        √(η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2) :=
  calc _ ≤ |⟪A, Stationary.gradientCLM v₁⟫| + |⟪E, Stationary.massCLM v₁⟫| := abs_add_le _ _
    _ ≤ ‖A‖ * ‖Stationary.gradientCLM v₁‖ + ‖E‖ * ‖Stationary.massCLM v₁‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ _ := mul_add_mul_le_sqrt_mul_sqrt hη

/-- **The first terms of (4.58)**, p. 40: with `S ≥ |v̄|` and `L ≥ |∇v̄|` almost everywhere,
`|⟨(U₁·∇)v̄ + (v̄·∇)U₁, g⟩| ≤ (‖∇v̄‖_∞ ‖U₁‖₂ + ‖v̄‖_∞ ‖∇U₁‖₂) ‖g‖₂`. -/
theorem abs_linearizedConvection_le_of_bounded (U₁ vbar g : H) {S L : ℝ}
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative vbar x‖ ≤ S)
    (hL : ∀ᵐ x ∂volume,
      √(∑ k, ∑ i, Stationary.gradientRepresentative vbar x k i ^ 2) ≤ L) :
    |Stationary.convectionTrilinear U₁ vbar g + Stationary.convectionTrilinear vbar U₁ g| ≤
      (L * ‖Stationary.massCLM U₁‖ + S * ‖Stationary.gradientCLM U₁‖) *
        ‖Stationary.massCLM g‖ := by
  have h1 := Stationary.abs_convectionTrilinear_le_of_gradient_le U₁ vbar g hL
  have h2 := Stationary.abs_convectionTrilinear_le_of_norm_le_left vbar U₁ g hS
  calc _ ≤ |Stationary.convectionTrilinear U₁ vbar g| +
        |Stationary.convectionTrilinear vbar U₁ g| := abs_add_le _ _
    _ ≤ L * ‖Stationary.massCLM U₁‖ * ‖Stationary.massCLM g‖ +
        S * ‖Stationary.gradientCLM U₁‖ * ‖Stationary.massCLM g‖ := add_le_add h1 h2
    _ = _ := by ring

/-- **(4.55) without the feedback term, for fields**, p. 40. Let `U` and `v₁` be
divergence-free, let `G` map `v₁` to a divergence-free `v₂ = G v₁` with the bounds (4.21), let
`T₁ ≥ (¼ - η₁ - λ̄ - M₂) ‖v₁‖₂² + (1 - M₁) ‖∇v₁‖₂²` (Lemma 3), let `g ≥ ‖∇U‖₂`,
`lcon ≥ |λ_con|` and `|⟨v₁ + v₂, v₁⟩| ≤ Θ_s ‖v₁‖₂²`. With the coefficients (4.56),

`a ‖v₁‖₂² + b ‖∇v₁‖₂² - c ‖v₁‖₂ ‖∇v₁‖₂ ≤
  T₁ + ⟨(U·∇)v₁ + (v₁·∇)U, v₁⟩ + ⟨(U·∇)v₂ + (v₂·∇)U, v₁⟩ - λ_con ⟨v₁ + v₂, v₁⟩`. -/
theorem quadratic_le_form_fields {U vbar v₁ : H} (G : H →L[ℝ] H)
    (hU : Stationary.divergenceCLM U = 0) (h₁ : Stationary.divergenceCLM v₁ = 0)
    (h₂ : Stationary.divergenceCLM (G v₁) = 0)
    {η₁ lam M₁ M₂ g Θs lcon Θφ Θdφ a b c T₁ : ℝ}
    (hco : Coefficients sobolevProductConstantThree η₁ lam M₁ M₂ g Θs lcon Θφ Θdφ a b c)
    (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ) (hg : ‖Stationary.gradientCLM U‖ ≤ g)
    (hlcon : |lamCon U vbar| ≤ lcon)
    (h421 : ‖Stationary.massCLM (G v₁)‖ ≤ Θφ * ‖Stationary.massCLM v₁‖)
    (h421' : ‖Stationary.gradientCLM (G v₁)‖ ≤ Θdφ * ‖Stationary.massCLM v₁‖)
    (hΘs : |⟪Stationary.massCLM (v₁ + G v₁), Stationary.massCLM v₁⟫| ≤
      Θs * ‖Stationary.massCLM v₁‖ ^ 2)
    (hT₁ : (1 / 4 - η₁ - lam - M₂) * ‖Stationary.massCLM v₁‖ ^ 2 +
      (1 - M₁) * ‖Stationary.gradientCLM v₁‖ ^ 2 ≤ T₁) :
    a * ‖Stationary.massCLM v₁‖ ^ 2 + b * ‖Stationary.gradientCLM v₁‖ ^ 2 -
        c * ‖Stationary.massCLM v₁‖ * ‖Stationary.gradientCLM v₁‖ ≤
      T₁ + (Stationary.convectionTrilinear U v₁ v₁ + Stationary.convectionTrilinear v₁ U v₁) +
        (Stationary.convectionTrilinear U (G v₁) v₁ +
          Stationary.convectionTrilinear (G v₁) U v₁) -
        lamCon U vbar * ⟪Stationary.massCLM (v₁ + G v₁), Stationary.massCLM v₁⟫ := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hx := norm_nonneg (Stationary.massCLM v₁)
  have hy := norm_nonneg (Stationary.gradientCLM v₁)
  refine quadratic_le_form hco hx hy hT₁ ?_
      (abs_linearizedConvection_cross_le_of_bounds hU h₂ h₁ hΘφ hΘdφ hg h421 h421') ?_
  · refine (abs_linearizedConvection_self_le hU v₁).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_right hg (by positivity)
  · rw [abs_mul]
    calc _ ≤ lcon * (Θs * ‖Stationary.massCLM v₁‖ ^ 2) :=
          mul_le_mul hlcon hΘs (abs_nonneg _) ((abs_nonneg _).trans hlcon)
      _ = _ := by ring

end NavierStokes.Nonuniqueness.Exact.Eigenpair
