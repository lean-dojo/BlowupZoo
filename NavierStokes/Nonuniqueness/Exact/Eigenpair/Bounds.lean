/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Fields

/-!
# The bounds (4.53) and (4.58) of Hou, Wang and Yang for the fields of Section 4.4

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.4, pp. 39-40:

> Combining (4.51) and (4.52), we obtain
> `|λ_lin((I + G^v) v₁)| ≤ (M₅^v + ε₅^v / √η_v) ‖v₁‖_{H¹,η_v}` (4.53). Since `g₀, g_U ∈ L²`,
> `λ_lin (I + G^v)` extends to a continuous linear functional on `L²`.
>
> `‖Ê_v‖₂ ≤ ε_v + (‖∇v̄‖_∞ + Θ_F^U) ‖U₁‖₂ + ‖v̄‖_∞ ‖∇U₁‖₂
>   ≤ ε_v + J(a^U, b^U, c^U, ε_U; p, q) =: ε̂_v` (4.58).

## Motivation

`Fields.exists_correction` takes (4.53), the continuity of `λ_lin (I + G^v)` in `L²` and (4.58)
as hypotheses on the functionals of the fields. From which bounds of the fields themselves do
they follow?

## The idea

`λ_lin((I + G^v) w) = ⟨h₀, (I + G^v) w⟩ + ⟨-(U·∇)v̄ + (∇U)ᵀ v̄, (I + G^v) w⟩`. The second term is
bounded by (4.52). The first is bounded in `L²` by `‖h₀‖₂ (1 + Θ_φ) ‖w‖₂`, and on the
constrained class it is `⟨∇w_η, ∇w⟩ + ⟨E_η, w⟩` by the identity after (4.50), which (4.51)
bounds by `M₅ ‖w‖_{H¹,η}`. The load is `-⟨E_v, g⟩ - ⟨(U·∇)v̄ + (v̄·∇)U, g⟩` with `U = U₁ + U₂`; the
`U₁` part is bounded with `‖v̄‖_∞`, `‖∇v̄‖_∞`, the `U₂ = G^U U₁` part with the constant `Θ_F^U` of
(4.57), and (4.43) bounds the combination of `‖U₁‖₂` and `‖∇U₁‖₂`.

## Main results

All for all fields with the stated bounds (scope: all).

* `Fields.abs_lamLin_le_mass`:
  `|λ_lin((I + G^v) w)| ≤ (1 + Θ_φ)(‖h₀‖₂ + ‖∇v̄‖_∞ ‖U‖₂ + ‖v̄‖_∞ ‖∇U‖₂) ‖w‖₂`.
* `Fields.abs_lamLin_le_h1Norm`: (4.53) on the constrained class, with
  `M₅ = (‖∇w_η‖₂² + ‖E_η‖₂² / η)^{1/2}` and `ε₅ = (1 + Θ_φ)(‖∇v̄‖_∞ ‖U‖₂ + ‖v̄‖_∞ ‖∇U‖₂)`.
* `Fields.abs_forcing_le`: (4.58) as a bound of the load, `|⟨Ê_v, g⟩| ≤ (ε_v + J) ‖g‖₂`.

## Readings

* `‖v̄‖_∞` and `‖∇v̄‖_∞` are almost everywhere bounds `S`, `L` of `|v̄|` and of the Frobenius norm
  of the weak gradient of `v̄`.
* The identity after (4.50), `⟨g₀, v₁⟩ = ⟨∇w_η, ∇v₁⟩ + ⟨E_η, v₁⟩` on the constrained class, is the
  hypothesis `h450`, with `∇w_η` and `E_η` any elements of the gradient and mass spaces.
* The bound of the `U₂` part of the load by `Θ_F^U ‖U₁‖₂` ((4.57)) is the hypothesis `h457`.
* (4.58) is stated for the pairing with a test field; the contractivity of `P_v Π` is not
  needed in this form.

## Relations

Uses `abs_inner_add_inner_le_h1Norm`, `abs_lamLinU_add_G_le`, `abs_lamLin_le_h1Norm`,
`abs_linearizedConvection_le_of_bounded` and `J` of `Constants/Defs.lean`. The three results are the
hypotheses `hℓ2`, `h453` and `h458` of `Fields.exists_correction`.

## What stays open

`h450` and `h457` for given fields.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact.Eigenpair.Fields

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)

variable {F : Type*} [Fintype F] {Ubar : ℝ^3 → ℝ^3} {ρ₀ : ℝ}

/-- The mass of `(I + G^v) w` is at most `(1 + Θ_φ) ‖w‖₂`, by (4.21). -/
theorem norm_massCLM_add_G_le (D : Fields F Ubar ρ₀) {Θφ : ℝ}
    (h421 : ∀ w : H, ‖Stationary.massCLM (D.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖) (w : H) :
    ‖Stationary.massCLM (w + D.G w)‖ ≤ (1 + Θφ) * ‖Stationary.massCLM w‖ := by
  rw [map_add]
  linarith [norm_add_le (Stationary.massCLM w) (Stationary.massCLM (D.G w)), h421 w]

/-- **`λ_lin (I + G^v)` is continuous in `L²`** (p. 39): with `S ≥ |v̄|`, `L ≥ |∇v̄|` almost
everywhere and the bound `Θ_φ` of `G^v`,

`|λ_lin((I + G^v) w)| ≤ (1 + Θ_φ) (‖h₀‖₂ + ‖∇v̄‖_∞ ‖U‖₂ + ‖v̄‖_∞ ‖∇U‖₂) ‖w‖₂`. -/
theorem abs_lamLin_le_mass (D : Fields F Ubar ρ₀) {S L Θφ : ℝ}
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative D.vbar x‖ ≤ S)
    (hL : ∀ᵐ x ∂volume,
      √(∑ k, ∑ i, Stationary.gradientRepresentative D.vbar x k i ^ 2) ≤ L)
    (h421 : ∀ w : H, ‖Stationary.massCLM (D.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖) (w : H) :
    |D.lamLin w| ≤ (1 + Θφ) *
      (‖D.h0‖ + L * ‖Stationary.massCLM D.U‖ + S * ‖Stationary.gradientCLM D.U‖) *
        ‖Stationary.massCLM w‖ := by
  have h1 : |⟪D.h0, Stationary.massCLM (w + D.G w)⟫| ≤
      ‖D.h0‖ * ((1 + Θφ) * ‖Stationary.massCLM w‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_massCLM_add_G_le D h421 w) (norm_nonneg _))
  have h2 := abs_lamLinU_add_G_le D.U D.vbar D.G hS hL h421 w
  rw [lamLin_apply]
  calc _ ≤ |⟪D.h0, Stationary.massCLM (w + D.G w)⟫| + |lamLinU D.U D.vbar (w + D.G w)| :=
        abs_add_le _ _
    _ ≤ ‖D.h0‖ * ((1 + Θφ) * ‖Stationary.massCLM w‖) + (1 + Θφ) *
        (L * ‖Stationary.massCLM D.U‖ + S * ‖Stationary.gradientCLM D.U‖) *
          ‖Stationary.massCLM w‖ := add_le_add h1 h2
    _ = _ := by ring

/-- **(4.53)**, p. 39, on the constrained class. Let `⟨h₀, (I + G^v) w⟩ = ⟨A, ∇w⟩ + ⟨E, w⟩` for
the divergence-free `w` of the odd class orthogonal to `v̄` (the identity after (4.50), with
`A = ∇w_η` and `E = E_η`). Then, with `M₅ = (‖A‖₂² + ‖E‖₂² / η)^{1/2}` (4.51) and
`ε₅ = (1 + Θ_φ)(‖∇v̄‖_∞ ‖U‖₂ + ‖v̄‖_∞ ‖∇U‖₂)` (4.52),

`|λ_lin((I + G^v) w)| ≤ (M₅ + ε₅ / √η) ‖w‖_{H¹,η}`. -/
theorem abs_lamLin_le_h1Norm (D : Fields F Ubar ρ₀) {η S L Θφ : ℝ} (hη : 0 < η) (hΘφ : 0 ≤ Θφ)
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative D.vbar x‖ ≤ S)
    (hL : ∀ᵐ x ∂volume,
      √(∑ k, ∑ i, Stationary.gradientRepresentative D.vbar x k i ^ 2) ≤ L)
    (h421 : ∀ w : H, ‖Stationary.massCLM (D.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (A : PiLp 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ))) (E : M)
    (h450 : ∀ w ∈ oddSectorH1, Stationary.divergenceCLM w = 0 →
      ⟪Stationary.massCLM w, Stationary.massCLM D.vbar⟫ = 0 →
      ⟪D.h0, Stationary.massCLM (w + D.G w)⟫ =
        ⟪A, Stationary.gradientCLM w⟫ + ⟪E, Stationary.massCLM w⟫) :
    ∀ w ∈ oddSectorH1, Stationary.divergenceCLM w = 0 →
      ⟪Stationary.massCLM w, Stationary.massCLM D.vbar⟫ = 0 →
      |D.lamLin w| ≤ (√(‖A‖ ^ 2 + ‖E‖ ^ 2 / η) +
          (1 + Θφ) * (L * ‖Stationary.massCLM D.U‖ + S * ‖Stationary.gradientCLM D.U‖) / √η) *
        √(η * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2) := by
  intro w hw hdiv horth
  have hL0 : 0 ≤ L := by
    obtain ⟨x, hx⟩ := hL.exists
    exact (Real.sqrt_nonneg _).trans hx
  have hS0 : 0 ≤ S := by
    obtain ⟨x, hx⟩ := hS.exists
    exact (norm_nonneg _).trans hx
  rw [lamLin_apply, h450 w hw hdiv horth]
  exact Eigenpair.abs_add_le_mul_sqrt hη (by positivity) (abs_inner_add_inner_le_h1Norm hη A E w)
    (abs_lamLinU_add_G_le D.U D.vbar D.G hS hL h421 w)

/-- **(4.58)**, p. 40, as a bound of the load. Let `U = U₁ + U₂` with `U₂ = G^U U₁`, let
`‖E_v‖₂ ≤ ε_v`, `S ≥ |v̄|`, `L ≥ |∇v̄|` almost everywhere, let `Θ_F` bound the `U₂` part
((4.57)), and let `U₁` satisfy (4.43) with `p = ‖∇v̄‖_∞ + Θ_F`, `q = ‖v̄‖_∞`. Then

`|⟨Ê_v, g⟩| ≤ (ε_v + J(a^U, b^U, c^U, ε_U; p, q)) ‖g‖₂`. -/
theorem abs_forcing_le (D : Fields F Ubar ρ₀) (U₁ U₂ : H) (hU : D.U = U₁ + U₂) {S L εv ΘF Jpq : ℝ}
    (hEv : ‖D.Ev‖ ≤ εv)
    (hS : ∀ᵐ x ∂volume, ‖Stationary.representative D.vbar x‖ ≤ S)
    (hL : ∀ᵐ x ∂volume,
      √(∑ k, ∑ i, Stationary.gradientRepresentative D.vbar x k i ^ 2) ≤ L)
    (h457 : ∀ z : H, |Stationary.convectionTrilinear U₂ D.vbar z +
      Stationary.convectionTrilinear D.vbar U₂ z| ≤
        ΘF * ‖Stationary.massCLM U₁‖ * ‖Stationary.massCLM z‖)
    (h443 : (L + ΘF) * ‖Stationary.massCLM U₁‖ + S * ‖Stationary.gradientCLM U₁‖ ≤ Jpq)
    (z : H) : |D.forcing z| ≤ (εv + Jpq) * ‖Stationary.massCLM z‖ := by
  have h1 : |⟪D.Ev, Stationary.massCLM z⟫| ≤ εv * ‖Stationary.massCLM z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hEv (norm_nonneg _))
  have h2 := abs_linearizedConvection_le_of_bounded U₁ D.vbar z hS hL
  have h3 := h457 z
  have h4 := mul_le_mul_of_nonneg_right h443 (norm_nonneg (Stationary.massCLM z))
  have hlin1 : Stationary.convectionTrilinear D.U D.vbar z =
      Stationary.convectionTrilinear U₁ D.vbar z + Stationary.convectionTrilinear U₂ D.vbar z := by
    rw [hU, map_add, add_apply, add_apply]
  have hlin2 : Stationary.convectionTrilinear D.vbar D.U z =
      Stationary.convectionTrilinear D.vbar U₁ z + Stationary.convectionTrilinear D.vbar U₂ z := by
    rw [hU, map_add, add_apply]
  have hF := forcing_apply D z
  rw [hlin1, hlin2] at hF
  rw [hF, abs_le]
  constructor <;> linarith [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3]

end NavierStokes.Nonuniqueness.Exact.Eigenpair.Fields
