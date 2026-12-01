/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.Basic
import Questions.NavierStokes

/-!
# Modulated and discrete self-similar forms, and an obstruction from the gradient at the centre

## Motivation

What excludes a self-similar form in a sense wider than a power law in time? A power law in
time with one length exponent (`NavierStokes/SelfSimilar/Basic.lean`) is the narrowest notion
of a self-similar form. This file treats two wider ones, so that "not self-similar" can be
proved in a form that does not depend on the choice of exponents: forms whose amplitude and
length scales are arbitrary functions of time, and discrete self-similarity. The results that
use it answer a part of question `zoom` (Hou's fifth question; thought experiment `zoom` of
the site): is the blowup self-similar near the singular point, and in which sense?

## The idea

A *modulated self-similar form* of a field `u` on `ℝ × E`, on a set `S` of space-time, is

`u (t, x) = λ(t) • U (σ(t) x)` for `(t, x) ∈ S`,

with an arbitrary amplitude `λ : ℝ → ℝ`, arbitrary continuous linear rescalings `σ(t)` of space
and a profile `U`. The self-similar forms of `Basic.lean` are the case `λ(t) = (1 - t)^(-α)`,
`σ(t) = (1 - t)^(-β) • id`; a form with different length scales in different directions is the
case of a diagonal `σ(t)`. A field is *discretely self-similar* with a factor `lam` when
`u (t, x) = lam^α • u (1 - lam (1 - t), lam^β • x)`.

Both make the derivatives `A(t) = D_x u (t, 0)` at two times proportional. For a modulated form on a
cylinder, `A(t₂) w = (λ(t₂) / λ(t₁)) • A(t₁) (σ(t₁)⁻¹ σ(t₂) w)`: along a common eigenvector `e` of
the rescalings, the vectors `A(t) e` at different times are parallel. For a discretely self-similar
field, `A(t) = lam^(α + β) • A(1 - lam (1 - t))`. Two parallel vectors cannot carry two power laws
`c₁ (1 - t)^(-a₁)` and `c₂ (1 - t)^(-a₂)` with `a₁ ≠ a₂` in two of their components. So if two
entries of `A(t) e` grow at two different rates, the field has, on a cylinder, no discrete form and
no modulated form whose invertible rescalings keep the line of `e`.

## Main results

All statements are for all fields on a real normed space with values in a real normed space.
No regularity of the amplitude, the rescalings or the profile is assumed.

* **definition** `NavierStokes.SelfSimilar.ModulatedOn`: the field has the modulated form
  `u (t, x) = lam t • U (σ t x)` on a set (an abbreviation of `Set.EqOn`).
* **definition** `NavierStokes.SelfSimilar.DiscreteOn`: the field is discretely self-similar
  on a set, `u (t, x) = lam^α • u (1 - lam (1 - t), lam^β • x)` (an abbreviation of
  `Set.EqOn`).
* **general lemma** `NavierStokes.SelfSimilar.rate_eq_of_smul_eq`: two parallel vectors on which two
  continuous linear functionals take the values `cᵢ (1 - t)^(-aᵢ)` of two power laws at two
  different times `t₁, t₂ < 1`, with `c₁ ≠ 0` and `c₂ ≠ 0`, have `a₁ = a₂`. This is the core of
  both obstructions.
* **general lemma** `NavierStokes.SelfSimilar.ModulatedOn.fderiv_apply`: the relation between the
  derivatives at the origin at two times of a modulated form on a cylinder, given a continuous
  linear right inverse of `σ(t₁)` and `lam t₁ ≠ 0`.
* **general lemma** `NavierStokes.SelfSimilar.ModulatedOn.eq_of_two_rates`: let `u` have a modulated
  form on a cylinder `T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`); suppose that for `T < t < 1` the map
  `σ(t)` has a continuous linear two-sided inverse and the eigenvector `e`, that `u (t, ·)` is
  differentiable at `0`, and that two continuous linear functionals of `D_x u (t, 0) e` are
  `c₁ (1 - t)^(-a₁)` and `c₂ (1 - t)^(-a₂)` with `c₁, c₂ ≠ 0`. Then `a₁ = a₂`.
* **general lemma** `NavierStokes.SelfSimilar.DiscreteOn.eq_of_two_rates`: the same conclusion for a
  discretely self-similar field on a cylinder, with a factor `lam > 0`, `lam ≠ 1`, under the
  differentiability and the two power laws.

## Relations

* Inside the file: `ModulatedOn.eq_of_two_rates` uses `ModulatedOn.fderiv_apply` and
  `rate_eq_of_smul_eq`; `DiscreteOn.eq_of_two_rates` uses `rate_eq_of_smul_eq`.
* `SelfSimilarOn.modulatedOn`: a self-similar form is a modulated form, and
  `exists_inverse_rpow_smul_id`: its rescalings `(1 - t)^(-β) • id` satisfy the hypothesis on
  the rescalings of `ModulatedOn.eq_of_two_rates`. So a statement "no modulated form" implies
  "no self-similar form" (`not_selfSimilarOn_of_coreIsBase` is proved this way).
* `field_discreteOn`, `SelfSimilarOn.discreteOn`: `field α β U` is discretely self-similar with
  every factor `lam > 0`, and a self-similar form on a cylinder gives discrete self-similarity
  on a cylinder for every factor `0 < lam < 1`. So "not discretely self-similar on any
  cylinder" also implies "no self-similar form on any cylinder"
  (`not_selfSimilarOn_of_not_discreteOn` of `NavierStokes/SelfSimilar/Relations.lean`).
* Used by `NavierStokes/SelfSimilar/OriginGradient.lean`: `not_modulatedOn_of_coreIsBase` is
  `ModulatedOn.eq_of_two_rates` and `not_discreteOn_of_coreIsBase` is
  `DiscreteOn.eq_of_two_rates`, with the strain `-2 (1 - t)^(-1)` and the rotation rate
  `ω₀ (1 - t)^(-(1 + h))` of the flow at its singular point.
* LeanPDE has the modulated form with isotropic rescalings: `ModulatedOn` with
  `σ(t) = μ(t) • id` is its `scaledProfileAnsatz` (`modulatedOn_smul_id_iff` in
  `NavierStokes/SelfSimilar/Atlas.lean`). The obstructions of this file are not in LeanPDE.
  Apart from the module of the questions, the module imports Mathlib only (through
  `Basic.lean`); it is a candidate for the similarity folder of PDEAtlas.

## What stays open

The obstruction uses the first derivative at the centre only, so it cannot see a form whose
rescalings move the direction `e`: with freely chosen invertible `σ(t)` the gradients at the
centre of a field with invertible gradients can always be matched. Rescalings of the values of
the field by linear maps, moving centres and profiles that depend on time are not treated. The
discrete notion has one factor and rescales space by a multiple of the identity. Asymptotic
self-similarity is not treated.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SelfSimilar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The field `u` has a modulated self-similar form on the set `S`, with amplitude `lam`,
rescalings `σ` and profile `U`: `u (t, x) = lam t • U (σ t x)` for `(t, x) ∈ S`. It is a
`Set.EqOn`, so `Set.EqOn.mono` restricts it to subsets. Nothing is asked of `lam` and `σ`:
invertibility of the rescalings is a hypothesis of the theorems that need it. -/
abbrev ModulatedOn (u : ℝ × E → F) (lam : ℝ → ℝ) (σ : ℝ → E →L[ℝ] E) (U : E → F)
    (S : Set (ℝ × E)) : Prop :=
  EqOn u (fun z ↦ lam z.1 • U (σ z.1 z.2)) S

/-- **A self-similar form is a modulated form**, with the amplitude `(1 - t)^(-α)` and the
rescalings `(1 - t)^(-β) • id`. -/
theorem SelfSimilarOn.modulatedOn {u : ℝ × E → F} {α β : ℝ} {U : E → F} {S : Set (ℝ × E)}
    (hu : SelfSimilarOn u α β U S) :
    ModulatedOn u (fun t ↦ (1 - t) ^ (-α))
      (fun t ↦ (1 - t) ^ (-β) • ContinuousLinearMap.id ℝ E) U S := fun _ hz ↦ hu hz

/-- **The rescalings of a power law are invertible and keep every direction.** For `t < 1`
and every real `β` the map `(1 - t)^(-β) • id` has the two-sided inverse `(1 - t)^β • id`, and
every vector `e` is an eigenvector of it. This is the hypothesis on the rescalings in
`ModulatedOn.eq_of_two_rates`, for the modulated form of `SelfSimilarOn.modulatedOn`. -/
theorem exists_inverse_rpow_smul_id (β : ℝ) (e : E) {t : ℝ} (ht : t < 1) :
    ∃ (R : E →L[ℝ] E) (μ : ℝ),
      (∀ y, ((1 - t) ^ (-β) • ContinuousLinearMap.id ℝ E) (R y) = y) ∧
      (∀ x, R (((1 - t) ^ (-β) • ContinuousLinearMap.id ℝ E) x) = x) ∧
      ((1 - t) ^ (-β) • ContinuousLinearMap.id ℝ E) e = μ • e := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have h1 : (1 - t) ^ (-β) * (1 - t) ^ β = 1 := by
    rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
  have h2 : (1 - t) ^ β * (1 - t) ^ (-β) = 1 := by rw [mul_comm, h1]
  refine ⟨(1 - t) ^ β • ContinuousLinearMap.id ℝ E, (1 - t) ^ (-β), fun y ↦ ?_, fun x ↦ ?_, rfl⟩
  · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, smul_smul,
      h1, one_smul]
  · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, smul_smul,
      h2, one_smul]

/-! ## Two power laws along one direction -/

/-- **Two parallel vectors that carry two power laws.** Let `v₂ = κ • v₁`, and let two
continuous linear functionals take on `v₁` and `v₂` the values of two power laws at two
different times `t₁, t₂ < 1`: `ℓᵢ v₁ = cᵢ (1 - t₁)^(-aᵢ)` and `ℓᵢ v₂ = cᵢ (1 - t₂)^(-aᵢ)`, with
`c₁ ≠ 0` and `c₂ ≠ 0`. Then `a₁ = a₂`.

Why it matters: it is the common core of the obstructions to modulated and to discrete
self-similar forms. Idea of the proof: each functional gives the factor `κ` as the same power of
the ratio `(1 - t₂) / (1 - t₁) ≠ 1`, and `a ↦ r^a` is injective for `r > 0`, `r ≠ 1`. -/
theorem rate_eq_of_smul_eq {v₁ v₂ : F} {κ : ℝ} (hv : v₂ = κ • v₁) (ℓ₁ ℓ₂ : F →L[ℝ] ℝ)
    {t₁ t₂ a₁ a₂ c₁ c₂ : ℝ} (ht₁ : t₁ < 1) (ht₂ : t₂ < 1) (hne : t₁ ≠ t₂) (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) (h₁₁ : ℓ₁ v₁ = c₁ * (1 - t₁) ^ (-a₁)) (h₁₂ : ℓ₁ v₂ = c₁ * (1 - t₂) ^ (-a₁))
    (h₂₁ : ℓ₂ v₁ = c₂ * (1 - t₁) ^ (-a₂)) (h₂₂ : ℓ₂ v₂ = c₂ * (1 - t₂) ^ (-a₂)) : a₁ = a₂ := by
  have hτ₁ : 0 < 1 - t₁ := sub_pos.2 ht₁
  have hτ₂ : 0 < 1 - t₂ := sub_pos.2 ht₂
  set r : ℝ := (1 - t₂) / (1 - t₁) with hr
  have hr0 : 0 < r := div_pos hτ₂ hτ₁
  have hr1 : r ≠ 1 := by
    intro h
    rw [hr, div_eq_one_iff_eq hτ₁.ne'] at h
    exact hne (by linarith)
  have key : ∀ (ℓ : F →L[ℝ] ℝ) (c a : ℝ), c ≠ 0 → ℓ v₁ = c * (1 - t₁) ^ (-a) →
      ℓ v₂ = c * (1 - t₂) ^ (-a) → κ = r ^ (-a) := fun ℓ c a hc e1 e2 ↦ by
    rw [hv, map_smul, e1, smul_eq_mul] at e2
    have hsplit : (1 - t₂) ^ (-a) = (1 - t₁) ^ (-a) * r ^ (-a) := by
      rw [← Real.mul_rpow hτ₁.le hr0.le, hr, mul_div_cancel₀ _ hτ₁.ne']
    rw [hsplit] at e2
    have hne' : c * (1 - t₁) ^ (-a) ≠ 0 := mul_ne_zero hc (Real.rpow_pos_of_pos hτ₁ _).ne'
    have e3 : (c * (1 - t₁) ^ (-a)) * κ = (c * (1 - t₁) ^ (-a)) * r ^ (-a) := by
      linear_combination e2
    exact mul_left_cancel₀ hne' e3
  have hk := (key ℓ₁ c₁ a₁ hc₁ h₁₁ h₁₂).symm.trans (key ℓ₂ c₂ a₂ hc₂ h₂₁ h₂₂)
  have := (Real.rpow_right_inj hr0 hr1).1 hk
  linarith

/-! ## Modulated forms -/

/-- **The derivatives at the origin at two times.** Let `u` have a modulated form on the
cylinder `T < t < 1`, `‖x‖ < ρ`, `ρ > 0`, and let `t₁`, `t₂` be two times of the cylinder with
`lam t₁ ≠ 0` and a continuous linear right inverse `R₁` of `σ t₁` (`σ t₁ (R₁ y) = y`). If the
slices `u (t₁, ·)` and `u (t₂, ·)` have the derivatives `A₁` and `A₂` at the origin, then for
every vector `w`

`A₂ w = (lam t₂ / lam t₁) • A₁ (R₁ (σ t₂ w))`.

Why it matters: along a common eigenvector of the rescalings the gradients at two times are
parallel; `ModulatedOn.eq_of_two_rates` rests on this.
Idea of the proof: near the origin the slice at `t₂` is `lam t₂ / lam t₁` times the slice at
`t₁` composed with the linear map `R₁ ∘ σ t₂`; differentiate at the origin. -/
theorem ModulatedOn.fderiv_apply {u : ℝ × E → F} {lam : ℝ → ℝ} {σ : ℝ → E →L[ℝ] E}
    {U : E → F} {T ρ : ℝ} (hu : ModulatedOn u lam σ U (cylinder T ρ)) (hρ : 0 < ρ)
    {t₁ t₂ : ℝ} (h₁ : T < t₁) (h₁' : t₁ < 1) (h₂ : T < t₂) (h₂' : t₂ < 1)
    (hl : lam t₁ ≠ 0) {R₁ : E →L[ℝ] E} (hR₁ : ∀ y, σ t₁ (R₁ y) = y) {A₁ A₂ : E →L[ℝ] F}
    (hA₁ : HasFDerivAt (fun y : E ↦ u (t₁, y)) A₁ 0)
    (hA₂ : HasFDerivAt (fun y : E ↦ u (t₂, y)) A₂ 0) (w : E) :
    A₂ w = (lam t₂ * (lam t₁)⁻¹) • A₁ (R₁ (σ t₂ w)) := by
  set L : E →L[ℝ] E := R₁.comp (σ t₂) with hL
  have hL0 : L 0 = 0 := map_zero L
  have hA₁' : HasFDerivAt (fun y : E ↦ u (t₁, y)) A₁ (L 0) := by rwa [hL0]
  have hcomp : HasFDerivAt (fun x : E ↦ (lam t₂ * (lam t₁)⁻¹) • u (t₁, L x))
      ((lam t₂ * (lam t₁)⁻¹) • A₁.comp L) 0 :=
    (hA₁'.comp (0 : E) L.hasFDerivAt).const_smul _
  have heq : (fun x : E ↦ u (t₂, x)) =ᶠ[𝓝 0]
      fun x ↦ (lam t₂ * (lam t₁)⁻¹) • u (t₁, L x) := by
    have hb1 : ∀ᶠ x : E in 𝓝 0, ‖x‖ < ρ :=
      continuous_norm.continuousAt.eventually_lt_const (by simpa using hρ)
    have hb2 : ∀ᶠ x : E in 𝓝 0, ‖L x‖ < ρ :=
      L.continuous.norm.continuousAt.eventually_lt_const (by simpa using hρ)
    filter_upwards [hb1, hb2] with x hx hLx
    have e2 : u (t₂, x) = lam t₂ • U (σ t₂ x) :=
      hu (show (t₂, x) ∈ cylinder T ρ from ⟨h₂, h₂', hx⟩)
    have e1 : u (t₁, L x) = lam t₁ • U (σ t₁ (L x)) :=
      hu (show (t₁, L x) ∈ cylinder T ρ from ⟨h₁, h₁', hLx⟩)
    have e3 : σ t₁ (L x) = σ t₂ x := hR₁ _
    rw [e2, e1, e3, smul_smul, mul_assoc, inv_mul_cancel₀ hl, mul_one]
  rw [hA₂.unique (hcomp.congr_of_eventuallyEq heq)]
  rfl

/-- **Two rates in one gradient column exclude modulated forms whose invertible rescalings keep
that column's direction.** Let `u` have a modulated form `u (t, x) = lam t • U (σ t x)` on the
cylinder `T < t < 1`, `‖x‖ < ρ`, with `T < 1` and `ρ > 0`. Suppose that for `T < t < 1`:

* `σ t` has a continuous linear two-sided inverse and `e` is an eigenvector of `σ t`;
* the slice `u (t, ·)` is differentiable at the origin;
* two continuous linear functionals of `D_x u (t, 0) e` are `c₁ (1 - t)^(-a₁)` and
  `c₂ (1 - t)^(-a₂)`, with `c₁ ≠ 0`, `c₂ ≠ 0`.

Then `a₁ = a₂`. So a field whose gradient at the centre has, in one column, two entries that
grow at two different rates has no modulated self-similar form with rescalings that keep the
direction of that column.

Why it matters: the obstruction needs only the first derivative at the centre and no regularity
of the amplitude, the rescalings or the profile. Idea of the proof: by `ModulatedOn.fderiv_apply`
the vectors `D_x u (t, 0) e` at two times are parallel, since `e` is an eigenvector of both
rescalings; then `rate_eq_of_smul_eq`. The amplitude cannot vanish: the slice would vanish near
the origin. -/
@[answers zoom : lemma]
theorem ModulatedOn.eq_of_two_rates {u : ℝ × E → F} {lam : ℝ → ℝ} {σ : ℝ → E →L[ℝ] E}
    {U : E → F} {T ρ : ℝ} (hu : ModulatedOn u lam σ U (cylinder T ρ)) (hT : T < 1)
    (hρ : 0 < ρ) {e : E}
    (hσ : ∀ t : ℝ, T < t → t < 1 → ∃ (R : E →L[ℝ] E) (μ : ℝ),
      (∀ y, σ t (R y) = y) ∧ (∀ x, R (σ t x) = x) ∧ σ t e = μ • e)
    (hd : ∀ t : ℝ, T < t → t < 1 → DifferentiableAt ℝ (fun y : E ↦ u (t, y)) 0)
    (ℓ₁ ℓ₂ : F →L[ℝ] ℝ) {a₁ a₂ c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hℓ₁ : ∀ t : ℝ, T < t → t < 1 →
      ℓ₁ (fderiv ℝ (fun y : E ↦ u (t, y)) 0 e) = c₁ * (1 - t) ^ (-a₁))
    (hℓ₂ : ∀ t : ℝ, T < t → t < 1 →
      ℓ₂ (fderiv ℝ (fun y : E ↦ u (t, y)) 0 e) = c₂ * (1 - t) ^ (-a₂)) : a₁ = a₂ := by
  have hδ : 0 < 1 - T := sub_pos.2 hT
  -- two times, at the remaining times `τ` and `τ / 2`
  set τ : ℝ := (1 - T) / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hT₁ : T < 1 - τ := by rw [hτ]; linarith
  have hT₂ : T < 1 - τ / 2 := by rw [hτ]; linarith
  have h1' : 1 - τ < 1 := by linarith
  have h2' : 1 - τ / 2 < 1 := by linarith
  obtain ⟨R₁, μ₁, hR₁, hR₁', he₁⟩ := hσ (1 - τ) hT₁ h1'
  obtain ⟨-, μ₂, -, -, he₂⟩ := hσ (1 - τ / 2) hT₂ h2'
  -- the amplitude does not vanish: otherwise the slice vanishes near the origin
  have hl : lam (1 - τ) ≠ 0 := by
    intro hl
    have hz : (fun y : E ↦ u (1 - τ, y)) =ᶠ[𝓝 0] fun _ ↦ (0 : F) := by
      have hb : ∀ᶠ x : E in 𝓝 0, ‖x‖ < ρ :=
        continuous_norm.continuousAt.eventually_lt_const (by simpa using hρ)
      filter_upwards [hb] with x hx
      have e1 : u (1 - τ, x) = lam (1 - τ) • U (σ (1 - τ) x) :=
        hu (show (1 - τ, x) ∈ cylinder T ρ from ⟨hT₁, h1', hx⟩)
      rw [e1, hl, zero_smul]
    have hfd : fderiv ℝ (fun y : E ↦ u (1 - τ, y)) 0 e = 0 := by
      rw [hz.fderiv_eq]
      simp
    have h1 := hℓ₁ (1 - τ) hT₁ h1'
    rw [hfd, map_zero, sub_sub_cancel] at h1
    exact mul_ne_zero hc₁ (Real.rpow_pos_of_pos hτ0 _).ne' h1.symm
  have hrel := hu.fderiv_apply hρ hT₁ h1' hT₂ h2' hl hR₁
    (hd _ hT₁ h1').hasFDerivAt (hd _ hT₂ h2').hasFDerivAt e
  -- `R₁ e` is a multiple of `e`
  have hRe : μ₁ • R₁ e = e := by
    have := hR₁' e
    rwa [he₁, map_smul] at this
  have hpar : fderiv ℝ (fun y : E ↦ u (1 - τ / 2, y)) 0 e =
      (lam (1 - τ / 2) * (lam (1 - τ))⁻¹ * μ₂ * μ₁⁻¹) •
        fderiv ℝ (fun y : E ↦ u (1 - τ, y)) 0 e := by
    by_cases hμ : μ₁ = 0
    · -- then `e = 0`
      have he0 : e = 0 := by rw [← hRe, hμ, zero_smul]
      simp [he0]
    · have hRe' : R₁ e = μ₁⁻¹ • e :=
        calc
          R₁ e = μ₁⁻¹ • μ₁ • R₁ e := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
          _ = μ₁⁻¹ • e := by rw [hRe]
      rw [hrel, he₂, map_smul, hRe', map_smul, map_smul, smul_smul, smul_smul]
  exact rate_eq_of_smul_eq hpar ℓ₁ ℓ₂ h1' h2' (by linarith) hc₁ hc₂ (hℓ₁ _ hT₁ h1')
    (hℓ₁ _ hT₂ h2') (hℓ₂ _ hT₁ h1') (hℓ₂ _ hT₂ h2')

/-! ## Discrete self-similarity -/

/-- The field `u` is discretely self-similar on the set `S`, about the time `1` and the origin,
with the factor `lam` and the exponents `α`, `β`:
`u (t, x) = lam^α • u (1 - lam (1 - t), lam^β • x)` for `(t, x) ∈ S`. For `lam > 0` the field
`field α β U` has this property at every time `t < 1` (`field_discreteOn`); a discretely
self-similar field need not have a self-similar form (not formalized). -/
abbrev DiscreteOn (u : ℝ × E → F) (lam α β : ℝ) (S : Set (ℝ × E)) : Prop :=
  EqOn u (fun z ↦ lam ^ α • u (1 - lam * (1 - z.1), lam ^ β • z.2)) S

/-- **A self-similar field is discretely self-similar with every factor.** For `lam > 0` the
field `field α β U` is discretely self-similar with the factor `lam` and the exponents `α`, `β`
on the set `t < 1`. -/
theorem field_discreteOn (α β : ℝ) (U : E → F) {lam : ℝ} (hl : 0 < lam) :
    DiscreteOn (field α β U) lam α β {z | z.1 < 1} := by
  rintro ⟨t, x⟩ (ht : t < 1)
  have hτ : 0 < 1 - t := sub_pos.2 ht
  change field α β U (t, x) = lam ^ α • field α β U (1 - lam * (1 - t), lam ^ β • x)
  rw [field_apply, field_apply, sub_sub_cancel, Real.mul_rpow hl.le hτ.le,
    Real.mul_rpow hl.le hτ.le, smul_smul, smul_smul]
  have h1 : lam ^ α * (lam ^ (-α) * (1 - t) ^ (-α)) = (1 - t) ^ (-α) := by
    rw [← mul_assoc, ← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero, one_mul]
  have h2 : lam ^ (-β) * (1 - t) ^ (-β) * lam ^ β = (1 - t) ^ (-β) := by
    rw [mul_right_comm, ← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [h1, h2]

/-- **A self-similar form on a cylinder gives discrete self-similarity.** If `u` is self-similar
on the cylinder `T < t < 1`, `‖x‖ < ρ` with exponents `α`, `β`, then for every factor
`0 < lam < 1` it is discretely self-similar with the factor `lam` and the same exponents on the
cylinder `T < t < 1`, `‖x‖ < min ρ (ρ / lam^β)`. So if, for one factor `0 < lam < 1` and all
exponents, a field is discretely self-similar on no cylinder, it has no self-similar form on
any cylinder. -/
theorem SelfSimilarOn.discreteOn {u : ℝ × E → F} {α β T ρ : ℝ} {U : E → F}
    (hu : SelfSimilarOn u α β U (cylinder T ρ)) {lam : ℝ} (hl : 0 < lam) (hl1 : lam < 1) :
    DiscreteOn u lam α β (cylinder T (min ρ (ρ / lam ^ β))) := by
  rintro ⟨t, x⟩ ⟨hTt, ht, hx⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hlβ : 0 < lam ^ β := Real.rpow_pos_of_pos hl β
  have hmem : (1 - lam * (1 - t), lam ^ β • x) ∈ cylinder (E := E) T ρ := by
    refine ⟨?_, ?_, ?_⟩
    · change T < 1 - lam * (1 - t)
      nlinarith
    · change 1 - lam * (1 - t) < 1
      nlinarith
    · change ‖lam ^ β • x‖ < ρ
      rw [norm_smul, Real.norm_of_nonneg hlβ.le]
      calc
        lam ^ β * ‖x‖ < lam ^ β * (ρ / lam ^ β) :=
          mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) hlβ
        _ = ρ := by field_simp
  have h1 := hu (show (t, x) ∈ cylinder (E := E) T ρ from
    ⟨hTt, ht, hx.trans_le (min_le_left _ _)⟩)
  change u (t, x) = lam ^ α • u (1 - lam * (1 - t), lam ^ β • x)
  rw [h1, hu hmem]
  exact field_discreteOn α β U hl (show (t, x) ∈ {z : ℝ × E | z.1 < 1} from ht)

/-- **Two rates in the gradient exclude discrete self-similarity.** Let `u` be discretely
self-similar on the cylinder `T < t < 1`, `‖x‖ < ρ`, with `T < 1`, `ρ > 0`, a factor `lam > 0`,
`lam ≠ 1`, and exponents `α`, `β`. Suppose that for `T < t < 1` the slice `u (t, ·)` is
differentiable at the origin and two continuous linear functionals of `D_x u (t, 0) e` are
`c₁ (1 - t)^(-a₁)` and `c₂ (1 - t)^(-a₂)`, with `c₁ ≠ 0`, `c₂ ≠ 0`. Then `a₁ = a₂`.

Why it matters: discrete self-similarity is weaker than a self-similar form, and it is excluded
by the same two entries of the gradient. Idea of the proof: the identity gives
`D_x u (t, 0) = lam^(α + β) • D_x u (1 - lam (1 - t), 0)`, so the gradients at the two times are
parallel; then `rate_eq_of_smul_eq`. -/
theorem DiscreteOn.eq_of_two_rates {u : ℝ × E → F} {lam α β T ρ : ℝ}
    (hu : DiscreteOn u lam α β (cylinder T ρ)) (hT : T < 1) (hρ : 0 < ρ) (hl : 0 < lam)
    (hl1 : lam ≠ 1) {e : E}
    (hd : ∀ t : ℝ, T < t → t < 1 → DifferentiableAt ℝ (fun y : E ↦ u (t, y)) 0)
    (ℓ₁ ℓ₂ : F →L[ℝ] ℝ) {a₁ a₂ c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hℓ₁ : ∀ t : ℝ, T < t → t < 1 →
      ℓ₁ (fderiv ℝ (fun y : E ↦ u (t, y)) 0 e) = c₁ * (1 - t) ^ (-a₁))
    (hℓ₂ : ∀ t : ℝ, T < t → t < 1 →
      ℓ₂ (fderiv ℝ (fun y : E ↦ u (t, y)) 0 e) = c₂ * (1 - t) ^ (-a₂)) : a₁ = a₂ := by
  have hδ : 0 < 1 - T := sub_pos.2 hT
  -- a time `t` and its image `t'` under the discrete scaling, both in the cylinder
  set τ : ℝ := (1 - T) / (2 * max 1 lam) with hτ
  have hmax : 0 < max 1 lam := lt_max_of_lt_left one_pos
  have hτ0 : 0 < τ := by positivity
  have hτle : τ ≤ (1 - T) / 2 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_max_left 1 lam]
  have hlτ : lam * τ ≤ (1 - T) / 2 := by
    rw [hτ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_max_right 1 lam]
  have hT₁ : T < 1 - τ := by linarith
  have h1' : 1 - τ < 1 := by linarith
  have hT₂ : T < 1 - lam * τ := by linarith
  have h2' : 1 - lam * τ < 1 := by nlinarith
  have hA' := (hd _ hT₂ h2').hasFDerivAt
  set A' := fderiv ℝ (fun y : E ↦ u (1 - lam * τ, y)) 0 with hA'def
  -- the slice at `t` is the rescaled slice at `t'` near the origin
  have hlin : HasFDerivAt (fun x : E ↦ lam ^ β • x) (lam ^ β • ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_smul (lam ^ β)
  have hA'0 : HasFDerivAt (fun y : E ↦ u (1 - lam * τ, y)) A' (lam ^ β • (0 : E)) := by
    rwa [smul_zero]
  have hcomp : HasFDerivAt (fun x : E ↦ lam ^ α • u (1 - lam * τ, lam ^ β • x))
      (lam ^ α • A'.comp (lam ^ β • ContinuousLinearMap.id ℝ E)) 0 :=
    (hA'0.comp (0 : E) hlin).const_smul (lam ^ α)
  have heq : (fun x : E ↦ u (1 - τ, x)) =ᶠ[𝓝 0]
      fun x ↦ lam ^ α • u (1 - lam * τ, lam ^ β • x) := by
    have hb : ∀ᶠ x : E in 𝓝 0, ‖x‖ < ρ :=
      continuous_norm.continuousAt.eventually_lt_const (by simpa using hρ)
    filter_upwards [hb] with x hx
    have h : u (1 - τ, x) = lam ^ α • u (1 - lam * (1 - (1 - τ)), lam ^ β • x) :=
      hu (show (1 - τ, x) ∈ cylinder T ρ from ⟨hT₁, h1', hx⟩)
    rwa [sub_sub_cancel] at h
  have hfd : fderiv ℝ (fun y : E ↦ u (1 - τ, y)) 0 e = (lam ^ α * lam ^ β) • A' e := by
    rw [(hcomp.congr_of_eventuallyEq heq).fderiv]
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_smul]
  have hne : 1 - lam * τ ≠ 1 - τ := by
    intro h
    have h3 : lam * τ = τ := by linarith
    exact hl1 (by
      have := mul_right_cancel₀ hτ0.ne' (h3.trans (one_mul τ).symm)
      exact this)
  exact rate_eq_of_smul_eq hfd ℓ₁ ℓ₂ h2' h1' hne hc₁ hc₂ (hℓ₁ _ hT₂ h2') (hℓ₁ _ hT₁ h1')
    (hℓ₂ _ hT₂ h2') (hℓ₂ _ hT₁ h1')

end NavierStokes.SelfSimilar
