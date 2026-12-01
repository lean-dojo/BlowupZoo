/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.AnisotropicZoom
import NavierStokes.SelfSimilar.NotSelfSimilar
import NavierStokes.SelfSimilar.OriginGradient
import Questions.NavierStokes

/-!
# How the statements of this folder relate to each other

## Motivation

Several statements of this folder say nearly the same thing by two routes, or one of them is
another one in a wider setting. Which of them imply which? This module answers with theorems,
so that the relations are checked and not only described. The statements that it relates
answer a part of question `zoom` (Hou's fifth question; thought experiment `zoom` of the
site): is the blowup self-similar near the singular point, and in which sense?

## The idea

Three relations are proved. A self-similar form on a cylinder is discretely self-similar on a
smaller cylinder, so a field that is discretely self-similar on no cylinder has no
self-similar form on any cylinder. The rescaling to a viscosity carries a self-similar form of
the rescaled velocity back to the velocity at viscosity one, so the statement at viscosity
one, which reads two length scales, gives the statement at every viscosity. On the plane
through the singular point across the axis the dilation with two lengths is the dilation with
one length, so there the zoom with two lengths gives the zoom with one length.

## Main results

A cylinder is a set `T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`.

* **general lemma** `NavierStokes.SelfSimilar.not_selfSimilarOn_of_not_discreteOn`: a field that,
  for one factor `0 < lam < 1` and all exponents, is discretely self-similar on no cylinder has no
  self-similar form on any cylinder, for any exponents and any profile.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.of_scaledVelocity`: for every velocity
  field `u` and every `ν > 0`, a self-similar form of the rescaled velocity `scaledVelocity ν u` on
  the cylinder of radius `ρ` gives a self-similar form of `u` with the same exponents on the
  cylinder of radius `ρ / √ν`.
* **family** `NavierStokes.SelfSimilar.fields_not_selfSimilarOn_scaled`: for every budget `B`,
  every threshold `N0` that is at least the geometric threshold, every strictly increasing
  schedule `a` with `a₀ > 0` and every viscosity `ν > 0`, the velocity
  `scaledVelocity ν (StageWindow.velocity B N0 hN a)` is self-similar on no cylinder, for any
  exponents and any profile.
* **family** `NavierStokes.SelfSimilar.exists_norm_zoom_sub_le_of_plane`: for every base flow
  of Section 5 and every `R` there is `C > 0` with
  `‖τ^(1/2 + h) • u_B (1 - τ, √τ • y) - V₀ (y)‖ ≤ C τ^h` for `0 < τ ≤ 1` and every `y` of the
  plane `y₂ = 0` with `|y₀|, |y₁| ≤ R` and `r_y² / 2 ≤ X_max`. Here `V₀` is
  `BaseZoom.limitProfile H v` and `X_max` is `AnnularSlowBase.boxRadius W upper`.

## Relations

* `not_selfSimilarOn_of_not_discreteOn` is `SelfSimilarOn.discreteOn` of
  `NavierStokes/SelfSimilar/Modulated.lean`, read as an implication between the two negative
  statements. With the factor `1/2` it gives the statement of
  `scheduleVelocity_not_selfSimilarOn` from `scheduleVelocity_not_discreteOn` (the first
  `recovers` below).
* `fields_not_selfSimilarOn_scaled` is a corollary of `fields_not_selfSimilarOn` of
  `NavierStokes/SelfSimilar/NotSelfSimilar.lean` by `SelfSimilarOn.of_scaledVelocity`. It
  extends that statement from viscosity one to every viscosity, for every budget and
  threshold. For the budget and the threshold of the construction it is the statement of
  `scheduleVelocity_not_selfSimilarOn` of `NavierStokes/SelfSimilar/OriginGradient.lean` (the
  second `recovers` below), which is proved there from the gradient at the origin. So that
  statement has two proofs: two rates in the gradient, and two length scales.
* `exists_norm_zoom_sub_le_of_plane` is a corollary of
  `AnisotropicZoom.exists_norm_dilate_sub_le` by `AnisotropicZoom.leadingField_eq_limitProfile`.
  Its conclusion is that of `BaseZoom.exists_norm_zoom_sub_le` on the plane `y₂ = 0`, for all
  `0 < τ ≤ 1`.
* No module of the folder imports this one.

## What stays open

Off the plane `y₂ = 0` the zoom with one length is not deduced from the zoom with two lengths:
that needs a bound for the dependence of the leading field on the height, which is not proved.
The two `recovers` prove the statement of an earlier theorem again and add no declaration
(`Questions.Answers`), so that no statement of the folder has two names. The statements for the
flows with `NavierStokesR3.CoreIsBase` and the statements for the named velocity of every budget
and threshold are not deduced from each other: the first class fixes the budget of the
construction, the second is one named field for each budget, threshold and schedule.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SelfSimilar

open ProblemStatement AxisymmetricFields CorrectionInitialization
open NavierStokesR3 (scheduleVelocity)
open NavierStokesR3.ViscosityScaling (scaledVelocity)

/-! ## Discrete self-similarity and self-similar forms -/

section Discrete

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A field that is discretely self-similar on no cylinder has no self-similar form.** Let
`u` be a field on `ℝ × E` with values in `F` (real normed spaces) and `0 < lam < 1`. If for all
real `α`, `β` and all `T < 1`, `ρ > 0` the field is not discretely self-similar with the factor
`lam` and the exponents `α`, `β` on the cylinder `T < t < 1`, `‖x‖ < ρ`, then for all real `α`,
`β`, every profile `U` and all `T < 1`, `ρ > 0` it is not self-similar on that cylinder.

Why it matters: discrete self-similarity is the weaker notion, so its exclusion is the
stronger statement; this theorem is that comparison for the negative statements.
Idea of the proof: a self-similar form on the cylinder of radius `ρ` is discretely
self-similar on the cylinder of radius `min ρ (ρ / lam^β)` (`SelfSimilarOn.discreteOn`). -/
theorem not_selfSimilarOn_of_not_discreteOn {u : ℝ × E → F} {lam : ℝ} (hl : 0 < lam)
    (hl1 : lam < 1)
    (h : ∀ α β T ρ : ℝ, T < 1 → 0 < ρ → ¬ DiscreteOn u lam α β (cylinder T ρ)) (α β : ℝ)
    (U : E → F) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
    ¬ SelfSimilarOn u α β U (cylinder T ρ) := fun hu ↦
  h α β T (min ρ (ρ / lam ^ β)) hT (lt_min hρ (div_pos hρ (Real.rpow_pos_of_pos hl β)))
    (hu.discreteOn hl hl1)

end Discrete

/-- The statement of `scheduleVelocity_not_selfSimilarOn` follows from
`scheduleVelocity_not_discreteOn`, with the factor `1/2`. -/
recovers scheduleVelocity_not_selfSimilarOn :=
  have link {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0) {ν : ℝ} (hν : 0 < ν) (α β : ℝ)
      (U : ℝ^3 → ℝ^3) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
      ¬ SelfSimilarOn (scheduleVelocity ν a) α β U (cylinder T ρ) :=
    not_selfSimilarOn_of_not_discreteOn (lam := 1 / 2) (by norm_num) (by norm_num)
      (fun α β _ _ hT hρ ↦
        scheduleVelocity_not_discreteOn hmono ha0 hν (by norm_num) (by norm_num) α β hT hρ)
      α β U hT hρ
  link

/-! ## The rescaling to a viscosity -/

/-- **A self-similar form of the rescaled velocity gives one of the velocity.** Let `u` be a
velocity field and `ν > 0`. If the rescaled velocity `scaledVelocity ν u`, that is
`(t, x) ↦ √ν • u (t, x / √ν)`, is self-similar on the cylinder `T < t < 1`, `‖x‖ < ρ` with the
exponents `α`, `β` and the profile `U`, then `u` is self-similar on the cylinder `T < t < 1`,
`‖x‖ < ρ / √ν` with the same exponents and the profile `y ↦ (√ν)⁻¹ • U (√ν • y)`.

Why it matters: a statement "no self-similar form on any cylinder" at viscosity one passes to
every viscosity `ν > 0`.
Idea of the proof: `u (t, x) = (√ν)⁻¹ • scaledVelocity ν u (t, √ν • x)`, and the point
`(t, √ν • x)` lies in the cylinder of radius `ρ`. -/
theorem SelfSimilarOn.of_scaledVelocity {u : VelocityField} {ν α β T ρ : ℝ} {U : ℝ^3 → ℝ^3}
    (hν : 0 < ν) (hu : SelfSimilarOn (scaledVelocity ν u) α β U (cylinder T ρ)) :
    SelfSimilarOn u α β (fun y ↦ (Real.sqrt ν)⁻¹ • U (Real.sqrt ν • y))
      (cylinder T (ρ / Real.sqrt ν)) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  rintro ⟨t, x⟩ ⟨hTt, ht, hx⟩
  have hmem : (t, Real.sqrt ν • x) ∈ cylinder (E := ℝ^3) T ρ := by
    refine mem_cylinder.2 ⟨hTt, ht, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    calc
      Real.sqrt ν * ‖x‖ < Real.sqrt ν * (ρ / Real.sqrt ν) := mul_lt_mul_of_pos_left hx hs
      _ = ρ := mul_div_cancel₀ _ hs.ne'
  have h1 := hu hmem
  have h2 : u (t, x) = (Real.sqrt ν)⁻¹ • scaledVelocity ν u (t, Real.sqrt ν • x) := by
    change u (t, x) = (Real.sqrt ν)⁻¹ • (Real.sqrt ν • u (t, (Real.sqrt ν)⁻¹ • Real.sqrt ν • x))
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, one_smul]
  rw [h2, h1, field_apply, field_apply, smul_comm (Real.sqrt ν)⁻¹, smul_comm (Real.sqrt ν)]

section Fields

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The named velocity is self-similar on no cylinder, at every viscosity and for every
budget.** Family: the compact velocity `StageWindow.velocity B N0 hN a` of the stages of the
construction, for every budget `B`, every threshold `N0` that is at least the geometric
threshold and every strictly increasing schedule `a` with `a₀ > 0`, rescaled to a viscosity
`ν > 0`. For all real `α`, `β`, every profile `U : ℝ³ → ℝ³` (no regularity is assumed) and
every cylinder `T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`, the identity
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` fails at some point of the cylinder.

Why it matters: the argument with two length scales (`fields_not_selfSimilarOn`) holds at
every viscosity, and for every budget and threshold, where the argument with the gradient at
the origin is stated for the budget of the construction.
Idea of the proof: a self-similar form of the rescaled velocity would give one of the
velocity at viscosity one (`SelfSimilarOn.of_scaledVelocity`), which has none. -/
theorem fields_not_selfSimilarOn_scaled (hmono : StrictMono a) (ha0 : 0 < a 0) {ν : ℝ}
    (hν : 0 < ν) (α β : ℝ) (U : ℝ^3 → ℝ^3) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
    ¬ SelfSimilarOn (scaledVelocity ν (StageWindow.velocity B N0 hN a)) α β U
      (cylinder T ρ) := fun hu ↦
  fields_not_selfSimilarOn B hN hmono ha0 α β _ hT (div_pos hρ (Real.sqrt_pos.2 hν))
    (hu.of_scaledVelocity hν)

end Fields

/-- The statement of `scheduleVelocity_not_selfSimilarOn` is the case of the budget and the
threshold of the construction. -/
recovers scheduleVelocity_not_selfSimilarOn :=
  have link {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0) {ν : ℝ} (hν : 0 < ν) (α β : ℝ)
      (U : ℝ^3 → ℝ^3) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
      ¬ SelfSimilarOn (scheduleVelocity ν a) α β U (cylinder T ρ) :=
    fields_not_selfSimilarOn_scaled SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold_geometry hmono ha0 hν α β U hT hρ
  link

/-! ## The zoom with two lengths on the plane across the axis -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **On the plane across the axis the zoom with two lengths is the zoom with one length.**
For every base flow of Section 5 and every `R` there is `C > 0` such that for `0 < τ ≤ 1` and
every `y ∈ ℝ³` with `y₂ = 0`, `|y₀| ≤ R`, `|y₁| ≤ R` and `r_y²/2 ≤ X_max`, where
`X_max = AnnularSlowBase.boxRadius W upper`,

`‖τ^(1/2 + h) • u_B (1 - τ, √τ • y) - V₀ (y)‖ ≤ C τ^h`,

with `V₀ = BaseZoom.limitProfile H v`. The left side is the zoom `zoom (1/2 + h) (1/2) u_B τ y`.

Why it matters: this is the conclusion of `BaseZoom.exists_norm_zoom_sub_le` on the plane
`y₂ = 0`, deduced from the statement with two lengths; here it holds for all `0 < τ ≤ 1`.
Idea of the proof: for `y₂ = 0` the point `dilate h τ y` is `√τ • y`, the similarity scale of
`(0, y)` is one, and the leading field is the limit profile
(`AnisotropicZoom.leadingField_eq_limitProfile`); then
`AnisotropicZoom.exists_norm_dilate_sub_le` is the statement. -/
theorem exists_norm_zoom_sub_le_of_plane (upper : ℝ) (B : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ y : ℝ^3, y 2 = 0 → |y 0| ≤ R → |y 1| ≤ R →
      radialEnergy y ≤ AnnularSlowBase.boxRadius W upper →
      ‖zoom (1 / 2 + F.data.h) (1 / 2) (AnnularSlowBase.velocity H v upper B) τ y -
        BaseZoom.limitProfile H v y‖ ≤ C * τ ^ F.data.h := by
  obtain ⟨C, hC, hb⟩ := AnisotropicZoom.exists_norm_dilate_sub_le H v upper B R
  refine ⟨C, hC, fun τ hτ hτ1 y hy hy0 hy1 hY ↦ ?_⟩
  -- on the plane the similarity scale of `(0, y)` is one
  have hq : PhysicalWaveSum.physicalQ F.data.h (0, y) = 1 := by
    rw [StageWindow.physicalQ_of_plane F.data.h_pos F.data.h_lt_half (t := 0) zero_lt_one hy,
      sub_zero]
  -- and the dilation with two lengths is the multiplication by `√τ`
  have h0 : AnisotropicZoom.dilate F.data.h τ y 0 = τ ^ (1 / 2 : ℝ) * y 0 :=
    AxisymmetricResidual.pack_zero _ _ _
  have h1 : AnisotropicZoom.dilate F.data.h τ y 1 = τ ^ (1 / 2 : ℝ) * y 1 :=
    AxisymmetricResidual.pack_one _ _ _
  have h2 : AnisotropicZoom.dilate F.data.h τ y 2 = τ ^ CoordinateAlgebra.D F.data.h * y 2 :=
    AxisymmetricResidual.pack_two _ _ _
  have hdil : AnisotropicZoom.dilate F.data.h τ y = τ ^ (1 / 2 : ℝ) • y := by
    ext i
    fin_cases i
    · change AnisotropicZoom.dilate F.data.h τ y 0 = (τ ^ (1 / 2 : ℝ) • y) 0
      rw [h0, PiLp.smul_apply, smul_eq_mul]
    · change AnisotropicZoom.dilate F.data.h τ y 1 = (τ ^ (1 / 2 : ℝ) • y) 1
      rw [h1, PiLp.smul_apply, smul_eq_mul]
    · change AnisotropicZoom.dilate F.data.h τ y 2 = (τ ^ (1 / 2 : ℝ) • y) 2
      rw [h2, PiLp.smul_apply, smul_eq_mul, hy, mul_zero, mul_zero]
  have h := hb τ hτ y hy0 hy1 (by rwa [hq, mul_one]) (by rwa [hq, mul_one])
  rw [hdil, AnisotropicZoom.leadingField_eq_limitProfile H v hy] at h
  rw [zoom]
  exact h

end Base

end NavierStokes.SelfSimilar
