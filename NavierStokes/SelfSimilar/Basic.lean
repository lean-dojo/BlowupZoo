/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Questions.NavierStokes

/-!
# Self-similar fields about a singular time: which exponents the data allow

## Motivation

Which exponents can a self-similar form of a given field have? This file gives the definition
of a self-similar form of a field and the lemmas that read the exponents of such a form from
the field, for arbitrary fields. It contains no differential equation. The results that use it
answer a part of question `zoom` (Hou's fifth question; thought experiment `zoom` of the
site): is the blowup self-similar near the singular point, and in which sense?

## The idea

A field `u` on `ℝ × E` is *self-similar* about the time `1` and the origin, with speed exponent
`α`, length exponent `β` and profile `U`, on a set `S` of space-time, when

`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` for every `(t, x) ∈ S`.

For the Navier–Stokes equations the scaling of the equations gives `α = β = 1/2` (Leray's
form). Exact power laws of the field fix the exponents of every such form that the field has:

* a nonzero power law `(1 - t)^(-a) • v` for the value at the origin gives `α = a` (put
  `x = 0` in the form);
* a nonzero power law `(1 - t)^(-b) • w'` for the derivative in space at the origin, applied
  to one vector, gives `α + β = b` (a derivative in space costs the factor `(1 - t)^(-β)`);
* a linear image of the field that is nonzero on a ray up to `c₁ √(1 - t)`, `c₁ > 0`, and zero
  beyond `c₂ √(1 - t)`, gives `β = 1/2` (if `β ≠ 1/2`, one point of the profile is reached at
  two times, once from each region).

So a field for which these readings disagree has no exact form of this kind, with one length
exponent, on any cylinder `T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`). The *zoom*
`τ^α • u (1 - τ, τ^β • y)` looks at the field at the remaining time `τ` with the length `τ^β`
and the speed `τ^(-α)`; for a self-similar field it is the profile.

## Main results

All statements are for all fields on a real normed space with values in a real normed space.
No continuity of the profile is assumed.

* **definition** `NavierStokes.SelfSimilar.field`: the field
  `(t, x) ↦ (1 - t)^(-α) • U ((1 - t)^(-β) • x)`.
* **definition** `NavierStokes.SelfSimilar.cylinder`: the set `T < t < 1`, `‖x‖ < ρ`.
* **definition** `NavierStokes.SelfSimilar.SelfSimilarOn`: the statement that `u` equals
  `field α β U` on a set `S` (an abbreviation of `Set.EqOn`).
* **definition** `NavierStokes.SelfSimilar.zoom`: the zoom
  `zoom α β u τ y = τ^α • u (1 - τ, τ^β • y)`.
* **general lemma** `NavierStokes.SelfSimilar.eq_of_rpow_neg_smul_eq`: if `τ^(-a) • v = τ^(-b) • w`
  for all small `τ > 0` and `v ≠ 0`, then `a = b`.
* **general lemma** `NavierStokes.SelfSimilar.eq_zero_of_rpow_smul_add_eq_zero`: if
  `τ^p • a + τ^q • b = 0` for all small `τ > 0` and `p ≠ q`, then `a = 0` and `b = 0`: two
  different powers of the remaining time are independent.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.speed_exponent`: if `u` is self-similar
  on a set that contains the points `(t, 0)`, `T < t < 1` (`T < 1`), and
  `u (t, 0) = (1 - t)^(-a) • v` with `v ≠ 0` at these times, then `α = a`.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.fderiv_eq`: if `u` is self-similar on a
  cylinder of positive radius and `u (t, ·)` is differentiable at `0`, `T < t < 1`, then
  `D_x u (t, 0) = (1 - t)^(-(α + β)) • D U (0)`.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.exponent_sum`: if moreover
  `D_x u (t, 0) w = (1 - t)^(-b) • w'` with `w' ≠ 0` for `T < t < 1` (`T < 1`), then
  `α + β = b`.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.length_exponent`: if `u` is self-similar
  on a set that contains the points `(t, s • e)` of a ray, `T < t < 1`, `0 ≤ s < ρ` (`T < 1`,
  `ρ > 0`), and along the ray the image of `u` under a linear map is nonzero for
  `0 ≤ s ≤ c₁ √(1 - t)`, with `c₁ > 0`, and zero for `c₂ √(1 - t) < s < ρ`, then `β = 1/2`.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.rescale`: self-similarity passes to
  `(t, x) ↦ c • u (t, d • x)`, with the same exponents, on the preimage of the set.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.zoom_eq`: for `τ > 0` and a point
  `(1 - τ, τ^β • y)` of the set, the zoom `τ^α • u (1 - τ, τ^β • y)` of a field that is
  self-similar with exponents `α`, `β'` is the profile at `τ^(β - β') • y`; it does not move
  when `β = β'`.
* **general lemma** `NavierStokes.SelfSimilar.tendsto_of_norm_sub_le_rpow`: a bound
  `‖f τ - L‖ ≤ C τ^h` for `0 < τ ≤ τ₀`, with `h > 0` and `τ₀ > 0`, gives `f τ → L` as `τ ↓ 0`.

## Relations

* `SelfSimilarOn` is `Set.EqOn`: `Set.eqOn_refl` says that `field α β U` is self-similar on
  every set (the definition has instances), `Set.EqOn.mono` restricts to subsets.
* Inside the file: `SelfSimilarOn.speed_exponent` and `SelfSimilarOn.exponent_sum` are
  applications of `eq_of_rpow_neg_smul_eq`, and `SelfSimilarOn.exponent_sum` uses
  `SelfSimilarOn.fderiv_eq`.
* Supporting lemmas: `eq_zero_of_rpow_smul_eq` (if `τ^a • v = w` for all small `τ > 0` and
  `v ≠ 0`, then `a = 0`; the two lemmas on powers above are proved from it),
  `SelfSimilarOn.hasFDerivAt_profile` (the profile is differentiable at the origin when a
  slice of the field is; `SelfSimilarOn.fderiv_eq` is its consequence), `isOpen_cylinder` (the
  cylinder is open), `exists_forall_mem_cylinder` (for `β > 0` the cylinder contains the points
  `(1 - τ, τ^β • y)` of every `y`, for all small `τ > 0`), `cylinder_subset` (a later and
  thinner cylinder lies in an earlier and wider one), `cylinder_eq_prod` (the cylinder is the
  product `Ioo T 1 ×ˢ Metric.ball 0 ρ`) and `zoom_rescale` (the zoom of a rescaled field).
* Used by `NavierStokes/SelfSimilar/NotSelfSimilar.lean` (`fields_exponents` is
  `SelfSimilarOn.speed_exponent` and `SelfSimilarOn.exponent_sum`; `fields_length_exponent` is
  `SelfSimilarOn.length_exponent`), by `NavierStokes/SelfSimilar/Zoom.lean`
  (`SelfSimilarOn.zoom_eq`, `SelfSimilarOn.rescale`), by
  `NavierStokes/SelfSimilar/Modulated.lean` (`SelfSimilarOn.modulatedOn`,
  `SelfSimilarOn.discreteOn`: a self-similar form is a modulated form and gives discrete
  self-similarity), by `NavierStokes/SelfSimilar/Residual.lean` and
  `NavierStokes/SelfSimilar/OffCritical.lean` (`eq_zero_of_rpow_smul_add_eq_zero`,
  `isOpen_cylinder`, `exists_forall_mem_cylinder`) and by
  `NavierStokes/SelfSimilar/BaseZoom.lean` and `NavierStokes/SelfSimilar/ZoomLimit.lean`
  (`tendsto_of_norm_sub_le_rpow`).
* For `0 < τ ≤ 1` the zoom with `α = β = 1/2` is the parabolic zoom
  `NavierStokesR3.ParabolicScaling.velocity` at the time `0` (`zoom_eq_parabolic` in
  `NavierStokes/SelfSimilar/Zoom.lean`).
* LeanPDE has the ansatz itself: `field α β U (t, x)` is its
  `PDE.Representations.Similarity.backwardSelfSimilarAnsatz U α β 1 0 x t`, and `zoom` is its
  `PDE.Representations.Similarity.dynamicPullback` (`field_eq_backwardSelfSimilarAnsatz`,
  `zoom_eq_dynamicPullback` in `NavierStokes/SelfSimilar/Atlas.lean`). This file adds the
  lemmas that read exponents from data. Apart from the module of the questions it imports
  Mathlib only; these lemmas are candidates for the similarity folder of PDEAtlas.

## What stays open

The singular time is `1` and the centre is the origin, the normalization of the forced blowup
in `NavierStokes`; other centres are not stated. Asymptotic self-similarity (convergence of the
zoom) is not defined here; forms with an amplitude and rescalings that are arbitrary functions
of time, and discrete self-similarity, are in `NavierStokes/SelfSimilar/Modulated.lean`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SelfSimilar

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The self-similar field about the time `1` and the origin with speed exponent `α`, length
exponent `β` and profile `U`: `(t, x) ↦ (1 - t)^(-α) • U ((1 - t)^(-β) • x)`. -/
def field (α β : ℝ) (U : E → F) : ℝ × E → F :=
  fun z ↦ (1 - z.1) ^ (-α) • U ((1 - z.1) ^ (-β) • z.2)

/-- The cylinder `T < t < 1`, `‖x‖ < ρ` in space-time, which ends at the singular time. -/
def cylinder (T ρ : ℝ) : Set (ℝ × E) := {z | T < z.1 ∧ z.1 < 1 ∧ ‖z.2‖ < ρ}

/-- The field `u` is self-similar on the set `S`, about the time `1` and the origin, with speed
exponent `α`, length exponent `β` and profile `U`:
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` for `(t, x) ∈ S`. It is `Set.EqOn u
(field α β U) S`, so the lemmas of `Set.EqOn` apply: `Set.eqOn_refl` (the field `field α β U` is
self-similar on every set), `Set.EqOn.mono` (subsets), `Set.EqOn.trans` (a field that agrees
with `u` on `S`). The exponents and the profile are data, not existential. -/
abbrev SelfSimilarOn (u : ℝ × E → F) (α β : ℝ) (U : E → F) (S : Set (ℝ × E)) : Prop :=
  EqOn u (field α β U) S

/-- The value of `field α β U` at the point `(t, x)`. -/
theorem field_apply (α β : ℝ) (U : E → F) (t : ℝ) (x : E) :
    field α β U (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x) := rfl

omit [NormedSpace ℝ E] in
/-- Membership in the cylinder `T < t < 1`, `‖x‖ < ρ`. -/
theorem mem_cylinder {T ρ t : ℝ} {x : E} :
    (t, x) ∈ cylinder (E := E) T ρ ↔ T < t ∧ t < 1 ∧ ‖x‖ < ρ := Iff.rfl

omit [NormedSpace ℝ E] in
/-- A later and thinner cylinder lies in an earlier and wider one. -/
theorem cylinder_subset {T T' ρ ρ' : ℝ} (hT : T ≤ T') (hρ : ρ' ≤ ρ) :
    cylinder (E := E) T' ρ' ⊆ cylinder T ρ :=
  fun _ hz ↦ ⟨hT.trans_lt hz.1, hz.2.1, hz.2.2.trans_le hρ⟩

omit [NormedSpace ℝ E] in
/-- The cylinder is the product of the time interval `(T, 1)` and the open ball of radius `ρ`
around the origin, the form in which `NavierStokes` writes such sets elsewhere. -/
theorem cylinder_eq_prod (T ρ : ℝ) :
    cylinder (E := E) T ρ = Ioo T 1 ×ˢ Metric.ball (0 : E) ρ := by
  ext ⟨t, x⟩
  rw [mem_cylinder, mem_prod, mem_Ioo, mem_ball_zero_iff, and_assoc]

/-! ## Powers of the remaining time -/

/-- **A power that is constant near zero has exponent zero.** If `τ^a • v = w` for every
`0 < τ < δ`, with `v ≠ 0` and `δ > 0`, then `a = 0`. (The hypothesis then reads `w = v`.) -/
theorem eq_zero_of_rpow_smul_eq {a δ : ℝ} {v w : F} (hv : v ≠ 0) (hδ : 0 < δ)
    (h : ∀ τ : ℝ, 0 < τ → τ < δ → τ ^ a • v = w) : a = 0 := by
  have h2 := h (δ / 2) (by positivity) (by linarith)
  have h4 := h (δ / 4) (by positivity) (by linarith)
  have heq : (δ / 2) ^ a = (δ / 4) ^ a := smul_left_injective ℝ hv (h2.trans h4.symm)
  have hsplit : (δ / 4) ^ a = (δ / 2) ^ a * (1 / 2 : ℝ) ^ a := by
    rw [← Real.mul_rpow (by positivity) (by norm_num)]
    congr 1
    ring
  have hpos : (0 : ℝ) < (δ / 2) ^ a := Real.rpow_pos_of_pos (by positivity) a
  have hone : (1 / 2 : ℝ) ^ a = 1 := by
    have := heq.trans hsplit
    nth_rewrite 1 [← mul_one ((δ / 2) ^ a)] at this
    exact (mul_left_cancel₀ hpos.ne' this).symm
  exact (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1
    (hone.trans (Real.rpow_zero _).symm)

/-- **Two power laws that agree near zero have the same exponent.** If
`τ^(-a) • v = τ^(-b) • w` for every `0 < τ < δ`, with `v ≠ 0` and `δ > 0`, then `a = b`.

Why it matters: this comparison reads the exponents of a self-similar form from exact power
laws of the field (`SelfSimilarOn.speed_exponent`, `SelfSimilarOn.exponent_sum`).
Idea of the proof: `τ^(b - a) • v = w` for all small `τ`, so `b - a = 0` by
`eq_zero_of_rpow_smul_eq`. -/
theorem eq_of_rpow_neg_smul_eq {a b δ : ℝ} {v w : F} (hv : v ≠ 0) (hδ : 0 < δ)
    (h : ∀ τ : ℝ, 0 < τ → τ < δ → τ ^ (-a) • v = τ ^ (-b) • w) : a = b := by
  have key : ∀ τ : ℝ, 0 < τ → τ < δ → τ ^ (b - a) • v = w := fun τ hτ hτδ ↦ by
    have hb : τ ^ b * τ ^ (-b) = 1 := by
      rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]
    calc
      τ ^ (b - a) • v = τ ^ b • τ ^ (-a) • v := by
        rw [smul_smul, ← Real.rpow_add hτ, sub_eq_add_neg]
      _ = τ ^ b • τ ^ (-b) • w := by rw [h τ hτ hτδ]
      _ = w := by rw [smul_smul, hb, one_smul]
  linarith [eq_zero_of_rpow_smul_eq hv hδ key]

/-- **Two different powers are independent near zero.** If `τ^p • a + τ^q • b = 0` for every
`0 < τ < δ`, with `p ≠ q` and `δ > 0`, then `a = 0` and `b = 0`.

Why it matters: it splits an identity between powers of the remaining time into one equation
for each power. The residual of a self-similar pair is split in this way in `Residual.lean`
and `OffCritical.lean`.
Idea of the proof: if `b ≠ 0`, then `τ^(q - p) • b = -a` for all small `τ`, which forces
`q = p` (`eq_zero_of_rpow_smul_eq`). So `b = 0`, and then `a = 0`. -/
theorem eq_zero_of_rpow_smul_add_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q δ : ℝ} {a b : F} (hpq : p ≠ q) (hδ : 0 < δ)
    (h : ∀ τ : ℝ, 0 < τ → τ < δ → τ ^ p • a + τ ^ q • b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have key : ∀ τ : ℝ, 0 < τ → τ < δ → τ ^ (q - p) • b = -a := fun τ hτ hτδ ↦ by
      have h1 : τ ^ (-p) • (τ ^ p • a + τ ^ q • b) = 0 := by rw [h τ hτ hτδ, smul_zero]
      rw [smul_add, smul_smul, smul_smul, ← Real.rpow_add hτ, ← Real.rpow_add hτ,
        neg_add_cancel, Real.rpow_zero, one_smul] at h1
      rw [sub_eq_neg_add]
      exact eq_neg_of_add_eq_zero_right h1
    exact hpq (sub_eq_zero.1 (eq_zero_of_rpow_smul_eq hb hδ key)).symm
  have h1 := h (δ / 2) (by positivity) (by linarith)
  rw [hb, smul_zero, add_zero] at h1
  exact ⟨(smul_eq_zero.1 h1).resolve_left (Real.rpow_pos_of_pos (by positivity) p).ne', hb⟩

/-! ## The value at the origin fixes the speed exponent -/

/-- **The speed exponent is read at the origin.** Let `T < 1` and let `u` be self-similar on a
set that contains the points `(t, 0)` for `T < t < 1`, with exponents `α`, `β`. If
`u (t, 0) = (1 - t)^(-a) • v` with `v ≠ 0` for `T < t < 1`, then `α = a`.

Why it matters: the speed exponent of a self-similar form is not a choice; an exact speed law at the
centre fixes it. Idea of the proof: at `x = 0` the form reads `(1 - t)^(-α) • U 0`, and two
powers of `1 - t` that agree near `t = 1` with nonzero coefficients have equal exponents. -/
theorem SelfSimilarOn.speed_exponent {u : ℝ × E → F} {α β : ℝ} {U : E → F} {S : Set (ℝ × E)}
    (hu : SelfSimilarOn u α β U S) {a T : ℝ} {v : F} (hv : v ≠ 0) (hT : T < 1)
    (hS : ∀ t : ℝ, T < t → t < 1 → (t, (0 : E)) ∈ S)
    (h0 : ∀ t : ℝ, T < t → t < 1 → u (t, 0) = (1 - t) ^ (-a) • v) : α = a := by
  refine (eq_of_rpow_neg_smul_eq (w := U 0) hv (sub_pos.2 hT) fun τ hτ hτδ ↦ ?_).symm
  have hTt : T < 1 - τ := by linarith
  have ht : 1 - τ < 1 := by linarith
  have h1 := hu (hS (1 - τ) hTt ht)
  rw [h0 (1 - τ) hTt ht, field_apply, smul_zero, sub_sub_cancel] at h1
  exact h1

/-! ## The derivative at the origin fixes the sum of the exponents -/

/-- **The profile is differentiable at the origin when the field is.** Let `u` be self-similar
on the cylinder `T < t < 1`, `‖x‖ < ρ`, `ρ > 0`. If at one time `T < t < 1` the slice
`u (t, ·)` has the derivative `A` at the origin, the profile has the derivative
`(1 - t)^(α + β) • A` there. -/
theorem SelfSimilarOn.hasFDerivAt_profile {u : ℝ × E → F} {α β T ρ : ℝ} {U : E → F}
    (hu : SelfSimilarOn u α β U (cylinder T ρ)) (hρ : 0 < ρ) {t : ℝ} (hTt : T < t) (ht : t < 1)
    {A : E →L[ℝ] F} (hA : HasFDerivAt (fun y : E ↦ u (t, y)) A 0) :
    HasFDerivAt U ((1 - t) ^ (α + β) • A) 0 := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  set τ := 1 - t with hτdef
  have hβ : 0 < τ ^ β := Real.rpow_pos_of_pos hτ β
  have hα : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
  -- the profile is the field at time `t`, read backwards
  have hlin : HasFDerivAt (fun w : E ↦ τ ^ β • w) (τ ^ β • ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_smul (τ ^ β)
  have hA' : HasFDerivAt (fun y : E ↦ u (t, y)) A (τ ^ β • (0 : E)) := by rwa [smul_zero]
  have hcomp : HasFDerivAt (fun w : E ↦ τ ^ α • u (t, τ ^ β • w))
      (τ ^ α • A.comp (τ ^ β • ContinuousLinearMap.id ℝ E)) 0 :=
    (hA'.comp (0 : E) hlin).const_smul (τ ^ α)
  have hmap : τ ^ α • A.comp (τ ^ β • ContinuousLinearMap.id ℝ E) = τ ^ (α + β) • A := by
    ext w
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_smul,
      Real.rpow_add hτ]
  rw [hmap] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  have hball : ∀ᶠ w : E in 𝓝 0, ‖τ ^ β • w‖ < ρ := by
    have hc : ContinuousAt (fun w : E ↦ ‖τ ^ β • w‖) 0 :=
      ((continuous_const_smul (τ ^ β)).norm).continuousAt
    have h0 : ‖τ ^ β • (0 : E)‖ < ρ := by simpa using hρ
    exact hc.eventually_lt_const h0
  filter_upwards [hball] with w hw
  have hmem : (t, τ ^ β • w) ∈ cylinder (E := E) T ρ := ⟨hTt, ht, hw⟩
  have hfield := hu hmem
  rw [field_apply, ← hτdef, smul_smul, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero,
    one_smul] at hfield
  rw [hfield, smul_smul, ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_smul]

/-- **The derivative of a self-similar field at the origin.** Let `u` be self-similar on the
cylinder `T < t < 1`, `‖x‖ < ρ`, `ρ > 0`. If at a time `T < t < 1` the slice `u (t, ·)` is
differentiable at the origin, then `D_x u (t, 0) = (1 - t)^(-(α + β)) • D U (0)`.

Why it matters: a derivative in space of a self-similar form costs the factor `(1 - t)^(-β)`,
so an exact law for the gradient at the origin fixes `α + β` (`SelfSimilarOn.exponent_sum`).
Idea of the proof: near the origin the profile is the slice of the field read backwards,
`U (w) = (1 - t)^α • u (t, (1 - t)^β • w)`; differentiate it at `w = 0`
(`SelfSimilarOn.hasFDerivAt_profile`). -/
theorem SelfSimilarOn.fderiv_eq {u : ℝ × E → F} {α β T ρ : ℝ} {U : E → F}
    (hu : SelfSimilarOn u α β U (cylinder T ρ)) (hρ : 0 < ρ) {t : ℝ} (hTt : T < t) (ht : t < 1)
    (hd : DifferentiableAt ℝ (fun y : E ↦ u (t, y)) 0) :
    fderiv ℝ (fun y : E ↦ u (t, y)) 0 = (1 - t) ^ (-(α + β)) • fderiv ℝ U 0 := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  rw [(hu.hasFDerivAt_profile hρ hTt ht hd.hasFDerivAt).fderiv, smul_smul, ← Real.rpow_add hτ,
    neg_add_cancel, Real.rpow_zero, one_smul]

/-- **The sum of the exponents is read from the derivative at the origin.** Let `u` be
self-similar on the cylinder `T < t < 1`, `‖x‖ < ρ`, with `T < 1` and `ρ > 0`. If for
`T < t < 1` the slice `u (t, ·)` is differentiable at the origin and
`D_x u (t, 0) w = (1 - t)^(-b) • w'` with `w' ≠ 0`, then `α + β = b`.

Why it matters: together with the speed exponent this fixes the length exponent `β = b - a` of
every self-similar form. Idea of the proof: a derivative in space of the form costs the factor
`(1 - t)^(-β)` (`SelfSimilarOn.fderiv_eq`); compare powers as for the speed exponent. -/
theorem SelfSimilarOn.exponent_sum {u : ℝ × E → F} {α β T ρ : ℝ} {U : E → F}
    (hu : SelfSimilarOn u α β U (cylinder T ρ)) (hT : T < 1) (hρ : 0 < ρ) {b : ℝ} {w : E}
    {w' : F} (hw' : w' ≠ 0)
    (hd : ∀ t : ℝ, T < t → t < 1 → DifferentiableAt ℝ (fun y : E ↦ u (t, y)) 0 ∧
      fderiv ℝ (fun y : E ↦ u (t, y)) 0 w = (1 - t) ^ (-b) • w') : α + β = b := by
  refine (eq_of_rpow_neg_smul_eq (v := w') (w := fderiv ℝ U 0 w) hw' (sub_pos.2 hT)
    fun τ hτ hτδ ↦ ?_).symm
  have hTt : T < 1 - τ := by linarith
  have ht : 1 - τ < 1 := by linarith
  obtain ⟨hdiff, hval⟩ := hd (1 - τ) hTt ht
  rw [hu.fderiv_eq hρ hTt ht hdiff, sub_sub_cancel, smul_apply] at hval
  exact hval.symm

/-! ## A zero set with a parabolic edge fixes the length exponent -/

/-- **A zero set whose edge moves like `√(1 - t)` forces the length exponent `1/2`.** Let `u`
be self-similar on a set `S` that contains the points `(t, s • e)` of a ray, for `T < t < 1` and
`0 ≤ s < ρ`, with `T < 1` and `ρ > 0`, and let `L` be a linear map. Suppose that for
`T < t < 1`, along the ray,

* `L (u (t, s • e)) ≠ 0` for `0 ≤ s ≤ c₁ √(1 - t)`, and
* `L (u (t, s • e)) = 0` for `c₂ √(1 - t) < s < ρ`,

with `0 < c₁`. Then `β = 1/2`. (If `β ≠ 1/2` the same point of the profile is reached at two
times from the two regions.)

Why it matters: this reads the length exponent from the shape of the field away from the centre,
without derivatives; a field whose centre asks for another exponent has no self-similar form.
Idea of the proof: choose two times whose ratio is so large that the point `c₁ √(1 - t₁)` of the
first region and a point beyond `c₂ √(1 - t₂)` of the second have the same profile variable. -/
@[answers zoom : lemma]
theorem SelfSimilarOn.length_exponent {u : ℝ × E → F} {α β T ρ : ℝ} {U : E → F}
    {S : Set (ℝ × E)} (hu : SelfSimilarOn u α β U S) (hT : T < 1) (hρ : 0 < ρ)
    (L : F →ₗ[ℝ] G) {e : E}
    (hS : ∀ t : ℝ, T < t → t < 1 → ∀ s : ℝ, 0 ≤ s → s < ρ → (t, s • e) ∈ S)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hne : ∀ t : ℝ, T < t → t < 1 → ∀ s : ℝ, 0 ≤ s → s ≤ c₁ * Real.sqrt (1 - t) →
      L (u (t, s • e)) ≠ 0)
    (hzero : ∀ t : ℝ, T < t → t < 1 → ∀ s : ℝ, c₂ * Real.sqrt (1 - t) < s → s < ρ →
      L (u (t, s • e)) = 0) : β = 1 / 2 := by
  by_contra hβ
  -- a ratio of the two edges, and two times whose ratio realizes it
  set M : ℝ := max (c₂ / c₁) 1 + 1 with hM
  have hM1 : 1 < M := by
    have := le_max_right (c₂ / c₁) 1
    linarith
  have hMc : c₂ < c₁ * M := by
    have h1 : c₂ / c₁ < M := by
      have := le_max_left (c₂ / c₁) 1
      linarith
    calc
      c₂ = c₁ * (c₂ / c₁) := by field_simp
      _ < c₁ * M := mul_lt_mul_of_pos_left h1 hc₁
  have hM0 : 0 < M := by linarith
  have hγ : β - 1 / 2 ≠ 0 := sub_ne_zero.2 hβ
  -- `k = M^(1/(β - 1/2))` satisfies `k^(β - 1/2) = M`
  set k : ℝ := M ^ (1 / (β - 1 / 2)) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hM0 _
  have hkM : k ^ (β - 1 / 2) = M := by
    rw [hk, ← Real.rpow_mul hM0.le, one_div, inv_mul_cancel₀ hγ, Real.rpow_one]
  -- a small first time; the second is `k` times it
  set δ : ℝ := min (1 - T) (ρ ^ 2 / (c₁ * M) ^ 2) with hδ
  have hδ0 : 0 < δ := lt_min (sub_pos.2 hT) (by positivity)
  set τ₁ : ℝ := δ / (2 * (1 + k)) with hτ₁
  have hτ₁0 : 0 < τ₁ := by positivity
  set τ₂ : ℝ := k * τ₁ with hτ₂
  have hτ₂0 : 0 < τ₂ := by positivity
  have hτ₁δ : τ₁ < δ := by
    rw [hτ₁, div_lt_iff₀ (by positivity)]
    nlinarith
  have hτ₂δ : τ₂ < δ := by
    rw [hτ₂, hτ₁, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hT₁ : T < 1 - τ₁ := by linarith [min_le_left (1 - T) (ρ ^ 2 / (c₁ * M) ^ 2)]
  have hT₂ : T < 1 - τ₂ := by linarith [min_le_left (1 - T) (ρ ^ 2 / (c₁ * M) ^ 2)]
  -- the two points of the ray
  set s₁ : ℝ := c₁ * Real.sqrt τ₁ with hs₁
  set s₂ : ℝ := c₁ * M * Real.sqrt τ₂ with hs₂
  have hs₁0 : 0 ≤ s₁ := by positivity
  have hsq : ∀ τ : ℝ, 0 < τ → τ < δ → c₁ * M * Real.sqrt τ < ρ := fun τ hτ hτδ ↦ by
    have h1 : τ < ρ ^ 2 / (c₁ * M) ^ 2 := hτδ.trans_le (min_le_right _ _)
    have h2 : Real.sqrt τ < ρ / (c₁ * M) := by
      rw [Real.sqrt_lt' (by positivity), div_pow]
      exact h1
    calc
      c₁ * M * Real.sqrt τ < c₁ * M * (ρ / (c₁ * M)) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ρ := by field_simp
  have hs₂ρ : s₂ < ρ := hsq τ₂ hτ₂0 hτ₂δ
  have hs₁ρ : s₁ < ρ := by
    have h1 : c₁ * Real.sqrt τ₁ ≤ c₁ * M * Real.sqrt τ₁ := by
      have : 0 ≤ c₁ * Real.sqrt τ₁ := by positivity
      nlinarith
    exact h1.trans_lt (hsq τ₁ hτ₁0 hτ₁δ)
  -- the two points are the same point of the profile
  have hpoint : τ₁ ^ (-β) * s₁ = τ₂ ^ (-β) * s₂ := by
    have h1 : τ₂ ^ (-β) = k ^ (-β) * τ₁ ^ (-β) := by
      rw [hτ₂, Real.mul_rpow hk0.le hτ₁0.le]
    have h2 : Real.sqrt τ₂ = k ^ (1 / 2 : ℝ) * Real.sqrt τ₁ := by
      rw [hτ₂, Real.sqrt_mul hk0.le, Real.sqrt_eq_rpow k]
    have h3 : k ^ (-β) * k ^ (1 / 2 : ℝ) * M = 1 := by
      rw [← hkM, ← Real.rpow_add hk0, ← Real.rpow_add hk0]
      have : -β + 1 / 2 + (β - 1 / 2) = 0 := by ring
      rw [this, Real.rpow_zero]
    rw [h1, hs₁, hs₂, h2]
    calc
      τ₁ ^ (-β) * (c₁ * Real.sqrt τ₁) =
          (k ^ (-β) * k ^ (1 / 2 : ℝ) * M) * (τ₁ ^ (-β) * (c₁ * Real.sqrt τ₁)) := by
        rw [h3, one_mul]
      _ = k ^ (-β) * τ₁ ^ (-β) * (c₁ * M * (k ^ (1 / 2 : ℝ) * Real.sqrt τ₁)) := by ring
  -- the first point is in the region where `L u ≠ 0`, the second where `L u = 0`
  have h1 := hne (1 - τ₁) hT₁ (by linarith) s₁ hs₁0 (by rw [sub_sub_cancel])
  have h2 := hzero (1 - τ₂) hT₂ (by linarith) s₂
    (by
      rw [sub_sub_cancel, hs₂]
      exact mul_lt_mul_of_pos_right hMc (Real.sqrt_pos.2 hτ₂0)) hs₂ρ
  have hf1 := hu (hS (1 - τ₁) hT₁ (by linarith) s₁ hs₁0 hs₁ρ)
  have hf2 := hu (hS (1 - τ₂) hT₂ (by linarith) s₂ (by positivity) hs₂ρ)
  rw [field_apply, sub_sub_cancel, smul_smul] at hf1 hf2
  rw [hf1, map_smul] at h1
  rw [hf2, map_smul, ← hpoint] at h2
  have hU : L (U ((τ₁ ^ (-β) * s₁) • e)) = 0 :=
    (smul_eq_zero.1 h2).resolve_left (Real.rpow_pos_of_pos hτ₂0 _).ne'
  exact h1 (by rw [hU, smul_zero])

/-! ## Cylinders -/

/-- The cylinder `T < t < 1`, `‖x‖ < ρ` is open in space-time. -/
theorem isOpen_cylinder {E : Type*} [NormedAddCommGroup E] (T ρ : ℝ) :
    IsOpen (cylinder (E := E) T ρ) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))

/-- **The zoom points of a point lie in every cylinder.** Let `β > 0`, `T < 1` and `ρ > 0`.
For every point `y` there is `δ > 0` such that `(1 - τ, τ^β • y)` lies in the cylinder
`T < t < 1`, `‖x‖ < ρ` for every `0 < τ < δ`. -/
theorem exists_forall_mem_cylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β T ρ : ℝ} (hβ : 0 < β) (hT : T < 1) (hρ : 0 < ρ) (y : E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → τ < δ → (1 - τ, τ ^ β • y) ∈ cylinder (E := E) T ρ := by
  have hc : 0 < ρ / (‖y‖ + 1) := by positivity
  refine ⟨min (1 - T) ((ρ / (‖y‖ + 1)) ^ (1 / β)),
    lt_min (sub_pos.2 hT) (Real.rpow_pos_of_pos hc _),
    fun τ hτ hτδ ↦ mem_cylinder.2 ⟨?_, ?_, ?_⟩⟩
  · linarith [hτδ.trans_le (min_le_left _ _)]
  · linarith
  · have h1 : τ ^ β < ρ / (‖y‖ + 1) := by
      have h2 := Real.rpow_lt_rpow hτ.le (hτδ.trans_le (min_le_right _ _)) hβ
      rwa [← Real.rpow_mul hc.le, one_div, inv_mul_cancel₀ hβ.ne', Real.rpow_one] at h2
    have h0 : 0 ≤ τ ^ β := Real.rpow_nonneg hτ.le β
    rw [norm_smul, Real.norm_of_nonneg h0]
    calc
      τ ^ β * ‖y‖ ≤ τ ^ β * (‖y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ < ρ / (‖y‖ + 1) * (‖y‖ + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ρ := by field_simp

/-! ## Rescaling -/

/-- **Self-similarity passes to a rescaled field.** If `u` is self-similar on a set `S` with
exponents `α`, `β` and profile `U`, then for all real `c`, `d` the field
`(t, x) ↦ c • u (t, d • x)` is self-similar on the set of the points `(t, x)` with
`(t, d • x) ∈ S`, with the same exponents and the profile `y ↦ c • U (d • y)`.

Why it matters: the velocity at a viscosity `ν` is such a rescaling of the velocity at
viscosity one, so the exact pieces of `Zoom.lean` pass to every viscosity `ν > 0`.
Idea of the proof: scalar multiplications commute with each other, in the value and in the
argument of the profile. -/
theorem SelfSimilarOn.rescale {u : ℝ × E → F} {α β : ℝ} {U : E → F} {S : Set (ℝ × E)}
    (hu : SelfSimilarOn u α β U S) (c d : ℝ) :
    SelfSimilarOn (fun z : ℝ × E ↦ c • u (z.1, d • z.2)) α β (fun y ↦ c • U (d • y))
      {z | (z.1, d • z.2) ∈ S} := by
  rintro ⟨t, x⟩ hmem
  change c • u (t, d • x) = field α β (fun y ↦ c • U (d • y)) (t, x)
  rw [hu hmem, field_apply, field_apply, smul_comm c, smul_comm d]

/-! ## The zoom -/

/-- The zoom of a field at the singular time `1` and the origin, with speed exponent `α` and
length exponent `β`, at the remaining time `τ`: `zoom α β u τ y = τ^α • u (1 - τ, τ^β • y)`.
For `u = field α β U` and `τ > 0` it is the profile `U` (`SelfSimilarOn.zoom_eq`). -/
def zoom (α β : ℝ) (u : ℝ × E → F) (τ : ℝ) (y : E) : F := τ ^ α • u (1 - τ, τ ^ β • y)

/-- **The zoom of a self-similar field.** If `u` is self-similar on `S` with exponents `α`, `β'`
and profile `U`, then at every `τ > 0` and every `y` with `(1 - τ, τ^β • y) ∈ S` the zoom with
the exponents `α`, `β` is `U (τ^(β - β') • y)`. For `β = β'` this is `U y`, for every such
`τ`: the zoom does not move. For `β ≠ β'` the zoom reads the profile at the point
`τ^(β - β') • y`.

Why it matters: for a self-similar field the zoom at its own length exponent is stationary, and
the zoom at another length exponent reads the profile at a moving point. Idea of the proof:
substitute the form and collect the powers of `τ`. -/
theorem SelfSimilarOn.zoom_eq {u : ℝ × E → F} {α β' : ℝ} {U : E → F} {S : Set (ℝ × E)}
    (hu : SelfSimilarOn u α β' U S) {τ : ℝ} (hτ : 0 < τ) (β : ℝ) {y : E}
    (hmem : (1 - τ, τ ^ β • y) ∈ S) : zoom α β u τ y = U (τ ^ (β - β') • y) := by
  rw [zoom, hu hmem, field_apply, sub_sub_cancel, smul_smul, smul_smul, ← Real.rpow_add hτ,
    ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_smul, neg_add_eq_sub]

/-- The zoom of a rescaled field `(t, x) ↦ c • u (t, d • x)` is the rescaled zoom:
`c • zoom α β u τ (d • y)`. -/
theorem zoom_rescale (α β : ℝ) (u : ℝ × E → F) (c d τ : ℝ) (y : E) :
    zoom α β (fun z : ℝ × E ↦ c • u (z.1, d • z.2)) τ y = c • zoom α β u τ (d • y) := by
  simp only [zoom, smul_comm c, smul_comm d]

/-- **A bound with a positive power of the remaining time gives a limit.** Let `f` be a map
from the reals to a normed group, `h > 0` and `τ₀ > 0`. If `‖f τ - L‖ ≤ C τ^h` for every
`0 < τ ≤ τ₀`, then `f τ → L` as `τ ↓ 0`.

Why it matters: the zoom limits of this folder are proved as such bounds; this lemma turns
each of them into a limit.
Idea of the proof: `C τ^h → 0` as `τ ↓ 0` because `h > 0`, and the norm of `f τ - L` lies
between `0` and `C τ^h`. -/
theorem tendsto_of_norm_sub_le_rpow {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} {L : V}
    {C h τ₀ : ℝ} (hh : 0 < h) (hτ₀ : 0 < τ₀)
    (hb : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ‖f τ - L‖ ≤ C * τ ^ h) : Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have hpow : Tendsto (fun τ : ℝ ↦ C * τ ^ h) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ C * τ ^ h) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 h (Or.inr hh.le))
    have h0 : C * (0 : ℝ) ^ h = 0 := by rw [Real.zero_rpow hh.ne', mul_zero]
    have h1 := hc.tendsto
    rw [h0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' ?_ ?_ hpow)
  · exact Eventually.of_forall fun τ ↦ norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hτ₀)] with τ hτ hτlt
    exact hb τ hτ (le_of_lt hτlt)

end NavierStokes.SelfSimilar
