/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.HeatExterior
import NavierStokes.Robustness.OriginStrain
import NavierStokes.Robustness.ScalarRigidity
import NavierStokes.SelfSimilar.Basic
import Questions.NavierStokes

/-!
# Two length scales: what a self-similar form of the flow would have to be

## Motivation

Which exponents would a self-similar form of the flow near the singular point have? This is a
part of question `zoom` (Hou's fifth question; thought experiment `zoom` of the site): is the
blowup self-similar near the singular point, and in which sense? This file reads from the flow
of the forced Navier–Stokes blowup which exponents a self-similar form
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` on a cylinder around the singular point would
have, and finds that the flow has two length scales where such a form has one.

## The idea

Three exact laws of the flow near the singular point `(t, x) = (1, 0)` fix the exponents of a
hypothetical form. At viscosity one (at viscosity `ν` the amplitude at the origin gains the
factor `√ν` and the threshold of the third law becomes `r² / 2 > ν K (1 - t)`):

* The velocity at the origin is `j (1 - t)^(-(1/2 + h)) e_z`, so a form would have
  `α = 1/2 + h`.
* The derivative in space at the origin maps `e_z` to `4 / (1 - t) · e_z`, so a form would
  have `α + β = 1`, that is `β = 1/2 - h`: seen from the origin, lengths scale like
  `(1 - t)^(1/2 - h)`, the axial length of the core.
* On the plane `z = 0` the axial velocity is not zero for `r ≤ c₁ √(1 - t)` and is zero for
  `r² / 2 > K (1 - t)`, in the heat exterior, so a form would have `β = 1/2`: the radial width
  of the core scales like `√(1 - t)`.

Since `h > 0`, the last two are incompatible. The first two alone exclude Leray's form
`α = β = 1/2`, the scaling of the Navier–Stokes equations. These are necessary conditions on a
hypothetical form; they do not say that any part of the core has such a form.

## Main results

Two families of fields appear. The first is every velocity field with
`NavierStokesR3.AxisStrain`. The second is the named velocity `StageWindow.velocity B N0 hN a`
of the stages of the construction at viscosity one, for every budget `B`, every threshold `N0`
with `SelectedCarrierGeometry.geometricThreshold ≤ N0` and every strictly increasing schedule
`a` with `a₀ > 0`. A cylinder is a set `T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`.

* **family** `NavierStokes.SelfSimilar.exponent_sum_of_axisStrain`: every self-similar form on
  a cylinder of a field with `AxisStrain` has `α + β = 1`.
* **family** `NavierStokes.SelfSimilar.exponents_of_axisStrain`: for every field with
  `AxisStrain` there is `0 < h ≤ 1/1000` such that every self-similar form of the field on a
  cylinder has `α = 1/2 + h`, `β = 1/2 - h`. The statement does not identify `h`: for a field
  with no self-similar form on a cylinder every `h` in the range has the property.
* **family** `NavierStokes.SelfSimilar.axisStrain_fields`: the named velocity has
  `AxisStrain`.
* **family** `NavierStokes.SelfSimilar.fields_exponents`: for the named velocity,
  self-similarity on a cylinder forces `α = 1/2 + h` and `β = 1/2 - h`, with
  `h = SelectedPrimary.h` the exponent of the profile of the construction (the premise never
  holds; a step of `fields_not_selfSimilarOn`).
* **family** `NavierStokes.SelfSimilar.fields_length_exponent`: for the named velocity,
  self-similarity on a set that contains the ray `s ↦ (s, 0, 0)`, `0 ≤ s < ρ`, at the times
  `T < t < 1` (`T < 1`, `ρ > 0`) forces `β = 1/2` (on a cylinder the premise never holds; a
  step of `fields_not_selfSimilarOn`).
* **family** `NavierStokes.SelfSimilar.fields_not_selfSimilarOn`: the named velocity is
  self-similar on no cylinder, for any exponents and any profile.

## Relations

* Uses `SelfSimilarOn.speed_exponent`, `SelfSimilarOn.exponent_sum` and
  `SelfSimilarOn.length_exponent` of `NavierStokes/SelfSimilar/Basic.lean`; the laws of the
  flow are `NavierStokesR3.AxisStrain` (`NavierStokesR3.AxisStrain.of_base`,
  `NavierStokesR3.AxisStrain.of_eq_on_core`), `NavierStokes.AxisymmetricCore.exists_core`,
  `NavierStokes.CriticalNorms.exists_velocity_origin`,
  `NavierStokes.CriticalNorms.exists_velocity_lower`,
  `NavierStokes.LeiRen.HeatExterior.exists_fields_cylinder` and
  `NavierStokes.AnalyticCore.heatVelocity_axial`.
* `fields_not_selfSimilarOn` is `fields_exponents` and `fields_length_exponent` together.
  `exponents_of_axisStrain` and `fields_exponents` use `exponent_sum_of_axisStrain`, which is
  `SelfSimilarOn.exponent_sum` for the strain `4 / (1 - t)` along `e_z`.
* The premises of `exponents_of_axisStrain` hold together: the affine field of
  `NavierStokes/SelfSimilar/Strain.lean` has `AxisStrain` (`axisStrain_strainField`) and is
  self-similar with the exponents `1/2 + h`, `1/2 - h` (`strainField_selfSimilarOn`,
  `strainField_exponents`).
* The statement at every viscosity `ν > 0`, `scheduleVelocity_not_selfSimilarOn`, is in
  `NavierStokes/SelfSimilar/OriginGradient.lean`. It is proved there by another route, from
  the gradient at the origin alone, as a corollary of the statement that the flow has no
  modulated form whose invertible rescalings keep the line of `e_x`
  (`not_modulatedOn_of_coreIsBase`); that file also excludes discrete self-similarity.
  `fields_not_selfSimilarOn_scaled` of `NavierStokes/SelfSimilar/Relations.lean` carries
  `fields_not_selfSimilarOn` to every viscosity `ν > 0`, for every budget and threshold, and
  so proves that statement a second time.
* The two length exponents found here are the exponents of the two exactly self-similar
  pieces of `NavierStokes/SelfSimilar/Zoom.lean`: `1/2` in the heat exterior
  (`fields_exterior_selfSimilarOn`) and `1/2 - h` on the axis (`fields_axis_selfSimilarOn`).
* Complements `NavierStokesR3.RefinedProperties.typeII` and
  `NavierStokes.Experiments.Zoom.exists_zoom_origin` (the speed at the origin exceeds the rate
  of the scaling of the equations): here every pair of exponents is excluded.

## What stays open

The statements exclude an exact power-law form with one length exponent on a full cylinder
around the singular point. They do not say how far the flow is from such a form. Asymptotic
self-similarity is not excluded. No property of a force is used: the statements hold for
every strictly increasing schedule with `a₀ > 0`, whether or not the summation of the stages
accepts it; the schedules of `NavierStokesR3.breakdown_quantitative` are such schedules
(`breakdown_not_selfSimilar`). The fields of `NavierStokesR3.breakdown` are not named, so no
statement here is about them by name. No statement is made about an arbitrary flow with the
properties of Theorem 1.1: the lemmas for fields with `AxisStrain` apply to such a flow only if
it has `AxisStrain`, and the reading on the plane `z = 0` uses the construction.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 2.1: the radial width `τ^(1/2)`, the axial length `τ^(1/2 - h)` and the speeds
  `τ^(-1/2 - h)` of the core; (B.1): the axial datum `4 η + j₀`; (4.29): the heat exterior.
* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934),
  193–248: the self-similar form with `α = β = 1/2`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SelfSimilar

open ProblemStatement AxisymmetricFields CorrectionInitialization
open NavierStokesR3 (AxisStrain)

/-! ## The exponents that the strain at the origin allows -/

/-- **The strain at the origin fixes the sum of the exponents.** If a field with
`NavierStokesR3.AxisStrain` (for `t` close to `1` its derivative in space at the origin maps
`e_z` to `4 / (1 - t) · e_z`) is self-similar on a cylinder `T < t < 1`, `‖x‖ < ρ`, with
`T < 1` and `ρ > 0`, then `α + β = 1`.

Why it matters: the strain at the origin grows at the rate `(1 - t)^(-1)` of the scaling of
the equations, so it leaves one free exponent to a self-similar form.
Idea of the proof: `SelfSimilarOn.exponent_sum` for the vector `e_z` and the power `1`. -/
theorem exponent_sum_of_axisStrain {u : VelocityField} (s : AxisStrain u) {α β T ρ : ℝ}
    {U : ℝ^3 → ℝ^3} (hT : T < 1) (hρ : 0 < ρ) (hu : SelfSimilarOn u α β U (cylinder T ρ)) :
    α + β = 1 := by
  obtain ⟨h, j, -, -, -, T₀, hT₀, hs⟩ := s.strain
  have hu' : SelfSimilarOn u α β U (cylinder (max T T₀) ρ) :=
    hu.mono (cylinder_subset (le_max_left _ _) le_rfl)
  refine hu'.exponent_sum (w := coordinateVector 2) (w' := (4 : ℝ) • coordinateVector 2)
    (max_lt hT hT₀) hρ (smul_ne_zero (by norm_num) (NavierStokesR3.coordinateVector_ne_zero 2))
    fun t htT ht ↦ ?_
  obtain ⟨-, hd, hax, -⟩ := hs t ((le_max_right _ _).trans_lt htT) ht
  refine ⟨hd, ?_⟩
  have hax' : fderiv ℝ (fun y : ℝ^3 ↦ u (t, y)) 0 (coordinateVector 2) =
      (4 / (1 - t)) • coordinateVector 2 := hax
  rw [hax', smul_smul]
  congr 1
  rw [Real.rpow_neg_one]
  ring

/-- **The exponents that the origin allows.** For a field with `NavierStokesR3.AxisStrain`
there is `0 < h ≤ 1/1000` such that every self-similar form of the field on a cylinder
`T < t < 1`, `‖x‖ < ρ`, with `T < 1` and `ρ > 0`, has `α = 1/2 + h` and `β = 1/2 - h`. In
particular Leray's exponents `α = β = 1/2` do not occur. The proof takes the exponent of the
speed law `j (1 - t)^(-(1/2 + h)) e_z` of the field at the origin; the statement does not
record this, and for a field without any self-similar form on a cylinder every `h` in the
range has the property. The premises can hold together: the field
`j (1 - t)^(-(1/2 + h)) e_z + (1 - t)^(-1) (-2 x₀, -2 x₁, 4 x₂)` has `AxisStrain` and is
self-similar with these exponents (`axisStrain_strainField`, `strainField_selfSimilarOn` and
`strainField_exponents` of `NavierStokes/SelfSimilar/Strain.lean`).

Why it matters: seen from the singular point alone, the only exponents that a self-similar
form could have are those of the axis, `1/2 + h` and `1/2 - h`, not Leray's. Idea of the
proof: the value at the origin gives `α` (`SelfSimilarOn.speed_exponent`), the derivative
there gives `α + β = 1` (`exponent_sum_of_axisStrain`). -/
@[answers zoom : family]
theorem exponents_of_axisStrain {u : VelocityField} (s : AxisStrain u) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ ∀ (α β : ℝ) (U : ℝ^3 → ℝ^3) (T ρ : ℝ), T < 1 → 0 < ρ →
      SelfSimilarOn u α β U (cylinder T ρ) → α = 1 / 2 + h ∧ β = 1 / 2 - h := by
  obtain ⟨h, j, hh, hh', hj, T₀, hT₀, hs⟩ := s.strain
  refine ⟨h, hh, hh', fun α β U T ρ hT hρ hu ↦ ?_⟩
  have hsum := exponent_sum_of_axisStrain s hT hρ hu
  have hα : α = 1 / 2 + h := by
    refine hu.speed_exponent (v := j • coordinateVector 2)
      (smul_ne_zero hj.ne' (NavierStokesR3.coordinateVector_ne_zero 2)) (max_lt hT hT₀)
      (fun t htT ht ↦ ⟨(le_max_left _ _).trans_lt htT, ht, by simpa using hρ⟩) fun t htT ht ↦ ?_
    rw [(hs t ((le_max_right _ _).trans_lt htT) ht).1, smul_smul, mul_comm]
  exact ⟨hα, by linarith⟩

/-! ## The named fields at viscosity one -/

section Fields

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The strain of the named velocity at the origin.** The compact velocity
`StageWindow.velocity B N0 hN a` of the stages of the construction, summed with a strictly
increasing schedule `a` with `a₀ > 0`, has `NavierStokesR3.AxisStrain`.

Why it matters: the statements for fields with `AxisStrain` then apply to the named velocity
of every such schedule.
Idea of the proof: for `t` close to `1` the velocity equals the base velocity on a ball
`‖x‖ < c √(1 - t)` (`AxisymmetricCore.exists_core`), and the base velocity has `AxisStrain`
(`NavierStokesR3.AxisStrain.of_base`). -/
theorem axisStrain_fields (hmono : StrictMono a) (ha0 : 0 < a 0) :
    AxisStrain (StageWindow.velocity B N0 hN a) := by
  obtain ⟨c, hc, T, hT, hcore⟩ := AxisymmetricCore.exists_core
    (SelectedCandidateAssembly.exteriorStages B N0 hN) hmono ha0
  exact (AxisStrain.of_base SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B).of_eq_on_core hc hT hcore

/-- **The exponents read at the origin.** Named field: the compact velocity
`StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with `a₀ > 0`. If it is
self-similar on a cylinder `T < t < 1`, `‖x‖ < ρ`, with `T < 1` and `ρ > 0`, then
`α = 1/2 + h` and `β = 1/2 - h`, with `h = SelectedPrimary.h` the exponent of the profile of the
construction. (By `fields_not_selfSimilarOn` the premise never holds; this is the first half of
its proof.)

Why it matters: seen from the origin, the only exponents that a self-similar form could have are
those of the axis: speed `1/2 + h`, length `1/2 - h`. Idea of the proof: the speed law at the
origin (`CriticalNorms.exists_velocity_origin`) and the strain `4 / (1 - t)` there
(`axisStrain_fields`), through `SelfSimilarOn.speed_exponent` and `exponent_sum_of_axisStrain`. -/
theorem fields_exponents (hmono : StrictMono a) (ha0 : 0 < a 0) {α β T ρ : ℝ} {U : ℝ^3 → ℝ^3}
    (hT : T < 1) (hρ : 0 < ρ)
    (hu : SelfSimilarOn (StageWindow.velocity B N0 hN a) α β U (cylinder T ρ)) :
    α = 1 / 2 + SelectedPrimary.h ∧ β = 1 / 2 - SelectedPrimary.h := by
  have hsum := exponent_sum_of_axisStrain (axisStrain_fields B hN hmono ha0) hT hρ hu
  obtain ⟨T₀, hT₀, ho⟩ := CriticalNorms.exists_velocity_origin
    (SelectedCandidateAssembly.exteriorStages B N0 hN) hmono ha0
  have hα : α = 1 / 2 + SelectedPrimary.h := by
    refine hu.speed_exponent (v := SelectedPrimary.nominal.axis.j • coordinateVector 2)
      (smul_ne_zero SelectedPrimary.nominal.axis.small.j_pos.ne'
        (NavierStokesR3.coordinateVector_ne_zero 2)) (max_lt hT hT₀)
      (fun t htT ht ↦ ⟨(le_max_left _ _).trans_lt htT, ht, by simpa using hρ⟩) fun t htT ht ↦ ?_
    have h0 : StageWindow.velocity B N0 hN a (t, 0) = _ :=
      ho t ((le_max_right _ _).trans_lt htT) ht
    rw [h0, smul_smul, mul_comm]
  exact ⟨hα, by linarith⟩

/-- **The length exponent read on the plane `z = 0`.** Named field: the compact velocity
`StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with `a₀ > 0`. If it is
self-similar on a set `S` that contains the points `(t, (s, 0, 0))` for `T < t < 1` and
`0 ≤ s < ρ`, with `T < 1` and `ρ > 0`, then `β = 1/2`. On this ray the axial velocity is at
least `(j/8) (1 - t)^(-(1/2 + h))` for `s ≤ c₁ √(1 - t)` (`CriticalNorms.exists_velocity_lower`)
and vanishes for `s > √(2 K) √(1 - t)`, where the velocity is the heat swirl
(`LeiRen.HeatExterior.exists_fields_cylinder`, `K = AnalyticCore.swirlThreshold`), at late
times and small `s`. (The premise never holds. When `S` is a cylinder this is
`fields_not_selfSimilarOn`, of whose proof this lemma is the second half; for a set that
contains only the ray it follows on paper from the two rates of the first column of the
gradient at the origin, `gradient_of_coreIsBase`, and is not formalized.)

Why it matters: across the axis the flow has the diffusive length `√(1 - t)`, not the length
`(1 - t)^(1/2 - h)` that the origin asks for. Idea of the proof: `SelfSimilarOn.length_exponent`
for the axial component along the ray. -/
theorem fields_length_exponent (hmono : StrictMono a) (ha0 : 0 < a 0) {α β T ρ : ℝ}
    {U : ℝ^3 → ℝ^3} (hT : T < 1) (hρ : 0 < ρ) {S : Set (ℝ × ℝ^3)}
    (hS : ∀ t : ℝ, T < t → t < 1 → ∀ s : ℝ, 0 ≤ s → s < ρ → (t, s • coordinateVector 0) ∈ S)
    (hu : SelfSimilarOn (StageWindow.velocity B N0 hN a) α β U S) : β = 1 / 2 := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  obtain ⟨c₁, c₂, T₁, hc₁, hc₂, hT₁, hlow⟩ := CriticalNorms.exists_velocity_lower
    (SelectedCandidateAssembly.exteriorStages B N0 hN) hmono ha0
  obtain ⟨ε, hε, hcyl⟩ := LeiRen.HeatExterior.exists_fields_cylinder B hN hmono ha0
  have hK := AnalyticCore.swirlThreshold_pos
  have he2 : (coordinateVector 0 : ℝ^3) 2 = 0 := by simp [coordinateVector]
  have he0 : (coordinateVector 0 : ℝ^3) 0 = 1 := by simp [coordinateVector]
  have he1 : (coordinateVector 0 : ℝ^3) 1 = 0 := by simp [coordinateVector]
  have hen : ‖(coordinateVector 0 : ℝ^3)‖ = 1 := by simp [coordinateVector]
  refine hu.length_exponent (T := max T (max T₁ (1 - ε))) (ρ := min ρ ε)
    (max_lt hT (max_lt hT₁ (by linarith))) (lt_min hρ hε)
    ((EuclideanSpace.proj (2 : Fin 3) : ℝ^3 →L[ℝ] ℝ) : ℝ^3 →ₗ[ℝ] ℝ)
    (e := coordinateVector 0)
    (fun t htT ht s hs hsρ ↦ hS t ((le_max_left _ _).trans_lt htT) ht s hs
      (hsρ.trans_le (min_le_left _ _)))
    (c₁ := c₁) (c₂ := Real.sqrt (2 * AnalyticCore.swirlThreshold)) hc₁ ?_ ?_
  · -- near the axis the axial velocity is positive
    intro t htT ht s hs hsc
    have hT₁t : T₁ < t := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt htT)
    have hτ : 0 < 1 - t := sub_pos.2 ht
    have hbox : s • (coordinateVector 0 : ℝ^3) ∈ CriticalNorms.box
        (CriticalNorms.widths c₁ c₂ (CoordinateAlgebra.D SelectedPrimary.h) (1 - t)) := by
      intro i
      fin_cases i
      · simpa [CriticalNorms.widths, he0, abs_of_nonneg hs] using hsc
      · simpa [CriticalNorms.widths, he1] using
          mul_nonneg hc₁.le (Real.sqrt_nonneg (1 - t))
      · simpa [CriticalNorms.widths, he2] using
          mul_nonneg hc₂.le (Real.rpow_nonneg hτ.le _)
    have hpos := (hlow t hT₁t ht _ hbox).2
    have hj := SelectedPrimary.nominal.axis.small.j_pos
    have hlt : 0 < SelectedPrimary.nominal.axis.j / 8 *
        (1 - t) ^ (-CoordinateAlgebra.A SelectedPrimary.h) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hτ _)
    exact (hlt.trans_le hpos).ne'
  · -- beyond the swirl threshold the velocity is the heat swirl, which has no axial part
    intro t htT ht s hsK hsρ
    have hεt : 1 - ε < t := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt htT)
    have hτ : 0 < 1 - t := sub_pos.2 ht
    have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hsK
    have hx2 : (s • (coordinateVector 0 : ℝ^3)) 2 = 0 := by simp [he2]
    have hnorm : ‖s • (coordinateVector 0 : ℝ^3)‖ < ε := by
      rw [norm_smul, hen, mul_one, Real.norm_of_nonneg hs0.le]
      exact hsρ.trans_le (min_le_right _ _)
    have hq : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, s • (coordinateVector 0 : ℝ^3)) =
        1 - t := StageWindow.physicalQ_of_plane hh hh1 ht hx2
    have hre : radialEnergy (s • (coordinateVector 0 : ℝ^3)) = s ^ 2 / 2 := by
      simp [radialEnergy, he0, he1]
    have hsq : 2 * AnalyticCore.swirlThreshold * (1 - t) < s ^ 2 := by
      have h1 : Real.sqrt (2 * AnalyticCore.swirlThreshold) * Real.sqrt (1 - t) =
          Real.sqrt (2 * AnalyticCore.swirlThreshold * (1 - t)) :=
        (Real.sqrt_mul (by positivity) _).symm
      rw [h1] at hsK
      have h2 := Real.lt_sq_of_sqrt_lt hsK
      exact h2
    have hheat := ((hcyl t hεt ht _ hnorm).2 (by rw [hq, hre]; linarith)).1
    change StageWindow.velocity B N0 hN a (t, s • coordinateVector 0) 2 = 0
    rw [hheat]
    exact AnalyticCore.heatVelocity_axial _ _ _

/-- **The named velocity at viscosity one is self-similar on no cylinder.** Named field: the
compact velocity `StageWindow.velocity B N0 hN a` of the stages of the construction, for every
strictly increasing schedule `a` with `a₀ > 0`. For all real `α`, `β`, every profile
`U : ℝ³ → ℝ³` (no regularity is assumed) and every cylinder `T < t < 1`, `‖x‖ < ρ` with
`T < 1` and `ρ > 0`, the identity `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` fails at some
point of the cylinder. The origin asks for `β = 1/2 - h` (`fields_exponents`) and the plane
`z = 0` for `β = 1/2` (`fields_length_exponent`), and `h > 0`.

Why it matters: the flow has two length scales where a self-similar form has one; this is the
reason, in the variables of the paper, why no power law fits. Idea of the proof: `h > 0`. -/
@[answers zoom : family]
theorem fields_not_selfSimilarOn (hmono : StrictMono a) (ha0 : 0 < a 0) (α β : ℝ)
    (U : ℝ^3 → ℝ^3) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
    ¬ SelfSimilarOn (StageWindow.velocity B N0 hN a) α β U (cylinder T ρ) := by
  intro hu
  have h1 := (fields_exponents B hN hmono ha0 hT hρ hu).2
  have hen : ‖(coordinateVector 0 : ℝ^3)‖ = 1 := by simp [coordinateVector]
  have h2 := fields_length_exponent B hN hmono ha0 hT hρ (S := cylinder T ρ)
    (fun t htT ht s hs hsρ ↦ ⟨htT, ht, by
      change ‖s • (coordinateVector 0 : ℝ^3)‖ < ρ
      rwa [norm_smul, hen, mul_one, Real.norm_of_nonneg hs]⟩) hu
  have hh := SelectedPrimary.outgoing.data.h_pos
  linarith

end Fields

end NavierStokes.SelfSimilar
