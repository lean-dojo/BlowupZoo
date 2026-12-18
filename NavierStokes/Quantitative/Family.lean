/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.Theorem
import NavierStokes.Robustness.Breakdown
import NavierStokes.Robustness.Truncation
import NavierStokes.R3.Comparison.Bounds.CompactBounds
import NavierStokes.R3.H3.Solutions.CandidateUniqueness
import NavierStokes.Periodic.Periodize.PDE
import NavierStokes.Iteration.Mixed.PeriodicAssembly
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Module
import Questions.NavierStokes

/-!
# The family of forces with blowup through a flow of Theorem 1.1

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`): if a flow of
Theorem 1.1 is changed by a smooth velocity and a smooth pressure that live strictly between the
initial time and the singular time, does it still blow up, and with which force? This module
answers yes, for the force that is rebuilt from the changed flow, and it shows that every flow
of Theorem 1.1 lies in families of such flows of every finite dimension, with pairwise different
forces. It does not answer the question for a force that is changed and then held fixed.

## The idea

Theorem 1.1 gives, at every viscosity `ν > 0`, fields `u`, `p` and a smooth force `f` of compact
support in positive time such that `u` is smooth for `0 ≤ t < 1`, starts from rest, has unbounded
speed as `t ↑ 1`, and no global smooth solution from rest with uniformly bounded energy exists
for `f`. Every such flow lies in a family of such flows, each with its own force. Take a flow
`(u, p, f)` with the properties of Theorem 1.1, at any viscosity `ν`, and a perturbation
`(w, π)` of velocity and pressure that is smooth, has compact support strictly between the
initial time and the singular time (`0 < t < 1`), and has a divergence-free velocity. Define the
force by the equation:

`g = f + (R_ν(u + w, p + π) - R_ν(u, p))`,

where `R_ν` is the Navier–Stokes residual at viscosity `ν`. Then `(u + w, p + π)` solves the
equations with the force `g`. The other properties of Theorem 1.1 are kept, because the
perturbation is smooth with compact support and vanishes near the initial time and near the
singular time: the fields `(u + w, p + π)` have the same singular time and the same zero datum,
the speed is still unbounded as `t ↑ 1`, and the energy stays bounded. The force `g` is smooth
with compact support in positive time and equals `f` outside the supports of `w` and `π`.

For `ν > 0` there is no global smooth solution from rest with uniformly bounded energy for `g`,
and the force of a flow with the properties of Theorem 1.1 determines its velocity and its
pressure at the times `0 ≤ t < 1`. The perturbations vanish at the other times, so two
perturbations with the same force are equal. The perturbations form a real vector space, and
for every `n` it contains `n` perturbations with linearly independent velocities
`W 0, …, W (n - 1)`. So every flow of Theorem 1.1 at viscosity `ν > 0` lies in an
`n`-dimensional affine family `u + ∑ aᵢ W i` of such flows, with the forces
`Family.force ν u p f (∑ aᵢ W i) 0`, which are different for different `a ∈ ℝⁿ`.

This is elementary: the force is rebuilt from the perturbed flow, and the argument uses none of
the structure of the construction.

## Main results

* **definition** `NavierStokes.Family.Perturbation`: `Perturbation w π` says that `w` and `π`
  are smooth with compact support in `0 < t < 1`, and that `w` is divergence free.
* **definition** `NavierStokes.Family.force`: `force ν u p f w π` is the force
  `f + (R_ν(u + w, p + π) - R_ν(u, p))`.
* **definition** `NavierStokes.Family.perturbations`: the perturbations as a submodule of the
  real vector space of pairs of a velocity field and a pressure field.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.perturbed`: for every flow with
  the properties of Theorem 1.1 at viscosity `ν` and every `Perturbation w π`, the fields
  `(u + w, p + π)` have the properties of Theorem 1.1 at viscosity `ν` for the force
  `Family.force ν u p f w π`. The force is rebuilt from the new fields.
* **general lemma** `NavierStokes.Family.force_eq_of_notMem`,
  `NavierStokes.Family.tsupport_force_subset`: that force equals `f` at every point outside the
  supports of `w` and `π`, and its support lies in the union of the supports of `f`, `w` and `π`;
  `NavierStokes.Family.Perturbation.exists_window`: the supports of `w` and `π` lie in a slab
  `T₁ ≤ t ≤ T₂` with `0 < T₁` and `T₂ < 1`.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.velocity_eq`, `pressure_eq`: for
  `ν > 0`, two flows with the properties of Theorem 1.1 at viscosity `ν` and the same force have
  the same velocity and the same pressure for `0 ≤ t < 1`.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.perturbation_unique`: for
  `ν > 0`, two perturbations of one flow with the same force are equal, velocity and pressure.
* **general lemma** `NavierStokes.Family.Perturbation.zero`, `add`, `smul`, `linearCombination`:
  sums, multiples and linear combinations of perturbations are perturbations.
* **construction** `NavierStokes.Family.exists_independent_perturbations`: for every `n` there
  are `n` perturbations with zero pressure and linearly independent velocities, so the space of
  perturbations has infinite dimension (the proof takes multiples `cᵢ(t) u` of a flow of
  Theorem 1.1, for bumps `cᵢ` in time that are nonzero on disjoint intervals).
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.force_injective`: for `ν > 0`,
  every flow with the properties of Theorem 1.1 and finitely many perturbations with linearly
  independent velocities, the force of a linear combination determines its coefficients.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.exists_force_family`: for every
  flow with the properties of Theorem 1.1 at a viscosity `ν > 0` and every `n` there are
  linearly independent perturbation velocities `W 0, …, W (n - 1)` such that every
  `u + ∑ aᵢ W i` is the velocity of a flow with the properties of Theorem 1.1, with the pressure
  `p` and the force `Family.force ν u p f (∑ aᵢ W i) 0`, without a global smooth solution from
  rest with uniformly bounded energy, and the force is an injective function of `a ∈ ℝⁿ`.

These statements hold for every flow with the properties of Theorem 1.1, in particular for the
flow of `NavierStokesR3.breakdown_quantitative`.

## Relations

* Uses `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`
  (`NavierStokes.Robustness.Breakdown`): at every viscosity `ν > 0` the force of a flow with the
  properties of Theorem 1.1 has no global smooth solution of bounded energy from rest.
  `exists_force_family` applies it to each member of the family.
* Uses `NavierStokesR3.H3Comparison.candidate_unique_on_Icc_h3`, the uniqueness of the library in
  the strong `H³` class, for `velocity_eq`.
* Uses `NavierStokesR3.breakdown_refined` for a flow of Theorem 1.1 at viscosity one, and
  `NavierStokesR3.TimeCut.cut` (`NavierStokes.Robustness.Truncation`) for its product with a
  function of time: `exists_independent_perturbations` takes its perturbations from them.
* Inside the module, `exists_force_family` is proved from `perturbed`, `force_injective` and
  `exists_independent_perturbations`; `force_injective` is proved from `perturbation_unique`;
  `perturbation_unique` from `perturbed`, `velocity_eq` and `pressure_eq`; and `pressure_eq`
  from `velocity_eq`.
* Used later: `NavierStokes.Quantitative.Theorem` imports this module. No theorem of the other
  modules uses these statements in its proof.
* The tags `answers` name the questions of `Questions.NavierStokes`.

## What stays open

No neighbourhood result is proved. The force `g` is computed from the perturbation; nothing
is said about the solution when `f` is changed and then held fixed, or when the datum is changed:
that question, the stability of the blowup, is not addressed. The perturbations vanish near the
initial time and near the singular time, so the flow near the singular time is not changed at
all; a perturbation that reaches the singular time is not covered. Injectivity is proved for
perturbations of one fixed flow. The family is an affine family of flows; the map from the
coefficients to the forces is injective, and nothing is said about its image or about how close
its forces are to `f`. The independent perturbations in the proof are multiples of the flow
itself by functions of time; no statement is made about which other perturbations exist. The
formula of `g - f` in terms of `w` and `π`
(`∂ₜw + (u · ∇)w + (w · ∇)u + (w · ∇)w - ν Δw + ∇π`) is not derived here.

## Implementation notes

The force is defined at every point of space-time, also where `u` is not differentiable. Outside
the supports of `w` and `π` the two residuals agree because every operator of the equation
depends only on the germ of the fields at the point
(`NavierStokes.ResidualRegularity.temporalDerivative_congr` and its companions), so no regularity
of `u` is needed there, and the supports lie in the open set `0 < t < 1`, where `u` and `p` are
smooth. That the force of a flow with the properties of Theorem 1.1 at viscosity `ν > 0` has no
global smooth solution of bounded energy from rest is
`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` of the module
`NavierStokes.Robustness.Breakdown`; it is used here for the family. The uniqueness of the
velocity is the library's uniqueness in the strong `H³` class, which holds at every `ν > 0`
(`NavierStokesR3.H3Comparison.candidate_unique_on_Icc_h3`). The Laplacian part of
`residual_contDiffOn` is `ResidualRegularity.contDiffOn_spatialLaplacian`, a lemma of
`NavierStokes.Profiles.Residual.Stress.Regularity`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Lemma 10.5: the comparison with a solution of compact support; Section 10.4: the
  proof of Theorem 1.1, second paragraph (uniqueness in the `H³` class) and third paragraph, and
  the rescaling (10.22).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.Family

open NavierStokesR3.ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient coordinateVector)

/-! ## Perturbations supported between the initial and the singular time -/

/-- The open set of space-time points strictly between the initial time and the singular time:
`0 < t < 1`. -/
abbrev openSlab : Set SpaceTime := Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)

/-- The set `0 < t < 1` is open. -/
theorem isOpen_openSlab : IsOpen openSlab := isOpen_Ioo.prod isOpen_univ

/-- The set `0 < t < 1` lies in the domain `0 ≤ t < 1` of a flow of Theorem 1.1. -/
theorem openSlab_subset : openSlab ⊆ preSingularDomain :=
  prod_mono Ioo_subset_Ico_self subset_rfl

/-- The union of the closed supports of a velocity perturbation and a pressure perturbation. -/
abbrev carrier (w : VelocityField) (π : PressureField) : Set SpaceTime :=
  tsupport w ∪ tsupport π

/-- The carrier of a perturbation is closed. -/
theorem isClosed_carrier (w : VelocityField) (π : PressureField) : IsClosed (carrier w π) :=
  (isClosed_tsupport w).union (isClosed_tsupport π)

/-- A perturbation of the velocity and the pressure of a flow that is admissible for
`NavierStokesR3.ProblemStatement.CandidateProperties.perturbed`: both fields are smooth on
space-time, have compact support, their supports lie strictly between the initial time and the
singular time (`0 < t < 1`), and the velocity perturbation is divergence free. -/
structure Perturbation (w : VelocityField) (π : PressureField) : Prop where
  /-- The velocity perturbation is smooth on space-time. -/
  velocity_smooth : ContDiff ℝ ∞ w
  /-- The pressure perturbation is smooth on space-time. -/
  pressure_smooth : ContDiff ℝ ∞ π
  /-- The velocity perturbation has compact support in space-time. -/
  velocity_compact : HasCompactSupport w
  /-- The pressure perturbation has compact support in space-time. -/
  pressure_compact : HasCompactSupport π
  /-- The support of the velocity perturbation lies in `0 < t < 1`. -/
  velocity_interior : tsupport w ⊆ openSlab
  /-- The support of the pressure perturbation lies in `0 < t < 1`. -/
  pressure_interior : tsupport π ⊆ openSlab
  /-- The velocity perturbation is divergence free. -/
  divergence_free : ∀ (t : ℝ) (x : Space), spatialDivergence w t x = 0

/-- A compact set of space-time points with `0 < t < 1` lies in a slab `T₁ ≤ t ≤ T₂` with
`0 < T₁` and `T₂ < 1`. -/
theorem exists_window_of_isCompact {S : Set SpaceTime} (hS : IsCompact S) (hsub : S ⊆ openSlab) :
    ∃ T₁ T₂ : ℝ, 0 < T₁ ∧ T₂ < 1 ∧ ∀ z ∈ S, T₁ ≤ z.1 ∧ z.1 ≤ T₂ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun z hz ↦ absurd hz (notMem_empty z)⟩
  · have hc : IsCompact (Prod.fst '' S) := hS.image continuous_fst
    obtain ⟨z₁, hz₁, h₁⟩ := hc.sInf_mem (hne.image _)
    obtain ⟨z₂, hz₂, h₂⟩ := hc.sSup_mem (hne.image _)
    refine ⟨sInf (Prod.fst '' S), sSup (Prod.fst '' S), ?_, ?_, fun z hz ↦
      ⟨csInf_le hc.bddBelow ⟨z, hz, rfl⟩, le_csSup hc.bddAbove ⟨z, hz, rfl⟩⟩⟩
    · rw [← h₁]
      exact (hsub hz₁).1.1
    · rw [← h₂]
      exact (hsub hz₂).1.2

/-- A field that vanishes outside a compact set of space-time has, at every time, its spatial
support in the projection of that set to space. -/
theorem tsupport_slice_subset {V : Type*} [Zero V] {v : SpaceTime → V} {S : Set SpaceTime}
    (hS : IsCompact S) (hv : ∀ z, z ∉ S → v z = 0) (t : ℝ) :
    tsupport (fun x : Space ↦ v (t, x)) ⊆ Prod.snd '' S :=
  closure_minimal (fun x hx ↦ ⟨(t, x), by_contra fun h ↦ hx (hv _ h), rfl⟩)
    (hS.image continuous_snd).isClosed

namespace Perturbation

variable {w : VelocityField} {π : PressureField}

/-- The carrier of a perturbation is compact. -/
theorem isCompact_carrier (P : Perturbation w π) : IsCompact (carrier w π) :=
  P.velocity_compact.isCompact.union P.pressure_compact.isCompact

/-- The carrier of a perturbation lies in `0 < t < 1`. -/
theorem carrier_subset (P : Perturbation w π) : carrier w π ⊆ openSlab :=
  union_subset P.velocity_interior P.pressure_interior

/-- **A perturbation lives in a slab away from both times.** There are `0 < T₁` and `T₂ < 1`
such that the supports of `w` and `π` lie in `T₁ ≤ t ≤ T₂`.

Why it matters: before `T₁` and after `T₂` the perturbed fields are the given fields. So the
datum is not changed, and the speed stays unbounded as `t ↑ 1` (`speed_add`).
Proof idea: the supports are compact and lie in the open set `0 < t < 1`, so the time
coordinate has a minimum and a maximum on them, both inside `(0, 1)`
(`exists_window_of_isCompact`). -/
theorem exists_window (P : Perturbation w π) :
    ∃ T₁ T₂ : ℝ, 0 < T₁ ∧ T₂ < 1 ∧ ∀ z ∈ carrier w π, T₁ ≤ z.1 ∧ z.1 ≤ T₂ :=
  exists_window_of_isCompact P.isCompact_carrier P.carrier_subset

/-- The velocity perturbation vanishes outside the carrier. -/
theorem velocity_eq_zero {z : SpaceTime} (hz : z ∉ carrier w π) : w z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hz (Or.inl h)

/-- The pressure perturbation vanishes outside the carrier. -/
theorem pressure_eq_zero {z : SpaceTime} (hz : z ∉ carrier w π) : π z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hz (Or.inr h)

/-- The zero perturbation is a perturbation: `Perturbation 0 0`.

Why it matters: with `add` and `smul` it makes the perturbations a real vector space
(`perturbations`).
Proof idea: every clause of `Perturbation` holds for the zero fields; their supports are
empty. -/
theorem zero : Perturbation 0 0 where
  velocity_smooth := contDiff_zero_fun
  pressure_smooth := contDiff_zero_fun
  velocity_compact := HasCompactSupport.zero
  pressure_compact := HasCompactSupport.zero
  velocity_interior := by
    rw [tsupport_zero]
    exact empty_subset _
  pressure_interior := by
    rw [tsupport_zero]
    exact empty_subset _
  divergence_free t x := by
    change spatialDivergence (fun _ : SpaceTime ↦ (0 : Space)) t x = 0
    simp [spatialDivergence, spatialDerivative]

/-- The sum of two perturbations is a perturbation: `Perturbation (w₁ + w₂) (π₁ + π₂)`.

Why it matters: perturbations can be added, which the affine families of
`NavierStokesR3.ProblemStatement.CandidateProperties.exists_force_family` need.
Proof idea: sums of smooth fields with compact support are smooth with compact support, the
support of a sum lies in the union of the supports, and the divergence is additive. -/
theorem add {w₁ w₂ : VelocityField} {π₁ π₂ : PressureField} (P₁ : Perturbation w₁ π₁)
    (P₂ : Perturbation w₂ π₂) : Perturbation (w₁ + w₂) (π₁ + π₂) where
  velocity_smooth := P₁.velocity_smooth.add P₂.velocity_smooth
  pressure_smooth := P₁.pressure_smooth.add P₂.pressure_smooth
  velocity_compact := P₁.velocity_compact.add P₂.velocity_compact
  pressure_compact := P₁.pressure_compact.add P₂.pressure_compact
  velocity_interior :=
    (tsupport_add w₁ w₂).trans (union_subset P₁.velocity_interior P₂.velocity_interior)
  pressure_interior :=
    (tsupport_add π₁ π₂).trans (union_subset P₁.pressure_interior P₂.pressure_interior)
  divergence_free t x := by
    have h₁ : DifferentiableAt ℝ (fun y : Space ↦ w₁ (t, y)) x :=
      ((P₁.velocity_smooth.comp (contDiff_prodMk_right t)).differentiable (by simp)) x
    have h₂ : DifferentiableAt ℝ (fun y : Space ↦ w₂ (t, y)) x :=
      ((P₂.velocity_smooth.comp (contDiff_prodMk_right t)).differentiable (by simp)) x
    change spatialDivergence (fun z ↦ w₁ z + w₂ z) t x = 0
    rw [MixedPeriodicAssembly.spatialDivergence_add h₁ h₂, P₁.divergence_free t x,
      P₂.divergence_free t x, add_zero]

/-- A constant multiple of a perturbation is a perturbation: `Perturbation (c • w) (c • π)`.

Why it matters: with `zero` and `add` it makes the perturbations a real vector space
(`perturbations`).
Proof idea: a constant factor keeps smoothness and does not enlarge the supports, and the
divergence of `c • w` is `c` times the divergence of `w`. -/
theorem smul (P : Perturbation w π) (c : ℝ) : Perturbation (c • w) (c • π) where
  velocity_smooth := P.velocity_smooth.const_smul c
  pressure_smooth := P.pressure_smooth.const_smul c
  velocity_compact := HasCompactSupport.intro P.velocity_compact.isCompact fun _ hz ↦
    (congrArg (c • ·) (image_eq_zero_of_notMem_tsupport hz)).trans (smul_zero c)
  pressure_compact := HasCompactSupport.intro P.pressure_compact.isCompact fun _ hz ↦
    (congrArg (c • ·) (image_eq_zero_of_notMem_tsupport hz)).trans (smul_zero c)
  velocity_interior := (tsupport_smul_subset_right (fun _ ↦ c) w).trans P.velocity_interior
  pressure_interior := (tsupport_smul_subset_right (fun _ ↦ c) π).trans P.pressure_interior
  divergence_free t x :=
    (NavierStokesR3.TimeCut.spatialDivergence_cut (fun _ ↦ c) w t x).trans
      (by rw [P.divergence_free t x, mul_zero])

end Perturbation

/-- **The perturbations form a real vector space**: the pairs `(w, π)` with `Perturbation w π`
are a submodule of the space of pairs of a velocity field and a pressure field. Membership of
`(w, π)` is `Perturbation w π` by definition. -/
def perturbations : Submodule ℝ (VelocityField × PressureField) where
  carrier := {x | Perturbation x.1 x.2}
  zero_mem' := Perturbation.zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

/-- A linear combination of perturbations is a perturbation: if every `(W i, Q i)` with `i` in a
finite set `s` is a perturbation, then `(∑ aᵢ W i, ∑ aᵢ Q i)` is one, for all real coefficients.

Why it matters: these are the perturbations `∑ aᵢ W i` of the families of
`NavierStokesR3.ProblemStatement.CandidateProperties.exists_force_family`.
Proof idea: the perturbations form a submodule (`perturbations`), which contains the finite
linear combinations of its elements. -/
theorem Perturbation.linearCombination {ι : Type*} (s : Finset ι) {W : ι → VelocityField}
    {Q : ι → PressureField} (h : ∀ i ∈ s, Perturbation (W i) (Q i)) (a : ι → ℝ) :
    Perturbation (∑ i ∈ s, a i • W i) (∑ i ∈ s, a i • Q i) := by
  have hmem : ∑ i ∈ s, a i • ((W i, Q i) : VelocityField × PressureField) ∈ perturbations :=
    perturbations.sum_mem fun i hi ↦ perturbations.smul_mem (a i) (h i hi)
  have h1 : Perturbation (∑ i ∈ s, a i • ((W i, Q i) : VelocityField × PressureField)).1
      (∑ i ∈ s, a i • ((W i, Q i) : VelocityField × PressureField)).2 := hmem
  rwa [Prod.fst_sum, Prod.snd_sum] at h1

/-! ## The residual at viscosity `ν` -/

open NavierStokes.ResidualRegularity (contDiffOn_spatialLaplacian)

/-- The residual at viscosity `ν` of a velocity and a pressure that are smooth on an open set of
space-time is smooth on that set. -/
theorem residual_contDiffOn (ν : ℝ) {s : Set SpaceTime} {u : VelocityField} {p : PressureField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun z ↦ navierStokesResidual ν u p z.1 z.2) s := by
  have heq : (fun z : SpaceTime ↦ navierStokesResidual ν u p z.1 z.2) = fun z ↦
      NavierStokes.ProblemStatement.navierStokesResidual u p z.1 z.2 +
        (1 - ν) • spatialLaplacian u z.1 z.2 := by
    funext z
    simp only [navierStokesResidual, NavierStokes.ProblemStatement.navierStokesResidual]
    module
  rw [heq]
  exact (ResidualRegularity.contDiffOn_residual hs hu hp).add
    ((contDiffOn_spatialLaplacian hs hu).const_smul _)

/-! ## The force of the perturbed fields -/

/-- The force of the perturbed fields `(u + w, p + π)` when `(u, p)` has the force `f` at
viscosity `ν`: `f + (R_ν(u + w, p + π) - R_ν(u, p))`, with `R_ν` the Navier–Stokes residual at
viscosity `ν`. It is defined at every point of space-time. -/
def force (ν : ℝ) (u : VelocityField) (p : PressureField) (f w : VelocityField)
    (π : PressureField) : VelocityField :=
  fun z ↦ f z + (navierStokesResidual ν (fun y ↦ u y + w y) (fun y ↦ p y + π y) z.1 z.2 -
    navierStokesResidual ν u p z.1 z.2)

section Force

variable {ν : ℝ} {u : VelocityField} {p : PressureField} {f w : VelocityField}
  {π : PressureField}

/-- **Outside the supports of the perturbation the force is not changed.** At every point of
space-time outside the closed supports of `w` and `π` the force of the perturbed fields is `f`.
Nothing is assumed on `u`, `p`, `f`.

Why it matters: the rebuilt force differs from `f` only on the supports of the perturbation,
which form a compact set inside `0 < t < 1`. So it is again smooth with compact support in
positive time (`force_contDiff`, `force_support`).
Proof idea: near such a point the perturbed fields are `u` and `p`, and every operator of the
equation depends only on the germs of the fields at the point. -/
theorem force_eq_of_notMem (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    {z : SpaceTime} (hz : z ∉ carrier w π) : force ν u p f w π z = f z := by
  have hw : (fun y ↦ u y + w y) =ᶠ[𝓝 z] u := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (Or.inl h)] with y hy
    simp only [hy, Pi.zero_apply, add_zero]
  have hπ : (fun y ↦ p y + π y) =ᶠ[𝓝 z] p := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (Or.inr h)] with y hy
    simp only [hy, Pi.zero_apply, add_zero]
  simp only [force, PeriodicLocalization.residual_viscosity_congr ν hw hπ, sub_self, add_zero]

/-- Near every point outside the supports of the perturbation the force of the perturbed fields
is `f`. -/
theorem force_eventuallyEq (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    {z : SpaceTime} (hz : z ∉ carrier w π) : force ν u p f w π =ᶠ[𝓝 z] f := by
  filter_upwards [(isClosed_carrier w π).isOpen_compl.mem_nhds hz] with y hy
  exact force_eq_of_notMem ν u p f hy

/-- **The support of the force of the perturbed fields.** The closed support of
`f + (R_ν(u + w, p + π) - R_ν(u, p))` lies in the union of the closed supports of `f`, `w` and
`π`. Nothing is assumed on the fields.

Why it matters: it gives the compact support in positive time of the rebuilt force
(`force_support`).
Proof idea: outside the three supports the force is `f` (`force_eq_of_notMem`), which vanishes
there, and the union of the three supports is closed. -/
theorem tsupport_force_subset (ν : ℝ) (u : VelocityField) (p : PressureField)
    (f w : VelocityField) (π : PressureField) :
    tsupport (force ν u p f w π) ⊆ tsupport f ∪ carrier w π :=
  closure_minimal (fun z hz ↦ by_contra fun hn ↦ hz (by
    rw [mem_union, not_or] at hn
    rw [force_eq_of_notMem ν u p f hn.2]
    exact image_eq_zero_of_notMem_tsupport hn.1))
    ((isClosed_tsupport f).union (isClosed_carrier w π))

/-- **The force of the perturbed fields is smooth.** If `u` and `p` are smooth for `0 ≤ t < 1`
and `f` is smooth, then for every `Perturbation w π` the force
`f + (R_ν(u + w, p + π) - R_ν(u, p))` is smooth on space-time. -/
theorem force_contDiff (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) (hf : ContDiff ℝ ∞ f) (P : Perturbation w π) :
    ContDiff ℝ ∞ (force ν u p f w π) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ carrier w π
  · have hu' : ContDiffOn ℝ ∞ u openSlab := hu.mono openSlab_subset
    have hp' : ContDiffOn ℝ ∞ p openSlab := hp.mono openSlab_subset
    have h1 := residual_contDiffOn ν isOpen_openSlab (hu'.add P.velocity_smooth.contDiffOn)
      (hp'.add P.pressure_smooth.contDiffOn)
    have h2 := residual_contDiffOn ν isOpen_openSlab hu' hp'
    exact hf.contDiffAt.add
      ((h1.sub h2).contDiffAt (isOpen_openSlab.mem_nhds (P.carrier_subset hz)))
  · exact hf.contDiffAt.congr_of_eventuallyEq (force_eventuallyEq ν u p f hz)

/-- **The force of the perturbed fields has compact support in positive time**, if `f` has and
`(w, π)` is a `Perturbation`. -/
theorem force_support (hf : CompactPositiveTimeSupport f) (P : Perturbation w π) :
    CompactPositiveTimeSupport (force ν u p f w π) := by
  have hsub := tsupport_force_subset ν u p f w π
  refine ⟨(hf.1.isCompact.union P.isCompact_carrier).of_isClosed_subset (isClosed_tsupport _)
    hsub, fun z hz ↦ ?_⟩
  rcases hsub hz with h | h
  · exact hf.2 h
  · exact ⟨(P.carrier_subset h).1.1, mem_univ z.2⟩

end Force

/-! ## Energy and speed of the perturbed velocity -/

section Velocity

variable {u w : VelocityField} {π : PressureField}

/-- A velocity that is smooth with uniformly bounded energy for `0 ≤ t < 1`, plus the velocity of
a `Perturbation`, has uniformly bounded energy for `0 ≤ t < 1`. -/
theorem energy_add (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hE : UniformFiniteEnergy (Ico 0 1) u) (P : Perturbation w π) :
    UniformFiniteEnergy (Ico 0 1) (fun z ↦ u z + w z) := by
  have hu' : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) 1 ×ˢ (univ : Set Space)) := hu
  have hneg : ContDiffOn ℝ ∞ (fun z ↦ -w z) (Icc (0 : ℝ) 1 ×ˢ (univ : Set Space)) :=
    P.velocity_smooth.neg.contDiffOn
  have hsupp : ∀ t ∈ Icc (0 : ℝ) 1,
      tsupport (fun x : Space ↦ -w (t, x)) ⊆ Prod.snd '' carrier w π := fun t _ ↦
    tsupport_slice_subset (v := fun z ↦ -w z) P.isCompact_carrier
      (fun _ hz ↦ neg_eq_zero.2 (Perturbation.velocity_eq_zero hz)) t
  have hwE : UniformFiniteEnergy (Ico 0 1) (fun z ↦ -w z) :=
    (NavierStokesR3.CompactComparisonBounds.uniformFiniteEnergy_of_compact_slab hneg
      (P.isCompact_carrier.image continuous_snd) hsupp).mono Ico_subset_Icc_self
  have h := NavierStokesR3.Comparison.uniformFiniteEnergy_sub
    (fun t ht ↦ (hu'.contDiff_prodMk_right ht).continuous.aestronglyMeasurable)
    (fun t _ ↦ (P.velocity_smooth.neg.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable) hE hwE
  simpa only [sub_neg_eq_add] using h

/-- A velocity with unbounded speed as `t ↑ 1`, plus the velocity of a `Perturbation`, has
unbounded speed as `t ↑ 1`: the perturbation vanishes near `t = 1`. -/
theorem speed_add (hu : SpeedUnboundedAtOne u) (P : Perturbation w π) :
    SpeedUnboundedAtOne (fun z ↦ u z + w z) := by
  obtain ⟨T₁, T₂, -, hT₂, hwin⟩ := P.exists_window
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hu M hM (min δ (1 - T₂)) (lt_min hδ (sub_pos.2 hT₂))
  have hδt : 1 - δ < t := lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) 1) hnear
  have hTt : T₂ < t := by
    have h : 1 - (1 - T₂) < t := lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) 1) hnear
    linarith
  have hw0 : w (t, x) = 0 := Perturbation.velocity_eq_zero fun h ↦
    absurd (hwin (t, x) h).2 (not_le.2 hTt)
  refine ⟨t, x, ht, hδt, ?_⟩
  simpa only [hw0, add_zero] using hlarge

end Velocity

end NavierStokes.Family

namespace NavierStokesR3

open ProblemStatement NavierStokes.Family
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient coordinateVector)
open NavierStokes.CylindricalResidual (frame)

variable {ν : ℝ} {u : VelocityField} {p : PressureField} {f : VelocityField} {K : Set Space}
  {w : VelocityField} {π : PressureField}

/-! ## The perturbed flow -/

/-- **A flow of Theorem 1.1 plus a perturbation is a flow of Theorem 1.1.** Let `(u, p)` have the
properties of Theorem 1.1 at viscosity `ν` with force `f` and compact set `K`, and let `(w, π)`
be a `Perturbation`: smooth, with compact support in `0 < t < 1`, `w` divergence free. Then
`(u + w, p + π)` has the properties of Theorem 1.1 at viscosity `ν` with the force
`f + (R_ν(u + w, p + π) - R_ν(u, p))` and the compact set `K` enlarged by the spatial projection
of the supports of `w` and `π`. In particular the speed of `u + w` is unbounded as `t ↑ 1`, with
the same zero datum. The statement holds for every real `ν`; flows with the properties of
Theorem 1.1 are known only for `ν > 0`.

The force changes: it is rebuilt from the perturbed fields. Nothing is said about a
neighbourhood of the force `f`, about the solution when `f` is changed and then held fixed, or
about a changed datum.

Why it matters: the properties of Theorem 1.1 do not single out one flow. Every flow with these
properties can be changed by any such perturbation inside `0 < t < 1` and stays a flow with
these properties, for another force.
Proof idea: the equation holds by the definition of the force. The other properties are checked
one by one. The perturbation is smooth with compact support, divergence free, and vanishes near
`t = 0` and near `t = 1`; so the smoothness, the supports, the zero datum and the divergence
pass to the sum, the energy stays bounded (`Family.energy_add`) and the speed stays unbounded
(`Family.speed_add`). The force is smooth with compact support in positive time
(`Family.force_contDiff`, `Family.force_support`). -/
@[answers perturbation : all]
theorem ProblemStatement.CandidateProperties.perturbed (hc : CandidateProperties ν u p f K)
    (P : Perturbation w π) :
    CandidateProperties ν (fun z ↦ u z + w z) (fun z ↦ p z + π z) (force ν u p f w π)
      (K ∪ Prod.snd '' carrier w π) where
  velocity_smooth := hc.velocity_smooth.add P.velocity_smooth.contDiffOn
  pressure_smooth := hc.pressure_smooth.add P.pressure_smooth.contDiffOn
  support_compact := hc.support_compact.union (P.isCompact_carrier.image continuous_snd)
  velocity_support t ht :=
    (tsupport_add (fun x : Space ↦ u (t, x)) fun x ↦ w (t, x)).trans
      (union_subset_union (hc.velocity_support t ht)
        (tsupport_slice_subset P.isCompact_carrier
          (fun _ hz ↦ Perturbation.velocity_eq_zero hz) t))
  pressure_support t ht :=
    (tsupport_add (fun x : Space ↦ p (t, x)) fun x ↦ π (t, x)).trans
      (union_subset_union (hc.pressure_support t ht)
        (tsupport_slice_subset P.isCompact_carrier
          (fun _ hz ↦ Perturbation.pressure_eq_zero hz) t))
  force_smooth :=
    NavierStokes.Family.force_contDiff hc.velocity_smooth hc.pressure_smooth hc.force_smooth P
  force_support := NavierStokes.Family.force_support hc.force_support P
  zero_initial_velocity x := by
    have hw0 : w (0, x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      lt_irrefl (0 : ℝ) (P.velocity_interior h).1.1
    change u (0, x) + w (0, x) = 0
    rw [hc.zero_initial_velocity, hw0, add_zero]
  divergence_free t ht x := by
    have hu : DifferentiableAt ℝ (fun y : Space ↦ u (t, y)) x :=
      ((ContDiffOn.contDiff_prodMk_right (f := u) (T := Ico (0 : ℝ) 1) hc.velocity_smooth
        ht).differentiable (by simp)) x
    have hw : DifferentiableAt ℝ (fun y : Space ↦ w (t, y)) x :=
      ((P.velocity_smooth.comp (contDiff_prodMk_right t)).differentiable (by simp)) x
    rw [NavierStokes.MixedPeriodicAssembly.spatialDivergence_add hu hw,
      hc.divergence_free t ht x, P.divergence_free t x, add_zero]
  navier_stokes t ht x := by
    change _ = f (t, x) + (navierStokesResidual ν (fun y ↦ u y + w y) (fun y ↦ p y + π y) t x -
      navierStokesResidual ν u p t x)
    rw [hc.navier_stokes t ht x, add_sub_cancel]
  energy_bounded := energy_add hc.velocity_smooth hc.energy_bounded P
  speed_unbounded := speed_add hc.speed_unbounded P

/-! ## Comparison at every positive viscosity -/

/-- **Before time one the velocity of a flow of Theorem 1.1 is determined by its force.** For
`ν > 0`, two flows with the properties of Theorem 1.1 at viscosity `ν` and the same force have the
same velocity at every time `0 ≤ t < 1`. The compact sets may differ. This is the uniqueness in the
strong `H³` class of the proof of Theorem 1.1 (Section 10.4, second paragraph;
`NavierStokesR3.H3Comparison.candidate_unique_on_Icc_h3`) applied to two such flows.

Why it matters: before the singular time a flow of Theorem 1.1 is determined by its force. So
two such flows with different velocities have different forces; `perturbation_unique` rests on
this.
Proof idea: at `t = 0` both velocities vanish. For `0 < t < 1` the second flow is a strong `H³`
solution on `[0, t]` for the same force, from rest, so the uniqueness of the library applies. -/
theorem ProblemStatement.CandidateProperties.velocity_eq (hν : 0 < ν) {u₁ u₂ : VelocityField}
    {p₁ p₂ : PressureField} {K₁ K₂ : Set Space} (h₁ : CandidateProperties ν u₁ p₁ f K₁)
    (h₂ : CandidateProperties ν u₂ p₂ f K₂) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : Space) :
    u₁ (t, x) = u₂ (t, x) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, h₁.zero_initial_velocity, h₂.zero_initial_velocity]
  · exact H3Comparison.candidate_unique_on_Icc_h3 hν h₁ ht.2
      ((H3Comparison.candidateStrongH3Solution h₂).onShorterInterval t ⟨h0, ht.2⟩)
      h₂.zero_initial_velocity t ⟨h0.le, le_rfl⟩ x

/-- A function on `ℝ³` that is differentiable, has zero gradient everywhere and vanishes at one
point vanishes everywhere. -/
private theorem eq_zero_of_pressureGradient_eq_zero {q : PressureField} {t : ℝ}
    (hq : Differentiable ℝ fun y : Space ↦ q (t, y))
    (hgrad : ∀ x : Space, pressureGradient q t x = 0) {x₀ : Space} (h0 : q (t, x₀) = 0)
    (x : Space) : q (t, x) = 0 := by
  have hfd : ∀ y : Space, fderiv ℝ (fun y : Space ↦ q (t, y)) y = 0 := by
    intro y
    have hcoord : ∀ i : Fin 3,
        fderiv ℝ (fun y : Space ↦ q (t, y)) y (coordinateVector i) = 0 := by
      intro i
      have h := congrArg (fun v : Space ↦ v i) (hgrad y)
      fin_cases i <;>
        simpa [pressureGradient, coordinateVector, Fin.sum_univ_three] using h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = ∑ i : Fin 3, v i • coordinateVector i := by
      ext j
      fin_cases j <;> simp [coordinateVector, Fin.sum_univ_three]
    rw [hv, map_sum]
    simp only [map_smul, hcoord, smul_zero, Finset.sum_const_zero,
      _root_.zero_apply]
  exact (is_const_of_fderiv_eq_zero hq hfd x x₀).trans h0

/-- **Before time one the pressure of a flow of Theorem 1.1 is determined by its force.** For
`ν > 0`, two flows with the properties of Theorem 1.1 at viscosity `ν` and the same force have the
same pressure at every time `0 ≤ t < 1`. With `velocity_eq`: the force determines the velocity
and the pressure at the times `0 ≤ t < 1`.

Why it matters: with `velocity_eq` it makes the map from a perturbation to its force injective
(`perturbation_unique`), also for perturbations of the pressure alone.
Proof idea: for `0 < t < 1` the velocities agree near the point
(`CandidateProperties.velocity_eq`), so the equation gives equal pressure gradients, and both
pressures vanish outside a compact set; the time `t = 0` follows by continuity. -/
theorem ProblemStatement.CandidateProperties.pressure_eq (hν : 0 < ν) {u₁ u₂ : VelocityField}
    {p₁ p₂ : PressureField} {K₁ K₂ : Set Space} (h₁ : CandidateProperties ν u₁ p₁ f K₁)
    (h₂ : CandidateProperties ν u₂ p₂ f K₂) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : Space) :
    p₁ (t, x) = p₂ (t, x) := by
  have hopen : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y : Space, p₁ (s, y) = p₂ (s, y) := by
    intro s hs y
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hd₁ : Differentiable ℝ fun y : Space ↦ p₁ (s, y) :=
      (ContDiffOn.contDiff_prodMk_right (f := p₁) (T := Ico (0 : ℝ) 1) h₁.pressure_smooth
        hs').differentiable (by simp)
    have hd₂ : Differentiable ℝ fun y : Space ↦ p₂ (s, y) :=
      (ContDiffOn.contDiff_prodMk_right (f := p₂) (T := Ico (0 : ℝ) 1) h₂.pressure_smooth
        hs').differentiable (by simp)
    -- The velocities agree near the point, so the two pressure gradients agree.
    have hgrad : ∀ y : Space, pressureGradient (fun z ↦ p₁ z - p₂ z) s y = 0 := by
      intro y
      have hu : u₁ =ᶠ[𝓝 ((s, y) : SpaceTime)] u₂ := by
        filter_upwards [isOpen_openSlab.mem_nhds
          (show ((s, y) : SpaceTime) ∈ openSlab from ⟨hs, mem_univ y⟩)] with z hz
        exact h₁.velocity_eq hν h₂ ⟨hz.1.1.le, hz.1.2⟩ z.2
      have hcongr := NavierStokes.PeriodicLocalization.residual_viscosity_congr ν
        (z := ((s, y) : SpaceTime)) hu (EventuallyEq.refl _ p₁)
      have hres : navierStokesResidual ν u₂ p₁ s y = navierStokesResidual ν u₂ p₂ s y :=
        hcongr.symm.trans ((h₁.navier_stokes s hs y).trans (h₂.navier_stokes s hs y).symm)
      simp only [navierStokesResidual, add_right_inj] at hres
      have hadd := NavierStokes.ResidualCalculus.pressureGradient_add p₂ (fun z ↦ p₁ z - p₂ z) s y
        (hd₂ y) ((hd₁ y).sub (hd₂ y))
      rw [show (fun z : SpaceTime ↦ p₂ z + (fun z ↦ p₁ z - p₂ z) z) = p₁ from
        funext fun z ↦ add_sub_cancel _ _, hres] at hadd
      exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
    -- The difference is constant in space and vanishes outside the two compact sets.
    obtain ⟨R, hR⟩ := (h₁.support_compact.union h₂.support_compact).isBounded.exists_norm_le
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Space, R < ‖x₀‖ := by
      refine ⟨(R + 1) • coordinateVector 0, ?_⟩
      have hnorm : ‖coordinateVector 0‖ = 1 := by simp [coordinateVector]
      rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs]
      exact (lt_add_one R).trans_le (le_abs_self _)
    have h0₁ : p₁ (s, x₀) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y : Space ↦ p₁ (s, y)) fun h ↦
        absurd (hR x₀ (Or.inl (h₁.pressure_support s hs' h))) (not_le.2 hx₀)
    have h0₂ : p₂ (s, x₀) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y : Space ↦ p₂ (s, y)) fun h ↦
        absurd (hR x₀ (Or.inr (h₂.pressure_support s hs' h))) (not_le.2 hx₀)
    exact sub_eq_zero.1 (eq_zero_of_pressureGradient_eq_zero (q := fun z ↦ p₁ z - p₂ z)
      (hd₁.sub hd₂) hgrad (by rw [h0₁, h0₂, sub_zero]) y)
  have hcont (q : PressureField) (hq : ContDiffOn ℝ ∞ q preSingularDomain) :
      ContinuousOn (fun s : ℝ ↦ q (s, x)) (Ico 0 1) :=
    hq.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, mem_univ x⟩
  exact Set.EqOn.of_subset_closure (fun s hs ↦ hopen s hs x) (hcont p₁ h₁.pressure_smooth)
    (hcont p₂ h₂.pressure_smooth) Ioo_subset_Ico_self
    (by rw [closure_Ioo zero_ne_one]; exact Ico_subset_Icc_self) ht

/-! ## The family of forces -/

/-- **Different perturbations need different forces.** Let `ν > 0` and let `(u, p)` have the
properties of Theorem 1.1 at viscosity `ν` with force `f`. If two perturbations `(w₁, π₁)` and
`(w₂, π₂)` have the same force `Family.force ν u p f`, then `w₁ = w₂` and `π₁ = π₂`. So
`(w, π) ↦ Family.force ν u p f w π` is injective on perturbations.

Why it matters: different perturbations of one flow never share a force, so the perturbed flows
of `perturbed` have pairwise different forces.
Proof idea: the two perturbed flows have the same force, so they agree at the times `0 ≤ t < 1`
(`CandidateProperties.velocity_eq`, `CandidateProperties.pressure_eq`), and the perturbations
vanish at the other times. -/
theorem ProblemStatement.CandidateProperties.perturbation_unique
    (hc : CandidateProperties ν u p f K) (hν : 0 < ν) {w₁ w₂ : VelocityField}
    {π₁ π₂ : PressureField} (P₁ : Perturbation w₁ π₁) (P₂ : Perturbation w₂ π₂)
    (hforce : force ν u p f w₁ π₁ = force ν u p f w₂ π₂) : w₁ = w₂ ∧ π₁ = π₂ := by
  have h₂ := hc.perturbed P₂
  rw [← hforce] at h₂
  constructor
  · funext z
    by_cases ht : z.1 ∈ Ico (0 : ℝ) 1
    · exact add_left_cancel ((hc.perturbed P₁).velocity_eq hν h₂ ht z.2)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦
          ht ⟨(P₁.velocity_interior h).1.1.le, (P₁.velocity_interior h).1.2⟩,
        image_eq_zero_of_notMem_tsupport fun h ↦
          ht ⟨(P₂.velocity_interior h).1.1.le, (P₂.velocity_interior h).1.2⟩]
  · funext z
    by_cases ht : z.1 ∈ Ico (0 : ℝ) 1
    · exact add_left_cancel ((hc.perturbed P₁).pressure_eq hν h₂ ht z.2)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦
          ht ⟨(P₁.pressure_interior h).1.1.le, (P₁.pressure_interior h).1.2⟩,
        image_eq_zero_of_notMem_tsupport fun h ↦
          ht ⟨(P₂.pressure_interior h).1.1.le, (P₂.pressure_interior h).1.2⟩]

/-- **Independent perturbations have different forces.** Let `ν > 0`, let `(u, p)` have the
properties of Theorem 1.1 at viscosity `ν` with force `f`, and let `(W i, Q i)` be finitely many
perturbations whose velocities `W i` are linearly independent. Then the force of the
perturbation `(∑ aᵢ W i, ∑ aᵢ Q i)` determines the coefficients `a`.

Why it matters: it turns the linear independence of the perturbation velocities into the
injectivity of the map from the coefficients to the forces. `exists_force_family` uses it.
Proof idea: by `perturbation_unique` two linear combinations with the same force have the same
velocity, and the velocities `W i` are linearly independent. -/
theorem ProblemStatement.CandidateProperties.force_injective
    (hc : CandidateProperties ν u p f K) (hν : 0 < ν) {ι : Type*} [Fintype ι]
    {W : ι → VelocityField} {Q : ι → PressureField} (hW : ∀ i, Perturbation (W i) (Q i))
    (hind : LinearIndependent ℝ W) :
    Function.Injective fun a : ι → ℝ ↦ force ν u p f (∑ i, a i • W i) (∑ i, a i • Q i) := by
  intro a b h
  have hw := (hc.perturbation_unique hν
    (Perturbation.linearCombination Finset.univ (fun i _ ↦ hW i) a)
    (Perturbation.linearCombination Finset.univ (fun i _ ↦ hW i) b) h).1
  have hsub : ∑ i, (a i - b i) • W i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hw, sub_self]
  funext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind (fun i ↦ a i - b i) hsub i)

/-! ## Perturbations that are not zero, in any number -/

/-- **A time bump of the flow is a perturbation.** For a flow `(u, p)` with the properties of
Theorem 1.1 and a smooth bump `c` in time, centred at `s` with outer radius `ρ`, `0 < s - ρ` and
`s + ρ < 1`, the field `c(t) u(t, x)` with zero pressure is a `Perturbation`. -/
theorem ProblemStatement.CandidateProperties.cut_perturbation
    (hc : CandidateProperties ν u p f K) {s : ℝ} (c : ContDiffBump s) (h0 : 0 < s - c.rOut)
    (h1 : s + c.rOut < 1) : Perturbation (TimeCut.cut (c : ℝ → ℝ) u) 0 := by
  have hpos : 0 < c.rOut := c.rOut_pos
  -- the bump vanishes outside the open interval `(s - ρ, s + ρ)`
  have hc0 : ∀ t : ℝ, (t ≤ s - c.rOut ∨ s + c.rOut ≤ t) → c t = 0 := by
    intro t ht
    apply c.zero_of_le_dist
    rw [Real.dist_eq]
    rcases ht with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  -- the product is smooth on space-time, because the bump vanishes near the times `0` and `1`
  have hw : ContDiff ℝ ∞ (TimeCut.cut (c : ℝ → ℝ) u) :=
    TimeCut.cut_contDiff c.contDiff h0 h1 (fun t ht ↦ hc0 t (Or.inl ht))
      (fun t ht ↦ hc0 t (Or.inr ht)) (hc.velocity_smooth.mono openSlab_subset)
  -- the product vanishes outside the compact set `[s - ρ, s + ρ] × K`
  have hS : IsCompact (Icc (s - c.rOut) (s + c.rOut) ×ˢ K) :=
    isCompact_Icc.prod hc.support_compact
  have hzero : ∀ z : SpaceTime, z ∉ Icc (s - c.rOut) (s + c.rOut) ×ˢ K →
      TimeCut.cut (c : ℝ → ℝ) u z = 0 := by
    rintro ⟨t, x⟩ hz
    by_cases ht : t ∈ Icc (s - c.rOut) (s + c.rOut)
    · have hx : x ∉ K := fun hx ↦ hz ⟨ht, hx⟩
      have hux : u (t, x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y : Space ↦ u (t, y))
        fun h ↦ hx (hc.velocity_support t ⟨by linarith [ht.1], by linarith [ht.2]⟩ h)
      simp only [TimeCut.cut, hux, smul_zero]
    · refine TimeCut.cut_eq_zero (hc0 t ?_)
      rcases le_or_gt t (s - c.rOut) with h | h
      · exact Or.inl h
      · exact Or.inr (le_of_lt (lt_of_not_ge fun h' ↦ ht ⟨h.le, h'⟩))
  have hsub : tsupport (TimeCut.cut (c : ℝ → ℝ) u) ⊆ Icc (s - c.rOut) (s + c.rOut) ×ˢ K :=
    closure_minimal (fun z hz ↦ by_contra fun hn ↦ hz (hzero z hn)) hS.isClosed
  -- the clauses of `Perturbation`; the divergence is `c(t)` times the divergence of `u`
  refine ⟨hw, contDiff_zero_fun, HasCompactSupport.intro hS hzero, HasCompactSupport.zero,
    fun z hz ↦ ⟨⟨by linarith [(hsub hz).1.1], by linarith [(hsub hz).1.2]⟩, mem_univ z.2⟩,
    by rw [tsupport_zero]; exact empty_subset _, fun t x ↦ ?_⟩
  rw [TimeCut.spatialDivergence_cut]
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · rw [hc.divergence_free t ht x, mul_zero]
  · rw [hc0 t ?_, zero_mul]
    rcases lt_or_ge t 0 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [not_lt.1 fun h' ↦ ht ⟨h, h'⟩])

/-- For a flow `(u, p)` with the properties of Theorem 1.1 and every `n`, the fields `cᵢ(t) u`,
for `n` bumps `cᵢ` in time that are nonzero on disjoint intervals around times at which `u` is
not zero at one point of space, are `n` perturbations with zero pressure and linearly
independent velocities. -/
private theorem exists_independent_of_candidate
    (hc : CandidateProperties ν u p f K) (n : ℕ) :
    ∃ W : Fin n → VelocityField, (∀ i, Perturbation (W i) 0) ∧ LinearIndependent ℝ W := by
  -- a point `(t₀, x₀)` before the singular time at which the velocity is not zero
  obtain ⟨t₀, x₀, ht₀, -, hlarge⟩ := hc.speed_unbounded 1 one_pos 1 one_pos
  have hu0 : u (t₀, x₀) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hlarge
    exact absurd hlarge (by norm_num)
  have hcont : ContinuousAt (fun t : ℝ ↦ u (t, x₀)) t₀ :=
    ContinuousAt.comp (f := fun t : ℝ ↦ ((t, x₀) : SpaceTime)) (g := u)
      (NavierStokes.ProblemStatement.smooth_at_interior hc.velocity_smooth ht₀ x₀).continuousAt
      (continuousAt_id.prodMk continuousAt_const)
  -- by continuity in time the velocity at `x₀` is not zero at the times within `ρ` of `t₀`
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.eventually_ne hu0).and (Ioo_mem_nhds ht₀.1 ht₀.2))
  -- The centres `t₀ + δ i` and the radius `δ / 2`, with `δ (n + 1) = ρ / 2`.
  obtain ⟨δ, hδ0, hδn⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * n + δ = ρ / 2 :=
    ⟨ρ / (2 * (n + 1)), by positivity, by field_simp⟩
  have hi : ∀ i : Fin n, δ * (i : ℝ) + δ ≤ δ * n := fun i ↦ by
    have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    nlinarith
  have hnear : ∀ (i : Fin n) (s : ℝ), |s - (t₀ + δ * (i : ℝ))| ≤ δ / 2 → dist s t₀ < ρ := by
    intro i s hs
    have h2 := abs_le.1 hs
    have h3 : 0 ≤ δ * (i : ℝ) := by positivity
    have h4 := hi i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- two different centres are at least `δ` apart
  have hsep : ∀ j k : Fin n, j ≠ k →
      δ ≤ dist (t₀ + δ * (k : ℝ)) (t₀ + δ * (j : ℝ)) := by
    intro j k hjk
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
      have hne : ((k : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 :=
        sub_ne_zero.2 (by exact_mod_cast fun h : (k : ℕ) = (j : ℕ) ↦ hjk (Fin.ext h.symm))
      exact_mod_cast Int.one_le_abs hne
    rw [Real.dist_eq, show t₀ + δ * (k : ℝ) - (t₀ + δ * (j : ℝ)) = δ * ((k : ℝ) - (j : ℝ)) by
      ring, abs_mul, abs_of_pos hδ0]
    exact le_mul_of_one_le_right hδ0.le h1
  -- the bumps: equal to one near the centre and zero at distance `δ / 2` or more from it
  let c : ∀ i : Fin n, ContDiffBump (t₀ + δ * (i : ℝ)) := fun i ↦
    ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hin : ∀ (i : Fin n) (s : ℝ), |s - (t₀ + δ * (i : ℝ))| ≤ δ / 2 →
      u (s, x₀) ≠ 0 ∧ s ∈ Ioo (0 : ℝ) 1 := fun i s hs ↦ hball (hnear i s hs)
  have hleft : ∀ i : Fin n, |t₀ + δ * (i : ℝ) - δ / 2 - (t₀ + δ * (i : ℝ))| ≤ δ / 2 := fun i ↦ by
    rw [show t₀ + δ * (i : ℝ) - δ / 2 - (t₀ + δ * (i : ℝ)) = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ0)]
  have hright : ∀ i : Fin n, |t₀ + δ * (i : ℝ) + δ / 2 - (t₀ + δ * (i : ℝ))| ≤ δ / 2 := fun i ↦ by
    rw [show t₀ + δ * (i : ℝ) + δ / 2 - (t₀ + δ * (i : ℝ)) = δ / 2 by ring,
      abs_of_pos (half_pos hδ0)]
  have hmid : ∀ i : Fin n, |t₀ + δ * (i : ℝ) - (t₀ + δ * (i : ℝ))| ≤ δ / 2 := fun i ↦ by
    rw [sub_self, abs_zero]
    exact (half_pos hδ0).le
  -- the fields `cᵢ(t) u` are perturbations; at the centre of the bump `k` and the point `x₀` a
  -- linear combination that vanishes reduces to `a k • u = 0` with `u ≠ 0`
  refine ⟨fun i ↦ TimeCut.cut (c i : ℝ → ℝ) u, fun i ↦ hc.cut_perturbation (c i)
    (hin i _ (hleft i)).2.1 (hin i _ (hright i)).2.2,
    Fintype.linearIndependent_iff.2 fun a ha k ↦ ?_⟩
  have hk := congrFun ha (t₀ + δ * (k : ℝ), x₀)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hk
  have hsum : ∑ i, a i • TimeCut.cut (c i : ℝ → ℝ) u (t₀ + δ * (k : ℝ), x₀) =
      a k • u (t₀ + δ * (k : ℝ), x₀) := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ?_) fun h ↦ absurd (Finset.mem_univ k) h]
    · have h1 : c k (t₀ + δ * (k : ℝ)) = 1 :=
        (c k).one_of_mem_closedBall (Metric.mem_closedBall_self (c k).rIn_pos.le)
      simp only [TimeCut.cut, h1, one_smul]
    · have h0 : c j (t₀ + δ * (k : ℝ)) = 0 :=
        (c j).zero_of_le_dist ((half_le_self hδ0.le).trans (hsep j k hjk))
      simp only [TimeCut.cut, h0, zero_smul, smul_zero]
  rw [hsum] at hk
  exact (smul_eq_zero.1 hk).resolve_right (hin k _ (hmid k)).1

/-- **Linearly independent perturbations, in any number.** For every `n` there are `n`
perturbations `W 0, …, W (n - 1)`, with zero pressure, whose velocities are linearly independent
over the real numbers. So the space `Family.perturbations` has infinite dimension.

Why it matters: the perturbations of `perturbed` are many, so the families of
`exists_force_family` have every finite dimension.
Proof idea: take `cᵢ(t) u` for a flow `u` of Theorem 1.1 at viscosity one
(`breakdown_refined`) and `n` bumps `cᵢ` in time that are nonzero on disjoint intervals, at
times at which `u` is not zero at one point of space. The statement does not record this
form. -/
theorem _root_.NavierStokes.Family.exists_independent_perturbations (n : ℕ) :
    ∃ W : Fin n → VelocityField, (∀ i, Perturbation (W i) 0) ∧ LinearIndependent ℝ W := by
  obtain ⟨u, p, f, K, hc, -, -⟩ := breakdown_refined 1 one_pos
  exact exists_independent_of_candidate hc n

/-- **An `n`-dimensional family of flows of Theorem 1.1 with different forces, for every `n`.**
Let `ν > 0` and let `(u, p)` have the properties of Theorem 1.1 at viscosity `ν` with force `f`.
Then for every `n` there are velocity perturbations `W 0, …, W (n - 1)`, linearly independent
over the real numbers, each a `Perturbation` with zero pressure, such that for every
`a ∈ ℝⁿ`:

* the velocity `u + ∑ aᵢ W i` with the pressure `p` has the properties of Theorem 1.1 at
  viscosity `ν`, for the force `g a = Family.force ν u p f (∑ aᵢ W i) 0` and some compact set;
* there is no global smooth solution of uniformly bounded energy for `g a` from rest;

and the map `a ↦ g a` is injective. The velocities `u + ∑ aᵢ W i` differ from `u` only in a
compact set of `0 < t < 1`, and the forces are rebuilt from them: no neighbourhood result is
proved, and nothing is said about how close `g a` is to `f`.

Why it matters: through every flow with the properties of Theorem 1.1 at a positive viscosity
there are affine families of such flows of every finite dimension, with pairwise different
forces, and none of these forces has a global smooth solution of bounded energy from rest. The
family is a family of flows; it covers no neighbourhood of the force.
Proof idea: take the perturbations of `Family.exists_independent_perturbations`. Every linear
combination of them is a perturbation, so `perturbed` gives the flow and `no_global_solution`
excludes a global solution. `force_injective` gives the injectivity. -/
@[answers perturbation : all]
theorem ProblemStatement.CandidateProperties.exists_force_family
    (hc : CandidateProperties ν u p f K) (hν : 0 < ν) (n : ℕ) :
    ∃ W : Fin n → VelocityField, LinearIndependent ℝ W ∧ (∀ i, Perturbation (W i) 0) ∧
      (∀ a : Fin n → ℝ, ∃ K' : Set Space,
        CandidateProperties ν (u + ∑ i, a i • W i) p (force ν u p f (∑ i, a i • W i) 0) K' ∧
        ¬ Nonempty (GlobalFiniteEnergySolution ν (force ν u p f (∑ i, a i • W i) 0))) ∧
      Function.Injective fun a : Fin n → ℝ ↦ force ν u p f (∑ i, a i • W i) 0 := by
  obtain ⟨W, hW, hind⟩ := NavierStokes.Family.exists_independent_perturbations n
  have hP : ∀ a : Fin n → ℝ, Perturbation (∑ i, a i • W i) 0 := fun a ↦ by
    have h := Perturbation.linearCombination Finset.univ (fun i _ ↦ hW i) a
    simpa only [smul_zero, Finset.sum_const_zero] using h
  refine ⟨W, hind, hW, fun a ↦ ?_, fun a b h ↦ ?_⟩
  · have h := hc.perturbed (hP a)
    rw [show (fun z : SpaceTime ↦ p z + (0 : PressureField) z) = p from
      funext fun z ↦ add_zero (p z)] at h
    exact ⟨_, h, h.no_global_solution hν⟩
  · apply hc.force_injective hν hW hind
    simpa only [smul_zero, Finset.sum_const_zero] using h

end NavierStokesR3
