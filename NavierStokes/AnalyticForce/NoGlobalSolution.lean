/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.AnalyticForce.Average
import NavierStokes.AnalyticForce.Uniqueness
import NavierStokes.Relax.Gap
import Questions.NavierStokes

/-!
# Uniqueness before the singular time and no global solution, without compact support

## Motivation

Does the second half of Theorem 1.1, that the force of the blowup has no global smooth solution
of uniformly bounded energy from rest, hold for a blowup with no support condition in space
(question `force`, Hou's second question, "Where does the blowup need the force, and can the
force be removed?", thought experiment `relax`, option "no compact support of velocity and
pressure"; it is needed for question `analytic`, Hou's third question, thought experiment
`analytic-force`)? Theorem 1.1 has two halves: fields with the properties
`CandidateProperties ν u p f K`, and the statement that the equations with the force `f` have
no global smooth solution of uniformly bounded energy from rest
(`NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f` is empty). The second half is
proved in the library for a velocity with compact support in space. This file proves it, for
`ν > 0`, for flows from rest of the class `NavierStokesR3.SmoothBlowup`, which has no support
condition, under a bound for the spatial gradient before the singular time, and for the flows
from rest of that class whose velocity differs from the velocity of a flow of Theorem 1.1 by a
smooth field with bounded derivatives.

## The idea

The proof is the proof of Theorem 1.1 in Section 10.4 of the paper. A smooth solution of
uniformly bounded energy with the same force and the same initial velocity agrees with the flow
before the singular time, by the comparison without compact support. A global solution is
continuous on the closed time interval up to the singular time, and the flow has no such
extension. In Lean the two steps are `NavierStokes.AnalyticForce.uniqueness_on_Icc` and
`NavierStokesR3.SmoothBlowup.not_continuousOn`.

For a velocity `u'` that differs from the velocity `u` of a flow of Theorem 1.1 by a smooth
field with bounded derivatives, the bound for the gradient holds on `[0, T] × ℝ³` for
`0 < T < 1`: the gradient of `u` is bounded there by smoothness and compact support, and the
full derivative of `u' - u` is bounded on space-time.

## Main results

* **all** `NavierStokes.AnalyticForce.velocity_eq_of_smoothBlowup`: for `ν > 0`, the velocity of
  a flow `(u, p)` of the class `SmoothBlowup ν T` with force `f` and a bounded spatial gradient
  on `[0, S] × ℝ³` for every `0 < S < T` is the velocity of every smooth solution of uniformly
  bounded energy with the force `f` and the same initial velocity, on every time interval
  `[0, T')` with `T' ≤ T`. The pressures are not compared.
* **all** `NavierStokes.AnalyticForce.no_global_solution_of_smoothBlowup`: if moreover the flow
  starts from rest, `GlobalFiniteEnergySolution ν f` is empty.
* **all** `NavierStokes.AnalyticForce.exists_gradient_bound_of_sub`: every velocity that differs
  from the velocity of a flow of Theorem 1.1 by a smooth field with bounded derivatives has a
  bounded spatial gradient on `[0, T] × ℝ³` for `0 < T < 1`.
* **all** `NavierStokes.AnalyticForce.no_global_solution_of_boundedSmooth_sub`: for `ν > 0`,
  every flow of Theorem 1.1 at viscosity `ν` and every flow `(u', p')` of the class
  `SmoothBlowup ν 1` from rest with force `f'` such that `u' - u` is smooth with bounded
  derivatives: `GlobalFiniteEnergySolution ν f'` is empty.

## Relations

* Uses, of this folder: `uniqueness_on_Icc` of `NavierStokes.AnalyticForce.Uniqueness` and
  `BoundedSmooth` of `NavierStokes.AnalyticForce.Average`.
* Uses, of the older library: the class `NavierStokesR3.SmoothBlowup` and
  `NavierStokesR3.SmoothBlowup.not_continuousOn` of `NavierStokes.Relax.Gap`;
  `NavierStokesR3.CompactComparisonBounds.exists_gradient_bound`;
  `NavierStokesR3.ProblemStatement.CandidateProperties` and
  `NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution`;
  `NavierStokes.ResidualCalculus.spatialDerivative_add` and
  `NavierStokes.ResidualStability.space_fderiv_eq_full`.
* Relation to the second half of Theorem 1.1 in the library: there the velocity has compact
  support in space. `no_global_solution_of_smoothBlowup` asks in its place a flow of the class
  `SmoothBlowup ν T` from rest, `ν > 0`, and a bound for the spatial gradient on `[0, S] × ℝ³`
  for every `0 < S < T`. The link is checked in Lean: the module
  `NavierStokes.AnalyticForce.Relations` proves the statement of
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` (no global solution
  for the force of a flow of Theorem 1.1, at every `ν > 0`) again, with `recovers`, from
  `no_global_solution_of_smoothBlowup`.
* Used by `NavierStokes.AnalyticForce.Theorem`: `AnalyticCompanion.velocity_eq` uses
  `velocity_eq_of_smoothBlowup` and `exists_gradient_bound_of_sub`, and
  `AnalyticCompanion.no_global_solution` uses `no_global_solution_of_boundedSmooth_sub`. The
  companion flows of `NavierStokes.AnalyticForce.Companion` are of the kind of the last result.

## What stays open

Nothing is said about another force, about the same force at another viscosity, about solutions
with another initial velocity, or about solutions without a uniform energy bound. The class
`SmoothBlowup` does not contain the bound for the gradient; it is a separate hypothesis of the
first two results. The pressures are not compared. The results are for `ν > 0`, and the
comparison uses the bound for the velocity and the bound for the spatial gradient of the flow
before the singular time.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.5 and the proof of Theorem 1.1 in Section 10.4, third paragraph.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space VelocityField PressureField spatialDerivative
  spatialDivergence)
open NavierStokes.PeriodicUniqueness (slab)
open NavierStokes.ResidualStability (spaceRestriction space_fderiv_eq_full)
open NavierStokesR3 (SmoothBlowup)
open NavierStokesR3.ProblemStatement (CandidateProperties GlobalFiniteEnergySolution
  futureDomain navierStokesResidual UniformFiniteEnergy)

variable {ν : ℝ} {u f : VelocityField} {p : PressureField}

/-- **A blowup of bounded energy with bounded gradient is the only solution before its singular
time.** Let `ν > 0` and let `(u, p)` be a flow of the class `SmoothBlowup ν T` with force `f` (no
support condition) whose spatial gradient is bounded on `[0, S] × ℝ³` for every `0 < S < T`. Let
`T' ≤ T` and let `(v, q)` be smooth on `[0, T') × ℝ³`, with `v` divergence free and of uniformly
bounded energy on `[0, T')`, such that the equations at viscosity `ν` with the force `f` hold for
`0 < t < T'` and `v = u` at time zero. Then `v = u` on `[0, T') × ℝ³`. Nothing is asked of the
supports of `v` and `q` or of their decay beyond the energy bound, and the pressures are not
compared. The unboundedness of the speed of `u` near `T` is not used.

Why it matters: the force and the initial velocity determine the velocity before the singular
time among the solutions of uniformly bounded energy, with no support condition on the flow.

Proof idea: for `0 < t < T'` the flow `u` is bounded with bounded gradient on `[0, t] × ℝ³`, so
`uniqueness_on_Icc` applies on `[0, t]`. -/
@[answers force analytic : all]
theorem velocity_eq_of_smoothBlowup {T T' : ℝ} (hν : 0 < ν) (h : SmoothBlowup ν T u p f)
    (hgrad : ∀ S ∈ Ioo (0 : ℝ) T, ∃ G : ℝ, ∀ t ∈ Icc (0 : ℝ) S, ∀ x : Space,
      ‖spatialDerivative u t x‖ ≤ G)
    (hT' : T' ≤ T) {v : VelocityField} {q : PressureField}
    (hv : ContDiffOn ℝ ∞ v (Ico (0 : ℝ) T' ×ˢ (univ : Set Space)))
    (hq : ContDiffOn ℝ ∞ q (Ico (0 : ℝ) T' ×ˢ (univ : Set Space)))
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T', ∀ x : Space, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T', ∀ x : Space, navierStokesResidual ν v q t x = f (t, x))
    (hev : UniformFiniteEnergy (Ico (0 : ℝ) T') v)
    (hzero : ∀ x : Space, v (0, x) = u (0, x)) :
    ∀ t ∈ Ico (0 : ℝ) T', ∀ x : Space, v (t, x) = u (t, x) := by
  intro t ht x
  -- at time zero the velocities agree by hypothesis; then let `0 < t < T'`
  rcases ht.1.eq_or_lt with rfl | hpos
  · exact hzero x
  have htT : t < T := ht.2.trans_le hT'
  -- on `[0, t] × ℝ³` the flow `u` is bounded with bounded gradient
  obtain ⟨B, hB⟩ := h.speed_bounded t htT
  obtain ⟨G, hG⟩ := hgrad t ⟨hpos, htT⟩
  have hsub : slab 0 t ⊆ Ico (0 : ℝ) T ×ˢ (univ : Set Space) :=
    fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt htT⟩, hz.2⟩
  have hsub' : slab 0 t ⊆ Ico (0 : ℝ) T' ×ˢ (univ : Set Space) :=
    fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt ht.2⟩, hz.2⟩
  exact (uniqueness_on_Icc hν hpos (h.velocity_smooth.mono hsub) (hv.mono hsub')
    (h.pressure_smooth.mono hsub) (hq.mono hsub')
    (h.energy_bounded.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt htT⟩) hB hG
    (hev.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
    (fun s hs y ↦ h.divergence_free s ⟨hs.1.le, hs.2.trans htT⟩ y)
    (fun s hs y ↦ hdv s ⟨hs.1, hs.2.trans ht.2⟩ y)
    (fun s hs y ↦ (h.navier_stokes s ⟨hs.1, hs.2.trans htT⟩ y).trans
      (hNS s ⟨hs.1, hs.2.trans ht.2⟩ y).symm)
    (fun y ↦ (hzero y).symm) t ⟨hpos.le, le_rfl⟩ x).symm

/-- **No global solution for the force of a blowup of bounded energy with bounded gradient.**
Let `ν > 0` and let `(u, p)` be a flow of the class `SmoothBlowup ν T` with force `f` (no support
condition), with `u = 0` at time zero, whose spatial gradient is bounded on `[0, S] × ℝ³` for
every `0 < S < T`. Then the equations at viscosity `ν` with the force `f` have no global smooth
solution of uniformly bounded energy from rest.

Why it matters: this is the second half of Theorem 1.1 for a blowup with no support condition.

Proof idea: such a solution would agree with `u` before the time `T`
(`velocity_eq_of_smoothBlowup`) and be continuous on `[0, T] × ℝ³`, and `u` has no such
extension (`NavierStokesR3.SmoothBlowup.not_continuousOn`). -/
@[answers force analytic : all]
theorem no_global_solution_of_smoothBlowup {T : ℝ} (hν : 0 < ν) (h : SmoothBlowup ν T u p f)
    (hzero : ∀ x : Space, u (0, x) = 0)
    (hgrad : ∀ S ∈ Ioo (0 : ℝ) T, ∃ G : ℝ, ∀ t ∈ Icc (0 : ℝ) S, ∀ x : Space,
      ‖spatialDerivative u t x‖ ≤ G) :
    ¬ Nonempty (GlobalFiniteEnergySolution ν f) := by
  rintro ⟨v⟩
  have hsub : Ico (0 : ℝ) T ×ˢ (univ : Set Space) ⊆ futureDomain := fun z hz ↦ ⟨hz.1.1, hz.2⟩
  refine h.not_continuousOn ⟨v.velocity,
    v.velocity_smooth.continuousOn.mono fun z hz ↦ ⟨hz.1.1, hz.2⟩, fun t ht x ↦ ?_⟩
  exact velocity_eq_of_smoothBlowup hν h hgrad le_rfl (v.velocity_smooth.mono hsub)
    (v.pressure_smooth.mono hsub) (fun s hs y ↦ v.divergence_free s hs.1.le y)
    (fun s hs y ↦ v.navier_stokes s hs.1 y) (v.energy_bounded.mono fun s hs ↦ hs.1)
    (fun y ↦ (v.zero_initial_velocity y).trans (hzero y).symm) t ⟨ht.1.le, ht.2⟩ x

variable {K : Set Space} {u' f' : VelocityField} {p' : PressureField}

/-- A velocity `u'` that differs from the velocity `u` of a flow `(u, p, f, K)` with the
properties of Theorem 1.1 by a smooth field with bounded derivatives has a bounded spatial
gradient on `[0, T] × ℝ³` for `0 < T < 1`: the gradient of `u` is bounded there by smoothness and
compact support, and the full derivative of `u' - u` is bounded on space-time.

Why it matters: it gives the companion of a flow of Theorem 1.1 the gradient bound that the
comparison without compact support asks of the reference flow.
Proof idea: the gradient of a sum is the sum of the gradients, and each term is bounded. -/
theorem exists_gradient_bound_of_sub (h : CandidateProperties ν u p f K)
    (hd : BoundedSmooth fun z ↦ u' z - u z) {T : ℝ} (hT0 : 0 < T) (hT : T < 1) :
    ∃ G : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, ‖spatialDerivative u' t x‖ ≤ G := by
  -- a bound `C` for the full derivative of `u' - u` on space-time
  obtain ⟨C, hC⟩ := hd.fderiv.exists_norm_le
  have hsub : slab 0 T ⊆ Ico (0 : ℝ) 1 ×ˢ (univ : Set Space) :=
    fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩
  -- a bound `G` for the gradient of `u` on `[0, T] × ℝ³`, by compact support
  obtain ⟨G, -, hG⟩ := NavierStokesR3.CompactComparisonBounds.exists_gradient_bound hT0
    (h.velocity_smooth.mono hsub) h.support_compact
    (fun t ht ↦ h.velocity_support t ⟨ht.1, ht.2.trans_lt hT⟩)
  refine ⟨G + C, fun t ht x ↦ ?_⟩
  have hslice : DifferentiableAt ℝ (fun y : Space ↦ u (t, y)) x :=
    ((h.velocity_smooth.contDiff_prodMk_right ⟨ht.1, ht.2.trans_lt hT⟩).differentiable
      (by simp)) x
  have hdd : DifferentiableAt ℝ (fun z ↦ u' z - u z) (t, x) :=
    hd.contDiff.differentiable (by simp) _
  have hdslice : DifferentiableAt ℝ (fun y : Space ↦ u' (t, y) - u (t, y)) x :=
    hdd.comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  -- the gradient of `u'` is the gradient of `u` plus the gradient of `u' - u`
  have hadd : spatialDerivative u' t x =
      spatialDerivative u t x + spatialDerivative (fun z ↦ u' z - u z) t x := by
    have h1 := ResidualCalculus.spatialDerivative_add u (fun z ↦ u' z - u z) t x hslice hdslice
    have h2 : (fun z ↦ u z + (u' z - u z)) = u' := funext fun z ↦ by abel
    simpa only [h2] using h1
  -- the gradient in space is the restriction of the full derivative, so it is at most `C`
  have hcorr : ‖spatialDerivative (fun z ↦ u' z - u z) t x‖ ≤ C := by
    have h1 : spatialDerivative (fun z ↦ u' z - u z) t x =
        spaceRestriction Space (fderiv ℝ (fun z ↦ u' z - u z) (t, x)) :=
      space_fderiv_eq_full hdd
    rw [h1]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC (t, x))) fun y ↦ ?_
    have h2 : ‖fderiv ℝ (fun z ↦ u' z - u z) (t, x) ((0 : ℝ), y)‖ ≤
        ‖fderiv ℝ (fun z ↦ u' z - u z) (t, x)‖ * ‖((0 : ℝ), y)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h3 : ‖((0 : ℝ), y)‖ = ‖y‖ := by simp [Prod.norm_def]
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (hC (t, x)) (norm_nonneg y))
  rw [hadd]
  exact (norm_add_le _ _).trans (add_le_add (hG t ht x) hcorr)

/-- **No global solution for the force of a blowup close to a flow of Theorem 1.1.** Let `ν > 0`,
let `(u, p, f, K)` have the properties of Theorem 1.1 at viscosity `ν`, and let `(u', p')` be a
flow of the class `SmoothBlowup ν 1` with force `f'`, with `u' = 0` at time zero, such that
`u' - u` is smooth on space-time with bounded derivatives. Then the equations at viscosity `ν`
with the force `f'` have no global smooth solution of uniformly bounded energy from rest.
Nothing is asked of the support of `u'`.

Why it matters: the companion flows of this folder are such flows, so their forces have no
global smooth solution of uniformly bounded energy from rest
(`AnalyticCompanion.no_global_solution`).

Proof idea: `exists_gradient_bound_of_sub` gives the bound for the gradient of `u'` on
`[0, S] × ℝ³` for `0 < S < 1`, and `no_global_solution_of_smoothBlowup` applies. -/
theorem no_global_solution_of_boundedSmooth_sub (hν : 0 < ν) (h : CandidateProperties ν u p f K)
    (hb : SmoothBlowup ν 1 u' p' f') (hzero : ∀ x : Space, u' (0, x) = 0)
    (hd : BoundedSmooth fun z ↦ u' z - u z) : ¬ Nonempty (GlobalFiniteEnergySolution ν f') :=
  no_global_solution_of_smoothBlowup hν hb hzero
    fun _ hT ↦ exists_gradient_bound_of_sub h hd hT.1 hT.2

end NavierStokes.AnalyticForce
