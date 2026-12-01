/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.Scaling
import NavierStokes.Robustness.Truncation
import NavierStokes.Robustness.LateRest
import Questions.NavierStokes

/-!
# A second blowup next to a flow, at a small cost in the norms above the critical line

## Motivation

Can a small change of the force turn a flow that is smooth before time one into a flow with
blowup? This is a part of question `perturbation` (Hou's first question; thought experiment
`perturb`, option "generic smooth force", which asks what a perturbation of the force does to a
forced flow). The module proves one statement of that kind, for one class of flows and one
family of norms. Next to a flow that is smooth before time one, a second flow with blowup can be
added in a disjoint ball, and the force then changes by as little as one likes in the mixed
Lebesgue norms above the critical line. In this sense only, global regularity is not stable in
these norms. Before time one both flows are smooth, and the given flow is not changed.

## The idea

The proof is elementary. It uses three facts. The equations are invariant under translations in
space, and so are the mixed norms and the kinetic energy. The equations are local: two flows
whose supports in space are disjoint can be added, although the equations are not linear,
because near every point one of the two flows vanishes. The residual, the divergence and the
kinetic energy of the sum are then the sums. And a flow of Theorem 1.1 can be compressed so that
its force is small in every norm of a given finite collection above the critical line, with
small kinetic energy and all supports in a small ball. The new flow is the sum of the given flow
and such a small flow, translated into a ball that does not meet the support of the given flow.
The two flows do not interact: the given flow is not changed, and a second flow blows up next
to it.

The given flow `(u₁, p₁)` with the force `f₁` starts from rest, is smooth for `0 ≤ t < 1`, and
its velocity and pressure have their supports in one compact set `K₁` of space at these times
(`FlowBeforeOne ν u₁ p₁ f₁ K₁`). A global smooth solution of bounded energy with this support
property, for a smooth force of compact support in positive time, is such a flow
(`FlowBeforeOne.of_global`). The norms are those of a finite set `S` of exponent pairs `(p, q)`
with `NavierStokesR3.scalingExponent p q < 0`, that is `2 / p + 3 / q > 3` for nonzero
exponents, for instance `(1, 1)` and `(1, 2)`. These are norms when both exponents are at least
one; the statements also allow smaller exponents, and a pair with a zero exponent carries no
information.

In Lean the three facts are the following.

* Translations: `residual_translate`, `divergence_translate`, `candidate_translate` for the
  equations, and `mixedNorm_translate`, `kineticEnergy_translate` for the mixed norms and the
  kinetic energy.
* Sums: `residual_add`, `divergence_add`, `kineticEnergy_add` for the residual, the divergence
  and the kinetic energy of the sum, and `FlowBeforeOne.add`, `FlowBeforeOne.add_candidate`: the
  sum of two flows of the class is a flow of the class. No hypothesis on the supports of the
  forces is needed.
* Small flows: `NavierStokesR3.exists_small_force_supercritical` gives flows of Theorem 1.1
  whose force is small in the norms of `S`, with kinetic energy below `ε` and all supports in
  the ball of radius `ε` around the origin. Translated, they sit in any ball
  (`exists_small_force_at`).

## Main results

All in the namespace `NavierStokes.Experiments.Superposition`. The statements hold for every
viscosity `ν > 0` (the lemmas on translations and on sums for every real `ν`), every flow of
the class `FlowBeforeOne`, every finite set of exponent pairs above the critical line and every
`ε > 0`.

* **definition** `NavierStokes.Experiments.Superposition.translate`: `translate a g` is the
  field `(t, x) ↦ g (t, x - a)`.
* **definition** `NavierStokes.Experiments.Superposition.FlowBeforeOne`:
  `FlowBeforeOne ν u p f K` has the clauses of
  `NavierStokesR3.ProblemStatement.CandidateProperties` without the unbounded speed. The name
  says that the flow is smooth before time one; nothing is asked at time one. The flows of
  Theorem 1.1 (`FlowBeforeOne.of_candidate`), the global solutions with compact slices before
  time one for a smooth force of compact support in positive time (`FlowBeforeOne.of_global`)
  and the stopped flows (`flowBeforeOne_stopped`) are instances.
* **all** `NavierStokes.Experiments.Superposition.FlowBeforeOne.add_candidate`: at every real
  viscosity, if `FlowBeforeOne ν u₁ p₁ f₁ K₁`, the pair `(u₂, p₂)` has the properties of
  Theorem 1.1 at the same viscosity with the force `f₂` and the compact set `K₂`, and `K₁`,
  `K₂` are disjoint, then `(u₁ + u₂, p₁ + p₂)` has the properties of Theorem 1.1 with the force
  `f₁ + f₂` and the compact set `K₁ ∪ K₂`. The supports of the two forces need not be disjoint.
* **all** `NavierStokes.Experiments.Superposition.exists_blowup_in_ball`: for every `ν > 0`,
  every `FlowBeforeOne ν u₁ p₁ f₁ K₁`, every finite set `S` of exponent pairs above the critical
  line, every `ε > 0`, every `r > 0` and every point `a` such that the closed ball of radius `r`
  around `a` does not meet `K₁`: there is a flow with the properties of Theorem 1.1 at viscosity
  `ν` (smooth for `0 ≤ t < 1`, with unbounded speed as `t ↑ 1`) whose force `f` has no global
  smooth solution of bounded energy from rest and satisfies `‖f - f₁‖_{L^p_t L^q_x} < ε` for all
  pairs in `S`, the norms taken over all times. The new force agrees with `f₁` outside the ball
  at all times, the new flow agrees with the given one outside the ball for `0 ≤ t < 1`, the
  kinetic energy increases by less than `ε`, and the speed of the new flow is unbounded inside
  the ball. The given flow is arbitrary in its class; the new flow is an existential witness.
  The radius `r` and `ε` are independent.
* **construction** `NavierStokes.Experiments.Superposition.exists_global_force_near`: the
  hypothesis is satisfied by a flow that is regular at all times. For every `ν > 0` there are a
  smooth force `g` of compact support in positive time and a global smooth solution `s` of
  uniformly bounded energy from rest for `g`, with a velocity that is not identically zero and
  is the velocity of every such solution at the times `t ≥ 0`, such that for every finite set
  `S` as above and every `ε > 0` a force with blowup lies within `ε` of `g` in the norms of
  `S`. That force equals `g` outside a ball of radius `ε`; in this ball `s` is at rest and the
  new flow has unbounded speed. The witness for `(g, s)` is a flow of Theorem 1.1 stopped
  before its singular time, which is a global smooth solution with compact support in space
  (`flowBeforeOne_stopped`).

## Relations

* Used from the earlier folders: `NavierStokesR3.exists_small_force_supercritical`
  (`NavierStokes/Relax/Scaling.lean`);
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`
  (`NavierStokes/Robustness/Breakdown.lean`); for the instance,
  `NavierStokesR3.breakdown_with_initial_rest`, the stopped flow
  `NavierStokesR3.ProblemStatement.CandidateProperties.stopped` with its lemma `stopped_support`
  and the cutoff `NavierStokesR3.TimeCut.stop`, and
  `NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution.velocity_eq_of_compact`
  (`NavierStokes/Robustness/Truncation.lean`).
* Inside the module, translations: `fderiv_translate`, `divergence_translate` and
  `residual_translate` say that the derivative in space, the divergence and the Navier–Stokes
  residual of translated fields at `(t, x)` are those of the fields at `(t, x - a)`.
  `mixedNorm_translate` and `kineticEnergy_translate` say that the mixed norms, for every
  measure on the time axis, and the kinetic energy do not change. `flowBeforeOne_translate` and
  `candidate_translate` say that the translates of a flow of the class are flows of the class,
  with the translated compact set.
* Inside the module, sums: `residual_congr_slices` says that the residual at `(t, x)` depends
  only on the velocity at the points `(s, x)` with `s` near `t` and on the velocity and the
  pressure at the points `(t, y)` with `y` near `x`. `fderiv_add_of_disjoint`, `divergence_add`,
  `residual_add_of_eventually_zero`, `residual_add`, `kineticEnergy_add` and `speed_add` give
  the derivative, the divergence, the residual and the kinetic energy of a sum of two fields
  with disjoint supports in space, and the unbounded speed of the sum. `FlowBeforeOne.add` is
  the sum of two flows of the class with disjoint compact sets, and
  `FlowBeforeOne.add_candidate` is its corollary when one of them is a flow of Theorem 1.1.
* Inside the module, the statements: `exists_small_force_at` is
  `NavierStokesR3.exists_small_force_supercritical` around any point. `exists_blowup_in_ball`
  is `FlowBeforeOne.add_candidate` for the given flow and a flow of `exists_small_force_at`.
  `exists_force_near` is `exists_blowup_in_ball` for a ball of radius `ε` that does not meet
  `K₁` (`exists_disjoint_closedBall`): the two forces agree on an open set `U ⊇ K₁` of space,
  so do the two flows before time one, and the speed of the new flow is unbounded outside `U`.
  `exists_force_near_global` is `exists_force_near` for a global smooth solution with compact
  slices before time one (`FlowBeforeOne.of_global`). `exists_global_force_near` is
  `exists_blowup_in_ball` for the stopped flow of `flowBeforeOne_stopped`.
* Used later: `NavierStokes.Experiments.Dependence.restFlow_of_flowBeforeOne` places the class
  `FlowBeforeOne` in the class `NavierStokesR3.Regularity.RestFlow` of the folder
  `NavierStokes/Regularity`.

## What stays open

Nothing is proved about a perturbation of the force of a flow with blowup: whether such a flow
stays singular or becomes regular. The statements start from a flow that is smooth before time
one.

Nothing is proved for norms on or below the critical line, `scalingExponent p q ≥ 0`, for
instance `L^1_t L^3_x`, `L^2_t L^{3/2}_x` and the supremum norm. In the proof the difference
`f - f₁` is a translate of a force of `NavierStokesR3.exists_small_force_supercritical`, which
gives no smallness in those norms: by `NavierStokesR3.exists_force_critical` the forces of its
proof have the critical norms of one fixed force, and translations do not change the norms.
This is a remark on the proof and not part of the statements here. No bound for the supremum of
`f - f₁` or for its derivatives is proved.

Nothing is proved for a force that is changed where the given flow is. Here the two forces
agree on an open set that contains `K₁`, and so do the flows before time one. The given flow
does not become singular: a second flow is added next to it.

This is not density of the forces with blowup among all smooth forces. The given force must
have a flow whose velocity and pressure have compact support in space before time one, and no
flow without this property is treated: that would need a cutoff or a gluing construction, which
is not formalized. `NavierStokes.Relax.Scaling` cites the density results of Cao, Chi and Nie,
from which the idea of placing a small rescaled copy of a flow with blowup is taken; this file
does not formalize them.

`FlowBeforeOne` asks for smoothness before time one only, so the flows of Theorem 1.1 are
instances. For such a flow the statements give a flow with a second blowup outside `K₁` and say
nothing about regularity. The singular time of the added flow is one, as in Theorem 1.1; flows
with another singular time (`NavierStokesR3.BlowupAt`) are not treated. The uniqueness clause
of `exists_global_force_near` is for the velocity among global smooth solutions of uniformly
bounded energy from rest; the pressures are not compared.

## Implementation notes

For a lattice vector, `translate` is `NavierStokes.PeriodicLocalization.translate` (the first
`example` at the end of the file), and `fderiv_translate`, `residual_translate` are the private
lemmas `space_fderiv_translate`, `residual_translate` of `NavierStokes.Periodic.Periodize.PDE`;
the proofs are the same for an arbitrary vector. `residual_congr_slices` has a weaker hypothesis
than `NavierStokes.PeriodicLocalization.residual_viscosity_congr`: equality on a line of times
and on a slice of space in place of equality on a neighbourhood in space-time (the second
`example`). With it `residual_add` needs no closed sets.

This file uses `kineticEnergy_nonneg` of `NavierStokes.Relax.Scaling`. The instance is built
from `NavierStokesR3.ProblemStatement.CandidateProperties.stopped` and the lemmas of
`NavierStokesR3.TimeCut`: the statement of
`NavierStokesR3.ProblemStatement.CandidateProperties.exists_stopped` does not give the support
of the pressure of the stopped flow.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1.
* S. Cao, Z. Chi and P. Nie, *Density of forces producing Navier–Stokes blowup*,
  [arXiv:2609.10262v4](https://arxiv.org/abs/2609.10262v4). The density results; see the module
  docstring of `NavierStokes.Relax.Scaling`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace NavierStokes.Experiments.Superposition

open NavierStokesR3 NavierStokesR3.ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient coordinateVector)

/-! ## Translation in space -/

section Translate

variable {V : Type*}

/-- The translate of a field on space-time by a vector `a` of space: the field
`(t, x) ↦ g (t, x - a)`. -/
def translate (a : Space) (g : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ g (z.1, z.2 - a)

/-- The value of a translated field: `translate a g (t, x) = g (t, x - a)`. -/
theorem translate_apply (a : Space) (g : SpaceTime → V) (t : ℝ) (x : Space) :
    translate a g (t, x) = g (t, x - a) :=
  rfl

/-- If the spatial slice of `g` at the time `t` has its support in a set `K`, then the slice of
the translated field `translate a g` at the time `t` has its support in the translated set
`K + a`. -/
theorem tsupport_translate [Zero V] {g : SpaceTime → V} {K : Set Space} {t : ℝ}
    (h : tsupport (fun x : Space ↦ g (t, x)) ⊆ K) (a : Space) :
    tsupport (fun x : Space ↦ translate a g (t, x)) ⊆ (fun x : Space ↦ x + a) '' K := by
  intro x hx
  exact ⟨x - a, h (tsupport_comp_subset_preimage (fun y : Space ↦ g (t, y))
    (continuous_id.sub continuous_const) hx), sub_add_cancel x a⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Spatial differentiation commutes with a translation in space: the derivative in space of
`translate a g` at `(t, x)` is that of `g` at `(t, x - a)`. No differentiability is assumed. -/
theorem fderiv_translate (a : Space) (g : SpaceTime → V) (t : ℝ) (x : Space) :
    fderiv ℝ (fun y : Space ↦ translate a g (t, y)) x =
      fderiv ℝ (fun y : Space ↦ g (t, y)) (x - a) := by
  simpa only [translate, sub_eq_add_neg] using
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Space ↦ g (t, y)) (x := x) (-a))

/-- A field that is smooth on `T × ℝ³`, for a set `T` of times, has smooth translates on
`T × ℝ³`. -/
theorem translate_contDiffOn {g : SpaceTime → V} {T : Set ℝ}
    (hg : ContDiffOn ℝ ∞ g (T ×ˢ (univ : Set Space))) (a : Space) :
    ContDiffOn ℝ ∞ (translate a g) (T ×ˢ (univ : Set Space)) :=
  hg.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
    fun _ hz ↦ ⟨hz.1, mem_univ _⟩

/-- The translates of a smooth field on space-time are smooth. -/
theorem translate_contDiff {g : SpaceTime → V} (hg : ContDiff ℝ ∞ g) (a : Space) :
    ContDiff ℝ ∞ (translate a g) :=
  hg.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))

end Translate

/-- The spatial derivative of a translated velocity at `(t, x)` is that of the velocity at
`(t, x - a)`. -/
theorem spatialDerivative_translate (a : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (translate a u) t x = spatialDerivative u t (x - a) :=
  fderiv_translate a u t x

/-- The divergence of a translated velocity at `(t, x)` is that of the velocity at
`(t, x - a)`. -/
theorem divergence_translate (a : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (translate a u) t x = spatialDivergence u t (x - a) := by
  simp only [spatialDivergence, spatialDerivative_translate]

/-- **The Navier–Stokes residual is covariant under translations in space.** For every
viscosity `ν`, every vector `a`, all fields `u`, `p` and every point `(t, x)`, the residual of
the translated pair `(translate a u, translate a p)` at `(t, x)` is the residual of `(u, p)` at
`(t, x - a)`. No differentiability is assumed. -/
theorem residual_translate (ν : ℝ) (a : Space) (u : VelocityField) (p : PressureField) (t : ℝ)
    (x : Space) :
    navierStokesResidual ν (translate a u) (translate a p) t x =
      navierStokesResidual ν u p t (x - a) := by
  have hL : spatialLaplacian (translate a u) t x = spatialLaplacian u t (x - a) := by
    unfold spatialLaplacian
    simp only [spatialDerivative_translate]
    apply Finset.sum_congr rfl
    intro i _
    have h := fderiv_comp_add_right (𝕜 := ℝ)
      (f := fun y : Space ↦ spatialDerivative u t y (coordinateVector i)) (x := x) (-a)
    simpa only [sub_eq_add_neg] using
      congrArg (fun L : Space →L[ℝ] Space ↦ L (coordinateVector i)) h
  unfold navierStokesResidual
  rw [hL]
  simp only [advection, pressureGradient, spatialDerivative_translate, fderiv_translate]
  rfl

/-- A translate of a force with compact support in positive time has compact support in positive
time. -/
theorem translate_compactSupport {f : VelocityField} (hf : CompactPositiveTimeSupport f)
    (a : Space) : CompactPositiveTimeSupport (translate a f) := by
  let φ : SpaceTime ≃ₜ SpaceTime := (Homeomorph.refl ℝ).prodCongr (Homeomorph.subRight a)
  have hφ : translate a f = f ∘ φ := rfl
  rw [hφ]
  refine ⟨hf.1.comp_homeomorph φ, fun z hz ↦ ?_⟩
  rw [tsupport_comp_eq_preimage] at hz
  exact ⟨(hf.2 hz).1, mem_univ _⟩

/-- **The mixed norms are invariant under translations in space.** For every field `g` on
space-time with values in a normed group, every vector `a`, all exponents `p`, `q` in `[0, ∞]`
and every measure `μ` on the time axis, the mixed norm of `translate a g` for `μ` and the
Lebesgue measure of space is that of `g`. In particular the norms over all times and over every
measurable set of times are invariant. No measurability is assumed. -/
theorem mixedNorm_translate {F : Type*} [NormedAddCommGroup F] (a : Space) (g : SpaceTime → F)
    (p q : ℝ≥0∞) (μ : Measure ℝ) :
    mixedNorm p q (translate a g) μ volume = mixedNorm p q g μ volume := by
  have h (t : ℝ) : eLpNorm (fun x : Space ↦ translate a g (t, x)) q volume =
      eLpNorm (fun x : Space ↦ g (t, x)) q volume := by
    have h1 := eLpNorm_comp_smul_add (volume : Measure Space) one_ne_zero (-a)
      (fun x : Space ↦ g (t, x)) q
    simp only [one_smul, abs_one, Real.one_rpow, ENNReal.ofReal_one, one_mul,
      ← sub_eq_add_neg] at h1
    exact h1
  simp only [mixedNorm, h]

/-- **The kinetic energy is invariant under translations in space.** For every velocity `u`,
every vector `a` and every time `t`, the kinetic energy of `translate a u` at the time `t` is
that of `u`. No integrability is assumed. -/
theorem kineticEnergy_translate (a : Space) (u : VelocityField) (t : ℝ) :
    kineticEnergy (translate a u) t = kineticEnergy u t :=
  congrArg (fun I : ℝ ↦ (1 / 2 : ℝ) * I)
    (integral_sub_right_eq_self (fun x : Space ↦ ‖u (t, x)‖ ^ 2) a)

/-- A uniform bound for the kinetic energy on a set of times holds for every translate, with the
same bound. -/
theorem translate_energy {times : Set ℝ} {u : VelocityField} (hu : UniformFiniteEnergy times u)
    (a : Space) : UniformFiniteEnergy times (translate a u) := by
  obtain ⟨E, hE, hu⟩ := hu
  refine ⟨E, hE, fun t ht ↦ ⟨Integrable.comp_sub_right (hu t ht).1 a, ?_⟩⟩
  rw [kineticEnergy_translate]
  exact (hu t ht).2

/-! ## Two fields with disjoint supports -/

/-- A field whose spatial slice at the time `t` has its support in `K` vanishes at `(t, x)` for
`x ∉ K`. -/
private theorem eq_zero_of_notMem {V : Type*} [Zero V] {g : SpaceTime → V} {K : Set Space}
    {t : ℝ} (h : tsupport (fun x : Space ↦ g (t, x)) ⊆ K) {x : Space} (hx : x ∉ K) :
    g (t, x) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y : Space ↦ g (t, y)) fun hx' ↦ hx (h hx')

/-- Two fields whose spatial slices at the time `t` have their supports in disjoint sets: at
every point one of them vanishes. -/
private theorem eq_zero_or_eq_zero {V W : Type*} [Zero V] [Zero W] {g₁ : SpaceTime → V}
    {g₂ : SpaceTime → W} {K₁ K₂ : Set Space} (hd : Disjoint K₁ K₂) {t : ℝ}
    (h₁ : tsupport (fun x : Space ↦ g₁ (t, x)) ⊆ K₁)
    (h₂ : tsupport (fun x : Space ↦ g₂ (t, x)) ⊆ K₂) (x : Space) :
    g₁ (t, x) = 0 ∨ g₂ (t, x) = 0 := by
  by_cases hx : x ∈ K₁
  · exact Or.inr (eq_zero_of_notMem h₂ (Set.disjoint_left.1 hd hx))
  · exact Or.inl (eq_zero_of_notMem h₁ hx)

/-- A field whose spatial slices at the times of a neighbourhood `times` of `t` have their
supports in `K` vanishes at `(s, x)` for all times `s` near `t`, if `x ∉ K`. -/
private theorem eventually_time {V : Type*} [Zero V] {g : SpaceTime → V} {K : Set Space}
    {times : Set ℝ} {t : ℝ} (ht : times ∈ 𝓝 t)
    (hg : ∀ s ∈ times, tsupport (fun x : Space ↦ g (s, x)) ⊆ K) {x : Space} (hx : x ∉ K) :
    ∀ᶠ s in 𝓝 t, g (s, x) = 0 := by
  filter_upwards [ht] with s hs
  exact eq_zero_of_notMem (hg s hs) hx

/-- A field whose spatial slice at the time `t` has its support in `K` vanishes at `(t, y)` for
all points `y` near `x`, if `x ∉ K`. -/
private theorem eventually_space {V : Type*} [Zero V] {g : SpaceTime → V} {K : Set Space}
    {t : ℝ} (hg : tsupport (fun x : Space ↦ g (t, x)) ⊆ K) {x : Space} (hx : x ∉ K) :
    ∀ᶠ y in 𝓝 x, g (t, y) = 0 := by
  have h : (fun y : Space ↦ g (t, y)) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hg h)
  exact h

/-- **The derivative of a sum of two functions with disjoint supports.** Let `g₁`, `g₂` be
functions between normed spaces over a field `𝕜` whose topological supports are disjoint. Then
the derivative of `g₁ + g₂` at every point is the sum of the derivatives. No differentiability
is assumed: near every point one of the two functions vanishes. -/
theorem fderiv_add_of_disjoint {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g₁ g₂ : E → F} (h : Disjoint (tsupport g₁) (tsupport g₂)) (x : E) :
    fderiv 𝕜 (fun y ↦ g₁ y + g₂ y) x = fderiv 𝕜 g₁ x + fderiv 𝕜 g₂ x := by
  by_cases hx : x ∈ tsupport g₁
  · have h2 : g₂ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (Set.disjoint_left.1 h hx)
    have hsum : (fun y ↦ g₁ y + g₂ y) =ᶠ[𝓝 x] g₁ := by
      filter_upwards [h2] with y hy
      rw [hy, Pi.zero_apply, add_zero]
    rw [hsum.fderiv_eq, h2.fderiv_eq, fderiv_zero, Pi.zero_apply, add_zero]
  · have h1 : g₁ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have hsum : (fun y ↦ g₁ y + g₂ y) =ᶠ[𝓝 x] g₂ := by
      filter_upwards [h1] with y hy
      rw [hy, Pi.zero_apply, zero_add]
    rw [hsum.fderiv_eq, h1.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_add]

/-- **The divergence of a sum of two velocities with disjoint supports.** If the spatial slices
at the time `t` of two velocities have disjoint topological supports, the divergence of the sum
at `(t, x)` is the sum of the divergences, for every `x`. No differentiability is assumed. -/
theorem divergence_add {u₁ u₂ : VelocityField} {t : ℝ}
    (h : Disjoint (tsupport fun x : Space ↦ u₁ (t, x)) (tsupport fun x : Space ↦ u₂ (t, x)))
    (x : Space) :
    spatialDivergence (u₁ + u₂) t x = spatialDivergence u₁ t x + spatialDivergence u₂ t x := by
  have hD : spatialDerivative (u₁ + u₂) t x =
      spatialDerivative u₁ t x + spatialDerivative u₂ t x :=
    fderiv_add_of_disjoint h x
  simp only [spatialDivergence, hD, add_apply, PiLp.add_apply, Finset.sum_add_distrib]

/-- **The residual is local in space and in time separately.** Let `(u, p)` and `(v, q)` be
velocity-pressure pairs and `(t, x)` a point of space-time such that `u (s, x) = v (s, x)` for
all times `s` near `t`, and `u (t, y) = v (t, y)`, `p (t, y) = q (t, y)` for all points `y` near
`x`. Then the Navier–Stokes residuals of the two pairs at `(t, x)` agree, at every viscosity
`ν`. No differentiability is assumed. So the residual at `(t, x)` depends only on the velocity
on the line of times through `x`, near `t`, and on the slices of the velocity and of the pressure
at the time `t`, near `x`. `NavierStokes.PeriodicLocalization.residual_viscosity_congr` is the
case of fields that agree near `(t, x)` in space-time. -/
theorem residual_congr_slices (ν : ℝ) {u v : VelocityField} {p q : PressureField} {t : ℝ}
    {x : Space} (ht : ∀ᶠ s in 𝓝 t, u (s, x) = v (s, x))
    (hx : ∀ᶠ y in 𝓝 x, u (t, y) = v (t, y) ∧ p (t, y) = q (t, y)) :
    navierStokesResidual ν u p t x = navierStokesResidual ν v q t x := by
  have ht' : (fun s : ℝ ↦ u (s, x)) =ᶠ[𝓝 t] fun s : ℝ ↦ v (s, x) := ht
  have hu : (fun y : Space ↦ u (t, y)) =ᶠ[𝓝 x] fun y : Space ↦ v (t, y) :=
    hx.mono fun _ h ↦ h.1
  have hp : (fun y : Space ↦ p (t, y)) =ᶠ[𝓝 x] fun y : Space ↦ q (t, y) :=
    hx.mono fun _ h ↦ h.2
  have h1 : temporalDerivative u t x = temporalDerivative v t x := by
    unfold temporalDerivative
    rw [ht'.fderiv_eq]
  have h2 : spatialDerivative u t x = spatialDerivative v t x := hu.fderiv_eq
  have h3 : u (t, x) = v (t, x) := hu.self_of_nhds
  have h4 : pressureGradient p t x = pressureGradient q t x := by
    unfold pressureGradient
    rw [hp.fderiv_eq]
  have h5 : spatialLaplacian u t x = spatialLaplacian v t x := by
    unfold spatialLaplacian
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (fun y : Space ↦ spatialDerivative u t y (coordinateVector i)) =ᶠ[𝓝 x]
        fun y : Space ↦ spatialDerivative v t y (coordinateVector i) := by
      filter_upwards [hu.fderiv (𝕜 := ℝ)] with y hy
      exact congrArg (fun L : Space →L[ℝ] Space ↦ L (coordinateVector i)) hy
    rw [hi.fderiv_eq]
  unfold navierStokesResidual advection
  rw [h1, h2, h3, h4, h5]

/-- **The residual of a sum where one pair vanishes near the point.** Let `(u₁, p₁)` and
`(u₂, p₂)` be velocity-pressure pairs and `(t, x)` a point of space-time such that one of the
two pairs vanishes near the point in the following sense: `u₁ (s, x) = 0` for all times `s`
near `t` and `u₁ (t, y) = 0`, `p₁ (t, y) = 0` for all points `y` near `x`; or the same for
`(u₂, p₂)`. Then, at every viscosity `ν`, the Navier–Stokes residual of `(u₁ + u₂, p₁ + p₂)` at
`(t, x)` is the sum of the residuals of the two pairs at `(t, x)`. No differentiability is
assumed. -/
theorem residual_add_of_eventually_zero (ν : ℝ) {u₁ u₂ : VelocityField} {p₁ p₂ : PressureField}
    {t : ℝ} {x : Space}
    (h : ((∀ᶠ s in 𝓝 t, u₁ (s, x) = 0) ∧ ∀ᶠ y in 𝓝 x, u₁ (t, y) = 0 ∧ p₁ (t, y) = 0) ∨
      ((∀ᶠ s in 𝓝 t, u₂ (s, x) = 0) ∧ ∀ᶠ y in 𝓝 x, u₂ (t, y) = 0 ∧ p₂ (t, y) = 0)) :
    navierStokesResidual ν (u₁ + u₂) (p₁ + p₂) t x =
      navierStokesResidual ν u₁ p₁ t x + navierStokesResidual ν u₂ p₂ t x := by
  have hzero : navierStokesResidual ν (fun _ ↦ 0) (fun _ ↦ 0) t x = 0 :=
    navierStokesResidual_eq_zero (z := (t, x)) EventuallyEq.rfl EventuallyEq.rfl
  rcases h with ⟨ht, hx⟩ | ⟨ht, hx⟩
  · have h1 : navierStokesResidual ν (u₁ + u₂) (p₁ + p₂) t x =
        navierStokesResidual ν u₂ p₂ t x :=
      residual_congr_slices ν (ht.mono fun s hs ↦ by rw [Pi.add_apply, hs, zero_add])
        (hx.mono fun y hy ↦
          ⟨by rw [Pi.add_apply, hy.1, zero_add], by rw [Pi.add_apply, hy.2, zero_add]⟩)
    have h2 : navierStokesResidual ν u₁ p₁ t x = 0 :=
      (residual_congr_slices ν (v := fun _ ↦ 0) (q := fun _ ↦ 0) ht hx).trans hzero
    rw [h1, h2, zero_add]
  · have h1 : navierStokesResidual ν (u₁ + u₂) (p₁ + p₂) t x =
        navierStokesResidual ν u₁ p₁ t x :=
      residual_congr_slices ν (ht.mono fun s hs ↦ by rw [Pi.add_apply, hs, add_zero])
        (hx.mono fun y hy ↦
          ⟨by rw [Pi.add_apply, hy.1, add_zero], by rw [Pi.add_apply, hy.2, add_zero]⟩)
    have h2 : navierStokesResidual ν u₂ p₂ t x = 0 :=
      (residual_congr_slices ν (v := fun _ ↦ 0) (q := fun _ ↦ 0) ht hx).trans hzero
    rw [h1, h2, add_zero]

/-- **The residual of a sum of two flows with disjoint supports.** Let `K₁`, `K₂` be disjoint
sets of space, `t` a time and `times` a neighbourhood of `t`. Let `(u₁, p₁)` and `(u₂, p₂)` be
velocity-pressure pairs such that, at every time of `times`, the spatial slices of `u₁` and `p₁`
have their supports in `K₁` and those of `u₂` and `p₂` in `K₂`. Then at every viscosity `ν` and
every point `x`, the Navier–Stokes residual of `(u₁ + u₂, p₁ + p₂)` at `(t, x)` is the sum of
the residuals of the two pairs at `(t, x)`. No differentiability is assumed, and the sets need
not be closed. The supports are needed at the times near `t` because the residual contains the
derivative in time. -/
theorem residual_add {ν : ℝ} {u₁ u₂ : VelocityField} {p₁ p₂ : PressureField}
    {K₁ K₂ : Set Space} {times : Set ℝ} {t : ℝ} (ht : times ∈ 𝓝 t) (hd : Disjoint K₁ K₂)
    (hu₁ : ∀ s ∈ times, tsupport (fun x : Space ↦ u₁ (s, x)) ⊆ K₁)
    (hp₁ : ∀ s ∈ times, tsupport (fun x : Space ↦ p₁ (s, x)) ⊆ K₁)
    (hu₂ : ∀ s ∈ times, tsupport (fun x : Space ↦ u₂ (s, x)) ⊆ K₂)
    (hp₂ : ∀ s ∈ times, tsupport (fun x : Space ↦ p₂ (s, x)) ⊆ K₂) (x : Space) :
    navierStokesResidual ν (u₁ + u₂) (p₁ + p₂) t x =
      navierStokesResidual ν u₁ p₁ t x + navierStokesResidual ν u₂ p₂ t x := by
  have htt : t ∈ times := mem_of_mem_nhds ht
  refine residual_add_of_eventually_zero ν ?_
  by_cases hx : x ∈ K₁
  · have hx₂ : x ∉ K₂ := Set.disjoint_left.1 hd hx
    exact Or.inr ⟨eventually_time ht hu₂ hx₂,
      (eventually_space (hu₂ t htt) hx₂).and (eventually_space (hp₂ t htt) hx₂)⟩
  · exact Or.inl ⟨eventually_time ht hu₁ hx,
      (eventually_space (hu₁ t htt) hx).and (eventually_space (hp₁ t htt) hx)⟩

/-- **The kinetic energy of a sum of two velocities with disjoint supports.** Let `u₁`, `u₂` be
velocities that are square integrable at the time `t` and such that at every point `x` one of
`u₁ (t, x)`, `u₂ (t, x)` vanishes. Then `u₁ + u₂` is square integrable at the time `t` and its
kinetic energy is the sum of the kinetic energies. -/
theorem kineticEnergy_add {u₁ u₂ : VelocityField} {t : ℝ}
    (h : ∀ x : Space, u₁ (t, x) = 0 ∨ u₂ (t, x) = 0) (h₁ : SquareIntegrableAtTime u₁ t)
    (h₂ : SquareIntegrableAtTime u₂ t) :
    SquareIntegrableAtTime (u₁ + u₂) t ∧
      kineticEnergy (u₁ + u₂) t = kineticEnergy u₁ t + kineticEnergy u₂ t := by
  have hsq : (fun x : Space ↦ ‖(u₁ + u₂) (t, x)‖ ^ 2) =
      fun x : Space ↦ ‖u₁ (t, x)‖ ^ 2 + ‖u₂ (t, x)‖ ^ 2 := by
    funext x
    rcases h x with h0 | h0 <;> simp [h0]
  refine ⟨?_, ?_⟩
  · rw [SquareIntegrableAtTime, hsq]
    exact Integrable.add h₁ h₂
  · simp only [kineticEnergy, hsq]
    rw [integral_add h₁ h₂, mul_add]

/-- **Unbounded speed of a sum.** Let `K₁`, `K₂` be disjoint sets of space and `u₁`, `u₂`
velocities whose spatial slices at the times of `(0, 1)` have their supports in `K₁` and in
`K₂`. If `u₂` has unbounded speed as `t ↑ 1`, then `u₁ + u₂` has unbounded speed as `t ↑ 1` at
points of `K₂`: for all `M > 0` and `δ > 0` there are a time `t` in `(0, 1)` with `1 - δ < t`
and a point `x ∈ K₂` with `M < ‖(u₁ + u₂) (t, x)‖`. -/
theorem speed_add {u₁ u₂ : VelocityField} {K₁ K₂ : Set Space} (hd : Disjoint K₁ K₂)
    (h₁ : ∀ t ∈ Ioo (0 : ℝ) 1, tsupport (fun x : Space ↦ u₁ (t, x)) ⊆ K₁)
    (h₂ : ∀ t ∈ Ioo (0 : ℝ) 1, tsupport (fun x : Space ↦ u₂ (t, x)) ⊆ K₂)
    (hu : SpeedUnboundedAtOne u₂) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ t : ℝ, ∃ x : Space,
      t ∈ Ioo (0 : ℝ) 1 ∧ 1 - δ < t ∧ x ∈ K₂ ∧ M < ‖(u₁ + u₂) (t, x)‖ := by
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hu M hM δ hδ
  have hx : x ∈ K₂ := by
    by_contra hx
    rw [eq_zero_of_notMem (h₂ t ht) hx, norm_zero] at hlarge
    exact (not_lt_of_ge hM.le) hlarge
  have h0 : u₁ (t, x) = 0 := eq_zero_of_notMem (h₁ t ht) (Set.disjoint_right.1 hd hx)
  exact ⟨t, x, ht, hnear, hx, by rwa [Pi.add_apply, h0, zero_add]⟩

/-! ## Flows that are smooth before time one -/

/-- A smooth flow from rest on the time interval `[0, 1)` with compact support in space: the
clauses of `NavierStokesR3.ProblemStatement.CandidateProperties` without the clause on the
unbounded speed. The velocity `u` and the pressure `p` are smooth for `0 ≤ t < 1`, their spatial
slices at these times have their supports in the compact set `K`, the force `f` is smooth on
space-time with compact support in positive time, the velocity vanishes at `t = 0`, is
divergence free for `0 ≤ t < 1`, solves the Navier–Stokes equations at viscosity `ν` with the
force `f` for `0 < t < 1`, and has uniformly bounded kinetic energy for `0 ≤ t < 1`. Nothing is
assumed at the times `t ≥ 1`. -/
structure FlowBeforeOne (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    (K : Set Space) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  support_compact : IsCompact K
  velocity_support : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : Space ↦ u (t, x)) ⊆ K
  pressure_support : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : Space ↦ p (t, x)) ⊆ K
  force_smooth : ContDiff ℝ ∞ f
  force_support : CompactPositiveTimeSupport f
  zero_initial_velocity : ∀ x : Space, u (0, x) = 0
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, navierStokesResidual ν u p t x = f (t, x)
  energy_bounded : UniformFiniteEnergy (Ico 0 1) u

section Flows

variable {ν : ℝ} {u u₁ u₂ f f₁ f₂ : VelocityField} {p p₁ p₂ : PressureField}
  {K K₁ K₂ : Set Space}

/-- The properties of Theorem 1.1 are those of `FlowBeforeOne` together with unbounded speed as
`t ↑ 1`. -/
theorem candidate_iff :
    CandidateProperties ν u p f K ↔ FlowBeforeOne ν u p f K ∧ SpeedUnboundedAtOne u :=
  ⟨fun h ↦ ⟨⟨h.velocity_smooth, h.pressure_smooth, h.support_compact, h.velocity_support,
      h.pressure_support, h.force_smooth, h.force_support, h.zero_initial_velocity,
      h.divergence_free, h.navier_stokes, h.energy_bounded⟩, h.speed_unbounded⟩,
    fun h ↦ ⟨h.1.velocity_smooth, h.1.pressure_smooth, h.1.support_compact,
      h.1.velocity_support, h.1.pressure_support, h.1.force_smooth, h.1.force_support,
      h.1.zero_initial_velocity, h.1.divergence_free, h.1.navier_stokes, h.1.energy_bounded,
      h.2⟩⟩

/-- A flow with the properties of Theorem 1.1 is a `FlowBeforeOne`: it is smooth before time
one. -/
theorem FlowBeforeOne.of_candidate (h : CandidateProperties ν u p f K) : FlowBeforeOne ν u p f K :=
  (candidate_iff.1 h).1

/-- **A global solution with compact slices before time one is a `FlowBeforeOne`.** Let `s` be a
global smooth solution of uniformly bounded energy from rest for a force `g` at viscosity `ν`.
If `g` is smooth with compact support in positive time and the spatial slices of the velocity
and of the pressure of `s` at the times of `[0, 1)` have their supports in one compact set `K`,
then `FlowBeforeOne ν s.velocity s.pressure g K`. -/
theorem FlowBeforeOne.of_global {g : VelocityField} (s : GlobalFiniteEnergySolution ν g)
    (hg : ContDiff ℝ ∞ g) (hgs : CompactPositiveTimeSupport g) (hK : IsCompact K)
    (hu : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : Space ↦ s.velocity (t, x)) ⊆ K)
    (hp : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : Space ↦ s.pressure (t, x)) ⊆ K) :
    FlowBeforeOne ν s.velocity s.pressure g K where
  velocity_smooth := s.velocity_smooth.mono fun _ hz ↦ ⟨hz.1.1, mem_univ _⟩
  pressure_smooth := s.pressure_smooth.mono fun _ hz ↦ ⟨hz.1.1, mem_univ _⟩
  support_compact := hK
  velocity_support := hu
  pressure_support := hp
  force_smooth := hg
  force_support := hgs
  zero_initial_velocity := s.zero_initial_velocity
  divergence_free := fun t ht x ↦ s.divergence_free t ht.1 x
  navier_stokes := fun t ht x ↦ s.navier_stokes t ht.1 x
  energy_bounded := s.energy_bounded.mono Ico_subset_Ici_self

/-- **Translates of a `FlowBeforeOne`.** If `FlowBeforeOne ν u p f K`, then for every vector `a` the
translated fields `u (t, x - a)`, `p (t, x - a)`, `f (t, x - a)` are a `FlowBeforeOne` at the
same viscosity with the translated compact set `K + a`. -/
theorem flowBeforeOne_translate (h : FlowBeforeOne ν u p f K) (a : Space) :
    FlowBeforeOne ν (translate a u) (translate a p) (translate a f)
      ((fun x : Space ↦ x + a) '' K) where
  velocity_smooth := translate_contDiffOn h.velocity_smooth a
  pressure_smooth := translate_contDiffOn h.pressure_smooth a
  support_compact := h.support_compact.image (continuous_id.add continuous_const)
  velocity_support := fun t ht ↦ tsupport_translate (h.velocity_support t ht) a
  pressure_support := fun t ht ↦ tsupport_translate (h.pressure_support t ht) a
  force_smooth := translate_contDiff h.force_smooth a
  force_support := translate_compactSupport h.force_support a
  zero_initial_velocity := fun x ↦ h.zero_initial_velocity (x - a)
  divergence_free := fun t ht x ↦ by
    rw [divergence_translate]
    exact h.divergence_free t ht (x - a)
  navier_stokes := fun t ht x ↦ by
    rw [residual_translate]
    exact h.navier_stokes t ht (x - a)
  energy_bounded := translate_energy h.energy_bounded a

/-- **Translates of a flow of Theorem 1.1.** If `(u, p)` has the properties of Theorem 1.1 at
viscosity `ν` with the force `f` and the compact set `K`, then for every vector `a` the
translated fields `u (t, x - a)`, `p (t, x - a)` have these properties at the same viscosity
with the force `f (t, x - a)` and the compact set `K + a`. -/
theorem candidate_translate (h : CandidateProperties ν u p f K) (a : Space) :
    CandidateProperties ν (translate a u) (translate a p) (translate a f)
      ((fun x : Space ↦ x + a) '' K) := by
  refine candidate_iff.2 ⟨flowBeforeOne_translate (FlowBeforeOne.of_candidate h) a,
    fun M hM δ hδ ↦ ?_⟩
  obtain ⟨t, x, ht, hnear, hlarge⟩ := h.speed_unbounded M hM δ hδ
  exact ⟨t, x + a, ht, hnear, by rwa [translate_apply, add_sub_cancel_right]⟩

/-- **The sum of two flows with disjoint supports.** If `FlowBeforeOne ν u₁ p₁ f₁ K₁` and
`FlowBeforeOne ν u₂ p₂ f₂ K₂` at the same viscosity and the compact sets `K₁`, `K₂` are disjoint,
then `FlowBeforeOne ν (u₁ + u₂) (p₁ + p₂) (f₁ + f₂) (K₁ ∪ K₂)`. Nothing is assumed on the supports
of the forces: for `0 < t < 1` each force is the residual of its flow, and the residual of the
sum is the sum of the residuals (`residual_add`). The kinetic energy of the sum is the sum of
the kinetic energies at every time in `[0, 1)` (`kineticEnergy_add`). -/
theorem FlowBeforeOne.add (h₁ : FlowBeforeOne ν u₁ p₁ f₁ K₁) (h₂ : FlowBeforeOne ν u₂ p₂ f₂ K₂)
    (hd : Disjoint K₁ K₂) : FlowBeforeOne ν (u₁ + u₂) (p₁ + p₂) (f₁ + f₂) (K₁ ∪ K₂) where
  velocity_smooth := h₁.velocity_smooth.add h₂.velocity_smooth
  pressure_smooth := h₁.pressure_smooth.add h₂.pressure_smooth
  support_compact := h₁.support_compact.union h₂.support_compact
  velocity_support := fun t ht ↦ (tsupport_add _ _).trans
    (union_subset_union (h₁.velocity_support t ht) (h₂.velocity_support t ht))
  pressure_support := fun t ht ↦ (tsupport_add _ _).trans
    (union_subset_union (h₁.pressure_support t ht) (h₂.pressure_support t ht))
  force_smooth := h₁.force_smooth.add h₂.force_smooth
  force_support := ⟨h₁.force_support.1.add h₂.force_support.1, fun _ hz ↦
    (tsupport_add f₁ f₂ hz).elim (fun h ↦ h₁.force_support.2 h) fun h ↦ h₂.force_support.2 h⟩
  zero_initial_velocity := fun x ↦ by
    rw [Pi.add_apply, h₁.zero_initial_velocity, h₂.zero_initial_velocity, add_zero]
  divergence_free := fun t ht x ↦ by
    rw [divergence_add (hd.mono (h₁.velocity_support t ht) (h₂.velocity_support t ht)),
      h₁.divergence_free t ht, h₂.divergence_free t ht, add_zero]
  navier_stokes := fun t ht x ↦ by
    rw [residual_add (Ico_mem_nhds ht.1 ht.2) hd h₁.velocity_support h₁.pressure_support
      h₂.velocity_support h₂.pressure_support x, h₁.navier_stokes t ht, h₂.navier_stokes t ht,
      Pi.add_apply]
  energy_bounded := by
    obtain ⟨E₁, hE₁, he₁⟩ := h₁.energy_bounded
    obtain ⟨E₂, hE₂, he₂⟩ := h₂.energy_bounded
    refine ⟨E₁ + E₂, add_nonneg hE₁ hE₂, fun t ht ↦ ?_⟩
    obtain ⟨hI, hE⟩ := kineticEnergy_add
      (eq_zero_or_eq_zero hd (h₁.velocity_support t ht) (h₂.velocity_support t ht))
      (he₁ t ht).1 (he₂ t ht).1
    exact ⟨hI, hE.trans_le (add_le_add (he₁ t ht).2 (he₂ t ht).2)⟩

/-- **A flow that is smooth before time one plus a flow of Theorem 1.1 with a disjoint support
is a flow of Theorem 1.1.** If `FlowBeforeOne ν u₁ p₁ f₁ K₁`, the pair `(u₂, p₂)` has the
properties of Theorem 1.1 at the same viscosity with the force `f₂` and the compact set `K₂`,
and `K₁`, `K₂` are disjoint, then `(u₁ + u₂, p₁ + p₂)` has the properties of Theorem 1.1 with
the force `f₁ + f₂` and the compact set `K₁ ∪ K₂`. The supports of the two forces need not be
disjoint; each force is smooth with compact support in positive time, as its class asks.

Why it matters: a blowup can be placed next to every flow that is smooth before time one, and
the sum is again a flow of Theorem 1.1; `exists_blowup_in_ball` uses it with a small flow.
Proof idea: the equations are local, so the sum of two flows with disjoint supports in space is
a flow (`FlowBeforeOne.add`), and the speed of the sum is unbounded where the second flow is
(`speed_add`). -/
@[answers perturbation : all]
theorem FlowBeforeOne.add_candidate (h₁ : FlowBeforeOne ν u₁ p₁ f₁ K₁)
    (h₂ : CandidateProperties ν u₂ p₂ f₂ K₂) (hd : Disjoint K₁ K₂) :
    CandidateProperties ν (u₁ + u₂) (p₁ + p₂) (f₁ + f₂) (K₁ ∪ K₂) := by
  refine candidate_iff.2 ⟨h₁.add (FlowBeforeOne.of_candidate h₂) hd, fun M hM δ hδ ↦ ?_⟩
  obtain ⟨t, x, ht, hnear, -, hlarge⟩ := speed_add hd
    (fun s hs ↦ h₁.velocity_support s ⟨hs.1.le, hs.2⟩)
    (fun s hs ↦ h₂.velocity_support s ⟨hs.1.le, hs.2⟩) h₂.speed_unbounded hM hδ
  exact ⟨t, x, ht, hnear, hlarge⟩

end Flows

/-! ## A blowup next to a flow that is smooth before time one -/

/-- **Small flows with blowup around any point.** For every viscosity `ν > 0`, every finite set
`S` of exponent pairs `(p, q)` in `[0, ∞]²` with `scalingExponent p q < 0`, every `ε > 0` and
every point `a` of space there is a flow with the properties of Theorem 1.1 at viscosity `ν`,
without a global smooth solution of bounded energy, whose force satisfies
`‖f‖_{L^p_t L^q_x} < ε` for all pairs in `S`, whose kinetic energy is less than `ε` at every
time in `[0, 1)`, whose compact set lies in the closed ball of radius `ε` around `a`, and whose
force vanishes at all points `(t, x)` with `dist x a > ε`, at all times `t`. This is
`NavierStokesR3.exists_small_force_supercritical`, which is the case `a = 0`, translated by
`a`. -/
theorem exists_small_force_at {ν : ℝ} (hν : 0 < ν) (S : Finset (ℝ≥0∞ × ℝ≥0∞))
    (hS : ∀ pq ∈ S, scalingExponent pq.1 pq.2 < 0) {ε : ℝ} (hε : 0 < ε) (a : Space) :
    ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u P f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      (∀ pq ∈ S, mixedNorm pq.1 pq.2 f < ENNReal.ofReal ε) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, kineticEnergy u t < ε) ∧ K ⊆ Metric.closedBall a ε ∧
      ∀ z : SpaceTime, ε < dist z.2 a → f z = 0 := by
  obtain ⟨u, P, f, K, hc, -, hf, hu, hK, hz⟩ := exists_small_force_supercritical hν S hS hε
  have hc' := candidate_translate hc a
  refine ⟨_, _, _, _, hc', hc'.no_global_solution hν, fun pq hpq ↦ ?_, fun t ht ↦ ?_, ?_,
    fun z hz' ↦ hz (z.1, z.2 - a) (by rwa [dist_eq_norm] at hz')⟩
  · rw [mixedNorm_translate]
    exact hf pq hpq
  · rw [kineticEnergy_translate]
    exact hu t ht
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact mem_closedBall_zero_iff.1 (hK hx)

/-- For every bounded set `K` of a nontrivial real normed space and every radius `r` there is a
closed ball of radius `r` that does not meet `K`. -/
theorem exists_disjoint_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {K : Set E} (hK : Bornology.IsBounded K) (r : ℝ) :
    ∃ a : E, Disjoint K (Metric.closedBall a r) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E)
  obtain ⟨a, ha⟩ := NormedSpace.exists_lt_norm ℝ E (R + r)
  refine ⟨a, Set.disjoint_left.2 fun x hx hxa ↦ ?_⟩
  have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
  have h2 : ‖x - a‖ ≤ r := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.1 hxa
  have h3 := norm_le_norm_add_norm_sub x a
  linarith

/-- **A blowup in a prescribed ball next to a flow that is smooth before time one.** Let
`ν > 0` and let `FlowBeforeOne ν u₁ p₁ f₁ K₁`. Let `S` be a finite set of exponent pairs `(p, q)`
in `[0, ∞]²` with `scalingExponent p q < 0`, let `ε > 0`, `r > 0`, and let `a` be a point of
space such that the closed ball of radius `r` around `a` does not meet `K₁`. Then there are
fields `u`, `p`, a force `f` and a compact set `K` such that:

* `(u, p)` has the properties of Theorem 1.1 at viscosity `ν` with the force `f` and the compact
  set `K`, so its speed is unbounded as `t ↑ 1`, and `f` has no global smooth solution of
  bounded energy from rest (a consequence of the first clause);
* `‖f - f₁‖_{L^p_t L^q_x} < ε` for all pairs in `S`, the norms taken over all times;
* `f = f₁` at all points `(t, x)` with `dist x a > r`, at all times `t`;
* `u = u₁` and `p = p₁` at all points `(t, x)` with `0 ≤ t < 1` and `dist x a > r`;
* at every time in `[0, 1)` the kinetic energy of `u` is at least that of `u₁` and exceeds it by
  less than `ε`;
* `K` lies in the union of `K₁` and the closed ball of radius `r` around `a`;
* the speed is unbounded inside that ball: for all `M > 0` and `δ > 0` there are a time `t` in
  `(0, 1)` with `1 - δ < t` and a point `x` with `dist x a ≤ r` and `M < ‖u (t, x)‖`.

In the proof `(u, p, f)` is the sum of `(u₁, p₁, f₁)` and a flow of
`exists_small_force_at` around `a`. A pair with a zero exponent is allowed and carries no
information.

Why it matters: in the mixed norms above the critical line a force with blowup lies within `ε`
of the force of every flow of this class. So, in this sense only, global regularity is not
stable in these norms. The given flow is not changed: a second flow blows up next to it.
Proof idea: the small flow of `exists_small_force_at` has its supports in the ball, so the sum
is a flow of Theorem 1.1 by `FlowBeforeOne.add_candidate`; the difference of the two forces is
the force of the small flow. -/
@[answers perturbation : all]
theorem exists_blowup_in_ball {ν : ℝ} (hν : 0 < ν) {u₁ f₁ : VelocityField} {p₁ : PressureField}
    {K₁ : Set Space} (h₁ : FlowBeforeOne ν u₁ p₁ f₁ K₁) (S : Finset (ℝ≥0∞ × ℝ≥0∞))
    (hS : ∀ pq ∈ S, scalingExponent pq.1 pq.2 < 0) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {a : Space} (ha : Disjoint K₁ (Metric.closedBall a r)) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      (∀ pq ∈ S, mixedNorm pq.1 pq.2 (fun z ↦ f z - f₁ z) < ENNReal.ofReal ε) ∧
      (∀ t : ℝ, ∀ x : Space, r < dist x a → f (t, x) = f₁ (t, x)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, r < dist x a →
        u (t, x) = u₁ (t, x) ∧ p (t, x) = p₁ (t, x)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        kineticEnergy u₁ t ≤ kineticEnergy u t ∧ kineticEnergy u t < kineticEnergy u₁ t + ε) ∧
      K ⊆ K₁ ∪ Metric.closedBall a r ∧
      ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∃ x : Space,
        t ∈ Ioo (0 : ℝ) 1 ∧ 1 - δ < t ∧ dist x a ≤ r ∧ M < ‖u (t, x)‖ := by
  obtain ⟨u₂, p₂, f₂, K₂, h₂, -, hf, hu, hK, hz⟩ :=
    exists_small_force_at hν S hS (lt_min hε hr) a
  have hK₂ : K₂ ⊆ Metric.closedBall a r :=
    hK.trans (Metric.closedBall_subset_closedBall (min_le_right ε r))
  have hd : Disjoint K₁ K₂ := ha.mono_right hK₂
  have hsum := h₁.add_candidate h₂ hd
  have hout {x : Space} (hx : r < dist x a) : x ∉ K₂ := fun h ↦
    (not_le.2 hx) (Metric.mem_closedBall.1 (hK₂ h))
  refine ⟨u₁ + u₂, p₁ + p₂, f₁ + f₂, K₁ ∪ K₂, hsum, hsum.no_global_solution hν,
    fun pq hpq ↦ ?_, fun t x hx ↦ ?_, fun t ht x hx ↦ ?_, fun t ht ↦ ?_,
    union_subset_union_right K₁ hK₂, fun M hM δ hδ ↦ ?_⟩
  · have hdiff : (fun z ↦ (f₁ + f₂) z - f₁ z) = f₂ :=
      funext fun z ↦ add_sub_cancel_left (f₁ z) (f₂ z)
    rw [hdiff]
    exact (hf pq hpq).trans_le (ENNReal.ofReal_le_ofReal (min_le_left ε r))
  · rw [Pi.add_apply, hz (t, x) ((min_le_right ε r).trans_lt hx), add_zero]
  · rw [Pi.add_apply, Pi.add_apply, eq_zero_of_notMem (h₂.velocity_support t ht) (hout hx),
      eq_zero_of_notMem (h₂.pressure_support t ht) (hout hx), add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨E₁, -, he₁⟩ := h₁.energy_bounded
    obtain ⟨E₂, -, he₂⟩ := h₂.energy_bounded
    obtain ⟨-, hE⟩ := kineticEnergy_add
      (eq_zero_or_eq_zero hd (h₁.velocity_support t ht) (h₂.velocity_support t ht))
      (he₁ t ht).1 (he₂ t ht).1
    rw [hE]
    exact ⟨le_add_of_nonneg_right (kineticEnergy_nonneg u₂ t),
      (add_lt_add_iff_left _).2 ((hu t ht).trans_le (min_le_left ε r))⟩
  · obtain ⟨t, x, ht, hnear, hx, hlarge⟩ := speed_add hd
      (fun s hs ↦ h₁.velocity_support s ⟨hs.1.le, hs.2⟩)
      (fun s hs ↦ h₂.velocity_support s ⟨hs.1.le, hs.2⟩) h₂.speed_unbounded hM hδ
    exact ⟨t, x, ht, hnear, Metric.mem_closedBall.1 (hK₂ hx), hlarge⟩

/-- **A second blowup in a disjoint ball, with a small change of the force above the critical
line.** Let `ν > 0` and let `FlowBeforeOne ν u₁ p₁ f₁ K₁`. Then for every finite set `S` of
exponent pairs `(p, q)` in `[0, ∞]²` with `scalingExponent p q < 0` and every `ε > 0` there are
fields `u`, `p`, a force `f` and a compact set `K` such that `(u, p)` has the properties of
Theorem 1.1 at viscosity `ν` with the force `f` and the compact set `K`, the force `f` has no
global smooth solution of bounded energy from rest, `‖f - f₁‖_{L^p_t L^q_x} < ε` for all pairs
in `S` (norms over all times), and there is an open set `U` of space that contains `K₁` such
that `f = f₁` on `ℝ × U`, `u = u₁` and `p = p₁` on `[0, 1) × U`, and the speed of `u` is
unbounded outside `U`: for all `M > 0` and `δ > 0` there are a time `t` in `(0, 1)` with
`1 - δ < t` and a point `x ∉ U` with `M < ‖u (t, x)‖`. So the new flow blows up where the given
flow is at rest. This is `exists_blowup_in_ball` for a ball of radius `ε` that does not meet `K₁`
(`exists_disjoint_closedBall`); `U` is the complement of that ball. -/
theorem exists_force_near {ν : ℝ} (hν : 0 < ν) {u₁ f₁ : VelocityField} {p₁ : PressureField}
    {K₁ : Set Space} (h₁ : FlowBeforeOne ν u₁ p₁ f₁ K₁) (S : Finset (ℝ≥0∞ × ℝ≥0∞))
    (hS : ∀ pq ∈ S, scalingExponent pq.1 pq.2 < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      (∀ pq ∈ S, mixedNorm pq.1 pq.2 (fun z ↦ f z - f₁ z) < ENNReal.ofReal ε) ∧
      ∃ U : Set Space, IsOpen U ∧ K₁ ⊆ U ∧
        (∀ t : ℝ, ∀ x ∈ U, f (t, x) = f₁ (t, x)) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ U, u (t, x) = u₁ (t, x) ∧ p (t, x) = p₁ (t, x)) ∧
        ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∃ x : Space,
          t ∈ Ioo (0 : ℝ) 1 ∧ 1 - δ < t ∧ x ∉ U ∧ M < ‖u (t, x)‖ := by
  obtain ⟨a, ha⟩ := exists_disjoint_closedBall h₁.support_compact.isBounded ε
  obtain ⟨u, p, f, K, hc, hno, hnorm, hf, hup, -, -, hspeed⟩ :=
    exists_blowup_in_ball hν h₁ S hS hε hε ha
  refine ⟨u, p, f, K, hc, hno, hnorm, {x : Space | ε < dist x a},
    isOpen_lt continuous_const (continuous_id.dist continuous_const), fun x hx ↦ ?_,
    fun t x hx ↦ hf t x hx, fun t ht x hx ↦ hup t ht x hx, fun M hM δ hδ ↦ ?_⟩
  · exact not_le.1 fun h ↦ Set.disjoint_left.1 ha hx (Metric.mem_closedBall.2 h)
  · obtain ⟨t, x, ht, hnear, hx, hlarge⟩ := hspeed M hM δ hδ
    exact ⟨t, x, ht, hnear, not_lt.2 hx, hlarge⟩

/-- **Next to a global solution: a force with blowup, close above the critical line.** Let
`ν > 0` and let `g` be a smooth force with compact support in positive time that has a global
smooth solution `s` of uniformly bounded energy from rest at viscosity `ν`, such that the
spatial slices of the velocity and of the pressure of `s` at the times of `[0, 1)` have their
supports in one compact set `K₁`. Then for every finite set `S` of exponent pairs `(p, q)` in
`[0, ∞]²` with `scalingExponent p q < 0` and every `ε > 0` there are fields `u`, `p`, a force
`f` and a compact set `K` such that `(u, p)` has the properties of Theorem 1.1 at viscosity `ν`
with the force `f` and the compact set `K`, the force `f` has no global smooth solution of
bounded energy from rest, `‖f - g‖_{L^p_t L^q_x} < ε` for all pairs in `S` (norms over all
times), and there is an open set `U` of space that contains `K₁` such that `f = g` on `ℝ × U`,
`u`, `p` are the velocity and the pressure of `s` on `[0, 1) × U`, and the speed of `u` is
unbounded outside `U`: for all `M > 0` and `δ > 0` there are a time `t` in `(0, 1)` with
`1 - δ < t` and a point `x ∉ U` with `M < ‖u (t, x)‖`. This is `exists_force_near` for the
flow of `FlowBeforeOne.of_global`. -/
theorem exists_force_near_global {ν : ℝ} (hν : 0 < ν) {g : VelocityField}
    (s : GlobalFiniteEnergySolution ν g) (hg : ContDiff ℝ ∞ g)
    (hgs : CompactPositiveTimeSupport g) {K₁ : Set Space} (hK : IsCompact K₁)
    (hu : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : Space ↦ s.velocity (t, x)) ⊆ K₁)
    (hp : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : Space ↦ s.pressure (t, x)) ⊆ K₁)
    (S : Finset (ℝ≥0∞ × ℝ≥0∞)) (hS : ∀ pq ∈ S, scalingExponent pq.1 pq.2 < 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      (∀ pq ∈ S, mixedNorm pq.1 pq.2 (fun z ↦ f z - g z) < ENNReal.ofReal ε) ∧
      ∃ U : Set Space, IsOpen U ∧ K₁ ⊆ U ∧
        (∀ t : ℝ, ∀ x ∈ U, f (t, x) = g (t, x)) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ U,
          u (t, x) = s.velocity (t, x) ∧ p (t, x) = s.pressure (t, x)) ∧
        ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∃ x : Space,
          t ∈ Ioo (0 : ℝ) 1 ∧ 1 - δ < t ∧ x ∉ U ∧ M < ‖u (t, x)‖ :=
  exists_force_near hν (FlowBeforeOne.of_global s hg hgs hK hu hp) S hS hε

/-! ## An instance: a stopped flow -/

/-- **A stopped flow is a `FlowBeforeOne`.** Let `(u, p)` have the properties of Theorem 1.1 at
viscosity `ν` with the force `f` and the compact set `K`, and let `c` be a smooth function of
time with `c = 1` until a time `T₁ > 0` and `c = 0` from a time `T₂ < 1` on. Then the stopped
fields `c u`, `c p` with the force `TimeCut.force c u f` and the compact set `K` are a
`FlowBeforeOne` at viscosity `ν`. They are a global smooth solution of bounded energy
(`NavierStokesR3.ProblemStatement.CandidateProperties.stopped`). -/
theorem flowBeforeOne_stopped {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}
    (hc : CandidateProperties ν u p f K) {c : ℝ → ℝ} (hcs : ContDiff ℝ ∞ c) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : T₂ < 1) (h1 : ∀ t ≤ T₁, c t = 1) (h0 : ∀ t, T₂ ≤ t → c t = 0) :
    FlowBeforeOne ν (TimeCut.cut c u) (TimeCut.cut c p) (TimeCut.force c u f) K :=
  FlowBeforeOne.of_global (hc.stopped hcs hT₂ h0)
    (TimeCut.force_contDiff hcs hT₁ hT₂ h1 h0 hc.velocity_smooth hc.force_smooth)
    (TimeCut.force_support (hcs.differentiable (by simp)) hT₁ h1 h0 hc.support_compact
      (fun t ht _ hx ↦ eq_zero_of_notMem
        (hc.velocity_support t ⟨hT₁.le.trans ht.1, ht.2.trans_lt hT₂⟩) hx) hc.force_support)
    hc.support_compact
    (fun t ht ↦ (TimeCut.tsupport_cut_subset c u t).trans (hc.velocity_support t ht))
    (fun t ht ↦ (TimeCut.tsupport_cut_subset c p t).trans (hc.pressure_support t ht))

/-- **A force with a global smooth solution and forces with blowup arbitrarily near it.** For every
viscosity `ν > 0` there are a smooth force `g` with compact support in positive time and a
global smooth solution `s` of uniformly bounded energy from rest for `g` at viscosity `ν` such
that:

* the velocity of `s` is not zero at some point at a positive time;
* every global smooth solution of uniformly bounded energy from rest for `g` at viscosity `ν`
  has the velocity of `s` at every time `t ≥ 0`;
* for every finite set `S` of exponent pairs `(p, q)` in `[0, ∞]²` with
  `scalingExponent p q < 0` and every `ε > 0` there are a point `a` of space, fields `u`, `p`,
  a force `f` and a compact set `K` such that `(u, p)` has the properties of Theorem 1.1 at
  viscosity `ν` with the force `f` and the compact set `K` (so its speed is unbounded as
  `t ↑ 1`), `f` has no global smooth solution of bounded energy from rest,
  `‖f - g‖_{L^p_t L^q_x} < ε` for all pairs in `S` (norms over all times), `f = g` at all
  points `(t, x)` with `dist x a > ε`, `u` and `p` are the velocity and the pressure of `s` at
  all points `(t, x)` with `0 ≤ t < 1` and `dist x a > ε`, the velocity of `s` vanishes at all
  points `(t, x)` with `t ≥ 0` and `dist x a ≤ ε`, and the speed of `u` is unbounded there: for
  all `M > 0` and `δ > 0` there are a time `t` in `(0, 1)` with `1 - δ < t` and a point `x`
  with `dist x a ≤ ε` and `M < ‖u (t, x)‖`.

In the proof `(g, s)` is a flow of Theorem 1.1 stopped between two times before the singular
time (`flowBeforeOne_stopped`), and the third clause is `exists_blowup_in_ball` for a ball that does
not meet the compact set of that flow.

Why it matters: the hypothesis of `exists_blowup_in_ball` holds for a flow that is regular at
all times and is not the fluid at rest. So forces with blowup lie arbitrarily near a force that
has a global smooth solution with a unique velocity, in the norms above the critical line.
Proof idea: the stopped flow is a global solution whose velocity has its support in one compact
set at all times `t ≥ 0`, which gives the uniqueness clause
(`GlobalFiniteEnergySolution.velocity_eq_of_compact`); it is stopped after a time at which the
velocity is not zero. -/
@[answers perturbation : construction]
theorem exists_global_force_near {ν : ℝ} (hν : 0 < ν) :
    ∃ g : VelocityField, ∃ s : GlobalFiniteEnergySolution ν g,
      ContDiff ℝ ∞ g ∧ CompactPositiveTimeSupport g ∧
      (∃ t : ℝ, ∃ x : Space, 0 < t ∧ s.velocity (t, x) ≠ 0) ∧
      (∀ v : GlobalFiniteEnergySolution ν g, ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
        v.velocity (t, x) = s.velocity (t, x)) ∧
      ∀ S : Finset (ℝ≥0∞ × ℝ≥0∞), (∀ pq ∈ S, scalingExponent pq.1 pq.2 < 0) →
      ∀ ε : ℝ, 0 < ε →
        ∃ a : Space, ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
        ∃ K : Set Space,
          CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
          (∀ pq ∈ S, mixedNorm pq.1 pq.2 (fun z ↦ f z - g z) < ENNReal.ofReal ε) ∧
          (∀ t : ℝ, ∀ x : Space, ε < dist x a → f (t, x) = g (t, x)) ∧
          (∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, ε < dist x a →
            u (t, x) = s.velocity (t, x) ∧ p (t, x) = s.pressure (t, x)) ∧
          (∀ t : ℝ, 0 ≤ t → ∀ x : Space, dist x a ≤ ε → s.velocity (t, x) = 0) ∧
          ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∃ x : Space,
            t ∈ Ioo (0 : ℝ) 1 ∧ 1 - δ < t ∧ dist x a ≤ ε ∧ M < ‖u (t, x)‖ := by
  obtain ⟨u, p, f, K, hc, -, -⟩ := breakdown_with_initial_rest ν hν
  obtain ⟨t₀, x₀, ht₀, -, hlarge⟩ := hc.speed_unbounded 1 one_pos 1 one_pos
  have h12 : t₀ < (t₀ + 1) / 2 := by linarith [ht₀.2]
  have h2 : (t₀ + 1) / 2 < 1 := by linarith [ht₀.2]
  have hcs := TimeCut.stop_contDiff t₀ ((t₀ + 1) / 2)
  have hone : ∀ t ≤ t₀, TimeCut.stop t₀ ((t₀ + 1) / 2) t = 1 := fun t ht ↦
    TimeCut.stop_eq_one h12 ht
  have hzero : ∀ t, (t₀ + 1) / 2 ≤ t → TimeCut.stop t₀ ((t₀ + 1) / 2) t = 0 := fun t ht ↦
    TimeCut.stop_eq_zero h12 ht
  have hreg := flowBeforeOne_stopped hc hcs ht₀.1 h2 hone hzero
  refine ⟨_, hc.stopped hcs h2 hzero, hreg.force_smooth, hreg.force_support,
    ⟨t₀, x₀, ht₀.1, ?_⟩, fun v t ht x ↦ ?_, fun S hS ε hε ↦ ?_⟩
  · have hval : (hc.stopped hcs h2 hzero).velocity (t₀, x₀) = u (t₀, x₀) :=
      TimeCut.cut_eq_self (hone t₀ le_rfl)
    rw [hval]
    exact norm_pos_iff.1 (zero_lt_one.trans hlarge)
  · exact ((hc.stopped hcs h2 hzero).velocity_eq_of_compact hν v hc.support_compact
      (fun r hr ↦ hc.stopped_support hcs h2 hzero hr) ht x).symm
  · obtain ⟨a, ha⟩ := exists_disjoint_closedBall hc.support_compact.isBounded ε
    obtain ⟨u', p', f', K', hc', hno, hnorm, hf, hup, -, -, hspeed⟩ :=
      exists_blowup_in_ball hν hreg S hS hε hε ha
    exact ⟨a, u', p', f', K', hc', hno, hnorm, hf, hup, fun t ht x hx ↦
      eq_zero_of_notMem (hc.stopped_support hcs h2 hzero ht)
        (Set.disjoint_right.1 ha (Metric.mem_closedBall.2 hx)), hspeed⟩

-- For a lattice vector the translate is the translate of the periodization.
example {V : Type*} [NormedAddCommGroup V] (g : SpaceTime → V)
    (n : PeriodicLocalization.Lattice) :
    translate (PeriodicLocalization.lattice n) g = PeriodicLocalization.translate g n :=
  rfl

-- `NavierStokes.PeriodicLocalization.residual_viscosity_congr` is a case of
-- `residual_congr_slices`: fields that agree near a point of space-time agree on the line of
-- times and on the slice of space through the point.
example (ν : ℝ) {u v : VelocityField} {p q : PressureField} {z : SpaceTime}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    navierStokesResidual ν u p z.1 z.2 = navierStokesResidual ν v q z.1 z.2 := by
  have h1 : (fun s : ℝ ↦ u (s, z.2)) =ᶠ[𝓝 z.1] fun s : ℝ ↦ v (s, z.2) :=
    hu.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have h2 : (fun y : Space ↦ u (z.1, y)) =ᶠ[𝓝 z.2] fun y : Space ↦ v (z.1, y) :=
    hu.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  have h3 : (fun y : Space ↦ p (z.1, y)) =ᶠ[𝓝 z.2] fun y : Space ↦ q (z.1, y) :=
    hp.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  exact residual_congr_slices ν h1 (Filter.Eventually.and h2 h3)

-- The premises are satisfiable for the norms of `L^1_t L^1_x` and `L^1_t L^2_x` together: both
-- pairs are above the critical line.
example {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) {u₁ f₁ : VelocityField} {p₁ : PressureField}
    {K₁ : Set Space} (h₁ : FlowBeforeOne ν u₁ p₁ f₁ K₁) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      mixedNorm 1 1 (fun z ↦ f z - f₁ z) < ENNReal.ofReal ε ∧
      mixedNorm 1 2 (fun z ↦ f z - f₁ z) < ENNReal.ofReal ε := by
  have hS : ∀ pq ∈ ({(1, 1), (1, 2)} : Finset (ℝ≥0∞ × ℝ≥0∞)),
      scalingExponent pq.1 pq.2 < 0 := by
    intro pq hpq
    rcases Finset.mem_insert.1 hpq with rfl | hpq
    · norm_num [scalingExponent]
    · rw [Finset.mem_singleton.1 hpq]
      norm_num [scalingExponent]
  obtain ⟨u, p, f, K, hc, hno, hn, -⟩ := exists_force_near hν h₁ _ hS hε
  exact ⟨u, p, f, K, hc, hno, hn (1, 1) (by simp), hn (1, 2) (by simp)⟩

end NavierStokes.Experiments.Superposition
