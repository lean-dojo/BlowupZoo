/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.Gap
import NavierStokes.Relax.Scaling
import NavierStokes.Robustness.AxisCurl
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# Time shifts of a forced blowup, the rest state, and agreement before a change of the force

## Motivation

What happens to a flow with blowup when its force is read from another time, is absent, or is
changed only after some time? The module answers this in three parts. Question `perturbation`
(Hou's first question; thought experiment `perturb`, option "time shift"): when are the fields
of a flow, read from another time, again a flow with blowup, and how far is the shifted force
from the force? Question `force` (Hou's second question; thought experiment `no-force`): what
does the fluid do without a force, and what does a flow with blowup do before its force starts?
Question `perturbation` again: what does a solution for a force that is changed only after some
time have in common with the flow?

Theorem 1.1 gives, for every viscosity `ν > 0`, a smooth force `f` of compact support in positive
time and a flow `(u, p)` from rest that is smooth for `0 ≤ t < 1` and has unbounded speed as
`t ↑ 1`. `NavierStokesR3.BlowupAt ν T` is this class with the singular time `T` in place of one
(`T = 1` is Theorem 1.1). The general statements hold for every flow of the class; the instances
for Theorem 1.1 use the flows with `NavierStokesR3.RefinedProperties`.

## The idea

The equations do not depend on the origin of time. So the velocity and the pressure of a flow,
read from a time `d` on, solve the equations with the force read from `d` on. What has to be
checked is the start of the new flow: it must start from rest, its force must have its support in
positive time, and the fields must be smooth at the new time zero. For an earlier start, `d ≥ 0`,
this holds exactly when `d` is before the singular time, the velocity vanishes at the time `d`
and the force starts after `d`. For a delay, `d ≤ 0`, the shifted fields read the old fields at
negative times, about which the class says nothing, so rest at these times is a hypothesis.

The other two parts are the comparison lemma of the paper (Lemma 10.5): two smooth flows with the
same force and the same initial velocity agree if one has compact support in space and the other
has bounded energy. A gradient in the force is absorbed by the pressure. Applied to the fluid at
rest, the lemma says that from rest and with a gradient force every smooth solution of bounded
energy stays at rest. Applied to a flow with blowup on a time slab that ends before the singular
time, it says that every such solution for a force that equals the force of the flow until a
time `T₁` has the velocity of the flow until `T₁`. For the flow itself this gives rest until its
force starts; its pressure then has zero gradient and compact support in space, so it vanishes
too.

A small shift in time changes a smooth force of compact support by little in every derivative,
because the derivatives are uniformly continuous. The shifted flow blows up at another time, so
before the earlier of the two singular times one velocity is bounded and the other is not.

The statements are elementary: the first follows from the definitions (its sharper form for
`ν > 0` also uses uniqueness), the other two from the comparison lemma
(`NavierStokesR3.Reduction.eq_on_Icc`).

## Main results

All in the namespace `NavierStokes.Experiments.Shift`. For a real `d`, the fields read from the
time `d` on are `u (d + s, x)` and `p (d + s, x)`, with the force `f (d + s, x)`
(`NavierStokesR3.Reduction.later`).

* **definition** `NavierStokes.Experiments.Shift.SlabSolution`: `SlabSolution ν T g v q` says
  that `(v, q)` is a smooth solution of the Navier-Stokes equations at viscosity `ν` with force
  `g` on the slab `[0, T] × ℝ³`, from rest, with uniformly bounded kinetic energy. The
  restriction of a global solution (`slabSolution_of_global`), a flow with blowup before its
  singular time (`slabSolution_of_blowupAt`) and the fluid at rest (`slabSolution_rest`) are
  instances.
* **all** `NavierStokes.Experiments.Shift.blowupAt_advance_iff`: an earlier start. For every
  flow with `BlowupAt ν T`, at any real viscosity, and every `d ≥ 0`: the fields read from the
  time `d` on have `BlowupAt ν (T - d)` with the same compact set if and only if `d < T`, the
  velocity vanishes at the time `d`, and the support of the force lies in the times `t > d`.
  Nothing is assumed on the pressure or at negative times.
* **all** `NavierStokes.Experiments.Shift.blowupAt_later`: both directions of the shift. For
  every flow with `BlowupAt ν T`, at any real viscosity: if `a ≤ 0 < b` and the velocity and the
  pressure vanish at the times of `[a, b)`, then for every `d` in `[a, b)` the fields read from
  the time `d` on have `BlowupAt ν (T - d)` with the same compact set. There is no hypothesis on
  the force: where the velocity and the pressure both vanish on an open set of space-time, the
  residual vanishes, and the force is the residual (`force_eq_zero_of_rest`). The rest of the
  velocity alone would not give it, because a gradient force is balanced by the pressure.
* **construction** `NavierStokes.Experiments.Shift.exists_later`: for every viscosity `ν > 0`
  there are fields with the properties of Theorem 1.1 and `RefinedProperties` such that for
  every real `d < 1 - 2^(-5 × 10⁶⁹)` the fields read from the time `d` on have
  `BlowupAt ν (1 - d)` with the same compact set, and the shifted force has no global smooth
  solution of uniformly bounded energy from rest. The witness is the flow of
  `NavierStokesR3.breakdown_refined`.
* **family** `NavierStokes.Experiments.Shift.exists_later_close`: for every flow of
  Theorem 1.1 with `RefinedProperties` at a viscosity `ν > 0`, every order `k` and every
  `ε > 0` there is `δ > 0` such that for every real `d` with `|d| < δ`: the fields read from
  the time `d` on have `BlowupAt ν (1 - d)`; the shifted force has no global smooth solution of
  bounded energy from rest; it is within `ε` of `f` in every derivative of order at most `k`, at
  every point of space-time; and if `d > 0`, the difference of the two velocities is unbounded
  at the times `0 < t < 1 - d`.
* **all** `NavierStokes.Experiments.Shift.rest_unique`: for `ν > 0` the zero force has a global
  smooth solution of uniformly bounded energy from rest, and every such solution has velocity
  zero at every time `t ≥ 0`. The pressure is not determined.
* **all** `NavierStokes.Experiments.Shift.nonempty_solution_of_potential`: for a potential `ψ`
  that is smooth on `[0, ∞) × ℝ³`, the force `∇ψ` has a global smooth solution of uniformly
  bounded energy from rest, at every real viscosity (in the proof: the fluid at rest with the
  pressure `ψ`). So the uniqueness statement for a gradient force is about a solution that exists.
* **all** `NavierStokes.Experiments.Shift.rest_of_force`: for `ν > 0` and every flow with
  `BlowupAt ν T`: if the force vanishes at the times of `(0, T₀)`, the velocity and the pressure
  vanish at the times of `[0, T₀)`.
* **all** `NavierStokes.Experiments.Shift.eq_before`: for `ν > 0`, every flow with
  `BlowupAt ν T` for the force `f` and every `T₁ < T`: a `SlabSolution` on the slab `[0, T₁]`
  whose force equals `f` plus the gradient of a smooth function at the times of `(0, T₁)` has
  the velocity of the flow on `[0, T₁] × ℝ³`. The existence of that solution is a hypothesis.
* **all** `NavierStokes.Experiments.Shift.velocity_eq_of_scale`: for every flow of Theorem 1.1
  at a viscosity `ν > 0`, every `Q > 0` and every force `g` that equals `f` at the times
  `0 < t < 1 - Q`: every global smooth solution of uniformly bounded energy for `g`, from rest,
  has the velocity `u` at the times `0 ≤ t ≤ 1 - Q`. The statement does not say that one exists.

## Relations

* Used from the earlier folders: the class `NavierStokesR3.BlowupAt`,
  `NavierStokesR3.blowupAt_one_iff` (for `T = 1` it is the class of Theorem 1.1) and
  `NavierStokesR3.BlowupAt.no_global_solution` (`NavierStokes/Relax/Scaling.lean`);
  `NavierStokesR3.Reduction.later_residual` (the equations do not depend on the origin of time),
  the comparison `NavierStokesR3.Reduction.eq_on_Icc` (Lemma 10.5 of the paper at every
  viscosity `ν > 0`), `NavierStokesR3.Reduction.residual_sub_potential` (a gradient force is
  absorbed by the pressure) and `NavierStokesR3.Reduction.nonempty_globalSolution_of_rest` (the
  fluid at rest is a global solution), all of `NavierStokes/Relax/Reduction.lean`;
  `NavierStokesR3.RefinedProperties` and `NavierStokesR3.breakdown_refined`
  (`NavierStokes/Robustness/Theorem.lean`).
* Generalized here: `force_eq_zero_of_rest` is
  `NavierStokesR3.ProblemStatement.CandidateProperties.force_eq_zero_of_rest` with a singular
  time `T` and rest at the times of an interval `[a, b)`, in place of `T = 1` and rest at all
  times `t < b`. `eq_before` is `NavierStokesR3.WholeSpaceUniqueness.candidate_unique_on_Icc`
  for `ν = 1`, `T = 1` and a zero potential.
* Inside the module, the time shift, for every real viscosity: `blowupAt_advance` is one
  direction of `blowupAt_advance_iff`. `blowupAt_delay` is the delay: if `d ≤ 0 < b` and the
  velocity and the pressure vanish at the times of `[d, b)`, the shifted fields have
  `BlowupAt ν (T - d)`; these conditions are sufficient, not necessary, and nothing is assumed
  on the force beyond `BlowupAt`. `blowupAt_later` is `blowupAt_advance` for `d ≥ 0`, with
  `force_eq_zero_of_rest`, and `blowupAt_delay` for `d < 0`. `blowupAt_later_of_rest` (a flow
  whose velocity and pressure vanish at all real times `t ≤ T₀`, `T₀ > 0`, and every `d < T₀`)
  is its case `a = min d 0`, `b = T₀`. The cases of Theorem 1.1: `later_of_refined` (a flow
  with `RefinedProperties`, every `d < 1 - 2^(-5 × 10⁶⁹)`) is a corollary of
  `blowupAt_later_of_rest`, and `later_of_initial_rest` (a flow at rest for `|t| ≤ 3/8`, every
  `-3/8 ≤ d < 3/8`) of `blowupAt_later`. `exists_later` is `later_of_refined` and
  `no_solution_of_refined` for the flow of `NavierStokesR3.breakdown_refined`.
  `exists_later_close` is `later_of_refined` with `exists_later_sub_le`: a small time shift
  changes a smooth field of compact support by at most `ε` in every derivative up to a given
  order.
* Inside the module, the comparison, for `ν > 0`: `SlabSolution.eq_of_gradient` says that two
  solutions on a slab whose forces differ by the gradient of a smooth function have the same
  velocity, if the slices of one of them are supported in one compact set. It is
  `NavierStokesR3.Reduction.eq_on_Icc` together with
  `NavierStokesR3.Reduction.residual_sub_potential`. `SlabSolution.eq_zero` is its case for the
  fluid at rest; `velocity_eq_zero_of_gradient`, `velocity_eq_zero_before`, `velocity_eq_zero`,
  `velocity_eq_zero_of_potential` and `rest_unique` are corollaries, and
  `nonempty_solution_of_potential` gives the solution for a gradient force, the fluid at rest
  with the potential as its pressure. `eq_before` is the case of `SlabSolution.eq_of_gradient`
  for a flow with blowup; `velocity_eq_before` and `velocity_eq_of_scale` are corollaries.
* Inside the module, a flow with blowup at `ν > 0`: `force_start_lt` (the force starts before
  the singular time), `velocity_eq_zero_of_force` (the uniqueness of the rest state, for the
  flow itself) and `pressure_eq_zero_of_force` give `rest_of_force`, the converse of
  `force_eq_zero_of_rest` at the times `t ≥ 0`. So the hypotheses of the shift reduce to those
  that the class does not give. If the velocity and the pressure vanish at the negative times
  of `[a, 0)` and the force at the times of `(0, b)`, every `d` in `[a, b)` is admissible
  (`blowupAt_later_of_force`). In particular every flow of the class can be started earlier by
  every `d ≥ 0` before the start of its force (`blowupAt_advance_of_force`, `exists_advance`
  with `exists_force_start`), and a delay needs the rest at negative times only
  (`blowupAt_delay_of_neg`). Under these hypotheses the shifted force has no
  `GlobalFiniteEnergySolution` (`no_solution_later`), and every `SlabSolution` for the shifted
  force on a slab `[0, T₁]` with `T₁ < T - d` has the shifted velocity (`eq_later`).
* Used later: `NavierStokes.Experiments.Relations.rest_iff_force_eq_zero` is `rest_of_force`
  and `force_eq_zero_of_rest` as one equivalence.
  `NavierStokes.Experiments.FlatCut.velocity_eq_of_cut` is a corollary of
  `velocity_eq_of_scale`. `NavierStokes.Experiments.FlatAverage.flat_change_not_decisive` uses
  `rest_unique`. `NavierStokes.Experiments.Dependence.exists_rate_later`, `exists_later_ne` and
  `exists_later_estimate` of the same module use `later_of_refined`.
  `NavierStokes.Precision.Depth.isStart_force` uses `velocity_eq_zero_of_force`.

## What stays open

None of these statements is a stability statement for a perturbed force. The time shift is the
orbit of one flow under the time translation, a symmetry of the equations: the shifted force is
the same force read from another time, and the shifted flow is the same flow. The statement on
the rest state is the uniqueness of one solution, the fluid at rest. The statement on agreement
is uniqueness before the forces differ. It says nothing about the times after `T₁`, and it does
not say that a solution for the changed force exists: for a force that equals `f` at the times
of `(0, T₁)` a global solution may or may not exist. For one such force it exists
(`NavierStokesR3.ProblemStatement.CandidateProperties.exists_stopped`; see the `example` after
`velocity_eq_of_scale`). No statement is made about general perturbations of the force. The
nearby forces of `exists_later_close` are exact time translates, and its two flows are compared
up to the earlier singular time, not on a fixed time interval that ends before time one.

The statements on the rest state and on agreement are statements in the comparison class of
Lemma 10.5: the competing solution is smooth, has uniformly bounded kinetic energy on all of
`ℝ³`, and starts from the same velocity (here: from rest). They are conditional on the existence
of the competing solution; for the zero force the fluid at rest is one. They identify only
velocities: with equal velocities the equations give the gradients of the pressures, so two
pressures can differ by a function of time, and by the potential when the forces differ by a
gradient. Separately, `pressure_eq_zero_of_force` proves that for `ν > 0` the pressure of a flow
with blowup vanishes before its force starts; it uses the compact support in space of that pressure.

The statements for every real viscosity (`blowupAt_delay`, `blowupAt_later`) assume that the
pressure vanishes at the times of `[0, b)`. This makes the shifted pressure smooth across the
time `0`; no weaker hypothesis of that kind is formulated. For `ν > 0` it is not needed
(`blowupAt_delay_of_neg`, `blowupAt_later_of_force`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Lemma 10.5: the comparison with a solution of compact support; Section 3.5 and
  Proposition 10.1, (10.2): the rest on an initial time interval.
-/

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.Experiments.Shift

open NavierStokesR3 NavierStokesR3.ProblemStatement NavierStokesR3.Reduction
open NavierStokes.ProblemStatement (spatialDivergence spatialDerivative pressureGradient)

variable {ν T a b d : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}

/-! ## A flow at rest on a time interval -/

/-- A flow with `BlowupAt ν T` whose velocity vanishes at the times of `[a, b)`, with `a ≤ 0`,
has `b < T`: the speed is unbounded before the time `T`. -/
theorem rest_lt (h : BlowupAt ν T u p f K) (ha : a ≤ 0)
    (hrest : ∀ t ∈ Ico a b, ∀ x : Space, u (t, x) = 0) : b < T := by
  obtain ⟨t, x, ht, -, hlarge⟩ := h.speed_unbounded 1 one_pos 1 one_pos
  by_contra hle
  rw [hrest t ⟨ha.trans ht.1.le, ht.2.trans_le (not_lt.1 hle)⟩ x, norm_zero] at hlarge
  exact absurd hlarge (not_lt.2 zero_le_one)

/-- At a time of an open interval `(a, b)` at whose times the velocity and the pressure vanish,
the Navier-Stokes residual vanishes, at every viscosity. -/
theorem residual_eq_zero_of_rest
    (hrest : ∀ t ∈ Ioo a b, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) {t : ℝ} (ht : t ∈ Ioo a b)
    (x : Space) : navierStokesResidual ν u p t x = 0 := by
  have hopen : Ioo a b ×ˢ (univ : Set Space) ∈ 𝓝 ((t, x) : SpaceTime) :=
    prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) univ_mem
  have hu : u =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
    filter_upwards [hopen] with w hw
    exact (hrest w.1 hw.1 w.2).1
  have hp : p =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
    filter_upwards [hopen] with w hw
    exact (hrest w.1 hw.1 w.2).2
  exact navierStokesResidual_eq_zero (z := (t, x)) hu hp

/-- **No force while velocity and pressure both vanish.** Let `(u, p)` be a flow with
`BlowupAt ν T` for the force `f` whose velocity and pressure vanish at the times of `[a, b)`,
with `a ≤ 0`. Then `f` vanishes at every time `t < b`: for `t ≤ 0` because the force has support
in positive time (a clause of `BlowupAt`), for `0 < t < b` because the force is the residual of
the flow, which vanishes where both fields vanish on an open set. The pressure is needed: where
only the velocity vanishes, the force is the gradient of the pressure. For `T = 1` and a flow at
rest at all times `t < b` this is `ProblemStatement.CandidateProperties.force_eq_zero_of_rest`.
`blowupAt_later` uses this lemma for its case `d ≥ 0`. -/
theorem force_eq_zero_of_rest (h : BlowupAt ν T u p f K) (ha : a ≤ 0)
    (hrest : ∀ t ∈ Ico a b, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) {t : ℝ} (ht : t < b)
    (x : Space) : f (t, x) = 0 := by
  rcases le_or_gt t 0 with h0 | h0
  · exact h.force_support.eq_zero_of_nonpos h0 x
  · have hT : b < T := rest_lt h ha fun t ht x ↦ (hrest t ht x).1
    rw [← h.navier_stokes t ⟨h0, ht.trans hT⟩ x]
    exact residual_eq_zero_of_rest (fun s hs y ↦ hrest s ⟨hs.1.le, hs.2⟩ y)
      ⟨ha.trans_lt h0, ht⟩ x

/-- A field that is smooth on `[0, T) × ℝ³` and vanishes at the times of `[a, b)`, with `0 < b`,
is smooth on `[a, T) × ℝ³`. -/
theorem contDiffOn_of_rest {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g (Ico (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hb : 0 < b) (hrest : ∀ t ∈ Ico a b, ∀ x : Space, g (t, x) = 0) :
    ContDiffOn ℝ ∞ g (Ico a T ×ˢ (univ : Set Space)) := by
  rintro ⟨t, x⟩ hz
  have hat : a ≤ t := hz.1.1
  have htT : t < T := hz.1.2
  rcases lt_or_ge t b with ht | ht
  · have hopen : {w : SpaceTime | w.1 < b} ∈ 𝓝 ((t, x) : SpaceTime) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds ht
    have heq : g =ᶠ[𝓝[Ico a T ×ˢ (univ : Set Space)] ((t, x) : SpaceTime)] fun _ ↦ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with w hw hw'
      exact hrest w.1 ⟨hw'.1.1, hw⟩ w.2
    exact contDiffWithinAt_const.congr_of_eventuallyEq heq (hrest t ⟨hat, ht⟩ x)
  · exact (hg.contDiffAt
      (prod_mem_nhds (Ico_mem_nhds (hb.trans_le ht) htT) univ_mem)).contDiffWithinAt

/-! ## The fields read from a later time on -/

/-- The time shift `(s, x) ↦ (d + s, x)` of space-time is smooth. -/
private theorem contDiff_shift (d : ℝ) : ContDiff ℝ ∞ fun z : SpaceTime ↦ (d + z.1, z.2) :=
  (contDiff_const.add contDiff_fst).prodMk contDiff_snd

/-- The divergence vanishes at a time at which the velocity vanishes identically. -/
private theorem spatialDivergence_eq_zero {t : ℝ} (h : ∀ x : Space, u (t, x) = 0) (x : Space) :
    spatialDivergence u t x = 0 := by
  have h0 : (fun y : Space ↦ u (t, y)) = fun _ ↦ 0 := funext h
  simp [spatialDivergence, spatialDerivative, h0]

/-- Let the spatial slices of a field `g` at the times of `[0, T)` be supported in a set `K`, and
let `g` vanish at the times of `[d, b)`, with `0 < b`. Then the slices of the shifted field
`g (d + s, x)` at the times `s` of `[0, T - d)` are supported in `K`. -/
private theorem tsupport_later_subset {V : Type*} [Zero V] {g : SpaceTime → V}
    (hg : ∀ t ∈ Ico (0 : ℝ) T, tsupport (fun x : Space ↦ g (t, x)) ⊆ K) (hb : 0 < b)
    (hrest : ∀ t ∈ Ico d b, ∀ x : Space, g (t, x) = 0) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) (T - d)) : tsupport (fun x : Space ↦ later d g (s, x)) ⊆ K := by
  rcases lt_or_ge (d + s) b with hlt | hge
  · have hz : (fun x : Space ↦ later d g (s, x)) = 0 :=
      funext fun x ↦ hrest (d + s) ⟨by linarith [hs.1], hlt⟩ x
    rw [tsupport_eq_empty_iff.2 hz]
    exact empty_subset K
  · exact hg (d + s) ⟨by linarith, by linarith [hs.2]⟩

/-- Let the kinetic energy of `u` be bounded uniformly at the times of `[0, T)` and let `u` vanish
at the times of `[d, b)`, with `0 < b`. Then the kinetic energy of the shifted velocity
`u (d + s, x)` is bounded uniformly at the times `s` of `[0, T - d)`, with the same bound. -/
private theorem energy_later (hu : UniformFiniteEnergy (Ico 0 T) u)
    (hrest : ∀ t ∈ Ico d b, ∀ x : Space, u (t, x) = 0) (hb : 0 < b) :
    UniformFiniteEnergy (Ico 0 (T - d)) (later d u) := by
  obtain ⟨E, hE, hu⟩ := hu
  refine ⟨E, hE, fun s hs ↦ ?_⟩
  rcases lt_or_ge (d + s) b with hlt | hge
  · have hz : ∀ x : Space, later d u (s, x) = 0 := fun x ↦
      hrest (d + s) ⟨by linarith [hs.1], hlt⟩ x
    exact ⟨by simp [SquareIntegrableAtTime, hz], by simpa [kineticEnergy, hz] using hE⟩
  · exact hu (d + s) ⟨by linarith, by linarith [hs.2]⟩

/-- A field that vanishes at every time `t < b` has its support in the times `t ≥ b`. -/
theorem le_of_mem_tsupport {V : Type*} [Zero V] {g : SpaceTime → V}
    (h0 : ∀ t : ℝ, t < b → ∀ x : Space, g (t, x) = 0) {z : SpaceTime} (hz : z ∈ tsupport g) :
    b ≤ z.1 := by
  have hclosed : IsClosed {w : SpaceTime | b ≤ w.1} :=
    isClosed_le continuous_const continuous_fst
  have hsupp : Function.support g ⊆ {w : SpaceTime | b ≤ w.1} := by
    intro w hw
    by_contra hlt
    have hlt' : w.1 < b := not_le.1 hlt
    exact hw (h0 w.1 hlt' w.2)
  exact closure_minimal hsupp hclosed hz

/-- A force with support in positive time that vanishes at the times of `(0, b)` has its support
in the times `t > d`, for every `d < b`. -/
theorem tsupport_subset_of_force_eq_zero {g : VelocityField} (hg : CompactPositiveTimeSupport g)
    (h0 : ∀ t ∈ Ioo (0 : ℝ) b, ∀ x : Space, g (t, x) = 0) (hd : d < b) :
    tsupport g ⊆ Ioi d ×ˢ (univ : Set Space) := fun _ hz ↦
  ⟨hd.trans_le (le_of_mem_tsupport (fun t ht x ↦ (le_or_gt t 0).elim
    (fun ht0 ↦ hg.eq_zero_of_nonpos ht0 x) fun ht0 ↦ h0 t ⟨ht0, ht⟩ x) hz), mem_univ _⟩

/-- **The shifted force keeps its support in positive time.** Let `g` have compact support, in
the times `t > d`. Then the shifted field `g (d + s, x)` has compact support in positive time. -/
theorem later_support {g : VelocityField} (hg : HasCompactSupport g)
    (hd : tsupport g ⊆ Ioi d ×ˢ (univ : Set Space)) : CompactPositiveTimeSupport (later d g) := by
  have hcont : Continuous fun z : SpaceTime ↦ (d + z.1, z.2) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hsub : tsupport (later d g) ⊆ (fun z : SpaceTime ↦ (z.1 - d, z.2)) '' tsupport g := by
    intro z hz
    have hz' : (d + z.1, z.2) ∈ tsupport g := tsupport_comp_subset_preimage g hcont hz
    exact ⟨_, hz', Prod.ext (add_sub_cancel_left d z.1) rfl⟩
  refine ⟨(hg.image ((continuous_fst.sub continuous_const).prodMk
    continuous_snd)).of_isClosed_subset (isClosed_tsupport _) hsub, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := hsub hz
  have hpos : 0 < w.1 - d := sub_pos.2 (hd hw).1
  exact ⟨hpos, mem_univ _⟩

/-- If the shifted field `g (d + s, x)` has its support in positive time, the support of `g`
lies in the times `t > d`. -/
theorem tsupport_subset_of_later {g : VelocityField}
    (hg : tsupport (later d g) ⊆ positiveTimeDomain) :
    tsupport g ⊆ Ioi d ×ˢ (univ : Set Space) := by
  have hcont : Continuous fun z : SpaceTime ↦ (z.1 - d, z.2) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hcomp : g = later d g ∘ fun z : SpaceTime ↦ (z.1 - d, z.2) := by
    funext z
    simp [later]
  intro z hz
  rw [hcomp] at hz
  have hpos : 0 < z.1 - d := (hg (tsupport_comp_subset_preimage (later d g) hcont hz)).1
  exact ⟨show d < z.1 by linarith, mem_univ _⟩

/-- Let the speed of `u` be unbounded as `t ↑ T`. Then for every real `d < T` the speed of the
shifted velocity `u (d + s, x)` is unbounded as `s ↑ T - d`. -/
theorem speedUnbounded_later (hu : SpeedUnboundedAt T u) (hd : d < T) :
    SpeedUnboundedAt (T - d) (later d u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hu M hM (min δ (T - d)) (lt_min hδ (sub_pos.2 hd))
  have h1 : min δ (T - d) ≤ δ := min_le_left _ _
  have h2 : min δ (T - d) ≤ T - d := min_le_right _ _
  refine ⟨t - d, x, ⟨by linarith, by linarith [ht.2]⟩, by linarith, ?_⟩
  have h3 : later d u (t - d, x) = u (t, x) := by
    simp only [later, add_sub_cancel]
  rwa [h3]

/-! ## The time shift of a flow with blowup -/

/-- **Starting a flow with blowup at a later time.** Let `(u, p)` be a flow with the properties
`BlowupAt ν T` for the force `f` and the compact set `K`, at any real viscosity `ν`, and let
`d ≥ 0`. The fields read from time `d` on, `u (d + s, x)` and `p (d + s, x)`, with the force
`f (d + s, x)`, have the properties `BlowupAt ν (T - d)` with the same compact set if and only
if `d < T`, the velocity vanishes at the time `d`, and the support of the force lies in the times
`t > d`. Nothing is assumed on the pressure, on the velocity at other times, or at negative
times.

Why it matters: this is the exact condition under which a flow with blowup can be started at a
later time, so the hypotheses of `blowupAt_advance` cannot be weakened.
Proof idea: the equations do not depend on the origin of time (`Reduction.later_residual`), so
every clause of `BlowupAt` for the shifted fields is the clause of the flow at the time `d + s`.
The start from rest and the support of the force in positive time are the two conditions. -/
@[answers perturbation : all]
theorem blowupAt_advance_iff (h : BlowupAt ν T u p f K) (hd : 0 ≤ d) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K ↔
      d < T ∧ (∀ x : Space, u (d, x) = 0) ∧ tsupport f ⊆ Ioi d ×ˢ (univ : Set Space) := by
  constructor
  -- necessity: the three conditions are read off the shifted flow
  · intro h'
    refine ⟨sub_pos.1 h'.pos, fun x ↦ ?_, tsupport_subset_of_later h'.force_support.2⟩
    have h0 := h'.zero_initial_velocity x
    simp only [later, add_zero] at h0
    exact h0
  -- sufficiency: each clause of the shifted flow is the clause of the flow at the time `d + s`
  · rintro ⟨hdT, hzero, hsupp⟩
    have hmem (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (T - d)) : d + s ∈ Ico (0 : ℝ) T :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmaps : MapsTo (fun z : SpaceTime ↦ (d + z.1, z.2))
        (Ico (0 : ℝ) (T - d) ×ˢ (univ : Set Space)) (Ico (0 : ℝ) T ×ˢ (univ : Set Space)) :=
      fun z hz ↦ ⟨hmem z.1 hz.1, mem_univ _⟩
    exact {
      velocity_smooth := h.velocity_smooth.comp (contDiff_shift d).contDiffOn hmaps
      pressure_smooth := h.pressure_smooth.comp (contDiff_shift d).contDiffOn hmaps
      support_compact := h.support_compact
      velocity_support := fun s hs ↦ h.velocity_support (d + s) (hmem s hs)
      pressure_support := fun s hs ↦ h.pressure_support (d + s) (hmem s hs)
      force_smooth := h.force_smooth.comp (contDiff_shift d)
      force_support := later_support h.force_support.1 hsupp
      zero_initial_velocity := fun x ↦ by
        change u (d + 0, x) = 0
        rw [add_zero]
        exact hzero x
      divergence_free := fun s hs x ↦ h.divergence_free (d + s) (hmem s hs) x
      navier_stokes := fun s hs x ↦ by
        rw [later_residual]
        exact h.navier_stokes (d + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x
      energy_bounded := by
        obtain ⟨E, hE, hu⟩ := h.energy_bounded
        exact ⟨E, hE, fun s hs ↦ hu (d + s) (hmem s hs)⟩
      speed_unbounded := speedUnbounded_later h.speed_unbounded hdT }

/-- **An earlier start.** Let `(u, p)` be a flow with the properties `BlowupAt ν T` for the force
`f` and the compact set `K`. Let `0 ≤ d < T`, let the velocity vanish at the time `d`, and let
the support of the force lie in the times `t > d`. Then the fields `u (d + s, x)`,
`p (d + s, x)` with the force `f (d + s, x)` have the properties `BlowupAt ν (T - d)` with the
same compact set. The hypotheses are necessary (`blowupAt_advance_iff`). -/
theorem blowupAt_advance (h : BlowupAt ν T u p f K) (hd : 0 ≤ d) (hdT : d < T)
    (hzero : ∀ x : Space, u (d, x) = 0) (hsupp : tsupport f ⊆ Ioi d ×ˢ (univ : Set Space)) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K :=
  (blowupAt_advance_iff h hd).2 ⟨hdT, hzero, hsupp⟩

/-- **A delay.** Let `(u, p)` be a flow with the properties `BlowupAt ν T` for the force `f` and
the compact set `K`, at any real viscosity `ν`. Let `d ≤ 0 < b` and let the velocity and the
pressure vanish at the times of `[d, b)`. Then the fields `u (d + s, x)`, `p (d + s, x)` with the
force `f (d + s, x)` have the properties `BlowupAt ν (T - d)` with the same compact set. The
shifted fields read `u` and `p` at the negative times of `[d, 0)`, about which `BlowupAt` says
nothing; the rest on `[0, b)` makes them smooth across the time `0`. Nothing is assumed on the
force. -/
theorem blowupAt_delay (h : BlowupAt ν T u p f K) (hd : d ≤ 0) (hb : 0 < b)
    (hrest : ∀ t ∈ Ico d b, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K := by
  have hu0 : ∀ t ∈ Ico d b, ∀ x : Space, u (t, x) = 0 := fun t ht x ↦ (hrest t ht x).1
  have hp0 : ∀ t ∈ Ico d b, ∀ x : Space, p (t, x) = 0 := fun t ht x ↦ (hrest t ht x).2
  have hmem (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (T - d)) : d + s ∈ Ico d T :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmaps : MapsTo (fun z : SpaceTime ↦ (d + z.1, z.2))
      (Ico (0 : ℝ) (T - d) ×ˢ (univ : Set Space)) (Ico d T ×ˢ (univ : Set Space)) :=
    fun z hz ↦ ⟨hmem z.1 hz.1, mem_univ _⟩
  exact {
    velocity_smooth :=
      (contDiffOn_of_rest h.velocity_smooth hb hu0).comp (contDiff_shift d).contDiffOn hmaps
    pressure_smooth :=
      (contDiffOn_of_rest h.pressure_smooth hb hp0).comp (contDiff_shift d).contDiffOn hmaps
    support_compact := h.support_compact
    velocity_support := fun s hs ↦ tsupport_later_subset h.velocity_support hb hu0 hs
    pressure_support := fun s hs ↦ tsupport_later_subset h.pressure_support hb hp0 hs
    force_smooth := h.force_smooth.comp (contDiff_shift d)
    force_support := later_support h.force_support.1 fun z hz ↦
      ⟨hd.trans_lt (h.force_support.2 hz).1, mem_univ _⟩
    zero_initial_velocity := fun x ↦ hu0 (d + 0) ⟨by linarith, by linarith⟩ x
    divergence_free := fun s hs x ↦ by
      change spatialDivergence u (d + s) x = 0
      rcases lt_or_ge (d + s) b with hlt | hge
      · exact spatialDivergence_eq_zero (hu0 (d + s) ⟨(hmem s hs).1, hlt⟩) x
      · exact h.divergence_free (d + s) ⟨by linarith, (hmem s hs).2⟩ x
    navier_stokes := fun s hs x ↦ by
      rw [later_residual]
      change navierStokesResidual ν u p (d + s) x = f (d + s, x)
      rcases lt_or_ge 0 (d + s) with hpos | hle
      · exact h.navier_stokes (d + s) ⟨hpos, by linarith [hs.2]⟩ x
      · rw [h.force_support.eq_zero_of_nonpos hle x]
        exact residual_eq_zero_of_rest (fun r hr y ↦ hrest r ⟨hr.1.le, hr.2⟩ y)
          ⟨by linarith [hs.1], by linarith⟩ x
    energy_bounded := energy_later h.energy_bounded hu0 hb
    speed_unbounded := speedUnbounded_later h.speed_unbounded (hd.trans_lt h.pos) }

/-- **The time shift of a flow with blowup.** Let `(u, p)` be a flow with the properties
`BlowupAt ν T` for the force `f` and the compact set `K`, at any real viscosity `ν`. Let
`a ≤ 0 < b` and let the velocity and the pressure vanish at the times of `[a, b)`. Then for
every `d` in `[a, b)` the fields read from time `d` on, `u (d + s, x)` and `p (d + s, x)`, with
the force `f (d + s, x)`, have the properties `BlowupAt ν (T - d)` with the same compact set. The
force vanishes at the times `t < b` by `force_eq_zero_of_rest`. For `d ≥ 0` this is
`blowupAt_advance`, for `d < 0` it is `blowupAt_delay`; each of the two has weaker hypotheses.
With `a = 0` nothing is assumed at negative times, and `0 ≤ d < b`.

Why it matters: one statement covers both directions of the shift, and the cases of Theorem 1.1
(`blowupAt_later_of_rest`, `later_of_initial_rest`) are its instances.
Proof idea: the two cases `d ≥ 0` and `d < 0` above. For `d ≥ 0` the rest gives the velocity
zero at the time `d` and, by `force_eq_zero_of_rest`, a force that starts after `d`. -/
theorem blowupAt_later (h : BlowupAt ν T u p f K) (ha : a ≤ 0) (hb : 0 < b)
    (hrest : ∀ t ∈ Ico a b, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) (hd : d ∈ Ico a b) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K := by
  rcases le_or_gt 0 d with h0 | h0
  · exact blowupAt_advance h h0 (hd.2.trans (rest_lt h ha fun t ht x ↦ (hrest t ht x).1))
      (fun x ↦ (hrest d hd x).1)
      (tsupport_subset_of_force_eq_zero h.force_support
        (fun t ht x ↦ force_eq_zero_of_rest h ha hrest ht.2 x) hd.2)
  · exact blowupAt_delay h h0.le hb fun t ht x ↦ hrest t ⟨hd.1.trans ht.1, ht.2⟩ x

/-- **The time shift of a flow that is at rest at all early times.** Let `(u, p)` be a flow with
the properties `BlowupAt ν T` for the force `f` and the compact set `K`, and let `T₀ > 0`. Let
the velocity and the pressure vanish at every real time `t ≤ T₀`, negative times included. Then
for every real `d < T₀` the fields `u (d + s, x)`, `p (d + s, x)` with the force `f (d + s, x)`
have the properties `BlowupAt ν (T - d)` with the same compact set. This is the case
`a = min d 0`, `b = T₀` of `blowupAt_later`. -/
theorem blowupAt_later_of_rest {T₀ : ℝ} (h : BlowupAt ν T u p f K) (hT₀ : 0 < T₀)
    (hrest : ∀ t : ℝ, t ≤ T₀ → ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) (hd : d < T₀) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K :=
  blowupAt_later h (min_le_right d 0) hT₀ (fun t ht x ↦ hrest t ht.2.le x)
    ⟨min_le_left d 0, hd⟩

/-! ## The flows of Theorem 1.1 -/

/-- The time `1 - 2^(-5 × 10⁶⁹)` of `RefinedProperties` is positive. -/
private theorem restTime_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) :=
  sub_pos.2 (zpow_lt_one_of_neg₀ one_lt_two (by norm_num))

/-- **The time shifts of a flow with `RefinedProperties`.** Let `(u, p, f)` have the properties
of Theorem 1.1 at a viscosity `ν` and `RefinedProperties`. Then for every real
`d < 1 - 2^(-5 × 10⁶⁹)` the fields `u (d + s, x)`, `p (d + s, x)` with the force `f (d + s, x)`
have the properties `BlowupAt ν (1 - d)`, with the same compact set. The hypothesis of
`blowupAt_later_of_rest` is the field `rest` of `RefinedProperties`, which covers all real times
before its cutoff, negative times included. -/
theorem later_of_refined (hc : CandidateProperties ν u p f K) (hr : RefinedProperties u p f)
    (hd : d < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ))) :
    BlowupAt ν (1 - d) (later d u) (later d p) (later d f) K :=
  blowupAt_later_of_rest (blowupAt_one_iff.2 hc) restTime_pos hr.rest hd

/-- Let `(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0` and
`RefinedProperties`. Then for every real `d < 1 - 2^(-5 × 10⁶⁹)` there is no global smooth
solution of uniformly bounded energy, from rest, for the shifted force `f (d + s, x)`. -/
theorem no_solution_of_refined (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    (hr : RefinedProperties u p f) (hd : d < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ))) :
    ¬ Nonempty (GlobalFiniteEnergySolution ν (later d f)) :=
  (later_of_refined hc hr hd).no_global_solution hν

/-- **The time shifts of a flow at rest for `|t| ≤ 3/8`.** Let `(u, p, f)` have the properties of
Theorem 1.1 at a viscosity `ν`, and let the velocity and the pressure vanish at the times `t`
with `|t| ≤ 3/8` (the conclusion of `NavierStokesR3.breakdown_with_initial_rest`). Then for
every `d` with `-3/8 ≤ d < 3/8` the fields `u (d + s, x)`, `p (d + s, x)` with the force
`f (d + s, x)` have the properties `BlowupAt ν (1 - d)`, with the same compact set. -/
theorem later_of_initial_rest (hc : CandidateProperties ν u p f K)
    (hrest : ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0)
    (hd : d ∈ Ico (-(3 / 8) : ℝ) (3 / 8)) :
    BlowupAt ν (1 - d) (later d u) (later d p) (later d f) K :=
  have h := blowupAt_one_iff.2 hc
  have hr : ∀ t ∈ Ico (-(3 / 8) : ℝ) (3 / 8), ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0 :=
    fun t ht x ↦ hrest t (abs_le.2 ⟨ht.1, ht.2.le⟩) x
  blowupAt_later h (by norm_num) (by norm_num) hr hd

/-- **The time shifts of the flow of Theorem 1.1.** For every viscosity `ν > 0` there are a
velocity `u`, a pressure `p`, a force `f` and a compact set `K` with the properties of
Theorem 1.1 and `RefinedProperties` such that for every real `d < 1 - 2^(-5 × 10⁶⁹)` the fields
`u (d + s, x)`, `p (d + s, x)` with the force `f (d + s, x)` have the properties
`BlowupAt ν (1 - d)` with the compact set `K`, and the shifted force has no global smooth
solution of uniformly bounded energy from rest. The fields are those of
`NavierStokesR3.breakdown_refined`; the statement holds for every flow with these properties
(`later_of_refined`, `no_solution_of_refined`).

Why it matters: the blowup of Theorem 1.1 can be moved to every time `1 - d > 2^(-5 × 10⁶⁹)` by
reading the force from another time. These forces are exact time translates of one force.
Proof idea: the flow of `breakdown_refined` is at rest, with zero pressure, at all real times
`t ≤ 1 - 2^(-5 × 10⁶⁹)`, so `blowupAt_later_of_rest` applies. A force whose flow blows up has no
global solution of the class (`BlowupAt.no_global_solution`). -/
@[answers perturbation : construction]
theorem exists_later (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧ RefinedProperties u p f ∧
      ∀ d : ℝ, d < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) →
        BlowupAt ν (1 - d) (later d u) (later d p) (later d f) K ∧
          ¬ Nonempty (GlobalFiniteEnergySolution ν (later d f)) := by
  obtain ⟨u, p, f, K, hc, -, hr⟩ := breakdown_refined ν hν
  exact ⟨u, p, f, K, hc, hr, fun d hd ↦
    ⟨later_of_refined hc hr hd, no_solution_of_refined hν hc hr hd⟩⟩

-- Two numerical instances for a flow with `RefinedProperties`: read from the time `1/2` on, it
-- blows up at the time `1 - 1/2`; delayed by `1`, it blows up at the time `1 - (-1) = 2`.
example (hc : CandidateProperties ν u p f K) (hr : RefinedProperties u p f) :
    BlowupAt ν (1 - 1 / 2) (later (1 / 2) u) (later (1 / 2) p) (later (1 / 2) f) K :=
  later_of_refined hc hr <| by
    have h : (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) < (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_lt_zpow_right₀ one_lt_two (by norm_num)
    rw [zpow_neg_one] at h
    linarith

example (hc : CandidateProperties ν u p f K) (hr : RefinedProperties u p f) :
    BlowupAt ν (1 - (-1)) (later (-1) u) (later (-1) p) (later (-1) f) K :=
  later_of_refined hc hr (by linarith [restTime_pos])

/-! ## Solutions on a time slab -/

/-- A smooth solution of bounded energy on the time slab `[0, T]`, from rest: the fields `(v, q)`
are smooth on `[0, T] × ℝ³`, the velocity vanishes at time `0`, is divergence free and solves the
Navier-Stokes equations at viscosity `ν` with the force `g` at the times of `(0, T)`, and its
kinetic energy on `ℝ³` is bounded uniformly at the times of `[0, T]`. These are the clauses of
`ProblemStatement.GlobalFiniteEnergySolution` on the slab: the comparison class of Lemma 10.5 of
the paper. Nothing is assumed on the support or the decay of the fields. -/
structure SlabSolution (ν T : ℝ) (g v : VelocityField) (q : PressureField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ v (Icc (0 : ℝ) T ×ˢ (univ : Set Space))
  pressure_smooth : ContDiffOn ℝ ∞ q (Icc (0 : ℝ) T ×ˢ (univ : Set Space))
  zero_initial_velocity : ∀ x : Space, v (0, x) = 0
  divergence_free : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence v t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν v q t x = g (t, x)
  energy_bounded : UniformFiniteEnergy (Icc (0 : ℝ) T) v

/-- A global smooth solution of bounded energy is a solution on every time slab `[0, T]`. -/
theorem slabSolution_of_global {g : VelocityField} (s : GlobalFiniteEnergySolution ν g) (T : ℝ) :
    SlabSolution ν T g s.velocity s.pressure :=
  have hsub : Icc (0 : ℝ) T ×ˢ (univ : Set Space) ⊆ futureDomain := fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  { velocity_smooth := s.velocity_smooth.mono hsub
    pressure_smooth := s.pressure_smooth.mono hsub
    zero_initial_velocity := s.zero_initial_velocity
    divergence_free := fun t ht x ↦ s.divergence_free t ht.1.le x
    navier_stokes := fun t ht x ↦ s.navier_stokes t ht.1 x
    energy_bounded := s.energy_bounded.mono fun _ ht ↦ ht.1 }

/-- A flow with `BlowupAt ν T` for the force `f` is a solution on every time slab `[0, T₁]` with
`T₁ < T`. -/
theorem slabSolution_of_blowupAt {T₁ : ℝ} (h : BlowupAt ν T u p f K) (hT₁ : T₁ < T) :
    SlabSolution ν T₁ f u p :=
  have hsub : Icc (0 : ℝ) T₁ ×ˢ (univ : Set Space) ⊆ Ico (0 : ℝ) T ×ˢ (univ : Set Space) :=
    fun _ hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT₁⟩, hz.2⟩
  { velocity_smooth := h.velocity_smooth.mono hsub
    pressure_smooth := h.pressure_smooth.mono hsub
    zero_initial_velocity := h.zero_initial_velocity
    divergence_free := fun t ht x ↦ h.divergence_free t ⟨ht.1.le, ht.2.trans hT₁⟩ x
    navier_stokes := fun t ht x ↦ h.navier_stokes t ⟨ht.1, ht.2.trans hT₁⟩ x
    energy_bounded := h.energy_bounded.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hT₁⟩ }

/-- The fluid at rest is a solution on every time slab for the zero force, at every viscosity. -/
theorem slabSolution_rest (ν T : ℝ) : SlabSolution ν T 0 (fun _ ↦ 0) (fun _ ↦ 0) where
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  zero_initial_velocity := fun _ ↦ rfl
  divergence_free := fun _ _ x ↦ spatialDivergence_eq_zero (fun _ ↦ rfl) x
  navier_stokes := fun t _ x ↦
    navierStokesResidual_eq_zero (z := (t, x)) EventuallyEq.rfl EventuallyEq.rfl
  energy_bounded := ⟨0, le_rfl, fun _ _ ↦
    ⟨by simp [SquareIntegrableAtTime], by simp [kineticEnergy]⟩⟩

/-- The gradient of the zero potential is zero: a case of `Reduction.potentialForce_eq_zero`. -/
private theorem potentialForce_zero (z : SpaceTime) : potentialForce (fun _ ↦ 0) z = 0 :=
  potentialForce_eq_zero fun hz ↦ by
    rw [show tsupport (fun _ : SpaceTime ↦ (0 : ℝ)) = ∅ from tsupport_eq_empty_iff.2 rfl] at hz
    exact notMem_empty z hz

/-- **Uniqueness on a slab, up to a gradient force.** Let `ν > 0`. Let `(u, p)` and `(v, q)` be
smooth solutions of bounded energy on the slab `[0, T]`, from rest, with forces `g` and `g'`.
Let the spatial slices of `u` at the times of `[0, T]` be supported in one compact set, and let
`g' = g + ∇ψ` at the times of `(0, T)` for a function `ψ` that is smooth on the slab. Then
`v = u` on `[0, T] × ℝ³`. Nothing is assumed on the support of `v`. The statement is conditional
on the existence of `(v, q)`, and the pressures are not compared. This is Lemma 10.5 of the paper
at viscosity `ν` (`Reduction.eq_on_Icc`) for the pressures `p` and `q - ψ`
(`Reduction.residual_sub_potential`). -/
theorem SlabSolution.eq_of_gradient {g g' v : VelocityField} {q ψ : PressureField}
    (hu : SlabSolution ν T g u p) (hν : 0 < ν) (hv : SlabSolution ν T g' v q) (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, g' (t, x) = g (t, x) + potentialForce ψ (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, v (t, x) = u (t, x) := by
  intro t ht x
  rcases ht.1.eq_or_lt with rfl | hpos
  · rw [hv.zero_initial_velocity, hu.zero_initial_velocity]
  refine (eq_on_Icc hν (hpos.trans_le ht.2) hu.velocity_smooth hv.velocity_smooth
    hu.pressure_smooth (hv.pressure_smooth.sub hψ) hK hsupp hv.energy_bounded hu.divergence_free
    hv.divergence_free (fun r hr y ↦ ?_)
    (fun y ↦ (hu.zero_initial_velocity y).trans (hv.zero_initial_velocity y).symm) t ht x).symm
  have hr' : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le⟩
  rw [residual_sub_potential ν v
      ((hv.pressure_smooth.contDiff_prodMk_right hr').differentiable (by simp) y)
      ((hψ.contDiff_prodMk_right hr').differentiable (by simp) y),
    hu.navier_stokes r hr y, hv.navier_stokes r hr y, hg r hr y, add_sub_cancel_right]

/-! ## The rest state -/

/-- **From rest, a gradient force gives rest.** Let `ν > 0` and let `(v, q)` be a smooth solution
of bounded energy on the slab `[0, T]`, from rest, with a force `g` that at the times of `(0, T)`
is the gradient of a function `ψ` that is smooth on the slab (for instance `g = 0`). Then `v = 0`
on `[0, T] × ℝ³`. This is a statement in the comparison class of Lemma 10.5 (smooth, uniformly
bounded energy on `ℝ³`, zero initial velocity); the pressure `q` is not determined. -/
theorem SlabSolution.eq_zero {g v : VelocityField} {q ψ : PressureField}
    (hv : SlabSolution ν T g v q) (hν : 0 < ν)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, g (t, x) = potentialForce ψ (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, v (t, x) = 0 :=
  (slabSolution_rest ν T).eq_of_gradient hν hv isCompact_empty
    (fun _ _ ↦ (tsupport_eq_empty_iff.2 rfl).subset) hψ
    fun t ht x ↦ (hg t ht x).trans (zero_add _).symm

/-- **A force that is a gradient until a time `T` gives rest until `T`.** Let `ν > 0` and let
the force `g` be, at the times of `(0, T)`, the gradient of a function `ψ` that is smooth on
`[0, T] × ℝ³`. Then every global smooth solution of uniformly bounded energy for `g`, from rest,
has velocity zero at the times of `[0, T]`. The statement is about the solutions of the class
`GlobalFiniteEnergySolution` and does not say that one exists; the pressure is not determined. -/
theorem velocity_eq_zero_of_gradient (hν : 0 < ν) {g : VelocityField} {ψ : PressureField}
    (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, g (t, x) = potentialForce ψ (t, x))
    (s : GlobalFiniteEnergySolution ν g) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, s.velocity (t, x) = 0 :=
  (slabSolution_of_global s T).eq_zero hν hψ hg

/-- **A solution from rest does not start before its force.** Let `ν > 0` and let the force `g`
vanish at the times of `(0, T)`. Then every global smooth solution of uniformly bounded energy
for `g`, from rest, has velocity zero at the times of `[0, T]`. The statement does not say that
such a solution exists, and the pressure is not determined. -/
theorem velocity_eq_zero_before (hν : 0 < ν) {g : VelocityField}
    (hg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, g (t, x) = 0)
    (s : GlobalFiniteEnergySolution ν g) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, s.velocity (t, x) = 0 :=
  velocity_eq_zero_of_gradient hν (ψ := fun _ ↦ 0) contDiffOn_const
    (fun t ht x ↦ (hg t ht x).trans (potentialForce_zero _).symm) s

/-- **Zero force and zero datum give the fluid at rest.** For `ν > 0`, every global smooth
solution of uniformly bounded energy for the zero force, from rest, has velocity zero at every
time `t ≥ 0`. The class is `GlobalFiniteEnergySolution`: smooth for `t ≥ 0`, kinetic energy on
`ℝ³` bounded uniformly in time, zero initial velocity. The pressure is not determined: it may be
any smooth function of time. -/
theorem velocity_eq_zero (hν : 0 < ν) (s : GlobalFiniteEnergySolution ν 0) {t : ℝ} (ht : 0 ≤ t)
    (x : Space) : s.velocity (t, x) = 0 :=
  velocity_eq_zero_before hν (T := t) (fun _ _ _ ↦ rfl) s t ⟨ht, le_rfl⟩ x

/-- For a potential `ψ` that is smooth on `[0, ∞) × ℝ³`, the force `∇ψ` has a global smooth
solution of uniformly bounded energy from rest, at every real viscosity. The statement is an
existence statement; in the proof the solution is the fluid at rest with the pressure `ψ`.

Why it matters: the uniqueness statement `velocity_eq_zero_of_potential` is about a solution that
exists.
Proof idea: with velocity zero the residual is the gradient of the pressure. -/
theorem nonempty_solution_of_potential (ν : ℝ) {ψ : PressureField}
    (hψ : ContDiffOn ℝ ∞ ψ futureDomain) :
    Nonempty (GlobalFiniteEnergySolution ν (potentialForce ψ)) :=
  ⟨{  velocity := fun _ ↦ 0
      pressure := ψ
      velocity_smooth := contDiffOn_const
      pressure_smooth := hψ
      zero_initial_velocity := fun _ ↦ rfl
      divergence_free := fun _ _ x ↦ spatialDivergence_eq_zero (fun _ ↦ rfl) x
      navier_stokes := fun t _ x ↦ by
        simp [navierStokesResidual, potentialForce,
          NavierStokes.ProblemStatement.temporalDerivative,
          NavierStokes.ProblemStatement.advection,
          NavierStokes.ProblemStatement.spatialLaplacian, spatialDerivative]
      energy_bounded := ⟨0, le_rfl, fun _ _ ↦
        ⟨by simp [SquareIntegrableAtTime], by simp [kineticEnergy]⟩⟩ }⟩

/-- **A gradient force and zero datum give the fluid at rest.** For `ν > 0` and a potential `ψ`
that is smooth on `[0, ∞) × ℝ³`, every global smooth solution of uniformly bounded energy for the
force `∇ψ`, from rest, has velocity zero at every time `t ≥ 0`. Such a solution exists
(`nonempty_solution_of_potential`). The pressure is not determined. -/
theorem velocity_eq_zero_of_potential (hν : 0 < ν) {ψ : PressureField}
    (hψ : ContDiffOn ℝ ∞ ψ futureDomain) (s : GlobalFiniteEnergySolution ν (potentialForce ψ))
    {t : ℝ} (ht : 0 ≤ t) (x : Space) : s.velocity (t, x) = 0 :=
  velocity_eq_zero_of_gradient hν (T := t) (hψ.mono fun _ hz ↦ ⟨hz.1.1, hz.2⟩)
    (fun _ _ _ ↦ rfl) s t ⟨ht, le_rfl⟩ x

/-- **Without force every solution from rest has zero velocity.** For `ν > 0` the zero force has
a global smooth solution of uniformly bounded energy from rest
(`Reduction.nonempty_globalSolution_of_rest`), and every such solution has velocity zero at every
time `t ≥ 0`. Uniqueness is in the class `GlobalFiniteEnergySolution` and for the velocity; the
pressure of such a solution is a function of time only, and is not determined.

Why it matters: the force cannot simply be removed. From rest and without a force a smooth flow
of bounded energy does not move, so the blowup of Theorem 1.1 needs its force.
Proof idea: the fluid at rest is a solution with compact support in space, and the comparison of
Lemma 10.5 identifies the velocity of every solution of the class with it (`velocity_eq_zero`). -/
@[answers force : all]
theorem rest_unique (hν : 0 < ν) :
    Nonempty (GlobalFiniteEnergySolution ν 0) ∧
      ∀ s : GlobalFiniteEnergySolution ν 0, ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
        s.velocity (t, x) = 0 :=
  ⟨nonempty_globalSolution_zero.1 (nonempty_globalSolution_of_rest ν fun _ ↦ rfl),
    fun s _ ht x ↦ velocity_eq_zero hν s ht x⟩

/-! ## Agreement before a change of the force -/

/-- **Agreement before a change of the force, on a slab.** Let `ν > 0`, let `(u, p)` be a flow
with `BlowupAt ν T` for the force `f`, and let `T₁ < T`. Let `(v, q)` be a smooth solution of
bounded energy on the slab `[0, T₁]`, from rest, with a force `g` such that `g = f + ∇ψ` at the
times of `(0, T₁)`, for a function `ψ` that is smooth on the slab. Then `v = u` on
`[0, T₁] × ℝ³`. The competing solution is in the comparison class of Lemma 10.5 (smooth,
uniformly bounded energy on `ℝ³`, zero initial velocity), and the statement is conditional on
its existence. Nothing is said about later times, and the pressures are not compared. For
`ν = 1`, `T = 1` and `ψ = 0` this is `WholeSpaceUniqueness.candidate_unique_on_Icc`.

Why it matters: a change of the force after the time `T₁`, or by a gradient, does not change
the velocity before `T₁`, in this class of solutions.
Proof idea: before its singular time the flow with blowup is a solution on the slab with compact
support in space, and `SlabSolution.eq_of_gradient` compares it with the other solution. -/
theorem eq_before {T₁ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K) (hT₁ : T₁ < T)
    {g v : VelocityField} {q ψ : PressureField} (hv : SlabSolution ν T₁ g v q)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) T₁ ×ˢ (univ : Set Space)))
    (hg : ∀ t ∈ Ioo (0 : ℝ) T₁, ∀ x : Space, g (t, x) = f (t, x) + potentialForce ψ (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T₁, ∀ x : Space, v (t, x) = u (t, x) :=
  (slabSolution_of_blowupAt h hT₁).eq_of_gradient hν hv h.support_compact
    (fun t ht ↦ h.velocity_support t ⟨ht.1, ht.2.trans_lt hT₁⟩) hψ hg

/-- **Agreement before a change of the force.** Let `ν > 0`, let `(u, p)` be a flow with
`BlowupAt ν T` for the force `f` (for `T = 1`: a flow of Theorem 1.1), and let `T₁ < T`. Let `g`
be a force with `g (t, x) = f (t, x)` at the times `0 < t < T₁`. Then every global smooth
solution of uniformly bounded energy for `g`, from rest, has the velocity `u` at the times of
`[0, T₁]`. The statement is about the solutions of the class `GlobalFiniteEnergySolution` and
does not say that one exists. Nothing is said about the times after `T₁`, and the pressures are
not compared. -/
theorem velocity_eq_before {T₁ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K) (hT₁ : T₁ < T)
    {g : VelocityField} (hg : ∀ t ∈ Ioo (0 : ℝ) T₁, ∀ x : Space, g (t, x) = f (t, x))
    (v : GlobalFiniteEnergySolution ν g) :
    ∀ t ∈ Icc (0 : ℝ) T₁, ∀ x : Space, v.velocity (t, x) = u (t, x) :=
  eq_before hν h hT₁ (slabSolution_of_global v T₁) (ψ := fun _ ↦ 0) contDiffOn_const
    fun t ht x ↦ by rw [potentialForce_zero, add_zero, hg t ht x]

/-- **A force changed within the distance `Q` of the singular time.** Let `(u, p, f)` have the
properties of Theorem 1.1 at a viscosity `ν > 0`, let `Q > 0`, and let `g` be a force with
`g (t, x) = f (t, x)` at the times `t > 0` with `1 - t > Q`. Then every global smooth solution of
uniformly bounded energy for `g`, from rest, has the velocity `u` at the times `t ≥ 0` with
`1 - t ≥ Q`: the closed interval, by continuity. The statement is about the solutions of the
class `GlobalFiniteEnergySolution` and does not say that one exists. Nothing is said about the
times with `1 - t < Q`, and the pressures are not compared.

Why it matters: a change of the force within the distance `Q` of the singular time cannot
change the velocity before that, in this class.
`NavierStokes.Experiments.FlatCut.velocity_eq_of_cut` is this statement for a force that is cut
near the singular point.
Proof idea: `velocity_eq_before` with `T₁ = 1 - Q`, which is the comparison of Lemma 10.5 on the
slab `[0, 1 - Q]`. -/
@[answers perturbation : all]
theorem velocity_eq_of_scale {Q : ℝ} (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    (hQ : 0 < Q) {g : VelocityField}
    (hg : ∀ t : ℝ, 0 < t → Q < 1 - t → ∀ x : Space, g (t, x) = f (t, x))
    (v : GlobalFiniteEnergySolution ν g) {t : ℝ} (ht0 : 0 ≤ t) (ht : Q ≤ 1 - t) (x : Space) :
    v.velocity (t, x) = u (t, x) :=
  velocity_eq_before hν (blowupAt_one_iff.2 hc) (T₁ := 1 - Q) (by linarith)
    (fun s hs y ↦ hg s hs.1 (by linarith [hs.2]) y) v t ⟨ht0, by linarith⟩ x

-- The hypotheses of `velocity_eq_before` hold for some force with a global solution: for a flow
-- of Theorem 1.1 and times `0 < T₁ < T₂ < 1`, the force of the flow stopped between `T₁` and `T₂`
-- (`CandidateProperties.exists_stopped`) equals `f` until `T₁` and has a global solution.
example (hc : CandidateProperties ν u p f K) {T₁ T₂ : ℝ} (h0 : 0 < T₁) (h12 : T₁ < T₂)
    (h2 : T₂ < 1) :
    ∃ g : VelocityField, (∀ t ∈ Ioo (0 : ℝ) T₁, ∀ x : Space, g (t, x) = f (t, x)) ∧
      Nonempty (GlobalFiniteEnergySolution ν g) := by
  obtain ⟨g, -, -, hgf, -, s, -⟩ := hc.exists_stopped h0 h12 h2
  exact ⟨g, fun t ht x ↦ hgf t ht.2.le x, ⟨s⟩⟩

/-! ## A flow with blowup does not start before its force -/

/-- For `ν > 0`, a flow with `BlowupAt ν T` whose force vanishes at the times of `(0, T₁)`, with
`T₁ < T`, has velocity zero at the times of `[0, T₁]`. -/
private theorem velocity_eq_zero_of_force_aux {T₁ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hT₁ : T₁ < T) (hforce : ∀ t ∈ Ioo (0 : ℝ) T₁, ∀ x : Space, f (t, x) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T₁, ∀ x : Space, u (t, x) = 0 :=
  (slabSolution_of_blowupAt h hT₁).eq_zero hν (ψ := fun _ ↦ 0) contDiffOn_const
    fun t ht x ↦ (hforce t ht x).trans (potentialForce_zero _).symm

/-- **The force starts before the singular time.** For `ν > 0`, if the force of a flow with
`BlowupAt ν T` vanishes at the times of `(0, T₀)`, then `T₀ < T`. -/
theorem force_start_lt {T₀ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) T₀, ∀ x : Space, f (t, x) = 0) : T₀ < T := by
  obtain ⟨t, x, ht, -, hlarge⟩ := h.speed_unbounded 1 one_pos 1 one_pos
  by_contra hle
  have hzero := velocity_eq_zero_of_force_aux hν h ht.2
    (fun s hs y ↦ hforce s ⟨hs.1, hs.2.trans (ht.2.trans_le (not_lt.1 hle))⟩ y) t
    ⟨ht.1.le, le_rfl⟩ x
  rw [hzero, norm_zero] at hlarge
  exact absurd hlarge (not_lt.2 zero_le_one)

/-- **A flow with blowup does not start before its force.** For `ν > 0`, if the force of a flow
with `BlowupAt ν T` vanishes at the times of `(0, T₀)`, the velocity vanishes at the times of
`[0, T₀]`. This is the uniqueness of the rest state (`SlabSolution.eq_zero`) for the flow itself.
For the pressure see `pressure_eq_zero_of_force`. -/
theorem velocity_eq_zero_of_force {T₀ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) T₀, ∀ x : Space, f (t, x) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T₀, ∀ x : Space, u (t, x) = 0 :=
  velocity_eq_zero_of_force_aux hν h (force_start_lt hν h hforce) hforce

/-- **For `ν > 0` a flow with blowup can be started at any time before its force starts.** Let
`(u, p)` be a flow with `BlowupAt ν T` for the force `f`, at a viscosity `ν > 0`, and let the
force vanish at the times of `(0, T₀)`. Then for every `d` with `0 ≤ d < T₀` the fields
`u (d + s, x)`, `p (d + s, x)` with the force `f (d + s, x)` have the properties
`BlowupAt ν (T - d)` with the same compact set. No hypothesis on the velocity or the pressure is
needed. -/
theorem blowupAt_advance_of_force {T₀ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) T₀, ∀ x : Space, f (t, x) = 0) (hd : d ∈ Ico (0 : ℝ) T₀) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K :=
  blowupAt_advance h hd.1 (hd.2.trans (force_start_lt hν h hforce))
    (velocity_eq_zero_of_force hν h hforce d ⟨hd.1, hd.2.le⟩)
    (tsupport_subset_of_force_eq_zero h.force_support hforce hd.2)

/-- A force with compact support in positive time vanishes at every time before some positive
time. -/
theorem exists_force_start {g : VelocityField} (hg : CompactPositiveTimeSupport g) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, t < T₀ → ∀ x : Space, g (t, x) = 0 := by
  rcases (tsupport g).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun t _ x ↦ image_eq_zero_of_notMem_tsupport ?_⟩
    rw [he]
    exact notMem_empty _
  · obtain ⟨z, hz, hmin⟩ := hg.1.exists_isMinOn hne continuous_fst.continuousOn
    exact ⟨z.1, (hg.2 hz).1, fun t ht x ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
      absurd (isMinOn_iff.1 hmin (t, x) hmem) (not_le.2 ht)⟩

/-- **Every flow with blowup can be started earlier.** For `ν > 0` and every flow `(u, p)` with
`BlowupAt ν T` for the force `f` there is `T₀ > 0` such that for every `d` with `0 ≤ d < T₀` the
fields `u (d + s, x)`, `p (d + s, x)` with the force `f (d + s, x)` have the properties
`BlowupAt ν (T - d)` with the same compact set. The number `T₀` is a time before which the force
vanishes; it is not computed. -/
theorem exists_advance (hν : 0 < ν) (h : BlowupAt ν T u p f K) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ d ∈ Ico (0 : ℝ) T₀,
      BlowupAt ν (T - d) (later d u) (later d p) (later d f) K := by
  obtain ⟨T₀, hT₀, hf⟩ := exists_force_start h.force_support
  exact ⟨T₀, hT₀, fun d hd ↦ blowupAt_advance_of_force hν h (fun t ht x ↦ hf t ht.2 x) hd⟩

/-! ## The pressure before the force starts -/

/-- At a point near which the velocity vanishes, the residual is the gradient of the pressure,
at every viscosity. -/
private theorem residual_eq_pressureGradient {z : SpaceTime} (hu : u =ᶠ[𝓝 z] fun _ ↦ 0) :
    navierStokesResidual ν u p z.1 z.2 = pressureGradient p z.1 z.2 := by
  unfold navierStokesResidual
  rw [NavierStokes.ResidualRegularity.temporalDerivative_congr hu,
    NavierStokes.ResidualRegularity.advection_congr hu,
    NavierStokes.ResidualRegularity.spatialLaplacian_congr hu]
  simp [NavierStokes.ProblemStatement.temporalDerivative, NavierStokes.ProblemStatement.advection,
    NavierStokes.ProblemStatement.spatialLaplacian, spatialDerivative]

/-- A spatial slice of a pressure that is differentiable, has zero gradient at every point and
has its support in a compact set is zero. -/
private theorem eq_zero_of_pressureGradient_eq_zero {q : PressureField} {t : ℝ}
    (hq : Differentiable ℝ fun y : Space ↦ q (t, y))
    (hgrad : ∀ x : Space, pressureGradient q t x = 0) (hK : IsCompact K)
    (hsupp : tsupport (fun y : Space ↦ q (t, y)) ⊆ K) (x : Space) : q (t, x) = 0 := by
  have hfd : ∀ y : Space, fderiv ℝ (fun y : Space ↦ q (t, y)) y = 0 := by
    intro y
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    have h := AxisCurl.pressureGradient_apply q t y j
    rw [hgrad y] at h
    simpa [NavierStokes.ProblemStatement.coordinateVector] using h.symm
  obtain ⟨x₀, hx₀⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
  have h0 : q (t, x₀) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y : Space ↦ q (t, y)) fun h ↦ hx₀ (hsupp h)
  exact (is_const_of_fderiv_eq_zero hq hfd x x₀).trans h0

/-- **The pressure vanishes until the force starts.** For `ν > 0`, if the force of a flow with
`BlowupAt ν T` vanishes at the times of `(0, T₀)`, the pressure vanishes at the times of
`[0, T₀)`: the velocity vanishes there (`velocity_eq_zero_of_force`), so the gradient of the
pressure is the force, which is zero, and the pressure has compact support in space; at the time
`0` by continuity. -/
theorem pressure_eq_zero_of_force {T₀ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) T₀, ∀ x : Space, f (t, x) = 0) :
    ∀ t ∈ Ico (0 : ℝ) T₀, ∀ x : Space, p (t, x) = 0 := by
  have hT : T₀ < T := force_start_lt hν h hforce
  have hu := velocity_eq_zero_of_force hν h hforce
  have hopen : ∀ t ∈ Ioo (0 : ℝ) T₀, ∀ x : Space, p (t, x) = 0 := by
    intro t ht x
    have htT : t ∈ Ico (0 : ℝ) T := ⟨ht.1.le, ht.2.trans hT⟩
    have hgrad : ∀ y : Space, pressureGradient p t y = 0 := by
      intro y
      have hu0 : u =ᶠ[𝓝 ((t, y) : SpaceTime)] fun _ ↦ 0 := by
        filter_upwards [prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) univ_mem] with w hw
        exact hu w.1 ⟨hw.1.1.le, hw.1.2.le⟩ w.2
      exact (residual_eq_pressureGradient (z := (t, y)) hu0).symm.trans
        ((h.navier_stokes t ⟨ht.1, htT.2⟩ y).trans (hforce t ht y))
    exact eq_zero_of_pressureGradient_eq_zero
      ((h.pressure_smooth.contDiff_prodMk_right htT).differentiable (by simp)) hgrad
      h.support_compact (h.pressure_support t htT) x
  intro t ht x
  rcases ht.1.eq_or_lt with rfl | hpos
  · have hT₀ : 0 < T₀ := ht.2
    have hc : ContinuousWithinAt (fun s : ℝ ↦ p (s, x)) (Ioo 0 T₀) 0 := by
      have h1 : ContinuousOn (fun s : ℝ ↦ p (s, x)) (Ico 0 T) :=
        h.pressure_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, mem_univ _⟩
      exact (h1 0 ⟨le_rfl, h.pos⟩).mono fun s hs ↦ ⟨hs.1.le, hs.2.trans hT⟩
    have h2 := hc.tendsto
    rw [nhdsWithin_Ioo_eq_nhdsGT hT₀] at h2
    have h3 : Tendsto (fun s : ℝ ↦ p (s, x)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hT₀] with s hs
        exact (hopen s hs x).symm)
    exact tendsto_nhds_unique h2 h3
  · exact hopen t ⟨hpos, ht.2⟩ x

/-- **For `ν > 0` a flow with blowup is at rest until its force starts.** If the force of a flow
with `BlowupAt ν T`, `ν > 0`, vanishes at the times of `(0, T₀)`, the velocity and the pressure
vanish at the times of `[0, T₀)`. This is the converse of `force_eq_zero_of_rest` at the
nonnegative times.

Why it matters: the motion of a flow with blowup starts with its force and not before, so the
time at which the force starts is the time at which the flow starts.
Proof idea: the velocity vanishes because the rest state is unique, applied to the flow itself
(`velocity_eq_zero_of_force`). Then the gradient of the pressure is the force, which is zero,
and the pressure has compact support in space (`pressure_eq_zero_of_force`). -/
@[answers force : all]
theorem rest_of_force {T₀ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) T₀, ∀ x : Space, f (t, x) = 0) :
    ∀ t ∈ Ico (0 : ℝ) T₀, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0 := fun t ht x ↦
  ⟨velocity_eq_zero_of_force hν h hforce t ⟨ht.1, ht.2.le⟩ x,
    pressure_eq_zero_of_force hν h hforce t ht x⟩

/-- **For `ν > 0` a delay needs the rest at negative times only.** Let `(u, p)` be a flow with
`BlowupAt ν T` for the force `f`, at a viscosity `ν > 0`. Let `d ≤ 0` and let the velocity and
the pressure vanish at the negative times of `[d, 0)`. Then the fields `u (d + s, x)`,
`p (d + s, x)` with the force `f (d + s, x)` have the properties `BlowupAt ν (T - d)` with the
same compact set. -/
theorem blowupAt_delay_of_neg (hν : 0 < ν) (h : BlowupAt ν T u p f K) (hd : d ≤ 0)
    (hrest : ∀ t ∈ Ico d 0, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K := by
  obtain ⟨T₀, hT₀, hf⟩ := exists_force_start h.force_support
  have hr := rest_of_force hν h fun t ht x ↦ hf t ht.2 x
  exact blowupAt_delay h hd hT₀ fun t ht x ↦
    (lt_or_ge t 0).elim (fun h0 ↦ hrest t ⟨ht.1, h0⟩ x) fun h0 ↦ hr t ⟨h0, ht.2⟩ x

/-- **The time shift at a positive viscosity.** Let `(u, p)` be a flow with `BlowupAt ν T` for
the force `f`, at a viscosity `ν > 0`. Let the velocity and the pressure vanish at the negative
times of `[a, 0)` (no condition if `a ≥ 0`), and let the force vanish at the times of `(0, b)`.
Then for every `d` in `[a, b)` the fields `u (d + s, x)`, `p (d + s, x)` with the force
`f (d + s, x)` have the properties `BlowupAt ν (T - d)` with the same compact set. Compared with
`blowupAt_later`, nothing is assumed on the velocity and the pressure at the times `t ≥ 0`. -/
theorem blowupAt_later_of_force (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hrest : ∀ t ∈ Ico a 0, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) b, ∀ x : Space, f (t, x) = 0) (hd : d ∈ Ico a b) :
    BlowupAt ν (T - d) (later d u) (later d p) (later d f) K := by
  rcases le_or_gt 0 d with h0 | h0
  · exact blowupAt_advance_of_force hν h hforce ⟨h0, hd.2⟩
  · exact blowupAt_delay_of_neg hν h h0.le fun t ht x ↦ hrest t ⟨hd.1.trans ht.1, ht.2⟩ x

/-- **The shifted force has no global solution.** Let `(u, p)` be a flow with `BlowupAt ν T` for
the force `f`, at a viscosity `ν > 0`. Let the velocity and the pressure vanish at the negative
times of `[a, 0)` and the force at the times of `(0, b)`. Then for every `d` in `[a, b)` there is
no global smooth solution of uniformly bounded energy, from rest, for the shifted force
`f (d + s, x)`. -/
theorem no_solution_later (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hrest : ∀ t ∈ Ico a 0, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) b, ∀ x : Space, f (t, x) = 0) (hd : d ∈ Ico a b) :
    ¬ Nonempty (GlobalFiniteEnergySolution ν (later d f)) :=
  (blowupAt_later_of_force hν h hrest hforce hd).no_global_solution hν

/-- **Every solution for the shifted force has the shifted velocity.** Let `ν > 0` and let
`(u, p)` be a flow with `BlowupAt ν T` for the force `f`. Let the velocity and the pressure
vanish at the negative times of `[a, 0)` and the force at the times of `(0, b)`, let `d` be in
`[a, b)` and `T₁ < T - d`. Then every smooth solution `(v, q)` of bounded energy on the slab
`[0, T₁]`, from rest, for the shifted force `f (d + s, x)` satisfies `v (s, x) = u (d + s, x)`
for `0 ≤ s ≤ T₁`.
The shifted flow is such a solution (`blowupAt_later_of_force`, `slabSolution_of_blowupAt`). The
pressures are not compared. -/
theorem eq_later {T₁ : ℝ} (hν : 0 < ν) (h : BlowupAt ν T u p f K)
    (hrest : ∀ t ∈ Ico a 0, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0)
    (hforce : ∀ t ∈ Ioo (0 : ℝ) b, ∀ x : Space, f (t, x) = 0) (hd : d ∈ Ico a b)
    (hT₁ : T₁ < T - d) {v : VelocityField} {q : PressureField}
    (hv : SlabSolution ν T₁ (later d f) v q) :
    ∀ s ∈ Icc (0 : ℝ) T₁, ∀ x : Space, v (s, x) = u (d + s, x) :=
  eq_before hν (blowupAt_later_of_force hν h hrest hforce hd) hT₁ hv (ψ := fun _ ↦ 0)
    contDiffOn_const fun t _ x ↦ by rw [potentialForce_zero, add_zero]

/-! ## A small time shift is a small perturbation of the force -/

/-- **A small time shift changes a smooth field of compact support little in every `C^k`
seminorm.** Let `g` be a smooth field on space-time with compact support. For every order `k` and
every `ε > 0` there is `δ > 0` such that for every real `d` with `|d| < δ`, every `j ≤ k` and
every point `z` of space-time, the derivative of order `j` of `g (d + t, x) - g (t, x)` at `z`
has norm at most `ε`. The derivatives of `g` are uniformly continuous. -/
theorem exists_later_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, |d| < δ → ∀ j : ℕ, j ≤ k → ∀ z : SpaceTime,
      ‖iteratedFDeriv ℝ j (fun w ↦ later d g w - g w) z‖ ≤ ε := by
  have huc : ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ a b : SpaceTime, dist a b < δ →
      dist (iteratedFDeriv ℝ j g a) (iteratedFDeriv ℝ j g b) < ε := fun j ↦
    Metric.uniformContinuous_iff.1 ((hc.iteratedFDeriv j).uniformContinuous_of_continuous
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))) ε hε
  choose δ hδ hδ' using huc
  refine ⟨(Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩ δ,
    (Finset.lt_inf'_iff _).2 fun j _ ↦ hδ j, fun d hd j hj z ↦ ?_⟩
  have hdj : |d| < δ j :=
    hd.trans_le (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  have hl : later d g = fun w : SpaceTime ↦ g (w + ((d, 0) : SpaceTime)) := by
    funext w
    change g (d + w.1, w.2) = g (w + ((d, 0) : SpaceTime))
    congr 1
    ext <;> simp [add_comm]
  have hsm : ContDiff ℝ ∞ (later d g) := by
    rw [hl]
    exact hg.comp (contDiff_id.add contDiff_const)
  have hfun : (fun w ↦ later d g w - g w) = later d g - g := rfl
  have hdist : dist (z + ((d, 0) : SpaceTime)) z < δ j := by
    rw [dist_self_add_left, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      Real.norm_eq_abs]
    exact hdj
  have hb := hδ' j _ _ hdist
  rw [dist_eq_norm] at hb
  rw [hfun, iteratedFDeriv_sub_apply (hsm.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top)), hl, iteratedFDeriv_comp_add_right]
  exact hb.le

/-- **Small time shifts preserve the blowup; positive shifts give unbounded velocity
differences.** Let `(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0`
and `RefinedProperties`. For every order `k` and every `ε > 0` there is `δ > 0` such that for
every real `d` with `|d| < δ`:

* the fields `u (d + s, x)`, `p (d + s, x)` with the force `f (d + s, x)` have the properties
  `BlowupAt ν (1 - d)`, so the flow of the shifted force blows up at the time `1 - d`, and the
  shifted force has no global smooth solution of bounded energy from rest;
* the shifted force is within `ε` of `f` in every derivative of order at most `k`, at every
  point of space-time;
* if `d > 0`, the two velocities differ by more than any bound before the time `1 - d`: for
  every `M` there are a time `0 < t < 1 - d` and a point `x` with
  `M < ‖u (d + t, x) - u (t, x)‖`.

So the translated forces approach `f` in each fixed `C^k` seminorm, while every small positive
shift gives an unbounded velocity difference at the times `0 < t < 1 - d`. This compares the
two flows up to the earlier, moving singular time; it does not show a failure of continuous
dependence on a fixed time interval that ends before time one. Here `d > 0` advances the
blowup. This is the orbit of one flow under the time translation; it says nothing about a
perturbation of another kind.

Why it matters: every `C^k` neighbourhood of the force contains forces whose flows blow up at
other times, and for the earlier ones the two velocities are not close up to the earlier
singular time.
Proof idea: the derivatives of the force are uniformly continuous (`exists_later_sub_le`), and
the shifted fields are a flow with blowup by `later_of_refined`. For `d > 0` the velocity `u` is
bounded until the time `1 - d`, while the shifted velocity is not. -/
@[answers perturbation : family]
theorem exists_later_close (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    (hr : RefinedProperties u p f) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, |d| < δ →
      BlowupAt ν (1 - d) (later d u) (later d p) (later d f) K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν (later d f)) ∧
      (∀ j : ℕ, j ≤ k → ∀ z : SpaceTime,
        ‖iteratedFDeriv ℝ j (fun w ↦ later d f w - f w) z‖ ≤ ε) ∧
      (0 < d → ∀ M : ℝ, ∃ t ∈ Ioo (0 : ℝ) (1 - d), ∃ x : Space,
        M < ‖later d u (t, x) - u (t, x)‖) := by
  obtain ⟨δ₁, hδ₁, hclose⟩ := exists_later_sub_le hc.force_smooth hc.force_support.1 k hε
  refine ⟨min δ₁ (1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ))), lt_min hδ₁ restTime_pos,
    fun d hd ↦ ?_⟩
  have hd₁ : |d| < δ₁ := hd.trans_le (min_le_left _ _)
  have hd₂ : d < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) :=
    (le_abs_self d).trans_lt (hd.trans_le (min_le_right _ _))
  have hB := later_of_refined hc hr hd₂
  refine ⟨hB, hB.no_global_solution hν, hclose d hd₁, fun hd0 M ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := (blowupAt_one_iff.2 hc).smoothBlowup.speed_bounded (1 - d) (by linarith)
  obtain ⟨t, x, ht, -, hlarge⟩ := hB.speed_unbounded (max M 0 + max M₀ 0 + 1)
    (by positivity) 1 one_pos
  refine ⟨t, ht, x, ?_⟩
  have h1 := hM₀ t ⟨ht.1.le, ht.2.le⟩ x
  have h2 := norm_sub_norm_le (later d u (t, x)) (u (t, x))
  linarith [le_max_left M 0, le_max_left M₀ 0]

end NavierStokes.Experiments.Shift
