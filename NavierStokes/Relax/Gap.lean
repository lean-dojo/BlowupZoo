/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.Scaling
import NavierStokes.Robustness.Truncation
import NavierStokes.Profiles.Radial.Primitives.Transport
import Questions.NavierStokes

/-!
# An unforced blowup is a forced blowup from rest whose force stops

## Motivation

Question `unforced` (from Hou's second question): how far is the forced blowup of Theorem 1.1
from a blowup without a force? Theorem 1.1 gives a blowup from rest with a force. This module
states, in a class of flows without any support condition in space, what separates such a flow
from an unforced blowup: the force would have to stop before the singular time. Everything here
is elementary. The thought experiment is `relax`, with the option that the force stops before
the singular time.

## The idea

Take a smooth flow of bounded energy whose speed becomes unbounded at a time `T`, and suppose
that it has no force. Multiply its velocity and its pressure by a smooth function of time that
is `0` at first and `1` from some time before `T` on. The product starts from rest and is the
old flow near `T`, so it blows up at `T` as well. It solves the equations with a force, namely
what the product leaves over in the momentum equation, and this force is zero while the factor
is `0` and while it is `1`. So the force acts only during the window in which the factor rises.
In the other direction, suppose that the force of a flow from rest vanishes from a time
`t₁ < T` on. Read the flow from the time `t₁` on. This is a flow without a force, it starts
from the velocity that the forced flow has reached at the time `t₁`, and it blows up at the
time `T - t₁`.

**The class.** `SmoothBlowup ν T u p f`: velocity and pressure are smooth on `[0, T) × ℝ³`, the
velocity is divergence free and solves the Navier–Stokes equations at viscosity `ν` with force
`f` for `0 < t < T`, the kinetic energy is bounded uniformly on `[0, T)`, the speed is bounded on
`[0, T'] × ℝ³` for every `T' < T`, and in some ball of space the speed is unbounded in every
left neighbourhood of `T`. Nothing is asked of the decay of the velocity, of the pressure or of
the force at infinity beyond the energy bound, nothing is asked of the force apart from the
equation, and `ν` is any real number. With an arbitrary force the class is easy to enter: the
force of a shrinking bump is its residual. What is not easy is a condition on the force. Every
flow with the properties of Theorem 1.1 is in the class, with a force that is smooth on
space-time and has compact support (`BlowupAt.smoothBlowup`, `exists_smoothBlowup`). An unforced
blowup in the class is the case `f = 0`.

Both directions are one step and hold flow by flow (`SmoothBlowup.start`,
`SmoothBlowup.later`); they are the content, and the equivalence of the two existence
statements adds nothing to them.

## Main results

* **definition** `NavierStokesR3.SmoothBlowup ν T u p f`: the class above.
* **all** `NavierStokesR3.exists_unforced_blowup_iff`: the equivalence. For every real `ν` the
  following are equivalent. There is an unforced blowup in the class: fields with
  `SmoothBlowup ν T u p 0` for some `T`. There is a blowup from rest in the class whose force
  stops: fields with `SmoothBlowup ν T v q F` for some `T`, with `v = 0` at time `0`, where `F`
  is smooth on space-time and vanishes at all times outside an interval `[t₀, t₁]` with
  `0 < t₀ < t₁ < T`.
* **all** `NavierStokesR3.SmoothBlowup.start`: a flow `(u, p)` of the class with force `f`,
  multiplied by a smooth function `c` of time that is `0` until `t₀ > 0` and `1` from `t₁ < T`
  on, is a flow of the class with the force `c f + c' u + (c² - c) (u · ∇) u`, which is the
  residual of `(c u, c p)`. This force vanishes before `t₀`, equals `f` after `t₁`, and is
  smooth on space-time if `f` is; the new flow is at rest until `t₀` and equals `(u, p)` from
  `t₁` on. The window is arbitrary in `(0, T)` and the singular time does not change. For
  `f = 0` the new force vanishes outside `[t₀, t₁]`.
* **all** `NavierStokesR3.SmoothBlowup.cut`: the membership in the class of `(c u, c p)`, with
  that force, for every flow of the class and every smooth `c` that is `1` from some time
  before the singular time on.
* **all** `NavierStokesR3.SmoothBlowup.later`: if the force of a flow of the class is `g + ∇ψ`
  from a time `s` on, `0 ≤ s < T`, with `ψ` smooth, then the flow read from time `s` on, with
  the pressure `p - ψ`, is a flow of the class with the force `g` read from time `s` on and the
  singular time `T - s`; its velocity at time `0` is `u (s, ·)`.
* **all** `NavierStokesR3.SmoothBlowup.later_of_force_eq_zero`: a flow of the class whose force
  vanishes from a time `s` on, `0 ≤ s < T`, is an unforced flow of the class from that time.
* **all** `NavierStokesR3.BlowupAt.smoothBlowup`: every flow with the properties `BlowupAt ν T`,
  which for `T = 1` are the properties of Theorem 1.1, is in the class, with its force.
* **construction** `NavierStokesR3.exists_smoothBlowup`: for every `ν > 0` and every `T > 0`
  the class contains a flow from rest with singular time `T` whose force is smooth with compact
  support in positive time. The witness is a rescaled copy of a flow of Theorem 1.1.
* **all** `NavierStokesR3.SmoothBlowup.not_continuousOn`: the velocity of a flow of the class
  has no continuous extension to `[0, T] × ℝ³`.

## Relations

* Uses `NavierStokesR3.BlowupAt` and `NavierStokesR3.exists_blowupAt` of
  `NavierStokes.Relax.Scaling`; the shift of time `NavierStokesR3.Reduction.later` with
  `NavierStokesR3.Reduction.later_residual` and
  `NavierStokesR3.Reduction.residual_sub_potential` of `NavierStokes.Relax.Reduction`; the
  cut-off in time `NavierStokesR3.TimeCut` of `NavierStokes.Robustness.Truncation`
  (`NavierStokesR3.TimeCut.residual_cut`); and the smooth step
  `NavierStokes.TransportPrimitive.cutoff`.
* Inside the module: `exists_unforced_blowup_iff` is `SmoothBlowup.start` for `f = 0` in one
  direction and `SmoothBlowup.later_of_force_eq_zero` in the other.
  `SmoothBlowup.later_of_force_eq_zero` is the corollary `g = 0`, `ψ = 0` of
  `SmoothBlowup.later`. `SmoothBlowup.start` is `SmoothBlowup.cut` with
  `TimeCut.force_contDiff_of_const`. `exists_smoothBlowup` is `exists_blowupAt` with
  `BlowupAt.smoothBlowup`.
* The cut-off in time is `NavierStokesR3.TimeCut` of `NavierStokes.Robustness.Truncation`, which
  stops a flow of Theorem 1.1 before the singular time; here the cut-off is at the start. The
  lemmas of the section "Fields multiplied by a function of time" are general forms of lemmas of
  that module: `TimeCut.force_contDiff` is the case `c₀ = 1`, `c₁ = 0`, `T = 1` of
  `TimeCut.force_contDiff_of_const`; `TimeCut.force_eq_of_le` and `TimeCut.force_eq_zero_of_ge`
  follow from `TimeCut.force_eq_smul` once the derivative of `c` is known to vanish (at the end
  point of the plateau this needs one more step); `TimeCut.kineticEnergy_cut` is the
  computation inside `TimeCut.cut_energy`.
* Used later: `NavierStokes.AnalyticForce.smoothBlowup_companion` puts the companion flow in
  the class `SmoothBlowup ν 1`, with `BlowupAt.smoothBlowup`;
  `NavierStokes.AnalyticForce.velocity_eq_of_smoothBlowup` and
  `NavierStokes.AnalyticForce.no_global_solution_of_smoothBlowup` are statements, for `ν > 0`,
  about every flow of the class whose gradient is bounded before the singular time, the second
  for flows from rest, with `SmoothBlowup.not_continuousOn`;
  `NavierStokes.Experiments.Shift.exists_later_close` uses `BlowupAt.smoothBlowup`.
* The tag `answers` on `exists_unforced_blowup_iff` names the question `unforced` of
  `Questions.NavierStokes`.

## What stays open

For `ν > 0` no instance of either side of the equivalence is known, and if both sides are false
the equivalence says nothing. The first side is the question of an unforced blowup in this
class; the class is this file's own and is not identified with a standard formulation of the
Cauchy problem: no decay of the datum is asked, and nothing is said about uniqueness or about
the nonexistence of a global solution. It is not connected to the classes of the Clay statement
files (`NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn`).

The force of the second side is only asked to be smooth and to stop. No support in space and no
decay is required of it, and none is proved for the force `c' u + (c² - c) (u · ∇) u` that
`SmoothBlowup.start` builds from an unforced flow, beyond the fact that it vanishes at the points
where `u` vanishes. The forces of Theorem 1.1 have compact support, so the equivalence is not a
statement about Theorem 1.1 with a force that stops. For a flow with the properties of
Theorem 1.1 at a viscosity `ν > 0` this is what is known. In Lean:
from every time `0 ≤ T < 1` the remaining force, in every pressure gauge, has no global smooth
solution of bounded energy from the velocity at time `T`
(`ProblemStatement.CandidateProperties.no_solution_later` of `NavierStokes.Relax.Reduction`); so
if the force did stop at a time `T`, the velocity at time `T` would be an unforced counterexample
datum. That the force is not a gradient on `[T, 1)` is proved in Lean, for all these flows, only
at the times of rest (`ProblemStatement.CandidateProperties.not_gradient_of_rest`; for schedules
with gaps see `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`). On paper, for `ν > 0`, it
holds for every `T`: an unforced smooth flow is analytic in space at interior times, while the
velocity of a flow of Theorem 1.1 has compact support and is not zero (the module docstring of
`NavierStokes.Relax.Reduction`).

For an unforced flow and cut-offs with values in `[0, 1]`: as the window `[t₀, t₁]` shrinks to
the time `0`, the force of `SmoothBlowup.start` tends, in the sense of distributions on
space-time, to the impulse that sets the datum `u (0, ·)`. This limit is not formalized.

The statements hold for every real `ν`. For `ν < 0` the equations are a backward parabolic
system and the class has no interest: on paper, if `(v, q)` solves the equations at viscosity
`-ν` for `0 < s ≤ T`, is smooth there, has bounded energy, is bounded on `[s₀, T] × ℝ³` for
every `s₀ > 0` and is unbounded on `(0, δ) × B` for one ball `B` and every `δ > 0` (for instance
the strong solution from a datum in `H¹` that is unbounded near a point), then
`u (t, x) = -v (T - t, x)`, `p (t, x) = q (T - t, x)` is an unforced flow of the class. For
`ν = 0` the Euler singularity of level 6 is a statement about the gradient; whether its speed is
unbounded is not known here.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1.
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Statements (A) and (C): the unforced problem and the problem with a force.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3

open ProblemStatement Reduction
open NavierStokes.ProblemStatement (spatialDivergence advection)
open NavierStokes.TransportPrimitive (cutoff cutoff_contDiff cutoff_zero cutoff_one)

/-! ## Fields multiplied by a function of time -/

namespace TimeCut

variable {c : ℝ → ℝ}

/-- At a time at which the factor `c` has derivative zero and a value with `c² = c` (the values
`0` and `1`), the force `c f + c' u + (c² - c) (u · ∇) u` of the cut fields is `c f`. -/
theorem force_eq_smul {t : ℝ} (hd : deriv c t = 0) (hc : c t ^ 2 = c t) (u f : VelocityField)
    (x : Space) : force c u f (t, x) = c t • f (t, x) := by
  simp [force, hd, hc]

/-- A function that is constant near a point has derivative zero there. -/
private theorem deriv_eq_zero_of_eventually {t a : ℝ} (h : c =ᶠ[𝓝 t] fun _ ↦ a) :
    deriv c t = 0 := by
  rw [h.deriv_eq, deriv_const]

/-- **The force of the cut fields is smooth.** Let `c` be smooth, constant with a value `c₀` on
`(-∞, a]` and with a value `c₁` on `[b, ∞)`, where `c₀² = c₀`, `c₁² = c₁` and `0 < a`, `b < T`.
If `u` is smooth for `0 ≤ t < T` and `f` is smooth, then `c f + c' u + (c² - c) (u · ∇) u` is
smooth on space-time. The case `c₀ = 1`, `c₁ = 0`, `T = 1` is `TimeCut.force_contDiff`. -/
theorem force_contDiff_of_const (hc : ContDiff ℝ ∞ c) {a b T c₀ c₁ : ℝ} (ha : 0 < a)
    (hb : b < T) (h0 : ∀ t ≤ a, c t = c₀) (h1 : ∀ t, b ≤ t → c t = c₁) (hc₀ : c₀ ^ 2 = c₀)
    (hc₁ : c₁ ^ 2 = c₁) {u f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ (univ : Set Space))) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (force c u f) := by
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hu' : ContDiffOn ℝ ∞ u (Ioo (0 : ℝ) T ×ˢ (univ : Set Space)) :=
    hu.mono (prod_mono Ioo_subset_Ico_self subset_rfl)
  have hadv : ContDiffOn ℝ ∞ (fun z : SpaceTime ↦ advection u z.1 z.2)
      (Ioo (0 : ℝ) T ×ˢ (univ : Set Space)) :=
    (NavierStokes.ResidualRegularity.contDiffOn_spatialDerivative hopen hu').clm_apply hu'
  have hct : ContDiff ℝ ∞ (fun z : SpaceTime ↦ c z.1) := hc.comp contDiff_fst
  have hc' : ContDiff ℝ ∞ (fun z : SpaceTime ↦ deriv c z.1) :=
    (contDiff_infty_iff_deriv.1 hc).2.comp contDiff_fst
  -- smoothness is checked at each point `(t, x)`, in three cases
  refine contDiff_iff_contDiffAt.2 ?_
  rintro ⟨t, x⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  -- for `0 < t < T` every term of the force is smooth near the point
  · have hmem := hopen.mem_nhds
      (show ((t, x) : SpaceTime) ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set Space) from ⟨ht, mem_univ x⟩)
    exact ((hct.smul hf).contDiffAt.add (hc'.contDiffAt.smul (hu'.contDiffAt hmem))).add
      (((hct.pow 2).sub hct).contDiffAt.smul (hadv.contDiffAt hmem))
  · rcases le_or_gt t 0 with h | h
    -- for `t ≤ 0` the factor is `c₀` near `t`, so the force is `c₀ f` near the point
    · have hforce : force c u f =ᶠ[𝓝 ((t, x) : SpaceTime)] fun y ↦ c₀ • f y := by
        filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds
          (show ((t, x) : SpaceTime) ∈ Iio a ×ˢ (univ : Set Space) from
            ⟨h.trans_lt ha, mem_univ x⟩)] with y hy
        have hev : c =ᶠ[𝓝 y.1] fun _ ↦ c₀ := by
          filter_upwards [Iio_mem_nhds hy.1] with s hs using h0 s (le_of_lt hs)
        have hval : c y.1 = c₀ := h0 y.1 (le_of_lt hy.1)
        have := force_eq_smul (deriv_eq_zero_of_eventually hev) (by rw [hval, hc₀]) u f y.2
        rwa [hval] at this
      exact (hf.const_smul c₀).contDiffAt.congr_of_eventuallyEq hforce
    -- for `t ≥ T` the factor is `c₁` near `t`, so the force is `c₁ f` near the point
    · have hT : T ≤ t := not_lt.1 fun hlt ↦ ht ⟨h, hlt⟩
      have hforce : force c u f =ᶠ[𝓝 ((t, x) : SpaceTime)] fun y ↦ c₁ • f y := by
        filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
          (show ((t, x) : SpaceTime) ∈ Ioi b ×ˢ (univ : Set Space) from
            ⟨hb.trans_le hT, mem_univ x⟩)] with y hy
        have hev : c =ᶠ[𝓝 y.1] fun _ ↦ c₁ := by
          filter_upwards [Ioi_mem_nhds hy.1] with s hs using h1 s (le_of_lt hs)
        have hval : c y.1 = c₁ := h1 y.1 (le_of_lt hy.1)
        have := force_eq_smul (deriv_eq_zero_of_eventually hev) (by rw [hval, hc₁]) u f y.2
        rwa [hval] at this
      exact (hf.const_smul c₁).contDiffAt.congr_of_eventuallyEq hforce

/-- The norm of a cut field is `|c|` times the norm of the field. -/
theorem norm_cut (c : ℝ → ℝ) (u : VelocityField) (z : SpaceTime) :
    ‖cut c u z‖ = |c z.1| * ‖u z‖ := by
  simp only [cut, norm_smul, Real.norm_eq_abs]

/-- The square of the norm of a cut velocity is `c²` times that of the velocity. -/
private theorem norm_sq_cut (c : ℝ → ℝ) (u : VelocityField) (t : ℝ) :
    (fun x : Space ↦ ‖cut c u (t, x)‖ ^ 2) = fun x : Space ↦ c t ^ 2 * ‖u (t, x)‖ ^ 2 := by
  funext x
  simp only [cut, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- At a time at which `u` is square integrable, so is `c u`. -/
theorem squareIntegrableAtTime_cut (c : ℝ → ℝ) {u : VelocityField} {t : ℝ}
    (hu : SquareIntegrableAtTime u t) : SquareIntegrableAtTime (cut c u) t := by
  rw [SquareIntegrableAtTime, norm_sq_cut]
  exact hu.const_mul _

/-- **The kinetic energy of a cut velocity** is `c²` times that of the velocity, at every time
and for every field (the integrals are the totalized ones of `kineticEnergy`). This is the
computation inside `TimeCut.cut_energy`. -/
theorem kineticEnergy_cut (c : ℝ → ℝ) (u : VelocityField) (t : ℝ) :
    kineticEnergy (cut c u) t = c t ^ 2 * kineticEnergy u t := by
  simp only [kineticEnergy, norm_sq_cut, integral_const_mul]
  ring

end TimeCut

/-! ## The class -/

/-- **A smooth flow of bounded energy that blows up at the time `T`.** Velocity and pressure
are smooth on `[0, T) × ℝ³`, the velocity is divergence free and solves the Navier–Stokes
equations at viscosity `ν` with force `f` for `0 < t < T`, the kinetic energy is bounded
uniformly on `[0, T)`, the speed is bounded on `[0, T'] × ℝ³` for every `T' < T`, and there is a
radius `R` such that in the ball `‖x‖ ≤ R` the speed is unbounded in every left neighbourhood of
`T`. No support in space and no decay beyond the energy bound is asked, and nothing is asked of
the force apart from the equation. The case `f = 0` is an unforced blowup in this class. -/
structure SmoothBlowup (ν T : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField) :
    Prop where
  /-- The velocity is smooth on `[0, T) × ℝ³`. -/
  velocity_smooth : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ (univ : Set Space))
  /-- The pressure is smooth on `[0, T) × ℝ³`. -/
  pressure_smooth : ContDiffOn ℝ ∞ p (Ico (0 : ℝ) T ×ˢ (univ : Set Space))
  /-- The velocity is divergence free at the times of `[0, T)`. -/
  divergence_free : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0
  /-- The fields solve the Navier–Stokes equations at viscosity `ν` with the force `f` for
  `0 < t < T`. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν u p t x = f (t, x)
  /-- The kinetic energy is bounded uniformly on `[0, T)`. -/
  energy_bounded : UniformFiniteEnergy (Ico 0 T) u
  /-- The speed is bounded on `[0, T'] × ℝ³` for every `T' < T`. -/
  speed_bounded : ∀ T' : ℝ, T' < T → ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T', ∀ x : Space, ‖u (t, x)‖ ≤ M
  /-- In some ball of space the speed is unbounded in every left neighbourhood of `T`. -/
  speed_unbounded : ∃ R : ℝ, ∀ M δ : ℝ, 0 < δ →
    ∃ t ∈ Ioo (0 : ℝ) T, ∃ x : Space, T - δ < t ∧ ‖x‖ ≤ R ∧ M < ‖u (t, x)‖

variable {ν T : ℝ} {u f : VelocityField} {p : PressureField}

/-- The singular time of a flow of the class is positive. -/
theorem SmoothBlowup.pos (h : SmoothBlowup ν T u p f) : 0 < T := by
  obtain ⟨R, hR⟩ := h.speed_unbounded
  obtain ⟨t, ht, -⟩ := hR 0 1 one_pos
  exact ht.1.trans ht.2

/-- **`T` is a singular time.** The velocity of a flow of the class has no continuous extension
to `[0, T] × ℝ³`: no field that is continuous on `[0, T] × ℝ³` agrees with it at the times of
`(0, T)`.

Why it matters: this is the form of the blowup that a comparison with a global smooth solution
uses; `NavierStokes.AnalyticForce.no_global_solution_of_smoothBlowup` is proved with it.
Proof idea: a continuous field is bounded on the compact set `[0, T] × B`, where `B` is the
closed ball in which the speed of the flow is unbounded near `T`. -/
theorem SmoothBlowup.not_continuousOn (h : SmoothBlowup ν T u p f) :
    ¬∃ v : VelocityField, ContinuousOn v (Icc (0 : ℝ) T ×ˢ (univ : Set Space)) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, v (t, x) = u (t, x) := by
  rintro ⟨v, hv, hvu⟩
  obtain ⟨R, hR⟩ := h.speed_unbounded
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Space) R)).exists_bound_of_continuousOn
      (hv.mono (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨t, ht, x, -, hx, hlarge⟩ := hR C 1 one_pos
  have hb := hC (t, x) ⟨⟨ht.1.le, ht.2.le⟩, mem_closedBall_zero_iff.2 hx⟩
  rw [hvu t ht x] at hb
  exact absurd hlarge (not_lt.2 hb)

/-- **Every flow of Theorem 1.1 is in the class.** A flow with the properties `BlowupAt ν T`,
which for `T = 1` are the properties of Theorem 1.1, is a smooth flow of bounded energy that
blows up at `T`, with its force. The bound for the speed before `T` and the ball in which the
speed is unbounded come from the compact set that contains the spatial supports.

Why it matters: every statement about the class `SmoothBlowup` applies to the flows of
Theorem 1.1, and for `ν > 0` the class is not empty (`exists_smoothBlowup`).
Proof idea: smoothness, divergence, equation and energy are clauses of `BlowupAt`. The velocity
is continuous on the compact set `[0, T'] × K` and vanishes outside `K`, so it is bounded
before `T`; and the points at which the speed is large lie in `K`, which lies in a ball. -/
theorem BlowupAt.smoothBlowup {K : Set Space} (h : BlowupAt ν T u p f K) :
    SmoothBlowup ν T u p f := by
  have hzero : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : Space, x ∉ K → u (t, x) = 0 := fun t ht x hx ↦ by
    by_contra hne
    exact hx (h.velocity_support t ht (subset_tsupport _ hne))
  refine ⟨h.velocity_smooth, h.pressure_smooth, h.divergence_free, h.navier_stokes,
    h.energy_bounded, fun T' hT' ↦ ?_, ?_⟩
  · have hsub : Icc (0 : ℝ) T' ×ˢ K ⊆ Ico (0 : ℝ) T ×ˢ (univ : Set Space) :=
      fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT'⟩, mem_univ _⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod h.support_compact).exists_bound_of_continuousOn
      (h.velocity_smooth.continuousOn.mono hsub)
    refine ⟨max C 0, fun t ht x ↦ ?_⟩
    by_cases hx : x ∈ K
    · exact (hC (t, x) ⟨ht, hx⟩).trans (le_max_left C 0)
    · rw [hzero t ⟨ht.1, ht.2.trans_lt hT'⟩ x hx, norm_zero]
      exact le_max_right C 0
  · obtain ⟨R, hR⟩ := h.support_compact.isBounded.subset_closedBall (0 : Space)
    refine ⟨R, fun M δ hδ ↦ ?_⟩
    obtain ⟨t, x, ht, hnear, hlarge⟩ :=
      h.speed_unbounded (max M 1) (lt_of_lt_of_le one_pos (le_max_right M 1)) δ hδ
    have hx : x ∈ K := by
      by_contra hx
      rw [hzero t ⟨ht.1.le, ht.2⟩ x hx, norm_zero] at hlarge
      exact absurd (lt_of_lt_of_le one_pos (le_max_right M 1)) (not_lt.2 hlarge.le)
    exact ⟨t, ht, x, hnear, mem_closedBall_zero_iff.1 (hR hx), (le_max_left M 1).trans_lt hlarge⟩

/-- The class contains a blowup from rest with a smooth force of compact support: for every
viscosity `ν > 0` and every time `T > 0` there is a flow of the class from rest with singular
time `T` whose force is smooth with compact support in positive time. It is a rescaled copy of a
flow of Theorem 1.1 (`exists_blowupAt`). Nothing is stated here about the times at which its
force vanishes; on paper it is not a gradient on any slab `[s, T) × ℝ³`, `0 ≤ s < T` (compact
support and analyticity in space, see `NavierStokes.Relax.Reduction`), which is not proved in
Lean.

Why it matters: for `ν > 0` the class of the equivalence `exists_unforced_blowup_iff` has
members from rest. What is not known is a member from rest whose force stops.
Proof idea: `exists_blowupAt` gives a flow with the properties `BlowupAt ν T`, and
`BlowupAt.smoothBlowup` puts it in the class. -/
theorem exists_smoothBlowup (hν : 0 < ν) (hT : 0 < T) :
    ∃ (u : VelocityField) (p : PressureField) (f : VelocityField),
      SmoothBlowup ν T u p f ∧ ContDiff ℝ ∞ f ∧ CompactPositiveTimeSupport f ∧
        ∀ x : Space, u (0, x) = 0 := by
  obtain ⟨u, p, f, K, h, -⟩ := exists_blowupAt hν hT
  exact ⟨u, p, f, h.smoothBlowup, h.force_smooth, h.force_support, h.zero_initial_velocity⟩

/-! ## A cut-off in time keeps the class -/

/-- **A flow of the class multiplied by a function of time.** Let `(u, p)` be a flow of the class
with force `f` and singular time `T`, and let `c` be a smooth function of time that is `1`
from some time `t₁ < T` on. Then `(c u, c p)` is a flow of the class with the same singular
time, for the force `c f + c' u + (c² - c) (u · ∇) u`.

Why it matters: a factor in time that is `1` near the singular time changes the force and
keeps the blowup. `SmoothBlowup.start` is the case of a factor that is `0` at first.
Proof idea: the residual of `(c u, c p)` is `c R + c' u + (c² - c) (u · ∇) u`, with `R` the
residual of `(u, p)` (`TimeCut.residual_cut`). The factor is bounded on `[0, T]`, which keeps
the bounds for the energy and for the speed, and near `T` the cut flow is the flow. -/
theorem SmoothBlowup.cut (h : SmoothBlowup ν T u p f) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {t₁ : ℝ} (ht₁ : t₁ < T) (h1 : ∀ t, t₁ ≤ t → c t = 1) :
    SmoothBlowup ν T (TimeCut.cut c u) (TimeCut.cut c p) (TimeCut.force c u f) := by
  -- the factor is bounded by `B` on `[0, T]`
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous.continuousOn (s := Icc (0 : ℝ) T))
  have hB' : ∀ t ∈ Icc (0 : ℝ) T, |c t| ≤ B := fun t ht ↦ by simpa using hB t ht
  refine ⟨(hc.comp contDiff_fst).contDiffOn.smul h.velocity_smooth,
    (hc.comp contDiff_fst).contDiffOn.smul h.pressure_smooth, fun t ht x ↦ ?_, fun t ht x ↦ ?_,
    ?_, fun T' hT' ↦ ?_, ?_⟩
  -- the divergence of the cut velocity
  · rw [TimeCut.spatialDivergence_cut, h.divergence_free t ht x, mul_zero]
  -- the equation: the residual of the cut fields is the new force
  · have hu : DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t :=
      DifferentiableAt.fun_comp' (f := fun s : ℝ ↦ ((s, x) : SpaceTime)) t
        ((h.velocity_smooth.contDiffAt
          (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) Filter.univ_mem)).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const x))
    rw [TimeCut.residual_cut ν p (hc.differentiable (by simp) t) hu, h.navier_stokes t ht x]
    rfl
  -- the energy is at most `B²` times the bound for the energy of the flow
  · obtain ⟨E, hE, hu⟩ := h.energy_bounded
    refine ⟨B ^ 2 * E, mul_nonneg (sq_nonneg B) hE, fun t ht ↦ ?_⟩
    obtain ⟨hI, hbound⟩ := hu t ht
    have hcB := abs_le.1 (hB' t ⟨ht.1, ht.2.le⟩)
    refine ⟨TimeCut.squareIntegrableAtTime_cut c hI, ?_⟩
    rw [TimeCut.kineticEnergy_cut]
    exact mul_le_mul (sq_le_sq' hcB.1 hcB.2) hbound
      (mul_nonneg (by norm_num) (integral_nonneg fun x ↦ sq_nonneg _)) (sq_nonneg B)
  -- the speed on `[0, T']` is at most `B` times the bound for the speed of the flow
  · obtain ⟨M, hM⟩ := h.speed_bounded T' hT'
    refine ⟨B * M, fun t ht x ↦ ?_⟩
    have hct := hB' t ⟨ht.1, ht.2.trans hT'.le⟩
    rw [TimeCut.norm_cut]
    exact mul_le_mul hct (hM t ht x) (norm_nonneg _) ((abs_nonneg _).trans hct)
  -- after `t₁` the cut flow is the flow, so its speed is unbounded near `T` in the same ball
  · obtain ⟨R, hR⟩ := h.speed_unbounded
    refine ⟨R, fun M δ hδ ↦ ?_⟩
    obtain ⟨t, ht, x, hnear, hx, hlarge⟩ :=
      hR M (min δ (T - t₁)) (lt_min hδ (sub_pos.2 ht₁))
    have ht₁t : t₁ ≤ t := by linarith [min_le_right δ (T - t₁)]
    refine ⟨t, ht, x, by linarith [min_le_left δ (T - t₁)], hx, ?_⟩
    rwa [TimeCut.cut_eq_self (h1 t ht₁t)]

/-- **A flow of the class started from rest.** Let `(u, p)` be a flow of the class with force
`f` and singular time `T`, and let `c` be a smooth function of time that is `0` until a time
`t₀ > 0` and `1` from a time `t₁ < T` on. Then `(c u, c p)` is a flow of the class with the same
singular time, for the force `F = c f + c' u + (c² - c) (u · ∇) u`; `F` is smooth on space-time
if `f` is; `F` vanishes before `t₀` and equals `f` after `t₁`; the new flow is at rest until
`t₀` and equals `(u, p)` from `t₁` on. For an unforced flow, `f = 0`, the force `F` vanishes at
all times outside `[t₀, t₁]`.

Why it matters: applied to an unforced flow it gives a flow from rest whose force acts only
during the window `[t₀, t₁]`. This is one direction of `exists_unforced_blowup_iff`.
Proof idea: `SmoothBlowup.cut` gives the class. Where `c` is constant near a time, with the
value `0` or `1`, the force is `c f` (`TimeCut.force_eq_smul`), and
`TimeCut.force_contDiff_of_const` gives the smoothness. -/
theorem SmoothBlowup.start (h : SmoothBlowup ν T u p f) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T) (h0 : ∀ t ≤ t₀, c t = 0)
    (h1 : ∀ t, t₁ ≤ t → c t = 1) :
    SmoothBlowup ν T (TimeCut.cut c u) (TimeCut.cut c p) (TimeCut.force c u f) ∧
      (ContDiff ℝ ∞ f → ContDiff ℝ ∞ (TimeCut.force c u f)) ∧
      (∀ t < t₀, ∀ x : Space, TimeCut.force c u f (t, x) = 0) ∧
      (∀ t, t₁ < t → ∀ x : Space, TimeCut.force c u f (t, x) = f (t, x)) ∧
      (∀ t ≤ t₀, ∀ x : Space, TimeCut.cut c u (t, x) = 0) ∧
      ∀ t, t₁ ≤ t → ∀ x : Space,
        TimeCut.cut c u (t, x) = u (t, x) ∧ TimeCut.cut c p (t, x) = p (t, x) := by
  refine ⟨h.cut hc ht₁ h1,
    TimeCut.force_contDiff_of_const hc ht₀ ht₁ h0 h1 (by norm_num) (by norm_num)
      h.velocity_smooth,
    fun t ht x ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ TimeCut.cut_eq_zero (h0 t ht),
    fun t ht x ↦ ⟨TimeCut.cut_eq_self (h1 t ht), TimeCut.cut_eq_self (h1 t ht)⟩⟩
  · have hev : c =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using h0 s (le_of_lt hs)
    rw [TimeCut.force_eq_smul (by rw [hev.deriv_eq, deriv_const]) (by simp [h0 t ht.le]),
      h0 t ht.le, zero_smul]
  · have hev : c =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using h1 s (le_of_lt hs)
    rw [TimeCut.force_eq_smul (by rw [hev.deriv_eq, deriv_const]) (by simp [h1 t ht.le]),
      h1 t ht.le, one_smul]

/-! ## From a time after which part of the force is a gradient -/

/-- **A flow of the class read from a later time, with a gradient absorbed by the pressure.**
Let `(u, p)` be a flow of the class with force `f` and singular time `T`, let `0 ≤ s < T`, and
let `f = g + ∇ψ` at the times of `(s, T)` for a function `ψ` that is smooth on `[s, T) × ℝ³`.
Then the fields read from time `s` on, with the pressure `p - ψ`, are a flow of the class with
the force `g` read from time `s` on and the singular time `T - s`. By definition its velocity
at time `0` is `u (s, ·)`. The shift of time and the change of pressure are those of
`ProblemStatement.CandidateProperties.no_solution_later`; nothing is said here about other
solutions with the shifted datum and force.

Why it matters: a part of the force that is a gradient from some time on can be absorbed by
the pressure, and what remains is a flow of the class from the velocity at that time. With
`g = 0` it is an unforced blowup.
Proof idea: a shift of time maps the equations to themselves (`Reduction.later_residual`), a
gradient in the force moves into the pressure (`Reduction.residual_sub_potential`), and the
clauses on the energy and on the speed are read at the shifted times. -/
theorem SmoothBlowup.later (h : SmoothBlowup ν T u p f) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) T)
    {ψ : PressureField} (hψ : ContDiffOn ℝ ∞ ψ (Ico s T ×ˢ univ)) {g : VelocityField}
    (hf : ∀ t ∈ Ioo s T, ∀ x : Space, f (t, x) = g (t, x) + potentialForce ψ (t, x)) :
    SmoothBlowup ν (T - s) (Reduction.later s u) (Reduction.later s fun z ↦ p z - ψ z)
      (Reduction.later s g) := by
  -- the shift `(t, x) ↦ (s + t, x)` is smooth and maps `[0, T - s) × ℝ³` into `[s, T) × ℝ³`
  have hmaps : MapsTo (fun z : SpaceTime ↦ (s + z.1, z.2))
      (Ico (0 : ℝ) (T - s) ×ˢ (univ : Set Space)) (Ico s T ×ˢ univ) :=
    fun z hz ↦ ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
  have hsub : Ico s T ×ˢ (univ : Set Space) ⊆ Ico (0 : ℝ) T ×ˢ univ :=
    fun z hz ↦ ⟨⟨hs.1.trans hz.1.1, hz.1.2⟩, mem_univ _⟩
  have hshift : ContDiff ℝ ∞ (fun z : SpaceTime ↦ (s + z.1, z.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hmem (t : ℝ) (ht : t ∈ Ico (0 : ℝ) (T - s)) : s + t ∈ Ico (0 : ℝ) T :=
    ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
  refine ⟨(h.velocity_smooth.mono hsub).comp hshift.contDiffOn hmaps,
    ((h.pressure_smooth.mono hsub).sub hψ).comp hshift.contDiffOn hmaps,
    fun t ht x ↦ h.divergence_free (s + t) (hmem t ht) x, fun t ht x ↦ ?_, ?_,
    fun T' hT' ↦ ?_, ?_⟩
  -- the equation: the residual is shifted, and the gradient `∇ψ` moves into the pressure
  · have h1 : s + t ∈ Ioo s T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h0 : s + t ∈ Ioo (0 : ℝ) T := ⟨by linarith [hs.1, ht.1], h1.2⟩
    rw [later_residual, residual_sub_potential ν u
        ((h.pressure_smooth.contDiff_prodMk_right ⟨h0.1.le, h0.2⟩).differentiable (by simp) x)
        ((hψ.contDiff_prodMk_right ⟨h1.1.le, h1.2⟩).differentiable (by simp) x),
      h.navier_stokes (s + t) h0, hf (s + t) h1 x, add_sub_cancel_right]
    rfl
  -- the energy and the speed before `T - s` are those of the flow at the shifted times
  · obtain ⟨E, hE, hu⟩ := h.energy_bounded
    exact ⟨E, hE, fun t ht ↦ hu (s + t) (hmem t ht)⟩
  · obtain ⟨M, hM⟩ := h.speed_bounded (s + T') (by linarith)
    exact ⟨M, fun t ht x ↦ hM (s + t) ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩ x⟩
  -- the speed is unbounded near `T - s` in the same ball: take times of the flow after `s`
  · obtain ⟨R, hR⟩ := h.speed_unbounded
    refine ⟨R, fun M δ hδ ↦ ?_⟩
    obtain ⟨t, ht, x, hnear, hx, hlarge⟩ :=
      hR M (min δ (T - s)) (lt_min hδ (sub_pos.2 hs.2))
    have hst : s < t := by linarith [min_le_right δ (T - s)]
    refine ⟨t - s, ⟨by linarith, by linarith [ht.2]⟩, x,
      by linarith [min_le_left δ (T - s)], hx, ?_⟩
    rwa [Reduction.later, add_sub_cancel]

/-- **A flow whose force vanishes from a time `s` on is an unforced flow from that time.** Let
`(u, p)` be a flow of the class with force `f` and singular time `T`, and let `f` vanish at the
times of `(s, T)`, `0 ≤ s < T`. Then the fields read from time `s` on are an unforced flow of
the class with singular time `T - s`; by definition its velocity at time `0` is `u (s, ·)`.

Why it matters: this is the direction of `exists_unforced_blowup_iff` from a force that stops
to an unforced blowup.
Proof idea: `SmoothBlowup.later` with `g = 0` and `ψ = 0`. -/
theorem SmoothBlowup.later_of_force_eq_zero (h : SmoothBlowup ν T u p f) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) T) (hf : ∀ t ∈ Ioo s T, ∀ x : Space, f (t, x) = 0) :
    SmoothBlowup ν (T - s) (Reduction.later s u) (Reduction.later s p) 0 := by
  have h' := h.later hs (ψ := 0) (g := 0) contDiffOn_const fun t ht x ↦ by
    rw [hf t ht x, potentialForce_eq_zero (by rw [tsupport_eq_empty_iff.2 rfl]; exact id)]
    simp
  have hp : (fun z : SpaceTime ↦ p z - (0 : PressureField) z) = p := by
    funext z
    simp
  rw [hp] at h'
  exact h'

/-! ## The equivalence -/

/-- **In the class `SmoothBlowup`, an unforced blowup exists if and only if a blowup from rest
exists whose force stops before the singular time.** For every viscosity `ν` the following are
equivalent. (1) There are smooth fields `(u, p)` on `[0, T) × ℝ³` that solve the unforced
equations and have the properties of the class: uniformly bounded kinetic energy, speed bounded
on `[0, T'] × ℝ³` for `T' < T`, and speed unbounded near the time `T` in some ball. (2) There is
a flow from rest in the same class, with singular time `T`, whose force `F` is smooth on
space-time and vanishes at all times outside an interval `[t₀, t₁]` with `0 < t₀ < t₁ < T`.

Both directions are elementary. From (1) to (2) the flow is multiplied by a cut-off in time and
`F` is the residual of the cut flow (`SmoothBlowup.start`); the singular time is kept and the
window can be any `[t₀, t₁]` in `(0, T)`. From (2) to (1) the flow is read from the time `t₁` on
(`SmoothBlowup.later_of_force_eq_zero`); the singular time becomes `T - t₁` and the datum is
`v (t₁, ·)`. This direction needs `t₁ < T`: the unforced flow lives on `(t₁, T)`. For `ν > 0`
no instance of either side is known, and the equivalence does not decide either. The force of (2)
is only required to be smooth and to stop: it is not asked to have compact support in space or
to decay, so (2) is not the statement of Theorem 1.1 with a force that stops.

Why it matters: in this class one condition on the force separates a forced blowup from rest
from an unforced blowup: that the force stops before the singular time.
Proof idea: a cut-off in time (`SmoothBlowup.start` with `f = 0` and the window
`[T / 3, 2 T / 3]`) and a shift of time (`SmoothBlowup.later_of_force_eq_zero`). -/
@[answers unforced : all]
theorem exists_unforced_blowup_iff (ν : ℝ) :
    (∃ (T : ℝ) (u : VelocityField) (p : PressureField), SmoothBlowup ν T u p 0) ↔
      ∃ (T t₀ t₁ : ℝ) (v : VelocityField) (q : PressureField) (F : VelocityField),
        0 < t₀ ∧ t₀ < t₁ ∧ t₁ < T ∧ SmoothBlowup ν T v q F ∧ ContDiff ℝ ∞ F ∧
          (∀ t, t ∉ Icc t₀ t₁ → ∀ x : Space, F (t, x) = 0) ∧ ∀ x : Space, v (0, x) = 0 := by
  constructor
  · rintro ⟨T, u, p, h⟩
    have hT := h.pos
    have h01 : T / 3 < 2 * T / 3 := by linarith
    obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
      h.start (cutoff_contDiff (T / 3) (2 * T / 3)) (t₀ := T / 3) (t₁ := 2 * T / 3)
        (by positivity) (by linarith) (fun t ht ↦ cutoff_zero h01 ht)
        (fun t ht ↦ cutoff_one h01 ht)
    refine ⟨T, T / 3, 2 * T / 3, _, _, _, by positivity, h01, by linarith, h1,
      h2 contDiff_const, fun t ht x ↦ ?_, h5 0 (by positivity)⟩
    rcases lt_or_ge t (T / 3) with hlt | hge
    · exact h3 t hlt x
    · exact h4 t (not_le.1 fun hle ↦ ht ⟨hge, hle⟩) x
  · rintro ⟨T, t₀, t₁, v, q, F, ht₀, h01, ht₁, h, -, hF, -⟩
    exact ⟨T - t₁, _, _, h.later_of_force_eq_zero ⟨(ht₀.trans h01).le, ht₁⟩
      fun t ht x ↦ hF t (fun hmem ↦ absurd hmem.2 (not_le.2 ht.1)) x⟩

end NavierStokesR3
