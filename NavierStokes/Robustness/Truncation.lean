/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Comparison.FiniteEnergyComparison
import NavierStokes.R3.Scaling.Viscosity
import NavierStokes.Profiles.Residual.Stress.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Module
import Questions.NavierStokes

/-!
# Stopping a flow of Theorem 1.1 before the singular time

## Motivation

Question `truncation` (Hou's fourth question): if the construction is cut off after finitely
many steps, what is left of the blowup and of the force? This module answers the simplest form
of it (thought experiment `truncate`): does the force until a time `T₁ < 1` already force the
breakdown? It does not. Every flow of Theorem 1.1 can be stopped between two times before the
singular time, with a force that equals the force of the flow until the first of them.

## The idea

Multiply the velocity and the pressure by a smooth function `c` of time that is one until `T₁`
and zero from `T₂` on. The product is smooth for all times `t ≥ 0`, has bounded energy and is
at rest from `T₂` on. It solves the equations with a new force, which a direct computation
gives: `c f + c' u + (c² - c) (u · ∇) u`. This force is smooth, has compact support in positive
time, equals `f` until `T₁` and vanishes from `T₂` on. For positive viscosity the comparison of
the paper (Lemma 10.5) shows that every global smooth solution of bounded energy for the new
force has the same velocity, because the stopped velocity is supported in one compact set.

Theorem 1.1 gives, at every viscosity `ν > 0`, fields `u`, `p` and a smooth force `f` of compact
support in positive time such that `u` is smooth for `t < 1`, has unbounded speed as `t ↑ 1`, and
no global smooth solution of bounded energy exists for `f`. The argument here is elementary. The
new force is built from the flow, the argument uses none of the structure of the construction,
and it says nothing about a solution when `f` itself is switched off.

## Main results

* **definition** `NavierStokesR3.TimeCut.cut`: `cut c w` is the field `c(t) w(t, x)`.
* **definition** `NavierStokesR3.TimeCut.force`: `force c u f` is the force
  `c f + c' u + (c² - c) (u · ∇) u`.
* **definition** `NavierStokesR3.TimeCut.stop`: `stop T₁ T₂` is a smooth function of time that
  is `1` until `T₁` and `0` from `T₂` on, for `T₁ < T₂`.
* **definition** `NavierStokesR3.ProblemStatement.CandidateProperties.stopped`: for a flow with
  the properties of Theorem 1.1 and a smooth `c` that vanishes from some `T₂ < 1` on, the global
  solution `(cut c u, cut c p)` of finite energy for the force `TimeCut.force c u f`.
* **general lemma** `NavierStokesR3.TimeCut.residual_cut`: for every `ν`, `c`, `u`, `p`, at a point
  where `c` and the time slice of `u` are differentiable, the residual of `(c u, c p)` at viscosity
  `ν` is `c R + c' u + (c² - c) (u · ∇) u`, with `R` the residual of `(u, p)`.
* **general lemma** `NavierStokesR3.TimeCut.force_contDiff`, `NavierStokesR3.TimeCut.force_support`:
  if `c` is smooth, `1` until `T₁ > 0` and `0` from `T₂ < 1` on, `u` is smooth for `0 ≤ t < 1` and
  vanishes off a compact set for `T₁ ≤ t ≤ T₂`, and `f` is smooth with compact support in
  positive time, then `TimeCut.force c u f` is smooth with compact support in positive time.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.stopped_support`: at every time
  `t ≥ 0` the velocity of the stopped flow is supported in the compact set `K` of the flow.
* **all** `NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution.velocity_eq_of_compact`:
  for `ν > 0`, two global smooth solutions of uniformly bounded energy for the same force, one
  of them with all spatial supports in one compact set, have the same velocity at every time
  `t ≥ 0`. This holds for every force and is not special to stopped flows.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.exists_stopped`: for every flow
  `(u, p)` with the properties of Theorem 1.1 at viscosity `ν`, with force `f`, and all times
  `0 < T₁ < T₂ < 1` there is a smooth force of compact support in positive time that equals `f`
  until `T₁`, vanishes from `T₂` on, and has a global smooth solution of bounded energy from
  rest. This solution equals `(u, p)` until `T₁` and is at rest from `T₂` on. For `ν > 0` every
  global smooth solution of bounded energy from rest for that force has its velocity; the
  pressures are not compared.

## Relations

* Uses the comparison of Lemma 10.5 at viscosity one,
  `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc`, and the rescaling
  `NavierStokesR3.ViscosityScaling.rescaleGlobalSolution` of Section 10.4.
* Inside the module: `CandidateProperties.stopped` rests on `TimeCut.residual_cut`.
  `CandidateProperties.exists_stopped` takes the cutoff `TimeCut.stop T₁ T₂` in
  `CandidateProperties.stopped`, with `TimeCut.force_contDiff` and `TimeCut.force_support` for
  the force and `GlobalFiniteEnergySolution.velocity_eq_of_compact` for the uniqueness clause.
* Used later: `NavierStokesR3.RefinedProperties.exists_stopped` is a corollary of
  `CandidateProperties.exists_stopped`; it adds the velocity at the origin at the time `T₁`.
  `NavierStokesR3.AxisCurl.curlZ_residual_cut` takes the curl of `TimeCut.residual_cut`. The
  module `NavierStokes.Relax.Gap` uses `TimeCut.residual_cut`, and the module
  `NavierStokes.Experiments.Superposition` uses `CandidateProperties.stopped` and
  `GlobalFiniteEnergySolution.velocity_eq_of_compact`.
* `NavierStokesR3.Reduction.eq_on_Icc` is the comparison of Lemma 10.5 at every positive
  viscosity on a time interval `[0, T]`. `GlobalFiniteEnergySolution.velocity_eq_of_compact`
  is the same comparison for two global solutions; it is proved here from the case of
  viscosity one and not from that theorem.

## What stays open

The force of the stopped flow is not a cutoff of `f`. Between `T₁` and `T₂` it contains the terms
`c' u + (c² - c) (u · ∇) u`, which brake the flow, and it depends on the cutoff `c`. What a
solution does when `f` itself is cut off in time, or changed in any other way that is not chosen
together with the flow, is not addressed: the file exhibits one force for each pair of times.
No bound is given for the new force between `T₁` and `T₂`. Uniqueness is proved for the
velocity, among global smooth solutions of uniformly bounded energy from rest
(`GlobalFiniteEnergySolution`); the pressures are not compared. The statements hold for every
flow with the properties of Theorem 1.1; they use none of the structure of the constructed flow.

## Implementation notes

`NavierStokes.TimeLocalization.activatedVelocity u` is `TimeCut.cut SmoothCutoffs.timeSwitch u`
by definition; that module switches the local fields on at early times and does not compute the
residual of the cut fields. The spatial operators commute with `cut c` at every point, without
any differentiability hypothesis, because the factor is constant in space
(`fderiv_const_smul_field`). The energy bound uses only that `c` is continuous, hence bounded on
`[0, 1]`. The uniqueness statement is Lemma 10.5 in the form
`WholeSpaceUniqueness.classical_uniqueness_on_Icc`, which is stated at viscosity one; it is moved
to viscosity `ν` with `ViscosityScaling.rescaleGlobalSolution`. It is a statement about
`GlobalFiniteEnergySolution` and would belong next to Lemma 10.5.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Lemma 10.5: the comparison with a solution of compact support; Section 10.4: the
  rescaling (10.22).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3

open ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient coordinateVector)

namespace TimeCut

/-- The space-time field `c(t) w(t, x)`: a field multiplied by a function of time. -/
def cut {V : Type*} [SMul ℝ V] (c : ℝ → ℝ) (w : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ c z.1 • w z

/-- The force of the time-cut fields `(c u, c p)` when `(u, p)` has the force `f`:
`c f + c' u + (c² - c) (u · ∇) u`. -/
def force (c : ℝ → ℝ) (u f : VelocityField) : VelocityField :=
  fun z ↦ c z.1 • f z + deriv c z.1 • u z + (c z.1 ^ 2 - c z.1) • advection u z.1 z.2

/-! ## The cut fields -/

section Field

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ → ℝ} {w : SpaceTime → V}

/-- Where the factor is `1` the cut field is the field. -/
theorem cut_eq_self {z : SpaceTime} (h : c z.1 = 1) : cut c w z = w z := by
  simp only [cut, h, one_smul]

/-- Where the factor is `0` the cut field vanishes. -/
theorem cut_eq_zero {z : SpaceTime} (h : c z.1 = 0) : cut c w z = 0 := by
  simp only [cut, h, zero_smul]

/-- At every time the spatial support of a cut field lies in that of the field. -/
theorem tsupport_cut_subset (c : ℝ → ℝ) (w : SpaceTime → V) (t : ℝ) :
    tsupport (fun x : Space ↦ cut c w (t, x)) ⊆ tsupport fun x : Space ↦ w (t, x) :=
  tsupport_smul_subset_right (fun _ : Space ↦ c t) fun x : Space ↦ w (t, x)

/-- A field that is smooth for `0 ≤ t < 1`, multiplied by a smooth function of time that vanishes
from some `T₂ < 1` on, is smooth for `t ≥ 0`. -/
theorem cut_contDiffOn (hc : ContDiff ℝ ∞ c) {T₂ : ℝ} (hT₂ : T₂ < 1)
    (h0 : ∀ t, T₂ ≤ t → c t = 0) (hw : ContDiffOn ℝ ∞ w preSingularDomain) :
    ContDiffOn ℝ ∞ (cut c w) futureDomain := by
  rintro ⟨t, x⟩ hz
  have ht0 : (0 : ℝ) ≤ t := hz.1
  rcases lt_or_ge t 1 with ht | ht
  · have hpre : ContDiffWithinAt ℝ ∞ (cut c w) preSingularDomain (t, x) :=
      (hc.comp contDiff_fst).contDiffWithinAt.smul (hw (t, x) ⟨⟨ht0, ht⟩, mem_univ x⟩)
    refine hpre.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Iio (1 : ℝ) ×ˢ (univ : Set Space), isOpen_Iio.prod isOpen_univ, ⟨ht, mem_univ x⟩, ?_⟩)
    intro y hy
    exact ⟨⟨hy.2.1, hy.1.1⟩, mem_univ y.2⟩
  · have hzero : cut c w =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
      filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show ((t, x) : SpaceTime) ∈ Ioi T₂ ×ˢ (univ : Set Space) from
          ⟨hT₂.trans_le ht, mem_univ x⟩)] with y hy
      exact cut_eq_zero (h0 y.1 (le_of_lt hy.1))
    exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt

/-- A field that is smooth for `0 < t < 1`, multiplied by a smooth function of time that vanishes
until some `T₁ > 0` and from some `T₂ < 1` on, is smooth on space-time. -/
theorem cut_contDiff (hc : ContDiff ℝ ∞ c) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : T₂ < 1)
    (h1 : ∀ t ≤ T₁, c t = 0) (h2 : ∀ t, T₂ ≤ t → c t = 0)
    (hw : ContDiffOn ℝ ∞ w (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space))) :
    ContDiff ℝ ∞ (cut c w) := by
  refine contDiff_iff_contDiffAt.2 ?_
  rintro ⟨t, x⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact (hc.comp contDiff_fst).contDiffAt.smul
      (hw.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩))
  · have hzero : cut c w =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
      rcases le_or_gt t 0 with h | h
      · filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds
          (show ((t, x) : SpaceTime) ∈ Iio T₁ ×ˢ (univ : Set Space) from
            ⟨h.trans_lt hT₁, mem_univ x⟩)] with y hy
        exact cut_eq_zero (h1 y.1 (le_of_lt hy.1))
      · have ht1 : 1 ≤ t := not_lt.1 fun hlt ↦ ht ⟨h, hlt⟩
        filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
          (show ((t, x) : SpaceTime) ∈ Ioi T₂ ×ˢ (univ : Set Space) from
            ⟨hT₂.trans_le ht1, mem_univ x⟩)] with y hy
        exact cut_eq_zero (h2 y.1 (le_of_lt hy.1))
    exact contDiffAt_const.congr_of_eventuallyEq hzero

end Field

/-! ## The operators of the equation on cut fields -/

/-- The spatial derivative of a cut velocity is the factor times the spatial derivative. -/
theorem spatialDerivative_cut (c : ℝ → ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (cut c u) t x = c t • spatialDerivative u t x :=
  congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun y : Space ↦ u (t, y)) (c t)) x

/-- The divergence of a cut velocity is the factor times the divergence. -/
theorem spatialDivergence_cut (c : ℝ → ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (cut c u) t x = c t * spatialDivergence u t x := by
  unfold spatialDivergence
  simp only [spatialDerivative_cut, smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The advection term of a cut velocity is the square of the factor times the advection term. -/
theorem advection_cut (c : ℝ → ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    advection (cut c u) t x = c t ^ 2 • advection u t x := by
  unfold advection
  rw [spatialDerivative_cut, smul_apply]
  change c t • spatialDerivative u t x (c t • u (t, x)) = _
  rw [map_smul, smul_smul, sq]

/-- The Laplacian of a cut velocity is the factor times the Laplacian. -/
theorem spatialLaplacian_cut (c : ℝ → ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialLaplacian (cut c u) t x = c t • spatialLaplacian u t x := by
  simp only [spatialLaplacian, spatialDerivative_cut, smul_apply]
  simp only [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply]

/-- The gradient of a cut pressure is the factor times the gradient. -/
theorem pressureGradient_cut (c : ℝ → ℝ) (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (cut c p) t x = c t • pressureGradient p t x := by
  unfold pressureGradient cut
  simp only [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_assoc _ _ _

/-- The time derivative of a cut velocity, at a point where the factor and the time slice of the
velocity are differentiable: `∂ₜ (c u) = c' u + c ∂ₜ u`. -/
theorem temporalDerivative_cut {c : ℝ → ℝ} {u : VelocityField} {t : ℝ} {x : Space}
    (hc : DifferentiableAt ℝ c t) (hu : DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t) :
    temporalDerivative (cut c u) t x = deriv c t • u (t, x) + c t • temporalDerivative u t x := by
  change deriv (fun s : ℝ ↦ c s • u (s, x)) t =
    deriv c t • u (t, x) + c t • deriv (fun s : ℝ ↦ u (s, x)) t
  rw [deriv_fun_smul hc hu, add_comm]

/-- **The residual of time-cut fields.** For every viscosity `ν`, every function `c` of time and
all fields `u`, `p`, at a point `(t, x)` where `c` and the time slice `s ↦ u (s, x)` are
differentiable, the residual of `(c u, c p)` is `c R + c' u + (c² - c) (u · ∇) u`, with `R` the
residual of `(u, p)`.

Why it matters: it gives the force that a multiple `c(t) u` of a flow needs.
Proof idea: the spatial operators commute with the factor, the advection term is quadratic in
it, and the time derivative adds `c' u`. -/
theorem residual_cut (ν : ℝ) {c : ℝ → ℝ} {u : VelocityField} (p : PressureField) {t : ℝ}
    {x : Space} (hc : DifferentiableAt ℝ c t)
    (hu : DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t) :
    navierStokesResidual ν (cut c u) (cut c p) t x =
      c t • navierStokesResidual ν u p t x + deriv c t • u (t, x) +
        (c t ^ 2 - c t) • advection u t x := by
  unfold navierStokesResidual
  rw [temporalDerivative_cut hc hu, advection_cut, spatialLaplacian_cut, pressureGradient_cut]
  module

/-! ## The force of the cut fields -/

/-- A function that is differentiable at `t` and constant on a set that contains `t` and has
unique derivatives there, for instance `(-∞, t]` or `[t, ∞)`, has derivative zero at `t`. -/
private theorem deriv_eq_zero_of_const_on {c : ℝ → ℝ} {t a : ℝ} {s : Set ℝ}
    (hc : DifferentiableAt ℝ c t) (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s)
    (h : ∀ r ∈ s, c r = a) : deriv c t = 0 :=
  hs.eq_deriv _ hc.hasDerivAt.hasDerivWithinAt ((hasDerivWithinAt_const t s a).congr h (h t ht))

section Force

variable {c : ℝ → ℝ} {T₁ T₂ : ℝ}

/-- Until the factor leaves the value `1` the force of the cut fields is the force. -/
theorem force_eq_of_le (hc : Differentiable ℝ c) (h1 : ∀ t ≤ T₁, c t = 1) {t : ℝ}
    (ht : t ≤ T₁) (u f : VelocityField) (x : Space) : force c u f (t, x) = f (t, x) := by
  have hd : deriv c t = 0 := deriv_eq_zero_of_const_on (hc t) (uniqueDiffWithinAt_Iic t)
    self_mem_Iic fun s (hs : s ≤ t) ↦ h1 s (hs.trans ht)
  simp [force, h1 t ht, hd]

/-- Once the factor has reached the value `0` the force of the cut fields vanishes. -/
theorem force_eq_zero_of_ge (hc : Differentiable ℝ c) (h0 : ∀ t, T₂ ≤ t → c t = 0) {t : ℝ}
    (ht : T₂ ≤ t) (u f : VelocityField) (x : Space) : force c u f (t, x) = 0 := by
  have hd : deriv c t = 0 := deriv_eq_zero_of_const_on (hc t) (uniqueDiffWithinAt_Ici t)
    self_mem_Ici fun s (hs : t ≤ s) ↦ h0 s (ht.trans hs)
  simp [force, h0 t ht, hd]

/-- **The force of the cut fields is smooth.** If `c` is smooth, `1` until `T₁ > 0` and `0` from
`T₂ < 1` on, `u` is smooth for `0 ≤ t < 1` and `f` is smooth, then
`c f + c' u + (c² - c) (u · ∇) u` is smooth on space-time.

Why it matters: the force of the stopped flow is smooth on all of space-time, although `u` is
smooth only before the singular time.
Proof idea: the factors `c'` and `c² - c` vanish until `T₁` and from `T₂` on, and `u` is smooth
for `0 < t < 1`. -/
theorem force_contDiff (hc : ContDiff ℝ ∞ c) (hT₁ : 0 < T₁) (hT₂ : T₂ < 1)
    (h1 : ∀ t ≤ T₁, c t = 1) (h0 : ∀ t, T₂ ≤ t → c t = 0) {u f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u preSingularDomain) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (force c u f) := by
  have hd : Differentiable ℝ c := hc.differentiable (by simp)
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hu' : ContDiffOn ℝ ∞ u (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) :=
    hu.mono (prod_mono Ioo_subset_Ico_self subset_rfl)
  have hadv : ContDiffOn ℝ ∞ (fun z : SpaceTime ↦ advection u z.1 z.2)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) :=
    (NavierStokes.ResidualRegularity.contDiffOn_spatialDerivative hopen hu').clm_apply hu'
  have hsecond : ContDiff ℝ ∞ (cut (deriv c) u) :=
    cut_contDiff (contDiff_infty_iff_deriv.1 hc).2 hT₁ hT₂
      (fun t ht ↦ deriv_eq_zero_of_const_on (hd t) (uniqueDiffWithinAt_Iic t) self_mem_Iic
        fun s (hs : s ≤ t) ↦ h1 s (hs.trans ht))
      (fun t ht ↦ deriv_eq_zero_of_const_on (hd t) (uniqueDiffWithinAt_Ici t) self_mem_Ici
        fun s (hs : t ≤ s) ↦ h0 s (ht.trans hs)) hu'
  have hthird : ContDiff ℝ ∞
      (cut (fun t ↦ c t ^ 2 - c t) fun z : SpaceTime ↦ advection u z.1 z.2) :=
    cut_contDiff ((hc.pow 2).sub hc) hT₁ hT₂ (fun t ht ↦ by simp [h1 t ht])
      (fun t ht ↦ by simp [h0 t ht]) hadv
  exact (((hc.comp contDiff_fst).smul hf).add hsecond).add hthird

/-- **The force of the cut fields has compact support in positive time.** If `c` is
differentiable, `1` until `T₁ > 0` and `0` from `T₂` on, `u (t, ·)` vanishes off a compact set `K`
for `T₁ ≤ t ≤ T₂`, and `f` has compact support in positive time, then so has
`c f + c' u + (c² - c) (u · ∇) u`: its support lies in the union of the support of `f` and
`[T₁, T₂] × K`.

Why it matters: the force of the stopped flow is a force of the kind that Theorem 1.1 allows.
Proof idea: outside the support of `f` and outside `[T₁, T₂] × K` all three terms vanish. -/
theorem force_support (hc : Differentiable ℝ c) (hT₁ : 0 < T₁) (h1 : ∀ t ≤ T₁, c t = 1)
    (h0 : ∀ t, T₂ ≤ t → c t = 0) {u f : VelocityField} {K : Set Space} (hK : IsCompact K)
    (hu : ∀ t ∈ Icc T₁ T₂, ∀ x ∉ K, u (t, x) = 0) (hf : CompactPositiveTimeSupport f) :
    CompactPositiveTimeSupport (force c u f) := by
  have hS : IsCompact (tsupport f ∪ Icc T₁ T₂ ×ˢ K) := hf.1.union (isCompact_Icc.prod hK)
  have hzero : ∀ z : SpaceTime, z ∉ tsupport f ∪ Icc T₁ T₂ ×ˢ K → force c u f z = 0 := by
    rintro ⟨t, x⟩ hz
    rw [mem_union, not_or] at hz
    have hfz : f (t, x) = 0 := image_eq_zero_of_notMem_tsupport hz.1
    by_cases ht : t ∈ Icc T₁ T₂
    · have hx : x ∉ K := fun hx ↦ hz.2 ⟨ht, hx⟩
      simp [force, hfz, hu t ht x hx, advection]
    · rcases lt_or_ge t T₁ with hlt | hge
      · exact (force_eq_of_le hc h1 hlt.le u f x).trans hfz
      · exact force_eq_zero_of_ge hc h0 (lt_of_not_ge fun h ↦ ht ⟨hge, h⟩).le u f x
  have hsub : tsupport (force c u f) ⊆ tsupport f ∪ Icc T₁ T₂ ×ˢ K :=
    closure_minimal (fun z hz ↦ by_contra fun hn ↦ hz (hzero z hn)) hS.isClosed
  refine ⟨HasCompactSupport.intro hS hzero, fun z hz ↦ ?_⟩
  rcases hsub hz with h | h
  · exact hf.2 h
  · exact ⟨hT₁.trans_le h.1.1, mem_univ z.2⟩

end Force

/-! ## The energy of a cut velocity -/

/-- A velocity of uniformly bounded energy for `0 ≤ t < 1`, multiplied by a continuous function
of time that vanishes from some `T₂ < 1` on, has uniformly bounded energy for `t ≥ 0`. -/
theorem cut_energy {c : ℝ → ℝ} (hc : Continuous c) {T₂ : ℝ} (hT₂ : T₂ < 1)
    (h0 : ∀ t, T₂ ≤ t → c t = 0) {u : VelocityField} (hu : UniformFiniteEnergy (Ico 0 1) u) :
    UniformFiniteEnergy (Ici 0) (cut c u) := by
  obtain ⟨E, hE, hu⟩ := hu
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  have hsq (t : ℝ) : (fun x : Space ↦ ‖cut c u (t, x)‖ ^ 2) =
      fun x : Space ↦ c t ^ 2 * ‖u (t, x)‖ ^ 2 := by
    funext x
    simp only [cut, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have henergy (t : ℝ) : kineticEnergy (cut c u) t = c t ^ 2 * kineticEnergy u t := by
    simp only [kineticEnergy, hsq, integral_const_mul]
    ring
  refine ⟨B ^ 2 * E, mul_nonneg (sq_nonneg B) hE, fun t ht ↦ ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · obtain ⟨hI, hbound⟩ := hu t ⟨ht, ht1⟩
    refine ⟨?_, ?_⟩
    · rw [SquareIntegrableAtTime, hsq]
      exact hI.const_mul _
    · have hcB := abs_le.1 (hB t ⟨ht, ht1.le⟩)
      rw [henergy]
      exact mul_le_mul (sq_le_sq' hcB.1 hcB.2) hbound
        (mul_nonneg (by norm_num) (integral_nonneg fun x ↦ sq_nonneg _)) (sq_nonneg B)
  · have hct : c t = 0 := h0 t (hT₂.le.trans ht1)
    refine ⟨?_, ?_⟩
    · rw [SquareIntegrableAtTime, hsq, hct]
      simp
    · rw [henergy, hct]
      simpa using mul_nonneg (sq_nonneg B) hE

/-! ## A cutoff between two times -/

/-- A function of time that is smooth, `1` for `t ≤ T₁` and `0` for `t ≥ T₂`, when `T₁ < T₂`:
`Real.smoothTransition ((T₂ - t) / (T₂ - T₁))`. -/
def stop (T₁ T₂ t : ℝ) : ℝ :=
  Real.smoothTransition ((T₂ - t) / (T₂ - T₁))

/-- The cutoff `stop T₁ T₂` is smooth. -/
theorem stop_contDiff (T₁ T₂ : ℝ) : ContDiff ℝ ∞ (stop T₁ T₂) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The cutoff `stop T₁ T₂` is `1` until `T₁`. -/
theorem stop_eq_one {T₁ T₂ t : ℝ} (h : T₁ < T₂) (ht : t ≤ T₁) : stop T₁ T₂ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h)).2 (by linarith))

/-- The cutoff `stop T₁ T₂` is `0` from `T₂` on. -/
theorem stop_eq_zero {T₁ T₂ t : ℝ} (h : T₁ < T₂) (ht : T₂ ≤ t) : stop T₁ T₂ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

end TimeCut

/-! ## The stopped flow -/

variable {ν : ℝ} {u : VelocityField} {p : PressureField} {f : VelocityField} {K : Set Space}

/-- **The stopped flow.** For a flow `(u, p)` with the properties of Theorem 1.1 at viscosity `ν`
with force `f`, and a smooth function `c` of time that vanishes from some `T₂ < 1` on, the fields
`(c u, c p)` are a global smooth solution of uniformly bounded energy, from rest, for the force
`c f + c' u + (c² - c) (u · ∇) u`. -/
def ProblemStatement.CandidateProperties.stopped (hc : CandidateProperties ν u p f K)
    {c : ℝ → ℝ} (hcs : ContDiff ℝ ∞ c) {T₂ : ℝ} (hT₂ : T₂ < 1) (h0 : ∀ t, T₂ ≤ t → c t = 0) :
    GlobalFiniteEnergySolution ν (TimeCut.force c u f) where
  velocity := TimeCut.cut c u
  pressure := TimeCut.cut c p
  velocity_smooth := TimeCut.cut_contDiffOn hcs hT₂ h0 hc.velocity_smooth
  pressure_smooth := TimeCut.cut_contDiffOn hcs hT₂ h0 hc.pressure_smooth
  zero_initial_velocity x := by
    simp only [TimeCut.cut, hc.zero_initial_velocity, smul_zero]
  divergence_free t ht x := by
    rw [TimeCut.spatialDivergence_cut]
    rcases lt_or_ge t 1 with ht1 | ht1
    · rw [hc.divergence_free t ⟨ht, ht1⟩ x, mul_zero]
    · rw [h0 t (hT₂.le.trans ht1), zero_mul]
  navier_stokes t ht x := by
    have hd : Differentiable ℝ c := hcs.differentiable (by simp)
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hu : DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t :=
        DifferentiableAt.fun_comp' (f := fun s : ℝ ↦ ((s, x) : SpaceTime)) t
          ((NavierStokes.ProblemStatement.smooth_at_interior hc.velocity_smooth ⟨ht, ht1⟩
            x).differentiableAt (by simp))
          (differentiableAt_id.prodMk (differentiableAt_const x))
      rw [TimeCut.residual_cut ν p (hd t) hu, hc.navier_stokes t ⟨ht, ht1⟩ x]
      rfl
    · have hT : T₂ < t := hT₂.trans_le ht1
      have hslice : (fun s : ℝ ↦ TimeCut.cut c u (s, x)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hT] with s hs
        exact TimeCut.cut_eq_zero (h0 s (le_of_lt hs))
      have htime : temporalDerivative (TimeCut.cut c u) t x = 0 := by
        unfold temporalDerivative
        rw [hslice.fderiv_eq]
        simp
      unfold navierStokesResidual
      rw [htime, TimeCut.advection_cut, TimeCut.spatialLaplacian_cut,
        TimeCut.pressureGradient_cut, TimeCut.force_eq_zero_of_ge hd h0 hT.le, h0 t hT.le]
      simp
  energy_bounded := TimeCut.cut_energy hcs.continuous hT₂ h0 hc.energy_bounded

/-- At every time `t ≥ 0` the spatial support of the velocity of the stopped flow lies in the
compact set `K` that contains the spatial supports of the flow.

Why it matters: compact slices are the hypothesis of the uniqueness statement
`GlobalFiniteEnergySolution.velocity_eq_of_compact`.
Proof idea: the factor does not enlarge the spatial support, and the stopped velocity vanishes
for `t ≥ 1`. -/
theorem ProblemStatement.CandidateProperties.stopped_support
    (hc : CandidateProperties ν u p f K) {c : ℝ → ℝ} (hcs : ContDiff ℝ ∞ c) {T₂ : ℝ}
    (hT₂ : T₂ < 1) (h0 : ∀ t, T₂ ≤ t → c t = 0) {t : ℝ} (ht : 0 ≤ t) :
    tsupport (fun x : Space ↦ (hc.stopped hcs hT₂ h0).velocity (t, x)) ⊆ K := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · exact (TimeCut.tsupport_cut_subset c u t).trans (hc.velocity_support t ⟨ht, ht1⟩)
  · have hz : (fun x : Space ↦ (hc.stopped hcs hT₂ h0).velocity (t, x)) = 0 :=
      funext fun x ↦ TimeCut.cut_eq_zero (h0 t (hT₂.le.trans ht1))
    rw [tsupport_eq_empty_iff.2 hz]
    exact empty_subset K

/-! ## Uniqueness of a global solution with compact slices -/

/-- The case of viscosity one of `GlobalFiniteEnergySolution.velocity_eq_of_compact`, with the
viscosity as a variable `μ = 1`, so that it applies to rescaled solutions. -/
private theorem velocity_eq_of_compact_one {μ : ℝ} (hμ : μ = 1) {g : VelocityField}
    (s v : GlobalFiniteEnergySolution μ g) {K : Set Space} (hK : IsCompact K)
    (hs : ∀ t : ℝ, 0 ≤ t → tsupport (fun x : Space ↦ s.velocity (t, x)) ⊆ K) {t : ℝ}
    (ht : 0 ≤ t) (x : Space) : s.velocity (t, x) = v.velocity (t, x) := by
  subst hμ
  rcases ht.eq_or_lt with rfl | hpos
  · rw [s.zero_initial_velocity, v.zero_initial_velocity]
  · have hsub : Icc (0 : ℝ) t ×ˢ (univ : Set Space) ⊆ futureDomain := fun z hz ↦ ⟨hz.1.1, hz.2⟩
    exact WholeSpaceUniqueness.classical_uniqueness_on_Icc hpos (s.velocity_smooth.mono hsub)
      (v.velocity_smooth.mono hsub) (s.pressure_smooth.mono hsub) (v.pressure_smooth.mono hsub)
      hK (fun r hr ↦ hs r hr.1) (v.energy_bounded.mono fun r hr ↦ hr.1)
      (fun r hr y ↦ s.divergence_free r hr.1.le y) (fun r hr y ↦ v.divergence_free r hr.1.le y)
      (fun r hr y ↦ (s.navier_stokes r hr.1 y).trans (v.navier_stokes r hr.1 y).symm)
      (fun y ↦ (s.zero_initial_velocity y).trans (v.zero_initial_velocity y).symm)
      t ⟨hpos.le, le_rfl⟩ x

/-- **A global solution with compact slices is the only one.** Let `ν > 0` and let `s`, `v` be
global smooth solutions of uniformly bounded energy, from rest, for the same force `g` at
viscosity `ν`. If the spatial supports of the velocity of `s` at all times `t ≥ 0` lie in one
compact set, then `s` and `v` have the same velocity at every time `t ≥ 0`. Nothing is assumed
on the support, the growth or the pressure of `v`, and the pressures are not compared. This is
the comparison of Lemma 10.5 of the paper in its general form
(`WholeSpaceUniqueness.classical_uniqueness_on_Icc`) on every interval `[0, t]`, moved to
viscosity `ν` by the rescaling of Section 10.4.

Why it matters: a global solution with compact slices is then the only global smooth solution
of bounded energy for its force, as far as the velocity is concerned. -/
theorem ProblemStatement.GlobalFiniteEnergySolution.velocity_eq_of_compact (hν : 0 < ν)
    {g : VelocityField} (s v : GlobalFiniteEnergySolution ν g) {K : Set Space}
    (hK : IsCompact K)
    (hs : ∀ t : ℝ, 0 ≤ t → tsupport (fun x : Space ↦ s.velocity (t, x)) ⊆ K) {t : ℝ}
    (ht : 0 ≤ t) (x : Space) : s.velocity (t, x) = v.velocity (t, x) := by
  obtain ⟨a, ha0, hμ⟩ : ∃ a : ℝ, a ≠ 0 ∧ a ^ 2 * ν = 1 :=
    ⟨(Real.sqrt ν)⁻¹, inv_ne_zero (Real.sqrt_pos.2 hν).ne', by
      rw [inv_pow, Real.sq_sqrt hν.le, inv_mul_cancel₀ hν.ne']⟩
  have key := velocity_eq_of_compact_one hμ (ViscosityScaling.rescaleGlobalSolution s a ha0)
    (ViscosityScaling.rescaleGlobalSolution v a ha0)
    (hK.image (continuous_id.const_smul (a⁻¹)⁻¹))
    (fun r hr ↦ tsupport_spatialScale_subset (hs r hr) a a⁻¹ (inv_ne_zero ha0)) ht (a • x)
  change a • s.velocity (t, a⁻¹ • a • x) = a • v.velocity (t, a⁻¹ • a • x) at key
  rw [inv_smul_smul₀ ha0] at key
  exact (smul_right_inj ha0).1 key

/-- **A flow of Theorem 1.1 can be stopped at any time before the singular time.** Let `(u, p)`
be a flow with the properties of Theorem 1.1 at viscosity `ν`, with force `f`, and let
`0 < T₁ < T₂ < 1`. Then there is a smooth force `g` with compact support in positive time that
equals `f` for `t ≤ T₁` and vanishes for `t ≥ T₂`, and a global smooth solution `s` of uniformly
bounded energy for `g`, from rest, that equals `(u, p)` for `t ≤ T₁`, is at rest for `t ≥ T₂`,
and has its velocity supported in the compact set `K` of the flow at every time `t ≥ 0`. If
`ν > 0`, every global smooth solution of uniformly bounded energy for `g`, from rest, has the
velocity of `s` at every time `t ≥ 0`.

The statement does not expose `g`. In the proof it is not a cutoff of `f`: it is
`c f + c' u + (c² - c) (u · ∇) u` for the cutoff `c = TimeCut.stop T₁ T₂`, and the solution is
`(c u, c p)` (`ProblemStatement.CandidateProperties.stopped`). What a solution does when `f`
itself is cut off is not addressed.

Why it matters: the force until a time before the singular time does not force the breakdown.
It can be continued so that the fluid comes to rest, and for `ν > 0` no other global smooth
solution of bounded energy has another velocity.
Proof idea: the fields `(c u, c p)` solve the equations with the force above
(`TimeCut.residual_cut`); the force is smooth with compact support in positive time
(`TimeCut.force_contDiff`, `TimeCut.force_support`); the uniqueness clause is
`GlobalFiniteEnergySolution.velocity_eq_of_compact`. -/
@[answers truncation : all]
theorem ProblemStatement.CandidateProperties.exists_stopped
    (hc : CandidateProperties ν u p f K) {T₁ T₂ : ℝ} (h0 : 0 < T₁) (h12 : T₁ < T₂)
    (h2 : T₂ < 1) :
    ∃ g : VelocityField, ContDiff ℝ ∞ g ∧ CompactPositiveTimeSupport g ∧
      (∀ t : ℝ, t ≤ T₁ → ∀ x : Space, g (t, x) = f (t, x)) ∧
      (∀ t : ℝ, T₂ ≤ t → ∀ x : Space, g (t, x) = 0) ∧
      ∃ s : GlobalFiniteEnergySolution ν g,
        (∀ t : ℝ, t ≤ T₁ → ∀ x : Space,
          s.velocity (t, x) = u (t, x) ∧ s.pressure (t, x) = p (t, x)) ∧
        (∀ t : ℝ, T₂ ≤ t → ∀ x : Space, s.velocity (t, x) = 0 ∧ s.pressure (t, x) = 0) ∧
        (∀ t : ℝ, 0 ≤ t → tsupport (fun x : Space ↦ s.velocity (t, x)) ⊆ K) ∧
        (0 < ν → ∀ v : GlobalFiniteEnergySolution ν g, ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
          v.velocity (t, x) = s.velocity (t, x)) := by
  have hcs := TimeCut.stop_contDiff T₁ T₂
  have hd : Differentiable ℝ (TimeCut.stop T₁ T₂) := hcs.differentiable (by simp)
  have hone : ∀ t ≤ T₁, TimeCut.stop T₁ T₂ t = 1 := fun t ht ↦ TimeCut.stop_eq_one h12 ht
  have hzero : ∀ t, T₂ ≤ t → TimeCut.stop T₁ T₂ t = 0 := fun t ht ↦
    TimeCut.stop_eq_zero h12 ht
  have hoff : ∀ t ∈ Icc T₁ T₂, ∀ x ∉ K, u (t, x) = 0 := fun t ht x hx ↦
    image_eq_zero_of_notMem_tsupport (f := fun y : Space ↦ u (t, y)) fun h ↦
      hx (hc.velocity_support t ⟨h0.le.trans ht.1, ht.2.trans_lt h2⟩ h)
  exact ⟨TimeCut.force (TimeCut.stop T₁ T₂) u f,
    TimeCut.force_contDiff hcs h0 h2 hone hzero hc.velocity_smooth hc.force_smooth,
    TimeCut.force_support hd h0 hone hzero hc.support_compact hoff hc.force_support,
    fun t ht x ↦ TimeCut.force_eq_of_le hd hone ht u f x,
    fun t ht x ↦ TimeCut.force_eq_zero_of_ge hd hzero ht u f x,
    hc.stopped hcs h2 hzero,
    fun t ht x ↦ ⟨TimeCut.cut_eq_self (hone t ht), TimeCut.cut_eq_self (hone t ht)⟩,
    fun t ht x ↦ ⟨TimeCut.cut_eq_zero (hzero t ht), TimeCut.cut_eq_zero (hzero t ht)⟩,
    fun t ht ↦ hc.stopped_support hcs h2 hzero ht,
    fun hν v t ht x ↦ ((hc.stopped hcs h2 hzero).velocity_eq_of_compact hν v
      hc.support_compact (fun r hr ↦ hc.stopped_support hcs h2 hzero hr) ht x).symm⟩

end NavierStokesR3
