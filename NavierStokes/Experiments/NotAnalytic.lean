/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.BaseForce
import NavierStokes.Analysis.Flat.Cutoff
import NavierStokes.Analysis.Smooth.Cutoffs
import NavierStokes.Torus.Patches.SquaredPartition
import NavierStokes.Waves.Gaussian.TailFlat
import NavierStokes.Relax.Work
import NavierStokes.AnalyticForce.Slice
import Questions.NavierStokes

/-!
# The cut functions of the construction and the force are not real-analytic

## Motivation

Which functions of the construction fail to be real-analytic, and can the force of a flow of
Theorem 1.1 be real-analytic in space at every time? This is a part of question `analytic`
(Hou's third question: could this blowup be built with a real-analytic force?) and of the
thought experiment `analytic-force` of the site (real-analytic force).

The experiment lists the steps of the forced Navier–Stokes blowup that use functions which
vanish on one side of a point and not on the other. This file proves that the functions
`FlatCutoff.edge c x / x ^ k`, the step `OutgoingSchedule.sigma` of the profile, Mathlib's smooth
transition and the leading stress pair are not real-analytic at the stated points.

The experiment asks for a real-analytic force, "hence without compact support". The second part
of the file proves this step: a real-analytic function with compact support is zero, and the
force of every flow with the properties of Theorem 1.1 is not zero. So at some time before the
singular time the force is not real-analytic in space.

## The idea

A function of one real variable that is real-analytic at a point either vanishes on a
neighbourhood of the point or has no zero near the point other than the point itself. So a
function that vanishes on one side of a point and has no zero on the other side, near the
point, is not real-analytic there. Each cut function of
the construction is of this kind at an end of its support: the flat edge `exp (-c / x²)`, the
smooth step of the profile, the smooth transition of Mathlib, and the leading stress, which
vanishes outside the active annulus and is not zero inside.

In several variables the identity theorem plays the same part. A normed space is connected, so
a function that is real-analytic at every point and vanishes near one point is zero. A function
with compact support on a space that is not compact vanishes near some point. So a real-analytic
function with compact support is zero. The force of a flow of Theorem 1.1 has compact support,
and it is not zero: at some point before the singular time it pushes the flow, that is
`⟨u, f⟩ > 0` there. At the time of such a point its slice in space is not real-analytic at
every point.

## Main results

* **general lemma** `NavierStokes.Experiments.NotAnalytic.not_analyticAt_of_frequently`: a function
  of one real variable that vanishes at points arbitrarily close to `x₀` (other than `x₀`) and is
  not zero at points arbitrarily close to `x₀` is not real-analytic at `x₀`.
  `not_analyticAt_of_zero_left`, `not_analyticAt_of_zero_right`: the cases where it vanishes on
  one side of `x₀` and has no zero on the other side, near `x₀`.
* **family** `NavierStokes.Experiments.NotAnalytic.edge_div_pow_not_analyticAt`,
  `edge_not_analyticAt`: for every real `c` and every natural `k`, the function
  `x ↦ FlatCutoff.edge c x / x ^ k` is not real-analytic at `0`; the edge is `exp (-c / x²)` for
  `x > 0` and `0` for `x ≤ 0`. For `c > 0` it is the flat edge of the construction (for `c ≤ 0` it
  is not continuous at `0`).
* **construction** `NavierStokes.Experiments.NotAnalytic.sigma_not_analyticAt_zero`,
  `sigma_not_analyticAt_one`: the smooth step `σ` of the profile is real-analytic at neither end
  of `[0, 1]`.
* **one example** `NavierStokes.Experiments.NotAnalytic.smoothTransition_not_analyticAt`:
  Mathlib's smooth transition `Real.smoothTransition` is not real-analytic at `0`.
* **family** `NavierStokes.Experiments.NotAnalytic.stress_not_analyticAt_left`,
  `stress_not_analyticAt_right`: on a full true cone, for every `η ∈ [-1, 1]` the pair of leading
  stresses `X ↦ T₀ (X, η)` is not real-analytic at the two ends `X_a = activeLeft` and
  `X_b = activeRight` of the active annulus: it vanishes for `0 ≤ X ≤ X_a` and for `X ≥ X_b` and
  is not zero between.
* **construction** `NavierStokes.Experiments.NotAnalytic.selected_stress_not_analyticAt`: both
  statements for the profile of the selected construction.
* **general lemma** `NavierStokes.Experiments.NotAnalytic.eq_zero_of_eventually_eq_zero`,
  `not_analyticOnNhd_of_eventually_eq_zero`: a function on a real normed space that is
  real-analytic at every point and vanishes near one point is zero; so a function that vanishes
  near one point and is not zero at another fails to be real-analytic at some point.
* **general lemma** `NavierStokes.Experiments.NotAnalytic.eq_zero_of_hasCompactSupport`: a function
  on a nontrivial real normed space that is real-analytic at every point and has compact support is
  zero.
* **family** `NavierStokes.Experiments.NotAnalytic.scaledCutoff_not_analyticOnNhd`,
  `slotCutoff_not_analyticOnNhd`, `dyadicMask_not_analyticOnNhd`: three cutoffs of the
  construction fail to be real-analytic at some point of the line: the factor `q ↦ χ(a q)` of
  the sums over the orders of the base flow and over the stages, for every `a ≠ 0`; the cutoff
  of a pulse in its slot, for every slot length `L > 0`; the masks of the squared partition in
  the scale, for every integer index.
* **all** `NavierStokes.Experiments.NotAnalytic.exists_force_slice_not_analyticOnNhd`,
  `force_not_analyticOnNhd`: for every flow with the properties of Theorem 1.1 at a viscosity
  `ν ≥ 0` there is a time `0 < t < 1` at which the force `x ↦ f (t, x)` fails to be real-analytic
  at some point of `ℝ³`; and `f` fails to be real-analytic at some point of space-time.

## Relations

* Uses, of Mathlib: the isolated-zeros theorem in one variable
  (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`) and the identity theorem on a
  connected set (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).
* Uses, of the older libraries: the definitions `NavierStokes.FlatCutoff.edge`,
  `NavierStokes.OutgoingSchedule.sigma`, `NavierStokes.SmoothCutoffs.scaledCutoff`,
  `NavierStokes.GaussianTailFlat.slotCutoff` and `NavierStokes.SquaredPartition.dyadicMask` with
  their values near the ends of their supports; for the stress,
  `NavierStokes.LeadingStressWeights.stress_zero_before`,
  `NavierStokes.LeadingStressWeights.stress_zero_after` and
  `NavierStokes.LeadingStressWeights.stress_ne_zero`; for the force,
  `NavierStokesR3.ProblemStatement.CandidateProperties.exists_inner_pos` (the force pushes the
  flow at a point before the singular time: `⟨u, f⟩ > 0`).
* Inside the module: `not_analyticAt_of_zero_left` and `not_analyticAt_of_zero_right` are cases
  of `not_analyticAt_of_frequently`; `edge_not_analyticAt` is the case `k = 0` of
  `edge_div_pow_not_analyticAt`; `selected_stress_not_analyticAt` is the instance of
  `stress_not_analyticAt_left` and `stress_not_analyticAt_right` for the selected profile;
  the three statements on the cutoffs follow from `not_analyticOnNhd_of_eventually_eq_zero`; the
  two statements on the force follow from `eq_zero_of_hasCompactSupport` and that point.
* `eq_zero_of_hasCompactSupport` is a corollary of the same fact of the folder
  `NavierStokes/AnalyticForce`, stated there for a space that is not compact
  (`NavierStokes.AnalyticForce.eq_zero_of_analyticOnNhd_of_hasCompactSupport`). That folder
  also has the form "a slice of the force that is real-analytic on `ℝ³` is zero"
  (`NavierStokes.AnalyticForce.force_eq_zero_of_analyticOnNhd`).
  `exists_force_slice_not_analyticOnNhd` is that form at the time of a point at which the force
  pushes the flow. No theorem links the two folders.
* Stronger statements at the singular point. For the stage fields summed with certain cutoff
  schedules, `NavierStokesR3.exists_gapped_flow_force_not_gevrey` and
  `NavierStokesR3.breakdown_quantitative` prove that every admissible force is not analytic
  at `(1, 0)` jointly in time and space; those theorems do not identify the witness that the
  proof of `breakdown` takes. They are for the pressure of the construction. For velocities
  of the same form, for the schedules above its own stage thresholds, with every pressure, this
  is `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` of the folder
  `NavierStokes/ForceCurl`, which is not imported here.
* No module imports this one.

## What stays open

The statements of the first part are about functions that the construction uses. They do not
exclude a blowup with a real-analytic force. The statements about the force use only its compact
support and the fact that it is not zero: they say that analyticity fails at some point, not
where, and they say nothing about a force without compact support. The three statements on the
cutoffs do not say that the sums or the fields built with them are not real-analytic.
-/

noncomputable section

open Set Filter Topology

namespace NavierStokes.Experiments.NotAnalytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The identity theorem at a point -/

/-- **Zeros and non-zeros near a point exclude analyticity.** A function of one real variable
that vanishes at points arbitrarily close to `x₀`, other than `x₀`, and is not zero at points
arbitrarily close to `x₀` is not real-analytic at `x₀`.

Why it matters: it is the criterion behind the statements on the cut functions: at an end of
its support a cut function has zeros and non-zeros arbitrarily close.
Proof idea: a function that is real-analytic at `x₀` vanishes near `x₀` or has no zero in a
punctured neighbourhood of `x₀` (the isolated-zeros theorem). Each case contradicts one
hypothesis. -/
theorem not_analyticAt_of_frequently {f : ℝ → E} {x₀ : ℝ}
    (hz : ∃ᶠ x in 𝓝[≠] x₀, f x = 0) (hn : ∃ᶠ x in 𝓝[≠] x₀, f x ≠ 0) :
    ¬ AnalyticAt ℝ f x₀ := by
  intro ha
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hn ((h.filter_mono nhdsWithin_le_nhds).mono fun x hx ↦ not_not.2 hx)
  · exact hz h

/-- A function that vanishes on a left neighbourhood of `x₀` and has no zero on a right
neighbourhood of `x₀` is not real-analytic at `x₀`.

Why it matters: this is the form for a function that leaves zero at `x₀`, such as the flat edge
at `0`.
Proof idea: `not_analyticAt_of_frequently`; a property that holds on a one-sided neighbourhood
of `x₀` holds at points arbitrarily close to `x₀`. -/
theorem not_analyticAt_of_zero_left {f : ℝ → E} {x₀ : ℝ} (hz : ∀ᶠ x in 𝓝[<] x₀, f x = 0)
    (hn : ∀ᶠ x in 𝓝[>] x₀, f x ≠ 0) : ¬ AnalyticAt ℝ f x₀ :=
  not_analyticAt_of_frequently
    (hz.frequently.filter_mono (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_lt hx))
    (hn.frequently.filter_mono (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx))

/-- A function that vanishes on a right neighbourhood of `x₀` and has no zero on a left
neighbourhood of `x₀` is not real-analytic at `x₀`.

Why it matters: this is the form for a function that reaches zero at `x₀`, such as the leading
stress at the outer end of the active annulus.
Proof idea: `not_analyticAt_of_frequently`, as for `not_analyticAt_of_zero_left`. -/
theorem not_analyticAt_of_zero_right {f : ℝ → E} {x₀ : ℝ} (hz : ∀ᶠ x in 𝓝[>] x₀, f x = 0)
    (hn : ∀ᶠ x in 𝓝[<] x₀, f x ≠ 0) : ¬ AnalyticAt ℝ f x₀ :=
  not_analyticAt_of_frequently
    (hz.frequently.filter_mono (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx))
    (hn.frequently.filter_mono (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_lt hx))

/-! ## The flat edge and the smooth transition -/

/-- **The edge divided by a power is not analytic at zero.** For every real `c` and every natural
`k` the function `x ↦ FlatCutoff.edge c x / x ^ k`, which is `exp (-c / x²) / x ^ k` for `x > 0`
and `0` for `x ≤ 0`, is not real-analytic at `0`.

Why it matters: the flat edge is a building block of the cut functions of the construction (the
smooth step `σ` is a quotient of such edges), and the thought experiment asks whether these
steps can be real-analytic. This function is not, also after division by a power. The statement
is about this function only.
Proof idea: the function vanishes for `x < 0` and is positive for `x > 0`, so
`not_analyticAt_of_zero_left` applies. -/
@[answers analytic : family]
theorem edge_div_pow_not_analyticAt (c : ℝ) (k : ℕ) :
    ¬ AnalyticAt ℝ (fun x : ℝ ↦ FlatCutoff.edge c x / x ^ k) 0 :=
  not_analyticAt_of_zero_left
    (eventually_nhdsWithin_of_forall fun x hx ↦ by
      rw [FlatCutoff.edge_of_nonpos c (le_of_lt hx), zero_div])
    (eventually_nhdsWithin_of_forall fun x hx ↦
      (div_pos (FlatCutoff.edge_pos c hx) (pow_pos hx k)).ne')

/-- **The edge function is not analytic at zero.** For every real `c` the function
`FlatCutoff.edge c`, which is `exp (-c / x²)` for `x > 0` and `0` for `x ≤ 0`, is not
real-analytic at `0`. For `c > 0` it is the flat edge of the construction.

Why it matters: this is the edge itself, the function of the thought experiment.
Proof idea: the case `k = 0` of `edge_div_pow_not_analyticAt`. -/
theorem edge_not_analyticAt (c : ℝ) : ¬ AnalyticAt ℝ (FlatCutoff.edge c) 0 := by
  have h := edge_div_pow_not_analyticAt c 0
  simpa only [pow_zero, div_one] using h

/-- The smooth step `σ` of the profile, which is `0` for `x ≤ 0` and positive for `x > 0`, is not
real-analytic at `0`.

Why it matters: the profile of the construction switches with this step, so one of the
functions that the thought experiment marks is not real-analytic where it leaves zero.
Proof idea: `not_analyticAt_of_zero_left`: `σ` vanishes for `x < 0`, and for `x > 0` it is a
quotient of two positive numbers. -/
theorem sigma_not_analyticAt_zero : ¬ AnalyticAt ℝ OutgoingSchedule.sigma 0 :=
  not_analyticAt_of_zero_left
    (eventually_nhdsWithin_of_forall fun _ hx ↦ OutgoingSchedule.sigma_zero (le_of_lt hx))
    (eventually_nhdsWithin_of_forall fun x hx ↦
      (div_pos (FlatCutoff.edge_pos 1 hx) (OutgoingSchedule.sigma_denom_pos x)).ne')

/-- The smooth step `σ` of the profile, which is `1` for `x ≥ 1` and less than `1` for `x < 1`, is
not real-analytic at `1`.

Why it matters: the step fails to be real-analytic at both ends of `[0, 1]`, also where it
reaches the value one.
Proof idea: `not_analyticAt_of_zero_right` for `σ - 1`, which vanishes for `x > 1` and is
negative for `x < 1`. -/
theorem sigma_not_analyticAt_one : ¬ AnalyticAt ℝ OutgoingSchedule.sigma 1 := by
  intro ha
  have hsub : AnalyticAt ℝ (fun x : ℝ ↦ OutgoingSchedule.sigma x - 1) 1 :=
    ha.sub analyticAt_const
  refine not_analyticAt_of_zero_right ?_ ?_ hsub
  · exact eventually_nhdsWithin_of_forall fun x hx ↦ by
      rw [OutgoingSchedule.sigma_one (le_of_lt hx), sub_self]
  · exact eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hx1 : x < 1 := hx
      have h1 : 0 < FlatCutoff.edge 1 (1 - x) := FlatCutoff.edge_pos 1 (by linarith)
      have hd := OutgoingSchedule.sigma_denom_pos x
      have hlt : OutgoingSchedule.sigma x < 1 := by
        unfold OutgoingSchedule.sigma
        rw [div_lt_one hd]
        linarith
      exact (sub_neg.2 hlt).ne

/-- Mathlib's smooth transition, which is `0` for `x ≤ 0` and positive for `x > 0`, is not
real-analytic at `0`.

Why it matters: it is the same statement for a second standard smooth step, the one of
Mathlib, which the thought experiment lists.
Proof idea: `not_analyticAt_of_zero_left`: the transition vanishes for `x < 0` and is positive
for `x > 0`. -/
theorem smoothTransition_not_analyticAt : ¬ AnalyticAt ℝ Real.smoothTransition 0 :=
  not_analyticAt_of_zero_left
    (eventually_nhdsWithin_of_forall fun _ hx ↦
      Real.smoothTransition.zero_of_nonpos (le_of_lt hx))
    (eventually_nhdsWithin_of_forall fun _ hx ↦ (Real.smoothTransition.pos_of_pos hx).ne')

/-! ## The leading stress -/

section Stress

open LeadingStressWeights

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  {d : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness d)

/-- **The leading stress is not analytic at the inner end of the active annulus.** On a full
true cone, for every `η ∈ [-1, 1]`, the function `X ↦ T₀ (X, η)` is not real-analytic at
`X_a = activeLeft W`: it vanishes for `0 ≤ X ≤ X_a` and is not zero for `X_a < X < X_b`.

Why it matters: the leading stress vanishes outside the active annulus and not inside, so it is
one of the functions of the construction that are not real-analytic. This is the statement at
the inner end of the annulus.
Proof idea: `not_analyticAt_of_zero_left` with
`NavierStokes.LeadingStressWeights.stress_zero_before` to the left of `X_a` and
`NavierStokes.LeadingStressWeights.stress_ne_zero` to the right. -/
theorem stress_not_analyticAt_left (hcone : FullTrueCone v) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) :
    ¬ AnalyticAt ℝ (fun X : ℝ ↦ stress v.profiles F.data.h (X, η))
      (NominalConeAssembly.activeLeft W) := by
  have ha := NominalConeAssembly.activeLeft_pos W
  have hab := activeLeft_lt_activeRight (W := W)
  refine not_analyticAt_of_zero_left ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT ha] with X hX
    exact stress_zero_before v (p := (X, η)) hX.1.le hX.2.le hη
  · filter_upwards [Ioo_mem_nhdsGT hab] with X hX
    exact stress_ne_zero v hcone (p := (X, η)) hX.1 hX.2 hη

/-- **The leading stress is not analytic at the outer end of the active annulus.** On a full
true cone, for every `η ∈ [-1, 1]`, the function `X ↦ T₀ (X, η)` is not real-analytic at
`X_b = activeRight W`: it vanishes for `X ≥ X_b` and is not zero for `X_a < X < X_b`.

Why it matters: the same at the end of the active annulus, so the leading stress is
real-analytic at neither end.
Proof idea: `not_analyticAt_of_zero_right` with
`NavierStokes.LeadingStressWeights.stress_zero_after` to the right of `X_b` and
`NavierStokes.LeadingStressWeights.stress_ne_zero` to the left. -/
theorem stress_not_analyticAt_right (hcone : FullTrueCone v) {η : ℝ}
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    ¬ AnalyticAt ℝ (fun X : ℝ ↦ stress v.profiles F.data.h (X, η))
      (NominalConeAssembly.activeRight W) := by
  have hab := activeLeft_lt_activeRight (W := W)
  refine not_analyticAt_of_zero_right ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with X hX
    exact stress_zero_after v (p := (X, η)) (le_of_lt hX) hη
  · filter_upwards [Ioo_mem_nhdsLT hab] with X hX
    exact stress_ne_zero v hcone (p := (X, η)) hX.1 hX.2 hη

end Stress

open CorrectionInitialization in
/-- **The leading stress of the selected construction.** For every `η ∈ [-1, 1]` the leading
stress `X ↦ T₀ (X, η)` of the profile of the selected construction is real-analytic at neither
end of its active annulus.

Why it matters: the hypothesis "full true cone" of the two statements above holds for the
profile that the proof of Theorem 1.1 selects, so they are statements about the construction.
Proof idea: `stress_not_analyticAt_left` and `stress_not_analyticAt_right` for the selected
profile, whose cone is a full true cone. -/
@[answers analytic : construction]
theorem selected_stress_not_analyticAt {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) :
    ¬ AnalyticAt ℝ (fun X : ℝ ↦ LeadingStressWeights.stress SelectedPrimary.modulation.profiles
        SelectedPrimary.h (X, η)) (NominalConeAssembly.activeLeft SelectedPrimary.nominal) ∧
      ¬ AnalyticAt ℝ (fun X : ℝ ↦ LeadingStressWeights.stress
        SelectedPrimary.modulation.profiles SelectedPrimary.h (X, η))
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) :=
  ⟨stress_not_analyticAt_left SelectedPrimary.modulation SelectedPrimary.profile.fullTrueCone hη,
    stress_not_analyticAt_right SelectedPrimary.modulation SelectedPrimary.profile.fullTrueCone hη⟩

/-! ## Compact support -/

section CompactSupport

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A real-analytic function that vanishes near a point is zero.** Let `g` be a function on a
real normed space that is real-analytic at every point. If `g` vanishes on a neighbourhood of
one point, then `g = 0`.

Why it matters: it is the identity theorem in the form that the statements on compact support
and on the cutoffs use.
Proof idea: the space is connected, and the identity theorem of Mathlib applies. -/
theorem eq_zero_of_eventually_eq_zero {g : G → E} (ha : AnalyticOnNhd ℝ g univ) {x : G}
    (hz : ∀ᶠ z in 𝓝 x, g z = 0) : g = 0 :=
  funext fun y ↦ ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ x) hz (mem_univ y)

/-- **Zero near one point and not zero at another exclude analyticity.** A function on a real
normed space that vanishes on a neighbourhood of a point `x` and is not zero at a point `y` fails
to be real-analytic at some point of the space. The statement does not say at which point.

Why it matters: this is the form that applies to a cutoff: it is zero near one point and one at
another.
Proof idea: the contrapositive of `eq_zero_of_eventually_eq_zero`. -/
theorem not_analyticOnNhd_of_eventually_eq_zero {g : G → E} {x y : G}
    (hz : ∀ᶠ z in 𝓝 x, g z = 0) (hy : g y ≠ 0) : ¬ AnalyticOnNhd ℝ g univ :=
  fun ha ↦ hy (congrFun (eq_zero_of_eventually_eq_zero ha hz) y)

/-- **A real-analytic function with compact support is zero.** Let `g` be a function on a
nontrivial real normed space that is real-analytic at every point and has compact support. Then
`g = 0`.

Why it matters: a force of compact support, as Theorem 1.1 asks, is real-analytic only if it is
zero. So a real-analytic force must give up the compact support, which is the step "hence
without compact support" of the thought experiment.
Proof idea: a nontrivial real normed space is not compact, so this is
`NavierStokes.AnalyticForce.eq_zero_of_analyticOnNhd_of_hasCompactSupport` at every point. -/
@[answers analytic : lemma]
theorem eq_zero_of_hasCompactSupport [Nontrivial G] {g : G → E} (hg : HasCompactSupport g)
    (ha : AnalyticOnNhd ℝ g univ) : g = 0 :=
  funext fun x ↦ AnalyticForce.eq_zero_of_analyticOnNhd_of_hasCompactSupport ha hg x

/-! ### Three cutoffs of the construction

The thought experiment marks the steps that sum with cutoffs, cut the pulses in their slots and
use a squared partition. The three statements below are about these cutoff functions. They do
not say that the sums or the fields built with them are not real-analytic. -/

/-- **The cutoff factor of the sums over the orders and over the stages is not real-analytic.**
For every scale `a ≠ 0` the function `q ↦ χ(a q)`, with `χ` the cutoff `SmoothCutoffs.cutoff`,
fails to be real-analytic at some point of the line: it is one near `q = 0` and zero near
`q = 2 / a`. The base flow (`NavierStokes/Base/Slow/Base/Borel.lean`) and the sum of the stages
(`SolenoidalDiagonal.cutStage`, `potentialSum`) multiply their terms by these factors.

Why it matters: the base flow and the sum of the stages multiply their terms by these factors,
and none of the factors is real-analytic on the whole line. The statement is about the factor,
not about the sums.
Proof idea: the factor vanishes near `q = 2 / a` and equals one at `q = 0`, so
`not_analyticOnNhd_of_eventually_eq_zero` applies. -/
@[answers analytic : family]
theorem scaledCutoff_not_analyticOnNhd {a : ℝ} (ha : a ≠ 0) :
    ¬ AnalyticOnNhd ℝ (SmoothCutoffs.scaledCutoff a) univ := by
  have h2 : a * (2 / a) = 2 := by field_simp
  refine not_analyticOnNhd_of_eventually_eq_zero (x := 2 / a) (y := 0)
    (SmoothCutoffs.scaledCutoff_eventually_zero (by rw [h2]; norm_num)) ?_
  rw [(SmoothCutoffs.scaledCutoff_eventually_one_at_zero a).self_of_nhds]
  exact one_ne_zero

/-- **The cutoff of a pulse in its slot is not real-analytic.** For every slot length `L > 0`
the cutoff `GaussianTailFlat.slotCutoff L`, which is one for `|v - L/2| ≤ L/5` and zero for
`|v - L/2| ≥ L/3`, fails to be real-analytic at some point of the line.

Why it matters: each pulse of the construction is cut in its slot with this function, the
second kind of cutoff that the thought experiment marks.
Proof idea: the cutoff vanishes near `v = L` and equals one at `v = L / 2`, so
`not_analyticOnNhd_of_eventually_eq_zero` applies. -/
theorem slotCutoff_not_analyticOnNhd {L : ℝ} (hL : 0 < L) :
    ¬ AnalyticOnNhd ℝ (GaussianTailFlat.slotCutoff L) univ := by
  refine not_analyticOnNhd_of_eventually_eq_zero (x := L) (y := L / 2) ?_ ?_
  · filter_upwards [lt_mem_nhds (show 5 * L / 6 < L by linarith)] with v hv
    exact GaussianTailFlat.slotCutoff_zero hL (by rw [abs_of_pos (by linarith)]; linarith)
  · rw [GaussianTailFlat.slotCutoff_one hL (by rw [sub_self, abs_zero]; linarith)]
    exact one_ne_zero

/-- **The masks of the squared partition are not real-analytic.** For every integer `n` the
dyadic mask `SquaredPartition.dyadicMask n`, whose support is the interval `(Q / 2, 2 Q)` with
`Q = SquaredPartition.integerQ n = 2 ^ (-n)`, fails to be real-analytic at some point of the
line: it is not zero at `Q` and it vanishes near `3 Q`.

Why it matters: the squared partition in the scale is the third kind of cutoff that the thought
experiment marks.
Proof idea: `not_analyticOnNhd_of_eventually_eq_zero` with the support `(Q / 2, 2 Q)` of the
mask (`NavierStokes.SquaredPartition.dyadicMask_support`). -/
theorem dyadicMask_not_analyticOnNhd (n : ℤ) :
    ¬ AnalyticOnNhd ℝ (SquaredPartition.dyadicMask n) univ := by
  have hQ : 0 < SquaredPartition.integerQ n := by
    unfold SquaredPartition.integerQ
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hs := SquaredPartition.dyadicMask_support n
  refine not_analyticOnNhd_of_eventually_eq_zero (x := 3 * SquaredPartition.integerQ n)
    (y := SquaredPartition.integerQ n) ?_ ?_
  · filter_upwards [lt_mem_nhds (show 2 * SquaredPartition.integerQ n <
      3 * SquaredPartition.integerQ n by linarith)] with v hv
    exact Function.notMem_support.1 (by rw [hs]; exact fun h ↦ lt_irrefl _ (h.2.trans hv))
  · exact Function.mem_support.1 (by rw [hs]; exact ⟨by linarith, by linarith⟩)

open NavierStokesR3 NavierStokesR3.ProblemStatement

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}

/-- **The force of a flow of Theorem 1.1 is not real-analytic in space.** For every flow with the
properties of Theorem 1.1 at a viscosity `ν ≥ 0`, with force `f`, there is a time `0 < t < 1` at
which the function `x ↦ f (t, x)` fails to be real-analytic at some point of `ℝ³`. It has compact
support, and it is not zero at a time at which the force does work on the flow
(`ProblemStatement.CandidateProperties.exists_inner_pos`). The statement does not say at which
point analyticity fails.

Why it matters: no flow with the properties of Theorem 1.1 has a force that is real-analytic in
space at all times before the singular time. A blowup with a real-analytic force must leave
the class of Theorem 1.1, because that class asks for compact support.
Proof idea: at the time of a point at which the force pushes the flow, `⟨u, f⟩ > 0`, its slice
in space is not zero. The slice has compact support, so by `eq_zero_of_hasCompactSupport` it is
not real-analytic at every point. -/
@[answers analytic : all]
theorem exists_force_slice_not_analyticOnNhd (hν : 0 ≤ ν) (hc : CandidateProperties ν u p f K) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ¬ AnalyticOnNhd ℝ (fun x : Space ↦ f (t, x)) univ := by
  obtain ⟨t, ht, x, hpos⟩ := hc.exists_inner_pos hν
  refine ⟨t, ht, fun ha ↦ ?_⟩
  have hcs : HasCompactSupport fun x : Space ↦ f (t, x) :=
    HasCompactSupport.intro (hc.force_support.1.image continuous_snd) fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ⟨(t, y), hmem, rfl⟩
  rw [congrFun (eq_zero_of_hasCompactSupport hcs ha) x, Pi.zero_apply, inner_zero_right] at hpos
  exact lt_irrefl _ hpos

/-- **The force of a flow of Theorem 1.1 is not real-analytic in time and space.** For every
flow with the properties of Theorem 1.1 at a viscosity `ν ≥ 0`, the force `f` fails to be
real-analytic at some point of space-time: it has compact support and is not zero.

Why it matters: the same for the force as a function of time and space together. The point at
which analyticity fails is not located; at the singular point the modules named under
Relations say more.
Proof idea: `eq_zero_of_hasCompactSupport` on space-time, and the force is not zero at a point
at which it pushes the flow. -/
theorem force_not_analyticOnNhd (hν : 0 ≤ ν) (hc : CandidateProperties ν u p f K) :
    ¬ AnalyticOnNhd ℝ f univ := fun ha ↦ by
  obtain ⟨t, -, x, hpos⟩ := hc.exists_inner_pos hν
  rw [congrFun (eq_zero_of_hasCompactSupport hc.force_support.1 ha) (t, x), Pi.zero_apply,
    inner_zero_right] at hpos
  exact lt_irrefl _ hpos

end CompactSupport

end NavierStokes.Experiments.NotAnalytic
