/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.AnalyticForce.Gaps
import NavierStokes.AnalyticForce.Theorem
import NavierStokes.AnalyticForce.UniformAnalytic
import NavierStokes.AnalyticForce.Uniqueness
import NavierStokes.Comparator.Solution
import NavierStokes.Relax.Moments
import Questions.NavierStokes

/-!
# How the statements of this folder relate to earlier ones

## Motivation

Several statements of this folder are general forms of statements of the older library and of
`NavierStokes.ForceCurl`. Which earlier statements are their special cases, and which follow
from the results of this folder? This module answers that with theorems, so that the relations
are checked and not only described. The theorems that it relates answer question `force` (Hou's
second question, "Where does the blowup need the force, and can the force be removed?", thought
experiment `relax`) and question `analytic` (Hou's third question, "Could this blowup be built
with a real-analytic force?", thought experiment `analytic-force`).

## The idea

Five statements of earlier results are proved again below from statements of this folder, with
the command `recovers` (`Questions.Answers`), which checks the new proof against the statement
of the earlier theorem, adds no declaration and records the link. One theorem is a clause of an
earlier result, one is a contrapositive, one passes from analyticity in space at one time to
the analytic bounds there, and one uses a virial identity. The reasons are short. A flow with the
properties of Theorem 1.1 gives a force in the sense of the class of all forces of a velocity,
so a statement for all forces in that sense contains the statement for the forces of
Theorem 1.1. A velocity whose slices have their supports in one compact set, smooth on a closed
time slab, is bounded with bounded spatial gradient and has uniformly bounded energy there. So
the comparison of this folder contains the comparison of the paper, and the statement of this
folder that the force of a blowup without support condition has no global solution contains
the second half of Theorem 1.1. The fields of the analytic blowup satisfy the three clauses of
statement (C) of the Clay problem, so they prove that statement again, with other witnesses. A
map that is real-analytic at the points of a compact set has bounds `M k! r^(-k)` for its
derivatives there, and for the slice of a field at one time these are the analytic bounds of
this folder. A map from a real normed space into a real Banach space that is real-analytic at a
point is of Gevrey class one near it, so such a map that is not of Gevrey class one near a point
is not real-analytic there. In Lean the class of the forces of a velocity is `IsForce`
(`isForce_of_candidate`), and the implication for the Gevrey class is
`gevreyAt_one_of_analyticAt`.

## Main results

* **all** `recovers NavierStokes.ForceCurl.spatialCurl_eq_of_candidate`: two forces that give
  one velocity the properties of Theorem 1.1, with two pressures and two compact sets, have the
  same spatial curl at the times `0 < t < 1`. The statement of that theorem is proved again
  from `IsForce.spatialCurl_eq`.
* **all** `recovers NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate`: for two such
  forces, if the spatial curl of one is flat at `(1, 0)`, so is the spatial curl of the other.
  The statement of that theorem is proved again from `IsForce.flatAt_spatialCurl`.
* **family** `NavierStokes.AnalyticForce.not_analyticAt_of_gaps_of_candidate`: for the schedules
  with gaps (the hypotheses of `not_analyticAt_of_gaps`) and every `ν > 0`, no force that gives
  the rescaled velocity the properties of Theorem 1.1, with any pressure and compact set, is
  real-analytic at `(1, 0)`. This is the clause on analyticity of the force of
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, from `not_analyticAt_of_gaps`.
* **all** `recovers NavierStokesR3.Reduction.eq_on_Icc`: the comparison for a reference flow
  with compact support, at every viscosity `ν > 0` and every `T > 0`. Two smooth divergence-free
  flows on `[0, T] × ℝ³` with equal residuals at viscosity `ν` and equal initial velocities have
  the same velocity if the slices of the first have their supports in one compact set and the
  second has uniformly bounded energy. The statement of that theorem (Lemma 10.5 of the paper
  after the rescaling to the viscosity `ν`) is proved again from `uniqueness_on_Icc`.
* **all** `recovers NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`: for
  `ν > 0`, the force of every flow with the properties of Theorem 1.1 has no global smooth
  solution of uniformly bounded energy from rest. The statement of that theorem is proved again
  from `no_global_solution_of_smoothBlowup`.
* **construction** `recovers NavierStokes.Comparator.navier_stokes_breakdown_R3`: for every
  `ν > 0` there are an initial velocity and a force that satisfy the two conditions of statement
  (C) of the Clay problem on the data and have no solution in its sense. The statement of that
  theorem is proved again from `breakdown_analytic` and `AnalyticBlowup.breakdown_R3`. The
  statement is existential; the witnesses of this proof are the zero datum and a force that is
  real-analytic in space at the times `0 < t < 1`.
* **general lemma** `NavierStokes.AnalyticForce.analyticBounds_singleton_of_analyticOnNhd`: a field
  on space-time with values in a real Banach space whose slice at a time `t` is real-analytic at
  the points of a compact set `B` of space has the bounds `AnalyticBounds` at the time `t` on
  `B`. From `exists_norm_iteratedFDeriv_le_of_isCompact`.
* **all** `NavierStokes.AnalyticForce.energy_tensor_of_analyticOnNhd`: for a flow with the
  properties of Theorem 1.1 and a time `0 < t < 1` at which the slice of the force is
  real-analytic on `ℝ³`: `∫ uᵢ uⱼ = (δᵢⱼ / 3) ∫ |u|²` at that time. From
  `force_eq_zero_of_analyticOnNhd` and
  `NavierStokesR3.CompactFlow.energy_tensor_of_force_eq_zero`.
* **general lemma** `NavierStokes.AnalyticForce.not_analyticAt_of_not_gevreyAt_one`: a map from a
  real normed space into a real Banach space that is not of Gevrey class one near a point is not
  real-analytic at the point. The contrapositive of `gevreyAt_one_of_analyticAt`.

## Relations

* `IsForce.spatialCurl_eq` generalizes `NavierStokes.ForceCurl.spatialCurl_eq_of_candidate`
  (the first `recovers`).
* `IsForce.flatAt_spatialCurl` generalizes
  `NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate` (the second `recovers`).
* `not_analyticAt_of_gaps` generalizes the clause `¬ AnalyticAt ℝ f' (1, 0)` of
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` from the forces with the properties of
  Theorem 1.1 to all forces in the sense of `IsForce` (`not_analyticAt_of_gaps_of_candidate`),
  and it uses that theorem for the lower bound of the curl and for the flatness of the curl.
* `uniqueness_on_Icc` generalizes `NavierStokesR3.Reduction.eq_on_Icc`, and with `ν = 1` the
  lemma `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc`, from a reference flow
  with compact support to a reference flow of uniformly bounded energy that is bounded with
  bounded spatial gradient (the third `recovers`).
* `no_global_solution_of_smoothBlowup` generalizes
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`, the second half of
  Theorem 1.1 at every `ν > 0`, from a flow with compact support to a flow of the class
  `NavierStokesR3.SmoothBlowup` from rest with a bounded spatial gradient before the singular
  time (the fourth `recovers`).
* `breakdown_analytic` with `AnalyticBlowup.breakdown_R3` implies the statement of
  `NavierStokes.Comparator.navier_stokes_breakdown_R3`, statement (C) in the form of the
  comparator (the fifth `recovers`).
* `exists_norm_iteratedFDeriv_le_of_isCompact` implies
  `analyticBounds_singleton_of_analyticOnNhd`: at one time, analyticity in space gives the
  bounds `AnalyticBounds`. With `analyticOnNhd_velocity`, `analyticOnNhd_pressure` and
  `analyticOnNhd_force` this gives the bounds of the companion fields at each single time of
  `(0, 1)`. The theorems `analyticBounds_velocity`, `analyticBounds_pressure` and
  `analyticBounds_force` add the uniformity on compact intervals of times.
* `gevreyAt_one_of_analyticAt` implies `not_analyticAt_of_not_gevreyAt_one`. With it the clauses
  "not real-analytic" of `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` follow from its
  clauses "of no Gevrey class".
* Inside the folder the relations are already proofs: `breakdown_analytic` is a corollary of
  `breakdown_analytic_core`, which is a corollary of `breakdown_companion`;
  `exists_flow_not_analyticAt` is the instance of `not_analyticAt_of_gaps`;
  `AnalyticCompanion.velocity_eq` and `AnalyticCompanion.no_global_solution` are corollaries of
  `velocity_eq_of_smoothBlowup` and `no_global_solution_of_smoothBlowup`, which rest on
  `uniqueness_on_Icc`; `localSingularity_of_analyticAt_of_refined` is a corollary of
  `localSingularity_of_analyticAt`, and `exists_Ioo_not_analyticOnNhd_of_candidate` of
  `IsForce.exists_Ioo_not_analyticOnNhd`.

No module of the folder imports this one.

## What stays open

Five `recovers` and one theorem restate earlier results, or a clause of one, on purpose; one
theorem is a contrapositive, one is a short consequence of the Cauchy bounds, and one of a
virial identity. They add no mathematics. The older theorems keep their own
proofs in their modules, which this folder does not edit. So three statements are proved twice
in the tree, once for compact support and once from the general form of this folder: the
comparison of the paper (`NavierStokes.AnalyticForce.Uniqueness`), the second half of
Theorem 1.1, and statement (C), the second time with other witnesses. Of the other
clauses of `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, the lower bound for the curl,
the flatness of the curl, the growth of the derivatives, the Gevrey classes, the residual on
backward cylinders and the exclusion of a local singularity are not consequences of this
folder: for the curl this folder has only the transfer from one force to another
(`IsForce.spatialCurl_eq`, `IsForce.flatAt_spatialCurl`). `not_analyticAt_of_gaps` uses the
first two. The clause that the curl is not real-analytic follows from the clause on its Gevrey
classes by `not_analyticAt_of_not_gevreyAt_one`.

Two links are missing. The converse of `analyticBounds_singleton_of_analyticOnNhd`, from the
bounds `AnalyticBounds` of smooth slices to analyticity in space, is not proved, so
`analyticOnNhd_force` is not derived from `analyticBounds_force`. The uniform bounds of
`analyticBounds_force` are not derived from the analyticity at each time either; each of the two
theorems has its own proof.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime VelocityField PressureField spatialDerivative
  spatialDivergence)
open NavierStokes.PeriodicUniqueness (slab)
open NavierStokesR3.ProblemStatement (CandidateProperties navierStokesResidual
  UniformFiniteEnergy)
open NavierStokes.SpatialCurl (spatialCurl)
open NavierStokes.GappedFlow (Flow)
open NavierStokesR3.ViscosityScaling (scaledVelocity)

/-! ## The curl of the force for flows of Theorem 1.1 -/

/-- **At the times `0 < t < 1` the curl of the force of Theorem 1.1 does not depend on the
pressure.** Let the forces `f` and `f'` give one velocity, with the pressures `p`, `p'` and the
compact sets `K`, `K'`, the properties of Theorem 1.1 at viscosity `ν`. Then `f'` and `f` have the
same spatial curl at every point `(t, x)` with `0 < t < 1`.

Why it matters: this is the statement of `NavierStokes.ForceCurl.spatialCurl_eq_of_candidate`,
so that statement is a case of `IsForce.spatialCurl_eq`.
Proof idea: both forces are forces of the velocity in the sense of `IsForce`. -/
recovers NavierStokes.ForceCurl.spatialCurl_eq_of_candidate :=
  have link {ν : ℝ} {u f f' : VelocityField} {p p' : PressureField}
      {K K' : Set Space} (hc : CandidateProperties ν u p f K)
      (hc' : CandidateProperties ν u p' f' K') {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) :
      spatialCurl f' (t, x) = spatialCurl f (t, x) :=
    (isForce_of_candidate hc).spatialCurl_eq (isForce_of_candidate hc') ht x
  link

/-- **The flatness of the curl of the force of Theorem 1.1 at the point `(1, 0)` does not
depend on the pressure.** Let the forces `f` and `f'` give one velocity, with two pressures and
two compact sets, the properties of Theorem 1.1 at viscosity `ν`. If the spatial curl of `f` is
flat at `(1, 0)`, so is the spatial curl of `f'`.

Why it matters: this is the statement of
`NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate`, so that statement is the case of
`IsForce.flatAt_spatialCurl` at the point `(1, 0)`.
Proof idea: both forces are forces of the velocity in the sense of `IsForce`, and the time
coordinate of `(1, 0)` lies in `[0, 1]`. -/
recovers NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate :=
  have link {ν : ℝ} {u f f' : VelocityField}
      {p p' : PressureField} {K K' : Set Space} (hc : CandidateProperties ν u p f K)
      (hc' : CandidateProperties ν u p' f' K')
      (hflat : FlatAt (spatialCurl f) ((1 : ℝ), (0 : Space))) :
      FlatAt (spatialCurl f') ((1 : ℝ), (0 : Space)) :=
    (isForce_of_candidate hc).flatAt_spatialCurl (isForce_of_candidate hc')
      ⟨zero_le_one, le_rfl⟩ hflat
  link

/-! ## Schedules with gaps -/

/-- **Schedules with gaps: no force with the properties of Theorem 1.1 is real-analytic at the
point `(1, 0)`.** For every ratio `γ > 2` there are thresholds `N J` such that for every schedule
`a` with `Flow B N0 hN a f₀`, `2 ^ (N J) ≤ a_J` and `γ a_J ≤ a_(J+1)`, every viscosity `ν > 0`,
and every pressure `p'`, force `f'` and set `K'` that give the rescaled velocity of the schedule
the properties of Theorem 1.1 at viscosity `ν`, the force `f'` is not real-analytic at `(1, 0)`
as a function of `(t, x)`.

Why it matters: this is the clause on the analyticity of the force of
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, so that clause is the case of
`not_analyticAt_of_gaps` for the forces of Theorem 1.1. The statement is for the schedules with
gaps only, not for the schedule that the proof of `NavierStokesR3.breakdown` selects.
Proof idea: a force with the properties of Theorem 1.1 is a force in the sense of `IsForce`. -/
@[answers analytic : family]
theorem not_analyticAt_of_gaps_of_candidate (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f₀ : VelocityField),
      Flow B N0 hN a f₀ → (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) →
      ∀ ν : ℝ, 0 < ν → ∀ (p' : PressureField) (f' : VelocityField) (K' : Set Space),
        CandidateProperties ν (scaledVelocity ν (StageWindow.velocity B N0 hN a)) p' f' K' →
          ¬ AnalyticAt ℝ f' ((1 : ℝ), (0 : Space)) := by
  intro γ hγ
  obtain ⟨N, h⟩ := not_analyticAt_of_gaps B N0 hN γ hγ
  exact ⟨N, fun a f₀ F hbig hgap ν hν p' f' _ hc ↦
    h a f₀ F hbig hgap ν hν p' f' (isForce_of_candidate hc)⟩

/-! ## The comparison of the paper -/

/-- **The comparison for a reference flow with compact support.** Let `ν > 0` and `T > 0`. Let
`(u, p)` and `(v, q)` be smooth on `[0, T] × ℝ³`, with divergence-free velocities, equal
residuals at viscosity `ν` for `0 < t < T`, and equal initial velocities. If the slices of `u`
at the times of `[0, T]` have their supports in one compact set and `v` has uniformly bounded
energy, then `u = v` on `[0, T] × ℝ³`.

Why it matters: this is the statement of `NavierStokesR3.Reduction.eq_on_Icc`, which is
Lemma 10.5 of the paper after the rescaling to the viscosity `ν`. So the comparison of the
paper is a case of `uniqueness_on_Icc`, which asks no support of the reference flow.
Proof idea: a smooth velocity with compact support on the closed slab is bounded (it is
continuous on the compact set `[0, T] × K` and vanishes outside), has a bounded spatial
gradient and uniformly bounded energy. -/
recovers NavierStokesR3.Reduction.eq_on_Icc :=
  have link {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) {u v : VelocityField}
      {p q : PressureField} {K : Set Space}
      (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hv : ContDiffOn ℝ ∞ v (slab 0 T))
      (hp : ContDiffOn ℝ ∞ p (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
      (hK : IsCompact K) (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x ↦ u (t, x)) ⊆ K)
      (hev : UniformFiniteEnergy (Icc (0 : ℝ) T) v)
      (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
      (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
      (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
        navierStokesResidual ν u p t x = navierStokesResidual ν v q t x)
      (hzero : ∀ x, u (0, x) = v (0, x)) :
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
    -- the speed is bounded: `u` is continuous on the compact set `[0, T] × K` and zero outside
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      (hu.continuousOn.mono fun z hz ↦ ⟨hz.1, mem_univ _⟩)
    have hBu : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u (t, x)‖ ≤ max B 0 := fun t ht x ↦ by
      by_cases hx : x ∈ K
      · exact (hB (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp t ht h), norm_zero]
        exact le_max_right _ _
    -- the spatial gradient is bounded and the energy is uniformly bounded
    obtain ⟨G, -, hG⟩ := NavierStokesR3.CompactComparisonBounds.exists_gradient_bound hT hu hK hsupp
    exact uniqueness_on_Icc hν hT hu hv hp hq
      (NavierStokesR3.CompactComparisonBounds.uniformFiniteEnergy_of_compact_slab hu hK hsupp)
      hBu hG hev hdu hdv hNS hzero
  link

/-! ## No global solution -/

/-- **No global solution for the force of a flow of Theorem 1.1.** For `ν > 0` and fields
`(u, p, f, K)` with the properties of Theorem 1.1 at viscosity `ν`, the equations with the force
`f` have no global smooth solution of uniformly bounded energy from rest.

Why it matters: this is the statement of
`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`, the second half of
Theorem 1.1 at every positive viscosity. So that statement is a case of
`no_global_solution_of_smoothBlowup`, which asks no support of the flow.
Proof idea: a flow of Theorem 1.1 is a flow of the class `NavierStokesR3.SmoothBlowup ν 1` from
rest, and its spatial gradient is bounded on `[0, S] × ℝ³` for `0 < S < 1`, because the velocity
is smooth with compact support there. -/
recovers NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution :=
  have link {ν : ℝ} {u f : VelocityField} {p : PressureField}
      {K : Set Space} (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
      ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f) := by
    refine no_global_solution_of_smoothBlowup hν
      (NavierStokesR3.blowupAt_one_iff.2 hc).smoothBlowup hc.zero_initial_velocity fun S hS ↦ ?_
    -- the gradient is bounded on `[0, S] × ℝ³`: the velocity is smooth with compact support there
    have hsub : slab 0 S ⊆ Ico (0 : ℝ) 1 ×ˢ (univ : Set Space) :=
      fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hS.2⟩, hz.2⟩
    obtain ⟨G, -, hG⟩ := NavierStokesR3.CompactComparisonBounds.exists_gradient_bound hS.1
      (hc.velocity_smooth.mono hsub) hc.support_compact
      (fun t ht ↦ hc.velocity_support t ⟨ht.1, ht.2.trans_lt hS.2⟩)
    exact ⟨G, hG⟩
  link

/-! ## Statement (C) of the Clay problem -/

/-- **Statement (C) from the analytic blowup.** For every viscosity `ν > 0` there are an initial
velocity `u₀` and a force `f`, with the space variable first, such that `u₀` satisfies the
condition on the initial velocity of the Clay statement, `f` satisfies its force condition, and
these data have no solution in its sense.

Why it matters: this is the statement of `NavierStokes.Comparator.navier_stokes_breakdown_R3`,
statement (C) in the form of the comparator. The library proves it with the zero datum and the
force with compact support of Theorem 1.1. Here the witnesses are the zero datum and the force
of `breakdown_analytic`, which is real-analytic in space at every time `0 < t < 1` and is not
asked to have compact support. The statement is existential and does not record this.
Proof idea: `breakdown_analytic` gives fields with `AnalyticBlowup ν` whose force has no global
smooth solution of uniformly bounded energy from rest, and `AnalyticBlowup.breakdown_R3` gives
the three clauses for them. -/
recovers NavierStokes.Comparator.navier_stokes_breakdown_R3 :=
  have link (ν : ℝ) (hν : 0 < ν) :
      ∃ (u₀ : Space → Space) (f : Space → ℝ → Space),
        NavierStokes.Comparator.InitialVelocityConditionDecay u₀ ∧
        NavierStokes.Comparator.ForceConditionDecay f ∧
        ¬ ∃ v q, NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn ν u₀ f v q := by
    obtain ⟨u, p, f, hb, hno⟩ := breakdown_analytic ν hν
    exact ⟨fun _ ↦ 0, NavierStokes.ComparatorBridge.toComparator f, hb.breakdown_R3 hno⟩
  link

/-! ## Analytic bounds at one time -/

/-- **Analyticity in space at one time gives the analytic bounds at that time.** Let `g` be a
field on space-time with values in a real Banach space, `t` a time and `B` a compact set of
space. If the slice `g (t, ·)` is real-analytic at every point of `B`, then `g` has the bounds
`AnalyticBounds g {t} B`: there are `M` and `r > 0` such that the derivatives in space of every
order `k` of `g` at the time `t` have norm at most `M k! r^(-k)` on `B`.

Why it matters: it relates the two forms in which this folder states analyticity in space. At
one time the bounds follow from the analyticity. What `analyticBounds_velocity`,
`analyticBounds_pressure` and `analyticBounds_force` add to `analyticOnNhd_velocity`,
`analyticOnNhd_pressure` and `analyticOnNhd_force` is one pair of constants for all times of a
compact interval inside `(0, 1)`.
Proof idea: the Cauchy bounds of an analytic map on a compact set
(`exists_norm_iteratedFDeriv_le_of_isCompact`) are the Gevrey bounds of order one. -/
@[answers analytic : lemma]
theorem analyticBounds_singleton_of_analyticOnNhd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : SpaceTime → F} {t : ℝ} {B : Set Space}
    (hB : IsCompact B) (ha : AnalyticOnNhd ℝ (fun y : Space ↦ g (t, y)) B) :
    AnalyticBounds g {t} B := by
  obtain ⟨M, r, hr, hb⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hB ha
  refine ⟨M, r, hr, fun s hs m y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hs, Real.rpow_one, mul_right_comm]
  exact hb y hy m

/-! ## An analytic slice of the force and the tensor of the velocity -/

/-- **If the force of a flow of Theorem 1.1 is analytic in space at a time, the tensor of the
velocity is isotropic at that time.** Let `(u, p, f, K)` have the properties of Theorem 1.1 at a
viscosity `ν` and let `0 < t < 1`. If the slice `f (t, ·)` is real-analytic at every point of
`ℝ³`, then `∫ uᵢ uⱼ = (δᵢⱼ / 3) ∫ |u|²` at the time `t`, for all `i` and `j`.

Why it matters: it is the Lean statement that joins the tensor virial identity
`NavierStokesR3.CompactFlow.tensor_virial` to the question on analytic forces. The conclusion is
a constraint that a time with an analytic force slice would have to meet; the folder does not
show that it fails.
Proof idea: an analytic slice of a force with compact support is zero
(`force_eq_zero_of_analyticOnNhd`), and for a force that vanishes at the time `t` the virial
identity gives the isotropy (`NavierStokesR3.CompactFlow.energy_tensor_of_force_eq_zero`). -/
@[answers analytic : all]
theorem energy_tensor_of_analyticOnNhd {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (hc : CandidateProperties ν u p f K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ha : AnalyticOnNhd ℝ (fun x : Space ↦ f (t, x)) univ) (i j : Fin 3) :
    ∫ x, u (t, x) i * u (t, x) j = if i = j then (∫ x, ‖u (t, x)‖ ^ 2) / 3 else 0 :=
  hc.compactFlow.energy_tensor_of_force_eq_zero ht (force_eq_zero_of_analyticOnNhd hc ha) i j

/-! ## Gevrey class one and analyticity -/

/-- **A map of no Gevrey class one is not real-analytic.** If a map from a real normed space
into a real Banach space is not of Gevrey class one near a point, it is not real-analytic at
the point.

Why it matters: the statements of the library that exclude every Gevrey class at the singular
point then give the exclusion of analyticity there.
Proof idea: the contrapositive of `gevreyAt_one_of_analyticAt`. -/
@[answers analytic : lemma]
theorem not_analyticAt_of_not_gevreyAt_one {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {Φ : E → G}
    {x₀ : E} (h : ¬ GevreyAt 1 Φ x₀) : ¬ AnalyticAt ℝ Φ x₀ :=
  fun ha ↦ h (gevreyAt_one_of_analyticAt ha)

end NavierStokes.AnalyticForce
