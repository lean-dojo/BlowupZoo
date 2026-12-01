/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness
public import NavierStokes.Nonuniqueness.Exact.Leray.TerminalRegularity
public import NavierStokes.Nonuniqueness.Statement.Distinct
public import NavierStokes.Nonuniqueness.Statement.Suitable
public import NavierStokes.Nonuniqueness.LerayHopfFamily
public import PDE.Fluid.NavierStokes.ClassicalEnergy.LerayHopf

/-!
# Theorem 1 for every localization and every sequence of corrections

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, "Conclusion of the
proof", pp. 19-20:

> Thus, we obtain infinitely many distinct suitable Leray–Hopf solutions with the same initial
> data `u_loc`.

## Motivation

Level 8 proves Theorem 1 for one family: the explicit cutoff of PDEAtlas and the fixed points of
its chosen dichotomy with data on one eigenvector. The proof of the paper has two free choices,
the decomposition `u_in = u_loc + w` and the data `U_j⁰` in all unstable subspaces. Which
properties of the cutoff and of the correction `U_cor` does the conclusion of the proof use?

## The idea

Two notions carry the whole conclusion. A localization `L` of the far field is a decomposition
`‖x‖⁻¹ A = u_loc + w` with a datum `u_loc` of compact support that is divergence free in
distributions, and a smooth remainder `w`. A correction `U_cor` of `L` is a continuous path in
vector `H³` that on `τ ≤ 0` is bounded and divergence free and solves (2.27) in free forward
mild form. For such a pair the velocity

`u(t, x) = t^{-1/2} (Ũ + U_cut + U_cor)(log t, x/√t)` for `t > 0`, `u(t, ·) = u_loc` for `t ≤ 0`,

is a classical solution on `(0, 1) × ℝ³` in the energy class, with the datum `u_loc` as its
`L²` trace at `t = 0` (the staged modules of PDEAtlas). So it is a suitable Leray–Hopf solution.
It is smooth on `(0, 1] × ℝ³` and lies in `L^s([0, 1]; L^q)` for `q ≥ 2`, `3/q + 2/s > 1`. Two
corrections with different values at `τ = 0` give velocities that differ at `t = 1`, so they
differ on a set of positive measure.

## Main results

All for **all** unstable profiles `D` of PDEAtlas and **all** localizations `L` of the far
field of `D`.

* `exists_solution_of_isCorrection` (**all** corrections): the solution object of PDEAtlas with
  the datum `L.datum`, the velocity `L.physicalVelocity U_cor`, the pressure
  `L.physicalPressure U_cor` and horizon one.
* `isSuitableLerayHopf_of_isCorrection` (**all** corrections): the velocity is a suitable
  Leray–Hopf solution on `ℝ³ × [0, 1)` in the sense of level 8 (Definition 1 and Remark 1), with
  the datum `L.datum`.
* `not_ae_eq_of_isCorrection` (**all** pairs of corrections with different values at `τ = 0`):
  the two velocities differ on a set of positive measure of `[0, 1] × ℝ³`.
* `eLpNorm_eLpNorm_velocitySlice_lt_top_of_bounded` (**all** bounded continuous paths, all
  finite `q ≥ 2`, `s ≥ 1` with `3/q + 2/s > 1`): the mixed norm of Theorem 1 is finite.
* `lerayHopfFamily_of_isCorrection` (**all** sequences of corrections with pairwise different values
  at `τ = 0`): level 8's `LerayHopfFamily` for the datum `L.datum` and the velocities of the
  sequence.

## Relations

Uses the staged `physical_classical`, `physical_classicalEnergyClass`, `physical_trace`,
`physical_memLp_LsLq`, `eq_of_velocitySlice_physicalVelocity_one_ae_eq` and
`contDiffOn_physicalVelocity_Ioc` for a localization and a correction, PDEAtlas's
`suitableLerayHopf_of_classical`, and level 8's `LerayHopfFamily`, `IsSuitableLerayHopf`,
`Statement.isSolution`, `LerayHopf.IsSolution.isLerayHopf`, `Statement.isSuitable` and
`Statement.velocityL2Slice_one_eq_of_ae_eq`. The solutions of the existing route
(`Exact.Leray.ExistingRoute`) are the case of the explicit localization and the ancient corrections
of PDEAtlas. The solutions of the fixed points of all unstable modes with the cutoff of the
paper (`Exact.Leray.Family`) are another case.

## What stays open

The last sentence of Theorem 1, "They just miss the Prodi–Serrin condition", is not in this
file. For every path `U_cor` that tends to zero in `H³` as `τ → -∞` the mixed norms of (1.3)
are infinite (`not_isProdiSerrin_of_tendsto`, `Exact.Leray.ProdiSerrin`). The fixed points of
(2.30) and the ancient corrections are such paths (`IsLocalization.not_isProdiSerrin_velocity`,
`not_isProdiSerrin_physicalVelocity`). A correction is only asked to be bounded on `τ ≤ 0`: for
a correction that does not tend to zero the computation does not apply. The uniqueness theorem
of Prodi and Serrin is not used in this file. It is `Exact.prodiSerrinUniqueness`
(`Exact/Uniqueness/ProdiSerrin.lean`), and with it no solution of a sequence with `LerayHopfFamily`
satisfies (1.3) on `[0, 1)` (`Exact.not_isProdiSerrin_of_lerayHopfFamily`), so no solution of a
sequence of `lerayHopfFamily_of_isCorrection`.

The clause of `LerayHopfFamily` on the mixed norms has real exponents. The end points `q = ∞` (then
`s < 2`) and `s = ∞` (then `q < 3`) are proved for every localization and every bounded
continuous path in the staged `UnstableProfile.Localization.eLpNorm_eLpNorm_velocitySlice_lt_top`.
The clauses that level 8's statement file has beyond `LerayHopfFamily` (the initial value, the
exponents of the datum below one, the infinite exponents) are not assembled into one statement
for these solutions.
-/

@[expose] public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common SobolevSpace.GraphSpace
open scoped ENNReal

open NavierStokes.Nonuniqueness.UnstableProfile

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {D : Nonuniqueness.UnstableProfile} (L : D.Localization)

/-- **The solution object of a localization and a correction.** There is a suitable Leray–Hopf
solution in the sense of PDEAtlas with the datum `L.datum`, horizon one, the velocity
`L.physicalVelocity U_cor` and the pressure `L.physicalPressure U_cor`: the velocity and the
pressure are a classical solution on `(0, 1) × ℝ³` in the energy class, with the `L²` trace
`L.datum` at `t = 0`. -/
theorem exists_solution_of_isCorrection {Uc : ℝ → VectorH 3 3} (hUc : L.IsCorrection Uc) :
    ∃ sol : SuitableLerayHopfSolution (unforcedProblem L.datum L.divergenceFree_datum),
      sol.u = L.physicalVelocity Uc ∧ sol.p = L.physicalPressure Uc ∧ (sol.T : ℝ) = 1 := by
  have h := Localization.physical_classical hUc L.divergenceFree_datum
  exact suitableLerayHopf_of_classical L.divergenceFree_datum _ _ 1
    (fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩) (fun z hz ↦ (h z hz).2.2.2)
    (fun z hz ↦ (h z hz).2.2.1) (Localization.physical_classicalEnergyClass hUc)
    (fun x ↦ L.physicalVelocity_timeSpaceCons_of_nonpos Uc le_rfl x)
    (Localization.physical_trace hUc.bounded)

/-- **The velocity of a localization and a correction is a suitable Leray–Hopf solution**
(Theorem 1, Definition 1 and Remark 1) on `ℝ³ × [0, 1)` in the sense of level 8, with the
initial datum `L.datum`. -/
theorem isSuitableLerayHopf_of_isCorrection {Uc : ℝ → VectorH 3 3} (hUc : L.IsCorrection Uc) :
    IsSuitableLerayHopf 1 L.datum (fun t x ↦ L.physicalVelocity Uc (timeSpaceCons t x)) := by
  have h := Localization.physical_classical hUc L.divergenceFree_datum
  obtain ⟨sol, hu, hp, hT⟩ := exists_solution_of_isCorrection L hUc
  have hreg (z) (hz : z ∈ finiteTimeDomain 3 1) :
      ContDiffAt ℝ (⊤ : ℕ∞) sol.u z ∧ ContDiffAt ℝ (⊤ : ℕ∞) sol.p z := by
    rw [hu, hp]
    exact ⟨(h z hz).1, (h z hz).2.1⟩
  have hvel : Statement.velocity sol = fun t x ↦ L.physicalVelocity Uc (timeSpaceCons t x) := by
    funext t x
    rw [Statement.velocity, hu]
  rw [← hvel]
  exact ⟨Statement.gradient sol, Statement.pressure sol,
    (Statement.isSolution (fun z hz ↦ (hreg z hz).1) hT).isLerayHopf one_pos
      (L.memLp_datum (by norm_num))
      (Statement.isDivergenceFree_of_distributionallyDivergenceFree L.divergenceFree_datum),
    Statement.isSuitable (fun z hz ↦ (hreg z hz).1) (fun z hz ↦ (hreg z hz).2) hT⟩

/-- **Two corrections with different values at `τ = 0` give distinct solutions** ("infinitely
many distinct", Theorem 1; "distinguished by their projections at `τ = 0`, i.e., `t = 1`",
p. 19). The two velocities differ on a set of positive measure of `[0, 1] × ℝ³`: two Leray–Hopf
solutions that agree almost everywhere have the same `L²` slice at time one, and the slice at
time one is `Ũ + U_cut(0) + U_cor(0)`. -/
theorem not_ae_eq_of_isCorrection {Uc Uc' : ℝ → VectorH 3 3} (hUc : L.IsCorrection Uc)
    (hUc' : L.IsCorrection Uc') (hne : Uc 0 ≠ Uc' 0) :
    ¬uncurry (fun t x ↦ L.physicalVelocity Uc (timeSpaceCons t x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)))]
      uncurry (fun t x ↦ L.physicalVelocity Uc' (timeSpaceCons t x)) := by
  intro hae
  obtain ⟨sol, hu, -, hT⟩ := exists_solution_of_isCorrection L hUc
  obtain ⟨sol', hu', -, hT'⟩ := exists_solution_of_isCorrection L hUc'
  have hslab : (volume : Measure (ℝ × ℝ^3)).restrict (Icc 0 1 ×ˢ univ) =
      volume.restrict (Ioo 0 1 ×ˢ univ) :=
    Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm .rfl)
  have hvel : Statement.velocity sol = fun t x ↦ L.physicalVelocity Uc (timeSpaceCons t x) := by
    funext t x
    rw [Statement.velocity, hu]
  have hvel' : Statement.velocity sol' =
      fun t x ↦ L.physicalVelocity Uc' (timeSpaceCons t x) := by
    funext t x
    rw [Statement.velocity, hu']
  rw [hslab, ← hvel, ← hvel'] at hae
  have h1 := Statement.velocityL2Slice_one_eq_of_ae_eq hT hT' hae
  have hslice : (sol.toPressureRepresentativeLerayHopfSolution.toLerayHopfSolution.toWeakSolution
      |>.velocityL2Slice 1 : ℝ^3 → ℝ^3) =ᵐ[volume] velocitySlice (L.physicalVelocity Uc) 1 := by
    rw [← hu]
    exact WeakSolution.velocityL2Slice_apply_ae _
      (show (1 : ℝ) ∈ Icc 0 (sol.T : ℝ) by rw [hT]; exact right_mem_Icc.mpr zero_le_one)
  have hslice' : (sol'.toPressureRepresentativeLerayHopfSolution.toLerayHopfSolution.toWeakSolution
      |>.velocityL2Slice 1 : ℝ^3 → ℝ^3) =ᵐ[volume] velocitySlice (L.physicalVelocity Uc') 1 := by
    rw [← hu']
    exact WeakSolution.velocityL2Slice_apply_ae _
      (show (1 : ℝ) ∈ Icc 0 (sol'.T : ℝ) by rw [hT']; exact right_mem_Icc.mpr zero_le_one)
  rw [h1] at hslice
  exact hne (Localization.eq_of_velocitySlice_physicalVelocity_one_ae_eq
      (hslice.symm.trans hslice'))

/-- **"The solutions are `L^s([0, 1]; L^q(ℝ³))`, for any `q ⩾ 2`, `3/q + 2/s > 1`"** (Theorem 1),
for every localization and every bounded continuous path: for finite `q ≥ 2` and `s ≥ 1` with
`3/q + 2/s > 1` the norm of `t ↦ ‖u(t)‖_{L^q}` in `L^s([0, 1])` is finite. On `(0, 1]` each slice
is in `L^q`, and its norm is at most `A t^{3/(2q) - 1/2} + B t^{3/(2q) - 3/(2p)}` for a suitable
`p < 3` (`physical_memLp_LsLq`). It is the case of real exponents of the staged
`UnstableProfile.Localization.eLpNorm_eLpNorm_velocitySlice_lt_top`, on `[0, 1]` in place of
`(0, 1]`. It is proved here from `physical_memLp_LsLq`, not from that theorem. -/
theorem eLpNorm_eLpNorm_velocitySlice_lt_top_of_bounded {Uc : ℝ → VectorH 3 3}
    (hUb : ∃ M, ∀ τ ≤ 0, ‖Uc τ‖ ≤ M) (hUcont : Continuous Uc) {q s : ℝ} (hq : 2 ≤ q)
    (hs : 1 ≤ s) (hqs : 1 < 3 / q + 2 / s) :
    eLpNorm (fun t ↦ eLpNorm (fun x ↦ L.physicalVelocity Uc (timeSpaceCons t x))
      (ENNReal.ofReal q) volume) (ENNReal.ofReal s) (volume.restrict (Icc 0 1)) < ⊤ := by
  obtain ⟨hmem, hint⟩ := L.physical_memLp_LsLq Uc hUb hUcont hq hs hqs
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  -- on `(0, 1]` the norm of the slice is finite, so it is the extended value of its real part
  have hae : (fun t ↦ eLpNorm (fun x ↦ L.physicalVelocity Uc (timeSpaceCons t x))
      (ENNReal.ofReal q) volume) =ᵐ[volume.restrict (Ioc 0 1)] fun t ↦ ENNReal.ofReal
        (eLpNorm (velocitySlice (L.physicalVelocity Uc) t) (ENNReal.ofReal q) volume).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (ENNReal.ofReal_toReal (hmem t ht).eLpNorm_ne_top).symm
  refine lt_of_eq_of_lt (eLpNorm_congr_eNorm_ae
    ((ENNReal.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable).congr
      hae.symm) hint.aestronglyMeasurable ?_) hint.eLpNorm_lt_top
  filter_upwards [hae] with t ht
  rw [eNorm_eq_self, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ht

/-- **Theorem 1 of Hou, Wang and Yang for a localization and a sequence of corrections**
(arXiv:2509.25116v3, p. 1), in level 8's reading. Let `L` be a localization of the far field of
an unstable profile, and let `U_cor 0, U_cor 1, …` be corrections of `L` with pairwise different
values at `τ = 0`. Then the datum `L.datum` and the velocities
`u n = L.physicalVelocity (U_cor n)`, in the variables `(t, x)`, satisfy every clause of level
8's `LerayHopfFamily`:

* the `u n` are pairwise distinct;
* each `u n` is a suitable Leray–Hopf solution with the datum `L.datum` and `T = 1`;
* the datum is divergence free, of compact support, smooth away from the origin and in `L^q`
  for `1 ≤ q < 3`;
* each `u n` is in `L^s([0, 1]; L^q(ℝ³))` for finite `q ≥ 2`, `s ≥ 1` with `3/q + 2/s > 1`;
* each `u n` is smooth on `(0, 1] × ℝ³`.

This is the conclusion of the proof of Theorem 1 (pp. 19-20) for every localization (a
decomposition `u_in = u_loc + w` with `u_loc` of compact support and divergence free in
distributions, and `w` smooth) and every sequence of corrections with pairwise different values
at `τ = 0`. The fixed points of (2.30) are corrections (`Exact.Leray.Family`).

Why it matters: the conclusion of the proof uses nothing else of the cutoff and of the fixed
point, so one theorem serves the route of the paper and the existing route.
Proof idea: each clause of `LerayHopfFamily` is a theorem for one correction
(`isSuitableLerayHopf_of_isCorrection`, `eLpNorm_eLpNorm_velocitySlice_lt_top_of_bounded`,
`contDiffOn_physicalVelocity_Ioc`) or for two (`not_ae_eq_of_isCorrection`), and the clauses on
the datum are fields and consequences of the localization. -/
theorem lerayHopfFamily_of_isCorrection {Uc : ℕ → ℝ → VectorH 3 3}
    (hUc : ∀ n, L.IsCorrection (Uc n)) (hinj : Injective fun n ↦ Uc n 0) :
    LerayHopfFamily L.datum (fun n t x ↦ L.physicalVelocity (Uc n) (timeSpaceCons t x)) :=
  ⟨fun m n hmn ↦ not_ae_eq_of_isCorrection L (hUc m) (hUc n) fun h ↦ hmn (hinj h),
    fun n ↦ isSuitableLerayHopf_of_isCorrection L (hUc n),
    Statement.isDivergenceFree_of_distributionallyDivergenceFree L.divergenceFree_datum,
    L.hasCompactSupport_datum,
    fun _ hx ↦ (L.contDiffAt_datum hx).contDiffWithinAt,
    fun _ _ hq ↦ L.memLp_datum (ENNReal.ofReal_lt_ofNat.mpr hq),
    fun n _ _ hq hs hqs ↦ eLpNorm_eLpNorm_velocitySlice_lt_top_of_bounded L (hUc n).bounded
      (hUc n).continuous hq hs hqs,
    fun n ↦ Localization.contDiffOn_physicalVelocity_Ioc (hUc n)⟩

end NavierStokes.Nonuniqueness.Exact
