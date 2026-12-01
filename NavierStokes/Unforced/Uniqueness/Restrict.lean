/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Basic
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# Restriction of solutions to a finite time interval, and the data that follow the orbit

If `TransferHolds` and `ProfileOrbitHolds` hold and a profile exists, every realization has a test
field `φ` and a mild solution `u` on `[0, 1)` from the embedding of `φ` that follows an orbit `w`:
`‖D(1 - t) u(t) - w(-log(1 - t))‖ ≤ C (1 - t)^κ` with `κ > 0`. This is
`Breakdown.exists_blowup_datum`, and three other lemmas restrict smooth solutions and mild solutions
to closed intervals. `Breakdown.noBoundedSmoothSolution_of_exports` and
`Breakdown.agree_of_mildRegular` in `NavierStokes.Unforced.Uniqueness.Blowup` use them.

## Motivation

The breakdown argument compares a global smooth solution with a mild solution on intervals
`[0, T]` with `T < 1`. This module restricts both kinds of solution to such intervals, and it
extracts from the transfer theorem the test field whose mild solution follows the orbit of the
profile. It serves the last step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

A global smooth solution with viscosity one whose data are divergence-free is a solution on
`[0, T]` for every `T`, and a bound of the energy for all times is a bound on `[0, T]`. A mild
solution on `[a, b)` is a mild solution on `[a, T]` for `T < b`. For the datum: a profile gives
an orbit `w` of the self-similar flow in the Hilbert space, the transfer theorem gives a mild
solution `u` on `[0, 1)` that starts in the dense set of embedded test fields and satisfies
`‖D(1 - t) u(t) - w(-log(1 - t))‖ ≤ C (1 - t)^κ`, where `D` is the dilation.

## Main results

* **all** `Breakdown.isSolutionOn_of_isSmoothSolution`: a smooth solution on `[0, ∞)` with
  viscosity one from divergence-free data is a solution on `[0, T]` for every `T`.
* **all** `Breakdown.energyBoundedOn_of_hasBoundedEnergy`: a velocity with bounded energy for
  all `t ≥ 0` has bounded energy on `[0, T]`.
* **all** `Breakdown.MildFramework.isMildOnIcc_of_isMildOn`: in every mild framework, a mild
  solution on `[a, b)` is a mild solution on `[a, T]` for `a ≤ T < b`.
* **general lemma** `Breakdown.IsSolutionOn.contDiff_velocity`,
  `Breakdown.IsSolutionOn.contDiff_pressure`: the velocity and the pressure of a solution on
  `[0, T]` are smooth in `x` at each time of `[0, T]`.
* **all** `Breakdown.exists_blowup_datum`: assume the propositions `TransferHolds` and
  `ProfileOrbitHolds` and a profile. For every realization there are a test field `φ`, a mild
  solution `u` on `[0, 1)` from the embedding of `φ`, an orbit `w` with a period and an isometry,
  and constants `C` and `κ > 0` with `‖D(1 - t) u(t) - w(-log(1 - t))‖ ≤ C (1 - t)^κ` on `[0, 1)`.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.Basic` and of the folder `Base`. Used
by `NavierStokes.Unforced.Uniqueness.Blowup`, `NavierStokes.Unforced.Uniqueness.SmoothUniqueness`,
`NavierStokes.Unforced.Uniqueness.PressureMollify` and
`NavierStokes.Unforced.Uniqueness.PressureReplace`.

## What stays open

`TransferHolds`, `ProfileOrbitHolds` and the existence of a profile are hypotheses of the last
statement. The library proves the first two (`Breakdown.transferHolds_of_dichotomy`,
`Breakdown.profileOrbit_holds`); the profile is the hypothesis of the headline theorem.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- A smooth solution on `[0, ∞)` with viscosity one from divergence-free data is a solution on
`[0, T]` for every `T`. -/
theorem isSolutionOn_of_isSmoothSolution {u₀ : Space → Space} {v : ℝ → Space → Space}
    {q : ℝ → Space → ℝ} (hv : IsSmoothSolution 1 u₀ v q) (hdiv : ∀ x, divergenceAt u₀ x = 0)
    (T : ℝ) : IsSolutionOn T v q := by
  have hsub : Icc (0 : ℝ) T ×ˢ (univ : Set Space) ⊆ Ici 0 ×ˢ univ :=
    prod_mono Icc_subset_Ici_self subset_rfl
  refine ⟨hv.smooth_velocity.mono hsub, hv.smooth_pressure.mono hsub, ?_, ?_⟩
  · intro t ht x
    have h := hv.momentum t ht.1 x
    rwa [one_smul] at h
  · intro t ht x
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      have hfun : v 0 = u₀ := funext hv.initial
      rw [hfun]
      exact hdiv x
    · exact hv.incompressible t hpos x

/-- A velocity with bounded energy for all `t ≥ 0` has bounded energy on `[0, T]`. -/
theorem energyBoundedOn_of_hasBoundedEnergy {v : ℝ → Space → Space} (h : HasBoundedEnergy v)
    (T : ℝ) : EnergyBoundedOn T v := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun t ht => hC t ht.1⟩

/-- In every mild framework, a mild solution on `[a, b)` is a mild solution on `[a, T]` for
`a ≤ T < b`. -/
theorem MildFramework.isMildOnIcc_of_isMildOn {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (F : MildFramework X) {u : ℝ → X} {a b T : ℝ}
    (h : F.IsMildOn u a b) (_haT : a ≤ T) (hTb : T < b) : F.IsMildOnIcc u a T := by
  have hsub : Icc a T ⊆ Ico a b := Icc_subset_Ico_right hTb
  exact ⟨h.1.mono hsub, fun t ht => h.2 t (hsub ht)⟩

theorem IsSolutionOn.contDiff_velocity {T : ℝ} {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (h : IsSolutionOn T u p) {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (u t) :=
  ContDiffOn.contDiff_prodMk_right h.smooth_velocity ht

theorem IsSolutionOn.contDiff_pressure {T : ℝ} {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (h : IsSolutionOn T u p) {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (p t) :=
  ContDiffOn.contDiff_prodMk_right h.smooth_pressure ht

/-- If `TransferHolds` and `ProfileOrbitHolds` hold and a profile exists, some mild solution from a
test field follows an orbit. Every realization `Rlz` has a test field `φ`, a mild solution `u` on
`[0, 1)` with `u 0 = Rlz.embed φ`, an orbit `w` for the isometry `Rlz.rot R`, and `C` and `κ > 0`
with `‖D(1 - t) u(t) - w(-log(1 - t))‖ ≤ C (1 - t)^κ` on `[0, 1)`, with `D` the dilation. The proof
takes the orbit from `ProfileOrbitHolds`, applies `TransferHolds` to it with the dense subspace
`Realization.test` and `ε = 1`, and reads `u 0` as an embedded test field with
`Realization.test_spec`. -/
theorem exists_blowup_datum (hT : TransferHolds) (hP : ProfileOrbitHolds)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X) (hW : PeriodicSimilarityProfileExists) :
    ∃ φ, IsTestField φ ∧ ∃ (u w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (C κ : ℝ),
      Rlz.F.IsMildOn u 0 1 ∧ u 0 = Rlz.embed φ ∧ Rlz.F.IsOrbit (Rlz.rot R) w P ∧ 0 < κ ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ‖Rlz.F.D (1 - t) (u t) - w (-Real.log (1 - t))‖ ≤ C * (1 - t) ^ κ := by
  obtain ⟨w, P, R, hw⟩ := hP X Rlz hW
  obtain ⟨u, hu0, -, hmild, C, κ, hκ, hbound⟩ :=
    hT X Rlz.F (Rlz.rot R) (Rlz.rot_commutes R) w P hw Rlz.test Rlz.test_dense 1 one_pos
  obtain ⟨φ, hφ, hembed⟩ := Rlz.test_spec (u 0) hu0
  exact ⟨φ, hφ, u, w, P, R, C, κ, hmild, hembed.symm, hw, hκ, hbound⟩

end Breakdown
