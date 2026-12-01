/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Restrict
public import NavierStokes.Unforced.Uniqueness.SmoothUniqueness
public import NavierStokes.Unforced.Uniqueness.LocalBlowup

/-!
# From the transfer theorem to data on `ℝ³` without a smooth solution of bounded energy

A mild solution that follows the orbit of a profile until time one excludes a smooth solution of
bounded energy from its datum, for viscosity one. `Breakdown.noBoundedSmoothSolution_of_exports`
says: if `TransferHolds` and `ProfileOrbitHolds` hold, the realization has `FieldReading` and
`MildRegular`, and a profile exists, then some test field `u₀` has `NoBoundedSmoothSolution 1 u₀`.
`Breakdown.breakdownOnSpace_of_exports` in `NavierStokes.Unforced.Uniqueness.Main` passes from it to
all viscosities, and `NavierStokes.Unforced.Weak.OrbitBreakdown` reuses
`Breakdown.agree_of_mildRegular`.

## Motivation

The transfer theorem gives a mild solution that follows the orbit of a profile until the
final time. Why can no smooth solution of bounded energy start from its initial datum?
(question `unforced`) The module proves this implication for viscosity one, for the chain
`space`.

## The idea

Let `u` be the mild solution on `[0, 1)` from a test field `φ` that the transfer theorem
gives. On every interval `[0, T]` with `T < 1` it is read as a smooth solution with bounded
energy and bounded gradient (`MildRegular`). A smooth solution `v` of bounded energy from
the same datum agrees with it on `[0, T]`, by the uniqueness of smooth solutions of bounded
energy. So `v` is the reading of `u` for all `t < 1`. But `v` is continuous up to the time
one, while `u`, rescaled, converges to an orbit that is not zero; these two facts contradict
each other.

## Main results

* **all** `Breakdown.agree_of_mildRegular`: if the realization is `MildRegular`, `u` is a
  mild solution on `[0, 1)` with `u 0 = embed φ` for a test field `φ`, and `v` is a smooth
  solution with viscosity one from `φ` with bounded energy, then `vel (u t) = v t` almost
  everywhere for every `0 ≤ t < 1`.
* **all** `Breakdown.noBoundedSmoothSolution_of_exports`: if `TransferHolds` and
  `ProfileOrbitHolds` hold, the realization has `FieldReading` and `MildRegular`, and a
  profile exists, then there is a smooth, compactly supported, divergence-free `u₀` from
  which no smooth solution with viscosity one has bounded energy.

## Relations

The module uses `Breakdown.eq_of_isSolutionOn` of
`NavierStokes.Unforced.Uniqueness.SmoothUniqueness`, `Breakdown.false_of_orbit_rate` of
`NavierStokes.Unforced.Uniqueness.LocalBlowup` and `Breakdown.exists_blowup_datum` of
`NavierStokes.Unforced.Uniqueness.Restrict`. `Breakdown.breakdownOnSpace_of_exports` of
`NavierStokes.Unforced.Uniqueness.Main` passes to all viscosities, and
`NavierStokes.Unforced.Weak.OrbitBreakdown` reuses `agree_of_mildRegular`.

## What stays open

Both theorems are implications. The existence of a profile is a hypothesis
(`Breakdown.PeriodicSimilarityProfileExists`); no profile is constructed in the library.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- Before time one, a smooth solution of bounded energy agrees with the mild solution from its
datum. If the realization is `MildRegular`, `u` is a mild solution on `[0, 1)` with `u 0 = embed φ`
for a test field `φ`, and `v` is a smooth solution with viscosity one from `φ` with bounded energy,
then `vel (u t) = v t` almost everywhere for every `0 ≤ t < 1`. The proof reads `u` on
`[0, (t + 1)/2]` as a smooth solution with bounded energy and bounded gradient by `MildRegular`, and
`Breakdown.eq_of_isSolutionOn` identifies that solution with `v` there. -/
theorem agree_of_mildRegular {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {Rlz : Realization X} {vel : X →L[ℝ] Lp (α := Space) Space 6}
    (hR : MildRegular Rlz vel) {φ : Space → Space} (hφ : IsTestField φ) {u : ℝ → X}
    (hu : Rlz.F.IsMildOn u 0 1) (hu0 : u 0 = Rlz.embed φ) {v : ℝ → Space → Space}
    {q : ℝ → Space → ℝ} (hv : IsSmoothSolution 1 φ v q) (hE : HasBoundedEnergy v) :
    ∀ t ∈ Ico (0 : ℝ) 1, (vel (u t) : Space → Space) =ᵐ[volume] v t := by
  intro t ht
  have hT0 : (0 : ℝ) < (t + 1) / 2 := by linarith [ht.1]
  have hT1 : (t + 1) / 2 < 1 := by linarith [ht.2]
  have htT : t ∈ Icc 0 ((t + 1) / 2) := ⟨ht.1, by linarith [ht.2]⟩
  have hmild := Rlz.F.isMildOnIcc_of_isMildOn hu hT0.le hT1
  obtain ⟨U, P, hUs, hU0, hUE, hUB, hUv⟩ := hR φ hφ u ((t + 1) / 2) hT0 hmild hu0
  have hvs := isSolutionOn_of_isSmoothSolution hv hφ.2.2 ((t + 1) / 2)
  have h0 : U 0 = v 0 := by
    rw [hU0]
    funext x
    exact (hv.initial x).symm
  have heq := eq_of_isSolutionOn hUs hvs hUE (energyBoundedOn_of_hasBoundedEnergy hE _) hUB h0
  rw [← heq t htT]
  exact hUv t htT

/-- If a profile exists, some test field starts no smooth solution of bounded energy with viscosity
one. The hypotheses are `TransferHolds`, `ProfileOrbitHolds`, a realization with `FieldReading` and
`MildRegular`, and `PeriodicSimilarityProfileExists`. The proof takes the datum `φ`, the mild
solution `u` and the orbit with its rate from `Breakdown.exists_blowup_datum`, and a smooth solution
`v` of bounded energy from `φ` would agree with `u` by `Breakdown.agree_of_mildRegular` and be
continuous up to time one, which `Breakdown.false_of_orbit_rate` excludes. -/
theorem noBoundedSmoothSolution_of_exports (hT : TransferHolds) (hP : ProfileOrbitHolds)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X) (vel : X →L[ℝ] Lp (α := Space) Space 6) (hF : FieldReading Rlz vel)
    (hR : MildRegular Rlz vel) (hW : PeriodicSimilarityProfileExists) :
    ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      (∀ x, divergenceAt u₀ x = 0) ∧ NoBoundedSmoothSolution 1 u₀ := by
  obtain ⟨φ, hφ, u, w, P, R, C, κ, hu, hu0, hw, hκ, hrate⟩ := exists_blowup_datum hT hP Rlz hW
  refine ⟨φ, hφ.1, hφ.2.1, hφ.2.2, ?_⟩
  rintro ⟨v, q, hv, hE⟩
  have hcont : ContinuousOn (fun z : ℝ × Space => v z.1 z.2) (Icc 0 1 ×ˢ univ) :=
    hv.smooth_velocity.continuousOn.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)
  exact false_of_orbit_rate hF hw hκ hrate hcont (agree_of_mildRegular hR hφ hu hu0 hv hE)

end Breakdown
