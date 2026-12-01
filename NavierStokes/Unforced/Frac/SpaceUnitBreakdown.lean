/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Frac.StSpaceBlowup
public import NavierStokes.Unforced.Frac.StProfile
import PDE.Analysis.Complex.Definitions

/-!
# No global smooth solution of bounded energy for unit viscosity, from the parts

## Motivation

This module carries out the contradiction of the chain on `ℝ³` for the viscosity one: the
datum of the mild solution that follows the orbit of the profile has no global smooth
solution of bounded energy. It composes six statements. It is the last step before the
scaling in the analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

From the profile take the profile `U` with unit viscosity, the framework, a test field `φ`
and a mild solution `u` on `[0, 1)` from `embedX φ` with the rate of convergence to the orbit
of `U` (with `ε = 1` and the period `1`). Suppose `(v, q)` is a global smooth solution from
`φ` with bounded energy. Fix `t < 1` and put `T = (t + 1)/2 < 1`. On `[0, T]` the mild
solution is the velocity of a smooth solution `W` from `φ` with bounded energy, velocity and
gradient (regularity statement). The restriction of `v` to `[0, T]` is a solution of bounded
energy with the same datum, so `W = v` on `[0, T]` (uniqueness). Hence the velocity of `u t`
is `v t` almost everywhere for every `t < 1`. The function `v` is continuous on
`[0, 1] × ℝ³`. This is the situation that the orbit rate statement excludes.

## Main results

* **all** `Breakdown.fracSpaceUnitBreakdown_of`: for `1 < α < 5/4`, `FracMildBlowup`,
  `FracProfileOrbit`, `FracMildRegularStatement α`, `FracRestrictStatement`,
  `FracUniquenessStatement` and `FracOrbitRateFalseStatement α` imply
  `FracSpaceUnitBreakdownStatement α`: if a rotating profile exists, there is a smooth
  divergence-free `u₀` with compact support and `FracNoBoundedSolution α u₀`.
* **all** `Breakdown.FracSpaceUnitBreakdown.isMildOnIcc_of_isMildOn`: a mild solution on
  `[a, b)` of a scaled framework is a mild solution on `[a, T]` for `T < b`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceBlowup`,
`NavierStokes.Unforced.Frac.StSpace` and `NavierStokes.Unforced.Frac.StProfile`. The theorem
is used in `NavierStokes.Unforced.Frac.SpaceExports`
(`Breakdown.FracInternal.SpaceAssembly.unitBreakdown_of_mild`).

## What stays open

The six statements are hypotheses here; the export module supplies them. The rotating
profile is a hypothesis of the conclusion.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracSpaceUnitBreakdown

theorem isMildOnIcc_of_isMildOn {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {κ : ℝ} (F : ScaledMildFramework X κ) {u : ℝ → X} {a b T : ℝ}
    (h : F.IsMildOn u a b) (hTb : T < b) : F.IsMildOnIcc u a T := by
  have hsub : Icc a T ⊆ Ico a b := Icc_subset_Ico_right hTb
  exact ⟨h.1.mono hsub, fun t ht => h.2 t (hsub ht)⟩

end FracSpaceUnitBreakdown

theorem fracSpaceUnitBreakdown_of (α : ℝ) (hα : 1 < α) (hα2 : α < 5 / 4) (h1 : FracMildBlowup)
    (h2 : FracProfileOrbit) (h3 : FracMildRegularStatement α) (h4 : FracRestrictStatement)
    (h5 : FracUniquenessStatement) (h6 : FracOrbitRateFalseStatement α) :
    FracSpaceUnitBreakdownStatement α := by
  intro hW
  obtain ⟨a, U, P, hU, F, hG, hK, hD, hdat⟩ := h1 α hα hα2 hW
  obtain ⟨φ, u, hφ, hu0, -, hu, C, κ, hκ, hrate⟩ := hdat 1 one_pos
  have horb := h2 α hα hα2 a U P hU F hG hK hD 1 one_pos
  refine ⟨φ, hφ.1, hφ.2.1, hφ.2.2, ?_⟩
  rintro ⟨v, q, hv, C', hC'⟩
  have hcont : ContinuousOn (fun z : ℝ × Space => v z.1 z.2) (Icc 0 1 ×ˢ univ) :=
    hv.smooth_velocity.continuousOn.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)
  refine h6 F hD _ _ 1 horb u C κ hκ hrate v hcont ?_
  intro t ht
  have hT0 : (0 : ℝ) < (t + 1) / 2 := by linarith [ht.1]
  have hT1 : (t + 1) / 2 < 1 := by linarith [ht.2]
  have htT : t ∈ Icc 0 ((t + 1) / 2) := ⟨ht.1, by linarith [ht.2]⟩
  have hmild := FracSpaceUnitBreakdown.isMildOnIcc_of_isMildOn F hu hT1
  obtain ⟨W, Q, hWs, hW0, hWE, hWB, hWv⟩ := h3 F hG hK φ hφ u ((t + 1) / 2) hT0 hmild hu0
  have hvs := h4 α φ v q hv hφ.2.2 ((t + 1) / 2)
  have h0 : W 0 = v 0 := by
    rw [hW0]
    funext x
    exact (hv.initial x).symm
  have hvE : EnergyBoundedOn ((t + 1) / 2) v := ⟨C', fun s hs => hC' s hs.1⟩
  have heq := h5 α hα hα2 ((t + 1) / 2) W v Q q hWs hvs hWE hvE hWB h0
  rw [← heq t htT]
  exact hWv t htT

end Breakdown
