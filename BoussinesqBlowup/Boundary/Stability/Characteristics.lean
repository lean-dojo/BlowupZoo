/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SplitState

/-!
# The components of `E₄` along their characteristics

## Motivation

Do the two Taylor components `θ_xxy(0)/μ₇` and `ω_xy(0)/μ₈` of the energy `E₄` solve the
ordinary differential equations that Lemma A.2 asks for, with the dampings and the forcings of
the bootstrap? This module proves it along every admissible history (step 3 of the outline, the
energy; question `bb-steps`).

## The idea

Lemma A.2 needs every component of `E₄` in characteristic form (`SolvesAlongPaths`). This module
proves it for the two Taylor components `θ_xxy(0)/μ₇` and `ω_xy(0)/μ₈`: along an admissible history
the jets `η_xy(0)` and `ω_xy(0)` of the perturbation solve the jet equations of Part II (3.28)
(`hasDerivAt_perturbationJets`, from the jet evolution of local well-posedness), which are the
ODEs (5.79) with the dampings `3 c̄_l/2 - c̄_ω` and `2 c̄_l - c̄_ω`
(`FrozenProfile.hasDerivAt_scalarFunctional_four`,
`FrozenProfile.hasDerivAt_scalarFunctional_five`).

The two components are scalars: they do not depend on a point, so their characteristics are
constant paths and the characteristic form is an ordinary differential equation in time. They
are jets of the full perturbation `W`, not of `W₁`, so the split is not used. The jet equations
hold at the positive times of an open interval inside the life span. So the equations are stated
on `[ε, T₀]` with `ε > 0`, and the horizon `T₀` is first enlarged inside the life span.

## Main results

* `exists_gt_mem_lifeSpan`: a time of a life span `[0, T)` has a later time in it (all `T` and
  all times of the life span; an existence statement).
* `SplitHistory.solvesAlongPaths_taylor`: on `[ε, T₀]` for every `ε > 0` the scalar components of
  index `4` and `5` solve their ODEs with the dampings `FrozenProfile.componentDamping` and the
  forcings `SplitHistory.componentForcing` (all profiles with `P.Spec`, all admissible histories
  and all horizons `T₀` in their life span).

## Relations

The jet equations are `hasDerivAt_perturbationJets` (`FiniteRank/JetEvolution.lean`), and their
form as the ODEs (5.79) is `FrozenProfile.hasDerivAt_scalarFunctional_four` and
`FrozenProfile.hasDerivAt_scalarFunctional_five` (`Stability/ScalarComponents.lean`). The dampings
are `FrozenProfile.componentDamping` (`Stability/Bootstrap.lean`) and the forcings
`SplitHistory.componentForcing` (`Stability/SplitHistory.lean`). The passage from an ODE to the
characteristic form is `PDE.Hyperbolic.Transport.SolvesAlongPaths.of_hasDerivWithinAt` of
PDEAtlas.

`SplitHistory.IsSplit.solvesAlongPaths` (`Stability/ComponentCharacteristics.lean`) uses
`SplitHistory.solvesAlongPaths_taylor` for the last two of the sixteen components. The other
fourteen are treated in `Stability/TransportComponents.lean` and
`Stability/StrainComponents.lean`. No other module uses `exists_gt_mem_lifeSpan`.

## What stays open

Nothing in this module: it uses `P.Spec` and the properties of an admissible history, and no
numerical bound. The bounds of the forcings of the two ODEs are proved in
`Stability/ScalarComponents.lean` (`FrozenProfile.abs_scalarForcing_four_le`,
`FrozenProfile.abs_scalarForcing_five_le`).

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.79), Lemma A.2; *II: Rigorous
  Numerics*, arXiv:2305.05660v3, (3.28).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-- **The Taylor components along a split** (Part I (5.79)): on `[ε, T₀]` for every `ε > 0`, the
scalar components `θ_xxy(0)/μ₇` (index `4`) and `ω_xy(0)/μ₈` (index `5`) of `E₄` solve their ODEs
with the dampings and forcings of `componentDamping` and `SplitHistory.componentForcing`. They
are two of the sixteen equations that Lemma A.2 asks for
(`SplitHistory.IsSplit.solvesAlongPaths`). The history need not be split: the two jets belong to
the full perturbation. Proof: on a longer horizon `T₁ > T₀` of the life span the jets of the
perturbation satisfy the jet equations at every time of `(0, T₁)`
(`hasDerivAt_perturbationJets`). These are the two ODEs, and an ODE at every time of `[ε, T₀]` is
the characteristic form of a scalar component. -/
theorem SplitHistory.solvesAlongPaths_taylor (S : SplitHistory P D) (hP : P.Spec)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {ε : ℝ} (hε : 0 < ε) (j : Fin 6) (hj : 4 ≤ j) :
    SolvesAlongPaths (EnergyComponent.scalar j).domain (P.componentDamping D B (.scalar j))
      (S.componentForcing B (.scalar j))
      (fun p t ↦ (EnergyComponent.scalar j).value (S.remainder t) (S.perturbation t) p)
      ε S.horizon := by
  obtain ⟨T₁, hT₁, hlt⟩ := exists_gt_mem_lifeSpan hT₀
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₁
  have hjet : ∀ s ∈ Ioo 0 T₁, _ := fun s hs ↦ hasDerivAt_perturbationJets hP h.solution hT₁
    (fun t ht ↦ h.contDiff_vorticity (Icc_subset_lifeSpan hT₁ ht))
    (fun t ht ↦ h.contDiff_temperature (Icc_subset_lifeSpan hT₁ ht))
    (fun t ht ↦ h.origin t (Icc_subset_lifeSpan hT₁ (Ioo_subset_Icc_self ht)) ht.1)
    (fun t ht ↦ h.symmetric (Icc_subset_lifeSpan hT₁ ht)) hρ
    (fun t ht ↦ h.traces_eq_profile hP (Icc_subset_lifeSpan hT₁ ht)) hs
  have hmem : ∀ s ∈ Icc ε S.horizon, s ∈ Ioo 0 T₁ := fun s hs ↦
    ⟨hε.trans_le hs.1, hs.2.trans_lt hlt⟩
  have hder : ∀ s ∈ Icc ε S.horizon, HasDerivAt
      (fun τ ↦ scalarFunctional (S.remainder τ) (S.perturbation τ) j)
      (-P.scalarDamping B.strainDamping j *
          scalarFunctional (S.remainder s) (S.perturbation s) j +
        P.scalarForcing D B S.remainder S.perturbation S.finiteRankPart S.residual
          S.remainderStream S.stream (fun m ↦ deriv (D.kernel none m))
          (fun m ↦ strainAtOrigin (D.jump m).omega) s j) s := by
    intro s hs
    have hJ := hjet s (hmem s hs)
    have hj' : j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl
    · exact P.hasDerivAt_scalarFunctional_four (W₁ := S.remainder) (W := S.perturbation)
        (lbar := B.strainDamping) hJ.2.1
    · exact P.hasDerivAt_scalarFunctional_five (W₁ := S.remainder) (W := S.perturbation)
        (lbar := B.strainDamping) hJ.1
  refine SolvesAlongPaths.of_hasDerivWithinAt (fun _ _ ↦ fun s hs ↦
    (hder s hs).continuousAt.continuousWithinAt) fun _ _ s hs ↦ ?_
  exact (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt

end Boussinesq.BoundaryBlowup
