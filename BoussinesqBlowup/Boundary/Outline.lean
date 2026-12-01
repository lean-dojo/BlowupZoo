/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Statement
public import BoussinesqBlowup.Boundary.Blowup.FiniteTime
public import BoussinesqBlowup.Boundary.Interfaces.ScalarConsistency
public import BoussinesqBlowup.Boundary.Stability.RemainderTables
import Questions.BoundaryBlowup

/-!
# The boundary blowup of 2D Boussinesq, conditional on numerical bounds: the proof in outline

## Motivation

Does the blowup of the 2D Boussinesq equations in the half-plane from smooth data (Chen and Hou,
Part I, Theorem 1) follow, with every step checked, from the numerical inequalities of the paper
(question `bb-proved` of the site)? This module answers yes for the analytic part: it proves the
three propositions of `BoussinesqBlowup/Boundary/Statement.lean` and names the theorem of each
step, so that a reader can enter the proof here.

## The idea

The equations are `ω_t + u·∇ω = θ_x`, `θ_t + u·∇θ = 0` in the half-plane, with `u` the velocity
of the vorticity `ω` and no flow through the boundary. In the dynamic rescaling variables of
Part I, Section 2 a blowup is a solution that stays near a steady profile for all rescaled times.
The profile `P` is approximate: it solves the steady equations up to a small residual.

1. **Local theory.** The half-plane system is locally well posed for Hölder data, with a
   continuation criterion (`wellPosedness`, built on the half-plane theory of PDEAtlas,
   `PDE.Fluid.Boussinesq.HalfPlane`). An admissible datum with energy below `E_*` starts a
   solution of the normalized rescaled equations (`exists_admissibleHistory`).
2. **The finite-rank split.** The linearized operator around the profile is a leading part plus
   a finite-rank part. The perturbation is written `W = W₁ + Ŵ₂`, where `Ŵ₂` collects the
   finite-rank part through approximate space-time solutions of finitely many modes
   (Part I, Section 4; `IsAdmissibleHistory.exists_globalSplit`, the folder `FiniteRank`).
3. **The energy.** The energy `E₄` is the largest of sixteen weighted quantities of `W₁`:
   weighted sup norms with decaying and growing weights, weighted Hölder seminorms, and six
   scalars. Each of them solves a transport equation or an ordinary differential equation
   with a damping term and a forcing term (Part I, Section 5;
   `SplitHistory.IsSplit.solvesAlongPaths`).
4. **The bootstrap.** The velocity estimates bound the nonlocal terms by the energy, and the
   numerical bounds say that, while `E₄ < E_*`, the forcing of every component is smaller than
   its damping times `E_*` by a margin `λ E_*`. A continuity argument (Part I, Lemma A.2) then
   keeps `E₄ < E_*` for all times (`SplitHistory.IsSplit.energy_lt`). This is the step where the
   velocity estimates and the numerical bounds enter.
5. **Global existence and closeness.** The energy bound keeps the velocity gradient bounded, so
   the continuation criterion makes the solution global (`IsAdmissibleHistory.lifeSpan_eq_top`),
   and it stays within `200 E_*` of the profile (`IsAdmissibleHistory.staysNearProfile`). This is
   Theorem 4 (`finiteRankStability_of_certificates`), and Theorem 3 follows by forgetting the
   split (`nonlinearStability_of_certificates`).
6. **Blowup.** There are smooth, compactly supported data with energy below `E_*`
   (`exists_smooth_data`). Their rescaled solution is global, the vorticity rate stays negative
   (`c̄_ω + 100 E_* < 0`, a field of the scalar inequalities) and the profile vorticity exceeds
   `200 E_*` at a point (`NumericalBounds.profilePoint`), so in physical time the solution exists
   only up to a finite time `T` and its vorticity is unbounded as `t → T⁻`
   (`finiteTimeBlowup_of_rescaled`, `finiteTimeBlowup_of_certificates`).

## Main results

* `stabilityFromBounds`: Part I, Theorem 3 for all profiles, data and budgets with the hypotheses.
* `finiteRankStabilityFromBounds`: Part I, Theorem 4, the same scope.
* `blowupFromBounds`: Part I, Theorem 1, the same scope; an existence statement.

All three are conditional: the hypotheses `P.Spec`, `D.Spec P B`, `VelocityEstimates P D B` and
`NumericalBounds P D B` are not proved here for any profile.

Two theorems are about the hypotheses. `exists_scalarInequalities`: the thirteen scalar
inequalities can hold together. `VelocityEstimates.of_velocity`: the second and the third member
of `VelocityEstimates` follow from Part II, Lemma 2.3 for tables that are large enough.

## Relations

The three theorems are `nonlinearStability_of_certificates`, `finiteRankStability_of_certificates`
and `finiteTimeBlowup_of_certificates` with the bundle `Certificates P D B` taken apart into its
two parents. Theorem 3 is proved from Theorem 4, and Theorem 1 from Theorem 4, so the kernel
checks these implications. The tags below (`attribute [answers ...]`, `Questions.Answers`) name
the theorems that answer each question of `Questions.BoundaryBlowup`, each with a word for how
much it covers and, for a conditional one, its open hypothesis after `assuming`; `#questions`
computes which of them uses which, and the site shows the result.
`Euler.BoundaryBlowup.blowupFromBounds` uses the same hypotheses and the estimates of this folder.

## What stays open

The numerical bounds for the profile of Chen and Hou: see the list of fields of
`NumericalBounds` with their status on the site. Convergence of the rescaled solution to an exact
self-similar profile is not part of the theorem (the paper proves closeness, not convergence).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **Part I, Theorem 3, conditional on the numerical bounds.** For every profile, finite-rank data
and budgets with `P.Spec`, `D.Spec P B`, the velocity estimates and the numerical bounds, every
admissible datum with energy below `E_*` has a global rescaled solution that stays near the profile.
This is the stability half of the blowup theorem. Proof: `nonlinearStability_of_certificates` for
the bundle made of the last three hypotheses. -/
theorem stabilityFromBounds : StabilityFromBounds :=
  fun _ _ _ hP hD hV hN ↦ nonlinearStability_of_certificates hP ⟨hD, hV, hN⟩

/-- **Part I, Theorem 4, conditional on the numerical bounds.** Under the same hypotheses the global
solution splits as `W = W₁ + Ŵ₂` and `E₄(W₁(t), W(t)) < E_*` for all times. This is the statement
that the bootstrap proves; Theorem 3 is its corollary. Proof:
`finiteRankStability_of_certificates`. -/
theorem finiteRankStabilityFromBounds : FiniteRankStabilityFromBounds :=
  fun _ _ _ hP hD hV hN ↦ finiteRankStability_of_certificates hP ⟨hD, hV, hN⟩

/-- **Part I, Theorem 1, conditional on the numerical bounds.** If a profile, finite-rank data
and budgets satisfy `P.Spec`, `D.Spec P B`, the velocity estimates and the numerical bounds, the
2D Boussinesq equations in the half-plane have a classical finite-energy solution from smooth,
compactly supported, symmetric data whose vorticity is unbounded at a finite time. It matters
because it reduces the blowup to the velocity estimates and a finite list of inequalities about
one profile. Proof:
`finiteTimeBlowup_of_certificates`, which takes smooth data near the profile, applies Theorem 4
and returns to physical time. -/
theorem blowupFromBounds : BlowupFromBounds :=
  fun _ _ _ hP hD hV hN ↦ finiteTimeBlowup_of_certificates hP ⟨hD, hV, hN⟩

/-! ### Which theorem answers which question -/

-- one explicit tuple of numbers that satisfies the scalar inequalities
attribute [answers "bb-assumed" : example] exists_scalarInequalities

-- the open hypothesis `VelocityEstimates` from the open estimates of Part II, Lemma 2.3
attribute [answers "bb-assumed" : all assuming "Part II, Lemma 2.3 and two table inequalities"]
  VelocityEstimates.of_velocity

attribute [answers "bb-proved" : all assuming "the velocity estimates and the numerical bounds"]
  stabilityFromBounds finiteRankStabilityFromBounds blowupFromBounds

attribute [answers "bb-steps" : all] wellPosedness exists_admissibleHistory

-- the steps that take the bundle `Certificates P D B`
attribute [answers "bb-steps" : all assuming "the velocity estimates and the numerical bounds"]
  IsAdmissibleHistory.exists_globalSplit SplitHistory.IsSplit.energy_lt
  IsAdmissibleHistory.lifeSpan_eq_top IsAdmissibleHistory.staysNearProfile
  finiteRankStability_of_certificates nonlinearStability_of_certificates

-- the return to physical time: a blowup from a global rescaled solution near the profile and
-- the bounds `hrate` and `hprofile` of the profile
attribute [answers "bb-steps" : all assuming "a global rescaled solution and bounds of the profile"]
  finiteTimeBlowup_of_rescaled

attribute [answers "bb-steps" : all assuming "the velocity estimates and the numerical bounds"]
  finiteTimeBlowup_of_certificates

-- the data are built in the proof: an existence statement with that witness
attribute [answers "bb-steps" : construction] exists_smooth_data

end Boussinesq.BoundaryBlowup
