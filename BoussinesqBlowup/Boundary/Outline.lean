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
import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Receipt
import Questions.BoundaryBlowup

/-!
# Conditional blowup for the 2D Boussinesq equations in the upper half-plane

## Motivation

Chen and Hou's Theorems 1, 3 and 4 concern the inviscid, unforced equations with odd vorticity
and even temperature under horizontal reflection. This outline proves the three implications in
`Statement.lean` and names
the theorem for each step. They assume estimates from Part II, comparisons from the authors'
code and stored data, and technical conditions. Eleven comparisons remain open.

## The idea

The equations are `ω_t + u·∇ω = θ_x`, `θ_t + u·∇θ = 0` in the half-plane, with `u` the velocity
of the vorticity `ω` and no flow through the boundary. In the dynamic rescaling variables of
Part I, Section 2 the proof looks for a solution that stays near a steady profile for all
rescaled times; staying near is not blowup by itself, it gives blowup in step 6 with the margin of
the vorticity rate, a positive lower bound on the rescaled vorticity and the passage back to
physical variables. The profile `P` is approximate: it solves the steady equations up to a small
residual.

1. **Local theory.** The half-plane system is locally well posed for Hölder data, with a
   continuation criterion (`wellPosedness`, built on the half-plane theory of PDEAtlas,
   `PDE.Fluid.Boussinesq.HalfPlane`). An admissible datum with energy below `E_*` starts a
   solution of the normalized rescaled equations (`exists_admissibleHistory`).
2. **The finite-rank split.** The linearized operator around the profile is a leading part plus
   a finite-rank part. The perturbation is written `W = W₁ + Ŵ₂`, where `Ŵ₂` collects the
   finite-rank part through approximate space-time solutions of finitely many modes
   (Part I, Section 4; `IsAdmissibleHistory.exists_globalSplit`, the folder `FiniteRank`).
3. **The energy.** The energy `E₄` is the largest of sixteen weighted quantities: weighted sup
   norms of `W₁` with decaying and growing weights, weighted Hölder seminorms of `W₁`, and the
   absolute values of six scalars, three of `W₁` and three of the full `W`. The quantities under
   these norms solve, along paths, a transport equation or an ordinary differential equation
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
   the stability part of Theorem 4, the first conjunct of its headline
   (`finiteRankStability_of_certificates`), and that of Theorem 3 follows by forgetting the
   split (`nonlinearStability_of_certificates`); the last sentence of both is step 6.
6. **Blowup.** There are smooth, compactly supported data with energy below `E_*`
   (`exists_smooth_data`, `exists_isBlowupData`). From every such datum the rescaled solution is
   global, the vorticity rate stays negative (`c̄_ω + 100 E_* < 0`, a field of the scalar
   inequalities), and the nonzero profile slope dominates the uniformly quadratic perturbation
   near the origin (`IsFiniteRankSplit.hasVorticityFloor`). Physical time ends at a finite
   time `T`, its vorticity is unbounded as `t → T⁻`, and the dynamic rescaling of PDEAtlas maps it
   back to the rescaled solution near the profile (`blowsUpNearProfile_of_floor`,
   `stableBlowupInEnergy_of_certificates`). The physical solution has the Green stream function
   and bounded supports, so by the half-plane uniqueness theorem it is the only solution of that
   class from its datum (`isSolutionOn_reconstructedFields`, `isUniqueSolution_of_isSolutionOn`).
   On smooth data the energy `E_in` is at most a multiple of the weighted `C^{1/2}` norm `E₃`
   (`exists_energy₄_le_mul_energy₃`), so the data within some `δ` of the profile in `E₃` are
   among them (`StableBlowupInEnergy.stableBlowup`, `stableBlowup_of_certificates`). This is
   Theorem 1 on the compactly supported data of the proof ((4.47)), with `E₃` for the weighted
   `C^{1/2}` norm that the print does not name.

## Main results

* `stabilityFromBounds`: Part I, Theorem 3 for all profiles, data and budgets with the hypotheses,
  with its last sentence, the blowup of smooth data, in the form of Theorem 1.
* `finiteRankStabilityFromBounds`: Part I, Theorem 4, the same scope and the same last sentence.
* `blowupFromBounds`: Part I, Theorem 1, the same scope: for every datum of a nonempty family,
  the data within some `δ > 0` of the profile in the weighted `C^{1/2}` norm `E₃`.

All three are conditional: the hypotheses `P.Spec`, `D.Spec P B`, `VelocityEstimates P D B` and
`NumericalBounds P D B` are not proved here for any profile.

Two theorems are about the hypotheses. `exists_scalarInequalities`: the ten scalar
inequalities can hold together. `Certificates.velocityRemainder`: the bound (5.60)-(5.61) of the
velocity remainder follows from Part II, Lemma 2.3 and the convention on `γ`: together they bound
the normalized observations defining the physical price.

## Relations

The three theorems are `nonlinearStability_of_certificates`, `finiteRankStability_of_certificates`
and `stableBlowup_of_certificates` with the bundle `Certificates P D B` made of its three
parents `D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B`; the first two
theorems give the first conjuncts of Theorems 3 and 4, and the third gives the second, which
`StableBlowup.finiteTimeBlowup` turns into the existence of one datum
(`finiteTimeBlowup_of_certificates`). The stability of Theorem 3 is
proved from Theorem 4. Theorem 1 uses that stability, a positive vorticity observation, smooth
data, the rate margin `c̄_ω + 100 E_* < 0`, the physical clock and the comparison of `E₃` and
`E_in` (`Blowup/InitialEnergyNorm.lean`).
The tags below (`attribute [answers ...]`, `Questions.Answers`) name the theorems that answer
each question of `Questions.BoundaryBlowup`, each with a word for how much it covers and, for a
conditional one, its open hypothesis after `assuming`; `#questions` computes which of them uses
which, and the site shows the result.
`Euler.BoundaryBlowup.blowupFromBounds` uses the same hypotheses, the cylinder bound
`CylinderCertificates` in addition, and the estimates of this folder.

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
admissible datum with energy `E_in < E_*` (the printed "sufficiently close in `E_in`", realized by
the smallness of Theorem 4) has a global rescaled solution, the only one of its class, that stays
near the profile; and, the last sentence of the theorem, smooth compactly supported data can be
chosen whose physical solution blows up in finite time, here in the form of Theorem 1: for some
`δ > 0` the smooth data within `δ` of the profile in `E₃` form a nonempty family, and the solution
from every one of them blows up and stays near the profile. This is the stability half of the
blowup theorem. Proof: `nonlinearStability_of_certificates` and `stableBlowup_of_certificates`
for the bundle made of the last three hypotheses. -/
theorem stabilityFromBounds : StabilityFromBounds :=
  fun _ _ raw hP hD hV hN ↦
    let cert := Boussinesq.BoundaryBlowup.Certificates.ofProfile raw hP hD hV hN
    ⟨nonlinearStability_of_certificates hP cert,
      stableBlowup_of_certificates hP cert⟩

/-- **Part I, Theorem 4, conditional on the numerical bounds.** Under the same hypotheses the global
solution, the only one of its class, splits as `W = W₁ + Ŵ₂`, the split is unique on `[0, ∞)`, and
`E₄(W₁(t), W(t)) < E_*` for all times; and the last sentence, as in Theorem 3, in the form of
Theorem 1. Its first conjunct is the statement that the bootstrap proves, and that of Theorem 3 is
its corollary; the second is the blowup of Theorem 1. Proof:
`finiteRankStability_of_certificates` and `stableBlowup_of_certificates`. -/
theorem finiteRankStabilityFromBounds : FiniteRankStabilityFromBounds :=
  fun _ _ raw hP hD hV hN ↦
    let cert := Boussinesq.BoundaryBlowup.Certificates.ofProfile raw hP hD hV hN
    ⟨finiteRankStability_of_certificates hP cert,
      stableBlowup_of_certificates hP cert⟩

/-- **Part I, Theorem 1, conditional on the numerical bounds.** If a profile, finite-rank data
and budgets satisfy `P.Spec`, `D.Spec P B`, the velocity estimates and the numerical bounds, then
there is `δ > 0` such that every smooth, compactly supported datum within `δ` of the profile in
the weighted `C^{1/2}` norm `E₃`, with vorticity odd and temperature even in the horizontal
coordinate, gives a classical finite-energy solution of the inviscid, unforced 2D Boussinesq
equations in the upper half-plane. It is the only one of its class; its vorticity is unbounded at a
finite time, and after the dynamic rescaling it stays near the profile up to that time. Such data
exist. This reduces blowup to the four hypotheses; no profile, including the one in the paper,
is known in Lean to satisfy all four. Proof:
`stableBlowup_of_certificates`, which applies Theorem 4 to every datum with `E_in < E_*`, returns
to physical time and bounds `E_in` by a multiple of `E₃`. The existence-only corollary is
`finiteTimeBlowup_of_certificates` (`StableBlowup.finiteTimeBlowup`). -/
theorem blowupFromBounds : BlowupFromBounds :=
  fun _ _ raw hP hD hV hN ↦
    let cert := Boussinesq.BoundaryBlowup.Certificates.ofProfile raw hP hD hV hN
    stableBlowup_of_certificates hP cert

/-! ### Which theorem answers which question -/

-- one explicit tuple of numbers that satisfies the scalar inequalities
attribute [answers "bb-assumed" : example] exists_scalarInequalities

-- the bound (5.60)-(5.61) of the velocity remainder from the open estimates of Part II, Lemma 2.3,
-- with the convention on gamma and the comparison of one table
attribute [answers "bb-assumed" : all assuming "Part II, Lemma 2.3 and two inequalities"]
  Certificates.velocityRemainder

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
  blowsUpNearProfile_of_rescaled

attribute [answers "bb-steps" : all assuming "the velocity estimates and the numerical bounds"]
  stableBlowupInEnergy_of_certificates stableBlowup_of_certificates
  finiteTimeBlowup_of_certificates

-- the closeness of the printed Theorem 1, a weighted `C^{1/2}` norm, against the energy `E_in`
attribute [answers "bb-steps" : all] exists_energy₄_le_mul_energy₃ exists_energy₄_lt_of_energy₃_lt
  StableBlowupInEnergy.stableBlowup

-- the data are built in the proof: an existence statement with that witness
attribute [answers "bb-steps" : construction] exists_smooth_data exists_isBlowupData

end Boussinesq.BoundaryBlowup
