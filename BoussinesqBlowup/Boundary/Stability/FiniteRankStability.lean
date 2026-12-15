/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SplitState
public import BoussinesqBlowup.Boundary.Stability.StrainRegularity
public import BoussinesqBlowup.Boundary.Stability.SplitNonlinearBounds
public import BoussinesqBlowup.Boundary.Stability.VelocityFunctionals
public import BoussinesqBlowup.Boundary.Stability.ComponentCharacteristics
public import BoussinesqBlowup.Boundary.WellPosedness.Uniqueness
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Observed
public import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
public import BoussinesqBlowup.Boundary.Analysis.InitialData
public import BoussinesqBlowup.Boundary.Stability.NonlinearModes
public import BoussinesqBlowup.Boundary.Stability.ModeErrors
public import BoussinesqBlowup.Boundary.Stability.PoissonErrorVelocity
public import PDE.Fluid.Incompressible.StreamFunction.Gradient
import BoussinesqBlowup.Boundary.Stability.VelocityModes
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# Part I, Theorems 3 and 4 from the certificate bundle

## Motivation

Why does every admissible datum with initial energy below `E_*` have a global solution of the
normalized rescaled equations that splits as `W = W₁ + Ŵ₂`, keeps `E₄(W₁, W) < E_*` and stays near
the profile, once the profile specification and the certificate bundle hold? This module puts
the proof of Part I, Theorems 3 and 4 together: it proves theorems of steps 1, 2, 4 and 5 of the
outline (question `bb-steps`; `Outline.lean` tags them), and the headline theorems
`finiteRankStabilityFromBounds` and `stabilityFromBounds` of the question `bb-proved` are proved
from its last two theorems.

## The idea

The argument is Chen and Hou's proof of Theorem 4 (Part I, Sections 4-5), a continuity argument
in rescaled time. The perturbation `W` of the profile is split as `W = W₁ + Ŵ₂`. The energy
`E₄(W₁, W)` cannot reach the threshold `E_*`, and a bounded energy bounds `∇u` and `∇θ`, so the
life span is infinite. The steps are those of `Outline.lean`; each is followed by its theorems.

* **Step 1, local theory.** Local well-posedness gives a solution of the normalized rescaled
  system from admissible data with `E_in < E_*`, on a life span `[0, T)`, with the continuation
  criterion: if `T < ∞`, then `∫₀ᵀ (‖∇u‖_∞ + ‖∇θ‖_∞) dt = ∞` (`exists_admissibleHistory`, from the
  theorem `wellPosedness`).
* **Step 2, the split.** On every horizon `T₀` of the life span the perturbation splits as
  `W = W₁ + Ŵ₂` (`IsAdmissibleHistory.exists_isSplit`, Part I (4.19)-(4.21), from the separated
  representation of the modes). Once the solution is global, the split is global
  (`IsAdmissibleHistory.exists_globalSplit`).
* **Step 4, the bootstrap.** Along the split `E₄` is continuous and starts below `E_*`
  (`SplitHistory.IsSplit.continuousOn_energy`, `SplitHistory.IsSplit.energy_zero_lt`). The
  bootstrap assumption at a time `t` is that the running maximum of `E₄` on `[0, t]` is below
  `E_*`. Under it the coefficient bounds (5.89) and the domination of the forcing tables hold
  (`SplitHistory.IsSplit.coefficientBounds`, `SplitHistory.IsSplit.dominates`,
  `SplitHistory.IsSplit.holderNonlinear`), and Lemma A.2 gives `E₄ < E_*` on the horizon
  (`SplitHistory.IsSplit.energy_lt`, Part I (5.122)-(5.123)).
* **Step 5, global existence and closeness.** With the strain-free gradient tables and the decay
  of the profile, the energy bound keeps the continuation integral finite on a finite life span
  (`IsAdmissibleHistory.continuationIntegral_ne_top`). The stream function of the solution is
  `(ψ - φ̄^N) + φ̄^N`: the second derivatives of the first part are the gradient of the combined
  velocity `U = u(ω + ε̄)`, which is within the strain-free gradient tables up to `U_x(0)`, and
  those of `φ̄^N` are bounded by its decay; and `∇θ = ∇θ̄ + (η, ξ)`. So the continuation criterion
  makes the solution global (`IsAdmissibleHistory.lifeSpan_eq_top`). The energy bounds give the
  closeness to the profile (`IsAdmissibleHistory.staysNearProfile`, Part I (5.124)): on the
  quadrant `|W₁ᵢ| ≤ 100 E₄` because the growing weights satisfy `μ_{g,i} φ_{g,i} ≥ 1/67` (Part I,
  the embedding after (5.123), uses `1/100`), and `|Ŵ₂ᵢ| < 100 E_*` by (D.18); the symmetry of
  the perturbation carries the bound `200 E_*` to the upper half-plane; and
  `|c_ω(ω)| ≤ μ₆ E₄ < 100 E_*`.

Everything comes from the bundle, the profile specification and the proved local
well-posedness: the components of `E₄` solve their equations along characteristics (step 3,
`SplitHistory.IsSplit.solvesAlongPaths`), the strain pairings are regular
(`SplitHistory.IsSplit.isStrainRegular`), and the nonlinear pieces are within the tables of the
budgets (`SplitHistory.IsSplit.nonlinearBounded`).

## Main results

* `finiteRankStability_of_certificates`: **Part I, Theorem 4** from `FrozenProfile.Spec` and the
  certificate bundle: a global solution, the only one of its class, with the split and
  `E₄(W₁(t), W(t)) < E_*` for all `t ≥ 0` (all profiles, finite-rank data and budgets with
  `P.Spec` and `Certificates P D B`, all admissible data with `E_in < E_*`; an existence
  statement).
* `nonlinearStability_of_certificates`: **Part I, Theorem 3**, the same without the split (the
  same scope).
* `exists_admissibleHistory`: step 1, an admissible history with the continuation criterion (all
  profiles with `P.Spec`, all admissible data of order `k ≥ 5` with `E_in < E_*`; an existence
  statement).
* `IsAdmissibleHistory.exists_isSplit` and `IsAdmissibleHistory.exists_globalSplit`: step 2, the
  split on a horizon of the life span and on `[0, ∞)` (all admissible histories; existence
  statements).
* `SplitHistory.IsSplit.continuousOn_energy`: `E₄` is continuous on the horizon (all splits of
  admissible histories on a horizon inside the life span).
* `SplitHistory.IsSplit.coefficientBounds`, `SplitHistory.IsSplit.dominates` and
  `SplitHistory.IsSplit.holderNonlinear`: the coefficient bounds (5.89), the domination of the
  forcing tables and the nonlinear Hölder bound (D.14) under the bootstrap assumption (all
  splits of admissible histories, all times of the horizon with the assumption).
* `SplitHistory.IsSplit.energy_lt`: step 4, `E₄(W₁(t), W(t)) < E_*` on `[0, T₀]` (all splits of
  admissible histories on a horizon inside the life span).
* `IsAdmissibleHistory.staysNearProfile`: step 5, the closeness (5.124) at a time `t` where the
  split holds on `[0, t]`, from `IsAdmissibleHistory.supNormOn_perturbation_lt` and
  `IsAdmissibleHistory.abs_strainAtOrigin_lt` (all admissible histories, all such times of the
  life span).
* `IsAdmissibleHistory.continuationIntegral_ne_top` and `IsAdmissibleHistory.lifeSpan_eq_top`:
  step 5, the continuation integral is finite on a finite life span, so the life span is
  infinite (all admissible histories).
* `inv_sixtySeven_le_growScale_mul_growWeight`: `μ_{g,i} φ_{g,i} ≥ 1/67` (all three components,
  all points of the quadrant).
* `Certificates.exists_strainFreeGradient_le`: the strain-free gradient tables are bounded on
  the quadrant (all bundles `Certificates P D B`).

## Relations

The objects `IsAdmissibleHistory`, `SplitHistory` and `SplitHistory.IsSplit` are defined in
`Stability/SplitHistory.lean`, and the statements `FiniteRankStability` and `NonlinearStability`
in `Interfaces/Statements.lean`. Step 1 uses `wellPosedness` (`WellPosedness/Uniqueness.lean`) and
`IsAdmissibleData.partialDeriv_vorticity_ne_zero` (`Analysis/InitialData.lean`). Step 2 uses
`admitsSplitOn_perturbation_of_jets` (`FiniteRank/NearField.lean`), `exists_finiteRank_split_Icc`
and `exists_finiteRank_split` (`FiniteRank/Split.lean`) and
`IsAdmissibleHistory.continuousOn_functional` (`Stability/VelocityFunctionals.lean`). The
continuity of `E₄` is `continuousOn_energy₄_of_normalizedSolution` (`FiniteRank/JetEvolution.lean`).

The bootstrap is `FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` (`Stability/Bootstrap.lean`).
Its hypotheses come from `SplitHistory.IsSplit.solvesAlongPaths`
(`Stability/ComponentCharacteristics.lean`), `SplitHistory.IsSplit.isSplitState`
(`Stability/SplitState.lean`), `SplitHistory.IsSplit.strainRegular`
(`Stability/StrainRegularity.lean`) and `SplitHistory.IsSplit.nonlinearBounded`
(`Stability/SplitNonlinearBounds.lean`). The coefficient bounds use
`VelocityCertificates.abs_functional_le` (`FiniteRank/CoefficientBounds.lean`),
`StrainBounds.abs_strainAtOrigin_le` (`Stability/StrainForcing.lean`) and
`abs_nonlinearFunctional_lt` (`Stability/NonlinearModes.lean`).
The domination of the tables uses the bounds of `Ŵ₂`, of its derivatives and of the local
residual operator (`FiniteRank/CoefficientBounds.lean`, `FiniteRank/Bounds.lean`),
`FrozenProfile.Spec.supWeight_remainder_poissonErrorRemainder_le`
(`Stability/PoissonErrorVelocity.lean`), `FrozenProfile.finiteRankNonlinear_le`
(`Stability/NonlinearSupBounds.lean`), `FrozenProfile.holderNonlinearForcing_le`
(`Stability/NonlinearHolderForcing.lean`) and `Certificates.nonlinearHolder`
(`Stability/FarFieldGlue.lean`). The closeness reads the components of `E₄` with
`EnergyComponent.scale_mul_abs_value_le` and `abs_scalarFunctional_le`
(`Stability/NonlinearSupBounds.lean`). The continuation argument uses the decay of the profile
(the fields `numericalStream_decay` and `temperature_decay` of `FrozenProfile.Spec`) and
`IncompressibleFlow.norm_fderiv_planarStreamVelocity_le` of PDEAtlas.

`nonlinearStability_of_certificates` is a corollary of `finiteRankStability_of_certificates`.
`Outline.lean` proves `finiteRankStabilityFromBounds` and `stabilityFromBounds` from these two
theorems, and tags them and `exists_admissibleHistory`, `IsAdmissibleHistory.exists_globalSplit`,
`SplitHistory.IsSplit.energy_lt`, `IsAdmissibleHistory.lifeSpan_eq_top` and
`IsAdmissibleHistory.staysNearProfile` as the theorems of their steps. `Blowup/FiniteTime.lean`
proves the blowup theorem from `finiteRankStability_of_certificates`. For 3D Euler,
`EulerBlowup/Boundary/Stability/Closeness.lean` uses
`inv_sixtySeven_le_growScale_mul_growWeight`, and
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` and
`EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` use
`Certificates.exists_strainFreeGradient_le`. No other module uses the other theorems of this
module.

## What stays open

The hypotheses `P.Spec` and `Certificates P D B`, that is `FiniteRankData.Spec` and
`NumericalBounds`, are not proved here for any profile: Theorems 3 and 4 are conditional on them.
This module reads the fields `separated`, `approximation` and `strainFreeGradient_bounded` of
`FiniteRankData.Spec` and the fields `scalar`, `residual`, `coefficient_ge`,
`poissonError`, `finiteRankNonlinear`, `range_ge`, `residualOperator_ge`,
`holderResidualEdge` and `farField` of
`NumericalBounds`, with the theorem `Certificates.forcing_nonneg`; the
other fields enter through the theorems named under Relations. The bound `M` of the strain-free
gradient tables is not computed: on the box it is the hypothesis
`FiniteRankData.Spec.strainFreeGradient_bounded`, which the papers do not state. The theorems
give closeness to the profile, not convergence of the rescaled solution.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Theorems 3 and 4, Sections 4-5,
  (5.122)-(5.125) and Lemma A.2.
-/

@[expose] public noncomputable section

open PDE (norm_fderiv_le_sum_norm_partialDeriv norm_partialDeriv_le_norm_fderiv partialDeriv_sub)

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Hyperbolic.Transport PDE.Common IncompressibleFlow
open HalfPlane (lifeSpan continuationIntegral Icc_subset_lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### Admissible histories from local well-posedness -/

section History

variable {P : FrozenProfile} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}

/-- **Local well-posedness gives an admissible history**: for admissible data of order `k ≥ 5`
with `E_in < E_*`, the solution of `wellPosedness` with the continuation criterion: if its life
span `T` is finite, the continuation integral is infinite. This is step 1 of the outline; the
other theorems of this module follow such a history. Proof: `wellPosedness` needs
`∂_x ω₀(0) ≠ 0`, which holds because the initial energy is finite
(`IsAdmissibleData.partialDeriv_vorticity_ne_zero`). -/
theorem exists_admissibleHistory (hP : P.Spec) (hk : 5 ≤ k) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hD : IsAdmissibleData k α ω₀ θ₀)
    (hE : energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
      ENNReal.ofReal energyThreshold) :
    ∃ (T : ℝ≥0∞) (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ),
      IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ ∧
        (T ≠ ⊤ → continuationIntegral sol T = ⊤) := by
  obtain ⟨T, sol, cl, cω, cθ, hT, hsol, hinit, hadm, hjets, horig, htr, hcont⟩ :=
    wellPosedness.exists_solution k α ω₀ θ₀ hk hα₀ hα₁ hD
      (hD.partialDeriv_vorticity_ne_zero hP (by omega) (hE.trans ENNReal.ofReal_lt_top))
  exact ⟨T, sol, cl, cω, cθ, ⟨hk, hα₀, hα₁, hD, hE, hT, hsol, hinit, hadm, hjets, horig, htr⟩,
    hcont⟩

end History

/-! ### The split on a horizon -/

/-- The finite-rank part vanishes at time zero, `Ŵ₂(0) = 0`. -/
theorem finiteRankPart_zero (P : FrozenProfile) (D : FiniteRankData)
    (W₁ W : ℝ → PerturbationState) : finiteRankPart P D W₁ W 0 = 0 := by
  exact D.duhamelSum_zero _

section Split

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-- **The split on every horizon** (Part I (4.19)-(4.21)): for an admissible history and a horizon
`T₀` in its life span there is `W₁` with `W₁ = W - Ŵ₂` on `[0, T₀]` and coefficients continuous
there. The bootstrap runs along such a split, and the continuation argument takes one at every
time of the life span. Proof: the split is a linear Volterra equation for the coefficients of
the modes (`exists_finiteRank_split_Icc`); its hypotheses come from the separated representation
of the modes and, with the regularity of the history, from the continuity of the velocity
functionals (`admitsSplitOn_perturbation_of_jets`). -/
theorem IsAdmissibleHistory.exists_isSplit {sol : VorticityStreamFields} (hP : P.Spec)
    (C : Certificates P D B) (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ) {T₀ : ℝ}
    (hT₀ : T₀ ∈ lifeSpan T) :
    ∃ W₁ : ℝ → PerturbationState, (⟨sol, W₁, T₀⟩ : SplitHistory P D).IsSplit := by
  obtain ⟨R, -, -, hstrain, -⟩ := C.separated.exists_separated
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  have hW := admitsSplitOn_perturbation_of_jets hP (R.toSeparatedVorticity hstrain)
    h.solution.regularity hT₀ (fun t ht ↦ h.contDiff_vorticity (Icc_subset_lifeSpan hT₀ ht))
    (fun t ht ↦ h.contDiff_temperature (Icc_subset_lifeSpan hT₀ ht)) (h.jets_Icc hT₀)
    (fun t ht ↦ (h.symmetric (Icc_subset_lifeSpan hT₀ ht)).vorticity_odd)
    (fun t ht x hx hxρ ↦ (hρ t ht x hx hxρ).1) fun i ↦ h.continuousOn_functional C hT₀ i
  obtain ⟨W₁, hc, heq⟩ :=
    exists_finiteRank_split_Icc (R.toSeparatedVorticity hstrain).hasVolterraKernel hW
  exact ⟨W₁, ⟨hc, heq⟩⟩

namespace SplitHistory

variable {S : SplitHistory P D}

/-- On a split, `W₁(0) = W(0)`. -/
theorem IsSplit.remainder_zero (hS : S.IsSplit) (h₀ : 0 ≤ S.horizon) :
    S.remainder 0 = S.perturbation 0 := by
  rw [hS.eq_sub 0 ⟨le_rfl, h₀⟩]
  simp [SplitHistory.finiteRankPart, finiteRankPart_zero]

/-- On a split, `E₄(W₁(0), W(0)) = E_in < E_*`. -/
theorem IsSplit.energy_zero_lt (hS : S.IsSplit) (h₀ : 0 ≤ S.horizon)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) :
    S.energy 0 < ENNReal.ofReal energyThreshold := by
  rw [SplitHistory.energy, hS.remainder_zero h₀]
  exact h.energy₄_zero_lt

/-- **The continuity of `E₄` along a split** (Part I, Lemmas A.1-A.2, the continuity that the
bootstrap uses): for a split of an admissible history on a horizon `T₀` inside its life span,
`t ↦ E₄(W₁(t), W(t))` is continuous on `[0, T₀]`. Lemma A.2 needs it to pass from
`E₄(0) < E_*` to the later times. Proof: `continuousOn_energy₄_of_normalizedSolution`, from the
separated representation of the modes and the regularity of the admissible history. -/
theorem IsSplit.continuousOn_energy (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T) :
    ContinuousOn S.energy (Icc 0 S.horizon) := by
  obtain ⟨R, hfield, hcoef, hstrain, hstream⟩ := C.separated.exists_separated
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  exact continuousOn_energy₄_of_normalizedSolution hP R hfield hcoef hstrain hstream C.spaceTime
    (hP.originJet_modeRange_eq_zero (C.approximation hP)) h.solution hT₀
    (fun t ht ↦ h.contDiff_vorticity (Icc_subset_lifeSpan hT₀ ht))
    (fun t ht ↦ h.contDiff_temperature (Icc_subset_lifeSpan hT₀ ht)) (h.jets_Icc hT₀)
    (fun t ht ↦ h.origin t (Icc_subset_lifeSpan hT₀ (Ioo_subset_Icc_self ht)) ht.1)
    (fun t ht ↦ h.symmetric (Icc_subset_lifeSpan hT₀ ht)) hρ h.energy₁_zero_lt_top hS.eq_sub
    hS.continuousOn_coefficient

end SplitHistory

end Split

/-! ### The bootstrap state along a split -/

section State

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

namespace SplitHistory

variable {S : SplitHistory P D}

/-- **The coefficient bounds (5.89) under the bootstrap assumption**: on `[0, t]`, while the
running maximum of `E₄` is below `E_*`, the velocity functionals of `ω₁`, the strain `c_ω(ω₁)`
(Part I (5.82)) and the nonlinear functionals of `W` (Part I (5.84)) are within their bounds at
the level `E_*`. These are the coefficients of the modes in `Ŵ₂`, so the bounds keep `Ŵ₂`, its
derivatives and the local residual operator within their tables on `[0, t]`. Proof: from
`E₄ ≤ E_*` at each time of `[0, t]`, by `VelocityCertificates.abs_functional_le`,
`StrainBounds.abs_strainAtOrigin_le` (the strain pairing is integrable by
`SplitHistory.IsSplit.isStrainRegular`) and `abs_nonlinearFunctional_lt`. -/
theorem IsSplit.coefficientBounds (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) :
    ∀ s ∈ Icc 0 t, (∀ i, |D.approx.functional i (S.remainder s).omega| ≤
        B.velocity.functional i * energyThreshold) ∧
      |strainAtOrigin (S.remainder s).omega| ≤ (vorticityStrainScale : ℝ) * energyThreshold ∧
      ∀ k, |P.nonlinearFunctional (S.perturbation s) k.castSucc| ≤
        B.scalar.nonlinearMode k * energyThreshold := by
  intro s hs
  have hs' : s ∈ Icc 0 S.horizon := ⟨hs.1, hs.2.trans ht.2⟩
  have hE := energy_le_of_runningMax_lt hs hmax
  have hE0 := energyThreshold_pos.le
  have hsplit := hS.isSplitState hP C h hT₀ hs'
  have hreg := hS.isStrainRegular hP C h hT₀ hs' isStrainWeight_one 0
  refine ⟨fun i ↦ C.velocity.abs_functional_le hE0 hsplit.odd hE i (C.coefficient_ge.1 i).1,
    C.strain.abs_strainAtOrigin_le hE0 hE ?_, fun k ↦
      (abs_nonlinearFunctional_lt C.scalar hE0 le_rfl hE k).le⟩
  simpa using hreg.pairing

/-- A physical receipt at radius one pays for the nonlinear forcing of the actual planar split,
without using the old finite-rank product majorant. -/
theorem IsSplit.finiteRankNonlinear_of_nominalPrice {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {S : SplitHistory P D} (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold)
    {price : Fin 3 → ℝ^2 → ℝ} (nominal : P.HasNominalFiniteRankPrice D
      (fun m ↦ B.spaceTime.coefficient m * energyThreshold) price) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    |(P.modifiedNonlinearTerm (S.finiteRankPart t) (S.stream t)).component i x| * decayWeight i x ≤
      price i x := by
  have split := hS.isSplitState hP C h hT₀ ht
  exact nominal t ht.1 S.coefficient _ _ _ _ (fun m ↦ (hS.continuousOn_coefficient m).mono
    (Icc_subset_Icc_right ht.2)) (hS.abs_coefficient_le hP C h hT₀ ht hmax)
    (energy_le_of_runningMax_lt ⟨ht.1, le_rfl⟩ hmax) split.odd split.stream
    (fun y ↦ by
      change S.stream t y = S.stream t y - finiteRankStream P D S.remainder S.perturbation t y +
        finiteRankStream P D S.remainder S.perturbation t y
      abel)
    split.strain i x hx

/-- **The forcing tables dominate along the split** (`ForcingBudget.Dominates`) under the
bootstrap assumption: at a time `t` of the horizon where the running maximum of `E₄` is below
`E_*`, and at every point of the quadrant, the tables of the forcing budget bound the pieces of
the forcing that are not linear in `W₁`. The bootstrap needs it at every such time
(`FrozenProfile.IsBootstrapState.dominates`), for the weighted sup norms and the strain scalars.
Proof, piece by piece: the Poisson-error velocity from its physical bound
(`Certificates.poissonVelocity_ge`), the finite-rank nonlinearity from
the nominal physical price on the same history, the local residual operator `R_loc = S - V` from the
signed bracket at the same observation (`Certificates.residualOperator_ge`), and the
velocity tables from the nonlinear bounds (`SplitHistory.IsSplit.nonlinearBounded`). -/
theorem IsSplit.dominates (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    B.forcing.Dominates P D.approx (S.finiteRankPart t) (S.residual t) (S.stream t) x := by
  obtain ⟨R, hfield, -, -, -, -, -⟩ := C.separated.exists_numericalSeparated
  have hE0 := energyThreshold_pos.le
  have hN := hS.nonlinearBounded hP C h hT₀ ht hmax
  have hb := hS.coefficientBounds hP C h hT₀ ht hmax
  have hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m)
      (Icc 0 t) := fun m ↦ (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  refine ⟨fun f ↦ ?_, hN.transportRatio x hx, hN.strainFreeRatio x hx, hN.strainFreeGradient x hx,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · exact C.poissonVelocity_ge f x hx
  · exact hS.finiteRankNonlinear_of_nominalPrice hP C h hT₀ ht hmax
      (C.hasNominalFiniteRankPrice hP) i hx
  · have hcoef (m : D.Mode) (s : ℝ) (hs : s ∈ Icc 0 t) :
        |D.coefficient P (S.remainder s) (S.perturbation s) m| ≤
          1 * (B.spaceTime.coefficient m * energyThreshold) := by
      simpa only [one_mul] using FiniteRankData.abs_coefficient_le C hE0 (hb s hs).1
        (hb s hs).2.1 (hb s hs).2.2 m
    have hcoeff : S.coefficient = fun m s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m :=
      rfl
    simpa only [one_mul, SplitHistory.residual, SplitHistory.finiteRankPart,
      Boussinesq.BoundaryBlowup.finiteRankPart, hcoeff] using
      R.residualPoint_le_of_late_bracket hP C
      (fun m k j ↦ (hfield m k j).contDiffOn) ht.1 zero_le_one hc hcoef i hx _
      (C.residualOperator_ge i x hx)

/-- **The forcing of the two-point equations without the bad term**: on the quadrant, for a split
state, `RH_j - B_mod,j = N_{W₁,j} + N_{Ŵ₂,j} + F̄_loc,j - R_loc,j`, since `κ = 0` and `W₁` has no
second-order jet at the origin (Part I (5.104), (5.107)-(5.110)). -/
theorem holderForcing_sub_modifiedBadTerm {t : ℝ}
    (hsplit : IsSplitState P D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
      (S.remainderStream t) (S.stream t)) {y : ℝ^2} (hy : y ∈ quadrant) (j : Fin 3) :
    S.holderForcing j y t -
        (P.modifiedBadTerm D.approx (S.remainder t) (S.remainderStream t)).component j y =
      (stretchTerm (P.modifiedVelocity (S.stream t)) (P.modifiedStrain (S.stream t))
          (S.remainder t)).component j y +
        (jetCorrectedVelocityTerm (P.modifiedVelocity (S.stream t))
          (P.modifiedStrain (S.stream t)) (S.finiteRankPart t)).component j y +
        (P.localResidual D.approx).component j y -
        (P.localResidualOperator (S.residual t) (S.finiteRankPart t)).component j y := by
  have hκ := hsplit.jetDefect j
  have hJ := hsplit.originJet
  have hW := hsplit.add
  have hN := P.modifiedNonlinearTerm_component (ψ := S.stream t) hy.2.le
    (hsplit.differentiable₁ y hy) (hsplit.differentiable₂ y hy) j
  rw [← hW, hJ, sub_self, mul_zero, zero_mul, sub_zero] at hN
  simp only [holderForcing, FrozenProfile.modifiedForcing, hκ, zero_mul, add_zero,
    PerturbationState.add_component, PerturbationState.sub_component, Pi.add_apply, Pi.sub_apply,
    hN]
  change _ = _ + (P.modifiedNonlinearTerm (S.finiteRankPart t) (S.stream t)).component j y + _ - _
  ring

/-- On an ordered pair, the four forcing rows and the velocity row dominate the actual split.
The running energy controls the coefficients throughout their history. -/
theorem IsSplit.holderDominates (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (B.nonlinearHolder P).Dominates (P.modifiedVelocity (S.stream t))
      (P.modifiedStrain (S.stream t))
      (S.remainder t) (S.finiteRankPart t) ((P.localResidual D.approx).component j)
      ((P.localResidualOperator (S.residual t) (S.finiteRankPart t)).component j) j x z := by
  obtain ⟨R, hfield, -, -, -, -, -⟩ := C.separated.exists_numericalSeparated
  have hN := hS.nonlinearBounded hP C h hT₀ ht hmax
  have hE0 := energyThreshold_pos.le
  have hb := hS.coefficientBounds hP C h hT₀ ht hmax
  have hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m)
      (Icc 0 t) := fun m ↦ (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  refine ⟨hN.holderTransport j x hx z hz hxz hne, hN.holderStretch j x hx z hz hxz hne,
    hN.holderFiniteRank j x hx z hz hxz hne, ?_, hN.velocityIncrement x hx z hz hxz hne⟩
  have hcoef (m : D.Mode) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |D.coefficient P (S.remainder s) (S.perturbation s) m| ≤
        1 * (B.spaceTime.coefficient m * energyThreshold) := by
    simpa only [one_mul] using (FiniteRankData.abs_coefficient_le C hE0 (hb s hs).1
      (hb s hs).2.1 (hb s hs).2.2 m)
  have hcoeff : S.coefficient = fun m s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m :=
    rfl
  simpa only [one_mul, SplitHistory.residual, SplitHistory.finiteRankPart,
    Boussinesq.BoundaryBlowup.finiteRankPart, hcoeff, Budgets.nonlinearHolder,
    NonlinearTableBudget.holderPieces] using
    R.residualPair_le_of_certificates hP C (fun m k j ↦ (hfield m k j).contDiffOn)
      ht.1 le_rfl hc hcoef j hx hz hxz hne

/-- **The nonlinear Hölder bound (D.14) along the split** under the bootstrap assumption, the
hypothesis `hNF` of `FrozenProfile.holder_budget`: at every ordered pair of distinct points of
the quadrant, `μ_{h,j}` times the nonlinear two-point forcing of the `j`-th component is at most
the table `nonlinearHolder` of the stability tables. The bootstrap needs it for the three Hölder
components of `E₄` (`FrozenProfile.IsBootstrapState.holder`). Proof:
`FrozenProfile.holderNonlinearForcing_le` with `Certificates.nonlinearHolder` (the glued tables).
The forcing without the bad term is `N_{W₁,j} + N_{Ŵ₂,j} + F̄_loc,j - R_loc,j`
(`holderForcing_sub_modifiedBadTerm`), and each piece is within its table: the nonlinear pieces
by `SplitHistory.IsSplit.nonlinearBounded`, the two residuals together by
`FiniteRankData.SeparatedSolution.residualPair_le_of_certificates`. -/
theorem IsSplit.holderNonlinear (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (holderScale j : ℝ) * |P.holderNonlinearForcing j (S.velocity t)
      (fun y ↦ (S.remainder t).component j y * holderWeight j y)
      (fun y ↦ S.holderForcing j y t -
        (P.modifiedBadTerm D.approx (S.remainder t) (S.remainderStream t)).component j y) x z| ≤
        B.stability.nonlinearHolder j x z := by
  have hsplit := hS.isSplitState hP C h hT₀ ht
  have hE := energy_le_of_runningMax_lt ⟨ht.1, le_rfl⟩ hmax
  have hE₂ : energy₂ (S.remainder t) ≤ ENNReal.ofReal energyThreshold :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hE
  refine P.holderNonlinearForcing_le (F := (P.localResidual D.approx).component j)
    (G := (P.localResidualOperator (S.residual t) (S.finiteRankPart t)).component j)
    C.nonlinearHolder ((holderScale_mul_weightedHolder_le_energy₂ _ j).trans hE₂) hx hz hxz hne ?_
    (hS.holderDominates hP C h hT₀ ht hmax j hx hz hxz hne)
  rintro y (rfl | rfl)
  · exact S.holderForcing_sub_modifiedBadTerm hsplit hx j
  · exact S.holderForcing_sub_modifiedBadTerm hsplit hz j

/-- The split supplies the one-point state and the coefficient bounds for the past
interval under the bootstrap, independently of the two-point forcing. -/
theorem IsSplit.onePointControl (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) :
    P.IsOnePointState D B (S.remainder t) (S.perturbation t) (S.finiteRankPart t) (S.residual t)
      (S.remainderStream t) (S.stream t) ∧ ∀ m, ∀ s ∈ Icc 0 t,
        |D.coefficient P (S.remainder s) (S.perturbation s) m| ≤
          B.spaceTime.coefficient m * energyThreshold := by
  obtain ⟨hω₀, hη₀, hω, hη⟩ := hS.strainRegular hP C h hT₀ ht
  refine ⟨⟨hS.isSplitState hP C h hT₀ ht, fun x hx ↦ hS.dominates hP C h hT₀ ht hmax hx,
    hω₀, hη₀, hω, hη⟩, fun m s hs ↦ ?_⟩
  have hb := hS.coefficientBounds hP C h hT₀ ht hmax s hs
  exact FiniteRankData.abs_coefficient_le C energyThreshold_pos.le hb.1 hb.2.1 hb.2.2 m

/-- **The bootstrap along a split** (Part I (5.122)-(5.123)): for a split of an admissible
history on a horizon inside its life span, `E₄(W₁(t), W(t)) < E_*` on `[0, T₀]`. This is step 4
of the outline; the closeness to the profile and the continuation argument rest on it. Proof:
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState`, which is Lemma A.2 with the budgets of the
bundle. Its hypotheses are the equations of the components of `E₄` along characteristics, the
continuity of `E₄`, `E₄(0) < E_*` and, under the bootstrap assumption, the split state, the
domination of the forcing tables, the nonlinear Hölder bound, the regularity of the strain
pairings and the coefficient bounds (5.89). -/
theorem IsSplit.energy_lt (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) :
    ∀ t ∈ Icc 0 S.horizon, S.energy t < ENNReal.ofReal energyThreshold := by
  refine hP.energy₄_lt_of_isBootstrapState C (W₂ := S.finiteRankPart) (R := S.residual)
    (U := S.velocity) (RH := S.holderForcing) (k' := fun m ↦ deriv (D.kernel none m))
    (J := fun m ↦ strainAtOrigin (D.jump m).omega)
    (fun _ hε hεT c ↦ hS.solvesAlongPaths hP C h hT₀ hε hεT c)
    (hS.continuousOn_energy hP C h hT₀) (hS.energy_zero_lt hT₀.1 h)
    (fun t ht ↦ (hS.isSplitState hP C h hT₀ ht).odd)
    (fun t ht ↦ (hS.isSplitState hP C h hT₀ ht).stream) (fun m ↦ Filter.EventuallyEq.rfl)
    (fun m ↦ rfl) fun t ht hmax ↦ ?_
  obtain ⟨hother, hcoeff⟩ := hS.onePointControl hP C h hT₀ ht hmax
  exact ⟨⟨hother, fun j x hx z hz hord hne ↦
    hS.holderNonlinear hP C h hT₀ ht hmax j hx hz hord hne⟩, hcoeff⟩

end SplitHistory

end State

/-! ### The global solution -/

section Global

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ}

namespace IsAdmissibleHistory

variable (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
include h

/-- **The global split** on a global admissible history: `W₁` with `IsFiniteRankSplit` and
`W₁ = W - Ŵ₂` at every time `t ≥ 0`, and every other split agrees with it on `[0, ∞)`. It is the
split in the statement of Theorem 4. Proof: the hypothesis `FiniteRankData.AdmitsSplitOn` holds on
every `[0, t₀]` (`admitsSplitOn_perturbation_of_jets`), hence on `[0, ∞)`;
`exists_finiteRank_split` solves the Volterra equation of the coefficients for all times, and
`IsFiniteRankSplit.unique` gives the uniqueness. -/
theorem exists_globalSplit (hP : P.Spec) (C : Certificates P D B) (hT : T = ⊤) :
    ∃ W₁ : ℝ → PerturbationState,
      IsFiniteRankSplit P D (perturbation P sol) W₁ ∧
        (∀ W₁', IsFiniteRankSplit P D (perturbation P sol) W₁' → EqOn W₁' W₁ (Ici 0)) ∧
        ∀ t, 0 ≤ t →
          W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t := by
  subst hT
  obtain ⟨R, -, -, hstrain, -⟩ := C.separated.exists_separated
  have hW : ∀ t₀, 0 ≤ t₀ → D.AdmitsSplitOn P (perturbation P sol) (Icc 0 t₀) := fun t₀ ht₀ ↦ by
    have hT₀ : t₀ ∈ lifeSpan ⊤ := by rw [HalfPlane.lifeSpan_top]; exact ht₀
    obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
    exact admitsSplitOn_perturbation_of_jets hP (R.toSeparatedVorticity hstrain)
      h.solution.regularity hT₀ (fun t ht ↦ h.contDiff_vorticity (Icc_subset_lifeSpan hT₀ ht))
      (fun t ht ↦ h.contDiff_temperature (Icc_subset_lifeSpan hT₀ ht)) (h.jets_Icc hT₀)
      (fun t ht ↦ (h.symmetric (Icc_subset_lifeSpan hT₀ ht)).vorticity_odd)
      (fun t ht x hx hxρ ↦ (hρ t ht x hx hxρ).1) fun i ↦ h.continuousOn_functional C hT₀ i
  have hWg : D.AdmitsSplitOn P (perturbation P sol) (Ici 0) :=
    ⟨fun l ↦ PDE.Analysis.Evolution.continuousOn_Ici_of_forall_Icc fun t₀ ↦ by
        rcases le_or_gt 0 t₀ with ht₀ | ht₀
        · exact (hW t₀ ht₀).continuousOn_linearFunctional l
        · rw [Icc_eq_empty (not_le.2 ht₀)]; exact continuousOn_empty _,
      fun k ↦ PDE.Analysis.Evolution.continuousOn_Ici_of_forall_Icc fun t₀ ↦ by
        rcases le_or_gt 0 t₀ with ht₀ | ht₀
        · exact (hW t₀ ht₀).continuousOn_nonlinearFunctional k
        · rw [Icc_eq_empty (not_le.2 ht₀)]; exact continuousOn_empty _,
      fun l t ht a ha ↦ (hW t ht).linearFunctional_sub_sum l t ⟨ht, le_rfl⟩ a ha⟩
  have hD := (R.toSeparatedVorticity hstrain).hasVolterraKernel
  obtain ⟨W₁, hsplit, heq⟩ := exists_finiteRank_split hD hWg
  exact ⟨W₁, hsplit, fun W₁' h' ↦ h'.unique hD hWg hsplit, heq⟩

end IsAdmissibleHistory

end Global

/-! ### Closeness to the profile -/

section Near

/-- **The growing weights control the sup norm**: `μ_{g,i} φ_{g,i} ≥ 1/67` on the quadrant, so
`|W₁ᵢ| ≤ 67 E₃(W₁)`; Part I, the embedding after (5.123), uses `1/100`. It turns the energy bound
into the pointwise bound of `W₁` in the closeness (5.124), for 2D Boussinesq and for 3D Euler.
Proof: inside the unit ball `φ_{g,i} ≥ φᵢ ≥ p_{i,1} |x|^{-29/10} ≥ p_{i,1}` (`le_decayWeight`), and
beyond `|x| = 1` the first growing term is at least its coefficient; the smallest product is
`μ_{g,1} p_{1,1} = 0.01495`. -/
theorem inv_sixtySeven_le_growScale_mul_growWeight (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    (1 / 67 : ℝ) ≤ growScale i * growWeight i x := by
  have ht : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have hμ : (0 : ℝ) < growScale i := by fin_cases i <;> norm_num [growScale]
  rcases le_total ‖x‖ 1 with h1 | h1
  · have hd := le_decayWeight i hx h1
    have hpow : 1 ≤ ‖x‖ ^ (-(29 / 10 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h1 (by norm_num)
    have hc : (0 : ℝ) ≤ decayCoeff i 0 := by fin_cases i <;> norm_num [decayCoeff]
    have hg : (decayCoeff i 0 : ℝ) ≤ growWeight i x :=
      (le_mul_of_one_le_right hc hpow).trans (hd.trans (decayWeight_le_growWeight i x))
    have hcμ : (1 / 67 : ℝ) ≤ growScale i * decayCoeff i 0 := by
      fin_cases i <;> norm_num [growScale, decayCoeff]
    exact hcμ.trans (mul_le_mul_of_nonneg_left hg hμ.le)
  · have hc : ∀ k, (0 : ℝ) ≤ growCoeff i k := by
      intro k; fin_cases i <;> fin_cases k <;> norm_num [growCoeff]
    have hpow : 1 ≤ ‖x‖ ^ (growWeightExponent i 0 : ℝ) :=
      Real.one_le_rpow h1 (by fin_cases i <;> norm_num [growWeightExponent, growExponent])
    have hterm : (growCoeff i 0 : ℝ) * ‖x‖ ^ (growWeightExponent i 0 : ℝ) ≤
        ∑ k : Fin 2, (growCoeff i k : ℝ) * ‖x‖ ^ (growWeightExponent i k : ℝ) :=
      Finset.single_le_sum (f := fun k : Fin 2 ↦
        (growCoeff i k : ℝ) * ‖x‖ ^ (growWeightExponent i k : ℝ))
        (fun k _ ↦ mul_nonneg (hc k) (Real.rpow_nonneg ht.le _)) (Finset.mem_univ 0)
    have hg : (growCoeff i 0 : ℝ) ≤ growWeight i x := by
      have hdw := (decayWeight_pos i hx).le
      unfold growWeight
      nlinarith [le_mul_of_one_le_right (hc 0) hpow]
    have hcμ : (1 / 67 : ℝ) ≤ growScale i * growCoeff i 0 := by
      fin_cases i <;> norm_num [growScale, growCoeff]
    exact hcμ.trans (mul_le_mul_of_nonneg_left hg hμ.le)

variable {P : FrozenProfile} {sol : VorticityStreamFields} {t : ℝ}

/-- **The perturbation has the symmetry of the data**: on the open upper half-plane `ω - ω̄` and
`θ_x - θ̄_x` are odd in `x₁` and `θ_y - θ̄_y` is even, for symmetric slices with `C⁴`
temperature. -/
theorem perturbation_component_reflection (hP : P.Spec)
    (hsym : IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hθ : ContDiff ℝ 4 fun y ↦ sol.temperature y t) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    (perturbation P sol t).component i (coordinateReflection 0 x) =
      componentParity i * (perturbation P sol t).component i x := by
  set Θ : ℝ^2 → ℝ := fun x ↦ sol.temperature x t - P.temperature x with hΘ_def
  have hΘ : Boussinesq.IsEvenAxisJetField 4 Θ := by
    refine ⟨(Boussinesq.IsSmoothToBoundary.of_contDiff hθ).sub hP.evenTemperature.smooth,
      fun x hx ↦ ?_, fun x hx hx0 ↦ ?_⟩
    · have h1 := hsym.temperature_even x (le_of_lt (show 0 < x 1 from hx))
      have h2 := hP.symmetric.temperature_even x (le_of_lt (show 0 < x 1 from hx))
      simp only [Θ] at h1 ⊢
      rw [h1, h2, one_mul]
    · have h1 := hsym.temperature_axis x hx0 (le_of_lt (show 0 < x 1 from hx))
      have h2 := hP.symmetric.temperature_axis x hx0 (le_of_lt (show 0 < x 1 from hx))
      simp only [Θ] at h1 ⊢
      rw [h1, h2, sub_zero]
  have hR := Boussinesq.coordinateReflection_mem_upperHalfPlane hx
  fin_cases i
  · have h1 := hsym.vorticity_odd x (le_of_lt (show 0 < x 1 from hx))
    have h2 := hP.symmetric.vorticity_odd x (le_of_lt (show 0 < x 1 from hx))
    change sol.vorticity _ t - P.vorticity _ = componentParity 0 * (sol.vorticity x t - _)
    rw [show sol.vorticity (coordinateReflection 0 x) t = -sol.vorticity x t from h1, h2]
    simp only [componentParity, Matrix.cons_val_zero]
    ring
  · change (PerturbationState.ofScalars _ Θ).eta (coordinateReflection 0 x) =
      componentParity 1 * (PerturbationState.ofScalars _ Θ).eta x
    rw [PerturbationState.ofScalars_eta_eqOn _ _ hR, PerturbationState.ofScalars_eta_eqOn _ _ hx]
    exact (hΘ.partialDeriv_zero (k := 3)).odd x hx
  · change (PerturbationState.ofScalars _ Θ).xi (coordinateReflection 0 x) =
      componentParity 2 * (PerturbationState.ofScalars _ Θ).xi x
    rw [PerturbationState.ofScalars_xi_eqOn _ _ hR, PerturbationState.ofScalars_xi_eqOn _ _ hx]
    exact (hΘ.partialDeriv_one (k := 3)).even x hx

/-- `θ_y - θ̄_y` vanishes on the vertical axis of the open upper half-plane. -/
theorem perturbation_xi_eq_zero_of_axis (hP : P.Spec)
    (hsym : IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hθ : ContDiff ℝ 4 fun y ↦ sol.temperature y t) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hx0 : x 0 = 0) : (perturbation P sol t).xi x = 0 := by
  set Θ : ℝ^2 → ℝ := fun x ↦ sol.temperature x t - P.temperature x with hΘ_def
  have hΘ : Boussinesq.IsEvenAxisJetField 4 Θ := by
    refine ⟨(Boussinesq.IsSmoothToBoundary.of_contDiff hθ).sub hP.evenTemperature.smooth,
      fun x hx ↦ ?_, fun x hx hx0 ↦ ?_⟩
    · have h1 := hsym.temperature_even x (le_of_lt (show 0 < x 1 from hx))
      have h2 := hP.symmetric.temperature_even x (le_of_lt (show 0 < x 1 from hx))
      simp only [Θ] at h1 ⊢
      rw [h1, h2, one_mul]
    · have h1 := hsym.temperature_axis x hx0 (le_of_lt (show 0 < x 1 from hx))
      have h2 := hP.symmetric.temperature_axis x hx0 (le_of_lt (show 0 < x 1 from hx))
      simp only [Θ] at h1 ⊢
      rw [h1, h2, sub_zero]
  change (PerturbationState.ofScalars _ Θ).xi x = 0
  rw [PerturbationState.ofScalars_xi_eqOn _ _ hx]
  exact (hΘ.partialDeriv_one (k := 3)).axis x hx hx0

/-- **From the quadrant to the upper half-plane**: a bound of a component of the perturbation on
the quadrant holds on the open upper half-plane, by the symmetry of the perturbation. -/
theorem supNormOn_perturbation_component_le (hP : P.Spec)
    (hsym : IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hθ : ContDiff ℝ 4 fun y ↦ sol.temperature y t) (i : Fin 3) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ quadrant, |(perturbation P sol t).component i y| ≤ M) :
    supNormOn upperHalfPlane ((perturbation P sol t).component i) ≤ ENNReal.ofReal M := by
  refine iSup₂_le fun x hx ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpar := perturbation_component_reflection hP hsym hθ i hx
  have hp : |componentParity i| = 1 := by fin_cases i <;> norm_num [componentParity]
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
  · have hq : coordinateReflection 0 x ∈ quadrant := by
      refine ⟨?_, ?_⟩
      · rw [coordinateReflection_apply_same]; linarith
      · rw [coordinateReflection_apply_of_ne 0 1 (by decide)]; exact hx
    have := h _ hq
    rwa [hpar, abs_mul, hp, one_mul] at this
  · have hfix : coordinateReflection 0 x = x := by
      ext j
      fin_cases j
      · change coordinateReflection 0 x 0 = x 0
        rw [coordinateReflection_apply_same, hx0, neg_zero]
      · exact coordinateReflection_apply_of_ne 0 1 (by decide) x
    rw [hfix] at hpar
    by_cases hi : i = 2
    · subst hi
      rw [show (perturbation P sol t).component 2 x = 0 from
        perturbation_xi_eq_zero_of_axis hP hsym hθ hx hx0, abs_zero]
      exact hM
    · have hc : componentParity i = -1 := by
        fin_cases i <;> simp_all [componentParity]
      rw [hc] at hpar
      have h0 : (perturbation P sol t).component i x = 0 := by linarith
      rw [h0, abs_zero]
      exact hM
  · exact h x ⟨hx0, hx⟩

end Near

/-! ### Theorems 3 and 4 -/

section Theorems

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ}

/-- **The perturbation stays within `200 E_*` of the profile** at a time `t` of the life span where
the split holds on `[0, t]` (Part I (5.124)): every component of `W(t)` is below `200 E_*` in the
sup norm of the upper half-plane. These are the first three bounds of `StaysNearProfile`, and
the continuation argument uses them for `∇θ`. Proof: `|W₁ᵢ| ≤ 100 E₄(t) < 100 E_*` (the growing
weights) and `|Ŵ₂ᵢ| < 100 E_*` (D.18) on the quadrant, and by symmetry on the upper half-plane. -/
theorem IsAdmissibleHistory.supNormOn_perturbation_lt (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
    {W₁ : ℝ → PerturbationState} {t : ℝ} (ht : t ∈ lifeSpan T)
    (hS : (⟨sol, W₁, t⟩ : SplitHistory P D).IsSplit) (j : Fin 3) :
    supNormOn upperHalfPlane ((perturbation P sol t).component j) <
      ENNReal.ofReal (200 * energyThreshold) := by
  set S : SplitHistory P D := ⟨sol, W₁, t⟩ with hS_def
  have hstar : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hT₀ : S.horizon ∈ lifeSpan T := ht
  -- the bootstrap: `E₄ < E_*` on `[0, t]`; `e` is the value of `E₄` at the time `t`
  have hlt := hS.energy_lt hP C h hT₀
  have hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold :=
    runningMax_lt ht.1 (hS.continuousOn_energy hP C h hT₀) hlt
  have hEt := hlt t ⟨ht.1, le_rfl⟩
  set e := (S.energy t).toReal with he
  have hfin : S.energy t ≠ ⊤ := (hEt.trans ENNReal.ofReal_lt_top).ne
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have heE : e < energyThreshold := ENNReal.toReal_lt_of_lt_ofReal hEt
  have hEe : energy₄ (W₁ t) (perturbation P sol t) ≤ ENNReal.ofReal e :=
    (ENNReal.ofReal_toReal hfin).symm.le
  -- (D.18): `|Ŵ₂ⱼ| < 100 E_*` on the quadrant, from the coefficient bounds (5.89) on `[0, t]`
  have hb := hS.coefficientBounds hP C h hT₀ ⟨ht.1, le_rfl⟩ hmax
  have hW₂ : ∀ j, ∀ y ∈ quadrant,
      |(finiteRankPart P D W₁ (perturbation P sol) t).component j y| < 100 * energyThreshold :=
    fun j y hy ↦ FiniteRankData.abs_duhamelSum_lt_of_bounds C ht.1 hstar
      (fun s hs ↦ (hb s hs).1) (fun s hs ↦ (hb s hs).2.1) (fun s hs ↦ (hb s hs).2.2) j hy
  -- `|W₁ⱼ| ≤ 100 e` on the quadrant: the growing-weight part of `E₄` and `μ_{g,j} φ_{g,j} ≥ 1/100`
  have hW₁ : ∀ j, ∀ y ∈ quadrant, |(W₁ t).component j y| ≤ 100 * e := fun j y hy ↦ by
    have h1 := EnergyComponent.scale_mul_abs_value_le he0 hEe (.grow j) (p := y) hy
    simp only [EnergyComponent.scale, EnergyComponent.value] at h1
    have hw : (1 / 100 : ℝ) ≤ growScale j * growWeight j y :=
      le_trans (by norm_num) (inv_sixtySeven_le_growScale_mul_growWeight j hy)
    have hpos := growWeight_pos j hy
    rw [abs_mul, abs_of_pos hpos] at h1
    nlinarith [abs_nonneg ((W₁ t).component j y)]
  -- `W = W₁ + Ŵ₂` at the time `t`, so `|Wⱼ| ≤ 100 e + 100 E_*` on the quadrant
  have hsum : ∀ j, ∀ y ∈ quadrant, |(perturbation P sol t).component j y| ≤
      100 * e + 100 * energyThreshold := fun j y hy ↦ by
    have hc : (perturbation P sol t).component j y = (W₁ t).component j y +
        (finiteRankPart P D W₁ (perturbation P sol) t).component j y := by
      rw [show W₁ t = S.remainder t from rfl, hS.eq_sub t ⟨ht.1, le_rfl⟩]
      simp only [PerturbationState.sub_component, Pi.sub_apply]
      change _ = (perturbation P sol t).component j y -
        (finiteRankPart P D W₁ (perturbation P sol) t).component j y +
          (finiteRankPart P D W₁ (perturbation P sol) t).component j y
      ring
    rw [hc]
    exact (abs_add_le _ _).trans (add_le_add (hW₁ j y hy) (hW₂ j y hy).le)
  have hM : 100 * e + 100 * energyThreshold < 200 * energyThreshold := by linarith
  -- the symmetry of the perturbation carries the bound from the quadrant to the upper half-plane
  exact (supNormOn_perturbation_component_le hP (h.symmetric ht) (h.contDiff_temperature ht) j
    (by positivity) (hsum j)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hM)

/-- The strain of the perturbation at a time `t` of the life span where the split holds on
`[0, t]`: `|c_ω(ω)| ≤ μ₆ E₄ < 100 E_*`. It gives the last two bounds of `StaysNearProfile` and
bounds `U_x(0)` in the continuation argument. Proof: `c_ω(ω)` is one of the six scalars of `E₄`,
with the scale `μ₆ = 61`, and `E₄(t) < E_*` by the bootstrap. -/
theorem IsAdmissibleHistory.abs_strainAtOrigin_lt (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
    {W₁ : ℝ → PerturbationState} {t : ℝ} (ht : t ∈ lifeSpan T)
    (hS : (⟨sol, W₁, t⟩ : SplitHistory P D).IsSplit) :
    |strainAtOrigin (perturbation P sol t).omega| < 100 * energyThreshold := by
  set S : SplitHistory P D := ⟨sol, W₁, t⟩ with hS_def
  have hT₀ : S.horizon ∈ lifeSpan T := ht
  have hEt := hS.energy_lt hP C h hT₀ t ⟨ht.1, le_rfl⟩
  set e := (S.energy t).toReal with he
  have hfin : S.energy t ≠ ⊤ := (hEt.trans ENNReal.ofReal_lt_top).ne
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have heE : e < energyThreshold := ENNReal.toReal_lt_of_lt_ofReal hEt
  have hEe : energy₄ (W₁ t) (perturbation P sol t) ≤ ENNReal.ofReal e :=
    (ENNReal.ofReal_toReal hfin).symm.le
  have h2 := abs_scalarFunctional_le he0 hEe 2
  have : scalarFunctional (W₁ t) (perturbation P sol t) 2 =
      strainAtOrigin (perturbation P sol t).omega := rfl
  rw [this] at h2
  have h61 : (scalarScale 2 : ℝ) = 61 := by norm_num [scalarScale]
  rw [h61] at h2
  have hstar : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  nlinarith

/-- **The solution stays near the profile** at a time `t` of the life span where the split holds
on `[0, t]` (Part I (5.124)): `‖W‖ < 200 E_*` (`IsAdmissibleHistory.supNormOn_perturbation_lt`)
and `|u_x(t, 0) - ū_x(0)| = |c̄_ω - c_ω(t)| = |c_ω(ω)| ≤ μ₆ E₄ < 100 E_*`. This is the closeness
of Theorems 3 and 4 at one time (`StaysNearProfile`); the blowup theorem
`finiteTimeBlowup_of_certificates` reads it at every time. Proof: the sup bound and the strain
bound (`IsAdmissibleHistory.abs_strainAtOrigin_lt`); the two equalities hold by the
normalization, with `c_l(t) = c̄_l`. -/
theorem IsAdmissibleHistory.staysNearProfile (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
    {W₁ : ℝ → PerturbationState} {t : ℝ} (ht : t ∈ lifeSpan T)
    (hS : (⟨sol, W₁, t⟩ : SplitHistory P D).IsSplit) : StaysNearProfile P sol cω t := by
  have hsup := h.supNormOn_perturbation_lt hP C ht hS
  have hc2 := h.abs_strainAtOrigin_lt hP C ht hS
  have hsplit := hS.isSplitState hP C h ht ⟨ht.1, le_rfl⟩
  have hcl := h.spatialRate_eq hP ht
  have hrate := hP.vorticityRate_eq_add_streamStrain (h.solution.normalization t ht) hcl
    (h.solution.regularity.streamFunction_spatial_contDiff ht)
  have hs : streamStrain (perturbationStream P sol t) =
      strainAtOrigin (perturbation P sol t).omega := hsplit.strain
  refine ⟨hsup 0, hsup 1, hsup 2, ?_, ?_⟩
  · have : tangentialVelocityXAtOrigin sol t - originLimit (P.velocityDeriv 0 0) =
        strainAtOrigin (perturbation P sol t).omega := by
      rw [← hs]
      have hv : P.vorticityRate = P.spatialRate / 2 + originLimit (P.velocityDeriv 0 0) := rfl
      have hω := (h.solution.normalization t ht).vorticity_rate_eq
      linarith [hrate.1]
    rw [this]
    exact hc2
  · have : P.vorticityRate - cω t = -strainAtOrigin (perturbation P sol t).omega := by
      rw [hrate.1, hs]; ring
    rw [this, abs_neg]
    exact hc2

/-! ### The continuation criterion -/

/-- The strain-free gradient tables are bounded on the quadrant: there is a number `M` that
bounds the three tables of `|U_x - U_x(0)|`, `|V_x|` and `|U_y|` at every point of the quadrant.
With the nonlinear bounds it bounds the velocity gradient while `E₄ < E_*`, which the
continuation criterion needs; two Euler estimates use it too. Proof: on the box
`[0, B.boxEdge]²` by `FiniteRankData.Spec.strainFreeGradient_bounded`, and beyond it by the
two decaying exterior temperature margins (`FarFieldCertificates.exists_exteriorGradient_le`). -/
theorem Certificates.exists_strainFreeGradient_le (hP : P.Spec) (C : Certificates P D B) :
    ∃ M : ℝ, ∀ j, ∀ x ∈ quadrant, B.forcing.strainFreeGradient j x ≤ M := by
  obtain ⟨M, hM⟩ := C.strainFreeGradient_bounded
  obtain ⟨N, hN⟩ := C.farField.exists_exteriorGradient_le (C.profileVelocity_bounds hP)
    C.forcing_nonneg (fun i x hx ↦ (mul_nonneg (abs_nonneg _) (decayWeight_pos i hx).le).trans
      (C.residual.decay i x hx))
  refine ⟨max M N, fun j x hx ↦ ?_⟩
  by_cases hfar : x ∈ farRegion B.boxEdge
  · exact (hN x hfar j).trans (le_max_right _ _)
  · have hbox : x 0 ≤ B.boxEdge ∧ x 1 ≤ B.boxEdge := by
      simpa [farRegion, hx, not_or, not_lt] using hfar
    exact (hM j x hx hbox.1 hbox.2).trans (le_max_left _ _)

/-- **The second derivatives of the stream function on the quadrant** at a time `t` of the life
span where the split holds on `[0, t]`: `ψ = (ψ - φ̄^N) + φ̄^N`, the second derivatives of the first
part are the velocity gradient `U_x`, `V_x`, `U_y` of the combined velocity, within the
strain-free gradient tables plus `|U_x(0)| ≤ |c_ω(ω)| + |c_ω(ε̄)| < 100 E_* + |c_ω(ε̄)|`, and those
of `φ̄^N` are bounded by its decay. -/
theorem IsAdmissibleHistory.abs_partialDeriv_partialDeriv_streamFunction_le (hP : P.Spec)
    (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ) {W₁ : ℝ → PerturbationState} {t : ℝ}
    (ht : t ∈ lifeSpan T) (hS : (⟨sol, W₁, t⟩ : SplitHistory P D).IsSplit) {M Cφ : ℝ}
    (hM : ∀ j, ∀ x ∈ quadrant, B.forcing.strainFreeGradient j x ≤ M)
    (hCφ : ∀ x ∈ upperHalfPlane, ‖iteratedFDeriv ℝ 2 P.numericalStream x‖ ≤ Cφ) {x : ℝ^2}
    (hx : x ∈ quadrant) (i k : Fin 2) :
    |(∂[i] (fun y ↦ (∂[k] (fun z ↦ sol.streamFunction z t)) y)) x| ≤
      M + 100 * energyThreshold + |streamStrain P.poissonErrorStream| + Cφ := by
  set S : SplitHistory P D := ⟨sol, W₁, t⟩ with hS_def
  have hT₀ : S.horizon ∈ lifeSpan T := ht
  have hxU : x ∈ upperHalfPlane := hx.2
  -- by the bootstrap, at `x` the strain-free gradient of `U` is within its tables, and
  -- `|c_ω(ω)| < 100 E_*`
  have hlt := hS.energy_lt hP C h hT₀
  have hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold :=
    runningMax_lt ht.1 (hS.continuousOn_energy hP C h hT₀) hlt
  have hN := (hS.nonlinearBounded hP C h hT₀ ⟨ht.1, le_rfl⟩ hmax).strainFreeGradient x hx
  have hc2 := h.abs_strainAtOrigin_lt hP C ht hS
  have hs : streamStrain (S.stream t) = strainAtOrigin (perturbation P sol t).omega :=
    (hS.isSplitState hP C h ht ⟨ht.1, le_rfl⟩).strain
  have hΨ : ContDiff ℝ 2 (fun z ↦ sol.streamFunction z t) :=
    h.solution.regularity.streamFunction_spatial_contDiff ht
  have hψ : ContDiffOn ℝ 2 (S.stream t) {y | 0 ≤ y 1} :=
    hΨ.contDiffOn.sub (hP.streamFunction_regular.of_le (by norm_num))
  -- `χ = ψ - φ̄^N` is the stream function of the combined velocity `U = u(ω + ε̄)`
  set χ : ℝ^2 → ℝ := fun y ↦ S.stream t y + P.poissonErrorStream y with hχ_def
  have hχ : ContDiffOn ℝ 2 χ {y | 0 ≤ y 1} :=
    hψ.add (hP.poissonErrorStream_contDiffOn.of_le (by norm_num))
  have hsub : upperHalfPlane ⊆ {y : ℝ^2 | 0 ≤ y 1} := fun y (hy : 0 < y 1) ↦ (le_of_lt hy :)
  have hφ : ContDiffOn ℝ 2 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn.of_le (by norm_num)
  have hsplitΨ : (fun z ↦ sol.streamFunction z t) = fun y ↦ χ y + P.numericalStream y := by
    funext y
    simp only [hχ_def, SplitHistory.stream, perturbationStream,
      FrozenProfile.poissonErrorStream]
    ring
  have hadd := PDE.eqOn_partialDeriv_partialDeriv_add isOpen_upperHalfPlane (hχ.mono hsub)
    (hφ.mono hsub) i k hxU
  -- the second derivatives of `φ̄^N` are at most `Cφ`
  have hφx : |(∂[i] (∂[k] P.numericalStream)) x| ≤ Cφ :=
    (abs_partialDeriv_partialDeriv_le ((hφ.mono hsub).contDiffAt
      (isOpen_upperHalfPlane.mem_nhds hxU)) i k).trans (hCφ x hxU)
  -- the second derivatives of `χ` are, up to sign, the components `U_x`, `U_y`, `V_x` of `∇U`
  have hV := streamVelocity_eqOn χ hxU
  have hU : ∀ f, P.modifiedVelocity (S.stream t) f x = streamVelocity χ f x :=
    hP.modifiedVelocity_eq hψ hx.2.le
  -- `|U_x(0)| ≤ |c_ω(ω)| + |c_ω(ε̄)| < 100 E_* + |c_ω(ε̄)|`
  have hstrain : |P.modifiedStrain (S.stream t)| <
      100 * energyThreshold + |streamStrain P.poissonErrorStream| := by
    have : P.modifiedStrain (S.stream t) =
        streamStrain (S.stream t) + streamStrain P.poissonErrorStream := rfl
    rw [this, hs]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hstar : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hcε := abs_nonneg (streamStrain P.poissonErrorStream)
  -- `χ_xy = -U_x`, and `|U_x| ≤ |U_x - U_x(0)| + |U_x(0)|`
  have hux : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] χ)) x| ≤
      M + 100 * energyThreshold + |streamStrain P.poissonErrorStream| := by
    have h1 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] χ)) x = -P.modifiedVelocity (S.stream t) .ux x := by
      rw [hU, hV.2.2.1, neg_neg]
    rw [h1, abs_neg]
    have h2 := (hN.1.trans (hM 0 x hx))
    have h3 := abs_sub_abs_le_abs_sub (P.modifiedVelocity (S.stream t) .ux x)
      (P.modifiedStrain (S.stream t))
    linarith
  -- the other second derivatives: `χ_xx = V_x`, `χ_yy = -U_y`, and `χ_yx = χ_xy`
  have hχx : |(∂[i] (∂[k] χ)) x| ≤
      M + 100 * energyThreshold + |streamStrain P.poissonErrorStream| := by
    have hvx : |(∂[(0 : Fin 2)] (∂[(0 : Fin 2)] χ)) x| ≤ M := by
      rw [← hV.2.2.2.2, ← hU]
      exact hN.2.1.trans (hM 1 x hx)
    have huy : |(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] χ)) x| ≤ M := by
      rw [show (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] χ)) x = -P.modifiedVelocity (S.stream t) .uy x by
        rw [hU, hV.2.2.2.1, neg_neg], abs_neg]
      exact hN.2.2.trans (hM 2 x hx)
    have hcomm : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] χ)) x = (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] χ)) x :=
      Boussinesq.eqOn_partialDeriv_comm (hχ.mono hsub) hxU
    fin_cases i <;> fin_cases k
    · exact hvx.trans (by linarith)
    · exact hux
    · exact (le_of_eq (congrArg abs hcomm)).trans hux
    · exact huy.trans (by linarith)
  -- `ψ = χ + φ̄^N`, and the second derivatives of the two parts add
  rw [hsplitΨ]
  change |(∂[i] (∂[k] (fun y ↦ χ y + P.numericalStream y))) x| ≤ _
  rw [hadd]
  exact (abs_add_le _ _).trans (by linarith)

/-- **The continuation integral is finite on a finite life span** (Part I, Section 5.10): for an
admissible history with `T < ∞`, `∫₀ᵀ (‖∇u(t)‖_∞ + ‖∇θ(t)‖_∞) dt < ∞`. With the continuation
criterion of local well-posedness this excludes a finite life span. Proof: at every time `t`
the split holds on `[0, t]`, so the second derivatives of the stream function are bounded on the
quadrant uniformly in `t`
(`IsAdmissibleHistory.abs_partialDeriv_partialDeriv_streamFunction_le`), on the upper half-plane
by oddness, and `|∇θ| ≤ |∇θ̄| + |(η, ξ)| < |∇θ̄| + 400 E_*`. So the integrand is bounded by a
constant, and the life span is finite. -/
theorem IsAdmissibleHistory.continuationIntegral_ne_top (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
    (hT : T ≠ ⊤) : continuationIntegral sol T ≠ ⊤ := by
  obtain ⟨M, hM⟩ := C.exists_strainFreeGradient_le hP
  obtain ⟨Cφ, hCφ⟩ := hP.numericalStream_decay
  obtain ⟨Cθ, hCθ⟩ := hP.temperature_decay
  have hα := hP.farFieldExponent_mem
  -- a decay bound `c (1 + |x|)^e` with `e ≤ 0` is at most `max c 0`, so `∇²φ̄^N` and `∇θ̄` are
  -- bounded on the upper half-plane
  have hdecay : ∀ {c e : ℝ}, e ≤ 0 → ∀ x : ℝ^2, c * (1 + ‖x‖) ^ e ≤ max c 0 := by
    intro c e he x
    have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have hr0 : 0 ≤ (1 + ‖x‖) ^ e := Real.rpow_nonneg (by linarith) e
    calc c * (1 + ‖x‖) ^ e ≤ max c 0 * (1 + ‖x‖) ^ e :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hr0
      _ ≤ max c 0 :=
          mul_le_of_le_one_right (le_max_right _ _) (Real.rpow_le_one_of_one_le_of_nonpos h1 he)
  have hφ : ∀ x ∈ upperHalfPlane, ‖iteratedFDeriv ℝ 2 P.numericalStream x‖ ≤ max Cφ 0 :=
    fun x hx ↦ (hCφ 2 (by norm_num) x hx).trans (hdecay (by push_cast; linarith [hα.2]) x)
  have hθ : ∀ x ∈ upperHalfPlane, ‖fderiv ℝ P.temperature x‖ ≤ max Cθ 0 := fun x hx ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact (hCθ 1 (by norm_num) x hx).trans (hdecay (by push_cast; linarith [hα.2]) x)
  set K₀ := M + 100 * energyThreshold + |streamStrain P.poissonErrorStream| + max Cφ 0
  set L := 200 * energyThreshold + max Cθ 0
  have hsub : upperHalfPlane ⊆ {y : ℝ^2 | 0 ≤ y 1} := fun y (hy : 0 < y 1) ↦ (le_of_lt hy :)
  -- at every time of the life span, `‖∇u‖_∞ + ‖∇θ‖_∞ ≤ 4 K₀ + 2 L`
  have hbound : ∀ t ∈ lifeSpan T,
      (⨆ x ∈ upperHalfPlane, ‖fderiv ℝ (fun y ↦ vorticityStreamVelocity sol y t) x‖ₑ) +
        (⨆ x ∈ upperHalfPlane, ‖fderiv ℝ (fun y ↦ sol.temperature y t) x‖ₑ) ≤
        ENNReal.ofReal (4 * K₀) + ENNReal.ofReal (2 * L) := by
    intro t ht
    -- the split on `[0, t]`
    obtain ⟨W₁, hS⟩ := h.exists_isSplit hP C ht
    have hΨ : ContDiff ℝ 2 (fun z ↦ sol.streamFunction z t) :=
      h.solution.regularity.streamFunction_spatial_contDiff ht
    -- the second derivatives of the stream function are at most `K₀`: on the quadrant by the
    -- theorem above, on the upper half-plane because the stream function is odd in `x₁`
    have hsec : ∀ x ∈ upperHalfPlane, ∀ i k : Fin 2,
        |(∂[i] (fun y ↦ (∂[k] (fun z ↦ sol.streamFunction z t)) y)) x| ≤ K₀ :=
      fun x hx ↦ (h.solution.stream t ht).odd.abs_partialDeriv_partialDeriv_le hΨ
        (fun y hy ↦ h.abs_partialDeriv_partialDeriv_streamFunction_le hP C ht hS hM hφ hy) hx
    have hsup := h.supNormOn_perturbation_lt hP C ht hS
    have hθt : ContDiff ℝ 4 (fun y ↦ sol.temperature y t) := h.contDiff_temperature ht
    refine add_le_add (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
    -- `|∇u|` is at most the sum of the four second derivatives of the stream function
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖fderiv ℝ (fun y ↦ vorticityStreamVelocity sol y t) x‖ ≤
          ∑ i : Fin 2, ∑ k : Fin 2,
            |(∂[i] (fun y ↦ (∂[k] (fun z ↦ sol.streamFunction z t)) y)) x| :=
        norm_fderiv_planarStreamVelocity_le x
      simp only [Fin.sum_univ_two] at h1
      linarith [hsec x hx 0 0, hsec x hx 0 1, hsec x hx 1 0, hsec x hx 1 1]
    -- `θ_x = η + θ̄_x` and `θ_y = ξ + θ̄_y`, with `|η|, |ξ| < 200 E_*` and `|∇θ̄|` bounded
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hθP : DifferentiableAt ℝ P.temperature x :=
        ((hP.temperature_regular.contDiffOn.differentiableOn (by norm_num)) x
          (hsub hx)).differentiableAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)
      have hpart : ∀ i : Fin 2, ‖(∂[i] (fun y ↦ sol.temperature y t)) x‖ ≤ L := fun i ↦ by
        have hc : (∂[i] (fun y ↦ sol.temperature y t)) x =
            (perturbation P sol t).component (i.succ) x + (∂[i] P.temperature) x := by
          have he : (perturbation P sol t).component (i.succ) x =
              (∂[i] (fun y ↦ sol.temperature y t - P.temperature y)) x := by
            fin_cases i
            · exact PerturbationState.ofScalars_eta_eqOn _ _ hx
            · exact PerturbationState.ofScalars_xi_eqOn _ _ hx
          rw [he, partialDeriv_sub ((hθt.differentiable (by norm_num)) x) hθP]
          ring
        have hw := (le_iSup₂ (f := fun y (_ : y ∈ upperHalfPlane) ↦
          ‖(perturbation P sol t).component (i.succ) y‖ₑ) x hx).trans_lt (hsup i.succ)
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (by norm_num [energyThreshold])]
          at hw
        rw [hc, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add hw.le ?_)
        rw [← Real.norm_eq_abs]
        exact (norm_partialDeriv_le_norm_fderiv i _ x).trans (hθ x hx)
      refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
      rw [Fin.sum_univ_two]
      linarith [hpart 0, hpart 1]
  -- the integral of a constant over the finite life span `[0, T)` is finite
  have hlt : ∫⁻ t in lifeSpan T, (ENNReal.ofReal (4 * K₀) + ENNReal.ofReal (2 * L)) < ⊤ := by
    rw [setLIntegral_const, HalfPlane.lifeSpan_of_ne_top hT, Real.volume_Ico]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
      ENNReal.ofReal_lt_top
  exact ((setLIntegral_mono measurable_const hbound).trans_lt hlt).ne

/-- **The solution is global** (Part I, Section 5.10): an admissible history with the
continuation criterion (if `T < ∞`, the continuation integral is infinite) has `T = ∞`. This is
the global existence of step 5 of the outline. Proof: the continuation integral stays finite on
a finite life span (`IsAdmissibleHistory.continuationIntegral_ne_top`), which contradicts the
criterion. -/
theorem IsAdmissibleHistory.lifeSpan_eq_top (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
    (hcont : T ≠ ⊤ → continuationIntegral sol T = ⊤) : T = ⊤ := by
  by_contra hT
  exact h.continuationIntegral_ne_top hP C hT (hcont hT)

/-- **Part I, Theorem 4 from the certificate bundle**: for the profile `P` with
`FrozenProfile.Spec` and the certificate bundle `C`, every admissible datum (`IsAdmissibleData`,
with compactly supported vorticity and temperature) with `E_in < E_*` has a global solution of the
normalized rescaled equations, the only one of its class, that stays admissible and near the
profile, with the finite-rank split `W = W₁ + Ŵ₂`, unique on `[0, ∞)`, and `E₄(W₁(t), W(t)) < E_*`
for all `t ≥ 0`. Local well-posedness is the theorem `wellPosedness`. The headline theorem
`finiteRankStabilityFromBounds` is this theorem with the bundle taken apart, and Theorem 3 and the
blowup theorem are proved from it. Proof: the history of `exists_admissibleHistory` is global
(`IsAdmissibleHistory.lifeSpan_eq_top`) and the only one from its data
(`isUniqueRescaledSolution`); the global split (`IsAdmissibleHistory.exists_globalSplit`,
unique by `IsFiniteRankSplit.unique`) is a split on every `[0, t]`, so the bootstrap
(`SplitHistory.IsSplit.energy_lt`) and the closeness (`IsAdmissibleHistory.staysNearProfile`)
hold at every time. -/
theorem finiteRankStability_of_certificates (hP : P.Spec) (C : Certificates P D B) :
    FiniteRankStability P D := by
  intro k α ω₀ θ₀ hk hα₀ hα₁ hD hE
  obtain ⟨T, sol, cl, cω, cθ, h, hcont⟩ := exists_admissibleHistory hP hk hα₀ hα₁ hD hE
  have hT := h.lifeSpan_eq_top hP C hcont
  subst hT
  have hlife : lifeSpan ⊤ = Ici 0 := HalfPlane.lifeSpan_top
  have hmem : ∀ t, 0 ≤ t → t ∈ lifeSpan ⊤ := fun t ht ↦ by rw [hlife]; exact ht
  obtain ⟨W₁, hsplit, huniq, heq⟩ := h.exists_globalSplit hP C rfl
  have hS : ∀ t, 0 ≤ t → (⟨sol, W₁, t⟩ : SplitHistory P D).IsSplit := fun t _ ↦
    ⟨fun m ↦ (hsplit.continuousOn_coefficient m).mono Icc_subset_Ici_self,
      fun s hs ↦ heq s hs.1⟩
  have hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0) := hlife ▸ h.solution
  refine ⟨sol, cl, cω, cθ, hsol, h.initial,
    isUniqueRescaledSolution (by omega) hsol h.initial fun t ht ↦ h.admissible t (hmem t ht),
    fun t ht ↦
    ⟨h.admissible t (hmem t ht), h.spatialRate_eq hP (hmem t ht),
      h.staysNearProfile hP C (hmem t ht) (hS t ht)⟩, W₁, hsplit, huniq, fun t ht ↦
    (hS t ht).energy_lt hP C h (hmem t ht) t ⟨ht, le_rfl⟩⟩

/-- **Part I, Theorem 3 from the certificate bundle**: the nonlinear stability of the profile.
Every admissible datum with `E_in < E_*` has a global solution of the normalized rescaled
equations, the only one of its class, that stays admissible and near the profile. The headline
theorem `stabilityFromBounds` is this theorem with the bundle taken apart. Proof:
`finiteRankStability_of_certificates`, without the split and the energy bound. -/
theorem nonlinearStability_of_certificates (hP : P.Spec) (C : Certificates P D B) :
    NonlinearStability P := by
  intro k α ω₀ θ₀ hk hα₀ hα₁ hD hE
  obtain ⟨sol, cl, cω, cθ, hsol, hinit, huniq, hnear, -⟩ :=
    finiteRankStability_of_certificates hP C k α ω₀ θ₀ hk hα₀ hα₁ hD hE
  exact ⟨sol, cl, cω, cθ, hsol, hinit, huniq, hnear⟩

end Theorems

end Boussinesq.BoundaryBlowup
