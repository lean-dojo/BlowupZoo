/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.WeightedForcing
public import BoussinesqBlowup.Boundary.Interfaces.GrowingWeightLinks
public import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Analysis.HolderGap
import BoussinesqBlowup.Boundary.FiniteRank.Bounds

/-!
# Weighted sup estimates with growing weights

## Motivation

Why is the forcing of the three components `μ_{g,i} ‖W₁ᵢ φ_{g,i}‖` of the energy `E₄` smaller than
their damping times `E_*` by the margin `λ E_*` while `E₄ ≤ E_*`? This module bounds that forcing
at every point of the quadrant by the tables of the stability condition (D.10) (step 4 of the
outline, the bootstrap; question `bb-steps`).

## The idea

Chen and Hou, Part I, Section 5.5 and Appendix D.1, (D.7)-(D.10): the weighted sup norms
`μ_{g,i} ‖W₁ᵢ φ_{g,i}‖` with the growing weights `φ_{g,i}` of (C.4) and the couplings
`μ_g = (τ₂ μ₄, τ₂, τ₂)` of (5.59). The product `W₁ᵢ φ_{g,i}` solves a transport equation with the
damping `d^num_{i,L}(φ_{g,i})` and the forcing `Fᵢ(φ_{g,i})` of the weighted modified equation
(`FrozenProfile.weightedForcing`). The forcing is a sum of pieces, and each piece is bounded at
the point `x` by a formula in the profile, the weights and tables.

* The energy `E₃` controls both `|W₁ⱼ| φⱼ` and `μ_{g,j} |W₁ⱼ| φ_{g,j}`. The better of the two
  bounds gives `|W₁ⱼ φ_{g,i}| ≤ W_{j,g,i} E₃` with the transfer weight
  `W_{j,g,i} = φ_{g,i} min(φⱼ⁻¹, (μ_{g,j} φ_{g,j})⁻¹)` of (D.8), and `μ_{g,i} W_{i,g,i} ≤ 1`.
* The linear part is the modified bad term `B_mod,i` of (5.102), bounded by `badTermBound` with
  these coupling bounds, a coefficient table of the velocity remainder of `ω₁`
  (`IsRemainderBound`) and the table of `u_A(ε̄₁)`. This is (D.7).
* The nonlinear part is bounded by the transport of the weight `𝓣_wg(U, φ_{g,i}) E`, which is not
  multiplied by `μ_{g,i}` because `μ_{g,i} |W₁ᵢ φ_{g,i}| ≤ E`; by the stretching bound of
  `N_{W₁,i}` with `|U_x(0)| ≤ μ₆ E + |u_x(ε̄)(0)|` (5.112); by the tables of `|N_{Ŵ₂,i} φᵢ|` and
  `|R_loc,i φᵢ|` times the ratio `φ_{g,i}/φᵢ`; and by the residual table of `|F̄_loc,i φ_{g,i}|`.
  This is (D.9).

Under the bootstrap assumption `E₄ ≤ E_*`, the forcing `Fᵢ(φ_{g,i})` of the weighted modified
equation is therefore bounded at every point of the quadrant by the tables `linearGrow`,
`nonlinearGrow` of the stability condition (D.10), through the formulas (D.7) and (D.9) of
`GrowingWeightLinks`; with (D.10) this is the hypothesis (A.11) of Lemma A.2 for the three
growing-weight components of `E₄`.

## Main results

* `abs_mul_growWeight_le`: `|W₁ᵢ φ_{g,j}| ≤ W_{i,g,j} E` when `E₃ ≤ E`, (D.8) (all states, all
  points of the quadrant). Its general form `abs_mul_growWeight_le_of_le` takes the two bounds
  of `W₁ᵢ` at the point as hypotheses, and `abs_mul_decayWeight_le` is `|W₁ᵢ| φᵢ ≤ E`.
* `FrozenProfile.abs_modifiedStrain_le_of_scalarEnergy`, `FrozenProfile.abs_modifiedStrain_le`:
  `|U_x(0)| ≤ μ₆ E + |u_x(ε̄)(0)|`, (5.112), from the scalar part of the energy (all profiles,
  states and streams whose strains are `c_ω(ω)` and `u_x(ε̄)(0)`).
* `growScale_mul_abs_weightedForcing_le_of_couplings`: the pointwise form of (D.7), (D.9), with the
  values of the state at one point as inputs (all profiles, velocity approximations, budgets,
  states and energy levels `E`); `growScale_mul_abs_weightedForcing_le`:
  `μ_{g,i} |Fᵢ(φ_{g,i})| ≤ μ_{g,i} (Lᵢ + NFᵢ)` with the tables of (D.10) (all split states with
  `E₄ ≤ E_*`, all tables with the hypothesis `GrowingWeightLinks`).
* `growNonlinearBound_scaleState_le`: (D.9) with the state tables scaled by `s ≥ 1` (all budgets
  whose residual table is nonnegative at the point).
* `growBudget_le`, `growBudget`: (D.10) as the hypothesis (A.11) of Lemma A.2 for the components
  `EnergyComponent.grow i`, with damping `-d^num_{i,L}(φ_{g,i})`, budget `μ_{g,i} (Lᵢ + NFᵢ)`, the
  common bound `M` of `StabilityTables` and the margin `ε₀ = λ E_*` (all split states with
  `E₄ ≤ E_*`, all tables with `InequalityCertificates` and `GrowingWeightLinks`; `growBudget` at
  every time of a history while the running maximum of `E₄` is below `E_*`).

## Relations

The transfer weight `growRatio`, the bounds `FrozenProfile.growLinearBound`, `growNonlinearBound`
and the hypothesis `GrowingWeightLinks` are defined in `Interfaces/GrowingWeightLinks.lean`. The
formulas `FrozenProfile.badTermBound`, `stretchBound`, `weightTransportBound` and the hypothesis
`VelocityApproximation.IsRemainderBound` are defined in `Interfaces/ForcingBounds.lean`, and
`InequalityCertificates`, `ResidualCertificates` in `Interfaces/Certificates.lean`. The bounds of
the pieces of the forcing are `FrozenProfile.abs_weightedForcing_le`,
`FrozenProfile.abs_modifiedBadTerm_mul_le`, `abs_stretchTerm_mul_le` and `abs_weightTransport_le`
of `Stability/WeightedForcing.lean`, which also defines `ForcingBudget.Dominates`,
`ForcingBudget.scaleState` and `IsSplitState`.

Each statement of the chain is a corollary of the one before it: `growBudget` of `growBudget_le`,
that one of `growScale_mul_abs_weightedForcing_le`, and that one of the pointwise form
`growScale_mul_abs_weightedForcing_le_of_couplings`, which is the general form.
`Stability/DecayingWeights.lean` has the same chain for the decaying weights and the axis weight.

`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` (`Stability/Bootstrap.lean`) uses `growBudget`
for three of the sixteen components of `E₄`, with the hypotheses taken from the certificate
bundle. `Stability/DecayingWeights.lean` uses `abs_mul_decayWeight_le`.
`FrozenProfile.abs_modifiedStrain_le` is used in `Stability/DecayingWeights.lean`,
`Stability/FiniteRankStability.lean`, `Stability/NonlinearTables.lean`,
`Stability/StrainForcing.lean` and `EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean`.
For 3D Euler, `EulerBlowup/Boundary/Stability/OnePointBounds.lean` uses the pointwise form,
`abs_mul_growWeight_le_of_le`, `growNonlinearBound_scaleState_le` and
`FrozenProfile.abs_modifiedStrain_le_of_scalarEnergy`. The elementary lemmas on the weights
(`decayWeight_le_growWeight`, `growWeight_pos`, `growScale_pos`, `growScale_le_one`,
`growRatio_nonneg` and `growScale_mul_growRatio_self_le_one`, which is `μ_{g,i} W_{i,g,i} ≤ 1`)
are used in many modules of `Stability/` and of `EulerBlowup/Boundary/Stability/`.
`abs_mul_growWeight_le`, `growScale_mul_abs_weightedForcing_le` and `growBudget_le` are used only
in this module.

## What stays open

No table is computed here. The final inequalities (`InequalityCertificates`), the links
(`GrowingWeightLinks`), the residual tables (`ResidualCertificates`) and the coefficient table of
the velocity remainder (`VelocityApproximation.IsRemainderBound`) are hypotheses. For the bundle
the first two are the theorems `Certificates.inequality` and `Certificates.growingWeight` of
`Stability/FarFieldGlue.lean`, and the others are the fields `NumericalBounds.residual` and
`VelocityEstimates.velocityRemainder`. In particular the bound (5.60)-(5.61) of the velocity
remainder of `ω₁` is not derived here from the velocity estimates of Part II, Lemma 2.3: its
coefficient table is a hypothesis. `Stability/RemainderTables.lean` derives the bound for the
table that the lemma gives.

That the state is split (`IsSplitState`) and that the forcing budget dominates
(`ForcingBudget.Dominates`) are hypotheses here; along a split history they are
`SplitHistory.IsSplit.isSplitState` (`Stability/SplitState.lean`) and
`SplitHistory.IsSplit.dominates` (`Stability/FiniteRankStability.lean`). That the strain of the
stream of the Poisson error is `u_x(ε̄)(0)` is a hypothesis; the bootstrap proves it from
`FrozenProfile.Spec`. That `W₁ᵢ φ_{g,i}` solves its transport equation along characteristics is
not proved here (`SplitHistory.IsSplit.solvesAlongPaths`,
`Stability/ComponentCharacteristics.lean`).

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.5, (5.57)-(5.64),
  (5.112), Appendix D.1, (D.7)-(D.10), and Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Common PDE.Hyperbolic.Transport
open scoped ENNReal

set_option linter.missingDocs true

variable {x : ℝ^2}

/-! ### The weights -/

/-- The growing parts of the weights are nonnegative. -/
theorem decayWeight_le_growWeight (i : Fin 3) (x : ℝ^2) : decayWeight i x ≤ growWeight i x := by
  have hc : ∀ k, 0 ≤ (growCoeff i k : ℝ) := by
    intro k; fin_cases i <;> fin_cases k <;> norm_num [growCoeff]
  unfold growWeight
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg (norm_nonneg _) _))

/-- The growing weights `φ_{g,i}` are positive on the quadrant. -/
theorem growWeight_pos (i : Fin 3) (hx : x ∈ quadrant) : 0 < growWeight i x :=
  (decayWeight_pos i hx).trans_le (decayWeight_le_growWeight i x)

/-- The couplings `μ_{g,i}` are positive. -/
theorem growScale_pos (i : Fin 3) : (0 : ℝ) < growScale i := by
  fin_cases i <;> norm_num [growScale]

/-- The couplings `μ_{g,i}` are at most `1`. -/
theorem growScale_le_one (i : Fin 3) : (growScale i : ℝ) ≤ 1 := by
  fin_cases i <;> norm_num [growScale]

/-- The transfer weights `W_{i,g,j}` are nonnegative on the quadrant. -/
theorem growRatio_nonneg (i j : Fin 3) (hx : x ∈ quadrant) : 0 ≤ growRatio i j x :=
  mul_nonneg (growWeight_pos j hx).le (le_min (inv_nonneg.2 (decayWeight_pos i hx).le)
    (inv_nonneg.2 (mul_pos (growScale_pos i) (growWeight_pos i hx)).le))

/-- `μ_{g,i} W_{i,g,i} ≤ 1`, Part I after (D.8). -/
theorem growScale_mul_growRatio_self_le_one (i : Fin 3) (hx : x ∈ quadrant) :
    growScale i * growRatio i i x ≤ 1 := by
  have hg := mul_pos (growScale_pos i) (growWeight_pos i hx)
  calc (growScale i : ℝ) * growRatio i i x
      ≤ growScale i * (growWeight i x * (growScale i * growWeight i x)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (growWeight_pos i hx).le) (growScale_pos i).le
    _ = 1 := by rw [← mul_assoc, mul_inv_cancel₀ hg.ne']

/-! ### Pointwise bounds from the energy -/

variable {W₁ : PerturbationState} {E : ℝ}

/-- `|W₁ᵢ| φᵢ ≤ E` on the quadrant when `E₃ ≤ E`. The estimates of the forcing in the decaying
and in the growing weights start from this pointwise bound. Proof: `‖W₁ᵢ φᵢ‖` is one of the terms
of `E₁`, and `E₁ ≤ E₃`. -/
theorem abs_mul_decayWeight_le (hE : energy₃ W₁ ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E)
    (hx : x ∈ quadrant) (i : Fin 3) : |W₁.component i x| * decayWeight i x ≤ E := by
  have h : ‖W₁.component i x * decayWeight i x‖ₑ ≤ ENNReal.ofReal E :=
    ((((enorm_le_weightedNorm hx).trans (le_iSup (fun j : Fin 3 ↦
      weightedNorm (W₁.component j) (decayWeight j)) i)).trans (le_max_left _ _)).trans
        ((le_max_left _ _).trans (le_max_left _ _))).trans hE
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hE0, abs_mul,
    abs_of_pos (decayWeight_pos i hx)] at h
  exact h

/-- `μ_{g,i} |W₁ᵢ| φ_{g,i} ≤ E` on the quadrant when `E₃ ≤ E`. -/
theorem growScale_mul_abs_mul_growWeight_le (hE : energy₃ W₁ ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E)
    (hx : x ∈ quadrant) (i : Fin 3) :
    growScale i * (|W₁.component i x| * growWeight i x) ≤ E := by
  have h : ENNReal.ofReal (growScale i) * ‖W₁.component i x * growWeight i x‖ₑ ≤
      ENNReal.ofReal E :=
    ((mul_le_mul' le_rfl (enorm_le_weightedNorm hx)).trans ((le_iSup (fun j : Fin 3 ↦
      ENNReal.ofReal (growScale j) * weightedNorm (W₁.component j) (growWeight j)) i).trans
        (le_max_right _ _))).trans hE
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (growScale_pos i).le,
    ENNReal.ofReal_le_ofReal_iff hE0, abs_mul, abs_of_pos (growWeight_pos i hx)] at h
  exact h

/-- **The transfer weights (D.8) at one point**: if `|W₁ᵢ| φᵢ ≤ E` and `μ_{g,i} |W₁ᵢ| φ_{g,i} ≤ E`
at `x`, then `|W₁ᵢ φ_{g,j}| ≤ W_{i,g,j} E` there. It is the general form of
`abs_mul_growWeight_le`; the 3D Euler estimate uses it with its own bounds at the point. Proof:
each hypothesis bounds `|W₁ᵢ|`, and the smaller of the two bounds is multiplied by `φ_{g,j}`. -/
theorem abs_mul_growWeight_le_of_le (hx : x ∈ quadrant) {i : Fin 3} {a : ℝ} (hE0 : 0 ≤ E)
    (hd' : |a| * decayWeight i x ≤ E) (hg' : growScale i * (|a| * growWeight i x) ≤ E)
    (j : Fin 3) : |a| * growWeight j x ≤ growRatio i j x * E := by
  have hd := decayWeight_pos i hx
  have hg := mul_pos (growScale_pos i) (growWeight_pos i hx)
  have h₁ : |a| ≤ (decayWeight i x)⁻¹ * E := by
    rw [inv_mul_eq_div, le_div_iff₀ hd]; exact hd'
  have h₂ : |a| ≤ (growScale i * growWeight i x)⁻¹ * E := by
    rw [inv_mul_eq_div, le_div_iff₀ hg]
    linarith
  have hmin : |a| ≤ min (decayWeight i x)⁻¹ (growScale i * growWeight i x)⁻¹ * E := by
    rw [min_mul_of_nonneg _ _ hE0]; exact le_min h₁ h₂
  calc |a| * growWeight j x
      ≤ min (decayWeight i x)⁻¹ (growScale i * growWeight i x)⁻¹ * E * growWeight j x :=
        mul_le_mul_of_nonneg_right hmin (growWeight_pos j hx).le
    _ = growRatio i j x * E := by rw [growRatio]; ring

/-- **The transfer weights (D.8)**: `|W₁ᵢ φ_{g,j}| ≤ W_{i,g,j} E` on the quadrant when `E₃ ≤ E`.
The bad term and the stretching of the `j`-th equation contain the other components `W₁ᵢ`, and
this is how the energy bounds them in the weight `φ_{g,j}`. Proof: `E₃` gives `|W₁ᵢ| φᵢ ≤ E` and
`μ_{g,i} |W₁ᵢ| φ_{g,i} ≤ E` (`abs_mul_decayWeight_le`, `growScale_mul_abs_mul_growWeight_le`);
then `abs_mul_growWeight_le_of_le`. -/
theorem abs_mul_growWeight_le (hE : energy₃ W₁ ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E)
    (hx : x ∈ quadrant) (i j : Fin 3) :
    |W₁.component i x| * growWeight j x ≤ growRatio i j x * E :=
  abs_mul_growWeight_le_of_le hx hE0 (abs_mul_decayWeight_le hE hE0 hx i)
    (growScale_mul_abs_mul_growWeight_le hE hE0 hx i) j

/-! ### The strain at the origin -/

/-- **The strain of the combined velocity (5.112) from the scalar part of the energy**: if the
strain of the stream of the full perturbation is `c_ω(ω)` and that of the Poisson-error stream is
`u_x(ε̄)(0)`, then `E_{4,0}(W₁, W) ≤ E` gives `|U_x(0)| ≤ μ₆ E + |u_x(ε̄)(0)|`; the energies with
other weights for the components of `W₁` share this scalar part. The 3D Euler estimate uses this
form, and `FrozenProfile.abs_modifiedStrain_le` is its corollary. Proof: `c_ω(ω)` is one of the
six scalars of `E_{4,0}`, with the scale `μ₆`, and `U_x(0) = c_ω(ω) + u_x(ε̄)(0)`. -/
theorem FrozenProfile.abs_modifiedStrain_le_of_scalarEnergy (P : FrozenProfile)
    {W : PerturbationState} {ψ : ℝ^2 → ℝ} (hs : streamStrain ψ = strainAtOrigin W.omega)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hE : scalarEnergy W₁ W ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E) :
    |P.modifiedStrain ψ| ≤ scalarScale 2 * E + |P.poissonStrain| := by
  have hμ : (0 : ℝ) < scalarScale 2 := by norm_num [scalarScale]
  have h : ENNReal.ofReal (|scalarFunctional W₁ W 2| / scalarScale 2) ≤ ENNReal.ofReal E :=
    (le_iSup (fun k : Fin 6 ↦ ENNReal.ofReal (|scalarFunctional W₁ W k| / scalarScale k)) 2).trans
      hE
  rw [ENNReal.ofReal_le_ofReal_iff hE0, div_le_iff₀ hμ] at h
  have hω : |strainAtOrigin W.omega| ≤ scalarScale 2 * E := by
    rw [mul_comm]; exact h
  rw [modifiedStrain, hs, hε]
  exact (abs_add_le _ _).trans (add_le_add hω le_rfl)

/-- **The strain of the combined velocity (5.112)** from `E₄ ≤ E`: if the strain of the stream of
the full perturbation is `c_ω(ω)` and that of the Poisson-error stream is `u_x(ε̄)(0)`, then
`|U_x(0)| ≤ μ₆ E + |u_x(ε̄)(0)|`. This is the bound `a` of `|U_x(0)|` in the nonlinear bound (D.9)
and in the other estimates of the stretching by `U_x(0)`. Proof: the scalar part of `E₄` is at
most `E₄`; then `FrozenProfile.abs_modifiedStrain_le_of_scalarEnergy`. -/
theorem FrozenProfile.abs_modifiedStrain_le (P : FrozenProfile) {W : PerturbationState}
    {ψ : ℝ^2 → ℝ} (hs : streamStrain ψ = strainAtOrigin W.omega)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E) :
    |P.modifiedStrain ψ| ≤ scalarScale 2 * E + |P.poissonStrain| :=
  P.abs_modifiedStrain_le_of_scalarEnergy hs hε ((le_max_right _ _).trans hE) hE0

/-! ### The growing-weight forcing and the stability condition (D.10) -/

section Forcing

variable {P : FrozenProfile} {A : VelocityApproximation} {br : ResidualBudget}
  {bf : ForcingBudget} {bs : StabilityTables} {W₁ W W₂ R : PerturbationState} {ψ₁ ψ : ℝ^2 → ℝ}

/-- **The growing-weight forcing at one point, (D.7) and (D.9)**: at a point `x` of the quadrant,
for `W = W₁ + Ŵ₂` with components differentiable within the closed upper half-plane at `x`, the
defect `κᵢ = 0` and `D²ᵢWᵢ(0) = D²ᵢŴ₂,ᵢ(0)`, if at `x` the couplings
`|W₁ⱼ| φ_{g,i} ≤ W_{j,g,i} E` hold, the velocity remainder of `ω₁` is within `c_f E`,
`|U_x(0)| ≤ a` and the forcing budget dominates, then
`μ_{g,i} |Fᵢ(φ_{g,i})| ≤ μ_{g,i} Lᵢ(φ_{g,i}) + μ_{g,i} NFᵢ(φ_{g,i})`, the bounds (D.7) and (D.9)
at the level `E`. Only values at `x` enter. So any energy that controls these values gives the
bound: it is the general form of the growing-weight estimate, and the 3D Euler estimate uses it
with scaled tables. Proof: the forcing is at most the sum of its pieces
(`FrozenProfile.abs_weightedForcing_le`), and each piece is within its part of (D.7) or (D.9). -/
theorem growScale_mul_abs_weightedForcing_le_of_couplings (hR : ResidualCertificates P A br)
    {E a : ℝ} (hE0 : 0 ≤ E) (hWs : W = W₁ + W₂) (hx : x ∈ quadrant)
    (hW₁ : ∀ j, DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) {i : Fin 3}
    (hκ : P.jetDefect A W W₂ ψ i = 0) (hJ : W.originJet i = W₂.originJet i)
    (hX : ∀ j, |W₁.component j x| * growWeight i x ≤ growRatio j i x * E)
    (hc : ∀ f, |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ bf.vorticityVelocity f x * E)
    (ha : |P.modifiedStrain ψ| ≤ a) (hB : bf.Dominates P A W₂ R ψ x) :
    growScale i * |P.weightedForcing A W₁ W W₂ R ψ₁ ψ (growWeight i) i x| ≤
      growScale i * P.growLinearBound bf E i x + growNonlinearBound br bf a E i x := by
  have hρ := growWeight_pos i hx
  have hφ := decayWeight_pos i hx
  have hμ := growScale_pos i
  -- the forcing is at most the sum of its pieces
  have hmain := P.abs_weightedForcing_le A (R := R) (ψ₁ := ψ₁) hWs hx.2.le hW₁ hW₂ hρ.le hκ hJ
  -- (D.7): the modified bad term
  have hK : ∀ f, |f.supWeight x * P.modifiedRemainder A W₁.omega ψ₁ f x| ≤
      bf.vorticityVelocity f x * E + bf.poissonVelocity f x := by
    intro f
    have he : P.modifiedRemainder A W₁.omega ψ₁ f x = A.remainder W₁.omega ψ₁ f x +
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x := rfl
    rw [he, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hc f) (hB.poissonVelocity f))
  have hlin : |(P.modifiedBadTerm A W₁ ψ₁).component i x| * growWeight i x ≤
      P.growLinearBound bf E i x :=
    P.abs_modifiedBadTerm_mul_le A W₁ ψ₁ hx hρ.le hX hK i
  -- (D.9): the stretching `N_{W₁}`
  have hst := abs_stretchTerm_mul_le (k := fun j ↦ bf.strainFreeGradient j x) hρ.le ha
    hB.strainFreeGradient hX i
  -- the finite-rank nonlinearity and the residual operator, from the decaying weight
  have hratio : ∀ {a b : ℝ}, |a| * decayWeight i x ≤ b →
      |a| * growWeight i x ≤ growWeight i x / decayWeight i x * b := fun h ↦
    abs_mul_le_div_mul_of_abs_mul_le hφ hρ.le h
  have hN := hratio (hB.finiteRankNonlinear i)
  have hRo := hratio (hB.residualOperator i)
  -- the local residual, with its own table in the growing weight
  have hF := hR.grow i x hx
  -- the transport of the weight
  have hT := abs_weightTransport_le (ρ := growWeight i) (r := fun j ↦ bf.transportRatio j x)
    (Uu := P.modifiedVelocity ψ .u x)
    (Uv := P.modifiedVelocity ψ .v x) hx hB.transportRatio
  have hT0 := (abs_nonneg _).trans hT
  -- `μ_{g,i} |W₁ᵢ φ_{g,i}| ≤ μ_{g,i} W_{i,g,i} E ≤ E`: the transport term needs no factor `μ_{g,i}`
  have hW : growScale i * |W₁.component i x * growWeight i x| ≤ E := by
    rw [abs_mul, abs_of_pos hρ]
    calc growScale i * (|W₁.component i x| * growWeight i x)
        ≤ growScale i * (growRatio i i x * E) := mul_le_mul_of_nonneg_left (hX i) hμ.le
      _ = growScale i * growRatio i i x * E := by ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right (growScale_mul_growRatio_self_le_one i hx) hE0
      _ = E := one_mul E
  have hTW : growScale i * (|(P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] (growWeight i)) x +
        P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] (growWeight i)) x) / growWeight i x| *
        |W₁.component i x * growWeight i x|) ≤
      weightTransportBound (fun j ↦ bf.transportRatio j x) (growWeight i) x * E := by
    calc _ = |(P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] (growWeight i)) x +
          P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] (growWeight i)) x) / growWeight i x| *
          (growScale i * |W₁.component i x * growWeight i x|) := by ring
      _ ≤ _ := mul_le_mul hT hW (by positivity) hT0
  calc growScale i * |P.weightedForcing A W₁ W W₂ R ψ₁ ψ (growWeight i) i x|
      ≤ growScale i * (|(P.modifiedBadTerm A W₁ ψ₁).component i x| * growWeight i x +
          |(stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component i x| *
            growWeight i x +
          |(P.modifiedNonlinearTerm W₂ ψ).component i x| * growWeight i x +
          |(P.localResidual A).component i x| * growWeight i x +
          |(P.localResidualOperator R W₂).component i x| * growWeight i x) +
        growScale i * (|(P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] (growWeight i)) x +
          P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] (growWeight i)) x) / growWeight i x| *
          |W₁.component i x * growWeight i x|) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hmain hμ.le
    _ ≤ growScale i * P.growLinearBound bf E i x +
        (weightTransportBound (fun j ↦ bf.transportRatio j x) (growWeight i) x * E +
          growScale i * (stretchBound a (fun j ↦ bf.strainFreeGradient j x)
              (fun j ↦ growRatio j i x * E) i +
            growWeight i x / decayWeight i x *
              (bf.finiteRankNonlinear i x + bf.residualOperator i x) + br.grow i x)) := by
        linarith [mul_le_mul_of_nonneg_left hlin hμ.le, mul_le_mul_of_nonneg_left hst hμ.le,
          mul_le_mul_of_nonneg_left hN hμ.le, mul_le_mul_of_nonneg_left hRo hμ.le,
          mul_le_mul_of_nonneg_left hF hμ.le]
    _ = _ := by rw [growNonlinearBound]

/-- **The growing-weight forcing (D.7), (D.9)**: under the bootstrap assumption `E₄ ≤ E_*`, for a
split state, at a point of the quadrant where the forcing budget dominates the nonlinear and error
pieces, the forcing of the weighted modified equation for `W₁ᵢ φ_{g,i}` satisfies
`μ_{g,i} |Fᵢ(φ_{g,i})| ≤ μ_{g,i} (Lᵢ(φ_{g,i}) + NFᵢ(φ_{g,i}))` with the tables of (D.10). The inputs
are the growing-weight links, the residual certificates (the table `|F̄_loc,i φ_{g,i}|`), a
coefficient table for the velocity remainder of `ω₁` (`IsRemainderBound`), and the
identification `u_x(ε̄)(0)` of the strain of the Poisson-error stream. This is the first of the
three inequalities of (A.11) for the
growing-weight components. Proof: the pointwise form at the level `E_*`, where the energy gives
the couplings (`abs_mul_growWeight_le`), the bound of the velocity remainder and
`|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|`; then the tables dominate the bounds (D.7) and (D.9). -/
theorem growScale_mul_abs_weightedForcing_le (hR : ResidualCertificates P A br)
    (hL : GrowingWeightLinks P br bf bs) (hc : A.IsRemainderBound bf.vorticityVelocity)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hx : x ∈ quadrant) (hB : bf.Dominates P A W₂ R ψ x) (i : Fin 3) :
    growScale i * |P.weightedForcing A W₁ W W₂ R ψ₁ ψ (growWeight i) i x| ≤
      growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x) := by
  set E : ℝ := (energyThreshold : ℝ)
  have hE0 : 0 ≤ E := by norm_num [E, energyThreshold]
  have hE₃ : energy₃ W₁ ≤ ENNReal.ofReal E := (le_max_left _ _).trans hE
  have h := growScale_mul_abs_weightedForcing_le_of_couplings hR hE0 hS.add hx
    (hS.differentiable₁ x hx) (hS.differentiable₂ x hx) (hS.jetDefect i)
    (congrFun hS.originJet i) (fun j ↦ abs_mul_growWeight_le hE₃ hE0 hx j i)
    (fun f ↦ hc W₁ ψ₁ E hE0 hS.odd hS.stream hE₃ x hx f)
    (P.abs_modifiedStrain_le hS.strain hε hE hE0) hB
  have h₁ := mul_le_mul_of_nonneg_left (hL.linear i x hx) (growScale_pos i).le
  have h₂ := hL.nonlinear i x hx
  linarith

/-- **The nonlinear bound (D.9) with the state tables scaled by `s ≥ 1`** is at most `s` times
the bound, at a point of the quadrant where the residual table is nonnegative, for `a ≥ 0` and
`E ≥ 0`. The 3D Euler estimate uses it, where the forcing budget dominates only after its state
tables are scaled (`Certificates.growScale_mul_abs_weightedForcing_le_relaxed`). Proof: the four
state tables enter linearly, while the strain coefficient `a ≥ 0` and the residual table, which do
not scale, are nonnegative. -/
theorem growNonlinearBound_scaleState_le {s a E : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (hE0 : 0 ≤ E)
    (hx : x ∈ quadrant) {i : Fin 3} (hbr : 0 ≤ br.grow i x) :
    growNonlinearBound br (bf.scaleState s) a E i x ≤ s * growNonlinearBound br bf a E i x := by
  have hX : ∀ j, 0 ≤ growRatio j i x * E := fun j ↦ mul_nonneg (growRatio_nonneg j i hx) hE0
  have hst := stretchBound_smul_le (k := fun j ↦ bf.strainFreeGradient j x) hs ha hX i
  have hbr' : br.grow i x ≤ s * br.grow i x := le_mul_of_one_le_left hbr hs
  have hμ := growScale_pos i
  simp only [growNonlinearBound, ForcingBudget.scaleState, weightTransportBound_smul]
  have e : growWeight i x / decayWeight i x *
      (s * bf.finiteRankNonlinear i x + s * bf.residualOperator i x) =
      s * (growWeight i x / decayWeight i x *
        (bf.finiteRankNonlinear i x + bf.residualOperator i x)) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hst hμ.le, mul_le_mul_of_nonneg_left hbr' hμ.le]

/-- **(D.10) as the hypothesis (A.11) of Lemma A.2 for the growing-weight components**: in the
situation of `growScale_mul_abs_weightedForcing_le`, with the final inequalities, the budget
`H = μ_{g,i} (linearGrow + nonlinearGrow)` satisfies `μ_{g,i} |Fᵢ(φ_{g,i})| ≤ H`, `H ≤ M` for the
common bound `M` of the tables, and `H ≤ -d^num_{i,L}(φ_{g,i}) E_* - λ E_*`. These are the three
inequalities that Lemma A.2 asks of a component at one point. Proof: the first is
`growScale_mul_abs_weightedForcing_le`; the second holds because `μ_{g,i} ≤ 1` and the tables
are bounded by `M`; the third is (D.10), with the damping table above the damping coefficient. -/
theorem growBudget_le {rate : ℝ} (hI : InequalityCertificates P rate bs)
    (hR : ResidualCertificates P A br) (hL : GrowingWeightLinks P br bf bs)
    (hc : A.IsRemainderBound bf.vorticityVelocity)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hx : x ∈ quadrant) (hB : bf.Dominates P A W₂ R ψ x) (i : Fin 3) :
    growScale i * |P.weightedForcing A W₁ W W₂ R ψ₁ ψ (growWeight i) i x| ≤
        growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x) ∧
      growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x) ≤ bs.offDiagonalBound ∧
      growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x) ≤
        -P.dampingCoefficient i (growWeight i) x * energyThreshold - rate * energyThreshold := by
  have h := growScale_mul_abs_weightedForcing_le hR hL hc hε hS hE hx hB i
  have hμ := growScale_pos i
  have hLN : 0 ≤ bs.linearGrow i x + bs.nonlinearGrow i x := by
    have := (mul_nonneg hμ.le (abs_nonneg _)).trans h
    exact nonneg_of_mul_nonneg_right (by linarith) hμ
  refine ⟨h, ?_, ?_⟩
  · calc growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x)
        ≤ 1 * (bs.linearGrow i x + bs.nonlinearGrow i x) :=
          mul_le_mul_of_nonneg_right (growScale_le_one i) hLN
      _ ≤ bs.offDiagonalBound := by rw [one_mul]; exact (hI.bounded.1 i x hx).2
  · have hg := hI.grow i x hx
    have hd := hI.dampGrow_le i x hx
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    linarith [mul_le_mul_of_nonneg_right hd hE0]

/-- **The growing-weight components of `E₄` in the bootstrap (A.11)**: if at every time of
`[0, T]` at which the running maximum of `E₄` is below `E_*` the state is split and the forcing
budget dominates on the quadrant, then for the components `EnergyComponent.grow i` the forcing of
`FrozenProfile.weightedForcing`, the damping `-d^num_{i,L}(φ_{g,i})` and the budget
`μ_{g,i} (linearGrow + nonlinearGrow)` satisfy the hypothesis `hbudget` of
`energy₄_lt_of_bootstrap_of_pos` (Lemma A.2 for `E₄`), with the common bound
`M = offDiagonalBound` and the margin `ε₀ = λ E_*`. The bootstrap
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` uses it for three of the sixteen components
of `E₄`. Proof: at such a time `E₄ ≤ E_*`, so `growBudget_le` applies at every point of the
quadrant. -/
theorem growBudget {rate : ℝ} (hI : InequalityCertificates P rate bs)
    (hR : ResidualCertificates P A br) (hL : GrowingWeightLinks P br bf bs)
    (hc : A.IsRemainderBound bf.vorticityVelocity)
    (hε : streamStrain P.poissonErrorStream = P.poissonStrain)
    {W₁ W W₂ R : ℝ → PerturbationState} {ψ₁ ψ : ℝ → ℝ^2 → ℝ} {T : ℝ}
    (hstate : ∀ t ∈ Icc 0 T,
      runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t < ENNReal.ofReal energyThreshold →
        IsSplitState P A (W₁ t) (W t) (W₂ t) (ψ₁ t) (ψ t) ∧
          ∀ x ∈ quadrant, bf.Dominates P A (W₂ t) (R t) (ψ t) x) :
    ∀ t ∈ Icc 0 T,
      runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t < ENNReal.ofReal energyThreshold →
        ∀ (i : Fin 3), ∀ x ∈ (EnergyComponent.grow i).domain,
          (EnergyComponent.grow i).scale *
              |P.weightedForcing A (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) (growWeight i) i x| ≤
            growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x) ∧
          growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x) ≤ bs.offDiagonalBound ∧
          growScale i * (bs.linearGrow i x + bs.nonlinearGrow i x) ≤
            -P.dampingCoefficient i (growWeight i) x * energyThreshold -
              rate * energyThreshold := by
  intro t ht hmax i x hx
  obtain ⟨hS, hB⟩ := hstate t ht hmax
  have hE : energy₄ (W₁ t) (W t) ≤ ENNReal.ofReal energyThreshold :=
    ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ energy₄ (W₁ s) (W s)) t
      ⟨ht.1, le_rfl⟩).trans hmax.le)
  exact growBudget_le hI hR hL hc hε hS hE hx (hB x hx) i

end Forcing

end Boussinesq.BoundaryBlowup
