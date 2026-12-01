/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.NonlinearModes
public import EulerBlowup.Boundary.Stability.Bootstrap
public import BoussinesqBlowup.Boundary.Stability.NonlinearModes
public import BoussinesqBlowup.Boundary.Stability.StrainForcing
public import BoussinesqBlowup.Boundary.FiniteRank.CoefficientBounds

/-!
# Bounds of the finite-rank part of the Euler split

## Motivation

How large is the finite-rank part `Ŵ₂` of the Euler perturbation while the bootstrap assumption
holds, and is its vorticity Lipschitz on bounded sets? The closing of the bootstrap needs a sup
bound of `Ŵ₂` for the closeness `|W| < 200 E_*` of Theorem 5 and a Lipschitz bound of `ω̂₂` for
the continuation of the solution. This module proves both (step 4 of the Euler outline; the
closing of step 5 uses them; questions `bb-steps` and `bb-euler`).

## The idea

The finite-rank part `Ŵ₂(t) = ∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` of the Euler split (Part I (6.89))
carries the modified coefficients `b_m` of (6.89)-(6.90): the strain `u_x(φ₁)(0)` of the 3D
velocity of `ω₁`, the functionals `aᵢ(Ω(ω₁))` of the velocity approximation at the main source
`Ω(ω₁)` of (6.40), and the coefficients `a^E_nl,k` of the nonlinear modes. The modes `F̂_m` are
those of the Boussinesq finite-rank data, so a bound of the coefficients gives a bound of `Ŵ₂`,
as for Boussinesq. The closing of the bootstrap (Part I, Section 6.5) uses two bounds of it.

The sup bound is the Euler form of (5.123) and (D.18). The coefficients of the Euler split exceed
the Boussinesq group bounds of (5.88) by `O(δ)`, where `δ` bounds `C_l (1 + S)` along a supported
history. The strain mode `u_x(φ₁)(0)` is within `K δ` of the two-dimensional strain `c_ω(ω₁)`,
which obeys (5.81), `|c_ω(ω₁)| ≤ μ₅ E_{4,m}`, with the components of `E_{4,m}`. The modes of the
velocity approximation `aᵢ(Ω(ω₁))` are within `cᵢ K δ` of `aᵢ(ω₁)`, and
`|aᵢ(ω₁)| ≤ cᵢ E₃(ω₁, 0, 0)` with `E₃(ω₁, 0, 0) ≤ E_{4,m}`. Both errors come from the difference
between the main source `Ω(ω₁)` of the 3D stream and `ω₁` ((6.42), (6.43) and Section 6.4.6): it
is of size `C_l S'` for the support radius `S'` of `ω₁`, and `C_l S' ≲ δ`. The nonlinear modes are
within `C_M (δ + ν^{-γ})` of the Boussinesq functionals `a_nl,k(W)`, which are below `γ_k E_*` by
(5.83). The hypothesis (D.18) is a strict inequality at each point of the quadrant, with no
uniform margin, so the bound `100 E_*` of Boussinesq is not available for coefficients that are
larger by `O(δ)`. At the level `(133/100) E_*` the corrections are absorbed for small `δ` and
large `ν`, and (D.18) at that level gives `|Ŵ₂| < 133 E_*` on the quadrant. With
`|W₁| ≤ 67 E_{4,m}` this keeps `|W| < 200 E_*` of Theorem 5.

For the Lipschitz bound take a separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}` of the
modes. Then `ω̂₂(t) = ∑_{m,k} (∫₀ᵗ b_m(s) φ_{mk}(t - s) ds) ω_{mk}`. The time coefficients
`φ_{mk}` are bounded on `[0, T]`, the coefficients of the split obey `|b_m| ≤ A_m` under the
bootstrap assumption, and the spatial vorticities `ω_{mk}` are `C³`, hence Lipschitz on balls. So
on every ball `ω̂₂(t)` is Lipschitz with one constant for all parameters and all times up to a
given time. The constant depends on that time, because this argument bounds the time coefficients
on bounded intervals only; the continuation argument of the closing only needs bounded intervals
of time.

## Main results

* `FiniteRankBound P D χ ν₂ ν₁` (a definition): for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, bootstrap history
  and time `t` of its horizon, under `E_{4,m} < E_*` on `[0, t]` and (6.91) on `[0, t)`, every
  component of `Ŵ₂(t)` is below `133 E_*` on the quadrant.
* `exists_finiteRankBound`: `FiniteRankBound` holds from some threshold `ν₁' ≥ ν₁` on (all
  profiles with `P.Spec`, all data and budgets with the bundle and the vorticity budgets of the
  modes, all bootstrap histories, given the residual-jet estimate; the threshold exists and is
  chosen before `ν`, `δ`, the history and the time).
* `FiniteRankLipschitz P D χ ν₂ ν₁` (a definition) and `exists_finiteRankLipschitz`: for every
  radius `R` and time `T'` there is `L` with `|ω̂₂(t, x) - ω̂₂(t, z)| ≤ L |x - z|` for
  `|x|, |z| ≤ R` and `t ≤ T'`, under the same bootstrap assumption (all profiles with `P.Spec`,
  all data and budgets with the bundle, all supported histories; `L` and the threshold exist and
  are chosen before `ν`, `δ`, the history and the time).
* `exists_remainder_comparison`: at a time with `E_{4,m} ≤ E_*`, `|u_x(φ₁)(0) - c_ω(ω₁)| ≤ K δ`,
  `‖Ω(ω₁) - ω₁‖_{X₁} ≤ K δ` and `|aᵢ(Ω(ω₁)) - aᵢ(ω₁)| ≤ cᵢ K δ` (all profiles with `P.Spec`, all
  data and budgets with the bundle, all supported histories; `K` and the threshold exist and are
  chosen before `ν`, `δ`, the history and the time).
* `exists_abs_coefficient_le_of_bootstrap`: at such a time `|u_x(φ₁)(0)| ≤ μ₅ E_* + K δ` and
  `|aᵢ(Ω(ω₁))| ≤ cᵢ (E_* + K δ)`, the group bounds of (5.88) up to `O(δ)` (the same scope).
* `energy₃_vorticity_le_modifiedEnergy₄`: `E₃(ω₁, 0, 0) ≤ E_{4,m}(W₁, W)` (all states, all `ν`).
* `abs_strainAtOrigin_le_of_modifiedEnergy₄`: (5.81) for `E_{4,m}`, `|c_ω(ω₁)| ≤ μ₅ E` (all data
  and budgets with the bundle, all states with `E_{4,m}(W₁, W) ≤ E` and an integrable strain
  integrand).
* `SplitHistory.IsSupportedHistory.abs_nonlinearFunctional_le` and
  `SplitHistory.IsSupportedHistory.abs_nonlinearFunctional_lt`: (5.83) for the perturbation at a
  time with `E_{4,m} ≤ E_*`, in the sharp form and with the coefficients `γ_k` (all supported
  histories).

`FiniteRankBound.mono` and `FiniteRankLipschitz.mono` enlarge the threshold. The lemmas
`abs_omega_le_div_strainWeight_of_modifiedEnergy₄`, `runningMax_mono` and
`exists_abs_sub_le_of_contDiff` are auxiliary.

## Relations

The split, the coefficients `SplitHistory.coefficient` and the histories are those of
`SplitHistory.lean`, and `E_{4,m}` is `modifiedEnergy₄` (`ModifiedEnergy.lean`). The comparisons
apply `exists_abs_rescaledStrain_sub_strainAtOrigin_le` (`Velocity/StrainComparison.lean`) and
`exists_sourceNorm_mainSource_sub_le` (`Velocity/MainTermsNorm.lean`) to `ω₁` in the weighted
class (`SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted`, `FiniteRankVorticity.lean`).
The bound (5.81) is `StrainCertificates.abs_strainAtOrigin_le_of_bounds`
(`BoussinesqBlowup/Boundary/Stability/StrainForcing.lean`) and the sharp form of (5.83) is
`abs_nonlinearFunctional_le_of_scalar` (`BoussinesqBlowup/Boundary/Stability/NonlinearModes.lean`),
both with the scalar components of `E_{4,m}` (`abs_scalarFunctional_le_of_modifiedEnergy₄`,
`Bootstrap.lean`). `exists_finiteRankBound` uses `exists_modesEstimate` (`NonlinearModes.lean`)
for the nonlinear modes and `FiniteRankData.abs_duhamelSum_lt_of_bounds`
(`BoussinesqBlowup/Boundary/FiniteRank/CoefficientBounds.lean`), the bound (D.18) at a general
level `E`; the Boussinesq bound `100 E_*` is its case `E = E_*`. `exists_finiteRankLipschitz` uses
`exists_abs_coefficient_le` and `SplitHistory.IsSupportedHistory.abs_nonlinearCoefficient_le`
(`FiniteRankVorticity.lean`).

`exists_closing_of_certificates` (`Closing.lean`) applies `exists_finiteRankBound` and
`exists_finiteRankLipschitz`. `exists_isGlobalWallSolution` (`Closing.lean`) takes
`FiniteRankBound` and `FiniteRankLipschitz` as hypotheses: the first gives the closeness to the
profile (`SplitHistory.IsBootstrapHistory.exists_abs_perturbation_le`, `Conclusions.lean`, with
`abs_component_le_of_modifiedEnergy₄` of `Closeness.lean`), the second the Hölder bound of
`ω - ω̄₀` on a finite life span. `exists_remainder_comparison` gives the fields `source`,
`linearModes` and `remainderStrain` of `InnerComparisons` (`exists_remainderComparisons`,
`InnerComparisons.lean`). `exists_hasScalarEvolution_isScalarBound` (`ScalarBounds.lean`) uses it
and `exists_abs_coefficient_le_of_bootstrap`, which `exists_abs_coefficient_le_mul`
(`PlanarTables.lean`) uses too. `energy₃_vorticity_le_modifiedEnergy₄` is used in
`FarXiLinear.lean`, `OnePointBounds.lean`, `PlanarTables.lean`, `PlanarTail.lean` and
`TwoPointBounds.lean`, and `abs_strainAtOrigin_le_of_modifiedEnergy₄` in `ScalarBounds.lean` and
`StrainForcingEstimate.lean`. `exists_modifiedEnergy₄_lt_of_certificates`
(`NonlinearStability.lean`) uses `SplitHistory.IsSupportedHistory.abs_nonlinearFunctional_le` and
`runningMax_mono`. No other module uses
`SplitHistory.IsSupportedHistory.abs_nonlinearFunctional_lt`.

`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le` (`FiniteRankSpan.lean`) bounds the
derivatives of `Ŵ₂` through order four on the closed upper half-plane, uniformly in time, by a
different argument. The closing uses the Lipschitz bound of this module.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses. `exists_finiteRankBound` also takes
the vorticity budgets of the modes (`ModeVorticityCertificates`, the field `modeVorticity` of
`CylinderCertificates`) and the residual-jet estimate `ResidualJetEstimate`; the latter is proved
by `residualJetEstimate_of_identity` (`ResidualJets.lean`) with
`residualJetIdentity_of_certificates` (`JetIdentity.lean`), and `exists_closing_of_certificates`
supplies it. The constants `K`, `L` and the thresholds are not computed. The sup bound is
`133 E_*` and not the `100 E_*` of (D.18), because the margin of (D.18) is not uniform. The
Lipschitz constant depends on the time bound `T'`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.89)-(6.92) and Section 6.5.
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The parts of `E_{4,m}` of the vorticity of `W₁` -/

/-- **`E₃(ω₁, 0, 0) ≤ E_{4,m}(W₁, W)`** for all states `W₁`, `W` and all `ν`. It matters because
the functionals of the velocity approximation are bounded by `cᵢ E₃(ω₁, 0, 0)`
(`VelocityCertificates.functional_le`), so a bound of `E_{4,m}` bounds them. Proof: the
components of `E₃` of the vorticity part are the components of index `0` of `E_{4,m}` (the
decaying and growing weights, the Hölder seminorm with `μ_{h,1} = τ₁⁻¹` and the axis term), and
the others vanish. -/
theorem energy₃_vorticity_le_modifiedEnergy₄ (ν : ℝ) (W₁ W : PerturbationState) :
    energy₃ ⟨W₁.omega, 0, 0⟩ ≤ modifiedEnergy₄ ν W₁ W := by
  set Em := modifiedEnergy₄ ν W₁ W with hEm
  -- the four terms of `E_{4,m}` with the vorticity of `W₁`: the decaying weight, the growing
  -- weight, the Hölder seminorm and the axis term
  have hdec : weightedNorm W₁.omega (decayWeight 0) ≤ Em := by
    have h := (le_iSup (fun i : Fin 2 ↦ weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i))) 0).trans
      ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ Em)
    simpa using h
  have hgro : ENNReal.ofReal (growScale 0) * weightedNorm W₁.omega (growWeight 0) ≤ Em := by
    have h := (le_iSup (fun i : Fin 2 ↦ ENNReal.ofReal (growScale (Fin.castLE (by norm_num) i)) *
      weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
        (growWeight (Fin.castLE (by norm_num) i))) 0).trans
      ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ Em)
    simpa using h
  have hhol : ENNReal.ofReal (holderScale 0) * weightedHolder 0 W₁.omega ≤ Em := by
    have h := (le_iSup (fun i : Fin 3 ↦ ENNReal.ofReal (holderScale i) *
      weightedHolder i (W₁.component i)) 0).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) : _ ≤ Em)
    simpa using h
  have hax : ENNReal.ofReal (√2 / holderCoupling) * weightedNorm W₁.omega axisWeight ≤ Em :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  -- every term of `E₃(ω₁, 0, 0)` is one of these four or vanishes
  simp only [energy₃, energy₂, energy₁]
  refine max_le (max_le (max_le (iSup_le fun i ↦ ?_) ?_) (iSup_le fun i ↦ ?_))
    (iSup_le fun i ↦ ?_)
  · fin_cases i
    · exact hdec
    · simp [PerturbationState.component, weightedNorm_zero]
    · simp [PerturbationState.component, weightedNorm_zero]
  · rw [mul_max_of_nonneg _ _ zero_le]
    refine max_le ?_ ?_
    · have h : ENNReal.ofReal (1 / holderCoupling) = ENNReal.ofReal (holderScale 0) := by
        norm_num [holderCoupling, holderScale]
      rw [h]
      exact hhol
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num [holderCoupling])]
      have h : (1 / holderCoupling : ℝ) * √2 = √2 / holderCoupling := by ring
      rw [h]
      exact hax
  · fin_cases i
    · exact hhol
    · simp [PerturbationState.component, weightedHolder_zero]
    · simp [PerturbationState.component, weightedHolder_zero]
  · fin_cases i
    · exact hgro
    · simp [PerturbationState.component, weightedNorm_zero]
    · simp [PerturbationState.component, weightedNorm_zero]

/-- The pointwise bound (5.65) of the vorticity of `W₁` from `E_{4,m}(W₁, W) ≤ E`:
`|ω₁| ≤ E / φ_{M,1}` on the quadrant, `φ_{M,1} = max(φ₁, μ_{g,1} φ_{g,1})`. -/
theorem abs_omega_le_div_strainWeight_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {y : ℝ^2}
    (hy : y ∈ quadrant) : |W₁.omega y| ≤ E / strainWeight 0 y := by
  have hle : ∀ (c : EnergyComponent) (p : c.Point), p ∈ innerDomain ν c →
      c.scale * |c.value W₁ W p| ≤ E := fun c p hp ↦ by
    have h1 := (le_innerEnergy (W₁ := W₁) (W := W) c hp).trans
      ((le_max_left _ _).trans (modifiedEnergy₄_eq_max ν W₁ W).ge |>.trans hE)
    exact (ENNReal.ofReal_le_ofReal_iff hE0).1 h1
  have h1 := hle (.decay 0) y ⟨hy, fun h ↦ absurd h (by decide)⟩
  have h2 := hle (.grow 0) y ⟨hy, fun h ↦ absurd h (by decide)⟩
  simp only [EnergyComponent.scale, EnergyComponent.value, PerturbationState.component_zero,
    one_mul] at h1 h2
  rw [abs_mul, abs_of_nonneg (decayWeight_nonneg 0 y)] at h1
  rw [abs_mul, abs_of_pos (growWeight_pos 0 hy)] at h2
  rw [le_div_iff₀ (strainWeight_pos 0 hy)]
  unfold strainWeight
  rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
  have hμ : (0 : ℝ) ≤ growScale 0 := by norm_num [growScale]
  exact max_le h1 (by nlinarith [abs_nonneg (W₁.omega y)])

/-- **Part I (5.81) for `E_{4,m}`**: `|c_ω(ω₁)| ≤ μ₅ E` from `E_{4,m}(W₁, W) ≤ E`, the strain
certificates of the bundle and the integrability of `f_* ω₁`. It bounds the Boussinesq strain of
`ω₁`, with which the coefficient of the strain mode of the Euler split is compared. Proof:
`StrainCertificates.abs_strainAtOrigin_le_of_bounds` with its two inputs from `E_{4,m}`, the
scalar component `|c_ω(ω₁ χ_ode)| ≤ μ₅₁ E` and the pointwise bound `|ω₁| ≤ E / φ_{M,1}`. -/
theorem abs_strainAtOrigin_le_of_modifiedEnergy₄ (C : Certificates P D B) {ν E : ℝ}
    {W₁ W : PerturbationState} (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E)
    (hint : IntegrableOn (fun y ↦ strainKernel y * W₁.omega y) quadrant) :
    |strainAtOrigin W₁.omega| ≤ vorticityStrainScale * E :=
  C.strain.abs_strainAtOrigin_le_of_bounds hE0
    (abs_scalarFunctional_le_of_modifiedEnergy₄ hE0 hE 0)
    (fun _ hy ↦ abs_omega_le_div_strainWeight_of_modifiedEnergy₄ hE0 hE hy) hint

/-! ### The coefficients of the Euler split at the bootstrap level -/

/-- **The comparisons of `ω₁` with its Boussinesq counterparts at the level `E_*`**, Part I (6.42),
(6.43) and Section 6.4.6: from `P.Spec` and the certificate bundle there are `K ≥ 0` and
`ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`, `δ ≤ ν₁'⁻¹`, every supported history and every time `s` of its
horizon with `E_{4,m}(s) ≤ E_*`, the coefficient `u_x(φ₁)(0)` of the strain mode is within `K δ`
of the strain functional `c_ω(ω₁)`, the main source `Ω(ω₁)` of (6.40) is within `K δ` of `ω₁` in
`X₁`, and the coefficients `aᵢ(Ω(ω₁))` of the modified operator `𝓚₂` are within `cᵢ K δ` of
`aᵢ(ω₁)`. It compares the linear coefficients of the Euler split with those of the Boussinesq
split; the fields `source`, `linearModes` and `remainderStrain` of `InnerComparisons` follow from
it. Proof: the errors are the weighted strain comparison and the `X₁` bound of `Ω(ω₁) - ω₁`,
both `≲ C_l S' ≲ δ` with the support radius `S' = 2 S(s) + 2 L₂ + 1` of `ω₁`, and the functionals
`aᵢ` are bounded by `cᵢ` times the `X₁` norm of their argument. -/
theorem exists_remainder_comparison (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) :
    ∃ K ν₁', 0 ≤ K ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ → ∀ s ∈ Icc 0 S.horizon,
        S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold →
        |rescaledStrain (S.scale s) (S.remainderStream s) - strainAtOrigin (S.remainder s).omega| ≤
            K * δ ∧
          sourceNorm (fun x ↦ mainSource (S.scale s) (S.remainder s).omega (S.remainderStream s) x -
            (S.remainder s).omega x) ≤ ENNReal.ofReal (K * δ) ∧
          ∀ i, |D.approx.functional i
              (mainSource (S.scale s) (S.remainder s).omega (S.remainderStream s)) -
            D.approx.functional i (S.remainder s).omega| ≤ B.velocity.functional i * (K * δ) := by
  obtain ⟨νF, CF, hνF, -, hCF, hF⟩ := exists_abs_rescaledStrain_sub_strainAtOrigin_le
  obtain ⟨νM, CM, hνM, -, hCM, hMS⟩ := exists_sourceNorm_mainSource_sub_le
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M₀ := E * K₁ + 5 / 3 * E with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set M := 28 * (E * K₁) + 5 / 3 * E with hM
  have hM0 : 0 ≤ M := by positivity
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set νm := min νF νM with hνm
  have hνm0 : 0 < νm := lt_min hνF hνM
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  set K := 2 * (1 + L) * (CF * M + CM * M₀) with hKdef
  refine ⟨K, max ν₁ (2 * (1 + L) / νm), by positivity,
    le_max_left _ _, fun ν hν δ hδ S hS s hs hEs ↦ ?_⟩
  have hν0 : 0 < ν := hν₁pos.trans_le ((le_max_left _ _).trans hν)
  -- the threshold puts `2 (1 + L) δ` below the smallness that the two comparisons need
  have hδm : 2 * (1 + L) * δ ≤ νm := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδ0 : 0 ≤ δ := hS.delta_pos.le
  -- `ω₁` in the weighted class, with the support radius `S'` and `C_l (1 + S') < 2 (1 + L) δ`
  obtain ⟨hω₁c, hω₁odd, hIS₀, hcS'₀, hsn₀, hsnw₀, hlin₀⟩ :=
    hS.remainder_omega_mem_weighted hP C hν0 hs hEs
  set c := S.scale s with hcdef
  set S' := 2 * S.support s + 2 * L + 1 with hS'def
  have hIS : IsSupportedRescaledStream c S' (PDE.Analysis.evenReflection
      (S.remainder s).omega) (S.remainderStream s) := hIS₀
  have hcS' : c * (1 + S') < 2 * (1 + L) * δ := hcS'₀
  have hsn : sourceNorm (PDE.Analysis.evenReflection (S.remainder s).omega) ≤
      ENNReal.ofReal M₀ := hsn₀
  have hsnw : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) *
      PDE.Analysis.evenReflection (S.remainder s).omega x) ≤ ENNReal.ofReal M := hsnw₀
  have hlin : ∀ y : ℝ^2, 0 < y 1 →
      |PDE.Analysis.evenReflection (S.remainder s).omega y| ≤ 5 / 3 * E * ‖y‖ := hlin₀
  set ω₁ := (S.remainder s).omega with hω₁def
  set ω₁' := PDE.Analysis.evenReflection ω₁ with hω₁'def
  have hω₁' : ∀ y : ℝ^2, 0 ≤ y 1 → ω₁ y = ω₁' y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hq : EqOn ω₁ ω₁' quadrant := fun y hy ↦ hω₁' y hy.2.le
  have hc : 0 < c := hIS.scale_pos
  have hS'0 : 0 ≤ S' := by have := hIS.one_le; linarith
  have hcS'δ : c * S' ≤ 2 * (1 + L) * δ := by
    have : c * S' ≤ c * (1 + S') := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hlinK : ∀ (K : ℝ), 5 / 3 * E ≤ K → ∀ y : ℝ^2, 0 < y 1 → |ω₁' y| ≤ K * ‖y‖ :=
    fun K hK y hy ↦ (hlin y hy).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hδK : CF * M * (2 * (1 + L) * δ) + CM * M₀ * (2 * (1 + L) * δ) = K * δ := by
    rw [hKdef]; ring
  have hFδ : 0 ≤ CF * M * (2 * (1 + L) * δ) :=
    mul_nonneg (mul_nonneg hCF hM0) (mul_nonneg (by linarith) hδ0)
  have hMδ : 0 ≤ CM * M₀ * (2 * (1 + L) * δ) :=
    mul_nonneg (mul_nonneg hCM hM₀0) (mul_nonneg (by linarith) hδ0)
  -- the source comparison
  have hMSb := (hMS hIS ((hcS'.trans_le hδm).trans_le (min_le_right _ _)) hsn
    (hlinK M₀ (by rw [hM₀]; nlinarith))).1
  set f := mainSource c ω₁ (S.remainderStream s) with hfdef
  have hfeq : ∀ x : ℝ^2, 0 ≤ x 1 → f x = mainSource c ω₁' (S.remainderStream s) x := by
    intro x hx
    simp only [hfdef, mainSource, weightedVorticity, hω₁' x hx]
  set g : ℝ^2 → ℝ := fun x ↦ f x - ω₁ x with hgdef
  have hgeq : EqOn g (fun x ↦ mainSource c ω₁' (S.remainderStream s) x - ω₁' x) quadrant :=
    fun x hx ↦ by simp only [hgdef, hfeq x hx.2.le, hω₁' x hx.2.le]
  have hgsn : sourceNorm g ≤ ENNReal.ofReal (CM * c * S' * M₀) := by
    rw [sourceNorm_congr hgeq]
    exact hMSb
  have hCMδ : CM * c * S' * M₀ ≤ K * δ :=
    calc CM * c * S' * M₀ = CM * M₀ * (c * S') := by ring
      _ ≤ CM * M₀ * (2 * (1 + L) * δ) := mul_le_mul_of_nonneg_left hcS'δ (mul_nonneg hCM hM₀0)
      _ ≤ K * δ := by linarith
  refine ⟨?_, hgsn.trans (ENNReal.ofReal_le_ofReal hCMδ), fun i ↦ ?_⟩
  · -- the strain mode
    have h1 := hF hIS ((hcS'.trans_le hδm).trans_le (min_le_left _ _)) hsnw
      (hlinK M (by rw [hM]; nlinarith))
    rw [← strainAtOrigin_congr hq] at h1
    calc |rescaledStrain c (S.remainderStream s) - strainAtOrigin ω₁| ≤ CF * c * S' * M := h1
      _ = CF * M * (c * S') := by ring
      _ ≤ CF * M * (2 * (1 + L) * δ) := mul_le_mul_of_nonneg_left hcS'δ (mul_nonneg hCF hM0)
      _ ≤ K * δ := by linarith
  · -- the modes of the velocity approximation
    obtain ⟨hv0, -⟩ := C.coefficient_ge.1 i
    have hfc : ContinuousOn f {y | 0 ≤ y 1} :=
      (continuous_mainSource hIS).continuousOn.congr fun x hx ↦ hfeq x hx
    have hfodd : IsTangentiallyOdd f := fun x hx ↦ by
      have hRx : 0 ≤ (𝐑 0 x) 1 := by rw [coordinateReflection_zero_apply_one]; exact hx
      rw [hfeq _ hRx, hfeq x hx, mainSource_coordinateReflection hIS hx]
    have hga := C.velocity.abs_functional_le_of_sourceNorm (hfc.sub hω₁c)
      (isTangentiallyOdd_sub hfodd hω₁odd)
      (mul_nonneg (mul_nonneg (mul_nonneg hCM hc.le) hS'0) hM₀0) hgsn i
    rw [max_eq_left hv0] at hga
    have hsplit : f = ω₁ + g := by funext x; simp [hgdef]
    change |D.approx.functional i f - D.approx.functional i ω₁| ≤ _
    rw [hsplit, map_add, add_sub_cancel_left]
    exact hga.trans (mul_le_mul_of_nonneg_left hCMδ hv0)

/-- **The coefficients of the Euler split at the level `E_*`**: from `P.Spec` and the certificate
bundle there are `K ≥ 0` and `ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`, `δ ≤ ν₁'⁻¹`, every supported
history and every time `s` of its horizon with `E_{4,m}(s) ≤ E_*`, the strain coefficient obeys
`|u_x(φ₁)(0)| ≤ μ₅ E_* + K δ` and the coefficients of the velocity approximation
`|aᵢ(Ω(ω₁))| ≤ cᵢ (E_* + K δ)`: the group bounds of Part I (5.88) up to `O(δ)`. The bound
`|Ŵ₂| < 133 E_*` and the scalar bounds of `ScalarBounds.lean` use it. Proof: the comparisons of
`exists_remainder_comparison`, the bound (5.81) of `c_ω(ω₁)`
(`abs_strainAtOrigin_le_of_modifiedEnergy₄`) and `|aᵢ(ω₁)| ≤ cᵢ E₃(ω₁, 0, 0) ≤ cᵢ E_*`. -/
theorem exists_abs_coefficient_le_of_bootstrap (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) :
    ∃ K ν₁', 0 ≤ K ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ → ∀ s ∈ Icc 0 S.horizon,
        S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold →
        |S.coefficient P D χ ν (.inl none) s| ≤ vorticityStrainScale * energyThreshold + K * δ ∧
          ∀ i, |S.coefficient P D χ ν (.inl (some i)) s| ≤
            B.velocity.functional i * (energyThreshold + K * δ) := by
  obtain ⟨K, ν₁', hK0, hν₁', hcmp⟩ := exists_remainder_comparison hP C (χ := χ) (ν₂ := ν₂) hν₁
  refine ⟨K, ν₁', hK0, hν₁', fun ν hν δ hδ S hS s hs hEs ↦ ?_⟩
  obtain ⟨hstr, -, hmod⟩ := hcmp ν hν δ hδ S hS s hs hEs
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos (hν₁.trans (hν₁'.trans hν))
  obtain ⟨hω₁c, hω₁odd, hIS, -, -, -, hlin⟩ := hS.remainder_omega_mem_weighted hP C hν0 hs hEs
  set ω₁ := (S.remainder s).omega with hω₁def
  have hω₁' : ∀ y : ℝ^2, 0 ≤ y 1 → ω₁ y = PDE.Analysis.evenReflection ω₁ y :=
    fun y hy ↦ (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hEs' : modifiedEnergy₄ ν (S.remainder s) (S.perturbation P χ ν s) ≤ ENNReal.ofReal E := hEs
  refine ⟨?_, fun i ↦ ?_⟩
  · -- the strain mode
    -- `f_* ω₁` is integrable on the quadrant: it is at most `(5/3) E_* |y|⁻¹` inside the support
    -- radius of `ω₁` and vanishes beyond it
    have hint : IntegrableOn (fun y ↦ strainKernel y * ω₁ y) quadrant := by
      refine ((integrableOn_indicator_ball_inv_norm
        (2 * S.support s + 2 * max B.spaceTime.support 0 + 1)).const_mul (5 / 3 * E)).mono'
        ((continuousOn_strainKernel.mul (hω₁c.mono fun y hy ↦ hy.2.le)).aestronglyMeasurable
          isOpen_quadrant.measurableSet)
        ((ae_restrict_iff' isOpen_quadrant.measurableSet).2 (Eventually.of_forall fun y hy ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hyS : ‖y‖ < 2 * S.support s + 2 * max B.spaceTime.support 0 + 1
      · have hmem : y ∈ Metric.ball (0 : ℝ^2)
            (2 * S.support s + 2 * max B.spaceTime.support 0 + 1) := by simpa using hyS
        rw [Set.indicator_of_mem hmem]
        have h1 := abs_strainKernel_le hy
        have h2 : |ω₁ y| ≤ 5 / 3 * E * ‖y‖ := by rw [hω₁' y hy.2.le]; exact hlin y hy.2
        calc |strainKernel y| * |ω₁ y| ≤ (‖y‖ ^ 2)⁻¹ * (5 / 3 * E * ‖y‖) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 5 / 3 * E * ‖y‖⁻¹ := by field_simp
      · have h0 : ω₁ y = 0 := by
          rw [hω₁' y hy.2.le]
          exact hIS.support y hy.2.le (not_lt.1 hyS)
        rw [h0, abs_zero, mul_zero]
        exact mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun z _ ↦ inv_nonneg.2 (norm_nonneg z)) y)
    -- (5.81) for `c_ω(ω₁)` and the comparison with the 3D strain
    have h2 := abs_strainAtOrigin_le_of_modifiedEnergy₄ C hE0 hEs' hint
    have h5 := abs_sub_abs_le_abs_sub (rescaledStrain (S.scale s) (S.remainderStream s))
      (strainAtOrigin ω₁)
    change |rescaledStrain (S.scale s) (S.remainderStream s)| ≤ _
    linarith
  · -- the modes of the velocity approximation
    obtain ⟨hv0, -⟩ := C.coefficient_ge.1 i
    have hE3 : energy₃ ⟨ω₁, 0, 0⟩ ≤ ENNReal.ofReal E :=
      (energy₃_vorticity_le_modifiedEnergy₄ ν _ _).trans hEs'
    have hω₁a := (C.velocity.functional_le i ω₁ hω₁odd (hE3.trans_lt ENNReal.ofReal_lt_top)).trans
      (mul_le_mul' le_rfl hE3)
    rw [← ENNReal.ofReal_mul hv0, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hv0 hE0)] at hω₁a
    change |D.approx.functional i
      (mainSource (S.scale s) ω₁ (S.remainderStream s))| ≤ _
    have h := abs_sub_abs_le_abs_sub (D.approx.functional i
      (mainSource (S.scale s) ω₁ (S.remainderStream s))) (D.approx.functional i ω₁)
    have hm := hmod i
    have : B.velocity.functional i * (E + K * δ) =
        B.velocity.functional i * E + B.velocity.functional i * (K * δ) := by ring
    linarith

/-! ### The bound of `Ŵ₂` -/

/-- **(5.83) for the perturbation of a supported history under `E_{4,m} ≤ E_*`**, sharp form:
the coefficients of the nonlinear modes of the Boussinesq form obey
`|a_nl,k(W(s))| ≤ μ_k μ₆ E_*² + |∂²F̄_k(0)|` (`FrozenProfile.nonlinearModeProduct`).
`exists_modifiedEnergy₄_lt_of_certificates` uses this form to put the Euler coefficients of the
nonlinear modes below `γ_k E_*`. Proof: `abs_nonlinearFunctional_le_of_scalar`; the scalar
components of `E_{4,m}` give `|c_ω(ω)| ≤ μ₆ E_*`, `|η_xy(0)| ≤ μ₇ E_*`, `|ω_xy(0)| ≤ μ₈ E_*`, and
`ξ_xx(0) = η_xy(0)`. -/
theorem SplitHistory.IsSupportedHistory.abs_nonlinearFunctional_le (hP : P.Spec)
    {χ : ℝ → ℝ} {ν ν₂ δ : ℝ} {S : SplitHistory}
    (hS : S.IsSupportedHistory P D χ ν ν₂ δ) {s : ℝ} (hs : s ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold) (k : Fin 3) :
    |P.nonlinearFunctional (S.perturbation P χ ν s) k| ≤ P.nonlinearModeProduct k := by
  obtain ⟨_, k', _, _, _, T, hA, hT₀⟩ := hS.admissible
  have hs' := Icc_subset_lifeSpan hT₀ hs
  have hk := hA.order
  have hθ : ContDiff ℝ 2 fun y ↦ S.sol.temperature y s :=
    ((hA.slices s hs').2.1).of_le (by exact_mod_cast (show 2 ≤ k' + 1 by omega))
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have h := abs_scalarFunctional_le_of_modifiedEnergy₄ hE0 hE
  exact abs_nonlinearFunctional_le_of_scalar hE0 le_rfl
    (by simpa [scalarFunctional] using h 2) (by simpa [scalarFunctional] using h 4)
    (by simpa [scalarFunctional] using h 5) (S.xxDerivAtOrigin_perturbation_xi hP hA.cutoff hθ) k

/-- **(5.83) for the perturbation of a supported history under `E_{4,m} ≤ E_*`**: the
coefficients of the nonlinear modes of the Boussinesq form obey `|a_nl,k(W(s))| < γ_k E_*` with
the coefficients `γ_k` of the scalar certificates. It is the Boussinesq bound with which
`exists_finiteRankBound` compares the Euler coefficients of the nonlinear modes. Proof:
`IsSupportedHistory.abs_nonlinearFunctional_le` and `ScalarCertificates.nonlinearModeProduct_lt`. -/
theorem SplitHistory.IsSupportedHistory.abs_nonlinearFunctional_lt (hP : P.Spec)
    (C : Certificates P D B) {χ : ℝ → ℝ} {ν ν₂ δ : ℝ} {S : SplitHistory}
    (hS : S.IsSupportedHistory P D χ ν ν₂ δ) {s : ℝ} (hs : s ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold) (k : Fin 3) :
    |P.nonlinearFunctional (S.perturbation P χ ν s) k| <
      B.scalar.nonlinearMode k * energyThreshold :=
  (hS.abs_nonlinearFunctional_le hP hs hE k).trans_lt (C.scalar.nonlinearModeProduct_lt k)

/-- **The pointwise bound of the finite-rank part**, the Euler form of Part I (5.123) and (D.18),
with the threshold `ν₁` fixed before `ν`: for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, bootstrap history and
time `t` of its horizon under the bootstrap assumption `E_{4,m} < E_*` on `[0, t]` and (6.91) on
`[0, t)`, every component of `Ŵ₂(t)` is below `133 E_*` on the quadrant. The closing takes it as
a hypothesis for the closeness to the profile
(`SplitHistory.IsBootstrapHistory.exists_abs_perturbation_le`), and `exists_finiteRankBound`
proves it. -/
def FiniteRankBound (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν₂ ν₁ : ℝ) : Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
      ∀ j, ∀ x ∈ quadrant,
        |(S.finiteRankPart P D χ ν t).component j x| < 133 * energyThreshold

/-- The pointwise bound for a larger threshold. -/
theorem FiniteRankBound.mono {χ : ℝ → ℝ} {ν₂ ν₁ ν₁' : ℝ} (h : FiniteRankBound P D χ ν₂ ν₁)
    (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₁') : FiniteRankBound P D χ ν₂ ν₁' :=
  fun ν hν δ hδ ↦ h ν (hle.trans hν) δ (hδ.trans (inv_anti₀ hν₁ hle))

/-- `runningMax f` is monotone. -/
theorem runningMax_mono {f : ℝ → ℝ≥0∞} {s t : ℝ} (hst : s ≤ t) :
    runningMax f s ≤ runningMax f t :=
  iSup₂_le fun r hr ↦ le_iSup₂ (f := fun r (_ : r ∈ Icc 0 t) ↦ f r) r ⟨hr.1, hr.2.trans hst⟩

/-- **`|Ŵ₂| < 133 E_*`** (`FiniteRankBound`), from `P.Spec`, the certificate bundle, the
vorticity budgets of the modes and the residual-jet estimate, for some threshold `ν₁' ≥ ν₁`. With
`|W₁| ≤ 67 E_{4,m}` it gives the closeness `|W| < 200 E_*` of Theorem 5 in the closing. Proof: the
coefficients of the split obey the group bounds of (5.88) at the level `(133/100) E_*`. The strain
and the velocity modes are within `K δ ≤ (33/100) E_*` of the Boussinesq group bounds
(`exists_abs_coefficient_le_of_bootstrap`); the nonlinear modes are within `C_M (δ + ν^{-γ})` of
`a_nl,k(W)` (`exists_modesEstimate`), which is below `γ_k E_*` by (5.83), and
`C_M (δ + ν^{-γ}) ≤ (33/100) γ_min E_*`. Then (D.18) at that level
(`FiniteRankData.abs_duhamelSum_lt_of_bounds`) gives `|Ŵ₂| < 100 · (133/100) E_*`. -/
theorem exists_finiteRankBound (hP : P.Spec) (C : Certificates P D B) {bV : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D bV) {χ : ℝ → ℝ} {ν₂ C₃ ν₁ γ : ℝ} (hν₁ : 1 ≤ ν₁)
    (hγ : 0 < γ) (hR : ResidualJetEstimate P D χ ν₂ C₃ ν₁ γ) :
    ∃ ν₁', ν₁ ≤ ν₁' ∧ FiniteRankBound P D χ ν₂ ν₁' := by
  obtain ⟨K, ν₁', hK0, hν₁', hK⟩ := exists_abs_coefficient_le_of_bootstrap hP C (χ := χ)
    (ν₂ := ν₂) hν₁
  obtain ⟨CM, νM, hCM, hνM, hModes⟩ := exists_modesEstimate hP C hV hν₁ hR
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 < E := by rw [hEdef]; norm_num [energyThreshold]
  -- the smallest of the coefficients `γ_k` of the nonlinear modes; it is positive
  set g := min (min (B.scalar.nonlinearMode 0) (B.scalar.nonlinearMode 1))
    (B.scalar.nonlinearMode 2) with hg
  have hγk : ∀ k, 0 < B.scalar.nonlinearMode k := by
    intro k
    fin_cases k
    · have hl : (0 : ℝ) ≤ scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
          |mixedDerivAtOrigin P.residual.omega| :=
        add_nonneg (by norm_num [scalarScale, energyThreshold]) (abs_nonneg _)
      have : 0 < B.scalar.nonlinearMode 0 * E := hl.trans_lt C.scalar.nonlinearMode_omega
      exact (mul_pos_iff_of_pos_right hE0).1 this
    · have hl : (0 : ℝ) ≤ scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
          |mixedDerivAtOrigin P.residual.eta| :=
        add_nonneg (by norm_num [scalarScale, energyThreshold]) (abs_nonneg _)
      have : 0 < B.scalar.nonlinearMode 1 * E := hl.trans_lt C.scalar.nonlinearMode_theta
      exact (mul_pos_iff_of_pos_right hE0).1 this
    · have hl : (0 : ℝ) ≤ scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
          |xxDerivAtOrigin P.residual.xi| :=
        add_nonneg (by norm_num [scalarScale, energyThreshold]) (abs_nonneg _)
      have : 0 < B.scalar.nonlinearMode 2 * E := hl.trans_lt C.scalar.nonlinearMode_xi
      exact (mul_pos_iff_of_pos_right hE0).1 this
  have hg0 : 0 < g := lt_min (lt_min (hγk 0) (hγk 1)) (hγk 2)
  have hgk : ∀ k, g ≤ B.scalar.nonlinearMode k := by
    intro k
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  -- the thresholds
  set q := 33 / 100 * E * min 1 g / (2 * (K + CM + 1)) with hq
  have hq0 : 0 < q := by positivity
  have hνγ : ∀ᶠ ν : ℝ in atTop, ν ^ (-γ) ≤ q :=
    ((tendsto_rpow_neg_atTop hγ).eventually (ge_mem_nhds hq0))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hνγ
  set ν₁'' := max (max (max ν₁' νM) N) (1 / q) with hν₁''
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  refine ⟨ν₁'', hν₁'.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun ν hν δ hδ S hS t ht hrun hmode j x hx ↦ ?_⟩
  have hν' : ν₁' ≤ ν :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hν
  have hνM' : νM ≤ ν :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hν
  have hνN : N ≤ ν := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  have hν₁''pos : 0 < ν₁'' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hδq : δ ≤ q := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rwa [one_div, inv_inv] at h
  have hδ' : δ ≤ ν₁'⁻¹ := hδ.trans (inv_anti₀ (hν₁pos.trans_le hν₁') (by
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  have hδM : δ ≤ νM⁻¹ := hδ.trans (inv_anti₀ (hν₁pos.trans_le hνM) (by
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  have hδ0 : 0 ≤ δ := hS.delta_pos.le
  have hνq : ν ^ (-γ) ≤ q := hN ν hνN
  have hνγ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg (by linarith [hν₁pos, hν₁.trans (hν₁'.trans hν')]) _
  have hm1 : min 1 g ≤ 1 := min_le_left _ _
  have hmg : min 1 g ≤ g := min_le_right _ _
  have hm0 : 0 ≤ min 1 g := le_min zero_le_one hg0.le
  have hX : 0 ≤ 33 / 100 * E * min 1 g := by positivity
  -- the corrections fit in the margin: `K δ ≤ (33/100) E_*` and
  -- `C_M (δ + ν^{-γ}) ≤ (33/100) γ_min E_*`
  have key : ∀ A : ℝ, 0 ≤ A → A ≤ K + CM + 1 → A * q ≤ 33 / 100 * E * min 1 g / 2 := by
    intro A hA hAle
    have hden : 0 < 2 * (K + CM + 1) := by positivity
    rw [hq, mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.2 hAle) hX]
  have hKδ : K * δ ≤ 33 / 100 * E := by
    have h1 : K * δ ≤ K * q := mul_le_mul_of_nonneg_left hδq hK0
    have h2 := key K hK0 (by linarith)
    have h3 : 33 / 100 * E * min 1 g / 2 ≤ 33 / 100 * E := by nlinarith
    linarith
  have hCMδ : CM * (δ + ν ^ (-γ)) ≤ 33 / 100 * E * g := by
    have h1 : CM * (δ + ν ^ (-γ)) ≤ 2 * (CM * q) := by nlinarith
    have h2 := key CM hCM (by linarith)
    have h3 : 33 / 100 * E * min 1 g ≤ 33 / 100 * E * g :=
      mul_le_mul_of_nonneg_left hmg (by positivity)
    linarith
  rcases ht.1.eq_or_lt with h0 | htpos
  · -- at `t = 0` the finite-rank part vanishes
    subst h0
    have hz : (S.finiteRankPart P D χ ν 0).component j x = 0 := by
      rw [SplitHistory.finiteRankPart, FiniteRankData.duhamelSum_zero]
      fin_cases j <;> rfl
    rw [hz, abs_zero]
    positivity
  have hEs : ∀ s ∈ Icc 0 t, S.energy P χ ν s ≤ ENNReal.ofReal E := fun s hs ↦
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) s hs).trans hrun.le
  -- the strain mode and the velocity modes on `[0, t]`, within `K δ` of the group bounds
  have hb := fun s (hs : s ∈ Icc 0 t) ↦
    hK ν hν' δ hδ' S hS.toIsSupportedHistory s ⟨hs.1, hs.2.trans ht.2⟩ (hEs s hs)
  -- the nonlinear modes on `[0, t]`: within `C_M (δ + ν^{-γ})` of `a_nl,k(W)`, which is below
  -- `γ_k E_*`
  have hnl : ∀ s ∈ Icc 0 t, ∀ k, |S.coefficient P D χ ν (.inr k) s| ≤
      B.scalar.nonlinearMode k * (133 / 100 * E) := by
    intro s hs k
    have hsH : s ∈ Icc 0 S.horizon := ⟨hs.1, hs.2.trans ht.2⟩
    have hm := hModes ν hνM' δ hδM S hS s hsH ((runningMax_mono hs.2).trans_lt hrun)
      (fun r hr k ↦ hmode r ⟨hr.1, hr.2.trans_le hs.2⟩ k) k
    have hB := hS.toIsSupportedHistory.abs_nonlinearFunctional_lt hP C hsH (hEs s hs) k
    have htri := abs_sub_abs_le_abs_sub (S.nonlinearCoefficient P χ ν k s)
      (P.nonlinearFunctional (S.perturbation P χ ν s) k)
    change |S.nonlinearCoefficient P χ ν k s| ≤ _
    have hgk' := mul_le_mul_of_nonneg_left (hgk k) (by positivity : (0 : ℝ) ≤ 33 / 100 * E)
    nlinarith
  -- (D.18) with the three group bounds at the level `(133/100) E_*`
  have h := FiniteRankData.abs_duhamelSum_lt_of_bounds C (a := S.coefficient P D χ ν) ht.1
    (E := 133 / 100 * E) (by positivity)
    (fun s hs i ↦ by
      obtain ⟨hv0, -⟩ := C.coefficient_ge.1 i
      refine ((hb s hs).2 i).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hv0)
    (fun s hs ↦ by
      refine (hb s hs).1.trans ?_
      have hμ : (1 : ℝ) ≤ vorticityStrainScale := by norm_num [vorticityStrainScale]
      nlinarith)
    hnl j hx
  calc |(S.finiteRankPart P D χ ν t).component j x| < 100 * (133 / 100 * E) := h
    _ = 133 * E := by ring

/-- A `C¹` function is Lipschitz on every closed ball. -/
theorem exists_abs_sub_le_of_contDiff {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x z : ℝ^2, ‖x‖ ≤ R → ‖z‖ ≤ R → |f x - f z| ≤ K * ‖x - z‖ := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    ((hf.continuous_fderiv one_ne_zero).continuousOn)
  refine ⟨max K 0, le_max_right _ _, fun x z hx hz ↦ ?_⟩
  have hxm : x ∈ Metric.closedBall (0 : ℝ^2) R := by simpa using hx
  have hzm : z ∈ Metric.closedBall (0 : ℝ^2) R := by simpa using hz
  have h := (convex_closedBall (0 : ℝ^2) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.differentiable one_ne_zero) y)
    (fun y hy ↦ (hK y hy).trans (le_max_left K 0)) hzm hxm
  simpa [Real.norm_eq_abs] using h

/-- **The finite-rank vorticity is Lipschitz on balls**, uniformly up to a given time, with the
threshold `ν₁` fixed before `ν`: for every radius `R` and time `T'` there is `L ≥ 0` such that for
`ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every supported history and every time `t ≤ T'` of its horizon under the
bootstrap assumption `E_{4,m} < E_*` on `[0, t]` and (6.91) on `[0, t)`,
`|ω̂₂(t, x) - ω̂₂(t, z)| ≤ L |x - z|` for `|x|, |z| ≤ R`. The closing takes it as a hypothesis:
with the Hölder bound of `ω₁` from the energy it bounds `ω - ω̄₀` in `C^{1/2}` on bounded sets,
uniformly on a finite life span, as the continuation alternative needs.
`exists_finiteRankLipschitz` proves it. -/
def FiniteRankLipschitz (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν₂ ν₁ : ℝ) :
    Prop :=
  ∀ R T' : ℝ, ∃ L, 0 ≤ L ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
    ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon, t ≤ T' →
      runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
      ∀ x z : ℝ^2, ‖x‖ ≤ R → ‖z‖ ≤ R →
        |(S.finiteRankPart P D χ ν t).omega x - (S.finiteRankPart P D χ ν t).omega z| ≤
          L * ‖x - z‖

/-- The Lipschitz bound for a larger threshold. -/
theorem FiniteRankLipschitz.mono {χ : ℝ → ℝ} {ν₂ ν₁ ν₁' : ℝ}
    (h : FiniteRankLipschitz P D χ ν₂ ν₁) (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₁') :
    FiniteRankLipschitz P D χ ν₂ ν₁' := fun R T' ↦ by
  obtain ⟨L, hL0, hL⟩ := h R T'
  exact ⟨L, hL0, fun ν hν δ hδ ↦ hL ν (hle.trans hν) δ (hδ.trans (inv_anti₀ hν₁ hle))⟩

/-- **The finite-rank vorticity is Lipschitz on balls** (`FiniteRankLipschitz`), from `P.Spec` and
the certificate bundle, for some threshold `ν₁' ≥ ν₁`. The closing uses it for the Hölder bound of
`ω - ω̄₀` on a finite life span. Proof: with a separated representation of the modes
(`FiniteRankData.Spec.separated`), `ω̂₂(t)` is a finite combination of the `C³` spatial
vorticities, which are Lipschitz on balls. Its coefficients are the time integrals of the
coefficients of the split, `|b_m| ≤ A_m` by `exists_abs_coefficient_le`, against the time
coefficients of the representation, which are bounded on `[0, T']`. -/
theorem exists_finiteRankLipschitz (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν₂ ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) : ∃ ν₁', ν₁ ≤ ν₁' ∧ FiniteRankLipschitz P D χ ν₂ ν₁' := by
  obtain ⟨R₀, hfield, -, -, -⟩ := C.separated.exists_separated
  obtain ⟨A, ν₁', hA0, hν₁', hA⟩ := exists_abs_coefficient_le hP C (χ := χ) (ν₂ := ν₂) hν₁
  refine ⟨ν₁', hν₁', fun R T' ↦ ?_⟩
  -- the bounds of the time coefficients on `[0, T']` and the Lipschitz constants of the spatial
  -- vorticities on the ball
  choose M hM using fun m k ↦ R₀.bounded_coeff m k T'
  have hω : ∀ m k, ContDiff ℝ 1 (R₀.field m k).omega := fun m k ↦ by
    simpa only [PerturbationState.component_zero] using (hfield m k 0).of_le (by norm_num)
  choose K hK0 hK using fun m k ↦ exists_abs_sub_le_of_contDiff (hω m k) R
  set L := ∑ m, ∑ k, A m * |M m k| * max T' 0 * K m k with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hA0 m) (abs_nonneg _)) (le_max_right _ _)) (hK0 m k)
  refine ⟨L, hL0, fun ν hν δ hδ S hS t ht htT hrun hmode x z hx hz ↦ ?_⟩
  rcases ht.1.eq_or_lt with h0 | htpos
  · -- at `t = 0` the finite-rank part vanishes
    subst h0
    rw [SplitHistory.finiteRankPart, FiniteRankData.duhamelSum_zero]
    simp only [PerturbationState.zero_omega, Pi.zero_apply, sub_self, abs_zero]
    exact mul_nonneg hL0 (norm_nonneg _)
  have hc : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) :=
    fun m ↦ (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  have hmodes := hS.abs_nonlinearCoefficient_le ht htpos hmode
  have hb : ∀ m, ∀ s ∈ Icc 0 t, |S.coefficient P D χ ν m s| ≤ A m := fun m s hs ↦
    hA ν hν δ hδ S hS s ⟨hs.1, hs.2.trans ht.2⟩
      ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) s hs).trans hrun.le)
      (hmodes s hs) m
  -- the separated form of `ω̂₂(t)`
  set c : ∀ m, Fin (R₀.size m) → ℝ := fun m k ↦
    ∫ r in 0..t, S.coefficient P D χ ν m r * R₀.coeff m k (t - r) with hcdef
  have heq : ∀ y, (S.finiteRankPart P D χ ν t).omega y =
      ∑ m, ∑ k, c m k * (R₀.field m k).omega y := fun y ↦ by
    rw [SplitHistory.finiteRankPart, FiniteRankData.duhamelSum, PerturbationState.sum_omega,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [R₀.duhamel_eq ht.1 (hc m) m, PerturbationState.sum_omega, Finset.sum_apply]
    rfl
  -- its coefficients are at most `A_m |M_{mk}| max(T', 0)`
  have hcb : ∀ m k, |c m k| ≤ A m * |M m k| * max T' 0 := fun m k ↦ by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := A m * |M m k|) (f := fun r ↦ S.coefficient P D χ ν m r * R₀.coeff m k (t - r))
      fun r hr ↦ by
        rw [uIoc_of_le ht.1] at hr
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb m r ⟨hr.1.le, hr.2⟩)
          ((hM m k (t - r) ⟨by linarith [hr.2], by linarith [hr.1, htT]⟩).trans
            (le_abs_self _))
          (abs_nonneg _) (hA0 m)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left (htT.trans (le_max_left _ _))
      (mul_nonneg (hA0 m) (abs_nonneg _)))
  rw [heq x, heq z, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [hL, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  calc |c m k| * |(R₀.field m k).omega x - (R₀.field m k).omega z|
      ≤ (A m * |M m k| * max T' 0) * (K m k * ‖x - z‖) :=
        mul_le_mul (hcb m k) (hK m k x z hx hz) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (hA0 m) (abs_nonneg _)) (le_max_right _ _))
    _ = A m * |M m k| * max T' 0 * K m k * ‖x - z‖ := by ring

end Euler.BoundaryBlowup
