/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.PlanarTables
public import EulerBlowup.Boundary.Stability.ScalarBounds
public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability
import PDE.Analysis.Calculus.MeanValue.LinearGrowth
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The strain forcings of the Euler split

## Motivation

The strain scalars of the energy `E_{4,m}` close only if the pairings of their forcings stay
within the Boussinesq budgets. The Euler state is not a solution of the modified Boussinesq
system. Why are the pairings of the Euler strain forcings within the same budgets, up to an
error that the margins absorb? (step 4 of the Euler outline, Part I (5.68), Sections 6.4.8 and
6.4.9, Appendix D.1; questions `bb-steps` and `bb-euler`)

## The idea

The strain scalars of `E_{4,m}` are forced by the pairings `(4/π) ⟨G^E_j, q f_*⟩` of the strain
forcings `G^E_ω = ∂ₜ⁺ω₁ - c̄_ω^N ω₁ - η₁`, `G^E_η = ∂ₜ⁺η₁ - 2 c̄_ω^N η₁` of the Euler split
(`SplitHistory.strainForcing`), and `StrainForcingBounds` asks them within the Boussinesq
budgets `Γ_k + N_k` up to `μ_k K (δ + ν^{-γ})`. This module proves the bounds from two inputs.

* **The Boussinesq strain forcing at the Euler state.** The forcings `G^B_j` of the modified
  system (5.103) at the Euler state (the Euler `W₁`, `Ŵ₂` and residual operator, the planar
  velocity of a half-plane stream `ψ` of `ω`) satisfy the Boussinesq estimate of Part I,
  Appendix D.1 with the forcing tables relaxed by the coefficients, `q = 1 + K₁ δ`: the
  nonlinear budget grows to `q² N_k` (`StrainCertificates.nonlinear_relax_le`), the linear
  budget does not change. The energy enters through the vorticity part `(ω₁, 0, 0)` and the
  scalar part, both controlled by `E_{4,m}`. For `η₁` the component `ξ₁` enters `G^B_η` only
  through `-(v̄^N_x + V_x) ξ₁`; inside `|x| = ν/2` it has the Boussinesq bound
  `|ξ₁| ≤ E_*/φ_{M,3}`, beyond only the far bound `|ξ₁| ≤ E_*/(p₆₅ |x|^{1/7})` of `E_{4,m}`.
  The far part is the weighted integral
  `(4/π) ∫_{|y| ≥ ν/2} |q f_*| (|v̄^N_x| + |V_x|) |ξ₁| ≤ C ν^{-1/14}`, with the uniform bounds of
  the profile velocity gradient and of the gradient table (Part I, Section 6.4.8, the ODE
  estimates of `η`).
* **The comparison** of `∂ₜ⁺W₁` with the Boussinesq right side `T^B` in the strain pairings,
  the pairing half of `exists_strainForcingComparison` (Part I, Section 6.4.9): since
  `G^E_j - G^B_j = ∂ₜ⁺W₁ⱼ - T^B_j`, the pairing of `G^E_j` is that of `G^B_j` up to it.

The comparison is a hypothesis of this module, with the convergence of its pairing. Then the
pairing of `G^B_j` converges, since that of `G^E_j` does, and the other conditions
`FrozenProfile.IsStrainRegular` of the Boussinesq estimate at the Euler state hold because `W₁`
vanishes beyond `2 S(t)`, is `O(y₀)` inside and has a bounded gradient there, and the velocity
`ū^N + U` is `O(|y|)` on bounded sets (`SplitHistory.IsSupportedHistory.isStrainRegular`).

## Main results

* `exists_strainForcingBounds`: `StrainForcingBounds P D B χ ν₂ K ν₁ γ` with some `K ≥ 0` and
  `ν₁ ≥ 1`, for `γ ≤ 1/14`, from the profile (`P.Spec`), the bundle `Certificates P D B` and
  the comparison with its convergence (all profiles, data and budgets with these hypotheses).
* `SplitHistory.IsBootstrapTime.abs_strainPairing_strainForcing_le`: the Euler strain forcings
  within `Γ_k + a² N_k`, the comparison and the far tail of `ξ₁`, at a bootstrap time of
  `(0, T₀)`.
* `SplitHistory.IsBootstrapTime.abs_strainPairing_strainForcing_zero_le`,
  `SplitHistory.IsBootstrapTime.abs_strainPairing_strainForcing_one_le`: the Boussinesq
  estimate of the strain forcings of `ω` and of `η` at the Euler state with relaxed tables; for
  `η` the far coupling to `ξ₁` is an additional term.
* `SplitHistory.IsBootstrapTime.integrableOn_farCoupling_and_le`: the far coupling
  `(v̄^N_x + V_x) ξ₁` beyond `|x| = ν/2` is integrable against `q f_*`, with the bound
  `(C_v + a M_g) (E_*/p₆₅) 3^{29/14} I (ν/2)^{-1/14}`;
  `abs_xi_mul_farWeight_le_of_modifiedEnergy₄`: the far bound of `ξ₁` from `E_{4,m}`;
  `FrozenProfile.Spec.exists_abs_numericalVelocityDeriv_zero_one_le`: `v̄^N_x` is bounded on the
  open upper half-plane (all profiles with `P.Spec`).
* `SplitHistory.IsBootstrapTime.isSplitState`: the split state of the Euler split at a
  bootstrap time.
* `SplitHistory.strainForcing_eq_add`: `G^E_j = (∂ₜ⁺W₁ⱼ - T^B_j) + G^B_j`;
  `SplitHistory.IsSupportedHistory.integrableOn_strainForcing`: the pairings of `G^E_j`
  converge at the times of `(0, T₀)`.
* `SplitHistory.IsSupportedHistory.isStrainRegular`: the regularity conditions at the Euler
  state, given the convergence of the forcing pairing (through
  `FrozenProfile.Spec.isStrainRegular_of_eq_zero`);
  `SplitHistory.IsSupportedHistory.contDiffOn_remainder_and_norm_fderiv_le`: every component of
  `W₁(t)` is `C¹` on the open quadrant with a bounded derivative on bounded parts.
* `SplitHistory.abs_le_div_strainWeight_of_le`: `|f| ≤ E / φ_{M,i}` from the two weighted
  bounds.

## Relations

`StrainForcingBounds` and `SplitHistory.strainForcing` are defined in `ScalarBounds.lean`. The
relaxed tables at a bootstrap time are `SplitHistory.IsBootstrapTime.dominates_relax` and the
coefficient bound `exists_abs_coefficient_le_mul` (`PlanarTables.lean`). The Boussinesq
estimate and its conditions `FrozenProfile.IsStrainRegular` are in
`BoussinesqBlowup/Boundary/Stability/StrainForcing.lean`, the relaxation of the budgets in
`BoussinesqBlowup/Boundary/Stability/RelaxedTables.lean`, and
`Certificates.strainNonlinear_le_mul_budgetBound` in
`BoussinesqBlowup/Boundary/Stability/Margins.lean`.

`exists_bootstrapEstimates` (`InnerInputs.lean`) applies `exists_strainForcingBounds` to the
comparison `exists_strainForcingComparison`, which is proved for `γ ≤ 1/32`, and passes the
result to `exists_hasScalarEvolution_isScalarBound` (`ScalarBounds.lean`).
`StrainForcingComparison.lean` uses
`SplitHistory.IsSupportedHistory.contDiffOn_remainder_and_norm_fderiv_le`.

## What stays open

Nothing in this module beyond its hypotheses. The comparison and its convergence are
hypotheses of `exists_strainForcingBounds`; they are proved in `InnerInputs.lean`. The
constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.68), (5.78), Sections 6.4.8 and
  6.4.9, Appendix D.1.
-/

@[expose] public noncomputable section

open PDE (secondPartialDeriv_eq_iteratedFDeriv_apply)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE
open scoped ENNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

namespace SplitHistory

variable {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}

/-- **The split state of the Euler split** at a bootstrap time: for half-plane
streams `ψ₁` of `ω₁` and `ψ` of `ω`, `W = W₁ + Ŵ₂`, `ω₁` is odd, the strain of `ψ` is `c_ω(ω)`,
the components of `W₁` and `Ŵ₂` are differentiable at the points of the quadrant, the near-origin
defect vanishes and the jets of `W` are those of `Ŵ₂`. -/
theorem IsBootstrapTime.isSplitState (hP : P.Spec) (C : Certificates P D B)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν)
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) :
    IsSplitState P D.approx (S.remainder t) (S.perturbation P χ ν t)
      (S.finiteRankPart P D χ ν t) ψ₁ ψ := by
  have hS := ht.history.toIsSupportedHistory
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨hodd, -, -⟩ := hS.exists_isHalfPlaneStream hP C hν ht.mem hE
  obtain ⟨_, k, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht.mem
  have hk := hA.order
  have hc : 0 < S.scale t := hA.solution.scale_pos t ht'
  have hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y t :=
    ((hA.slices t ht').2.1).of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hω2 : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t :=
    ((hA.slices t ht').1.1).of_le (by exact_mod_cast (show 2 ≤ k by omega))
  have hWs : ∀ j, IsSmoothToBoundary 2 ((S.perturbation P χ ν t).component j) :=
    S.isSmoothToBoundary_perturbation hP hA.cutoff hω2 hθ
  have hcoef := hS.split.continuousOn_coefficient_Icc ht.mem
  have hreg : ∀ j, ContDiff ℝ 3 ((S.finiteRankPart P D χ ν t).component j) :=
    C.contDiff_duhamelSum_component ht.mem.1 hcoef
  have hsplit := hS.split.eq_sub t ht.mem
  -- a comparison point near the wall
  set y₀ : ℝ^2 := EuclideanSpace.single 1 (1 / (2 * S.scale t)) with hy₀def
  have hy₀1 : y₀ 1 = 1 / (2 * S.scale t) := by simp [y₀]
  have hy₀ : y₀ ∈ upperHalfPlane := by
    rw [upperHalfPlane_eq_setOf]
    change 0 < y₀ 1
    rw [hy₀1]
    positivity
  have hcy : S.scale t * y₀ 1 < 1 := by
    rw [hy₀1]
    field_simp
    norm_num
  have hcp := hS.isComparisonPoint hP C hν ht.mem
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE) hψ hy₀ hcy.ne
  refine ⟨hcp.split, hodd, hψ₁, hcp.perturbationStrain, fun x hx j ↦ ?_,
    fun x _ j ↦ ((hreg j).differentiable (by norm_num) x).differentiableWithinAt,
    fun i ↦ congrFun hcp.jetDefect i, hcp.originJet⟩
  have hxu : x ∈ upperHalfPlane := by
    rw [upperHalfPlane_eq_setOf]; exact hx.2
  rw [hsplit, PerturbationState.sub_component]
  exact (((hWs j).differentiableAt [] (by norm_num) hxu).sub
    ((hreg j).differentiable (by norm_num) x)).differentiableWithinAt

/-- **The Boussinesq estimate of the vorticity strain forcings at the Euler state**, Part I,
Appendix D.1 with relaxed tables: at a bootstrap time at which the coefficients obey
`|b_m| ≤ a c_m E_*` on `[0, t]`, `a ≥ 1`, for half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω`, the
weights `q = χ_ode` and `q = 1` of the vorticity (`strainComponent k = 0`), the bound
`|c_ω(ω₁ q)| ≤ γ_k E_*` of the scalar part of the energy and the regularity of the pairings,
`(4/π) |⟨G^B_ω, q f_*⟩| ≤ Γ_k + a² N_k`. The pointwise bounds use the vorticity part of the energy
and the forcing tables relaxed by `a` (`IsBootstrapTime.dominates_relax`). -/
theorem IsBootstrapTime.abs_strainPairing_strainForcing_zero_le (hP : P.Spec)
    (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {a : ℝ}
    (ha : 1 ≤ a)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ a * (B.spaceTime.coefficient m * energyThreshold))
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {k : Fin 4}
    (hk : strainComponent k = 0)
    (hγ : |strainAtOrigin (fun y ↦ (S.remainder t).omega y * strainCutoff k y)| ≤
      strainEnergyScale k * energyThreshold)
    (hI : P.IsStrainRegular D.approx (S.remainder t) (S.perturbation P χ ν t)
      (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
      (strainCutoff k) 0) :
    4 / Real.pi * |strainPairing (strainCutoff k) (P.strainForcing D.approx (S.remainder t)
        (S.perturbation P χ ν t) (S.finiteRankPart P D χ ν t)
        (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ 0)| ≤
      B.scalar.strainLinear k + a ^ 2 * B.scalar.strainNonlinear k := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  have hE₄ := (energy₄_vorticity_le_modifiedEnergy₄ ν (S.remainder t)
    (S.perturbation P χ ν t)).trans hE
  have hE₃ : energy₃ ⟨(S.remainder t).omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold :=
    (le_max_left _ _).trans hE₄
  have hS := ht.isSplitState hP C hν hψ₁ hψ
  have hstrain := P.abs_modifiedStrain_le hS.strain
    (hP.streamStrain_poissonErrorStream.trans hP.poissonStrain_eq.symm) hE₄ hE0
  have hD : ∀ y ∈ quadrant, (B.forcing.relax a).Dominates P D.approx (S.finiteRankPart P D χ ν t)
      (residualOperator P D (S.coefficient P D χ ν) t) ψ y := fun y hy ↦
    ht.dominates_relax hP C hν ha hb hψ hS.strain hy
  have hibp := strainPairing_transport_eq (c := P.spatialRate) (V := P.totalVelocityField ψ)
    (q := strainCutoff k) (g := (S.remainder t).omega) hI.contDiffOn
    (contDiff_strainCutoff k).contDiffOn (P.contDiffOn_totalVelocityField hP hI.stream)
    (fun y hy ↦ P.divergence_totalVelocityField hP hI.stream hy) hI.transport hI.kernel
    hI.majorant
  refine abs_strainPairing_le_of_split hI.forcing hI.transport hI.pairing hI.kernel
    (fun y hy ↦ ?_) hibp
    (fun y hy ↦ FrozenProfile.abs_forcingIntegrand_zero_le (bf := B.forcing.relax a)
      (W₁ := ⟨(S.remainder t).omega, 0, 0⟩) C.residual C.velocityRemainder hE₃ hS.odd hS.stream hk
      hy (hD y hy))
    (C.strain.linear_aemeasurable k) (C.strain.linear_le k)
    (C.strain.nonlinear_relax_le C.residual C.forcing_nonneg ha k)
    (FrozenProfile.strain_mul_pairing_le hstrain hγ) (C.strain.strainLinear_nonneg k)
    (mul_nonneg (sq_nonneg a) (C.strain.strainNonlinear_nonneg k))
  rw [P.strainForcing_zero_eq D.approx hS hy]
  simp only [Fin.castSucc_zero, PerturbationState.component_zero]
  ring

/-- `|f(y)| ≤ E / φ_{M,i}(y)` from the two weighted bounds `|f(y)| φᵢ(y) ≤ E` and
`μ_{g,i} |f(y)| φ_{g,i}(y) ≤ E`. -/
theorem abs_le_div_strainWeight_of_le {f : ℝ^2 → ℝ} {E : ℝ} (i : Fin 3) {y : ℝ^2}
    (hy : y ∈ quadrant) (hd : |f y| * decayWeight i y ≤ E)
    (hg : growScale i * (|f y| * growWeight i y) ≤ E) : |f y| ≤ E / strainWeight i y := by
  rw [le_div_iff₀ (strainWeight_pos i hy)]
  unfold strainWeight
  rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
  exact max_le hd (by linarith)

/-- **The Boussinesq estimate of the `η` strain forcings at the Euler state**, Part I,
Appendix D.1 with relaxed tables and the far field of `ξ₁`: under the hypotheses of
`IsBootstrapTime.abs_strainPairing_strainForcing_zero_le` for the weights of `η₁`
(`strainComponent k = 1`), `(4/π) |⟨G^B_η, q f_*⟩| ≤ Γ_k + a² N_k + (4/π) ∫ |q f_* F|`, where
`F = (v̄^N_x + V_x) ξ₁` beyond `|x| = ν/2` is the part of the coupling of `η` to `ξ₁` where
`E_{4,m}` controls `ξ₁` only with the far weight. Inside `|x| < ν/2` the Boussinesq bound
`|ξ₁| ≤ E_*/φ_{M,3}` holds, and `ξ₁` enters `G^B_η` only algebraically. -/
theorem IsBootstrapTime.abs_strainPairing_strainForcing_one_le (hP : P.Spec)
    (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {a : ℝ}
    (ha : 1 ≤ a)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ a * (B.spaceTime.coefficient m * energyThreshold))
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {k : Fin 4}
    (hk : strainComponent k = 1)
    (hγ : |strainAtOrigin (fun y ↦ (S.remainder t).eta y * strainCutoff k y)| ≤
      strainEnergyScale k * energyThreshold)
    (hI : P.IsStrainRegular D.approx (S.remainder t) (S.perturbation P χ ν t)
      (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
      (strainCutoff k) 1)
    (hF : IntegrableOn (fun y ↦ strainCutoff k y * strainKernel y *
      ((P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y) *
        (Metric.ball (0 : ℝ^2) (ν / 2))ᶜ.indicator (S.remainder t).xi y)) quadrant) :
    4 / Real.pi * |strainPairing (strainCutoff k) (P.strainForcing D.approx (S.remainder t)
        (S.perturbation P χ ν t) (S.finiteRankPart P D χ ν t)
        (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ 1)| ≤
      B.scalar.strainLinear k + a ^ 2 * B.scalar.strainNonlinear k +
        4 / Real.pi * ∫ y in quadrant, |strainCutoff k y * strainKernel y *
          ((P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y) *
            (Metric.ball (0 : ℝ^2) (ν / 2))ᶜ.indicator (S.remainder t).xi y)| := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  have hE₄ := (energy₄_vorticity_le_modifiedEnergy₄ ν (S.remainder t)
    (S.perturbation P χ ν t)).trans hE
  have hE₃ : energy₃ ⟨(S.remainder t).omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold :=
    (le_max_left _ _).trans hE₄
  have hS := ht.isSplitState hP C hν hψ₁ hψ
  have hstrain := P.abs_modifiedStrain_le hS.strain
    (hP.streamStrain_poissonErrorStream.trans hP.poissonStrain_eq.symm) hE₄ hE0
  have hD : ∀ y ∈ quadrant, (B.forcing.relax a).Dominates P D.approx (S.finiteRankPart P D χ ν t)
      (residualOperator P D (S.coefficient P D χ ν) t) ψ y := fun y hy ↦
    ht.dominates_relax hP C hν ha hb hψ hS.strain hy
  set q := strainCutoff k with hqdef
  set ξ₁ := (S.remainder t).xi with hξ₁
  set Bν := Metric.ball (0 : ℝ^2) (ν / 2) with hBν
  set ξin := Bν.indicator ξ₁ with hξin
  set ξfar := Bνᶜ.indicator ξ₁ with hξfar
  have hsum : ∀ y, ξ₁ y = ξin y + ξfar y := fun y ↦
    (Set.indicator_self_add_compl_apply Bν ξ₁ y).symm
  set far : ℝ^2 → ℝ := fun y ↦
    (P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y) * ξfar y with hfar
  set G := P.strainForcing D.approx (S.remainder t) (S.perturbation P χ ν t)
    (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ 1
  set W' : PerturbationState := ⟨(S.remainder t).omega, (S.remainder t).eta, ξin⟩ with hW'
  -- the pointwise bounds of `η₁` and of the inner part of `ξ₁`
  have hη : ∀ y ∈ quadrant, |W'.eta y| ≤ energyThreshold / strainWeight 1 y := fun y hy ↦ by
    have h := abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hy 1 fun h ↦ absurd h (by decide)
    exact abs_le_div_strainWeight_of_le 1 hy h.1 h.2
  have hξ : ∀ y ∈ quadrant, |W'.xi y| ≤ energyThreshold / strainWeight 2 y := fun y hy ↦ by
    change |ξin y| ≤ _
    by_cases hyB : y ∈ Bν
    · rw [hξin, Set.indicator_of_mem hyB]
      have hyν : ‖y‖ < ν / 2 := by simpa [hBν] using hyB
      have h := abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hy 2 fun _ ↦ hyν
      exact abs_le_div_strainWeight_of_le 2 hy h.1 h.2
    · rw [hξin, Set.indicator_of_notMem hyB, abs_zero]
      exact div_nonneg hE0 (strainWeight_pos 2 hy).le
  have hibp := strainPairing_transport_eq (c := P.spatialRate) (V := P.totalVelocityField ψ)
    (q := q) (g := (S.remainder t).eta) hI.contDiffOn
    (contDiff_strainCutoff k).contDiffOn (P.contDiffOn_totalVelocityField hP hI.stream)
    (fun y hy ↦ P.divergence_totalVelocityField hP hI.stream hy) hI.transport hI.kernel
    hI.majorant
  have hG' : IntegrableOn (fun y ↦ q y * strainKernel y * (G y + far y)) quadrant :=
    (hI.forcing.add hF).congr_fun (fun y _ ↦ by simp only [Pi.add_apply]; ring)
      isOpen_quadrant.measurableSet
  have hmain : 4 / Real.pi * |strainPairing q (fun y ↦ G y + far y)| ≤
      B.scalar.strainLinear k + a ^ 2 * B.scalar.strainNonlinear k := by
    refine abs_strainPairing_le_of_split hG' hI.transport hI.pairing hI.kernel
      (fun y hy ↦ ?_) hibp
      (fun y hy ↦ FrozenProfile.abs_forcingIntegrand_one_le (bf := B.forcing.relax a)
        (W₁ := W') C.residual C.velocityRemainder (W₀ := ⟨(S.remainder t).omega, 0, 0⟩) rfl hE₃
        hS.odd hS.stream hk hy (hη y hy) (hξ y hy) (hD y hy))
      (C.strain.linear_aemeasurable k) (C.strain.linear_le k)
      (C.strain.nonlinear_relax_le C.residual C.forcing_nonneg ha k)
      (FrozenProfile.strain_mul_pairing_le hstrain hγ) (C.strain.strainLinear_nonneg k)
      (mul_nonneg (sq_nonneg a) (C.strain.strainNonlinear_nonneg k))
    simp only [G, far]
    rw [P.strainForcing_one_eq D.approx hS hy]
    simp only [Fin.castSucc_one, PerturbationState.component_one, W']
    rw [show (S.remainder t).xi y = ξin y + ξfar y from hsum y]
    ring
  have hsplit : strainPairing q (fun y ↦ G y + far y) =
      strainPairing q G + strainPairing q far := by
    unfold strainPairing
    rw [← integral_add hI.forcing hF]
    exact setIntegral_congr_fun isOpen_quadrant.measurableSet fun y _ ↦ by ring
  have hfar : |strainPairing q far| ≤ ∫ y in quadrant, |q y * strainKernel y * far y| :=
    abs_integral_le_integral_abs
  have hpi : (0 : ℝ) ≤ 4 / Real.pi := by positivity
  have e : strainPairing q G = strainPairing q (fun y ↦ G y + far y) - strainPairing q far := by
    rw [hsplit]; ring
  rw [e]
  calc 4 / Real.pi * |strainPairing q (fun y ↦ G y + far y) - strainPairing q far|
      ≤ 4 / Real.pi * |strainPairing q (fun y ↦ G y + far y)| +
          4 / Real.pi * |strainPairing q far| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) hpi
    _ ≤ _ := add_le_add hmain (mul_le_mul_of_nonneg_left hfar hpi)

end SplitHistory

end Euler.BoundaryBlowup

namespace Boussinesq.BoundaryBlowup.FrozenProfile.Spec

open Set

variable {P : FrozenProfile}

/-- `v̄^N_x` is bounded on the open upper half-plane, from (Decay) of `φ̄^N`. -/
theorem exists_abs_numericalVelocityDeriv_zero_one_le (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ upperHalfPlane, |P.numericalVelocityDeriv 0 1 x| ≤ C := by
  obtain ⟨C, hC⟩ := hP.numericalStream_decay
  have hα := hP.farFieldExponent_mem
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have h := hC 2 (by norm_num) x hx
  have hφ : ContDiffAt ℝ 2 P.numericalStream x :=
    (hP.numericalStream_regular.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)).of_le (by norm_num)
  have hfun : (fun y ↦ IncompressibleFlow.planarStreamVelocity P.numericalStream y 1) =
      fun y ↦ (∂[(0 : Fin 2)] P.numericalStream) y := by
    funext y; simp
  rw [P.numericalVelocityDeriv_eqOn 0 1 hx, hfun,
    secondPartialDeriv_eq_iteratedFDeriv_apply 0 0 hφ]
  have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hr0 : (0 : ℝ) ≤ (1 + ‖x‖) ^ (2 + P.farFieldExponent - ((2 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  have hr1 : (1 + ‖x‖) ^ (2 + P.farFieldExponent - ((2 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by push_cast; linarith [hα.2])
  calc |iteratedFDeriv ℝ 2 P.numericalStream x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1]|
      ≤ ‖iteratedFDeriv ℝ 2 P.numericalStream x‖ *
          ∏ i, ‖(![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] : Fin 2 → ℝ^2) i‖ :=
        (iteratedFDeriv ℝ 2 P.numericalStream x).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 2 P.numericalStream x‖ := by simp [Fin.prod_univ_two]
    _ ≤ C * (1 + ‖x‖) ^ (2 + P.farFieldExponent - ((2 : ℕ) : ℝ)) := h
    _ ≤ max C 0 * (1 + ‖x‖) ^ (2 + P.farFieldExponent - ((2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hr0
    _ ≤ max C 0 := mul_le_of_le_one_right (le_max_right _ _) hr1

end Boussinesq.BoundaryBlowup.FrozenProfile.Spec

namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE
open scoped ENNReal Topology

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The far bound of `ξ₁`** from `E_{4,m}`: beyond `|y| = ν/2` the weight of `ξ₁` is the far
weight `p₆₅ |y|^{1/7}`, so `|ξ₁(y)| p₆₅ |y|^{1/7} ≤ E`. -/
theorem abs_xi_mul_farWeight_le_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {y : ℝ^2}
    (hy : y ∈ quadrant) (hyν : ν / 2 ≤ ‖y‖) : |W₁.xi y| * farWeight 0 y ≤ E := by
  have hξ : weightedNorm W₁.xi (modifiedDecayWeight ν) ≤ modifiedEnergy₄ ν W₁ W :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have h' := (enorm_le_weightedNorm (f := W₁.xi) (ρ := modifiedDecayWeight ν) hy).trans
    (hξ.trans hE)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hE0, modifiedDecayWeight_of_le hyν,
    abs_mul, abs_of_nonneg (farWeight_nonneg 0 y)] at h'
  exact h'

/-- The radial inequality of the far tail: for `1/2 ≤ R ≤ r`,
`r⁻² (r^{1/7})⁻¹ ≤ 3^{29/14} R^{-1/14} (1 + r)^{-29/14}`. -/
private theorem inv_sq_mul_inv_rpow_le {R r : ℝ} (hR : 1 / 2 ≤ R) (hRr : R ≤ r) :
    (r ^ 2)⁻¹ * (r ^ (1 / 7 : ℝ))⁻¹ ≤
      3 ^ (29 / 14 : ℝ) * R ^ (-(1 / 14) : ℝ) * (1 + r) ^ (-(29 / 14) : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := hR0.trans_le hRr
  have e1 : (r ^ 2)⁻¹ * (r ^ (1 / 7 : ℝ))⁻¹ = r ^ (-(1 / 14) : ℝ) * r ^ (-(29 / 14) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr0.le, ← Real.rpow_neg hr0.le,
      ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    norm_num
  have h1 : r ^ (-(1 / 14) : ℝ) ≤ R ^ (-(1 / 14) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hR0 hRr (by norm_num)
  have h3 : (1 + r) / 3 ≤ r := by linarith
  have h2 : r ^ (-(29 / 14) : ℝ) ≤ ((1 + r) / 3) ^ (-(29 / 14) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
  have e2 : ((1 + r) / 3) ^ (-(29 / 14) : ℝ) = 3 ^ (29 / 14 : ℝ) * (1 + r) ^ (-(29 / 14) : ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      div_eq_mul_inv, inv_inv, mul_comm]
  rw [e1]
  have hp1 : 0 ≤ r ^ (-(29 / 14) : ℝ) := Real.rpow_nonneg hr0.le _
  have hp2 : 0 ≤ R ^ (-(1 / 14) : ℝ) := Real.rpow_nonneg hR0.le _
  calc r ^ (-(1 / 14) : ℝ) * r ^ (-(29 / 14) : ℝ)
      ≤ R ^ (-(1 / 14) : ℝ) * ((1 + r) / 3) ^ (-(29 / 14) : ℝ) :=
        mul_le_mul h1 h2 hp1 hp2
    _ = _ := by rw [e2]; ring

namespace SplitHistory

variable {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}

/-- **The far tail of `ξ₁` in the `η` pairings**, the weighted-integral bound of Part I,
Section 6.4.8: at a bootstrap time with the coefficients within `a c_m E_*`, for a half-plane
stream `ψ` of `ω`, a weight `q` of the strain functionals and uniform bounds `|v̄^N_x| ≤ C_v`,
`strainFreeGradient ≤ M_g`, the coupling `F = (v̄^N_x + V_x) ξ₁` beyond `|x| = ν/2` is integrable
against `q f_*`, and
`∫ |q f_* F| ≤ (C_v + a M_g) (E_*/p₆₅) 3^{29/14} I (ν/2)^{-1/14}` with
`I = ∫ (1 + |y|)^{-29/14}`: there `|ξ₁| ≤ E_*/(p₆₅ |y|^{1/7})`, `|f_*| ≤ |y|⁻²` and
`|V_x| ≤ a M_g`. -/
theorem IsBootstrapTime.integrableOn_farCoupling_and_le (hP : P.Spec) (C : Certificates P D B)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 1 ≤ ν) {a : ℝ} (ha : 1 ≤ a)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ a * (B.spaceTime.coefficient m * energyThreshold))
    {ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) (k : Fin 4)
    {Cv Mg : ℝ} (hCv : ∀ x ∈ upperHalfPlane, |P.numericalVelocityDeriv 0 1 x| ≤ Cv)
    (hMg : ∀ j, ∀ x ∈ quadrant, B.forcing.strainFreeGradient j x ≤ Mg) :
    IntegrableOn (fun y ↦ strainCutoff k y * strainKernel y *
        ((P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y) *
          (Metric.ball (0 : ℝ^2) (ν / 2))ᶜ.indicator (S.remainder t).xi y)) quadrant ∧
      ∫ y in quadrant, |strainCutoff k y * strainKernel y *
          ((P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y) *
            (Metric.ball (0 : ℝ^2) (ν / 2))ᶜ.indicator (S.remainder t).xi y)| ≤
        (Cv + a * Mg) * energyThreshold / decayCoeff 2 4 * 3 ^ (29 / 14 : ℝ) *
          (∫ y : ℝ^2, (1 + ‖y‖) ^ (-(29 / 14) : ℝ)) * (ν / 2) ^ (-(1 / 14) : ℝ) := by
  obtain ⟨Rs, hfield, -, -, -⟩ := C.separated.exists_separated
  have hS := ht.history.toIsSupportedHistory
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  have hstrain := ht.streamStrain_eq hP C hν0 hψ
  have hD : ∀ y ∈ quadrant, (B.forcing.relax a).Dominates P D.approx (S.finiteRankPart P D χ ν t)
      (residualOperator P D (S.coefficient P D χ ν) t) ψ y := fun y hy ↦
    ht.dominates_relax hP C hν0 ha hb hψ hstrain hy
  have hq0 : 0 ≤ a := zero_le_one.trans ha
  have hp : (0 : ℝ) < decayCoeff 2 4 := by norm_num [decayCoeff]
  have hx₀ : (!₂[1, 1] : ℝ^2) ∈ quadrant := by simp [quadrant]
  have hMg0 : 0 ≤ Mg := ((C.forcing_nonneg _ hx₀).2.2.2.1 1).trans (hMg 1 _ hx₀)
  have hCv0 : 0 ≤ Cv := (abs_nonneg _).trans (hCv _ (by
    rw [upperHalfPlane_eq_setOf]; simp : (!₂[1, 1] : ℝ^2) ∈ upperHalfPlane))
  set Bν := Metric.ball (0 : ℝ^2) (ν / 2) with hBν
  set R : ℝ := ν / 2 with hRdef
  have hR : 1 / 2 ≤ R := by rw [hRdef]; linarith
  set A : ℝ := (Cv + a * Mg) * energyThreshold / decayCoeff 2 4 with hAdef
  have hA0 : 0 ≤ A := by positivity
  set F : ℝ^2 → ℝ := fun y ↦ strainCutoff k y * strainKernel y *
    ((P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y) *
      Bνᶜ.indicator (S.remainder t).xi y) with hFdef
  set g : ℝ^2 → ℝ := fun y ↦
    A * 3 ^ (29 / 14 : ℝ) * R ^ (-(1 / 14) : ℝ) * (1 + ‖y‖) ^ (-(29 / 14) : ℝ) with hgdef
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ by
    have : (0 : ℝ) ≤ (1 + ‖y‖) ^ (-(29 / 14) : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have : (0 : ℝ) ≤ R ^ (-(1 / 14) : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  -- the pointwise bound
  have hbound : ∀ y ∈ quadrant, |F y| ≤ g y := by
    intro y hy
    by_cases hyR : ‖y‖ < R
    · have hyB : y ∉ Bνᶜ := by simpa [hBν] using hyR
      simp only [hFdef, Set.indicator_of_notMem hyB, mul_zero, abs_zero]
      exact hg0 y
    · push Not at hyR
      have hyB : y ∈ Bνᶜ := by simpa [hBν] using hyR
      have hr0 : 0 < ‖y‖ := (by linarith : (0 : ℝ) < R).trans_le hyR
      have hq1 : |strainCutoff k y| ≤ 1 := by
        have h := odeCutoff_mem_Icc y
        fin_cases k <;> simp [strainCutoff, abs_of_nonneg h.1, h.2]
      have hf := abs_strainKernel_le hy
      have hVx : |P.modifiedVelocity ψ .vx y| ≤ a * Mg :=
        (hD y hy).strainFreeGradient.2.1.trans (mul_le_mul_of_nonneg_left (hMg 1 y hy) hq0)
      have hv : |P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y| ≤ Cv + a * Mg :=
        (abs_add_le _ _).trans (add_le_add (hCv y (by rw [upperHalfPlane_eq_setOf]; exact hy.2))
          hVx)
      have hxi := abs_xi_mul_farWeight_le_of_modifiedEnergy₄ hE0 hE hy (by rw [← hRdef]; exact hyR)
      have hw : farWeight 0 y = decayCoeff 2 4 * ‖y‖ ^ (1 / 7 : ℝ) := by simp [farWeight]
      rw [hw] at hxi
      have hpos : 0 < (decayCoeff 2 4 : ℝ) * ‖y‖ ^ (1 / 7 : ℝ) :=
        mul_pos hp (Real.rpow_pos_of_pos hr0 _)
      have hξ : |(S.remainder t).xi y| ≤ energyThreshold / (decayCoeff 2 4 * ‖y‖ ^ (1 / 7 : ℝ)) :=
        (le_div_iff₀ hpos).2 hxi
      have hrad := inv_sq_mul_inv_rpow_le hR hyR
      simp only [hFdef, Set.indicator_of_mem hyB, abs_mul]
      have hrp : 0 < ‖y‖ ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hr0 _
      calc |strainCutoff k y| * |strainKernel y| *
            (|P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y| *
              |(S.remainder t).xi y|)
          ≤ 1 * (‖y‖ ^ 2)⁻¹ * ((Cv + a * Mg) *
              (energyThreshold / (decayCoeff 2 4 * ‖y‖ ^ (1 / 7 : ℝ)))) := by
            gcongr
        _ = A * ((‖y‖ ^ 2)⁻¹ * (‖y‖ ^ (1 / 7 : ℝ))⁻¹) := by
            rw [hAdef]; field_simp
        _ ≤ A * (3 ^ (29 / 14 : ℝ) * R ^ (-(1 / 14) : ℝ) * (1 + ‖y‖) ^ (-(29 / 14) : ℝ)) :=
            mul_le_mul_of_nonneg_left hrad hA0
        _ = g y := by rw [hgdef]; ring
  -- the majorant is integrable
  have hfin : ((Module.finrank ℝ (ℝ^2) : ℕ) : ℝ) < 29 / 14 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hI := integrable_one_add_norm (E := ℝ^2) (μ := volume) hfin
  have hgi : Integrable g := by
    simpa [hgdef, mul_assoc] using hI.const_mul (A * 3 ^ (29 / 14 : ℝ) * R ^ (-(1 / 14) : ℝ))
  -- measurability of the integrand
  have hm := isOpen_quadrant.measurableSet
  have hH : quadrant ⊆ {y : ℝ^2 | 0 ≤ y 1} := fun y hy ↦ le_of_lt hy.2
  have hU := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hvbar : ContinuousOn (P.numericalVelocityDeriv 0 1) quadrant := by
    have hφ := hP.numericalStream_regular.contDiffOn
    have e : (fun y ↦ P.numericalVelocity y 1) =
        PDE.partialDerivWithin 0 P.numericalStream {y | 0 ≤ y 1} := by
      funext y; simp [FrozenProfile.numericalVelocity]
    have h2 : ContDiffOn ℝ 2 (PDE.partialDerivWithin 0 (PDE.partialDerivWithin 0
        P.numericalStream {y | 0 ≤ y 1}) {y | 0 ≤ y 1}) {y | 0 ≤ y 1} :=
      (hφ.partialDerivWithin (m := 3) 0 hU (by norm_num)).partialDerivWithin (m := 2) 0 hU
        (by norm_num)
    refine (h2.continuousOn.mono hH).congr fun y _ ↦ ?_
    simp only [FrozenProfile.numericalVelocityDeriv, e]
  have hVxc : ContinuousOn (P.modifiedVelocity ψ .vx) quadrant := by
    have hε := hP.isJetStream_poissonErrorStream.contDiffOn
    have h1 : ContDiffOn ℝ 0 (PDE.partialDerivWithin 0 (PDE.partialDerivWithin 0 ψ
        {y | 0 ≤ y 1}) {y | 0 ≤ y 1}) {y | 0 ≤ y 1} :=
      (hψ.contDiffOn.partialDerivWithin (m := 1) 0 hU (by norm_num)).partialDerivWithin
        (m := 0) 0 hU (by norm_num)
    have h2 : ContDiffOn ℝ 0 (PDE.partialDerivWithin 0 (PDE.partialDerivWithin 0
        P.poissonErrorStream {y | 0 ≤ y 1}) {y | 0 ≤ y 1}) {y | 0 ≤ y 1} :=
      (hε.partialDerivWithin (m := 3) 0 hU (by norm_num)).partialDerivWithin (m := 0) 0 hU
        (by norm_num)
    exact ((h1.continuousOn.add h2.continuousOn).mono hH).congr fun y _ ↦ rfl
  have hξc : ContinuousOn (S.remainder t).xi quadrant :=
    (hS.continuousOn_remainder hP Rs hfield 2).comp
      (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦
        ⟨by rw [upperHalfPlane_eq_setOf]; exact hy.2, ht.mem⟩
  have hFm : AEStronglyMeasurable F (volume.restrict quadrant) :=
    (((contDiff_strainCutoff k).continuous.aestronglyMeasurable.mul
      (continuousOn_strainKernel.aestronglyMeasurable hm)).mul
      ((hvbar.add hVxc).aestronglyMeasurable hm |>.mul
        ((hξc.aestronglyMeasurable hm).indicator measurableSet_ball.compl)))
  have hFi : IntegrableOn F quadrant :=
    Integrable.mono' hgi.integrableOn hFm
      ((ae_restrict_iff' hm).2 (Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact hbound y hy))
  refine ⟨hFi, ?_⟩
  calc ∫ y in quadrant, |F y| ≤ ∫ y in quadrant, g y :=
        setIntegral_mono_on hFi.abs hgi.integrableOn hm hbound
    _ ≤ ∫ y, g y := setIntegral_le_integral hgi (Eventually.of_forall hg0)
    _ = _ := by
        rw [hgdef, integral_const_mul]
        ring

/-- **The Euler strain forcing is the comparison plus the Boussinesq strain forcing**:
`G^E_j = (∂ₜ⁺W₁ⱼ - T^B_j) + G^B_j`, with `T^B` the right side and `G^B` the strain forcing of the
modified system (5.103) at the Euler state, for any streams `ψ₁` and `ψ`. -/
theorem strainForcing_eq_add (j : Fin 2) (ψ₁ ψ : ℝ^2 → ℝ) :
    S.strainForcing P D χ ν j t = fun x ↦
      ((S.remainderDeriv P D χ ν t).component j.castSucc x -
        P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
          (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
          j.castSucc x) +
      P.strainForcing D.approx (S.remainder t) (S.perturbation P χ ν t)
        (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ j x := by
  funext x
  fin_cases j
  · simp [SplitHistory.strainForcing, FrozenProfile.strainForcing]; ring
  · simp [SplitHistory.strainForcing, FrozenProfile.strainForcing]

/-- **The pairings of the Euler strain forcings converge** at the times of `(0, T₀)` for every
weight `q` continuous on the quadrant with `|q| ≤ 1`: `G^E_j` is `∂ₜ⁺W₁ⱼ` minus multiples of `W₁ⱼ`
and `η₁`, and their pairings converge. -/
theorem IsSupportedHistory.integrableOn_strainForcing (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (C : Certificates P D B) (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    {q : ℝ^2 → ℝ} (hq : ContinuousOn q quadrant) (hq1 : ∀ y, |q y| ≤ 1) (j : Fin 2)
    (htI : t ∈ Ioo 0 S.horizon) :
    IntegrableOn (fun y ↦ q y * strainKernel y * S.strainForcing P D χ ν j t y) quadrant := by
  have hm := isOpen_quadrant.measurableSet
  have hEform : S.strainForcing P D χ ν j t = fun x ↦
      (S.remainderDeriv P D χ ν t).component j.castSucc x -
        ![P.numericalVorticityRate, 2 * P.numericalVorticityRate] j *
          (S.remainder t).component j.castSucc x -
        ![(1 : ℝ), 0] j * (S.remainder t).component (1 : Fin 2).castSucc x := by
    funext x
    fin_cases j <;> simp [SplitHistory.strainForcing]
  have hD := (h.hasDerivWithinAt_strainPairing hP C hν hν0 hq hq1 j htI).1
  have hW := h.integrableOn_strainPairing hP C hν hν0 hq hq1 j (Ioo_subset_Icc_self htI)
  have hWη := h.integrableOn_strainPairing hP C hν hν0 hq hq1 1 (Ioo_subset_Icc_self htI)
  rw [hEform]
  exact ((hD.sub (hW.const_mul (![P.numericalVorticityRate, 2 * P.numericalVorticityRate] j))).sub
    (hWη.const_mul (![(1 : ℝ), 0] j))).congr_fun (fun y _ ↦ by simp only [Pi.sub_apply]; ring) hm

/-- **The strain pairing of an Euler strain forcing** at a bootstrap time of `(0, T₀)`: for the
weight `q_k` and the component `j` of the strain functional `k`, with the coefficients within
`a c_m E_*`, half-plane streams `ψ₁`, `ψ`, the regularity of the Boussinesq form and a bound `K'` of
the pairing of `∂ₜ⁺W₁ⱼ - T^B_j`, the pairing of `G^E_j` is within `Γ_k + a² N_k + K'` plus the far
tail of `ξ₁` (for `η`). Since `G^E_j = (∂ₜ⁺W₁ⱼ - T^B_j) + G^B_j` and the pairings of `G^E_j` and
`G^B_j` converge, the pairing splits. -/
theorem IsBootstrapTime.abs_strainPairing_strainForcing_le (hP : P.Spec) (C : Certificates P D B)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (htI : t ∈ Ioo 0 S.horizon) (hν : 1 ≤ ν)
    (hνL : 4 * B.spaceTime.support < ν) {a : ℝ} (ha : 1 ≤ a)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ a * (B.spaceTime.coefficient m * energyThreshold))
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) (k : Fin 4) {j : Fin 2}
    (hjk : strainComponent k = j)
    (hI : P.IsStrainRegular D.approx (S.remainder t) (S.perturbation P χ ν t)
      (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
      (strainCutoff k) j) {K' : ℝ}
    (hcmp : 4 / Real.pi * |strainPairing (strainCutoff k) (fun x ↦
      (S.remainderDeriv P D χ ν t).component j.castSucc x -
        P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
          (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
          j.castSucc x)| ≤ K')
    {Cv Mg : ℝ} (hCv : ∀ x ∈ upperHalfPlane, |P.numericalVelocityDeriv 0 1 x| ≤ Cv)
    (hMg : ∀ j, ∀ x ∈ quadrant, B.forcing.strainFreeGradient j x ≤ Mg) :
    4 / Real.pi * |strainPairing (strainCutoff k) (S.strainForcing P D χ ν j t)| ≤
      B.scalar.strainLinear k + a ^ 2 * B.scalar.strainNonlinear k + K' +
        4 / Real.pi * ((Cv + a * Mg) * energyThreshold / decayCoeff 2 4 * 3 ^ (29 / 14 : ℝ) *
          (∫ y : ℝ^2, (1 + ‖y‖) ^ (-(29 / 14) : ℝ)) * (ν / 2) ^ (-(1 / 14) : ℝ)) := by
  have hS := ht.history.toIsSupportedHistory
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  have hpi : (0 : ℝ) ≤ 4 / Real.pi := by positivity
  have hm := isOpen_quadrant.measurableSet
  have hq : ContinuousOn (strainCutoff k) quadrant :=
    (contDiff_strainCutoff k).continuous.continuousOn
  have hq1 : ∀ y, |strainCutoff k y| ≤ 1 := fun y ↦ by
    have h := odeCutoff_mem_Icc y
    fin_cases k <;> simp [strainCutoff, abs_of_nonneg h.1, h.2]
  -- the Euler forcing is the comparison plus the Boussinesq forcing
  have hGE := strainForcing_eq_add (S := S) (P := P) (D := D) (χ := χ) (ν := ν) (t := t) j ψ₁ ψ
  -- the pairings converge
  have hW := hS.integrableOn_strainPairing hP C hνL hν0 hq hq1 j ht.mem
  have hGEi := hS.integrableOn_strainForcing hP C hνL hν0 hq hq1 j htI
  set Δ : ℝ^2 → ℝ := fun x ↦ (S.remainderDeriv P D χ ν t).component j.castSucc x -
    P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
      (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
      j.castSucc x with hΔ
  set GB := P.strainForcing D.approx (S.remainder t) (S.perturbation P χ ν t)
    (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ j
    with hGB
  have hΔi : IntegrableOn (fun y ↦ strainCutoff k y * strainKernel y * Δ y) quadrant :=
    (hGEi.sub hI.forcing).congr_fun (fun y _ ↦ by
      simp only [Pi.sub_apply, hGE]; ring) hm
  have hsplit : strainPairing (strainCutoff k) (S.strainForcing P D χ ν j t) =
      strainPairing (strainCutoff k) Δ + strainPairing (strainCutoff k) GB := by
    unfold strainPairing
    rw [← integral_add hΔi hI.forcing, hGE]
    exact setIntegral_congr_fun hm fun y _ ↦ by ring
  -- the Boussinesq forcing at the Euler state
  have hscal := abs_scalarFunctional_le_of_modifiedEnergy₄ hE0 hE
  obtain ⟨hFi, hFle⟩ := ht.integrableOn_farCoupling_and_le hP C hν ha hb hψ k hCv hMg
  have hTail := mul_le_mul_of_nonneg_left hFle hpi
  have hTail0 : 0 ≤ 4 / Real.pi * ∫ y in quadrant, |strainCutoff k y * strainKernel y *
      ((P.numericalVelocityDeriv 0 1 y + P.modifiedVelocity ψ .vx y) *
        (Metric.ball (0 : ℝ^2) (ν / 2))ᶜ.indicator (S.remainder t).xi y)| :=
    mul_nonneg hpi (integral_nonneg fun y ↦ abs_nonneg _)
  have hBous : 4 / Real.pi * |strainPairing (strainCutoff k) GB| ≤
      B.scalar.strainLinear k + a ^ 2 * B.scalar.strainNonlinear k +
        4 / Real.pi * ((Cv + a * Mg) * energyThreshold / decayCoeff 2 4 * 3 ^ (29 / 14 : ℝ) *
          (∫ y : ℝ^2, (1 + ‖y‖) ^ (-(29 / 14) : ℝ)) * (ν / 2) ^ (-(1 / 14) : ℝ)) := by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · -- (χ_ode, ω)
      obtain rfl : j = 0 := hjk.symm
      have hγ : |strainAtOrigin (fun y ↦ (S.remainder t).omega y * strainCutoff 0 y)| ≤
          strainEnergyScale 0 * energyThreshold := by
        simpa [scalarFunctional, strainCutoff, strainEnergyScale] using hscal 0
      have h := ht.abs_strainPairing_strainForcing_zero_le hP C hν0 ha hb hψ₁ hψ
        (k := 0) rfl hγ hI
      linarith
    · -- (χ_ode, η)
      obtain rfl : j = 1 := hjk.symm
      have hγ : |strainAtOrigin (fun y ↦ (S.remainder t).eta y * strainCutoff 1 y)| ≤
          strainEnergyScale 1 * energyThreshold := by
        simpa [scalarFunctional, strainCutoff, strainEnergyScale] using hscal 1
      have h := ht.abs_strainPairing_strainForcing_one_le hP C hν0 ha hb hψ₁ hψ
        (k := 1) rfl hγ hI hFi
      linarith
    · -- (1, η)
      obtain rfl : j = 1 := hjk.symm
      have hγ : |strainAtOrigin (fun y ↦ (S.remainder t).eta y * strainCutoff 2 y)| ≤
          strainEnergyScale 2 * energyThreshold := by
        simpa [scalarFunctional, strainCutoff, strainEnergyScale] using hscal 3
      have h := ht.abs_strainPairing_strainForcing_one_le hP C hν0 ha hb hψ₁ hψ
        (k := 2) rfl hγ hI hFi
      linarith
    · -- (1, ω)
      obtain rfl : j = 0 := hjk.symm
      have hint : IntegrableOn (fun y ↦ strainKernel y * (S.remainder t).omega y) quadrant :=
        hW.congr_fun (fun y _ ↦ by simp [strainCutoff]) hm
      have hγ : |strainAtOrigin (fun y ↦ (S.remainder t).omega y * strainCutoff 3 y)| ≤
          strainEnergyScale 3 * energyThreshold := by
        simpa [strainCutoff, strainEnergyScale] using
          abs_strainAtOrigin_le_of_modifiedEnergy₄ C hE0 hE hint
      have h := ht.abs_strainPairing_strainForcing_zero_le hP C hν0 ha hb hψ₁ hψ
        (k := 3) rfl hγ hI
      linarith
  rw [hsplit]
  calc 4 / Real.pi * |strainPairing (strainCutoff k) Δ + strainPairing (strainCutoff k) GB|
      ≤ 4 / Real.pi * |strainPairing (strainCutoff k) Δ| +
          4 / Real.pi * |strainPairing (strainCutoff k) GB| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hpi
    _ ≤ _ := by linarith

end SplitHistory

/-! ### The regularity of the pairings of the Boussinesq form -/

/-- The closed upper half-plane is convex, closed, contains the origin and has unique
derivatives. -/
private theorem closedUpperHalfPlane_props :
    Convex ℝ {y : ℝ^2 | 0 ≤ y 1} ∧ IsClosed {y : ℝ^2 | 0 ≤ y 1} ∧
      UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} ∧ (0 : ℝ^2) ∈ {y : ℝ^2 | 0 ≤ y 1} :=
  ⟨convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2)).isLinear 0,
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous,
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1, by simp⟩

/-- **The stream field of a stream vanishing on the wall and on the axis is `O(|y|)`** on every
ball of the closed upper half-plane, for a stream `C²` up to the wall. -/
private theorem exists_norm_streamField_le {F : ℝ^2 → ℝ} (hF : ContDiffOn ℝ 2 F {y | 0 ≤ y 1})
    (hwall : ∀ x : ℝ^2, x 1 = 0 → F x = 0) (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → F x = 0)
    (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ y : ℝ^2, 0 ≤ y 1 → ‖y‖ ≤ R → ‖streamField F y‖ ≤ C * ‖y‖ := by
  have hU := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hp : ∀ i : Fin 2, ContDiffOn ℝ 1 (PDE.partialDerivWithin i F {y | 0 ≤ y 1})
      {y | 0 ≤ y 1} := fun i ↦ hF.partialDerivWithin i hU (by norm_num)
  have hd0 : DifferentiableWithinAt ℝ F {y | 0 ≤ y 1} (0 : ℝ^2) :=
    (hF.differentiableOn (by norm_num)) 0 (by simp)
  have hz0 : PDE.partialDerivWithin 0 F {y | 0 ≤ y 1} 0 = 0 :=
    partialDerivWithin_eq_zero_of_ray 0 (by simp) hd0 fun t _ ↦ hwall _ (by simp)
  have hz1 : PDE.partialDerivWithin 1 F {y | 0 ≤ y 1} 0 = 0 :=
    partialDerivWithin_eq_zero_of_ray 1 (by simp) hd0 fun t ht ↦
      haxis _ (by simp) (by simpa using ht)
  obtain ⟨hH, hHc, -, hH0⟩ := closedUpperHalfPlane_props
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_norm_le_mul_norm_of_contDiffOn hH hHc hU (hp 0) hH0 hz0 R
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_le_mul_norm_of_contDiffOn hH hHc hU (hp 1) hH0 hz1 R
  refine ⟨C₁ + C₀, by positivity, fun y hy hyR ↦ ?_⟩
  refine (EuclideanSpace.norm_le_abs_add_abs_fin_two _).trans ?_
  have e0 : (streamField F y) 0 = -PDE.partialDerivWithin 1 F {y | 0 ≤ y 1} y := by
    simp [streamField]
  have e1 : (streamField F y) 1 = PDE.partialDerivWithin 0 F {y | 0 ≤ y 1} y := by
    simp [streamField]
  rw [e0, e1, abs_neg, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  have := (hC₁ y hy hyR).2
  have := (hC₀ y hy hyR).2
  linarith

namespace SplitHistory

variable {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}

/-- **The regularity of `W₁` at one time of the horizon**: every component of `W₁(t)` is `C¹` on
the open quadrant, with a bounded derivative on each bounded part of it, since there it is the
restriction of a function `C²` up to the wall (the solution part minus the `C³` Duhamel sum of
the modes). -/
theorem IsSupportedHistory.contDiffOn_remainder_and_norm_fderiv_le
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (ht : t ∈ Icc 0 S.horizon) (j : Fin 3) (r : ℝ) :
    ContDiffOn ℝ 1 ((S.remainder t).component j) quadrant ∧
      ∃ N, 0 ≤ N ∧ ∀ y ∈ quadrant, ‖y‖ ≤ r →
        ‖fderiv ℝ ((S.remainder t).component j) y‖ ≤ N := by
  obtain ⟨_, k, _, _, _, T, hA, hT₀⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hk := hA.order
  have hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y t :=
    ((hA.slices t ht').2.1).of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hω2 : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t :=
    ((hA.slices t ht').1.1).of_le (by exact_mod_cast (show 2 ≤ k by omega))
  have hWs : ∀ i, IsSmoothToBoundary 2 ((S.perturbation P χ ν t).component i) :=
    S.isSmoothToBoundary_perturbation hP hA.cutoff hω2 hθ
  have hreg : ∀ i, ContDiff ℝ 3 ((S.finiteRankPart P D χ ν t).component i) :=
    C.contDiff_duhamelSum_component ht.1 (h.split.continuousOn_coefficient_Icc ht)
  -- `W₁ⱼ` is the restriction of a function `C²` up to the wall
  obtain ⟨F, hFc, hFeq⟩ := hWs j
  have hGc : ContDiffOn ℝ 2 (fun y ↦ F y - (S.finiteRankPart P D χ ν t).component j y)
      {y | 0 ≤ y 1} := hFc.sub ((hreg _).of_le (by norm_num)).contDiffOn
  have hgG : ∀ y ∈ quadrant, (S.remainder t).component j y =
      F y - (S.finiteRankPart P D χ ν t).component j y := fun y hy ↦ by
    rw [h.split.eq_sub t ht, PerturbationState.sub_component, Pi.sub_apply,
      hFeq (show y ∈ upperHalfPlane from hy.2)]
  have hev : ∀ y ∈ quadrant, (S.remainder t).component j =ᶠ[𝓝 y]
      fun z ↦ F z - (S.finiteRankPart P D χ ν t).component j z := fun y hy ↦
    Filter.mem_of_superset (isOpen_quadrant.mem_nhds hy) fun z hz ↦ hgG z hz
  have hg : ContDiffOn ℝ 1 ((S.remainder t).component j) quadrant :=
    ((hGc.of_le (by norm_num)).mono fun y (hy : y ∈ quadrant) ↦ (le_of_lt hy.2 : 0 ≤ y 1)).congr
      hgG
  obtain ⟨hH, hHc, hU, hH0⟩ := closedUpperHalfPlane_props
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_le_mul_norm_of_contDiffOn
    (f := fun y ↦ (F y - (S.finiteRankPart P D χ ν t).component j y) -
      (F 0 - (S.finiteRankPart P D χ ν t).component j 0)) hH hHc hU
    ((hGc.of_le (by norm_num)).sub contDiffOn_const) hH0 (sub_self _) r
  refine ⟨hg, Cd, hCd0, fun y hy hyr ↦ ?_⟩
  have hHy : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y := Filter.mem_of_superset (isOpen_quadrant.mem_nhds hy)
    fun z (hz : z ∈ quadrant) ↦ (le_of_lt hz.2 : 0 ≤ z 1)
  have e : fderiv ℝ (fun z ↦ F z - (S.finiteRankPart P D χ ν t).component j z) y =
      fderivWithin ℝ (fun z ↦ (F z - (S.finiteRankPart P D χ ν t).component j z) -
        (F 0 - (S.finiteRankPart P D χ ν t).component j 0)) {z | 0 ≤ z 1} y := by
    rw [fderivWithin_of_mem_nhds hHy, fderiv_sub_const]
  rw [(hev y hy).fderiv_eq, e]
  exact (hCd y (le_of_lt hy.2) hyr).1

/-- **The strain pairings of the Boussinesq form at the Euler state are regular** once the
pairing of the forcing converges, at every time of the horizon of a supported history with
`4 L₂ < ν`, for a half-plane stream `ψ` of `ω`: `W₁ⱼ(t)` is the restriction of a function `C²` up
to the wall, it is `O(y₀)` inside `2 S(t)` and vanishes beyond, and the velocity `ū^N + U` is
`O(|y|)` on bounded sets, since the streams `φ̄^N`, `ψ` and `ψ̄ - φ̄^N` vanish on the wall and on
the axis. -/
theorem IsSupportedHistory.isStrainRegular (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (C : Certificates P D B) (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    (ht : t ∈ Icc 0 S.horizon) {ψ₁ ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {q : ℝ^2 → ℝ}
    (hq : IsStrainWeight q) (j : Fin 2) {R : PerturbationState}
    (hF : IntegrableOn (fun y ↦ q y * strainKernel y * P.strainForcing D.approx (S.remainder t)
      (S.perturbation P χ ν t) (S.finiteRankPart P D χ ν t) R ψ₁ ψ j y) quadrant) :
    P.IsStrainRegular D.approx (S.remainder t) (S.perturbation P χ ν t)
      (S.finiteRankPart P D χ ν t) R ψ₁ ψ q j := by
  set r := 2 * S.support t with hrdef
  obtain ⟨hg, Cd, hCd0, hdn⟩ := h.contDiffOn_remainder_and_norm_fderiv_le hP C ht j.castSucc r
  -- `|W₁ⱼ| ≤ K y₀` inside `2 S(t)` and `W₁ = 0` beyond
  obtain ⟨K, hK0, hK⟩ := h.exists_abs_remainder_le hP C hν0 ht r
  have hgn : ∀ y ∈ quadrant, ‖y‖ ≤ r → |(S.remainder t).component j.castSucc y| ≤ K * ‖y‖ :=
    fun y hy hyr ↦ (hK y hy hyr j).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_apply_le_norm y 0)) hK0)
  have hg0 : ∀ y ∈ quadrant, r < ‖y‖ → (S.remainder t).component j.castSucc y = 0 :=
    fun y hy hyr ↦ h.remainder_eq_zero C.spaceTime hν hν0 ht hy.2 hyr j.castSucc
  -- the velocity `ū^N + U` is `O(|y|)` on bounded sets
  have hwall : ∀ {f : ℝ^2 → ℝ}, (∀ x₁ : ℝ, f (horizontalBoundaryPoint x₁) = 0) →
      ∀ x : ℝ^2, x 1 = 0 → f x = 0 := fun hf x hx ↦ by
    have hxe : x = horizontalBoundaryPoint (x 0) := by
      ext i
      fin_cases i
      · simp
      · simpa using hx
    rw [hxe]
    exact hf _
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_streamField_le
    (hP.numericalStream_regular.contDiffOn.of_le (by norm_num))
    (hwall hP.numericalStream_boundary)
    (fun x h0 h1 ↦ hP.numericalStream_odd.apply_eq_zero h0 h1) r
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_streamField_le hψ.contDiffOn (hwall hψ.boundary)
    (fun x h0 h1 ↦ hψ.odd.apply_eq_zero h0 h1) r
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_norm_streamField_le
    (hP.poissonErrorStream_contDiffOn.of_le (by norm_num))
    hP.isJetStream_poissonErrorStream.boundary
    (fun x h0 h1 ↦ by
      simp only [FrozenProfile.poissonErrorStream, hP.stream.odd.apply_eq_zero h0 h1,
        hP.numericalStream_odd.apply_eq_zero h0 h1, sub_zero]) r
  have hb : ∀ y ∈ quadrant, ‖y‖ ≤ r →
      ‖P.totalVelocityField ψ y‖ ≤ (C₁ + C₂ + C₃) * ‖y‖ := by
    intro y hy hyr
    have hy1 : 0 ≤ y 1 := le_of_lt hy.2
    have e : P.totalVelocityField ψ y = streamField P.numericalStream y +
        (streamField ψ y + streamField P.poissonErrorStream y) := by
      rw [FrozenProfile.totalVelocityField, FrozenProfile.modifiedVelocityField_eq,
        FrozenProfile.numericalVelocity_eq_streamField]
      rfl
    rw [e]
    calc _ ≤ ‖streamField P.numericalStream y‖ +
          (‖streamField ψ y‖ + ‖streamField P.poissonErrorStream y‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ C₁ * ‖y‖ + (C₂ * ‖y‖ + C₃ * ‖y‖) :=
          add_le_add (hC₁ y hy1 hyr) (add_le_add (hC₂ y hy1 hyr) (hC₃ y hy1 hyr))
      _ = _ := by ring
  refine hP.isStrainRegular_of_eq_zero hq hg hψ.contDiffOn (C := max K Cd) (by positivity)
    (le_max_of_le_left hK0) hb (fun y hy hyr ↦ (hgn y hy hyr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun y hy hyr ↦ (hdn y hy hyr).trans (le_max_right _ _)) hg0 hF

end SplitHistory

/-- The relaxation of a nonlinear budget: `(1 + K δ)² N ≤ N + μ (2K + K²) M δ` for
`0 ≤ N ≤ μ M`, `K ≥ 0` and `0 ≤ δ ≤ 1`. -/
private theorem sq_mul_le_add_of_le {N μ M K δ : ℝ} (hN0 : 0 ≤ N) (hN : N ≤ μ * M)
    (hK : 0 ≤ K) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 + K * δ) ^ 2 * N ≤ N + μ * ((2 * K + K ^ 2) * M * δ) := by
  have hδδ : δ ^ 2 ≤ δ := by nlinarith
  have ha2 : (1 + K * δ) ^ 2 - 1 ≤ (2 * K + K ^ 2) * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hδδ (sq_nonneg K)]
  have h1 : ((1 + K * δ) ^ 2 - 1) * N ≤ (2 * K + K ^ 2) * δ * N :=
    mul_le_mul_of_nonneg_right ha2 hN0
  have h2 : (2 * K + K ^ 2) * δ * N ≤ (2 * K + K ^ 2) * δ * (μ * M) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  nlinarith

/-- The final bookkeeping of the strain bounds: the comparison and the tail, both at most a
multiple of `σ`, and the relaxation cost fit in `μ K σ` for `μ ≥ 15`. -/
private theorem strain_bookkeeping {Γ N μ M K₁ δ σ Kc T e₁ e₂ e₃ : ℝ} (hμ : 15 ≤ μ)
    (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hδσ : δ ≤ σ) (hσ : 0 ≤ σ) (hKc : 0 ≤ Kc) (hT : 0 ≤ T)
    (h₁ : e₁ ≤ N + μ * ((2 * K₁ + K₁ ^ 2) * M * δ)) (h₂ : e₂ ≤ Kc * σ) (h₃ : e₃ ≤ T * σ) :
    Γ + e₁ + e₂ + e₃ ≤ Γ + N + μ * (((2 * K₁ + K₁ ^ 2) * M + (Kc + T) / 15) * σ) := by
  have hA : 0 ≤ (2 * K₁ + K₁ ^ 2) * M := by positivity
  have hB : 0 ≤ (Kc + T) / 15 * σ := by positivity
  have h4 : μ * ((2 * K₁ + K₁ ^ 2) * M * δ) ≤ μ * ((2 * K₁ + K₁ ^ 2) * M * σ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδσ hA) (by linarith)
  have h5 : (Kc + T) * σ ≤ μ * ((Kc + T) / 15 * σ) := by
    have e : (Kc + T) * σ = 15 * ((Kc + T) / 15 * σ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hμ hB
  nlinarith

/-- **The strain forcing bounds of the Euler split** (`StrainForcingBounds`, the hypothesis of
`exists_hasScalarEvolution_isScalarBound`) for `γ ≤ 1/14`, from two inputs with their constants
`K_c`, `ν_c` chosen before `ν`, `δ`, the history and the time:

* `hcmp`: the comparison of `∂ₜ⁺W₁` with the Boussinesq right side `T^B` in the strain pairings
  (the pairing half of `exists_strainForcingComparison`, Part I, Section 6.4.9);
* `hΔ`: the convergence of these pairings for `q = 1`, hence for `q = χ_ode` (the convergence
  half of `exists_strainForcingComparison`). Since the pairing
  of `G^E` converges (`SplitHistory.IsSupportedHistory.integrableOn_strainForcing`), so does that
  of the Boussinesq forcing `G^B`, and the other conditions of `FrozenProfile.IsStrainRegular` hold
  (`SplitHistory.IsSupportedHistory.isStrainRegular`).

The pairing of `G^E` is that of `G^B` up to `hcmp`; `G^B` is within `Γ_k + q² N_k` with
`q = 1 + K₁ δ` (`SplitHistory.IsBootstrapTime.abs_strainPairing_strainForcing_le`), the far tail
of `ξ₁` costs `C ν^{-1/14}`, and `(q² - 1) N_k ≤ (2 K₁ + K₁²) δ μ_k M`
(`Certificates.strainNonlinear_le_mul_budgetBound`). All errors are at most `μ_k K (δ + ν^{-γ})`,
since `μ_k ≥ 15`. With this theorem the strain scalars of the Euler energy are estimated with
the Boussinesq budgets. -/
theorem exists_strainForcingBounds (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν₂ γ Kc νc : ℝ} (hγ : γ ≤ 1 / 14) (hKc : 0 ≤ Kc) (hνc : 0 < νc)
    (hcmp : ∀ ν, νc ≤ ν → ∀ δ, δ ≤ νc⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → t ∈ Ioo 0 S.horizon → ∀ ψ₁ ψ : ℝ^2 → ℝ,
      IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ q : ℝ^2 → ℝ, (q = odeCutoff ∨ q = 1) → ∀ j : Fin 2,
        4 / Real.pi * |strainPairing q (fun x ↦
          (S.remainderDeriv P D χ ν t).component j.castSucc x -
            P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
              (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
              j.castSucc x)| ≤ Kc * (δ + ν ^ (-γ)))
    (hΔ : ∀ ν, νc ≤ ν → ∀ δ, δ ≤ νc⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → t ∈ Ioo 0 S.horizon → ∀ ψ₁ ψ : ℝ^2 → ℝ,
      IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j : Fin 2,
        IntegrableOn (fun x ↦ strainKernel x *
          ((S.remainderDeriv P D χ ν t).component j.castSucc x -
            P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
              (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
              j.castSucc x)) quadrant) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ StrainForcingBounds P D B χ ν₂ K ν₁ γ := by
  obtain ⟨K₁, ν₁', hK₁, hν₁', hK⟩ := exists_abs_coefficient_le_mul hP C (χ := χ) (ν₂ := ν₂)
  obtain ⟨Cv, hCv0, hCv⟩ := hP.exists_abs_numericalVelocityDeriv_zero_one_le
  obtain ⟨Mg, hMg⟩ := C.exists_strainFreeGradient_le
  set Mg' := max Mg 0 with hMg'def
  have hMg' : ∀ j, ∀ x ∈ quadrant, B.forcing.strainFreeGradient j x ≤ Mg' := fun j x hx ↦
    (hMg j x hx).trans (le_max_left _ _)
  have hMg'0 : 0 ≤ Mg' := le_max_right _ _
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hp : (0 : ℝ) < decayCoeff 2 4 := by norm_num [decayCoeff]
  have hpi : (0 : ℝ) ≤ 4 / Real.pi := by positivity
  set I₀ := ∫ y : ℝ^2, (1 + ‖y‖) ^ (-(29 / 14) : ℝ) with hI₀def
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun y ↦ Real.rpow_nonneg (by positivity) _
  set T := 4 / Real.pi * ((Cv + (1 + K₁) * Mg') * energyThreshold / decayCoeff 2 4 *
    3 ^ (29 / 14 : ℝ) * I₀ * 2 ^ (1 / 14 : ℝ)) with hTdef
  have hT0 : 0 ≤ T := by positivity
  set M := P.budgetBound D B with hMdef
  have hM : 0 ≤ M := FrozenProfile.budgetBound_nonneg
  set K := (2 * K₁ + K₁ ^ 2) * M + (Kc + T) / 15 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set L := B.spaceTime.support with hLdef
  set ν₁ := max (max ν₁' νc) (max 1 (4 * |L| + 1)) with hν₁def
  have hν₁1 : 1 ≤ ν₁ := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨hN0, hN1, hN3, hN2⟩ := C.strainNonlinear_le_mul_budgetBound
  rw [← hMdef] at hN0 hN1 hN3 hN2
  have hNode := C.strainFiniteRank_nonneg
  have hle₁ : ν₁' ≤ ν₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hle₂ : νc ≤ ν₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hle₃ : 4 * |L| + 1 ≤ ν₁ := (le_max_right _ _).trans (le_max_right _ _)
  clear_value Mg' I₀ T M K L ν₁
  have hwk : ∀ k : Fin 4, IsStrainWeight (strainCutoff k) := by
    intro k
    fin_cases k
    exacts [isStrainWeight_odeCutoff, isStrainWeight_odeCutoff, isStrainWeight_one,
      isStrainWeight_one]
  -- the bound at one time, for every strain functional
  have key : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Ioo 0 S.horizon, S.IsInnerPremise P B χ ν t →
      ∀ (k : Fin 4) (μ : ℝ), 15 ≤ μ → B.scalar.strainNonlinear k ≤ μ * M →
        4 / Real.pi * |strainPairing (strainCutoff k)
          (S.strainForcing P D χ ν (strainComponent k) t)| ≤
          B.scalar.strainLinear k + B.scalar.strainNonlinear k + μ * (K * (δ + ν ^ (-γ))) := by
    intro ν hν δ hδ S hS t htI hp' k μ hμ hNk
    have ht : S.IsBootstrapTime P D χ ν B ν₂ δ t :=
      ⟨hS, Ioo_subset_Icc_self htI, hp'.1, hp'.2⟩
    have hν1 : 1 ≤ ν := hν₁1.trans hν
    have hν0 : 0 < ν := zero_lt_one.trans_le hν1
    have hνL : 4 * L < ν := by
      have : 4 * L ≤ 4 * |L| := by linarith [le_abs_self L]
      linarith
    have hν₁'ν : ν₁' ≤ ν := hle₁.trans hν
    have hνcν : νc ≤ ν := hle₂.trans hν
    have hδ' : δ ≤ ν₁'⁻¹ := hδ.trans (inv_anti₀ (zero_lt_one.trans_le hν₁') hle₁)
    have hδc : δ ≤ νc⁻¹ := hδ.trans (inv_anti₀ hνc hle₂)
    obtain ⟨-, ⟨ψ₁, hψ₁⟩, ψ, hψ⟩ := hS.toIsSupportedHistory.exists_isHalfPlaneStream hP C hν0
      ht.mem (ht.energy_le ⟨ht.mem.1, le_rfl⟩)
    have hδ0 := hS.toIsSupportedHistory.delta_pos
    have hδ1 : δ ≤ 1 := hδ.trans (inv_le_one_of_one_le₀ hν₁1)
    have ha : 1 ≤ 1 + K₁ * δ := le_add_of_nonneg_right (by positivity)
    have hb := hK ν hν₁'ν δ hδ' S t ht
    have hqk : strainCutoff k = odeCutoff ∨ strainCutoff k = 1 := by
      fin_cases k <;> simp [strainCutoff]
    -- the pairing of the Boussinesq forcing converges: it is that of `G^E` minus the comparison
    have hGEi := hS.toIsSupportedHistory.integrableOn_strainForcing hP C (hLdef ▸ hνL) hν0
      (contDiff_strainCutoff k).continuous.continuousOn (hwk k).abs_le (strainComponent k) htI
    have hΔi : IntegrableOn (fun x ↦ strainCutoff k x * strainKernel x *
        ((S.remainderDeriv P D χ ν t).component (strainComponent k).castSucc x -
          P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
            (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
            (strainComponent k).castSucc x)) quadrant :=
      IntegrableOn.congr_fun ((hΔ ν hνcν δ hδc S t ht htI ψ₁ ψ hψ₁ hψ (strainComponent k)).bdd_mul
        (c := 1) (contDiff_strainCutoff k).continuous.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact (hwk k).abs_le y))
        (fun y _ ↦ by ring) isOpen_quadrant.measurableSet
    have hGE := SplitHistory.strainForcing_eq_add (S := S) (P := P) (D := D) (χ := χ) (ν := ν)
      (t := t) (strainComponent k) ψ₁ ψ
    have hI := hS.toIsSupportedHistory.isStrainRegular hP C (hLdef ▸ hνL) hν0 ht.mem (ψ₁ := ψ₁)
      hψ (hwk k) (strainComponent k) (R := residualOperator P D (S.coefficient P D χ ν) t)
      ((hGEi.sub hΔi).congr_fun (fun y _ ↦ by simp only [Pi.sub_apply, hGE]; ring)
        isOpen_quadrant.measurableSet)
    have hC := hcmp ν hνcν δ hδc S t ht htI ψ₁ ψ hψ₁ hψ (strainCutoff k) hqk (strainComponent k)
    have hmain := ht.abs_strainPairing_strainForcing_le hP C htI hν1 (hLdef ▸ hνL) ha hb hψ₁ hψ k
      rfl hI hC hCv hMg'
    rw [← hI₀def] at hmain
    -- the bookkeeping
    have hνγ : 0 ≤ ν ^ (-γ) := (Real.rpow_pos_of_pos hν0 _).le
    have hδσ : δ ≤ δ + ν ^ (-γ) := le_add_of_nonneg_right hνγ
    have hσ0 : 0 ≤ δ + ν ^ (-γ) := add_nonneg hδ0.le hνγ
    have e1 := sq_mul_le_add_of_le (C.strain.strainNonlinear_nonneg k) hNk hK₁ hδ0.le hδ1
    have hrp : (ν / 2) ^ (-(1 / 14) : ℝ) ≤ 2 ^ (1 / 14 : ℝ) * ν ^ (-γ) := by
      rw [Real.div_rpow hν0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hν1 (by linarith))
        (by positivity)
    have haK : Cv + (1 + K₁ * δ) * Mg' ≤ Cv + (1 + K₁) * Mg' := by
      have : K₁ * δ ≤ K₁ := mul_le_of_le_one_right hK₁ hδ1
      have := mul_le_mul_of_nonneg_right this hMg'0
      linarith
    have htail : 4 / Real.pi * ((Cv + (1 + K₁ * δ) * Mg') * energyThreshold / decayCoeff 2 4 *
        3 ^ (29 / 14 : ℝ) * I₀ * (ν / 2) ^ (-(1 / 14) : ℝ)) ≤ T * (δ + ν ^ (-γ)) := by
      have hc0 : 0 ≤ Cv + (1 + K₁ * δ) * Mg' := by positivity
      calc 4 / Real.pi * ((Cv + (1 + K₁ * δ) * Mg') * energyThreshold / decayCoeff 2 4 *
            3 ^ (29 / 14 : ℝ) * I₀ * (ν / 2) ^ (-(1 / 14) : ℝ))
          ≤ 4 / Real.pi * ((Cv + (1 + K₁) * Mg') * energyThreshold / decayCoeff 2 4 *
            3 ^ (29 / 14 : ℝ) * I₀ * (2 ^ (1 / 14 : ℝ) * ν ^ (-γ))) := by
            gcongr
        _ = T * ν ^ (-γ) := by rw [hTdef]; ring
        _ ≤ T * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ0.le) hT0
    have := strain_bookkeeping (Γ := B.scalar.strainLinear k) hμ hM hK₁ hδσ hσ0 hKc hT0 e1
      le_rfl htail
    calc _ ≤ _ := hmain
      _ ≤ _ := this
      _ = _ := by rw [hKdef]
  refine ⟨K, ν₁, hK0, hν₁1, ⟨fun ν hν δ hδ S hS t htI hp' ↦ ?_, fun ν hν δ hδ S hS t htI hp' ↦ ?_,
    fun ν hν δ hδ S hS t htI hp' ↦ ?_, fun ν hν δ hδ S hS t htI hp' ↦ ?_⟩⟩
  · exact key ν hν δ hδ S hS t htI hp' 0 (scalarScale 0) (by norm_num [scalarScale]) hN0
  · exact key ν hν δ hδ S hS t htI hp' 1 (scalarScale 1) (by norm_num [scalarScale]) hN1
  · exact key ν hν δ hδ S hS t htI hp' 3 (scalarScale 2) (by norm_num [scalarScale])
      (by linarith)
  · exact key ν hν δ hδ S hS t htI hp' 2 (scalarScale 3) (by norm_num [scalarScale]) hN2

end Euler.BoundaryBlowup
