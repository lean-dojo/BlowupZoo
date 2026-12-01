/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.NonlinearModes
public import BoussinesqBlowup.Boundary.Stream.HalfPlaneStream
public import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
public import BoussinesqBlowup.Boundary.Stability.JetDefect
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoff
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness
import PDE.FDeriv.PartialDeriv.WordBounds
import BoussinesqBlowup.Boundary.FiniteRank.Representation

/-!
# The residual jets of the Euler split

## Motivation

The coefficients of the nonlinear modes of the Euler split contain the second-order jets at the
wall point of the Euler residual and of the operator difference on `Ŵ₂`. How far are these jets
from the jets of the Boussinesq residual, which the bundle controls? (step 4 of the Euler
outline, Part I, Section 6.4.5 after (6.87) and Section 6.4.9; questions `bb-steps` and
`bb-euler`)

## The idea

The coefficients `a^E_nl,k = c_ω D²ₖW(0) + D²ₖ(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)(0)` of the nonlinear modes of
the Euler split (Part I (6.89)) differ from the Boussinesq functionals by the jets
`Δₖ = D²ₖ(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)(0) - D²ₖF̄_2D(0)`, where `SplitHistory.residualJet` is the first
term. Part I computes the residual contribution after (6.87)
(`c₁ = δc̄_ω ω̄_xy(0) + 4 C_l θ̄_xx(0)`, `c₂ = c₃ = δc̄_ω θ̄_xxy(0)`) and estimates the
jet-corrected operator differences on `Ŵ₂` in Section 6.4.9. The Taylor expansions at the wall
point `0` of the two velocity laws give the identity

`Δₖ = d (D²ₖW̄(0) + D²ₖŴ₂(0)) + d₂ D²ₖW̄(0) + [k = 0] 4 C_l θ̄_xx(0)`,

with `d = u_x(Ψ̄)(0) - c_ω,2D(ω̄)` the difference of the 3D and 2D strains of the profile and
`d₂ = u_x(φ₂)(0) - c_ω,2D(ψ₂)` that of `Ŵ₂`. The jets at the wall point see the velocities
only through `u_x(0) = -v_y(0)`, `u_xy(0)` and `v_xx(0)`, and the last two agree for the two
laws: `u_xy(0) = ω_x(0)` by the stream equation and the wall condition, and
`v_xx(0) = φ_xxx(0) = 0` by differentiating the zero wall trace. The full
quadratic Taylor terms differ (`v_yy(0)` of the 3D law carries `C_l φ_xy(0)`), but they do not
enter. What remains comes from the strains at the origin: in the `ω` and `η` jets the transport
and rate terms leave `d` times the jet, in the `ξ` jet transport gives `-2d` and the stretching
`(2c̄_ω - v̄_y) ξ` gives `3d`; and `r⁻⁴ - 1 = 4 C_l y + O(y²)` gives the boundary term.
`ResidualJetIdentity` states the identity on the horizon of a supported history, and
`residualJetIdentity_of_certificates` (`JetIdentity.lean`) proves it from the third derivatives
of the rescaled streams at the wall (`exists_rescaledVelocity_higher` after scaling).

From the identity the estimate `ResidualJetEstimate` follows (`residualJetEstimate_of_identity`):
`|d| ≲ δ + ν^{-1/3}` (the weighted strain comparison of the truncated profile and the truncation
error), `|d₂| ≲ δ` (the weighted strain comparisons of `ω` and `ω₁`, and `c_ω,2D(ψ₂) = c_ω(ω̂₂)`),
`D²W₁(0) = 0` when `E_{4,m}` is finite (the decaying weights force `W₁ = o(|x|²)`), so
`|D²Ŵ₂(0)| = |D²W(0)| ≤ 10 E_*`, and `4 C_l |θ̄_xx(0)| ≤ 4 |θ̄_xx(0)| δ`.

## Main results

* `ResidualJetIdentity` (definition): the identity
  `Δₖ = d (D²ₖW̄(0) + D²ₖŴ₂(0)) + d₂ D²ₖW̄(0) + [k = 0] 4 C_l θ̄_xx(0)` on the horizon of every
  supported history. It is a predicate; `residualJetIdentity_of_certificates` proves it.
* `residualJetEstimate_of_identity`: from the identity there are `C₃` and `ν₁' ≥ ν₁` with
  `ResidualJetEstimate P D χ ν₂ C₃ ν₁' γ` for every `0 < γ ≤ 1/3` (all profiles with `P.Spec`,
  all data and budgets with the bundle, all budgets `bV` with
  `ModeVorticityCertificates D bV`).
* `exists_abs_modeStrain_sub_le`: `|u_x(φ₂)(0) - c_ω,2D(ψ₂)| ≤ K δ` under the bootstrap
  assumption and (6.91) on `[0, t)` (the same scope, all supported histories).
* `SplitHistory.IsSupportedHistory.originJet_finiteRankPart`: when `E_{4,m}` is finite the jets
  of `Ŵ₂` are those of the perturbation, since `isLittleO_remainder_of_modifiedEnergy₄` gives
  `W₁ = o(|x|²)` at the origin (all supported histories).
* `IsHalfPlaneStream.streamStrain_eq_of_eq_zero`: the 2D strain of a half-plane stream is the
  strain functional, for a `C²` odd vorticity that vanishes outside a ball;
  `exists_hasCompactSupport_eqOn_of_eq_zero`: the compactly supported extension.
* `Certificates.contDiff_duhamelSum_component`: every component of a Duhamel sum of the modes
  with continuous coefficients is `C³`; `SplitHistory.IsSplit.continuousOn_coefficient_Icc`;
  `SplitHistory.isSmoothToBoundary_perturbation`: the components of the perturbation are `C²`
  up to the boundary; `integrableOn_strainKernel_mul_of_abs_le_mul_norm`.

## Relations

The jets `SplitHistory.residualJet` and the estimate `ResidualJetEstimate` are defined in
`NonlinearModes.lean`. The strain comparisons are `exists_abs_rescaledStrain_perturbation_le`
and `exists_abs_rescaledStrain_profileStream_sub_le` (`Rate.lean`), and the weighted class of
`ω̂₂` is `finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`). The identity
is proved in `JetIdentity.lean`.

`exists_modifiedEnergy₄_lt_of_certificates` (`NonlinearStability.lean`) and `Closing.lean` use
`residualJetEstimate_of_identity`. `ForcingComparison.lean` uses the jets of `Ŵ₂`,
`RemainderJets.lean` the identity and the strain of the half-plane stream. The regularity
lemmas `Certificates.contDiff_duhamelSum_component` and
`SplitHistory.IsSplit.continuousOn_coefficient_Icc` are used in the modules of the finite-rank
comparison.

## What stays open

`ResidualJetIdentity` is a hypothesis of `residualJetEstimate_of_identity`; `JetIdentity.lean`
proves it. `ModeVorticityCertificates D bV` (the field `modeVorticity` of
`CylinderCertificates`), `P.Spec` and the bundle are hypotheses. The constants `C₃` and `ν₁'`
are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.5 after (6.87),
  (6.89)-(6.91), Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (tendsto_iteratedFDeriv_of_forall_word)

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- **The jet identity of the residual and of the operators on `Ŵ₂`**, the computation of Part I,
Section 6.4.5 after (6.87) and Section 6.4.9: for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, supported history
and time of its horizon,
`Δₖ = d (D²ₖW̄(0) + D²ₖŴ₂(0)) + d₂ D²ₖW̄(0) + [k = 0] 4 C_l θ̄_xx(0)` with
`d = u_x(Ψ̄)(0) - c_ω(ω̄)` and `d₂ = u_x(φ₂)(0) - c_ω,2D(ψ₂)`, where `Δₖ` is the difference
`S.residualJet - D²ₖF̄_2D(0)` of the jets of `F̄ + (𝓛 - 𝓛_2D) Ŵ₂` and of the Boussinesq residual.
It is a predicate; it holds for `P.Spec`, the bundle and `ν₁ > 0`
(`residualJetIdentity_of_certificates`). -/
def ResidualJetIdentity (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν₂ ν₁ : ℝ) :
    Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ →
    ∀ t ∈ Icc 0 S.horizon, ∀ k,
      S.residualJet P χ ν k t - P.residual.originJet k =
        (rescaledStrain (S.scale t) (S.profileStream t) - strainAtOrigin P.vorticity) *
            (P.state.originJet k + (S.finiteRankPart P D χ ν t).originJet k) +
          (rescaledStrain (S.scale t) (fun x ↦ S.stream t x - S.remainderStream t x) -
              streamStrain (S.modeStream t)) * P.state.originJet k +
          if k = 0 then 4 * S.scale t * xxDerivAtOrigin P.temperature else 0

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The strain integrand -/

/-- The strain integrand `f_* g` is integrable on the quadrant when `g` is continuous there,
`|g(y)| ≤ K |y|` and `g` vanishes beyond the radius `R`. -/
theorem integrableOn_strainKernel_mul_of_abs_le_mul_norm {g : ℝ^2 → ℝ} {K R : ℝ}
    (hK : 0 ≤ K) (hc : ContinuousOn g quadrant) (hlin : ∀ y ∈ quadrant, |g y| ≤ K * ‖y‖)
    (hsupp : ∀ y ∈ quadrant, R ≤ ‖y‖ → g y = 0) :
    IntegrableOn (fun y ↦ strainKernel y * g y) quadrant := by
  refine ((integrableOn_indicator_ball_inv_norm R).const_mul K).mono'
    ((continuousOn_strainKernel.mul hc).aestronglyMeasurable isOpen_quadrant.measurableSet)
    ((ae_restrict_iff' isOpen_quadrant.measurableSet).2 (Eventually.of_forall fun y hy ↦ ?_))
  have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hyR : ‖y‖ < R
  · have hmem : y ∈ Metric.ball (0 : ℝ^2) R := by simpa using hyR
    rw [Set.indicator_of_mem hmem]
    calc |strainKernel y| * |g y| ≤ (‖y‖ ^ 2)⁻¹ * (K * ‖y‖) :=
          mul_le_mul (abs_strainKernel_le hy) (hlin y hy) (abs_nonneg _) (by positivity)
      _ = K * ‖y‖⁻¹ := by field_simp
  · rw [hsupp y hy (not_lt.1 hyR), abs_zero, mul_zero]
    exact mul_nonneg hK (Set.indicator_nonneg (fun z _ ↦ inv_nonneg.2 (norm_nonneg z)) y)

/-! ### The strain of the half-plane stream of `Ŵ₂` -/

/-- A `Cⁿ` field odd in `x₀` that vanishes on the closed upper half-plane outside a ball agrees
there with the compactly supported odd `Cⁿ` field `χ_R ω`. -/
theorem exists_hasCompactSupport_eqOn_of_eq_zero {ω : ℝ^2 → ℝ} {n : ℕ} (hω : ContDiff ℝ n ω)
    (hodd : IsTangentiallyOdd ω) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → ω x = 0) :
    ∃ ω' : ℝ^2 → ℝ, ContDiff ℝ n ω' ∧ HasCompactSupport ω' ∧ IsTangentiallyOdd ω' ∧
      ∀ x : ℝ^2, 0 ≤ x 1 → ω' x = ω x := by
  set ω' : ℝ^2 → ℝ := fun x ↦ SobolevSpace.Approximation.radialCutoff R x * ω x with hω'
  have heq : ∀ x : ℝ^2, 0 ≤ x 1 → ω' x = ω x := fun x hx ↦ by
    rcases le_or_gt ‖x‖ R with h | h
    · simp only [hω', SobolevSpace.Approximation.radialCutoff_eq_one hR h, one_mul]
    · simp only [hω', hsupp x hx h, mul_zero]
  refine ⟨ω', ((SobolevSpace.Approximation.radialCutoff_contDiff R).of_le
    (WithTop.coe_le_coe.mpr le_top)).mul hω,
    (SobolevSpace.Approximation.radialCutoff_hasCompactSupport hR).mul_right,
    fun x hx ↦ ?_, heq⟩
  have hRx : 0 ≤ (PDE.Common.coordinateReflection 0 x) 1 := by
    rw [coordinateReflection_zero_apply_one]; exact hx
  rw [heq _ hRx, heq x hx, hodd x hx]

/-- **The 2D strain of a half-plane stream function is the strain functional** for a `C²`
vorticity odd in `x₀` that vanishes on the closed upper half-plane outside a ball: the cutoff
`χ_R ω` is compactly supported and agrees with `ω` on the closed half-plane, and
`IsHalfPlaneStream.streamStrain_eq` applies to it. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsHalfPlaneStream.streamStrain_eq_of_eq_zero
    {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : ContDiff ℝ 2 ω) (hodd : IsTangentiallyOdd ω) {R : ℝ}
    (hR : 0 < R) (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → ω x = 0) :
    streamStrain ψ = strainAtOrigin ω := by
  obtain ⟨ω', hω'c, hω's, hodd', heq⟩ := exists_hasCompactSupport_eqOn_of_eq_zero hω hodd hR hsupp
  rw [(hψ.congr_vorticity fun x hx ↦ heq x (le_of_lt hx)).streamStrain_eq hω'c hω's hodd']
  exact strainAtOrigin_congr fun y hy ↦ heq y hy.2.le

/-! ### The finite-rank part and the strain of its streams -/

/-- With the bundle, every component of a Duhamel sum
`∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` of the modes, for coefficients continuous on `[0, t]`, is a finite
combination of the `C³` spatial states of a separated representation, hence `C³`. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.contDiff_duhamelSum_component
    (C : Certificates P D B) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) :
    ContDiff ℝ 3 ((D.duhamelSum a t).component j) := by
  obtain ⟨R, hfield, -, -, -⟩ := C.separated.exists_separated
  have heq : (D.duhamelSum a t).component j = fun y ↦ ∑ m, ∑ k,
      (∫ r in 0..t, a m r * R.coeff m k (t - r)) * (R.field m k).component j y := by
    funext y
    rw [FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [R.duhamel_eq ht (ha m) m, PerturbationState.sum_component, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun m _ ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul (hfield m k j)

/-- On the horizon of a split history the coefficients are continuous on every `[0, t]`. -/
theorem SplitHistory.IsSplit.continuousOn_coefficient_Icc {χ : ℝ → ℝ} {ν : ℝ}
    {S : SplitHistory} (h : S.IsSplit P D χ ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (m : D.Mode) :
    ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) :=
  (h.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)

/-- **The 3D and 2D strains of the streams of `Ŵ₂`**: from `P.Spec`, the bundle and the
vorticity budgets of the modes there are `K ≥ 0` and `ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`,
`δ ≤ ν₁'⁻¹`, every supported history and every time of its horizon under the bootstrap assumption
and (6.91) on `[0, t)`, `|u_x(φ₂)(0) - c_ω,2D(ψ₂)| ≤ K δ`. With `φ₂ = φ - φ₁`,
`u_x(φ₂)(0) = u_x(φ)(0) - u_x(φ₁)(0)`; with `c_ω,2D(ψ₂) = c_ω(ω̂₂) = c_ω(ω) - c_ω(ω₁)`
(`IsHalfPlaneStream.streamStrain_eq_of_eq_zero`); and each 3D strain is within `C δ` of the 2D
strain (the weighted strain comparisons of `ω` and of `ω₁`). -/
theorem exists_abs_modeStrain_sub_le (hP : P.Spec) (C : Certificates P D B) {bV : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D bV) {χ : ℝ → ℝ} {ν₂ ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) :
    ∃ K ν₁', 0 ≤ K ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon,
        runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
        |rescaledStrain (S.scale t) (fun x ↦ S.stream t x - S.remainderStream t x) -
            streamStrain (S.modeStream t)| ≤ K * δ := by
  obtain ⟨CV, νV, hνV, hFV⟩ := finiteRankVorticityBound_of_certificates (χ := χ) (ν₂ := ν₂)
    hP C hV hν₁
  obtain ⟨νF', CF', hνF', hCF', hPS⟩ := exists_abs_rescaledStrain_perturbation_le (D := D) hP
  obtain ⟨νF, CF, hνF, -, hCF, hF⟩ := exists_abs_rescaledStrain_sub_strainAtOrigin_le
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M := 28 * (E * K₁) + 5 / 3 * E with hM
  have hM0 : 0 ≤ M := by positivity
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set Mp := perturbationClassBound CV with hMpdef
  have hMp0 : 0 ≤ Mp := perturbationClassBound_nonneg CV
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  set ν₁' := max (max νV (4 / νF')) (2 * (1 + L) / νF) with hν₁'def
  have hνVle : νV ≤ ν₁' := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨2 * CF' * Mp + CF * M * (2 * (1 + L)), ν₁', by positivity, hνV.trans hνVle,
    fun ν hν δ hδ S hS t ht hrun hmode ↦ ?_⟩
  have hνVpos : 0 < νV := hν₁pos.trans_le hνV
  have hνV' : νV ≤ ν := hνVle.trans hν
  have hν1 : 1 ≤ ν := (hν₁.trans hνV).trans hνV'
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hδV : δ ≤ νV⁻¹ := hδ.trans (inv_anti₀ hνVpos hνVle)
  have hδF' : δ ≤ νF' / 4 := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans (le_max_left _ _)))
    rwa [inv_div] at h
  have hδF : 2 * (1 + L) * δ ≤ νF := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδ0 : 0 ≤ δ := hS.delta_pos.le
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal E :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hrun.le
  obtain ⟨hV₁, hV₂⟩ := hFV ν hνV' δ hδV S hS t ht hrun hmode
  -- the perturbation
  have h1 : |rescaledStrain (S.scale t) (S.stream t) -
      strainAtOrigin (S.perturbation P χ ν t).omega| ≤ 2 * CF' * Mp * δ :=
    hPS hS hν1 hδF' ht hEt hV₁ hV₂
  obtain ⟨hωX, hωL⟩ := hS.perturbation_omega_mem_weighted hP ht hEt hV₁ hV₂
  -- the energy component
  obtain ⟨hω₁c, -, hIS, hcS', -, hsnw, hlin⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht hEt
  set c := S.scale t with hcdef
  set S' := 2 * S.support t + 2 * L + 1 with hS'def
  set ω := (S.perturbation P χ ν t).omega with hωdef
  set ω₁ := (S.remainder t).omega with hω₁def
  set ω₁' := PDE.Analysis.evenReflection ω₁ with hω₁'def
  have hω₁' : ∀ y : ℝ^2, 0 ≤ y 1 → ω₁ y = ω₁' y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hq : EqOn ω₁ ω₁' quadrant := fun y hy ↦ hω₁' y hy.2.le
  have hc : 0 < c := hIS.scale_pos
  have hS'1 : 1 ≤ S' := hIS.one_le
  have hcS'' : c * (1 + S') < 2 * (1 + L) * δ := hcS'
  have h2 : |rescaledStrain c (S.remainderStream t) - strainAtOrigin ω₁'| ≤ CF * c * S' * M :=
    hF hIS ((hcS'.trans_le hδF)) hsnw fun y hy ↦ (hlin y hy).trans
      (mul_le_mul_of_nonneg_right (by rw [hM]; nlinarith) (norm_nonneg _))
  rw [← strainAtOrigin_congr hq] at h2
  -- the linearity of the 3D strain
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hsω : IsRescaledStream c ω (S.stream t) :=
    (hA.solution.stream t ht').sub (hA.profileStream t ht')
  have hlin3 := rescaledStrain_sub hsω (hS.split.remainderStream t ht)
  -- the half-plane strain of `ψ₂`
  have hW₂ : S.perturbation P χ ν t - S.remainder t = S.finiteRankPart P D χ ν t := by
    rw [hS.split.eq_sub t ht, sub_sub_cancel]
  have hψ := hS.split.modeStream t ht
  rw [hW₂] at hψ
  have hω₂c : ContDiff ℝ 2 (S.finiteRankPart P D χ ν t).omega := by
    have h : ContDiff ℝ 3 ((S.finiteRankPart P D χ ν t).component 0) :=
      C.contDiff_duhamelSum_component ht.1 (hS.split.continuousOn_coefficient_Icc ht) 0
    simpa only [PerturbationState.component_zero] using h.of_le (by norm_num)
  have hω₂odd : IsTangentiallyOdd (S.finiteRankPart P D χ ν t).omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have hsupp₂ : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * L + 1 < ‖x‖ →
      (S.finiteRankPart P D χ ν t).omega x = 0 := fun x hx hxL ↦
    FiniteRankData.duhamelSum_component_eq_zero (j := 0)
      (fun m τ j z hτ hz hzL ↦ C.spaceTime.support.2 m τ j z hτ hz hzL) ht.1 hx
      (lt_abs_or_lt_of_two_mul_lt_norm hx (by
        have := le_max_left B.spaceTime.support 0
        linarith))
  have h3 : streamStrain (S.modeStream t) = strainAtOrigin (S.finiteRankPart P D χ ν t).omega :=
    hψ.streamStrain_eq_of_eq_zero hω₂c hω₂odd (by positivity) hsupp₂
  -- the linearity of the 2D strain
  have hχ := hA.cutoff
  have hωc : ContinuousOn ω quadrant :=
    (((hA.slices t ht').1.1.continuous.continuousOn).sub
      (continuousOn_truncatedProfile_fst hP hχ ν)).mono fun y hy ↦ hy.2.le
  have hiω : IntegrableOn (fun y ↦ strainKernel y * ω y) quadrant :=
    integrableOn_strainKernel_mul_of_abs_le_mul_norm hMp0 hωc (fun y hy ↦ hωL y hy.2)
      fun y hy hyS ↦ hS.perturbation_omega_eq_zero hν0 ht hy.2.le hyS
  have hiω₁ : IntegrableOn (fun y ↦ strainKernel y * ω₁ y) quadrant :=
    integrableOn_strainKernel_mul_of_abs_le_mul_norm (K := 5 / 3 * E) (mul_nonneg (by norm_num) hE0)
      (hω₁c.mono fun y hy ↦ hy.2.le) (fun y hy ↦ by rw [hω₁' y hy.2.le]; exact hlin y hy.2)
      fun y hy hyS ↦ by rw [hω₁' y hy.2.le]; exact hIS.support y hy.2.le hyS
  have h4 : strainAtOrigin (S.finiteRankPart P D χ ν t).omega =
      strainAtOrigin ω - strainAtOrigin ω₁ := by
    have h : (S.finiteRankPart P D χ ν t).omega = ω - ω₁ := by
      rw [← hW₂, PerturbationState.sub_omega]
    rw [h, strainAtOrigin_sub hiω hiω₁]
  -- the bound
  have hcS'δ : c * S' ≤ 2 * (1 + L) * δ := by
    have : c * S' ≤ c * (1 + S') := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have h5 : CF * c * S' * M ≤ CF * M * (2 * (1 + L)) * δ :=
    calc CF * c * S' * M = CF * M * (c * S') := by ring
      _ ≤ CF * M * (2 * (1 + L) * δ) := mul_le_mul_of_nonneg_left hcS'δ (mul_nonneg hCF hM0)
      _ = CF * M * (2 * (1 + L)) * δ := by ring
  rw [hlin3, h3, h4]
  have hsplit : rescaledStrain c (S.stream t) - rescaledStrain c (S.remainderStream t) -
      (strainAtOrigin ω - strainAtOrigin ω₁) =
      (rescaledStrain c (S.stream t) - strainAtOrigin ω) -
        (rescaledStrain c (S.remainderStream t) - strainAtOrigin ω₁) := by ring
  rw [hsplit]
  calc |(rescaledStrain c (S.stream t) - strainAtOrigin ω) -
        (rescaledStrain c (S.remainderStream t) - strainAtOrigin ω₁)|
      ≤ 2 * CF' * Mp * δ + CF * c * S' * M := (abs_sub _ _).trans (add_le_add h1 h2)
    _ ≤ (2 * CF' * Mp + CF * M * (2 * (1 + L))) * δ := by nlinarith

/-! ### The jets of `W₁` vanish when `E_{4,m}` is finite -/

/-- **The components of the perturbation are `C²` up to the boundary** for slices `ω ∈ C²`,
`θ ∈ C³`: `ω - ω̄₀`, and `θ_x - θ̄₀ₓ`, `θ_y - θ̄₀ᵧ` from `θ - θ̄₀ ∈ C³` on the closed upper
half-plane. -/
theorem SplitHistory.isSmoothToBoundary_perturbation (hP : P.Spec) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) {ν : ℝ} (S : SplitHistory) {t : ℝ}
    (hω : ContDiff ℝ 2 fun x ↦ S.sol.vorticity x t)
    (hθ : ContDiff ℝ 3 fun x ↦ S.sol.temperature x t) (j : Fin 3) :
    IsSmoothToBoundary 2 ((S.perturbation P χ ν t).component j) := by
  set Θ : ℝ^2 → ℝ := fun x ↦ S.sol.temperature x t - (truncatedProfile P χ ν).2 x
  have hΘ : IsSmoothToBoundary 3 Θ := IsSmoothToBoundary.of_contDiffOn
    (hθ.contDiffOn.sub (((contDiffOn_truncatedProfile hP hχ).2).of_le (by norm_num)))
  fin_cases j
  · exact IsSmoothToBoundary.of_contDiffOn
      (hω.contDiffOn.sub (((contDiffOn_truncatedProfile hP hχ).1).of_le (by norm_num)))
  · exact (hΘ.partialDeriv 0).congr (PerturbationState.ofScalars_eta_eqOn
      (fun x ↦ S.sol.vorticity x t - (truncatedProfile P χ ν).1 x) Θ).symm
  · exact (hΘ.partialDeriv 1).congr (PerturbationState.ofScalars_xi_eqOn
      (fun x ↦ S.sol.vorticity x t - (truncatedProfile P χ ν).1 x) Θ).symm

/-- **A finite `E_{4,m}` forces `W₁ = o(|x|²)` at the origin**: near the origin the decaying
weights of the inner components of `E_{4,m}` are those of `E₁`, `φⱼ ≳ |x|^{-29/10}`. -/
theorem isLittleO_remainder_of_modifiedEnergy₄ {ν : ℝ} (hν : 0 < ν) {W₁ W : PerturbationState}
    (hE : modifiedEnergy₄ ν W₁ W ≠ ⊤) (j : Fin 3) :
    W₁.component j =o[𝓝[quadrant] 0] fun x ↦ ‖x‖ ^ 2 := by
  set g : ℝ^2 → ℝ := fun x ↦ if ‖x‖ < ν / 2 then W₁.component j x else 0 with hg
  have hw : weightedNorm g (decayWeight j) < ⊤ := by
    refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_) (lt_top_iff_ne_top.2 hE)
    by_cases hxν : ‖x‖ < ν / 2
    · have h := le_innerEnergy (ν := ν) (W₁ := W₁) (W := W) (.decay j) (p := x)
        ⟨hx, fun _ ↦ hxν⟩
      simp only [EnergyComponent.scale, EnergyComponent.value, one_mul] at h
      rw [hg]
      simp only [hxν, ↓reduceIte]
      rw [Real.eNorm_eq_ofReal_abs]
      exact h.trans ((le_max_left _ _).trans (modifiedEnergy₄_eq_max ν W₁ W).ge)
    · simp only [hg, hxν, ↓reduceIte, zero_mul, eNorm_zero, zero_le]
  refine (isLittleO_sq_of_weightedNorm_lt_top j hw).congr' ?_ EventuallyEq.rfl
  have hball : Metric.ball (0 : ℝ^2) (ν / 2) ∈ 𝓝[quadrant] (0 : ℝ^2) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hball] with x hx
  have hxν : ‖x‖ < ν / 2 := by simpa using hx
  simp only [hg, hxν, ↓reduceIte]

/-- **The jets of `Ŵ₂` are those of the perturbation** when `E_{4,m}` is finite: on the horizon of
a supported history, `W = W₁ + Ŵ₂`, the second derivatives of `W₁` tend to zero at the origin
(`W₁` is `C²` up to the boundary and `o(|x|²)`), and `Ŵ₂` is `C³`. -/
theorem SplitHistory.IsSupportedHistory.originJet_finiteRankPart (hP : P.Spec)
    (C : Certificates P D B) {χ : ℝ → ℝ} {ν ν₂ δ : ℝ} {S : SplitHistory}
    (hS : S.IsSupportedHistory P D χ ν ν₂ δ) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν t ≠ ⊤) :
    (S.finiteRankPart P D χ ν t).originJet = (S.perturbation P χ ν t).originJet := by
  obtain ⟨_, k, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hk := hA.order
  have hω : ContDiff ℝ 2 fun x ↦ S.sol.vorticity x t :=
    ((hA.slices t ht').1.1).of_le (by exact_mod_cast (show 2 ≤ k by omega))
  have hθ : ContDiff ℝ 3 fun x ↦ S.sol.temperature x t :=
    ((hA.slices t ht').2.1).of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hW₂ : ∀ j, IsSmoothToBoundary 2 ((S.finiteRankPart P D χ ν t).component j) := fun j ↦
    (IsSmoothToBoundary.of_contDiff (C.contDiff_duhamelSum_component ht.1
      (hS.split.continuousOn_coefficient_Icc ht) j)).mono (by norm_num)
  have hsplit := hS.split.eq_sub t ht
  have hW₁ : ∀ j, IsSmoothToBoundary 2 ((S.remainder t).component j) := fun j ↦ by
    rw [hsplit, PerturbationState.sub_component]
    exact (S.isSmoothToBoundary_perturbation hP hA.cutoff hω hθ j).sub (hW₂ j)
  have hjets : ∀ j (a b : Fin 2), Tendsto (∂[b] (∂[a] ((S.remainder t).component j)))
      (𝓝[upperHalfPlane] 0) (𝓝 0) := fun j a b ↦
    ((hW₁ j).tendsto_jets_of_isLittleO_quadrant
      (isLittleO_remainder_of_modifiedEnergy₄ hν hE j)).2.2 a b
  have h₁ : ∀ j, Tendsto (iteratedFDeriv ℝ 2 ((S.remainder t).component j))
      (𝓝[upperHalfPlane] 0) (𝓝 0) := fun j ↦
    tendsto_iteratedFDeriv_of_forall_word 2 isOpen_upperHalfPlane (hW₁ j).contDiffOn
      self_mem_nhdsWithin fun w hw ↦ by
        rcases w with _ | ⟨b, _ | ⟨a, _ | ⟨c, w⟩⟩⟩
        · simp at hw
        · simp at hw
        · exact hjets j a b
        · simp only [List.length_cons] at hw; omega
  have hadd : S.perturbation P χ ν t = S.remainder t + S.finiteRankPart P D χ ν t := by
    rw [hsplit, sub_add_cancel]
  rw [hadd, PerturbationState.originJet_add_eq_of_tendsto (fun j ↦ (hW₁ j).contDiffOn) h₁ hW₂]

/-! ### The residual-jet estimate -/

/-- **The residual-jet estimate from the jet identity**: from `P.Spec`, the bundle, the
vorticity budgets of the modes and `ResidualJetIdentity` there are `C₃` and `ν₁' ≥ ν₁` with
`ResidualJetEstimate P D χ ν₂ C₃ ν₁' γ` for every `0 < γ ≤ 1/3`. With it the coefficients of the
nonlinear modes of the Euler split are compared with the Boussinesq functionals. Proof: in
`Δₖ = d (D²ₖW̄(0) + D²ₖŴ₂(0)) + d₂ D²ₖW̄(0) + [k = 0] 4 C_l θ̄_xx(0)`,
`|d| ≤ K (δ + ν^{-1/3})`, `|d₂| ≤ K₂ δ`, `|D²ₖŴ₂(0)| = |D²ₖW(0)| ≤ 10 E_*` (the jets of `W₁`
vanish), `|D²ₖW̄(0)|` is a constant of the profile and `C_l < δ`. -/
theorem residualJetEstimate_of_identity (hP : P.Spec) (C : Certificates P D B)
    {bV : D.Mode → ℝ} (hV : ModeVorticityCertificates D bV) {χ : ℝ → ℝ} {ν₂ ν₁ γ : ℝ}
    (hν₁ : 1 ≤ ν₁) (hγ3 : γ ≤ 1 / 3) (hI : ResidualJetIdentity P D χ ν₂ ν₁) :
    ∃ C₃ ν₁', ν₁ ≤ ν₁' ∧ ResidualJetEstimate P D χ ν₂ C₃ ν₁' γ := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, ν₁, le_rfl, fun ν _ δ _ S hS ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := hS.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨Kd, νP, hKd, hνP, hd⟩ := exists_abs_rescaledStrain_profileStream_sub_le (D := D) hP hχ
  obtain ⟨K₂, ν₂', hK₂, hν₂', hd₂⟩ := exists_abs_modeStrain_sub_le hP C hV (χ := χ) (ν₂ := ν₂) hν₁
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set Kp := ∑ k, |P.state.originJet k| with hKpdef
  have hKp : ∀ k, |P.state.originJet k| ≤ Kp := fun k ↦
    Finset.single_le_sum (f := fun k ↦ |P.state.originJet k|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_univ k)
  have hKp0 : 0 ≤ Kp := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  set Kθ := |xxDerivAtOrigin P.temperature| with hKθ
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  set ν₁' := max ν₂' (1 / νP) with hν₁'def
  refine ⟨Kd * (Kp + 10 * E) + K₂ * Kp + 4 * Kθ, ν₁', hν₂'.trans (le_max_left _ _),
    fun ν hν δ hδ S hS t ht hrun hmode k ↦ ?_⟩
  have hν₂'pos : 0 < ν₂' := hν₁pos.trans_le hν₂'
  have hνν₂' : ν₂' ≤ ν := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ ν := (hν₁.trans hν₂').trans hνν₂'
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hδ₂ : δ ≤ ν₂'⁻¹ := hδ.trans (inv_anti₀ hν₂'pos (le_max_left _ _))
  have hδP : δ ≤ νP := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rwa [one_div, inv_inv] at h
  have hδν₁ : δ ≤ ν₁⁻¹ := hδ₂.trans (inv_anti₀ hν₁pos hν₂')
  have hδ0 : 0 ≤ δ := hS.delta_pos.le
  have hνγ : ν ^ (-(1 / 3 : ℝ)) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hνγ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  -- the identity
  have hid := hI ν (hν₂'.trans hνν₂') δ hδν₁ S hS.toIsSupportedHistory t ht k
  -- the bounds
  have hd' := hd hS.toIsSupportedHistory hν1 hδP t ht
  have hd₂' := hd₂ ν hνν₂' δ hδ₂ S hS.toIsSupportedHistory t ht hrun hmode
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal E :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hrun.le
  have hEtop : S.energy P χ ν t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEt
  have hJ : (S.finiteRankPart P D χ ν t).originJet k = (S.perturbation P χ ν t).originJet k := by
    rw [hS.toIsSupportedHistory.originJet_finiteRankPart hP C hν0 ht hEtop]
  have hJb : |(S.finiteRankPart P D χ ν t).originJet k| ≤ 10 * E := by
    rw [hJ]; exact hS.abs_originJet_perturbation_le hP ht hE0 hEt k
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hc : 0 < S.scale t := hA.solution.scale_pos t ht'
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hcδ : S.scale t ≤ δ := by
    have := (hS.support t ht).trans_le (min_le_left _ _)
    nlinarith
  have hlast : |(if k = 0 then 4 * S.scale t * xxDerivAtOrigin P.temperature else 0)| ≤
      4 * Kθ * δ := by
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos hc]
      nlinarith [abs_nonneg (xxDerivAtOrigin P.temperature)]
    · rw [abs_zero]; positivity
  rw [hid]
  set d := rescaledStrain (S.scale t) (S.profileStream t) - strainAtOrigin P.vorticity
  set d₂ := rescaledStrain (S.scale t) (fun x ↦ S.stream t x - S.remainderStream t x) -
    streamStrain (S.modeStream t)
  have h1 : |d * (P.state.originJet k + (S.finiteRankPart P D χ ν t).originJet k)| ≤
      Kd * (δ + ν ^ (-γ)) * (Kp + 10 * E) := by
    rw [abs_mul]
    refine mul_le_mul (hd'.trans (mul_le_mul_of_nonneg_left (by linarith) hKd))
      ((abs_add_le _ _).trans (add_le_add (hKp k) hJb)) (abs_nonneg _) (by positivity)
  have h2 : |d₂ * P.state.originJet k| ≤ K₂ * δ * Kp := by
    rw [abs_mul]
    exact mul_le_mul hd₂' (hKp k) (abs_nonneg _) (by positivity)
  calc |d * (P.state.originJet k + (S.finiteRankPart P D χ ν t).originJet k) +
        d₂ * P.state.originJet k +
          (if k = 0 then 4 * S.scale t * xxDerivAtOrigin P.temperature else 0)|
      ≤ Kd * (δ + ν ^ (-γ)) * (Kp + 10 * E) + K₂ * δ * Kp + 4 * Kθ * δ :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) hlast)
    _ ≤ (Kd * (Kp + 10 * E) + K₂ * Kp + 4 * Kθ) * (δ + ν ^ (-γ)) := by
        have hKθ0 : 0 ≤ Kθ := abs_nonneg _
        have e1 : 0 ≤ K₂ * Kp * ν ^ (-γ) := by positivity
        have e2 : 0 ≤ 4 * Kθ * ν ^ (-γ) := by positivity
        nlinarith

end Euler.BoundaryBlowup
