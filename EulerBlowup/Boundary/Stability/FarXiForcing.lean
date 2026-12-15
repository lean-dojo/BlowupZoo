/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FarXiVelocity
public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability
public import EulerBlowup.Boundary.Stability.InnerEstimate

/-!
# The two-point estimate of `η₁`, `ξ₁` on the pairs reaching far (the field `far`)

## Motivation

Does the Boussinesq two-point (Hölder) estimate of `η₁` and `ξ₁`, evaluated at the state of the
Euler bootstrap, still hold on the pairs of points that reach beyond the circle `|x| = ν/2`,
where the energy controls `ξ₁` only with the far weights, and how much is lost? (step 4 of the
Euler outline, the comparison of Part I, Section 6.4.8; questions `bb-steps` and `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.8: for 3D Euler the energy `E_{4,m}` controls `ξ₁` beyond
`|x| = ν/2` only with the far weights, `|ξ₁ ψ₃|(y) ≲ |y|^{1/6 - α_{g,n}} E_*`, where the Boussinesq
two-point estimate (D.12)-(D.16) of the components `η₁` and `ξ₁` reads `|ξ₁ ψ₃| ≤ R₂ =
(ψ₃/φ_{M,3}) E_*` at the endpoints. This module proves that on the pairs reaching
`max(|x|, |z|) ≥ ν/2` the Boussinesq two-point forcing at the Euler state is within the
Boussinesq budget up to `K (δ + ν^{-γ₀})`, `γ₀ = α_{g,n} - 1/3 = 10⁻⁸` (`farPairExponent`).

The profile is a numerical approximation, not a steady state: its residual stays in the forcing
through `F̄_loc`, bounded by the residual tables, and the Poisson error through the
combined velocity `U = u(ω + ε̄)`.

The two-point forcing is the sum of a linear and a nonlinear forcing.

* The linear forcing is treated in `FarXiLinear.lean`: it is within the linear table up to
  `K E_* ν^{-1/6}`.
* The nonlinear forcing reads `ξ₁` at an endpoint only in the stretching and the transport.
  With the endpoint error `e = farXiError`, which is `|ξ₁ ψ₃|` beyond `|y| = ν/2` and zero
  inside, `|ξ₁ ψ₃| ≤ R₂ + e` on the quadrant. The bounds of the two pieces are additive in the
  endpoint bounds (`NonlinearTableState.holderTransport_le_of_bounds_add`,
  `stretchHolderBound_add`), so the pieces are within the Boussinesq envelopes plus two errors.
  The stretching error is `B_j |δŨ_g| e(z)`, with `B_j = μ_{h,j} gⱼ(x - z)`. By the velocity
  regularity of `FarXiVelocity.lean`, `B_j |δU_g| ≲ |z|^{1/6}`, and `e(z) ≲ |z|^{1/6 - α_{g,n}}`:
  this is the term `|x|^{1/3 - α_{g,n}}` of the paper, and the source of the exponent `γ₀`. The
  transport errors are `B_j |δT_A| e(z) + B_j |δT_c| (e(x) + e(z))`, for the strain-free rate
  `T_A` and the strain rate `T_c`; they are bounded because the combined velocity `U` and the
  strain field `(x₀, -x₁)` are fields of linear growth. The term `2 U_x(0) ξ₁` of the stretching
  stays in the budget. The pieces that do not read `W₁` (the finite-rank term, the local
  residual, the residual operator, the velocity increments of the gap rate) are bounded by the
  tables, applied at the state `(ω₁, η₁, 0)`.
* The coefficients of the modes of the Euler split are within the factor `r = 1 + K₁ δ` of
  their group bounds, so the nonlinear tables are relaxed by `r²` (`PlanarTables.lean`). The
  relaxation costs `(r² - 1) M_B ≤ (2 K₁ + K₁²) M_B δ`, with the common bound `M_B` of the
  budgets.
* The estimate is proved on the ordered pairs `x₀ ≤ z₀`, where the tables are stated. On the
  other pairs the forcing is minus the forcing of the swapped pair.

## Main results

* `exists_twoPointFar`: the field `far` of `TwoPointComparisons` with the exponent `γ₀`. There
  are `K ≥ 0` and `ν₁ > 0` such that
  `μ_{h,j} |planar forcing| ≤ holderBudget + K (δ + ν^{-γ₀})` for the components `η₁` and `ξ₁`
  on the pairs with `max(|x|, |z|) ≥ ν/2` (all profiles with `P.Spec`, all data and budgets
  with the bundle, all `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, all
  bootstrap histories and bootstrap times, all half-plane streams of `ω₁` and of `ω`). The
  constants exist and are chosen before `ν`, `δ`, the history and the time.
* `SplitHistory.IsBootstrapTime.holderScale_mul_abs_holderNonlinearForcing_le_far`: at every
  ordered pair of distinct points of the quadrant, the nonlinear Hölder forcing at the Euler
  state is within the nonlinear table relaxed by `r²` up to
  `farForcingConstant P M C₀ (ν/2)^{-γ₀}` (all bootstrap times with `ν ≥ 8` at which the
  coefficients are within `r ≤ 2` times their bounds; the velocity regularity with the constant
  `C₀` and the bound `M` of the strain-free gradient tables are hypotheses).
* `holderFactor_mul_abs_sub_mul_farXiError_le` and `holderFactor_mul_transport_error_le`: the
  bounds of the stretching error and of the transport errors by a constant times
  `E_* (ν/2)^{-γ₀}`, from the regularity and the linear growth of the combined velocity (all
  states with `E_{4,m}(W₁, W) ≤ E_*`, all `ν ≥ 8`, all pairs of distinct points of the
  quadrant).
* `farXiError` (definition), with `abs_xi_mul_holderWeight_le_holderValue_add`
  (`|ξ₁ ψ₃| ≤ R₂ + farXiError`), `farXiError_le` and `farXiError_le_rpow` (its decay); and
  `farForcingConstant` (definition), the constant of the nonlinear estimate.
* `NonlinearTableState.modifiedVelocityField_bounds`: the combined velocity is a field of linear
  growth with the constant `a + Λ`, for bounds `a` of `|U_x(0)|` and `Λ` of the strain-free
  gradient (all states of the nonlinear tables); it uses
  `FrozenProfile.Spec.partialDeriv_modifiedVelocity`.
* `FrozenProfile.holderWeightTransport_modifiedVelocity_eq` and `stretchHolderBound_add`: the
  split of the weight transport into the strain rate and the strain-free rate, and the
  additivity of the stretching bound in the endpoint bounds (identities).

## Relations

The linear half is `exists_holderScale_mul_abs_linearHolderForcing_le_far` and the decay of
`ξ₁ ψ₃` is `abs_xi_mul_holderWeight_le_of_one_le` (`FarXiLinear.lean`). The velocity regularity
is `exists_holderWeight_mul_abs_modifiedVelocity_sub_le`, and the transport errors use
`holderGap_mul_abs_holderWeightTransport_sub_le_of_far` (`FarXiVelocity.lean`). The bound of the
coefficients is `exists_abs_coefficient_le_mul`, and the tables at the Euler state come from
`SplitHistory.IsBootstrapTime.nonlinearTableState` and
`SplitHistory.IsBootstrapTime.holderDominates_relax` (`PlanarTables.lean`). The Boussinesq
estimates are `NonlinearTableState.holderTransport_le_of_bounds_add` and
`NonlinearTableState.stretchHolderBound_le_stretchEnvelope`
(`BoussinesqBlowup/Boundary/Stability/NonlinearTables.lean`), `mul_abs_stretchTerm_sub_le`
(`BoussinesqBlowup/Boundary/Stability/NonlinearHolderBounds.lean`) and
`holderScale_mul_abs_holderNonlinearForcing_le_of_pieces`
(`BoussinesqBlowup/Boundary/Stability/NonlinearHolderForcing.lean`). The relaxed tables are
`Certificates.nonlinearTables_relax` and `Certificates.nonlinearHolder_relax`
(`BoussinesqBlowup/Boundary/Stability/RelaxedTables.lean`), and the cost of the relaxation is
`Certificates.componentBudget_scaleNonlinear_le_add`
(`BoussinesqBlowup/Boundary/Stability/Margins.lean`). The forcing `SplitHistory.planarForcing` is
defined in `TwoPointBounds.lean` and `farPairExponent` in `InnerEstimate.lean`.

`exists_twoPointComparisons` (`InnerInputs.lean`) uses `exists_twoPointFar` for the field `far`
of `TwoPointComparisons`, for every `γ ≤ γ₀`, since `ν^{-γ₀} ≤ ν^{-γ}` for `ν ≥ 1`. The field
`planar`, for the pairs that the energy controls, is `exists_twoPointPlanar`
(`PlanarTables.lean`). No other module uses the other results of this module.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses. The constants `K` and `ν₁` are not
computed: they contain the constants of the decay of the profile, of the velocity regularity and of
the coefficients of the split. The error decays only like `ν^{-γ₀}` with `γ₀ = 10⁻⁸`; the size of
`ν` that makes it small is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Section 6.4.8, (D.14), (D.16).
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped ENNReal Topology

set_option linter.missingDocs true

namespace Boussinesq.BoundaryBlowup

open Euler.BoundaryBlowup

/-! ### The combined velocity as a transport field -/


/-- **The coordinate derivatives of the combined velocity** at a point of the open upper
half-plane: `∂ₓU = U_x`, `∂ᵧU = U_y`, `∂ₓV = V_x`, `∂ᵧV = -U_x`, for `U = ∇^⊥(ψ + ψ̄ - φ̄^N)`. -/
theorem FrozenProfile.Spec.partialDeriv_modifiedVelocity {P : FrozenProfile} (hP : P.Spec)
    {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    (∂[(0 : Fin 2)] fun w ↦ P.modifiedVelocity ψ .u w) y = P.modifiedVelocity ψ .ux y ∧
      (∂[(1 : Fin 2)] fun w ↦ P.modifiedVelocity ψ .u w) y = P.modifiedVelocity ψ .uy y ∧
      (∂[(0 : Fin 2)] fun w ↦ P.modifiedVelocity ψ .v w) y = P.modifiedVelocity ψ .vx y ∧
      (∂[(1 : Fin 2)] fun w ↦ P.modifiedVelocity ψ .v w) y = -P.modifiedVelocity ψ .ux y := by
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  set Φ : ℝ^2 → ℝ := fun w ↦ ψ w + P.poissonErrorStream w
  have hC : ContDiffOn ℝ 2 Φ H := hψ.add (hP.poissonErrorStream_contDiffOn.of_le (by norm_num))
  have hH : H ∈ 𝓝 y := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hy' : 0 ≤ y 1 := le_of_lt (by rwa [upperHalfPlane_eq_setOf] at hy)
  have hv : ∀ f : VelocityComponent, ∀ w ∈ H,
      P.modifiedVelocity ψ f w = streamVelocity Φ f w := fun f w hw ↦
    hP.modifiedVelocity_eq hψ hw f
  have hu : (fun w ↦ P.modifiedVelocity ψ .u w) =ᶠ[𝓝 y]
      fun w ↦ -partialDerivWithin 1 Φ H w :=
    Filter.mem_of_superset hH fun w hw ↦ by
      change P.modifiedVelocity ψ .u w = -partialDerivWithin 1 Φ H w
      rw [hv _ w hw]; rfl
  have hvv : (fun w ↦ P.modifiedVelocity ψ .v w) =ᶠ[𝓝 y] partialDerivWithin 0 Φ H :=
    Filter.mem_of_superset hH fun w hw ↦ by
      change P.modifiedVelocity ψ .v w = partialDerivWithin 0 Φ H w
      rw [hv _ w hw]; rfl
  have hneg : ∀ k : Fin 2, (∂[k] fun w ↦ -partialDerivWithin 1 Φ H w) y =
      -partialDerivWithin k (partialDerivWithin 1 Φ H) H y := fun k ↦ by
    rw [show (fun w ↦ -partialDerivWithin 1 Φ H w) = -partialDerivWithin 1 Φ H from rfl,
      partialDeriv_neg, partialDerivWithin_of_mem_nhds k hH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialDeriv_congr_nhds 0 hu, hneg 0, hv _ y hy']; rfl
  · rw [partialDeriv_congr_nhds 1 hu, hneg 1, hv _ y hy']; rfl
  · rw [partialDeriv_congr_nhds 0 hvv, ← partialDerivWithin_of_mem_nhds 0 hH, hv _ y hy']; rfl
  · rw [partialDeriv_congr_nhds 1 hvv, ← partialDerivWithin_of_mem_nhds 1 hH, hv _ y hy',
      partialDerivWithin_partialDerivWithin_comm hC hy']
    simp [streamVelocity]

/-- **The combined velocity is a field of linear growth**: if `|U_x(0)| ≤ a` and the strain-free
gradient quantities are at most `Λ` on the quadrant, then the velocity field of `U` is `C¹` there,
`|U(y)| ≤ (a + Λ) y₀`, `|V(y)| ≤ (a + Λ) y₁` (the mean value theorem from the axis and the wall)
and its coordinate derivatives are at most `a + Λ`. -/
theorem NonlinearTableState.modifiedVelocityField_bounds {P : FrozenProfile}
    {bw : FiniteRankNonlinearBudget} {bn : NonlinearTableBudget} {W₁ W W₂ : PerturbationState}
    {ψ₁ ψ₂ ψ : ℝ^2 → ℝ} (St : NonlinearTableState bw bn W₁ W W₂ ψ₁ ψ₂ ψ) (hP : P.Spec) {a Λ : ℝ}
    (hc : |P.modifiedStrain ψ| ≤ a)
    (hΛ : ∀ k, ∀ y ∈ quadrant,
      |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) y| ≤ Λ) :
    ∀ y ∈ quadrant, ContDiffAt ℝ 1 (velocityField (P.modifiedVelocity ψ)) y ∧
      (|velocityField (P.modifiedVelocity ψ) y 0| ≤ (a + Λ) * y 0 ∧
        |velocityField (P.modifiedVelocity ψ) y 1| ≤ (a + Λ) * y 1) ∧
      ∀ k l : Fin 2, |(∂[k] fun w ↦ velocityField (P.modifiedVelocity ψ) w l) y| ≤ a + Λ := by
  have hψ := St.contDiffOn_stream
  have hux : ∀ y ∈ quadrant, |P.modifiedVelocity ψ .ux y| ≤ a + Λ := fun y hy ↦ by
    have h := hΛ 0 y hy
    change |P.modifiedVelocity ψ .ux y - P.modifiedStrain ψ| ≤ Λ at h
    calc |P.modifiedVelocity ψ .ux y| =
          |(P.modifiedVelocity ψ .ux y - P.modifiedStrain ψ) + P.modifiedStrain ψ| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hvx : ∀ y ∈ quadrant, |P.modifiedVelocity ψ .vx y| ≤ Λ := fun y hy ↦ hΛ 1 y hy
  have huy : ∀ y ∈ quadrant, |P.modifiedVelocity ψ .uy y| ≤ Λ := fun y hy ↦ hΛ 2 y hy
  have ha : 0 ≤ a := (abs_nonneg _).trans hc
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 1 _ (show !₂[1, 1] ∈ quadrant from
    ⟨by simp, by simp⟩))
  intro y hy
  have hU : ContDiffOn ℝ 1 (velocityField (P.modifiedVelocity ψ)) quadrant := by
    rw [← FrozenProfile.modifiedVelocityField_eq_velocityField, P.modifiedVelocityField_eq]
    exact (contDiffOn_streamField hψ).add
      (contDiffOn_streamField (hP.poissonErrorStream_contDiffOn.of_le (by norm_num)))
  have hd := FrozenProfile.Spec.partialDeriv_modifiedVelocity hP hψ hy.2
  refine ⟨hU.contDiffAt (isOpen_quadrant.mem_nhds hy), ⟨?_, ?_⟩, fun k l ↦ ?_⟩
  · obtain ⟨s, hs, hEq⟩ := St.exists_modifiedVelocity_u_div_eq hP hy
    have hw : (!₂[s * y 0, y 1] : ℝ^2) ∈ quadrant :=
      ⟨by simpa using mul_pos hs.1 hy.1, by simpa using hy.2⟩
    have h := hux _ hw
    rw [← hEq, abs_div, abs_of_pos hy.1, div_le_iff₀ hy.1] at h
    simpa [velocityField] using h
  · obtain ⟨s, hs, hEq⟩ := St.exists_modifiedVelocity_v_div_eq hP hy
    have hw : (!₂[y 0, s * y 1] : ℝ^2) ∈ quadrant :=
      ⟨by simpa using hy.1, by simpa using mul_pos hs.1 hy.2⟩
    have h := hux _ hw
    rw [← abs_neg, ← hEq, abs_div, abs_of_pos hy.2, div_le_iff₀ hy.2] at h
    simpa [velocityField] using h
  · have e0 : (fun w ↦ velocityField (P.modifiedVelocity ψ) w 0) =
        fun w ↦ P.modifiedVelocity ψ .u w := by funext w; simp [velocityField]
    have e1 : (fun w ↦ velocityField (P.modifiedVelocity ψ) w 1) =
        fun w ↦ P.modifiedVelocity ψ .v w := by funext w; simp [velocityField]
    fin_cases l <;> fin_cases k
    · change |(∂[(0 : Fin 2)] fun w ↦ velocityField (P.modifiedVelocity ψ) w 0) y| ≤ _
      rw [e0, hd.1]; exact hux y hy
    · change |(∂[(1 : Fin 2)] fun w ↦ velocityField (P.modifiedVelocity ψ) w 0) y| ≤ _
      rw [e0, hd.2.1]; linarith [huy y hy]
    · change |(∂[(0 : Fin 2)] fun w ↦ velocityField (P.modifiedVelocity ψ) w 1) y| ≤ _
      rw [e1, hd.2.2.1]; linarith [hvx y hy]
    · change |(∂[(1 : Fin 2)] fun w ↦ velocityField (P.modifiedVelocity ψ) w 1) y| ≤ _
      rw [e1, hd.2.2.2, abs_neg]; exact hux y hy

end Boussinesq.BoundaryBlowup

namespace Euler.BoundaryBlowup

/-! ### The nonlinear forcing on the far pairs -/

/-- The stretching bound is additive in the endpoint bounds: with `R + d`,
`stretchHolderBound` is the bound with `R` plus the bound with `d` at `E = 0`. -/
theorem stretchHolderBound_add (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (x z : ℝ^2)
    (B R d : Fin 3 → ℝ) (E : ℝ) (j : Fin 3) :
    stretchHolderBound U c x z B (fun k ↦ R k + d k) E j =
      stretchHolderBound U c x z B R E j + stretchHolderBound U c x z B d 0 j := by
  fin_cases j <;> simp [stretchHolderBound] <;> ring

/-- The endpoint error of `ξ₁ ψ₃` on the far pairs: zero inside `|y| < ν/2`, where the energy
bounds `ξ₁` with the Boussinesq weights, and `|ξ₁ ψ₃|(y)` beyond. -/
def farXiError (ν : ℝ) (W₁ : PerturbationState) (y : ℝ^2) : ℝ :=
  if ‖y‖ < ν / 2 then 0 else |W₁.xi y * holderWeight 2 y|

/-- The endpoint error of `ξ₁ ψ₃` is nonnegative. -/
theorem farXiError_nonneg (ν : ℝ) (W₁ : PerturbationState) (y : ℝ^2) :
    0 ≤ farXiError ν W₁ y := by
  unfold farXiError; split_ifs <;> positivity

/-- `|ξ₁ ψ₃| ≤ R₂ + farXiError` on the quadrant when `E_{4,m}(W₁, W) ≤ E_*`. -/
theorem abs_xi_mul_holderWeight_le_holderValue_add {ν : ℝ} {W₁ W : PerturbationState}
    (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal energyThreshold) {y : ℝ^2}
    (hy : y ∈ quadrant) :
    |W₁.component 2 y * holderWeight 2 y| ≤ holderValue 2 y + farXiError ν W₁ y := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hv0 : 0 ≤ holderValue 2 y :=
    mul_nonneg (div_nonneg
      (holderWeight_pos 2 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hy)).le
      ((decayWeight_pos 2 hy).le.trans (le_max_left _ _))) hE0
  unfold farXiError
  split_ifs with h
  · have hb := abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hy 2 fun _ ↦ h
    rw [add_zero]
    exact abs_mul_holderWeight_le_holderValue 2 hy hb.1 hb.2
  · exact le_add_of_nonneg_left hv0

/-- `farXiError ≤ farXiConstant |y|^{1/6 - α_{g,n}} E_*`. -/
theorem farXiError_le {ν : ℝ} (hν : 2 ≤ ν) {W₁ W : PerturbationState}
    (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal energyThreshold) {y : ℝ^2}
    (hy : y ∈ quadrant) (hfar : ν / 2 ≤ ‖y‖) :
    farXiError ν W₁ y ≤
      farXiConstant * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * energyThreshold := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  unfold farXiError
  rw [ite_eq_right_iff.2 (fun h ↦ absurd h (not_lt.2 hfar))]
  exact abs_xi_mul_holderWeight_le_of_one_le hE0 hE hy (by linarith)

/-- **The stretching error at a far second point**: with the bound
`ψ₁(z) |δU_g| ≤ C₀ |x - z|^{1/2}` beyond the unit circle and `|Ũ_g| ≤ Λ` on the quadrant,
`B_j |δŨ_g| farXiError(z) ≤ μ_{h,j} Gⱼ φ E_* (5 C₀ + 2 Λ) (ν/2)^{-γ₀}`. If `|x| ≥ 1`,
`B_j |δU_g| ≤ μ_{h,j} Gⱼ C₀/ψ₁(z) ≤ 5 μ_{h,j} Gⱼ C₀ |z|^{1/6}` and
`farXiError(z) ≲ |z|^{1/6 - α_{g,n}}`; if `|x| < 1` the pair is separated and `|δŨ_g| ≤ 2Λ`. -/
theorem holderFactor_mul_abs_sub_mul_farXiError_le {P : FrozenProfile} {ψ : ℝ^2 → ℝ}
    {ν : ℝ} (hν : 8 ≤ ν) {W₁ W : PerturbationState}
    (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal energyThreshold) {C₀ Λ : ℝ} (hC₀ : 0 ≤ C₀)
    (hUH : ∀ (k : Fin 3) (x z : ℝ^2), x ∈ quadrant → z ∈ quadrant → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      holderWeight 0 z * |P.modifiedVelocity ψ (gradientComponent k) x -
        P.modifiedVelocity ψ (gradientComponent k) z| ≤ C₀ * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hΛ : ∀ k, ∀ y ∈ quadrant,
      |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) y| ≤ Λ)
    (j k : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hne : x ≠ z) :
    holderFactor j x z *
        |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) x -
          strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) z| *
        farXiError ν W₁ z ≤
      holderScale j * holderGapBound j * farXiConstant * energyThreshold * (5 * C₀ + 2 * Λ) *
        (ν / 2) ^ (-farPairExponent) := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hμ : (0 : ℝ) < holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hG : 0 ≤ holderGapBound j := holderGap_nonneg j _
  have hφ := farXiConstant_pos
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 1 _ (show !₂[1, 1] ∈ quadrant from
    ⟨by simp, by simp⟩))
  have hθ0 : 0 ≤ (ν / 2) ^ (-farPairExponent) := Real.rpow_nonneg (by linarith) _
  have hR0 : 0 ≤ (holderScale j : ℝ) * holderGapBound j * farXiConstant * energyThreshold *
      (5 * C₀ + 2 * Λ) * (ν / 2) ^ (-farPairExponent) := by positivity
  by_cases hzν : ‖z‖ < ν / 2
  · have h0 : farXiError ν W₁ z = 0 := by simp [farXiError, hzν]
    rw [h0, mul_zero]; exact hR0
  push Not at hzν
  have hz4 : 4 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  set Ug := strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k)
  have hδ : |Ug x - Ug z| = |P.modifiedVelocity ψ (gradientComponent k) x -
      P.modifiedVelocity ψ (gradientComponent k) z| := by
    fin_cases k <;> simp [Ug, gradientComponent, strainFreePart]
  have hfac : holderFactor j x z = holderScale j * holderGap j (x - z) := rfl
  have hh0 : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hz16 : 1 ≤ ‖z‖ ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  -- the factor `B_j |δŨ_g|`
  have hB : holderFactor j x z * |Ug x - Ug z| ≤
      holderScale j * holderGapBound j * (5 * C₀ + 2 * Λ) * ‖z‖ ^ (1 / 6 : ℝ) := by
    rw [hfac]
    rcases le_or_gt 1 ‖x‖ with hx1 | hx1
    · have hU := hUH k x z hx hz hx1 (by linarith)
      rw [← hδ] at hU
      have hw := (holderWeight_bounds (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hz)).2.1
      have hw0 : 0 < holderWeight 0 z :=
        holderWeight_pos 0 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hz)
      have hs : ‖x - z‖ ^ (1 / 2 : ℝ) = √‖x - z‖ := (Real.sqrt_eq_rpow _).symm
      rw [hs] at hU
      have hg := holderGap_mul_sqrt_norm_le j (x - z)
      have hinv : 1 / holderWeight 0 z ≤ 5 * ‖z‖ ^ (1 / 6 : ℝ) := by
        rw [div_le_iff₀ hw0]
        have e : ‖z‖ ^ (1 / 6 : ℝ) * ‖z‖ ^ (-(1 / 6) : ℝ) = 1 := by
          rw [← Real.rpow_add hzpos]; norm_num
        nlinarith [Real.rpow_nonneg hzpos.le (1 / 6 : ℝ)]
      have hU' : |Ug x - Ug z| ≤ C₀ * √‖x - z‖ * (1 / holderWeight 0 z) := by
        rw [mul_one_div, le_div_iff₀ hw0]; linarith
      calc (holderScale j : ℝ) * holderGap j (x - z) * |Ug x - Ug z| ≤
            holderScale j * holderGap j (x - z) * (C₀ * √‖x - z‖ * (1 / holderWeight 0 z)) :=
            mul_le_mul_of_nonneg_left hU' (mul_nonneg hμ.le (holderGap_nonneg j _))
        _ = holderScale j * C₀ * (holderGap j (x - z) * √‖x - z‖) * (1 / holderWeight 0 z) := by
            ring
        _ ≤ holderScale j * C₀ * holderGapBound j * (5 * ‖z‖ ^ (1 / 6 : ℝ)) := by
            gcongr
        _ ≤ _ := by
            have : 0 ≤ (holderScale j : ℝ) * holderGapBound j * (2 * Λ) * ‖z‖ ^ (1 / 6 : ℝ) := by
              positivity
            nlinarith
    · have hsep : 1 ≤ ‖x - z‖ := by
        have := norm_sub_norm_le z x
        rw [norm_sub_rev z x] at this; linarith
      have hg1 : holderGap j (x - z) ≤ holderGapBound j := by
        have := holderGap_le_mul_rpow_of_le_norm j one_pos hsep
        rwa [Real.one_rpow, mul_one] at this
      have hd2 : |Ug x - Ug z| ≤ 2 * Λ := (abs_sub _ _).trans (by linarith [hΛ k x hx, hΛ k z hz])
      calc (holderScale j : ℝ) * holderGap j (x - z) * |Ug x - Ug z| ≤
            holderScale j * holderGapBound j * (2 * Λ) := by gcongr
        _ ≤ _ := by
            have h1 : (holderScale j : ℝ) * holderGapBound j * (2 * Λ) ≤
                holderScale j * holderGapBound j * (5 * C₀ + 2 * Λ) := by gcongr; linarith
            have h2 : 0 ≤ (holderScale j : ℝ) * holderGapBound j * (5 * C₀ + 2 * Λ) := by
              positivity
            nlinarith
  -- the endpoint error
  have hd := farXiError_le (by linarith) hE hz hzν
  have hpow : ‖z‖ ^ (1 / 6 : ℝ) * ‖z‖ ^ ((1 / 6 : ℝ) - growExponent) =
      ‖z‖ ^ (-farPairExponent) := by
    rw [← Real.rpow_add hzpos]; congr 1; simp only [farPairExponent]; ring
  have hzθ : ‖z‖ ^ (-farPairExponent) ≤ (ν / 2) ^ (-farPairExponent) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hzν (by linarith [farPairExponent_pos])
  have hB0 : 0 ≤ holderFactor j x z * |Ug x - Ug z| :=
    mul_nonneg (mul_nonneg hμ.le (holderGap_nonneg j _)) (abs_nonneg _)
  calc holderFactor j x z * |Ug x - Ug z| * farXiError ν W₁ z ≤
        (holderScale j * holderGapBound j * (5 * C₀ + 2 * Λ) * ‖z‖ ^ (1 / 6 : ℝ)) *
          (farXiConstant * ‖z‖ ^ ((1 / 6 : ℝ) - growExponent) * energyThreshold) :=
        mul_le_mul hB hd (farXiError_nonneg _ _ _) (by positivity)
    _ = holderScale j * holderGapBound j * farXiConstant * energyThreshold * (5 * C₀ + 2 * Λ) *
          (‖z‖ ^ (1 / 6 : ℝ) * ‖z‖ ^ ((1 / 6 : ℝ) - growExponent)) := by ring
    _ ≤ _ := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hzθ (by positivity)

/-- `farXiError ≤ φ E_* (ν/2)^{-γ₀}` on the quadrant, for `ν ≥ 8`. -/
theorem farXiError_le_rpow {ν : ℝ} (hν : 8 ≤ ν) {W₁ W : PerturbationState}
    (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal energyThreshold) {y : ℝ^2}
    (hy : y ∈ quadrant) :
    farXiError ν W₁ y ≤ farXiConstant * energyThreshold * (ν / 2) ^ (-farPairExponent) := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hR0 : 0 ≤ farXiConstant * energyThreshold * (ν / 2) ^ (-farPairExponent) :=
    mul_nonneg (mul_nonneg farXiConstant_pos.le hE0) (Real.rpow_nonneg (by linarith) _)
  by_cases hyν : ‖y‖ < ν / 2
  · have h0 : farXiError ν W₁ y = 0 := by simp [farXiError, hyν]
    rw [h0]; exact hR0
  push Not at hyν
  have hypos : 0 < ‖y‖ := by linarith
  refine (farXiError_le (by linarith) hE hy hyν).trans ?_
  have h1 : ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) ≤ ‖y‖ ^ (-farPairExponent) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [farPairExponent, growExponent])
  have h2 : ‖y‖ ^ (-farPairExponent) ≤ (ν / 2) ^ (-farPairExponent) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hyν (by linarith [farPairExponent_pos])
  have hφ := farXiConstant_pos
  calc farXiConstant * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * energyThreshold ≤
      farXiConstant * (ν / 2) ^ (-farPairExponent) * energyThreshold := by gcongr; exact h1.trans h2
    _ = _ := by ring

/-- **The transport error at the far endpoints**, (D.14b) with the endpoint errors of
`holderTransport_le_of_bounds_add`: if `|U_x(0)| ≤ a` and the combined velocity is a field of linear
growth with constant `ε`, then
`B_j |δT_A| e(z) + B_j |δT_c| (e(x) + e(z)) ≤ 264 μ_{h,j} Gⱼ (ε + 2a) φ E_* (ν/2)^{-γ₀}` with
`e = farXiError`, `T_A = T_U - U_x(0) K` and `T_c = U_x(0) K`, `K` the strain rate: the endpoint
errors vanish inside `|y| < ν/2`, and at a far endpoint `gⱼ |δT_U| ≤ 132 Gⱼ ε`, `gⱼ |δK| ≤ 132 Gⱼ`
(`holderGap_mul_abs_holderWeightTransport_sub_le_of_far`). -/
theorem holderFactor_mul_transport_error_le {P : FrozenProfile} {ψ : ℝ^2 → ℝ} {ν : ℝ}
    (hν : 8 ≤ ν) {W₁ W : PerturbationState}
    (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal energyThreshold) {a ε : ℝ}
    (hc : |P.modifiedStrain ψ| ≤ a)
    (hU : ∀ y ∈ quadrant, ContDiffAt ℝ 1 (velocityField (P.modifiedVelocity ψ)) y ∧
      (|velocityField (P.modifiedVelocity ψ) y 0| ≤ ε * y 0 ∧
        |velocityField (P.modifiedVelocity ψ) y 1| ≤ ε * y 1) ∧
      ∀ k l : Fin 2, |(∂[k] fun w ↦ velocityField (P.modifiedVelocity ψ) w l) y| ≤ ε)
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hne : x ≠ z) :
    holderFactor j x z *
        |weightRate (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
            (holderWeight j) x -
          weightRate (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
            (holderWeight j) z| * farXiError ν W₁ z +
      holderFactor j x z *
        |P.modifiedStrain ψ * strainWeightRate j x - P.modifiedStrain ψ * strainWeightRate j z| *
          (farXiError ν W₁ x + farXiError ν W₁ z) ≤
      264 * holderScale j * holderGapBound j * (ε + 2 * a) * farXiConstant * energyThreshold *
        (ν / 2) ^ (-farPairExponent) := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hμ : (0 : ℝ) < holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hG : 0 ≤ holderGapBound j := holderGap_nonneg j _
  have ha : 0 ≤ a := (abs_nonneg _).trans hc
  have hε : 0 ≤ ε := by
    have h := (hU x hx).2.1.1
    by_contra hneg
    have : ε * x 0 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hx.1
    linarith [abs_nonneg (velocityField (P.modifiedVelocity ψ) x 0)]
  set c := P.modifiedStrain ψ
  set D := farXiConstant * energyThreshold * (ν / 2) ^ (-farPairExponent) with hDdef
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg farXiConstant_pos.le hE0)
    (Real.rpow_nonneg (by linarith) _)
  have hdx := farXiError_le_rpow hν hE hx
  have hdz := farXiError_le_rpow hν hE hz
  have hdx0 := farXiError_nonneg ν W₁ x
  have hdz0 := farXiError_nonneg ν W₁ z
  set TA := weightRate (strainFreePart (P.modifiedVelocity ψ) c) (holderWeight j)
  set TU := holderWeightTransport j (velocityField (P.modifiedVelocity ψ))
  set K := strainWeightRate j
  have hTA : ∀ y ∈ quadrant, TA y = TU y - c * K y := fun y hy ↦ by
    have h := P.holderWeightTransport_modifiedVelocity_eq ψ j hy
    change TU y = c * K y + TA y at h
    linarith
  have hfac : holderFactor j x z = holderScale j * holderGap j (x - z) := rfl
  have hg0 := holderGap_nonneg j (x - z)
  -- the rates at a far endpoint
  have hK : ∀ (_ : 2 ≤ ‖x‖ ∨ 2 ≤ ‖z‖), holderGap j (x - z) * |K x - K z| ≤
      132 * holderGapBound j := fun hfar ↦ by
    have h := holderGap_mul_abs_holderWeightTransport_sub_le_of_far j strainField_bounds hx hz
      hne hfar
    rw [holderWeightTransport_strainField j hx.2, holderWeightTransport_strainField j hz.2,
      mul_one] at h
    exact h
  have hT : ∀ (_ : 2 ≤ ‖x‖ ∨ 2 ≤ ‖z‖), holderGap j (x - z) * |TU x - TU z| ≤
      132 * holderGapBound j * ε := fun hfar ↦
    holderGap_mul_abs_holderWeightTransport_sub_le_of_far j hU hx hz hne hfar
  -- the first term
  have t1 : holderFactor j x z * |TA x - TA z| * farXiError ν W₁ z ≤
      holderScale j * (132 * holderGapBound j * (ε + a)) * D := by
    by_cases hzν : ‖z‖ < ν / 2
    · have h0 : farXiError ν W₁ z = 0 := by simp [farXiError, hzν]
      rw [h0, mul_zero]; positivity
    push Not at hzν
    have hfar : 2 ≤ ‖x‖ ∨ 2 ≤ ‖z‖ := Or.inr (by linarith)
    have hδ : |TA x - TA z| ≤ |TU x - TU z| + |c| * |K x - K z| := by
      rw [hTA x hx, hTA z hz,
        show TU x - c * K x - (TU z - c * K z) = (TU x - TU z) - c * (K x - K z) by ring,
        ← abs_mul]
      exact abs_sub _ _
    have hgδ : holderGap j (x - z) * |TA x - TA z| ≤ 132 * holderGapBound j * (ε + a) := by
      calc holderGap j (x - z) * |TA x - TA z| ≤
            holderGap j (x - z) * |TU x - TU z| + |c| * (holderGap j (x - z) * |K x - K z|) := by
            nlinarith [mul_le_mul_of_nonneg_left hδ hg0]
        _ ≤ 132 * holderGapBound j * ε + a * (132 * holderGapBound j) :=
            add_le_add (hT hfar) (mul_le_mul hc (hK hfar) (by positivity) ha)
        _ = 132 * holderGapBound j * (ε + a) := by ring
    rw [hfac]
    calc (holderScale j : ℝ) * holderGap j (x - z) * |TA x - TA z| * farXiError ν W₁ z =
          holderScale j * (holderGap j (x - z) * |TA x - TA z|) * farXiError ν W₁ z := by ring
      _ ≤ holderScale j * (132 * holderGapBound j * (ε + a)) * D := by gcongr
  -- the second term
  have t2 : holderFactor j x z * |c * K x - c * K z| * (farXiError ν W₁ x + farXiError ν W₁ z) ≤
      holderScale j * (132 * holderGapBound j * a) * (2 * D) := by
    by_cases hin : ‖x‖ < ν / 2 ∧ ‖z‖ < ν / 2
    · have h0 : farXiError ν W₁ x + farXiError ν W₁ z = 0 := by
        simp [farXiError, hin.1, hin.2]
      rw [h0, mul_zero]; positivity
    have hfar : 2 ≤ ‖x‖ ∨ 2 ≤ ‖z‖ := by
      rw [not_and_or, not_lt, not_lt] at hin
      rcases hin with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hgc : holderGap j (x - z) * |c * K x - c * K z| ≤ 132 * holderGapBound j * a := by
      rw [← mul_sub, abs_mul]
      calc holderGap j (x - z) * (|c| * |K x - K z|) =
            |c| * (holderGap j (x - z) * |K x - K z|) := by ring
        _ ≤ a * (132 * holderGapBound j) := mul_le_mul hc (hK hfar) (by positivity) ha
        _ = 132 * holderGapBound j * a := by ring
    rw [hfac]
    calc (holderScale j : ℝ) * holderGap j (x - z) * |c * K x - c * K z| *
          (farXiError ν W₁ x + farXiError ν W₁ z) =
          holderScale j * (holderGap j (x - z) * |c * K x - c * K z|) *
            (farXiError ν W₁ x + farXiError ν W₁ z) := by ring
      _ ≤ holderScale j * (132 * holderGapBound j * a) * (2 * D) := by
          gcongr
          linarith
  have hfin : (holderScale j : ℝ) * (132 * holderGapBound j * (ε + a)) * D +
      holderScale j * (132 * holderGapBound j * a) * (2 * D) ≤
      264 * holderScale j * holderGapBound j * (ε + 2 * a) * farXiConstant * energyThreshold *
        (ν / 2) ^ (-farPairExponent) := by
    rw [show 264 * (holderScale j : ℝ) * holderGapBound j * (ε + 2 * a) * farXiConstant *
        energyThreshold * (ν / 2) ^ (-farPairExponent) =
        264 * holderScale j * holderGapBound j * (ε + 2 * a) * D by rw [hDdef]; ring]
    have h1 : 0 ≤ (holderScale j : ℝ) * holderGapBound j * D := by positivity
    nlinarith [mul_nonneg h1 hε, mul_nonneg h1 ha]
  linarith

/-- The constant of the nonlinear far-pair estimate, from the bound `M` of the strain-free
gradient tables and the constant `C₀` of the velocity regularity:
`G φ E_* (5 C₀ + 2Λ + 264 (a + Λ + 2a))` with `Λ = 2 max(M, 0)`, `a = P.strainBound` and
`G = Σⱼ Gⱼ`. -/
def farForcingConstant (P : FrozenProfile) (M C₀ : ℝ) : ℝ :=
  (∑ k, holderGapBound k) * farXiConstant * energyThreshold *
    (5 * C₀ + 2 * (2 * max M 0) + 264 * (P.strainBound + 2 * max M 0 + 2 * P.strainBound))

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}

/-- On an ordered pair the far thermal value changes only the relaxed transport and stretch
prices. Their total excess has the same decay as the nonlinear far-pair error. -/
theorem IsBootstrapTime.exists_farPairDominates (hP : P.Spec)
    (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 8 ≤ ν) {r : ℝ}
    (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ r * (B.spaceTime.coefficient m * energyThreshold))
    {ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {M C₀ : ℝ}
    (hM : ∀ k, ∀ y ∈ quadrant, B.forcing.strainFreeGradient k y ≤ M) (hC₀ : 0 ≤ C₀)
    (hUH : ∀ (k : Fin 3) (x z : ℝ^2), x ∈ quadrant → z ∈ quadrant → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      holderWeight 0 z * |P.modifiedVelocity ψ (gradientComponent k) x -
        P.modifiedVelocity ψ (gradientComponent k) z| ≤ C₀ * ‖x - z‖ ^ (1 / 2 : ℝ))
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0)
    (hne : x ≠ z) :
    let bh := (B.nonlinearHolder P).relax r
    ∃ eT eS : ℝ, eT + eS ≤ farForcingConstant P M C₀ * (ν / 2) ^ (-farPairExponent) ∧
      ({ bh with transport := fun k a b ↦ bh.transport k a b + eT,
                 stretch := fun k a b ↦ bh.stretch k a b + eS } : NonlinearHolderBudget).Dominates
        (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (S.remainder t) (S.finiteRankPart P D χ ν t)
        ((P.localResidual D.approx).component j) ((P.localResidualOperator
          (residualOperator P D (S.coefficient P D χ ν) t)
          (S.finiteRankPart P D χ ν t)).component j)
        j x z := by
  dsimp only
  have hν0 : 0 < ν := by linarith
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE : modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤
      ENNReal.ofReal energyThreshold := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  have hstrain := ht.streamStrain_eq hP C hν0 hψ
  have St := ht.nonlinearTableState hP C hν0 hr hb hψ hstrain
  have I := C.nonlinearTableInputs.relax r
  have L := C.nonlinearTables_relax hr
  set W₁ := S.remainder t with hW₁def
  set U := P.modifiedVelocity ψ with hUdef
  set c := P.modifiedStrain ψ with hcdef
  set a := P.strainBound with hadef
  set Λ := 2 * max M 0 with hΛdef
  have hc : |c| ≤ a := St.abs_modifiedStrain_le hP
  have ha : 0 ≤ a := (abs_nonneg _).trans hc
  have hΛ : ∀ k, ∀ y ∈ quadrant, |strainFreePart U c (gradientComponent k) y| ≤ Λ := by
    intro k y hy
    refine (St.abs_strainFreeGradient_le hP I L k hy).trans ?_
    change r * B.forcing.strainFreeGradient k y ≤ Λ
    have h1 := hM k y hy
    have h2 : B.forcing.strainFreeGradient k y ≤ max M 0 := h1.trans (le_max_left _ _)
    rcases le_total 0 (B.forcing.strainFreeGradient k y) with h | h
    · nlinarith
    · nlinarith [le_max_right M 0]
  have hΛ0 : 0 ≤ Λ := by positivity
  have hUf := St.modifiedVelocityField_bounds hP hc hΛ
  -- the pair bounds of `W₁` from `E_{4,m}`
  have hH₁ : ∀ k, holderFactor k x z * |W₁.component k x * holderWeight k x -
      W₁.component k z * holderWeight k z| ≤ energyThreshold := fun k ↦ by
    have h := holderScale_mul_abs_sub_le hE0 k
      ((holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ k).trans hE) hx hz
    calc holderFactor k x z * |W₁.component k x * holderWeight k x -
          W₁.component k z * holderWeight k z| =
        (holderScale k : ℝ) * (|W₁.component k x * holderWeight k x -
          W₁.component k z * holderWeight k z| * holderGap k (x - z)) := by
          simp only [holderFactor]; ring
      _ ≤ _ := h
  have hV : ∀ y ∈ quadrant, ∀ k, k ≠ 2 →
      |W₁.component k y * holderWeight k y| ≤ holderValue k y := fun y hy k hk ↦ by
    have h := abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hy k (fun h ↦ absurd h hk)
    exact abs_mul_holderWeight_le_holderValue k hy h.1 h.2
  have hV2 : ∀ y ∈ quadrant, |W₁.component 2 y * holderWeight 2 y| ≤
      holderValue 2 y + farXiError ν W₁ y := fun y hy ↦
    abs_xi_mul_holderWeight_le_holderValue_add hE hy
  have hval0 : ∀ k {y : ℝ^2}, y ∈ quadrant → 0 ≤ holderValue k y := fun k y hy ↦
    mul_nonneg (div_nonneg (holderWeight_pos k (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant
      hy)).le ((decayWeight_pos k hy).le.trans (le_max_left _ _))) hE0
  -- the pieces that do not read `W₁`, from the tables at `(ω₁, η₁, 0)`
  have hD := ht.holderDominates_relax hP C hν0 hr hb hψ hstrain (G := W₁.withoutXi) j hx hz hxz
    hne (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
  rotate_left
  · fin_cases k
    · exact hH₁ 0
    · exact hH₁ 1
    · simp [PerturbationState.withoutXi, PerturbationState.component, hE0]
  · fin_cases k
    · exact hV x hx 0 (by decide)
    · exact hV x hx 1 (by decide)
    · simpa [PerturbationState.withoutXi, PerturbationState.component] using hval0 2 hx
  · fin_cases k
    · exact hV z hz 0 (by decide)
    · exact hV z hz 1 (by decide)
    · simpa [PerturbationState.withoutXi, PerturbationState.component] using hval0 2 hz
  set θ := (ν / 2) ^ (-farPairExponent) with hθdef
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by linarith) _
  have hμ1 : (holderScale j : ℝ) ≤ 1 := by fin_cases j <;> norm_num [holderScale]
  have hμ0 : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hGj : holderGapBound j ≤ ∑ k, holderGapBound k :=
    Finset.single_le_sum (f := fun k ↦ holderGapBound k) (fun k _ ↦ holderGap_nonneg k _)
      (Finset.mem_univ j)
  have hG0 : 0 ≤ holderGapBound j := holderGap_nonneg j _
  have hφ := farXiConstant_pos
  -- the transport piece
  set eT : ℝ := if j = 2 then 264 * holderScale j * holderGapBound j * ((a + Λ) + 2 * a) *
    farXiConstant * energyThreshold * θ else 0 with heTdef
  have hTr : (holderScale j : ℝ) *
      |(holderWeightTransport j (velocityField U) x * (W₁.component j x * holderWeight j x) -
          holderWeightTransport j (velocityField U) z * (W₁.component j z * holderWeight j z)) *
        holderGap j (x - z)| ≤ ((B.nonlinearHolder P).relax r).transport j x z + eT := by
    by_cases hj2 : j = 2
    · subst hj2
      have h := St.holderTransport_le_of_bounds_add hP I L 2 hx hz hxz hne (G := W₁) (hH₁ 2)
        (farXiError_nonneg ν W₁ x) (farXiError_nonneg ν W₁ z) (hV2 x hx) (hV2 z hz)
      have he := holderFactor_mul_transport_error_le hν hE hc hUf 2 hx hz hne
      have hg := L.holderTransport_ge 2 x hx z hz hxz hne
      simp only [heTdef, ↓reduceIte]
      linarith
    · have h := St.holderTransport_le_of_bounds hP I L j hx hz hxz hne (G := W₁) (hH₁ j)
        (hV x hx j hj2) (hV z hz j hj2)
      have hg := L.holderTransport_ge j x hx z hz hxz hne
      simp only [heTdef, hj2, ↓reduceIte, add_zero]
      linarith
  -- the stretching piece
  set eS : ℝ := holderScale j * holderGapBound j * farXiConstant * energyThreshold *
    (5 * C₀ + 2 * Λ) * θ with heSdef
  have hSt : (holderScale j : ℝ) * holderGap j (x - z) *
      |(stretchTerm U c W₁).component j x * holderWeight j x -
        (stretchTerm U c W₁).component j z * holderWeight j z| ≤
      ((B.nonlinearHolder P).relax r).stretch j x z + eS := by
    set d : Fin 3 → ℝ := fun k ↦ if k = 2 then farXiError ν W₁ z else 0 with hddef
    have hR : ∀ k, |W₁.component k z * holderWeight k z| ≤ holderValue k z + d k := fun k ↦ by
      by_cases hk : k = 2
      · subst hk; simp only [hddef, ↓reduceIte]; exact hV2 z hz
      · simp only [hddef, hk, ↓reduceIte, add_zero]; exact hV z hz k hk
    have h := mul_abs_stretchTerm_sub_le U c W₁ (B := fun k ↦ holderFactor k x z)
      (R := fun k ↦ holderValue k z + d k) (E := energyThreshold)
      (fun k ↦ holderFactor_pos k hne) hH₁ hR j
    rw [stretchHolderBound_add] at h
    have h1 := St.stretchHolderBound_le_stretchEnvelope hP I L j hx hz hxz hne
    have h2 := L.holderStretch_ge j x hx z hz hxz hne
    have herr : stretchHolderBound U c x z (fun k ↦ holderFactor k x z) d 0 j ≤ eS := by
      have hS0 := fun k ↦ holderFactor_mul_abs_sub_mul_farXiError_le (P := P) (ψ := ψ) hν hE
        hC₀ hUH hΛ j k hx hz hne
      have heS0 : 0 ≤ eS := by rw [heSdef]; positivity
      fin_cases j
      · simp only [stretchHolderBound, Fin.zero_eta, Matrix.cons_val_zero, mul_zero]
        exact heS0
      · have h := hS0 1
        simp only [stretchHolderBound, hddef, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_zero, Fin.isValue] at h ⊢
        simp only [gradientComponent, Matrix.cons_val_one, Matrix.cons_val_zero] at h
        norm_num
        exact h
      · have h := hS0 0
        simp only [stretchHolderBound, hddef, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
          at h ⊢
        simp only [gradientComponent, Matrix.cons_val_zero] at h
        norm_num
        exact h
    change holderFactor j x z * _ ≤ _
    linarith
  have hfc : eT + eS ≤ farForcingConstant P M C₀ * θ := by
    have hμG : (holderScale j : ℝ) * holderGapBound j ≤ ∑ k, holderGapBound k :=
      (mul_le_of_le_one_left hG0 hμ1).trans hGj
    have hT' : eT ≤ (∑ k, holderGapBound k) * farXiConstant * energyThreshold *
        (264 * (a + Λ + 2 * a)) * θ := by
      have h0 : 0 ≤ farXiConstant * energyThreshold * (264 * (a + Λ + 2 * a)) * θ := by
        positivity
      rw [heTdef]
      split_ifs
      · calc 264 * (holderScale j : ℝ) * holderGapBound j * (a + Λ + 2 * a) * farXiConstant *
              energyThreshold * θ =
            ((holderScale j : ℝ) * holderGapBound j) *
              (farXiConstant * energyThreshold * (264 * (a + Λ + 2 * a)) * θ) := by ring
          _ ≤ (∑ k, holderGapBound k) *
              (farXiConstant * energyThreshold * (264 * (a + Λ + 2 * a)) * θ) :=
            mul_le_mul_of_nonneg_right hμG h0
          _ = _ := by ring
      · have : 0 ≤ ∑ k, holderGapBound k := hG0.trans hGj
        positivity
    have hS' : eS ≤ (∑ k, holderGapBound k) * farXiConstant * energyThreshold *
        (5 * C₀ + 2 * Λ) * θ := by
      have h0 : 0 ≤ farXiConstant * energyThreshold * (5 * C₀ + 2 * Λ) * θ := by positivity
      calc eS = ((holderScale j : ℝ) * holderGapBound j) *
            (farXiConstant * energyThreshold * (5 * C₀ + 2 * Λ) * θ) := by rw [heSdef]; ring
        _ ≤ (∑ k, holderGapBound k) *
            (farXiConstant * energyThreshold * (5 * C₀ + 2 * Λ) * θ) :=
          mul_le_mul_of_nonneg_right hμG h0
        _ = _ := by ring
    have e : farForcingConstant P M C₀ * θ = (∑ k, holderGapBound k) * farXiConstant *
        energyThreshold * (264 * (a + Λ + 2 * a)) * θ + (∑ k, holderGapBound k) *
        farXiConstant * energyThreshold * (5 * C₀ + 2 * Λ) * θ := by
      simp only [farForcingConstant, ← hadef, ← hΛdef]; ring
    linarith
  exact ⟨eT, eS, hfc, hTr, hSt, hD.finiteRank, hD.residualPair, hD.velocityIncrement⟩

/-- **The nonlinear Hölder forcing at the Euler state with the far bound of `ξ₁`**, Part I,
Section 6.4.8: at a bootstrap time with the coefficients within `r ≤ 2` times their bounds, for a
half-plane stream `ψ` of `ω` with the velocity regularity `hUH` and the bound `M` of the
strain-free gradient tables, at every ordered pair of distinct points of the quadrant, the
nonlinear forcing of the `j`-th component is within the nonlinear Hölder table relaxed by `r²` up
to `farForcingConstant (ν/2)^{-γ₀}`. The pieces that read `ξ₁` at an endpoint, the stretching and
the transport, are bounded with `|ξ₁ ψ₃| ≤ R₂ + farXiError`
(`holderTransport_le_of_bounds_add`, `stretchHolderBound_add`), and their errors by
`holderFactor_mul_abs_sub_mul_farXiError_le` and `holderFactor_mul_transport_error_le`; the
finite-rank and residual pieces and the velocity increments are those of the Boussinesq tables.
It is the nonlinear half of `exists_twoPointFar`. -/
theorem IsBootstrapTime.holderScale_mul_abs_holderNonlinearForcing_le_far (hP : P.Spec)
    (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 8 ≤ ν) {r : ℝ}
    (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ r * (B.spaceTime.coefficient m * energyThreshold))
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {M C₀ : ℝ}
    (hM : ∀ k, ∀ y ∈ quadrant, B.forcing.strainFreeGradient k y ≤ M) (hC₀ : 0 ≤ C₀)
    (hUH : ∀ (k : Fin 3) (x z : ℝ^2), x ∈ quadrant → z ∈ quadrant → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      holderWeight 0 z * |P.modifiedVelocity ψ (gradientComponent k) x -
        P.modifiedVelocity ψ (gradientComponent k) z| ≤ C₀ * ‖x - z‖ ^ (1 / 2 : ℝ))
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0)
    (hne : x ≠ z) :
    (holderScale j : ℝ) * |P.holderNonlinearForcing j (P.modifiedVelocityField ψ)
        (fun y ↦ (S.remainder t).component j y * holderWeight j y)
        (fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t -
          (P.modifiedBadTerm D.approx (S.remainder t) ψ₁).component j y) x z| ≤
      (B.stability.scaleNonlinear (r ^ 2)).nonlinearHolder j x z +
        farForcingConstant P M C₀ * (ν / 2) ^ (-farPairExponent) := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE : modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤
      ENNReal.ofReal energyThreshold := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  set W₁ := S.remainder t with hW₁def
  set U := P.modifiedVelocity ψ with hUdef
  set c := P.modifiedStrain ψ with hcdef
  have hEh : ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤
      ENNReal.ofReal energyThreshold :=
    (holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ j).trans hE
  obtain ⟨eT, eS, hfc, hd⟩ := ht.exists_farPairDominates hP C hν hr hr2 hb hψ hM hC₀ hUH
    j hx hz hxz hne
  have hR' : ∀ y ∈ ({x, z} : Set (ℝ^2)), S.planarTendency P D χ ν ψ₁ ψ j y t -
      (P.modifiedBadTerm D.approx W₁ ψ₁).component j y =
      (stretchTerm U c W₁).component j y +
        (jetCorrectedVelocityTerm U c (S.finiteRankPart P D χ ν t)).component j y +
        (P.localResidual D.approx).component j y -
        (P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
          (S.finiteRankPart P D χ ν t)).component j y := fun y _ ↦ by
    simp only [planarTendency]; ring
  rw [P.modifiedVelocityField_eq_velocityField]
  have hmain := holderScale_mul_abs_holderNonlinearForcing_le_of_pieces P U c hE0 j hEh hx hz hR'
    hd.transport hd.stretch hd.finiteRank le_rfl le_rfl
  have hm : holderGapRateModulus j (x - z) (velocityField U x - velocityField U z) ≤
      holderGapRateModulus j (x - z) (((B.nonlinearHolder P).relax r).velocityIncrement x z) :=
    holderGapRateModulus_le_of_abs_le j (x - z)
      (by simpa [velocityField] using hd.velocityIncrement.1)
      (by simpa [velocityField] using hd.velocityIncrement.2)
  have hcert := (C.nonlinearHolder_relax hr).nonlinearHolder j x hx z hz hxz hne
  unfold NonlinearHolderBudget.bound at hcert
  have hκ := mul_le_mul_of_nonneg_right hm hE0
  linarith only [hmain, hcert, hκ, hfc, hd.residualPair]

end SplitHistory

/-- The constant of the nonlinear far-pair estimate is nonnegative when `C₀ ≥ 0`. -/
theorem farForcingConstant_nonneg (P : FrozenProfile) {M C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    0 ≤ farForcingConstant P M C₀ := by
  have hG : 0 ≤ ∑ k, holderGapBound k := Finset.sum_nonneg fun k _ ↦ holderGap_nonneg k _
  have ha : 0 ≤ P.strainBound := by
    unfold FrozenProfile.strainBound; norm_num [scalarScale, energyThreshold]; positivity
  have hφ := farXiConstant_pos
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hM : 0 ≤ max M 0 := le_max_right _ _
  unfold farForcingConstant
  positivity

/-- `(ν/2)^{-γ} ≤ 2 ν^{-γ}` for `ν > 0` and `γ ≤ 1`. -/
private theorem half_rpow_neg_le {ν γ : ℝ} (hν : 0 < ν) (hγ1 : γ ≤ 1) :
    (ν / 2) ^ (-γ) ≤ 2 * ν ^ (-γ) := by
  rw [div_eq_mul_inv, Real.mul_rpow hν.le (by norm_num), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hν.le _)
  rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  calc (2 : ℝ) ^ γ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
    _ = 2 := Real.rpow_one 2

/-- **The field `far` of `TwoPointComparisons`**, Part I, Section 6.4.8: from `P.Spec` and the
certificate bundle there are `K ≥ 0` and `ν₁ > 0` such that
for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every bootstrap history and bootstrap time, all half-plane streams `ψ₁`
of `ω₁` and `ψ` of `ω`, and every pair of the `η₁`- or `ξ₁`-Hölder component reaching
`max(|x|, |z|) ≥ ν/2`, the Boussinesq two-point forcing at the Euler state is within the
Boussinesq budget up to `K (δ + ν^{-γ₀})`, `γ₀ = α_{g,n} - 1/3 = 10⁻⁸`. On the ordered pair the
linear forcing is within the linear table up to `K E_* ν^{-1/6}`
(`exists_holderScale_mul_abs_linearHolderForcing_le_far`), the nonlinear forcing within the
nonlinear table relaxed by `(1 + K₁ δ)²` up to `farForcingConstant (ν/2)^{-γ₀}`
(`SplitHistory.IsBootstrapTime.holderScale_mul_abs_holderNonlinearForcing_le_far`, with the
velocity regularity `exists_holderWeight_mul_abs_modifiedVelocity_sub_le`), and the relaxation
costs `((1 + K₁ δ)² - 1) M_B ≤ (2 K₁ + K₁²) M_B δ` with the common bound `M_B = P.budgetBound D B`
of the budgets; the other order is the swapped pair. The point within `2 S(t)` is not used.
`exists_twoPointComparisons` uses the result for the Hölder components of `η₁` and `ξ₁` on the
pairs that the modified energy does not control with the Boussinesq weights. -/
theorem exists_twoPointFar {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ₁ ψ,
        IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j, j ≠ 0 →
        ∀ q ∈ (EnergyComponent.holder j).domain,
          (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
          ν / 2 ≤ max ‖q.1‖ ‖q.2‖ →
          (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| ≤
            B.stability.holderBudget j q.1 q.2 + K * (δ + ν ^ (-farPairExponent)) := by
  obtain ⟨K₁, ν₁a, hK₁, hν₁a, hK⟩ := exists_abs_coefficient_le_mul hP C (χ := χ) (ν₂ := ν₂)
  obtain ⟨KL, hKL, hlin⟩ := exists_holderScale_mul_abs_linearHolderForcing_le_far hP
  obtain ⟨C₀, ν₁b, hC₀, hν₁b, hUH⟩ := exists_holderWeight_mul_abs_modifiedVelocity_sub_le hP C
    (χ := χ) (ν₂ := ν₂)
  obtain ⟨M, hM⟩ := C.exists_strainFreeGradient_le hP
  have hBM := FrozenProfile.budgetBound_nonneg (P := P) (D := D) (B := B)
  set KN := farForcingConstant P M C₀ with hKNdef
  have hKN : 0 ≤ KN := farForcingConstant_nonneg P hC₀
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hγ0 := farPairExponent_pos
  have hγ6 : farPairExponent ≤ 1 / 6 := by norm_num [farPairExponent, growExponent]
  set ν₁ := max (max ν₁a ν₁b) (max 8 K₁) with hν₁def
  have hν₁8 : 8 ≤ ν₁ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨(2 * K₁ + K₁ ^ 2) * P.budgetBound D B + KL * energyThreshold + 2 * KN, ν₁,
    by positivity, by linarith, fun ν hν δ hδ S t ht ψ₁ ψ hψ₁ hψ j hj q hq _ hmax ↦ ?_⟩
  -- the parameters
  have hν8 : 8 ≤ ν := hν₁8.trans hν
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 := hS.delta_pos
  have hνa : ν₁a ≤ ν := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hνb : ν₁b ≤ ν := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  have hδa : δ ≤ ν₁a⁻¹ := hδ.trans (inv_anti₀ (by linarith) ((le_max_left _ _).trans
    (le_max_left _ _)))
  have hδb : δ ≤ ν₁b⁻¹ := hδ.trans (inv_anti₀ (by linarith) ((le_max_right _ _).trans
    (le_max_left _ _)))
  have hδ1 : δ ≤ 1 := hδ.trans (inv_le_one_of_one_le₀ (by linarith))
  have hK₁δ : K₁ * δ ≤ 1 := by
    have hm : 0 < max 8 K₁ := lt_max_of_lt_left (by norm_num)
    have h := hδ.trans (inv_anti₀ hm ((le_max_right _ _).trans hν₁def.ge))
    have e1 : K₁ * δ ≤ K₁ * (max 8 K₁)⁻¹ := mul_le_mul_of_nonneg_left h hK₁
    have e2 : K₁ * (max 8 K₁)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hm]; exact le_max_right _ _
    linarith
  set r := 1 + K₁ * δ with hrdef
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr2 : r ≤ 2 := by linarith
  have hb := hK ν hνa δ hδa S t ht
  have hE : modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤
      ENNReal.ofReal energyThreshold := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨hodd, -, -⟩ := hS.exists_isHalfPlaneStream hP C hν0 ht.mem hE
  have hU := hUH ν hνb δ hδb S t ht ψ hψ
  obtain ⟨hx, hz, hxz⟩ := hq
  -- the bound on the ordered pairs
  have key : ∀ {a c : ℝ^2}, a ∈ quadrant → c ∈ quadrant → a ≠ c → a 0 ≤ c 0 →
      ν / 2 ≤ max ‖a‖ ‖c‖ →
      (holderScale j : ℝ) * |P.holderForcing D.approx j (B.stability.basePoint j a c)
          (P.modifiedVelocityField ψ) (S.remainder t) ψ₁
          (fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t) a c| ≤
        B.stability.linearHolder j a c +
          (B.stability.scaleNonlinear (r ^ 2)).nonlinearHolder j a c +
          (KL * energyThreshold * ν ^ (-(1 / 6) : ℝ) + KN * (ν / 2) ^ (-farPairExponent)) := by
    intro a c ha hc hac hord hmax'
    have h1 := hlin C.velocity C.holderLinear.gamma_le hν8 hE0 hE hodd hψ₁ j
      (B.stability.basePoint j a c) ha hc hac hmax'
    have h2 := C.holderLinear.linear_le j a ha c hc hord hac
    have h3 := ht.holderScale_mul_abs_holderNonlinearForcing_le_far hP C hν8 hr hr2 hb
      (ψ₁ := ψ₁) hψ hM hC₀ hU j ha hc hord hac
    have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
    unfold FrozenProfile.holderForcing
    calc (holderScale j : ℝ) * |_ + _| ≤
          (holderScale j : ℝ) * |P.linearHolderForcing D.approx j (B.stability.basePoint j a c)
              (S.remainder t) ψ₁ a c| +
            (holderScale j : ℝ) * |P.holderNonlinearForcing j (P.modifiedVelocityField ψ)
              (fun y ↦ (S.remainder t).component j y * holderWeight j y)
              (fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t -
                (P.modifiedBadTerm D.approx (S.remainder t) ψ₁).component j y) a c| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hμ
      _ ≤ _ := by linarith
  -- the pair `(q.1, q.2)` and the relaxed budget
  have hpair : (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| ≤
      (B.stability.scaleNonlinear (r ^ 2)).holderBudget j q.1 q.2 +
        (KL * energyThreshold * ν ^ (-(1 / 6) : ℝ) + KN * (ν / 2) ^ (-farPairExponent)) := by
    unfold SplitHistory.planarForcing
    by_cases hord : q.1 0 ≤ q.2 0
    · simp only [StabilityTables.holderBase, StabilityTables.holderBudget, hord, ↓reduceIte]
      exact key hx hz hxz hord hmax
    · have hord' : q.2 0 ≤ q.1 0 := (lt_of_not_ge hord).le
      simp only [StabilityTables.holderBase, StabilityTables.holderBudget, hord, ↓reduceIte]
      have hswap := P.holderForcing_swap D.approx j (B.stability.basePoint j q.2 q.1)
        (P.modifiedVelocityField ψ) (S.remainder t) ψ₁
        (fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t) q.1 q.2
      rw [show P.holderForcing D.approx j (!B.stability.basePoint j q.2 q.1)
          (P.modifiedVelocityField ψ) (S.remainder t) ψ₁
          (fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t) q.1 q.2 =
        -P.holderForcing D.approx j (B.stability.basePoint j q.2 q.1)
          (P.modifiedVelocityField ψ) (S.remainder t) ψ₁
          (fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t) q.2 q.1 by rw [hswap, neg_neg], abs_neg]
      exact key hz hx hxz.symm hord' (by rwa [max_comm])
  have hr2' : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hrel := C.componentBudget_scaleNonlinear_le_add hP (.holder j) ⟨hx, hz, hxz⟩ t hr2'
  change (B.stability.scaleNonlinear (r ^ 2)).holderBudget j q.1 q.2 ≤
    B.stability.holderBudget j q.1 q.2 + (r ^ 2 - 1) * P.budgetBound D B at hrel
  -- the constants
  have hνγ : 0 ≤ ν ^ (-farPairExponent) := Real.rpow_nonneg hν0.le _
  have h1 : (r ^ 2 - 1) * P.budgetBound D B ≤ (2 * K₁ + K₁ ^ 2) * P.budgetBound D B * δ := by
    have hδδ : δ ^ 2 ≤ δ := by nlinarith
    have e : r ^ 2 - 1 ≤ (2 * K₁ + K₁ ^ 2) * δ := by
      rw [hrdef]; nlinarith [mul_le_mul_of_nonneg_left hδδ (sq_nonneg K₁)]
    nlinarith [mul_le_mul_of_nonneg_right e hBM]
  have h2 : KL * energyThreshold * ν ^ (-(1 / 6) : ℝ) ≤
      KL * energyThreshold * ν ^ (-farPairExponent) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      (by positivity)
  have h3 : KN * (ν / 2) ^ (-farPairExponent) ≤ 2 * KN * ν ^ (-farPairExponent) := by
    have := mul_le_mul_of_nonneg_left (half_rpow_neg_le hν0 (hγ6.trans (by norm_num))) hKN
    linarith
  have hfin : (2 * K₁ + K₁ ^ 2) * P.budgetBound D B * δ +
      KL * energyThreshold * ν ^ (-farPairExponent) + 2 * KN * ν ^ (-farPairExponent) ≤
      ((2 * K₁ + K₁ ^ 2) * P.budgetBound D B + KL * energyThreshold + 2 * KN) *
        (δ + ν ^ (-farPairExponent)) := by
    have hA : 0 ≤ (2 * K₁ + K₁ ^ 2) * P.budgetBound D B := by positivity
    have hB' : 0 ≤ KL * energyThreshold + 2 * KN := by positivity
    nlinarith [mul_nonneg hA hνγ, mul_nonneg hB' hδ0.le]
  linarith

end Euler.BoundaryBlowup
