/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.OnePointComparisons
public import EulerBlowup.Boundary.Stability.AxisBounds
public import EulerBlowup.Boundary.Stability.OnePointComponents
public import EulerBlowup.Boundary.Stability.TwoPointBounds
public import EulerBlowup.Boundary.Stability.FiniteRankBounds
public import EulerBlowup.Boundary.Stability.FarFieldBounds
public import BoussinesqBlowup.Boundary.Stability.Margins
public import BoussinesqBlowup.Boundary.Stability.FarFieldRatios
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# The active bounds of the one-point components

## Motivation

Seven components of the Euler energy `E_{4,m}` are weighted sup norms of `W₁`. Each is driven by
the Euler forcing. On the region where the solution lives, is this forcing within the
Boussinesq budget up to an error of size `σ = δ + ν^{-γ}`? (step 4 of the Euler outline, the
comparisons of Part I, Sections 6.4.4-6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The seven one-point components of `E_{4,m}` solve their equations along the particle field with
the Boussinesq dampings and the Euler forcing `F^E(ρ)` (`OnePointComponents.lean`). At every
comparison point `F^E(ρ) = F^B(ρ) + ρ Comp + W₁ᵢ Dρ(Δv)` (`ForcingComparison.lean`). This file
bounds the three pieces under the bootstrap premise on the active region `|x| ≤ 2 S(t)` (Chen
and Hou, Part I, Sections 6.4.4-6.4.9):

* `F^B(ρ)`: the Boussinesq budget lemmas in their pointwise forms
  (`abs_weightedForcing_decayWeight_le_of_couplings` and its companions), with the couplings, the
  velocity remainder of `ω₁` and the strain from the components of `E_{4,m}`, and the forcing
  tables relaxed by `1 + K σ` (`OnePointComparisons.planarTables`): `F^B ≤ L + (1 + K σ) NF`.
  Beyond `|x| = ν/2` the energy controls `ξ₁` only with the far weights, so there the lemmas are
  applied to the state `(ω₁, η₁, 0)`, whose forcing differs from `F^B` by the coupling
  `-ρ (v̄_x + v_x(ψ)) ξ₁` of `η` (`weightedForcing_eq_xi_zero`).
* `ρ Comp`: the comparisons of `InnerComparisons` and `OnePointComparisons`, with the components of
  `E_{4,m}` and the ratios `φ₂ ≤ φ₃ ≤ 3.8 φ₂`, `φ_{g,2} ≤ φ_{g,3} ≤ 3.8 φ_{g,2}` of the weights.
  `Comp` has seven terms: the residual, the operators on `Ŵ₂`, the diagonal rates, the
  couplings, the stretching, the velocity terms on `Ŵ₂` and the linear modes
  (`SplitHistory.comparisonForcing_component`).
* `W₁ᵢ Dρ(Δv)`: the velocity comparisons with the logarithmic derivatives of the weights.

The relaxed budgets cost `(s - 1) M` with the common bound `M` of the budgets
(`Certificates.le_componentBudget_add_of_le_scaleNonlinear`), so the error of every active bound
is `K (M + n K + 7) σ` with the rank `n` of the velocity approximation (`onePointError`).

## Main results

* `InnerComparisons.activeBounds`: the seven active bounds, the hypotheses `hdecay`, `haxis`,
  `hgrow` of `innerEstimate_of_forcingBounds`, with the error `onePointError P D B K · σ` (all
  profiles with `P.Spec`, all data and budgets with the bundle, all comparisons with `K ≥ 0` and
  `ν₁ > 0`, all bootstrap histories with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹`). Its three parts are
  `InnerComparisons.isActiveBound_decay`, `InnerComparisons.isActiveBound_axis` and
  `InnerComparisons.isActiveBound_grow`.
* `Certificates.abs_weightedForcing_decayWeight_le_relaxed`,
  `Certificates.axisScale_mul_abs_weightedForcing_le_relaxed` and
  `Certificates.growScale_mul_abs_weightedForcing_le_relaxed`: (D.2)-(D.3), (D.5), (D.7)-(D.9)
  at one point with tables relaxed by `s ≥ 1` (all states with the stated bounds at the point).
* `FrozenProfile.Spec.weightedForcing_eq_xi_zero`: the Boussinesq forcing of `(ω₁, η₁, 0)`
  (all states differentiable at the point), with the state `PerturbationState.withoutXi`
  (definition).
* `SplitHistory.IsBootstrapHistory.exists_isComparisonPoint`: every point of the active region
  is a comparison point (all bootstrap histories at the times of the inner premise).
* `SplitHistory.IsComparisonPoint.abs_pieces_le`: the rate, stretching and transport pieces at a
  comparison point, from `abs_rateDifference_component_le`, `abs_stretch_sub_component_le` and
  `abs_fderiv_weight_le`; the linear modes are `abs_modeRange_sum_mul_le`.
* `abs_mul_weight_le_of_modifiedEnergy₄`, `axisScale_mul_abs_omega_le_of_modifiedEnergy₄`,
  `scale_mul_abs_value_le_of_modifiedEnergy₄`, `scalarEnergy_le_modifiedEnergy₄`: what
  `E_{4,m}(W₁, W) ≤ E` gives at one point (all states).
* `onePointError` (definition): the constant `K (M + n K + 7)`.
* `streamVelocity_eq_partialDeriv`, `FrozenProfile.Spec.velocityDeriv_eq_partialDeriv`,
  `decayWeight_le_four_mul`, `growScale_mul_growWeight_le_four_mul`, `componentWeight_eq`: the
  derivatives of the planar velocities at interior points and the ratios of the weights.

## Relations

The equations of the components and `SplitHistory.IsActiveBound` are in
`OnePointComponents.lean`; the identity of the forcings is
`SplitHistory.IsComparisonPoint.weightedForcing_eq` (`ForcingComparison.lean`). The comparisons
are the fields of `InnerComparisons` and `OnePointComparisons`, with their axis forms
`residualAxis_of_residual`, `finiteRankAxis_of_finiteRank` and `couplingAxis_of_coupling`
(`AxisBounds.lean`). The Boussinesq side is in the folder `BoussinesqBlowup/Boundary/Stability`:
the budget lemmas at one point (`abs_weightedForcing_decayWeight_le_of_couplings` and its
companions), the relaxed budgets `Budgets.scaleNonlinear` and the ratios of the weights
`decayWeight_two_le`, `growWeight_two_le`.

`exists_bootstrapEstimates` (`InnerInputs.lean`) passes `InnerComparisons.activeBounds` to
`innerEstimate_of_forcingBounds` (`InnerBootstrap.lean`). `ComparisonForcingHolder.lean`,
`TwoPointTendency.lean` and `StrainForcingComparison.lean` use
`SplitHistory.comparisonForcing_component` and `SplitHistory.IsComparisonPoint.abs_pieces_le`
for the Hölder and the scalar components. `abs_mul_weight_le_of_modifiedEnergy₄` is used in
ten declarations of other modules, among them `FarXiLinear.lean`, `FarXiForcing.lean`,
`PlanarTables.lean` and `WeightTransport.lean`.

## What stays open

The comparisons `InnerComparisons` and `OnePointComparisons` are hypotheses here;
`InnerInputs.lean` proves them. The bounds hold on the active region `|x| ≤ 2 S(t)` only. The
common bound `M` of the budgets in the error constant is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, Sections 5.3, 5.5, 6.4.4-6.4.9 and Appendix D.1.
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped Topology ENNReal

set_option linter.missingDocs true

/-! ### The components of `E_{4,m}` -/

/-- **Every inner component is within the energy**: `E_{4,m}(W₁, W) ≤ E` gives
`μ_c |c.value| ≤ E` on the inner domain of every component. -/
theorem scale_mul_abs_value_le_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) (c : EnergyComponent)
    {p : c.Point} (hp : p ∈ innerDomain ν c) : c.scale * |c.value W₁ W p| ≤ E :=
  (ENNReal.ofReal_le_ofReal_iff hE0).1 ((le_innerEnergy (W₁ := W₁) (W := W) c hp).trans
    ((le_max_left _ _).trans (modifiedEnergy₄_eq_max ν W₁ W).ge |>.trans hE))

/-- The scalar part of `E_{4,m}` is the scalar part of `E₄`. -/
theorem scalarEnergy_le_modifiedEnergy₄ (ν : ℝ) (W₁ W : PerturbationState) :
    scalarEnergy W₁ W ≤ modifiedEnergy₄ ν W₁ W :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### The planar velocities at interior points -/

/-- The derivatives of the planar velocity `∇^⊥ψ` of a stream `C²` on the closed upper half-plane
at a point of the open upper half-plane: `u_x`, `v_x`, `u_y` of `streamVelocity` and
`v_y = -u_x`. -/
theorem streamVelocity_eq_partialDeriv {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1})
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    streamVelocity ψ .ux x = (∂[(0 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 0) x ∧
      streamVelocity ψ .vx x = (∂[(0 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 1) x ∧
      streamVelocity ψ .uy x = (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 0) x ∧
      -streamVelocity ψ .ux x = (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 1) x := by
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have h2 := PDE.eqOn_partialDeriv_partialDerivWithin (f := ψ) isOpen_upperHalfPlane hs
  have hw : ∀ i : Fin 2, partialDerivWithin i
      (partialDerivWithin i ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x =
      (∂[i] (partialDerivWithin i ψ {y | 0 ≤ y 1})) x := fun i ↦
    partialDerivWithin_of_mem_nhds i hH
  have hw' : partialDerivWithin 0 (partialDerivWithin 1 ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x =
      (∂[(0 : Fin 2)] (partialDerivWithin 1 ψ {y | 0 ≤ y 1})) x :=
    partialDerivWithin_of_mem_nhds 0 hH
  have e0 : (fun y ↦ planarStreamVelocity ψ y 0) = fun y ↦ -(∂[(1 : Fin 2)] ψ) y := by
    funext y; simp
  have e1 : (fun y ↦ planarStreamVelocity ψ y 1) = fun y ↦ (∂[(0 : Fin 2)] ψ) y := by
    funext y; simp
  have hcomm : (∂[(1 : Fin 2)] fun y ↦ (∂[(0 : Fin 2)] ψ) y) x =
      (∂[(0 : Fin 2)] fun y ↦ (∂[(1 : Fin 2)] ψ) y) x :=
    partialDeriv_partialDeriv_comm_at 1 0 (hψ.contDiffAt hH)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0, show (∂[(0 : Fin 2)] fun y ↦ -(∂[(1 : Fin 2)] ψ) y) x =
      -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x from partialDeriv_neg]
    simp only [streamVelocity, hw', h2 1 0 hx]
  · rw [e1]
    simp only [streamVelocity, hw 0, h2 0 0 hx]
  · rw [e0, show (∂[(1 : Fin 2)] fun y ↦ -(∂[(1 : Fin 2)] ψ) y) x =
      -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x from partialDeriv_neg]
    simp only [streamVelocity, hw 1, h2 1 1 hx]
  · rw [e1, hcomm]
    simp only [streamVelocity, hw', h2 1 0 hx, neg_neg]

/-- The derivatives of the Boussinesq profile velocity at a point of the open upper half-plane:
`velocityDeriv` is the ordinary derivative, and `v̄_y = -ū_x`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.velocityDeriv_eq_partialDeriv
    {P : FrozenProfile} (hP : P.Spec)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j k : Fin 2) :
    P.velocityDeriv j k x = (∂[j] fun y ↦ P.velocity y k) x ∧
      (∂[(1 : Fin 2)] fun y ↦ P.velocity y 1) x = -P.velocityDeriv 0 0 x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  refine ⟨partialDerivWithin_of_mem_nhds j hH, ?_⟩
  have hev : (fun y ↦ P.velocity y 1) =ᶠ[𝓝 x] fun y ↦ planarStreamVelocity P.streamFunction y 1 :=
    eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by rw [P.velocity_eqOn hy]
  rw [(hev.partialDeriv 1).eq_of_nhds, P.velocityDeriv_eqOn 0 0 hx]
  have h := (streamVelocity_eq_partialDeriv (hP.streamFunction_regular.of_le (by norm_num)) hx)
  rw [← h.2.2.2, h.1]

/-! ### The Boussinesq forcing of `(ω₁, η₁, 0)` -/

/-- The state `(ω, η, 0)` of a state without its `ξ` component. -/
def _root_.Boussinesq.BoundaryBlowup.PerturbationState.withoutXi (G : PerturbationState) :
    PerturbationState :=
  ⟨G.omega, G.eta, 0⟩

/-- The components of `(ω, η, 0)` are differentiable within a set where those of `G` are. -/
theorem _root_.Boussinesq.BoundaryBlowup.PerturbationState.differentiableWithinAt_withoutXi
    {G : PerturbationState} {s : Set (ℝ^2)} {x : ℝ^2}
    (h : ∀ j, DifferentiableWithinAt ℝ (G.component j) s x) (j : Fin 3) :
    DifferentiableWithinAt ℝ (G.withoutXi.component j) s x := by
  fin_cases j
  · exact h 0
  · exact h 1
  · exact differentiableWithinAt_const 0

/-- The jets `ω_xy(0)`, `η_xy(0)` of `(ω, η, 0) + G₂` are those of `G + G₂`. -/
theorem _root_.Boussinesq.BoundaryBlowup.PerturbationState.originJet_withoutXi_add
    (G G₂ : PerturbationState) {i : Fin 3} (hi : i ≠ 2) :
    (G.withoutXi + G₂).originJet i = (G + G₂).originJet i := by
  have hω : (G.withoutXi + G₂).omega = (G + G₂).omega := rfl
  have hη : (G.withoutXi + G₂).eta = (G + G₂).eta := rfl
  fin_cases i
  · simp only [PerturbationState.originJet, Fin.zero_eta, Matrix.cons_val_zero, hω]
  · simp only [PerturbationState.originJet, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      hη]
  · exact absurd rfl hi

/-- The near-origin defect of `(ω, η, 0) + G₂` in the components `ω`, `η` is that of `G + G₂`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.jetDefect_withoutXi_add (P : FrozenProfile)
    (A : VelocityApproximation) (G G₂ : PerturbationState) (ψ : ℝ^2 → ℝ) {i : Fin 3}
    (hi : i ≠ 2) : P.jetDefect A (G.withoutXi + G₂) G₂ ψ i = P.jetDefect A (G + G₂) G₂ ψ i := by
  have hω : (G.withoutXi + G₂).omega = (G + G₂).omega := rfl
  simp only [FrozenProfile.jetDefect, G.originJet_withoutXi_add G₂ hi, hω]

/-- **The Boussinesq forcing of `(ω₁, η₁, 0)`**: with `W = W₁ + Ŵ₂` and `W' = (ω₁, η₁, 0) + Ŵ₂`,
the vorticity forcing is unchanged and the `η` forcing loses the coupling `-ρ (v̄_x + v_x(ψ)) ξ₁`
(the term `-v̄^N_x ξ₁` of the modified bad term and `-V_x ξ₁` of the stretching, with
`v̄^N_x + v_x(ε̄) = v̄_x`). -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.weightedForcing_eq_xi_zero
    {P : FrozenProfile} (hP : P.Spec)
    (A : VelocityApproximation) {W₁ W₂ R : PerturbationState} {ψ₁ ψ ρ : ℝ^2 → ℝ} {x : ℝ^2}
    (hx : x ∈ upperHalfPlane)
    (hW₁ : ∀ j, DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) :
    P.weightedForcing A W₁ (W₁ + W₂) W₂ R ψ₁ ψ ρ 0 x =
        P.weightedForcing A W₁.withoutXi (W₁.withoutXi + W₂) W₂ R ψ₁ ψ ρ 0 x ∧
      P.weightedForcing A W₁ (W₁ + W₂) W₂ R ψ₁ ψ ρ 1 x =
        P.weightedForcing A W₁.withoutXi (W₁.withoutXi + W₂) W₂ R ψ₁ ψ ρ 1 x -
          (P.velocityDeriv 0 1 x + streamVelocity ψ .vx x) * W₁.xi x * ρ x := by
  have hx0 : 0 ≤ x 1 := le_of_lt hx
  have hW₁' := PerturbationState.differentiableWithinAt_withoutXi hW₁
  obtain ⟨-, d1, -⟩ := hP.velocityDeriv_eq_add hx0
  have e := fun i ↦ P.weightedForcing_eq A (R := R) (ψ₁ := ψ₁) (ψ := ψ) (ρ := ρ) hx0 hW₁ hW₂ i
  have e' := fun i ↦ P.weightedForcing_eq A (R := R) (ψ₁ := ψ₁) (ψ := ψ) (ρ := ρ) hx0 hW₁' hW₂ i
  have hJ0 := W₁.originJet_withoutXi_add W₂ (i := 0) (by decide)
  have hJ1 := W₁.originJet_withoutXi_add W₂ (i := 1) (by decide)
  have hj0 := P.jetDefect_withoutXi_add A W₁ W₂ ψ (i := 0) (by decide)
  have hj1 := P.jetDefect_withoutXi_add A W₁ W₂ ψ (i := 1) (by decide)
  have c0 : W₁.withoutXi.component 0 = W₁.component 0 := rfl
  have c1 : W₁.withoutXi.component 1 = W₁.component 1 := rfl
  have bω : (P.modifiedBadTerm A W₁.withoutXi ψ₁).component 0 x =
      (P.modifiedBadTerm A W₁ ψ₁).component 0 x := rfl
  have sω : (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁.withoutXi).component 0 x =
      (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component 0 x := rfl
  have bη : (P.modifiedBadTerm A W₁ ψ₁).component 1 x =
      (P.modifiedBadTerm A W₁.withoutXi ψ₁).component 1 x -
        P.numericalVelocityDeriv 0 1 x * W₁.xi x := by
    simp only [FrozenProfile.modifiedBadTerm, PerturbationState.add_component, Pi.add_apply]
    change -P.numericalVelocityDeriv 0 1 x * W₁.xi x + _ =
      -P.numericalVelocityDeriv 0 1 x * 0 + _ - _
    have hwω : W₁.withoutXi.omega = W₁.omega := rfl
    rw [hwω]
    ring
  have sη : (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component 1 x =
      (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁.withoutXi).component 1 x -
        P.modifiedVelocity ψ .vx x * W₁.xi x := by
    change 2 * _ * W₁.eta x - _ * W₁.eta x - P.modifiedVelocity ψ .vx x * W₁.xi x =
      2 * _ * W₁.eta x - _ * W₁.eta x - P.modifiedVelocity ψ .vx x * 0 - _
    ring
  have hU : P.modifiedVelocity ψ .vx x =
      streamVelocity ψ .vx x + streamVelocity P.poissonErrorStream .vx x := rfl
  refine ⟨?_, ?_⟩
  · rw [e 0, e' 0, hj0, hJ0, bω, sω, c0]
  · rw [e 1, e' 1, hj1, hJ1, bη, sη, c1, hU, d1]
    ring

/-! ### The pieces of the comparison forcing -/

section Pieces

variable {x : ℝ^2} {ε : ℝ}

/-- **The difference of the diagonal rates** on a state: with `|c̄_ω,E - c̄_ω| ≤ ε`,
`|ū_E,x - ū_x| ≤ ε` and `|v̄_E,y - v̄_y| ≤ ε` (`v̄_y = -ū_x`), each component is at most
`3 ε |Gᵢ|`. -/
theorem abs_rateDifference_component_le {P : FrozenProfile} {c : ℝ} {Ψ : ℝ^2 → ℝ}
    (G : PerturbationState) (h₀ : |profileVorticityRate P c Ψ - P.vorticityRate| ≤ ε)
    (h₁ : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 0 0 x| ≤ ε)
    (h₂ : |(∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x + P.velocityDeriv 0 0 x| ≤ ε)
    (i : Fin 3) :
    |(rateDifference P c Ψ G).component i x| ≤ 3 * ε * |G.component i x| := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₀
  fin_cases i
  · change |(profileVorticityRate P c Ψ - P.vorticityRate) * G.omega x| ≤ 3 * ε * |G.omega x|
    rw [abs_mul]
    nlinarith [abs_nonneg (G.omega x)]
  · change |(2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
      ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 0 0 x)) * G.eta x| ≤
      3 * ε * |G.eta x|
    rw [abs_mul]
    have : |2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
        ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 0 0 x)| ≤
        3 * ε := by
      have := abs_sub (2 * (profileVorticityRate P c Ψ - P.vorticityRate))
        ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 0 0 x)
      rw [abs_mul, abs_two] at this
      linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · change |(2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
      ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x + P.velocityDeriv 0 0 x)) * G.xi x| ≤
      3 * ε * |G.xi x|
    rw [abs_mul]
    have : |2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
        ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x + P.velocityDeriv 0 0 x)| ≤
        3 * ε := by
      have := abs_sub (2 * (profileVorticityRate P c Ψ - P.vorticityRate))
        ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x + P.velocityDeriv 0 0 x)
      rw [abs_mul, abs_two] at this
      linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- The `η` component of the difference of the stretchings, written out. -/
theorem stretch_sub_eta_eq (c : ℝ) (φ ψ : ℝ^2 → ℝ) (G : PerturbationState) :
    (rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).eta x =
      (2 * (rescaledStrain c φ - streamStrain ψ) -
          ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x - streamVelocity ψ .ux x)) *
          G.eta x -
        ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x - streamVelocity ψ .vx x) *
          G.xi x := by
  simp only [rescaledStretch, stretchTerm, PerturbationState.sub_eta, Pi.sub_apply]
  ring

/-- **The difference of the stretchings** on a state: with the strain within `ε` and the first
derivatives of the two velocities within `ε` (`v_y = -u_x` for the planar velocity), the
components are at most `ε |G₀|`, `3 ε |G₁| + ε |G₂|` and `3 ε |G₂| + ε |G₁|`. -/
theorem abs_stretch_sub_component_le {c : ℝ} {φ ψ : ℝ^2 → ℝ} (G : PerturbationState)
    (hs : |rescaledStrain c φ - streamStrain ψ| ≤ ε)
    (h00 : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x - streamVelocity ψ .ux x| ≤ ε)
    (h01 : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x - streamVelocity ψ .vx x| ≤ ε)
    (h10 : |(∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x - streamVelocity ψ .uy x| ≤ ε)
    (h11 : |(∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x + streamVelocity ψ .ux x| ≤ ε) :
    |(rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).omega x| ≤
        ε * |G.omega x| ∧
      |(rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).eta x| ≤
        3 * ε * |G.eta x| + ε * |G.xi x| ∧
      |(rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).xi x| ≤
        3 * ε * |G.xi x| + ε * |G.eta x| := by
  have two : ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε → |2 * a - b| ≤ 3 * ε := fun a b ha hb ↦ by
    have := abs_sub (2 * a) b
    rw [abs_mul, abs_two] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [rescaledStretch, stretchTerm, PerturbationState.sub_omega, Pi.sub_apply]
    rw [show rescaledStrain c φ * G.omega x - streamStrain ψ * G.omega x =
      (rescaledStrain c φ - streamStrain ψ) * G.omega x by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  · rw [stretch_sub_eta_eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (two _ _ hs h00) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h01 (abs_nonneg _))
  · simp only [rescaledStretch, stretchTerm, PerturbationState.sub_xi, Pi.sub_apply]
    rw [show (2 * rescaledStrain c φ - (∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x) *
        G.xi x - (∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x * G.eta x -
        (2 * streamStrain ψ * G.xi x - streamVelocity ψ .uy x * G.eta x +
          streamVelocity ψ .ux x * G.xi x) =
      (2 * (rescaledStrain c φ - streamStrain ψ) -
          ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x + streamVelocity ψ .ux x)) *
          G.xi x -
        ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x - streamVelocity ψ .uy x) *
          G.eta x by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (two _ _ hs h11) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h10 (abs_nonneg _))

/-- **The transport of a weight by a small velocity**: for one of the mixed weights `ρ` and a
vector `v` with `|v₀| ≤ ε x₀`, `|v₁| ≤ ε x₁` at a point of the quadrant, `|Dρ(v)| ≤ 6 ε ρ`. -/
theorem abs_fderiv_weight_le (ρ : SupWeight) (hx : x ∈ quadrant) {v : ℝ^2}
    (h0 : |v 0| ≤ ε * x 0) (h1 : |v 1| ≤ ε * x 1) :
    |fderiv ℝ ρ.weight x v| ≤ 6 * ε * ρ.weight x := by
  have hρ : 0 < ρ.weight x := by
    cases ρ with
    | decay i => exact decayWeight_pos i hx
    | grow i => exact growWeight_pos i hx
    | axis => exact axisWeight_pos hx
  have hK : ρ.exponentBound ≤ 5 / 2 := by
    cases ρ with
    | decay i => fin_cases i <;> norm_num [SupWeight.exponentBound]
    | grow i => fin_cases i <;> norm_num [SupWeight.exponentBound]
    | axis => norm_num [SupWeight.exponentBound]
  have hε : 0 ≤ ε := by
    have := (abs_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_left this hx.1
  have hd : ∀ j : Fin 2, |(∂[j] ρ.weight) x * v j| ≤ 3 * ε * ρ.weight x := by
    intro j
    have hb := abs_mul_partialDeriv_div_le ρ j hx
    have hxj : 0 < x j := by fin_cases j; exacts [hx.1, hx.2]
    have hvj : |v j| ≤ ε * x j := by fin_cases j; exacts [h0, h1]
    have hb' : |x j * (∂[j] ρ.weight) x / ρ.weight x| ≤ 3 := by
      refine hb.trans ?_
      split_ifs <;> linarith
    rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos hxj, div_le_iff₀ hρ] at hb'
    have e : |(∂[j] ρ.weight) x * v j| = |(∂[j] ρ.weight) x| * |v j| := abs_mul _ _
    rw [e]
    calc |(∂[j] ρ.weight) x| * |v j| ≤ |(∂[j] ρ.weight) x| * (ε * x j) :=
          mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
      _ = ε * (x j * |(∂[j] ρ.weight) x|) := by ring
      _ ≤ ε * (3 * ρ.weight x) := mul_le_mul_of_nonneg_left hb' hε
      _ = 3 * ε * ρ.weight x := by ring
  rw [fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
  calc _ ≤ |(∂[(0 : Fin 2)] ρ.weight) x * v 0| + |(∂[(1 : Fin 2)] ρ.weight) x * v 1| :=
        abs_add_le _ _
    _ ≤ 3 * ε * ρ.weight x + 3 * ε * ρ.weight x := add_le_add (hd 0) (hd 1)
    _ = 6 * ε * ρ.weight x := by ring

/-- **The linear modes**: with `|bᵢ - aᵢ| ≤ ε` and `|F̄ᵢ,ⱼ| ρ ≤ M`, the combination
`∑ᵢ (bᵢ - aᵢ) F̄ᵢ` is at most `n ε M` in the component `j` with the weight `ρ ≥ 0`, `n` the rank. -/
theorem abs_modeRange_sum_mul_le {P : FrozenProfile} {A : VelocityApproximation}
    {b a : Fin A.rank → ℝ} {ρ M : ℝ} {j : Fin 3} (hρ : 0 ≤ ρ) (hba : ∀ i, |b i - a i| ≤ ε)
    (hM : ∀ i, |(P.modeRange A i).component j x| * ρ ≤ M) :
    |(∑ i, (b i - a i) • P.modeRange A i).component j x| * ρ ≤ A.rank * ε * M := by
  rw [PerturbationState.sum_component, Finset.sum_apply]
  have hε : ∀ i, 0 ≤ ε := fun i ↦ (abs_nonneg _).trans (hba i)
  calc |∑ i, ((b i - a i) • P.modeRange A i).component j x| * ρ
      ≤ (∑ i, |((b i - a i) • P.modeRange A i).component j x|) * ρ :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hρ
    _ = ∑ i, |b i - a i| * (|(P.modeRange A i).component j x| * ρ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul, abs_mul]
        ring
    _ ≤ ∑ _i : Fin A.rank, ε * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hM0 : 0 ≤ |(P.modeRange A i).component j x| * ρ :=
          mul_nonneg (abs_nonneg _) hρ
        exact mul_le_mul (hba i) (hM i) hM0 (hε i)
    _ = A.rank * ε * M := by simp [Finset.sum_const]; ring

end Pieces

/-! ### The weights of the cross terms -/

/-- For `i, j ∈ {1, 2}`, `φᵢ ≤ 4 φⱼ` on the quadrant. -/
theorem decayWeight_le_four_mul {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) {x : ℝ^2}
    (hx : x ∈ quadrant) : decayWeight i x ≤ 4 * decayWeight j x := by
  have h12 := decayWeight_one_le hx
  have h21 := decayWeight_two_le hx
  have h1 := decayWeight_pos 1 hx
  have h2 := decayWeight_pos 2 hx
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · exact absurd rfl hi
  all_goals rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hj
    | linarith

/-- For `i, j ∈ {1, 2}`, `μ_{g,i} φ_{g,i} ≤ 4 μ_{g,j} φ_{g,j}` on the quadrant
(`μ_{g,2} = μ_{g,3}`). -/
theorem growScale_mul_growWeight_le_four_mul {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) {x : ℝ^2}
    (hx : x ∈ quadrant) : growScale i * growWeight i x ≤ 4 * (growScale j * growWeight j x) := by
  have h12 := growWeight_one_le hx
  have h21 := growWeight_two_le hx
  have h1 := growWeight_pos 1 hx
  have h2 := growWeight_pos 2 hx
  have hμ1 : (growScale 1 : ℝ) = 23 / 100 := by norm_num [growScale]
  have hμ2 : (growScale 2 : ℝ) = 23 / 100 := by norm_num [growScale]
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · exact absurd rfl hi
  all_goals rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hj
    | (rw [hμ1, hμ2] at *; linarith)

/-- On the inner domain of a component the weights of `E_{4,m}` are the Boussinesq weights. -/
theorem componentWeight_eq {ν : ℝ} {i : Fin 3} {x : ℝ^2} (h : i = 2 → ‖x‖ < ν / 2) :
    componentDecayWeight ν i x = decayWeight i x ∧ componentGrowWeight ν i x = growWeight i x := by
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨modifiedDecayWeight_of_lt (h rfl), modifiedGrowWeight_of_lt (h rfl)⟩

/-- **The weighted values of `W₁` at one point**: `E_{4,m}(W₁, W) ≤ E` gives `|W₁ⱼ| φⱼ ≤ E` and
`μ_{g,j} |W₁ⱼ| φ_{g,j} ≤ E` at every point of the quadrant for `ω₁`, `η₁`, and for `ξ₁` inside
`|x| = ν/2`. -/
theorem abs_mul_weight_le_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState} (hE0 : 0 ≤ E)
    (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {x : ℝ^2} (hx : x ∈ quadrant) (j : Fin 3)
    (hj : j = 2 → ‖x‖ < ν / 2) :
    |W₁.component j x| * decayWeight j x ≤ E ∧
      growScale j * (|W₁.component j x| * growWeight j x) ≤ E := by
  have hd := scale_mul_abs_value_le_of_modifiedEnergy₄ hE0 hE (.decay j) (p := x) ⟨hx, hj⟩
  have hg := scale_mul_abs_value_le_of_modifiedEnergy₄ hE0 hE (.grow j) (p := x) ⟨hx, hj⟩
  simp only [EnergyComponent.scale, EnergyComponent.value, one_mul, abs_mul,
    abs_of_pos (decayWeight_pos j hx), abs_of_pos (growWeight_pos j hx)] at hd hg
  exact ⟨hd, hg⟩

/-- The axis component of `E_{4,m}` at one point: `(√2/τ₁) |ω₁| φ₄ ≤ E`. -/
theorem axisScale_mul_abs_omega_le_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {x : ℝ^2}
    (hx : x ∈ quadrant) : √2 / holderCoupling * (|W₁.omega x| * axisWeight x) ≤ E := by
  have h := scale_mul_abs_value_le_of_modifiedEnergy₄ hE0 hE .axis (p := x) hx
  simpa only [EnergyComponent.scale, EnergyComponent.value, abs_mul,
    abs_of_pos (axisWeight_pos hx)] using h

/-! ### The Boussinesq forcing with relaxed tables -/

section Relaxed

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {s : ℝ}
  {G W₂ R : PerturbationState} {ψ₁ ψ : ℝ^2 → ℝ} {x : ℝ^2}

/-- **(D.2), (D.3) with relaxed tables**: for a state `G` with an odd vorticity, its half-plane
stream `ψ₁`, `E₃(ω, 0, 0) ≤ E_*` and `|Gⱼ| φⱼ ≤ E_*` at `x`, the strain bound of `E₄ ≤ E_*` and
the forcing tables scaled by `s ≥ 1` dominating at `x`, the Boussinesq forcing of `(G, G + W₂)`
in the weight `φᵢ` is within the budget of `B.scaleNonlinear s`. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.abs_weightedForcing_decayWeight_le_relaxed
    (C : Certificates P D B) (hs : 1 ≤ s) (hx : x ∈ quadrant)
    (hG : ∀ j, DifferentiableWithinAt ℝ (G.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) {i : Fin 3}
    (hκ : P.jetDefect D.approx (G + W₂) W₂ ψ i = 0) (hJ : (G + W₂).originJet i = W₂.originJet i)
    (hodd : IsTangentiallyOdd G.omega) (hψ₁ : IsHalfPlaneStream G.omega ψ₁)
    (hω : energy₃ ⟨G.omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold)
    (ha : |P.modifiedStrain ψ| ≤ scalarScale 2 * energyThreshold + |P.poissonStrain|)
    (hB : (B.forcing.scaleState s).Dominates P D.approx W₂ R ψ x)
    (hd : ∀ j, |G.component j x| * decayWeight j x ≤ energyThreshold) (t : ℝ) :
    |P.weightedForcing D.approx G (G + W₂) W₂ R ψ₁ ψ (decayWeight i) i x| ≤
      P.componentBudget D (B.scaleNonlinear s) (.decay i) x t := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have ha0 : (0 : ℝ) ≤ scalarScale 2 * energyThreshold + |P.poissonStrain| :=
    add_nonneg (mul_nonneg (by norm_num [scalarScale]) hE0) (abs_nonneg _)
  have hbr : 0 ≤ (B.residual P).decay i x :=
    (mul_nonneg (abs_nonneg _) (decayWeight_pos i hx).le).trans (C.residual.decay i x hx)
  have h := abs_weightedForcing_decayWeight_le_of_couplings (bf := B.forcing.scaleState s)
    C.residual rfl hx hG hW₂ hκ hJ
    (fun j ↦ abs_mul_le_div_mul_of_abs_mul_le (decayWeight_pos j hx) (decayWeight_pos i hx).le
      (hd j))
    (fun f ↦ C.velocityRemainder ⟨G.omega, 0, 0⟩ ψ₁ _ hE0 hodd hψ₁ hω x hx f) ha hB
  have hN := decayNonlinearBound_scaleState_le (br := B.residual P) (bf := B.forcing) hs ha0 hE0 hx
    hbr
  have hn := mul_le_mul_of_nonneg_left (C.decayingWeight.nonlinear i x hx) (zero_le_one.trans hs)
  have hl := C.decayingWeight.linear i x hx
  have e : P.decayLinearBound (B.forcing.scaleState s) energyThreshold i x =
      P.decayLinearBound B.forcing energyThreshold i x := rfl
  rw [e] at h
  change _ ≤ B.stability.linearDecay i x + s * B.stability.nonlinearDecay i x
  linarith

/-- **(D.5) with relaxed tables**: as `abs_weightedForcing_decayWeight_le_relaxed` for the
vorticity in the axis weight `φ₄`, with `(√2/τ₁) |ω| φ₄ ≤ E_*` at `x`. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.axisScale_mul_abs_weightedForcing_le_relaxed
    (C : Certificates P D B) (hs : 1 ≤ s) (hx : x ∈ quadrant)
    (hG : ∀ j, DifferentiableWithinAt ℝ (G.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x)
    (hκ : P.jetDefect D.approx (G + W₂) W₂ ψ 0 = 0) (hJ : (G + W₂).originJet 0 = W₂.originJet 0)
    (hodd : IsTangentiallyOdd G.omega) (hψ₁ : IsHalfPlaneStream G.omega ψ₁)
    (hω : energy₃ ⟨G.omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold)
    (ha : |P.modifiedStrain ψ| ≤ scalarScale 2 * energyThreshold + |P.poissonStrain|)
    (hB : (B.forcing.scaleState s).Dominates P D.approx W₂ R ψ x)
    (hd : ∀ j, |G.component j x| * decayWeight j x ≤ energyThreshold)
    (hax : √2 / holderCoupling * (|G.omega x| * axisWeight x) ≤ energyThreshold) (t : ℝ) :
    √2 / holderCoupling * |P.weightedForcing D.approx G (G + W₂) W₂ R ψ₁ ψ axisWeight 0 x| ≤
      P.componentBudget D (B.scaleNonlinear s) .axis x t := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have ha0 : (0 : ℝ) ≤ scalarScale 2 * energyThreshold + |P.poissonStrain| :=
    add_nonneg (mul_nonneg (by norm_num [scalarScale]) hE0) (abs_nonneg _)
  have hφ₄ := axisWeight_pos hx
  have hμ : (0 : ℝ) < √2 / holderCoupling :=
    div_pos (by positivity) (by norm_num [holderCoupling])
  have hbr : 0 ≤ (B.residual P).axis x :=
    (mul_nonneg (abs_nonneg _) hφ₄.le).trans (C.residual.axis x hx)
  have hX : ∀ j, |G.component j x| * axisWeight x ≤ axisCoupling energyThreshold x j := by
    intro j
    fin_cases j
    · have e : (holderCoupling : ℝ) / √2 * energyThreshold =
          energyThreshold / (√2 / holderCoupling) := by
        field_simp
      simp only [axisCoupling, Fin.zero_eta, Matrix.cons_val_zero, PerturbationState.component_zero,
        e]
      rw [le_div_iff₀ hμ]
      linarith
    · simpa [axisCoupling] using abs_mul_le_div_mul_of_abs_mul_le (decayWeight_pos 1 hx) hφ₄.le
        (hd 1)
    · simpa [axisCoupling] using abs_mul_le_div_mul_of_abs_mul_le (decayWeight_pos 2 hx) hφ₄.le
        (hd 2)
  have h := abs_weightedForcing_axisWeight_le_of_couplings (bf := B.forcing.scaleState s)
    C.residual rfl hx hG hW₂ hκ hJ hX
    (fun f ↦ C.velocityRemainder ⟨G.omega, 0, 0⟩ ψ₁ _ hE0 hodd hψ₁ hω x hx f) ha hB
  have hN := axisNonlinearBound_scaleState_le (br := B.residual P) (bf := B.forcing) hs ha0 hE0 hx
    hbr
  have hn := mul_le_mul_of_nonneg_left (C.decayingWeight.axisNonlinear x hx)
    (zero_le_one.trans hs)
  have hl := C.decayingWeight.axisLinear x hx
  have e : P.axisLinearBound (B.forcing.scaleState s) energyThreshold x =
      P.axisLinearBound B.forcing energyThreshold x := rfl
  rw [e] at h
  change _ ≤ √2 / holderCoupling * (B.stability.linearAxis x + s * B.stability.nonlinearAxis x)
  exact mul_le_mul_of_nonneg_left (by linarith) hμ.le

/-- **(D.7), (D.9) with relaxed tables**: as `abs_weightedForcing_decayWeight_le_relaxed` in the
growing weight `φ_{g,i}`, with also `μ_{g,j} |Gⱼ| φ_{g,j} ≤ E_*` at `x`. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.growScale_mul_abs_weightedForcing_le_relaxed
    (C : Certificates P D B) (hs : 1 ≤ s) (hx : x ∈ quadrant)
    (hG : ∀ j, DifferentiableWithinAt ℝ (G.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) {i : Fin 3}
    (hκ : P.jetDefect D.approx (G + W₂) W₂ ψ i = 0) (hJ : (G + W₂).originJet i = W₂.originJet i)
    (hodd : IsTangentiallyOdd G.omega) (hψ₁ : IsHalfPlaneStream G.omega ψ₁)
    (hω : energy₃ ⟨G.omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold)
    (ha : |P.modifiedStrain ψ| ≤ scalarScale 2 * energyThreshold + |P.poissonStrain|)
    (hB : (B.forcing.scaleState s).Dominates P D.approx W₂ R ψ x)
    (hd : ∀ j, |G.component j x| * decayWeight j x ≤ energyThreshold)
    (hg : ∀ j, growScale j * (|G.component j x| * growWeight j x) ≤ energyThreshold) (t : ℝ) :
    growScale i * |P.weightedForcing D.approx G (G + W₂) W₂ R ψ₁ ψ (growWeight i) i x| ≤
      P.componentBudget D (B.scaleNonlinear s) (.grow i) x t := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have ha0 : (0 : ℝ) ≤ scalarScale 2 * energyThreshold + |P.poissonStrain| :=
    add_nonneg (mul_nonneg (by norm_num [scalarScale]) hE0) (abs_nonneg _)
  have hbr : 0 ≤ (B.residual P).grow i x :=
    (mul_nonneg (abs_nonneg _) (growWeight_pos i hx).le).trans (C.residual.grow i x hx)
  have h := growScale_mul_abs_weightedForcing_le_of_couplings (bf := B.forcing.scaleState s)
    C.residual hE0 rfl hx hG hW₂ hκ hJ
    (fun j ↦ abs_mul_growWeight_le_of_le hx hE0 (hd j) (hg j) i)
    (fun f ↦ C.velocityRemainder ⟨G.omega, 0, 0⟩ ψ₁ _ hE0 hodd hψ₁ hω x hx f) ha hB
  have hN := growNonlinearBound_scaleState_le (br := B.residual P) (bf := B.forcing) hs ha0 hE0 hx
    hbr
  have hn := mul_le_mul_of_nonneg_left (C.growingWeight.nonlinear i x hx) (zero_le_one.trans hs)
  have hl := mul_le_mul_of_nonneg_left (C.growingWeight.linear i x hx) (growScale_pos i).le
  have e : P.growLinearBound (B.forcing.scaleState s) energyThreshold i x =
      P.growLinearBound B.forcing energyThreshold i x := rfl
  rw [e] at h
  change _ ≤ growScale i * (B.stability.linearGrow i x + s * B.stability.nonlinearGrow i x)
  calc growScale i * |P.weightedForcing D.approx G (G + W₂) W₂ R ψ₁ ψ (growWeight i) i x|
      ≤ growScale i * P.growLinearBound B.forcing energyThreshold i x +
          growNonlinearBound (B.residual P) (B.forcing.scaleState s)
            (scalarScale 2 * energyThreshold + |P.poissonStrain|) energyThreshold i x := h
    _ ≤ growScale i * B.stability.linearGrow i x +
          s * (growScale i * B.stability.nonlinearGrow i x) := add_le_add hl (hN.trans hn)
    _ = growScale i * (B.stability.linearGrow i x + s * B.stability.nonlinearGrow i x) := by ring

end Relaxed

/-! ### Bookkeeping of the pieces -/

/-- The stretching piece: `|c| ≤ 3 ε |a| + ε |b|` with `μ |a| r, μ |b| r ≤ 4 E` gives
`μ |c| r ≤ 16 ε E`. -/
private theorem scale_mul_abs_le_of_le_add {c a b μ r ε E : ℝ}
    (h : |c| ≤ 3 * ε * |a| + ε * |b|) (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (ha : μ * (|a| * r) ≤ 4 * E) (hb : μ * (|b| * r) ≤ 4 * E) : μ * (|c| * r) ≤ 16 * (ε * E) :=
  calc μ * (|c| * r) ≤ μ * ((3 * ε * |a| + ε * |b|) * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hr) hμ
    _ = 3 * ε * (μ * (|a| * r)) + ε * (μ * (|b| * r)) := by ring
    _ ≤ 3 * ε * (4 * E) + ε * (4 * E) :=
        add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) (mul_le_mul_of_nonneg_left hb hε)
    _ = 16 * (ε * E) := by ring

/-- The stretching difference in one component with the weight value `r`, from the bounds of
`abs_stretch_sub_component_le` and `μ |Gⱼ| r ≤ 4 E` for `j = i` and, for `i ≠ 0`, the other
index `j ≠ 0`. -/
theorem scale_mul_abs_stretch_sub_component_le {c : ℝ} {φ ψ : ℝ^2 → ℝ} {G : PerturbationState}
    {x : ℝ^2} {ε μ E r : ℝ}
    (hstr : |(rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).omega x| ≤
        ε * |G.omega x| ∧
      |(rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).eta x| ≤
        3 * ε * |G.eta x| + ε * |G.xi x| ∧
      |(rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).xi x| ≤
        3 * ε * |G.xi x| + ε * |G.eta x|)
    (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (hr : 0 ≤ r) (i : Fin 3)
    (hG : ∀ j, j = i ∨ i ≠ 0 ∧ j ≠ 0 → μ * (|G.component j x| * r) ≤ 4 * E) :
    μ * (|(rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G).component i
      x| * r) ≤ 16 * (ε * E) := by
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · have h0 := hG 0 (Or.inl rfl)
    refine scale_mul_abs_le_of_le_add (a := G.omega x) (b := G.omega x) ?_ hμ hr hε h0 h0
    have := mul_nonneg hε (abs_nonneg (G.omega x))
    rw [PerturbationState.component_zero]
    linarith [hstr.1]
  · exact scale_mul_abs_le_of_le_add hstr.2.1 hμ hr hε (hG 1 (Or.inl rfl))
      (hG 2 (Or.inr ⟨by decide, by decide⟩))
  · exact scale_mul_abs_le_of_le_add hstr.2.2 hμ hr hε (hG 2 (Or.inl rfl))
      (hG 1 (Or.inr ⟨by decide, by decide⟩))

/-- The triangle inequality for `F = F^B + r (c₁ + c₂ + c₃ + c₄ + c₅ + c₆ - c₇) + w d` with the
pieces bounded in the weight value `r` and `E ≤ 1/100`. -/
private theorem scale_mul_abs_le_of_pieces {F FB r c₁ c₂ c₃ c₄ c₅ c₆ c₇ w d μ ε E H m : ℝ}
    (hF : F = FB + r * (c₁ + c₂ + c₃ + c₄ + c₅ + c₆ - c₇) + w * d) (hr : 0 ≤ r) (hμ : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hε : 0 ≤ ε) (hE : E ≤ 1 / 100) (hFB : μ * |FB| ≤ H) (h₁ : |c₁| * r ≤ ε)
    (h₂ : |c₂| * r ≤ ε) (h₃ : |c₃| ≤ 3 * ε * |w|) (h₄ : |c₄| * r ≤ ε)
    (h₅ : μ * (|c₅| * r) ≤ 16 * (ε * E)) (h₆ : |c₆| * r ≤ ε) (h₇ : |c₇| * r ≤ m)
    (hw : μ * (|w| * r) ≤ E) (hd : |d| ≤ 12 * ε * r) : μ * |F| ≤ H + (7 * ε + m) := by
  have hX : |c₁ + c₂ + c₃ + c₄ + c₅ + c₆ - c₇| ≤
      |c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + |c₇| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄,
      le_abs_self c₅, le_abs_self c₆, le_abs_self c₇, neg_abs_le c₁, neg_abs_le c₂,
      neg_abs_le c₃, neg_abs_le c₄, neg_abs_le c₅, neg_abs_le c₆, neg_abs_le c₇]
  have hFle : |F| ≤ |FB| + r * (|c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + |c₇|) + |w| * |d| := by
    rw [hF]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hX hr)) le_rfl
  have hsmall : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → μ * a ≤ b := fun ha hab ↦
    (mul_le_of_le_one_left ha hμ1).trans hab
  have k₁ := hsmall (mul_nonneg (abs_nonneg _) hr) h₁
  have k₂ := hsmall (mul_nonneg (abs_nonneg _) hr) h₂
  have k₄ := hsmall (mul_nonneg (abs_nonneg _) hr) h₄
  have k₆ := hsmall (mul_nonneg (abs_nonneg _) hr) h₆
  have k₇ := hsmall (mul_nonneg (abs_nonneg _) hr) h₇
  have k₃ : μ * (|c₃| * r) ≤ 3 * ε * E :=
    calc μ * (|c₃| * r) ≤ μ * (3 * ε * |w| * r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ hr) hμ
      _ = 3 * ε * (μ * (|w| * r)) := by ring
      _ ≤ 3 * ε * E := mul_le_mul_of_nonneg_left hw (by linarith)
  have kd : μ * (|w| * |d|) ≤ 12 * ε * E :=
    calc μ * (|w| * |d|) ≤ μ * (|w| * (12 * ε * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hμ
      _ = 12 * ε * (μ * (|w| * r)) := by ring
      _ ≤ 12 * ε * E := mul_le_mul_of_nonneg_left hw (by linarith)
  have hεE : ε * E ≤ ε * (1 / 100) := mul_le_mul_of_nonneg_left hE hε
  have hμF := mul_le_mul_of_nonneg_left hFle hμ
  nlinarith

/-- The triangle inequality for the `η` forcing beyond `|x| = ν/2`:
`F = F^B + r (c₁ + c₂ + c₃ + c₄ + c₆ - c₇) + r a w - r (b₁ + b₂) ξ + w d`. -/
private theorem scale_mul_abs_le_of_pieces_xi
    {F FB r c₁ c₂ c₃ c₄ c₆ c₇ a w ξ b₁ b₂ d μ ε E H m : ℝ}
    (hF : F = FB + r * (c₁ + c₂ + c₃ + c₄ + c₆ - c₇) + r * (a * w) - r * ((b₁ + b₂) * ξ) +
      w * d)
    (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hε : 0 ≤ ε) (hE : E ≤ 1 / 100)
    (hFB : μ * |FB| ≤ H) (h₁ : |c₁| * r ≤ ε) (h₂ : |c₂| * r ≤ ε) (h₃ : |c₃| ≤ 3 * ε * |w|)
    (h₄ : |c₄| * r ≤ ε) (h₆ : |c₆| * r ≤ ε) (h₇ : |c₇| * r ≤ m) (ha : |a| ≤ 3 * ε)
    (hξ₁ : r * |b₁| * |ξ| ≤ ε) (hξ₂ : r * |b₂| * |ξ| ≤ ε) (hw : μ * (|w| * r) ≤ E)
    (hd : |d| ≤ 12 * ε * r) : μ * |F| ≤ H + (7 * ε + m) := by
  have hX : |c₁ + c₂ + c₃ + c₄ + c₆ - c₇| ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₆| + |c₇| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄,
      le_abs_self c₆, le_abs_self c₇, neg_abs_le c₁, neg_abs_le c₂, neg_abs_le c₃,
      neg_abs_le c₄, neg_abs_le c₆, neg_abs_le c₇]
  have hb : |(b₁ + b₂) * ξ| ≤ |b₁| * |ξ| + |b₂| * |ξ| := by
    rw [abs_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
  have t₂ : |r * (c₁ + c₂ + c₃ + c₄ + c₆ - c₇)| ≤
      r * (|c₁| + |c₂| + |c₃| + |c₄| + |c₆| + |c₇|) := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hX hr
  have t₃ : |r * (a * w)| = r * (|a| * |w|) := by rw [abs_mul, abs_mul, abs_of_nonneg hr]
  have t₄ : |r * ((b₁ + b₂) * ξ)| ≤ r * (|b₁| * |ξ| + |b₂| * |ξ|) := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hb hr
  have t₅ : |w * d| = |w| * |d| := abs_mul _ _
  have hFle : |F| ≤ |FB| + r * (|c₁| + |c₂| + |c₃| + |c₄| + |c₆| + |c₇|) + r * (|a| * |w|) +
      r * (|b₁| * |ξ| + |b₂| * |ξ|) + |w| * |d| := by
    rw [hF, abs_le]
    constructor <;> linarith [le_abs_self FB, neg_abs_le FB,
      le_abs_self (r * (c₁ + c₂ + c₃ + c₄ + c₆ - c₇)),
      neg_abs_le (r * (c₁ + c₂ + c₃ + c₄ + c₆ - c₇)), le_abs_self (r * (a * w)),
      neg_abs_le (r * (a * w)), le_abs_self (r * ((b₁ + b₂) * ξ)),
      neg_abs_le (r * ((b₁ + b₂) * ξ)), le_abs_self (w * d), neg_abs_le (w * d)]
  have hsmall : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → μ * a ≤ b := fun ha hab ↦
    (mul_le_of_le_one_left ha hμ1).trans hab
  have k₁ := hsmall (mul_nonneg (abs_nonneg _) hr) h₁
  have k₂ := hsmall (mul_nonneg (abs_nonneg _) hr) h₂
  have k₄ := hsmall (mul_nonneg (abs_nonneg _) hr) h₄
  have k₆ := hsmall (mul_nonneg (abs_nonneg _) hr) h₆
  have k₇ := hsmall (mul_nonneg (abs_nonneg _) hr) h₇
  have kξ₁ := hsmall (mul_nonneg (mul_nonneg hr (abs_nonneg _)) (abs_nonneg _)) hξ₁
  have kξ₂ := hsmall (mul_nonneg (mul_nonneg hr (abs_nonneg _)) (abs_nonneg _)) hξ₂
  have k₃ : μ * (|c₃| * r) ≤ 3 * ε * E :=
    calc μ * (|c₃| * r) ≤ μ * (3 * ε * |w| * r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ hr) hμ
      _ = 3 * ε * (μ * (|w| * r)) := by ring
      _ ≤ 3 * ε * E := mul_le_mul_of_nonneg_left hw (by linarith)
  have kaw : μ * (r * (|a| * |w|)) ≤ 3 * ε * E :=
    calc μ * (r * (|a| * |w|)) = |a| * (μ * (|w| * r)) := by ring
      _ ≤ 3 * ε * E := mul_le_mul ha hw (mul_nonneg hμ (mul_nonneg (abs_nonneg _) hr))
          (by linarith)
  have kd : μ * (|w| * |d|) ≤ 12 * ε * E :=
    calc μ * (|w| * |d|) ≤ μ * (|w| * (12 * ε * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hμ
      _ = 12 * ε * (μ * (|w| * r)) := by ring
      _ ≤ 12 * ε * E := mul_le_mul_of_nonneg_left hw (by linarith)
  have hεE : ε * E ≤ ε * (1 / 100) := mul_le_mul_of_nonneg_left hE hε
  have hμF := mul_le_mul_of_nonneg_left hFle hμ
  nlinarith

/-! ### The comparison points of the active region -/

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν : ℝ}

/-- On the horizon of a supported history, `|x| ≤ 2 S(t)` gives `c x₁ < 1`. -/
theorem IsSupportedHistory.scale_mul_lt_one {ν₂ δ : ℝ} (hS : S.IsSupportedHistory P D χ ν ν₂ δ)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hxS : ‖x‖ ≤ 2 * S.support t) :
    S.scale t * x 1 < 1 := by
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have hc : 0 < S.scale t := hA.solution.scale_pos t (Icc_subset_lifeSpan hT₀ ht)
  have hR := hS.norm_lt_cutoffRadius ht hxS
  have hpos : (0 : ℝ) < 4 ^ 4 * S.scale t := by positivity
  have h2 : ‖x‖ * (4 ^ 4 * S.scale t) < 1 := by
    have e := mul_lt_mul_of_pos_right hR hpos
    rwa [cutoffRadius, inv_mul_cancel₀ hpos.ne'] at e
  have h1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1)
  have h3 : S.scale t * x 1 ≤ S.scale t * ‖x‖ := mul_le_mul_of_nonneg_left h1 hc.le
  nlinarith [mul_nonneg hc.le (norm_nonneg x)]

/-- **The comparison points of the active region**: at a time of `[0, T₀]` of a bootstrap history
at which the premise of the inner estimate holds, every point of the quadrant with `|x| ≤ 2 S(t)`
is a comparison point for a half-plane stream `ψ` of the perturbation vorticity; the time is a
time of both kinds of comparisons, `E_{4,m} ≤ E_*`, and `|x| < R₄`. -/
theorem IsBootstrapHistory.exists_isComparisonPoint {ν₂ δ : ℝ}
    (hS : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B) (hν : 0 < ν)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (hp : S.IsInnerPremise P B χ ν t) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxS : ‖x‖ ≤ 2 * S.support t) :
    ∃ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ ∧
      S.IsComparisonPoint P D χ ν ψ t x ∧ S.IsBootstrapTime P D χ ν B ν₂ δ t ∧
      S.IsComparisonTime P D χ ν ν₂ δ t ∧
      modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤
        ENNReal.ofReal energyThreshold ∧
      ‖x‖ < cutoffRadius (S.scale t) 4 := by
  have hE := hp.energy_le ht
  have hs := hS.toIsSupportedHistory
  obtain ⟨-, -, ψ, hψ⟩ := hs.exists_isHalfPlaneStream hP C hν ht hE
  exact ⟨ψ, hψ, hs.isComparisonPoint hP C hν ht (hE.trans_lt ENNReal.ofReal_lt_top).ne hψ hx.2
    (hs.scale_mul_lt_one ht hxS).ne, ⟨hS, ht, hp.1, hp.2⟩, ⟨hS, ht, hE⟩, hE,
    hs.norm_lt_cutoffRadius ht hxS⟩

variable {ψ : ℝ^2 → ℝ} {t : ℝ} {x : ℝ^2}

/-- The jets and the near-origin defect of the split `W₁ + Ŵ₂` at a comparison point. -/
theorem IsComparisonPoint.jetDefect_add (h : S.IsComparisonPoint P D χ ν ψ t x) (j : Fin 3) :
    P.jetDefect D.approx (S.remainder t + S.finiteRankPart P D χ ν t)
        (S.finiteRankPart P D χ ν t) ψ j = 0 ∧
      (S.remainder t + S.finiteRankPart P D χ ν t).originJet j =
        (S.finiteRankPart P D χ ν t).originJet j := by
  rw [← h.split]
  exact ⟨congrFun h.jetDefect j, congrFun h.originJet j⟩

/-- The components of the comparison forcing. -/
theorem comparisonForcing_component (j : Fin 3) :
    (S.comparisonForcing P D χ ν ψ t).component j x =
      (jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) -
          P.residual)).component j x +
        (jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
            (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
            (S.finiteRankPart P D χ ν t) -
          P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component j x +
        (rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component j x +
        (eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
            (S.remainderStream t) (S.remainder t) -
          planarCoupling P (S.remainder t) (fun y ↦ ψ y - S.modeStream t y)).component j x +
        (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
          stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component j x +
        (velocityTermDifference (S.scale t) (S.stream t) ψ
          (S.finiteRankPart P D χ ν t)).component j x -
        (∑ i, (D.approx.functional i
            (mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t)) -
          D.approx.functional i (S.remainder t).omega) • P.modeRange D.approx i).component j x := by
  simp only [comparisonForcing, PerturbationState.add_component,
    PerturbationState.sub_component, Pi.add_apply, Pi.sub_apply]

/-- **The rate, stretching and transport pieces at a comparison point**: with the profile and
perturbation velocities, the vorticity rate and the strain `ε`-close at the point,
`|rateDifferenceᵢ| ≤ 3 ε |W₁ᵢ|`, the stretching difference has the bounds of
`abs_stretch_sub_component_le`, the coefficient of `η₁` in its `η` component is at most `3 ε`, and
`|Dρ(Δv)| ≤ 12 ε ρ` for the weights `ρ`. -/
theorem IsComparisonPoint.abs_pieces_le (hP : P.Spec) (h : S.IsComparisonPoint P D χ ν ψ t x)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) (hx : x ∈ quadrant) {ε : ℝ}
    (hPV : IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity ε x)
    (hPR : |profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate| ≤ ε)
    (hUV : IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
      ε x)
    (hst : |rescaledStrain (S.scale t) (S.stream t) -
      strainAtOrigin (S.perturbation P χ ν t).omega| ≤ ε) :
    (∀ i, |(rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component i x| ≤
      3 * ε * |(S.remainder t).component i x|) ∧
    (|(rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
          stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).omega x| ≤
        ε * |(S.remainder t).omega x| ∧
      |(rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
          stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).eta x| ≤
        3 * ε * |(S.remainder t).eta x| + ε * |(S.remainder t).xi x| ∧
      |(rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
          stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).xi x| ≤
        3 * ε * |(S.remainder t).xi x| + ε * |(S.remainder t).eta x|) ∧
    |2 * (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) -
        ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 0) x -
          streamVelocity ψ .ux x)| ≤ 3 * ε ∧
    ∀ ρ : SupWeight,
      |fderiv ℝ ρ.weight x (S.velocityDifference P ψ t x)| ≤ 12 * ε * ρ.weight x := by
  have hsv := streamVelocity_eq_partialDeriv hψ.contDiffOn hx.2
  have hvd := hP.velocityDeriv_eq_partialDeriv hx.2 0 0
  -- the strain of the planar velocity of `ψ` is the strain functional of the perturbation
  have hs : |rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ| ≤ ε := by
    rw [h.perturbationStrain]; exact hst
  -- the four first derivatives of the 3D velocity of the perturbation against those of `∇^⊥ψ`
  have h00 : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 0) x -
      streamVelocity ψ .ux x| ≤ ε := by
    rw [hsv.1]; exact hUV.partialDeriv 0 0
  have h01 : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x -
      streamVelocity ψ .vx x| ≤ ε := by
    rw [hsv.2.1]; exact hUV.partialDeriv 0 1
  have h10 : |(∂[(1 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 0) x -
      streamVelocity ψ .uy x| ≤ ε := by
    rw [hsv.2.2.1]; exact hUV.partialDeriv 1 0
  have h11 : |(∂[(1 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x +
      streamVelocity ψ .ux x| ≤ ε := by
    have e := hUV.partialDeriv 1 1
    rwa [← hsv.2.2.2, sub_neg_eq_add] at e
  -- the diagonal derivatives of the 3D profile velocity against `ū_x` and `v̄_y = -ū_x`
  have hr₁ : |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 0) x -
      P.velocityDeriv 0 0 x| ≤ ε := by
    rw [hvd.1]; exact hPV.partialDeriv 0 0
  have hr₂ : |(∂[(1 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 1) x +
      P.velocityDeriv 0 0 x| ≤ ε := by
    have e := hPV.partialDeriv 1 1
    rwa [hvd.2, sub_neg_eq_add] at e
  refine ⟨fun i ↦ abs_rateDifference_component_le _ hPR hr₁ hr₂ i,
    abs_stretch_sub_component_le _ hs h00 h01 h10 h11, ?_, fun ρ ↦ ?_⟩
  · have e := abs_sub (2 * (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ))
      ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 0) x -
        streamVelocity ψ .ux x)
    rw [abs_mul, abs_two] at e
    linarith
  -- the velocity difference is the sum of the profile and the perturbation differences
  · have hv : ∀ k : Fin 2, |S.velocityDifference P ψ t x k| ≤ 2 * ε * x k := by
      intro k
      have hk : ∀ {u w : ℝ^2 → ℝ^2}, IsVelocityClose u w ε x → |u x k - w x k| ≤ ε * x k := by
        intro u w hc
        fin_cases k
        · exact hc.horizontal
        · exact hc.vertical
      have e := abs_add_le (rescaledVelocity (S.scale t) (S.profileStream t) x k - P.velocity x k)
        (rescaledVelocity (S.scale t) (S.stream t) x k - planarStreamVelocity ψ x k)
      simp only [SplitHistory.velocityDifference, PiLp.add_apply, PiLp.sub_apply]
      linarith [hk hPV, hk hUV]
    have e := abs_fderiv_weight_le ρ hx (hv 0) (hv 1)
    linarith

end SplitHistory

/-! ### The active bounds -/

/-- The error constant `K (M + n K + 7)` of the active bounds, with the common bound `M` of the
budgets and the rank `n` of the velocity approximation. -/
def onePointError (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) (K : ℝ) : ℝ :=
  K * (P.budgetBound D B + D.approx.rank * K + 7)

/-- An active bound with error `e` is one with any larger error. -/
theorem SplitHistory.IsActiveBound.mono {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {χ : ℝ → ℝ} {ν : ℝ} {ρ : ℝ^2 → ℝ} {i : Fin 3} {μ : ℝ} {H : ℝ^2 → ℝ → ℝ}
    {Ω : Set (ℝ^2)} {e e' : ℝ} (h : S.IsActiveBound P D B χ ν ρ i μ H Ω e) (he : e ≤ e') :
    S.IsActiveBound P D B χ ν ρ i μ H Ω e' := fun t ht hp x hx hxS ↦
  (h t ht hp x hx hxS).trans (by linarith)

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ K ν₁ γ : ℝ}

/-- **The active bounds of the decaying-weight components**, Part I, Sections 6.4.4-6.4.9: with
the comparisons `InnerComparisons` and `OnePointComparisons` (constant `K`, threshold `ν₁`), for
`ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every bootstrap history, the component `W₁ᵢ φᵢ` has its active bound
with the error `K (M + n K + 7) (δ + ν^{-γ})`. At each point of the active region the Euler
forcing is the Boussinesq forcing at the state of the split plus the comparisons
(`IsComparisonPoint.weightedForcing_eq`); the Boussinesq forcing is within the budget relaxed by
`1 + K σ`, at `W₁` inside `|x| = ν/2` and at `(ω₁, η₁, 0)` beyond, where the coupling of `η` to
`ξ₁` is bounded by `farXi` and `farXiProfile`. -/
theorem InnerComparisons.isActiveBound_decay (IC : InnerComparisons P D B χ ν₂ K ν₁ γ)
    (OC : OnePointComparisons P D B χ ν₂ K ν₁ γ) (hP : P.Spec) (C : Certificates P D B)
    (hK : 0 ≤ K) (hν₁ : 0 < ν₁) {ν : ℝ} (hν : ν₁ ≤ ν) {δ : ℝ} (hδ : δ ≤ ν₁⁻¹)
    {S : SplitHistory} (hS : S.IsBootstrapHistory P D χ ν ν₂ δ) (i : Fin 3) :
    S.IsActiveBound P D B χ ν (decayWeight i) i 1 (P.componentBudget D B (.decay i))
      (innerDomain ν (.decay i)) (onePointError P D B K * (δ + ν ^ (-γ))) := by
  intro t ht hp x hx hxS
  obtain ⟨hxq, hx2⟩ := hx
  have hν0 : 0 < ν := hν₁.trans_le hν
  obtain ⟨ψ, hψ, hcp, hBT, hCT, hE, hxR⟩ := hS.exists_isComparisonPoint hP C hν0 ht hp hxq hxS
  have hε : 0 ≤ K * (δ + ν ^ (-γ)) := mul_nonneg hK
    (add_nonneg hS.toIsSupportedHistory.delta_pos.le (Real.rpow_nonneg hν0.le _))
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE1 : (energyThreshold : ℝ) ≤ 1 / 100 := by norm_num [energyThreshold]
  have hPV := IC.profileVelocity ν hν δ hδ S t hCT
  obtain ⟨hrate, hstr, hA, hdv⟩ := hcp.abs_pieces_le hP hψ hxq (hPV.1 x hxq hxR) hPV.2
    (IC.perturbationVelocity ν hν δ hδ S t hBT ψ hψ x hxq hxR) (IC.strain ν hν δ hδ S t hBT)
  have hφ := decayWeight_pos i hxq
  have hw := (componentWeight_eq hx2).1
  have h₁ := (IC.residual ν hν δ hδ S t hCT i).decay x hxq
  have h₂ := (IC.finiteRank ν hν δ hδ S t hBT i).decay x hxq
  have h₄ := (IC.coupling ν hν δ hδ S t hCT _ hcp.remainderStream i).decay x hxq
  rw [hw] at h₁ h₂ h₄
  have h₆ := (OC.finiteRankVelocity ν hν δ hδ S t hBT ψ hψ i x ⟨hxq, hx2⟩ hxS).1
  have h₇ := abs_modeRange_sum_mul_le (j := i) hφ.le
    (fun k ↦ IC.linearModes ν hν δ hδ S t hCT k) fun k ↦ (OC.modeRange k i x hxq).1
  have hd : |fderiv ℝ (decayWeight i) x (S.velocityDifference P ψ t x)| ≤
      12 * (K * (δ + ν ^ (-γ))) * decayWeight i x := hdv (.decay i)
  have hFE := hcp.weightedForcing_eq hP hφ.ne' i
  rw [SplitHistory.comparisonForcing_component, hcp.split] at hFE
  have hcpl := fun j hj ↦ abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hxq j hj
  have hω : energy₃ ⟨(S.remainder t).omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold :=
    (energy₃_vorticity_le_modifiedEnergy₄ ν _ _).trans hE
  have ha := P.abs_modifiedStrain_le_of_scalarEnergy hcp.perturbationStrain
    (hP.streamStrain_poissonErrorStream.trans hP.poissonStrain_eq.symm)
    ((scalarEnergy_le_modifiedEnergy₄ ν _ _).trans hE) hE0
  have hB := OC.planarTables ν hν δ hδ S t hBT ψ hψ x hxq hxS
  have hs1 : 1 ≤ 1 + K * (δ + ν ^ (-γ)) := le_add_of_nonneg_right hε
  have hdiff₁ : ∀ j, DifferentiableWithinAt ℝ ((S.remainder t).component j) {y | 0 ≤ y 1} x :=
    fun j ↦ (hcp.differentiable₁ j).differentiableWithinAt
  have hdiff₂ : ∀ j, DifferentiableWithinAt ℝ ((S.finiteRankPart P D χ ν t).component j)
      {y | 0 ≤ y 1} x := fun j ↦ (hcp.differentiable₂ j).differentiableWithinAt
  have hwi : 1 * (|(S.remainder t).component i x| * decayWeight i x) ≤ energyThreshold := by
    rw [one_mul]; exact (hcpl i hx2).1
  have key : 1 * |S.weightedForcing P D χ ν (decayWeight i) i x t| ≤
      P.componentBudget D (B.scaleNonlinear (1 + K * (δ + ν ^ (-γ)))) (.decay i) x t +
        (7 * (K * (δ + ν ^ (-γ))) + D.approx.rank * (K * (δ + ν ^ (-γ))) * K) := by
    by_cases hin : ‖x‖ < ν / 2
    · -- inside `|x| = ν/2`: the Boussinesq estimate at the state of the split
      have hd' : ∀ j, |(S.remainder t).component j x| * decayWeight j x ≤ energyThreshold :=
        fun j ↦ (hcpl j fun _ ↦ hin).1
      have hFB := C.abs_weightedForcing_decayWeight_le_relaxed hs1 hxq hdiff₁ hdiff₂
        (hcp.jetDefect_add i).1 (hcp.jetDefect_add i).2 hcp.remainderOdd hcp.remainderStream hω
        ha hB hd' t
      have h₅ := scale_mul_abs_stretch_sub_component_le (μ := 1) (E := energyThreshold)
        (r := decayWeight i x) hstr zero_le_one hε hφ.le i fun j hj ↦ by
          rw [one_mul]
          rcases hj with hji | ⟨hi, hj⟩
          · rw [hji]; linarith [hd' i]
          · calc |(S.remainder t).component j x| * decayWeight i x
                ≤ |(S.remainder t).component j x| * (4 * decayWeight j x) :=
                  mul_le_mul_of_nonneg_left (decayWeight_le_four_mul hi hj hxq) (abs_nonneg _)
              _ = 4 * (|(S.remainder t).component j x| * decayWeight j x) := by ring
              _ ≤ 4 * energyThreshold := by linarith [hd' j]
      exact scale_mul_abs_le_of_pieces (hFE.trans (by ring)) hφ.le zero_le_one le_rfl hε hE1
        ((one_mul _).le.trans hFB) h₁ h₂ (hrate i) h₄ h₅ h₆ h₇ hwi hd
    · -- beyond `|x| = ν/2`: the Boussinesq estimate at `(ω₁, η₁, 0)`
      have hi2 : i ≠ 2 := fun h ↦ hin (hx2 h)
      have hd' : ∀ j, |(S.remainder t).withoutXi.component j x| * decayWeight j x ≤
          energyThreshold := by
        intro j
        rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
        · exact (hcpl 0 fun h ↦ absurd h (by decide)).1
        · exact (hcpl 1 fun h ↦ absurd h (by decide)).1
        · simp [PerturbationState.withoutXi, hE0]
      have hFB := C.abs_weightedForcing_decayWeight_le_relaxed (G := (S.remainder t).withoutXi)
        hs1 hxq (PerturbationState.differentiableWithinAt_withoutXi hdiff₁) hdiff₂
        ((P.jetDefect_withoutXi_add D.approx _ _ ψ hi2).trans (hcp.jetDefect_add i).1)
        (((S.remainder t).originJet_withoutXi_add _ hi2).trans (hcp.jetDefect_add i).2)
        hcp.remainderOdd hcp.remainderStream hω ha hB hd' t
      have hxi := hP.weightedForcing_eq_xi_zero D.approx (W₁ := S.remainder t)
        (W₂ := S.finiteRankPart P D χ ν t) (R := residualOperator P D (S.coefficient P D χ ν) t)
        (ψ₁ := fun y ↦ ψ y - S.modeStream t y) (ψ := ψ) (ρ := decayWeight i) hxq.2 hdiff₁
        hdiff₂
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
      · -- the vorticity: its forcing does not involve `ξ₁`
        rw [hxi.1] at hFE
        have h₅ := scale_mul_abs_stretch_sub_component_le (μ := 1) (E := energyThreshold)
          (r := decayWeight 0 x) hstr zero_le_one hε hφ.le 0 fun j hj ↦ by
            rcases hj with hj0 | ⟨hi, -⟩
            · rw [hj0, one_mul]; linarith [(hcpl 0 fun h ↦ absurd h (by decide)).1]
            · exact absurd rfl hi
        exact scale_mul_abs_le_of_pieces (hFE.trans (by ring)) hφ.le zero_le_one le_rfl hε hE1
          ((one_mul _).le.trans hFB) h₁ h₂ (hrate 0) h₄ h₅ h₆ h₇ hwi hd
      · -- `η`: the coupling to `ξ₁` through the Euler velocity
        rw [hxi.2] at hFE
        have e5 : (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
            stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component 1 x = _ :=
          stretch_sub_eta_eq (S.scale t) (S.stream t) ψ (S.remainder t)
        rw [e5] at hFE
        have hν2 : ν / 2 ≤ ‖x‖ := le_of_not_gt hin
        have hξ₁ := OC.farXiProfile ν hν δ hδ S t hBT x hxq hν2 hxS (decayWeight 1)
          (Set.mem_insert _ _)
        have hξ₂ : decayWeight 1 x *
            |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| *
            |(S.remainder t).xi x| ≤ K * (δ + ν ^ (-γ)) := by
          refine le_trans ?_ (IC.farXi ν hν δ hδ S t hBT x hxq hν2 (decayWeight 1)
            (Set.mem_insert _ _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
            hφ.le) (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
            (mul_nonneg hφ.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        exact scale_mul_abs_le_of_pieces_xi
          (hFE.trans (by simp only [PerturbationState.component_one]; ring)) hφ.le zero_le_one
          le_rfl hε hE1 ((one_mul _).le.trans hFB) h₁ h₂ (hrate 1) h₄ h₆ h₇ hA hξ₁ hξ₂ hwi hd
      · exact absurd rfl hi2
  refine (C.le_componentBudget_add_of_le_scaleNonlinear hP (.decay i) hxq t hs1 key).trans
    (le_of_eq ?_)
  simp only [onePointError]
  ring

/-- **The active bounds of the growing-weight components**, Part I, Sections 6.4.4-6.4.9: as
`InnerComparisons.isActiveBound_decay` for `μ_{g,i} W₁ᵢ φ_{g,i}`. -/
theorem InnerComparisons.isActiveBound_grow (IC : InnerComparisons P D B χ ν₂ K ν₁ γ)
    (OC : OnePointComparisons P D B χ ν₂ K ν₁ γ) (hP : P.Spec) (C : Certificates P D B)
    (hK : 0 ≤ K) (hν₁ : 0 < ν₁) {ν : ℝ} (hν : ν₁ ≤ ν) {δ : ℝ} (hδ : δ ≤ ν₁⁻¹)
    {S : SplitHistory} (hS : S.IsBootstrapHistory P D χ ν ν₂ δ) (i : Fin 3) :
    S.IsActiveBound P D B χ ν (growWeight i) i (growScale i) (P.componentBudget D B (.grow i))
      (innerDomain ν (.grow i)) (onePointError P D B K * (δ + ν ^ (-γ))) := by
  intro t ht hp x hx hxS
  obtain ⟨hxq, hx2⟩ := hx
  have hν0 : 0 < ν := hν₁.trans_le hν
  obtain ⟨ψ, hψ, hcp, hBT, hCT, hE, hxR⟩ := hS.exists_isComparisonPoint hP C hν0 ht hp hxq hxS
  have hε : 0 ≤ K * (δ + ν ^ (-γ)) := mul_nonneg hK
    (add_nonneg hS.toIsSupportedHistory.delta_pos.le (Real.rpow_nonneg hν0.le _))
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE1 : (energyThreshold : ℝ) ≤ 1 / 100 := by norm_num [energyThreshold]
  have hμ0 : (0 : ℝ) ≤ growScale i := (growScale_pos i).le
  have hμ1 : (growScale i : ℝ) ≤ 1 := by
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      norm_num [growScale]
  have hPV := IC.profileVelocity ν hν δ hδ S t hCT
  obtain ⟨hrate, hstr, hA, hdv⟩ := hcp.abs_pieces_le hP hψ hxq (hPV.1 x hxq hxR) hPV.2
    (IC.perturbationVelocity ν hν δ hδ S t hBT ψ hψ x hxq hxR) (IC.strain ν hν δ hδ S t hBT)
  have hφ := growWeight_pos i hxq
  have hw := (componentWeight_eq hx2).2
  have h₁ := (IC.residual ν hν δ hδ S t hCT i).grow x hxq
  have h₂ := (IC.finiteRank ν hν δ hδ S t hBT i).grow x hxq
  have h₄ := (IC.coupling ν hν δ hδ S t hCT _ hcp.remainderStream i).grow x hxq
  rw [hw] at h₁ h₂ h₄
  have h₆ := (OC.finiteRankVelocity ν hν δ hδ S t hBT ψ hψ i x ⟨hxq, hx2⟩ hxS).2
  have h₇ := abs_modeRange_sum_mul_le (j := i) hφ.le
    (fun k ↦ IC.linearModes ν hν δ hδ S t hCT k) fun k ↦ (OC.modeRange k i x hxq).2.1
  have hd : |fderiv ℝ (growWeight i) x (S.velocityDifference P ψ t x)| ≤
      12 * (K * (δ + ν ^ (-γ))) * growWeight i x := hdv (.grow i)
  have hFE := hcp.weightedForcing_eq hP hφ.ne' i
  rw [SplitHistory.comparisonForcing_component, hcp.split] at hFE
  have hcpl := fun j hj ↦ abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hxq j hj
  have hω : energy₃ ⟨(S.remainder t).omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold :=
    (energy₃_vorticity_le_modifiedEnergy₄ ν _ _).trans hE
  have ha := P.abs_modifiedStrain_le_of_scalarEnergy hcp.perturbationStrain
    (hP.streamStrain_poissonErrorStream.trans hP.poissonStrain_eq.symm)
    ((scalarEnergy_le_modifiedEnergy₄ ν _ _).trans hE) hE0
  have hB := OC.planarTables ν hν δ hδ S t hBT ψ hψ x hxq hxS
  have hs1 : 1 ≤ 1 + K * (δ + ν ^ (-γ)) := le_add_of_nonneg_right hε
  have hdiff₁ : ∀ j, DifferentiableWithinAt ℝ ((S.remainder t).component j) {y | 0 ≤ y 1} x :=
    fun j ↦ (hcp.differentiable₁ j).differentiableWithinAt
  have hdiff₂ : ∀ j, DifferentiableWithinAt ℝ ((S.finiteRankPart P D χ ν t).component j)
      {y | 0 ≤ y 1} x := fun j ↦ (hcp.differentiable₂ j).differentiableWithinAt
  have hwi : growScale i * (|(S.remainder t).component i x| * growWeight i x) ≤
      energyThreshold := (hcpl i hx2).2
  have key : growScale i * |S.weightedForcing P D χ ν (growWeight i) i x t| ≤
      P.componentBudget D (B.scaleNonlinear (1 + K * (δ + ν ^ (-γ)))) (.grow i) x t +
        (7 * (K * (δ + ν ^ (-γ))) + D.approx.rank * (K * (δ + ν ^ (-γ))) * K) := by
    by_cases hin : ‖x‖ < ν / 2
    · -- inside `|x| = ν/2`: the Boussinesq estimate at the state of the split
      have hd' : ∀ j, |(S.remainder t).component j x| * decayWeight j x ≤ energyThreshold :=
        fun j ↦ (hcpl j fun _ ↦ hin).1
      have hg' : ∀ j, growScale j * (|(S.remainder t).component j x| * growWeight j x) ≤
          energyThreshold := fun j ↦ (hcpl j fun _ ↦ hin).2
      have hFB := C.growScale_mul_abs_weightedForcing_le_relaxed hs1 hxq hdiff₁ hdiff₂
        (hcp.jetDefect_add i).1 (hcp.jetDefect_add i).2 hcp.remainderOdd hcp.remainderStream hω
        ha hB hd' hg' t
      have h₅ := scale_mul_abs_stretch_sub_component_le (E := energyThreshold)
        (r := growWeight i x) hstr hμ0 hε hφ.le i fun j hj ↦ by
          rcases hj with hji | ⟨hi, hj⟩
          · rw [hji]; linarith [hg' i]
          · calc growScale i * (|(S.remainder t).component j x| * growWeight i x)
                = |(S.remainder t).component j x| * (growScale i * growWeight i x) := by ring
              _ ≤ |(S.remainder t).component j x| * (4 * (growScale j * growWeight j x)) :=
                  mul_le_mul_of_nonneg_left (growScale_mul_growWeight_le_four_mul hi hj hxq)
                    (abs_nonneg _)
              _ = 4 * (growScale j * (|(S.remainder t).component j x| * growWeight j x)) := by
                  ring
              _ ≤ 4 * energyThreshold := by linarith [hg' j]
      exact scale_mul_abs_le_of_pieces (hFE.trans (by ring)) hφ.le hμ0 hμ1 hε hE1 hFB h₁ h₂
        (hrate i) h₄ h₅ h₆ h₇ hwi hd
    · -- beyond `|x| = ν/2`: the Boussinesq estimate at `(ω₁, η₁, 0)`
      have hi2 : i ≠ 2 := fun h ↦ hin (hx2 h)
      have hd' : ∀ j, |(S.remainder t).withoutXi.component j x| * decayWeight j x ≤
          energyThreshold := by
        intro j
        rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
        · exact (hcpl 0 fun h ↦ absurd h (by decide)).1
        · exact (hcpl 1 fun h ↦ absurd h (by decide)).1
        · simp [PerturbationState.withoutXi, hE0]
      have hg' : ∀ j, growScale j * (|(S.remainder t).withoutXi.component j x| *
          growWeight j x) ≤ energyThreshold := by
        intro j
        rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
        · exact (hcpl 0 fun h ↦ absurd h (by decide)).2
        · exact (hcpl 1 fun h ↦ absurd h (by decide)).2
        · simp [PerturbationState.withoutXi, hE0]
      have hFB := C.growScale_mul_abs_weightedForcing_le_relaxed
        (G := (S.remainder t).withoutXi)
        hs1 hxq (PerturbationState.differentiableWithinAt_withoutXi hdiff₁) hdiff₂
        ((P.jetDefect_withoutXi_add D.approx _ _ ψ hi2).trans (hcp.jetDefect_add i).1)
        (((S.remainder t).originJet_withoutXi_add _ hi2).trans (hcp.jetDefect_add i).2)
        hcp.remainderOdd hcp.remainderStream hω ha hB hd' hg' t
      have hxi := hP.weightedForcing_eq_xi_zero D.approx (W₁ := S.remainder t)
        (W₂ := S.finiteRankPart P D χ ν t) (R := residualOperator P D (S.coefficient P D χ ν) t)
        (ψ₁ := fun y ↦ ψ y - S.modeStream t y) (ψ := ψ) (ρ := growWeight i) hxq.2 hdiff₁
        hdiff₂
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
      · -- the vorticity: its forcing does not involve `ξ₁`
        rw [hxi.1] at hFE
        have h₅ := scale_mul_abs_stretch_sub_component_le (E := energyThreshold)
          (r := growWeight 0 x) hstr hμ0 hε hφ.le 0 fun j hj ↦ by
            rcases hj with hj0 | ⟨hi, -⟩
            · rw [hj0]; linarith [(hcpl 0 fun h ↦ absurd h (by decide)).2]
            · exact absurd rfl hi
        exact scale_mul_abs_le_of_pieces (hFE.trans (by ring)) hφ.le hμ0 hμ1 hε hE1 hFB h₁ h₂
          (hrate 0) h₄ h₅ h₆ h₇ hwi hd
      · -- `η`: the coupling to `ξ₁` through the Euler velocity
        rw [hxi.2] at hFE
        have e5 : (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
            stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component 1 x = _ :=
          stretch_sub_eta_eq (S.scale t) (S.stream t) ψ (S.remainder t)
        rw [e5] at hFE
        have hν2 : ν / 2 ≤ ‖x‖ := le_of_not_gt hin
        have hmem : growWeight 1 ∈ ({decayWeight 1, growWeight 1} : Set (ℝ^2 → ℝ)) :=
          Set.mem_insert_of_mem _ rfl
        have hξ₁ := OC.farXiProfile ν hν δ hδ S t hBT x hxq hν2 hxS (growWeight 1) hmem
        have hξ₂ : growWeight 1 x *
            |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| *
            |(S.remainder t).xi x| ≤ K * (δ + ν ^ (-γ)) := by
          refine le_trans ?_ (IC.farXi ν hν δ hδ S t hBT x hxq hν2 (growWeight 1) hmem)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
            hφ.le) (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
            (mul_nonneg hφ.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        exact scale_mul_abs_le_of_pieces_xi
          (hFE.trans (by simp only [PerturbationState.component_one]; ring)) hφ.le hμ0 hμ1 hε hE1
          hFB h₁ h₂ (hrate 1) h₄ h₆ h₇ hA hξ₁ hξ₂ hwi hd
      · exact absurd rfl hi2
  refine (C.le_componentBudget_add_of_le_scaleNonlinear hP (.grow i) hxq t hs1 key).trans
    (le_of_eq ?_)
  simp only [onePointError]
  ring

/-- **The active bound of the axis component**, Part I, Sections 6.4.4-6.4.9: as
`InnerComparisons.isActiveBound_decay` for `(√2/τ₁) ω₁ φ₄`, with the axis bounds of the
residual, finite-rank and coupling comparisons of `InnerComparisons` (`residualAxis_of_residual`,
`finiteRankAxis_of_finiteRank`, `couplingAxis_of_coupling`), the axis comparison
`finiteRankVelocityAxis` of `OnePointComparisons` and the Boussinesq estimate (D.5) at
`(ω₁, η₁, 0)`. -/
theorem InnerComparisons.isActiveBound_axis (IC : InnerComparisons P D B χ ν₂ K ν₁ γ)
    (OC : OnePointComparisons P D B χ ν₂ K ν₁ γ) (hP : P.Spec) (C : Certificates P D B)
    (hK : 0 ≤ K) (hν₁ : 0 < ν₁) {ν : ℝ} (hν : ν₁ ≤ ν) {δ : ℝ} (hδ : δ ≤ ν₁⁻¹)
    {S : SplitHistory} (hS : S.IsBootstrapHistory P D χ ν ν₂ δ) :
    S.IsActiveBound P D B χ ν axisWeight 0 (√2 / holderCoupling) (P.componentBudget D B .axis)
      (innerDomain ν .axis) (onePointError P D B K * (δ + ν ^ (-γ))) := by
  intro t ht hp x hxq hxS
  have hν0 : 0 < ν := hν₁.trans_le hν
  -- the point is a comparison point, for a half-plane stream `ψ` of the perturbation vorticity
  obtain ⟨ψ, hψ, hcp, hBT, hCT, hE, hxR⟩ := hS.exists_isComparisonPoint hP C hν0 ht hp hxq hxS
  have hε : 0 ≤ K * (δ + ν ^ (-γ)) := mul_nonneg hK
    (add_nonneg hS.toIsSupportedHistory.delta_pos.le (Real.rpow_nonneg hν0.le _))
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE1 : (energyThreshold : ℝ) ≤ 1 / 100 := by norm_num [energyThreshold]
  have hμ0 : (0 : ℝ) ≤ √2 / holderCoupling :=
    div_nonneg (Real.sqrt_nonneg _) (by norm_num [holderCoupling])
  have hμ1 : √2 / (holderCoupling : ℝ) ≤ 1 := by
    rw [div_le_one (by norm_num [holderCoupling])]
    have h : √2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    norm_num [holderCoupling]
    linarith
  -- the rate, stretching and transport pieces, from the velocity comparisons
  have hPV := IC.profileVelocity ν hν δ hδ S t hCT
  obtain ⟨hrate, hstr, -, hdv⟩ := hcp.abs_pieces_le hP hψ hxq (hPV.1 x hxq hxR) hPV.2
    (IC.perturbationVelocity ν hν δ hδ S t hBT ψ hψ x hxq hxR) (IC.strain ν hν δ hδ S t hBT)
  have hφ := axisWeight_pos hxq
  -- the residual, the operators on `Ŵ₂`, the couplings, the velocity terms on `Ŵ₂` and the
  -- linear modes in the axis weight
  have h₁ := residualAxis_of_residual IC.residual ν hν δ hδ S t hCT x hxq
  have h₂ := finiteRankAxis_of_finiteRank IC.finiteRank ν hν δ hδ S t hBT x hxq
  have h₄ := couplingAxis_of_coupling IC.coupling ν hν δ hδ S t hCT _ hcp.remainderStream x hxq
  have h₆ := OC.finiteRankVelocityAxis ν hν δ hδ S t hBT ψ hψ x hxq hxS
  have h₇ := abs_modeRange_sum_mul_le (j := 0) hφ.le
    (fun k ↦ IC.linearModes ν hν δ hδ S t hCT k) fun k ↦ (OC.modeRange k 0 x hxq).2.2
  have hd : |fderiv ℝ axisWeight x (S.velocityDifference P ψ t x)| ≤
      12 * (K * (δ + ν ^ (-γ))) * axisWeight x := hdv .axis
  -- the Euler forcing is the Boussinesq forcing plus the seven terms of the comparison forcing
  -- plus the transport of the weight by the velocity difference
  have hFE := hcp.weightedForcing_eq hP hφ.ne' 0
  rw [SplitHistory.comparisonForcing_component, hcp.split] at hFE
  -- what `E_{4,m} ≤ E_*` gives at the point: the weighted values of `W₁`, `E₃` and the strain
  have hcpl := fun j hj ↦ abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hxq j hj
  have hax := axisScale_mul_abs_omega_le_of_modifiedEnergy₄ hE0 hE hxq
  have hω : energy₃ ⟨(S.remainder t).omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold :=
    (energy₃_vorticity_le_modifiedEnergy₄ ν _ _).trans hE
  have ha := P.abs_modifiedStrain_le_of_scalarEnergy hcp.perturbationStrain
    (hP.streamStrain_poissonErrorStream.trans hP.poissonStrain_eq.symm)
    ((scalarEnergy_le_modifiedEnergy₄ ν _ _).trans hE) hE0
  have hB := OC.planarTables ν hν δ hδ S t hBT ψ hψ x hxq hxS
  have hs1 : 1 ≤ 1 + K * (δ + ν ^ (-γ)) := le_add_of_nonneg_right hε
  have hdiff₁ : ∀ j, DifferentiableWithinAt ℝ ((S.remainder t).component j) {y | 0 ≤ y 1} x :=
    fun j ↦ (hcp.differentiable₁ j).differentiableWithinAt
  have hdiff₂ : ∀ j, DifferentiableWithinAt ℝ ((S.finiteRankPart P D χ ν t).component j)
      {y | 0 ≤ y 1} x := fun j ↦ (hcp.differentiable₂ j).differentiableWithinAt
  have hd' : ∀ j, |(S.remainder t).withoutXi.component j x| * decayWeight j x ≤
      energyThreshold := by
    intro j
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
    · exact (hcpl 0 fun h ↦ absurd h (by decide)).1
    · exact (hcpl 1 fun h ↦ absurd h (by decide)).1
    · simp [PerturbationState.withoutXi, hE0]
  -- the Boussinesq estimate (D.5) with relaxed tables, at the state `(ω₁, η₁, 0)`
  have hFB := C.axisScale_mul_abs_weightedForcing_le_relaxed (G := (S.remainder t).withoutXi)
    hs1 hxq (PerturbationState.differentiableWithinAt_withoutXi hdiff₁) hdiff₂
    ((P.jetDefect_withoutXi_add D.approx _ _ ψ (by decide)).trans (hcp.jetDefect_add 0).1)
    (((S.remainder t).originJet_withoutXi_add _ (by decide)).trans (hcp.jetDefect_add 0).2)
    hcp.remainderOdd hcp.remainderStream hω ha hB hd' hax t
  have hxi := hP.weightedForcing_eq_xi_zero D.approx (W₁ := S.remainder t)
    (W₂ := S.finiteRankPart P D χ ν t) (R := residualOperator P D (S.coefficient P D χ ν) t)
    (ψ₁ := fun y ↦ ψ y - S.modeStream t y) (ψ := ψ) (ρ := axisWeight) hxq.2 hdiff₁ hdiff₂
  -- the vorticity forcing does not involve `ξ₁`: it is the forcing at `(ω₁, η₁, 0)`
  rw [hxi.1] at hFE
  have h₅ := scale_mul_abs_stretch_sub_component_le (E := energyThreshold)
    (r := axisWeight x) hstr hμ0 hε hφ.le 0 fun j hj ↦ by
      rcases hj with hj0 | ⟨hi, -⟩
      · rw [hj0, PerturbationState.component_zero]; linarith [hax]
      · exact absurd rfl hi
  have key : √2 / holderCoupling * |S.weightedForcing P D χ ν axisWeight 0 x t| ≤
      P.componentBudget D (B.scaleNonlinear (1 + K * (δ + ν ^ (-γ)))) .axis x t +
        (7 * (K * (δ + ν ^ (-γ))) + D.approx.rank * (K * (δ + ν ^ (-γ))) * K) :=
    scale_mul_abs_le_of_pieces
      (hFE.trans (by simp only [PerturbationState.component_zero])) hφ.le hμ0 hμ1 hε hE1
      hFB h₁ h₂ (hrate 0) h₄ h₅ h₆ h₇ hax hd
  -- the relaxed budget is at most the budget plus `K σ` times the common bound of the budgets
  refine (C.le_componentBudget_add_of_le_scaleNonlinear hP .axis hxq t hs1 key).trans
    (le_of_eq ?_)
  simp only [onePointError]
  ring

/-- **The seven active bounds of the inner estimate**, the hypotheses `hdecay`, `haxis` and
`hgrow` of `innerEstimate_of_forcingBounds` with the error constant `onePointError P D B K` and
the exponent `γ`, from the comparisons `InnerComparisons` and `OnePointComparisons` with the
constant `K ≥ 0` and the threshold `ν₁ > 0`, the bundle and `P.Spec`: for every `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹` and bootstrap history, on the active region the Euler forcing of each of the seven
one-point components is within its Boussinesq budget plus `onePointError P D B K (δ + ν^{-γ})`.
With it the seven weighted sup norms of `E_{4,m}` obey the Boussinesq inequalities up to a small
error. Proof: the three families `isActiveBound_decay`, `isActiveBound_axis` and
`isActiveBound_grow`. -/
theorem InnerComparisons.activeBounds (IC : InnerComparisons P D B χ ν₂ K ν₁ γ)
    (OC : OnePointComparisons P D B χ ν₂ K ν₁ γ) (hP : P.Spec) (C : Certificates P D B)
    (hK : 0 ≤ K) (hν₁ : 0 < ν₁) :
    (∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ i, S.IsActiveBound P D B χ ν (decayWeight i) i 1
        (P.componentBudget D B (.decay i)) (innerDomain ν (.decay i))
        (onePointError P D B K * (δ + ν ^ (-γ)))) ∧
    (∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → S.IsActiveBound P D B χ ν axisWeight 0
        (√2 / holderCoupling) (P.componentBudget D B .axis) (innerDomain ν .axis)
        (onePointError P D B K * (δ + ν ^ (-γ)))) ∧
    (∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ i, S.IsActiveBound P D B χ ν (growWeight i) i
        (growScale i) (P.componentBudget D B (.grow i)) (innerDomain ν (.grow i))
        (onePointError P D B K * (δ + ν ^ (-γ)))) :=
  ⟨fun _ hν _ hδ _ hS i ↦ IC.isActiveBound_decay OC hP C hK hν₁ hν hδ hS i,
    fun _ hν _ hδ _ hS ↦ IC.isActiveBound_axis OC hP C hK hν₁ hν hδ hS,
    fun _ hν _ hδ _ hS i ↦ IC.isActiveBound_grow OC hP C hK hν₁ hν hδ hS i⟩

end Euler.BoundaryBlowup
