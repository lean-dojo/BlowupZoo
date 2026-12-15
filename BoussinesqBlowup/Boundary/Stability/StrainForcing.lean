/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainOde
public import BoussinesqBlowup.Boundary.Analysis.StrainBound
public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import BoussinesqBlowup.Boundary.Stability.NonlinearSupBounds
public import BoussinesqBlowup.Boundary.Stability.PoissonErrorSplit
import PDE.FDeriv.Calculus
import Upstream.PDEAtlas.Analysis.Integration.EnvelopeBudget

/-!
# The forcing of the strain ODEs

## Motivation

The strain scalars of the energy are forced by integrals of the forcing of the modified system
against the kernel `f_*`. Why are these integrals within the budgets `Γ_k + N_k` while the energy
is below `E_*`? This module proves the bound (step 4 of the outline, the bootstrap; question
`bb-steps`).

## The idea

Part I, Appendix D.1 bounds the forcing `G₁`, `G₂` of the strain ODEs (5.68) by
`(4/π) |⟨Gⱼ, q f_*⟩| ≤ Γ_k + N_k` under the bootstrap assumption `E₄ < E_*`. This module proves
the bound from the inequalities `StrainBounds`, the residual certificates and the tables
of a `ForcingBudget` with its analysis input `ForcingBudget.Dominates`, in three steps.

* **The pointwise split** of the forcing on the quadrant
  (`FrozenProfile.strainForcing_zero_eq`, `FrozenProfile.strainForcing_one_eq`): with
  `U = u(ω + ε̄)`, `c = U_x(0)`, `b_N = c̄_l x + ū^N` and a split state
  (`IsSplitState`: the jets of `W₁` and the near-origin defect vanish),
  `G₁ = -(b_N + U)·∇ω₁ + c ω₁ - U_A·∇ω̄ + N_{Ŵ₂,1} + F̄_loc,1 - R_loc,1` and
  `G₂ = -(b_N + U)·∇η₁ - ū^N_x η₁ + c η₁ - v̄^N_x ξ₁ - U_A·∇θ̄_x - U_{A,x}·∇θ̄ -
  (U_x - c) η₁ - V_x ξ₁ + N_{Ŵ₂,2} + F̄_loc,2 - R_loc,2`, from the decomposition of the modified
  nonlinearity `Ñ(W) = -U·∇W₁ + N_{W₁} + N_{Ŵ₂}` (`FrozenProfile.modifiedNonlinearTerm_component`).
* **The transport terms** are moved onto the kernel by `strainPairing_transport_eq` (5.69); the
  kernel of `b_N + U` is `transportedKernel c̄_l ū^N q + U·∇(q f_*)`. So no derivative of `W₁`
  is left under the integral. For `q = 1` the transport `U·∇f_*` is bounded through the
  decomposition of Appendix D.1.3, `-(Ũ/x₁ + Ṽ/x₂) f_* + (1/2)(U/x₁ - V/x₂)(x₁ f_{*,x} -
  x₂ f_{*,y})`, from the Euler identity `x·∇f_* = -2 f_*`.
* **The pointwise bounds**: `|W₁ᵢ| ≤ E_* / φ_{M,i}` (`abs_mul_strainWeight_le`), the velocity
  remainder (`FrozenProfile.abs_modifiedRemainder_le`), the forcing tables and the residual
  certificates; the strain term `c ⟨W₁ⱼ, q f_*⟩` is bounded through
  `|c| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (5.113) and `|c_ω(W₁ⱼ q)| ≤ γ_k E_*`.

The analysis inputs at the given time are `ForcingBudget.Dominates` at every point of the quadrant
(the tables bound the velocity of the perturbation, `N_{Ŵ₂}` and `R_loc`) and
`VelocityApproximation.IsRemainderBound` for the velocity remainder of `ω₁`.

## Main results

* `abs_mul_strainWeight_le`, `abs_le_div_strainWeight`: the pointwise bound (5.65),
  `|W₁ᵢ| φ_{M,i} ≤ E` on the quadrant if `E₃(W₁) ≤ E` (all states).
* `FrozenProfile.totalVelocityField`: the velocity `ū^N + U` of the transport of `W₁`
  (definition); `FrozenProfile.contDiffOn_totalVelocityField`,
  `FrozenProfile.divergence_totalVelocityField`: it is `C¹` on the quadrant and divergence free
  (all profiles with `P.Spec`).
* `FrozenProfile.strainForcing_zero_eq`, `FrozenProfile.strainForcing_one_eq`: the pointwise
  splits of `G₁` and `G₂` (all split states).
* `FrozenProfile.IsStrainRegular`: the regularity and integrability on the quadrant that the
  bound uses at one time (definition).
* `abs_advectiveDerivative_le_of_euler`: the bound of `U·∇h` through the decomposition of
  Appendix D.1.3 where `x·∇h = -2 h` (all fields).
* `FrozenProfile.abs_advectiveDerivative_strainKernel_le`: the transport of `q f_*` is within
  `ForcingBudget.strainTransportBound` (all points where the tables dominate).
* `FrozenProfile.Spec.abs_strainForcing_le_of_joint_envelope`: a single integrated envelope
  of the signed physical forcing suffices for either component (all regular states).
* `abs_strainPairing_le_of_split`: from the pointwise split and the integration by parts to the
  bound of the pairing (all functions with the stated integrability).
* `FrozenProfile.Spec.abs_strainPairing_strainForcing_zero_le`,
  `FrozenProfile.Spec.abs_strainPairing_strainForcing_one_le`: the strain budgets of `ω₁` and of
  `η₁`, `(4/π) |⟨Gⱼ, q f_*⟩| ≤ Γ_k + N_k` (all profiles with `P.Spec`, all split states with
  `E₃(W₁) ≤ E_*` that are strain regular and whose forcing is within the tables).
* `StrainBounds.abs_strainAtOrigin_le`, `StrainBounds.abs_strainAtOrigin_le_of_bounds`:
  the bound `|c_ω(ω₁)| ≤ μ₅ E` of Part I (5.82) (all states with an integrable strain integrand).

## Relations

The strain forcing `FrozenProfile.strainForcing`, the pairing identities and the integration by
parts are from `Stability/StrainOde.lean`, `Stability/StrainPairing.lean` and
`Stability/StrainPairingTransport.lean`; the decomposition of the nonlinearity and
`ForcingBudget.Dominates` are from `Stability/WeightedForcing.lean`. The strain bound (5.113)
uses `FrozenProfile.Spec.poissonStrain_eq` (`Stability/PoissonErrorSplit.lean`). The inequalities
of the integrals are the fields of `StrainBounds` (`Interfaces/StrainBudget.lean`).

`Stability/ScalarComponents.lean` uses the two strain budgets for the budgets of the scalar
components, and `Stability/FiniteRankStability.lean` and `Stability/SplitNonlinearBounds.lean`
use `StrainBounds.abs_strainAtOrigin_le` for the coefficient bounds (5.89).
`Stability/StrainIntegrability.lean` and `Stability/StrainRegularity.lean` prove
`FrozenProfile.IsStrainRegular` along a split. For 3D Euler,
`EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` uses the same pieces.

## What stays open

The integrals of the budgets are not computed: `StrainBounds` is a hypothesis
(`NumericalBounds.strain`). The regularity
`FrozenProfile.IsStrainRegular` and the domination of the forcing tables are hypotheses of the
bounds here; they are proved along a split in `Stability/StrainRegularity.lean` and
`Stability/FiniteRankStability.lean`.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE
open PDE (advectiveDerivativeWithin partialDerivWithin)
open scoped Topology ENNReal

set_option linter.missingDocs true

/-! ### Weights and the energy -/

/-- The weights `φ_{M,i}` are positive on the quadrant. -/
theorem strainWeight_pos (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) : 0 < strainWeight i x :=
  (decayWeight_pos i hx).trans_le (le_max_left _ _)

/-- **The pointwise bound of Part I (5.65)**: `|W₁ᵢ| φ_{M,i} ≤ E` on the quadrant if
`E₃(W₁) ≤ E`. -/
theorem abs_mul_strainWeight_le {W₁ : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₃ W₁ ≤ ENNReal.ofReal E) (i : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :
    |W₁.component i y| * strainWeight i y ≤ E := by
  have hdec : weightedNorm (W₁.component i) (decayWeight i) ≤ ENNReal.ofReal E :=
    calc weightedNorm (W₁.component i) (decayWeight i)
        ≤ ⨆ i : Fin 3, weightedNorm (W₁.component i) (decayWeight i) :=
          le_iSup (fun i : Fin 3 ↦ weightedNorm (W₁.component i) (decayWeight i)) i
      _ ≤ energy₁ W₁ := le_max_left _ _
      _ ≤ energy₂ W₁ := le_max_left _ _
      _ ≤ energy₃ W₁ := le_max_left _ _
      _ ≤ _ := hE
  have hgro : ENNReal.ofReal (growScale i : ℝ) * weightedNorm (W₁.component i) (growWeight i) ≤
      ENNReal.ofReal E :=
    ((le_iSup (fun i : Fin 3 ↦ ENNReal.ofReal (growScale i : ℝ) *
      weightedNorm (W₁.component i) (growWeight i)) i).trans (le_max_right _ _)).trans hE
  have hpt : ∀ ρ : ℝ^2 → ℝ, ‖W₁.component i y * ρ y‖ₑ ≤ weightedNorm (W₁.component i) ρ :=
    fun ρ ↦ le_iSup₂ (f := fun x (_ : x ∈ quadrant) ↦ ‖W₁.component i x * ρ x‖ₑ) y hy
  have hμ : (0 : ℝ) ≤ growScale i := by fin_cases i <;> norm_num [growScale]
  have h1 : |W₁.component i y * decayWeight i y| ≤ E := by
    have h := (hpt _).trans hdec
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hE0] at h
  have h2 : (growScale i : ℝ) * |W₁.component i y * growWeight i y| ≤ E := by
    have h : ENNReal.ofReal (growScale i : ℝ) * ‖W₁.component i y * growWeight i y‖ₑ ≤
        ENNReal.ofReal E := le_trans (by gcongr; exact hpt _) hgro
    rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hμ,
      ENNReal.ofReal_le_ofReal_iff hE0] at h
  rw [abs_mul, abs_of_nonneg (decayWeight_nonneg i y)] at h1
  rw [abs_mul, abs_of_nonneg (growWeight_pos i hy).le] at h2
  unfold strainWeight
  rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
  exact max_le h1 (by nlinarith [abs_nonneg (W₁.component i y)])

/-- `|W₁ᵢ| ≤ E / φ_{M,i}` on the quadrant if `E₃(W₁) ≤ E`. -/
theorem abs_le_div_strainWeight {W₁ : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₃ W₁ ≤ ENNReal.ofReal E) (i : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :
    |W₁.component i y| ≤ E / strainWeight i y := by
  rw [le_div_iff₀ (strainWeight_pos i hy)]
  exact abs_mul_strainWeight_le hE0 hE i hy

/-! ### The transport velocity -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The velocity `ū^N + U` of the transport `(c̄_l x + ū^N + U)·∇` of the energy component `W₁`
in the modified system with its nonlinear transport. -/
def totalVelocityField (ψ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  P.numericalVelocity x + P.modifiedVelocityField ψ x

/-- The combined velocity field is the sum of the velocity fields of the stream function of the
perturbation and of the stream function of the Poisson error: `U = ∇^⊥ψ + ∇^⊥(ψ̄ - φ̄^N)`. -/
theorem modifiedVelocityField_eq (ψ : ℝ^2 → ℝ) :
    P.modifiedVelocityField ψ = streamField ψ + streamField P.poissonErrorStream := by
  funext x
  ext i
  fin_cases i <;>
    simp [modifiedVelocityField, modifiedVelocity, streamField, streamVelocity]

/-- For a profile with `P.Spec`, the velocity `ū^N + U` is `C¹` on the quadrant when the stream
function of the perturbation is `C²` on the closed upper half-plane. -/
theorem contDiffOn_totalVelocityField (hP : P.Spec) {ψ : ℝ^2 → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) :
    ContDiffOn ℝ 1 (P.totalVelocityField ψ) quadrant := by
  have h1 : ContDiffOn ℝ 1 (streamField P.numericalStream) quadrant :=
    contDiffOn_streamField (hP.numericalStream_regular.contDiffOn.of_le (by norm_num))
  have h2 := contDiffOn_streamField hψ
  have h3 : ContDiffOn ℝ 1 (streamField P.poissonErrorStream) quadrant :=
    contDiffOn_streamField (hP.poissonErrorStream_contDiffOn.of_le (by norm_num))
  have : P.totalVelocityField ψ = fun x ↦ streamField P.numericalStream x +
      (streamField ψ x + streamField P.poissonErrorStream x) := by
    funext x
    rw [totalVelocityField, modifiedVelocityField_eq, numericalVelocity_eq_streamField]
    rfl
  rw [this]
  exact h1.add (h2.add h3)

/-- For a profile with `P.Spec`, the velocity `ū^N + U` is divergence free on the quadrant when the
stream function of the perturbation is `C²` on the closed upper half-plane. Proof: it is a sum of
perpendicular gradients of `C²` stream functions. -/
theorem divergence_totalVelocityField (hP : P.Spec) {ψ : ℝ^2 → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {x : ℝ^2} (hx : x ∈ quadrant) :
    divergence (P.totalVelocityField ψ) x = 0 := by
  have hn : quadrant ∈ 𝓝 x := isOpen_quadrant.mem_nhds hx
  have hN : ContDiffOn ℝ 2 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn.of_le (by norm_num)
  have hε : ContDiffOn ℝ 2 P.poissonErrorStream {y | 0 ≤ y 1} :=
    hP.poissonErrorStream_contDiffOn.of_le (by norm_num)
  have d : ∀ {φ : ℝ^2 → ℝ}, ContDiffOn ℝ 2 φ {y | 0 ≤ y 1} →
      DifferentiableAt ℝ (streamField φ) x := fun hφ ↦
    ((contDiffOn_streamField hφ).contDiffAt hn).differentiableAt one_ne_zero
  have : P.totalVelocityField ψ = fun x ↦ streamField P.numericalStream x +
      (streamField ψ x + streamField P.poissonErrorStream x) := by
    funext x
    rw [totalVelocityField, modifiedVelocityField_eq, numericalVelocity_eq_streamField]
    rfl
  rw [this, divergence_add_of_differentiableAt (F := streamField P.numericalStream)
    (G := fun y ↦ streamField ψ y + streamField P.poissonErrorStream y) (d hN) ((d hψ).add (d hε)),
    divergence_add_of_differentiableAt (d hψ) (d hε), divergence_streamField hN hx,
    divergence_streamField hψ hx, divergence_streamField hε hx]
  ring

end FrozenProfile

/-- On the quadrant the transport term `U·∇f` with derivatives within the closed upper half-plane
is the advective derivative along the field `(U, V)`. -/
theorem transportTerm_eq_advectiveDerivative (Uu Uv f : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    transportTerm Uu Uv f x = advectiveDerivative (fun z ↦ WithLp.toLp 2 ![Uu z, Uv z]) f x := by
  have hs : quadrant ⊆ {y : ℝ^2 | 0 ≤ y 1} := fun _ hy ↦ le_of_lt hy.2
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, transportTerm,
    eqOn_partialDerivWithin isOpen_quadrant hs 0 hx,
    eqOn_partialDerivWithin isOpen_quadrant hs 1 hx]
  simp

/-! ### The pointwise split of the forcing -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The transport along `c̄_l x + ū^N + U` is the transport along `c̄_l x + ū^N` plus the transport
along `U`. -/
theorem advectiveDerivative_totalVelocityField (ψ g : ℝ^2 → ℝ) (y : ℝ^2) :
    advectiveDerivative (fun z ↦ P.spatialRate • z + P.totalVelocityField ψ z) g y =
      advectiveDerivative P.numericalTransport g y +
        advectiveDerivative (P.modifiedVelocityField ψ) g y := by
  unfold advectiveDerivative
  rw [← map_add]
  congr 1
  simp only [numericalTransport, totalVelocityField, add_assoc]

/-- **The pointwise split of `G₁`** on the quadrant: with `U = u(ω + ε̄)`, `c = U_x(0)` and the
remainder `U_A = u_A(ω₁) + u_A(ε̄₁)`,
`G₁ = -(c̄_l x + ū^N + U)·∇ω₁ + c ω₁ - U_A·∇ω̄ + N_{Ŵ₂,1} + F̄_loc,1 - R_loc,1` for a split
state `W = W₁ + Ŵ₂` (`IsSplitState`: the jets of `W₁` and the defect `κ` vanish). -/
theorem strainForcing_zero_eq (A : VelocityApproximation) {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) {y : ℝ^2} (hy : y ∈ quadrant) :
    P.strainForcing A W₁ W W₂ R ψ₁ ψ 0 y =
      -advectiveDerivative (fun z ↦ P.spatialRate • z + P.totalVelocityField ψ z) W₁.omega y +
        P.modifiedStrain ψ * W₁.omega y +
        (-transportTerm (P.modifiedRemainder A W₁.omega ψ₁ .u)
            (P.modifiedRemainder A W₁.omega ψ₁ .v) P.vorticity y +
          (P.modifiedNonlinearTerm W₂ ψ).omega y + (P.localResidual A).omega y -
          (P.localResidualOperator R W₂).omega y) := by
  have hH : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
    mem_of_superset (isOpen_quadrant.mem_nhds hy) fun _ hz ↦ le_of_lt hz.2
  have hN := P.modifiedNonlinearTerm_component (ψ := ψ) (le_of_lt hy.2)
    (hS.differentiable₁ y hy) (hS.differentiable₂ y hy) 0
  rw [← hS.add, hS.originJet, sub_self, mul_zero, zero_mul, sub_zero] at hN
  simp only [PerturbationState.component_zero] at hN
  have hU : transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v) W₁.omega y =
      advectiveDerivative (P.modifiedVelocityField ψ) W₁.omega y :=
    transportTerm_eq_advectiveDerivative _ _ _ hy
  have hadv := P.advectiveDerivative_totalVelocityField ψ W₁.omega y
  simp only [strainForcing, Matrix.cons_val_zero, modifiedTendency, hS.jetDefect 0, zero_mul,
    add_zero, PerturbationState.component_zero, PerturbationState.add_omega,
    PerturbationState.sub_omega, Pi.add_apply, Pi.sub_apply, hN,
    advectiveDerivativeWithin_of_mem_nhds _ hH, modifiedBadTerm, numericalCoupling,
    velocityTerm, state, PerturbationState.ofScalars, numericalRate, stretchTerm]
  rw [hadv, hU]
  ring

/-- **The pointwise split of `G₂`** on the quadrant:
`G₂ = -(c̄_l x + ū^N + U)·∇η₁ - ū^N_x η₁ + c η₁ - v̄^N_x ξ₁ - U_A·∇θ̄_x - U_{A,x} θ̄_x -
V_{A,x} θ̄_y - (U_x - c) η₁ - V_x ξ₁ + N_{Ŵ₂,2} + F̄_loc,2 - R_loc,2` for a split state. -/
theorem strainForcing_one_eq (A : VelocityApproximation) {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hS : IsSplitState P A W₁ W W₂ ψ₁ ψ) {y : ℝ^2} (hy : y ∈ quadrant) :
    P.strainForcing A W₁ W W₂ R ψ₁ ψ 1 y =
      -advectiveDerivative (fun z ↦ P.spatialRate • z + P.totalVelocityField ψ z) W₁.eta y -
        P.numericalVelocityDeriv 0 0 y * W₁.eta y + P.modifiedStrain ψ * W₁.eta y +
        (-P.numericalVelocityDeriv 0 1 y * W₁.xi y -
          transportTerm (P.modifiedRemainder A W₁.omega ψ₁ .u)
            (P.modifiedRemainder A W₁.omega ψ₁ .v) P.state.eta y -
          P.modifiedRemainder A W₁.omega ψ₁ .ux y * P.state.eta y -
          P.modifiedRemainder A W₁.omega ψ₁ .vx y * P.state.xi y -
          (P.modifiedVelocity ψ .ux y - P.modifiedStrain ψ) * W₁.eta y -
          P.modifiedVelocity ψ .vx y * W₁.xi y +
          (P.modifiedNonlinearTerm W₂ ψ).eta y + (P.localResidual A).eta y -
          (P.localResidualOperator R W₂).eta y) := by
  have hH : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
    mem_of_superset (isOpen_quadrant.mem_nhds hy) fun _ hz ↦ le_of_lt hz.2
  have hN := P.modifiedNonlinearTerm_component (ψ := ψ) (le_of_lt hy.2)
    (hS.differentiable₁ y hy) (hS.differentiable₂ y hy) 1
  rw [← hS.add, hS.originJet, sub_self, mul_zero, zero_mul, sub_zero] at hN
  simp only [PerturbationState.component_one] at hN
  have hU : transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v) W₁.eta y =
      advectiveDerivative (P.modifiedVelocityField ψ) W₁.eta y :=
    transportTerm_eq_advectiveDerivative _ _ _ hy
  have hadv := P.advectiveDerivative_totalVelocityField ψ W₁.eta y
  simp only [strainForcing, Matrix.cons_val_one, Matrix.cons_val_zero, modifiedTendency,
    hS.jetDefect 1, zero_mul, add_zero, PerturbationState.component_one,
    PerturbationState.add_eta, PerturbationState.sub_eta, Pi.add_apply, Pi.sub_apply, hN,
    advectiveDerivativeWithin_of_mem_nhds _ hH, modifiedBadTerm, numericalCoupling,
    velocityTerm, numericalRate, stretchTerm]
  rw [hadv, hU]
  ring

end FrozenProfile

/-! ### The regularity and integrability of the forcing -/

/-- The regularity and integrability on the quadrant that the bound of the strain forcing uses at
one time, for the weight `q` and the component `W₁ⱼ` (`j = ω, η`): `W₁ⱼ` is `C¹` on the quadrant
and the stream `ψ` of `W` is `C²` up to the boundary; the forcing and `W₁ⱼ` are integrable against
`q f_*`; both sides of the integration by parts of the transport along `b = c̄_l x + ū^N + U` are
integrable, and so is the majorant `|W₁ⱼ| |q| |b| / |x|³` of its boundary terms. -/
structure FrozenProfile.IsStrainRegular (P : FrozenProfile) (A : VelocityApproximation)
    (W₁ W W₂ R : PerturbationState) (ψ₁ ψ q : ℝ^2 → ℝ) (j : Fin 2) : Prop where
  /-- `W₁ⱼ` is `C¹` on the quadrant. -/
  contDiffOn : ContDiffOn ℝ 1 (W₁.component j.castSucc) quadrant
  /-- The stream function of `W` is `C²` up to the boundary. -/
  stream : ContDiffOn ℝ 2 ψ {z | 0 ≤ z 1}
  /-- `q f_* Gⱼ` is integrable. -/
  forcing : IntegrableOn (fun y ↦ q y * strainKernel y * P.strainForcing A W₁ W W₂ R ψ₁ ψ j y)
    quadrant
  /-- `q f_* W₁ⱼ` is integrable. -/
  pairing : IntegrableOn (fun y ↦ q y * strainKernel y * W₁.component j.castSucc y) quadrant
  /-- `q f_* b·∇W₁ⱼ` is integrable. -/
  transport : IntegrableOn (fun y ↦ q y * strainKernel y * advectiveDerivative
    (fun z ↦ P.spatialRate • z + P.totalVelocityField ψ z) (W₁.component j.castSucc) y) quadrant
  /-- `div(b q f_*) W₁ⱼ` is integrable. -/
  kernel : IntegrableOn (fun y ↦ transportedKernel P.spatialRate (P.totalVelocityField ψ) q y *
    W₁.component j.castSucc y) quadrant
  /-- The majorant of the boundary terms is integrable. -/
  majorant : IntegrableOn (fun y ↦ |W₁.component j.castSucc y| * |q y| *
    ‖P.spatialRate • y + P.totalVelocityField ψ y‖ / ‖y‖ ^ 3) quadrant

/-! ### The bound of the forcing -/

/-- The weights of the strain functionals are smooth. -/
theorem contDiff_strainCutoff (k : Fin 4) : ContDiff ℝ 1 (strainCutoff k) := by
  have hs := Real.smoothTransition.contDiff (n := 1)
  have h : ContDiff ℝ 1 odeCutoff := by
    unfold odeCutoff
    refine contDiff_const.sub ((contDiff_const.sub (hs.comp ?_)).mul (contDiff_const.sub
      (hs.comp ?_)))
    · exact ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.sub
        contDiff_const).div_const _
    · exact ((EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.sub
        contDiff_const).div_const _
  fin_cases k
  · exact h
  · exact h
  · exact contDiff_const
  · exact contDiff_const

/-- The kernel of `c̄_l x + V₁ + V₂` is that of `c̄_l x + V₁` plus `V₂·∇(q f_*)`. -/
theorem transportedKernel_add (c : ℝ) (V₁ V₂ : ℝ^2 → ℝ^2) (q : ℝ^2 → ℝ) (y : ℝ^2) :
    transportedKernel c (fun z ↦ V₁ z + V₂ z) q y =
      transportedKernel c V₁ q y + advectiveDerivative V₂ (fun z ↦ q z * strainKernel z) y := by
  unfold transportedKernel advectiveDerivative
  rw [map_add]
  ring

/-- `|b| ≤ a r` from `|b / a| ≤ r` and `a > 0`. -/
theorem abs_le_mul_of_abs_div_le {a b r : ℝ} (ha : 0 < a) (h : |b / a| ≤ r) : |b| ≤ a * r := by
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha] at h
  linarith

/-- `|U·∇h| ≤ r₀ |x₁ ∂₁h| + r₁ |x₂ ∂₂h|` on the quadrant when `|U| ≤ x₁ r₀` and `|V| ≤ x₂ r₁`. -/
theorem abs_advectiveDerivative_le_of_ratio {U : ℝ^2 → ℝ^2} {h : ℝ^2 → ℝ} {r₀ r₁ : ℝ^2 → ℝ}
    {y : ℝ^2} (hy : y ∈ quadrant) (h₀ : |U y 0| ≤ y 0 * r₀ y) (h₁ : |U y 1| ≤ y 1 * r₁ y) :
    |advectiveDerivative U h y| ≤ r₀ y * |y 0 * ∂[0] h y| + r₁ y * |y 1 * ∂[1] h y| := by
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, abs_mul (y 0),
    abs_mul (y 1), abs_of_pos hy.1, abs_of_pos hy.2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    calc |U y 0| * |∂[0] h y| ≤ y 0 * r₀ y * |∂[0] h y| := by gcongr
      _ = r₀ y * (y 0 * |∂[0] h y|) := by ring
  · rw [abs_mul]
    calc |U y 1| * |∂[1] h y| ≤ y 1 * r₁ y * |∂[1] h y| := by gcongr
      _ = r₁ y * (y 1 * |∂[1] h y|) := by ring

/-- **The decomposition of the transport of Part I, Appendix D.1.3**: for `h` with
`y·∇h = -2 h` at `y` (the Euler identity of `f_*`),
`U·∇h = -(U/x₁ + V/x₂) h + (1/2)(U/x₁ - V/x₂)(x₁ ∂₁h - x₂ ∂₂h)`, and
`U/x₁ + V/x₂ = (U - a x₁)/x₁ + (V + a x₂)/x₂` for every `a`, so
`|U·∇h| ≤ (s₀ + s₁) |h| + (r₀ + r₁) |x₁ ∂₁h - x₂ ∂₂h| / 2` on the quadrant. -/
theorem abs_advectiveDerivative_le_of_euler {U : ℝ^2 → ℝ^2} {h : ℝ^2 → ℝ} {y : ℝ^2}
    {a s₀ s₁ r₀ r₁ : ℝ} (hy : y ∈ quadrant) (hE : advectiveDerivative id h y = -2 * h y)
    (hs₀ : |(U y 0 - a * y 0) / y 0| ≤ s₀) (hs₁ : |(U y 1 + a * y 1) / y 1| ≤ s₁)
    (hr₀ : |U y 0 / y 0| ≤ r₀) (hr₁ : |U y 1 / y 1| ≤ r₁) :
    |advectiveDerivative U h y| ≤
      (s₀ + s₁) * |h y| + (r₀ + r₁) * (|y 0 * ∂[0] h y - y 1 * ∂[1] h y| / 2) := by
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two] at hE ⊢
  simp only [id] at hE
  obtain ⟨p, hp⟩ : ∃ p, U y 0 = p * y 0 := ⟨U y 0 / y 0, by field_simp [hy.1.ne']⟩
  obtain ⟨q, hq⟩ : ∃ q, U y 1 = q * y 1 := ⟨U y 1 / y 1, by field_simp [hy.2.ne']⟩
  rw [hp, mul_div_cancel_right₀ _ hy.1.ne'] at hr₀
  rw [hq, mul_div_cancel_right₀ _ hy.2.ne'] at hr₁
  rw [hp, ← sub_mul, mul_div_cancel_right₀ _ hy.1.ne'] at hs₀
  rw [hq, ← add_mul, mul_div_cancel_right₀ _ hy.2.ne'] at hs₁
  have e : p * y 0 * ∂[0] h y + q * y 1 * ∂[1] h y =
      -((p - a) + (q + a)) * h y + (p - q) * ((y 0 * ∂[0] h y - y 1 * ∂[1] h y) / 2) := by
    linear_combination ((p + q) / 2) * hE
  rw [hp, hq, e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hs₀ hs₁)) (abs_nonneg _)
  · rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hr₀ hr₁))
      (div_nonneg (abs_nonneg _) zero_le_two)

/-- `ofReal |∫_s F| ≤ ∫⁻_s ofReal B` for integrable `F` with `|F| ≤ B` on `s`. -/
theorem ofReal_abs_setIntegral_le {F B : ℝ^2 → ℝ} {s : Set (ℝ^2)} (hs : MeasurableSet s)
    (hF : IntegrableOn F s) (hB : ∀ y ∈ s, |F y| ≤ B y) :
    ENNReal.ofReal |∫ y in s, F y| ≤ ∫⁻ y in s, ENNReal.ofReal (B y) := by
  calc ENNReal.ofReal |∫ y in s, F y| ≤ ENNReal.ofReal (∫ y in s, |F y|) :=
        ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
    _ = ∫⁻ y in s, ENNReal.ofReal |F y| :=
        ofReal_integral_eq_lintegral_ofReal hF.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ ≤ ∫⁻ y in s, ENNReal.ofReal (B y) :=
        setLIntegral_mono' hs fun y hy ↦ ENNReal.ofReal_le_ofReal (hB y hy)

namespace FrozenProfile

variable {P : FrozenProfile}

/-- **The velocity remainder `U_A = u_A(ω₁) + u_A(ε̄₁)`** at the energy level `E`:
`|U_{A,f}| ≤ (c_f E + C_ε̄,f) / ρ_f` on the quadrant, from the coefficient table of the velocity
remainder of `ω₁` (`IsRemainderBound`) and the bound of the remainder of `ε̄₁` of the forcing
budget. -/
theorem abs_modifiedRemainder_le {A : VelocityApproximation} {bf : ForcingBudget}
    (hc : A.IsRemainderBound bf.vorticityVelocity) {W₁ W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hω₁ : IsTangentiallyOdd W₁.omega) (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁)
    (hE : energy₃ W₁ ≤ ENNReal.ofReal energyThreshold) {y : ℝ^2} (hy : y ∈ quadrant)
    (hB : bf.Dominates P A W₂ R ψ y) (f : VelocityComponent) :
    |P.modifiedRemainder A W₁.omega ψ₁ f y| ≤ bf.velocityBound f y := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hρ := VelocityComponent.supWeight_pos f (ne_zero_of_mem_quadrant hy)
  have h1 := hc W₁ ψ₁ _ hE0 hω₁ hψ₁ hE y hy f
  have h2 := hB.poissonVelocity f
  rw [abs_mul, abs_of_pos hρ] at h1 h2
  unfold modifiedRemainder ForcingBudget.velocityBound ForcingBudget.remainderBound
  simp only [Pi.add_apply]
  rw [le_div_iff₀ hρ]
  calc |A.remainder W₁.omega ψ₁ f y +
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f y| * f.supWeight y
      ≤ (|A.remainder W₁.omega ψ₁ f y| +
        |A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f y|) *
          f.supWeight y := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- `|U_A·∇f| ≤ Ū_u |∂_x f| + Ū_v |∂_y f|` with the bounds `ForcingBudget.velocityBound`. -/
theorem abs_transportTerm_modifiedRemainder_le {A : VelocityApproximation}
    {bf : ForcingBudget} (hc : A.IsRemainderBound bf.vorticityVelocity)
    {W₁ W₂ R : PerturbationState} {ψ₁ ψ : ℝ^2 → ℝ} (hω₁ : IsTangentiallyOdd W₁.omega)
    (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) (hE : energy₃ W₁ ≤ ENNReal.ofReal energyThreshold)
    {y : ℝ^2} (hy : y ∈ quadrant) (hB : bf.Dominates P A W₂ R ψ y) (f : ℝ^2 → ℝ) :
    |transportTerm (P.modifiedRemainder A W₁.omega ψ₁ .u) (P.modifiedRemainder A W₁.omega ψ₁ .v)
        f y| ≤
      |partialDerivWithin 0 f {z | 0 ≤ z 1} y| * bf.velocityBound .u y +
        |partialDerivWithin 1 f {z | 0 ≤ z 1} y| * bf.velocityBound .v y := by
  unfold transportTerm
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (abs_modifiedRemainder_le hc hω₁ hψ₁ hE hy hB .u)
      (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (abs_modifiedRemainder_le hc hω₁ hψ₁ hE hy hB .v)
      (abs_nonneg _)

/-- **The transport of the kernel `q f_*`** by the velocity `U = u(ω + ε̄)` of the perturbation is
within `ForcingBudget.strainTransportBound`: term by term with the ratios `U/x₁`, `V/x₂` for
`q = χ_ode`, and for `q = 1` through the decomposition of Part I, Appendix D.1.3
(`abs_advectiveDerivative_le_of_euler` with the Euler identity `x·∇f_* = -2 f_*` and
`a = U_x(0)`). -/
theorem abs_advectiveDerivative_strainKernel_le {A : VelocityApproximation} {bf : ForcingBudget}
    {W₂ R : PerturbationState} {ψ : ℝ^2 → ℝ} (k : Fin 4) {y : ℝ^2} (hy : y ∈ quadrant)
    (hB : bf.Dominates P A W₂ R ψ y) :
    |advectiveDerivative (P.modifiedVelocityField ψ)
      (fun z ↦ strainCutoff k z * strainKernel z) y| ≤ bf.strainTransportBound k y := by
  have h₀ : |P.modifiedVelocityField ψ y 0 / y 0| ≤ bf.transportRatio 0 y := by
    simpa [modifiedVelocityField] using hB.transportRatio.1
  have h₁ : |P.modifiedVelocityField ψ y 1 / y 1| ≤ bf.transportRatio 1 y := by
    simpa [modifiedVelocityField] using hB.transportRatio.2
  unfold ForcingBudget.strainTransportBound
  split_ifs with hk
  · exact abs_advectiveDerivative_le_of_ratio (r₀ := bf.transportRatio 0)
      (r₁ := bf.transportRatio 1) hy (abs_le_mul_of_abs_div_le hy.1 h₀)
      (abs_le_mul_of_abs_div_le hy.2 h₁)
  · have hq : strainCutoff k = 1 := by fin_cases k <;> simp_all [strainCutoff]
    have hf : (fun z ↦ strainCutoff k z * strainKernel z) = strainKernel := by
      funext z; simp [hq]
    rw [hf]
    let r := P.modifiedVelocityField ψ y 0 / y 0
    let s := P.modifiedVelocityField ψ y 1 / y 1
    let c := P.modifiedStrain ψ
    have hp : |r-c| ≤ bf.strainFreeRatio 0 y := by
      simpa [r, c, modifiedVelocityField, sub_div, hy.1.ne'] using hB.strainFreeRatio.1
    have hq' : |s+c| ≤ bf.strainFreeRatio 1 y := by
      simpa [s, c, modifiedVelocityField, add_div, hy.2.ne'] using hB.strainFreeRatio.2
    have hs := (PDE.Analysis.exists_ratio_offset_iff ((abs_nonneg _).trans hp)
      ((abs_nonneg _).trans hq')).1 ⟨c,hp,hq'⟩
    apply (PDE.Analysis.isGreatest_boxStrip ((abs_nonneg _).trans h₀) ((abs_nonneg _).trans h₁)
      ((abs_nonneg _).trans hs) _ _).2
    refine ⟨r,s,h₀,h₁,hs,?_⟩
    rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
    congr 1
    dsimp [r,s]; field_simp [hy.1.ne', hy.2.ne']

/-- A component bounded by a table in the decaying weight: `|F| ≤ b / φⱼ` on the quadrant. -/
private theorem abs_le_div_decayWeight {F b : ℝ} {i : Fin 3} {y : ℝ^2} (hy : y ∈ quadrant)
    (h : |F| * decayWeight i y ≤ b) : |F| ≤ b / decayWeight i y := by
  rw [le_div_iff₀ (decayWeight_pos i hy)]
  exact h

end FrozenProfile

/-- One envelope for the signed transported kernel and remaining forcing suffices for
the strain pairing. Add the point multiplier only after integrating on the quadrant. -/
theorem abs_strainPairing_le_of_joint_envelope {q g G Rest K envelope : ℝ^2 → ℝ} {b : ℝ^2 → ℝ^2}
    {c price γS : ℝ}
    (hG : IntegrableOn (fun y ↦ q y * strainKernel y * G y) quadrant)
    (hb : IntegrableOn (fun y ↦ q y * strainKernel y * advectiveDerivative b g y) quadrant)
    (hg : IntegrableOn (fun y ↦ q y * strainKernel y * g y) quadrant)
    (hK : IntegrableOn (fun y ↦ K y * g y) quadrant)
    (hpt : ∀ y ∈ quadrant, q y * strainKernel y * G y =
      q y * strainKernel y * (-advectiveDerivative b g y) + c * (q y * strainKernel y * g y) +
        q y * strainKernel y * Rest y)
    (hibp : strainPairing q (fun y ↦ -advectiveDerivative b g y) = ∫ y in quadrant, K y * g y)
    (hbound : ∀ y ∈ quadrant, 4 / Real.pi * |K y * g y + q y * strainKernel y * Rest y| ≤
      envelope y)
    (hcost : (∫⁻ y in quadrant, ENNReal.ofReal (envelope y)) + ENNReal.ofReal γS ≤
      ENNReal.ofReal price)
    (hγ : 4 / Real.pi * (|c| * |strainPairing q g|) ≤ γS) (hprice : 0 ≤ price) :
    4 / Real.pi * |strainPairing q G| ≤ price := by
  have hm := isOpen_quadrant.measurableSet
  have hpi : 0 < 4 / Real.pi := by positivity
  have hRest : IntegrableOn (fun y ↦ q y * strainKernel y * Rest y) quadrant := by
    refine ((hG.add hb).sub (hg.const_mul c)).congr_fun (fun y hy ↦ ?_) hm
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hpt y hy]
    ring
  have hbn : IntegrableOn (fun y ↦ q y * strainKernel y * -advectiveDerivative b g y)
      quadrant := hb.neg.congr_fun (fun y _ ↦ by simp only [Pi.neg_apply, mul_neg]) hm
  have hsplit : strainPairing q G = (∫ y in quadrant, K y * g y +
      q y * strainKernel y * Rest y) + c * strainPairing q g := by
    rw [integral_add hK hRest, ← hibp]
    unfold strainPairing
    rw [setIntegral_congr_fun hm hpt, integral_add, integral_add, integral_const_mul]
    · ring
    · exact hbn
    · exact hg.const_mul c
    · exact hbn.add (hg.const_mul c)
    · exact hRest
  have hF := ofReal_abs_setIntegral_le hm ((hK.add hRest).const_mul (4 / Real.pi))
    (B := envelope) fun y hy ↦ by
      rw [abs_mul, abs_of_pos hpi]; exact hbound y hy
  rw [integral_const_mul, abs_mul, abs_of_pos hpi] at hF
  have hγ0 : 0 ≤ γS :=
    (by positivity : (0 : ℝ) ≤ 4 / Real.pi * (|c| * |strainPairing q g|)).trans hγ
  have htot : ENNReal.ofReal (4 / Real.pi * |strainPairing q G|) ≤ ENNReal.ofReal price := by
    calc ENNReal.ofReal (4 / Real.pi * |strainPairing q G|)
        ≤ ENNReal.ofReal (4 / Real.pi * |∫ y in quadrant, K y * g y +
            q y * strainKernel y * Rest y|) + ENNReal.ofReal γS := by
          rw [← ENNReal.ofReal_add (by positivity) hγ0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hsplit]
          calc 4 / Real.pi * |(∫ y in quadrant, K y * g y + q y * strainKernel y * Rest y) +
                c * strainPairing q g|
              ≤ 4 / Real.pi * (|∫ y in quadrant, K y * g y + q y * strainKernel y * Rest y| +
                  |c| * |strainPairing q g|) := by
                gcongr
                exact (abs_add_le _ _).trans (by rw [abs_mul])
            _ ≤ _ := by rw [mul_add]; gcongr
      _ ≤ _ := (add_le_add_left hF _).trans hcost
  exact (ENNReal.ofReal_le_ofReal_iff hprice).1 htot

/-- **From the pointwise split to the bound of the pairing.** Let `q f_* G = q f_* (-b·∇g) +
c q f_* g + q f_* Rest` on the quadrant, let the transport be moved onto the kernel,
`⟨-b·∇g, q f_*⟩ = ∫ K g`, and let `(4/π) |K g + q f_* Rest| ≤ L + N'` pointwise, with
`∫⁻ L ≤ Γ`, `γS + ∫⁻ N' ≤ N` and `(4/π) |c| |⟨g, q f_*⟩| ≤ γS`. Then
`(4/π) |⟨G, q f_*⟩| ≤ Γ + N`. Both strain budgets are instances of it. Proof: the pairing of `G`
is the sum of three integrals; the first two are bounded by the integral of the pointwise bound
and the third by the hypothesis on the strain term. -/
theorem abs_strainPairing_le_of_split {q g G Rest K L N' : ℝ^2 → ℝ} {b : ℝ^2 → ℝ^2}
    {c Γ N γS : ℝ}
    (hG : IntegrableOn (fun y ↦ q y * strainKernel y * G y) quadrant)
    (hb : IntegrableOn (fun y ↦ q y * strainKernel y * advectiveDerivative b g y) quadrant)
    (hg : IntegrableOn (fun y ↦ q y * strainKernel y * g y) quadrant)
    (hK : IntegrableOn (fun y ↦ K y * g y) quadrant)
    (hpt : ∀ y ∈ quadrant, q y * strainKernel y * G y =
      q y * strainKernel y * (-advectiveDerivative b g y) + c * (q y * strainKernel y * g y) +
        q y * strainKernel y * Rest y)
    (hibp : strainPairing q (fun y ↦ -advectiveDerivative b g y) = ∫ y in quadrant, K y * g y)
    (hbound : ∀ y ∈ quadrant, 4 / Real.pi * |K y * g y + q y * strainKernel y * Rest y| ≤
      L y + N' y)
    (hLm : AEMeasurable (fun y ↦ ENNReal.ofReal (L y)) (volume.restrict quadrant))
    (hL : ∫⁻ y in quadrant, ENNReal.ofReal (L y) ≤ ENNReal.ofReal Γ)
    (hN : ENNReal.ofReal γS + ∫⁻ y in quadrant, ENNReal.ofReal (N' y) ≤ ENNReal.ofReal N)
    (hγ : 4 / Real.pi * (|c| * |strainPairing q g|) ≤ γS) (hΓ : 0 ≤ Γ) (hN0 : 0 ≤ N) :
    4 / Real.pi * |strainPairing q G| ≤ Γ + N := by
  apply abs_strainPairing_le_of_joint_envelope hG hb hg hK hpt hibp hbound _ hγ (add_nonneg hΓ hN0)
  rw [ENNReal.ofReal_add hΓ hN0]
  exact Analysis.lintegral_ofReal_add_add_le hLm hL hN

namespace FrozenProfile

variable {P : FrozenProfile}

/-- **The pointwise bound of the forcing of `⟨ω₁, q f_*⟩`** after the integration by parts: on the
quadrant, `(4/π) |div(b q f_*) ω₁ + q f_* (-U_A·∇ω̄ + N_{Ŵ₂,1} + F̄_loc,1 - R_loc,1)|` is at most
the sum of the linear and nonlinear integrands of the budgets. -/
theorem abs_forcingIntegrand_zero_le {A : VelocityApproximation} {r : ResidualBudget}
    {bf : ForcingBudget} (hR : ResidualCertificates P A r)
    (hc : A.IsRemainderBound bf.vorticityVelocity) {W₁ W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hE : energy₃ W₁ ≤ ENNReal.ofReal energyThreshold)
    (hω₁ : IsTangentiallyOdd W₁.omega) (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {k : Fin 4}
    (hk : strainComponent k = 0) {y : ℝ^2} (hy : y ∈ quadrant)
    (hB : bf.Dominates P A W₂ R ψ y) :
    4 / Real.pi * |transportedKernel P.spatialRate (P.totalVelocityField ψ) (strainCutoff k) y *
        W₁.omega y + strainCutoff k y * strainKernel y *
        (-transportTerm (P.modifiedRemainder A W₁.omega ψ₁ .u)
            (P.modifiedRemainder A W₁.omega ψ₁ .v) P.vorticity y +
          (P.modifiedNonlinearTerm W₂ ψ).omega y + (P.localResidual A).omega y -
          (P.localResidualOperator R W₂).omega y)| ≤
      P.strainLinearIntegrand bf k y + strainNonlinearIntegrand r bf k y := by
  set q := strainCutoff k
  set E : ℝ := (energyThreshold : ℝ)
  have hE0 : 0 ≤ E := by norm_num [E, energyThreshold]
  have hφM := strainWeight_pos 0 hy
  have hφ := decayWeight_pos 0 hy
  have hK : transportedKernel P.spatialRate (P.totalVelocityField ψ) q y =
      transportedKernel P.spatialRate P.numericalVelocity q y +
        advectiveDerivative (P.modifiedVelocityField ψ) (fun z ↦ q z * strainKernel z) y :=
    transportedKernel_add _ _ _ _ _
  have hg : |W₁.omega y| ≤ E / strainWeight 0 y := abs_le_div_strainWeight hE0 hE 0 hy
  have hadv : |advectiveDerivative (P.modifiedVelocityField ψ) (fun z ↦ q z * strainKernel z) y| ≤
      bf.strainTransportBound k y := abs_advectiveDerivative_strainKernel_le k hy hB
  have hUA := abs_transportTerm_modifiedRemainder_le hc hω₁ hψ₁ hE hy hB P.vorticity
  have hNW : |(P.modifiedNonlinearTerm W₂ ψ).omega y| ≤
      bf.finiteRankNonlinear 0 y / decayWeight 0 y :=
    abs_le_div_decayWeight hy (by simpa using hB.finiteRankNonlinear 0)
  have hRo : |(P.localResidualOperator R W₂).omega y| ≤
      bf.residualOperator 0 y / decayWeight 0 y :=
    abs_le_div_decayWeight hy (by simpa using hB.residualOperator 0)
  have hF : |(P.localResidual A).omega y| ≤ r.decay 0 y / decayWeight 0 y :=
    abs_le_div_decayWeight hy (by simpa using hR.decay 0 y hy)
  simp only [strainLinearIntegrand, strainNonlinearIntegrand, hk, Fin.castSucc_zero]
  rw [hK]
  set KN := transportedKernel P.spatialRate P.numericalVelocity q y
  set Ad := advectiveDerivative (P.modifiedVelocityField ψ) (fun z ↦ q z * strainKernel z) y
  set w := q y * strainKernel y
  set tA := transportTerm (P.modifiedRemainder A W₁.omega ψ₁ .u)
    (P.modifiedRemainder A W₁.omega ψ₁ .v) P.vorticity y
  have hpi : 0 < 4 / Real.pi := by positivity
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hpi.le
  have e1 : |KN| * |W₁.omega y| ≤ E * |KN| / strainWeight 0 y :=
    calc |KN| * |W₁.omega y| ≤ |KN| * (E / strainWeight 0 y) := by gcongr
      _ = E * |KN| / strainWeight 0 y := by ring
  have e2 : |Ad| * |W₁.omega y| ≤ E * bf.strainTransportBound k y / strainWeight 0 y := by
    have hr : 0 ≤ bf.strainTransportBound k y := (abs_nonneg _).trans hadv
    calc |Ad| * |W₁.omega y| ≤ bf.strainTransportBound k y * (E / strainWeight 0 y) :=
          mul_le_mul hadv hg (abs_nonneg _) hr
      _ = _ := by ring
  have e3 : |w| * |-tA + (P.modifiedNonlinearTerm W₂ ψ).omega y +
        (P.localResidual A).omega y - (P.localResidualOperator R W₂).omega y| ≤
      |w| * (|partialDerivWithin 0 P.vorticity {z | 0 ≤ z 1} y| *
          bf.velocityBound .u y +
        |partialDerivWithin 1 P.vorticity {z | 0 ≤ z 1} y| * bf.velocityBound .v y) +
      |w| * ((r.decay 0 y + bf.finiteRankNonlinear 0 y + bf.residualOperator 0 y) /
        decayWeight 0 y) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have habs : |-tA + (P.modifiedNonlinearTerm W₂ ψ).omega y +
        (P.localResidual A).omega y - (P.localResidualOperator R W₂).omega y| ≤
        |tA| + |(P.modifiedNonlinearTerm W₂ ψ).omega y| + |(P.localResidual A).omega y| +
          |(P.localResidualOperator R W₂).omega y| := by
      calc _ ≤ |-tA + (P.modifiedNonlinearTerm W₂ ψ).omega y +
            (P.localResidual A).omega y| + |(P.localResidualOperator R W₂).omega y| :=
            abs_sub _ _
        _ ≤ |-tA + (P.modifiedNonlinearTerm W₂ ψ).omega y| +
            |(P.localResidual A).omega y| + |(P.localResidualOperator R W₂).omega y| := by
            gcongr; exact abs_add_le _ _
        _ ≤ _ := by gcongr; exact (abs_add_le _ _).trans (by rw [abs_neg])
    refine habs.trans ?_
    rw [add_div, add_div]
    linarith
  calc |(KN + Ad) * W₁.omega y + w * (-tA + (P.modifiedNonlinearTerm W₂ ψ).omega y +
        (P.localResidual A).omega y - (P.localResidualOperator R W₂).omega y)|
      ≤ |KN| * |W₁.omega y| + |Ad| * |W₁.omega y| + |w| * |-tA +
        (P.modifiedNonlinearTerm W₂ ψ).omega y + (P.localResidual A).omega y -
        (P.localResidualOperator R W₂).omega y| := by
        rw [add_mul, ← abs_mul, ← abs_mul, ← abs_mul]
        exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ _ := by
        change _ ≤ E * |KN| / strainWeight 0 y + |w| * (|partialDerivWithin 0 P.vorticity
          {z | 0 ≤ z 1} y| * bf.velocityBound .u y +
          |partialDerivWithin 1 P.vorticity {z | 0 ≤ z 1} y| * bf.velocityBound .v y) +
          (E * bf.strainTransportBound k y / strainWeight 0 y +
          |w| * ((r.decay 0 y + bf.finiteRankNonlinear 0 y + bf.residualOperator 0 y) /
            decayWeight 0 y) + 0)
        linarith

end FrozenProfile

namespace FrozenProfile

variable {P : FrozenProfile}

/-- `(4/π) |c| |⟨g, q f_*⟩| = |c| |c_ω(g q)| ≤ S γ E` from `|c| ≤ S` and `|c_ω(g q)| ≤ γ E`. -/
theorem strain_mul_pairing_le {c S γ E : ℝ} {q g : ℝ^2 → ℝ} (hc : |c| ≤ S)
    (hg : |strainAtOrigin (fun y ↦ g y * q y)| ≤ γ * E) :
    4 / Real.pi * (|c| * |strainPairing q g|) ≤ γ * S * E := by
  have h : 4 / Real.pi * |strainPairing q g| = |strainAtOrigin (fun y ↦ g y * q y)| := by
    rw [strainAtOrigin_mul_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
  have hγ : 0 ≤ γ * E := (abs_nonneg _).trans hg
  calc 4 / Real.pi * (|c| * |strainPairing q g|) = |c| * (4 / Real.pi * |strainPairing q g|) := by
        ring
    _ ≤ S * (γ * E) := by rw [h]; exact mul_le_mul hc hg (abs_nonneg _) ((abs_nonneg _).trans hc)
    _ = γ * S * E := by ring



end FrozenProfile

namespace FrozenProfile

variable {P : FrozenProfile}

/-- **The pointwise bound of the forcing of `⟨η₁, q f_*⟩`** after the integration by parts: on the
quadrant, `(4/π) |div(b q f_*) η₁ + q f_* (-ū^N_x η₁ + Rest₂)|`, with `Rest₂` the non-transport
terms of `G₂` (`strainForcing_one_eq`), is at most the sum of the linear and nonlinear
integrands of the budgets. -/
theorem abs_forcingIntegrand_one_le {A : VelocityApproximation} {r : ResidualBudget}
    {bf : ForcingBudget} (hR : ResidualCertificates P A r)
    (hc : A.IsRemainderBound bf.vorticityVelocity) {W₁ W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} {W₀ : PerturbationState} (hW₀ : W₀.omega = W₁.omega)
    (hE : energy₃ W₀ ≤ ENNReal.ofReal energyThreshold)
    (hω₁ : IsTangentiallyOdd W₁.omega) (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {k : Fin 4}
    (hk : strainComponent k = 1) {y : ℝ^2} (hy : y ∈ quadrant)
    (hη : |W₁.eta y| ≤ energyThreshold / strainWeight 1 y)
    (hξ : |W₁.xi y| ≤ energyThreshold / strainWeight 2 y)
    (hB : bf.Dominates P A W₂ R ψ y) :
    4 / Real.pi * |transportedKernel P.spatialRate (P.totalVelocityField ψ) (strainCutoff k) y *
        W₁.eta y + strainCutoff k y * strainKernel y *
        (-P.numericalVelocityDeriv 0 0 y * W₁.eta y +
          (-P.numericalVelocityDeriv 0 1 y * W₁.xi y -
            transportTerm (P.modifiedRemainder A W₁.omega ψ₁ .u)
              (P.modifiedRemainder A W₁.omega ψ₁ .v) P.state.eta y -
            P.modifiedRemainder A W₁.omega ψ₁ .ux y * P.state.eta y -
            P.modifiedRemainder A W₁.omega ψ₁ .vx y * P.state.xi y -
            (P.modifiedVelocity ψ .ux y - P.modifiedStrain ψ) * W₁.eta y -
            P.modifiedVelocity ψ .vx y * W₁.xi y +
            (P.modifiedNonlinearTerm W₂ ψ).eta y + (P.localResidual A).eta y -
            (P.localResidualOperator R W₂).eta y))| ≤
      P.strainLinearIntegrand bf k y + strainNonlinearIntegrand r bf k y := by
  simp only [strainLinearIntegrand, strainNonlinearIntegrand, hk, Fin.castSucc_one,
    one_ne_zero, ↓reduceIte]
  set q := strainCutoff k
  set E : ℝ := (energyThreshold : ℝ)
  have hE0 : 0 ≤ E := by norm_num [E, energyThreshold]
  have hK : transportedKernel P.spatialRate (P.totalVelocityField ψ) q y =
      transportedKernel P.spatialRate P.numericalVelocity q y +
        advectiveDerivative (P.modifiedVelocityField ψ) (fun z ↦ q z * strainKernel z) y :=
    transportedKernel_add _ _ _ _ _
  have hadv : |advectiveDerivative (P.modifiedVelocityField ψ) (fun z ↦ q z * strainKernel z) y| ≤
      bf.strainTransportBound k y := abs_advectiveDerivative_strainKernel_le k hy hB
  have hω₀ : IsTangentiallyOdd W₀.omega := hW₀ ▸ hω₁
  have hψ₀ : IsHalfPlaneStream W₀.omega ψ₁ := hW₀ ▸ hψ₁
  have hUA := abs_transportTerm_modifiedRemainder_le hc hω₀ hψ₀ hE hy hB P.state.eta
  have hux := abs_modifiedRemainder_le hc hω₀ hψ₀ hE hy hB .ux
  have hvx := abs_modifiedRemainder_le hc hω₀ hψ₀ hE hy hB .vx
  rw [hW₀] at hUA hux hvx
  have hg0 := hB.strainFreeGradient.1
  have hg1 := hB.strainFreeGradient.2.1
  have hNW : |(P.modifiedNonlinearTerm W₂ ψ).eta y| ≤
      bf.finiteRankNonlinear 1 y / decayWeight 1 y :=
    abs_le_div_decayWeight hy (by simpa using hB.finiteRankNonlinear 1)
  have hRo : |(P.localResidualOperator R W₂).eta y| ≤
      bf.residualOperator 1 y / decayWeight 1 y :=
    abs_le_div_decayWeight hy (by simpa using hB.residualOperator 1)
  have hF : |(P.localResidual A).eta y| ≤ r.decay 1 y / decayWeight 1 y :=
    abs_le_div_decayWeight hy (by simpa using hR.decay 1 y hy)
  rw [hK]
  set KN := transportedKernel P.spatialRate P.numericalVelocity q y
  set Ad := advectiveDerivative (P.modifiedVelocityField ψ) (fun z ↦ q z * strainKernel z) y
  set w := q y * strainKernel y
  set tA := transportTerm (P.modifiedRemainder A W₁.omega ψ₁ .u)
    (P.modifiedRemainder A W₁.omega ψ₁ .v) P.state.eta y
  set ux := P.numericalVelocityDeriv 0 0 y
  set vx := P.numericalVelocityDeriv 0 1 y
  set Aux := P.modifiedRemainder A W₁.omega ψ₁ .ux y
  set Avx := P.modifiedRemainder A W₁.omega ψ₁ .vx y
  set Gu := P.modifiedVelocity ψ .ux y - P.modifiedStrain ψ
  set Gv := P.modifiedVelocity ψ .vx y
  set NW := (P.modifiedNonlinearTerm W₂ ψ).eta y
  set Fl := (P.localResidual A).eta y
  set Ro := (P.localResidualOperator R W₂).eta y
  have hpi : 0 < 4 / Real.pi := by positivity
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hpi.le
  have hr : 0 ≤ bf.strainTransportBound k y := (abs_nonneg _).trans hadv
  have e1 : |(KN - ux * w) * W₁.eta y| ≤ E * |KN - ux * w| / strainWeight 1 y := by
    rw [abs_mul]
    calc |KN - ux * w| * |W₁.eta y| ≤ |KN - ux * w| * (E / strainWeight 1 y) := by gcongr
      _ = _ := by ring
  have e2 : |Ad * W₁.eta y| ≤ E * bf.strainTransportBound k y / strainWeight 1 y := by
    rw [abs_mul]
    calc |Ad| * |W₁.eta y| ≤ bf.strainTransportBound k y * (E / strainWeight 1 y) :=
          mul_le_mul hadv hη (abs_nonneg _) hr
      _ = _ := by ring
  have e3 : |w * (-vx * W₁.xi y)| ≤ E * (|w| * |vx|) / strainWeight 2 y := by
    calc |w * (-vx * W₁.xi y)| = |w| * (|vx| * |W₁.xi y|) := by
          rw [abs_mul w, abs_mul (-vx), abs_neg]
      _ ≤ |w| * (|vx| * (E / strainWeight 2 y)) := by gcongr
      _ = _ := by ring
  have e4 : |w * (-tA - Aux * P.state.eta y - Avx * P.state.xi y)| ≤
      |w| * (|partialDerivWithin 0 P.state.eta {z | 0 ≤ z 1} y| *
          bf.velocityBound .u y +
        |partialDerivWithin 1 P.state.eta {z | 0 ≤ z 1} y| * bf.velocityBound .v y +
        |P.state.eta y| * bf.velocityBound .ux y +
        |P.state.xi y| * bf.velocityBound .vx y) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |Aux * P.state.eta y| ≤ |P.state.eta y| * bf.velocityBound .ux y := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hux (abs_nonneg _)
    have h2 : |Avx * P.state.xi y| ≤ |P.state.xi y| * bf.velocityBound .vx y := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hvx (abs_nonneg _)
    calc |-tA - Aux * P.state.eta y - Avx * P.state.xi y|
        ≤ |tA| + |Aux * P.state.eta y| + |Avx * P.state.xi y| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact (abs_sub _ _).trans (by rw [abs_neg])
      _ ≤ _ := by linarith
  have e5 : |w * (-(Gu * W₁.eta y) - Gv * W₁.xi y)| ≤
      |w| * (E * bf.strainFreeGradient 0 y / strainWeight 1 y +
        E * bf.strainFreeGradient 1 y / strainWeight 2 y) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hg0' : 0 ≤ bf.strainFreeGradient 0 y := (abs_nonneg _).trans hg0
    have hg1' : 0 ≤ bf.strainFreeGradient 1 y := (abs_nonneg _).trans hg1
    calc |-(Gu * W₁.eta y) - Gv * W₁.xi y| ≤ |Gu| * |W₁.eta y| + |Gv| * |W₁.xi y| := by
          rw [← abs_mul, ← abs_mul]
          exact (abs_sub _ _).trans (by rw [abs_neg])
      _ ≤ bf.strainFreeGradient 0 y * (E / strainWeight 1 y) +
          bf.strainFreeGradient 1 y * (E / strainWeight 2 y) :=
          add_le_add (mul_le_mul hg0 hη (abs_nonneg _) hg0') (mul_le_mul hg1 hξ (abs_nonneg _) hg1')
      _ = _ := by ring
  have e6 : |w * (NW + Fl - Ro)| ≤
      |w| * ((r.decay 1 y + bf.finiteRankNonlinear 1 y + bf.residualOperator 1 y) /
        decayWeight 1 y) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [add_div, add_div]
    calc |NW + Fl - Ro| ≤ |NW| + |Fl| + |Ro| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by linarith
  have hsum : (KN + Ad) * W₁.eta y + w * (-ux * W₁.eta y + (-vx * W₁.xi y - tA -
      Aux * P.state.eta y - Avx * P.state.xi y - Gu * W₁.eta y - Gv * W₁.xi y + NW + Fl - Ro)) =
      (KN - ux * w) * W₁.eta y + Ad * W₁.eta y + w * (-vx * W₁.xi y) +
        w * (-tA - Aux * P.state.eta y - Avx * P.state.xi y) +
        w * (-(Gu * W₁.eta y) - Gv * W₁.xi y) + w * (NW + Fl - Ro) := by ring
  rw [hsum]
  calc |(KN - ux * w) * W₁.eta y + Ad * W₁.eta y + w * (-vx * W₁.xi y) +
        w * (-tA - Aux * P.state.eta y - Avx * P.state.xi y) +
        w * (-(Gu * W₁.eta y) - Gv * W₁.xi y) + w * (NW + Fl - Ro)|
      ≤ |(KN - ux * w) * W₁.eta y| + |Ad * W₁.eta y| + |w * (-vx * W₁.xi y)| +
        |w * (-tA - Aux * P.state.eta y - Avx * P.state.xi y)| +
        |w * (-(Gu * W₁.eta y) - Gv * W₁.xi y)| + |w * (NW + Fl - Ro)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact abs_add_le _ _
    _ ≤ _ := by
        linarith

end FrozenProfile

/-! ### The strain of `ω₁`, Part I (5.82) -/

/-- The cutoff `χ_ode` takes values in `[0, 1]`. -/
theorem odeCutoff_mem_Icc (y : ℝ^2) : odeCutoff y ∈ Icc (0 : ℝ) 1 := by
  unfold odeCutoff
  set a := Real.smoothTransition ((y 0 - (odeCutoffScale 0 : ℝ)) / odeCutoffScale 0)
  set b := Real.smoothTransition ((y 1 - (odeCutoffScale 1 : ℝ)) / odeCutoffScale 1)
  have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
  have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]

/-- **The bound `|c_ω(ω₁)| ≤ μ₅ E` of Part I (5.82) from its two inputs**: if
`|c_ω(ω₁ χ_ode)| ≤ μ₅₁ E` and `|ω₁| ≤ E / φ_{M,1}` on the quadrant, then `|c_ω(ω₁)| ≤ μ₅ E`, since
the certificate bounds the integral of `E/φ_{M,1}` against the strain kernel on the support of
`1 - χ_ode` by `μ₅ - μ₅₁`. The strain integrand `f_* ω₁` must be integrable. Both inputs are
components of `E₄`, and of the modified energy `E_{4,m}` of 3D Euler. -/
theorem StrainBounds.abs_strainAtOrigin_le_of_bounds {P : FrozenProfile}
    {D : FiniteRankData} {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget}
    {bt : SpaceTimeBudget D} {bf : ForcingBudget} (hS : StrainBounds P D lbar bs br bt bf)
    {ω : ℝ^2 → ℝ} {E : ℝ} (hE0 : 0 ≤ E)
    (h1 : |strainAtOrigin (fun y ↦ ω y * odeCutoff y)| ≤ scalarScale 0 * E)
    (hpt : ∀ y ∈ quadrant, |ω y| ≤ E / strainWeight 0 y)
    (hint : IntegrableOn (fun y ↦ strainKernel y * ω y) quadrant) :
    |strainAtOrigin ω| ≤ vorticityStrainScale * E := by
  have hm := isOpen_quadrant.measurableSet
  have hχ : IntegrableOn (fun y ↦ strainKernel y * (ω y * odeCutoff y)) quadrant := by
    refine IntegrableOn.congr_fun (hint.mul_bdd (c := 1)
      continuous_odeCutoff.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_))
      (fun y _ ↦ by ring) hm
    rw [Real.norm_eq_abs, abs_of_nonneg (odeCutoff_mem_Icc y).1]
    exact (odeCutoff_mem_Icc y).2
  have hsub : strainAtOrigin ω = strainAtOrigin (fun y ↦ ω y * odeCutoff y) +
      -(4 / Real.pi) * ∫ y in quadrant, strainKernel y * (ω y * (1 - odeCutoff y)) := by
    unfold strainAtOrigin
    have : (fun y ↦ strainKernel y * (ω y * (1 - odeCutoff y))) =
        fun y ↦ strainKernel y * ω y - strainKernel y * (ω y * odeCutoff y) := by
      funext y; ring
    rw [this, integral_sub hint hχ]
    ring
  have hrest : IntegrableOn (fun y ↦ strainKernel y * (ω y * (1 - odeCutoff y)))
      quadrant := (hint.sub hχ).congr_fun (fun y _ ↦ by simp only [Pi.sub_apply]; ring) hm
  have h2 := ofReal_abs_setIntegral_le hm (hrest.const_mul (4 / Real.pi))
    (B := fun y ↦ E * (4 / Real.pi * ((1 - odeCutoff y) * strainKernel y) / strainWeight 0 y))
    fun y hy ↦ by
      have hk : 0 ≤ strainKernel y := by
        unfold strainKernel; have := hy.1; have := hy.2; positivity
      have hχ1 := odeCutoff_mem_Icc y
      have hg := hpt y hy
      have hφ := strainWeight_pos 0 hy
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi), abs_mul, abs_mul,
        abs_of_nonneg hk, abs_of_nonneg (sub_nonneg.2 hχ1.2)]
      calc 4 / Real.pi * (strainKernel y * (|ω y| * (1 - odeCutoff y)))
          ≤ 4 / Real.pi * (strainKernel y * (E / strainWeight 0 y * (1 - odeCutoff y))) := by
            gcongr; linarith [hχ1.2]
        _ = _ := by ring
  rw [integral_const_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)] at h2
  have hlin : ∫⁻ y in quadrant, ENNReal.ofReal
      (E * (4 / Real.pi * ((1 - odeCutoff y) * strainKernel y) / strainWeight 0 y)) ≤
      ENNReal.ofReal (E * (vorticityStrainScale - scalarScale 0)) := by
    have hμ : (0 : ℝ) ≤ vorticityStrainScale - scalarScale 0 := by
      norm_num [vorticityStrainScale, scalarScale]
    simp_rw [ENNReal.ofReal_mul hE0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hS.cutoff_le
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by
    have : (0 : ℝ) ≤ vorticityStrainScale - scalarScale 0 := by
      norm_num [vorticityStrainScale, scalarScale]
    positivity)).1 (h2.trans hlin)
  rw [hsub]
  calc |strainAtOrigin (fun y ↦ ω y * odeCutoff y) +
        -(4 / Real.pi) * ∫ y in quadrant, strainKernel y * (ω y * (1 - odeCutoff y))|
      ≤ |strainAtOrigin (fun y ↦ ω y * odeCutoff y)| +
        4 / Real.pi * |∫ y in quadrant, strainKernel y * (ω y * (1 - odeCutoff y))| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
    _ ≤ scalarScale 0 * E + E * (vorticityStrainScale - scalarScale 0) := add_le_add h1 h3
    _ = vorticityStrainScale * E := by ring

/-- **The bound `|c_ω(ω₁)| ≤ μ₅ E₄` of Part I (5.82)**, from `|c_ω(ω₁ χ_ode)| ≤ μ₅₁ E₄` and the
pointwise estimate `|ω₁| ≤ E₃ / φ_{M,1}` on the support of `1 - χ_ode`, whose integral the
certificate bounds by `μ₅ - μ₅₁`. The strain integrand `f_* ω₁` must be integrable. -/
theorem StrainBounds.abs_strainAtOrigin_le {P : FrozenProfile} {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hS : StrainBounds P D lbar bs br bt bf)
    {W₁ W : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E) (hE : energy₄ W₁ W ≤ ENNReal.ofReal E)
    (hint : IntegrableOn (fun y ↦ strainKernel y * W₁.omega y) quadrant) :
    |strainAtOrigin W₁.omega| ≤ vorticityStrainScale * E :=
  hS.abs_strainAtOrigin_le_of_bounds hE0 (abs_scalarFunctional_le hE0 hE 0)
    (fun y hy ↦ by
      simpa only [PerturbationState.component_zero] using
        abs_le_div_strainWeight hE0 ((le_max_left _ _).trans hE) 0 hy) hint

namespace FrozenProfile

variable {P : FrozenProfile}

/-- A single envelope of the physical transported kernel and signed remaining forcing
bounds either scalar pairing, including the uncut rows. Regularity supplies integration
by parts; the point multiplier is paid once, outside the integral. -/
theorem Spec.abs_strainForcing_le_of_joint_envelope (hP : P.Spec) {A : VelocityApproximation}
    {W₁ W W₂ R : PerturbationState} {ψ₁ ψ rest envelope : ℝ^2 → ℝ} {k : Fin 4} {j : Fin 2}
    {price point : ℝ} (hI : P.IsStrainRegular A W₁ W W₂ R ψ₁ ψ (strainCutoff k) j)
    (hsplit : let q := strainCutoff k; let g := W₁.component j.castSucc
      ∀ y ∈ quadrant, q y * strainKernel y * P.strainForcing A W₁ W W₂ R ψ₁ ψ j y =
        q y * strainKernel y * (-advectiveDerivative (fun z ↦ P.spatialRate • z +
          P.totalVelocityField ψ z) g y) + P.modifiedStrain ψ * (q y * strainKernel y * g y) +
          q y * strainKernel y * rest y)
    (hbound : let q := strainCutoff k; let g := W₁.component j.castSucc
      ∀ y ∈ quadrant, 4 / Real.pi * |transportedKernel P.spatialRate (P.totalVelocityField ψ) q y *
        g y + q y * strainKernel y * rest y| ≤ envelope y)
    (hcost : (∫⁻ y in quadrant, ENNReal.ofReal (envelope y)) + ENNReal.ofReal point ≤
      ENNReal.ofReal price)
    (hpoint : 4 / Real.pi * (|P.modifiedStrain ψ| *
      |strainPairing (strainCutoff k) (W₁.component j.castSucc)|) ≤ point) (hp : 0 ≤ price) :
    4 / Real.pi * |strainPairing (strainCutoff k) (P.strainForcing A W₁ W W₂ R ψ₁ ψ j)| ≤
      price := by
  have hibp := strainPairing_transport_eq (c := P.spatialRate) (V := P.totalVelocityField ψ)
    (q := strainCutoff k) (g := W₁.component j.castSucc) hI.contDiffOn
    (contDiff_strainCutoff k).contDiffOn
    (P.contDiffOn_totalVelocityField hP hI.stream)
    (fun y hy ↦ P.divergence_totalVelocityField hP hI.stream hy) hI.transport hI.kernel
    hI.majorant
  exact abs_strainPairing_le_of_joint_envelope hI.forcing hI.transport hI.pairing hI.kernel
    hsplit hibp hbound hcost hpoint hp

/-- Both strain components obey the same integrated budget: integrate the transport term by
parts, control the common strain multiplier, and apply the component's pointwise forcing bound. -/
theorem Spec.abs_strainPairing_strainForcing_le (hP : P.Spec) {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hR : ResidualCertificates P D.approx br)
    (hSc : StrainBounds P D lbar bs br bt bf)
    (hc : D.approx.IsRemainderBound bf.vorticityVelocity)
    {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hS : IsSplitState P D.approx W₁ W W₂ ψ₁ ψ)
    (hB : ∀ y ∈ quadrant, bf.Dominates P D.approx W₂ R ψ y)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold) {k : Fin 4}
    {j : Fin 2} (hk : strainComponent k = j)
    (hγ : |strainAtOrigin (fun y ↦ W₁.component j.castSucc y * strainCutoff k y)| ≤
      strainEnergyScale k * energyThreshold)
    (hI : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ (strainCutoff k) j) :
    4 / Real.pi * |strainPairing (strainCutoff k) (P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ j)| ≤
      bs.strainLinear k + bs.strainNonlinear k := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE₃ : energy₃ W₁ ≤ ENNReal.ofReal energyThreshold := (le_max_left _ _).trans hE
  have hstrain := P.abs_modifiedStrain_le hS.strain
    (hP.streamStrain_poissonErrorStream.trans hP.poissonStrain_eq.symm) hE hE0
  let q := strainCutoff k
  let g := W₁.component j.castSucc
  have integrate {rest : ℝ^2 → ℝ}
      (split : ∀ y ∈ quadrant, q y * strainKernel y * P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ j y =
        q y * strainKernel y * (-advectiveDerivative (fun z ↦ P.spatialRate • z +
          P.totalVelocityField ψ z) g y) + P.modifiedStrain ψ * (q y * strainKernel y * g y) +
          q y * strainKernel y * rest y)
      (bound : ∀ y ∈ quadrant, 4 / Real.pi * |transportedKernel P.spatialRate
          (P.totalVelocityField ψ) q y * g y + q y * strainKernel y * rest y| ≤
        P.strainLinearIntegrand bf k y + strainNonlinearIntegrand br bf k y) :
      4 / Real.pi * |strainPairing q (P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ j)| ≤
        bs.strainLinear k + bs.strainNonlinear k :=
    hP.abs_strainForcing_le_of_joint_envelope hI split
      (fun y hy ↦ (bound y hy).trans (add_le_add (le_max_left _ 0) le_rfl)) (hSc.joint_le k)
      (strain_mul_pairing_le hstrain hγ) (hSc.strainTotal_nonneg k)
  fin_cases j
  · refine integrate (fun y hy ↦ ?_) (fun y hy ↦
      abs_forcingIntegrand_zero_le hR hc hE₃ hS.odd hS.stream hk hy (hB y hy))
    change q y * strainKernel y * P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ 0 y = _
    rw [P.strainForcing_zero_eq D.approx hS hy]
    dsimp [g, q]
    ring
  · refine integrate (fun y hy ↦ ?_) (fun y hy ↦ abs_forcingIntegrand_one_le hR hc rfl hE₃
      hS.odd hS.stream hk hy (abs_le_div_strainWeight hE0 hE₃ 1 hy)
      (abs_le_div_strainWeight hE0 hE₃ 2 hy) (hB y hy))
    change q y * strainKernel y * P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ 1 y = _
    rw [P.strainForcing_one_eq D.approx hS hy]
    dsimp [g, q]
    ring

section Components

variable (hP : P.Spec) {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hR : ResidualCertificates P D.approx br)
    (hSc : StrainBounds P D lbar bs br bt bf)
    (hc : D.approx.IsRemainderBound bf.vorticityVelocity)
    {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hS : IsSplitState P D.approx W₁ W W₂ ψ₁ ψ)
    (hB : ∀ y ∈ quadrant, bf.Dominates P D.approx W₂ R ψ y)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold) {k : Fin 4}
include hP hR hSc hc hS hB hE

/-- **The strain budgets of `ω₁`**, Part I, Appendix D.1: for the weights `q = χ_ode` (budget 0)
and `q = 1` (budget 3), under `E₃(W₁) ≤ E_*`, `|c_ω(ω₁ q)| ≤ γ E_*`, the certificates and the
tables, `(4/π) |⟨G₁, q f_*⟩| ≤ Γ_k + N_k`. This is the bound of the forcing of two of the strain
scalars. Proof: the split `strainForcing_zero_eq`, the integration by parts of the transport,
the pointwise bound `abs_forcingIntegrand_zero_le` and `abs_strainPairing_le_of_split`. -/
theorem Spec.abs_strainPairing_strainForcing_zero_le
    (hk : strainComponent k = 0)
    (hγ : |strainAtOrigin (fun y ↦ W₁.omega y * strainCutoff k y)| ≤
      strainEnergyScale k * energyThreshold)
    (hI : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ (strainCutoff k) 0) :
    4 / Real.pi * |strainPairing (strainCutoff k) (P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ 0)| ≤
      bs.strainLinear k + bs.strainNonlinear k :=
  hP.abs_strainPairing_strainForcing_le hR hSc hc hS hB hE hk hγ hI

/-- **The strain budgets of `η₁`**, Part I, Appendix D.1: for the weights `q = χ_ode` (budget 1)
and `q = 1` (budget 2), under `E₃(W₁) ≤ E_*`, `|c_ω(η₁ q)| ≤ γ E_*`, the certificates and the
tables, `(4/π) |⟨G₂, q f_*⟩| ≤ Γ_k + N_k`. Proof: as for `ω₁`, with `strainForcing_one_eq` and
`abs_forcingIntegrand_one_le`. -/
theorem Spec.abs_strainPairing_strainForcing_one_le
    (hk : strainComponent k = 1)
    (hγ : |strainAtOrigin (fun y ↦ W₁.eta y * strainCutoff k y)| ≤
      strainEnergyScale k * energyThreshold)
    (hI : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ (strainCutoff k) 1) :
    4 / Real.pi * |strainPairing (strainCutoff k) (P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ 1)| ≤
      bs.strainLinear k + bs.strainNonlinear k :=
  hP.abs_strainPairing_strainForcing_le hR hSc hc hS hB hE hk hγ hI

end Components

end FrozenProfile

end Boussinesq.BoundaryBlowup
