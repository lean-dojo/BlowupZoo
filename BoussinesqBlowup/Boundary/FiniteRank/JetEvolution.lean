/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
public import BoussinesqBlowup.Boundary.FiniteRank.NearField
public import BoussinesqBlowup.Boundary.FiniteRank.RemainderBound
public import BoussinesqBlowup.Boundary.FiniteRank.Representation
import PDE.Analysis.Evolution.FiniteRankResponse.Discontinuous
import PDE.Analysis.Evolution.ODE.Linear.OffCountable
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.WordBounds

/-!
# The vanishing of the jets of `W₁`

## Motivation

Why do `W₁` and its derivatives up to order two vanish at the origin at every time? The weights
of the energy `E₄` are singular at the origin, and both the continuity of `E₄` in time and the
bound `|W₁| ≤ C min(x₁ |x|², 1)` rest on this vanishing. This module proves it for the split
`W = W₁ + Ŵ₂` of a normalized rescaled solution: the dynamic part of Part I, Lemma 4.7 (step 2 of
the outline, the finite-rank split; the results are used in steps 3 and 4; question `bb-steps`).

## The idea

For the energy component `W₁` of the split `W = W₁ + Ŵ₂` of a normalized rescaled solution
(Part I (4.21)), the jets `∇ʲ W₁(t, 0)`, `j ≤ 2`, vanish for all `t ∈ [0, t₀]`, as limits from the
open upper half-plane. The mechanism is a linear ordinary differential equation for the jets at
the origin, with zero initial data.

By the symmetry, the only jets of order at most two of `W₁(t)` that need not vanish are
`ω₁_x(0)`, `η₁_x(0)` and `J(W₁) = (ω₁_xy(0), η₁_xy(0), ξ₁_xx(0))` (Part I (4.22a)). Each of them
is the jet of `W(t)` minus the jet of `Ŵ₂(t)`.

* The first-order jets of `Ŵ₂(t)` vanish because those of the modes do
  (`partialDeriv_remainderField_eq_zero`); those of `W(t)` are `ω_x(t, 0) - ω̄_x(0)` and
  `θ_xx(t, 0) - θ̄_xx(0)`, which are constant by the normalization (Part I (2.9)) and vanish at
  `t = 0` because a finite energy `E₁(W(0))` forces `W(0) = o(|x|²)` on the quadrant
  (`tendsto_jets_perturbation_zero`).
* The second-order jets of `Ŵ₂(t)` are the Duhamel integrals `∑_m ∫₀ᵗ a_m(r) κ_m(t - r) dr` of the
  jet kernels of the modes (`jet_remainderField`). Since the kernels have no stopping jump and
  satisfy the jet equation of the linearized operator (`FiniteRank/KernelJets.lean`),
  `d/dt J(Ŵ₂) = c_ω(ω₁) v + a_{nl}(W) + M J(Ŵ₂) + c_ω(ω̂₂) v` (`hasDerivAt_remainderJet`), with
  `M = [[λ₁, 1, 0], [0, λ₂, 0], [0, 0, λ₂]]`, `λ₁ = c̄_ω - 2 c̄_l`,
  `λ₂ = 2 c̄_ω - 2 c̄_l - ū_x(0)` and `v = (ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`: the strain mode
  starts from `v`, the velocity modes from zero and the nonlinear modes from the unit vectors.
* The jets of the solution satisfy the equations of `Boussinesq.HasOriginJetEvolutionAt` of
  PDEAtlas; with the normalization and the strain `c_ω(ω) = u_x(t, 0) - ū_x(0)`
  (`strainAtOrigin_perturbation_omega`) they give `d/dt J(W) = M J(W) + c_ω(ω) v + a_{nl}(W)`
  (`hasDerivAt_perturbationJets`), Part II (3.28).
* Since `c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂)`, `J(W₁) = J(W) - J(Ŵ₂)` solves `J' = M J` off the stopping
  times with `J(0) = 0`, and the triangular system has only the zero solution
  (`PDE.Analysis.Evolution.eqOn_zero_of_hasDerivAt_off_countable`).

The vanishing is the hypothesis on the jets of `W₁` of `continuousOn_energy₄_of_separatedSolution`
and of `exists_abs_finiteRankRemainder_le`. For normalized solutions both hold without that
hypothesis (`continuousOn_energy₄_of_normalizedSolution`,
`exists_abs_finiteRankRemainder_le_of_normalizedSolution`).

## Main results

* `tendsto_iteratedFDeriv_finiteRankRemainder`: `∇ʲ W₁(t, 0) = 0` for `j ≤ 2` and all
  `t ∈ [0, t₀]`, as limits from the open upper half-plane (all normalized rescaled solutions,
  separated representations of the modes and splits on `[0, t₀]` with the hypotheses listed in
  its docstring).
* `continuousOn_energy₄_of_normalizedSolution`: `t ↦ E₄(W₁(t), W(t))` is continuous on `[0, t₀]`
  (the same scope).
* `exists_abs_finiteRankRemainder_le_of_normalizedSolution`: `|W₁(t, x)| ≤ C min(x₁ |x|², 1)` on
  the quadrant with one constant for all `t ∈ [0, t₀]` (the same scope).
* `hasDerivAt_perturbationJets`: `d/dt J(W) = M J(W) + c_ω(ω) v + a_{nl}(W)` on `(0, t₀)` (all
  normalized rescaled solutions with the evolution of the origin jets whose traces `ω_x(t, 0)`
  and `θ_xx(t, 0)` are those of the profile).
* `FiniteRankData.SeparatedSolution.hasDerivAt_remainderJet`: the jet equation of the Duhamel sum
  `Ŵ₂ = ∑_m ∫₀ᵗ a_m F̂_m` on `(0, t₀)` off the stopping times (all separated representations with
  the hypotheses of the main theorem, all coefficients continuous on `[0, t₀]`: those of the
  Boussinesq split and those of 3D Euler).
* `FiniteRankData.SeparatedSolution.partialDeriv_duhamelSum_eq_zero` and
  `FiniteRankData.SeparatedSolution.partialDeriv_remainderField_eq_zero`: a first derivative of
  the Duhamel sum vanishes at a point where that of every mode vanishes at all times, and so at
  the origin (all separated representations, all coefficients continuous on `[0, t]`).
* `strainAtOrigin_perturbation_omega`: `c_ω(ω(t)) = u_x(t, 0) - ū_x(0)` (all profiles with
  `P.Spec`, all `C³` odd vorticities with bounded support and a `C²` half-plane stream function).
* `tendsto_jets_perturbation_zero`: the perturbation at time zero and its derivatives up to order
  two tend to zero at the origin when `E₁(W(0)) < ∞` (all profiles with `P.Spec`).
* `FrozenProfile.Spec.tendsto_perturbation`: every derivative of order at most three of `W(s)`
  has a limit at the origin, the derivative of the solution minus the limit for the profile;
  `FrozenProfile.Spec.xxDerivAtOrigin_perturbation_xi`: `ξ_xx(s, 0) = η_xy(s, 0)` (all profiles
  with `P.Spec`, all `C³` vorticity and `C⁴` temperature slices).
* `FiniteRankData.duhamelSum_component_reflection`: the components of the Duhamel sum are odd,
  odd and even in `x₁` (all data with the hypothesis `SpaceTimeCertificates`, all coefficients).
* Definitions: `FiniteRankData.SeparatedSolution.toSeparatedVorticity` (the vorticity part of a
  separated representation), `FiniteRankData.SeparatedSolution.jetDuhamel` and
  `FiniteRankData.SeparatedSolution.remainderJet` (the second-order jets of the Duhamel sum), and
  `componentParity`.

## Relations

The jet kernels of the modes and their three properties (no stopping jump, the jet equation, the
initial values) are `FiniteRankData.SeparatedSolution.jumpJet_eq_zero`,
`FiniteRankData.SeparatedSolution.exists_jetKernelDeriv_eq` and `jetKernel_zero_strain`,
`jetKernel_zero_velocity`, `jetKernel_zero_nonlinear` of `FiniteRank/KernelJets.lean`. The Duhamel
sum as a finite combination of the spatial states is
`FiniteRankData.SeparatedSolution.duhamelSum_component_eq` (`FiniteRank/NearField.lean`), and its
strain is `FiniteRankData.SeparatedVorticity.strainAtOrigin_duhamelSum`
(`FiniteRank/Representation.lean`). The residual jets of the profile are those of
`FiniteRank/ProfileJets.lean`. From PDEAtlas the module uses the jet equations
`Boussinesq.HasOriginJetEvolutionAt`, the constancy of the traces
`Boussinesq.eqOn_traces_of_normalization`, the uniqueness
`PDE.Analysis.Evolution.eqOn_zero_of_hasDerivAt_off_countable`, the derivative of a Duhamel
integral `PDE.Analysis.Evolution.hasDerivAt_integral_smul_of_hasDerivWithJump` and
`PDE.tendsto_iteratedFDeriv_of_forall_word`. The last two theorems of the module are
`continuousOn_energy₄_of_separatedSolution` (`FiniteRank/NearField.lean`) and
`exists_abs_finiteRankRemainder_le` (`FiniteRank/RemainderBound.lean`) with their hypothesis on
the jets of `W₁` proved.

Later modules use the results as follows. `Stability/SplitState.lean` uses the vanishing of the
jets for `κ = 0` and `D²W(0) = D²Ŵ₂(0)` along a split (`SplitHistory.IsSplit.isSplitState`), and
`tendsto_jets_perturbation_zero` for the traces of an admissible history
(`IsAdmissibleHistory.traces_eq_profile`). `Stability/StrainComponents.lean` uses the vanishing
and the bound of `W₁` (`SplitHistory.IsSplit.continuousOn_scalarFunctional`,
`SplitHistory.IsSplit.exists_abs_remainder_le`). `Stability/FiniteRankStability.lean` uses the
continuity of `E₄` (`SplitHistory.IsSplit.continuousOn_energy`). `Stability/Characteristics.lean`
uses `hasDerivAt_perturbationJets` for the two Taylor components of the energy
(`SplitHistory.solvesAlongPaths_taylor`). `Stability/JetDefect.lean` uses
`strainAtOrigin_perturbation_omega`. For 3D Euler,
`EulerBlowup/Boundary/Stability/RemainderJets.lean` uses the jet equation of the Duhamel sum with
the modified coefficients, and `EnergyRegularity.lean`, `ForcingComparison.lean` and
`JetIdentity.lean` of that folder use the vanishing of the first jets and the parities. Only
this module uses the intermediate statements `jet_remainderField`, `hasDerivAt_jetDuhamel`,
`integral_jetKernelDeriv_eq`, `sum_coefficient_mul_jetKernel_zero`,
`jetFields_finiteRankRemainder` and `tendsto_finiteRankRemainder_word`.

## What stays open

The hypotheses of the main theorem are not proved here. The evolution of the origin jets of the
solution at positive times and the continuity of its spatial derivatives in space and time are
fields of `IsAdmissibleHistory` (`origin`, `jets`); local well-posedness provides them. The
separated representation with `C³` spatial states, with coefficients that are integrals of their
derivatives with one jump (`HasCoefficientDerivatives`) and with integrable strain integrands is
the field `FiniteRankData.Spec.separated`. The vanishing of the jets of the ranges of the
velocity modes is `FrozenProfile.Spec.originJet_modeRange_eq_zero` (`Stability/JetDefect.lean`),
from `VelocityApproximation.IsRegular.range_vanishes`, which `FiniteRankData.Spec.approximation`
(`Stability/VelocityModes.lean`) proves for the data. The properties of the approximate
solutions are the hypothesis `SpaceTimeCertificates`. The continuity in time of the
coefficients of the split is a hypothesis here (`SplitHistory.IsSplit.continuousOn_coefficient`
along a split).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Set MeasureTheory PDE PDE.Common Asymptotics IncompressibleFlow
open Boussinesq (IsSmoothToBoundary)
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped Topology Interval ENNReal

set_option linter.missingDocs true

namespace FiniteRankData.SeparatedSolution

variable {D : FiniteRankData} (R : D.SeparatedSolution)

/-- The separated representation of the vorticity components, when the strain integrands of the
spatial states are integrable. -/
def toSeparatedVorticity
    (h : ∀ m k, IntegrableOn (fun y ↦ strainKernel y * (R.field m k).omega y) quadrant) :
    D.SeparatedVorticity where
  size := R.size
  coeff := R.coeff
  field m k := (R.field m k).omega
  omega_eq m τ := by
    rw [R.solution_eq, PerturbationState.sum_omega]
    simp only [PerturbationState.smul_omega]
  aestronglyMeasurable_coeff := R.aestronglyMeasurable_coeff
  bounded_coeff := R.bounded_coeff
  integrableOn_strain := h

variable {R} {P : FrozenProfile} {W₁ W : ℝ → PerturbationState}

/-- The jet kernel `κ_{m,j}` is a.e. strongly measurable on every `[0, T]`, as a finite combination
of the time coefficients. -/
theorem aestronglyMeasurable_jetKernel (m : D.Mode) (j : Fin 3) (T : ℝ) :
    AEStronglyMeasurable (R.jetKernel m j) (volume.restrict (Icc 0 T)) := by
  unfold jetKernel
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    (R.aestronglyMeasurable_coeff m k T).const_mul _

/-- The jet kernel `κ_{m,j}` is bounded on every `[0, T]`. Proof: the bound is `∑_k
|∂^{w_j}(G_{mk})_j(0)| M_k`, where `M_k` bounds the time coefficient `φ_{mk}` on `[0, T]`. -/
theorem bounded_jetKernel (m : D.Mode) (j : Fin 3) (T : ℝ) :
    ∃ M, ∀ s ∈ Icc 0 T, |R.jetKernel m j s| ≤ M := by
  choose M hM using fun k ↦ R.bounded_coeff m k T
  refine ⟨∑ k, |R.fieldJet m k j| * M k, fun s hs ↦ ?_⟩
  unfold jetKernel
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM k s hs) (abs_nonneg _)

/-- The coefficients `C_{mk}(t)` against fixed numbers are the Duhamel integral of the
combination of the time coefficients. -/
theorem remainderCoeff_sum_mul {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (m : D.Mode) (X : Fin (R.size m) → ℝ) :
    ∑ k, R.remainderCoeff a m k t * X k = ∫ r in 0..t, a m r * ∑ k, X k * R.coeff m k (t - r) := by
  have hint : ∀ k ∈ Finset.univ, IntervalIntegrable
      (fun r ↦ a m r * R.coeff m k (t - r) * X k) volume 0 t :=
    fun k _ ↦ (intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) (ha m)).mul_const _
  simp only [remainderCoeff, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

variable (R) in
/-- The Duhamel integral `∫₀ᵗ a_m(r) κ_{m,j}(t - r) dr` of a jet kernel with the coefficients
`a`. -/
def jetDuhamel (a : D.Mode → ℝ → ℝ) (m : D.Mode) (j : Fin 3) (t : ℝ) : ℝ :=
  ∫ r in 0..t, a m r * R.jetKernel m j (t - r)

/-- **The jets of the Duhamel sum are the Duhamel integrals of the jet kernels**, for coefficient
functions continuous on `[0, t]`. -/
theorem jet_remainderField (hfield : ∀ m k j, ContDiff ℝ 2 ((R.field m k).component j))
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) :
    iteratedPartialDeriv (jetWord j) (R.remainderField a t j) 0 = ∑ m, R.jetDuhamel a m j t := by
  have hl : ∀ m k, ContDiff ℝ (jetWord j).length ((R.field m k).component j) := fun m k ↦
    (hfield m k j).of_le (by simp [jetWord_length])
  unfold remainderField
  rw [iteratedPartialDeriv_sum _ _ fun m _ ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul (hl m k)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedPartialDeriv_sum_mul _ _ _ fun k _ ↦ hl m k]
  dsimp only
  rw [remainderCoeff_sum_mul ht hc m]
  rfl

include R in
/-- **The first jets of the Duhamel sum vanish with those of the modes**: with a separated
representation, if `∂ᵢ` of a component of every mode vanishes at `x` at all times `τ ≥ 0`, so
does `∂ᵢ` of that component of the Duhamel sum at `t ≥ 0` for coefficients continuous on
`[0, t]`. It is the general form of the vanishing at the origin below; the modules of 3D Euler use
it with the modified coefficients. Proof: the Duhamel sum is a finite combination of the spatial
states, so its derivative at `x` is the Duhamel integral of the derivatives of the modes at `x`,
and the integrand vanishes. -/
theorem partialDeriv_duhamelSum_eq_zero {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) (i : Fin 2) {x : ℝ^2}
    (hmode : ∀ m τ, 0 ≤ τ → (∂[i] ((D.solution m τ).component j)) x = 0) :
    (∂[i] ((D.duhamelSum a t).component j)) x = 0 := by
  set I : ∀ m, Fin (R.size m) → ℝ := fun m k ↦ R.remainderCoeff a m k t
  have heq : (D.duhamelSum a t).component j =
      fun y ↦ ∑ m, ∑ k, I m k * (R.field m k).component j y :=
    R.duhamelSum_component_eq ht ha j
  have hd : ∀ m k, DifferentiableAt ℝ ((R.field m k).component j) x := fun m k ↦
    R.differentiable_field m k j x
  have hmode' : ∀ m τ, 0 ≤ τ →
      ∑ k, R.coeff m k τ * (∂[i] ((R.field m k).component j)) x = 0 := by
    intro m τ hτ
    rw [← hmode m τ hτ, R.solution_eq m τ, PerturbationState.sum_component]
    simp only [PerturbationState.smul_component]
    rw [partialDeriv_sum_smul _ _ _ (fun k _ ↦ hd m k)]
  rw [heq, partialDeriv_sum (f := fun m y ↦ ∑ k, I m k * (R.field m k).component j y) _
    (fun m _ ↦ DifferentiableAt.fun_sum fun k _ ↦ (hd m k).const_mul _)]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [partialDeriv_sum (f := fun k y ↦ I m k * (R.field m k).component j y) _
    (fun k _ ↦ (hd m k).const_mul _)]
  simp only [partialDeriv_const_mul_fun]
  have hint : ∀ k, IntervalIntegrable (fun r ↦ a m r * R.coeff m k (t - r))
      MeasureTheory.volume 0 t := fun k ↦ intervalIntegrable_mul_kernel ht
        (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) (ha m)
  calc ∑ k, I m k * (∂[i] ((R.field m k).component j)) x
      = ∑ k, ∫ r in 0..t, a m r * R.coeff m k (t - r) *
          (∂[i] ((R.field m k).component j)) x := by
        simp only [I, remainderCoeff, intervalIntegral.integral_mul_const]
    _ = ∫ r in 0..t, ∑ k, a m r * R.coeff m k (t - r) *
          (∂[i] ((R.field m k).component j)) x :=
        (intervalIntegral.integral_finsetSum fun k _ ↦ (hint k).mul_const _).symm
    _ = ∫ r in 0..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le ht] at hr
        simp only [mul_assoc, ← Finset.mul_sum, hmode' m (t - r) (by linarith [hr.2]),
          mul_zero]
    _ = 0 := intervalIntegral.integral_zero

/-- **The first-order jets of the Duhamel sum at the origin vanish**: those of the modes vanish at
all times, for coefficient functions continuous on `[0, t]`. With the traces of the solution this
gives the vanishing of the first-order jets of `W₁`. Proof: `partialDeriv_duhamelSum_eq_zero` at
the origin, where every mode vanishes to second order (`SpaceTimeSpec.vanishes`) and is
differentiable. -/
theorem partialDeriv_remainderField_eq_zero {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {c : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (c m) (Icc 0 t)) (j : Fin 3) (a : Fin 2) :
    (∂[a] (R.remainderField c t j)) 0 = 0 := by
  rw [← R.duhamelSum_component_eq ht hc j]
  exact R.partialDeriv_duhamelSum_eq_zero ht hc j a fun m τ hτ ↦
    ((hb.vanishes m τ j hτ).eq_zero_of_two
      (((hb.regular m τ j hτ).1.differentiable (by norm_num)) 0)).2 a

/-- **The derivative of a jet Duhamel integral** at `t ∈ (0, t₀)` other than the stopping time.
The kernels have no jump (`jumpJet_eq_zero`), so
`d/dt ∫₀ᵗ a_m(r) κ(t - r) dr = a_m(t) κ(0) + ∫₀ᵗ a_m(r) κ'(t - r) dr`. -/
theorem hasDerivAt_jetDuhamel {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hR : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) {c : D.Mode → ℝ → ℝ} {t₀ : ℝ}
    (hc : ∀ m, ContinuousOn (c m) (Icc 0 t₀)) (m : D.Mode) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Ioo 0 t₀) (htT : t ≠ D.stoppingTime m) :
    HasDerivAt (R.jetDuhamel c m j)
      (c m t * R.jetKernel m j 0 + ∫ s in 0..t, c m s * R.jetKernelDeriv m j (t - s)) t := by
  choose J hJ using hR.hasDerivWithJump
  have hjump := jumpJet_eq_zero hb hR hfield hJ m j
  set a : ℝ → ℝ := fun s ↦ c m s with ha_def
  have h0t : 0 ≤ t₀ := ht.1.le.trans ht.2.le
  set ã : ℝ → ℝ := fun s ↦ a (max 0 (min s t₀)) with hã_def
  have hclamp : ∀ s ∈ Icc 0 t₀, max 0 (min s t₀) = s := fun s hs ↦ by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hã : Continuous ã := (hc m).comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    fun s ↦ ⟨le_max_left _ _, max_le h0t (min_le_right _ _)⟩
  have h := PDE.Analysis.Evolution.hasDerivAt_integral_smul_of_hasDerivWithJump
    (R.hasDerivWithJump_jetKernel hJ m j) (hb.stoppingTime_pos m) hã.continuousOn ht.1 htT
  rw [hjump] at h
  simp only [smul_eq_mul, mul_zero, ite_self, add_zero] at h
  have hint : ∀ t' ∈ Icc 0 t₀, ∀ g : ℝ → ℝ,
      ∫ s in 0..t', ã s * g (t' - s) = ∫ s in 0..t', a s * g (t' - s) := by
    intro t' ht' g
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht'.1] at hs
    simp only [ã, hclamp s ⟨hs.1, hs.2.trans ht'.2⟩]
  rw [show ã t = a t by simp only [ã, hclamp t ⟨ht.1.le, ht.2.le⟩],
    hint t ⟨ht.1.le, ht.2.le⟩] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
  exact (hint t' ⟨ht'.1.le, ht'.2.le⟩ _).symm

/-- **The jet equation under the Duhamel integral**: the derivatives of the kernels may be
replaced by the jet equation of the modes, which holds off a countable set of times. -/
theorem integral_jetKernelDeriv_eq {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hR : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hstrain : ∀ m k, IntegrableOn (fun y ↦ strainKernel y * (R.field m k).omega y) quadrant)
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    {c : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (c m) (Icc 0 t))
    (m : D.Mode) :
    (∫ s in 0..t, c m s * R.jetKernelDeriv m 0 (t - s)) =
        P.jetRateOmega * R.jetDuhamel c m 0 t + R.jetDuhamel c m 1 t +
          (∫ s in 0..t, c m s * D.kernel none m (t - s)) * mixedDerivAtOrigin P.vorticity ∧
      (∫ s in 0..t, c m s * R.jetKernelDeriv m 1 (t - s)) =
        P.jetRateTheta * R.jetDuhamel c m 1 t +
          (∫ s in 0..t, c m s * D.kernel none m (t - s)) * mixedDerivAtOrigin P.state.eta ∧
      (∫ s in 0..t, c m s * R.jetKernelDeriv m 2 (t - s)) =
        P.jetRateTheta * R.jetDuhamel c m 2 t +
          (∫ s in 0..t, c m s * D.kernel none m (t - s)) * mixedDerivAtOrigin P.state.eta := by
  -- the jet equation of the modes holds at positive times off a countable set `S`
  obtain ⟨S, hS, hode⟩ := exists_jetKernelDeriv_eq hb hR hfield hs
  set a : ℝ → ℝ := fun s ↦ c m s with ha_def
  -- the kernel `c_ω(ω̂_m)` and the jet kernels are integrable against the coefficient
  have hV := (R.toSeparatedVorticity hstrain).hasVolterraKernel
  have hiK : IntervalIntegrable (fun s ↦ a s * D.kernel none m (t - s)) volume 0 t :=
    intervalIntegrable_mul_kernel ht (hV.aestronglyMeasurable_kernel none m t)
      (hV.bounded_kernel none m t) (hc m)
  have hiJ : ∀ j, IntervalIntegrable (fun s ↦ a s * R.jetKernel m j (t - s)) volume 0 t :=
    fun j ↦ intervalIntegrable_mul_kernel ht (aestronglyMeasurable_jetKernel m j t)
      (bounded_jetKernel m j t) (hc m)
  -- for almost every `s` in `(0, t]` the time `t - s` is positive and outside `S`
  have hS' : ((fun s ↦ t - s) ⁻¹' S ∪ {t}).Countable :=
    (hS.preimage fun x y (h : t - x = t - y) ↦ by linarith).union (countable_singleton t)
  have hae : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) t → 0 < t - s ∧ t - s ∉ S := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hS'.measure_zero volume)] with s hs hsI
    simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hs
    rw [uIoc_of_le ht] at hsI
    exact ⟨sub_pos.2 (lt_of_le_of_ne hsI.2 hs.2), hs.1⟩
  have hK : (∫ s in 0..t, a s * D.kernel none m (t - s)) =
      ∫ s in 0..t, c m s * D.kernel none m (t - s) := rfl
  -- under each integral, the jet equation at the time `t - s`, then linearity of the integral
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr_ae (g := fun s ↦
      P.jetRateOmega * (a s * R.jetKernel m 0 (t - s)) + a s * R.jetKernel m 1 (t - s) +
        a s * D.kernel none m (t - s) * mixedDerivAtOrigin P.vorticity) ?_]
    · rw [intervalIntegral.integral_add (((hiJ 0).const_mul _).add (hiJ 1)) (hiK.mul_const _),
        intervalIntegral.integral_add ((hiJ 0).const_mul _) (hiJ 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      rfl
    · filter_upwards [hae] with s hs hsI
      obtain ⟨h0, hS0⟩ := hs hsI
      simp only [ha_def]
      rw [(hode m (t - s) h0 hS0).1]
      ring
  · rw [intervalIntegral.integral_congr_ae (g := fun s ↦
      P.jetRateTheta * (a s * R.jetKernel m 1 (t - s)) +
        a s * D.kernel none m (t - s) * mixedDerivAtOrigin P.state.eta) ?_]
    · rw [intervalIntegral.integral_add ((hiJ 1).const_mul _) (hiK.mul_const _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      rfl
    · filter_upwards [hae] with s hs hsI
      obtain ⟨h0, hS0⟩ := hs hsI
      simp only [ha_def]
      rw [(hode m (t - s) h0 hS0).2.1]
      ring
  · rw [intervalIntegral.integral_congr_ae (g := fun s ↦
      P.jetRateTheta * (a s * R.jetKernel m 2 (t - s)) +
        a s * D.kernel none m (t - s) * mixedDerivAtOrigin P.state.eta) ?_]
    · rw [intervalIntegral.integral_add ((hiJ 2).const_mul _) (hiK.mul_const _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      rfl
    · filter_upwards [hae] with s hs hsI
      obtain ⟨h0, hS0⟩ := hs hsI
      simp only [ha_def]
      rw [(hode m (t - s) h0 hS0).2.2]
      ring

variable (R) in
/-- The second-order jets `∂^{w_j} Ŵ₂(t)_j(0)` of the Duhamel sum `Ŵ₂ = ∑_m ∫₀ᵗ a_m F̂_m` with the
coefficients `a`. -/
def remainderJet (a : D.Mode → ℝ → ℝ) (j : Fin 3) (t : ℝ) : ℝ :=
  iteratedPartialDeriv (jetWord j) (R.remainderField a t j) 0

/-- **The initial jets of the modes against the coefficients**: for any coefficients `a_m`,
`∑_m a_m κ_{m,j}(0) = a_strain v_j + a_{nl,g(j)}` with `g = nonlinearGroup = (0, 1, 1)`: the
strain mode starts from `v = (ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`, the velocity modes from zero and
the two nonlinear modes from `(1, 0, 0)` and `(0, 1, 1)`. -/
theorem sum_coefficient_mul_jetKernel_zero (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hrange : ∀ i, (P.modeRange D.approx i).originJet = 0)
    (a : D.Mode → ℝ) (j : Fin 3) :
    ∑ m, a m * R.jetKernel m j 0 =
      a (.inl none) * ![mixedDerivAtOrigin P.vorticity,
        mixedDerivAtOrigin P.state.eta, mixedDerivAtOrigin P.state.eta] j +
        a (.inr (nonlinearGroup j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [jetKernel_zero_strain hP hb hfield, jetKernel_zero_velocity hb hfield _ (hrange _),
    jetKernel_zero_nonlinear hb hfield, mul_zero, Finset.sum_const_zero, add_zero, mul_ite,
    mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The evolution of the jets of the Duhamel sum** `Ŵ₂ = ∑_m ∫₀ᵗ a_m F̂_m` for coefficients
`a` continuous on `[0, t₀]`. At `t ∈ (0, t₀)` other than the stopping times,
`d/dt J(Ŵ₂) = a_strain v + a_{nl} + M J(Ŵ₂) + c_ω(ω̂₂) v`, with the matrix
`M = [[λ₁, 1, 0], [0, λ₂, 0], [0, 0, λ₂]]` and `v = (ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`: the jets of
the modes solve the jet equation of the linearized operator, whose strain term is the planar strain
`c_ω` of the vorticity. It is the half of the jet equation of `W₁` that comes from `Ŵ₂`; 3D Euler
uses it with the modified coefficients. Proof: the jets are sums of jet Duhamel integrals
(`jet_remainderField`) with the derivatives `a_m(t) κ_m(0) + ∫₀ᵗ a_m(s) κ_m'(t - s) ds`
(`hasDerivAt_jetDuhamel`); the initial jets give `a_strain v + a_{nl}`
(`sum_coefficient_mul_jetKernel_zero`), and the jet equation of the modes under the integral
gives the other terms (`integral_jetKernelDeriv_eq`). -/
theorem hasDerivAt_remainderJet (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hR : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hstrain : ∀ m k, IntegrableOn (fun y ↦ strainKernel y * (R.field m k).omega y) quadrant)
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hrange : ∀ i, (P.modeRange D.approx i).originJet = 0)
    {a : D.Mode → ℝ → ℝ} {t₀ : ℝ} (hc : ∀ m, ContinuousOn (a m) (Icc 0 t₀)) {t : ℝ}
    (ht : t ∈ Ioo 0 t₀) (htT : ∀ m, t ≠ D.stoppingTime m) :
    HasDerivAt (R.remainderJet a 0)
        (a (.inl none) t * mixedDerivAtOrigin P.vorticity + a (.inr (nonlinearGroup 0)) t +
          (P.jetRateOmega * R.remainderJet a 0 t + R.remainderJet a 1 t +
            strainAtOrigin (D.duhamelSum a t).omega * mixedDerivAtOrigin P.vorticity)) t ∧
      HasDerivAt (R.remainderJet a 1)
        (a (.inl none) t * mixedDerivAtOrigin P.state.eta + a (.inr (nonlinearGroup 1)) t +
          (P.jetRateTheta * R.remainderJet a 1 t +
            strainAtOrigin (D.duhamelSum a t).omega * mixedDerivAtOrigin P.state.eta)) t ∧
      HasDerivAt (R.remainderJet a 2)
        (a (.inl none) t * mixedDerivAtOrigin P.state.eta + a (.inr (nonlinearGroup 2)) t +
          (P.jetRateTheta * R.remainderJet a 2 t +
            strainAtOrigin (D.duhamelSum a t).omega * mixedDerivAtOrigin P.state.eta)) t := by
  have hct : ∀ t' ∈ Icc 0 t₀, ∀ m, ContinuousOn (a m) (Icc 0 t') := fun t' ht' m ↦
    (hc m).mono (Icc_subset_Icc_right ht'.2)
  have htI : t ∈ Icc 0 t₀ := ⟨ht.1.le, ht.2.le⟩
  -- near `t` the jets of `Ŵ₂` are the sums over the modes of the jet Duhamel integrals
  have hY : ∀ j, R.remainderJet a j =ᶠ[𝓝 t] fun t ↦ ∑ m, R.jetDuhamel a m j t := by
    intro j
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    exact jet_remainderField (fun m k j ↦ (hfield m k j).of_le (by norm_num)) ht'.1.le
      (hct t' ⟨ht'.1.le, ht'.2.le⟩) j
  have hYt : ∀ j, R.remainderJet a j t = ∑ m, R.jetDuhamel a m j t := fun j ↦
    (hY j).self_of_nhds
  -- their derivatives: the initial jets of the kernels and the integrals of the kernel derivatives
  have hD : ∀ j, HasDerivAt (fun t ↦ ∑ m, R.jetDuhamel a m j t)
      (∑ m, (a m t * R.jetKernel m j 0 +
        ∫ s in 0..t, a m s * R.jetKernelDeriv m j (t - s))) t :=
    fun j ↦ HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_jetDuhamel hb hR hfield hc m j ht (htT m)
  -- the jet equation of the modes under the integrals
  have hI := fun m ↦ integral_jetKernelDeriv_eq hb hR hfield hstrain hs ht.1.le (hct t htI) m
  have hI0 : ∀ m, _ := fun m ↦ (hI m).1
  have hI1 : ∀ m, _ := fun m ↦ (hI m).2.1
  have hI2 : ∀ m, _ := fun m ↦ (hI m).2.2
  -- the strain integrals of the modes add up to `c_ω(ω̂₂(t))`
  have hstr : ∑ m, (∫ s in 0..t, a m s * D.kernel none m (t - s)) =
      strainAtOrigin (D.duhamelSum a t).omega :=
    ((R.toSeparatedVorticity hstrain).strainAtOrigin_duhamelSum ht.1.le (hct t htI)).symm
  -- the initial jets: `v` for the strain mode, zero for the velocity modes, unit vectors otherwise
  have hinit := sum_coefficient_mul_jetKernel_zero hP hb hfield hrange (fun m ↦ a m t)
  refine ⟨?_, ?_, ?_⟩
  · refine ((hD 0).congr_of_eventuallyEq (hY 0)).congr_deriv ?_
    rw [Finset.sum_add_distrib, hinit 0]
    simp only [hI0]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hstr,
      ← hYt 0, ← hYt 1]
    simp only [Matrix.cons_val_zero]
  · refine ((hD 1).congr_of_eventuallyEq (hY 1)).congr_deriv ?_
    rw [Finset.sum_add_distrib, hinit 1]
    simp only [hI1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hstr, ← hYt 1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  · refine ((hD 2).congr_of_eventuallyEq (hY 2)).congr_deriv ?_
    rw [Finset.sum_add_distrib, hinit 2]
    simp only [hI2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hstr, ← hYt 2]
    rfl

end FiniteRankData.SeparatedSolution

/-! ### The jets of the full perturbation -/

/-- Words of coordinate derivatives of a difference on an open set. -/
private theorem eqOn_iteratedPartialDeriv_sub {U : Set (ℝ^2)} (hU : IsOpen U) {f g : ℝ^2 → ℝ}
    (l : List (Fin 2)) {k : ℕ} (hl : l.length ≤ k) (hf : ContDiffOn ℝ k f U)
    (hg : ContDiffOn ℝ k g U) :
    EqOn (iteratedPartialDeriv l (fun x ↦ f x - g x))
      (fun x ↦ iteratedPartialDeriv l f x - iteratedPartialDeriv l g x) U := by
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons i rest ih =>
    have hrest := ih (by simp at hl; omega)
    have hd : ∀ h : ℝ^2 → ℝ, ContDiffOn ℝ k h U →
        DifferentiableOn ℝ (iteratedPartialDeriv rest h) U := fun h hh ↦ by
      have := contDiffOn_iteratedPartialDeriv hU rest (m := 1)
        (hh.of_le (by simp at hl; exact_mod_cast (by omega : rest.length + 1 ≤ k)))
      exact this.differentiableOn (by norm_num)
    intro x hx
    change (∂[i] (iteratedPartialDeriv rest (fun x ↦ f x - g x))) x =
      (∂[i] (iteratedPartialDeriv rest f)) x - (∂[i] (iteratedPartialDeriv rest g)) x
    rw [eqOn_partialDeriv hU hrest i hx]
    exact eqOn_partialDeriv_sub hU (hd f hf) (hd g hg) i hx

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- The components of the profile state are `C³` up to the boundary. -/
theorem isSmoothToBoundary_state (j : Fin 3) : IsSmoothToBoundary 3 (P.state.component j) := by
  fin_cases j
  · exact hP.oddVorticity.smooth.mono (by norm_num)
  · exact (hP.evenTemperature.smooth.partialDeriv (k := 3) 0).congr P.state_eta_eqOn.symm
  · exact (hP.evenTemperature.smooth.partialDeriv (k := 3) 1).congr P.state_xi_eqOn.symm

variable {sol : VorticityStreamFields} {s : ℝ} (hωs : ContDiff ℝ 3 fun y ↦ sol.vorticity y s)
  (hθs : ContDiff ℝ 4 fun y ↦ sol.temperature y s)
include hωs hθs

/-- The components of the perturbation are `C³` up to the boundary. -/
theorem isSmoothToBoundary_perturbation (j : Fin 3) :
    IsSmoothToBoundary 3 ((perturbation P sol s).component j) :=
  ((IsSmoothToBoundary.of_contDiff (contDiff_totalState_component hωs hθs j)).sub
    (hP.isSmoothToBoundary_state j)).congr fun _ hy ↦
      (perturbation_component_eq_sub hP (hθs.differentiable (by norm_num)) hy j).symm

/-- **The origin jets of the perturbation**: every word of length at most three of
`W(s)_j = A(s)_j - W̄_j` tends to its value on the total state minus the origin limit on the
profile. The jets of `W` and of `W₁` at the origin are read off from this limit. Proof: the total
state is smooth on the plane and the profile state is `C³` up to the boundary, so both words have
limits, and on the open upper half-plane the word of the difference is the difference of the
words. -/
theorem tendsto_perturbation (j : Fin 3) (l : List (Fin 2)) (hl : l.length ≤ 3) :
    Tendsto (iteratedPartialDeriv l ((perturbation P sol s).component j)) (𝓝[upperHalfPlane] 0)
      (𝓝 (iteratedPartialDeriv l ((totalState sol s).component j) 0 -
        originLimit (iteratedPartialDeriv l (P.state.component j)))) := by
  have hst := hP.isSmoothToBoundary_state j
  have htot := contDiff_totalState_component hωs hθs j
  obtain ⟨L, hL⟩ := hst.exists_tendsto l hl
  rw [originLimit_eq_of_tendsto hL]
  refine ((Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff htot l hl).sub hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have heq : (perturbation P sol s).component j =ᶠ[𝓝 y]
      fun x ↦ (totalState sol s).component j x - P.state.component j x :=
    eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy) fun x hx ↦
      perturbation_component_eq_sub hP (hθs.differentiable (by norm_num)) hx j
  rw [(heq.iteratedPartialDeriv l).eq_of_nhds]
  exact (eqOn_iteratedPartialDeriv_sub isOpen_upperHalfPlane l hl htot.contDiffOn
    hst.contDiffOn hy).symm

/-- `ξ_xx(s, 0) = η_xy(s, 0)` for the perturbation: both are `∂ₓ∂ₓ∂ᵧ` of `θ - θ̄`. So the third
nonlinear functional is the second (`nonlinearFunctional_perturbation_group`), and the last two
directions form one mode. Proof: the derivatives `∂ₓ` and
`∂ᵧ` of `θ - θ̄` commute on the open upper half-plane, and the limits at the origin agree. -/
theorem xxDerivAtOrigin_perturbation_xi :
    xxDerivAtOrigin (perturbation P sol s).xi = mixedDerivAtOrigin (perturbation P sol s).eta := by
  have h := hP.tendsto_perturbation hωs hθs 1 [0, 1] (by norm_num)
  set Θ : ℝ^2 → ℝ := fun x ↦ sol.temperature x s - P.temperature x
  have hΘ : ContDiffOn ℝ 2 Θ upperHalfPlane :=
    ((hθs.contDiffOn.sub (hP.temperature_regular.contDiffOn.mono
      Boussinesq.upperHalfPlane_subset_closed)).of_le (by norm_num))
  have hcomm := eqOn_partialDeriv isOpen_upperHalfPlane
    (Boussinesq.eqOn_partialDeriv_comm hΘ).symm 0
  have he := eqOn_partialDeriv isOpen_upperHalfPlane (eqOn_partialDeriv isOpen_upperHalfPlane
    (PerturbationState.ofScalars_eta_eqOn (fun x ↦ sol.vorticity x s - P.vorticity x) Θ) 1) 0
  have hx := eqOn_partialDeriv isOpen_upperHalfPlane (eqOn_partialDeriv isOpen_upperHalfPlane
    (PerturbationState.ofScalars_xi_eqOn (fun x ↦ sol.vorticity x s - P.vorticity x) Θ) 0) 0
  have h' : Tendsto (∂[0] (∂[0] (perturbation P sol s).xi)) (𝓝[upperHalfPlane] 0) (𝓝 _) :=
    h.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦
      (he hy).trans ((hcomm.symm hy).trans (hx hy).symm))
  unfold xxDerivAtOrigin mixedDerivAtOrigin
  rw [originLimit_eq_of_tendsto h']
  exact (originLimit_eq_of_tendsto h).symm

/-- `a_{nl,3}(W) = a_{nl,2}(W)` for the perturbation, Part I, Appendix C.2.1, so the coefficients
of the nonlinear functionals agree on the directions of each of the two modes: the coefficient of
the mode of the direction `j` is `a_{nl,j}`. Proof: `ξ_xx(0) = η_xy(0)`
(`xxDerivAtOrigin_perturbation_xi`) and `∂_xx F̄₃(0) = ∂_xy F̄₂(0)`
(`xxDerivAtOrigin_residual_xi`). -/
theorem nonlinearFunctional_perturbation_group (j : Fin 3) :
    P.nonlinearFunctional (perturbation P sol s) (nonlinearGroup j).castSucc =
      P.nonlinearFunctional (perturbation P sol s) j := by
  refine apply_nonlinearGroup_castSucc ?_ j
  change strainAtOrigin (perturbation P sol s).omega * xxDerivAtOrigin (perturbation P sol s).xi +
      xxDerivAtOrigin P.residual.xi = strainAtOrigin (perturbation P sol s).omega *
        mixedDerivAtOrigin (perturbation P sol s).eta + mixedDerivAtOrigin P.residual.eta
  rw [hP.xxDerivAtOrigin_perturbation_xi hωs hθs, hP.xxDerivAtOrigin_residual_xi]

end FrozenProfile.Spec

/-! ### The evolution of the jets of the full perturbation -/

section Solution

variable {P : FrozenProfile} {sol : VorticityStreamFields}

/-- **The strain of the perturbation is the strain at the origin of the solution minus that of
the profile**, `c_ω(ω(t)) = u_x(t, 0) - ū_x(0)`, for a `C³` odd vorticity with bounded support
on the closed half-plane and its `C²` half-plane stream function. With the normalization it
gives the rate `c_ω(t) = c̄_ω + c_ω(ω(t))` of the solution, which is how the strain enters the jet
equation; it also gives the strain of the stream function of the perturbation
(`FrozenProfile.Spec.streamStrain_perturbationStream`). Proof: for the decaying vorticity of the
solution the strain functional is the strain of its stream function
(`IsHalfPlaneStream.streamStrain_eq_of_decay`); the functional is additive on the two integrable
strain integrands, and for the profile it is `ū_x(0)` (`FrozenProfile.Spec.strain_eq`). -/
theorem strainAtOrigin_perturbation_omega (hP : P.Spec) {t ρ : ℝ}
    (hωt : ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hodd : IsTangentiallyOdd fun y ↦ sol.vorticity y t)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → sol.vorticity x t = 0)
    (hstream : IsHalfPlaneStream (fun y ↦ sol.vorticity y t) (fun y ↦ sol.streamFunction y t))
    (hψ : ContDiff ℝ 2 fun y ↦ sol.streamFunction y t) :
    strainAtOrigin (perturbation P sol t).omega =
      tangentialVelocityXAtOrigin sol t - originLimit (P.velocityDeriv 0 0) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_ball hωt.continuous hsupp
  have hD := isDecayingVorticity_of_decay (hωt.contDiffOn.of_le (by norm_num)) hodd one_pos
    fun x hx ↦ hC x hx
  have h1 := hstream.streamStrain_eq_of_decay hD
  have h2 : streamStrain (fun y ↦ sol.streamFunction y t) = tangentialVelocityXAtOrigin sol t := by
    rw [Boussinesq.tangentialVelocityXAtOrigin_eq, streamStrain, mixedDerivAtOrigin]
    exact congrArg Neg.neg (originLimit_eq_of_tendsto
      (Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hψ [0, 1] (by norm_num)))
  have hiω := integrableOn_strainKernel_mul_of_decay hD
  have hiW := integrableOn_strainKernel_mul_perturbation_omega hP (hωt.of_le (by norm_num)) hodd
    hsupp
  have hiP : IntegrableOn (fun y ↦ strainKernel y * P.vorticity y) quadrant :=
    (hiω.sub hiW).congr_fun (fun y _ ↦ by
      simp only [Pi.sub_apply, perturbation_omega_apply]; ring)
      isOpen_quadrant.measurableSet
  have h3 : (perturbation P sol t).omega = (fun x ↦ sol.vorticity x t) - P.vorticity := rfl
  rw [h3, strainAtOrigin_sub hiω hiP, ← h1, h2, hP.strain_eq]

/-- The trace `ω_x(t, 0)` is continuous in time when the first spatial derivatives are
continuous in `(x, t)`. -/
theorem continuousOn_vorticityXAtOrigin {I : Set ℝ} (hjets : HasContinuousSpatialJetsOn sol I) :
    ContinuousOn (vorticityXAtOrigin sol) I := by
  have hcont0 : Continuous fun t : ℝ ↦ ((0 : ℝ^2), t) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun t : ℝ ↦ ((0 : ℝ^2), t)) I (univ ×ˢ I) := fun t ht ↦ ⟨mem_univ _, ht⟩
  have h1 := (hjets.vorticity 1 (by norm_num)).comp hcont0.continuousOn hmaps
  refine ((continuous_eval_const (fun _ : Fin 1 ↦ (EuclideanSpace.single (0 : Fin 2) 1 :
    ℝ^2))).comp_continuousOn h1).congr fun t _ ↦ ?_
  simp only [Function.comp_apply]
  rw [iteratedFDeriv_one_apply]
  rfl

/-- The trace `θ_xx(t, 0)` is continuous in time when the second spatial derivatives are
continuous in `(x, t)`. -/
theorem continuousOn_temperatureXXAtOrigin {I : Set ℝ}
    (hθ : ∀ t ∈ I, ContDiff ℝ 2 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol I) :
    ContinuousOn (temperatureXXAtOrigin sol) I := by
  have hcont0 : Continuous fun t : ℝ ↦ ((0 : ℝ^2), t) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun t : ℝ ↦ ((0 : ℝ^2), t)) I (univ ×ˢ I) := fun t ht ↦ ⟨mem_univ _, ht⟩
  have h2 := (hjets.temperature 2 (by norm_num)).comp hcont0.continuousOn hmaps
  refine ((continuous_eval_const ![(EuclideanSpace.single (0 : Fin 2) 1 : ℝ^2),
    EuclideanSpace.single 0 1]).comp_continuousOn h2).congr fun t ht ↦ ?_
  simp only [Function.comp_apply]
  exact partialDeriv_partialDeriv_eq_iteratedFDeriv (hθ t ht).contDiffAt 0 0

/-- **The jet equation of the full perturbation.** For a normalized solution with origin-jet
regularity whose traces `ω_x(t, 0)`, `θ_xx(t, 0)` are those of the profile, the jets
`J(W) = (ω_xy(0), η_xy(0), ξ_xx(0))` of `W(t)` satisfy
`d/dt J(W) = M J(W) + c_ω(ω) v + a_{nl}(W)` on `(0, t₀)`, Part II (3.28). It is the half of the
jet equation of `W₁` that comes from the solution, and `Stability/Characteristics.lean` uses it
for the two Taylor components of the energy. Proof: the jet equations of the solution
(`Boussinesq.HasOriginJetEvolutionAt`) with the rates of the normalization, `c_l(t) = c̄_l` and
`c_ω(t) = c̄_ω + c_ω(ω(t))`. The jets of `W` are those of the solution minus those of the
profile, and the terms without `W` are the residual jets of the profile, which are part of
`a_{nl}(W)`. -/
theorem hasDerivAt_perturbationJets (hP : P.Spec) {cl cw cθ : ℝ → ℝ} {T : ℝ≥0∞} {t₀ ρ : ℝ}
    (hsol : IsNormalizedRescaledSolutionOn sol cl cw cθ (lifeSpan T)) (ht₀ : t₀ ∈ lifeSpan T)
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (horig : ∀ t ∈ Ioo 0 t₀, Boussinesq.HasOriginJetEvolutionAt sol cl cw cθ t)
    (hsym : ∀ t ∈ Icc 0 t₀,
      IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (htr : ∀ t ∈ Icc 0 t₀, vorticityXAtOrigin sol t = xDerivAtOrigin P.vorticity ∧
      temperatureXXAtOrigin sol t = xxDerivAtOrigin P.temperature)
    {t : ℝ} (ht : t ∈ Ioo 0 t₀) :
    HasDerivAt (fun s ↦ mixedDerivAtOrigin (perturbation P sol s).omega)
        (P.jetRateOmega * mixedDerivAtOrigin (perturbation P sol t).omega +
          mixedDerivAtOrigin (perturbation P sol t).eta +
          strainAtOrigin (perturbation P sol t).omega * mixedDerivAtOrigin P.vorticity +
          P.nonlinearFunctional (perturbation P sol t) 0) t ∧
      HasDerivAt (fun s ↦ mixedDerivAtOrigin (perturbation P sol s).eta)
        (P.jetRateTheta * mixedDerivAtOrigin (perturbation P sol t).eta +
          strainAtOrigin (perturbation P sol t).omega * mixedDerivAtOrigin P.state.eta +
          P.nonlinearFunctional (perturbation P sol t) 1) t ∧
      HasDerivAt (fun s ↦ xxDerivAtOrigin (perturbation P sol s).xi)
        (P.jetRateTheta * xxDerivAtOrigin (perturbation P sol t).xi +
          strainAtOrigin (perturbation P sol t).omega * mixedDerivAtOrigin P.state.eta +
          P.nonlinearFunctional (perturbation P sol t) 2) t := by
  have htI : t ∈ Icc 0 t₀ := ⟨ht.1.le, ht.2.le⟩
  have htL := Icc_subset_lifeSpan ht₀ htI
  -- the jet equations of the solution and the normalization at the time `t`
  have hO := horig t ht
  have hA := hO.vorticityXY
  have hB := hO.temperatureXYX
  have hnorm := hsol.normalization t htL
  obtain ⟨hωx, hθxx⟩ := htr t htI
  -- the strain functional of the perturbation is `u_x(t, 0) - ū_x(0)`
  have hc := strainAtOrigin_perturbation_omega hP (hω t htI) (hsym t htI).vorticity_odd
    (fun x hx hxρ ↦ (hsupp t htI x hx hxρ).1) (hsol.stream t htL)
    (hsol.regularity.streamFunction_spatial_contDiff htL)
  -- the jets of `W` are those of the solution minus those of the profile; `ξ_xx(0) = η_xy(0)`
  have hX0 : ∀ s ∈ Icc 0 t₀, mixedDerivAtOrigin (perturbation P sol s).omega =
      Boussinesq.vorticityXYAtOrigin sol s - mixedDerivAtOrigin P.vorticity := fun s hs ↦
    originLimit_eq_of_tendsto (hP.tendsto_perturbation (hω s hs) (hθ s hs) 0 [0, 1] (by norm_num))
  have hX1 : ∀ s ∈ Icc 0 t₀, mixedDerivAtOrigin (perturbation P sol s).eta =
      Boussinesq.temperatureXYXAtOrigin sol s - mixedDerivAtOrigin P.state.eta := fun s hs ↦
    originLimit_eq_of_tendsto (hP.tendsto_perturbation (hω s hs) (hθ s hs) 1 [0, 1] (by norm_num))
  have hX2 : ∀ s ∈ Icc 0 t₀, xxDerivAtOrigin (perturbation P sol s).xi =
      mixedDerivAtOrigin (perturbation P sol s).eta := fun s hs ↦
    hP.xxDerivAtOrigin_perturbation_xi (hω s hs) (hθ s hs)
  have hnear : Ioo 0 t₀ ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  -- so the jets of `W` have the time derivatives of the jets of the solution
  have hd0 := (hA.sub_const (mixedDerivAtOrigin P.vorticity)).congr_of_eventuallyEq
    (f₁ := fun s ↦ mixedDerivAtOrigin (perturbation P sol s).omega)
    (by filter_upwards [hnear] with s hs using hX0 s ⟨hs.1.le, hs.2.le⟩)
  have hd1 := (hB.sub_const (mixedDerivAtOrigin P.state.eta)).congr_of_eventuallyEq
    (f₁ := fun s ↦ mixedDerivAtOrigin (perturbation P sol s).eta)
    (by filter_upwards [hnear] with s hs using hX1 s ⟨hs.1.le, hs.2.le⟩)
  have hd2 := hd1.congr_of_eventuallyEq (f₁ := fun s ↦ xxDerivAtOrigin (perturbation P sol s).xi)
    (by filter_upwards [hnear] with s hs using hX2 s ⟨hs.1.le, hs.2.le⟩)
  -- the residual jets of the profile
  have hrω : mixedDerivAtOrigin P.residual.omega = _ :=
    originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_omega
  have hrη : mixedDerivAtOrigin P.residual.eta = _ :=
    originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_eta
  have hrξ : xxDerivAtOrigin P.residual.xi = _ :=
    originLimit_eq_of_tendsto hP.tendsto_xxDeriv_residual_xi
  -- the rates of the normalization: `c_l = c̄_l`, `c_ω = c̄_l/2 + u_x(t, 0)`, `c_θ = c_l + 2 c_ω`
  have hcl : cl t = P.spatialRate := by
    rw [hnorm.spatial_rate_eq, hωx, hθxx]
    rfl
  have hcw : cw t = P.spatialRate / 2 + tangentialVelocityXAtOrigin sol t := by
    rw [hnorm.vorticity_rate_eq, hcl]
  have hcθ : cθ t = cl t + 2 * cw t := hnorm.temperature_rate_eq
  have hvR : P.vorticityRate = P.spatialRate / 2 + originLimit (P.velocityDeriv 0 0) := rfl
  -- the right sides agree by algebra, with `a_nl(W) = c_ω(ω) J(W) + D²F̄(0)`
  refine ⟨hd0.congr_deriv ?_, hd1.congr_deriv ?_, hd2.congr_deriv ?_⟩
  · change _ = _ + _ + _ + (strainAtOrigin (perturbation P sol t).omega *
      mixedDerivAtOrigin (perturbation P sol t).omega + mixedDerivAtOrigin P.residual.omega)
    rw [hX0 t htI, hX1 t htI, hrω, hc, hcw, hcl, hωx, FrozenProfile.jetRateOmega, hvR]
    ring
  · change _ = _ + _ + (strainAtOrigin (perturbation P sol t).omega *
      mixedDerivAtOrigin (perturbation P sol t).eta + mixedDerivAtOrigin P.residual.eta)
    rw [hX1 t htI, hrη, hc, hcθ, hcw, hcl, hωx, hθxx, FrozenProfile.jetRateTheta, hvR]
    ring
  · change _ = _ + _ + (strainAtOrigin (perturbation P sol t).omega *
      xxDerivAtOrigin (perturbation P sol t).xi + xxDerivAtOrigin P.residual.xi)
    rw [hX2 t htI, hX1 t htI, hrξ, hc, hcθ, hcw, hcl, hωx, hθxx, FrozenProfile.jetRateTheta, hvR]
    ring

end Solution

/-! ### The jets of `W₁` -/

section Remainder

variable {P : FrozenProfile} {D : FiniteRankData} {sol : VorticityStreamFields}
  {W₁ : ℝ → PerturbationState}

/-- The parities `(-1, -1, 1)` of the components `(ω, η, ξ)` in `x₁`. -/
def componentParity : Fin 3 → ℝ := ![-1, -1, 1]

/-- **The Duhamel sum has the symmetry of the modes**: for any coefficients its components are
odd, odd and even in `x₁` on the closed upper half-plane, as are those of the modes. The symmetry
of `W₁` follows from it, and later modules use it for `Ŵ₂` (`Stability/SplitState.lean`,
`Stability/RemainderTendency.lean`). Proof: the reflection passes under the time integral of each
mode, whose components have these parities (`SpaceTimeSpec.odd`, `SpaceTimeSpec.even`). -/
theorem FiniteRankData.duhamelSum_component_reflection {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) {x : ℝ^2} (hx : 0 ≤ x 1) :
    (D.duhamelSum a t).component i (coordinateReflection 0 x) =
      componentParity i * (D.duhamelSum a t).component i x := by
  have hF : ∀ m, ∀ τ, 0 ≤ τ → (D.solution m τ).component i (coordinateReflection 0 x) =
      componentParity i * (D.solution m τ).component i x := by
    intro m τ hτ
    fin_cases i
    · simp [componentParity, (hb.odd m τ hτ).1 x hx]
    · simp [componentParity, (hb.odd m τ hτ).2 x hx]
    · simp [componentParity, (hb.even m τ hτ).1 x hx]
  simp only [FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply,
    duhamel_component, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  simp only [hF m (t - s) (by linarith [hs.2])]
  ring

/-- The `ξ` component of the finite-rank part vanishes on the vertical axis. -/
theorem finiteRankPart_xi_eq_zero_of_axis {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {W : ℝ → PerturbationState} {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ^2} (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) :
    (finiteRankPart P D W₁ W t).component 2 x = 0 := by
  simp only [finiteRankPart, FiniteRankData.duhamelSum, PerturbationState.sum_component,
    Finset.sum_apply, duhamel_component]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hz : EqOn (fun s ↦ D.coefficient P (W₁ s) (W s) m * (D.solution m (t - s)).component 2 x)
      (fun _ ↦ 0) (uIcc 0 t) := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    simp only [PerturbationState.component_two,
      (hb.even m (t - s) (by linarith [hs.2])).2 x hx0 hx1, mul_zero]
  rw [intervalIntegral.integral_congr hz]
  simp

/-- **`W₁(t)` has the symmetry of the perturbations**: on the open upper half-plane `ω₁`, `η₁`
are odd in `x₁`, `ξ₁` is even and vanishes on the vertical axis, and all three are `C³` up to the
boundary. -/
theorem jetFields_finiteRankRemainder (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) {sd : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b) {t₀ : ℝ}
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hsym : ∀ t ∈ Icc 0 t₀,
      IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀)) {t : ℝ} (ht : t ∈ Icc 0 t₀) :
    Boussinesq.IsOddJetField 3 (W₁ t).omega ∧ Boussinesq.IsOddJetField 3 (W₁ t).eta ∧
      Boussinesq.IsEvenAxisJetField 3 (W₁ t).xi := by
  have hcomp : ∀ i x, (W₁ t).component i x = (perturbation P sol t).component i x -
      (finiteRankPart P D W₁ (perturbation P sol) t).component i x := by
    intro i x
    rw [hsplit t ht, PerturbationState.sub_component]
    rfl
  have hrem : ∀ i, (finiteRankPart P D W₁ (perturbation P sol) t).component i =
      R.remainderField (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t i := fun i ↦
    R.duhamelSum_component_eq ht.1 (fun m ↦ (hc m).mono (Icc_subset_Icc_right ht.2)) i
  -- `W₁(t)` is `C³` up to the boundary: `W(t)` is, and `Ŵ₂(t)` is a combination of `C³` states
  have hsm : ∀ i, IsSmoothToBoundary 3 ((W₁ t).component i) := fun i ↦
    ((hP.isSmoothToBoundary_perturbation (hω t ht) (hθ t ht) i).sub
      (IsSmoothToBoundary.of_contDiff (R.contDiff_remainderField hfield _ t i))).congr
      fun x _ ↦ by rw [hcomp, hrem]
  -- the temperature perturbation `Θ` is even in `x₁` and zero on the axis: `∂ₓΘ` odd, `∂ᵧΘ` even
  set Θ : ℝ^2 → ℝ := fun x ↦ sol.temperature x t - P.temperature x with hΘ_def
  have hΘ : Boussinesq.IsEvenAxisJetField 4 Θ := by
    refine ⟨(IsSmoothToBoundary.of_contDiff (hθ t ht)).sub hP.evenTemperature.smooth,
      fun x hx ↦ ?_, fun x hx hx0 ↦ ?_⟩
    · have h1 := (hsym t ht).temperature_even x (le_of_lt (show 0 < x 1 from hx))
      have h2 := hP.symmetric.temperature_even x (le_of_lt (show 0 < x 1 from hx))
      simp only [Θ] at h1 ⊢
      rw [h1, h2, one_mul]
    · have h1 := (hsym t ht).temperature_axis x hx0 (le_of_lt (show 0 < x 1 from hx))
      have h2 := hP.symmetric.temperature_axis x hx0 (le_of_lt (show 0 < x 1 from hx))
      simp only [Θ] at h1 ⊢
      rw [h1, h2, sub_zero]
  have hη := hΘ.partialDeriv_zero (k := 3)
  have hξ := hΘ.partialDeriv_one (k := 3)
  -- a parity of a component of `W(t)` passes to `W₁(t)`: `Ŵ₂(t)` has the parities of the modes
  have hpar : ∀ i, (∀ x ∈ upperHalfPlane, (perturbation P sol t).component i
      (coordinateReflection 0 x) = componentParity i * (perturbation P sol t).component i x) →
      IsReflectionEigenfunctionOn upperHalfPlane 0 (componentParity i) ((W₁ t).component i) :=
    fun i hWi x hx ↦ by
      rw [hcomp, hcomp, hWi x hx, finiteRankPart,
        FiniteRankData.duhamelSum_component_reflection hb ht.1 i (le_of_lt (show 0 < x 1 from hx))]
      ring
  have hR := fun {x : ℝ^2} (hx : x ∈ upperHalfPlane) ↦
    Boussinesq.coordinateReflection_mem_upperHalfPlane hx
  refine ⟨⟨hsm 0, hpar 0 fun x hx ↦ ?_⟩, ⟨hsm 1, hpar 1 fun x hx ↦ ?_⟩,
    ⟨hsm 2, hpar 2 fun x hx ↦ ?_, fun x hx hx0 ↦ ?_⟩⟩
  -- `ω` is odd: the vorticities of the solution and of the profile are
  · have h1 := (hsym t ht).vorticity_odd x (le_of_lt (show 0 < x 1 from hx))
    have h2 := hP.symmetric.vorticity_odd x (le_of_lt (show 0 < x 1 from hx))
    change sol.vorticity _ t - P.vorticity _ = componentParity 0 * (sol.vorticity x t - _)
    rw [show sol.vorticity (coordinateReflection 0 x) t = -sol.vorticity x t from h1, h2]
    simp only [componentParity, Matrix.cons_val_zero]
    ring
  -- `η = ∂ₓΘ` is odd
  · change (PerturbationState.ofScalars _ Θ).eta (coordinateReflection 0 x) =
      componentParity 1 * (PerturbationState.ofScalars _ Θ).eta x
    rw [PerturbationState.ofScalars_eta_eqOn _ _ (hR hx),
      PerturbationState.ofScalars_eta_eqOn _ _ hx]
    exact hη.odd x hx
  -- `ξ = ∂ᵧΘ` is even
  · change (PerturbationState.ofScalars _ Θ).xi (coordinateReflection 0 x) =
      componentParity 2 * (PerturbationState.ofScalars _ Θ).xi x
    rw [PerturbationState.ofScalars_xi_eqOn _ _ (hR hx),
      PerturbationState.ofScalars_xi_eqOn _ _ hx]
    exact hξ.even x hx
  -- `ξ₁` vanishes on the vertical axis: `ξ` and the `ξ` component of `Ŵ₂(t)` do
  · change (W₁ t).component 2 x = 0
    rw [hcomp, finiteRankPart_xi_eq_zero_of_axis hb ht.1 hx0 (le_of_lt (show 0 < x 1 from hx))]
    have := hξ.axis x hx hx0
    change (PerturbationState.ofScalars _ Θ).xi x - 0 = 0
    rw [PerturbationState.ofScalars_xi_eqOn _ _ hx, this, sub_zero]

/-- The words of `W₁(t)` at the origin: limits on `W(t) = A(t) - W̄` minus values on `Ŵ₂(t)`. -/
theorem tendsto_finiteRankRemainder_word (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) {t₀ : ℝ}
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀)) {t : ℝ} (ht : t ∈ Icc 0 t₀) (i : Fin 3) (l : List (Fin 2))
    (hl : l.length ≤ 3) :
    Tendsto (iteratedPartialDeriv l ((W₁ t).component i)) (𝓝[upperHalfPlane] 0)
      (𝓝 (iteratedPartialDeriv l ((totalState sol t).component i) 0 -
        originLimit (iteratedPartialDeriv l (P.state.component i)) -
        iteratedPartialDeriv l (R.remainderField
          (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t i) 0)) := by
  have hfun : (W₁ t).component i = fun x ↦ (perturbation P sol t).component i x -
      R.remainderField (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t i x := by
    funext x
    rw [hsplit t ht, PerturbationState.sub_component, Pi.sub_apply, finiteRankPart,
      R.duhamelSum_component_eq ht.1 (fun m ↦ (hc m).mono (Icc_subset_Icc_right ht.2)) i]
  have hrc := R.contDiff_remainderField hfield
    (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t i
  rw [hfun]
  refine ((hP.tendsto_perturbation (hω t ht) (hθ t ht) i l hl).sub
    (Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hrc l hl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (eqOn_iteratedPartialDeriv_sub isOpen_upperHalfPlane l hl
    (hP.isSmoothToBoundary_perturbation (hω t ht) (hθ t ht) i).contDiffOn hrc.contDiffOn hy).symm

/-- **The jets of the initial perturbation vanish** when its energy `E₁` is finite: the decaying
weights force `W(0) = o(|x|²)` on the quadrant. It gives the initial value `J(0) = 0` of the jet
equation and the traces of the solution (`IsAdmissibleHistory.traces_eq_profile`). Proof:
`isLittleO_sq_of_weightedNorm_lt_top`; a function that is `C²` up to the boundary and `o(|x|²)`
on the quadrant has vanishing jets up to order two
(`Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant` of PDEAtlas). -/
theorem tendsto_jets_perturbation_zero (hP : P.Spec)
    (hω0 : ContDiff ℝ 3 fun y ↦ sol.vorticity y 0) (hθ0 : ContDiff ℝ 4 fun y ↦ sol.temperature y 0)
    (hE : energy₁ (perturbation P sol 0) < ⊤) (i : Fin 3) :
    Tendsto ((perturbation P sol 0).component i) (𝓝[upperHalfPlane] 0) (𝓝 0) ∧
      (∀ a, Tendsto (∂[a] ((perturbation P sol 0).component i)) (𝓝[upperHalfPlane] 0) (𝓝 0)) ∧
      ∀ a b, Tendsto (∂[b] (∂[a] ((perturbation P sol 0).component i))) (𝓝[upperHalfPlane] 0)
        (𝓝 0) := by
  have hw : weightedNorm ((perturbation P sol 0).component i) (decayWeight i) < ⊤ := by
    refine lt_of_le_of_lt ?_ hE
    exact (le_iSup (fun j : Fin 3 ↦ weightedNorm ((perturbation P sol 0).component j)
      (decayWeight j)) i).trans (le_max_left _ _)
  exact Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant
    ((hP.isSmoothToBoundary_perturbation hω0 hθ0 i).mono (by norm_num))
    (isLittleO_sq_of_weightedNorm_lt_top i hw)

/-- The Duhamel sum vanishes at time zero. -/
theorem remainderJet_zero (R : D.SeparatedSolution) (a : D.Mode → ℝ → ℝ) (j : Fin 3) :
    R.remainderJet a j 0 = 0 := by
  have h : R.remainderField a 0 j = fun _ ↦ 0 := by
    funext x
    simp [FiniteRankData.SeparatedSolution.remainderField,
      FiniteRankData.SeparatedSolution.remainderCoeff]
  rw [FiniteRankData.SeparatedSolution.remainderJet, h]
  fin_cases j <;> simp [jetWord, iteratedPartialDeriv, partialDeriv_const]

/-- The strain at the origin is additive along the split `W = W₁ + Ŵ₂` at one time `t`:
`c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂)`, both integrands being integrable on the quadrant. -/
private theorem strainAtOrigin_perturbation_split (hP : P.Spec) (R : D.SeparatedSolution)
    (hstrain : ∀ m k, IntegrableOn (fun y ↦ strainKernel y * (R.field m k).omega y) quadrant)
    {t ρ : ℝ} (hωt : ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hsymt : IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hsuppt : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → sol.vorticity x t = 0)
    (hsplitt : W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (ht : 0 ≤ t) (hct : ∀ m,
      ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) (Icc 0 t)) :
    strainAtOrigin (perturbation P sol t).omega = strainAtOrigin (W₁ t).omega +
      strainAtOrigin (D.duhamelSum
        (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t).omega := by
  have hiW := integrableOn_strainKernel_mul_perturbation_omega hP (hωt.of_le
    (by norm_num)) hsymt.vorticity_odd hsuppt
  have hi₂ : IntegrableOn
      (fun y ↦ strainKernel y * (finiteRankPart P D W₁ (perturbation P sol) t).omega y)
      quadrant := by
    have : (fun y ↦ strainKernel y * (finiteRankPart P D W₁ (perturbation P sol) t).omega y) =
        fun y ↦ ∑ m, strainKernel y *
          (duhamel (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
            (D.solution m) t).omega y := by
      funext y
      rw [finiteRankPart, FiniteRankData.duhamelSum, PerturbationState.sum_omega,
        Finset.sum_apply, Finset.mul_sum]
    rw [this]
    exact integrable_finsetSum _ fun m _ ↦
      (R.toSeparatedVorticity hstrain).integrableOn_strain_duhamel ht (hct m) m
  have h1 : (W₁ t).omega = (perturbation P sol t).omega -
      (finiteRankPart P D W₁ (perturbation P sol) t).omega := by
    rw [hsplitt, PerturbationState.sub_omega]
  rw [h1, strainAtOrigin_sub hiW hi₂]
  change _ = _ + strainAtOrigin (finiteRankPart P D W₁ (perturbation P sol) t).omega
  ring

/-- Every word of length at most two in the coordinate derivatives of a component of a state
with odd `ω`, odd `η` and `ξ` even and zero on the axis tends to zero at the origin, once the
first-order slots `∂ₓω`, `∂ₓη` and the second-order slots `jetWord j` do. -/
private theorem tendsto_word_of_jetFields {S : PerturbationState}
    (hf0 : Boussinesq.IsOddJetField 3 S.omega) (hf1 : Boussinesq.IsOddJetField 3 S.eta)
    (hf2 : Boussinesq.IsEvenAxisJetField 3 S.xi)
    (hslot : ∀ j : Fin 3, Tendsto (iteratedPartialDeriv (jetWord j) (S.component j))
      (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hfirst : ∀ k : Fin 2, Tendsto (iteratedPartialDeriv [0] (S.component k.castSucc))
      (𝓝[upperHalfPlane] 0) (𝓝 0)) (i : Fin 3) :
    ∀ l : List (Fin 2), l.length ≤ 2 →
      Tendsto (iteratedPartialDeriv l (S.component i)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have hcomm : ∀ i : Fin 3, Tendsto (iteratedPartialDeriv [0, 1] (S.component i))
      (𝓝[upperHalfPlane] 0) (𝓝 0) → Tendsto (iteratedPartialDeriv [1, 0] (S.component i))
      (𝓝[upperHalfPlane] 0) (𝓝 0) := fun i h ↦
    h.congr' (eventuallyEq_nhdsWithin_of_eqOn
      (Boussinesq.eqOn_partialDeriv_comm
        ((Boussinesq.IsSmoothToBoundary.contDiffOn (by
          fin_cases i
          · exact hf0.smooth
          · exact hf1.smooth
          · exact hf2.smooth)).of_le (by norm_num))).symm)
  intro l hl
  rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨e, l⟩⟩⟩
  · fin_cases i
    · exact hf0.smooth.tendsto_zero_of_parity [] (by norm_num) hf0.odd (by norm_num)
    · exact hf1.smooth.tendsto_zero_of_parity [] (by norm_num) hf1.odd (by norm_num)
    · exact (hf2.smooth.mono (m := 0) (by norm_num)).tendsto_zero_of_axis hf2.axis
  · fin_cases i <;> fin_cases a
    · exact hfirst 0
    · exact hf0.smooth.tendsto_zero_of_parity [1] (by norm_num) hf0.odd (by norm_num)
    · exact hfirst 1
    · exact hf1.smooth.tendsto_zero_of_parity [1] (by norm_num) hf1.odd (by norm_num)
    · exact hf2.smooth.tendsto_zero_of_parity [0] (by norm_num) hf2.even (by norm_num)
    · exact (hf2.smooth.mono (m := 1) (by norm_num)).tendsto_zero_of_axis hf2.axis
  · fin_cases i <;> fin_cases a <;> fin_cases c
    · exact hf0.smooth.tendsto_zero_of_parity [0, 0] (by norm_num) hf0.odd (by norm_num)
    · exact hslot 0
    · exact hcomm 0 (hslot 0)
    · exact hf0.smooth.tendsto_zero_of_parity [1, 1] (by norm_num) hf0.odd (by norm_num)
    · exact hf1.smooth.tendsto_zero_of_parity [0, 0] (by norm_num) hf1.odd (by norm_num)
    · exact hslot 1
    · exact hcomm 1 (hslot 1)
    · exact hf1.smooth.tendsto_zero_of_parity [1, 1] (by norm_num) hf1.odd (by norm_num)
    · exact hslot 2
    · exact hf2.smooth.tendsto_zero_of_parity [0, 1] (by norm_num) hf2.even (by norm_num)
    · exact hf2.smooth.tendsto_zero_of_parity [1, 0] (by norm_num) hf2.even (by norm_num)
    · exact (hf2.smooth.mono (m := 2) (by norm_num)).tendsto_zero_of_axis hf2.axis
  · simp at hl

/-- **The vanishing of the jets of `W₁`, the dynamic part of Part I, Lemma 4.7.** Let `W₁` be the
energy component of the split `W = W₁ + Ŵ₂` on `[0, t₀]` (Part I (4.21)) for a normalized
rescaled solution, and suppose:

* the solution has `C³` vorticity and `C⁴` temperature slices with spatial derivatives continuous
  in `(x, t)` (`HasContinuousSpatialJetsOn`), the symmetry, bounded vorticity support, finite
  initial energy `E₁(W(0)) < ∞` (implied by `E_in < E_*`), and the evolution of the origin jets
  at positive times (`Boussinesq.HasOriginJetEvolutionAt`: a stream function `C⁴` up to the
  boundary and the jet equations of `ω_x(0)`, `θ_xx(0)`, `ω_xy(0)`, `θ_xyx(0)`), which local
  well-posedness provides;
* the approximate solutions satisfy the space-time certificates and have a separated
  representation with `C³` spatial states whose vorticities have integrable strain integrands and
  whose coefficients are integrals of their derivatives with a jump at the stopping time
  (`HasCoefficientDerivatives`);
* the jets of the ranges `F̄ᵢ` of the velocity modes vanish (true for the approximation with
  the strain part `C_{f0} u_x(0)` subtracted, Part I (4.40)).

Then `∇ʲ W₁(t, 0) = 0` for `j ≤ 2`, as limits from the open upper half-plane, for all
`t ∈ [0, t₀]`. This is the hypothesis on the jets of `W₁` in the continuity of `E₄` and in the
bound of `W₁` below, and it gives `κ = 0` along a split (`SplitHistory.IsSplit.isSplitState`).
Proof: the jets `J(W₁) = (ω₁_xy(0), η₁_xy(0), ξ₁_xx(0))` solve `J' = M J` with `J(0) = 0`
(Part II (3.28)), the first-order jets `ω₁_x(0)`, `η₁_x(0)` vanish by the normalization, and the
other jets vanish by the symmetry. -/
theorem tendsto_iteratedFDeriv_finiteRankRemainder (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hR : R.HasCoefficientDerivatives)
    (hstrain : ∀ m k, IntegrableOn (fun y ↦ strainKernel y * (R.field m k).omega y) quadrant)
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    {sd : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    (hrange : ∀ i, (P.modeRange D.approx i).originJet = 0)
    {cl cw cθ : ℝ → ℝ} {T : ℝ≥0∞} {t₀ ρ : ℝ}
    (hsol : IsNormalizedRescaledSolutionOn sol cl cw cθ (lifeSpan T)) (ht₀ : t₀ ∈ lifeSpan T)
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol (Icc 0 t₀))
    (horig : ∀ t ∈ Ioo 0 t₀, Boussinesq.HasOriginJetEvolutionAt sol cl cw cθ t)
    (hsym : ∀ t ∈ Icc 0 t₀,
      IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hE : energy₁ (perturbation P sol 0) < ⊤)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀)) :
    ∀ t ∈ Icc 0 t₀, ∀ i, ∀ j < 3,
      Tendsto (iteratedFDeriv ℝ j ((W₁ t).component i)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have h0I : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht₀.1⟩
  have hct : ∀ t' ∈ Icc 0 t₀, ∀ m,
      ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) (Icc 0 t') :=
    fun t' ht' m ↦
    (hc m).mono (Icc_subset_Icc_right ht'.2)
  -- the initial jets and the traces
  have hJ0 := fun i ↦ tendsto_jets_perturbation_zero hP (hω 0 h0I) (hθ 0 h0I) hE i
  -- at time zero the first-order jets of `W(0)` vanish, so the traces are those of the profile
  have htr0 : vorticityXAtOrigin sol 0 = xDerivAtOrigin P.vorticity ∧
      temperatureXXAtOrigin sol 0 = xxDerivAtOrigin P.temperature := by
    have := Boussinesq.neBot_upperHalfPlane
    constructor
    · have h := tendsto_nhds_unique (hP.tendsto_perturbation (hω 0 h0I) (hθ 0 h0I) 0 [0]
        (by norm_num)) ((hJ0 0).2.1 0)
      exact sub_eq_zero.1 h
    · have h := tendsto_nhds_unique (hP.tendsto_perturbation (hω 0 h0I) (hθ 0 h0I) 1 [0]
        (by norm_num)) ((hJ0 1).2.1 0)
      have h' : temperatureXXAtOrigin sol 0 - originLimit (∂[0] P.state.eta) = 0 := h
      rw [originLimit_congr (eqOn_partialDeriv isOpen_upperHalfPlane P.state_eta_eqOn 0)] at h'
      exact sub_eq_zero.1 h'
  -- the normalization keeps the traces `ω_x(t, 0)` and `θ_xx(t, 0)` constant in time
  have htr : ∀ t ∈ Icc 0 t₀, vorticityXAtOrigin sol t = xDerivAtOrigin P.vorticity ∧
      temperatureXXAtOrigin sol t = xxDerivAtOrigin P.temperature := by
    have h := Boussinesq.eqOn_traces_of_normalization horig
      (fun t ht ↦ hsol.normalization t (Icc_subset_lifeSpan ht₀ (Ioo_subset_Icc_self ht)))
      (continuousOn_vorticityXAtOrigin hjets)
      (continuousOn_temperatureXXAtOrigin (fun t ht ↦ (hθ t ht).of_le (by norm_num)) hjets)
    intro t ht
    rw [(h t ht).1, (h t ht).2]
    exact htr0
  -- the jets of `W₁` as differences
  set V : Fin 3 → ℝ → ℝ := fun j t ↦
    originLimit (iteratedPartialDeriv (jetWord j) ((perturbation P sol t).component j)) -
      R.remainderJet (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) j t
    with hV_def
  have hX : ∀ t ∈ Icc 0 t₀, ∀ j, originLimit (iteratedPartialDeriv (jetWord j)
      ((perturbation P sol t).component j)) =
        iteratedPartialDeriv (jetWord j) ((totalState sol t).component j) 0 -
        originLimit (iteratedPartialDeriv (jetWord j) (P.state.component j)) := fun t ht j ↦
    originLimit_eq_of_tendsto (hP.tendsto_perturbation (hω t ht) (hθ t ht) j (jetWord j)
      (by simp [jetWord_length]))
  -- `V` is continuous on `[0, t₀]` and vanishes at time zero
  obtain ⟨cX0, cX1, cX2⟩ := continuousOn_jets_perturbation hP hω hθ hjets
  have cY : ∀ j, ContinuousOn
      (R.remainderJet (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) j)
      (Icc 0 t₀) := by
    intro j
    fin_cases j
    · exact continuousOn_partialDeriv_partialDeriv_remainderField R hfield hc 0 0 1
    · exact continuousOn_partialDeriv_partialDeriv_remainderField R hfield hc 1 0 1
    · exact continuousOn_partialDeriv_partialDeriv_remainderField R hfield hc 2 0 0
  have cV : ∀ j, ContinuousOn (V j) (Icc 0 t₀) := by
    intro j
    fin_cases j
    · exact cX0.sub (cY 0)
    · exact cX1.sub (cY 1)
    · exact cX2.sub (cY 2)
  have hV0 : ∀ j, V j 0 = 0 := by
    intro j
    have := Boussinesq.neBot_upperHalfPlane
    have hz : originLimit (iteratedPartialDeriv (jetWord j)
        ((perturbation P sol 0).component j)) = 0 := by
      refine originLimit_eq_of_tendsto ?_
      fin_cases j
      · exact (hJ0 0).2.2 1 0
      · exact (hJ0 1).2.2 1 0
      · exact (hJ0 2).2.2 0 0
    simp only [V, hz, remainderJet_zero, sub_zero]
  -- the evolution of `V`
  have hderiv : ∀ t ∈ Ioo 0 t₀ \ Set.range D.stoppingTime,
      HasDerivAt (V 0) (P.jetRateOmega * V 0 t + V 1 t) t ∧
        HasDerivAt (V 1) (P.jetRateTheta * V 1 t) t ∧
        HasDerivAt (V 2) (P.jetRateTheta * V 2 t) t := by
    intro t ht
    have htT : ∀ m, t ≠ D.stoppingTime m := fun m h ↦ ht.2 ⟨m, h.symm⟩
    have htI : t ∈ Icc 0 t₀ := ⟨ht.1.1.le, ht.1.2.le⟩
    obtain ⟨hW0, hW1, hW2⟩ := hasDerivAt_perturbationJets hP hsol ht₀ hω hθ horig hsym
      (ρ := ρ) (fun t ht x hx hxρ ↦ hsupp t ht x hx hxρ) htr ht.1
    obtain ⟨hY0, hY1, hY2⟩ := R.hasDerivAt_remainderJet hP hb hR hfield hstrain hs hrange hc ht.1
      htT
    -- the strain is additive along the split: `c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂)`
    have hadd := strainAtOrigin_perturbation_split hP R hstrain (hω t htI) (hsym t htI)
      (fun x hx hxρ ↦ (hsupp t htI x hx hxρ).1) (hsplit t htI) htI.1 (hct t htI)
    have e0 : D.coefficient P (W₁ t) (perturbation P sol t) (.inl none) =
        strainAtOrigin (W₁ t).omega := rfl
    have ek : ∀ k, D.coefficient P (W₁ t) (perturbation P sol t) (.inr k) =
        P.nonlinearFunctional (perturbation P sol t) k.castSucc := fun _ ↦ rfl
    have eg := hP.nonlinearFunctional_perturbation_group (hω t htI) (hθ t htI)
    simp only [e0, ek, eg] at hY0 hY1 hY2
    -- subtract the jet equation of `Ŵ₂` from that of `W`: the forcing terms cancel
    refine ⟨(hW0.sub hY0).congr_deriv ?_, (hW1.sub hY1).congr_deriv ?_,
      (hW2.sub hY2).congr_deriv ?_⟩
    · change _ = P.jetRateOmega * (mixedDerivAtOrigin (perturbation P sol t).omega -
          R.remainderJet (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) 0 t) +
        (mixedDerivAtOrigin (perturbation P sol t).eta -
          R.remainderJet (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) 1 t)
      rw [hadd]
      ring
    · change _ = P.jetRateTheta * (mixedDerivAtOrigin (perturbation P sol t).eta -
          R.remainderJet (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) 1 t)
      rw [hadd]
      ring
    · change _ = P.jetRateTheta * (xxDerivAtOrigin (perturbation P sol t).xi -
          R.remainderJet (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) 2 t)
      rw [hadd]
      ring
  -- uniqueness for the triangular linear system with zero data: first `V₁` and `V₂`, then `V₀`
  have hS : (Set.range D.stoppingTime).Countable := Set.countable_range _
  have hV1 := PDE.Analysis.Evolution.eqOn_zero_of_hasDerivAt_off_countable
    (A := P.jetRateTheta • ContinuousLinearMap.id ℝ ℝ) hS (cV 1) (hV0 1)
    fun t ht ↦ by simpa using (hderiv t ht).2.1
  have hV2 := PDE.Analysis.Evolution.eqOn_zero_of_hasDerivAt_off_countable
    (A := P.jetRateTheta • ContinuousLinearMap.id ℝ ℝ) hS (cV 2) (hV0 2)
    fun t ht ↦ by simpa using (hderiv t ht).2.2
  have hV0' := PDE.Analysis.Evolution.eqOn_zero_of_hasDerivAt_off_countable
    (A := P.jetRateOmega • ContinuousLinearMap.id ℝ ℝ) hS (cV 0) (hV0 0)
    fun t ht ↦ by
      have h := (hderiv t ht).1
      rw [hV1 ⟨ht.1.1.le, ht.1.2.le⟩, Pi.zero_apply, add_zero] at h
      simpa using h
  have hVz : ∀ t ∈ Icc 0 t₀, ∀ j, V j t = 0 := fun t ht j ↦ by
    fin_cases j
    · exact hV0' ht
    · exact hV1 ht
    · exact hV2 ht
  -- the jets of `W₁(t)`
  intro t ht i j hj
  obtain ⟨hf0, hf1, hf2⟩ := jetFields_finiteRankRemainder hP R hfield hb hω hθ hsym hsplit hc ht
  have hword := tendsto_finiteRankRemainder_word hP R hfield hω hθ hsplit hc ht
  have hsm : IsSmoothToBoundary 3 ((W₁ t).component i) := by
    fin_cases i
    · exact hf0.smooth
    · exact hf1.smooth
    · exact hf2.smooth
  -- the second-order slots from `V = 0`
  have hslot : ∀ j : Fin 3, Tendsto (iteratedPartialDeriv (jetWord j) ((W₁ t).component j))
      (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro j
    have h := hword j (jetWord j) (by simp [jetWord_length])
    have hv : iteratedPartialDeriv (jetWord j) ((totalState sol t).component j) 0 -
        originLimit (iteratedPartialDeriv (jetWord j) (P.state.component j)) -
        iteratedPartialDeriv (jetWord j) (R.remainderField
          (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t j) 0 = 0 := by
      rw [← hX t ht j]
      exact hVz t ht j
    rwa [hv] at h
  -- the first-order slots from the traces
  have hfirst : ∀ k : Fin 2, Tendsto (iteratedPartialDeriv [0] ((W₁ t).component k.castSucc))
      (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro k
    have h := hword k.castSucc [0] (by norm_num)
    have hr : iteratedPartialDeriv [0] (R.remainderField
        (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t k.castSucc) 0 = 0 :=
      R.partialDeriv_remainderField_eq_zero hb ht.1 (hct t ht) _ 0
    have hv : iteratedPartialDeriv [0] ((totalState sol t).component k.castSucc) 0 -
        originLimit (iteratedPartialDeriv [0] (P.state.component k.castSucc)) -
        iteratedPartialDeriv [0] (R.remainderField
          (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t k.castSucc) 0 = 0 := by
      rw [hr]
      fin_cases k
      · change vorticityXAtOrigin sol t - xDerivAtOrigin P.vorticity - 0 = 0
        rw [(htr t ht).1]
        ring
      · change temperatureXXAtOrigin sol t - originLimit (∂[0] P.state.eta) - 0 = 0
        rw [originLimit_congr (eqOn_partialDeriv isOpen_upperHalfPlane P.state_eta_eqOn 0),
          (htr t ht).2]
        unfold xxDerivAtOrigin
        ring
    rwa [hv] at h
  -- every word of length at most two tends to zero: by parity, on the axis, or by the slots above
  have hw := tendsto_word_of_jetFields hf0 hf1 hf2 hslot hfirst i
  -- the derivative of order `j` tends to zero when all its words of coordinate derivatives do
  exact tendsto_iteratedFDeriv_of_forall_word j isOpen_upperHalfPlane
    (hsm.contDiffOn.of_le (by exact_mod_cast (by omega : j ≤ 3))) self_mem_nhdsWithin
    fun w hw' ↦ hw w (by omega)

section Normalized

variable (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hR : R.HasCoefficientDerivatives)
    (hstrain : ∀ m k, IntegrableOn (fun y ↦ strainKernel y * (R.field m k).omega y) quadrant)
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    {sd : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    (hrange : ∀ i, (P.modeRange D.approx i).originJet = 0)
    {cl cw cθ : ℝ → ℝ} {T : ℝ≥0∞} {t₀ ρ : ℝ}
    (hsol : IsNormalizedRescaledSolutionOn sol cl cw cθ (lifeSpan T)) (ht₀ : t₀ ∈ lifeSpan T)
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol (Icc 0 t₀))
    (horig : ∀ t ∈ Ioo 0 t₀, Boussinesq.HasOriginJetEvolutionAt sol cl cw cθ t)
    (hsym : ∀ t ∈ Icc 0 t₀,
      IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hE : energy₁ (perturbation P sol 0) < ⊤)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
include hP hfield hR hstrain hs hb hrange hsol ht₀ hω hθ hjets horig hsym hsupp hE hsplit hc

/-- The vanishing boundary jets give both continuity of the fourth energy and a uniform
pointwise bound for the finite-rank remainder on the time interval. -/
theorem energy₄_and_remainder_of_normalizedSolution :
    ContinuousOn (fun t ↦ energy₄ (W₁ t) (perturbation P sol t)) (Icc 0 t₀) ∧
    ∃ C, ∀ t ∈ Icc 0 t₀, ∀ i, ∀ x ∈ quadrant,
      |(W₁ t).component i x| ≤ C * min (x 0 * ‖x‖ ^ 2) 1 := by
  have hjet := tendsto_iteratedFDeriv_finiteRankRemainder hP R hfield hR hstrain hs hb hrange
    hsol ht₀ hω hθ hjets horig hsym hsupp hE hsplit hc
  constructor
  · exact continuousOn_energy₄_of_separatedSolution hP R hfield hsol.regularity ht₀ hω hθ hjets
      hsym hsupp
      (fun m τ j x hτ hx hL ↦ hb.support.2 m τ j x hτ hx hL)
      (fun m _ j _ hτ hx0 hx1 ↦ hb.solution_component_eq_zero_of_axis m j hτ hx0 hx1) hsplit hc hjet
  · exact exists_abs_finiteRankRemainder_le hP R hfield hω hθ hjets hsym hsupp
      (fun m τ j x hτ hx hL ↦ hb.support.2 m τ j x hτ hx hL)
      (fun m _ j _ hτ hx0 hx1 ↦ hb.solution_component_eq_zero_of_axis m j hτ hx0 hx1) hsplit hc hjet

/-- **Continuity of `E₄` for a normalized solution**, the continuity hypothesis of
`energy₄_lt_of_bootstrap_of_pos`: under the hypotheses of
`tendsto_iteratedFDeriv_finiteRankRemainder`,
`t ↦ E₄(W₁(t), W(t))` is continuous on `[0, t₀]`. The bootstrap needs it to pass from
`E₄(0) < E_*` to the later times (`SplitHistory.IsSplit.continuousOn_energy`). Proof:
`continuousOn_energy₄_of_separatedSolution` with its hypothesis on the jets of `W₁` supplied by
`tendsto_iteratedFDeriv_finiteRankRemainder`; the support of the modes and their vanishing on the
axis come from the space-time certificates. -/
theorem continuousOn_energy₄_of_normalizedSolution :
    ContinuousOn (fun t ↦ energy₄ (W₁ t) (perturbation P sol t)) (Icc 0 t₀) :=
  (energy₄_and_remainder_of_normalizedSolution hP R hfield hR hstrain hs hb hrange hsol ht₀ hω hθ
    hjets horig hsym hsupp hE hsplit hc).1

/-- **The class of `W₁` for a normalized solution**: `|W₁(t, x)| ≤ C min(x₁ |x|², 1)` on the
quadrant with one constant for all `t ∈ [0, t₀]` (Part I, Lemma 4.7), under the hypotheses of
`tendsto_iteratedFDeriv_finiteRankRemainder`. Along a split it is
`SplitHistory.IsSplit.exists_abs_remainder_le`. Proof: `exists_abs_finiteRankRemainder_le` with
the jets of `W₁` supplied by `tendsto_iteratedFDeriv_finiteRankRemainder`. -/
theorem exists_abs_finiteRankRemainder_le_of_normalizedSolution :
    ∃ C, ∀ t ∈ Icc 0 t₀, ∀ i, ∀ x ∈ quadrant,
      |(W₁ t).component i x| ≤ C * min (x 0 * ‖x‖ ^ 2) 1 :=
  (energy₄_and_remainder_of_normalizedSolution hP R hfield hR hstrain hs hb hrange hsol ht₀ hω hθ
    hjets horig hsym hsupp hE hsplit hc).2

end Normalized

end Remainder

end Boussinesq.BoundaryBlowup
