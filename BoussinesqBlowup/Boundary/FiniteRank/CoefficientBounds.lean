/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.LocalResidualOperator
public import BoussinesqBlowup.Boundary.Interfaces.Bundle

/-!
# The coefficient bounds (5.88) and the bound (D.18) of `Ŵ₂`

## Motivation

How large are the coefficients of the modes in the finite-rank part `Ŵ₂` while the energy is at
most a level `E`, and what follows for `Ŵ₂` and for the local residual operator? This module
proves `|b_m| ≤ c_m E` for every mode from the bounds of three groups of coefficients and inserts
it into the Duhamel bounds (step 2 of the outline, the finite-rank split; the bounds are used in
steps 4 and 5; question `bb-steps`).

## The idea

The finite-rank part `Ŵ₂ = ∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` is controlled through its scalar
coefficients `b_m`: for 2D Boussinesq the functionals `aᵢ(ω₁)` of the velocity approximation, the
strain `c_ω(ω₁)` and the nonlinear functionals `a_{nl,k}(W)`; for 3D Euler (Part I (6.89)-(6.92))
the same modes carry modified coefficients, and the bounds below hold for any coefficient
functions within the three group bounds. Under the bootstrap assumption `E₄ < E_*` the
coefficients obey `|b_m(s)| ≤ c_m E_*` (Part I (5.88)) with the constants `c_m` of the space-time
budgets.

Each group has its own bound and constant: `|aᵢ(ω₁)| ≤ cᵢ E₃(ω₁, 0, 0) ≤ cᵢ E₄` (Part I (4.65)),
`|c_ω(ω₁)| < μ₅ E₄` (5.81) and the nonlinear bounds `|a_{nl,k}| < γ_k E_*` with the coefficients
`γ_k` of the scalar budget (5.83). The hypothesis `NumericalBounds.coefficient_ge` of the
certificate bundle relates the constants `c_m` to these: each `c_m` is at least the constant of
its group. So (5.88) is a comparison of constants, with one case for each group of modes.

With (5.88), the bounds that separate the coefficients from the time integrals of the approximate
solutions (Part I (5.89)) become bounds by tables: of `Ŵ₂` and of its derivatives up to order
two, of the local residual operator `R_loc` of the modified system (5.103) in the norms of the
energy and at each point, and the bound (D.18), `|Ŵ₂| < 100 E`.

The nonlinear functionals contain the jets `D²F̄(0)` of the profile residual, which do not scale
with the perturbation, so their bounds hold at the bootstrap threshold `E_*` and not at an
arbitrary energy level; here they are hypotheses at the level `E`. The Boussinesq bootstrap uses
them with `E = E_*`, and the bound of `Ŵ₂` for 3D Euler with `E = (133/100) E_*`.

## Main results

* `energy₃_vorticity_le`: `E₃(ω₁, 0, 0) ≤ E₃(W₁)` (all states).
* `VelocityCertificates.abs_functional_le`: `|aᵢ(ω₁)| ≤ cᵢ E` from `E₄(W₁, W) ≤ E`, for `ω₁` odd
  in `x₁` and a nonnegative budget `cᵢ` (all velocity approximations with the hypothesis
  `VelocityCertificates`, all states).
* `Certificates.abs_le_coefficient_mul`: (5.88), `|a_m| ≤ c_m E` for every mode, for any
  coefficient vector within the three group bounds (all profiles, data and budgets with the
  bundle). `FiniteRankData.abs_coefficient_le` is its form for the coefficients of the Boussinesq
  split.
* `ScalarCertificates.nonlinearMode_pos`: the coefficients `γ_k` of the nonlinear modes are
  positive (all profiles and budgets with the scalar inequalities).
* `Certificates.coefficient_nonneg`: the coefficient budgets `c_m` are nonnegative (all profiles,
  data and budgets with the bundle).
* `FiniteRankData.norm_iteratedFDeriv_duhamelSum_le_of_bounds`: (5.89) for the derivatives of
  `Ŵ₂` up to order two at the points where the spatial states are smooth of that order (all
  coefficient functions that are continuous and within the three group bounds on `[0, t]`).
* `FiniteRankData.abs_duhamelSum_lt_of_bounds`: (D.18), `|Ŵ₂(t, x)| < 100 E` on the quadrant
  when the three group bounds hold on `[0, t]` (all such coefficient functions).
* `FiniteRankData.modeNorm_localResidualOperator_le_of_bounds`: the local residual operator of
  the modified system (5.103), `‖R_loc(t)ⱼ‖ ≤ ∑_m c_m E (initial_m + local residual_m + jump_m)`
  in the norms of the energy (all coefficient functions that are continuous and within the three
  group bounds on `[0, t]`: those of the Boussinesq split and those of 3D Euler).
* `FiniteRankData.abs_localResidualOperator_le_of_bounds`: the same at each point of the quadrant
  with the pointwise tables of the local evolution budget, Part I (5.89) (the same scope).

## Relations

The bound of the functionals is the field `VelocityCertificates.functional_le`
(`Interfaces/Certificates.lean`), and the relation between the constants is the field
`NumericalBounds.coefficient_ge` (`Interfaces/Bundle.lean`). Each of the four statements
`..._of_bounds` is a corollary of a statement with general constants `C_m`, applied with
`C_m = c_m E` by `Certificates.abs_le_coefficient_mul`:
`FiniteRankData.SeparatedSolution.norm_iteratedFDeriv_duhamelSum_le` and
`FiniteRankData.abs_duhamelSum_lt` (`FiniteRank/Bounds.lean`),
`FiniteRankData.SeparatedSolution.modeNorm_localResidualOperator_le` and
`FiniteRankData.SeparatedSolution.enorm_iteratedFDeriv_localResidualOperator_le_of_certificates`
(`FiniteRank/LocalResidualOperator.lean`).

Later modules use the results as follows. In `Stability/FiniteRankStability.lean`,
`SplitHistory.IsSplit.coefficientBounds` proves the three group bounds along the split under the
bootstrap assumption, the first of them by `VelocityCertificates.abs_functional_le`;
`SplitHistory.IsSplit.dominates` and `SplitHistory.IsSplit.holderNonlinear` keep `Ŵ₂` and `R_loc`
within the tables of the budgets by the statements `..._of_bounds`;
`SplitHistory.IsSplit.energy_lt` uses `FiniteRankData.abs_coefficient_le`; and
`IsAdmissibleHistory.supNormOn_perturbation_lt` uses `FiniteRankData.abs_duhamelSum_lt_of_bounds`
for the closeness to the profile. `Stability/SplitNonlinearBounds.lean` uses
`VelocityCertificates.abs_functional_le` and `FiniteRankData.abs_coefficient_le`, and
`Stability/NonlinearTables.lean` uses `VelocityCertificates.abs_functional_le`.
`Certificates.coefficient_nonneg` is used in `Stability/Bootstrap.lean`,
`Stability/BudgetNonneg.lean`, `Stability/RelaxedTables.lean` and
`Stability/SplitNonlinearBounds.lean`, and for 3D Euler in
`EulerBlowup/Boundary/Stability/PlanarTables.lean` and
`EulerBlowup/Boundary/Stability/ScalarBounds.lean`. For 3D Euler,
`exists_finiteRankBound` of `EulerBlowup/Boundary/Stability/FiniteRankBounds.lean` uses
`FiniteRankData.abs_duhamelSum_lt_of_bounds`. Only this module uses `energy₃_vorticity_le`,
`Certificates.abs_le_coefficient_mul` and `ScalarCertificates.nonlinearMode_pos`.

## What stays open

The strain bound (5.81) and the nonlinear bounds (5.83) are not proved here: the statements on
`|b_m|`, `Ŵ₂` and `R_loc` take them as hypotheses, and along the split they are proved in
`SplitHistory.IsSplit.coefficientBounds`. No constant is computed: the bounds `cᵢ` of the
functionals are the hypothesis `VelocityCertificates.functional_le`, the comparison of the constants
is the hypothesis `NumericalBounds.coefficient_ge`, and the tables of the time integrals with the
inequality (D.18) are the hypotheses `SpaceTimeBounds` and `LocalEvolutionBounds`, which the bundle
provides (`Certificates.spaceTime`, `Certificates.localEvolution`).

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191v4, (4.65), (5.81), (5.83), (5.88), (6.92) and (D.18).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set
open scoped ENNReal

set_option linter.missingDocs true

/-- The vorticity part of the energy: `E₃(ω₁, 0, 0) ≤ E₃(W₁)`. The bound of the functionals of the
velocity approximation is stated with `E₃(ω₁, 0, 0)`, and this compares it with the energy of the
state. Proof: `E₃` is a maximum of norms of the three components, and the components of the zero
state contribute nothing to the maxima. -/
theorem energy₃_vorticity_le (W₁ : PerturbationState) : energy₃ ⟨W₁.omega, 0, 0⟩ ≤ energy₃ W₁ := by
  have key : ∀ g : Fin 3 → (ℝ^2 → ℝ) → ℝ≥0∞, (∀ i, g i 0 = 0) →
      ⨆ i, g i ((⟨W₁.omega, 0, 0⟩ : PerturbationState).component i) ≤
        ⨆ i, g i (W₁.component i) := fun g hg ↦ iSup_le fun i ↦ by
    fin_cases i
    · exact le_iSup (fun i ↦ g i (W₁.component i)) 0
    · simp [PerturbationState.component, hg]
    · simp [PerturbationState.component, hg]
  refine max_le_max (max_le_max (max_le_max
    (key (fun i f ↦ weightedNorm f (decayWeight i)) fun i ↦ weightedNorm_zero _) le_rfl)
    (key (fun i f ↦ ENNReal.ofReal (holderScale i) * weightedHolder i f) fun i ↦ by
      simp [weightedHolder_zero]))
    (key (fun i f ↦ ENNReal.ofReal (growScale i) * weightedNorm f (growWeight i)) fun i ↦ by
      simp [weightedNorm_zero])

/-- **The functionals of the velocity approximation**, Part I (4.65) at the energy level `E`: for
`ω₁` odd in `x₁`, a nonnegative budget `cᵢ` and `E₄(W₁, W) ≤ E`, `|aᵢ(ω₁)| ≤ cᵢ E`. This is the
first of the three group bounds of (5.88), and the only one that this module proves from the energy.
Proof: the hypothesis `VelocityCertificates.functional_le` gives `|aᵢ(ω₁)| ≤ cᵢ E₃(ω₁, 0, 0)`, and
`E₃(ω₁, 0, 0) ≤ E₃(W₁) ≤ E₄(W₁, W) ≤ E`. -/
theorem VelocityCertificates.abs_functional_le {A : VelocityApproximation} {b : VelocityBudget A}
    (h : VelocityCertificates A b) {W₁ W : PerturbationState} {E : ℝ} (hE : 0 ≤ E)
    (hodd : IsTangentiallyOdd W₁.omega) (hW : energy₄ W₁ W ≤ ENNReal.ofReal E) (i : Fin A.rank)
    (hb : 0 ≤ b.functional i) : |A.functional i W₁.omega| ≤ b.functional i * E := by
  have h3 : energy₃ ⟨W₁.omega, 0, 0⟩ ≤ ENNReal.ofReal E :=
    ((energy₃_vorticity_le W₁).trans (le_max_left _ _)).trans hW
  have hlt : energy₃ ⟨W₁.omega, 0, 0⟩ < ⊤ := h3.trans_lt ENNReal.ofReal_lt_top
  have := (h.functional_le i W₁.omega hodd hlt).trans (mul_le_mul' le_rfl h3)
  rw [← ENNReal.ofReal_mul hb] at this
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb hE)).1 this

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **Part I (5.88) for any coefficients**, `|a_m| ≤ c_m E` for every mode: from the bounds
`|a_{c_ω}| ≤ μ₅ E` of the strain mode, `|a_i| ≤ cᵢ^{vel} E` of the modes of the velocity
approximation and `|a_{nl,k}| ≤ γ_k E` of the nonlinear modes. This is the general form of the
coefficient bounds: the coefficients of the Boussinesq split and the modified coefficients of 3D
Euler are instances, and every statement `..._of_bounds` below is proved through it. Proof: one
case for each group of modes, by the relation `NumericalBounds.coefficient_ge` between these
constants and the coefficient budgets `c_m`. -/
theorem Certificates.abs_le_coefficient_mul (C : Certificates P D B) {a : D.Mode → ℝ} {E : ℝ}
    (hE : 0 ≤ E) (hlin : ∀ i, |a (.inl (some i))| ≤ B.velocity.functional i * E)
    (hstrain : |a (.inl none)| ≤ (vorticityStrainScale : ℝ) * E)
    (hnl : ∀ k, |a (.inr k)| ≤ B.scalar.nonlinearMode k * E)
    (m : D.Mode) : |a m| ≤ B.spaceTime.coefficient m * E := by
  obtain ⟨hv, hs, hk⟩ := C.coefficient_ge
  rcases m with (_ | i) | k
  · exact hstrain.trans (mul_le_mul_of_nonneg_right hs hE)
  · exact (hlin i).trans (mul_le_mul_of_nonneg_right (hv i).2 hE)
  · exact (hnl k).trans (mul_le_mul_of_nonneg_right (hk k) hE)

namespace FiniteRankData

/-- **Part I (5.88)** for the coefficients of the Boussinesq split, `|b_m| ≤ c_m E` for every
mode: from the bounds of the functionals of the velocity approximation `|aᵢ(ω₁)| ≤ cᵢ^{vel} E`,
of the strain `|c_ω(ω₁)| ≤ μ₅ E` (5.81) and of the nonlinear functionals
`|a_{nl,k}(W)| ≤ γ_k E` (5.83). The bootstrap uses it for the coefficients of `Ŵ₂` along the
split (`SplitHistory.IsSplit.energy_lt`). Proof: `Certificates.abs_le_coefficient_mul` for the
coefficient vector `FiniteRankData.coefficient`. -/
theorem abs_coefficient_le (C : Certificates P D B) {W₁ W : PerturbationState} {E : ℝ}
    (hE : 0 ≤ E)
    (hlin : ∀ i, |D.approx.functional i W₁.omega| ≤ B.velocity.functional i * E)
    (hstrain : |strainAtOrigin W₁.omega| ≤ (vorticityStrainScale : ℝ) * E)
    (hnl : ∀ k, |P.nonlinearFunctional W k| ≤ B.scalar.nonlinearMode k * E)
    (m : D.Mode) : |D.coefficient P W₁ W m| ≤ B.spaceTime.coefficient m * E :=
  C.abs_le_coefficient_mul (a := D.coefficient P W₁ W) hE hlin hstrain hnl m

/-- The coefficients `γ_k` of the nonlinear modes are positive when the scalar inequalities hold.
It gives the nonnegativity of the coefficient budgets of the nonlinear modes
(`Certificates.coefficient_nonneg`). Proof: by the inequalities `nonlinearMode_omega`,
`nonlinearMode_theta` and `nonlinearMode_xi`, each `γ_k E_*` bounds a nonnegative number strictly
from above, and `E_* > 0`. -/
theorem _root_.Boussinesq.BoundaryBlowup.ScalarCertificates.nonlinearMode_pos {rate damp : ℝ}
    {b : ScalarBudget} (hcert : ScalarCertificates P rate damp b) (k : Fin 3) :
    0 < b.nonlinearMode k := by
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hμ₂ : (0 : ℝ) ≤ scalarScale 2 := by norm_num [scalarScale]
  have hμ₄ : (0 : ℝ) ≤ scalarScale 4 := by norm_num [scalarScale]
  have hμ₅ : (0 : ℝ) ≤ scalarScale 5 := by norm_num [scalarScale]
  have key : ∀ {γ μ J : ℝ}, 0 ≤ μ →
      μ * scalarScale 2 * (energyThreshold : ℝ) ^ 2 + |J| < γ * energyThreshold → 0 < γ :=
    fun {γ μ J} hμ h ↦ (mul_pos_iff_of_pos_right hE).1 <|
      (add_nonneg (mul_nonneg (mul_nonneg hμ hμ₂) (sq_nonneg _)) (abs_nonneg J)).trans_lt h
  fin_cases k
  · exact key hμ₅ hcert.nonlinearMode_omega
  · exact key hμ₄ hcert.nonlinearMode_theta
  · exact key hμ₄ hcert.nonlinearMode_xi

/-- The coefficient budgets `c_m` of the bundle are nonnegative. The Duhamel bounds with budgets
take this as a hypothesis (`FiniteRankData.SeparatedSolution.norm_iteratedFDeriv_duhamelSum_le`),
and the lemmas on nonnegative budgets of `Stability/BudgetNonneg.lean` use it. Proof: by
`NumericalBounds.coefficient_ge` each `c_m` dominates a nonnegative number: `μ₅`, a nonnegative
budget `cᵢ` of a functional, or `γ_k > 0`. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.coefficient_nonneg (C : Certificates P D B)
    (m : D.Mode) : 0 ≤ B.spaceTime.coefficient m := by
  obtain ⟨hv, hs, hk⟩ := C.coefficient_ge
  rcases m with (_ | i) | k
  · exact le_trans (by norm_num [vorticityStrainScale]) hs
  · exact (hv i).1.trans (hv i).2
  · exact (C.scalar.nonlinearMode_pos k).le.trans (hk k)

/-- **Part I (5.89) for the derivatives of `Ŵ₂` under the coefficient bounds.** With the
certificate bundle and a separated representation whose spatial states are `Cⁿ` at the point `x`
of the quadrant (`n ≤ 2`), if the coefficient functions `a` are continuous on `[0, t]` and obey
the three group bounds of (5.88) at the level `E ≥ 0` there, then
`|∇ⁿŴ₂(t, x)| ≤ E ∑_m c_m b_m(n, x)` for `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`, with the
derivative budgets of the space-time certificates. `SplitHistory.IsSplit.dominates` uses the order
zero to keep `Ŵ₂` within its table (`NumericalBounds.range_ge`). Proof:
`FiniteRankData.SeparatedSolution.norm_iteratedFDeriv_duhamelSum_le` with the constants `c_m E`
of `Certificates.abs_le_coefficient_mul`. -/
theorem norm_iteratedFDeriv_duhamelSum_le_of_bounds (C : Certificates P D B)
    (R : D.SeparatedSolution) (n : Fin 3) {a : D.Mode → ℝ → ℝ} {t E : ℝ}
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hlin : ∀ s ∈ Icc 0 t, ∀ i, |a (.inl (some i)) s| ≤ B.velocity.functional i * E)
    (hstrain : ∀ s ∈ Icc 0 t, |a (.inl none) s| ≤ (vorticityStrainScale : ℝ) * E)
    (hnl : ∀ s ∈ Icc 0 t, ∀ k, |a (.inr k) s| ≤ B.scalar.nonlinearMode k * E)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant)
    (hreg : ∀ m k, ContDiffAt ℝ (n : ℕ) ((R.field m k).component j) x) :
    ‖iteratedFDeriv ℝ n ((D.duhamelSum a t).component j) x‖ ≤
      E * ∑ m, B.spaceTime.coefficient m * B.spaceTime.derivative m j n x :=
  R.norm_iteratedFDeriv_duhamelSum_le C.spaceTime C.coefficient_nonneg n ht hE
    (fun m s hs ↦ C.abs_le_coefficient_mul (a := fun m ↦ a m s) hE (hlin s hs) (hstrain s hs)
      (hnl s hs) m) hc j hx hreg

/-- **The bound (D.18) under the coefficient bounds.** With the certificate bundle, `E > 0` and
the three group bounds of (5.88) on `[0, t]` at the level `E`, every component of
`Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` is below `100 E` on the quadrant. With `E = E_*` it gives
the closeness to the profile (`IsAdmissibleHistory.supNormOn_perturbation_lt`), and with
`E = (133/100) E_*` the bound of `Ŵ₂` for 3D Euler. Proof: `FiniteRankData.abs_duhamelSum_lt`
with the constants `c_m E` of `Certificates.abs_le_coefficient_mul`. -/
theorem abs_duhamelSum_lt_of_bounds (C : Certificates P D B) {a : D.Mode → ℝ → ℝ}
    {t E : ℝ} (ht : 0 ≤ t) (hE : 0 < E)
    (hlin : ∀ s ∈ Icc 0 t, ∀ i, |a (.inl (some i)) s| ≤ B.velocity.functional i * E)
    (hstrain : ∀ s ∈ Icc 0 t, |a (.inl none) s| ≤ (vorticityStrainScale : ℝ) * E)
    (hnl : ∀ s ∈ Icc 0 t, ∀ k, |a (.inr k) s| ≤ B.scalar.nonlinearMode k * E)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    |(D.duhamelSum a t).component j x| < 100 * E :=
  abs_duhamelSum_lt C.spaceTime ht hE (fun m s hs ↦ C.abs_le_coefficient_mul
    (a := fun m ↦ a m s) hE.le (hlin s hs) (hstrain s hs) (hnl s hs) m) j hx

/-- **`R_loc` under the coefficient bounds.** For coefficient functions `a`, continuous on
`[0, t]` and within the three group bounds of (5.88) at the level `E ≥ 0` there (the coefficients
of the Boussinesq split, or the modified coefficients of 3D Euler), the local residual operator of
the modified system (5.103), `R_loc(𝓡(t), Ŵ₂(t))` with `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`, is
bounded in each of the norms `‖· φ_j‖`, `‖· φ_{g,j}‖`, `[· ψ_j]_{g_j}` by
`∑_m c_m E (initial_m + local residual_m + jump_m)`, with the coefficient budgets `c_m`, the
budgets of the initial mismatch and the jump of the space-time certificates and the local
residual budgets of the bundle. `SplitHistory.IsSplit.holderNonlinear` uses the Hölder seminorm to
keep the piece of the nonlinear two-point forcing that comes from `R_loc` within its table
(`NumericalBounds.holderResidualOperator_ge`). Proof:
`FiniteRankData.SeparatedSolution.modeNorm_localResidualOperator_le` with the constants `c_m E`
of `Certificates.abs_le_coefficient_mul`. -/
theorem modeNorm_localResidualOperator_le_of_bounds (C : Certificates P D B) (hP : P.Spec)
    (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {a : D.Mode → ℝ → ℝ} {t E : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hlin : ∀ s ∈ Icc 0 t, ∀ i, |a (.inl (some i)) s| ≤ B.velocity.functional i * E)
    (hstrain : ∀ s ∈ Icc 0 t, |a (.inl none) s| ≤ (vorticityStrainScale : ℝ) * E)
    (hnl : ∀ s ∈ Icc 0 t, ∀ k, |a (.inr k) s| ≤ B.scalar.nonlinearMode k * E)
    (n j : Fin 3) :
    modeNorm n j ((P.localResidualOperator (residualOperator P D a t)
        (D.duhamelSum a t)).component j) ≤
      ∑ m, ENNReal.ofReal (B.spaceTime.coefficient m * E) *
        (ENNReal.ofReal (B.spaceTime.initial m n j) +
          ENNReal.ofReal (B.localEvolution.residual m n j) +
          ENNReal.ofReal (B.spaceTime.jump m n j)) :=
  R.modeNorm_localResidualOperator_le hP hreg C.spaceTime C.localEvolution ht
    (fun m s hs ↦ C.abs_le_coefficient_mul (a := fun m ↦ a m s) hE (hlin s hs) (hstrain s hs)
      (hnl s hs) m) hc n j

/-- **`R_loc` at a point under the coefficient bounds**, Part I (5.89) with the point kept. For
coefficient functions `a`, continuous on `[0, t]` and within the three group bounds of (5.88) at the
level `E ≥ 0` there, the local residual operator of the modified system (5.103) at a point `x` of
the quadrant is bounded by `∑_m c_m E (initial_m(x) + local residual_m(x) + jump_m(x))`, with the
order-zero pointwise tables of the local evolution certificates. `SplitHistory.IsSplit.dominates`
uses it to keep `R_loc` times the decaying weight within the table of the forcing budget
(`NumericalBounds.residualOperator_ge`). Proof: the order zero of
`FiniteRankData.SeparatedSolution.enorm_iteratedFDeriv_localResidualOperator_le_of_certificates`
with the constants `c_m E` of `Certificates.abs_le_coefficient_mul`. -/
theorem abs_localResidualOperator_le_of_bounds (C : Certificates P D B) (hP : P.Spec)
    (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {a : D.Mode → ℝ → ℝ} {t E : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hlin : ∀ s ∈ Icc 0 t, ∀ i, |a (.inl (some i)) s| ≤ B.velocity.functional i * E)
    (hstrain : ∀ s ∈ Icc 0 t, |a (.inl none) s| ≤ (vorticityStrainScale : ℝ) * E)
    (hnl : ∀ s ∈ Icc 0 t, ∀ k, |a (.inr k) s| ≤ B.scalar.nonlinearMode k * E)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    ENNReal.ofReal |(P.localResidualOperator (residualOperator P D a t)
        (D.duhamelSum a t)).component j x| ≤
      ∑ m, ENNReal.ofReal (B.spaceTime.coefficient m * E) *
        (ENNReal.ofReal (B.localEvolution.initialDerivative m j 0 x) +
          ENNReal.ofReal (B.localEvolution.derivative m j 0 x) +
          ENNReal.ofReal (B.localEvolution.jumpDerivative m j 0 x)) := by
  have h := R.enorm_iteratedFDeriv_localResidualOperator_le_of_certificates hP hreg C.spaceTime
    C.localEvolution ht
    (fun m s hs ↦ C.abs_le_coefficient_mul (a := fun m ↦ a m s) hE (hlin s hs) (hstrain s hs)
      (hnl s hs) m) hc 0 j hx
  rwa [show ((0 : Fin 3) : ℕ) = 0 from rfl, ← ofReal_norm, norm_iteratedFDeriv_zero,
    Real.norm_eq_abs] at h

end FiniteRankData

end Boussinesq.BoundaryBlowup
