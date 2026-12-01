/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainForcing
public import BoussinesqBlowup.Boundary.FiniteRank.Bounds
public import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
public import PDE.Hyperbolic.Transport.Corners

/-!
# The scalar components of `E₄` in the bootstrap form

## Motivation

Why is the forcing of each of the six scalar components of the energy below its damping times
`E_*`, with the margin `λ E_*`, while `E₄ ≤ E_*`? This module defines the dampings and the
budgets of the six scalars and proves the two inequalities of Lemma A.2 for them (step 4 of the
outline, the bootstrap; the two Taylor equations belong to step 3; question `bb-steps`).

## The idea

The six scalar components `scalarFunctional W₁ W k / μ_k` of the energy `E₄` (Part I (5.80))
satisfy damped ODEs `f' = -d_k f + B_k` (Part I, Section 5.6): the strain ODEs (5.68) for
`c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(η₁)`, the ODE (5.78) of `c_ω(ω)` and the Taylor ODEs (5.79)
of `θ_xxy(0)` and `ω_xy(0)`. Lemma A.2 (`energy₄_lt_of_bootstrap_of_pos`) needs, under the
bootstrap assumption, `|B_k| / μ_k ≤ b_k` and `b_k ≤ d_k E_* - λ E_*`: these are the three lines
(D.17), the `c_ω(ω)` inequality and the two Taylor inequalities of Part I, Appendix D.1, which
`ScalarCertificates` states with the budgets `Γ_k`, `N_k`, `N_{Ŵ₂,ode}`.

Each forcing `B_k` is a sum of terms of three kinds: scalars of the energy times numbers of the
profile, which are bounded by `μ E_*`; strain pairings of the forcing of the modified system,
which are bounded by the integrals of (D.17); and, for `c_ω(ω)`, the forcing by the finite-rank
part, a sum of Duhamel integrals of the kernels `c_ω(ω̂_m)`, bounded with the coefficient bounds
(5.88) by `N_{Ŵ₂,ode}`.

The components have corners at `0` and at the stopping times; with a right-continuous forcing,
`PDE.Hyperbolic.Transport.SolvesAlongPaths.of_hasDerivAt_off_finite` turns the ODEs at regular
times into the right-derivative form of Lemma A.2.

## Main results

* `FrozenProfile.scalarDamping`: `d = (-c̄_ω^N, -2 c̄_ω^N, -λ̄, -2 c̄_ω^N, 3 c̄_l/2 - c̄_ω,
  2 c̄_l - c̄_ω)`, in the order of `scalarFunctional` (definition).
* `FrozenProfile.scalarBudget`: `b_k`, for example `(Γ₀ + N₀ + μ₅₂ E_*) / μ₅₁` and
  `((μ₇ + μ₆ |ω̄_xy(0)|) E_* + μ₆ μ₈ E_*² + |∂_xy F̄₁(0)|) / μ₈` (definition).
* `FrozenProfile.scalarBudget_le`: `b_k ≤ d_k E_* - λ E_*` (all profiles and budgets with the
  scalar inequalities `ScalarCertificates`).
* `FrozenProfile.hasDerivAt_scalarFunctional_four`,
  `FrozenProfile.hasDerivAt_scalarFunctional_five`: the two Taylor ODEs (5.79) with their forcing
  terms, from the jet equations (all histories whose jets solve the jet equations at the time).
* `FrozenProfile.abs_scalarForcing_zero_le` to `FrozenProfile.abs_scalarForcing_five_le`:
  `|B_k| / μ_k ≤ b_k` under `E_{4,0} ≤ E_*`, from bounds of the strain pairings (all states).
* `FrozenProfile.Spec.abs_scalarForcing_zero_le_of_certificates`,
  `FrozenProfile.Spec.abs_scalarForcing_one_le_of_certificates`,
  `FrozenProfile.Spec.abs_scalarForcing_three_le_of_certificates`,
  `FrozenProfile.Spec.abs_scalarForcing_two_le_of_certificates`: the same for the four strain
  scalars with the strain pairings bounded by the hypotheses `StrainCertificates` (all profiles
  with `P.Spec`, all split states with `E₄ ≤ E_*` whose forcing is within the tables).
* `FiniteRankData.abs_strainResponseForcing_le`: the finite-rank forcing of (5.78) is within
  `N_{Ŵ₂,ode}` (all coefficient functions within their bounds on `[0, t]`).
* `SpaceTimeCertificates.strain_bounds`: the three strain budgets of the kernels `c_ω(ω̂_m)` (all
  data with the hypothesis `SpaceTimeCertificates`).

## Relations

The bounds of the strain pairings are from `Stability/StrainForcing.lean`
(`FrozenProfile.Spec.abs_strainPairing_strainForcing_zero_le` and its companions), the scalars of
the energy are read with `abs_scalarFunctional_le_of_scalarEnergy`
(`Stability/NonlinearSupBounds.lean`), the Duhamel integrals are bounded with
`ofReal_abs_integral_mul_le` (`FiniteRank/Bounds.lean`), and the jet equations are those of
`FiniteRank/JetEvolution.lean`. The inequalities of the budgets are the fields of
`ScalarInequalities` (`Interfaces/Certificates.lean`).

`Stability/Bootstrap.lean` uses the dampings, the budgets and the six bounds of the forcing in
the bootstrap, `Stability/Characteristics.lean` uses the two Taylor ODEs, and
`Stability/Margins.lean` uses `FrozenProfile.scalarBudget_le`. For 3D Euler,
`EulerBlowup/Boundary/Stability/ScalarBounds.lean` and
`EulerBlowup/Boundary/Stability/JetScalars.lean` use the budgets and the bounds of the forcing.

## What stays open

The scalar inequalities, the strain budgets and the space-time bounds are hypotheses
(`NumericalBounds.scalar`, `NumericalBounds.strainBounds`, `NumericalBounds.spaceTimeBounds`).
The coefficient bounds (5.88), the regularity of the strain pairings and the domination of the
forcing tables are hypotheses of the statements here; along a split they are proved in
`Stability/FiniteRankStability.lean`. The four strain ODEs are in
`Stability/StrainComponents.lean`.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE PDE.Hyperbolic.Transport
open scoped Topology ENNReal

set_option linter.missingDocs true

/-! ### Dampings and budgets -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The dampings `d_k` of the six scalar components of `E₄`, in the order of `scalarFunctional`:
`-c̄_ω^N`, `-2 c̄_ω^N` (Part I (5.68)), `-λ̄` with the strain damping `λ̄` of (5.78), `-2 c̄_ω^N`,
and the rates `3 c̄_l / 2 - c̄_ω`, `2 c̄_l - c̄_ω` of the Taylor ODEs (5.79), with the exact `c̄_ω`.
The ODE of the `k`-th functional is `f' = -d_k f + B_k`. -/
def scalarDamping (strainDamping : ℝ) : Fin 6 → ℝ :=
  ![-P.numericalVorticityRate, -2 * P.numericalVorticityRate, -strainDamping,
    -2 * P.numericalVorticityRate, 3 * P.spatialRate / 2 - P.vorticityRate,
    2 * P.spatialRate - P.vorticityRate]

/-- The budgets `b_k` of the forcing of the six scalar components, scaled by `1/μ_k`, Part I,
Appendix D.1: `(Γ₀ + N₀ + μ₅₂ E_*)/μ₅₁`, `(Γ₁ + N₁)/μ₅₂`, `(Γ₃ + N₃ + μ₆₂ E_* + N_{Ŵ₂,ode})/μ₆`,
`(Γ₂ + N₂)/μ₆₂`, `(μ₆ |θ̄_xxy(0)| E_* + μ₆ μ₇ E_*² + |∂_xy F̄₂(0)|)/μ₇` and
`((μ₇ + μ₆ |ω̄_xy(0)|) E_* + μ₆ μ₈ E_*² + |∂_xy F̄₁(0)|)/μ₈`. -/
def scalarBudget (b : ScalarBudget) : Fin 6 → ℝ :=
  ![(b.strainLinear 0 + b.strainNonlinear 0 + scalarScale 1 * energyThreshold) / scalarScale 0,
    (b.strainLinear 1 + b.strainNonlinear 1) / scalarScale 1,
    (b.strainLinear 3 + b.strainNonlinear 3 + scalarScale 3 * energyThreshold +
      b.strainFiniteRank) / scalarScale 2,
    (b.strainLinear 2 + b.strainNonlinear 2) / scalarScale 3,
    (scalarScale 2 * |mixedDerivAtOrigin P.state.eta| * energyThreshold +
      scalarScale 2 * scalarScale 4 * (energyThreshold : ℝ) ^ 2 +
      |mixedDerivAtOrigin P.residual.eta|) / scalarScale 4,
    ((scalarScale 4 + scalarScale 2 * |mixedDerivAtOrigin P.vorticity|) * energyThreshold +
      scalarScale 2 * scalarScale 5 * (energyThreshold : ℝ) ^ 2 +
      |mixedDerivAtOrigin P.residual.omega|) / scalarScale 5]

/-- **The stability conditions of the scalar components**, Part I, Appendix D.1: the three lines
(D.17), the `c_ω(ω)` inequality and the two Taylor inequalities give `b_k ≤ d_k E_* - λ E_*`.
This is the margin between forcing and damping that Lemma A.2 needs for the scalars. Proof: one
field of the scalar inequalities for each `k`. -/
theorem scalarBudget_le {rate strainDamping : ℝ} {b : ScalarBudget}
    (h : ScalarCertificates P rate strainDamping b) (k : Fin 6) :
    P.scalarBudget b k ≤ P.scalarDamping strainDamping k * energyThreshold -
      rate * energyThreshold := by
  have h0 := h.strain_omega_cutoff
  have h1 := h.strain_eta_cutoff
  have h2 := h.strain_omega
  have h3 := h.strain_eta
  have h4 := h.taylor_theta
  have h5 := h.taylor_omega
  fin_cases k <;> simp only [scalarBudget, scalarDamping, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith

end FrozenProfile

/-! ### The finite-rank forcing of the `c_ω(ω)` ODE -/

namespace FiniteRankData

variable {D : FiniteRankData}

/-- **The finite-rank forcing of (5.78) is within `N_{Ŵ₂,ode}`**: if `|b_m(s)| ≤ c_m E + η_m` on
`[0, t]` (Part I (5.88), with an additive error `η_m ≥ 0` for coefficients that are only close to
the bounds), `|k_m(0)| ≤ s^I_m`, `|J_m| ≤ s^J_m` and `∫₀^∞ |k'_m - λ̄ k_m| ≤ s^D_m`, then
`|strainResponseForcing| ≤ E (∑_{m ≠ strain} c_m s^I_m + ∑_m c_m (s^J_m + s^D_m)) +
(∑_{m ≠ strain} η_m s^I_m + ∑_m η_m (s^J_m + s^D_m))`. -/
theorem abs_strainResponseForcing_le {b : D.Mode → ℝ → ℝ}
    {k' : D.Mode → ℝ → ℝ} {J : D.Mode → ℝ} {lbar t E : ℝ} {c η sI sJ sD : D.Mode → ℝ}
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hc : ∀ m, 0 ≤ c m) (hη : ∀ m, 0 ≤ η m) (hsD : ∀ m, 0 ≤ sD m)
    (hT : ∀ m, 0 < D.stoppingTime m)
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |b m s| ≤ c m * E + η m)
    (hI : ∀ m, |D.kernel none m 0| ≤ sI m) (hJ : ∀ m, |J m| ≤ sJ m)
    (hD : ∀ m, ∫⁻ τ in Ioi 0, ENNReal.ofReal |k' m τ - lbar * D.kernel none m τ| ≤
      ENNReal.ofReal (sD m)) :
    |D.strainResponseForcing b k' J lbar t| ≤
      E * (∑ m ∈ Finset.univ.erase (.inl none), c m * sI m +
        ∑ m, c m * (sJ m + sD m)) +
      (∑ m ∈ Finset.univ.erase (.inl none), η m * sI m + ∑ m, η m * (sJ m + sD m)) := by
  set A : D.Mode → ℝ := fun m ↦ c m * E + η m with hA
  have hct : ∀ m, 0 ≤ A m := fun m ↦ add_nonneg (mul_nonneg (hc m) hE) (hη m)
  have h1 : |∑ m ∈ Finset.univ.erase (.inl none), b m t *
      D.kernel none m 0| ≤ ∑ m ∈ Finset.univ.erase (.inl none), A m * sI m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (hC m t ⟨ht, le_rfl⟩) (hI m) (abs_nonneg _) (hct m)
  have h2 : ∀ m, |(∫ s in 0..t, b m s *
      (k' m (t - s) - lbar * D.kernel none m (t - s))) +
      (if D.stoppingTime m ≤ t then
        b m (t - D.stoppingTime m) * J m
      else 0)| ≤ A m * (sJ m + sD m) := by
    intro m
    have hint := ofReal_abs_integral_mul_le (a := fun s ↦ b m s)
      (G := fun τ ↦ k' m τ - lbar * D.kernel none m τ) ht (hC m)
    have hint' : |∫ s in 0..t, b m s *
        (k' m (t - s) - lbar * D.kernel none m (t - s))| ≤ A m * sD m := by
      have h' : ENNReal.ofReal |∫ s in 0..t, b m s *
          (k' m (t - s) - lbar * D.kernel none m (t - s))| ≤
          ENNReal.ofReal (A m) * ENNReal.ofReal (sD m) :=
        hint.trans (by gcongr; exact hD m)
      rwa [← ENNReal.ofReal_mul (hct m), ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (hct m) (hsD m))] at h'
    have hjump : |(if D.stoppingTime m ≤ t then
        b m (t - D.stoppingTime m) * J m
        else 0)| ≤ A m * sJ m := by
      split_ifs with hlt
      · rw [abs_mul]
        exact mul_le_mul (hC m _ ⟨by linarith, by linarith [hT m]⟩) (hJ m) (abs_nonneg _)
          (hct m)
      · rw [abs_zero]
        exact mul_nonneg (hct m) ((abs_nonneg _).trans (hJ m))
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ A m * sD m + A m * sJ m := add_le_add hint' hjump
      _ = _ := by ring
  unfold strainResponseForcing
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add h1 ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ ↦ h2 m))).trans (le_of_eq ?_)
  have hsum : ∀ (s : Finset D.Mode) (f : D.Mode → ℝ),
      ∑ m ∈ s, A m * f m = E * ∑ m ∈ s, c m * f m + ∑ m ∈ s, η m * f m := by
    intro s f
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [hA]; ring
  linear_combination hsum (Finset.univ.erase (.inl none)) sI +
    hsum Finset.univ (fun m ↦ sJ m + sD m)

end FiniteRankData

/-! ### The ODEs of the scalar components at regular times -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- **The Taylor ODE of `ω_xy(0)`**, (5.79): the jet equation of the full perturbation
(`hasDerivAt_perturbationJets`) is `d/dt ω_xy(0) = -(2 c̄_l - c̄_ω) ω_xy(0) + B₅` with
`B₅ = θ_xxy(0) + c_ω(ω) ω̄_xy(0) + a_{nl,1}(W)`. -/
theorem hasDerivAt_scalarFunctional_five {W₁ W : ℝ → PerturbationState} {t lbar : ℝ}
    (hjet : HasDerivAt (fun s ↦ mixedDerivAtOrigin (W s).omega)
      (P.jetRateOmega * mixedDerivAtOrigin (W t).omega + mixedDerivAtOrigin (W t).eta +
        strainAtOrigin (W t).omega * mixedDerivAtOrigin P.vorticity +
        P.nonlinearFunctional (W t) 0) t) :
    HasDerivAt (fun τ ↦ scalarFunctional (W₁ τ) (W τ) 5)
      (-P.scalarDamping lbar 5 * scalarFunctional (W₁ t) (W t) 5 +
        (scalarFunctional (W₁ t) (W t) 4 +
          scalarFunctional (W₁ t) (W t) 2 * mixedDerivAtOrigin P.vorticity +
          P.nonlinearFunctional (W t) 0)) t := by
  refine hjet.congr_deriv ?_
  simp only [scalarFunctional, scalarDamping, jetRateOmega, Matrix.cons_val]
  ring

/-- **The Taylor ODE of `θ_xxy(0) = η_xy(0)`**, (5.79):
`d/dt η_xy(0) = -(3 c̄_l/2 - c̄_ω) η_xy(0) + B₄` with `B₄ = c_ω(ω) θ̄_xxy(0) + a_{nl,2}(W)`, using
`ū_x(0) = c̄_ω - c̄_l / 2` (2.9). -/
theorem hasDerivAt_scalarFunctional_four {W₁ W : ℝ → PerturbationState} {t lbar : ℝ}
    (hjet : HasDerivAt (fun s ↦ mixedDerivAtOrigin (W s).eta)
      (P.jetRateTheta * mixedDerivAtOrigin (W t).eta +
        strainAtOrigin (W t).omega * mixedDerivAtOrigin P.state.eta +
        P.nonlinearFunctional (W t) 1) t) :
    HasDerivAt (fun τ ↦ scalarFunctional (W₁ τ) (W τ) 4)
      (-P.scalarDamping lbar 4 * scalarFunctional (W₁ t) (W t) 4 +
        (scalarFunctional (W₁ t) (W t) 2 * mixedDerivAtOrigin P.state.eta +
          P.nonlinearFunctional (W t) 1)) t := by
  refine hjet.congr_deriv ?_
  simp only [scalarFunctional, scalarDamping, jetRateTheta, vorticityRate, Matrix.cons_val]
  ring

end FrozenProfile

/-! ### The forcing of the scalar components within the budgets -/

namespace FrozenProfile

variable (P : FrozenProfile)

private theorem scalarScale_pos (k : Fin 6) : (0 : ℝ) < scalarScale k := by
  fin_cases k <;> norm_num [scalarScale]

/-- **The forcing of `c_ω(ω₁ χ_ode)` within its budget**: with `|c_ω(η₁ χ_ode)| ≤ μ₅₂ E_*` and
`(4/π) |⟨G₁, χ_ode f_*⟩| ≤ Γ₀ + N₀`, `|B₀| / μ₅₁ ≤ (Γ₀ + N₀ + μ₅₂ E_*) / μ₅₁`. -/
theorem abs_scalarForcing_zero_le (b : ScalarBudget) {W₁ W : PerturbationState} {G : ℝ}
    (hE : scalarEnergy W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hG : 4 / Real.pi * |G| ≤ b.strainLinear 0 + b.strainNonlinear 0) :
    1 / (scalarScale 0 : ℝ) * |scalarFunctional W₁ W 1 - 4 / Real.pi * G| ≤
      P.scalarBudget b 0 := by
  have h1 := abs_scalarFunctional_le_of_scalarEnergy energyThreshold_pos.le hE 1
  have hpi : 0 < 4 / Real.pi := by positivity
  simp only [scalarBudget, Matrix.cons_val_zero]
  rw [one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (scalarScale_pos 0).le
  calc |scalarFunctional W₁ W 1 - 4 / Real.pi * G| ≤
        |scalarFunctional W₁ W 1| + 4 / Real.pi * |G| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hpi]
    _ ≤ _ := by linarith

/-- **The forcing of `c_ω(η₁ χ_ode)` within its budget**: `|B₁| / μ₅₂ ≤ (Γ₁ + N₁) / μ₅₂`. -/
theorem abs_scalarForcing_one_le (b : ScalarBudget) {G : ℝ}
    (hG : 4 / Real.pi * |G| ≤ b.strainLinear 1 + b.strainNonlinear 1) :
    1 / (scalarScale 1 : ℝ) * |-(4 / Real.pi) * G| ≤ P.scalarBudget b 1 := by
  have hpi : 0 < 4 / Real.pi := by positivity
  simp only [scalarBudget, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [one_div_mul_eq_div, abs_mul, abs_neg, abs_of_pos hpi]
  exact div_le_div_of_nonneg_right hG (scalarScale_pos 1).le

/-- **The forcing of `c_ω(η₁)` within its budget**: `|B₃| / μ₆₂ ≤ (Γ₂ + N₂) / μ₆₂`. -/
theorem abs_scalarForcing_three_le (b : ScalarBudget) {G : ℝ}
    (hG : 4 / Real.pi * |G| ≤ b.strainLinear 2 + b.strainNonlinear 2) :
    1 / (scalarScale 3 : ℝ) * |-(4 / Real.pi) * G| ≤ P.scalarBudget b 3 := by
  have hpi : 0 < 4 / Real.pi := by positivity
  simp only [scalarBudget, Matrix.cons_val]
  rw [one_div_mul_eq_div, abs_mul, abs_neg, abs_of_pos hpi]
  exact div_le_div_of_nonneg_right hG (scalarScale_pos 3).le

/-- **The forcing of `c_ω(ω)` within its budget**: with `|c_ω(η₁)| ≤ μ₆₂ E_*`,
`(4/π) |⟨G₁, f_*⟩| ≤ Γ₃ + N₃` and the damping defect and finite-rank forcing within
`N_{Ŵ₂,ode}`, `|B₂| / μ₆ ≤ (Γ₃ + N₃ + μ₆₂ E_* + N_{Ŵ₂,ode}) / μ₆`. -/
theorem abs_scalarForcing_two_le (b : ScalarBudget) {W₁ W : PerturbationState}
    {G δC Rf : ℝ} (hE : scalarEnergy W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hG : 4 / Real.pi * |G| ≤ b.strainLinear 3 + b.strainNonlinear 3)
    (hR : |δC| + |Rf| ≤ b.strainFiniteRank) :
    1 / (scalarScale 2 : ℝ) * |scalarFunctional W₁ W 3 - 4 / Real.pi * G + δC + Rf| ≤
      P.scalarBudget b 2 := by
  have h3 := abs_scalarFunctional_le_of_scalarEnergy energyThreshold_pos.le hE 3
  have hpi : 0 < 4 / Real.pi := by positivity
  simp only [scalarBudget, Matrix.cons_val]
  rw [one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (scalarScale_pos 2).le
  have : |scalarFunctional W₁ W 3 - 4 / Real.pi * G + δC + Rf| ≤
      |scalarFunctional W₁ W 3| + 4 / Real.pi * |G| + |δC| + |Rf| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans ?_) le_rfl)) le_rfl)
    rw [abs_mul, abs_of_pos hpi]
  linarith

/-- **The forcing of `θ_xxy(0)` within its budget** under `E_{4,0} ≤ E_*`:
`|c_ω(ω) θ̄_xxy(0) + c_ω(ω) θ_xxy(0) + ∂_xy F̄₂(0)| / μ₇ ≤
(μ₆ |θ̄_xxy(0)| E_* + μ₆ μ₇ E_*² + |∂_xy F̄₂(0)|) / μ₇`. -/
theorem abs_scalarForcing_four_le (b : ScalarBudget) {W₁ W : PerturbationState}
    (hE : scalarEnergy W₁ W ≤ ENNReal.ofReal energyThreshold) :
    1 / (scalarScale 4 : ℝ) * |scalarFunctional W₁ W 2 * mixedDerivAtOrigin P.state.eta +
      P.nonlinearFunctional W 1| ≤ P.scalarBudget b 4 := by
  have hE0 := energyThreshold_pos.le
  have h2 := abs_scalarFunctional_le_of_scalarEnergy hE0 hE 2
  have h4 := abs_scalarFunctional_le_of_scalarEnergy hE0 hE 4
  simp only [scalarBudget, Matrix.cons_val]
  rw [one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (scalarScale_pos 4).le
  have hnl : P.nonlinearFunctional W 1 = scalarFunctional W₁ W 2 * scalarFunctional W₁ W 4 +
      mixedDerivAtOrigin P.residual.eta := rfl
  rw [hnl]
  have hm2 : 0 ≤ (scalarScale 2 : ℝ) := (scalarScale_pos 2).le
  calc _ ≤ |scalarFunctional W₁ W 2| * |mixedDerivAtOrigin P.state.eta| +
        |scalarFunctional W₁ W 2| * |scalarFunctional W₁ W 4| +
        |mixedDerivAtOrigin P.residual.eta| := by
        rw [← abs_mul, ← abs_mul, ← add_assoc]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ scalarScale 2 * energyThreshold * |mixedDerivAtOrigin P.state.eta| +
        scalarScale 2 * energyThreshold * (scalarScale 4 * energyThreshold) +
        |mixedDerivAtOrigin P.residual.eta| := by
        gcongr
    _ = _ := by ring

/-- **The forcing of `ω_xy(0)` within its budget** under `E_{4,0} ≤ E_*`:
`|θ_xxy(0) + c_ω(ω) ω̄_xy(0) + c_ω(ω) ω_xy(0) + ∂_xy F̄₁(0)| / μ₈ ≤
((μ₇ + μ₆ |ω̄_xy(0)|) E_* + μ₆ μ₈ E_*² + |∂_xy F̄₁(0)|) / μ₈`. -/
theorem abs_scalarForcing_five_le (b : ScalarBudget) {W₁ W : PerturbationState}
    (hE : scalarEnergy W₁ W ≤ ENNReal.ofReal energyThreshold) :
    1 / (scalarScale 5 : ℝ) * |scalarFunctional W₁ W 4 +
      scalarFunctional W₁ W 2 * mixedDerivAtOrigin P.vorticity + P.nonlinearFunctional W 0| ≤
      P.scalarBudget b 5 := by
  have hE0 := energyThreshold_pos.le
  have h2 := abs_scalarFunctional_le_of_scalarEnergy hE0 hE 2
  have h4 := abs_scalarFunctional_le_of_scalarEnergy hE0 hE 4
  have h5 := abs_scalarFunctional_le_of_scalarEnergy hE0 hE 5
  simp only [scalarBudget, Matrix.cons_val]
  rw [one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (scalarScale_pos 5).le
  have hnl : P.nonlinearFunctional W 0 = scalarFunctional W₁ W 2 * scalarFunctional W₁ W 5 +
      mixedDerivAtOrigin P.residual.omega := rfl
  rw [hnl]
  calc _ ≤ |scalarFunctional W₁ W 4| +
        |scalarFunctional W₁ W 2| * |mixedDerivAtOrigin P.vorticity| +
        |scalarFunctional W₁ W 2| * |scalarFunctional W₁ W 5| +
        |mixedDerivAtOrigin P.residual.omega| := by
        rw [← abs_mul, ← abs_mul, ← add_assoc]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ scalarScale 4 * energyThreshold +
        scalarScale 2 * energyThreshold * |mixedDerivAtOrigin P.vorticity| +
        scalarScale 2 * energyThreshold * (scalarScale 5 * energyThreshold) +
        |mixedDerivAtOrigin P.residual.omega| := by
        gcongr
        exact (abs_nonneg _).trans h2
    _ = _ := by ring

end FrozenProfile

/-! ### The budgets from the certificates -/

namespace FrozenProfile

variable {P : FrozenProfile}

/-- **(D.17), first line, as the budget of the component `c_ω(ω₁ χ_ode)`**: under `E₄ ≤ E_*`, the
certificates, a split state and the forcing tables, `|B₀| / μ₅₁ ≤ b₀`. Proof:
`abs_scalarForcing_zero_le` with the bound of the strain pairing of the forcing from
`Stability/StrainForcing.lean`. -/
theorem Spec.abs_scalarForcing_zero_le_of_certificates (hP : P.Spec) {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hR : ResidualCertificates P D.approx br)
    (hSc : StrainCertificates P D lbar bs br bt bf)
    (hc : D.approx.IsRemainderBound bf.vorticityVelocity)
    {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hS : IsSplitState P D.approx W₁ W W₂ ψ₁ ψ)
    (hB : ∀ y ∈ quadrant, bf.Dominates P D.approx W₂ R ψ y)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hI : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ odeCutoff 0) :
    1 / (scalarScale 0 : ℝ) * |scalarFunctional W₁ W 1 -
      4 / Real.pi * strainPairing odeCutoff (P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ 0)| ≤
      P.scalarBudget bs 0 :=
  P.abs_scalarForcing_zero_le bs ((scalarEnergy_le_energy₄ W₁ W).trans hE)
    (hP.abs_strainPairing_strainForcing_zero_le (k := 0) hR hSc hc hS hB hE rfl
      (abs_scalarFunctional_le energyThreshold_nonneg hE 0) hI)

/-- **(D.17), second line, as the budget of the component `c_ω(η₁ χ_ode)`**. -/
theorem Spec.abs_scalarForcing_one_le_of_certificates (hP : P.Spec) {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hR : ResidualCertificates P D.approx br)
    (hSc : StrainCertificates P D lbar bs br bt bf)
    (hc : D.approx.IsRemainderBound bf.vorticityVelocity)
    {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hS : IsSplitState P D.approx W₁ W W₂ ψ₁ ψ)
    (hB : ∀ y ∈ quadrant, bf.Dominates P D.approx W₂ R ψ y)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hI : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ odeCutoff 1) :
    1 / (scalarScale 1 : ℝ) *
      |-(4 / Real.pi) * strainPairing odeCutoff (P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ 1)| ≤
      P.scalarBudget bs 1 :=
  P.abs_scalarForcing_one_le bs
    (hP.abs_strainPairing_strainForcing_one_le (k := 1) hR hSc hc hS hB hE rfl
      (abs_scalarFunctional_le energyThreshold_nonneg hE 1) hI)

/-- **(D.17), third line, as the budget of the component `c_ω(η₁)`**. -/
theorem Spec.abs_scalarForcing_three_le_of_certificates (hP : P.Spec) {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hR : ResidualCertificates P D.approx br)
    (hSc : StrainCertificates P D lbar bs br bt bf)
    (hc : D.approx.IsRemainderBound bf.vorticityVelocity)
    {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ : ℝ^2 → ℝ} (hS : IsSplitState P D.approx W₁ W W₂ ψ₁ ψ)
    (hB : ∀ y ∈ quadrant, bf.Dominates P D.approx W₂ R ψ y)
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold)
    (hI : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ 1 1) :
    1 / (scalarScale 3 : ℝ) *
      |-(4 / Real.pi) * strainPairing 1 (P.strainForcing D.approx W₁ W W₂ R ψ₁ ψ 1)| ≤
      P.scalarBudget bs 3 := by
  refine P.abs_scalarForcing_three_le bs ?_
  have hγ : |strainAtOrigin (fun y ↦ W₁.eta y * strainCutoff 2 y)| ≤
      strainEnergyScale 2 * energyThreshold := by
    have h := abs_scalarFunctional_le energyThreshold_nonneg hE 3
    simpa [strainCutoff, strainEnergyScale, scalarFunctional] using h
  exact hP.abs_strainPairing_strainForcing_one_le (k := 2) hR hSc hc hS hB hE rfl hγ hI

end FrozenProfile

/-! ### The `c_ω(ω)` inequality from the certificates -/

/-- The strain budgets of the space-time certificates for the kernels `k_m = c_ω(ω̂_m)`, when the
derivative witnesses `k'_m` agree a.e. on `(0, ∞)` with the derivatives of the kernels and the
jumps `J_m` are the strains `c_ω(J_m)` of the stopping jumps: `|k_m(0)| ≤ s^I_m`,
`|J_m| ≤ s^J_m` and `∫₀^∞ |k'_m - λ̄ k_m| ≤ s^D_m`. -/
theorem SpaceTimeCertificates.strain_bounds {P : FrozenProfile} {D : FiniteRankData}
    {lbar : ℝ} {b : SpaceTimeBudget D} (hST : SpaceTimeCertificates P D lbar b)
    {k' : D.Mode → ℝ → ℝ} {J : D.Mode → ℝ}
    (hk' : ∀ m, k' m =ᵐ[volume.restrict (Ioi 0)] deriv (D.kernel none m))
    (hJ : ∀ m, J m = strainAtOrigin (D.jump m).omega) :
    (∀ m, |D.kernel none m 0| ≤ b.strainInitial m) ∧ (∀ m, |J m| ≤ b.strainJump m) ∧
      ∀ m, ∫⁻ τ in Ioi 0, ENNReal.ofReal |k' m τ - lbar * D.kernel none m τ| ≤
        ENNReal.ofReal (b.strainDefect m) := by
  refine ⟨fun m ↦ (hST.strain_le m).1, fun m ↦ hJ m ▸ (hST.strain_le m).2.1, fun m ↦ ?_⟩
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (hST.strain_le m).2.2
  filter_upwards [hk' m] with τ hτ
  rw [hτ, Real.eNorm_eq_ofReal_abs]
  rfl

namespace FrozenProfile

variable {P : FrozenProfile}

/-- **The `c_ω(ω)` inequality as the budget of the component `c_ω(ω)`**, Part I, Appendix D.1,
under `E₄ ≤ E_*`, the certificates, nonnegative coefficient budgets `c_m` (in the bundle,
`Certificates.coefficient_nonneg`), the coefficient bounds `|b_m| ≤ c_m E_*` on `[0, t]`
(Part I (5.88)) and the bridges of the strain kernels to the space-time certificates. Proof:
`abs_scalarForcing_two_le`; the strain pairing is bounded as for the other scalars, and the
damping defect and the finite-rank forcing by `FiniteRankData.abs_strainResponseForcing_le` with
`SpaceTimeCertificates.strain_bounds`. -/
theorem Spec.abs_scalarForcing_two_le_of_certificates (hP : P.Spec) {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hR : ResidualCertificates P D.approx br)
    (hSc : StrainCertificates P D lbar bs br bt bf)
    (hST : SpaceTimeCertificates P D lbar bt) (hcoef : ∀ m, 0 ≤ bt.coefficient m)
    (hc : D.approx.IsRemainderBound bf.vorticityVelocity)
    {W₁ W : ℝ → PerturbationState} {W₂ R : PerturbationState} {ψ₁ ψ : ℝ^2 → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hS : IsSplitState P D.approx (W₁ t) (W t) W₂ ψ₁ ψ)
    (hB : ∀ y ∈ quadrant, bf.Dominates P D.approx W₂ R ψ y)
    (hE : energy₄ (W₁ t) (W t) ≤ ENNReal.ofReal energyThreshold)
    (hI : P.IsStrainRegular D.approx (W₁ t) (W t) W₂ R ψ₁ ψ 1 0)
    {k' : D.Mode → ℝ → ℝ} {J : D.Mode → ℝ}
    (hk' : ∀ m, k' m =ᵐ[volume.restrict (Ioi 0)] deriv (D.kernel none m))
    (hJ : ∀ m, J m = strainAtOrigin (D.jump m).omega)
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |D.coefficient P (W₁ s) (W s) m| ≤
      bt.coefficient m * energyThreshold) :
    1 / (scalarScale 2 : ℝ) * |scalarFunctional (W₁ t) (W t) 3 -
        4 / Real.pi * strainPairing 1 (P.strainForcing D.approx (W₁ t) (W t) W₂ R ψ₁ ψ 0) +
        (P.numericalVorticityRate + D.kernel none (.inl none) 0 - lbar) *
          strainAtOrigin (W₁ t).omega +
        D.strainResponseForcing (fun m s ↦ D.coefficient P (W₁ s) (W s) m) k' J lbar t| ≤
      P.scalarBudget bs 2 := by
  have hE0 := energyThreshold_nonneg
  have hint : IntegrableOn (fun y ↦ strainKernel y * (W₁ t).omega y) quadrant :=
    hI.pairing.congr_fun (fun y _ ↦ by simp) isOpen_quadrant.measurableSet
  have h5 := hSc.abs_strainAtOrigin_le hE0 hE hint
  have hγ : |strainAtOrigin (fun y ↦ (W₁ t).omega y * strainCutoff 3 y)| ≤
      strainEnergyScale 3 * energyThreshold := by
    simpa [strainCutoff, strainEnergyScale] using h5
  have hG := hP.abs_strainPairing_strainForcing_zero_le (k := 3) hR hSc hc hS hB hE rfl hγ hI
  obtain ⟨hsI, hsJ, hsD⟩ := hST.strain_bounds hk' hJ
  have hRf := D.abs_strainResponseForcing_le
    (b := fun m s ↦ D.coefficient P (W₁ s) (W s) m) (k' := k') (J := J) (η := fun _ ↦ 0)
    (lbar := lbar) ht hE0 hcoef (fun _ ↦ le_rfl) hSc.strainDefect_nonneg
    hST.stoppingTime_pos (fun m s hs ↦ by rw [add_zero]; exact hC m s hs) hsI hsJ hsD
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at hRf
  have hδ : |(P.numericalVorticityRate + D.kernel none (.inl none) 0 - lbar) *
      strainAtOrigin (W₁ t).omega| ≤
      |P.numericalVorticityRate + strainAtOrigin (D.solution (.inl none) 0).omega -
        lbar| * (vorticityStrainScale * energyThreshold) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  refine P.abs_scalarForcing_two_le bs ((scalarEnergy_le_energy₄ _ _).trans hE) hG ?_
  refine le_trans ?_ hSc.finiteRank_le
  have : D.kernel none (.inl none) 0 = strainAtOrigin (D.solution (.inl none) 0).omega := rfl
  linarith

end FrozenProfile

end Boussinesq.BoundaryBlowup
