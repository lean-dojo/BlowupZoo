/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairPerturbation
public import NavierStokes.Nonuniqueness.Exact.Candidates.WeakIdentities
public import NavierStokes.Nonuniqueness.Exact.Candidates.Correction
public import NavierStokes.Nonuniqueness.Exact.Candidates.GreenIdentity
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddResidual
public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualRule
public import NavierStokes.Nonuniqueness.Exact.Data.Auxiliary
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Conclusion
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Coercivity
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Estimates
public import PDE.Fluid.NavierStokes.Stationary.SolenoidalDensity
public import Upstream.PDEAtlas.Analysis.Operator.GramAllowance
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldGram
public import PDE.Fluid.NavierStokes.Stationary.StrainPairing

/-!
# The bound (4.87) of `M₅^v` for the November data, reduced to finitely many numbers

## Motivation

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray-Hopf solutions to the unforced
incompressible 3D Navier-Stokes Equation*, arXiv:2509.25116v3, print `M₅^v ≤ 15` in (4.87),
p. 43, "a dual weighted-energy bound on the eigenvalue functional" of (4.49) to (4.51), p. 39.
The statement `November.EigenvalueFunctionalLe` bounds the functional `f ↦ ⟨g₀, f⟩` on the
divergence-free odd fields of `H¹(ℝ³)³` orthogonal to `v̄`, by `15 ‖f‖_{H¹,η}` at `η = 0.23187`.
Which integrals of the stored fields does a computation have to enclose to prove it?

## The idea

This is Step 7 of the authors' computation (`docs/paper_code_map.md`, "Direct mass-weighted
M5", and `notebooks/verify_auxiliary_field_bound.ipynb`).

* The field is `g₀ = h₀ - ∑_j c_j q_j` with `c_j = -⟨h₀, φ_j^v⟩` and `q_j = Q ψ̄_j / ν_j`.
* The numbers `c_j` are not computed. The field `Φ_j` of the file `phi_odd/up_phi_j.mat`
  satisfies `𝓛^U Φ_j - λ̄ Φ_j - ∇p_j = R_j` with `R_j = E_j - Q ψ̄_j + μ_j v̄`, where `μ_j` is
  the stored multiplier and `E_j` the raw residual. The fields `Φ_j` and `v̄` lie in the graph
  domain of the linearization, where the equation of `Φ_j` can be tested with `v̄` and the
  adjoint identity `⟨𝓛^U w, v̄⟩ = ⟨h₀, w⟩ + ⟨w, v̄⟩` holds. With `⟨E^v, v̄⟩ = 0` and
  `‖v̄‖ = 1` this gives `c_j = ⟨R_j, v̄⟩ = μ_j - ⟨Q ψ̄_j, v̄⟩ + ⟨E_j, v̄⟩`.
* For centres `c⁰_j` and radii `a_j ≥ |μ_j - ⟨Q ψ̄_j, v̄⟩ - c⁰_j|`, the field
  `∑_j (c_j - c⁰_j) q_j` has `L²` norm at most `δ = √(aᵀ|GQ|a) + √tr(GR·GQ)`, with `GQ` and `GR`
  the Gram matrices of the `q_j` and of the `E_j`. The second term is the Hilbert-Schmidt
  bound, with `‖v̄‖ = 1`.
* For the stored trial `w̄` of `up_w.mat` with its pressure `p` and multiplier `λ_w`, let
  `w⊥ = w̄ - ⟨w̄, v̄⟩ v̄`, `Y₀ = h₀ + v̄/2 - ∑_j c⁰_j q_j - λ_w v̄` and `Z = Y₀ + Δw⊥ - ∇p`. For
  every divergence-free `f ∈ H¹`, `⟨Y₀, f⟩ = ⟨∇w⊥, ∇f⟩ + ⟨Z, f⟩`, and (4.51) bounds the right
  side by `(‖∇w⊥‖² + ‖Z‖²/η)^{1/2} ‖f‖_{H¹,η}`.
* For `f` orthogonal to `v̄`, `⟨g₀, f⟩ = ⟨Y₀, f⟩ - ⟨∑_j (c_j - c⁰_j) q_j, f⟩`, so
  `|⟨g₀, f⟩| ≤ (√(w₁ + z₂/η) + δ/√η) ‖f‖_{H¹,η}` if `‖∇w⊥‖² ≤ w₁` and `‖Z‖² ≤ z₂`.

### Readings

* The notes carry a third term `ε_v √(bᵀ GQ b)` in `δ`, from `-b_j ⟨v̄, E^v⟩` in the coefficient
  identity. Here `⟨E^v, v̄⟩ = 0` exactly (`November.orthogonal`), so the term is absent and
  (4.66) is not used.
* The notes write `ν_j t_j` with `t_j = ⟨q_j, v̄⟩`. The radii are stated with `⟨Q ψ̄_j, v̄⟩`,
  which is the same number (`integral_inner_Q_psiOdd_vbar`).
* The notebook sets `eta_v = dt("0.232")`. The paper prints the weight `0.23187` in (4.87), and
  so does the statement `EigenvalueFunctionalLe`. The bound at `0.23187` gives the bound at `0.232`
  (`Eigenpair.abs_le_mul_sqrt_of_weight_le`), not the other way round, so the numbers `w₁`, `z₂`,
  `σ`, `τ` have to satisfy the last hypothesis at `0.23187`.
* The pressure of the trial enters as `-∇p` with the stored sign, as the notebook writes it.
  The bound holds for either sign.
* (4.50) of the paper has `g₀` itself in the residual, `E = g₀ + Δw - ∇p - α v̄`, and no
  allowance. The authors' computation replaces `g₀` by `Y₀`, with fixed centres in the place of
  the coefficients, and adds the allowance `δ/√η`; this module follows the computation.

## Main results

All for one example, the November data, except the first two.

* `SpectralProfile.DecayingFieldBounds.norm_gradientCLM_velocityH1_sq` (all decaying fields
  that are divergence free away from the origin): the gradient norm of the `H¹` element is the
  integral of the classical derivative.
* `November.weakEigenResidual_of_decaying` (all decaying divergence-free fields, all pressures
  of level 8's odd layout): the weak residual equation at the November profile.
* `November.sourceCoeff`, `g0_eq`: the numbers `c_j` and `g₀ = h₀ - ∑_j c_j q_j`.
* `November.integral_inner_h0_vbar`: `⟨h₀, v̄⟩ = λ̄ - 1`.
* `November.sourceCoeff_eq_integral_inner_of_weakEigenResidual`: `c_j = ⟨R, v̄⟩` for every
  square integrable `R` with the weak residual equation of `Φ_j`.
* `November.sourceCoeff_eq`, `sourceCoeff_eq_mul`: the coefficient identity
  `c_j = μ_j - ⟨Q ψ̄_j, v̄⟩ + ⟨E_j, v̄⟩ = μ_j - ν_j t_j + ⟨E_j, v̄⟩`.
* `November.norm_sourceError_le`: the source allowance `‖∑_j (c_j - c⁰_j) q_j‖ ≤ √σ + √τ`, with
  the trace of the authors' computation.
* `November.abs_sourceCoeff_sub_le`, `norm_sourceError_le_of_coeff`: the source allowance `√σ`
  from radii of the source coefficients, into which the pairings `⟨E_j, v̄⟩` enter.
* `November.rawAuxiliary`, `auxiliaryMultiplier`, `auxiliaryPressure`, `auxiliaryPerp`,
  `auxiliarySource`, `auxiliaryResidual`: the trial, `λ_w`, `p`, `w⊥`, `Y₀` and `Z`.
* `November.inner_gradientCLM_auxiliaryPerpH1`, `integral_inner_auxiliarySource`,
  `abs_integral_inner_auxiliarySource_le`, `norm_gradientCLM_auxiliaryPerpH1_sq_eq_neg`:
  `⟨∇w⊥, ∇f⟩ = -⟨Δw⊥ - ∇p, f⟩`, the identity `⟨Y₀, f⟩ = ⟨∇w⊥, ∇f⟩ + ⟨Z, f⟩` and the dual bound,
  for every divergence-free `f ∈ H¹(ℝ³)³`, and `‖∇w⊥‖² = -⟨Δw⊥ - ∇p, w⊥⟩`.
* `November.eigenvalue_functional_le_of_sourceError_le`: `EigenvalueFunctionalLe` from bounds of
  `‖∇w⊥‖²`, of `‖Z‖²` and of the source error, and one inequality between numbers.
* `November.eigenvalue_functional_le_of_bounds`, `eigenvalue_functional_le_of_coeff`: its two cases,
  with the trace (five inequalities between integrals of the stored fields and numbers, the authors'
  form) and with radii of the source coefficients (no trace, no Gram matrix of the residual
  columns).

## Relations

Uses `November.weakForm_vbar_eq_inner_h0`, `weakEigenResidual`, `orthogonal`, `norm_massCLM_vbarH1`,
`inner_massField_eigenResidual_vbarH1`, `Eigenpair.exists_graphDomain_of_weakEigenResidual`,
`Eigenpair.linearization_apply_eq_inner_h0`, `Eigenpair.abs_inner_add_inner_le_h1Norm`,
`Eigenpair.abs_add_le_mul_sqrt`, `Stationary.mem_topologicalClosure_span_solenoidalTestFields`,
`PDE.Analysis.Operator.norm_sum_add_inner_smul_le`, `norm_sum_smul_sq_le_abs_gram` (staged) and
`Selfsimilar.sum_smul_massField`. The raw residuals `November.rawResidualOdd` are those of
`Candidates/OddResidual.lean`. `November.weakEigenResidual` is `weakEigenResidual_of_decaying`
at `v̄` with the constant `-1 / ‖v_raw‖`. `EigenvalueFunctionalLe` is one of the printed bounds that
`November.propositions_of_printed` (`Candidates/EigenpairPerturbation.lean`) assumes.

## What stays open

The integral inequalities and the numerical one need a certificate. The numbers are fixed in
`ExactCert/OddMatrix/Enclosures.lean` (`OddMatrix.AuxiliaryEnclosures.eigenvalue_functional_le`,
the form with the pairings), which says which of the inequalities are theorems. The form with
the trace is stated here for all numbers and is used with none: no theorem bounds the trace.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry PDE
open CAS.Numerics (binary64DyadicValue)
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.SpectralProfile

/-- **The gradient norm of the `H¹` element of a decaying field**, for all decaying fields that
are divergence free away from the origin: `‖∇v‖²_{L²} = ∫ ∑ᵢ |∂ᵢv|²`, the integral of the
squared Frobenius norm of the classical derivative. -/
theorem DecayingFieldBounds.norm_gradientCLM_velocityH1_sq {v : ℝ^3 → ℝ^3}
    (hv : DecayingFieldBounds v) (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) :
    ‖Stationary.gradientCLM (hv.velocityH1 hdiv)‖ ^ 2 =
      ∫ x, ∑ i : Fin 3, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [← Stationary.integral_sum_gradientRepresentative_sq]
  refine integral_congr_ae ?_
  filter_upwards [hv.gradientRepresentative_velocityH1_eq_fderiv_ae hdiv] with x hx
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k i]

end NavierStokes.SpectralProfile

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "Eo" => Selfsimilar.DilationTestSpace.space oddSolenoidalTestSpace

/-! ### The weak residual equation of a decaying field with a pressure -/

/-- **The weak residual equation of a decaying field**, for every decaying field `Φ` that is
divergence free away from the origin, every pressure `P` of level 8's odd layout with a
positive scale, every constant `c` and every number `lam`: for every smooth compactly supported
divergence-free `φ`, the weak eigenvalue density of `Φ` at the profile `Ū` with `μ = -lam` is
integrable, and

`∫ weakEigenDensity Ū (-lam) Φ φ = ∫ (𝓛^U Φ - lam Φ + c ∇P)·φ`.

The density at `μ = 0` integrates to `∫ (𝓛^U Φ)·φ`
(`DecayingFieldBounds.integral_inner_profileAdjoint`), the shift of `μ` adds `-lam ∫ Φ·φ`, and
the gradient of the pressure pairs to zero with `φ`. `November.weakEigenResidual` is the case
of `v̄` and `q̄`. -/
theorem weakEigenResidual_of_decaying {Φ : ℝ^3 → ℝ^3} (hΦ : DecayingFieldBounds Φ)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence Φ x = 0) {M L : ℕ}
    (P : FiniteRank.OddCoefficients M L) (hP : 0 < P.scale) (c lam : ℝ) :
    WeakEigenResidual Ubar lam (hΦ.velocityH1 hdiv)
      (fun x ↦ linearizedVelocityResidual Ubar Φ lam x + c • gradient P.cartesianPressure x) := by
  intro φ hφ
  obtain ⟨hUc, hU1, hUdiv, hUD⟩ := classical_Ubar
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hrep := hΦ.representative_velocityH1_ae hdiv
  -- The density at `μ = 0` is the pairing of `𝓛^U Φ` with `φ`.
  obtain ⟨hint0, hI0⟩ := integral_weakEigenDensity_eq_integral_inner_profileAdjoint hUc hU1
    hUdiv hUD hΦ.continuous (fun _ hx ↦ (hΦ.contDiffAt hx).of_le (by simp))
    (fun _ hx ↦ hdiv hx) hΦ.locallyIntegrable_partialDeriv hrep
    (hΦ.gradientRepresentative_velocityH1_ae hdiv) hφ.1 hφ.2.1
  have hL := hΦ.integral_inner_profileAdjoint hdiv hUc hU1 hUdiv hUD hφ.1 hφ.2.1
  -- The shift of the eigenvalue.
  have hshift : weakEigenDensity Ubar (-lam) (hΦ.velocityH1 hdiv) φ = fun x ↦
      weakEigenDensity Ubar 0 (hΦ.velocityH1 hdiv) φ x +
        -lam * ⟪Stationary.representative (hΦ.velocityH1 hdiv) x, φ x⟫ :=
    funext fun x ↦ by
      have h := weakEigenDensity_add_eigenvalue Ubar 0 (-lam) (hΦ.velocityH1 hdiv) φ x
      rwa [zero_add] at h
  have hpairI : Integrable
      (fun x ↦ ⟪Stationary.representative (hΦ.velocityH1 hdiv) x, φ x⟫) volume :=
    integrable_inner_of_memLp_two (Stationary.memLp_representative _) hφ2
  have hpair : ∫ x, ⟪Stationary.representative (hΦ.velocityH1 hdiv) x, φ x⟫ =
      ∫ x, ⟪Φ x, φ x⟫ :=
    integral_congr_ae (by
      filter_upwards [hrep] with x hx
      rw [hx])
  -- The pressure term.
  have hgp : MemLp (fun x ↦ c • gradient P.cartesianPressure x) 2 volume := by
    have h := P.memLp_two_gradient_cartesianPressure hP
    simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at h
    exact h.const_smul c
  have hq0 : ∫ x, ⟪c • gradient P.cartesianPressure x, φ x⟫ = 0 := by
    have h := integral_inner_gradient_eq_zero
      ((P.memLp_two_cartesianPressure hP).locallyIntegrable (by norm_num))
      (P.hasWeakDerivativeOn_cartesianPressure hP)
      (fun i ↦ (P.memLp_two_partialDeriv_cartesianPressure hP i).locallyIntegrable
        (by norm_num)) hφ
    simp only [real_inner_smul_left]
    rw [integral_const_mul, h, mul_zero]
  -- The pairing of the residual with `φ`.
  have hLint : Integrable (fun x ↦ ⟪stationaryVelocityLinearization Ubar Φ x, φ x⟫) volume :=
    integrable_inner_of_memLp_two (hΦ.memLp_two_stationaryVelocityLinearization
      (profile.baseFieldBounds profile_scale_pos)) hφ2
  have hvint : Integrable (fun x ↦ ⟪Φ x, φ x⟫) volume :=
    integrable_inner_of_memLp_two hΦ.memLp_two hφ2
  have hqint : Integrable (fun x ↦ ⟪c • gradient P.cartesianPressure x, φ x⟫) volume :=
    integrable_inner_of_memLp_two hgp hφ2
  have hres : ∫ x, ⟪linearizedVelocityResidual Ubar Φ lam x +
      c • gradient P.cartesianPressure x, φ x⟫ =
        (∫ x, ⟪stationaryVelocityLinearization Ubar Φ x, φ x⟫) - lam * ∫ x, ⟪Φ x, φ x⟫ := by
    have hpt : (fun x ↦ ⟪linearizedVelocityResidual Ubar Φ lam x +
        c • gradient P.cartesianPressure x, φ x⟫) = fun x ↦
          ⟪stationaryVelocityLinearization Ubar Φ x, φ x⟫ - lam * ⟪Φ x, φ x⟫ +
            ⟪c • gradient P.cartesianPressure x, φ x⟫ := by
      funext x
      simp only [linearizedVelocityResidual, inner_add_left, inner_sub_left,
        real_inner_smul_left]
    have hI : Integrable (fun x ↦ ⟪stationaryVelocityLinearization Ubar Φ x, φ x⟫ -
        lam * ⟪Φ x, φ x⟫) volume := hLint.sub (hvint.const_mul lam)
    rw [hpt, integral_add hI hqint, integral_sub hLint (hvint.const_mul lam),
      integral_const_mul, hq0, add_zero]
  -- The two parts of the statement.
  have hi : Integrable (weakEigenDensity Ubar (-lam) (hΦ.velocityH1 hdiv) φ) := by
    rw [hshift]
    exact hint0.add (hpairI.const_mul _)
  refine ⟨hi, ?_⟩
  rw [hshift]
  refine (integral_add hint0 (hpairI.const_mul _)).trans ?_
  rw [integral_const_mul, hI0, hL, hpair, hres]
  ring

/-! ### The source coefficients -/

/-- **The source coefficient `c_j`** of Step 7: `c_j = ⟨P_v̄ H(v̄), Φ_j⟩ = -⟨h₀, φ_j^v⟩`, where
`H(v̄) = h₀ + v̄/2` and `φ_j^v = -P_v̄ Φ_j` is orthogonal to `v̄`. -/
def sourceCoeff (j : Fin 25) : ℝ := -∫ y, ⟪h0 y, phiOdd j y⟫

/-- **The field `g₀` of (4.49) with the source coefficients**, p. 39:
`g₀ = h₀ - ∑_j c_j q_j^v`. -/
theorem g0_eq (x : ℝ^3) : g0 x = h0 x - ∑ j, sourceCoeff j • qOdd j x := by
  simp only [g0, sourceCoeff, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- The raw odd inverse field `Φ_j` is divergence free away from the origin. -/
theorem divergence_rawInverseOdd (j : Fin 25) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (rawInverseOdd j).cartesianVelocity x = 0 :=
  (rawInverseOdd j).divergence_cartesianVelocity hx

/-- **The raw odd inverse field `Φ_j` in `H¹(ℝ³)³`**, as a solenoidal element. -/
def rawInverseOddH1 (j : Fin 25) : H :=
  (decayingFieldBounds_rawInverseOdd j).velocityH1 (divergence_rawInverseOdd j)

/-- The representative of `rawInverseOddH1 j` is `Φ_j`. -/
theorem representative_rawInverseOddH1_ae (j : Fin 25) :
    Stationary.representative (rawInverseOddH1 j) =ᵐ[volume]
      (rawInverseOdd j).cartesianVelocity :=
  (decayingFieldBounds_rawInverseOdd j).representative_velocityH1_ae (divergence_rawInverseOdd j)

/-- `rawInverseOddH1 j` has zero weak divergence. -/
theorem divergenceCLM_rawInverseOddH1 (j : Fin 25) :
    Stationary.divergenceCLM (rawInverseOddH1 j) = 0 :=
  (decayingFieldBounds_rawInverseOdd j).divergenceCLM_velocityH1 (divergence_rawInverseOdd j)

/-- `rawInverseOddH1 j` is in the odd axisymmetric class. -/
theorem rawInverseOddH1_mem_oddSectorH1 (j : Fin 25) : rawInverseOddH1 j ∈ oddSectorH1 :=
  mem_oddSectorH1_iff.mpr ((rawInverseOdd j).isOddAxisymmetric_cartesianVelocity.congr_ae
    (representative_rawInverseOddH1_ae j).symm)

/-- **`⟨h₀, v̄⟩ = λ̄ - 1`.** The field `v̄` lies in the graph domain of the linearization at `Ū`.
There its equation can be tested with `v̄` itself, which gives `⟨𝓛^U v̄, v̄⟩ = λ̄ + ⟨E^v, v̄⟩ = λ̄`
by the orthogonality of Assumption 1 and `‖v̄‖ = 1`, and the adjoint identity (4.49) gives
`⟨𝓛^U v̄, v̄⟩ = ⟨h₀, v̄⟩ + ⟨v̄, v̄⟩`. -/
theorem integral_inner_h0_vbar : ∫ x, ⟪h0 x, vbar x⟫ = lambdaBar - 1 := by
  have hb := profile.cartesianVelocityTop_ae
  obtain ⟨vb, hvb, hV⟩ := Eigenpair.exists_graphDomain_of_weakEigenResidual
    (memLp_eigenResidual lambdaBar) profile.cartesianVelocityTop hb vbarH1_mem_oddSectorH1
    divergenceCLM_vbarH1 weakEigenResidual
  have hA := Eigenpair.linearization_apply_eq_inner_h0 profile.cartesianVelocityTop vb hvb
    (fun φ hφ _ ↦ weakForm_vbar_eq_inner_h0 profile.cartesianVelocityTop hb φ hφ) vb
  have hVb := hV (vb : Eo)
  rw [hvb, Selfsimilar.massPairing_self_eq_norm_sq, norm_massCLM_vbarH1, one_pow,
    inner_massField_eigenResidual_vbarH1] at hVb
  rw [hvb, Selfsimilar.massPairing_self_eq_norm_sq, norm_massCLM_vbarH1, one_pow,
    Selfsimilar.inner_massField_massCLM memLp_two_h0 vbarH1 memLp_vbar
      representative_vbarH1_ae] at hA
  linarith

/-- `⟨h₀, φ_j^v⟩ = -⟨h₀, Φ_j⟩ + b_j ⟨h₀, v̄⟩` with `b_j = ⟨Φ_j, v̄⟩`, by the definition
`φ_j^v = -(Φ_j - b_j v̄)`. -/
theorem integral_inner_h0_phiOdd (j : Fin 25) :
    ∫ x, ⟪h0 x, phiOdd j x⟫ = -(∫ x, ⟪h0 x, (rawInverseOdd j).cartesianVelocity x⟫) +
      (∫ y, ⟪(rawInverseOdd j).cartesianVelocity y, vbar y⟫) * ∫ x, ⟪h0 x, vbar x⟫ := by
  have h1 : Integrable (fun x ↦ -⟪h0 x, (rawInverseOdd j).cartesianVelocity x⟫) volume :=
    (integrable_inner_of_memLp_two memLp_two_h0 (memLp_two_rawInverseOdd j)).neg
  have h2 := integrable_inner_of_memLp_two memLp_two_h0 memLp_vbar
  have hpt : (fun x ↦ ⟪h0 x, phiOdd j x⟫) = fun x ↦
      -⟪h0 x, (rawInverseOdd j).cartesianVelocity x⟫ +
        (∫ y, ⟪(rawInverseOdd j).cartesianVelocity y, vbar y⟫) * ⟪h0 x, vbar x⟫ := by
    funext x
    rw [phiOdd, inner_neg_right, inner_sub_right, real_inner_smul_right]
    ring
  rw [hpt, integral_add h1 (h2.const_mul _), integral_neg, integral_const_mul]

/-- **The source coefficient is a pairing with `v̄`.** Let `R` be a square integrable field
with the weak residual equation of `Φ_j` at `λ̄`: `∫ weakEigenDensity Ū (-λ̄) Φ_j φ = ∫ R·φ` for
every divergence-free test field `φ`, that is `R = 𝓛^U Φ_j - λ̄ Φ_j` up to a gradient. Then

`c_j = ⟨R, v̄⟩`.

The fields `Φ_j` and `v̄` lie in the graph domain of the linearization. The equation of `Φ_j`
tested with `v̄` is `⟨𝓛^U Φ_j, v̄⟩ = λ̄ b_j + ⟨R, v̄⟩`, and the adjoint identity (4.49) is
`⟨𝓛^U Φ_j, v̄⟩ = ⟨h₀, Φ_j⟩ + b_j`, with `b_j = ⟨Φ_j, v̄⟩`. With `⟨h₀, v̄⟩ = λ̄ - 1` the terms
with `b_j` cancel in `c_j = ⟨h₀, Φ_j⟩ - b_j ⟨h₀, v̄⟩`. -/
theorem sourceCoeff_eq_integral_inner_of_weakEigenResidual (j : Fin 25) {R : ℝ^3 → ℝ^3}
    (hR2 : MemLp R 2 volume)
    (hweak : WeakEigenResidual Ubar lambdaBar (rawInverseOddH1 j) R) :
    sourceCoeff j = ∫ x, ⟪R x, vbar x⟫ := by
  have hb := profile.cartesianVelocityTop_ae
  obtain ⟨vb, hvb, -⟩ := Eigenpair.exists_graphDomain_of_weakEigenResidual
    (memLp_eigenResidual lambdaBar) profile.cartesianVelocityTop hb vbarH1_mem_oddSectorH1
    divergenceCLM_vbarH1 weakEigenResidual
  obtain ⟨wb, hwb, hW⟩ := Eigenpair.exists_graphDomain_of_weakEigenResidual hR2
    profile.cartesianVelocityTop hb (rawInverseOddH1_mem_oddSectorH1 j)
    (divergenceCLM_rawInverseOddH1 j) hweak
  have hA := Eigenpair.linearization_apply_eq_inner_h0 profile.cartesianVelocityTop vb hvb
    (fun φ hφ _ ↦ weakForm_vbar_eq_inner_h0 profile.cartesianVelocityTop hb φ hφ) wb
  have hWb := hW (vb : Eo)
  have hin : Stationary.massPairing (rawInverseOddH1 j) vbarH1 =
      ⟪Stationary.massCLM (rawInverseOddH1 j), Stationary.massCLM vbarH1⟫ := by
    rw [← Selfsimilar.massForm_apply]
    rfl
  have hpair := hin.trans (Stationary.inner_massCLM_eq_integral (memLp_two_rawInverseOdd j)
    memLp_vbar (representative_rawInverseOddH1_ae j) representative_vbarH1_ae)
  rw [hvb, hpair, Selfsimilar.inner_massField_massCLM hR2 vbarH1 memLp_vbar
    representative_vbarH1_ae] at hWb
  rw [hwb, hpair, Selfsimilar.inner_massField_massCLM memLp_two_h0 (rawInverseOddH1 j)
    (memLp_two_rawInverseOdd j) (representative_rawInverseOddH1_ae j)] at hA
  rw [sourceCoeff, integral_inner_h0_phiOdd, integral_inner_h0_vbar]
  linear_combination hWb - hA

/-! ### The equation of the raw odd inverse fields -/

/-- **The field `R_j = 𝓛^U Φ_j - λ̄ Φ_j - ∇p_j`** of the raw odd inverse field `j`: the left
side of its equation, with the stored pressure `pressureOdd j`. It is the residual
`Eigenpair.CandidateCoefficients.rawResidual` of the stored field `Φ_j` at the November profile
and the number `λ̄`. The raw residual is `E_j = Q ψ̄_j + R_j - μ_j v̄`. -/
abbrev inverseEquationOdd (j : Fin 25) : ℝ^3 → ℝ^3 :=
  (rawInverseOdd j).rawResidual profile lambdaBar

/-- The field `R_j` is in `L²(ℝ³)`. -/
theorem memLp_two_inverseEquationOdd (j : Fin 25) : MemLp (inverseEquationOdd j) 2 volume :=
  (rawInverseOdd j).memLp_rawResidual profile (rawInverseOdd_scale_pos j) profile_scale_pos
    lambdaBar

/-- **The weak residual equation of `Φ_j`**: for every divergence-free test field `φ`,
`∫ weakEigenDensity Ū (-λ̄) Φ_j φ = ∫ R_j·φ`. It is `weakEigenResidual_of_decaying` with the
stored pressure and the constant `-1`. -/
theorem weakEigenResidual_rawInverseOdd (j : Fin 25) :
    WeakEigenResidual Ubar lambdaBar (rawInverseOddH1 j) (inverseEquationOdd j) := by
  have h := weakEigenResidual_of_decaying (decayingFieldBounds_rawInverseOdd j)
    (divergence_rawInverseOdd j) (rawInverseOdd j).firstColumn (rawInverseOdd_scale_pos j) (-1)
    lambdaBar
  have e : inverseEquationOdd j = fun x ↦
      linearizedVelocityResidual Ubar (rawInverseOdd j).cartesianVelocity lambdaBar x +
        (-1 : ℝ) • gradient (rawInverseOdd j).firstColumn.cartesianPressure x :=
    funext fun x ↦ by
      rw [neg_one_smul, ← sub_eq_add_neg]
      rfl
  rw [e]
  exact h

/-- **`c_j = ⟨R_j, v̄⟩`**: the source coefficient is the pairing of
`R_j = 𝓛^U Φ_j - λ̄ Φ_j - ∇p_j` with `v̄`. -/
theorem sourceCoeff_eq_integral_inverseEquationOdd (j : Fin 25) :
    sourceCoeff j = ∫ x, ⟪inverseEquationOdd j x, vbar x⟫ :=
  sourceCoeff_eq_integral_inner_of_weakEigenResidual j (memLp_two_inverseEquationOdd j)
    (weakEigenResidual_rawInverseOdd j)

/-- The raw residual `E_j` of the odd inverse field `j` is `Q ψ̄_j + R_j - μ_j v̄`. This is the
only place in this module where the definition of `rawResidualOdd`
(`Candidates/OddResidual.lean`) is used. -/
theorem rawResidualOdd_eq (j : Fin 25) (x : ℝ^3) : rawResidualOdd j x =
    Q x (psiOdd j x) + inverseEquationOdd j x - multiplier j • vbar x :=
  congrArg (· - multiplier j • vbar x) (add_sub_assoc _ _ _)

/-- **The coefficient identity** of Step 7: `c_j = μ_j - ⟨Q ψ̄_j, v̄⟩ + ⟨E_j, v̄⟩`, with `μ_j` the
stored multiplier and `E_j` the raw residual of the odd inverse field `j`. The notes write
`c_j = μ_j - ν_j t_j + ⟨v̄, E_j⟩ - b_j ⟨v̄, E^v⟩`; the last term is zero by
`November.orthogonal`, and `ν_j t_j = ⟨Q ψ̄_j, v̄⟩` (`sourceCoeff_eq_mul`). -/
theorem sourceCoeff_eq (j : Fin 25) : sourceCoeff j =
    multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) + ∫ x, ⟪rawResidualOdd j x, vbar x⟫ := by
  have hQ := integrable_inner_of_memLp_two (memLp_two_Q_psiOdd j) memLp_vbar
  have hE := integrable_inner_of_memLp_two (memLp_two_rawResidualOdd j) memLp_vbar
  have hv := integrable_inner_of_memLp_two memLp_vbar memLp_vbar
  have hEQ : Integrable (fun x ↦ ⟪rawResidualOdd j x, vbar x⟫ -
      ⟪Q x (psiOdd j x), vbar x⟫) volume := hE.sub hQ
  have hpt : (fun x ↦ ⟪inverseEquationOdd j x, vbar x⟫) = fun x ↦
      ⟪rawResidualOdd j x, vbar x⟫ - ⟪Q x (psiOdd j x), vbar x⟫ +
        multiplier j * ⟪vbar x, vbar x⟫ := by
    funext x
    rw [rawResidualOdd_eq, inner_sub_left, inner_add_left, real_inner_smul_left]
    ring
  rw [sourceCoeff_eq_integral_inverseEquationOdd, hpt, integral_add hEQ (hv.const_mul _),
    integral_sub hE hQ, integral_const_mul, integral_inner_vbar_vbar]
  ring

/-- `⟨Q ψ̄_j, v̄⟩ = ν_j t_j` with `t_j = ⟨q_j^v, v̄⟩` and `ν_j` the retained eigenvalue, which is
not zero. -/
theorem integral_inner_Q_psiOdd_vbar (j : Fin 25) :
    ∫ x, ⟪Q x (psiOdd j x), vbar x⟫ =
      oddEigenTable.eigenvalue j * ∫ x, ⟪qOdd j x, vbar x⟫ := by
  have hpt : (fun x ↦ ⟪qOdd j x, vbar x⟫) = fun x ↦
      (oddEigenTable.eigenvalue j)⁻¹ * ⟪Q x (psiOdd j x), vbar x⟫ :=
    funext fun x ↦ by rw [qOdd, real_inner_smul_left]
  rw [hpt, integral_const_mul, mul_inv_cancel_left₀ (oddEigenTable.eigenvalue_ne_zero j)]

/-- **The coefficient identity in the form of the notes**:
`c_j = μ_j - ν_j t_j + ⟨E_j, v̄⟩` with `t_j = ⟨q_j^v, v̄⟩`. -/
theorem sourceCoeff_eq_mul (j : Fin 25) : sourceCoeff j =
    multiplier j - oddEigenTable.eigenvalue j * (∫ x, ⟪qOdd j x, vbar x⟫) +
      ∫ x, ⟪rawResidualOdd j x, vbar x⟫ := by
  rw [sourceCoeff_eq, integral_inner_Q_psiOdd_vbar]

/-! ### The source allowance -/

/-- **The source error** `∑_j (c_j - c⁰_j) q_j^v` for centres `c⁰`: the difference between the
finite-rank part of `g₀` and the one with the centres in the place of the coefficients. -/
def sourceError (c0 : Fin 25 → ℝ) (x : ℝ^3) : ℝ^3 := ∑ j, (sourceCoeff j - c0 j) • qOdd j x

/-- The source error is in `L²(ℝ³)`. -/
theorem memLp_two_sourceError (c0 : Fin 25 → ℝ) : MemLp (sourceError c0) 2 volume :=
  memLp_finsetSum Finset.univ fun j _ ↦ (memLp_two_qOdd j).const_smul (sourceCoeff j - c0 j)

/-- **The source allowance** of Step 7. Let `c⁰_j` be any centres and `a_j` radii with
`|μ_j - ⟨Q ψ̄_j, v̄⟩ - c⁰_j| ≤ a_j`. Let `σ ≥ aᵀ|GQ|a` and `τ ≥ tr(GR·GQ)`, with
`GQ_{ij} = ⟨q_i, q_j⟩` and `GR_{ij} = ⟨E_i, E_j⟩`. Then

`‖∑_j (c_j - c⁰_j) q_j‖_{L²} ≤ √σ + √τ`.

By the coefficient identity `c_j - c⁰_j = (μ_j - ⟨Q ψ̄_j, v̄⟩ - c⁰_j) + ⟨E_j, v̄⟩`. The first
part is bounded entry by entry and the second by the Hilbert-Schmidt norm, with `‖v̄‖ = 1`
(`PDE.Analysis.Operator.norm_sum_add_inner_smul_le`). The third term `ε_v √(bᵀ GQ b)` of the
notes is absent because `⟨E^v, v̄⟩ = 0`. -/
theorem norm_sourceError_le {c0 a : Fin 25 → ℝ} {σ τ : ℝ}
    (ha : ∀ j, |multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - c0 j| ≤ a j)
    (hσ : ∑ i, ∑ j, a i * |∫ x, ⟪qOdd i x, qOdd j x⟫| * a j ≤ σ)
    (hτ : ∑ i, ∑ j, (∫ x, ⟪rawResidualOdd i x, rawResidualOdd j x⟫) *
      (∫ x, ⟪qOdd i x, qOdd j x⟫) ≤ τ) :
    ‖Selfsimilar.massField (sourceError c0) (memLp_two_sourceError c0)‖ ≤ √σ + √τ := by
  have hv : ‖Selfsimilar.massField vbar memLp_vbar‖ ≤ 1 :=
    le_of_eq (by rw [Selfsimilar.norm_massField, eLpNorm_vbar, ENNReal.toReal_one])
  have hq (i j : Fin 25) : ⟪qOddL2 i, qOddL2 j⟫ = ∫ x, ⟪qOdd i x, qOdd j x⟫ :=
    Selfsimilar.inner_massField_massField (memLp_two_qOdd i) (memLp_two_qOdd j)
  have hE (i j : Fin 25) :
      ⟪Selfsimilar.massField (rawResidualOdd i) (memLp_two_rawResidualOdd i),
        Selfsimilar.massField (rawResidualOdd j) (memLp_two_rawResidualOdd j)⟫ =
          ∫ x, ⟪rawResidualOdd i x, rawResidualOdd j x⟫ :=
    Selfsimilar.inner_massField_massField _ _
  have h := PDE.Analysis.Operator.norm_sum_add_inner_smul_le qOddL2
    (fun j ↦ Selfsimilar.massField (rawResidualOdd j) (memLp_two_rawResidualOdd j)) hv ha
    (σ := σ) (τ := τ) (by simpa only [hq] using hσ) (by simpa only [hq, hE] using hτ)
  have hsum : ∑ j, (multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - c0 j +
      ⟪Selfsimilar.massField (rawResidualOdd j) (memLp_two_rawResidualOdd j),
        Selfsimilar.massField vbar memLp_vbar⟫) • qOddL2 j =
      Selfsimilar.massField (sourceError c0) (memLp_two_sourceError c0) := by
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Selfsimilar.sum_smul_massField qOdd memLp_two_qOdd (fun j ↦ sourceCoeff j - c0 j)
        (memLp_two_sourceError c0))
    have hc : multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - c0 j +
        ⟪Selfsimilar.massField (rawResidualOdd j) (memLp_two_rawResidualOdd j),
          Selfsimilar.massField vbar memLp_vbar⟫ = sourceCoeff j - c0 j := by
      rw [Selfsimilar.inner_massField_massField, sourceCoeff_eq j]
      ring
    exact congrArg (fun t : ℝ ↦ t • qOddL2 j) hc
  rw [← hsum]
  exact h

/-- **A source coefficient against its centre.** If `|μ_j - ⟨Q ψ̄_j, v̄⟩ - c| ≤ a` and
`|⟨E_j, v̄⟩| ≤ e` for the raw residual column `E_j`, then `|c_j - c| ≤ a + e` for the source
coefficient `c_j`: the coefficient identity `sourceCoeff_eq` and the triangle inequality. -/
theorem abs_sourceCoeff_sub_le {j : Fin 25} {c a e : ℝ}
    (ha : |multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - c| ≤ a)
    (he : |∫ x, ⟪rawResidualOdd j x, vbar x⟫| ≤ e) : |sourceCoeff j - c| ≤ a + e := by
  have h : sourceCoeff j - c = (multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - c) +
      ∫ x, ⟪rawResidualOdd j x, vbar x⟫ := by
    rw [sourceCoeff_eq j]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ha he)

/-- **The source allowance from radii of the source coefficients.** Let `c⁰_j` be any centres
and `a_j` radii with `|c_j - c⁰_j| ≤ a_j` for the source coefficients `c_j`, and let
`σ ≥ aᵀ|GQ|a` with `GQ_{ij} = ⟨q_i, q_j⟩`. Then `‖∑_j (c_j - c⁰_j) q_j‖_{L²} ≤ √σ`
(`PDE.Analysis.Operator.norm_sum_smul_sq_le_abs_gram`). No Gram matrix of the residual columns
enters: the pairings `⟨E_j, v̄⟩` are inside the radii (`abs_sourceCoeff_sub_le`). -/
theorem norm_sourceError_le_of_coeff {c0 a : Fin 25 → ℝ} {σ : ℝ}
    (ha : ∀ j, |sourceCoeff j - c0 j| ≤ a j)
    (hσ : ∑ i, ∑ j, a i * |∫ x, ⟪qOdd i x, qOdd j x⟫| * a j ≤ σ) :
    ‖Selfsimilar.massField (sourceError c0) (memLp_two_sourceError c0)‖ ≤ √σ := by
  have hq (i j : Fin 25) : ⟪qOddL2 i, qOddL2 j⟫ = ∫ x, ⟪qOdd i x, qOdd j x⟫ :=
    Selfsimilar.inner_massField_massField (memLp_two_qOdd i) (memLp_two_qOdd j)
  have hsum : ∑ j, (sourceCoeff j - c0 j) • qOddL2 j =
      Selfsimilar.massField (sourceError c0) (memLp_two_sourceError c0) :=
    Selfsimilar.sum_smul_massField qOdd memLp_two_qOdd (fun j ↦ sourceCoeff j - c0 j)
      (memLp_two_sourceError c0)
  rw [← hsum]
  refine Real.le_sqrt_of_sq_le
    ((PDE.Analysis.Operator.norm_sum_smul_sq_le_abs_gram qOddL2 ha).trans ?_)
  simpa only [hq] using hσ

/-! ### The trial of `up_w.mat` -/

/-- **The trial `w̄`** of the bound on `M₅^v`: the velocity of `up_w.mat`, 300 radial by 150
angular modes, as the authors' loader reads it, in the basis of the fields odd in `z`. -/
def rawAuxiliary : Eigenpair.CandidateCoefficients 300 150 :=
  Data.Auxiliary.field.oddCandidateOf 300 150

/-- The radius of the trial is `22 tan β`. -/
theorem rawAuxiliary_scale : rawAuxiliary.scale = 22 := by
  have h : binary64DyadicValue 0x4036000000000000 = 22 := by cega
  simp [rawAuxiliary, Data.Field.oddCandidateOf, Data.Auxiliary.field, Data.Auxiliary.scale, h]

/-- The scale of the trial is positive. -/
theorem rawAuxiliary_scale_pos : 0 < rawAuxiliary.scale := by
  rw [rawAuxiliary_scale]
  norm_num

/-- **The multiplier `λ_w`** of the trial: the number `lambda` of `up_w.mat`,
`-2.522211673781589`, exactly. -/
def auxiliaryMultiplier : ℝ := (binary64DyadicValue Data.Auxiliary.multiplier : ℚ)

/-- **The pressure `p`** of the trial: the stored pressure of `up_w.mat`, with the sign of the
file. -/
def auxiliaryPressure : ℝ^3 → ℝ := Data.Auxiliary.field.oddPressure

/-- **The projected trial `w⊥ = w̄ - ⟨w̄, v̄⟩ v̄`**, with the exact projection coefficient
`γ = ⟨w̄, v̄⟩`. -/
def auxiliaryPerp (x : ℝ^3) : ℝ^3 :=
  rawAuxiliary.cartesianVelocity x -
    (∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) • vbar x

/-- The projected trial as a combination of two decaying fields. -/
theorem auxiliaryPerp_eq : auxiliaryPerp = fun x ↦
    (1 : ℝ) • rawAuxiliary.cartesianVelocity x +
      (-∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) • vbar x :=
  funext fun x ↦ by rw [auxiliaryPerp, one_smul, neg_smul, sub_eq_add_neg]

/-- The projected trial is a decaying field in the sense of level 8. -/
theorem decayingFieldBounds_auxiliaryPerp : DecayingFieldBounds auxiliaryPerp := by
  rw [auxiliaryPerp_eq]
  exact ((rawAuxiliary.decayingFieldBounds rawAuxiliary_scale_pos).const_smul 1).add
    (decayingFieldBounds_vbar.const_smul _)

/-- The projected trial is divergence free away from the origin. -/
theorem divergence_auxiliaryPerp {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence auxiliaryPerp x = 0 := by
  have hw := rawAuxiliary.decayingFieldBounds rawAuxiliary_scale_pos
  have h1 : DifferentiableAt ℝ (fun y ↦ (1 : ℝ) • rawAuxiliary.cartesianVelocity y) x :=
    ((hw.contDiffAt hx).differentiableAt (by norm_num)).const_smul (1 : ℝ)
  have h2 : DifferentiableAt ℝ
      (fun y ↦ (-∫ z, ⟪rawAuxiliary.cartesianVelocity z, vbar z⟫) • vbar y) x :=
    ((decayingFieldBounds_vbar.contDiffAt hx).differentiableAt (by norm_num)).const_smul
      (-∫ z, ⟪rawAuxiliary.cartesianVelocity z, vbar z⟫)
  rw [auxiliaryPerp_eq, PDE.divergence_add_of_differentiableAt h1 h2, PDE.divergence_const_smul,
    PDE.divergence_const_smul, rawAuxiliary.divergence_cartesianVelocity hx, divergence_vbar hx,
    mul_zero, mul_zero, add_zero]

/-- **The projected trial in `H¹(ℝ³)³`**, as a solenoidal element. -/
def auxiliaryPerpH1 : H := decayingFieldBounds_auxiliaryPerp.velocityH1 divergence_auxiliaryPerp

/-- The representative of `auxiliaryPerpH1` is `w⊥`. -/
theorem representative_auxiliaryPerpH1_ae :
    Stationary.representative auxiliaryPerpH1 =ᵐ[volume] auxiliaryPerp :=
  decayingFieldBounds_auxiliaryPerp.representative_velocityH1_ae divergence_auxiliaryPerp

/-- `auxiliaryPerpH1` has zero weak divergence. -/
theorem divergenceCLM_auxiliaryPerpH1 : Stationary.divergenceCLM auxiliaryPerpH1 = 0 :=
  decayingFieldBounds_auxiliaryPerp.divergenceCLM_velocityH1 divergence_auxiliaryPerp

/-- `‖∇w⊥‖²_{L²}` is the integral of the squared Frobenius norm of the classical derivative of
`w⊥`. The authors' computation encloses it as `-⟨w⊥, Δw⊥⟩`. -/
theorem norm_gradientCLM_auxiliaryPerpH1_sq : ‖Stationary.gradientCLM auxiliaryPerpH1‖ ^ 2 =
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single i 1)‖ ^ 2 :=
  decayingFieldBounds_auxiliaryPerp.norm_gradientCLM_velocityH1_sq divergence_auxiliaryPerp

/-- The gradient of the pressure of the trial is in `L²(ℝ³)`. -/
theorem memLp_gradient_auxiliaryPressure : MemLp (gradient auxiliaryPressure) 2 volume := by
  have h := FiniteRank.OddCoefficients.memLp_two_gradient_cartesianPressure (M := 300) (L := 150)
    ⟨(binary64DyadicValue Data.Auxiliary.field.scale : ℚ), fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun m l ↦ (Data.value Data.Auxiliary.field.p m l : ℚ)⟩ rawAuxiliary_scale_pos
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at h
  exact h

/-- The gradient of the pressure of the trial pairs to zero with every divergence-free test
field. -/
theorem integral_inner_gradient_auxiliaryPressure {φ : ℝ^3 → ℝ^3}
    (hφ : IsSolenoidalTestField φ) : ∫ x, ⟪gradient auxiliaryPressure x, φ x⟫ = 0 := by
  obtain ⟨P, hP, hPq⟩ : ∃ P : FiniteRank.OddCoefficients 300 150, 0 < P.scale ∧
      auxiliaryPressure = P.cartesianPressure :=
    ⟨⟨(binary64DyadicValue Data.Auxiliary.field.scale : ℚ), fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun m l ↦ (Data.value Data.Auxiliary.field.p m l : ℚ)⟩, rawAuxiliary_scale_pos, rfl⟩
  rw [hPq]
  exact integral_inner_gradient_eq_zero
    ((P.memLp_two_cartesianPressure hP).locallyIntegrable (by norm_num))
    (P.hasWeakDerivativeOn_cartesianPressure hP)
    (fun i ↦ (P.memLp_two_partialDeriv_cartesianPressure hP i).locallyIntegrable
      (by norm_num)) hφ

/-- **The source `Y₀ = H(v̄) - ∑_j c⁰_j q_j^v - λ_w v̄`** of the trial problem for centres `c⁰`,
with `H(v̄) = h₀ + v̄/2`. -/
def auxiliarySource (c0 : Fin 25 → ℝ) (x : ℝ^3) : ℝ^3 :=
  h0 x + (1 / 2 : ℝ) • vbar x - ∑ j, c0 j • qOdd j x - auxiliaryMultiplier • vbar x

/-- The Stokes part `Δw⊥ - ∇p` of the trial. -/
def auxiliaryStokes (x : ℝ^3) : ℝ^3 :=
  PDE.laplacian auxiliaryPerp x - gradient auxiliaryPressure x

/-- **The residual `Z = Y₀ + Δw⊥ - ∇p`** of the trial problem: the field `E_η` of (4.50),
p. 39, for the projected trial, with `h₀ - ∑_j c⁰_j q_j` in the place of `g₀` and
`α = λ_w - 1/2` (the last reading of the module docstring). -/
def auxiliaryResidual (c0 : Fin 25 → ℝ) (x : ℝ^3) : ℝ^3 :=
  auxiliarySource c0 x + PDE.laplacian auxiliaryPerp x - gradient auxiliaryPressure x

/-- The source `Y₀` is in `L²(ℝ³)`. -/
theorem memLp_two_auxiliarySource (c0 : Fin 25 → ℝ) : MemLp (auxiliarySource c0) 2 volume :=
  ((memLp_two_h0.add (memLp_vbar.const_smul (1 / 2 : ℝ))).sub
    (memLp_finsetSum Finset.univ fun j _ ↦ (memLp_two_qOdd j).const_smul (c0 j))).sub
      (memLp_vbar.const_smul auxiliaryMultiplier)

/-- The Stokes part `Δw⊥ - ∇p` is in `L²(ℝ³)`. -/
theorem memLp_two_auxiliaryStokes : MemLp auxiliaryStokes 2 volume :=
  decayingFieldBounds_auxiliaryPerp.memLp_two_laplacian.sub memLp_gradient_auxiliaryPressure

/-- The residual `Z` is in `L²(ℝ³)`. -/
theorem memLp_two_auxiliaryResidual (c0 : Fin 25 → ℝ) :
    MemLp (auxiliaryResidual c0) 2 volume :=
  ((memLp_two_auxiliarySource c0).add
    decayingFieldBounds_auxiliaryPerp.memLp_two_laplacian).sub memLp_gradient_auxiliaryPressure

/-- Against a divergence-free test field the Stokes part is the Laplacian alone. -/
theorem integral_inner_auxiliaryStokes {φ : ℝ^3 → ℝ^3} (hφ : IsSolenoidalTestField φ) :
    ∫ x, ⟪auxiliaryStokes x, φ x⟫ = ∫ x, ⟪PDE.laplacian auxiliaryPerp x, φ x⟫ := by
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hL : Integrable (fun x ↦ ⟪PDE.laplacian auxiliaryPerp x, φ x⟫) volume :=
    integrable_inner_of_memLp_two decayingFieldBounds_auxiliaryPerp.memLp_two_laplacian hφ2
  have hp : Integrable (fun x ↦ ⟪gradient auxiliaryPressure x, φ x⟫) volume :=
    integrable_inner_of_memLp_two memLp_gradient_auxiliaryPressure hφ2
  have hpt : (fun x ↦ ⟪auxiliaryStokes x, φ x⟫) = fun x ↦
      ⟪PDE.laplacian auxiliaryPerp x, φ x⟫ - ⟪gradient auxiliaryPressure x, φ x⟫ :=
    funext fun x ↦ by rw [auxiliaryStokes, inner_sub_left]
  rw [hpt, integral_sub hL hp, integral_inner_gradient_auxiliaryPressure hφ, sub_zero]

/-- **The weak Stokes identity of the trial on `H¹`**: for every divergence-free
`f ∈ H¹(ℝ³)³`, `⟨∇w⊥, ∇f⟩ = -⟨Δw⊥ - ∇p, f⟩`. Both sides are continuous in the `H¹` norm of
`f`. They agree on the divergence-free test fields, by the Green identity
`∫ ∇w⊥ : ∇φ = -∫ Δw⊥ · φ` of a decaying field
(`DecayingFieldBounds.inner_gradientCLM_velocityH1_testFieldH1`) and because the gradient of the
pressure pairs to zero with them, and these are dense in the divergence-free part of
`H¹(ℝ³)³`. -/
theorem inner_gradientCLM_auxiliaryPerpH1 {w : H} (hw : Stationary.divergenceCLM w = 0) :
    ⟪Stationary.gradientCLM auxiliaryPerpH1, Stationary.gradientCLM w⟫ =
      -⟪Selfsimilar.massField auxiliaryStokes memLp_two_auxiliaryStokes,
        Stationary.massCLM w⟫ := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ H, ∀ u : H,
      ℓ u = ⟪Stationary.gradientCLM auxiliaryPerpH1, Stationary.gradientCLM u⟫ +
        ⟪Selfsimilar.massField auxiliaryStokes memLp_two_auxiliaryStokes,
          Stationary.massCLM u⟫ :=
    ⟨(innerSL ℝ (Stationary.gradientCLM auxiliaryPerpH1)).comp Stationary.gradientCLM +
      (innerSL ℝ (Selfsimilar.massField auxiliaryStokes memLp_two_auxiliaryStokes)).comp
        Stationary.massCLM, fun _ ↦ rfl⟩
  have hker : Submodule.span ℝ (Stationary.solenoidalTestFields 3) ≤
      LinearMap.ker ℓ.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨φ, hφ, hc, hdiv, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    have h1 : ⟪Stationary.gradientCLM auxiliaryPerpH1,
        Stationary.gradientCLM (Stationary.testFieldH1 φ hφ hc)⟫ =
          -∫ x, ⟪PDE.laplacian auxiliaryPerp x, φ x⟫ :=
      decayingFieldBounds_auxiliaryPerp.inner_gradientCLM_velocityH1_testFieldH1
        divergence_auxiliaryPerp hφ hc
    have h2 := Selfsimilar.inner_massField_massCLM memLp_two_auxiliaryStokes
      (Stationary.testFieldH1 φ hφ hc) (hφ.continuous.memLp_of_hasCompactSupport hc)
      (Stationary.representative_testFieldH1_ae hφ hc)
    have h3 := integral_inner_auxiliaryStokes (φ := φ) ⟨hφ, hc, hdiv⟩
    change ℓ (Stationary.testFieldH1 φ hφ hc) = 0
    rw [hℓ, h2, h3]
    linarith
  have h0 : ℓ w = 0 := LinearMap.mem_ker.mp
    (Submodule.topologicalClosure_minimal _ hker ℓ.isClosed_ker
      (Stationary.mem_topologicalClosure_span_solenoidalTestFields (by norm_num) w hw))
  rw [hℓ] at h0
  linarith

/-- **The gradient energy of the trial by integration by parts**: `‖∇w⊥‖² = -⟨Δw⊥ - ∇p, w⊥⟩`,
the weak Stokes identity at `f = w⊥`. The authors' computation encloses `w₁ = -⟨w⊥, Δw⊥⟩`. The
two numbers agree when `⟨∇p, w⊥⟩ = 0`. That holds for a `w⊥` that is divergence free in the sense
of distributions
(`FiniteRank.OddCoefficients.integral_inner_gradient_cartesianPressure_eq_zero`,
`Candidates/ResidualPressure.lean`). The distributional divergence of the trial `w̄` is not
proved to vanish here; only that of `v̄` is (`Candidates/Normalization.lean`). -/
theorem norm_gradientCLM_auxiliaryPerpH1_sq_eq_neg :
    ‖Stationary.gradientCLM auxiliaryPerpH1‖ ^ 2 =
      -∫ x, ⟪auxiliaryStokes x, auxiliaryPerp x⟫ := by
  rw [← real_inner_self_eq_norm_sq,
    inner_gradientCLM_auxiliaryPerpH1 divergenceCLM_auxiliaryPerpH1,
    Selfsimilar.inner_massField_massCLM memLp_two_auxiliaryStokes auxiliaryPerpH1
      decayingFieldBounds_auxiliaryPerp.memLp_two representative_auxiliaryPerpH1_ae]

/-- **The identity after (4.50)** for the projected trial, p. 39: for every divergence-free
`f ∈ H¹(ℝ³)³`, `⟨Y₀, f⟩ = ⟨∇w⊥, ∇f⟩ + ⟨Z, f⟩` with `Z = Y₀ + Δw⊥ - ∇p`. -/
theorem integral_inner_auxiliarySource (c0 : Fin 25 → ℝ) {w : H}
    (hw : Stationary.divergenceCLM w = 0) :
    ∫ x, ⟪auxiliarySource c0 x, Stationary.representative w x⟫ =
      ⟪Stationary.gradientCLM auxiliaryPerpH1, Stationary.gradientCLM w⟫ +
        ⟪Selfsimilar.massField (auxiliaryResidual c0) (memLp_two_auxiliaryResidual c0),
          Stationary.massCLM w⟫ := by
  have hrep := Stationary.memLp_representative w
  have hY := integrable_inner_of_memLp_two (memLp_two_auxiliarySource c0) hrep
  have hS := integrable_inner_of_memLp_two memLp_two_auxiliaryStokes hrep
  have hpt : (fun x ↦ ⟪auxiliaryResidual c0 x, Stationary.representative w x⟫) = fun x ↦
      ⟪auxiliarySource c0 x, Stationary.representative w x⟫ +
        ⟪auxiliaryStokes x, Stationary.representative w x⟫ :=
    funext fun x ↦ by rw [auxiliaryResidual, auxiliaryStokes, add_sub_assoc, inner_add_left]
  rw [inner_gradientCLM_auxiliaryPerpH1 hw,
    Selfsimilar.inner_massField_massCLM (memLp_two_auxiliaryResidual c0) w hrep (ae_eq_refl _),
    Selfsimilar.inner_massField_massCLM memLp_two_auxiliaryStokes w hrep (ae_eq_refl _), hpt,
    integral_add hY hS]
  ring

/-- **The dual bound (4.51) for the projected trial**, p. 39: for every mass weight `η > 0` and
every divergence-free `f ∈ H¹(ℝ³)³`,

`|⟨Y₀, f⟩| ≤ (‖∇w⊥‖² + ‖Z‖² / η)^{1/2} (η ‖f‖² + ‖∇f‖²)^{1/2}`. -/
theorem abs_integral_inner_auxiliarySource_le (c0 : Fin 25 → ℝ)
    {η : ℝ} (hη : 0 < η) {w : H} (hw : Stationary.divergenceCLM w = 0) :
    |∫ x, ⟪auxiliarySource c0 x, Stationary.representative w x⟫| ≤
      √(‖Stationary.gradientCLM auxiliaryPerpH1‖ ^ 2 +
          ‖Selfsimilar.massField (auxiliaryResidual c0) (memLp_two_auxiliaryResidual c0)‖ ^ 2 /
            η) *
        √(η * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2) := by
  rw [integral_inner_auxiliarySource c0 hw]
  exact Eigenpair.abs_inner_add_inner_le_h1Norm hη _ _ w

/-! ### The statement (4.87) from finitely many numbers -/

/-- On the fields orthogonal to `v̄` the field `g₀` is `Y₀` minus the source error:
`g₀ = Y₀ - ∑_j (c_j - c⁰_j) q_j - (1/2 - λ_w) v̄`. -/
theorem g0_eq_auxiliarySource_sub (c0 : Fin 25 → ℝ) (x : ℝ^3) :
    g0 x = auxiliarySource c0 x - sourceError c0 x - (1 / 2 - auxiliaryMultiplier) • vbar x := by
  rw [g0_eq, auxiliarySource, sourceError]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

/-- **The statement (4.87) from a bound of the source error**, p. 43: `M₅^v ≤ 15` at the mass
weight `η = 0.23187`. Let `c⁰_j` be any centres and let `w₁`, `z₂`, `S ≥ 0` be real numbers with

* `‖∇w⊥‖²_{L²} ≤ w₁` for the projected trial `w⊥` of `up_w.mat`;
* `‖Z‖²_{L²} ≤ z₂` for `Z = h₀ + v̄/2 - ∑_j c⁰_j q_j - λ_w v̄ + Δw⊥ - ∇p`;
* `‖∑_j (c_j - c⁰_j) q_j‖_{L²} ≤ S` for the source error, with the source coefficients `c_j`;
* `√(w₁ + z₂/η) + S/√η ≤ 15`.

Then `|⟨g₀, f⟩| ≤ 15 (η ‖f‖²_{L²} + ‖∇f‖²_{L²})^{1/2}` for every divergence-free `f ∈ H¹(ℝ³)³`
of the odd class that is orthogonal to `v̄`. For such `f`,
`⟨g₀, f⟩ = ⟨Y₀, f⟩ - ⟨∑_j (c_j - c⁰_j) q_j, f⟩`; the first term is bounded by (4.51) for the
trial and the second by `S ‖f‖_{L²} ≤ S ‖f‖_{H¹,η} / √η`. The oddness of `f` is not used. How the
source error is bounded is left open here: `eigenvalue_functional_le_of_bounds` uses the trace of
the authors' computation, `eigenvalue_functional_le_of_coeff` radii of the source coefficients. -/
theorem eigenvalue_functional_le_of_sourceError_le {c0 : Fin 25 → ℝ} {w₁ z₂ S : ℝ}
    (hw₁ : ∫ x, ∑ i : Fin 3, ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single i 1)‖ ^ 2 ≤ w₁)
    (hz₂ : ∫ x, ‖auxiliaryResidual c0 x‖ ^ 2 ≤ z₂) (hS0 : 0 ≤ S)
    (hE : ‖Selfsimilar.massField (sourceError c0) (memLp_two_sourceError c0)‖ ≤ S)
    (hnum : √(w₁ + z₂ / (23187 / 100000)) + S / √(23187 / 100000) ≤ 15) :
    EigenvalueFunctionalLe := by
  intro w _ hdiv horth
  have hη : (0 : ℝ) < 23187 / 100000 := by norm_num
  have hrep := Stationary.memLp_representative w
  have hY := integrable_inner_of_memLp_two (memLp_two_auxiliarySource c0) hrep
  have hS := integrable_inner_of_memLp_two (memLp_two_sourceError c0) hrep
  have hv := integrable_inner_of_memLp_two memLp_vbar hrep
  -- The splitting of the pairing: the multiple of `v̄` drops out.
  have horth' : ∫ x, ⟪vbar x, Stationary.representative w x⟫ = 0 :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)).trans horth
  have hYS : Integrable (fun x ↦ ⟪auxiliarySource c0 x, Stationary.representative w x⟫ -
      ⟪sourceError c0 x, Stationary.representative w x⟫) volume := hY.sub hS
  have hpt : (fun x ↦ ⟪g0 x, Stationary.representative w x⟫) = fun x ↦
      ⟪auxiliarySource c0 x, Stationary.representative w x⟫ -
        ⟪sourceError c0 x, Stationary.representative w x⟫ -
          (1 / 2 - auxiliaryMultiplier) * ⟪vbar x, Stationary.representative w x⟫ :=
    funext fun x ↦ by
      rw [g0_eq_auxiliarySource_sub c0 x, inner_sub_left, inner_sub_left, real_inner_smul_left]
  have hsplit : ∫ x, ⟪g0 x, Stationary.representative w x⟫ =
      (∫ x, ⟪auxiliarySource c0 x, Stationary.representative w x⟫) +
        -∫ x, ⟪sourceError c0 x, Stationary.representative w x⟫ := by
    rw [hpt, integral_sub hYS (hv.const_mul _), integral_sub hY hS, integral_const_mul, horth',
      mul_zero, sub_zero, sub_eq_add_neg]
  -- The trial term.
  have hA : ‖Stationary.gradientCLM auxiliaryPerpH1‖ ^ 2 ≤ w₁ := by
    rw [norm_gradientCLM_auxiliaryPerpH1_sq]
    exact hw₁
  have hZ : ‖Selfsimilar.massField (auxiliaryResidual c0)
      (memLp_two_auxiliaryResidual c0)‖ ^ 2 ≤ z₂ := by
    rw [Selfsimilar.norm_sq_massField]
    exact hz₂
  have h1 : |∫ x, ⟪auxiliarySource c0 x, Stationary.representative w x⟫| ≤
      √(w₁ + z₂ / (23187 / 100000)) *
        √(23187 / 100000 * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2) :=
    (abs_integral_inner_auxiliarySource_le c0 hη hdiv).trans
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (add_le_add hA (div_le_div_of_nonneg_right hZ hη.le)))
        (Real.sqrt_nonneg _))
  -- The source error.
  have h2 : |-∫ x, ⟪sourceError c0 x, Stationary.representative w x⟫| ≤
      S * ‖Stationary.massCLM w‖ := by
    rw [abs_neg, ← Selfsimilar.inner_massField_massCLM (memLp_two_sourceError c0) w hrep
      (ae_eq_refl _)]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have h3 := Eigenpair.abs_add_le_mul_sqrt hη hS0 h1 h2
  rw [hsplit]
  exact h3.trans (mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _))

/-- **The statement (4.87) from finitely many numbers**, p. 43: `M₅^v ≤ 15` at the mass weight
`η = 0.23187`. Let `c⁰_j` be any centres and `a_j` radii, and let `w₁`, `z₂`, `σ`, `τ` be real
numbers with

* `‖∇w⊥‖²_{L²} ≤ w₁` for the projected trial `w⊥` of `up_w.mat`;
* `‖Z‖²_{L²} ≤ z₂` for `Z = h₀ + v̄/2 - ∑_j c⁰_j q_j - λ_w v̄ + Δw⊥ - ∇p`;
* `|μ_j - ⟨Q ψ̄_j, v̄⟩ - c⁰_j| ≤ a_j` for the stored multipliers `μ_j`;
* `∑_{ij} a_i |⟨q_i, q_j⟩| a_j ≤ σ` and `∑_{ij} ⟨E_i, E_j⟩ ⟨q_j, q_i⟩ ≤ τ`, the entrywise form
  and the trace of the Gram matrices of the `q_j` and of the raw residuals `E_j`;
* `√(w₁ + z₂/η) + (√σ + √τ)/√η ≤ 15`.

Then `|⟨g₀, f⟩| ≤ 15 (η ‖f‖²_{L²} + ‖∇f‖²_{L²})^{1/2}` for every divergence-free `f ∈ H¹(ℝ³)³`
of the odd class that is orthogonal to `v̄`. It is `eigenvalue_functional_le_of_sourceError_le`
with the source allowance `√σ + √τ` of `norm_sourceError_le`, the form of the authors'
computation. -/
theorem eigenvalue_functional_le_of_bounds {c0 a : Fin 25 → ℝ}
    {w₁ z₂ σ τ : ℝ}
    (hw₁ : ∫ x, ∑ i : Fin 3, ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single i 1)‖ ^ 2 ≤ w₁)
    (hz₂ : ∫ x, ‖auxiliaryResidual c0 x‖ ^ 2 ≤ z₂)
    (ha : ∀ j, |multiplier j - (∫ x, ⟪Q x (psiOdd j x), vbar x⟫) - c0 j| ≤ a j)
    (hσ : ∑ i, ∑ j, a i * |∫ x, ⟪qOdd i x, qOdd j x⟫| * a j ≤ σ)
    (hτ : ∑ i, ∑ j, (∫ x, ⟪rawResidualOdd i x, rawResidualOdd j x⟫) *
      (∫ x, ⟪qOdd i x, qOdd j x⟫) ≤ τ)
    (hnum : √(w₁ + z₂ / (23187 / 100000)) + (√σ + √τ) / √(23187 / 100000) ≤ 15) :
    EigenvalueFunctionalLe :=
  eigenvalue_functional_le_of_sourceError_le hw₁ hz₂
    (add_nonneg (Real.sqrt_nonneg σ) (Real.sqrt_nonneg τ)) (norm_sourceError_le ha hσ hτ) hnum

/-- **The statement (4.87) from radii of the source coefficients**, p. 43: `M₅^v ≤ 15` at the
mass weight `η = 0.23187`, if `‖∇w⊥‖² ≤ w₁`, `‖Z‖² ≤ z₂`, `|c_j - c⁰_j| ≤ a_j` for the source
coefficients `c_j`, `∑_{ij} a_i |⟨q_i, q_j⟩| a_j ≤ σ` and `√(w₁ + z₂/η) + √σ/√η ≤ 15`. It is
`eigenvalue_functional_le_of_sourceError_le` with the allowance `√σ` of
`norm_sourceError_le_of_coeff`. Against `eigenvalue_functional_le_of_bounds` the trace `tr(GR·GQ)`
is gone: the pairings `⟨E_j, v̄⟩` of the residual columns with `v̄` enter the radii
(`abs_sourceCoeff_sub_le`), and the Gram matrix of the columns is not needed. -/
theorem eigenvalue_functional_le_of_coeff {c0 a : Fin 25 → ℝ} {w₁ z₂ σ : ℝ}
    (hw₁ : ∫ x, ∑ i : Fin 3, ‖fderiv ℝ auxiliaryPerp x (EuclideanSpace.single i 1)‖ ^ 2 ≤ w₁)
    (hz₂ : ∫ x, ‖auxiliaryResidual c0 x‖ ^ 2 ≤ z₂)
    (ha : ∀ j, |sourceCoeff j - c0 j| ≤ a j)
    (hσ : ∑ i, ∑ j, a i * |∫ x, ⟪qOdd i x, qOdd j x⟫| * a j ≤ σ)
    (hnum : √(w₁ + z₂ / (23187 / 100000)) + √σ / √(23187 / 100000) ≤ 15) :
    EigenvalueFunctionalLe :=
  eigenvalue_functional_le_of_sourceError_le hw₁ hz₂ (Real.sqrt_nonneg σ)
    (norm_sourceError_le_of_coeff ha hσ) hnum

end NavierStokes.Nonuniqueness.Exact.November
