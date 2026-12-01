/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Conclusion
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Bounds
public import NavierStokes.Nonuniqueness.Exact.Constants.Eigenpair
public import NavierStokes.Nonuniqueness.Exact.Candidates.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Exact.Candidates.Correction
public import NavierStokes.Nonuniqueness.Exact.Candidates.WeakIdentities
import FloatLib.Tactic.Interval

/-!
# Propositions 1 and 2 for the November data, from the printed bounds of Section 4.5

## Motivation

`Eigenpair.Fields.exists_eigenpairPerturbation` proves Proposition 2 of arXiv:2509.25116v3 (p. 6)
for all whole-space fields that satisfy a list of hypotheses. For the eigenpair of November 2026,
which printed bounds are enough: those of Section 4.5.1 (pp. 42-43) and the bound of `Θ_s` of
Section 4.5.3 (p. 46)? Does the eigenpair that the proposition gives have a negative
eigenvalue?

## The idea

The fields of Section 4.4 are built from the November data (`eigenFields`): the correction
`U = U₁ + G^U U₁` of the profile, the eigenfunction `v̄`, the 25 fields `q_j^v` in `L²(ℝ³)³`, the
25 inverse fields `φ_j^v` in `H¹(ℝ³)³`, the right sides `(𝓛^U - λ̄) φ_j^v`, the field `h₀` of
(4.49) and the residual `E^v`. Each hypothesis of the proposition is then a printed statement
about functions, or a consequence of the refined bounds (4.43) of `U₁`:

* the analogue of (4.23) for `v` on every ball (the first display of "Coercivity", p. 39)
  follows from Lemma 3 for the setting of the odd sector, with (4.70), (4.71), (4.72), (4.75),
  (4.76) and (4.78) at the zero extension of the field;
* (4.81), (4.82) bound `G^v` and `∇G^v`, and the bound of `Θ_s` its quadratic form;
* (4.68), (4.69) bound `v̄` and `∇v̄`. With them, the bound (4.96) of `‖∇U‖_{L²}` bounds `λ_con`
  (4.99), and the refined bound (4.43) of `U₁` bounds the part of `λ_lin` that carries `U`, at
  the weights of (4.100), and the first terms of the load `Ê_v`, at the weights of (4.97);
* (4.83) bounds the part of the load that carries `U₂ = G^U U₁`, and (4.66) bounds `E^v`;
* (4.87), a dual bound of `⟨g₀, ·⟩`, bounds the part of `λ_lin` that does not carry `U`, at the
  mass weight `0.23187 ≤ η_v`.

The arithmetic of Section 4.5.3 gives the coefficients (4.56) and Assumption 7 at these
bounds, and the output bound `‖v₁‖_{H¹,η_v} < 1.31·10⁻⁴`, which makes the constant of the
proposition a number.

Three hypotheses of the proposition are not numbers: the weak forms of the equations of `v̄` and
of the fields `φ_j^v`, and the identity (4.49) for `h₀`. They are theorems for the November
fields (`Candidates/WeakIdentities.lean`).

The bound of the proposition is `1700 (ε_v + ε_U) < 0.017`, and `-λ̄ ≥ 0.1131` by (4.67). So
`λ̃ = λ̄ + λ < 0`, and `ṽ = v̄ + v` is not zero because `⟨ṽ, v̄⟩ = 1`: the sentences "Hence,
`(λ̃, ṽ)` is an eigenpair" and "`ṽ` is nontrivial, and the eigenvalue `λ̃` is strictly negative"
of p. 6.

## Main results

All of them are about one example, the November data.

* `November.eigenFields`: the fields of Section 4.4 for a correction `U₁` of the profile.
* `November.le_finiteRankForm_odd`: the analogue of the linear estimate (4.23) for `v` on every ball
  `B(0, ρ)`, `ρ ≥ 32`, with `M₁^v`, `M₂^v` of (4.20) at the printed bounds.
* `November.propositions_of_printed`: there is `U` with Proposition 1 and `(λ, v)` with
  Proposition 2 for this `U`, with `‖v‖_{L²} + |λ| ≤ 1700 (ε_v + ε_U)`, from the printed
  statements (4.65) to (4.72), (4.74) to (4.87) and `Θ_s`, and nothing else.
* `November.exists_unstable_of_printed`: from the same statements, the linearization at
  `Ũ = Ū + U` has a weak eigenvalue `μ = -λ̃ > 0.096` with a nonzero divergence-free
  eigenfunction in `H¹(ℝ³)³`.

## Relations

`Eigenpair.Fields`, `Eigenpair.Fields.exists_eigenpairPerturbation` are in `Exact/Eigenpair/`; the
bounds (4.52), (4.53), (4.58) for fields are `Eigenpair.abs_lamLinU_add_G_le`,
`Eigenpair.abs_add_le_mul_sqrt` and `Eigenpair.Fields.abs_forcing_le`. The estimate (4.23) is
`Profile.le_finiteRankForm_zeroExtend` (`Exact/Profile/SettingLink.lean`). The correction of the
profile is `November.exists_correction` (`Candidates/ProfilePerturbation.lean`). The arithmetic is
`Constants/Eigenpair.lean`. The right sides `fOddL2` and the three weak identities are in
`Candidates/WeakIdentities.lean`. The profile as `L^∞` coefficients is
`CandidateCoefficients.cartesianVelocityTop`
(`Candidates/ClassicalFields.lean`). The unstable eigenpair is
`EigenpairPerturbation.exists_unstable` (`Statement/Perturbations.lean`).

## What stays open

The printed statements are hypotheses here, except (4.73), which is proved.
All of them are theorems, and `November.numericalBounds` (`Candidates/Nonuniqueness.lean`)
collects them. Two numbers of Section 4.5.3 are not exported: `|λ| < 0.00243` (4.103) and
`λ̃ < -0.1106` (Step 6). The
conclusion of `Eigenpair.Fields.exists_eigenpairPerturbation` bounds `‖v‖_{L²} + |λ|` only, which
gives `λ̃ < -0.096`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile PDE PDE.Fluid.Stokes.Ball
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

open Eigenpair

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-! ### The fields of Section 4.4 -/

/-- **The fields of Section 4.4 for the November data**, for a divergence-free `U₁`: the profile
on every ball, the correction `U = U₁ + G^U U₁`, the eigenpair `(λ̄, v̄)`, the fields `q_j^v`,
`φ_j^v` and `(𝓛^U - λ̄) φ_j^v`, the field `h₀` of (4.49) and the residual `E^v`. -/
def eigenFields (U₁ : H) (hU₁ : Stationary.divergenceCLM U₁ = 0) :
    Eigenpair.Fields (Fin 25) Ubar 32 where
  background := profileFields.background
  background_ae := profileFields.background_ae
  background_div := profileFields.background_div
  U := U₁ + GEvenH1 U₁
  U_div := by
    rw [map_add, hU₁, zero_add]
    exact divergenceCLM_finiteRankCorrection divergenceCLM_phiEvenH1 U₁
  vbar := vbarH1
  lambdabar := lambdaBar
  q := qOddL2
  Φ := phiOddH1
  Φ_div := divergenceCLM_phiOddH1
  f := fOddL2
  h0 := Selfsimilar.massField h0 memLp_two_h0
  Ev := Selfsimilar.massField (eigenResidual vbar qbar lambdaBar) (memLp_eigenResidual lambdaBar)

/-! ### The printed bounds on `v̄` in the form of Section 4.4 -/

/-- **`‖v̄‖_{L²} = 1`** for the element `vbarH1` of `H¹(ℝ³)³`. -/
theorem norm_massCLM_vbarH1 : ‖Stationary.massCLM vbarH1‖ = 1 := by
  have h1 := Stationary.inner_massCLM_eq_integral memLp_vbar memLp_vbar representative_vbarH1_ae
    representative_vbarH1_ae
  rw [← Selfsimilar.inner_massField_massField memLp_vbar memLp_vbar,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Selfsimilar.norm_massField,
    eLpNorm_vbar, ENNReal.toReal_one, one_pow] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

/-- **(4.68) for the representative**: the statement `NormVbarLe` bounds the representative of
`vbarH1` almost everywhere. -/
theorem ae_norm_representative_vbarH1_le (h68 : NormVbarLe) :
    ∀ᵐ x ∂(volume : Measure (ℝ^3)), ‖Stationary.representative vbarH1 x‖ ≤ 319 / 10000 :=
  representative_vbarH1_ae.mono fun x hx ↦ by
    rw [hx]
    exact h68 x

/-- **(4.69) for the weak gradient**: the statement `NormGradVbarLe` bounds the Frobenius norm of
the weak gradient of `vbarH1` almost everywhere. -/
theorem sqrt_sum_sq_gradientRepresentative_vbarH1_le (h69 : NormGradVbarLe) :
    ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative vbarH1 x k i ^ 2) ≤ 432 / 10000 :=
  decayingFieldBounds_vbar.sqrt_sum_sq_gradientRepresentative_le divergence_vbar h69

/-- **`⟨E^v, v̄⟩ = 0`** for the classes in `L²(ℝ³)³`. -/
theorem inner_massField_eigenResidual_vbarH1 :
    ⟪Selfsimilar.massField (eigenResidual vbar qbar lambdaBar) (memLp_eigenResidual lambdaBar),
      Stationary.massCLM vbarH1⟫ = 0 := by
  rw [Selfsimilar.inner_massField_massCLM _ vbarH1 memLp_vbar representative_vbarH1_ae]
  exact orthogonal

/-! ### The functional `λ_lin` and the load -/

/-- **The part of `λ_lin` that does not carry `U`**, (4.49) and the display after it (p. 39): for
every `w ∈ H¹(ℝ³)³`, `⟨h₀, (I + G^v) w⟩ = ⟨g₀, w⟩` with `g₀ = h₀ + ∑_j ⟨h₀, φ_j^v⟩ q_j^v`. -/
theorem inner_massField_h0_add_GOddH1 (w : H) :
    ⟪Selfsimilar.massField h0 memLp_two_h0, Stationary.massCLM (w + GOddH1 w)⟫ =
      ∫ x, ⟪g0 x, Stationary.representative w x⟫ := by
  have hw := Stationary.memLp_representative w
  have hG : ⟪Selfsimilar.massField h0 memLp_two_h0, Stationary.massCLM (GOddH1 w)⟫ =
      ∑ j, (∫ y, ⟪Stationary.representative w y, qOdd j y⟫) * ∫ y, ⟪h0 y, phiOdd j y⟫ := by
    change ⟪_, Stationary.massCLM (finiteRankCorrection qOddL2 phiOddH1 w)⟫ = _
    rw [finiteRankCorrection_apply, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right, Selfsimilar.inner_massField_massCLM memLp_two_h0
      (phiOddH1 j) (memLp_two_phiOdd j) (representative_phiOddH1_ae j)]
    congr 1
    exact inner_massField_massCLM_representative (memLp_two_qOdd j) w
  rw [map_add, inner_add_right, hG,
    Selfsimilar.inner_massField_massCLM memLp_two_h0 w hw (ae_eq_refl _)]
  unfold g0
  simp only [inner_add_left, sum_inner, real_inner_smul_left]
  rw [integral_add (integrable_inner_of_memLp_two memLp_two_h0 hw)
    (integrable_finsetSum _ fun j _ ↦
      (integrable_inner_of_memLp_two (memLp_two_qOdd j) hw).const_mul _),
    integral_finsetSum _ fun j _ ↦
      (integrable_inner_of_memLp_two (memLp_two_qOdd j) hw).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_comm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)

/-- **(4.57) for the November fields**: the statement `EvenForcingLe` bounds the part of the load
that carries `U₂ = G^U U₁`,
`|⟨(U₂·∇)v̄ + (v̄·∇)U₂, z⟩| ≤ 0.0638 ‖U₁‖_{L²} ‖z‖_{L²}` for all `U₁`, `z` in `H¹(ℝ³)³`. The
integrand is `⟨∑_j c_j F_j^U, z⟩` with `c_j = ⟨U₁, q_j^U⟩`. -/
theorem abs_convectionTrilinear_GEvenH1_le (h83 : EvenForcingLe) (U₁ z : H) :
    |Stationary.convectionTrilinear (GEvenH1 U₁) vbarH1 z +
        Stationary.convectionTrilinear vbarH1 (GEvenH1 U₁) z| ≤
      638 / 10000 * ‖Stationary.massCLM U₁‖ * ‖Stationary.massCLM z‖ := by
  have hU := Stationary.memLp_representative U₁
  have hz := Stationary.memLp_representative z
  have hF : MemLp (fun x ↦ ∑ j, (∫ y, ⟪Stationary.representative U₁ y, qEven j y⟫) •
      forcingEven j x) 2 volume :=
    memLp_finsetSum _ fun j _ ↦ (memLp_two_forcingEven j).const_smul
      (∫ y, ⟪Stationary.representative U₁ y, qEven j y⟫)
  -- The two convection terms are the pairing of `∑ c_j F_j` with `z`.
  have hsum : Stationary.convectionTrilinear (GEvenH1 U₁) vbarH1 z +
      Stationary.convectionTrilinear vbarH1 (GEvenH1 U₁) z =
        ⟪Selfsimilar.massField _ hF, Stationary.massCLM z⟫ := by
    rw [Selfsimilar.inner_massField_massCLM hF z hz (ae_eq_refl _),
      Stationary.convectionTrilinear_eq_integral, Stationary.convectionTrilinear_eq_integral,
      ← integral_add (Stationary.integrable_convectionDensity _ _ _)
        (Stationary.integrable_convectionDensity _ _ _)]
    refine integral_congr_ae ?_
    filter_upwards [representative_finiteRankCorrection_ae memLp_two_qEven
        representative_phiEvenH1_ae U₁,
      gradientRepresentative_finiteRankCorrection_ae memLp_two_qEven
        gradientRepresentative_phiEvenH1_ae U₁,
      decayingFieldBounds_vbar.gradientRepresentative_velocityH1_eq_fderiv_ae divergence_vbar,
      representative_vbarH1_ae] with x h1 h2 h3 h4
    have e1 : Stationary.representative (GEvenH1 U₁) x =
        ∑ j, (∫ y, ⟪Stationary.representative U₁ y, qEven j y⟫) • phiEven j x := h1
    have e2 (k i : Fin 3) : Stationary.gradientRepresentative (GEvenH1 U₁) x k i =
        (∑ j, (∫ y, ⟪Stationary.representative U₁ y, qEven j y⟫) •
          fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)) k := h2 k i
    have e3 (k i : Fin 3) : Stationary.gradientRepresentative vbarH1 x k i =
        fderiv ℝ vbar x (EuclideanSpace.single i 1) k := h3 k i
    rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [e2, e3, h4, ← Finset.sum_mul, ← add_mul]
    rw [Real.inner_apply]
    congr 1
    -- The component `k` of `(U₂·∇)v̄ + (v̄·∇)U₂`.
    have a1 : ∑ i, Stationary.representative (GEvenH1 U₁) x i *
        fderiv ℝ vbar x (EuclideanSpace.single i 1) k =
          fderiv ℝ vbar x (Stationary.representative (GEvenH1 U₁) x) k := by
      rw [continuousLinearMap_apply_coordinate (fderiv ℝ vbar x)]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have a2 : ∑ i, vbar x i * (∑ j, (∫ y, ⟪Stationary.representative U₁ y, qEven j y⟫) •
        fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)) k =
          (∑ j, (∫ y, ⟪Stationary.representative U₁ y, qEven j y⟫) •
            fderiv ℝ (phiEven j) x (vbar x)) k := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [continuousLinearMap_apply_coordinate (fderiv ℝ (phiEven j) x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [a1, a2, e1, map_sum]
    simp only [forcingEven, smul_add, Finset.sum_add_distrib, map_smul, PiLp.add_apply]
  -- Cauchy–Schwarz and the bound (4.83).
  have hnorm : ‖Selfsimilar.massField _ hF‖ ≤ 638 / 10000 * ‖Stationary.massCLM U₁‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h := h83 (Stationary.representative U₁) hU
    unfold coordEven at h
    rw [Stationary.integral_norm_representative_sq] at h
    rw [← real_inner_self_eq_norm_sq, Selfsimilar.inner_massField_massField, mul_pow]
    simp only [real_inner_self_eq_norm_sq]
    refine le_trans h (le_of_eq ?_)
    norm_num
  rw [hsum]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-! ### The linear estimate (4.23) for `v` -/

/-- **The linear estimate of the eigenpair problem for the November data**, the analogue of
(4.23): the first display of "Coercivity" (p. 39). On every ball `B(0, ρ)`, `ρ ≥ 32`, with the
constants `M₁^v`, `M₂^v` of (4.20) at the printed bounds of Section 4.5.1,

`(¼ - η₁ - M₂) ‖u‖² + (1 - M₁) ‖∇u‖² ≤ ⟨L^U u, u⟩ + ∑_j ⟨q_j^v, u⟩ ⟨(𝓛^U - λ̄) φ_j^v, u⟩`

for every odd divergence-free `u ∈ H¹₀(B(0, ρ))³` orthogonal to `v̄`. The paper's display has
`-λ̄ ‖u‖²` on both sides, in the operator `L₀` and in the constant; here it is on neither, and
`λ̄` enters with the coefficients (4.56). The estimate follows from the statements (4.70),
(4.71), (4.72), (4.75), (4.76) and (4.78); the tail bound (4.73) is proved. The proof is
`Profile.le_finiteRankForm_zeroExtend` for the odd setting of the November data, with (4.78) at
the zero extension of `u`, which is in the odd class. -/
theorem le_finiteRankForm_odd (h70 : CompensationNonneg) (h71 : StrainCompensation)
    (h72 : CompensationLe) (h75 : OddCaptureLe h70 h72) (h76 : GramErrorsLe h70 h72)
    (h78 : OddResidualLe) {ρ : ℝ} (hρ : 32 ≤ ρ) (u : Vb ρ) (hu : u ∈ truncatedSpace vbarH1 ρ) :
    (1 / 4 - eta1 - EigenpairInputs.printed.M2) *
        ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      (1 - EigenpairInputs.printed.M1) *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball
          (profileFields.background ρ) 0 (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        ∑ j, ⟪qOddL2 j, Stationary.massCLM
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ *
          ⟪fOddL2 j, Stationary.massCLM
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ := by
  obtain ⟨huodd, huorth⟩ := mem_truncatedSpace.mp hu
  -- The odd setting, with its constants from (4.75) and (4.76).
  have hnn : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      0 ≤ ⟪QBall x v, v⟫ := QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h70 x v
  have hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪QBall x v, v⟫ ≤ 447 / 100 * ‖v‖ ^ 2 := QBall_ae.mono fun x hx v ↦ by rw [hx]; exact h72 x v
  have hΛ : (0 : ℝ) ≤ 447 / 100 := by interval
  have hη : 0 < eta2 := by rw [eta2]; interval
  have h76' := h76.2
  have h75' : (oddSetting h70 h72).IsK6 (445 / 1000) := h75
  have hK₅ := oddSetting_isApproximationRate h70 h72
  unfold oddSetting at h76' h75' hK₅
  obtain ⟨hε₃, hG, hε₄⟩ := h76'
  -- (4.78) at the zero extension of `u`, which is divergence free and orthogonal to `v̄`.
  have hw := Stationary.memLp_representative
    (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
  have horthw : ∫ x, ⟪Stationary.representative
      (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x, vbar x⟫ = 0 := by
    rw [Stationary.inner_massCLM_eq_integral memLp_vbar hw representative_vbarH1_ae
      (ae_eq_refl _)] at huorth
    rw [← huorth]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have h := h78 _ hw (Stationary.distributionallyDivergenceFree_representative
    (divergenceCLM_zeroExtendBall (LinearMap.mem_ker.mp u.2)))
    (mem_oddSectorH1_iff.mp (zeroExtendBall_mem_oddSectorH1 huodd)) horthw
  unfold coordOdd residualOdd at h
  have hL (j : Fin 25) := memLp_two_linearizedVelocityResidual
    (profile.baseFieldBounds profile_scale_pos) (decayingFieldBounds_phiOdd j) lambdaBar
  have hΘ : |∑ j, (∫ x, ⟪qOdd j x, Stationary.representative
        (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x⟫) *
      ((∫ x, ⟪linearizedVelocityResidual Ubar (phiOdd j) lambdaBar x, Stationary.representative
          (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x⟫) -
        ∫ x, ⟪Q x (psiOdd j x), Stationary.representative
          (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x⟫)| ≤
      27 / 1000 * ∫ x, ‖Stationary.representative
        (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x‖ ^ 2 := by
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)) h
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    · rw [← integral_sub (integrable_inner_of_memLp_two (hL j) hw)
        (integrable_inner_of_memLp_two (memLp_two_Q_psiOdd j) hw)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
  -- The retained modes are represented by the functions `psiOdd`.
  have hψ : ∀ j, (sectorValue 32 true (oddEigenTable.mode j) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] psiOdd j := by
    intro j
    unfold psiOdd
    generalize oddEigenTable.mode j = v
    exact Filter.EventuallyEq.rfl
  have hlink := Profile.le_finiteRankForm_zeroExtend oddEigenTable QBall QBall_symm hnn hΛ hle
    hη (memLp_Q ∞) QBall_ae (fun x hx ↦ Q_eq_zero_of_le hx) hG (hε₄.trans_lt (by interval))
    hK₅ h75' (by interval) (by interval) hρ (profileFields.background ρ)
    (profileFields.background_div ρ hρ)
    (fun i j ↦ SobolevSpace.lipschitzCoefficient_deriv_ae
      profile.locallyLipschitz_cartesianVelocity Metric.isOpen_ball Metric.isBounded_ball i j)
    (fun x hx ↦ ⟨profile.differentiableAt_cartesianVelocity hx, fun v ↦ by
      rw [neg_mul]
      exact h71 x hx v⟩) psiOdd hψ qOddL2 fOddL2 memLp_two_qOdd hL
    (fun j i ↦ Selfsimilar.massField_apply_ae (qOdd j) (memLp_two_qOdd j) i)
    (fun j i ↦ Selfsimilar.massField_apply_ae _ (hL j) i)
    (fun j ↦ Filter.Eventually.of_forall fun x ↦ rfl) u
    (isInSector_true_iff.mpr (mem_oddSector_iff.mp huodd)) hΘ
  -- The weight and the bound of `Q` in the setting are `η₂` and `4.47`.
  have hη₂ : (oddEigenTable.setting QBall QBall_symm hnn hΛ hle hη).η₂ = eta2 := rfl
  have hlamQ : (oddEigenTable.setting QBall QBall_symm hnn hΛ hle hη).lamQ = 447 / 100 := rfl
  generalize oddEigenTable.setting QBall QBall_symm hnn hΛ hle hη = S
    at hε₃ hε₄ hlink hη₂ hlamQ
  -- The printed constants dominate those of the setting.
  have hM1 : M1 (447 / 100 * (1024 / 10000)) (445 / 1000) S.ε₄ ≤ EigenpairInputs.printed.M1 :=
    M1_le_M1 le_rfl le_rfl (by rw [EigenpairInputs.printed]; interval) hε₄
      (by rw [EigenpairInputs.printed]; interval)
  have hM2 : M2 S.η₂ (M1 (447 / 100 * (1024 / 10000)) (445 / 1000) S.ε₄) S.ε₃ S.lamQ
      (27 / 1000) ≤ EigenpairInputs.printed.M2 := by
    rw [hη₂, hlamQ]
    exact M2_le_M2 (by rw [eta2]; interval) hM1 hε₃ (by rw [EigenpairInputs.printed]; interval)
      (by interval) le_rfl le_rfl
  refine le_trans ?_ hlink
  gcongr

/-! ### Propositions 1 and 2 -/

/-- The inputs of the arithmetic of Section 4.5.3 for the November data: the printed bounds,
with the eigenvalue `λ̄` of the data in the place of its bound. -/
def eigenInputs : EigenpairInputs := { EigenpairInputs.printed with lam := lambdaBar }

/-- The inputs `eigenInputs` are within the printed bounds, by (4.67). -/
theorem eigenInputs_certified (h67 : EigenvalueLe) : eigenInputs.Certified := by
  (repeat' constructor) <;>
    first | exact h67 | norm_num [eigenInputs, EigenpairInputs.printed]

/-- **Propositions 1 and 2 (p. 6) for the November data, from the printed bounds of
Section 4.5.** Assume the statements (4.65) to (4.72), (4.74) to (4.87) of Section 4.5.1 and the
bound of `Θ_s` of Section 4.5.3 (p. 46) for the November data, and nothing else. Then there
are a divergence-free `U ∈ H¹(ℝ³)³` that satisfies (1.16) with
`‖U‖_{L²} ≤ 2 (1 + 4.29) / a^U · ε_U`, and, for this `U`, a number `λ` and a divergence-free
`v ∈ H¹(ℝ³)³` orthogonal to `v̄` that satisfy (1.18), with

`‖v‖_{L²} + |λ| ≤ 1700 (ε_v + ε_U)`,  `ε_v = 4.81·10⁻⁶`, `ε_U = 4.97·10⁻⁶`.

The profile correction is `U = U₁ + G^U U₁` with `U₁` of `exists_correction`; its norms are
bounded by (4.44), (4.95) and (4.96). The pair `(λ, v)` is that of
`Eigenpair.Fields.exists_eigenpairPerturbation` for the fields `eigenFields U₁`. Its hypotheses are
met as follows: the analogue of (4.23) is `le_finiteRankForm_odd`; (4.53) is (4.87) for the part of
`λ_lin` without `U`, at the
weight `0.23187 ≤ η_v`, and (4.52) for the part with `U`; (4.58) is `Fields.abs_forcing_le` with
(4.66), (4.68), (4.69), (4.83) and the bound (4.43) of `U₁`; the coefficients (4.56) and
Assumption 7 are the arithmetic of Section 4.5.3; the weak forms of the equations of `v̄` and of
the `φ_j^v`, and the identity (4.49) for `h₀`, are `weakEigenResidual`, `inner_fOddL2` and
`weakForm_vbar_eq_inner_h0`. The constant `1700` comes from the output bound
`‖v₁‖_{H¹,η_v} < 1.31·10⁻⁴` of p. 47. -/
theorem propositions_of_printed
    (h65 : ProfileResidualLe) (h66 : EigenpairResidualLe) (h67 : EigenvalueLe) (h68 : NormVbarLe)
    (h69 : NormGradVbarLe) (h70 : CompensationNonneg) (h71 : StrainCompensation)
    (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72) (h75 : OddCaptureLe h70 h72)
    (h76 : GramErrorsLe h70 h72) (h77 : EvenResidualLe) (h78 : OddResidualLe)
    (h79 : EvenAmplificationLe) (h80 : EvenGradAmplificationLe) (h81 : OddAmplificationLe)
    (h82 : OddGradAmplificationLe) (h83 : EvenForcingLe) (h84 : EvenCoefficientsLe)
    (h85 : InteractionAggregateLe) (h86 : GradAggregateLe) (h87 : EigenvalueFunctionalLe)
    (hΘs : ThetaSBound) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      ∃ (lam : ℝ) (v : H), EigenpairPerturbation Ubar U lambdaBar vbarH1
        (eigenResidual vbar qbar lambdaBar) epsU epsV 1700 lam v := by
  obtain ⟨U₁, hU₁even, -, hfam, hU₁div, h116⟩ :=
    November.exists_correction h65 h70 h71 h72 h74 h76 h77 h79 h80 h84 h85 h86
  have hs := ProfileInputs.printed_certified
  have ht := eigenInputs_certified h67
  -- The norms of `U = U₁ + G^U U₁`, by (4.44), (4.95) and (4.96).
  obtain ⟨hN, hgU⟩ := Profile.norm_add_G_le profileFields.ballProblems
    (Θφ := ProfileInputs.printed.Θφ) (Θdφ := ProfileInputs.printed.Θdφ)
    (fun w ↦ norm_massCLM_GEvenH1_le h79 w) (fun w ↦ norm_gradientCLM_GEvenH1_le h80 w) U₁
  have h95 := hfam (1 + ProfileInputs.printed.Θφ) 0 (by linarith [hs.Θφ_nonneg]) le_rfl
  rw [zero_mul, add_zero] at h95
  have h96 := hfam ProfileInputs.printed.Θdφ 1 hs.Θdφ_nonneg zero_le_one
  rw [one_mul] at h96
  have hUnorm : ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖ < 487 / 10 ^ 6 :=
    (hN.trans h95).trans_lt (JU_correction_lt hs)
  have hg : ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ < 445 / 10 ^ 6 :=
    (hgU.trans h96).trans_lt (JU_correction_grad_lt hs)
  -- The feedback `ε₅` of (4.52), bounded by (4.100).
  have hε₅lt : eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
      ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ < 188 / 10 ^ 5 :=
    ((eps5_le (s := ProfileInputs.printed) ht hN hgU).trans
      (hfam _ _ (pFeedback_nonneg hs ht) (qFeedback_nonneg ht))).trans_lt (JU_pFeedback_qFeedback_lt
          hs ht)
  have hε₅0 : 0 ≤ eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
      ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ :=
    mul_nonneg (by linarith [ht.Θφ_nonneg]) (add_nonneg
      (mul_nonneg ht.dvSup_nonneg (norm_nonneg _)) (mul_nonneg ht.vSup_nonneg (norm_nonneg _)))
  -- The bounds of `v̄`, of `G^v` and of its quadratic form.
  have hS : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      ‖Stationary.representative vbarH1 x‖ ≤ eigenInputs.vSup :=
    ae_norm_representative_vbarH1_le h68
  have hL : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative vbarH1 x k i ^ 2) ≤ eigenInputs.dvSup :=
    sqrt_sum_sq_gradientRepresentative_vbarH1_le h69
  have h421 : ∀ w : H, ‖Stationary.massCLM (GOddH1 w)‖ ≤
      eigenInputs.Θφ * ‖Stationary.massCLM w‖ := fun w ↦ norm_massCLM_GOddH1_le h81 w
  have h421' : ∀ w : H, ‖Stationary.gradientCLM (GOddH1 w)‖ ≤
      eigenInputs.Θdφ * ‖Stationary.massCLM w‖ := fun w ↦ norm_gradientCLM_GOddH1_le h82 w
  have hΘs' : ∀ w : H, |⟪Stationary.massCLM (w + GOddH1 w), Stationary.massCLM w⟫| ≤
      eigenInputs.Θs * ‖Stationary.massCLM w‖ ^ 2 :=
    fun w ↦ abs_inner_massCLM_add_GOddH1_le hΘs w
  -- (4.99) and the coefficients (4.56).
  have hlcon : |lamCon (U₁ + GEvenH1 U₁) vbarH1| < 142 / 10 ^ 7 :=
    abs_lamCon_lt ht (abs_lamCon_le_of_norm_eq_one _ _ hS norm_massCLM_vbarH1) hg
  have hco := coefficients ht SobolevSpace.Inequalities.sobolevProductConstantThree_pos.le le_rfl
    (norm_nonneg (Stationary.gradientCLM (U₁ + GEvenH1 U₁))) hg hlcon
  -- (4.53): the dual bound (4.87) for the part without `U`, and (4.52) for the part with `U`.
  have h453 : ∀ w ∈ oddSectorH1, Stationary.divergenceCLM w = 0 →
      ⟪Stationary.massCLM w, Stationary.massCLM vbarH1⟫ = 0 →
      |(eigenFields U₁ hU₁div).lamLin w| ≤ (eigenInputs.M₅ +
          eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
            ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ / √etaV) *
        √(etaV * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2) := by
    intro w hwodd hdiv horth
    rw [Fields.lamLin_apply]
    refine Eigenpair.abs_add_le_mul_sqrt (by rw [etaV]; interval) hε₅0 ?_ ?_
    · have horth' : ∫ x, ⟪Stationary.representative w x, vbar x⟫ = 0 := by
        rw [← horth]
        exact (Stationary.inner_massCLM_eq_integral (Stationary.memLp_representative w)
          memLp_vbar (ae_eq_refl _) representative_vbarH1_ae).symm
      have h1 : ⟪(eigenFields U₁ hU₁div).h0,
          Stationary.massCLM (w + (eigenFields U₁ hU₁div).G w)⟫ =
            ∫ x, ⟪g0 x, Stationary.representative w x⟫ := inner_massField_h0_add_GOddH1 w
      rw [h1]
      exact abs_le_mul_sqrt_of_weight_le (by rw [etaV]; interval)
        (by rw [eigenInputs, EigenpairInputs.printed]; interval) (h87 w hwodd hdiv horth')
    · exact Eigenpair.abs_lamLinU_add_G_le (U₁ + GEvenH1 U₁) vbarH1 GOddH1 hS hL h421 w
  -- (4.58): the load, with (4.66), (4.83) and the bound (4.43) of `U₁`.
  have h458 : ∀ z : H, |(eigenFields U₁ hU₁div).forcing z| ≤
      eigenInputs.epsHat * ‖Stationary.massCLM z‖ := fun z ↦
    (eigenFields U₁ hU₁div).abs_forcing_le U₁ (GEvenH1 U₁) rfl
      ((Selfsimilar.norm_massField (eigenResidual vbar qbar lambdaBar)
        (memLp_eigenResidual lambdaBar)).le.trans
          (ENNReal.toReal_le_of_le_ofReal (by rw [epsV]; interval) h66))
      hS hL (fun z ↦ abs_convectionTrilinear_GEvenH1_le h83 U₁ z)
      (hfam _ _ (add_nonneg ht.dvSup_nonneg ht.ΘF_nonneg) ht.vSup_nonneg) z
  -- Proposition 2 for the fields.
  have hc : Continuous Ubar := profile.locallyLipschitz_cartesianVelocity.continuous
  obtain ⟨lam, v, hP2⟩ := (eigenFields U₁ hU₁div).exists_eigenpairPerturbation
      (memLp_eigenResidual lambdaBar) rfl
    profile.cartesianVelocityTop profile.cartesianVelocityTop_ae hc
    (fun x hx ↦ (profile.contDiffAt_cartesianVelocity hx).of_le (by simp))
    (fun x hx ↦ profile.divergence_cartesianVelocity hx)
    (fun i j ↦ (profile.memLp_partialDeriv_cartesianVelocity_component profile_scale_pos
      (p := 2) (by norm_num) i j).locallyIntegrable (by norm_num))
    profile.isEvenAxisymmetric_cartesianVelocity
    (add_mem hU₁even (finiteRankCorrection_mem_evenSectorH1 phiEvenH1_mem_evenSectorH1 U₁))
    vbarH1_mem_oddSectorH1 divergenceCLM_vbarH1 phiOddH1_mem_oddSectorH1
    inner_massCLM_phiOddH1_vbarH1 norm_massCLM_vbarH1 inner_massField_eigenResidual_vbarH1
    weakEigenResidual
    (fun φ hφ _ ↦ weakForm_vbar_eq_inner_h0 profile.cartesianVelocityTop
        profile.cartesianVelocityTop_ae φ hφ)
    inner_fOddL2
    (eigenpairBoundedMapping_of_lt ht hε₅lt (epsHat_nonneg ht) (epsHat_lt ht))
        (by rw [cV]; interval)
    (by rw [eigenInputs, EigenpairInputs.printed]; interval) hε₅0 (epsHat_nonneg ht)
    (epsU := epsU) (epsv := epsV) (by rw [epsV, epsU]; interval) hco ht.Θφ_nonneg ht.Θdφ_nonneg
    le_rfl le_rfl h421 h421' hΘs'
    (fun ρ hρ u hu ↦ le_finiteRankForm_odd h70 h71 h72 h75 h76 h78 hρ u hu) h453
    (mul_nonneg (by linarith [ht.Θφ_nonneg]) (add_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg ht.dvSup_nonneg (norm_nonneg _))) (mul_nonneg ht.vSup_nonneg (norm_nonneg _))))
    (fun w ↦ (eigenFields U₁ hU₁div).abs_lamLin_le_mass hS hL h421 w) h458
  refine ⟨U₁ + GEvenH1 U₁, ⟨(eigenFields U₁ hU₁div).U_div, h116,
    hUnorm.le.trans (by rw [aU, epsU]; interval)⟩, lam, v, hP2.divergenceFree,
        hP2.eigenpairPerturbationEquation,
    hP2.orthogonal, hP2.norm_add_abs_le.trans ?_⟩
  -- The constant of the proposition is at most `1700`.
  rw [div_mul_cancel₀ _ (by norm_num [epsV, epsU])]
  obtain ⟨hN₀, -⟩ := output_lt (aTilde_gt ht hε₅lt) (epsHat_lt ht)
  have hN₀0 : 0 ≤ eigenInputs.epsHat / (2 * √((aTilde aV eigenInputs.Θs eigenInputs.M₅
      (eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
        ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖) etaV RV - etaV * bV) *
        (bV - cV / (2 * √etaV)))) := div_nonneg (epsHat_nonneg ht) (by positivity)
  have hsqrt : (48 / 100 : ℝ) ≤ √etaV := Real.le_sqrt_of_sq_le (by rw [etaV]; interval)
  have hr : 1 / √etaV ≤ 100 / 48 := by
    rw [div_le_div_iff₀ (by linarith) (by interval)]
    linarith
  have hr0 : 0 ≤ 1 / √etaV := by positivity
  have hΘφ : eigenInputs.Θφ = 521 / 10 := rfl
  have hM₅ : eigenInputs.M₅ = 15 := rfl
  generalize eigenInputs.epsHat / (2 * √((aTilde aV eigenInputs.Θs eigenInputs.M₅
      (eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
        ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖) etaV RV - etaV * bV) *
        (bV - cV / (2 * √etaV)))) = N₀ at hN₀ hN₀0 ⊢
  generalize eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
      ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ = ε₅ at hε₅lt hε₅0 ⊢
  rw [hΘφ, hM₅, div_eq_mul_one_div (1 + 521 / 10 : ℝ), div_eq_mul_one_div ε₅]
  generalize 1 / √etaV = r at hr hr0 ⊢
  have h1 : (1 + 521 / 10 : ℝ) * r * N₀ ≤ (1 + 521 / 10) * (100 / 48) * (131 / 10 ^ 6) := by
    gcongr
  have h2 : (15 + ε₅ * r) * N₀ ≤ (15 + 188 / 10 ^ 5 * (100 / 48)) * (131 / 10 ^ 6) := by
    gcongr
  have h3 := (abs_nonneg (lamCon (U₁ + GEvenH1 U₁) vbarH1))
  norm_num [epsV, epsU] at h1 h2 ⊢
  linarith

/-- **The unstable eigenpair of Proposition 2 for the November data** (p. 6): "Hence,
`(λ̃, ṽ) = (λ̄ + λ, v̄ + v)` is an eigenpair of the linearized operator", "`ṽ` is nontrivial, and
the eigenvalue `λ̃` is strictly negative". Assume the printed statements of
`propositions_of_printed`. Then there is a divergence-free `U ∈ H¹(ℝ³)³` with Proposition 1,
and the linearization at `Ũ = Ū + U` has a weak eigenvalue `μ = -λ̃ > 0.096` with a nonzero
divergence-free eigenfunction `ṽ ∈ H¹(ℝ³)³`.

The pair is that of `propositions_of_printed`. The eigenfunction is not zero because
`⟨ṽ, v̄⟩ = ‖v̄‖² = 1`. The eigenvalue is negative because `|λ| ≤ 1700 (ε_v + ε_U) < 0.0167` and
`λ̄ ≤ -0.1131` by (4.67). The paper's bound `λ̃ < -0.1106` (Step 6, p. 47) uses `|λ| < 0.00243`
(4.103), which the conclusion of Proposition 2 does not carry. -/
theorem exists_unstable_of_printed
    (h65 : ProfileResidualLe) (h66 : EigenpairResidualLe) (h67 : EigenvalueLe) (h68 : NormVbarLe)
    (h69 : NormGradVbarLe) (h70 : CompensationNonneg) (h71 : StrainCompensation)
    (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72) (h75 : OddCaptureLe h70 h72)
    (h76 : GramErrorsLe h70 h72) (h77 : EvenResidualLe) (h78 : OddResidualLe)
    (h79 : EvenAmplificationLe) (h80 : EvenGradAmplificationLe) (h81 : OddAmplificationLe)
    (h82 : OddGradAmplificationLe) (h83 : EvenForcingLe) (h84 : EvenCoefficientsLe)
    (h85 : InteractionAggregateLe) (h86 : GradAggregateLe) (h87 : EigenvalueFunctionalLe)
    (hΘs : ThetaSBound) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      ∃ μ : ℝ, 96 / 1000 < μ ∧ ∃ w : H, w ≠ 0 ∧ Stationary.divergenceCLM w = 0 ∧
        WeakEigenEquation (Ubar + Stationary.representative U) μ w := by
  obtain ⟨U, hU, lam, v, hP2⟩ := propositions_of_printed h65 h66 h67 h68 h69 h70 h71 h72 h74
    h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 hΘs
  have h67' : lambdaBar ≤ -(1131 / 10000) := h67
  have hlam : |lam| ≤ 1700 * (epsV + epsU) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hP2.norm_add_abs_le
  have hsmall : (1700 : ℝ) * (epsV + epsU) < 167 / 10000 := by rw [epsV, epsU]; interval
  refine ⟨U, hU, -(lambdaBar + lam), ?_, vbarH1 + v, hP2.ne_zero norm_massCLM_vbarH1,
    hP2.divergenceFree_eigenfunction divergenceCLM_vbarH1, hP2.weakEigenEquation weakEigenResidual⟩
  linarith [le_abs_self lam]

end NavierStokes.Nonuniqueness.Exact.November
