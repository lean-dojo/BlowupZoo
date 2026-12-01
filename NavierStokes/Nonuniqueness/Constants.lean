/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Constants.Propagate
public import NavierStokes.Nonuniqueness
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Gram
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Gram
public import NavierStokes.Nonuniqueness.Ball.EvenCapture
public import NavierStokes.Nonuniqueness.Ball.OddCapture
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableResidual
public import NavierStokes.Nonuniqueness.Correction.BallCorrection
public import NavierStokes.Nonuniqueness.Eigenvalue.Capture
public import NavierStokes.Nonuniqueness.Eigenvalue.EigenvalueEnclosure
public import NavierStokes.Nonuniqueness.Eigenvalue.UnstableEigenvalue
public import NavierStokes.Nonuniqueness.Profile.CompensationMaximum
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimum
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Final
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMapNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Final
public import NavierStokes.Nonuniqueness.Profile.FluidCompensation
public import NavierStokes.Nonuniqueness.Profile.RefinedResidualEnergy

/-!
# The numbers of the nonuniqueness theorem in the web of constants

## Motivation

The proof of Theorem 1 of Hou, Wang and Yang (`NavierStokes.nonuniqueness`, level 8) runs
through a chain of numbers: the residual of the candidate, the margin of the compensation, the
constants of the capture estimate on the ball, the norms of the finite-rank fields, the
coercivity of the corrected form, the radii of the correction, the perturbation of the
linearization and the margins of the determinant. Each is a rational budget that one
certificate proves and a later step consumes, and a better value of one leaves room further
down. This module registers them in the web of constants of `Constants.Web`, with the theorems
of the level that give their values, so that `propagate_constants` proves what follows and a
page can show what depends on what.

## The idea

A constant means the statement of the level in which it appears, with the constant as its only
variable: the residual `∫ |E|² ≤ ε_U²` of the refined candidate, the fluid compensation
`⟨(∇Ū + Q) v, v⟩ ≥ -η₁ |v|²`, the four matrix certificates of the capture estimate in each
sector (`K6Bound`, `Eps3Bound`, `Eps4Bound`, `GramBound`), the map norms of the finite-rank
reconstruction, the coercivity of the corrected profile form, the radii of Proposition 1, the
norm of the perturbation, the amplification and the residual of the determinant fields and the
place of the unstable eigenvalue. The proved values are the theorems of the level, with the
frozen rationals of `Profile/FrozenParameters.lean` written out as numbers. Where a statement
carries two constants, the partner is a threshold (the capture estimate: a mass constant below
`1/4`, a gradient constant below `1`) or its frozen value (the coercivity).

Two kinds of links are theorems for every value of their inputs. The capture constants `M₁`
and `M₂` of a sector follow from its certificates `K₆`, `ε₃`, `ε₄`, `g` and the largest
capture eigenvalue by `sectorCapture_of_bounds`, which is `Ball.sector_capture_of_matrices`
carried to every ball. The two margins of the bracket of the eigenvalue close by
`Eigenvalue.exists_unstable_eigen_mem_Ioo_of_fields` (`bracket_lower`, `bracket_upper`). The
rest of the route, from the capture constants through the coercivity, the radii and the
perturbation to the determinant margin, is proved in the level only at the frozen rationals.
It is recorded with `printed_derivation` and `printed_condition`, which cite the Lean theorem
that checks it at the frozen values and the paper, and its values are never certified.

## Main results

The constants and their proved values: `hwy.residual` (`7/5000000`), `hwy.compensation`
(`199/1000`), `hwy.Qmax` (`9/2`), `hwy.Qmin` (`1/5000`); for the even sector
`hwy.even.K6` (`1089/2500`), `hwy.even.eps3` (`10⁻⁸`), `hwy.even.eps4` (`3/200`),
`hwy.even.gram` (`139/25`), `hwy.even.eigmax` (`1466/125`), and for the odd sector
`1113/2500`, `10⁻⁸`, `29/2000`, `301/50`, `42873/1000`; the fields `hwy.fields.A` (`51/200`),
`hwy.fields.I` (`693/1000`), `hwy.fields.Gr` (`1/347500`), `hwy.fields.GU` (`447/100`),
`hwy.fields.Gsup` (`159/1000`), `hwy.fields.Ggrad` (`311/1000`); the coercivity `hwy.a`
(`4251/100000`) and `hwy.b` (`103/1000`); the radii `hwy.r0` (`83/2500000`) and `hwy.r1`
(`107/10000000`); the bounds of `U₂`, `hwy.U2.L2`, `hwy.U2.sup`, `hwy.U2.grad`; the odd
capture `hwy.odd.capture` (`5448501589/57887826525`); the perturbation `hwy.det.eps`
(`93/2500000`, `463/20000000` and `5787171/250000000000`); `hwy.det.tG` (`1200`) and
`hwy.det.delta` (`1/100`); the eigenvalue `hwy.mu.low` (`21/200`, and `0` from the main route)
and `hwy.mu.high` (`3/25`); the bracket `hwy.bracket.ta` (`3329`), `hwy.bracket.da`
(`27/2000`), `hwy.bracket.tb` (`3431`) and `hwy.bracket.db` (`169/12500`). `hwy.fields.K7` and
`hwy.fields.M3` have no meaning in Lean and get their values from printed relations.

The derivations `even_M1_le`, `even_M2_le`, `odd_M1_le`, `odd_M2_le` and the conditions
`bracket_lower`, `bracket_upper` hold for every value of their inputs. `propagate_constants` at
the end of the module proves, in `NavierStokes.Nonuniqueness.Constants.certified`,
`M₁ ≤ 0.896282693` and `M₂ ≤ 0.00448206555` for the even sector, `M₁ ≤ 0.905878284` and
`M₂ ≤ 0.00453197238` for the odd sector, and the two conditions of the bracket, with margins
about `0.00356` and `0.00117`.

## Relations

The theorems come from `Profile/`, `Ball/`, `Correction/`, `ProfilePerturbation` and `Eigenvalue/`.
`Ball.even_capture_of_certificates` and `Ball.odd_capture_of_certificates` state the estimate of
`sectorCapture_of_bounds` at the frozen certificates, with `p₀ = 329/5` and `p₀ = 261` in place
of `λ̃_max g`. The positivity of diagonal forms is Mathlib's `Matrix.posSemidef_diagonal_iff`. No
module of the library imports this one.

## What stays open

The level states its route at the frozen rationals: `exists_ball_correction_of_certificates`,
`IsExactCorrectionSplit`, `profileForm_coercive`, `Eigenvalue.abs_exactPerturbation_le_of_budget`
and `exists_unstable_eigen_of_fields` fix `a`, `b`, `r₀`, `r₁`, the map norms, `ε`, `δ` and
`t_G`. A better `ε_U`, `η₁` or capture constant therefore gives no proved smaller radius and no
proved larger determinant margin; the printed relations show what it would give. Those theorems,
stated with their constants as variables and the frozen versions as corollaries, would make the
chain certified. The main route takes `ε = 93/2500000`, where `5787171/250000000000` is proved;
with it the determinant margin `1 - θ - δ - ε t_G` would be about `0.0563` instead of `0.0395`.
The numbers of the paper belong to its published candidate and its own eigenpairs, and its
residual to another pairing. They are cited, and set against the Lean values only for `λ_Q` and
`η₁`, which are the same.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Constants

open MeasureTheory Metric Matrix SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator PDE.Fluid.Stokes.Ball
open NavierStokes.SpectralProfile NavierStokes.Selfsimilar NavierStokes.Nonuniqueness.Ball
  NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.Eigenvalue
open scoped RealInnerProductSpace Sobolev ENNReal

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-! ## The candidate and the compensation -/

register_constant hwy.residual "ε_U, the L² norm of the stationary residual of the refined \
  candidate Ū, for Lebesgue measure on ℝ³" upper
  mono (fun _ _ hv hvw ↦ le_trans hv (by gcongr))
  := fun v ↦ (∫⁻ x, ENNReal.ofReal (‖frozenStationaryResidual x‖ ^ 2)) ≤ ENNReal.ofReal v ^ 2

-- In float64 the residual of the refined candidate has norm about 1.2768·10⁻⁶.
constant_source hwy.residual "Hou, Wang and Yang, (4.44): 6.5·10⁻⁷ for the published candidate, \
  in the pairing of the published code, which this norm is not set against"

/-- The residual of the refined candidate: `∫ |E|² ≤ (7/5000000)²`
(`SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert`). -/
@[bounds hwy.residual] theorem residual_le : hwy.residual.holds (7 / 5000000) := by
  have h := lintegral_sq_frozenStationaryResidual_le_cert
  rw [show ((Frozen.epsU : ℚ) : ℝ) = 7 / 5000000 by norm_num [Frozen.epsU],
    ENNReal.ofReal_pow (by norm_num)] at h
  exact h

register_constant hwy.compensation "η₁, the margin of the fluid compensation: \
  ⟨(∇Ū(x) + Q(x)) v, v⟩ ≥ -η₁ |v|² at every x ≠ 0, with the published compensation Q" upper
  mono (fun _ _ hv hvw x hx v ↦
    le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hvw) (sq_nonneg ‖v‖)) (hv x hx v))
  := fun η ↦ ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -η * ‖v‖ ^ 2 ≤
    ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
      publishedCompensation.cartesianOperator x v, v⟫

attribute [bounds hwy.compensation] frozen_fluid_compensation

constant_source hwy.compensation "Hou, Wang and Yang, (4.45), for the published candidate"
  printed := 0.199

register_constant hwy.Qmax "λ_Q, a bound of the largest eigenvalue of the published \
  compensation Q at every point" upper
  mono (fun _ _ hv hvw x v ↦
    le_trans (hv x v) (mul_le_mul_of_nonneg_right hvw (sq_nonneg ‖v‖)))
  := fun l ↦ ∀ x v : ℝ^3, ⟪publishedCompensation.cartesianOperator x v, v⟫ ≤ l * ‖v‖ ^ 2

attribute [bounds hwy.Qmax] publishedCompensation_quadForm_le

-- In float64 the largest eigenvalue of Q is about 4.469.
constant_source hwy.Qmax "Hou, Wang and Yang, (4.46)" printed := 4.5

register_constant hwy.Qmin "δ_Q, the defect of positivity of the published compensation Q: \
  ⟨Q(x) v, v⟩ ≥ -δ_Q |v|² at every point" upper
  mono (fun _ _ hv hvw x v ↦
    le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hvw) (sq_nonneg ‖v‖)) (hv x v))
  := fun d ↦ ∀ x v : ℝ^3, -d * ‖v‖ ^ 2 ≤ ⟪publishedCompensation.cartesianOperator x v, v⟫

-- In float64 the least eigenvalue of the stored Q on a mesh is about -4.0·10⁻⁵.
constant_source hwy.Qmin "Hou, Wang and Yang, Sections 4.2 and 6.1, take Q positive \
  semidefinite"

/-- The published compensation is at least `-1/5000` (`publishedCompensation_quadForm_ge`). -/
@[bounds hwy.Qmin] theorem Qmin_le : hwy.Qmin.holds (1 / 5000) := fun x v ↦ by
  have h := publishedCompensation_quadForm_ge x v
  rwa [show ((Frozen.deltaQ : ℚ) : ℝ) = 1 / 5000 by norm_num [Frozen.deltaQ]] at h

/-! ## The capture estimate on the ball

The certificates of the capture estimate, for a trial family `φ` of ball modes with roots `α`
and captured modes with coefficients `C` and eigenvalues `μ`, as predicates in their constant,
and the capture estimate that they give. -/

section Capture

variable {N m : ℕ}

/-- The certificate of the capture estimate, the display after (4.19), with the constant `K₆`:
`K₆ E - A_δ + (A_δ C) Λ⁻¹ (A_δ C)ᵀ ⪰ 0`, with `E` the diagonal energy Gram matrix and `A_δ` the
shifted compensation matrix of the trial family. -/
def K6Bound (α : Fin N → ℝ) (φ : Fin N → ℝ^3 → ℝ^3) (C : Matrix (Fin N) (Fin m) ℝ)
    (μ : Fin m → ℝ) (K₆ : ℝ) : Prop :=
  ∀ c : Fin N → ℝ, 0 ≤ c ⬝ᵥ ((K₆ • diagonal (ballEnergyWeight α φ) - ballShiftedMatrix φ +
    (ballShiftedMatrix φ * C) * diagonal (fun j ↦ (μ j)⁻¹) * (ballShiftedMatrix φ * C)ᵀ) *ᵥ c)

/-- The one-sided Gram certificate of the captured modes, `Cᵀ A C ⪰ (1 - ε₃) Λ` (Lemma 1 of Hou,
Wang and Yang, one-sided). -/
def Eps3Bound (φ : Fin N → ℝ^3 → ℝ^3) (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ)
    (ε₃ : ℝ) : Prop :=
  ∀ d : Fin m → ℝ, 0 ≤ d ⬝ᵥ ((Cᵀ * ballCompensationMatrix φ * C - (1 - ε₃) • diagonal μ) *ᵥ d)

/-- The angle certificate of the captured modes in the Loewner form of Lemma 2 of Hou, Wang and
Yang: `Λ⁻¹ Rᵀ E⁻¹ R Λ⁻¹ ≤ ε₄² Cᵀ E C` for the residual coefficients `R`. -/
def Eps4Bound (α : Fin N → ℝ) (φ : Fin N → ℝ^3 → ℝ^3) (C : Matrix (Fin N) (Fin m) ℝ)
    (μ : Fin m → ℝ) (ε₄ : ℝ) : Prop :=
  ∀ b : Fin m → ℝ, ∑ k, (∑ j, ballResidualMatrix α φ C μ k j * (b j / μ j)) ^ 2 /
      ballEnergyWeight α φ k ≤ ε₄ ^ 2 * ∑ k, ballEnergyWeight α φ k * (C *ᵥ b) k ^ 2

/-- The Gram certificate: the Gram matrix of the functions `μⱼ⁻¹ Q ψ̄ⱼ` is at most `g`. -/
def GramBound (ψbar : Fin m → ℝ^3 → ℝ^3) (μ : Fin m → ℝ) (g : ℝ) : Prop :=
  ∀ c : Fin m → ℝ, c ⬝ᵥ (ballProjectionGram ψbar μ *ᵥ c) ≤ g * ∑ j, c j ^ 2

/-- The capture estimate of the sector `odd` with the gradient constant `m₁` and the mass
constant `m₂`: for every `ρ ≥ 32` and every divergence-free `u ∈ H¹₀(B(0, ρ))³` whose zero
extension lies in the sector, `∫ ⟨Q u, u⟩ - ∑ⱼ (∫ ⟨u, Q ψ̄ⱼ⟩)² / μⱼ ≤ m₁ ‖∇u‖² + m₂ ‖u‖²`. -/
def SectorCapture (odd : Bool) (ψbar : Fin m → ℝ^3 → ℝ^3) (μ : Fin m → ℝ) (m₁ m₂ : ℝ) :
    Prop :=
  ∀ ρ : ℝ, 32 ≤ ρ → ∀ u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3),
    ZeroBoundaryVectorSpace.divergence u = 0 →
    Symmetry.IsInSector odd (Nonuniqueness.ballField ρ u) →
    (∫ x in ball (0 : ℝ^3) ρ, ⟪publishedCompensation.cartesianOperator x
        (ZeroBoundaryVectorSpace.toLp u x), ZeroBoundaryVectorSpace.toLp u x⟫) -
      ∑ j, (∫ x in ball (0 : ℝ^3) ρ, ⟪ZeroBoundaryVectorSpace.toLp u x,
        publishedCompensation.cartesianOperator x (ψbar j x)⟫) ^ 2 / μ j ≤
      m₁ * ‖ZeroBoundaryVectorSpace.gradient u‖ ^ 2 + m₂ * ‖ZeroBoundaryVectorSpace.toLp u‖ ^ 2

/-- The diagonal of the energy Gram matrix of a trial family is nonnegative. -/
theorem ballEnergyWeight_nonneg (α : Fin N → ℝ) (φ : Fin N → ℝ^3 → ℝ^3) (k : Fin N) :
    0 ≤ ballEnergyWeight α φ k := by
  have h : (0 : ℝ) ≤ Frozen.eta2 := by norm_num [Frozen.eta2]
  unfold ballEnergyWeight ballMassMatrix
  rw [Matrix.of_apply]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ real_inner_self_nonneg)

/-- The certificate after (4.19) stays true for a larger `K₆`. -/
theorem K6Bound.mono {α : Fin N → ℝ} {φ : Fin N → ℝ^3 → ℝ^3} {C : Matrix (Fin N) (Fin m) ℝ}
    {μ : Fin m → ℝ} {k k' : ℝ} (h : K6Bound α φ C μ k) (hk : k ≤ k') :
    K6Bound α φ C μ k' := by
  intro c
  have hD := (posSemidef_diagonal_iff.2 (ballEnergyWeight_nonneg α φ)).dotProduct_mulVec_nonneg c
  rw [star_trivial] at hD
  have e : k' • diagonal (ballEnergyWeight α φ) - ballShiftedMatrix φ +
      (ballShiftedMatrix φ * C) * diagonal (fun j ↦ (μ j)⁻¹) * (ballShiftedMatrix φ * C)ᵀ =
      (k • diagonal (ballEnergyWeight α φ) - ballShiftedMatrix φ +
        (ballShiftedMatrix φ * C) * diagonal (fun j ↦ (μ j)⁻¹) * (ballShiftedMatrix φ * C)ᵀ) +
      (k' - k) • diagonal (ballEnergyWeight α φ) := by
    rw [sub_smul]
    abel
  rw [e, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact add_nonneg (h c) (mul_nonneg (sub_nonneg.2 hk) hD)

/-- The Gram certificate of the captured modes stays true for a larger `ε₃`, when the
eigenvalues are nonnegative. -/
theorem Eps3Bound.mono {φ : Fin N → ℝ^3 → ℝ^3} {C : Matrix (Fin N) (Fin m) ℝ}
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {x x' : ℝ} (h : Eps3Bound φ C μ x) (hx : x ≤ x') :
    Eps3Bound φ C μ x' := by
  intro d
  have hD := (posSemidef_diagonal_iff.2 hμ).dotProduct_mulVec_nonneg d
  rw [star_trivial] at hD
  have e : Cᵀ * ballCompensationMatrix φ * C - (1 - x') • diagonal μ =
      (Cᵀ * ballCompensationMatrix φ * C - (1 - x) • diagonal μ) + (x' - x) • diagonal μ := by
    rw [show (1 : ℝ) - x = (1 - x') + (x' - x) by ring, add_smul]
    abel
  rw [e, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact add_nonneg (h d) (mul_nonneg (sub_nonneg.2 hx) hD)

/-- The angle certificate stays true for a larger `ε₄ ≥ 0`. -/
theorem Eps4Bound.mono {α : Fin N → ℝ} {φ : Fin N → ℝ^3 → ℝ^3} {C : Matrix (Fin N) (Fin m) ℝ}
    {μ : Fin m → ℝ} {e e' : ℝ} (h : Eps4Bound α φ C μ e) (he : 0 ≤ e) (hee : e ≤ e') :
    Eps4Bound α φ C μ e' := fun b ↦
  le_trans (h b) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hee 2)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (ballEnergyWeight_nonneg α φ k) (sq_nonneg _)))

/-- A capture estimate stays true for a larger gradient constant. -/
theorem SectorCapture.mono_grad {odd : Bool} {ψbar : Fin m → ℝ^3 → ℝ^3} {μ : Fin m → ℝ}
    {m₁ m₁' m₂ : ℝ} (h : SectorCapture odd ψbar μ m₁ m₂) (hm : m₁ ≤ m₁') :
    SectorCapture odd ψbar μ m₁' m₂ := fun ρ hρ u hdiv hsec ↦
  le_trans (h ρ hρ u hdiv hsec) (by gcongr)

/-- A capture estimate stays true for a larger mass constant. -/
theorem SectorCapture.mono_mass {odd : Bool} {ψbar : Fin m → ℝ^3 → ℝ^3} {μ : Fin m → ℝ}
    {m₁ m₂ m₂' : ℝ} (h : SectorCapture odd ψbar μ m₁ m₂) (hm : m₂ ≤ m₂') :
    SectorCapture odd ψbar μ m₁ m₂' := fun ρ hρ u hdiv hsec ↦
  le_trans (h ρ hρ u hdiv hsec) (by gcongr)

/-- `K₅ = (λ_Q + δ_Q) / (η₂ + (100/32)²) = 180008/390825`. -/
theorem k5_eq : (Frozen.k5 : ℝ) = 180008 / 390825 := by
  norm_num [Frozen.k5, Frozen.lambdaQ, Frozen.deltaQ, Frozen.eta2, Frozen.besselCut,
    Frozen.ballRadius]

/-- `η₂ = 1/200`. -/
theorem eta2_eq : (Frozen.eta2 : ℝ) = 1 / 200 := by
  norm_num [Frozen.eta2]

/-- **The capture estimate from its certificates**, for every trial family of ball modes and all
constants: with `K₆ = k ≥ 0`, `ε₄ = e` with `e² < 1`, `ε₃ = x ∈ [0, 1)`, the Gram bound `g ≥ 0`
and a bound `l ≥ 0` of the eigenvalues, the capture estimate of the sector holds on every ball
`B(0, ρ)`, `ρ ≥ 32`, with `M₁ = K₅ + k / (1 - e²)` and `M₂ = η₂ M₁ + x l g / (1 - x)`. This is
`Ball.sector_capture_of_matrices` with `p₀ = l g`, carried to the balls by
`Ball.capture_of_sectorSubmodule_capture`. -/
theorem sectorCapture_of_bounds {odd : Bool} {ψ : Fin N → sectorSubmodule 32 odd}
    {φ : Fin N → ℝ^3 → ℝ^3} {α : Fin N → ℝ} (hT : IsBallTrialFamily ψ φ α)
    (C : Matrix (Fin N) (Fin m) ℝ) (μ : Fin m → ℝ) (ψbar : Fin m → ℝ^3 → ℝ^3)
    (hψbar : ∀ j x, ψbar j x = ∑ k, C k j • φ k x) (hμ : ∀ j, 0 < μ j) {k e x g l : ℝ}
    (hk : K6Bound α φ C μ k) (he : Eps4Bound α φ C μ e) (hx : Eps3Bound φ C μ x)
    (hg : GramBound ψbar μ g) (hl : ∀ j, μ j ≤ l) (hk0 : 0 ≤ k) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (he1 : e ^ 2 < 1) (hg0 : 0 ≤ g) (hl0 : 0 ≤ l) :
    SectorCapture odd ψbar μ (180008 / 390825 + k / (1 - e ^ 2))
      (1 / 200 * (180008 / 390825 + k / (1 - e ^ 2)) + x * (l * g) / (1 - x)) := by
  have h1 : (0 : ℝ) ≤ 180008 / 390825 + k / (1 - e ^ 2) :=
    add_nonneg (by norm_num) (div_nonneg hk0 (by linarith))
  have h2 : (0 : ℝ) ≤ 1 / 200 * (180008 / 390825 + k / (1 - e ^ 2)) + x * (l * g) / (1 - x) :=
    add_nonneg (mul_nonneg (by norm_num) h1)
      (div_nonneg (mul_nonneg hx0 (mul_nonneg hl0 hg0)) (by linarith))
  intro ρ hρ u hdiv hsec
  have hcap := sector_capture_of_matrices hT C μ ψbar hψbar (K₆ := k) (ε₃ := x) (ε₄ := e)
    (g := g) (μmax := l) (p₀ := l * g) hμ hl hl0 le_rfl hk0 hx0 hx1 he1 hg0 hk hx he hg
  simp only [k5_eq, eta2_eq] at hcap
  exact capture_of_sectorSubmodule_capture hρ ψbar μ h1 h2 hcap u hdiv hsec

end Capture

/-! ### The even sector -/

register_constant hwy.even.K6 "K₆ of the even sector: a constant of the certificate (4.17) on the \
  1257 even trial modes of B(0, 32) and the 19 captured modes" upper
  mono (fun _ _ hv hvw ↦ hv.mono hvw)
  := K6Bound evenRoot evenTrialFunction evenCaptureCoefficients evenCaptureEigenvalue

register_constant hwy.even.eps3 "ε₃ of the even sector: Cᵀ A C ⪰ (1 - ε₃) Λ̃ for the 19 captured \
  modes" upper
  mono (fun _ _ hv hvw ↦ hv.mono (fun j ↦ (evenCaptureEigenvalue_pos j).le) hvw)
  := Eps3Bound evenTrialFunction evenCaptureCoefficients evenCaptureEigenvalue

register_constant hwy.even.eps4 "ε₄ of the even sector: a constant ε₄ ≥ 0 of the angle bound of \
  the 19 captured modes, in the Loewner form" upper
  mono (fun _ _ hv hvw ↦ ⟨hv.1.trans hvw, hv.2.mono hv.1 hvw⟩)
  := fun e ↦ 0 ≤ e ∧
    Eps4Bound evenRoot evenTrialFunction evenCaptureCoefficients evenCaptureEigenvalue e

register_constant hwy.even.gram "g of the even sector: a bound of the Gram matrix of the \
  functions λ̃ⱼ⁻¹ Q ψ̄ⱼ of the 19 captured modes" upper
  mono (fun _ _ hv hvw c ↦ le_trans (hv c)
    (mul_le_mul_of_nonneg_right hvw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  := GramBound evenApproximateEigenfunction evenCaptureEigenvalue

register_constant hwy.even.eigmax "the largest of the 19 even capture eigenvalues λ̃ⱼ" upper
  mono (fun _ _ hv hvw j ↦ le_trans (hv j) hvw)
  := fun l ↦ ∀ j, evenCaptureEigenvalue j ≤ l

register_constant hwy.even.M1 "M₁ of the even sector: the gradient constant of a capture \
  estimate on the even fields of every ball B(0, ρ), ρ ≥ 32, whose mass constant is below 1/4"
  upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ h ↦ ⟨h.1, h.2.mono_grad hvw⟩)
  := fun v ↦ ∃ m₂ < (1 / 4 : ℝ),
    SectorCapture false evenApproximateEigenfunction evenCaptureEigenvalue v m₂

register_constant hwy.even.M2 "M₂ of the even sector: the mass constant of a capture estimate on \
  the even fields of every ball B(0, ρ), ρ ≥ 32, whose gradient constant is below 1" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ h ↦ ⟨h.1, h.2.mono_mass hvw⟩)
  := fun v ↦ ∃ m₁ < (1 : ℝ),
    SectorCapture false evenApproximateEigenfunction evenCaptureEigenvalue m₁ v

constant_source hwy.even.K6 "Hou, Wang and Yang, (4.53): K₆ᵁ ≤ 0.46, for their eigenpairs"
constant_source hwy.even.eps3 "Hou, Wang and Yang, (4.55): ε₃ᵁ ≤ 5.3·10⁻⁵, for their eigenpairs"
constant_source hwy.even.eps4 "Hou, Wang and Yang, (4.55): ε₄ᵁ ≤ 5.3·10⁻⁵ in the norm form of \
  their Lemma 2, for their eigenpairs"
constant_source hwy.even.M1 "Hou, Wang and Yang, Section 4.5.1, Step 1: M₁ᵁ ≤ 0.9301"

/-- The even certificate after (4.19) holds with `K₆ = 1089/2500` (`EvenCaptureCertificate.k6`). -/
@[bounds hwy.even.K6] theorem even_K6_le : hwy.even.K6.holds (1089 / 2500) := fun c ↦ by
  have h := EvenCaptureCertificate.k6 c
  rwa [show ((Frozen.k6Even : ℚ) : ℝ) = 1089 / 2500 by norm_num [Frozen.k6Even]] at h

/-- The even Gram certificate holds with `ε₃ = 10⁻⁸` (`EvenCaptureCertificate.eps3`). -/
@[bounds hwy.even.eps3] theorem even_eps3_le : hwy.even.eps3.holds (1 / 100000000) := fun d ↦ by
  have h := EvenCaptureCertificate.eps3 d
  rwa [show ((Frozen.eps3 : ℚ) : ℝ) = 1 / 100000000 by norm_num [Frozen.eps3]] at h

/-- The even angle certificate holds with `ε₄ = 3/200` (`EvenCaptureCertificate.eps4`). -/
@[bounds hwy.even.eps4] theorem even_eps4_le : hwy.even.eps4.holds (3 / 200) :=
  ⟨by norm_num, fun b ↦ by
    have h := EvenCaptureCertificate.eps4 b
    rwa [show ((Frozen.eps4Even : ℚ) : ℝ) = 3 / 200 by norm_num [Frozen.eps4Even]] at h⟩

/-- The even Gram bound `g = 139/25` (`EvenCaptureCertificate.gram`). -/
@[bounds hwy.even.gram] theorem even_gram_le : hwy.even.gram.holds (139 / 25) := fun c ↦ by
  have h := EvenCaptureCertificate.gram c
  rwa [show ((Frozen.gram : ℚ) : ℝ) = 139 / 25 by norm_num [Frozen.gram]] at h

attribute [bounds hwy.even.eigmax] evenCaptureEigenvalue_le

/-- **`M₁` of the even sector from its certificates**, for all values `k`, `e`, `x`, `g`, `l` of
`K₆`, `ε₄`, `ε₃`, `g` and the largest capture eigenvalue with `k, x, g, l ≥ 0`, `x < 1`,
`e² < 1` and a mass constant `η₂ M₁ + x l g / (1 - x)` below `1/4`:
`M₁ = K₅ + k / (1 - e²)` with `K₅ = 180008/390825` (`sectorCapture_of_bounds`). -/
@[derives hwy.even.M1] theorem even_M1_le (k e x g l : ℝ) (hk : hwy.even.K6.holds k)
    (he : hwy.even.eps4.holds e) (hx : hwy.even.eps3.holds x) (hg : hwy.even.gram.holds g)
    (hl : hwy.even.eigmax.holds l) (hk0 : 0 ≤ k) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (he1 : e ^ 2 < 1) (hg0 : 0 ≤ g) (hl0 : 0 ≤ l)
    (hm : 1 / 200 * (180008 / 390825 + k / (1 - e ^ 2)) + x * (l * g) / (1 - x) < 1 / 4) :
    hwy.even.M1.holds (180008 / 390825 + k / (1 - e ^ 2)) :=
  ⟨_, hm, sectorCapture_of_bounds isBallTrialFamily_even evenCaptureCoefficients
    evenCaptureEigenvalue evenApproximateEigenfunction evenApproximateEigenfunction_eq_sum
    evenCaptureEigenvalue_pos hk he.2 hx hg hl hk0 hx0 hx1 he1 hg0 hl0⟩

/-- **`M₂` of the even sector from its certificates**, under the hypotheses of `even_M1_le` with
a gradient constant below `1` in place of the bound on the mass constant:
`M₂ = η₂ M₁ + x l g / (1 - x)`. -/
@[derives hwy.even.M2] theorem even_M2_le (k e x g l : ℝ) (hk : hwy.even.K6.holds k)
    (he : hwy.even.eps4.holds e) (hx : hwy.even.eps3.holds x) (hg : hwy.even.gram.holds g)
    (hl : hwy.even.eigmax.holds l) (hk0 : 0 ≤ k) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (he1 : e ^ 2 < 1) (hg0 : 0 ≤ g) (hl0 : 0 ≤ l)
    (hm : 180008 / 390825 + k / (1 - e ^ 2) < 1) :
    hwy.even.M2.holds (1 / 200 * (180008 / 390825 + k / (1 - e ^ 2)) + x * (l * g) / (1 - x)) :=
  ⟨_, hm, sectorCapture_of_bounds isBallTrialFamily_even evenCaptureCoefficients
    evenCaptureEigenvalue evenApproximateEigenfunction evenApproximateEigenfunction_eq_sum
    evenCaptureEigenvalue_pos hk he.2 hx hg hl hk0 hx0 hx1 he1 hg0 hl0⟩

/-! ### The odd sector -/

register_constant hwy.odd.K6 "K₆ of the odd sector: a constant of the certificate (4.17) on the \
  1260 odd trial modes of B(0, 32) and the 25 captured modes" upper
  mono (fun _ _ hv hvw ↦ hv.mono hvw)
  := K6Bound oddRoot oddTrialFunction oddCaptureCoefficients oddCaptureEigenvalue

register_constant hwy.odd.eps3 "ε₃ of the odd sector: Cᵀ A C ⪰ (1 - ε₃) Λ̃ for the 25 captured \
  modes" upper
  mono (fun _ _ hv hvw ↦ hv.mono (fun j ↦ (oddCaptureEigenvalue_pos j).le) hvw)
  := Eps3Bound oddTrialFunction oddCaptureCoefficients oddCaptureEigenvalue

register_constant hwy.odd.eps4 "ε₄ of the odd sector: a constant ε₄ ≥ 0 of the angle bound of \
  the 25 captured modes, in the Loewner form" upper
  mono (fun _ _ hv hvw ↦ ⟨hv.1.trans hvw, hv.2.mono hv.1 hvw⟩)
  := fun e ↦ 0 ≤ e ∧
    Eps4Bound oddRoot oddTrialFunction oddCaptureCoefficients oddCaptureEigenvalue e

register_constant hwy.odd.gram "g of the odd sector: a bound of the Gram matrix of the functions \
  λ̃ⱼ⁻¹ Q ψ̄ⱼ of the 25 captured modes" upper
  mono (fun _ _ hv hvw c ↦ le_trans (hv c)
    (mul_le_mul_of_nonneg_right hvw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  := GramBound oddApproximateEigenfunction oddCaptureEigenvalue

register_constant hwy.odd.eigmax "the largest of the 25 odd capture eigenvalues λ̃ⱼ" upper
  mono (fun _ _ hv hvw j ↦ le_trans (hv j) hvw)
  := fun l ↦ ∀ j, oddCaptureEigenvalue j ≤ l

register_constant hwy.odd.M1 "M₁ of the odd sector: the gradient constant of a capture estimate \
  on the odd fields of every ball B(0, ρ), ρ ≥ 32, whose mass constant is below 1/4" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ h ↦ ⟨h.1, h.2.mono_grad hvw⟩)
  := fun v ↦ ∃ m₂ < (1 / 4 : ℝ),
    SectorCapture true oddApproximateEigenfunction oddCaptureEigenvalue v m₂

register_constant hwy.odd.M2 "M₂ of the odd sector: the mass constant of a capture estimate on \
  the odd fields of every ball B(0, ρ), ρ ≥ 32, whose gradient constant is below 1" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ h ↦ ⟨h.1, h.2.mono_mass hvw⟩)
  := fun v ↦ ∃ m₁ < (1 : ℝ),
    SectorCapture true oddApproximateEigenfunction oddCaptureEigenvalue m₁ v

constant_source hwy.odd.K6 "Hou, Wang and Yang, (4.54): K₆ᵛ ≤ 0.46, for their eigenpairs"
constant_source hwy.odd.M1 "Hou, Wang and Yang, Section 4.5.2, Step 2: M₁ᵛ ≤ 0.9301"

/-- The odd certificate after (4.19) holds with `K₆ = 1113/2500` (`OddCaptureCertificate.k6`). -/
@[bounds hwy.odd.K6] theorem odd_K6_le : hwy.odd.K6.holds (1113 / 2500) := fun c ↦ by
  have h := OddCaptureCertificate.k6 c
  rwa [show ((Frozen.k6Odd : ℚ) : ℝ) = 1113 / 2500 by norm_num [Frozen.k6Odd]] at h

/-- The odd Gram certificate holds with `ε₃ = 10⁻⁸` (`OddCaptureCertificate.eps3`). -/
@[bounds hwy.odd.eps3] theorem odd_eps3_le : hwy.odd.eps3.holds (1 / 100000000) := fun d ↦ by
  have h := OddCaptureCertificate.eps3 d
  rwa [show ((Frozen.eps3 : ℚ) : ℝ) = 1 / 100000000 by norm_num [Frozen.eps3]] at h

/-- The odd angle certificate holds with `ε₄ = 29/2000` (`OddCaptureCertificate.eps4`). -/
@[bounds hwy.odd.eps4] theorem odd_eps4_le : hwy.odd.eps4.holds (29 / 2000) :=
  ⟨by norm_num, fun b ↦ by
    have h := OddCaptureCertificate.eps4 b
    rwa [show ((Frozen.eps4Odd : ℚ) : ℝ) = 29 / 2000 by norm_num [Frozen.eps4Odd]] at h⟩

/-- The odd Gram bound `g = 301/50` (`OddCaptureCertificate.gram`). -/
@[bounds hwy.odd.gram] theorem odd_gram_le : hwy.odd.gram.holds (301 / 50) := fun c ↦ by
  have h := OddCaptureCertificate.gram c
  rwa [show ((Frozen.gramOdd : ℚ) : ℝ) = 301 / 50 by norm_num [Frozen.gramOdd]] at h

attribute [bounds hwy.odd.eigmax] oddCaptureEigenvalue_le

/-- **`M₁` of the odd sector from its certificates**, as `even_M1_le` for the odd sector. -/
@[derives hwy.odd.M1] theorem odd_M1_le (k e x g l : ℝ) (hk : hwy.odd.K6.holds k)
    (he : hwy.odd.eps4.holds e) (hx : hwy.odd.eps3.holds x) (hg : hwy.odd.gram.holds g)
    (hl : hwy.odd.eigmax.holds l) (hk0 : 0 ≤ k) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (he1 : e ^ 2 < 1) (hg0 : 0 ≤ g) (hl0 : 0 ≤ l)
    (hm : 1 / 200 * (180008 / 390825 + k / (1 - e ^ 2)) + x * (l * g) / (1 - x) < 1 / 4) :
    hwy.odd.M1.holds (180008 / 390825 + k / (1 - e ^ 2)) :=
  ⟨_, hm, sectorCapture_of_bounds isBallTrialFamily_odd oddCaptureCoefficients
    oddCaptureEigenvalue oddApproximateEigenfunction oddApproximateEigenfunction_eq_sum
    oddCaptureEigenvalue_pos hk he.2 hx hg hl hk0 hx0 hx1 he1 hg0 hl0⟩

/-- **`M₂` of the odd sector from its certificates**, as `even_M2_le` for the odd sector. -/
@[derives hwy.odd.M2] theorem odd_M2_le (k e x g l : ℝ) (hk : hwy.odd.K6.holds k)
    (he : hwy.odd.eps4.holds e) (hx : hwy.odd.eps3.holds x) (hg : hwy.odd.gram.holds g)
    (hl : hwy.odd.eigmax.holds l) (hk0 : 0 ≤ k) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (he1 : e ^ 2 < 1) (hg0 : 0 ≤ g) (hl0 : 0 ≤ l)
    (hm : 180008 / 390825 + k / (1 - e ^ 2) < 1) :
    hwy.odd.M2.holds (1 / 200 * (180008 / 390825 + k / (1 - e ^ 2)) + x * (l * g) / (1 - x)) :=
  ⟨_, hm, sectorCapture_of_bounds isBallTrialFamily_odd oddCaptureCoefficients
    oddCaptureEigenvalue oddApproximateEigenfunction oddApproximateEigenfunction_eq_sum
    oddCaptureEigenvalue_pos hk he.2 hx hg hl hk0 hx0 hx1 he1 hg0 hl0⟩

/-! ## The nineteen even finite-rank fields -/

register_constant hwy.fields.A "A: (∑ⱼ Aⱼ²)^(1/2) for pointwise bounds Aⱼ of the gradients of \
  the nineteen even finite-rank fields φⱼ off the origin" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ h ↦ ⟨h.1, h.2.trans hvw⟩)
  := fun v ↦ ∃ a : Fin 19 → ℝ, (∀ j x, x ≠ 0 →
      ‖fderiv ℝ (frozenEvenFields j).cartesianVelocity x‖ ≤ a j) ∧ √(∑ j, a j ^ 2) ≤ v

register_constant hwy.fields.I "I: the interaction (∑ᵢ ∑ⱼ ‖∇φⱼ · φᵢ‖²)^(1/2) of the nineteen \
  even finite-rank fields, in L²" upper
  := √(∑ i, ∑ j, ∫ x, ‖fderiv ℝ (frozenEvenFields j).cartesianVelocity x
    ((frozenEvenFields i).cartesianVelocity x)‖ ^ 2)

register_constant hwy.fields.Gr "G_r: the Gram bound of the residuals rⱼ of the nineteen even \
  fields, ∫ |∑ⱼ cⱼ rⱼ|² ≤ G_r ∑ⱼ cⱼ²" upper
  mono (fun _ _ hv hvw c ↦ le_trans (hv c)
    (mul_le_mul_of_nonneg_right hvw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  := fun v ↦ ∀ c : Fin 19 → ℝ,
    ∫ x, ‖∑ j, c j • evenFieldResidual frozenEvenFields j x‖ ^ 2 ≤ v * ∑ j, c j ^ 2

register_constant hwy.fields.K7 "K₇ = (g G_r)^(1/2): the constant of the residual term of the \
  corrected profile form, |∑ⱼ ⟨u, qⱼ⟩ ⟨rⱼ, u⟩| ≤ K₇ ‖u‖²" upper

register_constant hwy.fields.M3 "M₃ = √g A + g I: the constant of the nonlinear term of the fixed \
  point of the correction" upper

register_constant hwy.fields.GU "G^U: the L² norm of the finite-rank map g ↦ ∑ⱼ ⟨qⱼ, g⟩ φⱼ of the \
  nineteen even fields" upper
  mono (fun _ _ hv hvw g ↦ le_trans (hv g) (mul_le_mul_of_nonneg_right hvw (norm_nonneg g)))
  := fun v ↦ ∀ g : M, ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
    (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j))‖ ≤ v * ‖g‖

register_constant hwy.fields.Gsup "G^U_∞: the pointwise norm of the finite-rank map of the \
  nineteen even fields, almost everywhere" upper
  mono (fun _ _ hv hvw g ↦ (hv g).mono fun _ hx ↦
    le_trans hx (mul_le_mul_of_nonneg_right hvw (norm_nonneg g)))
  := fun v ↦ ∀ g : M, ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j,
    ⟪evenCaptureCoordinates j, g⟫ • (frozenEvenFields j).velocityH1
      (frozenEvenFields_scale_pos j)) x‖ ≤ v * ‖g‖

register_constant hwy.fields.Ggrad "G^U_∇: the pointwise norm of the gradient of the finite-rank \
  map of the nineteen even fields, almost everywhere, in the Frobenius norm" upper
  mono (fun _ _ hv hvw g ↦ (hv g).mono fun _ hx ↦
    le_trans hx (mul_le_mul_of_nonneg_right hvw (norm_nonneg g)))
  := fun v ↦ ∀ g : M, ∀ᵐ x ∂volume, gradientNorm (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
    (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) x ≤ v * ‖g‖

constant_source hwy.fields.A "Hou, Wang and Yang, (4.59): 1.33, for their fields"
constant_source hwy.fields.I "Hou, Wang and Yang, (4.58): 0.12, for their fields"
constant_source hwy.fields.K7 "Hou, Wang and Yang, (4.56): K₇ᵁ ≤ 0.0012, another quantity"
constant_source hwy.fields.M3 "Hou, Wang and Yang, Section 4.5.1, Step 2: M₃ᵁ ≤ 0.22, with the \
  Frobenius norm of G_{Q²} in place of g"

/-- The operator bound `A = 51/200` of the even fields (`EvenOp.even_operator_frozenEvenFields`). -/
@[bounds hwy.fields.A] theorem fields_A_le : hwy.fields.A.holds (51 / 200) := by
  obtain ⟨a, ha, hs⟩ := EvenOp.even_operator_frozenEvenFields
  refine ⟨a, ha, (Real.sqrt_le_left (by norm_num)).2 ?_⟩
  rwa [show ((Frozen.operatorNorm : ℚ) : ℝ) = 51 / 200 by norm_num [Frozen.operatorNorm]] at hs

/-- The interaction bound `I = 693/1000` of the even fields
(`EvenInteraction.even_interaction_frozenEvenFields`). -/
@[bounds hwy.fields.I] theorem fields_I_le : hwy.fields.I.holds (693 / 1000) := by
  have h := EvenInteraction.even_interaction_frozenEvenFields
  rw [show ((Frozen.interactionNorm : ℚ) : ℝ) = 693 / 1000 by
    norm_num [Frozen.interactionNorm]] at h
  exact (Real.sqrt_le_left (by norm_num)).2 h

/-- The Gram bound of the residuals of the even fields, `K₇² / g = 1/347500`
(`Ball.evenTab_residual_gram`). -/
@[bounds hwy.fields.Gr] theorem fields_Gr_le : hwy.fields.Gr.holds (1 / 347500) := fun c ↦ by
  have h := Ball.evenTab_residual_gram c
  rwa [show ((residualGramBound : ℚ) : ℝ) = 1 / 347500 by
    norm_num [residualGramBound, Frozen.k7, Frozen.gram]] at h

/-- The map norm `G^U = 447/100` (`EvenMass.frozenEvenFields_norm_massCLM_le`). -/
@[bounds hwy.fields.GU] theorem fields_GU_le : hwy.fields.GU.holds (447 / 100) := fun g ↦ by
  have h := EvenMass.frozenEvenFields_norm_massCLM_le g
  rwa [show ((Frozen.mapNorm : ℚ) : ℝ) = 447 / 100 by norm_num [Frozen.mapNorm]] at h

/-- The pointwise map norm `G^U_∞ = 159/1000`
(`EvenSup.frozenEvenFields_norm_representative_le`). -/
@[bounds hwy.fields.Gsup] theorem fields_Gsup_le : hwy.fields.Gsup.holds (159 / 1000) :=
  fun g ↦ by
    have h := EvenSup.frozenEvenFields_norm_representative_le g
    rwa [show ((Frozen.pointwiseMapNorm : ℚ) : ℝ) = 159 / 1000 by
      norm_num [Frozen.pointwiseMapNorm]] at h

/-- The pointwise gradient map norm `G^U_∇ = 311/1000`
(`EvenGrad.frozenEvenFields_gradientNorm_le`). -/
@[bounds hwy.fields.Ggrad] theorem fields_Ggrad_le : hwy.fields.Ggrad.holds (311 / 1000) :=
  fun g ↦ by
    have h := EvenGrad.frozenEvenFields_gradientNorm_le g
    rwa [show ((Frozen.gradientMapNorm : ℚ) : ℝ) = 311 / 1000 by
      norm_num [Frozen.gradientMapNorm]] at h

/-! ## The exact profile -/

register_constant hwy.a "a: the mass coefficient of the coercivity \
  a ‖u‖² + (103/1000) ‖∇u‖² ≤ ⟨L u, u⟩ of the corrected profile form on the even sector of every \
  ball B(0, ρ), ρ ≥ 32" lower
  mono (fun _ _ hv hwv ρ hρ u hu ↦ le_trans (by gcongr) (hv ρ hρ u hu))
  := fun v ↦ ∀ ρ : ℝ, 32 ≤ ρ → ∀ u : Vb ρ, u ∈ Nonuniqueness.evenSector ρ →
    v * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      103 / 1000 * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      profileForm frozenEvenFields frozenEvenFields_scale_pos ρ u u

register_constant hwy.b "b: the gradient coefficient of the coercivity \
  (4251/100000) ‖u‖² + b ‖∇u‖² ≤ ⟨L u, u⟩ of the corrected profile form on the even sector of \
  every ball B(0, ρ), ρ ≥ 32" lower
  mono (fun _ _ hv hwv ρ hρ u hu ↦ le_trans (by gcongr) (hv ρ hρ u hu))
  := fun v ↦ ∀ ρ : ℝ, 32 ≤ ρ → ∀ u : Vb ρ, u ∈ Nonuniqueness.evenSector ρ →
    4251 / 100000 * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      v * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      profileForm frozenEvenFields frozenEvenFields_scale_pos ρ u u

register_constant hwy.r0 "r₀: the L² norm of the part U₁ of the exact correction \
  Ũ - Ū = U₁ + U₂ of Theorem 2" upper := ‖Stationary.massCLM exactCorrectionCore‖

register_constant hwy.r1 "r₁: the L² norm of the gradient of the part U₁ of the exact \
  correction" upper := ‖Stationary.gradientCLM exactCorrectionCore‖

register_constant hwy.U2.L2 "the L² norm of the finite-rank part U₂ of the exact correction" upper
  := ‖Stationary.massCLM exactCorrectionFiniteRank‖

register_constant hwy.U2.sup "a bound of |U₂| almost everywhere, for the finite-rank part U₂ of \
  the exact correction" upper
  mono (fun _ _ hv hvw ↦ hv.mono fun _ hx ↦ le_trans hx hvw)
  := fun v ↦ ∀ᵐ x ∂volume, ‖Stationary.representative exactCorrectionFiniteRank x‖ ≤ v

register_constant hwy.U2.grad "a bound of |∇U₂| almost everywhere, in the Frobenius norm, for the \
  finite-rank part U₂ of the exact correction" upper
  mono (fun _ _ hv hvw ↦ hv.mono fun _ hx ↦ le_trans hx hvw)
  := fun v ↦ ∀ᵐ x ∂volume, gradientNorm exactCorrectionFiniteRank x ≤ v

constant_source hwy.r0 "Hou, Wang and Yang, Section 4.5.1, Step 3: x₀ᵁ ≤ 1.44·10⁻⁵, for the \
  published candidate"
constant_source hwy.r1 "Hou, Wang and Yang, Section 4.5.1, Step 3: x₁ᵁ ≤ 6.2·10⁻⁶, for the \
  published candidate"
constant_source hwy.U2.L2 "Hou, Wang and Yang, (4.29) and Section 4.5.1: y₀ᵁ ≤ 1.3·10⁻⁷, for \
  the published candidate and their fields"
constant_source hwy.U2.grad "Hou, Wang and Yang, (4.30) and Section 4.5.1: y₁ᵁ ≤ 4.8·10⁻⁷, for \
  the published candidate and their fields"

/-- The coercivity of the corrected profile form with `a = 4251/100000` and `b = 103/1000`
(`profileForm_coercive` for the frozen even fields). -/
theorem coercive (ρ : ℝ) (hρ : 32 ≤ ρ) (u : Vb ρ) (hu : u ∈ Nonuniqueness.evenSector ρ) :
    4251 / 100000 * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      103 / 1000 * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      profileForm frozenEvenFields frozenEvenFields_scale_pos ρ u u := by
  have h := profileForm_coercive frozenEvenFields frozenEvenFields_scale_pos profileCertificates
    hρ u hu
  rwa [show ((Frozen.massCoercivity : ℚ) : ℝ) = 4251 / 100000 by norm_num [Frozen.massCoercivity],
    show ((Frozen.gradientCoercivity : ℚ) : ℝ) = 103 / 1000 by
      norm_num [Frozen.gradientCoercivity]] at h

/-- The mass coefficient `a = 4251/100000` (`coercive`). -/
@[bounds hwy.a] theorem a_ge : hwy.a.holds (4251 / 100000) := coercive

/-- The gradient coefficient `b = 103/1000` (`coercive`). -/
@[bounds hwy.b] theorem b_ge : hwy.b.holds (103 / 1000) := coercive

/-- The radius `r₀ = 83/2500000` of Proposition 1 (`exactProfile_spec`). -/
@[bounds hwy.r0] theorem r0_le : ‖Stationary.massCLM exactCorrectionCore‖ ≤ 83 / 2500000 := by
  have h := exactProfile_spec.2.1
  rwa [show ((Frozen.r0 : ℚ) : ℝ) = 83 / 2500000 by norm_num [Frozen.r0]] at h

/-- The radius `r₁ = 107/10000000` of Proposition 1 (`exactProfile_spec`). -/
@[bounds hwy.r1] theorem r1_le :
    ‖Stationary.gradientCLM exactCorrectionCore‖ ≤ 107 / 10000000 := by
  have h := exactProfile_spec.2.2.1
  rwa [show ((Frozen.r1 : ℚ) : ℝ) = 107 / 10000000 by norm_num [Frozen.r1]] at h

/-- `‖U₂‖_{L²} ≤ G^U r₀ = 37101/250000000` (`exactProfile_sub_bounds`). -/
@[bounds hwy.U2.L2] theorem U2_L2_le :
    ‖Stationary.massCLM exactCorrectionFiniteRank‖ ≤ 37101 / 250000000 := by
  have h := exactProfile_sub_bounds.1
  rwa [show ((Frozen.mapNorm : ℚ) : ℝ) * ((Frozen.r0 : ℚ) : ℝ) = 37101 / 250000000 by
    norm_num [Frozen.mapNorm, Frozen.r0]] at h

/-- `|U₂| ≤ G^U_∞ r₀ = 13197/2500000000` almost everywhere (`exactProfile_sub_bounds`). -/
@[bounds hwy.U2.sup] theorem U2_sup_le : hwy.U2.sup.holds (13197 / 2500000000) := by
  have h := exactProfile_sub_bounds.2.1
  rwa [show ((Frozen.pointwiseMapNorm : ℚ) : ℝ) * ((Frozen.r0 : ℚ) : ℝ) = 13197 / 2500000000 by
    norm_num [Frozen.pointwiseMapNorm, Frozen.r0]] at h

/-- `|∇U₂| ≤ G^U_∇ r₀ = 25813/2500000000` almost everywhere (`exactProfile_sub_bounds`). -/
@[bounds hwy.U2.grad] theorem U2_grad_le : hwy.U2.grad.holds (25813 / 2500000000) := by
  have h := exactProfile_sub_bounds.2.2
  rwa [show ((Frozen.gradientMapNorm : ℚ) : ℝ) * ((Frozen.r0 : ℚ) : ℝ) = 25813 / 2500000000 by
    norm_num [Frozen.gradientMapNorm, Frozen.r0]] at h

/-! ## The unstable eigenvalue -/

register_constant hwy.odd.capture "1 - θ: the capture coercivity \
  (1 - θ) ‖h‖² ≤ ⟨L h, h⟩ + |ℓ h|² of the weak linearization at Ū on the odd energy space \
  ‖∇h‖² + c ‖h‖², c = 493/1000, with the 25 odd capture coordinates ℓ" lower
  mono (fun _ _ hv hwv k ↦ le_trans (mul_le_mul_of_nonneg_right hwv (sq_nonneg _)) (hv k))
  := fun v ↦ ∀ k : oddTests.weightedGraphDomain energyWeight_pos,
    v * ‖(k : oddTests.weighted Frozen.energyWeight)‖ ^ 2 ≤
      oddTests.weightedLinearization energyWeight_pos frozenLinfty k k +
        ‖oddCoordinates oddTests energyWeight_pos k‖ ^ 2

register_constant hwy.det.eps "ε: the norm of the perturbation C of the weak linearization by the \
  exact correction, |C(h, w)| ≤ ε ‖h‖ ‖w‖ in the energy norm ‖∇h‖² + c ‖h‖², c = 493/1000, on \
  every dilation test space" upper
  mono (fun _ _ hv hvw T h w ↦ le_trans (hv T h w) (by gcongr))
  := fun ε ↦ ∀ (T : DilationTestSpace 3) (h w : T.weighted Frozen.energyWeight),
    |exactPerturbation T h w| ≤ ε * ‖h‖ * ‖w‖

register_constant hwy.det.tG "t_G: the amplification ‖h + Φ ℓ h‖ ≤ t_G ‖h‖ of the 25 frozen odd \
  fields of the determinant route" upper
  mono (fun _ _ hv hvw h ↦ le_trans (hv h) (mul_le_mul_of_nonneg_right hvw (norm_nonneg h)))
  := fun t ↦ ∀ h : oddTests.weighted Frozen.energyWeight,
    ‖h + reconstruction (determinantField frozenOddFields
      (EigenvalueCertificates.scale_eq (σ := oddDualWeight)) oddDualWeight)
      (oddCoordinates oddTests energyWeight_pos h)‖ ≤ t * ‖h‖

register_constant hwy.det.delta "δ: the residual ‖L Φ ℓ h - ℓ†ℓ h‖ ≤ δ ‖h‖ of the 25 frozen odd \
  fields of the determinant route, in the form of their L² representers" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ hp h x ↦ le_trans (hp h x) (by gcongr))
  := fun δ ↦ ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
    |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
        (massField (determinantResidual frozenOddFields oddDualWeight p j)
          (memLp_determinantResidual frozenOddFields
            (EigenvalueCertificates.scale_eq (σ := oddDualWeight)) oddDualWeight p j) -
          massField (oddDualField j) (memLp_oddDualField j)),
      oddTests.weightedMass energyWeight_pos x⟫| ≤ δ * ‖h‖ * ‖x‖

/-- An unstable mode of the exact profile at the rate `μ`: a nonzero divergence-free odd
axisymmetric `v ∈ H¹(ℝ³)³` with `L_Ũ v = μ v` in the weak sense. -/
def UnstableMode (μ : ℝ) : Prop :=
  ∃ v : H, v ≠ 0 ∧ Stationary.divergenceCLM v = 0 ∧
    Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
    Nonuniqueness.WeakEigenEquation exactProfile μ v

register_constant hwy.mu.low "a number below an unstable eigenvalue μ of the linearization at the \
  exact profile, with an odd axisymmetric eigenfunction" lower
  mono (fun _ _ hv hwv ↦ hv.imp fun _ h ↦ ⟨lt_of_le_of_lt hwv h.1, h.2⟩)
  := fun v ↦ ∃ μ, v < μ ∧ UnstableMode μ

register_constant hwy.mu.high "a number above an unstable eigenvalue μ > 0 of the linearization \
  at the exact profile, with an odd axisymmetric eigenfunction" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ h ↦ ⟨h.1, lt_of_lt_of_le h.2.1 hvw, h.2.2⟩)
  := fun v ↦ ∃ μ, 0 < μ ∧ μ < v ∧ UnstableMode μ

-- In float64 the crude bound of the 25 odd solves is about 1069.5, and their residual is below
-- 6·10⁻⁴; the web has only the proved values.
constant_source hwy.mu.low "Hou, Wang and Yang, (4.48) and Section 4.5.2: λ̄ ≈ -0.11314 and \
  |λ| ≤ 0.0045 for their own exact profile, near another candidate"
constant_source hwy.mu.high "Hou, Wang and Yang, (4.48) and Section 4.5.2, for their own exact \
  profile"

/-- The odd capture coercivity with `1 - θ = 5448501589/57887826525`
(`Eigenvalue.capture_weightedGraphDomain`). -/
@[bounds hwy.odd.capture] theorem odd_capture_ge :
    hwy.odd.capture.holds (5448501589 / 57887826525) := fun k ↦ by
  have h := capture_weightedGraphDomain oddTests inferInstance frozen_fluid_compensation
    (fun _ hψ ↦ oddTests_mem hψ) k
  rwa [oddCapture_eq] at h

/-- The perturbation bound `ε = 93/2500000` that the determinant route of the main theorem uses
(`Eigenvalue.abs_exactPerturbation_le`). -/
@[bounds hwy.det.eps] theorem det_eps_le : hwy.det.eps.holds (93 / 2500000) := fun T h w ↦ by
  have := abs_exactPerturbation_le T exists_isExactCorrectionSplit h w
  rwa [show ((Frozen.epsDet : ℚ) : ℝ) = 93 / 2500000 by norm_num [Frozen.epsDet]] at this

/-- The perturbation bound `ε' = 463/20000000` that the bracket of the eigenvalue uses
(`Eigenvalue.abs_exactPerturbation_le_sharp`). -/
@[bounds hwy.det.eps] theorem det_eps_le_sharp : hwy.det.eps.holds (463 / 20000000) :=
  fun T h w ↦ by
    have := abs_exactPerturbation_le_sharp T exists_isExactCorrectionSplit h w
    rwa [show ((epsSharp : ℚ) : ℝ) = 463 / 20000000 by norm_num [epsSharp]] at this

/-- The perturbation bound at its budget `(3/5) 26·10⁻⁶ + (143/100) G^U_∞ r₀ =
5787171/250000000000` (`Eigenvalue.abs_exactPerturbation_le_of_budget`). -/
@[bounds hwy.det.eps] theorem det_eps_le_budget : hwy.det.eps.holds (5787171 / 250000000000) :=
  fun T h w ↦ abs_exactPerturbation_le_of_budget T exists_isExactCorrectionSplit
    (by norm_num [Frozen.pointwiseMapNorm, Frozen.r0]) h w

/-- The amplification bound `t_G = 1200` of the frozen odd fields
(`EigenvalueCertificates.amplification` of `Eigenvalue.frozenEigenvalueCertificates`). -/
@[bounds hwy.det.tG] theorem det_tG_le : hwy.det.tG.holds 1200 := fun h ↦ by
  have := EigenvalueCertificates.amplification (B := frozenOddFields) (σ := oddDualWeight) h
  rwa [show ((Frozen.tGMax : ℚ) : ℝ) = 1200 by norm_num [Frozen.tGMax]] at this

/-- The residual bound `δ = 1/100` of the frozen odd fields (`EigenvalueCertificates.residual`
of `Eigenvalue.frozenEigenvalueCertificates`). -/
@[bounds hwy.det.delta] theorem det_delta_le : hwy.det.delta.holds (1 / 100) := by
  obtain ⟨p, hp⟩ := EigenvalueCertificates.residual (B := frozenOddFields) (σ := oddDualWeight)
  refine ⟨p, fun h x ↦ ?_⟩
  have := hp h x
  rwa [show ((Frozen.detResidualMax : ℚ) : ℝ) = 1 / 100 by
    norm_num [Frozen.detResidualMax]] at this

/-- An unstable eigenvalue above `21/200` (`Eigenvalue.exists_unstable_eigen_mem_Ioo`). -/
@[bounds hwy.mu.low] theorem mu_low_ge : hwy.mu.low.holds (21 / 200) := by
  obtain ⟨μ, hμ, hv⟩ := exists_unstable_eigen_mem_Ioo
  exact ⟨μ, hμ.1, hv⟩

/-- An unstable eigenvalue above `0`, from the determinant route of the main theorem
(`exists_unstable_eigen_of_certificates`). -/
@[bounds hwy.mu.low] theorem mu_low_pos : hwy.mu.low.holds 0 := by
  obtain ⟨μ, hμ, hv⟩ := exists_unstable_eigen_of_certificates frozenOddFields oddDualWeight
  exact ⟨μ, hμ, hv⟩

/-- An unstable eigenvalue below `3/25` (`Eigenvalue.exists_unstable_eigen_mem_Ioo`). -/
@[bounds hwy.mu.high] theorem mu_high_le : hwy.mu.high.holds (3 / 25) := by
  obtain ⟨μ, hμ, hv⟩ := exists_unstable_eigen_mem_Ioo
  exact ⟨μ, (by norm_num : (0 : ℝ) < 21 / 200).trans hμ.1, hμ.2, hv⟩

/-! ### The bracket of the eigenvalue -/

register_constant hwy.bracket.ta "t_a: the amplification of the 25 odd fields solved at the shift \
  a = 21/200" upper
  mono (fun _ _ hv hvw h ↦ le_trans (hv h) (mul_le_mul_of_nonneg_right hvw (norm_nonneg h)))
  := fun t ↦ ∀ h : oddTests.weighted Frozen.energyWeight,
    ‖h + reconstruction (determinantField Shifted.Lower.family.frozenField
      Shifted.Lower.family.frozenField_scale_eq fun j ↦ 4 * oddDualWeight j)
      (oddCoordinates oddTests energyWeight_pos h)‖ ≤ t * ‖h‖

register_constant hwy.bracket.tb "t_b: the amplification of the 25 odd fields solved at the shift \
  b = 3/25" upper
  mono (fun _ _ hv hvw h ↦ le_trans (hv h) (mul_le_mul_of_nonneg_right hvw (norm_nonneg h)))
  := fun t ↦ ∀ h : oddTests.weighted Frozen.energyWeight,
    ‖h + reconstruction (determinantField Shifted.Upper.family.frozenField
      Shifted.Upper.family.frozenField_scale_eq fun j ↦ 4 * oddDualWeight j)
      (oddCoordinates oddTests energyWeight_pos h)‖ ≤ t * ‖h‖

register_constant hwy.bracket.da "δ_a: the residual of the 25 odd fields solved at the shift \
  a = 21/200, in the form of their L² representers" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ hp h x ↦ le_trans (hp h x) (by gcongr))
  := fun δ ↦ ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
    |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
        (massField (shiftedResidual Shifted.Lower.family.frozenField Shifted.shiftedWeight
            (21 / 200) p j)
          (memLp_shiftedResidual Shifted.Lower.family.frozenField
            Shifted.Lower.family.frozenField_scale_eq Shifted.shiftedWeight (21 / 200) p j) -
          massField (oddDualField j) (memLp_oddDualField j)),
      oddTests.weightedMass energyWeight_pos x⟫| ≤ δ * ‖h‖ * ‖x‖

register_constant hwy.bracket.db "δ_b: the residual of the 25 odd fields solved at the shift \
  b = 3/25, in the form of their L² representers" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ hp h x ↦ le_trans (hp h x) (by gcongr))
  := fun δ ↦ ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
    |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
        (massField (shiftedResidual Shifted.Upper.family.frozenField Shifted.shiftedWeight
            (3 / 25) p j)
          (memLp_shiftedResidual Shifted.Upper.family.frozenField
            Shifted.Upper.family.frozenField_scale_eq Shifted.shiftedWeight (3 / 25) p j) -
          massField (oddDualField j) (memLp_oddDualField j)),
      oddTests.weightedMass energyWeight_pos x⟫| ≤ δ * ‖h‖ * ‖x‖

-- In float64 the crude amplifications at a and b are about 3170.7 and 3278.6; the web has only the
-- proved values.

attribute [bounds hwy.bracket.ta] Shifted.Lower.amplification
attribute [bounds hwy.bracket.tb] Shifted.Upper.amplification

/-- The residual `δ_a = 27/2000` at the lower shift (`Shifted.Lower.residual_le`). -/
@[bounds hwy.bracket.da] theorem bracket_da_le : hwy.bracket.da.holds (27 / 2000) := by
  obtain ⟨p, hp⟩ := Shifted.Lower.residual_le
  refine ⟨p, fun h x ↦ ?_⟩
  have := hp h x
  rwa [show ((Shifted.Lower.resDelta : ℚ) : ℝ) = 27 / 2000 by
    norm_num [Shifted.Lower.resDelta]] at this

/-- The residual `δ_b = 169/12500` at the upper shift (`Shifted.Upper.residual_le`). -/
@[bounds hwy.bracket.db] theorem bracket_db_le : hwy.bracket.db.holds (169 / 12500) := by
  obtain ⟨p, hp⟩ := Shifted.Upper.residual_le
  refine ⟨p, fun h x ↦ ?_⟩
  have := hp h x
  rwa [show ((Shifted.Upper.resDelta : ℚ) : ℝ) = 169 / 12500 by
    norm_num [Shifted.Upper.resDelta]] at this

register_condition hwy.bracket.lower "the margin 1 - θ - δ_a - ε' t_a > 0 of the bracket of the \
  unstable eigenvalue at the shift a = 21/200, with ε' = 463/20000000"
  := ∃ μ ∈ Set.Ioo (21 / 200 : ℝ) (3 / 25), UnstableMode μ

register_condition hwy.bracket.upper "the margin 1 - θ - δ_b - ε' t_b > 0 of the bracket of the \
  unstable eigenvalue at the shift b = 3/25, with ε' = 463/20000000"
  := ∃ μ ∈ Set.Ioo (21 / 200 : ℝ) (3 / 25), UnstableMode μ

/-- **The bracket of the eigenvalue from its margins**, for all values of the amplifications and
the residuals of the two shifted families: if `δ_a + ε' t_a` and `δ_b + ε' t_b` stay below
`1 - θ = 5448501589/57887826525`, with `ε' = 463/20000000`, an unstable eigenvalue of the exact
profile lies in `(21/200, 3/25)`. This is `Eigenvalue.exists_unstable_eigen_mem_Ioo_of_fields`
for the frozen fields of the two families; the margin at the lower shift is the last
hypothesis. -/
@[closes hwy.bracket.lower] theorem bracket_lower (ta da tb db : ℝ)
    (hta : hwy.bracket.ta.holds ta) (hda : hwy.bracket.da.holds da)
    (htb : hwy.bracket.tb.holds tb) (hdb : hwy.bracket.db.holds db)
    (hda0 : 0 ≤ da) (hdb0 : 0 ≤ db)
    (hb : db + 463 / 20000000 * tb < 5448501589 / 57887826525)
    (ha : da + 463 / 20000000 * ta < 5448501589 / 57887826525) :
    ∃ μ ∈ Set.Ioo (21 / 200 : ℝ) (3 / 25), UnstableMode μ := by
  have hε : ((epsSharp : ℚ) : ℝ) = 463 / 20000000 := by norm_num [epsSharp]
  exact exists_unstable_eigen_mem_Ioo_of_fields (by norm_num) (by norm_num)
    Shifted.Lower.family.frozenField Shifted.Lower.family.frozenField_scale_eq
    (fun j ↦ 4 * oddDualWeight j)
    Shifted.Upper.family.frozenField Shifted.Upper.family.frozenField_scale_eq
    (fun j ↦ 4 * oddDualWeight j) hda0 hdb0 hta htb hda hdb
    (by rw [oddCapture_eq, hε]; linarith) (by rw [oddCapture_eq, hε]; linarith)
    (mul_neg_of_neg_of_pos Shifted.Lower.det_neg Shifted.Upper.det_pos)

/-- The bracket of the eigenvalue read at the upper shift `b = 3/25`: `bracket_lower` with the
margin at `b` last. -/
@[closes hwy.bracket.upper] theorem bracket_upper (ta da tb db : ℝ)
    (hta : hwy.bracket.ta.holds ta) (hda : hwy.bracket.da.holds da)
    (htb : hwy.bracket.tb.holds tb) (hdb : hwy.bracket.db.holds db)
    (hda0 : 0 ≤ da) (hdb0 : 0 ≤ db)
    (ha : da + 463 / 20000000 * ta < 5448501589 / 57887826525)
    (hb : db + 463 / 20000000 * tb < 5448501589 / 57887826525) :
    ∃ μ ∈ Set.Ioo (21 / 200 : ℝ) (3 / 25), UnstableMode μ :=
  bracket_lower ta da tb db hta hda htb hdb hda0 hdb0 hb ha

/-! ## The relations of the frozen route

These relations are proved in the level only at the frozen rationals, by the theorem that each
citation names; they are recorded as printed relations and never certified. -/

printed_derivation hwy.even.M1 "Hou, Wang and Yang, Section 4.5.1, Step 1: M₁ = K₅ + K₆/(1 - ε₄)²; \
  in Lean K₅ = (λ_Q + δ_Q)/(η₂ + (100/32)²) (Frozen.k5) and the factor 1/(1 - ε₄²) of \
  Ball.sector_capture_of_matrices"
  (q : hwy.Qmax) (d : hwy.Qmin) (k : hwy.even.K6) (e : hwy.even.eps4) :=
  (q + d) / (1 / 200 + (100 / 32) ^ 2) + k / (1 - e ^ 2)

printed_derivation hwy.odd.M1 "Hou, Wang and Yang, Section 4.5.2, Step 2, as for the even sector"
  (q : hwy.Qmax) (d : hwy.Qmin) (k : hwy.odd.K6) (e : hwy.odd.eps4) :=
  (q + d) / (1 / 200 + (100 / 32) ^ 2) + k / (1 - e ^ 2)

printed_derivation hwy.even.M2 "Frozen.m2Even: M₂ = η₂ M₁ + ε₃ p₀/(1 - ε₃) with p₀ ≥ λ̃_max g; \
  Hou, Wang and Yang, Section 4.5.1, Step 1, add ε₃ ‖λ_max(Q)‖ + K₇ instead"
  (m : hwy.even.M1) (x : hwy.even.eps3) (l : hwy.even.eigmax) (g : hwy.even.gram) :=
  1 / 200 * m + x * (l * g) / (1 - x)

printed_derivation hwy.odd.M2 "Frozen.m2Odd: M₂ = η₂ M₁ + ε₃ p₀/(1 - ε₃) with p₀ ≥ λ̃_max g"
  (m : hwy.odd.M1) (x : hwy.odd.eps3) (l : hwy.odd.eigmax) (g : hwy.odd.gram) :=
  1 / 200 * m + x * (l * g) / (1 - x)

printed_derivation hwy.fields.K7 "Correction.residualGramBound: the Gram bound of the residuals is \
  K₇²/g" (g : hwy.even.gram) (r : hwy.fields.Gr) := √(g * r)

printed_derivation hwy.fields.M3 "Frozen.m3 and the budget of \
  exists_solenoidal_transport_correction_of_finiteRank_on; Hou, Wang and Yang, (4.28)"
  (g : hwy.even.gram) (A : hwy.fields.A) (I : hwy.fields.I) := √g * A + g * I

printed_derivation hwy.a "Frozen.massCoercivity_le: a ≤ 1/4 - η₁ - M₂ - K₇; Hou, Wang and Yang, \
  (4.20) and Section 4.5.1" (η : hwy.compensation) (m : hwy.even.M2) (k : hwy.fields.K7) :=
  1 / 4 - η - m - k

printed_derivation hwy.b "Frozen.gradientCoercivity_le: b ≤ 1 - M₁; Hou, Wang and Yang, (4.20)"
  (m : hwy.even.M1) := 1 - m

printed_derivation hwy.r0 "the smaller root of ε_U + M₃ r² = a r; Hou, Wang and Yang, Section \
  4.5.1, Step 3 (x₀ᵁ); the Lean proof fixes r₀ = 83/2500000 and checks Frozen.budget"
  (e : hwy.residual) (m : hwy.fields.M3) (a : hwy.a) := 2 * e / (a + √(a ^ 2 - 4 * m * e))

printed_derivation hwy.r1 "the least r₁ with a r₀² ≤ 4 b r₁² (Frozen.gradient_budget); Hou, \
  Wang and Yang, Section 4.5.1, Step 3 (x₁ᵁ)" (r : hwy.r0) (a : hwy.a) (b : hwy.b) :=
  r / 2 * √(a / b)

printed_derivation hwy.U2.L2 "IsExactCorrectionSplit: U₂ = G U₁ in \
  exists_isExactCorrectionSplit_of_ball, with the map norm G^U; Hou, Wang and Yang, (4.29)"
  (G : hwy.fields.GU) (r : hwy.r0) := G * r

printed_derivation hwy.U2.sup "IsExactCorrectionSplit: U₂ = G U₁ with the map norm G^U_∞"
  (G : hwy.fields.Gsup) (r : hwy.r0) := G * r

printed_derivation hwy.U2.grad "IsExactCorrectionSplit: U₂ = G U₁ with the map norm G^U_∇; Hou, \
  Wang and Yang, (4.30)" (G : hwy.fields.Ggrad) (r : hwy.r0) := G * r

printed_derivation hwy.det.eps "Eigenvalue.abs_exactPerturbation_le_of_budget: Ladyzhenskaya for \
  U₁ and the pointwise bound of U₂, in the energy norm with c = 493/1000"
  (r : hwy.r0) (s : hwy.r1) (u : hwy.U2.sup) :=
  3 / 5 * √(493 / 1000 * r ^ 2 + s ^ 2) + u / √(493 / 1000)

printed_derivation hwy.odd.capture "Frozen.oddCapture = 1 - M₁ of the odd sector; \
  Eigenvalue.capture_weightedGraphDomain" (m : hwy.odd.M1) := 1 - m

register_condition hwy.budget "the fixed point of the correction has a radius: the discriminant \
  a² - 4 M₃ ε_U of ε_U + M₃ r² = a r is positive"

printed_condition hwy.budget "Hou, Wang and Yang, Section 4.5.1: M₄ᵁ > 0; in Lean, Frozen.budget \
  at r₀ = 83/2500000" (a : hwy.a) (m : hwy.fields.M3) (e : hwy.residual) : 4 * m * e < a ^ 2

register_condition hwy.oddWeight "the weight c = 493/1000 of the odd energy norm: \
  (1 - θ) c ≤ 1/4 - η₁ - M₂ for the odd sector"

printed_condition hwy.oddWeight "Frozen.oddCapture_mul_energyWeight_le, at the frozen values"
  (t : hwy.odd.capture) (η : hwy.compensation) (m : hwy.odd.M2) :
  t * (493 / 1000) ≤ 1 / 4 - η - m

register_condition hwy.det.margin "the determinant criterion closes: 1 - θ - δ - ε t_G > 0"

printed_condition hwy.det.margin "Frozen.determinant_margin_pos at ε = 93/2500000, δ = 1/100 and \
  t_G = 1200, in Eigenvalue.exists_unstable_eigen_of_fields"
  (θ : hwy.odd.capture) (δ : hwy.det.delta) (ε : hwy.det.eps) (t : hwy.det.tG) : δ + ε * t < θ

propagate_constants

end NavierStokes.Nonuniqueness.Constants
