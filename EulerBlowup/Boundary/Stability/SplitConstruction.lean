/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.JetIdentity
public import EulerBlowup.Boundary.Stability.ProfileStream
public import EulerBlowup.Boundary.Stability.Rate
public import EulerBlowup.Boundary.Stability.RescaledParticleField
public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import EulerBlowup.Boundary.Stability.ScaleContinuity
public import EulerBlowup.Boundary.Stability.ClosingEstimates
public import EulerBlowup.Boundary.Velocity.MainTerms
public import EulerBlowup.Boundary.Velocity.MainTermsNorm
public import BoussinesqBlowup.Boundary.FiniteRank.LocalResidualOperator
public import BoussinesqBlowup.Boundary.Stability.SplitState
public import PDE.Analysis.Calculus.HalfPlaneSmoothing
public import PDE.Analysis.ODE.Volterra.Integral

/-!
# The construction of the Euler split

## Motivation

The energy estimate of the Euler bootstrap is about a split `W = W₁ + Ŵ₂` of the perturbation
whose coefficients are functionals of `W₁` itself. Does such a split exist for the solution
from admissible data, on every horizon of its life span? (step 4 of the Euler outline, the
split of Part I (6.89)-(6.91); questions `bb-steps` and `bb-euler`)

## The idea

Chen and Hou, Part I, (6.89), split the perturbation `W` of the 3D Euler bootstrap as
`W = W₁ + Ŵ₂` with `Ŵ₂(t) = ∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds`, where the coefficients `b_m(t)` are
the strain `u_x(φ₁)(0)` and the velocity functionals `aᵢ(Ω(ω₁, φ₁))` of the main source of
`W₁ = W - Ŵ₂` and its rescaled stream, and the coefficients `a^E_nl,k` of the nonlinear modes,
which involve the full perturbation `W`, the residual of the profile and `Ŵ₂` with its streams.
Since `W` is given, this is a Volterra equation for `b`. With the separated representation
`F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}` of the modes it is affine:

`b_m(t) = A_m(t) + ∑_{m', k} B_{m, m' k}(t) ∫₀ᵗ b_{m'}(s) φ_{m' k}(t - s) ds`,

where the forcing `A` collects the functionals of `W` and of the profile, and the response `B`
the functionals of the streams of the fixed fields `G_{mk}` at the scale `C_l(t)`; for the
nonlinear modes this is the jet identity `jets_residual_add_sub`, with the residual of the profile
kept as forcing. The rescaled streams of the fields are those of the cutoffs `χ_ρ G^{odd}_{mk}`
of their odd parts, which agree with the fields in every combination that represents a mode on
the closed upper half-plane.

The scale `C_l(t)` changes in time, so the continuity of `A` and `B` is the continuity of
elliptic functionals of fixed sources along the scales of the history, and of the velocity
functionals of the main source of the solution (`SplitHistory.HasContinuousScaleFunctionals`);
the total strain is continuous by the particle field of the history, and the jets of `W` by the
continuity of the spatial jets. Under these the Volterra equation has a continuous solution on
the horizon (`exists_continuousOn_eq_of_dist_le_integral_dist`), and the split exists
(`exists_isSplit_of_continuousScaleFunctionals`). Every admissible history with
`C_l(t)(1 + S(t))` small has continuous scale functionals
(`exists_hasContinuousScaleFunctionals`, from `exists_continuousOn_scaleFunctionals`), so the
split exists above a threshold of the bundle (`exists_closingEstimates`).

## Main results

* `exists_closingEstimates`: there is `ν₁ ≥ 1` with `ClosingEstimates P D χ ν₂ ν₁`: above it the
  split exists on every horizon of the life span of an admissible history with `S(0) ≥ ν` and
  Assumption 1' up to the horizon (all profiles with `P.Spec`, all data and budgets with the
  bundle, all `χ` and `ν₂`; an existence statement).
* `exists_isSplit_of_continuousScaleFunctionals`: the split exists for every admissible history
  with continuous scale functionals with the threshold `ν₀` (the same scope).
* `exists_hasContinuousScaleFunctionals`: there is `ν₀ > 0` such that every admissible history
  with `C_l(t)(1 + S(t)) < ν₀` on the horizon has continuous scale functionals (all data and
  budgets with the bundle). `SplitHistory.HasContinuousScaleFunctionals` (definition) is the
  statement.
* `SplitHistory.ofCoefficients`, `SplitHistory.coefficientForcing` (definitions): the split
  history of given coefficients and the forcing `A` of the coefficient equation;
  `SplitHistory.coefficient_ofCoefficients`: the coefficients of that history are
  `A_m(t) + ∑_n B_{m n}(t) q_n(t)`.
* `exists_continuousOn_eq_affineVolterra`: an affine Volterra equation with a continuous
  forcing, a continuous response and bounded measurable kernels has a continuous solution on
  `[0, T]` (all such data).
* `SplitHistory.continuousOn_originJet_perturbation`: the jets of the perturbation are
  continuous in time; `isRescaledStream_duhamelSum`, `isHalfPlaneStream_duhamelSum`: the two
  streams of the Duhamel sum.
* `cutoffOddPart` (definition): the cutoff `χ_ρ f^{odd}` of the odd part, with
  `contDiff_cutoffOddPart`, `isTangentiallyOdd_cutoffOddPart`, `cutoffOddPart_eq_zero`,
  `cutoffOddPart_eq_self` and `cutoffOddPart_sum_smul`.

## Relations

The continuity in the scale is `exists_continuousOn_scaleFunctionals` (`ScaleContinuity.lean`).
The jet identity is `jets_residual_add_sub` (`JetIdentity.lean`). The separated representation
of the modes is a hypothesis of the bundle (the field `separated` of `FiniteRankData.Spec`),
and the streams of the fields at small scales are `exists_isRescaledStream_of_mul_lt`
(`ProfileStream.lean`). The fixed point is
`PDE.Analysis.ODE.exists_continuousOn_eq_of_dist_le_integral_dist` of PDEAtlas.
The structure `ClosingEstimates` and the split `SplitHistory.IsSplit` are defined in
`ClosingEstimates.lean` and `SplitHistory.lean`.

`exists_closing_of_certificates` (`Closing.lean`) and `Blowup/FiniteTime.lean` use
`exists_closingEstimates`. No other module uses the results.

## What stays open

`P.Spec` and the bundle are hypotheses. The thresholds `ν₀` and `ν₁` are not computed. The
split is not unique by this module: only its existence is proved.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.89)-(6.91), footnote 98 and
  Section 4.4.3.
-/

@[expose] public noncomputable section

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common PDE.Analysis
open SobolevSpace.Approximation (radialCutoff)
open HalfPlane (lifeSpan)
open scoped Topology ENNReal NNReal

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### The cutoffs of the odd parts of the fields -/

/-- The cutoff `χ_ρ f^{odd}` of the odd part of `f` in `x₀`, with the radial cutoff `χ_ρ` equal to
one on the disc of radius `ρ`. -/
def cutoffOddPart (ρ : ℝ) (f : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  radialCutoff ρ x * tangentialOddPart f x

/-- The cutoff of the odd part of a `Cⁿ` function is `Cⁿ`. -/
theorem contDiff_cutoffOddPart (ρ : ℝ) {f : ℝ^2 → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (cutoffOddPart ρ f) := by
  have hσ : ContDiff ℝ n (fun x ↦ f (coordinateReflection (0 : Fin 2) x)) :=
    hf.comp (coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).contDiff
  exact ((SobolevSpace.Approximation.radialCutoff_contDiff ρ).of_le
    (WithTop.coe_le_coe.mpr le_top)).mul ((hf.sub hσ).div_const 2)

/-- The cutoff of the odd part is odd in `x₀`. -/
theorem isTangentiallyOdd_cutoffOddPart (ρ : ℝ) (f : ℝ^2 → ℝ) :
    IsTangentiallyOdd (cutoffOddPart ρ f) := fun x _ ↦ by
  simp only [cutoffOddPart, SobolevSpace.Approximation.radialCutoff_even ρ 0 x,
    isOddUnderCoordinateReflection_tangentialOddPart f x, mul_neg]

/-- The cutoff of the odd part vanishes outside the disc of radius `2ρ`. -/
theorem cutoffOddPart_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : 2 * ρ ≤ ‖x‖) : cutoffOddPart ρ f x = 0 := by
  simp [cutoffOddPart, SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm hρ hx]

/-- On the closed upper half-plane the cutoff of the odd part of a function odd there and
vanishing there outside the disc of radius `ρ` is the function. -/
theorem cutoffOddPart_eq_self {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd f)
    (hs : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → f x = 0) {x : ℝ^2} (hx : 0 ≤ x 1) :
    cutoffOddPart ρ f x = f x := by
  rw [cutoffOddPart, tangentialOddPart_eq_of_odd hodd hx]
  rcases le_or_gt ‖x‖ ρ with h | h
  · rw [SobolevSpace.Approximation.radialCutoff_eq_one hρ h, one_mul]
  · rw [hs x hx h, mul_zero]

/-- The cutoff of the odd part is linear. -/
theorem cutoffOddPart_sum_smul (ρ : ℝ) {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (f : ι → ℝ^2 → ℝ) (x : ℝ^2) :
    cutoffOddPart ρ (∑ i ∈ s, q i • f i) x = ∑ i ∈ s, q i * cutoffOddPart ρ (f i) x := by
  simp only [cutoffOddPart, tangentialOddPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### The split history of given coefficients -/

namespace SplitHistory

variable {D : FiniteRankData}

/-- **The split history of the coefficients `b`**: `W₁ = W - Ŵ₂` with `Ŵ₂(t) = ∑_m ∫₀ᵗ b_m(s)
F̂_m(t - s) ds`, the rescaled stream `φ₁ = φ - ∑_n q_n Φ_n` of `ω₁` from the rescaled streams
`Φ_n(t)` of the fixed fields, and the half-plane stream `ψ₂ = ∑_n q_n Ψ_n` of `ω̂₂` from the
half-plane streams `Ψ_n` of a separated representation, with
`q_n(t) = ∫₀ᵗ b_{n.1}(s) φ_n(t - s) ds` for the pairs `n = (n.1, n.2)` of a mode and a spatial
state. -/
def ofCoefficients (S : SplitHistory) (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ)
    (R : D.SeparatedSolution) (Φ : (Σ m, Fin (R.size m)) → ℝ → ℝ^2 → ℝ)
    (b : D.Mode → ℝ → ℝ) : SplitHistory :=
  { S with
    remainder := fun t ↦ S.perturbation P χ ν t - D.duhamelSum b t
    remainderStream := fun t ↦
      S.stream t - ∑ n, (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • Φ n t
    modeStream := fun t ↦ ∑ n : (Σ m, Fin (R.size m)),
      (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • R.stream n.1 n.2 }

/-- **The forcing of the coefficient equation** (6.89)-(6.90) of the Euler split: the strain,
the velocity functionals of the main source and the coefficients of the nonlinear modes of the
perturbation `W` with the profile terms, the part of the coefficients that does not depend on
the finite-rank part. The residual of the profile enters through its jets. -/
def coefficientForcing (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ)
    (ν : ℝ) : D.Mode → ℝ → ℝ
  | .inl none, t => rescaledStrain (S.scale t) (S.stream t)
  | .inl (some i), t =>
    D.approx.functional i (mainSource (S.scale t) (S.perturbation P χ ν t).omega (S.stream t))
  | .inr k, t =>
    rescaledStrain (S.scale t) (S.stream t) * (S.perturbation P χ ν t).originJet k.castSucc +
      P.residual.originJet k.castSucc +
      (rescaledStrain (S.scale t) (S.profileStream t) - strainAtOrigin P.vorticity) *
        P.state.originJet k.castSucc +
      if k.castSucc = 0 then 4 * S.scale t * xxDerivAtOrigin P.temperature else 0

/-- **The response of the coefficient equation** of the Euler split to the Duhamel integrals
`q_n` of the coefficients: for each pair `n` the functionals of the rescaled stream `Φ_n(t)` of the
cutoff odd field `χ_ρ G^{odd}_n` at the scale `C_l(t)`, and for the nonlinear modes the jets of
`G_n` and the strains of `Φ_n(t)` and of the half-plane stream `Ψ_n`. -/
def coefficientResponse (S : SplitHistory) (P : FrozenProfile) (R : D.SeparatedSolution)
    (ρ : ℝ) (Φ : (Σ m, Fin (R.size m)) → ℝ → ℝ^2 → ℝ) :
    D.Mode → (Σ m, Fin (R.size m)) → ℝ → ℝ
  | .inl none, n, t => -rescaledStrain (S.scale t) (Φ n t)
  | .inl (some i), n, t =>
    -D.approx.functional i
      (mainSource (S.scale t) (cutoffOddPart ρ (R.field n.1 n.2).omega) (Φ n t))
  | .inr k, n, t =>
    (rescaledStrain (S.scale t) (S.profileStream t) - strainAtOrigin P.vorticity) *
        (R.field n.1 n.2).originJet k.castSucc +
      (rescaledStrain (S.scale t) (Φ n t) - streamStrain (R.stream n.1 n.2)) *
        P.state.originJet k.castSucc

end SplitHistory

/-! ### The affine coefficient equation -/

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν : ℝ}

/-- **The Duhamel sum from the cutoff odd fields**: on the closed upper half-plane
`ω̂₂(t) = ∑_n q_n χ_ρ G^{odd}_n` for `ρ` beyond the box of the modes, since `ω̂₂(t)` is odd and
vanishes there outside the disc of radius `ρ`. -/
theorem duhamelSum_omega_eq_sum_cutoffOddPart (C : Certificates P D B) {R : D.SeparatedSolution}
    {ρ : ℝ} (hρ : 2 * max B.spaceTime.support 0 + 1 ≤ ρ) {b : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hb : ∀ m, ContinuousOn (b m) (Icc 0 t)) {x : ℝ^2} (hx : 0 ≤ x 1) :
    (D.duhamelSum b t).omega x = (∑ n : (Σ m, Fin (R.size m)),
      (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) •
        cutoffOddPart ρ (R.field n.1 n.2).omega) x := by
  have hFω : (D.duhamelSum b t).omega = ∑ n : (Σ m, Fin (R.size m)),
      (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • (R.field n.1 n.2).omega := by
    rw [R.duhamelSum_eq_sum_sigma ht hb, PerturbationState.sum_omega]
    simp only [PerturbationState.smul_omega, FiniteRankData.SeparatedSolution.remainderCoeff]
  have hρ0 : 0 < ρ := by have := le_max_right B.spaceTime.support 0; linarith
  have hFodd : IsTangentiallyOdd (D.duhamelSum b t).omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have hFs : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → (D.duhamelSum b t).omega x = 0 := fun x hx hxρ ↦
    C.duhamelSum_component_eq_zero_of_lt_norm ht 0 hx (by linarith)
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← cutoffOddPart_sum_smul, ← hFω, cutoffOddPart_eq_self hρ0 hFodd hFs hx]

/-- **The rescaled stream of the Duhamel sum**: with the rescaled streams `Φ_n` of the cutoff odd
fields at the scale `c`, `∑_n q_n Φ_n` is a rescaled stream of `ω̂₂(t)` at the scale `c`. -/
theorem isRescaledStream_duhamelSum (C : Certificates P D B) {R : D.SeparatedSolution} {c ρ : ℝ}
    (hρ : 2 * max B.spaceTime.support 0 + 1 ≤ ρ) {Φ : (Σ m, Fin (R.size m)) → ℝ^2 → ℝ}
    (hΦ : ∀ n, IsRescaledStream c (cutoffOddPart ρ (R.field n.1 n.2).omega) (Φ n))
    {b : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hb : ∀ m, ContinuousOn (b m) (Icc 0 t)) :
    IsRescaledStream c (D.duhamelSum b t).omega
      (∑ n, (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • Φ n) :=
  (IsRescaledStream.sum Finset.univ fun n _ ↦ (hΦ n).const_smul _).congr_vorticity
    fun _ hx ↦ duhamelSum_omega_eq_sum_cutoffOddPart C hρ ht hb hx.2.1.le

/-- **The half-plane stream of the Duhamel sum**: `∑_n q_n Ψ_n` is a half-plane stream of
`ω̂₂(t)` for the half-plane streams `Ψ_n` of the spatial states of a separated representation. -/
theorem isHalfPlaneStream_duhamelSum {R : D.SeparatedSolution}
    (hstream : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    {b : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hb : ∀ m, ContinuousOn (b m) (Icc 0 t)) :
    IsHalfPlaneStream (D.duhamelSum b t).omega
      (∑ n : (Σ m, Fin (R.size m)),
        (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • R.stream n.1 n.2) := by
  rw [R.duhamelSum_eq_sum_sigma ht hb, PerturbationState.sum_omega]
  simp only [PerturbationState.smul_omega, FiniteRankData.SeparatedSolution.remainderCoeff]
  exact IsHalfPlaneStream.sum _ fun n _ ↦ (hstream n.1 n.2).const_smul _

/-- **The coefficients of the split history of `b` are affine in the Duhamel integrals of `b`**,
Part I (6.89)-(6.90): at a time `t` of the horizon, for coefficients `b` continuous on `[0, t]`
and rescaled streams `Φ_n(t)` of the cutoff odd fields at the scale `C_l(t)`,
`b^E_m(t) = A_m(t) + ∑_n B_{m n}(t) q_n(t)` with `q_n(t) = ∫₀ᵗ b_{n.1}(s) φ_n(t - s) ds`. The strain
and the velocity functionals are linear in the streams; the nonlinear modes are the jet identity
`jets_residual_add_sub` for the quadratic jet state `Ŵ₂(t)`, with the residual of the profile in
the forcing. -/
theorem SplitHistory.coefficient_ofCoefficients (hP : P.Spec) (C : Certificates P D B)
    {R : D.SeparatedSolution} (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hstream : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    {S : SplitHistory} {S₀ : ℝ} {k₀ : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
    (hA : S.IsAdmissible P χ ν S₀ k₀ α ω₀ θ₀ T) (hT₀ : S.horizon ∈ lifeSpan T) (hν : 0 < ν)
    {ρ : ℝ} (hρ : 2 * max B.spaceTime.support 0 + 1 ≤ ρ)
    {Φ : (Σ m, Fin (R.size m)) → ℝ → ℝ^2 → ℝ} {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hΦ : ∀ n, IsRescaledStream (S.scale t) (cutoffOddPart ρ (R.field n.1 n.2).omega) (Φ n t))
    {b : D.Mode → ℝ → ℝ} (hb : ∀ m, ContinuousOn (b m) (Icc 0 t)) (m : D.Mode) :
    (S.ofCoefficients P χ ν R Φ b).coefficient P D χ ν m t =
      S.coefficientForcing P D χ ν m t + ∑ n, S.coefficientResponse P R ρ Φ m n t *
        ∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s) := by
  have ht' := Icc_subset_lifeSpan hT₀ ht
  set c := S.scale t with hcdef
  have hc : 0 < c := hA.solution.scale_pos t ht'
  set q : (Σ m, Fin (R.size m)) → ℝ := fun n ↦ ∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)
    with hq
  set F := D.duhamelSum b t with hFdef
  set φ₂ : ℝ^2 → ℝ := ∑ n, q n • Φ n t with hφ₂def
  set ψ₂ : ℝ^2 → ℝ := ∑ n, q n • R.stream n.1 n.2 with hψ₂def
  have hrep : F = ∑ n, q n • R.field n.1 n.2 := R.duhamelSum_eq_sum_sigma ht.1 hb
  have hFodd : IsTangentiallyOdd F.omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have hcut : ∀ x : ℝ^2, 0 ≤ x 1 →
      F.omega x = (∑ n, q n • cutoffOddPart ρ (R.field n.1 n.2).omega) x := fun x hx ↦
    duhamelSum_omega_eq_sum_cutoffOddPart C hρ ht.1 hb hx
  have hφ₂ : IsRescaledStream c F.omega φ₂ := isRescaledStream_duhamelSum C hρ hΦ ht.1 hb
  have hψ₂ : IsHalfPlaneStream F.omega ψ₂ := isHalfPlaneStream_duhamelSum hstream ht.1 hb
  have hΨ := hA.profileStream t ht'
  have hsω : IsRescaledStream c (S.perturbation P χ ν t).omega (S.stream t) :=
    (hA.solution.stream t ht').sub hΨ
  have hstrain₂ : rescaledStrain c φ₂ = ∑ n, q n * rescaledStrain c (Φ n t) :=
    rescaledStrain_sum_smul _ q fun n _ ↦ hΦ n
  rcases m with (_ | i) | k
  · -- the strain mode
    change rescaledStrain c (fun x ↦ S.stream t x - φ₂ x) = _
    rw [rescaledStrain_sub hsω hφ₂, hstrain₂]
    simp only [SplitHistory.coefficientForcing, SplitHistory.coefficientResponse, neg_mul,
      Finset.sum_neg_distrib]
    have h := Finset.sum_congr rfl fun n (_ : n ∈ Finset.univ) ↦
      mul_comm (q n) (rescaledStrain c (Φ n t))
    rw [h]
    ring
  · -- the modes of the velocity approximation
    change D.approx.functional i
      (mainSource c (S.perturbation P χ ν t - F).omega (S.stream t - φ₂)) = _
    rw [PerturbationState.sub_omega, mainSource_sub hc hsω.contDiff hφ₂.contDiff, map_sub]
    have hv : D.approx.functional i (mainSource c F.omega φ₂) = D.approx.functional i
        (mainSource c (∑ n, q n • cutoffOddPart ρ (R.field n.1 n.2).omega) φ₂) :=
      C.velocity.functional_eq_of_eqOn (fun x hx ↦ by
        simp only [mainSource, weightedVorticity, hcut x hx]) i
    rw [hv, mainSource_sum_smul hc _ q fun n _ ↦ (hΦ n).contDiff, map_sum]
    simp only [map_smul, smul_eq_mul, SplitHistory.coefficientForcing,
      SplitHistory.coefficientResponse, neg_mul, Finset.sum_neg_distrib]
    have h := Finset.sum_congr rfl fun n (_ : n ∈ Finset.univ) ↦ mul_comm (q n)
      (D.approx.functional i (mainSource c (cutoffOddPart ρ (R.field n.1 n.2).omega) (Φ n t)))
    rw [h]
    ring
  · -- the nonlinear modes
    change Euler.BoundaryBlowup.nonlinearCoefficient P (truncatedProfile P χ ν) c
      (S.profileStream t) (S.stream t) (S.perturbation P χ ν t)
      (S.perturbation P χ ν t - (S.perturbation P χ ν t - F))
      (fun x ↦ S.stream t x - (S.stream t - φ₂) x) ψ₂ k.castSucc = _
    have e1 : S.perturbation P χ ν t - (S.perturbation P χ ν t - F) = F := sub_sub_cancel _ _
    have e2 : (fun x ↦ S.stream t x - (S.stream t - φ₂) x) = φ₂ :=
      funext fun x ↦ by simp
    rw [e1, e2]
    unfold Euler.BoundaryBlowup.nonlinearCoefficient
    have hG := C.isQuadraticJetState_duhamelSum ht.1 hb
    have hreg := C.contDiff_duhamelSum_component ht.1 hb
    have hL : 0 < 2 * max B.spaceTime.support 0 + 1 := by
      have := le_max_right B.spaceTime.support 0; linarith
    have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * max B.spaceTime.support 0 + 1 < ‖x‖ →
        F.omega x = 0 := fun x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hx hxL
    have key := jets_residual_add_sub hP hA.cutoff hν hc hΨ hG (hreg 0).contDiffOn hL hsupp hφ₂
      (hψ₂.isJetStream_of_eq_zero (hreg 0) hFodd hL hsupp) hψ₂.poisson k.castSucc
    have hjet : F.originJet k.castSucc = ∑ n, q n * (R.field n.1 n.2).originJet k.castSucc := by
      rw [hrep]
      exact originJet_sum_smul _ q _
        (fun n _ j ↦ (hfield n.1 n.2 j).contDiffOn.of_le (by norm_num)) k.castSucc
    have hss : streamStrain ψ₂ = ∑ n, q n * streamStrain (R.stream n.1 n.2) :=
      streamStrain_sum_smul _ q _ fun n _ ↦ (hstream n.1 n.2).contDiffOn
    rw [eq_add_of_sub_eq key, hjet, hstrain₂, hss]
    simp only [SplitHistory.coefficientForcing, SplitHistory.coefficientResponse]
    have hsum : ∑ n, ((rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity) *
          (R.field n.1 n.2).originJet k.castSucc +
        (rescaledStrain c (Φ n t) - streamStrain (R.stream n.1 n.2)) *
          P.state.originJet k.castSucc) * q n =
        (rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity) *
            ∑ n, q n * (R.field n.1 n.2).originJet k.castSucc +
          ((∑ n, q n * rescaledStrain c (Φ n t)) -
            ∑ n, q n * streamStrain (R.stream n.1 n.2)) * P.state.originJet k.castSucc := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum]
    ring

/-! ### The affine Volterra equation -/

/-- **The affine Volterra equation of the coefficients** has a continuous solution on `[0, T]`:
for a continuous forcing `A`, a continuous response `B` and bounded measurable kernels `κ_n`
attached to the indices `π n`, there are coefficients `b`, continuous on `[0, T]`, with
`b_m(t) = A_m(t) + ∑_n B_{m n}(t) ∫₀ᵗ b_{π n}(s) κ_n(t - s) ds` there. The right side is
Lipschitz in `b` with an integral constant, and some iterate contracts
(`PDE.Analysis.ODE.exists_continuousOn_eq_of_dist_le_integral_dist`). -/
theorem exists_continuousOn_eq_affineVolterra {ι N : Type*} [Finite ι] [Fintype N] (π : N → ι)
    {T : ℝ} (hT : 0 ≤ T) (κ : N → ℝ → ℝ)
    (hκm : ∀ n, MeasureTheory.AEStronglyMeasurable (κ n)
      (MeasureTheory.volume.restrict (Icc 0 T)))
    (hκb : ∀ n, ∃ M, ∀ s ∈ Icc 0 T, |κ n s| ≤ M)
    (A : ι → ℝ → ℝ) (hA : ∀ m, ContinuousOn (A m) (Icc 0 T))
    (Bc : ι → N → ℝ → ℝ) (hB : ∀ m n, ContinuousOn (Bc m n) (Icc 0 T)) :
    ∃ b : ι → ℝ → ℝ, (∀ m, ContinuousOn (b m) (Icc 0 T)) ∧ ∀ m, ∀ t ∈ Icc 0 T,
      b m t = A m t + ∑ n, Bc m n t * ∫ s in 0..t, b (π n) s * κ n (t - s) := by
  have := Fintype.ofFinite ι
  choose Mκ hMκ using hκb
  have hMB : ∀ m n, ∃ M, ∀ t ∈ Icc 0 T, ‖Bc m n t‖ ≤ M := fun m n ↦
    isCompact_Icc.exists_bound_of_continuousOn (hB m n)
  choose MB hMBb using hMB
  set K : ℝ := ∑ m, ∑ n, |MB m n| * |Mκ n| with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ by positivity
  -- the operator
  set F : (ℝ → (ι → ℝ)) → ℝ → (ι → ℝ) := fun u t m ↦
    A m t + ∑ n, Bc m n t * ∫ s in 0..t, u s (π n) * κ n (t - s) with hFdef
  have hκt : ∀ n {t : ℝ}, t ∈ Icc 0 T → MeasureTheory.AEStronglyMeasurable (κ n)
      (MeasureTheory.volume.restrict (Icc 0 t)) := fun n t ht ↦
    (hκm n).mono_measure (MeasureTheory.Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
  have hκbt : ∀ n {t : ℝ}, t ∈ Icc 0 T → ∃ M, ∀ s ∈ Icc 0 t, |κ n s| ≤ M := fun n t ht ↦
    ⟨Mκ n, fun s hs ↦ hMκ n s ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hF : ∀ u : ℝ → (ι → ℝ), ContinuousOn u (Icc 0 T) → ContinuousOn (F u) (Icc 0 T) := by
    intro u hu
    refine continuousOn_pi.2 fun m ↦ (hA m).add (continuousOn_finsetSum _ fun n _ ↦ ?_)
    exact (hB m n).mul (FiniteRankData.continuousOn_integral_mul_kernel (hκm n) ⟨Mκ n, hMκ n⟩
      ((continuous_apply (π n)).comp_continuousOn hu))
  have hFK : ∀ u v : ℝ → (ι → ℝ), ContinuousOn u (Icc 0 T) → ContinuousOn v (Icc 0 T) →
      ∀ t ∈ Icc 0 T, dist (F u t) (F v t) ≤
        (⟨K, hK0⟩ : ℝ≥0) * ∫ s in 0..t, dist (u s) (v s) := by
    intro u v hu hv t ht
    have hdist : IntervalIntegrable (fun s ↦ dist (u s) (v s)) MeasureTheory.volume 0 t :=
      ((continuous_dist.comp_continuousOn (hu.prodMk hv)).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hI0 : 0 ≤ ∫ s in 0..t, dist (u s) (v s) :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ dist_nonneg
    have hn : ∀ n, |(∫ s in 0..t, u s (π n) * κ n (t - s)) -
        ∫ s in 0..t, v s (π n) * κ n (t - s)| ≤ |Mκ n| * ∫ s in 0..t, dist (u s) (v s) := by
      intro n
      have hiu : IntervalIntegrable (fun s ↦ u s (π n) * κ n (t - s)) MeasureTheory.volume 0 t :=
        FiniteRankData.intervalIntegrable_mul_kernel ht.1 (hκt n ht) (hκbt n ht)
          (((continuous_apply (π n)).comp_continuousOn hu).mono (Icc_subset_Icc_right ht.2))
      have hiv : IntervalIntegrable (fun s ↦ v s (π n) * κ n (t - s)) MeasureTheory.volume 0 t :=
        FiniteRankData.intervalIntegrable_mul_kernel ht.1 (hκt n ht) (hκbt n ht)
          (((continuous_apply (π n)).comp_continuousOn hv).mono (Icc_subset_Icc_right ht.2))
      rw [← intervalIntegral.integral_sub hiu hiv, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
        (intervalIntegral.integral_mono_on ht.1 (hiu.sub hiv).abs (hdist.const_mul _)
          fun s hs ↦ ?_)
      rw [← sub_mul, abs_mul, mul_comm]
      have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      exact mul_le_mul ((hMκ n _ hts).trans (le_abs_self _))
        (by simpa [Real.dist_eq] using dist_le_pi_dist (u s) (v s) (π n)) (abs_nonneg _)
        (abs_nonneg _)
    refine (dist_pi_le_iff (mul_nonneg hK0 hI0)).2 fun m ↦ ?_
    simp only [hFdef, Real.dist_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n, |Bc m n t * ((∫ s in 0..t, u s (π n) * κ n (t - s)) -
          ∫ s in 0..t, v s (π n) * κ n (t - s))|
        ≤ ∑ n, |MB m n| * (|Mκ n| * ∫ s in 0..t, dist (u s) (v s)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using
            (hMBb m n t ht).trans (le_abs_self _)) (hn n) (abs_nonneg _) (abs_nonneg _)
      _ = (∑ n, |MB m n| * |Mκ n|) * ∫ s in 0..t, dist (u s) (v s) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ K * ∫ s in 0..t, dist (u s) (v s) := by
          refine mul_le_mul_of_nonneg_right ?_ hI0
          exact Finset.single_le_sum (f := fun m ↦ ∑ n, |MB m n| * |Mκ n|)
            (fun m _ ↦ Finset.sum_nonneg fun n _ ↦ by positivity) (Finset.mem_univ m)
  obtain ⟨u, hu, hfix⟩ :=
    PDE.Analysis.ODE.exists_continuousOn_eq_of_dist_le_integral_dist hT F ⟨K, hK0⟩ hF hFK
  refine ⟨fun m t ↦ u t m, fun m ↦ (continuous_apply m).comp_continuousOn hu,
    fun m t ht ↦ ?_⟩
  exact congrFun (hfix t ht) m

/-! ### The jets of the perturbation in time -/

/-- **The jets of the perturbation are continuous in time** along a history whose vorticity and
temperature slices are `C³` and `C⁴` with spatial derivatives continuous in space and time: the
jets of the slices at the wall point are continuous, and those of the truncated profile are
constants. -/
theorem SplitHistory.continuousOn_originJet_perturbation (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) (S : SplitHistory) {I : Set ℝ}
    (hω : ∀ t ∈ I, ContDiff ℝ 3 fun y ↦ S.sol.vorticity y t)
    (hθ : ∀ t ∈ I, ContDiff ℝ 4 fun y ↦ S.sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn S.sol I) (k : Fin 3) :
    ContinuousOn (fun t ↦ (S.perturbation P χ ν t).originJet k) I := by
  obtain ⟨hωp, hθp⟩ := contDiffOn_truncatedProfile (ν := ν) hP hχ
  have hcont0 : Continuous fun t : ℝ ↦ ((0 : ℝ^2), t) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun t : ℝ ↦ ((0 : ℝ^2), t)) I (univ ×ˢ I) := fun t ht ↦ ⟨mem_univ _, ht⟩
  have htemp : ∀ c a b : Fin 2, ContinuousOn
      (fun t ↦ originLimit (∂[a] (∂[b] ((S.perturbation P χ ν t).component c.succ)))) I := by
    intro c a b
    have hu : ∀ t ∈ I, ContDiff ℝ 2 (∂[c] fun y ↦ S.sol.temperature y t) :=
      fun t ht ↦ (hθ t ht).partialDeriv c (by norm_num)
    refine continuousOn_originLimit_of_sub (u := fun t ↦ ∂[c] fun y ↦ S.sol.temperature y t)
      (v := ∂[c] (truncatedProfile P χ ν).2) (fun t ht y hy ↦ ?_)
      (fun y hy ↦ (hθp.contDiffAt
        (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).partialDeriv c (by norm_num))
      (exists_tendsto_partialDeriv_partialDeriv_partialDeriv (hθp.of_le (by norm_num)) a b c) hu
      (continuousOn_partialDeriv_partialDeriv_zero hu
        (continuousOn_iteratedFDeriv_two_partialDeriv hθ hjets c) a b)
    have hd1 : DifferentiableAt ℝ (fun y ↦ S.sol.temperature y t) y :=
      ((hθ t ht).differentiable (by norm_num)) y
    have hd2 : DifferentiableAt ℝ (truncatedProfile P χ ν).2 y :=
      (hθp.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).differentiableAt
        (by norm_num)
    have hcomp : (S.perturbation P χ ν t).component c.succ y =
        (∂[c] fun y ↦ S.sol.temperature y t - (truncatedProfile P χ ν).2 y) y := by
      fin_cases c
      · exact PerturbationState.ofScalars_eta_eqOn _ _ hy
      · exact PerturbationState.ofScalars_xi_eqOn _ _ hy
    rw [hcomp, partialDeriv_sub hd1 hd2]
    ring
  fin_cases k
  · have hu : ∀ t ∈ I, ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t :=
      fun t ht ↦ (hω t ht).of_le (by norm_num)
    have hω₂ := (hjets.vorticity 2 (by norm_num)).comp hcont0.continuousOn hmaps
    simp only [Function.comp_def] at hω₂
    exact continuousOn_originLimit_of_sub (f := fun t ↦ (S.perturbation P χ ν t).omega)
      (u := fun t y ↦ S.sol.vorticity y t) (v := (truncatedProfile P χ ν).1)
      (fun t _ y _ ↦ by
        change S.sol.vorticity y t - (truncatedProfile P χ ν).1 y = _
        ring)
      (fun y hy ↦ (hωp.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le
        (by norm_num))
      (exists_tendsto_partialDeriv_partialDeriv (hωp.of_le (by norm_num)) 0 1) hu
      (continuousOn_partialDeriv_partialDeriv_zero hu hω₂ 0 1)
  · exact htemp 0 0 1
  · exact htemp 1 0 0

/-! ### The split -/

/-- **The continuity of the scale functionals** along a history with the threshold `ν₀`, the
elliptic input of the split construction. For every source `f` of class `C³` within the closed
upper half-plane, odd in `x₀` and vanishing there outside the disc of radius `R ≥ 1` with
`C_l(t)(1 + R) < ν₀` on the horizon, and every family `Φ(t)` of rescaled streams of `f` at the
scales `C_l(t)`, the strain `u_x(Φ(t))(0)` and the velocity functionals `aᵢ(Ω(t))` of the main
sources `Ω(t)` of `(f, Φ(t))` are continuous on the horizon; and so are the velocity functionals
of the main source of the solution. These are statements about the dependence of the elliptic
problem of the cell on the scale and on the data. Above a threshold every admissible history has
them (`exists_hasContinuousScaleFunctionals`), and the split is constructed from them
(`exists_isSplit_of_continuousScaleFunctionals`). -/
structure SplitHistory.HasContinuousScaleFunctionals (S : SplitHistory) (D : FiniteRankData)
    (ν₀ : ℝ) : Prop where
  /-- The functionals of the streams of a fixed source along the scales of the history. -/
  fixedSource : ∀ (f : ℝ^2 → ℝ) (Φ : ℝ → ℝ^2 → ℝ) (R : ℝ), ContDiffOn ℝ 3 f H̄ →
    IsTangentiallyOdd f → 1 ≤ R → (∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → f x = 0) →
    (∀ t ∈ Icc 0 S.horizon, S.scale t * (1 + R) < ν₀) →
    (∀ t ∈ Icc 0 S.horizon, IsRescaledStream (S.scale t) f (Φ t)) →
    ContinuousOn (fun t ↦ rescaledStrain (S.scale t) (Φ t)) (Icc 0 S.horizon) ∧
      ∀ i, ContinuousOn (fun t ↦ D.approx.functional i (mainSource (S.scale t) f (Φ t)))
        (Icc 0 S.horizon)
  /-- The velocity functionals of the main source of the solution. -/
  solutionVelocity : ∀ i, ContinuousOn (fun t ↦ D.approx.functional i
    (mainSource (S.scale t) (fun x ↦ S.sol.vorticity x t) (fun x ↦ S.sol.streamFunction x t)))
    (Icc 0 S.horizon)

/-- **The scale functionals of an admissible history are continuous**: there is `ν₀ > 0` such
that every admissible history whose horizon lies in the life span and with
`C_l(t)(1 + S(t)) < ν₀` on the horizon has continuous scale functionals with the threshold `ν₀`.
A fixed source of class `C³` within the closed upper half-plane is replaced by its weighted
reflection across the wall, a global `C³` function with the same rescaled streams and the same
functionals; the solution has `C^k` slices, `k ≥ 5`, vanishing on the closed upper half-plane
outside the disc of radius `S(t) + 1`, with continuous spatial jets. Both are families of sources
along the scale (`IsScaleFamily`), whose strains and functionals are continuous
(`exists_continuousOn_scaleFunctionals`). -/
theorem exists_hasContinuousScaleFunctionals (C : Certificates P D B) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ (S : SplitHistory) (ν S₀ : ℝ) (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ)
      (T : ℝ≥0∞), S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T → S.horizon ∈ lifeSpan T →
      (∀ t ∈ Icc 0 S.horizon, S.scale t * (1 + S.support t) < ν₀) →
      S.HasContinuousScaleFunctionals D ν₀ := by
  -- continuity along a family of sources, with the threshold `ν_f`
  obtain ⟨νf, hνf, hfam⟩ := exists_continuousOn_scaleFunctionals
  have hb : ∀ i, 0 ≤ B.velocity.functional i := fun i ↦ (C.coefficient_ge.1 i).1
  refine ⟨νf / 2, by positivity, fun S ν S₀ k α ω₀ θ₀ T hA hT hsmall ↦ ?_⟩
  have hlife : ∀ t ∈ Icc 0 S.horizon, t ∈ lifeSpan T := fun t ht ↦
    Icc_subset_lifeSpan hT ht
  have hscaleC : ContinuousOn S.scale (Icc 0 S.horizon) := fun t ht ↦
    (hA.solution.scale_hasDerivAt t (hlife t ht)).continuousAt.continuousWithinAt
  have hpos : ∀ t ∈ Icc 0 S.horizon, 0 < S.scale t := fun t ht ↦
    hA.solution.scale_pos t (hlife t ht)
  refine ⟨fun f Φ R hf hodd hR1 hsupp hcR hΦ ↦ ?_, fun i ↦ ?_⟩
  -- a fixed source: its weighted reflection across the wall is a global `C³` function with the
  -- same values on the closed upper half-plane, and the constant family is a scale family
  · set F := SobolevSpace.GraphSpace.HigherOrderReflection.weightedReflectionFun 1 3 f with hFdef
    have hF : ContDiff ℝ 3 F := by
      exact_mod_cast PDE.Analysis.contDiff_weightedReflectionFun 1 (k := 3) (by norm_num)
        (by exact_mod_cast hf)
    have hFf : ∀ x : ℝ^2, 0 ≤ x 1 → F x = f x := fun x hx ↦
      SobolevSpace.GraphSpace.HigherOrderReflection.weightedReflectionFun_eq_of_nonneg 1 3 f x hx
    have hFodd : IsTangentiallyOdd F := fun x hx ↦ by
      rw [hFf _ (coordinateReflection_zero_mem hx), hFf x hx, hodd x hx]
    have hfamF : IsScaleFamily S.horizon νf S.scale (fun _ ↦ R) (fun _ ↦ F) Φ :=
      { continuousOn_scale := hscaleC
        scale_pos := hpos
        one_le_radius := fun _ _ ↦ hR1
        small := fun t ht ↦ (hcR t ht).trans (by linarith)
        contDiff := fun _ _ ↦ hF
        odd := fun _ _ ↦ hFodd
        support := fun t _ x hx hxR ↦ by rw [hFf x hx]; exact hsupp x hx hxR
        jets := fun j hj ↦
          ((hF.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp continuous_fst).continuousOn
        stream := fun t ht ↦ (hΦ t ht).congr_vorticity fun x hx ↦ hFf x hx.2.1.le }
    obtain ⟨h1, h2⟩ := hfam C.velocity hb hfamF
    refine ⟨h1, fun i ↦ (h2 i).congr fun t _ ↦ ?_⟩
    refine C.velocity.functional_eq_of_eqOn (fun x hx ↦ ?_) i
    simp only [mainSource, weightedVorticity, hFf x hx]
  -- the solution: its slices vanish beyond `S(t) + 1` and have continuous spatial jets
  · have hfamS : IsScaleFamily S.horizon νf S.scale (fun t ↦ S.support t + 1)
        (fun t x ↦ S.sol.vorticity x t) (fun t x ↦ S.sol.streamFunction x t) :=
      { continuousOn_scale := hscaleC
        scale_pos := hpos
        one_le_radius := fun t _ ↦ by
          have h1 : 1 ≤ S.support t := one_le_supportSize S.sol 2 S.scale t
          change 1 ≤ S.support t + 1
          linarith
        small := fun t ht ↦ by
          have h1 := hsmall t ht
          have h2 := hpos t ht
          have h3 : 1 ≤ S.support t := one_le_supportSize S.sol 2 S.scale t
          change S.scale t * (1 + (S.support t + 1)) < νf
          nlinarith
        contDiff := fun t ht ↦ (hA.slices t (hlife t ht)).1.1.of_le
          (by exact_mod_cast le_trans (by norm_num) hA.order)
        odd := fun t ht ↦ (hA.symmetric t (hlife t ht)).1
        support := fun t ht x hx hxR ↦ by
          have hxR' : S.support t + 1 ≤ ‖x‖ := hxR
          exact (hA.solution.eq_zero_of_supportSize_lt_norm (hlife t ht) hx (by
            change S.support t < ‖x‖
            linarith)).2
        jets := fun j hj ↦ (hA.jets.vorticity j hj).mono
          (prod_mono subset_rfl fun t ht ↦ hlife t ht)
        stream := fun t ht ↦ hA.solution.stream t (hlife t ht) }
    exact (hfam C.velocity hb hfamS).2 i

/-- **The split of Part I (6.89) exists** under the continuity of the scale functionals: from
`P.Spec` and the bundle, for every threshold `ν₀ > 0` of the scale functionals there is a
threshold `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every admissible history with
`S(0) ≥ ν`, Assumption 1' on the horizon and continuous scale functionals with the threshold
`ν₀`, some `W₁`, `φ₁`, `ψ₂` split the history. The coefficients solve the affine Volterra
equation `coefficient_ofCoefficients` on the horizon (`exists_continuousOn_eq_affineVolterra`);
its forcing and response are continuous by the hypotheses, the particle field (the total strain)
and the continuity of the spatial jets. The threshold makes the scales small against the box of
the modes, so that the cutoff odd fields have rescaled streams, and against `ν₀`, so that the
scale functionals of the fields and of the truncated profile are continuous. -/
theorem exists_isSplit_of_continuousScaleFunctionals (hP : P.Spec) (C : Certificates P D B)
    {ν₂ ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ ν₁ : ℝ, 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (S₀ : ℝ) (k : ℕ)
      (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) (T : ℝ≥0∞), S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T →
      S.horizon ∈ lifeSpan T → ν ≤ S.support 0 →
      (∀ t ∈ Icc 0 S.horizon, S.IsSupportSmall ν₂ δ t) →
      S.HasContinuousScaleFunctionals D ν₀ →
      ∃ (W₁ : ℝ → PerturbationState) (φ₁ ψ₂ : ℝ → ℝ^2 → ℝ),
        ({ S with remainder := W₁, remainderStream := φ₁, modeStream := ψ₂ } :
          SplitHistory).IsSplit P D χ ν := by
  obtain ⟨R, hfield, -, -, hstream⟩ := C.separated.exists_separated
  set ρ := 2 * max B.spaceTime.support 0 + 1 with hρdef
  have hρ1 : 1 ≤ ρ := by have := le_max_right B.spaceTime.support 0; linarith
  set N := max (max 16 (8 * ρ)) (2 / ν₀) with hNdef
  have h16 : (16 : ℝ) ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have h8 : 8 * ρ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : 2 / ν₀ ≤ N := le_max_right _ _
  refine ⟨N, by linarith, fun ν hν δ hδ S S₀ k α ω₀ θ₀ T hA hT₀ hS0 hsmall hcont ↦ ?_⟩
  have hν16 : 16 ≤ ν := h16.trans hν
  have hν0 : 0 < ν := by linarith
  have hρν : ρ ≤ ν := by linarith
  have hT := hT₀.1
  -- the scales on the horizon
  have hscale : ∀ t ∈ Icc 0 S.horizon, 0 < S.scale t ∧ 16 * ρ * S.scale t < 1 ∧
      16 * ν * S.scale t < 1 ∧ S.scale t * (1 + 2 * ν) < ν₀ := by
    intro t ht
    have ht' := Icc_subset_lifeSpan hT₀ ht
    have hc := hA.solution.scale_pos t ht'
    have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
    have hνS : ν ≤ S.support t := hS0.trans (S.support_zero_le t)
    have hcS : S.scale t * (1 + S.support t) < δ := (hsmall t ht).trans_le (min_le_left _ _)
    have hpos : 0 < N := by linarith
    have hm : S.scale t * (1 + S.support t) * N < 1 := by
      have := mul_lt_mul_of_pos_right (hcS.trans_le hδ) hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have hcS0 : 0 < S.scale t * (1 + S.support t) := mul_pos hc (by linarith)
    refine ⟨hc, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h8 hcS0.le]
    · nlinarith [mul_le_mul_of_nonneg_left h16 hcS0.le]
    · have h2' : 2 ≤ ν₀ * N := by
        have := mul_le_mul_of_nonneg_left h2 hν₀.le
        rwa [mul_div_cancel₀ _ hν₀.ne'] at this
      have h3 : S.scale t * (1 + 2 * ν) ≤ 2 * (S.scale t * (1 + S.support t)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2' hcS0.le]
  -- the cutoff odd fields and their streams
  set G : (Σ m, Fin (R.size m)) → ℝ^2 → ℝ := fun n ↦ cutoffOddPart ρ (R.field n.1 n.2).omega
    with hGdef
  have hGc : ∀ n, ContDiff ℝ 3 (G n) := fun n ↦ contDiff_cutoffOddPart ρ (hfield n.1 n.2 0)
  have hGodd : ∀ n, IsTangentiallyOdd (G n) := fun n ↦ isTangentiallyOdd_cutoffOddPart ρ _
  have hGs : ∀ n, ∀ x : ℝ^2, 0 ≤ x 1 → 2 * ρ ≤ ‖x‖ → G n x = 0 := fun n x _ hx ↦
    cutoffOddPart_eq_zero (by linarith) _ hx
  have hex : ∀ t ∈ Icc 0 S.horizon, ∀ n, ∃ φ, IsRescaledStream (S.scale t) (G n) φ := by
    intro t ht n
    obtain ⟨hc, hcρ, -⟩ := hscale t ht
    exact exists_isRescaledStream_of_mul_lt hc ((hGc n).contDiffOn.of_le (by norm_num))
      (hGodd n) (by nlinarith) (hGs n)
  classical
  set Φ : (Σ m, Fin (R.size m)) → ℝ → ℝ^2 → ℝ := fun n t ↦
    if h : ∃ φ, IsRescaledStream (S.scale t) (G n) φ then h.choose else 0 with hΦdef
  have hΦ : ∀ t ∈ Icc 0 S.horizon, ∀ n, IsRescaledStream (S.scale t) (G n) (Φ n t) := by
    intro t ht n
    simp only [hΦdef, dite_eq_left (hex t ht n)]
    exact (hex t ht n).choose_spec
  -- the continuity of the scale functionals of the fields and of the profile
  have hfixG := fun n ↦ hcont.fixedSource (G n) (Φ n) (2 * ρ) (hGc n).contDiffOn (hGodd n)
    (by linarith) (hGs n)
    (fun t ht ↦ by nlinarith [(hscale t ht).2.2.2, (hscale t ht).1]) fun t ht ↦ hΦ t ht n
  obtain ⟨hωp, -⟩ := contDiffOn_truncatedProfile (ν := ν) hP hA.cutoff
  have hfixP := hcont.fixedSource (truncatedProfile P χ ν).1 S.profileStream (2 * ν)
    (hωp.of_le (by norm_num)) (isTangentiallyOdd_truncatedProfile_fst hP) (by linarith)
    (fun x _ hx ↦ (truncatedProfile_eq_zero hA.cutoff hν0 hx).1)
    (fun t ht ↦ (hscale t ht).2.2.2)
    fun t ht ↦ hA.profileStream t (Icc_subset_lifeSpan hT₀ ht)
  -- the forcing
  have hlife : ∀ t ∈ Icc 0 S.horizon, t ∈ lifeSpan T := fun t ht ↦
    Icc_subset_lifeSpan hT₀ ht
  have hscaleC : ContinuousOn S.scale (Icc 0 S.horizon) := fun t ht ↦
    (hA.solution.scale_hasDerivAt t (hlife t ht)).continuousAt.continuousWithinAt
  obtain ⟨v, hv⟩ := hA.particleField
  have hcl : ContinuousOn S.cl (Icc 0 S.horizon) :=
    (continuousOn_const (c := P.spatialRate)).congr fun t ht ↦ hA.spatialRate t (hlife t ht)
  have hcω := hv.continuousOn_vorticityRate hA.solution hT₀ hcl
  have hstrainSol : ContinuousOn (fun t ↦ rescaledStrain (S.scale t)
      (fun x ↦ S.sol.streamFunction x t)) (Icc 0 S.horizon) :=
    (hcω.sub (hcl.div_const 2)).congr fun t ht ↦ by
      change _ = S.cω t - S.cl t / 2
      rw [(hA.solution.normalization t (hlife t ht)).2.2.1]
      unfold rescaledStrain
      ring
  have hstrainPert : ContinuousOn (fun t ↦ rescaledStrain (S.scale t) (S.stream t))
      (Icc 0 S.horizon) :=
    (hstrainSol.sub hfixP.1).congr fun t ht ↦
      rescaledStrain_sub (hA.solution.stream t (hlife t ht)) (hA.profileStream t (hlife t ht))
  have hvelPert : ∀ i, ContinuousOn (fun t ↦ D.approx.functional i
      (mainSource (S.scale t) (S.perturbation P χ ν t).omega (S.stream t))) (Icc 0 S.horizon) :=
    fun i ↦ ((hcont.solutionVelocity i).sub (hfixP.2 i)).congr fun t ht ↦ by
      have hsol := hA.solution.stream t (hlife t ht)
      have hprof := hA.profileStream t (hlife t ht)
      rw [show (S.perturbation P χ ν t).omega =
          (fun x ↦ S.sol.vorticity x t) - (truncatedProfile P χ ν).1 from rfl,
        show S.stream t = (fun x ↦ S.sol.streamFunction x t) - S.profileStream t from rfl,
        mainSource_sub (hscale t ht).1 hsol.contDiff hprof.contDiff, map_sub]
      rfl
  have hk3 : 3 ≤ k := le_trans (by norm_num) hA.order
  have hjet : ∀ j, ContinuousOn (fun t ↦ (S.perturbation P χ ν t).originJet j)
      (Icc 0 S.horizon) := fun j ↦
    (S.continuousOn_originJet_perturbation hP hA.cutoff (I := lifeSpan T)
      (fun t ht ↦ (hA.slices t ht).1.1.of_le (by exact_mod_cast hk3))
      (fun t ht ↦ (hA.slices t ht).2.1.of_le (by exact_mod_cast (show 4 ≤ k + 1 by omega)))
      hA.jets j).mono fun t ht ↦ hlife t ht
  have hAc : ∀ m, ContinuousOn (S.coefficientForcing P D χ ν m) (Icc 0 S.horizon) := by
    rintro ((_ | i) | j)
    · exact hstrainPert
    · exact hvelPert i
    · have hif : ContinuousOn (fun t ↦ if j.castSucc = 0 then
          4 * S.scale t * xxDerivAtOrigin P.temperature else 0) (Icc 0 S.horizon) := by
        by_cases hj : j.castSucc = 0
        · simp only [hj, ite_true]
          exact (continuousOn_const.mul hscaleC).mul continuousOn_const
        · simp only [hj, ite_false]
          exact continuousOn_const
      exact (((hstrainPert.mul (hjet j.castSucc)).add continuousOn_const).add
        ((hfixP.1.sub continuousOn_const).mul continuousOn_const)).add hif
  -- the response
  have hBc : ∀ m n, ContinuousOn (S.coefficientResponse P R ρ Φ m n) (Icc 0 S.horizon) := by
    rintro ((_ | i) | j) n
    · exact (hfixG n).1.neg
    · exact ((hfixG n).2 i).neg
    · exact ((hfixP.1.sub continuousOn_const).mul continuousOn_const).add
        (((hfixG n).1.sub continuousOn_const).mul continuousOn_const)
  -- the coefficients
  obtain ⟨b, hbc, hbe⟩ := exists_continuousOn_eq_affineVolterra Sigma.fst hT
    (fun n ↦ R.coeff n.1 n.2) (fun n ↦ R.aestronglyMeasurable_coeff n.1 n.2 S.horizon)
    (fun n ↦ R.bounded_coeff n.1 n.2 S.horizon) _ hAc _ hBc
  have hbt : ∀ t ∈ Icc 0 S.horizon, ∀ m, ContinuousOn (b m) (Icc 0 t) := fun t ht m ↦
    (hbc m).mono (Icc_subset_Icc_right ht.2)
  have hcoef : ∀ m, ∀ t ∈ Icc 0 S.horizon,
      (S.ofCoefficients P χ ν R Φ b).coefficient P D χ ν m t = b m t := fun m t ht ↦ by
    rw [SplitHistory.coefficient_ofCoefficients hP C hfield hstream hA hT₀ hν0 le_rfl ht
      (hΦ t ht) (hbt t ht) m, hbe m t ht]
  refine ⟨fun t ↦ S.perturbation P χ ν t - D.duhamelSum b t,
    fun t ↦ S.stream t - ∑ n, (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • Φ n t,
    fun t ↦ ∑ n : (Σ m, Fin (R.size m)),
      (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • R.stream n.1 n.2, ?_⟩
  change (S.ofCoefficients P χ ν R Φ b).IsSplit P D χ ν
  refine ⟨fun m ↦ (hbc m).congr fun t ht ↦ hcoef m t ht, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · change S.perturbation P χ ν t - D.duhamelSum b t = S.perturbation P χ ν t -
      D.duhamelSum ((S.ofCoefficients P χ ν R Φ b).coefficient P D χ ν) t
    congr 1
    unfold FiniteRankData.duhamelSum
    exact Finset.sum_congr rfl fun m _ ↦ duhamel_congr _ ht.1 fun s hs ↦
      (hcoef m s ⟨hs.1, hs.2.trans ht.2⟩).symm
  · change IsRescaledStream (S.scale t) (S.perturbation P χ ν t - D.duhamelSum b t).omega
      (S.stream t - ∑ n, (∫ s in 0..t, b n.1 s * R.coeff n.1 n.2 (t - s)) • Φ n t)
    rw [PerturbationState.sub_omega]
    exact ((hA.solution.stream t (hlife t ht)).sub (hA.profileStream t (hlife t ht))).sub
      (isRescaledStream_duhamelSum C le_rfl (hΦ t ht) ht.1 (hbt t ht))
  · change IsHalfPlaneStream (S.perturbation P χ ν t -
      (S.perturbation P χ ν t - D.duhamelSum b t)).omega _
    rw [sub_sub_cancel]
    exact isHalfPlaneStream_duhamelSum hstream ht.1 (hbt t ht)

/-- **The closing estimate of the Euler bootstrap**: from `P.Spec` and the bundle there is a
threshold `ν₁ ≥ 1` above which the split exists on every horizon of the life span of an
admissible history with `S(0) ≥ ν` and Assumption 1' up to the horizon. The closing argument
needs it to apply the energy estimate on every horizon. Proof: above the threshold of
`exists_hasContinuousScaleFunctionals`, Assumption 1' makes the scale functionals continuous,
and the split is constructed from them (`exists_isSplit_of_continuousScaleFunctionals`). -/
theorem exists_closingEstimates (hP : P.Spec) (C : Certificates P D B) {ν₂ : ℝ} :
    ∃ ν₁ : ℝ, 1 ≤ ν₁ ∧ ClosingEstimates P D χ ν₂ ν₁ := by
  obtain ⟨ν₀, hν₀, hcont⟩ := exists_hasContinuousScaleFunctionals (χ := χ) C
  obtain ⟨νs, hνs, hsplit⟩ := exists_isSplit_of_continuousScaleFunctionals (χ := χ) (ν₂ := ν₂)
    hP C hν₀
  have hνs0 : 0 < νs := lt_of_lt_of_le one_pos hνs
  refine ⟨max νs ν₀⁻¹, hνs.trans (le_max_left _ _),
    ⟨fun ν hν δ hδ S S₀ k α ω₀ θ₀ T hA hT hS hsmall ↦ ?_⟩⟩
  have hδs : δ ≤ νs⁻¹ := hδ.trans (inv_anti₀ hνs0 (le_max_left _ _))
  have hδ0 : δ ≤ ν₀ := by
    have := hδ.trans (inv_anti₀ (inv_pos.2 hν₀) (le_max_right νs ν₀⁻¹))
    rwa [inv_inv] at this
  refine hsplit ν ((le_max_left _ _).trans hν) δ hδs S S₀ k α ω₀ θ₀ T hA hT hS hsmall
    (hcont S ν S₀ k α ω₀ θ₀ T hA hT fun t ht ↦ ?_)
  exact ((hsmall t ht).trans_le (min_le_left _ _)).trans_le hδ0

end Euler.BoundaryBlowup
