/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.HolderLinear
public import BoussinesqBlowup.Boundary.Stability.SplitState
public import BoussinesqBlowup.Boundary.Stability.RemainderTables
public import BoussinesqBlowup.Boundary.Stability.PoissonError
public import BoussinesqBlowup.Boundary.FiniteRank.LocalResidualOperator
public import BoussinesqBlowup.Boundary.FiniteRank.NearField
public import BoussinesqBlowup.Boundary.Interfaces.SeparatedModes
public import BoussinesqBlowup.Boundary.FiniteRank.Corrections
import PDE.Elliptic.Regularity.Interior.Weyl.SecondOrder
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.FDeriv.PartialDeriv.WithinOperators
import PDE.FDeriv.Reflection.Coordinate
import BoussinesqBlowup.Boundary.FiniteRank.RemainderBound
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity

/-!
# The Poisson errors of the modes

## Motivation

The approximate solutions `F̂_m` of the modes are computed with numerical stream functions
`φ̂^N_m`, and their vorticities differ from `-Δφ̂^N_m` by the Poisson errors
`ε̂_m = ω̂_m + Δφ̂^N_m` of Part I (5.85). The density `R^p_m` of a mode, whose time integrals the
tables bound in the form of (5.87), is its density in the modified residual (5.102), and it
contains the action `V_m = B_op(u_A(ε̂_{m,1}), W̄)` of the velocity remainder of the jet-corrected
error. Which part of `R_loc` is this, and how is it bounded from the tables of the modes? (Step 2
of the outline, the finite-rank split; question `bb-steps`.)

## The idea

Part I, Section 5.8 corrects the jet of each error at the origin with the localized mixed profile
`(x y³/6) χ_ε̂` (5.92) and assembles `ε̂₁(t) = ∑_m ∫₀ᵗ a_m(s) ε̂_{m,1}(t - s) ds`. Over a separated
representation of the modes (`FiniteRankData.HasSeparatedModes`) every error is a finite
combination `∑_k φ_{mk}(τ) (G_{mk} + ΔΦ_{mk})` of spatial fields with the time coefficients of the
modes, and so is its jet correction, because the mixed derivative at the origin is linear on
functions `C²` to the boundary. The stream `Ψ_{mk} - Φ_{mk} + c_{mk} (x y³/6) χ_ε̂` of each
corrected field is a half-plane stream function, so `ε̂₁(t)` has the half-plane stream function
`∑_m ∫₀ᵗ a_m(s) ψ_{ε̂,m}(t - s) ds` and is odd in `x₁`: the velocity certificates of Part II,
Lemma 2.3 apply to it.

The local residual operator of the modified system is then `R_loc = S - V`: `S(t)` is the sum
over the modes of the terms of (4.20) with the densities `R^p_m`, and
`V(t) = B_op(u_A(ε̂₁(t)), W̄)` by the linearity of the velocity remainder. The tables of `R^p_m`
bound `S` at a point and on a pair of points (`FiniteRank/LocalResidualOperator.lean`). The
tables of the errors bound `ε̂₁(t)` and its gradient on the open upper half-plane, so its velocity
control is at most `E_ε`, and the velocity certificates of index `2` (the weight `φ_elli`) bound
`V` at a point (as the bad term of a remainder) and on a pair of points (along the paths of
(5.40)-(5.42)). By the triangle inequality this is (5.96) with the term `C_ε̂ E_*` moved from
`|U_A|` to the forcing table of `R_loc`.

## Main results

* `modeErrorCorrector_eq_zero`, `isHalfPlaneStream_modeErrorCorrector`: the corrector
  `(x y³/6) χ_ε̂` vanishes on the boundary and outside the ball of radius twice the outer scale of
  `modeErrorCutoffScale`, and is the half-plane stream function of minus its Laplacian.
* `laplacian_sum_smul`, `mixedDerivAtOrigin_sum_smul`, `VelocityApproximation.remainder_sum_smul`,
  `velocityTerm_remainder_sum_smul`: the Laplacian, the mixed derivative at the origin, the
  velocity remainder and its action on the profile are linear.
* `FiniteRankData.SeparatedSolution.fieldError`,
  `FiniteRankData.SeparatedSolution.fieldErrorRemainder`,
  `FiniteRankData.SeparatedSolution.fieldErrorStream`: the Poisson errors of the spatial fields,
  their jet corrections and their streams (definitions).
* `FiniteRankData.SeparatedSolution.modeError_eq`,
  `FiniteRankData.SeparatedSolution.modeErrorRemainder_eq`,
  `FiniteRankData.SeparatedSolution.modeErrorRemainderStream_eq`: the error of a mode, its jet
  correction and its stream are the combinations of those of the fields (all separated
  representations with `C³` states and `C⁴` numerical streams).
* `FiniteRankData.SeparatedSolution.isHalfPlaneStream_fieldErrorRemainder`: the corrected field
  error has the half-plane stream function `fieldErrorStream`.
* `FiniteRankData.modeErrorSum`, `FiniteRankData.modeErrorSumStream`: the assembled error `ε̂₁(t)`
  and its stream (definitions).
* `FiniteRankData.isTangentiallyOdd_modeErrorRemainder`,
  `FiniteRankData.isTangentiallyOdd_modeErrorSum`: the corrected errors and their assembly are
  odd in `x₁` (all data with `SpaceTimeSpec` and separated modes).
* `FiniteRankData.SeparatedSolution.isHalfPlaneStream_modeErrorSum`: `ε̂₁(t)` has the half-plane
  stream `modeErrorSumStream` (coefficients continuous on `[0, t]`).
* `FiniteRankData.SeparatedSolution.sum_duhamel_modeErrorVelocity`,
  `FiniteRankData.SeparatedSolution.localResidualOperator_residualOperator_eq_sub`: the time
  integrals of the `V_m` add up to `V(t)`, and `R_loc = S - V` on the quadrant (all profiles with
  `P.Spec`, data with `LocalEvolutionSpec` and separated representations with numerical streams).
* `FiniteRankData.SeparatedSolution.enorm_iteratedFDeriv_modeErrorSum_le`,
  `FiniteRankData.SeparatedSolution.velocityControl_modeErrorSum_le`: `ε̂₁(t)` and its gradient
  are within the envelopes of the tables `modeError_le` on the open upper half-plane, and its
  velocity control is at most `LocalEvolutionBudget.modeErrorControl γ C` (coefficient bounds
  `|a_m| ≤ C_m` on `[0, t]`).
* `FrozenProfile.abs_velocityTerm_remainder_mul_le`,
  `FrozenProfile.abs_velocityTerm_remainder_mul_sub_le`: the action of a velocity remainder of a
  vorticity with velocity control at most `E` on the profile, at a point and on a pair of points
  (all vorticities odd in `x₁` with a half-plane stream function).
* `FiniteRankData.SeparatedSolution.abs_velocityTerm_modeErrorSum_mul_le`,
  `FiniteRankData.SeparatedSolution.abs_velocityTerm_modeErrorSum_mul_sub_le`: the bounds of `V`
  at a point and on a pair of points at the level `E_ε`.
* `FiniteRankData.SeparatedSolution.abs_localResidualOperator_mul_le`,
  `FiniteRankData.SeparatedSolution.enorm_sub_localResidualOperator_mul_le`: the bounds of
  `R_loc ψ` at a point and on a pair of points whose segment lies in the quadrant, by the tables of
  (5.87) at the coefficient bounds `C_m` and those of `V` (all data with the space-time, local
  evolution and velocity certificates).
* `FrozenProfile.badTermBound_zero_mul`, `FrozenProfile.remainderHolderBound_mul`,
  `LocalEvolutionBudget.modeErrorControl_const_mul`: the bounds scale with the level and the
  coefficient bounds (all `q ≥ 0`).

## Relations

`FiniteRankData.modeError`, `FiniteRankData.modeErrorRemainder`,
`FiniteRankData.modeErrorRemainderStream` and `FrozenProfile.modeErrorVelocity` are defined in
`Interfaces/LocalEvolution.lean`, the corrector `modeErrorCorrector` and the cutoff
`modeErrorCutoff` in `Interfaces/Profile.lean`, where (7.12) also uses the cutoff; their
smoothness and the oddness of the corrector and of its Laplacian are proved in
`FiniteRank/Corrections.lean`; the separated representation is
`FiniteRankData.HasSeparatedModes` (`Interfaces/SeparatedModes.lean`); the linearity of
half-plane streams is in `Stream/Linearity.lean`, that of the strain and of the
strain-free velocity in `Interfaces/Velocity.lean`. The corrector of the profile,
`poissonCorrector`, has the same lemmas in `Stability/PoissonError.lean` with the cutoff
`χ_ε̄`. The bounds of `S` are
`FiniteRankData.enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates` and
`FiniteRankData.enorm_sub_sum_localResidualTerm_mul_le`; the bound of a remainder at a point is
`FrozenProfile.badTermBound` (`Interfaces/ForcingBounds.lean`, applied term by term as in
`Stability/RemainderTables.lean`), on a pair of points `FrozenProfile.remainderHolderBound`
(`Interfaces/HolderBounds.lean`, with the path lemmas of `Stability/HolderLinear.lean`).

Later modules use the bounds of `R_loc`: `SplitHistory.IsSplit.dominates` and
`SplitHistory.IsSplit.holderNonlinear` (`Stability/FiniteRankStability.lean`) with the
coefficient bounds `c_m E_*` of `FiniteRankData.abs_coefficient_le`, and for 3D Euler
`IsBootstrapTime.abs_localResidualOperator_mul_decayWeight_le` and the Hölder comparison of
`EulerBlowup/Boundary/Stability/PlanarTables.lean` with `q c_m E_*` and the scaling lemmas.

## What stays open

Nothing beyond the hypotheses `FiniteRankData.HasSeparatedModes`, `SpaceTimeSpec`, the tables
`LocalEvolutionBounds` and the velocity certificates. The velocity certificates of index `2` are
global, as are the norms of `ε̂₁` in (5.95) as displayed; the sharper localized norms with which
Part I computes this term (Part II, Lemma 2.3 and Section 4.7) are not used. The tables of the
errors bound `ε̂_{m,1}` and its gradient, not the raw error `ε̂_m` or its jet; the proof
needs no more. It does not take as a hypothesis that `ε̂_{m,1}` vanishes to third order at the
origin: the velocity control of `ε̂₁` with the weight `φ_elli` is bounded from the tables alone
(`velocityControl_modeErrorSum_le`), so near the origin the tables must be small enough for that
weight.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.85)-(5.93) and Section 5.8.
* J. Chen and T. Y. Hou, *II: Rigorous numerics*, arXiv:2305.05660, Lemma 2.3.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter Asymptotics IncompressibleFlow PDE PDE.Common
  PDE.Analysis.Evolution
open PDE (laplacian laplacianWithin partialDerivWithin)
open scoped ENNReal Topology

set_option linter.missingDocs true

/-! ### The corrector `(x y³/6) χ_ε̂` -/

/-- The corrector `(x₁ x₂³/6) χ_ε̂` vanishes on the boundary. -/
theorem modeErrorCorrector_boundary (x₁ : ℝ) :
    modeErrorCorrector (horizontalBoundaryPoint x₁) = 0 := by
  simp [modeErrorCorrector]

/-- The corrector `(x₁ x₂³/6) χ_ε̂` vanishes outside the ball of radius `2 ν₂`, twice the outer
scale of the cutoff. -/
theorem modeErrorCorrector_eq_zero {x : ℝ^2} (hx : 2 * (modeErrorCutoffScale 1 : ℝ) < ‖x‖) :
    modeErrorCorrector x = 0 := by
  have hν := modeErrorCutoffScale_one_pos
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [sq_abs]
  by_cases h0 : (modeErrorCutoffScale 1 : ℝ) ≤ |x 0|
  · simp [modeErrorCorrector, modeErrorCutoff, nearCutoff_eq_zero hν h0]
  · by_cases h1 : (modeErrorCutoffScale 1 : ℝ) ≤ |x 1|
    · simp [modeErrorCorrector, modeErrorCutoff, nearCutoff_eq_zero hν h1]
    · exfalso
      rw [not_le] at h0 h1
      have a0 : x 0 ^ 2 < (modeErrorCutoffScale 1 : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
      have a1 : x 1 ^ 2 < (modeErrorCutoffScale 1 : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (x 1), sq_abs (x 1)]
      have h2 := mul_self_lt_mul_self (by linarith) hx
      nlinarith [mul_pos hν hν]

/-- The corrector `(x₁ x₂³/6) χ_ε̂` has compact support. -/
theorem hasCompactSupport_modeErrorCorrector : HasCompactSupport modeErrorCorrector :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) (2 * (modeErrorCutoffScale 1 : ℝ)))
    fun x hx ↦ modeErrorCorrector_eq_zero (by simpa using hx)

/-- The corrector `(x₁ x₂³/6) χ_ε̂` is the half-plane stream function of minus its Laplacian: it is
smooth, vanishes on the boundary, is odd in `x₁` and has compact support. -/
theorem isHalfPlaneStream_modeErrorCorrector :
    IsHalfPlaneStream (fun x ↦ -laplacian modeErrorCorrector x) modeErrorCorrector where
  contDiffOn := (contDiff_modeErrorCorrector.of_le (by simp)).contDiffOn
  poisson _ _ := rfl
  boundary := modeErrorCorrector_boundary
  odd x _ := modeErrorCorrector_coordinateReflection x
  growth := by
    have h := hasCompactSupport_iff_eventuallyEq.mp hasCompactSupport_modeErrorCorrector
    rw [coclosedCompact_eq_cocompact] at h
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [h.filter_mono inf_le_left] with y hy
    simpa using hy.symm

/-- The Laplacian of a function `C²` on the plane that is odd in `x₁` on the closed upper
half-plane is odd there. Proof: the Laplacian within the closed half-plane is odd
(`laplacianWithin_coordinateReflection_of_odd`) and equals the Laplacian at points where the
function is `C²`. -/
theorem laplacian_coordinateReflection_of_isTangentiallyOdd {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f)
    (ho : IsTangentiallyOdd f) {x : ℝ^2} (hx : 0 ≤ x 1) :
    laplacian f (coordinateReflection 0 x) = -laplacian f x := by
  have hs : ∀ y ∈ {y : ℝ^2 | 0 ≤ y 1}, coordinateReflection 0 y ∈ {y : ℝ^2 | 0 ≤ y 1} :=
    fun y hy ↦ by simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hy
  have hu : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have h := laplacianWithin_coordinateReflection_of_odd hs ho hu hf.contDiffOn hx
  rwa [laplacianWithin_eq_laplacian hf.contDiffAt hu (hs x hx),
    laplacianWithin_eq_laplacian hf.contDiffAt hu hx] at h

/-! ### Linearity -/

section Linearity

variable {ι : Type*} (s : Finset ι) (c : ι → ℝ)

/-- A finite combination of `Cⁿ` functions is `Cⁿ`. -/
theorem contDiff_sum_smul {n : WithTop ℕ∞} (Φ : ι → ℝ^2 → ℝ) (hΦ : ∀ k ∈ s, ContDiff ℝ n (Φ k)) :
    ContDiff ℝ n (∑ k ∈ s, c k • Φ k) := by
  have h : (∑ k ∈ s, c k • Φ k) = fun x ↦ ∑ k ∈ s, c k * Φ k x := by
    funext x
    simp [Finset.sum_apply]
  rw [h]
  exact ContDiff.sum fun k hk ↦ contDiff_const.mul (hΦ k hk)

/-- **Linearity of the Laplacian** on `C²` functions: `Δ(∑ₖ cₖ Φₖ) = ∑ₖ cₖ ΔΦₖ`. -/
theorem laplacian_sum_smul (Φ : ι → ℝ^2 → ℝ) (hΦ : ∀ k ∈ s, ContDiff ℝ 2 (Φ k)) (x : ℝ^2) :
    laplacian (∑ k ∈ s, c k • Φ k) x = ∑ k ∈ s, c k * laplacian (Φ k) x := by
  have h : (∑ k ∈ s, c k • Φ k) = fun y ↦ ∑ k ∈ s, c k * Φ k y := by
    funext y
    simp [Finset.sum_apply]
  rw [h, LaplacianEquation.laplacian_finsetSum s (f := fun k y ↦ c k * Φ k y)
    (fun k hk ↦ contDiff_const.mul (hΦ k hk)) x]
  exact Finset.sum_congr rfl fun k _ ↦ laplacian_const_smul (c k) (Φ k) x

/-- **Linearity of the mixed derivative at the origin** on functions `C²` on the closed upper
half-plane. Proof: it is minus the strain of the function (`streamStrain_sum_smul`). -/
theorem mixedDerivAtOrigin_sum_smul (Ψ : ι → ℝ^2 → ℝ)
    (hΨ : ∀ k ∈ s, ContDiffOn ℝ 2 (Ψ k) {x | 0 ≤ x 1}) :
    mixedDerivAtOrigin (∑ k ∈ s, c k • Ψ k) = ∑ k ∈ s, c k * mixedDerivAtOrigin (Ψ k) := by
  have h := streamStrain_sum_smul s c Ψ hΨ
  simp only [streamStrain, mul_neg, Finset.sum_neg_distrib, neg_inj] at h
  exact h

/-- **Linearity of the velocity remainder** on pairs of a vorticity and a stream function `C²` on
the closed upper half-plane: `f_A(∑ₖ cₖ ωₖ, ∑ₖ cₖ ψₖ) = ∑ₖ cₖ f_A(ωₖ, ψₖ)`. Proof: the
strain-free velocity is linear (`strainFreeVelocity_sum_smul`) and the functionals are linear. -/
theorem VelocityApproximation.remainder_sum_smul (A : VelocityApproximation) (ω ψ : ι → ℝ^2 → ℝ)
    (hψ : ∀ k ∈ s, ContDiffOn ℝ 2 (ψ k) {x | 0 ≤ x 1}) :
    A.remainder (∑ k ∈ s, c k • ω k) (∑ k ∈ s, c k • ψ k) =
      fun f x ↦ ∑ k ∈ s, c k * A.remainder (ω k) (ψ k) f x := by
  funext f x
  have hω : ∀ i, A.functional i (∑ k ∈ s, c k • ω k) = ∑ k ∈ s, c k * A.functional i (ω k) :=
    fun i ↦ by rw [map_sum]; simp only [map_smul, smul_eq_mul]
  simp only [VelocityApproximation.remainder, VelocityApproximation.approx,
    strainFreeVelocity_sum_smul s c ψ hψ, hω, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [sub_right_inj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Linearity of the action of the velocity remainder** on the state `G`:
`B_op(f_A(∑ₖ cₖ ωₖ, ∑ₖ cₖ ψₖ), 0, G) = ∑ₖ cₖ B_op(f_A(ωₖ, ψₖ), 0, G)`. -/
theorem velocityTerm_remainder_sum_smul (A : VelocityApproximation) (ω ψ : ι → ℝ^2 → ℝ)
    (hψ : ∀ k ∈ s, ContDiffOn ℝ 2 (ψ k) {x | 0 ≤ x 1}) (G : PerturbationState) :
    velocityTerm (A.remainder (∑ k ∈ s, c k • ω k) (∑ k ∈ s, c k • ψ k)) 0 G =
      ∑ k ∈ s, c k • velocityTerm (A.remainder (ω k) (ψ k)) 0 G := by
  have h := velocityTerm_sum_smul_left G s c (fun k ↦ A.remainder (ω k) (ψ k)) (fun _ ↦ 0)
  simp only [mul_zero, Finset.sum_const_zero] at h
  rw [A.remainder_sum_smul s c ω ψ hψ]
  exact h

/-- The action of the velocity remainder on the state `G` is additive:
`B_op(f_A(∑ₖ ωₖ, ∑ₖ ψₖ), 0, G) = ∑ₖ B_op(f_A(ωₖ, ψₖ), 0, G)`. -/
theorem velocityTerm_remainder_sum (A : VelocityApproximation) (ω ψ : ι → ℝ^2 → ℝ)
    (hψ : ∀ k ∈ s, ContDiffOn ℝ 2 (ψ k) {x | 0 ≤ x 1}) (G : PerturbationState) :
    velocityTerm (A.remainder (∑ k ∈ s, ω k) (∑ k ∈ s, ψ k)) 0 G =
      ∑ k ∈ s, velocityTerm (A.remainder (ω k) (ψ k)) 0 G := by
  simpa only [one_smul] using velocityTerm_remainder_sum_smul s (fun _ ↦ 1) A ω ψ hψ G

end Linearity

/-- The Duhamel integrand `s ↦ a(s) G(t - s)(x)` of a field separated at `x` is integrable on
`[0, t]`, for a coefficient continuous on `[0, t]`. Proof: off a countable set of times it is the
finite combination `∑ₖ a(s) φₖ(t - s) Hₖ(x)`, as in `integral_smul_eq_sum_smul` of PDEAtlas. -/
theorem intervalIntegrable_mul_of_isSeparatedAt {n : ℕ} {G : ℝ → ℝ^2 → ℝ} {x : ℝ^2}
    (h : IsSeparatedAt n G x) {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t)) :
    IntervalIntegrable (fun s ↦ a s * G (t - s) x) volume 0 t := by
  obtain ⟨N, φ, H, K, hK, hφ, -, hG⟩ := h
  have hK' : ((fun s ↦ t - s) ⁻¹' K).Countable := hK.preimage sub_right_injective
  have hsum : IntervalIntegrable (fun s ↦ ∑ k, a s * φ k (t - s) * H k x) volume 0 t := by
    have h := IntervalIntegrable.sum Finset.univ fun k _ ↦
      (intervalIntegrable_mul_comp_sub ht (hφ k t) ha).mul_const (H k x)
    convert h using 1
    funext s
    simp only [Finset.sum_apply]
  refine hsum.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hK'.ae_notMem volume] with s hs hst
  rw [uIoc_of_le ht] at hst
  show ∑ k, a s * φ k (t - s) * H k x = a s * G (t - s) x
  rw [hG.self_of_nhds (t - s) hs (sub_nonneg.2 hst.2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring

/-! ### The Poisson errors of the spatial fields -/

namespace FiniteRankData.SeparatedSolution

variable {D : FiniteRankData} (R : D.SeparatedSolution)

/-- The Poisson error `ω(G_{mk}) + ΔΦ_{mk}` of the spatial field `G_{mk}` with its numerical stream
function `Φ_{mk}`. -/
def fieldError (m : D.Mode) (k : Fin (R.size m)) (x : ℝ^2) : ℝ :=
  (R.field m k).omega x + laplacian (R.numericalStream m k) x

/-- The jet-corrected Poisson error `ε_{mk} - ∂_xy ε_{mk}(0) Δ((x y³/6) χ_ε̂)` of the spatial field
`G_{mk}`, Part I (5.92) field by field. -/
def fieldErrorRemainder (m : D.Mode) (k : Fin (R.size m)) (x : ℝ^2) : ℝ :=
  R.fieldError m k x - mixedDerivAtOrigin (R.fieldError m k) * laplacian modeErrorCorrector x

/-- The stream function `Ψ_{mk} - Φ_{mk} + ∂_xy ε_{mk}(0) (x y³/6) χ_ε̂` of the jet-corrected
Poisson error of the spatial field `G_{mk}`. -/
def fieldErrorStream (m : D.Mode) (k : Fin (R.size m)) (x : ℝ^2) : ℝ :=
  R.stream m k x - R.numericalStream m k x +
    mixedDerivAtOrigin (R.fieldError m k) * modeErrorCorrector x

/-- The Poisson error of a spatial field is `C²` when the field is `C³` and its numerical stream
is `C⁴`. -/
theorem contDiff_fieldError (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (m : D.Mode) (k : Fin (R.size m)) :
    ContDiff ℝ 2 (R.fieldError m k) :=
  ((h3 m k 0).of_le (by norm_num)).add ((h4 m k).coordinate_laplacian (by norm_num))

/-- **The Poisson error of a mode** is the combination of the Poisson errors of its spatial fields:
`ε̂_m(τ) = ∑ₖ φ_{mk}(τ) (ω(G_{mk}) + ΔΦ_{mk})`. -/
theorem modeError_eq (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (m : D.Mode) (τ : ℝ) :
    D.modeError m τ = ∑ k, R.coeff m k τ • R.fieldError m k := by
  funext x
  change (D.solution m τ).omega x + laplacian (D.numericalStream m τ) x = _
  rw [R.solution_eq, R.numericalStream_eq,
    laplacian_sum_smul _ _ _ (fun k _ ↦ (h4 m k).of_le (by norm_num)), PerturbationState.sum_omega]
  simp only [PerturbationState.smul_omega, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [fieldError]; ring

/-- The mixed derivative at the origin of the Poisson error of a mode is the combination of those
of its spatial fields. -/
theorem mixedDerivAtOrigin_modeError (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (m : D.Mode) (τ : ℝ) :
    mixedDerivAtOrigin (D.modeError m τ) =
      ∑ k, R.coeff m k τ * mixedDerivAtOrigin (R.fieldError m k) := by
  rw [R.modeError_eq h4 m τ]
  exact mixedDerivAtOrigin_sum_smul _ _ _ fun k _ ↦ (R.contDiff_fieldError h3 h4 m k).contDiffOn

/-- **The jet-corrected Poisson error of a mode** is the combination of those of its spatial
fields. -/
theorem modeErrorRemainder_eq (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (m : D.Mode) (τ : ℝ) :
    D.modeErrorRemainder m τ = ∑ k, R.coeff m k τ • R.fieldErrorRemainder m k := by
  funext x
  change D.modeError m τ x -
    mixedDerivAtOrigin (D.modeError m τ) * laplacian modeErrorCorrector x = _
  rw [R.mixedDerivAtOrigin_modeError h3 h4 m τ, R.modeError_eq h4 m τ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [fieldErrorRemainder]; ring

/-- **The stream of the jet-corrected Poisson error of a mode** is the combination of those of its
spatial fields. -/
theorem modeErrorRemainderStream_eq (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (m : D.Mode) (τ : ℝ) :
    D.modeErrorRemainderStream m τ = ∑ k, R.coeff m k τ • R.fieldErrorStream m k := by
  funext x
  change D.solutionStream m τ x - D.numericalStream m τ x +
    mixedDerivAtOrigin (D.modeError m τ) * modeErrorCorrector x = _
  rw [R.mixedDerivAtOrigin_modeError h3 h4 m τ, R.solutionStream_eq, R.numericalStream_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [fieldErrorStream]; ring

/-- **The stream of a corrected field error**: if `Ψ_{mk}` is the half-plane stream function of
the vorticity of `G_{mk}` and `Φ_{mk}` that of `-ΔΦ_{mk}`, then `fieldErrorStream` is the
half-plane stream function of `fieldErrorRemainder`. Proof: linearity of half-plane streams with
the corrector (`isHalfPlaneStream_modeErrorCorrector`). -/
theorem isHalfPlaneStream_fieldErrorRemainder
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) (m : D.Mode) (k : Fin (R.size m)) :
    IsHalfPlaneStream (R.fieldErrorRemainder m k) (R.fieldErrorStream m k) := by
  have e : R.fieldErrorStream m k = R.stream m k - R.numericalStream m k +
      mixedDerivAtOrigin (R.fieldError m k) • modeErrorCorrector := by
    funext x
    simp [fieldErrorStream]
  rw [e]
  refine (((hs m k).sub (hN m k)).add
    (isHalfPlaneStream_modeErrorCorrector.const_smul _)).congr_vorticity fun x _ ↦ ?_
  simp only [fieldErrorRemainder, fieldError, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

end FiniteRankData.SeparatedSolution

/-! ### The action of a velocity remainder on the profile -/

namespace FrozenProfile

variable (P : FrozenProfile) {A : VelocityApproximation} {v : VelocityBudget A}

/-- **The action of a velocity remainder on a segment** parallel to the axis `i`, Part I (5.39):
for a vorticity `ω` whose velocity control with the weight of index `k` of the certificates is at
most `E`, and `a`, `c` in the quadrant that differ only in the coordinate `i`,
`|δ(B_op(u_A(ω), W̄)ⱼ ψⱼ)(a, c)| ≤ remainderSegmentBound · |a_i - c_i|^{1/2}`. Proof: the product
estimate for each velocity quantity, with the Hölder and sup bounds of the velocity certificates
and the Hölder quotient of the coefficient `p_{j,f}`. -/
theorem abs_velocityTerm_remainder_mul_sub_le_segment (hv : VelocityCertificates A v)
    {ω ψ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd ω) (hψ : IsHalfPlaneStream ω ψ) (k : Fin 3)
    {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : ∀ f : VelocityComponent, velocityControl (v.supGamma k) f.holderSwitch
      (velocityNormWeight k) ω quadrant upperHalfPlane ≤ ENNReal.ofReal E)
    (j : Fin 3) (i : Fin 2) {a c : ℝ^2} (ha : a ∈ quadrant) (hc : c ∈ quadrant)
    (hac : ∀ l ≠ i, a l = c l) :
    |(velocityTerm (A.remainder ω ψ) 0 P.state).component j a * holderWeight j a -
        (velocityTerm (A.remainder ω ψ) 0 P.state).component j c * holderWeight j c| ≤
      P.remainderSegmentBound A v k j i a c E * |a i - c i| ^ (1 / 2 : ℝ) := by
  have hdist : dist a c = |a i - c i| := by
    rw [HolderSpace.dist_eq_dist_apply hac, Real.dist_eq]
  rw [P.velocityTerm_zero_state_mul_holderWeight _ j (ne_zero_of_mem_quadrant ha),
    P.velocityTerm_zero_state_mul_holderWeight _ j (ne_zero_of_mem_quadrant hc),
    remainderSegmentBound, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  set f := velocityComponents m
  have hp := HolderSpace.abs_sub_eq_holderQuotient_mul (α := 1 / 2)
    (f := P.nonlocalCoefficient j f) (x := a) (z := c)
  rw [hdist] at hp
  exact abs_mul_sub_mul_le_min
    (abs_weightedRemainder_sub_le hv hodd hψ f k hE0
      ((v.velocityControl_le_supGamma k ..).trans (hctrl f)) i ha hc hac) hp.le
    (abs_weightedRemainder_le hv hodd hψ f k hE0 (hctrl f) ha)
    (abs_weightedRemainder_le hv hodd hψ f k hE0 (hctrl f) hc)
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- **The action of a velocity remainder at a point**: under the same velocity control,
`|B_op(u_A(ω), W̄)ⱼ ψⱼ(a)| ≤ remainderSupBound` at every point `a` of the quadrant. Proof: the sup
bounds of the velocity certificates, term by term. -/
theorem abs_velocityTerm_remainder_mul_le (hv : VelocityCertificates A v) {ω ψ : ℝ^2 → ℝ}
    (hodd : IsTangentiallyOdd ω) (hψ : IsHalfPlaneStream ω ψ) (k : Fin 3) {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : ∀ f : VelocityComponent, velocityControl (v.supGamma k) f.holderSwitch
      (velocityNormWeight k) ω quadrant upperHalfPlane ≤ ENNReal.ofReal E)
    (j : Fin 3) {a : ℝ^2} (ha : a ∈ quadrant) :
    |(velocityTerm (A.remainder ω ψ) 0 P.state).component j a * holderWeight j a| ≤
      P.remainderSupBound A v k j a E := by
  rw [P.velocityTerm_zero_state_mul_holderWeight _ j (ne_zero_of_mem_quadrant ha),
    remainderSupBound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_weightedRemainder_le hv hodd hψ _ k hE0 (hctrl _) ha) (abs_nonneg _)

/-- **The two-point bound of the action of a velocity remainder**, Part I (5.40)-(5.42): under the
same velocity control, `|δ(B_op(u_A(ω), W̄)ⱼ ψⱼ)(x, z)| ≤ remainderHolderBound` for all `x`, `z` in
the quadrant. Proof: the paths through `(z₁, x₂)` and through `(x₁, z₂)` by the segment bound on
their two legs, and the sup bound at the two points by the triangle inequality, as
`abs_nonlocalSum_sub_le`. -/
theorem abs_velocityTerm_remainder_mul_sub_le (hv : VelocityCertificates A v)
    {ω ψ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd ω) (hψ : IsHalfPlaneStream ω ψ) (k : Fin 3)
    {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : ∀ f : VelocityComponent, velocityControl (v.supGamma k) f.holderSwitch
      (velocityNormWeight k) ω quadrant upperHalfPlane ≤ ENNReal.ofReal E)
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    |(velocityTerm (A.remainder ω ψ) 0 P.state).component j x * holderWeight j x -
        (velocityTerm (A.remainder ω ψ) 0 P.state).component j z * holderWeight j z| ≤
      P.remainderHolderBound A v k j x z E := by
  set F : ℝ^2 → ℝ := fun y ↦
    (velocityTerm (A.remainder ω ψ) 0 P.state).component j y * holderWeight j y
  change |F x - F z| ≤ _
  set w : ℝ^2 := !₂[z 0, x 1]
  set w' : ℝ^2 := !₂[x 0, z 1]
  have hw : w ∈ quadrant := ⟨by simpa [w] using hz.1, by simpa [w] using hx.2⟩
  have hw' : w' ∈ quadrant := ⟨by simpa [w'] using hx.1, by simpa [w'] using hz.2⟩
  have hxw : ∀ k ≠ (0 : Fin 2), x k = w k := by
    intro k hk; fin_cases k
    · exact absurd rfl hk
    · simp [w]
  have hwz : ∀ k ≠ (1 : Fin 2), w k = z k := by
    intro k hk; fin_cases k
    · simp [w]
    · exact absurd rfl hk
  have hxw' : ∀ k ≠ (1 : Fin 2), x k = w' k := by
    intro k hk; fin_cases k
    · simp [w']
    · exact absurd rfl hk
  have hw'z : ∀ k ≠ (0 : Fin 2), w' k = z k := by
    intro k hk; fin_cases k
    · exact absurd rfl hk
    · simp [w']
  have seg : ∀ (i : Fin 2) (a c : ℝ^2), a ∈ quadrant → c ∈ quadrant → (∀ l ≠ i, a l = c l) →
      |F a - F c| ≤ P.remainderSegmentBound A v k j i a c E * |a i - c i| ^ (1 / 2 : ℝ) :=
    fun i a c ha hc hac ↦
      P.abs_velocityTerm_remainder_mul_sub_le_segment hv hodd hψ k hE0 hctrl j i ha hc hac
  have sup : ∀ a ∈ quadrant, |F a| ≤ P.remainderSupBound A v k j a E :=
    fun a ha ↦ P.abs_velocityTerm_remainder_mul_le hv hodd hψ k hE0 hctrl j ha
  refine le_min (le_min ?_ ?_) ?_
  -- the path through the corner `(z₁, x₂)`
  · calc |F x - F z| ≤ |F x - F w| + |F w - F z| := abs_sub_le _ _ _
      _ ≤ P.remainderSegmentBound A v k j 0 x w E * |x 0 - w 0| ^ (1 / 2 : ℝ) +
            P.remainderSegmentBound A v k j 1 w z E * |w 1 - z 1| ^ (1 / 2 : ℝ) :=
          add_le_add (seg 0 x w hx hw hxw) (seg 1 w z hw hz hwz)
      _ = _ := by simp [w]
  -- the path through the corner `(x₁, z₂)`
  · calc |F x - F z| ≤ |F x - F w'| + |F w' - F z| := abs_sub_le _ _ _
      _ ≤ P.remainderSegmentBound A v k j 1 x w' E * |x 1 - w' 1| ^ (1 / 2 : ℝ) +
            P.remainderSegmentBound A v k j 0 w' z E * |w' 0 - z 0| ^ (1 / 2 : ℝ) :=
          add_le_add (seg 1 x w' hx hw' hxw') (seg 0 w' z hw' hz hw'z)
      _ = _ := by simp [w']
  -- the sup bound at the two points
  · exact (abs_sub _ _).trans (add_le_add (sup x hx) (sup z hz))

end FrozenProfile

/-! ### The assembled Poisson error `ε̂₁` -/

namespace FiniteRankData

variable {P : FrozenProfile} {D : FiniteRankData} {bs : SpaceTimeBudget D}

/-- **The jet-corrected Poisson error of a mode is odd** in `x₁` at every time `τ ≥ 0`: the
vorticity of `F̂_m(τ)` is odd (`SpaceTimeSpec.odd`), the numerical stream is odd and `C²`, so its
Laplacian is odd, and so is the Laplacian of the corrector. -/
theorem isTangentiallyOdd_modeErrorRemainder (hS : SpaceTimeSpec P D bs) (R : D.SeparatedSolution)
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) (m : D.Mode) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsTangentiallyOdd (D.modeErrorRemainder m τ) := by
  intro x hx
  have hΦ : ContDiff ℝ 2 (D.numericalStream m τ) := by
    rw [R.numericalStream_eq]
    exact contDiff_sum_smul _ _ _ fun k _ ↦ (h4 m k).of_le (by norm_num)
  have hΦo : IsTangentiallyOdd (D.numericalStream m τ) := by
    rw [R.numericalStream_eq]
    exact (IsHalfPlaneStream.sum _ fun k _ ↦ (hN m k).const_smul (R.coeff m k τ)).odd
  simp only [modeErrorRemainder, modeError, (hS.odd m τ hτ).1 x hx,
    laplacian_coordinateReflection_of_isTangentiallyOdd hΦ hΦo hx,
    laplacian_modeErrorCorrector_coordinateReflection]
  ring

/-- **The assembled Poisson error `ε̂₁(t)` is odd** in `x₁` at every time `t ≥ 0`. Proof: each
integrand is odd at the times `t - s ≥ 0`. -/
theorem isTangentiallyOdd_modeErrorSum (hS : SpaceTimeSpec P D bs) (R : D.SeparatedSolution)
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) (a : D.Mode → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsTangentiallyOdd (D.modeErrorSum a t) := by
  intro x hx
  simp only [modeErrorSum, Finset.sum_apply, streamDuhamel, ← Finset.sum_neg_distrib,
    ← intervalIntegral.integral_neg]
  refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  have hτ : 0 ≤ t - s := by linarith [hs.2]
  simp only [isTangentiallyOdd_modeErrorRemainder hS R h4 hN m hτ x hx, mul_neg]

namespace SeparatedSolution

variable (R : D.SeparatedSolution)

/-- The assembled Poisson error is the combination of the corrected field errors with the
coefficients `∫₀ᵗ a_m(r) φ_{mk}(t - r) dr`, for coefficients continuous on `[0, t]`. -/
theorem modeErrorSum_eq (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    D.modeErrorSum a t = ∑ m, ∑ k, R.remainderCoeff a m k t • R.fieldErrorRemainder m k := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show D.modeErrorRemainder m = fun τ ↦ ∑ k, R.coeff m k τ • R.fieldErrorRemainder m k from
    funext (R.modeErrorRemainder_eq h3 h4 m)]
  exact streamDuhamel_sum_smul _ _ _ _ fun k _ ↦ intervalIntegrable_mul_kernel ht
    (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) (hc m)

/-- The stream of the assembled Poisson error is the combination of the streams of the corrected
field errors, for coefficients continuous on `[0, t]`. -/
theorem modeErrorSumStream_eq (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    D.modeErrorSumStream a t = ∑ m, ∑ k, R.remainderCoeff a m k t • R.fieldErrorStream m k := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show D.modeErrorRemainderStream m = fun τ ↦ ∑ k, R.coeff m k τ • R.fieldErrorStream m k from
    funext (R.modeErrorRemainderStream_eq h3 h4 m)]
  exact streamDuhamel_sum_smul _ _ _ _ fun k _ ↦ intervalIntegrable_mul_kernel ht
    (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) (hc m)

/-- **The stream of the assembled Poisson error**: `modeErrorSumStream a t` is the half-plane
stream function of `ε̂₁(t) = modeErrorSum a t`, for coefficients continuous on `[0, t]`. -/
theorem isHalfPlaneStream_modeErrorSum (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    IsHalfPlaneStream (D.modeErrorSum a t) (D.modeErrorSumStream a t) := by
  rw [R.modeErrorSum_eq h3 h4 ht hc, R.modeErrorSumStream_eq h3 h4 ht hc]
  exact IsHalfPlaneStream.sum _ fun m _ ↦ IsHalfPlaneStream.sum _ fun k _ ↦
    (R.isHalfPlaneStream_fieldErrorRemainder hs hN m k).const_smul _

/-! ### The velocity part `V` and `R_loc` -/

/-- **The velocity part of a mode** is the combination of the actions on the profile of the
velocity remainders of its corrected field errors:
`V_m(τ) = ∑ₖ φ_{mk}(τ) B_op(u_A(ε_{mk,1}), W̄)`. -/
theorem modeErrorVelocity_eq (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) (m : D.Mode) (τ : ℝ) :
    P.modeErrorVelocity D m τ = ∑ k, R.coeff m k τ •
      velocityTerm (D.approx.remainder (R.fieldErrorRemainder m k) (R.fieldErrorStream m k)) 0
        P.state := by
  rw [FrozenProfile.modeErrorVelocity, R.modeErrorRemainder_eq h3 h4 m τ,
    R.modeErrorRemainderStream_eq h3 h4 m τ]
  exact velocityTerm_remainder_sum_smul Finset.univ (fun k ↦ R.coeff m k τ) D.approx
    (R.fieldErrorRemainder m) (R.fieldErrorStream m)
    (fun k _ ↦ (R.isHalfPlaneStream_fieldErrorRemainder hs hN m k).contDiffOn) P.state

/-- The Duhamel integrand of the velocity part of a mode is integrable on `[0, t]`, for a
coefficient continuous on `[0, t]`. -/
theorem intervalIntegrable_modeErrorVelocity
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t))
    (m : D.Mode) (j : Fin 3) (x : ℝ^2) :
    IntervalIntegrable (fun s ↦ a s * (P.modeErrorVelocity D m (t - s)).component j x)
      volume 0 t := by
  simp only [R.modeErrorVelocity_eq h3 h4 hs hN, PerturbationState.sum_component,
    Finset.sum_apply, PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← mul_assoc]
  have h := IntervalIntegrable.sum Finset.univ fun k _ ↦
    (intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) ha).mul_const
        ((velocityTerm (D.approx.remainder (R.fieldErrorRemainder m k) (R.fieldErrorStream m k)) 0
          P.state).component j x)
  convert h using 1
  funext s
  simp only [Finset.sum_apply]

/-- **The velocity part of the assembled error**:
`∑_m ∫₀ᵗ a_m(s) V_m(t - s) ds = B_op(u_A(ε̂₁(t)), W̄)`, for coefficients continuous on `[0, t]`.
Proof: each `V_m` is a combination of the actions of the corrected field errors
(`modeErrorVelocity_eq`), whose Duhamel integrals have the coefficients of `modeErrorSum_eq`, and
the action of the velocity remainder is linear. -/
theorem sum_duhamel_modeErrorVelocity (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    ∑ m, duhamel (a m) (P.modeErrorVelocity D m) t =
      velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0
        P.state := by
  have hS : ∀ m, IsHalfPlaneStream (∑ k, R.remainderCoeff a m k t • R.fieldErrorRemainder m k)
      (∑ k, R.remainderCoeff a m k t • R.fieldErrorStream m k) := fun m ↦
    IsHalfPlaneStream.sum _ fun k _ ↦
      (R.isHalfPlaneStream_fieldErrorRemainder hs hN m k).const_smul _
  rw [R.modeErrorSum_eq h3 h4 ht hc, R.modeErrorSumStream_eq h3 h4 ht hc,
    velocityTerm_remainder_sum Finset.univ D.approx
      (fun m ↦ ∑ k, R.remainderCoeff a m k t • R.fieldErrorRemainder m k)
      (fun m ↦ ∑ k, R.remainderCoeff a m k t • R.fieldErrorStream m k)
      (fun m _ ↦ (hS m).contDiffOn) P.state]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [velocityTerm_remainder_sum_smul Finset.univ (fun k ↦ R.remainderCoeff a m k t) D.approx
      (R.fieldErrorRemainder m) (R.fieldErrorStream m)
      (fun k _ ↦ (R.isHalfPlaneStream_fieldErrorRemainder hs hN m k).contDiffOn) P.state,
    show P.modeErrorVelocity D m = fun τ ↦ ∑ k, R.coeff m k τ • velocityTerm
      (D.approx.remainder (R.fieldErrorRemainder m k) (R.fieldErrorStream m k)) 0 P.state from
      funext (R.modeErrorVelocity_eq h3 h4 hs hN m)]
  exact duhamel_sum_smul _ _ _ _ fun k _ ↦ intervalIntegrable_mul_kernel ht
    (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) (hc m)

/-- **`R_loc` from the densities of (5.87)**, Part I (5.86)-(5.90) and Section 5.8: at every point
of the quadrant, the local residual operator of the finite-rank part is the sum over the modes of
the contributions with the densities `R^p_m = R_loc(F̂_m) + V_m` of the tables, minus the velocity
part `B_op(u_A(ε̂₁(t)), W̄)` of the assembled Poisson error. Proof:
`localResidualOperator_residualOperator` with the local evolution residuals and
`sum_duhamel_modeErrorVelocity`; at the points of the quadrant the Duhamel integrands of `R^p_m`
and of `V_m` are integrable (`LocalEvolutionSpec.separated`,
`intervalIntegrable_modeErrorVelocity`). -/
theorem localResidualOperator_residualOperator_eq_sub (hP : P.Spec) (hL : LocalEvolutionSpec P D)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    (P.localResidualOperator (residualOperator P D a t)
        (∑ m, duhamel (a m) (D.solution m) t)).component j x =
      (∑ m, D.localResidualTerm P a (P.numericalResidual D) m t).component j x -
        (velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0
          P.state).component j x := by
  rw [R.localResidualOperator_residualOperator hP (fun m k j ↦ (h3 m k j).contDiffOn) hE ht hc j x,
    ← R.sum_duhamel_modeErrorVelocity h3 h4 hs hN ht hc]
  simp only [PerturbationState.sum_component, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hRp : IntervalIntegrable (fun s ↦ a m s * (P.numericalResidual D m (t - s)).component j x)
      volume 0 t := intervalIntegrable_mul_of_isSeparatedAt (hL.separated m j x hx) ht (hc m)
  have hV := R.intervalIntegrable_modeErrorVelocity (P := P) h3 h4 hs hN ht (hc m) m j x
  have hsplit : (∫ s in 0..t, a m s * (P.numericalResidual D m (t - s)).component j x) -
      ∫ s in 0..t, a m s * (P.modeErrorVelocity D m (t - s)).component j x =
      ∫ s in 0..t, a m s *
        (P.localEvolutionResidual (D.solution m) (D.solutionStream m) (t - s)).component j x := by
    rw [← intervalIntegral.integral_sub hRp hV]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [FrozenProfile.numericalResidual, PerturbationState.add_component, Pi.add_apply]
    ring
  simp only [localResidualTerm_component, duhamel_component, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← hsplit]
  ring

/-! ### The velocity control of `ε̂₁` -/

/-- A corrected field error is `C²` when the field is `C³` and its numerical stream is `C⁴`. -/
theorem contDiff_fieldErrorRemainder (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (m : D.Mode) (k : Fin (R.size m)) :
    ContDiff ℝ 2 (R.fieldErrorRemainder m k) := by
  change ContDiff ℝ 2 (fun x ↦ R.fieldError m k x -
    mixedDerivAtOrigin (R.fieldError m k) * laplacian modeErrorCorrector x)
  exact (R.contDiff_fieldError h3 h4 m k).sub
    (contDiff_const.mul contDiff_laplacian_modeErrorCorrector)

/-- The assembled Poisson error is `C²`, for coefficients continuous on `[0, t]`. -/
theorem contDiff_modeErrorSum (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    ContDiff ℝ 2 (D.modeErrorSum a t) := by
  rw [R.modeErrorSum_eq h3 h4 ht hc,
    show (∑ m, ∑ k, R.remainderCoeff a m k t • R.fieldErrorRemainder m k) =
      fun y ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * R.fieldErrorRemainder m k y from by
        funext y
        simp [Finset.sum_apply]]
  exact ContDiff.sum fun m _ ↦ ContDiff.sum fun k _ ↦
    contDiff_const.mul (R.contDiff_fieldErrorRemainder h3 h4 m k)

/-- **The pointwise envelopes of `ε̂₁`**, Part I, Section 5.8: for coefficients `|a_m| ≤ C_m` on
`[0, t]`, at every point of the open upper half-plane the derivative of order `k ≤ 1` of the
assembled Poisson error is at most `∑_m C_m ∫₀^∞ |∇ᵏε̂_{m,1}(τ)(x)| dτ`, with the tables of
`LocalEvolutionBounds.modeError_le`. Proof: each `ε̂_{m,1}` is a combination of the corrected
field errors, so the derivative passes under the time integral
(`PDE.Analysis.Evolution.enorm_iteratedFDeriv_integral_smul_le` of PDEAtlas). -/
theorem enorm_iteratedFDeriv_modeErrorSum_le {bL : LocalEvolutionBudget D}
    (hL : LocalEvolutionBounds P D bL) (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) {C : D.Mode → ℝ} (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (k : Fin 2) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    ‖iteratedFDeriv ℝ k (D.modeErrorSum a t) x‖ₑ ≤ bL.modeErrorEnvelope C k x := by
  have hG : ∀ m, ∀ τ ∉ (∅ : Set ℝ), 0 ≤ τ → ∀ y ∈ (univ : Set (ℝ^2)),
      D.modeErrorRemainder m τ y = ∑ i, R.coeff m i τ • R.fieldErrorRemainder m i y :=
    fun m τ _ _ y _ ↦ by rw [R.modeErrorRemainder_eq h3 h4 m τ, Finset.sum_apply]; rfl
  have hH : ∀ m i, ContDiffAt ℝ k (R.fieldErrorRemainder m i) x := fun m i ↦
    ((R.contDiff_fieldErrorRemainder h3 h4 m i).of_le (by exact_mod_cast k.isLt.le)).contDiffAt
  have hint : ∀ m i, IntervalIntegrable (fun s ↦ a m s * R.coeff m i (t - s)) volume 0 t :=
    fun m i ↦ intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m i t)
      (R.bounded_coeff m i t) (hc m)
  unfold modeErrorSum LocalEvolutionBudget.modeErrorEnvelope
  rw [iteratedFDeriv_sum_apply (f := fun m ↦ streamDuhamel (a m) (D.modeErrorRemainder m) t)
    fun m _ ↦ PDE.Analysis.Evolution.contDiffAt_integral_smul ht countable_empty univ_mem
      (hG m) (hH m) (hint m)]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  exact (PDE.Analysis.Evolution.enorm_iteratedFDeriv_integral_smul_le ht countable_empty univ_mem
    (hG m) (hH m) (hint m) (hC m)).trans (mul_le_mul' le_rfl (hL.modeError_le m k x hx))

/-- **The velocity control of `ε̂₁`**, Part I, Section 5.8 with Part II, Lemma 2.3: for coefficients
`|a_m| ≤ C_m` on `[0, t]` and a switch `s ≤ 1`, the control
`max(‖ε̂₁ φ_elli‖_{L∞(ℝ²₊₊)}, s max_i γ_i [ε̂₁ ψ₁]_{C^{1/2}_{x_i}(ℝ²₊)})` of the assembled Poisson
error is at most `modeErrorControl γ C`. Proof: the envelopes of `ε̂₁` and of its gradient
(`enorm_iteratedFDeriv_modeErrorSum_le`) and the two-point bound of a product by the mean value
theorem (`enorm_sub_mul_le_twoPointBound`) on the segment, which stays in the open upper
half-plane. -/
theorem velocityControl_modeErrorSum_le {bL : LocalEvolutionBudget D}
    (hL : LocalEvolutionBounds P D bL) (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) {C : D.Mode → ℝ} (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (γ : Fin 2 → ℝ) {s : ℝ≥0∞} (hs1 : s ≤ 1) :
    velocityControl γ s (velocityNormWeight 2) (D.modeErrorSum a t) quadrant upperHalfPlane ≤
      bL.modeErrorControl γ C := by
  have h0 : ∀ y ∈ upperHalfPlane, ‖D.modeErrorSum a t y‖ₑ ≤ bL.modeErrorEnvelope C 0 y := by
    intro y hy
    have h := R.enorm_iteratedFDeriv_modeErrorSum_le hL h3 h4 ht hC hc 0 hy
    rwa [show ((0 : Fin 2) : ℕ) = 0 from rfl, ← ofReal_norm, norm_iteratedFDeriv_zero,
      ofReal_norm] at h
  have h1 : ∀ y ∈ upperHalfPlane,
      ‖fderiv ℝ (D.modeErrorSum a t) y‖ₑ ≤ bL.modeErrorEnvelope C 1 y := by
    intro y hy
    have h := R.enorm_iteratedFDeriv_modeErrorSum_le hL h3 h4 ht hC hc 1 hy
    rwa [show ((1 : Fin 2) : ℕ) = 1 from rfl, ← ofReal_norm, norm_iteratedFDeriv_one,
      ofReal_norm] at h
  have hd := (R.contDiff_modeErrorSum h3 h4 ht hc).differentiable (by norm_num)
  unfold velocityControl LocalEvolutionBudget.modeErrorControl supNormOn
  refine max_le_max ?_ ?_
  · refine iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx ?_
    rw [eNorm_mul, mul_comm]
    exact mul_le_mul' le_rfl (h0 x hx.2)
  refine (mul_le_mul' hs1 le_rfl).trans ((one_mul _).le.trans (iSup_mono fun i ↦
    mul_le_mul' le_rfl ?_))
  unfold HolderSpace.directionalSeminorm
  refine iSup₂_mono fun x hx ↦ iSup₂_mono fun z hz ↦ iSup_mono fun _ ↦
    ENNReal.div_le_div_right ?_ _
  have hseg : segment ℝ x z ⊆ upperHalfPlane := convex_upperHalfPlane.segment_subset hx hz
  rw [eDist_eq_eNorm_sub]
  refine enorm_sub_mul_le_twoPointBound (fun y _ ↦ hd y) (fun y hy ↦ ?_)
    (fun y hy ↦ h0 y (hseg hy)) (fun y hy ↦ h1 y (hseg hy))
  refine differentiableAt_holderWeight 0 ?_
  rintro rfl
  simpa [upperHalfPlane, coordinateUpperHalfSpace] using hseg hy

/-! ### The bounds of `V` and of `R_loc` -/

/-- **The pointwise bound of `V`**, Part I, Section 5.8 with Part II, Lemma 2.3: for coefficients
`|a_m| ≤ C_m` on `[0, t]` with `modeErrorControl γ C ≤ E_ε`, at every point of the quadrant
`|B_op(u_A(ε̂₁(t)), W̄)ⱼ| φⱼ` is at most the bound `badTermBound` of the bad terms without the
coupling, with the sup tables `max(C_{f,∞}(φ_elli), 0) E_ε` of the velocity remainders. Proof: the
velocity control of `ε̂₁` (`velocityControl_modeErrorSum_le`) and the sup certificates with the
weight `φ_elli`, term by term (`FrozenProfile.abs_velocityTerm_mul_le`). -/
theorem abs_velocityTerm_modeErrorSum_mul_le (hS : SpaceTimeSpec P D bs)
    {bL : LocalEvolutionBudget D} (hL : LocalEvolutionBounds P D bL)
    {v : VelocityBudget D.approx} (hv : VelocityCertificates D.approx v)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    {Eε : ℝ} (hE0 : 0 ≤ Eε) (hEε : bL.modeErrorControl v.gamma C ≤ ENNReal.ofReal Eε)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    |(velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0
        P.state).component j x| * decayWeight j x ≤
      P.badTermBound (decayWeight j) 0 (fun f ↦ max (v.sup f 2 x) 0 * Eε) j x :=
  P.abs_velocityTerm_mul_le _ hx (decayWeight_pos j hx).le
    (fun f ↦ abs_supWeightedRemainder_le hv (isTangentiallyOdd_modeErrorSum hS R h4 hN a ht)
      (R.isHalfPlaneStream_modeErrorSum h3 h4 hs hN ht hc) f 2 hE0
      ((R.velocityControl_modeErrorSum_le hL h3 h4 ht hC hc v.gamma
        f.holderSwitch_le_one).trans hEε) hx) j

/-- **The two-point bound of `V`**, Part I, Section 5.8 with (5.40)-(5.42): under the same
hypotheses, `|δ(B_op(u_A(ε̂₁(t)), W̄)ⱼ ψⱼ)(x, z)|` is at most `remainderHolderBound` with the weight
`φ_elli` (index `2`) and the level `E_ε`, for all `x`, `z` in the quadrant. Proof:
`FrozenProfile.abs_velocityTerm_remainder_mul_sub_le` with the velocity control of `ε̂₁`. -/
theorem abs_velocityTerm_modeErrorSum_mul_sub_le (hS : SpaceTimeSpec P D bs)
    {bL : LocalEvolutionBudget D} (hL : LocalEvolutionBounds P D bL)
    {v : VelocityBudget D.approx} (hv : VelocityCertificates D.approx v)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    {Eε : ℝ} (hE0 : 0 ≤ Eε) (hEε : bL.modeErrorControl v.gamma C ≤ ENNReal.ofReal Eε)
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    |(velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0
          P.state).component j x * holderWeight j x -
        (velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0
          P.state).component j z * holderWeight j z| ≤
      P.remainderHolderBound D.approx v 2 j x z Eε :=
  P.abs_velocityTerm_remainder_mul_sub_le hv (isTangentiallyOdd_modeErrorSum hS R h4 hN a ht)
    (R.isHalfPlaneStream_modeErrorSum h3 h4 hs hN ht hc) 2 hE0
    (fun f ↦ (R.velocityControl_modeErrorSum_le hL h3 h4 ht hC hc v.gamma
      f.holderSwitch_le_one).trans hEε) j hx hz

/-- **The weighted bound of `R_loc` at a point**, Part I (5.90) and Section 5.8: for coefficients
`|a_m| ≤ C_m` on `[0, t]`, continuous there, with `modeErrorControl γ C ≤ E_ε`, at every point of
the quadrant `|R_loc,j| φⱼ` is at most `φⱼ` times the envelope of order zero of the densities
`R^p_m` at the coefficient bounds `C`, plus the pointwise bound of `V`. Proof: `R_loc = S - V`
(`localResidualOperator_residualOperator_eq_sub`), the envelope of `S`
(`enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates`) and the bound of `V`
(`abs_velocityTerm_modeErrorSum_mul_le`). -/
theorem abs_localResidualOperator_mul_le (hP : P.Spec) {strainDamping : ℝ}
    (hb : SpaceTimeCertificates P D strainDamping bs) {bL : LocalEvolutionBudget D}
    (hL : LocalEvolutionCertificates P D bL) {v : VelocityBudget D.approx}
    (hv : VelocityCertificates D.approx v)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    {Eε : ℝ} (hE0 : 0 ≤ Eε) (hEε : bL.modeErrorControl v.gamma C ≤ ENNReal.ofReal Eε)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    ENNReal.ofReal (|(P.localResidualOperator (residualOperator P D a t)
        (D.duhamelSum a t)).component j x| * decayWeight j x) ≤
      ENNReal.ofReal (decayWeight j x) * bL.envelope C 0 j x +
        ENNReal.ofReal
          (P.badTermBound (decayWeight j) 0 (fun f ↦ max (v.sup f 2 x) 0 * Eε) j x) := by
  have hρ := (decayWeight_pos j hx).le
  have hS := enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates hb hL ht hC hc 0 j hx
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, ← ofReal_norm, norm_iteratedFDeriv_zero,
    Real.norm_eq_abs] at hS
  have hV := R.abs_velocityTerm_modeErrorSum_mul_le hb.toSpaceTimeSpec hL.toLocalEvolutionBounds hv
    h3 h4 hs hN ht hC hc hE0 hEε j hx
  rw [duhamelSum, R.localResidualOperator_residualOperator_eq_sub hP hL.toLocalEvolutionSpec h3 h4
    hs hN hb.hasWeakEvolution ht hc j hx]
  set s := (∑ m, D.localResidualTerm P a (P.numericalResidual D) m t).component j x
  set w := (velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0
    P.state).component j x
  calc ENNReal.ofReal (|s - w| * decayWeight j x) ≤
        ENNReal.ofReal (decayWeight j x * |s| + |w| * decayWeight j x) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (abs_sub s w) hρ
        linarith
    _ ≤ ENNReal.ofReal (decayWeight j x * |s|) + ENNReal.ofReal (|w| * decayWeight j x) :=
        ENNReal.ofReal_add_le
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hρ]
        exact add_le_add (mul_le_mul' le_rfl hS) (ENNReal.ofReal_le_ofReal hV)

/-- **The weighted two-point bound of `R_loc`**, Part I, Section 5.8 with the method of Part II,
Appendix E: under the same hypotheses, for every pair whose segment lies in the quadrant,
`|R_loc,j ψⱼ(x) - R_loc,j ψⱼ(z)|` is at most the increment of the local evolution budget at the
coefficient bounds `C`, the bound of `S` by the values at the two points and by the mean value
theorem, plus the two-point bound of `V`. Proof: `R_loc = S - V` at the two points, the increment
of `S` (`enorm_sub_sum_localResidualTerm_mul_le`) and `abs_velocityTerm_modeErrorSum_mul_sub_le`. -/
theorem enorm_sub_localResidualOperator_mul_le (hP : P.Spec) {strainDamping : ℝ}
    (hb : SpaceTimeCertificates P D strainDamping bs) {bL : LocalEvolutionBudget D}
    (hL : LocalEvolutionCertificates P D bL) {v : VelocityBudget D.approx}
    (hv : VelocityCertificates D.approx v)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    {Eε : ℝ} (hE0 : 0 ≤ Eε) (hEε : bL.modeErrorControl v.gamma C ≤ ENNReal.ofReal Eε)
    (j : Fin 3) {x z : ℝ^2} (hseg : segment ℝ x z ⊆ quadrant) :
    ‖(P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)).component j x *
          holderWeight j x -
        (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)).component j z *
          holderWeight j z‖ₑ ≤
      bL.increment C (holderWeight j) j x z +
        ENNReal.ofReal (P.remainderHolderBound D.approx v 2 j x z Eε) := by
  have hx := hseg (left_mem_segment ℝ x z)
  have hz := hseg (right_mem_segment ℝ x z)
  have hS := enorm_sub_sum_localResidualTerm_mul_le hb hL ht hC hc j hseg
    (fun y hy ↦ differentiableAt_holderWeight j (ne_zero_of_mem_quadrant (hseg hy)))
  have hV := R.abs_velocityTerm_modeErrorSum_mul_sub_le hb.toSpaceTimeSpec
    hL.toLocalEvolutionBounds hv h3 h4 hs hN ht hC hc hE0 hEε j hx hz
  rw [duhamelSum, R.localResidualOperator_residualOperator_eq_sub hP hL.toLocalEvolutionSpec h3 h4
      hs hN hb.hasWeakEvolution ht hc j hx,
    R.localResidualOperator_residualOperator_eq_sub hP hL.toLocalEvolutionSpec h3 h4
      hs hN hb.hasWeakEvolution ht hc j hz]
  set S := (∑ m, D.localResidualTerm P a (P.numericalResidual D) m t).component j
  set V := (velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0
    P.state).component j
  rw [show (S x - V x) * holderWeight j x - (S z - V z) * holderWeight j z =
      (S x * holderWeight j x - S z * holderWeight j z) -
        (V x * holderWeight j x - V z * holderWeight j z) by ring]
  refine eNorm_sub_le.trans (add_le_add hS ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hV

end SeparatedSolution

end FiniteRankData

/-! ### Scaling of the bounds -/

namespace FrozenProfile

variable (P : FrozenProfile) {A : VelocityApproximation} {v : VelocityBudget A}

/-- The bound `badTermBound` without the coupling is linear in the bounds of the velocity
remainders: with the bounds `K_f (q E)` it is `q` times the bound with `K_f E`. The 3D Euler
estimates use it for the coefficient bounds `q c_m E_*`. -/
theorem badTermBound_zero_mul (ρ : ℝ^2 → ℝ) (K : VelocityComponent → ℝ) (q E : ℝ) (i : Fin 3)
    (x : ℝ^2) :
    P.badTermBound ρ 0 (fun f ↦ K f * (q * E)) i x =
      q * P.badTermBound ρ 0 (fun f ↦ K f * E) i x := by
  fin_cases i <;> simp [badTermBound] <;> ring

/-- The leg bound is linear in the level `E`: for `q ≥ 0`, at the level `q E` it is `q` times the
bound at `E`. -/
theorem remainderLegBound_mul {q : ℝ} (hq : 0 ≤ q) (k j : Fin 3) (f : VelocityComponent)
    (i : Fin 2) (a c : ℝ^2) (E : ℝ) :
    P.remainderLegBound A v k j f i a c (q * E) = q * P.remainderLegBound A v k j f i a c E := by
  simp only [remainderLegBound]
  rw [mul_min_of_nonneg _ _ hq]
  congr 1 <;> ring

/-- The segment bound is linear in the level `E ≥ 0`. -/
theorem remainderSegmentBound_mul {q : ℝ} (hq : 0 ≤ q) (k j : Fin 3) (i : Fin 2) (a c : ℝ^2)
    (E : ℝ) :
    P.remainderSegmentBound A v k j i a c (q * E) =
      q * P.remainderSegmentBound A v k j i a c E := by
  simp only [remainderSegmentBound, P.remainderLegBound_mul hq, Finset.mul_sum]

/-- The sup-norm bound is linear in the level `E`. -/
theorem remainderSupBound_mul (k j : Fin 3) (a : ℝ^2) (q E : ℝ) :
    P.remainderSupBound A v k j a (q * E) = q * P.remainderSupBound A v k j a E := by
  simp only [remainderSupBound, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The two-point bound `remainderHolderBound` is linear in the level `E`: for `q ≥ 0`, at the
level `q E` it is `q` times the bound at `E`. The 3D Euler estimates use it for the coefficient
bounds `q c_m E_*`. -/
theorem remainderHolderBound_mul {q : ℝ} (hq : 0 ≤ q) (k j : Fin 3) (x z : ℝ^2) (E : ℝ) :
    P.remainderHolderBound A v k j x z (q * E) = q * P.remainderHolderBound A v k j x z E := by
  simp only [remainderHolderBound, P.remainderSegmentBound_mul hq, P.remainderSupBound_mul,
    mul_assoc, ← mul_add, mul_min_of_nonneg _ _ hq]

end FrozenProfile

namespace LocalEvolutionBudget

variable {D : FiniteRankData} (b : LocalEvolutionBudget D)

/-- The envelope of the Poisson errors of the modes is linear in the coefficient bounds: scaling
every `C_m` by `q ≥ 0` scales it by `q`. -/
theorem modeErrorEnvelope_const_mul {q : ℝ} (hq : 0 ≤ q) (C : D.Mode → ℝ) (k : Fin 2)
    (x : ℝ^2) :
    b.modeErrorEnvelope (fun m ↦ q * C m) k x = ENNReal.ofReal q * b.modeErrorEnvelope C k x := by
  simp only [modeErrorEnvelope, ENNReal.ofReal_mul hq, mul_assoc, Finset.mul_sum]

/-- The bound of the velocity control of `ε̂₁` is linear in the coefficient bounds: scaling every
`C_m` by `q ≥ 0` scales it by `q`. The 3D Euler estimates use it for the coefficient bounds
`q c_m E_*`. -/
theorem modeErrorControl_const_mul {q : ℝ} (hq : 0 ≤ q) (γ : Fin 2 → ℝ) (C : D.Mode → ℝ) :
    b.modeErrorControl γ (fun m ↦ q * C m) = ENNReal.ofReal q * b.modeErrorControl γ C := by
  have e : ∀ (u : ℝ≥0∞) (k : Fin 2) (y : ℝ^2), u * b.modeErrorEnvelope (fun m ↦ q * C m) k y =
      ENNReal.ofReal q * (u * b.modeErrorEnvelope C k y) := fun u k y ↦ by
    rw [b.modeErrorEnvelope_const_mul hq]
    ring
  have e₂ : ∀ x z : ℝ^2, twoPointBound (holderWeight 0)
      (b.modeErrorEnvelope (fun m ↦ q * C m) 0) (b.modeErrorEnvelope (fun m ↦ q * C m) 1) x z =
      ENNReal.ofReal q * twoPointBound (holderWeight 0) (b.modeErrorEnvelope C 0)
        (b.modeErrorEnvelope C 1) x z := fun x z ↦ by
    simp only [twoPointBound, e, ← mul_add, ← ENNReal.mul_iSup]
    rw [mul_left_comm ‖x - z‖ₑ, mul_min_of_nonneg _ _ zero_le]
  have e₃ : ∀ u w : ℝ≥0∞, u * (ENNReal.ofReal q * w) = ENNReal.ofReal q * (u * w) :=
    fun u w ↦ mul_left_comm u _ w
  simp only [modeErrorControl, e, e₂, mul_div_assoc, e₃, ← ENNReal.mul_iSup]
  exact (mul_max_of_nonneg _ _ zero_le).symm

end LocalEvolutionBudget

end Boussinesq.BoundaryBlowup
