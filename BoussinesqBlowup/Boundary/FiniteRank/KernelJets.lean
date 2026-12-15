/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.ModeJets
public import BoussinesqBlowup.Boundary.FiniteRank.RangeJets
public import BoussinesqBlowup.Boundary.FiniteRank.Evolution
public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import BoussinesqBlowup.Boundary.Stream.Linearity
public import BoussinesqBlowup.Boundary.FiniteRank.Corrections
import Upstream.PDEAtlas.Analysis.Scalar.Powers.StrictOrder
import PDE.FDeriv.Calculus
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import BoussinesqBlowup.Boundary.FiniteRank.Amplitudes
import BoussinesqBlowup.Boundary.FiniteRank.Regularity
import BoussinesqBlowup.Boundary.Stream.DecayingStream
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The second-order jets of the approximate space-time solutions

## Motivation

How do the second-order jets at the origin of the approximate space-time solutions `F̂_m` of the
modes depend on time? This module proves the three facts about them that the jet equation of
`W₁` uses: they have no jump at the stopping time, they solve the jet equation of the linearized
operator, and they start from the jets of the ranges (step 2 of the outline, the finite-rank
split; question `bb-steps`).

## The idea

For a separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}` with `C³` spatial states, the
second-order jets `(ω_xy(0), η_xy(0), ξ_xx(0))` of `F̂_m(τ)` are the jet kernels
`κ_{m,j}(τ) = ∑_k φ_{mk}(τ) ∂^{w_j}(G_{mk})_j(0)` (`jetWord`): numbers that depend on time only
through the coefficients. The evolution of the jets of `W₁` (Part I, Lemma 4.7 and Remark 4.8;
Part II, Section 3.5) uses three facts about these kernels:

* if the coefficients are integrals of their derivatives with a jump at the stopping time and are
  differentiable at positive times off a countable set (`HasCoefficientDerivatives`), the stopping
  jump of `F̂_m` is the combination of the jumps of the coefficients, a `C³` function whose local
  superquadratic order (`SpaceTimeBounds.jump_le`) makes it `o(|x|²)` on the quadrant. Thus the
  kernels have no jump (`FiniteRankData.SeparatedSolution.jumpJet_eq_zero`);
* off the stopping time, the knots and the countable set, the kernels are the jets of `F̂_m`,
  before the stopping time `D²Ŵ^{(1)} + a_m` and after it `a_m`, and the amplitudes solve the
  equations (3.21) of Part II with the forcing (3.22), so the derivatives of the kernels satisfy
  the jet equation of `𝓛`:
  `κ'_ω = λ₁ κ_ω + κ_η + c_ω(ω̂_m) ω̄_xy(0)`, `κ'_η = λ₂ κ_η + c_ω(ω̂_m) θ̄_xyx(0)` and
  `κ'_ξ = λ₂ κ_ξ + c_ω(ω̂_m) θ̄_xyx(0)`
  (`FiniteRankData.SeparatedSolution.exists_jetKernelDeriv_eq`);
* the initial values are the jets of the ranges, since `F̂_m(0)` has the jets of `F̄_m` by the
  amplitudes of its second correction at time zero: the strain mode starts
  from `(ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`, the velocity modes from zero when the jets of their
  ranges vanish, and the two nonlinear modes from `(1, 0, 0)` and `(0, 1, 1)`, the sums of the unit
  vectors of their jet directions (`jetKernel_zero_strain`, `jetKernel_zero_velocity`,
  `jetKernel_zero_nonlinear`).

Each fact rests on the same mechanism: a function that is smooth at the origin and small there
has vanishing jets. A finite weighted sup norm with a decaying weight gives `O(|x|^(29/10))` on
the quadrant near the origin, because the weight is at least a multiple of `|x|^(-29/10)` there,
and a bound `O(|x|³)` for a difference identifies the second-order jets of its two terms.

## Main results

* `jetWord`: the words of derivatives `∂ₓ∂ᵧ`, `∂ₓ∂ᵧ`, `∂ₓ²` of the jets of `ω`, `η`, `ξ`
  (definition); `FiniteRankData.SeparatedSolution.fieldJet`,
  `FiniteRankData.SeparatedSolution.jetKernel` and
  `FiniteRankData.SeparatedSolution.jetKernelDeriv`: the jets of the spatial states, the jet
  kernels and their derivatives (definitions).
* `FiniteRankData.SeparatedSolution.iteratedPartialDeriv_solution`: the jets of `F̂_m(τ)` are the
  jet kernels (all separated representations with `C²` spatial states).
* `FiniteRankData.SeparatedSolution.hasDerivWithJump_jetKernel`: the jet kernels are integrals of
  their derivatives with the combined jumps (all separated representations whose coefficients
  are integrals of their derivatives with one jump).
* `FiniteRankData.SeparatedSolution.jump_component_eq`: the stopping jump of `F̂_m` is the
  combination of the jumps of the coefficients (all such representations with the hypothesis
  `SpaceTimeCertificates`).
* `FiniteRankData.SeparatedSolution.jumpJet_eq_zero`: the jet kernels have no stopping jump (the
  same scope, `C³` spatial states).
* `FiniteRankData.SeparatedSolution.exists_jetKernelDeriv_eq`: the jet equation of the modes at
  positive times off a countable set (all profiles, the same scope).
* `FiniteRankData.SeparatedSolution.jetKernel_zero_strain`,
  `FiniteRankData.SeparatedSolution.jetKernel_zero_velocity` and
  `FiniteRankData.SeparatedSolution.jetKernel_zero_nonlinear`: the initial values of the jet
  kernels of the strain mode, of a velocity mode whose range has vanishing jets, and of the
  nonlinear modes (all separated representations with `C³` spatial states and the hypothesis
  `SpaceTimeCertificates`).
* `le_decayWeight` and `isLittleO_sq_of_weightedNorm_lt_top`: `φ_j ≥ p_{j1} |x|^(-29/10)` on the
  quadrant inside the unit ball, and a function with `‖f φ_j‖ < ∞` is `o(|x|²)` on the quadrant
  at the origin (all functions).
* `iteratedPartialDeriv_sum` and `iteratedPartialDeriv_sum_mul`: a word of coordinate derivatives
  of a finite sum or combination of functions is the sum or combination of the words (all finite
  families of functions that are `Cᵏ`, `k` the length of the word).
* `exists_abs_le_of_ball` and `exists_abs_le_of_box`: a continuous function that vanishes on the
  closed upper half-plane outside a ball or a box decays like `(1 + |x|)⁻¹` (all such functions).
* `FiniteRankData.SeparatedSolution.solution_component_eq`: the components of `F̂_m(τ)` as
  combinations of those of the spatial states (all separated representations).

## Relations

The separated representation and the time regularity of its coefficients are
`FiniteRankData.SeparatedSolution` and
`FiniteRankData.SeparatedSolution.HasCoefficientDerivatives` (`Interfaces/SeparatedModes.lean`).
The properties of the modes are fields of `SpaceTimeSpec` and `SpaceTimeBounds`
(`Interfaces/Certificates.lean`). The matrix `M` and the strain jets of the equations (3.21) are
`FrozenProfile.jetMatrix` and `FrozenProfile.strainJet` (`Interfaces/Profile.lean`), the forcing
(3.22) is `FiniteRankData.amplitudeForcing` (`Interfaces/FiniteRank.lean`), and the jets and the
strain of `F̂_m` before and after the stopping time are those of `FiniteRank/Corrections.lean`.
The jets of the strain range are those of `FiniteRank/ProfileJets.lean`, and the jets of the
nonlinear ranges are `nonlinearRange_jets` (`FiniteRank/RangeJets.lean`). The strain of the
stream function of a mode is `IsHalfPlaneStream.streamStrain_eq_of_decay`
(`Stream/DecayingStream.lean`). From PDEAtlas the module uses
`PDE.Analysis.Evolution.hasDerivWithJump_sum_smul` and
`Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant`. The jets of the modes at time
zero are `SpaceTimeCertificates.originJet_solution_zero` (`FiniteRank/Corrections.lean`).

Later modules use the results as follows. `FiniteRank/JetEvolution.lean` uses the three facts for
the jet equation of the Duhamel sum
(`FiniteRankData.SeparatedSolution.hasDerivAt_remainderJet`), and
`isLittleO_sq_of_weightedNorm_lt_top` and `exists_abs_le_of_ball` for the solution.
`FiniteRank/Tendency.lean` and `Stability/StrainComponents.lean` use
`FiniteRankData.SeparatedSolution.jump_component_eq`, and `FiniteRank/Tendency.lean` also uses
`FiniteRankData.SeparatedSolution.solution_component_eq`. `Stability/PoissonErrorSplit.lean` uses
`exists_abs_le_of_ball`, and `Stability/FiniteRankStability.lean` uses `le_decayWeight`. For 3D
Euler, `RemainderJets.lean`, `ResidualJets.lean` and `TruncatedProfile.lean` in
`EulerBlowup/Boundary/Stability/` use `isLittleO_sq_of_weightedNorm_lt_top`, `RemainderJets.lean`
and `EnergyRegularity.lean` use `jetWord`, and `FarXiLinear.lean` uses `le_decayWeight`. Only this
module uses `exists_abs_le_of_box` and
`FiniteRankData.SeparatedSolution.iteratedPartialDeriv_solution`.

## What stays open

The separated representation and the time regularity of its coefficients are hypotheses; the
bundle provides them (`FiniteRankData.Spec.separated`), with the half-plane streams of the spatial
states, from which those of the modes follow (`isHalfPlaneStream_solution`). So are the properties
of the approximate solutions: the fields `computedRaw_parity`, `forcing_regular`,
`amplitude_eq`, `regular`, `support` and `hasDerivWithJump` of `SpaceTimeSpec`, and
`stoppingTime_pos` and `jump_le` of `SpaceTimeBounds`: the latter bounds the jump only near the
origin. The vanishing of the jets of the range of a velocity mode is
a hypothesis of `jetKernel_zero_velocity`; for the approximation of the bundle it follows from
`VelocityApproximation.IsRegular.range_vanishes` (`FrozenProfile.Spec.originJet_modeRange_eq_zero`).
The jet equation is proved at positive times off a countable set; nothing is proved at the other
times. The values of the jets of the profile are not computed.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Boussinesq.BoundaryBlowup

open Filter Set MeasureTheory PDE PDE.Common Asymptotics IncompressibleFlow
open PDE.Analysis.Evolution (HasDerivWithJump hasDerivWithJump_sum_smul)
open Boussinesq (IsSmoothToBoundary)
open scoped Topology

set_option linter.missingDocs true

/-- The derivative words of the second-order jets of Part II (3.28): `∂ₓ∂ᵧ` for `ω` and `η`,
`∂ₓ²` for `ξ`. -/
def jetWord : Fin 3 → List (Fin 2) := ![[0, 1], [0, 1], [0, 0]]

/-- Each of the three derivative words has two letters: the jets are of second order. -/
theorem jetWord_length (j : Fin 3) : (jetWord j).length = 2 := by
  fin_cases j <;> rfl

/-- A word of coordinate derivatives of a finite sum of `C^k` functions, `k` the length of the
word, is the sum of the words. Proof: induction on the word; each step differentiates a finite
sum of differentiable functions. -/
theorem iteratedPartialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ^2 → ℝ}
    (l : List (Fin 2)) (hf : ∀ k ∈ s, ContDiff ℝ l.length (f k)) :
    iteratedPartialDeriv l (fun x ↦ ∑ k ∈ s, f k x) =
      fun x ↦ ∑ k ∈ s, iteratedPartialDeriv l (f k) x := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    have hrest : ∀ k ∈ s, ContDiff ℝ rest.length (f k) := fun k hk ↦
      (hf k hk).of_le (by simp)
    have hd : ∀ k ∈ s, Differentiable ℝ (fun y ↦ iteratedPartialDeriv rest (f k) y) := by
      intro k hk
      have := contDiff_iteratedPartialDeriv_of_le (hf k hk) rest (by simp)
      exact this.differentiable (by simp)
    funext x
    change (∂[i] (fun y ↦ iteratedPartialDeriv rest (fun x ↦ ∑ k ∈ s, f k x) y)) x = _
    rw [ih hrest, partialDeriv_sum s fun k hk ↦ hd k hk x]
    rfl

/-- A word of coordinate derivatives of a finite combination of `C^k` functions, `k` the length
of the word, is the combination of the words. The jets of a separated solution are computed with
it. Proof: induction on the word, as for `iteratedPartialDeriv_sum`. -/
theorem iteratedPartialDeriv_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {f : ι → ℝ^2 → ℝ} (l : List (Fin 2)) (hf : ∀ k ∈ s, ContDiff ℝ l.length (f k)) :
    iteratedPartialDeriv l (fun x ↦ ∑ k ∈ s, c k * f k x) =
      fun x ↦ ∑ k ∈ s, c k * iteratedPartialDeriv l (f k) x := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    have hrest : ∀ k ∈ s, ContDiff ℝ rest.length (f k) := fun k hk ↦
      (hf k hk).of_le (by simp)
    have hd : ∀ k ∈ s, Differentiable ℝ (fun y ↦ iteratedPartialDeriv rest (f k) y) := by
      intro k hk
      have := contDiff_iteratedPartialDeriv_of_le (hf k hk) rest (by simp)
      exact this.differentiable (by simp)
    funext x
    change (∂[i] (fun y ↦ iteratedPartialDeriv rest (fun x ↦ ∑ k ∈ s, c k * f k x) y)) x = _
    rw [ih hrest, partialDeriv_sum s fun k hk ↦ ((hd k hk).const_mul (c k)) x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialDeriv_const_mul_fun]
    rfl

/-- The decaying weight `φ_j` is at least `p_{j1} |x|^(-29/10)` on the quadrant inside the unit
ball. It turns a finite weighted norm into a bound `O(|x|^(29/10))` near the origin. Proof: the
first term of the weight is `p_{j1} |x₁|^(-1/2) |x|^e` with `-1/2 + e ≤ -29/10`, the factor
`|x₁|^(-1/2)` is at least `|x|^(-1/2)`, and the other terms are nonnegative. -/
theorem le_decayWeight (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) (hx1 : ‖x‖ ≤ 1) :
    (decayCoeff j 0 : ℝ) * ‖x‖ ^ (-(29 / 10 : ℝ)) ≤ decayWeight j x := by
  have ht : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have hu : 0 < x 0 := hx.1
  have hut : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hc : ∀ i k, 0 ≤ (decayCoeff i k : ℝ) := by
    intro i k; fin_cases i <;> fin_cases k <;> norm_num [decayCoeff]
  -- the first exponent of the weight, with the factor `|x₁|^(-1/2)`, is at most `-29/10`
  have he : (-(1 / 2 : ℝ)) + (decayExponent j 0 : ℝ) ≤ -(29 / 10 : ℝ) := by
    fin_cases j <;> norm_num [decayExponent]
  -- the first term is at most the first sum of the weight, and the second sum is nonnegative
  have hsum₁ : (decayCoeff j 0 : ℝ) * ‖x‖ ^ (decayExponent j 0 : ℝ) ≤ ∑ k : Fin 3,
      (decayCoeff j (Fin.castLE (by norm_num) k) : ℝ) *
        ‖x‖ ^ (decayExponent j (Fin.castLE (by norm_num) k) : ℝ) :=
    Finset.single_le_sum
      (f := fun k : Fin 3 ↦ (decayCoeff j (Fin.castLE (by norm_num) k) : ℝ) *
        ‖x‖ ^ (decayExponent j (Fin.castLE (by norm_num) k) : ℝ))
      (fun k _ ↦ mul_nonneg (hc _ _) (Real.rpow_nonneg ht.le _)) (Finset.mem_univ 0)
  have hsum₂ : 0 ≤ ∑ k : Fin 2, (decayCoeff j (Fin.natAdd 3 k) : ℝ) *
      ‖x‖ ^ (decayExponent j (Fin.natAdd 3 k) : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _ _) (Real.rpow_nonneg ht.le _)
  -- `|x|^(-1/2) ≤ |x₁|^(-1/2)` because `0 < x₁ ≤ |x|`
  have ha : ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ |x 0| ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_pos hu]
    exact Real.rpow_le_rpow_of_nonpos hu hut (by norm_num)
  have hpow : ‖x‖ ^ (-(29 / 10 : ℝ)) ≤
      ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (decayExponent j 0 : ℝ) := by
    rw [← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_ge ht hx1 he
  unfold decayWeight
  calc (decayCoeff j 0 : ℝ) * ‖x‖ ^ (-(29 / 10 : ℝ))
      ≤ (decayCoeff j 0 : ℝ) * (‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (decayExponent j 0 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (hc _ _)
    _ = ‖x‖ ^ (-(1 / 2 : ℝ)) * ((decayCoeff j 0 : ℝ) * ‖x‖ ^ (decayExponent j 0 : ℝ)) := by
        ring
    _ ≤ |x 0| ^ (-(1 / 2 : ℝ)) * ∑ k : Fin 3,
        (decayCoeff j (Fin.castLE (by norm_num) k) : ℝ) *
          ‖x‖ ^ (decayExponent j (Fin.castLE (by norm_num) k) : ℝ) :=
        mul_le_mul ha hsum₁ (mul_nonneg (hc _ _) (Real.rpow_nonneg ht.le _))
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ _ := le_add_of_nonneg_right hsum₂

/-- A finite decaying norm gives order `29/10` on the quadrant at the origin. This supplies
the local stopping-jump field from the previous weighted hypothesis: the leading term of
the weight bounds the reciprocal of that power. -/
theorem isBigO_rpow_of_weightedNorm_lt_top (j : Fin 3) {f : ℝ^2 → ℝ}
    (hf : weightedNorm f (decayWeight j) < ⊤) :
    f =O[𝓝[quadrant] 0] fun x ↦ ‖x‖ ^ (29 / 10 : ℝ) := by
  set N := (weightedNorm f (decayWeight j)).toReal
  set c : ℝ := (decayCoeff j 0 : ℝ)
  have hc : 0 < c := by fin_cases j <;> norm_num [c, decayCoeff]
  -- `|f(x)| ≤ (N / c) |x|^(29/10)` in the unit ball: `|f| φ_j ≤ N` and `φ_j ≥ c |x|^(-29/10)`
  refine IsBigO.of_bound (N / c) ?_
  have hball : Metric.ball (0 : ℝ^2) 1 ∈ 𝓝[quadrant] (0 : ℝ^2) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [hball, self_mem_nhdsWithin] with x hxb hx
  have hx1 : ‖x‖ ≤ 1 := by simpa using (Metric.mem_ball.1 hxb).le
  have ht : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have hρ := le_decayWeight j hx hx1
  have hpos : 0 < c * ‖x‖ ^ (-(29 / 10 : ℝ)) := mul_pos hc (Real.rpow_pos_of_pos ht _)
  have hle : |f x * decayWeight j x| ≤ N := by
    have h : ‖f x * decayWeight j x‖ₑ ≤ weightedNorm f (decayWeight j) :=
      le_iSup₂ (f := fun x (_ : x ∈ quadrant) ↦ ‖f x * decayWeight j x‖ₑ) x hx
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hf.ne] at h
    exact h
  have hρ0 : 0 < decayWeight j x := hpos.trans_le hρ
  rw [abs_mul, abs_of_pos hρ0] at hle
  have h1 : |f x| * (c * ‖x‖ ^ (-(29 / 10 : ℝ))) ≤ N :=
    (mul_le_mul_of_nonneg_left hρ (abs_nonneg _)).trans hle
  have hinv : ‖x‖ ^ (-(29 / 10 : ℝ)) * ‖x‖ ^ (29 / 10 : ℝ) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  calc |f x| = |f x| * (c * ‖x‖ ^ (-(29 / 10 : ℝ))) * ‖x‖ ^ (29 / 10 : ℝ) / c := by
        rw [show |f x| * (c * ‖x‖ ^ (-(29 / 10 : ℝ))) * ‖x‖ ^ (29 / 10 : ℝ) / c =
          |f x| * (‖x‖ ^ (-(29 / 10 : ℝ)) * ‖x‖ ^ (29 / 10 : ℝ)) * (c / c) by ring, hinv,
          div_self hc.ne', mul_one, mul_one]
    _ ≤ N * ‖x‖ ^ (29 / 10 : ℝ) / c := by gcongr
    _ = N / c * ‖x‖ ^ (29 / 10 : ℝ) := by ring

/-- A local superquadratic bound suffices for the quadratic Taylor test. The radius stays
positive in the quadrant and the ratio of the two powers tends to zero. -/
theorem isLittleO_sq_of_superquadratic_order {field : ℝ^2 → ℝ}
    (hboundOrder : ∃ order : ℝ, 2 < order ∧ field =O[𝓝[quadrant] 0] fun point ↦ ‖point‖ ^ order) :
    field =o[𝓝[quadrant] 0] fun point ↦ ‖point‖ ^ 2 := by
  obtain ⟨order, horder, hbound⟩ := hboundOrder
  have hnorm : Tendsto (fun point : ℝ^2 ↦ ‖point‖) (𝓝[quadrant] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using
        (continuous_norm.tendsto (0 : ℝ^2)).mono_left (nhdsWithin_le_nhds (s := quadrant))
    · filter_upwards [self_mem_nhdsWithin] with point hp
      exact norm_pos_iff.mpr (ne_zero_of_mem_quadrant hp)
  simpa [Function.comp_def] using hbound.trans_isLittleO
    ((PDE.Analysis.isLittleO_rpow_rpow_nhdsGT_zero horder).comp_tendsto hnorm)

/-- A finite decaying weighted norm kills the quadratic jet at the origin, since the leading
radial order of every component exceeds two. -/
theorem isLittleO_sq_of_weightedNorm_lt_top (j : Fin 3) {f : ℝ^2 → ℝ}
    (hf : weightedNorm f (decayWeight j) < ⊤) :
    f =o[𝓝[quadrant] 0] fun x ↦ ‖x‖ ^ 2 :=
  isLittleO_sq_of_superquadratic_order
    ⟨29 / 10, by norm_num, isBigO_rpow_of_weightedNorm_lt_top j hf⟩

/-- A continuous function vanishing on the closed upper half-plane outside the ball of radius
`ρ` decays like `(1 + |x|)⁻¹` on the open upper half-plane. This is the decay that the strain
identity `IsHalfPlaneStream.streamStrain_eq_of_decay` asks of a vorticity with bounded support.
Proof: the function is bounded on the closed ball of radius `|ρ|` and vanishes outside it. -/
theorem exists_abs_le_of_ball {f : ℝ^2 → ℝ} (hf : Continuous f) {ρ : ℝ}
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → f x = 0) :
    ∃ C, ∀ x : ℝ^2, 0 < x 1 → |f x| ≤ C * (1 + ‖x‖) ^ (-(1 : ℝ)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ^2) |ρ|).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0 * (1 + |ρ|), fun x hx ↦ ?_⟩
  have h1 : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg_one]
  by_cases hxρ : |ρ| < ‖x‖
  · rw [hsupp x hx.le ((le_abs_self ρ).trans_lt hxρ), abs_zero]
    positivity
  push Not at hxρ
  have hb : |f x| ≤ max M 0 := by
    have := hM x (by simpa using hxρ)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  calc |f x| ≤ max M 0 := hb
    _ = max M 0 * (1 + ‖x‖) * (1 + ‖x‖)⁻¹ := by field_simp
    _ ≤ max M 0 * (1 + |ρ|) * (1 + ‖x‖)⁻¹ := by gcongr

/-- A continuous function vanishing on the closed upper half-plane outside the box
`[-L, L] × [0, L]` decays like `(1 + |x|)⁻¹` on the open upper half-plane. The modes vanish
outside such a box (`SpaceTimeSpec.support`). Proof: a point of the closed upper half-plane with
`|x| > 2 L` is outside the box, so `exists_abs_le_of_ball` applies with the radius `2 L`. -/
theorem exists_abs_le_of_box {f : ℝ^2 → ℝ} (hf : Continuous f) {L : ℝ}
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) → f x = 0) :
    ∃ C, ∀ x : ℝ^2, 0 < x 1 → |f x| ≤ C * (1 + ‖x‖) ^ (-(1 : ℝ)) :=
  exists_abs_le_of_ball hf (ρ := 2 * L) fun x hx hxL ↦ hsupp x hx
    (lt_abs_or_lt_of_two_mul_lt_norm hx hxL)

namespace FiniteRankData.SeparatedSolution

variable {D : FiniteRankData} (R : D.SeparatedSolution)

/-- **The streams of the modes**: if the spatial states of a separated representation are stream
pairs, `Ψ̂_m(τ)` is the half-plane stream function of `ω̂_m(τ)` at every time. Proof: the
separated representation and the linearity of half-plane stream functions. -/
theorem isHalfPlaneStream_solution
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k)) (m : D.Mode) (τ : ℝ) :
    IsHalfPlaneStream (D.solution m τ).omega (D.solutionStream m τ) := by
  rw [R.solution_eq, R.solutionStream_eq, PerturbationState.sum_omega]
  exact IsHalfPlaneStream.sum _ fun k _ ↦ (hs m k).const_smul (R.coeff m k τ)

/-- The components of `F̂_m(τ)` are the combinations of those of the spatial states. Proof: the
separated representation, read componentwise. -/
theorem solution_component_eq (m : D.Mode) (τ : ℝ) (j : Fin 3) :
    (D.solution m τ).component j = fun x ↦ ∑ k, R.coeff m k τ * (R.field m k).component j x := by
  funext x
  rw [R.solution_eq, PerturbationState.sum_component, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]

/-- The jet `∂^{w_j}(G_{mk})_j(0)` of a spatial state. -/
def fieldJet (m : D.Mode) (k : Fin (R.size m)) (j : Fin 3) : ℝ :=
  iteratedPartialDeriv (jetWord j) ((R.field m k).component j) 0

/-- The jet kernel `κ_{m,j}(τ) = ∑_k φ_{mk}(τ) ∂^{w_j}(G_{mk})_j(0)`. -/
def jetKernel (m : D.Mode) (j : Fin 3) (τ : ℝ) : ℝ :=
  ∑ k, R.fieldJet m k j * R.coeff m k τ

/-- The derivative `∑_k φ'_{mk}(τ) ∂^{w_j}(G_{mk})_j(0)` of the jet kernel. -/
def jetKernelDeriv (m : D.Mode) (j : Fin 3) (τ : ℝ) : ℝ :=
  ∑ k, R.fieldJet m k j * deriv (R.coeff m k) τ

variable {R}

/-- The jets of `F̂_m(τ)` are the jet kernels: `∂^{w_j} F̂_m(τ)_j(0) = κ_{m,j}(τ)` for a separated
representation with `C²` spatial states. It reduces the jets of the modes to the scalar functions
`κ_{m,j}` of time. Proof: the word of derivatives of the finite combination is the combination of
the words (`iteratedPartialDeriv_sum_mul`). -/
theorem iteratedPartialDeriv_solution (hfield : ∀ m k j, ContDiff ℝ 2 ((R.field m k).component j))
    (m : D.Mode) (τ : ℝ) (j : Fin 3) :
    iteratedPartialDeriv (jetWord j) ((D.solution m τ).component j) 0 = R.jetKernel m j τ := by
  rw [R.solution_component_eq, iteratedPartialDeriv_sum_mul _ _ _ fun k _ ↦
    (hfield m k j).of_le (by rw [jetWord_length]; norm_num)]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The jet kernels are integrals of their derivatives with the combined jumps: if each coefficient
`φ_{mk}` is the integral of its derivative with the jump `J_{mk}` at `T_m`, then `κ_{m,j}` is the
integral of `κ'_{m,j}` with the jump `∑_k ∂^{w_j}(G_{mk})_j(0) J_{mk}`. The derivative of the jet
Duhamel integrals uses this form (`hasDerivAt_jetDuhamel`). Proof: the integrated form is closed
under finite linear combinations (`PDE.Analysis.Evolution.hasDerivWithJump_sum_smul` of
PDEAtlas). -/
theorem hasDerivWithJump_jetKernel {J : ∀ m, Fin (R.size m) → ℝ}
    (hJ : ∀ m k, HasDerivWithJump (R.coeff m k) (deriv (R.coeff m k)) (D.stoppingTime m) (J m k))
    (m : D.Mode) (j : Fin 3) :
    HasDerivWithJump (R.jetKernel m j) (R.jetKernelDeriv m j) (D.stoppingTime m)
      (∑ k, R.fieldJet m k j * J m k) := by
  have := hasDerivWithJump_sum_smul Finset.univ (fun k ↦ R.fieldJet m k j) fun k _ ↦ hJ m k
  unfold jetKernel jetKernelDeriv
  simpa only [smul_eq_mul] using this

/-- **The stopping jump is the combination of the coefficient jumps.** If each coefficient
`φ_{mk}` is the integral of its derivative with the jump `J_{mk}` at `T_m`, then
`(F̂_m(T_m) - F̂_m(T_m⁻))_j(x) = ∑_k J_{mk} (G_{mk})_j(x)` at every point `x`. So the jump is as
smooth as the spatial states; `jumpJet_eq_zero`,
`FiniteRankData.SeparatedSolution.tendency_component_eq` and
`Certificates.hasDerivWithJump_kernel` use it. Proof: the function `τ ↦ F̂_m(τ)_j(x)` has two
integrated forms, one with the stopping jump (`SpaceTimeSpec.hasDerivWithJump`) and one with the
combination of the coefficient jumps. Their derivatives agree off a countable set of times, so
the two forms at `τ = T_m` give equal jumps. -/
theorem jump_component_eq {P : FrozenProfile} {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hR : R.HasCoefficientDerivatives)
    {J : ∀ m, Fin (R.size m) → ℝ}
    (hJ : ∀ m k, HasDerivWithJump (R.coeff m k) (deriv (R.coeff m k)) (D.stoppingTime m) (J m k))
    (m : D.Mode) (j : Fin 3) (x : ℝ^2) :
    (D.jump m).component j x = ∑ k, J m k * (R.field m k).component j x := by
  obtain ⟨S, hS, hdiff⟩ := hR.differentiableAt
  set u : ℝ → ℝ := fun τ ↦ (D.solution m τ).component j x with hu_def
  have hu : u = fun τ ↦ ∑ k, (R.field m k).component j x • R.coeff m k τ := by
    funext τ
    simp only [u, R.solution_component_eq, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  -- two integrated forms of `u`: with the stopping jump, and with the coefficient jumps
  have h1 := hb.hasDerivWithJump m j x
  have h2 := hasDerivWithJump_sum_smul Finset.univ (fun k ↦ (R.field m k).component j x)
    fun k _ ↦ hJ m k
  have hT := hb.stoppingTime_pos m
  have e1 := h1.eq_add _ hT.le
  have e2 := h2.eq_add _ hT.le
  simp only [le_refl, ite_true] at e1 e2
  -- the two derivatives agree off a countable set of times, so their integrals on `[0, T_m]` agree
  have hint : ∫ r in (0 : ℝ)..D.stoppingTime m, deriv u r =
      ∫ r in (0 : ℝ)..D.stoppingTime m,
        ∑ k, (R.field m k).component j x • deriv (R.coeff m k) r := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ r ∂volume, r ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero _)
    filter_upwards [hae] with r hrS hr
    rw [uIoc_of_le hT.le] at hr
    have hd : HasDerivAt u (∑ k, (R.field m k).component j x • deriv (R.coeff m k) r) r := by
      rw [hu]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      simpa only [smul_eq_mul] using
        ((hdiff m k r hr.1 hrS).hasDerivAt).const_mul ((R.field m k).component j x)
    exact hd.deriv
  -- compare the two forms at the stopping time
  have hT' : u (D.stoppingTime m) = u 0 + (∫ r in (0 : ℝ)..D.stoppingTime m, deriv u r) +
      (D.jump m).component j x := e1
  rw [hint] at hT'
  have hu0 : ∀ τ, u τ = ∑ k, (R.field m k).component j x • R.coeff m k τ := fun τ ↦ by
    rw [hu]
  rw [hu0, hu0] at hT'
  have : (D.jump m).component j x = ∑ k, (R.field m k).component j x • J m k := by
    linarith
  rw [this]
  simp only [smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **The kernels have no stopping jump**: `∑_k ∂^{w_j}(G_{mk})_j(0) J_{mk} = 0` for the jumps
`J_{mk}` of the coefficients at `T_m`. So the derivative of a jet Duhamel integral has no jump
term (`hasDerivAt_jetDuhamel`). Proof: the jump of `F̂_m` at `T_m` is a `C³` combination of the
spatial states (`jump_component_eq`) of superquadratic order at the origin
(`SpaceTimeBounds.jump_le`), hence `o(|x|²)` on the quadrant, and its second-order jets
vanish. -/
theorem jumpJet_eq_zero {P : FrozenProfile} {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hR : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) {J : ∀ m, Fin (R.size m) → ℝ}
    (hJ : ∀ m k, HasDerivWithJump (R.coeff m k) (deriv (R.coeff m k)) (D.stoppingTime m) (J m k))
    (m : D.Mode) (j : Fin 3) :
    ∑ k, R.fieldJet m k j * J m k = 0 := by
  set g := (D.jump m).component j
  have hg : g = fun x ↦ ∑ k, J m k * (R.field m k).component j x :=
    funext (jump_component_eq hb hR hJ m j)
  have hgc : ContDiff ℝ 3 g := by
    rw [hg]
    exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hfield m k j)
  have ho := isLittleO_sq_of_superquadratic_order (hb.jump_le m j)
  obtain ⟨-, -, h2⟩ := Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant
    (IsSmoothToBoundary.of_contDiff (k := 2) (hgc.of_le (by norm_num))) ho
  have := Boussinesq.neBot_upperHalfPlane
  have hval : iteratedPartialDeriv (jetWord j) g 0 = 0 := by
    have hc := Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hgc (jetWord j)
      (by simp [jetWord_length])
    refine tendsto_nhds_unique hc ?_
    fin_cases j
    · exact h2 1 0
    · exact h2 1 0
    · exact h2 0 0
  rw [hg, iteratedPartialDeriv_sum_mul _ _ _ fun k _ ↦
    (hfield m k j).of_le (by rw [jetWord_length]; norm_num)] at hval
  rw [← hval]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The derivative `jetWord j` at the origin of the component `j` of a state with `C²` components
is its jet `D²G(0)`. Proof: `originLimit_partialDeriv_partialDeriv`. -/
private theorem iteratedPartialDeriv_jetWord_component {G : PerturbationState}
    (hG : ∀ j, ContDiff ℝ 2 (G.component j)) (j : Fin 3) :
    iteratedPartialDeriv (jetWord j) (G.component j) 0 = G.originJet j := by
  fin_cases j
  · exact (originLimit_partialDeriv_partialDeriv (hG 0) 0 1).symm
  · exact (originLimit_partialDeriv_partialDeriv (hG 1) 0 1).symm
  · exact (originLimit_partialDeriv_partialDeriv (hG 2) 0 0).symm

/-- **The jet equation of the modes**: off a countable set of times, the derivatives of the jet
kernels are given by the jets of the linearized operator, `κ'_ω = λ₁ κ_ω + κ_η + c_ω ω̄_xy(0)`,
`κ'_η = λ₂ κ_η + c_ω θ̄_xyx(0)` and `κ'_ξ = λ₂ κ_ξ + c_ω θ̄_xyx(0)`, with
`c_ω = c_ω(ω̂_m(τ))` the strain kernel. The evolution of the jets of `Ŵ₂` at the origin rests on
this system. Proof: off the exceptional times the coefficients are differentiable, so the jet
kernels, which are the jets `J` of `F̂_m` at the origin, are differentiable. Before the stopping
time `J = D²Ŵ^{(1)} + a_m` (`SpaceTimeSpec.originJet_solution_of_lt`), so the jets of the
numerical part are differentiable with derivative `J' - ȧ_m`, and the equation (3.21) of the
amplitudes with the forcing (3.22) (`SpaceTimeSpec.amplitude_deriv`, from Duhamel's formula)
gives `J' = M J + c_ω v`, with the
strain of the numerical part, which is that of `F̂_m` (`streamStrain_solutionStream_of_lt`).
After it `J = a_m` (`originJet_solution_of_le`), the forcing is zero and the stream of `F̂_m` has
no strain. The stream of `F̂_m(τ)` is its half-plane stream function by
`isHalfPlaneStream_solution`, whose strain is the strain kernel. -/
theorem exists_jetKernelDeriv_eq {P : FrozenProfile} {sd : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    (hR : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k)) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ m τ, 0 < τ → τ ∉ S →
      R.jetKernelDeriv m 0 τ = P.jetRateOmega * R.jetKernel m 0 τ + R.jetKernel m 1 τ +
          D.kernel none m τ * mixedDerivAtOrigin P.vorticity ∧
        R.jetKernelDeriv m 1 τ = P.jetRateTheta * R.jetKernel m 1 τ +
          D.kernel none m τ * mixedDerivAtOrigin P.state.eta ∧
        R.jetKernelDeriv m 2 τ = P.jetRateTheta * R.jetKernel m 2 τ +
          D.kernel none m τ * mixedDerivAtOrigin P.state.eta := by
  obtain ⟨S₀, hS₀, hdiff⟩ := hR.differentiableAt
  obtain ⟨S₁, hS₁, ha⟩ := hb.amplitude_deriv
  refine ⟨S₀ ∪ (S₁ ∪ Set.range D.stoppingTime),
    hS₀.union (hS₁.union (countable_range _)), fun m τ hτ hτS ↦ ?_⟩
  simp only [mem_union, not_or, Set.mem_range] at hτS
  obtain ⟨hτ0, hτ1, hτT⟩ := hτS
  have hτT' : τ ≠ D.stoppingTime m := fun h ↦ hτT ⟨m, h.symm⟩
  have ha' := ha m τ hτ hτT' hτ1
  set K : ℝ → Fin 3 → ℝ := fun s j ↦ R.jetKernel m j s with hK_def
  set K' : Fin 3 → ℝ := fun j ↦ R.jetKernelDeriv m j τ with hK'_def
  have hJ : ∀ s, 0 ≤ s → (D.solution m s).originJet = K s := fun s hs ↦ by
    funext j
    rw [← iteratedPartialDeriv_jetWord_component
      (fun j ↦ (hb.regular m s j hs).1.of_le (by norm_num)) j,
      iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num)) m s j]
  have hKd : HasDerivAt K K' τ := by
    refine hasDerivAt_pi.2 fun j ↦ ?_
    change HasDerivAt (fun s ↦ ∑ k, R.fieldJet m k j * R.coeff m k s)
      (∑ k, R.fieldJet m k j * deriv (R.coeff m k) τ) τ
    exact HasDerivAt.fun_sum fun k _ ↦ ((hdiff m k τ hτ hτ0).hasDerivAt).const_mul _
  have hψ := R.isHalfPlaneStream_solution hs m τ
  have hstrain : streamStrain (D.solutionStream m τ) = D.kernel none m τ := by
    have hG : ContDiff ℝ 3 ((D.solution m τ).component 0) :=
      (hb.regular m τ 0 hτ.le).1.of_le (by norm_num)
    obtain ⟨C, hC⟩ := exists_abs_le_of_box hG.continuous
      (fun x hx hL ↦ hb.support.2 m τ 0 x hτ.le hx hL)
    have hD := isDecayingVorticity_of_decay (hG.contDiffOn.of_le (by norm_num))
      (hb.odd m τ hτ.le).1 one_pos fun x hx ↦ hC x hx
    exact hψ.streamStrain_eq_of_decay hD
  have hM : ∀ x y : Fin 3 → ℝ, P.jetMatrix (x + y) = P.jetMatrix x + P.jetMatrix y := by
    intro x y
    funext j
    fin_cases j <;> simp [FrozenProfile.jetMatrix] <;> ring
  suffices key : K' = P.jetMatrix (K τ) + streamStrain (D.solutionStream m τ) • P.strainJet by
    rw [hstrain] at key
    refine ⟨?_, ?_, ?_⟩
    · simpa [hK_def, hK'_def, FrozenProfile.jetMatrix, FrozenProfile.strainJet] using
        congrFun key 0
    · simpa [hK_def, hK'_def, FrozenProfile.jetMatrix, FrozenProfile.strainJet] using
        congrFun key 1
    · simpa [hK_def, hK'_def, FrozenProfile.jetMatrix, FrozenProfile.strainJet] using
        congrFun key 2
  rcases lt_or_gt_of_ne hτT' with hlt | hgt
  · have hev : ∀ᶠ s in 𝓝 τ, 0 < s ∧ s < D.stoppingTime m :=
      (lt_mem_nhds hτ).and (gt_mem_nhds hlt)
    have hraw : (fun s ↦ (D.raw m s).originJet) =ᶠ[𝓝 τ] fun s ↦ K s - D.amplitude m s := by
      filter_upwards [hev] with s hs
      rw [← hJ s hs.1.le, hb.originJet_solution_of_lt hs.1.le hs.2]
      abel
    have hd := (hKd.sub ha').congr_of_eventuallyEq hraw
    have hF : D.amplitudeForcing P m τ = deriv (fun s ↦ (D.raw m s).originJet) τ -
        P.jetMatrix (D.raw m τ).originJet - streamStrain (D.rawStream m τ) • P.strainJet := by
      simp only [FiniteRankData.amplitudeForcing, hlt, ↓reduceIte]
    rw [hd.deriv] at hF
    have hKτ : K τ = (D.raw m τ).originJet + D.amplitude m τ := by
      rw [← hJ τ hτ.le, hb.originJet_solution_of_lt hτ.le hlt]
    rw [hKτ, hM, D.streamStrain_solutionStream_of_lt hlt hψ.contDiffOn]
    linear_combination -hF
  · have hev : ∀ᶠ s in 𝓝 τ, D.stoppingTime m < s := lt_mem_nhds hgt
    have hKa : K =ᶠ[𝓝 τ] D.amplitude m := by
      filter_upwards [hev] with s hs
      rw [← hJ s ((hb.stoppingTime_pos m).le.trans hs.le), D.originJet_solution_of_le hs.le]
    have hF : D.amplitudeForcing P m τ = 0 := by
      simp only [FiniteRankData.amplitudeForcing, not_lt.2 hgt.le, ↓reduceIte]
    rw [hKd.unique (ha'.congr_of_eventuallyEq hKa), hF, sub_zero, ← hKa.eq_of_nhds,
      D.streamStrain_solutionStream_of_le hgt.le, zero_smul, add_zero]

/-- **The initial jets of the strain mode** are those of `f̄_{c_ω}`:
`(ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`. They are initial values of the system of the jet kernels.
Proof: `F̂_m(0)` has the jets of the range of its mode
(`SpaceTimeCertificates.originJet_solution_zero`, from `SpaceTimeCertificates.amplitude_zero`),
and those
of `f̄_{c_ω}` are limits from the open half-plane. -/
theorem jetKernel_zero_strain {P : FrozenProfile} (hP : P.Spec) {sd : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (j : Fin 3) :
    R.jetKernel (.inl none) j 0 =
      ![mixedDerivAtOrigin P.vorticity, mixedDerivAtOrigin P.state.eta,
        mixedDerivAtOrigin P.state.eta] j := by
  rw [← iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num)),
    iteratedPartialDeriv_jetWord_component
      (fun j ↦ ((hb.regular _ 0 j le_rfl).1).of_le (by norm_num)),
    hb.originJet_solution_zero]
  fin_cases j
  · exact originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_strainRange_omega
  · exact originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_strainRange_eta
  · exact originLimit_eq_of_tendsto hP.tendsto_xxDeriv_strainRange_xi

/-- **The initial jets of a velocity mode vanish** when the jets of its range `F̄ᵢ` vanish.
Proof: `F̂_m(0)` has the jets of the range (`SpaceTimeCertificates.originJet_solution_zero`). -/
theorem jetKernel_zero_velocity {P : FrozenProfile} {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (i : Fin D.approx.rank)
    (hrange : (P.modeRange D.approx i).originJet = 0) (j : Fin 3) :
    R.jetKernel (.inl (some i)) j 0 = 0 := by
  rw [← iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num)),
    iteratedPartialDeriv_jetWord_component
      (fun j ↦ ((hb.regular _ 0 j le_rfl).1).of_le (by norm_num)),
    hb.originJet_solution_zero]
  exact congrFun hrange j

/-- **The initial jets of the nonlinear modes**: the jet `j` of the mode `k` at time zero is `1`
if the direction `j` is in the mode and `0` otherwise, so the first mode starts from `(1, 0, 0)`
and the second from `(0, 1, 1)` (`nonlinearRange_jets`). Proof: `F̂_m(0)` has the jets of the
range of the mode (`SpaceTimeCertificates.originJet_solution_zero`). -/
theorem jetKernel_zero_nonlinear {P : FrozenProfile} {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (k : Fin 2) (j : Fin 3) :
    R.jetKernel (.inr k) j 0 = if nonlinearGroup j = k then 1 else 0 := by
  have hL : ∀ j, ContDiff ℝ 2 ((nonlinearModeRange k).component j) := by
    intro j
    rw [nonlinearModeRange_component]
    split_ifs
    · exact (contDiff_nonlinearRange j j).of_le (by norm_cast)
    · exact contDiff_const
  rw [← iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num)),
    iteratedPartialDeriv_jetWord_component
      (fun j ↦ ((hb.regular _ 0 j le_rfl).1).of_le (by norm_num)),
    hb.originJet_solution_zero]
  change (nonlinearModeRange k).originJet j = _
  rw [← iteratedPartialDeriv_jetWord_component hL, nonlinearModeRange_component]
  split_ifs
  · obtain ⟨h0, h1, h2⟩ := nonlinearRange_jets j
    fin_cases j
    · exact h0.trans (by simp)
    · exact h1.trans (by simp)
    · exact h2.trans (by simp)
  · have h0 : iteratedPartialDeriv (jetWord j) (fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      fin_cases j <;> simp [jetWord, iteratedPartialDeriv, partialDeriv_const]
    exact congrFun h0 0

end FiniteRankData.SeparatedSolution

end Boussinesq.BoundaryBlowup
