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
import PDE.FDeriv.Calculus
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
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
  jump of `F̂_m` is the combination of the jumps of the coefficients, a `C³` function whose finite
  weighted norm (`SpaceTimeBounds.jump_le`) makes it `o(|x|²)` on the quadrant, so the kernels
  have no jump (`FiniteRankData.SeparatedSolution.jumpJet_eq_zero`);
* off the stopping time, the knots and the countable set, `∂_t F̂_m - 𝓛 F̂_m = O(|x|³)`, so the
  derivatives of the kernels satisfy the jet equation of `𝓛`
  (`FrozenProfile.Spec.jets_of_linearizedOperator`):
  `κ'_ω = λ₁ κ_ω + κ_η + c_ω(ω̂_m) ω̄_xy(0)`, `κ'_η = λ₂ κ_η + c_ω(ω̂_m) θ̄_xyx(0)` and
  `κ'_ξ = λ₂ κ_ξ + c_ω(ω̂_m) θ̄_xyx(0)`
  (`FiniteRankData.SeparatedSolution.exists_jetKernelDeriv_eq`);
* the initial values are the jets of the ranges, `F̂_m(0) - F̄_m = O(|x|³)`: the strain mode starts
  from `(ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`, the velocity modes from zero when their ranges vanish to
  third order, and the nonlinear modes from the unit vectors (`jetKernel_zero_strain`,
  `jetKernel_zero_velocity`, `jetKernel_zero_nonlinear`).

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
  positive times off a countable set (all profiles with `P.Spec`, the same scope).
* `FiniteRankData.SeparatedSolution.jetKernel_zero_strain`,
  `FiniteRankData.SeparatedSolution.jetKernel_zero_velocity` and
  `FiniteRankData.SeparatedSolution.jetKernel_zero_nonlinear`: the initial values of the jet
  kernels of the strain mode, of a velocity mode whose range vanishes to third order, and of the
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
* `FiniteRankData.SeparatedSolution.solution_component_eq` and
  `FrozenProfile.Spec.isSmoothToBoundary_strainRange`: the components of `F̂_m(τ)` as
  combinations of those of the spatial states, and the regularity `C²` up to the boundary of the
  strain range (all separated representations; all profiles with `P.Spec`).

## Relations

The separated representation and the time regularity of its coefficients are
`FiniteRankData.SeparatedSolution` and
`FiniteRankData.SeparatedSolution.HasCoefficientDerivatives` (`Interfaces/SeparatedModes.lean`).
The properties of the modes are fields of `SpaceTimeSpec` and `SpaceTimeBounds`
(`Interfaces/Certificates.lean`). The jets of the linearized operator are
`FrozenProfile.Spec.jets_of_linearizedOperator` (`FiniteRank/ModeJets.lean`), the jets of the
strain range are those of `FiniteRank/ProfileJets.lean`, and the jets of the nonlinear ranges are
`nonlinearRange_jets` (`FiniteRank/RangeJets.lean`). The strain of the stream function of a mode
is `IsHalfPlaneStream.streamStrain_eq_of_decay` (`Stream/DecayingStream.lean`). From PDEAtlas the
module uses `PDE.Analysis.Evolution.hasDerivWithJump_sum_smul`,
`Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant` and
`Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO`.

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
module uses `exists_abs_le_of_box`,
`FrozenProfile.Spec.isSmoothToBoundary_strainRange` and
`FiniteRankData.SeparatedSolution.iteratedPartialDeriv_solution`.

## What stays open

The separated representation and the time regularity of its coefficients are hypotheses; the
bundle provides them (`FiniteRankData.Spec.separated`). So are the properties of the approximate
solutions: the fields `vanishes`, `odd`, `even`, `initial_vanishes`, `residual_vanishes`,
`regular`, `support`, `stream` and `hasDerivWithJump` of `SpaceTimeSpec`, and `stoppingTime_pos`
and `jump_le` of `SpaceTimeBounds`, of which only the finiteness of the weighted norm of the jump
is used. The third-order vanishing of the range of a velocity mode is a hypothesis of
`jetKernel_zero_velocity` (`VelocityApproximation.IsRegular.range_vanishes`). The jet equation
is proved at positive times off a countable set; nothing is proved at the other times. The
values of the jets of the profile are not computed.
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

/-- **A finite decaying weighted norm forces `o(|x|²)`**: if `‖f φ_j‖ < ∞`, then
`|f(x)| ≤ C |x|^(29/10)` on the quadrant near the origin. So the jets up to order two of such a
function vanish at the origin when it is `C²` up to the boundary; this is used for the stopping
jump of the modes (`jumpJet_eq_zero`) and for the initial perturbation
(`tendsto_jets_perturbation_zero`). Proof: `le_decayWeight` gives the bound with
`C = ‖f φ_j‖ / p_{j1}`, and `|x|^(29/10) = |x|^(9/10) |x|²` with `|x|^(9/10) → 0`. -/
theorem isLittleO_sq_of_weightedNorm_lt_top (j : Fin 3) {f : ℝ^2 → ℝ}
    (hf : weightedNorm f (decayWeight j) < ⊤) :
    f =o[𝓝[quadrant] 0] fun x ↦ ‖x‖ ^ 2 := by
  set N := (weightedNorm f (decayWeight j)).toReal
  set c : ℝ := (decayCoeff j 0 : ℝ)
  have hc : 0 < c := by fin_cases j <;> norm_num [c, decayCoeff]
  -- `|f(x)| ≤ (N / c) |x|^(29/10)` in the unit ball: `|f| φ_j ≤ N` and `φ_j ≥ c |x|^(-29/10)`
  have hbig : f =O[𝓝[quadrant] 0] fun x ↦ ‖x‖ ^ (29 / 10 : ℝ) := by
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
  -- `|x|^(29/10) = |x|^(9/10) |x|²`, and `|x|^(9/10)` tends to zero at the origin
  refine hbig.trans_isLittleO ?_
  have hsplit : (fun x : ℝ^2 ↦ ‖x‖ ^ (29 / 10 : ℝ)) =
      fun x ↦ ‖x‖ ^ (9 / 10 : ℝ) * ‖x‖ ^ 2 := by
    funext x
    rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg x) (by norm_num)]
    norm_num
  rw [hsplit]
  have h0 : Tendsto (fun x : ℝ^2 ↦ ‖x‖ ^ (9 / 10 : ℝ)) (𝓝[quadrant] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ^2 ↦ ‖x‖ ^ (9 / 10 : ℝ)) (𝓝 0) (𝓝 (‖(0 : ℝ^2)‖ ^ (9 / 10 : ℝ))) :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)).tendsto 0)
    rw [norm_zero, Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  simpa using ((isLittleO_one_iff ℝ).2 h0).mul_isBigO (isBigO_refl (fun x : ℝ^2 ↦ ‖x‖ ^ 2) _)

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

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- The components of the strain range `f̄_{c_ω}` are `C²` up to the boundary. The initial jets
of the strain mode are read from it. Proof: `f̄_{c_ω}` is a combination of the profile fields and
of their first derivatives with the coordinates as coefficients, and the profile is `C⁴` up to
the boundary. -/
theorem isSmoothToBoundary_strainRange (j : Fin 3) :
    IsSmoothToBoundary 2 (P.strainRange.component j) := by
  have sc := fun i : Fin 2 ↦ (IsSmoothToBoundary.coord (k := 2) i)
  have sω := (hP.oddVorticity.smooth.mono (m := 2) (by norm_num))
  have sω' := fun i : Fin 2 ↦ ((hP.oddVorticity.smooth.partialDeriv (k := 3) i).mono
    (m := 2) (by norm_num))
  have sθ' := fun i : Fin 2 ↦ ((hP.evenTemperature.smooth.partialDeriv (k := 3) i).mono
    (m := 2) (by norm_num))
  have sθ'' := fun i j : Fin 2 ↦ (((hP.evenTemperature.smooth.partialDeriv (k := 3) j).partialDeriv
    (k := 2) i))
  fin_cases j
  · exact ((sω.sub ((sc 0).mul (sω' 0))).add ((sc 1).mul (sω' 1))).congr
      (P.strainRange_eqOn.1).symm
  · exact (((sθ' 0).sub ((sc 0).mul (sθ'' 0 0))).add ((sc 1).mul (sθ'' 1 0))).congr
      (P.strainRange_eqOn.2.1).symm
  · exact ((((sθ' 1).const_mul 3).sub ((sc 0).mul (sθ'' 0 1))).add ((sc 1).mul (sθ'' 1 1))).congr
      (P.strainRange_eqOn.2.2).symm

end FrozenProfile.Spec

namespace FiniteRankData.SeparatedSolution

variable {D : FiniteRankData} (R : D.SeparatedSolution)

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
spatial states (`jump_component_eq`) with a finite decaying weighted norm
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
  have hw : weightedNorm g (decayWeight j) < ⊤ := by
    have h := hb.jump_le m 0 j
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have ho := isLittleO_sq_of_weightedNorm_lt_top j hw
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

/-- **The jet equation of the modes**: off a countable set of times, the derivatives of the jet
kernels are given by the jets of the linearized operator, `κ'_ω = λ₁ κ_ω + κ_η + c_ω ω̄_xy(0)`,
`κ'_η = λ₂ κ_η + c_ω θ̄_xyx(0)` and `κ'_ξ = λ₂ κ_ξ + c_ω θ̄_xyx(0)`, with
`c_ω = c_ω(ω̂_m(τ))` the strain kernel. The evolution of the jets of `Ŵ₂` at the origin rests on
this system. Proof: off the exceptional times the coefficients are differentiable, so
`∂_τ F̂_m` is the combination of the spatial states with the derivatives of the coefficients; the
residual `∂_τ F̂_m - 𝓛 F̂_m` vanishes to third order at the origin (field `residual_vanishes`),
so the jets of `∂_τ F̂_m` at the origin are those of `𝓛 F̂_m`. -/
theorem exists_jetKernelDeriv_eq {P : FrozenProfile} (hP : P.Spec) {sd : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    (hR : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ m τ, 0 < τ → τ ∉ S →
      R.jetKernelDeriv m 0 τ = P.jetRateOmega * R.jetKernel m 0 τ + R.jetKernel m 1 τ +
          D.kernel none m τ * mixedDerivAtOrigin P.vorticity ∧
        R.jetKernelDeriv m 1 τ = P.jetRateTheta * R.jetKernel m 1 τ +
          D.kernel none m τ * mixedDerivAtOrigin P.state.eta ∧
        R.jetKernelDeriv m 2 τ = P.jetRateTheta * R.jetKernel m 2 τ +
          D.kernel none m τ * mixedDerivAtOrigin P.state.eta := by
  obtain ⟨S₀, hS₀, hdiff⟩ := hR.differentiableAt
  obtain ⟨K, hK⟩ := hb.residual_vanishes
  refine ⟨S₀ ∪ ((K : Set ℝ) ∪ Set.range D.stoppingTime),
    hS₀.union (K.countable_toSet.union (countable_range _)), fun m τ hτ hτS ↦ ?_⟩
  simp only [mem_union, not_or, Set.mem_range, Finset.mem_coe] at hτS
  obtain ⟨hτ0, hτK, hτT⟩ := hτS
  have hτT' : τ ≠ D.stoppingTime m := fun h ↦ hτT ⟨m, h.symm⟩
  set G := D.solution m τ with hG_def
  set g : PerturbationState := ∑ k, deriv (R.coeff m k) τ • R.field m k
  have hgc : ∀ j, g.component j =
      fun x ↦ ∑ k, deriv (R.coeff m k) τ * (R.field m k).component j x := by
    intro j
    funext x
    simp only [g, PerturbationState.sum_component, Finset.sum_apply,
      PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]
  have hG : ∀ j, ContDiff ℝ 3 (G.component j) := fun j ↦
    (hb.regular m τ j hτ.le).1.of_le (by norm_num)
  obtain ⟨hoddω, hoddη⟩ := hb.odd m τ hτ.le
  obtain ⟨hevenξ, haxis⟩ := hb.even m τ hτ.le
  obtain ⟨C, hC⟩ := exists_abs_le_of_box (hG 0).continuous
    (fun x hx hL ↦ hb.support.2 m τ 0 x hτ.le hx hL)
  have hg : ∀ j, ContDiff ℝ 2 (g.component j) := fun j ↦ by
    rw [hgc]
    exact ContDiff.sum fun k _ ↦ contDiff_const.mul ((hfield m k j).of_le (by norm_num))
  have hres : ∀ j, VanishesToOrder 3 (fun x ↦ g.component j x -
      (P.linearizedOperator G (D.solutionStream m τ)).component j x) := by
    intro j
    refine (hK m τ j hτ hτT' hτK).congr_left fun x ↦ ?_
    rw [FrozenProfile.evolutionResidual_component]
    have hd : HasDerivAt (fun s ↦ (D.solution m s).component j x)
        (∑ k, deriv (R.coeff m k) τ * (R.field m k).component j x) τ := by
      have : (fun s ↦ (D.solution m s).component j x) =
          fun s ↦ ∑ k, R.coeff m k s * (R.field m k).component j x := by
        funext s
        rw [R.solution_component_eq]
      rw [this]
      exact HasDerivAt.fun_sum fun k _ ↦ ((hdiff m k τ hτ hτ0).hasDerivAt).mul_const _
    rw [hd.deriv, hgc]
  have hjets := hP.jets_of_linearizedOperator hG hoddω hoddη hevenξ haxis
    (fun j ↦ hb.vanishes m τ j hτ.le) one_pos hC (hb.stream m τ hτ.le) hg hres
  have hstrain : streamStrain (D.solutionStream m τ) = D.kernel none m τ := by
    have hD := isDecayingVorticity_of_decay ((hG 0).contDiffOn.of_le (by norm_num)) hoddω
      one_pos fun x hx ↦ hC x hx
    exact (hb.stream m τ hτ.le).streamStrain_eq_of_decay hD
  have jg : ∀ j, iteratedPartialDeriv (jetWord j) (g.component j) 0 = R.jetKernelDeriv m j τ := by
    intro j
    rw [hgc, iteratedPartialDeriv_sum_mul _ _ _ fun k _ ↦
      (hfield m k j).of_le (by rw [jetWord_length]; norm_num)]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have jG : ∀ j, iteratedPartialDeriv (jetWord j) (G.component j) 0 = R.jetKernel m j τ :=
    iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num)) m τ
  obtain ⟨e0, e1, e2⟩ := hjets
  rw [hstrain] at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · rw [← jg 0, ← jG 0, ← jG 1]
    exact e0
  · rw [← jg 1, ← jG 1]
    exact e1
  · rw [← jg 2, ← jG 2]
    exact e2

private theorem jet_eq_of_vanishes {g L : ℝ^2 → ℝ} (hg : ContDiff ℝ 2 g)
    (hL : IsSmoothToBoundary 2 L) (ho : VanishesToOrder 3 (fun x ↦ g x - L x)) (j : Fin 3)
    {ℓ : ℝ} (hℓ : Tendsto (iteratedPartialDeriv (jetWord j) L) (𝓝[upperHalfPlane] 0) (𝓝 ℓ)) :
    iteratedPartialDeriv (jetWord j) g 0 = ℓ := by
  have ho' : (fun x ↦ g x - L x) =O[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ 3 :=
    ho.mono (nhdsWithin_mono _ fun x (hx : 0 < x 1) ↦ (le_of_lt hx : 0 ≤ x 1))
  fin_cases j
  · exact Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO hg hL ho' 1 0 hℓ
  · exact Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO hg hL ho' 1 0 hℓ
  · exact Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO hg hL ho' 0 0 hℓ

/-- **The initial jets of the strain mode** are those of `f̄_{c_ω}`:
`(ω̄_xy(0), θ̄_xyx(0), θ̄_xyx(0))`. They are initial values of the system of the jet kernels.
Proof: the initial mismatch `F̂_m(0) - f̄_{c_ω}` vanishes to third order at the origin (field
`initial_vanishes`), so the two functions have the same jets of order two there. -/
theorem jetKernel_zero_strain {P : FrozenProfile} (hP : P.Spec) {sd : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (j : Fin 3) :
    R.jetKernel (.inl none) j 0 =
      ![mixedDerivAtOrigin P.vorticity, mixedDerivAtOrigin P.state.eta,
        mixedDerivAtOrigin P.state.eta] j := by
  rw [← iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num))]
  have ho : VanishesToOrder 3 (fun x ↦ (D.solution (.inl none) 0).component j x -
      P.strainRange.component j x) := by
    have := hb.initial_vanishes (.inl none) j
    rwa [PerturbationState.sub_component] at this
  refine jet_eq_of_vanishes (((hb.regular _ 0 j le_rfl).1).of_le (by norm_num))
    (hP.isSmoothToBoundary_strainRange j) ho j ?_
  fin_cases j
  · exact hP.tendsto_mixedDeriv_strainRange_omega
  · exact hP.tendsto_mixedDeriv_strainRange_eta
  · exact hP.tendsto_xxDeriv_strainRange_xi

/-- **The initial jets of a velocity mode vanish** when its range `F̄ᵢ` vanishes to third order.
Proof: the initial mismatch and the range vanish to third order, so `F̂_m(0)` does. -/
theorem jetKernel_zero_velocity {P : FrozenProfile} {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (i : Fin D.approx.rank)
    (hrange : ∀ j, VanishesToOrder 3 ((P.modeRange D.approx i).component j)) (j : Fin 3) :
    R.jetKernel (.inl (some i)) j 0 = 0 := by
  rw [← iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num))]
  have ho : VanishesToOrder 3 (fun x ↦ (D.solution (.inl (some i)) 0).component j x -
      (fun _ ↦ (0 : ℝ)) x) := by
    have h := (hb.initial_vanishes (.inl (some i)) j).add (hrange j)
    refine h.congr_left fun x ↦ ?_
    simp [PerturbationState.sub_component, FiniteRankData.range]
  refine jet_eq_of_vanishes (((hb.regular _ 0 j le_rfl).1).of_le (by norm_num))
    (IsSmoothToBoundary.const 0) ho j ?_
  have h0 : iteratedPartialDeriv (jetWord j) (fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    fin_cases j <;> simp [jetWord, iteratedPartialDeriv, partialDeriv_const]
  rw [h0]
  exact tendsto_const_nhds

/-- **The initial jets of the nonlinear modes** are the unit vectors (`nonlinearRange_jets`).
Proof: the initial mismatch vanishes to third order, so the jets of `F̂_m(0)` are those of the
range `F̄_{χ,k}`. -/
theorem jetKernel_zero_nonlinear {P : FrozenProfile} {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (k j : Fin 3) :
    R.jetKernel (.inr k) j 0 = if k = j then 1 else 0 := by
  rw [← iteratedPartialDeriv_solution (fun m k j ↦ (hfield m k j).of_le (by norm_num))]
  have hL : ContDiff ℝ 2 ((nonlinearRange k).component j) :=
    (contDiff_nonlinearRange k j).of_le (by norm_cast)
  have ho : VanishesToOrder 3 (fun x ↦ (D.solution (.inr k) 0).component j x -
      (nonlinearRange k).component j x) := by
    have := hb.initial_vanishes (.inr k) j
    rwa [PerturbationState.sub_component] at this
  rw [jet_eq_of_vanishes (((hb.regular _ 0 j le_rfl).1).of_le (by norm_num))
    (IsSmoothToBoundary.of_contDiff hL) ho j
    (Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hL (jetWord j) (by simp [jetWord_length]))]
  obtain ⟨h0, h1, h2⟩ := nonlinearRange_jets k
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

end FiniteRankData.SeparatedSolution

end Boussinesq.BoundaryBlowup
