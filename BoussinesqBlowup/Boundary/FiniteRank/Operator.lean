/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.Evolution
public import BoussinesqBlowup.Boundary.Interfaces.SeparatedModes
import PDE.Analysis.Calculus.HalfSpaceGluing

/-!
# The linearized operator on the finite-rank part

## Motivation

Is the linear part of the equation of `Ŵ₂`, which comes out mode by mode, the linearized operator
applied to `Ŵ₂` itself? This module proves that it is when the approximate solutions have a
separated representation, so that the linear part of Part I (4.21b) is `𝓛Ŵ₂` as printed (step 2
of the outline, the finite-rank split; the identity enters the equation of `W₁`, the input of
step 3; question `bb-steps`).

## The idea

The linearized operator `𝓛` of Part I (4.10) acts on a state and on a stream function of its
vorticity. In the equation of the finite-rank part `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` the
linear part comes out as `∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds`, and to write it as `𝓛Ŵ₂` the operator
has to be moved out of the time integrals.

`𝓛` is linear on states with components differentiable within the closed upper half-plane and
stream functions `C²` there. The regularity is needed because `𝓛` contains derivatives within
the closed half-plane and the strain of the stream at the origin, a limit from the open
half-plane. When the approximate solutions and their stream functions have a separated
representation `F̂_m(τ) = ∑_k φ_{m k}(τ) G_{m k}`, `Ψ̂_m(τ) = ∑_k φ_{m k}(τ) Ψ_{m k}`, each Duhamel
integral is a finite combination of the fixed states `G_{m k}` and streams `Ψ_{m k}`, with the
scalar integrals `∫₀ᵗ a_m(r) φ_{m k}(t - r) dr` as coefficients. All time integrals are scalar:
the Duhamel term is defined at each point. Then the mode-by-mode linear part of (4.21b) is `𝓛`
applied to the finite-rank part and its stream function
`Ψ̂₂(t) = ∑_m ∫₀ᵗ a_m(s) Ψ̂_m(t - s) ds`, so the right side of Part I (4.21b) is the printed
one, `𝓚₁(W₁) + 𝓚₂(W₁) + NF(W) + 𝓛Ŵ₂ + 𝓡`.

## Main results

* `linearizedOperator_sum_smul`: `𝓛(∑ₖ cₖ Gₖ, ∑ₖ cₖ Ψₖ) = ∑ₖ cₖ 𝓛(Gₖ, Ψₖ)` (all profiles, all
  finite families of states with components differentiable within the closed upper half-plane
  and stream functions `C²` there).
* `streamDuhamel`, `finiteRankStream`: the scalar Duhamel integral `∫₀ᵗ a(s) Ψ(t - s, x) ds` and
  the stream function `Ψ̂₂` of the finite-rank part (definitions).
* `duhamel_sum_smul`, `streamDuhamel_sum_smul`: the Duhamel term of a finite combination
  `∑ₖ φₖ(τ) Hₖ` with scalar time coefficients is the combination of the `Hₖ` with the scalar
  Duhamel integrals of the `φₖ` (all finite families with `a φₖ(t - ·)` integrable on `[0, t]`).
* `FiniteRankData.SeparatedSolution.duhamel_eq`: the Duhamel term of a mode is a finite
  combination of its spatial states (all separated representations, all coefficients continuous
  on `[0, t]`).
* `FiniteRankData.SeparatedSolution.linearPart_eq`: the linear part of (4.21b) is `𝓛(Ŵ₂, Ψ̂₂)`
  (all separated representations, all coefficients continuous on `[0, t]`).

## Relations

The operator is `FrozenProfile.linearizedOperator` (`Interfaces/FiniteRank.lean`). Its linearity
uses `strainFreeVelocity_sum_smul` and `streamStrain_sum_smul` (`Interfaces/Velocity.lean`) and
`PDE.advectiveDerivativeWithin_sum_smul` of PDEAtlas. The separated representation is
`FiniteRankData.SeparatedSolution` (`Interfaces/SeparatedModes.lean`), and the integrability of
the products of a continuous coefficient with a time coefficient is
`FiniteRankData.intervalIntegrable_mul_kernel` (`FiniteRank/Split.lean`). The mode-by-mode linear
part `FiniteRankData.linearPart` is from `FiniteRank/Evolution.lean`, which proves the equation
of `Ŵ₂` with it. `duhamel_sum_smul` is the general form of `duhamel_eq`.

Later modules use the results as follows. `Stability/ModifiedSystem.lean` uses
`linearizedOperator_sum_smul` for a difference (`FrozenProfile.linearizedOperator_sub`) and
`linearPart_eq` for the equation of `W₁` (`FrozenProfile.Spec.finiteRankRemainderDeriv_eq`).
`FiniteRank/LocalResidualOperator.lean` and `FiniteRank/NearField.lean` use `duhamel_eq`.
`Stability/ModeIntegrals.lean` and `Stability/SplitState.lean` use `streamDuhamel_sum_smul`, and
the modules on the split in `Stability/` use `finiteRankStream`. For 3D Euler,
`EulerBlowup/Boundary/Stability/ForcingComparison.lean` uses `linearPart_eq`, and
`FiniteRankBounds.lean`, `FiniteRankVorticity.lean` and `ResidualJets.lean` in
`EulerBlowup/Boundary/Stability/` use `duhamel_eq`. The small lemmas `contDiff_partialDeriv`,
`originLimit_eq` and `partialDeriv_sum_smul` are used in several modules of both libraries.

## What stays open

The separated representation of the approximate solutions is a hypothesis; the bundle provides
it (`FiniteRankData.Spec.separated`). The continuity in time of the coefficients is a
hypothesis. The time derivative of `Ŵ₂` is not in this module: the equation (4.21b) with right
time derivatives is in `FiniteRank/Evolution.lean`, with the mode-by-mode linear part.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Analysis.Evolution
open PDE (advectiveDerivative)
open scoped Interval Topology

set_option linter.missingDocs true

section Linearity

variable {ι : Type*} (s : Finset ι) (c : ι → ℝ)

/-- The derivative of a finite combination `∑ c_k f_k` in a direction `v`, at a point where every
`f_k` is differentiable, is the combination of the derivatives in that direction. -/
theorem fderiv_sum_smul_apply (f : ι → ℝ^2 → ℝ) {x : ℝ^2}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (v : ℝ^2) :
    fderiv ℝ (∑ k ∈ s, c k • f k) x v = ∑ k ∈ s, c k * fderiv ℝ (f k) x v := by
  rw [fderiv_sum fun k hk ↦ (hf k hk).const_smul (c k)]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fderiv_const_smul (hf k hk)]
  rfl

/-- The partial derivative `∂ᵢ` of a finite combination `∑ c_k f_k`, at a point where every `f_k` is
differentiable, is the combination of the partial derivatives. -/
theorem partialDeriv_sum_smul (f : ι → ℝ^2 → ℝ) {x : ℝ^2}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin 2) :
    (∂[i] (∑ k ∈ s, c k • f k)) x = ∑ k ∈ s, c k * (∂[i] (f k)) x :=
  fderiv_sum_smul_apply s c f hf _

/-- For differentiable functions the partial derivative `∂ᵢ` of a finite combination is the
combination of the partial derivatives, as an equality of functions. -/
theorem partialDeriv_sum_smul_fun (f : ι → ℝ^2 → ℝ) (hf : ∀ k ∈ s, Differentiable ℝ (f k))
    (i : Fin 2) : ∂[i] (∑ k ∈ s, c k • f k) = ∑ k ∈ s, c k • ∂[i] (f k) := by
  funext x
  rw [partialDeriv_sum_smul s c f (fun k hk ↦ hf k hk x)]
  simp [Finset.sum_apply]

/-- A coordinate derivative of a `C^{n+1}` function is `Cⁿ`. -/
theorem contDiff_partialDeriv {f : ℝ^2 → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) (i : Fin 2) :
    ContDiff ℝ n (∂[i] f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- The value at the origin of a function continuous there. -/
theorem originLimit_eq {g : ℝ^2 → ℝ} (hg : ContinuousAt g 0) : originLimit g = g 0 := by
  have hne : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [Boussinesq.closure_upperHalfPlane]
    simp
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- **Linearity of `𝓛`** on finite combinations of states with components differentiable within
the closed upper half-plane and stream functions `C²` there:
`𝓛(∑ₖ cₖ Gₖ, ∑ₖ cₖ Ψₖ) = ∑ₖ cₖ 𝓛(Gₖ, Ψₖ)`. It lets `𝓛` pass through the Duhamel integrals of a
separated representation, and `Stability/ModifiedSystem.lean` uses it for a difference of two
states. Proof: the transport of the state is linear on differentiable functions, and the
velocity quantities and the strain of the stream are linear on `C²` streams
(`strainFreeVelocity_sum_smul`, `streamStrain_sum_smul`); the rest is algebra in each
component. -/
theorem linearizedOperator_sum_smul (P : FrozenProfile) (G : ι → PerturbationState)
    (Ψ : ι → ℝ^2 → ℝ)
    (hG : ∀ k ∈ s, ∀ j, DifferentiableOn ℝ ((G k).component j) {x | 0 ≤ x 1})
    (hΨ : ∀ k ∈ s, ContDiffOn ℝ 2 (Ψ k) {x | 0 ≤ x 1}) :
    P.linearizedOperator (∑ k ∈ s, c k • G k) (∑ k ∈ s, c k • Ψ k) =
      ∑ k ∈ s, c k • P.linearizedOperator (G k) (Ψ k) := by
  -- the velocity quantities and the strain of the stream are linear in the stream
  have hsv := strainFreeVelocity_sum_smul s c Ψ hΨ
  have hss := streamStrain_sum_smul s c Ψ hΨ
  -- the components of the combination of the states
  have hcomp : ∀ j, (∑ k ∈ s, c k • G k).component j = ∑ k ∈ s, c k • (G k).component j :=
    fun j ↦ by
      rw [PerturbationState.sum_component]
      exact Finset.sum_congr rfl fun k _ ↦ PerturbationState.smul_component _ _ _
  have hω : (∑ k ∈ s, c k • G k).omega = ∑ k ∈ s, c k • (G k).omega := hcomp 0
  have hη : (∑ k ∈ s, c k • G k).eta = ∑ k ∈ s, c k • (G k).eta := hcomp 1
  have hξ : (∑ k ∈ s, c k • G k).xi = ∑ k ∈ s, c k • (G k).xi := hcomp 2
  -- the transport by `c̄_l x + ū` within the closed half-plane is linear on differentiable states
  have hHc : IsClosed {y : ℝ^2 | 0 ≤ y 1} :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hHu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hadv : ∀ j (x : ℝ^2), PDE.advectiveDerivativeWithin P.transport
      (∑ k ∈ s, c k • (G k).component j) {y | 0 ≤ y 1} x =
        ∑ k ∈ s, c k * PDE.advectiveDerivativeWithin P.transport ((G k).component j)
          {y | 0 ≤ y 1} x := fun j x ↦
    PDE.advectiveDerivativeWithin_sum_smul s c _ _ hHc hHu (fun k hk ↦ hG k hk j) x
  have hadvω := hadv 0
  have hadvη := hadv 1
  have hadvξ := hadv 2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at hadvω hadvη hadvξ
  have hse : (∑ k ∈ s, c k • P.linearizedOperator (G k) (Ψ k)).eta =
      ∑ k ∈ s, (c k • P.linearizedOperator (G k) (Ψ k)).eta :=
    PerturbationState.sum_component s _ 1
  have hsx : (∑ k ∈ s, c k • P.linearizedOperator (G k) (Ψ k)).xi =
      ∑ k ∈ s, (c k • P.linearizedOperator (G k) (Ψ k)).xi :=
    PerturbationState.sum_component s _ 2
  -- each component at each point is then an identity between finite sums
  ext x
  all_goals
    simp only [hse, hsx, PerturbationState.sum_omega, Finset.sum_apply]
    simp only [FrozenProfile.linearizedOperator, transportTerm, hω, hη, hξ, hsv, hss, hadvω,
      hadvη, hadvξ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PerturbationState.smul_omega, PerturbationState.smul_eta, PerturbationState.smul_xi,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

end Linearity

/-- The Duhamel integral `∫₀ᵗ a(s) Ψ(t - s, x) ds` of a scalar field such as a stream
function. -/
def streamDuhamel (a : ℝ → ℝ) (Ψ : ℝ → ℝ^2 → ℝ) (t : ℝ) (x : ℝ^2) : ℝ :=
  ∫ s in 0..t, a s * Ψ (t - s) x

/-- The stream function `Ψ̂₂(t) = ∑_m ∫₀ᵗ a_m(s) Ψ̂_m(t - s) ds` of the finite-rank part, with the
stream functions `FiniteRankData.solutionStream` of the modes. -/
def finiteRankStream (P : FrozenProfile) (D : FiniteRankData) (W₁ W : ℝ → PerturbationState)
    (t : ℝ) : ℝ^2 → ℝ :=
  ∑ m, streamDuhamel (fun s ↦ D.coefficient P (W₁ s) (W s) m) (D.solutionStream m) t

/-- The Duhamel term of a finite combination with scalar time coefficients:
`∫₀ᵗ a(s) ∑ₖ φₖ(t - s) Hₖ ds = ∑ₖ (∫₀ᵗ a(r) φₖ(t - r) dr) Hₖ`, when each `a φₖ(t - ·)` is integrable
on `[0, t]`. It is the general form of `FiniteRankData.SeparatedSolution.duhamel_eq`. Proof: the
Duhamel term is defined at each point and in each component, where the identity is the linearity
of the integral. -/
theorem duhamel_sum_smul {ι : Type*} (s : Finset ι) (a : ℝ → ℝ) (φ : ι → ℝ → ℝ)
    (H : ι → PerturbationState) {t : ℝ}
    (hint : ∀ k ∈ s, IntervalIntegrable (fun r ↦ a r * φ k (t - r)) volume 0 t) :
    duhamel a (fun τ ↦ ∑ k ∈ s, φ k τ • H k) t =
      ∑ k ∈ s, (∫ r in 0..t, a r * φ k (t - r)) • H k := by
  have key : ∀ j y, (duhamel a (fun τ ↦ ∑ k ∈ s, φ k τ • H k) t).component j y =
      (∑ k ∈ s, (∫ r in 0..t, a r * φ k (t - r)) • H k).component j y := by
    intro j y
    simp only [duhamel_component, PerturbationState.sum_component, Finset.sum_apply,
      PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [intervalIntegral.integral_finsetSum fun k hk ↦ (hint k hk).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_mul_const]
  ext y
  exacts [key 0 y, key 1 y, key 2 y]

/-- The scalar Duhamel integral of a finite combination with scalar time coefficients:
`∫₀ᵗ a(s) ∑ₖ φₖ(t - s) Ψₖ ds = ∑ₖ (∫₀ᵗ a(r) φₖ(t - r) dr) Ψₖ`, when each `a φₖ(t - ·)` is integrable
on `[0, t]`. It gives the stream function of the finite-rank part as a combination of the
streams of the spatial states. Proof: the linearity of the integral at each point. -/
theorem streamDuhamel_sum_smul {ι : Type*} (s : Finset ι) (a : ℝ → ℝ) (φ : ι → ℝ → ℝ)
    (Ψ : ι → ℝ^2 → ℝ) {t : ℝ}
    (hint : ∀ k ∈ s, IntervalIntegrable (fun r ↦ a r * φ k (t - r)) volume 0 t) :
    streamDuhamel a (fun τ ↦ ∑ k ∈ s, φ k τ • Ψ k) t =
      ∑ k ∈ s, (∫ r in 0..t, a r * φ k (t - r)) • Ψ k := by
  funext y
  simp only [streamDuhamel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_finsetSum fun k hk ↦ (hint k hk).mul_const _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]

namespace FiniteRankData

variable (D : FiniteRankData)

namespace SeparatedSolution

variable {D}

/-- The Duhamel term of a mode is a finite combination of its spatial states, with the scalar
Duhamel integrals of the time coefficients:
`∫₀ᵗ a(s) F̂_m(t - s) ds = ∑ₖ (∫₀ᵗ a(r) φ_{mk}(t - r) dr) G_{mk}` for a coefficient continuous on
`[0, t]`. Later modules use it to move operators, derivatives and limits from the Duhamel term
to the fixed states `G_{mk}`. Proof: `duhamel_sum_smul`; the products are integrable because the
time coefficients are measurable and bounded on `[0, t]`. -/
theorem duhamel_eq (R : D.SeparatedSolution) {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ContinuousOn a (Icc 0 t)) (m : D.Mode) :
    duhamel a (D.solution m) t =
      ∑ k, (∫ r in 0..t, a r * R.coeff m k (t - r)) • R.field m k := by
  rw [show D.solution m = fun τ ↦ ∑ k, R.coeff m k τ • R.field m k from
    funext (R.solution_eq m)]
  exact duhamel_sum_smul _ _ _ _ fun k _ ↦ intervalIntegrable_mul_kernel ht
    (R.aestronglyMeasurable_coeff m k t) (R.bounded_coeff m k t) ha

/-- **The linear part of (4.21b) is `𝓛Ŵ₂`.** For a separated representation and coefficients
continuous on `[0, t]`, `∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds = 𝓛(Ŵ₂(t), Ψ̂₂(t))`. It gives the equation
of `Ŵ₂` in the printed form, and the equation of `W₁` in `Stability/ModifiedSystem.lean` uses it.
Proof: by linearity `𝓛F̂_m(τ) = ∑ₖ φ_{mk}(τ) 𝓛(G_{mk}, Ψ_{mk})`; the Duhamel integrals of this
field, of `F̂_m` and of `Ψ̂_m` are combinations with the same scalar weights (`duhamel_sum_smul`,
`streamDuhamel_sum_smul`); linearity of `𝓛` over all pairs `(m, k)` concludes. -/
theorem linearPart_eq (R : D.SeparatedSolution) (P : FrozenProfile) {a : D.Mode → ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    D.linearPart P a t = P.linearizedOperator (∑ m, duhamel (a m) (D.solution m) t)
      (∑ m, streamDuhamel (a m) (D.solutionStream m) t) := by
  have hint : ∀ m k, IntervalIntegrable (fun r ↦ a m r * R.coeff m k (t - r)) volume 0 t :=
    fun m k ↦ intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) (ha m)
  set w : ∀ m, Fin (R.size m) → ℝ := fun m k ↦ ∫ r in 0..t, a m r * R.coeff m k (t - r)
  -- `𝓛` of a mode at time `τ` is the combination of `𝓛` of its spatial states
  have hL : ∀ m, (fun τ ↦ P.linearizedOperator (D.solution m τ) (D.solutionStream m τ)) =
      fun τ ↦ ∑ k, R.coeff m k τ • P.linearizedOperator (R.field m k) (R.stream m k) := by
    intro m
    funext τ
    rw [R.solution_eq, R.solutionStream_eq]
    exact linearizedOperator_sum_smul _ _ P _ _
      (fun k _ j ↦ (R.differentiable_field m k j).differentiableOn)
      fun k _ ↦ (R.contDiff_stream m k).contDiffOn
  -- the Duhamel integrals of a mode and of its stream are combinations with the weights `w`
  have hF : ∀ m, duhamel (a m) (D.solution m) t = ∑ k, w m k • R.field m k := by
    intro m
    rw [show D.solution m = fun τ ↦ ∑ k, R.coeff m k τ • R.field m k from
      funext (R.solution_eq m)]
    exact duhamel_sum_smul _ _ _ _ fun k _ ↦ hint m k
  have hΨ : ∀ m, streamDuhamel (a m) (D.solutionStream m) t = ∑ k, w m k • R.stream m k := by
    intro m
    rw [show D.solutionStream m = fun τ ↦ ∑ k, R.coeff m k τ • R.stream m k from
      funext (R.solutionStream_eq m)]
    exact streamDuhamel_sum_smul _ _ _ _ fun k _ ↦ hint m k
  -- both sides are the same combination over the pairs `(m, k)`, by the linearity of `𝓛`
  rw [linearPart]
  simp only [hL, hF, hΨ]
  rw [Finset.sum_congr rfl fun m _ ↦ duhamel_sum_smul _ _ _ _ fun k _ ↦ hint m k]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
    linearizedOperator_sum_smul _ _ P _ _
      (fun p _ j ↦ (R.differentiable_field p.1 p.2 j).differentiableOn)
      fun p _ ↦ (R.contDiff_stream p.1 p.2).contDiffOn]

end SeparatedSolution

end FiniteRankData

end Boussinesq.BoundaryBlowup
