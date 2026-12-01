/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVelocityComparison
public import EulerBlowup.Boundary.Stability.FiniteRankNearOrigin
public import EulerBlowup.Boundary.Velocity.IncrementBounds
public import PDE.Analysis.Calculus.Taylor.HalfDisc
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Analysis.HolderGap
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The increments of the velocity-term difference near the origin

## Motivation

The Hölder weights of the energy are singular at the origin, like `|x|^{-5/2}`. The difference
of the Euler and the Boussinesq velocity terms on the finite-rank part must be bounded in the
weighted Hölder seminorms. Do its increments between two close points gain the powers of `|x|`
that the weights lose? (step 4 of the Euler outline, the comparison of Part I, Section 6.4.9;
question `bb-euler`)

## The idea

The jet-corrected velocity-term difference `T = velocityTermDifference c φ ψ G` on a state `G`
with quadratic jets vanishes to third order at the origin
(`abs_velocityTermDifference_component_le`). Its weighted Hölder differences need the
increments with the radial gain `|T(x) - T(z)| ≲ |x|^{5/2} |x - z|^{1/2}` on close pairs
`32 |x - z| ≤ |x|`. Centring the transport at the strain `s`, with `Δu = u - w` the velocity
difference,
`Tⱼ = -(Δu₀ - s x₀) ∂₀Gⱼ - (Δu₁ + s x₁) ∂₁Gⱼ - dⱼ Gⱼ - eⱼ G_{j'} + s Nⱼ`, where `dⱼ`, `eⱼ` are
entries of `∇Δu - s diag(1, -1)` (absent for `j = ω`) and `Nⱼ` is the strain-range remainder
of `G`, which vanishes to third order. The transport factors and `Nⱼ` are Lipschitz with the
radial gain; the gradient entries are only Hölder, with increments
`ε |x|^{1/2} |x - z|^{1/2}`, and multiply components of `G`, which are `O(|x|²)`.

Away from the origin no gain is needed: the sizes and the increments of the factors on the
quadrant inside a radius `R` bound `T` and its Hölder increments. The weighted increments then
follow from the bounds `ψⱼ ≤ 2 |y|^{-5/2}` of the Hölder weights on the punctured unit disc,
their bounds on annuli and the bound of their gradients.

## Main results

All results are criteria: they hold for every state, stream and velocity with the stated
bounds.

* `PerturbationState.strainRangeRemainder` (definition):
  `Nⱼ = λⱼ hⱼ - x₀ ∂₀hⱼ + x₁ ∂₁hⱼ - D²ⱼG(0) (f_{χ,j} - qⱼ)`.
* `velocityTermDifference_omega_eq_strainRange`, `velocityTermDifference_eta_eq_strainRange`,
  `velocityTermDifference_xi_eq_strainRange`: the components centred at the strain.
* `abs_velocityTermDifference_sub_le_of_near`: the increment
  `≲ (ε + S) |x|^{5/2} |x - z|^{1/2}` on close pairs, with the constant `48 (K + K²)`.
* `abs_velocityTermDifference_le_of_far`: inside the radius `R`, for `|x - z| ≤ 1`,
  `|Tⱼ(x)| ≤ 3 (ε + S) (K + K²) (1 + R)` and
  `|Tⱼ(x) - Tⱼ(z)| ≤ 10 (ε + S) (K + K²) (1 + R) |x - z|^{1/2}`.
* `abs_mul_holderWeight_sub_le_of_near`, `abs_mul_holderWeight_sub_le_of_far`: the increments
  of `F ψⱼ` from the size and the increments of `F`, near the origin and on an annulus.
* `holderWeight_le_of_norm_le_one`, `holderWeight_le_of_mem_annulus`,
  `abs_holderWeight_sub_le`: the size and the increments of the Hölder weights.
* `IsVelocityHolderClose.abs_sub_le`: the unweighted increments of the velocity gradients from
  the two Hölder forms.
* `PerturbationState.abs_strainRangeRemainder_sub_le`, `abs_transportFactor_sub_le`,
  `abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant`: the increments of the factors;
  `abs_strainForm_sub_le`, `abs_transportForm_le`, `abs_transportForm_sub_le`: the size and
  the increments of the two algebraic forms.

## Relations

The formulas of the components `velocityTermDifference_omega_eq`,
`velocityTermDifference_eta_eq`, `velocityTermDifference_xi_eq`, the closeness
`IsVelocityStrainClose` and the third-order bound `abs_velocityTermDifference_component_le`
are in `FiniteRankVelocityComparison.lean`. The jet remainder
`PerturbationState.jetRemainder` is in `FiniteRankNearOrigin.lean`, `IsVelocityClose` and
`IsVelocityHolderClose` in `InnerComparisons.lean`, and the bounds of the Hölder weights in
`BoussinesqBlowup/Boundary/Analysis/WeightPowerBounds.lean`.

`FiniteRankVelocityNear.lean` uses the results near the origin, `FiniteRankVelocityFar.lean`
those away from it, and `FiniteRankLocalNear.lean` and `FiniteRankLocalFar.lean` use
`PerturbationState.strainRangeRemainder`.

## What stays open

Nothing in this module. The hypotheses of the criteria are verified for the finite-rank part
in the modules that use them.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

/-! ### The strain-range remainder -/

/-- **The strain-range remainder** of the component `j` of a state: with the jet remainder
`hⱼ = Gⱼ - D²ⱼG(0) qⱼ` and `λ = (1, 1, 3)`,
`Nⱼ = λⱼ hⱼ - x₀ ∂₀hⱼ + x₁ ∂₁hⱼ - D²ⱼG(0) (f_{χ,j} - qⱼ)`. It is the coefficient of the strain in
the component `j` of the velocity-term difference once the transport is centred at the strain;
the monomials drop out since `λⱼ qⱼ - x₀ ∂₀qⱼ + x₁ ∂₁qⱼ = qⱼ`. -/
def _root_.Boussinesq.BoundaryBlowup.PerturbationState.strainRangeRemainder
    (G : PerturbationState) (j : Fin 3) (x : ℝ^2) : ℝ :=
  (![1, 1, 3] : Fin 3 → ℝ) j * G.jetRemainder j x - x 0 * (∂[0] (G.jetRemainder j)) x +
    x 1 * (∂[1] (G.jetRemainder j)) x -
    G.originJet j * ((nonlinearRange j).component j x - jetMonomial j x)

section Identities

variable {c : ℝ} {φ ψ : ℝ^2 → ℝ} (G : PerturbationState) {x : ℝ^2}

/-- **The vorticity component centred at the strain** on the open upper half-plane:
`T_ω = -(Δu₀ - s x₀) ∂₀G_ω - (Δu₁ + s x₁) ∂₁G_ω + s N_ω`. -/
theorem velocityTermDifference_omega_eq_strainRange (hx : x ∈ upperHalfPlane)
    (hG : DifferentiableAt ℝ G.omega x) :
    (velocityTermDifference c φ ψ G).omega x =
      -((rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0 -
            (rescaledStrain c φ - streamStrain ψ) * x 0) * (∂[0] G.omega) x +
          (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 +
            (rescaledStrain c φ - streamStrain ψ) * x 1) * (∂[1] G.omega) x) +
        (rescaledStrain c φ - streamStrain ψ) * G.strainRangeRemainder 0 x := by
  rw [velocityTermDifference_omega_eq G hx]
  have h0 := G.partialDeriv_jetRemainder 0 0 hG
  have h1 := G.partialDeriv_jetRemainder 0 1 hG
  simp only [PerturbationState.strainRangeRemainder]
  rw [h0, h1]
  simp only [PerturbationState.jetRemainder, PerturbationState.component_zero, jetMonomial,
    jetMonomialDeriv, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The `η` component centred at the strain** on the open upper half-plane:
`T_η = -(Δu₀ - s x₀) ∂₀G_η - (Δu₁ + s x₁) ∂₁G_η - (∂₀Δu₀ - s) G_η - ∂₀Δu₁ G_ξ + s N_η`. -/
theorem velocityTermDifference_eta_eq_strainRange (hx : x ∈ upperHalfPlane)
    (hG : DifferentiableAt ℝ G.eta x) :
    (velocityTermDifference c φ ψ G).eta x =
      -((rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0 -
            (rescaledStrain c φ - streamStrain ψ) * x 0) * (∂[0] G.eta) x +
          (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 +
            (rescaledStrain c φ - streamStrain ψ) * x 1) * (∂[1] G.eta) x) -
        ((∂[0] fun y ↦ rescaledVelocity c φ y 0) x - (∂[0] fun y ↦ planarStreamVelocity ψ y 0) x -
          (rescaledStrain c φ - streamStrain ψ)) * G.eta x -
        ((∂[0] fun y ↦ rescaledVelocity c φ y 1) x -
          (∂[0] fun y ↦ planarStreamVelocity ψ y 1) x) * G.xi x +
        (rescaledStrain c φ - streamStrain ψ) * G.strainRangeRemainder 1 x := by
  rw [velocityTermDifference_eta_eq G hx]
  have h0 := G.partialDeriv_jetRemainder 1 0 hG
  have h1 := G.partialDeriv_jetRemainder 1 1 hG
  simp only [PerturbationState.strainRangeRemainder]
  rw [h0, h1]
  simp only [PerturbationState.jetRemainder, PerturbationState.component_one, jetMonomial,
    jetMonomialDeriv, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The `ξ` component centred at the strain** on the open upper half-plane, for `ψ` that is `C²`
at the point:
`T_ξ = -(Δu₀ - s x₀) ∂₀G_ξ - (Δu₁ + s x₁) ∂₁G_ξ - (∂₁Δu₁ + s) G_ξ - ∂₁Δu₀ G_η + s N_ξ`. -/
theorem velocityTermDifference_xi_eq_strainRange (hx : x ∈ upperHalfPlane)
    (hψ : ContDiffAt ℝ 2 ψ x) (hG : DifferentiableAt ℝ G.xi x) :
    (velocityTermDifference c φ ψ G).xi x =
      -((rescaledVelocity c φ x 0 - planarStreamVelocity ψ x 0 -
            (rescaledStrain c φ - streamStrain ψ) * x 0) * (∂[0] G.xi) x +
          (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 +
            (rescaledStrain c φ - streamStrain ψ) * x 1) * (∂[1] G.xi) x) -
        ((∂[1] fun y ↦ rescaledVelocity c φ y 1) x - (∂[1] fun y ↦ planarStreamVelocity ψ y 1) x +
          (rescaledStrain c φ - streamStrain ψ)) * G.xi x -
        ((∂[1] fun y ↦ rescaledVelocity c φ y 0) x -
          (∂[1] fun y ↦ planarStreamVelocity ψ y 0) x) * G.eta x +
        (rescaledStrain c φ - streamStrain ψ) * G.strainRangeRemainder 2 x := by
  rw [velocityTermDifference_xi_eq G hx hψ]
  have h0 := G.partialDeriv_jetRemainder 2 0 hG
  have h1 := G.partialDeriv_jetRemainder 2 1 hG
  simp only [PerturbationState.strainRangeRemainder]
  rw [h0, h1]
  simp only [PerturbationState.jetRemainder, PerturbationState.component_two, jetMonomial,
    jetMonomialDeriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

end Identities

/-! ### Increments of products -/

/-- **The increment of the strain form** `-(a₀ p₀ + a₁ p₁) - d q - b g + s n` between two points,
from the increments and the sizes of its factors: each product `pq` has
`|pq - p'q'| ≤ |p - p'| |q| + |p'| |q - q'|`. -/
theorem abs_strainForm_sub_le {a₀ a₀' a₁ a₁' p₀ p₀' p₁ p₁' d d' q q' b b' g g' s n n' A₁ A₀ Pv Pd
    D₁ D₀ Qv Qd S Nd : ℝ} (ha₀ : |a₀ - a₀'| ≤ A₁) (ha₁ : |a₁ - a₁'| ≤ A₁) (ha₀' : |a₀'| ≤ A₀)
    (ha₁' : |a₁'| ≤ A₀) (hp₀ : |p₀| ≤ Pv) (hp₁ : |p₁| ≤ Pv) (hdp₀ : |p₀ - p₀'| ≤ Pd)
    (hdp₁ : |p₁ - p₁'| ≤ Pd) (hd : |d - d'| ≤ D₁) (hb : |b - b'| ≤ D₁) (hd' : |d'| ≤ D₀)
    (hb' : |b'| ≤ D₀) (hq : |q| ≤ Qv) (hg : |g| ≤ Qv) (hdq : |q - q'| ≤ Qd) (hdg : |g - g'| ≤ Qd)
    (hs : |s| ≤ S) (hn : |n - n'| ≤ Nd) :
    |(-(a₀ * p₀ + a₁ * p₁) - d * q - b * g + s * n) -
        (-(a₀' * p₀' + a₁' * p₁') - d' * q' - b' * g' + s * n')| ≤
      2 * (A₁ * Pv + A₀ * Pd) + 2 * (D₁ * Qv + D₀ * Qd) + S * Nd := by
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans ha₀
  have hA₀ : 0 ≤ A₀ := (abs_nonneg _).trans ha₀'
  have hD₁ : 0 ≤ D₁ := (abs_nonneg _).trans hd
  have hD₀ : 0 ≤ D₀ := (abs_nonneg _).trans hd'
  obtain ⟨l₀, u₀⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le ha₀ hp₀ ha₀' hdp₀ hA₁ hA₀)
  obtain ⟨l₁, u₁⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le ha₁ hp₁ ha₁' hdp₁ hA₁ hA₀)
  obtain ⟨l₂, u₂⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le hd hq hd' hdq hD₁ hD₀)
  obtain ⟨l₃, u₃⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le hb hg hb' hdg hD₁ hD₀)
  have k₄ : |s * n - s * n'| ≤ S * Nd := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hs hn (abs_nonneg _) ((abs_nonneg _).trans hs)
  obtain ⟨l₄, u₄⟩ := abs_le.1 k₄
  rw [abs_le]
  constructor <;> linarith

/-! ### The factors near the origin -/

/-- **Two-point bound on the quadrant inside a disc** from the partial derivatives: the quadrant
and the disc are convex. -/
theorem abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant {g : ℝ^2 → ℝ} {R L : ℝ}
    (hg : ∀ y ∈ quadrant, ‖y‖ < R → DifferentiableAt ℝ g y)
    (hd : ∀ y ∈ quadrant, ‖y‖ < R → |(∂[(0 : Fin 2)] g) y| + |(∂[(1 : Fin 2)] g) y| ≤ L)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ < R) (hz : z ∈ quadrant) (hzR : ‖z‖ < R) :
    |g x - g z| ≤ L * ‖x - z‖ :=
  (convex_quadrant.inter (convex_ball 0 R)).abs_sub_le_mul_norm_sub_of_partialDeriv_le
    (fun y hy ↦ hg y hy.1 (mem_ball_zero_iff.1 hy.2))
    (fun y hy ↦ hd y hy.1 (mem_ball_zero_iff.1 hy.2))
    ⟨hx, mem_ball_zero_iff.2 hxR⟩ ⟨hz, mem_ball_zero_iff.2 hzR⟩

/-- The partial derivatives of `f - g - a yₘ`. -/
private theorem partialDeriv_sub_sub_mul_coord {f g : ℝ^2 → ℝ} {y : ℝ^2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (a : ℝ) (m l : Fin 2) :
    (∂[l] fun w ↦ f w - g w - a * w m) y =
      (∂[l] f) y - (∂[l] g) y - a * (if l = m then 1 else 0) := by
  have hm : DifferentiableAt ℝ (fun w : ℝ^2 ↦ a * w m) y :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y m).differentiableAt.const_mul a
  rw [partialDeriv_sub (f := fun w ↦ f w - g w) (hf.sub hg) hm, partialDeriv_sub hf hg,
    congrFun (partialDeriv_const_mul_fun (f := fun w : ℝ^2 ↦ w m) a l) y, partialDeriv_coord]

/-- **The increments of a transport factor** `Δuₘ - a yₘ` on the quadrant inside the radius `R`,
if its partial derivatives are at most `ε R` there. -/
theorem abs_transportFactor_sub_le {f g : ℝ^2 → ℝ} {a ε R : ℝ} {m : Fin 2}
    (hf : ∀ y ∈ quadrant, ‖y‖ < R → DifferentiableAt ℝ f y)
    (hg : ∀ y ∈ quadrant, ‖y‖ < R → DifferentiableAt ℝ g y)
    (hd : ∀ y ∈ quadrant, ‖y‖ < R → ∀ l : Fin 2,
      |(∂[l] f) y - (∂[l] g) y - a * (if l = m then 1 else 0)| ≤ ε * R)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ < R) (hz : z ∈ quadrant) (hzR : ‖z‖ < R) :
    |(f x - g x - a * x m) - (f z - g z - a * z m)| ≤ 2 * ε * R * ‖x - z‖ := by
  refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant (g := fun w ↦ f w - g w - a * w m)
    (fun y hy hyR ↦ ((hf y hy hyR).sub (hg y hy hyR)).sub
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y m).differentiableAt.const_mul a))
    (fun y hy hyR ↦ ?_) hx hxR hz hzR
  rw [partialDeriv_sub_sub_mul_coord (hf y hy hyR) (hg y hy hyR),
    partialDeriv_sub_sub_mul_coord (hf y hy hyR) (hg y hy hyR)]
  linarith [hd y hy hyR 0, hd y hy hyR 1]

/-- **The increments of the strain-range remainder** on the quadrant inside the radius `R`: from
`|∂hⱼ| ≤ K |y|²`, `|∂∂hⱼ| ≤ K |y|` for the jet remainder `hⱼ`, `|∂(f_{χ,j} - qⱼ)| ≤ K |y|²` and
`|D²ⱼG(0)| ≤ K`, `|Nⱼ(x) - Nⱼ(z)| ≤ (12 K + 2 K²) R² |x - z|`. -/
theorem _root_.Boussinesq.BoundaryBlowup.PerturbationState.abs_strainRangeRemainder_sub_le
    {G : PerturbationState} {j : Fin 3} {R K : ℝ} (hGc : ContDiff ℝ 2 (G.component j))
    (ha : |G.originJet j| ≤ K)
    (h1 : ∀ y ∈ quadrant, ‖y‖ < R → ∀ k : Fin 2, |(∂[k] (G.jetRemainder j)) y| ≤ K * ‖y‖ ^ 2)
    (h2 : ∀ y ∈ quadrant, ‖y‖ < R → ∀ k l : Fin 2,
      |(∂[l] (∂[k] (G.jetRemainder j))) y| ≤ K * ‖y‖)
    (hH : ∀ y ∈ quadrant, ‖y‖ < R → ∀ k : Fin 2,
      |(∂[k] fun y ↦ (nonlinearRange j).component j y - jetMonomial j y) y| ≤ K * ‖y‖ ^ 2)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ < R) (hz : z ∈ quadrant) (hzR : ‖z‖ < R) :
    |G.strainRangeRemainder j x - G.strainRangeRemainder j z| ≤
      (12 * K + 2 * (K * K)) * R ^ 2 * ‖x - z‖ := by
  have hK : 0 ≤ K := (abs_nonneg _).trans ha
  have hR0 : 0 < R := (norm_nonneg x).trans_lt hxR
  have hRc : ContDiff ℝ 2 (G.jetRemainder j) :=
    hGc.sub (contDiff_const.mul ((contDiff_jetMonomial j).of_le (by norm_num)))
  have hHc : ContDiff ℝ 3 fun y ↦ (nonlinearRange j).component j y - jetMonomial j y :=
    ((contDiff_nonlinearRange j j).of_le (by simp)).sub (contDiff_jetMonomial j)
  have hsq : ∀ y : ℝ^2, ‖y‖ < R → ‖y‖ ^ 2 ≤ R ^ 2 := fun y hy ↦
    pow_le_pow_left₀ (norm_nonneg _) hy.le 2
  set h := ‖x - z‖ with hhdef
  have hh0 : 0 ≤ h := norm_nonneg _
  -- the increments of the four pieces
  have dR : |G.jetRemainder j x - G.jetRemainder j z| ≤ 2 * K * R ^ 2 * h := by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (fun y _ _ ↦ hRc.differentiable (by norm_num) y) (fun y hy hyR ↦ ?_) hx hxR hz hzR
    have := mul_le_mul_of_nonneg_left (hsq y hyR) hK
    linarith [h1 y hy hyR 0, h1 y hy hyR 1]
  have dRk : ∀ k : Fin 2, |(∂[k] (G.jetRemainder j)) x - (∂[k] (G.jetRemainder j)) z| ≤
      2 * K * R * h := fun k ↦ by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (fun y _ _ ↦ (contDiff_partialDeriv (n := 1) hRc k).differentiable (by norm_num) y)
      (fun y hy hyR ↦ ?_) hx hxR hz hzR
    have := mul_le_mul_of_nonneg_left hyR.le hK
    linarith [h2 y hy hyR k 0, h2 y hy hyR k 1]
  have dH : |((nonlinearRange j).component j x - jetMonomial j x) -
      ((nonlinearRange j).component j z - jetMonomial j z)| ≤ 2 * K * R ^ 2 * h := by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (g := fun y ↦ (nonlinearRange j).component j y - jetMonomial j y)
      (fun y _ _ ↦ hHc.differentiable (by norm_num) y) (fun y hy hyR ↦ ?_) hx hxR hz hzR
    have := mul_le_mul_of_nonneg_left (hsq y hyR) hK
    linarith [hH y hy hyR 0, hH y hy hyR 1]
  have hxz : ∀ k : Fin 2, |x k - z k| ≤ h := fun k ↦ by
    simpa using PiLp.norm_apply_le (x - z) k
  have hzk : ∀ k : Fin 2, |z k| ≤ R := fun k ↦
    ((PiLp.norm_apply_le z k).trans hzR.le).trans' (by rw [Real.norm_eq_abs])
  have pk : ∀ k : Fin 2, |x k * (∂[k] (G.jetRemainder j)) x - z k * (∂[k] (G.jetRemainder j)) z| ≤
      3 * K * R ^ 2 * h := fun k ↦ by
    have hq : |(∂[k] (G.jetRemainder j)) x| ≤ K * R ^ 2 :=
      (h1 x hx hxR k).trans (mul_le_mul_of_nonneg_left (hsq x hxR) hK)
    have := abs_mul_sub_mul_le_of_le (hxz k) hq (hzk k) (dRk k) hh0 hR0.le
    calc _ ≤ h * (K * R ^ 2) + R * (2 * K * R * h) := this
      _ = 3 * K * R ^ 2 * h := by ring
  have hlam : |(![1, 1, 3] : Fin 3 → ℝ) j| ≤ 3 := by
    fin_cases j <;> norm_num
  have dlam : |(![1, 1, 3] : Fin 3 → ℝ) j * G.jetRemainder j x -
      (![1, 1, 3] : Fin 3 → ℝ) j * G.jetRemainder j z| ≤ 3 * (2 * K * R ^ 2 * h) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hlam dR (abs_nonneg _) (by norm_num)
  have da : |G.originJet j * ((nonlinearRange j).component j x - jetMonomial j x) -
      G.originJet j * ((nonlinearRange j).component j z - jetMonomial j z)| ≤
        K * (2 * K * R ^ 2 * h) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul ha dH (abs_nonneg _) hK
  simp only [PerturbationState.strainRangeRemainder]
  obtain ⟨l₁, u₁⟩ := abs_le.1 dlam
  obtain ⟨l₂, u₂⟩ := abs_le.1 (pk 0)
  obtain ⟨l₃, u₃⟩ := abs_le.1 (pk 1)
  obtain ⟨l₄, u₄⟩ := abs_le.1 da
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The increments near the origin -/

/-- The arithmetic of the increments near the origin: the sizes of the factors give at most
`48 (ε + S) (K + K²) r² W` for `|x - z| ≤ W`. -/
private theorem strainForm_bound_le {ε S K r h W : ℝ} (hε : 0 ≤ ε) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hh : 0 ≤ h) (hhW : h ≤ W) :
    2 * (2 * ε * (2 * r) * h * (K * r) + ε * (2 * r) ^ 2 * (2 * K * h)) +
        2 * (ε * W * (K * r ^ 2) + ε * (2 * r) * (2 * K * (2 * r) * h)) +
        S * ((12 * K + 2 * (K * K)) * (2 * r) ^ 2 * h) ≤
      48 * (ε + S) * (K + K * K) * (r ^ 2 * W) := by
  have hW : 0 ≤ W := hh.trans hhW
  have hY : r ^ 2 * h ≤ r ^ 2 * W := mul_le_mul_of_nonneg_left hhW (by positivity)
  have c1 : 0 ≤ 40 * ε * K + 48 * S * K + 8 * S * (K * K) := by positivity
  have c2 : 0 ≤ (6 * ε * K + 48 * ε * (K * K) + 40 * S * (K * K)) * (r ^ 2 * W) := by
    positivity
  have c3 := mul_le_mul_of_nonneg_left hY c1
  have e : 2 * (2 * ε * (2 * r) * h * (K * r) + ε * (2 * r) ^ 2 * (2 * K * h)) +
        2 * (ε * W * (K * r ^ 2) + ε * (2 * r) * (2 * K * (2 * r) * h)) +
        S * ((12 * K + 2 * (K * K)) * (2 * r) ^ 2 * h) =
      (40 * ε * K + 48 * S * K + 8 * S * (K * K)) * (r ^ 2 * h) + 2 * ε * K * (r ^ 2 * W) := by
    ring
  have e' : 48 * (ε + S) * (K + K * K) * (r ^ 2 * W) =
      (40 * ε * K + 48 * S * K + 8 * S * (K * K)) * (r ^ 2 * W) + 2 * ε * K * (r ^ 2 * W) +
        (6 * ε * K + 48 * ε * (K * K) + 40 * S * (K * K)) * (r ^ 2 * W) := by ring
  rw [e, e']
  linarith

/-- **The increments of the velocity-term difference near the origin**: let `x`, `z` be points of
the quadrant with `32 |x - z| ≤ |x|` and `U` the quadrant inside `2 |x|`. If on `U` the 3D velocity
is differentiable, `ψ` is `C²`, the velocities are `ε`-close to the strain `s` to second order
(`IsVelocityStrainClose`), the velocity-gradient differences have increments
`ε |x|^{1/2} |x - z|^{1/2}`, `|s| ≤ S`, the components of `G` are `C²` with `|D²ⱼG(0)| ≤ K` and on
`U`: `|Gⱼ| ≤ K |y|²`, `|∂Gⱼ| ≤ K |y|`, `|∂∂Gⱼ| ≤ K`, `|∂hⱼ| ≤ K |y|²`, `|∂∂hⱼ| ≤ K |y|` for the jet
remainders and `|∂(f_{χ,j} - qⱼ)| ≤ K |y|²`, then every component has
`|Tⱼ(x) - Tⱼ(z)| ≤ 48 (ε + S) (K + K²) |x|² |x|^{1/2} |x - z|^{1/2}`. -/
theorem abs_velocityTermDifference_sub_le_of_near {c ε S K : ℝ} {φ ψ : ℝ^2 → ℝ}
    {G : PerturbationState} {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxz : 32 * ‖x - z‖ ≤ ‖x‖) (hε : 0 ≤ ε)
    (hu : ∀ y ∈ quadrant, ‖y‖ < 2 * ‖x‖ → ∀ k : Fin 2,
      DifferentiableAt ℝ (fun w ↦ rescaledVelocity c φ w k) y)
    (hψ : ∀ y ∈ quadrant, ‖y‖ < 2 * ‖x‖ → ContDiffAt ℝ 2 ψ y)
    (hV : ∀ y ∈ quadrant, ‖y‖ < 2 * ‖x‖ → IsVelocityStrainClose (rescaledVelocity c φ)
      (planarStreamVelocity ψ) (rescaledStrain c φ - streamStrain ψ) ε y)
    (hI : ∀ j k : Fin 2, |((∂[k] fun y ↦ rescaledVelocity c φ y j) x -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
        ((∂[k] fun y ↦ rescaledVelocity c φ y j) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤
        ε * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hs : |rescaledStrain c φ - streamStrain ψ| ≤ S)
    (hGc : ∀ j, ContDiff ℝ 2 (G.component j)) (ha : ∀ j, |G.originJet j| ≤ K)
    (hG : ∀ j, ∀ y ∈ quadrant, ‖y‖ < 2 * ‖x‖ →
      |G.component j y| ≤ K * ‖y‖ ^ 2 ∧ (∀ k : Fin 2, |(∂[k] (G.component j)) y| ≤ K * ‖y‖) ∧
      (∀ k l : Fin 2, |(∂[l] (∂[k] (G.component j))) y| ≤ K) ∧
      (∀ k : Fin 2, |(∂[k] (G.jetRemainder j)) y| ≤ K * ‖y‖ ^ 2) ∧
      (∀ k l : Fin 2, |(∂[l] (∂[k] (G.jetRemainder j))) y| ≤ K * ‖y‖) ∧
      ∀ k : Fin 2, |(∂[k] fun y ↦ (nonlinearRange j).component j y - jetMonomial j y) y| ≤
        K * ‖y‖ ^ 2) (j : Fin 3) :
    |(velocityTermDifference c φ ψ G).component j x -
        (velocityTermDifference c φ ψ G).component j z| ≤
      48 * (ε + S) * (K + K * K) * (‖x‖ ^ 2 * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))) := by
  set r := ‖x‖ with hr
  set h := ‖x - z‖ with hh
  set s := rescaledStrain c φ - streamStrain ψ with hsdef
  have hr0 : 0 < r := norm_pos_iff.2 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx)
  have hh0 : 0 ≤ h := norm_nonneg _
  have hhr : h ≤ r := by linarith
  have hzr : ‖z‖ < 2 * r := by
    have h1 := norm_sub_norm_le z x
    rw [norm_sub_rev] at h1
    linarith
  have hxr : r < 2 * r := by linarith
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hK : 0 ≤ K := (abs_nonneg _).trans (ha 0)
  have hco : ∀ (y : ℝ^2) (k : Fin 2), |y k| ≤ ‖y‖ := fun y k ↦ by
    simpa using PiLp.norm_apply_le y k
  have hw : ∀ y ∈ quadrant, ‖y‖ < 2 * r → ∀ k : Fin 2,
      DifferentiableAt ℝ (fun w ↦ planarStreamVelocity ψ w k) y := fun y hy hyr k ↦
    (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp y
      ((contDiffAt_planarStreamVelocity (n := 1) (hψ y hy hyr)).differentiableAt (by norm_num))
  set W := r ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) with hW
  have hhW : h ≤ W := le_rpow_half_mul_rpow_half hh0 hhr
  have hI' : ∀ j k : Fin 2, |((∂[k] fun y ↦ rescaledVelocity c φ y j) x -
        (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
      ((∂[k] fun y ↦ rescaledVelocity c φ y j) z -
        (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤ ε * W := fun j k ↦
    (hI j k).trans_eq (by rw [hW]; ring)
  -- the transport factors
  have hd0 : ∀ y ∈ quadrant, ‖y‖ < 2 * r → ∀ l : Fin 2,
      |(∂[l] fun w ↦ rescaledVelocity c φ w 0) y - (∂[l] fun w ↦ planarStreamVelocity ψ w 0) y -
        s * (if l = (0 : Fin 2) then 1 else 0)| ≤ ε * (2 * r) := by
    intro y hy hyr l
    have hV' := hV y hy hyr
    have hy' : ε * ‖y‖ ≤ ε * (2 * r) := mul_le_mul_of_nonneg_left hyr.le hε
    fin_cases l
    · simpa using hV'.deriv_zero_zero.trans hy'
    · simpa using hV'.deriv_one_zero.trans hy'
  have hd1 : ∀ y ∈ quadrant, ‖y‖ < 2 * r → ∀ l : Fin 2,
      |(∂[l] fun w ↦ rescaledVelocity c φ w 1) y - (∂[l] fun w ↦ planarStreamVelocity ψ w 1) y -
        -s * (if l = (1 : Fin 2) then 1 else 0)| ≤ ε * (2 * r) := by
    intro y hy hyr l
    have hV' := hV y hy hyr
    have hy' : ε * ‖y‖ ≤ ε * (2 * r) := mul_le_mul_of_nonneg_left hyr.le hε
    fin_cases l
    · simpa using hV'.deriv_zero_one.trans hy'
    · simpa using hV'.deriv_one_one.trans hy'
  have hA₀ := abs_transportFactor_sub_le (a := s) (m := 0) (fun y hy hyr ↦ hu y hy hyr 0)
    (fun y hy hyr ↦ hw y hy hyr 0) hd0 hx hxr hz hzr
  have hA₁ : |(rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 + s * x 1) -
      (rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 + s * z 1)| ≤
        2 * ε * (2 * r) * h := by
    have h1 := abs_transportFactor_sub_le (a := -s) (m := 1) (fun y hy hyr ↦ hu y hy hyr 1)
      (fun y hy hyr ↦ hw y hy hyr 1) hd1 hx hxr hz hzr
    have e : (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 + s * x 1) -
        (rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 + s * z 1) =
        (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 - -s * x 1) -
        (rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 - -s * z 1) := by ring
    rw [e]; exact h1
  have hVz := hV z hz hzr
  have hz2 : ‖z‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzr.le 2
  have hA₀z : |rescaledVelocity c φ z 0 - planarStreamVelocity ψ z 0 - s * z 0| ≤
      ε * (2 * r) ^ 2 := by
    refine hVz.horizontal.trans (mul_le_mul_of_nonneg_left ?_ hε)
    have : z 0 * ‖z‖ ≤ ‖z‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hco z 0)) (norm_nonneg _)
    nlinarith
  have hA₁z : |rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 + s * z 1| ≤
      ε * (2 * r) ^ 2 :=
    hVz.vertical.trans (mul_le_mul_of_nonneg_left hz2 hε)
  have hzε : ε * ‖z‖ ≤ ε * (2 * r) := mul_le_mul_of_nonneg_left hzr.le hε
  -- the factors of `G`
  have hGd : ∀ i (y : ℝ^2), DifferentiableAt ℝ (G.component i) y := fun i y ↦
    (hGc i).differentiable (by norm_num) y
  have hP : ∀ i (k : Fin 2), |(∂[k] (G.component i)) x| ≤ K * r := fun i k ↦
    (hG i x hx hxr).2.1 k
  have hdP : ∀ i (k : Fin 2), |(∂[k] (G.component i)) x - (∂[k] (G.component i)) z| ≤
      2 * K * h := fun i k ↦ by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (fun y _ _ ↦ (contDiff_partialDeriv (n := 1) (hGc i) k).differentiable (by norm_num) y)
      (fun y hy hyr ↦ ?_) hx hxr hz hzr
    linarith [(hG i y hy hyr).2.2.1 k 0, (hG i y hy hyr).2.2.1 k 1]
  have hQ : ∀ i, |G.component i x| ≤ K * r ^ 2 := fun i ↦ (hG i x hx hxr).1
  have hdQ : ∀ i, |G.component i x - G.component i z| ≤ 2 * K * (2 * r) * h := fun i ↦ by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant (fun y _ _ ↦ hGd i y)
      (fun y hy hyr ↦ ?_) hx hxr hz hzr
    have := mul_le_mul_of_nonneg_left hyr.le hK
    linarith [(hG i y hy hyr).2.1 0, (hG i y hy hyr).2.1 1]
  have hN : ∀ i, |G.strainRangeRemainder i x - G.strainRangeRemainder i z| ≤
      (12 * K + 2 * (K * K)) * (2 * r) ^ 2 * h := fun i ↦
    PerturbationState.abs_strainRangeRemainder_sub_le (hGc i) (ha i)
      (fun y hy hyr ↦ (hG i y hy hyr).2.2.2.1) (fun y hy hyr ↦ (hG i y hy hyr).2.2.2.2.1)
      (fun y hy hyr ↦ (hG i y hy hyr).2.2.2.2.2) hx hxr hz hzr
  have hfin := strainForm_bound_le (r := r) hε hS hK hh0 hhW
  have h00 : |(0 : ℝ) - 0| ≤ ε * W := by rw [sub_self, abs_zero]; positivity
  have h0 : |(0 : ℝ)| ≤ ε * (2 * r) := by rw [abs_zero]; positivity
  -- the three components
  have c0 : |(velocityTermDifference c φ ψ G).omega x -
      (velocityTermDifference c φ ψ G).omega z| ≤
        48 * (ε + S) * (K + K * K) * (r ^ 2 * W) := by
    rw [velocityTermDifference_omega_eq_strainRange G hx.2 (hGd 0 x),
      velocityTermDifference_omega_eq_strainRange G hz.2 (hGd 0 z)]
    have e : ∀ a b p q n a' b' p' q' n' : ℝ, (-(a * p + b * q) + s * n) -
        (-(a' * p' + b' * q') + s * n') =
        (-(a * p + b * q) - 0 * 0 - 0 * 0 + s * n) -
          (-(a' * p' + b' * q') - 0 * 0 - 0 * 0 + s * n') := fun _ _ _ _ _ _ _ _ _ _ ↦ by ring
    rw [e]
    have hq0 : |(0 : ℝ)| ≤ K * r ^ 2 := by rw [abs_zero]; positivity
    have hdq0 : |(0 : ℝ) - 0| ≤ 2 * K * (2 * r) * h := by rw [sub_self, abs_zero]; positivity
    exact (abs_strainForm_sub_le hA₀ hA₁ hA₀z hA₁z (hP 0 0) (hP 0 1) (hdP 0 0) (hdP 0 1) h00 h00
      h0 h0 hq0 hq0 hdq0 hdq0 hs (hN 0)).trans hfin
  have c1 : |(velocityTermDifference c φ ψ G).eta x -
      (velocityTermDifference c φ ψ G).eta z| ≤
        48 * (ε + S) * (K + K * K) * (r ^ 2 * W) := by
    rw [velocityTermDifference_eta_eq_strainRange G hx.2 (hGd 1 x),
      velocityTermDifference_eta_eq_strainRange G hz.2 (hGd 1 z)]
    have hd : |((∂[0] fun y ↦ rescaledVelocity c φ y 0) x -
          (∂[0] fun y ↦ planarStreamVelocity ψ y 0) x - s) -
        ((∂[0] fun y ↦ rescaledVelocity c φ y 0) z -
          (∂[0] fun y ↦ planarStreamVelocity ψ y 0) z - s)| ≤ ε * W := by
      have e : ∀ a b p q : ℝ, (a - b - s) - (p - q - s) = (a - b) - (p - q) := fun _ _ _ _ ↦ by
        ring
      rw [e]; exact hI' 0 0
    exact (abs_strainForm_sub_le hA₀ hA₁ hA₀z hA₁z (hP 1 0) (hP 1 1) (hdP 1 0) (hdP 1 1) hd
      (hI' 1 0) (hVz.deriv_zero_zero.trans hzε) (hVz.deriv_zero_one.trans hzε) (hQ 1) (hQ 2)
      (hdQ 1) (hdQ 2) hs (hN 1)).trans hfin
  have c2 : |(velocityTermDifference c φ ψ G).xi x -
      (velocityTermDifference c φ ψ G).xi z| ≤
        48 * (ε + S) * (K + K * K) * (r ^ 2 * W) := by
    rw [velocityTermDifference_xi_eq_strainRange G hx.2 (hψ x hx hxr) (hGd 2 x),
      velocityTermDifference_xi_eq_strainRange G hz.2 (hψ z hz hzr) (hGd 2 z)]
    have hd : |((∂[1] fun y ↦ rescaledVelocity c φ y 1) x -
          (∂[1] fun y ↦ planarStreamVelocity ψ y 1) x + s) -
        ((∂[1] fun y ↦ rescaledVelocity c φ y 1) z -
          (∂[1] fun y ↦ planarStreamVelocity ψ y 1) z + s)| ≤ ε * W := by
      have e : ∀ a b p q : ℝ, (a - b + s) - (p - q + s) = (a - b) - (p - q) := fun _ _ _ _ ↦ by
        ring
      rw [e]; exact hI' 1 1
    exact (abs_strainForm_sub_le hA₀ hA₁ hA₀z hA₁z (hP 2 0) (hP 2 1) (hdP 2 0) (hdP 2 1) hd
      (hI' 0 1) (hVz.deriv_one_one.trans hzε) (hVz.deriv_one_zero.trans hzε) (hQ 2) (hQ 1)
      (hdQ 2) (hdQ 1) hs (hN 2)).trans hfin
  fin_cases j
  · simpa using c0
  · simpa using c1
  · simpa using c2

/-! ### The Hölder weights near the origin and on annuli -/

/-- `ψⱼ ≤ 2 |y|^{-5/2}` on the punctured unit disc (`holderWeight_bounds`; `ψ₁ ≤ 2 |y|⁻²`). -/
theorem holderWeight_le_of_norm_le_one (j : Fin 3) {y : ℝ^2} (hy : y ≠ 0) (hy1 : ‖y‖ ≤ 1) :
    holderWeight j y ≤ 2 * ‖y‖ ^ (-(5 / 2) : ℝ) := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨-, -, -, -, h1, -⟩ := holderWeight_bounds hy
  obtain ⟨h0, h12⟩ := h1 hy1
  have h25 : ‖y‖ ^ (-2 : ℝ) ≤ ‖y‖ ^ (-(5 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hy1 (by norm_num)
  have h2 : holderWeight 2 y = holderWeight 1 y := (congrFun holderWeight_one_eq_two y).symm
  fin_cases j
  · exact h0.trans (by linarith)
  · exact h12
  · exact h2.trans_le h12

/-- `ψⱼ ≤ 2 ρ^{-5/2} + 2 R^{1/6}` on the annulus `ρ ≤ |y| ≤ R`, `0 < ρ ≤ 1 ≤ R`. -/
theorem holderWeight_le_of_mem_annulus (j : Fin 3) {ρ R : ℝ} {y : ℝ^2} (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hy : ρ ≤ ‖y‖) (hyR : ‖y‖ ≤ R) :
    holderWeight j y ≤ 2 * ρ ^ (-(5 / 2) : ℝ) + 2 * R ^ (1 / 6 : ℝ) := by
  have hr : 0 < ‖y‖ := hρ.trans_le hy
  have hy0 : y ≠ 0 := norm_pos_iff.1 hr
  have hRp : 0 ≤ 2 * R ^ (1 / 6 : ℝ) := by positivity
  have hρp : 0 ≤ 2 * ρ ^ (-(5 / 2) : ℝ) := by positivity
  by_cases h1 : ‖y‖ ≤ 1
  · have h := holderWeight_le_of_norm_le_one j hy0 h1
    have : ‖y‖ ^ (-(5 / 2) : ℝ) ≤ ρ ^ (-(5 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hρ hy (by norm_num)
    linarith
  · push Not at h1
    obtain ⟨-, -, -, -, -, h2⟩ := holderWeight_bounds hy0
    obtain ⟨h0, h12⟩ := h2 h1.le
    have hR1 : 1 ≤ R ^ (1 / 6 : ℝ) := Real.one_le_rpow hR (by norm_num)
    have e0 : ‖y‖ ^ (-(1 / 6) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num)
    have e1 : ‖y‖ ^ (1 / 6 : ℝ) ≤ R ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hr.le hyR (by norm_num)
    have h22 : holderWeight 2 y = holderWeight 1 y := (congrFun holderWeight_one_eq_two y).symm
    fin_cases j
    · change holderWeight 0 y ≤ _
      linarith
    · change holderWeight 1 y ≤ _
      linarith
    · change holderWeight 2 y ≤ _
      linarith

/-- **The increments of the Hölder weights**: for `|x - z| < |x|`, if `(5/2) ψⱼ(y)/|y| ≤ L` on the
closed ball of radius `|x - z|` around `x`, then `|ψⱼ(x) - ψⱼ(z)| ≤ L |x - z|`
(`norm_fderiv_holderWeight_le`; the ball avoids the origin). -/
theorem abs_holderWeight_sub_le (j : Fin 3) {x z : ℝ^2} {L : ℝ} (hxz : ‖x - z‖ < ‖x‖)
    (hL : ∀ y : ℝ^2, ‖y - x‖ ≤ ‖x - z‖ → 5 / 2 * holderWeight j y / ‖y‖ ≤ L) :
    |holderWeight j x - holderWeight j z| ≤ L * ‖x - z‖ := by
  have hy0 : ∀ y ∈ Metric.closedBall x ‖x - z‖, y ≠ 0 := by
    intro y hy h0
    rw [h0, Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hy
    linarith
  have hz : z ∈ Metric.closedBall x ‖x - z‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have h := (convex_closedBall x ‖x - z‖).norm_image_sub_le_of_norm_fderiv_le
    (f := holderWeight j) (C := L)
    (fun y hy ↦ (hasFDerivAt_holderWeight j (hy0 y hy)).differentiableAt)
    (fun y hy ↦ (norm_fderiv_holderWeight_le j (hy0 y hy)).trans
      (hL y (by rwa [Metric.mem_closedBall, dist_eq_norm] at hy)))
    hz (Metric.mem_closedBall_self (norm_nonneg _))
  rwa [Real.norm_eq_abs] at h

/-- `2^{5/2} ≤ 6`. -/
private theorem two_rpow_five_halves_le : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 6 := by
  have e : (2 : ℝ) ^ (5 / 2 : ℝ) = 2 ^ (2 : ℝ) * 2 ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hs : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  rw [e, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  linarith

/-- **The weighted increments near the origin**: for `x`, `z` in the quadrant with
`32 |x - z| ≤ |x| ≤ 1/2`, `|F(x) - F(z)| ≤ A |x|² |x|^{1/2} |x - z|^{1/2}` and `|F(z)| ≤ A |z|³`
give `|F(x) ψⱼ(x) - F(z) ψⱼ(z)| ≤ 482 A |x - z|^{1/2}`: `ψⱼ ≤ 2 |x|^{-5/2}` and
`|ψⱼ(x) - ψⱼ(z)| ≤ 60 |x|^{-7/2} |x - z|`. -/
theorem abs_mul_holderWeight_sub_le_of_near (j : Fin 3) {F : ℝ^2 → ℝ} {A : ℝ} {x z : ℝ^2}
    (hA : 0 ≤ A) (hx : x ∈ quadrant) (hx1 : ‖x‖ ≤ 1 / 2) (hxz : 32 * ‖x - z‖ ≤ ‖x‖)
    (hF : |F x - F z| ≤ A * (‖x‖ ^ 2 * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))))
    (hFz : |F z| ≤ A * ‖z‖ ^ 3) :
    |F x * holderWeight j x - F z * holderWeight j z| ≤ 482 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set r := ‖x‖ with hr
  set h := ‖x - z‖ with hh
  have hx0 : x ≠ 0 := Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx
  have hr0 : 0 < r := norm_pos_iff.2 hx0
  have hh0 : 0 ≤ h := norm_nonneg _
  have hzr : ‖z‖ ≤ 2 * r := by
    have h1 := norm_sub_norm_le z x
    rw [norm_sub_rev] at h1
    linarith
  -- the weight at `x`
  have hψx : holderWeight j x ≤ 2 * r ^ (-(5 / 2) : ℝ) :=
    holderWeight_le_of_norm_le_one j hx0 (by linarith)
  have hψx0 : 0 ≤ holderWeight j x := (holderWeight_pos j hx0).le
  -- the increment of the weight
  have hp52 : (r / 2) ^ (-(5 / 2) : ℝ) ≤ 6 * r ^ (-(5 / 2) : ℝ) := by
    rw [Real.div_rpow hr0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
    have := Real.rpow_nonneg hr0.le (-(5 / 2) : ℝ)
    nlinarith [two_rpow_five_halves_le]
  have hdψ : |holderWeight j x - holderWeight j z| ≤ 60 * r ^ (-(5 / 2) : ℝ) / r * h := by
    refine abs_holderWeight_sub_le j (by linarith) fun y hy ↦ ?_
    have hy1 : r / 2 ≤ ‖y‖ := by
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at this
      linarith
    have hy2 : ‖y‖ ≤ 1 := by
      have := norm_le_norm_add_norm_sub' y x
      linarith
    have hyp : 0 < ‖y‖ := by linarith
    have hψy := holderWeight_le_of_norm_le_one j (norm_pos_iff.1 hyp) hy2
    have hm : ‖y‖ ^ (-(5 / 2) : ℝ) ≤ (r / 2) ^ (-(5 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hy1 (by norm_num)
    have hq : 0 ≤ r ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hr0.le _
    rw [div_le_iff₀ hyp]
    calc 5 / 2 * holderWeight j y ≤ 5 / 2 * (2 * (6 * r ^ (-(5 / 2) : ℝ))) := by
          nlinarith
      _ = 60 * r ^ (-(5 / 2) : ℝ) / r * (r / 2) := by field_simp; ring
      _ ≤ 60 * r ^ (-(5 / 2) : ℝ) / r * ‖y‖ :=
          mul_le_mul_of_nonneg_left hy1 (by positivity)
  -- the powers of `r`
  have e1 : r ^ 2 * r ^ (1 / 2 : ℝ) * r ^ (-(5 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
  have e2 : r ^ 3 * (r ^ (-(5 / 2) : ℝ) / r) = r ^ (1 / 2 : ℝ) / r := by
    rw [← Real.rpow_natCast, mul_div_assoc', ← Real.rpow_add hr0]; norm_num
  have hhW : r ^ (1 / 2 : ℝ) * h ≤ r * h ^ (1 / 2 : ℝ) := by
    have h1 := le_rpow_half_mul_rpow_half hh0 (show h ≤ r by linarith)
    have h2 : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by
      rw [← Real.rpow_add hr0]; norm_num
    calc r ^ (1 / 2 : ℝ) * h ≤ r ^ (1 / 2 : ℝ) * (r ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r * h ^ (1 / 2 : ℝ) := by rw [← mul_assoc, h2]
  have hz3 : ‖z‖ ^ 3 ≤ 8 * r ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hzr 3
    nlinarith
  -- the two terms
  have t1 : |F x - F z| * holderWeight j x ≤ 2 * A * h ^ (1 / 2 : ℝ) := by
    calc |F x - F z| * holderWeight j x
        ≤ A * (r ^ 2 * (r ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ))) * (2 * r ^ (-(5 / 2) : ℝ)) :=
          mul_le_mul hF hψx hψx0 (by positivity)
      _ = 2 * A * h ^ (1 / 2 : ℝ) * (r ^ 2 * r ^ (1 / 2 : ℝ) * r ^ (-(5 / 2) : ℝ)) := by ring
      _ = 2 * A * h ^ (1 / 2 : ℝ) := by rw [e1, mul_one]
  have t2 : |F z| * |holderWeight j x - holderWeight j z| ≤ 480 * A * h ^ (1 / 2 : ℝ) := by
    calc |F z| * |holderWeight j x - holderWeight j z|
        ≤ (A * (8 * r ^ 3)) * (60 * r ^ (-(5 / 2) : ℝ) / r * h) :=
          mul_le_mul (hFz.trans (mul_le_mul_of_nonneg_left hz3 hA)) hdψ (abs_nonneg _)
            (by positivity)
      _ = 480 * A * (r ^ 3 * (r ^ (-(5 / 2) : ℝ) / r)) * h := by ring
      _ = 480 * A * (r ^ (1 / 2 : ℝ) * h) / r := by rw [e2]; ring
      _ ≤ 480 * A * (r * h ^ (1 / 2 : ℝ)) / r := by
          gcongr
      _ = 480 * A * h ^ (1 / 2 : ℝ) := by field_simp
  have e : F x * holderWeight j x - F z * holderWeight j z =
      (F x - F z) * holderWeight j x + F z * (holderWeight j x - holderWeight j z) := by ring
  rw [e]
  calc _ ≤ |(F x - F z) * holderWeight j x| + |F z * (holderWeight j x - holderWeight j z)| :=
        abs_add_le _ _
    _ = |F x - F z| * holderWeight j x + |F z| * |holderWeight j x - holderWeight j z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hψx0]
    _ ≤ 2 * A * h ^ (1 / 2 : ℝ) + 480 * A * h ^ (1 / 2 : ℝ) := add_le_add t1 t2
    _ = 482 * A * h ^ (1 / 2 : ℝ) := by ring

/-! ### The velocity-term difference away from the origin -/

/-- **The size of the transport form** `-(a₀ p₀ + a₁ p₁) + (k s - d) q - b g - s (e n)`,
`|k| ≤ 2`. -/
theorem abs_transportForm_le {a₀ a₁ p₀ p₁ k s d q b g e n A Pv S D Qv E Nv : ℝ}
    (ha₀ : |a₀| ≤ A) (ha₁ : |a₁| ≤ A) (hp₀ : |p₀| ≤ Pv) (hp₁ : |p₁| ≤ Pv) (hk : |k| ≤ 2)
    (hs : |s| ≤ S) (hd : |d| ≤ D) (hb : |b| ≤ D) (hq : |q| ≤ Qv) (hg : |g| ≤ Qv) (he : |e| ≤ E)
    (hn : |n| ≤ Nv) :
    |-(a₀ * p₀ + a₁ * p₁) + (k * s - d) * q - b * g - s * (e * n)| ≤
      2 * A * Pv + (2 * S + 2 * D) * Qv + S * (E * Nv) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha₀
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hD : 0 ≤ D := (abs_nonneg _).trans hd
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  have k₀ : |a₀ * p₀| ≤ A * Pv := by rw [abs_mul]; exact mul_le_mul ha₀ hp₀ (abs_nonneg _) hA
  have k₁ : |a₁ * p₁| ≤ A * Pv := by rw [abs_mul]; exact mul_le_mul ha₁ hp₁ (abs_nonneg _) hA
  have hks : |k * s - d| ≤ 2 * S + D := by
    have : |k * s| ≤ 2 * S := by rw [abs_mul]; exact mul_le_mul hk hs (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (add_le_add this hd)
  have k₂ : |(k * s - d) * q| ≤ (2 * S + D) * Qv := by
    rw [abs_mul]; exact mul_le_mul hks hq (abs_nonneg _) (by positivity)
  have k₃ : |b * g| ≤ D * Qv := by rw [abs_mul]; exact mul_le_mul hb hg (abs_nonneg _) hD
  have k₄ : |s * (e * n)| ≤ S * (E * Nv) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hs (mul_le_mul he hn (abs_nonneg _) hE) (by positivity) hS
  obtain ⟨l₀, u₀⟩ := abs_le.1 k₀
  obtain ⟨l₁, u₁⟩ := abs_le.1 k₁
  obtain ⟨l₂, u₂⟩ := abs_le.1 k₂
  obtain ⟨l₃, u₃⟩ := abs_le.1 k₃
  obtain ⟨l₄, u₄⟩ := abs_le.1 k₄
  rw [abs_le]
  constructor <;> nlinarith

/-- **The increment of the transport form** `-(a₀ p₀ + a₁ p₁) + (k s - d) q - b g - s (e n)`,
`|k| ≤ 2`, from the increments and the sizes of its factors. -/
theorem abs_transportForm_sub_le {a₀ a₀' a₁ a₁' p₀ p₀' p₁ p₁' k s d d' q q' b b' g g' e n n'
    A₁ A₀ Pv Pd S D₁ D₀ Qv Qd E Nd : ℝ}
    (ha₀ : |a₀ - a₀'| ≤ A₁) (ha₁ : |a₁ - a₁'| ≤ A₁) (ha₀' : |a₀'| ≤ A₀) (ha₁' : |a₁'| ≤ A₀)
    (hp₀ : |p₀| ≤ Pv) (hp₁ : |p₁| ≤ Pv) (hdp₀ : |p₀ - p₀'| ≤ Pd) (hdp₁ : |p₁ - p₁'| ≤ Pd)
    (hk : |k| ≤ 2) (hs : |s| ≤ S) (hd : |d - d'| ≤ D₁) (hb : |b - b'| ≤ D₁) (hd' : |d'| ≤ D₀)
    (hb' : |b'| ≤ D₀) (hq : |q| ≤ Qv) (hg : |g| ≤ Qv) (hdq : |q - q'| ≤ Qd)
    (hdg : |g - g'| ≤ Qd) (he : |e| ≤ E) (hn : |n - n'| ≤ Nd) :
    |(-(a₀ * p₀ + a₁ * p₁) + (k * s - d) * q - b * g - s * (e * n)) -
        (-(a₀' * p₀' + a₁' * p₁') + (k * s - d') * q' - b' * g' - s * (e * n'))| ≤
      2 * (A₁ * Pv + A₀ * Pd) + 2 * S * Qd + 2 * (D₁ * Qv + D₀ * Qd) + S * (E * Nd) := by
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans ha₀
  have hA₀ : 0 ≤ A₀ := (abs_nonneg _).trans ha₀'
  have hD₁ : 0 ≤ D₁ := (abs_nonneg _).trans hd
  have hD₀ : 0 ≤ D₀ := (abs_nonneg _).trans hd'
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  obtain ⟨l₀, u₀⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le ha₀ hp₀ ha₀' hdp₀ hA₁ hA₀)
  obtain ⟨l₁, u₁⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le ha₁ hp₁ ha₁' hdp₁ hA₁ hA₀)
  obtain ⟨l₂, u₂⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le hd hq hd' hdq hD₁ hD₀)
  obtain ⟨l₃, u₃⟩ := abs_le.1 (abs_mul_sub_mul_le_of_le hb hg hb' hdg hD₁ hD₀)
  have k₄ : |k * s * (q - q')| ≤ 2 * S * Qd := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hk hs (abs_nonneg _) (by norm_num)) hdq (abs_nonneg _)
      (by positivity)
  have k₅ : |s * (e * n) - s * (e * n')| ≤ S * (E * Nd) := by
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul]
    exact mul_le_mul hs (mul_le_mul he hn (abs_nonneg _) hE) (by positivity) hS
  obtain ⟨l₄, u₄⟩ := abs_le.1 k₄
  obtain ⟨l₅, u₅⟩ := abs_le.1 k₅
  have e : (-(a₀ * p₀ + a₁ * p₁) + (k * s - d) * q - b * g - s * (e * n)) -
      (-(a₀' * p₀' + a₁' * p₁') + (k * s - d') * q' - b' * g' - s * (e * n')) =
      -(a₀ * p₀ - a₀' * p₀') - (a₁ * p₁ - a₁' * p₁') + k * s * (q - q') - (d * q - d' * q') -
        (b * g - b' * g') - (s * (e * n) - s * (e * n')) := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-- The arithmetic of the bounds away from the origin. -/
private theorem transportForm_bound_le {ε S K R h W : ℝ} (hε : 0 ≤ ε) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hh : 0 ≤ h) (hhW : h ≤ W) :
    2 * (2 * ε * h * K + ε * R * (2 * K * h)) + 2 * S * (2 * K * h) +
        2 * (ε * W * K + ε * (2 * K * h)) + S * (K * (2 * K * h)) ≤
      10 * (ε + S) * (K + K * K) * (1 + R) * W := by
  have hW : 0 ≤ W := hh.trans hhW
  have c1 : 0 ≤ 8 * ε * K + 4 * ε * K * R + 4 * S * K + 2 * S * (K * K) := by positivity
  have c2 := mul_le_mul_of_nonneg_left hhW c1
  have e : 2 * (2 * ε * h * K + ε * R * (2 * K * h)) + 2 * S * (2 * K * h) +
        2 * (ε * W * K + ε * (2 * K * h)) + S * (K * (2 * K * h)) =
      (8 * ε * K + 4 * ε * K * R + 4 * S * K + 2 * S * (K * K)) * h + 2 * ε * K * W := by ring
  have c3 : 0 ≤ (6 * ε * K * R + 10 * ε * (K * K) * (1 + R) + 6 * S * K + 10 * S * K * R +
      8 * S * (K * K) + 10 * S * (K * K) * R) * W := by positivity
  have e' : 10 * (ε + S) * (K + K * K) * (1 + R) * W =
      (8 * ε * K + 4 * ε * K * R + 4 * S * K + 2 * S * (K * K)) * W + 2 * ε * K * W +
        (6 * ε * K * R + 10 * ε * (K * K) * (1 + R) + 6 * S * K + 10 * S * K * R +
          8 * S * (K * K) + 10 * S * (K * K) * R) * W := by ring
  rw [e, e']
  linarith

/-- **The velocity-term difference away from the origin**: let `x`, `z` be points of the quadrant
inside the radius `R` with `|x - z| ≤ 1`, and `U` the quadrant inside `R`. If on `U` the 3D
velocity is differentiable, `ψ` is `C²`, the velocities are `ε`-close (`IsVelocityClose`), the
velocity-gradient differences have increments `ε |x - z|^{1/2}`, `|s| ≤ S`, the components of `G`
are `C²` with `|D²ⱼG(0)| ≤ K`, and on `U` the components of `G` with their first and second
derivatives and the nonlinear ranges with their first derivatives are at most `K`, then
`|Tⱼ(x)| ≤ 3 (ε + S) (K + K²) (1 + R)` and
`|Tⱼ(x) - Tⱼ(z)| ≤ 10 (ε + S) (K + K²) (1 + R) |x - z|^{1/2}`. -/
theorem abs_velocityTermDifference_le_of_far {c ε S K R : ℝ} {φ ψ : ℝ^2 → ℝ}
    {G : PerturbationState} {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxR : ‖x‖ < R) (hzR : ‖z‖ < R) (hxz : ‖x - z‖ ≤ 1) (hε : 0 ≤ ε)
    (hu : ∀ y ∈ quadrant, ‖y‖ < R → ∀ k : Fin 2,
      DifferentiableAt ℝ (fun w ↦ rescaledVelocity c φ w k) y)
    (hψ : ∀ y ∈ quadrant, ‖y‖ < R → ContDiffAt ℝ 2 ψ y)
    (hV : ∀ y ∈ quadrant, ‖y‖ < R →
      IsVelocityClose (rescaledVelocity c φ) (planarStreamVelocity ψ) ε y)
    (hI : ∀ j k : Fin 2, |((∂[k] fun y ↦ rescaledVelocity c φ y j) x -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
        ((∂[k] fun y ↦ rescaledVelocity c φ y j) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hs : |rescaledStrain c φ - streamStrain ψ| ≤ S)
    (hGc : ∀ j, ContDiff ℝ 2 (G.component j)) (ha : ∀ j, |G.originJet j| ≤ K)
    (hG : ∀ j, ∀ y ∈ quadrant, ‖y‖ < R →
      |G.component j y| ≤ K ∧ (∀ k : Fin 2, |(∂[k] (G.component j)) y| ≤ K) ∧
        ∀ k l : Fin 2, |(∂[l] (∂[k] (G.component j))) y| ≤ K)
    (hf : ∀ j, ∀ y ∈ quadrant, ‖y‖ < R →
      |(nonlinearRange j).component j y| ≤ K ∧
        ∀ k : Fin 2, |(∂[k] ((nonlinearRange j).component j)) y| ≤ K) (j : Fin 3) :
    |(velocityTermDifference c φ ψ G).component j x| ≤ 3 * (ε + S) * (K + K * K) * (1 + R) ∧
      |(velocityTermDifference c φ ψ G).component j x -
          (velocityTermDifference c φ ψ G).component j z| ≤
        10 * (ε + S) * (K + K * K) * (1 + R) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set h := ‖x - z‖ with hh
  set s := rescaledStrain c φ - streamStrain ψ with hsdef
  have hh0 : 0 ≤ h := norm_nonneg _
  have hR : 0 ≤ R := (norm_nonneg x).trans hxR.le
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hK : 0 ≤ K := (abs_nonneg _).trans (ha 0)
  have hco : ∀ (y : ℝ^2) (k : Fin 2), |y k| ≤ ‖y‖ := fun y k ↦ by
    simpa using PiLp.norm_apply_le y k
  have hw : ∀ y ∈ quadrant, ‖y‖ < R → ∀ k : Fin 2,
      DifferentiableAt ℝ (fun w ↦ planarStreamVelocity ψ w k) y := fun y hy hyr k ↦
    (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp y
      ((contDiffAt_planarStreamVelocity (n := 1) (hψ y hy hyr)).differentiableAt (by norm_num))
  set W := h ^ (1 / 2 : ℝ) with hW
  have hhW : h ≤ W := Real.self_le_rpow_of_le_one hh0 hxz (by norm_num)
  -- the velocity differences
  have hA : ∀ k : Fin 2, |(rescaledVelocity c φ x k - planarStreamVelocity ψ x k) -
      (rescaledVelocity c φ z k - planarStreamVelocity ψ z k)| ≤ 2 * ε * h := fun k ↦ by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (g := fun y ↦ rescaledVelocity c φ y k - planarStreamVelocity ψ y k)
      (fun y hy hyr ↦ (hu y hy hyr k).sub (hw y hy hyr k)) (fun y hy hyr ↦ ?_) hx hxR hz hzR
    rw [partialDeriv_sub (hu y hy hyr k) (hw y hy hyr k),
      partialDeriv_sub (hu y hy hyr k) (hw y hy hyr k)]
    linarith [(hV y hy hyr).partialDeriv 0 k, (hV y hy hyr).partialDeriv 1 k]
  have hAv : ∀ y ∈ quadrant, ‖y‖ < R → ∀ k : Fin 2,
      |rescaledVelocity c φ y k - planarStreamVelocity ψ y k| ≤ ε * R := fun y hy hyr k ↦ by
    have hyk : y k ≤ R := ((le_abs_self _).trans (hco y k)).trans hyr.le
    have hV' := hV y hy hyr
    fin_cases k
    · exact hV'.horizontal.trans (mul_le_mul_of_nonneg_left hyk hε)
    · exact hV'.vertical.trans (mul_le_mul_of_nonneg_left hyk hε)
  -- the factors of `G` and of the ranges
  have hP : ∀ i (k : Fin 2), |(∂[k] (G.component i)) x| ≤ K := fun i k ↦ (hG i x hx hxR).2.1 k
  have hdP : ∀ i (k : Fin 2), |(∂[k] (G.component i)) x - (∂[k] (G.component i)) z| ≤
      2 * K * h := fun i k ↦ by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (fun y _ _ ↦ (contDiff_partialDeriv (n := 1) (hGc i) k).differentiable (by norm_num) y)
      (fun y hy hyr ↦ ?_) hx hxR hz hzR
    linarith [(hG i y hy hyr).2.2 k 0, (hG i y hy hyr).2.2 k 1]
  have hQ : ∀ i, |G.component i x| ≤ K := fun i ↦ (hG i x hx hxR).1
  have hdQ : ∀ i, |G.component i x - G.component i z| ≤ 2 * K * h := fun i ↦ by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (fun y _ _ ↦ (hGc i).differentiable (by norm_num) y) (fun y hy hyr ↦ ?_) hx hxR hz hzR
    linarith [(hG i y hy hyr).2.1 0, (hG i y hy hyr).2.1 1]
  have hN : ∀ i, |(nonlinearRange i).component i x| ≤ K := fun i ↦ (hf i x hx hxR).1
  have hdN : ∀ i, |(nonlinearRange i).component i x - (nonlinearRange i).component i z| ≤
      2 * K * h := fun i ↦ by
    refine abs_sub_le_mul_norm_sub_of_partialDeriv_le_quadrant
      (fun y _ _ ↦ (contDiff_nonlinearRange i i).differentiable (by simp) y)
      (fun y hy hyr ↦ ?_) hx hxR hz hzR
    linarith [(hf i y hy hyr).2 0, (hf i y hy hyr).2 1]
  have hD : ∀ (y : ℝ^2) (k l : Fin 2), y ∈ quadrant → ‖y‖ < R →
      |(∂[k] fun w ↦ rescaledVelocity c φ w l) y - (∂[k] fun w ↦ planarStreamVelocity ψ w l) y| ≤
        ε := fun y k l hy hyr ↦ (hV y hy hyr).partialDeriv k l
  have hfin := transportForm_bound_le hε hS hK hR hh0 hhW
  have hval : 2 * (ε * R) * K + (2 * S + 2 * ε) * K + S * (K * K) ≤
      3 * (ε + S) * (K + K * K) * (1 + R) := by
    have : 0 ≤ (ε * K + 3 * ε * (K * K) * (1 + R) + S * K + 3 * S * K * R +
      2 * S * (K * K) + 3 * S * (K * K) * R + ε * K * R) := by positivity
    nlinarith
  have hk1 : |(1 : ℝ)| ≤ 2 := by norm_num
  have hk2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have h0d : |(0 : ℝ) - 0| ≤ ε * W := by rw [sub_self, abs_zero]; positivity
  have h0 : |(0 : ℝ)| ≤ ε := by rw [abs_zero]; exact hε
  have h0q : |(0 : ℝ)| ≤ K := by rw [abs_zero]; exact hK
  have h0dq : |(0 : ℝ) - 0| ≤ 2 * K * h := by rw [sub_self, abs_zero]; positivity
  have hI' := fun j k ↦ (hI j k).trans_eq (show ε * ‖x - z‖ ^ (1 / 2 : ℝ) = ε * W by rw [hW])
  -- the three components
  have c0 : |(velocityTermDifference c φ ψ G).omega x| ≤ 3 * (ε + S) * (K + K * K) * (1 + R) ∧
      |(velocityTermDifference c φ ψ G).omega x - (velocityTermDifference c φ ψ G).omega z| ≤
        10 * (ε + S) * (K + K * K) * (1 + R) * W := by
    have e : ∀ y ∈ upperHalfPlane, (velocityTermDifference c φ ψ G).omega y =
        -((rescaledVelocity c φ y 0 - planarStreamVelocity ψ y 0) * (∂[0] G.omega) y +
          (rescaledVelocity c φ y 1 - planarStreamVelocity ψ y 1) * (∂[1] G.omega) y) +
        (1 * s - 0) * G.omega y - 0 * 0 - s * (G.originJet 0 * (nonlinearRange 0).omega y) :=
      fun y hy ↦ by rw [velocityTermDifference_omega_eq G hy]; ring
    rw [e x hx.2, e z hz.2]
    exact ⟨(abs_transportForm_le (hAv x hx hxR 0) (hAv x hx hxR 1) (hP 0 0) (hP 0 1) hk1 hs h0 h0
        (hQ 0) h0q (ha 0) (hN 0)).trans hval,
      (abs_transportForm_sub_le (hA 0) (hA 1) (hAv z hz hzR 0) (hAv z hz hzR 1) (hP 0 0) (hP 0 1)
        (hdP 0 0) (hdP 0 1) hk1 hs h0d h0d h0 h0 (hQ 0) h0q (hdQ 0) h0dq (ha 0)
        (hdN 0)).trans hfin⟩
  have c1 : |(velocityTermDifference c φ ψ G).eta x| ≤ 3 * (ε + S) * (K + K * K) * (1 + R) ∧
      |(velocityTermDifference c φ ψ G).eta x - (velocityTermDifference c φ ψ G).eta z| ≤
        10 * (ε + S) * (K + K * K) * (1 + R) * W := by
    have e : ∀ y ∈ upperHalfPlane, (velocityTermDifference c φ ψ G).eta y =
        -((rescaledVelocity c φ y 0 - planarStreamVelocity ψ y 0) * (∂[0] G.eta) y +
          (rescaledVelocity c φ y 1 - planarStreamVelocity ψ y 1) * (∂[1] G.eta) y) +
        (2 * s - ((∂[0] fun w ↦ rescaledVelocity c φ w 0) y -
          (∂[0] fun w ↦ planarStreamVelocity ψ w 0) y)) * G.eta y -
        ((∂[0] fun w ↦ rescaledVelocity c φ w 1) y -
          (∂[0] fun w ↦ planarStreamVelocity ψ w 1) y) * G.xi y -
        s * (G.originJet 1 * (nonlinearRange 1).eta y) :=
      fun y hy ↦ by rw [velocityTermDifference_eta_eq G hy]; ring
    rw [e x hx.2, e z hz.2]
    exact ⟨(abs_transportForm_le (hAv x hx hxR 0) (hAv x hx hxR 1) (hP 1 0) (hP 1 1) hk2 hs
        (hD x 0 0 hx hxR) (hD x 0 1 hx hxR) (hQ 1) (hQ 2) (ha 1) (hN 1)).trans hval,
      (abs_transportForm_sub_le (hA 0) (hA 1) (hAv z hz hzR 0) (hAv z hz hzR 1) (hP 1 0) (hP 1 1)
        (hdP 1 0) (hdP 1 1) hk2 hs (hI' 0 0) (hI' 1 0) (hD z 0 0 hz hzR) (hD z 0 1 hz hzR)
        (hQ 1) (hQ 2) (hdQ 1) (hdQ 2) (ha 1) (hdN 1)).trans hfin⟩
  have c2 : |(velocityTermDifference c φ ψ G).xi x| ≤ 3 * (ε + S) * (K + K * K) * (1 + R) ∧
      |(velocityTermDifference c φ ψ G).xi x - (velocityTermDifference c φ ψ G).xi z| ≤
        10 * (ε + S) * (K + K * K) * (1 + R) * W := by
    have e : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 ψ y → (velocityTermDifference c φ ψ G).xi y =
        -((rescaledVelocity c φ y 0 - planarStreamVelocity ψ y 0) * (∂[0] G.xi) y +
          (rescaledVelocity c φ y 1 - planarStreamVelocity ψ y 1) * (∂[1] G.xi) y) +
        (2 * s - ((∂[1] fun w ↦ rescaledVelocity c φ w 1) y -
          (∂[1] fun w ↦ planarStreamVelocity ψ w 1) y)) * G.xi y -
        ((∂[1] fun w ↦ rescaledVelocity c φ w 0) y -
          (∂[1] fun w ↦ planarStreamVelocity ψ w 0) y) * G.eta y -
        s * (G.originJet 2 * (nonlinearRange 2).xi y) :=
      fun y hy hψy ↦ by rw [velocityTermDifference_xi_eq G hy hψy]; ring
    rw [e x hx.2 (hψ x hx hxR), e z hz.2 (hψ z hz hzR)]
    exact ⟨(abs_transportForm_le (hAv x hx hxR 0) (hAv x hx hxR 1) (hP 2 0) (hP 2 1) hk2 hs
        (hD x 1 1 hx hxR) (hD x 1 0 hx hxR) (hQ 2) (hQ 1) (ha 2) (hN 2)).trans hval,
      (abs_transportForm_sub_le (hA 0) (hA 1) (hAv z hz hzR 0) (hAv z hz hzR 1) (hP 2 0) (hP 2 1)
        (hdP 2 0) (hdP 2 1) hk2 hs (hI' 1 1) (hI' 0 1) (hD z 1 1 hz hzR) (hD z 1 0 hz hzR)
        (hQ 2) (hQ 1) (hdQ 2) (hdQ 1) (ha 2) (hdN 2)).trans hfin⟩
  fin_cases j
  · simpa using c0
  · simpa using c1
  · simpa using c2

/-- **The unweighted increments of the velocity gradients from the Hölder forms** on pairs at
distance below `1/2` inside the radius `R ≥ 1`: if both points are within `2` of the origin the
near form applies; otherwise both are beyond `3/2`, and the weighted far form with
`ψ₁ ≥ R^{-1/6}/5`, `|Dψ₁| ≤ 5` beyond the unit circle and `|∂(u - w)(z)| ≤ ε'` give
`|δ ∂ⱼ(u - w)ₖ| ≤ 5 R^{1/6} (ε + 5 ε') |x - z|^{1/2}`. -/
theorem IsVelocityHolderClose.abs_sub_le {u w : ℝ^2 → ℝ^2} {ε ε' R : ℝ} {x z : ℝ^2}
    (h : IsVelocityHolderClose u w ε x z) (hR : 1 ≤ R) (hxR : ‖x‖ ≤ R) (hxz : ‖x - z‖ < 1 / 2)
    (hε : 0 ≤ ε)
    (hd : ∀ j k : Fin 2, |(∂[j] fun y ↦ u y k) z - (∂[j] fun y ↦ w y k) z| ≤ ε') (j k : Fin 2) :
    |((∂[j] fun y ↦ u y k) x - (∂[j] fun y ↦ w y k) x) -
        ((∂[j] fun y ↦ u y k) z - (∂[j] fun y ↦ w y k) z)| ≤
      5 * R ^ (1 / 6 : ℝ) * (ε + 5 * ε') * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set hx := ‖x - z‖ with hhx
  have hh0 : 0 ≤ hx := norm_nonneg _
  have hε' : 0 ≤ ε' := (abs_nonneg _).trans (hd j k)
  have hR1 : 1 ≤ R ^ (1 / 6 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hq : 0 ≤ hx ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh0 _
  have hzx : ‖z‖ ≤ ‖x‖ + hx := by
    have := norm_le_norm_add_norm_sub' z x
    rw [norm_sub_rev] at this; linarith
  have hxz' : ‖x‖ ≤ ‖z‖ + hx := norm_le_norm_add_norm_sub' x z
  set D : ℝ^2 → ℝ := fun y ↦ (∂[j] fun y ↦ u y k) y - (∂[j] fun y ↦ w y k) y with hDdef
  change |D x - D z| ≤ _
  by_cases hn : ‖x‖ ≤ 2 ∧ ‖z‖ ≤ 2
  · refine (h.near hn.1 hn.2 j k).trans ?_
    have : ε ≤ 5 * R ^ (1 / 6 : ℝ) * (ε + 5 * ε') := by nlinarith
    exact mul_le_mul_of_nonneg_right this hq
  · have hx1 : 1 ≤ ‖x‖ := by
      by_contra hc; push Not at hc
      exact hn ⟨by linarith, by linarith⟩
    have hz1 : 1 ≤ ‖z‖ := by
      by_contra hc; push Not at hc
      exact hn ⟨by linarith, by linarith⟩
    have hxn : 3 / 2 ≤ ‖x‖ := by
      by_contra hc; push Not at hc
      exact hn ⟨by linarith, by linarith⟩
    have hfar := h.far hx1 hz1 j k
    change |holderWeight 0 x * D x - holderWeight 0 z * D z| ≤ ε * hx ^ (1 / 2 : ℝ) at hfar
    have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨-, hlow, -, -, -, -⟩ := holderWeight_bounds hx0
    have hlow' : 1 / 5 * R ^ (-(1 / 6) : ℝ) ≤ holderWeight 0 x := by
      refine le_trans ?_ hlow
      have : R ^ (-(1 / 6) : ℝ) ≤ ‖x‖ ^ (-(1 / 6) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hxR (by norm_num)
      linarith
    have hRpos : 0 < R ^ (-(1 / 6) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hψpos : 0 < holderWeight 0 x := lt_of_lt_of_le (by positivity) hlow'
    have hinv : (holderWeight 0 x)⁻¹ ≤ 5 * R ^ (1 / 6 : ℝ) := by
      have h1 := inv_anti₀ (by positivity) hlow'
      have e : (1 / 5 * R ^ (-(1 / 6) : ℝ))⁻¹ = 5 * R ^ (1 / 6 : ℝ) := by
        rw [mul_inv, Real.rpow_neg (by linarith), inv_inv]; norm_num
      linarith
    -- the increment of the weight beyond the unit circle
    have hdψ : |holderWeight 0 x - holderWeight 0 z| ≤ 5 * hx := by
      refine abs_holderWeight_sub_le 0 (by linarith) fun y hy ↦ ?_
      have hy1 : 1 ≤ ‖y‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at this; linarith
      have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
      obtain ⟨-, -, -, -, -, hup⟩ := holderWeight_bounds hy0
      have h2 : holderWeight 0 y ≤ 2 := by
        have := (hup hy1).1
        have : ‖y‖ ^ (-(1 / 6) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
        linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hDz : |D z| ≤ ε' := hd j k
    have e : D x - D z = (holderWeight 0 x)⁻¹ *
        ((holderWeight 0 x * D x - holderWeight 0 z * D z) +
          D z * (holderWeight 0 z - holderWeight 0 x)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hψpos)]
    have hhalf : hx ≤ hx ^ (1 / 2 : ℝ) :=
      Real.self_le_rpow_of_le_one hh0 (by linarith) (by norm_num)
    have hsum : |(holderWeight 0 x * D x - holderWeight 0 z * D z) +
        D z * (holderWeight 0 z - holderWeight 0 x)| ≤ (ε + 5 * ε') * hx ^ (1 / 2 : ℝ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_sub_comm (holderWeight 0 z)]
      have : |D z| * |holderWeight 0 x - holderWeight 0 z| ≤ ε' * (5 * hx) :=
        mul_le_mul hDz hdψ (abs_nonneg _) hε'
      nlinarith
    calc (holderWeight 0 x)⁻¹ * |(holderWeight 0 x * D x - holderWeight 0 z * D z) +
          D z * (holderWeight 0 z - holderWeight 0 x)|
        ≤ 5 * R ^ (1 / 6 : ℝ) * ((ε + 5 * ε') * hx ^ (1 / 2 : ℝ)) :=
          mul_le_mul hinv hsum (abs_nonneg _) (by positivity)
      _ = 5 * R ^ (1 / 6 : ℝ) * (ε + 5 * ε') * hx ^ (1 / 2 : ℝ) := by ring

/-- **The weighted increments away from the origin**: for `x`, `z` in the annulus
`ρ ≤ |x|, |z| ≤ R` (`0 < ρ ≤ 1 ≤ R`) with `|x - z| ≤ ρ/2` and `|x - z| ≤ 1`,
`|F(x) - F(z)| ≤ B₁ |x - z|^{1/2}` and `|F(z)| ≤ B₀` give
`|F(x) ψⱼ(x) - F(z) ψⱼ(z)| ≤ (B₁ + 5 B₀/ρ) W |x - z|^{1/2}`, `W = 2 (ρ/2)^{-5/2} + 2 (R + 1)^{1/6}`
bounding `ψⱼ` on the `ρ/2`-neighbourhood of the annulus. Proof: the increment of the product is
`(F(x) - F(z)) ψⱼ(x) + F(z) (ψⱼ(x) - ψⱼ(z))`, and the gradient of `ψⱼ` is at most
`(5/2) ψⱼ / |y|`. -/
theorem abs_mul_holderWeight_sub_le_of_far (j : Fin 3) {F : ℝ^2 → ℝ} {B₀ B₁ ρ R : ℝ}
    {x z : ℝ^2} (hρ : 0 < ρ) (hR : 1 ≤ R) (hx : ρ ≤ ‖x‖) (hxR : ‖x‖ ≤ R)
    (hxz : ‖x - z‖ ≤ ρ / 2) (hxz1 : ‖x - z‖ ≤ 1)
    (hF : |F x - F z| ≤ B₁ * ‖x - z‖ ^ (1 / 2 : ℝ)) (hFz : |F z| ≤ B₀) :
    |F x * holderWeight j x - F z * holderWeight j z| ≤
      (B₁ + 5 * B₀ / ρ) * (2 * (ρ / 2) ^ (-(5 / 2) : ℝ) + 2 * (R + 1) ^ (1 / 6 : ℝ)) *
        ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set h := ‖x - z‖ with hh
  set W := 2 * (ρ / 2) ^ (-(5 / 2) : ℝ) + 2 * (R + 1) ^ (1 / 6 : ℝ) with hW
  have hh0 : 0 ≤ h := norm_nonneg _
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans hFz
  have hW0 : 0 ≤ W := by positivity
  have hq : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh0 _
  -- either `B₁ ≥ 0` or the two points coincide
  have hB₁ : 0 ≤ B₁ ∨ h = 0 := by
    rcases hh0.eq_or_lt with h0 | h0
    · exact Or.inr h0.symm
    · left
      have hp : 0 < h ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
      by_contra hc; push Not at hc
      have := (abs_nonneg _).trans hF
      nlinarith
  rcases hB₁ with hB₁ | h0
  -- the weight is at most `W` on the closed ball of radius `|x - z|` around `x`
  · have hψ : ∀ y : ℝ^2, ‖y - x‖ ≤ h → holderWeight j y ≤ W := by
      intro y hy
      have hy1 : ρ / 2 ≤ ‖y‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at this; linarith
      have hy2 : ‖y‖ ≤ R + 1 := by
        have := norm_le_norm_add_norm_sub' y x
        linarith
      exact holderWeight_le_of_mem_annulus j (by positivity) (by linarith) hy1 hy2
    have hψx : holderWeight j x ≤ W := hψ x (by simpa using hh0)
    have hψx0 : 0 ≤ holderWeight j x :=
      (holderWeight_pos j (norm_pos_iff.1 (hρ.trans_le hx))).le
    -- the increment of the weight, from the bound of its gradient on that ball
    have hdψ : |holderWeight j x - holderWeight j z| ≤ 5 * W / ρ * h := by
      refine abs_holderWeight_sub_le j (by linarith) fun y hy ↦ ?_
      have hy1 : ρ / 2 ≤ ‖y‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at this; linarith
      have hyp : 0 < ‖y‖ := by linarith
      rw [div_le_iff₀ hyp]
      have := hψ y hy
      have e : 5 * W / ρ * (ρ / 2) = 5 / 2 * W := by field_simp
      calc 5 / 2 * holderWeight j y ≤ 5 / 2 * W := by linarith
        _ = 5 * W / ρ * (ρ / 2) := e.symm
        _ ≤ 5 * W / ρ * ‖y‖ := mul_le_mul_of_nonneg_left hy1 (by positivity)
    have hhalf : h ≤ h ^ (1 / 2 : ℝ) := Real.self_le_rpow_of_le_one hh0 hxz1 (by norm_num)
    -- the increment of the product
    have e : F x * holderWeight j x - F z * holderWeight j z =
        (F x - F z) * holderWeight j x + F z * (holderWeight j x - holderWeight j z) := by ring
    rw [e]
    calc _ ≤ |(F x - F z) * holderWeight j x| + |F z * (holderWeight j x - holderWeight j z)| :=
          abs_add_le _ _
      _ = |F x - F z| * holderWeight j x + |F z| * |holderWeight j x - holderWeight j z| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hψx0]
      _ ≤ B₁ * h ^ (1 / 2 : ℝ) * W + B₀ * (5 * W / ρ * h) :=
          add_le_add (mul_le_mul hF hψx hψx0 (by positivity))
            (mul_le_mul hFz hdψ (abs_nonneg _) hB₀)
      _ ≤ B₁ * h ^ (1 / 2 : ℝ) * W + B₀ * (5 * W / ρ * h ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = (B₁ + 5 * B₀ / ρ) * W * h ^ (1 / 2 : ℝ) := by ring
  -- the case `x = z`
  · have hzx : z = x := by
      have := norm_eq_zero.1 (hh ▸ h0 : ‖x - z‖ = 0)
      exact (sub_eq_zero.1 this).symm
    rw [hzx, sub_self, abs_zero]
    have : (0 : ℝ) ≤ h ^ (1 / 2 : ℝ) := hq
    rw [h0, Real.zero_rpow (by norm_num), mul_zero]

end Euler.BoundaryBlowup
