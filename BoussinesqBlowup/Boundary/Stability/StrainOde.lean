/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainPairing
public import BoussinesqBlowup.Boundary.Stability.PoissonError
public import BoussinesqBlowup.Boundary.FiniteRank.Representation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.FDeriv.Calculus
import PDE.Analysis.Calculus.HalfSpaceGluing

/-!
# The ODEs of the strain pairings

## Motivation

Which ordinary differential equations do the strain functionals of `W₁` and of `W` solve, and
what is their forcing? This module defines the right side of the modified system, the forcing
of the strain equations and the forcing by the finite-rank part, and proves the algebra of the
equations (step 3 of the outline, the energy; question `bb-steps`).

## The idea

Chen and Hou estimate the strain functionals of the energy `E₄` by ODEs (Part I, Section 5.6).
For the energy component `W₁ = (ω₁, η₁, ξ₁)` of the split, which solves the modified system
(5.103), the pairings `⟨ω₁, q f_*⟩` and `⟨η₁, q f_*⟩` with a weight `q` satisfy (5.68) in the
modified form of Part I, Appendix D.1:
`d/dt ⟨ω₁, q f_*⟩ = c̄_ω^N ⟨ω₁, q f_*⟩ + ⟨η₁, q f_*⟩ + ⟨G₁, q f_*⟩` and
`d/dt ⟨η₁, q f_*⟩ = 2 c̄_ω^N ⟨η₁, q f_*⟩ + ⟨G₂, q f_*⟩`, where `G₁`, `G₂` are the remaining
terms of the right side (`FrozenProfile.strainForcing`); `G₂` keeps `-ū^N_x η₁`. The identities
proved here are the pairings of the right side of (5.103): the terms `c̄_ω^N ω₁ + η₁` and
`2 c̄_ω^N η₁` are taken out, and the rest is the forcing.

The strain of the full perturbation is `c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂)`, and `c_ω(ω̂₂)` is a sum of
scalar Duhamel integrals of the kernels `k_m = c_ω(ω̂_m)`. Its right derivative minus
`λ̄ c_ω(ω̂₂)` is the term of the strain mode at time zero plus a forcing
(`FiniteRankData.strainResponseForcing`). With the ODE of `c_ω(ω₁)` this is the ODE (5.78) of
`c_ω(ω)` with the damping `λ̄`:
`d/dt c_ω(ω) = λ̄ c_ω(ω) + F + (c̄_ω^N + c_ω(ω̂_strain(0)) - λ̄) c_ω(ω₁) + R(t)`, with the
finite-rank forcing `R`.

## Main results

* `streamField ψ = (-∂_y ψ, ∂_x ψ)`, the velocity field of a stream function, with derivatives
  within the closed upper half-plane (definition); `divergence_streamField`,
  `contDiffOn_streamField`: `∇^⊥ψ` is divergence free and `C¹` on the quadrant (all `ψ` that are
  `C²` up to the boundary).
* `FrozenProfile.modifiedTendency`: the right side of (5.103) for `W₁` (definition).
* `FrozenProfile.strainForcing`: the forcing `G₁`, `G₂` of (5.68) (definition).
* `FrozenProfile.strainPairing_modifiedTendency_omega`,
  `FrozenProfile.strainPairing_modifiedTendency_eta`: (5.68) for the pairings of the right side
  (all states for which the three integrands are integrable on the quadrant).
* `FiniteRankData.strainResponseForcing`: the finite-rank forcing of the ODE (5.78) (definition).
* `FiniteRankData.SeparatedVorticity.sum_responseDeriv_sub_eq`: the right derivative of
  `c_ω(ω̂₂)` minus `λ̄ c_ω(ω̂₂)` is the term of the strain mode plus the finite-rank forcing (all
  separated representations, all coefficients continuous on `[0, t]`, all kernels that are
  integrals of their derivatives with one jump).

## Relations

The pairing `strainPairing` is defined in `Stability/StrainPairing.lean`, the terms of the
modified system in `Stability/ModifiedSystem.lean`, and the kernels `FiniteRankData.kernel` with
their properties in `FiniteRank/Split.lean` and `FiniteRank/Representation.lean`.

`Stability/StrainComponents.lean` proves that the modified tendency is the right time derivative
under the integral and combines the identities of this module into the four strain equations.
`Stability/StrainForcing.lean` bounds the pairings of `FrozenProfile.strainForcing`, and
`Stability/ScalarComponents.lean` bounds `FiniteRankData.strainResponseForcing`.
`Stability/RemainderTendency.lean` bounds `FrozenProfile.modifiedTendency` near the axis and in
the far field. For 3D Euler, `EulerBlowup/Boundary/Stability/ScalarBounds.lean` uses
`sum_responseDeriv_sub_eq` with the modified coefficients.

## What stays open

No time derivative is taken in this module: that the pairings are differentiable in time with
the modified tendency under the integral is proved in `Stability/StrainComponents.lean`. The
integrability of the integrands is a hypothesis of the two identities.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE
open PDE (advectiveDerivativeWithin partialDerivWithin)
open scoped Topology

set_option linter.missingDocs true

/-! ### Velocity fields of stream functions -/

/-- The velocity field `∇^⊥ψ = (-∂_y ψ, ∂_x ψ)` of a stream function `ψ`, with the derivatives
taken within the closed upper half-plane. The numerical profile velocity is
`streamField φ̄^N`. -/
def streamField (ψ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![-partialDerivWithin 1 ψ {y | 0 ≤ y 1} x,
    partialDerivWithin 0 ψ {y | 0 ≤ y 1} x]

/-- The numerical velocity `ū^N` of the profile is the velocity field `streamField` of the numerical
stream function `φ̄^N`. True by definition. -/
theorem FrozenProfile.numericalVelocity_eq_streamField (P : FrozenProfile) :
    P.numericalVelocity = streamField P.numericalStream := rfl

private theorem quadrant_subset_closedUpperHalfPlane : quadrant ⊆ {y : ℝ^2 | 0 ≤ y 1} :=
  fun _ hy ↦ le_of_lt hy.2

/-- On the quadrant the components of `streamField ψ` are the ordinary derivatives. -/
theorem streamField_eqOn (ψ : ℝ^2 → ℝ) :
    EqOn (streamField ψ) (fun x ↦ WithLp.toLp 2 ![-(∂[1] ψ) x, (∂[0] ψ) x]) quadrant :=
  fun _ hx ↦ by
    simp only [streamField, eqOn_partialDerivWithin isOpen_quadrant
      quadrant_subset_closedUpperHalfPlane _ hx]

/-- `∇^⊥ψ` is `C¹` on the quadrant if `ψ` is `C²` up to the boundary. -/
theorem contDiffOn_streamField {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) :
    ContDiffOn ℝ 1 (streamField ψ) quadrant := by
  have hU : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have h : ∀ i : Fin 2, ContDiffOn ℝ 1 (partialDerivWithin i ψ {y | 0 ≤ y 1}) quadrant :=
    fun i ↦ (hψ.partialDerivWithin i hU (by norm_num)).mono
      quadrant_subset_closedUpperHalfPlane
  refine contDiffOn_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simpa [streamField] using (h 1).neg
  · simpa [streamField] using h 0

/-- `∇^⊥ψ` is divergence free on the quadrant if `ψ` is `C²` up to the boundary. -/
theorem divergence_streamField {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {x : ℝ^2}
    (hx : x ∈ quadrant) : divergence (streamField ψ) x = 0 := by
  have hn : quadrant ∈ 𝓝 x := isOpen_quadrant.mem_nhds hx
  have hψx : ContDiffAt ℝ 2 ψ x :=
    (hψ.mono quadrant_subset_closedUpperHalfPlane).contDiffAt hn
  have h0 : (fun z ↦ streamField ψ z 0) =ᶠ[𝓝 x] fun z ↦ -(∂[1] ψ) z := by
    filter_upwards [hn] with z hz
    simp [streamField_eqOn ψ hz]
  have h1 : (fun z ↦ streamField ψ z 1) =ᶠ[𝓝 x] fun z ↦ (∂[0] ψ) z := by
    filter_upwards [hn] with z hz
    simp [streamField_eqOn ψ hz]
  unfold divergence
  rw [Fin.sum_univ_two, (h0.partialDeriv 0).eq_of_nhds, (h1.partialDeriv 1).eq_of_nhds]
  have hneg : ∂[0] (fun z ↦ -(∂[1] ψ) z) x = -(∂[0] (∂[1] ψ)) x := by
    have := partialDeriv_neg (i := 0) (f := ∂[1] ψ) (x := x)
    simpa [Pi.neg_def] using this
  rw [hneg, partialDeriv_partialDeriv_comm_at 1 0 hψx]
  ring

/-! ### The right side of the modified system and the forcing of the strain ODEs -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The right side of the modified system (5.103) for the energy component `W₁`, with the full
perturbation `W`, the finite-rank part `W₂`, the residual operator `R` and the stream functions
`ψ₁`, `ψ` of `ω₁` and `ω`:
`-(c̄_l x + ū^N)·∇W₁ⱼ + d^N_j W₁ⱼ + (B_mod + Ñ + F̄_loc - R_loc)ⱼ + κⱼ f_{χ,j}`. Along a split it
is the right time derivative of `W₁ⱼ`
(`SplitHistory.IsSplit.hasDerivWithinAt_remainder_modifiedTendency`). -/
def modifiedTendency (A : VelocityApproximation) (W₁ W W₂ R : PerturbationState)
    (ψ₁ ψ : ℝ^2 → ℝ) (j : Fin 3) (x : ℝ^2) : ℝ :=
  -advectiveDerivativeWithin P.numericalTransport (W₁.component j) {y | 0 ≤ y 1} x +
    P.numericalRate j x * W₁.component j x +
    (P.modifiedBadTerm A W₁ ψ₁ + P.modifiedNonlinearTerm W ψ + P.localResidual A -
      P.localResidualOperator R W₂).component j x +
    P.jetDefect A W W₂ ψ j * (nonlinearRange j).component j x

/-- The forcing `G₁`, `G₂` of the strain ODEs (5.68) in the modified form of Part I,
Appendix D.1: the right side of (5.103) minus `c̄_ω^N ω₁ + η₁` for `ω₁`, and minus
`2 c̄_ω^N η₁` for `η₁` (the term `-ū^N_x η₁` stays in `G₂`). -/
def strainForcing (A : VelocityApproximation) (W₁ W W₂ R : PerturbationState)
    (ψ₁ ψ : ℝ^2 → ℝ) : Fin 2 → ℝ^2 → ℝ :=
  ![fun x ↦ P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 0 x - P.numericalVorticityRate * W₁.omega x -
      W₁.eta x,
    fun x ↦ P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 1 x - 2 * P.numericalVorticityRate * W₁.eta x]

end FrozenProfile

/-! ### Differentiation of the pairings -/

/-- **The ODE of `⟨ω₁, q f_*⟩`**, (5.68): the pairing of the right side of (5.103) for `ω₁` is
`c̄_ω^N ⟨ω₁, q f_*⟩ + ⟨η₁, q f_*⟩ + ⟨G₁, q f_*⟩`. With the time derivative of the pairing this
is the ODE of the first strain scalars. Proof: the definition of `G₁` and the linearity of the
integral for integrable integrands. -/
theorem FrozenProfile.strainPairing_modifiedTendency_omega (P : FrozenProfile)
    (A : VelocityApproximation) (W₁ W W₂ R : PerturbationState) (ψ₁ ψ : ℝ^2 → ℝ)
    {q : ℝ^2 → ℝ}
    (hω : IntegrableOn (fun y ↦ q y * strainKernel y * W₁.omega y) quadrant)
    (hη : IntegrableOn (fun y ↦ q y * strainKernel y * W₁.eta y) quadrant)
    (hT : IntegrableOn (fun y ↦ q y * strainKernel y *
      P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 0 y) quadrant) :
    strainPairing q (P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 0) =
      P.numericalVorticityRate * strainPairing q W₁.omega + strainPairing q W₁.eta +
        strainPairing q (P.strainForcing A W₁ W W₂ R ψ₁ ψ 0) := by
  have hG : (fun y ↦ q y * strainKernel y * P.strainForcing A W₁ W W₂ R ψ₁ ψ 0 y) =
      fun y ↦ q y * strainKernel y * P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 0 y -
        P.numericalVorticityRate * (q y * strainKernel y * W₁.omega y) -
        q y * strainKernel y * W₁.eta y := by
    funext y
    simp only [FrozenProfile.strainForcing, Matrix.cons_val_zero]
    ring
  unfold strainPairing
  rw [hG, integral_sub, integral_sub, integral_const_mul]
  · ring
  · exact hT
  · exact hω.const_mul _
  · exact hT.sub (hω.const_mul _)
  · exact hη

/-- **The ODE of `⟨η₁, q f_*⟩`**, (5.68): the pairing of the right side of (5.103) for `η₁` is
`2 c̄_ω^N ⟨η₁, q f_*⟩ + ⟨G₂, q f_*⟩`. Proof: the definition of `G₂` and the linearity of the
integral for integrable integrands. -/
theorem FrozenProfile.strainPairing_modifiedTendency_eta (P : FrozenProfile)
    (A : VelocityApproximation) (W₁ W W₂ R : PerturbationState) (ψ₁ ψ : ℝ^2 → ℝ)
    {q : ℝ^2 → ℝ}
    (hη : IntegrableOn (fun y ↦ q y * strainKernel y * W₁.eta y) quadrant)
    (hT : IntegrableOn (fun y ↦ q y * strainKernel y *
      P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 1 y) quadrant) :
    strainPairing q (P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 1) =
      2 * P.numericalVorticityRate * strainPairing q W₁.eta +
        strainPairing q (P.strainForcing A W₁ W W₂ R ψ₁ ψ 1) := by
  have hG : (fun y ↦ q y * strainKernel y * P.strainForcing A W₁ W W₂ R ψ₁ ψ 1 y) =
      fun y ↦ q y * strainKernel y * P.modifiedTendency A W₁ W W₂ R ψ₁ ψ 1 y -
        2 * P.numericalVorticityRate * (q y * strainKernel y * W₁.eta y) := by
    funext y
    simp only [FrozenProfile.strainForcing, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  unfold strainPairing
  rw [hG, integral_sub, integral_const_mul]
  · ring
  · exact hT
  · exact hη.const_mul _

/-! ### The ODE of `c_ω(ω)`, Part I (5.74)-(5.78) -/

namespace FiniteRankData

variable (D : FiniteRankData)

/-- The finite-rank forcing of the ODE (5.78) of `c_ω(ω)` with damping `λ̄`, for the kernels
`k_m = c_ω(ω̂_m)` with derivatives `k'_m` and jumps `J_m` at the stopping times and the
coefficients `b_m` of the modes: `∑_{m ≠ strain} b_m(t) k_m(0) + ∑_m (∫₀ᵗ b_m(s) (k'_m(t - s) -
λ̄ k_m(t - s)) ds + 1_{T_m ≤ t} b_m(t - T_m) J_m)`. The coefficients are any functions of time:
those of the Boussinesq split, `D.coefficient P (W₁ s) (W s) m`, or the modified coefficients of
the 3D Euler split. The indicator is right-continuous: for continuous coefficients and kernels
that are primitives with a jump (`HasDerivWithJump`, so `k'_m` locally integrable), the forcing
is right-continuous at the stopping times, as the corner lemma
`PDE.Hyperbolic.Transport.SolvesAlongPaths.of_hasDerivAt_off_finite` requires. -/
def strainResponseForcing (b : D.Mode → ℝ → ℝ) (k' : D.Mode → ℝ → ℝ) (J : D.Mode → ℝ)
    (lbar t : ℝ) : ℝ :=
  (∑ m ∈ Finset.univ.erase (.inl none), b m t * D.kernel none m 0) +
    ∑ m, ((∫ s in 0..t, b m s * (k' m (t - s) - lbar * D.kernel none m (t - s))) +
      if D.stoppingTime m ≤ t then b m (t - D.stoppingTime m) * J m else 0)

variable {D}

/-- **The strain response with the damping `λ̄`**: for coefficients `b_m` continuous on `[0, t]`
and kernels `k_m = c_ω(ω̂_m)` that are primitives of `k'_m` with jumps `J_m`, the right derivative
`∑_m (b_m(t) k_m(0) + ∫₀ᵗ b_m(s) k'_m(t - s) ds + 1_{T_m ≤ t} b_m(t - T_m) J_m)` of
`c_ω(ω̂₂) = ∑_m ∫₀ᵗ b_m(s) k_m(t - s) ds` minus `λ̄ c_ω(ω̂₂)` is the strain mode's own term
`b_strain(t) k_strain(0)` plus `strainResponseForcing`. It gives the ODE (5.78) of `c_ω(ω)` its
damping `λ̄`. Proof: the two time integrals of each mode are combined, and the term of the strain
mode at time zero is taken out of the sum. -/
theorem SeparatedVorticity.sum_responseDeriv_sub_eq (R : D.SeparatedVorticity)
    {b k' : D.Mode → ℝ → ℝ} {J : D.Mode → ℝ} {lbar t : ℝ}
    (hk : ∀ m, PDE.Analysis.Evolution.HasDerivWithJump (D.kernel none m) (k' m)
      (D.stoppingTime m) (J m))
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (b m) (Icc 0 t)) :
    (∑ m, (b m t * D.kernel none m 0 + (∫ s in 0..t, b m s * k' m (t - s)) +
        if D.stoppingTime m ≤ t then b m (t - D.stoppingTime m) * J m else 0)) -
      lbar * ∑ m, ∫ s in 0..t, b m s * D.kernel none m (t - s) =
    b (.inl none) t * D.kernel none (.inl none) 0 + D.strainResponseForcing b k' J lbar t := by
  have hint1 : ∀ m, IntervalIntegrable (fun s ↦ b m s * k' m (t - s))
      MeasureTheory.volume 0 t := fun m ↦ by
    have hk' : IntervalIntegrable (k' m) MeasureTheory.volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 ((hk m).integrableOn t)
    have hr := (hk'.comp_sub_left t).symm
    simp only [sub_self, sub_zero] at hr
    exact hr.continuousOn_mul (by rw [uIcc_of_le ht]; exact hc m)
  have hint2 : ∀ m, IntervalIntegrable (fun s ↦ b m s * D.kernel none m (t - s))
      MeasureTheory.volume 0 t := fun m ↦
    intervalIntegrable_mul_kernel ht (R.hasVolterraKernel.aestronglyMeasurable_kernel none m t)
      (R.hasVolterraKernel.bounded_kernel none m t) (hc m)
  have hsplit_int : ∀ m,
      (∫ s in 0..t, b m s * (k' m (t - s) - lbar * D.kernel none m (t - s))) =
        (∫ s in 0..t, b m s * k' m (t - s)) -
          lbar * ∫ s in 0..t, b m s * D.kernel none m (t - s) := by
    intro m
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hint1 m)
      ((hint2 m).const_mul lbar)]
    congr 1
    funext s
    ring
  have herase := Finset.add_sum_erase Finset.univ
    (fun m ↦ b m t * D.kernel none m 0) (Finset.mem_univ (.inl none))
  unfold strainResponseForcing
  simp only [hsplit_int, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← herase]
  ring

end FiniteRankData

end Boussinesq.BoundaryBlowup
