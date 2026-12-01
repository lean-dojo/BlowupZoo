/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.PoissonErrorSplit
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.FDeriv.Calculus

/-!
# The combined velocity of the perturbation and the Poisson error

## Motivation

Which velocity transports and stretches the perturbation in the modified system, and how does it
split into a part that the velocity estimates bound and an explicit part? This module
identifies the combined velocity `U = u(ω + ε̄)` with the velocity of one stream function and
proves the decomposition of Part I (5.92) (step 4 of the outline, the bootstrap: the tables of
the nonlinear terms rest on this decomposition; the identity of `U` with the velocity of one
stream is also used in steps 3 and 5; question `bb-steps`).

## The idea

Chen and Hou, Part I (5.92), combine the velocity of the perturbation with the nonlocal error of
the profile: `U = u(ω + ε̄)`, the velocity of the stream `ψ + (ψ̄ - φ̄^N)`
(`FrozenProfile.modifiedVelocity`, `FrozenProfile.Spec.modifiedVelocity_eq`). Removing the affine
strain `U_x(0) (x, -y)` with `U_x(0) = c_ω(ω) + u_x(ε̄)(0)` (`FrozenProfile.modifiedStrain`), the
remaining field `Ũ` splits into the remainder `U_A = u_A(ω₁) + u_A(ε̄₁)` of the finite-rank
approximation (`FrozenProfile.modifiedRemainder`) and the finite-mode part
`U_FM = û(ω₁ + ε̄₁) + u(ε̄₂) + ũ(ω̂₂)` (`FrozenProfile.finiteModeVelocity`), for the split
`ψ = ψ₁ + ψ̂₂` of the stream along `W = W₁ + Ŵ₂`:

`U = U_A + U_x(0) (x, -y) + U_FM`.

Here `û` is the approximation without its strain part (`VelocityApproximation.approx`),
`u(ε̄₂) = -ε̄_xy(0) ∇^⊥((x y³/6) χ_ε̄)` has zero strain at the origin, and the modes have exact
stream functions, so the term `ũ(-Δφ̂^N)` of the paper is `ũ(ω̂₂)` (no `ε̂`). The rates satisfy
`c̄_ω + c_ω(ω) = c̄_ω^N + U_x(0)`, Part I (5.93): this is `c̄_ω = c̄_ω^N + u_x(ε̄)(0)`
(`FrozenProfile.Spec.vorticityRate_eq_add`) with the definition of `U_x(0)`.

The mechanism is linearity. The velocity quantities with the strain removed, and the strain at
the origin, are linear in the stream function among functions that are `C²` up to the boundary.
The combined stream is the sum of `ψ₁`, `ψ₂`, the stream of `ε̄₁` and `-ε̄_xy(0) (x y³/6) χ_ε̄`.
For `ψ₁` and for the stream of `ε̄₁` the strain-free velocity is the approximation plus the
remainder, by the definition of the remainder, and the approximation is additive in the
vorticity.

## Main results

* `FrozenProfile.finiteModeVelocity`: the finite-mode velocity `U_FM` of (5.92), for each of the
  five velocity quantities (construction).
* `FrozenProfile.Spec.modifiedVelocity_eq`, `FrozenProfile.Spec.modifiedStrain_eq`: `U` and
  `U_x(0)` are the velocity and the strain of the combined stream (all profiles with `P.Spec`,
  all streams `ψ` that are `C²` on the closed upper half-plane; the velocity at all points of the
  closed upper half-plane).
* `FrozenProfile.Spec.strainFreeVelocity_combined_eq`: `Ũ = U_A + U_FM`, Part I (5.92) (all
  profiles with `P.Spec`, all velocity approximations, all `ω₁` and all streams `ψ₁`, `ψ₂` that
  are `C²` on the closed upper half-plane).

## Relations

`FrozenProfile.modifiedVelocity`, `FrozenProfile.modifiedStrain` and
`FrozenProfile.modifiedRemainder` are defined in `Stability/ModifiedSystem.lean`, the streams of
the Poisson error in `Interfaces/Profile.lean`, and the velocity approximation with its remainder
in `Interfaces/Velocity.lean`. The proofs use the linearity `streamStrain_sum_smul` and
`strainFreeVelocity_sum_smul` (`Interfaces/Velocity.lean`), the regularity
`FrozenProfile.Spec.poissonErrorStream_contDiffOn` (`Stability/ModifiedSystem.lean`) and
`FrozenProfile.Spec.isHalfPlaneStream_poissonErrorRemainder` (`Stability/PoissonError.lean`), and
`streamStrain_poissonCorrector` (`Stability/PoissonErrorSplit.lean`).

`Stability/NonlinearTables.lean` uses the three theorems for (5.92) along a state
(`NonlinearTableState.strainFreePart_eq`) and `FrozenProfile.Spec.modifiedVelocity_eq` for the
tables of the combined velocity. `Stability/SolutionTransport.lean` uses
`FrozenProfile.Spec.modifiedVelocity_eq` to identify the transport field of the modified system
with the transport of the solution (`IsAdmissibleHistory.modifiedTransport_eq`), and
`Stability/FiniteRankStability.lean` uses it in the continuation argument. For 3D Euler,
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` and
`EulerBlowup/Boundary/Stability/FarXiVelocity.lean` use it.

## What stays open

Nothing in this module: the identities use the regularity of the profile in `P.Spec` and no
numerical bound. The bounds of `U_A` and of `U_FM` are the subject of
`Stability/NonlinearTables.lean` and of the velocity certificates.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set IncompressibleFlow PDE
open PDE (partialDerivWithin)

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The finite-mode velocity `U_FM` of Part I (5.92) for the energy component `ω₁` and the stream
function `ψ₂` of the finite-rank part: `û(ω₁ + ε̄₁) + u(ε̄₂) + ũ(ω̂₂)` with
`u(ε̄₂) = -ε̄_xy(0) ∇^⊥((x y³/6) χ_ε̄)`, for each of the five velocity quantities. -/
def finiteModeVelocity (A : VelocityApproximation) (ω₁ ψ₂ : ℝ^2 → ℝ) :
    VelocityComponent → ℝ^2 → ℝ :=
  fun f x ↦ A.approx (fun y ↦ ω₁ y + P.poissonErrorRemainder y) f x + strainFreeVelocity ψ₂ f x -
    mixedDerivAtOrigin P.poissonError * streamVelocity poissonCorrector f x

end FrozenProfile

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- `U_x(0) = c_ω(ω) + u_x(ε̄)(0)` is the strain of the combined stream `ψ + (ψ̄ - φ̄^N)`. The
strain `U_x(0)` is defined as a sum of two strains; with this identity it is the strain of one
stream function, which `NonlinearTableState.strainFreePart_eq` uses to remove the affine part of
`U`. Proof: the strain at the origin is linear on stream functions that are `C²` on the closed
upper half-plane (`streamStrain_sum_smul`). -/
theorem modifiedStrain_eq {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 2 ψ {x | 0 ≤ x 1}) :
    P.modifiedStrain ψ = streamStrain (fun y ↦ ψ y + P.poissonErrorStream y) := by
  have hc : ∀ k ∈ (Finset.univ : Finset (Fin 2)),
      ContDiffOn ℝ 2 (![ψ, P.poissonErrorStream] k) {x | 0 ≤ x 1} := by
    intro k _
    fin_cases k
    · exact hψ
    · exact hP.poissonErrorStream_contDiffOn.of_le (by norm_num)
  have h := streamStrain_sum_smul Finset.univ ![(1 : ℝ), 1] _ hc
  have he : (∑ k : Fin 2, ![(1 : ℝ), 1] k • ![ψ, P.poissonErrorStream] k) =
      fun y ↦ ψ y + P.poissonErrorStream y := by
    funext y
    simp [Fin.sum_univ_two]
  rw [he, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h
  rw [h, FrozenProfile.modifiedStrain]

/-- `U = u(ω + ε̄)` is the velocity of the combined stream `ψ + (ψ̄ - φ̄^N)` on the closed upper
half-plane. So the five velocity quantities of `U` are derivatives of one function that is `C²`
up to the boundary. Through it the transport field of the modified system is the transport of
the solution (`IsAdmissibleHistory.modifiedTransport_eq`). Proof: the first and second
derivatives within the closed upper half-plane are additive on functions that are `C²` there. -/
theorem modifiedVelocity_eq {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 2 ψ {x | 0 ≤ x 1}) {x : ℝ^2}
    (hx : 0 ≤ x 1) (f : VelocityComponent) :
    P.modifiedVelocity ψ f x = streamVelocity (fun y ↦ ψ y + P.poissonErrorStream y) f x := by
  have hHu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hu := hHu x hx
  have cε : ContDiffOn ℝ 2 P.poissonErrorStream {y | 0 ≤ y 1} :=
    hP.poissonErrorStream_contDiffOn.of_le (by norm_num)
  have d0 := (hψ.differentiableOn (by norm_num)) x hx
  have d1 := (cε.differentiableOn (by norm_num)) x hx
  cases f <;> simp only [FrozenProfile.modifiedVelocity, streamVelocity, Pi.add_apply,
    partialDerivWithin_fun_add _ hu d0 d1,
    partialDerivWithin_partialDerivWithin_fun_add _ _ hHu hx hψ cε] <;> ring

/-- **Part I (5.92)**: on the closed upper half-plane the strain-free part `Ũ = U - U_x(0) (x, -y)`
of the combined velocity, for the split `ψ = ψ₁ + ψ₂` of the stream along `W = W₁ + Ŵ₂`, is
`U_A + U_FM`: the remainder `u_A(ω₁) + u_A(ε̄₁)` of the finite-rank approximation plus the
finite-mode part `û(ω₁ + ε̄₁) + u(ε̄₂) + ũ(ω̂₂)`. With `strainFreeVelocity_u_eq` and its companions
this is `U = U_A + U_x(0)(x, -y) + U_FM`. The tables of the nonlinear terms bound `U_A` by the
velocity certificates and `U_FM` by explicit formulas (`Stability/NonlinearTables.lean`). Proof:
the combined stream is the sum of `ψ₁`, `ψ₂`, the stream of `ε̄₁` and
`-ε̄_xy(0) (x y³/6) χ_ε̄`, and the strain-free velocity is linear on such sums
(`strainFreeVelocity_sum_smul`). For `ψ₁` and the stream of `ε̄₁` it is the approximation plus the
remainder; the approximation is additive in the vorticity. -/
theorem strainFreeVelocity_combined_eq (A : VelocityApproximation) {ω₁ ψ₁ ψ₂ : ℝ^2 → ℝ}
    (h₁ : ContDiffOn ℝ 2 ψ₁ {x | 0 ≤ x 1}) (h₂ : ContDiffOn ℝ 2 ψ₂ {x | 0 ≤ x 1})
    (f : VelocityComponent) (x : ℝ^2) :
    strainFreeVelocity (fun y ↦ ψ₁ y + ψ₂ y + P.poissonErrorStream y) f x =
      P.modifiedRemainder A ω₁ ψ₁ f x + P.finiteModeVelocity A ω₁ ψ₂ f x := by
  set E := mixedDerivAtOrigin P.poissonError
  set Ψ : Fin 4 → ℝ^2 → ℝ := ![ψ₁, ψ₂, P.poissonErrorRemainderStream, poissonCorrector] with hΨ
  set c : Fin 4 → ℝ := ![1, 1, 1, -E] with hc
  have hsum : (fun y ↦ ψ₁ y + ψ₂ y + P.poissonErrorStream y) = ∑ k, c k • Ψ k := by
    funext y
    simp [Fin.sum_univ_four, hΨ, hc, FrozenProfile.poissonErrorRemainderStream]
    ring
  have hreg : ∀ k ∈ (Finset.univ : Finset (Fin 4)), ContDiffOn ℝ 2 (Ψ k) {x | 0 ≤ x 1} := by
    intro k _
    fin_cases k
    · exact h₁
    · exact h₂
    · exact hP.isHalfPlaneStream_poissonErrorRemainder.contDiffOn
    · exact (contDiff_poissonCorrector.of_le (by simp)).contDiffOn
  have hQ : strainFreeVelocity poissonCorrector f x = streamVelocity poissonCorrector f x := by
    cases f <;> simp [strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq,
      strainFreeVelocity_uy_eq, strainFreeVelocity_vx_eq, streamStrain_poissonCorrector]
  have happ : A.approx (fun y ↦ ω₁ y + P.poissonErrorRemainder y) f x =
      A.approx ω₁ f x + A.approx P.poissonErrorRemainder f x := by
    simp only [VelocityApproximation.approx]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ ω₁ y + P.poissonErrorRemainder y) = ω₁ + P.poissonErrorRemainder from rfl,
      map_add]
    ring
  rw [hsum, strainFreeVelocity_sum_smul _ _ _ hreg, Fin.sum_univ_four]
  simp only [hΨ, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, hQ]
  simp only [FrozenProfile.modifiedRemainder, FrozenProfile.finiteModeVelocity, Pi.add_apply,
    VelocityApproximation.remainder, happ]
  ring

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
