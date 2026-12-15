/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.WeightedForcing
import PDE.FDeriv.Calculus

/-!
# The decomposition of the modified nonlinearity

## Motivation

How does the nonlinearity of the modified system separate into the part with the strain `U_x(0)`
at the origin and the part with the strain-free velocity `Ũ`, which the velocity estimates bound?
This module proves the two splittings of Part I (5.108) and (5.110) for an arbitrary velocity
field (step 4 of the outline, the bootstrap: the tables of the nonlinear terms follow these
splittings; question `bb-steps`).

## The idea

In the modified system (5.104) the nonlinearity is `Ñᵢ = B_op(U, W)ᵢ - U_x(0) D²ᵢWᵢ(0) f_{χ,i}`
(Part I (5.100b)) with the combined velocity `U = u(ω + ε̄)` of (5.93) and the full perturbation
`W = W₁ + Ŵ₂`. `FrozenProfile.modifiedNonlinearTerm_component` splits it into the transport of `W₁`,
the stretching `stretchTerm` of `W₁` (`N_{W₁}`, (5.108)) and the finite-rank nonlinearity `N_{Ŵ₂}`
of (5.110), which is `FrozenProfile.modifiedNonlinearTerm` applied to `Ŵ₂`. This module writes both
pieces with `U = Ũ + U_x(0)(x, -y)`, Part I (5.108)-(5.111) and Supplementary material I,
(8.10)-(8.13):

* `N_{W₁} = (U_x(0) ω₁, U_x(0) η₁ - Ũ_x η₁ - Ṽ_x ξ₁, 3 U_x(0) ξ₁ - Ũ_y η₁ + Ũ_x ξ₁)` (5.108),
  using `Ṽ_y = -Ũ_x`;
* `N_{Ŵ₂} = B_op(Ũ, Ŵ₂) + U_x(0) Ŵ_{2,M}` (5.110), where `B_op(Ũ, ·)` has strain `Ũ_x(0) = 0`
  and `Ŵ_{2,M} = B_op((x, -y), Ŵ₂) - D²Ŵ₂(0) f_χ` is
  `(ω̂₂ - x ∂ₓω̂₂ + y ∂ᵧω̂₂ - ω̂_{2,xy}(0) f_{χ,1}, η̂₂ - x ∂ₓη̂₂ + y ∂ᵧη̂₂ - η̂_{2,xy}(0) f_{χ,2},
  3 ξ̂₂ - x ∂ₓξ̂₂ + y ∂ᵧξ̂₂ - ξ̂_{2,xx}(0) f_{χ,3})`.

The mechanism is the linearity of `B_op(U, G)` in the velocity: the velocity is the strain-free
part plus the linear strain field `c (x, -y)`, and the action of the linear strain field is
explicit. The strain `U_x(0)` is a number bounded by the energy, and `Ũ` vanishes to higher order
at the origin, where the weights are singular.

In Supplementary material I, (8.13), the first entry of the line defining `Ŵ_{2,·,M}` reads
`(ω̂₂, η̂₂, ξ̂₂)`; the entries defined next to it, and Part I (5.110), are the ones used here.

The jet-corrected velocity term is stated for an arbitrary velocity field `U` given by its five
quantities `(u, v, u_x, u_y, v_x)` and an arbitrary number `c` in the role of the strain `U_x(0)`.
The modified nonlinearity and the finite-rank nonlinearity are the cases `U = u(ω + ε̄)`,
`c = U_x(0)` on `W` and on `Ŵ₂`.

## Main results

* `strainFreePart U c`: `Ũ = U - c (x, -y)`; `linearStrain c`: the field `c (x, -y)`
  (definitions).
* `weightRate U ρ`: `T_{d,N}(ρ) = ρ⁻¹ U·∇ρ`, Part I (5.107b) (definition).
* `jetCorrectedVelocityTerm U c G`: `B_op(U, G) - c D²G(0) f_χ` (definition).
* `strainFlowTerm G`: `Ŵ_{2,M}` for `G = Ŵ₂` (definition); `strainFlowTerm_component`: its three
  components (all states, all points).
* `jetCorrectedVelocityTerm_eq_add_strainFlowTerm`: the split (5.110),
  `B_op(U, G) - c D²G(0) f_χ = B_op(Ũ, G) + c Ŵ_{2,M}(G)` (all velocity fields, numbers `c` and
  states).
* `stretchTerm_eq_strainFreePart`: (5.108) in the strain-free velocity (all velocity fields,
  numbers `c` and states).

## Relations

`velocityTerm` is defined in `Interfaces/Velocity.lean`; its additivity in the velocity is
`velocityTerm_add_left` (`Stability/ModifiedSystem.lean`), where
`FrozenProfile.modifiedNonlinearTerm` is defined too. `stretchTerm` and
`FrozenProfile.modifiedNonlinearTerm_component` are in `Stability/WeightedForcing.lean`, and the
nonlinear ranges `f_χ` in `Interfaces/FiniteRank.lean`.

`Stability/NonlinearSupBounds.lean` and `Stability/NonlinearHolderBounds.lean` use the two
splittings for the bounds of the nonlinear terms in the weighted sup norms and in the Hölder
seminorms. `Stability/NonlinearTables.lean` and `Stability/NonlinearHolderForcing.lean` use the
definitions, and `Stability/ModeIntegrals.lean` uses `strainFlowTerm_component`. For 3D Euler,
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` uses `strainFreePart` and `weightRate`.

## What stays open

Nothing in this module: the statements are algebraic identities for all velocity fields and
states. No term is bounded here.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.100)-(5.111), and its
  Supplementary material I, Section 8.1.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE
open PDE (partialDerivWithin)

set_option linter.missingDocs true

/-! ### Velocity fields with a strain -/

/-- The velocity `Ũ = U - c (x, -y)` with the linear strain `c` removed, Part I (5.93) and
(4.8): `(u - c x₁, v + c x₂, u_x - c, u_y, v_x)`. -/
def strainFreePart (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) : VelocityComponent → ℝ^2 → ℝ
  | .u => fun x ↦ U .u x - c * x 0
  | .v => fun x ↦ U .v x + c * x 1
  | .ux => fun x ↦ U .ux x - c
  | .uy => U .uy
  | .vx => U .vx

/-- The linear strain field `c (x, -y)` with its gradient: `(c x₁, -c x₂, c, 0, 0)`. -/
def linearStrain (c : ℝ) : VelocityComponent → ℝ^2 → ℝ
  | .u => fun x ↦ c * x 0
  | .v => fun x ↦ -(c * x 1)
  | .ux => fun _ ↦ c
  | .uy => fun _ ↦ 0
  | .vx => fun _ ↦ 0

section Strain

variable (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)

/-- `U = Ũ + c (x, -y)`. -/
theorem strainFreePart_add_linearStrain : strainFreePart U c + linearStrain c = U := by
  funext f x
  cases f <;> simp [strainFreePart, linearStrain]

/-- `B_op(U, G) = B_op(Ũ, G) + B_op(c (x, -y), G)` with the strains `0` and `c`. -/
theorem velocityTerm_eq_strainFreePart_add (G : PerturbationState) :
    velocityTerm U c G =
      velocityTerm (strainFreePart U c) 0 G + velocityTerm (linearStrain c) c G := by
  have h := velocityTerm_add_left G (strainFreePart U c) (linearStrain c) 0 c
  rwa [strainFreePart_add_linearStrain, zero_add] at h

end Strain

/-! ### The weight rate and the jet-corrected velocity term -/

/-- The rate `T_{d,N}(ρ) = ρ⁻¹ U·∇ρ` that the transport by `U` of a weighted field adds to its
damping, Part I (5.107b). -/
def weightRate (U : VelocityComponent → ℝ^2 → ℝ) (ρ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  transportTerm (U .u) (U .v) ρ x / ρ x

/-- The velocity term with its near-origin jet correction, `B_op(U, G) - c D²G(0) f_χ`: Part I
(5.100b) with `U` in the role of `u(ω + ε̄)` and `c` in the role of `U_x(0)`. -/
def jetCorrectedVelocityTerm (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (G : PerturbationState) :
    PerturbationState :=
  velocityTerm U c G - ∑ k, (c * G.originJet k) • nonlinearRange k

/-- The modification `Ŵ_{2,M}` of Part I (5.110b): the action `B_op((x, -y), G)` of the unit
linear strain, minus the near-origin jet correction `D²G(0) f_χ`. -/
def strainFlowTerm (G : PerturbationState) : PerturbationState :=
  jetCorrectedVelocityTerm (linearStrain 1) 1 G

/-- The components of `Ŵ_{2,M}`, Part I (5.110b):
`G₁ - x ∂ₓG₁ + y ∂ᵧG₁ - G₁,xy(0) f_{χ,1}`, `G₂ - x ∂ₓG₂ + y ∂ᵧG₂ - G₂,xy(0) f_{χ,2}` and
`3 G₃ - x ∂ₓG₃ + y ∂ᵧG₃ - G₃,xx(0) f_{χ,3}`, with the derivatives within the closed upper
half-plane. This is the explicit form that the tables of `Ŵ_{2,M}` bound. Proof: the definition
of `B_op` for the linear strain field, in each component. -/
theorem strainFlowTerm_component (G : PerturbationState) (i : Fin 3) (x : ℝ^2) :
    (strainFlowTerm G).component i x =
      ![1, 1, 3] i * G.component i x -
        x 0 * partialDerivWithin 0 (G.component i) {y | 0 ≤ y 1} x +
        x 1 * partialDerivWithin 1 (G.component i) {y | 0 ≤ y 1} x -
        G.originJet i * (nonlinearRange i).component i x := by
  have hs := sum_smul_nonlinearRange_component (fun k ↦ 1 * G.originJet k) i x
  rw [strainFlowTerm, jetCorrectedVelocityTerm, PerturbationState.sub_component, Pi.sub_apply, hs]
  fin_cases i <;>
  · simp only [PerturbationState.component, velocityTerm, transportTerm, linearStrain]
    simp
    ring

/-- `c Ŵ_{2,M} = B_op(c (x, -y), G) - c D²G(0) f_χ`. -/
theorem smul_strainFlowTerm (c : ℝ) (G : PerturbationState) :
    c • strainFlowTerm G = jetCorrectedVelocityTerm (linearStrain c) c G := by
  have hc : ∀ i x, (c • strainFlowTerm G).component i x =
      (jetCorrectedVelocityTerm (linearStrain c) c G).component i x := fun i x ↦ by
    have hs := sum_smul_nonlinearRange_component (fun k ↦ c * G.originJet k) i x
    rw [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul, strainFlowTerm_component,
      jetCorrectedVelocityTerm, PerturbationState.sub_component, Pi.sub_apply, hs]
    fin_cases i <;>
    · simp only [PerturbationState.component, velocityTerm, transportTerm, linearStrain]
      simp
      ring
  ext x
  exacts [hc 0 x, hc 1 x, hc 2 x]

/-! ### The split of the finite-rank nonlinearity -/

/-- **The split form of Part I (5.110)**: `B_op(U, G) - c D²G(0) f_χ = B_op(Ũ, G) + c Ŵ_{2,M}(G)`,
with strain `0` in `B_op(Ũ, ·)`. It separates the part of the finite-rank nonlinearity that the
velocity tables bound from the part that is the number `c` times a fixed function of `G`. Proof:
`B_op` is additive in the velocity (`velocityTerm_eq_strainFreePart_add`), and the action of the
linear strain field with its jet correction is `c Ŵ_{2,M}` (`smul_strainFlowTerm`). -/
theorem jetCorrectedVelocityTerm_eq_add_strainFlowTerm (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    (G : PerturbationState) :
    jetCorrectedVelocityTerm U c G =
      velocityTerm (strainFreePart U c) 0 G + c • strainFlowTerm G := by
  rw [smul_strainFlowTerm, jetCorrectedVelocityTerm, jetCorrectedVelocityTerm,
    velocityTerm_eq_strainFreePart_add U c G]
  abel

/-- **`N_{W₁}` in the strain-free velocity**, Part I (5.108) and Supplementary material I (8.11):
with `c = U_x(0)`, the stretching part of `B_op(U, W₁)` is
`(c ω₁, c η₁ - Ũ_x η₁ - Ṽ_x ξ₁, 3 c ξ₁ - Ũ_y η₁ + Ũ_x ξ₁)`, the paper's `-Ṽ_y ξ₁` being
`Ũ_x ξ₁`. The bounds of `N_{W₁}` use this form. Proof: the definitions and algebra in each
component. -/
theorem stretchTerm_eq_strainFreePart (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    (G : PerturbationState) :
    stretchTerm U c G = ⟨fun x ↦ c * G.omega x,
      fun x ↦ c * G.eta x - strainFreePart U c .ux x * G.eta x - strainFreePart U c .vx x * G.xi x,
      fun x ↦ 3 * c * G.xi x - strainFreePart U c .uy x * G.eta x +
        strainFreePart U c .ux x * G.xi x⟩ := by
  ext x <;> simp only [stretchTerm, strainFreePart] <;> ring

end Boussinesq.BoundaryBlowup
