/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import PDE.Spaces.Holder.DirectionalQuotient

/-!
# The coefficient bounds of the linear weighted Hölder estimate

## Motivation

The final inequality (D.16) of the Hölder estimate is stated over a table of pairs of points.
Which bound of the linear part of the two-point forcing must this table dominate? (question
`bb-assumed`)

## The idea

Chen and Hou, Part I, Section 5.4 and Appendix D.1.2, bound the linear part of the two-point
forcing of the Hölder components of the energy by coefficient functions of `x`, `z` and
`h = x - z` times the energy: (D.12) for the damping difference, the nonlocal terms and the local
coupling terms of (D.13), and the first line of (D.15), the sup-norm alternative for distant pairs.
This module defines those coefficient functions, `FrozenProfile.linearHolderBound`, and the
structure `HolderLinearCertificates` that links them to the table
`StabilityTables.linearHolder` of the final inequality (D.16).

For the `j`-th component the weighted bad term of the modified system (5.103) is
`B_mod,j ψ_j = κ_j (W₁,π(j) ψ_π(j)) + Σ_f (ψ_f f_A) p_{j,f}`: the coupling coefficient
`κ = (ψ₁/ψ₂, -v̄^N_x, -ū^N_y)` multiplies `η₁ψ₂`, `ξ₁ψ₃`, `η₁ψ₂` (`ψ₂ = ψ₃`), and the
coefficient `p_{j,f}` (`nonlocalCoefficient`) multiplies the weighted remainder `ψ_f f_A` of the
velocity quantity `f ∈ {u, v, u_x, u_y, v_x}`, with `ψ_f = ψ_u` for `u, v` and `ψ₁` for the
gradient (Part I (D.12): `U_A ψ_u · ω̄_x ψ₁/ψ_u`, `U_{x,A} ψ₁ · θ̄_x ψ₂/ψ₁`, ...). The remainder
`U_A = u_A(ω₁) + u_A(ε̄₁)` has a perturbative part, bounded by the velocity tables of Part II,
Lemma 2.3 times the energy, and the part `ψ_f f_A(ε̄₁)` of the Poisson error
(`poissonVelocityRemainder`), which enters the bounds as a function.

The bounds follow the bookkeeping of the paper (Part I (5.37)-(5.42)):

* `nonlocalLegBound`: on a segment parallel to a coordinate axis, the product estimate (5.39) of
  `(ψ_f f_A) p_{j,f}` with the Hölder quotient of the velocity factor from the velocity table and
  the quotient of the coefficient, the better of the two splittings;
* `nonlocalHolderBound`: the better of the two rectangular paths (5.40)-(5.41), or the sup-norm
  bound at the two points;
* `localHolderBound`: the coupling term by the weighted Hölder seminorm of the partner component
  (coefficient at `x` or at `z`, (5.48), (5.49), (5.51)) or by its weighted sup norm (5.50);
* `dampingDifferenceBound`: the term `δ(d^num_{j,L}(ψ_j)) g_j(h) (W₁ⱼψⱼ)(p')` of (5.45), (5.46),
  where `p'` is the point other than the base point of the damping;
* `linearHolderBound`: `μ_{h,j}` times their sum.

Every bound is an upper bound of the difference itself; the minima are taken only between valid
bounds of the same quantity.

## Main results

* `velocityComponents`, `couplingIndex`: the five velocity quantities and the partner `π(j)` of
  the coupling term (definitions).
* `FrozenProfile.profileFactor`, `FrozenProfile.nonlocalCoefficient`,
  `FrozenProfile.couplingCoefficient`, `FrozenProfile.poissonVelocityRemainder`: the coefficients
  of the weighted bad term (definitions).
* `FrozenProfile.velocityQuotientBound`, `FrozenProfile.velocitySupBound`,
  `FrozenProfile.nonlocalLegBound`, `FrozenProfile.nonlocalSegmentBound`,
  `FrozenProfile.nonlocalSupBound`, `FrozenProfile.nonlocalHolderBound`,
  `FrozenProfile.localHolderBound`, `FrozenProfile.dampingDifferenceBound`: the bounds of the
  pieces (definitions).
* `FrozenProfile.remainderLegBound`, `FrozenProfile.remainderSegmentBound`,
  `FrozenProfile.remainderSupBound`, `FrozenProfile.remainderHolderBound`: the same bounds of
  `B_op(u_A(ω), W̄)ⱼ ψⱼ` for a vorticity `ω` whose velocity control with one of the weights of the
  certificates is at most `E`, without the Poisson error of the profile (definitions); the bundle
  uses them with the weight `φ_elli` for the Poisson error of the modes.
* `FrozenProfile.linearHolderBound`: the linear coefficient of the Hölder estimate (definition).
* `HolderLinearCertificates`: the parameters `γ` of the velocity control are at most
  `(1/τ₁, g₁(0, 1)/τ₁)`, and the table `linearHolder` dominates `linearHolderBound` at `E_*` on the
  ordered pairs `x₁ ≤ z₁` of distinct points of the quadrant (definition; fields `gamma_le`,
  `linear_le`).

## Relations

The velocity tables `VelocityBudget` and the tables `StabilityTables` are defined in
`Interfaces/Certificates.lean`; `HolderSpace.holderQuotient` and `HolderSpace.boxBound` are of
PDEAtlas.

`Interfaces/BoxCertificates.lean` states the domination of `linearHolderBound` on the pairs of
the box; on the other pairs the glued table is `linearHolderBound` itself. So
`Stability/FarFieldGlue.lean` proves `HolderLinearCertificates` for the tables of the whole
quadrant (`Certificates.holderLinear`). `Stability/HolderLinear.lean` proves that
`linearHolderBound` bounds the linear part of the two-point forcing, and
`Stability/HolderEstimate.lean` uses it in the Hölder estimate. For 3D Euler,
`EulerBlowup/Boundary/Stability/FarXiLinear.lean` and
`EulerBlowup/Boundary/Stability/PlanarTables.lean` use these definitions.

## What stays open

This module has definitions only. `HolderLinearCertificates` is not a field of the bundle: it is
proved in `Stability/FarFieldGlue.lean` from the fields `NumericalBounds.box` and
`NumericalBounds.velocityGamma_le`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Section 5.4 and Appendix D.1.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set
open PDE (partialDerivWithin)

set_option linter.missingDocs true

/-- The five velocity quantities `u, v, u_x, u_y, v_x` of the finite-rank approximation. -/
def velocityComponents : Fin 5 → VelocityComponent :=
  ![.u, .v, .ux, .uy, .vx]

/-- The partner `π(j)` of the coupling term of the `j`-th bad term: `η₁` in `B_mod,1`, `ξ₁` in
`B_mod,2` and `η₁` in `B_mod,3` (Part I (5.103)). -/
def couplingIndex : Fin 3 → Fin 3 :=
  ![1, 2, 1]

namespace FrozenProfile

variable (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)

/-- The profile factor of the velocity quantity `f` in the `j`-th component of `B_op(U, W̄)`
without strain, Part I (5.5), (5.103): `-ω̄_x`, `-ω̄_y` for `u, v` in the first component;
`-∂_x θ̄_x`, `-∂_y θ̄_x`, `-θ̄_x`, `-θ̄_y` for `u, v, u_x, v_x` in the second; `-∂_x θ̄_y`,
`-∂_y θ̄_y`, `-θ̄_x`, `θ̄_y` for `u, v, u_y, u_x` in the third. The derivatives are taken within
the closed upper half-plane. -/
def profileFactor (j : Fin 3) : VelocityComponent → ℝ^2 → ℝ
  | .u => fun x ↦ -partialDerivWithin 0 (P.state.component j) {y | 0 ≤ y 1} x
  | .v => fun x ↦ -partialDerivWithin 1 (P.state.component j) {y | 0 ≤ y 1} x
  | .ux => fun x ↦ ![0, -P.state.eta x, P.state.xi x] j
  | .uy => fun x ↦ ![0, 0, -P.state.eta x] j
  | .vx => fun x ↦ ![0, -P.state.xi x, 0] j

/-- The coefficient `p_{j,f} = (profileFactor j f) ψ_j / ψ_f` of the weighted velocity quantity
`ψ_f f_A` in the weighted bad term `B_mod,j ψ_j`, Part I (D.12). -/
def nonlocalCoefficient (j : Fin 3) (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  P.profileFactor j f x * holderWeight j x / f.seminormWeight x

/-- The coupling coefficient `κ_j = (ψ₁/ψ₂, -v̄^N_x, -ū^N_y)ⱼ`: the coupling term of
`B_mod,j ψ_j` is `κ_j (W₁,π(j) ψ_π(j))`, Part I (5.103), (D.13). -/
def couplingCoefficient (j : Fin 3) (x : ℝ^2) : ℝ :=
  ![holderWeight 0 x / holderWeight 1 x, -P.numericalVelocityDeriv 0 1 x,
    -P.numericalVelocityDeriv 1 0 x] j

/-- The weighted remainder `ψ_f f_A(ε̄₁)` of the velocity approximation applied to the Poisson
error `ε̄₁` with its stream function, the explicit part of `ψ_f U_{f,A}` (Part I (5.93a)). -/
def poissonVelocityRemainder (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  f.seminormWeight x * A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x

/-- The bound `C_{f,i}(a, c, φ₁) E + Q(ψ_f f_A(ε̄₁); a, c)` of the Hölder quotient of
`ψ_f U_{f,A}` between two points `a`, `c` that differ only in the coordinate `i`, from the velocity
certificate with the decay weight `φ₁` (Part II, Lemma 2.3). -/
def velocityQuotientBound (f : VelocityComponent) (i : Fin 2) (a c : ℝ^2) (E : ℝ) : ℝ :=
  max (v.holder f 0 i a c) 0 * E +
    HolderSpace.holderQuotient (1 / 2) (P.poissonVelocityRemainder A f) a c

/-- The bound `(ψ_f / ρ_f)(a) C_{f,∞}(a, φ₁) E + |ψ_f f_A(ε̄₁)(a)|` of `|ψ_f U_{f,A}(a)|`, where the
velocity certificate bounds the remainder with the sup weight `ρ_f` (Part II, Lemma 2.3). -/
def velocitySupBound (f : VelocityComponent) (a : ℝ^2) (E : ℝ) : ℝ :=
  f.seminormWeight a / f.supWeight a * max (v.sup f 0 a) 0 * E +
    |P.poissonVelocityRemainder A f a|

/-- The product estimate (Part I (5.39)) of `(ψ_f U_{f,A}) p_{j,f}` on a segment from `a` to `c`
parallel to the coordinate axis `i`, per unit of `|a - c|^{1/2}`: the better of the two
splittings, with the velocity factors bounded by `velocityQuotientBound`, `velocitySupBound`. -/
def nonlocalLegBound (j : Fin 3) (f : VelocityComponent) (i : Fin 2) (a c : ℝ^2) (E : ℝ) : ℝ :=
  min (P.velocityQuotientBound A v f i a c E * |P.nonlocalCoefficient j f a| +
      HolderSpace.holderQuotient (1 / 2) (P.nonlocalCoefficient j f) a c *
        P.velocitySupBound A v f c E)
    (P.velocityQuotientBound A v f i a c E * |P.nonlocalCoefficient j f c| +
      HolderSpace.holderQuotient (1 / 2) (P.nonlocalCoefficient j f) a c *
        P.velocitySupBound A v f a E)

/-- The sum over the five velocity quantities of `nonlocalLegBound`. -/
def nonlocalSegmentBound (j : Fin 3) (i : Fin 2) (a c : ℝ^2) (E : ℝ) : ℝ :=
  ∑ m, P.nonlocalLegBound A v j (velocityComponents m) i a c E

/-- The sup-norm bound `Σ_f |ψ_f U_{f,A}(a)| |p_{j,f}(a)|` of the nonlocal part of
`B_mod,j ψ_j` at a point. -/
def nonlocalSupBound (j : Fin 3) (a : ℝ^2) (E : ℝ) : ℝ :=
  ∑ m, P.velocitySupBound A v (velocityComponents m) a E *
    |P.nonlocalCoefficient j (velocityComponents m) a|

/-- The bound of `|δ(Σ_f (ψ_f U_{f,A}) p_{j,f})(x, z)|`, Part I (D.12) `L_nloc,j` and (D.15): the
better of the rectangular paths through `(z₁, x₂)` and through `(x₁, z₂)` (5.40)-(5.42), (5.52),
and of the sup-norm bound at the two points. -/
def nonlocalHolderBound (j : Fin 3) (x z : ℝ^2) (E : ℝ) : ℝ :=
  min
    (min (P.nonlocalSegmentBound A v j 0 x !₂[z 0, x 1] E * |x 0 - z 0| ^ (1 / 2 : ℝ) +
        P.nonlocalSegmentBound A v j 1 !₂[z 0, x 1] z E * |x 1 - z 1| ^ (1 / 2 : ℝ))
      (P.nonlocalSegmentBound A v j 1 x !₂[x 0, z 1] E * |x 1 - z 1| ^ (1 / 2 : ℝ) +
        P.nonlocalSegmentBound A v j 0 !₂[x 0, z 1] z E * |x 0 - z 0| ^ (1 / 2 : ℝ)))
    (P.nonlocalSupBound A v j x E + P.nonlocalSupBound A v j z E)

/-- The product estimate (Part I (5.39)) of `(ψ_f f_A(ω)) p_{j,f}` on a segment from `a` to `c`
parallel to the coordinate axis `i`, per unit of `|a - c|^{1/2}`, for a vorticity `ω` whose velocity
control with the weight of index `k` of the certificates is at most `E`: the better of the two
splittings, with the velocity factor bounded by the certificates, `max(C_{f,i}(a, c), 0) E` for its
Hölder quotient and `(ψ_f/ρ_f) max(C_{f,∞}, 0) E` for its values. With `k = 2`, the weight `φ_elli`,
it is the bound of the velocity remainder of the Poisson error of the modes, Part I, Section 5.8. -/
def remainderLegBound (k j : Fin 3) (f : VelocityComponent) (i : Fin 2) (a c : ℝ^2) (E : ℝ) :
    ℝ :=
  min (max (v.holder f k i a c) 0 * E * |P.nonlocalCoefficient j f a| +
      HolderSpace.holderQuotient (1 / 2) (P.nonlocalCoefficient j f) a c *
        (f.seminormWeight c / f.supWeight c * max (v.sup f k c) 0 * E))
    (max (v.holder f k i a c) 0 * E * |P.nonlocalCoefficient j f c| +
      HolderSpace.holderQuotient (1 / 2) (P.nonlocalCoefficient j f) a c *
        (f.seminormWeight a / f.supWeight a * max (v.sup f k a) 0 * E))

/-- The sum over the five velocity quantities of `remainderLegBound`. -/
def remainderSegmentBound (k j : Fin 3) (i : Fin 2) (a c : ℝ^2) (E : ℝ) : ℝ :=
  ∑ m, P.remainderLegBound A v k j (velocityComponents m) i a c E

/-- The sup-norm bound `Σ_f (ψ_f/ρ_f)(a) max(C_{f,∞}(a), 0) E |p_{j,f}(a)|` of
`B_op(u_A(ω), W̄)ⱼ ψⱼ` at a point, for a vorticity `ω` whose velocity control with the weight of
index `k` is at most `E`. -/
def remainderSupBound (k j : Fin 3) (a : ℝ^2) (E : ℝ) : ℝ :=
  ∑ m, (velocityComponents m).seminormWeight a / (velocityComponents m).supWeight a *
    max (v.sup (velocityComponents m) k a) 0 * E *
      |P.nonlocalCoefficient j (velocityComponents m) a|

/-- The bound of `|δ(B_op(u_A(ω), W̄)ⱼ ψⱼ)(x, z)|` for a vorticity `ω` whose velocity control with
the weight of index `k` is at most `E`: the better of the rectangular paths through `(z₁, x₂)` and
through `(x₁, z₂)`, Part I (5.40)-(5.42), and of the sup-norm bound at the two points, as
`nonlocalHolderBound` without the Poisson error of the profile. With `k = 2` it bounds the action
on the profile of the velocity remainder of the Poisson error `ε̂₁` of the modes, which Part I,
Section 5.8 puts into `U_A`. -/
def remainderHolderBound (k j : Fin 3) (x z : ℝ^2) (E : ℝ) : ℝ :=
  min
    (min (P.remainderSegmentBound A v k j 0 x !₂[z 0, x 1] E * |x 0 - z 0| ^ (1 / 2 : ℝ) +
        P.remainderSegmentBound A v k j 1 !₂[z 0, x 1] z E * |x 1 - z 1| ^ (1 / 2 : ℝ))
      (P.remainderSegmentBound A v k j 1 x !₂[x 0, z 1] E * |x 1 - z 1| ^ (1 / 2 : ℝ) +
        P.remainderSegmentBound A v k j 0 !₂[x 0, z 1] z E * |x 0 - z 0| ^ (1 / 2 : ℝ)))
    (P.remainderSupBound A v k j x E + P.remainderSupBound A v k j z E)

/-- The bound of `g_j(h) |δ(κ_j W₁,π(j) ψ_π(j))(x, z)|`, `h = x - z`, Part I (D.13) with
(5.48)-(5.51): with the coefficient at `x`,
`g_j/(μ_{h,π} g_π) |κ_j(x)| E + g_j δ_□(κ_j) (ψ_π/φ_π)(z) E`; the same with `x` and `z` exchanged;
and the sup-norm form `g_j (|κ_j| ψ_π/φ_π (x) + |κ_j| ψ_π/φ_π (z)) E`. -/
def localHolderBound (j : Fin 3) (x z : ℝ^2) (E : ℝ) : ℝ :=
  min
    (min
      (holderGap j (x - z) / (holderScale (couplingIndex j) * holderGap (couplingIndex j) (x - z)) *
          |P.couplingCoefficient j x| * E +
        holderGap j (x - z) * HolderSpace.boxBound (1 / 2) (P.couplingCoefficient j) 1 x z (x - z) *
          (holderWeight (couplingIndex j) z / decayWeight (couplingIndex j) z) * E)
      (holderGap j (x - z) / (holderScale (couplingIndex j) * holderGap (couplingIndex j) (x - z)) *
          |P.couplingCoefficient j z| * E +
        holderGap j (x - z) * HolderSpace.boxBound (1 / 2) (P.couplingCoefficient j) 1 x z (x - z) *
          (holderWeight (couplingIndex j) x / decayWeight (couplingIndex j) x) * E))
    (holderGap j (x - z) *
      (|P.couplingCoefficient j x| *
          (holderWeight (couplingIndex j) x / decayWeight (couplingIndex j) x) +
        |P.couplingCoefficient j z| *
          (holderWeight (couplingIndex j) z / decayWeight (couplingIndex j) z)) * E)

/-- The bound `g_j(h) |δ(d^num_{j,L}(ψ_j))(x, z)| (ψ_j/φ_j)(p') E` of the damping difference of
Part I (5.45), (5.46), (D.12), where `p'` is `z` if the base point of the damping is `x`
(`base = true`) and `x` otherwise. -/
def dampingDifferenceBound (j : Fin 3) (base : Bool) (x z : ℝ^2) (E : ℝ) : ℝ :=
  holderGap j (x - z) *
      |P.dampingCoefficient j (holderWeight j) x - P.dampingCoefficient j (holderWeight j) z| *
    (holderWeight j (if base then z else x) / decayWeight j (if base then z else x)) * E

/-- The linear coefficient of the Hölder estimate, Part I (D.12), (D.13) and (D.15), is
`μ_{h,j} (g_j |δd| ψ_j/φ_j(p') E + g_j L_nloc,j + L_loc,j)` with the alternatives above. It bounds
`μ_{h,j}` times the linear part of the two-point forcing of the `j`-th Hölder component when the
energy `E₂` is at most `E`. -/
def linearHolderBound (j : Fin 3) (base : Bool) (x z : ℝ^2) (E : ℝ) : ℝ :=
  holderScale j * (P.dampingDifferenceBound j base x z E +
    holderGap j (x - z) * P.nonlocalHolderBound A v j x z E + P.localHolderBound j x z E)

end FrozenProfile

/-- **The certificate of the linear Hölder tables**: the parameters `γ` of the velocity certificates
are at most `(1/τ₁, g₁(0, 1)/τ₁)` (so that the velocity control of Part II, Lemma 2.3 is at most
`E₁`, by (5.26)), and the linear two-point table of (D.16) dominates the linear coefficient
`linearHolderBound` at `E_*` on the ordered pairs `x₁ ≤ z₁` of the quadrant, with the base point of
the damping table. For the velocity budget and the stability tables of the bundle it is the
theorem `Certificates.holderLinear`. -/
structure HolderLinearCertificates (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (b : StabilityTables) : Prop where
  /-- The parameters `γ₁`, `γ₂` of the velocity control are at most `1/τ₁` and `g₁(0, 1)/τ₁`. Then
  the control of Part II, Lemma 2.3 with the weight `φ₁` is at most `E₁`, by Part I (5.26). The
  paper prints `τ₁ = 5`, Part I (C.5). -/
  gamma_le : v.gamma 0 ≤ 1 / holderCoupling ∧
    v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the table `linearHolder`
  dominates the linear coefficient of the two-point estimate at the level `E_*`, with the base point
  of the damping table. Part I (D.12), (D.13) and the first line of (D.15). The paper prints no
  table. -/
  linear_le : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    P.linearHolderBound A v j (b.basePoint j x z) x z energyThreshold ≤ b.linearHolder j x z

end Boussinesq.BoundaryBlowup
