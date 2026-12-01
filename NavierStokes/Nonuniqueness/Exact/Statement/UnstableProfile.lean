/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import PDE.Fluid.NavierStokes.Nonuniqueness.UnstableProfile

/-!
# What Section 2.2 of Hou, Wang and Yang uses of the profile

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 16-20: the proof
of Theorem 1 from Theorem 2. It starts with "Let `ũ` be the self-similar solution corresponding
to the profile `Ũ` in Theorem 2", and then quotes these facts about `Ũ`:

* "`U^cut`, `Ũ` are in `W^{∞,4}`" (p. 17, before (2.28));
* "`Ũ ∈ W^{1,∞}`, `ṽ ∈ H¹_σ`" and the weak eigenvalue equation (p. 17);
* "By (2.5) and Proposition 3, both `Ũ` and `∇Ũ` are bounded and vanish at infinity" (p. 17);
* "only its boundedness in `C^k` norms is used" (p. 18);
* "by Theorem 2, we have at least one unstable eigenmode" (p. 18);
* "`V = Ũ - e^Δ u_in ∈ H¹`" and "The far-field decay established in Proposition 4 […] gives
  `V ∈ L^q` for every `q > 2`" (p. 19), which is (1.13).

## Motivation

Which properties of the exact profile does the nonuniqueness argument need? If we name them once,
Section 2.2 can be proved for every profile that has them, before Propositions 1 to 4 are proved
for the profile of the paper, and Theorem 2 has a precise target.

## The idea

The list above is the structure `NavierStokes.Nonuniqueness.UnstableProfile` of PDEAtlas,
which the existing proof of this level uses. That structure also has four fields that Section
2.2 does not quote and that are kept here: the smoothness of the pressure, `P̃ ∈ L²`,
`∇P̃ ∈ L²`, and the derivatives of `Ũ` of positive order in `L²`. There is one exception:
that structure also asks that the far field `A` is equivariant under rotations about the third axis.
No proof of PDEAtlas or of the existing proof uses this field. The paper localizes with the
Bogovskii operator and never uses a symmetry of `A` in Section 2.2. So
`Exact.UnstableProfile` is that structure without the symmetry, and the two are related by
`UnstableProfile.ofAxisymmetric` and `UnstableProfile.toAxisymmetric`.

The rate (1.13) is not a field. Section 2.2 cites it once, on p. 19, and `V ∈ L^q` for `q ⩾ 2`
already follows from the fields. So (1.13) is the proposition `UnstableProfile.FarFieldRate` about a
profile, and the one step that cites it takes it as a hypothesis.

## Main results

* `UnstableProfile` (**all** profiles): the input of Section 2.2.
* `UnstableProfile.FarFieldRate` (**all** profiles): the far-field rate (1.13) of Theorem 2.
* `UnstableProfile.ofAxisymmetric`, `UnstableProfile.toAxisymmetric` (**all**): a profile of
  PDEAtlas is a profile here, and a profile here whose `A` is axisymmetric is one of PDEAtlas.
  `toAxisymmetric_ofAxisymmetric` and `ofAxisymmetric_toAxisymmetric` say the two maps are
  inverse to each other.

## Relations

`NavierStokes.Nonuniqueness.UnstableProfile` is this structure together with `A_axisymmetric`.
Every profile of the existing proof gives one here through `ofAxisymmetric`; the module
`NavierStokes.Nonuniqueness.Exact.Statement.UnstableProfileInstance` does this for the profile of
level 8, so the structure has an instance. The modules of `Exact/Leray/` take PDEAtlas's
structure and do not use its field `A_axisymmetric`. `unstableProfileOfPropositions`
(`Exact/Regularity/ProfileEigenpair.lean`) produces a profile of this type from Propositions 1 to 4.

## What stays open

Nothing is proved about (1.13) in this module. It is Proposition 4:
`farFieldRate_unstableProfileOfWeak` (`Exact/Regularity/ProfileEigenpair.lean`) for the profile of
Propositions 1 to 4, and `farFieldRate_levelProfile` (`Exact/Regularity/LevelProfile.lean`) for the
profile of level 8.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Asymptotics
open scoped Sobolev SobolevSpace.WholeSpaceHilbert Topology

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **The profile that Section 2.2 starts from** (pp. 16-20): a smooth divergence-free solution
`Ũ`, with pressure `P̃`, of the self-similar profile equation (1.6), with bounded derivatives of
every order that tend to zero at infinity and lie in `L⁴`, derivatives of positive order in `L²`,
a pressure in `H¹`, a far field `|ξ|⁻¹ A(ξ/|ξ|)` whose datum satisfies (1.8), and a weak
eigenvalue `μ > 0` of the linearization, that is `λ̃ = -μ < 0` in (1.12).

The fields are those of `NavierStokes.Nonuniqueness.UnstableProfile` without `A_axisymmetric`,
which Section 2.2 does not use. -/
structure UnstableProfile where
  /-- The profile velocity `Ũ`. -/
  U : ℝ^3 → ℝ^3
  /-- The profile pressure `P̃`. -/
  P : ℝ^3 → ℝ
  /-- "`Ũ` is smooth" (Theorem 2, clause 1). -/
  contDiff_U : ContDiff ℝ (⊤ : ℕ∞) U
  /-- The pressure is smooth. -/
  contDiff_P : ContDiff ℝ (⊤ : ℕ∞) P
  /-- "`div Ũ = 0`", the third equation of (1.12). -/
  divergence_eq_zero : ∀ ξ, PDE.divergence U ξ = 0
  /-- The first equation of (1.12) in its pressure form:
  `-½ Ũ - ½ ξ·∇Ũ + (Ũ·∇)Ũ - ΔŨ + ∇P̃ = 0`. -/
  profile_eq : ∀ ξ, stationaryVelocityOperator U ξ + gradient P ξ = 0
  /-- "only its boundedness in `C^k` norms is used" (p. 18): every derivative of `Ũ` is
  bounded. -/
  bounded_derivatives : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k U ξ‖ ≤ C
  /-- "both `Ũ` and `∇Ũ` are bounded and vanish at infinity" (p. 17), for every order. -/
  derivatives_tendsto_zero :
    ∀ k : ℕ, Tendsto (iteratedFDeriv ℝ k U) (cocompact (ℝ^3)) (𝓝 0)
  /-- "`Ũ` [is] in `W^{∞,4}`" (p. 17). -/
  derivatives_memLp_four : ∀ k : ℕ, MemLp (iteratedFDeriv ℝ k U) 4 volume
  /-- Every derivative of positive order lies in `L²`. `Ũ` itself does not, because of its far
  field. -/
  derivatives_memLp_two : ∀ k : ℕ, 1 ≤ k → MemLp (iteratedFDeriv ℝ k U) 2 volume
  /-- The pressure lies in `L²`. -/
  pressure_memLp_two : MemLp P 2 volume
  /-- The pressure gradient lies in `L²`. -/
  pressure_gradient_memLp_two : MemLp (fderiv ℝ P) 2 volume
  /-- The angular datum `A` of the far field `|ξ|⁻¹ A(ξ/|ξ|)`, (1.4). -/
  A : ℝ^3 → ℝ^3
  /-- `A` is a function of the direction: homogeneous of degree zero. -/
  A_homogeneous : ∀ x (c : ℝ), 0 < c → A (c • x) = A x
  /-- `A` is smooth away from the origin. -/
  A_contDiffAt : ∀ x, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) A x
  /-- (1.8): the scale-invariant datum `|x|⁻¹ A(x/|x|)` is divergence-free in distributions. -/
  datum_divergenceFree :
    IncompressibleFlow.DistributionallyDivergenceFree (fun x ↦ ‖x‖⁻¹ • A x)
  /-- `Ũ` minus its far field, cut off near the origin, is square integrable. This is the
  `L²` part of "`V = Ũ - e^Δ u_in ∈ H¹`" (p. 19). -/
  nearField_memLp :
    MemLp (fun ξ ↦ U ξ - (1 - unitCutoff ξ) • (‖ξ‖⁻¹ • A ξ)) 2 volume
  /-- "by Theorem 2, we have at least one unstable eigenmode" (p. 18): a weak eigenvalue
  `μ = -λ̃ > 0` of the linearization, with a nonzero divergence-free eigenfunction in `H¹`. -/
  unstable : ∃ μ : ℝ, 0 < μ ∧ ∃ v : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)),
    v ≠ 0 ∧ Stationary.divergenceCLM v = 0 ∧ WeakEigenEquation U μ v

namespace UnstableProfile

/-- **The far-field rate (1.13) of Theorem 2** (p. 4), for a profile `E`:
`Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻²)` as `|ξ| → ∞`. Proposition 4 proves it for the profile of the
paper. Section 2.2 cites it once, for `V ∈ L^q` on p. 19. -/
def FarFieldRate (E : UnstableProfile) : Prop :=
  (fun ξ ↦ E.U ξ - ‖ξ‖⁻¹ • E.A ξ) =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2

/-- A profile of PDEAtlas is a profile in the sense of Section 2.2: forget that `A` is
axisymmetric. -/
def ofAxisymmetric (D : Nonuniqueness.UnstableProfile) : UnstableProfile where
  U := D.U
  P := D.P
  contDiff_U := D.contDiff_U
  contDiff_P := D.contDiff_P
  divergence_eq_zero := D.divergence_eq_zero
  profile_eq := D.profile_eq
  bounded_derivatives := D.bounded_derivatives
  derivatives_tendsto_zero := D.derivatives_tendsto_zero
  derivatives_memLp_four := D.derivatives_memLp_four
  derivatives_memLp_two := D.derivatives_memLp_two
  pressure_memLp_two := D.pressure_memLp_two
  pressure_gradient_memLp_two := D.pressure_gradient_memLp_two
  A := D.A
  A_homogeneous := D.A_homogeneous
  A_contDiffAt := D.A_contDiffAt
  datum_divergenceFree := D.datum_divergenceFree
  nearField_memLp := D.nearField_memLp
  unstable := D.unstable

/-- A profile in the sense of Section 2.2 whose angular datum is equivariant under rotations
about the third axis is a profile of PDEAtlas, so every theorem of the existing proof applies
to it. -/
def toAxisymmetric (E : UnstableProfile)
    (h : ∀ φ x, E.A (PDE.CoordinateSystems.axialRotation φ x) =
      PDE.CoordinateSystems.axialRotation φ (E.A x)) : Nonuniqueness.UnstableProfile where
  U := E.U
  P := E.P
  contDiff_U := E.contDiff_U
  contDiff_P := E.contDiff_P
  divergence_eq_zero := E.divergence_eq_zero
  profile_eq := E.profile_eq
  bounded_derivatives := E.bounded_derivatives
  derivatives_tendsto_zero := E.derivatives_tendsto_zero
  derivatives_memLp_four := E.derivatives_memLp_four
  derivatives_memLp_two := E.derivatives_memLp_two
  pressure_memLp_two := E.pressure_memLp_two
  pressure_gradient_memLp_two := E.pressure_gradient_memLp_two
  A := E.A
  A_homogeneous := E.A_homogeneous
  A_contDiffAt := E.A_contDiffAt
  A_axisymmetric := h
  datum_divergenceFree := E.datum_divergenceFree
  nearField_memLp := E.nearField_memLp
  unstable := E.unstable

/-- Forgetting the symmetry of a profile of PDEAtlas and putting it back gives the profile. -/
@[simp]
theorem toAxisymmetric_ofAxisymmetric (D : Nonuniqueness.UnstableProfile) :
    (ofAxisymmetric D).toAxisymmetric D.A_axisymmetric = D :=
  rfl

/-- Adding the symmetry to a profile and forgetting it gives the profile. -/
@[simp]
theorem ofAxisymmetric_toAxisymmetric (E : UnstableProfile)
    (h : ∀ φ x, E.A (PDE.CoordinateSystems.axialRotation φ x) =
      PDE.CoordinateSystems.axialRotation φ (E.A x)) :
    ofAxisymmetric (E.toAxisymmetric h) = E :=
  rfl

end UnstableProfile

end NavierStokes.Nonuniqueness.Exact
