/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.SymbolDecay
public import PDE.Fluid.Incompressible.Operators
public import PDE.Fluid.NavierStokes.Stationary.Linearization
public import PDE.Fluid.NavierStokes.Stationary.Representative
public import PDE.Spaces.Sobolev.GraphSpace.Local.Order

/-!
# Assumption 1 of Hou, Wang and Yang: the approximate profiles

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Assumption 1 with (1.14) and
(1.15), pp. 5-6. It reads:

> The tuple `(Ū, P̄, v̄, q̄, λ̄)` is an approximate solution of (1.12) with small residuals:
>
> `-½ Ū - ½ ξ·∇Ū + Ū·∇Ū - ΔŪ + ∇P̄ = E_U`,
> `-½ v̄ - ½ ξ·∇v̄ + Ū·∇v̄ + v̄·∇Ū + ∇q̄ - Δv̄ = λ̄ v̄ + E_v`, `λ̄ < 0`,
> `div Ū = 0`, `div v̄ = 0`,
>
> where `v̄` is normalized (i.e., `‖v̄‖_{L²} = 1`), and the orthogonality condition
> `⟨E_v, v̄⟩ = 0` is satisfied upon a possible modification of `λ̄`. The small residuals `E_U`
> and `E_v` are bounded by `‖E_U‖_{L²} ⩽ ε_U`, `‖E_v‖_{L²} ⩽ ε_v`. […] Here
> `Ū, v̄ ∈ C^∞_σ(ℝ³ ∖ {0}) ∩ H²_loc`. In the far field, `Ū` satisfies the boundary condition
> `Ū(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻³)` (1.14) […] for a suitable `A` with the divergence-free
> constraint (1.8). Moreover, for any index `j ⩾ 0`, we have
> `∇ʲŪ(ξ) = ∇ʲ(|ξ|⁻¹ A(ξ/|ξ|)) + O(|ξ|⁻ʲ⁻³)` (1.15).

## Motivation

What exactly does the computer-assisted part of the paper assume about the numerical profile and
the numerical eigenpair? Propositions 1 and 2 start from Assumption 1, and so do Propositions 3
and 4, which use only its clauses on `Ū`. We want one Lean statement that all of them share.

## The idea

We transcribe, one field for each printed clause, in the printed order (`ApproximateSolution`). The
clauses on `Ū` that Section 2.1 uses are a structure of their own, `ApproximateSolution.Profile`, so
that the regularity of the exact profile does not have to carry the eigenpair. Section 2.1 (p. 10)
asks `Ū ∈ H¹_loc` where Assumption 1 prints `H²_loc`, and `ApproximateSolution.Profile` asks the
weaker one.

Section 4.4 and Theorem 2 use more of `v̄` than Assumption 1 prints: the pairing (4.6) integrates
by parts against `v̄`, the function `h₀` of (4.49) has to be square integrable, and Theorem 2
asserts `ṽ = v̄ + v ∈ H¹`. These extra clauses are **not printed**. They are the separate
structure `ApproximateSolution.Supplement`, so that a reader sees at once which theorem uses them;
no theorem of this folder uses it yet.

## Main results

* `ApproximateSolution` (**all** tuples): Assumption 1 as printed.
* `ApproximateSolution.Profile` (**all** pairs `Ū`, `A`): its clauses on `Ū`, with `H¹_loc`.
* `ApproximateSolution.Supplement` (**all** `v̄`): what Section 4.4 and Theorem 2 use of `v̄` in
  addition. Not printed.
* `ApproximateSolution.profile` (**all**): Assumption 1 gives its profile clauses.

## Readings

* `A` is a function on the unit sphere in the paper. Here it is a function on `ℝ³` that is
  homogeneous of degree zero and smooth away from the origin, so `A(ξ/|ξ|)` is `A ξ`.
* The two equations are identities of functions on `ℝ³ ∖ {0}`, where `Ū` and `v̄` are smooth.
  Nothing is printed about `P̄` and `q̄`. We ask that they are differentiable away from the
  origin, which the gradients in the equations need.
* "`div Ū = 0`, `div v̄ = 0`" and the subscript `σ` are read in the sense of distributions on all
  of `ℝ³`. For fields in `H²_loc` this is the same as the pointwise identity away from the
  origin, and it is the form that every later step uses.
* (1.14) and (1.15) are one clause, symbol decay of order `-3` of `Ū - |ξ|⁻¹ A`: every derivative
  of order `j` is bounded by a multiple of `|ξ|⁻ʲ⁻³` for `|ξ| ⩾ 1`. For a function that is smooth
  away from the origin, a bound for `|ξ| → ∞` and a bound for `|ξ| ⩾ 1` are the same thing.
* `‖·‖_{L²}` is the `L²` norm on `ℝ³` of the Euclidean length, as in Section 1.7.

## Relations

`ApproximateSolution.Profile` has the far-field clauses of
`NavierStokes.Nonuniqueness.UnstableProfile` (`A_homogeneous`, `A_contDiffAt`) and
`PDE.Analysis.HasSymbolDecay` for (1.14) and (1.15). `ApproximateSolution.profile` uses
`SobolevSpace.GraphSpace.IsLocallyWkpOn.of_le`. Propositions 1 and 2
(`Exact.ProfilePerturbation`, `Exact.EigenpairPerturbation`) are statements about such a tuple; in
Lean they do not take `ApproximateSolution` as a hypothesis.

## What stays open

No tuple is shown to satisfy `ApproximateSolution` here. For the data of November 2026 it is
`November.approximateSolution_of_inputs` (`Exact/Candidates/ApproximateSolution.lean`), from (4.65),
(4.66) and (4.67), and `EigenResidual.approximateSolution` (`ExactCert/EigenResidual/Bound.lean`),
with no hypothesis. The far-field clause of `ApproximateSolution.Profile` holds for every
coefficient array of the level's own representation
(`CandidateCoefficients.hasSymbolDecay_cartesianVelocity_sub_farField`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

open SobolevSpace.GraphSpace

set_option linter.missingDocs true

/-- **The clauses of Assumption 1 on the profile `Ū`** (pp. 5-6), as Section 2.1 uses them
(p. 10): `Ū` is smooth away from the origin, lies in `H¹_loc`, is divergence-free in the sense of
distributions, and has the far field `|ξ|⁻¹ A(ξ/|ξ|)` to order `|ξ|⁻³` with all derivatives,
(1.14) and (1.15). `A` is homogeneous of degree zero and smooth away from the origin.

Assumption 1 prints `H²_loc`. Propositions 3 and 4 need `H¹_loc` only, so this structure asks for
that. The constraint (1.8) on `A` is not a field: it follows from the other clauses, which is
not proved here: `distributionallyDivergenceFree_datum` (`Exact/Regularity/FarField.lean`). -/
structure ApproximateSolution.Profile (Ubar A : ℝ^3 → ℝ^3) : Prop where
  /-- "`Ū ∈ C^∞(ℝ³ ∖ {0})`". -/
  contDiffOn : ContDiffOn ℝ ∞ Ubar {0}ᶜ
  /-- "`Ū ∈ H¹_loc`" (p. 10), componentwise. -/
  locallyH1 : ∀ i : Fin 3, IsLocallyWkpOn 1 2 univ fun ξ ↦ Ubar ξ i
  /-- "`div Ū = 0`", in the sense of distributions on `ℝ³`. -/
  divergenceFree : IncompressibleFlow.DistributionallyDivergenceFree Ubar
  /-- `A` is a function of the direction `ξ/|ξ|`: homogeneous of degree zero. -/
  A_homogeneous : ∀ x (c : ℝ), 0 < c → A (c • x) = A x
  /-- `A` is smooth away from the origin. -/
  A_contDiffAt : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ A x
  /-- (1.14) and (1.15): `∇ʲ(Ū - |ξ|⁻¹ A) = O(|ξ|⁻ʲ⁻³)` for every `j ⩾ 0`. -/
  farField : PDE.Analysis.HasSymbolDecay (-3) fun ξ ↦ Ubar ξ - ‖ξ‖⁻¹ • A ξ

/-- **Assumption 1 of Hou, Wang and Yang, as printed** (pp. 5-6): the tuple
`(Ū, P̄, v̄, q̄, λ̄)` is an approximate solution of (1.12) with residuals `E_U`, `E_v` of `L²`
norms at most `ε_U`, `ε_v`, and `A` is the angular datum of the far field of `Ū`.

The fields follow the printed text in its order. The module docstring lists the five places
where the words leave a choice. -/
structure ApproximateSolution (Ubar : ℝ^3 → ℝ^3) (Pbar : ℝ^3 → ℝ) (vbar : ℝ^3 → ℝ^3)
    (qbar : ℝ^3 → ℝ)
    (lambdabar : ℝ) (EU Ev : ℝ^3 → ℝ^3) (epsU epsv : ℝ) (A : ℝ^3 → ℝ^3) : Prop where
  /-- `P̄` is differentiable away from the origin, so that `∇P̄` in the first equation is a
  gradient. -/
  differentiableAt_Pbar : ∀ ξ, ξ ≠ 0 → DifferentiableAt ℝ Pbar ξ
  /-- `q̄` is differentiable away from the origin. -/
  differentiableAt_qbar : ∀ ξ, ξ ≠ 0 → DifferentiableAt ℝ qbar ξ
  /-- "`-½ Ū - ½ ξ·∇Ū + Ū·∇Ū - ΔŪ + ∇P̄ = E_U`", at every `ξ ≠ 0`. -/
  profile_eq : ∀ ξ, ξ ≠ 0 → stationaryVelocityOperator Ubar ξ + gradient Pbar ξ = EU ξ
  /-- "`-½ v̄ - ½ ξ·∇v̄ + Ū·∇v̄ + v̄·∇Ū + ∇q̄ - Δv̄ = λ̄ v̄ + E_v`", at every `ξ ≠ 0`. -/
  eigen_eq : ∀ ξ, ξ ≠ 0 →
    stationaryVelocityLinearization Ubar vbar ξ + gradient qbar ξ = lambdabar • vbar ξ + Ev ξ
  /-- "`λ̄ < 0`". -/
  lambdabar_neg : lambdabar < 0
  /-- "`div Ū = 0`", in the sense of distributions on `ℝ³`. -/
  divergenceFree_Ubar : IncompressibleFlow.DistributionallyDivergenceFree Ubar
  /-- "`div v̄ = 0`", in the sense of distributions on `ℝ³`. -/
  divergenceFree_vbar : IncompressibleFlow.DistributionallyDivergenceFree vbar
  /-- `v̄ ∈ L²`, which "`‖v̄‖_{L²} = 1`" presupposes. -/
  memLp_vbar : MemLp vbar 2 volume
  /-- "`v̄` is normalized (i.e., `‖v̄‖_{L²} = 1`)". -/
  norm_vbar : eLpNorm vbar 2 volume = 1
  /-- `E_v ∈ L²`, so that the pairing with `v̄` is an integral. -/
  memLp_Ev : MemLp Ev 2 volume
  /-- "the orthogonality condition `⟨E_v, v̄⟩ = 0` is satisfied". -/
  orthogonal : ∫ ξ, ⟪Ev ξ, vbar ξ⟫ = 0
  /-- `E_U ∈ L²`. -/
  memLp_EU : MemLp EU 2 volume
  /-- "`‖E_U‖_{L²} ⩽ ε_U`". -/
  norm_EU_le : eLpNorm EU 2 volume ≤ ENNReal.ofReal epsU
  /-- "`‖E_v‖_{L²} ⩽ ε_v`". -/
  norm_Ev_le : eLpNorm Ev 2 volume ≤ ENNReal.ofReal epsv
  /-- "`Ū ∈ C^∞(ℝ³ ∖ {0})`". -/
  contDiffOn_Ubar : ContDiffOn ℝ ∞ Ubar {0}ᶜ
  /-- "`v̄ ∈ C^∞(ℝ³ ∖ {0})`". -/
  contDiffOn_vbar : ContDiffOn ℝ ∞ vbar {0}ᶜ
  /-- "`Ū ∈ H²_loc`", componentwise. -/
  locallyH2_Ubar : ∀ i : Fin 3, IsLocallyWkpOn 2 2 univ fun ξ ↦ Ubar ξ i
  /-- "`v̄ ∈ H²_loc`", componentwise. -/
  locallyH2_vbar : ∀ i : Fin 3, IsLocallyWkpOn 2 2 univ fun ξ ↦ vbar ξ i
  /-- `A` is a function of the direction `ξ/|ξ|`: homogeneous of degree zero. -/
  A_homogeneous : ∀ x (c : ℝ), 0 < c → A (c • x) = A x
  /-- `A` is smooth away from the origin. -/
  A_contDiffAt : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ A x
  /-- (1.14) and (1.15): `∇ʲ(Ū - |ξ|⁻¹ A) = O(|ξ|⁻ʲ⁻³)` for every `j ⩾ 0`. -/
  farField : PDE.Analysis.HasSymbolDecay (-3) fun ξ ↦ Ubar ξ - ‖ξ‖⁻¹ • A ξ
  /-- "for a suitable `A` with the divergence-free constraint (1.8)":
  `div(|x|⁻¹ A(x/|x|)) = 0` in the sense of distributions. -/
  datum_divergenceFree :
    IncompressibleFlow.DistributionallyDivergenceFree fun x ↦ ‖x‖⁻¹ • A x

/-- **What the paper uses of `v̄` beyond Assumption 1. Not printed.** Assumption 1 gives
`v̄ ∈ C^∞_σ(ℝ³ ∖ {0}) ∩ H²_loc` with `‖v̄‖_{L²} = 1` and no decay. Section 4.4 pairs the eigenvalue
equation with `v̄` and integrates by parts ((4.6), p. 29, and (4.49), p. 39, where
`h₀ = ½ x·∇v̄ - Δv̄ - (Ū·∇)v̄ + (∇Ū)ᵀv̄` has to lie in `L²`), the bounds (4.67) and (4.68) are
on `‖v̄‖_∞` and `‖∇v̄‖_∞`, and Theorem 2 asserts `ṽ = v̄ + v ∈ H¹` where Proposition 2 gives
`v ∈ H¹` only. So the proofs need `v̄ ∈ H¹`, `ξ·∇v̄ ∈ L²`, `Δv̄ ∈ L²`, and `v̄`, `∇v̄` bounded.

The derivatives are those of the function `v̄` away from the origin, where it is smooth. -/
structure ApproximateSolution.Supplement (vbar : ℝ^3 → ℝ^3) : Prop where
  /-- `v̄ ∈ H¹(ℝ³)`: `v̄` is, almost everywhere, the representative of an element of
  `H¹(ℝ³)³`. -/
  memH1 : ∃ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.representative w =ᵐ[volume] vbar
  /-- `ξ·∇v̄ ∈ L²`. -/
  memLp_drift : MemLp (fun ξ ↦ fderiv ℝ vbar ξ ξ) 2 volume
  /-- `Δv̄ ∈ L²`. -/
  memLp_laplacian : MemLp (PDE.laplacian vbar) 2 volume
  /-- `v̄` is bounded. -/
  bounded : ∃ C, ∀ ξ, ξ ≠ 0 → ‖vbar ξ‖ ≤ C
  /-- `∇v̄` is bounded. -/
  bounded_gradient : ∃ C, ∀ ξ, ξ ≠ 0 → ‖fderiv ℝ vbar ξ‖ ≤ C

/-- **Assumption 1 gives its profile clauses.** The clauses of Assumption 1 on `Ū` are those of
`ApproximateSolution.Profile`, with `H²_loc` weakened to `H¹_loc`. This is what Section 2.1 starts
from. -/
theorem ApproximateSolution.profile {Ubar : ℝ^3 → ℝ^3} {Pbar : ℝ^3 → ℝ} {vbar : ℝ^3 → ℝ^3}
    {qbar : ℝ^3 → ℝ} {lambdabar : ℝ} {EU Ev : ℝ^3 → ℝ^3} {epsU epsv : ℝ} {A : ℝ^3 → ℝ^3}
    (h : ApproximateSolution Ubar Pbar vbar qbar lambdabar EU Ev epsU epsv A) :
    ApproximateSolution.Profile Ubar A where
  contDiffOn := h.contDiffOn_Ubar
  locallyH1 i := (h.locallyH2_Ubar i).of_le one_le_two
  divergenceFree := h.divergenceFree_Ubar
  A_homogeneous := h.A_homogeneous
  A_contDiffAt := h.A_contDiffAt
  farField := h.farField

end NavierStokes.Nonuniqueness.Exact
