/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.FarFieldAsymptotics
public import NavierStokes.Nonuniqueness.Exact.Statement.UnstableProfile
public import NavierStokes.Nonuniqueness.UnstableCorrection
import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
import PDE.Spaces.Sobolev.Calculus.LocalLipschitz

/-!
# Theorem 2 of Hou, Wang and Yang

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 4:

> **Theorem 2.** There exists a weak solution `(Ũ, ṽ, λ̃)` to the system (1.12) with
> `Ũ ∈ H¹_loc`, `ṽ ∈ H¹` such that:
> 1. `Ũ` is smooth.
> 2. In the far field, `Ũ` satisfies the boundary condition
>    `Ũ(ξ) = (1/|ξ|) A(ξ/|ξ|) + O(|ξ|⁻²)`, `|ξ| → +∞`, (1.13)
>    for a suitable `A` with the divergence-free constraint (1.8).

and p. 5: Propositions 1 and 2 with the asymptotics of Assumption 1 "will imply the two
properties in Theorem 2 via a bootstrap of the regularity from the more precise prescription of
the far field; summarized also in Propositions 3 and 4."

## Motivation

Propositions 1 and 2 give an exact profile and an exact eigenpair as elements of `H¹`.
Propositions 3 and 4 make the profile smooth and give its far field. What is their sum, and is
it what Section 2.2 starts from?

## The idea

Theorem 2 is the four propositions together. The profile is `Ũ = Ū + U` with the `U` of
Proposition 1, in its smooth version `smoothProfile Ū U` (Proposition 3). The two weak
equations and the two divergence conditions hold for the class of `Ũ`, hence for its smooth
member. The eigenpair is `(λ̃, ṽ) = (λ̄ + λ, v̄ + v)` with the `(λ, v)` of Proposition 2, and
`λ̃ < 0` when the bound of Proposition 2 is below `-λ̄`. The far field is Proposition 4, with
the `A` of Assumption 1, and (1.8) for this `A` follows from the far field of `Ū`.

The same data, with the bounds of Proposition 3, fill the structure `UnstableProfile` that
Section 2.2 takes as its input.

## Main results

* `ProfileEigenpair` (scope: all tuples `(Ũ, ṽ, λ̃, A)`): the conclusion of Theorem 2, as printed.
* `ProfileEigenpair.of_weak` (all `Ū` with the profile clauses of Assumption 1, all divergence-free
  `U ∈ H¹` with `Ū + U` a weak profile, all weak eigenpairs `(μ, w)` with `μ > 0`): the
  conclusion for `(smoothProfile Ū U, w, -μ, A)`.
* `profileEigenpair_of_perturbations` (all data with the profile clauses of Assumption 1, the two
  weak residual equations, and the conclusions of Propositions 1 and 2 with
  `C (ε_v + ε_U) < -λ̄`): Theorem 2 as printed.
* `profileEigenpair_and_ne_zero` (the same, with `‖v̄‖ = 1`): the strengthened form, with
  `ṽ ≠ 0`.
* `exists_profileEigenpair_of_quantitative` (all `Ū` with the profile clauses of Assumption 1 and
  the quantitative Theorem 2 of the existing proof): the link between the two statements.
* `memLp_smoothProfile_sub_datum`, `unstableProfileOfWeak`, `unstableProfileOfPropositions`,
  `farFieldRate_unstableProfileOfWeak`: the input of Section 2.2 with the rate (1.13).

## Readings

`ṽ ≠ 0` is not printed in Theorem 2; without it the statement about `ṽ` and `λ̃` is satisfied
by `ṽ = 0`. It is the "Therefore" of Proposition 2 (p. 6), and it is part of the strengthened
form and of `UnstableProfile`.

"A suitable `A`" is read as: a function on `ℝ³` that is homogeneous of degree zero, so that
`A(ξ/|ξ|)` is `A ξ`, with (1.8) in the sense of distributions. The `A` of the theorems here is
also smooth away from the origin; that is a clause of Assumption 1 and a field of
`UnstableProfile`.

"Weak solution" is read with divergence-free test fields, the weak form of the whole proof
(`WeakProfileEquation`, `WeakEigenEquation`), with `μ = -λ̃`.

## Relations

Uses `contDiff_smoothProfile` and `isLittleO_isBigO_smoothProfile_sub` through `smoothProfile_spec`,
`smoothProfile_bounds` and `isBigO_smoothProfile_sub`; `EigenpairPerturbation.exists_unstable`; and
`distributionallyDivergenceFree_datum` for (1.8). `UnstableProfile.FarFieldRate` of the profile
built here is `farFieldRate_unstableProfileOfWeak`. The existing proof of this level has its own
quantitative statement `NavierStokes.Nonuniqueness.HasUnstableCorrection`, around a candidate and
without smoothness and rate; `exists_profileEigenpair_of_quantitative` derives the printed statement
from it.

## What stays open

That the hypotheses hold for the data of November 2026 is the work of the candidate and
certificate modules: `November.exists_profileEigenpair` (`Exact/Candidates/Nonuniqueness.lean`)
is the theorem for these data, with no hypothesis. For the profile of the existing proof they
hold too: `NavierStokes.Nonuniqueness.Exact.exists_profileEigenpair_level`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Asymptotics
open IncompressibleFlow (DistributionallyDivergenceFree)
open PDE.Analysis SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff Topology Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **The conclusion of Theorem 2 of Hou, Wang and Yang, as printed** (arXiv:2509.25116v3,
p. 4), for a triple `(Ũ, ṽ, λ̃)` with `ṽ ∈ H¹(ℝ³)³` and an angular datum `A`: the triple is a
weak solution of (1.12) with `Ũ ∈ H¹_loc`; `Ũ` is smooth; and `Ũ` has the far field (1.13)
with an `A` that satisfies (1.8). Theorem 2 says that such a tuple exists. -/
structure ProfileEigenpair (Ut : ℝ^3 → ℝ^3) (vt : H) (lam : ℝ) (A : ℝ^3 → ℝ^3) : Prop where
  /-- The first equation of (1.12), `-½ Ũ - ½ ξ·∇Ũ + Π(Ũ·∇Ũ) - ΔŨ = 0`, tested with
  divergence-free fields. -/
  profile_eq : WeakProfileEquation Ut
  /-- The second equation of (1.12), `-½ ṽ - ½ ξ·∇ṽ + Π(Ũ·∇ṽ + ṽ·∇Ũ) - Δṽ = λ̃ ṽ`, tested with
  divergence-free fields, with `μ = -λ̃`. -/
  eigen_eq : WeakEigenEquation Ut (-lam) vt
  /-- "`λ̃ < 0`". -/
  eigenvalue_neg : lam < 0
  /-- "`div Ũ = 0`", in the sense of distributions. -/
  divergenceFree_profile : DistributionallyDivergenceFree Ut
  /-- "`div ṽ = 0`". -/
  divergenceFree_eigenfunction : Stationary.divergenceCLM vt = 0
  /-- "`Ũ ∈ H¹_loc`", componentwise. -/
  locallyH1 : ∀ i : Fin 3, IsLocallyWkpOn 1 2 univ fun ξ ↦ Ut ξ i
  /-- Clause 1: "`Ũ` is smooth." -/
  smooth : ContDiff ℝ ∞ Ut
  /-- `A` is a function of the direction `ξ/|ξ|`: homogeneous of degree zero. -/
  A_homogeneous : ∀ x (c : ℝ), 0 < c → A (c • x) = A x
  /-- "the divergence-free constraint (1.8)": `div(|x|⁻¹ A(x/|x|)) = 0` in distributions. -/
  datum_divergenceFree : DistributionallyDivergenceFree fun x ↦ ‖x‖⁻¹ • A x
  /-- Clause 2, (1.13): `Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻²)` as `|ξ| → ∞`. -/
  isBigO_sub_datum : (fun ξ ↦ Ut ξ - ‖ξ‖⁻¹ • A ξ) =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2

variable {Ubar A EU Ev : ℝ^3 → ℝ^3} {U vbar v : H} {epsU epsv C C₂ lambdabar lam : ℝ}

/-- **Theorem 2 from a weak profile and a weak eigenpair.** If `Ū` has the profile clauses of
Assumption 1, `U ∈ H¹` is divergence-free, `Ū + U` is a weak solution of the profile equation,
and `(μ, w)` is a weak eigenpair of the linearization at `Ū + U` with `μ > 0` and `div w = 0`,
then `(smoothProfile Ū U, w, -μ)` with the datum `A` has the conclusion of Theorem 2. Smoothness
is Proposition 3, the far field is Proposition 4, and the equations pass from the class of
`Ū + U` to its smooth member. -/
theorem ProfileEigenpair.of_weak (hP : ApproximateSolution.Profile Ubar A)
    (hUdiv : Stationary.divergenceCLM U = 0)
    (hweak : WeakProfileEquation (Ubar + Stationary.representative U)) {w : H} {μ : ℝ}
    (hμ : 0 < μ) (hw : Stationary.divergenceCLM w = 0)
    (heig : WeakEigenEquation (Ubar + Stationary.representative U) μ w) :
    ProfileEigenpair (smoothProfile Ubar U) w (-μ) A where
  profile_eq := hweak.congr_ae (smoothProfile_ae_eq Ubar U).symm
  eigen_eq := by
    rw [neg_neg]
    exact heig.congr_ae (smoothProfile_ae_eq Ubar U).symm
  eigenvalue_neg := neg_lt_zero.mpr hμ
  divergenceFree_profile :=
    (hP.divergenceFree.add
      (Stationary.distributionallyDivergenceFree_representative hUdiv)).congr_ae
      (smoothProfile_ae_eq Ubar U).symm
  divergenceFree_eigenfunction := hw
  locallyH1 := fun i ↦ isLocallyWkpOn_of_locallyLipschitz
    ((EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.locallyLipschitz.comp
      ((smoothProfile_spec hP hUdiv hweak).1.of_le (by simp)).locallyLipschitz)
  smooth := (smoothProfile_spec hP hUdiv hweak).1
  A_homogeneous := hP.A_homogeneous
  datum_divergenceFree := distributionallyDivergenceFree_datum hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField
  isBigO_sub_datum := isBigO_smoothProfile_sub hP hUdiv hweak

/-- **Theorem 2 of Hou, Wang and Yang, from Propositions 1 and 2** (arXiv:2509.25116v3, pp. 4
and 5). Let `Ū` have the profile clauses of Assumption 1 with the datum `A`, let `Ū` and `v̄`
satisfy their equations weakly with the residuals `E_U` and `E_v`, let `U` have the conclusion
of Proposition 1 and `(λ, v)` the conclusion of Proposition 2, with `div v̄ = 0` and the bound
`C (ε_v + ε_U)` of Proposition 2 below `-λ̄`. Then `(Ũ, ṽ, λ̃) = (smoothProfile Ū U, v̄ + v,
λ̄ + λ)` is a weak solution of (1.12) with `Ũ ∈ H¹_loc` and `ṽ ∈ H¹`, `Ũ` is smooth, and `Ũ`
has the far field (1.13) with the datum `A`, which satisfies (1.8).

This is "They will imply the two properties in Theorem 2" (p. 5): smoothness is
Proposition 3 and the far field is Proposition 4. -/
theorem profileEigenpair_of_perturbations (hP : ApproximateSolution.Profile Ubar A)
    (hres : WeakProfileResidual Ubar EU) (h1 : ProfilePerturbation Ubar EU epsU C U)
    (h2 : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C₂ lam v)
    (hresv : WeakEigenResidual Ubar lambdabar vbar Ev)
    (hdivv : Stationary.divergenceCLM vbar = 0) (hsmall : C₂ * (epsv + epsU) < -lambdabar) :
    ProfileEigenpair (smoothProfile Ubar U) (vbar + v) (lambdabar + lam) A := by
  have h := ProfileEigenpair.of_weak hP h1.divergenceFree (h1.weakProfileEquation hres)
    (μ := -(lambdabar + lam)) (by linarith [h2.eigenvalue_neg hsmall])
    (h2.divergenceFree_eigenfunction hdivv) (h2.weakEigenEquation hresv)
  rwa [neg_neg] at h

/-- **Theorem 2, strengthened: the eigenfunction is not zero.** Under the hypotheses of
`profileEigenpair_of_perturbations` and `‖v̄‖_{L²} = 1`, the tuple has the conclusion of Theorem 2
and `ṽ = v̄ + v ≠ 0`. The printed statement does not say `ṽ ≠ 0`; the paper says it in
Proposition 2 (p. 6): "Therefore, `ṽ` is nontrivial". -/
theorem profileEigenpair_and_ne_zero (hP : ApproximateSolution.Profile Ubar A)
    (hres : WeakProfileResidual Ubar EU) (h1 : ProfilePerturbation Ubar EU epsU C U)
    (h2 : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C₂ lam v)
    (hresv : WeakEigenResidual Ubar lambdabar vbar Ev)
    (hdivv : Stationary.divergenceCLM vbar = 0) (hnorm : ‖Stationary.massCLM vbar‖ = 1)
    (hsmall : C₂ * (epsv + epsU) < -lambdabar) :
    ProfileEigenpair (smoothProfile Ubar U) (vbar + v) (lambdabar + lam) A ∧ vbar + v ≠ 0 :=
  ⟨profileEigenpair_of_perturbations hP hres h1 h2 hresv hdivv hsmall, h2.ne_zero hnorm⟩

/-- **The quantitative Theorem 2 of the existing proof gives the printed one.** If `Ū` has the
profile clauses of Assumption 1 and
`NavierStokes.Nonuniqueness.HasUnstableCorrection Ū r₀ r₁ s₀ s₁ s₂` holds, that is, there is a
correction `U = w₁ + w₂` with `Ū + U` a weak profile and an unstable eigenpair, then
`smoothProfile Ū U` with that eigenpair has the conclusion of Theorem 2 as printed, with `ṽ ≠ 0`.
The existing statement has neither smoothness nor a far-field rate; they come from Propositions 3
and 4. -/
theorem exists_profileEigenpair_of_quantitative {r₀ r₁ s₀ s₁ s₂ : ℝ}
    (hP : ApproximateSolution.Profile Ubar A)
    (h : Nonuniqueness.HasUnstableCorrection Ubar r₀ r₁ s₀ s₁ s₂) :
    ∃ (U vt : H) (lam : ℝ), ProfileEigenpair (smoothProfile Ubar U) vt lam A ∧ vt ≠ 0 := by
  obtain ⟨w₁, w₂, hw₁, hw₂, -, -, -, -, -, -, hprof, -, -, μ, hμ, v, hv, hdv, -, heig⟩ := h
  have hUdiv : Stationary.divergenceCLM (w₁ + w₂) = 0 := by
    rw [map_add, hw₁, hw₂, add_zero]
  exact ⟨w₁ + w₂, v, -μ, ProfileEigenpair.of_weak hP hUdiv hprof hμ hdv heig, hv⟩

/-! ### The input of Section 2.2 -/

section Profile

variable (hP : ApproximateSolution.Profile Ubar A) (hUdiv : Stationary.divergenceCLM U = 0)
  (hweak : WeakProfileEquation (Ubar + Stationary.representative U))
include hP hUdiv hweak

/-- "`V = Ũ - e^Δ u_in ∈ H¹`" (p. 19), its `L²` part in the form of `UnstableProfile`: the exact
profile minus its far field `|ξ|⁻¹ A(ξ/|ξ|)`, cut off near the origin, is square integrable.
The near field is in `L²`, and `U_far` minus the cut-off far field is smooth and `O(|ξ|⁻³)`. -/
theorem memLp_smoothProfile_sub_datum :
    MemLp (fun ξ ↦ smoothProfile Ubar U ξ - (1 - unitCutoff ξ) • (‖ξ‖⁻¹ • A ξ)) 2 volume := by
  have hlead : ContDiffOn ℝ ∞ (fun ξ : ℝ^3 ↦ ‖ξ‖⁻¹ • A ξ) {0}ᶜ := fun x hx ↦
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
      (hP.A_contDiffAt x hx)).contDiffWithinAt
  have hg : ContDiff ℝ ∞ (fun ξ ↦ farField Ubar ξ - farCutoff ξ • (‖ξ‖⁻¹ • A ξ)) :=
    (contDiff_farField hP.contDiffOn).sub (contDiff_farCutoff_smul hlead)
  have hdec : HasSymbolDecay (-3) (fun ξ ↦ farField Ubar ξ - farCutoff ξ • (‖ξ‖⁻¹ • A ξ)) :=
    (hasSymbolDecay_farField_sub hP.contDiffOn hP.divergenceFree hP.farField).of_eqOn_far
      (R := 2) hg.contDiffOn fun x hx ↦ by rw [farCutoff_of_two_le_norm hx.le, one_smul]
  have h2 : MemLp (fun ξ ↦ farField Ubar ξ - farCutoff ξ • (‖ξ‖⁻¹ • A ξ)) 2 volume :=
    hdec.memLp hg (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      push_cast
      norm_num)
  have hu : MemLp (nearField Ubar U) 2 volume := by
    have h := ((smoothProfile_spec hP hUdiv hweak).2.1 0).norm
    simp only [norm_iteratedFDeriv_zero] at h
    exact (memLp_norm_iff
      (contDiff_nearField hP hUdiv hweak).continuous.aestronglyMeasurable).mp h
  have e : (fun ξ ↦ smoothProfile Ubar U ξ - (1 - unitCutoff ξ) • (‖ξ‖⁻¹ • A ξ)) =
      fun ξ ↦ nearField Ubar U ξ + (farField Ubar ξ - farCutoff ξ • (‖ξ‖⁻¹ • A ξ)) :=
    funext fun ξ ↦ by
      rw [nearField, Pi.sub_apply, farCutoff]
      abel
  rw [e]
  exact hu.add h2

/-- **The profile that Section 2.2 starts from, from a weak profile and an unstable
eigenpair.** If `Ū` has the profile clauses of Assumption 1, `U ∈ H¹` is divergence-free,
`Ū + U` is a weak solution of the profile equation, and the linearization at `Ū + U` has a weak
eigenvalue `μ > 0` with a nonzero divergence-free eigenfunction in `H¹`, then
`smoothProfile Ū U`, its Riesz pressure and the datum `A` form an `UnstableProfile`. Every
field is a statement of Proposition 3 or its consequences, (1.8), or the eigenpair. -/
def unstableProfileOfWeak
    (hun : ∃ μ : ℝ, 0 < μ ∧ ∃ w : H, w ≠ 0 ∧ Stationary.divergenceCLM w = 0 ∧
      WeakEigenEquation (Ubar + Stationary.representative U) μ w) : UnstableProfile where
  U := smoothProfile Ubar U
  P := rieszPressure (smoothProfile Ubar U)
  contDiff_U := (smoothProfile_spec hP hUdiv hweak).1
  contDiff_P := (smoothProfile_spec hP hUdiv hweak).2.2.1
  divergence_eq_zero := (smoothProfile_spec hP hUdiv hweak).2.2.2.2
  profile_eq := (smoothProfile_spec hP hUdiv hweak).2.2.2.1
  bounded_derivatives := (smoothProfile_bounds hP hUdiv hweak).2.1
  derivatives_tendsto_zero := (smoothProfile_bounds hP hUdiv hweak).2.2.2
  derivatives_memLp_four := (smoothProfile_bounds hP hUdiv hweak).2.2.1
  derivatives_memLp_two := (smoothProfile_bounds hP hUdiv hweak).1
  pressure_memLp_two := memLp_two_rieszPressure _
  pressure_gradient_memLp_two := memLp_fderiv_rieszPressure_smoothProfile hP hUdiv hweak
  A := A
  A_homogeneous := hP.A_homogeneous
  A_contDiffAt := hP.A_contDiffAt
  datum_divergenceFree := distributionallyDivergenceFree_datum hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField
  nearField_memLp := memLp_smoothProfile_sub_datum hP hUdiv hweak
  unstable := by
    obtain ⟨μ, hμ, w, hw, hdw, he⟩ := hun
    exact ⟨μ, hμ, w, hw, hdw, he.congr_ae (smoothProfile_ae_eq Ubar U).symm⟩

/-- **The far-field rate (1.13)** for the profile `unstableProfileOfWeak`: this is
Proposition 4. Section 2.2 cites it for `V ∈ L^q` (p. 19). -/
theorem farFieldRate_unstableProfileOfWeak
    (hun : ∃ μ : ℝ, 0 < μ ∧ ∃ w : H, w ≠ 0 ∧ Stationary.divergenceCLM w = 0 ∧
      WeakEigenEquation (Ubar + Stationary.representative U) μ w) :
    (unstableProfileOfWeak hP hUdiv hweak hun).FarFieldRate :=
  isBigO_smoothProfile_sub hP hUdiv hweak

end Profile

/-- **The profile that Section 2.2 starts from, from Propositions 1 and 2.** Under the
hypotheses of `profileEigenpair_and_ne_zero`, the smooth exact profile, its Riesz pressure
and the datum `A` form an `UnstableProfile`: "Let `ũ` be the self-similar solution
corresponding to the profile `Ũ` in Theorem 2" (p. 16). -/
def unstableProfileOfPropositions (hP : ApproximateSolution.Profile Ubar A)
    (hres : WeakProfileResidual Ubar EU) (h1 : ProfilePerturbation Ubar EU epsU C U)
    (h2 : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C₂ lam v)
    (hresv : WeakEigenResidual Ubar lambdabar vbar Ev)
    (hdivv : Stationary.divergenceCLM vbar = 0) (hnorm : ‖Stationary.massCLM vbar‖ = 1)
    (hsmall : C₂ * (epsv + epsU) < -lambdabar) : UnstableProfile :=
  unstableProfileOfWeak hP h1.divergenceFree (h1.weakProfileEquation hres)
    (h2.exists_unstable hresv hdivv hnorm hsmall)

end NavierStokes.Nonuniqueness.Exact
