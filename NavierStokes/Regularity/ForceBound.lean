/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Energy.SpatialCauchySchwarz
import NavierStokes.Regularity.Enstrophy
import NavierStokes.Relax.Work
import PDE.Analysis.Integration.DerivativeEnergy
import Questions.NavierStokes

/-!
# Necessary force bounds for every flow of Theorem 1.1

## Motivation

How large must the force of a flow from rest be for the flow to blow up at time one? This is a
part of question `force` (Hou's second question; thought experiment `force-size`). Every flow
`(u, p, f, K)` with the properties of Theorem 1.1 at a viscosity `ν > 0`
(`NavierStokesR3.ProblemStatement.CandidateProperties`: smooth on `[0, 1) × ℝ³`, with all velocity
and pressure slices supported in one compact spatial set, from rest, with a smooth compactly
supported force, and with unbounded speed as `t → 1`) has a force that is not small: with
`F₁ = ∫₀¹ ‖f(t)‖₂ dt` and `F₂² = ∫₀¹ ‖f(t)‖₂² dt`,

`F₁ F₂ > ν^(5/2) / 6`, and hence `F₂² > ν^(5/2) / 6`.

The bounds hold for every admissible force of the velocity, in every pressure gauge. They are
statements about every such flow, the constructed one included, and use none of the structure of
the construction. The module also answers a part of question `zoom` (Hou's fifth question;
thought experiment `zoom`): the Dirichlet energy `Y = ∑ᵢ ∫ ‖∂ᵢu‖²` of every such flow tends to
infinity as `t ↑ 1`, with a lower bound for its growth.

## The idea

The argument uses classical a priori estimates: Leray's argument for the Dirichlet energy of the
unforced equations, here with a force and with integer-order tools only. A flow from rest has
only the energy that the force gave it, so the force bounds the energy and the time integral of
the Dirichlet energy. The Dirichlet energy can grow fast only while it is large, and it cannot
be large for long, because its time integral is bounded. So a small force keeps the Dirichlet
energy bounded, and then the speed stays bounded. A flow that blows up cannot have such a force.

In detail: the estimates are stated for smooth flows from rest on `[0, 1)` (`RestFlow`: the
properties of Theorem 1.1 without the support of the pressure, the support of the force in
positive time, the energy bound and the blowup). The energy bound from rest is
`‖u‖₂² + 2ν ∫ Y ≤ F₁²` for the Dirichlet energy `Y = ∑ᵢ ∫ ‖∂ᵢu‖²` (`dissipation u`, a name of the
older library; `Y` is the squared `L²` norm of the gradient and carries no factor `ν`). The
inequality
`Y' + ν ∫ ‖Δu‖² ≤ κ ν⁻⁷ ‖u‖₂² Y⁴ + (2/ν) ‖f‖₂²`, `κ = 7⁷/(2⁹ 3³)`
(`exists_deriv_dissipation_le`), and a bootstrap give
`Y ≤ 4 F₂² / ν` when `823543 (F₁ F₂)⁴ < 864 ν¹⁰` (`RestFlow.dissipation_le_of_small`). A bound for
`Y` bounds `∫ ‖Δu‖²` by the second inequality and Gronwall's inequality, and then the speed by
Ladyzhenskaya's and Morrey's inequalities (`RestFlow.norm_le_of_dissipation_le`). So a flow from
rest with such a force has bounded speed before time one (`RestFlow.norm_le_of_small`), and a
flow of Theorem 1.1, whose speed is unbounded, has a force above the bound. In Lean the last
step has two parts: the Dirichlet energy of a flow of Theorem 1.1 is unbounded
(`candidate_dissipation_unbounded`), so the premise of `RestFlow.dissipation_le_of_small` fails
(`candidate_force_product_ge`). The same bootstrap started at a time `t₀ < 1` gives the lower
bound for the growth of `Y`.

Leray's own inequality is cubic in `Y`. The one used here is quartic and carries the energy, and
it and its constants are those of this proof.

## Main results

In this list `F₁ = ∫₀¹ ‖f(t)‖₂ dt` and `F₂² = ∫₀¹ ‖f(t)‖₂² dt` (norms in `L²(ℝ³)`; only the times
`0 ≤ t ≤ 1` enter), and `Y(t) = ∑ᵢ ∫ ‖∂ᵢu(t)‖²`. "Flow of Theorem 1.1" means a flow `(u, p, f, K)`
with the properties of Theorem 1.1 at the viscosity `ν`, and "flow from rest" means `RestFlow`.

* **definition** `NavierStokesR3.Regularity.forceL2Sq`: `∫₀¹ ‖f(t)‖₂² dt`.
* **definition** `NavierStokesR3.Regularity.RestFlow`: a smooth flow from rest on `[0, 1)` with
  all velocity slices supported in one compact set and a force that is smooth with compact
  support on space-time. `RestFlow.of_candidate`: every flow of Theorem 1.1 is one;
  `RestFlow.zero`: the fluid at rest is one.
* **all** `NavierStokesR3.Regularity.candidate_force_product_ge`: for every flow of Theorem 1.1
  at `ν > 0`, `864 ν¹⁰ ≤ 823543 (F₁ F₂)⁴`.
* **all** `NavierStokesR3.Regularity.candidate_force_product_gt`: for every flow of Theorem 1.1
  at `ν > 0`, `ν⁵ < 36 F₁² F₂²`, that is `‖f‖_{L¹(0,1;L²)} ‖f‖_{L²(0,1;L²)} > ν^(5/2) / 6`.
* **all** `NavierStokesR3.Regularity.candidate_forceL2Sq_gt`: for every flow of Theorem 1.1 at
  `ν > 0`, `ν⁵ < 36 (F₂²)²`, that is `‖f‖_{L²(0,1;L²)} > ν^(5/4) / √6`.
* **all** `NavierStokesR3.Regularity.candidate_force_product_gt_gauge`: for every flow of
  Theorem 1.1 at `ν > 0` and every smooth `ψ` with compact support in positive time, the strict
  product bound `ν⁵ < 36 F₁² F₂²` holds for `f - ∇ψ` in place of `f`, with both integrals taken
  for `f - ∇ψ`. The product itself is not gauge invariant.
* **all** `NavierStokesR3.Regularity.candidate_dissipation_unbounded`: for every flow of
  Theorem 1.1 at `ν > 0` and every `M` there is a time `0 ≤ t < 1` with `Y(t) > M`.
* **all** `NavierStokesR3.Regularity.candidate_dissipation_rate`: for every flow of Theorem 1.1
  at `ν > 0` and every `0 ≤ t < 1`, `864 ν⁷ ≤ 823543 F₁² (1 - t) (Y(t) + (2/ν) ∫ₜ¹ ‖f‖₂²)³`. A lower
  bound of Leray type for the force-corrected Dirichlet energy, with the exponent `1/3`; Leray's
  bound for the unforced equations has `1/2`.
* **all** `NavierStokesR3.Regularity.candidate_dissipation_tendsto`: for every flow of
  Theorem 1.1 at `ν > 0`, `Y(t) → +∞` as `t ↑ 1`.
* **all** `NavierStokesR3.Regularity.RestFlow.energy_dissipation_le`: the energy bound from
  rest. For every flow from rest at `ν ≥ 0` and `0 ≤ t < 1`:
  `‖u(t)‖₂² + 2ν ∫₀ᵗ Y ≤ (∫₀ᵗ ‖f‖₂)²`.
* **all** `NavierStokesR3.Regularity.RestFlow.dissipation_le_of_small`: for every flow from rest
  at `ν > 0`, if `823543 (F₁ F₂)⁴ < 864 ν¹⁰` then `Y(t) ≤ 4 F₂² / ν` for `0 ≤ t < 1`.
* **all** `NavierStokesR3.Regularity.exists_norm_le_of_dissipation_le`: for `ν > 0` and all reals
  `F`, `M`, `G`, `D` there is one constant `C` such that every flow from rest at viscosity `ν`
  with `F₁² ≤ F`, `F₂² ≤ G`, `∫₀¹ ∑ᵢ ∫ ‖∂ᵢf‖² ≤ D` and `Y ≤ M` on `[0, 1)` has speed at most `C` on
  `[0, 1) × ℝ³`. An a priori bound: no blowup is assumed and no solution is constructed.
* **all** `NavierStokesR3.Regularity.exists_norm_le_of_small`: for `ν > 0` and reals `F`, `G`,
  `D` with `823543 (F G)² < 864 ν¹⁰` there is one constant `C` such that every flow from rest at
  viscosity `ν` with `F₁² ≤ F`, `F₂² ≤ G` and `∫₀¹ ∑ᵢ ∫ ‖∂ᵢf‖² ≤ D` has speed at most `C` on
  `[0, 1) × ℝ³`. The fluid at rest is the only instance exhibited here with the smallness
  premise; a nonzero one exists on paper.
* **all** `NavierStokesR3.Regularity.RestFlow.norm_le_of_dissipation_le`: for every flow from
  rest at `ν > 0`, if `Y` is bounded on `[0, 1)` then the speed is bounded on `[0, 1) × ℝ³`.
* **all** `NavierStokesR3.Regularity.RestFlow.norm_le_of_small`: for every flow from rest at
  `ν > 0`, if `823543 (F₁ F₂)⁴ < 864 ν¹⁰` then the speed is bounded on `[0, 1) × ℝ³`.

## Relations

* `candidate_force_product_gt` is a corollary of `candidate_force_product_ge`, with a weaker
  constant (`6⁴ > 823543/864`). `candidate_forceL2Sq_gt` is a corollary of
  `candidate_force_product_gt` and of the Cauchy–Schwarz inequality in time, `F₁² ≤ F₂²`
  (`cumulativeForceNorm_sq_le_forceL2Sq`). `candidate_force_product_gt_gauge` is
  `candidate_force_product_gt` for the flow with the pressure `p - ψ`
  (`NavierStokesR3.ProblemStatement.CandidateProperties.gauge` of `NavierStokes.Relax.Work`).
* `candidate_force_product_ge` follows from `RestFlow.dissipation_le_of_small` and
  `candidate_dissipation_unbounded`. `candidate_dissipation_unbounded` follows from
  `RestFlow.norm_le_of_dissipation_le`, which is a corollary of
  `exists_norm_le_of_dissipation_le`.
* `candidate_dissipation_tendsto` is a corollary of `candidate_dissipation_rate`, which uses
  `candidate_dissipation_unbounded`.
* `exists_norm_le_of_small` is a consequence of `exists_norm_le_of_dissipation_le` and
  `RestFlow.dissipation_le_of_small`. `RestFlow.norm_le_of_small` is a corollary of
  `exists_norm_le_of_small`.
* `RestFlow.energy_dissipation_le` generalizes
  `NavierStokesR3.CompactEnergy.candidate_energy_dissipation_le` of the older library (flows of
  Theorem 1.1, `ν > 0`) to every smooth flow from rest and `ν ≥ 0`. The older theorem has its
  own proof; `NavierStokes.Regularity.Relations` derives its statement from the general one.
* Uses `exists_deriv_dissipation_le` and `exists_deriv_palinstrophy_le` of
  `NavierStokes.Regularity.Enstrophy`, the bootstrap, Gronwall's inequality and the integration
  lemma of `NavierStokes.Regularity.Scalar`, `exists_norm_le_of_energies_le` of
  `NavierStokes.Regularity.Ladyzhenskaya`, and the energy balance
  `NavierStokesR3.CompactEnergy.hasDerivAt_energy_balance_viscosity` of the older library.
* The product `F₁² F₂²` is invariant under the parabolic scaling `f ↦ l³ f(l² t, l x)` of forces
  when the integration interval is rescaled with the lifetime (`force_product_dilate` of
  `NavierStokes.Regularity.Lifetime`); in that sense it is a critical quantity. The theorems here
  fix the lifetime at one; `NavierStokes.Regularity.Lifetime` has the force bounds at every
  singular time.
* `NavierStokes.Regularity.Relations` reads `RestFlow.norm_le_of_small` backwards on the class
  `RestFlow` (`RestFlow.force_product_ge_of_speedUnbounded`) and derives the statement of
  `candidate_force_product_ge` from it. `NavierStokes.Experiments.Dependence` compares the class
  `RestFlow` with its own classes of flows. `NavierStokes.Experiments.InfimumBound` derives from
  the bounds of `NavierStokes.Regularity.Lifetime` that the infimum of the norm of `L²_t L²_x` of
  the force over the flows with blowup is positive.

## What stays open

* The bounds are lower bounds that a blowup force must satisfy, not a threshold in the sense of
  an infimum. The value of the infimum of the norm of `L²_t L²_x` of the force over the class is
  not determined.
* The product is related to a critical norm of the force by `‖f‖²_{L^(4/3) L²} ≤ F₁ F₂` (Hölder's
  inequality in time, on paper). A lower bound for the product gives none for that norm, and no
  comparison with the constants of published small-force theorems is established here.
* The numerical coefficients in the force and Dirichlet-energy inequalities are explicit and not
  optimal. The uniform speed estimates use an existential constant.
* No existence theorem is used or proved, and no extension of a flow beyond time one is asserted.
* The rate is for `Y(t) + (2/ν) ∫ₜ¹ ‖f‖₂²`, with the exponent `1/3`. No rate for `Y` alone is
  proved, and Leray's rate with the exponent `1/2` is not proved.
* The statements on the Dirichlet energy are at singular time one only.
* A nonzero flow from rest that satisfies the smallness premise is not exhibited in Lean.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934),
  193–248.
* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1 and Lemma 10.4.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.Regularity

open ProblemStatement CompactEnergy H3Compact Reduction
open NavierStokes.ProblemStatement (spatialDivergence)
open NavierStokes.PeriodicUniqueness (slab)

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}

/-- The totalized integral `∫₀¹ ‖f(t)‖₂² dt` (`∫₀¹ l2Sq f t dt`). For a continuous compactly
supported force it is the square of the `L²` norm on `[0, 1] × ℝ³`. -/
def forceL2Sq (f : VelocityField) : ℝ := ∫ t in (0 : ℝ)..1, l2Sq f t

/-- The squared spatial `L²` norm of a continuous compactly supported field is continuous in
time. -/
theorem l2Sq_continuous {f : VelocityField} (hf : Continuous f) (hcf : HasCompactSupport f) :
    Continuous (l2Sq f) := by
  have h : l2Sq f = fun t ↦ l2Norm f t ^ 2 := by
    funext t
    exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  rw [h]
  exact (l2Norm_continuous hf hcf).pow 2

/-- `l2Sq f t ≥ 0`. -/
theorem l2Sq_nonneg (f : VelocityField) (t : ℝ) : 0 ≤ l2Sq f t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `∫₀¹ ‖f(t)‖₂² dt ≥ 0`. -/
theorem forceL2Sq_nonneg (f : VelocityField) : 0 ≤ forceL2Sq f :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ l2Sq_nonneg f t

/-- For a continuous field with compact support on space-time and `0 ≤ t ≤ 1`,
`∫₀ᵗ ‖f‖₂² ≤ forceL2Sq f`. -/
theorem integral_l2Sq_le_forceL2Sq {f : VelocityField} (hf : Continuous f)
    (hcf : HasCompactSupport f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, l2Sq f s ≤ forceL2Sq f :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun s ↦ l2Sq_nonneg f s)
    ((l2Sq_continuous hf hcf).intervalIntegrable 0 1)

/-- For a continuous field with compact support on space-time, `t ↦ ∫₀ᵗ ‖f‖₂` is monotone on
`[0, ∞)`. -/
theorem cumulativeForceNorm_mono {f : VelocityField} (hf : Continuous f)
    (hcf : HasCompactSupport f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cumulativeForceNorm f s ≤ cumulativeForceNorm f t :=
  intervalIntegral.integral_mono_interval le_rfl hs hst
    (Eventually.of_forall fun r ↦ l2Norm_nonneg f r)
    ((l2Norm_continuous hf hcf).intervalIntegrable 0 t)

/-- `∫₀ᵗ ‖f‖₂ ≥ 0` for `t ≥ 0`. -/
theorem cumulativeForceNorm_nonneg (f : VelocityField) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cumulativeForceNorm f t :=
  intervalIntegral.integral_nonneg ht fun s _ ↦ l2Norm_nonneg f s

/-- **A smooth flow from rest on `[0, 1)`.** The velocity and the pressure are smooth on
`[0, 1) × ℝ³`, the velocity slices are supported in one compact set `K`, the velocity vanishes at
time zero, is divergence free and solves the Navier–Stokes equations at viscosity `ν` for
`0 < t < 1` with a force that is smooth with compact support on space-time. These are the
properties of Theorem 1.1 without the support of the pressure, the support of the force in
positive time, the energy bound and the blowup. Nothing is asked of the velocity and the pressure
at time one; the force is smooth with compact support on all of space-time. -/
structure RestFlow (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    (K : Set ℝ^3) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  support_compact : IsCompact K
  velocity_support : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K
  force_smooth : ContDiff ℝ ∞ f
  force_support : HasCompactSupport f
  zero_initial_velocity : ∀ x : ℝ^3, u (0, x) = 0
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ^3, navierStokesResidual ν u p t x = f (t, x)

/-- Every flow with the properties of Theorem 1.1 is a smooth flow from rest on `[0, 1)`, at
every real viscosity `ν`.

Why it matters: every statement for smooth flows from rest applies to the flows of Theorem 1.1.
Proof idea: the clauses of `RestFlow` are clauses of Theorem 1.1. -/
theorem RestFlow.of_candidate (hc : CandidateProperties ν u p f K) : RestFlow ν u p f K where
  velocity_smooth := hc.velocity_smooth
  pressure_smooth := hc.pressure_smooth
  support_compact := hc.support_compact
  velocity_support := hc.velocity_support
  force_smooth := hc.force_smooth
  force_support := hc.force_support.1
  zero_initial_velocity := hc.zero_initial_velocity
  divergence_free := hc.divergence_free
  navier_stokes := hc.navier_stokes

/-- The fluid at rest without force is a smooth flow from rest, at every viscosity.

Why it matters: the class `RestFlow` is not empty. For `ν > 0` the fluid at rest also satisfies
the smallness premise of `RestFlow.norm_le_of_small`, because its force integrals are zero; it
is the only such instance exhibited here.
Proof idea: every clause holds for the zero fields. -/
theorem RestFlow.zero (ν : ℝ) : RestFlow ν (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∅ where
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  support_compact := isCompact_empty
  velocity_support := fun t _ ↦ by simp [tsupport]
  force_smooth := contDiff_const
  force_support := HasCompactSupport.zero
  zero_initial_velocity := fun _ ↦ rfl
  divergence_free := fun t _ x ↦ by
    simp [NavierStokes.ProblemStatement.spatialDivergence,
      NavierStokes.ProblemStatement.spatialDerivative]
  navier_stokes := fun t _ x ↦ by
    simp [navierStokesResidual, NavierStokes.ProblemStatement.temporalDerivative,
      NavierStokes.ProblemStatement.advection, NavierStokes.ProblemStatement.spatialLaplacian,
      NavierStokes.ProblemStatement.spatialDerivative,
      NavierStokes.ProblemStatement.pressureGradient]

/-- A smooth flow from rest on `[0, 1)`, restricted to a slab `[0, T] × ℝ³` with `T < 1`, is smooth
with velocity slices supported in `K`. -/
theorem RestFlow.restrict (hr : RestFlow ν u p f K) {T : ℝ} (hT : T < 1) :
    ContDiffOn ℝ ∞ u (slab 0 T) ∧ ContDiffOn ℝ ∞ p (slab 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x ↦ u (t, x)) ⊆ K := by
  have hsub : slab 0 T ⊆ preSingularDomain := fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩
  exact ⟨hr.velocity_smooth.mono hsub, hr.pressure_smooth.mono hsub,
    fun t ht ↦ hr.velocity_support t ⟨ht.1, ht.2.trans_lt hT⟩⟩

/-- **The energy bound from rest.** For a smooth flow from rest on `[0, 1)` at a viscosity
`ν ≥ 0` and `0 ≤ t < 1`: `‖u(t)‖₂² + 2ν ∫₀ᵗ ∑ᵢ ‖∂ᵢu‖₂² ≤ (∫₀ᵗ ‖f‖₂)²`. For flows with the
properties of Theorem 1.1 and `ν > 0` this is `CompactEnergy.candidate_energy_dissipation_le`,
which has its own proof in `NavierStokes.R3.Energy.IntegratedDissipation`.

Why it matters: it bounds the energy and the time integral of the Dirichlet energy by the force
alone. These two bounds are the input of the bootstrap for the Dirichlet energy.
Proof idea: the energy balance and the Cauchy–Schwarz inequality give
`(‖u‖₂²)' ≤ 2 ‖u‖₂ ‖f‖₂`, hence `‖u(t)‖₂ ≤ ∫₀ᵗ ‖f‖₂`. Inserting this in the balance and
integrating gives the bound with the dissipation. -/
@[answers force : all]
theorem RestFlow.energy_dissipation_le (hν : 0 ≤ ν) (hr : RestFlow ν u p f K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    l2Sq u t + 2 * ν * (∫ s in (0 : ℝ)..t, dissipation u s) ≤ cumulativeForceNorm f t ^ 2 := by
  obtain ⟨hu, hp, hsupp⟩ := hr.restrict ht.2
  have hfc := hr.force_smooth.continuous
  have hfcs := hr.force_support
  have hq := l2Norm_continuous hfc hfcs
  have hF := cumulativeForceNorm_continuous hfc hfcs
  have hEc : ContinuousOn (l2Sq u) (Icc 0 t) := l2Sq_continuousOn hr.support_compact hu hsupp
  have hE0 : l2Sq u 0 = 0 := by simp [l2Sq, hr.zero_initial_velocity]
  -- the energy balance, and the Cauchy–Schwarz bound for the work of the force
  have hderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      HasDerivAt (l2Sq u)
        (-2 * ν * dissipation u s + 2 * ∫ x, ⟪u (s, x), f (s, x)⟫_ℝ) s :=
    hasDerivAt_energy_balance_viscosity hr.support_compact hu hp
      (hfc.comp (continuous_const.prodMk continuous_id)) hsupp hs
      (hr.divergence_free s ⟨hs.1.le, hs.2.trans ht.2⟩)
      (hr.navier_stokes s ⟨hs.1, hs.2.trans ht.2⟩)
  have hwork (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      (∫ x, ⟪u (s, x), f (s, x)⟫_ℝ) ≤ l2Norm u s * l2Norm f s :=
    work_le_sqrt_l2Sq (hu.contDiff_prodMk_right (Ioo_subset_Icc_self hs)).continuous
      (hfc.comp (continuous_const.prodMk continuous_id))
      (slice_compact hr.support_compact (hsupp s (Ioo_subset_Icc_self hs)))
      (integrable_norm_sq (hfc.comp (continuous_const.prodMk continuous_id))
        (slice_compact (hfcs.isCompact.image continuous_snd)
          (closure_minimal (fun x hx ↦ ⟨(s, x), subset_tsupport f hx, rfl⟩)
            (hfcs.isCompact.image continuous_snd).isClosed)))
  -- first the square root of the energy
  have hroot (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : l2Norm u s ≤ cumulativeForceNorm f s := by
    refine SharpEnergyBound.sqrt_energy_le_integral hs.1
      (hEc.mono (Icc_subset_Icc_right hs.2)) (fun r _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hE0
      hq.continuousOn (fun r _ ↦ l2Norm_nonneg f r)
      (fun r hr' ↦ hderiv r ⟨hr'.1, hr'.2.trans_le hs.2⟩) ?_
    intro r hr'
    have hw := hwork r ⟨hr'.1, hr'.2.trans_le hs.2⟩
    have hd := mul_nonneg hν (dissipation_nonneg u r)
    change _ ≤ 2 * l2Norm u r * l2Norm f r
    linarith
  -- then the energy with the dissipation
  have hint := add_integral_le_of_deriv_add_le (y := l2Sq u)
    (y' := fun s ↦ -2 * ν * dissipation u s + 2 * ∫ x, ⟪u (s, x), f (s, x)⟫_ℝ)
    (z := dissipation u) (g := fun s ↦ 2 * l2Norm f s * cumulativeForceNorm f s) (T := t)
    (c := 2 * ν) hEc (dissipation_continuousOn hr.support_compact hu hsupp)
    ((continuous_const.mul hq).mul hF).continuousOn hderiv
    (fun s hs ↦ by
      have hw := hwork s hs
      have hrt := hroot s (Ioo_subset_Icc_self hs)
      have hmul := mul_le_mul_of_nonneg_right hrt (l2Norm_nonneg f s)
      linarith)
    t ⟨ht.1, le_rfl⟩
  rw [hE0, zero_add, integral_l2Norm_cumulative_eq_sq hfc hfcs] at hint
  exact hint

/-- At viscosity `ν ≥ 0`, the squared `L²` norm of a smooth flow from rest on `[0, 1)` is at
most `(∫₀¹ ‖f‖₂)²`, and `2ν ∫₀ᵗ ∑ᵢ ‖∂ᵢu‖₂² ≤ (∫₀¹ ‖f‖₂)²`, for `0 ≤ t < 1`. So the energy of a
smooth flow from rest is bounded on `[0, 1)`: the energy clause of Theorem 1.1 follows from the
clauses kept in `RestFlow`. -/
theorem RestFlow.energy_le (hν : 0 ≤ ν) (hr : RestFlow ν u p f K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    l2Sq u t ≤ cumulativeForceNorm f 1 ^ 2 ∧
      2 * ν * (∫ s in (0 : ℝ)..t, dissipation u s) ≤ cumulativeForceNorm f 1 ^ 2 := by
  have h := hr.energy_dissipation_le hν ht
  have hmono := cumulativeForceNorm_mono hr.force_smooth.continuous hr.force_support
    ht.1 ht.2.le
  have h0 := cumulativeForceNorm_nonneg f ht.1
  have hsq : cumulativeForceNorm f t ^ 2 ≤ cumulativeForceNorm f 1 ^ 2 :=
    pow_le_pow_left₀ h0 hmono 2
  have hE : 0 ≤ l2Sq u t := l2Sq_nonneg u t
  have hD : 0 ≤ 2 * ν * ∫ s in (0 : ℝ)..t, dissipation u s :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ dissipation_nonneg u s)
  constructor <;> linarith

/-- The spatial slices of a compactly supported space-time field are supported in the spatial
projection of its support. -/
theorem slice_tsupport_subset {f : VelocityField} (hcf : HasCompactSupport f) (t : ℝ) :
    tsupport (fun x : ℝ^3 ↦ f (t, x)) ⊆ Prod.snd '' tsupport f :=
  closure_minimal (fun x hx ↦ ⟨(t, x), subset_tsupport f hx, rfl⟩)
    (hcf.isCompact.image continuous_snd).isClosed

/-- The slices of the force of a smooth flow from rest: smooth, compactly supported, with
square-integrable values and first derivatives. -/
theorem RestFlow.force_slice (hr : RestFlow ν u p f K) (t : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ^3 ↦ f (t, x)) ∧ HasCompactSupport (fun x : ℝ^3 ↦ f (t, x)) ∧
      Integrable (fun x : ℝ^3 ↦ ‖f (t, x)‖ ^ 2) ∧
      ∀ i : Fin 3, Integrable (fun x : ℝ^3 ↦ ‖partialField i f (t, x)‖ ^ 2) := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ f (t, x)) :=
    hr.force_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hcs : HasCompactSupport (fun x : ℝ^3 ↦ f (t, x)) :=
    slice_compact (hr.force_support.isCompact.image continuous_snd)
      (slice_tsupport_subset hr.force_support t)
  exact ⟨hs, hcs, integrable_norm_sq hs.continuous hcs, fun i ↦
    integrable_norm_sq (hs.partialDeriv i).continuous (hcs.partialDeriv i)⟩

/-- `∑ᵢ ∫ ‖∂ᵢf‖²` of the force of a smooth flow from rest is continuous in time on `[0, 1]`. -/
theorem RestFlow.dissipation_force_continuousOn (hr : RestFlow ν u p f K) :
    ContinuousOn (dissipation f) (Icc (0 : ℝ) 1) :=
  dissipation_continuousOn (hr.force_support.isCompact.image continuous_snd)
    hr.force_smooth.contDiffOn fun r _ ↦ slice_tsupport_subset hr.force_support r

/-- A smooth flow from rest starts with zero Dirichlet energy. -/
theorem RestFlow.dissipation_zero (hr : RestFlow ν u p f K) :
    dissipation u 0 = 0 := by
  have h0 : (fun y : ℝ^3 ↦ u (0, y)) = fun _ ↦ 0 := funext hr.zero_initial_velocity
  simp [dissipation, h0]

/-- A smooth flow from rest starts with `∫ ‖Δu‖² = 0`. -/
theorem RestFlow.palinstrophy_zero (hr : RestFlow ν u p f K) :
    palinstrophy u 0 = 0 := by
  have h0 : (fun y : ℝ^3 ↦ u (0, y)) = fun _ ↦ 0 := funext hr.zero_initial_velocity
  have hlap (x : ℝ^3) : lapField u (0, x) = 0 := by
    have hd (i : Fin 3) : ∂[i] (fun _ : ℝ^3 ↦ (0 : ℝ^3)) = fun _ ↦ 0 :=
      funext fun y ↦ PDE.partialDeriv_const 0
    change ∑ i : Fin 3, ∂[i] (∂[i] (fun y : ℝ^3 ↦ u (0, y))) x = 0
    rw [h0]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hd i]; exact PDE.partialDeriv_const 0
  simp [palinstrophy, l2Sq, hlap]

/-- **The quartic inequality for the Dirichlet energy of a smooth flow from rest at viscosity
`ν > 0`** (`exists_deriv_dissipation_le`), with the energy replaced by its bound: for `0 < s < 1`,
`Y' + ν ∫ ‖Δu‖² ≤ (7⁷/(2⁹ 3³)) ν⁻⁷ (∫₀¹ ‖f‖₂)² Y⁴ + (2/ν) ‖f(s)‖₂²`. -/
theorem RestFlow.deriv_dissipation_le (hν : 0 < ν) (hr : RestFlow ν u p f K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (dissipation u) (deriv (dissipation u) s) s ∧
      deriv (dissipation u) s + ν * palinstrophy u s ≤
        823543 / 13824 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 4 / ν ^ 7 +
          2 / ν * l2Sq f s := by
  obtain ⟨T, hsT, hT1⟩ := exists_between hs.2
  obtain ⟨hu, hp, hsupp⟩ := RestFlow.restrict hr hT1
  obtain ⟨hfs, -, hfi, -⟩ := RestFlow.force_slice hr s
  obtain ⟨D, hD, hle⟩ := exists_deriv_dissipation_le hν hr.support_compact hu hp hfs.continuous
    hfi hsupp ⟨hs.1, hsT⟩ (hr.divergence_free s ⟨hs.1.le, hs.2⟩) (hr.navier_stokes s hs)
  refine ⟨hD.differentiableAt.hasDerivAt, ?_⟩
  rw [hD.deriv]
  have hE := (RestFlow.energy_le hν.le hr ⟨hs.1.le, hs.2⟩).1
  have hmono : 823543 / 13824 * l2Sq u s * dissipation u s ^ 4 / ν ^ 7 ≤
      823543 / 13824 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 4 / ν ^ 7 := by
    have hY : 0 ≤ dissipation u s ^ 4 := by positivity
    gcongr
  linarith

/-- **The second inequality of a smooth flow from rest at viscosity `ν > 0`**, with the energy
replaced by its bound: for `0 < s < 1`,
`Z' ≤ ((2/ν) Z + (6/ν) Y + 243 ν⁻⁷ (∫₀¹ ‖f‖₂)² Y³) Z + (2/ν) ∑ᵢ ∫ ‖∂ᵢf(s)‖²`, `Z = ∫ ‖Δu‖²`. -/
theorem RestFlow.deriv_palinstrophy_le (hν : 0 < ν) (hr : RestFlow ν u p f K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (palinstrophy u) (deriv (palinstrophy u) s) s ∧
      deriv (palinstrophy u) s ≤
        (2 / ν * palinstrophy u s + 6 / ν * dissipation u s +
          243 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 3 / ν ^ 7) * palinstrophy u s +
          2 / ν * dissipation f s := by
  obtain ⟨T, hsT, hT1⟩ := exists_between hs.2
  obtain ⟨hu, hp, hsupp⟩ := RestFlow.restrict hr hT1
  obtain ⟨hfs, -, -, hfi⟩ := RestFlow.force_slice hr s
  obtain ⟨D, hD, hle⟩ := exists_deriv_palinstrophy_le hν hr.support_compact hu hp
    (hfs.of_le (by simp)) hfi hsupp ⟨hs.1, hsT⟩ (hr.divergence_free s ⟨hs.1.le, hs.2⟩)
    (hr.navier_stokes s hs)
  refine ⟨hD.differentiableAt.hasDerivAt, ?_⟩
  rw [hD.deriv]
  have hE := (RestFlow.energy_le hν.le hr ⟨hs.1.le, hs.2⟩).1
  have hY : 0 ≤ dissipation u s ^ 3 := pow_nonneg (dissipation_nonneg u s) 3
  have hZ : 0 ≤ palinstrophy u s := palinstrophy_nonneg u s
  have hmono : 243 * l2Sq u s * dissipation u s ^ 3 / ν ^ 7 ≤
      243 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 3 / ν ^ 7 := by
    gcongr
  have hmul := mul_le_mul_of_nonneg_right hmono hZ
  nlinarith

/-- The Dirichlet energy and `∫ ‖Δu‖²` of a smooth flow from rest are continuous on `[0, T]` for
`T < 1`. -/
theorem RestFlow.continuousOn_energies (hr : RestFlow ν u p f K) {T : ℝ} (hT : T < 1) :
    ContinuousOn (dissipation u) (Icc 0 T) ∧ ContinuousOn (palinstrophy u) (Icc 0 T) := by
  obtain ⟨hu, -, hsupp⟩ := RestFlow.restrict hr hT
  refine ⟨dissipation_continuousOn hr.support_compact hu hsupp, ?_⟩
  rcases le_or_gt T 0 with h0 | h0
  · rcases h0.eq_or_lt with rfl | hneg
    · rw [Icc_self]
      exact continuousOn_singleton _ _
    · rw [Icc_eq_empty (not_le.mpr hneg)]
      exact continuousOn_empty _
  · exact l2Sq_continuousOn hr.support_compact (lapField_contDiffOn h0 hu)
      (lapField_support hsupp)

/-- For the force of a smooth flow from rest and `0 ≤ t ≤ 1`, the time integral of `∑ᵢ ∫ ‖∂ᵢf‖²`
up to `t` is at most the integral up to time one. -/
theorem RestFlow.integral_dissipation_force_le (hr : RestFlow ν u p f K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, dissipation f s ≤ ∫ s in (0 : ℝ)..1, dissipation f s :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun s ↦ dissipation_nonneg f s)
    ((RestFlow.dissipation_force_continuousOn hr).intervalIntegrable_of_Icc zero_le_one)

/-- **A bound for the Dirichlet energy when the force is small.** Let `(u, p, f, K)` be a smooth
flow from rest on `[0, 1)` at a viscosity `ν > 0`, `F₁ = ∫₀¹ ‖f‖₂` and `F₂² = ∫₀¹ ‖f‖₂²`. If
`823543 (F₁ F₂)⁴ < 864 ν¹⁰` then `∑ᵢ ∫ ‖∂ᵢu(t)‖² ≤ 4 F₂² / ν` for every `0 ≤ t < 1`. An a priori
bound for the given flow. For a flow with the properties of Theorem 1.1 the premise fails
(`candidate_force_product_ge`).

Why it matters: its contrapositive, with the unbounded Dirichlet energy of a flow of
Theorem 1.1, is the necessary bound `candidate_force_product_ge` for the force.
Proof idea: the bootstrap `le_two_mul_of_deriv_le_pow_four` for the Dirichlet energy `Y`, with
the inequality `RestFlow.deriv_dissipation_le`, the constant `C = (2/ν) F₂²` and the bound
`∫ Y ≤ F₁² / (2ν)` of the energy estimate. -/
@[answers force : all]
theorem RestFlow.dissipation_le_of_small (hν : 0 < ν) (hr : RestFlow ν u p f K)
    (hsmall : 823543 * (cumulativeForceNorm f 1 ^ 2 * forceL2Sq f) ^ 2 < 864 * ν ^ 10)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    dissipation u t ≤ 4 * forceL2Sq f / ν := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = cumulativeForceNorm f 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = forceL2Sq f := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ sq_nonneg _
  have hG0 : 0 ≤ G := hG ▸ forceL2Sq_nonneg f
  have hfc := hr.force_smooth.continuous
  have hfcs := hr.force_support
  obtain ⟨hYc, -⟩ := RestFlow.continuousOn_energies hr ht.2
  -- the smallness condition of the bootstrap is the premise on the force
  have hsm : 8 * (823543 / 13824 * F / ν ^ 7) * (2 / ν * G) ^ 2 * (F / (2 * ν)) < 1 := by
    have heq : 8 * (823543 / 13824 * F / ν ^ 7) * (2 / ν * G) ^ 2 * (F / (2 * ν)) =
        823543 * (F * G) ^ 2 / (864 * ν ^ 10) := by
      field_simp
      ring
    rw [heq, div_lt_one (by positivity)]
    rw [hF, hG]
    exact hsmall
  -- the bootstrap on `[0, t]`, with `A = κ F₁² / ν⁷`, `C = (2/ν) F₂²` and `I = F₁² / (2ν)`
  have h := le_two_mul_of_deriv_le_pow_four (y := dissipation u) (y' := deriv (dissipation u))
    (b := fun s ↦ 2 / ν * l2Sq f s) (T := t) (A := 823543 / 13824 * F / ν ^ 7)
    (C := 2 / ν * G) (I := F / (2 * ν))
    (by positivity) (by positivity) hYc (fun s _ ↦ dissipation_nonneg u s)
    (fun s hs ↦ (RestFlow.deriv_dissipation_le hν hr ⟨hs.1, hs.2.trans ht.2⟩).1)
    (fun s hs ↦ by
      have h1 := (RestFlow.deriv_dissipation_le hν hr ⟨hs.1, hs.2.trans ht.2⟩).2
      have hZ := mul_nonneg hν.le (palinstrophy_nonneg u s)
      have heq : 823543 / 13824 * F / ν ^ 7 * dissipation u s ^ 4 =
          823543 / 13824 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 4 / ν ^ 7 := by
        rw [hF]
        ring
      linarith)
    ((continuous_const.mul (l2Sq_continuous hfc hfcs)).continuousOn)
    (fun s hs ↦ by
      rw [RestFlow.dissipation_zero hr, zero_add, intervalIntegral.integral_const_mul, hG]
      exact mul_le_mul_of_nonneg_left
        (integral_l2Sq_le_forceL2Sq hfc hfcs ⟨hs.1, hs.2.trans ht.2.le⟩) (by positivity))
    (fun s hs ↦ by
      have h2 := (RestFlow.energy_le hν.le hr (t := s) ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).2
      rw [hF, le_div_iff₀ (by positivity)]
      linarith)
    hsm t ⟨ht.1, le_rfl⟩
  calc dissipation u t ≤ 2 * (2 / ν * G) := h
    _ = 4 * forceL2Sq f / ν := by rw [hG]; ring

/-- **A uniform speed bound from a bounded Dirichlet energy.** For every viscosity `ν > 0` and
all reals `F`, `M`, `G`, `D` there is a constant `C` such that every smooth flow from rest on
`[0, 1)` at viscosity `ν` with `(∫₀¹ ‖f‖₂)² ≤ F`, `∫₀¹ ‖f‖₂² ≤ G`, `∫₀¹ ∑ᵢ ∫ ‖∂ᵢf‖² ≤ D` and
`∑ᵢ ∫ ‖∂ᵢu(t)‖² ≤ M` on `[0, 1)` has `‖u (t, x)‖ ≤ C` on `[0, 1) × ℝ³`. The constant depends on
the flow through these four bounds only. An a priori bound; it does not construct a flow or an
extension of one. For a flow with the properties of Theorem 1.1 no `M` exists
(`candidate_dissipation_unbounded`).

Why it matters: a blowup of the speed at time one needs an unbounded Dirichlet energy, and the
bound for the speed is the same for all flows with the same four bounds.
Proof idea: the first inequality bounds the time integral of `∫ ‖Δu‖²`. Gronwall's inequality
(`le_mul_exp_of_deriv_le`) with the second inequality then bounds `∫ ‖Δu‖²`, and
`exists_norm_le_of_energies_le` bounds the speed by the energy, the Dirichlet energy and
`∫ ‖Δu‖²`. -/
@[answers force : all]
theorem exists_norm_le_of_dissipation_le (hν : 0 < ν) (F M G D : ℝ) :
    ∃ C : ℝ, ∀ {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}, RestFlow ν u p f K →
      cumulativeForceNorm f 1 ^ 2 ≤ F → forceL2Sq f ≤ G →
      (∫ s in (0 : ℝ)..1, dissipation f s) ≤ D →
      (∀ t ∈ Ico (0 : ℝ) 1, dissipation u t ≤ M) →
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, ‖u (t, x)‖ ≤ C := by
  -- the constants: `J` bounds the time integral of `∫ ‖Δu‖²`, and `Z₀` bounds `∫ ‖Δu‖²`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 823543 / 13824 * F * M ^ 4 / ν ^ 7 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = (A + 2 / ν * G) / ν := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 6 / ν * M + 243 * F * M ^ 3 / ν ^ 7 := ⟨_, rfl⟩
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : ℝ, Z₀ = 2 / ν * D * Real.exp (2 / ν * J + β * 1) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_energies_le F M Z₀
  refine ⟨C, fun {u f p K} hr hFle hGle hDle hM t ht x ↦ ?_⟩
  have hfc := hr.force_smooth.continuous
  have hfcs := hr.force_support
  have hF0 : 0 ≤ F := (sq_nonneg _).trans hFle
  have hM0 : 0 ≤ M := (dissipation_nonneg u 0).trans (hM 0 ⟨le_rfl, one_pos⟩)
  have hD0 : 0 ≤ D :=
    (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ dissipation_nonneg f s).trans hDle
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have h2ν : 0 ≤ 2 / ν := by positivity
  have hZbound : ∀ t ∈ Ico (0 : ℝ) 1, palinstrophy u t ≤ Z₀ := by
    intro t ht
    obtain ⟨hYc, hZc⟩ := RestFlow.continuousOn_energies hr ht.2
    have hlc : ContinuousOn (fun s ↦ A + 2 / ν * l2Sq f s) (Icc 0 t) :=
      (continuous_const.add (continuous_const.mul (l2Sq_continuous hfc hfcs))).continuousOn
    -- the integral of `∫ ‖Δu‖²` is bounded
    have hint := add_integral_le_of_deriv_add_le (y := dissipation u)
      (y' := deriv (dissipation u)) (z := palinstrophy u)
      (g := fun s ↦ A + 2 / ν * l2Sq f s) (T := t) (c := ν) hYc hZc hlc
      (fun s hs ↦ (RestFlow.deriv_dissipation_le hν hr ⟨hs.1, hs.2.trans ht.2⟩).1)
      (fun s hs ↦ by
        have h1 := (RestFlow.deriv_dissipation_le hν hr ⟨hs.1, hs.2.trans ht.2⟩).2
        have hY0 := dissipation_nonneg u s
        have hYM := hM s ⟨hs.1.le, hs.2.trans ht.2⟩
        have hle : 823543 / 13824 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 4 / ν ^ 7
            ≤ A := by
          rw [hA]
          gcongr
        linarith)
    have hJbound : ∀ s ∈ Icc 0 t, ∫ r in (0 : ℝ)..s, palinstrophy u r ≤ J := by
      intro s hs
      have h := hint s hs
      rw [RestFlow.dissipation_zero hr, zero_add] at h
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2.le⟩
      have hl2 : IntervalIntegrable (fun r ↦ 2 / ν * l2Sq f r) volume 0 s :=
        (continuous_const.mul (l2Sq_continuous hfc hfcs)).intervalIntegrable 0 s
      have hsplit : ∫ r in (0 : ℝ)..s, (A + 2 / ν * l2Sq f r) =
          s * A + 2 / ν * ∫ r in (0 : ℝ)..s, l2Sq f r := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hl2,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp
      rw [hsplit] at h
      have hF2 := (integral_l2Sq_le_forceL2Sq hfc hfcs hs1).trans hGle
      have hsA : s * A ≤ A := by nlinarith [hs1.2]
      have hY0 := dissipation_nonneg u s
      have hF2' := mul_le_mul_of_nonneg_left hF2 h2ν
      rw [hJ, le_div_iff₀ hν]
      linarith
    -- Gronwall's inequality for `∫ ‖Δu‖²`
    have hbc : ContinuousOn (fun s ↦ 2 / ν * dissipation f s) (Icc 0 t) :=
      continuousOn_const.mul
        ((RestFlow.dissipation_force_continuousOn hr).mono (Icc_subset_Icc_right ht.2.le))
    have hgr := le_mul_exp_of_deriv_le (z := palinstrophy u) (z' := deriv (palinstrophy u))
      (b := fun s ↦ 2 / ν * dissipation f s) (T := t) (γ := 2 / ν) (β := β)
      (B := 2 / ν * D) (J := J) h2ν hβ0 hZc (RestFlow.palinstrophy_zero hr)
      (fun s _ ↦ palinstrophy_nonneg u s)
      (fun s hs ↦ (RestFlow.deriv_palinstrophy_le hν hr ⟨hs.1, hs.2.trans ht.2⟩).1)
      (fun s hs ↦ by
        have h1 := (RestFlow.deriv_palinstrophy_le hν hr ⟨hs.1, hs.2.trans ht.2⟩).2
        have hY0 := dissipation_nonneg u s
        have hYM := hM s ⟨hs.1.le, hs.2.trans ht.2⟩
        have hZ0 := palinstrophy_nonneg u s
        have hcoef : 6 / ν * dissipation u s +
            243 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 3 / ν ^ 7 ≤ β := by
          rw [hβ]
          gcongr
        have hmul := mul_le_mul_of_nonneg_right hcoef hZ0
        nlinarith)
      hbc (fun s _ ↦ mul_nonneg h2ν (dissipation_nonneg f s))
      (fun s hs ↦ by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((RestFlow.integral_dissipation_force_le hr ⟨hs.1, hs.2.trans ht.2.le⟩).trans hDle)
          h2ν)
      hJbound t ⟨ht.1, le_rfl⟩
    have hexp : Real.exp (2 / ν * J + β * (t - 0)) ≤ Real.exp (2 / ν * J + β * 1) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left ht.2.le hβ0
      rw [sub_zero]
      linarith
    calc palinstrophy u t ≤ 2 / ν * D * Real.exp (2 / ν * J + β * (t - 0)) := hgr
      _ ≤ 2 / ν * D * Real.exp (2 / ν * J + β * 1) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg h2ν hD0)
      _ = Z₀ := hZ₀.symm
  -- the speed from the bounds for the energy, the Dirichlet energy and `∫ ‖Δu‖²`
  have hus : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)) :=
    hr.velocity_smooth.contDiff_prodMk_right ht
  have hcu : HasCompactSupport (fun y : ℝ^3 ↦ u (t, y)) :=
    slice_compact hr.support_compact (hr.velocity_support t ht)
  refine hC _ hus hcu ?_ (hM t ht) ?_ x
  · exact (RestFlow.energy_le hν.le hr ht).1.trans hFle
  · rw [sum_dirichlet_partialDeriv_slice hus hcu]
    exact hZbound t ht

/-- **A speed bound from a bounded Dirichlet energy, for one flow.** Let `(u, p, f, K)` be a
smooth flow from rest on `[0, 1)` at a viscosity `ν > 0`. If `∑ᵢ ∫ ‖∂ᵢu(t)‖²` is bounded on
`[0, 1)`, the speed is bounded on `[0, 1) × ℝ³`. The uniform form is
`exists_norm_le_of_dissipation_le`.

Why it matters: its contrapositive gives the unbounded Dirichlet energy of every flow of
Theorem 1.1 (`candidate_dissipation_unbounded`).
Proof idea: `exists_norm_le_of_dissipation_le`, with the bounds `F`, `G`, `D` equal to the three
integrals of the force of the flow. -/
@[answers force : all]
theorem RestFlow.norm_le_of_dissipation_le (hν : 0 < ν) (hr : RestFlow ν u p f K)
    {M : ℝ} (hM : ∀ t ∈ Ico (0 : ℝ) 1, dissipation u t ≤ M) :
    ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, ‖u (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_dissipation_le hν (cumulativeForceNorm f 1 ^ 2) M
    (forceL2Sq f) (∫ s in (0 : ℝ)..1, dissipation f s)
  exact ⟨C, hC hr le_rfl le_rfl le_rfl hM⟩

/-- **A uniform speed bound for small forces.** Let `ν > 0` and let `F`, `G` be reals with
`823543 (F G)² < 864 ν¹⁰`. For every real `D` there is a constant `C` such that every smooth flow
from rest on `[0, 1)` at viscosity `ν` with `(∫₀¹ ‖f‖₂)² ≤ F`, `∫₀¹ ‖f‖₂² ≤ G` and
`∫₀¹ ∑ᵢ ∫ ‖∂ᵢf‖² ≤ D` has `‖u (t, x)‖ ≤ C` on `[0, 1) × ℝ³`. An a priori estimate: no flow is
constructed and no extension beyond time one is asserted. The fluid at rest satisfies the
hypotheses (`RestFlow.zero`); no other instance is exhibited in Lean.

Why it matters: read forwards, the estimates of this module say that forces below the bound
give no blowup of the speed at time one, with one constant for all flows with such forces.
Proof idea: `RestFlow.dissipation_le_of_small` gives `∑ᵢ ∫ ‖∂ᵢu(t)‖² ≤ 4 G / ν` on `[0, 1)`, and
`exists_norm_le_of_dissipation_le` with `M = 4 G / ν` gives the constant. -/
@[answers force : all]
theorem exists_norm_le_of_small (hν : 0 < ν) {F G : ℝ} (D : ℝ)
    (hsmall : 823543 * (F * G) ^ 2 < 864 * ν ^ 10) :
    ∃ C : ℝ, ∀ {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}, RestFlow ν u p f K →
      cumulativeForceNorm f 1 ^ 2 ≤ F → forceL2Sq f ≤ G →
      (∫ s in (0 : ℝ)..1, dissipation f s) ≤ D →
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, ‖u (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_dissipation_le hν F (4 * G / ν) G D
  refine ⟨C, fun {u f p K} hr hFle hGle hDle ↦ hC hr hFle hGle hDle fun t ht ↦ ?_⟩
  have h0 := sq_nonneg (cumulativeForceNorm f 1)
  have hG0 := forceL2Sq_nonneg f
  have hprod : cumulativeForceNorm f 1 ^ 2 * forceL2Sq f ≤ F * G :=
    mul_le_mul hFle hGle hG0 (h0.trans hFle)
  have hsq := pow_le_pow_left₀ (mul_nonneg h0 hG0) hprod 2
  have hsm : 823543 * (cumulativeForceNorm f 1 ^ 2 * forceL2Sq f) ^ 2 < 864 * ν ^ 10 := by
    linarith
  calc dissipation u t ≤ 4 * forceL2Sq f / ν := hr.dissipation_le_of_small hν hsm ht
    _ ≤ 4 * G / ν := by gcongr

/-- **A small force gives no blowup at time one, for one flow.** Let `(u, p, f, K)` be a smooth
flow from rest on `[0, 1)` at a viscosity `ν > 0`, `F₁ = ∫₀¹ ‖f‖₂` and `F₂² = ∫₀¹ ‖f‖₂²`. If
`823543 (F₁ F₂)⁴ < 864 ν¹⁰` then the speed is bounded on `[0, 1) × ℝ³`. The uniform form is
`exists_norm_le_of_small`.

Why it matters: the speed of a flow of Theorem 1.1 is unbounded, so its force cannot satisfy the
premise. Read backwards, this theorem is the necessary bound for the force
(`RestFlow.force_product_ge_of_speedUnbounded` of `NavierStokes.Regularity.Relations`).
Proof idea: `exists_norm_le_of_small`, with the bounds `F`, `G`, `D` equal to the three
integrals of the force of the flow. -/
@[answers force : all]
theorem RestFlow.norm_le_of_small (hν : 0 < ν) (hr : RestFlow ν u p f K)
    (hsmall : 823543 * (cumulativeForceNorm f 1 ^ 2 * forceL2Sq f) ^ 2 < 864 * ν ^ 10) :
    ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, ‖u (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_small hν (∫ s in (0 : ℝ)..1, dissipation f s) hsmall
  exact ⟨C, hC hr le_rfl le_rfl le_rfl⟩

/-- **The Dirichlet energy of every flow of Theorem 1.1 is unbounded.** For a flow with the
properties of Theorem 1.1 at a viscosity `ν > 0` and every `M` there is a time `0 ≤ t < 1` with
`M < ∑ᵢ ∫ ‖∂ᵢu(t)‖²`. The statement is for all flows of the class; nothing of the construction is
used.

Why it matters: a computation that follows such a flow to the singular time meets an unbounded
squared `L²` norm of the gradient, whatever the force is. With
`RestFlow.dissipation_le_of_small` it gives the necessary bound for the force.
Proof idea: if the Dirichlet energy were bounded, the speed would be bounded
(`RestFlow.norm_le_of_dissipation_le`), and Theorem 1.1 has unbounded speed. -/
@[answers force zoom : all]
theorem candidate_dissipation_unbounded (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    (M : ℝ) : ∃ t ∈ Ico (0 : ℝ) 1, M < dissipation u t := by
  by_contra hno
  push Not at hno
  obtain ⟨C, hC⟩ := RestFlow.norm_le_of_dissipation_le hν (RestFlow.of_candidate hc) hno
  exact NavierStokes.ProblemStatement.unbounded_speed_excludes_uniform_bound
    hc.speed_unbounded ⟨C, hC⟩

/-- **A necessary force-product bound for every flow of Theorem 1.1.** Let `(u, p, f, K)` have the
properties of Theorem 1.1 at a viscosity `ν > 0`, and put `F₁ = ∫₀¹ ‖f(t)‖₂ dt` and
`F₂² = ∫₀¹ ‖f(t)‖₂² dt` (norms in `L²(ℝ³)`). Then `864 ν¹⁰ ≤ 823543 (F₁ F₂)⁴`. The corresponding
product over a general lifetime is invariant when the force and the lifetime are rescaled
parabolically.

Why it matters: this is the principal estimate of the folder, with the constant of the proof. A
force below the bound cannot produce the blowup of Theorem 1.1 from rest, for any flow of the
class; nothing of the construction is used.
Proof idea: if the bound failed, `RestFlow.dissipation_le_of_small` would bound the Dirichlet
energy by `4 F₂² / ν` on `[0, 1)`, against `candidate_dissipation_unbounded`. -/
@[answers force : all]
theorem candidate_force_product_ge (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
    864 * ν ^ 10 ≤ 823543 * (cumulativeForceNorm f 1 ^ 2 * forceL2Sq f) ^ 2 := by
  by_contra hsmall
  obtain ⟨t, ht, hlt⟩ := candidate_dissipation_unbounded hν hc (4 * forceL2Sq f / ν)
  exact (not_lt_of_ge
    ((RestFlow.of_candidate hc).dissipation_le_of_small hν (not_le.mp hsmall) ht)) hlt

/-- **The necessary force-product bound, weakened to the constant `1/6`.** For every flow with
the properties of Theorem 1.1 at a viscosity `ν > 0`: `ν⁵ < 36 F₁² F₂²`, that is
`‖f‖_{L¹(0,1;L²)} ‖f‖_{L²(0,1;L²)} > ν^(5/2) / 6`. Here `F₁ = ∫₀¹ ‖f(t)‖₂ dt` and
`F₂² = ∫₀¹ ‖f(t)‖₂² dt`, with norms in `L²(ℝ³)`; only the times `0 ≤ t ≤ 1` enter. The statement
is for all flows of the class; nothing of the construction is used.

Why it matters: this is the main result of the folder in a form that is easy to state. The
force of a blowup of Theorem 1.1 cannot be small in this product, whatever the flow is.
Proof idea: a corollary of `candidate_force_product_ge`, because `6⁴ > 823543 / 864`. -/
@[answers force : all]
theorem candidate_force_product_gt (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
    ν ^ 5 < 36 * (cumulativeForceNorm f 1 ^ 2 * forceL2Sq f) := by
  have h := candidate_force_product_ge hν hc
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = cumulativeForceNorm f 1 ^ 2 * forceL2Sq f := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ mul_nonneg (sq_nonneg _) (forceL2Sq_nonneg f)
  rw [← hP] at h ⊢
  by_contra hle
  have hle' : 36 * P ≤ ν ^ 5 := not_lt.mp hle
  have hν5 : 0 < ν ^ 5 := by positivity
  have hsq : (36 * P) ^ 2 ≤ (ν ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
  have hν10 : (ν ^ 5) ^ 2 = ν ^ 10 := by ring
  nlinarith

/-- **A lower bound of Leray type for the force-corrected Dirichlet energy of every flow of
Theorem 1.1.** Let `(u, p, f, K)` have the properties of Theorem 1.1 at a viscosity `ν > 0`,
`F₁ = ∫₀¹ ‖f‖₂` and `Y(t) = ∑ᵢ ∫ ‖∂ᵢu(t)‖²`. For every `0 ≤ t₀ < 1`,
`864 ν⁷ ≤ 823543 F₁² (1 - t₀) (Y(t₀) + (2/ν) ∫_{t₀}¹ ‖f‖₂²)³`. The bound is for
`Y(t₀) + (2/ν) ∫_{t₀}¹ ‖f‖₂²`, with the exponent `1/3` of `1 / (1 - t₀)` and the energy bound
`F₁²` in the constant; Leray's bound for the unforced equations has the exponent `1/2` for `Y`
and no energy.

Why it matters: it says how fast the squared `L²` norm of the gradient, corrected by the tail of
the force, must grow before the singular time, for every flow of the class.
Proof idea: put `C = Y(t₀) + (2/ν) ∫_{t₀}¹ ‖f‖₂²`. If the inequality failed at `t₀`, the bootstrap
started at `t₀` would give `Y ≤ 2 C` on `[t₀, 1)` (`le_two_mul_of_deriv_le_pow_four_of_pos` with
`∫ Y ≤ 2 C (1 - t₀)`; for `C = 0`, `le_two_mul_of_deriv_le_pow_four` with the integral bound of
the energy estimate). Then `Y` would be bounded on `[0, 1)`, against
`candidate_dissipation_unbounded`. -/
@[answers zoom : all]
theorem candidate_dissipation_rate (hν : 0 < ν) (hc : CandidateProperties ν u p f K) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) :
    864 * ν ^ 7 ≤ 823543 * cumulativeForceNorm f 1 ^ 2 * (1 - t₀) *
      (dissipation u t₀ + 2 / ν * ∫ s in t₀..1, l2Sq f s) ^ 3 := by
  -- suppose that the inequality fails at `t₀`
  by_contra hcon
  have hsm := not_le.mp hcon
  have hfc := hc.force_smooth.continuous
  have hfcs := hc.force_support.1
  have hl2c := l2Sq_continuous hfc hfcs
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = cumulativeForceNorm f 1 ^ 2 := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ sq_nonneg _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = dissipation u t₀ + 2 / ν * ∫ s in t₀..1, l2Sq f s := ⟨_, rfl⟩
  have hrest0 : 0 ≤ ∫ s in t₀..1, l2Sq f s :=
    intervalIntegral.integral_nonneg ht₀.2.le fun s _ ↦ l2Sq_nonneg f s
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact add_nonneg (dissipation_nonneg u t₀) (mul_nonneg (by positivity) hrest0)
  rw [← hF, ← hC] at hsm
  -- the bootstrap from the time `t₀`
  have hbound : ∀ t ∈ Ico t₀ 1, dissipation u t ≤ 2 * C := by
    intro t ht
    obtain ⟨hYc0, -⟩ := RestFlow.continuousOn_energies (RestFlow.of_candidate hc) ht.2
    have hYc : ContinuousOn (dissipation u) (Icc t₀ t) := hYc0.mono (Icc_subset_Icc_left ht₀.1)
    have hd : ∀ s ∈ Ioo t₀ t, HasDerivAt (dissipation u) (deriv (dissipation u) s) s :=
      fun s hs ↦ (RestFlow.deriv_dissipation_le hν (RestFlow.of_candidate hc)
        ⟨lt_of_le_of_lt ht₀.1 hs.1, hs.2.trans ht.2⟩).1
    have hle : ∀ s ∈ Ioo t₀ t, deriv (dissipation u) s ≤
        823543 / 13824 * F / ν ^ 7 * dissipation u s ^ 4 + 2 / ν * l2Sq f s := by
      intro s hs
      have h1 := (RestFlow.deriv_dissipation_le hν (RestFlow.of_candidate hc)
        ⟨lt_of_le_of_lt ht₀.1 hs.1, hs.2.trans ht.2⟩).2
      have hZ := mul_nonneg hν.le (palinstrophy_nonneg u s)
      have heq : 823543 / 13824 * F / ν ^ 7 * dissipation u s ^ 4 =
          823543 / 13824 * cumulativeForceNorm f 1 ^ 2 * dissipation u s ^ 4 / ν ^ 7 := by
        rw [hF]
        ring
      linarith
    have hb : ContinuousOn (fun s ↦ 2 / ν * l2Sq f s) (Icc t₀ t) :=
      (continuous_const.mul hl2c).continuousOn
    have hbC : ∀ s ∈ Icc t₀ t, dissipation u t₀ + ∫ r in t₀..s, 2 / ν * l2Sq f r ≤ C := by
      intro s hs
      rw [intervalIntegral.integral_const_mul, hC]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hl2c.intervalIntegrable (μ := volume) t₀ s) (hl2c.intervalIntegrable (μ := volume) s 1)
      have hrest : 0 ≤ ∫ r in s..1, l2Sq f r :=
        intervalIntegral.integral_nonneg (hs.2.trans ht.2.le) fun r _ ↦ l2Sq_nonneg f r
      have h2ν : 0 ≤ 2 / ν := by positivity
      have := mul_le_mul_of_nonneg_left (show (∫ r in t₀..s, l2Sq f r) ≤ ∫ r in t₀..1, l2Sq f r
        by linarith) h2ν
      linarith
    rcases hC0.eq_or_lt with hCz | hCpos
    · -- `C = 0`: the integral bound of the energy estimate
      have hI : ∀ s ∈ Icc t₀ t, ∫ r in t₀..s, dissipation u r ≤ F / (2 * ν) := by
        intro s hs
        have hs01 : s ∈ Ico (0 : ℝ) 1 := ⟨ht₀.1.trans hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        have h2 := (RestFlow.energy_le hν.le (RestFlow.of_candidate hc) hs01).2
        obtain ⟨hYs, -⟩ := RestFlow.continuousOn_energies (RestFlow.of_candidate hc) hs01.2
        have hi1 : IntervalIntegrable (dissipation u) volume 0 t₀ :=
          (hYs.mono (Icc_subset_Icc_right hs.1)).intervalIntegrable_of_Icc ht₀.1
        have hi2 : IntervalIntegrable (dissipation u) volume t₀ s :=
          (hYs.mono (Icc_subset_Icc_left ht₀.1)).intervalIntegrable_of_Icc hs.1
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hfirst : 0 ≤ ∫ r in (0 : ℝ)..t₀, dissipation u r :=
          intervalIntegral.integral_nonneg ht₀.1 fun r _ ↦ dissipation_nonneg u r
        have hprod : 0 ≤ 2 * ν * ∫ r in (0 : ℝ)..t₀, dissipation u r :=
          mul_nonneg (by positivity) hfirst
        rw [← hsplit, mul_add] at h2
        rw [hF, le_div_iff₀ (by positivity)]
        linarith
      exact le_two_mul_of_deriv_le_pow_four (A := 823543 / 13824 * F / ν ^ 7)
        (I := F / (2 * ν)) (by positivity) hC0 hYc (fun s _ ↦ dissipation_nonneg u s) hd hle
        hb hbC hI (by rw [← hCz]; norm_num) t ⟨ht.1, le_rfl⟩
    · -- `C > 0`: the integral bound of the bootstrap itself
      have hI : ∀ s ∈ Icc t₀ t, (∀ r ∈ Ico t₀ s, dissipation u r ≤ 2 * C) →
          ∫ r in t₀..s, dissipation u r ≤ 2 * C * (1 - t₀) := by
        intro s hs hr
        have hi : IntervalIntegrable (dissipation u) volume t₀ s :=
          (hYc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
        have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hs.1 hi
          (intervalIntegrable_const (c := 2 * C))
          (fun r hr' ↦ hr r ⟨hr'.1.le, hr'.2⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have : (s - t₀) * (2 * C) ≤ 2 * C * (1 - t₀) := by
          have hs1 : s ≤ 1 := hs.2.trans ht.2.le
          nlinarith
        linarith
      have hsmall : 8 * (823543 / 13824 * F / ν ^ 7) * C ^ 2 * (2 * C * (1 - t₀)) < 1 := by
        have heq : 8 * (823543 / 13824 * F / ν ^ 7) * C ^ 2 * (2 * C * (1 - t₀)) =
            823543 * F * (1 - t₀) * C ^ 3 / (864 * ν ^ 7) := by
          field_simp
          ring
        rw [heq, div_lt_one (by positivity)]
        exact hsm
      exact le_two_mul_of_deriv_le_pow_four_of_pos (A := 823543 / 13824 * F / ν ^ 7)
        (I := 2 * C * (1 - t₀)) (by positivity) hCpos hYc (fun s _ ↦ dissipation_nonneg u s) hd
        hle hb hbC hI hsmall t ⟨ht.1, le_rfl⟩
  -- the Dirichlet energy would be bounded on `[0, 1)`
  obtain ⟨hY0, -⟩ := RestFlow.continuousOn_energies (RestFlow.of_candidate hc) ht₀.2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hY0
  obtain ⟨t, ht, hlt⟩ := candidate_dissipation_unbounded hν hc (max M₀ (2 * C))
  rcases lt_or_ge t t₀ with h1 | h1
  · have h2 := hM₀ t ⟨ht.1, h1.le⟩
    rw [Real.norm_eq_abs] at h2
    exact (not_lt_of_ge ((le_abs_self _).trans h2)) ((le_max_left _ _).trans_lt hlt)
  · exact (not_lt_of_ge (hbound t ⟨h1, ht.2⟩)) ((le_max_right _ _).trans_lt hlt)

/-- **The Dirichlet energy of every flow of Theorem 1.1 tends to infinity at the singular
time.** For a flow with the properties of Theorem 1.1 at a viscosity `ν > 0`,
`∑ᵢ ∫ ‖∂ᵢu(t)‖² → +∞` as `t ↑ 1`. A corollary of `candidate_dissipation_rate`: the force term in
it is at most `(2/ν) ∫₀¹ ‖f‖₂²`. In Lean the Dirichlet energy is `dissipation u t`, a name of the
older library: the squared `L²` norm of the gradient, with no factor `ν`.

Why it matters: the Dirichlet energy does not only take large values near the singular time
(`candidate_dissipation_unbounded`); it stays large, for every flow of the class.
Proof idea: in the inequality of `candidate_dissipation_rate` the factor `1 - t` tends to zero
and the force term is bounded. So the Dirichlet energy cannot be below a fixed `M` at a time
close to one. -/
@[answers zoom : all]
theorem candidate_dissipation_tendsto (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
    Tendsto (dissipation u) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  -- the constants: `B` bounds `Y(t) + (2/ν) ∫ₜ¹ ‖f‖₂²` when `Y(t) < M`, and `δ` is so small
  -- that `823543 F₁² δ B³ < 864 ν⁷`
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = cumulativeForceNorm f 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |M| + 2 / ν * forceL2Sq f := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact add_nonneg (abs_nonneg M) (mul_nonneg (by positivity) (forceL2Sq_nonneg f))
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 823543 * F * B ^ 3 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg (by norm_num) hF0) (pow_nonneg hB0 3)
  have hν7 : 0 < ν ^ 7 := pow_pos hν 7
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (432 * ν ^ 7 / (D + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min one_pos (div_pos (by positivity) (by linarith))
  have hδD : D * δ < 864 * ν ^ 7 := by
    have h1 : δ ≤ 432 * ν ^ 7 / (D + 1) := by rw [hδ]; exact min_le_right _ _
    have h2 : D * δ ≤ D * (432 * ν ^ 7 / (D + 1)) := mul_le_mul_of_nonneg_left h1 hD0
    have h3 : D * (432 * ν ^ 7 / (D + 1)) ≤ 432 * ν ^ 7 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- at a time `t ∈ (1 - δ, 1)` with `Y(t) < M` the rate inequality would fail
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with t ht
  by_contra hlt
  have hlt' : dissipation u t < M := not_le.mp hlt
  have ht' : t ∈ Ico (0 : ℝ) 1 := by
    have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
    exact ⟨by linarith [ht.1], ht.2⟩
  have hrate := candidate_dissipation_rate hν hc ht'
  rw [← hF] at hrate
  have htail : ∫ s in t..1, l2Sq f s ≤ forceL2Sq f :=
    intervalIntegral.integral_mono_interval ht'.1 ht'.2.le le_rfl
      (Eventually.of_forall fun s ↦ l2Sq_nonneg f s)
      ((l2Sq_continuous hc.force_smooth.continuous hc.force_support.1).intervalIntegrable 0 1)
  have htail0 : 0 ≤ ∫ s in t..1, l2Sq f s :=
    intervalIntegral.integral_nonneg ht'.2.le fun s _ ↦ l2Sq_nonneg f s
  have hν2 : 0 ≤ 2 / ν := by positivity
  have hX0 : 0 ≤ dissipation u t + 2 / ν * ∫ s in t..1, l2Sq f s :=
    add_nonneg (dissipation_nonneg u t) (mul_nonneg hν2 htail0)
  have hle : dissipation u t + 2 / ν * ∫ s in t..1, l2Sq f s ≤ B := by
    rw [hB]
    have h1 : dissipation u t ≤ |M| := hlt'.le.trans (le_abs_self M)
    have h2 := mul_le_mul_of_nonneg_left htail hν2
    linarith
  have hcube := pow_le_pow_left₀ hX0 hle 3
  have hstep : 823543 * F * (1 - t) ≤ 823543 * F * δ :=
    mul_le_mul_of_nonneg_left (by linarith [ht.1]) (mul_nonneg (by norm_num) hF0)
  have hchain := mul_le_mul hstep hcube (pow_nonneg hX0 3)
    (mul_nonneg (mul_nonneg (by norm_num) hF0) hδ0.le)
  have hDδ : 823543 * F * δ * B ^ 3 = D * δ := by rw [hD]; ring
  linarith

/-- Cauchy–Schwarz in time on `[0, T]`, `T ≥ 0`: `(∫₀ᵀ ‖f‖₂)² ≤ T ∫₀ᵀ ‖f‖₂²` for a continuous
compactly supported field (`PDE.Analysis.sq_integral_le_mul_integral_sq` for the spatial norm). -/
theorem cumulativeForceNorm_sq_le_mul {f : VelocityField} (hf : Continuous f)
    (hcf : HasCompactSupport f) {T : ℝ} (hT : 0 ≤ T) :
    cumulativeForceNorm f T ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, l2Sq f t := by
  have hc := l2Norm_continuous hf hcf
  have h := PDE.Analysis.sq_integral_le_mul_integral_sq hT (hc.intervalIntegrable 0 T)
    ((hc.pow 2).intervalIntegrable 0 T)
  have hsq (s : ℝ) : l2Norm f s ^ 2 = l2Sq f s := Real.sq_sqrt (l2Sq_nonneg f s)
  simp_rw [sub_zero, hsq] at h
  exact h

/-- Cauchy–Schwarz in time on `[0, 1]`: `(∫₀¹ ‖f‖₂)² ≤ ∫₀¹ ‖f‖₂²` for a continuous compactly
supported field (`cumulativeForceNorm_sq_le_mul` at `T = 1`). -/
theorem cumulativeForceNorm_sq_le_forceL2Sq {f : VelocityField} (hf : Continuous f)
    (hcf : HasCompactSupport f) : cumulativeForceNorm f 1 ^ 2 ≤ forceL2Sq f := by
  simpa [forceL2Sq] using cumulativeForceNorm_sq_le_mul hf hcf zero_le_one

/-- **A necessary lower bound for the `L²` norm of the force on space-time.** For every flow with
the properties of Theorem 1.1 at a viscosity `ν > 0`: `ν⁵ < 36 (∫₀¹ ‖f(t)‖₂² dt)²`, that is
`‖f‖_{L²(0,1;L²)} > ν^(5/4) / √6`.

Why it matters: the norm of `L²((0, 1) × ℝ³)` is a norm of the force, which the product of two
norms is not. At singular time one it cannot be small. The bound at every singular time is
`blowupAt_forceL2Sq_gt` of `NavierStokes.Regularity.Lifetime`.
Proof idea: `candidate_force_product_gt` and the Cauchy–Schwarz inequality in time,
`(∫₀¹ ‖f‖₂)² ≤ ∫₀¹ ‖f‖₂²` (`cumulativeForceNorm_sq_le_forceL2Sq`). -/
@[answers force : all]
theorem candidate_forceL2Sq_gt (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
    ν ^ 5 < 36 * forceL2Sq f ^ 2 := by
  have h := candidate_force_product_gt hν hc
  have hcs := cumulativeForceNorm_sq_le_forceL2Sq hc.force_smooth.continuous hc.force_support.1
  have hG := forceL2Sq_nonneg f
  nlinarith

/-- **The necessary force bound in every admissible pressure gauge.** For a flow with the
properties of Theorem 1.1 at a viscosity `ν > 0` and every smooth potential `ψ` of compact support
in positive time, the force `g = f - ∇ψ` of the same velocity with the pressure `p - ψ` satisfies
`ν⁵ < 36 (∫₀¹ ‖g‖₂)² ∫₀¹ ‖g‖₂²`. The product is not gauge invariant; the bound holds for every
such representative. The sharper bound of `candidate_force_product_ge` for `g` is not the
statement of this theorem; it follows by applying that theorem to the flow with the pressure
`p - ψ` (`CandidateProperties.gauge`).

Why it matters: the part of a force that is a gradient can be moved into the pressure, so a
bound for one representative says little. This bound holds for every representative `f - ∇ψ`
with `ψ` as above.
Proof idea: `(u, p - ψ)` with the force `f - ∇ψ` has the properties of Theorem 1.1
(`CandidateProperties.gauge`), and `candidate_force_product_gt` applies to it. -/
@[answers force : all]
theorem candidate_force_product_gt_gauge (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    {ψ : PressureField} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ positiveTimeDomain) :
    ν ^ 5 < 36 * (cumulativeForceNorm (fun z ↦ f z - potentialForce ψ z) 1 ^ 2 *
      forceL2Sq (fun z ↦ f z - potentialForce ψ z)) :=
  candidate_force_product_gt hν (hc.gauge hψ hψc hψt)

end NavierStokesR3.Regularity
