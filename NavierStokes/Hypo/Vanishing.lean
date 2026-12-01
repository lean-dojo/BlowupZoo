/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.FracLaplacian
import Euler.Outline
import Questions.NavierStokes

/-!
# What of the Euler blowup survives a dissipation: finite gradient levels, and a reduction

## Motivation

Questions `perturbation` (Hou's first question) and `unforced` (from Hou's second question),
thought experiments `perturb` (perturb the datum) and `hypo` (the order of the dissipation).
If the Euler equations of the unforced blowup of level 6 get a small dissipative term, or the
datum is changed a little, what of the blowup is left for the solutions that exist? And what
would have to be constructed to show that a solution of the dissipative equation stops
existing?

## The idea

Two smooth solutions whose data are close stay close in `H³` for as long as one of them is
under control, and the `H³` norm bounds the gradient at every point. The two solutions need not
solve the same equation. The reference solves the equation of the other solution up to a
residual, and only the size of that residual enters; the dissipation of the difference has a
sign and is dropped. So a gradient level that the reference reaches at one time and point is
reached there by every solution whose datum and whose equation are close enough. The reference
here is the Euler solution of a datum with a finite lifespan, whose gradient exceeds every
bound before the blowup time. Its residual in the equation with the dissipation `ν 𝓛` is
`ν 𝓛u`, which is small for small `ν`. This is the classical comparison of a viscous flow with a
smooth inviscid one (Kato; Constantin), applied before the Euler blowup time.

Read the other way, the same comparison bounds the gradients of all solutions near a solution
that exists on a closed interval. So if solutions from nearby data have gradients above every
bound, no solution from the datum exists on the closed interval. This is the reduction. It is
§6.2 of the Euler paper for the dissipative equation: the nonexistence of a solution on the
closed interval is reduced to the construction of such stage solutions, at the fixed operator
and coefficient.

The setting. Let `𝓛` be a dissipation operator (`NavierStokes/Hypo/Dissipation.lean`) and
consider

`∂ₜu + (u · ∇)u + ∇p = -ν 𝓛u`, `div u = 0` on `ℝ³`,

in the class of level 6: smooth fields all of whose derivatives are square integrable,
continuous in time in every Sobolev norm, with the equation at every point for `0 < t < T`
(`Flow.IsDissipative`). For `𝓛 = -Δ` these are the Navier–Stokes equations with viscosity `ν`,
for `𝓛 = 1` the Euler equations with the damping `ν`, and for `𝓛 = Dissipation.fractional s`,
`0 < s < 1`, the hypodissipative Navier–Stokes equations, with the fractional Laplacian written
as a singular integral without its normalizing constant
(`NavierStokes/Hypo/FracLaplacian.lean`). `‖·‖_{H³}` is `tensorNorm 3`, the sum of the `L²` norms
of the derivative tensors of order at most three. A datum of the class is a smooth
divergence-free field all of whose derivatives are square integrable; the distance of two data
is the `H³` distance, so the derivatives of order above three need not be close. A finite Euler
lifespan `T*` is an `EulerOrdinarySobolev.FiniteLifespan`.

Except for the theorems on the nearby data without dissipation, the theorems of this file are
comparison estimates for solutions that are already given on a specified interval. For
`ν = 0` the local theory of level 6 gives the solutions, and the existence of the solution is
part of the conclusion of those theorems.

## Main results

* **all** `NavierStokes.Hypo.Flow.IsDissipative.h3_le_of_residual`: residual stability. For
  every reference flow `U` with any source, `M` a bound for the four-word norm of its velocity
  and `C` the stability constant of `M`, every dissipation operator `𝓛`, every `ν ≥ 0` and
  every solution `V` of the equation of `(𝓛, ν)`: if the residual `ν 𝓛u + g_U` of `U` in that
  equation has `√E₃ ≤ r` at every time, the initial velocities differ by at most `ε > 0` in
  `H³`, and `(640 ε + 3200 r) e^{3 C T} ≤ 1/2`, then
  `‖v(t) - u(t)‖_{H³} ≤ (640 ε + 3200 r) e^{3 C T}` on `[0, T]`. The bound for the residual is
  uniform in time, not an integral in time.
* **all** `NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual`: for every reference flow `U`
  on `[0, T]` whose gradient at a point `(t, x)` exceeds `G` there are `η, ε₀ > 0` such that
  for every dissipation operator `𝓛` and `ν ≥ 0` for which `U` has a residual with `√E₃ ≤ η` at
  every time, every solution `V` of the equation of `(𝓛, ν)` from a datum within `ε₀` of the
  datum of `U` in `H³` has `‖∇v(t, x)‖ > G`. The existence of `V` is a hypothesis.
* **all** `NavierStokes.Hypo.Flow.IsDissipative.exists_gradient_gt_of_close`: the case of a
  reference `U` that solves the same equation, so that its residual is zero. Each gradient
  level of `U` is reached by the solutions of that equation on `[0, T]` from data near enough.
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity`: for every datum `A` with a
  finite Euler lifespan `T*` and every `G` there are `0 < S < T*`, a point `x` and `ε₀ > 0`, and
  for every dissipation operator `𝓛` a threshold `ν₀ > 0`, such that every solution `V` on
  `[0, S]` of the equation with `0 ≤ ν ≤ ν₀`, from a datum within `ε₀` of `A` in `H³`, has
  `‖∇v(S, x)‖ > G`. The gradient is read at the end of the interval, so `V` need only exist up
  to the time `S`. `S`, `x` and `ε₀` do not depend on `𝓛`. The existence of `V` is not asserted,
  and the thresholds depend on `G`.
* **family** `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_viscosity`: the same for the
  smooth compactly supported datum of level 6 (`EulerPacketInduction.initialDatum`, `T* ≤ 1`).
  One reference datum, with the family of the data near it.
* **family** `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_viscosity_fractional`: the
  same datum and the fractional Laplacian `Dissipation.fractional s` of every exponent
  `0 < s < 1` (order `2s`), with `S`, `x`, `ε₀` common to all exponents; `ν₀` depends on `G` and
  on `s`. One reference datum with the data near it, all exponents.
* **all** `NavierStokes.Hypo.Flow.IsDissipative.norm_fderiv_le_of_close`: for every solution `U`
  on `[0, T]` of the equation with `ν ≥ 0` there are `ε > 0` and `B` such that every solution of
  the same equation on a shorter interval `[0, S]`, `S ≤ T`, whose datum is within `ε` of the
  datum of `U` in `H³`, has its velocity gradient bounded by `B` on `[0, S] × ℝ³`.
* **definition** `NavierStokes.Hypo.HasStages`: the premise of the reduction. For every `ε > 0`
  and every `B` there is a solution of the equation of `(𝓛, ν)` on some `[0, S]`, `0 ≤ S ≤ T`,
  from a datum within `ε` of `A` in `H³`, whose gradient exceeds `B` at some point.
* **all** `NavierStokes.Hypo.not_exists_flow_of_stages`: the reduction. For every dissipation
  operator `𝓛`, `ν ≥ 0`, datum `A` and `T ≥ 0`: if `HasStages 𝓛 ν A T` holds, no solution of the
  equation from `A` exists on the closed interval `[0, T]`.
* **all** `NavierStokes.Hypo.hasStages_of_finiteLifespan`: the premise of the reduction holds
  for `ν = 0`, every operator and every datum with a finite Euler lifespan `T*`, with `T = T*`.
  The stages are the Euler solution itself.
* **all** `NavierStokes.Hypo.not_exists_flow_of_finiteLifespan`: so a datum with a finite Euler
  lifespan `T*` has no Euler flow on the closed interval `[0, T*]`. A consistency check: the
  premise of the reduction can hold.
* **all** `NavierStokes.Hypo.hasEulerEvolution_of_close`: for every datum `A` with a smooth
  Euler solution on `[0, T]` there is `ε > 0` such that every datum `B` of the class within `ε`
  of `A` in `H³` has a smooth Euler solution on `[0, T]`. The existence is part of the
  conclusion. Only the `H³` distance is assumed small.
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_close_datum`: for every datum `A` with a
  finite Euler lifespan `T*` and every `G` there are `0 < S < T*`, a point `x` and `ε₀ > 0` such
  that every datum `B` of the class within `ε₀` of `A` in `H³` has a smooth Euler solution on
  `[0, S]` with `‖∇v(S, x)‖ > G`. `S`, `x`, `ε₀` do not depend on `B`; `ε₀` may shrink as `G`
  grows.
* **family** `NavierStokes.Hypo.initialDatum_gradient_gt_of_close_datum`: the same for the
  datum of level 6. For each finite gradient level, the Euler solutions of all data of the
  class in an `H³` ball around it exceed that level at one common time and point. One reference
  datum, a family of data near it.

## Relations

Used here: `NavierStokes.Hypo.Flow.h3_stability`, `NavierStokes.Hypo.Flow.norm_fderiv_sub_le`,
`NavierStokes.Hypo.Flow.exists_wordBound` and `NavierStokes.Hypo.Flow.restrict`
(`NavierStokes/Hypo/Flow.lean`); the production bounds
`NavierStokes.Hypo.Flow.IsDissipative.production_sourceDifference_le` and
`NavierStokes.Hypo.Flow.IsDissipative.production_sourceDifference_nonpos`,
`NavierStokes.Hypo.Dissipation.exists_sqrt_wordEnergy_le` and
`NavierStokes.Hypo.Flow.ofEvolution_isDissipative` (`NavierStokes/Hypo/Dissipation.lean`);
`NavierStokes.Hypo.Dissipation.fractional` (`NavierStokes/Hypo/FracLaplacian.lean`). From level
6: the lifespan theory `EulerOrdinarySobolev.FiniteLifespan` with
`EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded`,
`EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded_near_endpoint` and
`EulerOrdinarySobolev.exists_finite_lifespan`, the local existence
`EulerOrdinarySobolev.localEvolution`, and the datum `EulerPacketInduction.initialDatum` with
its lifespan `EulerPacketInduction.lifespan`.

Inside the module the links are proofs:

* `NavierStokes.Hypo.Flow.IsDissipative.h3_le_of_residual` is
  `NavierStokes.Hypo.Flow.h3_stability` with `ρ = 40 r`, by the production bound for the
  residual.
* `NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual` follows from it through
  `NavierStokes.Hypo.Flow.IsDissipative.norm_fderiv_ge_of_residual`.
* `NavierStokes.Hypo.Flow.IsDissipative.exists_gradient_gt_of_close` and
  `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity` are corollaries of
  `NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual`: the first for a zero residual, the
  second with the Euler solution as the reference
  (`NavierStokes.Hypo.exists_gradient_gt_endpoint`).
* `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_viscosity` is a corollary of
  `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity`, and
  `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_viscosity_fractional` is a corollary of
  that corollary.
* `NavierStokes.Hypo.not_exists_flow_of_stages` follows from
  `NavierStokes.Hypo.Flow.IsDissipative.norm_fderiv_le_of_close`.
  `NavierStokes.Hypo.not_exists_flow_of_finiteLifespan` is its corollary with
  `NavierStokes.Hypo.hasStages_of_finiteLifespan`; it has the content of
  `EulerOrdinarySobolev.FiniteLifespan.no_endpoint` of level 6, for flows.
* `NavierStokes.Hypo.hasEulerEvolution_of_close` follows from
  `NavierStokes.Hypo.Flow.IsDissipative.norm_fderiv_le_of_close`.
  `NavierStokes.Hypo.exists_gradient_gt_of_close_datum` follows from it and from
  `NavierStokes.Hypo.Flow.IsDissipative.exists_gradient_gt_of_close`, and
  `NavierStokes.Hypo.initialDatum_gradient_gt_of_close_datum` is its corollary.

Used later: `NavierStokes/Hypo/Damped.lean` takes the damped Euler flow as the reference
(`NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping`, from
`NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual`), proves the premise of the reduction
for the damping (`NavierStokes.Hypo.hasStages_damped`, `NavierStokes.Hypo.not_exists_damped_flow`)
and carries the theorem on nearby data to the damped equation
(`NavierStokes.Hypo.exists_damped_gradient_gt_of_close_datum`). The other statements of this
folder about the hypodissipative equations, for small exponents at a coefficient that is not
small after its normalization, are in `NavierStokes/Hypo/SmallOrder.lean`
(`NavierStokes.Hypo.exists_gradient_gt_of_small_order`) and
`NavierStokes/Hypo/Normalization.lean`
(`NavierStokes.Hypo.exists_gradient_gt_of_small_order_normalized`).
`NavierStokes/Hypo/Relations.lean` proves the statement of
`NavierStokes.Hypo.exists_gradient_gt_of_close_datum` again, from
`NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity` at the coefficient zero and
`NavierStokes.Hypo.hasEulerEvolution_of_close` (with `recovers`). So at the
coefficient zero the comparison theorem has flows in its scope.

## What stays open

* No theorem of this file constructs a solution of an equation with a dissipation of positive
  order and `ν > 0`, and none proves that such a solution blows up. For `ν > 0` the comparison
  theorems do not assert that a solution exists on `[0, S]`. They do not prove that the gradient
  of a solution with one fixed `ν > 0` is unbounded: the thresholds (`ν₀`, `ε₀`, the time `S`)
  depend on the gradient level `G` that is asked for, and `ν₀` on the operator. The thresholds
  are not computed.
* The premise `HasStages` of the reduction is established for `ν = 0` and every datum with a
  finite Euler lifespan, and in `NavierStokes/Hypo/Damped.lean` for the damping when `κ ≥ 0`
  and `κ T* < 1`, by a change of time. For an operator of positive order and `ν > 0` no family
  that satisfies the premise is constructed. If the premise is established and the equation
  has local existence and a continuation criterion in the class, the datum then has a finite
  lifespan at most `T`; this repository has that local theory for the Euler equations, and
  through the change of time for the damping, and for no dissipation of positive order with
  `ν > 0`.
* For the nearby data without dissipation nothing is said about the lifespans beyond `S`, about
  their blowup, or about rates: whether the blowup itself is stable is not decided here. The
  neighbourhood may shrink as `G` grows.
* `hasEulerEvolution_of_close` says that on the class of the data, with the `H³` topology, the
  lifespan is lower semicontinuous. This is the persistence of existence under perturbation of
  the classical local theory (Kato; Majda and Bertozzi, Chapter 3), for smooth data only. It is
  not the well-posedness in `H³`, and the continuation criterion used is the bound for the
  full velocity gradient, not the criterion of Beale, Kato and Majda.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.2: the comparison of the stage solutions with the solution from the limiting datum.
* T. Kato, *Nonstationary flows of viscous and ideal fluids in R³*, J. Funct. Anal. 9 (1972),
  296–305, and P. Constantin, *Note on loss of regularity for solutions of the 3-D
  incompressible Euler and related equations*, Comm. Math. Phys. 104 (1986), 311–326: the
  local theory on `ℝ³`, and the comparison of the viscous flow with a smooth Euler flow for small
  viscosity.
* A. J. Majda and A. L. Bertozzi, *Vorticity and incompressible flow*, Cambridge University
  Press (2002), Chapter 3: the energy method, continuation, and the dependence on the datum.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  EulerOrdinarySobolev Euler.VolterraConvolution Euler.SmoothSobolev Finset
open scoped ContDiff Topology

namespace NavierStokes.Hypo

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-! ### Energies of sums with the zero field and of differences -/

/-- Adding the zero field does not change the word energy. -/
theorem wordEnergy_addField_zeroField (m : ℕ) (A : SmoothL2Field ℝ^3) :
    wordEnergy m (addField A zeroField) = wordEnergy m A := by
  simp only [wordEnergy, wordField_add, toLp_addField, wordField_zeroField_toLp,
    add_zero]

/-- The word energy of `A - A` is zero. -/
theorem wordEnergy_fieldSub_self (m : ℕ) (A : SmoothL2Field ℝ^3) :
    wordEnergy m (fieldSub A A) = 0 := by
  simp only [wordEnergy, wordField_fieldSub, toLp_fieldSub, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]

/-- The `H³` norm of `A - A` is zero. -/
theorem tensorNorm_fieldSub_self (A : SmoothL2Field ℝ^3) : tensorNorm 3 (fieldSub A A) = 0 := by
  refine le_antisymm ?_ (tensorNorm_nonneg 3 _)
  have h := tensorNorm_le_sqrt_energy (fieldSub A A)
  rwa [wordEnergy_fieldSub_self, Real.sqrt_zero, mul_zero] at h

namespace Flow

variable {T : ℝ} {hT : 0 ≤ T}

/-! ### Residual stability -/

/-- **Residual stability.** Let `U` be a flow with a source, `M` a bound for the four-word norm
of its velocity, `C` the stability constant of `M`, and `V` a solution of
`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v` with `ν ≥ 0`. If the residual `ν 𝓛u + g_U` of `U` in that equation
has `√E₃ ≤ r` at every time, the initial velocities differ by at most `ε > 0` in `H³`, and
`(640 ε + 3200 r) e^{3 C T} ≤ 1/2`, then `‖v(t) - u(t)‖_{H³} ≤ (640 ε + 3200 r) e^{3 C T}` on
`[0, T]`. The reference `U` may have any source, and the bound for the residual is uniform in
time.

Why it matters: the comparison needs no common equation. Any flow can serve as the reference
for the solutions of any dissipative equation, at the price of its residual in that equation.
Proof idea: `Flow.h3_stability` with `ρ = 40 r`. The production of the source difference is at
most `80 √E₃(v - u) √E₃(R)`, with `R` the residual
(`IsDissipative.production_sourceDifference_le`): the dissipation of the difference has a sign
and is dropped. -/
@[answers perturbation : all]
theorem IsDissipative.h3_le_of_residual {U V : Flow T hT} {𝓛 : Dissipation} {ν : ℝ} (hν : 0 ≤ ν)
    (hV : V.IsDissipative 𝓛 ν) (M ε r : ℝ) (hM : ∀ t, WordBound 4 M (U.velocity t))
    (hε : 0 < ε) (hr : ∀ t, Real.sqrt (wordEnergy 3 (U.residual 𝓛 ν t)) ≤ r)
    (hinit : tensorNorm 3 (U.difference V ⟨0, le_rfl, hT⟩) ≤ ε)
    (hsmall : (640 * ε + 3200 * r) * Real.exp (3 * stabilityConstant M * T) ≤ 1 / 2)
    (t : Icc (0 : ℝ) T) :
    tensorNorm 3 (U.difference V t) ≤
      (640 * ε + 3200 * r) * Real.exp (3 * stabilityConstant M * T) := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans (hr ⟨0, le_rfl, hT⟩)
  have hρ : ∀ t, integerEnergyProduction 3 (U.difference V t) (U.sourceDifference V t) ≤
      2 * (40 * r) * Real.sqrt (wordEnergy 3 (U.difference V t)) := by
    intro t
    refine (hV.production_sourceDifference_le hν t).trans ?_
    have h := mul_le_mul_of_nonneg_left (hr t)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 80) (Real.sqrt_nonneg (wordEnergy 3 (U.difference V t))))
    linarith
  have h := U.h3_stability V M ε (40 * r) hM hε (by positivity) hρ hinit
    (by linarith [hsmall]) t
  exact h.trans_eq (by ring)

/-- Under the hypotheses of residual stability the norm of the gradient of `V` at every point is
at least the norm of the gradient of `U` there minus `3 C_emb (640 ε + 3200 r) e^{3 C T}`. -/
theorem IsDissipative.norm_fderiv_ge_of_residual {U V : Flow T hT} {𝓛 : Dissipation} {ν : ℝ}
    (hν : 0 ≤ ν) (hV : V.IsDissipative 𝓛 ν) (M ε r : ℝ)
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (hε : 0 < ε)
    (hr : ∀ t, Real.sqrt (wordEnergy 3 (U.residual 𝓛 ν t)) ≤ r)
    (hinit : tensorNorm 3 (U.difference V ⟨0, le_rfl, hT⟩) ≤ ε)
    (hsmall : (640 * ε + 3200 * r) * Real.exp (3 * stabilityConstant M * T) ≤ 1 / 2)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖fderiv ℝ (U.velocity t).field x‖ - (3 * smoothEmbeddingConstant) *
      ((640 * ε + 3200 * r) * Real.exp (3 * stabilityConstant M * T)) ≤
        ‖fderiv ℝ (V.velocity t).field x‖ := by
  have hd := hV.h3_le_of_residual hν M ε r hM hε hr hinit hsmall t
  have hg := (U.norm_fderiv_sub_le V t x).trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg))
  have htri := norm_sub_norm_le (fderiv ℝ (U.velocity t).field x) (fderiv ℝ (V.velocity t).field x)
  rw [norm_sub_rev] at htri
  linarith

/-- **Gradient levels of a reference flow survive small residuals.** Let `U` be a flow on
`[0, T]` whose velocity gradient at a point `(t, x)` has norm above `G`. There are `η, ε₀ > 0`
such that for every dissipation operator `𝓛` and every `ν ≥ 0` for which the residual
`ν 𝓛u + g_U` of `U` has `√E₃ ≤ η` at every time, every solution `V` on `[0, T]` of
`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v` whose initial velocity is within `ε₀` of the initial velocity of `U`
in `H³` has `‖∇v(t, x)‖ > G`. The existence of `V` is not asserted.

Why it matters: this is the form in which residual stability is used. The comparison theorems
of this folder on gradient levels are this statement for one reference flow: the Euler
solution here, the damped Euler flow in `NavierStokes/Hypo/Damped.lean`.
Proof idea: `IsDissipative.norm_fderiv_ge_of_residual` with `ε = r = δ`. The number `δ` is so
small that the bound for the `H³` distance, times `3 C_emb` with `C_emb` the constant of the
embedding of `H³` into `C¹`, is below the margin `‖∇u(t, x)‖ - G`. -/
@[answers perturbation : all]
theorem exists_gradient_gt_of_residual (U : Flow T hT) (t : Icc (0 : ℝ) T) (x : ℝ^3) {G : ℝ}
    (hG : G < ‖fderiv ℝ (U.velocity t).field x‖) :
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ∀ (𝓛 : Dissipation) (ν : ℝ), 0 ≤ ν →
      (∀ s, Real.sqrt (wordEnergy 3 (U.residual 𝓛 ν s)) ≤ η) →
        ∀ V : Flow T hT, V.IsDissipative 𝓛 ν →
          tensorNorm 3
            (fieldSub (V.velocity ⟨0, le_rfl, hT⟩) (U.velocity ⟨0, le_rfl, hT⟩)) ≤ ε₀ →
            G < ‖fderiv ℝ (V.velocity t).field x‖ := by
  -- a bound `M` for the four-word norm of the reference, and a margin `q ≤ ‖∇u(t, x)‖ - G`
  obtain ⟨M, -, hM4, -⟩ := U.exists_wordBound
  obtain ⟨q, hq0, hq1, hqG⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧
      q ≤ ‖fderiv ℝ (U.velocity t).field x‖ - G :=
    ⟨min 1 (‖fderiv ℝ (U.velocity t).field x‖ - G), lt_min one_pos (sub_pos.mpr hG),
      min_le_left _ _, min_le_right _ _⟩
  set C := Real.exp (3 * stabilityConstant M * T) with hC
  have hCpos : 0 < C := Real.exp_pos _
  set K := 3 * smoothEmbeddingConstant with hK
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg
  -- the common threshold `δ` for the datum and the residual: the `H³` bound is `q / (K + 2)`
  set δ := q / (3840 * C * (K + 2)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδeq : (640 * δ + 3200 * δ) * C = q / (K + 2) := by
    rw [hδ]
    field_simp
    norm_num
  refine ⟨δ, δ, hδpos, hδpos, fun 𝓛 ν hν hres V hV hinit ↦ ?_⟩
  -- residual stability applies, and the gradient of `V` loses less than the margin
  have hsmall : (640 * δ + 3200 * δ) * C ≤ 1 / 2 := by
    rw [hδeq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgrad := hV.norm_fderiv_ge_of_residual (U := U) hν M δ δ hM4 hδpos hres hinit hsmall t x
  rw [← hC, hδeq] at hgrad
  have hlt : K * (q / (K + 2)) < q := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Gradient levels of a solution are stable under small changes of the datum.** Let `U` be a
solution on `[0, T]` of the equation with dissipation `ν 𝓛`, `ν ≥ 0`, whose velocity gradient at a
point `(t, x)` has norm above `G`. There is `ε₀ > 0` such that every solution `V` of the same
equation on `[0, T]` whose initial velocity is within `ε₀` of the initial velocity of `U` in `H³`
has `‖∇v(t, x)‖ > G`. The lower bound that goes with `norm_fderiv_le_of_close`.

Why it matters: within one dissipative equation, the gradient levels that a solution reaches
are reached by the solutions from the nearby data that exist on the interval.
Proof idea: `Flow.exists_gradient_gt_of_residual`. The residual of a solution in its own
equation vanishes (`IsDissipative.wordEnergy_residual`). -/
theorem IsDissipative.exists_gradient_gt_of_close {U : Flow T hT} {𝓛 : Dissipation} {ν : ℝ}
    (hν : 0 ≤ ν) (hU : U.IsDissipative 𝓛 ν) (t : Icc (0 : ℝ) T) (x : ℝ^3) {G : ℝ}
    (hG : G < ‖fderiv ℝ (U.velocity t).field x‖) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ V : Flow T hT, V.IsDissipative 𝓛 ν →
      tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hT⟩) (U.velocity ⟨0, le_rfl, hT⟩)) ≤ ε₀ →
        G < ‖fderiv ℝ (V.velocity t).field x‖ := by
  obtain ⟨η, ε₀, hη, hε₀, hmain⟩ := U.exists_gradient_gt_of_residual t x hG
  refine ⟨ε₀, hε₀, fun V hV hinit ↦ hmain 𝓛 ν hν (fun s ↦ ?_) V hV hinit⟩
  rw [hU.wordEnergy_residual 3 s, Real.sqrt_zero]
  exact hη.le

end Flow

/-! ### Every finite gradient level survives a small dissipation -/

/-- The velocity gradient of the Euler solution of a datum with a finite lifespan `T*` exceeds
every bound at the end of some interval: for every `K` there are `0 < S < T*` and a point `x`
such that the evolution on `[0, S]` has `‖∇u(S, x)‖ > K`. -/
theorem exists_gradient_gt_endpoint {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A) (K : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (hSL : S < L.duration) (x : ℝ^3),
      K < ‖fderiv ℝ ((L.evolution S hS hSL).velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S₁, hS₁, hS₁L, t, x, ht, hG⟩ := L.gradient_unbounded_near_endpoint 0 K L.duration_pos
  have hSL : (t : ℝ) < L.duration := t.property.2.trans_lt hS₁L
  refine ⟨t, ht, hSL, x, ?_⟩
  rw [← (L.evolution_agrees t S₁ ht hS₁ hSL hS₁L t.property.2 ⟨t, ht.le, le_rfl⟩).1]
  exact hG

open Flow in
/-- **Every finite gradient level survives a small dissipation.** Let `A` be a datum with a
finite Euler lifespan `T* = L.duration`. For every `G` there are a time `0 < S < T*`, a point `x`
and `ε₀ > 0`, and for every dissipation operator `𝓛` a threshold `ν₀ > 0`, such that every
solution `V` on `[0, S]` of `∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v` with `0 ≤ ν ≤ ν₀`, whose initial velocity
is within `ε₀` of `A` in `H³`, has `‖∇v(S, x)‖ > G`. The gradient is read at the end of the
interval, so the solution need only exist up to the time `S`. The time, the point and `ε₀` do
not depend on the operator. The existence of `V` is not asserted; for `ν = 0` it is proved
(`exists_gradient_gt_of_close_datum`).

Why it matters: a small dissipation of any order does not remove a finite gradient level of
the Euler blowup from the solutions that exist up to the time `S`. This is a comparison
theorem, not a blowup theorem: the thresholds depend on `G`.
Proof idea: `Flow.exists_gradient_gt_of_residual` with the Euler solution on `[0, S]` as the
reference, at a time and point where its gradient exceeds `G` (`exists_gradient_gt_endpoint`).
Its residual is `ν 𝓛u`, and `𝓛u` is bounded in the three-word energy along the solution
(`Dissipation.exists_sqrt_wordEnergy_le`). -/
@[answers perturbation unforced : all]
theorem exists_gradient_gt_of_small_viscosity {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < L.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ 𝓛 : Dissipation, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 ≤ ν → ν ≤ ν₀ → ∀ V : Flow S hS.le,
        V.IsDissipative 𝓛 ν →
          tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
            G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, x, hG⟩ := exists_gradient_gt_endpoint L G
  set E := L.evolution S hS hSL with hE
  obtain ⟨η, ε₀, hη, hε₀, hmain⟩ :=
    (ofEvolution E).exists_gradient_gt_of_residual ⟨S, hS.le, le_rfl⟩ x hG
  have h0 : (ofEvolution E).velocity ⟨0, le_rfl, hS.le⟩ = A := L.evolution_initial S hS hSL
  refine ⟨S, hS, hSL, x, ε₀, hε₀, fun 𝓛 ↦ ?_⟩
  obtain ⟨N, hN0, hN⟩ := 𝓛.exists_sqrt_wordEnergy_le E.velocity E.velocity_continuous
  refine ⟨η / (N + 1), by positivity,
    fun ν hν hνη V hV hinit ↦ hmain 𝓛 ν hν (fun s ↦ ?_) V hV (by rw [h0]; exact hinit)⟩
  -- the residual of the Euler flow in the dissipative equation is `ν 𝓛u`
  have he : wordEnergy 3 ((ofEvolution E).residual 𝓛 ν s) =
      ν ^ 2 * wordEnergy 3 (𝓛.op (E.velocity s)) := by
    rw [Flow.residual, ofEvolution_source, wordEnergy_addField_zeroField,
      wordEnergy_scaleField, ofEvolution_velocity]
  rw [he, Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν]
  calc ν * Real.sqrt (wordEnergy 3 (𝓛.op (E.velocity s)))
      ≤ η / (N + 1) * N := mul_le_mul hνη (hN s) (Real.sqrt_nonneg _) (by positivity)
    _ = η * (N / (N + 1)) := by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hη.le
    _ = η := mul_one η

open EulerPacketInduction in
/-- The case of the datum of level 6: for the smooth, compactly supported, divergence-free
initial velocity `u₀` of the unforced Euler blowup, with Euler lifespan `T* ≤ 1`, and every `G`,
there are `0 < S < T*`, a point `x` and `ε₀ > 0`, and for every dissipation operator `𝓛` a
threshold `ν₀ > 0`, such that every solution on `[0, S]` of the equation with dissipation `ν 𝓛`,
`0 ≤ ν ≤ ν₀`, from a datum within `ε₀` of `u₀` in `H³`, has `‖∇v(S, x)‖ > G`. The existence of
the solution is not asserted. One reference datum, with the family of the data near it.

Why it matters: this datum is constructed in the repository (level 6), so the premise
`FiniteLifespan` of the general theorem has an instance.
Proof idea: `exists_gradient_gt_of_small_viscosity` for `EulerPacketInduction.lifespan`. -/
@[answers perturbation unforced : family]
theorem initialDatum_gradient_gt_of_small_viscosity (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < lifespan.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ 𝓛 : Dissipation, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 ≤ ν → ν ≤ ν₀ → ∀ V : Flow S hS.le,
        V.IsDissipative 𝓛 ν →
          tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) initialDatum) ≤ ε₀ →
            G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ :=
  exists_gradient_gt_of_small_viscosity lifespan G

open EulerPacketInduction in
/-- **The hypodissipative equations at the datum of level 6.** For every `G` there are a time
`0 < S < T*`, a point `x` and `ε₀ > 0`, and for every exponent `0 < s < 1` a threshold `ν₀ > 0`,
such that every solution on `[0, S]` of

`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛ₛ v`, `0 ≤ ν ≤ ν₀`,

from a datum within `ε₀` in `H³` of the initial velocity `u₀` of the unforced Euler blowup has
`‖∇v(S, x)‖ > G`. Here `𝓛ₛ` is the singular integral of the kernel `|z|^{-(3 + 2s)}`
(`Dissipation.fractional`), a dissipation of order `2s`: on the smooth fields a positive
multiple of `(-Δ)^s`, given by its symbol
(`Dissipation.fourier_fractional_eq_fracConstant_mul` of
`NavierStokes/Hypo/Normalization.lean`). The time, the point and `ε₀` are the same for all
exponents; `ν₀` depends on `G` and on `s`. The existence of the solution is not asserted. One
reference datum with the data near it, all exponents.

Why it matters: this is the statement for the hypodissipative Navier–Stokes equations of
every order `2s`, `0 < s < 1`, at the datum of the unforced Euler blowup.
Proof idea: `initialDatum_gradient_gt_of_small_viscosity` for the operators
`Dissipation.fractional s`. -/
@[answers perturbation unforced : family]
theorem initialDatum_gradient_gt_of_small_viscosity_fractional (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < lifespan.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ (s : ℝ) (hs : 0 < s) (hs1 : s < 1), ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 ≤ ν → ν ≤ ν₀ →
        ∀ V : Flow S hS.le, V.IsDissipative (Dissipation.fractional s hs hs1) ν →
          tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) initialDatum) ≤ ε₀ →
            G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, x, ε₀, hε₀, h⟩ := initialDatum_gradient_gt_of_small_viscosity G
  exact ⟨S, hS, hSL, x, ε₀, hε₀, fun s hs hs1 ↦ h (Dissipation.fractional s hs hs1)⟩

/-! ### The reduction: stage solutions exclude a solution on the closed interval -/

namespace Flow

variable {T : ℝ} {hT : 0 ≤ T}

/-- **Solutions near a solution have bounded gradients.** For a solution `U` on `[0, T]` of the
equation with dissipation `ν 𝓛`, `ν ≥ 0`, there are `ε > 0` and `B` such that every solution `V`
of the same equation on a shorter interval `[0, S]`, `S ≤ T`, whose initial velocity is within
`ε` of the initial velocity of `U` in `H³`, satisfies `‖∇v(s, x)‖ ≤ B` on `[0, S] × ℝ³`.

Why it matters: it is the estimate behind the reduction `not_exists_flow_of_stages`. A solution
on a closed interval keeps the gradients of all nearby solutions of its equation bounded.
Proof idea: `Flow.h3_stability` for the restriction of `U` to `[0, S]`, with `ρ = 0`. For two
solutions of the same equation the production of the source difference is at most zero
(`IsDissipative.production_sourceDifference_nonpos`). The `H³` distance stays at most `1/2`, and
the `H³` norm bounds the gradient. -/
@[answers perturbation : all]
theorem IsDissipative.norm_fderiv_le_of_close {U : Flow T hT} {𝓛 : Dissipation} {ν : ℝ}
    (hν : 0 ≤ ν) (hU : U.IsDissipative 𝓛 ν) :
    ∃ ε B : ℝ, 0 < ε ∧ ∀ (S : ℝ) (hS : 0 ≤ S) (_ : S ≤ T) (V : Flow S hS),
      V.IsDissipative 𝓛 ν →
        tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS⟩) (U.velocity ⟨0, le_rfl, hT⟩)) ≤ ε →
          ∀ (s : Icc (0 : ℝ) S) (x : ℝ^3), ‖fderiv ℝ (V.velocity s).field x‖ ≤ B := by
  -- a bound `M` for the word norms of `U`; the thresholds are `ε = 1/(1280 C)`, `B = K (M + 1/2)`
  obtain ⟨M, hM0, hM4, hM3⟩ := U.exists_wordBound
  set C := Real.exp (3 * stabilityConstant M * T) with hC
  have hCpos : 0 < C := Real.exp_pos _
  set K := 3 * smoothEmbeddingConstant with hK
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg
  refine ⟨1 / (1280 * C), K * (M + 1 / 2), by positivity, fun S hS hST V hV hinit s x ↦ ?_⟩
  -- compare `V` with the restriction of `U` to `[0, S]`: the source difference produces no energy
  set R := U.restrict S hS hST with hR
  have hRd : R.IsDissipative 𝓛 ν := hU.restrict S hS hST
  have hρ : ∀ t, integerEnergyProduction 3 (R.difference V t) (R.sourceDifference V t) ≤
      2 * 0 * Real.sqrt (wordEnergy 3 (R.difference V t)) := by
    intro t
    simpa only [mul_zero, zero_mul] using hRd.production_sourceDifference_nonpos hν hV t
  have hexp : Real.exp (3 * stabilityConstant M * S) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hST
      (mul_nonneg (by norm_num) (stabilityConstant_pos hM0).le))
  have hsmallT : 640 * (1 / (1280 * C)) * C = 1 / 2 := by field_simp; norm_num
  have hsmall : (640 * (1 / (1280 * C)) + 80 * 0) *
      Real.exp (3 * stabilityConstant M * S) ≤ 1 / 2 := by
    rw [mul_zero, add_zero, ← hsmallT]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  -- so the `H³` distance of `V` and `U` stays at most `1/2` on `[0, S]`
  have hd := R.h3_stability V M (1 / (1280 * C)) 0
    (fun t ↦ hM4 ⟨t, t.property.1, t.property.2.trans hST⟩) (by positivity) le_rfl hρ hinit
    hsmall s
  have hd' : tensorNorm 3 (R.difference V s) ≤ 1 / 2 := hd.trans hsmall
  -- the gradient of `V` is at most the gradient of `U` plus `K/2`
  have hg := (R.norm_fderiv_sub_le V s x).trans (mul_le_mul_of_nonneg_left hd' hK0)
  have hu := (R.norm_fderiv_le s x).trans (mul_le_mul_of_nonneg_left
    (hM3 ⟨s, s.property.1, s.property.2.trans hST⟩) hK0)
  have htri := norm_le_insert' (fderiv ℝ (V.velocity s).field x) (fderiv ℝ (R.velocity s).field x)
  have hfinal : K * (M + 1 / 2) = K * M + K * (1 / 2) := by ring
  rw [hfinal]
  linarith

end Flow

/-- The premise of the reduction. `HasStages 𝓛 ν A T` says: for every `ε > 0` and every `B`
there is a solution of `∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v` on some interval `[0, S]`, `0 ≤ S ≤ T`, whose
initial velocity is within `ε` of `A` in `H³` and whose velocity gradient exceeds `B` at some
point. -/
def HasStages (𝓛 : Dissipation) (ν : ℝ) (A : SmoothL2Field ℝ^3) (T : ℝ) : Prop :=
  ∀ ε B : ℝ, 0 < ε → ∃ (S : ℝ) (hS : 0 ≤ S) (_ : S ≤ T) (V : Flow S hS),
    V.IsDissipative 𝓛 ν ∧ tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS⟩) A) ≤ ε ∧
      ∃ (s : Icc (0 : ℝ) S) (x : ℝ^3), B < ‖fderiv ℝ (V.velocity s).field x‖

/-- **The reduction.** Fix a dissipation operator `𝓛`, `ν ≥ 0`, a datum `A` and a time `T`.
Suppose that for every `ε > 0` and every `B` there is a solution of
`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v` on some interval `[0, S] ⊆ [0, T]`, from a datum within `ε` of `A`
in `H³`, whose velocity gradient exceeds `B` at some point (`HasStages`). Then no solution from
`A` exists on the closed interval `[0, T]`.

Why it matters: it says what would have to be constructed to exclude a solution of a
dissipative equation on a closed interval: stage solutions with unbounded gradients from data
that converge to `A` in `H³`. The premise is proved in this folder for `ν = 0`
(`hasStages_of_finiteLifespan`) and for the damping with `0 ≤ κ`, `κ T* < 1`
(`hasStages_damped`). No instance with a dissipation of positive order and a positive
coefficient is constructed.
Proof idea: a solution `U` from `A` on `[0, T]` would bound the gradients of all solutions from
nearby data on shorter intervals (`Flow.IsDissipative.norm_fderiv_le_of_close`), against the
premise. -/
@[answers unforced : all]
theorem not_exists_flow_of_stages {𝓛 : Dissipation} {ν : ℝ} (hν : 0 ≤ ν) {A : SmoothL2Field ℝ^3}
    {T : ℝ} (hT : 0 ≤ T) (hstages : HasStages 𝓛 ν A T) :
    ¬ ∃ U : Flow T hT, U.IsDissipative 𝓛 ν ∧ U.velocity ⟨0, le_rfl, hT⟩ = A := by
  rintro ⟨U, hU, hUA⟩
  obtain ⟨ε, B, hε, hbound⟩ := hU.norm_fderiv_le_of_close hν
  obtain ⟨S, hS, hST, V, hV, hinit, s, x, hB⟩ := hstages ε B hε
  rw [← hUA] at hinit
  exact (not_lt_of_ge (hbound S hS hST V hV hinit s x)) hB

open Flow in
/-- The premise of the reduction holds without dissipation for every datum `A` with a finite
Euler lifespan `T*`: for every `ε > 0` and every `B` there is a flow with coefficient zero on some
`[0, S]`, `0 ≤ S ≤ T*`, whose initial velocity is within `ε` of `A` in `H³` and whose gradient
exceeds `B` at some point. (The proof takes the Euler solution from `A` itself, on `[0, S]` with
`S < T*`.)

Why it matters: the premise `HasStages` of the reduction has an instance.
Proof idea: an Euler evolution solves every dissipative equation with coefficient zero
(`Flow.ofEvolution_isDissipative`), the solution from `A` starts at distance zero from `A`, and
its gradient exceeds every bound (`EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded`). -/
theorem hasStages_of_finiteLifespan {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    (𝓛 : Dissipation) : HasStages 𝓛 0 A L.duration := by
  intro ε B hε
  obtain ⟨S, hS, hSL, t, x, hG⟩ := L.gradient_unbounded B
  refine ⟨S, hS.le, hSL.le, ofEvolution (L.evolution S hS hSL),
    ofEvolution_isDissipative _ 𝓛, ?_, t, x, hG⟩
  have h0 : (ofEvolution (L.evolution S hS hSL)).velocity ⟨0, le_rfl, hS.le⟩ = A :=
    L.evolution_initial S hS hSL
  rw [h0, tensorNorm_fieldSub_self]
  exact hε.le

/-- The reduction applied without dissipation: a datum with a finite Euler lifespan `T*` has no
Euler flow on the closed interval `[0, T*]`. This is
`EulerOrdinarySobolev.FiniteLifespan.no_endpoint` for flows, a consistency check: it shows that
the premise of `not_exists_flow_of_stages` can hold. It is not a new proof of that statement:
the gradient blowup of level 6 that gives the stages is proved there from the same statement.

Proof idea: `not_exists_flow_of_stages` with `hasStages_of_finiteLifespan`. -/
theorem not_exists_flow_of_finiteLifespan {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    (𝓛 : Dissipation) :
    ¬ ∃ U : Flow L.duration L.duration_pos.le,
      U.IsDissipative 𝓛 0 ∧ U.velocity ⟨0, le_rfl, L.duration_pos.le⟩ = A :=
  not_exists_flow_of_stages le_rfl L.duration_pos.le (hasStages_of_finiteLifespan L 𝓛)

/-! ### Without dissipation: the Euler solutions of nearby data -/

open Flow in
/-- **Existence up to a fixed time is stable in `H³`.** If the datum `A` has a smooth Euler
evolution on `[0, T]`, there is `ε > 0` such that every smooth divergence-free datum `B` of the
class (all derivatives square integrable) within `ε` of `A` in `H³` has a smooth Euler evolution
on `[0, T]`. The existence is part of the conclusion. Only the `H³` distance is assumed small;
the class is the smooth class, not `H³`.

Why it matters: a small change of the datum in `H³` does not shorten the existence time below
a time up to which the solution of `A` exists.
Proof idea: otherwise `B` has a finite lifespan at most `T`
(`EulerOrdinarySobolev.exists_finite_lifespan`, with the local existence of level 6), and its
gradient is unbounded before that time. But the solution of `A` on `[0, T]` bounds the
gradients of the solutions from nearby data (`Flow.IsDissipative.norm_fderiv_le_of_close` with
the coefficient zero). -/
@[answers perturbation : all]
theorem hasEulerEvolution_of_close {A : SmoothL2Field ℝ^3} {T : ℝ} (h : HasEulerEvolution A T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : SmoothL2Field ℝ^3, B.toLp ∈ solenoidalSpace →
      tensorNorm 3 (fieldSub B A) ≤ ε → HasEulerEvolution B T := by
  obtain ⟨hT, U, hUA⟩ := h
  obtain ⟨ε, K, hε, hbound⟩ :=
    (ofEvolution_isDissipative U Dissipation.zero).norm_fderiv_le_of_close le_rfl
  refine ⟨ε, hε, fun B hB hBA ↦ ?_⟩
  by_contra hfail
  -- otherwise `B` has a finite lifespan at most `T`, and its gradient is unbounded before it
  obtain ⟨L, hL⟩ := exists_finite_lifespan B T hT
    ⟨regularizedTime B, regularizedTime_pos B, localEvolution B hB, localEvolution_initial B hB⟩
    hfail
  obtain ⟨S, hS, hSL, s, x, hK⟩ := L.gradient_unbounded K
  have h0 : (ofEvolution (L.evolution S hS hSL)).velocity ⟨0, le_rfl, hS.le⟩ = B :=
    L.evolution_initial S hS hSL
  have h1 : (ofEvolution U).velocity ⟨0, le_rfl, hT.le⟩ = A := hUA
  exact (not_lt_of_ge (hbound S hS.le (hSL.le.trans hL) (ofEvolution (L.evolution S hS hSL))
    (ofEvolution_isDissipative _ _) (by rw [h0, h1]; exact hBA) s x)) hK

open Flow in
/-- **Each finite gradient level of an Euler blowup is reached from every datum near enough.** Let
`A` be a datum with a finite Euler lifespan `T* = L.duration`. For every `G` there are a time
`0 < S < T*`, a point `x` and `ε₀ > 0` such that every smooth divergence-free datum `B` of the
class within `ε₀` of `A` in `H³` has a smooth Euler evolution on `[0, S]`, and the velocity
gradient of that evolution at the time `S` and the point `x` has norm above `G`. Nothing is said
about the lifespan of `B` beyond `S`. The time, the point and `ε₀` do not depend on `B`; `ε₀` may
shrink as `G` grows.

Why it matters: without dissipation the comparison is unconditional, because the nearby
solutions exist. Each finite gradient level of the blowup is reached from every datum of an
`H³` ball. It does not say that the solution of `B` blows up, and it compares no blowup times
or rates.
Proof idea: the solution of `B` exists on `[0, S]` by `hasEulerEvolution_of_close`, and its
gradient at `(S, x)` exceeds `G` by `Flow.IsDissipative.exists_gradient_gt_of_close` with the
coefficient zero. -/
@[answers perturbation : all]
theorem exists_gradient_gt_of_close_datum {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < L.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ B : SmoothL2Field ℝ^3, B.toLp ∈ solenoidalSpace → tensorNorm 3 (fieldSub B A) ≤ ε₀ →
        ∃ V : Evolution S hS.le, V.velocity ⟨0, le_rfl, hS.le⟩ = B ∧
          G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, x, hG⟩ := exists_gradient_gt_endpoint L G
  set E := L.evolution S hS hSL with hE
  obtain ⟨ε₁, hε₁, hmain⟩ :=
    (ofEvolution_isDissipative E Dissipation.zero).exists_gradient_gt_of_close le_rfl
      ⟨S, hS.le, le_rfl⟩ x hG
  obtain ⟨ε₂, hε₂, hex⟩ := hasEulerEvolution_of_close (L.shorter S hS hSL)
  have h0 : (ofEvolution E).velocity ⟨0, le_rfl, hS.le⟩ = A := L.evolution_initial S hS hSL
  refine ⟨S, hS, hSL, x, min ε₁ ε₂, lt_min hε₁ hε₂, fun B hB hBA ↦ ?_⟩
  obtain ⟨_, V, hVB⟩ := hex B hB (hBA.trans (min_le_right _ _))
  have h1 : (ofEvolution V).velocity ⟨0, le_rfl, hS.le⟩ = B := hVB
  exact ⟨V, hVB, hmain (ofEvolution V) (ofEvolution_isDissipative V _)
    (by rw [h1, h0]; exact hBA.trans (min_le_left _ _))⟩

open EulerPacketInduction in
/-- The case of the datum of level 6: for the smooth, compactly supported, divergence-free
initial velocity `u₀` of the unforced Euler blowup, with Euler lifespan `T* ≤ 1`, and every `G`
there are `0 < S < T*`, a point `x` and `ε₀ > 0` such that every smooth divergence-free datum of
the class within `ε₀` of `u₀` in `H³` has a smooth Euler evolution on `[0, S]` whose velocity
gradient at the time `S` and the point `x` has norm above `G`. One reference datum, a family of
data near it.

Why it matters: for each finite gradient level, the Euler solutions of all data of the class
in an `H³` ball around the datum of the unforced Euler blowup exceed that level at one common
time and point.
Proof idea: `exists_gradient_gt_of_close_datum` for `EulerPacketInduction.lifespan`. -/
@[answers perturbation : family]
theorem initialDatum_gradient_gt_of_close_datum (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < lifespan.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ B : SmoothL2Field ℝ^3, B.toLp ∈ solenoidalSpace →
        tensorNorm 3 (fieldSub B initialDatum) ≤ ε₀ →
          ∃ V : Evolution S hS.le, V.velocity ⟨0, le_rfl, hS.le⟩ = B ∧
            G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ :=
  exists_gradient_gt_of_close_datum lifespan G

end NavierStokes.Hypo
