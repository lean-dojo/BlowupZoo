/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.FourierMultiplier
import NavierStokes.Hypo.ScaleBudget
import NavierStokes.Hypo.Vanishing
import Questions.NavierStokes

/-!
# How the statements of this folder relate to each other and to level 6

## Motivation

Questions `unforced` (from Hou's second question) and `perturbation` (Hou's first question),
thought experiments `hypo` (the order of the dissipation) and `perturb` (perturb the datum).
Several statements of this folder are general forms of other statements, or imply them. Which
of these relations are checked? In the modules most of them are proofs already: the special
statement is proved from the general one. This module proves four relations that the modules
state in words only.

## The idea

Each relation below is stated with the command `recovers` (`Questions.Answers`): it proves the
statement of an earlier result again, in a few lines, from a more general statement of this
folder, adds no declaration and records the link. The singular integral of a jump kernel is a
Fourier multiplier, so its quadratic form is the quadratic form of its symbol. For the
fractional kernel the symbol is a constant times `|ξ|^{2s}`. This gives the quadratic form of
the fractional Laplacian on the Fourier side without the Gagliardo seminorm, through which the
module of the quadratic form proves it. An Euler evolution is a flow with the source zero, and
it solves every dissipative equation with the coefficient zero. So the stability estimate for
two flows with sources contains the estimate of level 6 for two Euler evolutions. For the same
reason the comparison theorem for a small coefficient, read at the coefficient zero, is a
statement about Euler solutions, and the solutions of the nearby data exist by the persistence
of existence. In the scale limits, the power zero of the parent frequency is no loss, so the
limit with a loss contains the first limit, up to a shift of the stage.

## Main results

* **general lemma** `recovers NavierStokes.Hypo.Dissipation.inner_fractional_eq_fourierSq`: for
  every smooth field `A` all of whose derivatives are square integrable, every `0 < s < 1` and every
  unit vector `e`: `⟨A, 𝓛ₛA⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} |𝓕Aⱼ(ξ)|² dξ`, with `𝓛ₛ` the operator
  `Dissipation.fractional s`, `J = gagJ 3 s e` and each integral the real value of
  `fourierSq 3 s`. The statement of that theorem is proved again from the quadratic form
  `NavierStokes.Hypo.Dissipation.inner_ofLevyKernel_self_eq_sum_integral` of a jump operator
  with its symbol, a corollary of `NavierStokes.Hypo.fourier_levyIntegral`. The proof passes
  through the form with Bochner integrals, which is the statement of
  `NavierStokes.Hypo.Dissipation.inner_fractional_eq_integral`.
* **all** `recovers EulerOrdinarySobolev.Evolution.h3_stability`: the `H³` stability of two
  Euler evolutions on `[0, T]`: an initial difference at most `ε > 0` with
  `640 ε e^{3 C T} ≤ 1/2` gives `‖V(t) - U(t)‖_{H³} ≤ 640 ε e^{3 C T}` on `[0, T]`, with `C` the
  stability constant of a bound for the four-word norm of `U`. The statement of that theorem of
  level 6 is proved again from `NavierStokes.Hypo.Flow.h3_stability` with `ρ = 0`.
* **all** `recovers NavierStokes.Hypo.exists_gradient_gt_of_close_datum`: for every datum `A`
  with a finite Euler lifespan `T*` and every `G` there are `0 < S < T*`, a point `x` and
  `ε₀ > 0` such that every smooth divergence-free datum `B` with all derivatives square
  integrable and within `ε₀` of `A` in `H³` has a smooth Euler solution on `[0, S]` with
  `‖∇v(S, x)‖ > G`. The statement of that theorem is proved again from
  `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity` at the coefficient zero and
  `NavierStokes.Hypo.hasEulerEvolution_of_close`.
* **family** `recovers NavierStokes.Hypo.tendsto_dampingExponent_div_scale`: at the scales
  (5.3) with a first stage `J ≥ 1` and a base scale `X > 0`, for `ν, s, t > 0`:
  `ν t K_j^{2s} / x_{j-1} → ∞`. The statement of that theorem is proved again from
  `NavierStokes.Hypo.tendsto_dampingExponent_div_scale_of_loss` at `C = 0`.

## Relations

* `NavierStokes.Hypo.fourier_levyIntegral` (the singular integral of a kernel is a Fourier
  multiplier) implies `NavierStokes.Hypo.Dissipation.inner_fractional_eq_fourierSq` (the
  quadratic form of the fractional Laplacian on the Fourier side), through
  `NavierStokes.Hypo.Dissipation.inner_ofLevyKernel_self_eq_sum_integral` and
  `NavierStokes.Hypo.levySymbol_fracKernel` (the first `recovers`). In the modules
  the quadratic form is proved in `NavierStokes/Hypo/FourierSymbol.lean` through the
  Gagliardo–Fourier identity of the PDE library, and the operator identity in
  `NavierStokes/Hypo/FourierMultiplier.lean`, independently of each other.
* `NavierStokes.Hypo.Flow.h3_stability` generalizes
  `EulerOrdinarySobolev.Evolution.h3_stability` from two Euler evolutions to two flows with
  sources (the second `recovers`).
* `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity` and
  `NavierStokes.Hypo.hasEulerEvolution_of_close` imply
  `NavierStokes.Hypo.exists_gradient_gt_of_close_datum` (the third `recovers`). So at the
  coefficient zero the comparison theorem has flows in its scope, for every datum near `A`.
* `NavierStokes.Hypo.tendsto_dampingExponent_div_shear_mul_scale` implies
  `NavierStokes.Hypo.tendsto_dampingExponent_div_scale`, through
  `NavierStokes.Hypo.tendsto_dampingExponent_div_scale_of_loss` (the fourth `recovers`).
* Inside the modules the other relations are proofs already. The comparison theorems form one
  chain: `NavierStokes.Hypo.Flow.IsDissipative.h3_le_of_residual` is proved from
  `NavierStokes.Hypo.Flow.h3_stability`, and
  `NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual` from it.
  `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity` and
  `NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping` are its corollaries for the Euler
  solution and for the damped flow as the reference.
  `NavierStokes.Hypo.exists_gradient_gt_of_damping_add` and
  `NavierStokes.Hypo.exists_gradient_gt_of_farMassDominates` are corollaries of the second.
  `NavierStokes.Hypo.exists_gradient_gt_of_farMass_le` and
  `NavierStokes.Hypo.exists_gradient_gt_of_small_order` are corollaries of
  `NavierStokes.Hypo.exists_gradient_gt_of_farMassDominates`.
  `NavierStokes.Hypo.exists_gradient_gt_of_small_order_normalized` is a corollary of
  `NavierStokes.Hypo.exists_gradient_gt_of_small_order`.
* `NavierStokes.Hypo.not_exists_flow_of_finiteLifespan` and
  `NavierStokes.Hypo.not_exists_damped_flow` are corollaries of the reduction
  `NavierStokes.Hypo.not_exists_flow_of_stages`.

No module of the folder imports this one.

## What stays open

The four `recovers` restate earlier results on purpose and add no mathematics. The earlier
theorems keep their own proofs in their modules. Three relations are stated in words only.

* For `κ = 0` the damped time is the Euler time (`Euler.dampedTime_zero_left`), so
  `NavierStokes.Hypo.not_exists_flow_of_finiteLifespan` for the damping operator should be the
  case `κ = 0` of `NavierStokes.Hypo.not_exists_damped_flow`. Both are corollaries of
  `NavierStokes.Hypo.not_exists_flow_of_stages`, and neither is derived from the other.
* For `κ = 0` the damped flow is the Euler flow and `T_κ = T*`, so
  `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity` should be the case `κ = 0` of
  `NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping`. Both are proved from
  `NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual`, and neither is derived from the
  other.
* `NavierStokes.Hypo.not_exists_flow_of_finiteLifespan` has the content of
  `EulerOrdinarySobolev.FiniteLifespan.no_endpoint` of level 6, for flows. The statement for
  evolutions is not derived here from the reduction: the premise of the reduction without
  dissipation is proved from the gradient blowup of level 6, and that is proved from the same
  statement.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  EulerOrdinarySobolev Euler.VolterraConvolution Euler.SmoothSobolev Finset
open Euler.PacketSourceScaleChoice (scaleSequence)
open scoped ContDiff Topology

namespace NavierStokes.Hypo

/-! ## The quadratic form of the fractional Laplacian -/

section Fourier

open SobolevSpace.Fractional SobolevSpace.Fractional.GagliardoKernel
open scoped ENNReal FourierTransform

/-- **The quadratic form of the fractional Laplacian from its symbol.** For `0 < s < 1`, a unit
vector `e` of `ℝ³` and a smooth field `A` on `ℝ³` all of whose derivatives are square
integrable: `⟨A, 𝓛ₛA⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} |𝓕Aⱼ(ξ)|² dξ`, with each integral the real value of
`fourierSq 3 s` of the PDE library. Here `𝓛ₛ` is `Dissipation.fractional s` and `J = gagJ 3 s e`.

Why it matters: this is the statement of `Dissipation.inner_fractional_eq_fourierSq`. So the
quadratic form of the fractional Laplacian on the Fourier side follows from the operator
identity `fourier_levyIntegral`: the singular integral of a kernel is a Fourier multiplier.
Proof idea: `Dissipation.inner_ofLevyKernel_self_eq_sum_integral` for the kernel
`|z|^{-(3 + 2s)}`, whose symbol is `(J/2) |ξ|^{2s}` (`levySymbol_fracKernel`): the constant comes
out of the integrals and of the sum. This gives the form with Bochner integrals, which is the
statement of `Dissipation.inner_fractional_eq_integral`. Then `toReal_fourierSq` for each
component. -/
recovers Dissipation.inner_fractional_eq_fourierSq :=
  have link {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
      {e : ℝ^3} (he : ‖e‖ = 1) (A : SmoothL2Field ℝ^3) :
      ⟪A.toLp, ((Dissipation.fractional s hs hs1).op A).toLp⟫_ℝ = gagJ 3 s e / 2 *
        ∑ j, (fourierSq 3 s (𝓕 (componentLp j A.toLp) : L2Space ℂ)).toReal := by
    -- the form with Bochner integrals, the statement of `Dissipation.inner_fractional_eq_integral`
    have step : ⟪A.toLp, ((Dissipation.fractional s hs hs1).op A).toLp⟫_ℝ = gagJ 3 s e / 2 *
        ∑ j, ∫ ξ, ‖ξ‖ ^ (2 * s) * ‖(𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ‖ ^ 2 := by
      -- the quadratic form of the jump operator of the kernel `|z|^{-(3 + 2s)}` with its symbol
      refine (Dissipation.inner_ofLevyKernel_self_eq_sum_integral (fracKernel s)
        (integrable_levyWeight_fracKernel hs hs1) (fracKernel_nonneg s) A).trans ?_
      -- the symbol is `(J/2) |ξ|^{2s}`
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [levySymbol_fracKernel hs he, mul_assoc]
    rw [step]
    exact (congrArg (gagJ 3 s e / 2 * ·) (Finset.sum_congr rfl fun j _ ↦
      toReal_fourierSq s (Lp.aestronglyMeasurable _))).symm
  link

end Fourier

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-! ## The stability estimate of level 6 -/

/-- **`H³` stability of two Euler evolutions.** Let `U` and `V` be Euler evolutions on `[0, T]`,
let `M` bound the four-word norm of the velocity of `U`, and let `C` be the stability constant
of `M`. If the initial difference is at most `ε` in `H³`, with `ε > 0`, and
`640 ε e^{3 C T} ≤ 1/2`, then `‖V(t) - U(t)‖_{H³} ≤ 640 ε e^{3 C T}` on `[0, T]`. The norm is
`tensorNorm 3`.

Why it matters: this is the statement of `EulerOrdinarySobolev.Evolution.h3_stability` of
level 6. So that statement is the case `ρ = 0` of `Flow.h3_stability`, for two flows without
sources.
Proof idea: an Euler evolution is a flow with the source zero (`Flow.ofEvolution`). The
production of the source difference of two such flows is at most zero
(`Flow.IsDissipative.production_sourceDifference_nonpos` with the coefficient zero). -/
recovers EulerOrdinarySobolev.Evolution.h3_stability :=
  have link {T : ℝ} {hT : 0 ≤ T} (U V : Evolution T hT) (M ε : ℝ)
      (hM : ∀ t, WordBound 4 M (U.velocity t)) (hε : 0 < ε)
      (hinit : tensorNorm 3 (U.difference V ⟨0, le_rfl, hT⟩) ≤ ε)
      (hsmall : 640 * ε * Real.exp (3 * stabilityConstant M * T) ≤ 1 / 2) (t : Icc (0 : ℝ) T) :
      tensorNorm 3 (U.difference V t) ≤ 640 * ε * Real.exp (3 * stabilityConstant M * T) := by
    -- the two evolutions as flows: the difference of their sources produces no energy
    have hρ : ∀ r, integerEnergyProduction 3
        ((Flow.ofEvolution U).difference (Flow.ofEvolution V) r)
        ((Flow.ofEvolution U).sourceDifference (Flow.ofEvolution V) r) ≤
          2 * 0 * Real.sqrt
            (wordEnergy 3 ((Flow.ofEvolution U).difference (Flow.ofEvolution V) r)) := by
      intro r
      simpa only [mul_zero, zero_mul] using
        (Flow.ofEvolution_isDissipative U Dissipation.zero).production_sourceDifference_nonpos
          le_rfl (Flow.ofEvolution_isDissipative V Dissipation.zero) r
    -- the stability of flows with `ρ = 0`
    have h := (Flow.ofEvolution U).h3_stability (Flow.ofEvolution V) M ε 0 hM hε le_rfl hρ hinit
      (by linarith [hsmall]) t
    exact h.trans_eq (by ring)
  link

/-! ## The Euler solutions of nearby data -/

/-- **Each finite gradient level of an Euler blowup is reached from every datum near enough.** Let
`A` be a datum with a finite Euler lifespan `T* = L.duration`. For every `G` there are a time
`0 < S < T*`, a point `x` and `ε₀ > 0` such that every smooth divergence-free datum `B` of the
class (all derivatives square integrable) within `ε₀` of `A` in `H³` has a smooth Euler
evolution on `[0, S]`, and the velocity gradient of that evolution at the time `S` and the
point `x` has norm above `G`.

Why it matters: this is the statement of `exists_gradient_gt_of_close_datum`. So that
statement follows from the comparison theorem `exists_gradient_gt_of_small_viscosity` at the
coefficient zero, where the flows in its scope exist: they are the Euler solutions of the
nearby data.
Proof idea: an Euler evolution solves every dissipative equation with the coefficient zero
(`Flow.ofEvolution_isDissipative`), and zero is below every threshold `ν₀`. The Euler solution
of `B` exists on `[0, S]` by `hasEulerEvolution_of_close`. -/
recovers exists_gradient_gt_of_close_datum :=
  have link {A : SmoothL2Field ℝ^3}
      (L : FiniteLifespan A) (G : ℝ) :
      ∃ (S : ℝ) (hS : 0 < S) (_ : S < L.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
        ∀ B : SmoothL2Field ℝ^3, B.toLp ∈ solenoidalSpace → tensorNorm 3 (fieldSub B A) ≤ ε₀ →
          ∃ V : Evolution S hS.le, V.velocity ⟨0, le_rfl, hS.le⟩ = B ∧
            G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
    obtain ⟨S, hS, hSL, x, ε₁, hε₁, hmain⟩ := exists_gradient_gt_of_small_viscosity L G
    -- the coefficient zero is below the threshold of every operator
    obtain ⟨ν₀, hν₀, hν⟩ := hmain Dissipation.zero
    -- the nearby data have Euler solutions on `[0, S]`
    obtain ⟨ε₂, hε₂, hex⟩ := hasEulerEvolution_of_close (L.shorter S hS hSL)
    refine ⟨S, hS, hSL, x, min ε₁ ε₂, lt_min hε₁ hε₂, fun B hB hBA ↦ ?_⟩
    obtain ⟨_, V, hVB⟩ := hex B hB (hBA.trans (min_le_right _ _))
    have h1 : (Flow.ofEvolution V).velocity ⟨0, le_rfl, hS.le⟩ = B := hVB
    exact ⟨V, hVB, hν 0 le_rfl hν₀.le (Flow.ofEvolution V)
      (Flow.ofEvolution_isDissipative V Dissipation.zero)
      (by rw [h1]; exact hBA.trans (min_le_left _ _))⟩
  link

/-! ## The scale limits -/

/-- **The first limit of the scales is the case `C = 0` of the limit with a loss.** At the
scales (5.3) with a first stage `J ≥ 1` and a base scale `X > 0`, for `ν, s, t > 0`: the
damping exponent `ν t K_j^{2s}` of the wavenumber `K_j = k_j/ℓ_j` of the packet of stage
`j = J + n` over the time `t`, divided by the scale parameter `x_{j-1}` of the stage, tends to
infinity.

Why it matters: this is the statement of `tendsto_dampingExponent_div_scale`. So that statement
follows from the limit with the loss of a power of the parent frequency
(`tendsto_dampingExponent_div_scale_of_loss`), and through it from
`tendsto_dampingExponent_div_shear_mul_scale`.
Proof idea: for `C = 0` the wavenumber with a loss is the wavenumber `K_{j+1}`. The limit along
the stages `j + 1` is the limit along all stages. -/
recovers tendsto_dampingExponent_div_scale :=
  have link {J : ℕ} {X : ℝ} (hJ : 1 ≤ J)
      (hX : 0 < X) {ν s t : ℝ} (hν : 0 < ν) (hs : 0 < s) (ht : 0 < t) :
      Tendsto (fun n ↦ dampingExponent ν s t (wavenumber J X n) / scaleSequence J X n)
        atTop atTop := by
    have h := tendsto_dampingExponent_div_scale_of_loss hJ hX hν hs ht 0
    simp only [Real.rpow_zero, div_one] at h
    exact (tendsto_add_atTop_iff_nat
      (f := fun n ↦ dampingExponent ν s t (wavenumber J X n) / scaleSequence J X n) 1).mp h
  link

end NavierStokes.Hypo
