/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.Damped
import NavierStokes.Hypo.TranslateAverage
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Questions.NavierStokes

/-!
# Small order: jump operators whose far mass dominates, and the fractional Laplacian as `s → 0`

## Motivation

Questions `unforced` (from Hou's second question) and `perturbation` (Hou's first question),
thought experiment `hypo` (the order of the dissipation). Does a dissipation of small positive
order keep the finite gradient levels of the Euler blowup when its coefficient is not small?
The theorem of `NavierStokes/Hypo/Vanishing.lean` needs a small coefficient at each order. Here
the order `2s` is small, and the coefficient times the mass of the long jumps of the kernel is
close to a damping constant `κ` that need not be small.

## The idea

The kernel `|z|^{-(3 + 2s)}` of the fractional Laplacian has the mass `2π/s` on the jumps of
length at least one. As `s → 0+` this mass grows without bound, while the kernel stays at most
one on those jumps and its second moment on the shorter jumps stays bounded. A jump operator
splits into three parts: the short jumps, which are bounded by the second moment times two
derivatives of the field; the mass of the long jumps times the identity; and an average of
translates of the field over the long jumps. When the far mass dominates, the first part is
small against the second. The third is small as well, because the long jumps divided by their
mass are probability densities whose suprema tend to zero, and such averages tend to zero on
compact sets of `L²` (`NavierStokes/Hypo/TranslateAverage.lean`). So the operator divided by
its far mass tends to the identity along compact families of smooth fields, and the
hypodissipative equation

`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛ₛv`, `div v = 0`, with `ν` close to `κ s/(2π)`,

is close to the Euler equations with the damping `κ`. Here `𝓛ₛ` is the singular integral of the
kernel `|z|^{-(3 + 2s)}` on `ℝ³`, `0 < s < 1` (`Dissipation.fractional` of
`NavierStokes/Hypo/FracLaplacian.lean`: the fractional Laplacian with the exponent `s`, of
order `2s`, without its normalizing constant). Let `A` be a datum with a finite Euler lifespan
`T*`, and `0 ≤ κ`, `κ T* < 1`. Then the Euler solution from `A`, after a change of time and a
change of amplitude, solves the damped equation from `A`; its gradient exceeds every bound
before the time `T_κ = dampedTime κ T*`, and no solution of the damped equation from `A` exists
on `[0, T_κ]` (`NavierStokes/Hypo/Damped.lean`). The comparison with the damped flow as the
reference carries each finite gradient level over to the solutions of the equations of small
order: for every `G`, the solutions of these equations with sufficiently small exponent `s`,
from data that are close to `A` in `H³`, that exist on a certain interval `[0, S]`, have a
gradient above `G` at the time `S` and a certain point. The exponent below which this holds
depends on `G`.

The module has two layers. The first is proved for a family of kernels along a filter, and the
second is the case of the fractional kernel. For a kernel `k` with
`∫ |k(z)| min(1, |z|²) dz < ∞` let `𝓛` be the singular integral
`½ ∫ k(z) (2u - u(· + z) - u(· - z)) dz` of `NavierStokes/Hypo/FracLaplacian.lean`,
`m = ∫_{|z| ≥ 1} k(z) dz` the far mass (`farMass`), `n = ∫_{|z| < 1} k(z) |z|² dz` the near moment
(`nearMoment`) and `q` the symmetrized kernel on the jumps of length at least one (`farKernel`).

* `levyIntegral_of_integrable` (of `NavierStokes/Hypo/FracLaplacian.lean`): for an integrable
  kernel, `𝓛u = (∫ k) u - ∫ ½ (k(z) + k(-z)) u(· + z) dz` for every `u` in `L²`.
* `norm_levyIntegral_le_of_moment`: `‖𝓛A‖₂ ≤ ½ (∫ |k(z)| |z|² dz) ‖∇²A‖₂` for a smooth field `A`,
  when `∫ |k(z)| |z|² dz < ∞`.
* `levyIntegral_eq_near_add_far`: `𝓛A = 𝓛_{<1}A + m A - ∫ q(z) A(· + z) dz`, with `𝓛_{<1}` the
  singular integral of the kernel restricted to the jumps shorter than one.
* `norm_smul_levyIntegral_sub_smul_le`: for `k ≥ 0` and real `ν`, `κ`,
  `‖ν 𝓛A - κ A‖₂ ≤ |ν| (n/2) ‖∇²A‖₂ + |ν m - κ| ‖A‖₂ + |ν| ‖∫ q(z) A(· + z) dz‖₂`.
* `eventually_norm_smul_levyIntegral_sub_le`: for a set of smooth fields that is bounded in the
  norms `‖B‖₂`, `‖∇²B‖₂` and totally bounded in `L²`, and every `η > 0`, there is `γ > 0`, the
  same for all families whose far mass dominates, such that eventually `‖ν 𝓛ᵢB - κ B‖₂ ≤ η` on
  the set whenever `|ν m i - κ| ≤ γ`. Along such a family the densities `q i / m i` have mass
  one and essential suprema that tend to zero, so the last term of the bound above is small by
  the averages of translates.
* The kernel `|z|^{-(3 + 2s)}` has far mass `2π/s` for `s > 0` (`farMass_fracKernel`) and near
  moment `2π/(1 - s)` for `s < 1` (`nearMoment_fracKernel`), and it is at most one on `|z| ≥ 1`
  (`fracKernel_le_one`): its far mass dominates as `s → 0+` (`farMassDominates_fracKernel`).

## Main results

* **definition** `NavierStokes.Hypo.FarMassDominates`: a family of kernels `k i` on `ℝ³` along a
  filter `l` whose far mass dominates. Eventually the kernels are nonnegative with integrable
  Lévy weight and positive far mass `m i`; `k i ≤ b i` almost everywhere on `|z| ≥ 1` with
  `b i / m i → 0`; and `n i / m i → 0`. The far mass need not tend to infinity.
* **general lemma** `NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_le`: for every path `A` of
  smooth fields over a compact space whose jets are continuous in `L²`, every order `m` of
  derivatives, every real `κ` and every `η > 0` there is a tolerance `γ > 0` such that for
  every family of kernels whose far mass dominates: eventually
  `√E_m(ν 𝓛ᵢA(t) - κ A(t)) ≤ η` at every `t` whenever `|ν m i - κ| ≤ γ`. The tolerance does not
  depend on the family; how far along the family the estimate holds does.
* **general lemma** `NavierStokes.Hypo.eventually_sqrt_wordEnergy_fractional_sub_le`: the fractional
  Laplacian divided by the mass of its long jumps tends to the identity as the exponent tends
  to zero. For every such path `A`, every order `m` and every `η > 0`: for all sufficiently
  small `s > 0`, `√E_m((s/(2π)) 𝓛ₛA(t) - A(t)) ≤ η` at every `t`. The convergence is uniform on
  the path, for each `m`; it is not a statement about arbitrary elements of `L²`, and not a
  convergence in an operator norm.
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_farMassDominates`: for every datum `A` with a
  finite Euler lifespan `T*`, `0 ≤ κ` with `κ T* < 1` and every `G` there are a time
  `0 < S < T_κ`, a point `x` and `γ₀, ε₀ > 0` such that for every family whose far mass
  dominates: eventually, for `ν ≥ 0` with `|ν m i - κ| ≤ γ₀`, every solution on `[0, S]` of
  `∂ₜv + (v · ∇)v + ∇p = -ν 𝓛ᵢv` from a datum within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`.
  `S`, `x`, `γ₀` and `ε₀` are chosen before the family.
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_farMass_le`: the same without a filter.
  There is also `δ₀ > 0` such that the conclusion holds for every single kernel `k ≥ 0` with
  integrable Lévy weight and far mass `m > 0`, with `k ≤ δ₀ m` almost everywhere on `|z| ≥ 1`
  and near moment at most `δ₀ m`, and every `ν ≥ 0` with `|ν m - κ| ≤ γ₀`. The thresholds do not
  depend on the kernel. The existence of the solution is not asserted.
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_small_order`: small order, with the
  coefficient scaled by the mass of the long jumps. For every datum `A` with a finite Euler
  lifespan `T*`, `0 ≤ κ` with `κ T* < 1` and every `G` there are a time `0 < S < T_κ`, a point
  `x` and `s₀, γ₀, ε₀ > 0`, `s₀ ≤ 1/2`, such that for every `0 < s ≤ s₀` and every `ν ≥ 0` with
  `|ν - κ s/(2π)| ≤ γ₀ s`, every solution on `[0, S]` of `∂ₜv + (v · ∇)v + ∇p = -ν 𝓛ₛv` from a
  datum within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. All of `S`, `x`, `s₀`, `γ₀`, `ε₀` are
  chosen before `s`, `ν` and the solution; they depend on `G`. The existence of the solution is
  not asserted, and this is not a blowup theorem.
* **family** `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_order`: the case of the datum
  of level 6, with `0 ≤ κ < 1`. One reference datum, with the family of the data near it.

## Relations

Used here: the singular integral `NavierStokes.Hypo.levyIntegral` with
`NavierStokes.Hypo.levyIntegral_of_integrable` and `NavierStokes.Hypo.norm_secondDifference_le`,
and the operators `NavierStokes.Hypo.Dissipation.ofLevyKernel` and
`NavierStokes.Hypo.Dissipation.fractional` (`NavierStokes/Hypo/FracLaplacian.lean`); the
averages of translates `NavierStokes.Hypo.eventually_norm_integral_smul_translation_le`
(`NavierStokes/Hypo/TranslateAverage.lean`); the comparison with the damped flow
`NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping` (`NavierStokes/Hypo/Damped.lean`),
which is `NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual`
(`NavierStokes/Hypo/Vanishing.lean`) with the damped flow as the reference.

Inside the module the links are proofs:

* `NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_le` is
  `NavierStokes.Hypo.eventually_norm_smul_levyIntegral_sub_le` for the word derivatives along
  the path. Its case `κ = 1`, `ν = 1/m i` is
  `NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_sub_le`: the operators `𝓛ᵢ/m i` tend to the
  identity. `NavierStokes.Hypo.eventually_sqrt_wordEnergy_fractional_sub_le` is that statement
  for the fractional kernels (`NavierStokes.Hypo.farMassDominates_fracKernel`).
* `NavierStokes.Hypo.exists_gradient_gt_of_farMassDominates` is
  `NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping` with
  `NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_le` along the damped flow: the residual of
  the damped flow in the equation of the jump operator is `ν 𝓛ᵢw - κ w`.
* `NavierStokes.Hypo.exists_gradient_gt_of_farMass_le` and
  `NavierStokes.Hypo.exists_gradient_gt_of_small_order` are corollaries of
  `NavierStokes.Hypo.exists_gradient_gt_of_farMassDominates`: the first by
  `NavierStokes.Hypo.exists_forall_of_farMassDominates` (a contradiction argument along a
  sequence of kernels), the second for the family of the fractional kernels.
  `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_order` is a corollary of the second.

Compared with `NavierStokes.Hypo.exists_gradient_gt_of_small_viscosity`: that theorem takes any
dissipation operator and a small coefficient. Here the coefficient times the far mass is close
to `κ`. For `κ = 0` the window is `0 ≤ ν ≤ γ₀ s`, and `T_κ = T*`.

Used later: `NavierStokes/Hypo/Normalization.lean` proves the remark below on the constant,
with `Cₛ = fracConstant s` and `(-Δ)^s` given on the smooth fields by its symbol `(2π|ξ|)^{2s}`,
and states the theorem with a fixed window `|μ - κ| ≤ γ₁`
(`NavierStokes.Hypo.exists_gradient_gt_of_small_order_normalized`, a corollary of
`NavierStokes.Hypo.exists_gradient_gt_of_small_order`). It also uses
`NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_le` and
`NavierStokes.Hypo.farMassDominates_fracKernel`, for the limit of the operator and of the
constant.

Remark. `𝓛ₛ = Cₛ (-Δ)^s` with a positive constant `Cₛ`, and `aₛ = s Cₛ/(2π) → 1` as `s → 0`. In
terms of `(-Δ)^s` the equation above has the coefficient `μ = ν Cₛ`, and the window
`|ν - κ s/(2π)| ≤ γ₀ s` is exactly `|μ - κ aₛ| ≤ 2π γ₀ aₛ`: a coefficient in a window around
`κ aₛ`, which contains the fixed number `κ` once `s` is small. In Lean the coefficient `ν` is
close to `κ s/(2π)` and tends to zero with `s`; the fixed number is `κ`, the target value of the
coefficient times the mass of the long jumps. This file does not use the remark.

## What stays open

* No theorem of this file constructs a solution of an equation with a dissipation of positive
  order and `ν > 0`, and none proves that such a solution blows up. The theorems on gradient
  levels are comparison estimates for solutions (flows in the sense of
  `NavierStokes/Hypo/Flow.lean`) that are given on a specified interval: the solution must
  exist up to the time `S`, and its datum must be close to `A` in `H³`.
* No rate is proved. The thresholds `s₀`, `γ₀`, `ε₀` and the time `S` depend on `G` and are not
  computed; `s₀` comes from a compactness argument on the path of the damped flow, and the
  threshold `δ₀` for single kernels from a proof by contradiction. So no fixed positive
  exponent is shown to reach every gradient level.
* The convergence of `(s/(2π)) 𝓛ₛ` to the identity is not proved in any operator norm. What is
  proved is the convergence in the word energies along compact families of smooth fields.
* This file does not prove the identification of `𝓛ₛ` with `Cₛ (-Δ)^s` or the limit
  `s Cₛ → 2π`. They are in `NavierStokes/Hypo/FourierMultiplier.lean` (the operator, on the
  smooth fields) and `NavierStokes/Hypo/Normalization.lean` (the limit). The closed form
  `Cₛ = π^{3/2} |Γ(-s)| / (4^s Γ(3/2 + s))` is on paper only.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573, Section 4: the asymptotics of the normalizing
  constant and the limit of `(-Δ)^s u` as `s → 0` for smooth compactly supported `u`.
* V. Maz'ya and T. Shaposhnikova, *On the Bourgain, Brezis, and Mironescu theorem concerning
  limiting embeddings of fractional Sobolev spaces*, J. Funct. Anal. 195 (2002), 230–238: the
  limit of the fractional seminorms as `s → 0`.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev Metric
open Euler (dampedTime)
open scoped Topology Real

namespace NavierStokes.Hypo

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-! ### Singular integrals: restriction of the kernel, the second moment -/

section Levy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Lévy weight of the restriction of a kernel to a set is the restriction of the weight. -/
theorem levyWeight_indicator (s : Set ℝ^3) (k : ℝ^3 → ℝ) :
    levyWeight (s.indicator k) = s.indicator (levyWeight k) := by
  funext z
  by_cases hz : z ∈ s
  · rw [levyWeight, indicator_of_mem hz, indicator_of_mem hz, levyWeight]
  · rw [levyWeight, indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]

/-- The complement of the open unit ball is the set of the jumps of length at least one. -/
private theorem mem_compl_ball_one {z : ℝ^3} : z ∈ (ball (0 : ℝ^3) 1)ᶜ ↔ 1 ≤ ‖z‖ := by
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt]

/-- A kernel with integrable Lévy weight is integrable on the jumps of length at least one. -/
theorem integrableOn_compl_ball_of_levyWeight {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    IntegrableOn k (ball (0 : ℝ^3) 1)ᶜ := by
  refine hk.integrableOn.congr_fun (fun z hz ↦ ?_) measurableSet_ball.compl
  change k z * min 1 (‖z‖ ^ 2) = k z
  rw [min_eq_left (one_le_pow₀ (mem_compl_ball_one.mp hz)), mul_one]

/-- A kernel with integrable Lévy weight has a finite second moment on the jumps shorter than
one. -/
theorem integrableOn_ball_of_levyWeight {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    IntegrableOn (fun z ↦ k z * ‖z‖ ^ 2) (ball (0 : ℝ^3) 1) := by
  refine hk.integrableOn.congr_fun (fun z hz ↦ ?_) measurableSet_ball
  change k z * min 1 (‖z‖ ^ 2) = k z * ‖z‖ ^ 2
  rw [min_eq_right (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)]

/-- For a kernel with integrable Lévy weight and a measurable set `s` of jumps, the singular
integral of a smooth field is the sum of the singular integrals of the kernel restricted to `s`
and to the complement of `s`. -/
theorem levyIntegral_indicator_add_compl {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    {s : Set ℝ^3} (hs : MeasurableSet s) (A : SmoothL2Field V) :
    levyIntegral (s.indicator k) A.toLp + levyIntegral (sᶜ.indicator k) A.toLp =
      levyIntegral k A.toLp := by
  have h1 : Integrable (levyWeight (s.indicator k)) := by
    rw [levyWeight_indicator]
    exact hk.indicator hs
  have h2 : Integrable (levyWeight (sᶜ.indicator k)) := by
    rw [levyWeight_indicator]
    exact hk.indicator hs.compl
  rw [levyIntegral, levyIntegral, levyIntegral,
    ← integral_add (levyIntegrand_integrable h1 A) (levyIntegrand_integrable h2 A)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change levyIntegrand (s.indicator k) A.toLp z + levyIntegrand (sᶜ.indicator k) A.toLp z =
    levyIntegrand k A.toLp z
  rw [levyIntegrand, levyIntegrand, levyIntegrand, ← add_smul, ← add_div,
    indicator_self_add_compl_apply]

/-- **The second moment bounds the singular integral.** For a kernel `k` with
`∫ |k(z)| |z|² dz < ∞` and a smooth field `A`: `‖𝓛A‖₂ ≤ ½ (∫ |k(z)| |z|² dz) ‖∇²A‖₂`. -/
theorem norm_levyIntegral_le_of_moment {k : ℝ^3 → ℝ} (hk : Integrable fun z ↦ k z * ‖z‖ ^ 2)
    (A : SmoothL2Field V) :
    ‖levyIntegral k A.toLp‖ ≤ (∫ z, |k z| * ‖z‖ ^ 2) / 2 * ‖A.derivative.derivative.toLp‖ := by
  have hg : Integrable
      (fun z : ℝ^3 ↦ |k z| * ‖z‖ ^ 2 * (‖A.derivative.derivative.toLp‖ / 2)) := by
    refine (hk.norm.mul_const (‖A.derivative.derivative.toLp‖ / 2)).congr
      (Eventually.of_forall fun z ↦ ?_)
    change ‖k z * ‖z‖ ^ 2‖ * _ = |k z| * ‖z‖ ^ 2 * _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  have hle (z : ℝ^3) : ‖levyIntegrand k A.toLp z‖ ≤
      |k z| * ‖z‖ ^ 2 * (‖A.derivative.derivative.toLp‖ / 2) := by
    rw [levyIntegrand, norm_smul, norm_div, Real.norm_two, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_secondDifference_le A z)
      (div_nonneg (abs_nonneg (k z)) zero_le_two)).trans_eq (by ring)
  have h := norm_integral_le_of_norm_le hg (Eventually.of_forall hle)
  rw [integral_mul_const] at h
  exact h.trans_eq (by ring)

end Levy

/-! ### The far mass, the near moment and the long jumps of a kernel -/

/-- The mass of a kernel on the jumps of length at least one: `∫_{|z| ≥ 1} k(z) dz`, a Bochner
integral (zero by convention when `k` is not integrable there; a kernel with integrable Lévy
weight is). -/
def farMass (k : ℝ^3 → ℝ) : ℝ := ∫ z in (ball (0 : ℝ^3) 1)ᶜ, k z

/-- The second moment of a kernel on the jumps shorter than one: `∫_{|z| < 1} k(z) |z|² dz`, a
Bochner integral (zero by convention when the integrand is not integrable there; for a kernel
with integrable Lévy weight it is). -/
def nearMoment (k : ℝ^3 → ℝ) : ℝ := ∫ z in ball (0 : ℝ^3) 1, k z * ‖z‖ ^ 2

/-- The symmetrized long jumps of a kernel: `½ (k(z) + k(-z))` for `|z| ≥ 1`, zero for
`|z| < 1`. -/
def farKernel (k : ℝ^3 → ℝ) : ℝ^3 → ℝ :=
  (ball (0 : ℝ^3) 1)ᶜ.indicator fun z ↦ (k z + k (-z)) / 2

/-- The symmetrized long jumps are the symmetrization of the kernel cut off below length one. -/
theorem farKernel_eq (k : ℝ^3 → ℝ) (z : ℝ^3) : farKernel k z =
    ((ball (0 : ℝ^3) 1)ᶜ.indicator k z + (ball (0 : ℝ^3) 1)ᶜ.indicator k (-z)) / 2 := by
  have hneg : -z ∈ (ball (0 : ℝ^3) 1)ᶜ ↔ z ∈ (ball (0 : ℝ^3) 1)ᶜ := by
    rw [mem_compl_ball_one, mem_compl_ball_one, norm_neg]
  by_cases hz : z ∈ (ball (0 : ℝ^3) 1)ᶜ
  · rw [farKernel, indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem (hneg.mpr hz)]
  · rw [farKernel, indicator_of_notMem hz, indicator_of_notMem hz,
      indicator_of_notMem fun h ↦ hz (hneg.mp h), add_zero, zero_div]

/-- The long jumps of a nonnegative kernel are nonnegative. -/
theorem farKernel_nonneg {k : ℝ^3 → ℝ} (hk0 : ∀ z, 0 ≤ k z) (z : ℝ^3) : 0 ≤ farKernel k z :=
  indicator_nonneg (fun y _ ↦ div_nonneg (add_nonneg (hk0 y) (hk0 (-y))) zero_le_two) z

/-- The long jumps of a nonnegative kernel that is at most `b` at almost every jump of length at
least one are at most `b` almost everywhere. -/
theorem ae_farKernel_le {k : ℝ^3 → ℝ} {b : ℝ} (hk0 : ∀ z, 0 ≤ k z)
    (hb : ∀ᵐ z, 1 ≤ ‖z‖ → k z ≤ b) : ∀ᵐ z, farKernel k z ≤ b := by
  have hneg : ∀ᵐ z : ℝ^3, 1 ≤ ‖-z‖ → k (-z) ≤ b :=
    (Measure.measurePreserving_neg (volume : Measure ℝ^3)).quasiMeasurePreserving.ae hb
  have hfreq : ∃ᵐ z : ℝ^3, 1 ≤ ‖z‖ := by
    obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ (ℝ^3) 1
    have hopen : IsOpen {z : ℝ^3 | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hsub : {z : ℝ^3 | 1 < ‖z‖} ⊆ {z : ℝ^3 | 1 ≤ ‖z‖} :=
      ofPred_subset_ofPred.mpr fun z hz ↦ hz.le
    exact frequently_ae_iff.mpr
      (measure_pos_of_superset hsub (hopen.measure_pos volume ⟨y, hy⟩).ne').ne'
  obtain ⟨y, hy1, hy2⟩ := (hfreq.and_eventually hb).exists
  have hb0 : 0 ≤ b := (hk0 y).trans (hy2 hy1)
  filter_upwards [hb, hneg] with z h1 h2
  by_cases hz : z ∈ (ball (0 : ℝ^3) 1)ᶜ
  · have hz1 : 1 ≤ ‖z‖ := mem_compl_ball_one.mp hz
    rw [farKernel, indicator_of_mem hz]
    have h3 := h1 hz1
    have h4 := h2 (by rwa [norm_neg])
    linarith
  · rwa [farKernel, indicator_of_notMem hz]

/-- The second moment on the short jumps of a nonnegative kernel is nonnegative. -/
theorem nearMoment_nonneg {k : ℝ^3 → ℝ} (hk0 : ∀ z, 0 ≤ k z) : 0 ≤ nearMoment k :=
  setIntegral_nonneg measurableSet_ball fun z _ ↦ mul_nonneg (hk0 z) (sq_nonneg _)

/-- A kernel with integrable Lévy weight, cut off below length one, is integrable. -/
private theorem integrable_indicator_compl_ball {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    Integrable ((ball (0 : ℝ^3) 1)ᶜ.indicator k) :=
  (integrable_indicator_iff measurableSet_ball.compl).mpr
    (integrableOn_compl_ball_of_levyWeight hk)

/-- The long jumps of a kernel with integrable Lévy weight are integrable. -/
theorem integrable_farKernel {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    Integrable (farKernel k) :=
  (((integrable_indicator_compl_ball hk).add
    (integrable_indicator_compl_ball hk).comp_neg).div_const 2).congr
      (Eventually.of_forall fun z ↦ (farKernel_eq k z).symm)

/-- The integral of the long jumps of a kernel with integrable Lévy weight is its far mass. -/
theorem integral_farKernel {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    ∫ z, farKernel k z = farMass k := by
  have hq := integrable_indicator_compl_ball hk
  have h1 : ∫ z, (ball (0 : ℝ^3) 1)ᶜ.indicator k (-z) = ∫ z, (ball (0 : ℝ^3) 1)ᶜ.indicator k z :=
    integral_neg_eq_self _ volume
  simp only [farKernel_eq]
  rw [integral_div, integral_add hq hq.comp_neg, h1, integral_indicator measurableSet_ball.compl,
    farMass]
  ring

section Decomposition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The singular integral as short jumps, far mass and an average of translates.** For a
kernel `k` with integrable Lévy weight and a smooth field `A`:
`𝓛A = 𝓛_{<1} A + m A - ∫ q(z) A(· + z) dz`, where `𝓛_{<1}` is the singular integral of the
kernel restricted to the jumps shorter than one, `m` the far mass and `q` the symmetrized long
jumps of `k`. -/
theorem levyIntegral_eq_near_add_far {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (A : SmoothL2Field V) :
    levyIntegral k A.toLp = levyIntegral ((ball (0 : ℝ^3) 1).indicator k) A.toLp +
      (farMass k • A.toLp - ∫ z, farKernel k z • translation z A.toLp) := by
  rw [← levyIntegral_indicator_add_compl hk measurableSet_ball A,
    levyIntegral_of_integrable (integrable_indicator_compl_ball hk),
    integral_indicator measurableSet_ball.compl, farMass]
  simp only [farKernel_eq]

/-- **The singular integral against a multiple of the identity.** For a kernel `k ≥ 0` with
integrable Lévy weight, a smooth field `A` and real `ν`, `κ`:
`‖ν 𝓛A - κ A‖₂ ≤ |ν| (n/2) ‖∇²A‖₂ + |ν m - κ| ‖A‖₂ + |ν| ‖∫ q(z) A(· + z) dz‖₂`, with `n` the
near moment, `m` the far mass and `q` the symmetrized long jumps of `k`. -/
theorem norm_smul_levyIntegral_sub_smul_le {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) (A : SmoothL2Field V) (ν κ : ℝ) :
    ‖ν • levyIntegral k A.toLp - κ • A.toLp‖ ≤
      |ν| * (nearMoment k / 2 * ‖A.derivative.derivative.toLp‖) +
        |ν * farMass k - κ| * ‖A.toLp‖ +
          |ν| * ‖∫ z, farKernel k z • translation z A.toLp‖ := by
  -- the short jumps, by the second moment
  have hri : Integrable (fun z ↦ (ball (0 : ℝ^3) 1).indicator k z * ‖z‖ ^ 2) :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_ball_of_levyWeight hk)).congr
        (Eventually.of_forall fun z ↦ indicator_mul_left _ _ _)
  have hmom : ∫ z, |(ball (0 : ℝ^3) 1).indicator k z| * ‖z‖ ^ 2 = nearMoment k := by
    rw [nearMoment, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℝ^3) 1
    · simp only [indicator_of_mem hz, abs_of_nonneg (hk0 z)]
    · simp only [indicator_of_notMem hz, abs_zero, zero_mul]
  have hN := norm_levyIntegral_le_of_moment hri A
  rw [hmom] at hN
  rw [levyIntegral_eq_near_add_far hk A]
  set N := levyIntegral ((ball (0 : ℝ^3) 1).indicator k) A.toLp
  set Q := ∫ z, farKernel k z • translation z A.toLp
  have he : ν • (N + (farMass k • A.toLp - Q)) - κ • A.toLp =
      ν • N + (ν * farMass k - κ) • A.toLp - ν • Q := by module
  rw [he]
  calc ‖ν • N + (ν * farMass k - κ) • A.toLp - ν • Q‖
      ≤ ‖ν • N‖ + ‖(ν * farMass k - κ) • A.toLp‖ + ‖ν • Q‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |ν| * ‖N‖ + |ν * farMass k - κ| * ‖A.toLp‖ + |ν| * ‖Q‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ |ν| * (nearMoment k / 2 * ‖A.derivative.derivative.toLp‖) +
          |ν * farMass k - κ| * ‖A.toLp‖ + |ν| * ‖Q‖ := by
        have := mul_le_mul_of_nonneg_left hN (abs_nonneg ν)
        linarith

end Decomposition

/-! ### Jump operators whose far mass dominates tend to multiples of the identity -/

universe u

/-- A family of kernels `k i` on `ℝ³` along a filter **whose far mass dominates**. Eventually
the kernels are nonnegative with integrable Lévy weight and positive far mass `m i`, and the
essential supremum of the kernel on the jumps of length at least one and the second moment on
the shorter jumps are small against the far mass: `k i ≤ b i` almost everywhere on `|z| ≥ 1`
with `b i / m i → 0`, and `n i / m i → 0` for the near moment `n i`. The kernels
`|z|^{-(3 + 2s)}` as `s → 0+` are such a family (`farMassDominates_fracKernel`). -/
structure FarMassDominates {ι : Type*} (l : Filter ι) (k : ι → ℝ^3 → ℝ) : Prop where
  /-- Eventually the Lévy weight is integrable. -/
  integrable : ∀ᶠ i in l, Integrable (levyWeight (k i))
  /-- Eventually the kernel is nonnegative. -/
  nonneg : ∀ᶠ i in l, ∀ z, 0 ≤ k i z
  /-- Eventually the far mass is positive. -/
  farMass_pos : ∀ᶠ i in l, 0 < farMass (k i)
  /-- On almost all jumps of length at least one the kernel is small against the far mass. -/
  far_le : ∃ b : ι → ℝ, (∀ᶠ i in l, ∀ᵐ z, 1 ≤ ‖z‖ → k i z ≤ b i) ∧
    Tendsto (fun i ↦ b i / farMass (k i)) l (𝓝 0)
  /-- The near moment is small against the far mass. -/
  near : Tendsto (fun i ↦ nearMoment (k i) / farMass (k i)) l (𝓝 0)

/-- **Jump operators whose far mass dominates against a multiple of the identity.** Let `𝒮` be
a set of smooth fields `B` with `‖B‖₂ ≤ C` and `‖∇²B‖₂ ≤ C` whose `L²` classes form a totally
bounded set. Then for every real `κ` and every `η > 0` there is `γ > 0` such that for every
family of kernels `k i` on `ℝ³` along a filter `l` whose far mass `m i` dominates
(`FarMassDominates`): eventually, for every real `ν` with `|ν m i - κ| ≤ γ` and every `B` in
`𝒮`, `‖ν 𝓛ᵢB - κ B‖₂ ≤ η`, with `𝓛ᵢ` the singular integral of `k i`. The threshold `γ` does not
depend on the family; how far along the filter the estimate holds does. -/
theorem eventually_norm_smul_levyIntegral_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {𝒮 : Set (SmoothL2Field H)} {C : ℝ}
    (hC : ∀ B ∈ 𝒮, ‖B.toLp‖ ≤ C ∧ ‖B.derivative.derivative.toLp‖ ≤ C)
    (hs : TotallyBounded ((fun B : SmoothL2Field H ↦ B.toLp) '' 𝒮)) (κ : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ γ > 0, ∀ {ι : Type u} {l : Filter ι} {k : ι → ℝ^3 → ℝ}, FarMassDominates l k →
      ∀ᶠ i in l, ∀ ν : ℝ, |ν * farMass (k i) - κ| ≤ γ →
        ∀ B ∈ 𝒮, ‖ν • levyIntegral (k i) B.toLp - κ • B.toLp‖ ≤ η := by
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · exact ⟨1, one_pos, fun _ ↦ Eventually.of_forall fun i ν _ B hB ↦
      absurd hB (notMem_empty B)⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC B₀ hB₀).1
  -- the tolerance `γ ≤ 1` with `γ C ≤ η/3`; it does not depend on the family
  set γ := min 1 (η / (3 * (C + 1)))
  have hγpos : 0 < γ := lt_min one_pos (by positivity)
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγC : γ * C ≤ η / 3 := by
    have h1 : γ * C ≤ η / (3 * (C + 1)) * C :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
    have h2 : η / (3 * (C + 1)) * C ≤ η / 3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h1.trans h2
  refine ⟨γ, hγpos, fun {ι l k} hfam ↦ ?_⟩
  obtain ⟨hk, hk0, hM, ⟨b, hb, hbM⟩, hnM⟩ := hfam
  -- the normalized long jumps: densities of mass one whose suprema tend to zero
  have hp1 : ∀ᶠ i in l, Integrable (fun z ↦ farKernel (k i) z / farMass (k i)) := by
    filter_upwards [hk] with i hki using (integrable_farKernel hki).div_const _
  have hp2 : ∀ᶠ i in l, ∀ᵐ z, |farKernel (k i) z / farMass (k i)| ≤ b i / farMass (k i) := by
    filter_upwards [hk0, hb, hM] with i hk0i hbi hMi
    filter_upwards [ae_farKernel_le hk0i hbi] with z hz
    rw [abs_of_nonneg (div_nonneg (farKernel_nonneg hk0i z) hMi.le)]
    exact div_le_div_of_nonneg_right hz hMi.le
  have hp3 : ∀ᶠ i in l, ∫ z, |farKernel (k i) z / farMass (k i)| ≤ 1 := by
    filter_upwards [hk, hk0, hM] with i hki hk0i hMi
    have habs (z : ℝ^3) :
        |farKernel (k i) z / farMass (k i)| = farKernel (k i) z / farMass (k i) :=
      abs_of_nonneg (div_nonneg (farKernel_nonneg hk0i z) hMi.le)
    simp only [habs]
    rw [integral_div, integral_farKernel hki, div_self hMi.ne']
  -- so their averages of translates are eventually small on the totally bounded set
  have hav := eventually_norm_integral_smul_translation_le
    (p := fun i z ↦ farKernel (k i) z / farMass (k i)) hp1 hp2 hp3 hbM hs
    (η := η / (3 * (|κ| + 1))) (by positivity)
  -- the near moment is eventually small against the far mass
  have hnear : ∀ᶠ i in l,
      nearMoment (k i) / farMass (k i) * ((|κ| + 1) * ((C + 1) / 2)) < η / 3 := by
    have h := hnM.mul_const ((|κ| + 1) * ((C + 1) / 2))
    rw [zero_mul] at h
    exact h.eventually_lt_const (by positivity)
  filter_upwards [hk, hk0, hM, hav, hnear] with i hki hk0i hMi havi hneari ν hν B hB
  obtain ⟨hB0, hB2⟩ := hC B hB
  have hest := norm_smul_levyIntegral_sub_smul_le hki hk0i B ν κ
  set M := farMass (k i)
  set n := nearMoment (k i)
  have hn0 : 0 ≤ n := nearMoment_nonneg hk0i
  have hρ0 : 0 ≤ n / M := div_nonneg hn0 hMi.le
  -- `|ν| m ≤ |κ| + 1`
  have hνM : |ν| * M ≤ |κ| + 1 := by
    have h1 := abs_add_le (ν * M - κ) κ
    rw [sub_add_cancel, abs_mul, abs_of_pos hMi] at h1
    linarith
  -- the average over the long jumps is the far mass times the average with the density
  have hQ : ∫ z, farKernel (k i) z • translation z B.toLp =
      M • ∫ z, (farKernel (k i) z / M) • translation z B.toLp := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hc : M * (farKernel (k i) z / M) = farKernel (k i) z := by field_simp
    change farKernel (k i) z • translation z B.toLp =
      M • ((farKernel (k i) z / M) • translation z B.toLp)
    rw [smul_smul, hc]
  have hP := havi B.toLp (mem_image_of_mem _ hB)
  rw [hQ, norm_smul, Real.norm_of_nonneg hMi.le] at hest
  refine hest.trans ?_
  -- each of the three terms of the bound is at most `η/3`
  have ht1 : |ν| * (n / 2 * ‖B.derivative.derivative.toLp‖) ≤
      (|κ| + 1) * (n / M * ((C + 1) / 2)) := by
    have he : |ν| * (n / 2 * ‖B.derivative.derivative.toLp‖) =
        |ν| * M * (n / M * (‖B.derivative.derivative.toLp‖ / 2)) := by
      field_simp
    rw [he]
    exact mul_le_mul hνM (mul_le_mul_of_nonneg_left (by linarith) hρ0) (by positivity)
      (by positivity)
  have ht2 : |ν * M - κ| * ‖B.toLp‖ ≤ γ * C := mul_le_mul hν hB0 (norm_nonneg _) hγpos.le
  have ht3 : |ν| * (M * ‖∫ z, (farKernel (k i) z / M) • translation z B.toLp‖) ≤
      (|κ| + 1) * (η / (3 * (|κ| + 1))) := by
    rw [← mul_assoc]
    exact mul_le_mul hνM hP (norm_nonneg _) (by positivity)
  have he3 : (|κ| + 1) * (η / (3 * (|κ| + 1))) = η / 3 := by field_simp
  have he1 : (|κ| + 1) * (n / M * ((C + 1) / 2)) = n / M * ((|κ| + 1) * ((C + 1) / 2)) := by
    ring
  linarith

/-! ### Word energies along a path -/

/-- There is at least one word: `1 ≤ wordCount m`. -/
theorem one_le_wordCount (m : ℕ) : 1 ≤ wordCount m := by
  have h := Finset.single_le_sum (f := fun n : ℕ ↦ (3 : ℝ) ^ n) (fun n _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos m))
  unfold wordCount
  simpa only [pow_zero] using h

/-- If every word derivative of length at most `m` of a smooth field has `L²` norm at most `δ`,
the square root of its `m`-word energy is at most `wordCount m` times `δ`. -/
theorem sqrt_wordEnergy_le_of_wordBound {m : ℕ} {δ : ℝ} {X : SmoothL2Field ℝ^3}
    (h : WordBound m δ X) : Real.sqrt (wordEnergy m X) ≤ wordCount m * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0 (Nat.zero_le m) fun i ↦ i.elim0)
  have hE : wordEnergy m X ≤ wordCount m * δ ^ 2 := by
    calc wordEnergy m X
        ≤ ∑ n ∈ Finset.range (m + 1), ∑ _w : Fin n → Fin 3, δ ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun w _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _)
            (h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) w) 2
      _ = wordCount m * δ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [← Finset.sum_mul]
          rfl
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (wordCount_nonneg m) hδ, hE.trans ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_wordCount m))
    (mul_nonneg (wordCount_nonneg m) (sq_nonneg δ))]

/-- Along a path of smooth fields over a compact space whose jets are continuous in `L²`, the
word derivatives of length at most `m` and their second derivative tensors are bounded in
`L²`. -/
theorem exists_norm_wordField_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n) (m : ℕ) :
    ∃ C : ℝ, ∀ t, ∀ n ≤ m, ∀ w : Fin n → Fin 3, ‖(wordField (A t) w).toLp‖ ≤ C ∧
      ‖(wordField (A t) w).derivative.derivative.toLp‖ ≤ C := by
  have hc0 {n : ℕ} (w : Fin n → Fin 3) : Continuous fun t ↦ (wordField (A t) w).toLp :=
    continuous_toLp _ (continuous_jetLp_wordField A hA w 0)
  have hc2 {n : ℕ} (w : Fin n → Fin 3) :
      Continuous fun t ↦ (wordField (A t) w).derivative.derivative.toLp :=
    continuous_toLp _ (continuous_jetLp_derivative _
      (continuous_jetLp_derivative _ (continuous_jetLp_wordField A hA w)) 0)
  have hg : Continuous fun t ↦ ∑ n ∈ Finset.range (m + 1), ∑ w : Fin n → Fin 3,
      (‖(wordField (A t) w).toLp‖ + ‖(wordField (A t) w).derivative.derivative.toLp‖) :=
    continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun w _ ↦
      (hc0 w).norm.add (hc2 w).norm
  obtain ⟨C, hC⟩ := (isCompact_range hg).bddAbove
  refine ⟨C, fun t n hn w ↦ ?_⟩
  have h1 := Finset.single_le_sum (f := fun w : Fin n → Fin 3 ↦
    ‖(wordField (A t) w).toLp‖ + ‖(wordField (A t) w).derivative.derivative.toLp‖)
    (fun _ _ ↦ by positivity) (Finset.mem_univ w)
  have h2 := Finset.single_le_sum (f := fun n : ℕ ↦ ∑ w : Fin n → Fin 3,
    (‖(wordField (A t) w).toLp‖ + ‖(wordField (A t) w).derivative.derivative.toLp‖))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have h3 := hC (mem_range_self t)
  beta_reduce at h1 h2 h3
  have h4 := norm_nonneg (wordField (A t) w).toLp
  have h5 := norm_nonneg (wordField (A t) w).derivative.derivative.toLp
  constructor <;> linarith

/-- **Jump operators whose far mass dominates tend to multiples of the identity along paths.**
Let `A` be a path of smooth fields over a compact space whose jets are continuous in `L²`. Then
for every order `m`, every real `κ` and every `η > 0` there is `γ > 0` such that for every family
of kernels `k i` on `ℝ³` along a filter `l` whose far mass `m i` dominates (`FarMassDominates`):
eventually, for every real `ν` with `|ν m i - κ| ≤ γ`, `√E_m(ν 𝓛ᵢA(t) - κ A(t)) ≤ η` at every `t`,
with `𝓛ᵢ` the dissipation operator of `k i` and `E_m` the `m`-word energy. The threshold `γ` does
not depend on the family; how far along the family the estimate holds does.

Why it matters: along the velocity of a reference flow this bounds the residual `ν 𝓛ᵢw - κ w`
of the flow in the equation of the jump operator. That is the hypothesis of the comparison
with the damped flow (`exists_gradient_gt_of_close_to_damping`).
Proof idea: `eventually_norm_smul_levyIntegral_sub_le` on the set of the word derivatives of
length at most `m` of the fields of the path. This set is bounded in the norms `‖B‖₂`, `‖∇²B‖₂`,
and its `L²` classes lie in a compact set, because the path is continuous over a compact
space. The word derivatives commute with the operator (`levyField_word`). -/
theorem eventually_sqrt_wordEnergy_levy_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n) (m : ℕ) (κ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ γ > 0, ∀ {ι : Type u} {l : Filter ι} {k : ι → ℝ^3 → ℝ}, FarMassDominates l k →
      ∀ᶠ i in l, ∀ (h : Integrable (levyWeight (k i))) (h0 : ∀ z, 0 ≤ k i z) (ν : ℝ),
        |ν * farMass (k i) - κ| ≤ γ → ∀ t, Real.sqrt (wordEnergy m (addField
          (scaleField ν ((Dissipation.ofLevyKernel (k i) h h0).op (A t)))
            (scaleField (-κ) (A t)))) ≤ η := by
  -- the word derivatives along the path, with their second derivatives, are bounded in `L²`
  obtain ⟨C, hC⟩ := exists_norm_wordField_le A hA m
  have hN : 0 < wordCount m := one_pos.trans_le (one_le_wordCount m)
  have hCS : ∀ B ∈ {B : SmoothL2Field ℝ^3 | ∃ t, ∃ n ≤ m, ∃ w : Fin n → Fin 3,
      B = wordField (A t) w}, ‖B.toLp‖ ≤ C ∧ ‖B.derivative.derivative.toLp‖ ≤ C := by
    rintro _ ⟨t, n, hn, w, rfl⟩
    exact hC t n hn w
  -- their `L²` classes lie in a finite union of continuous images of the compact space
  have hs : TotallyBounded ((fun B : SmoothL2Field ℝ^3 ↦ B.toLp) ''
      {B : SmoothL2Field ℝ^3 | ∃ t, ∃ n ≤ m, ∃ w : Fin n → Fin 3, B = wordField (A t) w}) := by
    have hcomp : IsCompact (⋃ n : Fin (m + 1), ⋃ w : Fin n → Fin 3,
        range fun t ↦ (wordField (A t) w).toLp) :=
      isCompact_iUnion fun n ↦ isCompact_iUnion fun w ↦
        isCompact_range (continuous_toLp _ (continuous_jetLp_wordField A hA w 0))
    refine hcomp.totallyBounded.subset ?_
    rintro _ ⟨_, ⟨t, n, hn, w, rfl⟩, rfl⟩
    exact mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, mem_iUnion.mpr ⟨w, mem_range_self t⟩⟩
  -- the `L²` estimate on this set, with the tolerance `η` divided by the number of words
  obtain ⟨γ, hγ, hev⟩ := eventually_norm_smul_levyIntegral_sub_le hCS hs κ
    (η := η / wordCount m) (by positivity)
  refine ⟨γ, hγ, fun {ι l k} hfam ↦ (hev hfam).mono fun i hi h h0 ν hν t ↦ ?_⟩
  -- a word derivative of `ν 𝓛ᵢA(t) - κ A(t)` is `ν 𝓛ᵢB - κ B` for the word derivative `B` of `A(t)`
  have hw : WordBound m (η / wordCount m) (addField
      (scaleField ν ((Dissipation.ofLevyKernel (k i) h h0).op (A t)))
        (scaleField (-κ) (A t))) := by
    intro n hn w
    rw [wordField_add, toLp_addField, wordField_scaleField_toLp, wordField_scaleField_toLp,
      show (wordField ((Dissipation.ofLevyKernel (k i) h h0).op (A t)) w).toLp =
        levyIntegral (k i) (wordField (A t) w).toLp from levyField_word (k i) h (A t) w,
      neg_smul, ← sub_eq_add_neg]
    exact hi ν hν _ ⟨t, n, hn, w, rfl⟩
  have hfin := sqrt_wordEnergy_le_of_wordBound hw
  have hc : wordCount m * (η / wordCount m) = η := by field_simp
  rwa [hc] at hfin

/-- **The normalized jump operators tend to the identity.** Let `A` be a path of smooth fields
over a compact space whose jets are continuous in `L²`, and let `k i` be kernels on `ℝ³` along a
filter `l` whose far mass `m i` dominates (`FarMassDominates`). Then for every order `m` and
every `η > 0`, eventually `√E_m(𝓛ᵢA(t)/m i - A(t)) ≤ η` at every `t`, with `𝓛ᵢ` the dissipation
operator of `k i` and `E_m` the `m`-word energy. -/
theorem eventually_sqrt_wordEnergy_levy_sub_le {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n)
    (m : ℕ) {ι : Type*} {l : Filter ι} {k : ι → ℝ^3 → ℝ} (hfam : FarMassDominates l k) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ i in l, ∀ (h : Integrable (levyWeight (k i))) (h0 : ∀ z, 0 ≤ k i z) (t : K),
      Real.sqrt (wordEnergy m (fieldSub (scaleField (1 / farMass (k i))
        ((Dissipation.ofLevyKernel (k i) h h0).op (A t))) (A t))) ≤ η := by
  obtain ⟨γ, hγ, hev⟩ := eventually_sqrt_wordEnergy_levy_le A hA m 1 hη
  filter_upwards [hev hfam, hfam.farMass_pos] with i hi hMi h h0 t
  rw [fieldSub_eq_addField_scaleField]
  refine hi h h0 (1 / farMass (k i)) ?_ t
  rw [one_div_mul_cancel hMi.ne', sub_self, abs_zero]
  exact hγ.le

/-! ### The gradient levels of the damped blowup under jump operators whose far mass dominates -/

/-- **Every finite gradient level of the damped blowup survives the dissipation by jumps whose
far mass dominates.** Let `A` be a datum with a finite Euler lifespan `T*`, and `0 ≤ κ`,
`κ T* < 1`. For every `G` there are a time `0 < S < T_κ = dampedTime κ T*`, a point `x` and
`γ₀, ε₀ > 0` such that for every family of kernels `k i` along a filter `l` whose far mass `m i`
dominates (`FarMassDominates`): eventually, for every `ν ≥ 0` with `|ν m i - κ| ≤ γ₀`, every
solution `V` on `[0, S]` of

`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛ᵢv`, `𝓛ᵢ` the dissipation operator of `k i`,

whose initial velocity is within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. The gradient is read at
the end of the interval. The existence of `V` is not asserted. The time, the point, `γ₀` and
`ε₀` do not depend on the family; how far along the filter the conclusion holds does.

Why it matters: it is the general form of the theorem on small order. For the solutions that
are given on `[0, S]`, every family of jump kernels whose far mass dominates is a perturbation
of the damping.
Proof idea: `exists_gradient_gt_of_close_to_damping` gives a damped flow `W` from `A`, a time,
a point and a tolerance `η` for the residual. The residual of `W` in the equation of the jump
operator is `ν 𝓛ᵢw - κ w`. It is at most `η` in the three-word energy by
`eventually_sqrt_wordEnergy_levy_le` along the velocity of `W`. -/
theorem exists_gradient_gt_of_farMassDominates {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (x : ℝ^3) (γ₀ ε₀ : ℝ),
      0 < γ₀ ∧ 0 < ε₀ ∧
        ∀ {ι : Type u} {l : Filter ι} {k : ι → ℝ^3 → ℝ}, FarMassDominates l k →
          ∀ᶠ i in l, ∀ (h : Integrable (levyWeight (k i))) (h0 : ∀ z, 0 ≤ k i z)
            (ν : ℝ), 0 ≤ ν → |ν * farMass (k i) - κ| ≤ γ₀ →
              ∀ V : Flow S hS.le, V.IsDissipative (Dissipation.ofLevyKernel (k i) h h0) ν →
                tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
                  G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, W, x, η, ε₀, hW, -, hη, hε₀, hmain⟩ :=
    exists_gradient_gt_of_close_to_damping L hκ hκL G
  obtain ⟨γ, hγ, hev⟩ :=
    eventually_sqrt_wordEnergy_levy_le W.velocity W.velocity_continuous 3 κ hη
  refine ⟨S, hS, hSL, x, γ, ε₀, hγ, hε₀, fun {ι l k} hfam ↦
    (hev hfam).mono fun i hi h h0 ν hν hwin V hV hinit ↦
      hmain _ ν hν (fun r ↦ ?_) V hV hinit⟩
  -- the residual of the damped flow in the equation of the jump operator is `ν 𝓛ᵢw - κ w`
  rw [Flow.residual, hW r]
  exact hi h h0 ν hwin r

/-! ### Single kernels -/

/-- **From families to single kernels.** Let `P` be a property of kernels on `ℝ³` that holds
eventually along every sequence of kernels whose far mass dominates (`FarMassDominates`). Then
there is `δ > 0` such that `P` holds for every single kernel `k ≥ 0` with integrable Lévy weight
and positive far mass `m` that is at most `δ m` at almost every jump of length at least one and
whose near moment is at most `δ m`. -/
theorem exists_forall_of_farMassDominates {P : (ℝ^3 → ℝ) → Prop}
    (h : ∀ k : ℕ → ℝ^3 → ℝ, FarMassDominates atTop k → ∀ᶠ n in atTop, P (k n)) :
    ∃ δ > 0, ∀ k : ℝ^3 → ℝ, Integrable (levyWeight k) → (∀ z, 0 ≤ k z) → 0 < farMass k →
      (∀ᵐ z, 1 ≤ ‖z‖ → k z ≤ δ * farMass k) → nearMoment k ≤ δ * farMass k → P k := by
  by_contra hne
  push Not at hne
  choose k hk hk0 hM hb hn hP using fun n : ℕ ↦ hne (1 / ((n : ℝ) + 1)) (by positivity)
  have hδ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfam : FarMassDominates atTop k :=
    { integrable := Eventually.of_forall hk
      nonneg := Eventually.of_forall hk0
      farMass_pos := Eventually.of_forall hM
      far_le := ⟨fun n ↦ 1 / ((n : ℝ) + 1) * farMass (k n), Eventually.of_forall hb,
        hδ.congr fun n ↦ (mul_div_cancel_right₀ _ (hM n).ne').symm⟩
      near := squeeze_zero (fun n ↦ div_nonneg (nearMoment_nonneg (hk0 n)) (hM n).le)
        (fun n ↦ (div_le_iff₀ (hM n)).mpr (hn n)) hδ }
  obtain ⟨n, hn'⟩ := (h k hfam).exists
  exact hP n hn'

/-- **Every finite gradient level of the damped blowup survives the dissipation by jumps of a
kernel whose far mass dominates.** Let `A` be a datum with a finite Euler lifespan `T*`, and
`0 ≤ κ`, `κ T* < 1`. For every `G` there are a time `0 < S < T_κ = dampedTime κ T*`, a point `x`
and `γ₀, δ₀, ε₀ > 0` such that for every kernel `k ≥ 0` on `ℝ³` with integrable Lévy weight and
positive far mass `m`, with `k ≤ δ₀ m` at almost every jump of length at least one and near
moment at most `δ₀ m`, and every `ν ≥ 0` with `|ν m - κ| ≤ γ₀`: every solution `V` on `[0, S]` of

`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v`, `𝓛` the dissipation operator of `k`,

whose initial velocity is within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. The existence of `V`
is not asserted. This is `exists_gradient_gt_of_farMassDominates` without a filter: the
thresholds do not depend on the kernel. The proof is by contradiction and gives no value of
`δ₀`.

Why it matters: the statement needs no family and no limit. It covers every single kernel
whose long jumps carry enough mass, compared with its supremum on the long jumps and with its
second moment on the short ones. It is a comparison theorem, not a blowup theorem.
Proof idea: `exists_forall_of_farMassDominates`. If no `δ₀` worked, kernels that fail with
`δ = 1/(n + 1)` would form a sequence whose far mass dominates, against
`exists_gradient_gt_of_farMassDominates`. -/
@[answers perturbation unforced : all]
theorem exists_gradient_gt_of_farMass_le {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (x : ℝ^3) (γ₀ δ₀ ε₀ : ℝ),
      0 < γ₀ ∧ 0 < δ₀ ∧ 0 < ε₀ ∧
        ∀ (k : ℝ^3 → ℝ) (h : Integrable (levyWeight k)) (h0 : ∀ z, 0 ≤ k z), 0 < farMass k →
          (∀ᵐ z, 1 ≤ ‖z‖ → k z ≤ δ₀ * farMass k) → nearMoment k ≤ δ₀ * farMass k →
            ∀ ν : ℝ, 0 ≤ ν → |ν * farMass k - κ| ≤ γ₀ →
              ∀ V : Flow S hS.le, V.IsDissipative (Dissipation.ofLevyKernel k h h0) ν →
                tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
                  G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, x, γ₀, ε₀, hγ₀, hε₀, hfam⟩ :=
    exists_gradient_gt_of_farMassDominates L hκ hκL G
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_forall_of_farMassDominates
    (P := fun k ↦ ∀ (h : Integrable (levyWeight k) volume) (h0 : ∀ z, 0 ≤ k z) (ν : ℝ), 0 ≤ ν →
      |ν * farMass k - κ| ≤ γ₀ → ∀ V : Flow S hS.le,
        V.IsDissipative (Dissipation.ofLevyKernel k h h0) ν →
          tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
            G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖)
    (fun k hk ↦ hfam hk)
  exact ⟨S, hS, hSL, x, γ₀, δ₀, ε₀, hγ₀, hδ₀, hε₀,
    fun k h h0 hM hb hn ↦ hδ k h h0 hM hb hn h h0⟩

/-! ### The fractional Laplacian of small order -/

/-- The integral of a radial function over a shell of `ℝ³`: for a measurable set `I` of radii,
`∫_{|z| ∈ I} g(|z|) dz = 4π ∫_{I ∩ (0, ∞)} r² g(r) dr`. -/
theorem setIntegral_fun_norm_three {I : Set ℝ} (hI : MeasurableSet I) (g : ℝ → ℝ) :
    ∫ z in (norm ⁻¹' I : Set ℝ^3), g ‖z‖ = 4 * π * ∫ r in Ioi (0 : ℝ) ∩ I, r ^ 2 * g r := by
  have h1 : ∫ z in (norm ⁻¹' I : Set ℝ^3), g ‖z‖ = ∫ z : ℝ^3, I.indicator g ‖z‖ := by
    rw [← integral_indicator (measurable_norm hI)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (norm ⁻¹' I : Set ℝ^3).indicator (fun z ↦ g ‖z‖) z = I.indicator g ‖z‖
    by_cases hz : ‖z‖ ∈ I
    · rw [indicator_of_mem (mem_preimage.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h ↦ hz (mem_preimage.mp h)), indicator_of_notMem hz]
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ 2 * I.indicator g r = ∫ r in Ioi (0 : ℝ) ∩ I, r ^ 2 * g r := by
    rw [← setIntegral_indicator hI]
    exact integral_congr_ae (Eventually.of_forall fun r ↦
      (indicator_mul_right I (fun r : ℝ ↦ r ^ 2) g).symm)
  rw [h1, integral_fun_norm_addHaar (volume : Measure ℝ^3) (I.indicator g),
    finrank_euclideanSpace_fin, measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), ← h2]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show (3 - 1 : ℕ) = 2 from rfl]
  ring

/-- The far mass of the kernel `|z|^{-(3 + 2s)}`, `s > 0`, is `2π/s`. -/
theorem farMass_fracKernel {s : ℝ} (hs : 0 < s) : farMass (fracKernel s) = 2 * π / s := by
  have hset : (ball (0 : ℝ^3) 1)ᶜ = norm ⁻¹' Ici (1 : ℝ) := by
    ext z
    rw [mem_compl_ball_one, mem_preimage, mem_Ici]
  have hpow : ∀ r ∈ Ici (1 : ℝ), r ^ 2 * r ^ (-(3 + 2 * s)) = r ^ (-(1 + 2 * s)) := by
    intro r hr
    rw [show -(1 + 2 * s) = 2 + -(3 + 2 * s) by ring,
      Real.rpow_add (zero_lt_one.trans_le (mem_Ici.mp hr)), Real.rpow_two]
  simp only [farMass, fracKernel]
  rw [hset, setIntegral_fun_norm_three measurableSet_Ici fun r ↦ r ^ (-(3 + 2 * s)),
    inter_eq_right.mpr fun r hr ↦ zero_lt_one.trans_le (mem_Ici.mp hr),
    setIntegral_congr_fun measurableSet_Ici hpow, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    show -(1 + 2 * s) + 1 = -(2 * s) by ring, neg_div_neg_eq]
  field_simp
  ring

/-- The near moment of the kernel `|z|^{-(3 + 2s)}`, `s < 1`, is `2π/(1 - s)`. -/
theorem nearMoment_fracKernel {s : ℝ} (hs1 : s < 1) :
    nearMoment (fracKernel s) = 2 * π / (1 - s) := by
  have hset : ball (0 : ℝ^3) 1 = norm ⁻¹' Iio (1 : ℝ) := by
    ext z
    rw [mem_ball_zero_iff, mem_preimage, mem_Iio]
  have hpow : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ 2 * (r ^ (-(3 + 2 * s)) * r ^ 2) = r ^ (1 - 2 * s) := by
    intro r hr
    rw [show 1 - 2 * s = 2 + -(3 + 2 * s) + 2 by ring, Real.rpow_add hr.1, Real.rpow_add hr.1,
      Real.rpow_two]
    ring
  have hne : 1 - 2 * s + 1 ≠ 0 := by linarith
  have h1s : 1 - s ≠ 0 := by linarith
  simp only [nearMoment, fracKernel]
  rw [hset, setIntegral_fun_norm_three measurableSet_Iio fun r ↦ r ^ (-(3 + 2 * s)) * r ^ 2,
    Ioi_inter_Iio, setIntegral_congr_fun measurableSet_Ioo hpow, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow hne]
  field_simp
  ring

/-- On the jumps of length at least one the kernel `|z|^{-(3 + 2s)}`, `s ≥ 0`, is at most one. -/
theorem fracKernel_le_one {s : ℝ} (hs : 0 ≤ s) (z : ℝ^3) (hz : 1 ≤ ‖z‖) : fracKernel s z ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)

/-- **The far mass of the kernels `|z|^{-(3 + 2s)}` dominates as `s → 0+`.** The far mass is
`2π/s`, the kernel is at most one on the jumps of length at least one, and the near moment is
`2π/(1 - s)`. -/
theorem farMassDominates_fracKernel : FarMassDominates (𝓝[>] (0 : ℝ)) fracKernel where
  integrable := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      using integrable_levyWeight_fracKernel hs.1 hs.2
  nonneg := Eventually.of_forall fracKernel_nonneg
  farMass_pos := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [farMass_fracKernel hs]
    exact div_pos (by positivity) hs
  far_le := by
    refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Eventually.of_forall fun z hz ↦ fracKernel_le_one (le_of_lt hs) z hz
    · have h : Tendsto (fun s : ℝ ↦ s / (2 * π)) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (tendsto_id (α := ℝ) (x := 𝓝 0)).div_const (2 * π)
        rw [zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [farMass_fracKernel hs, one_div_div]
  near := by
    have h : Tendsto (fun s : ℝ ↦ s / (1 - s)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ s / (1 - s)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
        tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
      rw [zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    rw [farMass_fracKernel hs.1, nearMoment_fracKernel hs.2]
    field_simp

/-- **The fractional Laplacian divided by the mass of its long jumps tends to the identity as
the exponent tends to zero.** Let `A` be a path of smooth fields over a compact space whose jets
are continuous in `L²`. For every order `m` of derivatives and every `η > 0`, for all
sufficiently small `s > 0`: `√E_m((s/(2π)) 𝓛ₛA(t) - A(t)) ≤ η` at every `t`, where `𝓛ₛ` is the
singular integral of the kernel `|z|^{-(3 + 2s)}` (`Dissipation.fractional`), `2π/s` its far mass
and `E_m` the `m`-word energy. On the smooth fields `(s/(2π)) 𝓛ₛ` is `aₛ` times the Fourier
multiplier `(2π|ξ|)^{2s}`, `aₛ = s · fracConstant s/(2π) → 1`
(`NavierStokes/Hypo/Normalization.lean`); this file does not use that. The convergence is in
the word energies along the path, not in an operator norm.

Why it matters: as the order `2s` tends to zero, the fractional Laplacian with the coefficient
`s/(2π)` acts on the smooth fields of a compact family as the damping with the coefficient
one. This is why the equations of small order are compared with the damped Euler equations.
Proof idea: `eventually_sqrt_wordEnergy_levy_sub_le` for the kernels `|z|^{-(3 + 2s)}`, whose
far mass `2π/s` dominates as `s → 0+` (`farMassDominates_fracKernel`). -/
@[answers unforced : lemma]
theorem eventually_sqrt_wordEnergy_fractional_sub_le {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hs1 : s < 1) (t : K),
      Real.sqrt (wordEnergy m (fieldSub (scaleField (s / (2 * π))
        ((Dissipation.fractional s hs hs1).op (A t))) (A t))) ≤ η := by
  filter_upwards [eventually_sqrt_wordEnergy_levy_sub_le A hA m farMassDominates_fracKernel hη]
    with s hi hs hs1 t
  have h := hi (integrable_levyWeight_fracKernel hs hs1) (fracKernel_nonneg s) t
  rwa [farMass_fracKernel hs, one_div_div] at h

/-- **Small order, with the coefficient scaled by the mass of the long jumps.** Let `A` be a
datum with a finite Euler lifespan `T*`, and `0 ≤ κ`, `κ T* < 1`. For every `G` there are a time
`0 < S < T_κ = dampedTime κ T*`, a point `x` and `s₀, γ₀, ε₀ > 0`, `s₀ ≤ 1/2`, such that for every
exponent `0 < s ≤ s₀` and every `ν ≥ 0` with `|ν - κ s/(2π)| ≤ γ₀ s`, every solution `V` on
`[0, S]` of

`∂ₜv + (v · ∇)v + ∇p = -ν 𝓛ₛv`, `𝓛ₛ` the singular integral of the kernel `|z|^{-(3 + 2s)}`,

whose initial velocity is within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. The window is
`|ν (2π/s) - κ| ≤ 2π γ₀`: the coefficient times the mass `2π/s` of the long jumps is close to `κ`.
The gradient is read at the end of the interval. The existence of `V` is not asserted, and all
thresholds depend on `G`. In this library a flow in the scope of the theorem is constructed
only for `ν = 0`: the Euler flow from `A`, which is in the window when `κ ≤ 2π γ₀` and exists on
`[0, S]` when `S < T*` (always for `κ = 0`).

Why it matters: for the solutions that are given on `[0, S]`, the hypodissipative equations of
small order `2s` keep each finite gradient level of the damped Euler blowup, at a coefficient
that is not small after the normalization by the far mass. It is a comparison theorem, not a
blowup theorem: `s₀` depends on `G`.
Proof idea: `exists_gradient_gt_of_farMassDominates` for the kernels `|z|^{-(3 + 2s)}` as
`s → 0+` (`farMassDominates_fracKernel`). With the far mass `2π/s` the window
`|ν - κ s/(2π)| ≤ γ₀ s` is the window `|ν m - κ| ≤ 2π γ₀` of that theorem. -/
@[answers perturbation unforced : all]
theorem exists_gradient_gt_of_small_order {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (x : ℝ^3) (s₀ γ₀ ε₀ : ℝ),
      0 < s₀ ∧ s₀ ≤ 1 / 2 ∧ 0 < γ₀ ∧ 0 < ε₀ ∧
        ∀ (s : ℝ) (hs : 0 < s) (hs1 : s < 1), s ≤ s₀ → ∀ ν : ℝ, 0 ≤ ν →
          |ν - κ * s / (2 * π)| ≤ γ₀ * s →
            ∀ V : Flow S hS.le, V.IsDissipative (Dissipation.fractional s hs hs1) ν →
              tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
                G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, x, γ, ε₀, hγ, hε₀, hfam⟩ :=
    exists_gradient_gt_of_farMassDominates L hκ hκL G
  have hev := hfam farMassDominates_fracKernel
  obtain ⟨s₁, hs₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  refine ⟨S, hS, hSL, x, min s₁ (1 / 2), γ / (2 * π), ε₀, lt_min hs₁ (by norm_num),
    min_le_right _ _, by positivity, hε₀, fun s hs hs1 hs₀ ν hν hwin V hV hinit ↦ ?_⟩
  have hmem : s ∈ Ioc (0 : ℝ) s₁ := ⟨hs, hs₀.trans (min_le_left _ _)⟩
  refine hsub hmem (integrable_levyWeight_fracKernel hs hs1) (fracKernel_nonneg s) ν hν ?_ V hV
    hinit
  -- the window `|ν - κ s/(2π)| ≤ γ₀ s` is `|ν m - κ| ≤ γ` for the far mass `m = 2π/s`
  have he : ν * (2 * π / s) - κ = 2 * π / s * (ν - κ * s / (2 * π)) := by field_simp
  rw [farMass_fracKernel hs, he, abs_mul, abs_of_pos (by positivity)]
  calc 2 * π / s * |ν - κ * s / (2 * π)|
      ≤ 2 * π / s * (γ / (2 * π) * s) := mul_le_mul_of_nonneg_left hwin (by positivity)
    _ = γ := by field_simp

open EulerPacketInduction in
/-- The case of the datum of level 6: for the smooth, compactly supported, divergence-free
initial velocity `u₀` of the unforced Euler blowup, with Euler lifespan `T* ≤ 1`, every
`0 ≤ κ < 1` and every `G`, there are a time `0 < S < dampedTime κ T*`, a point `x` and
`s₀, γ₀, ε₀ > 0`, `s₀ ≤ 1/2`, such that for every `0 < s ≤ s₀` and every `ν ≥ 0` with
`|ν - κ s/(2π)| ≤ γ₀ s`, every solution on `[0, S]` of the equation with the dissipation `ν 𝓛ₛ`,
`𝓛ₛ` the singular integral of the kernel `|z|^{-(3 + 2s)}`, from a datum within `ε₀` of `u₀` in
`H³` has `‖∇v(S, x)‖ > G`. The existence of the solution is not asserted. One reference datum,
with the family of the data near it.

Why it matters: the datum of level 6 has a finite Euler lifespan, so the premise of the
general theorem has an instance, for every `0 ≤ κ < 1`.
Proof idea: `exists_gradient_gt_of_small_order` for `EulerPacketInduction.lifespan`. The
condition `κ T* < 1` follows from `T* ≤ 1` (`EulerPacketInduction.lifespan_le_one`). -/
theorem initialDatum_gradient_gt_of_small_order {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ lifespan.duration) (x : ℝ^3)
      (s₀ γ₀ ε₀ : ℝ), 0 < s₀ ∧ s₀ ≤ 1 / 2 ∧ 0 < γ₀ ∧ 0 < ε₀ ∧
        ∀ (s : ℝ) (hs : 0 < s) (hs1 : s < 1), s ≤ s₀ → ∀ ν : ℝ, 0 ≤ ν →
          |ν - κ * s / (2 * π)| ≤ γ₀ * s →
            ∀ V : Flow S hS.le, V.IsDissipative (Dissipation.fractional s hs hs1) ν →
              tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) initialDatum) ≤ ε₀ →
                G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ :=
  exists_gradient_gt_of_small_order lifespan hκ
    ((mul_le_of_le_one_right hκ lifespan_le_one).trans_lt hκ1) G

end NavierStokes.Hypo
