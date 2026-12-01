/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.ViscosityLaw
import Questions.NavierStokes

/-!
# The norms of `L^2_t L^2_x` and `L^1_t L^2_x` of a force over `(0, T)` as real integrals

## Motivation

Is a lower bound for the force of a blowup that is stated with real integrals the same as a
lower bound for its mixed Lebesgue norm, and for the infimum of that norm over all flows with
blowup? This serves question `force` (Hou's second question: where does the blowup need the
force, and can the force be removed?), in its part "how large must the force be", and question
`unforced` (how far is this forced blowup from a blowup without a force?), with the thought
experiment `force-size` of the site (size of the force). The module is the translation between
the two notations; the answers themselves are in `NavierStokes.Experiments.InfimumBound`.

The size of a force is written in two notations in this library.

The first is `MeasureTheory.mixedNorm p q f τ volume`, the norm of `L^p_t L^q_x` of a field `f` on
space-time `ℝ × ℝ³`: the `eLpNorm` in time, for the measure `τ`, of the `eLpNorm` in space of the
slice `x ↦ f (t, x)`, with values in `[0, ∞]`. `NavierStokes.Experiments.ViscosityLaw` takes the
infimum `thresholdAt ν T p q τ` of this norm over the forces of all flows with the properties
`NavierStokesR3.BlowupAt ν T`, which are the properties of Theorem 1.1 with the singular time `T`
in place of one.

The second uses real integrals: the Bochner integral `∫ x, ‖f (t, x)‖ ^ 2` over `ℝ³`, the interval
integral over `0..T` of it, and the interval integral over `0..T` of its square root. For a field
`f` with values in `ℝ³` these are `NavierStokesR3.CompactEnergy.l2Sq f t`, the integral over
`0..T` of it, and `NavierStokesR3.CompactEnergy.cumulativeForceNorm f T`, by definition. A lower
bound for the force of a flow can be stated as an inequality between such integrals.

This file proves that the two notations agree for `q = 2` and `p = 2` or `p = 1`, and it
translates inequalities from one to the other. For every continuous field `f` of compact support
on space-time, with values in a normed group, and every real `T`,

* `mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume = √(∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2)`,
* `mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume = ∫ t in 0..T, √(∫ x, ‖f (t, x)‖ ^ 2)`,

where the right sides are nonnegative reals for `T ≥ 0`, embedded in `[0, ∞]` by `ENNReal.ofReal`
(`mixedNorm_two_two_Ioo`, `mixedNorm_one_two_Ioo`). For `T ≤ 0` both sides are zero. The force of
a flow with `BlowupAt ν T` is smooth with compact support, so the identities hold for it.

## The idea

The norm of `L^p_t L^q_x` is by definition the norm of `L^p` in time of the function that sends
a time to the norm of `L^q` in space of the slice at that time. For `q = 2` the inner norm of a
slice in `L^2` is the square root of the integral of the squared norm. So the mixed norm is the
norm of `L^p` of one real function of the time, the square root of the spatial integral. For
`p = 2` its square is the double integral, and for `p = 1` it is the integral of the square
root. For a continuous field of compact support every slice is in `L^2`, and the function of
the time under the outer integral is integrable for every measure on the time axis that is
finite on compact sets: for `p = 2` by Fubini's theorem, for `p = 1` because the square root is
square integrable and vanishes outside a compact set of times. For the Lebesgue measure on
`(0, T)` the outer integral is the interval integral.

An inequality between a real number `c ≥ 0` and such a norm is then an inequality between real
numbers, after squaring. For `c = ν ^ (5/4) * T ^ (-1/4) / √6` the fourth power of `c` is
`ν ^ 5 / (36 * T)`, which gives the form `ν ^ 5 < 36 * T * (∫∫ ‖f‖ ^ 2) ^ 2`. A lower bound for
the infimum of the norm over a class of forces is the same bound, with `≤`, for every force of
the class. The file is elementary measure theory. Every statement is trivial once the
definitions are unfolded: no statement uses the equations of the flow.

## Main results

In this list a real number that is compared with a norm or with a threshold stands for its image
under `ENNReal.ofReal`, and `√` is `Real.sqrt`. Every statement holds for all fields of the
class that it names.

For functions on a product of two measure spaces, with values in a normed group:

* **general lemma** `NavierStokes.Experiments.NormBridge.eLpNorm_two_eq_sqrt`: for `h` in `L^2(σ)`,
  `eLpNorm h 2 σ = √(∫ x, ‖h x‖ ^ 2 ∂σ)`.
* **general lemma** `NavierStokes.Experiments.NormBridge.mixedNorm_two_eq`: if almost every slice
  `x ↦ g (t, x)` is in `L^2(σ)`, then for every exponent `p` in `[0, ∞]`, `mixedNorm p 2 g τ σ`
  is the `eLpNorm` with exponent `p` of the real function `t ↦ √(∫ x, ‖g (t, x)‖ ^ 2 ∂σ)`.
* **general lemma** `NavierStokes.Experiments.NormBridge.mixedNorm_two_two_eq`,
  `mixedNorm_one_two_eq`: the cases `p = 2` and `p = 1` as real integrals, under the hypothesis that
  the function of `t` under the outer integral is integrable.

For a continuous field `f` of compact support on space-time:

* **general lemma** `NavierStokes.Experiments.NormBridge.mixedNorm_two`: `mixedNorm p 2 f τ volume`
  is the `eLpNorm` with exponent `p` of `t ↦ √(∫ x, ‖f (t, x)‖ ^ 2)`, for every exponent `p` and
  every measure `τ` on the time axis. An `example` at the end of the file is its instance for a
  velocity field, where the function of `t` is `NavierStokesR3.CompactEnergy.l2Norm f`.
* **general lemma** `NavierStokes.Experiments.NormBridge.mixedNorm_two_two`, `mixedNorm_one_two`:
  the two identities for every measure `τ` on the time axis that is finite on compact sets, with the
  Bochner integral for `τ` on the right. The Lebesgue measure gives the norms over all times.
* **general lemma** `NavierStokes.Experiments.NormBridge.mixedNorm_two_two_Ioo`,
  `mixedNorm_one_two_Ioo`: the two identities displayed above, for every real `T`.
* **general lemma** `NavierStokes.Experiments.NormBridge.ofReal_lt_mixedNorm_iff`,
  `ofReal_le_mixedNorm_iff`: a real `c ≥ 0` is less than the norm of `L^2_t L^2_x` of `f` over
  `(0, T)` if and only if `c ^ 2 < ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2`, for every real `T`; the
  same with `≤`, for `T ≥ 0`.
* **general lemma** `NavierStokes.Experiments.NormBridge.ofReal_lt_mixedNorm_mul_iff`: for `T ≥ 0`,
  a real `c ≥ 0` is less than the product of the norms of `L^1_t L^2_x` and `L^2_t L^2_x` of `f`
  over `(0, T)` if and only if
  `c ^ 2 < (∫ t in 0..T, √(∫ x, ‖f (t, x)‖ ^ 2)) ^ 2 * ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2`.
* **general lemma** `NavierStokes.Experiments.NormBridge.lt_mixedNorm_iff`: the case
  `c = ν ^ (5/4) * T ^ (-1/4) / √6`. For `ν ≥ 0` and `T > 0`,
  `ν ^ 5 < 36 * T * (∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2) ^ 2` if and only if
  `ν ^ (5/4) * T ^ (-1/4) / √6 < mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume`.
* **general lemma** `NavierStokes.Experiments.NormBridge.lt_mixedNorm_mul_iff`: the case
  `c = ν ^ (5/2) / 6` of the product. For `ν ≥ 0` and `T ≥ 0`,
  `ν ^ 5 < 36 * ((∫ t in 0..T, √(∫ x, ‖f (t, x)‖ ^ 2)) ^ 2 * ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2)` if
  and only if `ν ^ (5/2) / 6` is less than the product of the norms of `L^1_t L^2_x` and
  `L^2_t L^2_x` of `f` over `(0, T)`.

For the flows with `BlowupAt ν T`, which contain the flows of Theorem 1.1 (the case `T = 1`):

* **all** `NavierStokes.Experiments.NormBridge.lt_mixedNorm_iff_of_blowupAt`,
  `NavierStokes.Experiments.NormBridge.lt_mixedNorm_mul_iff_of_blowupAt`: the last two
  equivalences for the force of every flow with `BlowupAt ν T`, `ν ≥ 0`.
* **all** `NavierStokes.Experiments.NormBridge.ofReal_le_thresholdAt_Ioo_two_two_iff`: for
  `c ≥ 0` and all real `ν`, `T`, `c ≤ thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T))` if and
  only if `c ^ 2 ≤ ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2` for the force `f` of every flow with
  `BlowupAt ν T`.
* **all** `NavierStokes.Experiments.NormBridge.le_thresholdAt_Ioo_two_two_iff`: for `ν ≥ 0` and
  every real `T`,
  `ν ^ (5/4) * T ^ (-1/4) / √6 ≤ thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T))` if and only if
  `ν ^ 5 ≤ 36 * T * (∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2) ^ 2` for the force `f` of every flow with
  `BlowupAt ν T`.

Instances, the `example`s at the end of the file: for `ν > 0` and `T > 0` there is a flow with
`BlowupAt ν T`, and the equivalence holds for its force; the real integrals are
`NavierStokesR3.CompactEnergy.l2Sq` and `NavierStokesR3.CompactEnergy.cumulativeForceNorm` by
definition; the norm over all times; the infimum of the norm of `L^1_t L^2_x` alone is zero;
the identity for a scalar field.

## Relations

* Uses `MeasureTheory.mixedNorm` of the folder `NavierStokes/Relax`, and of
  `NavierStokes.Experiments.ViscosityLaw` the infimum `thresholdAt` with
  `NavierStokes.Experiments.ViscosityLaw.le_thresholdAt_iff` (a lower bound for the infimum is
  the bound for every force of the class). Of a flow with `NavierStokesR3.BlowupAt ν T` it uses
  three facts: the force is smooth, it has compact support, and `T > 0`.
* Inside the module: `mixedNorm_two_two_eq` and `mixedNorm_one_two_eq` are the cases `p = 2` and
  `p = 1` of `mixedNorm_two_eq`. `mixedNorm_two`, `mixedNorm_two_two` and `mixedNorm_one_two`
  are these three statements for a continuous field of compact support, and
  `mixedNorm_two_two_Ioo`, `mixedNorm_one_two_Ioo` are the cases of the Lebesgue measure on
  `(0, T)`. `lt_mixedNorm_iff` is `ofReal_lt_mixedNorm_iff` for `c = ν ^ (5/4) * T ^ (-1/4) / √6`
  and `lt_mixedNorm_mul_iff` is `ofReal_lt_mixedNorm_mul_iff` for `c = ν ^ (5/2) / 6`.
  `lt_mixedNorm_iff_of_blowupAt` and `lt_mixedNorm_mul_iff_of_blowupAt` are their cases for the
  force of a flow. `le_thresholdAt_Ioo_two_two_iff` has the form of
  `ofReal_le_thresholdAt_Ioo_two_two_iff` for that constant; its proof repeats the argument
  and does not apply that theorem, because the file shows that the constant is nonnegative only
  for `T ≥ 0`, which a flow supplies.
* Used by `NavierStokes.Experiments.InfimumBound`: with `lt_mixedNorm_iff_of_blowupAt`,
  `lt_mixedNorm_mul_iff_of_blowupAt` and `le_thresholdAt_Ioo_two_two_iff` the estimates
  `NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` and
  `NavierStokesR3.Regularity.blowupAt_force_product_gt` of the folder `NavierStokes/Regularity`
  become `NavierStokes.Experiments.InfimumBound.lt_mixedNorm`,
  `NavierStokes.Experiments.InfimumBound.lt_mixedNorm_mul` and
  `NavierStokes.Experiments.InfimumBound.le_thresholdAt_Ioo_two_two`.

## What stays open

No lower bound for any norm of any force is proved here. Each side of every equivalence is left
open in this file: it does not show that
`ν ^ 5 < 36 * T * (∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2) ^ 2` holds for the force of a flow, and it
does not show that any threshold is positive. This file only translates between the two
notations. The inequality with the integrals is the theorem
`NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` of the folder `NavierStokes/Regularity`, which
is not imported here; `NavierStokes/Experiments/InfimumBound.lean` imports both files and
states the lower bounds for the mixed norms and for the infimum.

The identities with real integrals are for `q = 2` in space and `p = 2`, `p = 1` in time; for
other exponents `p` only `mixedNorm_two_eq` and `mixedNorm_two` are proved. They are for
continuous fields of compact support on `ℝ × ℝ³` and for measures on the time axis that are
finite on compact sets; for other functions the general statements need the hypotheses that they
state.

There is no statement for the infimum of the norm of `L^1_t L^2_x` alone, because this infimum
is zero at every viscosity `ν > 0` and every singular time `T > 0`: the pair `(1, 2)` is above
the critical line (`ViscosityLaw.threshold_supercritical`; see the section of instances). Nothing
is proved here about the infimum of the product of the two norms over the class;
`NavierStokes.Experiments.InfimumBound.lt_mixedNorm_mul` bounds the product for every flow.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1: the class of flows.
-/

noncomputable section

namespace NavierStokes.Experiments.NormBridge

open Set MeasureTheory Filter
open scoped ENNReal
open NavierStokesR3 NavierStokesR3.ProblemStatement NavierStokes.Experiments.ViscosityLaw

/-! ## Functions on a product of two measure spaces -/

section General

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  {τ : Measure α} {σ : Measure β}

/-- **The norm of `L^2` as a real integral.** For every function `h` on a measure space with
values in a normed group that is in `L^2(σ)` (`MemLp h 2 σ`),
`eLpNorm h 2 σ = ENNReal.ofReal (√(∫ x, ‖h x‖ ^ 2 ∂σ))`.

Why it matters: it turns the inner norm of a mixed norm with `q = 2` into a real integral.
Proof idea: Mathlib's formula for the `eLpNorm` of a function of `L^p` as a real integral, at
`p = 2`. -/
theorem eLpNorm_two_eq_sqrt {h : β → F} (hh : MemLp h 2 σ) :
    eLpNorm h 2 σ = ENNReal.ofReal (Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂σ)) := by
  rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

/-- For `y ≥ 0`, the square of the norm of `√y` is `y`. -/
private theorem norm_sqrt_sq {y : ℝ} (hy : 0 ≤ y) : ‖Real.sqrt y‖ ^ 2 = y := by
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hy]

/-- The square root of a nonnegative integrable function is in `L^2`. -/
private theorem memLp_sqrt {N : α → ℝ} (h0 : ∀ t, 0 ≤ N t) (hN : Integrable N τ) :
    MemLp (fun t ↦ Real.sqrt (N t)) 2 τ := by
  rw [memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable hN.aestronglyMeasurable)]
  exact hN.congr (Eventually.of_forall fun t ↦ (norm_sqrt_sq (h0 t)).symm)

/-- **The mixed norm with `q = 2` as the norm of a real function of the first variable.** Let `g`
be a function on a product `α × β` of two measurable spaces with values in a normed group, and
let `τ`, `σ` be measures on `α`, `β` such that for `τ`-almost every `t` the slice `x ↦ g (t, x)`
is in `L^2(σ)`. Then for every exponent `p` in `[0, ∞]`,
`mixedNorm p 2 g τ σ = eLpNorm (fun t ↦ √(∫ x, ‖g (t, x)‖ ^ 2 ∂σ)) p τ`.
No measurability in `t` is assumed: both sides are `∞` if the function of `t` on the right is not
almost everywhere strongly measurable.

Why it matters: every identity of this file for `q = 2` starts here: the mixed norm is the norm
of one real function of the first variable.
Proof idea: for almost every `t` the inner norm is the square root of the integral
(`eLpNorm_two_eq_sqrt`), and the `eLpNorm` depends on a function only almost everywhere. -/
theorem mixedNorm_two_eq {g : α × β → F} (hg : ∀ᵐ t ∂τ, MemLp (fun x ↦ g (t, x)) 2 σ)
    (p : ℝ≥0∞) :
    mixedNorm p 2 g τ σ = eLpNorm (fun t ↦ Real.sqrt (∫ x, ‖g (t, x)‖ ^ 2 ∂σ)) p τ := by
  have h : (fun t ↦ eLpNorm (fun x ↦ g (t, x)) 2 σ) =ᵐ[τ]
      ENNReal.ofReal ∘ fun t ↦ Real.sqrt (∫ x, ‖g (t, x)‖ ^ 2 ∂σ) :=
    hg.mono fun t ht ↦ eLpNorm_two_eq_sqrt ht
  rw [mixedNorm, eLpNorm_congr_ae h,
    eLpNorm_ofReal _ (Eventually.of_forall fun t ↦ Real.sqrt_nonneg _)]

/-- **The norm of `L^2(τ; L^2(σ))` as a real integral.** Let `g` be a function on a product
`α × β` of two measurable spaces with values in a normed group, and let `τ`, `σ` be measures on
`α`, `β`. If for `τ`-almost every `t` the slice `x ↦ g (t, x)` is in `L^2(σ)`, and the function
`t ↦ ∫ x, ‖g (t, x)‖ ^ 2 ∂σ` is integrable for `τ`, then
`mixedNorm 2 2 g τ σ = ENNReal.ofReal (√(∫ t, ∫ x, ‖g (t, x)‖ ^ 2 ∂σ ∂τ))`.

Why it matters: the norm of `L^2(τ; L^2(σ))` is the square root of the double integral, the
form in which the lower bound for the force of a flow is proved.
Proof idea: `mixedNorm_two_eq` for `p = 2`, then `eLpNorm_two_eq_sqrt` for the square root of
the inner integral, which is in `L^2(τ)` because its square is integrable. -/
theorem mixedNorm_two_two_eq {g : α × β → F} (hg : ∀ᵐ t ∂τ, MemLp (fun x ↦ g (t, x)) 2 σ)
    (hint : Integrable (fun t ↦ ∫ x, ‖g (t, x)‖ ^ 2 ∂σ) τ) :
    mixedNorm 2 2 g τ σ = ENNReal.ofReal (Real.sqrt (∫ t, ∫ x, ‖g (t, x)‖ ^ 2 ∂σ ∂τ)) := by
  have h0 (t : α) : 0 ≤ ∫ x, ‖g (t, x)‖ ^ 2 ∂σ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [mixedNorm_two_eq hg, eLpNorm_two_eq_sqrt (memLp_sqrt h0 hint)]
  simp only [norm_sqrt_sq (h0 _)]

/-- **The norm of `L^1(τ; L^2(σ))` as a real integral.** Let `g` be a function on a product
`α × β` of two measurable spaces with values in a normed group, and let `τ`, `σ` be measures on
`α`, `β`. If for `τ`-almost every `t` the slice `x ↦ g (t, x)` is in `L^2(σ)`, and the function
`t ↦ √(∫ x, ‖g (t, x)‖ ^ 2 ∂σ)` is integrable for `τ`, then
`mixedNorm 1 2 g τ σ = ENNReal.ofReal (∫ t, √(∫ x, ‖g (t, x)‖ ^ 2 ∂σ) ∂τ)`.

Why it matters: the norm of `L^1(τ; L^2(σ))` is the integral of the square root, the first
factor of the product bound for the force of a flow.
Proof idea: `mixedNorm_two_eq` for `p = 1`; the `eLpNorm` with exponent one of an integrable
nonnegative function is its integral. -/
theorem mixedNorm_one_two_eq {g : α × β → F} (hg : ∀ᵐ t ∂τ, MemLp (fun x ↦ g (t, x)) 2 σ)
    (hint : Integrable (fun t ↦ Real.sqrt (∫ x, ‖g (t, x)‖ ^ 2 ∂σ)) τ) :
    mixedNorm 1 2 g τ σ = ENNReal.ofReal (∫ t, Real.sqrt (∫ x, ‖g (t, x)‖ ^ 2 ∂σ) ∂τ) := by
  rw [mixedNorm_two_eq hg, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _)]

end General

/-! ## Continuous fields of compact support on space-time -/

section SpaceTime

variable {F : Type*} [NormedAddCommGroup F]

/-- The slice at a time `t` of a field of compact support on space-time has compact support. -/
private theorem hasCompactSupport_slice {f : SpaceTime → F} (hc : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport fun x : Space ↦ f (t, x) :=
  HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, x), h, rfl⟩

/-- Every slice of a continuous field of compact support on space-time is in `L^2(ℝ³)`. -/
private theorem memLp_slice {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    (t : ℝ) : MemLp (fun x : Space ↦ f (t, x)) 2 volume :=
  (hf.comp (Continuous.prodMk_right t)).memLp_of_hasCompactSupport (hasCompactSupport_slice hc t)

/-- The spatial integral of `‖f‖ ^ 2` is nonnegative. -/
private theorem sqNorm_nonneg (f : SpaceTime → F) (t : ℝ) : 0 ≤ ∫ x : Space, ‖f (t, x)‖ ^ 2 :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- For a continuous field `f` of compact support on space-time, the function
`t ↦ ∫ x, ‖f (t, x)‖ ^ 2` is integrable for every measure on the time axis that is finite on
compact sets. -/
private theorem integrable_sqNorm {f : SpaceTime → F} (hf : Continuous f)
    (hc : HasCompactSupport f) (τ : Measure ℝ) [IsFiniteMeasureOnCompacts τ] :
    Integrable (fun t ↦ ∫ x : Space, ‖f (t, x)‖ ^ 2) τ := by
  have hcont : Continuous fun z : SpaceTime ↦ ‖f z‖ ^ 2 := hf.norm.pow 2
  have hsupp : HasCompactSupport fun z : SpaceTime ↦ ‖f z‖ ^ 2 :=
    hc.norm.comp_left (g := fun r : ℝ ↦ r ^ 2) (by simp)
  have h : Integrable (fun z : SpaceTime ↦ ‖f z‖ ^ 2) (τ.prod volume) :=
    hcont.integrable_of_hasCompactSupport hsupp
  exact h.integral_prod_left

/-- For a continuous field `f` of compact support on space-time, the function
`t ↦ √(∫ x, ‖f (t, x)‖ ^ 2)` is integrable for every measure on the time axis that is finite on
compact sets. -/
private theorem integrable_sqrt_sqNorm {f : SpaceTime → F} (hf : Continuous f)
    (hc : HasCompactSupport f) (τ : Measure ℝ) [IsFiniteMeasureOnCompacts τ] :
    Integrable (fun t ↦ Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) τ := by
  have hmem : MemLp (fun t ↦ Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) 2 τ :=
    memLp_sqrt (sqNorm_nonneg f) (integrable_sqNorm hf hc τ)
  have h0 (t : ℝ) (ht : t ∉ Prod.fst '' tsupport f) :
      Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2) = 0 := by
    have hz (x : Space) : f (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨(t, x), h, rfl⟩
    simp [hz]
  exact memLp_one_iff_integrable.1 (hmem.mono_exponent_of_measure_support_ne_top h0
    (hc.isCompact.image continuous_fst).measure_lt_top.ne one_le_two)

/-- **The norm of `L^p_t L^2_x` of a continuous field of compact support.** For every continuous
field `f` of compact support on space-time `ℝ × ℝ³`, with values in a normed group, every
exponent `p` in `[0, ∞]` and every measure `τ` on the time axis,
`mixedNorm p 2 f τ volume = eLpNorm (fun t ↦ √(∫ x, ‖f (t, x)‖ ^ 2)) p τ`:
the norm of `L^p_t L^2_x` is the norm of `L^p(τ)` of the real function `t ↦ ‖f (t, ·)‖_{L^2}`.
For a velocity field this function is `NavierStokesR3.CompactEnergy.l2Norm f`.

Why it matters: for the fields of the library the mixed norms with `q = 2` are norms of the
function `l2Norm f` of the energy estimates; an `example` at the end of the file states this.
Proof idea: `mixedNorm_two_eq`; every slice of a continuous field of compact support is
continuous with compact support, so it is in `L^2`. -/
theorem mixedNorm_two {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    (p : ℝ≥0∞) (τ : Measure ℝ) :
    mixedNorm p 2 f τ volume =
      eLpNorm (fun t ↦ Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) p τ :=
  mixedNorm_two_eq (Eventually.of_forall (memLp_slice hf hc)) p

/-- **The norm of `L^2_t L^2_x` of a continuous field of compact support.** For every continuous
field `f` of compact support on space-time `ℝ × ℝ³`, with values in a normed group, and every
measure `τ` on the time axis that is finite on compact sets,
`mixedNorm 2 2 f τ volume = ENNReal.ofReal (√(∫ t, ∫ x, ‖f (t, x)‖ ^ 2 ∂volume ∂τ))`.
For `τ = volume` the norm is over all times.

Why it matters: for the fields that occur, the forces of the flows, no integrability has to be
assumed.
Proof idea: `mixedNorm_two_two_eq`. The slices are in `L^2`, and `t ↦ ∫ x, ‖f (t, x)‖ ^ 2` is
integrable for `τ` by Fubini's theorem, because `‖f‖ ^ 2` is continuous with compact support. -/
theorem mixedNorm_two_two {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    (τ : Measure ℝ) [IsFiniteMeasureOnCompacts τ] :
    mixedNorm 2 2 f τ volume =
      ENNReal.ofReal (Real.sqrt (∫ t, ∫ x : Space, ‖f (t, x)‖ ^ 2 ∂volume ∂τ)) :=
  mixedNorm_two_two_eq (Eventually.of_forall (memLp_slice hf hc)) (integrable_sqNorm hf hc τ)

/-- **The norm of `L^1_t L^2_x` of a continuous field of compact support.** For every continuous
field `f` of compact support on space-time `ℝ × ℝ³`, with values in a normed group, and every
measure `τ` on the time axis that is finite on compact sets,
`mixedNorm 1 2 f τ volume = ENNReal.ofReal (∫ t, √(∫ x, ‖f (t, x)‖ ^ 2 ∂volume) ∂τ)`.
For `τ = volume` the norm is over all times.

Why it matters: the same for the norm of `L^1_t L^2_x`, the first factor of the product bound.
Proof idea: `mixedNorm_one_two_eq`. The square root of the inner integral is square integrable
and vanishes outside a compact set of times, so it is integrable for `τ`. -/
theorem mixedNorm_one_two {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    (τ : Measure ℝ) [IsFiniteMeasureOnCompacts τ] :
    mixedNorm 1 2 f τ volume =
      ENNReal.ofReal (∫ t, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2 ∂volume) ∂τ) :=
  mixedNorm_one_two_eq (Eventually.of_forall (memLp_slice hf hc))
    (integrable_sqrt_sqNorm hf hc τ)

/-- **The norm of `L^2_t L^2_x` over `(0, T)` as a real integral.** For every continuous field
`f` of compact support on space-time `ℝ × ℝ³`, with values in a normed group, and every real `T`,
`mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume =
  ENNReal.ofReal (√(∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2))`.
The inner integral is the Bochner integral over `ℝ³`, the outer one the interval integral. For
`T ≤ 0` both sides are zero: the interval `(0, T)` is empty, the interval integral is at most
zero, and `Real.sqrt` of a negative real is zero.

Why it matters: the infimum of `NavierStokes.Experiments.ViscosityLaw` is taken over the norm
on the left, and the lower bound `NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` for the force
of a flow is stated with the integral on the right. The identity lets one bound the other.
Proof idea: `mixedNorm_two_two` for the Lebesgue measure on `(0, T)`. For `T ≥ 0` the integral
over `(0, T)` is the interval integral, and for `T ≤ 0` both sides are zero. -/
@[answers force : lemma]
theorem mixedNorm_two_two_Ioo {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    (T : ℝ) :
    mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume =
      ENNReal.ofReal (Real.sqrt (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2)) := by
  rw [mixedNorm_two_two hf hc (volume.restrict (Ioo 0 T))]
  rcases le_total 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  · have h : ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2 ≤ 0 := by
      rw [intervalIntegral.integral_of_ge hT, neg_nonpos]
      exact integral_nonneg fun t ↦ sqNorm_nonneg f t
    rw [Ioo_eq_empty (not_lt.2 hT), Measure.restrict_empty, integral_zero_measure,
      Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

/-- **The norm of `L^1_t L^2_x` over `(0, T)` as a real integral.** For every continuous field
`f` of compact support on space-time `ℝ × ℝ³`, with values in a normed group, and every real `T`,
`mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume =
  ENNReal.ofReal (∫ t in 0..T, √(∫ x, ‖f (t, x)‖ ^ 2))`.
The inner integral is the Bochner integral over `ℝ³`, the outer one the interval integral. For
`T ≤ 0` both sides are zero: the interval `(0, T)` is empty, the interval integral is at most
zero, and `ENNReal.ofReal` of a negative real is zero.

Why it matters: for a velocity field the integral on the right is
`NavierStokesR3.CompactEnergy.cumulativeForceNorm f T`, the quantity of the energy estimates, so
the product bound for the force of a flow is a bound for a product of two mixed norms.
Proof idea: `mixedNorm_one_two` for the Lebesgue measure on `(0, T)`, with the same two cases
as in `mixedNorm_two_two_Ioo`. -/
theorem mixedNorm_one_two_Ioo {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    (T : ℝ) :
    mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume =
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) := by
  rw [mixedNorm_one_two hf hc (volume.restrict (Ioo 0 T))]
  rcases le_total 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  · have h : ∫ t in (0 : ℝ)..T, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2) ≤ 0 := by
      rw [intervalIntegral.integral_of_ge hT, neg_nonpos]
      exact integral_nonneg fun t ↦ Real.sqrt_nonneg _
    rw [Ioo_eq_empty (not_lt.2 hT), Measure.restrict_empty, integral_zero_measure,
      ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-! ## Inequalities for the mixed norms as inequalities between real integrals -/

/-- The integral over `0..T` of the spatial integral of `‖f‖ ^ 2` is nonnegative for `T ≥ 0`. -/
private theorem integral_sqNorm_nonneg (f : SpaceTime → F) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2 :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ sqNorm_nonneg f t

/-- **A real number below the norm of `L^2_t L^2_x` over `(0, T)`.** For every continuous field
`f` of compact support on space-time `ℝ × ℝ³`, with values in a normed group, every real `T` and
every real `c ≥ 0`,
`ENNReal.ofReal c < mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume` if and only if
`c ^ 2 < ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2`.

Why it matters: a strict lower bound for the norm of `L^2_t L^2_x` over `(0, T)` is a strict
inequality between real numbers.
Proof idea: `mixedNorm_two_two_Ioo`, then `c < √y` if and only if `c ^ 2 < y`, for `c ≥ 0`. -/
theorem ofReal_lt_mixedNorm_iff {f : SpaceTime → F} (hf : Continuous f)
    (hc : HasCompactSupport f) (T : ℝ) {c : ℝ} (h0 : 0 ≤ c) :
    ENNReal.ofReal c < mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume ↔
      c ^ 2 < ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2 := by
  rw [mixedNorm_two_two_Ioo hf hc T, ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0, Real.lt_sqrt h0]

/-- **The same with `≤`.** For every continuous field `f` of compact support on space-time
`ℝ × ℝ³`, with values in a normed group, every `T ≥ 0` and every real `c ≥ 0`,
`ENNReal.ofReal c ≤ mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume` if and only if
`c ^ 2 ≤ ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2`. The hypothesis `T ≥ 0` is needed: for `T < 0` and
`c = 0` the left side holds, and the interval integral can be negative.

Why it matters: the form with `≤` is the one that passes to the infimum over a class
(`ofReal_le_thresholdAt_Ioo_two_two_iff`).
Proof idea: `mixedNorm_two_two_Ioo`, then `c ≤ √y` if and only if `c ^ 2 ≤ y`, for `c ≥ 0` and
`y ≥ 0`. -/
theorem ofReal_le_mixedNorm_iff {f : SpaceTime → F} (hf : Continuous f)
    (hc : HasCompactSupport f) {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (h0 : 0 ≤ c) :
    ENNReal.ofReal c ≤ mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume ↔
      c ^ 2 ≤ ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2 := by
  rw [mixedNorm_two_two_Ioo hf hc T, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _),
    Real.le_sqrt h0 (integral_sqNorm_nonneg f hT)]

/-- **A real number below the product of the norms of `L^1_t L^2_x` and `L^2_t L^2_x` over
`(0, T)`.** For every continuous field `f` of compact support on space-time `ℝ × ℝ³`, with values
in a normed group, every `T ≥ 0` and every real `c ≥ 0`, `ENNReal.ofReal c` is less than
`mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume *
  mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume`
if and only if
`c ^ 2 < (∫ t in 0..T, √(∫ x, ‖f (t, x)‖ ^ 2)) ^ 2 * ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2`.

Why it matters: a strict lower bound for the product of the two norms is a strict inequality
between real integrals.
Proof idea: by `mixedNorm_one_two_Ioo` and `mixedNorm_two_two_Ioo` both norms are nonnegative
real numbers; the inequality for their product is squared. -/
theorem ofReal_lt_mixedNorm_mul_iff {f : SpaceTime → F} (hf : Continuous f)
    (hc : HasCompactSupport f) {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (h0 : 0 ≤ c) :
    ENNReal.ofReal c < mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume *
        mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume ↔
      c ^ 2 < (∫ t in (0 : ℝ)..T, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) ^ 2 *
        ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2 := by
  have hJ : 0 ≤ ∫ t in (0 : ℝ)..T, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ Real.sqrt_nonneg _
  rw [mixedNorm_one_two_Ioo hf hc T, mixedNorm_two_two_Ioo hf hc T, ← ENNReal.ofReal_mul hJ,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0,
    ← sq_lt_sq₀ h0 (mul_nonneg hJ (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt (integral_sqNorm_nonneg f hT)]

/-! ## The constants `ν ^ (5/4) * T ^ (-1/4) / √6` and `ν ^ (5/2) / 6` -/

/-- The number `ν ^ (5/4) * T ^ (-1/4) / √6` is nonnegative for `ν ≥ 0` and `T ≥ 0`. -/
private theorem const_nonneg {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) :
    0 ≤ ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6 :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg hν _) (Real.rpow_nonneg hT _)) (Real.sqrt_nonneg 6)

/-- The fourth power of `ν ^ (5/4) * T ^ (-1/4) / √6` is `ν ^ 5 / (36 * T)`, for `ν ≥ 0` and
`T > 0`. -/
private theorem const_sq_sq {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) :
    ((ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) ^ 2) ^ 2 = ν ^ 5 / (36 * T) := by
  have h1 : (ν ^ (5 / 4 : ℝ)) ^ 4 = ν ^ 5 := by
    rw [← Real.rpow_natCast (ν ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hν, ← Real.rpow_natCast ν 5]
    norm_num
  have h2 : (T ^ (-(1 / 4) : ℝ)) ^ 4 = T⁻¹ := by
    rw [← Real.rpow_natCast (T ^ (-(1 / 4) : ℝ)) 4, ← Real.rpow_mul hT.le, ← Real.rpow_neg_one T]
    norm_num
  have h3 : Real.sqrt 6 ^ 4 = 36 := by
    have h : Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 := by ring
    rw [h, Real.sq_sqrt (by norm_num)]
    norm_num
  have h4 (c : ℝ) : (c ^ 2) ^ 2 = c ^ 4 := by ring
  rw [h4, div_pow, mul_pow, h1, h2, h3, ← div_eq_mul_inv, div_div, mul_comm T 36]

/-- The square of `ν ^ (5/2) / 6` is `ν ^ 5 / 36`, for `ν ≥ 0`. -/
private theorem half_const_sq {ν : ℝ} (hν : 0 ≤ ν) : (ν ^ (5 / 2 : ℝ) / 6) ^ 2 = ν ^ 5 / 36 := by
  rw [div_pow, ← Real.rpow_natCast (ν ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hν,
    ← Real.rpow_natCast ν 5]
  norm_num

/-- For `ν ≥ 0`, `T > 0` and `I ≥ 0`: `ν ^ 5 < 36 * T * I ^ 2` if and only if the square of
`ν ^ (5/4) * T ^ (-1/4) / √6` is less than `I`. -/
private theorem pow_five_lt_iff {ν T I : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) (hI : 0 ≤ I) :
    ν ^ 5 < 36 * T * I ^ 2 ↔
      (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) ^ 2 < I := by
  have h36 : (0 : ℝ) < 36 * T := mul_pos (by norm_num) hT
  rw [← sq_lt_sq₀ (sq_nonneg _) hI, const_sq_sq hν hT, div_lt_iff₀ h36, mul_comm (I ^ 2)]

/-- For `ν ≥ 0`, `T > 0` and `I ≥ 0`: `ν ^ 5 ≤ 36 * T * I ^ 2` if and only if the square of
`ν ^ (5/4) * T ^ (-1/4) / √6` is at most `I`. -/
private theorem pow_five_le_iff {ν T I : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) (hI : 0 ≤ I) :
    ν ^ 5 ≤ 36 * T * I ^ 2 ↔
      (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) ^ 2 ≤ I := by
  have h36 : (0 : ℝ) < 36 * T := mul_pos (by norm_num) hT
  rw [← sq_le_sq₀ (sq_nonneg _) hI, const_sq_sq hν hT, div_le_iff₀ h36, mul_comm (I ^ 2)]

/-- **The bound `ν ^ 5 < 36 * T * (∫∫ ‖f‖ ^ 2) ^ 2` in the notation of the mixed norm.** For
every continuous field `f` of compact support on space-time `ℝ × ℝ³`, with values in a normed
group, every `ν ≥ 0` and every `T > 0`,
`ν ^ 5 < 36 * T * (∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2) ^ 2` if and only if
`ENNReal.ofReal (ν ^ (5/4) * T ^ (-1/4) / √6) < mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume`.
The two sides are the same inequality in two notations. Neither side is proved. Nothing about a
flow is used.

Why it matters: the left side is the form of the estimate
`NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt`, the right side the form that compares with
the infimum of the norm over the class.
Proof idea: `ofReal_lt_mixedNorm_iff` for `c = ν ^ (5/4) * T ^ (-1/4) / √6`, whose fourth power
is `ν ^ 5 / (36 * T)`. -/
theorem lt_mixedNorm_iff {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) :
    ν ^ 5 < 36 * T * (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) ^ 2 ↔
      ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) <
        mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume := by
  rw [ofReal_lt_mixedNorm_iff hf hc T (const_nonneg hν hT.le)]
  exact pow_five_lt_iff hν hT (integral_sqNorm_nonneg f hT.le)

/-- **The bound for the product of the two real integrals in the notation of the mixed norms.**
For every continuous field `f` of compact support on space-time `ℝ × ℝ³`, with values in a normed
group, every `ν ≥ 0` and every `T ≥ 0`,
`ν ^ 5 < 36 * ((∫ t in 0..T, √(∫ x, ‖f (t, x)‖ ^ 2)) ^ 2 * ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2)`
if and only if `ENNReal.ofReal (ν ^ (5/2) / 6)` is less than
`mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume *
  mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume`.
Neither side is proved. Nothing about a flow is used.

Why it matters: the left side is the form of the estimate
`NavierStokesR3.Regularity.blowupAt_force_product_gt`, the right side a bound for the product
of two mixed norms.
Proof idea: `ofReal_lt_mixedNorm_mul_iff` for `c = ν ^ (5/2) / 6`, whose square is
`ν ^ 5 / 36`. -/
theorem lt_mixedNorm_mul_iff {f : SpaceTime → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) :
    ν ^ 5 < 36 * ((∫ t in (0 : ℝ)..T, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) ^ 2 *
        ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) ↔
      ENNReal.ofReal (ν ^ (5 / 2 : ℝ) / 6) <
        mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume *
          mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume := by
  rw [ofReal_lt_mixedNorm_mul_iff hf hc hT (div_nonneg (Real.rpow_nonneg hν _) (by norm_num)),
    half_const_sq hν, div_lt_iff₀ (by norm_num), mul_comm (36 : ℝ)]

end SpaceTime

/-! ## The forces of the flows with `BlowupAt ν T` and the infimum `thresholdAt` -/

/-- **The equivalence for the force of a flow.** For every flow with the properties
`BlowupAt ν T u p f K` at a viscosity `ν ≥ 0`, with force `f`,
`ν ^ 5 < 36 * T * (∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2) ^ 2` if and only if
`ENNReal.ofReal (ν ^ (5/4) * T ^ (-1/4) / √6) < mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume`.
Neither side is proved here.

Why it matters: with it the estimate `NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` becomes
`NavierStokes.Experiments.InfimumBound.lt_mixedNorm`, a lower bound for the mixed norm of the
force of every flow.
Proof idea: this is `lt_mixedNorm_iff`: of the flow it uses only that the force is continuous
with compact support and that `T > 0`. -/
theorem lt_mixedNorm_iff_of_blowupAt {ν T : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : BlowupAt ν T u p f K) (hν : 0 ≤ ν) :
    ν ^ 5 < 36 * T * (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) ^ 2 ↔
      ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) <
        mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume :=
  lt_mixedNorm_iff h.force_smooth.continuous h.force_support.1 hν h.pos

/-- **The equivalence for the product, for the force of a flow.** For every flow with the
properties `BlowupAt ν T u p f K` at a viscosity `ν ≥ 0`, with force `f`,
`ν ^ 5 < 36 * ((∫ t in 0..T, √(∫ x, ‖f (t, x)‖ ^ 2)) ^ 2 * ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2)`
if and only if `ENNReal.ofReal (ν ^ (5/2) / 6)` is less than
`mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume *
  mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume`.
This is `lt_mixedNorm_mul_iff`: of the flow it uses only that the force is continuous with
compact support and that `T ≥ 0`. Neither side is proved here.

Why it matters: with it the estimate `NavierStokesR3.Regularity.blowupAt_force_product_gt`
becomes `NavierStokes.Experiments.InfimumBound.lt_mixedNorm_mul`, a lower bound for the product
of the norms of `L^1_t L^2_x` and `L^2_t L^2_x` of the force of every flow with blowup.
Proof idea: `lt_mixedNorm_mul_iff` applies, because the singular time of a flow is positive. -/
@[answers force : all]
theorem lt_mixedNorm_mul_iff_of_blowupAt {ν T : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : BlowupAt ν T u p f K) (hν : 0 ≤ ν) :
    ν ^ 5 < 36 * ((∫ t in (0 : ℝ)..T, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) ^ 2 *
        ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) ↔
      ENNReal.ofReal (ν ^ (5 / 2 : ℝ) / 6) <
        mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume *
          mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume :=
  lt_mixedNorm_mul_iff h.force_smooth.continuous h.force_support.1 hν h.pos.le

/-- **A real lower bound for the infimum of the norm of `L^2_t L^2_x` over `(0, T)`.** For all
real `ν`, `T` and every real `c ≥ 0`,
`ENNReal.ofReal c ≤ thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T))` if and only if
`c ^ 2 ≤ ∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2` for every flow with the properties
`BlowupAt ν T u p f K`. Here `thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T))` is the infimum of
the norm of `L^2_t L^2_x` over `(0, T)` of the forces of all such flows. If there is no such flow
(for instance for `T ≤ 0`), both sides hold.

Why it matters: a lower bound for the infimum over the class is the same lower bound, with `≤`,
for every flow, and this holds for every constant `c ≥ 0`.
Proof idea: a number is at most an infimum if and only if it is at most every member
(`NavierStokes.Experiments.ViscosityLaw.le_thresholdAt_iff`); then `ofReal_le_mixedNorm_iff` for
the force of each flow. -/
theorem ofReal_le_thresholdAt_Ioo_two_two_iff {ν T c : ℝ} (h0 : 0 ≤ c) :
    ENNReal.ofReal c ≤ thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T)) ↔
      ∀ (u : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space),
        BlowupAt ν T u p f K → c ^ 2 ≤ ∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2 := by
  rw [le_thresholdAt_iff]
  refine ⟨fun H u p f K h ↦ ?_, fun H f hf ↦ ?_⟩
  · exact (ofReal_le_mixedNorm_iff h.force_smooth.continuous h.force_support.1 h.pos.le h0).1
      (H f ⟨u, p, K, h⟩)
  · obtain ⟨u, p, K, h⟩ := hf
    exact (ofReal_le_mixedNorm_iff h.force_smooth.continuous h.force_support.1 h.pos.le h0).2
      (H u p f K h)

/-- **The lower bound `ν ^ (5/4) * T ^ (-1/4) / √6` for the infimum is the bound
`ν ^ 5 ≤ 36 * T * (∫∫ ‖f‖ ^ 2) ^ 2` for every flow.** For every `ν ≥ 0` and every real `T`,
`ENNReal.ofReal (ν ^ (5/4) * T ^ (-1/4) / √6) ≤ thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T))`
if and only if `ν ^ 5 ≤ 36 * T * (∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2) ^ 2` for every flow with the
properties `BlowupAt ν T u p f K`. Here `thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T))` is the
infimum of the norm of `L^2_t L^2_x` over `(0, T)` of the forces of all such flows. The
inequalities are not strict: a strict inequality for every flow gives `≤` for the infimum and
not more. For `T ≤ 0` there is no such flow and both sides hold. For `T > 0` neither side is
proved here.

Why it matters: the lower bound `ν ^ (5/4) * T ^ (-1/4) / √6` for the smallest force of a blowup
in `L^2_t L^2_x` is reduced to one estimate for each flow. The folder `NavierStokes/Regularity`
proves that estimate, and `NavierStokes.Experiments.InfimumBound.le_thresholdAt_Ioo_two_two`
draws the conclusion.
Proof idea: a number is at most an infimum if and only if it is at most every member. For each
flow `ofReal_le_mixedNorm_iff` gives an inequality between real numbers, and the fourth power
of the constant is `ν ^ 5 / (36 * T)`. -/
@[answers force unforced : all]
theorem le_thresholdAt_Ioo_two_two_iff {ν T : ℝ} (hν : 0 ≤ ν) :
    ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) ≤
        thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T)) ↔
      ∀ (u : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space),
        BlowupAt ν T u p f K →
          ν ^ 5 ≤ 36 * T * (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) ^ 2 := by
  have key {u f : VelocityField} {p : PressureField} {K : Set Space}
      (h : BlowupAt ν T u p f K) :
      ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) ≤
          mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume ↔
        ν ^ 5 ≤ 36 * T * (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) ^ 2 :=
    (ofReal_le_mixedNorm_iff h.force_smooth.continuous h.force_support.1 h.pos.le
      (const_nonneg hν h.pos.le)).trans
        (pow_five_le_iff hν h.pos (integral_sqNorm_nonneg f h.pos.le)).symm
  rw [le_thresholdAt_iff]
  refine ⟨fun H u p f K h ↦ (key h).1 (H f ⟨u, p, K, h⟩), fun H f hf ↦ ?_⟩
  obtain ⟨u, p, K, h⟩ := hf
  exact (key h).2 (H u p f K h)

/-! ## Instances -/

-- The hypotheses of the equivalences are satisfiable: for `ν > 0` and `T > 0` there is a flow
-- with `BlowupAt ν T`, and the equivalence holds for its force.
example {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      BlowupAt ν T u P f K ∧
        (ν ^ 5 < 36 * T * (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) ^ 2 ↔
          ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) <
            mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume) := by
  obtain ⟨u, P, f, K, h, -⟩ := exists_blowupAt hν hT
  exact ⟨u, P, f, K, h, lt_mixedNorm_iff_of_blowupAt h hν.le⟩

-- The real integrals of this file are the functions `l2Sq` and `cumulativeForceNorm` of the
-- folder `NavierStokes/R3/Energy`, by definition.
example (f : VelocityField) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖f (t, x)‖ ^ 2) =
      ∫ t in (0 : ℝ)..T, CompactEnergy.l2Sq f t :=
  rfl

example (f : VelocityField) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.sqrt (∫ x : Space, ‖f (t, x)‖ ^ 2)) =
      CompactEnergy.cumulativeForceNorm f T :=
  rfl

-- The norm of `L^p_t L^2_x` of a continuous velocity field of compact support is the norm of
-- `L^p` of the function `l2Norm f`, for every measure on the time axis.
example {f : VelocityField} (hf : Continuous f) (hc : HasCompactSupport f) (p : ℝ≥0∞)
    (τ : Measure ℝ) : mixedNorm p 2 f τ volume = eLpNorm (CompactEnergy.l2Norm f) p τ :=
  mixedNorm_two hf hc p τ

-- The norm over all times of a continuous field of compact support.
example {f : VelocityField} (hf : Continuous f) (hc : HasCompactSupport f) :
    mixedNorm 2 2 f volume volume =
      ENNReal.ofReal (Real.sqrt (∫ t, ∫ x : Space, ‖f (t, x)‖ ^ 2)) :=
  mixedNorm_two_two hf hc volume

-- The norm of `L^1_t L^2_x` over `(0, T)` alone has no positive lower bound over the class: the
-- pair `(1, 2)` is above the critical line, so the infimum is zero for all `ν > 0` and `T > 0`.
-- This is why the statements for `p = 1` are about the product with the norm of `L^2_t L^2_x`.
example {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    thresholdAt ν T 1 2 (volume.restrict (Ioo 0 T)) = 0 := by
  rw [thresholdAt_Ioo_eq_mul_threshold hT,
    threshold_supercritical hν (by norm_num [scalingExponent]) Measure.restrict_le_self, mul_zero]

-- The values may be in any normed group: the identity for a scalar field.
example {q : PressureField} (hq : Continuous q) (hc : HasCompactSupport q) (T : ℝ) :
    mixedNorm 2 2 q (volume.restrict (Ioo 0 T)) volume =
      ENNReal.ofReal (Real.sqrt (∫ t in (0 : ℝ)..T, ∫ x : Space, ‖q (t, x)‖ ^ 2)) :=
  mixedNorm_two_two_Ioo hq hc T

end NavierStokes.Experiments.NormBridge
