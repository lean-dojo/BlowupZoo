/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Questions.NavierStokes

/-!
# Mixed Lebesgue norms and their scaling

## Motivation

How does the norm of `L^p_t L^q_x` of a field on space-time change under an affine change of
both variables? This is a module of general lemmas. The results that use it, in
`NavierStokes.Relax.Scaling`, answer question `unforced` (from Hou's second question) for the
size of the force along rescalings: how small the force of a blowup from rest can be made in
the weaker, the critical and the stronger norms (thought experiment `force-size`).

## The idea

The mixed norm of a function `g` of two variables is the `L^p` norm in the first variable of
the `L^q` norm in the second variable of the slice `x ↦ g (t, x)`. A dilation by `r` in
dimension `n` multiplies an `L^p` norm by `|r|^(-n/p)`, because the image of the Lebesgue
measure under the dilation is `|r|^(-n)` times the measure, and a translation changes nothing.
For the mixed norm this is used twice: for each slice, and then for the slice norm as a
function of the first variable. The law in one variable holds for every function: if the
function is not almost everywhere strongly measurable, both sides are `∞`. So the mixed law
needs no measurability hypothesis either.

In Lean, `MeasureTheory.mixedNorm p q g μ ν` takes both norms with Mathlib's `eLpNorm`. On
space-time `ℝ × E`, with `E` a finite-dimensional real normed space, this is the norm of
`L^p_t L^q_x`. For additive Haar measures on two finite-dimensional real normed spaces, nonzero
reals `c`, `b` and all `a`, `d`, `e`, the law is
`‖(t, x) ↦ a • g (c • t + d, b • x + e)‖ = |a| |c|^(-m/p) |b|^(-n/q) ‖g‖`,
with `m`, `n` the dimensions of the two spaces. It holds for all exponents `p`, `q` in `[0, ∞]`
(with `1/∞ = 0` and `1/0 = 0`). At exponent `0`, `eLpNorm` of an almost everywhere strongly
measurable function is `0`. So the cases `p = 0` and `q = 0` carry no information; they are not
excluded because the law holds there as well.

The module also proves what the statements on the force need beside the law. A continuous
function of compact support has a finite mixed norm. The mixed norm of a continuous function
with both exponents `∞` is its supremum norm. The mixed norm of a continuous function over an
open set of the first variable vanishes exactly when the function vanishes there. The mixed
norm over a measurable set `s` of the first variable is the mixed norm for the restricted
measure `μ.restrict s`, and the scaling law is proved for it as well.

## Main results

* **definition** `MeasureTheory.mixedNorm p q g μ ν`: the mixed norm
  `eLpNorm (fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν) p μ`, with values in `ℝ≥0∞`. The measures
  default to `volume`.
* **general lemma** `MeasureTheory.eLpNorm_comp_smul_add`: for an additive Haar measure on a
  finite-dimensional real normed space `E`, `r ≠ 0`, every `v`, every function `h` and every
  exponent `p` in `[0, ∞]`,
  `eLpNorm (fun x ↦ h (r • x + v)) p μ = |r|^(-dim E / p) * eLpNorm h p μ`.
* **general lemma** `MeasureTheory.mixedNorm_smul_comp_smul_add`: the affine law above, for additive
  Haar measures on two finite-dimensional real normed spaces, nonzero `c`, `b`, all `a`, `d`, `e`,
  all exponents `p`, `q` in `[0, ∞]` and every function `g` with values in a real normed space,
  without a measurability hypothesis.
* **general lemma** `MeasureTheory.mixedNorm_restrict`: for every function, all exponents and all
  measures, the mixed norm over a measurable set `s` of the first variable is the mixed norm of
  the function set to zero for `t ∉ s`.
* **general lemma** `MeasureTheory.mixedNorm_restrict_eq_of_subset`: the mixed norm over a
  measurable set of the first variable does not change when the set grows by points where the
  function vanishes.
* **general lemma** `MeasureTheory.mixedNorm_restrict_smul_comp_smul_add`: the affine law over a
  measurable set of the first variable and its preimage, in the setting of
  `mixedNorm_smul_comp_smul_add`.
* **general lemma** `MeasureTheory.StronglyMeasurable.eLpNorm_prod_right`: for a jointly strongly
  measurable `g`, an s-finite measure `ν` and every exponent `q` in `[0, ∞]`, the norm of the
  slice is a measurable function of the parameter.
* **general lemma** `MeasureTheory.mixedNorm_le_of_bound`: for an s-finite `ν`, a strongly
  measurable function bounded by `C` that vanishes off `A × B` has mixed norm at most
  `C μ(A)^(1/p) ν(B)^(1/q)`.
* **general lemma** `Continuous.mixedNorm_lt_top`: on spaces whose open sets are measurable, for
  measures that are finite on compact sets, `ν` s-finite, a continuous function of compact support
  has a finite mixed norm, for all exponents.
* **general lemma** `MeasureTheory.mixedNorm_eq_zero_iff_ae`: for continuous slices, nonzero
  exponents and `ν` positive on nonempty open sets, `mixedNorm p q g μ ν = 0` exactly when almost
  every slice is zero.
* **general lemma** `Continuous.mixedNorm_restrict_eq_zero_iff`: for a continuous `g`, nonzero
  exponents, measures that are positive on nonempty open sets and an open set `U` of the first
  variable (a space whose open sets are measurable), `mixedNorm p q g (μ.restrict U) ν = 0` exactly
  when `g` vanishes on `U × β`. This can fail for a measurable set that is not open: a singleton has
  Lebesgue measure zero.
* **general lemma** `Continuous.mixedNorm_top_top`: for a continuous `g` and measures that are
  positive on nonempty open sets, on spaces whose open sets are measurable, the second factor or the
  space of values second countable, `mixedNorm ∞ ∞ g μ ν` is the supremum of `‖g‖`.

## Relations

* The mathematics uses Mathlib only.
* Inside the module: `MeasureTheory.mixedNorm_comp_smul_add` (the law without the factor `a`)
  applies `eLpNorm_comp_smul_add` to each slice and then to the slice norm.
  `mixedNorm_smul_comp_smul_add` is its corollary with `MeasureTheory.mixedNorm_const_smul`.
  `mixedNorm_restrict_smul_comp_smul_add` is the corollary of `mixedNorm_smul_comp_smul_add`
  for the function set to zero outside the set (`mixedNorm_restrict`).
  `Continuous.mixedNorm_lt_top` is a corollary of `mixedNorm_le_of_bound`, and
  `Continuous.mixedNorm_restrict_eq_zero_iff` of `mixedNorm_eq_zero_iff_ae`.
* Used by `NavierStokes.Relax.Scaling`: `NavierStokesR3.mixedNorm_parabolic_restrict` is
  `mixedNorm_restrict_smul_comp_smul_add` for the parabolic change of variables
  `(t, x) ↦ (l² t + d, l x)` on `ℝ × ℝ³`. From it come the laws
  `NavierStokesR3.ParabolicScaling.mixedNorm_force` and `NavierStokesR3.mixedNorm_dilate_force`
  for the rescaled forces, and with them the statements
  `NavierStokesR3.exists_small_force_supercritical`, `NavierStokesR3.exists_force_critical` and
  `NavierStokesR3.exists_small_force_subcritical`. The last two use
  `Continuous.mixedNorm_lt_top` for the force of a flow of Theorem 1.1.
  `NavierStokesR3.mixedNorm_Ioo_pos` uses `mixedNorm_restrict_eq_of_subset` and
  `Continuous.mixedNorm_restrict_eq_zero_iff`.
* `eLpNorm_comp_smul_add` is also used by `NavierStokes.Experiments.Superposition` and
  `NavierStokes.Experiments.ViscosityLaw`.
* The tag `answers` on `mixedNorm_smul_comp_smul_add` names the question `unforced` of
  `Questions.NavierStokes`.

## What stays open

Nothing is proved about the triangle inequality, Hölder's inequality or duality for mixed norms,
about Sobolev or Besov norms, or about mixed norms as norms of Bochner classes. For exponents in
`(0, 1)` the mixed norm is only a quasinorm; this is not proved here.

## Implementation notes

Only Mathlib is imported for the mathematics; `Questions.NavierStokes` is imported for the tag
`answers`. PDEAtlas has `MeasureTheory.eLpNorm_comp_smul`, the case `v = 0` of
`MeasureTheory.eLpNorm_comp_smul_add` with a measurability hypothesis, which the present
definition of `eLpNorm` makes unnecessary, and `Measurable.eLpNorm_prod_right`, which for values
in a normed group and a finite positive exponent is a case of
`MeasureTheory.StronglyMeasurable.eLpNorm_prod_right`.

## References

* A. Benedek and R. Panzone, *The space `L^P`, with mixed norm*, Duke Math. J. 28 (1961),
  no. 3, 301–324,
  [doi:10.1215/S0012-7094-61-02828-9](https://doi.org/10.1215/S0012-7094-61-02828-9).
  The definition of the mixed norm.
-/

noncomputable section

namespace MeasureTheory

open Set Filter
open Module (finrank)
open scoped ENNReal NNReal

/-! ## The `L^p` norm under an affine dilation -/

/-- A finite constant factor comes out of the `eLpNorm` of a function with values in `ℝ≥0∞`,
for every exponent and without any measurability assumption. -/
theorem eLpNorm_const_mul_of_ne_top {α : Type*} [MeasurableSpace α] {c : ℝ≥0∞}
    (hc : c ≠ ∞) (f : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun t ↦ c * f t) p μ = c * eLpNorm f p μ := by
  lift c to ℝ≥0 using hc
  exact eLpNorm_const_smul_nnreal (f := f) (c := c) (p := p) (μ := μ)

/-- The factor that a dilation by `r` contributes to an `L^p` norm in dimension `n`, in the two
forms that Mathlib and this file use. -/
private theorem ofReal_abs_inv_pow_rpow (r : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    ENNReal.ofReal |(r ^ n)⁻¹| ^ (1 / p).toReal =
      ENNReal.ofReal (|r| ^ (-(n : ℝ) / p.toReal)) := by
  rw [one_div, ENNReal.toReal_inv,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (inv_nonneg.2 ENNReal.toReal_nonneg),
    abs_inv, abs_pow, ← Real.rpow_natCast, ← Real.rpow_neg (abs_nonneg r),
    ← Real.rpow_mul (abs_nonneg r), div_eq_mul_inv]

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- **The `L^p` norm of a function composed with an affine dilation.** Let `μ` be an additive
Haar measure on a finite-dimensional real normed space `E`, `r ≠ 0` and `v : E`. For every
function `h` on `E` and every exponent `p` in `[0, ∞]`,
`eLpNorm (fun x ↦ h (r • x + v)) p μ = |r| ^ (-dim E / p) * eLpNorm h p μ`,
where the exponent of `|r|` is `0` for `p = ∞` and for `p = 0`. No measurability of `h` is
assumed: both sides are `∞` when `h` is not almost everywhere strongly measurable.

Why it matters: it is the law in one variable behind every scaling law of this module, and it
holds for arbitrary functions, so those laws hold for arbitrary fields.
Proof idea: the translation and the dilation are measurable embeddings, so the norm of the
composition is the norm of `h` for the image measure; the translation preserves the Haar
measure and the dilation multiplies it by `|r| ^ (-dim E)`. -/
theorem eLpNorm_comp_smul_add (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : r ≠ 0) (v : E)
    (h : E → ε) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ h (r • x + v)) p μ =
      ENNReal.ofReal (|r| ^ (-(finrank ℝ E : ℝ) / p.toReal)) * eLpNorm h p μ := by
  have hc : ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (pow_ne_zero _ hr)))).ne'
  have hadd : eLpNorm (fun x ↦ h (x + v)) p μ = eLpNorm h p μ := by
    have key := (measurableEmbedding_addRight v).eLpNorm_map_measure (g := h) (p := p) (μ := μ)
    rw [map_add_right_eq_self μ v] at key
    exact key.symm
  have hsmul : eLpNorm (fun x ↦ h (r • x + v)) p μ =
      eLpNorm (fun x ↦ h (x + v)) p (Measure.map (fun x : E ↦ r • x) μ) :=
    ((measurableEmbedding_const_smul₀ (α := E) hr).eLpNorm_map_measure
      (g := fun x ↦ h (x + v))).symm
  rw [hsmul, Measure.map_addHaar_smul μ hr, eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul,
    ofReal_abs_inv_pow_rpow, hadd]

end Affine

/-! ## The mixed norm -/

section Defs

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]

/-- The mixed Lebesgue norm `‖g‖_{L^p(μ; L^q(ν))}` of a function `g` on `α × β`: the `L^p(μ)`
norm in `t` of the `L^q(ν)` norm of the slice `x ↦ g (t, x)`, both Mathlib's `eLpNorm`, with
values in `ℝ≥0∞`. On space-time `ℝ × E` with the Lebesgue measures (the default) this is the norm
of `L^p_t L^q_x`; for exponents in `(0, 1)` it is only a quasinorm. It is the iterated norm of
the field `g`: a finite value does not certify that `g` is jointly measurable or that
`t ↦ g (t, ·)` belongs to a Bochner space, and for `q = ∞` it is in general not the norm of a
strongly measurable map into `L^∞`.

The conventions are those of `eLpNorm`: the exponent `∞` gives the essential supremum, the norm of
a function that is not almost everywhere strongly measurable is `∞` (so the mixed norm is `∞` if
the slice norm is not almost everywhere measurable in `t`), and at exponent `0` the norm of an
almost everywhere strongly measurable function is `0`. -/
def mixedNorm (p q : ℝ≥0∞) (g : α × β → F) (μ : Measure α := by volume_tac)
    (ν : Measure β := by volume_tac) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν) p μ

/-- The mixed norm is absolutely homogeneous: `‖a • g‖ = ‖a‖ ‖g‖` for every scalar `a` of a
normed division ring acting on the values, every function `g`, and all exponents and measures. -/
theorem mixedNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (a : 𝕜) (g : α × β → F) (p q : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    mixedNorm p q (a • g) μ ν = ‖a‖ₑ * mixedNorm p q g μ ν := by
  have h (t : α) : eLpNorm (fun x ↦ (a • g) (t, x)) q ν =
      ‖a‖ₑ * eLpNorm (fun x ↦ g (t, x)) q ν :=
    eLpNorm_const_smul a (fun x ↦ g (t, x)) q ν
  rw [mixedNorm, funext h]
  exact eLpNorm_const_mul_of_ne_top (by simp) _ p μ

/-- The mixed norm for the restriction of `μ` to a measurable set `s` of the first variable is
the mixed norm for `μ` of the function that is set to zero at the points `(t, x)` with `t ∉ s`,
for every function and all exponents.

Why it matters: a mixed norm over a set of times, for instance over the times before the
singular time, becomes a mixed norm over all times, to which the scaling law applies.
Proof idea: setting `g` to zero for `t ∉ s` sets its slice norm to zero for `t ∉ s`, and the
`L^p` norm of a function set to zero outside a measurable set is its `L^p` norm for the
restricted measure. -/
theorem mixedNorm_restrict {s : Set α} (hs : MeasurableSet s) (g : α × β → F) (p q : ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    mixedNorm p q g (μ.restrict s) ν = mixedNorm p q ((Prod.fst ⁻¹' s).indicator g) μ ν := by
  have h : (fun t ↦ eLpNorm (fun x ↦ (Prod.fst ⁻¹' s).indicator g (t, x)) q ν) =
      s.indicator fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν := by
    funext t
    by_cases ht : t ∈ s
    · have h1 : (fun x ↦ (Prod.fst ⁻¹' s).indicator g (t, x)) = fun x ↦ g (t, x) :=
        funext fun x ↦ indicator_of_mem (show (t, x) ∈ Prod.fst ⁻¹' s from ht) g
      rw [h1, indicator_of_mem ht]
    · have h1 : (fun x ↦ (Prod.fst ⁻¹' s).indicator g (t, x)) = 0 :=
        funext fun x ↦ indicator_of_notMem (show (t, x) ∉ Prod.fst ⁻¹' s from ht) g
      rw [h1, indicator_of_notMem ht, eLpNorm_zero]
  rw [mixedNorm, mixedNorm, h, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

/-- If `s ⊆ s'` are measurable sets of the first variable and `g` vanishes at the points `(t, x)`
with `t` in `s' \ s`, then the mixed norms of `g` for the restrictions of `μ` to `s` and to `s'`
agree, for all exponents.

Why it matters: for a force that vanishes at the times `t ≤ 0` the norms over `(0, T)` and over
the times `t < T` agree; `NavierStokesR3.mixedNorm_Ioo_pos` uses this.
Proof idea: the functions set to zero outside `s` and outside `s'` are equal; apply
`mixedNorm_restrict` on both sides. -/
theorem mixedNorm_restrict_eq_of_subset {s s' : Set α} (hs : MeasurableSet s)
    (hs' : MeasurableSet s') (hss : s ⊆ s') {g : α × β → F}
    (h0 : ∀ t ∈ s' \ s, ∀ x, g (t, x) = 0) (p q : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    mixedNorm p q g (μ.restrict s) ν = mixedNorm p q g (μ.restrict s') ν := by
  have h : (Prod.fst ⁻¹' s).indicator g = (Prod.fst ⁻¹' s').indicator g := by
    funext z
    by_cases hz : z.1 ∈ s
    · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' s from hz),
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' s' from hss hz)]
    · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' s from hz)]
      by_cases hz' : z.1 ∈ s'
      · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' s' from hz')]
        exact (h0 z.1 ⟨hz', hz⟩ z.2).symm
      · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' s' from hz')]
  rw [mixedNorm_restrict hs, mixedNorm_restrict hs', h]

end Defs

/-! ## The affine scaling law -/

section Scaling

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]

/-- The mixed norm of a function composed with affine dilations of both variables. Let `μ`, `ν`
be additive Haar measures on finite-dimensional real normed spaces `V`, `E`, let `c`, `b` be
nonzero reals and `d : V`, `e : E`. For every function `g` on `V × E` and all exponents `p`, `q`
in `[0, ∞]`,
`‖(t, x) ↦ g (c • t + d, b • x + e)‖ = |c| ^ (-dim V / p) * |b| ^ (-dim E / q) * ‖g‖`.
No measurability is assumed. -/
theorem mixedNorm_comp_smul_add (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure E)
    [ν.IsAddHaarMeasure] {c b : ℝ} (hc : c ≠ 0) (hb : b ≠ 0) (d : V) (e : E) (g : V × E → F)
    (p q : ℝ≥0∞) :
    mixedNorm p q (fun z ↦ g (c • z.1 + d, b • z.2 + e)) μ ν =
      ENNReal.ofReal (|c| ^ (-(finrank ℝ V : ℝ) / p.toReal) *
        |b| ^ (-(finrank ℝ E : ℝ) / q.toReal)) * mixedNorm p q g μ ν := by
  have hin (t : V) : eLpNorm (fun x ↦ g (t, b • x + e)) q ν =
      ENNReal.ofReal (|b| ^ (-(finrank ℝ E : ℝ) / q.toReal)) *
        eLpNorm (fun x ↦ g (t, x)) q ν :=
    eLpNorm_comp_smul_add ν hb e (fun x ↦ g (t, x)) q
  have hout : mixedNorm p q (fun z ↦ g (c • z.1 + d, b • z.2 + e)) μ ν =
      ENNReal.ofReal (|c| ^ (-(finrank ℝ V : ℝ) / p.toReal)) *
        eLpNorm (fun t ↦ eLpNorm (fun x ↦ g (t, b • x + e)) q ν) p μ :=
    eLpNorm_comp_smul_add μ hc d (fun t ↦ eLpNorm (fun x ↦ g (t, b • x + e)) q ν) p
  rw [hout, funext hin,
    eLpNorm_const_mul_of_ne_top ENNReal.ofReal_ne_top (fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν),
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) _), mixedNorm]

/-- **The scaling law of the mixed norm.** Let `μ`, `ν` be additive Haar measures on
finite-dimensional real normed spaces `V`, `E`, let `c`, `b` be nonzero reals, `a` a real and
`d : V`, `e : E`. For every function `g` on `V × E` with values in a real normed space and all
exponents `p`, `q` in `[0, ∞]`,
`‖(t, x) ↦ a • g (c • t + d, b • x + e)‖ = |a| |c| ^ (-dim V / p) |b| ^ (-dim E / q) ‖g‖`,
where the exponent of `|c|` is `0` for `p = ∞` and `p = 0`, and likewise for `|b|` and `q`.
No measurability is assumed.

Why it matters: with `V = ℝ`, `E = ℝ³`, `c = l²`, `b = l` and `a = l³` this is the factor
`l ^ (3 - 2/p - 3/q)` for the force of a rescaled flow. Its sign decides in which norms the
force of a blowup from rest can be made small by rescaling (`NavierStokes.Relax.Scaling`).
Proof idea: pull out the factor `a` (`mixedNorm_const_smul`) and apply
`mixedNorm_comp_smul_add`, which uses the law in one variable for each slice and then for the
slice norm. -/
@[answers unforced : lemma]
theorem mixedNorm_smul_comp_smul_add [NormedSpace ℝ F] (μ : Measure V) [μ.IsAddHaarMeasure]
    (ν : Measure E) [ν.IsAddHaarMeasure] (a : ℝ) {c b : ℝ} (hc : c ≠ 0) (hb : b ≠ 0) (d : V)
    (e : E) (g : V × E → F) (p q : ℝ≥0∞) :
    mixedNorm p q (fun z ↦ a • g (c • z.1 + d, b • z.2 + e)) μ ν =
      ENNReal.ofReal (|a| * |c| ^ (-(finrank ℝ V : ℝ) / p.toReal) *
        |b| ^ (-(finrank ℝ E : ℝ) / q.toReal)) * mixedNorm p q g μ ν := by
  have hsmul : mixedNorm p q (fun z ↦ a • g (c • z.1 + d, b • z.2 + e)) μ ν =
      ‖a‖ₑ * mixedNorm p q (fun z ↦ g (c • z.1 + d, b • z.2 + e)) μ ν :=
    mixedNorm_const_smul a (fun z ↦ g (c • z.1 + d, b • z.2 + e)) p q μ ν
  rw [hsmul, mixedNorm_comp_smul_add μ ν hc hb, Real.eNorm_eq_ofReal_abs, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg a), ← mul_assoc]

/-- **The scaling law of the mixed norm over a set of the first variable.** In the setting of
`mixedNorm_smul_comp_smul_add`, for every measurable set `s` of `V`, the mixed norm of
`(t, x) ↦ a • g (c • t + d, b • x + e)` over the points `t` with `c • t + d ∈ s` is
`|a| |c| ^ (-dim V / p) |b| ^ (-dim E / q)` times the mixed norm of `g` over the points of `s`.
No measurability of `g` is assumed.

Why it matters: `NavierStokesR3.mixedNorm_parabolic_restrict` is this law for the parabolic
change of variables; it gives the norms of a rescaled force before the singular time.
Proof idea: by `mixedNorm_restrict` both sides are mixed norms for `μ` of functions set to zero
outside the sets; these two functions are related by the same change of variables, and
`mixedNorm_smul_comp_smul_add` applies. -/
theorem mixedNorm_restrict_smul_comp_smul_add [NormedSpace ℝ F] (μ : Measure V)
    [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] (a : ℝ) {c b : ℝ} (hc : c ≠ 0)
    (hb : b ≠ 0) (d : V) (e : E) (g : V × E → F) (p q : ℝ≥0∞) {s : Set V}
    (hs : MeasurableSet s) :
    mixedNorm p q (fun z ↦ a • g (c • z.1 + d, b • z.2 + e))
        (μ.restrict ((fun t ↦ c • t + d) ⁻¹' s)) ν =
      ENNReal.ofReal (|a| * |c| ^ (-(finrank ℝ V : ℝ) / p.toReal) *
        |b| ^ (-(finrank ℝ E : ℝ) / q.toReal)) * mixedNorm p q g (μ.restrict s) ν := by
  have hm : MeasurableSet ((fun t : V ↦ c • t + d) ⁻¹' s) :=
    ((continuous_const_smul c).add continuous_const).measurable hs
  have h : (Prod.fst ⁻¹' ((fun t : V ↦ c • t + d) ⁻¹' s)).indicator
      (fun z : V × E ↦ a • g (c • z.1 + d, b • z.2 + e)) =
      fun z ↦ a • (Prod.fst ⁻¹' s).indicator g (c • z.1 + d, b • z.2 + e) := by
    funext z
    by_cases hz : c • z.1 + d ∈ s
    · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' ((fun t : V ↦ c • t + d) ⁻¹' s) from hz),
        indicator_of_mem (show (c • z.1 + d, b • z.2 + e) ∈ Prod.fst ⁻¹' s from hz)]
    · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' ((fun t : V ↦ c • t + d) ⁻¹' s) from hz),
        indicator_of_notMem (show (c • z.1 + d, b • z.2 + e) ∉ Prod.fst ⁻¹' s from hz),
        smul_zero]
  rw [mixedNorm_restrict hm, mixedNorm_restrict hs, h]
  exact mixedNorm_smul_comp_smul_add μ ν a hc hb d e _ p q

end Scaling

/-! ## Measurability of the slice norm and finiteness -/

section Finite

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]

/-- For a jointly strongly measurable function `g` on `α × β`, an s-finite measure `ν` on `β`
and every exponent `q` in `[0, ∞]`, the norm `eLpNorm (fun x ↦ g (t, x)) q ν` of the slice is a
measurable function of `t`.

Why it matters: the mixed norm is the `L^p` norm of the slice norm, and that is `∞` unless the
slice norm is almost everywhere measurable; the bound `mixedNorm_le_of_bound` needs this.
Proof idea: three cases. For `q = 0` the slice norm is zero. For `q = ∞` the set of the `t` at
which the essential supremum of the slice is at most `c` is the set where the measure of a
section of a measurable set vanishes. Otherwise the slice norm is a power of an integral over
the second variable, which is measurable in the parameter (Tonelli). -/
theorem StronglyMeasurable.eLpNorm_prod_right {g : α × β → F} (hg : StronglyMeasurable g)
    (q : ℝ≥0∞) (ν : Measure β) [SFinite ν] :
    Measurable fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν := by
  have hs (t : α) : AEStronglyMeasurable (fun x ↦ g (t, x)) ν :=
    (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hn : Measurable fun z : α × β ↦ ‖g z‖ₑ := hg.eNorm
  rcases eq_or_ne q 0 with rfl | hq0
  · have h0 (t : α) : eLpNorm (fun x ↦ g (t, x)) 0 ν = 0 := eLpNorm_exponent_zero (hs t)
    simp only [h0]
    exact measurable_const
  rcases eq_or_ne q ∞ with rfl | hqt
  · have htop (t : α) : eLpNorm (fun x ↦ g (t, x)) ∞ ν = eLpNormEssSup (fun x ↦ g (t, x)) ν :=
      eLpNorm_exponent_top (hs t)
    simp only [htop]
    refine measurable_of_Iic fun c ↦ ?_
    have key (t : α) : eLpNormEssSup (fun x ↦ g (t, x)) ν ≤ c ↔
        ν {x | c < ‖g (t, x)‖ₑ} = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ eLpNormEssSup_le_of_ae_eNorm_bound ?_⟩
      · have hsub : {x | c < ‖g (t, x)‖ₑ} ⊆
            {y | eLpNormEssSup (fun x ↦ g (t, x)) ν < ‖g (t, y)‖ₑ} :=
          fun x hx ↦ lt_of_le_of_lt h hx
        exact measure_mono_null hsub meas_eLpNormEssSup_lt
      · rw [ae_iff]
        simpa only [not_le] using h
    have hm : Measurable fun t ↦ ν (Prod.mk t ⁻¹' {z : α × β | c < ‖g z‖ₑ}) :=
      measurable_measure_prodMk_left (_root_.measurableSet_lt measurable_const hn)
    have hset : (fun t ↦ eLpNormEssSup (fun x ↦ g (t, x)) ν) ⁻¹' Iic c =
        (fun t ↦ ν (Prod.mk t ⁻¹' {z : α × β | c < ‖g z‖ₑ})) ⁻¹' {0} :=
      Set.ext fun t ↦ key t
    rw [hset]
    exact hm (measurableSet_singleton 0)
  · have hint (t : α) : eLpNorm (fun x ↦ g (t, x)) q ν =
        (∫⁻ x, ‖g (t, x)‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal) :=
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt (hs t)
    simp only [hint]
    exact (hn.pow_const q.toReal).lintegral_prod_right'.pow_const (1 / q.toReal)

/-- **A bound for the mixed norm of a bounded function supported in a rectangle.** Let `g` be a
jointly strongly measurable function on `α × β` with `‖g‖ ≤ C` everywhere that vanishes at
`(t, x)` whenever `t ∉ A` or `x ∉ B`. Then, for an s-finite `ν` and all exponents `p`, `q` in
`[0, ∞]`, `‖g‖ ≤ C μ(A) ^ (1 / p) ν(B) ^ (1 / q)`, with `1 / ∞ = 0` and `1 / 0 = 0`.

Why it matters: a bounded measurable function that vanishes off a rectangle of finite measure
has a finite mixed norm; `Continuous.mixedNorm_lt_top` is the case of a continuous function of
compact support.
Proof idea: each slice is bounded by `C` and vanishes off `B`, so its norm is at most
`C ν(B) ^ (1 / q)`; the slice norm vanishes for `t ∉ A`, and the same bound in the first
variable gives the factor `μ(A) ^ (1 / p)`. -/
theorem mixedNorm_le_of_bound {g : α × β → F} (hg : StronglyMeasurable g) {A : Set α}
    {B : Set β} {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (hA : ∀ t ∉ A, ∀ x, g (t, x) = 0)
    (hB : ∀ t, ∀ x ∉ B, g (t, x) = 0) (p q : ℝ≥0∞) (μ : Measure α) (ν : Measure β)
    [SFinite ν] :
    mixedNorm p q g μ ν ≤ ENNReal.ofReal C * μ A ^ p.toReal⁻¹ * ν B ^ q.toReal⁻¹ := by
  have hs (t : α) : AEStronglyMeasurable (fun x ↦ g (t, x)) ν :=
    (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hI (t : α) : eLpNorm (fun x ↦ g (t, x)) q ν ≤ ν B ^ q.toReal⁻¹ * ENNReal.ofReal C := by
    have hsupp : Function.support (fun x ↦ g (t, x)) ⊆ B := fun x hx ↦
      by_contra fun hxB ↦ hx (hB t x hxB)
    calc eLpNorm (fun x ↦ g (t, x)) q ν
        = eLpNorm (fun x ↦ g (t, x)) q (ν.restrict B) :=
          (eLpNorm_restrict_eq_of_support_subset (hs t) hsupp).symm
      _ ≤ (ν.restrict B) univ ^ q.toReal⁻¹ * ENNReal.ofReal C :=
          eLpNorm_le_of_ae_bound (hs t).restrict (Eventually.of_forall fun x ↦ hC (t, x))
      _ = ν B ^ q.toReal⁻¹ * ENNReal.ofReal C := by rw [Measure.restrict_apply_univ]
  have hIm : AEStronglyMeasurable (fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν) μ :=
    (hg.eLpNorm_prod_right q ν).aestronglyMeasurable
  have hI0 (t : α) (ht : t ∉ A) : eLpNorm (fun x ↦ g (t, x)) q ν = 0 := by
    have h0 : (fun x ↦ g (t, x)) = 0 := funext (hA t ht)
    rw [h0, eLpNorm_zero]
  have hIsupp : Function.support (fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν) ⊆ A := fun t ht ↦
    by_contra fun htA ↦ ht (hI0 t htA)
  calc mixedNorm p q g μ ν
      = eLpNorm (fun t ↦ eLpNorm (fun x ↦ g (t, x)) q ν) p (μ.restrict A) :=
        (eLpNorm_restrict_eq_of_support_subset hIm hIsupp).symm
    _ ≤ (ν B ^ q.toReal⁻¹ * ENNReal.ofReal C) • (μ.restrict A) univ ^ p.toReal⁻¹ :=
        eLpNorm_le_of_ae_eNorm_bound hIm.restrict (Eventually.of_forall hI)
    _ = ENNReal.ofReal C * μ A ^ p.toReal⁻¹ * ν B ^ q.toReal⁻¹ := by
        rw [Measure.restrict_apply_univ, smul_eq_mul]
        ring

variable [TopologicalSpace α] [TopologicalSpace β]

/-- **A continuous function of compact support has a finite mixed norm.** Let `α`, `β` be
topological spaces whose open sets are measurable, let `g` be a continuous function of compact
support on `α × β`, and let `μ`, `ν` be measures that are finite on compact sets, `ν` s-finite.
Then `mixedNorm p q g μ ν < ∞` for all exponents `p`, `q` in `[0, ∞]`.

Why it matters: the force of a flow of Theorem 1.1 is smooth with compact support, so all its
mixed norms are finite; the statements on small forces of `NavierStokes.Relax.Scaling` multiply
these finite norms by a power of the scale.
Proof idea: the function is bounded and vanishes off the product of the two projections of its
support, which are compact; apply `mixedNorm_le_of_bound`. -/
theorem _root_.Continuous.mixedNorm_lt_top [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    {g : α × β → F} (hg : Continuous g) (hc : HasCompactSupport g) (p q : ℝ≥0∞)
    (μ : Measure α) [IsFiniteMeasureOnCompacts μ] (ν : Measure β) [IsFiniteMeasureOnCompacts ν]
    [SFinite ν] : mixedNorm p q g μ ν < ∞ := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  have hz (z : α × β) (hz : z ∉ tsupport g) : g z = 0 := image_eq_zero_of_notMem_tsupport hz
  refine (mixedNorm_le_of_bound (hc.stronglyMeasurable_of_prod hg)
    (A := Prod.fst '' tsupport g) (B := Prod.snd '' tsupport g) hC
    (fun t ht x ↦ hz _ fun h ↦ ht ⟨_, h, rfl⟩) (fun t x hx ↦ hz _ fun h ↦ hx ⟨_, h, rfl⟩)
    p q μ ν).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (hc.image continuous_fst).measure_lt_top.ne))
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (hc.image continuous_snd).measure_lt_top.ne)

omit [TopologicalSpace α] in
/-- For a function `g` on `α × β` with continuous slices `x ↦ g (t, x)`, nonzero exponents `p`,
`q` and a measure `ν` that is positive on nonempty open sets, `mixedNorm p q g μ ν = 0` if and
only if the slice of `g` is zero for `μ`-almost every `t`.

Why it matters: it is the step from a vanishing norm to a vanishing function behind the
positivity of the norms of the force (`Continuous.mixedNorm_restrict_eq_zero_iff`).
Proof idea: a norm with a nonzero exponent vanishes exactly when the function vanishes almost
everywhere, and a continuous function that vanishes almost everywhere for a measure that is
positive on nonempty open sets vanishes everywhere. -/
theorem mixedNorm_eq_zero_iff_ae {g : α × β → F} (hg : ∀ t, Continuous fun x ↦ g (t, x))
    {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (μ : Measure α) (ν : Measure β)
    [ν.IsOpenPosMeasure] : mixedNorm p q g μ ν = 0 ↔ ∀ᵐ t ∂μ, ∀ x, g (t, x) = 0 := by
  have hslice (t : α) : eLpNorm (fun x ↦ g (t, x)) q ν = 0 ↔ ∀ x, g (t, x) = 0 :=
    ⟨fun ht x ↦ congrFun
        (Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff hq).1 ht) (hg t) continuous_zero) x,
      fun ht ↦ by rw [show (fun x ↦ g (t, x)) = 0 from funext ht, eLpNorm_zero]⟩
  rw [mixedNorm, eLpNorm_eq_zero_iff hp]
  exact eventually_congr (Eventually.of_forall hslice)

/-- **The mixed norm of a continuous function over an open set of the first variable.** Let `g`
be continuous on `α × β`, let the exponents `p`, `q` be nonzero, let `μ`, `ν` be positive on
nonempty open sets and let `U` be an open subset of `α`, a space whose open sets are measurable.
Then the mixed norm of `g` for the restriction of `μ` to `U` vanishes if and only if `g`
vanishes on `U × β`.

Why it matters: a continuous force that is not zero at one point `(t, x)` with `0 < t < T` has
positive mixed norms over the time interval `(0, T)`; this is how
`NavierStokesR3.mixedNorm_Ioo_pos` is proved.
Proof idea: by `mixedNorm_eq_zero_iff_ae` the slices vanish for almost every `t` in `U`. For a
fixed `x` the continuous function `t ↦ g (t, x)` then vanishes almost everywhere on the open
set `U`, so it vanishes on `U`. -/
theorem _root_.Continuous.mixedNorm_restrict_eq_zero_iff [OpensMeasurableSpace α]
    {g : α × β → F} (hg : Continuous g) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (μ : Measure α)
    [μ.IsOpenPosMeasure] (ν : Measure β) [ν.IsOpenPosMeasure] {U : Set α} (hU : IsOpen U) :
    mixedNorm p q g (μ.restrict U) ν = 0 ↔ ∀ t ∈ U, ∀ x, g (t, x) = 0 := by
  rw [mixedNorm_eq_zero_iff_ae (fun t ↦ hg.comp (Continuous.prodMk_right t)) hp hq]
  refine ⟨fun h t ht x ↦ ?_, fun h ↦ ae_restrict_of_forall_mem hU.measurableSet h⟩
  have h1 : EqOn (fun s ↦ g (s, x)) 0 U :=
    Measure.eqOn_open_of_ae_eq (h.mono fun s hs ↦ hs x) hU
      (hg.comp (Continuous.prodMk_left x)).continuousOn continuous_zero.continuousOn
  exact h1 ht

/-- **The mixed norm with both exponents `∞` of a continuous function is its supremum norm.** Let
`α`, `β` be topological spaces whose open sets are measurable, `β` or the space of values second
countable, let `g` be continuous on `α × β` and let `μ`, `ν` be positive on nonempty open sets.
Then `mixedNorm ∞ ∞ g μ ν = ⨆ z, ‖g z‖ₑ`, the supremum of `‖g‖` over all points (it may be
`∞`).

Why it matters: for continuous fields the norm of `L^∞_t L^∞_x`, one of the subcritical norms
of the force in `NavierStokes.Relax.Scaling`, is the supremum norm.
Proof idea: for a continuous function and a measure that is positive on nonempty open sets the
essential supremum is the supremum. The supremum over `x` is a lower semicontinuous function of
`t`, for which the same holds in the first variable. -/
theorem _root_.Continuous.mixedNorm_top_top [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither β F] {g : α × β → F} (hg : Continuous g) (μ : Measure α)
    [μ.IsOpenPosMeasure] (ν : Measure β) [ν.IsOpenPosMeasure] :
    mixedNorm ∞ ∞ g μ ν = ⨆ z, ‖g z‖ₑ := by
  have hs (t : α) : AEStronglyMeasurable (fun x ↦ g (t, x)) ν :=
    (hg.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  have hin (t : α) : eLpNorm (fun x ↦ g (t, x)) ∞ ν = ⨆ x, ‖g (t, x)‖ₑ := by
    rw [eLpNorm_exponent_top (hs t), eLpNormEssSup_eq_essSup_eNorm]
    exact (iSup_eq_essSup fun x a hx ↦ (isOpen_lt continuous_const
      (hg.comp (Continuous.prodMk_right t)).eNorm).measure_ne_zero ν ⟨x, hx⟩).symm
  have hlsc : LowerSemicontinuous fun t ↦ ⨆ x, ‖g (t, x)‖ₑ :=
    lowerSemicontinuous_iSup fun x ↦
      (hg.comp (Continuous.prodMk_left x)).eNorm.lowerSemicontinuous
  rw [mixedNorm, funext hin, eLpNorm_exponent_top hlsc.measurable.aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm, iSup_prod]
  exact (iSup_eq_essSup fun t a ht ↦ (hlsc.isOpen_preimage a).measure_ne_zero μ ⟨t, ht⟩).symm

end Finite

end MeasureTheory
