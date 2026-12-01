/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.LConvolution

/-!
# Convolution of functions with values in `[0, ∞]`: monotonicity, supports, integrals

## Motivation

Which general facts about the convolution of functions with values in `[0, ∞]` does the blowup
argument for the cheap Navier-Stokes equation use? This is a module of general lemmas. The
results that use it, in `NavierStokes.Relax.CheapNS` and `NavierStokes.Relax.CheapNSLeast`,
answer question `unforced` (from Hou's second question): how far the forced blowup is from a
blowup without a force, and what must be given up to get one (thought experiment `relax`, the
option of the cheap equation).

## The idea

The blowup argument convolves a lower bound of the solution with itself again and again. It
needs four facts. A larger function has a larger convolution. Constant factors can be pulled
out. The convolution of two functions vanishes outside the sum of the two sets where they do
not vanish. The integral of a convolution is the product of the two integrals. The first three
hold for every measure and need no measurability: the lower Lebesgue integral is defined for
every function with values in `[0, ∞]`, it is monotone, and a constant factor can be moved
inside it as an inequality. The fourth is the theorem of Tonelli and the invariance of the
measure under translations. Applied `k` times, the facts give the measurability and the
integral of the convolution of `2 ^ k` copies of one function.

Mathlib defines the convolution `(f ⋆ₗ[μ] g) x = ∫⁻ y, f y * g (-y + x) ∂μ`
(`MeasureTheory.lconvolution`) on an additive group with a measure and proves that it is
measurable, associative and, on a commutative group, commutative. The statements of this
module are in the namespace `MeasureTheory` of the definition. They belong in Mathlib, in the
file of the definition, and are kept here until they are contributed there.

## Main results

All results hold for every type `G` with a measurable structure, an addition and a negation
(an additive group where stated), every measure with the stated properties and all functions
`G → ℝ≥0∞`; none is about one example.

* **definition** `MeasureTheory.dyadicConv μ V k`: the convolution of `2 ^ k` copies of `V`
  with respect to `μ`, defined by `dyadicConv μ V 0 = V` and
  `dyadicConv μ V (k + 1) = dyadicConv μ V k ⋆ₗ[μ] dyadicConv μ V k`.
* **general lemma** `MeasureTheory.lconvolution_mono`: `f ⋆ₗ[μ] g` is monotone in `f` and in `g`
  (any measure, no measurability).
* **general lemma** `MeasureTheory.mul_lconvolution_le`: `a b (f ⋆ g) ≤ (a f) ⋆ (b g)` pointwise,
  for constants `a`, `b` in `[0, ∞]` (any measure, no measurability).
* **general lemma** `MeasureTheory.support_lconvolution_subset`: on an additive group, `f ⋆ₗ[μ] g`
  vanishes off the sum of the supports of `f` and `g` (any measure, no measurability).
* **general lemma** `MeasureTheory.lintegral_lconvolution`: on an additive group with measurable
  addition and negation, for measurable `f` and `g` and an s-finite left-invariant measure,
  `∫ f ⋆ g dμ = (∫ f dμ) (∫ g dμ)`.
* **general lemma** `MeasureTheory.measurable_dyadicConv`: with measurable addition and negation,
  `dyadicConv μ V k` is measurable for measurable `V` and s-finite `μ`.
* **general lemma** `MeasureTheory.lintegral_dyadicConv`: under the hypotheses of
  `lintegral_lconvolution`, the integral of `dyadicConv μ V k` is `(∫ V dμ) ^ (2 ^ k)`.

## Relations

* Uses Mathlib only; of its file on this convolution, the definition
  `MeasureTheory.lconvolution` and the lemma `MeasureTheory.measurable_lconvolution`.
* Inside the module, `lintegral_dyadicConv` follows from `lintegral_lconvolution` and
  `measurable_dyadicConv` by induction on `k`.
* Used by `NavierStokes.Relax.CheapNS`: `lconvolution_mono` in
  `NavierStokes.CheapNS.duhamel_mono`; `lconvolution_mono` and `mul_lconvolution_le` in the
  induction `NavierStokes.CheapNS.IsSuperSolution.dyadicConv_le`; `support_lconvolution_subset`
  in `NavierStokes.CheapNS.support_dyadicConv_subset`; `lintegral_dyadicConv` in
  `NavierStokes.CheapNS.IsSuperSolution.le_lintegral_shell`.
* No theorem of this module carries the tag `answers`. The theorems that use it do:
  `NavierStokes.CheapNS.IsSuperSolution.iSup_shell_eq_top` and
  `NavierStokes.CheapNS.exists_datum_blowup_euclidean`.

## What stays open

The multiplicative versions, for `MeasureTheory.mlconvolution`, from which Mathlib derives the
additive ones, are not stated; a contribution to Mathlib would state those first. Equality in
`mul_lconvolution_le`, which holds for instance when `a b` is finite, is not proved.

## References

* Mathlib, `Mathlib/Analysis/LConvolution.lean`.
-/

open scoped ENNReal Pointwise

namespace MeasureTheory

variable {G : Type*} [MeasurableSpace G]

/-- The convolution `f ⋆ₗ[μ] g` of functions with values in `[0, ∞]` is monotone in both
arguments. No measurability is assumed.

Why it matters: a lower bound for a function gives a lower bound for its convolution with
itself; the induction `NavierStokes.CheapNS.IsSuperSolution.dyadicConv_le` uses this at every
step.
Proof idea: the integrand `f y * g (-y + x)` grows with `f` and with `g`, and the lower Lebesgue
integral is monotone for all functions. -/
theorem lconvolution_mono [Add G] [Neg G] {μ : Measure G} {f f' g g' : G → ℝ≥0∞} (hf : f ≤ f')
    (hg : g ≤ g') : f ⋆ₗ[μ] g ≤ f' ⋆ₗ[μ] g' := by
  intro x
  simp only [lconvolution_def]
  exact lintegral_mono fun y => mul_le_mul' (hf y) (hg (-y + x))

/-- Constants can be pulled out of a convolution of functions with values in `[0, ∞]`, as an
inequality that needs no measurability: `a b (f ⋆ g)(x) ≤ ((a f) ⋆ (b g))(x)`, for every
measure, all constants `a`, `b` in `[0, ∞]` and all functions `f`, `g`.

Why it matters: the amplitudes of the lower bounds in the induction
`NavierStokes.CheapNS.IsSuperSolution.dyadicConv_le` come out of the convolution although
nothing is assumed about the measurability of the solution.
Proof idea: a constant factor can be moved inside a lower Lebesgue integral as an inequality,
for every function (`MeasureTheory.lintegral_const_mul_le`). -/
theorem mul_lconvolution_le [Add G] [Neg G] (μ : Measure G) (a b : ℝ≥0∞) (f g : G → ℝ≥0∞)
    (x : G) :
    a * b * (f ⋆ₗ[μ] g) x ≤ ((fun y => a * f y) ⋆ₗ[μ] fun y => b * g y) x :=
  calc a * b * (f ⋆ₗ[μ] g) x = a * b * ∫⁻ y, f y * g (-y + x) ∂μ := rfl
    _ ≤ ∫⁻ y, a * b * (f y * g (-y + x)) ∂μ := lintegral_const_mul_le _ _
    _ = ∫⁻ y, a * f y * (b * g (-y + x)) ∂μ := lintegral_congr fun y => by ring
    _ = ((fun y => a * f y) ⋆ₗ[μ] fun y => b * g y) x := rfl

/-- The convolution `f ⋆ₗ[μ] g` of functions with values in `[0, ∞]` on an additive group
vanishes outside the sum of the supports of `f` and `g`, for every measure. No measurability is
assumed.

Why it matters: it locates the convolution of `2 ^ k` copies of a function that vanishes off a
convex set (`NavierStokes.CheapNS.support_dyadicConv_subset`), which puts the lower bounds of
the blowup argument in dyadic shells.
Proof idea: if `x` is not the sum of a point where `f` does not vanish and a point where `g`
does not vanish, the integrand `f y * g (-y + x)` is zero for every `y`. -/
theorem support_lconvolution_subset [AddGroup G] (μ : Measure G) (f g : G → ℝ≥0∞) :
    Function.support (f ⋆ₗ[μ] g) ⊆ Function.support f + Function.support g := by
  intro x hx
  by_contra h
  apply hx
  have h0 : ∀ y, f y * g (-y + x) = 0 := by
    intro y
    by_contra hy
    exact h (Set.mem_add.mpr
      ⟨y, left_ne_zero_of_mul hy, -y + x, right_ne_zero_of_mul hy, add_neg_cancel_left y x⟩)
  simp [lconvolution_def, h0]

/-- The integral of the convolution of two measurable functions with values in `[0, ∞]`, with
respect to an s-finite left-invariant measure on an additive group with measurable addition and
negation, is the product of their integrals.

Why it matters: the mass of a convolution is the product of the masses; iterated, this gives
the mass `(∫ V) ^ (2 ^ k)` of the lower bounds of the blowup argument (`lintegral_dyadicConv`).
Proof idea: exchange the two integrals (Tonelli), then use the invariance of the measure under
translations in the inner integral. -/
theorem lintegral_lconvolution [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G}
    [SFinite μ] [μ.IsAddLeftInvariant] {f g : G → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ x, (f ⋆ₗ[μ] g) x ∂μ = (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have hF : Measurable (Function.uncurry fun x y : G => f y * g (-y + x)) := by
    have h1 : Measurable fun p : G × G => f p.2 := hf.comp measurable_snd
    have h2 : Measurable fun p : G × G => g (-p.2 + p.1) :=
      hg.comp (measurable_snd.neg.add measurable_fst)
    exact h1.mul h2
  calc ∫⁻ x, (f ⋆ₗ[μ] g) x ∂μ
      = ∫⁻ x, ∫⁻ y, f y * g (-y + x) ∂μ ∂μ := rfl
    _ = ∫⁻ y, ∫⁻ x, f y * g (-y + x) ∂μ ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ y, f y * ∫⁻ x, g x ∂μ ∂μ := lintegral_congr fun y => by
        have hm : Measurable fun x => g (-y + x) := hg.comp (measurable_const_add (-y))
        rw [lintegral_const_mul _ hm, lintegral_add_left_eq_self g (-y)]
    _ = (∫⁻ y, f y ∂μ) * ∫⁻ x, g x ∂μ := lintegral_mul_const _ hf

/-- `dyadicConv μ V k` is the convolution of `2 ^ k` copies of `V` with respect to `μ`:
`dyadicConv μ V 0 = V` and `dyadicConv μ V (k + 1) = dyadicConv μ V k ⋆ₗ[μ] dyadicConv μ V k`. -/
noncomputable def dyadicConv [Add G] [Neg G] (μ : Measure G) (V : G → ℝ≥0∞) : ℕ → G → ℝ≥0∞
  | 0 => V
  | k + 1 => dyadicConv μ V k ⋆ₗ[μ] dyadicConv μ V k

/-- `dyadicConv μ V 0 = V`. -/
@[simp]
theorem dyadicConv_zero [Add G] [Neg G] (μ : Measure G) (V : G → ℝ≥0∞) :
    dyadicConv μ V 0 = V := rfl

/-- `dyadicConv μ V (k + 1)` is the convolution of `dyadicConv μ V k` with itself. -/
@[simp]
theorem dyadicConv_succ [Add G] [Neg G] (μ : Measure G) (V : G → ℝ≥0∞) (k : ℕ) :
    dyadicConv μ V (k + 1) = dyadicConv μ V k ⋆ₗ[μ] dyadicConv μ V k := rfl

/-- The convolution of `2 ^ k` copies of a measurable function, with respect to an s-finite
measure on a type with measurable addition and negation, is measurable.

Why it matters: it is the measurability that `lintegral_lconvolution` asks for at each step of
`lintegral_dyadicConv`.
Proof idea: induction on `k` with Mathlib's `MeasureTheory.measurable_lconvolution`. -/
theorem measurable_dyadicConv [Add G] [Neg G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] {V : G → ℝ≥0∞} (hV : Measurable V) (k : ℕ) :
    Measurable (dyadicConv μ V k) := by
  induction k with
  | zero => exact hV
  | succ k ih => exact measurable_lconvolution μ ih ih

/-- The integral of the convolution of `2 ^ k` copies of a measurable function `V`, with respect
to an s-finite left-invariant measure on an additive group with measurable addition and
negation, is `(∫ V) ^ (2 ^ k)`.

Why it matters: this is the mass that the blowup argument finds in the `k`-th dyadic shell
(`NavierStokes.CheapNS.IsSuperSolution.le_lintegral_shell`); it grows doubly exponentially
when `∫ V > 1`.
Proof idea: induction on `k`; each step squares the integral by `lintegral_lconvolution`. -/
theorem lintegral_dyadicConv [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G)
    [SFinite μ] [μ.IsAddLeftInvariant] {V : G → ℝ≥0∞} (hV : Measurable V) (k : ℕ) :
    ∫⁻ x, dyadicConv μ V k x ∂μ = (∫⁻ x, V x ∂μ) ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dyadicConv_succ, lintegral_lconvolution (measurable_dyadicConv μ hV k)
      (measurable_dyadicConv μ hV k), ih, ← pow_two, ← pow_mul, pow_succ]

end MeasureTheory
