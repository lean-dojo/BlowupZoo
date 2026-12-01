/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Statement
import NavierStokes.Nonuniqueness
import PDE.Analysis.Lp.Functions

/-!
# Theorem 1 of Hou, Wang and Yang, as the paper prints it

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3 (20 November 2026): Theorem 1 (p. 1),
Definition 1, Remark 1 and the condition (1.3) (p. 2). Theorem 1 reads:

> There exist infinitely many distinct suitable Leray–Hopf solutions to the Navier–Stokes
> equation (1.1) on `ℝ³ × [0, 1]` with the same divergence-free initial condition
> `u_in = u_loc` of compact support, with `u_loc ∈ C^∞(ℝ³ ∖ {0}) ∩ L^q` for any `q < 3`. The
> solutions are `L^s([0, 1]; L^q(ℝ³))`, for any `q ⩾ 2`, `3/q + 2/s > 1`, and smooth for
> positive times. They just miss the Prodi–Serrin condition that guarantees a unique solution,
> see (1.3).

Definition 1 prints the dissipation of the energy inequality up to `t`, which is what every Lean
statement of this folder uses.

## Motivation

Is the theorem that Lean proves the theorem that the paper prints? `NavierStokes.nonuniqueness`
proves `Statement`, the proposition of the statement file. That file was written from the paper
before there was a proof, and where a phrase could be read in two ways it took the reading that
asks for more. So `Statement` is a little stronger than the printed words, and a reader of the
paper has to check that it is. This module states the printed theorem phrase by phrase, and
Lean checks that `Statement` implies it.

## The idea

We transcribe. Definition 1 becomes `IsLerayHopf`, with one field for each printed phrase in the
printed order: `T > 0`, `u_in ∈ L²_σ`, the spaces `L^∞_loc([0, T); L²_σ)` and
`L²_loc([0, T); H¹_σ)`, the weak form and the energy inequality. Remark 1 is
`LerayHopf.IsSuitable`, the predicate of the statement file. Theorem 1 becomes the structure
`LerayHopfFamily u₀ u`, again with one field for each phrase, and `exists_lerayHopfFamily` says that
some datum `u₀` and some sequence of velocities `u 0, u 1, …` satisfy it.

The proof from `Statement` is short (`Statement.exists_lerayHopfFamily`). The two spaces of
Definition 1 are not clauses of `LerayHopf.IsSolution`, and they don't need to be: the energy
inequality bounds `‖u(t)‖_{L²}` by `‖u_in‖_{L²}` at every time and the dissipation by
`½ ‖u_in‖²_{L²}` (`LerayHopf.IsSolution.isLerayHopf`). A real exponent is an extended one. And
`[0, 1]` and `(0, 1)` differ by a null set.

## Main results

* `exists_lerayHopfFamily` (**example**: one datum and one sequence of solutions). Theorem 1 as
  printed, without its last sentence.
* `Statement.exists_lerayHopfFamily` (**all**). Every proof of `Statement` gives a datum and a
  sequence of solutions with `LerayHopfFamily`.
* `LerayHopf.IsSolution.isLerayHopf` (**all**). For every `T > 0` and every datum in `L²_σ`, a
  solution in the sense of the statement file is a Leray–Hopf solution in the sense of
  Definition 1 as printed.
* `IsLerayHopf.energyInequality_endpoint` (**all**). A Leray–Hopf solution on `ℝ³ × [0, T)`
  that is continuous on `(0, T] × ℝ³` satisfies the energy inequality at `t = T` as well.
  `LerayHopfFamily.energyInequality_one` is the case of the solutions of `LerayHopfFamily`, so
  nothing is lost by reading Definition 1 with `T = 1` for solutions on `ℝ³ × [0, 1]`.
* `LerayHopfFamily.not_isProdiSerrin` (**all**, from a hypothesis). The last sentence of Theorem 1.
  If the uniqueness theorem of Prodi and Serrin holds, none of the solutions of `LerayHopfFamily`
  satisfies (1.3). The uniqueness theorem is the hypothesis `ProdiSerrinUniqueness` here, and
  `exists_lerayHopfFamily` does not use it. It is a theorem of a module that imports this one,
  `Exact.prodiSerrinUniqueness` (`Exact/Uniqueness/ProdiSerrin.lean`), and
  `Exact.not_isProdiSerrin_of_lerayHopfFamily` there is the last sentence with no hypothesis. The
  condition (1.3) itself can hold (`isProdiSerrin_const`).

## Where `Statement` asks for more, and why we proved it

* **The initial value.** `LerayHopf.IsSolution.initialValue` asks `u(0, ·) = u_in` almost
  everywhere. Definition 1 has the datum only on the right of the weak form, so `IsLerayHopf`
  has no such field. The equations (1.1) do write `u(t = 0, x) = u_in(x)`, and the statement
  file asks it of the function `u` itself, so that "initial condition" cannot be misread.
* **The infinite exponents.** `Statement` takes `q` and `s` in `[0, ∞]`, so it includes
  `q = ∞` (then `s < 2`) and `s = ∞` (then `q < 3`). Here "for any `q ⩾ 2`" is read over the
  real numbers. The statement file reads the phrase in `ℝ≥0∞`, since the next display of the
  paper, (1.3), writes `q < ∞` and `s < ∞` when it means them. That file was fixed before the
  proof, so the proof had to reach the endpoints (`eLpNorm_eLpNorm_velocitySlice_lt_top`).
* **The exponents of the datum below one.** `Statement` takes every `q < 3` in `[0, ∞]`. Here
  `1 ≤ q < 3`. This adds nothing, as the datum has compact support.

In the other direction `IsLerayHopf` has five fields that `LerayHopf.IsSolution` lacks:
`T > 0`, the datum in `L²` and divergence-free, and the two spaces. The printed definition
states them, and each follows from the clauses of `Statement`.

## Readings

The printed words leave a few choices. These are the ones of the statement file, whose
docstring gives the reasons.

* "on `ℝ³ × [0, 1]`", with Definition 1 written on `ℝ³ × [0, T)`: Definition 1 with `T = 1`.
  Smoothness is asked on `(0, 1] × ℝ³`, one-sided at `t = 1`, and the mixed norms and the
  distinctness on `[0, 1]`.
* The energy inequality is asked at every `t ∈ [0, T)`. The display has `t` free.
* The test fields are smooth on `ℝ × ℝ³` with compact support in `(-∞, T) × ℝ³`, and
  divergence-free at every time.
* "Suitable" is read as Caffarelli, Kohn and Nirenberg do: a pressure in `L^{3/2}_loc` with
  which `u` solves (1.1) in distributions, and (1.2) against nonnegative test functions.
* "Infinitely many distinct" is a sequence whose members differ pairwise on a set of positive
  measure.
* The weak gradient `∇u` is carried as `G`. For almost every time `u` determines it almost
  everywhere, so naming it adds nothing.
* "They just miss the Prodi–Serrin condition" has two halves. The solutions lie in every
  `L^s L^q` with `3/q + 2/s > 1`, which is the field `LerayHopfFamily.mixedNorm`. And they do not
  satisfy (1.3), where `3/q + 2/s ≤ 1`: this half is `LerayHopfFamily.not_isProdiSerrin`.

## Relations

`exists_lerayHopfFamily` is `Statement.exists_lerayHopfFamily` applied to
`NavierStokes.nonuniqueness`. `LerayHopf.IsSolution.isLerayHopf` uses `PDE.Analysis.sq_eLpNorm_two`
and `PDE.Analysis.measurable_eLpNorm_two_slice` of LeanPDE. The predicates
`LerayHopf.IsDivergenceFree`, `LerayHopf.IsWeakGradient` and `LerayHopf.IsSuitable` are those of
`NavierStokes.Nonuniqueness.Statement`, unchanged. The paper-exact proof imports this module
(`Exact/Leray/Solution.lean`, `Exact/Leray/ProdiSerrin.lean`, `Exact/Leray/ExistingRoute.lean`,
`Exact/Uniqueness/EnergyPath.lean`): it proves `ProdiSerrinUniqueness` and states Theorem 1 of the
paper's own route with `LerayHopfFamily`.

`aemeasurable_eLpNorm_two_slice` is a general lemma on product measures, and a candidate for
LeanPDE, next to the lemma it extends.

## What stays open

In this file the half "they miss (1.3)" of the last sentence takes the uniqueness theorem of
Prodi and Serrin as a hypothesis. `Exact/Uniqueness/ProdiSerrin.lean`, which imports this file,
proves that theorem (`Exact.prodiSerrinUniqueness`), and with it the half holds for every sequence
with `LerayHopfFamily` (`Exact.not_isProdiSerrin_of_lerayHopfFamily`). There is no converse
`LerayHopfFamily → Statement`: `LerayHopfFamily` asks neither for the initial value nor for the
infinite exponents.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), 20 November 2026.
* G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, *The initial value problem for the Navier–Stokes equations*, Nonlinear Problems
  (Proceedings of a Symposium, Madison, 1962), 1963, 69–98.
-/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff ENNReal Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace NavierStokes.Nonuniqueness

open LerayHopf

set_option linter.missingDocs true

/-! ### Definition 1 and Remark 1 -/

/-- **Definition 1 of Hou, Wang and Yang, as printed.** `u` is a Leray–Hopf solution on
`ℝ³ × [0, T)` with initial data `u₀`, and `G` is its weak gradient `∇u`.

The fields follow the printed text in its order. Three things are readings, all taken from the
statement file. The weak gradient `∇u` is carried as the function `G`, so the definition needs
nothing beyond integrals against test functions. The test fields of property 1 are smooth on all
of `ℝ × ℝ³`. And the energy inequality is asked at every `t ∈ [0, T)`.

Compared with `LerayHopf.IsSolution`, the definition of the statement file, this one adds
`T > 0`, `u₀ ∈ L²_σ` and the two spaces, and it leaves out the initial value `u(0, ·) = u₀`.
`LerayHopf.IsSolution.isLerayHopf` proves that the statement file's definition implies it. -/
structure IsLerayHopf (T : ℝ) (u₀ : ℝ³ → ℝ³) (u : ℝ → ℝ³ → ℝ³) (G : ℝ → ℝ³ → Fin 3 → ℝ³) :
    Prop where
  /-- "Let `T > 0`". -/
  pos : 0 < T
  /-- "`u_in ∈ L²_σ`": the datum is square integrable. -/
  memLp_datum : MemLp u₀ 2
  /-- "`u_in ∈ L²_σ`": the datum is divergence-free in the sense of distributions. -/
  divergenceFree_datum : IsDivergenceFree u₀
  /-- "a divergence-free vector field": `u(t)` is divergence-free for almost every `t`. -/
  divergenceFree : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsDivergenceFree (u t)
  /-- `u` is measurable on `(0, T) × ℝ³`. -/
  aestronglyMeasurable : AEStronglyMeasurable (uncurry u) (volume.restrict (Ioo 0 T ×ˢ univ))
  /-- "`u ∈ L^∞_loc([0, T); L²_σ(ℝ³))`": the essential supremum of `‖u(t)‖_{L²}` over
  `(0, T')` is finite for every `T' < T`. -/
  memLp_top_two : ∀ T' ∈ Ioo 0 T,
    eLpNorm (fun t => eLpNorm (u t) 2 volume) ∞ (volume.restrict (Ioo 0 T')) < ⊤
  /-- `G t` is the weak gradient of `u t` for almost every `t`. -/
  weakGradient : IsWeakGradient T u G
  /-- `G` is measurable on `(0, T) × ℝ³`. -/
  aestronglyMeasurable_gradient :
    AEStronglyMeasurable (uncurry G) (volume.restrict (Ioo 0 T ×ˢ univ))
  /-- "`u ∈ L²_loc([0, T); H¹_σ(ℝ³))`": `∫₀^{T'} ‖∇u‖²_{L²} < ∞` for every `T' < T`. The
  `L²` part of the `H¹` norm is bounded through `memLp_top_two`. -/
  lintegral_gradient_lt_top : ∀ T' ∈ Ioo 0 T,
    ∫⁻ t in Ioo 0 T', ∫⁻ x, ∑ j, ‖G t x j‖ₑ ^ 2 < ⊤
  /-- "1. It holds that for all test functions `v ∈ C₀^∞([0, T); C₀,σ^∞(ℝ³))`:
  `−∫₀^T ⟨u, ∂ₜv⟩ + ∫₀^T ⟨∇u, ∇v⟩ + ∫₀^T ⟨u·∇u, v⟩ = ⟨u_in, v(0, ·)⟩`." -/
  weakForm : ∀ v : ℝ → ℝ³ → ℝ³, ContDiff ℝ ∞ (uncurry v) → HasCompactSupport (uncurry v) →
    tsupport (uncurry v) ⊆ Iio T ×ˢ univ → (∀ t x, divergence (v t) x = 0) →
    -(∫ t in Ioo 0 T, ∫ x, inner ℝ (u t x) (deriv (fun s => v s x) t)) +
        (∫ t in Ioo 0 T, ∫ x, ∑ j, inner ℝ (G t x j) (partialDeriv j (v t) x)) +
        (∫ t in Ioo 0 T, ∫ x, inner ℝ (∑ j, u t x j • G t x j) (v t x)) =
      ∫ x, inner ℝ (u₀ x) (v 0 x)
  /-- "2. `u` satisfies the energy inequality:
  `½ ‖u(t, ·)‖²_{L²} + ∫₀^t ‖∇u‖²_{L²} ⩽ ½ ‖u_in‖²_{L²}`." -/
  energyInequality : ∀ t ∈ Ico 0 T,
    2⁻¹ * (∫⁻ x, ‖u t x‖ₑ ^ 2) + (∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) ≤
      2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2

/-- **A suitable Leray–Hopf solution**, Definition 1 with Remark 1: `u` is a Leray–Hopf solution
on `ℝ³ × [0, T)` with initial data `u₀`, and with a pressure `p` it satisfies the local energy
inequality (1.2) in the sense of distributions. Remark 1 does not say in which class the
pressure lies. `LerayHopf.IsSuitable` takes `p ∈ L^{3/2}_loc` and asks that `(u, p)` solves
(1.1) in distributions, as Caffarelli, Kohn and Nirenberg do. -/
def IsSuitableLerayHopf (T : ℝ) (u₀ : ℝ³ → ℝ³) (u : ℝ → ℝ³ → ℝ³) : Prop :=
  ∃ (G : ℝ → ℝ³ → Fin 3 → ℝ³) (p : ℝ → ℝ³ → ℝ), IsLerayHopf T u₀ u G ∧ IsSuitable T u p G

/-- For a function `f` on a product that is measurable up to a null set of `μ.prod ν`, the `L²`
norm of the slices, `a ↦ ‖f(a, ·)‖_{L²(ν)}`, is measurable up to a null set of `μ`. This is
`PDE.Analysis.measurable_eLpNorm_two_slice` for a strongly measurable function equal to `f`
almost everywhere. -/
theorem aemeasurable_eLpNorm_two_slice {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → F}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEMeasurable (fun a => eLpNorm (fun b => f (a, b)) 2 ν) μ := by
  refine (PDE.Analysis.measurable_eLpNorm_two_slice (ν := ν)
    hf.stronglyMeasurable_mk).aemeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with a ha
  exact (eLpNorm_congr_ae ha).symm

/-- **The statement file's Definition 1 gives the printed one.** A solution in the sense of
`LerayHopf.IsSolution`, for `T > 0` and a datum in `L²_σ`, is a Leray–Hopf solution in the sense
of `IsLerayHopf`. The spaces `L^∞_loc([0, T); L²)` and `L²_loc([0, T); H¹)` are not clauses of
`LerayHopf.IsSolution`. They come from its energy inequality: `‖u(t)‖_{L²} ≤ ‖u₀‖_{L²}` at every
`t ∈ [0, T)`, and `∫₀^t ‖∇u‖²_{L²} ≤ ½ ‖u₀‖²_{L²}`. -/
theorem _root_.LerayHopf.IsSolution.isLerayHopf {T : ℝ} {u₀ : ℝ³ → ℝ³} {u : ℝ → ℝ³ → ℝ³}
    {G : ℝ → ℝ³ → Fin 3 → ℝ³} (h : IsSolution T u₀ u G) (hT : 0 < T) (hu₀ : MemLp u₀ 2)
    (hdiv : IsDivergenceFree u₀) : IsLerayHopf T u₀ u G where
  pos := hT
  memLp_datum := hu₀
  divergenceFree_datum := hdiv
  divergenceFree := h.divergenceFree
  aestronglyMeasurable := h.aestronglyMeasurable
  memLp_top_two T' hT' := by
    have hsub : Ioo (0 : ℝ) T' ⊆ Ioo 0 T := Ioo_subset_Ioo_right hT'.2.le
    -- The slice norm is measurable in `t`, so the norm in time is an essential supremum.
    have hm : AEStronglyMeasurable (fun t => eLpNorm (u t) 2 volume)
        (volume.restrict (Ioo 0 T)) := by
      have hu := h.aestronglyMeasurable
      rw [show (volume : Measure (ℝ × ℝ³)).restrict (Ioo 0 T ×ˢ univ) =
          (volume.restrict (Ioo 0 T)).prod volume by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]] at hu
      exact (aemeasurable_eLpNorm_two_slice hu).aestronglyMeasurable
    rw [eLpNorm_exponent_top (hm.mono_measure (Measure.restrict_mono hsub le_rfl))]
    refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_eNorm_bound ?_) hu₀.eLpNorm_lt_top
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.memLp_two,
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    -- The energy inequality at `t`, without its dissipation.
    have hE := (le_add_right le_rfl).trans (h.energyInequality t ⟨htm.1.le, htm.2.trans hT'.2⟩)
    rw [ENNReal.mul_le_mul_iff_right (by simp) (by simp),
      ← PDE.Analysis.sq_eLpNorm_two _ _ ht.aestronglyMeasurable,
      ← PDE.Analysis.sq_eLpNorm_two _ _ hu₀.aestronglyMeasurable] at hE
    rw [eNorm_eq_self]
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp hE
  weakGradient := h.weakGradient
  aestronglyMeasurable_gradient := h.aestronglyMeasurable_gradient
  lintegral_gradient_lt_top T' hT' := by
    -- The energy inequality at `T'`, without its kinetic energy.
    refine lt_of_le_of_lt (le_add_self.trans (h.energyInequality T' ⟨hT'.1.le, hT'.2⟩))
      (ENNReal.mul_lt_top (by simp) ?_)
    rw [← PDE.Analysis.sq_eLpNorm_two _ _ hu₀.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hu₀.eLpNorm_lt_top
  weakForm := h.weakForm
  energyInequality := h.energyInequality

/-- **The energy inequality at the end time.** A Leray–Hopf solution on `ℝ³ × [0, T)` that is
continuous on `(0, T] × ℝ³` satisfies the energy inequality at `t = T` as well. Along times
`t ↑ T` the kinetic energy passes to the limit by Fatou's lemma, and the dissipation by monotone
convergence. Definition 1 stops before `T`. For a solution that is smooth up to `T`, this is
why reading "on `ℝ³ × [0, 1]`" as Definition 1 with `T = 1` loses nothing. -/
theorem IsLerayHopf.energyInequality_endpoint {T : ℝ} {u₀ : ℝ³ → ℝ³} {u : ℝ → ℝ³ → ℝ³}
    {G : ℝ → ℝ³ → Fin 3 → ℝ³} (h : IsLerayHopf T u₀ u G)
    (hc : ContinuousOn (uncurry u) (Ioc 0 T ×ˢ univ)) :
    2⁻¹ * (∫⁻ x, ‖u T x‖ₑ ^ 2) + (∫⁻ s in Ioo 0 T, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) ≤
      2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2 := by
  obtain ⟨t, htm, ht, htT⟩ := exists_seq_strictMono_tendsto' h.pos
  have htc (k : ℕ) : t k ∈ Ioc 0 T := ⟨(ht k).1, (ht k).2.le⟩
  -- Fatou's lemma for the kinetic energy along `t k ↑ T`.
  have hK : ∫⁻ x, ‖u T x‖ₑ ^ 2 ≤ ⨆ n, ⨅ k ≥ n, ∫⁻ x, ‖u (t k) x‖ₑ ^ 2 := by
    have hlim (x : ℝ³) : Tendsto (fun k ↦ ‖u (t k) x‖ₑ ^ 2) atTop (𝓝 (‖u T x‖ₑ ^ 2)) := by
      have h1 : Tendsto (fun k ↦ (t k, x)) atTop (𝓝[Ioc 0 T ×ˢ univ] (T, x)) :=
        tendsto_nhdsWithin_iff.mpr ⟨htT.prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun k ↦ ⟨htc k, mem_univ x⟩⟩
      have h2 := (hc (T, x) ⟨right_mem_Ioc.mpr h.pos, mem_univ x⟩).tendsto.comp h1
      exact ((ENNReal.continuous_pow 2).tendsto _).comp h2.eNorm
    have hmeas (k : ℕ) : Measurable fun x ↦ ‖u (t k) x‖ₑ ^ 2 := by
      have h1 : Continuous fun x ↦ uncurry u (t k, x) := continuousOn_univ.mp
        (hc.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
          fun x _ ↦ ⟨htc k, mem_univ x⟩)
      exact ((ENNReal.continuous_pow 2).comp h1.eNorm).measurable
    calc ∫⁻ x, ‖u T x‖ₑ ^ 2 = ∫⁻ x, liminf (fun k ↦ ‖u (t k) x‖ₑ ^ 2) atTop :=
          lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
      _ ≤ liminf (fun k ↦ ∫⁻ x, ‖u (t k) x‖ₑ ^ 2) atTop := lintegral_liminf_le hmeas
      _ = ⨆ n, ⨅ k ≥ n, ∫⁻ x, ‖u (t k) x‖ₑ ^ 2 := liminf_eq_iSup_iInf_of_nat
  -- The dissipation up to `T` is the supremum of the dissipations up to `t k`.
  have hD : ∫⁻ s in Ioo 0 T, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2 =
      ⨆ k, ∫⁻ s in Ioo 0 (t k), ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2 := by
    have hU : (⋃ k, Ioo 0 (t k)) = Ioo 0 T := by
      ext s
      simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨hk.1, hk.2.trans (ht k).2⟩, fun hs ↦ ?_⟩
      obtain ⟨k, hk⟩ := (htT.eventually (lt_mem_nhds hs.2)).exists
      exact ⟨k, hs.1, hk⟩
    have hmono : Monotone fun k ↦ Ioo 0 (t k) := fun i j hij ↦
      Ioo_subset_Ioo_right (htm.monotone hij)
    simp_rw [← withDensity_apply _ measurableSet_Ioo]
    rw [← hU, hmono.measure_iUnion]
  have hDmono {m k : ℕ} (hmk : m ≤ k) : ∫⁻ s in Ioo 0 (t m), ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2 ≤
      ∫⁻ s in Ioo 0 (t k), ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2 :=
    lintegral_mono_set (Ioo_subset_Ioo_right (htm.monotone hmk))
  rw [hD, ENNReal.add_iSup]
  refine iSup_le fun m ↦ ?_
  calc 2⁻¹ * (∫⁻ x, ‖u T x‖ₑ ^ 2) + ∫⁻ s in Ioo 0 (t m), ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2
      ≤ 2⁻¹ * (⨆ n, ⨅ k ≥ n, ∫⁻ x, ‖u (t k) x‖ₑ ^ 2) +
          ∫⁻ s in Ioo 0 (t m), ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2 := by gcongr
    _ = ⨆ n, (2⁻¹ * (⨅ k ≥ n, ∫⁻ x, ‖u (t k) x‖ₑ ^ 2) +
          ∫⁻ s in Ioo 0 (t m), ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) := by
      rw [ENNReal.mul_iSup, ENNReal.iSup_add]
    _ ≤ 2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2 := iSup_le fun n ↦ ?_
  -- At the index `max n m` both terms are bounded by the energy inequality at `t (max n m)`.
  refine le_trans (add_le_add ?_ (hDmono (le_max_right n m)))
    (h.energyInequality _ ⟨(ht (max n m)).1.le, (ht (max n m)).2⟩)
  gcongr
  exact iInf₂_le (max n m) (le_max_left n m)

/-! ### Theorem 1 -/

/-- **Theorem 1 of Hou, Wang and Yang, as printed**, for a datum `u₀` and a sequence of
velocities `u 0, u 1, …`. The fields are the phrases of the theorem in their order, and
`exists_lerayHopfFamily` says that such a datum and such a sequence exist.

The last sentence of the printed theorem, "They just miss the Prodi–Serrin condition that
guarantees a unique solution, see (1.3)", is not a field. Its first half is the field
`mixedNorm`. Its second half is `LerayHopfFamily.not_isProdiSerrin`, which takes the uniqueness
theorem of Prodi and Serrin as a hypothesis. -/
structure LerayHopfFamily (u₀ : ℝ³ → ℝ³) (u : ℕ → ℝ → ℝ³ → ℝ³) : Prop where
  /-- "There exist infinitely many distinct": two solutions of the sequence differ on a set of
  positive measure of `[0, 1] × ℝ³`. -/
  distinct : Pairwise fun m n =>
    ¬ uncurry (u m) =ᵐ[volume.restrict (Icc 0 1 ×ˢ univ)] uncurry (u n)
  /-- "suitable Leray–Hopf solutions to the Navier–Stokes equation (1.1) on `ℝ³ × [0, 1]` with
  the same … initial condition `u_in = u_loc`": Definition 1 and Remark 1 with `T = 1`. -/
  suitableLerayHopf : ∀ n, IsSuitableLerayHopf 1 u₀ (u n)
  /-- "divergence-free initial condition". -/
  divergenceFree_datum : IsDivergenceFree u₀
  /-- "of compact support". -/
  hasCompactSupport_datum : HasCompactSupport u₀
  /-- "with `u_loc ∈ C^∞(ℝ³ ∖ {0})`". -/
  contDiffOn_datum : ContDiffOn ℝ ∞ u₀ {0}ᶜ
  /-- "`∩ L^q` for any `q < 3`." -/
  memLp_datum : ∀ q : ℝ, 1 ≤ q → q < 3 → MemLp u₀ (ENNReal.ofReal q)
  /-- "The solutions are `L^s([0, 1]; L^q(ℝ³))`, for any `q ⩾ 2`, `3/q + 2/s > 1`". -/
  mixedNorm : ∀ n, ∀ q s : ℝ, 2 ≤ q → 1 ≤ s → 1 < 3 / q + 2 / s →
    eLpNorm (fun t => eLpNorm (u n t) (ENNReal.ofReal q) volume) (ENNReal.ofReal s)
      (volume.restrict (Icc 0 1)) < ⊤
  /-- "and smooth for positive times": smooth on `(0, 1] × ℝ³`, one-sided at `t = 1`. -/
  contDiffOn : ∀ n, ContDiffOn ℝ ∞ (uncurry (u n)) (Ioc 0 1 ×ˢ univ)

/-- The slabs `[0, 1] × ℝ³` and `(0, 1) × ℝ³` carry the same restriction of Lebesgue measure. -/
private theorem restrict_Icc_prod_univ :
    (volume : Measure (ℝ × ℝ³)).restrict (Icc 0 1 ×ˢ univ) = volume.restrict (Ioo 0 1 ×ˢ univ) :=
  Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm .rfl)

/-- The condition `3/q + 2/s > 1` on real exponents `q, s > 0`, read in `ℝ≥0∞`. -/
private theorem one_lt_ofReal_div_add {q s : ℝ} (hq : 0 < q) (hs : 0 < s)
    (h : 1 < 3 / q + 2 / s) : (1 : ℝ≥0∞) < 3 / ENNReal.ofReal q + 2 / ENNReal.ofReal s := by
  have h3 : (3 : ℝ≥0∞) / ENNReal.ofReal q = ENNReal.ofReal (3 / q) := by
    rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_ofNat]
  have h2 : (2 : ℝ≥0∞) / ENNReal.ofReal s = ENNReal.ofReal (2 / s) := by
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_ofNat]
  rw [h3, h2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h

/-- **The statement of the statement file implies the printed theorem.** A datum and a sequence
of solutions with the clauses of `Statement` satisfy `LerayHopfFamily`. The proof forgets what
`Statement` has in addition (the initial value, the infinite exponents, the exponents of the
datum below one), reads Definition 1 off `LerayHopf.IsSolution`, and passes from `(0, 1)` to
`[0, 1]`, which differ by a null set. -/
theorem Statement.exists_lerayHopfFamily (h : Statement) :
    ∃ (u₀ : ℝ³ → ℝ³) (u : ℕ → ℝ → ℝ³ → ℝ³), LerayHopfFamily u₀ u := by
  obtain ⟨u₀, hc, hdiv, hsm, hLq, u, p, G, hall, hne⟩ := h
  refine ⟨u₀, u, ?_, fun n ↦ ⟨G n, p n,
    (hall n).1.isLerayHopf one_pos (hLq 2 (by norm_num)) hdiv, (hall n).2.1⟩, hdiv, hc, hsm,
    fun q _ hq ↦ hLq _ (ENNReal.ofReal_lt_ofNat.mpr hq), fun n q s hq hs hqs ↦ ?_,
    fun n ↦ (hall n).2.2.1⟩
  · rw [restrict_Icc_prod_univ]
    exact hne
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (hall n).2.2.2 _ _ (ENNReal.ofNat_le_ofReal.mpr hq) (ENNReal.one_le_ofReal.mpr hs)
      (one_lt_ofReal_div_add (by linarith) (by linarith) hqs)

/-- **Theorem 1 of Hou, Wang and Yang, as printed.** There are a divergence-free datum `u₀` of
compact support, smooth away from the origin and in `L^q` for every `q < 3`, and infinitely many
distinct suitable Leray–Hopf solutions `u 0, u 1, …` of the Navier–Stokes equations on
`ℝ³ × [0, 1]` with this datum. Each lies in `L^s([0, 1]; L^q(ℝ³))` for all `q ≥ 2` and `s ≥ 1`
with `3/q + 2/s > 1`, and is smooth for positive times.

This is the theorem in the paper's own form, and it is the one to quote. It follows from
`NavierStokes.nonuniqueness`, which proves the slightly stronger `Statement` that Comparator
checks. The last sentence of the printed theorem is `LerayHopfFamily.not_isProdiSerrin`. -/
theorem exists_lerayHopfFamily : ∃ (u₀ : ℝ³ → ℝ³) (u : ℕ → ℝ → ℝ³ → ℝ³), LerayHopfFamily u₀ u :=
  Statement.exists_lerayHopfFamily NavierStokes.nonuniqueness

/-- **The solutions of Theorem 1 at `t = 1`.** Each solution of `LerayHopfFamily`, with its weak
gradient `G` and its pressure, satisfies the energy inequality at the end time `t = 1` too. It
is smooth on `(0, 1] × ℝ³`, so `IsLerayHopf.energyInequality_endpoint` applies. -/
theorem LerayHopfFamily.energyInequality_one {u₀ : ℝ³ → ℝ³} {u : ℕ → ℝ → ℝ³ → ℝ³}
    (h : LerayHopfFamily u₀ u)
    (n : ℕ) : ∃ (G : ℝ → ℝ³ → Fin 3 → ℝ³) (p : ℝ → ℝ³ → ℝ),
      IsLerayHopf 1 u₀ (u n) G ∧ IsSuitable 1 (u n) p G ∧
        2⁻¹ * (∫⁻ x, ‖u n 1 x‖ₑ ^ 2) + (∫⁻ s in Ioo 0 1, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) ≤
          2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2 := by
  obtain ⟨G, p, hG, hp⟩ := h.suitableLerayHopf n
  exact ⟨G, p, hG, hp, hG.energyInequality_endpoint (h.contDiffOn n).continuousOn⟩

/-! ### The last sentence: the condition of Prodi and Serrin -/

/-- **The condition (1.3) of Prodi and Serrin**, as printed:
`u ∈ L^s_loc([0, T); L^q(ℝ³))` for some `3 < q < ∞` and `2 < s < ∞` with `3/q + 2/s ≤ 1`. -/
def IsProdiSerrin (T : ℝ) (u : ℝ → ℝ³ → ℝ³) : Prop :=
  ∃ q s : ℝ, 3 < q ∧ 2 < s ∧ 3 / q + 2 / s ≤ 1 ∧ ∀ T' ∈ Ioo 0 T,
    eLpNorm (fun t => eLpNorm (u t) (ENNReal.ofReal q) volume) (ENNReal.ofReal s)
      (volume.restrict (Ioo 0 T')) < ⊤

/-- The condition (1.3) can hold: a velocity that does not depend on time and lies in `L⁴(ℝ³)`
satisfies it, with `q = 4` and `s = 8`. So `LerayHopfFamily.not_isProdiSerrin` does not hold for an
empty reason. -/
theorem isProdiSerrin_const {f : ℝ³ → ℝ³} (hf : MemLp f 4) (T : ℝ) :
    IsProdiSerrin T fun _ ↦ f := by
  refine ⟨4, 8, by norm_num, by norm_num, by norm_num, fun T' _ ↦ ?_⟩
  rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  exact (memLp_const_eNorm (by rw [eNorm_eq_self]; exact hf.eLpNorm_ne_top)).eLpNorm_lt_top

/-- **The uniqueness theorem of Prodi and Serrin**, as a proposition: a Leray–Hopf solution on
`ℝ³ × [0, T)` that satisfies (1.3) agrees almost everywhere with every Leray–Hopf solution on
`ℝ³ × [0, T)` that has the same datum. This is what the paper means by "the Prodi–Serrin
condition that guarantees a unique solution".

It is a classical theorem (Prodi 1959, Serrin 1963). This file does not prove it: it is a `Prop`,
not an axiom, and `LerayHopfFamily.not_isProdiSerrin` takes it as a hypothesis. The proof is
`Exact.prodiSerrinUniqueness` (`Exact/Uniqueness/ProdiSerrin.lean`), in a module that imports this
one. -/
def ProdiSerrinUniqueness : Prop :=
  ∀ (T : ℝ) (u₀ : ℝ³ → ℝ³) (u v : ℝ → ℝ³ → ℝ³) (G H : ℝ → ℝ³ → Fin 3 → ℝ³),
    IsLerayHopf T u₀ u G → IsLerayHopf T u₀ v H → IsProdiSerrin T u →
      uncurry u =ᵐ[volume.restrict (Ioo 0 T ×ˢ univ)] uncurry v

/-- **The last sentence of Theorem 1, conditionally.** "They just miss the Prodi–Serrin
condition that guarantees a unique solution": if the uniqueness theorem of Prodi and Serrin
holds, none of the solutions of `LerayHopfFamily` satisfies the condition (1.3).

The proof is the obvious one. A solution `u n` with (1.3) would be the only Leray–Hopf solution
with its datum, and `u (n + 1)` is another one. So the statement is exactly as strong as its
hypothesis `ProdiSerrinUniqueness`, which `Exact.prodiSerrinUniqueness` proves in a module that
imports this one. -/
theorem LerayHopfFamily.not_isProdiSerrin {u₀ : ℝ³ → ℝ³} {u : ℕ → ℝ → ℝ³ → ℝ³}
    (h : LerayHopfFamily u₀ u)
    (hPS : ProdiSerrinUniqueness) (n : ℕ) : ¬ IsProdiSerrin 1 (u n) := fun hn ↦ by
  obtain ⟨G, -, hG, -⟩ := h.suitableLerayHopf n
  obtain ⟨H, -, hH, -⟩ := h.suitableLerayHopf (n + 1)
  refine h.distinct (Nat.succ_ne_self n).symm ?_
  rw [restrict_Icc_prod_univ]
  exact hPS 1 u₀ (u n) (u (n + 1)) G H hG hH hn

end NavierStokes.Nonuniqueness
