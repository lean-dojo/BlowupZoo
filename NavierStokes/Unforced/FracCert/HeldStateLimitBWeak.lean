/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCert.HeldUnique
public import NavierStokes.Unforced.FracCert.LinearStateClosed
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
public import PDE.Analysis.Topology.Compactness

/-!
# Weak compactness and lower semicontinuity in L² for fields and fields of matrices

## Motivation

The limit of held solutions along a sequence of parameters is a weak limit. This module
provides the tools: bounded sequences of fields and of fields of matrices have weakly
convergent subsequences, weighted `L²` norms are lower semicontinuous, and weak
convergence of the columns gives convergence of the entrywise pairing. It serves the
analogue with fractional dissipation of the step "a certificate gives a weak profile"
(question `unforced`).

## The idea

`L²(ℝ³; ℝ³)` is a Hilbert space, so a bounded sequence has a subsequence that converges
weakly, and the norm of the limit is at most the bound. A field of matrices is treated
through its three columns, with three successive subsequences. For a bounded measurable
weight `0 ≤ w ≤ w_max` and `fₙ → f₀` weakly, test with the `L²` field `w f₀`:
`∫ fₙ·(w f₀) → ∫ w |f₀|²`. The pointwise inequality
`w fₙ·f₀ ≤ ½ (w |fₙ|² + w |f₀|²)` then gives `∫ w |f₀|² ≤ ∫ w |fₙ|² + ε` for large `n`.

## Main results

* **general lemma** `Breakdown.SteadyCert.WeakFieldLimit.exists_weak_subseq`: if `fₙ` are in `L²`
  with `l2Norm (fₙ) ≤ B`, there are a subsequence and `f₀` in `L²` with `l2Norm f₀ ≤ B`
  such that `∫ fₙ·g → ∫ f₀·g` along the subsequence for every `g` in `L²`.
* **general lemma** `Breakdown.SteadyCert.WeakFieldLimit.exists_weak_operator_subseq`: if `Gₙ` are
  measurable fields of matrices with `∫ entrySq (Gₙ y) ≤ K`, there are a subsequence and a
  measurable `G₀` with columns in `L²` such that every column of `Gₙ` converges weakly to
  the column of `G₀`.
* **general lemma** `Breakdown.SteadyCert.WeakFieldLimit.weighted_lsc`: the lower semicontinuity
  of `∫ w |f|²` under weak convergence, for a measurable weight with `0 ≤ w ≤ w_max`.
* **general lemma** `Breakdown.SteadyCert.WeakFieldLimit.weighted_entry_lsc`: the same for
  `∫ w entrySq (G y)` when the columns converge weakly.
* **general lemma** `Breakdown.SteadyCert.WeakFieldLimit.entryInner_tendsto`: if the columns of
  `Gₙ` converge weakly to those of `G₀`, then `∫ entryInner (Gₙ y) (E y)` converges to
  `∫ entryInner (G₀ y) (E y)` for every measurable `E` with `entrySq (E y)` integrable.
* **definition** `Breakdown.SteadyCert.WeakFieldLimit.colOp`: the field of matrices with
  three given columns (`Breakdown.SteadyCert.WeakFieldLimit.colOp_apply`,
  `Breakdown.SteadyCert.WeakFieldLimit.colOp_meas`).
* and 2 further lemmas: the pairing of two `L²` fields is integrable and equals the inner
  product of their classes.

## Relations

The weak compactness of bounded sequences in a Hilbert space is
`PDE.Analysis.exists_subseq_tendsto_inner_of_norm_le` of `PDE.Analysis.Topology.Compactness`. The
lemmas are used in
`NavierStokes.Unforced.FracCert.HeldStateLimitBExtract`,
`NavierStokes.Unforced.FracCert.HeldStateLimitB`,
`NavierStokes.Unforced.FracCert.HeldResidualLimit` and
`NavierStokes.Unforced.FracCert.SecondOrderWeakLimit`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace WeakFieldLimit

theorem exists_weak_subseq (f : ℕ → Space → Space) (B : ℝ) (hf : ∀ n, MemLp (f n) 2 volume)
    (hb : ∀ n, l2Norm (f n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f₀ : Space → Space, MemLp f₀ 2 volume ∧ l2Norm f₀ ≤ B ∧
      ∀ g : Space → Space, MemLp g 2 volume →
        Tendsto (fun n => ∫ y, inner ℝ (f (φ n) y) (g y)) atTop (𝓝 (∫ y, inner ℝ (f₀ y) (g y))) := by
  have hb' : ∀ n, ‖(hf n).toLp (f n)‖ ≤ B := fun n => by
    rw [← l2Norm_eq (hf n)]
    exact hb n
  obtain ⟨φ, x, hφ, hx, hw⟩ := exists_subseq_tendsto_inner_of_norm_le (fun n => (hf n).toLp (f n)) B hb'
  have hxm : MemLp (x : Space → Space) 2 volume := Lp.memLp x
  refine ⟨φ, hφ, x, hxm, ?_, ?_⟩
  · rw [l2Norm_eq hxm, Lp.toLp_coeFn]
    exact hx
  · intro g hg
    have e1 : ∀ n, ∫ y, inner ℝ (f (φ n) y) (g y) = inner ℝ ((hf (φ n)).toLp (f (φ n))) (hg.toLp g) :=
      fun n => pair_eq (hf (φ n)) hg
    have e2 : ∫ y, inner ℝ ((x : Space → Space) y) (g y) = inner ℝ x (hg.toLp g) := by
      rw [pair_eq hxm hg, Lp.toLp_coeFn]
    simp only [e1, e2]
    exact hw (hg.toLp g)

theorem weighted_lsc {f : ℕ → Space → Space} {f₀ : Space → Space} (hf : ∀ n, MemLp (f n) 2 volume)
    (hf₀ : MemLp f₀ 2 volume) {w : Space → ℝ} {wmax : ℝ} (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (hwm : ∀ y, w y ≤ wmax)
    (hconv : ∀ g : Space → Space, MemLp g 2 volume →
      Tendsto (fun n => ∫ y, inner ℝ (f n y) (g y)) atTop (𝓝 (∫ y, inner ℝ (f₀ y) (g y)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∫ y, w y * ‖f₀ y‖ ^ 2 ≤ (∫ y, w y * ‖f n y‖ ^ 2) + ε := by
  intro ε hε
  have hwg : MemLp (fun y => w y • f₀ y) 2 volume := by
    refine MemLp.of_le_mul (c := max wmax 0) hf₀ (hw.aestronglyMeasurable.smul hf₀.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw0 y)]
    exact mul_le_mul_of_nonneg_right ((hwm y).trans (le_max_left _ _)) (norm_nonneg _)
  have hsq : ∀ {h : Space → Space}, MemLp h 2 volume → Integrable (fun y => w y * ‖h y‖ ^ 2) := by
    intro h hh
    have hi : Integrable (fun y => ‖h y‖ ^ 2) := hh.integrable_norm_pow (by norm_num)
    refine (hi.const_mul (max wmax 0)).mono' (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 y) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((hwm y).trans (le_max_left _ _)) (sq_nonneg _)
  have hlim := hconv _ hwg
  have e0 : ∫ y, inner ℝ (f₀ y) (w y • f₀ y) = ∫ y, w y * ‖f₀ y‖ ^ 2 := by
    congr 1
    funext y
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [e0] at hlim
  have hev := (tendsto_order.1 hlim).1 ((∫ y, w y * ‖f₀ y‖ ^ 2) - ε / 2) (by linarith)
  filter_upwards [hev] with n hn
  have hpt : ∀ y, inner ℝ (f n y) (w y • f₀ y) ≤ (w y * ‖f n y‖ ^ 2 + w y * ‖f₀ y‖ ^ 2) / 2 := by
    intro y
    rw [inner_smul_right]
    have h1 : inner ℝ (f n y) (f₀ y) ≤ ‖f n y‖ * ‖f₀ y‖ := real_inner_le_norm _ _
    have h2 : ‖f n y‖ * ‖f₀ y‖ ≤ (‖f n y‖ ^ 2 + ‖f₀ y‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖f n y‖ - ‖f₀ y‖)]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (hw0 y)
    linarith
  have hint : ∫ y, inner ℝ (f n y) (w y • f₀ y) ≤
      ((∫ y, w y * ‖f n y‖ ^ 2) + ∫ y, w y * ‖f₀ y‖ ^ 2) / 2 := by
    rw [← integral_add (hsq (hf n)) (hsq hf₀), ← integral_div]
    exact integral_mono (MeasureTheory.integrable_inner_of_memLp_two (hf n) hwg)
      (((hsq (hf n)).add (hsq hf₀)).div_const 2) hpt
  linarith


def colOp (c : Fin 3 → Space → Space) (y : Space) : Space →L[ℝ] Space :=
  ∑ i : Fin 3, ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space (innerSL ℝ (unitVector i)) (c i y)

theorem colOp_apply (c : Fin 3 → Space → Space) (y : Space) (j : Fin 3) :
    colOp c y (unitVector j) = c j y := by
  simp [colOp, unitVector, EuclideanSpace.inner_single_left, PiLp.single_apply, ite_smul]

theorem colOp_meas {c : Fin 3 → Space → Space} (hc : ∀ i, AEStronglyMeasurable (c i) volume) :
    AEStronglyMeasurable (colOp c) volume := by
  have e : colOp c = fun y => ∑ i : Fin 3,
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space (innerSL ℝ (unitVector i)) (c i y) := rfl
  rw [e]
  refine (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space (innerSL ℝ (unitVector i))).continuous.comp_aestronglyMeasurable (hc i)).congr
    (ae_of_all _ fun y => ?_)
  simp [Finset.sum_apply]

theorem exists_weak_operator_subseq (G : ℕ → Space → (Space →L[ℝ] Space)) (K : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (G n) volume) (hi : ∀ n, Integrable (fun y => entrySq (G n y)))
    (hb : ∀ n, ∫ y, entrySq (G n y) ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G₀ : Space → (Space →L[ℝ] Space), AEStronglyMeasurable G₀ volume ∧
      (∀ i, MemLp (fun y => G₀ y (unitVector i)) 2 volume) ∧
      ∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
        Tendsto (fun n => ∫ y, inner ℝ (G (φ n) y (unitVector i)) (g y)) atTop
          (𝓝 (∫ y, inner ℝ (G₀ y (unitVector i)) (g y))) := by
  have hcol : ∀ n i, MemLp (fun y => G n y (unitVector i)) 2 volume := fun n i =>
    LinearStateClosedInternal.col_memLp (hm n) (hi n) i
  have hcb : ∀ n i, l2Norm (fun y => G n y (unitVector i)) ≤ Real.sqrt K := by
    intro n i
    unfold l2Norm
    refine Real.sqrt_le_sqrt ((integral_mono ((hcol n i).integrable_norm_pow (by norm_num)) (hi n)
      fun y => G_sq_le _ i).trans (hb n))
  obtain ⟨φ₀, hφ₀, c₀, hc₀, -, hw₀⟩ := exists_weak_subseq (fun n y => G n y (unitVector 0)) _
    (fun n => hcol n 0) (fun n => hcb n 0)
  obtain ⟨φ₁, hφ₁, c₁, hc₁, -, hw₁⟩ := exists_weak_subseq (fun n y => G (φ₀ n) y (unitVector 1)) _
    (fun n => hcol (φ₀ n) 1) (fun n => hcb (φ₀ n) 1)
  obtain ⟨φ₂, hφ₂, c₂, hc₂, -, hw₂⟩ := exists_weak_subseq (fun n y => G (φ₀ (φ₁ n)) y (unitVector 2)) _
    (fun n => hcol (φ₀ (φ₁ n)) 2) (fun n => hcb (φ₀ (φ₁ n)) 2)
  let c : Fin 3 → Space → Space := ![c₀, c₁, c₂]
  have hcm : ∀ i, MemLp (c i) 2 volume := by
    intro i
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact hc₂
  refine ⟨fun n => φ₀ (φ₁ (φ₂ n)), hφ₀.comp (hφ₁.comp hφ₂), colOp c, colOp_meas fun i => (hcm i).aestronglyMeasurable, ?_, ?_⟩
  · intro i
    simp only [colOp_apply]
    exact hcm i
  · intro i g hg
    simp only [colOp_apply]
    fin_cases i
    · exact ((hw₀ g hg).comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop
    · exact (hw₁ g hg).comp hφ₂.tendsto_atTop
    · exact hw₂ g hg

theorem entryInner_tendsto {G : ℕ → Space → (Space →L[ℝ] Space)} {G₀ : Space → (Space →L[ℝ] Space)}
    (hG : ∀ n i, MemLp (fun y => G n y (unitVector i)) 2 volume)
    (hG₀ : ∀ i, MemLp (fun y => G₀ y (unitVector i)) 2 volume)
    (hw : ∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
      Tendsto (fun n => ∫ y, inner ℝ (G n y (unitVector i)) (g y)) atTop
        (𝓝 (∫ y, inner ℝ (G₀ y (unitVector i)) (g y))))
    (E : Space → (Space →L[ℝ] Space)) (hE : AEStronglyMeasurable E volume)
    (hEi : Integrable (fun y => entrySq (E y))) :
    Tendsto (fun n => ∫ y, entryInner (G n y) (E y)) atTop (𝓝 (∫ y, entryInner (G₀ y) (E y))) := by
  have hEc : ∀ i, MemLp (fun y => E y (unitVector i)) 2 volume := fun i =>
    LinearStateClosedInternal.col_memLp hE hEi i
  have e : ∀ F : Space → (Space →L[ℝ] Space), (∀ i, MemLp (fun y => F y (unitVector i)) 2 volume) →
      ∫ y, entryInner (F y) (E y) = ∑ i : Fin 3, ∫ y, inner ℝ (F y (unitVector i)) (E y (unitVector i)) := by
    intro F hF
    unfold entryInner
    exact integral_finsetSum _ fun i _ => MeasureTheory.integrable_inner_of_memLp_two (hF i) (hEc i)
  simp only [e _ (hG _), e _ hG₀]
  exact tendsto_finsetSum _ fun i _ => hw i _ (hEc i)

theorem weighted_entry_lsc {G : ℕ → Space → (Space →L[ℝ] Space)} {G₀ : Space → (Space →L[ℝ] Space)}
    (hG : ∀ n i, MemLp (fun y => G n y (unitVector i)) 2 volume)
    (hG₀ : ∀ i, MemLp (fun y => G₀ y (unitVector i)) 2 volume)
    (hw : ∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
      Tendsto (fun n => ∫ y, inner ℝ (G n y (unitVector i)) (g y)) atTop
        (𝓝 (∫ y, inner ℝ (G₀ y (unitVector i)) (g y))))
    {w : Space → ℝ} {wmax : ℝ} (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (hwu : ∀ y, w y ≤ wmax) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∫ y, w y * entrySq (G₀ y) ≤ (∫ y, w y * entrySq (G n y)) + ε := by
  intro ε hε
  have hsq : ∀ {h : Space → Space}, MemLp h 2 volume → Integrable (fun y => w y * ‖h y‖ ^ 2) := by
    intro h hh
    have hi : Integrable (fun y => ‖h y‖ ^ 2) := hh.integrable_norm_pow (by norm_num)
    refine (hi.const_mul (max wmax 0)).mono' (hwm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 y) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((hwu y).trans (le_max_left _ _)) (sq_nonneg _)
  have e : ∀ F : Space → (Space →L[ℝ] Space), (∀ i, MemLp (fun y => F y (unitVector i)) 2 volume) →
      ∫ y, w y * entrySq (F y) = ∑ i : Fin 3, ∫ y, w y * ‖F y (unitVector i)‖ ^ 2 := by
    intro F hF
    unfold entrySq
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => hsq (hF i)
  have hev : ∀ i : Fin 3, ∀ᶠ n in atTop, ∫ y, w y * ‖G₀ y (unitVector i)‖ ^ 2 ≤
      (∫ y, w y * ‖G n y (unitVector i)‖ ^ 2) + ε / 3 := fun i =>
    weighted_lsc (fun n => hG n i) (hG₀ i) hwm hw0 hwu (hw i) (ε / 3) (by linarith)
  filter_upwards [Filter.eventually_all.2 hev] with n hn
  rw [e _ hG₀, e _ (hG n)]
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hn i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

end WeakFieldLimit

end SteadyCert

end Breakdown
