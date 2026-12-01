/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsShell
public import NavierStokes.Unforced.Torus.FreqTrSeries
public import NavierStokes.Unforced.Torus.CoefCalculus
public import PDE.Analysis.Complex.Definitions

/-!
# For a smooth periodic field the Fourier series in `L²` and `L⁶` is the field

For a smooth periodic field the Fourier coefficients are absolutely summable, so the sum of the
series in `L^p` of the cell is the class of the pointwise sum, which is the field. By
`Breakdown.Periodic.torusSeriesSmooth`, for smooth, periodic, divergence-free `f` the series
`torusSeries 2 (coeff (toV f))` and `torusSeries 6 (coeff (toV f))` equal `f` almost everywhere on
the cell. The series `torusSeries 2 (gradCoef j (toV f))` equals `∂ⱼf` in the same sense.
`NavierStokes.Unforced.Torus.Main` passes it to `Breakdown.Periodic.torusFactor`, whose proof does
not use it.

## Motivation

The shell data of an element `toV f` are defined through abstract Fourier series. For a
smooth field they must be the field and its derivatives, or the factorization on the torus
would not say anything about fields (question `unforced`). The module serves the chain
`torus`.

## The idea

For a smooth periodic field the Fourier coefficients are absolutely summable and the series
converges to the field at every point. An absolutely summable series of characters converges
in the space of bounded continuous functions, and the embedding of that space into `L^p` of
the cell is continuous. So the sum in `L^p` is the class of the pointwise sum. The
coefficients of `toV f` are those of `f`, and `gradCoef j (toV f)` are those of `∂ⱼf`.

## Main results

* **all** `Breakdown.Periodic.torusSeriesSmooth`: the proposition `TorusSeriesSmooth`: for
  every smooth, periodic, divergence-free `f`, the series `torusSeries 2 (coeff (toV f))` and
  `torusSeries 6 (coeff (toV f))` equal `f` almost everywhere on the cell, and
  `torusSeries 2 (gradCoef j (toV f))` equals `∂ⱼf`.
* **general lemma** `Breakdown.Periodic.TorusSeriesSmooth.Internal.series_ae`: if `∑ ‖c k‖` is
  finite and the series converges to `g` at every point, then `torusSeries p c` equals `g` almost
  everywhere on the cell.
* **general lemma** `Breakdown.Periodic.TorusSeriesSmooth.Internal.freqTr_ae`: the same conclusion
  for the Fourier coefficients of a smooth periodic field.

And six further lemmas on single terms of the series.

## Relations

The module uses the calculus of coefficients of `NavierStokes.Unforced.Torus.FreqTrSeries` and
`NavierStokes.Unforced.Torus.CoefCalculus` and the series of
`NavierStokes.Unforced.Torus.TorusSeries`. The proposition is defined in
`NavierStokes.Unforced.Torus.StatementsShell`. `NavierStokes.Unforced.Torus.Main` passes the
theorem to `Breakdown.Periodic.torusFactor`.

## What stays open

Nothing: the statement is proved for all smooth, periodic, divergence-free fields.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace TorusSeriesSmooth.Internal

instance finiteCell : IsFiniteMeasure (volume.restrict cell) :=
  isFiniteMeasure_restrict.mpr isCompact_cell.measure_lt_top.ne

theorem continuous_term (c : Coef) (k : Lattice) : Continuous (fun x => character (-k) x • c) :=
  (continuous_character (-k)).smul continuous_const

theorem norm_term (c : Coef) (k : Lattice) (x : Space) : ‖character (-k) x • c‖ = ‖c‖ := by
  rw [norm_smul, norm_character, one_mul]

def termBCF (c : Coef) (k : Lattice) : BoundedContinuousFunction Space Coef :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => character (-k) x • c) (continuous_term c k)
    ‖c‖ (fun x => (norm_term c k x).le)

theorem norm_termBCF_le (c : Coef) (k : Lattice) : ‖termBCF c k‖ ≤ ‖c‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg c) _

theorem lpOrZero_term (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Coef) (k : Lattice) :
    lpOrZero p (volume.restrict cell) (fun x => character (-k) x • c) =
      BoundedContinuousFunction.toLp (E := Coef) p (volume.restrict cell) ℝ (termBCF c k) := by
  have hm : MemLp (fun x => character (-k) x • c) p (volume.restrict cell) :=
    MemLp.of_bound (continuous_term c k).aestronglyMeasurable ‖c‖
      (Filter.Eventually.of_forall fun x => (norm_term c k x).le)
  unfold lpOrZero
  rw [dite_eq_left hm]
  exact Lp.ext ((hm.coeFn_toLp).trans
    (BoundedContinuousFunction.coeFn_toLp (E := Coef) p (volume.restrict cell) ℝ (termBCF c k)).symm)

/-- If `∑ ‖c k‖` is finite and `∑ₖ character (-k) x • c k` converges to `g x` at every point `x`,
then `torusSeries p c` equals `g` almost everywhere on the cell. Here `g` has values in `ℝ³` and is
read in `ℂ³` by `complexify`. -/
theorem series_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] {g : Space → Space} (c : Lattice → Coef)
    (hs : Summable (fun k => ‖c k‖))
    (hsum : ∀ x, HasSum (fun k => character (-k) x • c k) (complexify (g x))) :
    (torusSeries p c : Space → Coef) =ᵐ[volume.restrict cell] (fun x => complexify (g x)) := by
  have hb : Summable (fun k => termBCF (c k) k) :=
    Summable.of_norm_bounded hs (fun k => norm_termBCF_le (c k) k)
  have hS : ∀ x, (∑' k, termBCF (c k) k) x = complexify (g x) := by
    intro x
    have h := hb.hasSum.map (BoundedContinuousFunction.evalCLM ℝ x)
      (BoundedContinuousFunction.evalCLM ℝ x).continuous
    exact (show HasSum (fun k => character (-k) x • c k)
      ((∑' k, termBCF (c k) k) x) from h).unique (hsum x)
  have hT : torusSeries p c =
      BoundedContinuousFunction.toLp (E := Coef) p (volume.restrict cell) ℝ (∑' k, termBCF (c k) k) := by
    unfold torusSeries
    simp_rw [lpOrZero_term]
    exact (hb.hasSum.map (BoundedContinuousFunction.toLp (E := Coef) p (volume.restrict cell) ℝ)
      (BoundedContinuousFunction.toLp (E := Coef) p (volume.restrict cell) ℝ).continuous).tsum_eq
  rw [hT]
  exact (BoundedContinuousFunction.coeFn_toLp (E := Coef) p (volume.restrict cell) ℝ _).trans
    (Filter.Eventually.of_forall hS)

/-- For a smooth periodic field `f`, the series `torusSeries p (freqTrCoef f)` of its Fourier
coefficients equals `f`, read in `ℂ³`, almost everywhere on the cell. -/
theorem freqTr_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hp : IsPeriodic f) :
    (torusSeries p (freqTrCoef f) : Space → Coef) =ᵐ[volume.restrict cell]
      (fun x => complexify (f x)) :=
  series_ae p (freqTrCoef f) (FreqTrSeries.Internal.summable_bounds coefDeriv hf hp).1
    (FreqTrSeries.Internal.hasSum_apply coefDeriv hf hp)

end TorusSeriesSmooth.Internal

open TorusSeriesSmooth.Internal in
/-- For every smooth, periodic, divergence-free `f`, the torus series of the coefficients of `toV f`
equal `f` almost everywhere on the cell. Precisely, `torusSeries 2 (coeff (toV f))` and
`torusSeries 6 (coeff (toV f))` equal `f`, and `torusSeries 2 (gradCoef j (toV f))` equals the
derivative of `f` in the direction `j`, almost everywhere on the cell. This is the proposition
`TorusSeriesSmooth`. -/
theorem torusSeriesSmooth : TorusSeriesSmooth := by
  intro f hf hp hdiv
  have hc : coeff (toV f) = freqTrCoef f :=
    funext (FreqTrSeries.Internal.coeff_toV coefDeriv hf hp hdiv)
  have hg : ∀ j, gradCoef j (toV f) = freqTrCoef (FreqTrSeries.Internal.partialD j f) := by
    intro j
    funext k
    rw [FreqTrSeries.Internal.freqTrCoef_partialD coefDeriv j hf hp, gradCoef, hc]
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [hc]
    exact freqTr_ae 2 hf hp
  · rw [hc]
    exact freqTr_ae 6 hf hp
  · rw [hg j]
    exact freqTr_ae 2 (FreqTrSeries.Internal.contDiff_partialD j hf)
      (FreqTrSeries.Internal.isPeriodic_partialD j hp)

end Breakdown.Periodic
