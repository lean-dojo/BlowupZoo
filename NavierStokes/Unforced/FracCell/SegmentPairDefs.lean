/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDataDefs

/-!
# Weak derivative pairs on the half plane and the integrands of strip moments

Proofs that moments on face segments do not depend on the strip share the notions defined here.
`Breakdown.CellCert.CellFormula.IsRadialWeakPair` says that `F` has the weak derivative `dF` in `r`:
`∫ ∂_r ψ F = -∫ ψ dF` for smooth `ψ` with compact support in `r > 0`, plus integrability on
rectangles. `Breakdown.CellCert.CellFormula.IsHeightWeakPair` is the same in `z`, with a weight
`wt(r)` in the integrability conditions and test functions supported off `r = 0`;
`Breakdown.CellCert.CellFormula.radialStripTerm` and
`Breakdown.CellCert.CellFormula.heightStripTerm` are the integrands of the strip moments.
`NavierStokes.Unforced.FracCell.SegmentIndependenceParts` and
`NavierStokes.Unforced.FracCell.MeshSkeletonSplit` use all four.

## Motivation

Several modules prove that the moments on face segments are well defined and do not depend on
the strip. They share two notions: a function of `(r, z)` with a weak derivative in the
radial or in the height direction, and the integrand of a strip moment. This module defines
them. It serves the analogue with fractional dissipation (the bound for one cell of the
fractional cell system), and the cell layer of the unforced chain uses the definitions too
(question `unforced`).

## The idea

A radial weak pair `(F, dF)` is a function `F` of `(r, z)` with a weak derivative `dF` in `r`
on the open half plane `r > 0`. `F` and `r dF` are integrable on every rectangle
`[0, R] × [-Z, Z]`, and `dF` is integrable on the rectangles that stay away from the axis. A
height weak pair is the same in `z`, with a weight `wt(r)` in the integrability conditions and
with test functions supported off the line `r = 0`, on both sides. The strip terms are the
integrands of `radialStripMoment` and `heightStripMoment`.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.CellCert.CellFormula.IsRadialWeakPair`: `F` and `r dF` are
  integrable on `[0, R] × [-Z, Z]` for all `R`, `Z`; `dF` is integrable on `[δ, R] × [-Z, Z]`
  for `δ > 0`; and `∫ ∂_r ψ F = -∫ ψ dF` for smooth `ψ` with compact support in `r > 0`.
* **definition** `Breakdown.CellCert.CellFormula.IsHeightWeakPair`: `wt F` and `wt dF` are
  integrable on `[-R, R] × [-Z, Z]`; `F` and `dF` are integrable on the sets
  `δ ≤ |r| ≤ R`, `|z| ≤ Z` for `δ > 0`; and `∫ ∂_z ψ F = -∫ ψ dF` for smooth `ψ` with compact
  support off the line `r = 0`.
* **definition** `Breakdown.CellCert.CellFormula.radialStripTerm`: the function
  `(F / (c - o) + (r - o) / (c - o) · dF) t(z)`.
* **definition** `Breakdown.CellCert.CellFormula.heightStripTerm`: the function
  `(F / (c - o) + (z - o) / (c - o) · dF) wt(r) t(r)`.
* **general lemma** `Breakdown.CellCert.CellFormula.term_integrableOn`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.FormulaDataDefs`. The two predicates are
used by 15 modules each, among them `NavierStokes.Unforced.FracCell.SegmentIndependenceParts`,
`NavierStokes.Unforced.FracCell.SegmentModesGradient`,
`NavierStokes.Unforced.FracCell.SegmentModesPressure`,
`NavierStokes.Unforced.CertCell.RowsMatchTrace` and
`NavierStokes.Unforced.CertCell.StripTraceParts`. The strip terms are used by
`NavierStokes.Unforced.FracCell.SegmentIndependence`,
`NavierStokes.Unforced.FracCell.MeshSkeletonSplit` and
`NavierStokes.Unforced.CertCell.RowsMatchKeySplit`, among others.

## What stays open

Apart from the basic lemmas of its last section, the module states definitions and proves nothing.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

/-- The condition that `dF` is the weak derivative of `F` in `r`: `∫ ∂_r ψ F = -∫ ψ dF` for smooth
`ψ` with compact support in `r > 0`. It also asks that `F` and `r dF` are integrable on
`[0, R] × [-Z, Z]` for all `R`, `Z`, and `dF` on `[δ, R] × [-Z, Z]` for `δ > 0`. -/
def IsRadialWeakPair (F dF : ℝ × ℝ → ℂ) : Prop :=
  (∀ R Z : ℝ, IntegrableOn F (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) ∧
      IntegrableOn (fun p => (p.1 : ℂ) * dF p) (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z)) ∧
  (∀ δ R Z : ℝ, 0 < δ → IntegrableOn dF (Set.Icc δ R ×ˢ Set.Icc (-Z) Z)) ∧
  ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
    ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * dF p

/-- The condition that `dF` is the weak derivative of `F` in `z`: `∫ ∂_z ψ F = -∫ ψ dF` for smooth
`ψ` with compact support off the line `r = 0`. It also asks that `wt(r) F` and `wt(r) dF` are
integrable on `[-R, R] × [-Z, Z]` for all `R`, `Z`, and `F`, `dF` on the sets `δ ≤ |r| ≤ R`,
`|z| ≤ Z` for `δ > 0`. -/
def IsHeightWeakPair (wt : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) : Prop :=
  (∀ R Z : ℝ, IntegrableOn (fun p => (wt p.1 : ℂ) * F p) (Set.Icc (-R) R ×ˢ Set.Icc (-Z) Z) ∧
      IntegrableOn (fun p => (wt p.1 : ℂ) * dF p) (Set.Icc (-R) R ×ˢ Set.Icc (-Z) Z)) ∧
  (∀ δ R Z : ℝ, 0 < δ →
      IntegrableOn F {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z} ∧
      IntegrableOn dF {p : ℝ × ℝ | δ ≤ |p.1| ∧ |p.1| ≤ R ∧ |p.2| ≤ Z}) ∧
  ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, p.1 ≠ 0) →
    ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * F p = -∫ p, (ψ p : ℂ) * dF p

/-- The integrand of the radial strip moment `radialStripMoment`: the function
`(F / (c - o) + (r - o) / (c - o) · dF) t(z)` of `(r, z)`. -/
def radialStripTerm (c o : ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((t p.2 : ℝ) : ℂ)

/-- The integrand of the height strip moment `heightStripMoment`: the function
`(F / (c - o) + (z - o) / (c - o) · dF) wt(r) t(r)` of `(r, z)`. -/
def heightStripTerm (c o : ℝ) (wt : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((wt p.1 * t p.1 : ℝ) : ℂ)

end Breakdown.CellCert.CellFormula

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellFormula

open MeasureTheory in
/-- If `IsHeightWeakPair wt F dF` holds and `t` is continuous, then `heightStripTerm c o wt F dF t`
is integrable on every rectangle `Icc lo hi ×ˢ Icc a b`. It is a sum of two products: `wt * F`
and `wt * dF`, integrable on bounded rectangles, each times a function continuous on the
rectangle. -/
theorem term_integrableOn {wt : ℝ → ℝ} {F dF : ℝ × ℝ → ℂ} (h : IsHeightWeakPair wt F dF)
    {t : ℝ → ℝ} (ht : Continuous t) {c o a b lo hi : ℝ} :
    IntegrableOn (heightStripTerm c o wt F dF t) (Set.Icc lo hi ×ˢ Set.Icc a b) := by
  have hK : IsCompact (Set.Icc lo hi ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hsub : Set.Icc lo hi ×ˢ Set.Icc a b ⊆
      Set.Icc (-(|lo| + |hi|)) (|lo| + |hi|) ×ˢ Set.Icc (-(|a| + |b|)) (|a| + |b|) := by
    intro p hp
    simp only [Set.mem_prod, Set.mem_Icc] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases abs_cases lo <;> cases abs_cases hi <;> cases abs_cases a <;>
      cases abs_cases b <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hF := ((h.1 (|lo| + |hi|) (|a| + |b|)).1).mono_set hsub
  have hdF := ((h.1 (|lo| + |hi|) (|a| + |b|)).2).mono_set hsub
  have h1 := hF.mul_continuousOn (g' := fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * ((t p.1 : ℝ) : ℂ)))
    (by fun_prop) hK
  have h2 := hdF.mul_continuousOn (g' := fun p : ℝ × ℝ => ((((p.2 - o) / (c - o) : ℝ)) : ℂ) * ((t p.1 : ℝ) : ℂ))
    (by fun_prop) hK
  refine (h1.add h2).congr_fun ?_ hK.measurableSet
  intro p _
  simp only [heightStripTerm, Pi.add_apply]
  push_cast
  ring

end Breakdown.CellCert.CellFormula
