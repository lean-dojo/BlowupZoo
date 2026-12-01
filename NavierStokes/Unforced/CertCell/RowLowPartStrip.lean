/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.RowLowPartPoly
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.MeasureTheory.Product
public import PDE.Analysis.MeasureTheory.Product.IteratedIntegral

/-!
# Integrals on rectangles and strips: iterated integrals, traces and finite expansions

Three kinds of integrals appear in the row identity of a cell: over the rectangle of the cell, over
a strip next to a side, and over the side.
`Breakdown.CertCell.CellCalculus.RowLow.Internal.radialStrip_of_smooth` shows `radialStripMoment c o
lo hi φ (CellBox.radialDeriv φ) t = ∫ z in Icc lo hi, φ (c, z) * t z` for a continuously
differentiable `φ`, `c ≠ o` and a continuous `t`.
`Breakdown.CertCell.CellCalculus.RowLow.Internal.seg_expand_fst` and
`Breakdown.CertCell.CellCalculus.RowLow.Internal.cell_expand_pairing` turn a sum over basis indices
into one integral, given the expansion statements.
`NavierStokes.Unforced.CertCell.RowLowPartSegment`,
`NavierStokes.Unforced.CertCell.RowLowPartBoundary` and
`NavierStokes.Unforced.CertCell.RowLowPartVolume` use these lemmas.

## Motivation

The row identity of a cell moves between three kinds of integrals: over the rectangle of the
cell, over a strip next to a side, and over a side. This module collects the tools: Fubini on
a rectangle, the fundamental theorem of calculus in each variable, the meaning of a strip
moment for a smooth function, and the two finite expansions that turn a sum over basis
indices into one integral. It serves the cell calculus of the cell layer (question
`unforced`).

## The idea

On a product of two sets of the line the restricted Lebesgue measure is a product measure, so
an integrable function has iterated integrals in either order. For a function with continuous
partial derivative, the integral of the derivative over a rectangle is the integral over the
opposite sides of the difference of the values. Hence, for a continuously differentiable `φ`,
the strip moment of `(φ, ∂ᵣφ)` between the levels `o` and `c ≠ o` against a continuous test
function `t` is `∫ φ(c, z) t(z) dz`: the strip integrand is the `r`-derivative of
`(r - o) φ/(c - o)`. The same holds in `z`. If the test functions of a segment are
orthonormal on its interval, a polynomial `P` of degree below `N` is the sum of its first `N`
coefficients; then `∑_{d<N} conj(∫ P test_d) ∫ f test_d = ∫ f conj(P)` for integrable `f`.
The cell basis gives the same identity on the rectangle, with the weight `K.lineWeight r`.

## Main results

* **general lemma** `Breakdown.CertCell.CellCalculus.RowLow.Internal.rect_iter_fst`,
  `PDE.Analysis.setIntegral_prod_eq_integral_integral_symm` (in `PDE.Analysis.MeasureTheory.Product`):
  for `f` integrable on `A ×ˢ B`, the integral over `A ×ˢ B` is the iterated integral, in either
  order.
* **general lemma** `PDE.Analysis.setIntegral_Icc_prod_Icc_of_hasDerivAt_fst` (in
  `PDE.Analysis.MeasureTheory.Product.IteratedIntegral`),
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.rect_ftc_snd`: if `dF` is continuous and is the
  derivative of `F` in the first (second) variable at every point, the integral of `dF` over `[a, b]
  × [c, d]` is the integral over `[c, d]` of `F(b, z) - F(a, z)` (over `[a, b]` of `F(r, d) - F(r,
  c)`).
* **general lemma** `Breakdown.CertCell.CellCalculus.RowLow.Internal.radialStrip_of_smooth`,
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.heightStrip_of_smooth`: for a continuously
  differentiable `φ`, `c ≠ o` and continuous `t` (and weight `wt`),
  `radialStripMoment c o lo hi φ (∂ᵣφ) t = ∫_{lo}^{hi} φ(c, z) t(z) dz` and
  `heightStripMoment c o lo hi wt φ (∂_zφ) t = ∫_{lo}^{hi} φ(r, c) wt(r) t(r) dr`.
* **general lemma** `Breakdown.CertCell.CellCalculus.RowLow.Internal.seg_expand_fst`,
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.seg_expand_snd`: assume
  `SegmentTestExpansionStatement`, a segment `S` with nonzero leading coefficients and test
  functions orthonormal on `[S.lo, S.hi]` for degrees below `N`, `P` of class
  `IsUnivariatePoly N` and `f` integrable on the product of `[S.lo, S.hi]` and `[a, b]`. Then
  `∑_{d<N} conj(∫ P test_d) · ∫ f test_d = ∫ f conj(P)`, the test function and `P` being
  taken in the variable of the segment.
* **general lemma** `Breakdown.CertCell.CellCalculus.RowLow.Internal.cell_expand_pairing`: assume
  `CellBasisExpansionStatement`, a cell box `K` with bases `B`, `h` of class `(N, N)` and
  `K.lineWeight r · F` integrable on `K.rect`. Then the sum over `j, l < N` of `B.coef K F j l`
  times the conjugate of the coefficient of `h` equals `∫ K.lineWeight r · F · conj(h)` over
  `K.rect`.
* **general lemma** `PDE.Analysis.integrableOn_Icc_prod_Icc_of_continuous` (in
  `PDE.Analysis.MeasureTheory.Integrability`), `Breakdown.CellCert.CellAnalysis.rect_compact` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CellCert.CellFormula.test_continuous` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`),
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.conj_basisValue`: a continuous function is
  integrable on a closed rectangle; `K.rect` is compact; the test functions of a segment are
  continuous; the basis functions of a cell are real.

There are 3 further public declarations (`rect_restrict`, `icc_ftc`, `basisValue_cont`).

## Relations

The module imports the polynomial lemmas of `NavierStokes.Unforced.CertCell.RowLowPartPoly`.
The two expansion statements are defined in
`NavierStokes.Unforced.CertCell.RowLowPartBasisDefs` and proved in
`NavierStokes.Unforced.CertCell.RowLowPartBasis`. The lemmas are used by
`NavierStokes.Unforced.CertCell.RowLowPartSegment`,
`NavierStokes.Unforced.CertCell.RowLowPartBoundary`,
`NavierStokes.Unforced.CertCell.RowLowPartPressure` and
`NavierStokes.Unforced.CertCell.RowLowPartVolume`; `rect_compact` is also used by
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeafParts`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. The two expansion statements
enter as hypotheses and are proved elsewhere.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.CellCalculus.RowLow.Internal

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

theorem rect_iter_fst {A B : Set ℝ} {f : ℝ × ℝ → ℂ} (hf : IntegrableOn f (A ×ˢ B)) :
    ∫ p in A ×ˢ B, f p = ∫ r in A, ∫ z in B, f (r, z) := by
  rw [volume_restrict_prod_eq_prod]
  rw [IntegrableOn, volume_restrict_prod_eq_prod] at hf
  exact integral_prod f hf

theorem rect_ftc_snd {F dF : ℝ × ℝ → ℂ} (hdF : Continuous dF)
    (hF : ∀ p : ℝ × ℝ, HasDerivAt (fun z => F (p.1, z)) (dF p) p.2) {a b c d : ℝ} (hcd : c ≤ d) :
    ∫ p in Icc a b ×ˢ Icc c d, dF p = ∫ r in Icc a b, (F (r, d) - F (r, c)) := by
  rw [rect_iter_fst (integrableOn_Icc_prod_Icc_of_continuous hdF a b c d)]
  refine setIntegral_congr_fun measurableSet_Icc (fun r _ => ?_)
  exact integral_Icc_eq_sub_of_hasDerivAt (u := fun z => F (r, z)) (hdF.comp (continuous_const.prodMk continuous_id))
    (fun x => hF (r, x)) hcd

theorem radialStrip_of_smooth {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) {c o lo hi : ℝ} (hco : c ≠ o)
    {t : ℝ → ℝ} (ht : Continuous t) :
    radialStripMoment c o lo hi φ (CellBox.radialDeriv φ) t = ∫ z in Icc lo hi, φ (c, z) * (t z : ℂ) := by
  unfold radialStripMoment
  set F : ℝ × ℝ → ℂ := fun p => (((p.1 - o) / (c - o) : ℝ) : ℂ) * φ p * ((t p.2 : ℝ) : ℂ) with hFdef
  have hco' : c - o ≠ 0 := sub_ne_zero.2 hco
  have hdF : Continuous (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * φ p
      + (((p.1 - o) / (c - o) : ℝ) : ℂ) * CellBox.radialDeriv φ p) * ((t p.2 : ℝ) : ℂ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (((p.1 - o) / (c - o) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_const).div_const _)
    have h2 : Continuous (fun p : ℝ × ℝ => ((t p.2 : ℝ) : ℂ)) := Complex.continuous_ofReal.comp (ht.comp continuous_snd)
    exact ((continuous_const.mul hφ.continuous).add (h1.mul (continuous_radialDeriv hφ))).mul h2
  have hF : ∀ p : ℝ × ℝ, HasDerivAt (fun r => F (r, p.2)) (((((1 / (c - o) : ℝ)) : ℂ) * φ p
      + (((p.1 - o) / (c - o) : ℝ) : ℂ) * CellBox.radialDeriv φ p) * ((t p.2 : ℝ) : ℂ)) p.1 := by
    intro p
    have hl : HasDerivAt (fun r : ℝ => (((r - o) / (c - o) : ℝ) : ℂ)) (((1 / (c - o) : ℝ)) : ℂ) p.1 := by
      have := (((hasDerivAt_id p.1).sub_const o).div_const (c - o)).ofReal_comp
      simpa [one_div] using this
    have := (hl.fun_mul (hasDerivAt_fst hφ p)).mul_const ((t p.2 : ℝ) : ℂ)
    simp only [Prod.mk.eta] at this
    exact this
  rw [setIntegral_Icc_prod_Icc_of_hasDerivAt_fst hdF hF (min_le_max)]
  rcases lt_or_gt_of_ne hco with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    have he : edgeSign c o = -1 := by unfold edgeSign; rw [ite_eq_right (not_lt.2 h.le)]
    rw [he, neg_one_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc (fun z _ => ?_)
    simp only [hFdef, sub_self, zero_div, Complex.ofReal_zero, zero_mul, div_self hco', Complex.ofReal_one, one_mul]
    have : (((o - o) / (c - o) : ℝ) : ℂ) = 0 := by simp
    simp
  · rw [min_eq_right h.le, max_eq_left h.le]
    have he : edgeSign c o = 1 := by unfold edgeSign; rw [ite_eq_left h]
    rw [he, one_mul]
    refine setIntegral_congr_fun measurableSet_Icc (fun z _ => ?_)
    simp only [hFdef, sub_self, zero_div, Complex.ofReal_zero, zero_mul, div_self hco', Complex.ofReal_one, one_mul,
      sub_zero]

theorem heightStrip_of_smooth {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) {c o lo hi : ℝ} (hco : c ≠ o)
    {wt t : ℝ → ℝ} (hw : Continuous wt) (ht : Continuous t) :
    heightStripMoment c o lo hi wt φ (CellBox.heightDeriv φ) t =
      ∫ r in Icc lo hi, φ (r, c) * ((wt r * t r : ℝ) : ℂ) := by
  unfold heightStripMoment
  set F : ℝ × ℝ → ℂ := fun p => (((p.2 - o) / (c - o) : ℝ) : ℂ) * φ p * ((wt p.1 * t p.1 : ℝ) : ℂ) with hFdef
  have hco' : c - o ≠ 0 := sub_ne_zero.2 hco
  have hdF : Continuous (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * φ p
      + (((p.2 - o) / (c - o) : ℝ) : ℂ) * CellBox.heightDeriv φ p) * ((wt p.1 * t p.1 : ℝ) : ℂ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (((p.2 - o) / (c - o) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_snd.sub continuous_const).div_const _)
    have h2 : Continuous (fun p : ℝ × ℝ => ((wt p.1 * t p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hw.comp continuous_fst).mul (ht.comp continuous_fst))
    exact ((continuous_const.mul hφ.continuous).add (h1.mul (continuous_heightDeriv hφ))).mul h2
  have hF : ∀ p : ℝ × ℝ, HasDerivAt (fun z => F (p.1, z)) (((((1 / (c - o) : ℝ)) : ℂ) * φ p
      + (((p.2 - o) / (c - o) : ℝ) : ℂ) * CellBox.heightDeriv φ p) * ((wt p.1 * t p.1 : ℝ) : ℂ)) p.2 := by
    intro p
    have hl : HasDerivAt (fun z : ℝ => (((z - o) / (c - o) : ℝ) : ℂ)) (((1 / (c - o) : ℝ)) : ℂ) p.2 := by
      have := (((hasDerivAt_id p.2).sub_const o).div_const (c - o)).ofReal_comp
      simpa [one_div] using this
    have := (hl.fun_mul (hasDerivAt_snd hφ p)).mul_const ((wt p.1 * t p.1 : ℝ) : ℂ)
    simp only [Prod.mk.eta] at this
    exact this
  rw [rect_ftc_snd hdF hF (min_le_max)]
  rcases lt_or_gt_of_ne hco with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    have he : edgeSign c o = -1 := by unfold edgeSign; rw [ite_eq_right (not_lt.2 h.le)]
    rw [he, neg_one_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc (fun z _ => ?_)
    have hc1 : ((c : ℂ) - o) / ((c : ℂ) - o) = 1 := div_self (by exact_mod_cast hco')
    simp [hFdef, hc1]
  · rw [min_eq_right h.le, max_eq_left h.le]
    have he : edgeSign c o = 1 := by unfold edgeSign; rw [ite_eq_left h]
    rw [he, one_mul]
    refine setIntegral_congr_fun measurableSet_Icc (fun z _ => ?_)
    have hc1 : ((c : ℂ) - o) / ((c : ℂ) - o) = 1 := div_self (by exact_mod_cast hco')
    simp [hFdef, hc1]

theorem conj_basisValue (B : CellBases) (j l : ℕ) (p : ℝ × ℝ) :
    (starRingEnd ℂ) (basisValue B j l p) = basisValue B j l p := by
  unfold basisValue
  exact Complex.conj_ofReal _

theorem seg_expand_snd (hexp : SegmentTestExpansionStatement) {S : FaceSegment} {N : ℕ}
    (hlead : ∀ d, S.testCoef d d ≠ 0)
    (horth : ∀ d d', d < N → d' < N →
      ∫ u in Icc S.lo S.hi, S.test d u * S.test d' u = if d = d' then 1 else 0)
    {P : ℝ → ℂ} (hP : IsUnivariatePoly N P) {a b : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f (Icc a b ×ˢ Icc S.lo S.hi)) :
    ∑ d ∈ Finset.range N, (starRingEnd ℂ) (∫ w in Icc S.lo S.hi, P w * (S.test d w : ℂ)) *
        ∫ p in Icc a b ×ˢ Icc S.lo S.hi, f p * (S.test d p.2 : ℂ)
      = ∫ p in Icc a b ×ˢ Icc S.lo S.hi, f p * (starRingEnd ℂ) (P p.2) := by
  have hE := hexp S N hlead horth P hP
  have hc : ∀ p : ℝ × ℝ, f p * (starRingEnd ℂ) (P p.2) = ∑ d ∈ Finset.range N,
      (starRingEnd ℂ) (∫ w in Icc S.lo S.hi, P w * (S.test d w : ℂ)) * (f p * (S.test d p.2 : ℂ)) := by
    intro p
    rw [hE p.2, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hc]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [integral_const_mul]
  · intro d _
    refine Integrable.const_mul ?_ _
    exact hf.mul_continuousOn
      (Complex.continuous_ofReal.comp ((CellCert.CellFormula.test_continuous S d).comp continuous_snd)).continuousOn
      (isCompact_Icc.prod isCompact_Icc)

theorem seg_expand_fst (hexp : SegmentTestExpansionStatement) {S : FaceSegment} {N : ℕ}
    (hlead : ∀ d, S.testCoef d d ≠ 0)
    (horth : ∀ d d', d < N → d' < N →
      ∫ u in Icc S.lo S.hi, S.test d u * S.test d' u = if d = d' then 1 else 0)
    {P : ℝ → ℂ} (hP : IsUnivariatePoly N P) {a b : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f (Icc S.lo S.hi ×ˢ Icc a b)) :
    ∑ d ∈ Finset.range N, (starRingEnd ℂ) (∫ w in Icc S.lo S.hi, P w * (S.test d w : ℂ)) *
        ∫ p in Icc S.lo S.hi ×ˢ Icc a b, f p * (S.test d p.1 : ℂ)
      = ∫ p in Icc S.lo S.hi ×ˢ Icc a b, f p * (starRingEnd ℂ) (P p.1) := by
  have hE := hexp S N hlead horth P hP
  have hc : ∀ p : ℝ × ℝ, f p * (starRingEnd ℂ) (P p.1) = ∑ d ∈ Finset.range N,
      (starRingEnd ℂ) (∫ w in Icc S.lo S.hi, P w * (S.test d w : ℂ)) * (f p * (S.test d p.1 : ℂ)) := by
    intro p
    rw [hE p.1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hc]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [integral_const_mul]
  · intro d _
    refine Integrable.const_mul ?_ _
    exact hf.mul_continuousOn
      (Complex.continuous_ofReal.comp ((CellCert.CellFormula.test_continuous S d).comp continuous_fst)).continuousOn
      (isCompact_Icc.prod isCompact_Icc)

/-- If `CellBasisExpansionStatement`, the coefficients of `F` paired with those of a polynomial `h`
give the integral of `F` against the conjugate of `h`. That is, `∑ j ∈ Finset.range N, ∑ l ∈
Finset.range N, B.coef K F j l * (starRingEnd ℂ) (∫ x in K.rect, K.lineWeight x.1 * h x * basisValue
B j l x) = ∫ p in K.rect, K.lineWeight p.1 * F p * (starRingEnd ℂ) (h p)`. Here `K` is a valid cell
box with valid bases `B`, `IsBivariatePoly N N h`, and `K.lineWeight p.1 * F p` is integrable on
`K.rect`. -/
theorem cell_expand_pairing (hexp : CellBasisExpansionStatement) {K : CellBox} {B : CellBases} (hK : IsCellBox K)
    (hB : IsCellBases K B) {N : ℕ} {h : ℝ × ℝ → ℂ} (hh : IsBivariatePoly N N h) {F : ℝ × ℝ → ℂ}
    (hF : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F p) K.rect) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, B.coef K F j l *
        (starRingEnd ℂ) (∫ x in K.rect, (K.lineWeight x.1 : ℂ) * h x * basisValue B j l x)
      = ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * F p * (starRingEnd ℂ) (h p) := by
  have hE := hexp K B hK hB N h hh
  have hc : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * F p * (starRingEnd ℂ) (h p) =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (starRingEnd ℂ) (∫ x in K.rect, (K.lineWeight x.1 : ℂ) * h x * basisValue B j l x) *
          ((K.lineWeight p.1 : ℂ) * F p * basisValue B j l p) := by
    intro p
    rw [hE p, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, conj_basisValue]
    ring
  have hint : ∀ j l, Integrable (fun p => (K.lineWeight p.1 : ℂ) * F p * basisValue B j l p)
      (volume.restrict K.rect) :=
    fun j l => hF.mul_continuousOn (basis_cont B j l).continuousOn (CellCert.CellAnalysis.rect_compact K)
  simp_rw [hc]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => (hint j l).const_mul _))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_finsetSum _ (fun l _ => (hint j l).const_mul _)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [integral_const_mul, mul_comm]
  rfl

end Breakdown.CertCell.CellCalculus.RowLow.Internal
