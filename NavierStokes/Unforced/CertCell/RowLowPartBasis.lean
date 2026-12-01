/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.RowLowPartBasisDefs
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Scalar.Definitions

/-!
# Polynomials are recovered from their coefficients in the orthonormal bases of a cell

A polynomial of degree below `N` is the sum of its integrals against the first `N` polynomials of an
orthonormal basis, times these polynomials. `Breakdown.CertCell.CellCalculus.cellBasisExpansion`
proves this in the product basis of a cell, with the line weight, and
`Breakdown.CertCell.CellCalculus.segmentTestExpansion` in the test polynomials of a face segment.
Both rest on `Breakdown.CertCell.CellCalculus.Internal.pow_mem`: if `c d d ≠ 0` for all `d`, the
monomial `uⁿ` lies in the span of the first `n + 1` polynomials.
`NavierStokes.Unforced.CertCell.RowLowPart` passes the two results to
`Breakdown.CertCell.CellCalculus.rowLowPart_of_parts`.

## Motivation

The data of a cell are coefficients of the modes in an orthonormal basis of polynomials on
the cell, and moments against orthonormal test polynomials on face segments. A row pairs
the modes with a polynomial test field. To write the pairing through the data, the test
polynomial must be expanded in the same bases. This module proves the two expansions. It
serves the row expansion of the cell layer (question `unforced`).

## The idea

The basis polynomials have a triangular array of coefficients with nonzero diagonal: the
polynomial of index `d` has degree exactly `d`. By induction every monomial `uⁿ` lies in the
span of the first `n + 1` basis polynomials, so every polynomial of degree below `N` is a
combination of the first `N`. Orthonormality then identifies the coefficients of the
combination with the integrals against the basis. On a cell the basis is the product of
the radial and the height polynomials, orthonormal for the line weight on the rectangle;
on a segment it is the family of test polynomials of the segment.

## Main results

* **general lemma** `Breakdown.CertCell.CellCalculus.cellBasisExpansion`: the proposition
  `CellBasisExpansionStatement`. For a cell box with valid bases and a polynomial `h` of
  degree below `N` in each variable, `h(p)` is the sum over `j, l < N` of
  `(∫ w h B_{jl}) · B_{jl}(p)`, with `w` the line weight and `B_{jl}` the basis functions.
* **general lemma** `Breakdown.CertCell.CellCalculus.segmentTestExpansion`: the proposition
  `SegmentTestExpansionStatement`. For a face segment whose first `N` test polynomials are
  orthonormal on the segment and have nonzero leading coefficients, a polynomial `f` of
  degree below `N` satisfies `f(u) = ∑ d < N, (∫ f · test d) · test d (u)`.
* **definition** `Breakdown.CertCell.CellCalculus.Internal.triPolyC` and
  `Breakdown.CertCell.CellCalculus.Internal.triSpan`: the polynomial
  `∑ i ≤ d, c d i uⁱ` of a triangular array `c` as a complex number, and the complex span of the
  first `n` of them. `Breakdown.CertCell.CellCalculus.Internal.triPolyC_eq_ofReal` says that it is
  the real polynomial `PDE.Analysis.triPoly` of `PDE.Analysis.Scalar.Definitions`.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.pow_mem`: if `c d d ≠ 0` for all `d`,
  the monomial `uⁿ` lies in the span of the first `n + 1` polynomials.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.poly_expand`: under the same
  hypothesis a polynomial of degree below `N` is a combination of the first `N`.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.cell_orthonormal` and
  `Breakdown.CertCell.CellCalculus.Internal.cell_extract`: the product basis of a cell is
  orthonormal for the line weight on the rectangle, and the coefficients of a combination
  are recovered by integration.

There are 9 further lemmas on continuity and on the spans.

## Relations

The two statements and the notions of univariate and bivariate polynomials are defined in
`NavierStokes.Unforced.CertCell.RowLowPartBasisDefs`, the only library import.
`NavierStokes.Unforced.CertCell.RowLowPart` passes the two results to
`Breakdown.CertCell.CellCalculus.rowLowPart_of_parts`.

The module uses the shared lemmas `PDE.Analysis.setIntegral_sum_mul_eq_coeff_of_orthonormal` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

Nothing: the lemmas are proved for all valid bases and all segments with orthonormal test
polynomials. They do not mention the equations.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula

namespace Internal

/-- The polynomial `∑ i ≤ d, c d i uⁱ` of a triangular array `c`, as a complex number. -/
def triPolyC (c : ℕ → ℕ → ℝ) (d : ℕ) (u : ℝ) : ℂ :=
  ((∑ i ∈ Finset.range (d + 1), c d i * u ^ i : ℝ) : ℂ)

/-- `triPolyC` is the real polynomial `PDE.Analysis.triPoly` read as a complex number. -/
theorem triPolyC_eq_ofReal (c : ℕ → ℕ → ℝ) (d : ℕ) (u : ℝ) :
    triPolyC c d u = ((PDE.Analysis.triPoly c d u : ℝ) : ℂ) := rfl

def triSpan (c : ℕ → ℕ → ℝ) (n : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (Set.range (fun d : Fin n => triPolyC c d))

theorem triPolyC_continuous (c : ℕ → ℕ → ℝ) (d : ℕ) : Continuous (triPolyC c d) :=
  Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i))

theorem triSpan_mono (c : ℕ → ℕ → ℝ) {n m : ℕ} (h : n ≤ m) : triSpan c n ≤ triSpan c m := by
  apply Submodule.span_mono
  rintro _ ⟨d, rfl⟩
  exact ⟨Fin.castLE h d, rfl⟩

theorem triPolyC_mem (c : ℕ → ℕ → ℝ) {d n : ℕ} (h : d < n) : triPolyC c d ∈ triSpan c n :=
  Submodule.subset_span ⟨⟨d, h⟩, rfl⟩

/-- If `c d d ≠ 0` for all `d`, the monomial `uⁿ` lies in `triSpan c (n + 1)`, the complex span of
the polynomials `triPolyC c d` with `d ≤ n`. Here `triPolyC c d` is `∑ i ≤ d, c d i uⁱ`, for an
array `c` of real coefficients. -/
theorem pow_mem (c : ℕ → ℕ → ℝ) (hc : ∀ d, c d d ≠ 0) (n : ℕ) :
    (fun u : ℝ => (u : ℂ) ^ n) ∈ triSpan c (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn : (c n n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc n)
    have e : (fun u : ℝ => (u : ℂ) ^ n) = ((c n n : ℂ))⁻¹ • (triPolyC c n -
        ∑ i ∈ Finset.range n, (c n i : ℂ) • (fun u : ℝ => (u : ℂ) ^ i)) := by
      funext u
      simp only [triPolyC, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      push_cast
      rw [Finset.sum_range_succ]
      field_simp
      ring
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (triPolyC_mem c (Nat.lt_succ_self n)) ?_)
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (triSpan_mono c (by have := Finset.mem_range.mp hi; omega) (ih i (Finset.mem_range.mp hi)))

theorem expand_of_mem (c : ℕ → ℕ → ℝ) (N : ℕ) (g : ℝ → ℂ) (hg : g ∈ triSpan c N) :
    ∃ b : ℕ → ℂ, ∀ u, g u = ∑ d ∈ Finset.range N, b d * triPolyC c d u := by
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
  refine ⟨fun d => if h : d < N then b ⟨d, h⟩ else 0, fun u => ?_⟩
  rw [← hb, Finset.sum_apply,
    ← Fin.sum_univ_eq_sum_range (fun d => (if h : d < N then b ⟨d, h⟩ else 0) * triPolyC c d u)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [d.isLt]

theorem pow_expand (c : ℕ → ℕ → ℝ) (hc : ∀ d, c d d ≠ 0) (N i : ℕ) (hi : i < N) :
    ∃ b : ℕ → ℂ, ∀ u : ℝ, (u : ℂ) ^ i = ∑ d ∈ Finset.range N, b d * triPolyC c d u :=
  expand_of_mem c N _ (triSpan_mono c hi (pow_mem c hc i))

/-- If `c d d ≠ 0` for all `d`, a polynomial `f` of degree below `N` is a complex combination of the
polynomials `triPolyC c d` with `d < N`. Here `triPolyC c d` is `∑ i ≤ d, c d i uⁱ`, and degree
below `N` means `IsUnivariatePoly N f`. -/
theorem poly_expand (c : ℕ → ℕ → ℝ) (hc : ∀ d, c d d ≠ 0) (N : ℕ) (f : ℝ → ℂ)
    (hf : IsUnivariatePoly N f) :
    ∃ b : ℕ → ℂ, ∀ u, f u = ∑ d ∈ Finset.range N, b d * triPolyC c d u := by
  obtain ⟨a, ha⟩ := hf
  apply expand_of_mem
  have e : f = ∑ i ∈ Finset.range N, a i • (fun u : ℝ => (u : ℂ) ^ i) := by
    funext u
    rw [ha u, Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (triSpan_mono c (Finset.mem_range.mp hi) (pow_mem c hc i))

theorem ofReal_ite (p : Prop) [Decidable p] : (((if p then 1 else 0 : ℝ)) : ℂ) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem basisValue_eq (B : CellBases) (j l : ℕ) (q : ℝ × ℝ) :
    basisValue B j l q = triPolyC B.radialCoef j q.1 * triPolyC B.heightCoef l q.2 := by
  unfold basisValue triPolyC CellBases.radialPoly CellBases.heightPoly
  push_cast
  rfl

theorem cell_orthonormal (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (i k : ℕ × ℕ) :
    ∫ x in K.rect, (K.lineWeight x.1 : ℂ) * basisValue B i.1 i.2 x * basisValue B k.1 k.2 x =
      if i = k then 1 else 0 := by
  have e : (fun x : ℝ × ℝ => (K.lineWeight x.1 : ℂ) * basisValue B i.1 i.2 x * basisValue B k.1 k.2 x) =
      fun x => (fun r => ((K.lineWeight r * B.radialPoly i.1 r * B.radialPoly k.1 r : ℝ) : ℂ)) x.1 *
        (fun z => ((B.heightPoly i.2 z * B.heightPoly k.2 z : ℝ) : ℂ)) x.2 := by
    funext x
    unfold basisValue
    push_cast
    ring
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r => ((K.lineWeight r * B.radialPoly i.1 r * B.radialPoly k.1 r : ℝ) : ℂ))
    (fun z => ((B.heightPoly i.2 z * B.heightPoly k.2 z : ℝ) : ℂ)) (Set.Icc K.r₁ K.r₂) (Set.Icc K.z₁ K.z₂)
  rw [e, CellBox.rect, Measure.volume_eq_prod, hprod, integral_complex_ofReal,
    integral_complex_ofReal, hB.radial_orthonormal, hB.height_orthonormal, ofReal_ite, ofReal_ite]
  obtain ⟨i1, i2⟩ := i
  obtain ⟨k1, k2⟩ := k
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem cell_extract (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (N : ℕ)
    (b : ℕ × ℕ → ℂ) (jl : ℕ × ℕ) (hjl : jl ∈ Finset.range N ×ˢ Finset.range N) :
    ∫ x in K.rect, (K.lineWeight x.1 : ℂ) *
      (∑ i ∈ Finset.range N ×ˢ Finset.range N, b i * basisValue B i.1 i.2 x) *
        basisValue B jl.1 jl.2 x = b jl := by
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  refine setIntegral_sum_mul_eq_coeff_of_orthonormal (volume : Measure (ℝ × ℝ)) K.rect (Finset.range N ×ˢ Finset.range N)
    (fun x => (K.lineWeight x.1 : ℂ)) (fun i x => basisValue B i.1 i.2 x) ?_
    (fun i _ k _ => cell_orthonormal K B hB i k) b jl hjl
  intro i _ k _
  exact (((Complex.continuous_ofReal.comp ((CellCert.CellAnalysis.lineWeight_cont K).comp continuous_fst)).mul
      (basis_cont B i.1 i.2)).mul
        (basis_cont B k.1 k.2)).continuousOn.integrableOn_compact hcomp

end Internal

open Internal

/-- The proposition `CellBasisExpansionStatement`. For a cell box with valid bases and a polynomial
`h` of degree below `N` in each variable, `h(p)` is the sum over `j, l < N` of
`(∫ w h B_{jl}) · B_{jl}(p)`. Here `w` is the line weight, `B_{jl}` is `basisValue B j l` and the
integral is over the rectangle of the box. -/
theorem cellBasisExpansion : CellBasisExpansionStatement := by
  intro K B _ hB N h hh p
  obtain ⟨a, ha⟩ := hh
  have hr : ∀ d, B.radialCoef d d ≠ 0 := fun d => (hB.radial_leading d).ne'
  have hz : ∀ d, B.heightCoef d d ≠ 0 := fun d => (hB.height_leading d).ne'
  choose! α hα using fun i (hi : i < N) => pow_expand B.radialCoef hr N i hi
  choose! β hβ using fun k (hk : k < N) => pow_expand B.heightCoef hz N k hk
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ × ℕ → ℂ, b = fun jl =>
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, a i k * α i jl.1 * β k jl.2 := ⟨_, rfl⟩
  have hexp : ∀ q : ℝ × ℝ,
      h q = ∑ jl ∈ Finset.range N ×ˢ Finset.range N, b jl * basisValue B jl.1 jl.2 q := by
    intro q
    have hterm : ∀ i ∈ Finset.range N, ∀ k ∈ Finset.range N,
        a i k * (q.1 : ℂ) ^ i * (q.2 : ℂ) ^ k = ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
          a i k * α i j * β k l * basisValue B j l q := by
      intro i hi k hk
      rw [hα i (Finset.mem_range.mp hi), hβ k (Finset.mem_range.mp hk), mul_assoc,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [basisValue_eq]
      ring
    rw [ha q, Finset.sum_product]
    simp only [hbdef, Finset.sum_mul]
    calc ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, a i k * (q.1 : ℂ) ^ i * (q.2 : ℂ) ^ k
        = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
            a i k * α i j * β k l * basisValue B j l q :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => hterm i hi k hk
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            a i k * α i j * β k l * basisValue B j l q :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            a i k * α i j * β k l * basisValue B j l q := Finset.sum_comm
      _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range N,
            a i k * α i j * β k l * basisValue B j l q :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
            a i k * α i j * β k l * basisValue B j l q :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hcoef : ∀ jl ∈ Finset.range N ×ˢ Finset.range N,
      ∫ x in K.rect, (K.lineWeight x.1 : ℂ) * h x * basisValue B jl.1 jl.2 x = b jl := by
    intro jl hjl
    simp only [hexp]
    exact cell_extract K B hB N b jl hjl
  rw [hexp p, Finset.sum_product]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
  rw [hcoef (j, l) (Finset.mem_product.mpr ⟨hj, hl⟩)]

/-- The proposition `SegmentTestExpansionStatement`. Let `S` be a face segment whose test
polynomials have nonzero leading coefficients (`S.testCoef d d ≠ 0` for all `d`) and whose first `N`
are orthonormal on `[S.lo, S.hi]`. Then a polynomial `f` of degree below `N` satisfies
`f(u) = ∑ d < N, (∫ f · S.test d) · S.test d u`. -/
theorem segmentTestExpansion : SegmentTestExpansionStatement := by
  intro S N hc hON f hf u
  obtain ⟨b, hb⟩ := poly_expand S.testCoef hc N f hf
  have hT : ∀ d w, (S.test d w : ℂ) = triPolyC S.testCoef d w := fun _ _ => rfl
  have hint : ∀ i ∈ Finset.range N, ∀ k ∈ Finset.range N,
      IntegrableOn (fun x => (1 : ℂ) * triPolyC S.testCoef i x * triPolyC S.testCoef k x)
        (Set.Icc S.lo S.hi) volume := fun i _ k _ =>
    ((continuous_const.mul (triPolyC_continuous _ i)).mul
      (triPolyC_continuous _ k)).continuousOn.integrableOn_compact isCompact_Icc
  have hON' : ∀ i ∈ Finset.range N, ∀ k ∈ Finset.range N,
      ∫ x in Set.Icc S.lo S.hi, (1 : ℂ) * triPolyC S.testCoef i x * triPolyC S.testCoef k x =
        if i = k then 1 else 0 := by
    intro i hi k hk
    have h1 : (fun x => (1 : ℂ) * triPolyC S.testCoef i x * triPolyC S.testCoef k x) =
        fun x => ((S.test i x * S.test k x : ℝ) : ℂ) := by
      funext x
      rw [← hT, ← hT]
      push_cast
      ring
    rw [h1, integral_complex_ofReal, hON i k (Finset.mem_range.mp hi) (Finset.mem_range.mp hk), ofReal_ite]
  have hcoef : ∀ d ∈ Finset.range N,
      ∫ w in Set.Icc S.lo S.hi, f w * (S.test d w : ℂ) = b d := by
    intro d hd
    have h2 : (fun w => f w * (S.test d w : ℂ)) =
        fun w => (1 : ℂ) * (∑ i ∈ Finset.range N, b i * triPolyC S.testCoef i w) * triPolyC S.testCoef d w := by
      funext w
      rw [hb w, hT, one_mul]
    rw [h2]
    exact setIntegral_sum_mul_eq_coeff_of_orthonormal volume _ _ _ _ hint hON' b d hd
  rw [Finset.sum_congr rfl fun d hd => by rw [hcoef d hd], hb u]
  rfl

end CellCalculus

end CertCell

end Breakdown
