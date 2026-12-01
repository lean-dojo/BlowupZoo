/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDefs

/-!
# Row modes on the sides of a cell are polynomials when they are on the face segments

## Motivation

The value of a row in a cell layout is computed from moments on the sides of the cell. For
that the angular modes of the row field must be polynomials on each side. The cell data state
this on the face segments, in terms of the test polynomials of each segment. This module
passes from the segments to the sides and to monomials. It serves the analogue with fractional
dissipation, in the bound for one cell of the fractional cell system (question `unforced`).

## The idea

The test polynomial of degree `d` of a face segment is `∑_{i ≤ d} testCoef d i · t^i`. So a
combination of the test polynomials of degrees at most `degSide` is a polynomial of degree at
most `degSide` in `t`, and its coefficients are finite sums (`test_sum_monomial`). Every side
of the box, except the side `r = 0` of a box at the axis, carries at least one segment of the
layout, and the hypothesis on that segment speaks of all points of the rectangle on the line
of the segment. This gives the polynomial for the whole side.

## Main results

* **general lemma** `Breakdown.CellCert.CellFormula.FaceSegment.test_sum_monomial`: a combination
  `∑_d cf d · test d t` of the test polynomials of a face segment equals
  `∑_i (∑_{d ≥ i} cf d · testCoef d i) t^i`.
* **all** `Breakdown.CellCert.CellFormula.rowFacePoly_of_segment_row`: for a valid cell layout,
  a row `a` and a mode `n`, suppose that on the line of each segment each component of the row
  mode is a combination of the test polynomials of degree at most `degSide` of that segment.
  Then on each side `e` other than the axis side, the normal component of the row mode (the
  radial one on a side `r = const`, the vertical one on a side `z = const`) is a polynomial of
  degree at most `degSide` in the variable along the side.
* **all** `Breakdown.CellCert.CellFormula.rowFacePoly_of_segments`: the same for all rows of
  the row set of the cell and all modes.

## Relations

The module uses the definitions of `NavierStokes.Unforced.FracCell.FormulaDefs` and of
`NavierStokes.Unforced.FracCell.StatementDefs` (`Breakdown.CellCert.CellFormula.rowModeVec`,
`Breakdown.CellCert.CellFormula.faceLevel`). `rowFacePoly_of_segments` is used by
`NavierStokes.Unforced.FracCell.LayoutRowValue`.

## What stays open

That the row modes are polynomials on the segments is a hypothesis, which the cell data of a
fractional cell system supply.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open CellAnalysis

theorem FaceSegment.test_sum_monomial (S : FaceSegment) (D : ℕ) (cf : Fin (D + 1) → ℂ) (t : ℝ) :
    ∑ d : Fin (D + 1), cf d * ((S.test d t : ℝ) : ℂ) =
      ∑ i : Fin (D + 1), (∑ d : Fin (D + 1), if (i : ℕ) ≤ d then cf d * (S.testCoef d i : ℂ) else 0) *
        (t : ℂ) ^ (i : ℕ) := by
  have h1 : ∀ d : Fin (D + 1), ((S.test d t : ℝ) : ℂ) =
      ∑ i : Fin (D + 1), if (i : ℕ) ≤ d then (S.testCoef d i : ℂ) * (t : ℂ) ^ (i : ℕ) else 0 := by
    intro d
    have e1 : ((S.test d t : ℝ) : ℂ) = ∑ i ∈ Finset.range (d + 1), (S.testCoef d i : ℂ) * (t : ℂ) ^ i := by
      simp only [FaceSegment.test, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    have e2 : ∑ i ∈ Finset.range (d + 1), (S.testCoef d i : ℂ) * (t : ℂ) ^ i =
        ∑ i ∈ Finset.range (D + 1), if i ≤ (d : ℕ) then (S.testCoef d i : ℂ) * (t : ℂ) ^ i else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have := d.is_lt
      omega
    rw [e1, e2]
    exact (Fin.sum_univ_eq_sum_range
      (fun i => if i ≤ (d : ℕ) then (S.testCoef d i : ℂ) * (t : ℂ) ^ i else 0) (D + 1)).symm
  simp only [h1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem rowFacePoly_of_segment_row {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {L : CellLayout} (hL : IsCellLayout c K S B L) (a : Fin N) (n : ℤ)
    (hseg : ∀ s i, ∃ P : ℝ → ℂ, (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, P t = ∑ d, cf d * ((L.segment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.segment s).radial → p.1 = (L.segment s).level → rowModeVec c a n p i = P p.2) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level → rowModeVec c a n p i = P p.1))
    (e : Fin 4) (he : ¬ (e.val = 0 ∧ K.r₁ = 0)) :
    ∃ Pl : ℝ → ℂ, (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, Pl t = ∑ d, cf d * (t : ℂ) ^ (d : ℕ)) ∧
      ∀ p ∈ K.rect, (e.val < 2 → p.1 = faceLevel L e → rowModeVec c a n p 0 = Pl p.2) ∧
        (2 ≤ e.val → p.2 = faceLevel L e → rowModeVec c a n p 2 = Pl p.1) := by
  have hK := hL.box_valid
  have hu : (if e.val < 2 then K.z₁ ≤ K.z₁ ∧ K.z₁ ≤ K.z₂ else K.r₁ ≤ K.z₁ ∧ K.z₁ ≤ K.r₂) ∨
      (if e.val < 2 then K.z₁ ≤ K.r₁ ∧ K.r₁ ≤ K.z₂ else K.r₁ ≤ K.r₁ ∧ K.r₁ ≤ K.r₂) := by
    by_cases he2 : e.val < 2
    · left
      rw [ite_eq_left he2]
      exact ⟨le_rfl, hK.z_order.2.le⟩
    · right
      rw [ite_eq_right he2]
      exact ⟨le_rfl, hK.r_order.2.le⟩
  have hcov : ∃ s ∈ L.sideSegments e, True := by
    rcases hu with hu | hu
    · obtain ⟨s, hs, -⟩ := hL.sideSegments_cover e (fun h0 hr => he ⟨h0, hr⟩) K.z₁ hu
      exact ⟨s, hs, trivial⟩
    · obtain ⟨s, hs, -⟩ := hL.sideSegments_cover e (fun h0 hr => he ⟨h0, hr⟩) K.r₁ hu
      exact ⟨s, hs, trivial⟩
  obtain ⟨s, hs, -⟩ := hcov
  obtain ⟨hrad, hlev⟩ := hL.sideSegments_spec e s hs
  have hlevel : (L.segment s).level = faceLevel L e := by
    rw [hlev, faceLevel, hL.box_eq]
  by_cases he2 : e.val < 2
  · have hr : (L.segment s).radial := hrad.2 he2
    obtain ⟨P, ⟨cf, hcf⟩, hP⟩ := hseg s 0
    refine ⟨P, ⟨fun i => ∑ d : Fin (L.degSide + 1),
        if (i : ℕ) ≤ d then cf d * ((L.segment s).testCoef d i : ℂ) else 0,
      fun t => by rw [hcf t, FaceSegment.test_sum_monomial]⟩, fun p hp =>
        ⟨fun _ hp1 => (hP p hp).1 hr (hp1.trans hlevel.symm), fun h => absurd h (by omega)⟩⟩
  · have hr : ¬ (L.segment s).radial := fun h => he2 (hrad.1 h)
    obtain ⟨P, ⟨cf, hcf⟩, hP⟩ := hseg s 2
    refine ⟨P, ⟨fun i => ∑ d : Fin (L.degSide + 1),
        if (i : ℕ) ≤ d then cf d * ((L.segment s).testCoef d i : ℂ) else 0,
      fun t => by rw [hcf t, FaceSegment.test_sum_monomial]⟩, fun p hp =>
        ⟨fun h => absurd h he2, fun _ hp2 => (hP p hp).2 hr (hp2.trans hlevel.symm)⟩⟩

theorem rowFacePoly_of_segments {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {R : CellRows N slots k} {L : CellLayout} (hL : IsCellLayout c K S B L)
    (hseg : ∀ a ∈ R.rowSet, ∀ s n i, ∃ P : ℝ → ℂ, (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, P t = ∑ d, cf d * ((L.segment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.segment s).radial → p.1 = (L.segment s).level → rowModeVec c a n p i = P p.2) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level → rowModeVec c a n p i = P p.1)) :
    ∀ a ∈ R.rowSet, ∀ (n : ℤ) (e : Fin 4), ¬ (e.val = 0 ∧ K.r₁ = 0) → ∃ Pl : ℝ → ℂ,
      (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, Pl t = ∑ d, cf d * (t : ℂ) ^ (d : ℕ)) ∧
      ∀ p ∈ K.rect, (e.val < 2 → p.1 = faceLevel L e → rowModeVec c a n p 0 = Pl p.2) ∧
        (2 ≤ e.val → p.2 = faceLevel L e → rowModeVec c a n p 2 = Pl p.1) :=
  fun a ha n e he => rowFacePoly_of_segment_row hL a n (fun s i => hseg a ha s n i) e he

end CellFormula

end CellCert

end Breakdown
