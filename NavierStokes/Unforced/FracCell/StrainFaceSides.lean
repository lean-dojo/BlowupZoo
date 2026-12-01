/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SegmentExpand

/-!
# Moments on a whole face from the moments on its segments

## Motivation

The data of a cell hold moments on segments of its faces, against the first test polynomials
of each segment. The rules for the gradient need moments on a whole face against any
polynomial of small degree. This module proves the two evaluation statements: such a moment
of a velocity mode, or of its derivative across the face, is the stated linear combination
of the segment data. It serves the analogue with fractional dissipation, in the bound for
one cell (question `unforced`).

## The idea

The segments of a face cover it and meet only at end points. On each segment the test
polynomials `test 0, …, test d` are orthonormal and span the polynomials of degree at most
`d`. So a polynomial `t` of degree at most `d` equals `∑ ⟨t, test d'⟩ test d'` on each
segment, and the integral over the strip of the face splits into the strips of the
segments. The coefficients `⟨t, test d'⟩` (`segmentTestPair`) are the entries of the rows
`sideVelocityRow` and `sideGradientRow`. The splitting needs the integrability of the strip
integrands, which is the hypothesis `SideStripIntegrableStatement`.

## Main results

* **all** `Breakdown.CellCert.CellFormula.sideVelocityEval_of`:
  `SideStripIntegrableStatement` implies `SideVelocityEvalStatement`, the evaluation of the
  velocity moments against polynomials of degree at most `degSide + 1`.
* **all** `Breakdown.CellCert.CellFormula.sideGradientEval_of`:
  `SideStripIntegrableStatement` implies `SideGradientEvalStatement`, the evaluation of the
  moments of the derivative across the face against polynomials of degree at most `degSide`.

One private lemma evaluates a sum of unit rows on the data.

## Relations

The module uses `Breakdown.CellCert.CellFormula.radial_segments_sum` and
`Breakdown.CellCert.CellFormula.height_segments_sum` of
`NavierStokes.Unforced.FracCell.SegmentExpand`. The statements are defined in
`NavierStokes.Unforced.FracCell.StrainFaceDefs`. The two theorems are used in
`NavierStokes.Unforced.FracCell.StrainFaceGuarded`, with
`Breakdown.CellCert.CellFormula.sideStripIntegrable_holds`. The module
`NavierStokes.Unforced.FracCell.StrainFace` imports this one.

## What stays open

The integrability of the strip integrands is a hypothesis here; it is proved in
`NavierStokes.Unforced.FracCell.StrainFaceSideStripIntegrable`. The inner face of a cell on
the axis is excluded by the statements.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

theorem sideGradientEval_of (hI : SideStripIntegrableStatement) : SideGradientEvalStatement := by
  intro k N c K S B L hL x hx n e a t he ht
  have hb := hL.box_eq
  subst hb
  unfold CellLayout.sideGradientRow
  rw [row_sum x (L.sideSegments e) (L.degSide + 1) (fun s d => ((L.segmentTestPair s t d : ℝ) : ℂ))
    (fun s d => CellDatum.sideGradient n s a d)]
  have hlead : ∀ s ∈ L.sideSegments e, ∀ d, (L.segment s).testCoef d d ≠ 0 :=
    fun s _ d => (hL.segment_valid s).test_leading d
  have horth : ∀ s ∈ L.sideSegments e, ∀ d d', d ≤ L.degSide → d' ≤ L.degSide →
      ∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, (L.segment s).test d u * (L.segment s).test d' u =
        if d = d' then 1 else 0 :=
    fun s _ d d' h1 h2 => hL.segment_orthonormal s d d' (by omega) (by omega)
  have hdisj := hL.sideSegments_disjoint e
  have hcov := hL.sideSegments_cover e he
  obtain ⟨hIr, hIh⟩ := hI c L.box S B L hL x hx n e a he
  by_cases he2 : e.val < 2
  · have hspec : ∀ s ∈ L.sideSegments e, (L.segment s).radial = true ∧ (L.segment s).level = faceLevel L e ∧
        (L.segment s).other = L.sideOther e ∧ L.box.z₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ L.box.z₂ := by
      intro s hs
      obtain ⟨h1, h2⟩ := hL.sideSegments_spec e s hs
      have hr : (L.segment s).radial = true := h1.mpr he2
      have hlev : (L.segment s).level = faceLevel L e := by
        rw [h2]
        unfold faceLevel
        rfl
      refine ⟨hr, hlev, ?_, ?_⟩
      · rw [((hL.segment_other_in_box s).1 hr), hlev]
        unfold CellLayout.sideOther
        rw [ite_eq_left he2]
      · rcases hL.segment_on_side s with h3 | h3
        · exact ⟨h3.2.2.1, h3.2.2.2.1⟩
        · exact absurd hr h3.1
    have hterm : ∀ s ∈ L.sideSegments e, ∑ d' ∈ Finset.range (L.degSide + 1),
        (if h : d' < L.degSide + 1 then ((L.segmentTestPair s t d' : ℝ) : ℂ) *
          L.trueData x (CellDatum.sideGradient n s a ⟨d', h⟩) else 0) =
        ∑ d' ∈ Finset.range (L.degSide + 1),
          (((∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, t u * (L.segment s).test d' u) : ℝ) : ℂ) *
            radialStripMoment (faceLevel L e) (L.sideOther e) (L.segment s).lo (L.segment s).hi
              (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) ((L.segment s).test d') := by
      intro s hs
      obtain ⟨hr, hlev, hoth, _, _⟩ := hspec s hs
      apply Finset.sum_congr rfl
      intro d' hd'
      rw [dite_eq_left (Finset.mem_range.mp hd')]
      show _ * (if (L.segment s).radial then _ else _) = _
      rw [ite_eq_left hr]
      simp only [FaceSegment.moment, hr, ite_true, hlev, hoth]
      rfl
    rw [Finset.sum_congr rfl hterm]
    rw [radial_segments_sum (L.sideSegments e) L.segment (faceLevel L e) (L.sideOther e) L.box.z₁ L.box.z₂
      L.degSide hlead horth (fun s hs => ⟨(hspec s hs).2.2.2.1, (hspec s hs).2.2.2.2⟩)
      (fun u h1 h2 => hcov u (by rw [ite_eq_left he2]; exact ⟨h1, h2⟩)) hdisj _ _ (hIr he2).2 t ht]
    unfold CellLayout.sideGradientValue radialFaceMoment CellLayout.sideRadialIndex faceLevel
      CellLayout.sideOther
    rw [ite_eq_left he2, ite_eq_left he2]
    by_cases h0 : e.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (by decide)]
      congr 1
      rw [faceLevel, ite_eq_left h0]
      ring
    · have h1 : e.val = 1 := by omega
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, ite_eq_left rfl]
      congr 1
      rw [faceLevel, ite_eq_right h0, ite_eq_left h1]
      ring
  · have he2' : 2 ≤ e.val := by omega
    have hspec : ∀ s ∈ L.sideSegments e, (L.segment s).radial = false ∧ (L.segment s).level = faceLevel L e ∧
        (L.segment s).other = L.sideOther e ∧ L.box.r₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ L.box.r₂ := by
      intro s hs
      obtain ⟨h1, h2⟩ := hL.sideSegments_spec e s hs
      have hr : (L.segment s).radial = false := by
        by_contra h
        exact he2 (h1.mp (by simpa using h))
      have hlev : (L.segment s).level = faceLevel L e := by
        rw [h2]
        unfold faceLevel
        rfl
      refine ⟨hr, hlev, ?_, ?_⟩
      · rw [((hL.segment_other_in_box s).2 (by simp [hr])), hlev]
        unfold CellLayout.sideOther
        rw [ite_eq_right he2]
      · rcases hL.segment_on_side s with h3 | h3
        · exact absurd h3.1 (by simp [hr])
        · exact ⟨h3.2.2.1, h3.2.2.2⟩
    have hterm : ∀ s ∈ L.sideSegments e, ∑ d' ∈ Finset.range (L.degSide + 1),
        (if h : d' < L.degSide + 1 then ((L.segmentTestPair s t d' : ℝ) : ℂ) *
          L.trueData x (CellDatum.sideGradient n s a ⟨d', h⟩) else 0) =
        ∑ d' ∈ Finset.range (L.degSide + 1),
          (((∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, t u * (L.segment s).test d' u) : ℝ) : ℂ) *
            heightStripMoment (faceLevel L e) (L.sideOther e) (L.segment s).lo (L.segment s).hi (fun r => r)
              (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 2) ((L.segment s).test d') := by
      intro s hs
      obtain ⟨hr, hlev, hoth, _, _⟩ := hspec s hs
      apply Finset.sum_congr rfl
      intro d' hd'
      rw [dite_eq_left (Finset.mem_range.mp hd')]
      show _ * (if (L.segment s).radial then _ else _) = _
      rw [hr, ite_eq_right (by simp)]
      simp only [FaceSegment.moment, hr, hlev, hoth]
      rfl
    rw [Finset.sum_congr rfl hterm]
    rw [height_segments_sum (L.sideSegments e) L.segment (faceLevel L e) (L.sideOther e) L.box.r₁ L.box.r₂
      L.degSide hlead horth (fun s hs => ⟨(hspec s hs).2.2.2.1, (hspec s hs).2.2.2.2⟩)
      (fun u h1 h2 => hcov u (by rw [ite_eq_right he2]; exact ⟨h1, h2⟩)) hdisj (fun r => r) _ _ (hIh he2').2 t ht]
    unfold CellLayout.sideGradientValue heightFaceMoment CellLayout.sideHeightIndex faceLevel
      CellLayout.sideOther
    rw [ite_eq_right he2, ite_eq_right he2]
    have h0 : e.val ≠ 0 := by omega
    have h1 : e.val ≠ 1 := by omega
    rw [ite_eq_right h0, ite_eq_right h1]
    by_cases h2 : e.val = 2
    · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (by decide)]
      congr 1
      rw [faceLevel, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left rfl]
      congr 1
      rw [faceLevel, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
      ring

theorem sideVelocityEval_of (hI : SideStripIntegrableStatement) : SideVelocityEvalStatement := by
  intro k N c K S B L hL x hx n e a t he ht
  have hb := hL.box_eq
  subst hb
  unfold CellLayout.sideVelocityRow
  rw [row_sum x (L.sideSegments e) (L.degSide + 2) (fun s d => ((L.segmentTestPair s t d : ℝ) : ℂ))
    (fun s d => CellDatum.sideVelocity n s a d)]
  have hlead : ∀ s ∈ L.sideSegments e, ∀ d, (L.segment s).testCoef d d ≠ 0 :=
    fun s _ d => (hL.segment_valid s).test_leading d
  have horth : ∀ s ∈ L.sideSegments e, ∀ d d', d ≤ L.degSide + 1 → d' ≤ L.degSide + 1 →
      ∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, (L.segment s).test d u * (L.segment s).test d' u =
        if d = d' then 1 else 0 :=
    fun s _ d d' h1 h2 => hL.segment_orthonormal s d d' (by omega) (by omega)
  have hdisj := hL.sideSegments_disjoint e
  have hcov := hL.sideSegments_cover e he
  obtain ⟨hIr, hIh⟩ := hI c L.box S B L hL x hx n e a he
  by_cases he2 : e.val < 2
  · have hspec : ∀ s ∈ L.sideSegments e, (L.segment s).radial = true ∧ (L.segment s).level = faceLevel L e ∧
        (L.segment s).other = L.sideOther e ∧ L.box.z₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ L.box.z₂ := by
      intro s hs
      obtain ⟨h1, h2⟩ := hL.sideSegments_spec e s hs
      have hr : (L.segment s).radial = true := h1.mpr he2
      have hlev : (L.segment s).level = faceLevel L e := by
        rw [h2]
        unfold faceLevel
        rfl
      refine ⟨hr, hlev, ?_, ?_⟩
      · rw [((hL.segment_other_in_box s).1 hr), hlev]
        unfold CellLayout.sideOther
        rw [ite_eq_left he2]
      · rcases hL.segment_on_side s with h3 | h3
        · exact ⟨h3.2.2.1, h3.2.2.2.1⟩
        · exact absurd hr h3.1
    have hterm : ∀ s ∈ L.sideSegments e, ∑ d' ∈ Finset.range (L.degSide + 1 + 1),
        (if h : d' < L.degSide + 2 then ((L.segmentTestPair s t d' : ℝ) : ℂ) *
          L.trueData x (CellDatum.sideVelocity n s a ⟨d', h⟩) else 0) =
        ∑ d' ∈ Finset.range (L.degSide + 1 + 1),
          (((∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, t u * (L.segment s).test d' u) : ℝ) : ℂ) *
            radialStripMoment (faceLevel L e) (L.sideOther e) (L.segment s).lo (L.segment s).hi
              (L.velMode n x a) (L.gradModeOf n x a 0) ((L.segment s).test d') := by
      intro s hs
      obtain ⟨hr, hlev, hoth, _, _⟩ := hspec s hs
      apply Finset.sum_congr rfl
      intro d' hd'
      rw [dite_eq_left (Finset.mem_range.mp hd')]
      show _ * (if (L.segment s).radial then _ else _) = _
      rw [ite_eq_left hr]
      simp only [hlev, hoth]
      rfl
    rw [Finset.sum_congr rfl hterm]
    rw [radial_segments_sum (L.sideSegments e) L.segment (faceLevel L e) (L.sideOther e) L.box.z₁ L.box.z₂
      (L.degSide + 1) hlead horth (fun s hs => ⟨(hspec s hs).2.2.2.1, (hspec s hs).2.2.2.2⟩)
      (fun u h1 h2 => hcov u (by rw [ite_eq_left he2]; exact ⟨h1, h2⟩)) hdisj _ _ (hIr he2).1 t ht]
    unfold CellLayout.sideVelocityValue radialFaceMoment CellLayout.sideRadialIndex faceLevel
      CellLayout.sideOther
    rw [ite_eq_left he2, ite_eq_left he2]
    by_cases h0 : e.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (by decide)]
      congr 1
      rw [faceLevel, ite_eq_left h0]
      ring
    · have h1 : e.val = 1 := by omega
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, ite_eq_left rfl]
      congr 1
      rw [faceLevel, ite_eq_right h0, ite_eq_left h1]
      ring
  · have he2' : 2 ≤ e.val := by omega
    have hspec : ∀ s ∈ L.sideSegments e, (L.segment s).radial = false ∧ (L.segment s).level = faceLevel L e ∧
        (L.segment s).other = L.sideOther e ∧ L.box.r₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ L.box.r₂ := by
      intro s hs
      obtain ⟨h1, h2⟩ := hL.sideSegments_spec e s hs
      have hr : (L.segment s).radial = false := by
        by_contra h
        exact he2 (h1.mp (by simpa using h))
      have hlev : (L.segment s).level = faceLevel L e := by
        rw [h2]
        unfold faceLevel
        rfl
      refine ⟨hr, hlev, ?_, ?_⟩
      · rw [((hL.segment_other_in_box s).2 (by simp [hr])), hlev]
        unfold CellLayout.sideOther
        rw [ite_eq_right he2]
      · rcases hL.segment_on_side s with h3 | h3
        · exact absurd h3.1 (by simp [hr])
        · exact ⟨h3.2.2.1, h3.2.2.2⟩
    have hterm : ∀ s ∈ L.sideSegments e, ∑ d' ∈ Finset.range (L.degSide + 1 + 1),
        (if h : d' < L.degSide + 2 then ((L.segmentTestPair s t d' : ℝ) : ℂ) *
          L.trueData x (CellDatum.sideVelocity n s a ⟨d', h⟩) else 0) =
        ∑ d' ∈ Finset.range (L.degSide + 1 + 1),
          (((∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, t u * (L.segment s).test d' u) : ℝ) : ℂ) *
            heightStripMoment (faceLevel L e) (L.sideOther e) (L.segment s).lo (L.segment s).hi (fun _ => 1)
              (L.velMode n x a) (L.gradModeOf n x a 2) ((L.segment s).test d') := by
      intro s hs
      obtain ⟨hr, hlev, hoth, _, _⟩ := hspec s hs
      apply Finset.sum_congr rfl
      intro d' hd'
      rw [dite_eq_left (Finset.mem_range.mp hd')]
      show _ * (if (L.segment s).radial then _ else _) = _
      rw [hr, ite_eq_right (by simp)]
      simp only [hlev, hoth, Bool.false_eq_true, ite_false]
      rfl
    rw [Finset.sum_congr rfl hterm]
    rw [height_segments_sum (L.sideSegments e) L.segment (faceLevel L e) (L.sideOther e) L.box.r₁ L.box.r₂
      (L.degSide + 1) hlead horth (fun s hs => ⟨(hspec s hs).2.2.2.1, (hspec s hs).2.2.2.2⟩)
      (fun u h1 h2 => hcov u (by rw [ite_eq_right he2]; exact ⟨h1, h2⟩)) hdisj (fun _ => 1) _ _ (hIh he2').1 t ht]
    unfold CellLayout.sideVelocityValue CellLayout.sideHeightIndex faceLevel CellLayout.sideOther
    rw [ite_eq_right he2, ite_eq_right he2]
    have h0 : e.val ≠ 0 := by omega
    have h1 : e.val ≠ 1 := by omega
    rw [ite_eq_right h0, ite_eq_right h1]
    by_cases h2 : e.val = 2
    · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (by decide)]
      congr 1
      rw [faceLevel, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left rfl]
      congr 1
      rw [faceLevel, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
      ring

end CellFormula

end CellCert

end Breakdown
