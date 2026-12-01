/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.FracCell.SegmentExpand

/-!
# Side moments of the velocity and gradient modes are combinations of the segment data

The cell data hold moments of the velocity mode and of the normal gradient mode on the segments of a
side, and a moment over the whole side against a polynomial of low degree is a combination of them.
`Breakdown.CertCell.LocalField.localSideVelocityEval_of` and
`Breakdown.CertCell.LocalField.localSideGradientEval_of` prove this for local fields, given
`LocalSideStripIntegrableStatement`. The rows `sideVelocityRow` and `sideGradientRow` applied to
`L.trueData x` give `sideVelocityValue` and `sideGradientValue`, for degree at most `degSide + 1`
and `degSide` respectively, on every side except one on the axis.
`NavierStokes.Unforced.CertCell.LocalStrainFace` uses both theorems.

## Motivation

The cell data record, for each segment of a side of a cell, the moments of the velocity
mode and of the normal gradient mode against finitely many test polynomials on the segment.
The cell analysis works with moments over a whole side against an arbitrary polynomial.
The module shows that such a side moment is a fixed combination of the segment data, for
local fields: the propositions `LocalSideVelocityEvalStatement` and
`LocalSideGradientEvalStatement`. It serves the cell calculus of the cell layer (question
`unforced`).

## The idea

The segments of a side are disjoint and cover it, so the strip integral over the side is
the sum of the strip integrals over the segments. On each segment the test polynomials are
orthonormal with nonzero leading coefficients, so a polynomial of the allowed degree is
the sum of its pairings with the tests times the tests. Hence the side moment against `t`
is the sum over the segments and the degrees of the pairing of `t` with the test times the
segment moment, which is a datum. The row `sideVelocityRow` or `sideGradientRow` has
exactly these pairings as entries.

## Main results

* **all** `Breakdown.CertCell.LocalField.localSideGradientEval_of`: given
  `LocalSideStripIntegrableStatement`, the proposition `LocalSideGradientEvalStatement`: for
  a cell layout, a locally admissible field `x`, a mode `n` of the layout, a side `e` (not
  the side on the axis), a component `a` and a polynomial `t` of degree at most `degSide`,
  `∑_d L.sideGradientRow n e a t d * L.trueData x d = L.sideGradientValue n x e a t`.
* **all** `Breakdown.CertCell.LocalField.localSideVelocityEval_of`: given the same
  hypothesis, the proposition `LocalSideVelocityEvalStatement`: for a polynomial `f` of
  degree at most `degSide + 1`,
  `∑_d L.sideVelocityRow n e a f d * L.trueData x d = L.sideVelocityValue n x e a f`.

There is one private lemma, on a row that is a sum of unit vectors applied to the data.

## Relations

The module uses the expansion on segments of `NavierStokes.Unforced.FracCell.SegmentExpand`.
The statements are defined in `NavierStokes.Unforced.CertCell.LocalFieldDefs2`; the side
values in `NavierStokes.Unforced.FracCell.StrainFaceDefs`. Both theorems are used in
`NavierStokes.Unforced.CertCell.LocalStrainFace`.

## What stays open

The strip integrability is a hypothesis; `NavierStokes.Unforced.CertCell.LocalFaceStrip`
proves it.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula

/-- If `LocalSideStripIntegrableStatement`, then the side gradient rows of a cell layout, applied to
the true data, give the side gradient values. That is, `LocalSideGradientEvalStatement` holds: `∑ d,
L.sideGradientRow n e a t d * L.trueData x d = L.sideGradientValue n x e a t` for a cell layout `L`,
a locally admissible `x`, a mode `n : L.modes`, a side `e`, a component `a` and `t` with
`IsPolyFn L.degSide t`. The side `e.val = 0` is allowed only if `K.r₁ ≠ 0`. -/
theorem localSideGradientEval_of (hI : LocalSideStripIntegrableStatement) : LocalSideGradientEvalStatement := by
  intro k N c K S B L hL x hx n e a t he ht
  have hb := hL.box_eq
  subst hb
  unfold CellLayout.sideGradientRow
  rw [CellCert.CellFormula.row_sum x (L.sideSegments e) (L.degSide + 1) (fun s d => ((L.segmentTestPair s t d : ℝ) : ℂ))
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

/-- If `LocalSideStripIntegrableStatement`, then the side velocity rows of a cell layout, applied to
the true data, give the side velocity values. That is, `LocalSideVelocityEvalStatement` holds: `∑ d,
L.sideVelocityRow n e a f d * L.trueData x d = L.sideVelocityValue n x e a f` for a cell layout `L`,
a locally admissible `x`, a mode `n : L.modes`, a side `e`, a component `a` and `f` with
`IsPolyFn (L.degSide + 1) f`. The side `e.val = 0` is allowed only if `K.r₁ ≠ 0`. -/
theorem localSideVelocityEval_of (hI : LocalSideStripIntegrableStatement) : LocalSideVelocityEvalStatement := by
  intro k N c K S B L hL x hx n e a t he ht
  have hb := hL.box_eq
  subst hb
  unfold CellLayout.sideVelocityRow
  rw [CellCert.CellFormula.row_sum x (L.sideSegments e) (L.degSide + 2) (fun s d => ((L.segmentTestPair s t d : ℝ) : ℂ))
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

end LocalField

end CertCell

end Breakdown
