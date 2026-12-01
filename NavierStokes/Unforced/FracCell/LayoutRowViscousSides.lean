/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.LayoutRowValueParts
public import NavierStokes.Unforced.FracCell.AngularFrame
public import NavierStokes.Unforced.FracCell.CircleWeak
public import NavierStokes.Unforced.FracCell.LayoutRowValuePressure
public import NavierStokes.Unforced.FracCell.LayoutRowPressureBoundaryParts
public import NavierStokes.Unforced.FracCell.SegmentModesGradient
public import NavierStokes.Unforced.FracCell.SegmentModesHeight
import PDE.Analysis.MeasureTheory.Integral
import PDE.Analysis.MeasureTheory.IntervalIntegral
import PDE.Analysis.Order.MinMax

/-!
# The viscous part of a row value: integration by parts on a cell, with side terms

## Motivation

The value of a row functional on a cell is computed from finitely many data of the field
(`LayoutRowValueStatement`). One part of it pairs the viscous term of the linearized operator
with the row field. This module rewrites that part, for each angular mode, as a volume integral
of gradients plus moments of the gradient on the face segments of the cell. It serves the
analogue with fractional dissipation (question `unforced`), in the cell calculus.

## The idea

Fix a cell box `K` in the half plane `(r, z)`, an admissible field `(v, G, H)`, a row field of
the cell and an angular mode `n`. Write `V` for the mode of the row field and `ν` for
`c.splitVisc`. In the cylindrical frame the angular terms of
`r (tr H)_n · conj V + r G_n : conj ∇V` cancel up to first order terms. What remains is, at
almost every point of the rectangle, the sum of a derivative in `r` and a derivative in `z`:
`∂_r(G_n[i,0] r conj V_i) + ∂_z(G_n[i,2] r conj V_i)`. The row field is Lipschitz on the upper
half of the solid cell, so the fundamental theorem of calculus on slices turns the integral
over the rectangle into terms on the sides. The gradient mode has no pointwise trace there; its
trace against a test polynomial is the strip moment `FaceSegment.moment`. By hypothesis the row
mode on each face segment is a combination of the test polynomials of the segment, so each side
term is a finite sum of segment moments, with the segment traces of the row mode as
coefficients.

## Main results

* **all** `Breakdown.FracInternal.LayoutRowViscousSides.mode_parts_identity`: let `1 < α < 5/4`,
  let the cell satisfy `IsCellData`, `IsRowShape` and `IsPressureLayout`, let `x` be admissible,
  and let `a` be a row of the cell whose modes are combinations of the first `degSide + 1` test
  polynomials on every face segment. Then for every `n` the two volume integrands are
  integrable on the rectangle, and
  `-ν ∫ r ⟨(tr H)_n, V⟩ = ν ∫ r G_n : conj ∇V + Σ gradSideRowCoef · (segment moment)`, where
  the moments are those of `G_n[a', 0]` on radial segments and of `G_n[a', 2]` on the others.
* **all** `Breakdown.FracInternal.LayoutRowViscousSides.pointwise_split`: the identity at almost
  every point of the rectangle between the two volume integrands and the radial and axial
  terms in divergence form.
* **all** `Breakdown.FracInternal.LayoutRowViscousSides.radial_side_sum`,
  `Breakdown.FracInternal.LayoutRowViscousSides.height_side_sum`: for a weak pair `(F, dF)` in
  `r` (in `z`) and a continuous `G` that on the face segments at the level `v` is a combination
  of their test polynomials, the integral over the rectangle of the strip integrand of
  `(F, dF)` times the values of `G` on that face is a signed sum of the moments of `F` on
  these segments.
* **all** `Breakdown.FracInternal.LayoutRowViscousSides.trace_coef`: if a component of a row mode
  equals a function `g` on the face segment `s`, its segment trace of order `d` is the integral
  of `g` times the test polynomial of order `d` over the segment.
* **all** `Breakdown.FracInternal.LayoutRowViscousSides.trace_of_zero`: the segment traces of a
  function that vanishes on the rectangle are zero.

There are 11 further public lemmas: the integrability of the volume integrands, the
derivatives of the row modes in `r`, in the angle and in `z`, and the splitting of the trace of
the second derivative. The private lemmas are steps of these proofs.

## Relations

The coefficients `Breakdown.CellCert.CellFormula.gradSideRowCoef` and the traces
`Breakdown.CellCert.CellFormula.segmentTrace` are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. The proofs use
`Breakdown.CellCert.CellFormula.MeshDataAffineModes.secondOrder_modes_integrable` and the modules
`NavierStokes.Unforced.FracCell.AngularFrame`, `NavierStokes.Unforced.FracCell.SegmentModesGradient`
and `NavierStokes.Unforced.FracCell.SegmentModesHeight`.
That each component of a mode of a row field is Lipschitz on the rectangle is
`Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_row_slope`.
`NavierStokes.Unforced.FracCell.LayoutRowValueVolume` uses `mode_parts_identity` and
`trace_of_zero`; `NavierStokes.Unforced.FracCell.LayoutRowNormalFace` uses the side sums and the
trace lemmas. Both serve `Breakdown.CellCert.CellFormula.LayoutRowValueStatement`.

The module uses the shared lemmas `Breakdown.CellCert.CellFormula.coef_of_trace` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`.

## What stays open

The identity is for a cell that satisfies `IsCellData`, `IsRowShape` and `IsPressureLayout`,
and it assumes that the row modes are polynomials on the face segments. These are hypotheses;
a cell system supplies them.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Breakdown.FracInternal.LayoutRowViscousSides

open CellCert CellCert.CellFormula CellCert.CellAnalysis CellCert.CellAnalysis.CellScalars SteadyCert
  CellCert.Assembly LayoutRowPressureSideCore LayoutRowPressureBoundaryParts

private theorem seg_side_of {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {L : CellLayout} (hK : IsCellBox K) (hL : IsCellLayout c K S B L) (e : Fin 4) (s : Fin L.segCount)
    (hrad : ((L.segment s).radial ↔ e.val < 2))
    (hlev : (L.segment s).level = (if e.val = 0 then K.r₁ else if e.val = 1 then K.r₂ else if e.val = 2 then K.z₁ else K.z₂)) :
    s ∈ L.sideSegments e := by
  have hr := hK.r_order
  have hz := hK.z_order
  obtain ⟨e', he'⟩ := hL.segments_on_sides s
  obtain ⟨h1, h2⟩ := hL.sideSegments_spec e' s he'
  have hee : e' = e := by
    fin_cases e <;> fin_cases e' <;> simp_all
  rw [← hee]; exact he'

private theorem seg_cover_gen {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {L : CellLayout} (hK : IsCellBox K) (hL : IsCellLayout c K S B L) (e : Fin 4) (hnz : e.val = 0 → K.r₁ ≠ 0)
    (b : Bool) (hb : (b = true ↔ e.val < 2)) {v lo hi : ℝ}
    (hv : v = (if e.val = 0 then K.r₁ else if e.val = 1 then K.r₂ else if e.val = 2 then K.z₁ else K.z₂))
    (hlohi : (if e.val < 2 then K.z₁ else K.r₁) = lo ∧ (if e.val < 2 then K.z₂ else K.r₂) = hi)
    (hin0 : ∀ s, (L.segment s).radial = b → lo ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ hi) :
    (∀ u ∈ Icc lo hi, ∃ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = b ∧ (L.segment s).level = v),
        (L.segment s).lo ≤ u ∧ u ≤ (L.segment s).hi) ∧
    (∀ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = b ∧ (L.segment s).level = v),
        lo ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ hi) ∧
    (∀ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = b ∧ (L.segment s).level = v),
      ∀ s' ∈ Finset.univ.filter (fun s => (L.segment s).radial = b ∧ (L.segment s).level = v), s ≠ s' →
        (L.segment s).hi ≤ (L.segment s').lo ∨ (L.segment s').hi ≤ (L.segment s).lo) := by
  have hmem : ∀ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = b ∧ (L.segment s).level = v),
      s ∈ L.sideSegments e := by
    intro s hs
    obtain ⟨_, hr, hl⟩ := Finset.mem_filter.1 hs
    refine seg_side_of hK hL e s ?_ (hl.trans hv)
    rw [hr]; exact hb
  refine ⟨fun u hu => ?_, fun s hs => hin0 s (Finset.mem_filter.1 hs).2.1, fun s hs s' hs' hne =>
    hL.sideSegments_disjoint e s (hmem s hs) s' (hmem s' hs') hne⟩
  have hu' : (if e.val < 2 then K.z₁ ≤ u ∧ u ≤ K.z₂ else K.r₁ ≤ u ∧ u ≤ K.r₂) := by
    obtain ⟨h1, h2⟩ := hlohi
    split_ifs at h1 h2 ⊢ <;> subst h1 h2 <;> exact hu
  obtain ⟨s, hs, h3, h4⟩ := hL.sideSegments_cover e hnz u hu'
  obtain ⟨hsr, hsl⟩ := hL.sideSegments_spec e s hs
  refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hsl.trans hv.symm⟩, h3, h4⟩
  cases hbb : b
  · cases hx : (L.segment s).radial
    · rfl
    · exact absurd (hb.2 (hsr.1 hx)) (by simp [hbb])
  · exact hb.1 hbb |> hsr.2

private theorem seg_radial_cover {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {L : CellLayout} (hK : IsCellBox K) (hL : IsCellLayout c K S B L) {v : ℝ} (hv : v = K.r₂ ∨ (v = K.r₁ ∧ K.r₁ ≠ 0)) :
    (∀ u ∈ Icc K.z₁ K.z₂, ∃ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = true ∧ (L.segment s).level = v),
        (L.segment s).lo ≤ u ∧ u ≤ (L.segment s).hi) ∧
    (∀ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = true ∧ (L.segment s).level = v),
        K.z₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ K.z₂) ∧
    (∀ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = true ∧ (L.segment s).level = v),
      ∀ s' ∈ Finset.univ.filter (fun s => (L.segment s).radial = true ∧ (L.segment s).level = v), s ≠ s' →
        (L.segment s).hi ≤ (L.segment s').lo ∨ (L.segment s').hi ≤ (L.segment s).lo) := by
  have hin0 : ∀ s, (L.segment s).radial = true → K.z₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ K.z₂ := by
    intro s hs
    rcases hL.segment_on_side s with ⟨_, _, h1, h2, _⟩ | ⟨h, _⟩
    · exact ⟨h1, h2⟩
    · exact absurd hs h
  rcases hv with h | ⟨h, h0⟩
  · exact seg_cover_gen hK hL 1 (fun h => absurd h (by decide)) true (by simp) (by simp [h]) (by simp) hin0
  · exact seg_cover_gen hK hL 0 (fun _ => h0) true (by simp) (by simp [h]) (by simp) hin0

private theorem seg_height_cover {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {L : CellLayout} (hK : IsCellBox K) (hL : IsCellLayout c K S B L) {v : ℝ} (hv : v = K.z₁ ∨ v = K.z₂) :
    (∀ u ∈ Icc K.r₁ K.r₂, ∃ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = false ∧ (L.segment s).level = v),
        (L.segment s).lo ≤ u ∧ u ≤ (L.segment s).hi) ∧
    (∀ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = false ∧ (L.segment s).level = v),
        K.r₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ K.r₂) ∧
    (∀ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = false ∧ (L.segment s).level = v),
      ∀ s' ∈ Finset.univ.filter (fun s => (L.segment s).radial = false ∧ (L.segment s).level = v), s ≠ s' →
        (L.segment s).hi ≤ (L.segment s').lo ∨ (L.segment s').hi ≤ (L.segment s).lo) := by
  have hin0 : ∀ s, (L.segment s).radial = false → K.r₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ K.r₂ := by
    intro s hs
    rcases hL.segment_on_side s with ⟨h, _⟩ | ⟨_, _, h1, h2⟩
    · rw [hs] at h; exact absurd h (by decide)
    · exact ⟨h1, h2⟩
  rcases hv with h | h
  · exact seg_cover_gen hK hL 2 (fun h => absurd h (by decide)) false (by simp) (by simp [h]) (by simp) hin0
  · exact seg_cover_gen hK hL 3 (fun h => absurd h (by decide)) false (by simp) (by simp [h]) (by simp) hin0

theorem radial_side_sum {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {L : CellLayout} (hK : IsCellBox K) (hL : IsPressureLayout c K S B L) {F dF dFz : ℝ × ℝ → ℂ}
    (hW : IsRadialWeakPair F dF) {G : ℝ × ℝ → ℂ} (hGc : ContinuousOn G K.rect)
    (cf : Fin L.segCount → Fin (L.degSide + 1) → ℂ) {v o : ℝ} (hv : v = K.r₂ ∨ (v = K.r₁ ∧ K.r₁ ≠ 0))
    (ho : o = K.r₁ + K.r₂ - v)
    (hGv : ∀ s, (L.segment s).radial = true → (L.segment s).level = v → ∀ z ∈ Icc K.z₁ K.z₂,
      G (v, z) = (v : ℂ) * ∑ d : Fin (L.degSide + 1), (starRingEnd ℂ) (cf s d) * ((L.segment s).test d z : ℂ)) :
    ∫ p in K.rect, ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (v - o) : ℝ) : ℂ) * dF p) * G (v, p.2) =
      ∑ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = true ∧ (L.segment s).level = v),
        ∑ d : Fin (L.degSide + 1), edgeSign (L.segment s).level (L.segment s).other *
          ((L.segment s).level : ℂ) * (starRingEnd ℂ) (cf s d) * (L.segment s).moment true F dF dFz d := by
  have hr := hK.r_order
  have hvo : v ≠ o ∧ min v o = K.r₁ ∧ max v o = K.r₂ := by
    rw [ho]
    rcases hv with h | ⟨h, _⟩ <;> rw [h] <;> refine ⟨?_, ?_, ?_⟩ <;> simp [min_def, max_def] <;> intros <;> linarith
  have hvmem : v ∈ Icc K.r₁ K.r₂ := by
    rcases hv with h | ⟨h, _⟩ <;> rw [h] <;> constructor <;> linarith
  set Z := |K.z₁| + |K.z₂| with hZ
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  have hF : IntegrableOn F K.rect :=
    (hW.1 K.r₂ Z).1.mono_set (prod_mono (Icc_subset_Icc_left hr.1) (Icc_subset_Icc_neg_abs_add_abs _ _))
  have hdFt : IntegrableOn (fun p : ℝ × ℝ => (((p.1 - o) / (v - o) : ℝ) : ℂ) * dF p) K.rect := by
    rcases hr.1.lt_or_eq with h0 | h0
    · have hd : IntegrableOn dF K.rect := (hW.2.1 K.r₁ K.r₂ Z h0).mono_set (prod_mono subset_rfl (Icc_subset_Icc_neg_abs_add_abs _ _))
      exact IntegrableOn.continuousOn_mul (by fun_prop) hd hcomp
    · have ho0 : o = 0 := by
        rcases hv with h | ⟨_, h⟩
        · rw [ho, h, ← h0]; ring
        · exact absurd h0.symm h
      have hrd : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * dF p) K.rect :=
        (hW.1 K.r₂ Z).2.mono_set (prod_mono (Icc_subset_Icc_left hr.1) (Icc_subset_Icc_neg_abs_add_abs _ _))
      refine IntegrableOn.congr_fun (hrd.const_mul (((1 / (v - o) : ℝ)) : ℂ)) (fun p _ => ?_) hmeas
      simp only [ho0, sub_zero]; push_cast; ring
  have hWint : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (v - o) : ℝ) : ℂ) * dF p))
      K.rect := (hF.const_mul _).add hdFt
  have hGvc : ContinuousOn (fun p : ℝ × ℝ => G (v, p.2)) K.rect :=
    hGc.comp (continuous_const.prodMk continuous_snd).continuousOn (fun p hp => ⟨hvmem, hp.2⟩)
  have hfull := hWint.mul_continuousOn hGvc hcomp
  obtain ⟨hcov, hin, hdis⟩ := seg_radial_cover hK hL.layout hv
  have hrect : K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂ := rfl
  rw [hrect] at hfull hWint ⊢
  rw [setIntegral_prod_Icc_eq_sum_of_partition _ (fun s => (L.segment s).lo) (fun s => (L.segment s).hi) hcov hin hdis
    measurableSet_Icc hfull]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  obtain ⟨_, hrad, hlev⟩ := Finset.mem_filter.1 hs
  have hoth : (L.segment s).other = o := by
    rw [(hL.layout.segment_other_in_box s).1 hrad, hlev, ho]
  have hsub : Icc K.r₁ K.r₂ ×ˢ Icc (L.segment s).lo (L.segment s).hi ⊆ Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂ :=
    prod_mono subset_rfl (Icc_subset_Icc (hin s hs).1 (hin s hs).2)
  have hsm : MeasurableSet (Icc K.r₁ K.r₂ ×ˢ Icc (L.segment s).lo (L.segment s).hi) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hint_d : ∀ d : Fin (L.degSide + 1), IntegrableOn (fun p : ℝ × ℝ =>
      ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (v - o) : ℝ) : ℂ) * dF p) *
        (((L.segment s).test d p.2 : ℝ) : ℂ)) (Icc K.r₁ K.r₂ ×ˢ Icc (L.segment s).lo (L.segment s).hi) :=
    fun d => (hWint.mono_set hsub).mul_continuousOn
      (Complex.continuous_ofReal.comp ((CellCert.CellFormula.test_continuous _ d).comp continuous_snd)).continuousOn
      (isCompact_Icc.prod isCompact_Icc)
  have hmom : ∀ d : Fin (L.degSide + 1), (L.segment s).moment true F dF dFz d = edgeSign v o *
      ∫ p in Icc K.r₁ K.r₂ ×ˢ Icc (L.segment s).lo (L.segment s).hi,
        ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (v - o) : ℝ) : ℂ) * dF p) *
          (((L.segment s).test d p.2 : ℝ) : ℂ) := by
    intro d
    simp only [FaceSegment.moment, hrad, ↓reduceIte, radialStripMoment, hlev, hoth, hvo.2.1, hvo.2.2]
  rw [setIntegral_congr_fun hsm (g := fun p => ∑ d : Fin (L.degSide + 1), ((v : ℂ) * (starRingEnd ℂ) (cf s d)) *
      (((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (v - o) : ℝ) : ℂ) * dF p) *
        (((L.segment s).test d p.2 : ℝ) : ℂ))) (fun p hp => ?_)]
  · rw [integral_finsetSum _ (fun d _ => (hint_d d).const_mul _)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [integral_const_mul, hmom d, hlev, hoth]
    linear_combination (-(v : ℂ) * (starRingEnd ℂ) (cf s d) *
      ∫ p in Icc K.r₁ K.r₂ ×ˢ Icc (L.segment s).lo (L.segment s).hi,
        ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (v - o) : ℝ) : ℂ) * dF p) *
          (((L.segment s).test d p.2 : ℝ) : ℂ)) * Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_edge_sq v o
  · simp only
    rw [hGv s hrad hlev p.2 (Icc_subset_Icc (hin s hs).1 (hin s hs).2 hp.2), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring

theorem height_side_sum {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {L : CellLayout} (hK : IsCellBox K) (hL : IsPressureLayout c K S B L) {F dF dFr : ℝ × ℝ → ℂ}
    (hW : IsHeightWeakPair (fun r => r) F dF) {G : ℝ × ℝ → ℂ} (hGc : ContinuousOn G K.rect)
    (cf : Fin L.segCount → Fin (L.degSide + 1) → ℂ) {v o : ℝ} (hv : v = K.z₁ ∨ v = K.z₂)
    (ho : o = K.z₁ + K.z₂ - v)
    (hGv : ∀ s, (L.segment s).radial = false → (L.segment s).level = v → ∀ r ∈ Icc K.r₁ K.r₂,
      G (r, v) = ∑ d : Fin (L.degSide + 1), (starRingEnd ℂ) (cf s d) * ((L.segment s).test d r : ℂ)) :
    ∫ p in K.rect, ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (v - o) : ℝ) : ℂ) * dF p) * ((p.1 : ℂ) * G (p.1, v)) =
      ∑ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = false ∧ (L.segment s).level = v),
        ∑ d : Fin (L.degSide + 1), edgeSign (L.segment s).level (L.segment s).other *
          (starRingEnd ℂ) (cf s d) * (L.segment s).moment true F dFr dF d := by
  have hr := hK.r_order
  have hz := hK.z_order
  have hvo : v ≠ o ∧ min v o = K.z₁ ∧ max v o = K.z₂ := by
    rw [ho]
    rcases hv with h | h <;> rw [h] <;> refine ⟨?_, ?_, ?_⟩ <;> simp [min_def, max_def] <;> intros <;> linarith
  have hvmem : v ∈ Icc K.z₁ K.z₂ := by
    rcases hv with h | h <;> rw [h] <;> constructor <;> linarith
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  have hbox : K.rect ⊆ Icc (-(|K.r₁| + |K.r₂|)) (|K.r₁| + |K.r₂|) ×ˢ Icc (-(|K.z₁| + |K.z₂|)) (|K.z₁| + |K.z₂|) :=
    prod_mono (Icc_subset_Icc_neg_abs_add_abs _ _) (Icc_subset_Icc_neg_abs_add_abs _ _)
  have hF : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * F p) K.rect := (hW.1 _ _).1.mono_set hbox
  have hdF : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * dF p) K.rect := (hW.1 _ _).2.mono_set hbox
  have hWint : ∀ g : ℝ × ℝ → ℂ, ContinuousOn g K.rect → ∀ T ⊆ K.rect, MeasurableSet T → IsCompact T →
      IntegrableOn (fun p : ℝ × ℝ => ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (v - o) : ℝ) : ℂ) * dF p) *
        ((p.1 : ℂ) * g p)) T := by
    intro g hg T hT hTm hTc
    have h1 : IntegrableOn (fun p : ℝ × ℝ => (((((1 / (v - o) : ℝ)) : ℂ) * ((p.1 : ℂ) * F p)) +
        (((p.2 - o) / (v - o) : ℝ) : ℂ) * ((p.1 : ℂ) * dF p)) * g p) T :=
      IntegrableOn.mul_continuousOn (((hF.mono_set hT).const_mul _).add (IntegrableOn.continuousOn_mul
        (show Continuous fun p : ℝ × ℝ => ((((p.2 - o) / (v - o) : ℝ)) : ℂ) by fun_prop).continuousOn (hdF.mono_set hT) hTc))
        (hg.mono hT) hTc
    exact h1.congr_fun (fun p _ => by ring) hTm
  have hGvc : ContinuousOn (fun p : ℝ × ℝ => G (p.1, v)) K.rect :=
    hGc.comp (continuous_fst.prodMk continuous_const).continuousOn (fun p hp => ⟨hp.1, hvmem⟩)
  have hfull := hWint _ hGvc K.rect subset_rfl hmeas hcomp
  obtain ⟨hcov, hin, hdis⟩ := seg_height_cover hK hL.layout hv
  have hrect : K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂ := rfl
  rw [hrect] at hfull ⊢
  rw [setIntegral_Icc_prod_eq_sum_of_partition _ (fun s => (L.segment s).lo) (fun s => (L.segment s).hi) hcov hin hdis
    measurableSet_Icc hfull]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  obtain ⟨_, hrad, hlev⟩ := Finset.mem_filter.1 hs
  have hnr : ¬ (L.segment s).radial := by simp [hrad]
  have hoth : (L.segment s).other = o := by
    rw [(hL.layout.segment_other_in_box s).2 hnr, hlev, ho]
  have hsub : Icc (L.segment s).lo (L.segment s).hi ×ˢ Icc K.z₁ K.z₂ ⊆ K.rect :=
    prod_mono (Icc_subset_Icc (hin s hs).1 (hin s hs).2) subset_rfl
  have hsm : MeasurableSet (Icc (L.segment s).lo (L.segment s).hi ×ˢ Icc K.z₁ K.z₂) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hsc : IsCompact (Icc (L.segment s).lo (L.segment s).hi ×ˢ Icc K.z₁ K.z₂) :=
    isCompact_Icc.prod isCompact_Icc
  have hint_d : ∀ d : Fin (L.degSide + 1), IntegrableOn (fun p : ℝ × ℝ =>
      ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (v - o) : ℝ) : ℂ) * dF p) *
        ((p.1 : ℂ) * (((L.segment s).test d p.1 : ℝ) : ℂ))) (Icc (L.segment s).lo (L.segment s).hi ×ˢ Icc K.z₁ K.z₂) :=
    fun d => hWint _ (Complex.continuous_ofReal.comp ((CellCert.CellFormula.test_continuous _ d).comp continuous_fst)).continuousOn _ hsub hsm hsc
  have hmom : ∀ d : Fin (L.degSide + 1), (L.segment s).moment true F dFr dF d = edgeSign v o *
      ∫ p in Icc (L.segment s).lo (L.segment s).hi ×ˢ Icc K.z₁ K.z₂,
        ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (v - o) : ℝ) : ℂ) * dF p) *
          ((p.1 : ℂ) * (((L.segment s).test d p.1 : ℝ) : ℂ)) := by
    intro d
    simp only [FaceSegment.moment, hrad, Bool.false_eq_true, ↓reduceIte, heightStripMoment, hlev, hoth, hvo.2.1,
      hvo.2.2, Complex.ofReal_mul]
  rw [setIntegral_congr_fun hsm (g := fun p => ∑ d : Fin (L.degSide + 1), (starRingEnd ℂ) (cf s d) *
      (((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (v - o) : ℝ) : ℂ) * dF p) *
        ((p.1 : ℂ) * (((L.segment s).test d p.1 : ℝ) : ℂ)))) (fun p hp => ?_)]
  · rw [integral_finsetSum _ (fun d _ => (hint_d d).const_mul _)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [integral_const_mul, hmom d, hlev, hoth]
    linear_combination (-(starRingEnd ℂ) (cf s d) *
      ∫ p in Icc (L.segment s).lo (L.segment s).hi ×ˢ Icc K.z₁ K.z₂,
        ((((1 / (v - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (v - o) : ℝ) : ℂ) * dF p) *
          ((p.1 : ℂ) * (((L.segment s).test d p.1 : ℝ) : ℂ))) * Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_edge_sq v o
  · simp only
    rw [hGv s hrad hlev p.1 (Icc_subset_Icc (hin s hs).1 (hin s hs).2 hp.1), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring

theorem grad_integrable {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (_hα1 : 1 < α) (_hα2 : α < 5 / 4) (_hc : IsFormData α c) (_hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (_hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ a' : Fin 3, ∑ b' : Fin 3, gradMode c.order n x.2.1 a' b' p * (starRingEnd ℂ) (rowModeGrad c a n p a' b')) K.rect := by
  have hs := hx.1
  obtain ⟨_, hG, _⟩ := MeshDataAffineModes.secondOrder_modes_integrable c.order x.1 x.2.1 x.2.2.1 hs n
    K.r₁ K.r₂ K.z₁ K.z₂
  choose P hPmem hP using fun (i b : Fin 3) => hR.row_low_gradient a ha n i b
  have hPc : ∀ i b, Continuous (P i b) := by
    intro i b
    obtain ⟨cc, hcc⟩ := hPmem i b
    rw [funext hcc]
    fun_prop
  have hwc : Continuous (fun p : ℝ × ℝ => ((K.lineWeight p.1 : ℝ) : ℂ)) := by
    unfold CellBox.lineWeight
    split_ifs <;> fun_prop
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  have hint : IntegrableOn (fun p : ℝ × ℝ => ∑ i : Fin 3, ∑ b : Fin 3,
      gradMode c.order n x.2.1 i b p * (starRingEnd ℂ) (((K.lineWeight p.1 : ℝ) : ℂ) * P i b p)) K.rect := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ => ?_
    exact (hG i b).mul_continuousOn ((Complex.continuous_conj.comp (hwc.mul (hPc i b))).continuousOn) hcomp
  have hset : (Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂ : Set (ℝ × ℝ)) =ᵐ[volume] K.rect := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hax : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    have h0 : volume ({0} ×ˢ univ : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with p hp
    exact fun e => hp ⟨e, mem_univ _⟩
  have hio : ∀ᵐ p ∂(volume.restrict K.rect), p ∈ Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂ := by
    rw [← Measure.restrict_congr_set hset]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  refine hint.congr_fun_ae ?_
  filter_upwards [hio, ae_restrict_of_ae hax] with p hp hp0
  have hw : K.lineWeight p.1 ≠ 0 := by
    unfold CellBox.lineWeight
    split_ifs
    · exact hp0
    · exact one_ne_zero
  have key : ∀ i b, (p.1 : ℂ) * rowModeGrad c a n p i b = ((K.lineWeight p.1 : ℝ) : ℂ) * P i b p := by
    intro i b
    rw [← hP i b p hp hp0]
    unfold rHat
    push_cast
    have hw' : ((K.lineWeight p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw
    field_simp
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← key i b, map_mul, Complex.conj_ofReal]
  ring

theorem volume_integrable {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (hα1 : 1 < α) (hα2 : α < 5 / 4) (hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * pairC (modeVec c.order n (fun y => secondTrace (x.2.2.1 y)) p.1 p.2) (rowModeVec c a n p)) K.rect ∧ IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ a' : Fin 3, ∑ b' : Fin 3, gradMode c.order n x.2.1 a' b' p * (starRingEnd ℂ) (rowModeGrad c a n p a' b')) K.rect := by
  refine ⟨?_, grad_integrable hα1 hα2 hc hD hR hL hx ha n⟩
  have hs := hx.1
  have hTf : volume K.solid < ⊤ := (hc.cellRegion_bounded.subset hD.solid_in_region).measure_lt_top
  have htc : Continuous (fun H : Space →L[ℝ] Space →L[ℝ] Space => secondTrace H) := by
    unfold secondTrace; fun_prop
  have hQ : AEStronglyMeasurable (fun y => secondTrace (x.2.2.1 y)) volume :=
    htc.comp_aestronglyMeasurable hs.measurable_second
  have hQi : IntegrableOn (fun y => ‖secondTrace (x.2.2.1 y)‖) K.solid := by
    have hg : IntegrableOn (fun y => (3 : ℝ) + ∑ i : Fin 3, ∑ j : Fin 3, ‖x.2.2.1 y (unitVector i) (unitVector j)‖ ^ 2)
        K.solid :=
      (integrableOn_const hTf.ne).add hs.second_two.integrableOn
    refine hg.mono' hQ.norm.restrict (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_norm]
    unfold secondTrace
    refine (norm_sum_le _ _).trans ?_
    have hd : ∀ j : Fin 3, ‖x.2.2.1 y (unitVector j) (unitVector j)‖ ≤
        1 + ‖x.2.2.1 y (unitVector j) (unitVector j)‖ ^ 2 := fun j => by
      nlinarith [sq_nonneg (‖x.2.2.1 y (unitVector j) (unitVector j)‖ - 1), norm_nonneg (x.2.2.1 y (unitVector j) (unitVector j))]
    have hsq : ∀ j : Fin 3, ‖x.2.2.1 y (unitVector j) (unitVector j)‖ ^ 2 ≤
        ∑ i' : Fin 3, ‖x.2.2.1 y (unitVector j) (unitVector i')‖ ^ 2 := fun j =>
      Finset.single_le_sum (f := fun i' => ‖x.2.2.1 y (unitVector j) (unitVector i')‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    simp only [Fin.sum_univ_three] at hd hsq ⊢
    linarith [hd 0, hd 1, hd 2, hsq 0, hsq 1, hsq 2]
  obtain ⟨C, hC⟩ := Breakdown.FracInternal.LayoutRowParts.row_bounded hc hD hR ha
  exact Breakdown.FracInternal.LayoutRowPressure.pair_integrable hD.box hQ hQi (hc.base.row_two a).aestronglyMeasurable hC c.order n

section

open Breakdown.CellCert.CellEnergy.Internal.AngularFrame

private theorem ts_bilin (Hy : Space →L[ℝ] Space →L[ℝ] Space) (u : Space) :
    Hy u u = ∑ j : Fin 3, ∑ l : Fin 3, (u j * u l) • Hy (unitVector j) (unitVector l) := by
  conv_lhs => rw [vec_expand u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

private theorem ts_third (θ : ℝ) (Hy : Space →L[ℝ] Space →L[ℝ] Space) (i b : Fin 3) :
    frameThird θ Hy i b b = ∑ j : Fin 3, ∑ l : Fin 3,
      (frameUnit θ b j * frameUnit θ b l) * frameVec θ (Hy (unitVector j) (unitVector l)) i := by
  rw [frameThird, ts_bilin, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, CellCert.CellAnalysis.frameVec_unit]

private theorem ts_trace (θ : ℝ) (Hy : Space →L[ℝ] Space →L[ℝ] Space) (i : Fin 3) :
    ∑ b : Fin 3, frameThird θ Hy i b b = frameVec θ (secondTrace Hy) i := by
  simp only [ts_third]
  rw [Finset.sum_comm]
  have e : ∀ j : Fin 3, ∑ b : Fin 3, ∑ l : Fin 3,
      (frameUnit θ b j * frameUnit θ b l) * frameVec θ (Hy (unitVector j) (unitVector l)) i =
      frameVec θ (Hy (unitVector j) (unitVector j)) i := by
    intro j
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, CellCert.CellAnalysis.ts_orth]
    simp
  simp_rw [e]
  unfold secondTrace
  simp only [CellCert.CellAnalysis.frameVec_unit, sum_inner]

end

theorem trace_split {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (hα1 : 1 < α) (hα2 : α < 5 / 4) (hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (_hR : IsRowShape c K S R) (_hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (_ha : a ∈ R.rowSet) (n : ℤ) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∀ i : Fin 3,
      modeVec c.order n (fun y => secondTrace (x.2.2.1 y)) p.1 p.2 i = ∑ b : Fin 3, modeThird c.order n x.2.2.1 i b b p := by
  have hs := hx.1
  have hK := hD.box
  have hTf : volume K.solid < ⊤ := (hc.cellRegion_bounded.subset hD.solid_in_region).measure_lt_top
  have hev : ∀ j l : Fin 3, Continuous (fun Hy : Space →L[ℝ] Space →L[ℝ] Space => Hy (unitVector j) (unitVector l)) :=
    fun j l => by fun_prop
  have hF : ∀ j l : Fin 3, AEStronglyMeasurable (fun y => x.2.2.1 y (unitVector j) (unitVector l)) volume :=
    fun j l => (hev j l).comp_aestronglyMeasurable hs.measurable_second
  have hFi : ∀ j l : Fin 3, IntegrableOn (fun y => ‖x.2.2.1 y (unitVector j) (unitVector l)‖) K.solid := by
    intro j l
    have hg : IntegrableOn (fun y => (1 : ℝ) + ∑ i : Fin 3, ∑ j : Fin 3, ‖x.2.2.1 y (unitVector i) (unitVector j)‖ ^ 2)
        K.solid := (integrableOn_const hTf.ne).add hs.second_two.integrableOn
    refine hg.mono' (hF j l).norm.restrict (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_norm]
    have h1 : ‖x.2.2.1 y (unitVector j) (unitVector l)‖ ≤ 1 + ‖x.2.2.1 y (unitVector j) (unitVector l)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x.2.2.1 y (unitVector j) (unitVector l)‖ - 1)]
    have h2 : ‖x.2.2.1 y (unitVector j) (unitVector l)‖ ^ 2 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ‖x.2.2.1 y (unitVector i) (unitVector j)‖ ^ 2 :=
      (Finset.single_le_sum (f := fun l' => ‖x.2.2.1 y (unitVector j) (unitVector l')‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun j' => ∑ l' : Fin 3, ‖x.2.2.1 y (unitVector j') (unitVector l')‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    linarith
  have hci := fun j l => LayoutRowPressure.circle_integrable hK (hF j l) (hFi j l)
  filter_upwards [Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun l => hci j l] with p hp
  intro i
  have hec : Continuous (fun t : ℝ => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I)) := by fun_prop
  have hfc : ∀ b c' : Fin 3, Continuous (fun t : ℝ => frameUnit t b c') := fun b c' => by
    fin_cases b <;> fin_cases c' <;> simp [frameUnit, radialUnit, angularUnit, axialUnit] <;> fun_prop
  have hII : ∀ b : Fin 3, IntervalIntegrable (fun θ => Complex.exp (-(azimuth c.order n * θ : ℝ) * Complex.I) *
      (frameThird θ (x.2.2.1 (cylPoint p.1 θ p.2)) i b b : ℂ)) volume 0 (2 * Real.pi) := by
    intro b
    have e : (fun θ => Complex.exp (-(azimuth c.order n * θ : ℝ) * Complex.I) *
        (frameThird θ (x.2.2.1 (cylPoint p.1 θ p.2)) i b b : ℂ)) = fun θ => ∑ j : Fin 3, ∑ l : Fin 3,
          (Complex.exp (-(azimuth c.order n * θ : ℝ) * Complex.I) * ((frameUnit θ b j * frameUnit θ b l : ℝ) : ℂ)) *
            (frameVec θ (x.2.2.1 (cylPoint p.1 θ p.2) (unitVector j) (unitVector l)) i : ℂ) := by
      funext θ
      rw [ts_third, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      ring
    rw [e]
    exact intervalIntegrable_sum_sum_fin_three fun j l =>
      intervalIntegrable_continuous_mul_ofReal (hp j l i)
      (hec.mul (Complex.continuous_ofReal.comp ((hfc b j).mul (hfc b l))))
  have e1 : ∀ b : Fin 3, modeThird c.order n x.2.2.1 i b b p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * θ : ℝ) * Complex.I) *
        (frameThird θ (x.2.2.1 (cylPoint p.1 θ p.2)) i b b : ℂ) := fun b => rfl
  simp only [e1]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun b _ => hII b]
  show (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * θ : ℝ) * Complex.I) *
      (frameVec θ (secondTrace (x.2.2.1 (cylPoint p.1 θ p.2))) i : ℂ) = _
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, ts_trace]

theorem row_mode_derivs {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (_hα1 : 1 < α) (_hα2 : α < 5 / 4) (_hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (_hL : IsPressureLayout c K S B L) (_hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∀ i : Fin 3,
      CellBox.radialDeriv (fun q => (q.1 : ℂ) * rowModeVec c a n q i) p =
          rowModeVec c a n p i + (p.1 : ℂ) * rowModeGrad c a n p i 0 ∧
        CellBox.heightDeriv (fun q => rowModeVec c a n q i) p = rowModeGrad c a n p i 2 := by
  have hK := hD.box
  have hset : (Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂ : Set (ℝ × ℝ)) =ᵐ[volume] K.rect := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hio : ∀ᵐ p ∂(volume.restrict K.rect), p ∈ Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂ := by
    rw [← Measure.restrict_congr_set hset]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hio] with p hp
  obtain ⟨⟨hr1, hr2⟩, ⟨hz1, hz2⟩⟩ := hp
  have hr0 : 0 < p.1 := lt_of_le_of_lt hK.r_order.1 hr1
  obtain ⟨f, hf, hfeq⟩ := hR.row_smooth a ha (p.1 / 2) (by positivity)
  obtain ⟨L, hL⟩ := hR.row_slope a ha
  set lo : ℝ := max K.r₁ (p.1 / 2) with hlo
  have hRc : Continuous cylRadius := by unfold cylRadius; fun_prop
  have hHc : Continuous cylHeight := by unfold cylHeight; fun_prop
  set V : Set Space := {y | lo < cylRadius y ∧ cylRadius y < K.r₂ ∧ K.z₁ < cylHeight y ∧ cylHeight y < K.z₂}
    with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const hRc).inter ((isOpen_lt hRc continuous_const).inter
    ((isOpen_lt continuous_const hHc).inter (isOpen_lt hHc continuous_const)))
  have hVcore : ∀ y ∈ V, y ∈ CellCert.CellAnalysis.openCore K ∧ 0 < cylHeight y := by
    intro y hy
    have h0 : 0 < cylHeight y := lt_of_le_of_lt hK.z_order.1 hy.2.2.1
    refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2.1, ?_, ?_⟩, h0⟩
    · rw [abs_of_pos h0]; exact hy.2.2.1
    · rw [abs_of_pos h0]; exact hy.2.2.2
  have hVeq : ∀ y ∈ V, c.row a =ᶠ[nhds y] f := by
    intro y hy
    refine Filter.eventually_of_mem (hVo.mem_nhds hy) fun w hw => ?_
    obtain ⟨hwc, hw0⟩ := hVcore w hw
    exact hfeq w (CellCert.CellAnalysis.openCore_subset_solid K hwc) hw0.le (le_trans (le_max_right _ _) hw.1.le)
  have hder : ∀ y ∈ V, HasFDerivAt (c.row a) (fderiv ℝ (c.row a) y) y := by
    intro y hy
    have h1 : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by norm_num) y).hasFDerivAt
    rw [(hVeq y hy).fderiv_eq]
    exact h1.congr_of_eventuallyEq (hVeq y hy)
  have hcont : ContinuousOn (fderiv ℝ (c.row a)) V :=
    (hf.continuous_fderiv (by norm_num)).continuousOn.congr fun y hy => (hVeq y hy).fderiv_eq
  have hbd : ∀ y ∈ V, ‖fderiv ℝ (c.row a) y‖ ≤ L := fun y hy =>
    CellCert.CellAnalysis.norm_fderiv_row_le_of_lipschitzOnWith hL (hVcore y hy).1 (hVcore y hy).2
  have hmem : ∀ x t z', lo < x → x < K.r₂ → K.z₁ < z' → z' < K.z₂ → cylPoint x t z' ∈ V := by
    intro x t z' h1 h2 h3 h4
    have hx0 : 0 ≤ x := le_trans (le_trans hK.r_order.1 (le_max_left _ _)) h1.le
    show lo < cylRadius (cylPoint x t z') ∧ cylRadius (cylPoint x t z') < K.r₂ ∧
      K.z₁ < cylHeight (cylPoint x t z') ∧ cylHeight (cylPoint x t z') < K.z₂
    rw [CellCert.CellAnalysis.cyl_radius hx0, CellCert.CellAnalysis.pt_height]
    exact ⟨h1, h2, h3, h4⟩
  have hlop : lo < p.1 := max_lt hr1 (by linarith)
  have hpath : ∀ x z', Continuous (fun t => cylPoint x t z') := fun x z' =>
    continuous_iff_continuousAt.2 fun t => (CellCert.CellAnalysis.path_angle x t z').continuousAt
  have hFc : ∀ x z', lo < x → x < K.r₂ → K.z₁ < z' → z' < K.z₂ → ∀ b,
      Continuous (fun t => frameVec t (c.row a (cylPoint x t z')) b) := by
    intro x z' h1 h2 h3 h4 b
    have hg : Continuous (fun t => c.row a (cylPoint x t z')) :=
      continuous_iff_continuousAt.2 fun t =>
        (hder _ (hmem x t z' h1 h2 h3 h4)).continuousAt.comp (f := fun t => cylPoint x t z')
          (CellCert.CellAnalysis.path_angle x t z').continuousAt
    have e : (fun t => frameVec t (c.row a (cylPoint x t z')) b) =
        fun t => inner ℝ (c.row a (cylPoint x t z')) (frameUnit t b) :=
      funext fun t => CellCert.CellAnalysis.frameVec_unit _ _ _
    rw [e]
    exact hg.inner (CellCert.CellAnalysis.frameUnit_cont b)
  have hMc : ∀ x z', lo < x → x < K.r₂ → K.z₁ < z' → z' < K.z₂ → ∀ a' b',
      Continuous (fun t => frameMat t (fderiv ℝ (c.row a) (cylPoint x t z')) a' b') := by
    intro x z' h1 h2 h3 h4 a' b'
    have hD' : Continuous (fun t => fderiv ℝ (c.row a) (cylPoint x t z')) :=
      hcont.comp_continuous (hpath x z') fun t => hmem x t z' h1 h2 h3 h4
    show Continuous fun t => inner ℝ ((fderiv ℝ (c.row a) (cylPoint x t z')) (frameUnit t b')) (frameUnit t a')
    exact (hD'.clm_apply (CellCert.CellAnalysis.frameUnit_cont b')).inner (CellCert.CellAnalysis.frameUnit_cont a')
  have hec : Continuous (fun t : ℝ => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I)) := by fun_prop
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I)‖ = 1 := fun t => by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  intro i
  have hRd : HasDerivAt (fun s => rowModeVec c a n (s, p.2) i) (rowModeGrad c a n p i 0) p.1 := by
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := 0) (b := 2 * Real.pi) (bound := fun _ => (L : ℝ))
      (F := fun s t => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameVec t (c.row a (cylPoint s t p.2)) i : ℂ))
      (F' := fun s t => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameMat t (fderiv ℝ (c.row a) (cylPoint s t p.2)) i 0 : ℂ)) (Ioo_mem_nhds hlop hr2)
      (Filter.eventually_of_mem (Ioo_mem_nhds hlop hr2) fun s hs =>
        (hec.mul (Complex.continuous_ofReal.comp (hFc s p.2 hs.1 hs.2 hz1 hz2 i))).aestronglyMeasurable)
      ((hec.mul (Complex.continuous_ofReal.comp (hFc p.1 p.2 hlop hr2 hz1 hz2 i))).intervalIntegrable _ _)
      ((hec.mul (Complex.continuous_ofReal.comp (hMc p.1 p.2 hlop hr2 hz1 hz2 i 0))).aestronglyMeasurable)
      (ae_of_all _ fun t _ s hs => by
        rw [norm_mul, hnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (CellCert.CellAnalysis.frameMat_abs_le _ _ _ _).trans (hbd _ (hmem s t p.2 hs.1 hs.2 hz1 hz2)))
      intervalIntegrable_const
      (ae_of_all _ fun t _ s hs =>
        ((CellCert.CellAnalysis.frame_radial_deriv (hder _ (hmem s t p.2 hs.1 hs.2 hz1 hz2)) i).ofReal_comp).const_mul _)
    exact key.2.const_mul _
  have hHd : HasDerivAt (fun s => rowModeVec c a n (p.1, s) i) (rowModeGrad c a n p i 2) p.2 := by
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := 0) (b := 2 * Real.pi) (bound := fun _ => (L : ℝ))
      (F := fun s t => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameVec t (c.row a (cylPoint p.1 t s)) i : ℂ))
      (F' := fun s t => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameMat t (fderiv ℝ (c.row a) (cylPoint p.1 t s)) i 2 : ℂ)) (Ioo_mem_nhds hz1 hz2)
      (Filter.eventually_of_mem (Ioo_mem_nhds hz1 hz2) fun s hs =>
        (hec.mul (Complex.continuous_ofReal.comp (hFc p.1 s hlop hr2 hs.1 hs.2 i))).aestronglyMeasurable)
      ((hec.mul (Complex.continuous_ofReal.comp (hFc p.1 p.2 hlop hr2 hz1 hz2 i))).intervalIntegrable _ _)
      ((hec.mul (Complex.continuous_ofReal.comp (hMc p.1 p.2 hlop hr2 hz1 hz2 i 2))).aestronglyMeasurable)
      (ae_of_all _ fun t _ s hs => by
        rw [norm_mul, hnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (CellCert.CellAnalysis.frameMat_abs_le _ _ _ _).trans (hbd _ (hmem p.1 t s hlop hr2 hs.1 hs.2)))
      intervalIntegrable_const
      (ae_of_all _ fun t _ s hs =>
        ((CellCert.CellAnalysis.frame_height_deriv (hder _ (hmem p.1 t s hlop hr2 hs.1 hs.2)) i).ofReal_comp).const_mul _)
    exact key.2.const_mul _
  refine ⟨?_, hHd.deriv⟩
  unfold CellBox.radialDeriv
  have h : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ) * rowModeVec c a n (s, p.2) i)
      (((1 : ℝ) : ℂ) * rowModeVec c a n (p.1, p.2) i + ((p.1 : ℝ) : ℂ) * rowModeGrad c a n p i 0) p.1 :=
    ((hasDerivAt_id p.1).ofReal_comp).mul hRd
  show deriv (fun s : ℝ => ((s : ℝ) : ℂ) * rowModeVec c a n (s, p.2) i) p.1 = _
  rw [h.deriv]
  simp

section

open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellEnergy.Internal.AngularFrame

theorem second_angular {K : CellBox} (hK : IsCellBox K) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hF : IsSecondOrderField m v G H) (n : ℤ) (a b : Fin 3) :
    ∀ᵐ p ∂(volume.restrict K.rect), angularGradMode m n H a b p =
      ∑ a' : Fin 3, ∑ b' : Fin 3, angularComb (azimuth m n) a b a' b' * gradMode m n G a' b' p := by
  have hC := circleWeak
  have locG : ∀ i, LocallyIntegrable (fun y => G y (unitVector i)) volume := fun i =>
    locInt_vec (hF.measurable_gradient.apply_continuousLinearMap (unitVector i)) hF.gradient_two fun y => SteadyCert.G_sq_le (G y) i
  have locH : ∀ j i, LocallyIntegrable (fun y => H y (unitVector j) (unitVector i)) volume := fun j i =>
    locInt_vec (meas_H hF.measurable_second j i) hF.second_two fun y => H_sq_le (H y) j i
  have locf : ∀ i l, LocallyIntegrable (fun y => inner ℝ (G y (unitVector i)) (unitVector l)) volume :=
    fun i l => locInt_sq ((hF.measurable_gradient.apply_continuousLinearMap (unitVector i)).inner aestronglyMeasurable_const)
      hF.gradient_two fun y => (inner_sq_le _ l).trans (SteadyCert.G_sq_le (G y) i)
  have locs : ∀ j i l, LocallyIntegrable (fun y => inner ℝ (H y (unitVector j) (unitVector i)) (unitVector l))
      volume := fun j i l => locInt_sq ((meas_H hF.measurable_second j i).inner aestronglyMeasurable_const)
      hF.second_two fun y => (inner_sq_le _ l).trans (H_sq_le (H y) j i)
  have locg : ∀ i l, LocallyIntegrable (fun y => gv (H y) i l) volume := by
    intro i l
    unfold gv
    refine locallyIntegrable_finsetSum Finset.univ fun j _ => ?_
    exact locallyIntegrable_iff.2 fun K hK => ((locs j i l).integrableOn_isCompact hK).smul_const _
  have hweak : ∀ i l, ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector l) =
        -∫ y, φ y * inner ℝ (gv (H y) i l) (unitVector j) := by
    intro i l φ hφ j
    have hw := hF.weak_second φ hφ i j
    have hcont : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (unitVector j)) (by simp)
    have hi1 := (locG i).integrable_smul_left_of_hasCompactSupport hcont hsupp
    have hi2 := (locH j i).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    set L : Space →L[ℝ] ℝ := innerSL ℝ (unitVector l)
    calc ∫ y, fderiv ℝ φ y (unitVector j) * inner ℝ (G y (unitVector i)) (unitVector l)
        = ∫ y, L (fderiv ℝ φ y (unitVector j) • G y (unitVector i)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp [L, innerSL_apply_apply, real_inner_comm]
      _ = L (∫ y, fderiv ℝ φ y (unitVector j) • G y (unitVector i)) := L.integral_comp_comm hi1
      _ = -L (∫ y, φ y • H y (unitVector j) (unitVector i)) := by rw [hw, map_neg]
      _ = -∫ y, L (φ y • H y (unitVector j) (unitVector i)) := by rw [L.integral_comp_comm hi2]
      _ = -∫ y, φ y * inner ℝ (gv (H y) i l) (unitVector j) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [gv_inner]
          simp [L, innerSL_apply_apply, real_inner_comm]
  have hKer := fun i l => hC (fun y => inner ℝ (G y (unitVector i)) (unitVector l)) (fun y => gv (H y) i l)
    (locf i l) (locg i l) (hweak i l)
  have hk : azimuth m n = ((n * m : ℤ) : ℝ) := by
    simp [azimuth]
  have hint := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => (hKer i l).1
  have hid := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l =>
    (hKer i l).2 (wgt (azimuth m n) a b i l) (wgt_smooth _ a b i l) (hk ▸ wgt_periodic _ a b i l)
  have h0 : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    have hnull : volume ((Prod.fst ⁻¹' ({0} : Set ℝ)) : Set (ℝ × ℝ)) = 0 := by
      rw [show ((Prod.fst ⁻¹' ({0} : Set ℝ)) : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) by
        ext p; simp, Measure.volume_eq_prod, Measure.prod_prod]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
    simpa using hp
  have hrect : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  rw [ae_restrict_iff' hrect]
  filter_upwards [hint, hid, h0] with p h1 h2 h3 hp
  have hr : 0 < p.1 := lt_of_le_of_ne (hK.r_order.1.trans hp.1.1) (Ne.symm h3)
  obtain ⟨r, z⟩ := p
  exact point m n G H a b r z (fun i l => (h1 i l hr).1) (fun i l => (h1 i l hr).2)
    (fun i l => h2 i l hr)

end

theorem row_angular {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (_hα1 : 1 < α) (_hα2 : α < 5 / 4) (_hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (_hL : IsPressureLayout c K S B L) (_hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) :
    ∀ᵐ p ∂(volume.restrict K.rect),
      (p.1 : ℂ) * rowModeGrad c a n p 0 1 =
          ((azimuth c.order n : ℂ) * Complex.I) * rowModeVec c a n p 0 - rowModeVec c a n p 1 ∧
        (p.1 : ℂ) * rowModeGrad c a n p 1 1 =
          ((azimuth c.order n : ℂ) * Complex.I) * rowModeVec c a n p 1 + rowModeVec c a n p 0 ∧
        (p.1 : ℂ) * rowModeGrad c a n p 2 1 = ((azimuth c.order n : ℂ) * Complex.I) * rowModeVec c a n p 2 := by
  have hK := hD.box
  have hset : (Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂ : Set (ℝ × ℝ)) =ᵐ[volume] K.rect := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hio : ∀ᵐ p ∂(volume.restrict K.rect), p ∈ Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂ := by
    rw [← Measure.restrict_congr_set hset]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hio] with p hp
  obtain ⟨⟨hr1, hr2⟩, ⟨hz1, hz2⟩⟩ := hp
  have hr0 : 0 < p.1 := lt_of_le_of_lt hK.r_order.1 hr1
  obtain ⟨f, hf, hfeq⟩ := hR.row_smooth a ha (p.1 / 2) (by positivity)
  obtain ⟨L, hL⟩ := hR.row_slope a ha
  set lo : ℝ := max K.r₁ (p.1 / 2) with hlo
  have hRc : Continuous cylRadius := by unfold cylRadius; fun_prop
  have hHc : Continuous cylHeight := by unfold cylHeight; fun_prop
  set V : Set Space := {y | lo < cylRadius y ∧ cylRadius y < K.r₂ ∧ K.z₁ < cylHeight y ∧ cylHeight y < K.z₂}
    with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const hRc).inter ((isOpen_lt hRc continuous_const).inter
    ((isOpen_lt continuous_const hHc).inter (isOpen_lt hHc continuous_const)))
  have hVcore : ∀ y ∈ V, y ∈ CellCert.CellAnalysis.openCore K ∧ 0 < cylHeight y := by
    intro y hy
    have h0 : 0 < cylHeight y := lt_of_le_of_lt hK.z_order.1 hy.2.2.1
    refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2.1, ?_, ?_⟩, h0⟩
    · rw [abs_of_pos h0]; exact hy.2.2.1
    · rw [abs_of_pos h0]; exact hy.2.2.2
  have hVeq : ∀ y ∈ V, c.row a =ᶠ[nhds y] f := by
    intro y hy
    refine Filter.eventually_of_mem (hVo.mem_nhds hy) fun w hw => ?_
    obtain ⟨hwc, hw0⟩ := hVcore w hw
    exact hfeq w (CellCert.CellAnalysis.openCore_subset_solid K hwc) hw0.le (le_trans (le_max_right _ _) hw.1.le)
  have hder : ∀ y ∈ V, HasFDerivAt (c.row a) (fderiv ℝ (c.row a) y) y := by
    intro y hy
    have h1 : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by norm_num) y).hasFDerivAt
    rw [(hVeq y hy).fderiv_eq]
    exact h1.congr_of_eventuallyEq (hVeq y hy)
  have hcont : ContinuousOn (fderiv ℝ (c.row a)) V :=
    (hf.continuous_fderiv (by norm_num)).continuousOn.congr fun y hy => (hVeq y hy).fderiv_eq
  have hbd : ∀ y ∈ V, ‖fderiv ℝ (c.row a) y‖ ≤ L := fun y hy =>
    CellCert.CellAnalysis.norm_fderiv_row_le_of_lipschitzOnWith hL (hVcore y hy).1 (hVcore y hy).2
  have hmem : ∀ x t z', lo < x → x < K.r₂ → K.z₁ < z' → z' < K.z₂ → cylPoint x t z' ∈ V := by
    intro x t z' h1 h2 h3 h4
    have hx0 : 0 ≤ x := le_trans (le_trans hK.r_order.1 (le_max_left _ _)) h1.le
    show lo < cylRadius (cylPoint x t z') ∧ cylRadius (cylPoint x t z') < K.r₂ ∧
      K.z₁ < cylHeight (cylPoint x t z') ∧ cylHeight (cylPoint x t z') < K.z₂
    rw [CellCert.CellAnalysis.cyl_radius hx0, CellCert.CellAnalysis.pt_height]
    exact ⟨h1, h2, h3, h4⟩
  have hlop : lo < p.1 := max_lt hr1 (by linarith)
  have hpath : ∀ x z', Continuous (fun t => cylPoint x t z') := fun x z' =>
    continuous_iff_continuousAt.2 fun t => (CellCert.CellAnalysis.path_angle x t z').continuousAt
  have hFc : ∀ x z', lo < x → x < K.r₂ → K.z₁ < z' → z' < K.z₂ → ∀ b,
      Continuous (fun t => frameVec t (c.row a (cylPoint x t z')) b) := by
    intro x z' h1 h2 h3 h4 b
    have hg : Continuous (fun t => c.row a (cylPoint x t z')) :=
      continuous_iff_continuousAt.2 fun t =>
        (hder _ (hmem x t z' h1 h2 h3 h4)).continuousAt.comp (f := fun t => cylPoint x t z')
          (CellCert.CellAnalysis.path_angle x t z').continuousAt
    have e : (fun t => frameVec t (c.row a (cylPoint x t z')) b) =
        fun t => inner ℝ (c.row a (cylPoint x t z')) (frameUnit t b) :=
      funext fun t => CellCert.CellAnalysis.frameVec_unit _ _ _
    rw [e]
    exact hg.inner (CellCert.CellAnalysis.frameUnit_cont b)
  have hMc : ∀ x z', lo < x → x < K.r₂ → K.z₁ < z' → z' < K.z₂ → ∀ a' b',
      Continuous (fun t => frameMat t (fderiv ℝ (c.row a) (cylPoint x t z')) a' b') := by
    intro x z' h1 h2 h3 h4 a' b'
    have hD' : Continuous (fun t => fderiv ℝ (c.row a) (cylPoint x t z')) :=
      hcont.comp_continuous (hpath x z') fun t => hmem x t z' h1 h2 h3 h4
    show Continuous fun t => inner ℝ ((fderiv ℝ (c.row a) (cylPoint x t z')) (frameUnit t b')) (frameUnit t a')
    exact (hD'.clm_apply (CellCert.CellAnalysis.frameUnit_cont b')).inner (CellCert.CellAnalysis.frameUnit_cont a')
  have hec : Continuous (fun t : ℝ => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I)) := by fun_prop
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I)‖ = 1 := fun t => by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hpV : ∀ t, cylPoint p.1 t p.2 ∈ V := fun t => hmem _ _ _ hlop hr2 hz1 hz2
  have key : ∀ i : Fin 3, (p.1 : ℂ) * (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameMat t (fderiv ℝ (c.row a) (cylPoint p.1 t p.2)) i 1 : ℂ)) +
      (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        ((![frameVec t (c.row a (cylPoint p.1 t p.2)) 1, -frameVec t (c.row a (cylPoint p.1 t p.2)) 0, (0 : ℝ)] i : ℝ) : ℂ)) =
      ((azimuth c.order n : ℂ) * Complex.I) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) * (frameVec t (c.row a (cylPoint p.1 t p.2)) i : ℂ) := by
    intro i
    have hang : ∀ t', HasDerivAt (fun t => frameVec t (c.row a (cylPoint p.1 t p.2)) i)
        (p.1 * frameMat t' (fderiv ℝ (c.row a) (cylPoint p.1 t' p.2)) i 1 +
          ![frameVec t' (c.row a (cylPoint p.1 t' p.2)) 1, -frameVec t' (c.row a (cylPoint p.1 t' p.2)) 0, 0] i) t' :=
      fun t' => CellCert.CellAnalysis.frame_angle_deriv (hder _ (hpV t')) i
    have hEc : Continuous (fun t => ![frameVec t (c.row a (cylPoint p.1 t p.2)) 1,
        -frameVec t (c.row a (cylPoint p.1 t p.2)) 0, (0 : ℝ)] i) := by
      fin_cases i
      · exact hFc p.1 p.2 hlop hr2 hz1 hz2 1
      · exact (hFc p.1 p.2 hlop hr2 hz1 hz2 0).neg
      · exact continuous_const
    have h2pi : frameVec (2 * Real.pi) (c.row a (cylPoint p.1 (2 * Real.pi) p.2)) i =
        frameVec 0 (c.row a (cylPoint p.1 0 p.2)) i := by
      have e1 : cylPoint p.1 (2 * Real.pi) p.2 = cylPoint p.1 0 p.2 := by simp [cylPoint]
      rw [e1]
      fin_cases i <;> simp [frameVec, radialUnit, angularUnit]
    have hibp := CellCert.CellAnalysis.mode_of_deriv c.order n hang
      ((continuous_const.mul (hMc p.1 p.2 hlop hr2 hz1 hz2 i 1)).add hEc) h2pi
    rw [← hibp]
    have hi1 : IntervalIntegrable (fun t : ℝ => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameMat t (fderiv ℝ (c.row a) (cylPoint p.1 t p.2)) i 1 : ℂ)) volume 0 (2 * Real.pi) :=
      (hec.mul (Complex.continuous_ofReal.comp (hMc p.1 p.2 hlop hr2 hz1 hz2 i 1))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        ((![frameVec t (c.row a (cylPoint p.1 t p.2)) 1, -frameVec t (c.row a (cylPoint p.1 t p.2)) 0, (0 : ℝ)] i : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      (hec.mul (Complex.continuous_ofReal.comp hEc)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi1.const_mul _) hi2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    ring
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have j0 : ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
      ((![frameVec t (c.row a (cylPoint p.1 t p.2)) 1, -frameVec t (c.row a (cylPoint p.1 t p.2)) 0, (0 : ℝ)] 0 : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameVec t (c.row a (cylPoint p.1 t p.2)) 1 : ℂ) := rfl
  have j1 : ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
      ((![frameVec t (c.row a (cylPoint p.1 t p.2)) 1, -frameVec t (c.row a (cylPoint p.1 t p.2)) 0, (0 : ℝ)] 1 : ℝ) : ℂ) =
      -∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameVec t (c.row a (cylPoint p.1 t p.2)) 0 : ℂ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Matrix.cons_val_one]
    push_cast
    ring
  have j2 : ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
      ((![frameVec t (c.row a (cylPoint p.1 t p.2)) 1, -frameVec t (c.row a (cylPoint p.1 t p.2)) 0, (0 : ℝ)] 2 : ℝ) : ℂ) = 0 := by
    simp
  rw [j0] at k0
  rw [j1] at k1
  rw [j2] at k2
  have e : ∀ i j, rowModeGrad c a n p i j = (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameMat t (fderiv ℝ (c.row a) (cylPoint p.1 t p.2)) i j : ℂ) := fun i j => rfl
  have f : ∀ i, rowModeVec c a n p i = (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(azimuth c.order n * t : ℝ) * Complex.I) *
        (frameVec t (c.row a (cylPoint p.1 t p.2)) i : ℂ) := fun i => rfl
  rw [e, e, e, f, f, f]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / (2 * Real.pi) : ℂ) * k0
  · linear_combination (1 / (2 * Real.pi) : ℂ) * k1
  · linear_combination (1 / (2 * Real.pi) : ℂ) * k2

theorem angular_cancel {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (hα1 : 1 < α) (hα2 : α < 5 / 4) (hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) :
    ∀ᵐ p ∂(volume.restrict K.rect),
      ∑ i : Fin 3, ((p.1 : ℂ) * modeThird c.order n x.2.2.1 i 1 1 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        (p.1 : ℂ) * gradMode c.order n x.2.1 i 1 p * (starRingEnd ℂ) (rowModeGrad c a n p i 1)) =
      ∑ i : Fin 3, gradMode c.order n x.2.1 i 0 p * (starRingEnd ℂ) (rowModeVec c a n p i) := by
  have hB := fun i => second_angular hD.box hx.1 n i 1
  filter_upwards [Filter.eventually_all.2 hB, row_angular hα1 hα2 hc hD hR hL hx ha n] with p hB hA
  obtain ⟨hA0, hA1, hA2⟩ := hA
  have hB0 := hB 0
  have hB1 := hB 1
  have hB2 := hB 2
  simp only [angularGradMode, Breakdown.CellCert.CellEnergy.angularComb, Breakdown.CellCert.CellEnergy.frameTurn,
    Fin.sum_univ_three] at hB0 hB1 hB2
  simp at hB0 hB1 hB2
  have c0 := congrArg (starRingEnd ℂ) hA0
  have c1 := congrArg (starRingEnd ℂ) hA1
  have c2 := congrArg (starRingEnd ℂ) hA2
  simp only [map_mul, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I] at c0 c1 c2
  simp only [Fin.sum_univ_three]
  linear_combination (starRingEnd ℂ) (rowModeVec c a n p 0) * hB0 + (starRingEnd ℂ) (rowModeVec c a n p 1) * hB1 +
    (starRingEnd ℂ) (rowModeVec c a n p 2) * hB2 + gradMode c.order n x.2.1 0 1 p * c0 +
    gradMode c.order n x.2.1 1 1 p * c1 + gradMode c.order n x.2.1 2 1 p * c2

theorem pointwise_split {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (hα1 : 1 < α) (hα2 : α < 5 / 4) (hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) :
    ∀ᵐ p ∂(volume.restrict K.rect), (p.1 : ℂ) * pairC (modeVec c.order n (fun y => secondTrace (x.2.2.1 y)) p.1 p.2) (rowModeVec c a n p) + (p.1 : ℂ) * ∑ a' : Fin 3, ∑ b' : Fin 3, gradMode c.order n x.2.1 a' b' p * (starRingEnd ℂ) (rowModeGrad c a n p a' b') =
      ∑ i : Fin 3, (((p.1 : ℂ) * L.secondModeOf n x i 0 0 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 0 p * (starRingEnd ℂ) (CellBox.radialDeriv (fun q => (q.1 : ℂ) * rowModeVec c a n q i) p)) + ((p.1 : ℂ) * L.secondModeOf n x i 2 2 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 2 p * (starRingEnd ℂ) ((p.1 : ℂ) * CellBox.heightDeriv (fun q => rowModeVec c a n q i) p))) := by
  have hord : L.order = c.order := hL.layout.order_eq
  filter_upwards [trace_split hα1 hα2 hc hD hR hL hx ha n, row_mode_derivs hα1 hα2 hc hD hR hL hx ha n,
    angular_cancel hα1 hα2 hc hD hR hL hx ha n] with p hT hRD hA
  have h1 := fun i => (hRD i).1
  have h2 := fun i => (hRD i).2
  simp only [CellLayout.secondModeOf, CellLayout.gradModeOf, hord, h1, h2]
  unfold pairC
  simp only [hT, Fin.sum_univ_three] at hA ⊢
  simp only [map_add, map_mul, Complex.conj_ofReal]
  linear_combination hA

theorem radial_side {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (_hα1 : 1 < α) (_hα2 : α < 5 / 4) (_hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) (i : Fin 3) (cf : Fin L.segCount → Fin (L.degSide + 1) → ℂ)
    (hcf : ∀ s, ∀ p ∈ K.rect,
      ((L.segment s).radial → p.1 = (L.segment s).level →
          rowModeVec c a n p i = ∑ d, cf s d * ((L.segment s).test d p.2 : ℂ)) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level →
          rowModeVec c a n p i = ∑ d, cf s d * ((L.segment s).test d p.1 : ℂ))) :
    IntegrableOn (fun p : ℝ × ℝ => ((p.1 : ℂ) * L.secondModeOf n x i 0 0 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 0 p * (starRingEnd ℂ) (CellBox.radialDeriv (fun q => (q.1 : ℂ) * rowModeVec c a n q i) p))) K.rect ∧
    ∫ p in K.rect, ((p.1 : ℂ) * L.secondModeOf n x i 0 0 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 0 p * (starRingEnd ℂ) (CellBox.radialDeriv (fun q => (q.1 : ℂ) * rowModeVec c a n q i) p)) =
      ∑ s : Fin L.segCount, ∑ d : Fin (L.degSide + 1), (if (L.segment s).radial then
        edgeSign (L.segment s).level (L.segment s).other * ((L.segment s).level : ℂ) * (starRingEnd ℂ) (cf s d) *
          (L.segment s).moment true (L.gradModeOf n x i 0) (L.secondModeOf n x i 0 0) (L.secondModeOf n x i 0 2) d else 0) := by
  have hK := hD.box
  have hr := hK.r_order
  have hord : L.order = c.order := hL.layout.order_eq
  have hW := modes_radial_pair_gradient c x hx L hord n i
  obtain ⟨C, hC⟩ := Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_row_slope hD hR ha n i
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hC.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (K.r₁, K.z₁) ⟨⟨le_rfl, hr.2.le⟩, le_rfl, hK.z_order.2.le⟩)
  have hRb : ∀ p ∈ K.rect, |p.1| ≤ K.r₂ := fun p hp => by
    rw [abs_of_nonneg (hr.1.trans hp.1.1)]; exact hp.1.2
  have hGL := Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_coord_slope hC hRb hM (hr.1.trans hr.2.le) hM0
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → ℂ, G = fun q => (q.1 : ℂ) * (starRingEnd ℂ) (rowModeVec c a n q i) := ⟨_, rfl⟩
  rw [← hGdef] at hGL
  have hfun : (fun p : ℝ × ℝ => (p.1 : ℂ) * L.secondModeOf n x i 0 0 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 0 p * (starRingEnd ℂ) (CellBox.radialDeriv (fun q => (q.1 : ℂ) * rowModeVec c a n q i) p)) =
      fun p => L.secondModeOf n x i 0 0 p * G p + L.gradModeOf n x i 0 p * CellBox.radialDeriv G p := by
    funext p
    rw [← radialDeriv_conj]
    have e : (fun q : ℝ × ℝ => (starRingEnd ℂ) ((q.1 : ℂ) * rowModeVec c a n q i)) = G := by
      rw [hGdef]; funext q; simp [map_mul, Complex.conj_ofReal]
    rw [e, hGdef]
    ring
  have hGa : K.r₁ = 0 → ∀ z ∈ Icc K.z₁ K.z₂, G (K.r₁, z) = 0 := by
    intro h0 z _; rw [hGdef]; simp [h0]
  obtain ⟨hI, hE⟩ := radial_slope_parts hW hr.1 hr.2 hGL hGa
  rw [hfun]
  refine ⟨hI, ?_⟩
  have hrect : K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂ := rfl
  have hGv : ∀ v ∈ Icc K.r₁ K.r₂, ∀ s, (L.segment s).radial = true → (L.segment s).level = v →
      ∀ z ∈ Icc K.z₁ K.z₂,
      G (v, z) = (v : ℂ) * ∑ d : Fin (L.degSide + 1), (starRingEnd ℂ) (cf s d) * ((L.segment s).test d z : ℂ) := by
    intro v hv s hrad hlev z hz
    have h := (hcf s (v, z) ⟨hv, hz⟩).1 hrad hlev.symm
    rw [hGdef]
    simp only
    rw [h, map_sum]
    simp [map_mul, Complex.conj_ofReal]
  have hGc : ContinuousOn G K.rect := hGL.continuousOn
  have h2 := radial_side_sum (dFz := L.secondModeOf n x i 0 2) hK hL hW hGc cf (v := K.r₂) (o := K.r₁) (Or.inl rfl)
    (by ring) (hGv K.r₂ ⟨hr.2.le, le_rfl⟩)
  rw [hrect] at h2
  rw [hrect, hE, h2]
  have h1 : (∫ p in Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂,
        ((((1 / (K.r₁ - K.r₂) : ℝ)) : ℂ) * L.gradModeOf n x i 0 p + (((p.1 - K.r₂) / (K.r₁ - K.r₂) : ℝ) : ℂ) *
          L.secondModeOf n x i 0 0 p) * G (K.r₁, p.2)) =
      ∑ s ∈ Finset.univ.filter (fun s => (L.segment s).radial = true ∧ (L.segment s).level = K.r₁),
        ∑ d : Fin (L.degSide + 1), edgeSign (L.segment s).level (L.segment s).other *
          ((L.segment s).level : ℂ) * (starRingEnd ℂ) (cf s d) *
          (L.segment s).moment true (L.gradModeOf n x i 0) (L.secondModeOf n x i 0 0) (L.secondModeOf n x i 0 2) d := by
    by_cases h0 : K.r₁ = 0
    · rw [Finset.sum_eq_zero]
      · rw [hGdef]; simp [h0]
      · intro s hs
        obtain ⟨_, hrad, hlev⟩ := Finset.mem_filter.1 hs
        rcases hL.layout.segment_on_side s with ⟨_, _, _, _, hne⟩ | ⟨hnr, _⟩
        · exact absurd (hlev.trans h0) hne
        · exact absurd hrad hnr
    · have h := radial_side_sum (dFz := L.secondModeOf n x i 0 2) hK hL hW hGc cf (v := K.r₁) (o := K.r₂)
        (Or.inr ⟨rfl, h0⟩) (by ring) (hGv K.r₁ ⟨le_rfl, hr.2.le⟩)
      rw [hrect] at h
      exact h
  rw [h1, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rcases hL.layout.segment_on_side s with ⟨hrad, hlev, _, _, _⟩ | ⟨hnr, _⟩
  · have hrad' : (L.segment s).radial = true := hrad
    rcases hlev with h | h
    · simp [hrad', h, hr.2.ne]
    · simp [hrad', h, hr.2.ne']
  · have hnr' : (L.segment s).radial = false := by simpa using hnr
    simp [hnr']

theorem height_side {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (_hα1 : 1 < α) (_hα2 : α < 5 / 4) (_hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) (i : Fin 3) (cf : Fin L.segCount → Fin (L.degSide + 1) → ℂ)
    (hcf : ∀ s, ∀ p ∈ K.rect,
      ((L.segment s).radial → p.1 = (L.segment s).level →
          rowModeVec c a n p i = ∑ d, cf s d * ((L.segment s).test d p.2 : ℂ)) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level →
          rowModeVec c a n p i = ∑ d, cf s d * ((L.segment s).test d p.1 : ℂ))) :
    IntegrableOn (fun p : ℝ × ℝ => ((p.1 : ℂ) * L.secondModeOf n x i 2 2 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 2 p * (starRingEnd ℂ) ((p.1 : ℂ) * CellBox.heightDeriv (fun q => rowModeVec c a n q i) p))) K.rect ∧
    ∫ p in K.rect, ((p.1 : ℂ) * L.secondModeOf n x i 2 2 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 2 p * (starRingEnd ℂ) ((p.1 : ℂ) * CellBox.heightDeriv (fun q => rowModeVec c a n q i) p)) =
      ∑ s : Fin L.segCount, ∑ d : Fin (L.degSide + 1), (if (L.segment s).radial then 0 else
        edgeSign (L.segment s).level (L.segment s).other * (starRingEnd ℂ) (cf s d) * (L.segment s).moment true (L.gradModeOf n x i 2) (L.secondModeOf n x i 2 0) (L.secondModeOf n x i 2 2) d) := by
  have hK := hD.box
  have hr := hK.r_order
  have hz := hK.z_order
  have hord : L.order = c.order := hL.layout.order_eq
  have hW := modes_height_pair_gradient c x hx L hord n i
  obtain ⟨C, hC⟩ := Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_row_slope hD hR ha n i
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → ℂ, G = fun q => (starRingEnd ℂ) (rowModeVec c a n q i) := ⟨_, rfl⟩
  have hGL : LipschitzOnWith C G K.rect := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    rw [hGdef]
    simp only
    rw [Complex.dist_conj_conj]
    exact hC.dist_le_mul p hp q hq
  have hfun : (fun p : ℝ × ℝ => (p.1 : ℂ) * L.secondModeOf n x i 2 2 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 2 p * (starRingEnd ℂ) ((p.1 : ℂ) * CellBox.heightDeriv (fun q => rowModeVec c a n q i) p)) =
      fun p => (p.1 : ℂ) * (L.secondModeOf n x i 2 2 p * G p + L.gradModeOf n x i 2 p * CellBox.heightDeriv G p) := by
    funext p
    have e : CellBox.heightDeriv G p = (starRingEnd ℂ) (CellBox.heightDeriv (fun q => rowModeVec c a n q i) p) := by
      rw [hGdef]; exact heightDeriv_conj _ p
    rw [e, hGdef, map_mul, Complex.conj_ofReal]
    ring
  obtain ⟨hI, hE⟩ := height_slope_parts hW hr.1 hz.2 hGL
  rw [hfun]
  refine ⟨hI, ?_⟩
  have hrect : K.rect = Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂ := rfl
  have hGv : ∀ v ∈ Icc K.z₁ K.z₂, ∀ s, (L.segment s).radial = false → (L.segment s).level = v →
      ∀ r ∈ Icc K.r₁ K.r₂,
      G (r, v) = ∑ d : Fin (L.degSide + 1), (starRingEnd ℂ) (cf s d) * ((L.segment s).test d r : ℂ) := by
    intro v hv s hrad hlev r hr'
    have h := (hcf s (r, v) ⟨hr', hv⟩).2 (by simp [hrad]) hlev.symm
    rw [hGdef]
    simp only
    rw [h, map_sum]
    simp [map_mul, Complex.conj_ofReal]
  have hGc : ContinuousOn G K.rect := hGL.continuousOn
  have h2 := height_side_sum (dFr := L.secondModeOf n x i 2 0) hK hL hW hGc cf (v := K.z₂) (o := K.z₁) (Or.inr rfl)
    (by ring) (hGv K.z₂ ⟨hz.2.le, le_rfl⟩)
  have h1 := height_side_sum (dFr := L.secondModeOf n x i 2 0) hK hL hW hGc cf (v := K.z₁) (o := K.z₂) (Or.inl rfl)
    (by ring) (hGv K.z₁ ⟨le_rfl, hz.2.le⟩)
  rw [hrect] at h1 h2
  rw [hrect, hE, h2, h1, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rcases hL.layout.segment_on_side s with ⟨hrad, _⟩ | ⟨hnr, hlev, _, _⟩
  · have hrad' : (L.segment s).radial = true := hrad
    simp [hrad']
  · have hnr' : (L.segment s).radial = false := by simpa using hnr
    rcases hlev with h | h
    · simp [hnr', h, hz.2.ne]
    · simp [hnr', h, hz.2.ne']

theorem trace_coef {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (_hα1 : 1 < α) (_hα2 : α < 5 / 4) (_hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (_hx : IsAdmissible c x) (ha : a ∈ R.rowSet) (n : ℤ) (s : Fin L.segCount) (i : Fin 3) (g : ℝ → ℂ)
    (hg : ∀ p ∈ K.rect, ((L.segment s).radial → p.1 = (L.segment s).level → rowModeVec c a n p i = g p.2) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level → rowModeVec c a n p i = g p.1))
    (d : ℕ) :
    segmentTrace (L.segment s) (fun p => rowModeVec c a n p i) d =
      ∫ t in Set.Icc (L.segment s).lo (L.segment s).hi, g t * (((L.segment s).test d t : ℝ) : ℂ) := by
  have hbox := hD.box
  have hr := hbox.r_order
  have hz := hbox.z_order
  have hoth := hL.layout.segment_other_in_box s
  unfold segmentTrace FaceSegment.moment
  rcases hL.layout.segment_on_side s with ⟨hrad, hlev, hlo, hhi, _⟩ | ⟨hrad, hlev, hlo, hhi⟩
  · have ho := hoth.1 hrad
    simp only [hrad, ite_true]
    obtain ⟨C, hC⟩ := Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_row_slope hD hR ha n i
    have hmm : min (L.segment s).level (L.segment s).other = K.r₁ ∧
        max (L.segment s).level (L.segment s).other = K.r₂ := by
      rw [ho]
      rcases hlev with h | h <;> rw [h] <;> constructor <;> simp [min_def, max_def] <;> intros <;> linarith
    have hsub : Icc (min (L.segment s).level (L.segment s).other)
        (max (L.segment s).level (L.segment s).other) ×ˢ
        Icc (L.segment s).lo (L.segment s).hi ⊆ K.rect := by
      rw [hmm.1, hmm.2]
      exact prod_mono subset_rfl (Icc_subset_Icc hlo hhi)
    have hne : (L.segment s).level ≠ (L.segment s).other := by
      rw [ho]; rcases hlev with h | h <;> rw [h] <;> intro e <;> linarith
    rw [Breakdown.FracInternal.LayoutRowPressureBoundary.radial_strip_trace hne (hC.mono hsub) (CellCert.CellFormula.test_continuous _ d)]
    refine setIntegral_congr_fun measurableSet_Icc (fun z hz' => ?_)
    have hp : ((L.segment s).level, z) ∈ K.rect := by
      refine ⟨?_, Icc_subset_Icc hlo hhi hz'⟩
      rcases hlev with h | h <;> rw [h] <;> constructor <;> linarith
    rw [(hg _ hp).1 hrad rfl]
  · have ho := hoth.2 hrad
    simp only [hrad, ite_false, Bool.false_eq_true]
    obtain ⟨C, hC⟩ := Breakdown.FracInternal.LayoutRowPressureBoundaryParts.lp_row_slope hD hR ha n i
    have hmm : min (L.segment s).level (L.segment s).other = K.z₁ ∧
        max (L.segment s).level (L.segment s).other = K.z₂ := by
      rw [ho]
      rcases hlev with h | h <;> rw [h] <;> constructor <;> simp [min_def, max_def] <;> intros <;> linarith
    have hsub : Icc (L.segment s).lo (L.segment s).hi ×ˢ
        Icc (min (L.segment s).level (L.segment s).other)
          (max (L.segment s).level (L.segment s).other) ⊆ K.rect := by
      rw [hmm.1, hmm.2]
      exact prod_mono (Icc_subset_Icc hlo hhi) subset_rfl
    have hne : (L.segment s).level ≠ (L.segment s).other := by
      rw [ho]; rcases hlev with h | h <;> rw [h] <;> intro e <;> linarith
    rw [Breakdown.FracInternal.LayoutRowPressureBoundary.height_strip_trace hne (hC.mono hsub) (CellCert.CellFormula.test_continuous _ d)]
    refine setIntegral_congr_fun measurableSet_Icc (fun r hr' => ?_)
    have hp : (r, (L.segment s).level) ∈ K.rect := by
      refine ⟨Icc_subset_Icc hlo hhi hr', ?_⟩
      rcases hlev with h | h <;> rw [h] <;> constructor <;> linarith
    rw [(hg _ hp).2 hrad rfl]

theorem mode_parts_identity {α : ℝ} {k N slots : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars}
    {B : CellBases} {Cl : CellClasses} {R : CellRows N slots k} {L : CellLayout} {x : FieldTuple k} {a : Fin N}
    (hα1 : 1 < α) (hα2 : α < 5 / 4) (hc : IsFormData α c) (hD : IsCellData α c K S B Cl R)
    (hR : IsRowShape c K S R) (hL : IsPressureLayout c K S B L) (hx : IsAdmissible c x) (ha : a ∈ R.rowSet)
    (hseg : ∀ a ∈ R.rowSet, ∀ s n i, ∃ P : ℝ → ℂ, (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, P t = ∑ d, cf d * ((L.segment s).test d t : ℂ)) ∧
      ∀ p ∈ K.rect, ((L.segment s).radial → p.1 = (L.segment s).level → rowModeVec c a n p i = P p.2) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level → rowModeVec c a n p i = P p.1))
    (n : ℤ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) *
        pairC (modeVec c.order n (fun y => secondTrace (x.2.2.1 y)) p.1 p.2) (rowModeVec c a n p)) K.rect ∧
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ a' : Fin 3, ∑ b' : Fin 3,
        gradMode c.order n x.2.1 a' b' p * (starRingEnd ℂ) (rowModeGrad c a n p a' b')) K.rect ∧
    -((c.splitVisc : ℂ) * ∫ p in K.rect, (p.1 : ℂ) *
        pairC (modeVec c.order n (fun y => secondTrace (x.2.2.1 y)) p.1 p.2) (rowModeVec c a n p)) =
      (c.splitVisc : ℂ) * (∫ p in K.rect, (p.1 : ℂ) * ∑ a' : Fin 3, ∑ b' : Fin 3,
        gradMode c.order n x.2.1 a' b' p * (starRingEnd ℂ) (rowModeGrad c a n p a' b')) +
      ∑ s : Fin L.segCount, ∑ a' : Fin 3, ∑ d : Fin (L.degSide + 1), gradSideRowCoef c L a n s a' d *
        (if (L.segment s).radial then
          (L.segment s).moment true (L.gradModeOf n x a' 0) (L.secondModeOf n x a' 0 0) (L.secondModeOf n x a' 0 2) d
        else (L.segment s).moment true (L.gradModeOf n x a' 2) (L.secondModeOf n x a' 2 0) (L.secondModeOf n x a' 2 2) d) := by
  choose P hPcf hPtr using fun s (i : Fin 3) => hseg a ha s n i
  choose cf hcf using hPcf
  have htr : ∀ i : Fin 3, ∀ s, ∀ p ∈ K.rect,
      ((L.segment s).radial → p.1 = (L.segment s).level →
          rowModeVec c a n p i = ∑ d, cf s i d * ((L.segment s).test d p.2 : ℂ)) ∧
        (¬ (L.segment s).radial → p.2 = (L.segment s).level →
          rowModeVec c a n p i = ∑ d, cf s i d * ((L.segment s).test d p.1 : ℂ)) := by
    intro i s p hp
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [(hPtr s i p hp).1 h1 h2, hcf s i]
    · rw [(hPtr s i p hp).2 h1 h2, hcf s i]
  have hcoef : ∀ s i (d : Fin (L.degSide + 1)), gradSideRowCoef c L a n s i d =
      -(c.splitVisc : ℂ) * edgeSign (L.segment s).level (L.segment s).other *
        (if (L.segment s).radial then ((L.segment s).level : ℂ) else 1) * (starRingEnd ℂ) (cf s i d) := by
    intro s i d
    unfold gradSideRowCoef
    rw [trace_coef hα1 hα2 hc hD hR hL hx ha n s i (P s i) (hPtr s i) d]
    have hP : P s i = fun t => ∑ d', cf s i d' * (((L.segment s).test d' t : ℝ) : ℂ) := funext (hcf s i)
    rw [hP, CellCert.CellFormula.coef_of_trace (L.segment s) (L.degSide + 1)
      (fun d d' hd hd' => hL.layout.segment_orthonormal s d d' (by omega) (by omega)) (cf s i) d]
  obtain ⟨hI0, hI1⟩ := volume_integrable hα1 hα2 hc hD hR hL hx ha n
  have hrad := fun i => radial_side hα1 hα2 hc hD hR hL hx ha n i (fun s => cf s i) (htr i)
  have hht := fun i => height_side hα1 hα2 hc hD hR hL hx ha n i (fun s => cf s i) (htr i)
  have hpt := pointwise_split hα1 hα2 hc hD hR hL hx ha n
  refine ⟨hI0, hI1, ?_⟩
  have hsum : (∫ p in K.rect, (p.1 : ℂ) * pairC (modeVec c.order n (fun y => secondTrace (x.2.2.1 y)) p.1 p.2) (rowModeVec c a n p)) + (∫ p in K.rect, (p.1 : ℂ) * ∑ a' : Fin 3, ∑ b' : Fin 3, gradMode c.order n x.2.1 a' b' p * (starRingEnd ℂ) (rowModeGrad c a n p a' b')) =
      ∑ i : Fin 3, ((∑ s : Fin L.segCount, ∑ d : Fin (L.degSide + 1), (if (L.segment s).radial then
        edgeSign (L.segment s).level (L.segment s).other * ((L.segment s).level : ℂ) * (starRingEnd ℂ) (cf s i d) *
          (L.segment s).moment true (L.gradModeOf n x i 0) (L.secondModeOf n x i 0 0) (L.secondModeOf n x i 0 2) d else 0)) +
        ∑ s : Fin L.segCount, ∑ d : Fin (L.degSide + 1), (if (L.segment s).radial then 0 else
        edgeSign (L.segment s).level (L.segment s).other * (starRingEnd ℂ) (cf s i d) * (L.segment s).moment true (L.gradModeOf n x i 2) (L.secondModeOf n x i 2 0) (L.secondModeOf n x i 2 2) d)) := by
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun p : ℝ × ℝ => ((p.1 : ℂ) * L.secondModeOf n x i 0 0 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 0 p * (starRingEnd ℂ) (CellBox.radialDeriv (fun q => (q.1 : ℂ) * rowModeVec c a n q i) p)) + ((p.1 : ℂ) * L.secondModeOf n x i 2 2 p * (starRingEnd ℂ) (rowModeVec c a n p i) +
        L.gradModeOf n x i 2 p * (starRingEnd ℂ) ((p.1 : ℂ) * CellBox.heightDeriv (fun q => rowModeVec c a n q i) p)))
        (volume.restrict K.rect) := fun i _ => (hrad i).1.add (hht i).1
    rw [← integral_add hI0 hI1, integral_congr_ae hpt, integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (hrad i).1 (hht i).1, (hrad i).2, (hht i).2]
  simp_rw [hcoef]
  have hB : ∑ s : Fin L.segCount, ∑ i : Fin 3, ∑ d : Fin (L.degSide + 1),
      -(c.splitVisc : ℂ) * edgeSign (L.segment s).level (L.segment s).other *
        (if (L.segment s).radial then ((L.segment s).level : ℂ) else 1) * (starRingEnd ℂ) (cf s i d) *
        (if (L.segment s).radial then (L.segment s).moment true (L.gradModeOf n x i 0) (L.secondModeOf n x i 0 0) (L.secondModeOf n x i 0 2) d else (L.segment s).moment true (L.gradModeOf n x i 2) (L.secondModeOf n x i 2 0) (L.secondModeOf n x i 2 2) d) =
      -(c.splitVisc : ℂ) * ∑ i : Fin 3, ((∑ s : Fin L.segCount, ∑ d : Fin (L.degSide + 1), (if (L.segment s).radial then
        edgeSign (L.segment s).level (L.segment s).other * ((L.segment s).level : ℂ) * (starRingEnd ℂ) (cf s i d) *
          (L.segment s).moment true (L.gradModeOf n x i 0) (L.secondModeOf n x i 0 0) (L.secondModeOf n x i 0 2) d else 0)) +
        ∑ s : Fin L.segCount, ∑ d : Fin (L.degSide + 1), (if (L.segment s).radial then 0 else
        edgeSign (L.segment s).level (L.segment s).other * (starRingEnd ℂ) (cf s i d) * (L.segment s).moment true (L.gradModeOf n x i 2) (L.secondModeOf n x i 2 0) (L.secondModeOf n x i 2 2) d)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [hB, ← hsum]
  ring

theorem trace_of_zero {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {L : CellLayout} (hK : IsCellBox K) (hL : IsCellLayout c K S B L) {f : ℝ × ℝ → ℂ}
    (hf : ∀ p ∈ K.rect, f p = 0) (s : Fin L.segCount) (d : ℕ) :
    segmentTrace (L.segment s) f d = 0 := by
  have hr := hK.r_order
  have hz := hK.z_order
  have hoth := hL.segment_other_in_box s
  have hIoo : ∀ p : ℝ × ℝ, p.1 ∈ Ioo K.r₁ K.r₂ → p.2 ∈ Ioo K.z₁ K.z₂ →
      f p = 0 ∧ CellBox.radialDeriv f p = 0 ∧ CellBox.heightDeriv f p = 0 := by
    intro p h1 h2
    refine ⟨hf p ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, ?_, ?_⟩
    · unfold CellBox.radialDeriv
      have hev : (fun r : ℝ => f (r, p.2)) =ᶠ[nhds p.1] fun _ => (0 : ℂ) := by
        filter_upwards [Ioo_mem_nhds h1.1 h1.2] with r hr'
        exact hf _ ⟨Ioo_subset_Icc_self hr', Ioo_subset_Icc_self h2⟩
      rw [hev.deriv_eq]
      simp
    · unfold CellBox.heightDeriv
      have hev : (fun z : ℝ => f (p.1, z)) =ᶠ[nhds p.2] fun _ => (0 : ℂ) := by
        filter_upwards [Ioo_mem_nhds h2.1 h2.2] with z hz'
        exact hf _ ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self hz'⟩
      rw [hev.deriv_eq]
      simp
  have hnull : ∀ a b c' d' : ℝ, (Ioo a b ×ˢ Ioo c' d' : Set (ℝ × ℝ)) =ᵐ[volume] Icc a b ×ˢ Icc c' d' := by
    intro a b c' d'
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  unfold segmentTrace FaceSegment.moment
  rcases hL.segment_on_side s with ⟨hrad, hlev, hlo, hhi, _⟩ | ⟨hrad, hlev, hlo, hhi⟩
  · have ho := hoth.1 hrad
    have hmm : min (L.segment s).level (L.segment s).other = K.r₁ ∧
        max (L.segment s).level (L.segment s).other = K.r₂ := by
      rw [ho]
      rcases hlev with h | h <;> rw [h] <;> constructor <;> simp [min_def, max_def] <;> intros <;> linarith
    simp only [hrad, ite_true, radialStripMoment, hmm.1, hmm.2]
    rw [← setIntegral_congr_set (hnull _ _ _ _), setIntegral_eq_zero_of_forall_eq_zero (fun p hp => ?_), mul_zero]
    obtain ⟨h0, h1, _⟩ := hIoo p hp.1 ⟨lt_of_le_of_lt hlo hp.2.1, lt_of_lt_of_le hp.2.2 hhi⟩
    rw [h0, h1]
    simp
  · have ho := hoth.2 hrad
    have hmm : min (L.segment s).level (L.segment s).other = K.z₁ ∧
        max (L.segment s).level (L.segment s).other = K.z₂ := by
      rw [ho]
      rcases hlev with h | h <;> rw [h] <;> constructor <;> simp [min_def, max_def] <;> intros <;> linarith
    simp only [hrad, Bool.false_eq_true, ite_false, heightStripMoment, hmm.1, hmm.2]
    rw [← setIntegral_congr_set (hnull _ _ _ _), setIntegral_eq_zero_of_forall_eq_zero (fun p hp => ?_), mul_zero]
    obtain ⟨h0, _, h2⟩ := hIoo p ⟨lt_of_le_of_lt hlo hp.1.1, lt_of_lt_of_le hp.1.2 hhi⟩ hp.2
    rw [h0, h2]
    simp

end Breakdown.FracInternal.LayoutRowViscousSides
