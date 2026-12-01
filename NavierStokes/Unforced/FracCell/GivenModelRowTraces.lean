/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenModelDefs
public import NavierStokes.Unforced.FracCell.GivenModelMixClauses
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# Traces of the row modes on the faces of a cell are combinations of the test polynomials

## Motivation

The row value formula of a cell layout expresses the pairing of a field with a row through
moments of the field on segments of the faces of the cell. For this the angular modes of the
row, restricted to a face, must be combinations of the test polynomials of the segments. This
module proves that for rows given by row data. It serves the analogue with fractional
dissipation (question `unforced`), in the step from the cell system to the data of one cell
(two hypotheses of the row value formula).

## The idea

A row is `Σ_b mix(a, b) T_b`, where the test field `T_b` has, in the cylindrical frame, the
components `Re (P_{b,i}(r, |z|) e^{i h_b m θ})` with polynomials `P_{b,i}` of degree at most
`RD.degree` in each variable. The matrix `mix` couples only rows of the same cell and the
same harmonic `h`. So on the rectangle of the cell the row has the components
`Re (P_i(r, z) e^{i h m θ})` with `P_i = Σ_b mix(a, b) P_{b,i}`. Its mode of index `n` is
`P_i / 2` if `(h - n) m = 0`, plus `conj P_i / 2` if `(h + n) m = 0`, and zero otherwise.
On a face `r = const` this is a polynomial in `z` of degree at most `RD.degree`, on a face
`z = const` a polynomial in `r`. The test polynomials of a segment have nonzero leading
coefficients, so the first `D` of them span the polynomials of degree less than `D`. For the
normal component (radial on a face `r = const`, axial on a face `z = const`) the row data
have no top coefficient in the variable along the face (`normal_degree`), which lowers the
degree by one.

## Main results

* **all** `Breakdown.CellCert.GivenModel.rowTraces_of`: for cell data `c`, a valid mesh `M`,
  valid row data `RD`, a cell `K₀` with rows `R` (`IsRowsInstance`), a pressure layout `L` of
  the box and `RD.degree ≤ L.degSide`: for every row `a ∈ R.rowSet`, segment `s`, mode `n`
  and component `i` there is a combination `Pl` of the first `L.degSide + 1` test polynomials
  of the segment with `rowModeVec c a n p i = Pl p.2` on the line `p.1 = level` of a radial
  segment, and `= Pl p.1` on the line `p.2 = level` otherwise.
* **all** `Breakdown.CellCert.GivenModel.rowNormalTraces_of`: under the same hypotheses, for
  every pressure segment `s` and mode `n` the normal component (index `0` on a radial
  segment, index `2` otherwise) is on that line a combination of the first `L.degSide` test
  polynomials of the pressure segment.

The module has 24 private lemmas: the frame components of a row on a circle, the value of
its modes, and the span of the test polynomials.

## Relations

The module uses `Breakdown.CellCert.GivenModel.mix_clauses` of
`NavierStokes.Unforced.FracCell.GivenModelMixClauses`. `NavierStokes.Unforced.FracCell.FinalChain`
uses the two theorems to close `Breakdown.CellCert.FinalCellSystem.RowTracesOfStatement` and
`Breakdown.CellCert.FinalCellSystem.RowNormalTracesOfStatement`
(`NavierStokes.Unforced.FracCell.CellSystemFinalDefs`). These are the two hypotheses on traces
in `Breakdown.CellCert.CellFormula.LayoutRowValueStatement`.

## What stays open

Nothing inside the module. The validity of the mesh, of the row data and of the layout, and
the inequality `RD.degree ≤ L.degSide`, are hypotheses that the cell system condition states.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenModel

open SteadyCert CellAnalysis CellFormula

private theorem rt_row_frame {k N slots : ℕ} (c : FracCellData k N) (M : CellMesh) (RD : RowData M N)
    (K₀ : Fin M.cellCount) (R : CellRows N slots k) (hM : IsCellMesh M) (hR : IsRowData RD c.order c.rowMax)
    (hI : IsRowsInstance c M RD K₀ R) (a : Fin N) (ha : a ∈ R.rowSet) (p : ℝ × ℝ) (hp : p ∈ (M.box K₀).rect)
    (θ : ℝ) (i : Fin 3) :
    frameVec θ (c.row a (cylPoint p.1 θ p.2)) i =
      (rowProfileSum RD a i p * Complex.exp ((azimuth c.order (RD.harmonic a : ℤ) * θ : ℝ) * Complex.I)).re := by
  have hK0 : RD.cell a = K₀ := (hI.rowSet_eq a).1 ha
  rw [hI.row_eq]
  unfold RowData.rowField rowProfileSum
  rw [CellAnalysis.rs_frameVec_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : RD.mix a b = 0
  · simp [hab]
  · obtain ⟨hc, hh⟩ := rt_mix_support RD hR a b hab
    have hcb : RD.cell b = K₀ := hc ▸ hK0
    have hpb : p ∈ (M.box (RD.cell b)).rect := hcb ▸ hp
    have hax : p.1 = 0 → RD.harmonic b = 0 ∧ ∀ l, RD.profile b 0 0 l = 0 ∧ RD.profile b 1 0 l = 0 := by
      intro h0
      have hr1 : (M.box (RD.cell b)).r₁ = 0 :=
        le_antisymm (h0 ▸ hpb.1.1) (hM.boxes (RD.cell b)).r_order.1
      exact ⟨hR.axis_zeroMode b hr1, hR.axis_regular b hr1⟩
    rw [rs_term_frame RD c.order b (hM.boxes _) p hpb hax θ i, hh, mul_assoc, Complex.re_ofReal_mul]

private theorem rt_mode_val (m : ℕ) (n : ℤ) (β : ℕ) (E : ℂ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
      (((E * Complex.exp ((azimuth m (β : ℤ) * θ : ℝ) * Complex.I)).re : ℝ) : ℂ) =
      (if ((β : ℤ) - n) * m = 0 then (1 / 2 : ℂ) else 0) * E +
        (if (-((β : ℤ) + n)) * m = 0 then (1 / 2 : ℂ) else 0) * (starRingEnd ℂ) E := by
  simp only [CellAnalysis.rs_mode_key]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I_mul, integral_exp_int_mul_I_mul]
  · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    split_ifs <;> field_simp <;> ring
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

private theorem rt_mode_formula {k N slots : ℕ} (c : FracCellData k N) (M : CellMesh) (RD : RowData M N)
    (K₀ : Fin M.cellCount) (R : CellRows N slots k) (hM : IsCellMesh M) (hR : IsRowData RD c.order c.rowMax)
    (hI : IsRowsInstance c M RD K₀ R) (a : Fin N) (ha : a ∈ R.rowSet) (n : ℤ) (i : Fin 3)
    (p : ℝ × ℝ) (hp : p ∈ (M.box K₀).rect) :
    rowModeVec c a n p i =
      (if ((RD.harmonic a : ℤ) - n) * c.order = 0 then (1 / 2 : ℂ) else 0) * rowProfileSum RD a i p +
        (if (-((RD.harmonic a : ℤ) + n)) * c.order = 0 then (1 / 2 : ℂ) else 0) *
          (starRingEnd ℂ) (rowProfileSum RD a i p) := by
  have key : ∀ θ, frameVec θ (c.row a (cylPoint p.1 θ p.2)) i =
      (rowProfileSum RD a i p * Complex.exp ((azimuth c.order (RD.harmonic a : ℤ) * θ : ℝ) * Complex.I)).re :=
    fun θ => rt_row_frame c M RD K₀ R hM hR hI a ha p hp θ i
  simp only [rowModeVec, modeVec, key]
  exact rt_mode_val c.order n (RD.harmonic a) _

private theorem rt_eval_fixR {d : ℕ} (P : CellPoly d) (r z : ℝ) :
    evalPoly P r z = ∑ l : Fin (d + 1), (∑ j, P j l * (r : ℂ) ^ (j : ℕ)) * (z : ℂ) ^ (l : ℕ) := by
  unfold evalPoly
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]

private theorem rt_eval_fixZ {d : ℕ} (P : CellPoly d) (r z : ℝ) :
    evalPoly P r z = ∑ j : Fin (d + 1), (∑ l, P j l * (z : ℂ) ^ (l : ℕ)) * (r : ℂ) ^ (j : ℕ) := by
  unfold evalPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem rt_lin {d N : ℕ} (α β : ℂ) (μ : Fin N → ℂ) (g : Fin N → Fin (d + 1) → ℂ) (t : ℝ) :
    α * (∑ b, μ b * ∑ l, g b l * (t : ℂ) ^ (l : ℕ)) + β * (starRingEnd ℂ) (∑ b, μ b * ∑ l, g b l * (t : ℂ) ^ (l : ℕ)) =
      ∑ l, (α * (∑ b, μ b * g b l) + β * (starRingEnd ℂ) (∑ b, μ b * g b l)) * (t : ℂ) ^ (l : ℕ) := by
  have h1 : (∑ b, μ b * ∑ l, g b l * (t : ℂ) ^ (l : ℕ)) = ∑ l, (∑ b, μ b * g b l) * (t : ℂ) ^ (l : ℕ) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  have h2 : (starRingEnd ℂ) (∑ l, (∑ b, μ b * g b l) * (t : ℂ) ^ (l : ℕ)) =
      ∑ l, (starRingEnd ℂ) (∑ b, μ b * g b l) * (t : ℂ) ^ (l : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, Complex.conj_ofReal]
  rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private def rt_ext {d : ℕ} (g : Fin (d + 1) → ℂ) (i : ℕ) : ℂ := if h : i < d + 1 then g ⟨i, h⟩ else 0

private theorem rt_pad {d : ℕ} (g : Fin (d + 1) → ℂ) (D : ℕ) (hg : ∀ l : Fin (d + 1), D ≤ (l : ℕ) → g l = 0)
    (t : ℂ) : ∑ l, g l * t ^ (l : ℕ) = ∑ i ∈ Finset.range D, rt_ext g i * t ^ i := by
  have e1 : ∑ l, g l * t ^ (l : ℕ) = ∑ i ∈ Finset.range (d + 1), rt_ext g i * t ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => rt_ext g i * t ^ i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [rt_ext, l.is_lt]
  have hz : ∀ i, d + 1 ≤ i → rt_ext g i = 0 := fun i hi => by simp [rt_ext, not_lt.2 hi]
  have hz' : ∀ i, D ≤ i → rt_ext g i = 0 := fun i hi => by
    unfold rt_ext
    split_ifs with h
    · exact hg ⟨i, h⟩ hi
    · rfl
  have s1 : ∑ i ∈ Finset.range (d + 1), rt_ext g i * t ^ i = ∑ i ∈ Finset.range (d + 1 + D), rt_ext g i * t ^ i :=
    Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => by
      rw [hz i (by simpa using hi), zero_mul]
  have s2 : ∑ i ∈ Finset.range D, rt_ext g i * t ^ i = ∑ i ∈ Finset.range (d + 1 + D), rt_ext g i * t ^ i :=
    Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => by
      rw [hz' i (by simpa using hi), zero_mul]
  rw [e1, s1, s2]

private theorem rt_span (S : FaceSegment) (hS : ∀ d, S.testCoef d d ≠ 0) :
    ∀ (D : ℕ) (c : ℕ → ℂ), ∃ cf : ℕ → ℂ, ∀ t : ℝ,
      ∑ i ∈ Finset.range D, c i * (t : ℂ) ^ i = ∑ d ∈ Finset.range D, cf d * ((S.test d t : ℝ) : ℂ) := by
  intro D
  induction D with
  | zero => intro c; exact ⟨0, fun t => by simp⟩
  | succ D ih =>
    intro c
    obtain ⟨cf, hcf⟩ := ih (fun i => c i - c D / (S.testCoef D D : ℂ) * (S.testCoef D i : ℂ))
    refine ⟨fun d => if d = D then c D / (S.testCoef D D : ℂ) else cf d, fun t => ?_⟩
    have hT : ((S.test D t : ℝ) : ℂ) = ∑ i ∈ Finset.range D, (S.testCoef D i : ℂ) * (t : ℂ) ^ i +
        (S.testCoef D D : ℂ) * (t : ℂ) ^ D := by
      simp [FaceSegment.test, Finset.sum_range_succ]
    have hne : (S.testCoef D D : ℂ) ≠ 0 := by exact_mod_cast hS D
    have hκ : c D / (S.testCoef D D : ℂ) * (S.testCoef D D : ℂ) = c D := by
      field_simp
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    beta_reduce
    rw [ite_eq_left rfl]
    have hrest : ∑ d ∈ Finset.range D, (if d = D then c D / (S.testCoef D D : ℂ) else cf d) * ((S.test d t : ℝ) : ℂ) =
        ∑ d ∈ Finset.range D, cf d * ((S.test d t : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun d hd => by rw [ite_eq_right (Finset.mem_range.1 hd).ne]
    rw [hrest, ← hcf t, hT]
    have hsplit : ∑ i ∈ Finset.range D, (c i - c D / (S.testCoef D D : ℂ) * (S.testCoef D i : ℂ)) * (t : ℂ) ^ i =
        ∑ i ∈ Finset.range D, c i * (t : ℂ) ^ i -
          c D / (S.testCoef D D : ℂ) * ∑ i ∈ Finset.range D, (S.testCoef D i : ℂ) * (t : ℂ) ^ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    linear_combination (-(t : ℂ) ^ D) * hκ

theorem rowTraces_of {k N slots : ℕ} (c : FracCellData k N) (M : CellMesh) (RD : RowData M N)
    (K₀ : Fin M.cellCount) (R : CellRows N slots k) (hM : IsCellMesh M) (hR : IsRowData RD c.order c.rowMax)
    (hI : IsRowsInstance c M RD K₀ R) (S : CellScalars) (B : CellBases) (L : CellLayout)
    (hL : IsPressureLayout c (M.box K₀) S B L) (hq : RD.degree ≤ L.degSide) :
    ∀ a ∈ R.rowSet, ∀ s n i, ∃ Pl : ℝ → ℂ,
      (∃ cf : Fin (L.degSide + 1) → ℂ, ∀ t, Pl t = ∑ d, cf d * ((L.segment s).test d t : ℂ)) ∧
        ∀ p ∈ (M.box K₀).rect, ((L.segment s).radial → p.1 = (L.segment s).level → CellFormula.rowModeVec c a n p i = Pl p.2) ∧
          (¬ (L.segment s).radial → p.2 = (L.segment s).level → CellFormula.rowModeVec c a n p i = Pl p.1) := by
  intro a ha s n i
  have hlead : ∀ d, (L.segment s).testCoef d d ≠ 0 := (hL.layout.segment_valid s).test_leading
  have hpad : ∀ l : Fin (RD.degree + 1), L.degSide + 1 ≤ (l : ℕ) → False := fun l hl => by
    have := l.is_lt
    omega
  by_cases hrad : (L.segment s).radial = true
  · obtain ⟨cf, hcf⟩ := rt_span _ hlead (L.degSide + 1)
      (rt_ext (fun l : Fin (RD.degree + 1) =>
        (if ((RD.harmonic a : ℤ) - n) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (∑ b, (RD.mix a b : ℂ) * ∑ j, RD.profile b i j l * ((L.segment s).level : ℂ) ^ (j : ℕ)) +
          (if (-((RD.harmonic a : ℤ) + n)) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (starRingEnd ℂ) (∑ b, (RD.mix a b : ℂ) * ∑ j, RD.profile b i j l * ((L.segment s).level : ℂ) ^ (j : ℕ))))
    refine ⟨fun t => ∑ d ∈ Finset.range (L.degSide + 1), cf d * (((L.segment s).test d t : ℝ) : ℂ),
      ⟨fun d => cf d, fun t => (Fin.sum_univ_eq_sum_range (fun d => cf d * (((L.segment s).test d t : ℝ) : ℂ)) _).symm⟩,
      fun p hp => ⟨fun _ hp1 => ?_, fun h => absurd hrad h⟩⟩
    show _ = ∑ d ∈ Finset.range (L.degSide + 1), cf d * (((L.segment s).test d p.2 : ℝ) : ℂ)
    rw [rt_mode_formula c M RD K₀ R hM hR hI a ha n i p hp, ← hcf, ← rt_pad _ _ (fun l hl => (hpad l hl).elim)]
    unfold rowProfileSum
    simp only [rt_eval_fixR, hp1]
    exact rt_lin _ _ _ _ _
  · obtain ⟨cf, hcf⟩ := rt_span _ hlead (L.degSide + 1)
      (rt_ext (fun j : Fin (RD.degree + 1) =>
        (if ((RD.harmonic a : ℤ) - n) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (∑ b, (RD.mix a b : ℂ) * ∑ l, RD.profile b i j l * ((L.segment s).level : ℂ) ^ (l : ℕ)) +
          (if (-((RD.harmonic a : ℤ) + n)) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (starRingEnd ℂ) (∑ b, (RD.mix a b : ℂ) * ∑ l, RD.profile b i j l * ((L.segment s).level : ℂ) ^ (l : ℕ))))
    refine ⟨fun t => ∑ d ∈ Finset.range (L.degSide + 1), cf d * (((L.segment s).test d t : ℝ) : ℂ),
      ⟨fun d => cf d, fun t => (Fin.sum_univ_eq_sum_range (fun d => cf d * (((L.segment s).test d t : ℝ) : ℂ)) _).symm⟩,
      fun p hp => ⟨fun h => absurd h hrad, fun _ hp2 => ?_⟩⟩
    show _ = ∑ d ∈ Finset.range (L.degSide + 1), cf d * (((L.segment s).test d p.1 : ℝ) : ℂ)
    rw [rt_mode_formula c M RD K₀ R hM hR hI a ha n i p hp, ← hcf, ← rt_pad _ _ (fun l hl => (hpad l hl).elim)]
    unfold rowProfileSum
    simp only [rt_eval_fixZ, hp2]
    exact rt_lin _ _ _ _ _

theorem rowNormalTraces_of {k N slots : ℕ} (c : FracCellData k N) (M : CellMesh) (RD : RowData M N)
    (K₀ : Fin M.cellCount) (R : CellRows N slots k) (hM : IsCellMesh M) (hR : IsRowData RD c.order c.rowMax)
    (hI : IsRowsInstance c M RD K₀ R) (S : CellScalars) (B : CellBases) (L : CellLayout)
    (hL : IsPressureLayout c (M.box K₀) S B L) (hq : RD.degree ≤ L.degSide) :
    ∀ a ∈ R.rowSet, ∀ s n, ∃ Pl : ℝ → ℂ,
      (∃ cf : Fin L.degSide → ℂ, ∀ t, Pl t = ∑ d, cf d * ((L.presSegment s).test d t : ℂ)) ∧
        ∀ p ∈ (M.box K₀).rect, ((L.presSegment s).radial → p.1 = (L.presSegment s).level →
            CellFormula.rowModeVec c a n p 0 = Pl p.2) ∧
          (¬ (L.presSegment s).radial → p.2 = (L.presSegment s).level → CellFormula.rowModeVec c a n p 2 = Pl p.1) := by
  intro a ha s n
  have hlead : ∀ d, (L.presSegment s).testCoef d d ≠ 0 := (hL.layout.presSegment_valid s).test_leading
  have hlast : ∀ l : Fin (RD.degree + 1), L.degSide ≤ (l : ℕ) → l = Fin.last RD.degree := fun l hl => by
    have := l.is_lt
    ext
    simp only [Fin.val_last]
    omega
  by_cases hrad : (L.presSegment s).radial = true
  · obtain ⟨cf, hcf⟩ := rt_span _ hlead L.degSide
      (rt_ext (fun l : Fin (RD.degree + 1) =>
        (if ((RD.harmonic a : ℤ) - n) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (∑ b, (RD.mix a b : ℂ) * ∑ j, RD.profile b 0 j l * ((L.presSegment s).level : ℂ) ^ (j : ℕ)) +
          (if (-((RD.harmonic a : ℤ) + n)) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (starRingEnd ℂ) (∑ b, (RD.mix a b : ℂ) * ∑ j, RD.profile b 0 j l * ((L.presSegment s).level : ℂ) ^ (j : ℕ))))
    refine ⟨fun t => ∑ d ∈ Finset.range L.degSide, cf d * (((L.presSegment s).test d t : ℝ) : ℂ),
      ⟨fun d => cf d, fun t => (Fin.sum_univ_eq_sum_range (fun d => cf d * (((L.presSegment s).test d t : ℝ) : ℂ)) _).symm⟩,
      fun p hp => ⟨fun _ hp1 => ?_, fun h => absurd hrad h⟩⟩
    show _ = ∑ d ∈ Finset.range L.degSide, cf d * (((L.presSegment s).test d p.2 : ℝ) : ℂ)
    rw [rt_mode_formula c M RD K₀ R hM hR hI a ha n 0 p hp, ← hcf, ← rt_pad _ _ (fun l hl => by
      rw [hlast l hl]
      simp [(hR.normal_degree _ _).1])]
    unfold rowProfileSum
    simp only [rt_eval_fixR, hp1]
    exact rt_lin _ _ _ _ _
  · obtain ⟨cf, hcf⟩ := rt_span _ hlead L.degSide
      (rt_ext (fun j : Fin (RD.degree + 1) =>
        (if ((RD.harmonic a : ℤ) - n) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (∑ b, (RD.mix a b : ℂ) * ∑ l, RD.profile b 2 j l * ((L.presSegment s).level : ℂ) ^ (l : ℕ)) +
          (if (-((RD.harmonic a : ℤ) + n)) * c.order = 0 then (1 / 2 : ℂ) else 0) *
            (starRingEnd ℂ) (∑ b, (RD.mix a b : ℂ) * ∑ l, RD.profile b 2 j l * ((L.presSegment s).level : ℂ) ^ (l : ℕ))))
    refine ⟨fun t => ∑ d ∈ Finset.range L.degSide, cf d * (((L.presSegment s).test d t : ℝ) : ℂ),
      ⟨fun d => cf d, fun t => (Fin.sum_univ_eq_sum_range (fun d => cf d * (((L.presSegment s).test d t : ℝ) : ℂ)) _).symm⟩,
      fun p hp => ⟨fun h => absurd h hrad, fun _ hp2 => ?_⟩⟩
    show _ = ∑ d ∈ Finset.range L.degSide, cf d * (((L.presSegment s).test d p.1 : ℝ) : ℂ)
    rw [rt_mode_formula c M RD K₀ R hM hR hI a ha n 2 p hp, ← hcf, ← rt_pad _ _ (fun l hl => by
      rw [hlast l hl]
      simp [(hR.normal_degree _ _).2])]
    unfold rowProfileSum
    simp only [rt_eval_fixZ, hp2]
    exact rt_lin _ _ _ _ _

end GivenModel

end CellCert

end Breakdown
