/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCellBound
public import NavierStokes.Unforced.FracCell.CylIntegral
public import NavierStokes.Unforced.FracCert.LinearSolveCore
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis

/-!
# The integral over the solid of a cell in cylindrical coordinates

## Motivation

All forms of a cell are integrals over the solid of the cell, the set `r ∈ [r₁, r₂]`,
`|z| ∈ [z₁, z₂]` in `ℝ³`. The cell calculus works on the rectangle `[r₁, r₂] × [z₁, z₂]`. This
module proves the formula that passes from the one to the other for a function that is
symmetric under the reflection `z ↦ -z`. It serves the analogue with fractional dissipation,
and the cell layer of the unforced chain reaches it too (question `unforced`).

## The idea

The solid is the union of an upper ring `z ≥ 0` and of its mirror image, and the two meet in a
null set. For a function `f` that is integrable on the solid and takes the same value at `y`
and at `mirror y`, the integral over the solid is twice the integral over the upper ring. The
upper ring is the image of the rectangle times a circle under the cylindrical coordinates, and
the volume element is `r dr dθ dz`. The integral over `θ` may be taken over `[0, 2π]` or over
`[-π, π]`, because the integrand is periodic.

## Main results

* **general lemma** `Breakdown.FracInternal.CellDensityModesSolid.solid_formula`: for a cell box `K`
  and `f : ℝ³ → ℝ` integrable on `K.solid` with `f (mirror y) = f y` at almost every `y` of the
  solid, `∫_{K.solid} f = 2 ∫_{K.rect} r ∫_0^{2π} f (cylPoint r θ z) dθ`.
* **general lemma** `Breakdown.FracInternal.CellDensityModesSolid.half_split`: under the same
  hypotheses, `∫_{K.solid} f = 2 ∫_{K.solid ∩ {y_2 ≥ 0}} f`.
* **general lemma** `Breakdown.FracInternal.CellDensityModesSolid.upper_cyl`: for `f` integrable on
  `K.solid`, `∫_{K.solid ∩ {y_2 ≥ 0}} f = ∫_{K.rect} r ∫_0^{2π} f (cylPoint r θ z) dθ`.
* **general lemma** `Breakdown.FracInternal.CellDensityModesSolid.cyl_mem`: for `r > 0`, the point
  `cylPoint r θ z` is in the upper ring if and only if `(r, z) ∈ K.rect`.

The other 6 public declarations are steps: periodicity in the angle, the shift of the interval
of integration, and the preimage of the upper ring under the reflection.

## Relations

The module imports `NavierStokes.Unforced.FracCell.CylIntegral`,
`NavierStokes.Unforced.FracCell.StCellBound` and `NavierStokes.Unforced.FracCert.LinearSolveCore`.
The formula is used by `NavierStokes.Unforced.FracCell.CellDensityModesParts`,
`NavierStokes.Unforced.FracCell.ClassRowSq`, `NavierStokes.Unforced.FracCell.LayoutRowValueModes`
and `NavierStokes.Unforced.FracCell.LayoutRowValueVolume`. The small lemmas are used by the
`LayoutRow` modules, `NavierStokes.Unforced.FracCell.RowModeUnfolded` and
`NavierStokes.Unforced.FracCell.UnresolvedPairIntegrable`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.cyl_radius`,
`Breakdown.CellCert.CellAnalysis.pt_height`, `Breakdown.CellCert.CellAnalysis.solid_meas`,
`Breakdown.CellCert.CellAnalysis.rect_meas`, `Breakdown.CellCert.CellAnalysis.cylRadius_mirror` and
`Breakdown.CellCert.CellAnalysis.mirror_height` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`, and `Breakdown.plane_null` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory Real Set

noncomputable section

namespace Breakdown.FracInternal.CellDensityModesSolid

open SteadyCert CellCert CellCert.CellAnalysis

theorem cyl_periodic (r z : ℝ) (f : Space → ℝ) :
    Function.Periodic (fun θ => f (cylPoint r θ z)) (2 * π) := by
  intro θ
  simp only [cylPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]


theorem mirror_pre (K : CellBox) :
    mirror ⁻¹' (K.solid ∩ {y : Space | 0 < y 2}) = K.solid \ {y : Space | 0 ≤ y 2} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, CellBox.solid,
    CellCert.CellAnalysis.cylRadius_mirror, CellCert.CellAnalysis.mirror_height, SteadyCert.mirror_two, not_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

theorem pos_ae (K : CellBox) :
    (K.solid ∩ {y : Space | 0 < y 2} : Set Space) =ᵐ[volume] (K.solid ∩ {y : Space | 0 ≤ y 2} : Set Space) := by
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · have : (K.solid ∩ {y : Space | 0 < y 2}) \ (K.solid ∩ {y : Space | 0 ≤ y 2}) = ∅ := by
      ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨⟨_, h⟩, h'⟩; exact h' ⟨‹_›, h.le⟩
    rw [this, measure_empty]
  · refine measure_mono_null (fun y hy => ?_) plane_null
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_lt] at hy ⊢
    exact le_antisymm (hy.2 hy.1.1) hy.1.2

theorem half_split (K : CellBox) (f : Space → ℝ) (hf : IntegrableOn f K.solid)
    (hm : ∀ᵐ y ∂volume, y ∈ K.solid → f (mirror y) = f y) :
    (∫ y in K.solid, f y) = 2 * ∫ y in K.solid ∩ {y : Space | 0 ≤ y 2}, f y := by
  have hP : MeasurableSet {y : Space | 0 ≤ y 2} :=
    measurableSet_le measurable_const ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable)
  have hP' : MeasurableSet {y : Space | 0 < y 2} :=
    measurableSet_lt measurable_const ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable)
  rw [← integral_inter_add_sdiff hP hf, ← mirror_pre]
  have hemb : MeasurableEmbedding mirror := by
    have hc : (⇑LinearSolveCore.mirrorIsometry : Space → Space) = mirror := rfl
    rw [← hc]
    exact LinearSolveCore.mirrorIsometry.toHomeomorph.measurableEmbedding
  have h1 : (∫ y in mirror ⁻¹' (K.solid ∩ {y : Space | 0 < y 2}), f y)
      = ∫ y in mirror ⁻¹' (K.solid ∩ {y : Space | 0 < y 2}), f (mirror y) := by
    have hms : MeasurableSet (mirror ⁻¹' (K.solid ∩ {y : Space | 0 < y 2})) := by
      rw [mirror_pre]; exact (CellCert.CellAnalysis.solid_meas K).diff hP
    refine integral_congr_ae ((ae_restrict_iff' hms).2 (hm.mono fun y hy hyS => ?_))
    rw [mirror_pre] at hyS
    exact (hy hyS.1).symm
  rw [h1, LinearSolveCore.mirror_measurePreserving.setIntegral_preimage_emb hemb,
    setIntegral_congr_set (pos_ae K)]
  ring


theorem cyl_mem {K : CellBox} (hK : IsCellBox K) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylPoint r θ z ∈ K.solid ∩ {y : Space | 0 ≤ y 2} ↔ (r, z) ∈ K.rect := by
  have h2 : cylPoint r θ z 2 = z := by simp [cylPoint]
  simp only [Set.mem_inter_iff, CellBox.solid, Set.mem_ofPred_eq, CellCert.CellAnalysis.cyl_radius hr.le, CellCert.CellAnalysis.pt_height, h2,
    CellBox.rect, Set.mem_prod, Set.mem_Icc]
  have hz := hK.z_order.1
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    rw [abs_of_nonneg h5] at h3 h4
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h5 : 0 ≤ z := le_trans hz h3
    rw [abs_of_nonneg h5]
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩

theorem period_shift (r z : ℝ) (f : Space → ℝ) :
    (∫ θ in (-π)..π, f (cylPoint r θ z)) = ∫ θ in (0 : ℝ)..(2 * π), f (cylPoint r θ z) := by
  have := (cyl_periodic r z f).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

theorem rect_ae {K : CellBox} (hK : IsCellBox K) :
    ((Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∩ K.rect : Set (ℝ × ℝ)) =ᵐ[volume] K.rect := by
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.2 Set.inter_subset_right, measure_empty]
  · have hnull : volume (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    refine measure_mono_null (fun q hq => ?_) hnull
    rcases hq with ⟨hq1, hq2⟩
    have h0 : ¬ (0 < q.1) := fun h => hq2 ⟨⟨h, Set.mem_univ _⟩, hq1⟩
    have h1 : 0 ≤ q.1 := le_trans hK.r_order.1 hq1.1.1
    exact ⟨le_antisymm (not_lt.1 h0) h1, Set.mem_univ _⟩

theorem upper_cyl (K : CellBox) (hK : IsCellBox K) (f : Space → ℝ) (hf : IntegrableOn f K.solid) :
    (∫ y in K.solid ∩ {y : Space | 0 ≤ y 2}, f y)
      = ∫ p in K.rect, p.1 * ∫ θ in (0 : ℝ)..(2 * π), f (cylPoint p.1 θ p.2) := by
  have hP : MeasurableSet {y : Space | 0 ≤ y 2} :=
    measurableSet_le measurable_const ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable)
  have hU : MeasurableSet (K.solid ∩ {y : Space | 0 ≤ y 2}) := (CellCert.CellAnalysis.solid_meas K).inter hP
  rw [← integral_indicator hU,
    Spectral.cylIntegral _ ((integrable_indicator_iff hU).2 (hf.mono_set Set.inter_subset_left))]
  have hc : Spectral.cylPoint = cylPoint := rfl
  rw [hc]
  have key : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      q.1 * (∫ θ in (-π)..π, (K.solid ∩ {y : Space | 0 ≤ y 2}).indicator f (cylPoint q.1 θ q.2))
        = K.rect.indicator (fun p => p.1 * ∫ θ in (0 : ℝ)..(2 * π), f (cylPoint p.1 θ p.2)) q := by
    rintro ⟨r, z⟩ ⟨hr, -⟩
    simp only [Set.mem_Ioi] at hr
    by_cases hq : (r, z) ∈ K.rect
    · rw [Set.indicator_of_mem hq]
      have : ∀ θ, (K.solid ∩ {y : Space | 0 ≤ y 2}).indicator f (cylPoint r θ z) = f (cylPoint r θ z) :=
        fun θ => Set.indicator_of_mem ((cyl_mem hK hr θ z).2 hq) f
      simp only [this, period_shift]
    · rw [Set.indicator_of_notMem hq]
      have : ∀ θ, (K.solid ∩ {y : Space | 0 ≤ y 2}).indicator f (cylPoint r θ z) = 0 :=
        fun θ => Set.indicator_of_notMem (fun h => hq ((cyl_mem hK hr θ z).1 h)) f
      simp [this]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) key,
    setIntegral_indicator (CellCert.CellAnalysis.rect_meas K), setIntegral_congr_set (rect_ae hK)]

theorem solid_formula (K : CellBox) (hK : IsCellBox K) (f : Space → ℝ) (hf : IntegrableOn f K.solid)
    (hm : ∀ᵐ y ∂volume, y ∈ K.solid → f (mirror y) = f y) :
    (∫ y in K.solid, f y) = 2 * ∫ p in K.rect, p.1 * ∫ θ in (0 : ℝ)..(2 * π), f (cylPoint p.1 θ p.2) := by
  rw [half_split K f hf hm, upper_cyl K hK f hf]

end Breakdown.FracInternal.CellDensityModesSolid
