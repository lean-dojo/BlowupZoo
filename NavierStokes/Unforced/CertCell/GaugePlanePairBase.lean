/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts
public import NavierStokes.Unforced.CertCell.GaugePlanePairZero
public import NavierStokes.Unforced.CertCell.ModeConjugate
public import NavierStokes.Unforced.FracCell.ConjugateData
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# Tools for the labels of time frequency zero: conjugate modes and the lift at ν = 0

At time frequency zero we need the modes of the negative index and the lift of the harmonic of order
zero. `Breakdown.CertCell.PlanePairInternal.lift_at_zero` is the lift: if `HarmonicLiftStatement`
holds, the modes of the label `harmonicMode 0 n` of a periodic field of second order are, for even
`n` and almost everywhere on `r > 0`, the modes of order `n` of `cosTuple 0 v G H Pg`.
`Breakdown.CertCell.PlanePairInternal.planeVelocity_conj` and its two companions show that the modes
of index `−ξ` are the conjugates of those of index `ξ`.
`NavierStokes.Unforced.CertCell.GaugePlanePairKeys` uses these lemmas.

## Motivation

The key values of a label of time frequency zero are compared with their conjugates. For
that one needs the modes of the negative index, the lift of the harmonic of order zero to
the modes of a cell layout, and rules for moments of functions that agree for `r > 0`. This
module proves these tools. It serves the gauge statement of the cell layer (question
`unforced`).

## The idea

The mode of index `−ξ` of a real field is the complex conjugate of the mode of index `ξ`. If
the first entry of `ξ` is zero, the reflected index is `−ξ`. For the time harmonic zero the
sine harmonic vanishes, so the lift of time harmonics says: for even `n`, the modes of the
label `harmonicMode 0 n` of `v`, `G`, `H` are, almost everywhere for `r > 0`, the modes of order
`n` of the cosine tuple of order zero in the layout. A strip moment and a corner moment over
a domain with `r ≥ 0` do not change when the functions are changed on a null set or on the
axis.

## Main results

* **general lemma** `Breakdown.CertCell.PlanePairInternal.lift_at_zero`: if `HarmonicLiftStatement`
  holds, then for a periodic field of second order, a layout `L` and an even `n`, almost
  everywhere for `r > 0` the modes `planeVelocity`, `planeGrad`, `planeSlope` of the label
  `harmonicMode 0 n` are `L.velMode n`, `L.gradModeOf n`, `L.secondModeOf n` of the tuple
  `cosTuple 0 v G H Pg`.
* **general lemma** `Breakdown.CertCell.PlanePairInternal.planeVelocity_conj`,
  `Breakdown.CertCell.PlanePairInternal.planeGrad_conj`,
  `Breakdown.CertCell.PlanePairInternal.planeSlope_conj`: the modes of index `−ξ` on the half
  plane are the conjugates of the modes of index `ξ`.
* **general lemma** `Breakdown.CertCell.PlanePairInternal.flipLabel_of_fst`,
  `Breakdown.CertCell.PlanePairInternal.planeLabel_fst`: if `ξ₁ = 0` then `flipLabel ξ = −ξ`; the
  index of the label `harmonicMode 0 (2l)` has first entry zero.
* **general lemma** `Breakdown.CertCell.PlanePairInternal.heightStrip_congr`,
  `Breakdown.CertCell.PlanePairInternal.corner_congr`: a strip moment with `lo ≥ 0` and a corner
  moment with `min cr orr ≥ 0` are the same for functions that agree almost everywhere on
  `r > 0`.
* **general lemma** `Breakdown.CertCell.PlanePairInternal.heightStrip_of_le`,
  `Breakdown.CellCert.CellFormula.test_continuous` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`): a strip moment with `hi ≤ lo`
  is zero; the test functions of a face segment are continuous.

There are 4 further lemmas: the axis is a null set, and the angular modes of the zero field,
of the zero gradient and of the zero second derivative vanish.

## Relations

The module imports `NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts`,
`NavierStokes.Unforced.CertCell.GaugePlanePairZero` and
`NavierStokes.Unforced.CertCell.ModeConjugate` (for the conjugate modes).
`NavierStokes.Unforced.CertCell.GaugePlanePairKeys` uses the lemmas.

## What stays open

Nothing: the lemmas are proved as stated. `HarmonicLiftStatement` is a hypothesis of
`lift_at_zero`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory ComplexConjugate

noncomputable section

namespace Breakdown.CertCell.PlanePairInternal

open CellCert CellCert.CellCoordinates CellCert.CellFormula CellCert.CellAnalysis PlaneFlipFacts
open CellCert.CellFormula.ConjugateDataInternal

theorem heightStrip_congr {c o lo hi : ℝ} (wt t : ℝ → ℝ) {F F' dF dF' : ℝ × ℝ → ℂ} (hlo : 0 ≤ lo)
    (hF : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 → F p = F' p)
    (hdF : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 → dF p = dF' p) :
    heightStripMoment c o lo hi wt F dF t = heightStripMoment c o lo hi wt F' dF' t := by
  unfold heightStripMoment
  congr 1
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [hF, hdF, ae_fst_ne_zero] with p h1 h2 h3 hp
  have hpos : 0 < p.1 := lt_of_le_of_ne (le_trans hlo hp.1.1) (Ne.symm h3)
  rw [h1 hpos, h2 hpos]

theorem corner_congr {cr orr cz oz : ℝ} {F F' Fr Fr' Fz Fz' Frz Frz' : ℝ × ℝ → ℂ} (hmin : 0 ≤ min cr orr)
    (hF : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 → F p = F' p)
    (hFr : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 → Fr p = Fr' p)
    (hFz : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 → Fz p = Fz' p)
    (hFrz : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 → Frz p = Frz' p) :
    cornerMoment cr orr cz oz F Fr Fz Frz = cornerMoment cr orr cz oz F' Fr' Fz' Frz' := by
  unfold cornerMoment
  congr 1
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [hF, hFr, hFz, hFrz, ae_fst_ne_zero] with p h1 h2 h3 h4 h5 hp
  have hpos : 0 < p.1 := lt_of_le_of_ne (le_trans hmin hp.1.1) (Ne.symm h5)
  rw [h1 hpos, h2 hpos, h3 hpos, h4 hpos]

theorem heightStrip_of_le {c o lo hi : ℝ} (wt t : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) (h : hi ≤ lo) :
    heightStripMoment c o lo hi wt F dF t = 0 := by
  have hz : (volume : Measure (ℝ × ℝ)) (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.ofReal_of_nonpos (by linarith),
      zero_mul]
  unfold heightStripMoment
  rw [Measure.restrict_eq_zero.mpr hz, integral_zero_measure, mul_zero]

theorem flipLabel_of_fst {ξ : ℤ × ℤ} (h : ξ.1 = 0) : flipLabel ξ = -ξ := by
  ext <;> simp [flipLabel, h]

theorem planeLabel_fst (m : ℕ) (l : ℤ) : (labelHarmonic m (CellCalculus.harmonicMode 0 (2 * l))).1 = 0 := by
  have h : (2 * l + 0) / 2 = l := by omega
  simp only [labelHarmonic, labelTime, CellCalculus.harmonicMode, h]
  ring

section Conjugates

variable (ξ : ℤ × ℤ)

theorem planeVelocity_conj (v : ℝ → Space → Space) (a : Fin 3) :
    SideTrace.planeVelocity (-ξ) v a = fun p => conj (SideTrace.planeVelocity ξ v a p) := by
  funext p
  unfold SideTrace.planeVelocity
  rw [(Bridge.modeConjugate v (fun _ _ => 0) (fun _ _ => 0) ξ 0 (planePoint p)).1]
  rfl

theorem planeGrad_conj (G : ℝ → Space → (Space →L[ℝ] Space)) (a b : Fin 3) :
    SideTrace.planeGrad (-ξ) G a b = fun p => conj (SideTrace.planeGrad ξ G a b p) := by
  funext p
  unfold SideTrace.planeGrad
  rw [(Bridge.modeConjugate (fun _ _ => 0) G (fun _ _ => 0) ξ 0 (planePoint p)).2.1]
  rfl

theorem planeSlope_conj (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3) :
    planeSlope (-ξ) H a b c = fun p => conj (planeSlope ξ H a b c p) := by
  funext p
  unfold planeSlope
  rw [(Bridge.modeConjugate (fun _ _ => 0) (fun _ _ => 0) H ξ 0 (planePoint p)).2.2]
  rfl

end Conjugates

theorem modeVec_zero_field (m : ℕ) (n : ℤ) (r z : ℝ) (a : Fin 3) :
    modeVec m n (0 : Space → Space) r z a = 0 := by
  fin_cases a <;> simp [modeVec, frameVec]

theorem gradMode_zero_field (m : ℕ) (n : ℤ) (a b : Fin 3) (p : ℝ × ℝ) :
    gradMode m n (0 : Space → (Space →L[ℝ] Space)) a b p = 0 := by
  simp [gradMode, modeMat, frameMat]

theorem modeThird_zero_field (m : ℕ) (n : ℤ) (a b c : Fin 3) (p : ℝ × ℝ) :
    modeThird m n (0 : Space → (Space →L[ℝ] Space →L[ℝ] Space)) a b c p = 0 := by
  simp [modeThird, frameThird]

/-- If `HarmonicLiftStatement` holds, the plane modes of time frequency zero of a periodic field of
second order are almost everywhere those of its cosine tuple. Precisely, for a layout `L`, an even
`n` and almost every `p = (r, z)` with `r > 0`, `planeVelocity`, `planeGrad` and `planeSlope` of
`v`, `G`, `H` at the harmonic `labelHarmonic L.order (harmonicMode 0 n)` and the point `p` are
`L.velMode n`, `L.gradModeOf n` and `L.secondModeOf n` of the tuple `cosTuple 0 v G H Pg`. -/
theorem lift_at_zero (hLift : CellCalculus.HarmonicLiftStatement) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hv : CellCalculus.IsPeriodicSecondOrder v G H) (Pg : ℝ → Space → Space) (L : CellLayout) (n : ℤ)
    (hn : Even n) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 →
      (∀ a, SideTrace.planeVelocity (labelHarmonic L.order (CellCalculus.harmonicMode 0 n)) v a p
          = L.velMode n (CellCalculus.cosTuple 0 v G H Pg) a p) ∧
      (∀ a b, SideTrace.planeGrad (labelHarmonic L.order (CellCalculus.harmonicMode 0 n)) G a b p
          = L.gradModeOf n (CellCalculus.cosTuple 0 v G H Pg) a b p) ∧
      (∀ a b c, planeSlope (labelHarmonic L.order (CellCalculus.harmonicMode 0 n)) H a b c p
          = L.secondModeOf n (CellCalculus.cosTuple 0 v G H Pg) a b c p) := by
  have h := (hLift L.order v G H hv 0).2.2 n (by simpa using hn)
  filter_upwards [h] with p hp hpos
  obtain ⟨h1, h2, h3⟩ := hp hpos
  refine ⟨fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · have e := h1 a
    rw [CellCalculus.harmonicSin_at_zero, modeVec_zero_field, mul_zero, add_zero] at e
    exact e
  · have e := h2 a b
    rw [CellCalculus.harmonicSin_at_zero, gradMode_zero_field, mul_zero, add_zero] at e
    exact e
  · have e := h3 a b c
    rw [CellCalculus.harmonicSin_at_zero, modeThird_zero_field, mul_zero, add_zero] at e
    exact e

end Breakdown.CertCell.PlanePairInternal

