/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.BridgeStatements
public import PDE.Analysis.MeasureTheory.Integral

/-!
# The corner moment under the change of variable z to −z

We compute what the reflection `z ↦ −z` does to a corner moment on the plane `z = 0`, an integral
over a rectangle `[·, ·] × [0, h]`. The main result is `Breakdown.CertCell.Bridge.cornerFlip`:
`cornerMoment cr orr 0 h` of `s F(r, −z)`, `s Fr(r, −z)`, `−s Fz(r, −z)`, `−s Frz(r, −z)` equals `s`
times `cornerMoment cr orr 0 (−h)` of `F`, `Fr`, `Fz`, `Frz`, for all functions and every complex
`s`. `NavierStokes.Unforced.CertCell.CellLayerClosed` and
`NavierStokes.Unforced.CertCell.CellLayerJunctions` use it to compare the corner moments of a mode
and of its reflection.

## Motivation

To compare the corner moments of a mode and of its reflection, one needs the effect of the
change of variable `z ↦ −z` on the integral that defines a corner moment on the plane `z = 0`.
This module proves it. It is a lemma of the trace calculus of the cell layer (question
`unforced`).

## The idea

Replace `F(r, z)` by `s F(r, −z)` and the derivatives accordingly: `Fr` keeps its sign, `Fz` and
`Frz` change sign. Under `z ↦ −z` the rectangle `[·, ·] × [0, h]` becomes `[·, ·] × [−h, 0]`, the
factors `(z − h)/(0 − h)` become `(z + h)/(0 + h)`, and the sign of the edge changes with the sign
of the integrand. The map `(r, z) ↦ (r, −z)` preserves the measure. So the corner moment from
the side `h` of the reflected functions is `s` times the corner moment from the side `−h` of
the functions.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.cornerFlip`: the proposition `CornerFlipHolds`: for
  all functions `F`, `Fr`, `Fz`, `Frz` on the plane, all `cr`, `orr`, `h` and every complex `s`,
  `cornerMoment cr orr 0 h` of `s F(r, −z)`, `s Fr(r, −z)`, `−s Fz(r, −z)`, `−s Frz(r, −z)` equals
  `s · cornerMoment cr orr 0 (−h) F Fr Fz Frz`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.heightNegEquiv_measurePreserving`,
  `Breakdown.CertCell.Bridge.Internal.flipped_setIntegral`: the map `(r, z) ↦ (r, −z)` preserves
  the volume, and the integral of `g(r, −z)` over `[a, b] × [min 0 h, max 0 h]` is the integral
  of `g` over `[a, b] × [min 0 (−h), max 0 (−h)]`.
* **definition** `Breakdown.CertCell.Bridge.Internal.heightNegEquiv`: the map `(r, z) ↦ (r, −z)`
  as a measurable equivalence.

There are 4 further lemmas: on the value of the map, on the preimage of a rectangle, on the
sign of the edge and on the case `h = 0`.

## Relations

`Breakdown.CertCell.Bridge.CornerFlipHolds` is defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`, and the corner moment in the fractional cell
folder. `Breakdown.CertCell.cornerDataFlip_closed`
(`NavierStokes.Unforced.CertCell.CellLayerJunctions`) and
`Breakdown.CertCell.planeFlipCorner_closed` (`NavierStokes.Unforced.CertCell.CellLayerClosed`)
use `cornerFlip`.

## What stays open

Nothing: the identity is proved for all functions, without any integrability hypothesis.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal

/-- The map `(r, z) ↦ (r, −z)` as a measurable equivalence. -/
def heightNegEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)

theorem heightNegEquiv_apply (p : ℝ × ℝ) : heightNegEquiv p = (p.1, -p.2) := rfl

theorem heightNegEquiv_measurePreserving :
    MeasurePreserving heightNegEquiv (volume : Measure (ℝ × ℝ)) volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem heightNeg_preimage (a b h : ℝ) :
    heightNegEquiv ⁻¹' (Set.Icc a b ×ˢ Set.Icc (min 0 (-h)) (max 0 (-h)))
      = Set.Icc a b ×ˢ Set.Icc (min 0 h) (max 0 h) := by
  ext ⟨r, z⟩
  simp only [Set.mem_preimage, heightNegEquiv_apply, Set.mem_prod, Set.mem_Icc]
  rcases le_total 0 h with hh | hh
  · rw [min_eq_right (by linarith : -h ≤ 0), max_eq_left (by linarith : -h ≤ 0), min_eq_left hh,
      max_eq_right hh]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  · rw [min_eq_left (by linarith : (0 : ℝ) ≤ -h), max_eq_right (by linarith : (0 : ℝ) ≤ -h),
      min_eq_right hh, max_eq_left hh]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩

theorem flipped_setIntegral (g : ℝ × ℝ → ℂ) (a b h : ℝ) :
    ∫ p in Set.Icc a b ×ˢ Set.Icc (min 0 h) (max 0 h), g (p.1, -p.2)
      = ∫ p in Set.Icc a b ×ˢ Set.Icc (min 0 (-h)) (max 0 (-h)), g p := by
  rw [← heightNegEquiv_measurePreserving.setIntegral_preimage_emb heightNegEquiv.measurableEmbedding g,
    heightNeg_preimage]
  rfl

theorem edgeSign_zero_flip (h : ℝ) (I : ℂ)
    (hI : h = 0 → I = 0) :
    CellCert.CellFormula.edgeSign 0 h * (-I) = CellCert.CellFormula.edgeSign 0 (-h) * I := by
  unfold CellCert.CellFormula.edgeSign
  rcases lt_trichotomy h 0 with hh | hh | hh
  · rw [ite_eq_left hh, ite_eq_right (by linarith)]
    ring
  · rw [hI hh]
    ring
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    ring

end Internal

open Internal in
/-- The proposition `CornerFlipHolds`. For all functions `F`, `Fr`, `Fz`, `Frz` on the plane, all
`cr`, `orr`, `h` and every complex `s`, `cornerMoment cr orr 0 h` of `s F(r, −z)`, `s Fr(r, −z)`,
`−s Fz(r, −z)`, `−s Frz(r, −z)` equals `s · cornerMoment cr orr 0 (−h) F Fr Fz Frz`. -/
theorem cornerFlip : CornerFlipHolds := by
  intro F Fr Fz Frz cr orr h s
  unfold CellCert.CellFormula.cornerMoment
  set g : ℝ × ℝ → ℂ := fun p =>
    ((((1 / (cr - orr) : ℝ)) : ℂ) * (((1 / (0 - -h) : ℝ)) : ℂ) * F p
        + (((1 / (cr - orr) : ℝ)) : ℂ) * (((p.2 - -h) / (0 - -h) : ℝ) : ℂ) * Fz p
        + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((1 / (0 - -h) : ℝ)) : ℂ) * Fr p
        + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((p.2 - -h) / (0 - -h) : ℝ) : ℂ) * Frz p) with hg
  have hpt : ∀ p : ℝ × ℝ,
      ((((1 / (cr - orr) : ℝ)) : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * (s * F (p.1, -p.2))
        + (((1 / (cr - orr) : ℝ)) : ℂ) * (((p.2 - h) / (0 - h) : ℝ) : ℂ) * (-(s * Fz (p.1, -p.2)))
        + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * (s * Fr (p.1, -p.2))
        + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((p.2 - h) / (0 - h) : ℝ) : ℂ)
          * (-(s * Frz (p.1, -p.2))))
        = (fun q => -s * g q) (p.1, -p.2) := by
    intro p
    simp only [hg]
    push_cast
    ring
  simp_rw [hpt]
  rw [flipped_setIntegral (fun q => -s * g q), integral_const_mul]
  have hflip := edgeSign_zero_flip h (∫ p in Set.Icc (min cr orr) (max cr orr) ×ˢ
      Set.Icc (min 0 (-h)) (max 0 (-h)), g p)
    (fun h0 => by subst h0; exact setIntegral_Icc_prod_degenerate_eq_zero g _ _)
  calc CellCert.CellFormula.edgeSign cr orr * CellCert.CellFormula.edgeSign 0 h
        * (-s * ∫ p in Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc (min 0 (-h)) (max 0 (-h)), g p)
      = s * (CellCert.CellFormula.edgeSign cr orr * (CellCert.CellFormula.edgeSign 0 h
        * (-∫ p in Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc (min 0 (-h)) (max 0 (-h)), g p))) := by
          ring
    _ = _ := by
          rw [hflip]
          ring

end Bridge

end CertCell

end Breakdown
