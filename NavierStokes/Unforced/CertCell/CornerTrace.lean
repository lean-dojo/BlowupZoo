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
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.MeasureTheory.Integrability

/-!
# The corner moment on the plane z = 0 as an integral of traces on vertical lines

The corner moment at `(cr, 0)` is an integral over a rectangle `[·, ·] × [0, h]`, and to compare it
with other data on the plane `z = 0` we write it through traces. The main result is
`Breakdown.CertCell.Bridge.cornerTrace`: for `cr ≠ orr`, `0 < h` and integrable `F`, `Fr`, `Fz`,
`Frz`, it is `edgeSign cr orr` times the integral over `r` of the upper traces of `F(r, ·)` and
`Fr(r, ·)`. The weights are `1/(cr − orr)` and `(r − orr)/(cr − orr)`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` and
`NavierStokes.Unforced.CertCell.CellLayerJunctions` use it.

## Motivation

The corner moment at a point `(cr, 0)` is an integral over a rectangle `[·, ·] × [0, h]`. To
compare it with other data on the plane `z = 0`, it is written as an integral over `r` of
traces at `z = 0`. This module proves that formula. It is a lemma of the trace calculus of the
cell layer (question `unforced`).

## The idea

In the integrand of the corner moment with `cz = 0` and `oz = h`, collect the terms with the
coefficient `1/(cr − orr)` and those with `(r − orr)/(cr − orr)`. The first group is
`Fz (1 − z/h) − F/h` up to a sign, the second is `Frz (1 − z/h) − Fr/h`. Their integrals over
`z ∈ [0, h]` are minus the upper traces of `F(r, ·)` and of `Fr(r, ·)`. The theorem of Fubini,
for integrable `F`, `Fr`, `Fz`, `Frz`, gives the corner moment as the integral over `r` of the
two traces with these coefficients.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.cornerTrace`: the proposition `CornerTraceHolds`: for
  `cr ≠ orr`, `0 < h` and `F`, `Fr`, `Fz`, `Frz` integrable on `[min cr orr, max cr orr] × [0, h]`,
  `cornerMoment cr orr 0 h F Fr Fz Frz` equals `edgeSign cr orr` times the integral over `r` of
  `(1/(cr − orr)) upperTrace (F(r, ·)) (Fz(r, ·)) h + ((r − orr)/(cr − orr)) upperTrace (Fr(r, ·))
  (Frz(r, ·)) h`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.rectangle_iterated`: the integral over
  `S × [0, h]` of the corner integrand with a constant `A` and a continuous `B(r)` as
  coefficients, as minus the integral over `S` of the two upper traces.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.sectionTrace_integral`,
  `PDE.Analysis.integrableOn_mul_one_sub_div_sub_div` (in `PDE.Analysis.MeasureTheory.Integrability`),
  `PDE.Analysis.ofReal_div_zero_sub_mul_add_eq` (in `PDE.Analysis.Complex.Numbers`): the integral
  over `[0, h]` of `fz (1 − z/h) − f/h` is `−upperTrace f fz h`; this function is integrable when
  `f`, `fz` are; and the algebraic regrouping of the integrand.

## Relations

`Breakdown.CertCell.Bridge.CornerTraceHolds` and `Breakdown.CertCell.Bridge.upperTrace` are
defined in `NavierStokes.Unforced.CertCell.BridgeStatements`.
`Breakdown.CertCell.cornerDataFlip_closed` (`NavierStokes.Unforced.CertCell.CellLayerJunctions`)
and `Breakdown.CertCell.planeFlipCorner_closed`
(`NavierStokes.Unforced.CertCell.CellLayerClosed`) use `cornerTrace`.

## What stays open

Nothing: the formula is proved for all integrable functions as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal

lemma sectionTrace_integral (f fz : ℝ → ℂ) (h : ℝ) (hh : 0 < h) :
    ∫ z in Set.Icc 0 h, (fz z * ((1 - z / h : ℝ) : ℂ) - f z / (h : ℂ)) = -upperTrace f fz h := by
  unfold upperTrace
  rw [neg_neg, intervalIntegral.integral_of_le hh.le, integral_Icc_eq_integral_Ioc]

/-- For `F`, `Fr`, `Fz`, `Frz` integrable on `S × [0, h]`, an integral over `S × [0, h]` equals
minus an integral over `S` of two upper traces. With a real constant `A` and a continuous `B`, the
first integrand is `A (1/(0 - h)) F + A ((z - h)/(0 - h)) Fz + B(r) (1/(0 - h)) Fr + B(r) ((z -
h)/(0 - h)) Frz`, and the second is `A upperTrace (F(r, ·)) (Fz(r, ·)) h + B(r) upperTrace (Fr(r,
·)) (Frz(r, ·)) h`. Here `S` is compact and `h > 0`. -/
lemma rectangle_iterated (S : Set ℝ) (hS : IsCompact S) (h : ℝ) (hh : 0 < h)
    (F Fr Fz Frz : ℝ × ℝ → ℂ) (A : ℝ) (B : ℝ → ℝ) (hB : Continuous B)
    (iF : IntegrableOn F (S ×ˢ Set.Icc 0 h)) (iFr : IntegrableOn Fr (S ×ˢ Set.Icc 0 h))
    (iFz : IntegrableOn Fz (S ×ˢ Set.Icc 0 h)) (iFrz : IntegrableOn Frz (S ×ˢ Set.Icc 0 h)) :
    ∫ p in S ×ˢ Set.Icc 0 h,
        ((A : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * F p + (A : ℂ) * (((p.2 - h) / (0 - h) : ℝ) : ℂ) * Fz p
          + ((B p.1 : ℝ) : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * Fr p
          + ((B p.1 : ℝ) : ℂ) * (((p.2 - h) / (0 - h) : ℝ) : ℂ) * Frz p)
      = -∫ r in S, ((A : ℂ) * upperTrace (fun z => F (r, z)) (fun z => Fz (r, z)) h
          + ((B r : ℝ) : ℂ) * upperTrace (fun z => Fr (r, z)) (fun z => Frz (r, z)) h) := by
  have hK : IsCompact (S ×ˢ Set.Icc (0 : ℝ) h) := hS.prod isCompact_Icc
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      (A : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * F p + (A : ℂ) * (((p.2 - h) / (0 - h) : ℝ) : ℂ) * Fz p
          + ((B p.1 : ℝ) : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * Fr p
          + ((B p.1 : ℝ) : ℂ) * (((p.2 - h) / (0 - h) : ℝ) : ℂ) * Frz p) (S ×ˢ Set.Icc 0 h) := by
    refine ((IntegrableOn.continuousOn_mul ?_ iF hK).add (IntegrableOn.continuousOn_mul ?_ iFz hK)).add
      (IntegrableOn.continuousOn_mul ?_ iFr hK) |>.add (IntegrableOn.continuousOn_mul ?_ iFrz hK)
    all_goals (apply Continuous.continuousOn; fun_prop)
  have e : (volume.restrict S).prod (volume.restrict (Set.Icc (0 : ℝ) h))
      = (volume : Measure (ℝ × ℝ)).restrict (S ×ˢ Set.Icc 0 h) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have sec : ∀ G : ℝ × ℝ → ℂ, IntegrableOn G (S ×ˢ Set.Icc 0 h) →
      ∀ᵐ r ∂(volume.restrict S), IntegrableOn (fun z => G (r, z)) (Set.Icc 0 h) := by
    intro G hG
    have hG' : Integrable G ((volume.restrict S).prod (volume.restrict (Set.Icc (0 : ℝ) h))) := by
      rw [e]; exact hG
    exact hG'.prod_right_ae
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [sec F iF, sec Fr iFr, sec Fz iFz, sec Frz iFrz] with r a b c d
  have hpt : (fun z : ℝ =>
      (A : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * F (r, z) + (A : ℂ) * ((((r, z) : ℝ × ℝ).2 - h) / (0 - h) : ℝ) * Fz (r, z)
          + ((B (r, z).1 : ℝ) : ℂ) * (((1 / (0 - h) : ℝ)) : ℂ) * Fr (r, z)
          + ((B (r, z).1 : ℝ) : ℂ) * ((((r, z) : ℝ × ℝ).2 - h) / (0 - h) : ℝ) * Frz (r, z))
      = fun z => (A : ℂ) * (Fz (r, z) * ((1 - z / h : ℝ) : ℂ) - F (r, z) / (h : ℂ))
        + ((B r : ℝ) : ℂ) * (Frz (r, z) * ((1 - z / h : ℝ) : ℂ) - Fr (r, z) / (h : ℂ)) := by
    funext z
    exact ofReal_div_zero_sub_mul_add_eq A (B r) h z hh.ne' _ _ _ _
  simp only [] at hpt ⊢
  rw [hpt, integral_add ((integrableOn_mul_one_sub_div_sub_div _ _ h a c).const_mul _)
    ((integrableOn_mul_one_sub_div_sub_div _ _ h b d).const_mul _), integral_const_mul, integral_const_mul,
    sectionTrace_integral _ _ h hh, sectionTrace_integral _ _ h hh]
  ring

end Internal

/-- The proposition `CornerTraceHolds`: the corner moment with heights `0` and `h` is an integral
over `r` of upper traces. For `cr ≠ orr`, `0 < h` and `F`, `Fr`, `Fz`, `Frz` integrable on
`[min cr orr, max cr orr] × [0, h]`, `cornerMoment cr orr 0 h F Fr Fz Frz` equals `edgeSign cr orr`
times the integral over `r` of `(1/(cr - orr)) upperTrace (F(r, ·)) (Fz(r, ·)) h + ((r - orr)/(cr -
orr)) upperTrace (Fr(r, ·)) (Frz(r, ·)) h`. -/
theorem cornerTrace : CornerTraceHolds := by
  intro F Fr Fz Frz cr orr h hne hh iF iFr iFz iFrz
  have hmin : min (0 : ℝ) h = 0 := min_eq_left hh.le
  have hmax : max (0 : ℝ) h = h := max_eq_right hh.le
  have hsign : CellCert.CellFormula.edgeSign 0 h = -1 := by
    unfold CellCert.CellFormula.edgeSign
    rw [ite_eq_right (not_lt.mpr hh.le)]
  have key := Internal.rectangle_iterated (Set.Icc (min cr orr) (max cr orr)) isCompact_Icc h hh
    F Fr Fz Frz (1 / (cr - orr)) (fun r => (r - orr) / (cr - orr)) (by fun_prop) iF iFr iFz iFrz
  unfold CellCert.CellFormula.cornerMoment
  rw [hmin, hmax, hsign]
  rw [key]
  ring

end Bridge

end CertCell

end Breakdown
