/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Topology.Compactness

/-!
# The pressure moment on a face segment is affine in the gradient field

## Motivation

The pressure data of a cell are moments on face segments of the axisymmetric mode of a
potential of the pressure gradient. A potential is fixed only up to a constant. This module
computes the pressure moment of a linear combination of two gradient fields: the combination
of the moments plus a constant times the moment of the function `1`. It serves the analogue
with fractional dissipation (question `unforced`), and the cell layer of the unforced chain
reaches it too.

## The idea

A moment on a segment is an integral over a strip next to the segment of the mode and of its
derivative across the strip, against a test polynomial; for a pressure the derivative is a
mode of the gradient field. The modes of `a Q + b Q'` are the combinations of the modes at
almost every point. The potentials satisfy
`potentialOf (a Q + b Q') = a potentialOf Q + b potentialOf Q' + C` almost everywhere, and each
potential is shifted by its own constant `e`, `e'`, `e''`. So the mode `0` of the combined
pressure is the combination plus `(C - e'' + a e + b e')` times the mode of `1`. The modes are
integrable on the strip, with the weight `r` where the strip touches the axis, so the
identity passes to the integral.

## Main results

* **all** `Breakdown.CellCert.CellFormula.MeshGaugeLinearMoment.presMoment_affine`: for a valid
  face segment `S` (if radial, at a level `≠ 0` with the strip on one side of the axis),
  gradient fields `Q`, `Q'`, real `a`, `b`, `C`, `e`, `e'`, `e''` with the relation of the
  potentials above, and every order `d`: the moment `S.moment true` of the mode `0` of
  `potentialOf (a Q + b Q') - e''` equals `a` times that of `potentialOf Q - e`, plus `b` times
  that of `potentialOf Q' - e'`, plus `(C - e'' + a e + b e')` times the moment of the constant
  `1`.

The other 8 declarations are private: the linearity of the radial and height strip integrals
and the mode of a constant.

## Relations

The proof uses `Breakdown.CellCert.CellFormula.MeshDataAffineModes.gradient_modes_affine` and
`Breakdown.CellCert.CellFormula.MeshDataAffineModes.gradient_modes_integrable`. The theorem is
used by `NavierStokes.Unforced.FracCell.MeshGaugeLinearParts`.

## What stays open

Nothing: the identity is proved for all gradient fields. The relation between the potentials
is a hypothesis here; `Breakdown.CellCert.CellFormula.MeshGaugeLinearPotential.potential_affine`
supplies it.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

namespace MeshGaugeLinearMoment

open SteadyCert Assembly CellAnalysis

private theorem presMode_one (m : ℕ) (r z : ℝ) : presMode m 0 (fun _ => 1) r z = 1 := by
  unfold presMode azimuth
  simp
  field_simp

private theorem radial_lin (c o lo hi : ℝ) (t : ℝ → ℝ) (ht : Continuous t) (hc : c ≠ 0) (hmin : 0 ≤ min c o)
    {Fz Fx Fy U dFz dFx dFy : ℝ × ℝ → ℂ} {a b : ℝ} {K : ℂ}
    (hF : ∀ᵐ p ∂volume, Fz p = a * Fx p + b * Fy p + K * U p)
    (hdF : ∀ᵐ p ∂volume, dFz p = a * dFx p + b * dFy p)
    (ix : IntegrableOn Fx (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi))
    (iy : IntegrableOn Fy (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi))
    (iu : IntegrableOn U (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi))
    (jx : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * dFx p) (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi))
    (jy : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * dFy p) (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi)) :
    radialStripMoment c o lo hi Fz dFz t =
      (a : ℂ) * radialStripMoment c o lo hi Fx dFx t + (b : ℂ) * radialStripMoment c o lo hi Fy dFy t +
        K * radialStripMoment c o lo hi U (fun _ => 0) t := by
  have hs := isCompact_Icc_prod_Icc (min c o) (max c o) lo hi
  have mk : ∀ {F dF : ℝ × ℝ → ℂ}, IntegrableOn F (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi) →
      IntegrableOn (fun p : ℝ × ℝ => (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p)
        (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi) →
      IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p) *
        ((t p.2 : ℝ) : ℂ)) (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi) := by
    intro F dF h1 h2
    have h3 : IntegrableOn (fun p : ℝ × ℝ => (((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p)
      (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi) := (h1.const_mul _).add h2
    exact integrableOn_mul_ofReal_of_continuous hs (ht.comp continuous_snd) h3
  unfold radialStripMoment
  rw [setIntegral_linear_combination_three_of_ae_eq (Ix := fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fx p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dFx p) *
        ((t p.2 : ℝ) : ℂ))
      (Iy := fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fy p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dFy p) *
        ((t p.2 : ℝ) : ℂ))
      (Iu := fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * U p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * 0) *
        ((t p.2 : ℝ) : ℂ)) (a := (a : ℂ)) (b := (b : ℂ)) (K := K) ?_
      (mk ix (integrableOn_sub_div_mul_of_integrableOn hc hmin jx)) (mk iy (integrableOn_sub_div_mul_of_integrableOn hc hmin jy)) (mk iu (by simp))]
  · ring
  · filter_upwards [ae_restrict_of_ae hF, ae_restrict_of_ae hdF] with p h1 h2
    rw [h1, h2]
    ring

private theorem height_lin (c o lo hi : ℝ) (t : ℝ → ℝ) (ht : Continuous t)
    {Fz Fx Fy U dFz dFx dFy : ℝ × ℝ → ℂ} {a b : ℝ} {K : ℂ}
    (hF : ∀ᵐ p ∂volume, Fz p = a * Fx p + b * Fy p + K * U p)
    (hdF : ∀ᵐ p ∂volume, dFz p = a * dFx p + b * dFy p)
    (ix : IntegrableOn Fx (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)))
    (iy : IntegrableOn Fy (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)))
    (iu : IntegrableOn U (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)))
    (jx : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * dFx p) (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)))
    (jy : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * dFy p) (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o))) :
    heightStripMoment c o lo hi (fun r => r) Fz dFz t =
      (a : ℂ) * heightStripMoment c o lo hi (fun r => r) Fx dFx t +
        (b : ℂ) * heightStripMoment c o lo hi (fun r => r) Fy dFy t +
        K * heightStripMoment c o lo hi (fun r => r) U (fun _ => 0) t := by
  have hs := isCompact_Icc_prod_Icc lo hi (min c o) (max c o)
  have mk : ∀ {F dF : ℝ × ℝ → ℂ}, IntegrableOn F (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) →
      IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * dF p) (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) →
      IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) *
        (((fun r : ℝ => r) p.1 * t p.1 : ℝ) : ℂ)) (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) := by
    intro F dF h1 h2
    have i1 := integrableOn_mul_ofReal_of_continuous hs (W := fun p : ℝ × ℝ => 1 / (c - o) * (p.1 * t p.1)) (by fun_prop) h1
    have i2 := integrableOn_mul_ofReal_of_continuous hs (W := fun p : ℝ × ℝ => (p.2 - o) / (c - o) * t p.1) (by fun_prop) h2
    refine (i1.add i2).congr_fun (fun p _ => ?_) hs.measurableSet
    simp only [Pi.add_apply]
    push_cast
    ring
  unfold heightStripMoment
  rw [setIntegral_linear_combination_three_of_ae_eq (Ix := fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fx p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFx p) *
        (((fun r : ℝ => r) p.1 * t p.1 : ℝ) : ℂ))
      (Iy := fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * Fy p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dFy p) *
        (((fun r : ℝ => r) p.1 * t p.1 : ℝ) : ℂ))
      (Iu := fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * U p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * 0) *
        (((fun r : ℝ => r) p.1 * t p.1 : ℝ) : ℂ)) (a := (a : ℂ)) (b := (b : ℂ)) (K := K) ?_
      (mk ix jx) (mk iy jy) (mk iu (by simp))]
  · ring
  · filter_upwards [ae_restrict_of_ae hF, ae_restrict_of_ae hdF] with p h1 h2
    rw [h1, h2]
    ring

theorem presMoment_affine (S : FaceSegment) (_hS : IsFaceSegment S)
    (hrad : S.radial → S.level ≠ 0 ∧ 0 ≤ min S.level S.other) (m : ℕ) (Q Q' : Space → Space)
    (hQ : IsGradientField Q) (hQ' : IsGradientField Q') (a b C e e' e'' : ℝ)
    (hC : potentialOf (a • Q + b • Q') =ᵐ[volume] fun y => a * potentialOf Q y + b * potentialOf Q' y + C) (d : ℕ) :
    S.moment true (fun p => presMode m 0 (fun y => potentialOf (a • Q + b • Q') y - e'') p.1 p.2)
        (fun p => modeVec m 0 (a • Q + b • Q') p.1 p.2 0) (fun p => modeVec m 0 (a • Q + b • Q') p.1 p.2 2) d =
      (a : ℂ) * S.moment true (fun p => presMode m 0 (fun y => potentialOf Q y - e) p.1 p.2)
          (fun p => modeVec m 0 Q p.1 p.2 0) (fun p => modeVec m 0 Q p.1 p.2 2) d +
        (b : ℂ) * S.moment true (fun p => presMode m 0 (fun y => potentialOf Q' y - e') p.1 p.2)
          (fun p => modeVec m 0 Q' p.1 p.2 0) (fun p => modeVec m 0 Q' p.1 p.2 2) d +
        ((C - e'' + a * e + b * e' : ℝ) : ℂ) * S.moment true (fun _ => 1) (fun _ => 0) (fun _ => 0) d := by
  have hA := MeshDataAffineModes.gradient_modes_affine m Q Q' hQ hQ' a b C e e' e'' hC 0
  have hF : ∀ᵐ p : ℝ × ℝ ∂volume,
      presMode m 0 (fun y => potentialOf (a • Q + b • Q') y - e'') p.1 p.2 =
        (a : ℂ) * presMode m 0 (fun y => potentialOf Q y - e) p.1 p.2 +
        (b : ℂ) * presMode m 0 (fun y => potentialOf Q' y - e') p.1 p.2 +
        ((C - e'' + a * e + b * e' : ℝ) : ℂ) * (fun _ : ℝ × ℝ => (1 : ℂ)) p := by
    filter_upwards [hA] with p hp
    rw [hp.1, presMode_one]
  have hr0 : ∀ᵐ p : ℝ × ℝ ∂volume, modeVec m 0 (a • Q + b • Q') p.1 p.2 0 =
      (a : ℂ) * modeVec m 0 Q p.1 p.2 0 + (b : ℂ) * modeVec m 0 Q' p.1 p.2 0 := hA.mono (fun p hp => hp.2 0)
  have hz2 : ∀ᵐ p : ℝ × ℝ ∂volume, modeVec m 0 (a • Q + b • Q') p.1 p.2 2 =
      (a : ℂ) * modeVec m 0 Q p.1 p.2 2 + (b : ℂ) * modeVec m 0 Q' p.1 p.2 2 := hA.mono (fun p hp => hp.2 2)
  have iP := fun r₁ r₂ z₁ z₂ => MeshDataAffineModes.gradient_modes_integrable m Q hQ 0 e r₁ r₂ z₁ z₂
  have iP' := fun r₁ r₂ z₁ z₂ => MeshDataAffineModes.gradient_modes_integrable m Q' hQ' 0 e' r₁ r₂ z₁ z₂
  have iU : ∀ r₁ r₂ z₁ z₂ : ℝ, IntegrableOn (fun _ : ℝ × ℝ => (1 : ℂ)) (Set.Icc r₁ r₂ ×ˢ Set.Icc z₁ z₂) :=
    fun r₁ r₂ z₁ z₂ => continuousOn_const.integrableOn_compact (isCompact_Icc_prod_Icc r₁ r₂ z₁ z₂)
  unfold FaceSegment.moment
  by_cases hr : S.radial = true
  · simp only [hr, ite_true]
    obtain ⟨hc, hmin⟩ := hrad hr
    exact radial_lin S.level S.other S.lo S.hi (S.test d) (test_continuous S d) hc hmin hF hr0
      (iP _ _ _ _).1 (iP' _ _ _ _).1 (iU _ _ _ _) ((iP _ _ _ _).2 0) ((iP' _ _ _ _).2 0)
  · simp only [hr, ite_true, Bool.false_eq_true, ite_false]
    exact height_lin S.level S.other S.lo S.hi (S.test d) (test_continuous S d) hF hz2
      (iP _ _ _ _).1 (iP' _ _ _ _).1 (iU _ _ _ _) ((iP _ _ _ _).2 2) ((iP' _ _ _ _).2 2)

end MeshGaugeLinearMoment

end CellFormula

end CellCert

end Breakdown
