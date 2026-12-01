/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.TailStatements
public import NavierStokes.Unforced.FracCell.RelTrace
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.StatementLemmas
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import PDE.Analysis.MeasureTheory.Lintegral
public import PDE.Analysis.MeasureTheory.Measurability

/-!
# The gradient mode of a label is square integrable on the half plane

The exterior estimate compares integrals over a region of the half plane and subtracts them, which
is legitimate only when they are finite. `Breakdown.CertCell.TailBand.labelGradFinite` proves that
for every perturbation with period `P > 0`, every azimuth order `mm` and label `ι`, the integral of
`|labelGrad mm ι G p|² · r` over the half plane is finite. The proof bounds the mode by an average
over time and angle with the inequality of Cauchy and Schwarz, and returns to Cartesian coordinates,
where `∫₀¹ ∫ |G|²` is finite. `NavierStokes.Unforced.CertCell.TailExteriorLinks` uses it.

## Motivation

The exterior estimate compares integrals over a region of the half plane and subtracts them.
This is legitimate only when they are finite. This module proves that the integral of
`|labelGrad|² r` over the half plane is finite for every label of a perturbation. It serves
the exterior part of the cell layer (question `unforced`).

## The idea

The mode at `(r, z)` is an average, over the time `τ ∈ (0, 1]` and the angle `φ ∈ (0, 2π]`,
of rotated values of `G(τ, ·)` on the circle through `(r, z)`, times a phase. By the
Cauchy-Schwarz inequality, `|G_ι(r, z)|²` is at most a constant times
`∫₀¹ ∫₀^{2π} |G(τ, cylPoint r φ z)|² dφ dτ`. Integrating against `r dr dz` over the half plane
and returning to Cartesian coordinates bounds the result by a constant times `∫₀¹ ∫ |G|²`,
which is finite for a perturbation. The proof works with a measurable majorant of `|G|`.

## Main results

* **all** `Breakdown.CertCell.TailBand.labelGradFinite`: the proposition `LabelGradFinite`.
  For every perturbation `(v, G, H, g)` with period `P > 0`, every azimuth order `mm` and
  label `ι`, the integral over the half plane of `|labelGrad mm ι G p|² · r` is finite.

The 12 other declarations are private: a measurable majorant, the bound of the cylinder
integral by the integral over space, and the Cauchy-Schwarz step.

## Relations

`Breakdown.CertCell.TailBand.LabelGradFinite` is defined in
`NavierStokes.Unforced.CertCell.TailStatements`. The proof uses the cylinder integral of
`NavierStokes.Unforced.FracCell.RelTrace`. The theorem is used by
`NavierStokes.Unforced.CertCell.TailExteriorLinks`, in
`Breakdown.CertCell.TailBand.exteriorConditionSound_of_square`.

## What stays open

Nothing: the statement is proved for every perturbation. The proof uses only that `G` is
measurable and that `∫₀¹ ∫ |G|²` is finite.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

open CellCert.CellAnalysis (cylPoint)
open CellCert.CellFormula.Internal.RelTrace (region cylF lintegral_cyl measurable_cylF)

private theorem measurable_cylPoint :
    Measurable (fun x : (ℝ × ℝ) × ℝ => cylPoint x.1.1 x.2 x.1.2) :=
  measurable_cylF

private theorem cyl_bound (h : Space → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p in halfPlane, ENNReal.ofReal p.1 * ∫⁻ φ in Ioc 0 (2 * Real.pi), h (cylPoint p.1 φ p.2)
      ≤ 2 * ∫⁻ y, h y := by
  have hm : Measurable (fun x : (ℝ × ℝ) × ℝ => ENNReal.ofReal x.1.1 * h (cylF x)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul (hh.comp measurable_cylF)
  have hreg : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict region =
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict]
    rfl
  calc ∫⁻ p in halfPlane, ENNReal.ofReal p.1 * ∫⁻ φ in Ioc 0 (2 * Real.pi), h (cylPoint p.1 φ p.2)
      ≤ ∫⁻ p in halfPlane, ENNReal.ofReal p.1 *
          (2 * ∫⁻ φ in Ioo (-Real.pi) Real.pi, h (cylPoint p.1 φ p.2)) := by
        refine lintegral_mono fun p => ?_
        gcongr
        exact lintegral_Ioc_le_two_mul_lintegral_Ioo _ fun θ => by rw [CellCert.CellAnalysis.cylPoint_add_two_pi]
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal p.1 *
          (2 * ∫⁻ φ in Ioo (-Real.pi) Real.pi, h (cylPoint p.1 φ p.2)) :=
        lintegral_mono_set fun p hp => ⟨hp.1, mem_univ _⟩
    _ = 2 * ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * h (cylF (p, φ)) := by
        rw [← lintegral_const_mul' _ _ (by norm_num)]
        refine lintegral_congr fun p => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [cylF]
        ring
    _ = 2 * ∫⁻ x in region, ENNReal.ofReal x.1.1 * h (cylF x) := by
        rw [hreg, lintegral_prod _ hm.aemeasurable]
    _ = 2 * ∫⁻ y, h y := by rw [lintegral_cyl]

private theorem norm_entry_le (A : Space →L[ℝ] Space) (φ : ℝ) (i j : Fin 3) :
    ‖axialRot (-φ) (A (axialRot φ (unitVector j))) i‖ ≤ ‖A‖ := by
  calc ‖axialRot (-φ) (A (axialRot φ (unitVector j))) i‖
      ≤ ‖axialRot (-φ) (A (axialRot φ (unitVector j)))‖ := PiLp.norm_apply_le _ i
    _ = ‖A (axialRot φ (unitVector j))‖ := rot_norm _ _
    _ ≤ ‖A‖ * ‖axialRot φ (unitVector j)‖ := A.le_opNorm _
    _ = ‖A‖ := by
        simp [rot_norm, unitVector]

private theorem enorm_modeGrad_le (ξ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (M : ℝ × Space → ℝ≥0∞) (hM : ∀ z : ℝ × Space, ‖G z.1 z.2‖ₑ ≤ M z) (y : Space)
    (ij : Fin 3 × Fin 3) :
    ‖modeGrad ξ G 0 y ij‖ₑ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ₑ *
      ∫⁻ τ in Ioc 0 1, ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, axialRot φ y) := by
  unfold modeGrad modeAverage
  rw [eNorm_mul]
  gcongr
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun τ => ?_)
  rw [intervalIntegral.integral_of_le (by positivity)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun φ => ?_)
  rw [eNorm_mul]
  have h1 : ‖Complex.exp (-(((2 * Real.pi * ξ.1 * τ + ξ.2 * φ : ℝ) : ℂ) * Complex.I))‖ₑ = 1 := by
    rw [← ofReal_norm, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      ENNReal.ofReal_one]
  rw [h1, one_mul]
  simp only [zero_add]
  calc ‖((axialRot (-φ) (G τ (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1 : ℝ) : ℂ)‖ₑ
      = ENNReal.ofReal ‖axialRot (-φ) (G τ (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1‖ := by
        rw [← ofReal_norm, Complex.norm_real]
    _ ≤ ENNReal.ofReal ‖G τ (axialRot φ y)‖ := ENNReal.ofReal_le_ofReal (norm_entry_le _ _ _ _)
    _ = ‖G τ (axialRot φ y)‖ₑ := ofReal_norm _
    _ ≤ M (τ, axialRot φ y) := hM (τ, axialRot φ y)

private theorem labelGrad_bound (mm : ℕ) (ι : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (M : ℝ × Space → ℝ≥0∞) (hMm : Measurable M) (hM : ∀ z : ℝ × Space, ‖G z.1 z.2‖ₑ ≤ M z)
    (p : ℝ × ℝ) :
    ENNReal.ofReal (cnormSq (labelGrad mm ι G p)) ≤
      9 * ‖(1 / (2 * Real.pi) : ℂ)‖ₑ ^ 2 * (volume (Ioc (0 : ℝ) 1) * volume (Ioc 0 (2 * Real.pi))) *
        ∫⁻ τ in Ioc 0 1, ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, cylPoint p.1 φ p.2) ^ 2 := by
  set c : ℝ≥0∞ := ‖(1 / (2 * Real.pi) : ℂ)‖ₑ
  set μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))
  set K : ℝ × ℝ → ℝ≥0∞ := fun x => M (x.1, cylPoint p.1 x.2 p.2)
  have hc : Measurable (fun x : ℝ × ℝ => cylPoint p.1 x.2 p.2) :=
    (measurable_cylPoint.comp (measurable_prodMk_left (x := p))).comp measurable_snd
  have hK : Measurable K := hMm.comp (measurable_fst.prodMk hc)
  have hI : ∫⁻ τ in Ioc 0 1, ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, axialRot φ (planePoint p)) =
      ∫⁻ x, K x ∂μ := by
    rw [lintegral_prod _ hK.aemeasurable]
    simp only [K, rot_plane]
  have hI2 : ∫⁻ x, K x ^ 2 ∂μ =
      ∫⁻ τ in Ioc 0 1, ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, cylPoint p.1 φ p.2) ^ 2 := by
    rw [lintegral_prod _ (hK.pow_const 2).aemeasurable]
  have hμ : μ univ = volume (Ioc (0 : ℝ) 1) * volume (Ioc 0 (2 * Real.pi)) := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  have hentry : ∀ ij, ‖labelGrad mm ι G p ij‖ₑ ^ 2 ≤ c ^ 2 * (μ univ * ∫⁻ x, K x ^ 2 ∂μ) := by
    intro ij
    calc ‖labelGrad mm ι G p ij‖ₑ ^ 2 ≤ (c * ∫⁻ x, K x ∂μ) ^ 2 := by
          gcongr
          rw [← hI]
          exact enorm_modeGrad_le _ G M hM _ ij
      _ = c ^ 2 * (∫⁻ x, K x ∂μ) ^ 2 := mul_pow _ _ _
      _ ≤ c ^ 2 * (μ univ * ∫⁻ x, K x ^ 2 ∂μ) := by
          gcongr
          exact sq_lintegral_le_measure_mul_lintegral_sq μ hK.aemeasurable
  have hsum : ENNReal.ofReal (cnormSq (labelGrad mm ι G p)) =
      ∑ ij, ‖labelGrad mm ι G p ij‖ₑ ^ 2 := by
    unfold cnormSq
    rw [ENNReal.ofReal_sum_of_nonneg (fun ij _ => by positivity)]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsum]
  calc ∑ ij, ‖labelGrad mm ι G p ij‖ₑ ^ 2
      ≤ ∑ _ij : Fin 3 × Fin 3, c ^ 2 * (μ univ * ∫⁻ x, K x ^ 2 ∂μ) :=
        Finset.sum_le_sum fun ij _ => hentry ij
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hμ, hI2,
          nsmul_eq_mul]
        push_cast
        ring

/-- The proposition `LabelGradFinite`. For every perturbation `(v, G, H, g)` with period `P > 0`,
every azimuth order `mm` and label `ι`, the integral over the half plane of
`|labelGrad mm ι G p|² · p.1` is finite. -/
theorem labelGradFinite : LabelGradFinite := by
  intro Γ P v G H g hv _ mm ι
  obtain ⟨M, hMm, hle, hae⟩ := exists_measurable_ge_ae_eq
    (hv.measurable_gradient.eNorm : AEMeasurable (fun z : ℝ × Space => ‖G z.1 z.2‖ₑ) volume)
  have hM : ∀ z : ℝ × Space, ‖G z.1 z.2‖ₑ ≤ M z := hle
  set C : ℝ≥0∞ := 9 * ‖(1 / (2 * Real.pi) : ℂ)‖ₑ ^ 2 *
    (volume (Ioc (0 : ℝ) 1) * volume (Ioc 0 (2 * Real.pi)))
  have hC : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top eNorm_ne_top))
      (ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)
  have hmeas : Measurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal q.1.1 *
      ∫⁻ φ in Ioc 0 (2 * Real.pi), M (q.2, cylPoint q.1.1 φ q.1.2) ^ 2) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul ?_
    exact Measurable.lintegral_prod_right'
      (f := fun w : ((ℝ × ℝ) × ℝ) × ℝ => M (w.1.2, cylPoint w.1.1.1 w.2 w.1.1.2) ^ 2)
      ((hMm.comp (measurable_fst.snd.prodMk
        (measurable_cylPoint.comp (measurable_fst.fst.prodMk measurable_snd)))).pow_const 2)
  have hae2 : ∀ᵐ τ : ℝ, ∀ᵐ y : Space, M (τ, y) = ‖G τ y‖ₑ :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hae
  have hfin : ∫⁻ τ in Icc (0 : ℝ) 1, 2 * ∫⁻ y, M (τ, y) ^ 2 < ⊤ := by
    calc ∫⁻ τ in Icc (0 : ℝ) 1, 2 * ∫⁻ y, M (τ, y) ^ 2
        = ∫⁻ τ in Icc (0 : ℝ) 1, 2 * ∫⁻ y, ‖G τ y‖ₑ ^ 2 := by
          refine lintegral_congr_ae ((ae_restrict_of_ae hae2).mono fun τ hτ => ?_)
          dsimp only
          rw [lintegral_congr_ae (hτ.mono fun y hy => by rw [hy])]
      _ ≤ ∫⁻ τ in Icc (0 : ℝ) 1, 2 * ∫⁻ y, ENNReal.ofReal 3 * ENNReal.ofReal (matSq (G τ y)) := by
          refine lintegral_mono fun τ => ?_
          gcongr with y
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (opNorm_sq_le_matSq _)
      _ = 2 * ENNReal.ofReal 3 * periodLIntegral (fun σ y => matSq (G σ y)) := by
          rw [periodLIntegral,
            ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
          refine lintegral_congr fun τ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
          hv.gradient_finite
  calc ∫⁻ p in halfPlane, ENNReal.ofReal (cnormSq (labelGrad mm ι G p) * p.1)
      ≤ ∫⁻ p in halfPlane, C * (ENNReal.ofReal p.1 * ∫⁻ τ in Ioc 0 1,
          ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, cylPoint p.1 φ p.2) ^ 2) := by
        refine lintegral_mono fun p => ?_
        have hc0 : 0 ≤ cnormSq (labelGrad mm ι G p) := Finset.sum_nonneg fun _ _ => by positivity
        rw [ENNReal.ofReal_mul hc0]
        calc ENNReal.ofReal (cnormSq (labelGrad mm ι G p)) * ENNReal.ofReal p.1
            ≤ (C * ∫⁻ τ in Ioc 0 1, ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, cylPoint p.1 φ p.2) ^ 2) *
                ENNReal.ofReal p.1 := by
              gcongr
              exact labelGrad_bound mm ι G M hMm hM p
          _ = _ := by ring
    _ = C * ∫⁻ τ in Ioc 0 1, ∫⁻ p in halfPlane, ENNReal.ofReal p.1 *
          ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, cylPoint p.1 φ p.2) ^ 2 := by
        rw [lintegral_const_mul' _ _ hC]
        congr 1
        refine (lintegral_congr fun p => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm).trans ?_
        exact lintegral_lintegral_swap
          (f := fun (p : ℝ × ℝ) (τ : ℝ) => ENNReal.ofReal p.1 *
            ∫⁻ φ in Ioc 0 (2 * Real.pi), M (τ, cylPoint p.1 φ p.2) ^ 2) hmeas.aemeasurable
    _ ≤ C * ∫⁻ τ in Ioc 0 1, 2 * ∫⁻ y, M (τ, y) ^ 2 := by
        gcongr with τ
        exact cyl_bound _ ((hMm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
    _ ≤ C * ∫⁻ τ in Icc 0 1, 2 * ∫⁻ y, M (τ, y) ^ 2 := by
        gcongr
        exact Ioc_subset_Icc_self
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) hfin

end TailBand

end CertCell

end Breakdown
