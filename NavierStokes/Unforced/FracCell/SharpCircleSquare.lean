/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.SharpYSharpSupremum
public import NavierStokes.Unforced.FracCell.LowEntry
public import PDE.Analysis.Lp.Functions

/-!
# The angular modes of a field of second order are square summable on almost every circle

## Motivation

The bounds on a circle for the wave sum of a cell are stated under the hypothesis that the
squares of the unresolved modes are summable at the point `(r, z)`. This module proves that
hypothesis for almost every point of the rectangle of a cell. It serves the analogue with
fractional dissipation (the bound for one cell of the fractional cell system), and the cell
layer of the unforced chain reaches it too (question `unforced`).

## The idea

A square integrable function on `ℝ³` is square integrable on almost every circle about the
axis. A sixth power integrable function is in `L⁶`, hence in `L²`, on almost every circle.
The frame components of a function are bounded by its norm, so they are square integrable on
these circles too. The angular modes of order `n m` are Fourier coefficients on the circle,
so their squares are summable by the inequality of Bessel. The unresolved part of a mode
differs from the mode only for the finitely many resolved `n`, and a change of finitely many
terms does not affect summability.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.sharpCircleSquare_holds`: `SharpCircleSquareStatement`
  holds. For form data, cell data with an axisymmetric weight and an admissible tuple, for
  almost every `p` in the rectangle the families `n ↦ sumSq (sharpGrad c K S x n p)` and
  `n ↦ vecSq (sharpVel c K S x n p)` are summable over `ℤ`.

The module has 5 further public lemmas on slices and Fourier coefficients.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.SharpCircleSquareStatement` and the unresolved
parts are defined in `NavierStokes.Unforced.FracCell.SharpYSharpSupremum` and
`NavierStokes.Unforced.FracCell.SharpYChargeSt`; the module also uses
`NavierStokes.Unforced.FracCell.LowEntry`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and `rect_le` by
`NavierStokes.Unforced.FracCell.SliceMeasurable`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.rect_le` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing: the statement is proved for every admissible tuple.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.SharpCircleSquare.Internal

open SteadyCert Assembly
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal

theorem coef_summable {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioo (-π) π))) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun n : ℤ => ‖(1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) * f θ‖ ^ 2) := by
  have hab : -π < π := by linarith [Real.pi_pos]
  have hf' : MemLp f 2 (volume.restrict (Ioc (-π) π)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hs := (hasSum_sq_fourierCoeffOn hab hf').summable
  have hinj : Function.Injective (fun n : ℤ => n * (m : ℤ)) := by
    intro a b h
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    exact mul_right_cancel₀ hm0 h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ∀ n : ℤ, AddCircle.fourierCoeffOn hab f (n * (m : ℤ)) = (1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) * f θ := by
    intro n
    rw [fourierCoeffOn_eq_integral _ _ hab, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, Complex.real_smul]
    congr 1
    · push_cast; ring
    · congr 1
      funext θ
      rw [smul_eq_mul, fourier_coe_apply]
      congr 2
      simp only [azimuth]
      push_cast
      field_simp
      ring
  refine (hs.comp_injective hinj).congr (fun n => ?_)
  simp only [Function.comp_apply, e]

theorem slice_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Space → E} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqt : q ≠ ⊤) (hX : MemLp X q volume) :
    ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      MemLp (fun θ => X (cylPoint p.1 θ p.2)) q (volume.restrict (Ioo (-π) π)) := by
  set g : Space → ℝ≥0∞ := fun y => ‖X y‖ₑ ^ q.toReal with hg
  have hgm : AEMeasurable g volume := hX.aestronglyMeasurable.eNorm.pow_const _
  have hfin : ∫⁻ y, g y < ⊤ := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hqt hX.eLpNorm_lt_top
  have hF : AEStronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => X (cylArg w)) muU :=
    hX.aestronglyMeasurable.comp_quasiMeasurePreserving qmp
  rw [muU_def] at hF
  have hslice := hF.prodMk_left
  have hH : AEMeasurable (fun w : (ℝ × ℝ) × ℝ => ENNReal.ofReal w.1.1 * g (cylArg w))
      ((volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).prod (volume.restrict (Ioo (-π) π))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst.fst).aemeasurable.mul
      (hgm.comp_quasiMeasurePreserving (muU_def ▸ qmp))
  have hint : ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal p.1 * g (cylArg (p, θ)) = ∫⁻ y, g y := by
    rw [← key g, muU_def, lintegral_prod _ hH]
  have hae := ae_lt_top' hH.lintegral_prod_right' (by rw [hint]; exact hfin.ne)
  filter_upwards [hslice, hae, ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p h1 h2 h3
  have hr : 0 < p.1 := h3.1
  refine (memLp_iff_eLpNorm_of_ne_zero hq0).2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt (f := fun θ => X (cylPoint p.1 θ p.2)) h1]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h2
  intro htop
  have h5 : ∫⁻ θ in Ioo (-π) π, g (cylArg (p, θ)) = ⊤ := htop
  rw [h5, ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne'] at h2
  exact lt_irrefl _ h2

theorem grad_ae (K : CellBox) (hK : IsCellBox K) {m : ℕ} (hm : 1 ≤ m) {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsSecondOrderField m v G H) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∀ a b : Fin 3, Summable (fun n : ℤ => ‖gradMode m n G a b p‖ ^ 2) := by
  have h2 : MemLp G 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hs.measurable_gradient).2 ((hs.gradient_two.const_mul 3).mono'
      ((hs.measurable_gradient.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact SteadyCert.norm_sq_le (G y)
  filter_upwards [ae_mono (rect_le K hK) (slice_memLp two_ne_zero ENNReal.ofNat_ne_top h2)] with p hp a b
  have hf := PDE.Analysis.memLp_two_comp_of_norm_le hp (fun θ M => (frameMat θ M a b : ℂ))
    (Complex.continuous_ofReal.comp (frameMat_cont a b))
    (fun θ M => by rw [Complex.norm_real, Real.norm_eq_abs]; exact frameMat_abs_le θ M a b)
  have e : (fun n : ℤ => ‖gradMode m n G a b p‖ ^ 2) = fun n : ℤ => ‖(1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) *
        (frameMat θ (G (cylPoint p.1 θ p.2)) a b : ℂ)‖ ^ 2 := by
    funext n; rw [gradMode_eq]; rfl
  rw [e]
  exact coef_summable hf hm

theorem vel_ae (K : CellBox) (hK : IsCellBox K) {m : ℕ} (hm : 1 ≤ m) {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsSecondOrderField m v G H) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∀ a : Fin 3,
      Summable (fun n : ℤ => ‖modeVec m n v p.1 p.2 a‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-π) π)) := ⟨by simp⟩
  filter_upwards [ae_mono (rect_le K hK) (slice_memLp (by norm_num) ENNReal.ofNat_ne_top hs.velocity_six)]
    with p hp a
  have hp2 := hp.mono_exponent (p := 2) (by norm_num)
  have hf := PDE.Analysis.memLp_two_comp_of_norm_le hp2 (fun θ u => (frameVec θ u a : ℂ))
    (Complex.continuous_ofReal.comp (frameVec_cont a))
    (fun θ u => by rw [Complex.norm_real, Real.norm_eq_abs, frameVec_eq]; exact inner_unit_bound θ u a)
  have e : (fun n : ℤ => ‖modeVec m n v p.1 p.2 a‖ ^ 2) = fun n : ℤ => ‖(1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) *
        (frameVec θ (v (cylPoint p.1 θ p.2)) a : ℂ)‖ ^ 2 := by
    funext n; rw [modeVec_eq]; rfl
  rw [e]
  exact coef_summable hf hm

end Breakdown.CellCert.CellAnalysis.SharpCircleSquare.Internal

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly SharpParts SharpCircleSquare.Internal

theorem sharpCircleSquare_holds : SharpCircleSquareStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx
  have hm : 1 ≤ c.order := le_trans (by norm_num) hc.base.order_ge
  filter_upwards [grad_ae K hd.box hm hx.1, vel_ae K hd.box hm hx.1] with p hg hv
  have hfin : ∀ᶠ n in Filter.cofinite, n ∉ S.resolved := S.resolved.finite_toSet.eventually_cofinite_notMem
  constructor
  · have hsum : Summable (fun n : ℤ => sumSq (fun a b => gradMode c.order n x.2.1 a b p)) := by
      unfold sumSq
      exact summable_sum (fun a _ => summable_sum (fun b _ => hg a b))
    refine hsum.congr_cofinite ?_
    filter_upwards [hfin] with n hn
    have e : sharpGrad c K S x n p = fun a b => gradMode c.order n x.2.1 a b p := by
      funext a b; simp [sharpGrad, lowGrad, hn]
    rw [e]
  · have hsum : Summable (fun n : ℤ => vecSq (fun a => modeVec c.order n x.1 p.1 p.2 a)) := by
      unfold vecSq
      exact summable_sum (fun a _ => hv a)
    refine hsum.congr_cofinite ?_
    filter_upwards [hfin] with n hn
    have e : sharpVel c K S x n p = fun a => modeVec c.order n x.1 p.1 p.2 a := by
      funext a; simp [sharpVel, lowVel, hn]
    rw [e]

end Breakdown.CellCert.CellAnalysis

