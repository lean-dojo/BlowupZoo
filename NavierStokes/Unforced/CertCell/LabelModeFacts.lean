/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.CertCell.LocalResolvedEnergy
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.MeasureTheory.Integral

/-!
# Modes of a periodic perturbation on a cell: square integrable, with weak derivatives

For a time-periodic field we transfer to its space-time modes on the rectangle of a cell what is
known for fields that do not depend on time: square integrability, and the weak derivatives of the
gradient mode in `r` and in `z`. The main result is
`Breakdown.CertCell.CellCalculus.labelModeFacts_holds`: `HarmonicLiftStatement` implies
`LabelModeFactsStatement`. `NavierStokes.Unforced.CertCell.CellLayerPartProofs`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeafParts` and
`NavierStokes.Unforced.CertCell.AssemblyTailGain` use it.

## Motivation

The estimates on one cell need, for each label, that the mode of the gradient of the
perturbation and the modes of its second derivative are square integrable on the rectangle
of the cell, and that the second derivative mode is the weak derivative of the gradient
mode in `r` and in `z`. These facts are known for fields that do not depend on time. The
module transfers them to the space-time modes, the proposition `LabelModeFactsStatement`.
It serves the cell calculus of the cell layer (question `unforced`).

## The idea

Every label `ι` is `harmonicMode ν n` for a time frequency `ν` and an angular index `n`
with `n + ν` even. By the harmonic lift, the mode of a combination `∑ C_{ab} G_{ab}` for the
label is the angular mode of the cosine part plus `i` times that of the sine part, almost
everywhere on the rectangle, and the same holds for the second derivative. The cosine and
sine parts are local fields of second order, for which the local statements give
measurability, the weighted square integrability and the two integrations by parts. Each
fact is linear or follows from `|x + i y|² ≤ 2|x|² + 2|y|²`, so it passes to the sum.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.labelModeFacts_holds`: `HarmonicLiftStatement`
  implies `LabelModeFactsStatement`. The conclusion, for a valid cell box `K`, a field
  `(v, G, H)` with `IsPeriodicSecondOrder`, a label `ι` and coefficients `C`: with
  `F = ∑ C_{ab} gradAt m ι G a b` and `F_c = ∑ C_{ab} slopeAt m ι H a b c`, the functions `F`
  and `F_c` are measurable on the rectangle, `lineWeight(r) |F|²` and `r |F_c|²` are
  integrable there, and for `C¹` test functions `ψ` that vanish on the two radial sides,
  respectively on the two height sides,
  `∫ lineWeight F_0 ψ = -∫ F ∂_r(lineWeight ψ)` and
  `∫ lineWeight F_2 ψ = -∫ lineWeight F ∂_z ψ`.
* **general lemma** `Breakdown.CertCell.CellCalculus.LabelModeFacts.Internal.exists_harmonic`: every
  label is `harmonicMode ν n` for some `ν`, `n` with `n + ν` even.
* **general lemma** `Breakdown.CertCell.CellCalculus.LabelModeFacts.Internal.weighted_sq_int`: if
  `f = g + i h` almost everywhere on the rectangle and `w |g|²`, `w |h|²` are integrable for
  a continuous weight `w ≥ 0`, then `w |f|²` is integrable.
* **all** `Breakdown.CertCell.CellCalculus.LabelModeFacts.Internal.radial_int`,
  `Breakdown.CertCell.CellCalculus.LabelModeFacts.Internal.height_int`: for a local field of
  second order, the integrands of the two integrations by parts are integrable on the
  rectangle.

There are 5 further lemmas, on the sign of `r` and of the line weight on a rectangle.

## Relations

The module uses, through the import `NavierStokes.Unforced.CertCell.LocalResolvedEnergy`,
the local statements on the modes of a local field (square integrability and the two
integrations by parts). The statement is defined in
`NavierStokes.Unforced.CertCell.CellCalculusStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeafParts` and
`NavierStokes.Unforced.CertCell.AssemblyTailGain`; its conclusion is the hypothesis of
`NavierStokes.Unforced.CertCell.LabelResolvedEnergy`.

The module uses the shared lemmas `PDE.Analysis.integral_eq_neg_of_add_I_mul` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The harmonic lift is a hypothesis; `NavierStokes.Unforced.CertCell.HarmonicProfiles` proves
it. Nothing else is assumed.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace LabelModeFacts.Internal

/-- Every label is `harmonicMode ν n` for some `ν`, `n` with `n + ν` even. -/
theorem exists_harmonic (ι : ℤ × ℤ) : ∃ ν n : ℤ, Even (n + ν) ∧ ι = harmonicMode ν n := by
  obtain ⟨i, j⟩ := ι
  refine ⟨2 * j - i, i, ⟨j, by ring⟩, ?_⟩
  simp only [harmonicMode, Prod.mk.injEq, true_and]
  omega

/-- If `f` is measurable, `f = g + i h` almost everywhere on the rectangle, and `w |g|²`, `w |h|²`
are integrable for a continuous `w ≥ 0`, then so is `w |f|²`. -/
theorem weighted_sq_int (K : CellBox) {w : ℝ × ℝ → ℝ} (hwc : Continuous w) (hw : ∀ p ∈ K.rect, 0 ≤ w p)
    {f g h : ℝ × ℝ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict K.rect))
    (hfe : ∀ᵐ p ∂(volume.restrict K.rect), f p = g p + Complex.I * h p)
    (hg : IntegrableOn (fun p => w p * ‖g p‖ ^ 2) K.rect) (hh : IntegrableOn (fun p => w p * ‖h p‖ ^ 2) K.rect) :
    IntegrableOn (fun p => w p * ‖f p‖ ^ 2) K.rect := by
  refine Integrable.mono' ((hg.const_mul 2).add (hh.const_mul 2))
    (hwc.aestronglyMeasurable.mul (hf.norm.pow 2)) ?_
  filter_upwards [hfe, ae_restrict_mem (CellCert.CellAnalysis.rect_meas K)] with p hp hpr
  have hw0 := hw p hpr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (by positivity)), hp]
  have := mul_le_mul_of_nonneg_left (norm_add_I_mul_sq_le (g p) (h p)) hw0
  simp only [Pi.add_apply]
  linarith

theorem combo_int (K : CellBox) {F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ} (hF : ∀ a b, IntegrableOn (F a b) K.rect)
    (κ : Fin 3 → Fin 3 → ℂ) : IntegrableOn (fun p => ∑ a : Fin 3, ∑ b : Fin 3, κ a b * F a b p) K.rect :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hF a b).const_mul _

theorem radial_int (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsLocalSecondOrderField v G H) (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ) (ψ : ℝ × ℝ → ℂ) (hψ : ContDiff ℝ 1 ψ)
    (h1 : ∀ z, ψ (K.r₁, z) = 0) (h2 : ∀ z, ψ (K.r₂, z) = 0) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * comboThird κ m n H 0 p * ψ p) K.rect ∧
    IntegrableOn (fun p => comboGrad κ m n G p *
      CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) K.rect := by
  have P := fun a b => LocalField.Internal.entryRadialParts K hK (m := m) hs n a b ψ hψ h1 h2
  constructor
  · have e : (fun p => (K.lineWeight p.1 : ℂ) * comboThird κ m n H 0 p * ψ p) = fun p =>
        ∑ a : Fin 3, ∑ b : Fin 3, κ a b * ((K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * ψ p) := by
      funext p
      simp only [comboThird, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    exact combo_int K (fun a b => (P a b).1) κ
  · have e : (fun p => comboGrad κ m n G p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) =
        fun p => ∑ a : Fin 3, ∑ b : Fin 3, κ a b *
          (gradMode m n G a b p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) := by
      funext p
      simp only [comboGrad, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    exact combo_int K (fun a b => (P a b).2.1) κ

open Breakdown.FracInternal.ModeHeightParts in
theorem height_int (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsLocalSecondOrderField v G H) (n : ℤ) (κ : Fin 3 → Fin 3 → ℂ) (ψ : ℝ × ℝ → ℂ)
    (hψ : ContDiff ℝ 1 ψ) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * comboThird κ m n H 2 p * ψ p) K.rect ∧
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * comboGrad κ m n G p * CellBox.heightDeriv ψ p) K.rect := by
  have hH1 : AEStronglyMeasurable (fun y => H y axialUnit) volume :=
    hs.measurable_second.apply_continuousLinearMap _
  have hH2 : Integrable (fun y => entrySq (H y axialUnit)) := col_entry hs.measurable_second hs.second_two 2
  have hGI := LowEntry.Internal.gradMode_int K hK m n hs.measurable_gradient hs.gradient_two
  have hHI := LowEntry.Internal.gradMode_int K hK m n hH1 hH2
  have F1 : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * modeThird m n H a b 2 p * ψ p) K.rect :=
    fun a b => bdd_int K (hHI a b) ψ hψ.continuous
  have F2 : ∀ a b, IntegrableOn
      (fun p => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p * CellBox.heightDeriv ψ p) K.rect :=
    fun a b => bdd_int K (hGI a b) (CellBox.heightDeriv ψ) (continuous_heightDeriv hψ)
  constructor
  · have e : (fun p => (K.lineWeight p.1 : ℂ) * comboThird κ m n H 2 p * ψ p) =
        fun p => ∑ a, ∑ b, κ a b * ((K.lineWeight p.1 : ℂ) * modeThird m n H a b 2 p * ψ p) := by
      funext p
      simp only [comboThird, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    exact combo_int K F1 κ
  · have e : (fun p => (K.lineWeight p.1 : ℂ) * comboGrad κ m n G p * CellBox.heightDeriv ψ p) =
        fun p => ∑ a, ∑ b, κ a b * ((K.lineWeight p.1 : ℂ) * gradMode m n G a b p * CellBox.heightDeriv ψ p) := by
      funext p
      simp only [comboGrad, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    exact combo_int K F2 κ

end LabelModeFacts.Internal

open LabelModeFacts.Internal in
/-- If `HarmonicLiftStatement` holds, then `LabelModeFactsStatement` holds. That is, on the
rectangle of a valid cell box and for a field with `IsPeriodicSecondOrder`, a combination of the
gradient modes of a label and the same combinations of the modes of the second derivative are
measurable, square integrable with the weights `lineWeight` and `r`, and linked by integration by
parts in `r` and in `z`. The proof writes the label as `harmonicMode ν n`, splits each mode by the
lift into the mode of the cosine part plus `i` times that of the sine part, and combines the local
facts `localModeSquareIntegrable`, `localModeRadialParts` and `localModeHeightParts` of the two
parts. -/
theorem labelModeFacts_holds (h1 : HarmonicLiftStatement) : LabelModeFactsStatement := by
  intro K hK m v G H hP ι C
  obtain ⟨ν, n, hev, rfl⟩ := exists_harmonic ι
  obtain ⟨hc, hs, hprof⟩ := h1 m v G H hP ν
  have hpt : ∀ᵐ p ∂(volume.restrict K.rect),
      (∑ a : Fin 3, ∑ b : Fin 3, C a b * gradAt m (harmonicMode ν n) G a b p)
          = comboGrad C m n (harmonicCos ν G) p + Complex.I * comboGrad C m n (harmonicSin ν G) p ∧
        ∀ c, (∑ a : Fin 3, ∑ b : Fin 3, C a b * slopeAt m (harmonicMode ν n) H a b c p)
          = comboThird C m n (harmonicCos ν H) c p + Complex.I * comboThird C m n (harmonicSin ν H) c p := by
    filter_upwards [CellCert.CellAnalysis.ae_rect_pos K hK, ae_restrict_of_ae (hprof n hev)] with p hp hq
    obtain ⟨-, hg, hh⟩ := hq hp
    refine ⟨?_, fun c => ?_⟩
    · rw [comboGrad, comboGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hg]
      ring
    · rw [comboThird, comboThird, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hh]
      ring
  have qc := localModeSquareIntegrable K hK m _ _ _ hc n C
  have qs := localModeSquareIntegrable K hK m _ _ _ hs n C
  have hFm : AEStronglyMeasurable (fun p => ∑ a : Fin 3, ∑ b : Fin 3, C a b * gradAt m (harmonicMode ν n) G a b p)
      (volume.restrict K.rect) :=
    (qc.1.add (aestronglyMeasurable_const.mul qs.1)).congr (hpt.mono fun p hp => hp.1.symm)
  have hTm : ∀ c, AEStronglyMeasurable
      (fun p => ∑ a : Fin 3, ∑ b : Fin 3, C a b * slopeAt m (harmonicMode ν n) H a b c p)
      (volume.restrict K.rect) := fun c =>
    (((qc.2.2 c).1).add (aestronglyMeasurable_const.mul (qs.2.2 c).1)).congr (hpt.mono fun p hp => (hp.2 c).symm)
  dsimp only
  refine ⟨hFm, ?_, fun c => ⟨hTm c, ?_⟩, ?_, ?_⟩
  · exact weighted_sq_int K ((CellCert.CellAnalysis.lineWeight_cont K).comp continuous_fst) (CellCert.CellAnalysis.lineWeight_fst_nonneg K)
      hFm (hpt.mono fun p hp => hp.1) qc.2.1 qs.2.1
  · exact weighted_sq_int K continuous_fst (fun _ hp => CellCert.CellAnalysis.fst_nonneg K hK hp) (hTm c) (hpt.mono fun p hp => hp.2 c)
      (qc.2.2 c).2 (qs.2.2 c).2
  · intro ψ hψ e1 e2
    have rc := radial_int K hK (m := m) hc n C ψ hψ e1 e2
    have rs := radial_int K hK (m := m) hs n C ψ hψ e1 e2
    refine integral_eq_neg_of_add_I_mul ?_ ?_ rc.1 rs.1 rc.2 rs.2 (localModeRadialParts K hK m _ _ _ hc n C ψ hψ e1 e2)
      (localModeRadialParts K hK m _ _ _ hs n C ψ hψ e1 e2)
    · filter_upwards [hpt] with p hp
      rw [hp.2 0]
      ring
    · filter_upwards [hpt] with p hp
      rw [hp.1]
      ring
  · intro ψ hψ e1 e2
    have rc := height_int K hK (m := m) hc n C ψ hψ
    have rs := height_int K hK (m := m) hs n C ψ hψ
    refine integral_eq_neg_of_add_I_mul ?_ ?_ rc.1 rs.1 rc.2 rs.2 (localModeHeightParts K hK m _ _ _ hc n C ψ hψ e1 e2)
      (localModeHeightParts K hK m _ _ _ hs n C ψ hψ e1 e2)
    · filter_upwards [hpt] with p hp
      rw [hp.2 2]
      ring
    · filter_upwards [hpt] with p hp
      rw [hp.1]
      ring

end Breakdown.CertCell.CellCalculus
