/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StrainFaceHeightNormal
public import NavierStokes.Unforced.FracCell.ModeRadialWeakProof
public import NavierStokes.Unforced.FracCell.ModeWeakIdentity

/-!
# Radial integration by parts for the angular modes of the derivative in `z`

## Motivation

The proof that the strain moments on a face of a cell are linear in the data of the cell
integrates by parts in `r` on the rectangle of the cell. For the derivative in `z` of the
velocity this needs the weak form of `∂_r ∂_z v` for angular modes. This module proves it. It
serves the analogue with fractional dissipation, in the strain moments on the faces of a cell
(question `unforced`). The module is also in the import closure of the cell layer of the
unforced equations.

## The idea

For a field of second order `(v, G, H)`, the field `G' = H(·)(e_z)` is the derivative of the
gradient in the direction of the axis. It is measurable and square integrable, because `H` is.
Its mode with the indices `(a, 0)` is, by definition, the mode of the second derivative with
the indices `(a, 0, 2)`. The weak identity for modes says that, against smooth functions with
compact support in `r > 0`, the mode of `H` with the indices `(a, 0, 2)` is the weak radial
derivative of the mode of `G` with the indices `(a, 2)`. The general step of
`NavierStokes.Unforced.FracCell.ModeRadialWeakProof` then passes from such test functions to
products `ψ(r) t(z)` on the rectangle of the cell, with `ψ` of class `C¹` vanishing at `r₁` and
`r₂` and `t` continuous. It needs the integrability of the two modes on the rectangle, the
second with the weight `w` of the cell (`w(r) = r` if the cell touches the axis, `w = 1`
otherwise), and the bound `r - r₁ ≤ (1 + r₂ - r₁) w(r)`.

## Main results

* **all** `Breakdown.CellCert.CellFormula.radialMixedWeak_holds`: `RadialMixedWeakStatement`
  holds. That is: for a cell box `K` (`IsCellBox K`), a field of second order `(v, G, H)` of
  the class `m`, every `n : ℤ` and component `a`, every `ψ` of class `C¹` with
  `ψ(K.r₁) = ψ(K.r₂) = 0` and every continuous `t`,
  `∫ (ψ'(r) gradMode m n G a 2 + ψ(r) modeThird m n H a 0 2) t(z) = 0` over the rectangle of
  `K`.

The other three declarations of the module are private: the measurability and the square
integrability of `H(·)(e_z)`, and the identification of its modes.

## Relations

The statement is `Breakdown.CellCert.CellFormula.RadialMixedWeakStatement` of
`NavierStokes.Unforced.FracCell.StrainFaceHeightNormal`. The proof uses
`Breakdown.CellCert.CellFormula.modeWeakIdentity` of
`NavierStokes.Unforced.FracCell.ModeWeakIdentity` and
`Breakdown.CellCert.CellAnalysis.ModeRadialWeakInternal.rect_psi` of
`NavierStokes.Unforced.FracCell.ModeRadialWeakProof`.
`Breakdown.CellCert.CellFormula.radialMixedWeak_holds` is used in
`NavierStokes.Unforced.FracCell.StrainFaceGuarded`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.CertCell.LocalFaceHeight` import the module.

## What stays open

Nothing: the statement is proved for every cell box and every field of second order.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

/-- The mode of the third derivative in the directions `0` and axial is the radial component of the mode of
the gradient of `y ↦ H y axialUnit`: `modeThird m n H a 0 2 = gradMode m n (fun y => H y axialUnit) a 0`,
by definition. -/
theorem modeThird_axial (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3) :
    modeThird m n H a 0 2 = gradMode m n (fun y => H y axialUnit) a 0 := rfl

theorem radialMixedWeak_holds : RadialMixedWeakStatement := by
  intro K hK m v G H hs n a ψ hψ hψ1 hψ2 t ht
  set G' : Space → (Space →L[ℝ] Space) := fun y => H y axialUnit with hG'
  have hm' : AEStronglyMeasurable G' volume := CellAnalysis.ax_meas hs.measurable_second
  have hq' : Integrable (fun y => entrySq (G' y)) := CellAnalysis.axial_sq hs.measurable_second hs.second_two
  have hGl : LocallyIntegrable G' volume :=
    (SteadyCert.memLp_grad hm' hq').locallyIntegrable (by norm_num)
  have hF : ∀ R Z, IntegrableOn (gradMode m n G a 2) (Icc 0 R ×ˢ Icc (-Z) Z) :=
    fun R Z => modeHeightAxis m v G H hs n a R Z
  have hg : ∀ R Z, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m n H a 0 2 p)
      (Icc 0 R ×ˢ Icc (-Z) Z) := by
    intro R Z
    rw [modeThird_axial]
    exact ModeRadialWeakInternal.grad_on hGl n a R Z
  have hW : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ p ∈ tsupport φ, 0 < p.1) →
      ∫ p, ((fderiv ℝ φ p (1, 0) : ℝ) : ℂ) * gradMode m n G a 2 p =
        -∫ p, (φ p : ℂ) * modeThird m n H a 0 2 p :=
    fun φ h1 h2 h3 => (modeWeakIdentity m v G H hs n a φ h1 h2 h3).2.2.1
  have h0 : 0 ≤ K.r₁ := hK.r_order.1
  have h12 : K.r₁ < K.r₂ := hK.r_order.2
  have hz0 : 0 ≤ K.z₁ := hK.z_order.1
  have hsub : K.rect ⊆ Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂ := fun p hp =>
    ⟨⟨h0.trans hp.1.1, hp.1.2⟩, ⟨by linarith [hp.2.1, hp.2.2], hp.2.2⟩⟩
  have hFr : IntegrableOn (gradMode m n G a 2) K.rect := (hF K.r₂ K.z₂).mono_set hsub
  have hgr : IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeThird m n H a 0 2 p) K.rect := by
    rw [modeThird_axial]
    exact LowEntry.Internal.gradMode_int K hK m n hm' hq' a 0
  have hgm : AEStronglyMeasurable (modeThird m n H a 0 2) (volume.restrict K.rect) := by
    rw [modeThird_axial]
    exact (ModeRadialWeakInternal.grad_meas hm' n a K.r₂ K.z₂).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hwpos : ∀ r, 0 < r → 0 < K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs <;> linarith
  have hwn : ∀ r ∈ Icc K.r₁ K.r₂, 0 ≤ K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs <;> linarith [hr.1]
  have hwl : ∀ r ∈ Icc K.r₁ K.r₂, r - K.r₁ ≤ (1 + (K.r₂ - K.r₁)) * K.lineWeight r := by
    intro r hr
    simp only [CellBox.lineWeight]
    split_ifs with h
    · rw [h, sub_zero]
      have : 0 ≤ r := h0.trans hr.1
      nlinarith
    · linarith [hr.2]
  exact ModeRadialWeakInternal.rect_psi hF hg hW h0 h12 (CellAnalysis.lineWeight_cont K) hwpos hwn hwl
    hFr hgr hgm hψ hψ1 hψ2 ht

end Breakdown.CellCert.CellFormula
