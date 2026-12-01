/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs
public import NavierStokes.Unforced.FracCell.ModeRadialPartsA
public import NavierStokes.Unforced.FracCell.ModeHeightParts
public import NavierStokes.Unforced.FracCell.ModeSquareIntegrable
public import NavierStokes.Unforced.FracCell.ResolvedEnergy
import PDE.Analysis.MeasureTheory.Integral

/-!
# Square integrability and integration by parts for combinations of modes on a cell

For a local field of second order, complex combinations of the modes of the gradient and of the
second derivative are square integrable on a cell box, with the weights `lineWeight` and `r`, and
integrate by parts in `r` and in `z`. The three facts are
`Breakdown.CertCell.LocalField.localModeSquareIntegrable`, `localModeRadialParts` and
`localModeHeightParts`. The test functions are `C¹` and vanish on the two radial faces, or on the
two height faces, and `NavierStokes.Unforced.CertCell.LabelModeFacts` uses the three theorems for
the cosine and sine harmonics.

## Motivation

The energies of a cell are defined for complex combinations of the nine modes of the
gradient and of the second derivative, for example the three curl components. The estimates
for them need three facts on a cell box: the combinations are square integrable with the
right weights, and they can be integrated by parts in `r` and in `z` against functions that
vanish on the faces. This module proves the three facts for fields without the class
symmetry. It serves the cell calculus of the cell layer (question `unforced`).

## The idea

A mode at `(r, z)` is an average over a circle, so by the Cauchy-Schwarz inequality the
integral of `r |mode|²` over a rectangle is at most the integral of the square of the field
over the solid ring. This gives square integrability of the modes of `G` with the line weight
and of the modes of `H` with the weight `r`, and of every finite combination. The weak second
derivative gives the weak derivatives of the modes of `G` in `r` and `z` against test
functions supported in `r > 0`. On a cell box the identity extends to `C¹` functions that
vanish on the two radial faces, or on the two height faces; in the radial case the derivative
falls on the line weight times the test function.

## Main results

* **all** `Breakdown.CertCell.LocalField.localModeSquareIntegrable`: the proposition
  `LocalModeSquareIntegrableStatement`. For every local field of second order, cell box `K`,
  `n` and coefficients `κ`, `comboGrad κ m n G` is measurable on the rectangle and its square
  times the line weight is integrable, and each `comboThird κ m n H c` is measurable with
  `r |comboThird κ m n H c|²` integrable.
* **all** `Breakdown.CertCell.LocalField.localModeGradSquare`: the proposition
  `LocalModeGradSquareStatement`, the same for one entry `gradMode m n G a b`.
* **all** `Breakdown.CertCell.LocalField.localModeRadialParts`: the proposition
  `LocalModeRadialPartsStatement`: for `ψ` of class `C¹` on the plane that vanishes on
  `r = r₁` and `r = r₂`, the integral of `w comboThird κ m n H 0 ψ` over the box equals minus
  the integral of `comboGrad κ m n G` times the radial derivative of `w ψ`, with `w` the line
  weight.
* **all** `Breakdown.CertCell.LocalField.localModeHeightParts`: the proposition
  `LocalModeHeightPartsStatement`: for `ψ` that vanishes on `z = z₁` and `z = z₂`, the
  integral of `w comboThird κ m n H 2 ψ` equals minus the integral of `w comboGrad κ m n G`
  times the height derivative of `ψ`.
* **all** `Breakdown.CertCell.LocalField.Internal.entryRadialParts`: the radial identity for
  one entry, with the integrability of both integrands.
* **all** `Breakdown.CertCell.LocalField.Internal.weakRadialPair` and
  `Breakdown.CertCell.LocalField.Internal.weakHeightPair`: the weak derivatives of
  `gradMode m n G a b` in `r` and in `z` against smooth test functions with compact support
  in `r > 0`.

There are 6 further lemmas on local integrability, integrability on the rectangle and
measurability.

* **general lemma** `Breakdown.CertCell.LocalField.third_weighted_n`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The statements are defined in `NavierStokes.Unforced.CertCell.LocalFieldDefs`. The proofs use
the internal lemmas of `NavierStokes.Unforced.FracCell.ModeSquareIntegrable`,
`NavierStokes.Unforced.FracCell.ModeRadialPartsA` and
`NavierStokes.Unforced.FracCell.ModeHeightParts`.
`NavierStokes.Unforced.CertCell.LabelModeFacts`,
`NavierStokes.Unforced.CertCell.LabelRowProfileSspLocal`,
`NavierStokes.Unforced.CertCell.HarmonicSideData` and
`NavierStokes.Unforced.CertCell.AssemblyTopBoundCore` use the results.

## What stays open

Nothing: the statements are proved for every local field of second order and every cell box.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula

/-- The proposition `LocalModeGradSquareStatement`. For a local field of second order, a valid cell
box `K` and all `m`, `n`, `a`, `b`, `gradMode m n G a b` is measurable on `K.rect` and
`K.lineWeight r * ‖gradMode m n G a b p‖²` is integrable there. -/
theorem localModeGradSquare : LocalModeGradSquareStatement := by
  intro K hK m v G H hs n a b
  exact ⟨ModeGradSquare.Internal.gm_meas K hK m n hs.measurable_gradient a b,
    ModeGradSquare.Internal.gm_sq K hK m n hs.measurable_gradient hs.gradient_two a b⟩

open ModeSquareIntegrable.Internal ModeGradSquare.Internal LowEntry.Internal in
/-- The proposition `LocalModeSquareIntegrableStatement`. For every local field of second order,
valid cell box `K`, `n` and coefficients `κ`, `comboGrad κ m n G` is measurable on the rectangle and
its square times the line weight is integrable, and each `comboThird κ m n H c` is measurable with
`r |comboThird κ m n H c|²` integrable. -/
theorem localModeSquareIntegrable : LocalModeSquareIntegrableStatement := by
  intro K hK m v G H hs n κ
  have hg := combo_sq K (fun p => K.lineWeight p.1)
    (((CellCert.CellAnalysis.lineWeight_cont K).comp continuous_fst).aestronglyMeasurable)
    (fun p hp => by
      have h1 : K.r₁ ≤ p.1 := hp.1.1
      unfold CellBox.lineWeight
      split_ifs
      · linarith [hK.r_order.1]
      · exact zero_le_one)
    (gradMode m n G) (fun a b => gm_meas K hK m n hs.measurable_gradient a b)
    (fun a b => gm_sq K hK m n hs.measurable_gradient hs.gradient_two a b) κ
  refine ⟨hg.1, hg.2, fun c => ?_⟩
  exact combo_sq K (fun p => p.1) continuous_fst.aestronglyMeasurable
    (fun p hp => le_trans hK.r_order.1 hp.1.1)
    (fun a b => modeThird m n H a b c) (fun a b => th_meas K hK m n hs.measurable_second a b c)
    (fun a b => th_sq K hK m n hs.measurable_second hs.second_two a b c) κ

namespace Internal

open ModeRadialPartsA.Internal

theorem weakRadialPair {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hpos : ∀ p ∈ tsupport φ, 0 < p.1) :
    ∫ p, ((fderiv ℝ φ p (1, 0) : ℝ) : ℂ) * gradMode m n G a b p = -∫ p, (φ p : ℂ) * modeThird m n H a b 0 p := by
  have hgm : ∀ p : ℝ × ℝ, gradMode m n G a b p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (entryQ a b (Real.cos θ, Real.sin θ) (G (cylPoint p.1 θ p.2)) : ℂ) := by
    intro p
    simp only [gradMode, modeMat, entryQ_apply]
    rfl
  have hth : ∀ p : ℝ × ℝ, modeThird m n H a b 0 p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (entryQ a b (Real.cos θ, Real.sin θ) (H (cylPoint p.1 θ p.2) (radialUnit θ)) : ℂ) := by
    intro p
    simp only [modeThird, entryQ_apply]
    rfl
  simp only [hth, hgm]
  have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
  exact integral_mul_const_mul_eq_neg _ (cylModeWeak (Space →L[ℝ] Space) G H (locGrad hs) (locSecondCol hs) (weakGradOp hs) (entryQ a b)
    (entryQ_smooth a b) m n φ hφ hc hpos).1

open LowEntry.Internal in
theorem thirdInt (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p) K.rect := by
  have hc : Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
      gradKernel m n a b q.1 (q.2 (radialUnit q.1))) :=
    (gradKernel_cont m n a b).comp
      (continuous_fst.prodMk (continuous_snd.clm_apply (CellCert.CellAnalysis.radialUnit_cont.comp continuous_fst)))
  have hb : ∀ θ (M : Space →L[ℝ] Space →L[ℝ] Space), ‖gradKernel m n a b θ (M (radialUnit θ))‖ ≤ ‖M‖ := by
    intro θ M
    refine (gradKernel_bound m n a b θ _).trans ((M.le_opNorm _).trans ?_)
    simpa using mul_le_mul_of_nonneg_left (CellCert.CellAnalysis.unit_norm θ 0) (norm_nonneg M)
  have h := mode_int K hK (locSecond hs) (fun θ M => gradKernel m n a b θ (M (radialUnit θ))) hc hb
  have e : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p) = fun p =>
      (1 / (2 * Real.pi) : ℂ) * ((K.lineWeight p.1 : ℂ) * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        gradKernel m n a b θ (H (cylPoint p.1 θ p.2) (radialUnit θ))) := by
    funext p; rw [third_eq]; ring
  rw [e]
  exact h.const_mul _

theorem gradInt (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p) K.rect :=
  LowEntry.Internal.gradMode_int K hK m n hs.measurable_gradient hs.gradient_two a b

open LowEntry.Internal in
theorem thirdMeas (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3) :
    AEStronglyMeasurable (modeThird m n H a b 0) (volume.restrict K.rect) := by
  have hc : Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
      gradKernel m n a b q.1 (q.2 (radialUnit q.1))) :=
    (gradKernel_cont m n a b).comp
      (continuous_fst.prodMk (continuous_snd.clm_apply (CellCert.CellAnalysis.radialUnit_cont.comp continuous_fst)))
  have hF := CellCert.CellAnalysis.kmeas hs.measurable_second
    (fun θ M => gradKernel m n a b θ (M (radialUnit θ))) hc
  have e : modeThird m n H a b 0 = fun p => (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, gradKernel m n a b θ (H (cylPoint p.1 θ p.2) (radialUnit θ)) :=
    funext fun p => third_eq m n H a b p
  rw [e]
  exact (hF.mono_measure (CellCert.CellAnalysis.rect_le K hK)).const_mul _

/-- On a valid cell box, the entry `gradMode m n G a b` integrates by parts in `r` against a real
`C¹` function `χ` that vanishes on both radial faces. For a local field of second order, the
integral of `w modeThird m n H a b 0 χ` over the rectangle is minus the integral of
`gradMode m n G a b` times `∂_r (w χ)`, with `w` the line weight, and the second integrand is
integrable. The proof is `extend_c1` applied to the measurability and integrability of the two modes
and to `c1_of_smooth`, which takes the weak derivative `weakRadialPair` from smooth test functions
to `C¹` ones. -/
theorem realRadialParts (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3) (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (e1 : ∀ z, χ (K.r₁, z) = 0) (e2 : ∀ z, χ (K.r₂, z) = 0) :
    IntegrableOn (fun p => gradMode m n G a b p *
      ((deriv (fun r => K.lineWeight r * χ (r, p.2)) p.1 : ℝ) : ℂ)) K.rect ∧
    ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * (χ p : ℂ)
      = -∫ p in K.rect, gradMode m n G a b p * ((deriv (fun r => K.lineWeight r * χ (r, p.2)) p.1 : ℝ) : ℂ) :=
  extend_c1 K hK (gradMode m n G a b) (modeThird m n H a b 0) (localModeGradSquare K hK m v G H hs n a b).1
    (thirdMeas K hK hs n a b) (gradInt K hK hs n a b) (thirdInt K hK hs n a b)
    (fun φ hφ hcφ hsφ => c1_of_smooth K hK (gradMode m n G a b) (modeThird m n H a b 0)
      (fun K' hK' => gradInt K' hK' hs n a b) (fun K' hK' => thirdInt K' hK' hs n a b) (weakRadialPair hs n a b)
      φ hφ hcφ hsφ) χ hχ e1 e2

/-- One entry `gradMode m n G a b` integrates by parts in `r` on a valid cell box against a complex
`C¹` function `ψ` that vanishes on both radial faces. For a local field of second order,
`w modeThird m n H a b 0 ψ` and `gradMode m n G a b` times the radial derivative of `w ψ` are
integrable on the rectangle, with `w` the line weight, and the integral of the first is minus the
integral of the second. The proof applies `realRadialParts` to the real and the imaginary part of
`ψ` and adds the two identities. -/
theorem entryRadialParts (K : CellBox) (hK : IsCellBox K) {m : ℕ} {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3) (ψ : ℝ × ℝ → ℂ) (hψ : ContDiff ℝ 1 ψ)
    (h1 : ∀ z, ψ (K.r₁, z) = 0) (h2 : ∀ z, ψ (K.r₂, z) = 0) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * ψ p) K.rect ∧
    IntegrableOn (fun p => gradMode m n G a b p *
      CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) K.rect ∧
    ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * ψ p
      = -∫ p in K.rect, gradMode m n G a b p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p := by
  have hT := thirdInt K hK (m := m) hs n a b
  have hcpt : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have hre : ContDiff ℝ 1 (fun p => (ψ p).re) := Complex.reCLM.contDiff.comp hψ
  have him : ContDiff ℝ 1 (fun p => (ψ p).im) := Complex.imCLM.contDiff.comp hψ
  obtain ⟨iR, eR⟩ := realRadialParts K hK hs n a b (fun p => (ψ p).re) hre (fun z => by simp [h1])
    (fun z => by simp [h2])
  obtain ⟨iI, eI⟩ := realRadialParts K hK hs n a b (fun p => (ψ p).im) him (fun z => by simp [h1])
    (fun z => by simp [h2])
  have cR : ContinuousOn (fun p => (((ψ p).re : ℝ) : ℂ)) K.rect :=
    (Complex.continuous_ofReal.comp hre.continuous).continuousOn
  have cI : ContinuousOn (fun p => (((ψ p).im : ℝ) : ℂ)) K.rect :=
    (Complex.continuous_ofReal.comp him.continuous).continuousOn
  have jR := hT.mul_continuousOn cR hcpt
  have jI := hT.mul_continuousOn cI hcpt
  have eL : (fun p => (K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * ψ p) = fun p =>
      (K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * (((ψ p).re : ℝ) : ℂ) +
        Complex.I * ((K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * (((ψ p).im : ℝ) : ℂ)) := by
    funext p
    conv_lhs => rw [← Complex.re_add_im (ψ p)]
    ring
  have eD : (fun p => gradMode m n G a b p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) =
      fun p => gradMode m n G a b p * ((deriv (fun r => K.lineWeight r * (ψ (r, p.2)).re) p.1 : ℝ) : ℂ) +
        Complex.I * (gradMode m n G a b p *
          ((deriv (fun r => K.lineWeight r * (ψ (r, p.2)).im) p.1 : ℝ) : ℂ)) := by
    funext p
    rw [split_deriv K ψ hψ p]
    ring
  refine ⟨hT.mul_continuousOn hψ.continuous.continuousOn hcpt, ?_, ?_⟩
  · rw [eD]
    exact iR.add (iI.const_mul _)
  · rw [eL, eD, integral_add jR (jI.const_mul _), integral_add iR (iI.const_mul _), integral_const_mul,
      integral_const_mul, eR, eI]
    ring

open Breakdown.FracInternal.ModeHeightParts in
/-- The mode `gradMode m n G a b` has a weak derivative in `z`, the same mode of `H` in the axial
direction. For a local field of second order and a smooth `ψ` with compact support in `r > 0`, the
integral of `∂_z ψ · gradMode m n G a b` is minus the integral of
`ψ · gradMode m n (fun y => H y axialUnit) a b`. The proof writes the modes as angular means of
`entQ a b` and applies `cylModeWeak` to the weak gradient of `G`, which `weak_clm` gets from the
clause `weak_second`. -/
theorem weakHeightPair {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) (n : ℤ) (a b : Fin 3)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hpos : ∀ p ∈ tsupport ψ, 0 < p.1) :
    ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * gradMode m n G a b p =
      -∫ p, (ψ p : ℂ) * gradMode m n (fun y => H y axialUnit) a b p := by
  have hG : LocallyIntegrable G volume :=
    (SteadyCert.memLp_grad hs.measurable_gradient hs.gradient_two).locallyIntegrable (by norm_num)
  have hHc : ∀ j, LocallyIntegrable (fun y => H y (unitVector j)) volume := fun j =>
    (SteadyCert.memLp_grad (hs.measurable_second.apply_continuousLinearMap _)
      (col_entry hs.measurable_second hs.second_two j)).locallyIntegrable (by norm_num)
  have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
  have e := (cylModeWeak (Space →L[ℝ] Space) G H hG hHc (weak_clm hG hHc hs.weak_second) (entQ a b)
    (entQ_smooth a b) m n ψ hψ hc hpos).2
  have hgm : ∀ (A : Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ), gradMode m n A a b p =
      (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
          (entQ a b (Real.cos θ, Real.sin θ) (A (cylPoint p.1 θ p.2)) : ℂ) := by
    intro A p
    simp only [gradMode, modeMat, entQ_apply]
  simp only [hgm]
  exact integral_mul_const_mul_eq_neg _ e

end Internal

open Internal in
/-- The proposition `LocalModeRadialPartsStatement`: integration by parts in `r` for
`comboGrad κ m n G` of a local field of second order on a valid cell box `K`. For `ψ : ℝ × ℝ → ℂ` of
class `C¹` that vanishes on `r = K.r₁` and `r = K.r₂`, the integral of
`w * comboThird κ m n H 0 * ψ` over `K.rect` equals minus the integral of `comboGrad κ m n G` times
the radial derivative of `w * ψ`, with `w = K.lineWeight r`. -/
theorem localModeRadialParts : LocalModeRadialPartsStatement := by
  intro K hK m v G H hs n κ ψ hψ h1 h2
  have P := fun a b => entryRadialParts K hK (m := m) hs n a b ψ hψ h1 h2
  have eL : (fun p => (K.lineWeight p.1 : ℂ) * comboThird κ m n H 0 p * ψ p) = fun p =>
      ∑ a : Fin 3, ∑ b : Fin 3, κ a b * ((K.lineWeight p.1 : ℂ) * modeThird m n H a b 0 p * ψ p) := by
    funext p
    simp only [comboThird, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have eR : (fun p => comboGrad κ m n G p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) =
      fun p => ∑ a : Fin 3, ∑ b : Fin 3, κ a b *
        (gradMode m n G a b p * CellBox.radialDeriv (fun p => (K.lineWeight p.1 : ℂ) * ψ p) p) := by
    funext p
    simp only [comboGrad, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [eL, eR, integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (P a b).1.const_mul (κ a b)),
    integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (P a b).2.1.const_mul (κ a b)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => (P a b).1.const_mul (κ a b)),
    integral_finsetSum _ (fun b _ => (P a b).2.1.const_mul (κ a b)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_const_mul, (P a b).2.2, mul_neg]

open Internal Breakdown.FracInternal.ModeHeightParts in
/-- A combination of gradient modes of a local field integrates by parts in `z` on a valid cell box,
with the line weight `w`. For coefficients `κ` and a `C¹` function `ψ` that vanishes on `z = z₁` and
`z = z₂`, the integral of `w comboThird κ m n H 2 ψ` over the rectangle is minus the integral of
`w comboGrad κ m n G` times the height derivative of `ψ`. The proof gets the identity for each entry
from `parts_of_weak` applied to `weakHeightPair`, and sums over the nine entries with the
integrability lemmas `bdd_int` and `sum_int`. -/
theorem localModeHeightParts : LocalModeHeightPartsStatement := by
  intro K hK m v G H hs n κ ψ hψ h1 h2
  have hH1 : AEStronglyMeasurable (fun y => H y axialUnit) volume :=
    hs.measurable_second.apply_continuousLinearMap _
  have hH2 : Integrable (fun y => entrySq (H y axialUnit)) := col_entry hs.measurable_second hs.second_two 2
  have hGI := LowEntry.Internal.gradMode_int K hK m n hs.measurable_gradient hs.gradient_two
  have hHI := LowEntry.Internal.gradMode_int K hK m n hH1 hH2
  have hper : ∀ a b, ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * modeThird m n H a b 2 p * ψ p =
      -∫ p in K.rect, (K.lineWeight p.1 : ℂ) * gradMode m n G a b p * CellBox.heightDeriv ψ p := fun a b =>
    parts_of_weak K hK (fun Ψ e1 e2 e3 => weakHeightPair hs n a b Ψ e1 e2 e3) (hGI a b) (hHI a b) ψ hψ h1 h2
  have F1 : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * modeThird m n H a b 2 p * ψ p) K.rect :=
    fun a b => bdd_int K (hHI a b) ψ hψ.continuous
  have F2 : ∀ a b, IntegrableOn
      (fun p => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p * CellBox.heightDeriv ψ p) K.rect :=
    fun a b => bdd_int K (hGI a b) (CellBox.heightDeriv ψ) (continuous_heightDeriv hψ)
  have s1 := sum_int K F1 κ
  have s2 := sum_int K F2 κ
  have e1 : (fun p => (K.lineWeight p.1 : ℂ) * comboThird κ m n H 2 p * ψ p) =
      fun p => ∑ a, ∑ b, κ a b * ((K.lineWeight p.1 : ℂ) * modeThird m n H a b 2 p * ψ p) := by
    funext p
    simp only [comboThird, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have e2 : (fun p => (K.lineWeight p.1 : ℂ) * comboGrad κ m n G p * CellBox.heightDeriv ψ p) =
      fun p => ∑ a, ∑ b, κ a b * ((K.lineWeight p.1 : ℂ) * gradMode m n G a b p * CellBox.heightDeriv ψ p) := by
    funext p
    simp only [comboGrad, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e1, e2, s1, s2]
  simp only [hper, mul_neg, Finset.sum_neg_distrib]

end Breakdown.CertCell.LocalField

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.LocalField

open MeasureTheory Set in
/-- If `v`, `G`, `H` form a local field of second order (`IsLocalSecondOrderField v G H`) and `K`
is a valid cell box (`IsCellBox K`), then for all `m`, `n`, `a`, `b`, `c` the function
`p ↦ p.1 * modeThird m n H a b c p` is integrable on the rectangle `K.rect`. The squared norm
of the mode times `p.1` is integrable there, and `‖z‖ ≤ (1 + ‖z‖ ^ 2) / 2`. -/
theorem third_weighted_n {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsLocalSecondOrderField v G H) (K : CellCert.CellAnalysis.CellBox)
    (hK : CellCert.CellAnalysis.IsCellBox K) (m : ℕ) (n : ℤ) (a b c : Fin 3) :
    IntegrableOn (fun p => (p.1 : ℂ) * CellCert.CellAnalysis.modeThird m n H a b c p) K.rect := by
  obtain ⟨-, -, hc⟩ := localModeSquareIntegrable K hK m v G H hs n
    (fun a' b' => if a' = a ∧ b' = b then (1 : ℂ) else 0)
  obtain ⟨hm, hi⟩ := hc c
  have e : CellCert.CellAnalysis.comboThird (fun a' b' => if a' = a ∧ b' = b then (1 : ℂ) else 0) m n H c = CellCert.CellAnalysis.modeThird m n H a b c :=
    funext (CellCert.CellAnalysis.combo_oneHot m n H a b c)
  rw [e] at hm hi
  have hKm : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  have hr : IntegrableOn (fun p : ℝ × ℝ => p.1) K.rect :=
    continuous_fst.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine Integrable.mono' ((hr.add hi).div_const 2)
    ((Complex.continuous_ofReal.comp continuous_fst).aestronglyMeasurable.mul hm) ?_
  filter_upwards [ae_restrict_mem hKm] with p hp
  have h0 : 0 ≤ p.1 := hK.r_order.1.trans hp.1.1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  have hsq : ‖CellCert.CellAnalysis.modeThird m n H a b c p‖ ≤ (1 + ‖CellCert.CellAnalysis.modeThird m n H a b c p‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖CellCert.CellAnalysis.modeThird m n H a b c p‖ - 1)]
  calc p.1 * ‖CellCert.CellAnalysis.modeThird m n H a b c p‖ ≤ p.1 * ((1 + ‖CellCert.CellAnalysis.modeThird m n H a b c p‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hsq h0
    _ = (p.1 + p.1 * ‖CellCert.CellAnalysis.modeThird m n H a b c p‖ ^ 2) / 2 := by ring

end Breakdown.CertCell.LocalField
