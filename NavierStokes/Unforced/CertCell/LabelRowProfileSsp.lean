/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LabelRowProfileSspLocal
public import NavierStokes.Unforced.CertCell.LabelRowProfileSspParts

/-!
# Integration by parts of the Laplacian mode of a perturbation against a polynomial

Paired with a polynomial test field on a cell, the Laplacian mode of a label is the boundary terms
on the four sides minus the gradient mode paired with the gradient of the test field.
`Breakdown.CertCell.CellCalculus.labelRowProfile_sumSecondPartials` proves this for
`labelRowProfile K m ι v G H Pg`, if `HarmonicLiftStatement` holds and `(v, G, H)` has
`IsPeriodicSecondOrder`. The test field must satisfy `IsAxisRegularTest`, and the label must have
`ι.1 = 0` if the cell touches the axis. `NavierStokes.Unforced.CertCell.LabelRowProfile` and
`NavierStokes.Unforced.CertCell.RowLowPart` use it.

## Motivation

In the weak form of the linearized equation on a cell, the Laplacian of the perturbation
(the sum of the second partial derivatives, `Ssp` in the file names) is paired with a
polynomial test field. The pairing should be the boundary terms on the four sides minus the
pairing of the gradient mode with the gradient of the test field. The module proves this
for the label modes of a perturbation, the clause `laplacian_parts` of a row profile. It
serves the row expansion in the assembly of the cell layer (question `unforced`).

## The idea

The identity is linear in the field. By the harmonic lift the modes of the label are the
angular modes of the cosine part plus `i` times those of the sine part, and both parts are
local fields of second order. For a local field the module on local parts gives three
facts: the radial weak derivative of the gradient mode, the height weak derivative, and the
formula for the angular second derivative. Each passes to the sum of the two parts. The
algebraic module then turns the three facts into the identity for every polynomial test
field that is regular at the axis.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.labelRowProfile_sumSecondPartials`: assume
  `HarmonicLiftStatement`. For a valid cell box `K`, a field `(v, G, H)` with
  `IsPeriodicSecondOrder`, a label `ι` whose angular index is zero if the cell touches the
  axis, and a polynomial test field `φ` with `IsAxisRegularTest K (labelAzimuth m ι) φ`:
  `rowPairing K (lap) φ` equals `rowBoundaryGrad K (profile) φ` minus
  `∫_K r ∑_{a,b} grad_{ab} conj(testGrad_{ab})`, for the profile
  `labelRowProfile K m ι v G H Pg`.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.RowSsp.turnVector_combo`: the map
  `turnVector k` is additive on `x + i y`.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.RowSsp.combo_parts`: if `f` and `g`
  are integrable on the rectangle with integral zero and `F = f + i g` almost everywhere, then `F`
  is integrable with integral zero.

## Relations

The module uses `row_parts_identity` of
`NavierStokes.Unforced.CertCell.LabelRowProfileSspParts` and the lemmas `radial_parts`,
`height_parts`, `angular_column` of `NavierStokes.Unforced.CertCell.LabelRowProfileSspLocal`.
The theorem is used in `NavierStokes.Unforced.CertCell.LabelRowProfile` and in
`NavierStokes.Unforced.CertCell.RowLowPart`.

## What stays open

The harmonic lift is a hypothesis; `NavierStokes.Unforced.CertCell.HarmonicProfiles` proves
it.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace Internal.RowSsp

/-- The map `turnVector k` respects the combination `x + i y`. That is, `turnVector k (fun b => x b
+ Complex.I * y b) a = turnVector k x a + Complex.I * turnVector k y a`. -/
theorem turnVector_combo (k : ℝ) (x y : Fin 3 → ℂ) (a : Fin 3) :
    turnVector k (fun b => x b + Complex.I * y b) a = turnVector k x a + Complex.I * turnVector k y a := by
  fin_cases a <;> simp [turnVector] <;> ring

/-- A function `F` that equals `f + Complex.I * g` almost everywhere on the rectangle `K.rect` is
integrable there with integral zero, if `f` and `g` are. -/
theorem combo_parts {K : CellBox} {f g : ℝ × ℝ → ℂ} {F : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f K.rect ∧ ∫ p in K.rect, f p = 0) (hg : IntegrableOn g K.rect ∧ ∫ p in K.rect, g p = 0)
    (hF : ∀ᵐ p ∂(volume.restrict K.rect), F p = f p + Complex.I * g p) :
    IntegrableOn F K.rect ∧ ∫ p in K.rect, F p = 0 := by
  have hi : IntegrableOn (fun p => f p + Complex.I * g p) K.rect := hf.1.add (hg.1.const_mul Complex.I)
  refine ⟨hi.congr_fun_ae (by filter_upwards [hF] with p hp; exact hp.symm), ?_⟩
  rw [integral_congr_ae hF, integral_add hf.1 (hg.1.const_mul Complex.I), integral_const_mul, hf.2, hg.2]
  ring

end Internal.RowSsp

open Internal.RowSsp Internal.ModeParts Internal.RowParts in
/-- The Laplacian mode of a label paired with a polynomial test field is `rowBoundaryGrad` minus the
gradient mode paired with `testGrad`. The hypotheses are `HarmonicLiftStatement`, a valid cell box,
`IsPeriodicSecondOrder v G H`, `ι.1 = 0` if the cell touches the axis, and `IsAxisRegularTest` for
`φ`. The proof splits the modes by the lift into a cosine and a sine part, takes `radial_parts`,
`height_parts` and `angular_column` for each part, adds them with `combo_parts` and
`turnVector_combo`, and applies `row_parts_identity`. -/
theorem labelRowProfile_sumSecondPartials (h1 : HarmonicLiftStatement) (K : CellBox) (hK : IsCellBox K) (m : ℕ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (hv : IsPeriodicSecondOrder v G H)
    (ι : ℤ × ℤ) (_hax : K.IsAxis → ι.1 = 0) (φ : Fin 3 → CellPoly)
    (_hφ : IsAxisRegularTest K (labelAzimuth m ι : ℝ) φ) :
    rowPairing K (labelRowProfile K m ι v G H Pg).lap φ = rowBoundaryGrad K (labelRowProfile K m ι v G H Pg) φ
      - ∫ p in K.rect, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3, (labelRowProfile K m ι v G H Pg).grad p a b
          * (starRingEnd ℂ) (testGrad K (labelAzimuth m ι : ℝ) φ p a b) := by
  have hmode : harmonicMode (labelTime ι) ι.1 = ι := by
    refine Prod.ext rfl ?_
    simp only [harmonicMode, labelTime]
    omega
  have heven : Even (ι.1 + labelTime ι) := ⟨ι.2, by simp only [labelTime]; ring⟩
  obtain ⟨hc, hs, hlift⟩ := h1 m v G H hv (labelTime ι)
  have hl := hlift ι.1 heven
  rw [hmode] at hl
  have hpos : ∀ᵐ p ∂(volume.restrict K.rect), 0 < p.1 := by
    filter_upwards [ae_restrict_mem (CellCert.CellAnalysis.rect_meas K), CellCert.CellAnalysis.fst_ne_ae K] with p hp hne
    exact lt_of_le_of_ne (hK.r_order.1.trans hp.1.1) (Ne.symm hne)
  have hK0 : ∀ᵐ p ∂(volume.restrict K.rect),
      (∀ a b, gradAt m ι G a b p = gradMode m ι.1 (harmonicCos (labelTime ι) G) a b p
        + Complex.I * gradMode m ι.1 (harmonicSin (labelTime ι) G) a b p) ∧
      (∀ a b c, slopeAt m ι H a b c p = modeThird m ι.1 (harmonicCos (labelTime ι) H) a b c p
        + Complex.I * modeThird m ι.1 (harmonicSin (labelTime ι) H) a b c p) := by
    filter_upwards [ae_restrict_of_ae hl, hpos] with p h hp
    exact ⟨(h hp).2.1, (h hp).2.2⟩
  have hk : (labelAzimuth m ι : ℝ) = azimuth m ι.1 := by
    simp [labelAzimuth, azimuth]
  refine row_parts_identity K hK (labelAzimuth m ι : ℝ) (fun a b p => gradAt m ι G a b p)
    (fun a b c p => slopeAt m ι H a b c p) (labelRowProfile K m ι v G H Pg) (fun p => rfl) (fun p => rfl)
    (fun e z => rfl) (fun e r => rfl) ?_ ?_ ?_ ?_ ?_ φ
  · intro a b
    have hi := (gradMode_integrableOn hc K hK m ι.1 a b).add
      ((gradMode_integrableOn hs K hK m ι.1 a b).const_mul Complex.I)
    refine hi.congr_fun_ae ?_
    filter_upwards [hK0] with p hp
    exact ((hp.1 a b)).symm
  · intro a b c
    have hi := (LocalField.third_weighted_n hc K hK m ι.1 a b c).add
      ((LocalField.third_weighted_n hs K hK m ι.1 a b c).const_mul Complex.I)
    refine hi.congr_fun_ae ?_
    filter_upwards [hK0] with p hp
    simp only [Pi.add_apply]
    rw [hp.2 a b c]
    ring
  · intro a χ τ hχ h1' h2' hτ
    refine combo_parts (radial_parts hc K hK m ι.1 a hχ h1' h2' hτ) (radial_parts hs K hK m ι.1 a hχ h1' h2' hτ) ?_
    filter_upwards [hK0] with p hp
    rw [hp.1 a 0, hp.2 a 0 0]
    ring
  · intro a A χ hA hχ h1' h2'
    refine combo_parts (height_parts hc K hK m ι.1 a hA hχ h1' h2') (height_parts hs K hK m ι.1 a hA hχ h1' h2') ?_
    filter_upwards [hK0] with p hp
    rw [hp.1 a 2, hp.2 a 2 2]
    ring
  · intro a
    filter_upwards [hK0, hpos, ae_restrict_of_ae (angular_column hc m ι.1 a),
      ae_restrict_of_ae (angular_column hs m ι.1 a)] with p hp hp0 hca hsa
    have e1 : (fun b => gradAt m ι G b 1 p) = fun b => gradMode m ι.1 (harmonicCos (labelTime ι) G) b 1 p
        + Complex.I * gradMode m ι.1 (harmonicSin (labelTime ι) G) b 1 p := funext fun b => hp.1 b 1
    rw [e1, turnVector_combo, hk, hp.2 a 1 1, hp.1 a 0]
    linear_combination hca hp0 + Complex.I * hsa hp0

end CellCalculus

end CertCell

end Breakdown
