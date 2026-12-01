/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.FracCell.ResolvedEnergy

/-!
# The resolved energy of a mode on a cell is at most the energy of its second derivative

We bound the energy that the kept coefficients of a resolved mode see on a cell, plus a weighted
tail, by the integral of `r` times the squared second derivative mode. The main result is
`Breakdown.CertCell.CellCalculus.labelResolvedEnergy_holds`: `LabelModeFactsStatement` implies
`LabelResolvedEnergyStatement`, the two bounds for the strain and for the vorticity. They hold for a
valid cell box, a field with `IsPeriodicSecondOrder` and a label with `ι.1 = 0` if the cell touches
the axis, and `NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses the theorem.

## Motivation

The cell form of the cell layer keeps finitely many coefficients of each resolved mode on a
cell and discards the rest. The energy that the kept coefficients see (radial, height and
angular energy) plus a weighted tail must be controlled by the full integral of the squared
second derivative mode over the cell. The library for fractional dissipation has this
inequality for a scalar function with weak derivatives on a cell. The module applies it to
the space-time modes of a perturbation, the proposition `LabelResolvedEnergyStatement`. It
serves the cell calculus of the cell layer (question `unforced`).

## The idea

For coefficients `C`, the function `F = ∑ C_{ab} gradAt m ι G a b` has the weak derivatives
`F_0`, `F_2` in `r` and `z` and the angular companion `r F_1`, with
`F_c = ∑ C_{ab} slopeAt m ι H a b c`; this is the content of `LabelModeFactsStatement`. The
scalar inequality gives
`radialEnergy + heightEnergy + angularEnergy + tail ≤ ∫ r (|F_0|² + |F_1|² + |F_2|²)`. Take
`C` a unit array to get the inequality for each entry `(a, b)` and sum over the nine
entries: this is the bound for the strain. Take `C` the array of a curl component and sum
over the three components: this is the bound for the vorticity.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.labelResolvedEnergy_holds`:
  `LabelModeFactsStatement` implies `LabelResolvedEnergyStatement`. The conclusion, for a
  valid cell box `K`, degrees `Q`, `q`, a field `(v, G, H)` with `IsPeriodicSecondOrder` and
  a label `ι` whose angular index is zero if the cell touches the axis:
  `labelStrainEnergy + labelStrainTail ≤ ∫_K r slopeSq m ι H` and
  `labelVorticityEnergy + labelVorticityTail ≤ ∫_K r curlSlopeSq m ι H`.
* **all** `Breakdown.CertCell.CellCalculus.LabelResolvedEnergyInternal.combo_bound`: the
  inequality for one combination `C`.
* **all** `Breakdown.CertCell.CellCalculus.LabelResolvedEnergyInternal.combo_integrable`:
  the right side of this inequality has an integrable integrand.
* **definition** `Breakdown.CertCell.CellCalculus.LabelResolvedEnergyInternal.comboGradAt`,
  `Breakdown.CertCell.CellCalculus.LabelResolvedEnergyInternal.comboSlopeAt`: the
  combinations `F` and `F_c`.

## Relations

The scalar inequality is `resolvedComponent_of` of
`NavierStokes.Unforced.FracCell.ResolvedEnergy`. The statements and the energies
`labelStrainEnergy`, `labelStrainTail`, `labelVorticityEnergy`, `labelVorticityTail` are
defined in `NavierStokes.Unforced.CertCell.CellCalculusStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`; the two definitions are used in
`NavierStokes.Unforced.CertCell.AssemblyTailGain`.

## What stays open

`LabelModeFactsStatement` is a hypothesis; `NavierStokes.Unforced.CertCell.LabelModeFacts`
proves it from the harmonic lift.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace LabelResolvedEnergyInternal

def comboGradAt (C : Fin 3 → Fin 3 → ℂ) (m : ℕ) (ι : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C a b * gradAt m ι G a b p

def comboSlopeAt (C : Fin 3 → Fin 3 → ℂ) (m : ℕ) (ι : ℤ × ℤ)
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (c : Fin 3) (p : ℝ × ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C a b * slopeAt m ι H a b c p

/-- For coefficients `C`, the resolved energies of `comboGradAt C m ι G` plus the tail are at most
`∫ r ∑_c ‖comboSlopeAt C m ι H c‖²` on the rectangle. The hypotheses are `LabelModeFactsStatement`,
a valid cell box, `IsPeriodicSecondOrder v G H`, and `ι.1 = 0` if the cell touches the axis. The
proof reads measurability, integrability and the two integrations by parts off
`LabelModeFactsStatement` and applies `resolvedComponent_of`. -/
theorem combo_bound (h1 : LabelModeFactsStatement) (K : CellBox) (hK : IsCellBox K) (m Q q : ℕ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hs : IsPeriodicSecondOrder v G H) (ι : ℤ × ℤ)
    (hn : K.IsAxis → ι.1 = 0) (C : Fin 3 → Fin 3 → ℂ) :
    K.radialEnergy Q q (comboGradAt C m ι G) (comboSlopeAt C m ι H 0)
        + K.heightEnergy Q q (comboGradAt C m ι G) (comboSlopeAt C m ι H 2)
        + K.angularEnergy Q (fun p => (p.1 : ℂ) * comboSlopeAt C m ι H 1 p)
        + (K.tailGradWeight Q (comboGradAt C m ι G) (comboSlopeAt C m ι H 0) (comboSlopeAt C m ι H 2)
          + K.angularWeight ι.1 * K.tailNormSq Q (fun p => (p.1 : ℂ) * comboSlopeAt C m ι H 1 p))
      ≤ ∫ p in K.rect, p.1 * (‖comboSlopeAt C m ι H 0 p‖ ^ 2 + ‖comboSlopeAt C m ι H 1 p‖ ^ 2
          + ‖comboSlopeAt C m ι H 2 p‖ ^ 2) := by
  obtain ⟨hFm, hFi, hT, hR, hZ⟩ := h1 K hK m v G H hs ι C
  exact resolvedComponent_of radialCross heightCross K hK Q q ι.1 hn (comboGradAt C m ι G)
    (comboSlopeAt C m ι H 0) (comboSlopeAt C m ι H 2) (comboSlopeAt C m ι H 1) hFm (hT 0).1 (hT 2).1
    (hT 1).1 hFi (hT 0).2 (hT 2).2 (hT 1).2 hR hZ

/-- If `LabelModeFactsStatement`, then `p.1` times the sum over `c : Fin 3` of
`‖comboSlopeAt C m ι H c p‖ ^ 2` is integrable on `K.rect`. Here `K` is a valid cell box,
`IsPeriodicSecondOrder v G H`, and `comboSlopeAt C m ι H c` is the combination
`∑ a, ∑ b, C a b * slopeAt m ι H a b c`. This function is the integrand on the right side of
`combo_bound`. -/
theorem combo_integrable (h1 : LabelModeFactsStatement) (K : CellBox) (hK : IsCellBox K) (m : ℕ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hs : IsPeriodicSecondOrder v G H) (ι : ℤ × ℤ)
    (C : Fin 3 → Fin 3 → ℂ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖comboSlopeAt C m ι H 0 p‖ ^ 2 + ‖comboSlopeAt C m ι H 1 p‖ ^ 2
          + ‖comboSlopeAt C m ι H 2 p‖ ^ 2)) K.rect := by
  obtain ⟨-, -, hT, -, -⟩ := h1 K hK m v G H hs ι C
  have h := (((hT 0).2.add (hT 1).2).add (hT 2).2)
  refine h.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  simp only [Pi.add_apply, comboSlopeAt]
  ring

end LabelResolvedEnergyInternal

open LabelResolvedEnergyInternal CellCert.CellAnalysis.ResolvedEnergyInternal in
/-- Given `LabelModeFactsStatement`, the strain and vorticity energies of a label on a cell, with
their tails, are at most `∫ r slopeSq` and `∫ r curlSlopeSq`. This is
`LabelResolvedEnergyStatement`, for a valid cell box, a field with `IsPeriodicSecondOrder`, and a
label with `ι.1 = 0` if the cell touches the axis. The proof applies `combo_bound` to the unit
arrays `unitArray a b` and sums over the nine entries for the strain, and to the arrays
`curlArray i` and sums over the three components for the vorticity. -/
theorem labelResolvedEnergy_holds (h1 : LabelModeFactsStatement) : LabelResolvedEnergyStatement := by
  intro K hK m Q q v G H hs ι hn
  constructor
  · have hg : ∀ a b, comboGradAt (CellCert.CellEnergy.unitArray a b) m ι G = gradAt m ι G a b := fun a b => by
      funext p; exact CellCert.CellEnergy.sum_unitArray_mul a b (fun a' b' => gradAt m ι G a' b' p)
    have ht : ∀ a b c, comboSlopeAt (CellCert.CellEnergy.unitArray a b) m ι H c = fun p => slopeAt m ι H a b c p :=
      fun a b c => by funext p; exact CellCert.CellEnergy.sum_unitArray_mul a b (fun a' b' => slopeAt m ι H a' b' c p)
    have hb := fun a b => combo_bound h1 K hK m Q q v G H hs ι hn (CellCert.CellEnergy.unitArray a b)
    simp only [hg, ht] at hb
    have hint : ∀ a b, IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖slopeAt m ι H a b 0 p‖ ^ 2
        + ‖slopeAt m ι H a b 1 p‖ ^ 2 + ‖slopeAt m ι H a b 2 p‖ ^ 2)) K.rect := fun a b => by
      have := combo_integrable h1 K hK m v G H hs ι (CellCert.CellEnergy.unitArray a b)
      simpa only [ht] using this
    calc _ = ∑ a : Fin 3, ∑ b : Fin 3,
          (K.radialEnergy Q q (gradAt m ι G a b) (fun p => slopeAt m ι H a b 0 p)
            + K.heightEnergy Q q (gradAt m ι G a b) (fun p => slopeAt m ι H a b 2 p)
            + K.angularEnergy Q (fun p => (p.1 : ℂ) * slopeAt m ι H a b 1 p)
            + (K.tailGradWeight Q (gradAt m ι G a b) (fun p => slopeAt m ι H a b 0 p)
                (fun p => slopeAt m ι H a b 2 p)
              + K.angularWeight ι.1 * K.tailNormSq Q (fun p => (p.1 : ℂ) * slopeAt m ι H a b 1 p))) := by
          simp only [labelStrainEnergy, labelStrainTail, ← Finset.sum_add_distrib]
          rfl
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∫ p in K.rect, p.1 * (‖slopeAt m ι H a b 0 p‖ ^ 2
            + ‖slopeAt m ι H a b 1 p‖ ^ 2 + ‖slopeAt m ι H a b 2 p‖ ^ 2) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hb a b))
      _ = ∑ a : Fin 3, ∫ p in K.rect, ∑ b : Fin 3, p.1 * (‖slopeAt m ι H a b 0 p‖ ^ 2
            + ‖slopeAt m ι H a b 1 p‖ ^ 2 + ‖slopeAt m ι H a b 2 p‖ ^ 2) :=
          Finset.sum_congr rfl (fun a _ => (integral_finsetSum _ (fun b _ => hint a b)).symm)
      _ = ∫ p in K.rect, ∑ a : Fin 3, ∑ b : Fin 3, p.1 * (‖slopeAt m ι H a b 0 p‖ ^ 2
            + ‖slopeAt m ι H a b 1 p‖ ^ 2 + ‖slopeAt m ι H a b 2 p‖ ^ 2) :=
          (integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))).symm
      _ = ∫ p in K.rect, p.1 * slopeSq m ι H p := by
          congr 1
          funext p
          simp only [slopeSq, Fin.sum_univ_three]
          ring
  · have hg : ∀ i, comboGradAt (CellCert.CellEnergy.curlArray i) m ι G = fun p => curlComp (fun a b => gradAt m ι G a b p) i :=
      fun i => by funext p; exact CellCert.CellEnergy.sum_curlArray_mul i (fun a b => gradAt m ι G a b p)
    have ht : ∀ i c, comboSlopeAt (CellCert.CellEnergy.curlArray i) m ι H c
        = fun p => curlComp (fun a b => slopeAt m ι H a b c p) i :=
      fun i c => by funext p; exact CellCert.CellEnergy.sum_curlArray_mul i (fun a b => slopeAt m ι H a b c p)
    have hb := fun i => combo_bound h1 K hK m Q q v G H hs ι hn (CellCert.CellEnergy.curlArray i)
    simp only [hg, ht] at hb
    have hint : ∀ i, IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖curlComp (fun a b => slopeAt m ι H a b 0 p) i‖ ^ 2
        + ‖curlComp (fun a b => slopeAt m ι H a b 1 p) i‖ ^ 2
        + ‖curlComp (fun a b => slopeAt m ι H a b 2 p) i‖ ^ 2)) K.rect := fun i => by
      have := combo_integrable h1 K hK m v G H hs ι (CellCert.CellEnergy.curlArray i)
      simpa only [ht] using this
    have hang : ∀ i, (fun p : ℝ × ℝ => curlComp (fun a b => turnedSlopeAt m ι H a b p) i)
        = fun p => (p.1 : ℂ) * curlComp (fun a b => slopeAt m ι H a b 1 p) i := fun i => by
      funext p; exact curl_mul i (p.1 : ℂ) (fun a b => slopeAt m ι H a b 1 p)
    calc _ = ∑ i : Fin 3,
          (K.radialEnergy Q q (fun p => curlComp (fun a b => gradAt m ι G a b p) i)
              (fun p => curlComp (fun a b => slopeAt m ι H a b 0 p) i)
            + K.heightEnergy Q q (fun p => curlComp (fun a b => gradAt m ι G a b p) i)
              (fun p => curlComp (fun a b => slopeAt m ι H a b 2 p) i)
            + K.angularEnergy Q (fun p => (p.1 : ℂ) * curlComp (fun a b => slopeAt m ι H a b 1 p) i)
            + (K.tailGradWeight Q (fun p => curlComp (fun a b => gradAt m ι G a b p) i)
                (fun p => curlComp (fun a b => slopeAt m ι H a b 0 p) i)
                (fun p => curlComp (fun a b => slopeAt m ι H a b 2 p) i)
              + K.angularWeight ι.1 * K.tailNormSq Q
                (fun p => (p.1 : ℂ) * curlComp (fun a b => slopeAt m ι H a b 1 p) i))) := by
          simp only [labelVorticityEnergy, labelVorticityTail, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hang i]
      _ ≤ ∑ i : Fin 3, ∫ p in K.rect, p.1 * (‖curlComp (fun a b => slopeAt m ι H a b 0 p) i‖ ^ 2
            + ‖curlComp (fun a b => slopeAt m ι H a b 1 p) i‖ ^ 2
            + ‖curlComp (fun a b => slopeAt m ι H a b 2 p) i‖ ^ 2) :=
          Finset.sum_le_sum (fun i _ => hb i)
      _ = ∫ p in K.rect, ∑ i : Fin 3, p.1 * (‖curlComp (fun a b => slopeAt m ι H a b 0 p) i‖ ^ 2
            + ‖curlComp (fun a b => slopeAt m ι H a b 1 p) i‖ ^ 2
            + ‖curlComp (fun a b => slopeAt m ι H a b 2 p) i‖ ^ 2) :=
          (integral_finsetSum _ (fun i _ => hint i)).symm
      _ = ∫ p in K.rect, p.1 * curlSlopeSq m ι H p := by
          congr 1
          funext p
          simp only [curlSlopeSq, Fin.sum_univ_three]
          ring

end CellCalculus

end CertCell

end Breakdown
