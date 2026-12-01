/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ResolvedEnergyCross

/-!
# The resolved energy bound for the gradient modes and the curl modes of a cell

## Motivation

For an angular mode that a cell resolves, the bound for one cell needs a lower bound for the
energy of the second derivative on the cell: it must dominate the part that finitely many
polynomial coefficients see and a weighted norm of the rest. This module derives that bound,
for all nine gradient entries and for the three curl components, from the bound for one scalar
component. It serves the analogue with fractional dissipation (the bound for one cell of the
fractional cell system), and the cell layer of the unforced chain uses its lemmas too
(question `unforced`).

## The idea

The bound for one component (`ResolvedComponentStatement`) is about any function `F` on the
rectangle with weak radial and height derivatives and an angular part. A fixed combination
`∑ κ_ab G_ab` of the gradient modes of a field of second order is such a function: its
derivatives are the same combinations of the modes of the second derivative (`combo_bound`).
The choice `κ = ` one unit entry gives the entry `(a, b)`, and `κ = ` the alternating symbol
gives a component of the curl. Summing the nine, or the three, inequalities gives
`∫ r ∑ |H_abc|²` over the rectangle, or the same integral for the curl, on the right.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.resolvedEnergy_of`: if `ModeSquareIntegrableStatement`,
  `ModeRadialPartsStatement`, `ModeHeightPartsStatement` and `ResolvedComponentStatement` hold,
  then `ResolvedEnergyStatement` holds. For a valid box, `3 ≤ q`, `q + 2 ≤ Q`, a field of second
  order and a mode `n` (`n = 0` if the box touches the axis), `strainEnergy` plus the tail terms
  of the nine gradient modes is at most `∫ r secondModeSq` over the rectangle, and
  `vorticityEnergy` plus the tail terms of the curl modes is at most `∫ r curlGradModeSq`.
* **all** `Breakdown.CellCert.CellAnalysis.resolvedEnergy_of_modes`,
  `Breakdown.CellCert.CellAnalysis.resolvedEnergy_of_modeFacts`: the same conclusion from the
  three statements on modes and the two cross statements, and from the three statements on
  modes alone.
* **all** `Breakdown.CellCert.CellAnalysis.ResolvedEnergyInternal.combo_bound`: under the four
  statements, for every matrix `κ` of complex coefficients, the radial, height and angular
  energies and the tail terms of `comboGrad κ m n G` are at most
  `∫ r (|T₀|² + |T₁|² + |T₂|²)` over the rectangle, `T_c = comboThird κ m n H c`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ResolvedEnergyInternal.combo_integrable`: the
  integrand on the right is integrable on the rectangle.
* **general lemma** `Breakdown.CellCert.CellEnergy.sum_unitArray_mul` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`),
  `Breakdown.CellCert.CellEnergy.sum_curlArray_mul` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`),
  `Breakdown.CellCert.CellAnalysis.ResolvedEnergyInternal.curl_mul`: the combination with `unitCoef
  a b` is the entry `(a, b)`, the one with `curlCoef i` is `curlComp f i`, and `curlComp` commutes
  with a scalar factor.

## Relations

The statements are defined in `NavierStokes.Unforced.FracCell.ResolvedEnergySt` and
`Breakdown.CellCert.CellAnalysis.ResolvedEnergyStatement` in
`NavierStokes.Unforced.FracCell.CellDataDefs`. The module uses
`Breakdown.CellCert.CellAnalysis.resolvedComponent_of`,
`Breakdown.CellCert.CellAnalysis.radialCross` and `Breakdown.CellCert.CellAnalysis.heightCross`.
`resolvedEnergy_of_modeFacts` is used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.
The coefficient matrices and their lemmas are used by
`NavierStokes.Unforced.CertCell.LocalResolvedEnergy`,
`NavierStokes.Unforced.CertCell.LabelResolvedEnergy`,
`NavierStokes.Unforced.CertCell.AssemblyTailGain` and
`NavierStokes.Unforced.FracCell.SharpEnergyVorticityIdentity`.

The module uses the shared lemmas `Breakdown.CellCert.CellEnergy.unitArray` and
`Breakdown.CellCert.CellEnergy.curlArray` of `NavierStokes.Unforced.FracCell.StatementDefs`.

## What stays open

The three statements on the modes of a field of second order are hypotheses here. They are
proved in `NavierStokes.Unforced.FracCell.ModeSquareIntegrable`,
`NavierStokes.Unforced.FracCell.ModeRadialPartsA` and
`NavierStokes.Unforced.FracCell.ModeHeightParts`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace ResolvedEnergyInternal

theorem combo_bound (hI : ModeSquareIntegrableStatement) (hR : ModeRadialPartsStatement)
    (hZ : ModeHeightPartsStatement) (hC : ResolvedComponentStatement)
    (K : CellBox) (hK : IsCellBox K) (m : ℕ) (Q q : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hs : IsSecondOrderField m v G H) (n : ℤ)
    (hn : K.IsAxis → n = 0) (κ : Fin 3 → Fin 3 → ℂ) :
    K.radialEnergy Q q (comboGrad κ m n G) (comboThird κ m n H 0)
        + K.heightEnergy Q q (comboGrad κ m n G) (comboThird κ m n H 2)
        + K.angularEnergy Q (fun p => (p.1 : ℂ) * comboThird κ m n H 1 p)
        + (K.tailGradWeight Q (comboGrad κ m n G) (comboThird κ m n H 0) (comboThird κ m n H 2)
          + K.angularWeight n * K.tailNormSq Q (fun p => (p.1 : ℂ) * comboThird κ m n H 1 p))
      ≤ ∫ p in K.rect, p.1 * (‖comboThird κ m n H 0 p‖ ^ 2 + ‖comboThird κ m n H 1 p‖ ^ 2
          + ‖comboThird κ m n H 2 p‖ ^ 2) := by
  obtain ⟨hFm, hFi, hT⟩ := hI K hK m v G H hs n κ
  exact hC K hK Q q n hn _ _ _ _ hFm (hT 0).1 (hT 2).1 (hT 1).1 hFi (hT 0).2 (hT 2).2 (hT 1).2
    (fun ψ hψ h1 h2 => hR K hK m v G H hs n κ ψ hψ h1 h2)
    (fun ψ hψ h1 h2 => hZ K hK m v G H hs n κ ψ hψ h1 h2)

theorem combo_integrable (hI : ModeSquareIntegrableStatement)
    (K : CellBox) (hK : IsCellBox K) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hs : IsSecondOrderField m v G H) (n : ℤ)
    (κ : Fin 3 → Fin 3 → ℂ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖comboThird κ m n H 0 p‖ ^ 2 + ‖comboThird κ m n H 1 p‖ ^ 2
          + ‖comboThird κ m n H 2 p‖ ^ 2)) K.rect := by
  obtain ⟨-, -, hT⟩ := hI K hK m v G H hs n κ
  have h := (((hT 0).2.add (hT 1).2).add (hT 2).2)
  refine h.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  simp only [Pi.add_apply]
  ring

theorem curl_mul (i : Fin 3) (x : ℂ) (f : Fin 3 → Fin 3 → ℂ) :
    curlComp (fun a b => x * f a b) i = x * curlComp f i := by
  simp only [curlComp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

end ResolvedEnergyInternal

open ResolvedEnergyInternal in
theorem resolvedEnergy_of (hI : ModeSquareIntegrableStatement) (hR : ModeRadialPartsStatement)
    (hZ : ModeHeightPartsStatement) (hC : ResolvedComponentStatement) : ResolvedEnergyStatement := by
  intro K hK m Q q _ _ v G H hs n hn
  constructor
  · have hb := fun a b => combo_bound hI hR hZ hC K hK m Q q v G H hs n hn (CellEnergy.unitArray a b)
    have hg : ∀ a b, comboGrad (CellEnergy.unitArray a b) m n G = gradMode m n G a b := fun a b => by
      funext p; exact CellEnergy.sum_unitArray_mul a b (fun a' b' => gradMode m n G a' b' p)
    have ht : ∀ a b c, comboThird (CellEnergy.unitArray a b) m n H c = fun p => modeThird m n H a b c p := fun a b c => by
      funext p; exact CellEnergy.sum_unitArray_mul a b (fun a' b' => modeThird m n H a' b' c p)
    simp only [hg, ht] at hb
    have hint : ∀ a b, IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖modeThird m n H a b 0 p‖ ^ 2
        + ‖modeThird m n H a b 1 p‖ ^ 2 + ‖modeThird m n H a b 2 p‖ ^ 2)) K.rect := fun a b => by
      have := combo_integrable hI K hK m v G H hs n (CellEnergy.unitArray a b)
      simpa only [ht] using this
    calc _ = ∑ a : Fin 3, ∑ b : Fin 3,
          (K.radialEnergy Q q (gradMode m n G a b) (fun p => modeThird m n H a b 0 p)
            + K.heightEnergy Q q (gradMode m n G a b) (fun p => modeThird m n H a b 2 p)
            + K.angularEnergy Q (fun p => (p.1 : ℂ) * modeThird m n H a b 1 p)
            + (K.tailGradWeight Q (gradMode m n G a b) (fun p => modeThird m n H a b 0 p)
                (fun p => modeThird m n H a b 2 p)
              + K.angularWeight n * K.tailNormSq Q (fun p => (p.1 : ℂ) * modeThird m n H a b 1 p))) := by
          simp only [CellBox.strainEnergy, ← Finset.sum_add_distrib]
          rfl
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∫ p in K.rect, p.1 * (‖modeThird m n H a b 0 p‖ ^ 2
            + ‖modeThird m n H a b 1 p‖ ^ 2 + ‖modeThird m n H a b 2 p‖ ^ 2) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hb a b))
      _ = ∑ a : Fin 3, ∫ p in K.rect, ∑ b : Fin 3, p.1 * (‖modeThird m n H a b 0 p‖ ^ 2
            + ‖modeThird m n H a b 1 p‖ ^ 2 + ‖modeThird m n H a b 2 p‖ ^ 2) :=
          Finset.sum_congr rfl (fun a _ => (integral_finsetSum _ (fun b _ => hint a b)).symm)
      _ = ∫ p in K.rect, ∑ a : Fin 3, ∑ b : Fin 3, p.1 * (‖modeThird m n H a b 0 p‖ ^ 2
            + ‖modeThird m n H a b 1 p‖ ^ 2 + ‖modeThird m n H a b 2 p‖ ^ 2) :=
          (integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))).symm
      _ = ∫ p in K.rect, p.1 * secondModeSq m n H p := by
          congr 1
          funext p
          simp only [secondModeSq, Fin.sum_univ_three]
          ring
  · have hb := fun i => combo_bound hI hR hZ hC K hK m Q q v G H hs n hn (CellEnergy.curlArray i)
    have hg : ∀ i, comboGrad (CellEnergy.curlArray i) m n G = fun p => curlComp (fun a b => gradMode m n G a b p) i :=
      fun i => by funext p; exact CellEnergy.sum_curlArray_mul i (fun a b => gradMode m n G a b p)
    have ht : ∀ i c, comboThird (CellEnergy.curlArray i) m n H c = fun p => curlComp (fun a b => modeThird m n H a b c p) i :=
      fun i c => by funext p; exact CellEnergy.sum_curlArray_mul i (fun a b => modeThird m n H a b c p)
    simp only [hg, ht] at hb
    have hint : ∀ i, IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖curlComp (fun a b => modeThird m n H a b 0 p) i‖ ^ 2
        + ‖curlComp (fun a b => modeThird m n H a b 1 p) i‖ ^ 2
        + ‖curlComp (fun a b => modeThird m n H a b 2 p) i‖ ^ 2)) K.rect := fun i => by
      have := combo_integrable hI K hK m v G H hs n (CellEnergy.curlArray i)
      simpa only [ht] using this
    have hang : ∀ i, (fun p : ℝ × ℝ => curlComp (fun a b => angularGradMode m n H a b p) i)
        = fun p => (p.1 : ℂ) * curlComp (fun a b => modeThird m n H a b 1 p) i := fun i => by
      funext p; exact curl_mul i (p.1 : ℂ) (fun a b => modeThird m n H a b 1 p)
    calc _ = ∑ i : Fin 3,
          (K.radialEnergy Q q (fun p => curlComp (fun a b => gradMode m n G a b p) i)
              (fun p => curlComp (fun a b => modeThird m n H a b 0 p) i)
            + K.heightEnergy Q q (fun p => curlComp (fun a b => gradMode m n G a b p) i)
              (fun p => curlComp (fun a b => modeThird m n H a b 2 p) i)
            + K.angularEnergy Q (fun p => (p.1 : ℂ) * curlComp (fun a b => modeThird m n H a b 1 p) i)
            + (K.tailGradWeight Q (fun p => curlComp (fun a b => gradMode m n G a b p) i)
                (fun p => curlComp (fun a b => modeThird m n H a b 0 p) i)
                (fun p => curlComp (fun a b => modeThird m n H a b 2 p) i)
              + K.angularWeight n * K.tailNormSq Q
                (fun p => (p.1 : ℂ) * curlComp (fun a b => modeThird m n H a b 1 p) i))) := by
          simp only [CellBox.vorticityEnergy, ← Finset.sum_add_distrib, ← hang]
          rfl
      _ ≤ ∑ i : Fin 3, ∫ p in K.rect, p.1 * (‖curlComp (fun a b => modeThird m n H a b 0 p) i‖ ^ 2
            + ‖curlComp (fun a b => modeThird m n H a b 1 p) i‖ ^ 2
            + ‖curlComp (fun a b => modeThird m n H a b 2 p) i‖ ^ 2) :=
          Finset.sum_le_sum (fun i _ => hb i)
      _ = ∫ p in K.rect, ∑ i : Fin 3, p.1 * (‖curlComp (fun a b => modeThird m n H a b 0 p) i‖ ^ 2
            + ‖curlComp (fun a b => modeThird m n H a b 1 p) i‖ ^ 2
            + ‖curlComp (fun a b => modeThird m n H a b 2 p) i‖ ^ 2) :=
          (integral_finsetSum _ (fun i _ => hint i)).symm
      _ = ∫ p in K.rect, p.1 * curlGradModeSq m n H p := by
          congr 1
          funext p
          simp only [curlGradModeSq, Fin.sum_univ_three]
          ring

theorem resolvedEnergy_of_modes (hI : ModeSquareIntegrableStatement) (hR : ModeRadialPartsStatement)
    (hZ : ModeHeightPartsStatement) (hr : RadialCrossStatement) (hz : HeightCrossStatement) :
    ResolvedEnergyStatement :=
  resolvedEnergy_of hI hR hZ (resolvedComponent_of hr hz)

theorem resolvedEnergy_of_modeFacts (hI : ModeSquareIntegrableStatement) (hR : ModeRadialPartsStatement)
    (hZ : ModeHeightPartsStatement) : ResolvedEnergyStatement :=
  resolvedEnergy_of_modes hI hR hZ radialCross heightCross

end CellAnalysis

end CellCert

end Breakdown
