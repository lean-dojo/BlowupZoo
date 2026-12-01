/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.EnergyLeafBoundForm
public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The value of the energy form of a layout at the harmonic data of a label

The bound of the energy leaf needs the value of the energy form of a layout at harmonic data, in
terms of the label mode of the periodic field. The main result is
`Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of`: the lift of time harmonics, three
statements of the local calculus and `EnergyAeCongrStatement` together give
`HarmonicEnergyFormValueStatement`. The first four hypotheses are `HarmonicLiftStatement`,
`LocalRepresentsStatement`, `LocalModeDataPairStatement` and `LocalEnergyValueStatement`, and
`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` supplies all but the lift.

## Motivation

The energy part of the form of a cell is the energy form of the fractional cell folder,
evaluated at the data of a time harmonic. The bound of the energy leaf needs this value in
terms of the label mode of the periodic field. This module proves the identity from the
statements of the local calculus. It serves the cell form assembly of the cell layer
(question `unforced`).

## The idea

The cosine and the sine harmonic of a periodic field of second order are local fields of
second order. For each of them the local calculus gives the data of the layout as a
representation of the field on the cell, and for the pair it gives the value of the energy
form at `data(cos) + i data(sin)` as energies of the function `mode(cos) + i mode(sin)`. The
layout has the single angular mode `ι₁`, so the sum over the modes has one term. By the lift
of time harmonics this function is the label mode of the periodic field almost everywhere on
the cell, and the energies of a cell do not see null sets.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of`: if
  `HarmonicLiftStatement`, `LocalRepresentsStatement`, `LocalModeDataPairStatement`,
  `LocalEnergyValueStatement` and `EnergyAeCongrStatement` hold, then
  `HarmonicEnergyFormValueStatement` holds: for a harmonic layout with the single angular mode
  `ι₁`, a periodic field of second order and a periodic pressure, the value of the energy form
  with weights `e`, `eω` at `harmonicData L (labelTime ι) v G H Pg` is `e` times the strain energy
  plus `eω` times the vorticity energy of the label `ι`.

## Relations

The proposition is defined in `NavierStokes.Unforced.CertCell.EnergyLeafBoundForm`, and the
local statements in `NavierStokes.Unforced.CertCell.LocalFieldDefs2`.
`Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of_lift`
(`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed`) supplies four of the five
hypotheses.

The module uses the shared lemmas `Breakdown.CertCell.CellCalculus.harmonicMode_label` of
`NavierStokes.Unforced.CertCell.CellCalculusStatements`, `Breakdown.CertCell.even_label` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`, and `PDE.Analysis.ae_fst_ne_zero` of
`PDE.Analysis.MeasureTheory.AlmostEverywhere`.

## What stays open

The five statements are hypotheses here; they are proved in the `Local` modules, in
`NavierStokes.Unforced.CertCell.EnergyAeCongr` and in
`NavierStokes.Unforced.CertCell.HarmonicProfiles`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CertCell.CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace Internal.HarmonicEnergyValue

end Internal.HarmonicEnergyValue

open Internal.HarmonicEnergyValue in
/-- If five statements hold, then `HarmonicEnergyFormValueStatement` holds. The five are
`HarmonicLiftStatement`, `LocalRepresentsStatement`, `LocalModeDataPairStatement`,
`LocalEnergyValueStatement` and `EnergyAeCongrStatement`. The conclusion says that for a harmonic
layout with the single angular mode `ι₁`, a periodic field of second order and a periodic pressure,
the value of the energy form with weights `e`, `eω` at `harmonicData L (labelTime ι) v G H Pg` is
`e` times the strain energy plus `eω` times the vorticity energy of the label `ι`. -/
theorem harmonicEnergyFormValue_of (h1 : HarmonicLiftStatement) (h2 : LocalRepresentsStatement)
    (h3 : LocalModeDataPairStatement) (h4 : LocalEnergyValueStatement) (h5 : EnergyAeCongrStatement) :
    HarmonicEnergyFormValueStatement := by
  intro m K B ι L hL _ v G H Pg hP hPg e eω
  obtain ⟨c, S, hco, hSm, hcl⟩ := hL
  subst hco
  obtain ⟨hc, hs, hmode⟩ := h1 c.order v G H hP (labelTime ι)
  have hac : IsLocalAdmissible (cosTuple (labelTime ι) v G H Pg) := ⟨hc, (hPg.harmonic_gradient _).1⟩
  have has : IsLocalAdmissible (sinTuple (labelTime ι) v G H Pg) := ⟨hs, (hPg.harmonic_gradient _).2⟩
  have hK : IsCellBox K := hcl.box_valid
  have hB : IsCellBases K B := hcl.bases_valid
  have hM := h3 c.order K B (layoutIndex L) _ _ _ _ _ _ _ _ hK hB hc hs (h2 c K S B L hcl _ hac)
    (h2 c K S B L hcl _ has)
  have hV := h4 c.order K B (layoutIndex L) _ _ _ hK hB hcl.degSide_pos hcl.degSide_le hM
    (fun _ => e) (fun _ => eω)
  have hdata : harmonicData L (labelTime ι) v G H Pg = fun d =>
      L.trueData (cosTuple (labelTime ι) v G H Pg) d + Complex.I * L.trueData (sinTuple (labelTime ι) v G H Pg) d :=
    rfl
  have hmem : ι.1 ∈ L.modes := by
    rw [hcl.modes_eq, hSm]
    exact Finset.mem_singleton_self _
  rw [hdata, hV, Fintype.sum_eq_single ⟨ι.1, hmem⟩ (fun n hn => absurd (Subtype.ext (by
    have h : (n : ℤ) ∈ ({ι.1} : Finset ℤ) := by
      rw [← hSm, ← hcl.modes_eq]
      exact n.2
    exact Finset.mem_singleton.1 h)) hn)]
  have hm := hmode ι.1 (even_label ι)
  rw [harmonicMode_label ι] at hm
  have hae : ∀ᵐ p ∂(volume.restrict K.rect),
      (∀ a b, gradAt c.order ι G a b p = gradMode c.order ι.1 (harmonicCos (labelTime ι) G) a b p
        + Complex.I * gradMode c.order ι.1 (harmonicSin (labelTime ι) G) a b p) ∧
      (∀ a b c', slopeAt c.order ι H a b c' p = modeThird c.order ι.1 (harmonicCos (labelTime ι) H) a b c' p
        + Complex.I * modeThird c.order ι.1 (harmonicSin (labelTime ι) H) a b c' p) := by
    rw [ae_restrict_iff' (show MeasurableSet K.rect from measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards [hm, ae_fst_ne_zero] with p hp hp0 hpr
    have hpr' : p ∈ Set.Icc K.r₁ K.r₂ ×ˢ Set.Icc K.z₁ K.z₂ := hpr
    have h0 : 0 < p.1 := lt_of_le_of_ne (le_trans hK.r_order.1 hpr'.1.1) (Ne.symm hp0)
    exact ⟨(hp h0).2.1, (hp h0).2.2⟩
  clear hV hM hmode hm h1 h2 h3 h4 hac has hc hs hdata
  unfold labelStrainEnergy labelVorticityEnergy
  refine congrArg₂ (· + ·) (congrArg (e * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
    (congrArg (eω * ·) (Finset.sum_congr rfl fun i _ => ?_))
  · have hg : (fun p => gradMode c.order ι.1 (harmonicCos (labelTime ι) G) a b p
        + Complex.I * gradMode c.order ι.1 (harmonicSin (labelTime ι) G) a b p) =ᵐ[volume.restrict K.rect]
        gradAt c.order ι G a b := hae.mono fun p hp => (hp.1 a b).symm
    have hs : ∀ c', (fun p => modeThird c.order ι.1 (harmonicCos (labelTime ι) H) a b c' p
        + Complex.I * modeThird c.order ι.1 (harmonicSin (labelTime ι) H) a b c' p) =ᵐ[volume.restrict K.rect]
        slopeAt c.order ι H a b c' := fun c' => hae.mono fun p hp => (hp.2 a b c').symm
    have ht : (fun p : ℝ × ℝ => (p.1 : ℂ) * (modeThird c.order ι.1 (harmonicCos (labelTime ι) H) a b 1 p
        + Complex.I * modeThird c.order ι.1 (harmonicSin (labelTime ι) H) a b 1 p)) =ᵐ[volume.restrict K.rect]
        turnedSlopeAt c.order ι H a b := hae.mono fun p hp => by simp only [turnedSlopeAt, hp.2]
    rw [(h5 K hK _ _ _ _ _ _ hg (hs 0)).1, (h5 K hK _ _ _ _ _ _ hg (hs 2)).2.1,
      (h5 K hK L.degCoef L.degSide _ _ _ _ ht ht).2.2]
  · have hg : (fun p => curlComp (fun a b => gradMode c.order ι.1 (harmonicCos (labelTime ι) G) a b p
        + Complex.I * gradMode c.order ι.1 (harmonicSin (labelTime ι) G) a b p) i) =ᵐ[volume.restrict K.rect]
        fun p => curlComp (fun a b => gradAt c.order ι G a b p) i := hae.mono fun p hp => by simp only [hp.1]
    have hs : ∀ c', (fun p => curlComp (fun a b => modeThird c.order ι.1 (harmonicCos (labelTime ι) H) a b c' p
        + Complex.I * modeThird c.order ι.1 (harmonicSin (labelTime ι) H) a b c' p) i)
        =ᵐ[volume.restrict K.rect] fun p => curlComp (fun a b => slopeAt c.order ι H a b c' p) i :=
      fun c' => hae.mono fun p hp => by simp only [hp.2]
    have ht : (fun p : ℝ × ℝ => curlComp (fun a b => (p.1 : ℂ) *
        (modeThird c.order ι.1 (harmonicCos (labelTime ι) H) a b 1 p
          + Complex.I * modeThird c.order ι.1 (harmonicSin (labelTime ι) H) a b 1 p)) i)
        =ᵐ[volume.restrict K.rect] fun p => curlComp (fun a b => turnedSlopeAt c.order ι H a b p) i :=
      hae.mono fun p hp => by simp only [turnedSlopeAt, hp.2]
    rw [(h5 K hK _ _ _ _ _ _ hg (hs 0)).1, (h5 K hK _ _ _ _ _ _ hg (hs 2)).2.1,
      (h5 K hK L.degCoef L.degSide _ _ _ _ ht ht).2.2]

end Breakdown.CertCell.CellCalculus
