/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CreditEvalStatements
public import NavierStokes.Unforced.CertCell.StripDataFlipLinks

/-!
# The credit data of the cell states are the plane data of the patches

A credit form is evaluated in the tree at coordinates of the cell states, while the credit bound of
a patch is about moments of a velocity mode on the plane `z = 0`.
`Breakdown.CertCell.CreditEval.creditEvalMatches` proves that the two vectors agree: `creditData D R
j v G H Pg κ ζ η = (R.creditPatch j).data v G` for every patch `j`, under `CreditEvalConditions D R`
and five hypotheses. The hypotheses are that every perturbation is a periodic field of second order,
`HarmonicSideDataStatement`, `Bridge.TraceHeightHolds`, `Bridge.ModeHeightDerivHolds` and
`Bridge.StripMomentTraceHolds`. `NavierStokes.Unforced.CertCell.CellLayerPartProofs` supplies them.

## Motivation

A credit form is evaluated in the tree at entries of the cell states: for each datum of a
patch, one coordinate of the state of the cell that owns it. The credit bound of a patch is
about moments of the velocity mode on the plane `z = 0`. This module proves that the two
vectors are equal. It serves the bound of the credit leaves in the cell layer (question
`unforced`).

## The idea

The conditions on the credit evaluations say that the coordinate chosen for a datum is a side
velocity datum of the owner cell: the axial component, on a face segment on the plane `z = 0`
with the endpoints and the test function of the segment of the patch, for the label of the
patch. The statement on the side data of harmonics identifies such a coordinate with the
moment of the label mode on that segment, computed over a strip whose height is fixed by the
layout. A side velocity datum does not depend on the pressure. The moment of the patch is
computed over a strip whose height is fixed by the patch; the two strips give the same value,
because a strip moment is an integral of traces at `z = 0` and a trace does not depend on the
height.

## Main results

* **all** `Breakdown.CertCell.CreditEval.creditEvalMatches`: if every perturbation is a
  periodic field of second order and `HarmonicSideDataStatement`, `Bridge.TraceHeightHolds`,
  `Bridge.ModeHeightDerivHolds`, `Bridge.StripMomentTraceHolds` hold, then
  `CreditEvalMatchesHolds` holds: under `CreditEvalConditions D R`, for every parameter, every
  perturbation, all `Pg`, `κ`, `ζ`, `η` and every patch `j`,
  `creditData D R j v G H Pg κ ζ η = (R.creditPatch j).data v G`.
* **all** `Breakdown.CertCell.CreditEval.Internal.OwnerEvalLinks.strip_height_eq`: for a
  perturbation, the strip moment on `z = 0` of the axial velocity mode against a continuous
  test function on `[lo, hi]`, `lo > 0`, is the same for two heights `h, h' > 0`.
* **all** `Breakdown.CertCell.CreditEval.Internal.OwnerEvalLinks.sideVelocity_pressure_free`:
  a side velocity datum of `modeData` is the same for two pressure fields.
* **general lemma** `Breakdown.CertCell.CreditEval.Internal.OwnerEvalLinks.zero_isPeriodicPressure`,
  `Breakdown.SteadyCert.gradientField_zero` (in `NavierStokes.Unforced.FracCert.DefsLemmas`): the
  zero field is a periodic pressure and a gradient field.

## Relations

`Breakdown.CertCell.CreditEval.creditData` and the proposition are defined in
`NavierStokes.Unforced.CertCell.CreditEvalStatements`, and
`Breakdown.CertCell.CreditEval.CreditEvalConditions` in
`NavierStokes.Unforced.CertCell.StatementDefs`. `Breakdown.CertCell.creditEvalMatches_closed`
(`NavierStokes.Unforced.CertCell.CellLayerPartProofs`) supplies the hypotheses, among them
`Breakdown.CertCell.CellCalculus.harmonicSideData_holds`.

The module uses the shared lemmas `Breakdown.CertCell.CellCalculus.harmonicMode_label` of
`NavierStokes.Unforced.CertCell.CellCalculusStatements`, and `Breakdown.CertCell.even_label` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

The five hypotheses are proved in their own modules. `CreditEvalConditions D R` is a condition
on the data of a cell system (the field `credit_evaluations` of the cell hypothesis).
-/

@[expose] public section

open MeasureTheory Set Matrix

noncomputable section

namespace Breakdown.CertCell.CreditEval

namespace Internal.OwnerEvalLinks

open CellCert.CellFormula CellCalculus Bridge Bridge.Internal.StripFlipLinks

theorem zero_isPeriodicPressure : IsPeriodicPressure (0 : ℝ → Space → Space) := by
  refine ⟨?_, fun _ _ => rfl, fun R => by simp, fun ν => ?_⟩
  · simp only [Pi.zero_apply]
    exact aestronglyMeasurable_const
  · have hc : harmonicCos ν (0 : ℝ → Space → Space) = 0 := by
      funext y
      simp [harmonicCos]
    have hs : harmonicSin ν (0 : ℝ → Space → Space) = 0 := by
      funext y
      simp [harmonicSin]
    rw [hc, hs]
    exact ⟨SteadyCert.gradientField_zero, SteadyCert.gradientField_zero⟩

/-- A side velocity datum of `modeData` is the same for two pressure fields. -/
theorem sideVelocity_pressure_free (A : CellModeLayouts) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg Pg' : ℝ → Space → Space) (m : (A.layout ι).modes) (s : Fin (A.layout ι).segCount) (a : Fin 3)
    (e : Fin ((A.layout ι).degSide + 2)) :
    modeData A ι v G H Pg (CellDatum.sideVelocity m s a e) = modeData A ι v G H Pg' (CellDatum.sideVelocity m s a e) := by
  -- `velMode` is unfolded too, so that the pressure leaves both sides before they are compared: with `rfl`
  -- the kernel would first compare the two tuples, which differ in the pressure, and unfold the integrals
  unfold modeData harmonicData CellLayout.trueData CellDatum.sideVelocity CellLayout.velMode
  simp only [Sum.elim_inl, Sum.elim_inr, CellLayout.gradModeOf, cosTuple, sinTuple]

/-- If three bridge propositions hold, the strip moment on `z = 0` of the axial velocity mode of a
perturbation does not depend on the height `h > 0`. Precisely, if `StripMomentTraceHolds`,
`TraceHeightHolds` and `ModeHeightDerivHolds` hold, then for `0 < lo < hi`, a continuous `t` and
`h, h' > 0`, `heightStripMoment 0 h lo hi (fun _ => 1) F dF t` has the same value with `h'` in place
of `h`. Here `F p = planeVel ξ v 2 p.1 p.2` and `dF p = planeVelHeight ξ G 2 p.1 p.2` are the axial
velocity mode and its height derivative. -/
theorem strip_height_eq (hM : StripMomentTraceHolds) (hT : TraceHeightHolds) (hD : ModeHeightDerivHolds)
    {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hp : IsPerturbation Γ P v G H g) (ξ : ℤ × ℤ) {h h' lo hi : ℝ}
    {t : ℝ → ℝ} (hh : 0 < h) (hh' : 0 < h') (hlo : 0 < lo) (hlohi : lo < hi) (ht : Continuous t) :
    heightStripMoment 0 h lo hi (fun _ => 1) (fun p => planeVel ξ v 2 p.1 p.2)
        (fun p => planeVelHeight ξ G 2 p.1 p.2) t
      = heightStripMoment 0 h' lo hi (fun _ => 1) (fun p => planeVel ξ v 2 p.1 p.2)
        (fun p => planeVelHeight ξ G 2 p.1 p.2) t := by
  obtain ⟨iF, iFz, -⟩ := plane_rect_integrable hp ξ 2 (a₁ := lo) (b₁ := hi) (c₁ := 0) (d₁ := h) hlo
  obtain ⟨iF', iFz', -⟩ := plane_rect_integrable hp ξ 2 (a₁ := lo) (b₁ := hi) (c₁ := 0) (d₁ := h') hlo
  rw [hM h lo hi (fun _ => 1) t _ _ hh hlohi iF iFz continuous_const ht,
    hM h' lo hi (fun _ => 1) t _ _ hh' hlohi iF' iFz' continuous_const ht]
  have hDa := hD Γ P v G H g hp ξ 2
  rw [ae_restrict_iff' measurableSet_Ioi] at hDa
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hDa] with r hr hmem
  rw [uIoc_of_le hlohi.le] at hmem
  have h2 := hr (hlo.trans hmem.1)
  exact congrArg _ (trace_eq_at_heights hT (fun k hk => (h2 k hk).1) hh hh')

end Internal.OwnerEvalLinks

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus Internal.OwnerEvalLinks in
/-- If every perturbation is a periodic field of second order and four further propositions hold,
then `CreditEvalMatchesHolds` holds. It says that under `CreditEvalConditions D R`, for every
parameter of the certificate, every perturbation, all `Pg`, `κ`, `ζ`, `η` and every patch `j`,
`creditData D R j v G H Pg κ ζ η = (R.creditPatch j).data v G`. The four propositions are
`HarmonicSideDataStatement`, `Bridge.TraceHeightHolds`, `Bridge.ModeHeightDerivHolds` and
`Bridge.StripMomentTraceHolds`. -/
theorem creditEvalMatches
    (hP : ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
      IsPerturbation Γ P v G H g → IsPeriodicSecondOrder v G H)
    (hS : HarmonicSideDataStatement) (hT : Bridge.TraceHeightHolds) (hD : Bridge.ModeHeightDerivHolds)
    (hM : Bridge.StripMomentTraceHolds) : CreditEvalMatchesHolds := by
  intro k C nE nM D R hC q hq v G H g hpert Pg κ ζ η j
  funext d
  obtain ⟨n, s, e, hn, hx, hrad, hlev, hoth, hlo, hhi, htest⟩ := hC.side_datum j d
  have hpso := hP _ _ v G H g hpert
  obtain ⟨c, S, hco, -, hcl⟩ :=
    (hC.layouts_valid (R.creditOwner j d)).layout_valid _ (R.creditCoord j d).1.2
  have hL : IsHarmonicLayout D.azimuthOrder (D.mesh.box (R.creditOwner j d))
      (R.layouts (R.creditOwner j d)).bases
      ((R.layouts (R.creditOwner j d)).layout (R.creditCoord j d).1.1).modes
      ((R.layouts (R.creditOwner j d)).layout (R.creditCoord j d).1.1) :=
    ⟨c, S, hco, hcl.modes_eq.symm, hcl⟩
  have hev : Even ((n : ℤ) + labelTime (R.creditCoord j d).1.1) := by
    rw [hn]
    exact even_label _
  have key := (hS D.azimuthOrder _ _ _ hL v G H 0 hpso zero_isPeriodicPressure
    (labelTime (R.creditCoord j d).1.1) n hev).1 s 2 e
  rw [hn, CellCalculus.harmonicMode_label] at key
  have hseg := (hC.patches_valid j).segments ((R.creditPatch j).dataOf d).1
  have htf : (((R.layouts (R.creditOwner j d)).layout (R.creditCoord j d).1.1).segment s).test (e : ℕ)
      = ((R.creditPatch j).segment ((R.creditPatch j).dataOf d).1).test ((R.creditPatch j).dataOf d).2 :=
    funext htest
  show modeData (R.layouts (R.creditOwner j d)) (R.creditCoord j d).1.1 v G H Pg (R.creditCoord j d).2 = _
  rw [hx, sideVelocity_pressure_free _ _ v G H Pg 0]
  unfold modeData
  rw [key]
  unfold FaceSegment.moment
  simp only [hrad, ite_false, hlev, hlo, hhi, htf, Bool.false_eq_true]
  unfold Bridge.CreditPatch.data Bridge.PlaneSegment.velocityData
  rw [← hC.mode_label j d]
  exact strip_height_eq hM hT hD hpert _ hoth hseg.height_pos hseg.lower_pos hseg.lower_lt_upper
    (hseg.test_continuous _)

end Breakdown.CertCell.CreditEval
