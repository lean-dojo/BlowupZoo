/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchKeyFlipMain
public import NavierStokes.Unforced.CertCell.HarmonicProfiles
import PDE.Analysis.MeasureTheory.AlmostEverywhere
import PDE.Analysis.MeasureTheory.Integrability

/-!
# Key values on the plane `z = 0` under the flip: the statement closed

A key on the plane `z = 0` may be stored for only one of the angular indices `n` and `-n`, and the
rule `KeyPlaneFlip` relates the two. Its proof needs that the stream key on the plane vanishes at
odd time frequencies, which `Breakdown.CertCell.Assembly.oddStreamKeyZero_holds` shows from
`PlanePairInternal.PlaneTraceFacts` and `L.order = D.azimuthOrder`.
`Breakdown.CertCell.Assembly.keyPlaneFlip_holds` then gives `KeyPlaneFlip D L` under the same two
hypotheses. `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift` in
`NavierStokes.Unforced.CertCell.RowsMatchBridge` uses it.

## Motivation

A key on the plane `z = 0` may be stored only for one of the angular indices `n` and `-n`.
The rule that relates the two is `KeyPlaneFlip`. Its proof needs one more fact: the stream
key on the plane vanishes when the time frequency is odd. This module proves that fact and
closes the rule. It serves the key rows in the proof that the rows match the fields, for
the tree certificate of the cell layer (question `unforced`).

## The idea

In the cell layer a perturbation is invariant under the flip `y ↦ (y₀, -y₁, -y₂)`, which
reverses `z` and the angle. On the plane `z = 0` this turns the mode of angular index `n`
into the mode of index `-n`, with the sign `+` for the radial component and `-` for the
other two. For index zero the axial component is therefore equal to minus itself on the
plane, so its trace there is zero, and the stream value `∫₀ʳ s v_z(s, 0) ds` vanishes. To
use the flip rule of the strip data for every frequency `ν`, the complex mode of the
harmonic `(ν, n m)` is written as the angular mode of the cosine harmonic plus `i` times
that of the sine harmonic, without the parity condition that a label imposes.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.OddKeyStream.timeMode_lift`: for a periodic
  field of second order and all integers `ν`, `n`, at almost every point `p` of the half
  plane with `r > 0` the modes `modeVel (ν, n m) v` and `modeGrad (ν, n m) G`, taken at time
  zero and at `planePoint p`, equal the angular modes of index `n` of the cosine harmonic
  plus `i` times those of the sine harmonic.
* **all** `Breakdown.CertCell.Assembly.oddStreamKeyZero_holds`: from
  `PlanePairInternal.PlaneTraceFacts` and `L.order = D.azimuthOrder`, the statement
  `OddStreamKeyZero D L`: for fields with `GaugeKey.fieldHyp`, odd `ν` and `0 ≤ r`,
  `keyHarmonic L ν v G H Pg (.stream (r, 0)) = 0`.
* **all** `Breakdown.CertCell.Assembly.keyPlaneFlip_holds`: under the same two hypotheses,
  `KeyPlaneFlip D L`.

## Relations

The module uses `Breakdown.CertCell.Assembly.keyPlaneFlip_of` of
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlipMain` and the splitting of modes into
harmonics from `NavierStokes.Unforced.CertCell.HarmonicProfiles`.
`keyPlaneFlip_holds` is used by `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift` in
`NavierStokes.Unforced.CertCell.RowsMatchBridge`.

## What stays open

The facts on traces on the plane, `Breakdown.CertCell.PlanePairInternal.PlaneTraceFacts`,
are a hypothesis here. `NavierStokes.Unforced.CertCell.CellLayerClosed` supplies them.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField
  CellCalculus

namespace Internal.OddKeyStream

open CellCalculus.Internal.HarmonicProfiles in
/-- For a periodic field of second order, the modes `modeVel (ν, n * m) v` and
`modeGrad (ν, n * m) G` are angular modes of its harmonics `ν` in time. For all integers `ν`, `n`
and almost every `p` with `p.1 > 0`, taken at time zero and at `planePoint p`, they equal the
angular modes of index `n` of the cosine harmonic plus `i` times those of the sine harmonic. -/
theorem timeMode_lift (m : ℕ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hv : IsPeriodicSecondOrder v G H) (ν n : ℤ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 →
      (∀ a, modeVel (ν, n * m) v 0 (planePoint p) a
          = modeVec m n (harmonicCos ν v) p.1 p.2 a + Complex.I * modeVec m n (harmonicSin ν v) p.1 p.2 a) ∧
      (∀ a b, modeGrad (ν, n * m) G 0 (planePoint p) (a, b)
          = gradMode m n (harmonicCos ν G) a b p + Complex.I * gradMode m n (harmonicSin ν G) a b p) := by
  filter_upwards [ae_integrable_orbit (fun z : ℝ × Space => v z.1 z.2) hv.measurable_velocity
      (box_velocity v G H hv),
    ae_integrable_orbit (fun z : ℝ × Space => G z.1 z.2) hv.measurable_gradient (box_gradient v G H hv)]
    with p hpv hpG hp0
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have h := mode_split _ (hpv hp0) (fun τ θ => by simp only [axialRot_add_two_pi]) (velFun a)
      (continuous_velFun a) (velFun_bound a) (velFun_periodic a) ν (n * m)
    simp only [modeVel, modeAverage, modeVec, zero_add, rot_neg_apply, frameVec_eq, cylPoint_eq_rot,
      harmonicCos, harmonicSin, azimuth]
    simp only [velFun, innerSL_apply_apply, Coercive.Internal.ModeRotation.expFactor] at h
    push_cast at h ⊢
    exact h
  · have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
    have h := mode_split _ (hpG hp0) (fun τ θ => by simp only [axialRot_add_two_pi]) (gradFun a b)
      (continuous_gradFun a b) (gradFun_bound a b) (gradFun_periodic a b) ν (n * m)
    simp only [modeGrad, modeAverage, zero_add, rot_unitVector, rot_neg_apply, gradMode, modeMat, frameMat_eq,
      cylPoint_eq_rot, harmonicCos, harmonicSin, azimuth]
    simp only [gradFun, velFun, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, Coercive.Internal.ModeRotation.expFactor] at h
    push_cast at h ⊢
    exact h

end Internal.OddKeyStream

open PlaneFlipFacts PlaneOdd.Internal CellCert.CellCoordinates

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- If `PlanePairInternal.PlaneTraceFacts` holds and `L.order = D.azimuthOrder`, then
`OddStreamKeyZero D L`. That is, for fields with `GaugeKey.fieldHyp`, odd `ν` and `0 ≤ r`,
`keyHarmonic L ν v G H Pg (.stream (r, 0)) = 0`. `PlanePairInternal.PlaneTraceFacts` is a structure
of eight propositions, among them `HarmonicLiftStatement`, `PeriodicSecondOrderHolds`,
`StripDataFlipAxisHolds` and `CornerDataFlipAxisHolds`. -/
theorem oddStreamKeyZero_holds (hF : PlanePairInternal.PlaneTraceFacts) {D : CellLayerData k C nE nM}
    (L : CellLayout) (_hL : L.order = D.azimuthOrder) : OddStreamKeyZero D L := by
  intro q v G H g Pg hyp ν hν r hr
  obtain ⟨-, hmc, hpert, -, -⟩ := hyp
  have hv := hF.second _ _ _ _ _ _ hpert
  obtain ⟨hc, hs, -⟩ := hF.lift L.order v G H hv ν
  have hlift := Internal.OddKeyStream.timeMode_lift L.order v G H hv ν 0
  simp only [zero_mul] at hlift
  show heightStripMoment 0 (0 + 1) 0 r (fun r => r) (fun p => modeVec L.order 0 (harmonicCos ν v) p.1 p.2 2)
        (gradMode L.order 0 (harmonicCos ν G) 2 2) (fun _ => 1)
      + Complex.I * heightStripMoment 0 (0 + 1) 0 r (fun r => r)
        (fun p => modeVec L.order 0 (harmonicSin ν v) p.1 p.2 2) (gradMode L.order 0 (harmonicSin ν G) 2 2)
        (fun _ => 1) = 0
  by_cases hlh : (0 : ℝ) < r
  swap
  · rw [strip_null _ _ _ _ _ _ _ _ hlh, strip_null _ _ _ _ _ _ _ _ hlh, mul_zero, add_zero]
  have hh : (0 : ℝ) < 0 + 1 := by norm_num
  have hK : IsCompact (Icc 0 r ×ˢ Icc (min (0 : ℝ) (0 + 1)) (max (0 : ℝ) (0 + 1))) := isCompact_Icc.prod isCompact_Icc
  have hM : MeasurableSet (Icc 0 r ×ˢ Icc (min (0 : ℝ) (0 + 1)) (max (0 : ℝ) (0 + 1))) :=
    measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨cV, cG⟩ := mode_int hc L.order (hi := r) (z₁ := min (0 : ℝ) (0 + 1)) (z₂ := max (0 : ℝ) (0 + 1)) le_rfl
  obtain ⟨sV, sG⟩ := mode_int hs L.order (hi := r) (z₁ := min (0 : ℝ) (0 + 1)) (z₂ := max (0 : ℝ) (0 + 1)) le_rfl
  rw [strip_combine (wt := fun r => r) (t := fun _ => (1 : ℝ)) (F := SideTrace.planeVelocity (ν, 0) v 2) (dF := SideTrace.planeGrad (ν, 0) G 2 2)
    (integrableOn_add_mul_continuous_of_isCompact hK (cV 2) (cG 2 2) 0 (0 + 1) continuous_id' continuous_const)
    (integrableOn_add_mul_continuous_of_isCompact hK (sV 2) (sG 2 2) 0 (0 + 1) continuous_id' continuous_const)
    (by
      filter_upwards [ae_restrict_of_ae_fst_pos_imp hM (fun p hp => hp.1.1) hlift] with p hp
      exact ⟨hp.1 2, hp.2 2 2⟩)]
  have e := (hF.strip _ _ v G H g hpert hmc.flip (ν, 0) 2 0 r (0 + 1) (0 + 1) (fun r => r) (fun _ => 1) le_rfl hlh
    hh hh continuous_id' continuous_const).1
  rw [flipLabel_axis, show frameSign (2 : Fin 3) = -1 by simp [frameSign]] at e
  push_cast at e
  linear_combination e / 2

/-- The flip rule `KeyPlaneFlip D L` for key values on the plane `z = 0` holds, given the plane
trace facts. The hypotheses are `PlanePairInternal.PlaneTraceFacts` and `L.order = D.azimuthOrder`.
The proof is `keyPlaneFlip_of` applied to `oddStreamKeyZero_holds`, which says that the stream key
on the plane vanishes at odd time frequencies. -/
theorem keyPlaneFlip_holds (hF : PlanePairInternal.PlaneTraceFacts) {D : CellLayerData k C nE nM}
    (L : CellLayout) (hL : L.order = D.azimuthOrder) : KeyPlaneFlip D L :=
  keyPlaneFlip_of hF L hL (oddStreamKeyZero_holds hF L hL)

end Assembly

end CertCell

end Breakdown
