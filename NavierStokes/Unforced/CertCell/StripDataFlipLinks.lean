/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ModeHeightDerivative

/-!
# Strip moments on the plane `z = 0` under the flip, away from the axis

For a perturbation whose symmetries contain the flip with time shift zero, the strip moments on the
plane `z = 0` of the mode of `flipLabel ξ` equal those of the mode of `ξ` up to the sign
`±frameSign a`. `Breakdown.CertCell.Bridge.stripDataFlip` derives this, `StripDataFlipHolds`, from
`PlaneDataFlipHolds`, `StripMomentTraceHolds`, `TraceHeightHolds` and `ModeHeightDerivHolds`. The
strips are `[lo, hi] × [0, h]` with `lo > 0`, and the two sides may have different heights.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` applies it in
`Breakdown.CertCell.stripDataFlip_closed`.

## Motivation

On the faces of the cells that lie on the plane `z = 0`, the data of the mode with the flipped
harmonic must agree up to a sign with the data of the mode itself, because the perturbation is
invariant under the flip. The cell calculus records face data as strip moments. This module
proves the relation for strip moments over `[lo, hi] × [0, h]` with `lo > 0`. It serves the
matching of the rows of the tree with the fields in the cell layer (question `unforced`).

## The idea

By `StripMomentTraceHolds`, the height strip moment of `(F, dF)` over `[lo, hi] × [0, h]` is
the integral in `r` of `wt(r) t(r)` times `upperTrace` of the slice at `r`. For the modes of a
perturbation the slices have weak derivatives in `z` on every interval `(-h, h)`
(`ModeHeightDerivHolds`), so the trace does not depend on the height `h` (`TraceHeightHolds`).
`PlaneDataFlipHolds` gives, for almost every `r > 0`, the relations between the traces of the
mode of `flipLabel ξ` and of the mode of `ξ`. Integrating them against `wt t` gives the
relations between the strip moments, where the two sides may have different heights. The
integrability on rectangles away from the axis comes from the local integrability of `v`, `G`
and `H` and from the representation of a mode as an average over the time and the angle.

## Main results

* **all** `Breakdown.CertCell.Bridge.stripDataFlip`: from `PlaneDataFlipHolds`,
  `StripMomentTraceHolds`, `TraceHeightHolds` and `ModeHeightDerivHolds`, the proposition
  `StripDataFlipHolds`. The statement has two more hypotheses, `HessianEnergyIdentityHolds`
  and `VelocitySixthIntegralHolds`, which the proof does not use. The conclusion: for every
  perturbation `(v, G, H, g)` whose set of symmetries contains the flip with time shift zero,
  every harmonic `ξ`, component `a`, `0 < lo < hi`, heights `h, h' > 0` and continuous `wt`,
  `t`, the strip moment of height `h` of `planeVel` with `planeVelHeight` for `flipLabel ξ`
  equals `frameSign a` times the strip moment of height `h'` for `ξ`, and the strip moment of
  `planeVelHeight` with `planeVelHeight2` for `flipLabel ξ` equals `-frameSign a` times the
  one for `ξ`.
* **all** `Breakdown.CertCell.Bridge.Internal.StripFlipLinks.plane_rect_integrable`: for a
  perturbation, a harmonic `ξ`, a component `a` and a rectangle `[a₁, b₁] × [c₁, d₁]` with
  `a₁ > 0`, the functions `planeVel`, `planeVelHeight` and `planeVelHeight2` are integrable on
  the rectangle.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.StripFlipLinks.trace_eq_at_heights`: from
  `TraceHeightHolds`, `upperTrace f fz h = upperTrace f fz h'` for `h, h' > 0` when `fz` is the
  weak derivative of `f` on every interval `(-h, h)`.

These are all public declarations of the module.

## Relations

The propositions and `Breakdown.CertCell.Bridge.upperTrace`, `Breakdown.CertCell.Bridge.planeVel`
are defined in `NavierStokes.Unforced.CertCell.BridgeStatements`. The module imports
`NavierStokes.Unforced.CertCell.ModeHeightDerivative` for the representation of the modes as
averages, and uses `Breakdown.Coercive.perturbationLocalIntegrabilityHolds_proof`.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` applies the theorem and obtains
`Breakdown.CertCell.stripDataFlip_closed`, which enters the proof of
`Breakdown.CertCell.Assembly.RowsMatchFields`. The two lemmas are used by
`NavierStokes.Unforced.CertCell.CreditEvalLinks` and
`NavierStokes.Unforced.CertCell.PatchEntryLinks`. The version for strips that touch the axis is
`Breakdown.CertCell.SideTrace.stripDataFlipAxis`.

## What stays open

The theorem is an implication from propositions on modes and traces that other modules prove:
`NavierStokes.Unforced.CertCell.StripMomentTrace` proves `StripMomentTraceHolds`, and
`NavierStokes.Unforced.CertCell.CellLayerJunctions` supplies the others. The flip symmetry of
the perturbation is a hypothesis of the statement.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.Bridge

namespace Internal.StripFlipLinks

open HeightModes HeightOrbit

/-- For a perturbation, the plane modes `planeVel ξ v a`, `planeVelHeight ξ G a` and
`planeVelHeight2 ξ H a` are integrable on every rectangle away from the axis. The rectangle is
`Icc a₁ b₁ ×ˢ Icc c₁ d₁` with `0 < a₁`, and each mode is taken as a function of `p` at `p.1` and
`p.2`. -/
theorem plane_rect_integrable {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hp : IsPerturbation Γ P v G H g) (ξ : ℤ × ℤ) (a : Fin 3)
    {a₁ b₁ c₁ d₁ : ℝ} (h0 : 0 < a₁) :
    IntegrableOn (fun p : ℝ × ℝ => planeVel ξ v a p.1 p.2) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) ∧
      IntegrableOn (fun p : ℝ × ℝ => planeVelHeight ξ G a p.1 p.2) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) ∧
      IntegrableOn (fun p : ℝ × ℝ => planeVelHeight2 ξ H a p.1 p.2) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) := by
  obtain ⟨lv, lG, lH⟩ := Coercive.perturbationLocalIntegrabilityHolds_proof Γ P v G H g hp
  have L1s := frameCoord_smooth a
  have L2s : ContDiff ℝ ∞ (axialL (frameCoord a)) := L1s.clm_comp contDiff_const
  have L3s : ContDiff ℝ ∞ (axialL (axialL (frameCoord a))) := L2s.clm_comp contDiff_const
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun p : ℝ × ℝ => planeVel ξ v a p.1 p.2) =
        fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg v (frameCoord a) ξ.1 ξ.2 p :=
      funext fun p => vel_rep ξ v a p
    rw [e]
    exact (waveAvg_integrableOn v lv _ L1s.continuous _ _ h0).const_mul _
  · have e : (fun p : ℝ × ℝ => planeVelHeight ξ G a p.1 p.2) =
        fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg G (axialL (frameCoord a)) ξ.1 ξ.2 p :=
      funext fun p => gradz_rep ξ G a p
    rw [e]
    exact (waveAvg_integrableOn G lG _ L2s.continuous _ _ h0).const_mul _
  · have e : (fun p : ℝ × ℝ => planeVelHeight2 ξ H a p.1 p.2) =
        fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg H (axialL (axialL (frameCoord a))) ξ.1 ξ.2 p :=
      funext fun p => secondDerivzz_rep ξ H a p
    rw [e]
    exact (waveAvg_integrableOn H lH _ L3s.continuous _ _ h0).const_mul _

/-- If `TraceHeightHolds`, then `upperTrace f fz h = upperTrace f fz h'` for all `h, h' > 0`, when
`fz` is the weak derivative of `f` on every interval `(-h, h)`. The last hypothesis is
`HasWeakDerivOn f fz (-h) h` for every `h > 0`. -/
theorem trace_eq_at_heights (hT : TraceHeightHolds) {f fz : ℝ → ℂ}
    (hw : ∀ h : ℝ, 0 < h → HasWeakDerivOn f fz (-h) h) {h h' : ℝ} (h0 : 0 < h) (h0' : 0 < h') :
    upperTrace f fz h = upperTrace f fz h' := by
  rcases le_total h h' with hle | hle
  · exact hT f fz h h' h0 hle (hw _ (by positivity))
  · exact (hT f fz h' h h0' hle (hw _ (by positivity))).symm

end Internal.StripFlipLinks

open Internal.StripFlipLinks in
/-- If four propositions hold, the strip moments at `z = 0` of the mode of `flipLabel ξ` are those
of the mode of `ξ` up to the sign `±frameSign a`. That is, `PlaneDataFlipHolds`,
`StripMomentTraceHolds`, `TraceHeightHolds` and `ModeHeightDerivHolds` imply `StripDataFlipHolds`;
the statement also takes `HessianEnergyIdentityHolds` and `VelocitySixthIntegralHolds`, which the
proof does not use. The conclusion is for a perturbation whose symmetries contain the flip with time
shift zero, `0 < lo < hi`, `h, h' > 0` and continuous `wt`, `t`: the `heightStripMoment` of height
`h` of `planeVel` with `planeVelHeight` for `flipLabel ξ` is `frameSign a` times that of height `h'`
for `ξ`, and the one of `planeVelHeight` with `planeVelHeight2` is `-frameSign a` times that for
`ξ`. -/
theorem stripDataFlip (hP : PlaneDataFlipHolds) (hS : StripMomentTraceHolds) (hT : TraceHeightHolds)
    (hD : ModeHeightDerivHolds) (_hE : HessianEnergyIdentityHolds) (_hV : VelocitySixthIntegralHolds) :
    StripDataFlipHolds := by
  intro Γ P v G H g hp hflip ξ a lo hi h h' wt t hlo hlohi hh hh' hwt ht
  obtain ⟨iF, iFz, iFzz⟩ := plane_rect_integrable hp (flipLabel ξ) a (b₁ := hi) (c₁ := 0) (d₁ := h) hlo
  obtain ⟨jF, jFz, jFzz⟩ := plane_rect_integrable hp ξ a (b₁ := hi) (c₁ := 0) (d₁ := h') hlo
  have hPD := (hP Γ P v G H g hp hflip ξ a).and (hD Γ P v G H g hp ξ a)
  rw [ae_restrict_iff' measurableSet_Ioi] at hPD
  have key : ∀ᵐ r, r ∈ uIoc lo hi →
      upperTrace (planeVel (flipLabel ξ) v a r) (planeVelHeight (flipLabel ξ) G a r) h
          = (frameSign a : ℂ) * upperTrace (planeVel ξ v a r) (planeVelHeight ξ G a r) h' ∧
        upperTrace (planeVelHeight (flipLabel ξ) G a r) (planeVelHeight2 (flipLabel ξ) H a r) h
          = -((frameSign a : ℂ) * upperTrace (planeVelHeight ξ G a r) (planeVelHeight2 ξ H a r) h') := by
    filter_upwards [hPD] with r hr hmem
    rw [uIoc_of_le hlohi.le] at hmem
    obtain ⟨h1, h2⟩ := hr (hlo.trans hmem.1)
    obtain ⟨e1, e2⟩ := h1 h hh
    rw [trace_eq_at_heights hT (fun k hk => (h2 k hk).1) hh hh'] at e1
    rw [trace_eq_at_heights hT (fun k hk => (h2 k hk).2.1) hh hh'] at e2
    exact ⟨e1, e2⟩
  refine ⟨?_, ?_⟩
  · rw [hS h lo hi wt t _ _ hh hlohi iF iFz hwt ht, hS h' lo hi wt t _ _ hh' hlohi jF jFz hwt ht,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [key] with r hr hmem
    have e := (hr hmem).1
    show ((wt r * t r : ℝ) : ℂ) * upperTrace (planeVel (flipLabel ξ) v a r) (planeVelHeight (flipLabel ξ) G a r) h =
      (frameSign a : ℂ) * (((wt r * t r : ℝ) : ℂ) * upperTrace (planeVel ξ v a r) (planeVelHeight ξ G a r) h')
    rw [e]
    ring
  · rw [hS h lo hi wt t _ _ hh hlohi iFz iFzz hwt ht, hS h' lo hi wt t _ _ hh' hlohi jFz jFzz hwt ht,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [key] with r hr hmem
    have e := (hr hmem).2
    show ((wt r * t r : ℝ) : ℂ) *
        upperTrace (planeVelHeight (flipLabel ξ) G a r) (planeVelHeight2 (flipLabel ξ) H a r) h =
      -((frameSign a : ℂ) * (((wt r * t r : ℝ) : ℂ) *
        upperTrace (planeVelHeight ξ G a r) (planeVelHeight2 ξ H a r) h'))
    rw [e]
    ring

end Breakdown.CertCell.Bridge
