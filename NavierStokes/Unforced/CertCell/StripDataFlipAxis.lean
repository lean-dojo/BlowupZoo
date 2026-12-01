/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.BridgeTraceStatements
public import PDE.Analysis.MeasureTheory.Integrability

/-!
# Strip moments on the plane `z = 0` under the flip, for strips that may touch the axis

On the plane `z = 0`, the face data of a mode and of the mode with the flipped harmonic agree up to
a sign for a flip-invariant perturbation. `Breakdown.CertCell.SideTrace.stripDataFlipAxis` proves
this for strip moments over `[lo, hi] × [0, h]` with `lo ≥ 0`, so also for cells on the axis, from
seven propositions on modes and traces. The sign is `frameSign a` for the velocity component `a` and
`-frameSign a` for its `z` derivative, the latter for tests admissible at the axis.
`NavierStokes.Unforced.CertCell.CellLayerClosed` supplies the seven propositions.

## Motivation

The cell layer works on the part `z > 0` of the meridian plane. On the faces of the cells that
lie on the plane `z = 0`, the data of the mode with the flipped harmonic and the data of the
mode itself must agree up to a sign, because the perturbation is invariant under the flip.
The cell calculus records face data as strip moments. This module proves the relation for
strip moments over `[lo, hi] × [0, h]` with `lo ≥ 0`, so also for cells on the axis. It serves
the matching of the rows and of the keys of the plane in the cell layer (question `unforced`).

## The idea

Let `dF` be the weak derivative in `z` of a function `F(r, z)`. The height strip moment
`heightStripMoment 0 h lo hi wt F dF t` is an integral over the strip `[lo, hi] × [0, h]` of
`F` and `dF` against `wt(r) t(r)`; for a smooth `F` it equals `∫ wt(r) t(r) F(r, 0) dr`, the
moment of the trace on `z = 0`. By Fubini's theorem it is the integral in `r` of `wt t` times
the one-dimensional trace `sideTrace` of the slice at `r` (`HeightStripTraceHolds`). The trace
`sideTrace f fd 0 h` is `upperTrace f fd h`, and it does not depend on `h` when `fd` is the
weak derivative of `f` (`SideTraceMatchHolds`). For almost every `r`, `PlaneDataFlipHolds`
gives the relations between the traces of the mode of `flipLabel ξ` and of the mode of `ξ`:
the factor `frameSign a` for the component `a` of the velocity, and `-frameSign a` for its
derivative in `z`. Integrating in `r` gives the two identities. For the second derivative of
a mode, integrability up to the axis is available only with the weight `r`. So the second
identity asks, when `lo = 0`, that `wt(r) t(r) = r t₀(r)` with `t₀` continuous
(`IsAxisAdmissibleTest`).

## Main results

* **all** `Breakdown.CertCell.SideTrace.stripDataFlipAxis`: from `PlaneDataFlipHolds`,
  `HeightStripTraceHolds`, `SideTraceMatchHolds`, `ModeHeightDerivHolds`,
  `ModeAxisIntegrableHolds`, `ModeAxisPlainIntegrableHolds` and `ModePlaneDerivsHolds`, the
  proposition `StripDataFlipAxisHolds`. It says: for every perturbation `(v, G, H, g)` whose
  set of symmetries contains the flip with time shift zero, every harmonic `ξ`, component `a`,
  `0 ≤ lo < hi`, heights `h, h' > 0` and continuous `wt`, `t`, the strip moment of height `h`
  of the velocity mode of `flipLabel ξ` with its `z` derivative equals `frameSign a` times the
  strip moment of height `h'` for `ξ`; and, if `wt t` is admissible at the axis, the strip
  moment of the `z` derivative with the second `z` derivative for `flipLabel ξ` equals
  `-frameSign a` times the one for `ξ`.
* **general lemma** `Breakdown.CertCell.SideTrace.Internal.StripFlipAxis.side_eq_at_heights`: from
  `SideTraceMatchHolds`, `sideTrace f fd 0 h = sideTrace f fd 0 h'` for `h, h' > 0` when `fd` is
  the weak derivative of `f` on every interval `(-k, k)`.

and 3 further lemmas on the integrability of a function times `wt(r) t(r)` on a strip.

## Relations

`Breakdown.CertCell.SideTrace.StripDataFlipAxisHolds`, `Breakdown.CertCell.SideTrace.sideTrace`
and five of the hypotheses are defined in
`NavierStokes.Unforced.CertCell.BridgeTraceStatements`;
`Breakdown.CertCell.Bridge.PlaneDataFlipHolds` and
`Breakdown.CertCell.Bridge.ModeHeightDerivHolds` in
`NavierStokes.Unforced.CertCell.BridgeStatements`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` applies the theorem to proofs of the seven
hypotheses and obtains `Breakdown.CertCell.planeFlipStrip_closed`, a proof of
`Breakdown.CertCell.PlaneFlipFacts.StripDataFlipAxisHolds`, a second proposition with the same
statement. The modules `NavierStokes.Unforced.CertCell.GaugePlaneOdd`,
`NavierStokes.Unforced.CertCell.GaugePlanePairKeys` and
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlipMain` take that proposition as a hypothesis.
The version for strips away from the axis is `Breakdown.CertCell.Bridge.stripDataFlip`.

The module uses the shared lemma `Breakdown.CertCell.SideTrace.side_upper` of
`NavierStokes.Unforced.CertCell.BridgeTraceStatements`.

## What stays open

The theorem is an implication from seven propositions on modes and traces; this module proves
none of them. Other modules of the folder prove them, and
`NavierStokes.Unforced.CertCell.CellLayerClosed` supplies the proofs. The flip symmetry of the
perturbation is a hypothesis of the statement.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.SideTrace

open CellCert.CellFormula Bridge

namespace Internal.StripFlipAxis

/-- If `SideTraceMatchHolds` holds and `fd` is the weak derivative of `f` on every `(-k, k)`, then
`sideTrace f fd 0 h = sideTrace f fd 0 h'` for `h, h' > 0`. `SideTraceMatchHolds` is the equality
`sideTrace f fd c o = sideTrace f fd c o'` when `fd` is the weak derivative of `f` on an interval
`(a, b)` that contains `c`, `o` and `o'`, with `c ≠ o` and `c ≠ o'`. -/
theorem side_eq_at_heights (hM : SideTraceMatchHolds) {f fd : ℝ → ℂ}
    (hw : ∀ k : ℝ, 0 < k → HasWeakDerivOn f fd (-k) k) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') :
    sideTrace f fd 0 h = sideTrace f fd 0 h' := by
  have hk : 0 < h + h' + 1 := by linarith
  refine hM f fd 0 h h' (-(h + h' + 1)) (h + h' + 1) hh.ne hh'.ne ?_ ?_ (hw _ hk)
  · simp only [lt_min_iff]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · simp only [max_lt_iff]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

end Internal.StripFlipAxis

open Internal.StripFlipAxis in
/-- Seven propositions on modes and traces imply `StripDataFlipAxisHolds`, the flip relation for
strip moments on the plane `z = 0`. The hypotheses are `PlaneDataFlipHolds`,
`HeightStripTraceHolds`, `SideTraceMatchHolds`, `ModeHeightDerivHolds`, `ModeAxisIntegrableHolds`,
`ModeAxisPlainIntegrableHolds` and `ModePlaneDerivsHolds`. The conclusion is for every perturbation
`(v, G, H, g)` whose set of symmetries contains the flip with time shift zero, every harmonic `ξ`,
component `a`, `0 ≤ lo < hi`, heights `h, h' > 0` and continuous `wt`, `t`: the strip moment of
height `h` of the velocity mode of `flipLabel ξ` with its `z` derivative is `frameSign a` times that
of height `h'` for `ξ`, and, if `wt t` is admissible at the axis (`IsAxisAdmissibleTest`), the strip
moment of the `z` derivative with the second `z` derivative for `flipLabel ξ` is `-frameSign a`
times that of height `h'` for `ξ`. -/
theorem stripDataFlipAxis (hP : PlaneDataFlipHolds) (hS : HeightStripTraceHolds)
    (hM : SideTraceMatchHolds) (hD : ModeHeightDerivHolds) (hA : ModeAxisIntegrableHolds)
    (hU : ModeAxisPlainIntegrableHolds) (hL : ModePlaneDerivsHolds) : StripDataFlipAxisHolds := by
  intro Γ P v G H g hp hflip ξ a lo hi h h' wt t hlo hlohi hh hh' hwt ht
  have hi0 : 0 < hi := hlo.trans_lt hlohi
  have hPD := (hP Γ P v G H g hp hflip ξ a).and (hD Γ P v G H g hp ξ a)
  rw [ae_restrict_iff' measurableSet_Ioi] at hPD
  have key : ∀ᵐ r : ℝ, r ∈ Icc lo hi →
      sideTrace (planeVel (flipLabel ξ) v a r) (planeVelHeight (flipLabel ξ) G a r) 0 h
          = (frameSign a : ℂ) * sideTrace (planeVel ξ v a r) (planeVelHeight ξ G a r) 0 h' ∧
        sideTrace (planeVelHeight (flipLabel ξ) G a r) (planeVelHeight2 (flipLabel ξ) H a r) 0 h
          = -((frameSign a : ℂ) * sideTrace (planeVelHeight ξ G a r) (planeVelHeight2 ξ H a r) 0 h') := by
    filter_upwards [hPD, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with r hr hr0 hmem
    have hrpos : 0 < r := lt_of_le_of_ne (hlo.trans hmem.1) (Ne.symm hr0)
    obtain ⟨h1, h2⟩ := hr hrpos
    obtain ⟨e1, e2⟩ := h1 h hh
    rw [← side_eq_at_heights hM (fun k hk => (h2 k hk).1) hh hh',
      ← side_eq_at_heights hM (fun k hk => (h2 k hk).2.1) hh hh',
      side_upper (planeVel (flipLabel ξ) v a r) _ hh,
      side_upper (planeVel ξ v a r) _ hh,
      side_upper (planeVelHeight (flipLabel ξ) G a r) _ hh,
      side_upper (planeVelHeight ξ G a r) _ hh]
    exact ⟨e1, e2⟩
  have sub : ∀ k : ℝ, Icc lo hi ×ˢ Icc (0 : ℝ) k ⊆ Icc 0 hi ×ˢ Icc 0 k := fun k =>
    prod_mono (Icc_subset_Icc_left hlo) subset_rfl
  refine ⟨?_, fun hadm => ?_⟩
  · obtain ⟨uF, uFz⟩ := hU Γ P v G H g hp (flipLabel ξ) a 2 hi 0 h hi0 hh
    obtain ⟨wF, wFz⟩ := hU Γ P v G H g hp ξ a 2 hi 0 h' hi0 hh'
    rw [hS 0 h lo hi wt _ _ t hh.ne hlohi hwt ht (integrableOn_continuous_fst_mul_Icc_min_max hwt ht hh (uF.mono_set (sub h)))
        (integrableOn_continuous_fst_mul_Icc_min_max hwt ht hh (uFz.mono_set (sub h))),
      hS 0 h' lo hi wt _ _ t hh'.ne hlohi hwt ht (integrableOn_continuous_fst_mul_Icc_min_max hwt ht hh' (wF.mono_set (sub h')))
        (integrableOn_continuous_fst_mul_Icc_min_max hwt ht hh' (wFz.mono_set (sub h'))), ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [key] with r hr hmem
    have e := (hr hmem).1
    show ((wt r * t r : ℝ) : ℂ) * sideTrace (planeVel (flipLabel ξ) v a r) (planeVelHeight (flipLabel ξ) G a r) 0 h
      = (frameSign a : ℂ) * (((wt r * t r : ℝ) : ℂ) * sideTrace (planeVel ξ v a r) (planeVelHeight ξ G a r) 0 h')
    rw [e]
    ring
  · have hint : ∀ (η : ℤ × ℤ) (k : ℝ), 0 < k →
        IntegrableOn (fun p => ((wt p.1 * t p.1 : ℝ) : ℂ) * planeGrad η G a 2 p)
            (Icc lo hi ×ˢ Icc (min 0 k) (max 0 k)) ∧
          IntegrableOn (fun p => ((wt p.1 * t p.1 : ℝ) : ℂ) * planeSlope η H a 2 2 p)
            (Icc lo hi ×ˢ Icc (min 0 k) (max 0 k)) := by
      intro η k hk
      unfold IsAxisAdmissibleTest at hadm
      rcases hadm with hlo0 | ⟨rfl, t₀, ht₀c, ht₀⟩
      · obtain ⟨-, hL2⟩ := hL Γ P v G H g hp η a lo hi 0 k hlo0 hlohi hk
        exact ⟨integrableOn_continuous_fst_mul_Icc_min_max hwt ht hk (hL2 2 2).1, integrableOn_continuous_fst_mul_Icc_min_max hwt ht hk (hL2 2 2).2⟩
      · obtain ⟨-, i1, i2⟩ := hA Γ P v G H g hp η a 2 2 hi 0 k hi0 hk
        exact ⟨integrableOn_mul_of_eq_fst_mul_continuous hk ht₀c (fun r => ht₀ r) i1,
          integrableOn_mul_of_eq_fst_mul_continuous hk ht₀c (fun r => ht₀ r) i2⟩
    obtain ⟨iF, iFz⟩ := hint (flipLabel ξ) h hh
    obtain ⟨jF, jFz⟩ := hint ξ h' hh'
    rw [hS 0 h lo hi wt _ _ t hh.ne hlohi hwt ht iF iFz, hS 0 h' lo hi wt _ _ t hh'.ne hlohi hwt ht jF jFz,
      ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [key] with r hr hmem
    have e := (hr hmem).2
    show ((wt r * t r : ℝ) : ℂ)
        * sideTrace (planeVelHeight (flipLabel ξ) G a r) (planeVelHeight2 (flipLabel ξ) H a r) 0 h
      = -((frameSign a : ℂ) * (((wt r * t r : ℝ) : ℂ)
        * sideTrace (planeVelHeight ξ G a r) (planeVelHeight2 ξ H a r) 0 h'))
    rw [e]
    ring

end Breakdown.CertCell.SideTrace
