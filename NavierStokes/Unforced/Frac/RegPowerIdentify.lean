/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxCont
public import NavierStokes.Unforced.Uniqueness.RegEmbed
public import NavierStokes.Unforced.FreqTr.Realization
import PDE.Analysis.Complex.Definitions

/-!
# The field of a solution on the Fourier side is a mild solution in `Freq.X`

## Motivation

The regularity theory builds a solution `F` of the Duhamel formula for symbols. The transfer
theorem gives a mild solution in `Freq.X`. To compare them by uniqueness, the first must
itself be a mild solution in `X`. This module proves that. It is the identification step in
the regularity of mild solutions on `ℝ³`, in the analogue with fractional dissipation
(question `unforced`).

## The idea

The symbol of `embedX (physField f)` is `2π|ξ| f(ξ)` almost everywhere. The heat flow of `X`
multiplies symbols by the heat factor, and the integral of the bilinear term has the symbol
`∫₀ᵗ φ_{t-s}(ξ) N(F(s))(ξ) ds` with `φ_τ = 2π|ξ|` times the heat symbol. So the right side of
the Duhamel formula in `X` has the symbol `2π|ξ|` times the right side of the Duhamel formula
of `F`, which is `2π|ξ| F(t, ξ)`. Two elements of `X` with the same symbol almost everywhere
are equal. Continuity of the curve in `X` follows from continuity in the Sobolev classes.

## Main results

* **all** `Breakdown.SmoothFlow.powerIdentify_of`: for `1 < α < 3/2`,
  `PowerBilinIntegralStatement α` and `PowerHeatXStatement α` imply
  `PowerIdentifyStatement α`: for `T > 0` and a solenoidal curve `F` in all Sobolev classes on
  `[0, T]` with the Duhamel formula, `t ↦ embedX (physField (F t))` satisfies `IsFracMildX α`
  on `[0, T]`.

The private declaration factors `2π|ξ|` out of the integral of the multiplier.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg` and
`Breakdown.Freq.IsFracMildX` in `NavierStokes.Unforced.Frac.StRealize`. The module uses
`NavierStokes.Unforced.Uniqueness.RegEmbed` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxCont`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports` (`Breakdown.FracInternal.SpaceAssembly.identify`),
as a hypothesis of `Breakdown.fracMildRegular_of`.

## What stays open

The two propositions are hypotheses here; `Breakdown.SmoothFlow.powerBilinIntegral_of` and
`Breakdown.SmoothFlow.powerHeatX` prove them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

theorem powerIdentify_of (α : ℝ) (_hα : 1 < α) (_hα2 : α < 3 / 2)
    (h1 : PowerBilinIntegralStatement α) (h2 : PowerHeatXStatement α) :
    PowerIdentifyStatement α := by
  intro T hT F hF hd hs
  have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) volume := fun t ht => ((hF 0).1 t ht).1
  have hfin : ∀ t ∈ Icc 0 T, ∀ m, hsNormSq m (F t) < ⊤ := fun t ht m => ((hF m).1 t ht).2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨continuousOn_embedX_physField Breakdown.Freq.fieldOpRealized hF hs, fun t ht =>
    ⟨(h1 T hT F hF hd hs t ht).1, ?_⟩⟩
  simp only [sub_zero]
  apply Subtype.ext
  apply Lp.ext
  have e0 := coe_embedX_physField Breakdown.Freq.fieldOpRealized (hm 0 h0) (hs 0 h0) (hfin 0 h0)
  have et := coe_embedX_physField Breakdown.Freq.fieldOpRealized (hm t ht) (hs t ht) (hfin t ht)
  have eh := h2 t (embedX (physField (F 0)))
  have ei := (h1 T hT F hF hd hs t ht).2
  have ea := Lp.coeFn_add ((fracHeatX α t (embedX (physField (F 0))) : X) : L2C)
    (((∫ s in (0 : ℝ)..t,
        fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) : X) : L2C)
  filter_upwards [e0, et, eh, ei, ea] with ξ h0' ht' hh' hi' ha'
  have ha2 : (((fracHeatX α t (embedX (physField (F 0))) +
      ∫ s in (0 : ℝ)..t,
        fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))) : X) :
          L2C) : Space → Coef) ξ =
      (((fracHeatX α t (embedX (physField (F 0)))) : X) : Space → Coef) ξ +
      (((∫ s in (0 : ℝ)..t,
        fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) :
        X) : Space → Coef) ξ := ha'
  refine ht'.trans (ha2.trans ?_).symm
  rw [hh', hi', h0', integral_phi_smul_eq, smul_smul]
  have hheat : fracHeatFactor α t ξ = powerHeatSymbol α (t - 0) ξ := by
    simp only [fracHeatFactor, powerHeatSymbol, sub_zero, max_eq_left ht.1]
  rw [hheat, mul_comm, ← smul_smul, ← smul_add, ← hd t ht ξ]

end Breakdown.SmoothFlow
