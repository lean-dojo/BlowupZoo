/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Frac.StSpaceBlowup
public import NavierStokes.Unforced.Transfer.Exports
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.Uniqueness.RegEmbed
public import NavierStokes.Unforced.Uniqueness.RegBounds
public import NavierStokes.Unforced.Uniqueness.RegInitial
public import NavierStokes.Unforced.Uniqueness.RegGlueAux
public import PDE.Analysis.Complex.Definitions

/-!
# A mild solution of the fractional equations from a test field is a smooth solution

## Motivation

The transfer theorem gives a mild solution in the abstract space `Freq.X`. The statement on
`ℝ³` is about smooth solutions with a pressure. This module joins the two: a mild solution on
`[0, T]` whose datum is the embedding of a test field is, through `Freq.velocity`, a smooth
solution with bounded energy, velocity and gradient. It is the step "the mild solution is a
smooth solution" of the analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

Let `u` be mild on `[0, T]` with `u 0 = embedX φ`. Any solution `W` on the Fourier side from
the symbol of `φ` on `[0, s]`, `s ≤ T`, has all Sobolev norms finite, and the embedding of its
field is a mild solution in `X` with the same datum. Mild solutions are unique, so that
embedding is `u`. Hence the `Ḣ¹` norm squared of `W(t)` is `‖u t‖²/(4π²)`, bounded on `[0, T]`
because `u` is continuous. The existence statement then gives a solution `W` on `[0, T]`. Its
field and pressure solve the fractional equations with unit viscosity, start at `φ`, and
have bounded energy and bounded velocity and gradient. The velocity of `u t` is the field of
`W(t)` almost everywhere.

## Main results

* **all** `Breakdown.fracMildRegular_of`: `PowerFlowStatement α`, `PowerIdentifyStatement α`
  and `PowerSolutionOnStatement α` imply `FracMildRegularStatement α`: for a framework `F` on
  `Freq.X` with `F.G = fracHeatX α` and `F.K = fracBilinX α`, a test field `φ`, `T > 0` and a
  mild solution `u` on `[0, T]` with `u 0 = embedX φ`, there are `U`, `P` with
  `FracSolutionOn α T U P`, `U 0 = φ`, bounded energy, bounded velocity and gradient on
  `[0, T]`, and `velocity (u t) = U t` almost everywhere for `t` in `[0, T]`. The hypotheses
  `1 < α < 3/2` and `FracBilinBound α` of the theorem are not used in the proof.

The private declaration identifies the embedding of the field of a solution on the Fourier
side with `u`, by uniqueness of mild solutions.

## Relations

`Breakdown.FracMildRegularStatement` is defined in `NavierStokes.Unforced.Frac.StSpaceBlowup`
and the three hypotheses in `NavierStokes.Unforced.Frac.StSpaceReg`. The module uses the
uniqueness of mild solutions of `NavierStokes.Unforced.Transfer.Exports` and lemmas of
`NavierStokes.Unforced.Uniqueness.RegEmbed`, `NavierStokes.Unforced.Uniqueness.RegBounds`,
`NavierStokes.Unforced.Uniqueness.RegInitial` and `NavierStokes.Unforced.Uniqueness.RegGlueAux`.
The theorem is used in `NavierStokes.Unforced.Frac.SpaceExports`
(`Breakdown.FracInternal.SpaceAssembly.mildRegular`).

## What stays open

The three propositions are hypotheses here; the modules `RegPower*` prove them and the export
module supplies them for `1 < α < 3/2`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown

open Breakdown.Freq Breakdown.SmoothFlow

private theorem embedX_physField_eq_of_powerFlow {α : ℝ} (h1 : SmoothFlow.PowerFlowStatement α)
    (h2 : SmoothFlow.PowerIdentifyStatement α) (F : ScaledMildFramework Freq.X (dilExponent α))
    (hG : F.G = Freq.fracHeatX α) (hK : F.K = Freq.fracBilinX α) {φ : Space → Space}
    (hφ : IsTestField φ) {u : ℝ → Freq.X} {T : ℝ} (hu : F.IsMildOnIcc u 0 T)
    (hu0 : u 0 = Freq.embedX φ) {s : ℝ} (hs : s ∈ Icc 0 T) {W : ℝ → Space → Coef}
    (hW : SmoothFlow.IsPowerSymbolFlow α 3 W (symbolOf φ) s) :
    ∀ t ∈ Icc 0 s, embedX (physField (W t)) = u t := by
  have hall := h1.1 W (symbolOf φ) s hW (fun m => hsNormSq_symbolOf_lt_top hφ m)
  have hv0 : embedX (physField (W 0)) = u 0 := by
    rw [hW.2.2.2, physField_symbolOf hφ, hu0]
  rcases eq_or_lt_of_le hs.1 with h | h
  · intro t ht
    have ht0 : t = 0 := le_antisymm (h ▸ ht.2) ht.1
    rw [ht0]
    exact hv0
  · have hmild : IsFracMildX α (fun t => embedX (physField (W t))) 0 s :=
      h2 s h W hall hW.2.1 hW.2.2.1
    obtain ⟨hc, hm⟩ := hmild
    have hmild' : F.IsMildOnIcc (fun t => embedX (physField (W t))) 0 s := by
      refine ⟨hc, fun t ht => ?_⟩
      simp only [hG, hK]
      exact hm t ht
    have hus : F.IsMildOnIcc u 0 s :=
      ⟨hu.1.mono (Icc_subset_Icc le_rfl hs.2), fun t ht => hu.2 t ⟨ht.1, ht.2.trans hs.2⟩⟩
    have huniq := (mildUnique Freq.X F.toHeatBilinear (fun t => embedX (physField (W t))) u 0 s).2
    exact huniq ((F.isMildOnIcc_iff _ _ _).1 hmild') ((F.isMildOnIcc_iff _ _ _).1 hus) hv0

theorem fracMildRegular_of (α : ℝ) (_hα : 1 < α) (_hα2 : α < 3 / 2)
    (h1 : SmoothFlow.PowerFlowStatement α) (h2 : SmoothFlow.PowerIdentifyStatement α)
    (h3 : SmoothFlow.PowerSolutionOnStatement α) (_hB : Freq.FracBilinBound α) :
    FracMildRegularStatement α := by
  intro F hG hK φ hφ u T hT hu hu0
  have h0 : ∀ m, hsNormSq m (symbolOf φ) < ⊤ := fun m => hsNormSq_symbolOf_lt_top hφ m
  have hid : ∀ s ∈ Icc 0 T, ∀ W, SmoothFlow.IsPowerSymbolFlow α 3 W (symbolOf φ) s →
      ∀ t ∈ Icc 0 s, embedX (physField (W t)) = u t := fun s hs W hW =>
    embedX_physField_eq_of_powerFlow h1 h2 F hG hK hφ hu hu0 hs hW
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  have hH' : ∀ s ∈ Icc 0 T, ∀ W, SmoothFlow.IsPowerSymbolFlow α 3 W (symbolOf φ) s →
      ∀ t ∈ Icc 0 s, homNormSq 1 (W t) ≤ ENNReal.ofReal (C ^ 2 / (4 * π ^ 2)) := by
    intro s hs W hW t ht
    have hall := h1.1 W (symbolOf φ) s hW h0
    have heq := hid s hs W hW t ht
    have hn := norm_embedX_physField_sq Breakdown.Freq.fieldOpRealized ((hall 0).1 t ht).1 (hW.2.2.1 t ht)
      (fun m => ((hall m).1 t ht).2)
    rw [heq] at hn
    have hfin : homNormSq 1 (W t) < ⊤ :=
      (homNormSq_one_le_hsNormSq (W t)).trans_lt ((hall 1).1 t ht).2
    have hpi : 0 < 4 * π ^ 2 := by positivity
    have hr : (homNormSq 1 (W t)).toReal = ‖u t‖ ^ 2 / (4 * π ^ 2) := by
      rw [hn]
      field_simp
    rw [← ENNReal.ofReal_toReal hfin.ne, hr]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hpi.le)
    exact pow_le_pow_left₀ (norm_nonneg _) (hC t ⟨ht.1, ht.2.trans hs.2⟩) 2
  obtain ⟨W, hW⟩ := h1.2 (symbolOf φ) (aestronglyMeasurable_symbolOf hφ)
    (isSolenoidalSymbol_symbolOf hφ) (h0 3) T _ hT hH'
  have hall := h1.1 W (symbolOf φ) T hW h0
  refine ⟨fun t => physField (W t), fun t => physScalar (pressureSymbol (W t)),
    h3 T hT W hall hW.2.1 hW.2.2.1, ?_, energyBoundedOn_physField (hall 3) hW.2.2.1,
    gradientBoundedOn_physField (hall 4), ?_⟩
  · show physField (W 0) = φ
    rw [hW.2.2.2]
    exact physField_symbolOf hφ
  · intro t ht
    rw [← hid T ⟨hT.le, le_rfl⟩ W hW t ht]
    exact (h1Consistency_holds _ (isH1Field_physField ((hall 0).1 t ht).1 (hW.2.2.1 t ht)
      (fun m => ((hall m).1 t ht).2))).2.1

end Breakdown
