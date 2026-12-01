/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusApprox
public import NavierStokes.Unforced.Torus.ApproxField
public import NavierStokes.Unforced.Torus.Cutoff

/-!
# The cut-off self-similar field of a rotating profile is smooth, divergence free and localized

## Motivation

The approximate solution on the torus is the self-similar solution of the profile, cut off
near the centre of the periodicity cell. Is the cut-off field smooth and divergence free,
and where does it agree with the self-similar solution? This module answers that for a
rotating fractional profile. It serves the analogue with fractional dissipation of the
construction of the approximate solution (question `unforced`).

## The idea

The cut-off field is `χ u + ∇χ × A`, where `u` is the self-similar solution, `χ` is the bump
function `centralCut` and `A` is a vector potential of `u`; so it is the curl of `χ A` and
is divergence free. Where `χ = 1` the gradient of `χ` vanishes and the field is `u`; where
`χ = 0` near a point, the field is zero. Smoothness in `(t, x)` on `t < T` follows from the
smoothness of `u` with the time clamp of the folder `Torus`. The pressure is `χ` times a
smooth function. All of this is the classical argument applied to the fractional
self-similar solution; no property of `(-Δ)^α` is used.

## Main results

* **all** `Breakdown.Periodic.fracApproxFieldProperties_of`: for every `α`, if
  `FracSelfSimilarSolves α` and `HomotopyCurl` hold, then `FracApproxFieldProperties α`
  holds: for a rotating profile with viscosity one and `T > 0` the cut-off field and
  pressure are smooth on `t < T`; for `t < T` the field is divergence free, field and
  pressure vanish at distance at least `1/8` from the centre, and the field equals the
  self-similar solution at distance at most `1/16`.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusApprox`. The proof uses the lemmas on
the bump, the time clamp and the cut-off family of `NavierStokes.Unforced.Torus.ApproxField`
and `Breakdown.Periodic.cutoffDivergenceFree` of `NavierStokes.Unforced.Torus.Cutoff`.
`NavierStokes.Unforced.Frac.TorusBlowupExports` uses the theorem; its conclusion is a
hypothesis of most modules `Frac.TorusApprox*`.

## What stays open

Nothing inside the module. The hypothesis `FracSelfSimilarSolves α` is proved in
`NavierStokes.Unforced.Frac.TorusSelfSimilar`; that a rotating profile exists is the
hypothesis of the chain.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

open ApproxField.Internal

theorem fracApproxFieldProperties_of (α : ℝ) (hS : FracSelfSimilarSolves α) (hH : HomotopyCurl) :
    FracApproxFieldProperties α := by
  intro a U P hR T hT
  obtain ⟨hSW, hSq, hSdiv⟩ := hS a U P hR T hT
  have hD : CutoffDivergenceFree := cutoffDivergenceFree hH
  have hslice : ∀ t < T, ContDiff ℝ ∞ (fracSelfSimilar α a U T t) := fun t ht =>
    hSW.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  refine ⟨?_, ?_, fun t ht x => ⟨?_, fun hx => ⟨?_, ?_⟩, fun hx => ?_⟩⟩
  · refine contDiffOn_of_clamped T (fracApproxField α a U T) fun ψ hψ hψT => ?_
    have hg : ContDiff ℝ ∞ (fun z : ℝ × Space => fracSelfSimilar α a U T (ψ z.1) z.2) :=
      hSW.comp_contDiff ((hψ.comp contDiff_fst).prodMk contDiff_snd)
        (fun z => ⟨hψT z.1, mem_univ _⟩)
    exact contDiff_cutoffField_family (fun z => fracSelfSimilar α a U T (ψ z.1) z.2) hg
  · have hP : ContDiffOn ℝ ∞
        (fun z : ℝ × Space => fracSelfSimilarPressure α a P T z.1 pressureAnchor)
        (Iio T ×ˢ univ) :=
      hSq.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
        (fun z hz => ⟨hz.1, mem_univ _⟩)
    exact ((centralCut_contDiff.comp contDiff_snd).contDiffOn).mul (hSq.sub hP)
  · exact (hD centralCut center (fracSelfSimilar α a U T t) centralCut_contDiff (hslice t ht)
      (fun y => (hSdiv t ht y).1)).2 x
  · show centralCut x • fracSelfSimilar α a U T t x +
        cross (gradientAt centralCut x) (homotopyPotential center (fracSelfSimilar α a U T t) x) = 0
    rw [gradient_eq_zero_of_fderiv (fderiv_centralCut_outer hx), cross_zero_left,
      centralCut_outer hx]
    simp
  · show centralCut x * _ = 0
    rw [centralCut_outer hx]
    simp
  · show centralCut x • fracSelfSimilar α a U T t x +
        cross (gradientAt centralCut x) (homotopyPotential center (fracSelfSimilar α a U T t) x) = _
    rw [gradient_eq_zero_of_fderiv (fderiv_centralCut_inner hx), cross_zero_left,
      centralCut_inner hx]
    simp

end Breakdown.Periodic
