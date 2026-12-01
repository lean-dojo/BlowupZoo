/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.SymbolCurve
public import PDE.Analysis.Complex.Definitions

/-!
# The derivatives of the field of an orbit up to the order three are bounded uniformly

The field of an orbit `w` has bounded derivatives: there is `C` with `‖∇ʲ (orbitField w s)(y)‖ ≤ C`
for `j ≤ 3` and all `s`, `y`. `Breakdown.FarField.orbitDerivBoundOfSymbolCurve_holds` proves this
proposition, `OrbitDerivBound`, from `OrbitHomSobolev`, `HomWiener`, `RotateSymbol` and
`PhysFieldDerivBound`. The field is the inverse Fourier transform of the velocity symbol, whose
weighted `L¹` norms are bounded on one period `[0, P]` and periodic in `s`, because the rotation
does not change them. `Breakdown.FarField.smoothFieldOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it for the clause `deriv_bound` of
`Breakdown.FarField.IsSmoothOrbitField`.

## Motivation

A smooth orbit field must have its derivatives up to the order three bounded uniformly in
the self-similar time `s` and in `y`. The field of an orbit is the inverse Fourier transform
of its velocity symbol, so a bound in a weighted `L¹` norm of the symbol suffices, if it is
uniform in `s`. This module proves the uniform bound: the proposition `OrbitDerivBound`. It
serves the regularity of an orbit in the proof that a weak profile gives a profile, on the
way from a cell system to the statement on the torus (question `unforced`).

## The idea

The derivative of order `j` of `physField f` is bounded by a constant times the integral of
`(1 + |ξ|)^j |f(ξ)|` (`PhysFieldDerivBound`). For an orbit, the map `s ↦ velSymbol (w s)` is
continuous with values in each weighted `L¹` space, so its norm is bounded on the compact
interval `[0, P]`. The orbit satisfies `w(s + P) = rotX R (w s)`, and the rotation does not
change the weighted norm of the velocity symbol (`RotateSymbol`). So the norm is periodic in
`s` and the bound holds for all `s`.

## Main results

* **all** `Breakdown.FarField.orbitDerivBoundOfSymbolCurve_holds`: the proposition
  `OrbitDerivBoundOfSymbolCurve`, that is
  `OrbitHomSobolev → HomWiener → RotateSymbol → PhysFieldDerivBound → OrbitDerivBound`. The
  conclusion: for every orbit `w` of the realization there is `C` with
  `‖∇ʲ (orbitField w s)(y)‖ ≤ C` for `j ≤ 3` and all `s`, `y`.
* **all** `Breakdown.FarField.Internal.OrbitDerivBound.exists_bound_weight_orbit`: under the
  first three hypotheses, for an orbit `w` and each `k` there is `B` with
  `‖toWeightL1 k (velSymbol (w s))‖ ≤ B` for all `s`.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.RegularStatements`. The
continuity of the symbol curve in the weighted `L¹` spaces,
`Breakdown.FarField.Internal.SymbolCurve.continuousOn_toWeightL1_vel`, comes from
`NavierStokes.Unforced.CertTorus.SymbolCurve`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`; its conclusion is the clause
`deriv_bound` of `Breakdown.FarField.IsSmoothOrbitField`.

## What stays open

Nothing: the implication is proved as stated. Its four hypotheses are proved in other modules
of the folder.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal.OrbitDerivBound

open Internal.SymbolCurve

/-- If `OrbitHomSobolev`, `HomWiener` and `RotateSymbol` hold, the velocity symbols of an orbit are
bounded in every weighted `L¹` norm. Precisely, for an orbit `w` of the realization and each `k`
there is `B` with `‖toWeightL1 k (velSymbol (w s))‖ ≤ B` for all `s`. -/
theorem exists_bound_weight_orbit (hOH : OrbitHomSobolev) (hW : HomWiener) (hR : RotateSymbol)
    {w : ℝ → X} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}
    (hw : realization.F.IsOrbit (realization.rot R) w P) (k : ℕ) :
    ∃ B : ℝ, ∀ s, ‖toWeightL1 k (velSymbol (w s))‖ ≤ B := by
  have hc : ∀ m, IsHomSobolevCurve m w univ := hOH w P R hw
  have hcont : ContinuousOn (fun s => toWeightL1 k (velSymbol (w s))) univ :=
    continuousOn_toWeightL1_vel hW hc k
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
    (hcont.mono (subset_univ _))
  have hper : Function.Periodic (fun s => ‖toWeightL1 k (velSymbol (w s))‖) P := by
    intro s
    show ‖toWeightL1 k (velSymbol (w (s + P)))‖ = ‖toWeightL1 k (velSymbol (w s))‖
    rw [hw.periodic s, realization_rot_eq]
    exact (hR R (w s)).2.1 k
  refine ⟨B, fun s => ?_⟩
  obtain ⟨t, ht, hts⟩ := hper.exists_mem_Ico₀ hw.pos s
  have hts' : ‖toWeightL1 k (velSymbol (w s))‖ = ‖toWeightL1 k (velSymbol (w t))‖ := hts
  rw [hts']
  exact hB t (Ico_subset_Icc_self ht)

end Internal.OrbitDerivBound

/-- The proposition `OrbitDerivBoundOfSymbolCurve`, that is `OrbitHomSobolev → HomWiener →
RotateSymbol → PhysFieldDerivBound → OrbitDerivBound`. The conclusion: for every orbit `w` of the
realization there is `C` with `‖∇ʲ (orbitField w s)(y)‖ ≤ C` for `j ≤ 3` and all `s`, `y`. -/
theorem orbitDerivBoundOfSymbolCurve_holds : OrbitDerivBoundOfSymbolCurve := by
  intro hOH hW hR hPd w P R hw
  choose C hC using hPd
  choose B hB using fun k => Internal.OrbitDerivBound.exists_bound_weight_orbit hOH hW hR hw k
  refine ⟨∑ i ∈ Finset.range 4, |C i| * |B i|, fun j hj s y => ?_⟩
  have hc : ∀ m, IsHomSobolevCurve m w univ := hOH w P R hw
  have hm : MemLp (velSymbol (w s)) 1 (weightL1Measure j) :=
    Internal.SymbolCurve.memLp_curve hW hc j (mem_univ s)
  have h0 : ‖iteratedFDeriv ℝ j (orbitField w s) y‖ ≤ C j * ‖toWeightL1 j (velSymbol (w s))‖ :=
    hC j _ hm y
  have h1 : C j * ‖toWeightL1 j (velSymbol (w s))‖ ≤ |C j| * |B j| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((hB j s).trans (le_abs_self _)) (abs_nonneg _))
  have h2 : |C j| * |B j| ≤ ∑ i ∈ Finset.range 4, |C i| * |B i| :=
    Finset.single_le_sum (f := fun i => |C i| * |B i|) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  exact h0.trans (h1.trans h2)

end Breakdown.FarField
