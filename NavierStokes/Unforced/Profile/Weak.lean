/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsPhysical

/-!
# A profile in physical variables satisfies the equations against test fields

The profile in physical variables satisfies the weak formulation
`d/dt ∫ u · φ = -∫ ∇u : ∇φ - ∫ (u·∇)u · φ` for every test field `φ` and `t < 1`, which the bridge
from classical to mild solutions takes as its input. This is `PhysicalWeak`, and
`Breakdown.physicalWeak_holds` proves it from `PhysicalPairingDeriv`, `SumSecondPartialsPairing` and
`GradientPairingZero`. `Breakdown.physicalMild_unconditional` in
`NavierStokes.Unforced.Profile.Orbit` passes it to `Breakdown.physicalMild_holds`.

## Motivation

The bridge from classical to mild solutions in a realization takes a weak formulation as its
input: `d/dt ∫ u · φ = -∫ ∇u : ∇φ - ∫ (u·∇)u · φ` for every test field `φ`. The module derives
it for the profile in physical variables from the momentum equation. It serves step 1 of the
chain, from a profile to an orbit (question `unforced`). The chains space, torus, weak and
cell reach the module.

## The idea

The derivative of the pairing is `∫ (Δu - (u·∇)u - ∇p) · φ`. The three terms are integrable
separately, because `u` and `p` are smooth and `φ` has compact support. Integration by parts
turns `∫ Δu · φ` into `-∫ ∇u : ∇φ`, and `∫ ∇p · φ = 0` because `φ` is divergence free. The
pressure disappears from the weak form.

## Main results

* **all** `Breakdown.physicalWeak_holds`: if `PhysicalPairingDeriv`,
  `SumSecondPartialsPairing` and `GradientPairingZero` hold, then for every similarity
  profile, every `s₀`, every `t < 1` and every test field `φ`, the function
  `τ ↦ fieldPairing (physicalField W s₀ τ) φ` has at `t` the derivative
  `-gradientPairing u φ - advectionPairing u φ` with `u = physicalField W s₀ t`
  (`PhysicalWeak`).

The other six declarations are private.

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsPhysical` and
`NavierStokes.Unforced.Profile.StatementsField`. The hypotheses are proved in
`NavierStokes.Unforced.Profile.PairingDeriv` and `NavierStokes.Unforced.Profile.Parts`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorem to `Breakdown.physicalMild_holds`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Profile.Orbit` supplies the hypotheses.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma pressure_slice_contDiff {q : ℝ → Space → ℝ}
    (h : ContDiff ℝ ∞ (fun z : ℝ × Space => q z.1 z.2)) (s : ℝ) : ContDiff ℝ ∞ (q s) :=
  h.comp (ContDiff.prodMk contDiff_const contDiff_id)

private lemma integrable_inner_of_continuous {f φ : Space → Space} (hf : Continuous f)
    (hφ : IsTestField φ) : Integrable (fun x => inner ℝ (f x) (φ x)) := by
  refine (hf.inner hφ.1.continuous).integrable_of_hasCompactSupport ?_
  refine hφ.2.1.mono ?_
  intro x hx
  by_contra h0
  exact hx (by simp [Function.notMem_support.mp h0])

/-- A profile in physical variables satisfies the equations against test fields, for `t < 1`. That
is, `d/dt ∫ u · φ = -∫ ∇u : ∇φ - ∫ (u·∇)u · φ` for every test field `φ`, if `PhysicalPairingDeriv`,
`SumSecondPartialsPairing` and `GradientPairingZero` hold. The proof starts from the derivative
`∫ (Δu - (u·∇)u - ∇p) · φ` of the pairing, splits it into three integrals, turns `∫ Δu · φ` into
`-∫ ∇u : ∇φ` with `SumSecondPartialsPairing`, and drops `∫ ∇p · φ`, which is zero by
`GradientPairingZero`. -/
theorem physicalWeak_holds (hpd : PhysicalPairingDeriv) (hssp : SumSecondPartialsPairing)
    (hzero : GradientPairingZero) : PhysicalWeak := by
  intro W q C h s₀ t ht φ hφ
  refine (hpd W q C h s₀ t ht φ hφ).congr_deriv ?_
  have hv : ContDiff ℝ ∞ (physicalField W s₀ t) := by
    unfold physicalField dilateField
    exact ((contDiff_slice h.smooth _).comp (contDiff_id.const_smul _)).const_smul _
  have hp : ContDiff ℝ ∞ (physicalPressure q s₀ t) := by
    unfold physicalPressure
    exact contDiff_const.mul
      ((pressure_slice_contDiff h.smooth_pressure _).comp (contDiff_id.const_smul _))
  have i1 := integrable_inner_of_continuous (continuous_sumSecondPartialsAt hv) hφ
  have i2 := integrable_inner_of_continuous (continuous_advectionAt hv) hφ
  have i3 := integrable_inner_of_continuous (continuous_gradientAt hp) hφ
  have e : (fun x => inner ℝ (sumSecondPartialsAt (physicalField W s₀ t) x
        - advectionAt (physicalField W s₀ t) x
        - gradientAt (physicalPressure q s₀ t) x) (φ x))
      = fun x => inner ℝ (sumSecondPartialsAt (physicalField W s₀ t) x) (φ x)
        - inner ℝ (advectionAt (physicalField W s₀ t) x) (φ x)
        - inner ℝ (gradientAt (physicalPressure q s₀ t) x) (φ x) := by
    funext x
    simp only [inner_sub_left]
  have hs := integral_sub (i1.sub i2) i3
  have hs2 := integral_sub i1 i2
  simp only [Pi.sub_apply] at hs hs2
  rw [e, hs, hs2, hssp _ φ hv hφ, hzero _ φ hp hφ]
  unfold advectionPairing
  ring

end Breakdown
