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
# A profile in physical variables is Lipschitz in time, with decay in space

A profile `W(s, y)` gives the field `u(t, x) = (1 - t)^(-1/2) W(s₀ - log(1 - t), x/√(1 - t))` in
physical variables, and `u` is Lipschitz in time with decay in space. The main result is
`Breakdown.physicalDifference_holds`: if `PhysicalTimeDeriv` and `SimilarityDerivBound` hold, then
for `T < 1` there is `K` with `‖u(t, x) - u(t', x)‖ ≤ K |t - t'| / (1 + ‖x‖)³` on `[0, T]`
(`PhysicalDifference`). `Breakdown.physicalMild_unconditional` in
`NavierStokes.Unforced.Profile.Orbit` passes it to `Breakdown.physicalL2_holds`.

## Motivation

A profile `W(s, y)` gives the field `u(t, x) = (1 - t)^(-1/2) W(s₀ - log(1 - t), x/√(1 - t))`
for `t < 1`. To show that `u` is a mild solution, the abstract bridge from weak to mild
solutions asks that `u(t) - u(t')` is square integrable and small in `L²` when `t` is close to
`t'`. The module proves the pointwise bound behind this. It serves step 1 of the chain, from
a profile to an orbit (question `unforced`). The chains space, torus, weak and cell reach the
module.

## The idea

The time derivative of `u` at `(t, x)` is `λ³ (∂ₛW + ½ W + ½ (y·∇)W)` at `y = λx`, with
`λ = (1 - t)^(-1/2)`. The bracket is bounded by `K/(1 + |y|)³` for a profile. On `[0, T]` with
`T < 1` the factor `λ` lies between `1` and `(1 - T)^(-1/2)`, and `1 + |λx| ≥ 1 + |x|`. So
`|∂ₜu(t, x)| ≤ K'/(1 + |x|)³`, and the mean value inequality on the interval gives the claim.

## Main results

* **all** `Breakdown.physicalDifference_holds`: if `PhysicalTimeDeriv` and
  `SimilarityDerivBound` hold, then for every similarity profile, every `s₀` and every
  `T < 1` there is `K` with `‖u(t, x) - u(t', x)‖ ≤ K |t - t'| / (1 + ‖x‖)³` for all `t`, `t'`
  in `[0, T]` and all `x`, where `u = physicalField W s₀` (`PhysicalDifference`).

The other declaration is private.

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsPhysical` and
`NavierStokes.Unforced.Profile.StatementsSlice`. The hypotheses are proved in
`NavierStokes.Unforced.Profile.TimeDeriv` and `NavierStokes.Unforced.Profile.Slice`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorem to `Breakdown.physicalL2_holds`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Profile.Orbit` supplies the hypotheses. The
bound is for a given similarity profile; that one exists is the hypothesis of the headline
theorems.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private theorem physicalScale_bounds {τ T : ℝ} (hT : T < 1) (h0 : 0 ≤ τ) (hτ : τ ≤ T) :
    1 ≤ physicalScale τ ∧ physicalScale τ ≤ physicalScale T := by
  have h1 : 0 < 1 - T := by linarith
  have h2 : 1 - T ≤ 1 - τ := by linarith
  have h3 : 0 < 1 - τ := by linarith
  refine ⟨?_, ?_⟩
  · unfold physicalScale
    rw [Real.one_le_sqrt]
    exact (one_le_inv₀ h3).2 (by linarith)
  · unfold physicalScale
    exact Real.sqrt_le_sqrt (inv_anti₀ h1 h2)

/-- A profile in physical variables is Lipschitz in time, with the decay `(1 + ‖x‖)⁻³` in space. If
`PhysicalTimeDeriv` and `SimilarityDerivBound` hold, then for every similarity profile, `s₀` and
`T < 1` there is `K` with `‖u(t, x) - u(t', x)‖ ≤ K |t - t'| / (1 + ‖x‖)³` for `t`, `t'` in
`[0, T]`, where `u = physicalField W s₀`. The proof bounds the time derivative of `u` on `[0, T]` by
`physicalScale T ^ 3 * max K₀ 0 / (1 + ‖x‖)³`, with `K₀` the constant of `SimilarityDerivBound`, and
applies the mean value inequality. -/
theorem physicalDifference_holds (htime : PhysicalTimeDeriv) (hbound : SimilarityDerivBound) :
    PhysicalDifference := by
  intro W q C hW s₀ T hT
  obtain ⟨K₀, hK₀⟩ := hbound W q C hW
  refine ⟨physicalScale T ^ 3 * max K₀ 0, ?_⟩
  intro t ht t' ht' x
  have hx0 : 0 < 1 + ‖x‖ := by positivity
  have key : ‖physicalField W s₀ t x - physicalField W s₀ t' x‖ ≤
      physicalScale T ^ 3 * max K₀ 0 / (1 + ‖x‖) ^ 3 * ‖t - t'‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => physicalField W s₀ τ x) (s := Icc 0 T)
      (fun τ hτ => (htime W hW.smooth s₀ τ (lt_of_le_of_lt hτ.2 hT) x).hasDerivWithinAt)
      ?_ (convex_Icc 0 T) ht' ht
    intro τ hτ
    obtain ⟨hs1, hs2⟩ := physicalScale_bounds hT hτ.1 hτ.2
    have hs0 : 0 ≤ physicalScale τ := by linarith
    have hy : 1 + ‖x‖ ≤ 1 + ‖physicalScale τ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [norm_nonneg x]
    have hD := hK₀ (physicalTime s₀ τ) (physicalScale τ • x)
    have h1 : K₀ / (1 + ‖physicalScale τ • x‖) ^ 3 ≤ max K₀ 0 / (1 + ‖x‖) ^ 3 := by
      calc K₀ / (1 + ‖physicalScale τ • x‖) ^ 3
          ≤ max K₀ 0 / (1 + ‖physicalScale τ • x‖) ^ 3 := by
            gcongr
            exact le_max_left _ _
        _ ≤ max K₀ 0 / (1 + ‖x‖) ^ 3 :=
            div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
              (pow_le_pow_left₀ hx0.le hy 3)
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hs0]
    calc physicalScale τ ^ 3 * _
        ≤ physicalScale T ^ 3 * (max K₀ 0 / (1 + ‖x‖) ^ 3) :=
          mul_le_mul (pow_le_pow_left₀ hs0 hs2 3) (hD.trans h1) (norm_nonneg _)
            (pow_nonneg (hs0.trans hs2) 3)
      _ = physicalScale T ^ 3 * max K₀ 0 / (1 + ‖x‖) ^ 3 := by ring
  calc ‖physicalField W s₀ t x - physicalField W s₀ t' x‖
      ≤ physicalScale T ^ 3 * max K₀ 0 / (1 + ‖x‖) ^ 3 * ‖t - t'‖ := key
    _ = physicalScale T ^ 3 * max K₀ 0 * |t - t'| / (1 + ‖x‖) ^ 3 := by
      rw [Real.norm_eq_abs]
      ring

end Breakdown
