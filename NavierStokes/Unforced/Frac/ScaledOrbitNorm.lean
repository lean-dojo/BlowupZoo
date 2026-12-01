/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.ScaledStatements
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Scalar.Powers

/-!
# An orbit is bounded, and its norm is bounded away from zero

## Motivation

The step operators of the linearization are small when the pieces of the orbit are bounded,
and the torus construction needs a lower bound of the orbit. This module proves both bounds
in a `ScaledMildFramework`. It serves the transfer theorem and the torus statement in the
analogue with fractional dissipation (question `unforced`).

## The idea

The norm `‖w s‖` is continuous and periodic, because `w (s + P) = ρ (w s)` with an isometry
`ρ`; so it is bounded. For the lower bound let `c` be the constant of the small data
statement: a datum of norm at most `c` has a mild solution on `[0, 1]` bounded by twice the
norm of the datum. If `‖w s'‖ ≤ c`, the orbit in the time `t`, started at `s'`, is that
solution by uniqueness. Undoing the dilation gives `‖w (s' + σ)‖ ≤ e^{-σκ} · 2 ‖w s'‖` for
`σ ≥ 0`. With `σ = nP` and the periodicity of the norm, `‖w s'‖ ≤ 2 e^{-nPκ} ‖w s'‖`, so
`w s' = 0` for large `n`. Then `w` vanishes at all later times. By the periodicity of the
norm it would vanish at a point where it is not zero, which is impossible. So `‖w s‖ > c`
for all `s`.

## Main results

* **all** `Breakdown.scaledOrbitBound`: `ScaledOrbitBoundStatement`: for `κ > 0`, every orbit
  of a scaled framework satisfies `‖w s‖ ≤ M` for some `M` and all `s`.
* **all** `Breakdown.scaledOrbitNorm_of`: `ScaledOrbitPhysicalStatement`, `UniqueStatement`
  and `SmallDataStatement` imply `ScaledOrbitNormStatement`: for `κ > 0`, a commuting
  isometry and an orbit `w` there is `c > 0` with `c ≤ ‖w s‖` for all `s`.
* **all** `Breakdown.FracInternal.scaledOrbit_norm_periodic`,
  `Breakdown.FracInternal.scaledOrbit_norm_add_nat_mul`: the norm of an orbit has the period
  `P`.
* **all** `Breakdown.FracInternal.scaledOrbit_decay`: if `u` equals the orbit in the time `t`
  started at `s'` on `[0, 1)` and `‖u t‖ ≤ B` on `[0, 1]`, then
  `‖w (s' + σ)‖ ≤ (e^{-σ})^κ B` for `σ ≥ 0`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.ScaledStatements` and
`NavierStokes.Unforced.Transfer.StatementsLocal`. `scaledOrbitBound` is used by
`NavierStokes.Unforced.Frac.ScaledExports` and
`NavierStokes.Unforced.Frac.TorusBlowupExports`; `scaledOrbitNorm_of` is closed in
`NavierStokes.Unforced.Frac.ScaledExports` as `Breakdown.scaledOrbitNorm`.

The module uses the shared lemmas `PDE.Analysis.exists_nat_two_mul_exp_rpow_lt` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

The three statements are hypotheses of the lower bound; the export module supplies them.
The constants `M` and `c` are not explicit.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracInternal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {κ : ℝ}

theorem scaledOrbit_norm_periodic {F : ScaledMildFramework X κ} {ρ : X ≃ₗᵢ[ℝ] X} {w : ℝ → X}
    {P : ℝ} (hw : F.IsOrbit ρ w P) : Function.Periodic (fun s => ‖w s‖) P := by
  intro s
  simp only [hw.periodic s, LinearIsometryEquiv.norm_map]

theorem scaledOrbit_norm_add_nat_mul {F : ScaledMildFramework X κ} {ρ : X ≃ₗᵢ[ℝ] X}
    {w : ℝ → X} {P : ℝ} (hw : F.IsOrbit ρ w P) (s : ℝ) (n : ℕ) : ‖w (s + n * P)‖ = ‖w s‖ :=
  (scaledOrbit_norm_periodic hw).nat_mul n s

theorem scaledOrbit_decay {F : ScaledMildFramework X κ} {w : ℝ → X} {s' : ℝ} {u : ℝ → X}
    (hu : ∀ t ∈ Ico (0 : ℝ) 1, u t = F.selfSimilar w s' t) (B : ℝ)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ B) (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖w (s' + σ)‖ ≤ Real.exp (-σ) ^ κ * B := by
  have he : 0 < Real.exp (-σ) := Real.exp_pos _
  have he1 : Real.exp (-σ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have ht : 1 - Real.exp (-σ) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : 1 - (1 - Real.exp (-σ)) = Real.exp (-σ) := by ring
  have key : F.D (Real.exp (-σ)) (u (1 - Real.exp (-σ))) = w (s' + σ) := by
    rw [hu _ ht, ScaledMildFramework.selfSimilar, h1, Real.log_exp, sub_neg_eq_add,
      ← ContinuousLinearMap.comp_apply, ← F.D_mul _ _ he (inv_pos.mpr he),
      mul_inv_cancel₀ he.ne', F.D_one, ContinuousLinearMap.id_apply]
  rw [← key, F.D_norm _ he]
  exact mul_le_mul_of_nonneg_left (hB _ (Ico_subset_Icc_self ht))
    (Real.rpow_nonneg he.le _)

end FracInternal

open FracInternal

theorem scaledOrbitBound : ScaledOrbitBoundStatement := by
  intro X _ _ _ κ _ F ρ w P hw
  have hb := (scaledOrbit_norm_periodic hw).isBounded_of_continuous hw.pos.ne'
    (continuous_norm.comp hw.cont)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨C, fun s => ?_⟩
  have := hC _ (mem_range_self s)
  simpa only [Real.norm_eq_abs, abs_norm] using this

theorem scaledOrbitNorm_of (h1 : ScaledOrbitPhysicalStatement) (h2 : UniqueStatement)
    (h3 : SmallDataStatement) : ScaledOrbitNormStatement := by
  intro X _ _ _ κ hκ F ρ _ w P hw
  obtain ⟨c, hc, hsmall⟩ := h3 X F.toHeatBilinear
  refine ⟨c, hc, ?_⟩
  have hdec : ∀ s', ‖w s'‖ ≤ c → ∀ σ, 0 ≤ σ →
      ‖w (s' + σ)‖ ≤ Real.exp (-σ) ^ κ * (2 * ‖w s'‖) := by
    intro s' hs' σ hσ
    obtain ⟨u, hu0, hum, hub⟩ := hsmall (w s') hs'
    have hss : F.toHeatBilinear.IsMildOn (F.selfSimilar w s') 0 1 :=
      (F.isMildOn_iff _ _ _).mp (h1 X κ hκ F w hw.cont hw.flow s')
    have hss0 : F.selfSimilar w s' 0 = w s' := by
      simp [ScaledMildFramework.selfSimilar, F.D_one]
    have huIco : F.toHeatBilinear.IsMildOn u 0 1 :=
      ⟨hum.1.mono Ico_subset_Icc_self, fun t ht => hum.2 t (Ico_subset_Icc_self ht)⟩
    have heq := (h2 X F.toHeatBilinear u (F.selfSimilar w s') 0 1).1 huIco hss
      (by rw [hu0, hss0])
    exact scaledOrbit_decay heq _ hub σ hσ
  have hzero : ∀ s', ‖w s'‖ ≤ c → w s' = 0 := by
    intro s' hs'
    obtain ⟨n, hn⟩ := exists_nat_two_mul_exp_rpow_lt hκ hw.pos
    have hb := hdec s' hs' (n * P) (mul_nonneg (Nat.cast_nonneg _) hw.pos.le)
    rw [scaledOrbit_norm_add_nat_mul hw] at hb
    have hnn := norm_nonneg (w s')
    have : ‖w s'‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp this
  intro s
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨s₁, hs₁⟩ := hw.nonzero
  have hs0 := hzero s hlt.le
  obtain ⟨n, hn⟩ := exists_nat_gt ((s - s₁) / P)
  have hσ : 0 ≤ s₁ + n * P - s := by
    rw [div_lt_iff₀ hw.pos] at hn
    linarith
  have hb := hdec s hlt.le _ hσ
  rw [hs0, norm_zero, mul_zero, mul_zero, add_sub_cancel, scaledOrbit_norm_add_nat_mul hw] at hb
  exact hs₁ (norm_le_zero_iff.mp hb)

end Breakdown
