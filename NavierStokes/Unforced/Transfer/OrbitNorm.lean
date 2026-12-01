/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Transfer.StatementsFrame
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The norm along a periodic orbit is bounded above and below

Along a periodic orbit `w` of the self-similar flow of a framework we need `c ≤ ‖w s‖ ≤ M` for all
`s`, with `c > 0`. `Breakdown.orbitBound` proves the upper bound, since the norm is continuous and
periodic, and `Breakdown.orbitNorm_of` proves the lower bound from `OrbitPhysicalStatement`,
`UniqueStatement` and `SmallDataStatement`. An orbit that is small at one time would decay like
`e^(-σ/4)`, which its periodic norm does not allow. `NavierStokes.Unforced.Transfer.Exports` closes
the three hypotheses in `Breakdown.orbitNorm`.

## Motivation

The estimates along the orbit need a bound of its norm, and the unboundedness of the solution
on the torus needs a positive lower bound. Does a periodic orbit of the self-similar
flow have both? (question `unforced`) The module proves them, for the transfer theorem and
for the chain `torus`.

## The idea

The orbit is continuous and repeats after the period up to an isometry, so its norm is a
continuous periodic function and is bounded. For the lower bound, suppose the norm at some
time is below the threshold of the small data theorem. Then the mild solution from this
value exists on `[0, 1]` and stays below twice the initial norm. By uniqueness it is the
orbit in the original variables, whose norm carries the factor `(1 - t)^(-1/4)`. So the norm
of the orbit decays like `e^(-σ/4)` after the self-similar time `σ`. Periodicity of the norm
then forces the orbit to vanish at that time, and then at all later times, which contradicts
that an orbit is not identically zero.

## Main results

* **all** `Breakdown.orbitBound`: the proposition `OrbitBoundStatement`: every orbit of every
  framework is bounded in norm.
* **all** `Breakdown.orbitNorm_of`: if `OrbitPhysicalStatement`, `UniqueStatement` and
  `SmallDataStatement` hold, then `OrbitNormStatement` holds: for every orbit there is
  `c > 0` with `c ≤ ‖w s‖` for all `s`.
* **all** `Breakdown.OrbitNormInternal.decay`: if a curve bounded by `B` on `[0, 1]` equals
  the orbit in the original variables on `[0, 1)`, then
  `‖w (s' + σ)‖ ≤ e^(-σ/4) B` for all `σ ≥ 0`.
* **general lemma** `Breakdown.OrbitNormInternal.norm_periodic`,
  `Breakdown.OrbitNormInternal.norm_add_nat_mul`: the norm of an orbit has the period `P`.

And one further lemma on the exponential.

## Relations

The statements are defined in `NavierStokes.Unforced.Transfer.StatementsFrame` and
`NavierStokes.Unforced.Transfer.StatementsLocal`. `NavierStokes.Unforced.Transfer.Exports`
closes the hypotheses in `Breakdown.orbitNorm`. `Breakdown.stepData_of` uses `orbitBound`,
and `NavierStokes.Unforced.Torus.Main` passes both results to the assembly on the torus.

## What stays open

Nothing beyond the three hypotheses, which the folder proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace OrbitNormInternal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem norm_periodic {F : MildFramework X} {ρ : X ≃ₗᵢ[ℝ] X} {w : ℝ → X} {P : ℝ}
    (hw : F.IsOrbit ρ w P) : Function.Periodic (fun s => ‖w s‖) P := by
  intro s
  simp only [hw.periodic s, LinearIsometryEquiv.norm_map]

theorem norm_add_nat_mul {F : MildFramework X} {ρ : X ≃ₗᵢ[ℝ] X} {w : ℝ → X} {P : ℝ}
    (hw : F.IsOrbit ρ w P) (s : ℝ) (n : ℕ) : ‖w (s + n * P)‖ = ‖w s‖ :=
  (norm_periodic hw).nat_mul n s

/-- If a curve `u` with `‖u t‖ ≤ B` on `[0, 1]` equals `F.selfSimilar w s'` on `[0, 1)`, then
`‖w (s' + σ)‖ ≤ e^(-σ/4) B` for all `σ ≥ 0`. -/
theorem decay {F : MildFramework X} {w : ℝ → X} {s' : ℝ} {u : ℝ → X}
    (hu : ∀ t ∈ Ico (0 : ℝ) 1, u t = F.selfSimilar w s' t) (B : ℝ)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ B) (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖w (s' + σ)‖ ≤ Real.exp (-σ) ^ (1 / 4 : ℝ) * B := by
  have he : 0 < Real.exp (-σ) := Real.exp_pos _
  have he1 : Real.exp (-σ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have ht : 1 - Real.exp (-σ) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : 1 - (1 - Real.exp (-σ)) = Real.exp (-σ) := by ring
  have key : F.D (Real.exp (-σ)) (u (1 - Real.exp (-σ))) = w (s' + σ) := by
    rw [hu _ ht, MildFramework.selfSimilar, h1, Real.log_exp, sub_neg_eq_add,
      ← ContinuousLinearMap.comp_apply, ← F.D_mul _ _ he (inv_pos.mpr he),
      mul_inv_cancel₀ he.ne', F.D_one, ContinuousLinearMap.id_apply]
  rw [← key, F.D_norm _ he]
  exact mul_le_mul_of_nonneg_left (hB _ (Ico_subset_Icc_self ht))
    (Real.rpow_nonneg he.le _)

end OrbitNormInternal

open OrbitNormInternal

/-- The proposition `OrbitBoundStatement`: every orbit of every framework is bounded in norm. -/
theorem orbitBound : OrbitBoundStatement := by
  intro X _ _ _ F ρ w P hw
  have hb := (norm_periodic hw).isBounded_of_continuous hw.pos.ne' (continuous_norm.comp hw.cont)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨C, fun s => ?_⟩
  have := hC _ (mem_range_self s)
  simpa only [Real.norm_eq_abs, abs_norm] using this

/-- If `OrbitPhysicalStatement`, `UniqueStatement` and `SmallDataStatement` hold, then
`OrbitNormStatement` holds. That is: for every framework `F`, every isometry `ρ` with `F.Commutes ρ`
and every orbit `w` (`F.IsOrbit ρ w P`) there is `c > 0` with `c ≤ ‖w s‖` for all `s`. -/
theorem orbitNorm_of (h1 : OrbitPhysicalStatement) (h2 : UniqueStatement)
    (h3 : SmallDataStatement) : OrbitNormStatement := by
  intro X _ _ _ F ρ _ w P hw
  obtain ⟨c, hc, hsmall⟩ := h3 X F.toHeatBilinear
  refine ⟨c, hc, ?_⟩
  have hdec : ∀ s', ‖w s'‖ ≤ c → ∀ σ, 0 ≤ σ →
      ‖w (s' + σ)‖ ≤ Real.exp (-σ) ^ (1 / 4 : ℝ) * (2 * ‖w s'‖) := by
    intro s' hs' σ hσ
    obtain ⟨u, hu0, hum, hub⟩ := hsmall (w s') hs'
    have hss : F.IsMildOn (F.selfSimilar w s') 0 1 := h1 X F w hw.cont hw.flow s'
    have hss0 : F.selfSimilar w s' 0 = w s' := by
      simp [MildFramework.selfSimilar, F.D_one]
    have huIco : F.toHeatBilinear.IsMildOn u 0 1 :=
      ⟨hum.1.mono Ico_subset_Icc_self, fun t ht => hum.2 t (Ico_subset_Icc_self ht)⟩
    have heq := (h2 X F.toHeatBilinear u (F.selfSimilar w s') 0 1).1 huIco hss
      (by rw [hu0, hss0])
    exact decay heq _ hub σ hσ
  have hzero : ∀ s', ‖w s'‖ ≤ c → w s' = 0 := by
    intro s' hs'
    obtain ⟨n, hn⟩ := exists_two_mul_exp_rpow_lt_one hw.pos
    have hb := hdec s' hs' (n * P) (mul_nonneg (Nat.cast_nonneg _) hw.pos.le)
    rw [norm_add_nat_mul hw] at hb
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
  rw [hs0, norm_zero, mul_zero, mul_zero, add_sub_cancel, norm_add_nat_mul hw] at hb
  exact hs₁ (norm_le_zero_iff.mp hb)

end Breakdown
