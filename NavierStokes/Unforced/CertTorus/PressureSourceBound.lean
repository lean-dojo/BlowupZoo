/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements

/-!
# The source of the pressure equation decays like `(1 + |z|)⁻⁴`

The source `Σ ∂ᵢWⱼ ∂ⱼWᵢ` of the pressure equation is quadratic in `∇W`, so it decays like
`(1 + |z|)⁻⁴` once `∇W` decays like `(1 + |y|)⁻²`. `Breakdown.FarField.pressureSourceBound_holds`
proves `PressureSourceBound`: if `W` is smooth in `(s, y)` and `(1 + ‖y‖)² ‖∇W(s, y)‖ ≤ A`, then
every `pressureSource W s` is smooth and `|pressureSource W s z| ≤ C/(1 + ‖z‖)⁴`, with `C = 9 A²`.
`Breakdown.FarField.farFieldDecay_holds` of `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`
uses it, for the hypotheses of `NewtonNear` and `PressureIdentification`.

## Motivation

The pressure of a profile solves `-Δq = Σ ∂ᵢWⱼ ∂ⱼWᵢ`. The estimate of the part of the pressure
gradient near a point needs the decay of this source. Once `∇W` decays like `(1 + |y|)⁻²`, the
source is quadratic in `∇W` and decays like `(1 + |z|)⁻⁴`. This module records it: the
proposition `PressureSourceBound`. It serves the decay of the far field in the proof that a
weak profile gives a profile, on the way from a cell system to the statement on the torus
(question `unforced`).

## The idea

Each entry `∂ᵢWⱼ` of the derivative is at most its operator norm, so the sum of the nine
products is at most `9 ‖∇W‖²`. With `(1 + |z|)² ‖∇W‖ ≤ A` this is at most
`9A²/(1 + |z|)⁴`. The source is smooth because `W` is.

## Main results

* **all** `Breakdown.FarField.pressureSourceBound_holds`: the proposition
  `PressureSourceBound`. For `W` smooth in `(s, y)` with `WeightedBound (∇W) 2 A` there is `C`
  such that for every `s`, `pressureSource W s` is smooth and
  `|pressureSource W s z| ≤ C/(1 + ‖z‖)⁴`.

The module has 4 private lemmas.

## Relations

`Breakdown.FarField.PressureSourceBound` and `Breakdown.FarField.pressureSource` are defined
in `NavierStokes.Unforced.CertTorus.DecayStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, as a hypothesis of
`Breakdown.FarField.farFieldDecay_of_parts`, where the weighted bound of `∇W` comes from the
first bootstrap.

## What stays open

Nothing: the bound is proved for every smooth `W` with the stated decay of its gradient.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

private lemma abs_pressureSource_le (W : ℝ → Space → Space) (s : ℝ) (z : Space) :
    |pressureSource W s z| ≤ 9 * ‖fderiv ℝ (W s) z‖ ^ 2 := by
  unfold pressureSource
  set L := fderiv ℝ (W s) z
  calc |∑ i : Fin 3, ∑ j : Fin 3, L (unitVector i) j * L (unitVector j) i|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L (unitVector i) j * L (unitVector j) i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖L‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, sq]
        exact mul_le_mul (entry_abs_le L i j) (entry_abs_le L j i) (abs_nonneg _)
          (norm_nonneg _)
    _ = 9 * ‖L‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma contDiff_pressureSource (W : ℝ → Space → Space)
    (hW : ContDiff ℝ ∞ (fun p : ℝ × Space => W p.1 p.2)) (s : ℝ) :
    ContDiff ℝ ∞ (pressureSource W s) := by
  have hs : ContDiff ℝ ∞ (W s) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hD : ContDiff ℝ ∞ (fderiv ℝ (W s)) := hs.fderiv_right (m := ∞) (by simp)
  have hcol : ∀ a b : Fin 3, ContDiff ℝ ∞ (fun y => fderiv ℝ (W s) y (unitVector a) b) :=
    fun a b => (EuclideanSpace.proj b : Space →L[ℝ] ℝ).contDiff.comp (hD.clm_apply contDiff_const)
  unfold pressureSource
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hcol i j).mul (hcol j i)

/-- The proposition `PressureSourceBound`. For `W` smooth in `(s, y)` with `WeightedBound (∇W) 2 A`
there is `C` such that for every `s`, `pressureSource W s` is smooth and
`|pressureSource W s z| ≤ C/(1 + ‖z‖)⁴`. -/
theorem pressureSourceBound_holds : PressureSourceBound := by
  intro W hW A hA
  refine ⟨9 * A ^ 2, fun s => ⟨contDiff_pressureSource W hW s, fun z => ?_⟩⟩
  have hpos : 0 < 1 + ‖z‖ := by positivity
  have h1 : (1 + ‖z‖) ^ (2 : ℝ) * ‖fderiv ℝ (W s) z‖ ≤ A := hA s z
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  have hN : ‖fderiv ℝ (W s) z‖ ≤ A / (1 + ‖z‖) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc |pressureSource W s z| ≤ 9 * ‖fderiv ℝ (W s) z‖ ^ 2 := abs_pressureSource_le W s z
    _ ≤ 9 * (A / (1 + ‖z‖) ^ 2) ^ 2 := by gcongr
    _ = 9 * A ^ 2 / (1 + ‖z‖) ^ 4 := by
        generalize 1 + ‖z‖ = B
        ring

end Breakdown.FarField
