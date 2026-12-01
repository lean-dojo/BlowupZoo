/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.PressureSumSecondPartials
public import NavierStokes.Unforced.Uniqueness.PressureMollifyAux2
public import NavierStokes.Unforced.Uniqueness.FundSolByParts
public import NavierStokes.Unforced.Uniqueness.Restrict

/-!
# The pressure defect does not change when the test field is mollified

Mollifying `ϕ` changes the potential of `div ϕ` only on a compact set, so one may integrate by parts
against the pressure. `Breakdown.pressureDefect_mollify` concludes: for a solution `(v, q)` on
`[0, T]` with bounded energy, `0 < t < T`, smooth compactly supported `ϕ` and `ρ > 0`,
`pressureDefect v q t (FundSol.mollify ρ ϕ) = pressureDefect v q t ϕ`.
`NavierStokes.Unforced.Uniqueness.PressureIdentity` lets `ρ → ∞` in this equality.

## Motivation

The pressure defect of a test field is shown to vanish by moving the test field to infinity
through mollification. The first step is that mollification does not change the defect
(question `unforced`). This module proves it, for the uniqueness step of the chain `space`.

## The idea

Let `Φ` be the mollification of `ϕ` at the scale `ρ`. The divergence of `Φ` is the
mollification of `div ϕ`. By the mean value property the potential of the mollifier equals
the kernel outside the ball of radius `ρ`, so the two potentials, of `div Φ` and of `div ϕ`,
agree far from the support of `ϕ`: their difference `ξ` has compact support. For a
compactly supported `ξ` integration by parts is allowed, and the pressure solves
`Δq = -∑ᵢⱼ ∂ᵢ∂ⱼ (vᵢ vⱼ)`. So the difference of the two stress pairings is `-∫ q Δξ`, and
`Δξ = div Φ - div ϕ`. This is the difference of the two pressure terms.

## Main results

* **all** `Breakdown.pressureDefect_mollify`: for a solution `(v, q)` on `[0, T]` with bounded
  energy, `0 < t < T`, `ϕ` smooth with compact support and `ρ > 0`,
  `pressureDefect v q t (mollify ρ ϕ) = pressureDefect v q t ϕ`.

The module has no other public declaration; four private lemmas give the difference of the
stress pairings and the equality for two fields whose potentials differ by a compactly
supported function.

## Relations

The module uses `Breakdown.scalarSumSecondPartials_pressure` of
`NavierStokes.Unforced.Uniqueness.PressureSumSecondPartials`,
`Breakdown.Internal.PressureMollify.hasCompactSupport_potential_sub` and
`Breakdown.Internal.PressureMollify.divergenceAt_mollify` of
`NavierStokes.Unforced.Uniqueness.PressureMollifyAux2`, and
`Breakdown.FundSol.scalarSumSecondPartials_potential` of
`NavierStokes.Unforced.Uniqueness.FundSolByParts`.
`NavierStokes.Unforced.Uniqueness.PressureIdentity` uses the result.

## What stays open

Nothing: the equality holds for every solution of bounded energy.
-/

@[expose] public section

open scoped ContDiff ENNReal Convolution
open MeasureTheory Set Real
open Breakdown.Internal.PressureMollify

noncomputable section

namespace Breakdown

private theorem stress_difference {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hwE : Integrable (fun x => ‖w x‖ ^ 2)) {p : Space → ℝ} (hp : ContDiff ℝ ∞ p)
    (hssp : ∀ x, FundSol.scalarSumSecondPartials p x =
      -∑ i, ∑ j, FundSol.secondPartial (fun y => w y i * w y j) i j x)
    {θ Θ : Space → ℝ} (hθ : ContDiff ℝ ∞ θ) (hΘ : ContDiff ℝ ∞ Θ)
    (hθb : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 θ x‖ ≤ C) (hΘb : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 Θ x‖ ≤ C)
    (hξc : HasCompactSupport (Θ - θ)) :
    stressPairing w w Θ - stressPairing w w θ = -∫ x, p x * FundSol.scalarSumSecondPartials (Θ - θ) x := by
  obtain ⟨C₁, hC₁⟩ := hθb
  obtain ⟨C₂, hC₂⟩ := hΘb
  have hξ : ContDiff ℝ ∞ (Θ - θ) := hΘ.sub hθ
  have hF : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun y => w y i * w y j) := fun i j =>
    (coord_smooth hw i).mul (coord_smooth hw j)
  have hIθ : ∀ i j : Fin 3, Integrable (fun x => w x i * w x j * FundSol.secondPartial θ i j x) :=
    fun i j => integrable_stress hw.continuous hwE hθ hC₁ i j
  have hIΘ : ∀ i j : Fin 3, Integrable (fun x => w x i * w x j * FundSol.secondPartial Θ i j x) :=
    fun i j => integrable_stress hw.continuous hwE hΘ hC₂ i j
  have hIξ : ∀ i j : Fin 3,
      Integrable (fun x => w x i * w x j * FundSol.secondPartial (Θ - θ) i j x) := fun i j =>
    (((hF i j).continuous).mul (FundSol.contDiff_secondPartial hξ i j).continuous
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_secondPartial hξ hξc i j).mul_left (f := fun y => w y i * w y j))
  have hIξ' : ∀ i j : Fin 3,
      Integrable (fun x => FundSol.secondPartial (fun y => w y i * w y j) j i x * (Θ - θ) x) :=
    fun i j => ((FundSol.contDiff_secondPartial (hF i j) j i).continuous.mul hξ.continuous
      ).integrable_of_hasCompactSupport
      (hξc.mul_left (f := FundSol.secondPartial (fun y => w y i * w y j) j i))
  have h1 : stressPairing w w Θ = ∑ i, ∑ j, ∫ x, w x i * w x j * FundSol.secondPartial Θ i j x :=
    integral_sum_sum (f := fun i j x => w x i * w x j * FundSol.secondPartial Θ i j x) hIΘ
  have h2 : stressPairing w w θ = ∑ i, ∑ j, ∫ x, w x i * w x j * FundSol.secondPartial θ i j x :=
    integral_sum_sum (f := fun i j x => w x i * w x j * FundSol.secondPartial θ i j x) hIθ
  have h3 : ∀ i j : Fin 3, (∫ x, w x i * w x j * FundSol.secondPartial Θ i j x) -
      ∫ x, w x i * w x j * FundSol.secondPartial θ i j x =
      ∫ x, FundSol.secondPartial (fun y => w y i * w y j) j i x * (Θ - θ) x := by
    intro i j
    rw [← integral_sub (hIΘ i j) (hIθ i j)]
    have e : (fun x => w x i * w x j * FundSol.secondPartial Θ i j x -
        w x i * w x j * FundSol.secondPartial θ i j x) =
        fun x => w x i * w x j * FundSol.secondPartial (Θ - θ) i j x := by
      funext x; rw [secondPartial_sub hΘ hθ, mul_sub]
    rw [e]
    exact integral_mul_secondPartial (hF i j) hξ hξc i j
  have h4 : ∫ x, (∑ i, ∑ j, FundSol.secondPartial (fun y => w y i * w y j) j i x) * (Θ - θ) x =
      ∑ i, ∑ j, ∫ x, FundSol.secondPartial (fun y => w y i * w y j) j i x * (Θ - θ) x := by
    rw [← integral_sum_sum (f := fun i j x =>
      FundSol.secondPartial (fun y => w y i * w y j) j i x * (Θ - θ) x) hIξ']
    congr 1; funext x; simp only [Finset.sum_mul]
  have h5 : ∀ x, ∑ i, ∑ j, FundSol.secondPartial (fun y => w y i * w y j) j i x =
      -FundSol.scalarSumSecondPartials p x := by
    intro x
    rw [hssp x, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : (fun y => w y j * w y i) = fun y => w y i * w y j := by funext y; ring
    rw [e]
  have h6 := FundSol.integral_mul_scalarTraceSecondDeriv hp hξ hξc
  have h7 : ∫ x, (∑ i, ∑ j, FundSol.secondPartial (fun y => w y i * w y j) j i x) * (Θ - θ) x =
      -∫ x, FundSol.scalarSumSecondPartials p x * (Θ - θ) x := by
    rw [← integral_neg]; congr 1; funext x; rw [h5 x, neg_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, h3]
  rw [← h4, h7, h6]

/-- Two fields whose potentials differ only on a compact set have the same pressure defect. Here
`(v, q)` is a solution on `[0, T]`, `0 < t < T`, `v t` is square integrable, `ϕ` and `Φ` are smooth
with compact support, and `FundSol.potential (divergenceAt Φ) - FundSol.potential (divergenceAt ϕ)`
has compact support. The proof writes the difference of the two stress pairings as `-∫ q Δξ`, with
`ξ` the difference of the potentials, by integration by parts and
`Breakdown.scalarSumSecondPartials_pressure`, and `Δξ = div Φ - div ϕ` makes this the difference of
the two pressure terms. -/
private theorem pressureDefect_eq_of_hasCompactSupport {T : ℝ} {v : ℝ → Space → Space}
    {q : ℝ → Space → ℝ} (hv : IsSolutionOn T v q) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hvE : Integrable (fun x => ‖v t x‖ ^ 2)) {ϕ Φ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ)
    (hc : HasCompactSupport ϕ) (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hξc : HasCompactSupport
      (FundSol.potential (divergenceAt Φ) - FundSol.potential (divergenceAt ϕ))) :
    pressureDefect v q t Φ = pressureDefect v q t ϕ := by
  have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hvt : ContDiff ℝ ∞ (v t) := hv.contDiff_velocity htc
  have hqt : ContDiff ℝ ∞ (q t) := hv.contDiff_pressure htc
  have hζ := contDiff_divergence_field hϕ
  have hζc := hasCompactSupport_divergence_field hc
  have hZ := contDiff_divergence_field hΦ
  have hZc := hasCompactSupport_divergence_field hΦc
  have hθ := FundSol.contDiff_potential hζ hζc
  have hΘ := FundSol.contDiff_potential hZ hZc
  have hS := stress_difference hvt hvE hqt (fun x => scalarSumSecondPartials_pressure hv ht x) hθ hΘ
    (bound_iteratedFDeriv_two_potential hζ hζc) (bound_iteratedFDeriv_two_potential hZ hZc) hξc
  have hΔ : ∀ x, FundSol.scalarSumSecondPartials
      (FundSol.potential (divergenceAt Φ) - FundSol.potential (divergenceAt ϕ)) x =
      divergenceAt Φ x - divergenceAt ϕ x := by
    intro x
    have h1 := FundSol.scalarSumSecondPartials_potential hZ hZc x
    have h2 := FundSol.scalarSumSecondPartials_potential hζ hζc x
    simp only [FundSol.scalarSumSecondPartials] at h1 h2 ⊢
    simp only [secondPartial_sub hΘ hθ, Finset.sum_sub_distrib, h1, h2]
  have hIZ : Integrable (fun x => q t x * divergenceAt Φ x) :=
    (hqt.continuous.mul hZ.continuous).integrable_of_hasCompactSupport (hZc.mul_left (f := q t))
  have hIζ : Integrable (fun x => q t x * divergenceAt ϕ x) :=
    (hqt.continuous.mul hζ.continuous).integrable_of_hasCompactSupport (hζc.mul_left (f := q t))
  have hsplit : ∫ x, q t x * FundSol.scalarSumSecondPartials
      (FundSol.potential (divergenceAt Φ) - FundSol.potential (divergenceAt ϕ)) x =
      (∫ x, q t x * divergenceAt Φ x) - ∫ x, q t x * divergenceAt ϕ x := by
    rw [← integral_sub hIZ hIζ]
    congr 1; funext x; rw [hΔ x, mul_sub]
  unfold pressureDefect
  rw [integral_inner_gradientAt hqt hΦ hΦc, integral_inner_gradientAt hqt hϕ hc]
  linarith [hS, hsplit]

/-- Mollifying the test field does not change the pressure defect. In full: for a solution `(v, q)`
on `[0, T]` with bounded energy, `0 < t < T`, `ϕ` smooth with compact support and `ρ > 0`,
`pressureDefect v q t (FundSol.mollify ρ ϕ) = pressureDefect v q t ϕ`. The proof is
`Breakdown.pressureDefect_eq_of_hasCompactSupport` applied to `ϕ` and its mollification, whose
potentials differ by a function of compact support by
`Breakdown.Internal.PressureMollify.hasCompactSupport_potential_sub` and
`Breakdown.Internal.PressureMollify.divergenceAt_mollify`. -/
theorem pressureDefect_mollify {T : ℝ} {v : ℝ → Space → Space} {q : ℝ → Space → ℝ}
    (hv : IsSolutionOn T v q) (hE : EnergyBoundedOn T v) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {ϕ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) {ρ : ℝ} (hρ : 0 < ρ) :
    pressureDefect v q t (FundSol.mollify ρ ϕ) = pressureDefect v q t ϕ := by
  obtain ⟨A, hA⟩ := hE
  have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hvE := integrable_sq_of_lintegral_le (hv.contDiff_velocity htc).continuous (hA t htc)
  have hξc := hasCompactSupport_potential_sub hρ (contDiff_divergence_field hϕ)
    (hasCompactSupport_divergence_field hc)
  rw [← divergenceAt_mollify ρ hϕ hc] at hξc
  exact pressureDefect_eq_of_hasCompactSupport hv ht hvE hϕ hc (contDiff_mollify ρ hϕ hc)
    (hasCompactSupport_mollify hρ hc) hξc

end Breakdown
