/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusShell
public import NavierStokes.Unforced.Torus.ShellDefs
public import NavierStokes.Unforced.Torus.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# The source operator on the torus exists and is continuous in the time

## Motivation

The source operator `fracSourceOp α μ τ` moves a field in `L²(ℝ³)` into the periodicity cell
at a small scale and applies the fractional heat flow of a force. It is defined by choice:
some bounded linear operator with this action if one exists, and zero otherwise. Does one
exist, and is it continuous in `τ`? This module proves both, the propositions
`FracSourceOpExists` and `FracSourceOpContinuous`. It serves the analogue with fractional
dissipation of the comparison step of the torus chain (question `unforced`).

## The idea

The map `A ↦ fracTorusForce α (μτ) (A ∘ simCoord (simScale α μ))` is additive and
homogeneous, because the element `fracTorusForce` is determined by the Fourier coefficients
of the force, which are linear in the force. It is bounded: for `α ≥ 1` the fractional
factor is at most the classical heat factor, so the norm of `fracTorusForce α s F` is at
most that of the classical element `forceV s F`, and the folder `Torus` bounds the classical
source map. So the map is a bounded linear operator, and the chosen operator has the
action. Continuity in `τ > 0` is inherited from the continuity of
`s ↦ fracTorusForce α s F` on `(0, ∞)`.

## Main results

* **all** `Breakdown.Periodic.fracSourceOpExists`: for `α > 1`, if `FracTorusForceAlgebra α`
  holds, then for all `μ`, `τ` there is a bounded linear operator from `L²` to `V` with the
  action `fracSourceFun α μ τ` (`FracSourceOpExists α`).
* **all** `Breakdown.Periodic.fracSourceOpContinuous`: for `α > 1`, if `FracSourceOpExists α`
  and `FracTorusForceAlgebra α` hold, then for `μ > 0` and every `A`,
  `τ ↦ fracSourceOp α μ τ A` is continuous on `(0, ∞)` (`FracSourceOpContinuous α`).
* **general lemma** `Breakdown.Periodic.FracTorusSource.Internal.norm_force_le`: for `α ≥ 1`,
  `‖fracTorusForce α s F‖ ≤ ‖forceV s F‖`.
* **general lemma** `Breakdown.Periodic.FracTorusSource.Internal.force_add_of_coef`,
  `Breakdown.Periodic.FracTorusSource.Internal.force_smul_of_coef`: if the Fourier
  coefficients of `F` are the sums, respectively the multiples, of those of other fields,
  the same holds for the elements `fracTorusForce`.
* **general lemma** `Breakdown.Periodic.FracTorusSource.Internal.fracSourceFun_bound`,
  `Breakdown.Periodic.FracTorusSource.Internal.sourceFun_add`,
  `Breakdown.Periodic.FracTorusSource.Internal.sourceFun_smul`: the source map is bounded,
  additive and homogeneous.
* and 6 further lemmas on the factor and on the coefficients.

## Relations

The definitions and the statements are in `NavierStokes.Unforced.Frac.StTorusShell`; the
classical element `Breakdown.Periodic.forceV` and the classical source map are in the folder
`Torus` (`NavierStokes.Unforced.Torus.ShellDefs`). The two theorems are used by
`NavierStokes.Unforced.Frac.TorusBlowupExports` and
`NavierStokes.Unforced.Frac.TorusCompareWindow`; their conclusions are hypotheses of the
factor, bound and series theorems of the source operator.

## What stays open

Nothing inside the module. The laws of `fracTorusForce` are a hypothesis, proved in
`NavierStokes.Unforced.Frac.TorusForce`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.Periodic

namespace FracTorusSource.Internal

theorem seq_eq_smul_coeff (u : V) (k : Lattice) : (u : Seq) k = Real.sqrt (weight k) • coeff u k := by
  unfold coeff
  rw [smul_smul, mul_inv_cancel₀ (Internal.sqrt_weight_pos k).ne', one_smul]

theorem norm_force_le {α : ℝ} (hα : 1 ≤ α) (hF : FracTorusForceAlgebra α) (s : ℝ) (F : Space → Space) :
    ‖fracTorusForce α s F‖ ≤ ‖forceV s F‖ := by
  have h : ‖((fracTorusForce α s F : V) : Seq)‖ ≤ ‖((forceV s F : V) : Seq)‖ := by
    refine Internal.norm_le_of_le fun k => ?_
    rw [seq_eq_smul_coeff, hF.1]
    change _ ≤ ‖forceSeq s F k‖
    unfold fracTorusForceCoef forceSeq
    split_ifs with hs
    · rw [smul_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (factor_nonneg α s k)),
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Internal.heatFactor_nonneg s k))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (factor_le_heat hα s k) (Real.sqrt_nonneg _)) (norm_nonneg _)
    · simp
  exact h

theorem force_add_of_coef {α : ℝ} (hF : FracTorusForceAlgebra α) {s : ℝ} {F G H : Space → Space}
    (h : ∀ k, freqTrCoef F k = freqTrCoef G k + freqTrCoef H k) :
    fracTorusForce α s F = fracTorusForce α s G + fracTorusForce α s H := by
  refine coeff_injective fun k => ?_
  rw [ShellDefs.Internal.coeff_add', Pi.add_apply, hF.1, hF.1, hF.1]
  unfold fracTorusForceCoef
  split_ifs
  · rw [h, Breakdown.Periodic.Internal.divFree_add, smul_add]
  · simp

theorem force_smul_of_coef {α : ℝ} (hF : FracTorusForceAlgebra α) {s : ℝ} (r : ℝ) {F G : Space → Space}
    (h : ∀ k, freqTrCoef F k = r • freqTrCoef G k) :
    fracTorusForce α s F = r • fracTorusForce α s G := by
  refine coeff_injective fun k => ?_
  rw [ShellDefs.Internal.coeff_smul', Pi.smul_apply, hF.1, hF.1]
  unfold fracTorusForceCoef
  split_ifs
  · rw [h, Breakdown.Periodic.Internal.divFree_smul, smul_comm]
  · simp

theorem fracSourceFun_bound {α : ℝ} (hα : 1 ≤ α) (hF : FracTorusForceAlgebra α) (μ τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A, ‖fracSourceFun α μ τ A‖ ≤ C * ‖A‖ := by
  by_cases hμ : 0 < μ
  · have hμ' : 0 < simScale α μ := simScale_pos hμ
    obtain ⟨C, hC, hb⟩ := Breakdown.Periodic.sourceFun_bound (simScale α μ) (μ * τ / simScale α μ)
    refine ⟨C, hC, fun A => ?_⟩
    have ht : simScale α μ * (μ * τ / simScale α μ) = μ * τ := by field_simp
    have e : sourceFun (simScale α μ) (μ * τ / simScale α μ) A =
        forceV (μ * τ) (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) := by
      rw [sourceFun, ite_eq_left hμ', ht]
    have hA := hb A
    rw [e] at hA
    rw [fracSourceFun, ite_eq_left hμ]
    exact (norm_force_le hα hF _ _).trans hA
  · refine ⟨0, le_rfl, fun A => ?_⟩
    rw [fracSourceFun, ite_eq_right hμ, norm_zero, zero_mul]

theorem sourceFun_add {α : ℝ} (hF : FracTorusForceAlgebra α) (μ τ : ℝ) (A B : Freq.L2R) :
    fracSourceFun α μ τ (A + B) = fracSourceFun α μ τ A + fracSourceFun α μ τ B := by
  unfold fracSourceFun
  split_ifs with hμ
  · have hμ' : 0 < simScale α μ := simScale_pos hμ
    exact force_add_of_coef hF fun k =>
      ShellDefs.Internal.freqTrCoef_add_ae (ShellDefs.Internal.integrableOn_sim hμ' A)
        (ShellDefs.Internal.integrableOn_sim hμ' B) (ShellDefs.Internal.sim_add_ae hμ' A B) k
  · simp

theorem sourceFun_smul {α : ℝ} (hF : FracTorusForceAlgebra α) (μ τ r : ℝ) (A : Freq.L2R) :
    fracSourceFun α μ τ (r • A) = r • fracSourceFun α μ τ A := by
  unfold fracSourceFun
  split_ifs with hμ
  · have hμ' : 0 < simScale α μ := simScale_pos hμ
    exact force_smul_of_coef hF r fun k =>
      ShellDefs.Internal.freqTrCoef_smul_ae r (ShellDefs.Internal.sim_smul_ae hμ' r A) k
  · simp

end FracTorusSource.Internal

open FracTorusSource.Internal in
theorem fracSourceOpExists (α : ℝ) (hα : 1 < α) (hF : FracTorusForceAlgebra α) : FracSourceOpExists α := by
  intro μ τ
  refine ⟨LinearMap.mkContinuous
    { toFun := fracSourceFun α μ τ
      map_add' := sourceFun_add hF μ τ
      map_smul' := sourceFun_smul hF μ τ } (fracSourceFun_bound hα.le hF μ τ).choose
    (fun A => (fracSourceFun_bound hα.le hF μ τ).choose_spec.2 A), fun A => rfl⟩

theorem fracSourceOpContinuous (α : ℝ) (_hα : 1 < α) (hE : FracSourceOpExists α)
    (hF : FracTorusForceAlgebra α) : FracSourceOpContinuous α := by
  intro μ A hμ
  have e : (fun τ => fracSourceOp α μ τ A) =
      (fun s => fracTorusForce α s (fun x => (A : Space → Space) (simCoord (simScale α μ) x))) ∘
        (fun τ => μ * τ) := by
    funext τ
    have h := hE μ τ
    unfold fracSourceOp
    rw [dite_eq_left h, h.choose_spec A, fracSourceFun, ite_eq_left hμ, Function.comp_apply]
  rw [e]
  exact (hF.2.2 _).comp (continuous_const.mul continuous_id).continuousOn fun τ hτ => mul_pos hμ hτ

end Breakdown.Periodic
