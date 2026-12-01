/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstMovedParams
import PDE.Analysis.Calculus.ContDiff

/-!
# How a key vector depends on the amount of moved radial phase

A key vector of a shape field with the radial phase `Φ + a X` is
`(1 - a) movePhase(a) v₀ + a movePhase(a - 1) v₁`, where `v₀` and `v₁` are the key vectors for
`a = 0` and `a = 1`. `Breakdown.CellReduction.Instantiation.Internal.keyVector_moved` proves this
formula when `Φ` and `X` are radial phases, with `movePhase j X a y = exp(i j a X(|y|²))`.
`NavierStokes.Unforced.CellReduction.InstMovedSmooth` and
`NavierStokes.Unforced.CellReduction.InstMovedDecay` start from it for the smoothness in the
parameter and the uniform decay.

## Motivation

The radial phase of the profile is `Φ + a X`, with `a` linear in the parameter. How does a key
vector of a shape field depend on `a`? This module gives an explicit formula. It serves the
instantiation of the extended certificate by shape data, a step of the cell layer
(question `unforced`): the smoothness in the parameter and the uniform decay both start from
it.

## The idea

The phase enters a key vector in two places. The phase factor `exp(i j Φ(|y|²))` is multiplied
by `movePhase j X a y = exp(i j a X(|y|²))`. The reduced components contain the phase slope
`2 r² Φ'(r²)`, which is affine in `a`, so the components at `a` are `(1 - a)` times those at
`0` plus `a` times those at `1`. With `movePhase(a) = movePhase(a - 1) · movePhase(1)`, the
key vector at `a` is `(1 - a) movePhase(a) v₀ + a movePhase(a - 1) v₁`.

## Main results

* **definition** `Breakdown.CellReduction.Instantiation.Internal.movePhase`: the factor
  `exp(i j a X(|y|²))`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.keyVector_moved`: if the phase of `P`
  and `moving` are radial phases, the key vector for `movedParams P moving a` is
  `(1 - a) movePhase(a)` times the key vector for `P` plus `a movePhase(a - 1)` times the key
  vector for `movedParams P moving 1`, for every key, amplitude, time and point.
* **all** `Breakdown.CellReduction.Instantiation.Internal.reducedComps_moved`: under the same
  hypotheses the reduced components at `a` are `(1 - a)` times those for `P` plus `a` times
  those for `movedParams P moving 1`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.keyPhase_moved`: the phase of a key
  for `movedParams P moving a` is the phase for `P` times `movePhase`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.phaseSlope_moved`: the phase slope
  for `movedParams P moving a` at `t` is the slope for `P` plus `a · 2 r² X'(r²)`, where `r` is
  the radius of the chart coordinate `t`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.movePhase_sub_one_mul`:
  `movePhase(a - 1) · movePhase(1) = movePhase(a)`.

There is 1 further lemma (a radial phase is differentiable at every `s ≥ 0`).

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstMovedParams`. The key vector, its
phase, the reduced components, the phase slope and `movedParams` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`.
`NavierStokes.Unforced.CellReduction.InstMovedDecay` and
`NavierStokes.Unforced.CellReduction.InstMovedSmooth` use `movePhase` and the formula for the
key vector.

## What stays open

Nothing: the identities are proved for all shape parameters whose phase is a radial phase.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

/-- The factor `movePhase j moving a y = exp(i j a moving(|y|²))`. The phase of a key with phase
index `j` is multiplied by it when `a moving` is added to the radial phase. -/
def movePhase (j : ℤ) (moving : ℝ → ℝ) (a : ℝ) (y : Space) : ℂ :=
  Complex.exp ((((j : ℝ) * a * moving (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I)

/-- `movePhase j moving (a - 1) y * movePhase j moving 1 y = movePhase j moving a y`. Here
`movePhase j moving a y = exp(i j a moving(|y|²))`. -/
theorem movePhase_sub_one_mul (j : ℤ) (moving : ℝ → ℝ) (a : ℝ) (y : Space) :
    movePhase j moving (a - 1) y * movePhase j moving 1 y = movePhase j moving a y := by
  unfold movePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem radialPhase_differentiableAt {f : ℝ → ℝ} (hf : IsRadialPhase f) {s : ℝ} (hs : 0 ≤ s) :
    DifferentiableAt ℝ f s := by
  obtain ⟨δ, hδ, h⟩ := hf.smooth
  exact (contDiffAt_of_contDiffOn_Ioi_neg h hδ hs).differentiableAt (by norm_num)

/-- If the phase of `P` and `moving` are radial phases, the phase slope for `movedParams P moving a`
at `t` is the slope for `P` plus `a · 2 r² moving'(r²)`. Here `r = chartRadius P t` is the radius of
the chart coordinate `t`, and `movedParams P moving a` is `P` with the radial phase
`P.radialPhase + a moving`. -/
theorem phaseSlope_moved (P : ShapeParams) (moving : ℝ → ℝ) (hP : IsRadialPhase P.radialPhase)
    (hm : IsRadialPhase moving) (a t : ℝ) :
    phaseSlope (movedParams P moving a) t =
      phaseSlope P t + a * (2 * chartRadius P t ^ 2 * deriv moving (chartRadius P t ^ 2)) := by
  have hs : 0 ≤ chartRadius P t ^ 2 := sq_nonneg _
  have d₁ := (radialPhase_differentiableAt hP hs).hasDerivAt
  have d₂ := (radialPhase_differentiableAt hm hs).hasDerivAt
  have hd : deriv (fun s => P.radialPhase s + a * moving s) (chartRadius P t ^ 2) =
      deriv P.radialPhase (chartRadius P t ^ 2) + a * deriv moving (chartRadius P t ^ 2) :=
    (d₁.add (d₂.const_mul a)).deriv
  show 2 * chartRadius P t ^ 2 * deriv (fun s => P.radialPhase s + a * moving s) (chartRadius P t ^ 2) = _
  rw [hd]
  unfold phaseSlope
  ring

/-- If the phase of `P` and `moving` are radial phases, the reduced components for
`movedParams P moving a` are affine in `a`. That is, `reducedComps (movedParams P moving a) κ A t x
c = (1 - a) reducedComps P κ A t x c + a reducedComps (movedParams P moving 1) κ A t x c`. Here
`movedParams P moving a` is `P` with the radial phase `P.radialPhase + a moving`. -/
theorem reducedComps_moved (P : ShapeParams) (moving : ℝ → ℝ) (hP : IsRadialPhase P.radialPhase)
    (hm : IsRadialPhase moving) (κ : FieldKey) (A : KeyAmp) (a t x : ℝ) (c : Fin 3) :
    reducedComps (movedParams P moving a) κ A t x c =
      ((1 - a : ℝ) : ℂ) * reducedComps P κ A t x c + (a : ℂ) * reducedComps (movedParams P moving 1) κ A t x c := by
  have ha := phaseSlope_moved P moving hP hm a t
  have h1 := phaseSlope_moved P moving hP hm 1 t
  have hs : ∀ b, streamValue (movedParams P moving b) A = streamValue P A := fun _ => rfl
  have hz : ∀ b, (movedParams P moving b).azimuthOrder = P.azimuthOrder := fun _ => rfl
  unfold reducedComps shiftedScale
  simp only [hs, hz, ha, h1]
  split_ifs <;> fin_cases c <;> simp <;> ring

/-- The phase of a key `κ` for `movedParams P moving a` is the phase for `P` times
`movePhase κ.phaseIndex moving a y`. Here `movePhase j moving a y = exp(i j a moving(|y|²))`, and
`movedParams P moving a` is `P` with the radial phase `P.radialPhase + a moving`. -/
theorem keyPhase_moved (P : ShapeParams) (moving : ℝ → ℝ) (κ : FieldKey) (a σ : ℝ) (y : Space) :
    keyPhase (movedParams P moving a) κ σ y = keyPhase P κ σ y * movePhase κ.phaseIndex moving a y := by
  unfold keyPhase movePhase
  rw [← Complex.exp_add]
  congr 1
  show (((2 * Real.pi * (labelTime κ.label : ℝ) * σ + (labelAzimuth P.azimuthOrder κ.label : ℝ) * pointAngle y +
      (κ.phaseIndex : ℝ) * (P.radialPhase (‖y‖ ^ 2) + a * moving (‖y‖ ^ 2)) : ℝ) : ℂ) * Complex.I) = _
  push_cast
  ring

/-- If the phase of `P` and `moving` are radial phases, the key vector for `movedParams P moving a`
is a combination of those for `P` and `movedParams P moving 1`. It is `(1 - a) movePhase(a)` times
the key vector for `P` plus `a movePhase(a - 1)` times the key vector for `movedParams P moving 1`,
for every key, amplitude, time and point. Here `movePhase(a)` stands for
`movePhase κ.phaseIndex moving a y`, the factor `exp(i κ.phaseIndex a moving(|y|²))`. -/
theorem keyVector_moved (P : ShapeParams) (moving : ℝ → ℝ) (hP : IsRadialPhase P.radialPhase)
    (hm : IsRadialPhase moving) (κ : FieldKey) (A : KeyAmp) (a σ : ℝ) (y : Space) :
    keyVector (movedParams P moving a) κ A σ y =
      (((1 - a : ℝ) : ℂ) * movePhase κ.phaseIndex moving a y) • keyVector P κ A σ y +
        ((a : ℂ) * movePhase κ.phaseIndex moving (a - 1) y) • keyVector (movedParams P moving 1) κ A σ y := by
  have hc : ∀ b, chartCoord (movedParams P moving b) y = chartCoord P y := fun _ => rfl
  funext i
  simp only [keyVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, keyPhase_moved,
    reducedComps_moved P moving hP hm κ A a]
  rw [← movePhase_sub_one_mul κ.phaseIndex moving a y]
  ring

theorem contDiff_movePhase (j : ℤ) {moving : ℝ → ℝ} (hm : IsRadialPhase moving) :
    ContDiff ℝ 1 (fun z : ℝ × Space => movePhase j moving z.1 z.2) := by
  obtain ⟨δ, hδ, h⟩ := hm.smooth
  have hX : ContDiff ℝ 1 (fun y : Space => moving (‖y‖ ^ 2)) :=
    (h.of_le (by norm_num)).comp_contDiff (contDiff_norm_sq ℝ)
      (fun y => Set.mem_Ioi.mpr (by have := sq_nonneg ‖y‖; linarith))
  unfold movePhase
  refine Complex.contDiff_exp.comp (ContDiff.mul ?_ contDiff_const)
  refine Complex.ofRealCLM.contDiff.comp ?_
  exact (contDiff_const.mul contDiff_fst).mul (hX.comp contDiff_snd)

end Internal

end Instantiation

end CellReduction

end Breakdown
