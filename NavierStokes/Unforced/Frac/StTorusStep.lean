/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.TorusHeat
public import NavierStokes.Unforced.Frac.TorusKernel
public import NavierStokes.Unforced.Frac.TorusKernelBound
public import NavierStokes.Unforced.Torus.StatementsSteps
public import NavierStokes.Unforced.Frac.StRealize
public import PDE.Analysis.Complex.Definitions

/-!
# The frame of one time step on the torus for the fractional equation, and the gluing statements

## Motivation

The solution on the torus is built on the steps `[T - Tλⁿ, T - Tλⁿ⁺¹]` of a geometric
subdivision of `[0, T)`, each rescaled to the interval `[0, 1 - λ]`. In which abstract frame
does a rescaled step live, and what turns the pieces into one mild solution whose norm is
unbounded? This module builds the frame and states the two gluing propositions. It serves
the analogue with fractional dissipation of the gluing step of the torus chain
(question `unforced`).

## The idea

On a step of scale `μ` the rescaled heat flow is `G(μt)` and the rescaled bilinear term is
`μ^(3/(4α)) B(μτ)`. With the bound `‖B(τ)‖ ≤ C τ^(-3/(4α))` this pair satisfies the axioms of
`HeatBilinear`, the heat and bilinear part of the abstract framework: the factor
`μ^(3/(4α))` cancels the scale in the bound, and `τ^(-3/(4α)) ≤ τ^(-3/4)` for `τ ≤ 1` since
`α > 1`. The constant `C` is fixed by choice from the proof of the bound. The glued curve
takes, on step `n`, the piece `uₙ` at the rescaled time, multiplied by `(Tλⁿ)^(-κ)` with
`κ = 1 - 3/(4α)`. If each piece is mild in its frame and the start of piece `n+1` is `λ^κ`
times the end of piece `n`, the glued curve is a mild solution on `[0, T)`. If the pieces
are bounded below up to a perturbation `θⁿ zₙ`, the factor `(Tλⁿ)^(-κ)` makes the norm
unbounded.

## Main results

* **definition** `Breakdown.Periodic.fracStepCK`: for `α > 1`, a constant chosen from
  `fracTorusKernelSharpBound_of`.
* **all** `Breakdown.Periodic.fracStepCK_spec`: for every `α > 1` the constant is positive
  and `‖fracTorusKernel α τ‖ ≤ fracStepCK α τ^(-3/(4α))` for `0 < τ ≤ 1`.
* **construction** `Breakdown.Periodic.fracStepFrame`: for `α > 1` and `0 < μ ≤ 1`, the
  structure `HeatBilinear V` with `G(t) = fracTorusHeat α (μt)`,
  `K(τ) = μ^(3/(4α)) fracTorusKernel α (μτ)` and the constant `fracStepCK α`.
* **definition** `Breakdown.Periodic.fracGluePieces`: the glued curve described above.
* **definition** `Breakdown.Periodic.FracGlueMild`: for `0 < T ≤ 1` and `0 < λ < 1`, if every
  piece is mild on `[0, 1 - λ]` in the frame of its step and the pieces are linked by `λ^κ`,
  then the glued curve is a mild solution on `[0, T)` and is given on step `n` by
  `(Tλⁿ)^(-κ) uₙ(s)` at the time `T - Tλⁿ + Tλⁿ s`.
* **definition** `Breakdown.Periodic.FracGlueUnbounded`: if `uₙ = ubₙ + θⁿ zₙ` with
  `0 < θ < 1`, `‖ubₙ(s)‖ ≥ c₀ > 0` and `‖zₙ‖ ≤ Z`, then the norm of the glued curve is not
  bounded on `[0, T)`.

## Relations

The frame uses `Breakdown.Periodic.fracTorusHeatAlgebra`,
`Breakdown.Periodic.fracTorusKernelAlgebra` and
`Breakdown.Periodic.fracTorusKernelSharpBound_of`, so the module imports the proof modules
`NavierStokes.Unforced.Frac.TorusHeat`, `NavierStokes.Unforced.Frac.TorusKernel` and
`NavierStokes.Unforced.Frac.TorusKernelBound`. Step scales and pieces are those of
`NavierStokes.Unforced.Torus.StatementsSteps`. The two propositions are proved in
`NavierStokes.Unforced.Frac.TorusGlue` and `NavierStokes.Unforced.Frac.TorusGlueUnbounded`
(`Breakdown.Periodic.fracGlueUnbounded`), and `NavierStokes.Unforced.Frac.StTorusInverse`
uses the frame in the operators on sequences of pieces.

## What stays open

The frame is constructed for every `α > 1` without further hypotheses. The two gluing
propositions are only stated here.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

def fracStepCK (α : ℝ) (hα : 1 < α) : ℝ :=
  (fracTorusKernelSharpBound_of α hα (fracTorusKernelAlgebra α hα.le (fracTorusHeatAlgebra α))).choose

theorem fracStepCK_spec (α : ℝ) (hα : 1 < α) : 0 < fracStepCK α hα ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ‖fracTorusKernel α τ‖ ≤ fracStepCK α hα * τ ^ (-(3 / (4 * α))) :=
  (fracTorusKernelSharpBound_of α hα (fracTorusKernelAlgebra α hα.le (fracTorusHeatAlgebra α))).choose_spec

def fracStepFrame (α : ℝ) (hα : 1 < α) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) : HeatBilinear V where
  G t := fracTorusHeat α (μ * t)
  G_zero := by
    show fracTorusHeat α (μ * 0) = ContinuousLinearMap.id ℝ V
    rw [mul_zero]
    exact (fracTorusHeatAlgebra α).2.1
  G_add := by
    intro s t hs ht
    show fracTorusHeat α (μ * (s + t)) = (fracTorusHeat α (μ * s)).comp (fracTorusHeat α (μ * t))
    rw [mul_add]
    exact (fracTorusHeatAlgebra α).2.2.1 _ _ (mul_nonneg hμ.le hs) (mul_nonneg hμ.le ht)
  G_norm := fun t _ => (fracTorusHeatAlgebra α).2.2.2.1 (μ * t)
  G_cont := by
    intro x
    exact (((fracTorusHeatAlgebra α).2.2.2.2.2 x).comp (continuous_const.mul continuous_id)).continuousOn
  K τ := (μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * τ)
  K_symm := by
    intro τ u v
    show ((μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * τ)) u v =
      ((μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * τ)) v u
    simp only [smul_apply]
    rw [(fracTorusKernelAlgebra α hα.le (fracTorusHeatAlgebra α)).2.1]
  CK := fracStepCK α hα
  K_bound := by
    intro τ hτ hτ1
    have hS := fracStepCK_spec α hα
    have hb := hS.2 (μ * τ) (mul_pos hμ hτ) ((mul_le_of_le_one_left hτ.le hμ1).trans hτ1)
    have hc : 0 ≤ μ ^ (3 / (4 * α)) := Real.rpow_nonneg hμ.le _
    have hα0 : 0 < α := by linarith
    have e : μ ^ (3 / (4 * α)) * (μ * τ) ^ (-(3 / (4 * α))) = τ ^ (-(3 / (4 * α))) := by
      rw [Real.mul_rpow hμ.le hτ.le, ← mul_assoc, ← Real.rpow_add hμ]
      simp
    have hexp : τ ^ (-(3 / (4 * α))) ≤ τ ^ (-(3 / 4 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge hτ hτ1
      have : 3 / (4 * α) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    show ‖(μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * τ)‖ ≤ fracStepCK α hα * τ ^ (-(3 / 4 : ℝ))
    rw [norm_smul, Real.norm_of_nonneg hc]
    calc μ ^ (3 / (4 * α)) * ‖fracTorusKernel α (μ * τ)‖
        ≤ μ ^ (3 / (4 * α)) * (fracStepCK α hα * (μ * τ) ^ (-(3 / (4 * α)))) :=
          mul_le_mul_of_nonneg_left hb hc
      _ = fracStepCK α hα * (μ ^ (3 / (4 * α)) * (μ * τ) ^ (-(3 / (4 * α)))) := by ring
      _ = fracStepCK α hα * τ ^ (-(3 / (4 * α))) := by rw [e]
      _ ≤ fracStepCK α hα * τ ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hexp hS.1.le
  K_cont := by
    intro u v
    show ContinuousOn (fun τ => ((μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * τ)) u v) (Ioi 0)
    simp only [smul_apply]
    exact (((fracTorusKernelAlgebra α hα.le (fracTorusHeatAlgebra α)).2.2.1 u v).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun τ hτ => mem_Ioi.mpr (mul_pos hμ (mem_Ioi.mp hτ)))).const_smul (μ ^ (3 / (4 * α)))
  K_shift := by
    intro s τ hs hτ u v
    show fracTorusHeat α (μ * s) (((μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * τ)) u v) =
      ((μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * (s + τ))) u v
    simp only [smul_apply, ContinuousLinearMap.map_smul]
    rw [(fracTorusKernelAlgebra α hα.le (fracTorusHeatAlgebra α)).2.2.2 _ _ (mul_nonneg hμ.le hs)
      (mul_pos hμ hτ), mul_add]

def fracGluePieces (α T lam : ℝ) (u : ℕ → Piece V (1 - lam)) (t : ℝ) : V :=
  (stepScale T lam (stepNumber T lam t)) ^ (-dilExponent α) •
    extendPiece (u (stepNumber T lam t))
      ((t - stepStart T lam (stepNumber T lam t)) / stepScale T lam (stepNumber T lam t))

def FracGlueMild (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (T lam : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam < 1)
    (u : ℕ → Piece V (1 - lam)),
    (∀ n, (fracStepFrame α hα (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1.le n)).IsMildOnIcc
        (extendPiece (u n)) 0 (1 - lam)) →
    (∀ n, extendPiece (u (n + 1)) 0 = lam ^ dilExponent α • pieceEnd (1 - lam) (u n)) →
    IsFracTorusMildOn α (fracGluePieces α T lam u) 0 T ∧
      ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) (1 - lam),
        fracGluePieces α T lam u (stepStart T lam n + stepScale T lam n * s) =
          (stepScale T lam n) ^ (-dilExponent α) • extendPiece (u n) s

def FracGlueUnbounded (α : ℝ) : Prop :=
  ∀ (T lam θ c₀ Z : ℝ) (u ub : ℕ → Piece V (1 - lam)) (z : ℕ → Piece V (1 - lam)),
    0 < T → 0 < lam → lam < 1 → 0 < θ → θ < 1 → 0 < c₀ →
    (∀ n, ∀ s : Icc (0 : ℝ) (1 - lam), c₀ ≤ ‖ub n s‖) → (∀ n, ‖z n‖ ≤ Z) →
    (∀ n, u n = ub n + θ ^ n • z n) →
    ¬ BddAbove ((fun t => ‖fracGluePieces α T lam u t‖) '' Ico 0 T)

end Breakdown.Periodic
