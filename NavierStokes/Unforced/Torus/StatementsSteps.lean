/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.Basic
public import NavierStokes.Unforced.Torus.StatementsAnalysis
public import NavierStokes.Unforced.Transfer.StatementsDefs
public import PDE.Analysis.Complex.Definitions

/-!
# The steps of self-similar time on the torus: rescaled frames, gluing, perturbation

The torus has no exact scaling, so the mild equation changes from step to step: at the scale `μ` the
rescaled unknown solves it with the heat flow `heat (μ s)` and the kernel `μ^(3/4) kernel (μ τ)`.
The central definition is `Breakdown.Periodic.stepFrame`, this pair as a frame on `V` for
`0 < μ ≤ 1` under `KernelSharpBound`, with one constant for all `μ`. Step `n` has the scale `T λⁿ`,
and the propositions `GlueMild`, `SeqPerturbation` and `GlueUnbounded` on gluing and perturbing
pieces are hypotheses of `Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The torus has no exact scaling, so the mild equation changes from step to step when it is
written in self-similar variables. This module defines the equation of each step and states
how pieces are perturbed and glued (question `unforced`), for the chain `torus`.

## The idea

On a step of scale `μ` the rescaled unknown `μ^(1/4) u(t₀ + μ s)` solves the mild equation
with the heat flow `heat (μ s)` and the kernel `μ^(3/4) kernel (μ τ)`. Under the kernel bound
this pair is a frame in the sense of the transfer theorem, with the same constant for all
`μ ≤ 1`. The step `n` has the scale `T λⁿ` and starts at `T - T λⁿ`. Pieces that solve the
equations of their steps and whose ends match up to the factor `λ^(1/4)` are glued into one
mild solution on `[0, T)`. The perturbation statement is abstract: approximate pieces with
small residuals and a bounded right inverse of the linearized sequence problem give exact
pieces nearby. If the approximate pieces are bounded below, the glued solution is unbounded,
because of the factor `(T λⁿ)^(-1/4)`.

## Main results

* **definition** `Breakdown.Periodic.stepFrame`: for `0 < μ ≤ 1` and under `KernelSharpBound`,
  the frame on `V` with `G t = heat (μ t)` and `K τ = μ^(3/4) kernel (μ τ)`.
* **definition** `Breakdown.Periodic.stepScale`, `Breakdown.Periodic.stepStart`,
  `Breakdown.Periodic.stepNumber`: the scale `T λⁿ`, the start `T - T λⁿ`, and the index of
  the step that contains a time `t`.
* **all** `Breakdown.Periodic.stepScale_pos`, `Breakdown.Periodic.stepScale_le_one`: the scale
  is positive for `T, λ > 0` and at most one for `T ≤ 1` and `0 < λ ≤ 1`.
* **definition** `Breakdown.Periodic.gluePieces`: the curve on `[0, T)` that on the step `n`
  is `(T λⁿ)^(-1/4)` times the piece `n` at the rescaled time.
* **definition** `Breakdown.Periodic.GlueMild`: if each piece is a mild solution of its frame
  on `[0, 1 - λ]` and the start of the piece `n + 1` is `λ^(1/4)` times the end of the piece
  `n`, the glued curve is a mild solution on `[0, T)` and has the stated form on each step.
* **definition** `Breakdown.Periodic.SeqPerturbation`: for frames `H n` on a Banach space,
  approximate pieces with residuals at most `θⁿ ρ`, matching ends, a right inverse `R` of the
  linearized sequence problem and `64 ‖R‖² CK L^(1/4) (ρ + ‖ξ‖) ≤ 1`, there are a parameter
  `e` and corrections `z n` of size at most `2 ‖R‖ (ρ + ‖ξ‖)` such that the pieces plus
  `θⁿ z n` are mild solutions with matching ends and the first correction starts at
  `ξ + J e`.
* **definition** `Breakdown.Periodic.GlueUnbounded`: if the pieces are `ub n + θⁿ z n` with
  `‖ub n s‖ ≥ c₀ > 0` and `‖z n‖ ≤ Z`, the glued curve is not bounded on `[0, T)`.
* **general lemma** `Breakdown.norm_torusShift_entry`, `Breakdown.Periodic.stepStart_succ`, in the
  last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.HeatBilinear` and the pieces of
`NavierStokes.Unforced.Transfer.StatementsDefs` and `Breakdown.Periodic.KernelSharpBound` of
`NavierStokes.Unforced.Torus.StatementsAnalysis`. The propositions are proved by
`Breakdown.Periodic.glueMild`, `Breakdown.Periodic.seqPerturbation` and
`Breakdown.Periodic.glueUnbounded`, and they are hypotheses of
`Breakdown.Periodic.torusBlowup_of_parts`.

## What stays open

The frame is defined under the hypothesis `KernelSharpBound`, which
`NavierStokes.Unforced.Torus.KernelBound` proves. The three propositions are only stated here.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

/-- For `0 < μ ≤ 1` and under `KernelSharpBound`, the frame on `V` with `G t = heat (μ t)` and
`K τ = μ^(3/4) kernel (μ τ)`. -/
def stepFrame (hK : KernelSharpBound) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) : HeatBilinear V where
  G t := heat (μ * t)
  G_zero := by
    show heat (μ * 0) = ContinuousLinearMap.id ℝ V
    rw [mul_zero, heat_zero]
  G_add := by
    intro s t hs ht
    show heat (μ * (s + t)) = (heat (μ * s)).comp (heat (μ * t))
    rw [mul_add]
    exact heat_add _ _ (mul_nonneg hμ.le hs) (mul_nonneg hμ.le ht)
  G_norm := fun t _ => norm_heat_le (μ * t)
  G_cont := by
    intro x
    exact (heat_continuousOn x).comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mem_Ici.mpr (mul_nonneg hμ.le (mem_Ici.mp ht)))
  K τ := (μ ^ (3 / 4 : ℝ)) • kernel (μ * τ)
  K_symm := by
    intro τ u v
    show ((μ ^ (3 / 4 : ℝ)) • kernel (μ * τ)) u v = ((μ ^ (3 / 4 : ℝ)) • kernel (μ * τ)) v u
    simp only [smul_apply]
    rw [kernel_symm]
  CK := hK.choose
  K_bound := by
    intro τ hτ hτ1
    show ‖(μ ^ (3 / 4 : ℝ)) • kernel (μ * τ)‖ ≤ hK.choose * τ ^ (-(3 / 4 : ℝ))
    have hb := hK.choose_spec.2 (μ * τ) (mul_pos hμ hτ)
      ((mul_le_of_le_one_left hτ.le hμ1).trans hτ1)
    have hc : 0 ≤ μ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hμ.le _
    have e : μ ^ (3 / 4 : ℝ) * (μ * τ) ^ (-(3 / 4 : ℝ)) = τ ^ (-(3 / 4 : ℝ)) := by
      rw [Real.mul_rpow hμ.le hτ.le, ← mul_assoc, ← Real.rpow_add hμ]
      norm_num
    rw [norm_smul, Real.norm_of_nonneg hc]
    calc μ ^ (3 / 4 : ℝ) * ‖kernel (μ * τ)‖
        ≤ μ ^ (3 / 4 : ℝ) * (hK.choose * (μ * τ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb hc
      _ = hK.choose * (μ ^ (3 / 4 : ℝ) * (μ * τ) ^ (-(3 / 4 : ℝ))) := by ring
      _ = hK.choose * τ ^ (-(3 / 4 : ℝ)) := by rw [e]
  K_cont := by
    intro u v
    show ContinuousOn (fun τ => ((μ ^ (3 / 4 : ℝ)) • kernel (μ * τ)) u v) (Ioi 0)
    simp only [smul_apply]
    exact ((kernel_continuousOn u v).comp (continuous_const.mul continuous_id).continuousOn
      (fun τ hτ => mem_Ioi.mpr (mul_pos hμ (mem_Ioi.mp hτ)))).const_smul (μ ^ (3 / 4 : ℝ))
  K_shift := by
    intro s τ hs hτ u v
    show heat (μ * s) (((μ ^ (3 / 4 : ℝ)) • kernel (μ * τ)) u v) =
      ((μ ^ (3 / 4 : ℝ)) • kernel (μ * (s + τ))) u v
    simp only [smul_apply, ContinuousLinearMap.map_smul]
    rw [heat_kernel _ _ (mul_nonneg hμ.le hs) (mul_pos hμ hτ), mul_add]

def stepScale (T lam : ℝ) (n : ℕ) : ℝ := T * lam ^ n

theorem stepScale_pos {T lam : ℝ} (hT : 0 < T) (hl : 0 < lam) (n : ℕ) : 0 < stepScale T lam n :=
  mul_pos hT (pow_pos hl n)

theorem stepScale_le_one {T lam : ℝ} (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (n : ℕ) :
    stepScale T lam n ≤ 1 :=
  (mul_le_of_le_one_left (pow_nonneg hl.le n) hT1).trans (pow_le_one₀ hl.le hl1)

def stepStart (T lam : ℝ) (n : ℕ) : ℝ := T - stepScale T lam n

def stepNumber (T lam t : ℝ) : ℕ := ⌊Real.log ((T - t) / T) / Real.log lam⌋₊

/-- The curve on `[0, T)` that on the step `n` is `(T * lam ^ n) ^ (-1/4)` times the piece `u n` at
the rescaled time `(t - stepStart T lam n) / stepScale T lam n`. The step of the time `t` is
`n = stepNumber T lam t`. -/
def gluePieces (T lam : ℝ) (u : ℕ → Piece V (1 - lam)) (t : ℝ) : V :=
  (stepScale T lam (stepNumber T lam t)) ^ (-(1 / 4 : ℝ)) •
    extendPiece (u (stepNumber T lam t))
      ((t - stepStart T lam (stepNumber T lam t)) / stepScale T lam (stepNumber T lam t))

/-- The proposition that pieces which solve the mild equations of their steps, with matching ends,
glue into a mild solution on `[0, T)`. Assume `KernelSharpBound`, `0 < T ≤ 1`, `0 < lam < 1`, each
`u n` a mild solution on `[0, 1 - lam]` of `stepFrame` at the scale `μₙ = stepScale T lam n`, and
`u (n + 1)` starting at `lam^(1/4)` times the end of `u n`. Then `gluePieces T lam u` is a mild
solution on `[0, T)`, and at `stepStart T lam n + μₙ s` with `s` in `[0, 1 - lam]` it is
`μₙ^(-1/4) • extendPiece (u n) s`. -/
def GlueMild : Prop :=
  ∀ (hK : KernelSharpBound) (T lam : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam < 1)
    (u : ℕ → Piece V (1 - lam)),
    (∀ n, (stepFrame hK (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1.le n)).IsMildOnIcc
        (extendPiece (u n)) 0 (1 - lam)) →
    (∀ n, extendPiece (u (n + 1)) 0 = lam ^ (1 / 4 : ℝ) • pieceEnd (1 - lam) (u n)) →
    IsMildOn (gluePieces T lam u) 0 T ∧
      ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) (1 - lam),
        gluePieces T lam u (stepStart T lam n + stepScale T lam n * s) =
          (stepScale T lam n) ^ (-(1 / 4 : ℝ)) • extendPiece (u n) s

/-- The proposition that approximate pieces with small residuals and a right inverse `R` of the
linearized sequence problem give exact pieces nearby. For frames `H n` on a Banach space with
`(H n).CK ≤ CK`, `0 < L ≤ 1`, `0 < θ < 1`, pieces `ub n` with matching ends and residuals at most
`θⁿ ρ`, assume `64 ‖R‖² CK L^(1/4) (ρ + ‖ξ‖) ≤ 1`. Then there are `e` and corrections `z n`, all of
norm at most `2 ‖R‖ (ρ + ‖ξ‖)`, such that the pieces `ub n + θⁿ z n` are mild solutions with
matching ends and `z 0` starts at `ξ + J e`. -/
def SeqPerturbation : Prop :=
  ∀ (X E : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : ℕ → HeatBilinear X) (L θ c CK M ρ : ℝ) (ub res : ℕ → Piece X L) (J : E →L[ℝ] X)
    (R : lp (fun _ : ℕ => Piece X L) ∞ →L[ℝ] E × lp (fun _ : ℕ => Piece X L) ∞) (ξ : X),
    0 < L → L ≤ 1 → 0 < θ → θ < 1 → 0 ≤ CK → (∀ n, (H n).CK ≤ CK) → (∀ n, ‖ub n‖ ≤ M) →
    (∀ n, extendPiece (ub (n + 1)) 0 = c • pieceEnd L (ub n)) →
    (∀ n, ub n = (H n).pieceFree L (extendPiece (ub n) 0) + (H n).pieceBil L (ub n) (ub n) + res n) →
    (∀ n, ‖res n‖ ≤ θ ^ n * ρ) →
    (∀ g n, (R g).2 n - (2 : ℝ) • (H n).pieceBil L (ub n) ((R g).2 n) -
      (if n = 0 then (H 0).pieceFree L (J (R g).1)
        else (c / θ) • (H n).pieceFree L (pieceEnd L ((R g).2 (n - 1)))) = g n) →
    64 * ‖R‖ ^ 2 * CK * L ^ (1 / 4 : ℝ) * (ρ + ‖ξ‖) ≤ 1 →
    ∃ (e : E) (z : ℕ → Piece X L),
      (∀ n, ‖z n‖ ≤ 2 * ‖R‖ * (ρ + ‖ξ‖)) ∧ ‖e‖ ≤ 2 * ‖R‖ * (ρ + ‖ξ‖) ∧
      (∀ n, (H n).IsMildOnIcc (extendPiece (ub n + θ ^ n • z n)) 0 L) ∧
      extendPiece (z 0) 0 = ξ + J e ∧
      ∀ n, extendPiece (ub (n + 1) + θ ^ (n + 1) • z (n + 1)) 0 = c • pieceEnd L (ub n + θ ^ n • z n)

/-- The proposition that the glued curve of pieces that are bounded below is not bounded on
`[0, T)`. For `T > 0`, `0 < lam < 1`, `0 < θ < 1` and pieces `u n = ub n + θ ^ n • z n` with
`‖ub n s‖ ≥ c₀ > 0` and `‖z n‖ ≤ Z`, the norm of `gluePieces T lam u` is not bounded above on
`[0, T)`. -/
def GlueUnbounded : Prop :=
  ∀ (T lam θ c₀ Z : ℝ) (u ub : ℕ → Piece V (1 - lam)) (z : ℕ → Piece V (1 - lam)),
    0 < T → 0 < lam → lam < 1 → 0 < θ → θ < 1 → 0 < c₀ →
    (∀ n, ∀ s : Icc (0 : ℝ) (1 - lam), c₀ ≤ ‖ub n s‖) → (∀ n, ‖z n‖ ≤ Z) →
    (∀ n, u n = ub n + θ ^ n • z n) →
    ¬ BddAbove ((fun t => ‖gluePieces T lam u t‖) '' Ico 0 T)

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- For a frame `H : HeatBilinear Periodic.V`, a real `L` and `0 ≤ c`,
`‖c • (H.pieceFree L).comp (pieceEnd L)‖ ≤ c`. Both `H.pieceFree L` and `pieceEnd L` have
norm at most one. -/
theorem norm_torusShift_entry (H : HeatBilinear Periodic.V) (L c : ℝ) (hc : 0 ≤ c) :
    ‖c • (H.pieceFree L).comp (pieceEnd L)‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg hc]
  refine mul_le_of_le_one_right hc ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_pieceFree_le H L)).trans (pieceEnd_norm_le L)

end Breakdown

namespace Breakdown.Periodic

open MeasureTheory Set Real Filter Topology in
open scoped ContDiff in
/-- For all real `T`, `lam` and every `n`,
`stepStart T lam (n + 1) = stepStart T lam n + stepScale T lam n * (1 - lam)`. -/
theorem stepStart_succ (T lam : ℝ) (n : ℕ) :
    stepStart T lam (n + 1) = stepStart T lam n + stepScale T lam n * (1 - lam) := by
  simp only [stepStart, stepScale, pow_succ]
  ring

end Breakdown.Periodic
