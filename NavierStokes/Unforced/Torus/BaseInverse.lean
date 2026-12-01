/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsInverse
import PDE.Analysis.Complex.Definitions
import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# The right inverse of the linearized sequence operator on the whole space

On `ℝ³` the linearized problem along a periodic orbit, cut into steps, is an operator `r3Op` on
bounded sequences of pieces, and the step data of the transfer theorem give it a right inverse.
`Breakdown.Periodic.baseInverse` says: if `StepDataStatement` and `SeqOpSpec` hold, then for every
orbit there are `k` steps per period, a weight `θ < 1` and a bounded `R` with `r3Op ∘ R = id`.
`NavierStokes.Unforced.Torus.Main` supplies it as the hypothesis `hBase` of
`Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The torus chain (question `unforced`) transfers a right inverse of the linearized problem from
`ℝ³` to the torus. Where does the right inverse on `ℝ³` come from? This module takes it from
the step data of the transfer theorem and writes it as an identity between operators on
bounded sequences of pieces, the proposition `Breakdown.Periodic.BaseInverse`.

## The idea

For an orbit `w` of period `P` the self-similar time is cut into `k` steps per period, each of
length `L = 1 - e^(-P/k)` in the rescaled time. The operator `r3Op` sends a pair `(e, z)`,
with `e` in a finite-dimensional space and `z = (zₙ)` a bounded sequence of pieces, to the
sequence `zₙ - 2 B(pₙ, zₙ) - Sₙ`, where `S₀ = G J e` and `Sₙ = θ⁻¹ G D zₙ₋₁(L)` for `n > 0`.
Here `pₙ` is the `n`-th piece of the orbit, `B` and `G` are the bilinear and the free piece
operators, and `D` is the dilation by `e^(-P/k)`. The step data of the transfer theorem
(`StepDataStatement`) give `k`, a weight `θ < 1`, a finite-dimensional subspace, a map `J`
into a given dense subspace and a bounded map `R` that solves these equations for every right
side. The three sequence operators act component by component as specified (`SeqOpSpec`), so
`r3Op ∘ R` is the identity.

## Main results

* **all** `Breakdown.Periodic.baseInverse`: for every framework on `Freq.X`, every isometry
  `ρ` that commutes with it, every orbit `w` of period `P`, every dense subspace `C'` and
  every `t₀ > 0` there are `k > 0`, `θ` with `e^(-P/(4k)) < θ < 1`, a finite-dimensional
  subspace `Vs`, a bounded `J` with values in `C'` and a bounded `R` such that
  `1 - e^(-P/k) ≤ t₀` and `r3Op`, at `J` restricted to `Vs` and at the pieces of the orbit,
  composed with `R` is the identity. Hypotheses: `StepDataStatement`, `SeqOpSpec`.

## Relations

`StepDataStatement` is proved by `Breakdown.stepData` from `Breakdown.dichotomyHolds`, and
`SeqOpSpec` by `Breakdown.Periodic.seqOpSpec`. The operators `Breakdown.Periodic.r3Op`,
`Breakdown.Periodic.r3Shift` and `Breakdown.Periodic.r3Seed` are defined in
`NavierStokes.Unforced.Torus.InverseDefs`. The result is the hypothesis `hBase` of
`Breakdown.Periodic.torusBlowup_of_parts`, supplied in `NavierStokes.Unforced.Torus.Main`.

The module uses the shared lemma `PDE.Analysis.lp_comp_eq_id_of_recurrence` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing: the theorem holds for every orbit of every framework on `Freq.X`, from two
propositions proved elsewhere.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

/-- If `StepDataStatement` and `SeqOpSpec` hold, `r3Op` on `ℝ³` has a bounded right inverse. In
full: for every orbit `w` of period `P` of a framework on `Freq.X`, every dense subspace `C'` and
every `t₀ > 0` there are `k > 0` with `1 - e^(-P/k) ≤ t₀`, `θ` with `e^(-P/(4k)) < θ < 1`, a
finite-dimensional subspace `Vs`, a bounded `J` with values in `C'` and a bounded `R` such that
`r3Op`, at `J` restricted to `Vs` and at the pieces of the orbit, composed with `R` is the identity.
The proof takes these data from `StepDataStatement` and applies
`PDE.Analysis.lp_comp_eq_id_of_recurrence`, since by `SeqOpSpec` the sequence operators act
component by component. -/
theorem baseInverse (hStep : StepDataStatement) (hS : SeqOpSpec) : BaseInverse := by
  intro F ρ hρ w P hw C' hC' t₀ ht₀
  have h0 := hStep Freq.X F ρ hρ w P hw C' hC' t₀ ht₀
  obtain ⟨k, θ, hk, hL, hθ, hθ1, hop, h1⟩ := h0
  obtain ⟨Vs, J, R, hfd, h3⟩ := h1
  obtain ⟨hJ, hRV, hR⟩ := h3
  let R₁ : R3Seq (MildFramework.stepLength P k) →L[ℝ] Vs :=
    ((ContinuousLinearMap.fst ℝ _ _).comp R).codRestrict Vs hRV
  let R' : R3Seq (MildFramework.stepLength P k) →L[ℝ] Vs × R3Seq (MildFramework.stepLength P k) :=
    R₁.prod ((ContinuousLinearMap.snd ℝ _ _).comp R)
  refine ⟨k, θ, Vs, J, R', hk, hL, hθ, hθ1, hfd, hJ, ?_⟩
  have hA := (hS (Piece Freq.X (MildFramework.stepLength P k)) (Piece Freq.X (MildFramework.stepLength P k))
    (fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (F.profilePiece w P k n))
    (1 / 4) (fun n => hop n) (by norm_num)).1
  have hB := ((hS (Piece Freq.X (MildFramework.stepLength P k)) (Piece Freq.X (MildFramework.stepLength P k))
    (fun _ => 0) ‖θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)‖ (fun _ => by simp) (norm_nonneg _)).2.2.1
    (fun _ => θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)) (fun _ => le_rfl)).1
  have hC := ((hS Vs (Piece Freq.X (MildFramework.stepLength P k)) (fun _ => 0) 0 (fun _ => by simp)
    le_rfl).2.2.2 ((F.stepFree P k).comp (J.comp Vs.subtypeL : Vs →L[ℝ] Freq.X))).1
  exact lp_comp_eq_id_of_recurrence (r3Shift F P k θ)
    (seqOp fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (F.profilePiece w P k n))
    (r3Seed F P k (J.comp Vs.subtypeL : Vs →L[ℝ] Freq.X)) R'
    (fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (F.profilePiece w P k n))
    (θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k))
    ((F.stepFree P k).comp (J.comp Vs.subtypeL : Vs →L[ℝ] Freq.X)) hA hB hC (fun g n => hR g n)

end Breakdown.Periodic
