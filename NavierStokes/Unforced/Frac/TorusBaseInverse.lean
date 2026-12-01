/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusInverse
public import NavierStokes.Unforced.Frac.ScaledStatements
import PDE.Analysis.Complex.Definitions
import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# The right inverse of the linearized problem on the whole space, in the form used on the torus

## Motivation

The torus chain starts from a bounded right inverse of the problem linearized at the pieces
of the orbit on `ℝ³`. The scaled transfer theorem provides the data of such an inverse, entry
by entry. Is this the right inverse of the operator `fracR3Op` on sequences of pieces? This
module proves it, the proposition `FracBaseInverse`. It serves the analogue with fractional
dissipation of the transfer of the right inverse (question `unforced`).

## The idea

The statement `ScaledStepDataStatement` gives, for an orbit and a dense subspace, a number of
steps `k`, a weight `θ`, a finite-dimensional subspace, a map `J` into the dense subspace
and a bounded map `R` on bounded sequences whose entries solve the linearized recursion
`zₙ - 2 B(fₙ, zₙ) - (seed or shifted previous entry) = gₙ`. The operator `fracR3Op` is the
identity minus a shift, a seed and a diagonal operator, each defined through `SeqOpSpec`.
A general lemma on operators on bounded sequences turns the entrywise equations into the
identity `fracR3Op ∘ R = 1`. The statement is applied with the exponents `κ = 1 - 3/(4α)`
and `1/(4α)`, which gives the two lower bounds for `θ`.

## Main results

* **all** `Breakdown.Periodic.fracBaseInverse`: for `α > 1`, if `ScaledStepDataStatement`
  and `SeqOpSpec` hold, then `FracBaseInverse α` holds: for every scaled framework on
  `Freq.X` with exponent `κ`, every orbit for a commuting isometry, every dense subspace
  and every `t₀ > 0` there are `k`, `θ`, a finite-dimensional subspace, `J` and a bounded
  right inverse of `fracR3Op` at the pieces of the orbit.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusInverse`;
`ScaledStepDataStatement` is in `NavierStokes.Unforced.Frac.ScaledStatements` and is proved
in the scaled transfer modules (`NavierStokes.Unforced.Frac.ScaledExports`).
`NavierStokes.Unforced.Frac.TorusBlowupExports` closes the theorem, and
`Breakdown.Periodic.fracTorusBlowup_of_parts` uses it with the span of test fields as the
dense subspace.

The module uses the shared lemmas `PDE.Analysis.lp_comp_eq_id_of_recurrence` of
`PDE.Analysis.LinearAlgebra.LinearMap`, and `Breakdown.dilExponent_pos` of
`NavierStokes.Unforced.Frac.StRealize`.

## What stays open

Nothing inside the module. The theorem is stated for an orbit of a framework; that an orbit
exists comes from a rotating profile.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

theorem fracBaseInverse (α : ℝ) (hα : 1 < α) (hStep : ScaledStepDataStatement) (hS : SeqOpSpec) :
    FracBaseInverse α := by
  intro F ρ hρ w P hw C' hC' t₀ ht₀
  have hκ₀ : (0 : ℝ) < 1 / (4 * α) := one_div_pos.2 (by linarith)
  have h0 := hStep Freq.X (dilExponent α) (dilExponent_pos hα) F ρ hρ w P hw C' hC' t₀ ht₀
    (1 / (4 * α)) hκ₀
  obtain ⟨k, θ, hk, hL, hθ, hθ₀, hθ1, hop, h1⟩ := h0
  obtain ⟨Vs, J, R, hfd, h3⟩ := h1
  obtain ⟨hJ, hRV, hR⟩ := h3
  let R₁ : R3Seq (MildFramework.stepLength P k) →L[ℝ] Vs :=
    ((ContinuousLinearMap.fst ℝ _ _).comp R).codRestrict Vs hRV
  let R' : R3Seq (MildFramework.stepLength P k) →L[ℝ] Vs × R3Seq (MildFramework.stepLength P k) :=
    R₁.prod ((ContinuousLinearMap.snd ℝ _ _).comp R)
  refine ⟨k, θ, Vs, J, R', hk, hL, hθ, hθ₀, hθ1, hfd, hJ, ?_⟩
  have hA := (hS (Piece Freq.X (MildFramework.stepLength P k)) (Piece Freq.X (MildFramework.stepLength P k))
    (fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (F.profilePiece w P k n))
    (1 / 4) (fun n => hop n) (by norm_num)).1
  have hB := ((hS (Piece Freq.X (MildFramework.stepLength P k)) (Piece Freq.X (MildFramework.stepLength P k))
    (fun _ => 0) ‖θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)‖ (fun _ => by simp) (norm_nonneg _)).2.2.1
    (fun _ => θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)) (fun _ => le_rfl)).1
  have hC := ((hS Vs (Piece Freq.X (MildFramework.stepLength P k)) (fun _ => 0) 0 (fun _ => by simp)
    le_rfl).2.2.2 ((F.stepFree P k).comp (J.comp Vs.subtypeL : Vs →L[ℝ] Freq.X))).1
  exact lp_comp_eq_id_of_recurrence (fracR3Shift F P k θ)
    (seqOp fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (F.profilePiece w P k n))
    (fracR3Seed F P k (J.comp Vs.subtypeL : Vs →L[ℝ] Freq.X)) R'
    (fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (F.profilePiece w P k n))
    (θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k))
    ((F.stepFree P k).comp (J.comp Vs.subtypeL : Vs →L[ℝ] Freq.X)) hA hB hC (fun g n => hR g n)

end Breakdown.Periodic
