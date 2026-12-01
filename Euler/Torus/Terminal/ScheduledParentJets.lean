/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledParentJets.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.CoefficientTimeBase
public import Euler.Torus.Terminal.ParentTime
public import Euler.Torus.Terminal.ScheduledStages

/-!
# The time derivatives of the parent on the time slab of a scheduled step

On the time slab of a scheduled step, the parent `U` and its residual have time derivatives bounded
with all their space derivatives.
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds`: if the parent
satisfies `StageTimeBounds q A (n+1)`, the space derivatives of order `m` of `∂ₜ^i U`, `i ≤ q+1`,
are at most `K m · μ^B μ^(5m)`, with `μ` the parent frequency. Those of the residual, for `i ≤ q`,
are at most `K m · λ^(-5/2) μ^(5m)` with `λ` the new frequency, and `μ ≥ 2` is assumed.
`Euler.Torus.Terminal.ScheduledParentCoefficients` and `TorusEuler.auxiliaryTerminalSmoothness` use
it.

## Motivation

Step `j` of the construction works on the time slab `[0, S_j]` of its child, which is shorter
than the slab on which its parent `U = U_{j-1}` lives. Which bounds do the time derivatives of the
parent and of its residual `R_U` satisfy there, with all their spatial derivatives? This is bound
(2.1) of the auxiliary note on terminal smoothness: a spatial derivative costs the factor
`Λ_U = μ⁵`, with `μ = λ_{j-1}`, the velocity is controlled through one time order more than the
residual, and the residual keeps its factor `λ_j^(-5/2)`. This module proves (2.1) for every step
of a scheduled construction. The bounds for the time derivatives of the coefficients of the step
start from it. The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

For one stage on its own slab the bounds are known from an earlier module. The hypothesis is the
bound of Lemma 1.3 of the note at the time order `q`. The projected momentum equation
`∂ₜU = -ℙ div(U ⊗ U) + R_U`, equation (7.5) of the paper, gives the time derivative of order
`q + 1` of the velocity from the derivatives through order `q` of `U` and `R_U`. All these time
derivatives have Fourier support in the band of the stage, so Bernstein's inequality (B.1) gives
their spatial derivatives. Here the result is moved to the scheduled construction. The parent of
step `n` is the stage `n + 1`, the slab of the child is inside the slab of the parent, and a time
derivative taken within the smaller closed interval agrees with the one taken within the larger
interval, at the end points too.

## Main results

* **family** `TorusEuler.ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds`: for
  all `q` and `A` there are `B ≥ A` and nonnegative constants `K m` such that, for every scheduled
  construction and every step `n` with `2 ≤ μ = λ_{n+1}` whose parent satisfies the time bounds
  `StageTimeBounds q A (n + 1)`, at every time of the slab `[0, S_{n+2}]` of the child, every
  point and every spatial order `m`: the derivatives of order `m` of `∂ₜ^i U` are at most
  `K m · μ^B · μ^(5 m)` for `i ≤ q + 1`, and those of `∂ₜ^i R_U` are at most
  `K m · λ_{n+2}^(-5/2) · μ^(5 m)` for `i ≤ q`.

## Relations

The theorem is a corollary of `TorusEuler.InductiveEulerStage.exists_terminalParentTime_bounds`
(`Euler.Torus.Terminal.ParentTime`), which is the same statement for one stage on its own slab.
The restriction to the smaller slab is `TorusEuler.slabTimeJet_eq_of_subset`, and the bounds are
written with `TorusEuler.TerminalMixedJetBound`. The hypothesis is
`TorusEuler.InductiveEulerStages.StageTimeBounds`. The theorem is used by
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentCoefficientTimeBounds` for the
coefficients along the flow. The proof of `TorusEuler.auxiliaryTerminalSmoothness` uses its bound
for the velocity of the parent again, in the passage from the profiles to Eulerian fields.

## What stays open

The time bounds of the parent, `StageTimeBounds q A (n + 1)`, are a hypothesis: they are the
hypothesis of the induction on the time order. The condition `2 ≤ μ` holds for every selected
step. The exponent `B` and the constants `K m` depend on `q` and `A` only; they are not computed.
-/

@[expose] public section

open Set

namespace TorusEuler.ScheduledEulerConstruction

/-- The exact selected parent gives the mixed-jet data for its child's coefficient
calculus. The velocity is needed through one more time order than the residual.

For all `q` and `A` there are `B ≥ A` and nonnegative constants `K m`, chosen before the schedule,
such that for every scheduled construction and every step `n`: if the frequency `μ = λ_{n+1}` of
the parent is at least `2` and the parent satisfies `StageTimeBounds q A (n + 1)`, then on the time
slab of the child, at every point and for every spatial order `m`, the derivatives of order `m`
of the time derivatives of the parent velocity of order at most `q + 1` are at most
`K m · μ^B · μ^(5 m)`, and those of the time derivatives of its residual of order at most `q` are
at most `K m · λ_{n+2}^(-5/2) · μ^(5 m)`. This is bound (2.1) of the auxiliary note.

The bounds for the coefficients of the step along the flow are derived from it. The proof applies
the same statement for one stage on its own slab and restricts the time derivatives to the
smaller slab of the child, on which they are the same. -/
theorem exists_scheduledParentMixedJetBounds (q A : ℕ) :
    ∃ (B : ℕ) (K : ℕ → ℝ), A ≤ B ∧ (∀ m, 0 ≤ K m) ∧
      ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (n : ℕ),
        2 ≤ P.frequency (n + 1) → c.construction.stages.StageTimeBounds q A (n + 1) →
        let T := c.construction.slab (n + 2)
        let μ := P.frequency (n + 1)
        let ν := P.frequency (n + 2)
        TerminalMixedJetBound 0 T (q + 1) 5 μ (μ ^ B) K (c.construction.tip n).parent.velocity ∧
          TerminalMixedJetBound 0 T q 5 μ (ν ^ (-(5 / 2) : ℝ)) K
            (c.construction.tip n).parent.residual := by
  obtain ⟨B, K, hB, hK, hBounds⟩ := InductiveEulerStage.exists_terminalParentTime_bounds q A
  refine ⟨B, K, hB, hK, ?_⟩
  intro P c n hμ hTime
  let parent := (c.construction.tip n).parent
  let S := c.construction.slab (n + 1)
  let T := c.construction.slab (n + 2)
  have hOld : S = P.slab (n + 1) (c.construction.tip n).activation := rfl
  have hLT : T < S := c.construction.slab_succ_lt (n + 1)
  have hT : 0 < T := (c.selectedStep n).selected.time_pos
  have hS : 0 < S := hT.trans hLT
  have hSub : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hLT.le
  obtain ⟨_, hU, hR⟩ := hBounds parent hS hμ
    (fun i hi t ht x => (hTime i hi t ht x).1)
    (fun i hi t ht x => (hTime i hi t ht x).2)
  constructor
  · intro i hi m t ht x
    have hEq : slabTimeJet 0 T i parent.velocity t = slabTimeJet 0 S i parent.velocity t :=
      funext (slabTimeJet_eq_of_subset (f := parent.velocity) hT hSub hS parent.smooth_velocity i ht)
    rw [hEq, hOld]
    simpa only [pow_add, mul_assoc] using hU i hi m t (hSub ht) x
  · intro i hi m t ht x
    have hEq : slabTimeJet 0 T i parent.residual t = slabTimeJet 0 S i parent.residual t :=
      funext (slabTimeJet_eq_of_subset hT hSub hS (parent.smooth_stage_residual hS) i ht)
    rw [hEq, hOld]
    exact (hR i hi m t (hSub ht) x).trans_eq (mul_right_comm _ _ _)

end TorusEuler.ScheduledEulerConstruction
