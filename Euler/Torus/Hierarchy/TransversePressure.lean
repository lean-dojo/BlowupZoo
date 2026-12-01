/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TransversePressure.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Linarith

/-!
# The pressure of the transverse equation at one point

## Motivation

In the transverse equation `Vₜ + M V + κ ∂ₛ𝗽 = f`, `κ·V = 0`, of Section 5.4 of the paper, which
pressure keeps the velocity perpendicular to the wave vector? The paper answers with the
identity (5.16), `|κ|² ∂ₛ𝗽 = κ·f - 2 κ·M V`. This module proves that identity at one time, label
and phase. It is the reason why the transverse equation is the linear ordinary differential
equation (5.17), which every oscillatory corrector of the expansion solves in each step of the
proof of Theorem 1.1.

## The idea

Differentiate the constraint `κ·V = 0` in time. The wave vector satisfies `κₜ = -Mᵀκ`, and the
velocity satisfies `Vₜ = f - M V - (∂ₛ𝗽) κ`. So the derivative of `κ·V` is
`-(Mᵀκ)·V + κ·f - κ·M V - (∂ₛ𝗽) |κ|²`, and `(Mᵀκ)·V = κ·M V`. Setting it to zero gives the
identity.

## Main results

* **lemma** `TorusEuler.transversePressureIdentity`: in a real Hilbert space, let `κ` and `V` be
  curves that are differentiable at a time `t` with `κ'(t) = -Mᵀκ(t)` and
  `V'(t) = f - M V(t) - p_s κ(t)` for a bounded operator `M`, a vector `f` and a number `p_s`. If
  `κ·V` has derivative zero at `t`, then `|κ(t)|² p_s = κ(t)·f - 2 κ(t)·M V(t)`.

## Relations

The lemma uses only Mathlib. No other module of the library applies it: the solve of the
transverse equation goes in the opposite direction. It defines the phase derivative of the
pressure by the right side of the identity (`TorusEuler.oscillatoryPressureSlope` in
`Euler.Torus.Hierarchy.OscillatoryHierarchySolve`) and proves that the solution of (5.17) stays
perpendicular to `κ` (`TorusEuler.oscillatory_transverse_of_initial`). The lemma records the
computation by which the paper finds (5.16).

## What stays open

The derivatives are two-sided, at an interior time. At an end of a closed interval of times the
identity follows by continuity, which this module does not carry out. That the derivative of
`κ·V` vanishes is a hypothesis; it holds when `κ·V = 0` on an interval around `t`. The statement
is about one time, one label and one phase, and says nothing about the dependence on them.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

/-- The pointwise pressure identity in §5.4, equation (5.16). In a real Hilbert space, let the
curves `κ` and `V` be differentiable at `t` with `κ'(t) = -Mᵀκ(t)` and
`V'(t) = f - M V(t) - p_s κ(t)`, for a bounded operator `M`, a vector `f` and a number `p_s`, and
let `r ↦ κ(r)·V(r)` have derivative zero at `t`. Then `|κ(t)|² p_s = κ(t)·f - 2 κ(t)·M V(t)`. With
`p_s` the phase derivative of the pressure this determines the pressure of the transverse
equation, and it is why that equation is a linear ordinary differential equation at each label
and phase. The proof differentiates the inner product and uses `(Mᵀκ)·V = κ·M V`. -/
theorem transversePressureIdentity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {κ V : ℝ → E} {t : ℝ} (M : E →L[ℝ] E) (f : E) (p_s : ℝ)
    (hκ : HasDerivAt κ (-(M.adjoint (κ t))) t)
    (hV : HasDerivAt V (f - M (V t) - p_s • κ t) t)
    (hperp : HasDerivAt (fun r => ⟪κ r, V r⟫_ℝ) 0 t) :
    ‖κ t‖ ^ 2 * p_s = ⟪κ t, f⟫_ℝ - 2 * ⟪κ t, M (V t)⟫_ℝ := by
  have h := (hκ.inner ℝ hV).unique hperp
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_neg_left, M.adjoint_inner_left, mul_comm p_s (‖κ t‖ ^ 2)] at h
  linarith only [h]

end TorusEuler
