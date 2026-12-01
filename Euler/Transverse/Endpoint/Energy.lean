/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Primitive.Initial
public import Euler.Analysis.Energy.Coercivity.DirichletEndpointReduction
public import Euler.Transverse.Variational.Inverse
public import Euler.Transverse.Variational.Operator

/-!
# The endpoint energy of the stationary transverse problem

The action `∫ (|η_t|² - H η · η) dt` of §4.2 on initial-zero Bochner H¹ paths, written in terms of
the velocity `u = η_t`. Given a trial path with prescribed terminal value, the zero-endpoint
correction is solved in the closed space of transverse derivatives of (3.27). The resulting
endpoint map `Λ` is symmetric and positive, and minimality bounds its norm by the trial energy.

## Main definitions

* `energyOperator`: the energy form `⟪u, v⟫ - ⟪H J u, J v⟫`, `J` the initial-zero primitive.
* `endpointDerivative`, `endpointDisplacement`: the velocity and the stationary path with the
  terminal value of a trial.
* `dirichletToNeumann`: the endpoint map `Λ`.

## Main results

* `energyOperator_coercive`: coercivity under `⟪H x, x⟫ ≤ K ‖x‖²` and `K T² / 2 ≤ 1 / 2`.
* `endpointDerivative_weak`: the stationary weak equation.
* `dirichletToNeumann_positive`, `dirichletToNeumann_norm_le`: positivity of `Λ` and the bound by
  the trial energy.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.2.
-/

public section

noncomputable section


namespace Euler.TransverseEndpointEnergy

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.InitialTimePrimitive Euler.TransverseVariationalInverse
  Euler.DirichletEndpointReduction

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

variable (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E)
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))

/-- The kinetic-minus-potential form `⟪u, v⟫ - ⟪H J u, J v⟫` on velocities of initial-zero H¹
paths, where `J` is the initial-zero primitive. -/
@[expose] def energyOperator : TimeLp T E →L[ℝ] TimeLp T E :=
  dirichletOperator (initialPrimitiveTimeLp T hT) (timeMultiplier T hT H)

/-- The endpoint energy form is `⟪u, v⟫ - ⟪H Ju, Jv⟫`, where `J` is the initial-zero primitive. -/
theorem energyOperator_inner (u v : TimeLp T E) :
    ⟪energyOperator T hT H u, v⟫_ℝ = ⟪u, v⟫_ℝ -
      ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT u),
        initialPrimitiveTimeLp T hT v⟫_ℝ :=
  dirichletOperator_inner _ _ u v

/-- If `⟪H x, x⟫ ≤ K ‖x‖²` and `K T² / 2 ≤ 1 / 2`, the energy form is coercive with constant
`1 / 2` on all initial-zero paths, whatever their terminal value. -/
theorem energyOperator_coercive (K : ℝ) (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) (u : TimeLp T E) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪energyOperator T hT H u, u⟫_ℝ :=
  dirichletOperator_coercive (initialPrimitiveTimeLp (E := E) T hT)
    (timeMultiplier T hT H) (T ^ 2 / 2) K hK
    (initialPrimitiveTimeLp_norm_sq_le T hT)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall u

omit [CompleteSpace E] in
/-- A time multiplier by symmetric operators is symmetric. -/
private theorem timeMultiplier_symmetric (hH : ∀ t, (H t).IsSymmetric) :
    (timeMultiplier T hT H).IsSymmetric := by
  intro u v
  change ⟪timeMultiplier T hT H u, v⟫_ℝ = ⟪u, timeMultiplier T hT H v⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeMultiplier_ae T hT H u, timeMultiplier_ae T hT H v]
    with t hu hv
  rw [hu, hv]
  exact hH (projIcc 0 T hT t) (u t) (v t)

/-- The endpoint energy operator is symmetric when `H` is. -/
private theorem energyOperator_symmetric (hH : ∀ t, (H t).IsSymmetric) :
    (energyOperator T hT H).IsSymmetric := by
  intro u v
  change ⟪energyOperator T hT H u, v⟫_ℝ = ⟪u, energyOperator T hT H v⟫_ℝ
  rw [energyOperator_inner, real_inner_comm (energyOperator T hT H v) u,
    energyOperator_inner, real_inner_comm u v]
  congr 1
  have hs := timeMultiplier_symmetric T hT H hH
    (initialPrimitiveTimeLp T hT u) (initialPrimitiveTimeLp T hT v)
  change ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT u),
      initialPrimitiveTimeLp T hT v⟫_ℝ =
    ⟪initialPrimitiveTimeLp T hT u, timeMultiplier T hT H (initialPrimitiveTimeLp T hT v)⟫_ℝ at hs
  exact hs.trans (real_inner_comm _ _)

omit [CompleteSpace E] in
/-- On transverse derivatives, the initial-zero and terminal-zero primitives agree. -/
private theorem initialPrimitive_transverse (u : transverseDerivatives T hT m)
    (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT (u : TimeLp T E) t =
      terminalPrimitive T hT (u : TimeLp T E) t := by
  rw [initialPrimitive_eq_terminal_sub, u.property.1, sub_zero]

omit [CompleteSpace E] in
/-- On transverse derivatives, the initial-zero primitive is the transverse primitive. -/
theorem initialPrimitiveTimeLp_transverse (u : transverseDerivatives T hT m) :
    initialPrimitiveTimeLp T hT (u : TimeLp T E) = transversePrimitive T hT m u := by
  change pathLpOperator T hT (initialPrimitive T hT (u : TimeLp T E)) =
    pathLpOperator T hT (terminalPrimitive T hT (u : TimeLp T E))
  congr 1
  ext t
  exact initialPrimitive_transverse T hT m u t

variable (K : ℝ) (hK : 0 ≤ K)
  (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- The velocity of the stationary path with the terminal value of the trial `L Y`: `L Y` plus the
transverse correction that makes the energy stationary under zero-endpoint variations. -/
@[expose] def endpointDerivative (L : U →L[ℝ] TimeLp T E) : U →L[ℝ] TimeLp T E :=
  endpointExtension (transverseDerivatives T hT m) (energyOperator T hT H)
    (1 / 2) (by norm_num) (energyOperator_coercive T hT H K hK hH hsmall) L

/-- The stationary path, the initial-zero primitive of `endpointDerivative`. -/
@[expose] def endpointDisplacement (L : U →L[ℝ] TimeLp T E) : U →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (initialPrimitive T hT).comp (endpointDerivative T hT m H K hK hH hsmall L)

/-- The endpoint map `Λ`: `⟪Λ Y, Z⟫` is the energy pairing of the stationary velocities with
trial data `Y` and `Z`. -/
@[expose] def dirichletToNeumann (L : U →L[ℝ] TimeLp T E) : U →L[ℝ] U :=
  endpointOperator (transverseDerivatives T hT m) (energyOperator T hT H)
    (1 / 2) (by norm_num) (energyOperator_coercive T hT H K hK hH hsmall) L

omit [CompleteSpace U] in
/-- The endpoint derivative differs from the trial by a transverse derivative. -/
theorem endpointDerivative_sub_mem (L : U →L[ℝ] TimeLp T E) (Y : U) :
    endpointDerivative T hT m H K hK hH hsmall L Y - L Y ∈ transverseDerivatives T hT m :=
  stationaryPart_sub_mem _ _ _ _ _ (L Y)

omit [CompleteSpace U] in
/-- The stationary correction preserves the terminal trace. -/
theorem endpointDisplacement_terminal (L : U →L[ℝ] TimeLp T E) (Y : U) :
    endpointDisplacement T hT m H K hK hH hsmall L Y ⟨T, hT, le_rfl⟩ =
      initialPrimitive T hT (L Y) ⟨T, hT, le_rfl⟩ := by
  let v : transverseDerivatives T hT m :=
    ⟨endpointDerivative T hT m H K hK hH hsmall L Y - L Y,
      endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y⟩
  have hv := initialPrimitive_transverse T hT m v ⟨T, hT, le_rfl⟩
  rw [terminalPrimitive_terminal] at hv
  change initialPrimitive T hT
    (endpointDerivative T hT m H K hK hH hsmall L Y - L Y) ⟨T, hT, le_rfl⟩ = 0 at hv
  rw [map_sub, ContinuousMap.sub_apply] at hv
  exact sub_eq_zero.mp hv

omit [CompleteSpace U] in
/-- A tangent trial produces a tangent stationary path. -/
theorem endpointDisplacement_tangent (L : U →L[ℝ] TimeLp T E)
    (hL : ∀ Y t, ⟪m t, initialPrimitive T hT (L Y) t⟫_ℝ = 0) (Y : U)
    (t : Icc (0 : ℝ) T) :
    ⟪m t, endpointDisplacement T hT m H K hK hH hsmall L Y t⟫_ℝ = 0 := by
  let v : transverseDerivatives T hT m :=
    ⟨endpointDerivative T hT m H K hK hH hsmall L Y - L Y,
      endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y⟩
  have hv : ⟪m t, initialPrimitive T hT (v : TimeLp T E) t⟫_ℝ = 0 := by
    rw [initialPrimitive_transverse]
    exact v.property.2 t
  change ⟪m t, initialPrimitive T hT
    (endpointDerivative T hT m H K hK hH hsmall L Y - L Y) t⟫_ℝ = 0 at hv
  rw [map_sub, ContinuousMap.sub_apply, inner_sub_right, hL, sub_zero] at hv
  exact hv

omit [CompleteSpace U] in
/-- Every zero-endpoint transverse test satisfies the stationary weak equation. -/
theorem endpointDerivative_weak (L : U →L[ℝ] TimeLp T E) (Y : U)
    (v : transverseDerivatives T hT m) :
    ⟪endpointDerivative T hT m H K hK hH hsmall L Y, (v : TimeLp T E)⟫_ℝ -
      ⟪timeMultiplier T hT H
        (initialPrimitiveTimeLp T hT (endpointDerivative T hT m H K hK hH hsmall L Y)),
          transversePrimitive T hT m v⟫_ℝ = 0 := by
  have hh := stationaryPart_orthogonal (transverseDerivatives T hT m)
    (energyOperator T hT H) (1 / 2) (by norm_num)
    (energyOperator_coercive T hT H K hK hH hsmall) (L Y) v
  rw [energyOperator_inner, initialPrimitiveTimeLp_transverse] at hh
  exact hh

/-- The endpoint pairing is the kinetic-minus-potential energy pairing. -/
theorem dirichletToNeumann_inner (L : U →L[ℝ] TimeLp T E) (Y Z : U) :
    ⟪dirichletToNeumann T hT m H K hK hH hsmall L Y, Z⟫_ℝ =
      ⟪endpointDerivative T hT m H K hK hH hsmall L Y,
        endpointDerivative T hT m H K hK hH hsmall L Z⟫_ℝ -
      ⟪timeMultiplier T hT H
        (initialPrimitiveTimeLp T hT (endpointDerivative T hT m H K hK hH hsmall L Y)),
        initialPrimitiveTimeLp T hT (endpointDerivative T hT m H K hK hH hsmall L Z)⟫_ℝ := by
  rw [dirichletToNeumann, endpointOperator_inner, energyOperator_inner]
  rfl

/-- The endpoint map is symmetric and positive semidefinite when every `H t` is symmetric. -/
theorem dirichletToNeumann_positive (hHs : ∀ t, (H t).IsSymmetric)
    (L : U →L[ℝ] TimeLp T E) :
    (dirichletToNeumann T hT m H K hK hH hsmall L).IsPositive :=
  endpointOperator_positive _ _ _ _ _ (energyOperator_symmetric T hT H hHs) L

/-- Minimality: if the trial energy is at most `C ‖Y‖²` for every `Y`, then `‖Λ‖ ≤ C`. No inverse
or frame norm enters the bound. -/
theorem dirichletToNeumann_norm_le (hHs : ∀ t, (H t).IsSymmetric)
    (L : U →L[ℝ] TimeLp T E) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ Y, ‖L Y‖ ^ 2 -
      ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT (L Y)),
        initialPrimitiveTimeLp T hT (L Y)⟫_ℝ ≤ C * ‖Y‖ ^ 2) :
    ‖dirichletToNeumann T hT m H K hK hH hsmall L‖ ≤ C := by
  apply endpointOperator_norm_le _ _ _ _ _ (energyOperator_symmetric T hT H hHs) L C hC
  intro Y
  rw [energyOperator_inner, real_inner_self_eq_norm_sq]
  exact hL Y

end Euler.TransverseEndpointEnergy
