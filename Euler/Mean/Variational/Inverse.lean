/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Primitive.Terminal
public import Euler.Mean.Solenoidal.Space
public import Euler.Mean.Variational.Operator

/-!
# The mean time-variational inverse on spatial L²

In the solve of the variational form (3.21) of §3.3, the Hilbert variable is the time derivative of
the physical displacement `η`, and terminal integration recovers `η`. Closed constraints require
`FInv(t) η(t)` to be solenoidal at every time. The initial form is `M0 + L A`, with
`A = curl χ N χ curl` from (3.20). The lower bound of the boundary operator on solenoidal fields is
a hypothesis of `meanSolver`, and `sourceMeanSolver` in `Euler.Mean.Source.VariationalInverse`
discharges it for the source coefficients. The recovered `z = FInv η` is continuous, and its H¹
regularity uses that the inverse deformation is C¹ in time.

## Main definitions

* `meanDerivatives`: the constraint space of derivatives.
* `meanSolver`: the Lax-Milgram solver of (3.21).

## Main results

* `meanSolver_weak`: the solution satisfies (3.21).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  Euler.TimeLp Euler.TerminalTimePrimitive EulerMeanSolenoidal
  Euler.TransverseVariationalInverse

/-- Derivatives whose terminal primitives obey the solenoidal label constraint. -/
@[expose] def meanDerivatives (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) : Submodule ℝ (TimeLp T L2) where
  carrier := {u | ∀ t, FInv t (terminalPrimitive T hT u t) ∈ solenoidalSpace}
  zero_mem' := by
    intro t
    simp only [map_zero, ContinuousMap.zero_apply, Submodule.zero_mem]
  add_mem' := by
    intro u v hu hv t
    simpa only [map_add, ContinuousMap.add_apply] using solenoidalSpace.add_mem (hu t) (hv t)
  smul_mem' := by
    intro a u hu t
    simpa only [map_smul, ContinuousMap.smul_apply] using solenoidalSpace.smul_mem a (hu t)

/-- Every time constraint is the preimage of the closed solenoidal subspace. -/
private theorem meanDerivatives_closed (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    IsClosed (meanDerivatives T hT FInv : Set (TimeLp T L2)) := by
  change IsClosed {u : TimeLp T L2 | ∀ t, FInv t (terminalPrimitive T hT u t) ∈ solenoidalSpace}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro t
  exact gradientSpace.isClosed_orthogonal.preimage
    ((FInv t).continuous.comp (evaluation T hT t).continuous)

/-- The closed constraint space is a complete Hilbert space. -/
instance meanDerivatives_complete (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    CompleteSpace (meanDerivatives T hT FInv) :=
  (meanDerivatives_closed T hT FInv).completeSpace_coe

/-- The displacement primitive, restricted to the mean constraint space. -/
@[expose] def meanPrimitive (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    meanDerivatives T hT FInv →L[ℝ] TimeLp T L2 :=
  (primitiveTimeLp T hT).comp (meanDerivatives T hT FInv).subtypeL

/-- The initial trace on that same constraint space. -/
@[expose] def meanTrace (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    meanDerivatives T hT FInv →L[ℝ] L2 :=
  (initialTrace T hT).comp (meanDerivatives T hT FInv).subtypeL

/-- The Poincaré estimate `‖J u‖² ≤ T²/2 ‖u‖²` for the displacement primitive on the constraint
space. -/
theorem meanPrimitive_norm_sq (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : meanDerivatives T hT FInv) :
    ‖meanPrimitive T hT FInv u‖^2 ≤ T^2/2*‖u‖^2 :=
  primitiveTimeLp_norm_sq_le T hT (u : TimeLp T L2)

/-- The trace estimate `‖R u‖² ≤ T ‖u‖²` for the initial trace on the constraint space. -/
theorem meanTrace_norm_sq (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : meanDerivatives T hT FInv) :
    ‖meanTrace T hT FInv u‖^2 ≤ T*‖u‖^2 :=
  initialTrace_norm_sq_le T hT (u : TimeLp T L2)

/-- The normalization of the deformation makes the initial physical trace solenoidal. -/
private theorem meanTrace_mem (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (u : meanDerivatives T hT FInv) : meanTrace T hT FInv u ∈ solenoidalSpace := by
  have hu := u.property ⟨0, le_rfl, hT⟩
  rw [hF0, id_apply] at hu
  exact hu

/-- The boundary lower bound on solenoidal fields gives the lower bound on initial traces. -/
theorem meanTrace_boundary (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (M0 A : L2 →L[ℝ] L2) (L B : ℝ)
    (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
      -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
    (u : meanDerivatives T hT FInv) :
    -B*‖meanTrace T hT FInv u‖^2 ≤
      ⟪(M0+L • A) (meanTrace T hT FInv u), meanTrace T hT FInv u⟫_ℝ := by
  simpa only [add_apply, smul_apply, inner_add_left, real_inner_smul_left] using
    hboundary (meanTrace T hT FInv u) (meanTrace_mem T hT FInv hF0 u)

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2)
  (L K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K * ‖z‖ ^ 2)
  (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
    -B * ‖z‖ ^ 2 ≤ ⟪M0 z, z⟫_ℝ + L * ⟪A z, z⟫_ℝ)
  (hsmall : K * (T ^ 2 / 2) + B * T ≤ 1 / 2)

/-- The forcing-to-displacement-derivative map of (3.21), obtained by Lax-Milgram. -/
@[expose] def meanSolver : TimeLp T L2 →L[ℝ] meanDerivatives T hT FInv :=
  Euler.MeanVariationalOperator.meanSolver (meanPrimitive T hT FInv) (meanTrace T hT FInv)
    (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
    (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
    (timeMultiplier_quadratic_upper T hT H K hH)
    (meanTrace_boundary T hT FInv M0 A L B hF0 hboundary) hsmall

/-- The solution of `meanSolver` satisfies the variational form (3.21), with the initial terms `M0`
and `L A`. -/
theorem meanSolver_weak (f : TimeLp T L2) (v : meanDerivatives T hT FInv) :
    let u := meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f
    ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ-
      ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ+
      ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ+
      L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ =
      -⟪f, meanPrimitive T hT FInv v⟫_ℝ := by
  simpa only [meanSolver, Submodule.coe_inner, add_apply, smul_apply, inner_add_left,
    real_inner_smul_left, add_assoc] using
    Euler.MeanVariationalOperator.meanSolver_weak (meanPrimitive T hT FInv) (meanTrace T hT FInv)
      (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
      (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
      (timeMultiplier_quadratic_upper T hT H K hH)
      (meanTrace_boundary T hT FInv M0 A L B hF0 hboundary) hsmall f v

end Euler.MeanVariationalInverse
