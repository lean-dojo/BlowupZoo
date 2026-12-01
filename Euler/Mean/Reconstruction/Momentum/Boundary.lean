/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Reconstruction.Momentum.Regularity
import Euler.Analysis.Time.Weak.Boundary
public import Euler.Transverse.Strong.MomentumRegularity

/-!
# The initial momentum trace of the mean solve

Testing (3.21) against all solenoidal terminal `H¹` tests, including those nonzero at time zero,
identifies an absolutely continuous momentum representative. Its initial value is the adjoint
frame applied to the boundary force `(M(0) + L A) z(0)`, which is the initial condition (3.25) in
variational form.

## Main definitions

* `meanBoundaryFlux`: the initial boundary force.

## Main results

* `meanMomentum_full_weak`: the weak form in momentum variables.
* `meanMomentum_with_initial`: the momentum representative and its initial value.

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

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.TimeLp
  Euler.TerminalTimePrimitive EulerMeanSolenoidal Euler.VolterraConvolution
  Euler.TimeH1OperatorProduct Euler.TransverseMomentumRegularity Euler.TimeWeakBoundary

-- Cache the nested Hilbert-space instances used throughout the operator identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F F' : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- The initial boundary force `Pσ F(0)ᵀ (M(0) + L A) z(0)`, as a solenoidal field. -/
@[expose] def meanBoundaryFlux (M0 A : L2 →L[ℝ] L2) (L : ℝ) (u : meanDerivatives T hT FInv) :
    solenoidalSpace :=
  (solenoidalFrame T F ⟨0, le_rfl, hT⟩).adjoint
    ((M0+L • A) (meanTrace T hT FInv u))

/-- The weak form (3.21) in momentum variables, with the boundary force, for every solenoidal
terminal `H¹` test. -/
private theorem meanMomentum_full_weak
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)
    (u : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (hu : ∀ w : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (w : TimeLp T L2)⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv w⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ =
        -⟪f, meanPrimitive T hT FInv w⟫_ℝ)
    (v : TimeLp T solenoidalSpace) :
    ⟪momentum T hT (solenoidalFrame T F) (u : TimeLp T L2), v⟫_ℝ+
      ⟪momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F') H
        (u : TimeLp T L2) f, primitiveTimeLp T hT v⟫_ℝ+
      ⟪meanBoundaryFlux T hT FInv F M0 A L u, initialTrace T hT v⟫_ℝ = 0 := by
  have h := hu (meanTestMap T hT FInv F F' hF hInv v)
  have htrace := meanTestMap_trace T hT FInv F F' hF hInv v
  change meanTrace T hT FInv (meanTestMap T hT FInv F F' hF hInv v) =
    solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v) at htrace
  have hp := meanTestMap_primitive T hT FInv F F' hF hInv v
  have hk := congrArg (fun w : TimeLp T L2 ↦ ⟪(u : TimeLp T L2), w⟫_ℝ)
    (meanTestMap_coe T hT FInv F F' hF hInv v)
  have hpot := congrArg
    (fun w : TimeLp T L2 ↦ ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), w⟫_ℝ) hp
  have hforce := congrArg (fun w : TimeLp T L2 ↦ ⟪f, w⟫_ℝ) hp
  have hm := congrArg (fun x : L2 ↦ ⟪M0 (meanTrace T hT FInv u), x⟫_ℝ) htrace
  have ha := congrArg (fun x : L2 ↦ L*⟪A (meanTrace T hT FInv u), x⟫_ℝ) htrace
  have htest :
      ⟪(u : TimeLp T L2), productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F') v⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u),
          timeMultiplier T hT (solenoidalFrame T F) (primitiveTimeLp T hT v)⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u),
          solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u),
          solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ =
        -⟪f, timeMultiplier T hT (solenoidalFrame T F) (primitiveTimeLp T hT v)⟫_ℝ := by linarith
  simp only [meanPrimitive, comp_apply, Submodule.subtypeL_apply,
    productDerivative, add_apply, inner_add_right] at htest
  simp only [momentum, momentumForcing, meanBoundaryFlux, inner_add_left,
    inner_sub_left, adjoint_inner_left, add_apply, smul_apply, real_inner_smul_left]
  linarith only [htest]

/-- The weak mean solution has an absolutely continuous momentum representative whose initial
value is the boundary force. -/
theorem meanMomentum_with_initial
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)
    (u : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (hu : ∀ w : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (w : TimeLp T L2)⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv w⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ =
        -⟪f, meanPrimitive T hT FInv w⟫_ℝ) :
    ∃ p : ℝ → solenoidalSpace, AbsolutelyContinuousOnInterval p 0 T ∧
      p 0 = meanBoundaryFlux T hT FInv F M0 A L u ∧
      (momentum T hT (solenoidalFrame T F) (u : TimeLp T L2) : ℝ → solenoidalSpace)
        =ᵐ[timeMeasure T] p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt p (momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F')
          H (u : TimeLp T L2) f t) t :=
  exists_ac_representative_with_initial T hT
    (momentum T hT (solenoidalFrame T F) (u : TimeLp T L2))
    (momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F') H (u : TimeLp T L2) f)
    (meanBoundaryFlux T hT FInv F M0 A L u)
    (meanMomentum_full_weak T hT FInv F F' hF hInv H M0 A L u f hu)

end Euler.MeanVariationalInverse
