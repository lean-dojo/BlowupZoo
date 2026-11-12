/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.MeasureTheory.LpNorm
public import Euler.Analysis.Volterra.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Bochner time spaces

`TimeLp T E` is `L²([0, T]; E)` for Lebesgue measure. Continuous paths on `[0, T]` are clamped to
the real line and included in `TimeLp T E` by a bounded additive map with norm at most `√T`. These
are the time spaces for the energy arguments of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.TimeLp

open MeasureTheory Set Euler.VolterraConvolution
open scoped Topology ENNReal

/-- Lebesgue time measure restricted to the prescribed compact evolution interval. -/
@[expose] def timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)

/-- The compact time measure is finite. -/
instance timeMeasureFinite (T : ℝ) : IsFiniteMeasure (timeMeasure T) := by
  unfold timeMeasure
  infer_instance

/-- The Bochner L² space of time-dependent values in a normed space. -/
abbrev _root_.Euler.TimeLp (T : ℝ) (E : Type*) [NormedAddCommGroup E] := Lp E 2 (timeMeasure T)

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous compact-time path is square integrable after clamping. -/
theorem path_memLp (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    MemLp (extendPath T hT f) 2 (timeMeasure T) :=
  MemLp.of_bound (extendPath_continuous T hT f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (extendPath_norm_le T hT f))

/-- Clamp a compact-time path and include it in Bochner L². As a bounded additive map it supplies
continuity and the algebraic identities without choosing representatives. -/
@[expose] def pathLp (T : ℝ) (hT : 0 ≤ T) :
    NormedAddGroupHom C(Icc (0 : ℝ) T, E) (TimeLp T E) :=
  (BoundedContinuousFunction.toLpHom 2 (timeMeasure T)).comp
    { toFun f := (BoundedContinuousFunction.mkOfCompact f).compContinuous
        ⟨projIcc 0 T hT, continuous_projIcc⟩
      map_add' := by intros; ext t; rfl
      bound' := ⟨1, fun f ↦ by
        simpa only [one_mul, BoundedContinuousFunction.norm_mkOfCompact] using
          (BoundedContinuousFunction.norm_compContinuous_le
            (BoundedContinuousFunction.mkOfCompact f)
            ⟨projIcc 0 T hT, continuous_projIcc⟩)⟩ }

/-- The Bochner path representative is the clamped continuous path almost everywhere. -/
theorem pathLp_ae (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    (pathLp T hT f : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT f :=
  AEEqFun.coeFn_mk _ _

/-- The continuous-path inclusion obeys the finite-time L² norm bound. -/
theorem pathLp_bound (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    ‖pathLp T hT f‖ ≤ (measureUnivNNReal (timeMeasure T) : ℝ) ^ (1 / 2 : ℝ) * ‖f‖ := by
  have hh : ‖pathLp T hT f‖ ≤
      (measureUnivNNReal (timeMeasure T) : ℝ) ^ (ENNReal.toReal 2)⁻¹ * ‖f‖ := by
    apply Lp.norm_le_of_ae_bound (norm_nonneg f)
    filter_upwards [pathLp_ae T hT f] with t ht
    rw [ht]
    exact extendPath_norm_le T hT f t
  simpa using hh

/-- An almost-everywhere representative computes the classical time energy of its L² class. -/
theorem norm_sq_eq_intervalIntegral_of_ae (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    {f : ℝ → E} (hf : (u : ℝ → E) =ᵐ[timeMeasure T] f) :
    ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_norm_sq,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (hf.mono (fun _ h ↦ congrArg (fun v : E ↦ ‖v‖ ^ 2) h))

/-- The L² time norm of a continuous path is its classical time energy integral. -/
theorem pathLp_norm_sq (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    ‖pathLp T hT f‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖extendPath T hT f t‖ ^ 2 :=
  norm_sq_eq_intervalIntegral_of_ae T hT _ (pathLp_ae T hT f)

end Euler.TimeLp
