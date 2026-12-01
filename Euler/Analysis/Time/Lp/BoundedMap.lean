/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Primitive.Terminal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spatial bounded maps on Bochner time spaces

A bounded spatial map acts on each time slice. The lift commutes with
terminal integration and initial trace. These identities let spatial
translations and their difference quotients act on a fixed time Hilbert space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeLpBoundedMap

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.TimeLp
  Euler.TerminalTimePrimitive

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The pointwise lift of a bounded spatial map to Bochner L² time. -/
@[expose] def timeLift (T : ℝ) (A : E →L[ℝ] F) : TimeLp T E →L[ℝ] TimeLp T F :=
  A.compLpL 2 (timeMeasure T)

/-- The lifted map acts pointwise in time, almost everywhere. -/
theorem timeLift_ae (T : ℝ) (A : E →L[ℝ] F) (u : TimeLp T E) :
    timeLift T A u =ᵐ[timeMeasure T] fun t ↦ A (u t) := A.coeFn_compLpL u

/-- Zero extension commutes with the lifted map. -/
private theorem zeroExtension_timeLift (T : ℝ) (A : E →L[ℝ] F) (u : TimeLp T E) :
    zeroExtension T (timeLift T A u) =ᵐ[volume] fun t ↦ A (zeroExtension T u t) := by
  have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).1 (timeLift_ae T A u)
  filter_upwards [h] with t ht
  by_cases hmem : t ∈ Icc (0 : ℝ) T
  · simpa only [zeroExtension, indicator_of_mem hmem] using ht
  · simp only [zeroExtension, indicator_of_notMem hmem, map_zero]

/-- An isometric spatial map remains isometric on the time space. -/
private theorem timeLift_norm_map (T : ℝ) (A : E →L[ℝ] F)
    (hA : ∀ x, ‖A x‖ = ‖x‖) (u : TimeLp T E) : ‖timeLift T A u‖ = ‖u‖ := by
  have he : ∀ᵐ t ∂timeMeasure T, ‖timeLift T A u t‖ = ‖u t‖ := by
    filter_upwards [timeLift_ae T A u] with t ht
    exact (congrArg norm ht).trans (hA (u t))
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h ↦ h.le)))
    (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h ↦ h.ge)))

/-- The pointwise lift of a linear spatial isometry. -/
@[expose] def timeLiftIsometry (T : ℝ) (A : E →ₗᵢ[ℝ] F) : TimeLp T E →ₗᵢ[ℝ] TimeLp T F where
  toLinearMap := (timeLift T A.toContinuousLinearMap).toLinearMap
  norm_map' := by exact timeLift_norm_map T A.toContinuousLinearMap A.norm_map

/-- Bounded spatial maps commute with the Bochner terminal primitive. -/
theorem realPrimitive_timeLift [CompleteSpace E] [CompleteSpace F] (T : ℝ) (A : E →L[ℝ] F)
    (u : TimeLp T E) (t : ℝ) :
    realPrimitive T (timeLift T A u) t = A (realPrimitive T u t) := by
  change (∫ r in T..t, zeroExtension T (timeLift T A u) r) =
    A (∫ r in T..t, zeroExtension T u r)
  have h : (∫ r in T..t, zeroExtension T (timeLift T A u) r) =
      ∫ r in T..t, A (zeroExtension T u r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [zeroExtension_timeLift T A u] with r hr
    exact fun _ ↦ hr
  exact h.trans (A.intervalIntegral_comp_comm (zeroExtension_integrable T u).intervalIntegrable)

/-- The terminal-zero normalization is preserved by every bounded spatial map. -/
theorem initialTrace_timeLift [CompleteSpace E] [CompleteSpace F] (T : ℝ) (hT : 0 ≤ T)
    (A : E →L[ℝ] F) (u : TimeLp T E) :
    initialTrace T hT (timeLift T A u) = A (initialTrace T hT u) :=
  realPrimitive_timeLift T A u 0

/-- Commutation also holds as an equality of Bochner L² fields. -/
theorem primitiveTimeLp_timeLift [CompleteSpace E] [CompleteSpace F] (T : ℝ) (hT : 0 ≤ T)
    (A : E →L[ℝ] F) (u : TimeLp T E) :
    primitiveTimeLp T hT (timeLift T A u) = timeLift T A (primitiveTimeLp T hT u) := by
  apply Lp.ext
  filter_upwards [primitiveTimeLp_ae T hT (timeLift T A u),
    primitiveTimeLp_ae T hT u, timeLift_ae T A (primitiveTimeLp T hT u)] with t hAu hu ha
  exact hAu.trans ((realPrimitive_timeLift T A u t).trans ((congrArg A hu).symm.trans ha.symm))

section Adjoint

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The time-space adjoint acts by the spatial adjoint at each time. -/
theorem timeLift_adjoint (T : ℝ) (A : H →L[ℝ] K) :
    (timeLift T A).adjoint = timeLift T A.adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeLift_ae T A v, timeLift_ae T A.adjoint u] with t ha hadj
  rw [ha, hadj, adjoint_inner_left]

end Adjoint

end Euler.TimeLpBoundedMap
