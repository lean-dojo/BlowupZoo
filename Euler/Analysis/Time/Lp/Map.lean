/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Basic

/-!
# Bounded maps and the path inclusion

Applying a bounded spatial map commutes with the inclusion of continuous paths into Bochner L². A
strong limit is identified by the limit of any bounded restriction, both as L² classes and pointwise
almost everywhere.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeLp

open MeasureTheory Set Euler.VolterraConvolution
open scoped Topology ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Applying a bounded spatial map commutes exactly with the L² time embedding. -/
theorem pathLp_map (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F) (f : C(Icc (0 : ℝ) T, E)) :
    A.compLpL 2 (timeMeasure T) (pathLp T hT f) =
      pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) := by rfl

/-- A strong Bochner limit is identified by the limit of any bounded spatial restriction. -/
private theorem limit_restriction_eq (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (f : ℕ → C(Icc (0 : ℝ) T, E)) (g : C(Icc (0 : ℝ) T, F)) (U : TimeLp T E)
    (hf : Filter.Tendsto (fun n ↦ pathLp T hT (f n)) Filter.atTop (𝓝 U))
    (hg : Filter.Tendsto (fun n ↦ A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n))
      Filter.atTop (𝓝 g)) :
    A.compLpL 2 (timeMeasure T) U = pathLp T hT g := by
  have hA := (A.compLpL 2 (timeMeasure T)).continuous.continuousAt.tendsto.comp hf
  have hB := ((pathLp T hT).continuous.tendsto g).comp hg
  have he : (fun n ↦ A.compLpL 2 (timeMeasure T) (pathLp T hT (f n))) =
      fun n ↦ pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n)) :=
    funext (fun n ↦ pathLp_map T hT A (f n))
  change Filter.Tendsto (fun n ↦ A.compLpL 2 (timeMeasure T) (pathLp T hT (f n))) Filter.atTop
      _ at hA
  rw [he] at hA
  exact tendsto_nhds_unique hA hB

/-- The limiting restriction equality identifies pointwise fields almost everywhere in time. -/
theorem limit_restriction_ae (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (f : ℕ → C(Icc (0 : ℝ) T, E)) (g : C(Icc (0 : ℝ) T, F)) (U : TimeLp T E)
    (hf : Filter.Tendsto (fun n ↦ pathLp T hT (f n)) Filter.atTop (𝓝 U))
    (hg : Filter.Tendsto (fun n ↦ A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n))
      Filter.atTop (𝓝 g)) :
    (fun t ↦ A (U t)) =ᵐ[timeMeasure T] extendPath T hT g := by
  have he := limit_restriction_eq T hT A f g U hf hg
  have hA := A.coeFn_compLpL U
  rw [he] at hA
  exact hA.symm.trans (pathLp_ae T hT g)

end Euler.TimeLp
