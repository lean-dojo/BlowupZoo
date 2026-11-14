/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Continuous.Forcing.Translation
public import Euler.Mean.Translation.Forcing

/-!
# Continuous forcing jets as Bochner data

On a compact time interval, continuous paths of spatial `L²` jets are square integrable in time. The
continuous and Bochner formulations of the forcing therefore describe the same data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ContinuousForcing

open Set MeasureTheory EulerLpTranslation Euler.TimeLp Euler.VolterraConvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous path of `L²` jets is square integrable on the time interval. -/
theorem spatialJets_memLp (T : ℝ) (hT : 0 ≤ T) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t : Icc (0 : ℝ) T ↦ (A t).jetLp n)) (n : ℕ) :
    MemLp (fun t ↦ (A t).jetLp n) 2 (timeMeasure T) := by
  let J : C(Icc (0 : ℝ) T, L2Space (ℝ^3 [×n]→L[ℝ] V)) :=
    spatialJetPath (fun t : Icc (0 : ℝ) T ↦ A t) hA n
  apply (path_memLp T hT J).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change (A (projIcc 0 T hT t)).jetLp n = (A t).jetLp n
  rw [projIcc_of_mem hT ht]

/-- A Bochner forcing that agrees almost everywhere with a continuous path is represented by the
pointwise `L²` fields. -/
theorem forcing_representation (T : ℝ) (hT : 0 ≤ T) (A : ℝ → SmoothL2Field V)
    (fC : C(Icc (0 : ℝ) T, L2Space V)) (hC : ∀ t, fC t = (A t).toLp)
    (f : TimeLp T (L2Space V))
    (hf : (f : ℝ → L2Space V) =ᵐ[timeMeasure T] extendPath T hT fC) :
    (f : ℝ → L2Space V) =ᵐ[timeMeasure T] fun t ↦ (A t).toLp := by
  filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change fC (projIcc 0 T hT t) = (A t).toLp
  rw [hC, projIcc_of_mem hT hmem]

end Euler.ContinuousForcing
