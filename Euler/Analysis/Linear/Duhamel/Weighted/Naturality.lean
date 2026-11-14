/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Linear.Duhamel.Naturality
public import Euler.Analysis.Linear.Duhamel.Weighted.Basic

/-!
# Naturality of the weighted Duhamel solution

The Duhamel estimates behind the shift bounds of §3.4 normalize a linear evolution by a scalar
profile. The normalized solution commutes with bounded linear maps that intertwine the generators
and the forcings. So translations and support projections can be applied before or after the solve.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.LinearDuhamel.Evolution

open Set ContinuousLinearMap Euler.ContinuousTimeWeight

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ} {hT : 0 ≤ T}
  {B : C(Icc (0 : ℝ) T, E →L[ℝ] E)}
  {D : C(Icc (0 : ℝ) T, F →L[ℝ] F)}
  (U : Evolution T hT B) (V : Evolution T hT D)
  (L : E →L[ℝ] F) (hL : ∀ t u, D t (L u) = L (B t u))

include hL

/-- Exact naturality of the normalized Duhamel solution. -/
theorem weightedSolution_map (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) :
    V.weightedSolution g hg (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) (L a₀) =
      L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (U.weightedSolution g hg f a₀) := by
  have hw : weight g (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) =
      L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (weight g f) := by
    apply ContinuousMap.ext
    intro t
    exact (map_smul L (g t) (f t)).symm
  have hn (p : C(Icc (0 : ℝ) T, E)) :
      normalize g hg (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) p) =
        L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (normalize g hg p) := by
    apply ContinuousMap.ext
    intro t
    exact (map_smul L ((g t)⁻¹) (p t)).symm
  unfold weightedSolution
  rw [hw, U.solution_map V L hL, hn]

end Euler.LinearDuhamel.Evolution
