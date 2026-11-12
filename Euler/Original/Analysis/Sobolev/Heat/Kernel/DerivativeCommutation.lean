/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Sobolev.Heat.Laplacian

/-!
# Heat commutes with Sobolev derivatives

The heat operator commutes with every strong coordinate derivative, as a statement between
consecutive Sobolev levels. This is the Sobolev form of the fact that Gaussian convolution
commutes with the constant-coefficient derivatives `Dᵢ` of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevLaplacian

open Euler.CylinderSobolevSpace Euler.SobolevHeat
open scoped NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Heat commutes with every strong coordinate derivative between consecutive Sobolev levels. -/
theorem derivative_heat {q : ℕ} (i : Fin 4) (v : ℝ≥0) (u : SobolevSpace period (q + 1)) :
    derivativeOperator period q i (heatOperator period (q+1) v u) =
      heatOperator period q v (derivativeOperator period q i u) := by rfl

end Euler.SobolevLaplacian
