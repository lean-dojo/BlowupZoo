/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Scales.BaseGuardScales

/-!
# The step between activation times

The target times of (5.8) in the Euler paper advance by `t_j - t_{j-1} = x_j / √(β a h_{j-1})`, and
the retained horizons are `S_j = t_j + 2 W_{j+1}` with the widths `W_j` of (5.7). The step is
`stepLength`, and the stage horizons of the parent renewal use it.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.9 and 15.3.
-/

public section

noncomputable section

namespace Euler.PacketNestedHorizons

open Finset Real Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence

/-- The step `t_j - t_{j-1} = x_j / √(β a h_{j-1})` of (5.8). -/
@[expose] def stepLength (J : ℕ) (X : ℝ) (a β : ℕ → ℝ) (n : ℕ) : ℝ :=
  scaleSequence J X (n+1)/sqrt (β n*a n*previousShear J X n)

end Euler.PacketNestedHorizons
