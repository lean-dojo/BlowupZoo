/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.InitialInput

/-!
# Initial increments of the exact packets

The exact packet at stage `n` is the approximation plus the correction of Lemma 3.3, and the
correction vanishes at time zero. Its physical initial velocity is therefore the sum of the
oscillatory and mean increments of (3.60), for every correction `Q` (`exactInitial_eq`). The
convergence of `Euler.Breakdown.Limit.Convergence` therefore applies to the initial velocities of
the exact packets, whichever correction they use.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.9 and Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 10, 12 and 13.2.
-/

public section

noncomputable section

namespace Euler.PacketInitial

open Set Filter Finset Euler.PhysicalL2Scaling Euler.AllOrderDriftCorrection
  Euler.PacketTerminalDatum Euler.PacketSourceFrequency
open scoped Topology

namespace Input

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (A : Input U)

/-- The correction budget of the exact packet at frequency `k`. -/
abbrev CorrectionBudget (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k) :=
  Budget period A.data.T_pos
    (initializedCorrectionData A.meanData A.data rfl A.historyTime A.history_pos A.history_lt
      A.history
      A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha A.agreement
          (truncation k) hn k hk)

/-- The physical initial velocity increment of the exact packet with correction `Q`. -/
@[expose]
def exactInitial (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k) (Q : A.CorrectionBudget k hk hn) :
    ℝ^3 → ℝ^3 :=
  scale A.parent.ell
    (initializedExactPhysicalVelocity A.meanData A.data rfl A.historyTime A.history_pos A.history_lt
      A.history A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha A.agreement
      (truncation k) hn k hk Q ⟨0, le_rfl, A.data.T_pos.le⟩ id)

/-- The exact initial increment is `u_high,0 + u_mean,0`, for every correction `Q`. -/
theorem exactInitial_eq (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k)
    (Q : A.CorrectionBudget k hk hn) :
    A.exactInitial k hk hn Q=A.high k+A.mean k := A.sameQ_initial k hk hn Q

end Input

end Euler.PacketInitial
