/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Breakdown

/-!
# Packet horizons and the lifespan of the limiting datum

The horizons `T_n` of the packets decrease with `n`. Suppose the limiting datum
`EulerPacketInduction.initialDatum` had an Euler evolution on `[0, T_N]`. The packets `n + N` have
horizons `T_{n+N} ≤ T_N`, initial values that converge to the datum in `H³`, and divergent
activation gradients (`EulerPacketInduction.packets_gradient_atTop`). The comparison of §6.2,
through (6.5), run on the packet horizon `T_N` in place of `T∞`
(`EulerPacketInduction.Stage.false_of_evolution`), excludes such an evolution.
So no packet horizon is reached, and the lifespan `T*` of the datum is at most every packet
horizon, the analogue at packet horizons of the bound `T*(u₀) ≤ T∞` in (6.6). Since `T* > 0`
(`EulerOrdinarySobolev.FiniteLifespan.duration_pos`), the horizons stay above a positive constant.
Only `Euler.Vorticity.Confinement.Canonical` uses these bounds, for the Comparator transfer.

## Main results

* `EulerPacketInduction.packets_horizon_antitone`: the packet horizons decrease
* `EulerPacketInduction.initialDatum_no_packet_horizon`: the datum has no evolution on the horizon
  of any packet
* `EulerPacketInduction.lifespan_le_packet_horizon`: `T*` is at most every packet horizon

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 19.
-/

public section

noncomputable section

namespace EulerPacketInduction

open Set Filter EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev
open scoped Topology

/-- The next packet horizon is the `nextHorizon` of the previous packet. -/
private theorem packets_horizon_succ (n : ℕ) :
    (packets (n+1)).parent.T = (packets n).nextHorizon := by
  rw [(packets (n+1)).horizon_eq]
  have ht : (packets (n+1)).time = (packets n).nextTime :=
    stages_time constructionScales le_rfl le_rfl n
  rw [ht]
  rfl

/-- The packet horizons decrease. -/
theorem packets_horizon_antitone : Antitone (fun n ↦ (packets n).parent.T) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [packets_horizon_succ]
  exact (packets n).nextHorizon_le

/-- The limiting datum has no Euler evolution on the horizon of any packet. -/
theorem initialDatum_no_packet_horizon (N : ℕ) :
    ¬ HasEulerEvolution initialDatum (packets N).parent.T := by
  rintro ⟨hT, U, hU₀⟩
  exact Stage.false_of_evolution hT.le (fun n ↦ packets (n+N))
    (fun n ↦ packets_horizon_antitone (by omega)) initialDatum.field
    ((tendsto_derivativeSum_sub_initialDatum 3).comp (tendsto_add_atTop_nat N))
    (packets_gradient_atTop.comp (tendsto_add_atTop_nat N)) U (congrArg SmoothL2Field.field hU₀)

/-- The lifespan of the limiting datum is at most every packet horizon. -/
theorem lifespan_le_packet_horizon (n : ℕ) :
    lifespan.duration ≤ (packets n).parent.T := by
  by_contra h
  exact initialDatum_no_packet_horizon n
    (lifespan.shorter (packets n).parent.T (packets n).parent.T_pos (lt_of_not_ge h))

end EulerPacketInduction
