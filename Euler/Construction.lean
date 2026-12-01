/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base
public import Euler.Construction.Stage.Successor.Forward
public import Euler.Construction.Stage.Successor.Joined
public import Euler.Construction.Stage.Growth

/-!
# §5: the scales and the iteration

§5 of the paper is the iteration that builds one exact Euler solution per stage. A stage
`EulerPacketInduction.Stage S n` is the state of §5.4 at the paper's stage `j = J + n`: the parent
`U_{j-1}`, activated at `t_{j-1}` with shear `h_{j-1}`, its frame relative to the older solution
`U_{j-2}`, and the bounds that the next packet needs. `EulerPacketInduction.packets` is the family
of stages for one choice of the scales, and its central gradients `|∇U_{j-1}(t_{j-1}, 0)|` tend to
infinity. §6 (`Euler.Breakdown`) passes to the limit of its initial data.

## How it works

We start from a smooth base flow, the solution with the compactly supported odd datum (5.1),
whose central gradient gives `a = 1` and `β = x₀⁻²` in the parameters (4.4). A seed packet over
it, Proposition 3.1 with `L = 0`, creates the first shear. Every later stage applies
Proposition 4.1 to select and amplify the next wave, and then Proposition 3.1 to correct it to an
exact Euler solution (§5.7). The sizes of all stages are fixed in advance by (5.3), through four
constants chosen in a fixed order: `D₀ = 1000`, then `D_k`, then `J`, and `x₀` last. What makes
a choice possible is the exponential separation (4.12) between the size of a wave before
amplification and at its target. With it, each new shear dominates its predecessor before the
parent's interval ends, while the changes to the initial datum and to the pressure stay small
enough to sum (§5.5). The target times (5.8) depend on the parent gradients, so we fix them as we
build the stages, and the widths (5.7) make the retained horizons nest. The state of §5.4 passes
from each stage to the next: the summed costs preserve (5.5), the estimates (4.10) and (4.11)
give the next activation parameters, and (3.16) bounds the new particle map.

## The steps, in the paper's order

* §5.1, the base flow. The datum `u_{B,0}` of (5.1) and its local solution `U_B`, with uniform
  factorial bounds, are built in `Construction/Base/` from the local theory in
  `Construction/Static/`.
* §5.2, §5.3 and §5.5, the scales. `Euler.PacketInductionScales.Scales`
  (`Euler.Construction.Scales`) is one choice of the constants `D_k`, `J` and `x₀` of (5.3),
  together with every inequality of §5.5 that the stages use, and
  `Euler.PacketInductionScales.exists_scales` shows that a choice exists. The widths (5.7) and the
  target times (5.8) are in `Construction/Scales/` and `Euler.Construction.Stage.Restriction`.
* §5.4, the stage invariant: `EulerPacketInduction.Stage` (`Euler.Construction.Stage`).
* §5.6, the first packet. `Euler.PacketInductionScales.Scales.firstStage`
  (`Euler.Construction.Base`) is the stage `n = 0`: the seed packet over `U_B` gives the parent
  `U_{J-1}`, with `a = 1` and `β = x₀⁻²` at `t_{J-1} = 0`.
* §5.7, the inductive step (`Construction/Stage/Successor/`).
  `EulerPacketInduction.Stage.forwardNext` is the first normal stage `j = J`, which has no history
  interval, and `EulerPacketInduction.Stage.joinedNext` is a stage `j > J`, with the history
  interval `[0, t_{j-1}]`. `EulerPacketInduction.Stage.successor` uses the first at `n = 0` and the
  second for `n ≥ 1`.

## Main definitions

* `EulerPacketInduction.Stage.successor`: the inductive step of §5.7.
* `EulerPacketInduction.stages`: the stages for given scales, by recursion.
* `EulerPacketInduction.ConstructionScales`, `EulerPacketInduction.constructionScales`: the scales
  used by the construction and one choice of them.
* `EulerPacketInduction.packets`: the stages for the chosen scales.

## Main results

* `EulerPacketInduction.stages_time`: stage `n + 1` is activated at the target time (5.8) of
  stage `n`.
* `EulerPacketInduction.stages_initial_step`: the initial velocity of stage `n + 1` is that of
  stage `n` plus the initial increment of its packet.
* `EulerPacketInduction.packets_gradient_atTop`: the central gradients tend to infinity.

## Layout

* `Construction/Base/` (with `Euler.Construction.Base`): the base flow `U_B` of §5.1 and the first
  packet of §5.6.
* `Construction/Scales/` (with `Euler.Construction.Scales`): the scales (5.3), with the summability
  of the quadratic recurrence in `Recurrence`, the limits of the base-scale choice of §5.2 in
  `BaseScales` and the geometric sums of the stage costs in `ScaleSums`; the time widths and
  target times (5.7)–(5.9); the pressure costs (5.15)–(5.16) as summable scale costs in `Costs`;
  and the scale requirements verified in §5.5.
* `Construction/Stage/` (with `Euler.Construction.Stage`): the stage invariant of §5.4 and the
  inductive step of §5.7, with the geometry of the new packets in `Geometry/` (the source packet
  in `Geometry/Source/`, the zero-history packet in `Geometry/Forward/`).
* `Construction/Parent/`: the Euler evolution and smooth state of a parent (§5.4 (i)), the forward
  and joined choices, and the frame renewal of §5.7. The parent itself, its label data and its
  packet inputs are in `Packets/Parent/Data/`, the child particle map in `Packets/Child/`.
* `Construction/Physical/`: the zero-angle slice of an exact lifted packet, which solves Euler.
* `Construction/Static/`: the local Euler solution of a smooth datum, the local theory of §5.1.

## Implementation notes

Each successor step uses both propositions of the paper, in the order of §5.7. First,
`EulerPacketInduction.Stage.forwardGuards` and `EulerPacketInduction.Stage.joinedGuards` give the
hypotheses of Proposition 4.1 at the stage, with `h∗ = h_{j-1}`, `x_prev = x_{j-1}` and
`x_tar = x_j` (on the half ball these are the records `EulerPacketInduction.Stage.forwardGeometry`
and `EulerPacketInduction.Stage.joinedGeometry`). The proposition,
`Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`, is applied to records built from
these guards in `Construction/Stage/Geometry/` (with the packet inputs in its `Source/` and
`Forward/` subdirectories) and `Construction/Parent/Renewal/`. Its Claim 4 bounds the
amplitude `α_j` of (5.18) and the transverse propagator, as Proposition 3.1 requires; Claims 1
and 3 bound the costs (5.15) and (5.16); Claim 2 gives the frame and the activation parameters of
the next stage. Then Proposition 3.1 enters through
`Euler.ParentPacketFrames.exists_geometryForwardChoice` or
`Euler.ParentPacketFrames.exists_geometryJoinedChoice`, picked in
`EulerPacketInduction.Stage.chooseForward` and `EulerPacketInduction.Stage.chooseJoined`. The
choice is the corrected packet: the next parent `U_j` with its smooth odd Euler state, the
particle-map bound (3.16) at frequency `k_j` and the source errors.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Sections 15 to 17, the choice of the stage parameters, the base flow and seed layer, and the stage
  induction.
-/

public section

noncomputable section

namespace EulerPacketInduction

open Set Filter Euler.PacketInductionScales Euler.PacketLowConstants Euler.ParentNeighborThreshold
  Euler.PacketSourceScaleSequence
open scoped Topology

namespace Stage

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B}

/-- The inductive step of §5.7: the stage `n + 1` built from the stage `n`. At `n = 0`, the first
normal stage `j = J`, activated at time zero, it is `forwardNext`; for `n ≥ 1`, a stage `j > J`
with a positive history interval, it is `joinedNext`. Both apply Proposition 4.1 and then
Proposition 3.1 over the parent of the stage. -/
@[expose] def successor {n : ℕ} (P : Stage S n) (hq : requiredExponent ≤ q)
    (hB : commonThreshold gradientConstant hessianConstant ≤ B) : Stage S (n+1) := by
  cases n with
  | zero => exact P.forwardNext hq hB
  | succ n => exact P.joinedNext (Nat.succ_ne_zero n) hq hB

/-- The successor is activated at the target time `t_j = t_{j-1} + x_j/√(β a h_{j-1})` of (5.8)
of the stage. -/
private theorem successor_time {n : ℕ} (P : Stage S n) (hq : requiredExponent ≤ q)
    (hB : commonThreshold gradientConstant hessianConstant ≤ B) :
    (P.successor hq hB).time=P.nextTime := by
  cases n with
  | zero => exact P.forwardNext_time hq hB
  | succ n => exact P.joinedNext_time (Nat.succ_ne_zero n) hq hB

end Stage

variable {q : ℕ} {B : ℝ} (S : Scales (q : ℝ) B) (hq : requiredExponent ≤ q)
  (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- The stages of the induction for the scales `S` (§5.4–§5.7), by recursion: the first stage of
§5.6 at `n = 0`, then `Stage.successor`. Stage `n` is the state of §5.4 at the paper's stage
`j = J + n`. -/
@[expose] def stages : (n : ℕ) → Stage S n
  | 0 => S.firstStage
  | n+1 => (stages n).successor hq hB

/-- Stage `n + 1` is activated at the target time (5.8) of stage `n`. -/
theorem stages_time (n : ℕ) :
    (stages S hq hB (n+1)).time=(stages S hq hB n).nextTime :=
  (stages S hq hB n).successor_time hq hB

/-- For `n ≠ 0` the initial velocity of stage `n + 1` is that of stage `n` plus the oscillatory and
mean increments of its joined input. §6.1 sums these increments. -/
theorem stages_initial_step (n : ℕ) (hn : n ≠ 0) :
    (fun x ↦ (stages S hq hB (n+1)).state.evolution.velocity (0, x)) =
      (fun x ↦ (stages S hq hB n).state.evolution.velocity (0, x))+
      (((stages S hq hB n).joinedInput hn hq hB).high (frequency S.J S.X n)+
        ((stages S hq hB n).joinedInput hn hq hB).mean (frequency S.J S.X n)) := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => exact (stages S hq hB (n+1)).joinedNext_initial_velocity (Nat.succ_ne_zero n) hq hB

/-- The scales used by the construction: `Scales c B` with the exponent `c = requiredExponent` of
the neighbouring-label cost and the frequency floor `B = commonThreshold` of the forward and
joined steps. -/
abbrev ConstructionScales :=
  Scales (requiredExponent : ℝ) (commonThreshold gradientConstant hessianConstant)

/-- One choice of the scales of §5.2, from `exists_scales`. No constant is evaluated: the stages
use only the inequalities that `Scales` records. -/
def constructionScales : ConstructionScales :=
  Classical.choice (exists_scales (requiredExponent : ℝ)
    (commonThreshold gradientConstant hessianConstant) (Nat.cast_nonneg _))

/-- The stages for the chosen scales: `packets n` is the state of §5.4 at the paper's stage
`j = J + n`, whose parent is the solution `U_{j-1}`. §6 passes to the limit of their initial
data. -/
@[expose]
def packets (n : ℕ) : Stage constructionScales n := stages constructionScales le_rfl le_rfl n

/-- The central gradients grow without bound, as stated at the start of §6: the velocity gradient
of `packets n` at the origin at its activation time, `|∇U_{j-1}(t_{j-1}, 0)|`, tends to infinity.
For `n ≠ 0` it is at least `h_{j-1}/2` (`Stage.gradient_lower`), and `h_{j-1} ≥ n + 1`. -/
theorem packets_gradient_atTop :
    Tendsto (fun n ↦ (packets n).activationGradient) atTop atTop := Stage.gradient_atTop packets

end EulerPacketInduction
