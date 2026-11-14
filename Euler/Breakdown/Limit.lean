/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Growth
import Euler.Construction.Parent.Evolution.Ordinary
import Euler.LocalTheory.Stability.VaryingHorizon
public import Euler.Construction.Stage.Inputs
public import Euler.Breakdown.Limit.Convergence

/-!
# §6.1 and §6.2 for a family of stages: the limiting datum and non-persistence

The arguments of §6.1 and §6.2 of the paper apply to any family `P : ∀ n, Stage S n` of stages,
whose parents are the solutions `U_{j-1}` with `j = J + n`. `Euler.Breakdown` uses them for the
family `EulerPacketInduction.packets`.

§6.2, non-persistence. Suppose that the initial velocities `U_{j-1}(0)` of a family of stages
converge in `H³` to `u₀`, and let `u` be an Euler evolution of `u₀` on an interval `[0, T₀]` that
contains the stage horizons. Each stage is compared with `u` on its own horizon
`[0, S_{j-1}] ⊆ [0, T₀]`. The `H³` stability estimate, which the paper derives from (6.5), makes
`U_{j-1} - u` small in `H³` there for large `j`, and `H³ ↪ C¹` keeps `∇U_{j-1}(t_{j-1}, 0)` near
the bounded values of `∇u` at the origin. So the activation gradients `|∇U_{j-1}(t_{j-1}, 0)|`
cannot tend to infinity (`EulerPacketInduction.Stage.false_of_evolution`). For a family
`P : ∀ n, Stage S n` they do (`EulerPacketInduction.Stage.gradient_atTop`), and every horizon is
at most the base horizon `S_base`, so no evolution on `[0, S_base]` starts from `u₀`. The paper
compares `U_j` with `u` on `[0, t_j]` under the assumption `T*(u₀) > T∞`. The assumption here, an
evolution on `[0, S_base]`, gives the upper bound `T* ≤ S_base` of (6.6), which suffices for
breakdown.

Reindexing. The scales of stage `1 + i` are those of (5.3) with `J + 1` in place of `J` and
`x_J` in place of `x₀` (`Euler.PacketSourceScaleSequence.scaleSequence_shift`).

§6.1, smooth convergence at the initial time. The initial velocity `U_J(0)` of stage `1`
(`EulerPacketInduction.Stage.initialBase`) is the fixed smooth part. For
`EulerPacketInduction.packets` it contains the base datum and the increments of the first packet
of §5.6 and of the first normal packet `j = J`. Each later packet adds the oscillatory and mean
increments (3.60) of its input (`EulerPacketInduction.Stage.initialTailInput`). With the
reindexed scales the increments are summable (`Euler.Breakdown.Limit.Convergence`), and their
sum with `U_J(0)` is the limit `u₀` of (6.3).

## Main definitions

* `EulerPacketInduction.Stage.initialTailInput`: the joined packet input of stage `1 + i`.
* `EulerPacketInduction.Stage.initialDataLimit`: the limit `u₀` of the initial velocities (6.3).

## Main results

* `EulerPacketInduction.Stage.false_of_evolution`: stages with `H³`-convergent initial data and
  divergent activation gradients exclude an Euler evolution of the limit on any interval that
  contains their horizons (§6.2).
* `EulerPacketInduction.Stage.no_euler_evolution_of_initial_H3`: no Euler evolution on the base
  horizon starts from a datum that is the `H³` limit of the stage data (§6.2).
* `Euler.PacketSourceScaleSequence.scaleSequence_shift`: shifting the scale sequence by `r`
  reindexes it.
* `EulerPacketInduction.Stage.initialDataLimit_Hm`: the stage data converge to the limit in every
  `H^s` (6.3).
* `EulerPacketInduction.Stage.initialDataLimit_no_euler`: no Euler evolution on the base horizon
  starts from the limit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.6, 6.1 and 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2, 16.3, 18 and 19.
-/

public section

section

/-! Non-persistence (§6.2). A family of packet stages with convergent `H³` initial data and
divergent activation gradients excludes an ordinary Euler evolution on any interval that contains
the stage horizons, in particular on the base horizon. Each stage is compared only on its own
horizon. -/

noncomputable section

namespace EulerPacketInduction.Stage

open Set Filter EulerLpTranslation EulerLpTranslation.SmoothL2Field Euler.PhysicalL2Scaling
  EulerOrdinarySobolev Euler.SmoothL2Series Euler.PacketInductionScales Euler.PacketBaseGuardScales
open scoped Topology

variable {c B : ℝ} {S : Scales c B}

/-- The contradiction of §6.2, for stages `Q n` (of any indices `k n`) whose horizons `S_{j-1}` are
at most `T₀`, whose initial velocities converge in `H³` to `u₀` and whose activation gradients
`|∇U_{j-1}(t_{j-1}, 0)|` tend to infinity: no Euler evolution `U` on `[0, T₀]` starts from `u₀`.
Compare the restriction of `U` to each stage horizon `[0, S_{j-1}]` with the stage solution
`U_{j-1}`. By `EulerOrdinarySobolev.Evolution.no_gradient_escape_of_initial_tendsto_varying` (the
`H³` stability estimate behind (6.5), and `H³ ↪ C¹`), the gradients do not tend to infinity. -/
theorem false_of_evolution {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {k : ℕ → ℕ} (Q : ∀ n, Stage S (k n))
    (hle : ∀ n, (Q n).parent.T ≤ T₀) (u₀ : ℝ^3 → ℝ^3)
    (hinit : Tendsto (fun n ↦ derivativeSum 3
      ((fun x ↦ (Q n).state.evolution.velocity (0, x)) - u₀)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n ↦ (Q n).activationGradient) atTop atTop)
    (U : Evolution T₀ hT₀) (hU₀ : (U.velocity ⟨0, le_rfl, hT₀⟩).field = u₀) : False := by
  let durations : ℕ → ℝ := fun n ↦ (Q n).parent.T
  let hD : ∀ n, 0 ≤ durations n := fun n ↦ (Q n).parent.T_pos.le
  let hDT : ∀ n, durations n ≤ T₀ := hle
  let V : ∀ n, Evolution (durations n) (hD n) :=
    fun n ↦ (Q n).state.regularity.ordinaryEvolution
  let times : ∀ n, Icc (0 : ℝ) (durations n) :=
    fun n ↦ ⟨(Q n).time, (Q n).time_nonneg, (Q n).time_lt.le⟩
  have hfield (n : ℕ) :
      (((U.restrictTime (durations n) (hD n) (hDT n)).difference (V n))
        ⟨0, le_rfl, hD n⟩).field = (fun x ↦ (Q n).state.evolution.velocity (0, x))-u₀ := by
    funext x
    rw [Evolution.difference, fieldSub_field]
    change ((Q n).state.regularity.velocity ⟨0, le_rfl, (Q n).parent.T_pos.le⟩).field x-
        (U.velocity ⟨0, le_rfl, hT₀⟩).field x = _
    rw [hU₀, ← (Q n).state.regularity.velocity_match ⟨0, le_rfl, (Q n).parent.T_pos.le⟩ x]
    rfl
  have hnorm (n : ℕ) :
      tensorNorm 3 ((U.restrictTime (durations n) (hD n) (hDT n)).difference
        (V n) ⟨0, le_rfl, hD n⟩) =
      derivativeSum 3 ((fun x ↦ (Q n).state.evolution.velocity (0, x))-u₀) := by
    rw [tensorNorm_eq_derivativeSum, hfield]
  have hlim : Tendsto (fun n ↦ tensorNorm 3
      ((U.restrictTime (durations n) (hD n) (hDT n)).difference (V n) ⟨0, le_rfl, hD n⟩))
      atTop (𝓝 0) := by
    simpa only [hnorm] using hinit
  have hno := U.no_gradient_escape_of_initial_tendsto_varying durations hD hDT V hlim times
  apply hno
  have hactual (n : ℕ) : ((V n).velocity (times n)).field =
      fun x ↦ (Q n).state.evolution.velocity ((Q n).time, x) :=
    funext (fun x ↦ ((Q n).state.regularity.velocity_match (times n) x).symm)
  have heq : (fun n ↦ ‖fderiv ℝ ((V n).velocity (times n)).field 0‖) =
      fun n ↦ (Q n).activationGradient := by
    funext n
    rw [hactual]
    rfl
  rw [heq]
  exact hgrad

variable (P : ∀ n, Stage S n) (u₀ : ℝ^3 → ℝ^3)
  (hinit : Tendsto (fun n ↦ derivativeSum 3
    ((fun x ↦ (P n).state.evolution.velocity (0, x)) - u₀)) atTop (𝓝 0))

include P hinit

/-- Non-persistence (§6.2): if the initial velocities of the stages converge in `H³` to `u₀`, no
Euler evolution on the base horizon `[0, S_base]` starts from `u₀`. -/
private theorem no_euler_evolution_of_initial_H3 :
    ¬ ∃ U : Evolution (baseHorizon S.J S.X) (baseHorizon_pos S.J S.one_le_J S.x_pos).le,
      (U.velocity ⟨0, le_rfl, (baseHorizon_pos S.J S.one_le_J S.x_pos).le⟩).field=u₀ := by
  rintro ⟨U, hU⟩
  exact false_of_evolution (baseHorizon_pos S.J S.one_le_J S.x_pos).le P
    (fun n ↦ (P n).horizon_le) u₀ hinit (gradient_atTop P) U hU

end EulerPacketInduction.Stage

end

end

section

/-! Exact reindexing of the scale sequence (5.3) after finitely many exceptional initial stages.
No new choice of asymptotic scales is made. -/

noncomputable section

namespace Euler.PacketSourceScaleSequence

open Euler.PacketSourceScaleChoice Euler.PacketUniformFrequencyScales

/-- The scale sequence after a shift by `r` is the scale sequence at `n + r`. -/
private theorem scaleSequence_shift (J : ℕ) (X : ℝ) (r n : ℕ) :
    scaleSequence (J+r) (scaleSequence J X r) n=scaleSequence J X (r+n) := by
  induction n with
  | zero => simp only [scaleSequence_zero, Nat.add_zero]
  | succ n ih =>
    rw [scaleSequence_succ, ih, show r+(n+1)=(r+n)+1 by omega, scaleSequence_succ, Nat.add_assoc]

/-- The frequency after a shift by `r`. -/
private theorem frequency_shift (J : ℕ) (X : ℝ) (r n : ℕ) :
    frequency (J+r) (scaleSequence J X r) n=frequency J X (r+n) := by
  simp only [frequency, scaleSequence_shift, Nat.add_assoc]

/-- The support scale after a shift by `r`. -/
private theorem supportScale_shift (J : ℕ) (X : ℝ) (r n : ℕ) :
    supportScale (J+r) (scaleSequence J X r) n=supportScale J X (r+n) := by
  simp only [supportScale, scaleSequence_shift, Nat.add_assoc]

/-- The parameter envelope of the shifted scales at `n` is the original envelope at `r + n`. -/
private theorem parameterEnvelope_shift (J : ℕ) (hJ : 1 ≤ J) (C c : ℝ) (p q : ℕ)
    (X : ℝ) (r n : ℕ) :
    parameterEnvelope (J+r) C c p q (scaleSequence J X r) n=
      parameterEnvelope J C c p q X (r+n) := by
  have he : J+r-1+n=J-1+(r+n) := by omega
  simp only [parameterEnvelope, scaleSequence_shift, Nat.add_assoc, he]

end Euler.PacketSourceScaleSequence

end

end

section

/-! Smooth convergence at the initial time (§6.1). The initial increments of a stage family have
one smooth `L²` limit in every Sobolev order. The finite exceptional prefix is retained in the
initial velocity of stage one. -/

noncomputable section

namespace EulerPacketInduction.Stage

open Set Filter Finset EulerLpTranslation EulerLpTranslation.SmoothL2Field Euler.PhysicalL2Scaling
  Euler.PacketInductionScales Euler.PacketLowConstants Euler.ParentNeighborThreshold
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketUniformFrequencyScales
  Euler.NormalPacketParameters Euler.TransverseFrameCoordinates Euler.PacketBaseGuardScales
open scoped Topology

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} (P : ∀ n, Stage S n)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- The joined packet input of stage `1 + i`, the packet `j = J + 1 + i` over `U_{J+i}`. Its
oscillatory and mean increments (3.60) form the `i`-th term of the series for `u₀`. -/
@[expose] def initialTailInput (i : ℕ) :
    Euler.PacketInitial.Input (referencePlane ((P (1+i)).joinedNormal (by omega))) :=
  (P (1+i)).joinedInput (by omega) hq hB

local notation "A" => initialTailInput P hq hB
local notation "J" => S.J+1
local notation "X" => scaleSequence S.J S.X 1

/-- The tail inputs satisfy the parameter bound. -/
theorem initialTail_parameter (i : ℕ) :
    (A i).parameterSize ≤ parameterEnvelope J (sourceConstant 4) 320 20 1000 X i := by
  rw [parameterEnvelope_shift S.J S.one_le_J (sourceConstant 4) 320 20 1000 S.X 1 i]
  exact (P (1+i)).joinedInput_parameterSize (by omega) hq hB

/-- The tail inputs have the prescribed support scale. -/
theorem initialTail_scale (i : ℕ) : (A i).parent.ell=supportScale J X i := by
  rw [supportScale_shift]
  exact (P (1+i)).joinedInput_scale (by omega) hq hB

/-- The tail inputs have normalized tilt at most two. -/
theorem initialTail_sigma (i : ℕ) : (A i).frame.sigma*scaleSequence J X i ≤ 2 := by
  rw [scaleSequence_shift]
  exact (P (1+i)).joinedInput_sigma_bound (by omega) hq hB

/-- The tail frequencies are at least four. -/
theorem four_le_frequency (i : ℕ) : 4 ≤ frequency J X i := by
  rw [frequency_shift]
  exact (S.normal_frequency (1+i)).four

/-- The tail inputs satisfy the frequency guard. -/
theorem initialTail_frequency (i : ℕ) : (A i).FrequencyGuard (frequency J X i) := by
  rw [frequency_shift]
  exact (P (1+i)).joinedInput_frequency (by omega) hq hB

/-- The initial velocity `U_J(0)` of stage one, the fixed part of the series for `u₀` (§6.1).
For `EulerPacketInduction.packets` it is the base datum with the increments of the first packet
of §5.6 and of the first normal packet `j = J`. -/
@[expose]
def initialBase : SmoothL2Field ℝ^3 := (P 1).state.regularity.velocity (P 1).parent.zeroTime

/-- The limit `u₀ = lim U_j(0)` of (6.3): `initialBase` plus the sum of the initial increments
of all later packets, as `Euler.PacketInitial.fullInitialLimit` with the reindexed scales. -/
@[expose] def initialDataLimit : SmoothL2Field ℝ^3 :=
  Euler.PacketInitial.fullInitialLimit A J (by have h := S.stage_large; omega)
    (sourceConstant 4) 320 (sourceConstant_pos 4) (by norm_num) 20 1000 X (S.one_le_scaleSequence 1)
    (initialTail_parameter P hq hB) (initialTail_scale P hq hB) (initialTail_sigma P hq hB)
    (four_le_frequency (S := S)) (initialTail_frequency P hq hB) (initialBase P)

variable (hstep : ∀ n (hn : n ≠ 0),
  (fun x ↦ (P (n + 1)).state.evolution.velocity (0, x)) =
    (fun x ↦ (P n).state.evolution.velocity (0, x)) +
      (((P n).joinedInput hn hq hB).high (frequency S.J S.X n) +
        ((P n).joinedInput hn hq hB).mean (frequency S.J S.X n)))

include hstep

/-- The initial velocity of stage `1 + N` is `initialBase` plus the first `N` increments, given
the step relation `hstep`. For `EulerPacketInduction.packets` that relation is
`EulerPacketInduction.stages_initial_step`. -/
private theorem initial_velocity_partial (N : ℕ) :
    (fun x ↦ (P (1+N)).state.evolution.velocity (0, x)) =
      (initialBase P).field+Euler.PacketInitial.initialPartial A J X N := by
  induction N with
  | zero =>
    funext x
    simpa only [Nat.add_zero, Euler.PacketInitial.initialPartial, sum_range_zero,
      Pi.add_apply, add_zero, initialBase, Euler.ParentPacketFrames.Parent.zeroTime] using
      (P 1).state.regularity.velocity_match (P 1).parent.zeroTime x
  | succ N ih =>
    rw [show 1+(N+1)=(1+N)+1 by omega, hstep (1+N) (by omega), ih]
    funext x
    simp only [Pi.add_apply, Euler.PacketInitial.initialPartial, sum_range_succ,
      frequency_shift, initialTailInput, add_assoc]

/-- The convergence (6.3): the initial velocities of the stages converge to `initialDataLimit`
in every `H^s`. The increments are summable by (6.1) and (6.2)
(`Euler.PacketInitial.fullInitialLimit_Hm`). -/
theorem initialDataLimit_Hm (s : ℕ) :
    Tendsto (fun n ↦ derivativeSum s
      ((fun x ↦ (P n).state.evolution.velocity (0, x))-(initialDataLimit P hq hB).field))
      atTop (𝓝 0) := by
  have hh := Euler.PacketInitial.fullInitialLimit_Hm A J (by have h := S.stage_large; omega)
    (sourceConstant 4) 320 (sourceConstant_pos 4) (by norm_num) 20 1000 X (S.one_le_scaleSequence 1)
    (initialTail_parameter P hq hB) (initialTail_scale P hq hB) (initialTail_sigma P hq hB)
    (four_le_frequency (S := S)) (initialTail_frequency P hq hB) (initialBase P) s
  have ht : Tendsto (fun n ↦ derivativeSum s
      ((fun x ↦ (P (1+n)).state.evolution.velocity (0, x))-(initialDataLimit P hq hB).field))
      atTop (𝓝 0) := by
    simpa only [initial_velocity_partial P hq hB hstep, initialDataLimit] using hh
  apply (tendsto_add_atTop_iff_nat 1).mp
  have heq : (fun n ↦ derivativeSum s
      ((fun x ↦ (P (n+1)).state.evolution.velocity (0, x))-(initialDataLimit P hq hB).field)) =
      (fun n ↦ derivativeSum s
        ((fun x ↦ (P (1+n)).state.evolution.velocity (0, x))-(initialDataLimit P hq hB).field)) :=
          by grind
  rw [heq]
  exact ht

/-- Non-persistence for the limit (§6.2): no Euler evolution on the base horizon `[0, S_base]`
starts from `initialDataLimit`. -/
theorem initialDataLimit_no_euler :
    ¬ ∃ U : EulerOrdinarySobolev.Evolution (baseHorizon S.J S.X)
        (baseHorizon_pos S.J S.one_le_J S.x_pos).le,
      (U.velocity ⟨0, le_rfl, (baseHorizon_pos S.J S.one_le_J S.x_pos).le⟩).field=
        (initialDataLimit P hq hB).field :=
  no_euler_evolution_of_initial_H3 P (initialDataLimit P hq hB).field
    (initialDataLimit_Hm P hq hB hstep 3)

end EulerPacketInduction.Stage

end

end
