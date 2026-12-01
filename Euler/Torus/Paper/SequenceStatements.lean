/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperSequenceStatements.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.FiniteTimeSingularity

/-!
# Theorem 7.1: the common sequence of approximate solutions

## Motivation

Is there one sequence of approximate solutions with all the properties that the limit needs?
Theorem 7.1 of the paper (Section 7, in the numbering of the frozen manuscript) is the
induction of the construction. For every sufficiently large initial frequency `N` it gives
fields `U_j` and activation times `0 = t_1 = t_2 < t_3 < ...` with four properties: (T1) `U_j` is
smooth, odd, divergence free, with frequencies at most `2Λ_j`; (T2) bounds for `U_j`, its flow and
its residual; (T3) an upper bound for the pressure Hessian; (T4) the splitting of the gradient
at the origin and the values of the couplings and of the strength at the next activation time.
The times converge to a finite `T_∞` that every stage outlives, and the increments satisfy
(7.4). Section 8 takes the limit of this sequence. This module states the theorem in the form
of the paper, as one statement about the sequence that the library constructs.

## The idea

The library builds the sequence by recursion from the stationary shear: at each step the wave
over the last stage is selected (Section 6), the finite expansion over that stage is formed at
the depth `6 K_{j+1}` and cut off at the frequency `λ_j⁵` (Section 5), and the result is the next
stage. The records of the stages and of the waves between them carry the properties (T1) to
(T4) and (7.4) as fields, with Lean's index `n` for the field `U_n` and `n + 1` for the wave from
`U_n` to `U_{n+1}`. The theorem of this module reads these fields off and puts them in the
order and the indexing of the paper. The only argument is the convergence of the times: the
differences `t_{j+1} - t_j` are at most `τ_j`, and `4τ_{j+1} ≤ τ_j`, so the times converge to a
limit below every final time `S_j = t_j + 2τ_j`.

## Main results

* **definition** `TorusEuler.PaperTheorem71Conclusions`: for a construction and a time `T`, the
  conclusions of Theorem 7.1: `U_0` is the shear with tilt `ε_1`; `t_1 = t_2 = 0` and the later
  times increase strictly; `S_0 = 1` and `S_j = t_j + 2τ_j`; (T1), (T2), (T3) for every `n ≥ 0`;
  (T4) for every wave, with the crossing values (7.3); `T > 0`, `t_j → T` and `T < S_j` for all
  `j`; the support, the size and the vanishing before activation of the oscillations; and the
  increment bound (7.4) at the orders `m ≤ q_j`.
* **family** `TorusEuler.paperTheorem71_of_construction`: for every construction of the library
  over a schedule with `λ_0 ≥ 4¹⁶` whose base is the shear with tilt `ε_1 = (4 log λ_3)⁻²`, there
  is a time `T` with these conclusions.
* **construction** `TorusEuler.paperTheorem71`: Theorem 7.1. There are an exponent `b ≥ 1`, a
  nondecreasing positive threshold function with the floor (1.13), and a number `N₁` such that
  for every `N ≥ N₁` there are a schedule with `λ_0 = N`, a construction over it with the constant
  `C = 18 e³` in (7.3), and a time `T` with the conclusions of the theorem.

## Relations

`paperTheorem71` is `TorusEuler.exists_scheduledEulerConstruction_of_uniformPhysicalEstimates`
(`Euler.Torus.Induction.ScheduledConstruction`) with the estimates of
`TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts`
(`Euler.Torus.Induction.UniformStageEstimates`) and `TorusEuler.nonempty_laterPrimaryCosts`
(`Euler.Torus.FiniteTimeSingularity`), followed by `paperTheorem71_of_construction`. The limit of
the times is `TorusEuler.frequencySchedule_commonLifetime_of_halfLength_bounds`
(`Euler.Torus.Limit.InductiveStages`). The construction is
`TorusEuler.InductiveEulerConstruction` (`Euler.Torus.Induction.StageConstruction`) and the
scheduled one `TorusEuler.ScheduledEulerConstruction`. The main theorem
`TorusEuler.finiteTimeSingularity` is proved from the same construction and the same estimates,
through `TorusEuler.finiteTimeSingularity_of_laterPrimaryCosts`; it does not use this module, and
this module imports it only for the costs of the later waves. No other module uses the three
declarations; the authors' ledger lists `paperTheorem71` under Theorem 7.1.

## What stays open

The statement gives no value for `b`, for the threshold function or for `N₁`. The function `B` of
the paper is the threshold; that it bounds the constants of the estimates is part of how the
construction is built and is not a clause here. The indices are shifted: the field `U_n` has
Lean's index `n`, and the wave from `U_n` to `U_{n+1}` is wave `n + 1` of the paper. The support of
an oscillation is stated on `ℝ³`: every point where it does not vanish is within `λ_{j-1}⁻¹` of a
lattice point. The stages also carry facts that the paper has by definition (the Poisson
equation of the pressure, the residual as a Leray projection); they are not repeated in the
conclusions.
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

open MovingWaveVector (entry frame)

noncomputable section

variable {P : InductiveEulerParameters} (c : InductiveEulerConstruction P)

local notation "U" => c.stages.velocity
local notation "time" => c.stages.activation
local notation "S" => c.stages.slab
local notation "freq" => c.stages.frequency
local notation "O" => c.stages.oscillation

/-- The fields of the common sequence, with the indexing of frozen Theorem 7.1.
At index `j`, the paper's positive wave index is `j+1`.

For a construction `c` and a time `T` the record says, with `λ_n = freq n`, `t_n = time n`,
`S_n` the final time of the stage `n`, `L_n = 4 log λ_{n+1}`, `ε_n = L_{n+1}⁻²` and
`τ_n = λ_{n-1}^(-1/8) L_{n+1}³`:
* `startup`: `U_0` is the stationary shear with tilt `ε_1`;
* `initial_activations`, `activation_strict`: `t_1 = t_2 = 0` and `t_{j+2} < t_{j+3}`;
* `stage_slab`: `S_0 = 1` and `S_{j+1} = t_{j+1} + 2τ_{j+1}`;
* `stage_regular` (T1): `U_n` is smooth on `[0, S_n]`, has a label flow, and at each time is
  periodic, odd, divergence free, with frequencies at most `2 λ_n⁵`;
* `stage_size` (T2): `|U_n| ≤ λ_n`, the residual is at most `λ_{n+1}⁻³`, and the deformation of the
  flow and its inverse are at most `λ_n`;
* `pressure_upper` (T3): `D²π_n ≤ (∑_{i < n} λ_i⁻¹) Id`;
* `central_gradient`, `crossing_window`, `crossing_values` (T4): on `[t_{j+1}, S_{j+1}]`,
  `∇U_{j+1}(t, 0) = ∇U_j(t, 0) + χ̃_{j+1} a_{j+1} ⊗ κ_{j+1} + E` with `|E| ≤ λ_{j+1}^(-1/4)`;
  `0 ≤ t_{j+2} - t_{j+1} ≤ τ_{j+1}` and `χ̃_{j+1} = 1` on `[t_{j+2}, S_{j+1}]`; and at `t_{j+2}`, in
  the frame of wave `j + 1`, `η/ν = ε_{j+1}`, `π ≤ ν ≤ 4π` and
  `C⁻¹ λ_{j+1}^(1/4) ≤ σ ≤ C λ_{j+1}^(1/4) L_{j+2}²`, which is (7.3), with `C ≥ 2`
  (`strength_constant`);
* `lifetime`: `T > 0`, `t_j → T` and `T < S_j` for every `j`;
* `oscillation_support`, `oscillation_small`, `oscillation_before_activation`: on `[0, S_{j+1}]`
  the oscillation `O_{j+1}` vanishes farther than `λ_j⁻¹` from the lattice and is at most
  `λ_{j+1}⁻¹`, and `O_j = 0` on `[0, t_j]` for `j ≥ 2`;
* `increment`: for `m ≤ q_{j+1}`, `‖U_{j+1} - U_j - O_{j+1}‖_{C^{m,1/2}} ≤ λ_{j+1}⁻¹` on
  `[0, S_{j+1}]`, which is (7.4). -/
structure PaperTheorem71Conclusions (T : ℝ) : Prop where
  startup :
    U 0 = fun _ => stationaryShear (couplingRatioOfGain (4 * Real.log (freq 3)))
  initial_activations : time 1 = 0 ∧ time 2 = 0
  activation_strict : ∀ j : ℕ, time (j + 2) < time (j + 3)
  stage_slab : S 0 = 1 ∧ ∀ j : ℕ,
    S (j + 1) = time (j + 1) + 2 * (freq j ^ (-1 / 8 : ℝ) * (4 * Real.log (freq (j + 3))) ^ 3)
  stage_regular : ∀ n : ℕ,
    ContDiffOn ℝ ∞ (Function.uncurry (U n)) (Icc 0 (S n) ×ˢ (univ : Set Vec3)) ∧
      IsLabelFlowOn (U n) (c.stage n).flow (Icc 0 (S n)) ∧
      ∀ t ∈ Icc 0 (S n), SpatiallyPeriodic (U n t) ∧ Function.Odd (U n t) ∧
        (∀ x, divergence (U n t) x = 0) ∧
        RealTorusFourierBand (2 * freq n ^ 5) (c.stages.torusVelocity n t)
  stage_size : ∀ n : ℕ, ∀ t ∈ Icc 0 (S n),
    ‖c.stages.torusVelocity n t‖ ≤ freq n ∧
      (∀ x, ‖c.stages.residual n t x‖ ≤ freq (n + 1) ^ (-3 : ℝ)) ∧
      ∀ x : Vec3,
        let F := fderiv ℝ ((c.stage n).flow 0 t) x
        let G := fderiv ℝ ((c.stage n).flow t 0) ((c.stage n).flow 0 t x)
        ‖F‖ ≤ freq n ∧ ‖G‖ ≤ freq n ∧
          G.comp F = .id ℝ Vec3 ∧ F.comp G = .id ℝ Vec3
  pressure_upper : ∀ n : ℕ, ∀ t ∈ Icc 0 (S n), ∀ x v : Vec3,
    ⟪v, fderiv ℝ (gradient ((c.stage n).pressure t)) x v⟫_ℝ ≤
      (∑ i ∈ Finset.range n, (freq i)⁻¹) * ‖v‖ ^ 2
  central_gradient : ∀ j : ℕ, ∀ t ∈ Icc (time (j + 1)) (S (j + 1)),
    fderiv ℝ (U (j + 1) t) 0 =
      fderiv ℝ (U j t) 0 +
        c.centralWaves.cutoff (j + 1) t •
          (innerSL ℝ (c.centralWaves.waveVector (j + 1) t)).smulRight (c.centralWaves.amplitude (j + 1) t) +
        c.centralWaves.error (j + 1) t ∧
      ‖c.centralWaves.error (j + 1) t‖ ≤ freq (j + 1) ^ (-1 / 4 : ℝ)
  crossing_window : ∀ j : ℕ,
    0 ≤ time (j + 2) - time (j + 1) ∧
      time (j + 2) - time (j + 1) ≤ inductionHalfLength freq j ∧
      ∀ t ∈ Icc (time (j + 2)) (S (j + 1)), c.centralWaves.cutoff (j + 1) t = 1
  strength_constant : 2 ≤ c.centralWaves.strengthConstant
  crossing_values : ∀ j : ℕ,
    let t := time (j + 2)
    let E := frame (c.centralWaves.waveVector (j + 1)) (c.centralWaves.amplitude (j + 1)) t
    let B := fderiv ℝ (U j t) (0 : Vec3)
    let ν := entry E B 0 1
    let η := entry E B 2 1
    let σ := ‖c.centralWaves.amplitude (j + 1) t‖ * ‖c.centralWaves.waveVector (j + 1) t‖
    η / ν = couplingRatioOfGain (4 * Real.log (freq (j + 3))) ∧
      Real.pi ≤ ν ∧ ν ≤ 4 * Real.pi ∧
      c.centralWaves.strengthConstant⁻¹ * freq (j + 1) ^ (1 / 4 : ℝ) ≤ σ ∧
      σ ≤ c.centralWaves.strengthConstant * freq (j + 1) ^ (1 / 4 : ℝ) *
        (4 * Real.log (freq (j + 3))) ^ 2
  lifetime : 0 < T ∧ Tendsto time atTop (𝓝 T) ∧ ∀ j, T < S j
  oscillation_support : ∀ j : ℕ, ∀ t ∈ Icc 0 (S (j + 1)), ∀ x,
    O (j + 1) t x ≠ 0 → ∃ n : Fin 3 → ℤ, dist (latticeVector n) x ≤ (freq j)⁻¹
  oscillation_small : ∀ j : ℕ, ∀ t ∈ Icc 0 (S (j + 1)), ∀ x,
    ‖O (j + 1) t x‖ ≤ (freq (j + 1))⁻¹
  increment : ∀ j m : ℕ, m ≤ c.stages.order (j + 1) → ∀ t ∈ Icc 0 (S (j + 1)),
    let V := U (j + 1) t - U j t - O (j + 1) t
    SpatialHolderHalf m V ∧ spatialHolderHalfNorm m V ≤ (freq (j + 1))⁻¹
  oscillation_before_activation : ∀ j ≥ 2, ∀ t ∈ Icc 0 (time j), O j t = 0

private theorem paperSequence_older_velocity (j : ℕ) :
    (c.tip j).older.velocity = U j := by
  cases j <;> rfl

private theorem paperSequence_activation_strict (j : ℕ) : time (j + 2) < time (j + 3) := by
  have h := (c.centralWaves.crossing j).crossing_after_switch
  rw [c.centralWaves.crossing_time j] at h
  exact (lt_add_of_pos_right _ (one_div_pos.mpr (c.centralWaves.physical j).rate_pos)).trans h

/-- A physical construction certifies every quantitative clause of Theorem 7.1,
including the inverse deformation and the prescribed exit ratio.

Statement: let `c` be a construction over a schedule `P` with `P.frequency 0 ≥ 4¹⁶` whose first
field is the stationary shear with tilt `(4 log λ_3)⁻²`. Then there is a time `T` such that the
conclusions of Theorem 7.1 hold for `c` and `T`.

Use. `paperTheorem71` applies it to the construction over a schedule with large `λ_0`.

Proof. Each clause is a field of the stages or of the central waves of `c`, with the indices
of the paper. The time `T` is the limit of the activation times, which exists and lies below
every `S_j` because the differences are at most `τ_j` and `4τ_{j+1} ≤ τ_j`. -/
theorem paperTheorem71_of_construction
    (hFrequency : (4 : ℝ) ^ (16 : ℕ) ≤ P.frequency 0)
    (hStartup : c.base.stationary.velocity =
      fun _ => stationaryShear (couplingRatioOfGain (4 * Real.log (P.frequency 3)))) :
    ∃ T : ℝ, PaperTheorem71Conclusions c T := by
  -- the activation times converge to a positive limit `T` below every final time
  obtain ⟨T, hT, hActivation, _, hSlab, _⟩ :=
    frequencySchedule_commonLifetime_of_halfLength_bounds hFrequency c.lifetime.step
      c.stages.activation_zero c.stages.first_activation c.stages.second_activation (fun j => (c.stages.activation_step j).2)
      (paperSequence_activation_strict c) c.stages.slab_base c.stages.slab_step
  have hBase : 2 ≤ P.frequency 0 :=
    (by norm_num : (2 : ℝ) ≤ 4 ^ (16 : ℕ)).trans hFrequency
  have hMono : Monotone P.frequency := frequencySchedule_frequency_mono P.exponentParameter
    P.order P.frequency P.exponentParameter_ge (one_le_two.trans hBase) P.frequency_step
  refine ⟨T, { startup := hStartup
               initial_activations := ⟨c.stages.first_activation, c.stages.second_activation⟩
               activation_strict := paperSequence_activation_strict c
               stage_slab := ⟨c.stages.slab_base, c.stages.slab_step⟩
               stage_regular := ?_
               stage_size := ?_
               pressure_upper := fun n => (c.stage n).pressure_hessian
               central_gradient := fun j t ht => ⟨c.centralWaves.gradient_split j t ht, c.centralWaves.error_bound j t ht⟩
               crossing_window := ?_
               strength_constant := c.centralWaves.strengthConstant_ge
               crossing_values := ?_
               lifetime := ⟨hT, hActivation, hSlab⟩
               oscillation_support := c.stages.oscillation_support
               oscillation_small := c.stages.oscillation_bound
               increment := c.stages.correction_bound
               oscillation_before_activation := c.stages.oscillation_vanishes }⟩
  -- (T1): regularity, flow, parity, divergence and Fourier support of each stage
  · exact fun n => ⟨c.stages.smooth n, (c.stage n).deformation.flow, fun t ht =>
      ⟨c.stages.periodic_velocity n t, c.stages.odd n t ht, c.stages.divergence_free n t ht, c.stages.velocity_band n t ht⟩⟩
  -- (T2): size of the velocity, of the residual and of the deformation
  · intro n t ht
    refine ⟨c.stages.velocity_bound n t ht, ?_, ?_⟩
    · intro x
      have hn : 0 ≤ freq (n + 1) := zero_le_two.trans (hBase.trans (hMono (Nat.zero_le _)))
      have hr : freq (n + 1) ^ (-3 : ℝ) = ((freq (n + 1))⁻¹) ^ (3 : ℕ) := by
        rw [Real.rpow_neg hn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      rw [hr]
      exact c.stages.residual_bound n t ht x
    · intro x
      have hd := (c.stage n).deformation
      exact ⟨((hd.bounds t ht).2.1 x).2,
        ((hd.bounds t ht).2.2 ((c.stage n).flow 0 t x)).2, hd.fderiv_inverse ht x⟩
  -- (T4): the next activation time and the switch after it
  · exact fun j => ⟨(c.stages.activation_step j).1, (c.stages.activation_step j).2, c.centralWaves.cutoff_complete j⟩
  -- (T4): the ratio of the couplings, the first coupling and the strength at the crossing
  · intro j
    dsimp only
    have hr := (c.tip j).wave.ratio_at_crossing
    rw [paperSequence_older_velocity c j] at hr
    refine ⟨hr, (c.centralWaves.coupling_at_crossing j).1, (c.centralWaves.coupling_at_crossing j).2, ?_⟩
    simpa only [mul_comm ‖c.centralWaves.waveVector (j + 1) (time (j + 2))‖] using c.centralWaves.strength_at_crossing j

end

/-- The fixed parameter and threshold yield the full common sequence for
each sufficiently large initial frequency in frozen Theorem 7.1.

Statement (Theorem 7.1). There are a natural number `b ≥ 1`, a nondecreasing function
`threshold` and a number `N₁ ≥ threshold 1`, with `threshold q > 0` and
`4 K(q + 1)³ ≤ log (threshold q)` for `q ≥ 1`, where `K(s) = 320 b (s + 1)`, such that for every
`N ≥ N₁` there are a schedule `P` with exponent parameter `b`, threshold function `threshold` and
`λ_0 = N`, a construction over `P` whose constant in (7.3) is `18 e³`, and a time `T` for which
all conclusions of Theorem 7.1 hold. The threshold function plays the role of the function
`B` of Subsection 1.5.

Use. This is the induction of the paper as a single statement; the limit of Section 8 is taken
for the same construction.

Proof. The uniform estimates of one step give the schedule and the construction for every
large `N`; its first field is the shear with the tilt of the schedule, and
`paperTheorem71_of_construction` applies. -/
theorem paperTheorem71 :
    ∃ (b : ℕ) (threshold : ℕ → ℝ) (N₁ : ℝ),
      1 ≤ b ∧ Monotone threshold ∧ threshold 1 ≤ N₁ ∧
      (∀ q ≥ 1, 0 < threshold q ∧
        4 * (frequencyExponent b (q + 1) : ℝ) ^ 3 ≤ Real.log (threshold q)) ∧
      ∀ N ≥ N₁, ∃ (P : InductiveEulerParameters) (c : ScheduledEulerConstruction P) (T : ℝ),
        P.exponentParameter = b ∧ P.threshold = threshold ∧ P.frequency 0 = N ∧
          P.strengthConstant = 18 * Real.exp 3 ∧ PaperTheorem71Conclusions c.construction T := by
  obtain ⟨b, threshold, N₁, hMono, hSchedule⟩ :=
    exists_scheduledEulerConstruction_of_uniformPhysicalEstimates
      (uniformPhysicalEstimates_of_laterPrimaryCosts (Classical.choice nonempty_laterPrimaryCosts))
      ((4 : ℝ) ^ (16 : ℕ))
  obtain ⟨P₁, _, hb₁, ht₁, hf₁, _, _⟩ := hSchedule N₁ le_rfl
  refine ⟨b, threshold, N₁, hb₁ ▸ P₁.exponentParameter_ge, hMono, ?_, ?_, ?_⟩
  · rw [← ht₁, ← hf₁]
    exact P₁.initial_threshold
  · intro q hq
    rw [← ht₁, ← hb₁]
    exact ⟨P₁.threshold_pos q hq, P₁.threshold_floor q hq⟩
  · intro N hN
    obtain ⟨P, c, hb, ht, hf, hFloor, hStrength⟩ := hSchedule N hN
    have hStartup : c.construction.base.stationary.velocity =
        fun _ => stationaryShear (couplingRatioOfGain (4 * Real.log (P.frequency 3))) :=
      (congrArg (fun d : InductiveEulerStage P 0 0 => d.velocity) c.base.parent_eq).trans
        c.base.selected.parent_velocity
    obtain ⟨T, hT⟩ := paperTheorem71_of_construction c.construction hFloor hStartup
    exact ⟨P, c, T, hb, ht, hf, hStrength, hT⟩

end TorusEuler
