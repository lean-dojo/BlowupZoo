/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMixedStageLimits.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.MixedJetBridge
public import Euler.Torus.Terminal.MixedLimits

/-!
# The limit of the stages is smooth up to the final time away from the lattice

Away from the lattice the oscillations vanish for large `j`, so the increments of the stages are
summable with all their derivatives. By
`TorusEuler.InductiveEulerStages.terminal_contDiffOn_of_mixed_increment_bounds`, if the stages
satisfy `HasTerminalMixedIncrementBounds` and their velocities converge uniformly on `[0, T] × ℝ³`
to `u`, then `u` is smooth on `[0, T] × (ℝ³ ∖ ℤ³)`. It also assumes `0 < T ≤ S_j`, `S_{j+1} ≤ S_j`,
`λ₀ ≥ 2` and `λ_j² ≤ λ_{j+1}`, where `[0, S_j]` is the time interval of the stage `j`.
`Euler.Torus.Terminal.AuxiliaryAssembly` applies it.

## Motivation

Is the solution smooth in time and space together up to the singular time `T`, away from the
singular point? Section 3 of the auxiliary note on terminal smoothness derives this from its
Lemma 1.2: on a compact set away from the origin the increments of the stages are summable
with every mixed derivative, on the closed time interval `[0, T_∞]`. This module proves the
statement for every family of stages with the bounds of Lemma 1.2: the uniform limit of the
stage velocities is smooth on `[0, T] × (ℝ³ ∖ ℤ³)`, the time `T` included. The smooth extension
through `T` of the auxiliary theorem starts from this fact. Question `euler-singular-time` of
the site.

## The idea

Fix a point `c` away from the lattice. On a small closed ball about `c` the oscillations vanish
for all large `j`, so there the mixed derivatives of `U_{j+1} - U_j` with `q` time derivatives
and `m` spatial derivatives are at most `λ_{j+1}⁻¹`. For a fixed total order `k` there are
finitely many pairs `(q, m)`, so the bounds hold together for large `j`, and the joint
derivative of order `k` is at most `2 ^ k λ_{j+1}⁻¹`. Each frequency is at least the square of the
one before, so these bounds are summable. Hence the stage velocities converge on `[0, T]` times
the ball with every joint derivative, and the limit is smooth there. Smoothness on
`[0, T] × (ℝ³ ∖ ℤ³)` is a local statement, so it follows.

## Main results

* **family** `TorusEuler.InductiveEulerStages.terminal_contDiffOn_of_mixed_increment_bounds`: let
  `s` be a family of stages with `0 < T ≤ S_j` and `S_{j+1} ≤ S_j` for all `j`, with `λ₀ ≥ 2` and
  `λ_j² ≤ λ_{j+1}`, and with the bounds of Lemma 1.2
  (`TorusEuler.InductiveEulerStages.HasTerminalMixedIncrementBounds`). If the stage velocities
  converge uniformly on `[0, T] × ℝ³` to `u`, then `u` is smooth on `[0, T] × (ℝ³ ∖ ℤ³)`, with
  derivatives taken within this set.
* **family** `TorusEuler.InductiveEulerStages.terminal_joint_jets_locally_of_mixed_increment_bounds`
  is the local form: under the same hypotheses every point `c` away from the lattice has a
  radius `r > 0` such that `u` is smooth on `[0, T]` times the closed ball of radius `r` about
  `c`, and the joint derivatives of every order of the stage velocities converge uniformly to
  those of `u` on this cylinder.

## Relations

The local statement combines
`TorusEuler.InductiveEulerStages.eventually_mixed_increment_le_near_offOrigin` and
`TorusEuler.InductiveEulerStages.terminal_joint_jets_of_increment_bounds` with
`TorusEuler.norm_iteratedFDerivWithin_uncurry_le_of_mixed` and the summability
`TorusEuler.reciprocal_inductive_frequency_tail` (`Euler.Torus.Limit.InductiveLimitAssembly`).
The global statement is a corollary of the local one. It strengthens Proposition 8.4 of the
paper, which gives limits of `u` and `∂ₜu` with all spatial derivatives, to all derivatives in
time and space. `TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep` applies it to the
stages of a scheduled construction and to the solution of Theorem 1.1, and
`TorusEuler.IsEulerSolution.hasSmoothOffOriginExtension` then extends the velocity through `T`.

## What stays open

The bounds of Lemma 1.2 are a hypothesis; the other modules of this folder prove them for the
scheduled constructions. The uniform convergence of the stage velocities on `[0, T] × ℝ³` is a
hypothesis too; it is a conclusion of
`TorusEuler.exists_theorem11Witness_of_inductiveEulerStages`
(`Euler.Torus.Limit.InductiveStages`). The result is smoothness up to `T` from
below: at `t = T` the time derivatives are one-sided, and nothing is said after `T` or at the
lattice. The Euler equations are not used.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Topology

namespace TorusEuler.InductiveEulerStages

/-- The sum of the actual increments converges with every joint derivative
on a closed cylinder about each point of the punctured lift. In detail: let `s` be a family of
stages and `T > 0` with `T ≤ S_j` and `S_{j+1} ≤ S_j` for all `j`, with `λ₀ ≥ 2` and
`λ_j² ≤ λ_{j+1}` for all `j`, and with the bounds of Lemma 1.2 of the auxiliary note
(`HasTerminalMixedIncrementBounds`). Let the stage velocities converge uniformly on
`[0, T] × ℝ³` to `u`, and let `c` be a point away from the lattice. Then there is `r > 0` such
that `u` is smooth on `S = [0, T] × closedBall c r`, and for every `k` the derivatives of order
`k` of the stage velocities within `S` converge uniformly on `S` to that of `u`.
`terminal_contDiffOn_of_mixed_increment_bounds` is the global form. The proof bounds the mixed
derivatives of `U_{j+1} - U_j` near `c` by `λ_{j+1}⁻¹`
(`eventually_mixed_increment_le_near_offOrigin`), hence the joint derivative of order `k` by
`2 ^ k * λ_{j+1}⁻¹` (`norm_iteratedFDerivWithin_uncurry_le_of_mixed`), and sums these bounds
(`terminal_joint_jets_of_increment_bounds`). -/
theorem terminal_joint_jets_locally_of_mixed_increment_bounds (s : InductiveEulerStages)
    {T : ℝ} (hT : 0 < T) (hSlab : ∀ j, T ≤ s.slab j)
    (hSlabDecrease : ∀ j, s.slab (j + 1) ≤ s.slab j)
    (hInit : 2 ≤ s.frequency 0) (hSquare : ∀ j, s.frequency j ^ 2 ≤ s.frequency (j + 1))
    (hBounds : s.HasTerminalMixedIncrementBounds)
    {u : Velocity} (hLimit : TendstoUniformlyOn (fun j => Function.uncurry (s.velocity j))
      (Function.uncurry u) atTop (Icc 0 T ×ˢ (univ : Set Vec3)))
    {c : Vec3} (hc : c ∈ offOrigin) :
    ∃ r > (0 : ℝ),
      let S := Icc 0 T ×ˢ closedBall c r
      ContDiffOn ℝ ∞ (Function.uncurry u) S ∧
        ∀ k : ℕ, TendstoUniformlyOn
          (fun j => iteratedFDerivWithin ℝ k (Function.uncurry (s.velocity j)) S)
          (iteratedFDerivWithin ℝ k (Function.uncurry u) S) atTop S := by
  have hRadius : Tendsto (fun j => (s.frequency j)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_add] using (reciprocal_inductive_frequency_tail hInit hSquare 0).1.tendsto_atTop_zero
  obtain ⟨r, hr, hMixed⟩ := s.eventually_mixed_increment_le_near_offOrigin hBounds hRadius hc
  have hFreq (j : ℕ) : 2 ≤ s.frequency j := by
    induction j with
    | zero => exact hInit
    | succ j ih => exact (by nlinarith : (2 : ℝ) ≤ s.frequency j ^ 2).trans (hSquare j)
  have hSum : Summable (fun j => (s.frequency (j + 1))⁻¹) := by
    simpa only [Nat.add_comm] using (reciprocal_inductive_frequency_tail hInit hSquare 1).1
  refine ⟨r, hr, s.terminal_joint_jets_of_increment_bounds hT hSlab hSlabDecrease
    hLimit hr (fun k => hSum.mul_left ((2 : ℝ) ^ k)) ?_⟩
  intro k
  have hSimult : ∀ᶠ j in atTop, ∀ q m : Fin (k + 1), ∀ t ∈ Icc 0 (s.slab (j + 1)),
      ∀ x ∈ closedBall c r,
        ‖iteratedFDeriv ℝ m.val (fun y => iteratedDerivWithin q.val
          (fun v => s.velocity (j + 1) v y - s.velocity j v y)
          (Icc 0 (s.slab (j + 1))) t) x‖ ≤ (s.frequency (j + 1))⁻¹ :=
    Filter.eventually_all.2 fun q => Filter.eventually_all.2 fun m => hMixed q.val m.val
  filter_upwards [hSimult] with j hj z hz
  let G (t : ℝ) (x : Vec3) := s.velocity (j + 1) t x - s.velocity j t x
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G)
      (Icc 0 (s.slab (j + 1)) ×ˢ (univ : Set Vec3)) :=
    (s.smooth (j + 1)).sub
      ((s.smooth j).mono (prod_mono_left (Icc_subset_Icc_right (hSlabDecrease j))))
  have ht : z.1 ∈ Icc 0 (s.slab (j + 1)) := Icc_subset_Icc_right (hSlab (j + 1)) hz.1
  apply norm_iteratedFDerivWithin_uncurry_le_of_mixed
    (hT.trans_le (hSlab (j + 1))) G hG (inv_nonneg.mpr (zero_le_two.trans (hFreq (j + 1)))) ht z.2
  intro q m hqm
  exact hj ⟨q, by omega⟩ ⟨m, by omega⟩ z.1 ht z.2 hz.2

/-- The closed-slab velocity of the same Euler limit is jointly smooth
away from the singular lattice, including on the terminal slice. In detail: let `s` be a family
of stages and `T > 0` with `T ≤ S_j` and `S_{j+1} ≤ S_j` for all `j`, with `λ₀ ≥ 2` and
`λ_j² ≤ λ_{j+1}` for all `j`, and with the bounds of Lemma 1.2 of the auxiliary note
(`HasTerminalMixedIncrementBounds`). If the stage velocities converge uniformly on
`[0, T] × ℝ³` to `u`, then `(t, x) ↦ u t x` is smooth on `[0, T] × (ℝ³ ∖ ℤ³)`, with derivatives
taken within this set. This is the convergence with every mixed derivative up to `T_∞` in
Section 3 of the note; `auxiliaryTerminalSmoothness_of_localTimeStep` applies it to the solution
of Theorem 1.1, and the extension through `T` is built from it. The proof restricts the local
statement `terminal_joint_jets_locally_of_mixed_increment_bounds` at each point. -/
theorem terminal_contDiffOn_of_mixed_increment_bounds (s : InductiveEulerStages)
    {T : ℝ} (hT : 0 < T) (hSlab : ∀ j, T ≤ s.slab j)
    (hSlabDecrease : ∀ j, s.slab (j + 1) ≤ s.slab j)
    (hInit : 2 ≤ s.frequency 0) (hSquare : ∀ j, s.frequency j ^ 2 ≤ s.frequency (j + 1))
    (hBounds : s.HasTerminalMixedIncrementBounds)
    {u : Velocity} (hLimit : TendstoUniformlyOn (fun j => Function.uncurry (s.velocity j))
      (Function.uncurry u) atTop (Icc 0 T ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ offOrigin) := by
  intro z hz
  obtain ⟨r, hr, hLocal, _⟩ := s.terminal_joint_jets_locally_of_mixed_increment_bounds
    hT hSlab hSlabDecrease hInit hSquare hBounds hLimit hz.2
  have hBall : z.2 ∈ closedBall z.2 r := mem_closedBall_self hr.le
  have hOpen : univ ×ˢ ball z.2 r ∈ 𝓝 z :=
    (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_self hr⟩
  apply (hLocal z ⟨hz.1, hBall⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hOpen] with w hw hwBall
  exact ⟨hw.1, ball_subset_closedBall hwBall.2⟩

end TorusEuler.InductiveEulerStages
