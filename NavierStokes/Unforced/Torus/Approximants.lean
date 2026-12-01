/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsApproxSteps
public import NavierStokes.Unforced.FreqTr.VelocityRotate
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.Topology.Continuity

/-!
# The pieces of the profile orbit are approximated by finite combinations of test fields

The pieces of the orbit of a profile can be replaced, uniformly over all steps, by finite
combinations of test fields with one common support radius. `Breakdown.Periodic.approximantExists`
shows, under four hypotheses, that for every `k > 0` and `ε > 0` there are `b > 0` and an
approximant `A` of radius `b` with `‖A.r3Piece n - profilePiece n‖ ≤ ε` for all `n`
(`ApproximantExists`). The hypotheses, `Freq.TestDense` among them, are supplied by
`Breakdown.Periodic.breakdownOnTorus_of_profile` in `NavierStokes.Unforced.Torus.Main`, which passes
the result to `Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The comparison between `ℝ³` and the torus in the torus chain (question `unforced`) works with
compactly supported test fields, which can be transplanted into the periodicity cell. Can the
pieces of the orbit of a profile be replaced by finite combinations of test fields with one
common support radius, uniformly over all steps? This module proves it, the proposition
`Breakdown.Periodic.ApproximantExists`. It serves the transfer of the right inverse.

## The idea

With `k` steps per period, the pieces `p₀, …, p_{k-1}` of the orbit are continuous curves on a
compact interval with values in `Freq.X`. Taken together they form one continuous map into
`Freq.X^k`. The span of the embedded test fields is dense, so a finite partition of unity on
the interval gives continuous weights `ρₗ` with values in `[0, 1]` and points `xₗ` in the span
with `|∑ₗ ρₗ(t) xₗ - p(t)| ≤ ε` for all `t`. Each component of `xₗ` is the embedding of a test
field. The orbit is periodic up to a rotation, so the piece `n + k` is the rotated piece `n`,
and the piece `k j + i` is approximated by the same weights and the test fields pushed forward
`j` times by the isometry `R`. An isometry keeps the support radius and the norm, so one
radius `b` and one bound serve all `n`.

## Main results

* **all** `Breakdown.Periodic.approximantExists`: for every framework `F` on `Freq.X` that
  commutes with `rotX R`, every profile `W` whose embedding is an orbit of period `P`, every
  `k > 0` and `ε > 0` there are `b > 0` and an approximant `A` of step length
  `1 - e^(-P/k)` and radius `b` with `‖A.r3Piece n - profilePiece n‖ ≤ ε` for all `n`.
  Hypotheses: `Freq.TestDense`, `Freq.TestSpanSpec`, `Freq.EmbedRot`,
  `ProfilePieceStatement` (the arguments `Freq.EmbedLinear` and `Freq.RotationAlgebra` are not
  used in the proof).
* **all** `Breakdown.Periodic.Internal.Approximants.rot_iterate`: the `j`-fold push-forward of
  a test field by `R` is a test field with support in the same ball, and its embedding is the
  `j`-fold image under `rotX R`.
* **all** `Breakdown.Periodic.Internal.Approximants.profile_rot`: the piece `k j + i` of an
  orbit is the `j`-fold image of the piece `i` under `rotX R`.

## Relations

The structure `Breakdown.Periodic.Approximant` is defined in
`NavierStokes.Unforced.Torus.InverseDefs`, the proposition in
`NavierStokes.Unforced.Torus.StatementsApproxSteps`. The proof uses
`Breakdown.profilePiece` of the transfer folder and the rotation lemmas of
`NavierStokes.Unforced.FreqTr.VelocityRotate`. The result is the hypothesis `hApprox` of
`Breakdown.Periodic.torusBlowup_of_parts`, supplied in `NavierStokes.Unforced.Torus.Main`.
`NavierStokes.Unforced.Frac.TorusApproximants` reuses the internal lemmas.

The module uses the shared lemmas `PDE.Analysis.exists_sum_smul_sub_le_of_dense` of
`PDE.Analysis.Topology.Continuity`, and `PDE.Analysis.norm_iterate_linearIsometryEquiv` and
`PDE.Analysis.sum_smul_iterate_sub_eq_iterate` of `PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing inside the module: the theorem holds for every orbit of the stated kind. That the
embedding of a profile is an orbit is a hypothesis here; `Breakdown.embeddedProfileOrbit_holds`
proves it for a profile.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace Internal.Approximants

/-- If `Freq.EmbedRot` holds, the `j`-fold push-forward of a test field `φ` by `R` is a test field
with the embedding `(rotX R)^[j] (embedX φ)`. Here the support of `φ` lies in the closed ball of
radius `b` about the origin, and so does the support of the push-forward. -/
theorem rot_iterate (R : Space ≃ₗᵢ[ℝ] Space) (hER : Freq.EmbedRot) {b : ℝ} {φ : Space → Space}
    (hφ : IsTestField φ) (hb : tsupport φ ⊆ Metric.closedBall 0 b) (j : ℕ) :
    IsTestField ((pushForward R)^[j] φ) ∧ tsupport ((pushForward R)^[j] φ) ⊆ Metric.closedBall 0 b ∧
      Freq.embedX ((pushForward R)^[j] φ) = (⇑(Freq.rotX R))^[j] (Freq.embedX φ) := by
  induction j with
  | zero => simp [hφ, hb]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨Freq.Internal.VelocityRotate.test_pushForward R h1, ?_, ?_⟩
    · refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      have hy' : (pushForward R)^[j] φ (R.symm y) ≠ 0 := by
        intro h
        apply hy
        simp [pushForward, h]
      have := h2 (subset_tsupport _ (Function.mem_support.2 hy'))
      simpa using this
    · rw [← hER R _ (isDecayField_of_isTestField h1), h3, Function.iterate_succ_apply']

/-- If `ProfilePieceStatement` holds, the piece `k * j + i` of an orbit `w` of a framework `F` on
`Freq.X` is the `j`-fold image of the piece `i` under `rotX R`. Here `F` commutes with `rotX R`, `w`
is an orbit of period `P` for `rotX R`, `k > 0`, and the pieces are `F.profilePiece w P k`. -/
theorem profile_rot (hPP : ProfilePieceStatement) (F : MildFramework Freq.X)
    (R : Space ≃ₗᵢ[ℝ] Space) {w : ℝ → Freq.X} {P : ℝ} (hC : F.Commutes (Freq.rotX R))
    (hO : F.IsOrbit (Freq.rotX R) w P) {k : ℕ} (hk : 0 < k) (i j : ℕ)
    (t : Icc (0 : ℝ) (MildFramework.stepLength P k)) :
    F.profilePiece w P k (k * j + i) t = (⇑(Freq.rotX R))^[j] (F.profilePiece w P k i t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (hPP Freq.X F (Freq.rotX R) hC w P hO k hk (k * j + i)).2.2.2.1 t
    rw [show k * (j + 1) + i = k * j + i + k by ring, h, ih, Function.iterate_succ_apply']

end Internal.Approximants

/-- The pieces of a profile orbit are within `ε` of finite combinations of test fields with one
support radius `b`. The hypotheses are `Freq.TestDense`, `Freq.TestSpanSpec`, `Freq.EmbedRot` and
`ProfilePieceStatement`, a framework `F` on `Freq.X` that commutes with `rotX R`, and a profile
whose embedding is an orbit of period `P`; `Freq.EmbedLinear` and `Freq.RotationAlgebra` are not
used. The proof approximates the first `k` pieces at once by a partition of unity with values in the
span of the test fields (`exists_sum_smul_sub_le_of_dense`), and gets the piece `k j + i` from the
piece `i` by pushing the test fields forward `j` times with `R` (`rot_iterate`, `profile_rot`),
which keeps radius and norm. -/
theorem approximantExists (hTD : Freq.TestDense) (hTS : Freq.TestSpanSpec) (hER : Freq.EmbedRot)
    (_hEL : Freq.EmbedLinear) (_hRot : Freq.RotationAlgebra) (hPP : ProfilePieceStatement) :
    ApproximantExists := by
  intro F R W q C P hC hO _ k hk ε hε
  let f : C(Icc (0 : ℝ) (MildFramework.stepLength P k), Fin k → Freq.X) :=
    ⟨fun t i => F.profilePiece (fun s => Freq.embedX (W s)) P k i t,
      continuous_pi fun i => (F.profilePiece (fun s => Freq.embedX (W s)) P k i).continuous⟩
  have hS : Dense (Set.pi univ fun _ : Fin k => (Freq.testSpan : Set Freq.X)) :=
    dense_pi _ fun _ _ => hTD
  obtain ⟨m, ρ, x, hxS, hρ, hfx⟩ := exists_sum_smul_sub_le_of_dense f hS hε
  have hφ : ∀ l i, ∃ φ, IsTestField φ ∧ Freq.embedX φ = x l i :=
    fun l i => hTS _ (hxS l i (mem_univ _))
  choose φ hφT hφE using hφ
  have hr : ∀ l i, ∃ r, tsupport (φ l i) ⊆ Metric.closedBall 0 r :=
    fun l i => (Metric.isBounded_iff_subset_closedBall 0).1 (hφT l i).2.1.isCompact.isBounded
  choose r hr using hr
  have hle : ∀ (a : Fin m → Fin k → ℝ) l i, |a l i| ≤ ∑ l, ∑ i, |a l i| := by
    intro a l i
    calc |a l i| ≤ ∑ i, |a l i| :=
          Finset.single_le_sum (f := fun i => |a l i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ l, ∑ i, |a l i| :=
          Finset.single_le_sum (f := fun l => ∑ i, |a l i|)
            (fun l _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ l)
  have hb : ∀ l i, tsupport (φ l i) ⊆ Metric.closedBall 0 (1 + ∑ l, ∑ i, |r l i|) := by
    intro l i
    refine (hr l i).trans (Metric.closedBall_subset_closedBall ?_)
    linarith [le_abs_self (r l i), hle r l i]
  have hbpos : 0 < 1 + ∑ l, ∑ i, |r l i| := by positivity
  let idx : ℕ → Fin k := fun n => ⟨n % k, Nat.mod_lt n hk⟩
  have key := fun n l =>
    Internal.Approximants.rot_iterate R hER (hφT l (idx n)) (hb l (idx n)) (n / k)
  let A : Approximant (MildFramework.stepLength P k) (1 + ∑ l, ∑ i, |r l i|) :=
    { terms := m
      field := fun n l => (pushForward R)^[n / k] (φ l (idx n))
      isTest := fun n l => (key n l).1
      support := fun n l => (key n l).2.1
      weight := fun _ l => ρ l
      bound := by
        refine ⟨1 + ∑ l, ∑ i, |‖x l i‖|, fun n l => ⟨?_, ?_⟩⟩
        · rw [(key n l).2.2, norm_iterate_linearIsometryEquiv, hφE]
          linarith [le_abs_self ‖x l (idx n)‖, hle (fun l i => ‖x l i‖) l (idx n)]
        · have h0 : (0 : ℝ) ≤ ∑ l, ∑ i, |‖x l i‖| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          refine (ContinuousMap.norm_le _ (by linarith)).2 fun t => ?_
          rw [Real.norm_of_nonneg (hρ l t).1]
          linarith [(hρ l t).2] }
  refine ⟨1 + ∑ l, ∑ i, |r l i|, hbpos, A, fun n => ?_⟩
  refine (ContinuousMap.norm_le _ hε.le).2 fun t => ?_
  have hn : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hp := Internal.Approximants.profile_rot hPP F R hC hO hk (n % k) (n / k) t
  rw [hn] at hp
  have e1 : A.r3Piece n t =
      ∑ l, ρ l t • Freq.embedX ((pushForward R)^[n / k] (φ l (idx n))) := rfl
  have e2 : ∑ l, ρ l t • Freq.embedX ((pushForward R)^[n / k] (φ l (idx n))) =
      ∑ l, ρ l t • (⇑(Freq.rotX R))^[n / k] (x l (idx n)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(key n l).2.2, hφE]
  rw [ContinuousMap.sub_apply, e1, e2, hp, sum_smul_iterate_sub_eq_iterate,
    norm_iterate_linearIsometryEquiv]
  refine le_trans (le_of_eq ?_) ((norm_le_pi_norm (∑ l, ρ l t • x l - f t) (idx n)).trans (hfx t))
  congr 1
  simp [Finset.sum_apply, f, idx]

end Breakdown.Periodic
