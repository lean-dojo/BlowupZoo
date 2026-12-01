/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.ForceGevrey
import Questions.NavierStokes

/-!
# A schedule of cutoff scales with prescribed gaps

## Motivation

Question `force` (Hou's second question; thought experiment `no-force`): can the force be
removed near the singular point? A lower bound for the force of a flow needs a region where the
force is known. Near the singular point, between two consecutive cutoff scales of the stage
sum, the force is the Navier–Stokes residual of finitely many stages without their cutoffs.
This module asks: can the gaps between consecutive cutoff scales be prescribed, so that this
region covers a prescribed range of scales? For the stage fields of the construction they can:
for every sequence `g` there is a schedule `b` with `2 ^ (g J + 1) b J ≤ b (J + 1)` whose
fields have the properties of Theorem 1.1 at viscosity one. The lower bounds for the force are
in `NavierStokes.Robustness.StageWindow`, which imports this module.

## The idea

The flow is a sum `∑ⱼ χ(aⱼ q) Aⱼ` of stages, each cut off at its own scale `aⱼ` (Proposition 9.9;
this library cuts the term `j = 0` too). Where the cutoffs of the stages up to `J` are one and
the later ones are zero, the flow is the partial sum of the stages up to `J`, and its force is
the residual of that sum. For positive nondecreasing scales the cutoffs have these values near
every point where `q` is continuous and positive, `a_J q < 1/2` and `1 < a_(J+1) q`. The force
is the residual there if also `3/4 < t < 1` and `x` lies on the plateau of the spatial cutoff,
where the localization of Proposition 10.1 changes nothing.

The schedule of the proof of Theorem 1.1 is only known to satisfy `2 aⱼ ≤ aⱼ₊₁`, so the region
between two cutoffs can be a single level set of the scale `q`. This module gets any prescribed gaps
`2 ^ (g J + 1) b J ≤ b (J + 1)` without a change to the summation of Lemma 5.4: it inserts `g J`
zero stages after stage `J`. The stage estimates survive, each inserted stage doubles the scale once
more, and the cut sum of the padded stages is the cut sum of the stages at their positions.

## Main results

* **definition** `pad`, `lastStage`, `position`, `padEstimates`: a stage sequence with zero
  stages inserted, the last real stage at or before a position, the positions that insert `g J`
  zero stages after stage `J`, and the stage estimates of the padded sequences.
* **construction** `NavierStokes.StageWindow.exists_gapped_candidate`: for every sequence `g`
  (every budget `B`, every threshold `N0` at or above the geometric one) there are a schedule
  `b` with `0 < b J`, `2 ^ (g J + 1) b J ≤ b (J + 1)` and a force `f` such that the compact
  fields of Proposition 10.1 for the stages summed with `b` have the properties of Theorem 1.1
  at viscosity one, `f` is flat at `(1, 0)`, and `f` is the residual of the uncut stage-`J`
  field where `3/4 < t < 1`, `x` lies on the plateau of the spatial cutoff, `b J q < 1/2` and
  `1 < b (J + 1) q`. For `g J = 0` this region can be empty. The schedule is not computed.
* **general lemma** `NavierStokes.StageWindow.potentialSum_pad`: for every injective `σ`, all
  real scales `a`, every function `q` and every sequence `A` of functions with values in a real
  normed space, the cut sum of the sequence with zero stages inserted along `σ` is the cut sum
  of `A` with the scales `a (σ i)`.
* **general lemma** `NavierStokes.StageWindow.potentialSum_eventuallyEq_uncutPrefix`: for
  positive nondecreasing scales `a`, a function `q` that is continuous and positive at a point
  `x`, and every sequence `A` of functions with values in a real normed space: if
  `a J q(x) < 1/2` and `1 < a (J + 1) q(x)`, then near `x` the cut sum `∑ⱼ χ(aⱼ q) Aⱼ` is the
  uncut sum `A₀ + … + A_J`.
* **all** `NavierStokes.StageWindow.force_eq_residual`: let `u`, `p` be the compact velocity and
  pressure of Proposition 10.1 built from any fields `ASum`, `BSum`, `PSum`, and let a force
  `f` give them the properties of Theorem 1.1 at viscosity one. At a point `(t, x)` with
  `3/4 < t < 1` and `x` on the plateau of the spatial cutoff, near which `ASum`, `BSum`, `PSum`
  equal fields `A'`, `B'`, `P'`, the value `f (t, x)` is the Navier–Stokes residual of the
  velocity `curl A' + B'` and the pressure `P'`.

## Relations

* Uses the summation of the default library,
  `NavierStokes.GermCandidateAssembly.exists_candidate_witness_of_finite_stages`, with the stage
  estimates `NavierStokes.SelectedCandidateAssembly.estimates` of the construction, and
  `NavierStokes.LateRest.flatAt_compactForce` for the flatness of the force.
* Inside the module: `exists_gapped_candidate` applies the summation to the stages padded along
  `position g`, with `padEstimates` for their estimates. `potentialSum_pad` turns the cut sums
  of the padded stages into the cut sums of the stages with the scales at their positions, and
  `potentialSum_eventuallyEq_uncutPrefix` with `force_eq_residual` gives the force between two
  cutoffs. The gaps come from `pow_mul_le`.
* Used later: `NavierStokes.Robustness.StageWindow` uses `exists_gapped_candidate` and
  `two_pow_le_of_gap` of this module, in `NavierStokes.StageWindow.exists_stage_schedule`, and
  derives the lower bounds for the force from that schedule.
  `NavierStokes.GappedFlow.Flow.window` uses `potentialSum_eventuallyEq_uncutPrefix` and
  `force_eq_residual` of this module, and `NavierStokes.TruncatedFlow.directData` uses
  `zeroAngular`.

## What stays open

This module proves no lower bound for the force and nothing about Gevrey classes or
analyticity: it gives a schedule and the force between two cutoffs, and the bounds are in
`NavierStokes.Robustness.StageWindow`. The schedule of `exists_gapped_candidate` comes from an
existence statement and is not computed. Its fields are not claimed to be the witness that the
proof of `NavierStokesR3.breakdown` takes. The statements about flows are at viscosity one.

## Implementation notes

The padded data are fed to the summation without gaps of the default library,
`NavierStokes.GermCandidateAssembly.exists_candidate_witness_of_finite_stages`. This file uses
the two axis lemmas `initialPotential_axisZeroOn` and `positivePotential_axisZeroOn` of
`NavierStokes.Actual.Iteration.Candidate.Assembly`. The gains of the padded estimates are the
gains of the last real stage plus one; every component loss and the residual loss grow by one
and the background loss is unchanged, so the inserted stages have positive gain and the rates of
the real stages do not change. The default library also has the summation with a prescribed gap
function (`NavierStokes.SelectedCandidateAssembly.gapped_witness`); this module does not use it.

The declarations of this module are in the namespace `NavierStokes.StageWindow`, the namespace
of `NavierStokes.Robustness.StageWindow`, which imports this module and uses them.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.4: the cutoff scales; Proposition 9.9 and (9.21): the sum of the stages;
  Proposition 10.1: the compact fields.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.StageWindow

open ProblemStatement CorrectionInitialization
open MixedCandidateAssembly (StageEstimates)
open DiagonalJetBounds (uncutPrefix)
open MixedDiagonalResidual (uncutVelocity)

/-! ## Stage sequences with zero stages inserted -/

section Pad

variable {E V : Type*} {σ : ℕ → ℕ}

open Classical in
/-- The stage sequence `A` with zero stages inserted: stage `σ i` of `pad σ A` is `A i`, and
every stage whose index is not a value of `σ` is zero. It is used for injective `σ`. -/
def pad [Zero V] (σ : ℕ → ℕ) (A : ℕ → E → V) (j : ℕ) : E → V :=
  if h : ∃ i, σ i = j then A h.choose else 0

/-- Stage `σ i` of the padded sequence is stage `i` of the sequence, for injective `σ`. -/
theorem pad_apply [Zero V] (hσ : Function.Injective σ) (A : ℕ → E → V) (i : ℕ) :
    pad σ A (σ i) = A i := by
  have h : ∃ k, σ k = σ i := ⟨i, rfl⟩
  rw [pad, dite_eq_left h, hσ h.choose_spec]

/-- A stage of the padded sequence whose index is not a value of `σ` is zero. -/
theorem pad_of_forall_ne [Zero V] (A : ℕ → E → V) {j : ℕ} (h : ∀ i, σ i ≠ j) :
    pad σ A j = 0 := by
  rw [pad, dite_eq_right fun ⟨i, hi⟩ ↦ h i hi]

/-- A property of the zero field and of every stage holds for every stage of the padded
sequence. -/
theorem pad_cases [Zero V] {p : (E → V) → Prop} {A : ℕ → E → V} (h0 : p 0) (hA : ∀ i, p (A i))
    (j : ℕ) : p (pad σ A j) := by
  unfold pad
  split_ifs with h
  · exact hA _
  · exact h0

/-- A property of the zero field and of every stage after stage zero holds for every stage after
stage zero of the padded sequence, when `σ` is injective and `σ 0 = 0`. -/
theorem pad_succ_cases [Zero V] (hσ : Function.Injective σ) (h0 : σ 0 = 0)
    {p : (E → V) → Prop} {A : ℕ → E → V} (hz : p 0) (hA : ∀ i, p (A (i + 1))) (j : ℕ) :
    p (pad σ A (j + 1)) := by
  by_cases h : ∃ i, σ i = j + 1
  · obtain ⟨i, hi⟩ := h
    rw [← hi, pad_apply hσ]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun hc ↦ ?_
      rw [hc, h0] at hi
      exact absurd hi (Nat.succ_ne_zero j).symm
    exact hA k
  · rw [pad_of_forall_ne A fun i hi ↦ h ⟨i, hi⟩]
    exact hz

/-- The last index `i` with `σ i ≤ j`: the last stage of the original sequence at or before
position `j` of the padded sequence. It is used for strictly increasing `σ` with `σ 0 = 0`. -/
def lastStage (σ : ℕ → ℕ) (j : ℕ) : ℕ := Nat.findGreatest (fun i ↦ σ i ≤ j) j

/-- The last stage at or before position `j` sits at or before `j`. -/
theorem apply_lastStage_le (h0 : σ 0 = 0) (j : ℕ) : σ (lastStage σ j) ≤ j :=
  Nat.findGreatest_spec (P := fun i ↦ σ i ≤ j) (Nat.zero_le j) (by simp [h0])

/-- Every stage at or before position `j` is at most the last one. -/
theorem le_lastStage (hσ : StrictMono σ) {i j : ℕ} (h : σ i ≤ j) : i ≤ lastStage σ j :=
  Nat.le_findGreatest ((hσ.le_apply).trans h) h

/-- The last stage at or before position `σ i` is `i`. -/
theorem lastStage_apply (hσ : StrictMono σ) (h0 : σ 0 = 0) (i : ℕ) : lastStage σ (σ i) = i :=
  le_antisymm (hσ.le_iff_le.1 (apply_lastStage_le h0 (σ i))) (le_lastStage hσ le_rfl)

/-- The last stage is monotone in the position. -/
theorem lastStage_mono (hσ : StrictMono σ) (h0 : σ 0 = 0) : Monotone (lastStage σ) :=
  fun j _ hjk ↦ le_lastStage hσ ((apply_lastStage_le h0 j).trans hjk)

/-- The last stage tends to infinity with the position. -/
theorem tendsto_lastStage (hσ : StrictMono σ) : Tendsto (lastStage σ) atTop atTop :=
  tendsto_atTop_atTop.2 fun i ↦ ⟨σ i, fun _ hj ↦ le_lastStage hσ hj⟩

/-- The sum of the first `j + 1` stages of the padded sequence is the sum of the stages of the
original sequence up to the last one at or before position `j`. -/
theorem sum_pad [AddCommMonoid V] (hσ : StrictMono σ) (h0 : σ 0 = 0) (A : ℕ → E → V) (j : ℕ)
    (x : E) :
    ∑ k ∈ Finset.range (j + 1), pad σ A k x =
      ∑ i ∈ Finset.range (lastStage σ j + 1), A i x := by
  have himg : ∑ i ∈ Finset.range (lastStage σ j + 1), A i x =
      ∑ k ∈ (Finset.range (lastStage σ j + 1)).image σ, pad σ A k x := by
    rw [Finset.sum_image fun a _ b _ hab ↦ hσ.injective hab]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pad_apply hσ.injective]
  rw [himg]
  symm
  apply Finset.sum_subset
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi ⊢
    exact (hσ.monotone hi).trans (apply_lastStage_le h0 j)
  · intro k hk hnot
    rw [pad_of_forall_ne A fun i hi ↦ hnot ?_]
    · rfl
    · rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_iff.2
        (le_lastStage hσ (hi ▸ hk))), hi⟩

end Pad

/-- The uncut prefix of the padded sequence up to position `j` is the uncut prefix of the
original sequence up to the last stage at or before `j`. -/
theorem uncutPrefix_pad {E V : Type*} [NormedAddCommGroup V] {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (h0 : σ 0 = 0) (A : ℕ → E → V) (j : ℕ) :
    uncutPrefix (pad σ A) (j + 1) = uncutPrefix A (lastStage σ j + 1) := by
  funext x
  exact sum_pad hσ h0 A j x

/-- **The cut sum of a padded sequence is the cut sum of the sequence along `σ`.** For injective
`σ`, `∑ⱼ χ(aⱼ q) (pad σ A)ⱼ = ∑ᵢ χ(a (σ i) q) Aᵢ`: inserting zero stages changes the schedule of
the real stages and nothing else. -/
theorem potentialSum_pad {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : ℕ → ℕ}
    (hσ : Function.Injective σ) (a : ℕ → ℝ) (q : E → ℝ) (A : ℕ → E → V) :
    SolenoidalDiagonal.potentialSum a q (pad σ A) =
      SolenoidalDiagonal.potentialSum (fun i ↦ a (σ i)) q A := by
  funext x
  unfold SolenoidalDiagonal.potentialSum
  have hsupp : Function.support (fun j ↦ SolenoidalDiagonal.cutStage a q (pad σ A) j x) ⊆
      Set.range σ := by
    intro j hj
    by_contra hnot
    apply hj
    have hz : pad σ A j = 0 := pad_of_forall_ne A fun i hi ↦ hnot ⟨i, hi⟩
    simp [SolenoidalDiagonal.cutStage, hz]
  rw [← hσ.tsum_eq hsupp]
  refine tsum_congr fun i ↦ ?_
  simp only [SolenoidalDiagonal.cutStage, pad_apply hσ]

section Normed

variable {E V : Type*} [TopologicalSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The cut sum between two stages.** Let the scales `a` be positive and monotone, and let `q`
be continuous and positive at `x`. If `a J q x < 1/2` and `1 < a (J + 1) q x`, then near `x` the
cut sum `∑ⱼ χ(aⱼ q) Aⱼ` is the uncut sum `A₀ + … + A_J`: the cutoffs of the stages up to `J` are
one and the later cutoffs are zero. -/
theorem potentialSum_eventuallyEq_uncutPrefix {a : ℕ → ℝ} (hpos : ∀ j, 0 < a j)
    (hmono : Monotone a) {q : E → ℝ} {x : E} (hq : ContinuousAt q x) (hqpos : 0 < q x)
    (A : ℕ → E → V) (J : ℕ) (hlo : a J * q x < 1 / 2) (hhi : 1 < a (J + 1) * q x) :
    SolenoidalDiagonal.potentialSum a q A =ᶠ[𝓝 x] uncutPrefix A (J + 1) := by
  have hc (c : ℝ) : ContinuousAt (fun y ↦ c * q y) x := continuousAt_const.mul hq
  have h1 : ∀ᶠ y in 𝓝 x, a J * q y < 1 / 2 := (hc _).eventually (gt_mem_nhds hlo)
  have h2 : ∀ᶠ y in 𝓝 x, 1 < a (J + 1) * q y := (hc _).eventually (lt_mem_nhds hhi)
  have h3 : ∀ᶠ y in 𝓝 x, 0 < q y := hq.eventually (lt_mem_nhds hqpos)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have hterm : ∀ j, SolenoidalDiagonal.cutStage a q A j y =
      if j ∈ Finset.range (J + 1) then A j y else 0 := by
    intro j
    by_cases hj : j ∈ Finset.range (J + 1)
    · rw [ite_eq_left hj]
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      have hle : a j * q y ≤ a J * q y := mul_le_mul_of_nonneg_right (hmono hj) hy3.le
      have habs : |a j * q y| ≤ 1 / 2 := by
        rw [abs_of_nonneg (mul_nonneg (hpos j).le hy3.le)]
        linarith
      change SmoothCutoffs.cutoff (a j * q y) • A j y = _
      rw [SmoothCutoffs.cutoff_one_of_abs_le habs, one_smul]
    · rw [ite_eq_right hj]
      rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
      have hle : a (J + 1) * q y ≤ a j * q y := mul_le_mul_of_nonneg_right (hmono hj) hy3.le
      have hinv : 1 / a j ≤ q y := by
        rw [div_le_iff₀ (hpos j)]
        linarith
      change SmoothCutoffs.scaledCutoff (a j) (q y) • A j y = 0
      rw [SmoothCutoffs.scaledCutoff_zero_of_inv_le (hpos j) hinv, zero_smul]
  rw [SolenoidalDiagonal.potentialSum]
  simp only [hterm]
  rw [tsum_eq_sum (s := Finset.range (J + 1)) fun j hj ↦ ite_eq_right hj]
  exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj

end Normed

/-! ## The stage estimates of a padded sequence -/

section Estimates

variable {σ : ℕ → ℕ}

/-- The uncut velocity prefix of the padded sequences up to position `j` is the uncut velocity
prefix of the original sequences up to the last stage at or before `j`. -/
theorem uncutVelocity_pad (hσ : StrictMono σ) (h0 : σ 0 = 0) (A B : ℕ → VelocityField) (j : ℕ) :
    uncutVelocity (pad σ A) (pad σ B) j = uncutVelocity A B (lastStage σ j) := by
  unfold MixedDiagonalResidual.uncutVelocity
  rw [uncutPrefix_pad hσ h0, uncutPrefix_pad hσ h0]

/-- The component family of padded sequences is the padded component family. -/
theorem family_pad (σ : ℕ → ℕ) (A B : ℕ → VelocityField) (P : ℕ → PressureField)
    (c : MixedDiagonalSchedule.Component) :
    MixedDiagonalSchedule.family (pad σ A) (pad σ B) (pad σ P) c =
      pad σ (MixedDiagonalSchedule.family A B P c) := by
  fin_cases c <;> rfl

open Classical in
/-- **Stage estimates survive padding.** If the stage sequences `A`, `B`, `P` have stage
estimates, so have the sequences with zero stages inserted along a strictly increasing `σ` with
`σ 0 = 0`. The gain of position `j` is the gain of the last stage at or before `j`, plus one;
every component loss and the residual loss grow by one; the background loss is unchanged. -/
def padEstimates {h qbig : ℝ} {A B : ℕ → VelocityField} {P : ℕ → PressureField}
    (E : StageEstimates h qbig A B P) (hσ : StrictMono σ) (h0 : σ 0 = 0) :
    StageEstimates h qbig (pad σ A) (pad σ B) (pad σ P) where
  smooth c j := by
    rw [family_pad]
    exact pad_cases (p := fun f ↦ ContDiffOn ℝ ∞ f (CutStageEstimates.physicalSublevel h qbig))
      contDiffOn_const (fun i ↦ E.smooth c i) j
  gain j := E.gain (lastStage σ j) + 1
  gain_zero := by
    have h1 := E.gain_zero
    have h2 := E.gain_mono (Nat.zero_le (lastStage σ 0))
    linarith
  gain_pos j _ := by
    have h1 := E.gain_zero
    have h2 := E.gain_mono (Nat.zero_le (lastStage σ j))
    linarith
  gain_mono j k hjk := by
    have h1 := E.gain_mono (lastStage_mono hσ h0 hjk)
    dsimp only
    linarith
  gain_top := tendsto_atTop_add_const_right atTop 1 (E.gain_top.comp (tendsto_lastStage hσ))
  loss c m := E.loss c m + 1
  constant c j m := if ∃ i, σ i = j then E.constant c (lastStage σ j) m else 0
  logPower c j m := E.logPower c (lastStage σ j) m
  raw_bound c := by
    intro j hj m x hx hq
    dsimp only
    rw [family_pad]
    by_cases hj' : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj'
      have hi : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [h0] at hj
          omega
        · exact hi
      have hb := E.raw_bound c i hi m x hx hq
      have he : E.gain i + 1 - (E.loss c m + 1) = E.gain i - E.loss c m := by ring
      rw [pad_apply hσ.injective, lastStage_apply hσ h0, ite_eq_left ⟨i, rfl⟩, he]
      exact hb
    · rw [pad_of_forall_ne _ fun i hi ↦ hj' ⟨i, hi⟩, ite_eq_right hj']
      simp
  backgroundLoss := E.backgroundLoss
  residualLoss m := E.residualLoss m + 1
  finite_background J m := by
    rw [uncutVelocity_pad hσ h0]
    exact E.finite_background (lastStage σ J) m
  finite_residual J m := by
    have he : E.gain (lastStage σ J) + 1 - (E.residualLoss m + 1) =
        E.gain (lastStage σ J) - E.residualLoss m := by ring
    rw [uncutVelocity_pad hσ h0, uncutPrefix_pad hσ h0, he]
    exact E.finite_residual (lastStage σ J) m

end Estimates

/-! ## The padded stage data of the construction -/

section Data

/-- The zero angular data on a slow region: the zero scalar, with inner radius one. -/
def zeroAngular (U : Set DirectAngularDiagonal.Slow) : DirectAngularDiagonal.AngularData U where
  scalar := fun _ ↦ 0
  smooth := contDiffOn_const
  inner := fun _ ↦ 1
  inner_continuous := continuousOn_const
  inner_pos := fun _ _ ↦ one_pos
  vanishes := fun _ _ _ _ ↦ rfl

open Classical in
/-- The angular data `D` with zero data inserted: position `σ i` carries `D i`, every other
position carries `zeroAngular`. -/
def padData {U : Set DirectAngularDiagonal.Slow} (σ : ℕ → ℕ)
    (D : ℕ → DirectAngularDiagonal.AngularData U) (j : ℕ) : DirectAngularDiagonal.AngularData U :=
  if h : ∃ i, σ i = j then D h.choose else zeroAngular U

/-- The raw series of padded angular data is the padded raw series. -/
theorem rawSeries_padData {h qbig : ℝ} (σ : ℕ → ℕ)
    (D : ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h qbig)) :
    LocalAngularDiagonal.rawSeries (padData σ D) = pad σ (LocalAngularDiagonal.rawSeries D) := by
  funext j
  unfold LocalAngularDiagonal.rawSeries padData pad
  split_ifs with hj
  · rfl
  · funext w
    simp [zeroAngular, DirectAngularDiagonal.angularField]

/-- An initialized series with padded stages is the padded initialized series, for injective `σ`
with `σ 0 = 0`. -/
theorem initializedSeries_pad {σ : ℕ → ℕ} (hσ : Function.Injective σ) (h0 : σ 0 = 0)
    (base initial : VelocityField) (stages : ℕ → VelocityField) :
    GermCandidateAssembly.initializedSeries base initial
        (fun j ↦ pad σ (GermCandidateAssembly.initializedSeries base initial stages) (j + 1)) =
      pad σ (GermCandidateAssembly.initializedSeries base initial stages) := by
  funext j
  cases j with
  | zero =>
    have hz := pad_apply hσ (GermCandidateAssembly.initializedSeries base initial stages) 0
    rw [h0] at hz
    rw [hz]
    rfl
  | succ j => rfl

/-- Pressure stages with padded increments are the padded pressure stages, for injective `σ`
with `σ 0 = 0`. -/
theorem pressureStages_pad {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld) {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (h0 : σ 0 = 0) (upper : ℝ) (bandFloor : ℕ) (initial : PressureField)
    (stages : ℕ → PressureField) :
    MixedCandidateAssembly.pressureStages H v upper bandFloor initial
        (fun j ↦ pad σ (MixedCandidateAssembly.pressureStages H v upper bandFloor initial stages)
          (j + 1)) =
      pad σ (MixedCandidateAssembly.pressureStages H v upper bandFloor initial stages) := by
  funext j
  cases j with
  | zero =>
    have hz := pad_apply hσ
      (MixedCandidateAssembly.pressureStages H v upper bandFloor initial stages) 0
    rw [h0] at hz
    rw [hz]
    funext w
    rw [MixedCandidateAssembly.pressureStages_zero, MixedCandidateAssembly.pressureStages_zero]
  | succ j => exact MixedCandidateAssembly.pressureStages_succ H v upper bandFloor initial _ j

end Data

/-! ## The force where the cut sums are uncut prefixes -/

/-- **The force of compact fields near the singular point.** Let `(u, p, f, K)` have the
properties of Theorem 1.1 at viscosity one, with `u` and `p` the compact velocity and pressure
of Proposition 10.1 built from sums `ASum`, `BSum`, `PSum`. At a point `(t, x)` with
`3/4 < t < 1` and `x` on the plateau of the spatial cutoff, near which the three sums equal
fields `A'`, `B'`, `P'`, the force is the Navier–Stokes residual of the velocity
`curl A' + B'` and the pressure `P'`. -/
theorem force_eq_residual {ASum BSum A' B' : VelocityField} {PSum P' : PressureField}
    {f : VelocityField} {K : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties 1
      (R3CompactCandidate.velocity ASum BSum) (R3CompactCandidate.pressure PSum) f K)
    {t : ℝ} {x : ℝ^3} (ht : 3 / 4 < t) (ht1 : t < 1) (hx : x ∈ SpatialLocalization.plateau)
    (hA : ASum =ᶠ[𝓝 (t, x)] A') (hB : BSum =ᶠ[𝓝 (t, x)] B') (hP : PSum =ᶠ[𝓝 (t, x)] P') :
    f (t, x) =
      navierStokesResidual (fun z ↦ SpatialCurl.spatialCurl A' z + B' z) P' t x := by
  have hu : R3CompactCandidate.velocity ASum BSum =ᶠ[𝓝 (t, x)]
      fun z ↦ SpatialCurl.spatialCurl A' z + B' z := by
    have h1 := TimeLocalization.activatedVelocity_eventuallyEq_late
      (fun z ↦ SpatialLocalization.cutVelocity ASum z + SpatialLocalization.cutPotential BSum z)
      ht x
    have h2 : SpatialLocalization.cutVelocity ASum =ᶠ[𝓝 (t, x)] SpatialCurl.spatialCurl A' :=
      SpatialCurl.spatialCurl_eventuallyEq
        ((SpatialLocalization.cutPotential_eventuallyEq ASum (z := (t, x)) hx).trans hA)
    have h3 : SpatialLocalization.cutPotential BSum =ᶠ[𝓝 (t, x)] B' :=
      (SpatialLocalization.cutPotential_eventuallyEq BSum (z := (t, x)) hx).trans hB
    exact h1.trans (h2.add h3)
  have hp : R3CompactCandidate.pressure PSum =ᶠ[𝓝 (t, x)] P' :=
    (TimeLocalization.activatedPressure_eventuallyEq_late _ ht x).trans
      ((SpatialLocalization.cutPressure_eventuallyEq PSum (z := (t, x)) hx).trans hP)
  have hns := hc.navier_stokes t ⟨by linarith, ht1⟩ x
  have h1 : NavierStokesR3.ProblemStatement.navierStokesResidual 1
      (R3CompactCandidate.velocity ASum BSum) (R3CompactCandidate.pressure PSum) t x =
      navierStokesResidual (R3CompactCandidate.velocity ASum BSum)
        (R3CompactCandidate.pressure PSum) t x := by
    simp only [NavierStokesR3.ProblemStatement.navierStokesResidual, navierStokesResidual,
      one_smul]
  rw [← hns, h1]
  exact ResidualRegularity.residual_congr (z := (t, x)) hu hp

/-! ## Schedules and positions -/

/-- A schedule that at least doubles at every step grows by `2ᵏ` in `k` steps. -/
theorem pow_mul_le {a : ℕ → ℕ} (hd : ∀ j, 2 * a j ≤ a (j + 1)) (i k : ℕ) :
    2 ^ k * a i ≤ a (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc 2 ^ (k + 1) * a i = 2 * (2 ^ k * a i) := by ring
      _ ≤ 2 * a (i + k) := Nat.mul_le_mul_left 2 ih
      _ ≤ a (i + (k + 1)) := hd (i + k)

/-- A schedule with the gaps `2 ^ (g J + 1)` and a positive first scale is at least `2 ^ J` at
stage `J`. -/
theorem two_pow_le_of_gap {b g : ℕ → ℕ} (hpos : 0 < b 0)
    (hgap : ∀ J, 2 ^ (g J + 1) * b J ≤ b (J + 1)) (J : ℕ) : 2 ^ J ≤ b J := by
  induction J with
  | zero =>
    rw [pow_zero]
    exact hpos
  | succ J ih =>
    have h2 : 2 ≤ 2 ^ (g J + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (g J + 1) := Nat.pow_le_pow_right two_pos (by omega)
    calc 2 ^ (J + 1) = 2 * 2 ^ J := by ring
      _ ≤ 2 * b J := Nat.mul_le_mul_left 2 ih
      _ ≤ 2 ^ (g J + 1) * b J := Nat.mul_le_mul_right _ h2
      _ ≤ b (J + 1) := hgap J

/-- The positions that insert `g J` zero stages after stage `J`: `position g J` is the index of
stage `J` in the padded sequence. -/
def position (g : ℕ → ℕ) (J : ℕ) : ℕ := ∑ i ∈ Finset.range J, (g i + 1)

/-- Stage zero stays at position zero. -/
theorem position_zero (g : ℕ → ℕ) : position g 0 = 0 := by simp [position]

/-- Stage `J + 1` sits `g J + 1` positions after stage `J`. -/
theorem position_succ (g : ℕ → ℕ) (J : ℕ) : position g (J + 1) = position g J + (g J + 1) :=
  Finset.sum_range_succ _ _

/-- The positions are strictly increasing. -/
theorem position_strictMono (g : ℕ → ℕ) : StrictMono (position g) :=
  strictMono_nat_of_lt_succ fun J ↦ by
    rw [position_succ]
    omega

/-! ## A flow whose schedule waits between two stages -/

open NavierStokes.SelectedCandidateAssembly (initialPotential_axisZeroOn
  positivePotential_axisZeroOn)

section Candidate

variable {B N0 : ℕ}

/-- **A flow of the construction with prescribed gaps in its schedule.** Let `A`, `D`, `P` be
the potential, direct and pressure stages of the construction with budget `B` and threshold `N0`
above the geometric threshold, and let `g` be any sequence of natural numbers. There are a
schedule `b` of positive scales with `2 ^ (g J + 1) b J ≤ b (J + 1)` and a force `f` such that the
compact fields of Proposition 10.1 built from the cut sums `∑ⱼ χ(bⱼ q) Aⱼ`, `∑ⱼ χ(bⱼ q) Dⱼ`,
`∑ⱼ χ(bⱼ q) Pⱼ` have the properties of Theorem 1.1 at viscosity one with force `f`, `f` is flat
at the singular point `(1, 0)`, and for every stage `J` and every point `(t, x)` with
`3/4 < t < 1`, `x` on the plateau of the spatial cutoff, `b J q (t, x) < 1/2` and
`1 < b (J + 1) q (t, x)` the force `f (t, x)` is the Navier–Stokes residual at `(t, x)` of the
uncut stage-`J` field `(uncutVelocity A D J, uncutPrefix P (J + 1))`; for `g J = 0` the window
can be empty. For the selected budget and threshold these are the fields of the proof of
Theorem 1.1 with another schedule of cutoff scales; they are not claimed to be the witness that
the proof of `breakdown` takes. The schedule is not computed.
Why it matters: between two cutoffs the force is the residual of one uncut stage field. Proof
idea: insert `g J` zero stages after stage `J`; the stage estimates survive (`padEstimates`). -/
@[answers force : construction]
theorem exists_gapped_candidate (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (g : ℕ → ℕ) :
    ∃ b : ℕ → ℕ, (∀ J, 0 < b J) ∧ (∀ J, 2 ^ (g J + 1) * b J ≤ b (J + 1)) ∧
      ∃ f : VelocityField,
        NavierStokesR3.ProblemStatement.CandidateProperties 1
          (R3CompactCandidate.velocity
            (SolenoidalDiagonal.potentialSum (fun J ↦ ((b J : ℕ) : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h)
              (SelectedCandidateAssembly.potentialStages B N0 hN))
            (SolenoidalDiagonal.potentialSum (fun J ↦ ((b J : ℕ) : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h)
              (SelectedCandidateAssembly.directStages B N0 hN)))
          (R3CompactCandidate.pressure
            (SolenoidalDiagonal.potentialSum (fun J ↦ ((b J : ℕ) : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h)
              (SelectedCandidateAssembly.pressureStages B N0 hN)))
          f SpatialLocalization.supportCylinder ∧
        FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
        ∀ (J : ℕ) (t : ℝ) (x : ℝ^3), 3 / 4 < t → t < 1 → x ∈ SpatialLocalization.plateau →
          (b J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1 / 2 →
          1 < (b (J + 1) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) →
          f (t, x) = navierStokesResidual
            (uncutVelocity (SelectedCandidateAssembly.potentialStages B N0 hN)
              (SelectedCandidateAssembly.directStages B N0 hN) J)
            (uncutPrefix (SelectedCandidateAssembly.pressureStages B N0 hN) (J + 1)) t x := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hσ := position_strictMono g
  have h0 := position_zero g
  have hA : GermCandidateAssembly.potentialStages SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B
      (SelectedCandidateAssembly.initialPotential B N0)
      (fun j ↦ pad (position g) (SelectedCandidateAssembly.potentialStages B N0 hN) (j + 1)) =
      pad (position g) (SelectedCandidateAssembly.potentialStages B N0 hN) :=
    initializedSeries_pad hσ.injective h0
      (TailGaugePotential.entranceAlignedPotential SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B)
      (SelectedCandidateAssembly.initialPotential B N0)
      (SelectedCandidateAssembly.positivePotential B N0 hN)
  have hD : LocalAngularDiagonal.rawSeries
      (padData (position g) (SelectedCandidateAssembly.directData B N0 hN)) =
      pad (position g) (SelectedCandidateAssembly.directStages B N0 hN) :=
    rawSeries_padData (position g) (SelectedCandidateAssembly.directData B N0 hN)
  have hP : MixedCandidateAssembly.pressureStages SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B
      (SelectedCandidateAssembly.initialPressure B N0)
      (fun j ↦ pad (position g) (SelectedCandidateAssembly.pressureStages B N0 hN) (j + 1)) =
      pad (position g) (SelectedCandidateAssembly.pressureStages B N0 hN) :=
    pressureStages_pad SelectedPrimary.certificate SelectedPrimary.modulation hσ.injective h0
      SelectedPrimary.upper B (SelectedCandidateAssembly.initialPressure B N0)
      (SelectedCandidateAssembly.positivePressure B N0 hN)
  have E' : StageEstimates SelectedPrimary.h (SelectedCandidateConstruction.qbig B N0)
      (GermCandidateAssembly.potentialStages SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B
        (SelectedCandidateAssembly.initialPotential B N0)
        (fun j ↦ pad (position g) (SelectedCandidateAssembly.potentialStages B N0 hN) (j + 1)))
      (LocalAngularDiagonal.rawSeries
        (padData (position g) (SelectedCandidateAssembly.directData B N0 hN)))
      (MixedCandidateAssembly.pressureStages SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B
        (SelectedCandidateAssembly.initialPressure B N0)
        (fun j ↦ pad (position g) (SelectedCandidateAssembly.pressureStages B N0 hN)
          (j + 1))) := by
    rw [hA, hD, hP]
    exact padEstimates (SelectedCandidateAssembly.estimates B N0 hN) hσ h0
  -- The zero field has every property that the summation asks of a stage.
  have hzs {V : Type} [NormedAddCommGroup V] :
      MixedDiagonalExtensions.SublevelShrinkingSupport SelectedPrimary.h
        PhysicalStageSupport.patchOuterConstant (SelectedCandidateConstruction.qbig B N0)
        (0 : SpaceTime → V) := fun _ _ _ hne ↦ absurd rfl hne
  have hze {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ℝ^3) :
      Nonempty (JointResidualLimits.OneSidedExtension (0 : SpaceTime → V) x) :=
    MixedDiagonalExtensions.extension_of_eventually_zero (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨a, hs, ea, eb, ep, forcing, hF⟩ :=
    GermCandidateAssembly.exists_candidate_witness_of_finite_stages SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B
      (SelectedCandidateConstruction.qbig_pos B N0)
      (SelectedCandidateAssembly.initialPotential B N0)
      (fun j ↦ pad (position g) (SelectedCandidateAssembly.potentialStages B N0 hN) (j + 1))
      (padData (position g) (SelectedCandidateAssembly.directData B N0 hN))
      (SelectedCandidateAssembly.initialPressure B N0)
      (fun j ↦ pad (position g) (SelectedCandidateAssembly.pressureStages B N0 hN) (j + 1)) E'
      (SelectedCandidateAssembly.initialPotential_support B N0)
      (fun j ↦ pad_succ_cases hσ.injective h0
        (p := MixedDiagonalExtensions.SublevelShrinkingSupport SelectedPrimary.h
          PhysicalStageSupport.patchOuterConstant (SelectedCandidateConstruction.qbig B N0))
        (A := SelectedCandidateAssembly.potentialStages B N0 hN) hzs
        (fun i ↦ SelectedCandidateAssembly.positivePotential_support B N0 hN i) j)
      (fun j ↦ by
        rw [hD]
        exact pad_cases
          (p := MixedDiagonalExtensions.SublevelShrinkingSupport SelectedPrimary.h
            PhysicalStageSupport.patchOuterConstant (SelectedCandidateConstruction.qbig B N0))
          (A := SelectedCandidateAssembly.directStages B N0 hN) hzs
          (fun i ↦ SelectedCandidateAssembly.directStages_support B N0 hN i) j)
      (SelectedCandidateAssembly.initialPressure_support B N0)
      (fun j ↦ pad_succ_cases hσ.injective h0
        (p := MixedDiagonalExtensions.SublevelShrinkingSupport SelectedPrimary.h
          PhysicalStageSupport.patchOuterConstant (SelectedCandidateConstruction.qbig B N0))
        (A := SelectedCandidateAssembly.pressureStages B N0 hN) hzs
        (fun i ↦ SelectedCandidateAssembly.positivePressure_support B N0 hN i) j)
      (fun x hx hsmall j ↦ by
        rw [hA]
        exact pad_cases (p := fun k ↦ Nonempty (JointResidualLimits.OneSidedExtension k x))
          (A := SelectedCandidateAssembly.potentialStages B N0 hN) (hze x)
          (fun i ↦ (SelectedCandidateAssembly.endpoints B N0 hN).potential x hx hsmall i) j)
      (fun x hx hsmall j ↦ by
        rw [hD]
        exact pad_cases (p := fun k ↦ Nonempty (JointResidualLimits.OneSidedExtension k x))
          (A := SelectedCandidateAssembly.directStages B N0 hN) (hze x)
          (fun i ↦ (SelectedCandidateAssembly.endpoints B N0 hN).direct x hx hsmall i) j)
      (fun x hx hsmall j ↦ by
        rw [hP]
        exact pad_cases (p := fun k ↦ Nonempty (JointResidualLimits.OneSidedExtension k x))
          (A := SelectedCandidateAssembly.pressureStages B N0 hN) (hze x)
          (fun i ↦ (SelectedCandidateAssembly.endpoints B N0 hN).pressure x hx hsmall i) j)
      (initialPotential_axisZeroOn B N0)
      (fun j ↦ pad_succ_cases hσ.injective h0
        (p := GermCandidateAssembly.AxisZeroOn (MixedAxisPreservation.localDomain
          SelectedPrimary.h (SelectedCandidateConstruction.qbig B N0)))
        (A := SelectedCandidateAssembly.potentialStages B N0 hN)
        (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl)
        (fun i ↦ positivePotential_axisZeroOn B N0 hN i) j)
  obtain ⟨-, hpos, hdouble, hmono, -, -, -, -⟩ := hs
  have hcand := NavierStokesR3.SelectedCandidate.of_localized_fields hF.properties hF.smooth
  -- The cut sums of the padded stages are the cut sums of the stages along the positions.
  have hSA : SolenoidalDiagonal.potentialSum (fun J ↦ ((a (position g J) : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.potentialStages B N0 hN) =
      SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h)
        (GermCandidateAssembly.potentialStages SelectedPrimary.certificate
          SelectedPrimary.modulation SelectedPrimary.upper B
          (SelectedCandidateAssembly.initialPotential B N0)
          (fun j ↦ pad (position g) (SelectedCandidateAssembly.potentialStages B N0 hN)
            (j + 1))) := by
    rw [hA]
    exact (potentialSum_pad hσ.injective (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.potentialStages B N0 hN)).symm
  have hSD : SolenoidalDiagonal.potentialSum (fun J ↦ ((a (position g J) : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.directStages B N0 hN) =
      SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h)
        (LocalAngularDiagonal.rawSeries
          (padData (position g) (SelectedCandidateAssembly.directData B N0 hN))) := by
    rw [hD]
    exact (potentialSum_pad hσ.injective (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.directStages B N0 hN)).symm
  have hSP : SolenoidalDiagonal.potentialSum (fun J ↦ ((a (position g J) : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.pressureStages B N0 hN) =
      SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h)
        (MixedCandidateAssembly.pressureStages SelectedPrimary.certificate
          SelectedPrimary.modulation SelectedPrimary.upper B
          (SelectedCandidateAssembly.initialPressure B N0)
          (fun j ↦ pad (position g) (SelectedCandidateAssembly.pressureStages B N0 hN)
            (j + 1))) := by
    rw [hP]
    exact (potentialSum_pad hσ.injective (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.pressureStages B N0 hN)).symm
  have hcand' : NavierStokesR3.ProblemStatement.CandidateProperties 1
      (R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun J ↦ ((a (position g J) : ℕ) : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h)
          (SelectedCandidateAssembly.potentialStages B N0 hN))
        (SolenoidalDiagonal.potentialSum (fun J ↦ ((a (position g J) : ℕ) : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h)
          (SelectedCandidateAssembly.directStages B N0 hN)))
      (R3CompactCandidate.pressure
        (SolenoidalDiagonal.potentialSum (fun J ↦ ((a (position g J) : ℕ) : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h)
          (SelectedCandidateAssembly.pressureStages B N0 hN)))
      (NavierStokesR3.PositiveTimeForce.force (R3CompactCandidate.compactForce forcing))
      SpatialLocalization.supportCylinder := by
    rw [hSA, hSD, hSP]
    exact hcand
  have hbpos : ∀ J, (0 : ℝ) < ((a (position g J) : ℕ) : ℝ) := fun J ↦ Nat.cast_pos.2 (hpos _)
  have hbmono : Monotone fun J ↦ ((a (position g J) : ℕ) : ℝ) :=
    fun _ _ hij ↦ Nat.cast_le.2 (hmono.monotone (hσ.monotone hij))
  refine ⟨fun J ↦ a (position g J), fun J ↦ hpos _, fun J ↦ ?_, _, hcand',
    LateRest.flatAt_compactForce hF.smooth fun n ↦ by
      rw [hF.boundary_jets n 0, LateRest.boundaryLimits_zero],
    fun J t x ht ht1 hx hlo hhi ↦ ?_⟩
  · have h1 := pow_mul_le hdouble (position g J) (g J + 1)
    rw [← position_succ] at h1
    exact h1
  · have hw : ((t, x) : SpaceTime) ∈ PhysicalWaveSum.preterminal := ht1
    have hq := (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw).continuousAt
    have hqpos := PhysicalWaveSum.physicalQ_pos hh hh1 hw
    exact force_eq_residual
      (A' := uncutPrefix (SelectedCandidateAssembly.potentialStages B N0 hN) (J + 1))
      (B' := uncutPrefix (SelectedCandidateAssembly.directStages B N0 hN) (J + 1))
      (P' := uncutPrefix (SelectedCandidateAssembly.pressureStages B N0 hN) (J + 1))
      hcand' ht ht1 hx
      (potentialSum_eventuallyEq_uncutPrefix hbpos hbmono hq hqpos _ J hlo hhi)
      (potentialSum_eventuallyEq_uncutPrefix hbpos hbmono hq hqpos _ J hlo hhi)
      (potentialSum_eventuallyEq_uncutPrefix hbpos hbmono hq hqpos _ J hlo hhi)

end Candidate

end NavierStokes.StageWindow
