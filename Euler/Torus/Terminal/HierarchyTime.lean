/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalHierarchyTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteRecurrence
public import Euler.Torus.Hierarchy.DepthTail

/-!
# The recurrence between the levels of the expansion, with the mean sources in a weaker norm

The recurrence between the levels of an expansion over abstract operators still closes when the
source of the mean is measured in a second family of seminorms.
`TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_withMeanForce`: if the leading profile,
the two solves, the divergence correction and the source terms have their bounds,
`HierarchyNormRecurrence` holds. `TorusEuler.FiniteHierarchySolvers.velocity_sums_withMeanForce` and
`TorusEuler.FiniteHierarchySolvers.remainder_withMeanForce` then bound the oscillatory part and the
sum of the means from the level bounds, and the remainder from these and bounds for its terms.
`Euler.Torus.Terminal.SelectedHierarchyTime` applies all three, with the mean source at the time
order `q - 1`.

## Motivation

Theorem 5.6 of the paper is proved by an induction over the levels of the expansion, from a
recurrence between the norms of the profiles and of the sources of consecutive levels. Section
2 of the auxiliary note runs the same proof in the norms `J_q` that include time derivatives,
with one change: the mean correction at the time order `q` is bounded by its source at the
time order `q - 1`, which is (2.3) of the note, so the sources of the means and the residual of
the parent are measured in `J_{q-1}`. Does the recurrence still close when the sources of the
means are measured in a weaker norm than the means? This module proves that it does, for
abstract operators and norms, and derives the bounds for the oscillatory part, for the sum of
the means and for the remainder. It is the algebraic core of the time estimates for the
expansion in the proof of the auxiliary theorem on terminal smoothness.

## The idea

The recurrence never looks inside a profile. It records, for each level and each order, the
norms of the oscillation with its pressure, of the mean, of the divergence correction and of
the two sources, and it consists of inequalities between these numbers: the solves, the
divergence correction, and the bounds for the sources by products of entries of lower levels.
In the table of this module the entry for the source of the mean is computed with a second
family of norms, and all other entries with the first. Two rows of the recurrence involve
that entry. The mean solve bounds the mean in the first family by its source in the second,
which is the hypothesis on the mean solve. The bound for the source of the mean is needed in
the second family only, and it is supplied in that family. All other rows are as before. So
the recurrence has the same form, and the induction over the levels applies without change.
The oscillatory part and the sum of the means are then sums of the level bounds, and the
remainder is bounded from the level bounds and the products above the depth.

## Main results

* **definition** `TorusEuler.HierarchyMeasuredLevels.ofProfilesWithMeanForce`: the table of
  norms of the profiles of an expansion, with the source of the mean measured in a family
  `Uforce` of norms and everything else in the families `U`, `W` and `Wpressure`.
* **lemma** `TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_withMeanForce`: for the
  profiles that any finite solver builds from a leading profile, if the leading profile is
  bounded by `K L λ^(-5/4)`, the mean solve is bounded from `Uforce` at one order more, the
  divergence correction gains `λ⁻¹` at one order more, the transverse solve is bounded by
  `K L` times its source, and the terms of the sources have their bounds
  (`HierarchySourceTermBounds`), then the table satisfies `HierarchyNormRecurrence`.
* **lemma** `TorusEuler.FiniteHierarchySolvers.velocity_sums_withMeanForce`: if the levels `1` to
  `P` satisfy `HierarchyLevelBound` with a constant `C` at an order `n`, with `λ ≥ 1` and
  `L ≥ 1`, then the oscillatory part of the velocity of the expansion is at most
  `2 P C L² λ^(-5/4)` in `W n` and the sum of the means at most `P C L⁶ λ^(-5/2)` in `U n`.
* **lemma** `TorusEuler.FiniteHierarchySolvers.remainder_withMeanForce`: if moreover
  `L⁶ λ^(-1/12) ≤ 1`, the level bounds hold at the order `n + 1`, and the linear term and the
  products of the remainder have their bounds, then the remainder is at most a constant times
  `λ^(-5/4 - 2P/3)` in `U n`, with no power of `L`.

## Relations

The table without the second family is `TorusEuler.HierarchyMeasuredLevels.ofProfiles`, and the
recurrence and the level bounds are `TorusEuler.HierarchyNormRecurrence` and
`TorusEuler.HierarchyLevelBound` (`Euler.Torus.Hierarchy.LevelBounds`). The first lemma is the
counterpart of `TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_from_terms`
(`Euler.Torus.Hierarchy.ConcreteRecurrence`), where the mean and its source are measured in
the same family. The remainder is bounded with
`TorusEuler.hierarchy_depth_tail_of_measuredProducts` (`Euler.Torus.Hierarchy.DepthTail`). The
three lemmas are applied in `Euler.Torus.Terminal.SelectedHierarchyTime` with `U` and `W` the
unweighted and weighted norms `J_q` and `Uforce` the unweighted norm `J_{q-1}`; the bounds of
the sum (5.37) and of the remainder (5.38) in the time norms come from the last two.

## What stays open

All analytic estimates are hypotheses: the bound for the leading profile, for the mean solve,
for the transverse solve, for the divergence correction and for the terms of the sources. They
are proved in the modules `Euler.Torus.Terminal.MeanGain`,
`Euler.Torus.Terminal.InductiveTransverseTime`, `Euler.Torus.Terminal.SelectedRelayTime`,
`Euler.Torus.Terminal.HierarchySourceTime` and `Euler.Torus.Terminal.InductiveTerminalLeadingTime`.
The level bounds themselves follow from the recurrence by the induction of
`Euler.Torus.Hierarchy.LevelBounds`, which this module does not repeat.
-/

@[expose] public section

namespace TorusEuler

noncomputable section

variable {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- Measure the mean source one time order below the mean velocity. All
other rows use the ordinary profile measurements. In detail: the table of norms of the profiles
`u` of an expansion of depth `P`, as `HierarchyMeasuredLevels.ofProfiles` builds it from the
family `U` for the means, `W` for the oscillatory profiles and `Wpressure` for their pressures,
except that the entry `meanSource` is computed with the family `Uforce`. In the application `U`
is the unweighted time norm of order `q` and `Uforce` that of order `q - 1`, as in (2.3) of the
auxiliary note. The recurrence between the levels in the time norms is stated for this
table. -/
def HierarchyMeasuredLevels.ofProfilesWithMeanForce
    (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q) (P : ℕ)
    (completionSwitch residual : E) (freq : ℝ) (hf : 0 ≤ freq)
    (U Uforce W : ℕ → Seminorm ℝ E) (Wpressure : ℕ → Seminorm ℝ Q) : HierarchyMeasuredLevels :=
  let s := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq hf (fun n => U n) (fun n => W n) (fun n => Wpressure n)
      (fun n => apply_nonneg (U n)) (fun n => apply_nonneg (W n))
      (fun n => apply_nonneg (Wpressure n))
  let sforce := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch residual freq hf (fun n => Uforce n) (fun n => W n) (fun n => Wpressure n)
      (fun n => apply_nonneg (Uforce n)) (fun n => apply_nonneg (W n))
      (fun n => apply_nonneg (Wpressure n))
  { s with
    meanSource := sforce.meanSource
    nonneg := fun n p => ⟨(s.nonneg n p).1, (sforce.nonneg n p).2.1, (s.nonneg n p).2.2⟩ }

set_option maxHeartbeats 2200000 in
/-- The mixed quantitative recurrence applies to the actual selected
hierarchy. In the mean-source terms the complete field is measured at
the higher order, while the force and the old residual use the lower
seminorm. Thus the lower-order residual estimate suffices. Precisely: let `S` be the solvers of
an expansion over abstract operators `A`, let `u` be the profiles that `S.construct` builds at
the depth `P ≥ 1` from a leading profile, and let `s` be the table
`HierarchyMeasuredLevels.ofProfilesWithMeanForce` for families `U`, `Uforce`, `W`, `Wpressure`
of norms. Assume, with `freq, L, K ≥ 0` and for the orders up to `H`: the leading profile and
`freq` times its pressure are at most `K * L * freq ^ (-5 / 4)` in `W`; the mean solve satisfies
`U n B ≤ K * L * Uforce (n + 1) f`; the divergence correction of a profile of zero average
satisfies `W n (C[v]) ≤ K * L * freq⁻¹ * W (n + 1) v`; the transverse solve satisfies
`s.osc n p ≤ K * L * s.oscSource n p` at the levels `2` to `P`; and the terms of the sources
satisfy `HierarchySourceTermBounds` with `Uforce` and `W`. Then `HierarchyNormRecurrence` holds
for `s`. The induction over the levels of the paper's Theorem 5.6 then gives the level bounds
in the time norms. The proof checks the rows of the recurrence one by one. The row for the
source of the mean is obtained in the family `Uforce`, and the row of the mean solve is the
hypothesis on the mean solve. -/
theorem FiniteHierarchySolvers.construct_normRecurrence_withMeanForce
    {A : HierarchyOperators E Q} (S : FiniteHierarchySolvers A) {P H : ℕ} (hP : 1 ≤ P)
    (completionSwitch residual : E) (hR : A.average residual = residual)
    (leading : HierarchyTransverseOutput A) {freq L K : ℝ} (hf : 0 ≤ freq)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (U Uforce W : ℕ → Seminorm ℝ E)
    (Wpressure : ℕ → Seminorm ℝ Q) (divProduct : ℕ → ℕ → E)
    (hSeed : ∀ n ≤ H, W n leading.V + freq * Wpressure n leading.p ≤
      K * L * freq ^ hierarchyOscExponent 1)
    (hMean : ∀ n, n + 1 ≤ H → ∀ f hf', U n (S.solveMean f hf').val.B ≤ K * L * Uforce (n + 1) f)
    (hComplete : ∀ n, n + 1 ≤ H → ∀ v, A.average v = 0 →
      W n (S.complete v) ≤ K * L * freq ^ (-1 : ℝ) * W (n + 1) v) :
    let u := S.construct P completionSwitch residual hR leading
    let s := HierarchyMeasuredLevels.ofProfilesWithMeanForce A u P completionSwitch residual freq hf U Uforce W Wpressure
    (∀ n ≤ H, ∀ p ∈ Finset.Icc 2 P, s.osc n p ≤ K * L * s.oscSource n p) →
    HierarchySourceTermBounds A u completionSwitch residual divProduct Uforce W s freq L K P H (some L) →
    HierarchyNormRecurrence s freq L K P H (some L) := by
  intro u s hOsc hTerms
  obtain ⟨hV, hp, _, _⟩ := S.construct_leading P completionSwitch residual hR leading
  change u.V 1 = leading.V at hV
  change u.p 1 = leading.p at hp
  have htransverse (p : ℕ) (hpm : p ∈ Finset.Icc 1 P) : A.average (u.V p) = 0 := by
    by_cases h₁ : p = 1
    · subst p
      rw [hV]
      exact leading.average_V
    · have hpy : p ∈ Finset.Icc 2 P := by
        obtain ⟨hmin, hmax⟩ := Finset.mem_Icc.mp hpm
        exact Finset.mem_Icc.mpr ⟨by omega, hmax⟩
      obtain ⟨hs, hv, _⟩ := S.construct_transverse_selected hpy completionSwitch residual hR leading
      change u.V p = _ at hv
      rw [hv]
      exact (S.solveTransverse _ hs).val.average_V
  refine ⟨?_, ?_, ?_, ?_, ?_, hOsc, ?_, ?_, ?_⟩
  -- the leading profile
  · intro n hn
    change W n (u.V 1) + freq * Wpressure n (u.p 1) ≤ _
    rw [hV, hp]
    exact hSeed n hn
  -- level one has no sources and no mean
  · intro n
    exact S.construct_measured_seedZeros hP completionSwitch residual hR leading hf U W Wpressure n
  -- the source of the mean, measured with `Uforce` at the order `n`
  · intro n hn p hpm
    let meanNorm (m : ℕ) := if m = n then Uforce m else U m
    have hnext : n + 1 ≠ n := by omega
    have hYY := hTerms.mean_YY n hn p hpm
    have hdiv := hTerms.mean_divY n hn p hpm
    have hBB := hTerms.mean_BB n hn p hpm
    have hrest := hTerms.residual_bound n hn
    have h := HierarchyMeasuredLevels.ofProfiles_meanForcing_of_average_eq_withResidualLoss A u hpm n completionSwitch
      residual hf (some L) meanNorm W Wpressure divProduct (hTerms.mean_exact p hpm)
      (by simpa [meanNorm, hnext, HierarchyMeasuredLevels.ofProfilesWithMeanForce,
        HierarchyMeasuredLevels.ofProfiles, s] using hYY)
      (by simpa [meanNorm, hnext, HierarchyMeasuredLevels.ofProfilesWithMeanForce,
        HierarchyMeasuredLevels.ofProfiles, s] using hdiv)
      (by simpa [meanNorm, hnext, HierarchyMeasuredLevels.ofProfilesWithMeanForce,
        HierarchyMeasuredLevels.ofProfiles, s] using hBB)
      (fun _ => by simpa [meanNorm] using hrest)
    simpa [meanNorm, hnext, HierarchyMeasuredLevels.ofProfilesWithMeanForce,
      HierarchyMeasuredLevels.ofProfiles, s] using h
  -- the mean solve: the mean in `U` from its source in `Uforce`
  · intro n hn p hpm
    let f := -A.average (A.sourceBeforeMean u P completionSwitch p) - (if p = 2 then residual else 0)
    obtain ⟨hf', heq, _⟩ := S.construct_mean_selected hpm completionSwitch residual hR leading
    change u.B p = (S.solveMean f hf').val.B at heq
    have hp₁ : p ≠ 1 := by have := (Finset.mem_Icc.mp hpm).1; omega
    change U n (u.B p) ≤ K * L * (if p = 1 then 0 else Uforce (n + 1) f)
    rw [heq, ite_eq_right hp₁]
    exact hMean n hn f hf'
  -- the source of the transverse equation
  · intro n hn p hpm
    exact HierarchyMeasuredLevels.ofProfiles_oscForcing A u hpm n completionSwitch residual hf U W (fun n => Wpressure n)
      (fun n => apply_nonneg (Wpressure n)) (hTerms.relay_centered p hpm)
      (hTerms.relay_bound n hn p hpm) (hTerms.slow_centered n hn p hpm)
      (hTerms.fast_completion n hn p hpm) (hTerms.fast_mean n hn p hpm)
  -- the divergence correction
  · intro n hn p hpm
    have hc := S.construct_completion hpm completionSwitch residual hR leading
    change u.C p = S.complete (u.V p) at hc
    change W n (u.C p) ≤ K * L * freq ^ (-1 : ℝ) *
      (W (n + 1) (u.V p) + freq * Wpressure (n + 1) (u.p p))
    rw [hc]
    exact (hComplete n hn _ (htransverse p hpm)).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hf (apply_nonneg _ _))) (by positivity))
  -- the entries for `Y = V + C` and `Z = Y + B`
  · intro n _ p _
    change W n (u.V p + u.C (p - 1)) ≤ W n (u.V p) + freq * Wpressure n (u.p p) +
      W n (u.C (p - 1))
    exact (map_add_le_add (W n) _ _).trans
      (add_le_add (le_add_of_nonneg_right (mul_nonneg hf (apply_nonneg _ _))) le_rfl)
  · intros
    rfl

set_option maxHeartbeats 1800000 in
/-- On the exact finite expansion, the mean-force measurement affects
neither the mean nor the oscillatory velocity sum. Let `u` be the profiles that `S.construct`
builds at the depth `P` and `s` the table `HierarchyMeasuredLevels.ofProfilesWithMeanForce`, let
`freq ≥ 1`, `L ≥ 1` and `C ≥ 0`, and suppose that the levels `1` to `P` satisfy
`HierarchyLevelBound s freq L C n`. Then the oscillatory part of the velocity of the expansion,
the velocity minus its average, is at most `2 * P * C * L ^ 2 * freq ^ (-5 / 4)` in `W n`, and
its average, the sum of the means, is at most `P * C * L ^ 6 * freq ^ (-5 / 2)` in `U n`. These
are the bounds (5.37) of the paper for the table with two families of norms, and in the time
norms they are the bounds of the auxiliary note for the oscillatory part and for the mean sum
of the correction. The proof writes the two parts as sums over the levels and adds the level
bounds, whose powers of `freq` decrease with the level. -/
theorem FiniteHierarchySolvers.velocity_sums_withMeanForce
    {A : HierarchyOperators E Q} (S : FiniteHierarchySolvers A) {P : ℕ}
    (completionSwitch residual : E) (hR : A.average residual = residual)
    (leading : HierarchyTransverseOutput A) {freq L C : ℝ}
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (U Uforce W : ℕ → Seminorm ℝ E) (Wpressure : ℕ → Seminorm ℝ Q) (n : ℕ) :
    let u := S.construct P completionSwitch residual hR leading
    let s := HierarchyMeasuredLevels.ofProfilesWithMeanForce A u P completionSwitch residual
      freq (zero_le_one.trans hf) U Uforce W Wpressure
    (∀ i ∈ Finset.Icc 1 P, HierarchyLevelBound s freq L C n i) →
    let depthCount := ((Finset.Icc 1 P).card : ℝ)
    W n (u.velocity P - A.average (u.velocity P)) ≤ 2 * depthCount * C * L ^ 2 * freq ^ (-5 / 4 : ℝ) ∧
      U n (A.average (u.velocity P)) ≤ depthCount * C * L ^ 6 * freq ^ (-5 / 2 : ℝ) := by
  classical
  intro u s hlevels depthCount
  let levels := Finset.Icc 1 P
  -- the oscillatory part is the sum of the `V_i + C_i`, the average is the sum of the `B_i`
  have hOsc : u.velocity P - A.average (u.velocity P) = ∑ i ∈ levels, (u.V i + u.C i) :=
    S.construct_velocity_sub_average P completionSwitch residual hR leading
  have hMean : A.average (u.velocity P) = ∑ i ∈ levels, u.B i := by
    have hSum : u.velocity P = (∑ i ∈ levels, (u.V i + u.C i)) + ∑ i ∈ levels, u.B i :=
      Finset.sum_add_distrib
    rw [show A.average (u.velocity P) = u.velocity P - (u.velocity P - A.average (u.velocity P)) by abel,
      hOsc, hSum, add_sub_cancel_left]
  have hOscExponent (i : ℕ) (hi : 1 ≤ i) : hierarchyOscExponent i ≤ (-5 / 4 : ℝ) := by
    exact (hierarchyOscExponent_antitone hi).trans_eq (by norm_num [hierarchyOscExponent])
  have hf₀ : 0 ≤ freq := zero_le_one.trans hf
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  -- each level is at most the bound of the first level that contributes
  have hV (i : ℕ) (hi : i ∈ levels) : W n (u.V i) ≤ C * L ^ 2 * freq ^ (-5 / 4 : ℝ) := by
    have h := (hlevels i hi).osc
    change W n (u.V i) + freq * Wpressure n (u.p i) ≤ _ at h
    refine ((le_add_of_nonneg_right (mul_nonneg hf₀ (apply_nonneg _ _))).trans h).trans ?_
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hL₀ (sub_nonneg.mpr hL)]) hC
    · exact Real.rpow_le_rpow_of_exponent_le hf (hOscExponent i (Finset.mem_Icc.mp hi).1)
    · positivity
    · positivity
  have hCompletion (i : ℕ) (hi : i ∈ levels) : W n (u.C i) ≤ C * L ^ 2 * freq ^ (-5 / 4 : ℝ) := by
    refine (hlevels i hi).completion.trans ?_
    have he : hierarchyCompletionExponent i ≤ (-5 / 4 : ℝ) :=
      (sub_le_self _ zero_le_one).trans (hOscExponent i (Finset.mem_Icc.mp hi).1)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hf he) (by positivity)
  have hB (i : ℕ) (hi : i ∈ levels) : U n (u.B i) ≤ C * L ^ 6 * freq ^ (-5 / 2 : ℝ) := by
    by_cases hOne : i = 1
    · have hzero : u.B 1 = 0 := (S.construct_leading P completionSwitch residual hR leading).2.2.1
      rw [hOne, hzero, map_zero]
      positivity
    · have hi₂ : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hcast : (2 : ℝ) ≤ i := by exact_mod_cast hi₂
      have he : hierarchyMeanExponent i ≤ (-5 / 2 : ℝ) := by
        unfold hierarchyMeanExponent
        linarith
      exact (hlevels i hi).meanStrong.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hf he) (by positivity))
  -- add the bounds of the `P` levels
  rw [hOsc, hMean]
  constructor
  · refine (hierarchySeminorm_sum_le _ _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ levels, 2 * (C * L ^ 2 * freq ^ (-5 / 4 : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [two_mul]
        exact (map_add_le_add (W n) _ _).trans (add_le_add (hV i hi) (hCompletion i hi))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [depthCount, levels]; ring
  · refine (hierarchySeminorm_sum_le _ _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ levels, C * L ^ 6 * freq ^ (-5 / 2 : ℝ) := Finset.sum_le_sum hB
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [depthCount, levels]; ring

set_option maxHeartbeats 1800000 in
/-- The unweighted mixed-time remainder retains the level-`P+1`
frequency gain. The exact endpoint of the retained expansion supplies
the level-`P+1` profiles used by its quadratic tails. Let `u` be the profiles that `S.construct`
builds at the depth `P ≥ 1` and `s` the table `HierarchyMeasuredLevels.ofProfilesWithMeanForce`,
for families of norms that do not decrease from the order `n` to the order `n + 1`. Let
`freq ≥ 1`, `L ≥ 1`, `K ≥ 0`, `C ≥ 0` and `L ^ 6 * freq ^ (-1 / 12) ≤ 1`. Suppose that the levels
`1` to `P` satisfy `HierarchyLevelBound s freq L C (n + 1)`, that the linear term
`(∂ₜ + M) C_P + 𝐝𝗉_P` is at most `K * L * freq⁻¹` times the entries of level `P` in `U n`, and
that the products of the remainder have their bounds in `U n`. Then the remainder of the
expansion is at most `2 * K * (C + 1) ^ 2 * (1 + n₀ + 2 * n₁)` times
`freq ^ (-5 / 4 - 2 * P / 3)` in `U n`, where `n₀` and `n₁` are the numbers of products of the
two kinds. No power of `L` remains. This is the bound (5.38) of the paper for the table with
two families of norms. The proof notes that the profiles of level `P + 1` are the divergence
correction `C_P` alone, and applies `hierarchy_depth_tail_of_measuredProducts`. -/
theorem FiniteHierarchySolvers.remainder_withMeanForce
    {A : HierarchyOperators E Q} (S : FiniteHierarchySolvers A) {P : ℕ} (hP : 1 ≤ P)
    (completionSwitch residual : E) (hR : A.average residual = residual)
    (leading : HierarchyTransverseOutput A) {freq L K C : ℝ}
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hsmall : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (U Uforce W : ℕ → Seminorm ℝ E) (Wpressure : ℕ → Seminorm ℝ Q) (n : ℕ)
    (hU : ∀ f, U n f ≤ U (n + 1) f) (hW : ∀ f, W n f ≤ W (n + 1) f) :
    let u := S.construct P completionSwitch residual hR leading
    let s := HierarchyMeasuredLevels.ofProfilesWithMeanForce A u P completionSwitch residual
      freq (zero_le_one.trans hf) U Uforce W Wpressure
    (∀ i ∈ Finset.Icc 1 P, HierarchyLevelBound s freq L C (n + 1) i) →
    (U n (A.material (u.C P) + A.labelGrad (u.p P)) ≤ K * L * freq ^ (-1 : ℝ) *
      (s.osc (n + 1) P + s.oscSource (n + 1) P)) →
    (∀ ij ∈ hierarchyTailPairs P 0,
      U n (A.labelProduct u ij) ≤ K * L * (s.Z (n + 1) ij.1 * s.Z (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyTailPairs P 1,
      U n (A.completionPhaseProduct u ij) ≤ K * L * freq ^ (3 / 2 : ℝ) *
        (s.completion n (ij.1 - 1) * s.Y (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyTailPairs P 1,
      U n (A.meanPhaseProduct u ij) ≤ K * L * freq ^ (3 / 2 : ℝ) *
        (s.mean n ij.1 * s.Y (n + 1) ij.2)) →
    U n (A.remainder u P) ≤ 2 * K * (C + 1) ^ 2 *
      (1 + ((hierarchyTailPairs P 0).card : ℝ) + 2 * ((hierarchyTailPairs P 1).card : ℝ)) *
        freq ^ hierarchyOscExponent (P + 1) := by
  intro u s hLevel hLinear hSlow hFastCompletion hFastMean
  obtain ⟨hVlast, _, hBlast, _, _⟩ := S.construct_eq_zero_of_index hP
    (p := P + 1) (Or.inr (Nat.lt_succ_self P)) completionSwitch residual hR leading
  change u.V (P + 1) = 0 at hVlast
  change u.B (P + 1) = 0 at hBlast
  have hYlast : u.Y (P + 1) = u.C P := by
    change u.V (P + 1) + u.C (P + 1 - 1) = u.C P
    rw [Nat.add_sub_cancel, hVlast, zero_add]
  have hcompletion (i : ℕ) (hi : i ∈ Finset.Icc 1 P) :
      s.completion n i ≤ C * L ^ 2 * freq ^ hierarchyCompletionExponent i :=
    (hW (u.C i)).trans (hLevel i hi).completion
  have hmean (i : ℕ) (hi : i ∈ Finset.Icc 2 (P + 1)) :
      s.mean n i ≤ C * freq ^ hierarchyInductiveMeanExponent i := by
    obtain ⟨hmin, hmax⟩ := Finset.mem_Icc.mp hi
    by_cases h : i ≤ P
    · exact (hU (u.B i)).trans (hLevel i (Finset.mem_Icc.mpr ⟨by omega, h⟩)).mean
    · have hlast : i = P + 1 := by omega
      change U n (u.B i) ≤ _
      rw [hlast, hBlast, map_zero]
      positivity
  refine hierarchy_depth_tail_of_measuredProducts A u s P n (U n) hf hL hK hC hsmall
    hP hLevel hcompletion hmean ?_ ?_ hLinear hSlow hFastCompletion hFastMean
  · change W (n + 1) (u.Y (P + 1)) ≤ W (n + 1) (u.C P)
    rw [hYlast]
  · change W (n + 1) (u.Y (P + 1)) + U (n + 1) (u.B (P + 1)) ≤ W (n + 1) (u.C P)
    rw [hYlast, hBlast, map_zero, add_zero]

end

end TorusEuler
