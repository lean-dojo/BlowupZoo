/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalSelectedHierarchyTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.SelectedLinearEstimates
public import Euler.Torus.Terminal.HierarchySourceTime

/-!
# The induction over the levels of the expansion in the time norms

The induction over the levels of the expansion needs one inequality between norms for each
operation, so it also runs in the norms `J_q`, which include time derivatives.
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedTimeHierarchyBounds` assumes
them with the constant `K L`, where `L⁶ λ^(-1/12) ≤ 1`, and bounds the oscillatory part by
`2 P C L² λ^(-5/4)`. The phase average is at most `P C L⁶ λ^(-5/2)` and the remainder of order
`λ^(-5/4 - 2P/3)`, where `λ` is the frequency, `P ≥ 2` the depth and `C` is
`hierarchyLevelConstant P K P`. `Euler.Torus.Terminal.ScheduledProfileBounds` applies it.

## Motivation

Theorem 5.6 of the paper bounds the profiles of the expansion at every level and every order by
an induction over the levels. Does this induction go through when every norm is replaced by the
norm `J_q(f) = ∑_{i ≤ q} Tⁱ ‖∂ₜ^i f‖ / i!` of the auxiliary note on terminal smoothness, which
adds the time derivatives up to the order `q`? The note says that it does (Section 2, the
paragraph on the sources and the expansion), provided that the sources of the means and the
residual of the parent are measured in `J_{q-1}`. This module proves that statement for the
expansion over any parent geometry: from the estimates for the single operations it derives the
bounds (5.34) to (5.38) in the norms `J_q`. The module serves the auxiliary theorem on terminal
smoothness, not Theorem 1.1.

## The idea

The induction of the paper never looks inside a profile. It uses the equations between the
profiles of consecutive levels, which do not involve the norms, and for each operation an
inequality between norms: a product costs a constant, the mean solve costs one order, the
transverse solve costs nothing, the divergence correction and the relay term gain `λ⁻¹` and cost
one order. So it is enough to prove these inequalities in the new norms. For the products this
is the convolution inequality for the factorial weights of `J_q`, applied to the Leibniz rule in
time; the coefficients of the products enter through their own `J_q` norms. For the solves and
the relay the inequalities are hypotheses of this module.

One point differs from the paper. The mean solve bounds the time order `q` of the mean by the
time order `q - 1` of its source. The table of norms therefore measures the sources of the means
one time order lower than everything else, and the residual of the parent, which is a part of
the source of the first mean, is needed in `J_{q-1}` only. The loss `L` of the single estimates
appears in the conclusions with a fixed power, at most `L⁶`, and the hypothesis `L⁶ λ^(-1/12) ≤ 1`
keeps it from growing with the level, as `𝖣^C λ^(-1/12) ≤ 1` does in the paper. The remainder is
bounded without any power of `L`.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedTimeHierarchyBounds`:
  let `b` be the expansion of depth `P ≥ 2` over a parent geometry on `[0, T]`, with a leading
  profile that vanishes before the time `t₀` and outside a closed set of labels, and let
  `γ ≤ 1` be a positive continuous weight on `[t₀, T]`. Let `λ ≥ 1`, `L ≥ 1`, `K ≥ 1` with
  `L⁶ λ^(-1/12) ≤ 1`, let `q` be a time order and `n + 3P ≤ H`. Assume, with the constant `K L` and
  for the orders up to `H`: the bounds for the coefficients of the label and phase derivatives in
  `J_q`; the bound `K L λ^(-5/2)` for the residual of the parent in `J_{q-1}`; the bound
  `K L λ^(-5/4)` for the leading profile with `λ` times its pressure; the bound of the mean solve
  from `J_{q-1}` of its source; the bound of the transverse solve at the levels `2` to `P`; and
  the bounds of the divergence correction and of the relay term. Then the table of norms
  satisfies the recurrence `HierarchyNormRecurrence` and the level bounds `HierarchyLevelBound` at
  the levels `1` to `P` and the orders up to `n + 1`, and at the order `n` the oscillatory part of
  the expansion is at most `2 P C L² λ^(-5/4)` in the weighted `J_q`, the sum of the means at most
  `P C L⁶ λ^(-5/2)` and the remainder at most a constant times `λ^(-5/4 - 2P/3)` in the unweighted
  `J_q`. Here `C` is the level constant `hierarchyLevelConstant P K P`.

## Relations

The bounds for the sources of the levels and for the products of the remainder in the time norms
are `TorusEuler.HierarchyTwistedProfile.actualMixedMeasuredLevels_sourceTermBounds` and
`TorusEuler.HierarchyTwistedProfile.actualMixedMeasuredLevels_tailNonlinearBounds`
(`Euler.Torus.Terminal.HierarchySourceTime`). The recurrence, the sums and the remainder with
the sources of the means at the lower time order are
`TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_withMeanForce`,
`TorusEuler.FiniteHierarchySolvers.velocity_sums_withMeanForce` and
`TorusEuler.FiniteHierarchySolvers.remainder_withMeanForce` (`Euler.Torus.Terminal.HierarchyTime`),
and the table is `TorusEuler.HierarchyMeasuredLevels.ofProfilesWithMeanForce`. The induction
itself is the one of Theorem 5.6, `TorusEuler.hierarchy_level_bounds_withResidualLoss`
(`Euler.Torus.Hierarchy.LevelBounds`), which is stated for an abstract table of norms and is
used unchanged. The recurrence without time derivatives is
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedNormRecurrence`
(`Euler.Torus.Hierarchy.SelectedRecurrence`).

The theorem is used once, by
`TorusEuler.ScheduledEulerConstruction.scheduledMixedProfileBounds_of_rows`, for the expansion of
a step of a scheduled construction.

## What stays open

The estimates for the single operations are hypotheses. For a scheduled step they are proved in
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`. The level constant `C`
depends on the depth `P`; it is controlled later by the choice of the schedule. The mean
pressures are not bounded, and no statement is made about Eulerian fields.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData

noncomputable section

variable {T : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "Q²(" n ")" => hierarchyQuadraticConstant (Fin 4) n ^ (2 : ℕ)

set_option maxHeartbeats 4300000 in
/-- The actual retained and omitted profiles satisfy the spatial hierarchy
induction in mixed-time norms. The parent residual is used only in the
lower-order mean force row.

Let `b` be the expansion of depth `P ≥ 2` over a parent geometry on `[0, T]`, for a smooth
periodic velocity `U` with label flow `X`, whose leading profile vanishes before `t₀` and outside
a closed set of labels, and let `γ` be continuous and positive on `[t₀, T]` with `γ ≤ 1`. Write
`U₀` for the unweighted norm `J_q` of the auxiliary note, `Uforce` for the unweighted `J_{q-1}`,
and `W`, `Q` for the weighted `J_q` of vector and scalar profiles, all with nonzero lengths `ell`,
`h`. Let `freq ≥ 1`, `L ≥ 1`, `K ≥ 1` with `L⁶ freq^(-1/12) ≤ 1`, and let `n + 3P ≤ H`. Assume the
bounds `hrow`, `hRowCap`, `hFastCap` for the coefficients of the label and phase derivatives,
and, as further hypotheses in the statement:
the residual of the parent is at most `K L freq^(-5/2)` in `Uforce`; the leading profile with
`freq` times its pressure is at most `K L freq^(-5/4)` in `W` and `Q`; the mean solve is bounded in
`U₀` by `K L` times `Uforce` of its source at one more order; the transverse solve is bounded by
`K L` times its source at the levels `2` to `P`; the divergence correction of a profile of mean
zero is at most `K L freq⁻¹` times the profile at one more order; and the relay term at the
levels `2` to `P + 1` is at most `K L freq⁻¹` times the profile and the source of the level below.

Then the table of norms `s` satisfies the recurrence `HierarchyNormRecurrence`, the level bounds
`HierarchyLevelBound` hold at the levels `1` to `P` and the orders up to `n + 1` with the constant
`C = hierarchyLevelConstant P K P`, and at the order `n`: the oscillatory part of the expansion is
at most `2 P C L² freq^(-5/4)` in `W`, its phase average is at most `P C L⁶ freq^(-5/2)` in `U₀`,
and the remainder is at most `2 K (C + 1)² (1 + N₀ + 2 N₁) freq^(-5/4 - 2P/3)` in `U₀`, where `N₀`
and `N₁` count the products of the remainder.

This is Theorem 5.6 of the paper in the norms `J_q`, and the bounds of a scheduled step follow
from it. The proof bounds the sources of each level in the new norms, which gives the
recurrence, runs the induction over the levels of the paper on the table of norms, sums the
levels, and bounds the remainder by its linear term and its products. The linear term is
weighted, and it is compared with the unweighted norm because it vanishes before `t₀`. -/
theorem selectedTimeHierarchyBounds (b : PhysicalApproximationData d p P) (lead : LeadingRelayData b)
    {H n : ℕ} (q : ℕ) (hP : 2 ≤ P) (hReserve : n + 3 * P ≤ H)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {S : Set Vec3} (hS : IsClosed S)
    (inactive : b.leading.Inactive t₀ S)
    (ell h : ℝ) (hell : ell ≠ 0) (hh : h ≠ 0) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1) {freq L K : ℝ}
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 1 ≤ K) (hsmall : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (rowCap : ℕ → ℝ)
    (hrow : ∀ n, n + 1 ≤ H → ∀ i : Fin 3, timeJetSeminorm hT q
      (unweightedSeminorm False ell h n hT) (scaledCoframeRowProfile ell d.inverse i) ≤ rowCap n)
    (hRowCap : ∀ n, n + 1 ≤ H → 2 * (3 * Q²(n) * rowCap n) ≤ K * L)
    (hFastCap : ∀ n, n + 1 ≤ H →
      (2 * Q²(n)) * timeJetSeminorm hT q (unweightedSeminorm False ell h n hT)
        (scaledPhaseCoefficientProfile h d.covector) ≤ K * L * freq ^ (3 / 2 : ℝ)) :
    let U₀ : ℕ → Seminorm ℝ VP := fun n => timeJetSeminorm hT q (unweightedSeminorm False ell h n hT)
    let Uforce : ℕ → Seminorm ℝ VP := fun n => timeJetSeminorm hT (q-1) (unweightedSeminorm False ell h n hT)
    let W : ℕ → Seminorm ℝ VP := fun n =>
      timeJetSeminorm hT q (amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hpos)
    let Q : ℕ → Seminorm ℝ SP := fun n =>
      timeJetSeminorm hT q (amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hpos)
    let s := HierarchyMeasuredLevels.ofProfilesWithMeanForce b.operators b.profiles P b.leading.completionSwitch
      b.parentResidual freq (zero_le_one.trans hf) U₀ Uforce W Q
    (∀ n, n + 1 ≤ H → Uforce n b.parentResidual ≤ K * L * freq ^ hierarchyMeanExponent 2) →
    (∀ n ≤ H, W n b.leading.output.V + freq * Q n b.leading.output.p ≤ K * L * freq ^ hierarchyOscExponent 1) →
    (∀ n, n+1 ≤ H → ∀ f hf', U₀ n (b.solvers.solveMean f hf').val.B ≤ K * L * Uforce (n+1) f) →
    (∀ n ≤ H, ∀ i ∈ Finset.Icc 2 P, s.osc n i ≤ K * L * s.oscSource n i) →
    (∀ n, n+1 ≤ H → ∀ v, b.operators.average v = 0 →
      W n (b.solvers.complete v) ≤ K * L * freq ^ (-1 : ℝ) * W (n+1) v) →
    (∀ n, n+1 ≤ H → ∀ i ∈ Finset.Icc 2 (P+1), W n (b.operators.relayAtLevel b.profiles
      b.leading.completionSwitch i) ≤ K * L * (freq ^ (-1 : ℝ) *
        (s.osc (n+1) (i-1) + s.oscSource (n+1) (i-1)))) →
    let C := hierarchyLevelConstant P K P
    let count := ((Finset.Icc 1 P).card : ℝ)
    let V := b.profiles.velocity P
    let avg := b.operators.average V
    HierarchyNormRecurrence s freq L K P H (some L) ∧
    (∀ m ≤ n + 1, ∀ i ∈ Finset.Icc 1 P, HierarchyLevelBound s freq L C m i) ∧
    W n (V - avg) ≤ 2 * count * C * L ^ 2 * freq ^ (-5 / 4 : ℝ) ∧
    U₀ n avg ≤ count * C * L ^ 6 * freq ^ (-5 / 2 : ℝ) ∧
    U₀ n (b.operators.remainder b.profiles P) ≤ 2 * K * (C + 1) ^ 2 *
      (1 + ((hierarchyTailPairs P 0).card : ℝ) + 2 * ((hierarchyTailPairs P 1).card : ℝ)) *
        freq ^ hierarchyOscExponent (P+1) := by
  intro U₀ Uforce W Q s hResidual hSeed hMean hOsc hComplete hRelay C count V avg
  have hP₁ : 1 ≤ P := by omega
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC₀ : 0 ≤ C := zero_le_one.trans (hierarchyLevelConstant_one_le hK₀ P)
  have hn : n + 1 ≤ H := by omega
  have hPnext : P + 1 ∈ Finset.Icc 2 (P + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  -- the oscillatory profiles and their divergence corrections vanish before `t₀`
  obtain ⟨hsupport, _, _⟩ := physicalConstruct_support_and_tail_on_inactive (τ := t₀)
    hT b.time_le_one hS d.inverse d.strain d.covector d.mean d.oscillation hP₁ b.leading.completionSwitch
    b.parentResidual b.parentResidual_average b.leading.output inactive.velocity inactive.pressure inactive.completionSwitch
  have hVzero (i : ℕ) (t : ℝ) (ht : t ∈ I) (hl : t < t₀) (x : Vec3 × ℝ) :
      (b.profiles.V i).val.val.val (t,x) = 0 :=
    (hsupport i).1 (x := (t,x)) ⟨⟨ht,mem_univ _⟩, Or.inl hl⟩
  have hCzero (i : ℕ) (t : ℝ) (ht : t ∈ I) (hl : t < t₀) (x : Vec3 × ℝ) :
      (b.profiles.C i).val.val.val (t,x) = 0 :=
    (hsupport i).2.1 (x := (t,x)) ⟨⟨ht,mem_univ _⟩, Or.inl hl⟩
  -- the sources of every level are bounded in the time norms by the lower levels
  have hTerms := actualMixedMeasuredLevels_sourceTermBounds hT q d.inverse d.strain d.covector b.profiles P H
    b.leading.completionSwitch b.parentResidual (zero_le_one.trans hf) ell h hell hh ht₀ htT γ hγ hpos hγle
    d.mean.inverse_independent hVzero hCzero rowCap hrow hRowCap hFastCap
    (b.solvers.construct_average_B P b.leading.completionSwitch b.parentResidual b.parentResidual_average b.leading.output)
    (fun i hi => b.average_selectedSourceBeforeMean_eq hX hU hper lead.pressure_mean lead.completion_mean hP₁
      (Finset.mem_Icc.mp hi).2)
    (fun i hi => b.average_selectedRelay_eq_zero lead.pressure_mean lead.completion_mean hi)
    hResidual (fun j hj i hi => hRelay j hj i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ P)⟩))
  -- with the hypotheses on the solves this is the recurrence between the norms of the levels
  have hRec : HierarchyNormRecurrence s freq L K P H (some L) :=
    b.solvers.construct_normRecurrence_withMeanForce hP₁ b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output (zero_le_one.trans hf) (zero_le_one.trans hL) hK₀ U₀ Uforce W Q
      (fun i j => slowLabelDivergenceProduct hT d.inverse (b.profiles.V i) (b.profiles.Y j))
      hSeed hMean hComplete hOsc hTerms
  -- the induction over the levels of Theorem 5.6, on the table of norms
  have hLevels (m : ℕ) (hm : m ≤ n + 1) (i : ℕ) (hi : i ∈ Finset.Icc 1 P) :
      HierarchyLevelBound s freq L C m i := by
    obtain ⟨hmin,hmax⟩ := Finset.mem_Icc.mp hi
    have hResidualLoss : hierarchyParentResidualConstant K (some L) ≤ K * L ^ 5 := by
      change K * L ≤ K * L ^ 5
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) hK₀
    exact (hierarchy_level_bounds_withResidualLoss hRec hf hL hK hResidualLoss hsmall i hmin hmax m
      (by omega)).mono hf hL (hierarchyLevelConstant_monotone hK₀ hmax)
  -- the sums over the levels: the oscillatory part and the means
  have hSums := b.solvers.velocity_sums_withMeanForce b.leading.completionSwitch b.parentResidual
    b.parentResidual_average b.leading.output hf hL hC₀ U₀ Uforce W Q n (hLevels n (Nat.le_succ n))
  -- the linear term of the remainder: it vanishes before `t₀`, and it is a relay term
  let R := b.operators.material (b.profiles.C P) + b.operators.labelGrad (b.profiles.p P)
  have hRzero (t : ℝ) (ht : t ∈ I) (ht' : t < t₀) (x : Vec3 × ℝ) :
      R.val.val.val (t,x) = 0 := by
    let laws := inactiveLaws (τ := t₀) hT hS d.inverse d.strain d.covector d.mean.inverse_independent
    let E₀ := inactiveSubmodule T k Vec3 t₀ S
    have hRC : b.operators.material (b.profiles.C P) ∈ E₀ :=
      laws.material (mem_inactiveSubmodule.mpr (hsupport P).2.1)
    have hRp : b.operators.labelGrad (b.profiles.p P) ∈ E₀ :=
      laws.labelGrad (mem_inactiveSubmodule.mpr (hsupport P).2.2)
    exact (mem_inactiveSubmodule.mp (E₀.add_mem hRC hRp)) ⟨⟨ht, mem_univ _⟩, Or.inl ht'⟩
  have hFinal : W n R ≤ K * L * (freq ^ (-1 : ℝ) * (s.osc (n+1) P + s.oscSource (n+1) P)) := by
    have he : P + 1 ≠ 2 := by omega
    simpa only [HierarchyOperators.relayAtLevel, he, ite_false, Nat.add_sub_cancel, sub_zero, R]
      using hRelay n hn (P+1) hPnext
  -- the products of the remainder
  have hNlin := actualMixedMeasuredLevels_tailNonlinearBounds hT q n d.inverse d.strain d.covector
    b.profiles P b.leading.completionSwitch b.parentResidual (zero_le_one.trans hf) ell h hell hh ht₀ htT
    γ hγ hpos hγle hVzero hCzero (hrow n hn) (hRowCap n hn) (hFastCap n hn)
  refine ⟨hRec, hLevels, hSums.1, hSums.2,
    b.solvers.remainder_withMeanForce hP₁ b.leading.completionSwitch b.parentResidual b.parentResidual_average
      b.leading.output hf hL hK₀ hC₀ hsmall U₀ Uforce W Q n ?_ ?_ (hLevels (n+1) le_rfl) ?_
      hNlin.1 hNlin.2.1 hNlin.2.2⟩
  · intro f
    exact timeJetSeminorm_mono_seminorm hT q
      (Seminorm.le_def.mpr (unweightedSeminorm_mono_order False ell h (Nat.le_succ n) hT)) f
  · intro f
    exact timeJetSeminorm_mono_seminorm hT q
      (Seminorm.le_def.mpr (amplitudeSeminorm_mono_order False ell h (Nat.le_succ n) hT ht₀ htT γ hγ hpos)) f
  · change U₀ n R ≤ K * L * freq ^ (-1 : ℝ) * (s.osc (n+1) P + s.oscSource (n+1) P)
    rw [mul_assoc (K * L)]
    exact (timeJetSeminorm_le_amplitude_of_inactive hT q False ell h n ht₀ htT γ hγ hpos hγle R hRzero).trans hFinal

end

end TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData
