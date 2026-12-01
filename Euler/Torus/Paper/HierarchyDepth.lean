/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyDepth.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.FiniteOrderBudget
public import Euler.Torus.Hierarchy.PhysicalVelocityBounds

/-!
# Theorem 5.6: the bounds at each level and the two sums, from the recurrence of the norms

## Motivation

How do the constants in the bounds of Theorem 5.6 depend on the level and on the depth?
Theorem 5.6 of the paper (Subsection 5.5.2) states three bounds at every level `p` of the
expansion, (5.34) to (5.36), with constants `C_{n,p}` that depend on the order and on the level,
and two bounds (5.37) for the sums over the levels. The induction of the library bounds all
levels of an expansion of depth `P` with one constant that depends on `P`, and with powers of
the parent factor `L` between `L⁰` and `L⁶`. This module brings these bounds to the form of the
paper: a constant that depends on the level alone, the single factor `L⁶`, and the sums. The
module `Euler.Torus.Paper.HierarchyDepthGeneral` assembles Theorem 5.6 from them.

## The idea

The norms of the levels satisfy a recurrence: the source at level `p` is bounded by products of
norms at lower levels. The products that feed a level `p ≤ Q` are the same in an expansion of
depth `Q` and in one of larger depth `P`, so the recurrence at depth `P` restricts to depth `Q`.
Running the induction at depth `Q = p` gives a constant for level `p` that does not see the
final depth. Each level uses three more derivatives than the one before, which is the reserve
`n + 3p ≤ H` of orders. The two sums follow from the triangle inequality: there are `P` levels,
and since `λ ≥ 1` each of them is at most as large as the first.

## Main results

* **lemma** `TorusEuler.HierarchyNormRecurrence.restrictDepth`: a recurrence of the norms at
  depth `P` is one at every depth `Q ≤ P`, with the same constants.
* **lemma** `TorusEuler.HierarchyNormRecurrence.paper_level_bounds`: for every table of norms
  that satisfies the recurrence at depth `P` up to the order `H`, with `λ ≥ 1`, `L ≥ 1`, `K ≥ 1`
  and `L⁶ λ^(-1/12) ≤ 1`, every level `1 ≤ i ≤ P` and every order `n` with `n + 3i ≤ H`, the three
  bounds (5.34), (5.35), (5.36) hold with the constant `A · L⁶`, where
  `A = 2 · hierarchyLevelConstant i K i` depends on `i` and `K` only.
* **definition** `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperMeanSource`:
  the source `f̄_i` of the mean equation at level `i` in (5.27): minus the phase average of
  `H_i`, and at `i = 2` also minus the residual of the parent in labels.
* **family** `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paper_hierarchy_sums`:
  for every expansion of depth `P ≥ 1` over a parent whose levels `1 ≤ i ≤ P` satisfy the level
  bounds at the order `n` with a constant `C` (`λ ≥ 1`, `L ≥ 1`):
  `‖W_osc‖_[n],γ ≤ 2PC · L⁶ λ^(-5/4)` and `‖∑ B_i‖_[n] + ‖∑ f̄_i‖_[n] ≤ 2PC · L⁶ λ^(-5/2)`, the sums
  over `2 ≤ i ≤ P`. This is (5.37).
* **definition** `TorusEuler.paperHierarchySumCost` and `TorusEuler.paperHierarchyTailCost`: the
  constants `2PC` of the two sums and the constant of the remainder (5.38), as functions of the
  depth and of the constants of the levels.

## Relations

The table of norms `TorusEuler.HierarchyMeasuredLevels`, the recurrence
`TorusEuler.HierarchyNormRecurrence`, the bounds `TorusEuler.HierarchyLevelBound` and the
induction `TorusEuler.hierarchy_level_bounds` are in `Euler.Torus.Hierarchy.LevelBounds`.
`paper_level_bounds` is `hierarchy_level_bounds` applied to the restricted recurrence, with
each power of `L` raised to `L⁶`. `paper_hierarchy_sums` strengthens
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.velocityProfileSums_of_actualLevels`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`) by the sum of the sources of the means.
`TorusEuler.hierarchyLevelPairs_eq_of_retained` is the combinatorial fact behind the
restriction. `Euler.Torus.Paper.HierarchyDepthGeneral` uses all of them for Theorem 5.6, and the
statements of Theorem 5.6 in `Euler.Torus.Paper.HierarchyConstruction` and
`Euler.Torus.Paper.GenericWaveSwitchDepth` are written with `paperMeanSource`. Neither of the
two main theorems uses this module.

## What stays open

Nothing here is an estimate of an actual profile: the recurrence and the level bounds are
hypotheses. The recurrence for the expansion over a truncated parent is proved in
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_profileBounds_at_order`
(`Euler.Torus.Paper.TruncatedHierarchyBounds`). The bound (5.38) for the remainder is not in
this module either; only its constant is defined here.
-/

@[expose] public section

open Set

namespace TorusEuler

/-- A retained quadratic interaction is independent of the final depth: for `p ≤ Q ≤ P` the
set of pairs of levels `(i, j)` whose product contributes to level `p` is the same in an
expansion of depth `P` and in one of depth `Q`. Here `shift = 0` is the advection in the labels
(`i + j = p`) and `shift = 1` the advection of the phase (`i + j = p + 1`). -/
theorem hierarchyLevelPairs_eq_of_retained {P Q p shift : ℕ}
    (hp : p ≤ Q) (hQP : Q ≤ P) (hshift : shift ≤ 1) :
    hierarchyLevelPairs P shift p = hierarchyLevelPairs Q shift p := by
  apply Finset.ext
  intro ij
  constructor
  · intro h
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    obtain ⟨hi₁, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj₁, _⟩ := Finset.mem_Icc.mp hj
    change ij.1 + ij.2 - shift = p at he
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, he⟩
    · exact Finset.mem_Icc.mpr ⟨hi₁, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨hj₁, by omega⟩
  · intro h
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi₁, by omega⟩,
        Finset.mem_Icc.mpr ⟨hj₁, by omega⟩⟩, he⟩

/-- Restrict the exact measured recurrence to a retained prefix. This allows a
level estimate to use constants and a derivative reserve depending on that level.

Statement: a table of norms that satisfies the recurrence at depth `P`, with the constants
`freq`, `L`, `K` up to the order `H`, satisfies it at every depth `Q ≤ P` with the same constants.
`paper_level_bounds` uses it with `Q` equal to the level. The clauses for one level carry over
as they are; the two clauses with sums over pairs use that the pairs feeding a level `p ≤ Q`
do not depend on the depth. -/
theorem HierarchyNormRecurrence.restrictDepth
    {s : HierarchyMeasuredLevels} {freq L K : ℝ} {P Q H : ℕ}
    (r : HierarchyNormRecurrence s freq L K P H) (hQP : Q ≤ P) :
    HierarchyNormRecurrence s freq L K Q H := by
  have hRetain {j b : ℕ} (h : j ∈ Finset.Icc b Q) : j ∈ Finset.Icc b P :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hQP⟩
  refine ⟨r.seed, r.seedZeros, ?_, fun n hn p hp => r.meanSolve n hn p (hRetain hp), ?_,
    fun n hn p hp => r.oscSolve n hn p (hRetain hp),
    fun n hn p hp => r.complete n hn p (hRetain hp),
    fun n hn p hp => r.Ybound n hn p (hRetain hp), fun n hn p hp => r.Zbound n hn p (hRetain hp)⟩
  · intro n hn p hp
    have he := hierarchyLevelPairs_eq_of_retained (shift := 0) (Finset.mem_Icc.mp hp).2 hQP (by decide)
    rw [← he]
    exact r.meanForcing n hn p (hRetain hp)
  · intro n hn p hp
    have he₀ := hierarchyLevelPairs_eq_of_retained (shift := 0) (Finset.mem_Icc.mp hp).2 hQP (by decide)
    have he₁ := hierarchyLevelPairs_eq_of_retained (shift := 1) (Finset.mem_Icc.mp hp).2 hQP (by decide)
    rw [← he₀, ← he₁]
    exact r.oscForcing n hn p (hRetain hp)

/-- The three inequalities of Theorem 5.6 at each level, in the actual
measured rows when the supplied recurrence is the one for the physical profiles.

Statement. Let a table `s` of norms satisfy the recurrence at depth `P` up to the order `H`, with
`freq ≥ 1`, `L ≥ 1`, `K ≥ 1` and `L⁶ freq^(-1/12) ≤ 1`. Then for every level `1 ≤ i ≤ P` and every
order `n` with `n + 3i ≤ H`, with `A = 2 · hierarchyLevelConstant i K i`: the oscillation with its
pressure plus its source is at most `A L⁶ freq^(-5/4 - 2(i-1)/3)`, which is (5.34); the mean plus
its source is at most `A L⁶ freq^(-5/2 - 2(i-2)/3)`, which is (5.35); and the divergence
correction is at most `A L⁶ freq^(-9/4 - 2(i-1)/3)`, which is (5.36).

Use. `exists_paper_hierarchy_depth` takes its level constants `Clevel n i` from here; they depend
on the order and the level and not on the depth.

Proof. Restrict the recurrence to the depth `i`, apply the induction over the levels there, and
bound the powers `L⁰`, `L¹`, `L²`, `L⁵` that it produces by `L⁶`. -/
theorem HierarchyNormRecurrence.paper_level_bounds
    {s : HierarchyMeasuredLevels} {freq L K : ℝ} {P H n i : ℕ}
    (r : HierarchyNormRecurrence s freq L K P H)
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 1 ≤ K) (hs : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hi : i ∈ Finset.Icc 1 P) (hn : n + 3 * i ≤ H) :
    let A := 2 * hierarchyLevelConstant i K i
    s.osc n i + s.oscSource n i ≤ A * L ^ 6 * freq ^ hierarchyOscExponent i ∧
    s.mean n i + s.meanSource n i ≤ A * L ^ 6 * freq ^ hierarchyMeanExponent i ∧
    s.completion n i ≤ A * L ^ 6 * freq ^ hierarchyCompletionExponent i := by
  intro A
  obtain ⟨hi₁, hiP⟩ := Finset.mem_Icc.mp hi
  have hb := hierarchy_level_bounds (r.restrictDepth hiP) hf hL hK hs i hi₁ le_rfl n (by omega)
  let C := hierarchyLevelConstant i K i
  have hC : 0 ≤ C := zero_le_one.trans (hierarchyLevelConstant_one_le (zero_le_one.trans hK) _)
  have hLoss {e x : ℝ} {q : ℕ} (hq : q ≤ 6) (hx : x ≤ C * L ^ q * freq ^ e) :
      x ≤ C * L ^ (6 : ℕ) * freq ^ e :=
    hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hq) hC)
      (Real.rpow_nonneg (zero_le_one.trans hf) e))
  have hOsc := hLoss (q := 1) (by decide) (by simpa only [pow_one] using hb.osc)
  have hSource := hLoss (q := 0) (by decide) (by simpa only [pow_zero, mul_one] using hb.oscSource)
  have hMeanSource := hLoss (q := 5) (by decide) hb.meanSource
  have hCompletion := hLoss (q := 2) (by decide) hb.completion
  change s.osc n i + s.oscSource n i ≤ _ ∧ s.mean n i + s.meanSource n i ≤ _ ∧ _
  refine ⟨(add_le_add hOsc hSource).trans_eq ?_, (add_le_add hb.meanStrong hMeanSource).trans_eq ?_,
    hCompletion.trans ?_⟩
  · dsimp only [A, C]
    ring
  · dsimp only [A, C]
    ring
  · dsimp only [A, C]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Real.rpow_nonneg (zero_le_one.trans hf) _)
    linarith only [hC]

/-- Uniform constant for the sums at retained depth: `2 · P · C`, for the depth `P` and a
constant `C` of the level bounds. It is the constant of the two sums (5.37) in
`paper_hierarchy_sums`. -/
noncomputable def paperHierarchySumCost (P : ℕ) (C : ℝ) : ℝ :=
  2 * ((Finset.Icc 1 P).card : ℝ) * C

/-- Uniform constant for the remainder after absorption of the parent loss:
`2K (C + 1)² (1 + N₀ + 2N₁)`, where `N₀` and `N₁` count the products above the depth `P` in the
two sums of the remainder (5.30). It is the constant of the bound (5.38) in
`exists_paper_hierarchy_depth`. -/
noncomputable def paperHierarchyTailCost (P : ℕ) (K C : ℝ) : ℝ :=
  2 * K * (C + 1) ^ 2 *
    (1 + ((hierarchyTailPairs P 0).card : ℝ) + 2 * ((hierarchyTailPairs P 1).card : ℝ))

namespace HierarchyTwistedProfile.PhysicalApproximationData

variable {T : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "VP" => HierarchyTwistedProfile T k Vec3

/-- The exact averaged forcing of a retained mean correction, including the
transported parent residual in the first mean equation.

This is `f̄_i` of (5.27): minus the phase average of the term `H_i` left by the lower levels, and
for `i = 2` also minus the residual of the parent read in labels. The second sum in (5.37) is
the sum of these sources, and the statements of Theorem 5.6 in this folder are written with
this definition. -/
noncomputable def paperMeanSource (b : PhysicalApproximationData d p P) (i : ℕ) : VP :=
  -b.operators.average (b.operators.sourceBeforeMean b.profiles P b.leading.completionSwitch i) -
    (if i = 2 then b.parentResidual else 0)

/-- The measured bounds on the retained levels give the exact two sums
in (5.37), including the sum of the mean sources.

Statement. Let `b` be an expansion of depth `P ≥ 1` over a parent, and let its levels
`1 ≤ i ≤ P` satisfy the level bounds at the order `n` with a constant `C ≥ 0`, for `freq ≥ 1` and
`L ≥ 1`. Then the oscillatory part `W - ⟨W⟩` of its velocity has weighted norm at most
`2PC · L⁶ freq^(-5/4)`, and the norm of the sum of the means `B_i` plus the norm of the sum of
their sources `f̄_i`, `2 ≤ i ≤ P`, is at most `2PC · L⁶ freq^(-5/2)`.

Use. These are the two bounds (5.37) of Theorem 5.6 in `exists_paper_hierarchy_depth`.

Proof. The first bound is the sum of the level bounds for the oscillations. For the second,
each `B_i` and each `f̄_i` is at most `C L⁶ freq^(-5/2)`, because the exponent of the means
decreases with the level and `freq ≥ 1`; the triangle inequality over at most `P` levels
gives the factor. -/
theorem paper_hierarchy_sums
    (b : PhysicalApproximationData d p P) (hP : 1 ≤ P) (n : ℕ)
    {ℓ h freq L C : ℝ} (hf : 1 ≤ freq) (hL : 1 ≤ L) (hC : 0 ≤ C)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hLevels : ∀ i ∈ Finset.Icc 1 P, HierarchyLevelBound
      (actualMeasuredLevels b.operators b.profiles P b.leading.completionSwitch b.parentResidual
        freq (zero_le_one.trans hf) ℓ h hT ht₀ htT γ hγ hpos) freq L C n i) :
    let F := b.profiles.velocity P
    let N := unweightedSeminorm False ℓ h n hT
    let W := amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos
    W (F - b.operators.average F) ≤ paperHierarchySumCost P C * L ^ 6 * freq ^ (-5 / 4 : ℝ) ∧
    N (∑ i ∈ Finset.Icc 2 P, b.profiles.B i) + N (∑ i ∈ Finset.Icc 2 P, b.paperMeanSource i) ≤
      paperHierarchySumCost P C * L ^ 6 * freq ^ (-5 / 2 : ℝ) := by
  intro F N W
  let kP : ℝ := (Finset.Icc 1 P).card
  have hkP : 0 ≤ kP := Nat.cast_nonneg _
  have hFreq : 0 ≤ freq := zero_le_one.trans hf
  have hPow0 : 0 ≤ freq ^ (-5 / 2 : ℝ) := Real.rpow_nonneg hFreq _
  have hFreqBound (i : ℕ) (hi : 2 ≤ i) :
      freq ^ hierarchyMeanExponent i ≤ freq ^ (-5 / 2 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hf
    unfold hierarchyMeanExponent
    have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hB i (hi : i ∈ Finset.Icc 2 P) :
      N (b.profiles.B i) ≤ C * L ^ (6 : ℕ) * freq ^ (-5 / 2 : ℝ) := by
    have hx := hLevels i (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
      (Finset.mem_Icc.mp hi).2⟩)
    exact hx.meanStrong.trans (mul_le_mul_of_nonneg_left (hFreqBound i (Finset.mem_Icc.mp hi).1)
      (by positivity))
  have hSource i (hi : i ∈ Finset.Icc 2 P) :
      N (b.paperMeanSource i) ≤ C * L ^ (6 : ℕ) * freq ^ (-5 / 2 : ℝ) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    have hx := hLevels i (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
    have hs : N (b.paperMeanSource i) ≤ C * L ^ (5 : ℕ) * freq ^ hierarchyMeanExponent i := by
      simpa only [actualMeasuredLevels, HierarchyMeasuredLevels.ofProfiles, ite_eq_right (show i ≠ 1 by omega),
        paperMeanSource] using hx.meanSource
    exact hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) hC)
      (hFreqBound i hlo) (Real.rpow_nonneg hFreq _) (by positivity))
  have hsum (u : ℕ → VP) (hu : ∀ i ∈ Finset.Icc 2 P, N (u i) ≤ C * L ^ 6 * freq ^ (-5 / 2 : ℝ)) :
      N (∑ i ∈ Finset.Icc 2 P, u i) ≤ kP * (C * L ^ 6 * freq ^ (-5 / 2 : ℝ)) := by
    have hTriangle : N (∑ i ∈ Finset.Icc 2 P, u i) ≤ ∑ i ∈ Finset.Icc 2 P, N (u i) := by
      let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
      exact norm_sum_le (Finset.Icc 2 P) u
    refine hTriangle.trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.Icc 2 P, (C * L ^ 6 * freq ^ (-5 / 2 : ℝ)) := Finset.sum_le_sum hu
      _ = ((Finset.Icc 2 P).card : ℝ) * (C * L ^ 6 * freq ^ (-5 / 2 : ℝ)) := by simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        change ((Finset.Icc 2 P).card : ℝ) ≤ ((Finset.Icc 1 P).card : ℝ)
        exact_mod_cast Finset.card_le_card (Finset.Icc_subset_Icc_left (by decide : 1 ≤ (2 : ℕ)))
  have hW := (b.velocityProfileSums_of_actualLevels hP n hf hL hC ht₀ htT γ hγ hpos hLevels).1
  refine ⟨hW.trans ?_, (add_le_add (hsum _ hB) (hsum _ hSource)).trans_eq ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by decide)) (by positivity)) (Real.rpow_nonneg hFreq _)
  · unfold paperHierarchySumCost
    dsimp only [kP]
    ring

end HierarchyTwistedProfile.PhysicalApproximationData

end TorusEuler
