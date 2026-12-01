/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyDepthGeneral.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ParentSeedJetBudgets
public import Euler.Torus.Hierarchy.TwistedLeadingSwitch
public import Euler.Torus.Paper.HierarchyDepth
public import Euler.Torus.Paper.TruncatedHierarchyBounds

/-!
# Theorem 5.6 over any truncated parent: the bounds of the expansion at every order

## Motivation

How small is each level of the finite expansion, and how small is what is left after `P`
levels? Theorem 5.6 of the paper (Subsection 5.5.2) answers this for a parent with the
hypotheses of Subsection 5.1: level `p` gains the factor `λ^(-2(p-1)/3)` at every order of
differentiation, and the remainder at depth `P` is at most `C λ^(-5/4 - 2P/3)` with no power of
the parent bound `D`. The depth of the expansion is chosen from this in Section 7, so that the
residual of the new approximate solution is small at the next frequency.

## The idea

Up to powers of `D`, the leading oscillation has size `λ^(-5/4)`, its divergence correction
`λ^(-9/4)` and the first mean `λ^(-5/2)`. A label derivative costs a power of `D`; a phase
derivative in an advection costs `λ^(3/2)`. The weakest product is the advection of the phase by
a divergence correction, which gains `λ^(-3/4)`. The induction allows the gain `λ^(-2/3)` per
level and keeps the difference `λ^(-1/12)` to absorb the powers of `D`: this is the condition
`L⁶ λ^(-1/12) ≤ 1`. It runs over the levels at all orders at once, and what it carries from one
level to the next, the bound for the sources and for the means, contains powers of `λ` only, so
the powers of `D` do not grow with the depth. In Lean the induction is a statement about a table
of numbers that satisfy a recurrence; the analysis is in the proof that the norms of the actual
profiles satisfy that recurrence.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth`:
  there are exponents `a₀ ≥ 30`, `b₀ ≥ 32` and, for every table `seedCost` of nonnegative
  numbers, constants `Clevel n i`, `Ctotal n P` such that the following holds. Take a parent
  with the hypotheses of Subsection 5.1 for `D ≥ 2` and `λ ≥ 1`, a radius `ℓ = D⁻ᵃ` with `a ≥ a₀`,
  a central wave with `|κ(t₀, 0)| = λ` that satisfies (5.5) with `D` and has `γ ≤ 1` on `[t₀, T]`,
  and any expansion of depth `P ≥ 2` over this parent whose level one vanishes before `t₀` and
  outside the envelope and satisfies `‖V_1‖_[m],γ + λ ‖𝗽_1‖_[m],γ ≤ seedCost m · D²⁰ λ^(-5/4)` at
  every order `m`, which is (5.22). If `L⁶ λ^(-1/12) ≤ 1` with `L = D^(2a + b₀)`, then at every
  order `n` the bounds (5.34), (5.35), (5.36) hold at each level `1 ≤ i ≤ P` with the constant
  `Clevel n i · L⁶`, the two sums satisfy (5.37) with `Ctotal n P · L⁶`, and the remainder
  satisfies `‖R_P‖_[n] ≤ Ctotal n P · λ^(-5/4 - 2P/3)`, which is (5.38).
* **family**
  `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth_of_later_wave`:
  the same conclusions for the expansion whose level one is a given seed on the envelope with
  the switch of Subsection 6.2: for every odd parent with odd residual and smooth periodic
  pressure, and every seed that is smooth and even in the label, the expansion exists, and its
  level one has the bound (5.22) with constants that depend on the order only.

## Relations

`exists_paper_hierarchy_depth` rests on
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_profileBounds_at_order`
(`Euler.Torus.Paper.TruncatedHierarchyBounds`), which proves the recurrence between the norms of
the levels and the bound for the remainder up to a finite order. The level bounds then come
from `TorusEuler.HierarchyNormRecurrence.paper_level_bounds` and
`TorusEuler.hierarchy_level_bounds_through_depth`, and the sums from
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paper_hierarchy_sums`
(`Euler.Torus.Paper.HierarchyDepth`, `Euler.Torus.Hierarchy.FiniteOrderBudget`).
`exists_paper_hierarchy_depth_of_later_wave` is a corollary of `exists_paper_hierarchy_depth`:
the bound (5.22) for the switched seed is
`TorusEuler.LocalizedAmplitude.exists_parent_seed_twistedLeading_ampSeminorm_le`
(`Euler.Torus.Hierarchy.ParentSeedJetBudgets`), and the expansion is
`TorusEuler.HierarchyTwistedProfile.exists_physicalApproximationData` applied to
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofLaterWave`.
`Euler.Torus.Paper.HierarchyConstruction` uses the corollary, and
`Euler.Torus.Paper.GenericWaveSwitchDepth` applies `exists_paper_hierarchy_depth` to the level
one of an arbitrary smooth switch. Neither main theorem uses this module: they prove the same
bounds for the expansion that the induction selects, from the same working lemmas.

## What stays open

In `exists_paper_hierarchy_depth` the bound (5.22) for level one, its support, and the two
conditions (5.5) at the origin are hypotheses. The seed itself is an input of the corollary; it
is built in `Euler.Torus.Paper.TruncatedHierarchySeed`. Where the paper has an absolute power
`D^C`, the factor here is `L⁶ = D^(6(2a + b₀))`, which depends on the exponent `a` of the radius
of the envelope; the remainder carries no power of `D`, as in the paper. The level constants
`Clevel n i` depend on the order and on the level and not on the depth; `Ctotal n P` depends on
the depth. Neither is computed. The bound `γ ≤ 1` is a hypothesis.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent

open HierarchyTwistedProfile
open HierarchyTwistedProfile.PhysicalApproximationData

set_option maxHeartbeats 9000000 in
/-- Theorem 5.6 (cc:uf:hier:thm:depth) on the selected physical expansion.
One power of the parent scale controls every retained level and every
order of the two sums. No parent factor remains in the remainder estimate.
The level constants depend on the order and level, even when the same
profiles are constructed at a larger depth.

Statement. There are exponents `a₀ ≥ 30`, `b₀ ≥ 32` and, for every table `seedCost ≥ 0`, constants
`Clevel n i ≥ 0` and `Ctotal n P ≥ 0` with the following property. Let `data` be the hypotheses of
Subsection 5.1 for a parent with the numbers `D` and `freq`, let `a ≥ a₀`, `depth ≥ 2`,
`0 ≤ t₀ < T`, and put `ℓ = D⁻ᵃ`, `h = freq^(-1/2)`, `L = D^(2a + b₀)` and
`γ(t) = freq^(3/4) |center t|`. Let `b` be an expansion of depth `depth` over the parent whose
leading pressure has phase mean zero, whose first switching term has mean zero and is
perpendicular to `κ`, and whose second switching term is the divergence correction of the first
(`LeadingRelayData`). Let its level one vanish before `t₀` and outside the support of the
envelope of radius `ℓ`. Assume `|κ(t₀, 0)| = freq`, the two conditions (5.5)
for `center` with `D`, `γ` continuous and positive with `γ ≤ 1` on `[t₀, T]`, the bound
`‖V_1‖_[m],γ + freq ‖𝗽_1‖_[m],γ ≤ seedCost m · D²⁰ freq^(-5/4)` at every order `m`, and
`L⁶ freq^(-1/12) ≤ 1`. Then at the order `n`: (5.34), (5.35), (5.36) hold at each level
`1 ≤ i ≤ depth` with the constant `Clevel n i · L⁶`; the weighted norm of `W_osc` is at most
`Ctotal n depth · L⁶ freq^(-5/4)` and the norms of the sum of the means and of the sum of their
sources add up to at most `Ctotal n depth · L⁶ freq^(-5/2)`, which is (5.37); the remainder has
norm at most `Ctotal n depth · freq^(-5/4 - 2·depth/3)`, which is (5.38); and each level
satisfies `HierarchyLevelBound` with the constant `Ctotal n depth`.

Use. `exists_paper_hierarchy_depth_of_later_wave` and the version for every smooth switch are
obtained from this theorem by supplying the bound for level one.

Proof. For each finite order `H` the norms of the levels satisfy the recurrence of the norms and
the remainder has its bound (`exists_profileBounds_at_order`). The level bounds at the order `n`
use the recurrence up to the order `n + 3i`, restricted to the depth `i`; the sums and the last
clause use it up to the order `n + 1 + 3·depth`. -/
theorem exists_paper_hierarchy_depth :
    ∃ a₀ b₀ : ℕ, 30 ≤ a₀ ∧ 32 ≤ b₀ ∧
      ∀ seedCost : ℕ → ℝ, (∀ m, 0 ≤ seedCost m) →
      ∃ Clevel Ctotal : ℕ → ℕ → ℝ,
        (∀ n i, 0 ≤ Clevel n i) ∧ (∀ n i, 0 ≤ Ctotal n i) ∧
        ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure} {T t₀ D freq : ℝ}
          {hT : 0 < T} {k : Vec3} {center : ℝ → Vec3} {d : ParentGeometry hT U X k},
          (data : TruncatedHierarchyParent d p D freq) →
          ∀ (a : ℕ), a₀ ≤ a → ∀ (n : ℕ) {depth : ℕ}, 2 ≤ depth →
          ∀ (b : PhysicalApproximationData d p depth)
            (_lead : LeadingRelayData b) (ht₀ : 0 ≤ t₀) (htT : t₀ < T),
          let ℓ := (D ^ a)⁻¹
          let h := freq ^ (-1 / 2 : ℝ)
          let L := D ^ (2 * a + b₀)
          let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖
          ‖labelWaveVector X 0 0 k t₀‖ = freq →
          LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (U t) (X 0 t 0))
            (fun t => labelWaveVector X 0 0 k t) center t₀ T D →
          b.leading.Inactive t₀ (tsupport (periodizeCentered (radialEnvelope ℓ))) →
          ∀ (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t),
          (∀ t ∈ Icc t₀ T, γ t ≤ 1) →
          (∀ m,
            amplitudeSeminorm False ℓ h m hT ht₀ htT.le γ hγ hpos b.leading.output.V +
              freq * amplitudeSeminorm False ℓ h m hT ht₀ htT.le γ hγ hpos b.leading.output.p ≤
            seedCost m * D ^ (20 : ℕ) * freq ^ hierarchyOscExponent 1) →
          L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1 →
          let s := actualMeasuredLevels b.operators b.profiles depth b.leading.completionSwitch b.parentResidual
            freq (zero_le_one.trans data.frequency_ge_one)
            ℓ h hT ht₀ htT.le γ hγ hpos
          let F := b.profiles.velocity depth
          let N := unweightedSeminorm False ℓ h n hT
          let W := amplitudeSeminorm False ℓ h n hT ht₀ htT.le γ hγ hpos
          (∀ i ∈ Finset.Icc 1 depth,
            s.osc n i + s.oscSource n i ≤ Clevel n i * L ^ 6 * freq ^ hierarchyOscExponent i ∧
            s.mean n i + s.meanSource n i ≤ Clevel n i * L ^ 6 * freq ^ hierarchyMeanExponent i ∧
            s.completion n i ≤ Clevel n i * L ^ 6 * freq ^ hierarchyCompletionExponent i) ∧
          W (F - b.operators.average F) ≤ Ctotal n depth * L ^ 6 * freq ^ (-5 / 4 : ℝ) ∧
          N (∑ i ∈ Finset.Icc 2 depth, b.profiles.B i) +
              N (∑ i ∈ Finset.Icc 2 depth, b.paperMeanSource i) ≤
            Ctotal n depth * L ^ 6 * freq ^ (-5 / 2 : ℝ) ∧
          N (b.operators.remainder b.profiles depth) ≤ Ctotal n depth * freq ^ hierarchyOscExponent (depth + 1) ∧
          (∀ i ∈ Finset.Icc 1 depth, HierarchyLevelBound s freq L (Ctotal n depth) n i) := by
  -- the recurrence of the norms and the bound for the remainder, with a cost `K H` per order `H`
  obtain ⟨a₀, b₀, ha₀, hb₀, chooseK⟩ := exists_profileBounds_at_order
  refine ⟨a₀, b₀, ha₀, hb₀, fun seedCost hSeedCost => ?_⟩
  obtain ⟨K, hK, hAnalysis⟩ := chooseK seedCost hSeedCost
  -- the constants: `Clevel` sees the level only, `Ctotal` the whole depth
  let A (n p : ℕ) := hierarchyLevelConstant p (K (n + 1 + 3 * p)) p
  let Clevel (n i : ℕ) := 2 * hierarchyLevelConstant i (K (n + 3 * i)) i
  let Ctotal (n p : ℕ) := max (paperHierarchySumCost p (A n p))
    (paperHierarchyTailCost p (K (n + 1 + 3 * p)) (A n p))
  have hKA (n : ℕ) : 0 ≤ K n := zero_le_one.trans (hK n)
  have hA (n p : ℕ) : 0 ≤ A n p :=
    zero_le_one.trans (hierarchyLevelConstant_one_le (hKA _) _)
  have hCl (n i : ℕ) : 0 ≤ Clevel n i :=
    mul_nonneg zero_le_two (zero_le_one.trans (hierarchyLevelConstant_one_le (hKA _) _))
  have hCt (n p : ℕ) : 0 ≤ Ctotal n p :=
    (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (hA n p)).trans (le_max_left _ _)
  refine ⟨Clevel, Ctotal, hCl, hCt, ?_⟩
  intro U X p T t₀ D freq hT k center d data a ha n depth hDepth b lead ht₀ htT
    ℓ h L γ hFreqValue hCenter hInactive hγ hpos hγle hSeed hs s F N W
  have hf := data.frequency_ge_one
  have hL : 1 ≤ L := one_le_pow₀ (one_le_two.trans data.scale_ge_two)
  have hExp (u : ℝ) : 0 ≤ freq ^ u := Real.rpow_nonneg (zero_le_one.trans hf) u
  have hL₆ : 0 ≤ L ^ (6 : ℕ) := pow_nonneg (zero_le_one.trans hL) 6
  -- the recurrence up to the order `H`, for the given expansion
  have hRec (H : ℕ) := hAnalysis data a ha H hDepth b lead ht₀ htT
    hFreqValue hCenter hInactive hγ hpos hγle (fun m _ => hSeed m) hs
  -- the bounds of all levels at the order `n`, with one constant for the depth
  have hLevels (i : ℕ) (hi : i ∈ Finset.Icc 1 depth) :
      HierarchyLevelBound s freq L (A n depth) n i :=
    hierarchy_level_bounds_through_depth (m := n + 1)
      (hRec (n + 1 + 3 * depth)).1 hf hL (hK _) hs n (Nat.le_succ _) i hi
  -- the two sums (5.37)
  have hSum := b.paper_hierarchy_sums (by omega : 1 ≤ depth) n hf hL (hA n depth)
    ht₀ htT.le γ hγ hpos hLevels
  -- (5.34) to (5.36) with the constant of the level, then (5.37), (5.38) and the level bounds
  refine ⟨fun i hi => ?_, hSum.1.trans ?_, hSum.2.trans ?_, ?_, fun i hi => ?_⟩
  · exact (hRec (n + 3 * i)).1.paper_level_bounds hf hL (hK _) hs hi le_rfl
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL₆) (hExp _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL₆) (hExp _)
  · exact ((hRec (n + 1 + 3 * depth)).2 n le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hExp _))
  · have hCard : 1 ≤ ((Finset.Icc 1 depth).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hCost := le_mul_of_one_le_left (hA n depth) (show 1 ≤ 2 * ((Finset.Icc 1 depth).card : ℝ) by linarith)
    exact (hLevels i hi).mono hf hL (hCost.trans (le_max_left _ _))



open LocalizedAmplitude

set_option maxHeartbeats 4500000 in
/-- The actual switched later wave satisfies Theorem 5.6. The seed norm,
the two centered switch identities and the parent residual are supplied
by their physical constructions.

Statement. There are exponents `a₀ ≥ 30`, `b₀ ≥ 32` and constants `Clevel n i ≥ 0`,
`Ctotal n P ≥ 0` with the following property. Let `data` be the hypotheses of Subsection 5.1 for
a parent `U` with pressure `p` and the numbers `D` and `freq`; let `U` and its residual be odd and
`p` smooth and periodic. Let `a ≥ a₀`, `depth ≥ 2`, `ℓ = D⁻ᵃ`, `h = freq^(-1/2)`,
`L = D^(2a + b₀)` and `γ(t) = freq^(3/4) |center t|`. Assume `|κ(t₀, 0)| = freq` and the two
conditions (5.5) for `center` with `D`. Let `w` be a seed on the envelope of radius `ℓ` with
central value `center`, smooth and even in the label, with a switch of rate `r`. If `γ ≤ 1` on
`[t₀, T]` and `L⁶ freq^(-1/12) ≤ 1`, then there is an expansion `b` of depth `depth` whose level
one is the switched seed, and at every order `n` it satisfies the five conclusions of
`exists_paper_hierarchy_depth`: (5.34) to (5.36) at each level, (5.37), (5.38) and the level
bounds.

Use. `exists_paper_hierarchy_depth_from_center` combines this with the existence of the seed.

Proof. The switched seed has the bound (5.22) at every order with a constant times `D²⁰`, its
pressure has phase mean zero, and its switching term has mean zero and is perpendicular to
`κ`. The expansion with this level one and the residual of the parent as the first mean source
exists, and `exists_paper_hierarchy_depth` applies to it. -/
theorem exists_paper_hierarchy_depth_of_later_wave :
    ∃ a₀ b₀ : ℕ, 30 ≤ a₀ ∧ 32 ≤ b₀ ∧
      ∃ Clevel Ctotal : ℕ → ℕ → ℝ,
        (∀ n i, 0 ≤ Clevel n i) ∧ (∀ n i, 0 ≤ Ctotal n i) ∧
        ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
          {T t₀ D freq Cseed r : ℝ} {hT : 0 < T}
          {k : Vec3} {center : ℝ → Vec3} {d : ParentGeometry hT U X k},
          (data : TruncatedHierarchyParent d p D freq) →
          (hOdd : ∀ t ∈ Icc 0 T, Function.Odd (U t)) →
          (∀ t ∈ Icc 0 T, Function.Odd (momentumResidual (Icc 0 T) U p t)) →
          ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3)) →
          (∀ t ∈ Icc 0 T, SpatiallyPeriodic (p t)) →
          ∀ (a : ℕ), a₀ ≤ a → ∀ {depth : ℕ}, 2 ≤ depth →
          let ℓ := (D ^ a)⁻¹;
          let h := freq ^ (-1 / 2 : ℝ);
          let L := D ^ (2 * a + b₀);
          let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖;
          let M (t : ℝ) (x : Vec3) := fderiv ℝ (U t) (X 0 t x);
          let κ (t : ℝ) (x : Vec3) := labelWaveVector X 0 x k t;
          ‖κ t₀ 0‖ = freq →
          (hCenter : CenterWaveOn (fun t => M t 0) (fun t => κ t 0) center t₀ T D) →
          ∀ (w : SeedOn M κ center t₀ T ℓ D Cseed) (reg : w.HierarchyRegularity r h)
            (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)),
          (∀ t ∈ Icc t₀ T, γ t ≤ 1) →
          L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1 →
          let hγ : ContinuousOn γ (Icc t₀ T) :=
            (HasDerivWithinAt.continuousOn hCenter.amplitude).norm.const_mul _;
          let hpos (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < γ t :=
            mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le data.frequency_ge_one) _)
              (norm_pos_iff.mpr (hCenter.nonzero t ht).2.1);
          ∃ b : PhysicalApproximationData d p depth,
            b.leading = PhysicalLeadingInput.ofLaterWave d w reg data.flow data.velocity_smooth
              data.velocity_periodic hOdd hAmp ∧
            ∀ n : ℕ,
            let s := actualMeasuredLevels b.operators b.profiles depth b.leading.completionSwitch b.parentResidual
              freq (zero_le_one.trans data.frequency_ge_one)
              ℓ h hT reg.nonneg_start reg.start_lt_end.le γ hγ hpos
            let F := b.profiles.velocity depth
            let N := unweightedSeminorm False ℓ h n hT
            let W := amplitudeSeminorm False ℓ h n hT reg.nonneg_start reg.start_lt_end.le γ hγ hpos
            (∀ i ∈ Finset.Icc 1 depth,
              s.osc n i + s.oscSource n i ≤ Clevel n i * L ^ 6 * freq ^ hierarchyOscExponent i ∧
              s.mean n i + s.meanSource n i ≤ Clevel n i * L ^ 6 * freq ^ hierarchyMeanExponent i ∧
              s.completion n i ≤ Clevel n i * L ^ 6 * freq ^ hierarchyCompletionExponent i) ∧
            W (F - b.operators.average F) ≤ Ctotal n depth * L ^ 6 * freq ^ (-5 / 4 : ℝ) ∧
            N (∑ i ∈ Finset.Icc 2 depth, b.profiles.B i) +
                N (∑ i ∈ Finset.Icc 2 depth, b.paperMeanSource i) ≤
              Ctotal n depth * L ^ 6 * freq ^ (-5 / 2 : ℝ) ∧
            N (b.operators.remainder b.profiles depth) ≤ Ctotal n depth * freq ^ hierarchyOscExponent (depth + 1) ∧
            (∀ i ∈ Finset.Icc 1 depth, HierarchyLevelBound s freq L (Ctotal n depth) n i) := by
  -- the bound (5.22) for the switched seed, with a cost for each order
  obtain ⟨V, hV, hVelocity⟩ := exists_velocityJetBounds
  obtain ⟨aSeed, haSeed, hSeed⟩ := exists_parent_seed_twistedLeading_ampSeminorm_le V hV
  choose seedCost hCost hSeedBound using hSeed
  obtain ⟨aBounds, b₀, _, hb₀, hBounds⟩ := exists_paper_hierarchy_depth
  obtain ⟨Clevel, Ctotal, hClevel, hCtotal, hMain⟩ := hBounds seedCost hCost
  refine ⟨max aSeed aBounds, b₀, haSeed.trans (le_max_left _ _), hb₀,
    Clevel, Ctotal, hClevel, hCtotal, ?_⟩
  intro U X p T t₀ D freq Cseed r hT k center d data hOdd hOddRes hp hpper a ha depth hDepth
    ℓ h L γ M κ hCarrier hCenter w reg hAmp hγle hsmall hγ hpos
  have hD := one_le_two.trans data.scale_ge_two
  have hD₀ := zero_lt_one.trans_le hD
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hD₀ _)
  have hRadius : ℓ ≤ (D ^ aSeed)⁻¹ :=
    inv_anti₀ (pow_pos hD₀ _) (pow_le_pow_right₀ hD ((le_max_left _ _).trans ha))
  have hVel := hVelocity data
  -- the expansion whose level one is the switched seed
  let leading := PhysicalLeadingInput.ofLaterWave d w reg data.flow data.velocity_smooth
    data.velocity_periodic hOdd hAmp
  obtain ⟨b, hLeading⟩ := exists_physicalApproximationData d data.time_le_one data.flow
    data.velocity_smooth hp data.velocity_periodic hpper hOdd hOddRes leading depth
  -- level one vanishes before `t₀` and outside the support of the envelope
  have hInactive : b.leading.Inactive t₀ (tsupport (periodizeCentered (radialEnvelope ℓ))) := by
    rw [hLeading]
    exact PhysicalLeadingInput.ofLaterWave_inactive d w reg data.flow data.velocity_smooth
      data.velocity_periodic hOdd hAmp (isClosed_tsupport _) (subset_tsupport _)
  -- the leading pressure and the switching term have phase mean zero; the latter is transverse
  have hRelay : b.LeadingRelayData := by
    constructor
    · intro t ht x
      rw [hLeading]
      exact w.twistedPressure_phaseMean_zero reg k ht x
    · change profilePhaseAverage hT b.leading.leadingSwitch = 0
      rw [hLeading]
      exact w.twistedLeadingSwitch_average_zero reg k
    · intro t ht x s
      rw [hLeading]
      have hw := w.twistedLeadingSwitch_transverse reg d.covector d.covector_value (t,x,s)
        ⟨ht, mem_univ _⟩
      have he := d.oscillation.covector_independent (t,x,0) ⟨ht,mem_univ _⟩ s
      change d.covector.val.val.val (t,x,s) = d.covector.val.val.val (t,x,0) at he
      rw [he] at hw
      exact hw
    · rw [hLeading]
      rfl
  -- the bound (5.22) in the norms of the expansion
  have hLeadNorm (m : ℕ) :
      amplitudeSeminorm False ℓ h m hT reg.nonneg_start reg.start_lt_end.le γ hγ hpos b.leading.output.V +
        freq * amplitudeSeminorm False ℓ h m hT reg.nonneg_start reg.start_lt_end.le γ hγ hpos
          b.leading.output.p ≤ seedCost m * D ^ (20 : ℕ) * freq ^ hierarchyOscExponent 1 := by
    have hNorm := hSeedBound m data.time_le_one data.scale_ge_two hℓ hRadius data.frequency_ge_one
      hCarrier data.flow data.velocity_smooth data.velocity_periodic data.deformation_le
      data.inverse_deformation_le hVel hCenter w reg
    rw [hLeading]
    change amplitudeSeminorm False ℓ h m hT reg.nonneg_start reg.start_lt_end.le γ hγ hpos
        (SeedOn.twistedLeading reg k) +
      freq * amplitudeSeminorm False ℓ h m hT reg.nonneg_start reg.start_lt_end.le γ hγ hpos
        (SeedOn.twistedPressure reg k) ≤ _
    have he : hierarchyOscExponent 1 = -5 / 4 := by norm_num [hierarchyOscExponent]
    simpa only [he] using hNorm
  exact ⟨b, hLeading, fun n => hMain data a ((le_max_right _ _).trans ha) n hDepth b hRelay
    reg.nonneg_start reg.start_lt_end hCarrier hCenter hInactive hγ hpos hγle hLeadNorm hsmall⟩

end TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent
