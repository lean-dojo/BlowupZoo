/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyConstruction.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.HierarchyDepthGeneral
public import Euler.Torus.Paper.TruncatedHierarchySeed

/-!
# Theorem 5.6 from the prescribed central wave: the seed and the expansion with its bounds

## Motivation

Does the wave prescribed at the origin determine an expansion with the bounds of Theorem 5.6?
Theorem 5.6 of the paper (Subsection 5.5.2) bounds every level of the finite expansion over a
truncated parent at every order of differentiation, and bounds its remainder at the depth `P`.
In the paper the wave is prescribed only at the origin (Subsection 5.1): the seed on the
envelope, the switched leading oscillation and all higher profiles are built from that central
wave. This module states the theorem in this form, from the hypotheses of Subsection 5.1 and the
central wave to the expansion with all its bounds. These bounds make the residual of the next
approximate solution small (Lemma 5.8).

## The idea

Two results are put together. The first extends the central wave to a seed on the envelope: at
each label the seed equation is solved from the projection (5.4) of the central amplitude, and
because the radius is small the seed stays close to its value at the origin, which is (5.19).
The second takes this seed with the switch of Subsection 6.2 as level one, runs the expansion,
and proves the bounds by induction on the level. Each of the two results needs the radius of
the envelope below its own negative power of `D`; the threshold `a₀` here is the larger of the
two exponents.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth_from_center`:
  there are exponents `a₀ ≥ 30`, `b₀ ≥ 32` and constants `Clevel n i`, `Ctotal n P` such that the
  following holds. Let the parent satisfy the hypotheses of Subsection 5.1 with the numbers
  `D ≥ 2` and `λ ≥ 1` (`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent`), be odd with
  an odd residual, and have a smooth periodic pressure. Let `0 ≤ t₀ < T`, let `r ≥ 0` be the
  rate of the switch, `a ≥ a₀`, `P ≥ 2`, `ℓ = D⁻ᵃ`, `h = λ^(-1/2)` and `L = D^(2a + b₀)`. Let the
  central wave have `|κ(t₀, 0)| = λ`, satisfy the two conditions (5.5) with `D`, and have
  `γ = λ^(3/4) |a(·, 0)| ≤ 1` on `[t₀, T]`.
  If `L⁶ λ^(-1/12) ≤ 1`, then there are a seed on the envelope of radius `ℓ` and the expansion
  of depth `P` whose level one is the switched seed, such that for every order `n` and every
  level `1 ≤ i ≤ P`:
  `‖V_i‖_[n],γ + λ ‖𝗽_i‖_[n],γ + ‖f_i + f_i^S‖_[n],γ ≤ Clevel n i · L⁶ λ^(-5/4 - 2(i-1)/3)` (5.34),
  `‖B_i‖_[n] + ‖f̄_i‖_[n] ≤ Clevel n i · L⁶ λ^(-5/2 - 2(i-2)/3)` (5.35),
  `‖C_i‖_[n],γ ≤ Clevel n i · L⁶ λ^(-9/4 - 2(i-1)/3)` (5.36),
  `‖W_osc‖_[n],γ ≤ Ctotal n P · L⁶ λ^(-5/4)` and
  `‖∑ B_i‖_[n] + ‖∑ f̄_i‖_[n] ≤ Ctotal n P · L⁶ λ^(-5/2)` (5.37), and
  `‖R_P‖_[n] ≤ Ctotal n P · λ^(-5/4 - 2P/3)` (5.38), the last without a power of `D`.

## Relations

The theorem is a corollary of two results of this folder:
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_localizedSeed`
(`Euler.Torus.Paper.TruncatedHierarchySeed`), which gives the seed, and
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth_of_later_wave`
(`Euler.Torus.Paper.HierarchyDepthGeneral`), which gives the bounds for a given seed. The norms
are `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm` and
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm`, the table of the norms of the levels is
`TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels` (`Euler.Torus.Hierarchy.ActualNorms`),
and the three exponents are `TorusEuler.hierarchyOscExponent`, `TorusEuler.hierarchyMeanExponent`
and `TorusEuler.hierarchyCompletionExponent` (`Euler.Torus.Hierarchy.Exponents`). The same
statement for every smooth switch, and not only the one of Subsection 6.2, is
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth_of_cutoff`
(`Euler.Torus.Paper.GenericWaveSwitchDepth`). No other module uses the theorem of this module:
the authors' ledger lists it under Theorem 5.6, and neither main theorem depends on it.

## What stays open

The two conditions (5.5) on the central wave are hypotheses
(`TorusEuler.LocalizedAmplitude.CenterWaveOn`); Section 6 of the paper supplies them, in Lean
`TorusEuler.LocalizedAmplitude.firstWave_centerWaveOn` and
`TorusEuler.LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold`. The record of the
parent is built from a velocity with the Fourier and pressure bounds of Subsection 5.1 by
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_of_torus_bands_and_coercivity`
(`Euler.Torus.Paper.PhysicalParentInputs`). The switch is the function of Subsection 6.2 with
an arbitrary rate `r ≥ 0`; the first wave of the paper, whose switch is identically one, is
covered by the version for every smooth switch. Where the paper writes `D^C λ^(-1/12) ≤ 1` with
an absolute exponent, the condition here is `L⁶ λ^(-1/12) ≤ 1` with `L = D^(2a + b₀)`, so the
power of `D` depends on the exponent `a` of the radius. The bound `γ ≤ 1`, which in the paper
follows from the normalization of the seed, is a hypothesis. The constants `Clevel` and `Ctotal`
are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent

open LocalizedAmplitude
open PhysicalApproximationData

/-- Theorem 5.6 constructs the actual hierarchy from a truncated parent and
its prescribed central wave. At each depth one selected expansion works
at every order, with constants uniform in the parent and carrier.

Statement. There are exponents `a₀ ≥ 30`, `b₀ ≥ 32` and nonnegative constants `Clevel n i`,
`Ctotal n P` with the following property. Let `data` be the hypotheses of Subsection 5.1 for a
parent `U` with flow `X`, pressure `p` and the numbers `D` and `freq`; let `U` and its residual be
odd and `p` smooth and periodic. Let `0 ≤ t₀ < T`, `r ≥ 0`, `a ≥ a₀`, `depth ≥ 2`, and put
`ℓ = D⁻ᵃ`, `h = freq^(-1/2)`, `L = D^(2a + b₀)`, `γ(t) = freq^(3/4) |center t|`. Assume
`|κ(t₀, 0)| = freq`, the two conditions (5.5) for `center` with the constant `D`, `γ ≤ 1` on
`[t₀, T]` and `L⁶ freq^(-1/12) ≤ 1`. Then there are a seed `w` on the envelope of radius `ℓ` with
central value `center`, smooth and even in the label, and an expansion `b` of depth `depth` whose
level one is the seed `w` with the switch of rate `r`, such that for every order `n`: at each
level `1 ≤ i ≤ depth` the oscillation, its pressure and its source satisfy (5.34), the mean and
its source (5.35) and the divergence correction (5.36), each with the constant
`Clevel n i · L⁶`; the oscillatory part of the sum and the sums of the means and of their
sources satisfy (5.37) with `Ctotal n depth · L⁶`; and the remainder satisfies (5.38) with
`Ctotal n depth` and no power of `D`. The last clause repeats the level bounds in the form
`HierarchyLevelBound`, which also covers the auxiliary sums `Y_i` and `Z_i`.

Use. This is the form of Theorem 5.6 that starts from the data of Subsection 5.1; no module of
the library uses it.

Proof. `exists_localizedSeed` gives the seed and `exists_paper_hierarchy_depth_of_later_wave`
the expansion and its bounds; `a₀` is the larger of their two thresholds. -/
theorem exists_paper_hierarchy_depth_from_center :
    ∃ a₀ b₀ : ℕ, 30 ≤ a₀ ∧ 32 ≤ b₀ ∧
      ∃ Clevel Ctotal : ℕ → ℕ → ℝ,
        (∀ n i, 0 ≤ Clevel n i) ∧ (∀ n i, 0 ≤ Ctotal n i) ∧
        ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
          {T t₀ D freq r : ℝ} {hT : 0 < T}
          {k : Vec3} {center : ℝ → Vec3} {d : ParentGeometry hT U X k},
          (data : TruncatedHierarchyParent d p D freq) →
          (hOdd : ∀ t ∈ Icc 0 T, Function.Odd (U t)) →
          (∀ t ∈ Icc 0 T, Function.Odd (momentumResidual (Icc 0 T) U p t)) →
          ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3)) →
          (∀ t ∈ Icc 0 T, SpatiallyPeriodic (p t)) →
          0 ≤ t₀ → t₀ < T → 0 ≤ r →
          ∀ (a : ℕ), a₀ ≤ a → ∀ {depth : ℕ}, 2 ≤ depth →
          let ℓ := (D ^ a)⁻¹;
          let h := freq ^ (-1 / 2 : ℝ);
          let L := D ^ (2 * a + b₀);
          let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖;
          let M (t : ℝ) (x : Vec3) := fderiv ℝ (U t) (X 0 t x);
          let κ (t : ℝ) (x : Vec3) := labelWaveVector X 0 x k t;
          ‖κ t₀ 0‖ = freq →
          (hCenter : CenterWaveOn (fun t => M t 0) (fun t => κ t 0) center t₀ T D) →
          (∀ t ∈ Icc t₀ T, γ t ≤ 1) →
          L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1 →
          let hγ : ContinuousOn γ (Icc t₀ T) :=
            (HasDerivWithinAt.continuousOn hCenter.amplitude).norm.const_mul _;
          let hpos (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < γ t :=
            mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le data.frequency_ge_one) _)
              (norm_pos_iff.mpr (hCenter.nonzero t ht).2.1);
          ∃ (Cseed : ℝ) (w : SeedOn M κ center t₀ T ℓ D Cseed)
            (reg : w.HierarchyRegularity r h)
            (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
            (b : PhysicalApproximationData d p depth),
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
  obtain ⟨aSeed, _, hSeed⟩ := exists_localizedSeed
  obtain ⟨aDepth, b₀, haDepth, hb₀, Clevel, Ctotal, hClevel, hCtotal, hDepthBounds⟩ :=
    exists_paper_hierarchy_depth_of_later_wave
  refine ⟨max aSeed aDepth, b₀, haDepth.trans (le_max_right _ _), hb₀,
    Clevel, Ctotal, hClevel, hCtotal, ?_⟩
  intro U X p T t₀ D freq r hT k center d data hOdd hOddRes hp hpper ht₀ htT hr
    a ha depth hDepth ℓ h L γ M κ hCarrier hCenter hγle hsmall hγ hpos
  obtain ⟨Cseed, w, reg, hAmp⟩ :=
    hSeed data hOdd ht₀ htT hr a ((le_max_left _ _).trans ha) hCarrier hCenter
  obtain ⟨b, hLeading, hLevels⟩ := hDepthBounds data hOdd hOddRes hp hpper
    a ((le_max_right _ _).trans ha) hDepth hCarrier hCenter w reg hAmp hγle hsmall
  exact ⟨Cseed, w, reg, hAmp, b, hLeading, hLevels⟩

end TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent
