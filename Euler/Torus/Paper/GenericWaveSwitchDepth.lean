/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGenericWaveSwitchDepth.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.GenericSwitchWeighted
public import Euler.Torus.Paper.GenericWaveSwitch
public import Euler.Torus.Paper.HierarchyDepthGeneral
public import Euler.Torus.Paper.TruncatedHierarchySeed

/-!
# Theorem 5.6 for every smooth cutoff in time

## Motivation

Theorem 5.6 of the paper (Subsection 5.5) bounds the finite expansion over a parent at every
derivative order: the oscillatory correction `V_p` of level `p` with its source and pressure
by `λ^(-5/4 - 2(p-1)/3)`, the mean `B_p` and its source by `λ^(-5/2 - 2(p-2)/3)`, the divergence
correction `C_p` by `λ^(-9/4 - 2(p-1)/3)`, each up to a fixed power of `𝖣`; the sums (5.37); and
the remainder `R_P` by `λ^(-5/4 - 2P/3)` with no power of `𝖣`, which is (5.38). The depth `P`
then makes the remainder as small as the next step needs. The theorem is stated for the
expansion of a step, whose leading wave carries the cutoff `χ` of that step. Does the library
prove it under the standing hypotheses of Subsection 5.1, for every smooth cutoff with values
in `[0, 1]` that vanishes before the activation time, including `χ ≡ 1`? This module proves
that it does, with one seed for all cutoffs and all depths. Neither main theorem uses this
module.

## The idea

Three ingredients are combined. From the standing hypotheses and a central wave with the
two conditions (5.5), one obtains a localized seed on the envelope, the same for every
cutoff. For a cutoff `χ` the leading input `χ A₁`, `χ 𝗽[A₁]` and the two switch terms are
built, and the expansion of any depth `P ≥ 2` over the parent is formed from it; the residual
of the parent enters the first mean equation. The leading wave has the bound (5.22),
`‖χ A₁‖ + λ ‖χ 𝗽[A₁]‖ ≤ C_n 𝖣^20 λ^(-5/4)`, because `|χ| ≤ 1`. The general form of the theorem
then applies: it takes any expansion whose leading wave has this bound, vanishes before `t₀`
and outside the envelope, and has the properties used by Lemma 5.5, and it returns the
bounds of all levels by the induction over the level at all orders at once, under the
condition `L⁶ λ^(-1/12) ≤ 1` with `L = 𝖣^(2a + b₀)`.

## Main results

* **family**
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth_of_cutoff`
  (Theorem 5.6): there are exponents `a₀ ≥ 30`, `b₀ ≥ 32` and constants `Clevel n i`, `Ctotal n i`
  such that, for every parent with the standing hypotheses of a step, odd with an odd
  residual, every radius `ℓ = D^(-a)` with `a ≥ a₀`, every central wave with (5.5) and `γ ≤ 1`,
  and `L⁶ λ^(-1/12) ≤ 1`: there is a localized seed such that, for every cutoff `χ` and every
  depth `P ≥ 2`, the expansion with the leading input of `χ` satisfies, at every order `n`, the
  bounds (5.34) to (5.36) for the levels `1, …, P` with the factor `Clevel n i · L⁶`, the two
  bounds (5.37) for the sums with the factor `Ctotal n P · L⁶`, and
  `‖R_P‖_[n] ≤ Ctotal n P · λ^(-5/4 - 2P/3)`.

## Relations

The general form is
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth`
(`Euler.Torus.Paper.HierarchyDepthGeneral`). The seed is
`TruncatedHierarchyParent.exists_localizedSeed` (`Euler.Torus.Paper.TruncatedHierarchySeed`),
the bound for the leading wave is
`TorusEuler.LocalizedAmplitude.exists_parent_seed_genericSwitch_ampSeminorm_le`
(`Euler.Torus.Paper.GenericSwitchWeighted`), and the leading input with its supports is
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff`
(`Euler.Torus.Paper.GenericWaveSwitch`). The standing hypotheses are the record
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent`
(`Euler.Torus.Paper.TruncatedHierarchyBounds`), and the derivative bounds of the parent come
from its Fourier support by `TruncatedHierarchyParent.exists_velocityJetBounds`.
`Euler.Torus.Paper.PhysicalLaterStep` uses this theorem to state Lemmas 5.8, 5.9 and 5.10 for
every cutoff. The induction of the main theorem proves the same bounds for the expansion
that it selects, through the working lemmas of the folder `Hierarchy/`.

## What stays open

The central wave with the two conditions (5.5) and the bound `γ ≤ 1` are hypotheses; they are
supplied by Lemma 6.1 for the first wave and by Lemma 2.5 for a later wave. The constants
`Clevel` and `Ctotal` and the exponents `a₀`, `b₀` are not computed. The power of `𝖣` in the
bounds of the levels is `L⁶ = 𝖣^(6(2a + b₀))`, which depends on the exponent `a` of the radius;
the paper writes one absolute exponent `C`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent

open HierarchyTwistedProfile HierarchyTwistedProfile.PhysicalApproximationData LocalizedAmplitude

set_option maxHeartbeats 4500000 in
/-- Theorem 5.6 for the localized seed of a prescribed central wave and every
smooth cutoff on the parent slab, including the constant first-wave cutoff.
The seed is shared by all cutoffs and retained depths.

There are exponents `a₀ ≥ 30` and `b₀ ≥ 32` and nonnegative constants `Clevel n i` and
`Ctotal n i` with the following property. Let `U` be a parent on `[0, T]` with flow `X`, pressure
`p` and the standing hypotheses of Subsection 5.1 for the bound `D` and the frequency `λ = freq`
(`TruncatedHierarchyParent`: `T ≤ 1`, `D ≥ 2`, `λ ≥ 1`, the bounds (5.1), frequencies at most `2D`
for `U` and `4D` for its residual, and residual at most `λ^(-5/2)`), with `U` and its residual
odd and `p` smooth and periodic. Let `0 ≤ t₀ < T`, `a ≥ a₀`, `ℓ = D^(-a)`, `h = λ^(-1/2)` and
`L = D^(2a + b₀)`. Let `center` be a central wave over the parent with the two conditions (5.5)
(`CenterWaveOn`), with wave vector of length `λ` at the origin at the time `t₀`, and let
`γ(t) = λ^(3/4) |center t| ≤ 1` on `[t₀, T]`. Assume `L⁶ λ^(-1/12) ≤ 1`. Then there is a localized
seed, with its regularity record and with an amplitude that is even in the label, such that
for every cutoff `χ` and every depth `P ≥ 2` there is an expansion `b` over the parent whose
leading input is `PhysicalLeadingInput.ofPaperCutoff` of `χ` and which satisfies at every
order `n`, for the levels `1 ≤ i ≤ P`:
`‖V_i‖ + λ ‖𝗽_i‖ + ‖f_i + f_i^S‖ ≤ Clevel n i · L⁶ λ^(-5/4 - 2(i-1)/3)` in `‖·‖_[n],γ`;
`‖B_i‖ + ‖f̄_i‖ ≤ Clevel n i · L⁶ λ^(-5/2 - 2(i-2)/3)` in `‖·‖_[n]`; and
`‖C_i‖ ≤ Clevel n i · L⁶ λ^(-9/4 - 2(i-1)/3)` in `‖·‖_[n],γ`. Moreover
`‖W_osc‖_[n],γ ≤ Ctotal n P · L⁶ λ^(-5/4)`, the sum of the means plus the sum of their sources
is at most `Ctotal n P · L⁶ λ^(-5/2)` in `‖·‖_[n]`, the remainder satisfies
`‖R_P‖_[n] ≤ Ctotal n P · λ^(-5/4 - 2P/3)`, and every level satisfies `HierarchyLevelBound` with
the loss `L` and the constant `Ctotal n P`.

These are (5.34) to (5.38) with `L⁶` in the place of `𝖣^C`. Lemmas 5.8 to 5.10 take the
bounds of the levels as their input. The proof builds the seed (`exists_localizedSeed`), the
leading input of `χ` and the expansion, proves the bound of the leading wave
(`exists_parent_seed_genericSwitch_ampSeminorm_le`), and applies
`exists_paper_hierarchy_depth`. -/
theorem exists_paper_hierarchy_depth_of_cutoff :
    ∃ a₀ b₀ : ℕ, 30 ≤ a₀ ∧ 32 ≤ b₀ ∧
      ∃ Clevel Ctotal : ℕ → ℕ → ℝ,
        (∀ n i, 0 ≤ Clevel n i) ∧ (∀ n i, 0 ≤ Ctotal n i) ∧
        ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
          {T t₀ D freq : ℝ} {hT : 0 < T}
          {k : Vec3} {center : ℝ → Vec3} {d : ParentGeometry hT U X k},
          (data : TruncatedHierarchyParent d p D freq) →
          (hOdd : ∀ t ∈ Icc 0 T, Function.Odd (U t)) →
          (∀ t ∈ Icc 0 T, Function.Odd (momentumResidual (Icc 0 T) U p t)) →
          ContDiffOn ℝ ∞ (Function.uncurry p) (Icc 0 T ×ˢ (univ : Set Vec3)) →
          (∀ t ∈ Icc 0 T, SpatiallyPeriodic (p t)) →
          0 ≤ t₀ → t₀ < T →
          ∀ (a : ℕ), a₀ ≤ a →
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
            (reg : w.HierarchyRegularity 0 h)
            (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)),
            ∀ (χ : PaperWaveCutoff t₀ T) {depth : ℕ}, 2 ≤ depth →
            ∃ b : PhysicalApproximationData d p depth,
              b.leading = PhysicalLeadingInput.ofPaperCutoff d w reg χ data.flow data.velocity_smooth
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
  -- the constants: derivative bounds of a parent, size of the leading wave, the general theorem
  obtain ⟨V, hV, hVelocity⟩ := exists_velocityJetBounds
  obtain ⟨aNorm, haNorm, hNorm⟩ := exists_parent_seed_genericSwitch_ampSeminorm_le V hV
  choose seedCost hCost hSeedBound using hNorm
  obtain ⟨aBounds, b₀, _, hb₀, hBounds⟩ := exists_paper_hierarchy_depth
  obtain ⟨Clevel, Ctotal, hClevel, hCtotal, hMain⟩ := hBounds seedCost hCost
  obtain ⟨aSeed, _, hSeed⟩ := exists_localizedSeed
  let a₀ := max aSeed (max aNorm aBounds)
  refine ⟨a₀, b₀, ?_, hb₀, Clevel, Ctotal, hClevel, hCtotal, ?_⟩
  · exact haNorm.trans ((le_max_left aNorm aBounds).trans (le_max_right aSeed _))
  intro U X p T t₀ D freq hT k center d data hOdd hOddRes hp hpper ht₀ htT
    a ha ℓ h L γ M κ hCarrier hCenter hγle hsmall hγ hpos
  have haSeed : aSeed ≤ a := (le_max_left aSeed _).trans ha
  have haNorm' : aNorm ≤ a := ((le_max_left aNorm aBounds).trans (le_max_right aSeed _)).trans ha
  have haBounds : aBounds ≤ a := ((le_max_right aNorm aBounds).trans (le_max_right aSeed _)).trans ha
  -- the localized seed of the central wave, the same for every cutoff and depth
  obtain ⟨Cseed, w, reg, hAmp⟩ := hSeed (r := 0) data hOdd ht₀ htT le_rfl a haSeed hCarrier hCenter
  refine ⟨Cseed, w, reg, hAmp, ?_⟩
  intro χ depth hDepth
  have hD := one_le_two.trans data.scale_ge_two
  have hDpos := zero_lt_one.trans_le hD
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hDpos _)
  have hRadius : ℓ ≤ (D ^ aNorm)⁻¹ :=
    inv_anti₀ (pow_pos hDpos _) (pow_le_pow_right₀ hD haNorm')
  have hVel := hVelocity data
  -- the leading input of the cutoff `χ` and the expansion of the given depth over the parent
  let leading := PhysicalLeadingInput.ofPaperCutoff d w reg χ data.flow data.velocity_smooth
    data.velocity_periodic hOdd hAmp
  obtain ⟨b, hLeading⟩ := exists_physicalApproximationData d data.time_le_one data.flow
    data.velocity_smooth hp data.velocity_periodic hpper hOdd hOddRes leading depth
  -- the leading profiles vanish before `t₀` and outside the envelope, and satisfy Lemma 5.5
  have hInactive : b.leading.Inactive t₀ (tsupport (periodizeCentered (radialEnvelope ℓ))) := by
    rw [hLeading]
    exact PhysicalLeadingInput.ofPaperCutoff_inactive d w reg χ data.flow data.velocity_smooth
      data.velocity_periodic hOdd hAmp (isClosed_tsupport _) (subset_tsupport _)
  have hRelay : b.LeadingRelayData :=
    PhysicalLeadingInput.ofPaperCutoff_relay d w reg χ data.flow data.velocity_smooth
      data.velocity_periodic hOdd hAmp b hLeading
  -- the bound (5.22) for the leading wave with the cutoff, at every order
  have hLeadNorm (m : ℕ) :
      amplitudeSeminorm False ℓ h m hT ht₀ htT.le γ hγ hpos b.leading.output.V +
        freq * amplitudeSeminorm False ℓ h m hT ht₀ htT.le γ hγ hpos b.leading.output.p ≤
          seedCost m * D ^ (20 : ℕ) * freq ^ hierarchyOscExponent 1 := by
    have hVC (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3) (hx : x ∈ centeredCell) (s : ℝ) :=
      SeedOn.genericLeading_cell_eval reg k χ ⟨ht₀.trans ht.1, ht.2⟩ hx s
    have hPC (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3) (hx : x ∈ centeredCell) (s : ℝ) :=
      SeedOn.genericPressure_cell_eval reg k χ ⟨ht₀.trans ht.1, ht.2⟩ hx s
    have hNorm := hSeedBound m data.time_le_one data.scale_ge_two hℓ hRadius data.frequency_ge_one
      hCarrier data.flow data.velocity_smooth data.velocity_periodic data.deformation_le
      data.inverse_deformation_le hVel hCenter w reg χ.value
      (SeedOn.genericLeading reg k χ) (SeedOn.genericPressure reg k χ)
      (fun t ht => χ.abs_le_one ⟨ht₀.trans ht.1, ht.2⟩) hVC hPC
    rw [hLeading]
    change amplitudeSeminorm False ℓ h m hT ht₀ htT.le γ hγ hpos (SeedOn.genericLeading reg k χ) +
      freq * amplitudeSeminorm False ℓ h m hT ht₀ htT.le γ hγ hpos (SeedOn.genericPressure reg k χ) ≤ _
    have he : hierarchyOscExponent 1 = -5 / 4 := by norm_num [hierarchyOscExponent]
    simpa only [he] using hNorm
  exact ⟨b, hLeading, fun n => hMain data a haBounds n hDepth b hRelay
    ht₀ htT hCarrier hCenter hInactive hγ hpos hγle hLeadNorm hsmall⟩

end TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent
