/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Stage.MeanBounds
import NavierStokes.Actual.Base.InitializedPhysicalBackground
import NavierStokes.Actual.Iteration.Ledger
import NavierStokes.Actual.Mean.PhysicalData

/-!
# Physical bounds for the mean families and the initialization

A `MeanInput` is a coherent mean family on the normalized slow region `(1/2, 2)`
together with its native smoothness, annular support and class estimate. From
these it gets smoothness and jet bounds `‖∂ᵐ F‖ ≤ C q^(hα - loss m)` of the
physical field on the sublevel `{q < qbig}`. The same bounds give the finite
initialization: the potential `entranceAlignedPotential + W + M_T + M_R` (a wave and the
temporal and rank streams), the direct angular field `M_B`, and the pressure
increment. The initialized velocity is bounded at the endpoint with the fixed loss
`initialLoss`. The last section builds the mean inputs of the initialization and of every cycle
from the constructed families.

## Main definitions

* `MeanInput`: a coherent mean family with its smoothness, support and class estimate.
* `initialPotential`, `initialVelocity`: the potential and velocity of the initialization.
* `initialPressureIncrement`: the pressure increment of the initialization.

## Main results

* `MeanInput.field_bound`, `MeanInput.angular_bound`: jet bounds of the physical field on the
  sublevel `{q < qbig}`.
* `initialPotential_smooth`: smoothness of the initialized potential.
* `represented_initial_rate`: the endpoint bound, with loss `initialLoss`, on the velocity of any
  stage families that agree with the initialized potential and direct field near the endpoint.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 9.4: physical derivative bounds whose loss in powers of `q` is independent of the stage;
  Lemma 9.8: the bounds (9.17); the proof of Proposition 9.9, Step 1: the bounds for the fixed
  background and initialization.
-/

noncomputable section

namespace NavierStokes.SelectedPhysicalStageBounds

open Set Function Filter ProblemStatement DiagonalResidual
open scoped Topology ContDiff BigOperators

/-- The normalized slow region `1/2 < r < 2` on which the mean families live. -/
noncomputable def region (h : ℝ) : Set Plane :=
  PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2

/-- The slow region is open. -/
theorem region_open {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) : IsOpen (region h) :=
  PhysicalMeanDomain.normalizedSlowDomain_open (by linarith) (by linarith) _ _

/-- A coherent mean family of degree `degree` on the slow region, with its first
band, its gap bound, the radii of its annular support, and its native class `α`:
each native term is smooth, supported in the annulus, and has jets of order
`q^(hα)`. -/
structure MeanInput (h degree : ℝ) where
  /-- First band of the family. -/
  firstBand : ℕ
  /-- Bound on the gaps between consecutive bands. -/
  gapBound : ℕ
  /-- Inner radius of the support annulus. -/
  lowerRadius : ℝ
  /-- Outer radius of the support annulus. -/
  upperRadius : ℝ
  /-- Native class exponent. -/
  alpha : ℝ
  /-- The coherent family itself. -/
  family : PhysicalMeanJetBounds.CoherentFamily h degree firstBand gapBound (region h) ℝ
  /-- The first band is at least 4. -/
  band_four : 4 ≤ firstBand
  /-- The inner radius is positive. -/
  lower_pos : 0 < lowerRadius
  /-- Smoothness of each native term on the slow domain. -/
  smooth : ∀ n ≥ firstBand, ContDiffOn ℝ ∞ (family.native n)
    (PhysicalMeanDomain.slowDomain (region h))
  /-- Each native term is supported in the annulus. -/
  support : PhysicalMeanJetBounds.NativeSupport h lowerRadius upperRadius firstBand (region h)
    family.native
  /-- The native class estimate at exponent `h α`. -/
  jets : PhysicalMeanJetBounds.NativeJets firstBand (region h) (h * alpha) family.native

/-- A `MeanInput` from a moving field on a slow region with carrier `region h`
and a native class estimate. -/
noncomputable def MeanInput.ofMoving {h degree a b α : ℝ} {N Δ : ℕ}
    (R : LocalSignedRequest.SlowRegion (2 * h)) (hR : R.carrier = region h)
    (M : PhysicalMeanJetBounds.CoherentFamily h degree N Δ (region h) ℝ)
    (hN : 4 ≤ N) (ha : 0 < a)
    (hm : GaugeMomentBalances.MovingField R a b M.native)
    (hj : PhysicalMeanJetBounds.NativeJets N R.carrier (h * α) M.native) : MeanInput h degree where
  firstBand := N
  gapBound := Δ
  lowerRadius := a
  upperRadius := b
  alpha := α
  family := M
  band_four := hN
  lower_pos := ha
  smooth n _ := by simpa only [hR] using hm.smooth n
  support n _ := by
    have hs := hm.supported n
    simp only [hR] at hs
    exact hs
  jets := by simpa only [hR] using hj

/-- The physical field of a mean input is smooth on the sublevel below its first
scale. -/
theorem MeanInput.field_smooth {h degree qbig : ℝ} (M : MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand) :
    ContDiffOn ℝ ∞ M.family.field (CutStageEstimates.physicalSublevel h qbig) :=
  LocalMeanPhysicalBounds.field_sublevel_smooth M.family hh hh1 M.lower_pos
    (region_open hh hh1) (fun _ hx ↦ hx) M.smooth M.support hq

/-- The angular field of a mean input is smooth on the sublevel below its first
scale. -/
theorem MeanInput.angular_smooth {h degree qbig : ℝ} (M : MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand) :
    ContDiffOn ℝ ∞ M.family.angularField (CutStageEstimates.physicalSublevel h qbig) :=
  LocalMeanPhysicalBounds.angularField_sublevel_smooth M.family hh hh1 M.lower_pos
    (region_open hh hh1) (fun _ hx ↦ hx) M.smooth M.support hq

/-- Jet bound `C q^(hα - loss m)` for the physical field of a mean input. -/
theorem MeanInput.field_bound {h degree qbig : ℝ} (M : MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m M.family.field w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ (h * M.alpha - PhysicalMeanJetBounds.loss degree m) :=
  LocalMeanPhysicalBounds.field_sublevel_bound M.family hh hh1 M.lower_pos M.band_four
    (region_open hh hh1) (fun _ hx ↦ hx) M.smooth M.support M.jets hq m

/-- Jet bound `C q^(hα - loss m)` for the angular field of a mean input. -/
theorem MeanInput.angular_bound {h degree qbig : ℝ} (M : MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m M.family.angularField w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ (h * M.alpha - PhysicalMeanJetBounds.loss degree m) :=
  LocalMeanPhysicalBounds.angularField_sublevel_bound M.family hh hh1 M.lower_pos
    M.band_four (region_open hh hh1) (fun _ hx ↦ hx) M.smooth M.support M.jets hq m

section JetAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {h qbig : ℝ} {f g : SpaceTime → V} {m : ℕ} {r s : ℝ}

/-- A jet bound `C q^r` on the physical sublevel set where `q ≤ 1` implies `C q^s` for `s ≤ r`. -/
theorem weaken_bound (hh : 0 < h) (hh1 : h < 1 / 2) (hsr : s ≤ r)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ s :=
  PhysicalStageBounds.weaken_preterminal_bound hh hh1 (fun _ hw ↦ hw.1) hsr hb

/-- Jet bounds with a common exponent add for smooth fields. -/
theorem add_bounds (hh : 0 < h) (hh1 : h < 1 / 2)
    (hf : ContDiffOn ℝ ∞ f (CutStageEstimates.physicalSublevel h qbig))
    (hg : ContDiffOn ℝ ∞ g (CutStageEstimates.physicalSublevel h qbig))
    (hfb : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r)
    (hgb : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m g w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun z ↦ f z + g z) w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r := by
  obtain ⟨A, hA, hfa⟩ := hfb
  obtain ⟨B, hB, hgb⟩ := hgb
  refine ⟨A + B, add_nonneg hA hB, fun w hw hqw ↦ ?_⟩
  exact (ResidualStability.norm_jet_add_le
    (CutStageEstimates.physicalSublevel_open hh hh1 qbig) hf hg hw m).trans
    ((add_le_add (hfa w hw hqw) (hgb w hw hqw)).trans_eq (by ring))

/-- A jet bound on the physical sublevel set transfers to any field equal to `f` there. -/
theorem bound_congr (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : EqOn f g (CutStageEstimates.physicalSublevel h qbig))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m g w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r := by
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨C, hC, fun w hw hqw ↦ ?_⟩
  rw [← ResidualStability.iteratedFDeriv_eqOn
    (CutStageEstimates.physicalSublevel_open hh hh1 qbig) he m hw]
  exact hb w hw hqw

/-- Jet bounds at every positive stage `k + 1` assemble into `RawStageBounds` on the
preterminal part of the sublevel set, with constant `0` at stage `0`. -/
theorem exists_rawStageBounds_of_positive {F : ℕ → SpaceTime → V} {gain L : ℕ → ℝ}
    (hb : ∀ k m, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (F (k + 1)) w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ (gain (k + 1) - L m)) :
    ∃ C : ℕ → ℕ → ℝ, (∀ j m, 0 ≤ C j m) ∧
      CutStageEstimates.RawStageBounds (PhysicalWaveSum.physicalQ h) F gain L C (fun _ _ ↦ 0)
        (PhysicalWaveSum.preterminal ∩ CutStageEstimates.physicalSublevel h qbig) := by
  classical
  choose C hC hb using hb
  refine ⟨fun j m ↦ if j = 0 then 0 else C (j - 1) m, ?_, ?_⟩
  · intro j m
    dsimp only
    split_ifs
    · exact le_rfl
    · exact hC _ _
  · intro j hj m w hw hqw
    cases j with
    | zero => omega
    | succ k => simpa only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
        Real.rpow_zero, mul_one] using hb k m w hw.2 hqw

end JetAlgebra

/-- The field jet bound restated with a gain `g ≤ hα + δ`, using `q ≤ 1`. -/
theorem MeanInput.field_bound_with_gain {h degree qbig g delta : ℝ} (M : MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand)
    (hg : g ≤ h * M.alpha + delta) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m M.family.field w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ (g - (PhysicalMeanJetBounds.loss degree m + delta)) :=
  weaken_bound hh hh1 (by linarith) (M.field_bound hh hh1 hq m)

/-- The angular jet bound restated with a gain `g ≤ hα + δ`, using `q ≤ 1`. -/
theorem MeanInput.angular_bound_with_gain {h degree qbig g delta : ℝ} (M : MeanInput h degree)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hq : qbig ≤ ChartScales.Q M.firstBand)
    (hg : g ≤ h * M.alpha + delta) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m M.family.angularField w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ (g - (PhysicalMeanJetBounds.loss degree m + delta)) :=
  weaken_bound hh hh1 (by linarith) (M.angular_bound hh hh1 hq m)

/-! ## The finite initialization -/

open InitializedPhysicalBackground (seedPotentialLoss seedDirectLoss initialLoss)

section InitialIncrement

variable {h : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I K : Type*}

/-- Initial potential correction: a wave vector potential plus the temporal and
rank streams. -/
noncomputable def initialIncrement (W : PhysicalStageBounds.WaveData h D I K (Fin 3))
    (MT MR : MeanInput h (CoordinateAlgebra.A h - 1 / 2)) : VelocityField :=
  fun w ↦ W.vector w + MT.family.angularField w + MR.family.angularField w

/-- The initial potential correction is smooth on the sublevel. -/
theorem initialIncrement_smooth (W : PhysicalStageBounds.WaveData h D I K (Fin 3))
    (MT MR : MeanInput h (CoordinateAlgebra.A h - 1 / 2))
    (hh : 0 < h) (hh1 : h < 1 / 2) {qbig : ℝ}
    (hqT : qbig ≤ ChartScales.Q MT.firstBand) (hqR : qbig ≤ ChartScales.Q MR.firstBand) :
    ContDiffOn ℝ ∞ (initialIncrement W MT MR) (CutStageEstimates.physicalSublevel h qbig) :=
  (((W.vector_smooth hh hh1).mono inter_subset_left).add
    (MT.angular_smooth hh hh1 hqT)).add (MR.angular_smooth hh hh1 hqR)

/-- Rate at the endpoint of the initial potential correction, with the seed loss of the
wave and the weaker of the two stream classes. -/
private theorem initialIncrement_rate (W : PhysicalStageBounds.WaveData h D I K (Fin 3))
    (MT MR : MeanInput h (CoordinateAlgebra.A h - 1 / 2))
    (hh : 0 < h) (hh1 : h < 1 / 2) {qbig : ℝ} (hqbig : 0 < qbig)
    (hqT : qbig ≤ ChartScales.Q MT.firstBand) (hqR : qbig ≤ ChartScales.Q MR.firstBand) (m : ℕ) :
    JetRate GlobalBaseError.originPast (PhysicalWaveSum.physicalQ h)
      (initialIncrement W MT MR) m
      (-seedPotentialLoss h W.alpha W.shift (min MT.alpha MR.alpha) m) := by
  have htGain : 0 ≤ h * MT.alpha + -(h * min MT.alpha MR.alpha) := by cas
  have hrGain : 0 ≤ h * MR.alpha + -(h * min MT.alpha MR.alpha) := by cas
  have hp0 := W.vector_bound_with_gain (g := 0) (delta := -(h * W.alpha + W.shift))
    hh hh1 (by linarith) m
  have ht0 := MT.angular_bound_with_gain hh hh1 hqT htGain m
  have hr0 := MR.angular_bound_with_gain hh hh1 hqR hrGain m
  simp only [zero_sub] at hp0 ht0 hr0
  have hp := weaken_bound (qbig := qbig)
    (s := -seedPotentialLoss h W.alpha W.shift (min MT.alpha MR.alpha) m) hh hh1
    (neg_le_neg (le_max_left _ _)) (by
      obtain ⟨C, hC, hb⟩ := hp0
      exact ⟨C, hC, fun w hw hqw ↦ hb w hw.1 hqw⟩)
  have ht := weaken_bound (s := -seedPotentialLoss h W.alpha W.shift (min MT.alpha MR.alpha) m)
    hh hh1 (neg_le_neg (le_max_right _ _)) ht0
  have hr := weaken_bound (s := -seedPotentialLoss h W.alpha W.shift (min MT.alpha MR.alpha) m)
    hh hh1 (neg_le_neg (le_max_right _ _)) hr0
  have sp : ContDiffOn ℝ ∞ W.vector (CutStageEstimates.physicalSublevel h qbig) :=
    (W.vector_smooth hh hh1).mono inter_subset_left
  have st := MT.angular_smooth hh hh1 hqT
  obtain ⟨C, hC, hb⟩ := add_bounds hh hh1 (sp.add st) (MR.angular_smooth hh hh1 hqR)
    (add_bounds hh hh1 sp st hp ht) hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [InitializedPhysicalBackground.endpoint_sublevel hh hh1 hqbig,
    SelectedBaseVelocityBounds.endpoint_q_small hh hh1] with w hw hqw
  exact hb w hw hqw.2

/-- Pressure inserted at initialization on top of the slow base pressure: the wave
pressure plus the mean pressure family. -/
noncomputable def initialPressureIncrement (W : PhysicalStageBounds.WaveData h D I K Unit)
    (M : MeanInput h (2 * CoordinateAlgebra.A h)) : PressureField :=
  fun w ↦ W.pressure w + M.family.field w

/-- The initial pressure increment is smooth on the sublevel. -/
theorem initialPressureIncrement_smooth (W : PhysicalStageBounds.WaveData h D I K Unit)
    (M : MeanInput h (2 * CoordinateAlgebra.A h))
    (hh : 0 < h) (hh1 : h < 1 / 2) {qbig : ℝ} (hq : qbig ≤ ChartScales.Q M.firstBand) :
    ContDiffOn ℝ ∞ (initialPressureIncrement W M) (CutStageEstimates.physicalSublevel h qbig) :=
  ((W.pressure_smooth hh hh1).mono inter_subset_left).add (M.field_smooth hh hh1 hq)

end InitialIncrement

section InitialBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I K : Type*}

/-- The initialized potential: slow base potential plus the initial correction. -/
noncomputable def initialPotential (upper : ℝ) (B : ℕ)
    (WA : PhysicalStageBounds.WaveData F.data.h D I K (Fin 3))
    (MT MR : MeanInput F.data.h (CoordinateAlgebra.A F.data.h - 1 / 2)) : VelocityField :=
  fun w ↦ TailGaugePotential.entranceAlignedPotential H v upper B w + initialIncrement WA MT MR w

/-- The initialized velocity: curl of the initialized potential plus the direct
angular field. -/
noncomputable def initialVelocity (upper : ℝ) (B : ℕ)
    (WA : PhysicalStageBounds.WaveData F.data.h D I K (Fin 3))
    (MT MR : MeanInput F.data.h (CoordinateAlgebra.A F.data.h - 1 / 2))
    (MB : MeanInput F.data.h (CoordinateAlgebra.A F.data.h)) : VelocityField :=
  fun w ↦ SpatialCurl.spatialCurl (initialPotential H v upper B WA MT MR) w +
    MB.family.angularField w

/-- The initialized potential is smooth on the sublevel. -/
theorem initialPotential_smooth (upper : ℝ) (B : ℕ)
    (WA : PhysicalStageBounds.WaveData F.data.h D I K (Fin 3))
    (MT MR : MeanInput F.data.h (CoordinateAlgebra.A F.data.h - 1 / 2))
    {qbig : ℝ} (hqT : qbig ≤ ChartScales.Q MT.firstBand) (hqR : qbig ≤ ChartScales.Q MR.firstBand) :
    ContDiffOn ℝ ∞ (initialPotential H v upper B WA MT MR)
      (CutStageEstimates.physicalSublevel F.data.h qbig) :=
  ((TailGaugePotential.entranceAlignedPotential_smooth H v upper B).mono
    (fun _ hw ↦ ⟨And.left hw, mem_univ _⟩)).add
      (initialIncrement_smooth WA MT MR F.data.h_pos F.data.h_lt_half hqT hqR)

/-- Rate at the endpoint of the initialized velocity with the fixed loss
`initialLoss`, using the weaker of the two stream classes. -/
private theorem initialVelocity_rate (upper : ℝ) (B : ℕ)
    (WA : PhysicalStageBounds.WaveData F.data.h D I K (Fin 3))
    (MT MR : MeanInput F.data.h (CoordinateAlgebra.A F.data.h - 1 / 2))
    (MB : MeanInput F.data.h (CoordinateAlgebra.A F.data.h)) (m : ℕ) :
    JetRate GlobalBaseError.originPast (PhysicalWaveSum.physicalQ F.data.h)
      (initialVelocity H v upper B WA MT MR MB) m
      (-initialLoss F.data.h WA.alpha WA.shift (min MT.alpha MR.alpha) MB.alpha m) := by
  let qbig :=
    min (ChartScales.Q MT.firstBand) (min (ChartScales.Q MR.firstBand) (ChartScales.Q MB.firstBand))
  have hqbig : 0 < qbig :=
    lt_min (ChartScales.Q_pos _) (lt_min (ChartScales.Q_pos _) (ChartScales.Q_pos _))
  have hqT : qbig ≤ ChartScales.Q MT.firstBand := min_le_left _ _
  have hqR : qbig ≤ ChartScales.Q MR.firstBand := (min_le_right _ _).trans (min_le_left _ _)
  have hqB : qbig ≤ ChartScales.Q MB.firstBand := (min_le_right _ _).trans (min_le_right _ _)
  let U := CutStageEstimates.physicalSublevel F.data.h qbig
  have hU : IsOpen U := CutStageEstimates.physicalSublevel_open F.data.h_pos F.data.h_lt_half qbig
  have hlU : ∀ᶠ w in GlobalBaseError.originPast, w ∈ U :=
    InitializedPhysicalBackground.endpoint_sublevel F.data.h_pos F.data.h_lt_half hqbig
  have hq := SelectedBaseVelocityBounds.endpoint_q_small F.data.h_pos F.data.h_lt_half
  have hsBase : ContDiffOn ℝ ∞ (AnnularSlowBase.velocity H v upper B) U :=
    (AnnularSlowBase.velocity_smooth H v upper B).mono (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
  have hsInc : ContDiffOn ℝ ∞ (initialIncrement WA MT MR) U :=
    initialIncrement_smooth WA MT MR F.data.h_pos F.data.h_lt_half hqT hqR
  have hsDirect : ContDiffOn ℝ ∞ MB.family.angularField U :=
    MB.angular_smooth F.data.h_pos F.data.h_lt_half hqB
  have hsCurl := InitializedPhysicalBackground.spatialCurl_smoothOn hU hsInc
  -- On the sublevel the velocity is the slow base velocity plus the curl of the correction
  -- plus the direct angular field.
  have hdec : EqOn (initialVelocity H v upper B WA MT MR MB)
      (fun w ↦ AnnularSlowBase.velocity H v upper B w +
        SpatialCurl.spatialCurl (initialIncrement WA MT MR) w + MB.family.angularField w) U := by
    have hpot : ContDiffOn ℝ ∞ (TailGaugePotential.entranceAlignedPotential H v upper B) U :=
      (TailGaugePotential.entranceAlignedPotential_smooth H v upper B).mono
        (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
    intro w hw
    unfold initialVelocity initialPotential
    rw [InitializedPhysicalBackground.spatialCurl_add_on hU hpot hsInc hw]
    dsimp only
    rw [TailGaugePotential.entranceAlignedPotential_sameCurl H v upper B hw.1]
  have hbase : JetRate GlobalBaseError.originPast (PhysicalWaveSum.physicalQ F.data.h)
      (AnnularSlowBase.velocity H v upper B) m
      (-initialLoss F.data.h WA.alpha WA.shift (min MT.alpha MR.alpha) MB.alpha m) :=
    (SelectedBaseVelocityBounds.velocity_rate H v upper B m).weaken hq
      (neg_le_neg (le_max_left _ _))
  have hinc : JetRate GlobalBaseError.originPast (PhysicalWaveSum.physicalQ F.data.h)
      (SpatialCurl.spatialCurl (initialIncrement WA MT MR)) m
      (-initialLoss F.data.h WA.alpha WA.shift (min MT.alpha MR.alpha) MB.alpha m) := by
    apply ((initialIncrement_rate WA MT MR F.data.h_pos F.data.h_lt_half hqbig hqT hqR
      (m + 1)).spatialCurl hU hlU hsInc).weaken hq
    exact neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))
  have hdirect : JetRate GlobalBaseError.originPast (PhysicalWaveSum.physicalQ F.data.h)
      MB.family.angularField m
      (-initialLoss F.data.h WA.alpha WA.shift (min MT.alpha MR.alpha) MB.alpha m) := by
    obtain ⟨C, hC, hb⟩ := MB.angular_bound_with_gain (g := 0) (delta := -(F.data.h * MB.alpha))
      F.data.h_pos F.data.h_lt_half hqB (by linarith) m
    have hd : JetRate GlobalBaseError.originPast (PhysicalWaveSum.physicalQ F.data.h)
        MB.family.angularField m (-seedDirectLoss F.data.h MB.alpha m) := by
      refine ⟨C, hC, ?_⟩
      filter_upwards [hlU, hq] with w hw hqw
      simpa only [seedDirectLoss, PhysicalStageBounds.directLoss, zero_sub] using hb w hw hqw.2
    exact hd.weaken hq (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _)))
  exact ((hbase.add hinc hU hlU hsBase hsCurl).add hdirect hU hlU
    (hsBase.add hsCurl) hsDirect).congr_on hU hlU
      hdec.symm

/-- The same rate for stage zero of any stage families that agree with the initialized
potential and direct field on an open set around the endpoint. -/
theorem represented_initial_rate (upper : ℝ) (B : ℕ)
    (WA : PhysicalStageBounds.WaveData F.data.h D I K (Fin 3))
    (MT MR : MeanInput F.data.h (CoordinateAlgebra.A F.data.h - 1 / 2))
    (MB : MeanInput F.data.h (CoordinateAlgebra.A F.data.h))
    {A Bdirect : ℕ → VelocityField} {U : Set SpaceTime}
    (hU : IsOpen U) (hlU : ∀ᶠ w in GlobalBaseError.originPast, w ∈ U)
    (hA : EqOn (A 0) (initialPotential H v upper B WA MT MR) U)
    (hB : EqOn (Bdirect 0) MB.family.angularField U) (m : ℕ) :
    JetRate GlobalBaseError.originPast (PhysicalWaveSum.physicalQ F.data.h)
      (MixedDiagonalResidual.uncutVelocity A Bdirect 0) m
      (-initialLoss F.data.h WA.alpha WA.shift (min MT.alpha MR.alpha) MB.alpha m) := by
  apply (initialVelocity_rate H v upper B WA MT MR MB m).congr_on hU hlU
  intro w hw
  have he : A 0 =ᶠ[𝓝 w] initialPotential H v upper B WA MT MR := by
    filter_upwards [hU.mem_nhds hw] with y hy
    exact hA hy
  rw [MixedFiniteBackground.uncutVelocity_zero]
  change SpatialCurl.spatialCurl (initialPotential H v upper B WA MT MR) w +
    MB.family.angularField w = SpatialCurl.spatialCurl (A 0) w + Bdirect 0 w
  rw [SpatialCurl.spatialCurl_eq_of_eventuallyEq he, hB hw]

end InitialBase

/-! ## Mean inputs from the constructed families -/

section ConstructedMeans

open CorrectionInitialization.SelectedPrimary SelectedMeanPhysicalData
open CorrectionStep CorrectionState

/-- The mean input of the initial temporal family, from its moving-field property and
native class. -/
noncomputable def initialTemporalInput (B N0 N : ℕ) (hN : 4 ≤ N) :
    MeanInput h (CoordinateAlgebra.A h - 1 / 2) :=
  MeanInput.ofMoving standardRegion rfl (initialTemporalFamily B N0 N) hN
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (initialTemporal_moving B N0) (initialTemporal_nativeJets B N0 N (by omega))

/-- The mean input of the initial rank family. -/
noncomputable def initialRankInput (B N0 N : ℕ) (hN : 4 ≤ N) :
    MeanInput h (CoordinateAlgebra.A h - 1 / 2) :=
  MeanInput.ofMoving standardRegion rfl (initialRankFamily B N0 N) hN
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (initialRank_moving B N0) (initialRank_nativeJets B N0 N (by omega))

/-- The mean input of the initial direct angular family. -/
noncomputable def initialAngularInput (B N0 N : ℕ) (hN : 4 ≤ N) :
    MeanInput h (CoordinateAlgebra.A h) :=
  MeanInput.ofMoving standardRegion rfl (initialAngularFamily B N0 N) hN
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (initial_mean_moving B N0).angular (initialAngular_nativeJets B N0 N (by omega))

/-- The mean input of the initial mean pressure family. -/
noncomputable def initialPressureInput (B N0 N : ℕ) (hN : 4 ≤ N) :
    MeanInput h (2 * CoordinateAlgebra.A h) :=
  MeanInput.ofMoving standardRegion rfl (initialPressureFamily B N0 N) hN
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (initial_pressure_moving B N0) (initialPressure_nativeJets B N0 N (by omega))

end ConstructedMeans

end NavierStokes.SelectedPhysicalStageBounds
