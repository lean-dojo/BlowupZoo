/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Physical.JetBounds
import NavierStokes.Iteration.Mixed.Diagonal.Schedule
import NavierStokes.Mean.Gauge.Potential.Tail

/-!
# Raw physical stage estimates from native wave and mean data

Each correction stage adds a wave part, given by copy families of a native weighted source. The
physical derivative estimates of its components, as in (9.17) of Lemma 9.8, follow from the native
classes, the support data and the chart identities, with the losses of the stage increments fixed by
`potentialLoss`, `directLoss` and `pressureLoss`.

## Main definitions

* `WaveData`: a native source together with its physical copy representation.
* `WaveData.scalar`, `WaveData.vector`, `WaveData.pressure`: the physical fields of wave data.
* `potentialLoss`, `directLoss`, `pressureLoss`: the losses of the stage increments.

## Main results

* `WaveData.vector_bound`, `WaveData.pressure_bound`: physical jet bounds of the wave fields.
* `WaveData.vector_bound_with_gain`, `WaveData.pressure_bound_with_gain`: the same bounds for
  any smaller gain.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 9.8: the bounds (9.17) for the wave part of a stage.
-/

noncomputable section

namespace NavierStokes.PhysicalStageBounds

open Set Function Filter ProblemStatement
open scoped Topology ContDiff BigOperators

/-- Small physical q automatically restricts time to the interval on which
the existing physical-copy estimates are uniform. -/
theorem abs_time_le_one {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hq : PhysicalWaveSum.physicalQ h w ≤ 1) : |w.1| ≤ 1 := by
  have ha : 0 < 2 * h := by positivity
  have ha1 : 2 * h < 1 := by linarith
  have he := SimilarityCoordinates.coordinateQ_spec ha ha1
    (p := (1 - w.1, w.2 2)) (sub_pos.mpr hw)
  have hn : 0 ≤ (w.2 2) ^ 2 *
      SimilarityCoordinates.coordinateQ (2 * h) (1 - w.1, w.2 2) ^ (2 * h) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg he.1.le _)
  change SimilarityCoordinates.coordinateQ (2 * h) (1 - w.1, w.2 2) ≤ 1 at hq
  have heq : SimilarityCoordinates.coordinateQ (2 * h) (1 - w.1, w.2 2) -
      (w.2 2) ^ 2 * SimilarityCoordinates.coordinateQ (2 * h) (1 - w.1, w.2 2) ^ (2 * h) =
      1 - w.1 := he.2
  change w.1 < 1 at hw
  apply abs_le.mpr
  constructor <;> linarith

section Waves

variable (h : ℝ) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
  (I K J : Type*)

/-- A native source and its physical copy representation. All regularity is confined to the
valid native patches. The number of harmonics and the cover gap may vary between stages. -/
structure WaveData where
  /-- The inner radius of the scaled support annulus. -/
  lowerRadius : ℝ
  /-- The outer radius of the scaled support annulus. -/
  upperRadius : ℝ
  /-- The bound on the native `η` distance from a support point to its carrier center. -/
  nativeWidth : ℝ
  /-- The bound on the slow `(Z, T)` coordinates of support points. -/
  slowBound : ℝ
  /-- The bound on the angular, axial and radial carrier frequencies. -/
  frequencyBound : ℝ
  /-- The weight exponent of the native source class. -/
  alpha : ℝ
  /-- The extra power of `Q` in the common-chart formula for the amplitudes. -/
  shift : ℝ
  /-- The number of harmonics of the copy families. -/
  harmonics : ℕ
  /-- The bound on the cover gaps of the copy families. -/
  gapBound : ℕ
  /-- The inner scaled support radius is positive. -/
  lower_pos : 0 < lowerRadius
  /-- The native carrier width bound is nonnegative. -/
  width_nonneg : 0 ≤ nativeWidth
  /-- The slow-coordinate support bound is nonnegative. -/
  slow_nonneg : 0 ≤ slowBound
  /-- The carrier-frequency bound is at least one. -/
  frequency_one_le : 1 ≤ frequencyBound
  /-- The native strip on which the source is defined. -/
  strip : WeightedClasses.StripData D
  /-- The weights of the native source class. -/
  weight : I → ℕ → D → ℝ
  /-- The native weighted source. -/
  source : I → ℕ → D → ℂ
  /-- The native source satisfies the prescribed weighted local source bounds. -/
  source_bounds : LocalPhysicalCopyBounds.LocalSourceBounds strip h alpha weight source
  /-- The physical copy family of each component. -/
  copies : J → PhysicalCopyBounds.CopyFamily harmonics K
  /-- The support cells of each copy family. -/
  cells : ∀ i, PhysicalCopyBounds.SupportCells (copies i)
  /-- The common charts expressing each amplitude through the native source. -/
  chart : ∀ i, LocalPhysicalCopyBounds.CommonChart (copies i) (cells i)
    lowerRadius upperRadius h nativeWidth shift source
  /-- Each common-chart map sends its copy domain into the native strip domain. -/
  chart_maps : ∀ i k L, MapsTo ((chart i).map k L) ((chart i).domain k L) strip.domain
  /-- The carrier bounds of each copy family. -/
  carrier : ∀ i, PhysicalCopyBounds.CarrierBounds (copies i) (cells i)
    lowerRadius upperRadius h nativeWidth
  /-- Every copy family satisfies the radial, slow-coordinate and cover-gap support bounds. -/
  support : ∀ i, LocalPhysicalCopyBounds.SupportData (copies i)
    lowerRadius upperRadius h nativeWidth slowBound gapBound
  /-- Every copy family satisfies the native smoothness assumptions. -/
  smooth : ∀ i, LocalPhysicalCopyBounds.SmoothData (copies i) lowerRadius h nativeWidth
  /-- The angular, axial and radial carrier frequencies obey the common absolute bound. -/
  frequencies : ∀ i k L, |((copies i).carrier k L).angular| ≤ frequencyBound ∧
    |((copies i).carrier k L).axial| ≤ frequencyBound ∧
    |((copies i).carrier k L).radial| ≤ frequencyBound

variable {h D I K J}

/-- The physical copy sum of component `i`. -/
noncomputable def WaveData.scalar (W : WaveData h D I K J) (i : J) : SpaceTime → ℂ :=
  (W.copies i).sum W.lowerRadius h W.nativeWidth

/-- Each physical copy sum is smooth before the terminal time. -/
private theorem WaveData.scalar_smooth (W : WaveData h D I K J)
    (hh : 0 < h) (hh1 : h < 1 / 2) (i : J) :
    ContDiffOn ℝ ∞ (W.scalar i) PhysicalWaveSum.preterminal :=
  (W.support i).sum_smooth (W.smooth i) (W.cells i) W.lower_pos hh hh1

/-- Physical jets of a copy sum. The exponent and loss come from the native weighted source
and the chart map, not from a physical-bound hypothesis. -/
private theorem WaveData.scalar_bound (W : WaveData h D I K J)
    (hh : 0 < h) (hh1 : h < 1 / 2) (i : J) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ PhysicalWaveSum.preterminal,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m (W.scalar i) w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^
          (h * W.alpha - PhysicalClassBounds.physicalLoss h W.shift m) := by
  obtain ⟨C, hC, hb⟩ := LocalPhysicalCopyBounds.physical_sum_jet_bound_of_weighted
    W.source_bounds (W.chart i) (W.chart_maps i) (W.carrier i) (W.support i) (W.smooth i)
    hh hh1 W.lower_pos W.slow_nonneg W.width_nonneg W.frequency_one_le (W.frequencies i) m
  exact ⟨C, hC, fun w hw hq ↦ hb w hw (abs_time_le_one hh hh1 hw hq)⟩

/-- The physical vector copy sum of a three-component source. -/
noncomputable def WaveData.vector (W : WaveData h D I K (Fin 3)) : VelocityField :=
  PhysicalCopyBounds.vectorSum W.copies W.lowerRadius h W.nativeWidth

/-- The physical vector copy sum is smooth before the terminal time. -/
theorem WaveData.vector_smooth (W : WaveData h D I K (Fin 3))
    (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ W.vector PhysicalWaveSum.preterminal :=
  LocalPhysicalCopyBounds.vectorSum_smooth W.support W.smooth W.cells W.lower_pos hh hh1

/-- Physical jets of the vector copy sum, with gain `h α` and the physical loss. -/
theorem WaveData.vector_bound (W : WaveData h D I K (Fin 3))
    (hh : 0 < h) (hh1 : h < 1 / 2) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ PhysicalWaveSum.preterminal,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m W.vector w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^
          (h * W.alpha - PhysicalClassBounds.physicalLoss h W.shift m) := by
  obtain ⟨C, hC, hb⟩ := LocalPhysicalCopyBounds.physical_vector_sum_jet_bound_of_weighted
    W.source_bounds W.cells W.chart W.chart_maps W.carrier W.support W.smooth
    hh hh1 W.lower_pos W.slow_nonneg W.width_nonneg W.frequency_one_le W.frequencies m
  exact ⟨C, hC, fun w hw hq ↦ hb w hw (abs_time_le_one hh hh1 hw hq)⟩

/-- The real part of the scalar copy sum, as a pressure. -/
noncomputable def WaveData.pressure (W : WaveData h D I K Unit) : PressureField :=
  fun w ↦ (W.scalar () w).re

/-- The pressure copy sum is smooth before the terminal time. -/
theorem WaveData.pressure_smooth (W : WaveData h D I K Unit)
    (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ W.pressure PhysicalWaveSum.preterminal :=
  Complex.reCLM.contDiff.comp_contDiffOn (W.scalar_smooth hh hh1 ())

/-- Physical jets of the pressure copy sum, with gain `h α` and the physical loss. -/
theorem WaveData.pressure_bound (W : WaveData h D I K Unit)
    (hh : 0 < h) (hh1 : h < 1 / 2) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ PhysicalWaveSum.preterminal,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m W.pressure w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^
          (h * W.alpha - PhysicalClassBounds.physicalLoss h W.shift m) := by
  obtain ⟨C, hC, hb⟩ := W.scalar_bound hh hh1 () m
  refine ⟨‖Complex.reCLM‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro w hw hq
  have hs := ((W.scalar_smooth hh hh1 ()).contDiffAt
    (PhysicalWaveSum.preterminal_open.mem_nhds hw)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hc := Complex.reCLM.norm_iteratedFDeriv_comp_left hs le_rfl
  exact hc.trans ((mul_le_mul_of_nonneg_left (hb w hw hq) (norm_nonneg _)).trans_eq (by ring))

end Waves

section GainComparison

variable {h g delta : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {I K : Type*}

/-- On a set `S` of points before the blowup time, a jet bound `C q^r` where `q ≤ 1` implies
`C q^s` for `s ≤ r`. -/
theorem weaken_preterminal_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} {S : Set SpaceTime} {m : ℕ} {r s : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hS : S ⊆ PhysicalWaveSum.preterminal) (hsr : s ≤ r)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ S, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ S, PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ s := by
  obtain ⟨C, hC, hb⟩ := hb
  exact ⟨C, hC, fun w hw hq ↦ (hb w hw hq).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (PhysicalWaveSum.physicalQ_pos hh hh1 (hS hw)) hq hsr)
    hC)⟩

/-- The vector copy bound restated for a gain `g` not exceeding the native gain plus shift
and offset. -/
theorem WaveData.vector_bound_with_gain (W : WaveData h D I K (Fin 3))
    (hh : 0 < h) (hh1 : h < 1 / 2) (hg : g ≤ h * W.alpha + W.shift + delta) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ PhysicalWaveSum.preterminal,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m W.vector w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^
        (g - (PhysicalGraphBounds.waveLoss h m + delta)) :=
  weaken_preterminal_bound hh hh1 Subset.rfl
    (by unfold PhysicalClassBounds.physicalLoss; linarith) (W.vector_bound hh hh1 m)

/-- The pressure copy bound restated for a gain `g` not exceeding the native gain plus shift
and offset. -/
theorem WaveData.pressure_bound_with_gain (W : WaveData h D I K Unit)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hg : g ≤ h * W.alpha + W.shift + delta) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ PhysicalWaveSum.preterminal,
      PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m W.pressure w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^
        (g - (PhysicalGraphBounds.waveLoss h m + delta)) :=
  weaken_preterminal_bound hh hh1 Subset.rfl
    (by unfold PhysicalClassBounds.physicalLoss; linarith) (W.pressure_bound hh hh1 m)

end GainComparison

section Assembly

/-- The loss of the potential increment. It depends only on fixed physical parameters and
the jet order; the offsets are fixed once for the whole stage sequence. -/
noncomputable def potentialLoss (h waveOffset meanOffset : ℝ) (m : ℕ) : ℝ :=
  max (PhysicalGraphBounds.waveLoss h m + waveOffset)
    (PhysicalMeanJetBounds.loss (CoordinateAlgebra.A h - 1 / 2) m + meanOffset)

/-- The loss of the direct angular mean velocity. -/
noncomputable def directLoss (h meanOffset : ℝ) (m : ℕ) : ℝ :=
  PhysicalMeanJetBounds.loss (CoordinateAlgebra.A h) m + meanOffset

/-- The loss of the pressure increment. -/
noncomputable def pressureLoss (h waveOffset meanOffset : ℝ) (m : ℕ) : ℝ :=
  max (PhysicalGraphBounds.waveLoss h m + waveOffset)
    (PhysicalMeanJetBounds.loss (2 * CoordinateAlgebra.A h) m + meanOffset)

end Assembly

end NavierStokes.PhysicalStageBounds
