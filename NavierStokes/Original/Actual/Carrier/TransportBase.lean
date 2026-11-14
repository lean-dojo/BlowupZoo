/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Carrier.Geometry

/-!
# The label carrier in the canonical particular coordinates

The particular copies are built in associated coordinates `(p, Y)`, where `p` is the slow parameter
and `Y` the plane variable, and the label carrier is described in these coordinates. A carrier point
on the slow domain is at band distance at most `2` from the label band, so the band indices are
ordered. On ordered bands the carrier is the source region of the transported slot geometry, and
`canonicalSourceRegion` extends this description to every band by an empty slow core on the
unordered ones (`labelCarrier_iff_canonicalSourceRegion`). Only the geometry enters; no property of
a solved field is used.

## Main definitions

* `labelCarrier`: the carrier of a label on a band.
* `canonicalSourceRegion`: the source region of the transported slot geometry over the slow
  core on ordered bands, and empty on unordered ones.

## Main results

* `labelCarrier_iff_canonicalSourceRegion`: the carrier is the canonical source region.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedCarrierTransportBase

open Set Function Filter
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open CommonCoverSolve
open scoped Topology ContDiff

/-- Slow parameters of the associated coordinates. -/
abbrev Parameter := CorrectionStep.CycleSlow
/-- Labels with a sign slot, in the order used by the particular solver. -/
abbrev Index (B N0 : ℕ) := SelectedPrimary.Label B N0 × Fin 2

variable {B N0 : ℕ}

/-- The slow domain of the standard region. -/
noncomputable def domain : Set Point :=
  PhysicalMeanDomain.slowDomain standardRegion.carrier

/-- The label carrier of `l` in band `n`. -/
noncomputable def labelCarrier (l : Index B N0) (n : ℕ) : Set Point :=
  SelectedInitialExcluded.labelCarrier (l.2,l.1) n

/-- The physical point with associated coordinates `(p, Y)`. -/
noncomputable def associatedPoint (p : Parameter) (Y : Plane) : Point :=
  CorrectionStep.cycleAssoc.symm (p, Y)

/-- Parameters whose slow part lies in the standard region. -/
noncomputable def parameterDomain : Set Parameter :=
  {p | p.2 ∈ standardRegion.carrier}

/-- Band `n` is ordered for `l` when its common window index is at most the native index
of the label band. -/
noncomputable def Ordered (l : Index B N0) (n : ℕ) : Prop :=
  CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.1)

/-- Parameters whose slow chart lies in the slow core of the label. -/
noncomputable def slowCore (l : Index B N0) (n : ℕ) : Set Parameter :=
  (fun p ↦ nativeSlow l.1 (toAbsolute n (associatedPoint p 0))) ⁻¹'
    SelectedGaussianCoverage.slowMaskCore certificate modulation (choice B N0).prepared l.1

/-- The phase length of the label. -/
noncomputable def referenceLength (l : Index B N0) : ℝ :=
  (phases B N0 l.2).L l.1

/-- The phase length is positive. -/
theorem referenceLength_pos (l : Index B N0) : 0 < referenceLength l :=
  (phases B N0 l.2).L_pos l.1

/-- The clock weight comparing band `n` with the label band. -/
noncomputable def clock (l : Index B N0) (n : ℕ) : ℝ :=
  PhysicalParticularWave.clockWeight h (ChartScales.Q n)
    (ChartScales.Q (BaseChartJets.cellBand l.1))

/-- The clock weight is positive. -/
theorem clock_pos (l : Index B N0) (n : ℕ) : 0 < clock l n :=
  PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos _) _

/-- The signed slot label of `l`. -/
noncomputable def spatialLabel (l : Index B N0) : SlotColoring.Label :=
  PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal l.1) l.2

/-- The slot geometry of the label at gap `0`. -/
noncomputable def referenceGeometry (l : Index B N0) : Geometry :=
  SelectedSignedGeometry.slotGeometry slots vectors_det (spatialLabel l) 0

/-- The gap between the native index of the label band and the common index of band `n`. -/
noncomputable def gap (l : Index B N0) (n : ℕ) : ℕ :=
  ChartScales.nativeIndex h (BaseChartJets.cellBand l.1) - CommonWindow.index h n

/-- The reference geometry refined by the gap and rescaled in time by the clock. -/
noncomputable def geometry (l : Index B N0) (n : ℕ) : Geometry :=
  CopySolveCompatibility.transportGeometry (referenceGeometry l) (gap l n) 0
    (clock l n) (clock_pos l n).ne'

/-- Refining the reference geometry by the gap gives the chart geometry of band `n`. -/
theorem reference_refine (l : Index B N0) (n : ℕ) :
    CopySolveCompatibility.refineGeometry (referenceGeometry l) (gap l n) =
      chartGeometry n l.2 l.1 := by
  simp only [CopySolveCompatibility.refineGeometry, referenceGeometry,
    SelectedSignedGeometry.slotGeometry, CommonCoverClass.bandGeometry, Nat.zero_add,
    chartGeometry, SelectedPrimary.geometry, spatialLabel, gap]
  rfl

/-! ## Coordinates of the transported geometry -/

/-- Undoing the clock rescaling gives the coordinates of the chart geometry. -/
theorem coordinates_clock (l : Index B N0) (n : ℕ) (k : TorusInverse.Frequency) (Y : Plane) :
    CopySolveCompatibility.nativeTimeMap 0 (clock l n) ((geometry l n).coordinates k Y) =
      (chartGeometry n l.2 l.1).coordinates k Y := by
  change CopySolveCompatibility.nativeTimeMap 0 (clock l n)
      ((CopySolveCompatibility.transportGeometry
        (referenceGeometry l)
        (gap l n) 0 (clock l n) _).coordinates k Y) = _
  rw [ScaledTangentTransport.coordinates_transport,
    ← CopySolveCompatibility.coordinates_refine]
  exact congrArg (fun g : Geometry ↦ g.coordinates k Y)
    (reference_refine l n)

/-- The slow core on ordered bands, and the empty set on unordered ones. With it the
source-region description of the carrier holds on every band. -/
noncomputable def activeSlowCore (l : Index B N0) (n : ℕ) : Set Parameter := by
  classical
  exact if Ordered l n then slowCore l n else ∅

/-- The source region over the active slow core. -/
noncomputable def canonicalSourceRegion (l : Index B N0) (n : ℕ) : Set (Parameter × Plane) :=
  SelectedGaussianCoverage.sourceRegion (activeSlowCore l n) (geometry l n)
    slots.radius (referenceLength l) (clock l n)

/-- On the parameter domain, the label carrier is the canonical source region on every band. -/
theorem labelCarrier_iff_canonicalSourceRegion
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0) (n : ℕ)
    {p : Parameter} (hp : p ∈ parameterDomain) (Y : Plane) :
    associatedPoint p Y ∈ labelCarrier l n ↔
      (p,Y) ∈ canonicalSourceRegion l n := by
  classical
  by_cases hn : Ordered l n
  · simp only [canonicalSourceRegion, activeSlowCore, ite_eq_left hn,
      SelectedGaussianCoverage.sourceRegion, mem_inter_iff, mem_preimage,
      HarmonicSourceSupport.nativeUnion, mem_iUnion, PeriodizedWaveBounds.nativeCell,
      Set.mem_ofPred_eq]
    -- On an ordered band the primary coordinates of an associated point are the rescaled
    -- coordinates of the transported geometry.
    have hco (k : TorusInverse.Frequency) :
        (SelectedPrimary.geometry l.2 l.1).coordinates k (toAbsolute n (associatedPoint p Y)).2 =
          CopySolveCompatibility.nativeTimeMap 0 (clock l n) ((geometry l n).coordinates k Y) := by
      rw [coordinates_clock]
      exact chartGeometry_coordinates n l.2 l.1 hn k Y
    change (∃ k : TorusInverse.Frequency,
      (nativeSlow l.1 (toAbsolute n (associatedPoint p Y)),
        (SelectedPrimary.geometry l.2 l.1).coordinates k (toAbsolute n (associatedPoint p Y)).2) ∈
          SelectedGaussianCoverage.slowMaskCore certificate modulation (choice B N0).prepared l.1 ×ˢ
            SelectedGaussianCoverage.sourceCell slots.radius (referenceLength l) 1) ↔ _
    constructor
    · rintro ⟨k, hs, hk⟩
      refine ⟨hs, k, ?_⟩
      apply (SelectedGaussianCoverage.mem_sourceCell_clock (clock_pos l n) _).mpr
      rwa [← hco k]
    · rintro ⟨hs, k, hk⟩
      refine ⟨k, hs, ?_⟩
      rw [hco k]
      exact (SelectedGaussianCoverage.mem_sourceCell_clock (clock_pos l n) _).mp hk
  · -- A carrier point is within band distance `2` of the label band, so the band is ordered.
    have hnot : associatedPoint p Y ∉ labelCarrier l n := by
      intro hc
      have hx : associatedPoint p Y ∈ domain := hp
      obtain ⟨hnm, hmn⟩ : n ≤ BaseChartJets.cellBand l.1 + 2 ∧ BaseChartJets.cellBand l.1 ≤ n + 2 :=
        SelectedCarrierGeometry.labelCarrier_band_distance hN (l.2,l.1) n
          hx.1 (SelectedCarrierGeometry.log_band_of_q n hx.2) hc
      have hm4 : 4 ≤ BaseChartJets.cellBand l.1 := SelectedPrimaryBounds.label_large (l.2,l.1)
      apply hn
      apply CommonWindow.index_le
      apply Finset.mem_insert_of_mem
      exact Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), hmn⟩
    simp only [hnot, canonicalSourceRegion, SelectedGaussianCoverage.sourceRegion,
      activeSlowCore, ite_eq_right hn, mem_inter_iff, mem_preimage, mem_empty_iff_false, false_and]

/-- The clock-window cutoff times the slot cutoff, in rescaled time. -/
noncomputable def cutoff (l : Index B N0) (n : ℕ) : Plane → ℝ :=
  (fun z ↦ (clockWindow l.1).cutoff z *
    GaussianTailFlat.slotCutoff (referenceLength l) z.2) ∘
      CopySolveCompatibility.nativeTimeMap 0 (clock l n)

/-- The cutoff is the native cutoff at the clock. -/
theorem cutoff_eq_native (l : Index B N0) (n : ℕ) :
    cutoff l n = SelectedGaussianCoverage.nativeCutoff slots.radius (referenceLength l)
      slots.radius_pos (referenceLength_pos l) (clock l n) := by
  funext z
  simp only [cutoff, Function.comp_apply, SelectedGaussianCoverage.nativeCutoff,
    CopySolveCompatibility.nativeTimeMap, zero_add]
  rfl

/-- The torus quotient is injective on the outer cell of the transported geometry. -/
theorem geometry_outer_injective (l : Index B N0) (n : ℕ) :
    InjOn TorusAverages.quotientPoint
      ((fun z ↦ (geometry l n).center + (geometry l n).basis z) ''
        SelectedGaussianCoverage.outerCell slots.radius (referenceLength l) (clock l n)) :=
  SelectedGaussianCoverage.transported_outer_injective
    (referenceGeometry l)
    (gap l n)
    slots.radius_pos (referenceLength_pos l) (clock_pos l n)
    (SelectedGaussianCoverage.slot_outer_injective slots vectors_det outgoing.data.h_pos.le
      (l := spatialLabel l) (SelectedPrimaryBounds.label_large (l.2,l.1)) 0)

end NavierStokes.SelectedCarrierTransportBase
