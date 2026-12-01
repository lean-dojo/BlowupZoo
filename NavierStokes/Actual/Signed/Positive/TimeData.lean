/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Native.Extension.PositiveTimeCopyFamily
import NavierStokes.Actual.Signed.Positive.TimeLocalization
import NavierStokes.Actual.Signed.Native.Profiles

/-!
# Signed physical data from positive native time

The native signed sources are used only at positive native time. Their totalized formula need
not vanish in the past of that domain. The physical copy amplitudes are therefore extended by
zero outside positive native time, while the original masks, sources, and carrier profiles are
kept on their domains. The potential copies are the curl potentials of (7.38) and the pressure
copies carry the pressure (7.13) of the paper. The resulting wave data feed the physical
derivative estimates of Lemma 9.8, and the last two theorems transfer those estimates back to
the original preterminal sums.

## Main definitions

* `PrimitiveLocalization`: localization of the native source at positive native time.
* `potentialCopies`, `pressureCopies`: the copy families gated to positive native time.

## Main results

* `potential_support`, `pressure_support`: support data of the gated copies.
* `potentialSmooth`, `pressureSmooth`: smoothness data of the gated copies.
* `singletonLocalization`: every singleton supplies the positive-time data.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.TorusInverse (Frequency)
open NavierStokes.CartesianCopySource (Native)

noncomputable section

namespace NavierStokes.PositiveTimeSignedData

open Set Function Filter ProblemStatement HarmonicCalculus WeightedClasses
open SelectedSignedPhysicalData
open scoped Topology ContDiff BigOperators

attribute [local instance] Classical.propDecidable

/-- The original mask and target localize the native source only where
native time is positive.  The time hypothesis is explicit in both fields. -/
structure PrimitiveLocalization {h : ℝ}
    {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (f : SignedFamily U)
    (a b : ℝ) (s : StripData Native) : Prop where
  /-- Every relevant source point has `1/2 ≤ q ≤ 2` and normalized radius between `a` and `b`. -/
  normalized : ∀ (L : NativeLabel f.active) (y : Native), y ∈ nativePast → 0 ≤ y.1 →
    (f.primary L).mask L.val.1 (nativeCylinder y) ≠ 0 →
    (f.primary L).target L.val.1 (nativeCylinder y) ≠ 0 →
    1 / 2 ≤ SimilarityCoordinates.coordinateQ (2 * h) y.2.1 ∧
      SimilarityCoordinates.coordinateQ (2 * h) y.2.1 ≤ 2 ∧
      a ≤ y.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) ∧
      y.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) ≤ b
  /-- Every relevant point with nonzero mask and target belongs to the source strip domain. -/
  domain : ∀ (L : NativeLabel f.active) (y : Native), y ∈ nativePast → 0 ≤ y.1 →
    (f.primary L).mask L.val.1 (nativeCylinder y) ≠ 0 →
    (f.primary L).target L.val.1 (nativeCylinder y) ≠ 0 → y ∈ s.domain
  /-- The native mask pulled back along the physical graph is the selected physical slot mask. -/
  mask_pullback : ∀ (L : NativeLabel f.active) (w : SpaceTime),
    w ∈ PhysicalWaveSum.preterminal →
    (f.primary L).mask L.val.1
        (cylinderZero (PhysicalGraphBounds.physicalLift h L.val.1 w)) =
      PhysicalWaveSum.physicalMask (CoordinateAlgebra.D h) L.val
        (PhysicalWaveSum.physicalParams h w)

section Localization

variable {h a b : ℝ} {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
  {f : SignedFamily U} {s : StripData Native}
  (hloc : PrimitiveLocalization (h := h) f a b s)

include hloc

/-- Positive-time primitive localization supplies the Cartesian
annulus and slow-coordinate bound. -/
private theorem primitive_annulus (hh0 : 0 < h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hb : 0 < b) (L : NativeLabel f.active) (x : LiftPoint)
    (hx : 0 < x.1.1)
    (hm : (f.primary L).mask L.val.1 (cylinderZero x) ≠ 0)
    (hT : (f.primary L).target L.val.1 (cylinderZero x) ≠ 0) :
    PhysicalGraphBounds.liftXY x ∈ PhysicalGraphBounds.annulus (a / 4) (2 * b) ∧
      ‖PhysicalGraphBounds.liftZT x‖ ≤ 2 := by
  let y := PhysicalClassBounds.cylindricalMap x
  have hy := hloc.normalized L y hx (Real.sqrt_nonneg _) hm hT
  have hq : 0 < SimilarityCoordinates.coordinateQ (2 * h) y.2.1 := by linarith [hy.1]
  have hs := Real.sqrt_pos.mpr hq
  have hslow := normalized_slow_norm hh0 hh1 hx hy.1 hy.2.1
  have hlo : 1 / 2 ≤ Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) :=
    (Real.le_sqrt (by norm_num) hq.le).mpr (by nlinarith [hy.1])
  have hhi : Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [hy.2.1])
  have hradlo := (le_div_iff₀ hs).mp hy.2.2.1
  have hradhi := (div_le_iff₀ hs).mp hy.2.2.2
  have hR : y.1 = PolarCharts.radius (PhysicalGraphBounds.liftXY x) := rfl
  rw [hR] at hradlo hradhi
  have hnorm : ‖PhysicalGraphBounds.liftXY x‖ ≤ 2 * b := by
    exact (PolarCharts.norm_le_radius _).trans (hradhi.trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hhi hb.le))
  have hnormlo : a / 4 ≤ ‖PhysicalGraphBounds.liftXY x‖ := by
    have hradius := PolarCharts.radius_le_two_norm (PhysicalGraphBounds.liftXY x)
    have hmul := mul_le_mul_of_nonneg_left hlo ha.le
    linarith
  constructor
  · exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm, hnormlo⟩
  · change max ‖x.1.2.2.2‖ ‖x.1.1‖ ≤ 2
    change max ‖x.1.1‖ ‖x.1.2.2.2‖ ≤ 2 at hslow
    simpa only [max_comm] using hslow

/-- A lifted point at positive native time where the mask and target are nonzero
maps into the strip domain under the cylindrical map. -/
private theorem primitive_domain (L : NativeLabel f.active) (x : LiftPoint)
    (hx : 0 < x.1.1)
    (hm : (f.primary L).mask L.val.1 (cylinderZero x) ≠ 0)
    (hT : (f.primary L).target L.val.1 (cylinderZero x) ≠ 0) :
    PhysicalClassBounds.cylindricalMap x ∈ s.domain :=
  hloc.domain L _ hx (Real.sqrt_nonneg _) hm hT

end Localization

section Copies

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h
    SelectedSignedGeometry.radialVector SelectedSignedGeometry.temporalVector)
  (hh : 0 ≤ h) {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (f : SignedFamily U)

/-- Only the positive-time representative changes; the native potential
source and every carrier are the original ones. -/
noncomputable def potentialCopies (i : Fin 3) : PhysicalCopyBounds.CopyFamily 1 Frequency :=
  PositiveTimeCopyFamily.gate (SelectedSignedPhysicalData.potentialFamily sys hh f i)

/-- The pressure copy family, gated to positive native time.  As for the
potential, only the positive-time representative changes. -/
noncomputable def pressureCopies : PhysicalCopyBounds.CopyFamily 1 Frequency :=
  PositiveTimeCopyFamily.gate (SelectedSignedPhysicalData.pressureFamily sys hh f)

variable {a b : ℝ} {s : StripData Native}
  (hloc : PrimitiveLocalization (h := h) f a b s)
  (G : ReferenceGeometry sys f) (hh0 : 0 < h) (hh1 : h < 1 / 2)
  (ha : 0 < a) (hb : 0 < b)

include hloc G hh0 hh1 ha hb

/-- Support data for a gated copy family with zero gap and the extended
carriers, whose nonzero amplitudes see the mask, the target and the slot core. -/
private theorem gate_support (F : PhysicalCopyBounds.CopyFamily 1 Frequency)
    (hgap : F.gap = fun _ ↦ 0) (hcar : F.carrier = fun k L ↦ extendedCarrier (h := h) f L k)
    (hin : ∀ k I x, F.amplitude k I x ≠ 0 → ∃ hL : I.1 ∈ f.active, I.2.val = 1 ∧
      (f.primary ⟨I.1.val, I.1.property, hL⟩).mask I.1.val.1 (cylinderZero x) ≠ 0 ∧
      (f.primary ⟨I.1.val, I.1.property, hL⟩).target I.1.val.1 (cylinderZero x) ≠ 0)
    (hmem : ∀ k I x, F.amplitude k I x ≠ 0 → (geometry sys I.1.val 0).coordinates k x.2 ∈
      (SelectedSignedGeometry.clockWindow sys I.1.val.1).core) :
    LocalPhysicalCopyBounds.SupportData (PositiveTimeCopyFamily.gate F)
      (a / 4) (2 * b) h sys.radius 2 0 := by
  obtain ⟨gap, carrier, amplitude⟩ := F
  subst hgap hcar
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ Nat.zero_le _, fun k L ↦ ?_, fun k I w hw ↦ ?_,
    fun k I w hw hne ↦ ?_⟩
  · by_cases hL : L ∈ f.active
    · refine ⟨(G.angular ⟨L.val, L.property, hL⟩).mode, ?_⟩
      simpa only [PositiveTimeCopyFamily.gate, extendedCarrier, dite_eq_left hL] using
        angular_integer sys f G ⟨L.val, L.property, hL⟩ k
    · exact ⟨0, by simp [PositiveTimeCopyFamily.gate, extendedCarrier, hL,
        SelectedSignedPhysicalData.carrier]⟩
  · obtain ⟨hpast, hraw⟩ := (PositiveTimeCopyFamily.gate_amplitude_ne_zero_iff _ k I _).mp hw
    change 0 < (PhysicalWaveSum.commonLift h I.1.val.1 0 w).1.1 at hpast
    change amplitude k I (PhysicalWaveSum.commonLift h I.1.val.1 0 w) ≠ 0 at hraw
    rw [commonLift_zero] at hpast hraw
    obtain ⟨hL, _, hm, ht⟩ := hin k I _ hraw
    have hn := primitive_annulus hloc hh0 hh1 ha hb ⟨I.1.val, I.1.property, hL⟩ _ hpast hm ht
    refine ⟨by simpa only [PhysicalGraphBounds.liftXY_physicalLift] using hn.1, hn.2, ?_⟩
    change |PhysicalGraphBounds.etaCoordinate
      (PhysicalGraphBounds.nativeGraph h I.1.val.1 w -
        (extendedCarrier (h := h) f I.1 k).center)| ≤ sys.radius
    rw [extendedCarrier_center]
    exact width_on_core sys I.1.val 0 k (PhysicalGraphBounds.physicalLift h I.1.val.1 w).2
      (hmem k I _ hraw)
  · have hraw := ((PositiveTimeCopyFamily.gate_amplitude_ne_zero_iff _ k I _).mp hne).2
    change amplitude k I (PhysicalWaveSum.commonLift h I.1.val.1 0 w) ≠ 0 at hraw
    rw [commonLift_zero] at hraw
    obtain ⟨hL, _, hm, _⟩ := hin k I _ hraw
    rw [← hloc.mask_pullback ⟨I.1.val, I.1.property, hL⟩ w hw]
    exact hm

/-- Support data for the gated potential copies on radii between `a / 4` and
`2 * b`. -/
theorem potential_support (i : Fin 3) :
    LocalPhysicalCopyBounds.SupportData (potentialCopies sys hh f i)
      (a / 4) (2 * b) h sys.radius 2 0 :=
  gate_support sys f hloc G hh0 hh1 ha hb _ rfl rfl (potential_amplitude_inputs sys hh f i)
    (potential_amplitude_mem sys hh f i)

/-- Support data for the gated pressure copies on radii between `a / 4` and
`2 * b`. -/
theorem pressure_support :
    LocalPhysicalCopyBounds.SupportData (pressureCopies sys hh f)
      (a / 4) (2 * b) h sys.radius 2 0 :=
  gate_support sys f hloc G hh0 hh1 ha hb _ rfl rfl (pressure_amplitude_inputs sys hh f)
    (pressure_amplitude_mem sys hh f)

omit hloc G hh0 hh1 hb in
/-- Smoothness data for a gated copy family with zero gap and the extended
carriers, near every supported lift and every carrier chart. -/
private theorem gate_smooth (hp : NativeProfiles (h := h) f)
    (F : PhysicalCopyBounds.CopyFamily 1 Frequency) (C : PhysicalCopyBounds.SupportCells F)
    (hC : ∀ L n k, (C.cells L).carrier n k ⊆ closure (primitiveCore f L))
    (hgap : F.gap = fun _ ↦ 0) (hcar : F.carrier = fun k L ↦ extendedCarrier (h := h) f L k)
    (hr : LocalPhysicalCopyBounds.SupportData (PositiveTimeCopyFamily.gate F)
      (a / 4) (2 * b) h sys.radius 2 0)
    (hs : ∀ k I, ContDiffOn ℝ ∞ (F.amplitude k I) (liftedNativePast a b)) :
    LocalPhysicalCopyBounds.SmoothData (PositiveTimeCopyFamily.gate F) (a / 4) h sys.radius := by
  obtain ⟨gap, carrier, amplitude⟩ := F
  subst hgap hcar
  constructor
  · intro k I w hw ht
    exact LocalPhysicalCopyBounds.SmoothNear.of_open (isOpen_liftedNativePast a b)
      ((hs k I).congr fun x hx ↦ PositiveTimeCopyFamily.gate_amplitude_eq _ _ _ hx.2)
      (commonLift_mem_liftedNativePast ha _ hw (hr.tsupport_geometry I k ht).1)
  · intro k I w hw ht j hj
    have hc := (PositiveTimeCopyFamily.gateCells C).term_tsupport_mem
      (div_pos ha (by norm_num)) I k (hr.tsupport_geometry I k ht).1 ht
    have hp' := hp.covers I.1 w hw (term_tsupport_labelRegion hr I k hw ht)
      (by simpa only [PositiveTimeCopyFamily.gate, commonLift_zero] using hC I.1 _ k hc)
    change LocalPhysicalCopyBounds.SmoothNear (extendedCarrier (h := h) f I.1 k).F
        (LocalPhysicalCopyBounds.slotSlow
            ((extendedCarrier (h := h) f I.1 k).withChart j) _ _ _ _ _) ∧
      LocalPhysicalCopyBounds.SmoothNear (extendedCarrier (h := h) f I.1 k).G
        (LocalPhysicalCopyBounds.slotSlow
            ((extendedCarrier (h := h) f I.1 k).withChart j) _ _ _ _ _)
    rw [slotSlow_eq_nativeSlow (div_pos ha (by norm_num)) _ _ _ _ _ _ hj]
    exact ⟨LocalPhysicalCopyBounds.SmoothNear.of_open (hp.region_open I.1)
      (hp.jets.smooth (k, I.1)).fst hp',
      LocalPhysicalCopyBounds.SmoothNear.of_open (hp.region_open I.1)
      (hp.jets.smooth (k, I.1)).snd hp'⟩

/-- Smoothness data for the gated potential copies near every supported lift and
every carrier chart. -/
theorem potentialSmooth (hp : NativeProfiles (h := h) f) (hn : NativeRegular sys hh f)
    (i : Fin 3) :
    LocalPhysicalCopyBounds.SmoothData (potentialCopies sys hh f i) (a / 4) h sys.radius :=
  gate_smooth sys f ha hp _ (localizedPotentialCells sys hh f i)
    (fun _ _ _ ↦ inter_subset_right) rfl rfl
    (potential_support sys hh f hloc G hh0 hh1 ha hb i)
    (SelectedSignedPhysicalData.potential_amplitude_smooth sys hh f ha hn i)

/-- Smoothness data for the gated pressure copies near every supported lift and
every carrier chart. -/
theorem pressureSmooth (hp : NativeProfiles (h := h) f) (hn : NativeRegular sys hh f) :
    LocalPhysicalCopyBounds.SmoothData (pressureCopies sys hh f) (a / 4) h sys.radius :=
  gate_smooth sys f ha hp _ (localizedPressureCells sys hh f)
    (fun _ _ _ ↦ inter_subset_right) rfl rfl
    (pressure_support sys hh f hloc G hh0 hh1 ha hb)
    (SelectedSignedPhysicalData.pressure_amplitude_smooth sys hh f ha hn)

end Copies

/-! ## Source charts confined to positive time -/

/-- The chart equality is asserted only on its open domain.  The
source remains the original source, including its unchanged totalization. -/
noncomputable def identitySourceChart {N : ℕ} {K I : Type}
    (f : PhysicalCopyBounds.CopyFamily N K) (cells : PhysicalCopyBounds.SupportCells f)
    {a b h r Z σ : ℝ} {gap : ℕ} (ha : 0 < a)
    (hs : LocalPhysicalCopyBounds.SupportData (PositiveTimeCopyFamily.gate f)
      a b h r Z gap)
    (s : StripData LiftPoint) (source : I → ℕ → LiftPoint → ℂ)
    (idx : K → PhysicalWaveSum.WaveIndex N → I)
    (he : ∀ k J x, f.amplitude k J x =
      ChartScales.Q J.1.val.1 ^ σ • source (idx k J) J.1.val.1 x)
    (hd : ∀ k J x, x ∈ PositiveTimeCopyFamily.liftPast →
      f.amplitude k J x ≠ 0 → x ∈ s.domain) :
    LocalPhysicalCopyBounds.CommonChart (PositiveTimeCopyFamily.gate f)
      (PositiveTimeCopyFamily.gateCells cells) a b h r σ source where
  sourceIndex := idx
  map _ _ := id
  domain _ _ := s.domain ∩ PositiveTimeCopyFamily.liftPast
  open_domain _ _ := s.isOpen_domain.inter PositiveTimeCopyFamily.liftPast_open
  smooth _ _ := contDiffOn_id
  positive_jets m := by
    refine ⟨1, le_rfl, 0, ?_⟩
    intro k J x hx j hj hjm
    simp only [pow_zero, mul_one]
    exact (ParametricKernelBounds.norm_iteratedFDeriv_linear_le
      (ContinuousLinearMap.id ℝ LiftPoint) _ hj x).trans (by simp)
  amplitude_eq k J x hx :=
    (PositiveTimeCopyFamily.gate_amplitude_eq f k J hx.2).trans (he k J x)
  contains k J z _ _ _ _ hz := by
    have hrad := (hs.tsupport_geometry J k hz).1
    have hm := (PhysicalWaveSum.commonLift_smoothAt h J.1.val.1 (f.gap J.1)
      (PhysicalGraphBounds.scaledRadial_ne_zero
        (PhysicalGraphBounds.annulus_axisFree ha hrad))).continuousAt
    apply hm.continuousWithinAt.mem_closure hz
    intro y hy
    have hraw := (PositiveTimeCopyFamily.gate_amplitude_ne_zero_iff f k J _).mp
      (PhysicalWaveSum.globalWave_ne_zero_amp hy)
    exact ⟨hd k J _ hraw.1 hraw.2, hraw.1⟩

section WaveData

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h
    SelectedSignedGeometry.radialVector SelectedSignedGeometry.temporalVector)
  (hh : 0 ≤ h) {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (f : SignedFamily U)
  {a b : ℝ} {s : StripData Native}
  (hloc : PrimitiveLocalization (h := h) f a b s)
  (G : ReferenceGeometry sys f) (hh0 : 0 < h) (hh1 : h < 1 / 2)
  (ha : 0 < a) (hb : 0 < b)

include hloc hh0 hh1 ha hb

/-- At positive native time, a lifted point where the mask and target are
nonzero lies in the pulled-back source strip. -/
private theorem primitive_source_domain (L : NativeLabel f.active) (x : LiftPoint)
    (hx : x ∈ PositiveTimeCopyFamily.liftPast)
    (hm : (f.primary L).mask L.val.1 (cylinderZero x) ≠ 0)
    (ht : (f.primary L).target L.val.1 (cylinderZero x) ≠ 0) :
    x ∈ (CartesianCopySource.pullStrip s (a / 4) (2 * b)
      (div_pos ha (by norm_num))).domain := by
  have hg := primitive_annulus hloc hh0 hh1 ha hb L x hx hm ht
  refine ⟨?_, primitive_domain hloc L x hx hm ht⟩
  have hu : ‖PhysicalGraphBounds.liftXY x‖ ≤ 2 * b := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hg.1.1
  have hl : a / 4 ≤ ‖PhysicalGraphBounds.liftXY x‖ := hg.1.2
  exact ⟨by change a / 4 / 2 < _; linarith, by change _ < 2 * b + 1; linarith⟩

/-- At positive native time, a nonzero original potential amplitude forces the
lifted point into the pulled-back source strip. -/
theorem potential_source_domain (i : Fin 3) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) (x : LiftPoint)
    (hx : x ∈ PositiveTimeCopyFamily.liftPast)
    (hne : (SelectedSignedPhysicalData.potentialFamily sys hh f i).amplitude k I x ≠ 0) :
    x ∈ (CartesianCopySource.pullStrip s (a / 4) (2 * b)
      (div_pos ha (by norm_num))).domain :=
  let ⟨_, _, hm, ht⟩ := potential_amplitude_inputs sys hh f i k I x hne
  primitive_source_domain f hloc hh0 hh1 ha hb _ x hx hm ht

/-- At positive native time, a nonzero original pressure amplitude forces the
lifted point into the pulled-back source strip. -/
theorem pressure_source_domain (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1)
    (x : LiftPoint) (hx : x ∈ PositiveTimeCopyFamily.liftPast)
    (hne : (SelectedSignedPhysicalData.pressureFamily sys hh f).amplitude k I x ≠ 0) :
    x ∈ (CartesianCopySource.pullStrip s (a / 4) (2 * b)
      (div_pos ha (by norm_num))).domain :=
  let ⟨_, _, hm, ht⟩ := pressure_amplitude_inputs sys hh f k I x hne
  primitive_source_domain f hloc hh0 hh1 ha hb _ x hx hm ht

end WaveData

/-! ## The dependent signed family -/

section Localized

open CorrectionInitialization

variable {B N0 : ℕ}
  (s : ∀ l : SelectedSignedPhysicalBinding.Label B N0,
    (SelectedSignedPhysicalBinding.nativeViews l).StateData)

/-- Every singleton supplies the positive-time primitive data.
Neither its current request nor any output support property is assumed. -/
theorem singletonLocalization
    (L : NativeLabel (SelectedSignedExterior.family s).active) :
    PrimitiveLocalization (h := SelectedPrimary.h)
      ((SelectedSignedExterior.family s).singleton L)
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      SelectedPrimaryBounds.strip := by
  have hK := (SelectedSignedExterior.family s).singleton_label_val L
  refine ⟨fun K y hy _ hm ht ↦ ?_, fun K y hy _ hm ht ↦ ?_, fun K x hx ↦ ?_⟩
  rotate_right
  · change (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).mask
      K.val.1 (cylinderZero (PhysicalGraphBounds.physicalLift SelectedPrimary.h K.val.1 x)) = _
    rw [hK K]
    have he := PositiveTimeSignedLocalization.mask_pullback
      (SelectedSignedExterior.signedLabel L) x hx
    rw [SelectedSignedExterior.signedLabel_reference L] at he
    have hl : SelectedSignedPhysicalBinding.spatialLabel (SelectedSignedExterior.signedLabel L) =
        L.val :=
      congrArg Subtype.val (SelectedSignedExterior.bandLabel_signedLabel L)
    simpa only [hl] using he
  all_goals
    change (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).mask
      K.val.1 (nativeCylinder y) ≠ 0 at hm
    change (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).target
      K.val.1 (nativeCylinder y) ≠ 0 at ht
    rw [hK K, ← SelectedSignedExterior.signedLabel_reference L] at hm ht
  exacts [PositiveTimeSignedLocalization.normalized_bounds _ y hy hm ht,
    PositiveTimeSignedLocalization.native_mem_strip _ y hy hm ht]

end Localized

end NavierStokes.PositiveTimeSignedData
