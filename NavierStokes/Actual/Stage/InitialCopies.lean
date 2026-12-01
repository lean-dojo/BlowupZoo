/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Carrier.Geometry
import NavierStokes.Actual.Signed.Physical.Data
import NavierStokes.Actual.Initial.NativeRegularity

/-!
# Native potential copies of the initial primary wave

First step of the initial stage in the proof of Proposition 9.5, which starts from the curls of
the primary potentials of the fixed choice `SelectedPrimary.choice B N0`. The normal potential
operator applied to the cut amplitude gives the potential coefficient, with uniform weighted
bounds. Its lattice copies and those of the cut pressure are indexed by `SourceIndex` (wave
labels and torus frequencies).

## Main definitions

* `potentialCoefficient`: the potential coefficient of a signed label.
* `copyAmplitude`, `copyPressureCoefficient`, `copyPotentialCoefficient`: their lattice copies.
* `bandLabel`, `active`, `selected`: the band labels of the signed labels.
* `gap`, `geometry`, `carrier`: the cover gap, geometry and carrier of a band label.
* `SourceIndex`, `sourceFamily`: the source index and the family it selects.

## Main results

* `copyPotential_zero_germ`, `copyPressure_zero_germ`: outside its copy cell, a copy coefficient
  vanishes near the point.
* `nativePotentialSource_bounds`, `nativePressureSource_bounds`: local source bounds for the
  native sources, from uniform weighted bounds of the copies.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.5: the potentials (7.38) of the primary waves and their copies.
-/

open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.InitialPhysicalData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization SelectedPrimaryBounds
open scoped Topology ContDiff BigOperators

attribute [local instance] Classical.propDecidable

/-- Full points of the primary construction. -/
abbrev Point := SelectedPrimary.FullPoint

section NativePotential

variable {B N0 : ℕ}

/-- The coefficient of the vector potential, before restoring
its carrier.  The Gaussian cutoff occurs in `cutCoefficients` once. -/
noncomputable def potentialCoefficient (l : SignedLabel B N0) (n : ℕ) (x : Point) :
    ComplexVector :=
  CurlClassBounds.inverseCarrier ((cutCoefficients l).frequency n) •
    CurlClassBounds.normalCoefficient
      ((cutCoefficients l).normal fullStrip (directions B) n x)
      ((cutCoefficients l).amplitude n x)

/-- The potential coefficient vanishes where the cut amplitude vanishes. -/
theorem potentialCoefficient_zero (l : SignedLabel B N0) (n : ℕ) (x : Point)
    (ha : (cutCoefficients l).amplitude n x = 0) :
    potentialCoefficient l n x = 0 := by
  simp [potentialCoefficient, CurlClassBounds.normalCoefficient,
    CurlClassBounds.normalCross, ha]

/-- The potential coefficients form a local wave on the full strip with the full envelope and
weight exponent `1`. -/
private theorem potentialCoefficient_local :
    LocalizedWaveBounds.LocalWave fullStrip (controlCell (B := B) (N0 := N0))
      (fun n i ↦ fullEnvelope i.1 n) 1
      (fun n i ↦ potentialCoefficient i.1 n) := by
  have hc := (local_inputs (B := B) (N0 := N0)).normalCoefficient_class
    (normalFloor_pos B N0)
    (fun _ _ _ hx hi ↦ (cutFamily_normal_range hx hi).1)
    (fun _ _ _ hx hi ↦ (cutFamily_normal_range hx hi).2)
  have hs := (LocalizedWaveBounds.unweighted_smul
    (inverse_carrier_local (B := B) (N0 := N0)) hc).map
      (Complex.I • ContinuousLinearMap.id ℝ ComplexVector)
  have he : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [he] at hs
  apply hs.congr
  intro n i x
  ext j
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, Complex.real_smul, smul_eq_mul, potentialCoefficient,
    CurlClassBounds.inverseCarrier]
  change Complex.I * (((1 / (((cutCoefficients i.1).frequency n : ℝ)) : ℝ) : ℂ) * _) =
    (Complex.I / (((cutCoefficients i.1).frequency n : ℝ) : ℂ)) * _
  simp only [cutFamily, LocalizedWaveBounds.WaveFamily.normal,
    LocalizedWaveBounds.WaveFamily.coefficients,
    LocalizedWaveBounds.WaveFamily.ofCoefficients, LinearWaveBounds.WaveCoefficients.normal]
  push_cast
  ring

/-- Uniformity is over the entire signed label family.  On the complement
of the phase patches the amplitude has a zero germ. -/
private theorem potentialCoefficient_uniform :
    LabelSumBounds.UniformWaveClass fullStrip (fullEnvelope (B := B) (N0 := N0)) 1
      potentialCoefficient := by
  have hj : PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun l n x ↦ Real.sqrt (fullStrip.zeta x) * fullEnvelope l n x) 1
      (fun (l : SignedLabel B N0) n k ↦ controlCell n (l, k))
      (fun l n _k ↦ potentialCoefficient l n) :=
    potentialCoefficient_local.to_uniformLocalJets
  apply PeriodizedWaveBounds.uniformClass_of_local_germs
    (fun l n x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (fullEnvelope_nonneg l n x)) hj
  intro l n x hx
  rcases input_cover l n hx with ⟨k, hk⟩ | ⟨ha, _⟩
  · exact Or.inl ⟨k, hk, Filter.EventuallyEq.rfl⟩
  · exact Or.inr (ha.mono fun y hy ↦ potentialCoefficient_zero l n y hy)

end NativePotential

section GermBounds

variable {D E I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : StripData D} {w : I → ℕ → D → ℝ} {α : ℝ}
  {f0 g0 : I → ℕ → D → E}

/-- A supported copy inherits the same constants when it is locally
equal to the full coefficient or to zero. -/
private theorem uniform_of_germ_or_zero (hf : LabelSumBounds.UniformClass s w α f0)
    (hg : ∀ i n x, x ∈ s.domain →
      (g0 i n =ᶠ[𝓝 x] f0 i n) ∨ (g0 i n =ᶠ[𝓝 x] fun _ ↦ 0)) :
    LabelSumBounds.UniformClass s w α g0 := by
  refine ⟨hf.weight_nonneg, ?_, ?_⟩
  · intro i n x hx
    rcases hg i n x hx with he | he
    · exact (((hf.smooth i n).contDiffAt (s.isOpen_domain.mem_nhds hx)).congr_of_eventuallyEq
        he).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bounds m
    refine ⟨C, hC, p, ?_⟩
    intro i n x hx j hj
    rcases hg i n x hx with he | he
    · rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
      exact hb i n x hx j hj
    · simp only [(he.iteratedFDeriv ℝ j).self_of_nhds,
        iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact majorant_nonneg s (w i) α hC p n x (hf.weight_nonneg i n x hx)

end GermBounds

section NativeCopies

variable {B N0 : ℕ}

/-- The copy of the cut velocity amplitude at frequency `k`. -/
noncomputable def copyAmplitude (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : ComplexVector :=
  copied (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity l n k (nativeOfFull x)

/-- The copy of the cut pressure coefficient at frequency `k`. -/
noncomputable def copyPressureCoefficient (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : ℂ :=
  copied (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure l n k (nativeOfFull x)

/-- The copy of the potential coefficient at frequency `k`. -/
noncomputable def copyPotentialCoefficient (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : ComplexVector :=
  CurlClassBounds.inverseCarrier ((cutCoefficients l).frequency n) •
    CurlClassBounds.normalCoefficient
      ((cutCoefficients l).normal fullStrip (directions B) n x)
      (copyAmplitude l k n x)

/-- Outside copy cell `k`, the copy potential coefficient vanishes near the point. -/
theorem copyPotential_zero_germ (l : SignedLabel B N0) (k : Frequency) (n : ℕ) {x : Point}
    (hk : nativeOfFull x ∉ (copyCells l).carrier n k) :
    copyPotentialCoefficient l k n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have ha : copyAmplitude l k n =ᶠ[𝓝 x] fun _ ↦ 0 :=
    (PeriodizedWaveBounds.zero_germ_of_support ((copyCells l).closed n k)
      (copied_support _ _ cut_native_velocity_support l n k) hk).comp_tendsto
        nativeOfFull.continuous.continuousAt
  filter_upwards [ha] with y hy
  simp [copyPotentialCoefficient, CurlClassBounds.normalCoefficient,
    CurlClassBounds.normalCross, hy]

/-- Outside copy cell `k`, the copy pressure coefficient vanishes near the point. -/
theorem copyPressure_zero_germ (l : SignedLabel B N0) (k : Frequency) (n : ℕ) {x : Point}
    (hk : nativeOfFull x ∉ (copyCells l).carrier n k) :
    copyPressureCoefficient l k n =ᶠ[𝓝 x] fun _ ↦ 0 :=
  (PeriodizedWaveBounds.zero_germ_of_support ((copyCells l).closed n k)
    (copied_support _ _ cut_native_pressure_support l n k) hk).comp_tendsto
      nativeOfFull.continuous.continuousAt

/-- The copy potential coefficients form a uniform wave class over labels and frequencies. -/
private theorem copyPotential_uniform :
    LabelSumBounds.UniformWaveClass fullStrip
      (fun i : SignedLabel B N0 × Frequency ↦ fullEnvelope i.1) 1
      (fun i ↦ copyPotentialCoefficient i.1 i.2) := by
  apply uniform_of_germ_or_zero (potentialCoefficient_uniform.reindex Prod.fst)
  intro i n x hx
  by_cases hk : nativeOfFull x ∈ (copyCells i.1).carrier n i.2
  · left
    have he := (PeriodizedWaveBounds.copySum_germ (copyCells i.1) n
      (copied (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity i.1 n)
      (copied_support _ _ cut_native_velocity_support i.1 n) hk).comp_tendsto
        nativeOfFull.continuous.continuousAt
    have ha : copyAmplitude i.1 i.2 n =ᶠ[𝓝 x] (cutCoefficients i.1).amplitude n :=
      ((cut_amplitude_germ i.1 n hx).trans he).symm
    filter_upwards [ha] with y hy
    simp only [copyPotentialCoefficient, potentialCoefficient, hy]
  · exact Or.inr (copyPotential_zero_germ i.1 i.2 n hk)

/-- The copy pressure coefficients form a uniform wave class over labels and frequencies. -/
private theorem copyPressure_uniform :
    LabelSumBounds.UniformWaveClass fullStrip
      (fun i : SignedLabel B N0 × Frequency ↦ fullEnvelope i.1) 1
      (fun i ↦ copyPressureCoefficient i.1 i.2) := by
  apply uniform_of_germ_or_zero (chart_cut_pressure_uniform.reindex Prod.fst)
  intro i n x hx
  by_cases hk : nativeOfFull x ∈ (copyCells i.1).carrier n i.2
  · exact Or.inl ((cut_pressure_germ i.1 n hx).trans
      ((PeriodizedWaveBounds.copySum_germ (copyCells i.1) n
        (copied (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure i.1 n)
        (copied_support _ _ cut_native_pressure_support i.1 n) hk).comp_tendsto
          nativeOfFull.continuous.continuousAt)).symm
  · exact Or.inr (copyPressure_zero_germ i.1 i.2 n hk)

end NativeCopies

section Labels

variable {B N0 : ℕ}

/-- The band label of a signed label: its spatial label with the largeness certificate. -/
noncomputable def bandLabel (l : SignedLabel B N0) : PhysicalWaveSum.BandLabel :=
  ⟨spatialLabel l, label_large l⟩

/-- Distinct signed labels have distinct band labels. -/
theorem bandLabel_injective : Function.Injective (bandLabel (B := B) (N0 := N0)) := by
  intro l m he
  exact SelectedCarrierGeometry.signedLabel_injective (congrArg Subtype.val he)

/-- The band labels that come from a signed label. -/
noncomputable def active : Set PhysicalWaveSum.BandLabel := Set.range
    (bandLabel (B := B) (N0 := N0))

/-- The signed label chosen for an active band label. -/
noncomputable def selected (L : PhysicalWaveSum.BandLabel) (hL : L ∈ active (B := B) (N0 := N0)) :
    SignedLabel B N0 := hL.choose

/-- The chosen signed label maps back to the band label. -/
theorem selected_label (L : PhysicalWaveSum.BandLabel) (hL : L ∈ active (B := B) (N0 := N0)) :
    bandLabel (selected L hL) = L := hL.choose_spec

/-- The cell band of the chosen signed label is the band of the label. -/
theorem selected_band (L : PhysicalWaveSum.BandLabel) (hL : L ∈ active (B := B) (N0 := N0)) :
    BaseChartJets.cellBand (selected L hL).2 = L.val.1 :=
  congrArg (fun x : PhysicalWaveSum.BandLabel ↦ x.val.1) (selected_label L hL)

/-- Choosing the signed label of `bandLabel l` returns `l`. -/
theorem selected_eq (l : SignedLabel B N0) (hL : bandLabel l ∈ active) :
    selected (bandLabel l) hL = l := bandLabel_injective (selected_label _ hL)

/-- The gap between the native index and the common window index of a band. -/
noncomputable def gap (L : PhysicalWaveSum.BandLabel) : ℕ :=
  ChartScales.nativeIndex SelectedPrimary.h L.val.1 - CommonWindow.index SelectedPrimary.h L.val.1

/-- The common-cover geometry of a band label with its gap. -/
noncomputable def geometry (L : PhysicalWaveSum.BandLabel) : CommonCoverSolve.Geometry :=
  SelectedSignedPhysicalData.geometry SelectedPrimary.slots L.val (gap L)

/-- The carrier of a signed label at copy `k`, from its primary phase data. -/
noncomputable def selectedCarrier (l : SignedLabel B N0) (k : Frequency) :
    PhysicalWaveSum.CarrierData :=
  SelectedSignedPhysicalData.carrier (h := SelectedPrimary.h) (spatialLabel l) k
    ((SelectedPrimary.phases B N0 l.1).phase.p l.2)
    ((SelectedPrimary.phases B N0 l.1).phase.pz l.2)
    ((SelectedPrimary.phases B N0 l.1).phase.x0 l.2)
    ((SelectedPrimary.phases B N0 l.1).phase.F l.2)
    ((SelectedPrimary.phases B N0 l.1).phase.G l.2)

/-- The carrier of a band label at copy `k`: the selected carrier on active labels and a zero
carrier otherwise. -/
noncomputable def carrier (L : PhysicalWaveSum.BandLabel) (k : Frequency) :
    PhysicalWaveSum.CarrierData :=
  if hL : L ∈ active (B := B) (N0 := N0) then selectedCarrier (selected L hL) k
  else SelectedSignedPhysicalData.carrier (h := SelectedPrimary.h) L.val k 0 0 0
    (fun _ ↦ 0) (fun _ ↦ 0)

/-- The carrier of `bandLabel l` is the selected carrier of `l`. -/
theorem carrier_bandLabel (l : SignedLabel B N0) (k : Frequency) :
    carrier (B := B) (N0 := N0) (bandLabel l) k = selectedCarrier l k := by
  have hl : bandLabel l ∈ active (B := B) (N0 := N0) := ⟨l, rfl⟩
  simp only [carrier, dite_eq_left hl, selected_eq]

/-- The center of the selected carrier is the signed physical center of the spatial label. -/
theorem selectedCarrier_center (l : SignedLabel B N0) (k : Frequency) :
    (selectedCarrier l k).center =
      SelectedSignedPhysicalData.center (h := SelectedPrimary.h) (spatialLabel l) k := rfl

/-- Source indices: a wave index with one harmonic and a torus frequency. -/
abbrev SourceIndex := PhysicalWaveSum.WaveIndex 1 × Frequency

/-- The signed label and frequency behind a source index, when its band is active and its
harmonic is `1`. -/
noncomputable def sourceChoice (I : SourceIndex) : Option (SignedLabel B N0 × Frequency) :=
  if hL : I.1.1 ∈ active (B := B) (N0 := N0) then
    if I.1.2.val = 1 then some (selected I.1.1 hL, I.2) else none
  else none

/-- A family indexed by source indices: the chosen label's coefficient at its own band and
zero otherwise. -/
noncomputable def sourceFamily {E : Type} [Zero E]
    (f : (SignedLabel B N0 × Frequency) → ℕ → LocalSignedRequest.Point → E)
    (I : SourceIndex) (n : ℕ) (x : LocalSignedRequest.Point) : E :=
  if n = I.1.1.val.1 then
    match sourceChoice (B := B) (N0 := N0) I with
    | some l => f l n x
    | none => 0
  else 0

/-- At its own band, a source family with a chosen label is that label's coefficient. -/
theorem sourceFamily_eq_some {E : Type} [Zero E]
    (f : (SignedLabel B N0 × Frequency) → ℕ → LocalSignedRequest.Point → E)
    (I : SourceIndex) (n : ℕ) (hn : n = I.1.1.val.1) (l : SignedLabel B N0 × Frequency)
    (hl : sourceChoice I = some l) : sourceFamily f I n = f l n := by
  funext x
  simp only [sourceFamily, ite_eq_left hn, hl]

/-- A source family vanishes off its band or when no label is chosen. -/
theorem sourceFamily_eq_zero {E : Type} [Zero E]
    (f : (SignedLabel B N0 × Frequency) → ℕ → LocalSignedRequest.Point → E)
    (I : SourceIndex) (n : ℕ)
    (hz : n ≠ I.1.1.val.1 ∨ sourceChoice (B := B) (N0 := N0) I = none) :
    sourceFamily f I n = fun _ ↦ 0 := by
  funext x
  rcases hz with hn | hc
  · simp only [sourceFamily, ite_eq_right hn]
  · simp only [sourceFamily, hc, ite_self]

/-- Uniform class bounds pass from a label family to its source family. -/
private theorem sourceFamily_uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (SignedLabel B N0 × Frequency) → ℕ → LocalSignedRequest.Point → E}
    (hf : LabelSumBounds.UniformClass strip (fun _ _ x ↦ Real.sqrt (strip.zeta x)) 1 f) :
    LabelSumBounds.UniformClass strip (fun (_ : SourceIndex) _ x ↦ Real.sqrt (strip.zeta x)) 1
      (sourceFamily f) := by
  have hcase (I : SourceIndex) (n : ℕ) :
      sourceFamily f I n = (fun _ ↦ 0) ∨ ∃ l, sourceFamily f I n = f l n := by
    by_cases hn : n = I.1.1.val.1
    · cases hc : sourceChoice (B := B) (N0 := N0) I with
      | none => exact .inl (sourceFamily_eq_zero _ _ _ (Or.inr hc))
      | some l => exact .inr ⟨l, sourceFamily_eq_some _ _ _ hn l hc⟩
    · exact .inl (sourceFamily_eq_zero _ _ _ (Or.inl hn))
  refine ⟨fun _ _ _ _ ↦ Real.sqrt_nonneg _, fun I n ↦ ?_, fun m ↦ ?_⟩
  · rcases hcase I n with h | ⟨l, h⟩ <;> rw [h]
    exacts [contDiffOn_const, hf.smooth l n]
  · obtain ⟨C, hC, p, hb⟩ := hf.bounds m
    refine ⟨C, hC, p, fun I n x hx j hj ↦ ?_⟩
    rcases hcase I n with h | ⟨l, h⟩ <;> rw [h]
    · simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using
        majorant_nonneg strip _ 1 hC p n x (Real.sqrt_nonneg _)
    · exact hb l n x hx j hj

/-- The native potential source: copy potential coefficients at auxiliary coordinate zero. -/
noncomputable def nativePotentialSource (B N0 : ℕ) : SourceIndex → ℕ →
    LocalSignedRequest.Point → ComplexVector :=
  sourceFamily
    (fun (l : SignedLabel B N0 × Frequency) n x ↦ copyPotentialCoefficient l.1 l.2 n (x, 0))

/-- The native pressure source: copy pressure coefficients at auxiliary coordinate zero. -/
noncomputable def nativePressureSource (B N0 : ℕ) : SourceIndex → ℕ →
    LocalSignedRequest.Point → ℂ :=
  sourceFamily
    (fun (l : SignedLabel B N0 × Frequency) n x ↦ copyPressureCoefficient l.1 l.2 n (x, 0))

/-- Component `i` of the potential copy family: at positive time, the scale `Q ^ (-h)` times
the rotated potential source. -/
noncomputable def potentialFamily (B N0 : ℕ) (i : Fin 3) :
    PhysicalCopyBounds.CopyFamily 1 Frequency where
  gap := gap
  carrier k L := carrier (B := B) (N0 := N0) L k
  amplitude k I x := if 0 < x.1.1 then
    (ChartScales.Q I.1.val.1 ^ (-SelectedPrimary.h)) •
      CartesianCopySource.rotatedSource
        (nativePotentialSource (B := B) (N0 := N0)) (I, k) I.1.val.1 x i
    else 0

/-- The pressure copy family: at positive time, the scale `Q ^ (-2A)` times the pressure
source. -/
noncomputable def pressureFamily (B N0 : ℕ) : PhysicalCopyBounds.CopyFamily 1 Frequency where
  gap := gap
  carrier k L := carrier (B := B) (N0 := N0) L k
  amplitude k I x := if 0 < x.1.1 then
    (ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A SelectedPrimary.h))) •
      nativePressureSource (B := B) (N0 := N0) (I, k) I.1.val.1
        (PhysicalClassBounds.cylindricalMap x)
    else 0

end Labels

section SourceBounds

variable {B N0 : ℕ}

/-- The strip has flat geometry for some constants and radial function. -/
theorem strip_flat_geometry :
    ∃ cL cR L : ℝ, ∃ ρ : LocalSignedRequest.Point → ℝ,
      PhysicalClassBounds.FlatGeometry strip cL cR L ρ := by
  refine ⟨AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4, 1,
    WeightedRadialPrimitive.logLength (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal),
    (fun x ↦ WeightedRadialPrimitive.logPosition
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (LocalSignedRequest.profileMap (2 * SelectedPrimary.h) x).1), ?_⟩
  exact PhysicalClassBounds.movingStrip_flatGeometry region
    (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
    (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
    (ChartScales.epsilon SelectedPrimary.h) BaseContextAssembly.slowScale
    (ChartScales.epsilon_pos SelectedPrimary.h)
    (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    BaseContextAssembly.one_le_slowScale

/-- Uniform class bounds with weight `√ζ` give local source bounds on the strip. -/
private theorem localSourceBounds_of_uniform {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {f : I → ℕ → LocalSignedRequest.Point → E}
    (hf : LabelSumBounds.UniformClass strip (fun _ _ x ↦ Real.sqrt (strip.zeta x)) α f) :
    LocalPhysicalCopyBounds.LocalSourceBounds strip SelectedPrimary.h α
      (fun _ _ x ↦ Real.sqrt (strip.zeta x)) f := by
  refine ⟨hf, strip_flat_geometry, ⟨1 / 2, by norm_num, fun _ _ x _ ↦
    (Real.sqrt_eq_rpow _).le⟩, fun _ ↦ rfl, ⟨1, le_rfl, 1, fun n hn ↦ ?_⟩⟩
  have hS := PhysicalGraphBounds.S_ge_one (show 1 ≤ n by omega)
  change max 1 (ChartScales.S n) ≤ 1 * ChartScales.S n ^ 1
  simp only [max_eq_right hS, pow_one, one_mul, le_refl]

/-- A source family built from a uniform wave class of copy coefficients, evaluated at
auxiliary coordinate zero, has local source bounds with weight `√ζ` on the strip. -/
private theorem sourceFamily_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SignedLabel B N0 × Frequency → ℕ → Point → E}
    (hf : LabelSumBounds.UniformWaveClass fullStrip
      (fun i : SignedLabel B N0 × Frequency ↦ fullEnvelope i.1) 1 f) :
    LocalPhysicalCopyBounds.LocalSourceBounds strip SelectedPrimary.h 1
      (fun (_ : SourceIndex) _ x ↦ Real.sqrt (strip.zeta x))
      (sourceFamily fun l n x ↦ f l n (x, 0)) := by
  apply localSourceBounds_of_uniform
  apply sourceFamily_uniform
  apply UniformBlockBounds.uniform_slice
  apply hf.mono_weight (fun _ _ _ _ ↦ Real.sqrt_nonneg _)
  intro l n x _
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (fullEnvelope_le_one l.1 n x)

/-- Local source bounds for the native potential sources. -/
theorem nativePotentialSource_bounds :
    LocalPhysicalCopyBounds.LocalSourceBounds strip SelectedPrimary.h 1
      (fun (_ : SourceIndex) _ x ↦ Real.sqrt (strip.zeta x)) (nativePotentialSource B N0) :=
  sourceFamily_bounds (f := fun i ↦ copyPotentialCoefficient i.1 i.2) copyPotential_uniform

/-- Local source bounds for the native pressure sources. -/
theorem nativePressureSource_bounds :
    LocalPhysicalCopyBounds.LocalSourceBounds strip SelectedPrimary.h 1
      (fun (_ : SourceIndex) _ x ↦ Real.sqrt (strip.zeta x)) (nativePressureSource B N0) :=
  sourceFamily_bounds (f := fun i ↦ copyPressureCoefficient i.1 i.2) copyPressure_uniform

end SourceBounds

end NavierStokes.InitialPhysicalData
