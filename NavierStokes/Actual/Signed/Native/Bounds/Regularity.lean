/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Waves.RegularityData
import NavierStokes.Actual.Signed.Physical.Binding
import NavierStokes.Waves.Native.Extension.DyadicExtension
import NavierStokes.Actual.Signed.Native.Unmasked.Bounds
import NavierStokes.Actual.Signed.Native.Unmasked.Binding

/-!
# Native regularity of the signed cut sources

The native potential and pressure sources of each signed branch are a dyadic profile in
`nativeQ` times an unmasked coefficient, and the dyadic factor is kept as it is. The first
section turns the radial flat-weight classes into bounded jets, also at the radial edges, and
pulls them back along continuous linear maps into the dyadic window. No smooth continuation of
the unmasked request across a dyadic face is assumed. The resulting sources are smooth on the
native past and flat at `nativeQ = 1/2` and `nativeQ = 2`. `nativeRegular_from_residuals` then
derives the native regularity of every branch from the two measured mean residual classes of
the reconstructed state, which is the regularity input of Lemma 7.7 and Proposition 9.3.

## Main definitions

* `nativeCylinderMap`: native coordinates mapped into the physical cylinder.
* `nativeToCommon`: native coordinates mapped into the common cylinder of a signed label.
* `nativeQ`: the dyadic coordinate of a native point.

## Main results

* `radial_class_dyadic_pull_smooth`: the dyadic profile times a pulled-back radial class member
  is smooth and flat on the dyadic faces.
* `native_potential_source_factor`, `native_pressure_source_factor`: each native source is the
  dyadic factor times the unmasked coefficient on its own label, harmonic and band.
* `nativeRegular_from_residuals`: native regularity of every branch from the mean residual
  classes.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.7: smooth zero extension across the support boundaries; Proposition 9.3(i): smooth zero
  extension of the source coefficients.
-/

open NavierStokes.SelectedWaveRegularityData (FullPoint)
open NavierStokes.CartesianCopySource (Native)

noncomputable section

namespace NavierStokes.SelectedSignedNativeRegularity

open Set Function Filter WeightedClasses
open CorrectionInitialization
open scoped Topology ContDiff

/-- The weight `max 1 δ⁻¹ ^ m * sqrt ζ` of the radial primitive is bounded on `(0, L)`. -/
private theorem half_weight_bounded {cL cR L : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) L,
      (max 1 (WeightedRadialPrimitive.delta L t)⁻¹) ^ m *
        Real.sqrt (WeightedRadialPrimitive.zeta cL cR L t) ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((WeightedRadialPrimitive.wholeMajorant_continuous (half_pos hcL) (half_pos hcR) L
        m).continuousOn : ContinuousOn _ (Icc (0 : ℝ) L))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  have hi : 1 ≤ (WeightedRadialPrimitive.delta L t)⁻¹ :=
    (one_le_inv₀ (WeightedRadialPrimitive.delta_pos ht)).mpr
      (WeightedRadialPrimitive.delta_le_one L t)
  rw [max_eq_right hi, WaveEdgeExtension.sqrt_zeta ht]
  have hw := WeightedRadialPrimitive.weight_le_wholeMajorant
    (half_pos hcL).le (half_pos hcR).le m ht
  have hm := (le_abs_self (WeightedRadialPrimitive.wholeMajorant (cL/2) (cR/2) L m t)).trans
    ((hC t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left C 0))
  simpa only [WeightedRadialPrimitive.weight, inv_pow, div_eq_mul_inv, mul_comm] using hw.trans hm

/-- The edge growth to any power times `sqrt ζ` of the full strip is bounded on the primary radial
interval. -/
private theorem radial_weight_bounded (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : FullPoint,
      SelectedWaveRegularityData.radius x ∈
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
      WaveEdgeExtension.edgeGrowth SelectedWaveRegularityData.radius
          (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) x ^ m *
        Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) ≤ C := by
  obtain ⟨C, hC, hb⟩ := half_weight_bounded
    (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num : (0:ℝ)<4))
    (show (0:ℝ)<1 by norm_num) m
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [SelectedWaveRegularityData.strip_zeta]
  exact hb _ (WeightedRadialPrimitive.logPosition_mem
    (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal) hx)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A class member that vanishes outside the primary radial interval has all derivatives zero
there. -/
private theorem radial_jets_zero_outside {f : ℕ → FullPoint → E} {α : ℝ}
    (hf : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α f)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      SelectedWaveRegularityData.radius x ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n x = 0)
    (n m : ℕ) {x : FullPoint}
    (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (ho : SelectedWaveRegularityData.radius x ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    iteratedFDeriv ℝ m (f n) x = 0 := by
  by_cases hc : SelectedWaveRegularityData.radius x ∈
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
  · have he : SelectedWaveRegularityData.radius x =
          PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ∨
        SelectedWaveRegularityData.radius x =
          PrimaryTargetBounds.rightRadius SelectedPrimary.nominal := by grind
    exact (SelectedWaveRegularityData.full_regular_of_class hf hz n).2 m x hx he
  · have hΩ := SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion
    have hρ := (SelectedWaveRegularityData.radius_smooth.contDiffAt (hΩ.mem_nhds hx)).continuousAt
    have hg : f n =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hΩ.mem_nhds hx, hρ (isClosed_Icc.isOpen_compl.mem_nhds hc)] with y hy hout
      exact hz n y hy (fun h ↦ hout ⟨h.1.le, h.2.le⟩)
    rw [(hg.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply]

/-- A radial class member that vanishes outside the primary radial interval has bounded jets of
every order on the full domain. -/
private theorem radial_class_bounded_jets {f : ℕ → FullPoint → E} {α : ℝ}
    (hf : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α f)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      SelectedWaveRegularityData.radius x ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n x = 0)
    (n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion,
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (f n) x‖ ≤ C := by
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  obtain ⟨D, hD, hd⟩ := radial_weight_bounded p
  let K := C * SelectedSignedStageControls.fullStrip.epsilon n ^ α *
    SelectedSignedStageControls.fullStrip.slow n ^ p
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg hC
      (Real.rpow_pos_of_pos (SelectedSignedStageControls.fullStrip.epsilon_pos n) α).le)
    (pow_nonneg (zero_le_one.trans (SelectedSignedStageControls.fullStrip.one_le_slow n)) p)
  refine ⟨K*D, mul_nonneg hK hD, ?_⟩
  intro x hx j hj
  by_cases hi : SelectedWaveRegularityData.radius x ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
  · have hm : x ∈ SelectedSignedStageControls.fullStrip.domain := by
      rw [SelectedWaveRegularityData.strip_domain_eq]
      exact ⟨hx, hi⟩
    have he := hb n x hm j hj
    simp only [majorant, SelectedWaveRegularityData.strip_growth, mul_pow] at he
    calc
      _ ≤ K * (WaveEdgeExtension.edgeGrowth SelectedWaveRegularityData.radius
          (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) x ^ p *
          Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) := by linarith
      _ ≤ K * D := mul_le_mul_of_nonneg_left (hd x hi) hK
  · rw [radial_jets_zero_outside hf hz n j hx hi, norm_zero]
    exact mul_nonneg hK hD

/-- A radial class member pulled back along a linear map into the full domain has local jet bounds
on the dyadic window. -/
private theorem radial_class_pull_local_bounds {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : ℕ → FullPoint → E} {α : ℝ}
    (hf : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α f)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      SelectedWaveRegularityData.radius x ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n x = 0)
    (e : D →L[ℝ] FullPoint) (Ω : Set D) (q : D → ℝ)
    (hmap : MapsTo e (WaveEdgeExtension.windowDomain Ω q (1 / 2) 2)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)) (n : ℕ) :
    FlatDyadicExtension.LocalJetBounds Ω q (f n ∘ e) := by
  intro x _hx _he m
  obtain ⟨C, hC, hb⟩ := radial_class_bounded_jets hf hz n m
  let Q : ℝ := max 1 ‖e‖
  have hQ : 1 ≤ Q := le_max_left _ _
  refine ⟨C * Q ^ m, mul_nonneg hC (pow_nonneg (zero_le_one.trans hQ) m),
    Filter.Eventually.of_forall ?_⟩
  intro y hy j hj
  have hbound := JetBounds.norm_jet_comp_linear
    (SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion)
    (SelectedWaveRegularityData.full_regular_of_class hf hz n).1 e (hmap hy) j
  refine hbound.trans (mul_le_mul (hb (e y) (hmap hy) j hj) ?_ (pow_nonneg (norm_nonneg e) j) hC)
  exact (pow_le_pow_left₀ (norm_nonneg e) (le_max_right 1 ‖e‖) j).trans
    (pow_le_pow_right₀ hQ hj)

/-- The dyadic profile times a pulled-back radial class member is smooth and flat on the dyadic
faces `q = 1/2` and `q = 2`. -/
private theorem radial_class_dyadic_pull_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : ℕ → FullPoint → E} {α : ℝ}
    (hf : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α f)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      SelectedWaveRegularityData.radius x ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n x = 0)
    (e : D →L[ℝ] FullPoint) {Ω : Set D} (hΩ : IsOpen Ω) {q : D → ℝ}
    (hq : ContDiffOn ℝ ∞ q Ω)
    (hmap : MapsTo e (WaveEdgeExtension.windowDomain Ω q (1 / 2) 2)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun y ↦ SquaredPartition.dyadicProfile (q y) • f n (e y)) Ω ∧
    ∀ x ∈ Ω, q x = 1 / 2 ∨ q x = 2 → ∀ m,
      iteratedFDeriv ℝ m (fun y ↦ SquaredPartition.dyadicProfile (q y) • f n (e y)) x = 0 :=
  FlatDyadicExtension.dyadic_product_smooth_and_flat hΩ hq
    ((SelectedWaveRegularityData.full_regular_of_class hf hz n).1.comp e.contDiff.contDiffOn hmap)
    (radial_class_pull_local_bounds hf hz e Ω q hmap n)

/-- A signed label: a primary label together with an orientation in `Fin 2`. -/
abbrev Label (B N0 : ℕ) := SelectedSignedPhysicalBinding.Label B N0

/-- The continuous linear map from native coordinates to the physical cylinder. -/
noncomputable def nativeCylinderMap : Native →L[ℝ] PhysicalResidualBridge.Cylinder :=
  let r := ContinuousLinearMap.fst ℝ ℝ (Plane × Plane)
  let s := ContinuousLinearMap.snd ℝ ℝ (Plane × Plane)
  let tz := (ContinuousLinearMap.fst ℝ Plane Plane).comp s
  let y := (ContinuousLinearMap.snd ℝ Plane Plane).comp s
  let swap := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  (r.prod ((swap.comp tz).prod y)).prod 0

/-- Native coordinates mapped into the common cylinder of a signed label. -/
noncomputable def nativeToCommon {B N0 : ℕ} (l : Label B N0) : Native →L[ℝ] FullPoint :=
  (SelectedSignedPhysicalBinding.toCommonCylinder l).toContinuousLinearMap.comp nativeCylinderMap

/-- The dyadic coordinate `coordinateQ (2h)` of a native point. -/
noncomputable def nativeQ (y : Native) : ℝ :=
  SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) y.2.1

/-- `nativeQ` is smooth on the native past. -/
private theorem nativeQ_smooth : ContDiffOn ℝ ∞ nativeQ SelectedSignedPhysicalData.nativePast := by
  intro y hy
  exact ((SimilarityCoordinates.coordinateQ_smooth
    (by linarith [SelectedPrimary.outgoing.data.h_pos])
    (by linarith [SelectedPrimary.outgoing.data.h_lt_half]) hy).comp y
      contDiffAt_snd.fst).contDiffWithinAt

/-- `nativeToCommon` maps the dyadic window of the native past into the full domain. -/
private theorem nativeToCommon_maps {B N0 : ℕ} (l : Label B N0) :
    MapsTo (nativeToCommon l)
      (WaveEdgeExtension.windowDomain SelectedSignedPhysicalData.nativePast nativeQ (1 / 2) 2)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) := by
  intro y hy
  exact ⟨⟨hy.1, hy.2⟩, mem_univ _⟩

/-- The dyadic profile in `nativeQ` times a radial class member is smooth on the native past and
flat on the dyadic faces. -/
private theorem radial_class_native_smooth {B N0 : ℕ} (l : Label B N0)
    {f : ℕ → FullPoint → E} {α : ℝ}
    (hf : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α f)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      SelectedWaveRegularityData.radius x ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n x = 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun y ↦ SquaredPartition.dyadicProfile (nativeQ y) • f n (nativeToCommon l y))
      SelectedSignedPhysicalData.nativePast ∧
      ∀ y ∈ SelectedSignedPhysicalData.nativePast, nativeQ y = 1 / 2 ∨ nativeQ y = 2 → ∀ m,
        iteratedFDeriv ℝ m
          (fun z ↦ SquaredPartition.dyadicProfile (nativeQ z) • f n (nativeToCommon l z)) y = 0 :=
  radial_class_dyadic_pull_smooth hf hz (nativeToCommon l)
    SelectedSignedPhysicalData.isOpen_nativePast nativeQ_smooth (nativeToCommon_maps l) n

/-- The primary mask vanishes where the dyadic coordinate lies outside `(1/2, 2)`. -/
theorem primary_mask_zero_outside {B N0 : ℕ} (l : Label B N0) (n : ℕ)
    (x : PhysicalResidualBridge.Cylinder)
    (ho : SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) (x.1.2.1.2, x.1.2.1.1) ∉
      Ioo (1 / 2 : ℝ) 2) :
    (SelectedSignedPhysicalBinding.primary l).mask n x = 0 := by
  change SelectedPrimary.spatialMask l.1 (x.1.1,x.1.2.1) = 0
  by_contra hn
  exact ho (SelectedPrimary.spatialMask_q_range l.1 (x.1.1,x.1.2.1) hn)

section Coefficients

open SelectedSignedUnmaskedBounds

variable {B N0 : ℕ}

/-- Own-band coefficients in a uniform class give dyadic native sources that are smooth and flat on
the dyadic faces. -/
private theorem own_native_smooth {f : Label B N0 → TorusInverse.Frequency → ℕ → FullPoint → E}
    {α : ℝ} (hf : LabelSumBounds.UniformClass SelectedSignedStageControls.fullStrip
      (fun (i : Label B N0 × TorusInverse.Frequency) n x ↦
        Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
          SelectedSignedStageControls.envelope i.1 n x)
      α (ownField f))
    (hz : ∀ l k x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      SelectedWaveRegularityData.radius x ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f l k (reference l) x = 0)
    (l : Label B N0) (k : TorusInverse.Frequency) :
    ContDiffOn ℝ ∞ (fun y ↦ SquaredPartition.dyadicProfile (nativeQ y) •
      f l k (reference l) (nativeToCommon l y)) SelectedSignedPhysicalData.nativePast ∧
      ∀ y ∈ SelectedSignedPhysicalData.nativePast, nativeQ y = 1 / 2 ∨ nativeQ y = 2 → ∀ m,
        iteratedFDeriv ℝ m (fun z ↦ SquaredPartition.dyadicProfile (nativeQ z) •
          f l k (reference l) (nativeToCommon l z)) y = 0 := by
  have hc : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α
      (ownField f (l,k)) := by
    apply (hf.each (l,k)).mono_weight (fun _ _ _ ↦ Real.sqrt_nonneg _)
    intro n x _
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (SelectedPrimaryBounds.fullEnvelope_le_one (l.2,l.1) n x)
  have hzero (n : ℕ) (x : FullPoint)
      (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
      (ho : SelectedWaveRegularityData.radius x ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
      ownField f (l,k) n x = 0 := by
    by_cases hn : n = reference l
    · subst n
      rw [ownField_reference]
      exact hz l k x hx ho
    · rw [ownField_other f (l,k) hn]
  have hh := radial_class_native_smooth l hc hzero (reference l)
  simpa only [ownField, ite_eq_left rfl, ite_true] using hh

variable {request : ℕ → FullPoint → Vec2} {β : ℝ}
  (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets SelectedSignedStageControls.fullStrip
    (fun (_ : Label B N0) _ x ↦ SelectedSignedStageControls.fullStrip.zeta x) β
    SelectedSignedStageControls.phaseCell (fun _ n _ x ↦ request n x q))

include hR in
/-- The unmasked potential gives a dyadic native source that is smooth and flat on the dyadic
faces. -/
private theorem potential_smooth_and_flat (l : Label B N0) (k : TorusInverse.Frequency) :
    ContDiffOn ℝ ∞ (fun y ↦ SquaredPartition.dyadicProfile (nativeQ y) •
      potential request l k (reference l) (nativeToCommon l y))
        SelectedSignedPhysicalData.nativePast ∧
      ∀ y ∈ SelectedSignedPhysicalData.nativePast, nativeQ y = 1 / 2 ∨ nativeQ y = 2 → ∀ m,
        iteratedFDeriv ℝ m (fun z ↦ SquaredPartition.dyadicProfile (nativeQ z) •
          potential request l k (reference l) (nativeToCommon l z)) y = 0 :=
  own_native_smooth (own_potential_pressure_class hR).1
    (fun l k _ hx ho ↦ (own_zero_outside request l k hx ho).2.2) l k

include hR in
/-- The unmasked pressure gives a dyadic native source that is smooth and flat on the dyadic
faces. -/
private theorem pressure_smooth_and_flat (l : Label B N0) (k : TorusInverse.Frequency) :
    ContDiffOn ℝ ∞ (fun y ↦ SquaredPartition.dyadicProfile (nativeQ y) •
      pressure request l k (reference l) (nativeToCommon l y))
        SelectedSignedPhysicalData.nativePast ∧
      ∀ y ∈ SelectedSignedPhysicalData.nativePast, nativeQ y = 1 / 2 ∨ nativeQ y = 2 → ∀ m,
        iteratedFDeriv ℝ m (fun z ↦ SquaredPartition.dyadicProfile (nativeQ z) •
          pressure request l k (reference l) (nativeToCommon l z)) y = 0 :=
  own_native_smooth (own_potential_pressure_class hR).2
    (fun l k _ hx ho ↦ (own_zero_outside request l k hx ho).2.1) l k

end Coefficients

section NativeSources

open SelectedSignedUnmaskedBinding

variable {B N0 : ℕ}
  (P : SignedStressPrimitive.Patch) (u : CorrectionState.State LocalSignedRequest.Point)
  (H : MeanStateRegularity.PrimitiveData SelectedPrimary.standardRegion P.a P.b
    (SelectedPrimary.commonContext B) u)
  (hp : GaugeMomentBalances.MovingField SelectedPrimary.standardRegion P.a P.b u.pressure)

/-- The native potential source of a branch is the dyadic factor times the unmasked potential on its
own label, harmonic and band, and zero otherwise. These are the only gates. -/
private theorem native_potential_source_factor (L : NativeLabel B N0)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) :
    SelectedSignedPhysicalData.nativePotentialSource SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) I n =
    if I.1.1 = (L : PhysicalWaveSum.BandLabel) ∧ I.1.2.val = 1 ∧ n = L.val.1 then
      fun y ↦ SquaredPartition.dyadicProfile (nativeQ y) •
        SelectedSignedUnmaskedBounds.potential (request (B := B) P u)
          (SelectedSignedExterior.signedLabel L) I.2
          (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
          (nativeToCommon (SelectedSignedExterior.signedLabel L) y)
    else fun _ ↦ 0 := by
  classical
  funext y
  by_cases hL : I.1.1 = (L : PhysicalWaveSum.BandLabel)
  · have hm : I.1.1 ∈ (branch P u H hp L).active := by
      change I.1.1 ∈ {(L : PhysicalWaveSum.BandLabel)}
      exact mem_singleton_iff.mpr hL
    erw [SelectedSignedPhysicalData.nativePotentialSource, dite_eq_left hm]
    simp only [hL, true_and]
    by_cases hi : I.1.2.val = 1 ∧ n = L.val.1
    · simp only [ite_eq_left hi]
      exact native_potential_factor P u H hp L I.2 y
    · simp only [ite_eq_right hi]
  · have hm : I.1.1 ∉ (branch P u H hp L).active := by
      change I.1.1 ∉ {(L : PhysicalWaveSum.BandLabel)}
      exact fun h ↦ hL (mem_singleton_iff.mp h)
    simp only [SelectedSignedPhysicalData.nativePotentialSource, dite_eq_right hm, hL, false_and,
      ite_false]

/-- The native pressure source of a branch is the dyadic factor times the unmasked pressure on its
own label, harmonic and band, and zero otherwise. -/
private theorem native_pressure_source_factor (L : NativeLabel B N0)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) :
    SelectedSignedPhysicalData.nativePressureSource SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) I n =
    if I.1.1 = (L : PhysicalWaveSum.BandLabel) ∧ I.1.2.val = 1 ∧ n = L.val.1 then
      fun y ↦ SquaredPartition.dyadicProfile (nativeQ y) •
        SelectedSignedUnmaskedBounds.pressure (request (B := B) P u)
          (SelectedSignedExterior.signedLabel L) I.2
          (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
          (nativeToCommon (SelectedSignedExterior.signedLabel L) y)
    else fun _ ↦ 0 := by
  classical
  funext y
  by_cases hL : I.1.1 = (L : PhysicalWaveSum.BandLabel)
  · have hm : I.1.1 ∈ (branch P u H hp L).active := by
      change I.1.1 ∈ {(L : PhysicalWaveSum.BandLabel)}
      exact mem_singleton_iff.mpr hL
    erw [SelectedSignedPhysicalData.nativePressureSource, dite_eq_left hm]
    simp only [hL, true_and]
    by_cases hi : I.1.2.val = 1 ∧ n = L.val.1
    · simp only [ite_eq_left hi]
      exact native_pressure_factor P u H hp L I.2 y
    · simp only [ite_eq_right hi]
  · have hm : I.1.1 ∉ (branch P u H hp L).active := by
      change I.1.1 ∉ {(L : PhysicalWaveSum.BandLabel)}
      exact fun h ↦ hL (mem_singleton_iff.mp h)
    simp only [SelectedSignedPhysicalData.nativePressureSource, dite_eq_right hm, hL, false_and,
      ite_false]

omit P u H hp in
/-- The zero source is smooth and flat. -/
private theorem zero_native_smooth_and_flat :
    ContDiffOn ℝ ∞ (fun _ : Native ↦ (0 : E)) SelectedSignedPhysicalData.nativePast ∧
      ∀ y ∈ SelectedSignedPhysicalData.nativePast, nativeQ y = 1 / 2 ∨ nativeQ y = 2 → ∀ m,
        iteratedFDeriv ℝ m (fun _ : Native ↦ (0 : E)) y = 0 := by
  refine ⟨contDiffOn_const, fun _ _ _ _ ↦ ?_⟩
  simp only [iteratedFDeriv_fun_zero, Pi.zero_apply]

variable {β : ℝ}
  (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets SelectedSignedStageControls.fullStrip
    (fun (_ : Label B N0) _ x ↦ SelectedSignedStageControls.fullStrip.zeta x) β
    SelectedSignedStageControls.phaseCell (fun _ n _ x ↦ request (B := B) P u n x q))

include hR in
/-- Every native potential source of a branch is smooth on the native past and flat on the dyadic
faces. -/
private theorem native_potential_smooth_and_flat (L : NativeLabel B N0)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) :
    ContDiffOn ℝ ∞ (SelectedSignedPhysicalData.nativePotentialSource SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) I n)
        SelectedSignedPhysicalData.nativePast ∧
    ∀ y ∈ SelectedSignedPhysicalData.nativePast, nativeQ y = 1 / 2 ∨ nativeQ y = 2 → ∀ m,
      iteratedFDeriv ℝ m (SelectedSignedPhysicalData.nativePotentialSource SelectedPrimary.slots
        SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) I n) y = 0 := by
  rw [native_potential_source_factor]
  split_ifs
  · exact potential_smooth_and_flat hR (SelectedSignedExterior.signedLabel L) I.2
  · exact zero_native_smooth_and_flat

include hR in
/-- Every native pressure source of a branch is smooth on the native past and flat on the dyadic
faces. -/
private theorem native_pressure_smooth_and_flat (L : NativeLabel B N0)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) :
    ContDiffOn ℝ ∞ (SelectedSignedPhysicalData.nativePressureSource SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) I n)
        SelectedSignedPhysicalData.nativePast ∧
    ∀ y ∈ SelectedSignedPhysicalData.nativePast, nativeQ y = 1 / 2 ∨ nativeQ y = 2 → ∀ m,
      iteratedFDeriv ℝ m (SelectedSignedPhysicalData.nativePressureSource SelectedPrimary.slots
        SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) I n) y = 0 := by
  rw [native_pressure_source_factor]
  split_ifs
  · exact pressure_smooth_and_flat hR (SelectedSignedExterior.signedLabel L) I.2
  · exact zero_native_smooth_and_flat

include hR in
/-- Positive-time native regularity of each branch. Only the request jets `hR` are used, and no
native output smoothness is assumed. -/
private theorem nativeRegular (L : NativeLabel B N0) :
    SelectedSignedPhysicalData.NativeRegular SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) where
  potential I n := (native_potential_smooth_and_flat P u H hp hR L I n).1
  pressure I n := (native_pressure_smooth_and_flat P u H hp hR L I n).1

end NativeSources

section Residuals

open SelectedSignedUnmaskedBinding

variable {B N0 : ℕ}

/-- The request jet estimate follows from the two measured mean residual classes of the
reconstructed state. -/
theorem request_jets_from_residuals
    (u : CorrectionState.State LocalSignedRequest.Point) (α : ℝ)
    (H : MeanStateRegularity.PrimitiveData SelectedPrimary.standardRegion
      SelectedInitialization.patch.a SelectedInitialization.patch.b
        (SelectedPrimary.commonContext B) u)
    (hfixed : VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (SelectedPrimary.commonContext B) u = u)
    (hθ : MeanClass SelectedInitialization.geometry.strip α
      (u.thetaResidual (SelectedPrimary.commonContext B)))
    (hz : MeanClass SelectedInitialization.geometry.strip α
      (u.axialResidual (SelectedPrimary.commonContext B))) :
    ∀ q, PeriodizedWaveBounds.UniformLocalJets SelectedSignedStageControls.fullStrip
      (fun (_ : Label B N0) _ x ↦ SelectedSignedStageControls.fullStrip.zeta x) (α-1)
      SelectedSignedStageControls.phaseCell
      (fun _ n _ x ↦ request (B := B) SelectedInitialization.patch u n x q) :=
  SelectedSignedStageControls.fullRequest_jets_from_residuals SelectedInitialization.geometry
    (SelectedPrimary.commonContext B) u α H hfixed hθ hz
      (SelectedSignedStageControls.phaseCell (B := B) (N0 := N0))

/-- Native regularity of each branch from the mean residual classes alone, with no regularity
hypothesis on a native output or an unmasked quotient. -/
theorem nativeRegular_from_residuals
    (u : CorrectionState.State LocalSignedRequest.Point)
    (H : MeanStateRegularity.PrimitiveData SelectedPrimary.standardRegion
      SelectedInitialization.patch.a SelectedInitialization.patch.b
        (SelectedPrimary.commonContext B) u)
    (hp : GaugeMomentBalances.MovingField SelectedPrimary.standardRegion
      SelectedInitialization.patch.a SelectedInitialization.patch.b u.pressure)
    (α : ℝ)
    (hfixed : VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (SelectedPrimary.commonContext B) u = u)
    (hθ : MeanClass SelectedInitialization.geometry.strip α
      (u.thetaResidual (SelectedPrimary.commonContext B)))
    (hz : MeanClass SelectedInitialization.geometry.strip α
      (u.axialResidual (SelectedPrimary.commonContext B)))
    (L : NativeLabel B N0) :
    SelectedSignedPhysicalData.NativeRegular SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (branch SelectedInitialization.patch u H hp L) :=
  nativeRegular SelectedInitialization.patch u H hp
    (request_jets_from_residuals u α H hfixed hθ hz) L

end Residuals

end NavierStokes.SelectedSignedNativeRegularity
