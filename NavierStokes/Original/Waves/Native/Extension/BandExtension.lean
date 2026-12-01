/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Extension.Edge
import NavierStokes.Original.Iteration.Context.PreparedChartGeometry

/-!
# Smooth attachment at the native dyadic band boundaries

A native primary wave is the product of the phase construction of §7.2 in the paper with
the dyadic band profile of §6.1, a transverse cutoff and the outer time cutoff. The dyadic
profile is flat at its support endpoints, although it does not have a zero germ there. Local
smoothness of the raw primary is therefore proved from the fixed prepared family on the closed
band before that flatness is used. Off the band and outside the cell the product has a zero
germ, and on the band edges every derivative tensor vanishes. This lets the radial attachment
of the edge extension apply on the full open radial domain, including the corners where band
and radial edges meet.

## Main definitions

* `ClosedMargins`: the zeroth-order bounds of the selected family on the closed reference set.
* `outerFactor`: the outer time cutoff times the dyadic profile and the transverse cutoff.
* `bandVelocity`, `bandPressure`: the band-localized primary velocity and pressure.
* `radialDomain`: the full open radial domain.

## Main results

* `dyadicProfile_endpoint_jets`: the dyadic profile is flat at `1/2` and `2`.
* `band_pair_native_regular_of_raw_jets`: from the raw input jets, the radial attachment applies
  to the band pair at both radial edges. The band pair is smooth on the whole radial window and
  all its tensors vanish on the band edges.
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.NativeBandExtension

open Set Filter Function PrimaryCopyBounds PhaseJetBounds PrimaryPulseBounds
open scoped Topology ContDiff BigOperators InnerProductSpace

/-- Native points of the wave edge extension. -/
abbrev Native := WaveEdgeExtension.NativePoint

section FlatJets

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function smooth at a point is `C^n` on an open neighborhood of it. -/
private theorem finite_smooth_neighborhood {f : D → E} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ s : Set D, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n f s := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) (by simp)
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
  exact ⟨u, hu, hxu, hfs.mono hus⟩

/-- All derivative tensors vanish at a closure point of an open zero region,
provided the function is locally smooth at that point. -/
private theorem jets_zero_at_closure {f : D → E} {s : Set D} {x : D}
    (hs : IsOpen s) (hf : ContDiffAt ℝ ∞ f x) (hx : x ∈ closure s)
    (hz : ∀ y ∈ s, f y = 0) (n : ℕ) : iteratedFDeriv ℝ n f x = 0 := by
  have hc : ContinuousAt (iteratedFDeriv ℝ n f) x :=
    (hf.iteratedFDeriv_right (m := 0) (by simp)).continuousAt
  have : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hlim : Tendsto (fun y ↦ ‖iteratedFDeriv ℝ n f y‖) (𝓝[s] x)
      (𝓝 ‖iteratedFDeriv ℝ n f x‖) := hc.norm.mono_left inf_le_left
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hg : f =ᶠ[𝓝 y] fun _ ↦ 0 := eventually_of_mem (hs.mem_nhds hy) hz
  rw [(hg.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero]
  simp

/-- A smooth function supported in an open interval is flat at both endpoints. -/
private theorem scalar_support_endpoint_jets {f : ℝ → E} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ Ioo a b) (n : ℕ) :
    iteratedFDeriv ℝ n f a = 0 ∧ iteratedFDeriv ℝ n f b = 0 :=
  ⟨jets_zero_at_closure isOpen_Iio hf.contDiffAt (by simp)
      (fun _ hy ↦ not_not.mp fun hn ↦ lt_asymm hy (hs hn).1) n,
    jets_zero_at_closure isOpen_Ioi hf.contDiffAt (by simp)
      (fun _ hy ↦ not_not.mp fun hn ↦ lt_asymm hy (hs hn).2) n⟩

/-- The dyadic band profile is flat at `1/2` and at `2`. -/
theorem dyadicProfile_endpoint_jets (n : ℕ) :
    iteratedFDeriv ℝ n SquaredPartition.dyadicProfile (1 / 2) = 0 ∧
      iteratedFDeriv ℝ n SquaredPartition.dyadicProfile 2 = 0 :=
  scalar_support_endpoint_jets SquaredPartition.dyadicProfile_smooth
    (by rw [SquaredPartition.dyadicProfile_support]) n

/-- The transverse cutoff of radius `r` is flat at `± r`. -/
private theorem transverse_endpoint_jets {r : ℝ} (hr : 0 < r) (n : ℕ) :
    iteratedFDeriv ℝ n (PartitionedCovariance.cutoff r) (-r) = 0 ∧
      iteratedFDeriv ℝ n (PartitionedCovariance.cutoff r) r = 0 :=
  scalar_support_endpoint_jets (f := PartitionedCovariance.cutoff r)
      (SquaredPartition.gridMask_smooth r 0)
    (by rw [PartitionedCovariance.cutoff_support hr]) n

/-- Flatness of a scalar function survives a smooth pullback. -/
theorem flat_comp_jets {g : ℝ → ℝ} {q : D → ℝ} {x : D}
    (hg : ContDiff ℝ ∞ g) (hq : ContDiffAt ℝ ∞ q x)
    (hz : ∀ j, iteratedFDeriv ℝ j g (q x) = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y ↦ g (q y)) x = 0 := by
  obtain ⟨s, hs, hxs, hqs⟩ := finite_smooth_neighborhood hq n
  let K : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j q x‖
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hbound (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j q x‖ ≤ K := by
    have hb := Finset.single_le_sum (f := fun j ↦ ‖iteratedFDeriv ℝ j q x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact hb.trans (le_add_of_nonneg_left (by norm_num))
  have hb := norm_iteratedFDerivWithin_comp_le (hg.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffOn hqs
    (n := n) (by rfl) uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ q s) hxs
    (C := 0) (D := K)
    (by intro j _; simp only [iteratedFDerivWithin_univ, hz, norm_zero, le_refl])
    (by
      intro j hj hjn
      rw [iteratedFDerivWithin_of_isOpen j hs hxs]
      exact (hbound j hjn).trans (by simpa only [pow_one] using pow_le_pow_right₀ hK hj))
  rw [iteratedFDerivWithin_of_isOpen n hs hxs] at hb
  apply norm_eq_zero.mp
  simp only [mul_zero, zero_mul] at hb
  exact le_antisymm hb (norm_nonneg _)

/-- A flat scalar factor kills every tensor of the smooth product. -/
private theorem flat_smul_jets {g : D → ℝ} {f : D → E} {x : D}
    (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x)
    (hz : ∀ j, iteratedFDeriv ℝ j g x = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y ↦ g y • f y) x = 0 := by
  obtain ⟨s, hs, hxs, hgs⟩ := finite_smooth_neighborhood hg n
  obtain ⟨t, ht, hxt, hft⟩ := finite_smooth_neighborhood hf n
  have hb := norm_iteratedFDerivWithin_smul_le
    (hgs.mono (inter_subset_left (t := t))) (hft.mono (inter_subset_right (s := s)))
    (hs.inter ht).uniqueDiffOn (show x ∈ s ∩ t from ⟨hxs, hxt⟩) (n := n) (by rfl)
  simp only [iteratedFDerivWithin_of_isOpen _ (hs.inter ht) ⟨hxs, hxt⟩,
    hz, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

/-- A smooth product with the dyadic profile of a smooth coordinate is flat where
the coordinate hits a band endpoint. -/
private theorem dyadic_product_endpoint {q : D → ℝ} {f : D → E} {x : D}
    (hq : ContDiffAt ℝ ∞ q x) (hf : ContDiffAt ℝ ∞ f x)
    (he : q x = 1 / 2 ∨ q x = 2) :
    ContDiffAt ℝ ∞ (fun y ↦ SquaredPartition.dyadicProfile (q y) • f y) x ∧
      ∀ n, iteratedFDeriv ℝ n (fun y ↦ SquaredPartition.dyadicProfile (q y) • f y) x = 0 := by
  have hc := SquaredPartition.dyadicProfile_smooth.contDiffAt.comp x hq
  refine ⟨hc.smul hf, flat_smul_jets hc hf fun j ↦
    flat_comp_jets SquaredPartition.dyadicProfile_smooth hq (fun k ↦ ?_) j⟩
  rcases he with h | h <;> rw [h]
  exacts [(dyadicProfile_endpoint_jets k).1, (dyadicProfile_endpoint_jets k).2]

end FlatJets

/-! ## Local smoothness from the matrix and phase construction -/

section LocalAlgebra

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The Cramer amplitude is smooth where its matrix and target entries are smooth. -/
private theorem cramer_amplitude_contDiffAt {H : D → Mat2}
    {T : D → Vec2} {x : D}
    (hH : ∀ i j, ContDiffAt ℝ ∞ (fun y ↦ H y i j) x)
    (hT : ∀ i, ContDiffAt ℝ ∞ (fun y ↦ T y i) x)
    (hx : SmoothCovariance.StrictCone (H x) (T x)) (j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y ↦ Real.sqrt (SmoothCovariance.weights (H y) (T y) j)) x := by
  have hd : ContDiffAt ℝ ∞ (fun y ↦ (H y).det) x := by
    simp only [Matrix.det_fin_two]
    exact ((hH 0 0).mul (hH 1 1)).sub ((hH 0 1).mul (hH 1 0))
  have hn : ContDiffAt ℝ ∞ (fun y ↦ SmoothCovariance.cramerNumerator (H y) (T y) j) x := by
    fin_cases j
    · exact ((hT 0).mul (hH 1 1)).sub ((hH 0 1).mul (hT 1))
    · exact ((hH 0 0).mul (hT 1)).sub ((hT 0).mul (hH 1 0))
  exact (hn.div hd hx.det_ne_zero).sqrt (hx.weights_pos j).ne'

/-- The projected pressure is smooth where all its inputs are smooth. -/
private theorem projectedPressure_contDiffAt (frequency : ℝ)
    {N Ndot u action source : D → ℝ^3} {x : D}
    (hN : ContDiffAt ℝ ∞ N x) (hNd : ContDiffAt ℝ ∞ Ndot x)
    (hu : ContDiffAt ℝ ∞ u x) (ha : ContDiffAt ℝ ∞ action x)
    (hf : ContDiffAt ℝ ∞ source x) (hn : N x ≠ 0) :
    ContDiffAt ℝ ∞ (ParticularWaveBounds.projectedPressure frequency N Ndot u action source) x := by
  have hp : ContDiffAt ℝ ∞ (fun y ↦ TangentProjection.pressureCoefficient
      (N y) (Ndot y) (u y) (action y) (source y)) x :=
    (((hN.inner ℝ ha).sub (hNd.inner ℝ hu)).add (hN.inner ℝ hf)).div
      (hN.inner ℝ hN) (inner_self_ne_zero.mpr hn)
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hp)).div_const
      (frequency : ℂ)

end LocalAlgebra

/-- The band coordinate `q` of a native point, whose dyadic bands are the
intervals `[1/2, 2]`. -/
noncomputable def nativeQ (h : ℝ) (x : Native) : ℝ :=
  SimilarityCoordinates.coordinateQ (2 * h) (x.1.2.2, x.1.2.1)

/-- The band coordinate is smooth. -/
private theorem nativeQ_contDiffAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x : Native} (hT : 0 < x.1.2.2) : ContDiffAt ℝ ∞ (nativeQ h) x :=
  (SimilarityCoordinates.coordinateQ_smooth (by linarith) (by linarith) hT).comp x
    (contDiffAt_fst.snd.snd.prodMk contDiffAt_fst.snd.fst)

section Target

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld)

/-- The primary target is smooth at positive time and positive normalized radius. -/
private theorem leadingTarget_contDiffAt {p : Slow} (hT : 0 < p.2.2)
    (hX : 0 < (BaseChartJets.normalizedCoordinates F.data.h p).2.1) :
    ContDiffAt ℝ ∞ (PrimaryTargetBounds.leadingTarget v) p := by
  have hc := BaseChartJets.normalizedCoordinates_smoothAt F.data.h_pos F.data.h_lt_half hT
  have hq := BaseChartJets.normalizedCoordinates_q_pos F.data.h_pos F.data.h_lt_half hT
  have he := BaseChartJets.normalizedCoordinates_eta F.data.h_pos F.data.h_lt_half hT
  have hs := (AnnularSlowBase.leadingStress_smoothAt v hX (abs_le.mp he.le)).comp p hc.snd
  have hv := MovingFrameODE.pairCLM.contDiff.contDiffAt.comp p hs
  exact (hc.fst.rpow_const_of_ne hq.ne').smul hv

end Target

section PhaseLocal

variable {ι : Type*} {U : Domain ι Slow}

/-- The phase covariance entries are smooth on each cell. -/
private theorem phaseCovariance_contDiffAt (F : Fin 2 → PhaseConstruction U)
    (pref : Fin 2 → ι → ℝ) (hpref : ∀ j, PolynomialJets U (fun i _ ↦ pref j i))
    (i : ι) {p : Slow} (hp : p ∈ U.carrier i) (r c : Fin 2) :
    ContDiffAt ℝ ∞ (fun q ↦ primaryCovariance pref (fun j ↦ (F j).frame)
      (fun j ↦ (F j).lam) (fun j ↦ (F j).u) (fun j ↦ (F j).L) i q r c) p :=
  ((primaryCovariance_entry_polynomial U pref (fun j ↦ (F j).frame)
    (fun j ↦ (F j).lam) (fun j ↦ (F j).u) (fun j ↦ (F j).L)
    hpref (fun j ↦ (F j).pulse_jets) (fun j ↦ (F j).lam_pos)
    (fun j ↦ (F j).L_pos) r c).smooth i).contDiffAt
        ((U.isOpen i).mem_nhds hp)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The Cramer square root and the homogeneous ODE pulse are
smooth at a strict-cone point, regardless of which side of a band boundary
the neighboring points occupy. -/
private theorem primaryVelocity_contDiffAt (F : Fin 2 → PhaseConstruction U)
    (pref : Fin 2 → ι → ℝ) (hpref : ∀ j, PolynomialJets U (fun i _ ↦ pref j i))
    (χ : ι → D → Slow × ℝ) (ε : ι → ℝ)
    (T : ι → D → Vec2) (mask : ι → D → ℝ)
    (j : Fin 2) (i : ι) {x : D}
    (hχ : ContDiffAt ℝ ∞ (χ i) x)
    (hT : ∀ k, ContDiffAt ℝ ∞ (fun y ↦ T i y k) x)
    (hm : ContDiffAt ℝ ∞ (mask i) x)
    (hp : (χ i x).1 ∈ U.carrier i) (ht : (χ i x).2 ∈ Ioo (0 : ℝ) 1)
    (hc : SmoothCovariance.StrictCone (pulseMatrix F pref χ i x) (T i x)) :
    ContDiffAt ℝ ∞ (primaryVelocity F pref χ ε T mask j i) x := by
  have hH (r c : Fin 2) : ContDiffAt ℝ ∞ (fun y ↦ pulseMatrix F pref χ i y r c) x := by
    have hcomp := (phaseCovariance_contDiffAt F pref hpref i hp r c).comp x hχ.fst
    exact hcomp
  have ha := cramer_amplitude_contDiffAt hH hT hc j
  have hu := (((F j).pulse_jets.smooth i).contDiffAt
    (((U.isOpen i).prod isOpen_Ioo).mem_nhds ⟨hp, ht⟩)).comp x hχ
  exact ((contDiffAt_const.mul ha).mul hm).smul hu

/-- The phase pressure is smooth where its chart map and velocity are smooth. -/
private theorem phasePressure_contDiffAt (F : PhaseConstruction U)
    (χ : ι → D → Slow × ℝ) (frequency : ι → ℝ) (u : ι → D → ℝ^3)
    (i : ι) {x : D} (hχ : ContDiffAt ℝ ∞ (χ i) x)
    (hp : (χ i x).1 ∈ U.carrier i) (ht : (χ i x).2 ∈ Ioo (0 : ℝ) 1)
    (hu : ContDiffAt ℝ ∞ (u i) x) :
    ContDiffAt ℝ ∞ (phasePressure F χ frequency u i) x := by
  have hz : ContDiffAt ℝ ∞ (phasePoint F χ i) x :=
    hχ.fst.prodMk (contDiffAt_const.mul hχ.snd)
  have hm : phasePoint F χ i x ∈ (U.slot F.V F.openV).carrier i := by
    refine ⟨hp, F.interval i ⟨mul_nonneg (F.L_pos i).le ht.1.le, ?_⟩⟩
    have hb := mul_le_mul_of_nonneg_left ht.2.le (F.L_pos i).le
    rwa [mul_one] at hb
  have hbase := F.phase.polynomial_jets U F.V F.openV F.baseF F.baseG
    F.r_pos F.one_le_M F.constants F.epsilon_ne F.radius F.slot
  have hn := ((hbase.1.smooth i).contDiffAt (((U.slot F.V F.openV).isOpen i).mem_nhds hm)).comp x hz
  have hnd :=
    ((hbase.2.1.smooth i).contDiffAt (((U.slot F.V F.openV).isOpen i).mem_nhds hm)).comp x hz
  have hs :=
    ((hbase.2.2.smooth i).contDiffAt (((U.slot F.V F.openV).isOpen i).mem_nhds hm)).comp x hz
  have hF := ((F.baseF.smooth i).contDiffAt ((U.isOpen i).mem_nhds hp)).comp x hχ.fst
  have hA := PrimaryCopyBridge.baseOperatorFamily.contDiff.contDiffAt.comp x (hF.prodMk hs)
  apply projectedPressure_contDiffAt (frequency i) hn hnd hu (hA.clm_apply hu) contDiffAt_const
  exact norm_pos_iff.mp (F.b_pos.trans_le (F.normal_range.1 i _ hm))

end PhaseLocal

/-! ## The same fixed prepared family at the closed band endpoints -/

section Prepared

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
  (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0)

/-- These are precisely the closed-reference zeroth-order bounds of the
already selected family. No new family or frequency threshold is selected. -/
structure ClosedMargins (vr vt : Plane) where
  /-- The lower bound on the determinant of the normalized covariance matrix. -/
  gap : ℝ
  /-- The bound on the entries of the scaled covariance matrix. -/
  entry : ℝ
  /-- The constant in the lower bound on the covariance weights. -/
  lower : ℝ
  /-- The normalized covariance determinant has a positive lower-bound parameter. -/
  gap_pos : 0 < gap
  /-- The scaled covariance entry bound is at least one. -/
  entry_one : 1 ≤ entry
  /-- The lower covariance-weight coefficient is positive. -/
  lower_pos : 0 < lower
  /-- The prepared covariance matrix and target satisfy the weighted zero-order inversion
  bounds. -/
  covariance : ∀ (L : PrimaryGeometryAssembly.Index W a.N) (p : Slow),
    p ∈ PositiveRepresentatives.positivePart (AlignedProfileSpectralCone.referenceSet W) →
    p ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L →
    PrimaryCovarianceBounds.ZeroOrderBounds (Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)))
      gap entry lower (PrimaryTargetBounds.movingWeight W p)
      (PrimaryTargetBounds.preparedCovariance H v a vr vt L p)
      (fun k ↦ PrimaryTargetBounds.leadingTarget v p k)

/-- The primary velocity of the prepared family, before the outer factor. -/
noncomputable def baseVelocity (hr0 : 0 < r0) (vr vt : Plane) (j : Fin 2) :
    PrimaryGeometryAssembly.Index W a.N → Native → ℝ^3 :=
  primaryVelocity (PrimaryGeometryAssembly.construction H v a hr0)
    (preparedPrefactor r0 vr vt) (SelectedSignedGeometry.pulseCoordinates H v a)
    (fun L ↦ ChartScales.epsilon F.data.h (BaseChartJets.cellBand L))
    (fun _ x k ↦ PrimaryTargetBounds.leadingTarget v x.1 k)
    (fun L x ↦ PrimaryRepresentatives.nativeMask (PrimaryGeometryAssembly.label W L).1
      (PrimaryGeometryAssembly.label W L).2 x.1) j

/-- The primary pressure of the prepared family, before the outer factor. -/
noncomputable def basePressure (hr0 : 0 < r0) (vr vt : Plane) (j : Fin 2) :
    PrimaryGeometryAssembly.Index W a.N → Native → ℂ :=
  phasePressure (PrimaryGeometryAssembly.construction H v a hr0 j)
    (SelectedSignedGeometry.pulseCoordinates H v a)
    (fun L ↦ (ChartScales.carrier F.data.h (BaseChartJets.cellBand L) : ℝ))
    (baseVelocity H v a hr0 vr vt j)

/-- The product of the outer time cutoff, the dyadic band profile and the
transverse cutoff. -/
noncomputable def outerFactor (L : PrimaryGeometryAssembly.Index W a.N) (x : Native) : ℝ :=
  pulseCutoff (SelectedSignedGeometry.pulseCoordinates H v a L x).2 *
    (SquaredPartition.dyadicProfile (nativeQ F.data.h x) * PartitionedCovariance.cutoff r0 x.2.1)

/-- The band-localized primary velocity. -/
noncomputable def bandVelocity (hr0 : 0 < r0) (vr vt : Plane) (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) (x : Native) : ℝ^3 :=
  outerFactor H v a L x • baseVelocity H v a hr0 vr vt j L x

/-- The band-localized primary pressure. -/
noncomputable def bandPressure (hr0 : 0 < r0) (vr vt : Plane) (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) (x : Native) : ℂ :=
  outerFactor H v a L x • basePressure H v a hr0 vr vt j L x

/-- The pulse coordinates of a cell are smooth. -/
private theorem coordinates_smooth (L : PrimaryGeometryAssembly.Index W a.N) :
    ContDiff ℝ ∞ (SelectedSignedGeometry.pulseCoordinates H v a L) :=
  contDiff_fst.prodMk (contDiff_snd.snd.div_const _)

/-- The outer factor is smooth. -/
private theorem outerFactor_contDiffAt (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hT : 0 < x.1.2.2) : ContDiffAt ℝ ∞ (outerFactor H v a L) x := by
  have ho := pulseCutoff_smooth.contDiffAt.comp x (coordinates_smooth H v a L).contDiffAt.snd
  have hq := SquaredPartition.dyadicProfile_smooth.contDiffAt.comp x
    (nativeQ_contDiffAt F.data.h_pos F.data.h_lt_half hT)
  have ht := (SquaredPartition.gridMask_smooth r0 0).contDiffAt.comp x contDiffAt_snd.fst
  exact ho.mul (hq.mul ht)

end Prepared

/-- The open radial window of native points between the two radial edges. -/
noncomputable def radialInterior {F : OutgoingProfile.Profile}
    (W : NominalProfile.Witness F) : Set Native :=
  WaveEdgeExtension.windowDomain WaveEdgeExtension.nativeSlowDomain
      (WaveEdgeExtension.nativeRadius F.data.h)
    (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)

/-- Coordinate bounds satisfied by every point of the radial window. -/
theorem radialInterior_spec {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {x : Native} (hx : x ∈ radialInterior W) :
    0 < x.1.2.2 ∧ 0 < x.1.1 ∧
      (BaseChartJets.normalizedCoordinates F.data.h x.1).2.1 ∈
        Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) ∧
      0 < PrimaryTargetBounds.movingWeight W x.1 := by
  have ht : 0 < x.1.2.2 := hx.1
  have ha := PrimaryTargetBounds.leftRadius_pos W
  have hr := ha.trans hx.2.1
  have hq := BaseChartJets.normalizedCoordinates_q_pos F.data.h_pos F.data.h_lt_half ht
  have hroot := Real.sqrt_pos.mpr hq
  have hR : 0 < x.1.1 := by
    have hm := mul_pos hr hroot
    simpa only [WaveEdgeExtension.nativeRadius, PrimaryTargetBounds.profileRadius,
      div_mul_cancel₀ _ hroot.ne'] using hm
  have hasq : (PrimaryTargetBounds.leftRadius W) ^ 2 / 2 = NominalConeAssembly.activeLeft W := by
    rw [PrimaryTargetBounds.leftRadius,
      Real.sq_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos W).le)]
    ring
  have hbsq : (PrimaryTargetBounds.rightRadius W) ^ 2 / 2 = NominalConeAssembly.activeRight W := by
    rw [PrimaryTargetBounds.rightRadius,
      Real.sq_sqrt (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos W).le)]
    ring
  have hsq := PrimaryTargetBounds.profileRadius_sq (F := F) ht
  have hX : (BaseChartJets.normalizedCoordinates F.data.h x.1).2.1 ∈
      Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) := by
    rw [← hsq, ← hasq, ← hbsq]
    change (PrimaryTargetBounds.leftRadius W) ^ 2 / 2 <
      (WaveEdgeExtension.nativeRadius F.data.h x) ^ 2 / 2 ∧
      (WaveEdgeExtension.nativeRadius F.data.h x) ^ 2 / 2 <
        (PrimaryTargetBounds.rightRadius W) ^ 2 / 2
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hx.2.1) (add_pos hr ha)]
    · nlinarith [mul_pos (sub_pos.mpr hx.2.2) (add_pos (hr.trans hx.2.2) hr)]
  refine ⟨ht, hR, hX, ?_⟩
  exact WeightedRadialPrimitive.zeta_pos _ _ (WeightedRadialPrimitive.logPosition_mem ha hx.2)

/-- A point of the radial window in the closed dyadic band lies in the reference set. -/
theorem reference_of_closed_band {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {x : Native} (hx : x ∈ radialInterior W) (hq : nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2) :
    x.1 ∈ PositiveRepresentatives.positivePart (AlignedProfileSpectralCone.referenceSet W) := by
  obtain ⟨ht, hR, hX, _⟩ := radialInterior_spec W hx
  have hs := SimilarityCoordinates.coordinateQ_spec
    (show 0 < 2 * F.data.h by linarith [F.data.h_pos])
    (show 2 * F.data.h < 1 by linarith [F.data.h_lt_half]) (p := (x.1.2.2, x.1.2.1)) ht
  refine ⟨subset_closure ?_, ht⟩
  refine ⟨hR.le, ht.le, nativeQ F.data.h x, hq, hs.2, ?_⟩
  have he := And.intro hX.1.le hX.2.le
  simp only [BaseChartJets.normalizedCoordinates_eq, SimilarityHomogeneity.chartX,
    SimilarityCoordinates.coordinateX, SimilarityHomogeneity.chartQ, div_div] at he
  exact he

section PreparedRegularity

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
  (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0)
  (hr0 : 0 < r0) (vr vt : Plane)
  (M : ClosedMargins H v a vr vt)

include M

/-- A cell point of the radial window in the closed band lies in the strict cone of
the prepared family. -/
private theorem prepared_strictCone (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hx : x ∈ radialInterior W) (hp : x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L)
    (hq : nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2) :
    SmoothCovariance.StrictCone
      (pulseMatrix (PrimaryGeometryAssembly.construction H v a hr0)
        (preparedPrefactor r0 vr vt) (SelectedSignedGeometry.pulseCoordinates H v a) L x)
      (fun k ↦ PrimaryTargetBounds.leadingTarget v x.1 k) := by
  have hm := M.covariance L x.1 (reference_of_closed_band W hx hq) hp
  have hc := hm.strictCone
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le
        ((PrimaryGeometryAssembly.domain W a.N).one_le_scale L)))
    M.lower_pos (radialInterior_spec W hx).2.2.2
  simp only [PrimaryTargetBounds.preparedCovariance_eq_construction H v a vr vt hr0,
    pulseMatrix, SelectedSignedGeometry.pulseCoordinates] at hc ⊢
  exact hc

/-- The base velocity is smooth on the closed band inside its cell. -/
private theorem baseVelocity_contDiffAt_closed (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hx : x ∈ radialInterior W) (hp : x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L)
    (hq : nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2)
    (hslot : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (baseVelocity H v a hr0 vr vt j L) x := by
  have hd := radialInterior_spec W hx
  have ht := (leadingTarget_contDiffAt v hd.1
    ((NominalConeAssembly.activeLeft_pos W).trans hd.2.2.1.1)).comp x contDiffAt_fst
  have htk (k : Fin 2) : ContDiffAt ℝ ∞
      (fun y : Native ↦ PrimaryTargetBounds.leadingTarget v y.1 k) x :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
        ht
  have hmask := (PrimaryRepresentatives.nativeMask_smooth (PrimaryGeometryAssembly.label W L).1
    (PrimaryGeometryAssembly.label W L).2).contDiffAt.comp x contDiffAt_fst
  exact primaryVelocity_contDiffAt (PrimaryGeometryAssembly.construction H v a hr0)
    (preparedPrefactor r0 vr vt) (fun j ↦ preparedPrefactor_jets r0 vr vt a.N j)
    (SelectedSignedGeometry.pulseCoordinates H v a)
    (fun L ↦ ChartScales.epsilon F.data.h (BaseChartJets.cellBand L))
    (fun _ x k ↦ PrimaryTargetBounds.leadingTarget v x.1 k)
    (fun L x ↦ PrimaryRepresentatives.nativeMask (PrimaryGeometryAssembly.label W L).1
      (PrimaryGeometryAssembly.label W L).2 x.1) j L
    (coordinates_smooth H v a L).contDiffAt htk hmask hp hslot
    (prepared_strictCone H v a hr0 vr vt M L hx hp hq)

/-- The base pressure is smooth on the closed band inside its cell. -/
private theorem basePressure_contDiffAt_closed (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hx : x ∈ radialInterior W) (hp : x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L)
    (hq : nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2)
    (hslot : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (basePressure H v a hr0 vr vt j L) x :=
  phasePressure_contDiffAt (PrimaryGeometryAssembly.construction H v a hr0 j)
    (SelectedSignedGeometry.pulseCoordinates H v a) _ (baseVelocity H v a hr0 vr vt j) L
    (coordinates_smooth H v a L).contDiffAt hp hslot
    (baseVelocity_contDiffAt_closed H v a hr0 vr vt M j L hx hp hq hslot)

/-- Band velocity and pressure are smooth on the closed band inside their cell. -/
private theorem band_pair_contDiffAt_closed (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hx : x ∈ radialInterior W) (hp : x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L)
    (hq : nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2)
    (hslot : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (bandVelocity H v a hr0 vr vt j L) x ∧
      ContDiffAt ℝ ∞ (bandPressure H v a hr0 vr vt j L) x := by
  have hf := outerFactor_contDiffAt H v a L (radialInterior_spec W hx).1
  exact ⟨hf.smul (baseVelocity_contDiffAt_closed H v a hr0 vr vt M j L hx hp hq hslot),
    hf.smul (basePressure_contDiffAt_closed H v a hr0 vr vt M j L hx hp hq hslot)⟩

end PreparedRegularity

section ZeroGerms

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function with zero germ is smooth there with zero tensors of every order. -/
private theorem zero_germ_jets {f : D → E} {x : D} (h : f =ᶠ[𝓝 x] fun _ ↦ 0) :
    ContDiffAt ℝ ∞ f x ∧ ∀ n, iteratedFDeriv ℝ n f x = 0 := by
  refine ⟨contDiffAt_const.congr_of_eventuallyEq h, fun n ↦ ?_⟩
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

end ZeroGerms

section PreparedGerms

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
  (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0)
  (hr0 : 0 < r0) (vr vt : Plane)

/-- The base velocity has zero germ at positive time outside its cell. -/
private theorem baseVelocity_zero_germ (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    {x : Native} (hT : 0 < x.1.2.2) (hp : x.1 ∉ (PrimaryGeometryAssembly.domain W a.N).carrier L) :
    baseVelocity H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hz := (preparedMask_zero_germ L hT hp).comp_tendsto
    (show ContinuousAt (fun y : Native ↦ y.1) x from continuousAt_fst)
  filter_upwards [hz] with y hy
  simp only [Function.comp_apply] at hy
  simp only [baseVelocity, primaryVelocity, PartitionedCovariance.amplitude,
    hy, mul_zero, zero_smul]

/-- The base pressure has zero germ at positive time outside its cell. -/
private theorem basePressure_zero_germ (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    {x : Native} (hT : 0 < x.1.2.2) (hp : x.1 ∉ (PrimaryGeometryAssembly.domain W a.N).carrier L) :
    basePressure H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [baseVelocity_zero_germ H v a hr0 vr vt j L hT hp] with y hy
  simp only [basePressure, phasePressure, ParticularWaveBounds.projectedPressure,
    TangentProjection.pressureCoefficient, hy, map_zero, inner_zero_right,
    sub_self, add_zero, zero_div, Complex.ofReal_zero, mul_zero]

/-- Band velocity and pressure have zero germ outside their cell. -/
theorem band_pair_zero_germ_cell (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hT : 0 < x.1.2.2) (hp : x.1 ∉ (PrimaryGeometryAssembly.domain W a.N).carrier L) :
    (bandVelocity H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (bandPressure H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) :=
  ⟨(baseVelocity_zero_germ H v a hr0 vr vt j L hT hp).mono fun _ hy ↦ by
      simp only [bandVelocity, hy, smul_zero],
    (basePressure_zero_germ H v a hr0 vr vt j L hT hp).mono fun _ hy ↦ by
      simp only [bandPressure, hy, smul_zero]⟩

/-- The outer factor has zero germ where the pulse time leaves `(0, 1)`. -/
private theorem factor_zero_germ_slot (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hslot : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∉ Ioo (0 : ℝ) 1) :
    outerFactor H v a L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∉ tsupport pulseCutoff := by
    intro hs
    have hb := pulseCutoff_support hs
    apply hslot
    constructor <;> linarith [hb.1, hb.2]
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (coordinates_smooth H v a L).continuous.continuousAt.snd
  filter_upwards [hz] with y hy
  simp only [Function.comp_apply, Pi.zero_apply] at hy
  simp only [outerFactor, hy, zero_mul]

/-- The outer factor has zero germ off the closed dyadic band. -/
theorem factor_zero_germ_band (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hT : 0 < x.1.2.2) (hq : nativeQ F.data.h x ∉ Icc (1 / 2 : ℝ) 2) :
    outerFactor H v a L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : nativeQ F.data.h x ∉ tsupport SquaredPartition.dyadicProfile := by
    rwa [SquaredPartition.dyadicProfile_tsupport]
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (nativeQ_contDiffAt F.data.h_pos F.data.h_lt_half hT).continuousAt
  filter_upwards [hz] with y hy
  simp only [Function.comp_apply, Pi.zero_apply] at hy
  simp only [outerFactor, hy, zero_mul, mul_zero]

include hr0 in
/-- The outer factor has zero germ outside the closed transverse window. -/
private theorem factor_zero_germ_transverse (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hu : x.2.1 ∉ Icc (-r0) r0) : outerFactor H v a L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : x.2.1 ∉ tsupport (PartitionedCovariance.cutoff r0) := by
    simpa only [PartitionedCovariance.cutoff, SquaredPartition.gridMask_tsupport r0 hr0,
      Int.cast_zero, mul_zero, zero_sub, zero_add] using hu
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (show ContinuousAt (fun y : Native ↦ y.2.1) x from continuousAt_snd.fst)
  filter_upwards [hz] with y hy
  simp only [Function.comp_apply, Pi.zero_apply] at hy
  simp only [outerFactor, hy, mul_zero]

/-- Band velocity and pressure have zero germ where the outer factor does. -/
theorem band_pair_zero_germ_factor (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hz : outerFactor H v a L =ᶠ[𝓝 x] fun _ ↦ 0) :
    (bandVelocity H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (bandPressure H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) :=
  ⟨hz.mono fun _ hy ↦ by simp only [bandVelocity, hy, zero_smul],
    hz.mono fun _ hy ↦ by simp only [bandPressure, hy, zero_smul]⟩

/-- The outer factor is flat on the band edges. -/
private theorem outerFactor_band_jets (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hT : 0 < x.1.2.2) (he : nativeQ F.data.h x = 1 / 2 ∨ nativeQ F.data.h x = 2)
    (n : ℕ) : iteratedFDeriv ℝ n (outerFactor H v a L) x = 0 := by
  have hq := nativeQ_contDiffAt F.data.h_pos F.data.h_lt_half hT
  have ho := pulseCutoff_smooth.contDiffAt.comp x (coordinates_smooth H v a L).contDiffAt.snd
  have hu := (SquaredPartition.gridMask_smooth r0 0).contDiffAt.comp x contDiffAt_snd.fst
  have hz := (dyadic_product_endpoint hq (ho.mul hu) he).2 n
  convert! hz using 1
  congr 1
  funext y
  change _ = _ * (_ * _)
  dsimp only [outerFactor, Function.comp_apply, PartitionedCovariance.cutoff]
  ring

include hr0 in
/-- The outer factor is flat on the transverse edges. -/
private theorem outerFactor_transverse_jets (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hT : 0 < x.1.2.2) (he : x.2.1 = -r0 ∨ x.2.1 = r0)
    (n : ℕ) : iteratedFDeriv ℝ n (outerFactor H v a L) x = 0 := by
  have ho := pulseCutoff_smooth.contDiffAt.comp x (coordinates_smooth H v a L).contDiffAt.snd
  have hq := SquaredPartition.dyadicProfile_smooth.contDiffAt.comp x
    (nativeQ_contDiffAt F.data.h_pos F.data.h_lt_half hT)
  have hu := (SquaredPartition.gridMask_smooth r0 0).contDiffAt.comp x contDiffAt_snd.fst
  have hflat : ∀ k, iteratedFDeriv ℝ k (fun y : Native ↦ PartitionedCovariance.cutoff r0 y.2.1) x =
      0 := by
    intro k
    apply flat_comp_jets (SquaredPartition.gridMask_smooth r0 0) contDiffAt_snd.fst
    intro m
    rcases he with he | he
    · rw [he]; exact (transverse_endpoint_jets hr0 m).1
    · rw [he]; exact (transverse_endpoint_jets hr0 m).2
  have hz := flat_smul_jets hu (ho.mul hq) hflat n
  convert! hz using 1
  congr 1
  funext y
  change _ = _ * (_ * _)
  dsimp only [outerFactor, Function.comp_apply, PartitionedCovariance.cutoff]
  ring

end PreparedGerms

section FullBandRegularity

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
  (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0)
  (hr0 : 0 < r0) (vr vt : Plane)
  (M : ClosedMargins H v a vr vt)

/-- At a point of the radial window, either the point lies in the cell, the open pulse
slot and the closed dyadic band, or band velocity and pressure have zero germ there. -/
private theorem band_pair_closed_or_zero_germ (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    {x : Native} (hx : x ∈ radialInterior W) :
    (x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L ∧
      (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∈ Ioo (0 : ℝ) 1 ∧
      nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2) ∨
    ((bandVelocity H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (bandPressure H v a hr0 vr vt j L =ᶠ[𝓝 x] fun _ ↦ 0)) := by
  by_cases hp : x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L
  · by_cases ht : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∈ Ioo (0 : ℝ) 1
    · by_cases hq : nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2
      · exact Or.inl ⟨hp, ht, hq⟩
      · exact Or.inr (band_pair_zero_germ_factor H v a hr0 vr vt j L
          (factor_zero_germ_band H v a L hx.1 hq))
    · exact Or.inr (band_pair_zero_germ_factor H v a hr0 vr vt j L
        (factor_zero_germ_slot H v a L ht))
  · exact Or.inr (band_pair_zero_germ_cell H v a hr0 vr vt j L hx.1 hp)

include M

/-- Band velocity and pressure are smooth on the whole radial window. -/
private theorem band_pair_contDiffAt (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    {x : Native} (hx : x ∈ radialInterior W) :
    ContDiffAt ℝ ∞ (bandVelocity H v a hr0 vr vt j L) x ∧
      ContDiffAt ℝ ∞ (bandPressure H v a hr0 vr vt j L) x := by
  rcases band_pair_closed_or_zero_germ H v a hr0 vr vt j L hx with ⟨hp, ht, hq⟩ | hz
  · exact band_pair_contDiffAt_closed H v a hr0 vr vt M j L hx hp hq ht
  · exact ⟨(zero_germ_jets hz.1).1, (zero_germ_jets hz.2).1⟩

/-- On a band edge inside the cell, all tensors of band velocity and pressure
vanish. -/
private theorem band_pair_edge_jets_closed (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hx : x ∈ radialInterior W) (hp : x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L)
    (hq : nativeQ F.data.h x ∈ Icc (1 / 2 : ℝ) 2)
    (hslot : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∈ Ioo (0 : ℝ) 1)
    (he : (nativeQ F.data.h x = 1 / 2 ∨ nativeQ F.data.h x = 2) ∨ (x.2.1 = -r0 ∨ x.2.1 = r0))
    (n : ℕ) : iteratedFDeriv ℝ n (bandVelocity H v a hr0 vr vt j L) x = 0 ∧
      iteratedFDeriv ℝ n (bandPressure H v a hr0 vr vt j L) x = 0 := by
  have hflat : ∀ m, iteratedFDeriv ℝ m (outerFactor H v a L) x = 0 := by
    rcases he with hq | hu
    · exact outerFactor_band_jets H v a L hx.1 hq
    · exact outerFactor_transverse_jets H v a hr0 L hx.1 hu
  have hf := outerFactor_contDiffAt H v a L hx.1
  exact ⟨flat_smul_jets hf (baseVelocity_contDiffAt_closed H v a hr0 vr vt M j L hx hp hq hslot)
      hflat n,
    flat_smul_jets hf (basePressure_contDiffAt_closed H v a hr0 vr vt M j L hx hp hq hslot) hflat n⟩

end FullBandRegularity

section NativeCoverage

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
  (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0)
  (hr0 : 0 < r0) (vr vt : Plane)

/-- A cell point of the open band and transverse window lies in the native domain. -/
private theorem native_mem_of_data (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hx : x ∈ radialInterior W) (hp : x.1 ∈ (PrimaryGeometryAssembly.domain W a.N).carrier L)
    (hq : nativeQ F.data.h x ∈ Ioo (1 / 2 : ℝ) 2) (hu : x.2.1 ∈ Ioo (-r0) r0)
    (hslot : (SelectedSignedGeometry.pulseCoordinates H v a L x).2 ∈ Ioo (0 : ℝ) 1) :
    x ∈ (SelectedSignedGeometry.nativeDomain H v a).carrier L := by
  have hr0 : 0 < r0 := by linarith [hu.1, hu.2]
  have hL : 0 < ChartScales.slotLength r0 F.data.h (BaseChartJets.cellBand L) :=
    div_pos (mul_pos (by norm_num) hr0) (ChartScales.timeCoefficient_pos _ _)
  have hv : x.2.2 ∈ Ioo 0 (ChartScales.slotLength r0 F.data.h (BaseChartJets.cellBand L)) :=
    ⟨by simpa only [zero_mul] using (lt_div_iff₀ hL).mp hslot.1,
      (div_lt_one hL).mp hslot.2⟩
  exact ⟨⟨hp, (BaseContextAssembly.nativeStrip_mem W _ _).mpr ⟨⟨hx.1, hq⟩, hx.2⟩⟩, hu, hv⟩

/-- Off the native domain, band velocity and pressure have zero tensors on the
radial window. -/
private theorem band_pair_zero_jets_off_native (M : ClosedMargins H v a vr vt)
    (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N) {x : Native}
    (hx : x ∈ radialInterior W)
    (hn : x ∉ (SelectedSignedGeometry.nativeDomain H v a).carrier L) (n : ℕ) :
    iteratedFDeriv ℝ n (bandVelocity H v a hr0 vr vt j L) x = 0 ∧
      iteratedFDeriv ℝ n (bandPressure H v a hr0 vr vt j L) x = 0 := by
  have hend {c d y : ℝ} (h1 : y ∈ Icc c d) (h2 : y ∉ Ioo c d) : y = c ∨ y = d := by grind
  rcases band_pair_closed_or_zero_germ H v a hr0 vr vt j L hx with ⟨hp, ht, hq⟩ | hz
  · by_cases hu : x.2.1 ∈ Icc (-r0) r0
    · refine band_pair_edge_jets_closed H v a hr0 vr vt M j L hx hp hq ht ?_ n
      by_cases hqi : nativeQ F.data.h x ∈ Ioo (1 / 2 : ℝ) 2
      · exact Or.inr (hend hu fun hui ↦ hn (native_mem_of_data H v a L hx hp hqi hui ht))
      · exact Or.inl (hend hq hqi)
    · have hz := band_pair_zero_germ_factor H v a hr0 vr vt j L
        (factor_zero_germ_transverse H v a hr0 L hu)
      exact ⟨(zero_germ_jets hz.1).2 n, (zero_germ_jets hz.2).2 n⟩
  · exact ⟨(zero_germ_jets hz.1).2 n, (zero_germ_jets hz.2).2 n⟩

/-- The full open radial domain, preserving the original native growth
function exactly and adding the flat band/transverse boundary points. -/
noncomputable def radialDomain : JetDomain (PrimaryGeometryAssembly.Index W a.N) Native where
  scale := (SelectedSignedGeometry.nativeDomain H v a).scale
  carrier := fun _ ↦ radialInterior W
  isOpen := fun _ ↦ WaveEdgeExtension.windowDomain_open WaveEdgeExtension.nativeSlowDomain_open
    (WaveEdgeExtension.nativeRadius_smooth F.data.h_pos F.data.h_lt_half).continuousOn _ _
  one_le_scale := (SelectedSignedGeometry.nativeDomain H v a).one_le_scale
  growth := (SelectedSignedGeometry.nativeDomain H v a).growth
  scale_le_growth L _ _ :=
    (le_max_right 1 (ChartScales.S (BaseChartJets.cellBand L))).trans
      ((BaseContextAssembly.nativeStrip W
        (SelectedSignedGeometry.standardSlowRegion F.data.h_pos F.data.h_lt_half)).slow_le_growth _
            _)

/-- The radial domain keeps the native growth function. -/
theorem radialDomain_growth (L : PrimaryGeometryAssembly.Index W a.N) (x : Native) :
    (radialDomain H v a).growth L x = BaseContextAssembly.slowScale (BaseChartJets.cellBand L) *
      WaveEdgeExtension.edgeGrowth (WaveEdgeExtension.nativeRadius F.data.h)
        (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) x := by
  change BaseContextAssembly.slowScale (BaseChartJets.cellBand L) *
    max 1 ((BaseContextAssembly.nativeStrip W
      (SelectedSignedGeometry.standardSlowRegion F.data.h_pos F.data.h_lt_half)).delta
        (BaseContextAssembly.insertSlow x.1))⁻¹ = _
  unfold WaveEdgeExtension.edgeGrowth WaveEdgeExtension.logCoordinate WaveEdgeExtension.nativeRadius
    PrimaryTargetBounds.profileRadius
  rw [BaseChartJets.normalizedCoordinates_eq]
  rfl

end NativeCoverage

section UniformExtension

variable {ι : Type*} {D : Type} {E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flat boundary points, unlike zero germs, can be covered by their
proved local smoothness and exact zero tensors. Uniform constants are unchanged. -/
private theorem NativeJets.on_flat_cover {V V' : JetDomain ι D} {w : ι → D → ℝ} {f : ι → D → E}
    (hf : NativeJets V w f)
    (hcover : ∀ i x, x ∈ V'.carrier i → x ∈ V.carrier i ∨
      (ContDiffAt ℝ ∞ (f i) x ∧ ∀ n, iteratedFDeriv ℝ n (f i) x = 0))
    (hw : ∀ i x, x ∈ V'.carrier i → 0 ≤ w i x)
    (hG : ∀ i x, x ∈ V'.carrier i → x ∈ V.carrier i → V.growth i x ≤ V'.growth i x) :
    NativeJets V' w f := by
  refine ⟨hw, ?_, ?_⟩
  · intro i x hx
    rcases hcover i x hx with hi | hz
    · exact ((hf.smooth i).contDiffAt ((V.isOpen i).mem_nhds hi)).contDiffWithinAt
    · exact hz.1.contDiffWithinAt
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bound m
    refine ⟨C, hC, p, ?_⟩
    intro i x hx j hj
    rcases hcover i x hx with hi | hz
    · exact (hb i x hi j hj).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans (V.one_le_growth i hi)) (hG i x hx hi) p)
          (zero_le_one.trans hC)) (hw i x hx))
    · rw [hz.2 j, norm_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hC)
        (pow_nonneg (zero_le_one.trans (V'.one_le_growth i hx)) _)) (hw i x hx)

end UniformExtension

/-! ## Uniform bounds and the final radial attachment -/

section Attachment

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
  (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0)
  (hr0 : 0 < r0) (vr vt : Plane)

/-- The pulse envelope of the prepared family. -/
noncomputable def envelope (j : Fin 2) : PrimaryGeometryAssembly.Index W a.N → Native → ℝ :=
  pulseEnvelope (PrimaryGeometryAssembly.construction H v a hr0)
    (SelectedSignedGeometry.pulseCoordinates H v a) j

/-- The velocity weight `√ε √ω P`, with `ω` the moving flat weight. -/
noncomputable def velocityWeight (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    (x : Native) : ℝ :=
  Real.sqrt (ChartScales.epsilon F.data.h (BaseChartJets.cellBand L)) *
    Real.sqrt (PrimaryTargetBounds.movingWeight W x.1) * envelope H v a hr0 j L x

/-- The pressure weight `ε √ω P`. -/
noncomputable def pressureWeight (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    (x : Native) : ℝ :=
  ChartScales.epsilon F.data.h (BaseChartJets.cellBand L) *
    Real.sqrt (PrimaryTargetBounds.movingWeight W x.1) * envelope H v a hr0 j L x

/-- Native jet bounds of the band velocity extend to the radial domain. -/
theorem bandVelocity_radial_jets (M : ClosedMargins H v a vr vt) (j : Fin 2)
    (hu : NativeJets (SelectedSignedGeometry.nativeDomain H v a) (velocityWeight H v a hr0 j)
      (bandVelocity H v a hr0 vr vt j)) :
    NativeJets (radialDomain H v a) (velocityWeight H v a hr0 j)
      (bandVelocity H v a hr0 vr vt j) := by
  apply NativeJets.on_flat_cover (V' := radialDomain H v a) hu _ (fun _ _ _ ↦ mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (referenceP_pos _ _ _ _).le)
    (fun _ _ _ _ ↦ le_rfl)
  intro L x hx
  by_cases hi : x ∈ (SelectedSignedGeometry.nativeDomain H v a).carrier L
  · exact Or.inl hi
  · exact Or.inr ⟨(band_pair_contDiffAt H v a hr0 vr vt M j L hx).1,
      fun n ↦ (band_pair_zero_jets_off_native H v a hr0 vr vt M j L hx hi n).1⟩

/-- Native jet bounds of the band pressure extend to the radial domain. -/
theorem bandPressure_radial_jets (M : ClosedMargins H v a vr vt) (j : Fin 2)
    (hp : NativeJets (SelectedSignedGeometry.nativeDomain H v a) (pressureWeight H v a hr0 j)
      (bandPressure H v a hr0 vr vt j)) :
    NativeJets (radialDomain H v a) (pressureWeight H v a hr0 j)
      (bandPressure H v a hr0 vr vt j) := by
  apply NativeJets.on_flat_cover (V' := radialDomain H v a) hp _ (fun _ _ _ ↦ mul_nonneg
    (mul_nonneg (ChartScales.epsilon_pos _ _).le (Real.sqrt_nonneg _)) (referenceP_pos _ _ _ _).le)
    (fun _ _ _ _ ↦ le_rfl)
  intro L x hx
  by_cases hi : x ∈ (SelectedSignedGeometry.nativeDomain H v a).carrier L
  · exact Or.inl hi
  · exact Or.inr ⟨(band_pair_contDiffAt H v a hr0 vr vt M j L hx).2,
      fun n ↦ (band_pair_zero_jets_off_native H v a hr0 vr vt M j L hx hi n).2⟩

/-- After filling the flat band boundary, the radial attachment theorem
applies at both radial edges, including their intersections with band edges. -/
private theorem band_pair_native_regular (M : ClosedMargins H v a vr vt) (j : Fin 2)
    (hu : NativeJets (SelectedSignedGeometry.nativeDomain H v a) (velocityWeight H v a hr0 j)
      (bandVelocity H v a hr0 vr vt j))
    (hp : NativeJets (SelectedSignedGeometry.nativeDomain H v a) (pressureWeight H v a hr0 j)
      (bandPressure H v a hr0 vr vt j)) :
    ∀ L, WaveEdgeExtension.NativeRegularity W (bandVelocity H v a hr0 vr vt j L) ∧
      WaveEdgeExtension.NativeRegularity W (bandPressure H v a hr0 vr vt j L) := by
  have henv := WaveEdgeExtension.pulseEnvelope_continuousOn
    (PrimaryGeometryAssembly.construction H v a hr0) (SelectedSignedGeometry.pulseCoordinates H v a)
    (fun L ↦ (coordinates_smooth H v a L).continuous.continuousOn.snd) j
  have henv0 : ∀ L x, x ∈ WaveEdgeExtension.nativeSlowDomain → 0 ≤ envelope H v a hr0 j L x :=
    fun _ _ _ ↦ (referenceP_pos _ _ _ _).le
  have hG : ∀ L x, x ∈ radialInterior W → (radialDomain H v a).growth L x ≤
      BaseContextAssembly.slowScale (BaseChartJets.cellBand L) *
        WaveEdgeExtension.edgeGrowth (WaveEdgeExtension.nativeRadius F.data.h)
          (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) x ^ 1 := by
    intro L x _
    rw [pow_one, radialDomain_growth]
  have hu' := WaveEdgeExtension.NativeJets.native_zero_extension W
    (bandVelocity_radial_jets H v a hr0 vr vt M j hu)
    (fun L ↦ Real.sqrt_nonneg (ChartScales.epsilon F.data.h (BaseChartJets.cellBand L)))
    (fun L ↦ BaseContextAssembly.one_le_slowScale (BaseChartJets.cellBand L)) henv henv0
    (fun _ ↦ Subset.rfl) 1 hG
  have hp' := WaveEdgeExtension.NativeJets.native_zero_extension W
    (bandPressure_radial_jets H v a hr0 vr vt M j hp)
    (fun L ↦ (ChartScales.epsilon_pos F.data.h (BaseChartJets.cellBand L)).le)
    (fun L ↦ BaseContextAssembly.one_le_slowScale (BaseChartJets.cellBand L)) henv henv0
    (fun _ ↦ Subset.rfl) 1 hG
  exact fun L ↦ ⟨⟨hu' L⟩, ⟨hp' L⟩⟩

/-- The band velocity before the outer time cutoff. -/
noncomputable def preOuterVelocity (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    (x : Native) : ℝ^3 :=
  (SquaredPartition.dyadicProfile (nativeQ F.data.h x) * PartitionedCovariance.cutoff r0 x.2.1) •
    baseVelocity H v a hr0 vr vt j L x

/-- The band pressure before the outer time cutoff. -/
noncomputable def preOuterPressure (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N)
    (x : Native) : ℂ :=
  (SquaredPartition.dyadicProfile (nativeQ F.data.h x) * PartitionedCovariance.cutoff r0 x.2.1) •
    basePressure H v a hr0 vr vt j L x

/-- The pre-outer pressure is the phase pressure of the localized velocity. -/
theorem preOuterPressure_eq_phasePressure (j : Fin 2)
    (L : PrimaryGeometryAssembly.Index W a.N) (x : Native) :
    preOuterPressure H v a hr0 vr vt j L x =
      phasePressure (PrimaryGeometryAssembly.construction H v a hr0 j)
        (SelectedSignedGeometry.pulseCoordinates H v a)
        (fun L ↦ (ChartScales.carrier F.data.h (BaseChartJets.cellBand L) : ℝ))
        (preOuterVelocity H v a hr0 vr vt j) L x :=
  (phasePressure_smul _ _ _
    (fun _ y ↦ SquaredPartition.dyadicProfile (nativeQ F.data.h y) *
        PartitionedCovariance.cutoff r0 y.2.1)
    (baseVelocity H v a hr0 vr vt j) L x).symm

/-- The band velocity is the outer cutoff times the pre-outer velocity. -/
theorem bandVelocity_eq_outer (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N) (x : Native) :
    bandVelocity H v a hr0 vr vt j L x =
      pulseCutoff (SelectedSignedGeometry.pulseCoordinates H v a L x).2 •
        preOuterVelocity H v a hr0 vr vt j L x := by
  simp only [bandVelocity, outerFactor, preOuterVelocity, smul_smul]

/-- The band pressure is the outer cutoff times the pre-outer pressure. -/
theorem bandPressure_eq_outer (j : Fin 2) (L : PrimaryGeometryAssembly.Index W a.N) (x : Native) :
    bandPressure H v a hr0 vr vt j L x =
      pulseCutoff (SelectedSignedGeometry.pulseCoordinates H v a L x).2 •
        preOuterPressure H v a hr0 vr vt j L x := by
  simp only [bandPressure, outerFactor, preOuterPressure, smul_smul]

/-- The outer time cutoff has polynomial jets on the native domain. -/
theorem pulseCutoff_native_polynomial :
    PolynomialJets (SelectedSignedGeometry.nativeDomain H v a).toDomain
      (fun L x ↦ pulseCutoff (SelectedSignedGeometry.pulseCoordinates H v a L x).2) := by
  rcases le_or_gt r0 0 with hr0 | hr0
  · -- Every carrier lies over the radial window `(-r₀, r₀)`, which is empty.
    refine (PolynomialJets.const_fixed (0 : ℝ)).congr fun L x hx ↦ ?_
    exact absurd (hx.2.1.1.trans hx.2.1.2) (not_lt.mpr (by linarith))
  let c := SelectedSignedGeometry.preparedChart H v a hr0
  have hτ := c.coordinate_jets.clm (ContinuousLinearMap.snd ℝ Slow ℝ)
  apply hτ.compact_comp isOpen_univ pulseCutoff_smooth.contDiffOn
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) (subset_univ _)
  intro L x hx
  exact ⟨(c.maps L x hx).2.1.le, (c.maps L x hx).2.2.le⟩

/-- The endpoint consumed by the initialization: only the already
proved raw interior jet estimates and the fixed family's closed margins enter.
The outer time cutoff and all boundary regularity are derived here. -/
theorem band_pair_native_regular_of_raw_jets (M : ClosedMargins H v a vr vt) (j : Fin 2)
    (hu : NativeJets (SelectedSignedGeometry.nativeDomain H v a) (velocityWeight H v a hr0 j)
      (preOuterVelocity H v a hr0 vr vt j))
    (hp : NativeJets (SelectedSignedGeometry.nativeDomain H v a) (pressureWeight H v a hr0 j)
      (preOuterPressure H v a hr0 vr vt j)) :
    ∀ L, WaveEdgeExtension.NativeRegularity W (bandVelocity H v a hr0 vr vt j L) ∧
      WaveEdgeExtension.NativeRegularity W (bandPressure H v a hr0 vr vt j L) := by
  apply band_pair_native_regular H v a hr0 vr vt M j
  · exact (hu.polynomial_smul (pulseCutoff_native_polynomial H v a)).congr
      (fun L x _ ↦ (bandVelocity_eq_outer H v a hr0 vr vt j L x).symm)
  · exact (hp.polynomial_smul (pulseCutoff_native_polynomial H v a)).congr
      (fun L x _ ↦ (bandPressure_eq_outer H v a hr0 vr vt j L x).symm)

end Attachment

end NavierStokes.NativeBandExtension
