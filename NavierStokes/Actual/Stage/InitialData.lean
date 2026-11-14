/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Stage.InitialPrimaryFields

/-!
# The initial primary fields as finite label sums

The initial state of the correction scheme (Proposition 9.5) starts from the curls of the
primary potentials. The global potential `potential B N0` and pressure `pressure B N0` are
periodized sums over all copies of all primary labels. On each band `n` they equal the finite sums
over the active labels `SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n`.

The identity holds at every preterminal point whose band graph has its slow coordinate in the
standard region, and holds as a germ, so the spatial curl can be taken term by term. In the band
charts this gives the normalized velocity and pressure of the primary aggregate, which is how the
initial state enters the chart equations.

## Main definitions

* `primaryIndex`: the wave index of a primary label.

## Main results

* `velocity_chart_slow`, `pressure_chart_slow`: the band-chart velocity and pressure, from the
  finite active sums of the potential, its curl and the pressure.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.5: the initial fields from the curls of the primary potentials, as finite
  label sums.
-/

open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.InitialPhysicalData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization SelectedPrimaryBounds
open scoped Topology ContDiff BigOperators

attribute [local instance] Classical.propDecidable

section FiniteAggregation

variable {B N0 : ℕ}

/-- The wave index of a primary label and sign: its band label with harmonic `1`. -/
noncomputable def primaryIndex (l : SelectedPrimary.Label B N0 × Fin 2) :
    PhysicalWaveSum.WaveIndex 1 := positiveIndex (l.2, l.1)

/-- Distinct primary labels have distinct wave indices. -/
private theorem primaryIndex_injective : Injective (primaryIndex (B := B) (N0 := N0)) := by
  intro l l' h
  have he : bandLabel (l.2, l.1) = bandLabel (l'.2, l'.1) := congrArg Prod.fst h
  have hh := bandLabel_injective he
  exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)

/-- A wave index with the band label of `l` and harmonic `1` is the primary index of `l`. -/
private theorem eq_primaryIndex_of_data (l : SignedLabel B N0) (I : PhysicalWaveSum.WaveIndex 1)
    (hl : bandLabel l = I.1) (hi : I.2.val = 1) : primaryIndex (l.2, l.1) = I := by
  apply Prod.ext hl
  apply Subtype.ext
  exact hi.symm

/-- If a periodized copy family is nonzero at a point, one of its copies is nonzero there. -/
private theorem periodized_nonzero_copy {H : ℕ} {K : Type*} (f : PhysicalCopyBounds.CopyFamily H K)
    (a h r0 : ℝ) (I : PhysicalWaveSum.WaveIndex H) (w : ProblemStatement.SpaceTime)
    (hn : f.periodized a h r0 I w ≠ 0) : ∃ k, f.term a h r0 I k w ≠ 0 := by
  by_contra! hz
  apply hn
  simp only [PhysicalCopyBounds.CopyFamily.periodized, hz, tsum_zero]

/-- The `i`-th Cartesian component of a vector copy sum is the real part of the `i`-th scalar
sum. -/
private theorem vectorSum_apply {H : ℕ} {K : Type*} (f : Fin 3 → PhysicalCopyBounds.CopyFamily H K)
    (a h r0 : ℝ) (w : ProblemStatement.SpaceTime) (i : Fin 3) :
    PhysicalCopyBounds.vectorSum f a h r0 w i = ((f i).sum a h r0 w).re := by
  unfold PhysicalCopyBounds.vectorSum
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [PhysicalWaveSum.realCoordinate_apply,
    ProblemStatement.coordinateVector]

end FiniteAggregation

section FullSlowDomain

/-- The similarity variable `X` of a preterminal point is `r² / 2`, where `r` is the profile
radius of the slow coordinates of its band graph. -/
private theorem physicalX_eq_profileRadius_sq (n d : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal) :
    physicalX w = (PrimaryTargetBounds.profileRadius SelectedPrimary.h
      (BaseContextAssembly.slowCoordinates
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w))) ^ 2 / 2 := by
  let x := PhysicalMeanJetBounds.graph SelectedPrimary.h n d w
  have hq : 0 < SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1 := by
    change 0 < SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h)
      (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).2.1
    rw [PhysicalMeanJetBounds.graph_q_eq SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half n d hw]
    exact div_pos (PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half hw) (ChartScales.Q_pos n)
  have hprofile : PrimaryTargetBounds.profileRadius SelectedPrimary.h
      (BaseContextAssembly.slowCoordinates x) =
      x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1) := by
    rw [PrimaryTargetBounds.profileRadius, BaseChartJets.normalizedCoordinates_eq]
    rfl
  change physicalX w = (PrimaryTargetBounds.profileRadius SelectedPrimary.h
    (BaseContextAssembly.slowCoordinates x)) ^ 2 / 2
  rw [hprofile]
  unfold physicalX
  rw [← physicalPosition_graph n d w, ← physicalScale_graph n d hw]
  change (Real.sqrt (ChartScales.Q n) * x.1) ^ 2 /
    (2 * (ChartScales.Q n * SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1)) = _
  rw [mul_pow, Real.sq_sqrt (ChartScales.Q_pos n).le, div_pow, Real.sq_sqrt hq.le]
  field_simp [(ChartScales.Q_pos n).ne', hq.ne']

/-- A band-graph point whose slow coordinate lies in the standard region and whose `X` lies
in the active interval `(X_left, X_right)` belongs to the strip domain. -/
private theorem graph_mem_strip_of_activeX (n d : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hs : (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).2.1 ∈
      SelectedPrimary.standardRegion.carrier)
    (hX : physicalX w ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
      (NominalConeAssembly.activeRight SelectedPrimary.nominal)) :
    PhysicalMeanJetBounds.graph SelectedPrimary.h n d w ∈ SelectedPrimaryBounds.strip.domain := by
  let x := PhysicalMeanJetBounds.graph SelectedPrimary.h n d w
  let r := PrimaryTargetBounds.profileRadius SelectedPrimary.h
    (BaseContextAssembly.slowCoordinates x)
  have hr : 0 ≤ r := by
    apply div_nonneg
    · change 0 ≤ (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).1
      rw [PhysicalMeanJetBounds.graph_radius]
      exact PolarCharts.radius_nonneg _
    · exact Real.sqrt_nonneg _
  have he : physicalX w = r ^ 2 / 2 := physicalX_eq_profileRadius_sq n d hw
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  have hb := PrimaryTargetBounds.rightRadius_pos SelectedPrimary.nominal
  have ha2 : (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal) ^ 2 =
      2 * NominalConeAssembly.activeLeft SelectedPrimary.nominal := by
    rw [PrimaryTargetBounds.leftRadius, Real.sq_sqrt]
    exact mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal).le
  have hb2 : (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ^ 2 =
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal := by
    rw [PrimaryTargetBounds.rightRadius, Real.sq_sqrt]
    exact mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le
  have hlo : PrimaryTargetBounds.leftRadius SelectedPrimary.nominal < r := by
    apply (sq_lt_sq₀ ha.le hr).mp
    rw [ha2]
    rw [he] at hX
    linarith [hX.1]
  have hhi : r < PrimaryTargetBounds.rightRadius SelectedPrimary.nominal := by
    apply (sq_lt_sq₀ hr hb.le).mp
    rw [hb2]
    rw [he] at hX
    linarith [hX.2]
  exact (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
    SelectedPrimary.standardRegion x).mpr
    ⟨hs, hlo, hhi⟩

variable {B N0 : ℕ}

/-- If every nonzero index of a copy family comes from a primary label, with `X` in the active
interval and support in the label region, then at a preterminal point whose band graph has
slow coordinate in the standard region the family sum equals the finite sum over the active
labels of band `n`. -/
private theorem periodized_sum_eq_active (f : PhysicalCopyBounds.CopyFamily 1 Frequency)
    (hdata : ∀ I w, w ∈ PhysicalWaveSum.preterminal →
      f.periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius I w ≠ 0 →
      ∃ l : SelectedPrimary.Label B N0 × Fin 2, primaryIndex l = I ∧
        physicalX w ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
          (NominalConeAssembly.activeRight SelectedPrimary.nominal))
    (hsupport : ∀ I w, w ∈ PhysicalWaveSum.preterminal →
      f.periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius I w ≠ 0 →
      PhysicalWaveSum.physicalParams SelectedPrimary.h w ∈
        PhysicalWaveSum.labelRegion (CoordinateAlgebra.D SelectedPrimary.h) I.1.val)
    (n d : ℕ) (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal)
    (hs : (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).2.1 ∈
      SelectedPrimary.standardRegion.carrier) :
    f.sum innerRadius SelectedPrimary.h SelectedPrimary.slots.radius w =
      ∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
        f.periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius
          (primaryIndex l) w := by
  classical
  calc
    _ = ∑ I ∈
      (SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n).image primaryIndex,
        f.periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius I w := by
      apply finsum_eq_sum_of_support_subset
      intro I hI
      obtain ⟨l, hl, hX⟩ := hdata I w hw hI
      refine Finset.mem_image.mpr ⟨l, ?_, hl⟩
      have hm := hsupport I w hw hI
      rw [← hl] at hm
      change (PhysicalWaveSum.physicalQ SelectedPrimary.h w,
        PhysicalWaveSum.physicalPosition w) ∈ _ at hm
      rw [← physicalScale_graph n d hw, ← physicalPosition_graph n d w] at hm
      exact SelectedPrimary.activeLabels_cover n
        (graph_mem_strip_of_activeX n d hw hs hX) l.1 l.2 hm
    _ = _ := Finset.sum_image (fun l _ l' _ he ↦ primaryIndex_injective he)

/-- The global primary potential equals the finite sum of Cartesian primary potentials over
the active labels of band `n`, wherever the band graph has slow coordinate in the
standard region, including both radial edges of the strip. -/
private theorem potential_eq_active_slow (n d : ℕ) (w : ProblemStatement.SpaceTime)
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hs : (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).2.1 ∈
      SelectedPrimary.standardRegion.carrier) :
    potential B N0 w =
      ∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
        SelectedPrimaryCoherence.cartesianPotential l.2 l.1 w := by
  ext i
  change PhysicalCopyBounds.vectorSum (potentialFamily B N0) innerRadius SelectedPrimary.h
    SelectedPrimary.slots.radius w i = _
  rw [vectorSum_apply, periodized_sum_eq_active _ (fun I w hw hn ↦ by
    obtain ⟨k, hk⟩ := periodized_nonzero_copy _ _ _ _ _ _ hn
    obtain ⟨l, hl, hi, _, hn⟩ := potential_amplitude_data i k I _
      (PhysicalWaveSum.globalWave_ne_zero_amp hk)
    exact ⟨(l.2, l.1), eq_primaryIndex_of_data l I hl hi, cut_pair_physicalX l
      I.1 k w hw (Or.inl hn)⟩)
    (potential_support B N0 i).periodized_support n d w hw hs]
  change Complex.reCLM (∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
    (potentialFamily B N0 i).periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius
      (primaryIndex l) w) =
    AxisymmetricFields.projection i
      (∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
      SelectedPrimaryCoherence.cartesianPotential l.2 l.1 w)
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact potential_periodized_eq (l.2, l.1) i w hw

/-- The spatial curl of the global primary potential is the finite sum of the primary
Cartesian velocities over the active labels. -/
private theorem curl_eq_active_slow (n d : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hs : (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).2.1 ∈
      SelectedPrimary.standardRegion.carrier) :
    SpatialCurl.spatialCurl (potential B N0) w =
      ∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
        SelectedPrimaryCoherence.cartesianVelocity l.2 l.1 w := by
  have hn : ∀ᶠ z in 𝓝 w,
      (PhysicalMeanJetBounds.graph SelectedPrimary.h n d z).2.1 ∈
        SelectedPrimary.standardRegion.carrier :=
    (PhysicalMeanJetBounds.graph_slow_continuous SelectedPrimary.h n d).continuousAt
      (SelectedPrimary.standardRegion.isOpen.mem_nhds hs)
  have hg : potential B N0 =ᶠ[𝓝 w] fun z ↦
      ∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
        SelectedPrimaryCoherence.cartesianPotential l.2 l.1 z := by
    filter_upwards [PhysicalWaveSum.preterminal_open.mem_nhds hw, hn] with z hzt hzs
    exact potential_eq_active_slow n d z hzt hzs
  rw [SpatialCurl.spatialCurl_eq_of_eventuallyEq hg]
  exact PhysicalParticularWave.spatialCurl_finset_sum _ _ fun l _ ↦
    ((SelectedPrimaryCoherence.cartesianPotential_smooth l.2 l.1).contDiffAt
      (PhysicalWaveSum.preterminal_open.mem_nhds hw)).differentiableAt (by simp)

/-- The global primary pressure, in cylindrical coordinates, is the finite sum of the primary
physical pressures over the active labels. -/
private theorem pressure_eq_active_slow (n d : ℕ) (z : ProblemStatement.SpaceTime)
    (ht : z.1 < 1) (hr : 0 < z.2 0)
    (hs : (PhysicalMeanJetBounds.graph SelectedPrimary.h n d
      (z.1, CylindricalResidual.chart z.2)).2.1 ∈ SelectedPrimary.standardRegion.carrier) :
    pressure B N0 (z.1, CylindricalResidual.chart z.2) =
      ∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
        SelectedPrimaryCoherence.physicalPressure l.2 l.1 z := by
  change Complex.reCLM ((pressureFamily B N0).sum innerRadius SelectedPrimary.h
    SelectedPrimary.slots.radius (z.1, CylindricalResidual.chart z.2)) = _
  rw [periodized_sum_eq_active _ (fun I w hw hn ↦ by
    obtain ⟨k, hk⟩ := periodized_nonzero_copy _ _ _ _ _ _ hn
    obtain ⟨l, hl, hi, _, hn⟩ := pressure_amplitude_data k I _
      (PhysicalWaveSum.globalWave_ne_zero_amp hk)
    exact ⟨(l.2, l.1), eq_primaryIndex_of_data l I hl hi, cut_pair_physicalX l
      I.1 k w hw (Or.inr hn)⟩)
    (pressure_support B N0).periodized_support n d (z.1, CylindricalResidual.chart z.2) ht hs,
    map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact pressure_periodized_eq (l.2, l.1) z ht hr

/-- Chart form of the initial velocity: the sum of the band-`n` velocities of the active
primary pieces, at the chart point of `z`, equals `Q_n^A` times the curl of the global
potential in the rotating frame. -/
theorem velocity_chart_slow (n d : ℕ) (z : ProblemStatement.SpaceTime)
    (ht : z.1 < 1) (hr : 0 < z.2 0)
    (hs : (PhysicalMeanJetBounds.graph SelectedPrimary.h n d
      (z.1, CylindricalResidual.chart z.2)).2.1 ∈
        SelectedPrimary.standardRegion.carrier) (i : Fin 3) :
    (∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
      (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n
        (PhysicalResidualTZ.swapCylinder
          ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
            (CommonWindow.index SelectedPrimary.h n)).map z)) i) =
      ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
        CylindricalResidual.frame (-(z.2 1))
          (SpatialCurl.spatialCurl (potential B N0) (z.1, CylindricalResidual.chart z.2)) i := by
  rw [curl_eq_active_slow n d (w := (z.1, CylindricalResidual.chart z.2)) ht hs]
  change _ = ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
    AxisymmetricFields.projection i
      (CylindricalResidual.frame (-(z.2 1))
        (∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
          SelectedPrimaryCoherence.cartesianVelocity l.2 l.1 (z.1, CylindricalResidual.chart z.2)))
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact SelectedPrimaryCoherence.piece_cartesian_velocity
    SelectedPrimary.standardRegion l.2 l.1 n ht hr i

/-- Chart form of the initial pressure: the sum of the band-`n` pressures of the active
primary pieces equals `Q_n^(2A)` times the global primary pressure. -/
theorem pressure_chart_slow (n d : ℕ) (z : ProblemStatement.SpaceTime)
    (ht : z.1 < 1) (hr : 0 < z.2 0)
    (hs : (PhysicalMeanJetBounds.graph SelectedPrimary.h n d
      (z.1, CylindricalResidual.chart z.2)).2.1 ∈ SelectedPrimary.standardRegion.carrier) :
    (∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
      (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).pressure n
        (PhysicalResidualTZ.swapCylinder
          ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
            (CommonWindow.index SelectedPrimary.h n)).map z))) =
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A SelectedPrimary.h) *
        pressure B N0 (z.1, CylindricalResidual.chart z.2) := by
  rw [pressure_eq_active_slow n d z ht hr hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact SelectedPrimaryCoherence.piece_physical_pressure SelectedPrimary.standardRegion l.2 l.1 n hr

end FullSlowDomain

end NavierStokes.InitialPhysicalData
