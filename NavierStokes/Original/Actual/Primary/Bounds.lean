/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Primary.NativeCopies

/-!
# Uniform estimates for the chosen primary waves

The primary waves chosen by `SelectedPrimary.choice` satisfy the local and uniform estimates
that Propositions 7.5 and 7.6 of the Navier–Stokes paper need. Starting from the estimates for
the native copies, the control cells of the copies carry polynomial jets of the phase, and the
chart normal of Section 6.1 is a bounded local germ with a two-sided range. The localized wave
family of the cut coefficients then satisfies the local input bounds, which control its curl
correction and good part, and a support cover turns these local bounds into uniform classes.

## Main definitions

* `paddedCell`, `controlCell`: the cell of a lattice copy in the active band, and its part on
  which the chart ratio lies in `[1/2, 2]`.
* `chartNormal`: the chart normal of the primary coefficients of a label in a band.
* `cutFamily`: the localized wave family of the cut primary coefficients.

## Main results

* `chart_normal_range`: on a padded cell, and so on a control cell, the chart normal has norm
  between `normalFloor` and `normalCeiling`.
* `local_inputs`: the cut family satisfies the local input bounds on the control cells.
* `input_cover`: every point either has a lattice copy in a control cell or a neighborhood on
  which the cut amplitude and pressure vanish.
* `chart_good_uniform`, `exact_block_uniform`: the uniform wave classes of the good part and
  of the exact harmonic blocks.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.5: `ηβ W0 ∈ W_{1/2}`; Proposition 7.6: the bounds (7.32) with the fixed coefficients
  `aσ`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedGeometry (Native)

noncomputable section

namespace NavierStokes.SelectedPrimaryBounds

open Set Function Filter WeightedClasses PhaseJetBounds PrimaryCopyBounds
open CorrectionInitialization
open scoped ContDiff Topology BigOperators

section LocalControl

variable {B N0 : ℕ}

/-- A signed label together with a lattice copy. -/
abbrev CopyIndex (B N0 : ℕ) := SignedLabel B N0 × TorusInverse.Frequency

/-- The copy map applied to the native point of a full point. -/
noncomputable def fullCopy (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    (x : SelectedPrimary.FullPoint) : Native :=
  copyPoint l n k (SelectedSignedGeometry.meanEquiv.symm x.1)

/-- The control cell of copy `i` in band `n`: the band is active and the copied slow coordinate has
chart ratio in `[1/2, 2]`. -/
noncomputable def controlCell (n : ℕ) (i : CopyIndex B N0) : Set SelectedPrimary.FullPoint :=
  {x | Near i.1 n ∧
    (fullCopy i.1 n i.2 x).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier i.1.2 ∧
    (fullCopy i.1 n i.2 x).2 ∈ (SelectedPrimary.clockWindow i.1.2).core ∧
    SimilarityHomogeneity.chartQ SelectedPrimary.h (fullCopy i.1 n i.2 x).1 ∈ Icc (1 / 2 : ℝ) 2}

/-- The padded cell of a copy: the label band lies in the common window of band `n`,
the point lies in the primary cell, and its clock lies in the closed core. -/
noncomputable def paddedCell (n : ℕ) (i : CopyIndex B N0) : Set SelectedPrimary.FullPoint :=
  {x | Near i.1 n ∧
    (fullCopy i.1 n i.2 x).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier i.1.2 ∧
    (fullCopy i.1 n i.2 x).2 ∈ (SelectedPrimary.clockWindow i.1.2).core}

/-- A control cell is the part of the padded cell where the chart ratio lies in `[1/2, 2]`. -/
theorem controlCell_subset_paddedCell (n : ℕ) (i : CopyIndex B N0) :
    controlCell n i ⊆ paddedCell n i :=
  fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- The product strip of `strip` with the angular factor. -/
noncomputable def fullStrip : StripData SelectedPrimary.FullPoint :=
  HarmonicWaveInteraction.productStrip strip

/-- The projection of a full point to native coordinates. -/
noncomputable def nativeOfFull : SelectedPrimary.FullPoint →L[ℝ] Native :=
  SelectedSignedGeometry.meanEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ Point ℝ)

/-- The native projection has norm at most one. -/
theorem nativeOfFull_norm : ‖nativeOfFull‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [nativeOfFull] using norm_fst_le x

/-- The slow and time coordinates of a native point. -/
noncomputable def slotOfNative : Native →L[ℝ] (PhaseCalculus.Slow × ℝ) :=
  (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow Plane).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ PhaseCalculus.Slow Plane))

/-- The slot projection has norm at most one. -/
private theorem slotOfNative_norm : ‖slotOfNative‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [slotOfNative] using max_le (norm_fst_le x) ((norm_snd_le x.2).trans (norm_snd_le x))

/-- The linear part of the copy map from full points to slot coordinates. -/
noncomputable def slotLinear (l : SignedLabel B N0) (n : ℕ) :
    SelectedPrimary.FullPoint →L[ℝ] (PhaseCalculus.Slow × ℝ) :=
  slotOfNative.comp ((copyLinear l n).comp nativeOfFull)

/-- On an active band the slot linear map has norm at most `copyCost` times the slow scale. -/
theorem slotLinear_bound {l : SignedLabel B N0} {n : ℕ} (hn : Near l n) :
    ‖slotLinear l n‖ ≤ copyCost * fullStrip.slow n := by
  calc
    _ ≤ ‖slotOfNative‖ * (‖copyLinear l n‖ * ‖nativeOfFull‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖copyLinear l n‖ * 1) := by
      gcongr <;> first | exact slotOfNative_norm | exact nativeOfFull_norm
    _ ≤ _ := by simp only [one_mul, mul_one]; exact copyLinear_bound hn

/-- The slot coordinates of a full copy are affine in the full point. -/
theorem slotCopy_affine (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    (x : SelectedPrimary.FullPoint) :
    ((fullCopy l n k x).1, (fullCopy l n k x).2.2) =
      slotLinear l n x + slotOfNative (copyPoint l n k 0) := by
  change slotOfNative (copyPoint l n k (nativeOfFull x)) = _
  rw [copyPoint_affine, map_add]
  rfl

/-- The slot coordinates of a control-cell point lie in the reduced jet domain of its label. -/
theorem control_maps {i : CopyIndex B N0} {n : ℕ} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ controlCell n i) :
    ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2) ∈
      (SelectedPhaseDefect.reducedJetDomain SelectedPhaseDefect.paddedRegion).carrier i.1 := by
  have hr := copyPoint_radial i.1 n i.2 (x := SelectedSignedGeometry.meanEquiv.symm x.1) hx
  apply SelectedPhaseDefect.native_reduced_domain_mem SelectedPhaseDefect.paddedRegion i.1.1 i.1.2
    hc.2.1
    (SelectedPhaseDefect.padded_slow_mem hr.1 hc.2.2.2 hr.2)
  simp only [SelectedPrimary.length_sign i.1.1 i.1.2]
  exact hc.2.2.1.2

/-- Affine pullback of polynomial native jets to any cells inside the padded cells whose slot
coordinates lie in the reduced jet domain, with constants uniform over the active label, chart,
and lattice copy. -/
theorem polynomial_on_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ → CopyIndex B N0 → Set SelectedPrimary.FullPoint}
    (hK : ∀ n i, K n i ⊆ paddedCell n i)
    (hmaps : ∀ {n i x}, x ∈ fullStrip.domain → x ∈ K n i →
      ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2) ∈
        (SelectedPhaseDefect.reducedJetDomain SelectedPhaseDefect.paddedRegion).carrier i.1)
    {f : SignedLabel B N0 → PhaseCalculus.Slow × ℝ → E}
    (hf : PolynomialJets
      (SelectedPhaseDefect.reducedJetDomain SelectedPhaseDefect.paddedRegion) f) :
    LocalizedWaveBounds.LocalUnweighted fullStrip K 0
      (fun n i x ↦ f i.1 ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2)) := by
  let D := SelectedPhaseDefect.reducedJetDomain (B := B) (N0 := N0) SelectedPhaseDefect.paddedRegion
  refine ⟨fun _ _ _ _ ↦ zero_le_one, ?_, ?_⟩
  · intro n i x hx hc
    have hm := hmaps hx hc
    rw [slotCopy_affine] at hm
    have hh := ((hf.smooth i.1).contDiffAt ((D.isOpen i.1).mem_nhds hm)).comp x
      (((slotLinear i.1 n).contDiff.add
        (contDiff_const (c := slotOfNative (copyPoint i.1 n i.2 0)))).contDiffAt)
    simpa only [← slotCopy_affine, Function.comp_def] using hh
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bound m
    have hcost := copyCost_one
    refine ⟨C * 25 ^ p * copyCost ^ m, by positivity, p + m, fun n i x hx hc j hj ↦ ?_⟩
    have hS := fullStrip.one_le_slow n
    have hm := hmaps hx hc
    have hn := (hK n i hc).1
    have hscale : D.scale i.1 ≤ 25 * fullStrip.growth n x :=
      (SelectedSignedGeometry.S_window_le hn.1 (near_distance hn).2).trans
        (mul_le_mul_of_nonneg_left
          ((le_max_right 1 (ChartScales.S n)).trans (fullStrip.slow_le_growth n x)) (by norm_num))
    have hlin : ‖slotLinear i.1 n‖ ^ j ≤ copyCost ^ m * fullStrip.growth n x ^ m := by
      calc
        _ ≤ (copyCost * fullStrip.slow n) ^ m :=
          (pow_le_pow_left₀ (norm_nonneg _) (slotLinear_bound hn) j).trans
            (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hcost hS) hj)
        _ ≤ (copyCost * fullStrip.growth n x) ^ m := by gcongr; exact fullStrip.slow_le_growth n x
        _ = _ := mul_pow _ _ _
    have hu := norm_jet_comp_affine (D.isOpen i.1) (hf.smooth i.1)
      (slotLinear i.1 n) (slotOfNative (copyPoint i.1 n i.2 0))
      (by simpa only [← slotCopy_affine] using hm) j
    simp only [← slotCopy_affine] at hu
    have hfb := (hb i.1 j hj _ hm).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (D.one_le_scale i.1)) hscale p) (zero_le_one.trans hC))
    refine hu.trans ((mul_le_mul hfb hlin (pow_nonneg (norm_nonneg _) _)
      ((norm_nonneg _).trans hfb)).trans_eq ?_)
    rw [majorant, mul_pow, pow_add, Real.rpow_zero]
    ring

/-- Affine pullback of polynomial native jets to the control cells. -/
theorem polynomial_on_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SignedLabel B N0 → PhaseCalculus.Slow × ℝ → E}
    (hf : PolynomialJets
      (SelectedPhaseDefect.reducedJetDomain SelectedPhaseDefect.paddedRegion) f) :
    LocalizedWaveBounds.LocalUnweighted fullStrip controlCell 0
      (fun n i x ↦ f i.1 ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2)) :=
  polynomial_on_cells controlCell_subset_paddedCell control_maps hf

/-- The phase family of both orientations, indexed by signed labels. -/
noncomputable def jointPhase : PhaseFamily (SignedLabel B N0) where
  epsilon l := (SelectedPrimary.phases B N0 l.1).phase.epsilon l.2
  p l := (SelectedPrimary.phases B N0 l.1).phase.p l.2
  pz l := (SelectedPrimary.phases B N0 l.1).phase.pz l.2
  x0 l := (SelectedPrimary.phases B N0 l.1).phase.x0 l.2
  theta l := (SelectedPrimary.phases B N0 l.1).phase.theta l.2
  F l := (SelectedPrimary.phases B N0 l.1).phase.F l.2
  G l := (SelectedPrimary.phases B N0 l.1).phase.G l.2

/-- The normal, velocity and shear of `jointPhase` have polynomial jets on the reduced jet domain
of any slow region. -/
theorem jointPhase_jets (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h)) :
    PolynomialJets (SelectedPhaseDefect.reducedJetDomain U)
      (jointPhase (B := B) (N0 := N0)).normal ∧
    PolynomialJets (SelectedPhaseDefect.reducedJetDomain U)
      (jointPhase (B := B) (N0 := N0)).velocity ∧
    PolynomialJets (SelectedPhaseDefect.reducedJetDomain U)
      (jointPhase (B := B) (N0 := N0)).shear := by
  let D := SelectedPhaseDefect.reducedSlowDomain (B := B) (N0 := N0) U
  let M := (SelectedPrimary.phases B N0 0).M + (SelectedPrimary.phases B N0 1).M
  let r := min (SelectedPrimary.phases B N0 0).r (SelectedPrimary.phases B N0 1).r
  have hM0 := (SelectedPrimary.phases B N0 0).one_le_M
  have hM1 := (SelectedPrimary.phases B N0 1).one_le_M
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMj (j : Fin 2) : (SelectedPrimary.phases B N0 j).M ≤ M := by
    fin_cases j <;> dsimp [M] <;> linarith
  have hr : 0 < r :=
    lt_min (SelectedPrimary.phases B N0 0).r_pos (SelectedPrimary.phases B N0 1).r_pos
  have hrj (j : Fin 2) : r ≤ (SelectedPrimary.phases B N0 j).r := by
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hF : PolynomialJets D (jointPhase (B := B) (N0 := N0)).F :=
    PrimaryGeometryAssembly.polynomial_restrict_reindex (SelectedPrimary.phases B N0 0).baseF
      Prod.snd (fun _ ↦ rfl) (fun _ _ hx ↦ hx.1)
  have hG : PolynomialJets D (jointPhase (B := B) (N0 := N0)).G :=
    PrimaryGeometryAssembly.polynomial_restrict_reindex (SelectedPrimary.phases B N0 0).baseG
      Prod.snd (fun _ ↦ rfl) (fun _ _ hx ↦ hx.1)
  exact (jointPhase (B := B) (N0 := N0)).polynomial_jets D
    (fun l ↦ (SelectedPrimary.phases B N0 l.1).V l.2)
    (fun l ↦ (SelectedPrimary.phases B N0 l.1).openV l.2) hF hG hr hM
    (fun l ↦ by
      have h := (SelectedPrimary.phases B N0 l.1).constants l.2
      exact ⟨h.1.trans (hMj _), h.2.1.trans (hMj _), h.2.2.1.trans (hMj _), h.2.2.2.trans (hMj _)⟩)
    (fun l ↦ (SelectedPrimary.phases B N0 l.1).epsilon_ne l.2)
    (fun l p hp ↦ by
      have h := (SelectedPrimary.phases B N0 l.1).radius l.2 p hp.1
      exact ⟨(hrj _).trans h.1, h.2.trans (hMj _)⟩)
    (fun l t ht ↦ ((SelectedPrimary.phases B N0 l.1).slot l.2 t ht).trans
      (mul_le_mul_of_nonneg_right (hMj _) (zero_le_one.trans (D.one_le_scale l))))

end LocalControl

section ChartNormal

variable {B N0 : ℕ}

/-- The chart normal on the product strip is the phase normal of the matched scaled graph after the
cylinder swap. -/
private theorem context_normal_swap
    (c : CorrectionState.Context Point) (s : StripData Point)
    (a : LinearWaveBounds.WaveCoefficients SelectedPrimary.FullPoint)
    (n : ℕ) (G : PhysicalResidualBridge.ScaledGraph)
    (hG : PhysicalResidualTZ.MatchesAtTZ c.operators G n)
    (hepsilon : s.epsilon n = c.operators.epsilon n)
    (hradius : a.radius n = fun x ↦ x.1.1)
    (Φ : PhysicalResidualBridge.Cylinder → ℝ)
    (hphase : a.phase n = fun y ↦ Φ (PhysicalResidualTZ.swapCylinder y))
    (x : SelectedPrimary.FullPoint) :
    a.normal (HarmonicWaveInteraction.productStrip s) (PrimaryResidualClass.directions c) n x =
      HarmonicCalculus.phaseNormal PhysicalResidualBridge.ScaledGraph.radius G.radial
        PhysicalResidualBridge.ScaledGraph.angular G.axial Φ
        (PhysicalResidualTZ.swapCylinder x) := by
  have hr : PhysicalResidualTZ.swapCylinder ((PrimaryResidualClass.directions c).radialField n x) =
      G.radial (PhysicalResidualTZ.swapCylinder x) := by
    simp [PrimaryResidualClass.directions, LinearWaveBounds.GraphDirections.radialField,
      PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
      hG.eR, hG.vR, hG.frequency, hG.profile, PhysicalResidualBridge.ScaledGraph.radial, smul_smul]
  have hz : PhysicalResidualTZ.swapCylinder ((PrimaryResidualClass.directions c).axialField
      (HarmonicWaveInteraction.productStrip s) n x) =
        G.axial (PhysicalResidualTZ.swapCylinder x) := by
    simp [PrimaryResidualClass.directions, LinearWaveBounds.GraphDirections.axialField,
      PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
      hG.eZ, hepsilon, hG.epsilon, PhysicalResidualBridge.ScaledGraph.axial,
      HarmonicWaveInteraction.productStrip, HarmonicWaveInteraction.pullbackStrip]
  have ha : PhysicalResidualTZ.swapCylinder (PrimaryResidualClass.directions c).angular =
      PhysicalResidualBridge.ScaledGraph.angular (PhysicalResidualTZ.swapCylinder x) := rfl
  have hd (z : SelectedPrimary.FullPoint) :
      fderiv ℝ (fun y ↦ Φ (PhysicalResidualTZ.swapCylinder y)) x z =
        fderiv ℝ Φ (PhysicalResidualTZ.swapCylinder x) (PhysicalResidualTZ.swapCylinder z) :=
    PhysicalResidualTZ.fderiv_reindex PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv Φ x z
  unfold LinearWaveBounds.WaveCoefficients.normal HarmonicCalculus.phaseNormal
    HarmonicCalculus.along
  rw [hphase]
  simp only [hd, hr, hz, ha, hradius]
  rfl

/-- The normal weight between band `n` and the cell band of `l`. -/
noncomputable def normalScale (l : SignedLabel B N0) (n : ℕ) : ℝ :=
  PhysicalParticularWave.normalWeight (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2))
    (ChartScales.carrier SelectedPrimary.h n)
      (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand l.2))

/-- The chart normal of the primary coefficients of `l` in band `n`. -/
noncomputable def chartNormal (l : SignedLabel B N0) (n : ℕ) : SelectedPrimary.FullPoint →
    ℝ^3 :=
  (SelectedPrimary.chartCoefficients l.1 l.2).normal fullStrip
    (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)) n

/-- The torus part of a full copy is given by the slot geometry coordinates. -/
private theorem fullCopy_slot (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency)
    (x : SelectedPrimary.FullPoint) :
    (fullCopy l n k x).2 =
      (SelectedSignedGeometry.slotGeometry SelectedPrimary.slots SelectedPrimary.vectors_det
        (spatialLabel l)
        (ChartScales.nativeIndex SelectedPrimary.h (spatialLabel l).1 -
          CommonWindow.index SelectedPrimary.h n)).coordinates
          k (SelectedSignedGeometry.meanEquiv.symm x.1).2 := rfl

/-- Near a padded-cell point the chart normal is the rescaled phase normal at the slot coordinates
of the copy. -/
theorem chart_normal_germ {i : CopyIndex B N0} {n : ℕ} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ paddedCell n i) :
    chartNormal i.1 n =ᶠ[𝓝 x] fun y ↦ normalScale i.1 n •
      (jointPhase (B := B) (N0 := N0)).normal i.1
        ((fullCopy i.1 n i.2 y).1, (fullCopy i.1 n i.2 y).2.2) := by
  let P := SelectedPrimary.phases B N0 i.1.1
  let l := spatialLabel i.1
  let gap := ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand i.1.2) -
    CommonWindow.index SelectedPrimary.h n
  have hp : SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand i.1.2))
      ((PhysicalResidualTZ.swapCylinder x).1.1, (PhysicalResidualTZ.swapCylinder x).1.2.1) ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier i.1.2 := hc.2.1
  have hcore : (SelectedSignedGeometry.slotGeometry SelectedPrimary.slots
      SelectedSignedGeometry.vectors_det l 0).coordinates i.2
      (CommonCoverSolve.coverPower gap (PhysicalResidualTZ.swapCylinder x).1.2.2) ∈
      (SelectedSignedGeometry.clockWindow SelectedPrimary.slots l.1).core := by
    erw [SelectedSignedGeometry.slotGeometry_coordinates_coverPower]
    have hl : l.1 = BaseChartJets.cellBand i.1.2 := rfl
    have hg : gap = ChartScales.nativeIndex SelectedPrimary.h (spatialLabel i.1).1 -
      CommonWindow.index SelectedPrimary.h n := rfl
    have hY : (PhysicalResidualTZ.swapCylinder x).1.2.2 =
      (SelectedSignedGeometry.meanEquiv.symm x.1).2 := rfl
    rw [hg, hY, ← fullCopy_slot, hl, ← clock_eq i.1]
    exact hc.2.2
  have hxR : 0 < x.1.1 := BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal region hx
  have hphys := SelectedSignedGeometry.phase_normal_view_germ SelectedPrimary.slots
    SelectedPrimary.outgoing.data.h_pos.le (label_large i.1)
      (CommonWindow.index SelectedPrimary.h n) gap
    (ChartScales.Q_pos n) (ChartScales.Q_pos (BaseChartJets.cellBand i.1.2))
    (ChartScales.carrier SelectedPrimary.h n)
      (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2))
    (P.phase.p i.1.2) (P.phase.pz i.1.2) (P.phase.x0 i.1.2) (P.phase.F i.1.2) (P.phase.G i.1.2)
    ((PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).isOpen i.1.2)
    (P.baseF.smooth i.1.2) (P.baseG.smooth i.1.2) i.2 (P.phase.theta i.1.2)
    (x := PhysicalResidualTZ.swapCylinder x)
    hxR hp hcore
  have hfull := hphys.comp_tendsto PhysicalResidualTZ.swapCylinder.continuous.continuousAt
  filter_upwards [hfull] with y hy
  rw [chartNormal, fullStrip, context_normal_swap (SelectedPrimary.commonContext B) strip
    (SelectedPrimary.chartCoefficients i.1.1 i.1.2) n
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h n))
    (CommonBaseContext.context_matches_physical SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B _ n)
    rfl rfl
    (SelectedSignedGeometry.preparedViewPhase SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.slots
      (SelectedPrimary.choice B N0).prepared i.1.1 i.1.2 n (CommonWindow.index SelectedPrimary.h n))
    (funext (SelectedPrimary.chartCoefficients_phase_view i.1.1 i.1.2 n
      (CommonWindow.index_le hc.1.2)))]
  apply hy.trans
  change normalScale i.1 n • _ = normalScale i.1 n • _
  apply congrArg (fun z ↦ normalScale i.1 n • z)
  change PhaseCalculus.phaseNormal _ _ _ _ _ _ _ = PhaseCalculus.phaseNormal _ _ _ _ _ _ _
  erw [SelectedSignedGeometry.slotGeometry_coordinates_coverPower]
  rfl

/-- The lower bound `1/(2 powerBound (h/2 + 1/2))` for the normal scale. -/
noncomputable def normalLower : ℝ :=
  (1 / 2 : ℝ) * (1 / SelectedSignedGeometry.powerBound (SelectedPrimary.h / 2 + 1 / 2))

/-- The upper bound `2 powerBound (h/2 + 1/2)` for the normal scale. -/
noncomputable def normalUpper : ℝ :=
  2 * SelectedSignedGeometry.powerBound (SelectedPrimary.h / 2 + 1 / 2)

/-- The lower normal bound is positive. -/
theorem normalLower_pos : 0 < normalLower := by
  have h := SelectedSignedGeometry.powerBound_one (SelectedPrimary.h / 2 + 1 / 2)
  unfold normalLower
  positivity

/-- The upper normal bound is positive. -/
theorem normalUpper_pos : 0 < normalUpper := by
  have h := SelectedSignedGeometry.powerBound_one (SelectedPrimary.h / 2 + 1 / 2)
  unfold normalUpper
  positivity

/-- On an active band the normal scale lies between `normalLower` and `normalUpper`. -/
theorem normalScale_bounds {l : SignedLabel B N0} {n : ℕ} (hn : Near l n) :
    normalLower ≤ normalScale l n ∧ normalScale l n ≤ normalUpper := by
  let hnear : ∀ (_ : Unit) (_ : ℕ), n ≤ BaseChartJets.cellBand l.2 + 4 ∧
      BaseChartJets.cellBand l.2 ≤ n + 4 := fun _ _ ↦ near_distance hn
  have hs := (SelectedSignedGeometry.normalScale (fun _ ↦ n)
    (fun (_ : Unit) _ ↦ BaseChartJets.cellBand l.2) hnear
      SelectedPrimary.outgoing.data.h_pos.le).bounds () 0
  rw [SelectedSignedGeometry.normalScale_value] at hs
  exact hs

/-- A bound on an index-dependent constant is already a local all-jet
bound, with the constant chosen before the index. -/
theorem localUnweighted_const {s : StripData SelectedPrimary.FullPoint}
    {I : Type*} {K : ℕ → I → Set SelectedPrimary.FullPoint} {r : ℕ → I → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hr : ∀ n i x, x ∈ s.domain → x ∈ K n i → |r n i| ≤ C) :
    LocalizedWaveBounds.LocalUnweighted s K 0 (fun n i _ ↦ r n i) := by
  refine ⟨fun _ _ _ _ ↦ zero_le_one, fun _ _ _ _ _ ↦ contDiffAt_const,
    fun m ↦ ⟨C, hC, 0, ?_⟩⟩
  intro n i x hx hi j _
  cases j with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, majorant,
      Real.rpow_zero, pow_zero, mul_one] using hr n i x hx hi
  | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, majorant,
      Real.rpow_zero, pow_zero, mul_one] using hC

/-- The normal scale is a local unweighted class of order zero on the control cells. -/
theorem normalScale_local : LocalizedWaveBounds.LocalUnweighted fullStrip
    (controlCell (B := B) (N0 := N0)) 0
    (fun n i (_ : SelectedPrimary.FullPoint) ↦ normalScale i.1 n) := by
  apply localUnweighted_const normalUpper_pos.le
  intro n i x _ hx
  have h := normalScale_bounds hx.1
  rw [abs_of_pos (normalLower_pos.trans_le h.1)]
  exact h.2

/-- The chart normal is a local unweighted class of order zero on the control cells. -/
theorem chart_normal_local : LocalizedWaveBounds.LocalUnweighted fullStrip
    (controlCell (B := B) (N0 := N0)) 0
    (fun n i ↦ chartNormal i.1 n) := by
  have hn := LocalizedWaveBounds.unweighted_smul (normalScale_local (B := B) (N0 := N0))
    (polynomial_on_control (jointPhase_jets SelectedPhaseDefect.paddedRegion).1)
  have hn' : LocalizedWaveBounds.LocalUnweighted fullStrip controlCell 0
      (fun n i x ↦ normalScale i.1 n • (jointPhase (B := B) (N0 := N0)).normal i.1
        ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2)) := by grind
  exact hn'.congr_germ fun _ _ _ hx hc ↦
    (chart_normal_germ hx (controlCell_subset_paddedCell _ _ hc)).symm

/-- The uniform lower bound for the chart normal. -/
noncomputable def normalFloor (B N0 : ℕ) : ℝ :=
  normalLower * min (SelectedPrimary.phases B N0 0).b (SelectedPrimary.phases B N0 1).b

/-- The uniform upper bound for the chart normal. -/
noncomputable def normalCeiling (B N0 : ℕ) : ℝ :=
  normalUpper * max ((SelectedPrimary.phases B N0 0).M ^ 2 + 3 * (SelectedPrimary.phases B N0 0).M)
    ((SelectedPrimary.phases B N0 1).M ^ 2 + 3 * (SelectedPrimary.phases B N0 1).M)

/-- The normal floor is positive. -/
theorem normalFloor_pos (B N0 : ℕ) : 0 < normalFloor B N0 :=
  mul_pos normalLower_pos
    (lt_min (SelectedPrimary.phases B N0 0).b_pos (SelectedPrimary.phases B N0 1).b_pos)

/-- On a padded cell the chart normal has norm between `normalFloor` and `normalCeiling`. -/
theorem chart_normal_range {i : CopyIndex B N0} {n : ℕ} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ paddedCell n i) :
    normalFloor B N0 ≤ ‖chartNormal i.1 n x‖ ∧
      ‖chartNormal i.1 n x‖ ≤ normalCeiling B N0 := by
  let P := SelectedPrimary.phases B N0 i.1.1
  have ht : (fullCopy i.1 n i.2 x).2.2 ∈ P.V i.1.2 :=
    P.interval i.1.2 (by erw [SelectedPrimary.length_sign i.1.1 i.1.2]; exact hc.2.2.2)
  have hdom : ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2) ∈
      ((PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).slot P.V P.openV).carrier i.1.2 :=
    ⟨hc.2.1, ht⟩
  have hlow := P.normal_range.1 i.1.2 _ hdom
  have hupp := P.normal_range.2 i.1.2 _ hdom
  have hscale := normalScale_bounds hc.1
  rw [(chart_normal_germ hx hc).eq_of_nhds, norm_smul, Real.norm_eq_abs,
    abs_of_pos (normalLower_pos.trans_le hscale.1)]
  have hj : i.1.1 = 0 ∨ i.1.1 = 1 := by omega
  have hb : min (SelectedPrimary.phases B N0 0).b (SelectedPrimary.phases B N0 1).b ≤ P.b := by
    grind
  have hM : P.M ^ 2 + 3 * P.M ≤
      max ((SelectedPrimary.phases B N0 0).M ^ 2 + 3 * (SelectedPrimary.phases B N0 0).M)
        ((SelectedPrimary.phases B N0 1).M ^ 2 + 3 * (SelectedPrimary.phases B N0 1).M) := by grind
  exact ⟨mul_le_mul hscale.1 (hb.trans hlow)
      (le_min (SelectedPrimary.phases B N0 0).b_pos.le (SelectedPrimary.phases B N0 1).b_pos.le)
      (normalLower_pos.trans_le hscale.1).le,
    mul_le_mul hscale.2 (hupp.trans hM) (norm_nonneg _) normalUpper_pos.le⟩

end ChartNormal

section LocalInputs

variable {B N0 : ℕ}

/-- The chart coefficients of `l` with the Gaussian chart cutoff applied. -/
noncomputable def cutCoefficients (l : SignedLabel B N0) :
    LinearWaveBounds.WaveCoefficients SelectedPrimary.FullPoint :=
  (SelectedPrimary.chartCoefficients l.1 l.2).withCutoff (SelectedPrimary.chartCutoff l.1 l.2)

/-- The localized wave family of the cut coefficients, indexed by copies. -/
noncomputable def cutFamily : LocalizedWaveBounds.WaveFamily SelectedPrimary.FullPoint
    (CopyIndex B N0) :=
  LocalizedWaveBounds.WaveFamily.ofCoefficients (fun i ↦ cutCoefficients i.1)

/-- The residual directions of the common primary context. -/
noncomputable def directions (B : ℕ) :=
  PrimaryResidualClass.directions (SelectedPrimary.commonContext B)

/-- The normal of the wave family is the chart normal. -/
theorem cutFamily_normal_eq :
    (cutFamily (B := B) (N0 := N0)).normal fullStrip (directions B) =
      fun n i ↦ chartNormal i.1 n := by
  funext n i x
  simp only [LocalizedWaveBounds.WaveFamily.normal, LocalizedWaveBounds.WaveFamily.coefficients,
    cutFamily, LocalizedWaveBounds.WaveFamily.ofCoefficients, cutCoefficients,
    LinearWaveBounds.WaveCoefficients.withCutoff, LinearWaveBounds.WaveCoefficients.normal,
    chartNormal, directions]

/-- The defect of the wave family is the phase defect. -/
theorem cutFamily_defect_eq :
    (cutFamily (B := B) (N0 := N0)).defect fullStrip (directions B) =
      fun n i ↦ SelectedPhaseDefect.defect i.1.1 i.1.2 n := by rfl

/-- On a control cell the family normal has norm between `normalFloor` and `normalCeiling`. -/
theorem cutFamily_normal_range {i : CopyIndex B N0} {n : ℕ} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ controlCell n i) :
    normalFloor B N0 ≤ ‖(cutFamily (B := B) (N0 := N0)).normal fullStrip (directions B) n i x‖ ∧
      ‖(cutFamily (B := B) (N0 := N0)).normal fullStrip (directions B) n i x‖ ≤
        normalCeiling B N0 := by
  rw [cutFamily_normal_eq]
  exact chart_normal_range hx (controlCell_subset_paddedCell _ _ hc)

/-- A uniform class indexed by labels is a local class on the control cells. -/
private theorem local_of_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : SignedLabel B N0 → ℕ → SelectedPrimary.FullPoint → ℝ} {α : ℝ}
    {f : SignedLabel B N0 → ℕ → SelectedPrimary.FullPoint → E}
    (hf : LabelSumBounds.UniformClass fullStrip w α f) :
    LocalizedWaveBounds.LocalClass fullStrip controlCell (fun n i ↦ w i.1 n) α
      (fun n i ↦ f i.1 n) := by
  refine ⟨fun n i x hx ↦ hf.weight_nonneg i.1 n x hx,
    fun n i x hx _ ↦ (hf.smooth i.1 n).contDiffAt (fullStrip.isOpen_domain.mem_nhds hx), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun n i x hx _ j hj ↦ hb i.1 n x hx j hj⟩

/-- The carrier frequency is a band bound of order `-1/2`. -/
theorem carrier_band : BandBound fullStrip (-(1 / 2 : ℝ))
    (fun n ↦ (ChartScales.carrier SelectedPrimary.h n : ℝ)) := by
  refine ⟨2, by norm_num, 0, fun n ↦ ?_⟩
  have he := fullStrip.epsilon_pos n
  have hk : 0 < (ChartScales.carrier SelectedPrimary.h n : ℝ) :=
    Scaling.carrier_frequency_pos he
  have hs := Real.sqrt_pos.mpr he
  have hu := (Scaling.carrier_frequency_sqrt_bounds he).2
  have hs1 := Real.sqrt_le_one.mpr (fullStrip.epsilon_le_one n)
  have hle :
      (ChartScales.carrier SelectedPrimary.h n : ℝ) ≤ 2 / Real.sqrt (fullStrip.epsilon n) := by
    apply (le_div_iff₀ hs).mpr
    exact hu.trans (by linarith)
  rw [Real.sqrt_eq_rpow] at hle
  simpa only [Real.norm_eq_abs, abs_of_pos hk, pow_zero, mul_one,
    Real.rpow_neg he.le, div_eq_mul_inv] using hle

/-- The inverse carrier frequency is a band bound of order `1/2`. -/
theorem inverse_carrier_band : BandBound fullStrip (1 / 2 : ℝ)
    (fun n ↦ 1 / (ChartScales.carrier SelectedPrimary.h n : ℝ)) := by
  have he :=
    CurlClassBounds.harmonic_inverse_bandBound fullStrip (fun _ ↦ 1) (fun _ ↦ by norm_num)
  simp only [Int.cast_one, mul_one] at he ⊢
  exact he

/-- The inverse carrier frequency is a local unweighted class of order `1/2`. -/
theorem inverse_carrier_local : LocalizedWaveBounds.LocalUnweighted fullStrip
    (controlCell (B := B) (N0 := N0)) (1 / 2 : ℝ)
    (fun n _ (_ : SelectedPrimary.FullPoint) ↦
      1 / (ChartScales.carrier SelectedPrimary.h n : ℝ)) :=
  LocalizedWaveBounds.LocalClass.band_const inverse_carrier_band

/-- The radial coordinate is an unweighted class of order zero on the full strip. -/
theorem radius_unweighted : UnweightedClass fullStrip 0
    (fun _ (x : SelectedPrimary.FullPoint) ↦ x.1.1) := by
  have hr : UnweightedClass strip 0 (fun _ (x : Point) ↦ x.1) := by
    apply BaseContextAssembly.radial_unweighted
      (a := BaseContextAssembly.geometryRadius SelectedPrimary.nominal region)
      (b := Real.sqrt region.qhi * PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      (g := id) _ contDiff_id
    intro x hx
    exact BaseContextAssembly.movingStrip_radial_bounds SelectedPrimary.outgoing.data.h_pos.le
      region
      _ _ _ _ (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
        hx
  exact HarmonicWaveInteraction.class_lift hr

/-- The auxiliary direction has zero slow coordinates. -/
private theorem slowCoordinates_auxiliary (B : ℕ) :
    BaseContextAssembly.slowCoordinates (directions B).auxiliary.1 = 0 := rfl

/-- A function of the slow coordinates has zero derivative along the auxiliary direction. -/
theorem fderiv_comp_slowCoordinates_auxiliary (B : ℕ) (f : PhaseCalculus.Slow → ℝ)
    (x : SelectedPrimary.FullPoint) :
    fderiv ℝ (fun y : SelectedPrimary.FullPoint ↦ f (BaseContextAssembly.slowCoordinates y.1)) x
      (directions B).auxiliary = 0 := by
  apply CopyAngularInvariance.Invariant.directional_zero
  intro y t
  change f (BaseContextAssembly.slowCoordinates (y.1 + t • (directions B).auxiliary.1)) = _
  rw [map_add, map_smul, slowCoordinates_auxiliary, smul_zero, add_zero]

/-- The cut wave family satisfies the local input bounds of Proposition 7.5 with envelope
`fullEnvelope`, order `1/2` and loss `kappa`. -/
theorem local_inputs :
    LocalizedWaveBounds.InputBounds fullStrip (controlCell (B := B) (N0 := N0))
      (fun n i ↦ fullEnvelope i.1 n) (1 / 2 : ℝ) ChartScales.kappa (directions B) cutFamily := by
  have chart_defect_local :
      LocalizedWaveBounds.LocalUnweighted fullStrip (controlCell (B := B) (N0 := N0)) 1
      (fun n i ↦ SelectedPhaseDefect.defect i.1.1 i.1.2 n) := by
    have hweight : LocalizedWaveBounds.LocalUnweighted fullStrip (controlCell (B := B) (N0 := N0)) 0
        (fun n i (_ : SelectedPrimary.FullPoint) ↦
          SelectedPhaseDefect.materialWeight i.1.2 n) := by
      apply localUnweighted_const (show 0 ≤ SelectedPhaseDefect.materialWeightBound by
        have h0 := SelectedSignedGeometry.powerBound_one (SelectedPrimary.h / 2 + 1 / 2)
        have h1 := SelectedSignedGeometry.powerBound_one
          (CoordinateAlgebra.A SelectedPrimary.h - SelectedPrimary.h)
        unfold SelectedPhaseDefect.materialWeightBound
        positivity)
      intro n i x _ hc
      obtain ⟨hp, hu⟩ := SelectedPhaseDefect.active_materialWeight_bound i.1.2 n hc.1.2
      simpa only [abs_of_pos hp] using hu
    have hr := polynomial_on_control (SelectedPhaseDefect.native_reduced_polynomial
      (B := B) (N0 := N0) SelectedPhaseDefect.paddedRegion)
    have hm := (LocalizedWaveBounds.unweighted_mul hweight hr).band_smul
      (LinearWaveBounds.band_epsilon fullStrip)
    have hm' : LocalizedWaveBounds.LocalUnweighted fullStrip (controlCell (B := B) (N0 := N0)) 1
        (fun n i x ↦
          ChartScales.epsilon SelectedPrimary.h n * SelectedPhaseDefect.materialWeight i.1.2 n *
          SelectedPhaseDefect.reducedExpression i.1.1 i.1.2 n i.2 x) := by
      simp only [zero_add, smul_eq_mul, mul_assoc, SelectedPhaseDefect.reducedExpression_eq_native]
        at hm ⊢
      exact hm
    refine hm'.congr_germ fun n i x hx hc ↦ (SelectedPhaseDefect.active_copy_defect_germ i.1.1
      i.1.2 n hc.1.2 i.2 hx hc.2.1 (by rw [← clock_eq i.1]; exact hc.2.2.1)).symm
  have ho := CommonBaseContext.context_operator_bounds SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B region
    (CommonWindow.index_le_native SelectedPrimary.h)
  refine {
    loss_nonneg := by norm_num [ChartScales.kappa]
    radial_profile :=
      LocalizedWaveBounds.LocalClass.of_global (HarmonicWaveInteraction.class_lift ho.radialProfile)
    radial_scale := ho.radialFrequency
    fast_scale := ho.fastCoefficient
    frequency_scale := LocalizedWaveBounds.LocalClass.band_const carrier_band
    radius := LocalizedWaveBounds.LocalClass.of_global radius_unweighted
    inverse_radius :=
      LocalizedWaveBounds.LocalClass.of_global (HarmonicWaveInteraction.class_lift ho.invRadius)
    radial_base := LocalizedWaveBounds.LocalClass.of_global (HarmonicWaveInteraction.class_lift
      (BaseContextAssembly.radialBase_unweighted SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B region))
    frequency_base := LocalizedWaveBounds.LocalClass.of_global (HarmonicWaveInteraction.class_lift
      (BaseContextAssembly.frequencyBase_unweighted SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B region))
    axial_base := LocalizedWaveBounds.LocalClass.of_global (HarmonicWaveInteraction.class_lift
      (BaseContextAssembly.axialBase_unweighted SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B region))
    radial_base_aux := fun n i x _ _ ↦ Filter.Eventually.of_forall
      (fderiv_comp_slowCoordinates_auxiliary B (BaseContextAssembly.radialSlow
        SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B n))
    frequency_base_aux := fun n i x _ _ ↦ Filter.Eventually.of_forall
      (fderiv_comp_slowCoordinates_auxiliary B (PrimaryGeometryAssembly.frequency
        SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B n))
    axial_base_aux := fun n i x _ _ ↦ Filter.Eventually.of_forall
      (fderiv_comp_slowCoordinates_auxiliary B (PrimaryGeometryAssembly.axial
        SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B n))
    normal := by rw [cutFamily_normal_eq]; exact chart_normal_local
    defect := by rw [cutFamily_defect_eq]; exact chart_defect_local
    amplitude := fun j ↦
      local_of_uniform (chart_cut_amplitude_uniform.map (ContinuousLinearMap.proj j))
    pressure := by
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact local_of_uniform (chart_cut_pressure_uniform (B := B) (N0 := N0)) }

end LocalInputs

section SupportCover

variable {B N0 : ℕ}

/-- On the full strip the cut amplitude is the periodized cut native velocity. -/
private theorem cut_amplitude_eq (l : SignedLabel B N0) (n : ℕ) {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) :
    (cutCoefficients l).amplitude n x =
      periodized (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity l n
        (nativeOfFull x) := by
  have hs (l : SignedLabel B N0) (y : Native)
      (hy : CurlClassBounds.complexify (SelectedPrimary.attachedRawVelocity l.1 l.2 y) ≠ 0) :
      y.2 ∈ (SelectedPrimary.clockWindow l.2).core := by
    apply SelectedPrimary.mem_core_of_attachedRawVelocity_ne_zero l.1 l.2 y
    exact fun hz ↦ hy (by rw [hz, map_zero])
  have he := periodized_cut_eq (CoordinateAlgebra.A SelectedPrimary.h)
    (fun l : SignedLabel B N0 ↦ fun y ↦
      CurlClassBounds.complexify (SelectedPrimary.attachedRawVelocity l.1 l.2 y))
    hs l n (SelectedSignedGeometry.meanEquiv.symm x.1) x.2
  rw [periodized_velocity_eq l n hx x.2] at he
  simp only [SelectedSignedGeometry.meanEquiv.apply_symm_apply,
    cutCoefficients, LinearWaveBounds.WaveCoefficients.withCutoff] at he ⊢
  exact he.symm

/-- On the full strip the cut pressure is the periodized cut native pressure. -/
private theorem cut_pressure_eq (l : SignedLabel B N0) (n : ℕ) {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) :
    (cutCoefficients l).pressure n x =
      periodized (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure l n
        (nativeOfFull x) := by
  have he := periodized_cut_eq (2 * CoordinateAlgebra.A SelectedPrimary.h)
    (fun l : SignedLabel B N0 ↦ SelectedPrimary.attachedRawPressure l.1 l.2)
    (fun l y ↦ SelectedPrimary.mem_core_of_attachedRawPressure_ne_zero l.1 l.2 y)
    l n (SelectedSignedGeometry.meanEquiv.symm x.1) x.2
  rw [periodized_pressure_eq l n hx x.2] at he
  simp only [SelectedSignedGeometry.meanEquiv.apply_symm_apply,
    cutCoefficients, LinearWaveBounds.WaveCoefficients.withCutoff] at he ⊢
  exact he.symm

/-- The cut amplitude agrees with the periodized cut velocity near every strip point. -/
theorem cut_amplitude_germ (l : SignedLabel B N0) (n : ℕ) {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) :
    (cutCoefficients l).amplitude n =ᶠ[𝓝 x]
      fun y ↦ periodized (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity l n
        (nativeOfFull y) := by
  filter_upwards [fullStrip.isOpen_domain.mem_nhds hx] with y hy
  exact cut_amplitude_eq l n hy

/-- The cut pressure agrees with the periodized cut pressure near every strip point. -/
theorem cut_pressure_germ (l : SignedLabel B N0) (n : ℕ) {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) :
    (cutCoefficients l).pressure n =ᶠ[𝓝 x]
      fun y ↦ periodized (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure l n
        (nativeOfFull y) := by
  filter_upwards [fullStrip.isOpen_domain.mem_nhds hx] with y hy
  exact cut_pressure_eq l n hy

/-- A copied field supported in the clock core is supported in its copy cell. -/
theorem copied_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : SignedLabel B N0 → Native → E)
    (hs : ∀ l x, f l x ≠ 0 → x.2 ∈ (SelectedPrimary.clockWindow l.2).core)
    (l : SignedLabel B N0) (n : ℕ) (k : TorusInverse.Frequency) :
    support (copied a f l n k) ⊆ (copyCells l).carrier n k := by
  intro x hx
  classical
  by_cases hn : Near l n
  · have hfn : f l (copyPoint l n k x) ≠ 0 := by
      exact fun hz ↦ hx (by simp only [copied, ite_eq_left hn, hz, smul_zero])
    have he := hs l (copyPoint l n k x) hfn
    simp only [copyPoint, SelectedSignedGeometry.copyPoint] at he ⊢
    exact he
  · exact (hx (by simp only [copied, ite_eq_right hn])).elim

/-- The cut native velocity is supported in the clock core. -/
theorem cut_native_velocity_support (l : SignedLabel B N0) (x : Native)
    (hx : cutNativeVelocity l x ≠ 0) : x.2 ∈ (SelectedPrimary.clockWindow l.2).core := by
  apply SelectedPrimary.mem_core_of_attachedRawVelocity_ne_zero l.1 l.2 x
  exact fun hz ↦ hx (by simp only [cutNativeVelocity, hz, map_zero, smul_zero])

/-- The cut native pressure is supported in the clock core. -/
theorem cut_native_pressure_support (l : SignedLabel B N0) (x : Native)
    (hx : cutNativePressure l x ≠ 0) : x.2 ∈ (SelectedPrimary.clockWindow l.2).core := by
  apply SelectedPrimary.mem_core_of_attachedRawPressure_ne_zero l.1 l.2 x
  exact fun hz ↦ hx (by simp only [cutNativePressure, hz, smul_zero])

/-- Every point has either a controlled native copy, or a
neighborhood on which both input coefficients vanish. -/
theorem input_cover (l : SignedLabel B N0) (n : ℕ) {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) :
    (∃ k, x ∈ controlCell n (l, k)) ∨
      ((cutCoefficients l).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ((cutCoefficients l).pressure n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  have cut_native_zero_germs (l : SignedLabel B N0) {x : Native}
      (hT : 0 < x.1.2.2)
      (hout : x.1 ∉ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
          (SelectedPrimary.choice B N0).prepared.N).carrier l.2 ∨
        SimilarityHomogeneity.chartQ SelectedPrimary.h x.1 ∉ Icc (1 / 2 : ℝ) 2) :
      (cutNativeVelocity l =ᶠ[𝓝 x] fun _ ↦ 0) ∧ (cutNativePressure l =ᶠ[𝓝 x] fun _ ↦ 0) := by
    have hz : (SelectedPrimary.outerRawVelocity l.1 l.2 =ᶠ[𝓝 x] fun _ ↦ 0) ∧
        (SelectedPrimary.outerRawPressure l.1 l.2 =ᶠ[𝓝 x] fun _ ↦ 0) := by
      have hh :
          (NativeBandExtension.bandVelocity SelectedPrimary.certificate SelectedPrimary.modulation
            (SelectedPrimary.choice B N0).prepared SelectedPrimary.slots.radius_pos
            SelectedPrimary.radialVector SelectedPrimary.temporalVector l.1 l.2 =ᶠ[𝓝 x]
              fun _ ↦ 0) ∧
          (NativeBandExtension.bandPressure SelectedPrimary.certificate SelectedPrimary.modulation
            (SelectedPrimary.choice B N0).prepared SelectedPrimary.slots.radius_pos
            SelectedPrimary.radialVector SelectedPrimary.temporalVector l.1 l.2 =ᶠ[𝓝 x]
              fun _ ↦ 0) := by
        rcases hout with hp | hq
        · exact NativeBandExtension.band_pair_zero_germ_cell SelectedPrimary.certificate
            SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
            SelectedPrimary.slots.radius_pos SelectedPrimary.radialVector
            SelectedPrimary.temporalVector l.1 l.2 hT hp
        · exact NativeBandExtension.band_pair_zero_germ_factor SelectedPrimary.certificate
            SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared
            SelectedPrimary.slots.radius_pos SelectedPrimary.radialVector
            SelectedPrimary.temporalVector l.1 l.2
            (NativeBandExtension.factor_zero_germ_band SelectedPrimary.certificate
              SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared l.2 hT hq)
      simpa only [SelectedPrimary.bandVelocity_eq, SelectedPrimary.bandPressure_eq] using hh
    constructor
    · filter_upwards [hz.1] with y hy
      simp only [cutNativeVelocity, SelectedPrimary.attachedRawVelocity,
        WaveEdgeExtension.nativeExtension, WaveEdgeExtension.extension, hy, ite_self, map_zero,
          smul_zero]
    · filter_upwards [hz.2] with y hy
      simp only [cutNativePressure, SelectedPrimary.attachedRawPressure,
        WaveEdgeExtension.nativeExtension, WaveEdgeExtension.extension, hy, ite_self, smul_zero]
  classical
  have ha := cut_amplitude_germ l n hx
  have hp := cut_pressure_germ l n hx
  have hsA := copied_support (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity
    cut_native_velocity_support l n
  have hsP := copied_support (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure
    cut_native_pressure_support l n
  by_cases hn : Near l n
  · by_cases he : ∃ k, nativeOfFull x ∈ (copyCells l).carrier n k
    · obtain ⟨k, hk⟩ := he
      have hcore : (fullCopy l n k x).2 ∈ (SelectedPrimary.clockWindow l.2).core := by
        simp only [fullCopy, copyPoint, SelectedSignedGeometry.copyPoint] at hk ⊢
        exact hk
      by_cases hc : (fullCopy l n k x).1 ∈
          (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
            (SelectedPrimary.choice B N0).prepared.N).carrier l.2 ∧
        SimilarityHomogeneity.chartQ SelectedPrimary.h (fullCopy l n k x).1 ∈ Icc (1 / 2 : ℝ) 2
      · exact Or.inl ⟨k, hn, hc.1, hcore, hc.2⟩
      · right
        have hz := cut_native_zero_germs l (x := fullCopy l n k x)
          (copyPoint_radial l n k (x := nativeOfFull x) hx).1 (not_and_or.mp hc)
        have ht : Tendsto (fullCopy l n k) (𝓝 x) (𝓝 (fullCopy l n k x)) :=
          ((copyPoint_smooth l n k).continuous.comp nativeOfFull.continuous).continuousAt
        have hAz := hz.1.comp_tendsto ht
        have hPz := hz.2.comp_tendsto ht
        have hAg := (PeriodizedWaveBounds.copySum_germ (copyCells l) n
          (copied (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity l n) hsA
            hk).comp_tendsto
            nativeOfFull.continuous.continuousAt
        have hPg := (PeriodizedWaveBounds.copySum_germ (copyCells l) n
          (copied (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure l n) hsP
            hk).comp_tendsto
            nativeOfFull.continuous.continuousAt
        constructor
        · filter_upwards [ha, hAg, hAz] with y hay hgy hzy
          rw [hay]
          refine hgy.trans ?_
          simp only [Function.comp_apply, copied, ite_eq_left hn]
          change coefficientScale (CoordinateAlgebra.A SelectedPrimary.h) l n •
            cutNativeVelocity l (fullCopy l n k y) = 0
          rw [show cutNativeVelocity l (fullCopy l n k y) = 0 from hzy, smul_zero]
        · filter_upwards [hp, hPg, hPz] with y hpy hgy hzy
          rw [hpy]
          refine hgy.trans ?_
          simp only [Function.comp_apply, copied, ite_eq_left hn]
          change coefficientScale (2 * CoordinateAlgebra.A SelectedPrimary.h) l n •
            cutNativePressure l (fullCopy l n k y) = 0
          rw [show cutNativePressure l (fullCopy l n k y) = 0 from hzy, smul_zero]
    · right
      have hAg := (PeriodizedWaveBounds.copySum_zero_germ (copyCells l) n
        (copied (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity l n) hsA
        (not_exists.mp he)).comp_tendsto nativeOfFull.continuous.continuousAt
      have hPg := (PeriodizedWaveBounds.copySum_zero_germ (copyCells l) n
        (copied (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure l n) hsP
        (not_exists.mp he)).comp_tendsto nativeOfFull.continuous.continuousAt
      exact ⟨ha.trans hAg, hp.trans hPg⟩
  · right
    constructor
    · filter_upwards [ha] with y hy
      simpa only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero]
        using hy
    · filter_upwards [hp] with y hy
      simpa only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_right hn, tsum_zero]
        using hy

end SupportCover

section UniformOutputs

variable {B N0 : ℕ}

/-- The curl corrections of the cut coefficients form a uniform wave class of order `1 - kappa`. -/
theorem chart_curl_uniform : LabelSumBounds.UniformWaveClass fullStrip
    (fullEnvelope (B := B) (N0 := N0)) (1 - ChartScales.kappa)
    (fun l ↦ (cutCoefficients l).curlCorrection fullStrip (directions B)) := by
  have local_curl : LocalizedWaveBounds.LocalWave fullStrip
      (controlCell (B := B) (N0 := N0)) (fun n i ↦ fullEnvelope i.1 n) (1 - ChartScales.kappa)
      (fun n i ↦ (cutCoefficients i.1).curlCorrection fullStrip (directions B) n) := by
    convert! local_inputs.curlCorrection_class (normalFloor_pos B N0)
      (fun _ _ _ hx hc ↦ (cutFamily_normal_range hx hc).1)
      (fun _ _ _ hx hc ↦ (cutFamily_normal_range hx hc).2)
      inverse_carrier_local using 1
    norm_num
  have hj : PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun l n x ↦ Real.sqrt (fullStrip.zeta x) * fullEnvelope l n x)
      (1 - ChartScales.kappa) (fun (l : SignedLabel B N0) n k ↦ controlCell n (l, k))
      (fun l n _k ↦ (cutCoefficients l).curlCorrection fullStrip (directions B) n) :=
    local_curl.to_uniformLocalJets
  apply PeriodizedWaveBounds.uniformClass_of_local_germs
    (fun l n x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (fullEnvelope_nonneg l n x)) hj
  intro l n x hx
  rcases input_cover l n hx with ⟨k, hk⟩ | ⟨ha, hp⟩
  · exact Or.inl ⟨k, hk, Filter.EventuallyEq.rfl⟩
  · exact Or.inr ((cutFamily (B := B) (N0 := N0)).outputs_zero_germs fullStrip (directions B)
      (i := (l, 0)) ha hp).1

/-- The exact amplitude minus the cut amplitude is a uniform wave class of order `1 - kappa`. -/
theorem chart_difference_uniform : LabelSumBounds.UniformWaveClass fullStrip
    (fullEnvelope (B := B) (N0 := N0)) (1 - ChartScales.kappa)
    (fun l n x ↦ (SelectedPrimary.piece region l.1 l.2).exactCoefficients.amplitude n x -
      (cutCoefficients l).amplitude n x) := by
  apply chart_curl_uniform.congr
  intro l n x _
  simp only [PrimaryPiece.exactCoefficients, SelectedPrimary.piece,
    LinearWaveBounds.WaveCoefficients.corrected, LinearWaveBounds.WaveCoefficients.addAmplitude,
    cutCoefficients, add_sub_cancel_left]
  rfl

/-- The linear good parts of the primary pieces form a uniform wave class of order `1 - 3 kappa`. -/
theorem chart_good_uniform : LabelSumBounds.UniformWaveClass fullStrip
    (fullEnvelope (B := B) (N0 := N0)) (1 - 3 * ChartScales.kappa)
    (fun l ↦ (SelectedPrimary.piece region l.1 l.2).linearGood) := by
  have cutFamily_good_eq :
      (cutFamily (B := B) (N0 := N0)).retainedGood fullStrip (directions B) =
        fun n i ↦ (SelectedPrimary.piece region i.1.1 i.1.2).linearGood n := by
    funext n i x
    simp only [LocalizedWaveBounds.WaveFamily.retainedGood,
      LocalizedWaveBounds.WaveFamily.principalVelocity, LocalizedWaveBounds.WaveFamily.remainder,
      LocalizedWaveBounds.WaveFamily.addAmplitude, LocalizedWaveBounds.WaveFamily.curlCorrection,
      LocalizedWaveBounds.WaveFamily.coefficients, cutFamily,
      LocalizedWaveBounds.WaveFamily.ofCoefficients, cutCoefficients,
      PrimaryPiece.linearGood, SelectedPrimary.piece,
        LinearWaveBounds.WaveCoefficients.constructedGood,
      LinearWaveBounds.WaveCoefficients.goodCoefficient,
        LinearWaveBounds.WaveCoefficients.principalVelocity,
      LinearWaveBounds.WaveCoefficients.remainder, LinearWaveBounds.WaveCoefficients.addAmplitude,
      LinearWaveBounds.WaveCoefficients.withCutoff, directions, fullStrip, strip]
  have hg : LocalizedWaveBounds.LocalWave fullStrip (controlCell (B := B) (N0 := N0))
      (fun n i ↦ fullEnvelope i.1 n) (1 - 3 * ChartScales.kappa)
      (cutFamily.retainedGood fullStrip (directions B)) := by
    convert! local_inputs.retainedGood_class
      (show ChartScales.kappa ≤ 1 / 2 by norm_num [ChartScales.kappa])
      (normalFloor_pos B N0) (fun _ _ _ hx hc ↦ (cutFamily_normal_range hx hc).1)
      (fun _ _ _ hx hc ↦ (cutFamily_normal_range hx hc).2) inverse_carrier_local using 1
    norm_num
  rw [cutFamily_good_eq] at hg
  have hj : PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun l n x ↦ Real.sqrt (fullStrip.zeta x) * fullEnvelope l n x)
      (1 - 3 * ChartScales.kappa) (fun (l : SignedLabel B N0) n k ↦ controlCell n (l, k))
      (fun l n _k ↦ (SelectedPrimary.piece region l.1 l.2).linearGood n) :=
    hg.to_uniformLocalJets
  apply PeriodizedWaveBounds.uniformClass_of_local_germs
    (fun l n x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (fullEnvelope_nonneg l n x)) hj
  intro l n x hx
  rcases input_cover l n hx with ⟨k, hk⟩ | ⟨ha, hp⟩
  · exact Or.inl ⟨k, hk, Filter.EventuallyEq.rfl⟩
  · have hz := ((cutFamily (B := B) (N0 := N0)).outputs_zero_germs fullStrip (directions B)
      (i := (l, 0)) ha hp).2.2
    rw [cutFamily_good_eq] at hz
    exact Or.inr hz

/-- The velocity and pressure of the harmonic blocks of the primary pieces are uniform wave classes
of orders `1/2` and `1`. -/
theorem exact_block_uniform :
    (∀ i m, LabelSumBounds.UniformWaveClass strip (meanEnvelope (B := B) (N0 := N0)) (1 / 2)
      (fun l n x ↦ ((SelectedPrimary.piece region l.1 l.2).harmonicBlock (phase l)
        (angularFrequency l)).velocity n i m x)) ∧
    (∀ m, LabelSumBounds.UniformWaveClass strip (meanEnvelope (B := B) (N0 := N0)) 1
      (fun l n x ↦ ((SelectedPrimary.piece region l.1 l.2).harmonicBlock (phase l)
        (angularFrequency l)).pressure n m x)) :=
  UniformBlockBounds.blockOfCoefficients_product_uniform
    (fun l : SignedLabel B N0 ↦ (SelectedPrimary.piece region l.1 l.2).exactCoefficients)
    angularFrequency (chart_cut_amplitude_uniform.add (chart_curl_uniform.mono_exponent
      (show (1 / 2 : ℝ) ≤ 1 - ChartScales.kappa by norm_num [ChartScales.kappa])))
    chart_cut_pressure_uniform

end UniformOutputs

end NavierStokes.SelectedPrimaryBounds
