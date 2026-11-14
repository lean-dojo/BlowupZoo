/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Coherence
import NavierStokes.Original.Iteration.Cycle.MeanEquation
import NavierStokes.Mean.Local.LiftedResidual

/-!
# The initialized mean equation and incompressibility

The exact mean balances (8.3) and Proposition 8.1 need the velocity to be exactly divergence-free
and its oscillating part to have zero angular mean. Definition 9.4 records both for every finite
correction state. Both hold for the initialized state of Proposition 9.5 before it is handed to the
initialization consumer, so no `MeanHypotheses` or divergence statement is an input. The base is
divergence-free after scaling to each chart, every primary piece is an exact curl and hence
divergence-free, and the temporal and rank mean updates do not change the divergence. The angular
harmonics of the pieces are smooth, periodic and of zero mean, which gives the angular data and the
local hypotheses of the nonlinear angular-mean identity. Components of coordinate derivatives come
from LeanPDE's rule for `partialDeriv` under a continuous linear map.

## Main definitions

* `componentDivergence`: the cylindrical divergence of a real vector field along given
  direction fields.

## Main results

* `base_divergence`: the lifted base velocity is divergence-free.
* `piece_divergence`: each primary piece is divergence-free on the positive radial chart.
* `initialized_angularData`: the initialized state has the angular regularity `AngularData`.
* `initialized_meanHypotheses`: the initialized state satisfies the local hypotheses of the
  nonlinear angular-mean identity.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 9.4: exactly divergence-free velocity corrections and `⟨w⟩θ = 0` in (9.7);
  Proposition 8.1: the exact mean balances (8.3).
-/

noncomputable section

namespace NavierStokes.SelectedInitialMeanEquation

open Set Function Filter HarmonicCalculus
open CorrectionState CorrectionStep MeanIncrementBounds
open CorrectionInitialization.SelectedPrimary
open scoped Topology ContDiff BigOperators

/-- The native strip of the standard region. -/
noncomputable def strip : WeightedClasses.StripData Point :=
  BaseContextAssembly.nativeStrip nominal standardRegion

/-- Points of the strip domain lie in the slow domain of the standard region. -/
private theorem strip_to_slow {x : Point} (hx : x ∈ strip.domain) :
    x ∈ PhysicalMeanDomain.slowDomain standardRegion.carrier :=
  ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).1

/-- Points of the strip domain have positive radius. -/
private theorem strip_radius {x : Point} (hx : x ∈ strip.domain) : 0 < x.1 :=
  BaseContextAssembly.nativeStrip_radius nominal standardRegion hx

/-- Points of the strip domain have positive time. -/
theorem strip_time {x : Point} (hx : x ∈ strip.domain) : 0 < x.2.1.1 :=
  BaseContextAssembly.nativeStrip_time nominal standardRegion hx

/-! ## First derivatives of the physical base -/

/-- The cylindrical divergence `∂_r a_r + a_r / R + (∂_θ a_θ) / R + ∂_z a_z` of a real vector field,
with the three derivatives taken along the given direction fields. -/
noncomputable def componentDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → ℝ) (Vr Vθ Vz : E → E) (a : E → Fin 3 → ℝ) (x : E) : ℝ :=
  along Vr (fun y ↦ a y 0) x + a x 0 / R x +
    along Vθ (fun y ↦ a y 1) x / R x + along Vz (fun y ↦ a y 2) x

/-- If the complex cylindrical divergence of the complexified field vanishes, so does the real
component divergence. -/
private theorem componentDivergence_of_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → ℝ) (Vr Vθ Vz : E → E) {a : E → Fin 3 → ℝ} {x : E}
    (hz : cylindricalDivergence R Vr Vθ Vz (fun y i ↦ (a y i : ℂ)) x = 0) :
    componentDivergence R Vr Vθ Vz a x = 0 := by
  have he := congrArg Complex.re hz
  simpa only [cylindricalDivergence, along_ofReal, map_add, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re, componentDivergence, div_eq_mul_inv, mul_comm] using he

/-- The component divergence of a finite sum of differentiable fields is the sum of their
divergences. -/
private theorem componentDivergence_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ι) (R : E → ℝ) (Vr Vθ Vz : E → E) {a : ι → E → Fin 3 → ℝ} {x : E}
    (ha : ∀ j ∈ J, ∀ i, DifferentiableAt ℝ (fun y ↦ a j y i) x) :
    componentDivergence R Vr Vθ Vz (fun y i ↦ ∑ j ∈ J, a j y i) x =
      ∑ j ∈ J, componentDivergence R Vr Vθ Vz (a j) x := by
  simp only [componentDivergence,
    ParticularWaveAssembly.along_finset_sum J Vr (fun j y ↦ a j y 0) (fun j hj ↦ ha j hj 0),
    ParticularWaveAssembly.along_finset_sum J Vθ (fun j y ↦ a j y 1) (fun j hj ↦ ha j hj 1),
    ParticularWaveAssembly.along_finset_sum J Vz (fun j y ↦ a j y 2) (fun j hj ↦ ha j hj 2),
    Finset.sum_div, Finset.sum_add_distrib]

/-- Fields that agree on an open set have the same component divergence there. -/
private theorem componentDivergence_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (R : E → ℝ) (Vr Vθ Vz : E → E)
    {a b : E → Fin 3 → ℝ} (he : EqOn a b U) {x : E} (hx : x ∈ U) :
    componentDivergence R Vr Vθ Vz a x = componentDivergence R Vr Vθ Vz b x := by
  have hd (V : E → E) (i : Fin 3) :=
    along_congr (V := V) hU (fun y hy ↦ congrFun (he hy) i) hx
  simp only [componentDivergence, hd, he hx]

/-- Under a scaled pullback `Γ` with length factor `l` and value factor `v`, the component
divergence transforms by the factor `v l`. -/
private theorem componentDivergence_pullback {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {U : Set F} {Γ : E → F} {l v : ℝ}
    {R : F → ℝ} {Vr Vθ Vz Vt : F → F} {Sr Sθ Sz St : E → E} {r : E → ℝ}
    (G : PhysicalResidualBridge.PullbackData Ω U Γ l v R Vr Vθ Vz Vt Sr Sθ Sz St r)
    (hl : l ≠ 0) {a : F → Fin 3 → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U) {x : E} (hx : x ∈ Ω) (hr : r x ≠ 0) :
    componentDivergence r Sr Sθ Sz (fun y i ↦ v * a (Γ y) i) x =
      v * l * componentDivergence R Vr Vθ Vz a (Γ x) := by
  have hΓ := (G.smooth.contDiffAt (G.source_open.mem_nhds hx)).differentiableAt (by simp)
  have hd i := ((ha i).contDiffAt (G.target_open.mem_nhds (G.mapsTo hx))).differentiableAt (by simp)
  have ht : fderiv ℝ Γ x (Sθ x) = (1 : ℝ) • Vθ (Γ x) := by
    simpa only [one_smul] using G.angular x hx
  simp only [componentDivergence,
    PhysicalResidualBridge.along_scaled_pull v l hΓ (hd 0) (G.radial x hx),
    PhysicalResidualBridge.along_scaled_pull v 1 hΓ (hd 1) ht,
    PhysicalResidualBridge.along_scaled_pull v l hΓ (hd 2) (G.axial x hx), G.radius x hx]
  field_simp [hl, hr]

/-- In Cartesian coordinates the component divergence is the usual divergence of the spatial
field. -/
private theorem coordinate_divergence_eq {a : ProblemStatement.SpaceTime → ℝ^3}
    {t : ℝ} {q : ℝ^3} (ha : DifferentiableAt ℝ a (t, q)) :
    componentDivergence LinearWaveResidual.coordinateRadius
      (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
      (LinearWaveResidual.spaceDirection 2) (fun z i ↦ a z i) (t,q) =
      CylindricalResidual.vectorDivergence (fun y ↦ a (t,y)) q := by
  have hs := ha.comp q (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hd (i j : Fin 3) :
      along (LinearWaveResidual.spaceDirection i) (fun z ↦ a z j) (t,q) =
        ∂[i] (fun y ↦ a (t,y)) q j := by
    have hc : DifferentiableAt ℝ (fun z ↦ a z j) (t,q) := by fun_prop
    rw [LinearWaveResidual.along_space_slice hc]
    exact (AxisymmetricFields.projection j).partialDeriv_comp i hs
  simp only [componentDivergence, hd, LinearWaveResidual.coordinateRadius,
    CylindricalResidual.vectorDivergence]

/-- When the context operators match a scaled graph at `(t, z)`, the lifted radial direction is the
graph radial direction. -/
private theorem radialDirection_match {c : Context Point} {G : PhysicalResidualBridge.ScaledGraph}
    {n : ℕ} (H : PhysicalResidualTZ.MatchesAtTZ c.operators G n) :
    LiftedMeanResidual.radialDirection c n = PhysicalResidualTZ.graphRadialTZ G := by
  funext x
  simp [LiftedMeanResidual.radialDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.radialVector, H.eR, H.frequency, H.profile, H.vR,
    PhysicalResidualTZ.graphRadialTZ_eq, PhysicalResidualBridge.ScaledGraph.radial]
  rfl

/-- When the context operators match a scaled graph at `(t, z)`, the lifted axial direction is the
graph axial direction. -/
private theorem axialDirection_match {c : Context Point} {G : PhysicalResidualBridge.ScaledGraph}
    {n : ℕ} (H : PhysicalResidualTZ.MatchesAtTZ c.operators G n) :
    LiftedMeanResidual.axialDirection c n = PhysicalResidualTZ.graphAxialTZ G := by
  funext x
  simp [LiftedMeanResidual.axialDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.axialVector, H.epsilon, H.eZ, PhysicalResidualTZ.graphAxialTZ_apply]

/-- The base velocity at scale `Q n` is divergence-free on the base residual domain, in the
coordinates of the common graph. -/
private theorem scaled_base_divergence (B n : ℕ) {x : Full} (hx : x ∈ SelectedBaseResidual.domain) :
    componentDivergence PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualTZ.graphRadialTZ (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (CorrectionInitialization.CommonWindow.index h n))) PhysicalResidualTZ.graphAngularTZ
      (PhysicalResidualTZ.graphAxialTZ (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (CorrectionInitialization.CommonWindow.index h n)))
      (SelectedBaseResidual.velocityAtScale certificate modulation upper B (ChartScales.Q n)) x =
          0 := by
  let a : ProblemStatement.SpaceTime → ℝ^3 :=
    CylindricalResidual.velocityComponents (AnnularSlowBase.velocity certificate modulation upper B)
  have ha : ContDiffOn ℝ ∞ a BaseResidual.past :=
    SelectedBaseResidual.velocityComponents_smooth
      (AnnularSlowBase.velocity_smooth certificate modulation upper B)
  have hac (i : Fin 3) : ContDiffOn ℝ ∞ (fun z ↦ a z i) BaseResidual.past := by fun_prop
  have hs := componentDivergence_pullback
    (SelectedBaseResidual.cylinderPullback (ChartScales.Q_pos n) h
      (CorrectionInitialization.CommonWindow.index h n)) (Real.sqrt_pos.2 (ChartScales.Q_pos n)).ne'
    hac hx hx.1.ne'
  have ht : (SelectedBaseResidual.cylinderPoint h (ChartScales.Q n) x).1 < 1 :=
    SelectedBaseResidual.physicalPoint_time (h := h) (ChartScales.Q_pos n) hx.2
  have hq : 0 < (SelectedBaseResidual.cylinderPoint h (ChartScales.Q n) x).2 0 := by
    simpa only [SelectedBaseResidual.cylinderPoint, AxisymmetricResidual.pack_zero] using
      mul_pos (Real.sqrt_pos.2 (ChartScales.Q_pos n)) hx.1
  have hda :=
    (ha.contDiffAt (BaseResidual.past_isOpen.mem_nhds ⟨ht, mem_univ _⟩)).differentiableAt (by simp)
  have hmem :
      ((SelectedBaseResidual.cylinderPoint h (ChartScales.Q n) x).1,
        CylindricalResidual.chart (SelectedBaseResidual.cylinderPoint h (ChartScales.Q n) x).2) ∈
        BaseResidual.past := ⟨ht, mem_univ _⟩
  have hu : DifferentiableAt ℝ (AnnularSlowBase.velocity certificate modulation upper B)
      ((SelectedBaseResidual.cylinderPoint h (ChartScales.Q n) x).1,
        CylindricalResidual.chart (SelectedBaseResidual.cylinderPoint h (ChartScales.Q n) x).2) :=
    ((AnnularSlowBase.velocity_smooth certificate modulation upper B).contDiffAt
    (BaseResidual.past_isOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hv : componentDivergence LinearWaveResidual.coordinateRadius
      (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
      (LinearWaveResidual.spaceDirection 2) (fun z i ↦ a z i)
      (SelectedBaseResidual.cylinderPoint h (ChartScales.Q n) x) = 0 := by
    exact (coordinate_divergence_eq hda).trans ((CylindricalResidual.divergence_cylindrical
      (hu.comp _ (differentiableAt_const _ |>.prodMk differentiableAt_id)) hq).symm.trans
      (AnnularSlowBase.divergence_zero certificate modulation upper B ht _))
  rw [hv, mul_zero] at hs
  simp only [a,
    CylindricalResidual.velocityComponents, CylindricalResidual.components,
    SelectedBaseResidual.cylinderPoint, AxisymmetricResidual.pack_one] at hs ⊢
  exact hs

/-- The lifted base velocity is divergence-free on the cylinder over the strip. -/
private theorem base_divergence (B n : ℕ) {x : Full}
    (hx : x ∈ HarmonicResidual.liftDomain strip.domain) :
    LiftedMeanResidual.realDivergence
      (LiftedMeanResidual.liftScalar (commonContext B).operators.radius)
      (LiftedMeanResidual.radialDirection (commonContext B) n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection (commonContext B) n)
      (LiftedMeanResidual.baseLift (commonContext B) n) x = 0 := by
  have hx' : x ∈ SelectedBaseResidual.domain := ⟨strip_radius hx.1, strip_time hx.1⟩
  have he := componentDivergence_congr SelectedBaseResidual.domain_open
    PhysicalResidualBridge.ScaledGraph.radius
    (PhysicalResidualTZ.graphRadialTZ (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
      (CorrectionInitialization.CommonWindow.index h n))) PhysicalResidualTZ.graphAngularTZ
    (PhysicalResidualTZ.graphAxialTZ (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
      (CorrectionInitialization.CommonWindow.index h n)))
    (fun y hy ↦
      SelectedBaseResidual.velocityAtScale_eq_baseComponents certificate modulation upper B
        (CorrectionInitialization.CommonWindow.index h) n hy) hx'
  have hz := scaled_base_divergence B n hx'
  rw [he] at hz
  have HM : PhysicalResidualTZ.MatchesAtTZ (commonContext B).operators
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (CorrectionInitialization.CommonWindow.index h n)) n :=
    CommonBaseContext.operators_match_physical h (CorrectionInitialization.CommonWindow.index h)
      (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
      (PrimaryTargetBounds.radii_ordered nominal) n
  rw [radialDirection_match HM, axialDirection_match HM]
  exact hz

/-! ## The primary sum is divergence free -/

/-- Points of the strip domain lie in the positive domain of the standard region. -/
private theorem strip_to_positive {x : Point} (hx : x ∈ strip.domain) :
    x ∈ LocalRankDefect.positiveDomain standardRegion.carrier :=
  ⟨strip_radius hx, strip_to_slow hx⟩

/-- The velocity of each primary piece is divergence-free on the positive radial chart, since it is
an exact curl (Lemma 7.7). -/
private theorem piece_divergence {B N0 : ℕ} (l : Label B N0 × Fin 2) (n : ℕ) {x : Full}
    (hx : x ∈ SelectedPrimaryCoherence.positiveRadialChart) :
    componentDivergence (fun y : Full ↦ y.1.1)
      (LiftedMeanResidual.radialDirection (commonContext B) n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection (commonContext B) n)
      ((SelectedInitialCoherence.pieces B N0 l).velocity n) x = 0 := by
  have hz := SelectedPrimaryCoherence.piece_full_divergence standardRegion l.2 l.1 n hx
  have hr : (PrimaryResidualClass.directions (commonContext B)).radialField n =
      LiftedMeanResidual.radialDirection (commonContext B) n := by
    funext y
    simp [PrimaryResidualClass.directions, LinearWaveBounds.GraphDirections.radialField,
      LiftedMeanResidual.radialDirection, LiftedMeanResidual.radialVector,
      HarmonicResidual.liftDirection, smul_smul]
  have hzz : (PrimaryResidualClass.directions (commonContext B)).axialField
      (piece standardRegion l.2 l.1).strip n =
        LiftedMeanResidual.axialDirection (commonContext B) n := by
    funext y
    simp [PrimaryResidualClass.directions, LinearWaveBounds.GraphDirections.axialField,
      LiftedMeanResidual.axialDirection, LiftedMeanResidual.axialVector,
      HarmonicResidual.liftDirection]
    rfl
  rw [hr, hzz] at hz
  exact componentDivergence_of_complex _ _ _ _ hz

/-- The oscillating seed velocity, the sum of the primary piece velocities, is divergence-free on
the cylinder over the strip. -/
private theorem seed_oscillation_divergence (B N0 n : ℕ) {x : Full}
    (hx : x ∈ HarmonicResidual.liftDomain strip.domain) :
    LiftedMeanResidual.realDivergence
      (LiftedMeanResidual.liftScalar (commonContext B).operators.radius)
      (LiftedMeanResidual.radialDirection (commonContext B) n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection (commonContext B) n)
      ((SelectedInitialCoherence.seed B N0).oscillation n) x = 0 := by
  change componentDivergence (fun y : Full ↦ y.1.1) _ _ _
    (fun y i ↦ ∑ l ∈ activeLabels standardRegion B N0 n,
      (SelectedInitialCoherence.pieces B N0 l).velocity n y i) x = 0
  rw [componentDivergence_sum _ _ _ _ _ (fun l _ i ↦
    ((contDiffOn_pi.mp
      (SelectedPrimaryCoherence.piece_velocity_smooth standardRegion l.2 l.1 n) i).contDiffAt
      (SelectedPrimaryCoherence.isOpen_positiveChart.mem_nhds (strip_time hx.1))).differentiableAt
        (by simp))]
  exact Finset.sum_eq_zero (fun l _ ↦ piece_divergence l n ⟨strip_radius hx.1, strip_time hx.1⟩)

/-- Initialization does not change the oscillating velocity of the seed. -/
private theorem initialized_oscillation (B N0 : ℕ) :
    (SelectedInitialCoherence.initialized B N0).oscillation =
      (SelectedInitialCoherence.seed B N0).oscillation :=
  CorrectionInitialization.GaugeInitialization.initializedBands_oscillation _ _ _ _ _ _ _ _ _

/-- The primary state is divergence-free on the cylinder over the strip. -/
private theorem primary_fullDivergence (B N0 n : ℕ) {x : Full}
    (hx : x ∈ HarmonicResidual.liftDomain strip.domain) :
    fullDivergence (commonContext B) (SelectedInitialCoherence.primary B N0) n x = 0 := by
  have he : (SelectedInitialCoherence.primary B N0).totalVelocity (commonContext B) n =
      fun y ↦ LiftedMeanResidual.baseLift (commonContext B) n y +
        (SelectedInitialCoherence.seed B N0).oscillation n y := by
    funext y i
    fin_cases i <;> simp [State.totalVelocity, SelectedInitialCoherence.primary,
      CorrectionInitialization.GaugeInitialization.primaryBands, VariableGaugeMean.reconstructState,
      SelectedInitialCoherence.seed, CorrectionInitialization.bandSeed, LiftedMeanResidual.baseLift,
      LiftedMeanResidual.tripleVector, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hb (i : Fin 3) := (LiftedMeanResidual.liftScalar_smooth
    (LiftedMeanResidual.tripleVector_smooth (GaugeDebtIncrement.smoothTriple_mono
      (SelectedInitialCoherence.common_base_data B).smooth (fun _ hx ↦ strip_to_positive hx)) n i))
  have hw (i : Fin 3) : ContDiffOn ℝ ∞
      (fun y ↦ (SelectedInitialCoherence.seed B N0).oscillation n y i)
        (HarmonicResidual.liftDomain strip.domain) :=
    (SelectedInitialCoherence.seed_smooth B N0 n i).mono
      (fun _ hy ↦ ⟨strip_to_slow hy.1, hy.2⟩)
  unfold fullDivergence
  rw [he, LiftedMeanResidual.realDivergence_add _ _ _ _
    (a := LiftedMeanResidual.baseLift (commonContext B) n)
    (b := (SelectedInitialCoherence.seed B N0).oscillation n)
    (fun i ↦
      ((hb i).contDiffAt
        ((HarmonicResidual.liftDomain_open strip.isOpen_domain).mem_nhds hx)).differentiableAt
        (by simp))
    (fun i ↦
      ((hw i).contDiffAt
        ((HarmonicResidual.liftDomain_open strip.isOpen_domain).mem_nhds hx)).differentiableAt
        (by simp))]
  exact (congrArg₂ (fun a b : ℝ ↦ a + b) (base_divergence B n hx)
    (seed_oscillation_divergence B N0 n hx)).trans (zero_add 0)

/-! ## Angular harmonics and the retained errors -/

section Angular

variable {B N0 : ℕ}

/-- The conjugate-pair harmonic of index `0` vanishes. -/
private theorem conjugatePair_zero (a : Point → ℂ) (x : Point) :
    ErrorHarmonics.conjugatePair 1 a 0 x = 0 := by
  classical
  change Finsupp.single (1 : ℤ) (fun y ↦ a y / 2) 0 x +
    (starRingEnd ℂ) (Finsupp.single (1 : ℤ) (fun y ↦ a y / 2) 0 x) = 0
  simp

/-- The oscillating seed velocity has zero angular mean, since each piece carries only the
harmonic of index `1` and its conjugate. -/
private theorem seed_velocity_mean_zero (n : ℕ) (x : Point) (i : Fin 3) :
    angularAverage (fun k p ↦ (SelectedInitialCoherence.seed B N0).oscillation k p i) n x = 0 := by
  change HarmonicResidual.realAngularMean (fun θ ↦
    ∑ l ∈ activeLabels standardRegion B N0 n,
      (SelectedInitialCoherence.pieces B N0 l).velocity n (x, θ) i) = 0
  rw [HarmonicResidual.realAngularMean_sum _ _ fun l _ ↦ by
    rw [← (SelectedInitialCoherence.primaryBlock_represents l).1]
    exact Complex.continuous_re.comp (HarmonicFields.field_angular_continuous _ _ _ _ _)]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← (SelectedInitialCoherence.primaryBlock_represents l).1]
  change HarmonicResidual.realAngularMean (fun θ ↦
    (HarmonicFields.field ((SelectedInitialCoherence.primaryBlock l).velocity n i)
      ((SelectedInitialCoherence.primaryBlock l).frequency n)
      ((SelectedInitialCoherence.primaryBlock l).phase n)
      ((SelectedInitialCoherence.primaryBlock l).angularFrequency n) (x, θ)).re) = 0
  trans (((SelectedInitialCoherence.primaryBlock l).velocity n i) 0 x).re
  · exact HarmonicResidual.realAngularMean_field _ _ _
      (SelectedInitialCoherence.angularMode_ne_zero l n) x
  · simp [SelectedInitialCoherence.primaryBlock,
      CorrectionInitialization.PrimaryPiece.harmonicBlock,
      CorrectionInitialization.PrimaryHarmonics.block, conjugatePair_zero]

/-- The oscillating seed pressure has zero angular mean. -/
private theorem seed_pressure_mean_zero (n : ℕ) (x : Point) :
    angularAverage (SelectedInitialCoherence.seed B N0).oscillatoryPressure n x = 0 := by
  change HarmonicResidual.realAngularMean (fun θ ↦
    ∑ l ∈ activeLabels standardRegion B N0 n,
      (SelectedInitialCoherence.pieces B N0 l).pressure n (x, θ)) = 0
  rw [HarmonicResidual.realAngularMean_sum _ _ fun l _ ↦ by
    rw [← (SelectedInitialCoherence.primaryBlock_represents l).2]
    exact Complex.continuous_re.comp (HarmonicFields.field_angular_continuous _ _ _ _ _)]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← (SelectedInitialCoherence.primaryBlock_represents l).2]
  change HarmonicResidual.realAngularMean (fun θ ↦
    (HarmonicFields.field ((SelectedInitialCoherence.primaryBlock l).pressure n)
      ((SelectedInitialCoherence.primaryBlock l).frequency n)
      ((SelectedInitialCoherence.primaryBlock l).phase n)
      ((SelectedInitialCoherence.primaryBlock l).angularFrequency n) (x, θ)).re) = 0
  trans (((SelectedInitialCoherence.primaryBlock l).pressure n) 0 x).re
  · exact HarmonicResidual.realAngularMean_field _ _ _
      (SelectedInitialCoherence.angularMode_ne_zero l n) x
  · simp [SelectedInitialCoherence.primaryBlock,
      CorrectionInitialization.PrimaryPiece.harmonicBlock,
      CorrectionInitialization.PrimaryHarmonics.block, conjugatePair_zero]

end Angular

/-- Initialization does not change the oscillating pressure of the seed. -/
private theorem initialized_oscillatoryPressure (B N0 : ℕ) :
    (SelectedInitialCoherence.initialized B N0).oscillatoryPressure =
      (SelectedInitialCoherence.seed B N0).oscillatoryPressure := by
  change ((SelectedInitialCoherence.seed B N0).oscillatoryPressure + 0) + 0 = _
  simp only [add_zero]

/-- At positive time, the base and total errors of the initialized state are continuous in the
angle. -/
private theorem initialized_errors_angularContinuous (B N0 n : ℕ) {x : Point}
    (hT : 0 < x.2.1.1) (i : Fin 3) :
    Continuous (fun θ : ℝ ↦ (SelectedInitialCoherence.initialized B N0).errors.base n (x, θ) i) ∧
      Continuous
          (fun θ : ℝ ↦ (SelectedInitialCoherence.initialized B N0).errors.total n (x, θ) i) := by
  obtain ⟨hb, hg, ha⟩ :=
    CorrectionInitialization.GaugeInitialization.initializedBands_error_components
      commonGauge rankData h (CorrectionInitialization.CommonWindow.index h) ((0,1),0)
      (commonContext B) (activeLabels standardRegion B N0) (SelectedInitialCoherence.pieces B N0)
      (SelectedInitialCoherence.baseError B)
  change (SelectedInitialCoherence.initialized B N0).errors.base = _ at hb
  change (SelectedInitialCoherence.initialized B N0).errors.gaussian = _ at hg
  change (SelectedInitialCoherence.initialized B N0).errors.aliasError = _ at ha
  have hbc : Continuous
      (fun θ : ℝ ↦ (SelectedInitialCoherence.initialized B N0).errors.base n (x, θ) i) := by
    rw [hb]
    exact SelectedBaseResidual.baseError_angular_continuous certificate modulation upper B n hT i
  have hgc : Continuous
      (fun θ : ℝ ↦ (SelectedInitialCoherence.initialized B N0).errors.gaussian n (x, θ) i) := by
    rw [hg]
    refine continuous_finsetSum _ fun l _ ↦ ?_
    beta_reduce
    rw [← SelectedInitialCoherence.gaussianBlock_represents l]
    exact Complex.continuous_re.comp (HarmonicFields.field_angular_continuous _ _ _ _ _)
  have hac : Continuous
      (fun θ : ℝ ↦ (SelectedInitialCoherence.initialized B N0).errors.aliasError n (x, θ) i) := by
    rw [ha]
    change Continuous (fun _ : ℝ ↦
      VariableGaugeMean.temporalAliasState commonGauge h
        (CorrectionInitialization.CommonWindow.index h)
        (commonContext B) (SelectedInitialCoherence.primary B N0) n (x, 0) i +
      VariableGaugeMean.pressureAliasState commonGauge (commonContext B)
        (SelectedInitialCoherence.ranked B N0) n (x, 0) i)
    exact continuous_const
  exact ⟨hbc, (hbc.add hgc).add hac⟩

/-- The initialized state has the angular regularity `AngularData` on the strip domain. -/
private theorem initialized_angularData (B N0 : ℕ) :
    AngularData strip.domain (SelectedInitialCoherence.initialized B N0) where
  velocity_smooth n i := by
    rw [initialized_oscillation]
    exact (SelectedInitialCoherence.seed_smooth B N0 n i).mono
      (fun _ hx ↦ ⟨strip_to_slow hx.1, hx.2⟩)
  pressure_smooth n := by
    rw [initialized_oscillatoryPressure]
    change ContDiffOn ℝ ∞ (fun p ↦ ∑ l ∈ activeLabels standardRegion B N0 n,
      (SelectedInitialCoherence.pieces B N0 l).pressure n p)
        (HarmonicResidual.liftDomain strip.domain)
    apply ContDiffOn.sum
    intro l _
    exact (SelectedPrimaryCoherence.piece_pressure_smooth standardRegion l.2 l.1 n).mono
      (fun _ hx ↦ strip_time hx.1)
  velocity_periodic n i := by
    rw [initialized_oscillation]
    intro x _ θ
    change (∑ l ∈ activeLabels standardRegion B N0 n,
      (SelectedInitialCoherence.pieces B N0 l).velocity n (x, θ + 2 * Real.pi) i) =
        ∑ l ∈ activeLabels standardRegion B N0 n,
          (SelectedInitialCoherence.pieces B N0 l).velocity n (x, θ) i
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← (SelectedInitialCoherence.primaryBlock_represents l).1]
    exact congrArg Complex.re (HarmonicFields.field_angular_periodic _ _ _ _ _ θ)
  pressure_periodic n := by
    rw [initialized_oscillatoryPressure]
    intro x _ θ
    change (∑ l ∈ activeLabels standardRegion B N0 n,
      (SelectedInitialCoherence.pieces B N0 l).pressure n (x, θ + 2 * Real.pi)) =
        ∑ l ∈ activeLabels standardRegion B N0 n,
          (SelectedInitialCoherence.pieces B N0 l).pressure n (x, θ)
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← (SelectedInitialCoherence.primaryBlock_represents l).2]
    exact congrArg Complex.re (HarmonicFields.field_angular_periodic _ _ _ _ _ θ)
  velocity_mean_zero n x _ i := by
    rw [initialized_oscillation]
    exact seed_velocity_mean_zero n x i
  pressure_mean_zero n x _ := by
    rw [initialized_oscillatoryPressure]
    exact seed_pressure_mean_zero n x
  base_error_continuous n x hx i :=
    (initialized_errors_angularContinuous B N0 n (strip_time hx) i).1
  excluded_continuous n x hx i := (initialized_errors_angularContinuous B N0 n (strip_time hx) i).2

/-- The initialized state satisfies the local hypotheses of the nonlinear angular-mean identity on
the strip domain. No PDE or divergence premise is supplied. -/
theorem initialized_meanHypotheses (B N0 : ℕ) :
    LiftedMeanResidual.MeanHypotheses strip.domain (commonContext B)
      (SelectedInitialCoherence.initialized B N0) := by
  have initialized_fullDivergence (B N0 n : ℕ) {x : Full}
      (hx : x ∈ HarmonicResidual.liftDomain strip.domain) :
      fullDivergence (commonContext B) (SelectedInitialCoherence.initialized B N0) n x = 0 := by
    have temporal_oscillation (B N0 : ℕ) :
        (SelectedInitialCoherence.temporal B N0).oscillation =
          (SelectedInitialCoherence.seed B N0).oscillation := by
      change (SelectedInitialCoherence.seed B N0).oscillation + 0 = _
      exact add_zero _
    have hw : ∀ n i, ContDiffOn ℝ ∞
        (fun p ↦ (SelectedInitialCoherence.seed B N0).oscillation n p i)
          (HarmonicResidual.liftDomain strip.domain) :=
      fun n i ↦ (SelectedInitialCoherence.seed_smooth B N0 n i).mono
        (fun _ hy ↦ ⟨strip_to_slow hy.1, hy.2⟩)
    have hp := totalVelocity_smooth_of_primitive (SelectedInitialCoherence.primary_primitive B N0)
      (fun _ hy ↦ strip_to_positive hy) hw
    have ht := totalVelocity_smooth_of_primitive (SelectedInitialCoherence.temporal_primitive B N0)
      (fun _ hy ↦ strip_to_positive hy) (by simpa only [temporal_oscillation] using hw)
    have hm := temporalStage_fullDivergence_local (SelectedInitialCoherence.primary_primitive B N0)
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (ChartScales.radialExponent_pos h outgoing.data.h_pos.le)
      commonGauge_length rfl h (CorrectionInitialization.CommonWindow.index h) ((0,1),0) ((1,0),0)
      (TorusInverse.vector .temporal) rfl n (strip_to_slow hx.1)
      (strip_radius hx.1).ne' x.2
      (fun i ↦
        ((hp n i).contDiffAt
          ((HarmonicResidual.liftDomain_open strip.isOpen_domain).mem_nhds hx)).differentiableAt
          (by simp))
    have hr := rankStage_fullDivergence_local
      (SelectedInitialCoherence.rank_geometry_of_primitive B _
        (SelectedInitialCoherence.temporal_primitive B N0)) commonGauge_length ((0,1),0) ((1,0),0)
      (TorusInverse.vector .temporal) rfl n (strip_to_slow hx.1)
      (strip_radius hx.1).ne' x.2
      (fun i ↦
        ((ht n i).contDiffAt
          ((HarmonicResidual.liftDomain_open strip.isOpen_domain).mem_nhds hx)).differentiableAt
          (by simp))
    exact hr.trans (hm.trans (primary_fullDivergence B N0 n hx))
  exact meanHypotheses_of_primitive (g := commonGauge)
    (SelectedInitialCoherence.initialized_primitive B N0)
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le)
    commonGauge_length rfl strip.isOpen_domain (fun _ hx ↦ strip_to_positive hx)
    (initialized_angularData B N0) (fun n _ hx ↦ base_divergence B n hx)
    (fun n _ hx ↦ initialized_fullDivergence B N0 n hx)

end NavierStokes.SelectedInitialMeanEquation
