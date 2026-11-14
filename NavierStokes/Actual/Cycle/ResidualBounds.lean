/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Uniform.ResidualJetBounds
import NavierStokes.Actual.Initial.Initialization
import NavierStokes.Actual.Initial.Excluded
import NavierStokes.Mean.Gauge.Bounds.Excluded
import NavierStokes.Actual.Iteration.Ledger
import NavierStokes.Iteration.Endpoint.BaseError
import NavierStokes.Actual.Carrier.Geometry
import NavierStokes.Actual.Carrier.PolarCoverage
import Core.Numerics.CertifiedBounds

/-!
# Residual jet bounds from the cycle invariant

A cycle state satisfying `Invariant σ x` has a full residual that splits into the harmonic
residual sources of the labels, the mean good residual, and the base, Gaussian and alias
errors. Each part obeys native jet bounds of gain `h (1/2 + σ)` with derivative loss `2 h m` on
the lifted strip. The harmonic parts are summed over labels with disjoint carriers, and the
Gaussian zero modes cancel against its vanishing angular mean. A physical realization of the
state (`PhysicalFields`) and the selected dyadic band geometry then turn these into a jet rate
for the Navier-Stokes residual near the origin. Outside the active cone the residual is that of
the base.

## Main definitions

* `Invariant`: the tangent-block invariant of a cycle state at accuracy `σ`.
* `SelectedGeometry`: the dyadic band geometry used to pass from native to physical bounds.
* `PhysicalFields`: a physical realization of a cycle state on the band sources.

## Main results

* `base_exterior_jetRate`: outside the active cone the base residual has jet rates of every order.
* `Invariant.residual_jetRate`: the jet rate of the Navier-Stokes residual near the origin.
* `finite_residual_rates`: the same rate at every stage of an iteration.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.3: the residual decomposition (9.3); Lemma 9.8: the residual bound (9.18) of the
  finite partial sums.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedCycleResidualBounds

open Set Function Filter WeightedClasses CorrectionState CorrectionStep CorrectionInitialization
open LocalPhysicalCopyBounds PhysicalResidualJetBounds LabelSumBounds
open PhysicalWaveSum PhysicalGraphBounds
open scoped Topology ContDiff BigOperators

/-- Points of the domain together with the angle. -/
abbrev Cylinder := Point × ℝ

open SelectedInitialization (labelCarrier labelCarrier_closed)
open CurrentPhysicalModeGerms (commonGap commonGap_index)

/-- The analytic cycle invariant with the label carriers as input supports. -/
abbrev Invariant {B N0 : ℕ} (σ : ℝ) (x : CycleState (Index B N0)) :=
  CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
    SelectedInitialization.tangentBlock SelectedInitialization.envelope labelCarrier σ x

/-- The harmonic residual source of label `l` in the state `x`. -/
noncomputable def source {B N0 : ℕ} (x : CycleState (Index B N0)) (l : Index B N0) :
    HarmonicBlock Point :=
  HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
    (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)

/-- The Fourier modes `-M, ..., M`. -/
noncomputable def modes (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) M

/-- A mode of absolute value at most `M` is in `modes M`. -/
theorem mem_modes {M : ℕ} {j : ℤ} (hj : j.natAbs ≤ M) : j ∈ modes M := by
  have hpos : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
  have hneg : -j ≤ (j.natAbs : ℤ) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -j))
  simp only [modes, Finset.mem_Icc]
  omega

/-- The weighted strip of the initialization has flat geometry. -/
private theorem strip_flatGeometry :
    ∃ cL cR L : ℝ, ∃ ρ : Point → ℝ,
      PhysicalClassBounds.FlatGeometry SelectedInitialization.geometry.strip cL cR L ρ := by
  let G := SelectedInitialization.geometry
  exact ⟨G.leftWeight, G.rightWeight, _, _, PhysicalClassBounds.movingStrip_flatGeometry
    G.region G.patch.a_pos G.left_pos G.right_pos G.epsilon G.slow G.epsilon_pos G.epsilon_le_one
      G.slow_ge_one⟩

/-- The slow scale of the strip is polynomially bounded by `S n` from band `4` on. -/
private theorem strip_slow_le : ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ,
    ∀ n, 4 ≤ n → SelectedInitialization.geometry.strip.slow n ≤ C * ChartScales.S n ^ p := by
  refine ⟨1, le_rfl, 1, ?_⟩
  intro n hn
  have hS := PhysicalGraphBounds.S_ge_one (show 1 ≤ n by omega)
  change max 1 (ChartScales.S n) ≤ 1 * ChartScales.S n ^ 1
  simp [max_eq_right hS]

/-- The strip scale is the chart scale `ChartScales.epsilon h`. -/
private theorem strip_epsilon (n : ℕ) :
    SelectedInitialization.geometry.strip.epsilon n = ChartScales.epsilon SelectedPrimary.h n := rfl

/-- A mean-class family, as a local source with weight `zeta`. -/
private theorem mean_source {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {f : ℕ → Point → E} (hf : MeanClass SelectedInitialization.geometry.strip α f) :
    LocalSourceBounds SelectedInitialization.geometry.strip SelectedPrimary.h α
      (fun (_ : Unit) _ z ↦ SelectedInitialization.geometry.strip.zeta z)
      (fun (_ : Unit) ↦ f) := by
  refine ⟨UniformPrimaryWeights.class_of_single hf, strip_flatGeometry, ?_, strip_epsilon,
    strip_slow_le⟩
  exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by rw [Real.rpow_one]⟩

/-- Local source bounds on the strip give native bounds with gain `h α` and no loss. -/
private theorem native_on_strip {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {w : ι → ℕ → Point → ℝ} {f : ι → ℕ → Point → E}
    (hf : LocalSourceBounds SelectedInitialization.geometry.strip SelectedPrimary.h α w f) :
    NativeBounds 4 SelectedInitialization.geometry.strip.domain (SelectedPrimary.h * α)
      (fun _ ↦ 0) f :=
  NativeBounds.of_localSource le_rfl SelectedInitialization.geometry.strip.isOpen_domain hf
    (fun l n _ ↦ hf.uniform.smooth l n) (fun _ _ _ _ hz ↦ Or.inl (subset_closure hz))

namespace Invariant

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)} (H : Invariant σ x)

include H

/-- The source coefficients satisfy native bounds of gain `h (1/2 + σ)`: the zero mode vanishes,
and the other modes are local sources of order `1/2 + σ`. -/
private theorem source_native (i : Fin 3) (j : ℤ) :
    NativeBounds 4 SelectedInitialization.geometry.strip.domain (SelectedPrimary.h * (1/2 + σ))
      (fun _ ↦ 0) (fun l n z ↦ (source x l).velocity n i j z) := by
  by_cases hj : j = 0
  · subst j
    have h0 (l : Index B N0) (n : ℕ) : (source x l).velocity n i 0 = 0 :=
      HarmonicResidual.residualBlock_zero_mode _ _ _ _ _ _ _
    simpa only [h0, Pi.zero_apply] using
      (NativeBounds.zero : NativeBounds 4 SelectedInitialization.geometry.strip.domain
        (SelectedPrimary.h * (1/2 + σ)) (fun _ ↦ 0) (fun (_ : Index B N0) _ _ ↦ (0 : ℂ)))
  · exact native_on_strip (coefficient_source_of_uniformVelocity H.residual strip_flatGeometry
      ⟨1/2, by norm_num, fun l n z _ ↦ by
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (SelectedInitialization.envelope_le_one l n z)⟩
      strip_epsilon strip_slow_le i j hj)

/-- The mean good residual satisfies native bounds of gain `h (1 + σ)`. -/
private theorem mean_native :
    NativeBounds 4 SelectedInitialization.geometry.strip.domain (SelectedPrimary.h * (1 + σ))
      (fun _ ↦ 0) (fun (_ : Unit) ↦
        x.state.meanGoodResidual (SelectedPrimary.commonContext B)) := by
  apply NativeBounds.pi (by norm_num) SelectedInitialization.geometry.strip.isOpen_domain
  intro i
  refine native_on_strip (mean_source ?_)
  fin_cases i
  · -- The radial component has order `1 + σ`, from the pressure debt, the reconstructed
    -- pressure and the current pressure alias.
    change MeanClass SelectedInitialization.geometry.strip (1 + σ)
      (fun n z ↦ x.state.meanGoodResidual (SelectedPrimary.commonContext B) n z 0)
    let G := SelectedInitialization.geometry
    have hr : GaugeRadialResidualBounds.RadialMatch G.region.carrier G.gauge
        (SelectedPrimary.commonContext B).operators := by
      rw [← SelectedInitialization.geometry_operators B]
      exact GaugeRadialResidualBounds.RadialMatch.nativeOperators G.region.carrier
        G.gauge G.epsilon G.fast G.axial G.time G.temporal
    have hd : UnweightedClass G.slowStrip (1 + σ)
        (pressureDefect (SelectedPrimary.commonContext B) x.state) := H.debt 0
    have hfixed : (VariableGaugeMean.reconstructState G.gauge
        (SelectedPrimary.commonContext B) x.state).pressure = x.state.pressure :=
      congrArg State.pressure H.reconstructed
    have hg := GaugeRadialResidualBounds.radialMinusAlias_class G.region G.gauge
      G.inner_pos G.exponent_pos G.left_pos G.right_pos G.epsilon G.slow G.epsilon_pos
      G.epsilon_le_one G.slow_ge_one G.length_eq (SelectedPrimary.commonContext B) x.state
      H.primitives hr hfixed hd
    -- The pressure alias of the current state is in the mean class, by the primitive and
    -- gauge estimates.
    have hpa : MeanClass SelectedInitialization.geometry.strip (1 + σ)
        (fun n z ↦ VariableGaugeMean.pressureAliasState SelectedPrimary.commonGauge
          (SelectedPrimary.commonContext B) x.state n (z, 0)) := by
      have hh := GaugeExcludedBounds.pressureAliasState_mean_bounds SelectedPrimary.standardRegion
        (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
        (PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal)
        (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal)
            (by norm_num)) zero_lt_one
        SelectedPrimary.outgoing.data.h_pos (by norm_num : (1 : ℝ) ≠ 0)
        (CommonWindow.index SelectedPrimary.h) (CommonWindow.gap SelectedPrimary.h)
        (CommonWindow.native_le_index_add SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
        BaseContextAssembly.slowScale BaseContextAssembly.one_le_slowScale
          (fun _ ↦ le_max_right _ _)
        (SelectedPrimary.commonContext B) x.state H.primitives
            (SelectedInitialization.operatorBounds_commonContext B)
        (SelectedInitialization.base_bounds B) H.cumulative H.covariance (1 + σ)
      dsimp only [GaugeExcludedBounds.movingGauge] at hh
      rw [← SelectedInitialCoherence.commonGauge_eq_similarity] at hh
      exact hh.1
    have hp := hpa.map (ContinuousLinearMap.proj (0 : Fin 3))
    have ha := (H.axisFlat (1 + σ)).map (ContinuousLinearMap.proj (0 : Fin 3))
    apply MeanIncrementBounds.class_congr (MeanIncrementBounds.Class.sub (hg.add hp) ha)
    intro n z hz
    dsimp only
    -- On the strip the mean good residual is the reduced mean residual minus the alias.
    have halias : x.state.errors.aliasError = fun n z ↦ x.axisymmetricAlias n z.1 :=
      H.representation.alias_eq_lift H.aliasCoefficients
    have hmg : x.state.meanGoodResidual (SelectedPrimary.commonContext B) n z 0 =
        x.state.reducedMeanResidual (SelectedPrimary.commonContext B) n z 0 -
          x.axisymmetricAlias n z 0 := by
      have ha : LabelSumBounds.AngularContinuous x.state.errors.aliasError := by
        rw [halias]
        intro n z i
        change Continuous (fun _ : ℝ ↦ x.axisymmetricAlias n z i)
        exact continuous_const
      have ham : angularMeanVector x.state.errors.aliasError = x.axisymmetricAlias := by
        rw [halias]
        funext n z i
        exact congrFun (congrFun
          (angularAverage_axisymmetric (fun n z ↦ x.axisymmetricAlias n z i)) n) z
      rw [meanGoodResidual_at _ _ n z 0
        (H.baseAngular n z (SelectedInitialization.geometry.strip_subset hz) 0)
        (H.representation.gaussian_angularContinuous n z 0) (ha n z 0), H.gaussianMean, ham]
      simp
    rw [hmg]
    change x.state.radialResidual (SelectedPrimary.commonContext B) n z -
      x.axisymmetricAlias n z 0 = (x.state.radialResidual (SelectedPrimary.commonContext B) n z -
        VariableGaugeMean.pressureAliasState G.gauge
          (SelectedPrimary.commonContext B) x.state n (z, 0) 0 +
        VariableGaugeMean.pressureAliasState G.gauge
          (SelectedPrimary.commonContext B) x.state n (z, 0) 0) - x.axisymmetricAlias n z 0
    ring
  · exact H.mean.angular
  · exact H.mean.axial

/-- Regularity data for grouping the residual by labels, given that distinct labels have
disjoint oscillation supports on the lifted strip. -/
private theorem extraction_regular (n : ℕ)
    (hdisj : ∀ l ∈ x.coefficients.labels n, ∀ k ∈ x.coefficients.labels n, l ≠ k →
      Disjoint (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain ∩
        tsupport ((x.coefficients.blocks l).oscillation n))
        (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain ∩
          tsupport ((x.coefficients.blocks k).oscillation n))) :
    LocalResidualGrouping.ExtractionRegular SelectedInitialization.geometry.strip.domain
      (SelectedPrimary.commonContext B) x.state x.coefficients.labels x.coefficients.blocks
      x.coefficients.gaussian x.coefficients.aliasCoefficients n := by
  let G := SelectedInitialization.geometry
  constructor
  · exact HarmonicResidual.contextFrame_regular (SelectedPrimary.commonContext B) n contDiffOn_fst
      (fun z hz ↦ (SelectedInitialization.radius_pos B z hz).ne')
      ((SelectedInitialization.operatorBounds_commonContext B).radialProfile.smooth n)
  · intro i
    fin_cases i
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((SelectedInitialization.base_bounds B).radial.smooth n)
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((SelectedInitialization.base_bounds B).angular.smooth n)
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((SelectedInitialization.base_bounds B).axial.smooth n)
  · intro i
    fin_cases i
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((H.primitives.mean.radial.smooth n).mono G.strip_subset)
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((H.primitives.mean.angular.smooth n).mono G.strip_subset)
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((H.primitives.mean.axial.smooth n).mono G.strip_subset)
  · exact ((H.primitives.pressure G.inner_pos G.exponent_pos G.length_eq
      (congrArg State.pressure H.reconstructed)).smooth n).mono G.strip_subset
  · intro l _
    refine ⟨H.phase l n, ?_, ?_⟩
    · intro i
      exact (show HarmonicResidual.SmoothCoefficients G.strip.domain
        ((x.coefficients.blocks l).velocity n i) from fun j ↦
          (H.wave i j).smooth l n).realCoefficients
    · exact (show HarmonicResidual.SmoothCoefficients G.strip.domain
        ((x.coefficients.blocks l).pressure n) from fun j ↦
          (H.pressure j).smooth l n).realCoefficients
  · intro l _ i j
    exact (H.gaussianFlat 0 i j).smooth l n
  · intro l _ i
    rw [H.aliasCoefficients l]
    exact HarmonicResidual.smoothCoefficients_zero _
  · exact hdisj
  · intro l _
    exact H.angular l n

/-- On the lifted strip, the full residual is the sum of the label sources, the mean good
residual and the total error. The accumulated axisymmetric alias stays in the grouping
and cancels through the angular mean equation. -/
private theorem fullResidual_decomposition {n : ℕ}
    (hreg : LocalResidualGrouping.ExtractionRegular SelectedInitialization.geometry.strip.domain
      (SelectedPrimary.commonContext B) x.state x.coefficients.labels x.coefficients.blocks
      x.coefficients.gaussian x.coefficients.aliasCoefficients n)
    {z : Cylinder} (hz : z ∈
      HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain)
    (i : Fin 3) :
    LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B) x.state n z i =
      (∑ l ∈ x.coefficients.labels n, (source x l).oscillation n z i) +
        x.state.meanGoodResidual (SelectedPrimary.commonContext B) n z.1 i +
          x.state.errors.total n z i := by
  rw [H.representation.fullResidual_reconstructed_local
    SelectedInitialization.geometry.strip.isOpen_domain hreg hz i]
  have havg := LocalResidualGrouping.stateGoodResidual_angularAverage
    SelectedInitialization.geometry.strip.isOpen_domain H.representation.withAxis hreg hz.1 i
  have hmean := LiftedMeanResidual.angularMean_fullGoodResidual H.meanHypotheses n hz.1 i
  change angularAverage (fun m y ↦ HarmonicResidual.stateGoodResidual
    (SelectedPrimary.commonContext B) x.state m y i) n z.1 =
      x.state.meanGoodResidual (SelectedPrimary.commonContext B) n z.1 i at hmean
  rw [← havg, hmean]
  rfl

end Invariant

/-- Native bounds pass to a smaller domain and a later starting band. -/
private theorem native_restrict {D E ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ} {U V : Set D}
    {gain : ℝ} {loss : ℕ → ℝ} {f : ι → ℕ → D → E}
    (hf : NativeBounds N U gain loss f) (hNM : N ≤ M) (hVU : V ⊆ U) :
    NativeBounds M V gain loss f := by
  refine ⟨fun l n hn ↦ (hf.smooth l n (hNM.trans hn)).mono hVU, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun l n hn z hz ↦ hb l n (hNM.trans hn) z (hVU hz)⟩

/-- Native bounds on an open set lift to its cylinder, as functions independent of the
angle. -/
private theorem native_lift {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {U : Set Point} {gain : ℝ} {loss : ℕ → ℝ} {f : ι → ℕ → Point → E}
    (hU : IsOpen U) (hf : NativeBounds N U gain loss f) :
    NativeBounds N (HarmonicResidual.liftDomain U) gain loss
      (fun l n (z : Cylinder) ↦ f l n z.1) := by
  rw [LocalResidualGrouping.liftDomain_eq_preimage]
  exact hf.pull_linear hU (ContinuousLinearMap.fst ℝ Point ℝ) (ContinuousLinearMap.norm_fst_le ..)

/-- The base error satisfies native bounds of every gain on the lifted strip, from its
all-power estimate on the slow carrier. -/
private theorem baseError_native (B : ℕ) (α : ℝ) :
    NativeBounds 4 (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain)
      (SelectedPrimary.h * α) (fun _ ↦ 0) (fun (_ : Unit) ↦ SelectedInitialMean.baseError B) := by
  have hS := BaseContextAssembly.slowCarrier_open SelectedPrimary.nominal
    SelectedPrimary.standardRegion
  have hV := SelectedInitialization.geometry.strip.isOpen_domain
  have hn : NativeBounds 4 (BaseContextAssembly.slowCarrier SelectedPrimary.nominal
      SelectedPrimary.standardRegion) (SelectedPrimary.h * α) (fun _ ↦ 0)
      (fun (_ : Unit) ↦ SelectedInitialExcluded.normalizedBase SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B) := by
    refine ⟨fun _ n _ ↦ SelectedInitialExcluded.normalizedBase_smooth _ _ _ _ _ n, ?_⟩
    intro m
    obtain ⟨C, hC, hb⟩ := SelectedInitialExcluded.normalizedBase_prefix SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion α m
    refine ⟨C, hC, 0, ?_⟩
    intro _ n _ z hz j hj
    simpa only [sub_zero, pow_zero, mul_one, ChartScales.epsilon,
      ← Real.rpow_mul (ChartScales.Q_pos n).le] using hb n z hz j hj
  have hp := hn.pull_linear hS BaseContextAssembly.slowCoordinates
    BaseContextAssembly.slowCoordinates_norm_le
  have hp' := native_restrict hp le_rfl
    (BaseContextAssembly.slowCoordinates_maps SelectedPrimary.nominal
      SelectedPrimary.standardRegion)
  have hc : NativeBounds 4 SelectedInitialization.geometry.strip.domain (SelectedPrimary.h * α)
      (fun _ ↦ 0) (fun (_ : Unit) n z ↦ SelectedInitialMean.baseError B n (z, 0)) := by
    apply NativeBounds.pi (by norm_num) hV
    intro i
    apply (hp'.map hV (AxisymmetricFields.projection i)).congr hV
    intro _ n _ z _
    exact (SelectedInitialExcluded.baseError_zero_angle SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B n z i).symm
  apply (native_lift hV hc).congr (HarmonicResidual.liftDomain_open hV)
  intro _ n _ z hz
  ext i
  exact (SelectedBaseResidual.baseError_angle_eq SelectedPrimary.certificate
    SelectedPrimary.modulation
    SelectedPrimary.upper B n (SelectedInitialization.radius_pos B z.1 hz.1)
    (SelectedInitialization.strip_time z.1 hz.1) z.2 i).symm

/-- The graph residual operator is smooth when the radius, the vector fields, the velocity
components and the pressure are smooth and the radius does not vanish. -/
private theorem graphResidual_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (ε : ℝ) {R : E → ℝ} {Vr Vθ Vz Vt : E → E}
    {a : E → Fin 3 → ℝ} {p : E → ℝ} (hR : ContDiffOn ℝ ∞ R U)
    (hRne : ∀ z ∈ U, R z ≠ 0)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (ht : ContDiffOn ℝ ∞ Vt U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ a z i) U) (hp : ContDiffOn ℝ ∞ p U) :
    ContDiffOn ℝ ∞ (PhysicalResidualBridge.graphResidual ε R Vr Vθ Vz Vt a p) U := by
  have hi := hR.inv hRne
  have hi2 := (hR.pow 2).inv (fun z hz ↦ pow_ne_zero 2 (hRne z hz))
  have hDr i := HarmonicCalculus.contDiffOn_along hU hr (ha i)
  have hDθ i := HarmonicCalculus.contDiffOn_along hU hθ (ha i)
  have hDz i := HarmonicCalculus.contDiffOn_along hU hz (ha i)
  have hDt i := HarmonicCalculus.contDiffOn_along hU ht (ha i)
  have hPr := HarmonicCalculus.contDiffOn_along hU hr hp
  have hPθ := HarmonicCalculus.contDiffOn_along hU hθ hp
  have hPz := HarmonicCalculus.contDiffOn_along hU hz hp
  have hLap (i : Fin 3) : ContDiffOn ℝ ∞
      (HarmonicCalculus.cylindricalLaplacian R Vr Vθ Vz (fun z ↦ a z i)) U :=
    (((HarmonicCalculus.contDiffOn_along hU hr (hDr i)).add (hi.smul (hDr i))).add
      (hi2.smul (HarmonicCalculus.contDiffOn_along hU hθ (hDθ i)))).add
      (HarmonicCalculus.contDiffOn_along hU hz (hDz i))
  have hJ (b : E → Fin 3 → ℝ) (hb : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ b z i) U)
      (i : Fin 3) : ContDiffOn ℝ ∞
        (fun z ↦ LinearWaveResidual.realAngularGenerator (b z) i) U := by
    fin_cases i
    · exact (hb 1).neg
    · exact hb 0
    · exact contDiffOn_const
  have htransport (i : Fin 3) : ContDiffOn ℝ ∞
      (fun z ↦ LinearWaveResidual.realTransport R Vr Vθ Vz a a z i) U :=
    (((ha 0).mul (hDr i)).add (((ha 1).div hR hRne).mul ((hDθ i).add (hJ a ha i)))).add
      ((ha 2).mul (hDz i))
  have hframe (i : Fin 3) : ContDiffOn ℝ ∞
      (fun z ↦ LinearWaveResidual.realFrameLaplacian R Vr Vθ Vz a z i) U :=
    (hLap i).add (hi2.mul ((contDiffOn_const.mul
      (hJ (fun z j ↦ HarmonicCalculus.along Vθ (fun y ↦ a y j) z) hDθ i)).add
        (hJ (fun z ↦ LinearWaveResidual.realAngularGenerator (a z)) (hJ a ha) i)))
  have hgrad (i : Fin 3) : ContDiffOn ℝ ∞ (fun z ↦
      ![HarmonicCalculus.along Vr p z, (R z)⁻¹ * HarmonicCalculus.along Vθ p z,
        HarmonicCalculus.along Vz p z] i) U := by
    fin_cases i
    · exact hPr
    · exact hi.mul hPθ
    · exact hPz
  exact contDiffOn_pi.mpr (fun i ↦
    (((hDt i).add (htransport i)).sub (contDiffOn_const.mul (hframe i))).add (hgrad i))

/-- For a state realization, the full residual is smooth on the realization domain at
every index past `N`, including across the radial edges. -/
private theorem realization_native_smooth {h : ℝ} {N : ℕ} {gap : ℕ → ℕ} {U : Set Cylinder}
    {c : Context Point} {s : State Point} {p₀ : ℕ → Cylinder → ℝ}
    {u : ProblemStatement.VelocityField} {P : ProblemStatement.PressureField}
    (r : StateRealization h N gap U c s p₀ u P) {n : ℕ} (hn : N ≤ n) :
    ContDiffOn ℝ ∞ (LiftedMeanResidual.fullResidual c s n) U := by
  let G := bandGraph h n (gap n)
  let V : Set Cylinder := PhysicalResidualTZ.swapCylinder ⁻¹' U
  have hV : IsOpen V := r.domain_open.preimage PhysicalResidualTZ.swapCylinder.continuous
  have hR : ∀ z ∈ V, z.1.1 ≠ 0 := fun z hz ↦ r.radius_ne (PhysicalResidualTZ.swapCylinder z) hz
  have hB (i : Fin 3) : ContDiffOn ℝ ∞
      (fun z ↦ PhysicalResidualBridge.baseComponents (PhysicalResidualTZ.swapContext c) n z i) V :=
    (r.base_smooth n hn i).comp PhysicalResidualTZ.swapCylinder.contDiff.contDiffOn (fun _ hz ↦ hz)
  have ha (i : Fin 3) : ContDiffOn ℝ ∞
      (fun z ↦ PhysicalResidualBridge.incrementComponents (PhysicalResidualTZ.swapState s) n z i)
        V :=
    (r.increment_smooth n hn i).comp PhysicalResidualTZ.swapCylinder.contDiff.contDiffOn
      (fun _ hz ↦ hz)
  have hp : ContDiffOn ℝ ∞ ((PhysicalResidualTZ.swapState s).totalPressureIncrement n) V :=
    (r.pressure_smooth n hn).comp PhysicalResidualTZ.swapCylinder.contDiff.contDiffOn
      (fun _ hz ↦ hz)
  have hp₀ : ContDiffOn ℝ ∞ (fun z ↦ p₀ n (PhysicalResidualTZ.swapCylinder z)) V :=
    (r.base_pressure_smooth n hn).comp PhysicalResidualTZ.swapCylinder.contDiff.contDiffOn
      (fun _ hz ↦ hz)
  have hbase (z : Cylinder) (hz : z ∈ V) (i : Fin 3) :
      PhysicalResidualBridge.graphResidual G.epsilon PhysicalResidualBridge.ScaledGraph.radius
        G.radial PhysicalResidualBridge.ScaledGraph.angular G.axial G.temporal
        (PhysicalResidualBridge.baseComponents (PhysicalResidualTZ.swapContext c) n)
        (fun y ↦ p₀ n (PhysicalResidualTZ.swapCylinder y)) z i =
      LiftedMeanResidual.virtualDivergence (PhysicalResidualTZ.swapContext c) n z i +
        (PhysicalResidualTZ.swapState s).errors.base n z i := by
    change PhysicalResidualBridge.graphResidual G.epsilon PhysicalResidualBridge.ScaledGraph.radius
      G.radial PhysicalResidualBridge.ScaledGraph.angular G.axial G.temporal
      (fun y ↦ PhysicalResidualBridge.baseComponents c n (PhysicalResidualTZ.swapCylinder y))
      (fun y ↦ p₀ n (PhysicalResidualTZ.swapCylinder y)) z i = _
    rw [PhysicalResidualTZ.graphResidual_swap, PhysicalResidualTZ.virtualDivergence_swap]
    exact r.base_equation n hn (PhysicalResidualTZ.swapCylinder z) hz i
  have hs : ContDiffOn ℝ ∞
      (LiftedMeanResidual.fullResidual (PhysicalResidualTZ.swapContext c)
        (PhysicalResidualTZ.swapState s) n) V := by
    have hgraph := graphResidual_smooth (Vθ := PhysicalResidualBridge.ScaledGraph.angular)
      (Vz := G.axial) (Vt := G.temporal) hV G.epsilon contDiffOn_fst.fst hR
      (G.radial_smooth hR) contDiffOn_const contDiffOn_const contDiffOn_const
      (fun i ↦ (hB i).add (ha i)) (hp₀.add hp)
    apply hgraph.congr
    intro z hz
    ext i
    exact PhysicalResidualBridge.context_fullResidual_eq_graph (r.matching n hn).toMatchesAt
      (PhysicalResidualTZ.swapState s) hV hR hB ha hp₀ hp hz (hbase z hz) i
  have hcomp := hs.comp PhysicalResidualTZ.swapCylinder.contDiff.contDiffOn
    (show MapsTo PhysicalResidualTZ.swapCylinder U V from fun z hz ↦ by
      change PhysicalResidualTZ.swapCylinder (PhysicalResidualTZ.swapCylinder z) ∈ U
      simpa using hz)
  apply hcomp.congr
  intro z _
  ext i
  exact (PhysicalResidualTZ.fullResidual_swap c s n (PhysicalResidualTZ.swapCylinder z) i).symm

/-! ## The fixed exterior base and the full physical endpoint -/

/-- Near the origin, `physicalQ` is positive and at most `1`. -/
private theorem origin_positive_small : ∀ᶠ w in GlobalBaseError.originPast,
    0 < physicalQ SelectedPrimary.h w ∧ physicalQ SelectedPrimary.h w ≤ 1 := by
  have hs := (GlobalBaseError.originPast_q_tendsto_zero SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [GlobalBaseError.originPast_before, hs] with w hw hsw
  exact ⟨physicalQ_pos SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half hw, hsw⟩

/-- Outside the active cone, the base residual has jet rates of every order near the
origin. -/
theorem base_exterior_jetRate (B m : ℕ) (r : ℝ) :
    DiagonalResidual.JetRate (GlobalBaseError.originPast ⊓ 𝓟 SelectedPolarCoverage.activeᶜ)
      (physicalQ SelectedPrimary.h)
      (residual (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B)
        (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B)) m r := by
  -- The upper radius covers the exterior radius.
  have hcover : BaseExterior.nominalExteriorRadius SelectedPrimary.nominal ≤
      SelectedPrimary.upper := by
    -- LeanPDE certifies the exterior radius factor below `1.22140275817`.
    have hext : BaseExterior.nominalExteriorRadius SelectedPrimary.nominal ≤
        (122140275817 / 100000000000) *
          NominalConeAssembly.activeRight SelectedPrimary.nominal := by
      let R := NominalConeAssembly.activeRight SelectedPrimary.nominal
      have hR : 0 < R := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
      have hswitch : BaseExterior.nominalHeatSwitch SelectedPrimary.nominal ≤ R := by
        change SelectedPrimary.nominal.controls.radius *
          Real.exp (OutgoingTail.tailStart SelectedPrimary.outgoing.data + 1/5) ≤
            SelectedPrimary.nominal.controls.radius *
              Real.exp (OutgoingTail.tailStart SelectedPrimary.outgoing.data + 3)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          SelectedPrimary.nominal.controls.radius_pos.le
      have houter : AssembledSlowBase.nominalOuterX SelectedPrimary.nominal ≤ R :=
        (AssembledSlowBase.nominalOuterX_lt_switch SelectedPrimary.nominal).le.trans hswitch
      have hexp := Core.CertifiedBounds.exterior_exp_upper.le
      have hlate :
          BaseExterior.nominalHeatSwitch SelectedPrimary.nominal * Real.exp 3 ≤
            (122140275817 / 100000000000) * R := by
        have he : BaseExterior.nominalHeatSwitch SelectedPrimary.nominal * Real.exp 3 =
            R * Real.exp (1/5 : ℝ) := by
          change SelectedPrimary.nominal.controls.radius *
            Real.exp (OutgoingTail.tailStart SelectedPrimary.outgoing.data + 1/5) * Real.exp 3 =
              (SelectedPrimary.nominal.controls.radius *
                Real.exp (OutgoingTail.tailStart SelectedPrimary.outgoing.data + 3)) *
                  Real.exp (1/5)
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        rw [he]
        exact (mul_le_mul_of_nonneg_left hexp hR.le).trans_eq
          (mul_comm R (122140275817 / 100000000000))
      change max (AssembledSlowBase.nominalOuterX SelectedPrimary.nominal)
        (max SelectedPrimary.nominal.controls.radius
          (BaseExterior.nominalHeatSwitch SelectedPrimary.nominal * Real.exp 3)) ≤
        (122140275817 / 100000000000) * R
      exact max_le (houter.trans (by linarith))
        (max_le (((AssembledSlowBase.nominalOuterX_gt_radius SelectedPrimary.nominal).le.trans
          houter).trans
           (by linarith)) hlate)
    have hR := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
    change BaseExterior.nominalExteriorRadius SelectedPrimary.nominal ≤
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal
    linarith only [hext, hR]
  have he := GlobalBaseError.error_joint_jetRate SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B hcover m (max 0 r) (le_max_left _ _)
  have he' : DiagonalResidual.JetRate GlobalBaseError.originPast (physicalQ SelectedPrimary.h)
      (AnnularSlowBase.error SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B) m r :=
    he.weaken origin_positive_small (le_max_right _ _)
  obtain ⟨C, hC, hb⟩ := he'
  refine ⟨C, hC, ?_⟩
  rw [Filter.eventually_inf_principal]
  filter_upwards [hb, GlobalBaseError.originPast_before] with w hbw hw hout
  -- Outside the active cone the stress force vanishes, so the base residual is the base error
  -- near `w`.
  have hgerm : residual (AnnularSlowBase.velocity SelectedPrimary.certificate
    SelectedPrimary.modulation
      SelectedPrimary.upper B) (AnnularSlowBase.pressure SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B) =ᶠ[𝓝 w]
      AnnularSlowBase.error SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B := by
    have hs : AnnularSlowBase.stressForce SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B =ᶠ[𝓝 w] fun _ ↦ 0 := by
      by_cases hl : (SlowBorelBase.cartesianChart SelectedPrimary.h w).2.1 <
          NominalConeAssembly.activeLeft SelectedPrimary.nominal
      · exact AnnularSlowBase.stressForce_core_germ _ _ _ _ hw hl
      · exact AnnularSlowBase.stressForce_exterior_germ _ _ _ _ hw
          (lt_of_not_ge (fun hr ↦ hout ⟨le_of_not_gt hl, hr⟩))
    filter_upwards [hs] with y hy
    exact (AnnularSlowBase.residual_identity SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B y).trans (by rw [hy, zero_add])
  rw [(hgerm.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  exact hbw

/-! ## Carriers, phases and label sums -/

/-- The Gaussian coefficients of label `l` with the zero mode removed, as a harmonic block. -/
noncomputable def gaussianModes {B N0 : ℕ} (x : CycleState (Index B N0))
    (l : Index B N0) : HarmonicBlock Point where
  velocity n i := HarmonicResidual.nonconstant (x.coefficients.gaussian l n i)
  pressure := 0
  frequency := (x.coefficients.blocks l).frequency
  phase := (x.coefficients.blocks l).phase
  angularFrequency := (x.coefficients.blocks l).angularFrequency

/-- A field on the cylinder that vanishes over the domain off the label carrier has
topological support over the carrier on the lifted strip. -/
private theorem mem_labelCarrier_of_mem_tsupport {B N0 : ℕ} {E : Type}
    [NormedAddCommGroup E] {l : Index B N0} {n : ℕ} {f : Cylinder → E}
    (hf : ∀ y : Cylinder, y.1 ∈ SelectedInitialization.geometry.domain → y.1 ∉ labelCarrier l n →
      f y = 0)
    {z : Cylinder} (hz : z ∈
      HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain)
    (hs : z ∈ tsupport f) : z.1 ∈ labelCarrier l n := by
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr (show f =ᶠ[𝓝 z] fun _ ↦ 0 from ?_)) hs
  have hU := (SelectedInitialization.geometry.domain_open.inter
    (labelCarrier_closed l n).isOpen_compl).preimage
    (continuous_fst : Continuous (Prod.fst : Cylinder → Point))
  filter_upwards [hU.mem_nhds
    (show z.1 ∈ SelectedInitialization.geometry.domain ∩ (labelCarrier l n)ᶜ from
    ⟨SelectedInitialization.geometry.strip_subset hz.1, hn⟩)] with y hy
  exact hf y hy.1 hy.2

/-- A block with vanishing coefficients at a point has zero oscillation there. -/
private theorem oscillation_eq_zero_of_coefficients (b : HarmonicBlock Point) (n : ℕ) (z : Cylinder)
    (hb : ∀ i j, b.velocity n i j z.1 = 0) : b.oscillation n z = 0 := by
  ext i
  simp only [HarmonicBlock.oscillation, HarmonicFields.field, HarmonicFields.evaluate, Finsupp.sum,
    hb, zero_mul, Finset.sum_const_zero, Complex.zero_re, Pi.zero_apply]

/-- For blocks with the primary carrier, the full phase is `j` times the weighted phase. -/
private theorem fullPhase_eq_weighted {B N0 : ℕ} (b : Index B N0 → HarmonicBlock Point)
    (hc : ∀ l, LabelSumBounds.SameCarrier (b l) (SelectedInitialization.primaryBlock l))
    (l : Index B N0) (j : ℤ) (n : ℕ) :
    fullPhase (b l) j n = fun z ↦
      (j : ℝ) * SelectedPhaseJetBounds.weightedPhase (l.2, l.1) n z := by
  funext z
  rw [fullPhase, ← (hc l).frequency, ← (hc l).phase, ← (hc l).angular]
  congr 1
  exact (SelectedPhaseJetBounds.weightedPhase_eq_section (l.2, l.1) n z).symm

/-- Phase bounds with loss `2h` for coefficient families supported in the label carriers. -/
private theorem supportedPhaseBounds {B N0 : ℕ}
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (b : Index B N0 → HarmonicBlock Point)
    (hc : ∀ l, LabelSumBounds.SameCarrier (b l) (SelectedInitialization.primaryBlock l))
    (a : Index B N0 → ℕ → Point → ℂ)
    (ha : ∀ l n z, z ∈ SelectedInitialization.geometry.domain → z ∉ labelCarrier l n → a l n z = 0)
    (j : ℤ) :
    SupportedPhaseBounds 4 (HarmonicResidual.liftDomain
      SelectedInitialization.geometry.strip.domain)
      (2 * SelectedPrimary.h) (fun l n z ↦ a l n z.1) (fun l ↦ fullPhase (b l) j) := by
  constructor
  · intro l n _ z hz _
    rw [fullPhase_eq_weighted b hc]
    exact SmoothNear.of_open
      (HarmonicResidual.liftDomain_open SelectedInitialization.geometry.strip.isOpen_domain)
      (contDiffOn_const.mul ((SelectedPhaseJetBounds.weightedPhase_contDiffOn (l.2, l.1) n).mono
        (fun _ hy ↦ hy.1))) hz
  · intro m
    obtain ⟨C, hC, p, hb⟩ := SelectedPhaseJetBounds.harmonicPhase_positive_jets
      (B := B) (N0 := N0) (max 1 |(j : ℝ)|) (le_max_left _ _) m
    refine ⟨C, hC, p, ?_⟩
    intro l n _ z hz hs k hk hkm
    have hcar := mem_labelCarrier_of_mem_tsupport (fun y hy hn ↦ ha l n y.1 hy hn) hz hs
    obtain ⟨v, hv⟩ := SelectedCarrierGeometry.labelCarrier_phaseCell hN (l.2, l.1) n hz.1 hcar
    rw [fullPhase_eq_weighted b hc]
    exact hb j (le_max_right _ _) n ((l.2, l.1), v) z hv k hk hkm

namespace Invariant

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)} (H : Invariant σ x)

include H

/-- Off the label carrier, the stored velocity coefficients vanish. -/
private theorem wave_coeff_zero_off (l : Index B N0) (n : ℕ) (z : Point)
    (hz : z ∈ SelectedInitialization.geometry.domain) (hn : z ∉ labelCarrier l n)
    (i : Fin 3) (j : ℤ) : (x.coefficients.blocks l).velocity n i j z = 0 := by
  by_cases hj : j = 0
  · subst j
    rw [H.zeroVelocity l n i]
    rfl
  · have he := ((H.inputSupport l).velocity n i) j hj z hz hn
    rwa [HarmonicResidual.realCoefficients_eq_self (H.realCoefficients.velocity l n i)] at he

end Invariant

/-- Blocks with the primary carriers, whose velocity coefficients lie in `modes M`, vanish off
the label carriers and have native bounds of gain `gain`, have label sums with native bounds of
gain `gain` and loss `2 h m` on the lifted strip. -/
private theorem label_sum_native {B N0 : ℕ} {gain : ℝ}
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (labels : ℕ → Finset (Index B N0)) (M : ℕ) (b : Index B N0 → HarmonicBlock Point)
    (hc : ∀ l, LabelSumBounds.SameCarrier (b l) (SelectedInitialization.primaryBlock l))
    (hs : ∀ l n, 4 ≤ n → ∀ i, ((b l).velocity n i).support ⊆ modes M)
    (hzero : ∀ l n z, z ∈ SelectedInitialization.geometry.domain → z ∉ labelCarrier l n →
      ∀ i j, (b l).velocity n i j z = 0)
    (ha : ∀ i j, NativeBounds 4 SelectedInitialization.geometry.strip.domain gain (fun _ ↦ 0)
      (fun l n z ↦ (b l).velocity n i j z)) :
    NativeBounds 4 (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain)
      gain (fun m ↦ (2 * SelectedPrimary.h) * m)
      (fun (_ : Unit) n z ↦ ∑ l ∈ labels n, (b l).oscillation n z) := by
  have hb := block_nativeBounds (by norm_num)
    (HarmonicResidual.liftDomain_open SelectedInitialization.geometry.strip.isOpen_domain)
    (mul_nonneg (by norm_num) SelectedPrimary.outgoing.data.h_pos.le) b (modes M) hs
    (fun i j _ ↦ native_lift SelectedInitialization.geometry.strip.isOpen_domain (ha i j))
    (fun i j _ ↦ supportedPhaseBounds hN b hc (fun l n z ↦ (b l).velocity n i j z)
      (fun l n z hz hn ↦ hzero l n z hz hn i j) j)
  apply hb.window_sum (HarmonicResidual.liftDomain_open
    SelectedInitialization.geometry.strip.isOpen_domain)
    labels (fun _ ↦ SelectedPrimaryCovariance.signedLabelOf)
    (fun _ _ ↦ SelectedPrimaryCovariance.signedLabelOf_injective.injOn)
    (fun _ _ l _ ↦ l.1.val.property.1) (CoordinateAlgebra.D SelectedPrimary.h)
    (fun n z ↦ SelectedPrimaryCovariance.physicalWindow n z.1)
    (fun n _ ↦ (SelectedPrimaryCovariance.physicalWindow_continuousOn n).comp
      continuous_fst.continuousOn (fun _ hz ↦ hz.1))
  intro n _ l _ z hz hs
  exact SelectedCarrierGeometry.labelCarrier_window hN (l.2, l.1) n hz.1
    (mem_labelCarrier_of_mem_tsupport (fun y hy hn ↦ oscillation_eq_zero_of_coefficients _ n y
      (hzero l n y.1 hy hn)) hz (subset_closure hs))

namespace Invariant

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)} (H : Invariant σ x)

include H

/-- Dropping the zero Fourier mode of each Gaussian coefficient does not change the total
Gaussian error, since the sum of the zero modes is its angular mean, which vanishes. -/
private theorem gaussian_modes_sum (n : ℕ) (z : Cylinder) :
    (∑ l ∈ x.coefficients.labels n, (gaussianModes x l).oscillation n z) =
      x.state.errors.gaussian n z := by
  classical
  ext i
  have hzero : HarmonicResidual.realAngularMean
    (fun θ ↦ x.state.errors.gaussian n (z.1, θ) i) = 0 :=
    congrFun (congrFun (congrFun H.gaussianMean n) z.1) i
  have heq : (fun θ ↦ x.state.errors.gaussian n (z.1, θ) i) =
      fun θ ↦ ∑ l ∈ x.coefficients.labels n,
        coefficientField (x.coefficients.blocks l) (x.coefficients.gaussian l) n (z.1, θ) i :=
    funext (fun θ ↦ H.representation.gaussian n (z.1, θ) i)
  rw [heq, HarmonicResidual.realAngularMean_sum] at hzero
  · have hz : (∑ l ∈ x.coefficients.labels n, (x.coefficients.gaussian l n i 0 z.1).re) = 0 := by
      convert! hzero using 1
      apply Finset.sum_congr rfl
      intro l _
      exact (HarmonicResidual.realAngularMean_field (x.coefficients.gaussian l n i)
        ((x.coefficients.blocks l).frequency n) ((x.coefficients.blocks l).phase n)
        (H.angular l n) z.1).symm
    simp only [Finset.sum_apply]
    calc
      _ = (∑ l ∈ x.coefficients.labels n,
          coefficientField (x.coefficients.blocks l) (x.coefficients.gaussian l) n z i) -
            ∑ l ∈ x.coefficients.labels n, (x.coefficients.gaussian l n i 0 z.1).re := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        simpa only [HarmonicBlock.oscillation, gaussianModes, coefficientField,
          Complex.sub_re] using congrArg Complex.re
          (HarmonicResidual.field_nonconstant (x.coefficients.gaussian l n i)
            ((x.coefficients.blocks l).frequency n) ((x.coefficients.blocks l).phase n)
            ((x.coefficients.blocks l).angularFrequency n) z)
      _ = x.state.errors.gaussian n z i := by rw [hz, sub_zero, H.representation.gaussian]
  · intro l _
    exact Complex.reCLM.continuous.comp
      (HarmonicFields.field_angular_continuous (x.coefficients.gaussian l n i)
      ((x.coefficients.blocks l).frequency n) ((x.coefficients.blocks l).phase n)
      ((x.coefficients.blocks l).angularFrequency n) z.1)

/-- The Gaussian error satisfies native bounds of every gain with loss `2 h m`. -/
private theorem gaussian_field_native (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (α : ℝ) :
    NativeBounds 4 (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain)
      (SelectedPrimary.h * α) (fun m ↦ (2 * SelectedPrimary.h) * m)
      (fun (_ : Unit) ↦ x.state.errors.gaussian) := by
  -- Off the label carrier, the nonconstant Gaussian coefficients vanish.
  have hzero (l : Index B N0) (n : ℕ) (z : Point) (hz : z ∈ SelectedInitialization.geometry.domain)
      (hn : z ∉ labelCarrier l n) (i : Fin 3) (j : ℤ) :
        (gaussianModes x l).velocity n i j z = 0 := by
    by_cases hj : j = 0
    · subst j
      simp [gaussianModes, HarmonicResidual.nonconstant]
    · have he := ((H.inputSupport l).gaussian n i) j hj z hz hn
      rw [HarmonicResidual.realCoefficients_eq_self (H.realCoefficients.gaussian l n i)] at he
      simpa only [gaussianModes, HarmonicResidual.nonconstant, AddMonoidAlgebra.coeff_erase,
        Finsupp.erase_ne hj] using he
  -- The nonconstant Gaussian coefficients satisfy native bounds of every gain.
  have hnat (i : Fin 3) (j : ℤ) : NativeBounds 4 SelectedInitialization.geometry.strip.domain
      (SelectedPrimary.h * α) (fun _ ↦ 0) (fun l n z ↦ (gaussianModes x l).velocity n i j z) := by
    by_cases hj : j = 0
    · subst j
      simpa only [gaussianModes, HarmonicResidual.nonconstant, AddMonoidAlgebra.coeff_erase,
        Finsupp.erase_same, Pi.zero_apply] using
        (NativeBounds.zero : NativeBounds 4 SelectedInitialization.geometry.strip.domain
          (SelectedPrimary.h * α) (fun _ ↦ 0) (fun (_ : Index B N0) _ _ ↦ (0 : ℂ)))
    · simpa only [gaussianModes, HarmonicResidual.nonconstant, AddMonoidAlgebra.coeff_erase,
        Finsupp.erase_ne hj] using native_on_strip ⟨H.gaussianFlat α i j, strip_flatGeometry,
          ⟨1/2, by norm_num, fun _ _ _ _ ↦ by rw [Real.sqrt_eq_rpow]⟩, strip_epsilon,
            strip_slow_le⟩
  apply (label_sum_native hN x.coefficients.labels x.coefficients.residualBand (gaussianModes x)
    (fun l ↦ ⟨(H.carrier l).frequency, (H.carrier l).phase, (H.carrier l).angular⟩)
    (fun l n _ i j hj ↦ mem_modes
      (HarmonicResidual.band_nonconstant (H.bands.gaussian l n i) j hj))
    hzero hnat).congr
      (HarmonicResidual.liftDomain_open SelectedInitialization.geometry.strip.isOpen_domain)
  intro _ n _ z _
  exact H.gaussian_modes_sum n z

/-- The full residual satisfies native bounds of gain `h (1/2 + σ)` with derivative loss
`2 h m`, on the lifted strip. The loss does not depend on the cycle index. -/
private theorem native_residual (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B) :
    NativeBounds 4 (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain)
      (SelectedPrimary.h * (1/2 + σ)) (fun m ↦ (2 * SelectedPrimary.h) * m)
      (fun (_ : Unit) ↦ LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B)
        x.state) := by
  let U := HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain
  have hU : IsOpen U := HarmonicResidual.liftDomain_open
    SelectedInitialization.geometry.strip.isOpen_domain
  have hβ (m : ℕ) : 0 ≤ (2 * SelectedPrimary.h) * m := by
    exact mul_nonneg (mul_nonneg (by norm_num) SelectedPrimary.outgoing.data.h_pos.le)
      (Nat.cast_nonneg _)
  have hm : NativeBounds 4 U (SelectedPrimary.h * (1/2 + σ)) (fun m ↦ (2 * SelectedPrimary.h) * m)
      (fun (_ : Unit) n z ↦ x.state.meanGoodResidual (SelectedPrimary.commonContext B) n z.1) := by
    apply (native_lift SelectedInitialization.geometry.strip.isOpen_domain H.mean_native).weaken
      (by norm_num)
    intro m
    simp only [sub_zero]
    exact (sub_le_self _ (hβ m)).trans
      (mul_le_mul_of_nonneg_left (by linarith) SelectedPrimary.outgoing.data.h_pos.le)
  have hb : NativeBounds 4 U (SelectedPrimary.h * (1/2 + σ)) (fun m ↦ (2 * SelectedPrimary.h) * m)
      (fun (_ : Unit) ↦ x.state.errors.base) := by
    rw [hbase]
    exact (baseError_native B (1/2 + σ)).weaken (by norm_num)
      (fun m ↦ by simpa only [sub_zero] using sub_le_self (SelectedPrimary.h * (1/2 + σ)) (hβ m))
  have ha : NativeBounds 4 U (SelectedPrimary.h * (1/2 + σ)) (fun m ↦ (2 * SelectedPrimary.h) * m)
      (fun (_ : Unit) ↦ x.state.errors.aliasError) := by
    rw [H.representation.alias_eq_lift H.aliasCoefficients]
    exact (native_lift SelectedInitialization.geometry.strip.isOpen_domain
      (native_on_strip (mean_source (H.axisFlat (1/2 + σ))))).weaken
      (by norm_num) (fun m ↦ by cas)
  have he := excluded_nativeBounds (by norm_num : 1 ≤ 4) hU x.state.errors hb
    (H.gaussian_field_native hN (1/2 + σ)) ha
  have hs := label_sum_native hN x.coefficients.labels x.coefficients.residualBand (source x)
    (fun l ↦ ⟨(H.carrier l).frequency, (H.carrier l).phase, (H.carrier l).angular⟩)
    (fun l n _ i j hj ↦ mem_modes ((H.sourceBand l).1 n i j hj))
    (fun l n z hz hn i j ↦
    congrFun ((HarmonicSourceSupport.residualSource_zero_germ_on
      (SelectedPrimary.commonContext B) x.state (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
      SelectedInitialization.geometry.domain_open (labelCarrier_closed l) (H.inputSupport l) j n hz
      hn).eq_of_nhds) i) H.source_native
  -- Distinct labels have disjoint oscillation supports on the lifted strip.
  have hdis (n : ℕ) {l k : Index B N0} (hlk : l ≠ k) :
      Disjoint (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain ∩
        tsupport ((x.coefficients.blocks l).oscillation n))
        (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain ∩
          tsupport ((x.coefficients.blocks k).oscillation n)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hl := mem_labelCarrier_of_mem_tsupport
      (fun y hy hn ↦ oscillation_eq_zero_of_coefficients _ n y
      (H.wave_coeff_zero_off l n y.1 hy hn)) hz.1 hz.2
    have hk := mem_labelCarrier_of_mem_tsupport
      (fun y hy hn ↦ oscillation_eq_zero_of_coefficients _ n y
      (H.wave_coeff_zero_off k n y.1 hy hn)) hz'.1 hz'.2
    exact Set.disjoint_left.mp (SelectedCarrierGeometry.labelCarrier_disjoint hN n
      (show (l.2, l.1) ≠ (k.2, k.1) from fun he ↦ hlk (Prod.swap_injective he)))
      ⟨hz.1.1, hl⟩ ⟨hz'.1.1, hk⟩
  apply ((hs.add (by norm_num) hU hm).add (by norm_num) hU he).congr hU
  intro _ n _ z hz
  ext i
  simpa only [Pi.add_apply, Finset.sum_apply] using
    (H.fullResidual_decomposition
      (H.extraction_regular n (fun _ _ _ _ hne ↦ hdis n hne)) hz i).symm

end Invariant

/-! ## Restriction through the selected dyadic band, including radial edges -/

open ProblemStatement

/-- Geometry of the band selected by the dyadic argument: for a point `w` of `S` with
`Q n` comparable to `physicalQ h w`, the scaled radius lies in the annulus and each polar
graph lands in `U` and in the closure of `V`. The upper comparison is strict. -/
structure SelectedGeometry (a b h : ℝ) (N Δ : ℕ) (gap : ℕ → ℕ)
    (U V : Set Cylinder) (S : Set SpaceTime) : Prop where
  /-- The gap is bounded by `Δ` from band `N` on. -/
  gap_le : ∀ n, N ≤ n → gap n ≤ Δ
  /-- The scaled radius lies in the annulus `[a, b]`. -/
  annulus : ∀ n, N ≤ n → ∀ w, w ∈ preterminal → physicalQ h w ≤ ChartScales.Q n →
    ChartScales.Q n < 2 * physicalQ h w → w ∈ S → scaledRadial n w ∈ PhysicalGraphBounds.annulus a b
  /-- Each polar graph through the annulus lands in `U`. -/
  in_domain : ∀ n, N ≤ n → ∀ w, w ∈ preterminal → physicalQ h w ≤ ChartScales.Q n →
    ChartScales.Q n < 2 * physicalQ h w → w ∈ S → ∀ j,
    scaledRadial n w ∈ PolarCharts.chartDomain a j → polarGraph a h j n (gap n) w ∈ U
  /-- Each polar graph through the annulus lands in the closure of `V`. -/
  in_closure : ∀ n, N ≤ n → ∀ w, w ∈ preterminal → physicalQ h w ≤ ChartScales.Q n →
    ChartScales.Q n < 2 * physicalQ h w → w ∈ S → ∀ j,
    scaledRadial n w ∈ PolarCharts.chartDomain a j → polarGraph a h j n (gap n) w ∈ closure V

/-- On `S` near the origin, native bounds for the full residual give a pointwise jet bound
for the physical residual, through the selected band. -/
private theorem residual_jet_bound_of_selectedGeometry {a b h gain β : ℝ} {N Δ : ℕ} {gap : ℕ → ℕ}
    {U V : Set Cylinder} {S : Set SpaceTime} {c : Context Point} {s : State Point}
    {p₀ : ℕ → Cylinder → ℝ} {u : VelocityField} {P : PressureField}
    (r : StateRealization h N gap U c s p₀ u P)
    (g : SelectedGeometry a b h N Δ gap U V S)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hN : 4 ≤ N)
    (hf : NativeBounds N V gain (fun m ↦ β * m)
      (fun (_ : Unit) ↦ LiftedMeanResidual.fullResidual c s)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, w ∈ preterminal → |w.1| ≤ 1 → physicalQ h w ≤ ChartScales.Q N →
      w ∈ S → ‖iteratedFDeriv ℝ m (residual u P) w‖ ≤
        C * physicalQ h w ^ (gain - physicalLoss h β m) := by
  obtain ⟨A, hA, e, hb⟩ := hf.bounds m
  obtain ⟨C, hC, hCbound⟩ := cartesianPull_jet_bound (b := b) hh.le hh1.le ha Δ m
    (gain - β * m) (residualDegree h) e A hA
  refine ⟨C, hC, ?_⟩
  intro w hw ht hsmall hwS
  have hq := physicalQ_pos hh hh1 hw
  obtain ⟨n, hn, hlo, hhi⟩ := PhysicalMeanJetBounds.exists_comparable_band N hq hsmall
  have hlo' : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
  have hann := g.annulus n hn w hw hlo hhi hwS
  obtain ⟨j, hj⟩ := PolarCharts.annulus_covered ha hann
  have hc := PolarCharts.sector_subset_chartDomain ha j hj
  have hdom := g.in_domain n hn w hw hlo hhi hwS j hc
  have hcl := g.in_closure n hn w hw hlo hhi hwS j hc
  have hsmooth := realization_native_smooth r hn
  have hbound : ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (LiftedMeanResidual.fullResidual c s n) (polarGraph a h j n (gap n) w)‖ ≤
        A * ChartScales.Q n ^ (gain - β * m) * ChartScales.S n ^ e := by
    intro k hk
    exact jet_bound_at_closure (hsmooth.contDiffAt (r.domain_open.mem_nhds hdom)) hcl k
      (fun z hz ↦ hb () n hn z hz k hk)
  rw [(((r.chartIdentity ha).germ ha r.domain_open hn j hw hann hc hdom).iteratedFDeriv (𝕜 := ℝ)
    m).eq_of_nhds]
  have he := hCbound n (hN.trans hn) (gap n) (g.gap_le n hn) w hann ht (physicalQ h w) hq
    hlo' hhi.le j (LiftedMeanResidual.fullResidual c s n)
    (SmoothNear.of_open r.domain_open hsmooth hdom)
    (by simpa only [Real.rpow_natCast] using hbound)
  have hexp : gain - β * m - PhysicalMeanJetBounds.loss (residualDegree h) m =
      gain - physicalLoss h β m := by
    unfold physicalLoss
    ring
  simpa only [hexp] using he

/-- The jet rate of the physical residual near the origin: on `S` from the native bounds,
off `S` from the jet rate of the outside fields. -/
private theorem residual_jetRate_of_selectedGeometry {a b h gain β : ℝ} {N Δ : ℕ} {gap : ℕ → ℕ}
    {U V : Set Cylinder} {S : Set SpaceTime} {c : Context Point} {s : State Point}
    {p₀ : ℕ → Cylinder → ℝ} {u u₀ : VelocityField} {P P₀ : PressureField}
    (r : StateRealization h N gap U c s p₀ u P)
    (g : SelectedGeometry a b h N Δ gap U V S)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hN : 4 ≤ N)
    (hf : NativeBounds N V gain (fun m ↦ β * m)
      (fun (_ : Unit) ↦ LiftedMeanResidual.fullResidual c s))
    (houtside : ∀ w, w ∈ preterminal → physicalQ h w < ChartScales.Q N → w ∉ S →
      u =ᶠ[𝓝 w] u₀ ∧ P =ᶠ[𝓝 w] P₀) (m : ℕ)
    (hbase : DiagonalResidual.JetRate (GlobalBaseError.originPast ⊓ 𝓟 Sᶜ)
      (physicalQ h) (residual u₀ P₀) m (gain - physicalLoss h β m)) :
    DiagonalResidual.JetRate GlobalBaseError.originPast (physicalQ h) (residual u P) m
      (gain - physicalLoss h β m) := by
  obtain ⟨C, hC, hb⟩ := residual_jet_bound_of_selectedGeometry r g hh hh1 ha hN hf m
  obtain ⟨B, hB, hbase⟩ := hbase
  rw [Filter.eventually_inf_principal] at hbase
  have hsmall : ∀ᶠ w in GlobalBaseError.originPast, physicalQ h w < ChartScales.Q N :=
    (GlobalBaseError.originPast_q_tendsto_zero hh hh1).eventually
      (gt_mem_nhds (ChartScales.Q_pos N))
  refine ⟨B + C, add_nonneg hB hC, ?_⟩
  filter_upwards [hbase, hsmall, eventually_time_small (0 : ℝ^3),
    GlobalBaseError.originPast_before] with w hbw hsw ht hw
  have hq := physicalQ_pos hh hh1 hw
  by_cases hs : w ∈ S
  · exact (hb w hw ht hsw.le hs).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hB) (Real.rpow_pos_of_pos hq _).le)
  · have hg := houtside w hw hsw hs
    have he : residual u P =ᶠ[𝓝 w] residual u₀ P₀ :=
      ResidualRegularity.residual_eventuallyEq hg.1 hg.2
    rw [(he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    exact (hbw hs).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hC) (Real.rpow_pos_of_pos hq _).le)

/-- The scaled graph map of band `n`, the band graph of the common window, which takes physical
space-time points to the slow chart of `Q = Q n`. -/
noncomputable def _root_.NavierStokes.SelectedCandidateConstruction.graph (n : ℕ) :
    PhysicalResidualBridge.ScaledGraph :=
  PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
    (CommonWindow.index SelectedPrimary.h n)

open SelectedCandidateConstruction (graph)

/-- The band graph with gap `commonGap n` is `graph n`. -/
private theorem bandGraph_windowGap (n : ℕ) :
    bandGraph SelectedPrimary.h n (commonGap n) = graph n := by
  simp only [bandGraph, commonGap_index, SelectedCandidateConstruction.graph]

/-- The base pressure in band `n`. -/
noncomputable def bandBasePressure (B n : ℕ) : Cylinder → ℝ :=
  SelectedBaseResidual.basePressure SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B n

/-- A physical velocity and pressure realizing the state `s`: on each band graph they are
regular and agree near each point with the base plus the increments of `s`, and outside
the active cone before `Q N` they equal the base fields. -/
structure PhysicalFields (B N : ℕ) (U : Set Cylinder) (s : State Point)
    (u : VelocityField) (P : PressureField) : Prop where
  /-- The velocity is `C^2` on the band graph sources. -/
  velocity_smooth : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (graph n) U →
    ContDiffAt ℝ 2 u (z.1, CylindricalResidual.chart z.2)
  /-- The pressure is differentiable on the band graph sources. -/
  pressure_differentiable : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (graph n) U →
    DifferentiableAt ℝ P (z.1, CylindricalResidual.chart z.2)
  /-- Near each band graph source point, the velocity is the base plus the increment. -/
  velocity_germ : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (graph n) U →
    (fun y : SpaceTime ↦ u (y.1, CylindricalResidual.chart y.2)) =ᶠ[𝓝 z]
      (fun y ↦ CylindricalResidual.frame (y.2 1)
        (PhysicalResidualTZ.velocityTZ (graph n)
          (fun v i ↦ PhysicalResidualBridge.baseComponents
            (SelectedPrimary.commonContext B) n v i +
            PhysicalResidualBridge.incrementComponents s n v i) y))
  /-- Near each band graph source point, the pressure is the base plus the increment. -/
  pressure_germ : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (graph n) U →
    CylindricalResidual.pressurePullback P =ᶠ[𝓝 z]
      PhysicalResidualTZ.pressureTZ (graph n)
        (fun v ↦ bandBasePressure B n v + s.totalPressureIncrement n v)
  /-- Outside the active cone and below `Q N`, the fields are the base fields. -/
  exterior : ∀ w, w ∈ preterminal → physicalQ SelectedPrimary.h w < ChartScales.Q N →
    w ∉ SelectedPolarCoverage.active →
    u w = AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B w ∧
    P w = AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B w

/-- Outside the active cone and below `Q N`, the physical fields agree with the base fields
near each point. -/
private theorem PhysicalFields.exterior_germs {B N : ℕ} {U : Set Cylinder} {s : State Point}
    {u : VelocityField} {P : PressureField} (d : PhysicalFields B N U s u P)
    {w : SpaceTime} (hw : w ∈ preterminal)
    (hq : physicalQ SelectedPrimary.h w < ChartScales.Q N)
    (hout : w ∉ SelectedPolarCoverage.active) :
    u =ᶠ[𝓝 w] AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B ∧
    P =ᶠ[𝓝 w] AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B := by
  have hs : ∀ᶠ y in 𝓝 w, physicalQ SelectedPrimary.h y < ChartScales.Q N :=
    (physicalQ_smoothAt SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half hw).continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds hq)
  have he : ∀ᶠ y in 𝓝 w,
      u y = AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B y ∧
      P y = AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B y := by
    filter_upwards [SelectedPolarCoverage.exterior_open.mem_nhds ⟨hw, hout⟩, hs] with y hy hys
    exact d.exterior y hy.1 hys hy.2
  exact ⟨he.mono (fun _ h ↦ h.1), he.mono (fun _ h ↦ h.2)⟩

namespace Invariant

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)} (H : Invariant σ x)

include H

/-- A state satisfying the invariant, with its physical fields, is a state realization with
the base pressure and gap `commonGap`. -/
private theorem stateRealization {N : ℕ} {U : Set Cylinder} {u : VelocityField} {P : PressureField}
    (hopen : IsOpen U) (hpos : ∀ z ∈ U, 0 < z.1.1)
    (hdom : ∀ z ∈ U, z.1 ∈ SelectedInitialization.geometry.domain)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B)
    (d : PhysicalFields B N U x.state u P) :
    StateRealization SelectedPrimary.h N commonGap U (SelectedPrimary.commonContext B) x.state
      (bandBasePressure B) u P := by
  have hd : U ⊆ SelectedBaseResidual.domain := by
    intro z hz
    exact ⟨hpos z hz, SelectedInitialization.geometry.region.time_pos _ (hdom z hz)⟩
  refine ⟨hopen, fun z hz ↦ (hpos z hz).ne', fun n _ ↦ Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro n _
    rw [bandGraph_windowGap]
    exact CommonBaseContext.operators_match_physical SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h)
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal) n
  · intro n _ i
    exact (SelectedBaseResidual.baseComponents_smooth SelectedPrimary.certificate
      SelectedPrimary.modulation
      SelectedPrimary.upper B (CommonWindow.index SelectedPrimary.h) n i).mono hd
  · intro n _ i
    have hw (i : Fin 3) := (H.oscillationSmooth n i).mono (fun z hz ↦ ⟨hdom z hz, Set.mem_univ _⟩)
    fin_cases i
    · exact ((H.primitives.mean.radial.smooth n).comp contDiffOn_fst hdom).add (hw 0)
    · exact ((H.primitives.mean.angular.smooth n).comp contDiffOn_fst hdom).add (hw 1)
    · exact ((H.primitives.mean.axial.smooth n).comp contDiffOn_fst hdom).add (hw 2)
  · intro n _
    exact (SelectedBaseResidual.basePressure_smooth SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B n).mono (fun z hz ↦ (hd hz).2)
  · intro n _
    let G := SelectedInitialization.geometry
    have hp := (H.primitives.pressure G.inner_pos G.exponent_pos G.length_eq
      (congrArg State.pressure H.reconstructed)).smooth n
    exact (hp.comp contDiffOn_fst hdom).add
      ((H.oscillatoryPressureSmooth n).mono (fun z hz ↦ ⟨hdom z hz, Set.mem_univ _⟩))
  · intro n _ z hz i
    rw [bandGraph_windowGap, hbase]
    exact SelectedBaseResidual.fixed_base_residual SelectedPrimary.certificate
      SelectedPrimary.modulation
      SelectedPrimary.upper B (CommonWindow.index SelectedPrimary.h) n (hd hz) i
  · simpa only [bandGraph_windowGap] using d.velocity_smooth
  · simpa only [bandGraph_windowGap] using d.pressure_differentiable
  · simpa only [bandGraph_windowGap] using d.velocity_germ
  · simpa only [bandGraph_windowGap] using d.pressure_germ

end Invariant

/-! ## Residual rates for the physical stages -/

/-- The polar coverage gives the selected band geometry on the active cone. -/
private theorem selectedGeometry_polar (N : ℕ) :
    SelectedGeometry SelectedPolarCoverage.inner SelectedPolarCoverage.outer SelectedPrimary.h N
      (CommonWindow.gap SelectedPrimary.h) commonGap SelectedPolarCoverage.nativeDomain
      (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain)
      SelectedPolarCoverage.active := by
  constructor
  · intro n _
    have hh := CommonWindow.native_le_index_add SelectedPrimary.h
      SelectedPrimary.outgoing.data.h_pos.le n
    unfold commonGap
    omega
  · intro n _ w hw hlo hhi hs
    exact SelectedPolarCoverage.scaledRadial_mem_annulus n hw hs hlo hhi
  · intro n _ w hw hlo hhi hs j hj
    exact SelectedPolarCoverage.polarGraph_mem_nativeDomain j n (commonGap n) hw hs hlo hhi hj
  · intro n _ w hw hlo hhi hs j hj
    exact SelectedPolarCoverage.polarGraph_mem_closure j n (commonGap n) hw hs hlo hhi hj

/-- Physical fields on the native polar domain. -/
abbrev PhysicalData (B N : ℕ) (s : State Point) (u : VelocityField) (P : PressureField) :=
  PhysicalFields B N SelectedPolarCoverage.nativeDomain s u P

/-- The derivative loss at order `m`, for phase loss `2h`. -/
noncomputable def fixedLoss (m : ℕ) : ℝ := physicalLoss SelectedPrimary.h (2 * SelectedPrimary.h) m

namespace Invariant

variable {B N0 N : ℕ} {σ : ℝ} {x : CycleState (Index B N0)} (H : Invariant σ x)

include H

/-- The Navier-Stokes residual of the physical fields has jet rate `h (1/2 + σ) - fixedLoss m`
near the origin. The fields `d` only identify the residual; the bounds come from the
invariant. -/
theorem residual_jetRate {u : VelocityField} {P : PressureField}
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B)
    (d : PhysicalData B N x.state u P) (m : ℕ) :
    DiagonalResidual.JetRate GlobalBaseError.originPast (physicalQ SelectedPrimary.h)
      (residual u P) m (SelectedPrimary.h * (1/2 + σ) - fixedLoss m) := by
  have hr := H.stateRealization SelectedPolarCoverage.nativeDomain_open
    (fun z hz ↦ hz.1.2)
    (fun z hz ↦ hz.1.1) hbase d
  exact residual_jetRate_of_selectedGeometry hr (selectedGeometry_polar N)
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
    SelectedPolarCoverage.inner_pos hN
    (native_restrict (H.native_residual hGeom hbase) hN (Subset.refl _))
    (fun _ hw hq hout ↦ d.exterior_germs hw hq hout) m
    (base_exterior_jetRate B m _)

end Invariant

/-- The finite-residual input of the mixed diagonal assembly. `J` is the number of
completed correction cycles, with the initialized state at `J = 0`. The derivative loss
is fixed before `J` is chosen. -/
theorem finite_residual_rates {B N0 N : ℕ}
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (p : ℕ → CycleParameters (Index B N0)) (u : ℕ → VelocityField) (P : ℕ → PressureField)
    (H : ∀ J, Invariant (SelectedIterationLedger.sigma J)
      (CycleState.iterate p (SelectedPrimary.commonContext B)
        (SelectedInitialization.initialCycleState B N0) J))
    (d : ∀ J, PhysicalData B N
      (CycleState.iterate p (SelectedPrimary.commonContext B)
        (SelectedInitialization.initialCycleState B N0) J).state
      (u J) (P J)) :
    ∀ J m, DiagonalResidual.JetRate GlobalBaseError.originPast (physicalQ SelectedPrimary.h)
      (fun w ↦ navierStokesResidual (u J) (P J) w.1 w.2) m
      (SelectedIterationLedger.gain SelectedPrimary.h J - fixedLoss m) := by
  intro J m
  -- The cycle steps do not change the base error.
  have hbase : (CycleState.iterate p (SelectedPrimary.commonContext B)
      (SelectedInitialization.initialCycleState B N0) J).state.errors.base =
        SelectedInitialMean.baseError B := by
    rw [← (SelectedInitialization.initialState_error_components B N0).1]
    clear H d
    induction J with
    | zero => rfl
    | succ J ih =>
      change ((p J).next (CycleState.iterate p _ _ J).coefficients _
        (CycleState.iterate p _ _ J).state).errors.base = _
      rw [CycleParameters.next_base_error, ih]
  have he := (H J).residual_jetRate hGeom hN hbase (d J) m
  have hgain := SelectedIterationLedger.gain_le_residualWave
    SelectedPrimary.outgoing.data.h_pos.le J
  change SelectedIterationLedger.gain SelectedPrimary.h J ≤
    SelectedPrimary.h * (1/2 + SelectedIterationLedger.sigma J) at hgain
  exact he.weaken origin_positive_small (sub_le_sub_right hgain _)

end NavierStokes.SelectedCycleResidualBounds
