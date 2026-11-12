/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization.AssembledPrimary

/-!
# The moving mean correction at initialization

Regularity of the raw moving mean fields, their temporal bounds, the debt left after
the mean correction, and the `PrimaryMeanData` bundle carried through the rank
composition. The last section concludes the mean part of Proposition 9.5.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.5: the temporal mean update (8.20) and the five-equation correction
  (8.25) at initialization, and the defects they leave.
-/

noncomputable section

namespace NavierStokes.CorrectionInitialization

open Set Filter MeasureTheory CorrectionState MovingMomentBounds
open scoped BigOperators ContDiff Topology InnerProductSpace

namespace MovingInitialization

open Set Filter CorrectionState WeightedClasses MeanIncrementBounds VariableGaugeMean
    LocalSignedRequest
open scoped ContDiff Topology

namespace InitialRegularity

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Directional derivatives of periodic functions are periodic. -/
private theorem periodic_directional {V : Set S} (hV : IsOpen V)
    {f : PressureStream.Lift S → ℝ} (hp : PhysicalMeanDomain.PeriodicOn V f)
    (v : PressureStream.Lift S) :
    PhysicalMeanDomain.PeriodicOn V (fun x ↦ fderiv ℝ f x v) := by
  intro R s hs Y k
  let a : PressureStream.Lift S := (0, (0, ((k.1 : ℝ), (k.2 : ℝ))))
  have he : (fun x : PressureStream.Lift S ↦ f (x + a)) =ᶠ[𝓝 (R, (s, Y))] f := by
    filter_upwards [(PhysicalMeanDomain.slowDomain_open hV).mem_nhds hs] with x hx
    simpa only [a, Prod.add_def, add_zero] using hp x.1 x.2.1 hx x.2.2 k
  have hd : fderiv ℝ (fun x ↦ f (x + a)) (R, (s, Y)) = fderiv ℝ f (R, (s, Y)) := he.fderiv_eq
  rw [fderiv_comp_add_right] at hd
  simpa only [a, Prod.add_def, add_zero] using
    congrArg (fun L : PressureStream.Lift S →L[ℝ] ℝ ↦ L v) hd

/-- The radial divergence of periodic fields is periodic. -/
private theorem periodic_radialDiv {V : Set S} (hV : IsOpen V)
    (o : Operators (PressureStream.Lift S)) (hR : o.radius = Prod.fst)
    (hprofile : ∀ R s, s ∈ V → ∀ Y,
      o.radialProfile (R, (s, Y)) = o.radialProfile (R, (s, 0)))
    {f : ScalarField (PressureStream.Lift S)} (hp : ∀ n, PhysicalMeanDomain.PeriodicOn V (f n))
    (c : ℝ) : ∀ n, PhysicalMeanDomain.PeriodicOn V (o.radialDiv c f n) := by
  intro n R s hs Y k
  simp only [Operators.radialDiv, Operators.dr, graphDerivative, Operators.invRadius,
    hR, periodic_directional hV (hp n) o.eR R s hs Y k,
    periodic_directional hV (hp n) o.vR R s hs Y k,
    hp n R s hs Y k, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [hprofile R s hs _, hprofile R s hs Y]

/-- The axial derivative of periodic fields is periodic. -/
private theorem periodic_dz {V : Set S} (hV : IsOpen V)
    (o : Operators (PressureStream.Lift S))
    {f : ScalarField (PressureStream.Lift S)} (hp : ∀ n, PhysicalMeanDomain.PeriodicOn V (f n)) :
    ∀ n, PhysicalMeanDomain.PeriodicOn V (o.dz f n) := by
  intro n R s hs Y k
  simp only [Operators.dz, periodic_directional hV (hp n) o.eZ R s hs Y k]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- A gauge-supported function vanishes outside the window `[ell a, ell b]`. -/
private theorem value_zero_off_gauge {a b : ℝ} {V : Set S} {ell : S → ℝ}
    {f : PressureStream.Lift S → ℝ} (hf : SupportedGauge a b ell V f)
    {x : PressureStream.Lift S} (hx : x.2.1 ∈ V)
    (hr : x.1 ∉ Icc (ell x.2.1 * a) (ell x.2.1 * b)) : f x = 0 := by
  by_contra hn
  exact hr (hf x hx hn)

/-- A gauge-supported function has zero derivative outside the window `[ell a, ell b]`. -/
private theorem deriv_zero_off_gauge {a b : ℝ} {V : Set S} (hV : IsOpen V) {ell : S → ℝ}
    (hell : ContinuousOn ell V) {f : PressureStream.Lift S → ℝ}
    (hf : SupportedGauge a b ell V f) {x : PressureStream.Lift S} (hx : x.2.1 ∈ V)
    (hr : x.1 ∉ Icc (ell x.2.1 * a) (ell x.2.1 * b)) (v : PressureStream.Lift S) :
    fderiv ℝ f x v = 0 :=
  value_zero_off_gauge (fderiv_apply_supportedGauge hV hell hf (fun _ ↦ v)) hx hr

end InitialRegularity

section RawRegularity

variable {coord : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = qLength coord)
    (c : Context Point) (u : State Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hprofile : ∀ R s, s ∈ U.carrier → ∀ Y,
      c.operators.radialProfile (R, (s, Y)) = c.operators.radialProfile (R, (s, 0)))
    (hm : u.mean = ⟨0, 0, 0⟩)
    (hWc : ∀ i j n, ContDiffOn ℝ ∞ (u.covariance i j n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hWp : ∀ i j n, PhysicalMeanDomain.PeriodicOn U.carrier (u.covariance i j n))
    (hWs : ∀ i j n, SupportedGauge g.radial.inner g.radial.outer (qLength coord)
      U.carrier (u.covariance i j n))

include hop hprofile hm hWp in
/-- The radial forcing `g_r` of (8.3) is periodic for a zero-mean state. -/
private theorem zeroMean_gr_periodic : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.gr c n) := by
  rw [zeroMean_gr c u hm]
  intro n R s hs Y k
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    InitialRegularity.periodic_radialDiv U.isOpen c.operators hop.radius_eq hprofile (hWp 0 0) 1 n R
        s hs Y k,
    InitialRegularity.periodic_dz U.isOpen c.operators (hWp 2 0) n R s hs Y k,
    Operators.invRadius, hop.radius_eq, hWp 1 1 n R s hs Y k]

include ha hd hell hop hm hWc hWs in
/-- For a zero-mean state, the reconstructed pressure is smooth and gauge supported. -/
private theorem zeroMean_pressure_regular :
    (∀ n,
        ContDiffOn ℝ ∞ ((reconstructState g c u).pressure n)
        (PhysicalMeanDomain.slowDomain U.carrier)) ∧
    (∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((reconstructState g c u).pressure n)) := by
  have hgc := zeroMean_gr_smooth U ha g.radial.inner_lt_outer c u hop hm hWc hWs
  have hgs := zeroMean_gr_supportedGauge U.isOpen
    (U.qLength_contDiffOn.continuousOn)
    c u hm hWs
  constructor <;> intro n
  · simpa only [reconstructState, hell] using meanPressure_q_contDiffOn U ha
      g.radial.inner_lt_outer hd (g.radial.frequency n) g.radial.radialDirection (hgc n) (hgs n)
  · simpa only [reconstructState, hell] using meanPressure_q_supportedGauge U ha
      g.radial.inner_lt_outer hd (g.radial.frequency n) g.radial.radialDirection (hgc n) (hgs n)

include hell hop hprofile hm hWp in
/-- For a zero-mean state, the reconstructed pressure is periodic. -/
private theorem zeroMean_pressure_periodic :
    ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier ((reconstructState g c u).pressure n) := by
  intro n
  simpa only [reconstructState, hell] using meanPressure_periodicOn g.radial.inner_lt_outer
    g.radial.exponent (g.radial.frequency n) (qLength coord) g.radial.radialDirection
    (zeroMean_gr_periodic U c u hop hprofile hm hWp n)

include ha hd hell hop hm hWc hWs in
/-- The angular and axial mean residuals of the reconstructed state are smooth. -/
private theorem zeroMean_raw_smooth
    (hθc : ∀ n, ContDiffOn ℝ ∞ (c.virtualTheta n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hzc : ∀ n, ContDiffOn ℝ ∞ (c.virtualAxial n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hθs : ∀ n,
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (c.virtualTheta n))
    (hzs : ∀ n,
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (c.virtualAxial n)) :
    (∀ n,
        ContDiffOn ℝ ∞ ((reconstructState g c u).thetaResidual c n)
        (PhysicalMeanDomain.slowDomain U.carrier)) ∧
    (∀ n,
        ContDiffOn ℝ ∞ ((reconstructState g c u).axialResidual c n)
        (PhysicalMeanDomain.slowDomain U.carrier)) := by
  obtain ⟨a₀, b₀, L₀, ha₀, _, _, _, hleft, hright, _⟩ :=
    qLength_reference_bounds U ha g.radial.inner_lt_outer
  have hshell (f : ScalarField Point)
      (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
      (hs : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (f n)) :
      LocalRankDefect.LocalShell a₀ b₀ U.carrier f :=
    ⟨hf, fun n ↦ (hs n).supportedOn hleft hright⟩
  have hW := fun i j ↦ hshell (u.covariance i j) (hWc i j) (hWs i j)
  have hθ := hshell c.virtualTheta hθc hθs
  have hz := hshell c.virtualAxial hzc hzs
  obtain ⟨hpc, hps⟩ := zeroMean_pressure_regular U g ha hd hell c u hop hm hWc hWs
  have hp := hshell (reconstructState g c u).pressure hpc hps
  have hm' : (reconstructState g c u).mean = ⟨0, 0, 0⟩ := hm
  constructor
  · rw [zeroMean_theta c (reconstructState g c u) hm']
    exact ((((hW 0 1).radialDiv ha₀ U.isOpen hop 2).add
      ((hW 2 1).dz U.isOpen c.operators)).sub (hθ.radialDiv ha₀ U.isOpen hop 2)).smooth
  · rw [zeroMean_axial c (reconstructState g c u) hm']
    exact ((((hW 0 2).radialDiv ha₀ U.isOpen hop 1).add
      (((hW 2 2).add hp).dz U.isOpen c.operators)).sub (hz.radialDiv ha₀ U.isOpen hop 1)).smooth

include ha hd hell hop hm hWc hWs in
/-- The angular and axial mean residuals of the reconstructed state are gauge supported. -/
private theorem zeroMean_raw_supported
    (hθs : ∀ n,
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (c.virtualTheta n))
    (hzs : ∀ n,
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (c.virtualAxial n)) :
    (∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((reconstructState g c u).thetaResidual c n)) ∧
    (∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((reconstructState g c u).axialResidual c n)) := by
  classical
  have hL : ContinuousOn (qLength coord) U.carrier :=
    U.qLength_contDiffOn.continuousOn
  obtain ⟨_, hps⟩ := zeroMean_pressure_regular U g ha hd hell c u hop hm hWc hWs
  have hm' : (reconstructState g c u).mean = ⟨0, 0, 0⟩ := hm
  have hr (f : ScalarField Point)
      (hs : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (f n))
      (k : ℝ) (n : ℕ) (x : Point) (hx : x.2.1 ∈ U.carrier)
      (h : x.1 ∉ Icc (qLength coord x.2.1 * g.radial.inner) (qLength coord x.2.1 * g.radial.outer))
          :
      c.operators.radialDiv k f n x = 0 := by
    have hv := InitialRegularity.value_zero_off_gauge (hs n) hx h
    have hd := InitialRegularity.deriv_zero_off_gauge U.isOpen hL (hs n) hx h
    simp [Operators.radialDiv, Operators.dr, graphDerivative, hv, hd]
  have hz (f : ScalarField Point)
      (hs : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (f n))
      (n : ℕ) (x : Point) (hx : x.2.1 ∈ U.carrier)
      (h : x.1 ∉ Icc (qLength coord x.2.1 * g.radial.inner) (qLength coord x.2.1 * g.radial.outer))
          :
      c.operators.dz f n x = 0 := by
    simp [Operators.dz, InitialRegularity.deriv_zero_off_gauge U.isOpen hL (hs n) hx h]
  constructor
  · intro n x hx hn
    by_contra h
    apply hn
    rw [zeroMean_theta c (reconstructState g c u) hm']
    simp only [Pi.sub_apply, Pi.add_apply]
    change c.operators.radialDiv 2 (u.covariance 0 1) n x +
      c.operators.dz (u.covariance 2 1) n x - c.operators.radialDiv 2 c.virtualTheta n x = 0
    rw [hr _ (hWs 0 1) 2 n x hx h, hz _ (hWs 2 1) n x hx h, hr _ hθs 2 n x hx h]
    ring
  · intro n x hx hn
    by_contra h
    apply hn
    rw [zeroMean_axial c (reconstructState g c u) hm']
    have hsum : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.covariance 2 2 n + (reconstructState g c u).pressure n) := by
      intro n y hy hne
      by_contra hr'
      exact hne (by simp [InitialRegularity.value_zero_off_gauge (hWs 2 2 n) hy hr',
        InitialRegularity.value_zero_off_gauge (hps n) hy hr'])
    simp only [Pi.sub_apply, Pi.add_apply]
    change c.operators.radialDiv 1 (u.covariance 0 2) n x +
      c.operators.dz (u.covariance 2 2 + (reconstructState g c u).pressure) n x -
        c.operators.radialDiv 1 c.virtualAxial n x = 0
    rw [hr _ (hWs 0 2) 1 n x hx h,
      hz (u.covariance 2 2 + (reconstructState g c u).pressure) hsum n x hx h,
      hr _ hzs 1 n x hx h]
    ring

include hell hop hprofile hm hWp in
/-- The angular and axial mean residuals of the reconstructed state are periodic. -/
private theorem zeroMean_raw_periodic
    (hθp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualTheta n))
    (hzp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualAxial n)) :
    (∀ n, PhysicalMeanDomain.PeriodicOn U.carrier ((reconstructState g c u).thetaResidual c n)) ∧
    (∀ n,
        PhysicalMeanDomain.PeriodicOn U.carrier ((reconstructState g c u).axialResidual c n)) := by
  have hp := zeroMean_pressure_periodic U g hell c u hop hprofile hm hWp
  have hm' : (reconstructState g c u).mean = ⟨0, 0, 0⟩ := hm
  have hsum : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier
      (u.covariance 2 2 n + (reconstructState g c u).pressure n) := by
    intro n R s hs Y k
    exact congrArg₂ (· + ·) (hWp 2 2 n R s hs Y k) (hp n R s hs Y k)
  constructor
  · rw [zeroMean_theta c (reconstructState g c u) hm']
    intro n R s hs Y k
    exact congrArg₂ (· - ·)
      (congrArg₂ (· + ·)
        (InitialRegularity.periodic_radialDiv U.isOpen c.operators hop.radius_eq hprofile (hWp 0 1)
            2 n R s hs Y k)
        (InitialRegularity.periodic_dz U.isOpen c.operators (hWp 2 1) n R s hs Y k))
      (InitialRegularity.periodic_radialDiv U.isOpen c.operators hop.radius_eq hprofile hθp 2 n R s
          hs Y k)
  · rw [zeroMean_axial c (reconstructState g c u) hm']
    intro n R s hs Y k
    exact congrArg₂ (· - ·)
      (congrArg₂ (· + ·)
        (InitialRegularity.periodic_radialDiv U.isOpen c.operators hop.radius_eq hprofile (hWp 0 2)
            1 n R s hs Y k)
        (InitialRegularity.periodic_dz U.isOpen c.operators hsum n R s hs Y k))
      (InitialRegularity.periodic_radialDiv U.isOpen c.operators hop.radius_eq hprofile hzp 1 n R s
          hs Y k)

end RawRegularity

section TemporalBounds

variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)

include hd hell in
/-- The first temporal increment is bounded by applying the moving
torus inverse and stream to the residual of the constructed primary state. -/
private theorem zeroMean_temporal_increment_bounds
    {h : ℝ} (hh : 0 ≤ h) (hscale : ∀ n, ChartScales.S n ≤ L n)
    (index : ℕ → ℕ) (D : ℕ) (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D)
    (axial : Plane × Plane)
    (c : Context Point) (u : State Point)
    (ho : OperatorBounds
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      c.operators ChartScales.kappa)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hprofile : ∀ R s, s ∈ U.carrier → ∀ Y,
      c.operators.radialProfile (R, (s, Y)) = c.operators.radialProfile (R, (s, 0)))
    (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j,
        MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      1 (u.covariance i j))
    (hWc : ∀ i j n, ContDiffOn ℝ ∞ (u.covariance i j n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hWp : ∀ i j n, PhysicalMeanDomain.PeriodicOn U.carrier (u.covariance i j n))
    (hWs : ∀ i j n, SupportedGauge g.radial.inner g.radial.outer (qLength coord)
      U.carrier (u.covariance i j n))
    (hθ : MeanClass
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      1 c.virtualTheta)
    (hz : MeanClass
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      1 c.virtualAxial)
    (hθc : ∀ n, ContDiffOn ℝ ∞ (c.virtualTheta n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hzc : ∀ n, ContDiffOn ℝ ∞ (c.virtualAxial n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hθp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualTheta n))
    (hzp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualAxial n))
    (hθs : ∀ n,
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (c.virtualTheta n))
    (hzs : ∀ n,
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (c.virtualAxial n)) :
    IncrementBounds
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      (1 - ChartScales.kappa)
          (temporalIncrementState g h index axial c (reconstructState g c u)) := by
  obtain ⟨_, _, hcθ, hcz, _⟩ := zeroMean_reconstructed_bounds U g ha hd hcL hcR ε L hε hεone hL
    hell c u ho hop hm hW hWc hWs hθ hz
  obtain ⟨hscθ, hscz⟩ := zeroMean_raw_smooth U g ha hd hell c u hop hm hWc hWs hθc hzc hθs hzs
  obtain ⟨hspθ, hspz⟩ := zeroMean_raw_periodic U g hell c u hop hprofile hm hWp hθp hzp
  obtain ⟨_, hssz⟩ := zeroMean_raw_supported U g ha hd hell c u hop hm hWc hWs hθs hzs
  obtain ⟨hβ, hϑ, hγ⟩ := temporalIncrementState_classes U g ha hd hcL hcR ε L hε hεone hL hell
    hh hscale index D hgap axial c (reconstructState g c u) ho.epsilon_eq
    hscθ hscz hspθ hspz hssz hcθ hcz
  exact ⟨hβ, hϑ, hγ⟩

end TemporalBounds

end MovingInitialization


namespace MovingInitialization

open Set Filter CorrectionState WeightedClasses MeanIncrementBounds VariableGaugeMean
    LocalSignedRequest
open scoped ContDiff Topology

section DebtAfterMean

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab in
/-- The measured debt after a mean update is controlled by source
and flux bounds. Its smoothness and support follow from the primitive mean
and covariance fields. -/
private theorem state_debt_mem (c : Context Point) (u : State Point) {H : ℝ} (hH : 0 ≤ H)
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      c.operators ChartScales.kappa)
    (hb : BaseBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) c.base)
    (hm : IncrementBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H u.mean)
    (hgr : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H (u.gr c))
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbc : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) u.mean)
    (hms : GaugeSupportedTriple a b (qLength coord) U.carrier u.mean)
    (hW : ∀ i j, MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      H (u.covariance i j))
    (hWc : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (u.covariance i j))
    (hWs : ∀ i j, GaugeSupported a b (qLength coord) U.carrier (u.covariance i j))
    (i : Fin 3) :
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      H (fun n x ↦ debt c u n x i) := by
  have hθ : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H
      (thetaAxial c.base u.mean + u.covariance 2 1) := by
    have h1 := (Class.coefficient_mul hb.axial hm.angular).mono_exponent (by linarith : H ≤ 0 + H)
    have h2 := (Class.coefficient_mul hb.angular hm.axial).mono_exponent (by linarith : H ≤ 0 + H)
    have h3 :=
        (Class.product hm.axial hm.angular ho.weight_le_one).mono_exponent (by linarith : H ≤ H + H)
    exact ((h1.add h2).add h3).add (hW 2 1)
  have hz : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H
      (axialAxial c.base u.mean + u.covariance 2 2) := by
    have h1 := (Class.coefficient_mul hb.axial hm.axial).mono_exponent (by linarith : H ≤ 0 + H)
    have h2 :=
        (Class.product hm.axial hm.axial ho.weight_le_one).mono_exponent (by linarith : H ≤ H + H)
    exact ((Class.smul h1 2).add h2).add (hW 2 2)
  obtain ⟨hgc, hgs⟩ := CorrectionStep.state_gr_moving_regular U ha hab c u hop hbc hmc hms hWc hWs
  obtain ⟨a₀, b₀, L₀, ha₀, _, _, _, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hml : LocalRankDefect.LocalTriple a₀ b₀ U.carrier u.mean :=
    ⟨⟨hmc.radial, hms.radial.supportedOn hleft hright⟩,
      ⟨hmc.angular, hms.angular.supportedOn hleft hright⟩,
      ⟨hmc.axial, hms.axial.supportedOn hleft hright⟩⟩
  have hwl (i j : Fin 3) : LocalRankDefect.LocalShell a₀ b₀ U.carrier (u.covariance i j) :=
    ⟨hWc i j, (hWs i j).supportedOn hleft hright⟩
  have hθc := ((LocalRankDefect.thetaAxial_localShell ha₀ U.isOpen hbc hml).add (hwl 2 1)).smooth
  have hzc := ((LocalRankDefect.axialAxial_localShell ha₀ U.isOpen hbc hml).add (hwl 2 2)).smooth
  have hθs : GaugeSupported a b (qLength coord) U.carrier
      (thetaAxial c.base u.mean + u.covariance 2 1) :=
    (((hms.angular.mul_left c.base.axial).add (hms.axial.mul_left c.base.angular)).add
      (hms.axial.mul_right u.mean.angular)).add (hWs 2 1)
  have hzs : GaugeSupported a b (qLength coord) U.carrier
      (axialAxial c.base u.mean + u.covariance 2 2) :=
    (((hms.axial.mul_left c.base.axial).smul 2).add (hms.axial.mul_right u.mean.axial)).add
        (hWs 2 2)
  have hP := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hgc hgs hgr 0
  have hP2 := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hgc hgs hgr 2
  have hJθ := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hθc hθs hθ 2
  have hJz := radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hzc hzs hz 1
  fin_cases i
  · exact hP
  · exact hJθ
  · exact Class.sub hJz (Class.smul hP2 (1 / 2))

end DebtAfterMean

section TemporalSource

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The source of the updated state, including the leading radial
term. No source estimate for the output state is an input. -/
private theorem temporal_gr_mem {s : StripData (PressureStream.Lift D)}
    (g : GaugeData D) (h : ℝ) (index : ℕ → ℕ) (axial : D × Plane)
    (c : Context (PressureStream.Lift D)) (u : State (PressureStream.Lift D)) {H κ : ℝ}
    (ho : OperatorBounds s c.operators κ) (hb : BaseBounds s c.base)
    (hm : MeanIncrementBounds.CumulativeBounds s u.mean)
    (hi : IncrementBounds s H (temporalIncrementState g h index axial c u))
    (hH : 9 / 10 ≤ H) (hκ : 2 * κ ≤ 9 / 10)
    (hW : ∀ i j, SmoothOn s.domain (u.covariance i j))
    (hgr : MeanClass s H (u.gr c)) :
    MeanClass s H ((temporalStageState g h index axial c u).gr c) := by
  have hdelta := gr_change_mem ho hb hm hi hH u.covariance hW hκ
  have hnew : (temporalStageState g h index axial c u).gr c =
      MeanIncrementBounds.gr c.operators c.base
        (updated u.mean (temporalIncrementState g h index axial c u)) u.covariance := by
    change MeanIncrementBounds.gr c.operators c.base _ _ = _
    rw [CorrectionStep.gaugeTemporalStage_covariance]
    rfl
  apply class_congr (hgr.add hdelta)
  intro n x _
  rw [hnew]
  change _ = u.gr c n x + (_ - u.gr c n x)
  ring

end TemporalSource

end MovingInitialization

namespace MovingInitialization

open Set Filter CorrectionState WeightedClasses MeanIncrementBounds VariableGaugeMean
    LocalSignedRequest
open scoped ContDiff Topology

section PrimaryMeanData

variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

local notation "st" =>
    movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL

/-- Data of the base, primary covariance, and virtual stress. No
bound on the pressure, residual, temporal increment, or rank output is a field. -/
structure PrimaryMeanData (c : Context Point) (u : State Point) : Prop where
  /-- The radial gauge exponent is positive. -/
  exponent_pos : 0 < g.radial.exponent
  /-- The gauge length is the fixed chart length at every stage. -/
  gauge_length : ∀ n, g.length n = qLength coord
  /-- The mean operators satisfy the strip bounds with loss `κ`. -/
  operators : OperatorBounds st c.operators ChartScales.kappa
  /-- The base velocity satisfies the strip base bounds. -/
  base : BaseBounds st c.base
  /-- The mean operators have the local radial-coordinate form. -/
  localOperators : LocalRankDefect.LocalOperators U.carrier c.operators
  /-- The base velocity triple is smooth on the positive radial domain. -/
  base_smooth : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base
  /-- The radial operator profile is independent of the auxiliary axial coordinate. -/
  profile : ∀ R s, s ∈ U.carrier → ∀ Y,
    c.operators.radialProfile (R, (s, Y)) = c.operators.radialProfile (R, (s, 0))
  /-- The initial mean velocity triple vanishes. -/
  mean_zero : u.mean = ⟨0, 0, 0⟩
  /-- Each covariance entry has mean bounds of order one. -/
  covariance : ∀ i j, MeanClass st 1 (u.covariance i j)
  /-- Each covariance entry is smooth on the slow physical domain. -/
  covariance_smooth : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (u.covariance i j)
  /-- Each covariance entry is periodic on the physical parameter domain. -/
  covariance_periodic : ∀ i j n, PhysicalMeanDomain.PeriodicOn U.carrier (u.covariance i j n)
  /-- Each covariance entry is supported in the prescribed radial gauge annulus. -/
  covariance_support : ∀ i j, GaugeSupported g.radial.inner g.radial.outer
    (qLength coord) U.carrier (u.covariance i j)
  /-- The virtual angular residual has mean bounds of order one. -/
  theta : MeanClass st 1 c.virtualTheta
  /-- The virtual axial residual has mean bounds of order one. -/
  axial : MeanClass st 1 c.virtualAxial
  /-- The virtual angular residual is smooth on the slow physical domain. -/
  theta_smooth : SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) c.virtualTheta
  /-- The virtual axial residual is smooth on the slow physical domain. -/
  axial_smooth : SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) c.virtualAxial
  /-- The virtual angular residual is periodic at every stage. -/
  theta_periodic : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualTheta n)
  /-- The virtual axial residual is periodic at every stage. -/
  axial_periodic : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualAxial n)
  /-- The virtual angular residual is supported in the prescribed gauge annulus. -/
  theta_support :
      GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
      c.virtualTheta
  /-- The virtual axial residual is supported in the prescribed gauge annulus. -/
  axial_support :
      GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
      c.virtualAxial

/-- All fields are properties of the first temporal stage. -/
structure TemporalStateBounds (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (c : Context Point) (u : State Point) : Prop where
  /-- The temporal mean increment has bounds of order `1 - κ`. -/
  increment : IncrementBounds st (1 - ChartScales.kappa)
    (temporalIncrementState g h index axial c (reconstructState g c u))
  /-- The temporal mean increment is smooth on the slow physical domain. -/
  increment_smooth : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier)
    (temporalIncrementState g h index axial c (reconstructState g c u))
  /-- The temporal mean increment is supported in the prescribed gauge annulus. -/
  increment_support : GaugeSupportedTriple g.radial.inner g.radial.outer
    (qLength coord) U.carrier (temporalIncrementState g h index axial c (reconstructState g c u))
  /-- The temporally corrected state satisfies the cumulative correction bounds. -/
  cumulative :
      CorrectionState.CumulativeBounds st
      (temporalStageState g h index axial c (reconstructState g c u))
  /-- The temporal angular residual has mean bounds of order `3/2 - 2κ`. -/
  theta :
      MeanClass st (3 / 2 - 2 * ChartScales.kappa)
      ((temporalStageState g h index axial c (reconstructState g c u)).thetaResidual c)
  /-- After subtracting the temporal alias, the axial residual has order `3/2 - 2κ`. -/
  axial : MeanClass st (3 / 2 - 2 * ChartScales.kappa) (fun n x ↦
    (temporalStageState g h index axial c (reconstructState g c u)).axialResidual c n x -
      temporalAliasState g h index c (reconstructState g c u) n (x, 0) 2)

namespace PrimaryMeanData

variable {U g ha hcL hcR ε L hε hεone hL} {c : Context Point} {u : State Point}
    (d : PrimaryMeanData U g ha hcL hcR ε L hε hεone hL c u)

include d

/-- The temporal stage bounds of the initialization. -/
theorem temporal_bounds {h : ℝ} (hh : 0 ≤ h) (hscale : ∀ n, ChartScales.S n ≤ L n)
    (index : ℕ → ℕ) (D : ℕ) (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D)
    (axial : Plane × Plane)
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfast : ∀ n, c.operators.fastCoefficient n =
        ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (hθmatch : MeanClass st (3 / 2 - ChartScales.kappa)
      (StateMomentBalances.meanBar (u.covariance 0 1) - StateMomentBalances.meanBar c.virtualTheta))
    (hzmatch : MeanClass st (3 / 2 - ChartScales.kappa)
      (StateMomentBalances.meanBar (u.covariance 0 2) - StateMomentBalances.meanBar c.virtualAxial))
          :
    TemporalStateBounds U g ha hcL hcR ε L hε hεone hL h index axial c u := by
  let p := reconstructState g c u
  have hpm : p.mean = ⟨0, 0, 0⟩ := d.mean_zero
  obtain ⟨_, hp, _, _, hcum⟩ := zeroMean_reconstructed_bounds U g ha d.exponent_pos
    hcL hcR ε L hε hεone hL d.gauge_length c u d.operators d.localOperators d.mean_zero
    d.covariance d.covariance_smooth d.covariance_support d.theta d.axial
  obtain ⟨hθc, hzc⟩ := zeroMean_raw_smooth U g ha d.exponent_pos d.gauge_length c u
    d.localOperators d.mean_zero d.covariance_smooth d.covariance_support
    d.theta_smooth d.axial_smooth d.theta_support d.axial_support
  obtain ⟨hθp, hzp⟩ := zeroMean_raw_periodic U g d.gauge_length c u d.localOperators d.profile
    d.mean_zero d.covariance_periodic d.theta_periodic d.axial_periodic
  obtain ⟨hθs, hzs⟩ := zeroMean_raw_supported U g ha d.exponent_pos d.gauge_length c u
    d.localOperators d.mean_zero d.covariance_smooth d.covariance_support d.theta_support
        d.axial_support
  have hi := zeroMean_temporal_increment_bounds U g ha d.exponent_pos hcL hcR ε L hε hεone hL
    d.gauge_length hh hscale index D hgap axial c u d.operators d.localOperators d.profile
        d.mean_zero
    d.covariance d.covariance_smooth d.covariance_periodic d.covariance_support d.theta d.axial
    d.theta_smooth d.axial_smooth d.theta_periodic d.axial_periodic d.theta_support d.axial_support
  have hic := CorrectionStep.gaugeTemporalIncrement_smooth U g ha d.exponent_pos d.gauge_length
    h index axial c p hθc hzc hθp hzp hzs
  have his :
      GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      (temporalIncrementState g h index axial c p) := by
    have hs :=
        temporalIncrementState_supportedGauge U g ha d.exponent_pos d.gauge_length c p h index axial
    exact ⟨fun n ↦ (hs n (hzc n) (hzp n) (hzs n) (hθs n)).1,
      fun n ↦ (hs n (hzc n) (hzp n) (hzs n) (hθs n)).2.1,
      fun n ↦ (hs n (hzc n) (hzp n) (hzs n) (hθs n)).2.2⟩
  have hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) p.mean := by
    rw [hpm]
    exact ⟨fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const⟩
  have hms :
      GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      p.mean := by
    rw [hpm]
    exact ⟨GaugeSupported.zero, GaugeSupported.zero, GaugeSupported.zero⟩
  have hpc := (zeroMean_pressure_regular U g ha d.exponent_pos d.gauge_length c u
    d.localOperators d.mean_zero d.covariance_smooth d.covariance_support).1
  have hpp := zeroMean_pressure_periodic U g d.gauge_length c u d.localOperators d.profile
    d.mean_zero d.covariance_periodic
  have hdp := CorrectionStep.reconstructedMeanStage_pressure_change_mem U g ha d.exponent_pos
    hcL hcR ε L hε hεone hL d.gauge_length c p
    (p.addIncrement (temporalIncrementState g h index axial c p) 0 0 0
      ⟨0, 0, temporalAliasState g h index c p⟩)
    (temporalIncrementState g h index axial c p) rfl
    (by simp only [CorrectionState.State.addIncrement, add_zero]; rfl) rfl
    (by norm_num [ChartScales.kappa] : (9 / 10 : ℝ) ≤ 1 - ChartScales.kappa)
    (by norm_num [ChartScales.kappa]) d.operators d.base hcum hi d.localOperators d.base_smooth
    hmc hic hms his d.covariance_smooth d.covariance_support
  obtain ⟨hbθ, hbz⟩ := zeroMean_bar_bounds U ha hcL hcR ε L hε hεone hL c p d.operators
    d.localOperators.radius_eq d.profile hpm d.covariance d.covariance_smooth d.covariance_periodic
    hp hpc hpp d.theta_smooth d.theta_periodic d.axial_smooth d.axial_periodic hθmatch hzmatch
  have hres := CorrectionStep.gaugeTemporalStage_mean_gain U.isOpen
    (fun x
        hx ↦ ((movingStrip_domain U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL
          x).mp hx).1)
    g h index axial c p hv hfast d.operators d.base hcum hi hdp
    (fun i j ↦ (d.covariance i j).smooth) hbθ hbz hθc hzc hθp hzp
    (by norm_num [ChartScales.kappa]) (by norm_num [ChartScales.kappa])
  exact ⟨hi, hic, his,
    hcum.of_increment rfl hi hdp
      (by norm_num [ChartScales.kappa]) (by norm_num [ChartScales.kappa]),
    hres.1, hres.2⟩

end PrimaryMeanData

end PrimaryMeanData


end MovingInitialization

namespace MovingInitialization

open Set Filter CorrectionState WeightedClasses MeanIncrementBounds VariableGaugeMean
    LocalSignedRequest
open scoped ContDiff Topology

section RankComposition

variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

local notation "st" =>
    movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL
local notation "slowSt" => PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL

/-- The estimates refer to the rank inverse and recomputed pressure.
The defect estimate is obtained after the five-row cancellation. -/
structure InitialRankBounds (r : RankData Plane) (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (c : Context Point) (u : State Point) : Prop where
  /-- The rank-corrected state satisfies the cumulative correction bounds. -/
  cumulative : CorrectionState.CumulativeBounds st
    (rankStageState g r axial c (temporalStageState g h index axial c (reconstructState g c u)))
  /-- The rank-corrected angular residual has mean bounds of order `3/2 - 2κ`. -/
  theta : MeanClass st (3 / 2 - 2 * ChartScales.kappa)
    ((rankStageState g r axial c
        (temporalStageState g h index axial c (reconstructState g c u))).thetaResidual c)
  /-- After subtracting the temporal alias, the axial residual has order `3/2 - 2κ`. -/
  axial_residual : MeanClass st (3 / 2 - 2 * ChartScales.kappa) (fun n x ↦
    (rankStageState g r axial c
        (temporalStageState g h index axial c (reconstructState g c u))).axialResidual c n x -
      temporalAliasState g h index c (reconstructState g c u) n (x, 0) 2)
  /-- The rank-corrected state satisfies the slow defect bounds with exponent one fifth. -/
  defects : DefectBounds slowSt (1 / 5) c
    (rankStageState g r axial c (temporalStageState g h index axial c (reconstructState g c u)))

namespace PrimaryMeanData

variable {U g ha hcL hcR ε L hε hεone hL} {c : Context Point} {u : State Point}
    (d : PrimaryMeanData U g ha hcL hcR ε L hε hεone hL c u)
    {h : ℝ} {index : ℕ → ℕ} {axial : Plane × Plane}
    (t : TemporalStateBounds U g ha hcL hcR ε L hε hεone hL h index axial c u)

include d t

/-- The debt after the temporal stage lies in the unweighted class of exponent `1 - κ`. -/
theorem temporal_debt_bounds :
    UnweightedClass slowSt (1 - ChartScales.kappa)
      (debt c (temporalStageState g h index axial c (reconstructState g c u))) := by
  let p := reconstructState g c u
  let v := temporalStageState g h index axial c p
  have hmean : v.mean = temporalIncrementState g h index axial c p := by
    change updated u.mean _ = _
    rw [d.mean_zero]
    simp only [updated, zero_add]
  have hcov : v.covariance = u.covariance :=
      CorrectionStep.gaugeTemporalStage_covariance g h index axial c p
  obtain ⟨hgr, _, _, _, hcum⟩ := zeroMean_reconstructed_bounds U g ha d.exponent_pos
    hcL hcR ε L hε hεone hL d.gauge_length c u d.operators d.localOperators d.mean_zero
    d.covariance d.covariance_smooth d.covariance_support d.theta d.axial
  have hgv := temporal_gr_mem g h index axial c p d.operators d.base hcum.velocity t.increment
    (by norm_num [ChartScales.kappa]) (by norm_num [ChartScales.kappa])
    (fun i j ↦ (d.covariance i j).smooth) hgr
  apply RankStateBounds.debtClass_of_components
  exact state_debt_mem U ha g.radial.inner_lt_outer hcL hcR ε L hε hεone hL c v
    (by norm_num [ChartScales.kappa]) d.operators d.base
    (by simpa only [hmean] using t.increment) hgv d.localOperators d.base_smooth
    (by simpa only [hmean] using t.increment_smooth)
    (by simpa only [hmean] using t.increment_support)
    (fun i j ↦ by
      rw [hcov]; exact (d.covariance i j).mono_exponent (by norm_num [ChartScales.kappa]))
    (by simpa only [hcov] using d.covariance_smooth)
    (by simpa only [hcov] using d.covariance_support)

/-- The rank stage bounds of the initialization. -/
theorem rank_bounds (r : RankData Plane) {A B : ℝ}
    (hg : LocalRankDefect.RankGeometry g r U.carrier c
      (temporalStageState g h index axial c (reconstructState g c u)))
    (hparam : RankStateBounds.NormalizedParameters coord A B r U.carrier) (hB : B ≠ 0)
    (hleft : g.radial.inner < r.inner) (hright : r.outer < g.radial.outer)
    (hfast : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hV : LocalRankDefect.IsSlowOn U.carrier c.base.angular)
    (hG : LocalRankDefect.IsSlowOn U.carrier c.base.axial) :
    InitialRankBounds U g ha hcL hcR ε L hε hεone hL r h index axial c u := by
  let p := reconstructState g c u
  let v := temporalStageState g h index axial c p
  have hmean : v.mean = temporalIncrementState g h index axial c p := by
    change updated u.mean _ = _
    rw [d.mean_zero]
    simp only [updated, zero_add]
  have hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) v.mean := by
    simpa only [hmean] using t.increment_smooth
  have hms :
      GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      v.mean := by
    simpa only [hmean] using t.increment_support
  have hcov : v.covariance = u.covariance :=
      CorrectionStep.gaugeTemporalStage_covariance g h index axial c p
  have hWc : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (v.covariance i j) := by
    simpa only [hcov] using d.covariance_smooth
  have hWs :
      ∀ i j,
      GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
      (v.covariance i j) := by
    simpa only [hcov] using d.covariance_support
  obtain ⟨hi, _, hc, _, _, hθ, hz⟩ :=
      CorrectionStep.gaugeRankStage_constructed U g r ha d.exponent_pos
    hcL hcR ε L hε hεone hL d.gauge_length axial c v hg hparam hB hleft hright
    (by norm_num [ChartScales.kappa] : (9 / 10 : ℝ) ≤ 1 - ChartScales.kappa)
    (by norm_num [ChartScales.kappa]) (by norm_num [ChartScales.kappa]) hfast rfl
    d.operators d.base t.cumulative d.localOperators d.base_smooth hmc hms hWc hWs
    (d.temporal_debt_bounds t) (fun n x ↦ temporalAliasState g h index c p n (x, 0) 2)
    t.theta t.axial
  have hdef := MovingMomentBounds.rankStage_defectBounds U g r ha hcL hcR ε L hε hεone hL
    d.gauge_length axial c v hg d.localOperators d.base_smooth hmc
    ⟨hms.radial, hms.angular, hms.axial⟩ hWc hWs hV hG d.operators d.base t.cumulative.velocity hi
    (by norm_num [ChartScales.kappa])
    (by
        norm_num [ChartScales.kappa] : (1 : ℝ) + 1 / 5 ≤
        (1 - ChartScales.kappa) + 9 / 10 - 2 * ChartScales.kappa)
  exact ⟨hc, hθ, hz, hdef⟩

omit t in
/-- The temporal stage keeps the masses zero. -/
private theorem temporal_zeroMasses :
    GaugeMassPreservation.ZeroMassesOn U.carrier
      (temporalStageState g h index axial c (reconstructState g c u)) := by
  let p := reconstructState g c u
  have hpm : p.mean = ⟨0, 0, 0⟩ := d.mean_zero
  obtain ⟨hθc, hzc⟩ := zeroMean_raw_smooth U g ha d.exponent_pos d.gauge_length c u
    d.localOperators d.mean_zero d.covariance_smooth d.covariance_support
    d.theta_smooth d.axial_smooth d.theta_support d.axial_support
  obtain ⟨hθp, hzp⟩ := zeroMean_raw_periodic U g d.gauge_length c u d.localOperators d.profile
    d.mean_zero d.covariance_periodic d.theta_periodic d.axial_periodic
  obtain ⟨_, hzs⟩ := zeroMean_raw_supported U g ha d.exponent_pos d.gauge_length c u
    d.localOperators d.mean_zero d.covariance_smooth d.covariance_support d.theta_support
        d.axial_support
  have hcont : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) p.mean := by
    rw [hpm]
    exact ⟨fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const⟩
  apply GaugeMassPreservation.temporalStage_zeroMassesOn U g ha d.exponent_pos d.gauge_length
    h index axial c p (fun n ↦ (hcont.angular n).continuousOn)
        (fun n ↦ (hcont.axial n).continuousOn)
    hθc hzc hθp hzp hzs
  intro n x _
  change radialMoment 2 p.mean.angular n x = 0 ∧ radialMoment 1 p.mean.axial n x = 0
  rw [hpm]
  simp [radialMoment, PressureStream.pressureMass, PressureStream.torusAverage,
      PressureStream.torusInner]

/-- The rank stage after the temporal stage keeps the masses zero. -/
theorem rank_zeroMasses (r : RankData Plane)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c
      (temporalStageState g h index axial c (reconstructState g c u))) :
    GaugeMassPreservation.ZeroMassesOn U.carrier
      (rankStageState g r axial c
          (temporalStageState g h index axial c (reconstructState g c u))) := by
  let p := reconstructState g c u
  let v := temporalStageState g h index axial c p
  have hmean : v.mean = temporalIncrementState g h index axial c p := by
    change updated u.mean _ = _
    rw [d.mean_zero]
    simp only [updated, zero_add]
  obtain ⟨a₀, b₀, R₀, ha₀, hab₀, _, _, hleft, hright, _⟩ :=
    qLength_reference_bounds U ha g.radial.inner_lt_outer
  have hl (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : a₀ ≤ r.length n x * r.inner := by
    have hh := hg.gauge_left n x hx
    rw [d.gauge_length n] at hh
    exact (hleft x hx).trans hh
  have hr (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : r.length n x * r.outer ≤ b₀ := by
    have hh := hg.gauge_right n x hx
    rw [d.gauge_length n] at hh
    exact hh.trans (hright x hx)
  have hml : LocalRankDefect.LocalTriple a₀ b₀ U.carrier v.mean := by
    rw [hmean]
    exact ⟨⟨t.increment_smooth.radial, t.increment_support.radial.supportedOn hleft hright⟩,
      ⟨t.increment_smooth.angular, t.increment_support.angular.supportedOn hleft hright⟩,
      ⟨t.increment_smooth.axial, t.increment_support.axial.supportedOn hleft hright⟩⟩
  intro n x hx
  have he := hg.preserve_masses ha₀ hab₀ U.isOpen hl hr axial hml n hx
  have hz := d.temporal_zeroMasses (h := h) (index := index) (axial := axial) n x hx
  exact ⟨he.1.trans hz.1, he.2.trans hz.2⟩

end PrimaryMeanData

end RankComposition

section InitialMeanConclusion

variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (r : RankData Plane) (ha : 0 < g.radial.inner) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    {ι : Type} (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (Point × ℝ))
    (baseError : Oscillation Point) (c : Context Point)
    (d : PrimaryMeanData U g ha hcL hcR ε L hε hεone hL c (bandSeed labels pieces baseError))

local notation "st" =>
    movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL
local notation "slowSt" => PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL

end InitialMeanConclusion

end MovingInitialization

end NavierStokes.CorrectionInitialization
