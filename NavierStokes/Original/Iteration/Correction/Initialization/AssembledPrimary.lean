/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization.Primary

/-!
# Local averages and the assembled primary field

Bounds on the local auxiliary averages of the moving mean fields, and the assembled
primary field of Proposition 9.5: the sum of the primary blocks over all labels,
with uniform bounds, support and covariance bounds coming from the individual blocks.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.3: the primary field assembled over the labels in (7.35), used in Proposition 9.5.
-/

noncomputable section

namespace NavierStokes.CorrectionInitialization

open Set Filter MeasureTheory CorrectionState MovingMomentBounds
open scoped BigOperators ContDiff Topology InnerProductSpace

namespace MovingInitialization

open WeightedClasses MeanIncrementBounds VariableGaugeMean LocalSignedRequest

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The radial source retains the moving support of the
covariance, including every differentiated term. -/
theorem zeroMean_gr_supportedGauge {a b : ℝ} {V : Set S} (hV : IsOpen V)
    {ell : S → ℝ} (hell : ContinuousOn ell V)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j n, SupportedGauge a b ell V (u.covariance i j n)) :
    ∀ n, SupportedGauge a b ell V (u.gr c n) := by
  intro n x hx hn
  by_contra hr
  have hz (i j : Fin 3) : u.covariance i j n x = 0 := by
    by_contra hn
    exact hr (hW i j n x hx hn)
  have hD (i j : Fin 3) (v : PressureStream.Lift S) :
      fderiv ℝ (u.covariance i j n) x v = 0 := by
    have hs := iteratedFDeriv_supportedGauge_fiber hV hell (hW i j n) hx 1
    have he : iteratedFDeriv ℝ 1 (u.covariance i j n) x = 0 := by
      by_contra hn'
      exact hr (hs hn')
    simpa only [iteratedFDeriv_one_apply, _root_.zero_apply] using
      congrArg (fun A : (PressureStream.Lift S) [×1]→L[ℝ] ℝ ↦
        A (fun _ : Fin 1 ↦ v)) he
  apply hn
  rw [zeroMean_gr c u hm]
  simp [Operators.radialDiv, Operators.dr, graphDerivative, Operators.dz, hz, hD]

/-- Smoothness on the full valid slow domain follows from a containing
annulus and the covariance support; no smooth extension of a
positive-time totalization is used. -/
theorem zeroMean_gr_smooth {coord a b : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b)
    (c : Context Point) (u : State Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j n, ContDiffOn ℝ ∞ (u.covariance i j n)
      (PhysicalMeanDomain.slowDomain U.carrier))
    (hWs : ∀ i j n, SupportedGauge a b (qLength coord) U.carrier (u.covariance i j n)) :
    ∀ n, ContDiffOn ℝ ∞ (u.gr c n) (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨a₀, b₀, L, ha₀, _, _, _, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hs (i j : Fin 3) : LocalRankDefect.LocalShell a₀ b₀ U.carrier (u.covariance i j) :=
    ⟨hW i j, fun n ↦ (hWs i j n).supportedOn hleft hright⟩
  have hgr : LocalRankDefect.LocalShell a₀ b₀ U.carrier (u.gr c) := by
    rw [zeroMean_gr c u hm]
    exact ((((hs 0 0).radialDiv ha₀ U.isOpen hop 1).add
      ((hs 2 0).dz U.isOpen c.operators)).sub ((hs 1 1).inv_mul ha₀ U.isOpen hop)).neg
  exact hgr.smooth

/-- Moving-gauge initial pressure and raw tangential residuals,
derived from the covariance and virtual stresses. -/
theorem zeroMean_reconstructed_bounds {coord cL cR : ℝ} (U : SlowRegion coord)
    (g : GaugeData Plane) (ha : 0 < g.radial.inner)
    (hd : 0 < g.radial.exponent) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)
    (c : Context Point) (u : State Point)
    (ho : OperatorBounds
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      c.operators ChartScales.kappa)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j, MeanClass
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      1 (u.covariance i j))
    (hWc : ∀ i j n, ContDiffOn ℝ ∞ (u.covariance i j n)
      (PhysicalMeanDomain.slowDomain U.carrier))
    (hWs : ∀ i j n, SupportedGauge g.radial.inner g.radial.outer (qLength coord)
      U.carrier (u.covariance i j n))
    (hθ : MeanClass
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      1 c.virtualTheta)
    (hz : MeanClass
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      1 c.virtualAxial) :
    let st := movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL
    MeanClass st (1 - ChartScales.kappa) (u.gr c) ∧
      MeanClass st (1 - ChartScales.kappa) (reconstructState g c u).pressure ∧
      MeanClass st (1 - ChartScales.kappa) ((reconstructState g c u).thetaResidual c) ∧
      MeanClass st (1 - ChartScales.kappa) ((reconstructState g c u).axialResidual c) ∧
      CorrectionState.CumulativeBounds st (reconstructState g c u) := by
  dsimp only
  have hgr := zeroMean_gr_mem c u ho hm hW
  have hgc := zeroMean_gr_smooth U ha g.radial.inner_lt_outer c u hop hm hWc hWs
  have hgauge := zeroMean_gr_supportedGauge U.isOpen
    (U.qLength_contDiffOn.continuousOn) c u hm hWs
  have hp : MeanClass
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      (1 - ChartScales.kappa) (reconstructState g c u).pressure := by
    simpa only [reconstructState, hell] using
      meanClass_meanPressure U ha hcL hcR ε L hε hεone hL g.radial.inner_lt_outer hd hgc hgauge hgr
        g.radial.frequency (fun _ ↦ g.radial.radialDirection)
  have hm' : (reconstructState g c u).mean = ⟨0, 0, 0⟩ := hm
  refine ⟨hgr, hp, zeroMean_theta_mem c (reconstructState g c u) ho hm' hW hθ,
    zeroMean_axial_mem c (reconstructState g c u) ho hm' hW hz hp, ?_⟩
  refine ⟨?_, hp.mono_exponent (by norm_num [ChartScales.kappa])⟩
  rw [hm']
  have hw :=
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL).zeta_nonneg
  exact ⟨MemClass.zero (fun _ ↦ hw), MemClass.zero (fun _ ↦ hw), MemClass.zero (fun _ ↦ hw)⟩

namespace LocalAverage

open PhysicalMeanDomain StateMomentBalances
open StateMomentBalances.AuxiliaryAverage

variable {V : Set S}

omit [NormedSpace ℝ S] in
/-- A function continuous on the slow domain is continuous on each fast slice. -/
private theorem continuous_slice {f : PressureStream.Lift S → ℝ}
    (hf : ContinuousOn f (slowDomain V)) {x : PressureStream.Lift S} (hx : x.2.1 ∈ V) :
    Continuous (fun Y : Plane ↦ f (x.1, (x.2.1, Y))) :=
  hf.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun _ ↦ hx)

variable [FiniteDimensional ℝ S]

/-- Parameter differentiation of the torus average on the open
slow domain. The localization equals the original source on a whole fiber
germ, so its derivatives introduce no cutoff term. -/
private theorem average_derivative_on (hV : IsOpen V) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (slowDomain V)) (hp : PeriodicOn V f)
    (v x : PressureStream.Lift S) (hx : x.2.1 ∈ V) :
    PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v) (x.1, x.2.1) =
      fderiv ℝ (MeanMomentBounds.liftedTorusAverage f) x v := by
  obtain ⟨χ, _, hχs, hχf, he⟩ := exists_fiber_localization hV hx hf
  have hmean := average_derivative hχf (localize_periodic hχs hp) v x
  have hleft : PressureStream.torusAverage (fun y ↦ fderiv ℝ (localize χ f) y v) (x.1, x.2.1) =
      PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v) (x.1, x.2.1) := by
    apply PressureStream.torusAverage_congr_slice
    intro Y
    rw [(he.eventuallyEq x.1 Y).fderiv_eq]
  have hright : fderiv ℝ (MeanMomentBounds.liftedTorusAverage (localize χ f)) x =
      fderiv ℝ (MeanMomentBounds.liftedTorusAverage f) x :=
    ((liftedTorusAverage_fiberLocal.germ he).eventuallyEq x.1 x.2.2).fderiv_eq
  rw [hleft, hright] at hmean
  exact hmean

/-- The auxiliary average commutes with a directional derivative plus a slow multiple,
for smooth periodic functions. -/
private theorem average_linear_on (hV : IsOpen V) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (slowDomain V)) (hp : PeriodicOn V f)
    (v w : PressureStream.Lift S) (a b : ℝ × S → ℝ)
    (x : PressureStream.Lift S) (hx : x.2.1 ∈ V) :
    PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v +
      a (y.1, y.2.1) * fderiv ℝ f y w + b (y.1, y.2.1) * f y) (x.1, x.2.1) =
      fderiv ℝ (MeanMomentBounds.liftedTorusAverage f) x v +
        a (x.1, x.2.1) * fderiv ℝ (MeanMomentBounds.liftedTorusAverage f) x w +
        b (x.1, x.2.1) * MeanMomentBounds.liftedTorusAverage f x := by
  obtain ⟨χ, _, hχs, hχf, he⟩ := exists_fiber_localization hV hx hf
  have hmean := average_linear hχf (localize_periodic hχs hp) v w a b x
  have hleft : PressureStream.torusAverage (fun y ↦ fderiv ℝ (localize χ f) y v +
      a (y.1, y.2.1) * fderiv ℝ (localize χ f) y w + b (y.1, y.2.1) * localize χ f y)
      (x.1, x.2.1) = PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v +
      a (y.1, y.2.1) * fderiv ℝ f y w + b (y.1, y.2.1) * f y) (x.1, x.2.1) := by
    apply PressureStream.torusAverage_congr_slice
    intro Y
    rw [(he.eventuallyEq x.1 Y).fderiv_eq, (he.eventuallyEq x.1 Y).self_of_nhds]
  have hbar := (liftedTorusAverage_fiberLocal.germ he).eventuallyEq x.1 x.2.2
  rw [hleft, hbar.fderiv_eq, hbar.self_of_nhds] at hmean
  exact hmean

/-- The auxiliary average commutes with the axial derivative on smooth periodic fields. -/
private theorem meanBar_dz_on (hV : IsOpen V) (o : Operators (PressureStream.Lift S))
    (f : ScalarField (PressureStream.Lift S))
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain V)) (hp : ∀ n, PeriodicOn V (f n)) :
    Agree (slowDomain V) (meanBar (o.dz f)) (o.dz (meanBar f)) := by
  intro n x hx
  change PressureStream.torusAverage (fun y ↦ o.epsilon n * fderiv ℝ (f n) y o.eZ)
    (x.1, x.2.1) = _
  rw [AuxiliaryAverage.average_const_mul, average_derivative_on hV (hf n) (hp n) o.eZ x hx]
  rfl

/-- The auxiliary average commutes with the radial divergence when the radial profile
does not depend on the fast variable. -/
private theorem meanBar_radialDiv_on (hV : IsOpen V) (o : Operators (PressureStream.Lift S))
    (hradius : o.radius = Prod.fst)
    (hprofile : ∀ R s, s ∈ V → ∀ Y, o.radialProfile (R, (s, Y)) = o.radialProfile (R, (s, 0)))
    (f : ScalarField (PressureStream.Lift S))
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain V)) (hp : ∀ n, PeriodicOn V (f n))
    (c : ℝ) : Agree (slowDomain V) (meanBar (o.radialDiv c f)) (o.radialDiv c (meanBar f)) := by
  intro n x hx
  have he : PressureStream.torusAverage (o.radialDiv c f n) (x.1, x.2.1) =
      PressureStream.torusAverage (fun y ↦ fderiv ℝ (f n) y o.eR +
        (o.radialFrequency n * o.radialProfile (y.1, (y.2.1, 0))) * fderiv ℝ (f n) y o.vR +
        (c * y.1⁻¹) * f n y) (x.1, x.2.1) := by
    apply PressureStream.torusAverage_congr_slice
    intro Y
    simp only [Operators.radialDiv, Operators.dr, graphDerivative, Operators.invRadius,
      hradius, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hprofile x.1 x.2.1 hx Y]
    ring
  change PressureStream.torusAverage (o.radialDiv c f n) (x.1, x.2.1) = _
  rw [he, average_linear_on hV (hf n) (hp n) o.eR o.vR
    (fun z ↦ o.radialFrequency n * o.radialProfile (z.1, (z.2, 0))) (fun z ↦ c * z.1⁻¹) x hx]
  simp only [Operators.radialDiv, Operators.dr, graphDerivative, Operators.invRadius,
    hradius, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [hprofile x.1 x.2.1 hx x.2.2]
  simp only [meanBar]
  ring

omit [FiniteDimensional ℝ S] in
/-- The radial divergence of a smooth field is continuous on each fast slice. -/
private theorem continuous_radialDiv_slice (hV : IsOpen V) (o : Operators (PressureStream.Lift S))
    (hradius : o.radius = Prod.fst)
    (hprofile : ∀ R s, s ∈ V → ∀ Y, o.radialProfile (R, (s, Y)) = o.radialProfile (R, (s, 0)))
    (f : ScalarField (PressureStream.Lift S))
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain V)) (c : ℝ)
    (n : ℕ) (x : PressureStream.Lift S) (hx : x.2.1 ∈ V) :
    Continuous (fun Y : Plane ↦ o.radialDiv c f n (x.1, (x.2.1, Y))) := by
  have hd (v : PressureStream.Lift S) :=
    continuous_slice ((MeanIncrementBounds.SmoothOn.directional hf
      (slowDomain_open hV) v) n).continuousOn (x := x) hx
  have hh : Continuous (fun Y : Plane ↦
    fderiv ℝ (f n) (x.1, (x.2.1, Y)) o.eR +
      (o.radialFrequency n * o.radialProfile (x.1, (x.2.1, 0))) *
        fderiv ℝ (f n) (x.1, (x.2.1, Y)) o.vR +
      (c * x.1⁻¹) * f n (x.1, (x.2.1, Y))) :=
    ((hd o.eR).add (continuous_const.mul (hd o.vR))).add
      (continuous_const.mul (continuous_slice (hf n).continuousOn (x := x) hx))
  apply hh.congr
  intro Y
  simp only [Operators.radialDiv, Operators.dr, graphDerivative, Operators.invRadius,
    hradius, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [hprofile x.1 x.2.1 hx Y]
  ring

/-- The auxiliary average of the flux balance is the flux balance of the averages. -/
private theorem meanBar_fluxBalance_on (hV : IsOpen V) (o : Operators (PressureStream.Lift S))
    (hradius : o.radius = Prod.fst)
    (hprofile : ∀ R s, s ∈ V → ∀ Y, o.radialProfile (R, (s, Y)) = o.radialProfile (R, (s, 0)))
    (R A T : ScalarField (PressureStream.Lift S)) (c : ℝ)
    (hR : ∀ n, ContDiffOn ℝ ∞ (R n) (slowDomain V))
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (slowDomain V))
    (hT : ∀ n, ContDiffOn ℝ ∞ (T n) (slowDomain V))
    (hpR : ∀ n, PeriodicOn V (R n)) (hpA : ∀ n, PeriodicOn V (A n))
    (hpT : ∀ n, PeriodicOn V (T n)) :
    Agree (slowDomain V) (meanBar (o.radialDiv c R + o.dz A - o.radialDiv c T))
      (o.radialDiv c (meanBar R - meanBar T) + o.dz (meanBar A)) := by
  intro n x hx
  have hRc := continuous_radialDiv_slice hV o hradius hprofile R hR c n x hx
  have hTc := continuous_radialDiv_slice hV o hradius hprofile T hT c n x hx
  have hAc : Continuous (fun Y : Plane ↦ o.dz A n (x.1, (x.2.1, Y))) := by
    exact continuous_const.mul (continuous_slice ((MeanIncrementBounds.SmoothOn.directional hA
      (slowDomain_open hV) o.eZ) n).continuousOn hx)
  have hbars := FourierAlias.torusMean_sub (hRc.fun_add hAc) hTc
  rw [FourierAlias.torusMean_add hRc hAc] at hbars
  change meanBar (o.radialDiv c R + o.dz A - o.radialDiv c T) n x =
    meanBar (o.radialDiv c R) n x + meanBar (o.dz A) n x - meanBar (o.radialDiv c T) n x at hbars
  rw [meanBar_radialDiv_on hV o hradius hprofile R hR hpR c n hx,
    meanBar_dz_on hV o A hA hpA n hx,
    meanBar_radialDiv_on hV o hradius hprofile T hT hpT c n hx] at hbars
  rw [hbars]
  have hDR := ((liftedTorusAverage_contDiffOn hV (hR n)).contDiffAt
    ((slowDomain_open hV).mem_nhds hx)).differentiableAt (by simp)
  have hDT := ((liftedTorusAverage_contDiffOn hV (hT n)).contDiffAt
    ((slowDomain_open hV).mem_nhds hx)).differentiableAt (by simp)
  have hd := fderiv_fun_sub hDR hDT
  change fderiv ℝ (meanBar R n - meanBar T n) x = _ at hd
  simp only [Operators.radialDiv, Operators.dr, graphDerivative,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hd,
    _root_.sub_apply]
  simp only [meanBar]
  ring

end LocalAverage

section MovingBarBounds

open StateMomentBalances

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

/-- The averaged flux balance lies in the mean class of exponent `3/2 - 2κ`. -/
private theorem fluxBalance_mem (o : Operators Point)
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      o ChartScales.kappa)
    (hradius : o.radius = Prod.fst)
    (hprofile : ∀ R s, s ∈ U.carrier → ∀ Y,
      o.radialProfile (R, (s, Y)) = o.radialProfile (R, (s, 0)))
    (R A T : ScalarField Point) (c : ℝ)
    (hR : ∀ n, ContDiffOn ℝ ∞ (R n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hT : ∀ n, ContDiffOn ℝ ∞ (T n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpR : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (R n))
    (hpA : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (A n))
    (hpT : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (T n))
    (hflux : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (3 / 2 - ChartScales.kappa) (meanBar R - meanBar T))
    (haxial : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (1 - ChartScales.kappa) A) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (3 / 2 - 2 * ChartScales.kappa)
      (meanBar (o.radialDiv c R + o.dz A - o.radialDiv c T)) := by
  have hrad := (ho.radialDiv hflux c).mono_exponent
    (show (3 / 2 - 2 * ChartScales.kappa : ℝ) ≤ 3 / 2 - ChartScales.kappa - ChartScales.kappa by
      linarith)
  have hax := (ho.dz (meanClass_liftedTorusAverage U a b cL cR ha hcL hcR ε L hε hεone hL
    hA haxial)).mono_exponent
      (show (3 / 2 - 2 * ChartScales.kappa : ℝ) ≤ 1 - ChartScales.kappa + 1 by
        norm_num [ChartScales.kappa])
  apply class_congr (hrad.add hax)
  intro n x hx
  exact LocalAverage.meanBar_fluxBalance_on U.isOpen o hradius hprofile R A T c
    hR hA hT hpR hpA hpT n
    (((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).mp hx).1)

/-- The zero-mean state has both improved bar residuals, once the
two leading covariance identities have been applied. -/
theorem zeroMean_bar_bounds (c : Context Point) (u : State Point)
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      c.operators ChartScales.kappa)
    (hradius : c.operators.radius = Prod.fst)
    (hprofile : ∀ R s, s ∈ U.carrier → ∀ Y,
      c.operators.radialProfile (R, (s, Y)) = c.operators.radialProfile (R, (s, 0)))
    (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j, MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      1 (u.covariance i j))
    (hWc : ∀ i j n, ContDiffOn ℝ ∞ (u.covariance i j n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hWp : ∀ i j n, PhysicalMeanDomain.PeriodicOn U.carrier (u.covariance i j n))
    (hp : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (1 - ChartScales.kappa) u.pressure)
    (hpc : ∀ n, ContDiffOn ℝ ∞ (u.pressure n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.pressure n))
    (hθc : ∀ n, ContDiffOn ℝ ∞ (c.virtualTheta n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hθp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualTheta n))
    (hzc : ∀ n, ContDiffOn ℝ ∞ (c.virtualAxial n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hzp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (c.virtualAxial n))
    (hθmatch : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (3 / 2 - ChartScales.kappa) (meanBar (u.covariance 0 1) - meanBar c.virtualTheta))
    (hzmatch : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (3 / 2 - ChartScales.kappa) (meanBar (u.covariance 0 2) - meanBar c.virtualAxial)) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (3 / 2 - 2 * ChartScales.kappa)
      (meanBar (u.thetaResidual c)) ∧
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL)
      (3 / 2 - 2 * ChartScales.kappa)
      (meanBar (u.axialResidual c)) := by
  have hW' (i j : Fin 3) := (hW i j).mono_exponent
    (show 1 - ChartScales.kappa ≤ 1 by norm_num [ChartScales.kappa])
  constructor
  · rw [zeroMean_theta c u hm]
    exact fluxBalance_mem U ha hcL hcR ε L hε hεone hL c.operators ho hradius hprofile
      (u.covariance 0 1) (u.covariance 2 1) c.virtualTheta 2
      (hWc 0 1) (hWc 2 1) hθc (hWp 0 1) (hWp 2 1) hθp hθmatch (hW' 2 1)
  · rw [zeroMean_axial c u hm]
    apply fluxBalance_mem U ha hcL hcR ε L hε hεone hL c.operators ho hradius hprofile
      (u.covariance 0 2) (u.covariance 2 2 + u.pressure) c.virtualAxial 1
      (hWc 0 2) (fun n ↦ (hWc 2 2 n).add (hpc n)) hzc (hWp 0 2) ?_ hzp hzmatch
      ((hW' 2 2).add hp)
    intro n R s hs Y k
    exact congrArg₂ (· + ·) (hWp 2 2 n R s hs Y k) (hpp n R s hs Y k)

end MovingBarBounds

end MovingInitialization

namespace AssembledPrimary

open WeightedClasses LabelSumBounds

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ι : Type} [Countable ι] [Nonempty ι]

/-- Uniform bounds pass to the conjugate pairs of the coefficients. -/
private theorem conjugatePair_uniform {s : StripData D} {w : ι → ℕ → D → ℝ} {α : ℝ}
    {f : ι → ℕ → D → ℂ} (hf : UniformClass s w α f) (j : ℤ) :
    UniformClass s w α (fun l n x ↦ ErrorHarmonics.conjugatePair 1 (f l n) j x) := by
  exact UniformPrimaryWeights.uniform_of_pull (UniformPrimaryWeights.enumeration_surjective ι)
    (SignedWaveUpdate.conjugatePair_class
      (UniformPrimaryWeights.pull_class hf (UniformPrimaryWeights.enumeration ι)) j)

/-- Uniform bounds on the wave coefficients give uniform bounds on the velocity of each
primary block. -/
private theorem block_uniform {s : StripData D} {P : ι → ℕ → D → ℝ} {α : ℝ}
    (a : ι → LinearWaveBounds.WaveCoefficients (D × ℝ))
    (Φ : ι → ℕ → D → ℝ) (kp : ι → ℕ → ℤ)
    (ha : UniformWaveClass s P α (fun l n x ↦ (a l).amplitude n (x, 0))) :
    ∀ i j, UniformWaveClass s P α
      (fun l n x ↦ (PrimaryHarmonics.block (a l) (Φ l) (kp l)).velocity n i j x) :=
  fun i j ↦ conjugatePair_uniform (UniformPrimaryWeights.component_class ha i) j

/-- Uniform coefficient bounds for the exact, tangent, and correction blocks. -/
private theorem primary_block_uniform_bounds {s : StripData D} {P : ι → ℕ → D → ℝ}
    (pieces : ι → PrimaryPiece (D × ℝ)) (Φ : ι → ℕ → D → ℝ) (kp : ι → ℕ → ℤ)
    (ht : UniformWaveClass s P (1 / 2)
      (fun l n x ↦ ((pieces l).coefficients.withCutoff (pieces l).cutoff).amplitude n (x, 0)))
    (hc : UniformWaveClass s P (1 - ChartScales.kappa) (fun l n x ↦
      ((pieces l).coefficients.withCutoff (pieces l).cutoff).curlCorrection
        (pieces l).strip (pieces l).directions n (x, 0))) :
    (∀ i j, UniformWaveClass s P (1 / 2)
      (fun l n x ↦ ((pieces l).harmonicBlock (Φ l) (kp l)).velocity n i j x)) ∧
    (∀ i j, UniformWaveClass s P (1 / 2)
      (fun l n x ↦ ((pieces l).tangentBlock (Φ l) (kp l)).velocity n i j x)) ∧
    (∀ i j, UniformWaveClass s P (1 - ChartScales.kappa)
      (fun l n x ↦ ((pieces l).differenceBlock (Φ l) (kp l)).velocity n i j x)) := by
  have het :
      UniformWaveClass s P (1 / 2) (fun l n x ↦ (pieces l).exactCoefficients.amplitude n (x, 0)) :=
    ht.add (hc.mono_exponent (by norm_num [ChartScales.kappa]))
  have hct : UniformWaveClass s P (1 - ChartScales.kappa)
      (fun l n x ↦ (pieces l).differenceCoefficients.amplitude n (x, 0)) := by
    apply hc.congr
    intro l n x _
    simp [PrimaryPiece.differenceCoefficients, PrimaryPiece.exactCoefficients,
      LinearWaveBounds.WaveCoefficients.corrected, LinearWaveBounds.WaveCoefficients.addAmplitude]
  have hA := block_uniform (fun l ↦ (pieces l).exactCoefficients) Φ kp het
  have hT := block_uniform (fun l ↦ (pieces l).coefficients.withCutoff (pieces l).cutoff) Φ kp ht
  have hC := block_uniform (fun l ↦ (pieces l).differenceCoefficients) Φ kp hct
  exact ⟨hA, hT, hC⟩

omit [Countable ι] [Nonempty ι] in
/-- The concrete harmonic blocks have the required supports and finite sums. -/
private theorem primary_block_support_and_sums {s : StripData D}
    {d h : ℝ} {vr vt : Plane}
    (sys : PartitionedCovariance.SlotSystem d h vr vt)
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (χ : ℕ → D → WindowPoint) (Y : ℕ → D → Plane)
    (pieces : ι → PrimaryPiece (D × ℝ)) (baseError : Oscillation D)
    (Φ : ι → ℕ → D → ℝ) (kp : ι → ℕ → ℤ)
    (htAngle : ∀ l, ErrorHarmonics.AngleIndependent
      ((pieces l).coefficients.withCutoff (pieces l).cutoff).amplitude)
    (heAngle : ∀ l, ErrorHarmonics.AngleIndependent (pieces l).exactCoefficients.amplitude)
    (hphase : ∀ l n x θ, (pieces l).coefficients.frequency n *
        (pieces l).coefficients.phase n (x, θ) =
      (pieces l).coefficients.frequency n * Φ l n x + (kp l n : ℝ) * θ)
    (hsupport : ∀ l n x, x ∈ s.domain → ∀ θ,
      (x, θ) ∈ tsupport (((pieces l).coefficients.withCutoff (pieces l).cutoff).amplitude n) →
      χ n x ∈ closedWindow d (label n l) ∧
        Y n x ∈ SlotGeometry.liftedSupport (SlotColoring.nativeIndex h (label n l).1)
          (PartitionedCovariance.slotSet h sys.radius vr vt (label n l))) :
    SupportedOscillations sys label χ Y s.domain
      (fun l ↦ ((pieces l).harmonicBlock (Φ l) (kp l)).oscillation) ∧
    SupportedOscillations sys label χ Y s.domain
      (fun l ↦ ((pieces l).tangentBlock (Φ l) (kp l)).oscillation) ∧
    SupportedOscillations sys label χ Y s.domain
      (fun l ↦ ((pieces l).differenceBlock (Φ l) (kp l)).oscillation) ∧
    fieldSum labels (fun l ↦ ((pieces l).harmonicBlock (Φ l) (kp l)).oscillation) =
      (bandSeed labels pieces baseError).oscillation ∧
    fieldSum labels (fun l ↦ ((pieces l).tangentBlock (Φ l) (kp l)).oscillation) =
      fieldSum labels (fun l ↦ (pieces l).tangentVelocity) ∧
    fieldSum labels (fun l ↦ ((pieces l).tangentBlock (Φ l) (kp l)).oscillation) +
      fieldSum labels (fun l ↦ ((pieces l).differenceBlock (Φ l) (kp l)).oscillation) =
        (bandSeed labels pieces baseError).oscillation := by
  let A := fun l ↦ (pieces l).harmonicBlock (Φ l) (kp l)
  let T := fun l ↦ (pieces l).tangentBlock (Φ l) (kp l)
  let C := fun l ↦ (pieces l).differenceBlock (Φ l) (kp l)
  have heq (l : ι) : (A l).oscillation = (pieces l).velocity := by
    funext n x i
    exact PrimaryHarmonics.block_velocity_represents (pieces l).exactCoefficients
      (Φ l) (kp l) (heAngle l) (hphase l) n x i
  have htq (l : ι) : (T l).oscillation = (pieces l).tangentVelocity := by
    funext n x i
    exact PrimaryHarmonics.block_velocity_represents
      ((pieces l).coefficients.withCutoff (pieces l).cutoff)
      (Φ l) (kp l) (htAngle l) (hphase l) n x i
  have hcq (l : ι) : (C l).oscillation = (pieces l).velocity - (pieces l).tangentVelocity :=
    (pieces l).differenceBlock_represents (Φ l) (kp l) (heAngle l) (htAngle l) (hphase l)
  have hsE : SupportedOscillations sys label χ Y s.domain (fun l ↦ (pieces l).velocity) := by
    intro l n x hx θ i hn
    apply hsupport l n x hx θ
    apply (pieces l).velocity_tsupport_subset_tangent n
    apply subset_tsupport
    intro hz
    exact hn (congrFun hz i)
  have hsT :
      SupportedOscillations sys label χ Y s.domain (fun l ↦ (pieces l).tangentVelocity) := by
    intro l n x hx θ i hn
    apply hsupport l n x hx θ
    apply (pieces l).tangentVelocity_tsupport_subset n
    apply subset_tsupport
    intro hz
    exact hn (congrFun hz i)
  have hsA : SupportedOscillations sys label χ Y s.domain (fun l ↦ (A l).oscillation) := by
    simpa only [heq] using hsE
  have hsB : SupportedOscillations sys label χ Y s.domain (fun l ↦ (T l).oscillation) := by
    simpa only [htq] using hsT
  have hsC : SupportedOscillations sys label χ Y s.domain (fun l ↦ (C l).oscillation) := by
    simpa only [hcq] using hsE.sub hsT
  have hAsum : fieldSum labels (fun l ↦ (A l).oscillation) =
      (bandSeed labels pieces baseError).oscillation := by
    simp only [heq]
    rfl
  have hTsum : fieldSum labels (fun l ↦ (T l).oscillation) =
      fieldSum labels (fun l ↦ (pieces l).tangentVelocity) := by
    simp only [htq]
  have hsum :
      fieldSum labels (fun l ↦ (T l).oscillation) + fieldSum labels (fun l ↦ (C l).oscillation) =
      (bandSeed labels pieces baseError).oscillation := by
    funext n x i
    simp only [fieldSum, Pi.add_apply, hcq, htq, Pi.sub_apply, Finset.sum_sub_distrib, bandSeed]
    ring
  exact ⟨hsA, hsB, hsC, hAsum, hTsum, hsum⟩

omit [Countable ι] [Nonempty ι] in
/-- Transfer the generic harmonic covariance estimates along the sum identities. -/
private theorem covariance_bounds_of_blocks {s : StripData D} {P : ι → ℕ → D → ℝ}
    {d h : ℝ} {vr vt : Plane}
    {sys : PartitionedCovariance.SlotSystem d h vr vt}
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (χ : ℕ → D → WindowPoint) (hχ : ∀ n, ContinuousOn (χ n) s.domain)
    (Y : ℕ → D → Plane)
    (A T C : ι → HarmonicBlock D)
    (hAband : ∀ l, (A l).BandLimited 1)
    (hTband : ∀ l, (T l).BandLimited 1)
    (hCband : ∀ l, (C l).BandLimited 1)
    (hcarrier : ∀ l, LabelSumBounds.SameCarrier (T l) (C l))
    (hA : ∀ i j, UniformWaveClass s P (1 / 2) (fun l n x ↦ (A l).velocity n i j x))
    (hT : ∀ i j, UniformWaveClass s P (1 / 2) (fun l n x ↦ (T l).velocity n i j x))
    (hC : ∀ i j, UniformWaveClass s P (1 - ChartScales.kappa)
      (fun l n x ↦ (C l).velocity n i j x))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hkpA : ∀ l n, (A l).angularFrequency n ≠ 0)
    (hkpT : ∀ l n, (T l).angularFrequency n ≠ 0)
    (hsA : SupportedOscillations sys label χ Y s.domain (fun l ↦ (A l).oscillation))
    (hsT : SupportedOscillations sys label χ Y s.domain (fun l ↦ (T l).oscillation))
    (hsC : SupportedOscillations sys label χ Y s.domain (fun l ↦ (C l).oscillation))
    (u v : Oscillation D)
    (hAsum : fieldSum labels (fun l ↦ (A l).oscillation) = u)
    (hTsum : fieldSum labels (fun l ↦ (T l).oscillation) = v)
    (hsum : fieldSum labels (fun l ↦ (T l).oscillation) +
      fieldSum labels (fun l ↦ (C l).oscillation) = u) :
    (∀ i j, MeanClass s 1 (bilinearCovariance u u i j)) ∧
    (∀ i j, MeanClass s (3 / 2 - ChartScales.kappa) (fun n x ↦
      bilinearCovariance u u i j n x - bilinearCovariance v v i j n x)) := by
  constructor
  · intro i j
    have hb := harmonic_covariance_sum_mem labels label hinj hlevel χ hχ Y A A 1
      hAband (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hA hA hP0 hP1 hkpA hsA hsA i j
    rw [hAsum] at hb
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hb
    exact hb
  · intro i j
    have hb := harmonic_covariance_increment_sum_mem
      (by norm_num [ChartScales.kappa] : (1 / 2 : ℝ) ≤ 1 - ChartScales.kappa)
      labels label hinj hlevel χ hχ Y T C 1 hTband hCband hcarrier
      hT hC hP0 hP1 hkpT hsT hsC i j
    rw [show (1 / 2 : ℝ) + (1 - ChartScales.kappa) =
      3 / 2 - ChartScales.kappa by ring] at hb
    rw [hsum, hTsum] at hb
    exact hb

/-- The sum covariance and its tangent-to-curl error. The finite
active label set may grow; only the proved slot/window overlap enters the
estimate. The support input concerns the explicitly cut amplitude. -/
theorem covariance_bounds {s : StripData D} {P : ι → ℕ → D → ℝ}
    {d h : ℝ} {vr vt : Plane}
    (sys : PartitionedCovariance.SlotSystem d h vr vt)
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (χ : ℕ → D → WindowPoint) (hχ : ∀ n, ContinuousOn (χ n) s.domain)
    (Y : ℕ → D → Plane)
    (pieces : ι → PrimaryPiece (D × ℝ)) (baseError : Oscillation D)
    (Φ : ι → ℕ → D → ℝ) (kp : ι → ℕ → ℤ)
    (ht : UniformWaveClass s P (1 / 2)
      (fun l n x ↦ ((pieces l).coefficients.withCutoff (pieces l).cutoff).amplitude n (x, 0)))
    (hc : UniformWaveClass s P (1 - ChartScales.kappa) (fun l n x ↦
      ((pieces l).coefficients.withCutoff (pieces l).cutoff).curlCorrection
        (pieces l).strip (pieces l).directions n (x, 0)))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hkp : ∀ l n, kp l n ≠ 0)
    (htAngle : ∀ l, ErrorHarmonics.AngleIndependent
      ((pieces l).coefficients.withCutoff (pieces l).cutoff).amplitude)
    (heAngle : ∀ l, ErrorHarmonics.AngleIndependent (pieces l).exactCoefficients.amplitude)
    (hphase : ∀ l n x θ, (pieces l).coefficients.frequency n *
        (pieces l).coefficients.phase n (x, θ) =
      (pieces l).coefficients.frequency n * Φ l n x + (kp l n : ℝ) * θ)
    (hsupport : ∀ l n x, x ∈ s.domain → ∀ θ,
      (x, θ) ∈ tsupport (((pieces l).coefficients.withCutoff (pieces l).cutoff).amplitude n) →
      χ n x ∈ closedWindow d (label n l) ∧
        Y n x ∈ SlotGeometry.liftedSupport (SlotColoring.nativeIndex h (label n l).1)
          (PartitionedCovariance.slotSet h sys.radius vr vt (label n l))) :
    (∀ i j, MeanClass s 1 ((bandSeed labels pieces baseError).covariance i j)) ∧
    (∀ i j, MeanClass s (3 / 2 - ChartScales.kappa) (fun n x ↦
      (bandSeed labels pieces baseError).covariance i j n x -
        bilinearCovariance (fieldSum labels (fun l ↦ (pieces l).tangentVelocity))
          (fieldSum labels (fun l ↦ (pieces l).tangentVelocity)) i j n x)) := by
  obtain ⟨hA, hT, hC⟩ := primary_block_uniform_bounds pieces Φ kp ht hc
  obtain ⟨hsA, hsT, hsC, hAsum, hTsum, hsum⟩ :=
    primary_block_support_and_sums sys labels label χ Y pieces baseError Φ kp
      htAngle heAngle hphase hsupport
  exact covariance_bounds_of_blocks labels label hinj hlevel χ hχ Y
    (fun l ↦ (pieces l).harmonicBlock (Φ l) (kp l))
    (fun l ↦ (pieces l).tangentBlock (Φ l) (kp l))
    (fun l ↦ (pieces l).differenceBlock (Φ l) (kp l))
    (fun l ↦ PrimaryHarmonics.block_band _ _ _)
    (fun l ↦ PrimaryHarmonics.block_band _ _ _)
    (fun l ↦ PrimaryHarmonics.block_band _ _ _)
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) hA hT hC hP0 hP1 hkp hkp hsA hsT hsC
    (bandSeed labels pieces baseError).oscillation
    (fieldSum labels (fun l ↦ (pieces l).tangentVelocity)) hAsum hTsum hsum

end AssembledPrimary

end NavierStokes.CorrectionInitialization
