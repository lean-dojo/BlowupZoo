/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Balance.DebtIncrement

/-!
# Regularity of the mean equations on a moving annulus

The equations are the conservative momentum equations of Section 8.1 and Proposition 8.1. The inputs
are the individual mean, covariance, base and virtual stress fields, and the smoothness, moving
support and torus periodicity of their nonlinear fluxes and differential residuals follow from the
inputs. Base coefficients need smoothness and periodicity only at positive radii.

## Main definitions

* `Point`, `Scalar`: the lifted domain and the band-indexed scalar fields on it.
* `Periodic`, `PositivePeriodic`: torus periodicity, everywhere and at positive radii.
* `OperatorData`, `BaseData`: regularity of the graph coefficients and of the base.
* `MovingTriple`: a mean triple of moving fields.
* `PrimitiveData`: the primitive regularity of a stage.

## Main results

* `MovingField.dr`, `MovingField.dz`, `MovingField.time`, `MovingField.radialDiv`,
  `MovingField.viscosity`: the mean operators preserve moving fields.
* `PrimitiveData.theta`, `PrimitiveData.axial_reconstructed`: the residuals are moving fields.
* `waveStage`: primitive data survive the wave covariance increment.
* `localData`: primitive data give every regularity field of `LocalData`.
-/

namespace NavierStokes.MeanStateRegularity

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open MeanIncrementBounds CorrectionState LocalSignedRequest

/-- A point of the lifted domain: radius, slow plane point and fast torus variable. -/
abbrev Point := PressureStream.Lift Plane
/-- A band-indexed scalar field on the lifted domain. -/
abbrev Scalar := MeanIncrementBounds.Field Point

/-- Periodicity on the entire fast torus at each allowed slow point. -/
noncomputable def Periodic (U : Set Plane) (f : Scalar) : Prop :=
  ∀ n, PhysicalMeanDomain.PeriodicOn U (f n)

/-- A background coefficient is only used at positive physical radii. -/
noncomputable def PositivePeriodic (U : Set Plane) (f : Scalar) : Prop :=
  ∀ n R, 0 < R → ∀ s, s ∈ U →
    FourierAlias.TorusPeriodic (fun Y ↦ f n (R, (s, Y)))

namespace Periodic

variable {U : Set Plane} {f g : Scalar}

/-- If `f` and `g` are periodic on the fast torus at every slow point of `U`, so is `f - g`. -/
theorem sub (hf : Periodic U f) (hg : Periodic U g) : Periodic U (f - g) :=
  fun n R s hs Y k ↦ congrArg₂ (· - ·) (hf n R s hs Y k) (hg n R s hs Y k)

end Periodic

/-- The native graph coefficient is smooth and periodic where it can be
multiplied by a supported mean field. -/
structure OperatorData (U : Set Plane) (o : Operators Point) : Prop where
  /-- The mean operators have the local radial-coordinate form and a smooth radial profile. -/
  regular : LocalRankDefect.LocalOperators U o
  /-- The radial operator profile is periodic on the positive physical domain. -/
  profile_periodic : PositivePeriodic U (fun _ ↦ o.radialProfile)

namespace MovingField

variable {coord a b : ℝ} {U : SlowRegion coord} {f g : Scalar}

/-- A moving field is smooth and supported in the moving shell. -/
theorem regular (hf : GaugeMomentBalances.MovingField U a b f) :
    GaugeDebtIncrement.Regular U a b f := ⟨hf.smooth, hf.supported⟩

/-- A smooth, shell-supported, periodic field is a moving field. -/
theorem of_regular (hf : GaugeDebtIncrement.Regular U a b f) (hp : Periodic U.carrier f) :
    GaugeMomentBalances.MovingField U a b f := ⟨hf.smooth, hf.supported, hp⟩

/-- The zero field is a moving field. -/
theorem zero : GaugeMomentBalances.MovingField U a b (0 : Scalar) :=
  of_regular GaugeDebtIncrement.Regular.zero fun _ _ _ _ _ _ ↦ rfl

/-- The sum of two moving fields is a moving field. -/
theorem add (hf : GaugeMomentBalances.MovingField U a b f)
    (hg : GaugeMomentBalances.MovingField U a b g) :
    GaugeMomentBalances.MovingField U a b (f + g) :=
  of_regular ((regular hf).add (regular hg)) fun n R s hs Y k ↦
    congrArg₂ (· + ·) (hf.periodic n R s hs Y k) (hg.periodic n R s hs Y k)

/-- The negative of a moving field is a moving field. -/
theorem neg (hf : GaugeMomentBalances.MovingField U a b f) :
    GaugeMomentBalances.MovingField U a b (-f) :=
  of_regular (regular hf).neg fun n R s hs Y k ↦ congrArg Neg.neg (hf.periodic n R s hs Y k)

/-- The difference of two moving fields is a moving field. -/
theorem sub (hf : GaugeMomentBalances.MovingField U a b f)
    (hg : GaugeMomentBalances.MovingField U a b g) :
    GaugeMomentBalances.MovingField U a b (f - g) :=
  of_regular ((regular hf).sub (regular hg)) (Periodic.sub hf.periodic hg.periodic)

/-- The pointwise product of two moving fields is a moving field. -/
theorem mul (hf : GaugeMomentBalances.MovingField U a b f)
    (hg : GaugeMomentBalances.MovingField U a b g) :
    GaugeMomentBalances.MovingField U a b (f * g) :=
  of_regular ((regular hf).mul (regular hg)) fun n R s hs Y k ↦
    congrArg₂ (· * ·) (hf.periodic n R s hs Y k) (hg.periodic n R s hs Y k)

/-- A constant multiple `c • f` of a moving field is a moving field. -/
theorem smul (hf : GaugeMomentBalances.MovingField U a b f) (c : ℝ) :
    GaugeMomentBalances.MovingField U a b (c • f) :=
  of_regular ((regular hf).smul c) fun n R s hs Y k ↦
    congrArg (fun t : ℝ ↦ c * t) (hf.periodic n R s hs Y k)

/-- Multiplying each band `f n` of a moving field by a constant `c n` gives a moving field. -/
theorem band_mul (hf : GaugeMomentBalances.MovingField U a b f) (c : ℕ → ℝ) :
    GaugeMomentBalances.MovingField U a b (fun n x ↦ c n * f n x) :=
  of_regular ((regular hf).band_mul c) fun n R s hs Y k ↦
    congrArg (fun t : ℝ ↦ c n * t) (hf.periodic n R s hs Y k)

/-- Directional derivatives of a moving field are moving fields. Translation invariance
of the Fréchet derivative is local in the slow parameter, so no global extension of the
field is required. -/
theorem directional (hf : GaugeMomentBalances.MovingField U a b f) (v : Point) :
    GaugeMomentBalances.MovingField U a b (fun n x ↦ fderiv ℝ (f n) x v) := by
  refine of_regular ((regular hf).directional v) fun n R s hs Y k ↦ ?_
  let a : Point := (0, (0, ((k.1 : ℝ), (k.2 : ℝ))))
  have he : (fun x : Point ↦ f n (x + a)) =ᶠ[𝓝 (R, (s, Y))] f n := by
    filter_upwards [(PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hs] with x hx
    simpa only [a, Prod.add_def, add_zero] using hf.periodic n x.1 x.2.1 hx x.2.2 k
  have hd : fderiv ℝ (fun x : Point ↦ f n (x + a)) (R, (s, Y)) =
      fderiv ℝ (f n) (R, (s, Y)) := he.fderiv_eq
  rw [fderiv_comp_add_right] at hd
  simpa only [a, Prod.add_def, add_zero] using
    congrArg (fun L : Point →L[ℝ] ℝ ↦ L v) hd

/-- The base may fail to be smooth or periodic through the axis; the
supported factor is identically zero there and below it. -/
theorem coefficient_mul (hf : GaugeMomentBalances.MovingField U a b f)
    (ha : 0 < a) (hab : a < b)
    (hg : SmoothOn (LocalRankDefect.positiveDomain U.carrier) g)
    (hp : PositivePeriodic U.carrier g) : GaugeMomentBalances.MovingField U a b (g * f) := by
  apply of_regular ((regular hf).coefficient_mul ha hab hg)
  intro n R s hs Y k
  by_cases hR : 0 < R
  · exact congrArg₂ (· * ·) (hp n R hR s hs Y k) (hf.periodic n R s hs Y k)
  · have hz (Y : Plane) : f n (R, (s, Y)) = 0 :=
      (regular hf).zero_of_nonpositive ha n hs (le_of_not_gt hR)
    simp only [Pi.mul_apply, hz, mul_zero]

/-- Multiplying a moving field by a smooth coefficient that is periodic at
positive radii keeps it a moving field. -/
theorem mul_coefficient (hf : GaugeMomentBalances.MovingField U a b f)
    (ha : 0 < a) (hab : a < b)
    (hg : SmoothOn (LocalRankDefect.positiveDomain U.carrier) g)
    (hp : PositivePeriodic U.carrier g) : GaugeMomentBalances.MovingField U a b (f * g) := by
  simpa only [mul_comm] using coefficient_mul hf ha hab hg hp

/-- The radial derivative of a moving field is a moving field. -/
theorem dr (hf : GaugeMomentBalances.MovingField U a b f) (ha : 0 < a) (hab : a < b)
    {o : Operators Point} (ho : OperatorData U.carrier o) :
    GaugeMomentBalances.MovingField U a b (o.dr f) :=
  add (directional hf o.eR)
    (band_mul (coefficient_mul (directional hf o.vR) ha hab
      (fun _ ↦ ho.regular.radialProfile) ho.profile_periodic) o.radialFrequency)

/-- The axial derivative of a moving field is a moving field. -/
theorem dz (hf : GaugeMomentBalances.MovingField U a b f) (o : Operators Point) :
    GaugeMomentBalances.MovingField U a b (o.dz f) :=
  band_mul (directional hf o.eZ) o.epsilon

/-- The time derivative of a moving field is a moving field. -/
theorem time (hf : GaugeMomentBalances.MovingField U a b f) (o : Operators Point) :
    GaugeMomentBalances.MovingField U a b (o.time f) :=
  add (neg (band_mul (directional hf o.eT) o.epsilon))
    (band_mul (directional hf o.vT) o.fastCoefficient)

/-- Dividing a moving field by the radius keeps it a moving field. -/
theorem inv_mul (hf : GaugeMomentBalances.MovingField U a b f) (ha : 0 < a) (hab : a < b)
    {o : Operators Point} (ho : OperatorData U.carrier o) :
    GaugeMomentBalances.MovingField U a b (o.invRadius * f) :=
  coefficient_mul hf ha hab ho.regular.invRadius_smooth fun _ _ _ _ _ _ _ ↦ by
    simp only [Operators.invRadius, ho.regular.radius_eq]

/-- The radial divergence operator preserves moving fields. -/
theorem radialDiv (hf : GaugeMomentBalances.MovingField U a b f)
    (ha : 0 < a) (hab : a < b) {o : Operators Point} (ho : OperatorData U.carrier o) (c : ℝ) :
    GaugeMomentBalances.MovingField U a b (o.radialDiv c f) :=
  add (dr hf ha hab ho) (smul (inv_mul hf ha hab ho) c)

/-- The viscous operator preserves moving fields. -/
theorem viscosity (hf : GaugeMomentBalances.MovingField U a b f)
    (ha : 0 < a) (hab : a < b) {o : Operators Point} (ho : OperatorData U.carrier o) (c : ℝ) :
    GaugeMomentBalances.MovingField U a b (o.viscosity c f) :=
  band_mul (sub (add (add (dr (dr hf ha hab ho) ha hab ho)
    (inv_mul (dr hf ha hab ho) ha hab ho)) (dz (dz hf o) o))
    (smul (inv_mul (inv_mul hf ha hab ho) ha hab ho) c)) o.epsilon

/-- The moving physical interval is exactly the normalized support used
by the signed-stress request. -/
theorem movingSupport (hf : GaugeMomentBalances.MovingField U a b f) (n : ℕ) :
    LocalSignedRequest.MovingSupport a b coord U.carrier (f n) := by
  intro x hx hn
  have hs := hf.supported n x hx hn
  have hl := VariableGaugeMean.qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hx)
  change x.1 / VariableGaugeMean.qLength coord x.2.1 ∈ Icc a b
  exact ⟨(le_div_iff₀ hl).mpr (by simpa only [mul_comm] using hs.1),
    (div_le_iff₀ hl).mpr (by simpa only [mul_comm] using hs.2)⟩

end MovingField

/-- Primitive base regularity on the positive-radius domain. -/
structure BaseData (U : Set Plane) (b : Triple Point) : Prop where
  /-- The base velocity triple is smooth on the positive radial domain. -/
  smooth : SmoothTriple (LocalRankDefect.positiveDomain U) b
  /-- The radial base velocity is periodic on the positive physical domain. -/
  radial_periodic : PositivePeriodic U b.radial
  /-- The angular base velocity is periodic on the positive physical domain. -/
  angular_periodic : PositivePeriodic U b.angular
  /-- The axial base velocity is periodic on the positive physical domain. -/
  axial_periodic : PositivePeriodic U b.axial

/-- All three components of a mean triple are moving fields. -/
def MovingTriple {coord : ℝ} (U : SlowRegion coord) (a b : ℝ) (m : Triple Point) : Prop :=
  m.Properties (GaugeMomentBalances.MovingField U a b) (GaugeMomentBalances.MovingField U a b)
      (GaugeMomentBalances.MovingField U a b)

namespace MovingTriple

variable {coord a b : ℝ} {U : SlowRegion coord} {m h base : Triple Point}

/-- A moving triple is a regular triple. -/
theorem regular (hm : MovingTriple U a b m) : GaugeDebtIncrement.RegularTriple U a b m :=
  ⟨MovingField.regular hm.radial, MovingField.regular hm.angular, MovingField.regular hm.axial⟩

/-- Adding two moving triples gives a moving triple. -/
theorem updated (hm : MovingTriple U a b m) (hh : MovingTriple U a b h) :
    MovingTriple U a b (MeanIncrementBounds.updated m h) :=
  ⟨MovingField.add hm.radial hh.radial, MovingField.add hm.angular hh.angular,
    MovingField.add hm.axial hh.axial⟩

/-- The angular-radial product of base and mean is a moving field. -/
theorem thetaRadial (hm : MovingTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : BaseData U.carrier base) :
    GaugeMomentBalances.MovingField U a b (MeanIncrementBounds.thetaRadial base m) :=
  MovingField.add (MovingField.add
    (MovingField.coefficient_mul hm.angular ha hab hb.smooth.radial hb.radial_periodic)
    (MovingField.mul_coefficient hm.radial ha hab hb.smooth.angular hb.angular_periodic))
    (MovingField.mul hm.radial hm.angular)

/-- The angular-axial product of base and mean is a moving field. -/
theorem thetaAxial (hm : MovingTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : BaseData U.carrier base) :
    GaugeMomentBalances.MovingField U a b (MeanIncrementBounds.thetaAxial base m) :=
  MovingField.add (MovingField.add
    (MovingField.coefficient_mul hm.angular ha hab hb.smooth.axial hb.axial_periodic)
    (MovingField.coefficient_mul hm.axial ha hab hb.smooth.angular hb.angular_periodic))
    (MovingField.mul hm.axial hm.angular)

/-- The axial-radial product of base and mean is a moving field. -/
theorem axialRadial (hm : MovingTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : BaseData U.carrier base) :
    GaugeMomentBalances.MovingField U a b (MeanIncrementBounds.axialRadial base m) :=
  MovingField.add (MovingField.add
    (MovingField.coefficient_mul hm.axial ha hab hb.smooth.radial hb.radial_periodic)
    (MovingField.mul_coefficient hm.radial ha hab hb.smooth.axial hb.axial_periodic))
    (MovingField.mul hm.radial hm.axial)

/-- The axial-axial product of base and mean is a moving field. -/
theorem axialAxial (hm : MovingTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : BaseData U.carrier base) :
    GaugeMomentBalances.MovingField U a b (MeanIncrementBounds.axialAxial base m) :=
  MovingField.add
    (MovingField.smul
        (MovingField.coefficient_mul hm.axial ha hab hb.smooth.axial hb.axial_periodic) 2)
    (MovingField.mul hm.axial hm.axial)

end MovingTriple

/-- Primitive regularity of a stage: the operators, the base, the mean triple, the
covariance and the two virtual fields are each smooth, supported and periodic on the
moving shell. -/
structure PrimitiveData {coord : ℝ} (U : SlowRegion coord) (a b : ℝ)
    (c : Context Point) (u : State Point) : Prop where
  /-- The mean operators satisfy the positive-domain regularity and periodicity conditions. -/
  operators : OperatorData U.carrier c.operators
  /-- The base velocity satisfies the positive-domain smoothness and periodicity conditions. -/
  base : BaseData U.carrier c.base
  /-- The mean velocity is a smooth periodic triple supported in the moving gauge annulus. -/
  mean : MovingTriple U a b u.mean
  /-- Each covariance entry is a smooth periodic field supported in the moving gauge annulus. -/
  covariance : ∀ i j, GaugeMomentBalances.MovingField U a b (u.covariance i j)
  /-- The virtual angular residual is a moving field in the prescribed gauge annulus. -/
  virtualTheta : GaugeMomentBalances.MovingField U a b c.virtualTheta
  /-- The virtual axial residual is a moving field in the prescribed gauge annulus. -/
  virtualAxial : GaugeMomentBalances.MovingField U a b c.virtualAxial

namespace PrimitiveData

variable {coord a b : ℝ} {U : SlowRegion coord} {c : Context Point} {u : State Point}

/-- Primitive data supplies the moving inputs of the angular flux balance. -/
theorem angular_flux (H : PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b) :
    GaugeMomentBalances.MovingAngularInputs U a b c u :=
  ⟨H.mean.angular,
    MovingField.add (H.mean.thetaRadial ha hab H.base) (H.covariance 0 1),
    MovingField.add (H.mean.thetaAxial ha hab H.base) (H.covariance 2 1), H.virtualTheta⟩

/-- Primitive data supplies the moving inputs of the axial flux balance. -/
theorem axial_flux (H : PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b) :
    GaugeMomentBalances.MovingAxialInputs U a b c u :=
  ⟨H.mean.axial,
    MovingField.add (H.mean.axialRadial ha hab H.base) (H.covariance 0 2),
    MovingField.add (H.mean.axialAxial ha hab H.base) (H.covariance 2 2), H.virtualAxial⟩

/-- The radial source of a state with primitive data is a moving field. -/
theorem source (H : PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b) :
    GaugeMomentBalances.MovingField U a b (u.gr c) := by
  have hm := H.mean
  have hb := H.base
  have ho := H.operators
  have hR := MovingField.add (MovingField.add (MovingField.smul
    (MovingField.coefficient_mul hm.radial ha hab hb.smooth.radial hb.radial_periodic) 2)
    (MovingField.mul hm.radial hm.radial)) (H.covariance 0 0)
  have hZ := MovingField.add (hm.axialRadial ha hab hb) (H.covariance 2 0)
  have hA := MovingField.add (MovingField.add (MovingField.smul
    (MovingField.coefficient_mul hm.angular ha hab hb.smooth.angular hb.angular_periodic) 2)
    (MovingField.mul hm.angular hm.angular)) (H.covariance 1 1)
  exact MovingField.neg (MovingField.sub (MovingField.sub
    (MovingField.add (MovingField.add (MovingField.time hm.radial _)
      (MovingField.radialDiv hR ha hab ho 1)) (MovingField.dz hZ _))
    (MovingField.inv_mul hA ha hab ho)) (MovingField.viscosity hm.radial ha hab ho 1))

/-- The angular residual of a state with primitive data is a moving field. -/
theorem theta (H : PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b) :
    GaugeMomentBalances.MovingField U a b (u.thetaResidual c) := by
  have hm := H.mean
  have ho := H.operators
  have hR := MovingField.add (hm.thetaRadial ha hab H.base) (H.covariance 0 1)
  have hZ := MovingField.add (hm.thetaAxial ha hab H.base) (H.covariance 2 1)
  exact MovingField.sub (MovingField.sub
    (MovingField.add (MovingField.add (MovingField.time hm.angular _)
      (MovingField.radialDiv hR ha hab ho 2)) (MovingField.dz hZ _))
    (MovingField.viscosity hm.angular ha hab ho 1))
        (MovingField.radialDiv H.virtualTheta ha hab ho 2)

/-- The axial residual of a state with primitive data and a moving pressure
is a moving field. -/
theorem axial (H : PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b)
    (hp : GaugeMomentBalances.MovingField U a b u.pressure) :
    GaugeMomentBalances.MovingField U a b (u.axialResidual c) := by
  have hm := H.mean
  have ho := H.operators
  have hR := MovingField.add (hm.axialRadial ha hab H.base) (H.covariance 0 2)
  have hZ := MovingField.add (MovingField.add (hm.axialAxial ha hab H.base) (H.covariance 2 2)) hp
  exact MovingField.sub (MovingField.sub
    (MovingField.add (MovingField.add (MovingField.time hm.axial _)
      (MovingField.radialDiv hR ha hab ho 1)) (MovingField.dz hZ _))
    (MovingField.viscosity hm.axial ha hab ho 0)) (MovingField.radialDiv H.virtualAxial ha hab ho 1)

/-- A reconstructed incoming state needs no separate regularity premise
on its pressure. -/
theorem pressure {g : VariableGaugeMean.GaugeData Plane}
    (H : PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure) :
    GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer u.pressure := by
  have hp := GaugeMomentBalances.pressureRecipe_movingField U g ha hd hg c u
    (H.source ha g.radial.inner_lt_outer)
  simpa only [GaugeMomentBalances.pressureRecipe, hfixed] using hp

/-- For a reconstructed state the axial residual is a moving field without a
separate pressure hypothesis. -/
theorem axial_reconstructed {g : VariableGaugeMean.GaugeData Plane}
    (H : PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure) :
    GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer (u.axialResidual c) :=
  H.axial ha g.radial.inner_lt_outer (H.pressure ha hd hg hfixed)

/-- The same primitive fields after adding the wave covariance
increment.  The pressure is still obtained by the reconstruction. -/
theorem waveStage (H : PrimitiveData U a b c u) (g : VariableGaugeMean.GaugeData Plane)
    (w : Oscillation Point) (q : OscillatoryScalar Point) (gaussian : Oscillation Point)
    (hX : ∀ i j, GaugeMomentBalances.MovingField U a b
      (SignedMeanGain.covarianceIncrement u.oscillation w i j)) :
    PrimitiveData U a b c (SignedMeanGain.waveStage g c u w q gaussian) := by
  refine ⟨H.operators, H.base, ?_, ?_, H.virtualTheta, H.virtualAxial⟩
  · rw [SignedMeanGain.waveStage_mean]
    exact H.mean
  · intro i j
    rw [SignedMeanGain.waveStage_covariance]
    exact MovingField.add (H.covariance i j) (hX i j)

end PrimitiveData

/-! ## Direct assembly of the signed mean-stage inputs -/

/-- All residual, flux, and source regularity fields of `LocalData` follow
from primitive data.  Reconstruction and the two mass identities are the
state invariants, not regularity premises. -/
theorem localData (G : SignedMeanGain.Geometry) (c : Context Point) (u : State Point)
    (w : Oscillation Point) (q : OscillatoryScalar Point) (gaussian : Oscillation Point)
    (H : PrimitiveData G.region G.patch.a G.patch.b c u)
    (ho : c.operators = G.operators)
    (hX : ∀ i j, GaugeMomentBalances.MovingField G.region G.patch.a G.patch.b
      (SignedMeanGain.covarianceIncrement u.oscillation w i j))
    (hfixed : VariableGaugeMean.reconstructState G.gauge c u = u)
    (hmθ : ∀ n s, s ∈ G.region.carrier → radialMoment 2 u.mean.angular n s = 0)
    (hmz : ∀ n s, s ∈ G.region.carrier → radialMoment 1 u.mean.axial n s = 0) :
    SignedMeanGain.LocalData G c u w q gaussian := by
  have Hg : PrimitiveData G.region G.gauge.radial.inner G.gauge.radial.outer c u := by
    simpa only [G.inner_eq, G.outer_eq] using H
  have hp : GaugeMomentBalances.MovingField G.region G.patch.a G.patch.b u.pressure := by
    simpa only [G.inner_eq, G.outer_eq] using
      Hg.pressure G.inner_pos G.exponent_pos G.length_eq
        (congrArg (fun s : State Point ↦ s.pressure) hfixed)
  have hθ := H.theta G.patch.a_pos G.patch.a_lt_b
  have hz := H.axial G.patch.a_pos G.patch.a_lt_b hp
  exact
    { operators_eq := ho
      base := GaugeDebtIncrement.smoothTriple_mono H.base.smooth
        (fun _ hx ↦ ⟨G.strip_radius_pos hx, G.strip_subset hx⟩)
      mean := GaugeDebtIncrement.smoothTriple_mono H.mean.regular.smooth G.strip_subset
      covariance := fun i j n ↦ ((H.covariance i j).smooth n).mono G.strip_subset
      theta := hθ.smooth
      axial := hz.smooth
      theta_support := MovingField.movingSupport hθ
      axial_support := MovingField.movingSupport hz
      angular_flux := H.angular_flux G.patch.a_pos G.patch.a_lt_b
      axial_flux := H.axial_flux G.patch.a_pos G.patch.a_lt_b
      source := H.source G.patch.a_pos G.patch.a_lt_b
      updated_source := (H.waveStage G.gauge w q gaussian hX).source
        G.patch.a_pos G.patch.a_lt_b
      reconstructed := hfixed
      angular_mass := hmθ
      axial_mass := hmz }

end

end NavierStokes.MeanStateRegularity
