/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Residual.Operators
import NavierStokes.Waves.Bounds.Interaction
import Core.Integration.ParameterIntegral
import CAS.CEGA
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Exact angular averages of the lifted correction residual

Proposition 8.1 of the paper states that the angular mean of the Navier–Stokes residual of a
divergence-free field is a system of mean momentum equations in conservative form. Fields live on
the lifted strip `D × ℝ`, whose second factor is the physical angle, and `avg` integrates over one
period of that angle.

Angular derivatives of periodic fields average to zero, and incompressibility puts the transport
terms in divergence form, which leaves the quadratic fluxes `stateFlux`. All differentiation uses
Fréchet derivatives on an open lifted strip, and the graph operators come from
`CorrectionState.Context.operators`.

## Main definitions

* `avg`: the angular average over one period.
* `fullResidual`, `fullGoodResidual`: the residual of the corrected state, with and without the
  excluded error terms.
* `quadraticFlux`, `conservativeFlux`: the momentum flux and its cylindrical divergence.
* `meanExpression`: the mean momentum expression of Proposition 8.1.
* `MeanHypotheses`: the primitive hypotheses on the state.
* `stateFlux`: the averaged momentum flux.

## Main results

* `angularMean_fullGoodResidual`: the angular mean of the full good residual is the mean good
  residual. The proof writes the transport change as a conservative flux, so the real nonlinear
  residual is in conservative form; the angular mean of the quadratic flux is then `stateFlux`,
  and the angular mean of the nonlinear field is the mean expression.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 8.1 and its proof: the angular mean (8.3) of the residual in conservative form.
-/

namespace NavierStokes.LiftedMeanResidual

noncomputable section

open Set Filter MeasureTheory HarmonicCalculus
open Core.ParameterIntegral (continuous_slice)
open HarmonicResidual
    (liftDomain liftDomain_open liftDirection angularDirection liftDirection_smooth)
open HarmonicResidual.Pointwise (nonlinearResidual)
open scoped ContDiff Topology BigOperators

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

export MeanResidual (period period_ne_zero)

/-- The angular average of a lifted field over one period. -/
noncomputable def avg (f : D × ℝ → ℝ) (x : D) : ℝ :=
  (∫ θ in (0 : ℝ)..period, f (x, θ)) / period

/-- Lift a planar scalar to the strip, constant in the angle. -/
noncomputable def liftScalar (f : D → ℝ) (p : D × ℝ) : ℝ := f p.1

/-- Lifting preserves smoothness of scalars. -/
theorem liftScalar_smooth {U : Set D} {f : D → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (liftScalar f) (liftDomain U) :=
  hf.comp contDiffOn_fst (fun _ h ↦ h.1)

/-- The angular average of a smooth lifted field is smooth. -/
private theorem avg_smooth {U : Set D} (hU : IsOpen U) {f : D × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (liftDomain U)) : ContDiffOn ℝ ∞ (avg f) U :=
  (Core.ParameterIntegral.contDiffOn hU hf 0 period).div_const period

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Averaging a lifted scalar returns it. -/
private theorem avg_lift (f : D → ℝ) : avg (liftScalar f) = f := by
  funext x
  simp [avg, liftScalar, period_ne_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The angular average is additive on fields continuous in the angle. -/
private theorem avg_add {f g : D × ℝ → ℝ} {x : D}
    (hf : Continuous (fun θ : ℝ ↦ f (x, θ))) (hg : Continuous (fun θ : ℝ ↦ g (x, θ))) :
    avg (fun p ↦ f p + g p) x = avg f x + avg g x := by
  rw [avg, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), add_div]
  rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The angular average commutes with subtraction on fields continuous in the angle. -/
private theorem avg_sub {f g : D × ℝ → ℝ} {x : D}
    (hf : Continuous (fun θ : ℝ ↦ f (x, θ))) (hg : Continuous (fun θ : ℝ ↦ g (x, θ))) :
    avg (fun p ↦ f p - g p) x = avg f x - avg g x := by
  rw [avg, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), sub_div]
  rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Factors independent of the angle leave the average from the left. -/
private theorem avg_mul_left (a : D → ℝ) (f : D × ℝ → ℝ) (x : D) :
    avg (fun p ↦ a p.1 * f p) x = a x * avg f x := by cas

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Factors independent of the angle leave the average from the right. -/
private theorem avg_mul_right (f : D × ℝ → ℝ) (a : D → ℝ) (x : D) :
    avg (fun p ↦ f p * a p.1) x = avg f x * a x := by cas

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Fields that agree on the strip have the same average. -/
private theorem avg_congr {U : Set D} {f g : D × ℝ → ℝ} (hfg : EqOn f g (liftDomain U))
    {x : D} (hx : x ∈ U) : avg f x = avg g x := by
  unfold avg
  congr 1
  exact intervalIntegral.integral_congr (fun θ _ ↦ hfg ⟨hx, mem_univ θ⟩)

/-- Planar derivatives commute with the angular average. -/
private theorem along_avg {U : Set D} (hU : IsOpen U) {f : D × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (liftDomain U)) (V : D → D) {x : D} (hx : x ∈ U) :
    along V (avg f) x = avg (along (liftDirection V) f) x := by
  have hI := Core.ParameterIntegral.hasFDerivAt_of_contDiffOn hU hf 0 period hx
  have hI' := hI.mul_const period⁻¹
  unfold along avg
  simp only [div_eq_mul_inv]
  rw [hI'.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [mul_comm period⁻¹]
  congr 1
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · exact (continuous_slice
        (Core.ParameterIntegral.parameterDerivative_contDiffOn hU hf).continuousOn
            hx).intervalIntegrable _ _

/-- Second planar derivatives commute with the angular average. -/
private theorem avg_along_twice {U : Set D} (hU : IsOpen U) {f : D × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (liftDomain U)) {V : D → D} (hV : ContDiffOn ℝ ∞ V U)
    {x : D} (hx : x ∈ U) :
    avg (along (liftDirection V) (along (liftDirection V) f)) x =
      along V (along V (avg f)) x := by
  rw [← along_avg hU (contDiffOn_along (liftDomain_open hU) (liftDirection_smooth hV) hf) V hx]
  exact along_congr hU (fun y hy ↦ (along_avg hU hf V hy).symm) hx

/-- `f` is `2π`-periodic in the angle above every point of `U`. -/
def PeriodicOn (U : Set D) (f : D × ℝ → E) : Prop :=
  ∀ x ∈ U, ∀ θ : ℝ, f (x, θ + period) = f (x, θ)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- Sums of periodic fields are periodic. -/
theorem PeriodicOn.add {U : Set D} {f g : D × ℝ → E}
    (hf : PeriodicOn U f) (hg : PeriodicOn U g) : PeriodicOn U (fun p ↦ f p + g p) := by
  intro x hx θ
  dsimp only
  rw [hf x hx θ, hg x hx θ]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Products of periodic fields are periodic. -/
theorem PeriodicOn.mul {U : Set D} {f g : D × ℝ → ℝ}
    (hf : PeriodicOn U f) (hg : PeriodicOn U g) : PeriodicOn U (fun p ↦ f p * g p) := by
  intro x hx θ
  dsimp only
  rw [hf x hx θ, hg x hx θ]

/-- The angular derivative of a periodic field is periodic. -/
theorem PeriodicOn.theta {U : Set D} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : PeriodicOn U f) : PeriodicOn U (along angularDirection f) := by
  intro x hx θ
  have he : (fun p : D × ℝ ↦ f (p + (0, period))) =ᶠ[𝓝 (x, θ)] f := by
    filter_upwards [(liftDomain_open hU).mem_nhds ⟨hx, mem_univ θ⟩] with p hp
    change f (p.1 + 0, p.2 + period) = f (p.1, p.2)
    simpa only [add_zero] using hf p.1 hp.1 p.2
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  change fderiv ℝ f (x + 0, θ + period) = fderiv ℝ f (x, θ) at hd
  simp only [add_zero] at hd
  exact congrArg (fun L : D × ℝ →L[ℝ] E ↦ L (0, 1)) hd

/-- The angular derivative of a smooth periodic field has zero average. -/
private theorem avg_theta_zero {U : Set D} (hU : IsOpen U) {f : D × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (liftDomain U)) (hp : PeriodicOn U f)
    {x : D} (hx : x ∈ U) : avg (along angularDirection f) x = 0 := by
  have hs : ContDiffOn ℝ ∞ (along angularDirection f) (liftDomain U) :=
    contDiffOn_along (liftDomain_open hU) contDiffOn_const hf
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a : ℝ ↦ f (x, a))
    (f' := fun θ ↦ along angularDirection f (x, θ))
    (fun θ _ ↦ ((hf.contDiffAt ((liftDomain_open hU).mem_nhds ⟨hx, mem_univ θ⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)))
    ((continuous_slice hs.continuousOn hx).intervalIntegrable 0 period)
  have hb : f (x, period) = f (x, 0) := by simpa using hp x hx 0
  rw [hb, sub_self] at hi
  simp only [avg, hi, zero_div]

/-- Planar derivatives of a lifted scalar are lifts of planar derivatives. -/
theorem along_lift {f : D → ℝ} {x : D} (hf : DifferentiableAt ℝ f x)
    (V : D → D) (θ : ℝ) :
    along (liftDirection V) (liftScalar f) (x, θ) = along V f x := by
  unfold along liftScalar
  have hd : HasFDerivAt (fun p : D × ℝ ↦ f p.1)
      ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ D ℝ)) (x, θ) :=
    hf.hasFDerivAt.comp (x, θ) hasFDerivAt_fst
  rw [hd.fderiv]
  rfl

/-- A lifted scalar has zero angular derivative. -/
theorem theta_lift_zero {f : D → ℝ} {x : D} (hf : DifferentiableAt ℝ f x) (θ : ℝ) :
    along angularDirection (liftScalar f) (x, θ) = 0 := by
  unfold along liftScalar
  have hd : HasFDerivAt (fun p : D × ℝ ↦ f p.1)
      ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ D ℝ)) (x, θ) :=
    hf.hasFDerivAt.comp (x, θ) hasFDerivAt_fst
  rw [hd.fderiv]
  change fderiv ℝ f x 0 = 0
  exact map_zero _

/-- The radial graph direction at band `n`, including the fast phase shift. -/
noncomputable def radialVector (o : MeanIncrementBounds.Operators D) (n : ℕ) (x : D) : D :=
  o.eR + (o.radialFrequency n * o.radialProfile x) • o.vR

/-- The axial graph direction at band `n`. -/
noncomputable def axialVector (o : MeanIncrementBounds.Operators D) (n : ℕ) (_x : D) : D :=
  o.epsilon n • o.eZ

/-- The temporal graph direction at band `n`: fast time minus slow time. -/
noncomputable def temporalVector (o : MeanIncrementBounds.Operators D) (n : ℕ) (_x : D) : D :=
  o.fastCoefficient n • o.vT - o.epsilon n • o.eT

/-- The lifted radial direction of the correction context. -/
noncomputable def radialDirection (c : CorrectionState.Context D) (n : ℕ) : D × ℝ → D × ℝ :=
  liftDirection (radialVector c.operators n)

/-- The lifted axial direction of the correction context. -/
noncomputable def axialDirection (c : CorrectionState.Context D) (n : ℕ) : D × ℝ → D × ℝ :=
  liftDirection (axialVector c.operators n)

/-- The lifted axial direction is smooth on every cylinder. -/
theorem axialDirection_smooth (c : CorrectionState.Context D) (n : ℕ) (U : Set D) :
    ContDiffOn ℝ ∞ (axialDirection c n) (liftDomain U) :=
  liftDirection_smooth contDiffOn_const

/-- The lifted temporal direction of the correction context. -/
noncomputable def timeDirection (c : CorrectionState.Context D) (n : ℕ) : D × ℝ → D × ℝ :=
  liftDirection (temporalVector c.operators n)

/-- The base velocity as a complex frame vector on the strip. -/
noncomputable def complexBase (c : CorrectionState.Context D) (n : ℕ) (x : D × ℝ) : ComplexVector :=
  ![(c.base.radial n x.1 : ℂ), (c.base.angular n x.1 : ℂ), (c.base.axial n x.1 : ℂ)]

/-- The mean plus oscillation perturbation as a complex frame vector. -/
noncomputable def complexPerturbation (u : CorrectionState.State D) (n : ℕ) (x : D × ℝ) :
    ComplexVector :=
  ![(u.mean.radial n x.1 + u.oscillation n x 0 : ℝ),
    (u.mean.angular n x.1 + u.oscillation n x 1 : ℝ),
    (u.mean.axial n x.1 + u.oscillation n x 2 : ℝ)]

/-- The total pressure increment as a complex scalar. -/
noncomputable def complexPressure (u : CorrectionState.State D) (n : ℕ) (x : D × ℝ) : ℂ :=
  (u.totalPressureIncrement n x : ℝ)

/-- The divergence of the virtual angular and axial stresses, entering the
angular and axial rows. -/
noncomputable def virtualDivergence (c : CorrectionState.Context D) (n : ℕ)
    (x : D × ℝ) : Fin 3 → ℝ :=
  ![0, -(c.operators.radialDiv 2 c.virtualTheta n x.1),
    -(c.operators.radialDiv 1 c.virtualAxial n x.1)]

/-- The full Navier–Stokes residual of the corrected state, with virtual
stresses and base errors. -/
noncomputable def fullResidual (c : CorrectionState.Context D) (u : CorrectionState.State D) :
    CorrectionState.Oscillation D := fun n x i ↦
  (nonlinearResidual (c.operators.epsilon n) (fun y : D × ℝ ↦ c.operators.radius y.1)
    (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
    (complexBase c n) (complexPerturbation u n) (complexPressure u n) x i).re +
      virtualDivergence c n x i + u.errors.base n x i

/-- The full residual with the excluded error terms removed. -/
noncomputable def fullGoodResidual (c : CorrectionState.Context D) (u : CorrectionState.State D) :
    CorrectionState.Oscillation D := fullResidual c u - u.errors.total

/-- The componentwise angular mean of a band-indexed oscillation. -/
noncomputable def angularMeanVector (f : CorrectionState.Oscillation D) :
    CorrectionState.MeanVector D :=
  fun n x i ↦ CorrectionState.angularAverage (fun k p ↦ f k p i) n x

/-- The cylindrical divergence of a real frame vector field. -/
noncomputable def realDivergence (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (a : D × ℝ → Fin 3 → ℝ) (p : D × ℝ) : ℝ :=
  along Vr (fun y ↦ a y 0) p + a p 0 / R p +
    along Vθ (fun y ↦ a y 1) p / R p + along Vz (fun y ↦ a y 2) p

/-- The quadratic momentum flux `B ⊗ a + a ⊗ B + a ⊗ a` of a perturbation `a`
about a base `B`. -/
noncomputable def quadraticFlux (B a : D × ℝ → Fin 3 → ℝ) (i j : Fin 3) (p : D × ℝ) : ℝ :=
  B p i * a p j + a p i * B p j + a p i * a p j

/-- The change in the transport term when the base `B` is perturbed by `a`. -/
noncomputable def advectionIncrement (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (B a : D × ℝ → Fin 3 → ℝ) (p : D × ℝ) : Fin 3 → ℝ :=
  LinearWaveResidual.realTransport R Vr Vθ Vz B a p +
    LinearWaveResidual.realTransport R Vr Vθ Vz a B p +
    LinearWaveResidual.realTransport R Vr Vθ Vz a a p

/-- The cylindrical divergence of a momentum flux tensor, with the frame
rotation terms of the radial and angular rows. -/
noncomputable def conservativeFlux (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (J : Fin 3 → Fin 3 → D × ℝ → ℝ) (p : D × ℝ) : Fin 3 → ℝ :=
  ![along Vr (J 0 0) p + J 0 0 p / R p + along Vθ (J 1 0) p / R p +
      along Vz (J 2 0) p - J 1 1 p / R p,
    along Vr (J 0 1) p + 2 * J 0 1 p / R p + along Vθ (J 1 1) p / R p +
      along Vz (J 2 1) p,
    along Vr (J 0 2) p + J 0 2 p / R p + along Vθ (J 1 2) p / R p +
      along Vz (J 2 2) p]

/-- The conservative quadratic identity is derived before taking an average.
The two divergence errors display exactly which solenoidality is needed. -/
private theorem advectionIncrement_conservative (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    {B a : D × ℝ → Fin 3 → ℝ} {p : D × ℝ}
    (hB : ∀ i, DifferentiableAt ℝ (fun y ↦ B y i) p)
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) p) (i : Fin 3) :
    advectionIncrement R Vr Vθ Vz B a p i =
      conservativeFlux R Vr Vθ Vz (quadraticFlux B a) p i -
        realDivergence R Vr Vθ Vz B p * a p i -
        realDivergence R Vr Vθ Vz a p * (B p i + a p i) := by
  have hd (V : D × ℝ → D × ℝ) (j k : Fin 3) :
      along V (quadraticFlux B a j k) p =
        (along V (fun y ↦ B y j) p * a p k + B p j * along V (fun y ↦ a y k) p) +
        (along V (fun y ↦ a y j) p * B p k + a p j * along V (fun y ↦ B y k) p) +
        (along V (fun y ↦ a y j) p * a p k + a p j * along V (fun y ↦ a y k) p) := by
    unfold quadraticFlux
    rw [along_add V (((hB j).fun_mul (ha k)).fun_add ((ha j).fun_mul (hB k)))
        ((ha j).fun_mul (ha k)),
      along_add V ((hB j).fun_mul (ha k)) ((ha j).fun_mul (hB k)),
      LinearWaveResidual.along_mul_real V (hB j) (ha k),
      LinearWaveResidual.along_mul_real V (ha j) (hB k),
      LinearWaveResidual.along_mul_real V (ha j) (ha k)]
  fin_cases i <;>
    simp [advectionIncrement, LinearWaveResidual.realTransport,
        LinearWaveResidual.realAngularGenerator,
      conservativeFlux, realDivergence, hd, quadraticFlux] <;> ring

/-- Smoothness of the radius and graph directions on an open set with
nonvanishing radius. -/
structure Regular (U : Set D) (R : D → ℝ) (Vr Vz Vt : D → D) : Prop where
  /-- The coordinate domain is open. -/
  isOpen : IsOpen U
  /-- The lifted radius is smooth on the coordinate domain. -/
  radius_smooth : ContDiffOn ℝ ∞ R U
  /-- The lifted radius never vanishes on the coordinate domain. -/
  radius_ne : ∀ x ∈ U, R x ≠ 0
  /-- The radial vector field is smooth on the coordinate domain. -/
  radial_smooth : ContDiffOn ℝ ∞ Vr U
  /-- The axial vector field is smooth on the coordinate domain. -/
  axial_smooth : ContDiffOn ℝ ∞ Vz U
  /-- The temporal vector field is smooth on the coordinate domain. -/
  time_smooth : ContDiffOn ℝ ∞ Vt U

/-- The quadratic flux of smooth fields is smooth. -/
private theorem quadraticFlux_smooth {U : Set D} {B a : D × ℝ → Fin 3 → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) (liftDomain U))
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) (liftDomain U)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (quadraticFlux B a i j) (liftDomain U) :=
  (((hB i).mul (ha j)).add ((ha i).mul (hB j))).add ((ha i).mul (ha j))

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
private theorem avg_div (f : D × ℝ → ℝ) (a : D → ℝ) (x : D) :
    avg (fun p ↦ f p / a p.1) x = avg f x / a x := by cas

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
private theorem avg_const_mul (c : ℝ) (f : D × ℝ → ℝ) (x : D) :
    avg (fun p ↦ c * f p) x = c * avg f x := avg_mul_left (fun _ ↦ c) f x

/-- The conservative flux with the angular derivatives dropped. -/
noncomputable def meanConservativeFlux (R : D → ℝ) (Vr Vz : D → D)
    (J : Fin 3 → Fin 3 → D → ℝ) (x : D) : Fin 3 → ℝ :=
  ![along Vr (J 0 0) x + J 0 0 x / R x + along Vz (J 2 0) x - J 1 1 x / R x,
    along Vr (J 0 1) x + 2 * J 0 1 x / R x + along Vz (J 2 1) x,
    along Vr (J 0 2) x + J 0 2 x / R x + along Vz (J 2 2) x]

/-- The angular average of the conservative flux of a smooth periodic tensor
is the mean conservative flux of its average. -/
private theorem avg_conservativeFlux {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {J : Fin 3 → Fin 3 → D × ℝ → ℝ}
    (hJ : ∀ i j, ContDiffOn ℝ ∞ (J i j) (liftDomain U))
    (hp : ∀ i j, PeriodicOn U (J i j)) {x : D} (hx : x ∈ U) (i : Fin 3) :
    avg (fun p ↦ conservativeFlux (liftScalar R) (liftDirection Vr) angularDirection
      (liftDirection Vz) J p i) x =
      meanConservativeFlux R Vr Vz (fun i j ↦ avg (J i j)) x i := by
  have hJc j k := continuous_slice (hJ j k).continuousOn hx
  have hrc j k := continuous_slice
    (contDiffOn_along (liftDomain_open G.isOpen) (liftDirection_smooth G.radial_smooth)
        (hJ j k)).continuousOn hx
  have hzc j k := continuous_slice
    (contDiffOn_along (liftDomain_open G.isOpen) (liftDirection_smooth G.axial_smooth)
        (hJ j k)).continuousOn hx
  have hθc j k : Continuous (fun θ ↦ along angularDirection (J j k) (x, θ)) :=
    continuous_slice
      (contDiffOn_along (liftDomain_open G.isOpen) contDiffOn_const (hJ j k)).continuousOn hx
  have hr j k := (along_avg G.isOpen (hJ j k) Vr hx).symm
  have hz j k := (along_avg G.isOpen (hJ j k) Vz hx).symm
  have hθ j k := avg_theta_zero G.isOpen (hJ j k) (hp j k) hx
  have hcorec j (c : ℝ) : Continuous (fun θ ↦
      along (liftDirection Vr) (J 0 j) (x, θ) + c * J 0 j (x, θ) / R x +
        along angularDirection (J 1 j) (x, θ) / R x + along (liftDirection Vz) (J 2 j) (x, θ)) :=
    (((hrc 0 j).add ((continuous_const.mul (hJc 0 j)).div_const (R x))).add
      ((hθc 1 j).div_const (R x))).add (hzc 2 j)
  have hcore j (c : ℝ) : avg (fun p ↦
      along (liftDirection Vr) (J 0 j) p + c * J 0 j p / R p.1 +
        along angularDirection (J 1 j) p / R p.1 + along (liftDirection Vz) (J 2 j) p) x =
      along Vr (avg (J 0 j)) x + c * avg (J 0 j) x / R x + along Vz (avg (J 2 j)) x := by
    rw [avg_add (((hrc 0 j).add ((continuous_const.mul (hJc 0 j)).div_const (R x))).add
        ((hθc 1 j).div_const (R x))) (hzc 2 j),
      avg_add ((hrc 0 j).add ((continuous_const.mul (hJc 0 j)).div_const (R x)))
        ((hθc 1 j).div_const (R x)),
      avg_add (hrc 0 j) ((continuous_const.mul (hJc 0 j)).div_const (R x)),
      avg_div, avg_div, avg_const_mul, hr, hz, hθ]
    simp
  fin_cases i
  · have hs := avg_sub (x := x)
      (f := fun p ↦ along (liftDirection Vr) (J 0 0) p + 1 * J 0 0 p / R p.1 +
        along angularDirection (J 1 0) p / R p.1 + along (liftDirection Vz) (J 2 0) p)
      (g := fun p ↦ J 1 1 p / R p.1) (hcorec 0 1) ((hJc 1 1).div_const (R x))
    rw [hcore, avg_div] at hs
    simp only [conservativeFlux, meanConservativeFlux, liftScalar, one_mul] at hs ⊢
    exact hs
  · exact hcore 1 2
  · have h := hcore 2 1
    simp only [one_mul] at h
    exact h

/-- The cylindrical scalar Laplacian with the angular part dropped. -/
noncomputable def meanScalarLaplacian (R : D → ℝ) (Vr Vz : D → D) (f : D → ℝ) (x : D) : ℝ :=
  along Vr (along Vr f) x + (R x)⁻¹ * along Vr f x + along Vz (along Vz f) x

/-- The angular average of the scalar Laplacian of a smooth periodic field is
the mean Laplacian of its average. -/
private theorem avg_scalarLaplacian {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {f : D × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (liftDomain U)) (hp : PeriodicOn U f)
    {x : D} (hx : x ∈ U) :
    avg (cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection
        (liftDirection Vz) f) x =
      meanScalarLaplacian R Vr Vz (avg f) x := by
  have hVr := liftDirection_smooth G.radial_smooth
  have hVz := liftDirection_smooth G.axial_smooth
  have hr := contDiffOn_along (liftDomain_open G.isOpen) hVr hf
  have hz := contDiffOn_along (liftDomain_open G.isOpen) hVz hf
  have hθ : ContDiffOn ℝ ∞ (along angularDirection f) (liftDomain U) :=
    contDiffOn_along (liftDomain_open G.isOpen) contDiffOn_const hf
  have hrc := continuous_slice hr.continuousOn hx
  have hrrc := continuous_slice
    (contDiffOn_along (liftDomain_open G.isOpen) hVr hr).continuousOn hx
  have hzzc := continuous_slice
    (contDiffOn_along (liftDomain_open G.isOpen) hVz hz).continuousOn hx
  have hθθc : Continuous (fun θ ↦ along angularDirection (along angularDirection f) (x, θ)) :=
    continuous_slice
      (contDiffOn_along (liftDomain_open G.isOpen) contDiffOn_const hθ).continuousOn hx
  change avg (fun p ↦ along (liftDirection Vr) (along (liftDirection Vr) f) p +
    (R p.1)⁻¹ * along (liftDirection Vr) f p + (R p.1 ^ 2)⁻¹ *
      along angularDirection (along angularDirection f) p +
      along (liftDirection Vz) (along (liftDirection Vz) f) p) x = _
  rw [avg_add ((hrrc.add (hrc.const_mul ((R x)⁻¹))).add
      (hθθc.const_mul ((R x ^ 2)⁻¹))) hzzc,
    avg_add (hrrc.add (hrc.const_mul ((R x)⁻¹)))
      (hθθc.const_mul ((R x ^ 2)⁻¹)),
    avg_add hrrc (hrc.const_mul ((R x)⁻¹)),
    avg_mul_left (fun y ↦ (R y)⁻¹) _ x, avg_mul_left (fun y ↦ (R y ^ 2)⁻¹) _ x,
    avg_along_twice G.isOpen hf G.radial_smooth hx,
    avg_along_twice G.isOpen hf G.axial_smooth hx, avg_theta_zero G.isOpen hθ
        (hp.theta G.isOpen) hx,
    ← along_avg G.isOpen hf Vr hx]
  simp [meanScalarLaplacian]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
private theorem avg_neg (f : D × ℝ → ℝ) (x : D) : avg (fun p ↦ -f p) x = -avg f x := by cas

/-- The lifted scalar Laplacian of a smooth field is smooth. -/
private theorem Regular.scalarLaplacian_smooth {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {f : D × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (liftDomain U)) :
    ContDiffOn ℝ ∞
      (cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz) f)
      (liftDomain U) := by
  have hu := liftDomain_open G.isOpen
  have hVr := liftDirection_smooth G.radial_smooth
  have hVz := liftDirection_smooth G.axial_smooth
  have hr := contDiffOn_along hu hVr hf
  have hz := contDiffOn_along hu hVz hf
  have hθ : ContDiffOn ℝ ∞ (along angularDirection f) (liftDomain U) :=
    contDiffOn_along hu contDiffOn_const hf
  have hR := liftScalar_smooth G.radius_smooth
  have hRne : ∀ p ∈ liftDomain U, liftScalar R p ≠ 0 := fun p hp ↦ G.radius_ne p.1 hp.1
  exact (((contDiffOn_along hu hVr hr).add ((hR.inv hRne).smul hr)).add
    (((hR.pow 2).inv (fun p hp ↦ pow_ne_zero 2 (hRne p hp))).smul
      (contDiffOn_along hu contDiffOn_const hθ))).add (contDiffOn_along hu hVz hz)

/-- The lifted frame Laplacian of a smooth vector field is smooth. -/
private theorem Regular.frameLaplacian_smooth {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {a : D × ℝ → Fin 3 → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun p ↦ a p i) (liftDomain U)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p ↦ LinearWaveResidual.realFrameLaplacian (liftScalar R)
      (liftDirection Vr) angularDirection (liftDirection Vz) a p i) (liftDomain U) := by
  have hθ (j : Fin 3) : ContDiffOn ℝ ∞ (along angularDirection (fun p ↦ a p j)) (liftDomain U) :=
    contDiffOn_along (liftDomain_open G.isOpen) contDiffOn_const (ha j)
  have hj : ∀ j, ContDiffOn ℝ ∞ (fun p ↦ LinearWaveResidual.realAngularGenerator
      (fun k ↦ along angularDirection (fun y ↦ a y k) p) j) (liftDomain U) := by
    intro j
    fin_cases j
    · exact (hθ 1).neg
    · exact hθ 0
    · exact contDiffOn_const
  have hjj : ∀ j, ContDiffOn ℝ ∞ (fun p ↦ LinearWaveResidual.realAngularGenerator
      (LinearWaveResidual.realAngularGenerator (a p)) j) (liftDomain U) := by
    intro j
    fin_cases j
    · exact (ha 0).neg
    · exact (ha 1).neg
    · exact contDiffOn_const
  have hr := ((liftScalar_smooth G.radius_smooth).pow 2).inv
    (fun p hp ↦ pow_ne_zero 2 (G.radius_ne p.1 hp.1))
  exact (G.scalarLaplacian_smooth (ha i)).add
    (hr.mul (((hj i).const_smul (2 : ℝ)).add (hjj i)))

/-- The mean frame Laplacian: the mean scalar Laplacian plus the averaged
frame rotation term. -/
noncomputable def meanFrameLaplacian (R : D → ℝ) (Vr Vz : D → D)
    (a : D → Fin 3 → ℝ) (x : D) (i : Fin 3) : ℝ :=
  meanScalarLaplacian R Vr Vz (fun y ↦ a y i) x + (R x ^ 2)⁻¹ *
    LinearWaveResidual.realAngularGenerator (LinearWaveResidual.realAngularGenerator (a x)) i

/-- The angular average of the frame Laplacian of a smooth periodic field is
the mean frame Laplacian of its average. -/
private theorem avg_frameLaplacian {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {a : D × ℝ → Fin 3 → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun p ↦ a p i) (liftDomain U))
    (hp : ∀ i, PeriodicOn U (fun p ↦ a p i)) {x : D} (hx : x ∈ U) (i : Fin 3) :
    avg (fun p ↦ LinearWaveResidual.realFrameLaplacian (liftScalar R)
      (liftDirection Vr) angularDirection (liftDirection Vz) a p i) x =
      meanFrameLaplacian R Vr Vz (fun y j ↦ avg (fun p ↦ a p j) y) x i := by
  have hL j := continuous_slice (G.scalarLaplacian_smooth (ha j)).continuousOn hx
  have hθc j : Continuous (fun θ ↦ along angularDirection (fun p ↦ a p j) (x, θ)) :=
    continuous_slice
      (contDiffOn_along (liftDomain_open G.isOpen) contDiffOn_const (ha j)).continuousOn hx
  have hac j := continuous_slice (ha j).continuousOn hx
  have hθ j := avg_theta_zero G.isOpen (ha j) (hp j) hx
  have hLap j := avg_scalarLaplacian G (ha j) (hp j) hx
  fin_cases i
  · change avg (fun p ↦ cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection
      (liftDirection Vz) (fun y ↦ a y 0) p + (R p.1 ^ 2)⁻¹ *
        (2 * (-along angularDirection (fun y ↦ a y 1) p) + -a p 0)) x = _
    rw [avg_add (hL 0) ((((hθc 1).neg.const_mul 2).add (hac 0).neg).const_mul ((R x ^ 2)⁻¹)),
      avg_mul_left (fun y ↦ (R y ^ 2)⁻¹) _ x,
      avg_add ((hθc 1).neg.const_mul 2) (hac 0).neg,
      avg_const_mul, avg_neg, avg_neg, hθ, hLap]
    simp [meanFrameLaplacian, LinearWaveResidual.realAngularGenerator]
  · change avg (fun p ↦ cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection
      (liftDirection Vz) (fun y ↦ a y 1) p + (R p.1 ^ 2)⁻¹ *
        (2 * along angularDirection (fun y ↦ a y 0) p + -a p 1)) x = _
    rw [avg_add (hL 1) ((((hθc 0).const_mul 2).add (hac 1).neg).const_mul ((R x ^ 2)⁻¹)),
      avg_mul_left (fun y ↦ (R y ^ 2)⁻¹) _ x,
      avg_add ((hθc 0).const_mul 2) (hac 1).neg,
      avg_const_mul, avg_neg, hθ, hLap]
    simp [meanFrameLaplacian, LinearWaveResidual.realAngularGenerator]
  · simpa [LinearWaveResidual.realFrameLaplacian, meanFrameLaplacian,
      LinearWaveResidual.realAngularGenerator] using hLap 2

/-- The conservative flux of a smooth tensor is smooth. -/
private theorem Regular.conservativeFlux_smooth {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {J : Fin 3 → Fin 3 → D × ℝ → ℝ}
    (hJ : ∀ i j, ContDiffOn ℝ ∞ (J i j) (liftDomain U)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p ↦ conservativeFlux (liftScalar R) (liftDirection Vr)
      angularDirection (liftDirection Vz) J p i) (liftDomain U) := by
  have hr j k := contDiffOn_along (liftDomain_open G.isOpen)
      (liftDirection_smooth G.radial_smooth) (hJ j k)
  have hz j k := contDiffOn_along (liftDomain_open G.isOpen)
      (liftDirection_smooth G.axial_smooth) (hJ j k)
  have hθ j k : ContDiffOn ℝ ∞ (along angularDirection (J j k)) (liftDomain U) :=
    contDiffOn_along (liftDomain_open G.isOpen) contDiffOn_const (hJ j k)
  have hR := liftScalar_smooth G.radius_smooth
  have hn : ∀ p ∈ liftDomain U, liftScalar R p ≠ 0 := fun p hp ↦ G.radius_ne p.1 hp.1
  fin_cases i
  · exact ((((hr 0 0).add ((hJ 0 0).div hR hn)).add ((hθ 1 0).div hR hn)).add
      (hz 2 0)).sub ((hJ 1 1).div hR hn)
  · exact (((hr 0 1).add (((hJ 0 1).const_smul (2 : ℝ)).div hR hn)).add
      ((hθ 1 1).div hR hn)).add (hz 2 1)
  · exact (((hr 0 2).add ((hJ 0 2).div hR hn)).add ((hθ 1 2).div hR hn)).add (hz 2 2)

/-- The cylindrical gradient of a lifted scalar. -/
noncomputable def realGradient (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (p : D × ℝ → ℝ) (x : D × ℝ) : Fin 3 → ℝ :=
  ![along Vr p x, (R x)⁻¹ * along Vθ p x, along Vz p x]

/-- The gradient of an angle-independent scalar. -/
noncomputable def meanGradient (Vr Vz : D → D) (p : D → ℝ) (x : D) : Fin 3 → ℝ :=
  ![along Vr p x, 0, along Vz p x]

/-- The cylindrical gradient of a smooth scalar is smooth. -/
private theorem Regular.gradient_smooth {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {p : D × ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ p (liftDomain U)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x ↦ realGradient (liftScalar R) (liftDirection Vr)
      angularDirection (liftDirection Vz) p x i) (liftDomain U) := by
  fin_cases i
  · exact contDiffOn_along (liftDomain_open G.isOpen) (liftDirection_smooth G.radial_smooth) hp
  · exact ((liftScalar_smooth G.radius_smooth).inv
      (fun x hx ↦ G.radius_ne x.1 hx.1)).mul
        (contDiffOn_along (liftDomain_open G.isOpen) contDiffOn_const hp)
  · exact contDiffOn_along (liftDomain_open G.isOpen) (liftDirection_smooth G.axial_smooth) hp

/-- The angular average of the gradient of a smooth periodic scalar is the
mean gradient of its average. -/
private theorem avg_gradient {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) {p : D × ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ p (liftDomain U)) (hper : PeriodicOn U p)
    {x : D} (hx : x ∈ U) (i : Fin 3) :
    avg (fun y ↦ realGradient (liftScalar R) (liftDirection Vr) angularDirection
      (liftDirection Vz) p y i) x = meanGradient Vr Vz (avg p) x i := by
  fin_cases i
  · exact (along_avg G.isOpen hp Vr hx).symm
  · change avg (fun y ↦ (R y.1)⁻¹ * along angularDirection p y) x = 0
    rw [avg_mul_left (fun y ↦ (R y)⁻¹) _ x, avg_theta_zero G.isOpen hp hper hx, mul_zero]
  · exact (along_avg G.isOpen hp Vz hx).symm

/-- The real form of `nonlinearResidual`. -/
noncomputable def realNonlinearResidual (ε : ℝ) (R : D × ℝ → ℝ)
    (Vr Vθ Vz Vt : D × ℝ → D × ℝ) (B a : D × ℝ → Fin 3 → ℝ)
    (p : D × ℝ → ℝ) (x : D × ℝ) : Fin 3 → ℝ :=
  LinearWaveResidual.realComponentLinearResidual ε R Vr Vθ Vz Vt B a p x +
    LinearWaveResidual.realTransport R Vr Vθ Vz a a x

/-- On real inputs the complex nonlinear residual has real part equal to the
real nonlinear residual. -/
private theorem nonlinearResidual_realLift {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) (ε : ℝ) {B a : D × ℝ → Fin 3 → ℝ} {p : D × ℝ → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) (liftDomain U))
    (hp : ContDiffOn ℝ ∞ p (liftDomain U)) {x : D × ℝ} (hx : x ∈ liftDomain U) (i : Fin 3) :
    (nonlinearResidual ε (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz)
      (liftDirection Vt) (LinearWaveResidual.realLift B) (LinearWaveResidual.realLift a)
      (fun y ↦ (p y : ℂ)) x i).re =
      realNonlinearResidual ε (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz)
        (liftDirection Vt) B a p x i := by
  have ho := liftDomain_open G.isOpen
  have haC j : ContDiffOn ℝ ∞ (fun y ↦ (a y j : ℂ)) (liftDomain U) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ha j)
  have hpC : ContDiffOn ℝ ∞ (fun y ↦ (p y : ℂ)) (liftDomain U) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hp
  have hl := congrFun (LinearWaveResidual.realMap_linearResidual Complex.reCLM ε (liftScalar R)
    (liftDirection Vt) (B := B) (a := LinearWaveResidual.realLift a) (p := fun y ↦ (p y : ℂ))
    (Vθ := angularDirection)
    ho (liftDirection_smooth G.radial_smooth) contDiffOn_const (liftDirection_smooth G.axial_smooth)
    haC ((hpC.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) hx) i
  have ht := WaveInteractionBounds.transport_realLift (liftScalar R) (liftDirection Vr)
    angularDirection (liftDirection Vz) a a x i
  simp only [nonlinearResidual, Pi.add_apply, Complex.add_re, ht, Complex.ofReal_re,
    realNonlinearResidual]
  congr 1

/-- On an open set where base and perturbation are smooth and divergence free, the real
nonlinear residual is in conservative form. -/
private theorem realNonlinearResidual_eqOn {W : Set (D × ℝ)} (hW : IsOpen W) (ε : ℝ) (R : D × ℝ → ℝ)
    (Vr Vθ Vz Vt : D × ℝ → D × ℝ) {B a : D × ℝ → Fin 3 → ℝ} (p : D × ℝ → ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) W) (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) W)
    (hBd : ∀ y ∈ W, realDivergence R Vr Vθ Vz B y = 0)
    (had : ∀ y ∈ W, realDivergence R Vr Vθ Vz a y = 0) (i : Fin 3) :
    EqOn (fun x ↦ realNonlinearResidual ε R Vr Vθ Vz Vt B a p x i)
      (fun x ↦ along Vt (fun y ↦ a y i) x + conservativeFlux R Vr Vθ Vz (quadraticFlux B a) x i +
        realGradient R Vr Vθ Vz p x i -
        ε * LinearWaveResidual.realFrameLaplacian R Vr Vθ Vz a x i) W := by
  intro x hx
  have h := advectionIncrement_conservative R Vr Vθ Vz
    (fun j ↦ ((hB j).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    (fun j ↦ ((ha j).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i
  rw [hBd x hx, had x hx, zero_mul, zero_mul, sub_zero, sub_zero] at h
  simp only [realNonlinearResidual, LinearWaveResidual.realComponentLinearResidual, ← h,
    advectionIncrement, realGradient, Pi.add_apply]
  ring

/-- The mean momentum expression of Proposition 8.1: time derivative, flux
divergence, pressure gradient and viscous term. -/
noncomputable def meanExpression (ε : ℝ) (R : D → ℝ) (Vr Vz Vt : D → D)
    (a : D → Fin 3 → ℝ) (p : D → ℝ) (J : Fin 3 → Fin 3 → D → ℝ)
    (x : D) (i : Fin 3) : ℝ :=
  along Vt (fun y ↦ a y i) x + meanConservativeFlux R Vr Vz J x i +
    meanGradient Vr Vz p x i - ε * meanFrameLaplacian R Vr Vz a x i

/-- Reynolds averaging for the full real lifted nonlinear residual. -/
private theorem avg_realNonlinearResidual {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
    (G : Regular U R Vr Vz Vt) (ε : ℝ) {B a : D × ℝ → Fin 3 → ℝ} {p : D × ℝ → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) (liftDomain U))
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) (liftDomain U))
    (hp : ContDiffOn ℝ ∞ p (liftDomain U))
    (hBper : ∀ i, PeriodicOn U (fun y ↦ B y i))
    (haper : ∀ i, PeriodicOn U (fun y ↦ a y i)) (hpper : PeriodicOn U p)
    (hBd : ∀ y ∈ liftDomain U, realDivergence (liftScalar R) (liftDirection Vr)
      angularDirection (liftDirection Vz) B y = 0)
    (had : ∀ y ∈ liftDomain U, realDivergence (liftScalar R) (liftDirection Vr)
      angularDirection (liftDirection Vz) a y = 0)
    {x : D} (hx : x ∈ U) (i : Fin 3) :
    avg (fun y ↦ realNonlinearResidual ε (liftScalar R) (liftDirection Vr) angularDirection
      (liftDirection Vz) (liftDirection Vt) B a p y i) x =
      meanExpression ε R Vr Vz Vt (fun y j ↦ avg (fun p ↦ a p j) y) (avg p)
        (fun j k ↦ avg (quadraticFlux B a j k)) x i := by
  have hu := liftDomain_open G.isOpen
  have hJ j k := quadraticFlux_smooth hB ha j k
  have hJper j k : PeriodicOn U (quadraticFlux B a j k) :=
    (((hBper j).mul (haper k)).add ((haper j).mul (hBper k))).add ((haper j).mul (haper k))
  have hc := continuous_slice (G.conservativeFlux_smooth hJ i).continuousOn hx
  have ht := continuous_slice
    (contDiffOn_along hu (liftDirection_smooth G.time_smooth) (ha i)).continuousOn hx
  have hg := continuous_slice (G.gradient_smooth hp i).continuousOn hx
  have hl := continuous_slice (G.frameLaplacian_smooth ha i).continuousOn hx
  have he := realNonlinearResidual_eqOn hu ε (liftScalar R) (liftDirection Vr) angularDirection
    (liftDirection Vz) (liftDirection Vt) p hB ha hBd had i
  rw [avg_congr he hx, avg_sub ((ht.add hc).add hg) (hl.const_mul ε),
    avg_add (ht.add hc) hg, avg_add ht hc, avg_const_mul,
    avg_conservativeFlux G hJ hJper hx, avg_gradient G hp hpper hx,
    avg_frameLaplacian G ha haper hx, ← along_avg G.isOpen (ha i) Vt hx]
  rfl

/-- The graph radial derivative is differentiation along `radialVector`. -/
theorem dr_eq_along (o : MeanIncrementBounds.Operators D) (f : MeanIncrementBounds.Field D)
    (n : ℕ) (x : D) : o.dr f n x = along (radialVector o n) (f n) x := by
  simp only [MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative,
    radialVector, along, map_add, map_smul, smul_eq_mul]
  ring

/-- The graph axial derivative is differentiation along `axialVector`. -/
theorem dz_eq_along (o : MeanIncrementBounds.Operators D) (f : MeanIncrementBounds.Field D)
    (n : ℕ) (x : D) : o.dz f n x = along (axialVector o n) (f n) x := by
  simp only [MeanIncrementBounds.Operators.dz, axialVector, along, map_smul, smul_eq_mul]

/-- The graph time derivative is differentiation along `temporalVector`. -/
theorem time_eq_along (o : MeanIncrementBounds.Operators D) (f : MeanIncrementBounds.Field D)
    (n : ℕ) (x : D) : o.time f n x = along (temporalVector o n) (f n) x := by
  simp only [MeanIncrementBounds.Operators.time, MeanIncrementBounds.Operators.fastTime,
    MeanIncrementBounds.Operators.slowTime, temporalVector, along, map_sub, map_smul,
    Pi.add_apply, smul_eq_mul]
  ring

/-- The radial divergence operator in terms of `radialVector`. -/
private theorem radialDiv_eq (o : MeanIncrementBounds.Operators D) (c : ℝ)
    (f : MeanIncrementBounds.Field D) (n : ℕ) (x : D) :
    o.radialDiv c f n x = along (radialVector o n) (f n) x + c * f n x / o.radius x := by
  simp only [MeanIncrementBounds.Operators.radialDiv, dr_eq_along, Pi.add_apply,
    Pi.smul_apply, Pi.mul_apply, MeanIncrementBounds.Operators.invRadius, smul_eq_mul]
  ring

/-- The viscous operator in terms of the mean scalar Laplacian. -/
private theorem viscosity_eq (o : MeanIncrementBounds.Operators D) (c : ℝ)
    (f : MeanIncrementBounds.Field D) (n : ℕ) (x : D) :
    o.viscosity c f n x = o.epsilon n *
      (meanScalarLaplacian o.radius (radialVector o n) (axialVector o n) (f n) x -
        c * (o.radius x ^ 2)⁻¹ * f n x) := by
  have hr : (fun y ↦ o.dr f n y) = along (radialVector o n) (f n) := funext (dr_eq_along o f n)
  have hz : (fun y ↦ o.dz f n y) = along (axialVector o n) (f n) := funext (dz_eq_along o f n)
  simp only [MeanIncrementBounds.Operators.viscosity, dr_eq_along, dz_eq_along,
    MeanIncrementBounds.Operators.invRadius, hr, hz, meanScalarLaplacian]
  ring

/-- A mean triple as a frame vector field at band `n`. -/
noncomputable def tripleVector (m : MeanIncrementBounds.Triple D) (n : ℕ) (x : D) : Fin 3 → ℝ :=
  ![m.radial n x, m.angular n x, m.axial n x]

/-- The base velocity lifted to the strip. -/
noncomputable def baseLift (c : CorrectionState.Context D) (n : ℕ) (p : D × ℝ) : Fin 3 → ℝ :=
  tripleVector c.base n p.1

/-- The mean plus oscillation perturbation on the strip. -/
noncomputable def perturbation (u : CorrectionState.State D) (n : ℕ) (p : D × ℝ) : Fin 3 → ℝ :=
  tripleVector u.mean n p.1 + u.oscillation n p

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The total velocity is base plus perturbation. -/
theorem totalVelocity_eq (c : CorrectionState.Context D) (u : CorrectionState.State D) (n : ℕ) :
    u.totalVelocity c n = fun p ↦ baseLift c n p + perturbation u n p := by
  funext p i
  fin_cases i <;> simp [CorrectionState.State.totalVelocity, baseLift, perturbation, tripleVector,
    Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The components of a smooth mean triple are smooth. -/
theorem tripleVector_smooth {U : Set D} {m : MeanIncrementBounds.Triple D}
    (hm : MeanIncrementBounds.SmoothTriple U m) (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x ↦ tripleVector m n x i) U := by
  fin_cases i
  · exact hm.radial n
  · exact hm.angular n
  · exact hm.axial n

/-- Primitive hypotheses on the state: smoothness, periodicity, zero
angular mean of the oscillation and divergence-free base and total
velocity. The mean momentum identity is derived from them. -/
structure MeanHypotheses (U : Set D) (c : CorrectionState.Context D)
    (u : CorrectionState.State D) : Prop where
  /-- The coordinate domain is open. -/
  isOpen : IsOpen U
  /-- The operator radius is smooth on the coordinate domain. -/
  radius_smooth : ContDiffOn ℝ ∞ c.operators.radius U
  /-- The operator radius is nonzero on the coordinate domain. -/
  radius_ne : ∀ x ∈ U, c.operators.radius x ≠ 0
  /-- The radial operator profile is smooth on the coordinate domain. -/
  profile_smooth : ContDiffOn ℝ ∞ c.operators.radialProfile U
  /-- The three base coefficients are smooth on the coordinate domain. -/
  base_smooth : MeanIncrementBounds.SmoothTriple U c.base
  /-- The three mean coefficients are smooth on the coordinate domain. -/
  mean_smooth : MeanIncrementBounds.SmoothTriple U u.mean
  /-- The mean pressure in every band is smooth on the coordinate domain. -/
  pressure_smooth : MeanIncrementBounds.SmoothOn U u.pressure
  /-- Every velocity oscillation is smooth on the lifted domain. -/
  oscillation_smooth : ∀ n i, ContDiffOn ℝ ∞ (fun p ↦ u.oscillation n p i) (liftDomain U)
  /-- Every pressure oscillation is smooth on the lifted domain. -/
  oscillatoryPressure_smooth : ∀ n, ContDiffOn ℝ ∞ (u.oscillatoryPressure n) (liftDomain U)
  /-- Every velocity oscillation is periodic in the angular variable. -/
  oscillation_periodic : ∀ n i, PeriodicOn U (fun p ↦ u.oscillation n p i)
  /-- Every pressure oscillation is periodic in the angular variable. -/
  oscillatoryPressure_periodic : ∀ n, PeriodicOn U (u.oscillatoryPressure n)
  /-- Every velocity oscillation has zero angular average. -/
  oscillation_mean_zero : ∀ n x, x ∈ U → ∀ i,
    CorrectionState.angularAverage (fun k p ↦ u.oscillation k p i) n x = 0
  /-- Every pressure oscillation has zero angular average. -/
  oscillatoryPressure_mean_zero : ∀ n x, x ∈ U →
      CorrectionState.angularAverage u.oscillatoryPressure n x = 0
  /-- The lifted base velocity is divergence-free in the physical directions. -/
  base_divergence : ∀ n p, p ∈ liftDomain U → realDivergence
    (liftScalar c.operators.radius) (radialDirection c n) angularDirection (axialDirection c n)
      (baseLift c n) p = 0
  /-- The total lifted velocity is divergence-free in the physical directions. -/
  total_divergence : ∀ n p, p ∈ liftDomain U → realDivergence
    (liftScalar c.operators.radius) (radialDirection c n) angularDirection (axialDirection c n)
      (u.totalVelocity c n) p = 0
  /-- Each base-error component is continuous in the angular variable. -/
  base_error_continuous : ∀ n x, x ∈ U → ∀ i, Continuous (fun θ : ℝ ↦ u.errors.base n (x, θ) i)
  /-- Each excluded total-error component is continuous in angle. -/
  excluded_continuous : ∀ n x, x ∈ U → ∀ i, Continuous (fun θ : ℝ ↦ u.errors.total n (x, θ) i)

/-- The state hypotheses give the regularity of the graph directions. -/
theorem MeanHypotheses.regular {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) :
    Regular U c.operators.radius (radialVector c.operators n) (axialVector c.operators n)
      (temporalVector c.operators n) where
  isOpen := H.isOpen
  radius_smooth := H.radius_smooth
  radius_ne := H.radius_ne
  radial_smooth := contDiffOn_const.add
    ((H.profile_smooth.const_smul (c.operators.radialFrequency n)).smul contDiffOn_const)
  axial_smooth := contDiffOn_const
  time_smooth := contDiffOn_const

private theorem MeanHypotheses.baseLift_smooth {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p ↦ baseLift c n p i) (liftDomain U) :=
  liftScalar_smooth (tripleVector_smooth H.base_smooth n i)

private theorem MeanHypotheses.perturbation_smooth {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p ↦ perturbation u n p i) (liftDomain U) :=
  (liftScalar_smooth (tripleVector_smooth H.mean_smooth n i)).add (H.oscillation_smooth n i)

private theorem MeanHypotheses.pressureIncrement_smooth {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) :
    ContDiffOn ℝ ∞ (u.totalPressureIncrement n) (liftDomain U) :=
  (liftScalar_smooth (H.pressure_smooth n)).add (H.oscillatoryPressure_smooth n)

/-- The cylindrical divergence is additive. -/
theorem realDivergence_add (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    {a b : D × ℝ → Fin 3 → ℝ} {p : D × ℝ}
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) p)
    (hb : ∀ i, DifferentiableAt ℝ (fun y ↦ b y i) p) :
    realDivergence R Vr Vθ Vz (fun y ↦ a y + b y) p =
      realDivergence R Vr Vθ Vz a p + realDivergence R Vr Vθ Vz b p := by
  simp only [realDivergence, Pi.add_apply, along_add _ (ha 0) (hb 0),
    along_add _ (ha 1) (hb 1), along_add _ (ha 2) (hb 2)]
  ring

/-- The perturbation is divergence free. -/
private theorem MeanHypotheses.perturbation_divergence {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {p : D × ℝ} (hp : p ∈ liftDomain U) :
    realDivergence (liftScalar c.operators.radius) (radialDirection c n) angularDirection
      (axialDirection c n) (perturbation u n) p = 0 := by
  have hd := H.total_divergence n p hp
  rw [totalVelocity_eq, realDivergence_add _ _ _ _
    (fun i ↦ ((H.baseLift_smooth n i).contDiffAt
        ((liftDomain_open H.isOpen).mem_nhds hp)).differentiableAt (by simp))
    (fun i ↦ ((H.perturbation_smooth n i).contDiffAt
        ((liftDomain_open H.isOpen).mem_nhds hp)).differentiableAt (by simp)),
    H.base_divergence n p hp, zero_add] at hd
  exact hd

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
private theorem periodic_lift (U : Set D) (f : D → ℝ) : PeriodicOn U (liftScalar f) :=
  fun _ _ _ ↦ rfl

private theorem MeanHypotheses.perturbation_periodic {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) (i : Fin 3) : PeriodicOn U (fun p ↦ perturbation u n p i) :=
  (periodic_lift U (fun x ↦ tripleVector u.mean n x i)).add (H.oscillation_periodic n i)

private theorem MeanHypotheses.pressureIncrement_periodic {U : Set D}
    {c : CorrectionState.Context D} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) : PeriodicOn U (u.totalPressureIncrement n) :=
  (periodic_lift U (u.pressure n)).add (H.oscillatoryPressure_periodic n)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- An angle-independent field plus a zero-mean field averages to the former. -/
private theorem avg_affine (a : D → ℝ) {f : D × ℝ → ℝ} {x : D}
    (hf : Continuous (fun θ : ℝ ↦ f (x, θ))) (hz : avg f x = 0) :
    avg (fun p ↦ a p.1 + f p) x = a x := by
  rw [avg_add (continuous_const : Continuous (fun _ : ℝ ↦ a x)) hf,
    show (fun p : D × ℝ ↦ a p.1) = liftScalar a from rfl,
    avg_lift, hz, add_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The average of a product of two such affine fields is the product of the
means plus the average of the product of the fluctuations. -/
private theorem avg_affine_product (a b : D → ℝ) {f g : D × ℝ → ℝ} {x : D}
    (hf : Continuous (fun θ : ℝ ↦ f (x, θ))) (hg : Continuous (fun θ : ℝ ↦ g (x, θ)))
    (hf0 : avg f x = 0) (hg0 : avg g x = 0) :
    avg (fun p ↦ (a p.1 + f p) * (b p.1 + g p)) x = a x * b x + avg (fun p ↦ f p * g p) x := by
  have he : (fun p : D × ℝ ↦ (a p.1 + f p) * (b p.1 + g p)) =
      (fun p ↦ a p.1 * b p.1 + a p.1 * g p + b p.1 * f p + f p * g p) := by grind
  have hab : Continuous (fun _ : ℝ ↦ a x * b x) := continuous_const
  have habavg : avg (fun p : D × ℝ ↦ a p.1 * b p.1) x = a x * b x :=
    congrFun (avg_lift (fun y ↦ a y * b y)) x
  rw [he, avg_add ((hab.add (hg.const_mul (a x))).add
      (hf.const_mul (b x))) (hf.mul hg),
    avg_add (hab.add (hg.const_mul (a x))) (hf.const_mul (b x)),
    avg_add hab (hg.const_mul (a x)),
    habavg,
    avg_mul_left a g x, avg_mul_left b f x, hf0, hg0]
  ring

/-- The angular mean of the perturbation is the mean triple. -/
private theorem MeanHypotheses.avg_perturbation {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {x : D} (hx : x ∈ U) (i : Fin 3) :
    avg (fun p ↦ perturbation u n p i) x = tripleVector u.mean n x i := by
  exact avg_affine (fun y ↦ tripleVector u.mean n y i) (f := fun p ↦ u.oscillation n p i)
    (x := x) (continuous_slice (H.oscillation_smooth n i).continuousOn hx)
    (H.oscillation_mean_zero n x hx i)

/-- The angular mean of the pressure increment is the mean pressure. -/
private theorem MeanHypotheses.avg_pressureIncrement {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {x : D} (hx : x ∈ U) :
    avg (u.totalPressureIncrement n) x = u.pressure n x := by
  exact avg_affine (u.pressure n) (f := u.oscillatoryPressure n) (x := x)
    (continuous_slice (H.oscillatoryPressure_smooth n).continuousOn hx)
    (H.oscillatoryPressure_mean_zero n x hx)

/-- The averaged momentum flux: base-mean cross terms, mean square and
covariance. -/
noncomputable def stateFlux (c : CorrectionState.Context D) (u : CorrectionState.State D)
    (i j : Fin 3) (n : ℕ) (x : D) : ℝ :=
  tripleVector c.base n x i * tripleVector u.mean n x j +
    tripleVector u.mean n x i * tripleVector c.base n x j +
    tripleVector u.mean n x i * tripleVector u.mean n x j + u.covariance i j n x

/-- The angular mean of the quadratic flux is `stateFlux`. -/
private theorem MeanHypotheses.avg_quadraticFlux {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {x : D} (hx : x ∈ U) (i j : Fin 3) :
    avg (quadraticFlux (baseLift c n) (perturbation u n) i j) x = stateFlux c u i j n x := by
  have hac k := continuous_slice (H.perturbation_smooth n k).continuousOn hx
  have hoc k := continuous_slice (H.oscillation_smooth n k).continuousOn hx
  have hprod : avg (fun p ↦ perturbation u n p i * perturbation u n p j) x =
      tripleVector u.mean n x i * tripleVector u.mean n x j + u.covariance i j n x :=
    avg_affine_product (fun y ↦ tripleVector u.mean n y i) (fun y ↦ tripleVector u.mean n y j)
      (f := fun p ↦ u.oscillation n p i) (g := fun p ↦ u.oscillation n p j) (x := x)
          (hoc i) (hoc j)
      (H.oscillation_mean_zero n x hx i) (H.oscillation_mean_zero n x hx j)
  change avg (fun p ↦ tripleVector c.base n p.1 i * perturbation u n p j +
      perturbation u n p i * tripleVector c.base n p.1 j +
      perturbation u n p i * perturbation u n p j) x = _
  rw [avg_add (((hac j).const_mul (tripleVector c.base n x i)).add
      ((hac i).mul (continuous_const : Continuous (fun _ : ℝ ↦ tripleVector c.base n x j))))
      ((hac i).mul (hac j)),
    avg_add ((hac j).const_mul (tripleVector c.base n x i))
      ((hac i).mul (continuous_const : Continuous (fun _ : ℝ ↦ tripleVector c.base n x j))),
    avg_mul_left (fun y ↦ tripleVector c.base n y i) _ x,
    avg_mul_right _ (fun y ↦ tripleVector c.base n y j) x,
    H.avg_perturbation n hx i, H.avg_perturbation n hx j, hprod]
  simp only [stateFlux]
  ring

/-- Under the mean hypotheses, each covariance entry `u.covariance i j` is smooth on `U`. -/
theorem MeanHypotheses.covariance_smooth {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (i j : Fin 3) : MeanIncrementBounds.SmoothOn U
        (u.covariance i j) := by
  intro n
  exact avg_smooth H.isOpen ((H.oscillation_smooth n i).mul (H.oscillation_smooth n j))

/-- The averaged flux is smooth. -/
private theorem MeanHypotheses.stateFlux_smooth {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (i j : Fin 3) : MeanIncrementBounds.SmoothOn U
        (stateFlux c u i j) := by
  intro n
  have hb k := tripleVector_smooth H.base_smooth n k
  have hm k := tripleVector_smooth H.mean_smooth n k
  exact ((((hb i).mul (hm j)).add ((hm i).mul (hb j))).add ((hm i).mul (hm j))).add
    (H.covariance_smooth i j n)

/-- The mean expression depends only on values on an open set. -/
private theorem meanExpression_congr {U : Set D} (hU : IsOpen U) (ε : ℝ) (R : D → ℝ)
    (Vr Vz Vt : D → D) {a b : D → Fin 3 → ℝ} {p q : D → ℝ}
    {J K : Fin 3 → Fin 3 → D → ℝ}
    (hab : ∀ i, EqOn (fun x ↦ a x i) (fun x ↦ b x i) U)
    (hpq : EqOn p q U) (hJK : ∀ i j, EqOn (J i j) (K i j) U)
    {x : D} (hx : x ∈ U) (i : Fin 3) :
    meanExpression ε R Vr Vz Vt a p J x i = meanExpression ε R Vr Vz Vt b q K x i := by
  have hd (V : D → D) (j : Fin 3) := along_congr hU (hab j) hx (V := V)
  have hdd (V : D → D) (j : Fin 3) :
      along V (along V (fun y ↦ a y j)) x = along V (along V (fun y ↦ b y j)) x :=
    along_congr hU (fun y hy ↦ along_congr hU (hab j) hy) hx
  have hj (V : D → D) (j k : Fin 3) := along_congr hU (hJK j k) hx (V := V)
  have hp (V : D → D) := along_congr hU hpq hx (V := V)
  have hv (j : Fin 3) := hab j hx
  have hjv (j k : Fin 3) := hJK j k hx
  fin_cases i <;>
    simp [meanExpression, meanConservativeFlux, meanGradient, meanFrameLaplacian,
      meanScalarLaplacian, LinearWaveResidual.realAngularGenerator, hd, hdd, hj, hp, hv, hjv]

open MeanIncrementBounds (radialRadial radialAngular axialRadial axialAxial thetaRadial
  thetaAxial) in
/-- The mean expression of the state plus the virtual divergence is the
reduced mean residual. -/
private theorem meanExpression_state {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {x : D} (hx : x ∈ U) (i : Fin 3) :
    meanExpression (c.operators.epsilon n) c.operators.radius (radialVector c.operators n)
      (axialVector c.operators n) (temporalVector c.operators n) (tripleVector u.mean n)
      (u.pressure n) (fun j k ↦ stateFlux c u j k n) x i + virtualDivergence c n (x, 0) i =
        u.reducedMeanResidual c n x i := by
  have h00 : stateFlux c u 0 0 = radialRadial c.base u.mean + u.covariance 0 0 := by
    funext n x
    simp [stateFlux, tripleVector, radialRadial]
    ring
  have h11 : stateFlux c u 1 1 n x = radialAngular c.base u.mean n x + u.covariance 1 1 n x := by
    simp [stateFlux, tripleVector, radialAngular]
    ring
  have h20 : stateFlux c u 2 0 = axialRadial c.base u.mean + u.covariance 2 0 := by
    funext n x
    simp [stateFlux, tripleVector, axialRadial]
    ring
  have h21 : stateFlux c u 2 1 = thetaAxial c.base u.mean + u.covariance 2 1 := by
    funext n x
    simp [stateFlux, tripleVector, thetaAxial]
    ring
  have h22 : stateFlux c u 2 2 = axialAxial c.base u.mean + u.covariance 2 2 := by
    funext n x
    simp [stateFlux, tripleVector, axialAxial]
    ring
  have h01 : stateFlux c u 0 1 = thetaRadial c.base u.mean + u.covariance 0 1 := rfl
  have h02 : stateFlux c u 0 2 = axialRadial c.base u.mean + u.covariance 0 2 := rfl
  have hz := c.operators.dz_add H.isOpen (H.stateFlux_smooth 2 2) H.pressure_smooth n hx
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, CorrectionState.State.reducedMeanResidual,
      CorrectionState.State.radialResidual, CorrectionState.State.gr, MeanIncrementBounds.gr,
      neg_sub, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Matrix.cons_val_zero]
    rw [← h00, ← h20, ← h11]
    simp [time_eq_along, radialDiv_eq, dz_eq_along, viscosity_eq, dr_eq_along,
      meanExpression, meanConservativeFlux, meanGradient, meanFrameLaplacian, tripleVector,
      virtualDivergence, LinearWaveResidual.realAngularGenerator,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      MeanIncrementBounds.Operators.invRadius]
    ring
  · simp only [Fin.mk_one, Fin.isValue, CorrectionState.State.reducedMeanResidual,
      CorrectionState.State.thetaResidual, MeanIncrementBounds.thetaResidual, Pi.sub_apply,
      Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← h01, ← h21]
    simp [time_eq_along, radialDiv_eq, dz_eq_along, viscosity_eq,
      meanExpression, meanConservativeFlux, meanGradient, meanFrameLaplacian, tripleVector,
      virtualDivergence, LinearWaveResidual.realAngularGenerator,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, CorrectionState.State.reducedMeanResidual,
      CorrectionState.State.axialResidual, MeanIncrementBounds.axialResidual, Pi.sub_apply,
      Pi.add_apply, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
      Matrix.head_cons]
    rw [← h02, ← h22, hz]
    simp [time_eq_along, radialDiv_eq, dz_eq_along, viscosity_eq,
      meanExpression, meanConservativeFlux, meanGradient, meanFrameLaplacian, tripleVector,
      virtualDivergence, LinearWaveResidual.realAngularGenerator,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, mul_zero, sub_zero, add_zero]
    ring

/-- The real part of the nonlinear residual of the state at band `n`. -/
noncomputable def nonlinearField (c : CorrectionState.Context D) (u : CorrectionState.State D) :
    CorrectionState.Oscillation D := fun n p i ↦
  (nonlinearResidual (c.operators.epsilon n) (liftScalar c.operators.radius)
    (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
    (complexBase c n) (complexPerturbation u n) (complexPressure u n) p i).re

/-- The nonlinear field equals the real nonlinear residual on the strip. -/
private theorem MeanHypotheses.nonlinearField_eq_real {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {p : D × ℝ} (hp : p ∈ liftDomain U) (i : Fin 3) :
    nonlinearField c u n p i =
      realNonlinearResidual (c.operators.epsilon n) (liftScalar c.operators.radius)
        (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
        (baseLift c n) (perturbation u n) (u.totalPressureIncrement n) p i := by
  unfold nonlinearField
  have hb : complexBase c n = LinearWaveResidual.realLift (baseLift c n) := by
    funext p i
    fin_cases i <;> rfl
  have hu : complexPerturbation u n = LinearWaveResidual.realLift (perturbation u n) := by
    funext p i
    fin_cases i <;> rfl
  rw [hb, hu]
  exact nonlinearResidual_realLift (H.regular n) _ (H.perturbation_smooth n)
    (H.pressureIncrement_smooth n) hp i

/-- The nonlinear field is continuous in the angle. -/
private theorem MeanHypotheses.nonlinearField_continuous {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {x : D} (hx : x ∈ U) (i : Fin 3) :
    Continuous (fun θ : ℝ ↦ nonlinearField c u n (x, θ) i) := by
  let G := H.regular n
  have hJ := quadraticFlux_smooth (H.baseLift_smooth n) (H.perturbation_smooth n)
  have hc := continuous_slice (G.conservativeFlux_smooth hJ i).continuousOn hx
  have ht := continuous_slice
    (contDiffOn_along (liftDomain_open H.isOpen) (liftDirection_smooth G.time_smooth)
      (H.perturbation_smooth n i)).continuousOn hx
  have hg := continuous_slice (G.gradient_smooth (H.pressureIncrement_smooth n) i).continuousOn hx
  have hl := continuous_slice (G.frameLaplacian_smooth (H.perturbation_smooth n) i).continuousOn hx
  have he := realNonlinearResidual_eqOn (liftDomain_open H.isOpen) (c.operators.epsilon n)
    (liftScalar c.operators.radius) (radialDirection c n) angularDirection (axialDirection c n)
    (timeDirection c n) (u.totalPressureIncrement n) (H.baseLift_smooth n)
    (H.perturbation_smooth n) (H.base_divergence n) (fun p hp ↦ H.perturbation_divergence n hp) i
  exact (((ht.add hc).add hg).sub (hl.const_mul _)).congr fun θ ↦
    ((H.nonlinearField_eq_real n ⟨hx, mem_univ θ⟩ i).trans (he ⟨hx, mem_univ θ⟩)).symm

/-- The angular mean of the nonlinear field is the mean expression. -/
private theorem MeanHypotheses.avg_nonlinearField {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {x : D} (hx : x ∈ U) (i : Fin 3) :
    avg (fun p ↦ nonlinearField c u n p i) x =
      meanExpression (c.operators.epsilon n) c.operators.radius (radialVector c.operators n)
        (axialVector c.operators n) (temporalVector c.operators n) (tripleVector u.mean n)
        (u.pressure n) (fun j k ↦ stateFlux c u j k n) x i := by
  calc
    _ = avg (fun p ↦ realNonlinearResidual (c.operators.epsilon n) (liftScalar c.operators.radius)
        (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
        (baseLift c n) (perturbation u n) (u.totalPressureIncrement n) p i) x :=
      avg_congr (fun p hp ↦ H.nonlinearField_eq_real n hp i) hx
    _ = meanExpression (c.operators.epsilon n) c.operators.radius (radialVector c.operators n)
        (axialVector c.operators n) (temporalVector c.operators n)
        (fun y j ↦ avg (fun p ↦ perturbation u n p j) y) (avg (u.totalPressureIncrement n))
        (fun j k ↦ avg (quadraticFlux (baseLift c n) (perturbation u n) j k)) x i :=
      avg_realNonlinearResidual (H.regular n) _ (H.baseLift_smooth n) (H.perturbation_smooth n)
        (H.pressureIncrement_smooth n)
            (fun i ↦ periodic_lift U (fun x ↦ tripleVector c.base n x i))
                (H.perturbation_periodic n)
        (H.pressureIncrement_periodic n) (H.base_divergence n)
        (fun p hp ↦ H.perturbation_divergence n hp) hx i
    _ = _ := meanExpression_congr H.isOpen _ _ _ _ _
      (fun j y hy ↦ H.avg_perturbation n hy j)
      (fun y hy ↦ H.avg_pressureIncrement n hy)
      (fun j k y hy ↦ H.avg_quadraticFlux n hy j k) hx i

/-- The angular mean of the full good residual is the mean good residual of the state. The angular
mean of the subtracted Gaussian and alias total is removed on both sides. -/
theorem angularMean_fullGoodResidual {U : Set D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) (n : ℕ) {x : D} (hx : x ∈ U) (i : Fin 3) :
    angularMeanVector (fullGoodResidual c u) n x i = u.meanGoodResidual c n x i := by
  have hv : Continuous (fun θ : ℝ ↦ virtualDivergence c n (x, θ) i) := by
    change Continuous (fun _ : ℝ ↦ virtualDivergence c n (x, 0) i)
    exact continuous_const
  have hva : avg (fun p ↦ virtualDivergence c n p i) x = virtualDivergence c n (x, 0) i :=
    congrFun (avg_lift (fun y ↦ virtualDivergence c n (y, 0) i)) x
  change avg (fun p ↦ nonlinearField c u n p i + virtualDivergence c n p i + u.errors.base n p i -
    u.errors.total n p i) x = _
  rw [avg_sub (((H.nonlinearField_continuous n hx i).add hv).add (H.base_error_continuous n x hx i))
      (H.excluded_continuous n x hx i),
    avg_add ((H.nonlinearField_continuous n hx i).add hv) (H.base_error_continuous n x hx i),
    avg_add (H.nonlinearField_continuous n hx i) hv,
    H.avg_nonlinearField n hx i, hva, meanExpression_state H n hx i]
  rfl

end

end NavierStokes.LiftedMeanResidual
