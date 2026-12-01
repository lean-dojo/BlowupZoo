/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointPressureRecovery.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Momentum
public import Euler.Torus.Endpoint.PeriodicLerayReal
public import Euler.Torus.Endpoint.WeakInstantaneous
public import Euler.Torus.Fourier.CutoffBounds
public import Euler.Torus.Limit.EulerAdvectionBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A field that the Leray projection kills is the gradient of a pressure

From a projected equation we recover a pressure: a continuous field `g` on the torus whose class in
`L²` has Leray projection zero is a gradient at every point.
`TorusEuler.exists_endpointPressure_of_projection_eq_zero` gives a periodic `p` on `ℝ³` with
integral zero over the centered cube and `∇p = g`, as the limit of the pressures of smooth Fourier
cutoffs of `g`. `Euler.Torus.Endpoint.PhysicalTimeSolve` uses the form for a time derivative,
`TorusEuler.exists_endpointMomentumPressure_of_projection_eq_zero`, and
`Euler.Torus.Limit.PeriodicEulerLimit` uses
`TorusEuler.exists_endpointPressure_of_projected_equation`.

## Motivation

In the proof of Theorem A.1 the paper passes from `ℙ(B v + L - c) = 0` to the statement that
`B v + L - c` is a periodic gradient `∇φ` (Appendix A.2). Does a field that is only continuous
have such a potential, with the gradient taken at every point? This module proves it for
continuous fields on the torus. The potential is the integrated pressure `φ` of the equation
(4.9), and its time derivative gives the label pressure of (4.11) in Theorem 4.2. The same lemma
supplies the pressure of the limit solution in the proof of Theorem 1.1.

## The idea

Let `g` be a continuous field on the torus whose class in `L²` is killed by the Leray
projection. On Fourier coefficients the projection removes the part along the frequency, so
every coefficient of `g` is along its frequency, and the coefficient at frequency zero vanishes.
Cut `g` off in frequency with a smooth cutoff. The result is a trigonometric polynomial with
the same property, so it is the gradient of an explicit trigonometric polynomial: divide the
divergence by the Laplacian mode by mode. This pressure is smooth, periodic, real after taking
real parts, and has mean zero. As the cutoff frequency tends to infinity the cut-off fields
converge to `g` uniformly, because the cutoff is a convolution with a rescaled integrable
kernel of integral one. Functions whose gradients converge uniformly converge, after
normalization, to a function whose gradient is the limit. This gives a periodic `p` of mean
zero with `∇p = g` at every point.

For the momentum equation the lemma is applied to a time derivative. If a curve of continuous
fields lies in the kernel of the projection at every time of `[0, T]`, so does its derivative,
because the projection is bounded and linear.

## Main results

* **lemma** `TorusEuler.exists_endpointPressure_of_projection_eq_zero`: for every continuous
  field `g` on the torus with Leray projection zero there is a periodic `p` on `ℝ³` with
  integral zero over the centered cube and gradient `g` at every point.
* **lemma** `TorusEuler.exists_endpointPressure_of_projected_equation`: if the Leray projection
  of a Hölder field `F` is the divergence-free Hölder field `c`, then `F - c` is the gradient of
  such a `p`.
* **lemma** `TorusEuler.exists_endpointMomentumPressure_of_projection_eq_zero`: if a curve `G` of
  continuous fields has Leray projection zero on `[0, T]`, `T > 0`, and the derivative `dG` at a
  time `t` of `[0, T]`, then there is such a `q` with `∇q = -dG`, and at every point the time
  derivative of `G` is `-∇q`.
* **lemma** `TorusEuler.tendstoUniformly_lift_smoothFourierCutoff`: for a smooth cutoff `ψ` with
  `ψ 0 = 1` that vanishes outside the ball of radius two, the cutoffs of a continuous field at
  the frequencies `n + 1` converge to the field uniformly.
* **lemma** `TorusEuler.endpointGradientMode_eq_coeff_of_projection_eq_zero`: the Fourier
  coefficients of a continuous field with Leray projection zero are gradient modes.
* **definition** `TorusEuler.endpointFiniteFourierPressure`: the real pressure with mean zero of
  a trigonometric polynomial.
* **definition** `TorusEuler.endpointComplexifyContinuous`: a real continuous field regarded as
  a complex one.

## Relations

The module uses the Fourier form of the real Leray projection,
`TorusEuler.periodicL2Coefficient_sub_realLeray` (`Euler.Torus.Endpoint.PeriodicLerayReal`), the
modes `TorusEuler.gradientMode` and `TorusEuler.pressureCorrectionMode`
(`Euler.Torus.Fourier.TorusLerayModes`), the cutoff as a convolution,
`TorusEuler.liftConvolution_cutoffSchwartzKernel` (`Euler.Torus.Fourier.CutoffBounds`), and the
limit of pressures `TorusEuler.exists_periodic_meanZero_pressure_of_uniform_gradient`
(`Euler.Torus.Limit.EulerAdvectionBounds`). The projection is
`TorusEuler.endpointWeakSpatialProjection` (`Euler.Torus.Endpoint.WeakInstantaneous`).

`exists_endpointMomentumPressure_of_projection_eq_zero` is used in
`Euler.Torus.Endpoint.PhysicalTimeSolve` for the label pressure, and
`TorusEuler.endpointProjection_residual_eq_zero` in `Euler.Torus.Endpoint.TimeRegularity`.
`exists_endpointPressure_of_projected_equation` is used by
`TorusEuler.exists_periodicPressure_of_lerayComplement` (`Euler.Torus.Limit.PeriodicEulerLimit`)
for the pressure of the limit solution and by
`TorusEuler.PaperMeanIntegratedSolution.exists_potential` (`Euler.Torus.Paper.MeanStatements`)
for the potential of (4.9). `endpointComplexifyContinuous` is reused in the folders `Fourier/`,
`Induction/` and `Paper/` where a real field is cut off in frequency, and
`endpointFiniteFourierPressure` in `Euler.Torus.Fourier.TruncatedParentPoissonPressure` for the
pressure of a truncated parent.

## What stays open

The lemma gives a potential for one field. It says nothing about the dependence of the pressure
on time or on parameters; where a pressure must be smooth in time, this is derived from the
smoothness of its gradient (`Euler.Torus.Endpoint.PhysicalMeanSolve`). No bound for `p` in terms
of `g` is stated. That the fields at hand lie in the kernel of the projection is the projected
equation, which is a hypothesis here and is supplied by the solve.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Set UnitAddTorus
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace TorusEuler

local notation "A" => UnitAddTorus (Fin 3)
local notation "H" => Lp Vec3 2 unitTorusMeasure

noncomputable section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

private def cutoffUniform_shift (g : C(UnitAddTorus (Fin 3), E)) (y : Vec3) :
    C(UnitAddTorus (Fin 3), E) :=
  ⟨fun z => g (z - toUnitTorus y), g.continuous.comp (continuous_id.sub continuous_const)⟩

private theorem cutoffUniform_continuous_shift (g : C(UnitAddTorus (Fin 3), E)) :
    Continuous (cutoffUniform_shift g) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (g.continuous.comp (continuous_snd.sub (continuous_toUnitTorus.comp continuous_fst)))

private theorem cutoffUniform_shift_zero (g : C(UnitAddTorus (Fin 3), E)) :
    cutoffUniform_shift g 0 = g := by
  have hq0 : toUnitTorus 0 = 0 := by ext i; simp [toUnitTorus]
  ext z
  change g (z - toUnitTorus 0) = g z
  rw [hq0, sub_zero]

private theorem cutoffUniform_norm_shift_le (g : C(UnitAddTorus (Fin 3), E)) (y : Vec3) :
    ‖cutoffUniform_shift g y‖ ≤ ‖g‖ :=
  (ContinuousMap.norm_le (cutoffUniform_shift g y) (norm_nonneg g)).mpr fun z =>
    g.norm_coe_le_norm (z - toUnitTorus y)

variable [NormedSpace ℂ E]

private theorem cutoffUniform_integrable_shift (g : C(UnitAddTorus (Fin 3), E))
    {K : Vec3 → ℂ} (hc : Continuous K) (hK : Integrable K) (a : ℝ) :
    Integrable (fun y => K y • cutoffUniform_shift g (a • y)) := by
  have hscale : Continuous (fun y : Vec3 => a • y) := continuous_const_smul a
  have hshift : Continuous (fun y : Vec3 => cutoffUniform_shift g (a • y)) :=
    (cutoffUniform_continuous_shift g).comp hscale
  have hmeas : AEStronglyMeasurable (fun y : Vec3 => K y • cutoffUniform_shift g (a • y))
      volume := (hc.smul hshift).aestronglyMeasurable
  apply (hK.norm.mul_const ‖g‖).mono' hmeas
  filter_upwards with y
  change ‖K y • cutoffUniform_shift g (a • y)‖ ≤ ‖K y‖ * ‖g‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (cutoffUniform_norm_shift_le g _) (norm_nonneg _)

variable [CompleteSpace E]

private theorem cutoffUniform_integral_tendsto (g : C(UnitAddTorus (Fin 3), E))
    {K : Vec3 → ℂ} (hc : Continuous K) (hK : Integrable K)
    (hMass : (∫ y, K y) = (1 : ℂ)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, K y • cutoffUniform_shift g (a n • y)) atTop (𝓝 g) := by
  let F (n : ℕ) (y : Vec3) : C(UnitAddTorus (Fin 3), E) :=
    K y • cutoffUniform_shift g (a n • y)
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (cutoffUniform_integrable_shift g hc hK (a n)).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ y ∂(volume : Measure Vec3), ‖F n y‖ ≤ ‖K y‖ * ‖g‖ :=
    ae_of_all _ fun y => by
      change ‖K y • cutoffUniform_shift g (a n • y)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (cutoffUniform_norm_shift_le g _) (norm_nonneg _)
  have hLim (y : Vec3) : Tendsto (fun n => F n y) atTop (𝓝 (K y • g)) := by
    have h := ((cutoffUniform_continuous_shift g).continuousAt.tendsto.comp
      (ha.smul_const y)).const_smul (K y)
    simpa only [F, Function.comp_apply, zero_smul, cutoffUniform_shift_zero] using h
  have h := tendsto_integral_of_dominated_convergence
    (F := F) (f := fun y => K y • g) (fun y => ‖K y‖ * ‖g‖)
    hMeas (hK.norm.mul_const ‖g‖) hdom (ae_of_all _ hLim)
  rw [integral_smul_const, hMass, one_smul] at h
  exact h

private theorem cutoffUniform_evaluate_dilation {K : Vec3 → ℂ} (hc : Continuous K)
    (hK : Integrable K) (g : C(UnitAddTorus (Fin 3), E)) {Λ : ℝ} (hΛ : 0 < Λ)
    (x : Vec3) :
    (∫ y, K y • cutoffUniform_shift g (Λ⁻¹ • y)) (toUnitTorus x) =
      liftConvolution (scaledLiftKernel Λ K) (fun z => g (toUnitTorus z)) x := by
  let ev : C(UnitAddTorus (Fin 3), E) →L[ℂ] E := ContinuousMap.evalCLM ℂ (toUnitTorus x)
  have hi := ev.integral_comp_comm (cutoffUniform_integrable_shift g hc hK Λ⁻¹)
  change (∫ y, K y • g (toUnitTorus x - toUnitTorus (Λ⁻¹ • y))) =
    (∫ y, K y • cutoffUniform_shift g (Λ⁻¹ • y)) (toUnitTorus x) at hi
  calc
    _ = ∫ y, K y • g (toUnitTorus x - toUnitTorus (Λ⁻¹ • y)) := hi.symm
    _ = ∫ y : Vec3, Λ ^ 3 • (K (Λ • y) • g
        (toUnitTorus x - toUnitTorus (Λ⁻¹ • (Λ • y)))) :=
      (integral_scaled hΛ
        (fun y => K y • g (toUnitTorus x - toUnitTorus (Λ⁻¹ • y)))).symm
    _ = _ := by
      unfold liftConvolution
      apply integral_congr_ae
      filter_upwards with y
      have hsub : toUnitTorus (x - y) = toUnitTorus x - toUnitTorus y := by
        funext i
        exact AddCircle.coe_sub 1 (x i) (y i)
      change Λ ^ 3 • (K (Λ • y) • g
        (toUnitTorus x - toUnitTorus (Λ⁻¹ • (Λ • y)))) =
        scaledLiftKernel Λ K y • g (toUnitTorus (x - y))
      rw [smul_smul Λ⁻¹ Λ y, inv_mul_cancel₀ hΛ.ne', one_smul, hsub, scaledLiftKernel, smul_assoc]

/-- Smooth spectral cutoffs converge uniformly on the periodic lift of every
continuous torus field.

Let `ψ` be smooth on `ℝ³` with `ψ 0 = 1` and `ψ ξ = 0` for `‖ξ‖ > 2`, and let `g` be a
continuous field on the torus with values in a complex Banach space. Then the cutoffs of `g`
with the symbol `ψ` at the frequencies `n + 1` converge to `g` uniformly on `ℝ³` as `n → ∞`.
The pressure of a field with Leray projection zero is obtained as the limit of the pressures
of these cutoffs. In the proof the cutoff is the convolution with a rescaled Schwartz kernel of
integral one, and the convolutions converge in the supremum norm by dominated convergence,
because the translates of a continuous function on the torus depend continuously on the
translation. -/
theorem tendstoUniformly_lift_smoothFourierCutoff
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ψ 0 = 1) (g : C(UnitAddTorus (Fin 3), E)) :
    TendstoUniformly (fun n : ℕ => fun x : Vec3 =>
      smoothFourierCutoff ψ ((n : ℝ) + 1) g (toUnitTorus x))
      (fun x : Vec3 => g (toUnitTorus x)) atTop := by
  let K : 𝓢(Vec3, ℂ) := cutoffSchwartzKernel hψ hs
  let Λ (n : ℕ) : ℝ := (n : ℝ) + 1
  have hΛ (n : ℕ) : 0 < Λ n := by dsimp [Λ]; positivity
  have hInv : Tendsto (fun n => (Λ n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hMass : (∫ y, K y) = (1 : ℂ) := by
    simpa only [scaledLiftKernel, one_pow, one_smul, hunit, Complex.ofReal_one, K] using
      integral_scaledCutoffSchwartzKernel hψ hs (Λ := 1) zero_lt_one
  let G (n : ℕ) : C(UnitAddTorus (Fin 3), E) :=
    ∫ y, K y • cutoffUniform_shift g ((Λ n)⁻¹ • y)
  have hConv : Tendsto G atTop (𝓝 g) :=
    cutoffUniform_integral_tendsto g K.continuous K.integrable hMass hInv
  have hEval (n : ℕ) (x : Vec3) :
      G n (toUnitTorus x) = smoothFourierCutoff ψ (Λ n) g (toUnitTorus x) :=
    (cutoffUniform_evaluate_dilation K.continuous K.integrable g (hΛ n) x).trans
      (liftConvolution_cutoffSchwartzKernel hψ hs (hΛ n) g x)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hEv := (Metric.tendsto_nhds.mp hConv) ε hε
  filter_upwards [hEv] with n hn x
  change dist (g (toUnitTorus x)) (smoothFourierCutoff ψ (Λ n) g (toUnitTorus x)) < ε
  rw [← hEval, dist_comm, dist_eq_norm]
  exact (ContinuousMap.norm_coe_le_norm (G n - g) (toUnitTorus x)).trans_lt
    (by simpa only [dist_eq_norm] using hn)

end

/-- The continuous torus field with the same real coordinates, regarded as complex. The Fourier
coefficients and the frequency cutoffs of a real field are those of this complex field. -/
def endpointComplexifyContinuous (g : C(A, Vec3)) : C(A, ComplexEuclideanVec3) :=
  ⟨periodicComplexifyVector ∘ g, periodicComplexifyVector.continuous.comp g.continuous⟩

/-- The class in `L²` of the complexification of a continuous field on the torus is the
complexification of its class. -/
theorem endpointComplexifyContinuous_toLp (g : C(A, Vec3)) :
    (endpointComplexifyContinuous g).toLp 2 unitTorusMeasure ℂ =
      periodicComplexifyL2 (g.toLp 2 unitTorusMeasure ℝ) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) unitTorusMeasure
      (endpointComplexifyContinuous g),
    periodicComplexifyL2_apply_ae (g.toLp 2 unitTorusMeasure ℝ),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusMeasure g] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private theorem endpointRealLeray_eq_coe_weakProjection (u : H) :
    periodicRealLeray u = (endpointWeakSpatialProjection u : H) := by
  let : CompleteSpace endpointSpatialSolenoidal := isClosed_endpointSpatialSolenoidal.completeSpace_coe
  rfl

/-- A continuous field killed by the weak spatial projection has longitudinal
complex Fourier coefficients. This includes a vanishing zero coefficient.

Let `g` be a continuous real field on the torus whose class in `L²` has Leray projection zero.
Then every Fourier coefficient `a` of `g`, at a frequency `k`, satisfies
`gradientMode k (pressureCorrectionMode k a) = a`: it is the gradient symbol applied to the
coefficient of `Δ⁻¹ div g`. So each mode of `g` is the gradient of an explicit scalar mode,
which is what `endpointCutoffPressure_of_projection_eq_zero` uses. The proof reads the identity
`g - ℙ g = ∇Δ⁻¹ div g` on Fourier coefficients (`periodicL2Coefficient_sub_realLeray`). -/
theorem endpointGradientMode_eq_coeff_of_projection_eq_zero (g : C(A, Vec3))
    (hPg : endpointWeakSpatialProjection (g.toLp 2 unitTorusMeasure ℝ) = 0)
    (k : Fin 3 → ℤ) :
    let a := (mFourierCoeff (endpointComplexifyContinuous g) k).ofLp
    gradientMode k (pressureCorrectionMode k a) = a := by
  let u := g.toLp 2 unitTorusMeasure ℝ
  have h₀ : periodicRealLeray u = 0 := by
    rw [endpointRealLeray_eq_coe_weakProjection, show endpointWeakSpatialProjection u = 0 from hPg]
    rfl
  have h := periodicL2Coefficient_sub_realLeray k u
  have hCoeff : mFourierCoeff ((endpointComplexifyContinuous g).toLp 2 unitTorusMeasure ℂ) k =
      mFourierCoeff (endpointComplexifyContinuous g) k := by
    change (∫ z, mFourier (-k) z • ((endpointComplexifyContinuous g).toLp 2 unitTorusMeasure ℂ) z
      ∂unitTorusMeasure) = ∫ z, mFourier (-k) z • endpointComplexifyContinuous g z ∂unitTorusMeasure
    exact integral_congr_ae
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) unitTorusMeasure
        (endpointComplexifyContinuous g)).mono fun z hz =>
          congrArg (fun a : ComplexEuclideanVec3 => mFourier (-k) z • a) hz)
  rw [h₀, sub_zero, ← endpointComplexifyContinuous_toLp, periodicL2Coefficient_eq_mFourierCoeff,
    hCoeff] at h
  exact h.symm

/-- The real pressure of a trigonometric polynomial, with zero constant mode.

For a finite set `s` of frequencies and vector coefficients `a k`, it is the real part of the
trigonometric polynomial on `ℝ³` whose coefficient at `k` is `pressureCorrectionMode k (a k)`,
the coefficient of `Δ⁻¹ div`. It is the pressure of the cutoffs here and of a truncated parent
in `Euler.Torus.Fourier.TruncatedParentPoissonPressure`. -/
def endpointFiniteFourierPressure (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ComplexVec3)
    (x : Vec3) : ℝ :=
  (finiteFourierSum s (fun k => pressureCorrectionMode k (a k)) (toUnitTorus x)).re

/-- The pressure of a trigonometric polynomial is a smooth function on `ℝ³`. -/
theorem contDiff_endpointFiniteFourierPressure (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ComplexVec3) :
    ContDiff ℝ ∞ (endpointFiniteFourierPressure s a) :=
  Complex.reCLM.contDiff.comp (contDiff_lift_finiteFourierSum _ _)

/-- The pressure of a trigonometric polynomial is periodic. -/
theorem spatiallyPeriodic_endpointFiniteFourierPressure (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ComplexVec3) :
    SpatiallyPeriodic (endpointFiniteFourierPressure s a) := by
  intro k x
  unfold endpointFiniteFourierPressure
  rw [(toUnitTorus_eq_iff _ _).mpr ⟨k, rfl⟩]

/-- The pressure of a trigonometric polynomial has integral zero over the centered cube: its
coefficient at the frequency zero vanishes. -/
theorem integral_endpointFiniteFourierPressure (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ComplexVec3) :
    (∫ x in centeredCell, endpointFiniteFourierPressure s a x) = 0 := by
  let P (x : Vec3) := finiteFourierSum s (fun k => pressureCorrectionMode k (a k)) (toUnitTorus x)
  have hP : IntegrableOn P centeredCell :=
    (contDiff_lift_finiteFourierSum s
      (fun k => pressureCorrectionMode k (a k))).continuous.continuousOn.integrableOn_compact
        isCompact_centeredCell
  change (∫ x in centeredCell, Complex.reCLM (P x)) = 0
  rw [Complex.reCLM.integral_comp_comm hP, show (∫ x in centeredCell, P x) = 0 from
    integral_lift_pressureCorrectionMode s a, map_zero]

/-- The real part of a longitudinal trigonometric polynomial is the gradient
of its real mean-zero Fourier pressure. -/
theorem hasGradientAt_endpointFiniteFourierPressure (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ComplexEuclideanVec3)
    (ha : ∀ k ∈ s, gradientMode k (pressureCorrectionMode k (a k).ofLp) = (a k).ofLp)
    (x : Vec3) :
    HasGradientAt (endpointFiniteFourierPressure s (fun k => (a k).ofLp))
      (periodicRealPartVector (finiteFourierSum s a (toUnitTorus x))) x := by
  let b (k : Fin 3 → ℤ) := pressureCorrectionMode k (a k).ofLp
  let P (y : Vec3) := finiteFourierSum s b (toUnitTorus y)
  let p := endpointFiniteFourierPressure s (fun k => (a k).ofLp)
  have hP : DifferentiableAt ℝ P x :=
    ((contDiff_lift_finiteFourierSum s b).differentiable (by simp)) x
  have hd := (Complex.reCLM.hasFDerivAt.comp x hP.hasFDerivAt).fderiv
  have hpd : DifferentiableAt ℝ p x :=
    ((contDiff_endpointFiniteFourierPressure s _).differentiable (by simp)) x
  have hgrad : gradient p x = periodicRealPartVector (finiteFourierSum s a (toUnitTorus x)) := by
    apply PiLp.ext
    intro i
    calc
      (gradient p x) i = ⟪gradient p x, EuclideanSpace.single i 1⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ p x (EuclideanSpace.single i 1) := inner_gradient_left
      _ = (complexGradient P x i).re := by
        change fderiv ℝ p x = _ at hd
        rw [hd]
        rfl
      _ = _ := by
        rw [show complexGradient P x = finiteFourierSum s (fun k => gradientMode k (b k))
          (toUnitTorus x) from complexGradient_lift_finiteFourierSum s b x]
        have hsum : finiteFourierSum s (fun k => gradientMode k (b k)) (toUnitTorus x) =
            (finiteFourierSum s a (toUnitTorus x)).ofLp := by
          unfold finiteFourierSum
          have hadd := map_sum (WithLp.addEquiv 2 ComplexVec3)
            (fun k => mFourier k (toUnitTorus x) • a k) s
          change (∑ k ∈ s, mFourier k (toUnitTorus x) • a k).ofLp =
            ∑ k ∈ s, (mFourier k (toUnitTorus x) • a k).ofLp at hadd
          rw [hadd]
          refine Finset.sum_congr rfl fun k hk => ?_
          exact congrArg (fun w : ComplexVec3 => mFourier k (toUnitTorus x) • w) (ha k hk)
        rw [hsum]
        rfl
  change HasGradientAt p _ x
  rw [← hgrad]
  exact hpd.hasGradientAt

private theorem gradientMode_pressureCorrectionMode_real_smul (k : Fin 3 → ℤ)
    (c : ℝ) (a : ComplexVec3) :
    gradientMode k (pressureCorrectionMode k (c • a)) =
      c • gradientMode k (pressureCorrectionMode k a) := by
  unfold pressureCorrectionMode
  rw [divergenceMode_real_smul]
  funext i
  simp only [gradientMode, Complex.real_smul, Pi.smul_apply]
  ring

/-- Every smooth Fourier cutoff of a continuous field in the kernel of the
weak projection has a normalized real pressure on the spatial lift. -/
theorem endpointCutoffPressure_of_projection_eq_zero (g : C(A, Vec3))
    (hPg : endpointWeakSpatialProjection (g.toLp 2 unitTorusMeasure ℝ) = 0)
    (ψ : Vec3 → ℝ) (Λ : ℝ) :
    ∃ p : Vec3 → ℝ, ContDiff ℝ ∞ p ∧ SpatiallyPeriodic p ∧
      (∫ x in centeredCell, p x) = 0 ∧ ∀ x, HasGradientAt p
        (periodicRealPartVector
          (smoothFourierCutoff ψ Λ (endpointComplexifyContinuous g) (toUnitTorus x))) x := by
  let s := frequencyBand (2 * Λ)
  let a (k : Fin 3 → ℤ) : ComplexEuclideanVec3 :=
    ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff (endpointComplexifyContinuous g) k
  have ha (k : Fin 3 → ℤ) : gradientMode k (pressureCorrectionMode k (a k).ofLp) = (a k).ofLp := by
    change gradientMode k (pressureCorrectionMode k
      (ψ (Λ⁻¹ • latticeVector k) • (mFourierCoeff (endpointComplexifyContinuous g) k).ofLp)) = _
    rw [gradientMode_pressureCorrectionMode_real_smul,
      endpointGradientMode_eq_coeff_of_projection_eq_zero g hPg k]
    rfl
  exact ⟨endpointFiniteFourierPressure s (fun k => (a k).ofLp),
    contDiff_endpointFiniteFourierPressure s _, spatiallyPeriodic_endpointFiniteFourierPressure s _,
    integral_endpointFiniteFourierPressure s _, fun x =>
      hasGradientAt_endpointFiniteFourierPressure s a (fun k _ => ha k) x⟩

/-- Uniform convergence of the real cutoffs of the nullspace field recovers
a mean-zero spatial pressure whose actual gradient is that field. -/
theorem exists_endpointPressure_of_uniformCutoffs (g : C(A, Vec3))
    (hPg : endpointWeakSpatialProjection (g.toLp 2 unitTorusMeasure ℝ) = 0)
    (ψ : Vec3 → ℝ) (Λ : ℕ → ℝ)
    (happrox : TendstoUniformly (fun n x => periodicRealPartVector
      (smoothFourierCutoff ψ (Λ n) (endpointComplexifyContinuous g) (toUnitTorus x)))
      (fun x => g (toUnitTorus x)) atTop) :
    ∃ p : Vec3 → ℝ, SpatiallyPeriodic p ∧ (∫ x in centeredCell, p x) = 0 ∧
      ∀ x, HasGradientAt p (g (toUnitTorus x)) x := by
  choose p hsmooth hper _ hg using fun n => endpointCutoffPressure_of_projection_eq_zero g hPg ψ (Λ n)
  have hd : ∀ n, Differentiable ℝ (p n) := fun n => (hsmooth n).differentiable (by simp)
  have heq (n : ℕ) : gradient (p n) = fun x => periodicRealPartVector
      (smoothFourierCutoff ψ (Λ n) (endpointComplexifyContinuous g) (toUnitTorus x)) :=
    funext fun x => (hg n x).gradient
  apply exists_periodic_meanZero_pressure_of_uniform_gradient hd hper
  simp_rw [heq]
  exact happrox

/-- A continuous torus field killed by the weak spatial projection is the
actual gradient of a periodic, normalized scalar pressure.

Let `g` be a continuous field on the torus whose class in `L²` has Leray projection zero. Then
there is a function `p` on `ℝ³`, periodic and with integral zero over the centered cube, that
has the gradient `g` at every point (the gradient at `x` is the value of `g` at the class of
`x`). No regularity of `g` beyond continuity is used, and none is claimed for `p` beyond
differentiability. This is the step of the paper from `ℙ w = 0` to `w = ∇φ` in the proof of
Theorem A.1, and the pressures of the mean equation and of the limit solution come from it. The
proof takes a bump function as cutoff, gets a pressure for each cutoff of `g`
(`endpointCutoffPressure_of_projection_eq_zero`), and passes to the limit with the uniform
convergence of the cutoffs (`exists_endpointPressure_of_uniformCutoffs`). -/
theorem exists_endpointPressure_of_projection_eq_zero (g : C(A, Vec3))
    (hPg : endpointWeakSpatialProjection (g.toLp 2 unitTorusMeasure ℝ) = 0) :
    ∃ p : Vec3 → ℝ, SpatiallyPeriodic p ∧ (∫ x in centeredCell, p x) = 0 ∧
      ∀ x, HasGradientAt p (g (toUnitTorus x)) x := by
  let ψ : ContDiffBump (0 : Vec3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ (ξ : Vec3) (hξ : 2 < ‖ξ‖) : ψ ξ = 0 :=
    ψ.zero_of_le_dist (by simpa only [ψ, dist_zero_right] using hξ.le)
  have hψ0 : ψ 0 = 1 := ψ.one_of_mem_closedBall (by simp [ψ])
  have hre (z : A) : periodicRealPartVector (endpointComplexifyContinuous g z) = g z := by
    apply PiLp.ext
    intro i
    simp only [endpointComplexifyContinuous, ContinuousMap.coe_mk, Function.comp_apply,
      periodicRealPartVector_apply, periodicComplexifyVector_apply, Complex.ofReal_re]
  refine exists_endpointPressure_of_uniformCutoffs g hPg ψ (fun n => (n : ℝ) + 1) ?_
  have h := periodicRealPartVector.uniformContinuous.comp_tendstoUniformly
    (tendstoUniformly_lift_smoothFourierCutoff hψ ψ.contDiff hψ0 (endpointComplexifyContinuous g))
  change TendstoUniformly (fun (n : ℕ) x => periodicRealPartVector
    (smoothFourierCutoff ψ ((n : ℝ) + 1) (endpointComplexifyContinuous g) (toUnitTorus x)))
    (fun x => periodicRealPartVector (endpointComplexifyContinuous g (toUnitTorus x))) atTop at h
  simpa only [hre] using h

/-- Subtracting the solenoidal constant in the integrated equation leaves a
fixed-time residual in the kernel of the spatial Leray projection. -/
theorem endpointProjection_residual_eq_zero (F : HalfHolder A Vec3)
    (c : endpointHalfHolderSolenoidal)
    (hF : endpointWeakSpatialProjection (endpointHalfHolderToL2 F) =
      endpointSolenoidalEmbedding c) :
    endpointWeakSpatialProjection (endpointHalfHolderToL2 (F - (c : HalfHolder A Vec3))) = 0 := by
  have hc : endpointWeakSpatialProjection (endpointHalfHolderToL2 (c : HalfHolder A Vec3)) =
      endpointSolenoidalEmbedding c := by
    let : CompleteSpace endpointSpatialSolenoidal := isClosed_endpointSpatialSolenoidal.completeSpace_coe
    change endpointSpatialSolenoidal.orthogonalProjectionOnto ((endpointSolenoidalEmbedding c : H)) =
      endpointSolenoidalEmbedding c
    exact endpointSpatialSolenoidal.orthogonalProjectionOnto_mem_subspace_eq_self _
  rw [map_sub, map_sub, hF, hc, sub_self]

/-- The projected integrated equation at a time recovers a periodic pressure
whose gradient is the Hölder residual after removing the solenoidal constant.

Let `F` be a Hölder field on the torus and `c` a divergence-free Hölder field such that the
Leray projection of `F` in `L²` is `c`. Then there is a periodic `p` on `ℝ³` with integral zero
over the centered cube whose gradient at every point is `F - c`. With `F` the left side of
(4.9) of the paper at one time and `c` its constant field, `p` is the potential `φ` of (4.9).
`Euler.Torus.Limit.PeriodicEulerLimit` uses it for the pressure of the limit solution. The
proof applies `exists_endpointPressure_of_projection_eq_zero` to `F - c`. -/
theorem exists_endpointPressure_of_projected_equation (F : HalfHolder A Vec3)
    (c : endpointHalfHolderSolenoidal)
    (hF : endpointWeakSpatialProjection (endpointHalfHolderToL2 F) =
      endpointSolenoidalEmbedding c) :
    ∃ p : Vec3 → ℝ, SpatiallyPeriodic p ∧ (∫ x in centeredCell, p x) = 0 ∧
      ∀ x, HasGradientAt p
        (HalfHolder.eval (toUnitTorus x) (F - (c : HalfHolder A Vec3))) x := by
  let w : HalfHolder A Vec3 := F - (c : HalfHolder A Vec3)
  let g : C(A, Vec3) := ⟨w.val.1, w.val.1.continuous⟩
  have heq : g.toLp 2 unitTorusMeasure ℝ = endpointHalfHolderToL2 w := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusMeasure g,
      endpointHalfHolderToL2_apply_ae w] with a hg hw
    exact hg.trans hw.symm
  apply exists_endpointPressure_of_projection_eq_zero g
  rw [heq]
  exact endpointProjection_residual_eq_zero F c hF

/-- A time derivative of a curve of spatial projection-null fields stays in the
same nullspace, including with the one-sided derivatives at the endpoints. -/
theorem endpointProjection_eq_zero_of_derivWithin {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) {G : ℝ → C(A, Vec3)} {dG : C(A, Vec3)}
    (hD : HasDerivWithinAt G dG (Icc 0 T) t)
    (hG : ∀ r ∈ Icc 0 T, endpointWeakSpatialProjection ((G r).toLp 2 unitTorusMeasure ℝ) = 0) :
    endpointWeakSpatialProjection (dG.toLp 2 unitTorusMeasure ℝ) = 0 := by
  let Q := endpointWeakSpatialProjection.comp (ContinuousMap.toLp 2 unitTorusMeasure ℝ)
  have hq : HasDerivWithinAt (fun r => Q (G r)) (Q dG) (Icc 0 T) t :=
    Q.hasFDerivAt.comp_hasDerivWithinAt t hD
  have hz : HasDerivWithinAt (fun r => Q (G r)) 0 (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T) (0 : endpointSpatialSolenoidal)).congr hG (hG t ht)
  exact (hq.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
    (hz.derivWithin (uniqueDiffOn_Icc hT t ht))

/-- The negative time derivative of the integrated pressure gradient is the
pressure gradient that appears in the momentum equation. -/
theorem hasDerivWithinAt_endpointIntegratedPressure {T t : ℝ}
    {G : ℝ → C(A, Vec3)} {dG : C(A, Vec3)} {q : Vec3 → ℝ}
    (hD : HasDerivWithinAt G dG (Icc 0 T) t)
    (hq : ∀ x, HasGradientAt q (-(dG (toUnitTorus x))) x) (x : Vec3) :
    HasDerivWithinAt (fun r => G r (toUnitTorus x)) (-(gradient q x)) (Icc 0 T) t := by
  have hEval := (ContinuousMap.evalCLM ℝ (toUnitTorus x)).hasFDerivAt.comp_hasDerivWithinAt t hD
  rw [(hq x).gradient, neg_neg]
  exact hEval

/-- The time-differentiated nullspace residual gives an actual periodic pressure
for use in the strong momentum equation.

Let `T > 0` and `t` in `[0, T]`. Let `G` be a curve of continuous fields on the torus, with the
supremum norm, whose Leray projection is zero at every time of `[0, T]` and which has the
derivative `dG` at `t` within `[0, T]`. Then there is a periodic `q` on `ℝ³` with integral zero
over the centered cube and gradient `-dG` at every point, and for every `x` the function
`r ↦ G r x` has the derivative `-∇q(x)` at `t`. With `G` the integrated residual of (4.9) of
the paper, `q` is the pressure `-∂ₜφ` of the label momentum equation (4.11);
`Euler.Torus.Endpoint.PhysicalTimeSolve` uses it in this way. The proof observes that the
projection also kills `dG` (`endpointProjection_eq_zero_of_derivWithin`) and applies
`exists_endpointPressure_of_projection_eq_zero` to `-dG`. -/
theorem exists_endpointMomentumPressure_of_projection_eq_zero {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) {G : ℝ → C(A, Vec3)} {dG : C(A, Vec3)}
    (hD : HasDerivWithinAt G dG (Icc 0 T) t)
    (hG : ∀ r ∈ Icc 0 T, endpointWeakSpatialProjection ((G r).toLp 2 unitTorusMeasure ℝ) = 0) :
    ∃ q : Vec3 → ℝ, SpatiallyPeriodic q ∧ (∫ x in centeredCell, q x) = 0 ∧
      (∀ x, HasGradientAt q (-(dG (toUnitTorus x))) x) ∧
      ∀ x, HasDerivWithinAt (fun r => G r (toUnitTorus x)) (-(gradient q x)) (Icc 0 T) t := by
  have h : endpointWeakSpatialProjection ((-dG).toLp 2 unitTorusMeasure ℝ) = 0 := by
    simp only [map_neg, endpointProjection_eq_zero_of_derivWithin hT ht hD hG, neg_zero]
  obtain ⟨q, hper, hmean, hgrad⟩ := exists_endpointPressure_of_projection_eq_zero (-dG) h
  have hq (x : Vec3) : HasGradientAt q (-(dG (toUnitTorus x))) x := hgrad x
  exact ⟨q, hper, hmean, hq, fun x => hasDerivWithinAt_endpointIntegratedPressure hD hq x⟩

end

end TorusEuler
