/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Correction.State
import NavierStokes.Mean.Updates.IntegratedMeanBalances
import NavierStokes.Mean.Bounds.MomentBounds
import NavierStokes.Iteration.Cycle.DefectIncrementBounds
import NavierStokes.Mean.Moments.StressPrimitive

/-!
# State moment balances

The mean momentum rows of Proposition 8.1 of the paper are written in
the conservative form of Equation (8.3). Each row is averaged over the
auxiliary torus, where the averaged native operators act on the means
as the one-variable radial operators, and the swirl row is integrated
against `r^2` and the axial row against `r`. With zero masses, the second swirl
moment and the first axial moment of the residual become `ε` times a slow
derivative of a debt, where the axial debt includes the pressure term from
the reconstructed mean pressure. The last section turns these identities
into the gain of one order in the bump corrections.

## Main definitions

* `meanBar`, `averaged`: the torus averages of a sequence of fields.
* `fluxResidual`, `balance`: the conservative residual of one row and its slow form.
* `FluxInputs`: the regularity inputs of one momentum row.

## Main results

* `averaged_fluxResidual`: the torus average of the native residual is the
  slow balance.
* `integrated_angular_along`, `integrated_axial_along`: the integrated swirl
  and axial rows.
* `state_radialMoment_eq`: state radial moments are moments of the torus averages.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Propositions 8.1 and 8.4: the rows (8.3) and their weighted radial integrals (8.16).
-/

open NavierStokes.PressureStream (Lift)

noncomputable section

namespace NavierStokes.StateMomentBalances

open Set Filter MeasureTheory CorrectionState
open scoped BigOperators ContDiff Topology

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The auxiliary torus average of each field in a sequence, lifted back to the full variables. -/
noncomputable def meanBar (f : ScalarField (Lift S)) : ScalarField (Lift S) :=
  fun n ↦ MeanMomentBounds.liftedTorusAverage (f n)

namespace AuxiliaryAverage

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Coordinates ordered to match the two interval integrals. -/
noncomputable def unshuffle : (((ℝ × S) × ℝ) × ℝ) →L[ℝ] Lift S where
  toFun x := (x.1.1.1, (x.1.1.2, (x.2, x.1.2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.fst.fst.prodMk
    (continuous_fst.fst.snd.prodMk (continuous_snd.prodMk continuous_fst.snd))

/-- The projection onto the radius and the slow variable. -/
noncomputable def slowProjection : Lift S →L[ℝ] (ℝ × S) where
  toFun x := (x.1, x.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.fst

/-- The chain rule for pulling a field back along `unshuffle`. -/
private theorem pullback_derivative {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (x v : ((ℝ × S) × ℝ) × ℝ) :
    fderiv ℝ (f ∘ unshuffle) x v = fderiv ℝ f (unshuffle x) (unshuffle v) := by
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp x unshuffle.hasFDerivAt).fderiv]
  rfl

omit [NormedSpace ℝ S] in
/-- The torus average is additive on continuous fields. -/
private theorem average_add {f g : Lift S → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ × S) :
    PressureStream.torusAverage (fun y ↦ f y + g y) x =
      PressureStream.torusAverage f x + PressureStream.torusAverage g x := by
  change FourierAlias.torusMean (fun Y ↦ f (x.1, (x.2, Y)) + g (x.1, (x.2, Y))) =
    FourierAlias.torusMean (fun Y ↦ f (x.1, (x.2, Y))) +
      FourierAlias.torusMean (fun Y ↦ g (x.1, (x.2, Y)))
  exact FourierAlias.torusMean_add
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

/-- The torus mean commutes with fixed slow derivatives and removes
the periodic directions. -/
theorem average_derivative {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : PressureStream.TorusPeriodicLift f) (v x : Lift S) :
    PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v) (x.1, x.2.1) =
      fderiv ℝ (MeanMomentBounds.liftedTorusAverage f) x v := by
  have hv : v = (v.1, (v.2.1, (0 : Plane))) + (0, (0, v.2.2)) := by simp
  have he : (fun y ↦ fderiv ℝ f y v) =
      (fun y ↦ fderiv ℝ f y (v.1, (v.2.1, (0 : Plane))) +
        fderiv ℝ f y (0, (0, v.2.2))) := by grind
  have hF : ContDiff ℝ ∞ (f ∘ unshuffle) := hf.comp (unshuffle (S := S)).contDiff
  have hs : PressureStream.torusAverage (fun y ↦ fderiv ℝ f y (v.1, (v.2.1, 0))) (x.1, x.2.1) =
      fderiv ℝ (PressureStream.torusAverage f) (x.1, x.2.1) (v.1, v.2.1) := by
    have h := IntegratedMeanBalances.torusAverage_fderiv hF (x.1, x.2.1) (v.1, v.2.1)
    rw [show IntegratedMeanBalances.slowPartial (v.1, v.2.1) (f ∘ unshuffle) =
        fun y ↦ fderiv ℝ f (unshuffle y) (v.1, (v.2.1, 0)) from
      funext fun y ↦ pullback_derivative hf y (((v.1, v.2.1), 0), 0)] at h
    exact h.symm
  have ht : PressureStream.torusAverage (fun y ↦ fderiv ℝ f y (0, (0, v.2.2))) (x.1, x.2.1) =
      0 := by
    have h := IntegratedMeanBalances.torusAverage_torusPartial_zero v.2.2 hF
      ⟨fun q ↦ by
          simpa [unshuffle, Function.comp_def] using hp q.1.1.1 q.1.1.2 (q.2, q.1.2) (1, 0),
        fun q ↦ by
          simpa [unshuffle, Function.comp_def] using hp q.1.1.1 q.1.1.2 (q.2, q.1.2) (0, 1)⟩
      (x.1, x.2.1)
    rw [show IntegratedMeanBalances.torusPartial v.2.2 (f ∘ unshuffle) =
        fun y ↦ fderiv ℝ f (unshuffle y) (0, (0, v.2.2)) from
      funext fun y ↦ pullback_derivative hf y ((0, v.2.2.2), v.2.2.1)] at h
    exact h
  rw [he, average_add
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous, hs, ht, add_zero]
  have hbar : MeanMomentBounds.liftedTorusAverage f =
      PressureStream.torusAverage f ∘ slowProjection := rfl
  rw [hbar, (((PressureStream.torusAverage_contDiff hf).differentiable (by simp) _).hasFDerivAt.comp
    x slowProjection.hasFDerivAt).fderiv]
  rfl

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The torus average of `c * f` is `c` times the torus average of `f`. -/
theorem average_const_mul (c : ℝ) (f : Lift S → ℝ) (x : ℝ × S) :
    PressureStream.torusAverage (fun y ↦ c * f y) x = c * PressureStream.torusAverage f x := by
  simp [PressureStream.torusAverage, PressureStream.torusInner,
    intervalIntegral.integral_const_mul]

/-- Torus averaging of a slow derivative plus a torus derivative plus a zeroth-order term, with
coefficients independent of the torus variables. -/
theorem average_linear {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : PressureStream.TorusPeriodicLift f) (v w : Lift S)
    (a b : ℝ × S → ℝ) (x : Lift S) :
    PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v +
      a (y.1, y.2.1) * fderiv ℝ f y w + b (y.1, y.2.1) * f y) (x.1, x.2.1) =
      fderiv ℝ (MeanMomentBounds.liftedTorusAverage f) x v +
        a (x.1, x.2.1) * fderiv ℝ (MeanMomentBounds.liftedTorusAverage f) x w +
        b (x.1, x.2.1) * MeanMomentBounds.liftedTorusAverage f x := by
  have hv : Continuous (fun y ↦ fderiv ℝ f y v) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hw : Continuous (fun y ↦ fderiv ℝ f y w) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have he : PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v +
      a (y.1, y.2.1) * fderiv ℝ f y w + b (y.1, y.2.1) * f y) (x.1, x.2.1) =
    PressureStream.torusAverage (fun y ↦ fderiv ℝ f y v +
      a (x.1, x.2.1) * fderiv ℝ f y w + b (x.1, x.2.1) * f y) (x.1, x.2.1) :=
    PressureStream.torusAverage_congr_slice _ (fun _ ↦ rfl)
  rw [he, average_add (hv.fun_add (continuous_const.fun_mul hw))
      (continuous_const.fun_mul hf.continuous),
    average_add hv (continuous_const.fun_mul hw), average_const_mul, average_const_mul,
    average_derivative hf hp, average_derivative hf hp]
  rfl

/-- The axial derivative commutes with the torus mean. -/
private theorem meanBar_dz (o : MeanIncrementBounds.Operators (Lift S))
    (f : ScalarField (Lift S)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hp : ∀ n, PressureStream.TorusPeriodicLift (f n)) :
    meanBar (o.dz f) = o.dz (meanBar f) := by
  funext n x
  change PressureStream.torusAverage (fun y ↦ o.epsilon n * fderiv ℝ (f n) y o.eZ)
    (x.1, x.2.1) = _
  rw [average_const_mul, average_derivative (hf n) (hp n)]
  rfl

/-- The radial divergence commutes with the torus mean when the radial profile is torus
independent. -/
theorem meanBar_radialDiv (o : MeanIncrementBounds.Operators (Lift S))
    (hradius : o.radius = Prod.fst)
    (hprofile : ∀ R z Y, o.radialProfile (R, (z, Y)) = o.radialProfile (R, (z, 0)))
    (f : ScalarField (Lift S)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hp : ∀ n, PressureStream.TorusPeriodicLift (f n)) (c : ℝ) :
    meanBar (o.radialDiv c f) = o.radialDiv c (meanBar f) := by
  funext n x
  have he : o.radialDiv c f n = fun y ↦ fderiv ℝ (f n) y o.eR +
      (o.radialFrequency n * o.radialProfile (y.1, (y.2.1, 0))) * fderiv ℝ (f n) y o.vR +
      (c * y.1⁻¹) * f n y := by
    funext y
    simp only [MeanIncrementBounds.Operators.radialDiv, MeanIncrementBounds.Operators.dr,
      WeightedClasses.graphDerivative, MeanIncrementBounds.Operators.invRadius,
      hradius, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hprofile y.1 y.2.1 y.2.2]
    ring
  change PressureStream.torusAverage (o.radialDiv c f n) (x.1, x.2.1) = _
  rw [he, average_linear (hf n) (hp n) o.eR o.vR
    (fun z ↦ o.radialFrequency n * o.radialProfile (z.1, (z.2, 0))) (fun z ↦ c * z.1⁻¹) x]
  simp only [MeanIncrementBounds.Operators.radialDiv, MeanIncrementBounds.Operators.dr,
    WeightedClasses.graphDerivative, MeanIncrementBounds.Operators.invRadius,
    hradius, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [hprofile x.1 x.2.1 x.2.2]
  have hb : MeanMomentBounds.liftedTorusAverage (f n) = meanBar f n := rfl
  rw [hb]
  ring_nf

/-- Directional derivatives of torus-periodic fields are torus-periodic. -/
theorem periodic_directional {f : Lift S → ℝ}
    (hp : PressureStream.TorusPeriodicLift f) (v : Lift S) :
    PressureStream.TorusPeriodicLift (fun x ↦ fderiv ℝ f x v) := by
  intro R s Y k
  let a : Lift S := (0, (0, ((k.1 : ℝ), (k.2 : ℝ))))
  have he : (fun x : Lift S ↦ f (x + a)) = f := by
    funext x
    simpa [a, Prod.add_def] using hp x.1 x.2.1 x.2.2 k
  have hd := congrArg (fun g : Lift S → ℝ ↦ fderiv ℝ g (R, (s, Y))) he
  rw [fderiv_comp_add_right] at hd
  simpa [a, Prod.add_def] using congrArg (fun L : Lift S →L[ℝ] ℝ ↦ L v) hd

/-- The time derivative commutes with the torus mean. -/
private theorem meanBar_time (o : MeanIncrementBounds.Operators (Lift S))
    (f : ScalarField (Lift S)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hp : ∀ n, PressureStream.TorusPeriodicLift (f n)) :
    meanBar (o.time f) = o.time (meanBar f) := by
  funext n x
  have ht : Continuous (fun y ↦ -(o.epsilon n * fderiv ℝ (f n) y o.eT)) :=
    (continuous_const.mul
        (((hf n).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).neg
  have hv : Continuous (fun y ↦ o.fastCoefficient n * fderiv ℝ (f n) y o.vT) :=
    continuous_const.mul
        (((hf n).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  change PressureStream.torusAverage (fun y ↦ -(o.epsilon n * fderiv ℝ (f n) y o.eT) +
    o.fastCoefficient n * fderiv ℝ (f n) y o.vT) (x.1, x.2.1) = _
  rw [average_add ht hv]
  simp_rw [← neg_mul]
  rw [average_const_mul, average_const_mul, average_derivative (hf n) (hp n),
    average_derivative (hf n) (hp n)]
  simp only [MeanIncrementBounds.Operators.time, MeanIncrementBounds.Operators.slowTime,
    MeanIncrementBounds.Operators.fastTime, meanBar, Pi.add_apply, neg_mul]

/-- The viscous operator commutes with the torus mean for periodic shell fields. -/
private theorem meanBar_viscosity {a b : ℝ} (ha : 0 < a)
    (o : MeanIncrementBounds.Operators (Lift S)) (ho : DefectIncrementBounds.PositiveOperators o)
    (hprofile : ∀ R z Y, o.radialProfile (R, (z, Y)) = o.radialProfile (R, (z, 0)))
    (f : ScalarField (Lift S)) (hf : DefectIncrementBounds.Shell a b f)
    (hp : ∀ n, PressureStream.TorusPeriodicLift (f n)) (c : ℝ) :
    meanBar (o.viscosity c f) = o.viscosity c (meanBar f) := by
  have hrd := hf.dr ha ho
  have hrr := hrd.dr ha ho
  have hri := hrd.inv_mul ha ho
  have hzz := (hf.dz o).dz o
  have hii := ((hf.inv_mul ha ho).inv_mul ha ho).smul c
  have hdr (g : ScalarField (Lift S)) (hg : ∀ n, ContDiff ℝ ∞ (g n))
      (hgp : ∀ n, PressureStream.TorusPeriodicLift (g n)) :
      meanBar (o.dr g) = o.dr (meanBar g) := by
    simpa only [MeanIncrementBounds.Operators.radialDiv, zero_smul, add_zero] using
      meanBar_radialDiv o ho.radius_eq hprofile g hg hgp 0
  have hd := hdr f hf.smooth hp
  have hdd := hdr (o.dr f) hrd.smooth fun n R s Y k ↦ by
    simp only [MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative,
      periodic_directional (hp n) o.eR R s Y k, periodic_directional (hp n) o.vR R s Y k]
    rw [hprofile R s _, hprofile R s Y]
  rw [hd] at hdd
  have hz := meanBar_dz o f hf.smooth hp
  have hzzbar := meanBar_dz o (o.dz f) (hf.dz o).smooth fun n R s Y k ↦ by
    simp only [MeanIncrementBounds.Operators.dz, periodic_directional (hp n) o.eZ R s Y k]
  rw [hz] at hzzbar
  funext n x
  have hric : Continuous (fun y ↦ o.invRadius n y * o.dr f n y) := (hri.smooth n).continuous
  have hiic : Continuous (fun y ↦ c * (o.invRadius n y * (o.invRadius n y * f n y))) :=
    (hii.smooth n).continuous
  change PressureStream.torusAverage (fun y ↦ o.epsilon n *
      (o.dr (o.dr f) n y + o.invRadius n y * o.dr f n y +
        o.dz (o.dz f) n y - c * (o.invRadius n y * (o.invRadius n y * f n y))))
      (x.1, x.2.1) = _
  rw [average_const_mul,
    PressureStream.torusAverage_sub (((hrr.smooth n).continuous.fun_add hric).fun_add
        (hzz.smooth n).continuous)
      hiic,
    average_add ((hrr.smooth n).continuous.fun_add hric) (hzz.smooth n).continuous,
    average_add (hrr.smooth n).continuous hric]
  have hrm (c : ℝ → ℝ) (g : Lift S → ℝ) (y : ℝ × S) : PressureStream.torusAverage
      (fun y ↦ c y.1 * g y) y = c y.1 * PressureStream.torusAverage g y := by
    simp only [PressureStream.torusAverage, PressureStream.torusInner,
      intervalIntegral.integral_const_mul]
  simp only [MeanIncrementBounds.Operators.invRadius, ho.radius_eq]
  rw [hrm, average_const_mul, hrm, hrm]
  change o.epsilon n * (meanBar (o.dr (o.dr f)) n x + x.1⁻¹ * meanBar (o.dr f) n x +
    meanBar (o.dz (o.dz f)) n x - c * (x.1⁻¹ * (x.1⁻¹ * meanBar f n x))) = _
  rw [hdd, hd, hzzbar]
  simp only [MeanIncrementBounds.Operators.viscosity, MeanIncrementBounds.Operators.invRadius,
    ho.radius_eq]

end AuxiliaryAverage

/-! ## Explicit graph operators acting on the torus means -/

/-- The torus average of each field in a sequence, as a field of the radius and the
slow variable. -/
noncomputable def averaged (f : ScalarField (Lift S)) : ℕ → ℝ × S → ℝ :=
  fun n ↦ PressureStream.torusAverage (f n)

/-- Extend a field of the radius and the slow variable to the full variables, constant
on the torus. -/
noncomputable def liftSlow (f : ℕ → ℝ × S → ℝ) : ScalarField (Lift S) :=
  fun n x ↦ f n (x.1, x.2.1)

/-- The graph operators with slow axial direction `z`, slow time direction `t` and torus direction
`v`. -/
noncomputable def nativeOperators (r : ReconstructionData) (ε fast : ℕ → ℝ)
    (z t : S) (v : Plane) : MeanIncrementBounds.Operators (Lift S) :=
  graphOperators r ε fast (z, 0) (t, 0) v

/-- The native graph operators are positive operators. -/
theorem nativeOperators_positive (r : ReconstructionData) (ε fast : ℕ → ℝ)
    (z t : S) (v : Plane) :
    DefectIncrementBounds.PositiveOperators (nativeOperators r ε fast z t v) := by
  refine ⟨rfl, ?_⟩
  change ContDiffOn ℝ ∞ (fun x : Lift S ↦ r.exponent * x.1 ^ (r.exponent - 1))
    DefectIncrementBounds.positiveDomain
  exact contDiffOn_const.mul (contDiffOn_fst.rpow_const_of_ne (fun _ hx ↦ (ne_of_gt hx)))

/-- The radial partial derivative. -/
noncomputable def radialPartial (F : ℝ × S → ℝ) (x : ℝ × S) : ℝ :=
  fderiv ℝ F x (1, 0)

private theorem radialPartial_smooth {F : ℝ × S → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (radialPartial F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- The radial partial is the one-variable derivative of the radial slice. -/
private theorem radialPartial_eq_deriv {F : ℝ × S → ℝ} (hF : ContDiff ℝ ∞ F) (R : ℝ) (s : S) :
    radialPartial F (R, s) = deriv (fun q ↦ F (q, s)) R := by
  have hd := ((hF.differentiable (by simp)) (R, s)).hasFDerivAt.comp_hasDerivAt R
    ((hasDerivAt_id R).prodMk (hasDerivAt_const R s))
  exact hd.deriv.symm

/-- The derivative of a lifted field ignores the torus components of the direction. -/
private theorem fderiv_liftSlow {F : ℕ → ℝ × S → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (n : ℕ) (x v : Lift S) :
    fderiv ℝ (liftSlow F n) x v = fderiv ℝ (F n) (x.1, x.2.1) (v.1, v.2.1) := by
  have hd := (((hF n).differentiable (by simp)) (x.1, x.2.1)).hasFDerivAt.comp x
    AuxiliaryAverage.slowProjection.hasFDerivAt
  rw [show liftSlow F n = F n ∘ AuxiliaryAverage.slowProjection from rfl, hd.fderiv]
  rfl

/-- On lifted fields, the native radial derivative is the radial partial. -/
private theorem native_dr_lift (r : ReconstructionData) (ε fast : ℕ → ℝ) (z t : S)
    (v : Plane) {F : ℕ → ℝ × S → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n)) :
    (nativeOperators r ε fast z t v).dr (liftSlow F) = liftSlow (fun n ↦ radialPartial (F n)) := by
  funext n x
  simp only [MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative,
    nativeOperators, graphOperators, fderiv_liftSlow hF]
  simp [liftSlow, radialPartial, show ((0 : ℝ), (0 : S)) = (0 : ℝ × S) from rfl]

/-- On lifted fields, the native axial derivative is `ε` times the slow `z` derivative. -/
private theorem native_dz_lift (r : ReconstructionData) (ε fast : ℕ → ℝ) (z t : S)
    (v : Plane) {F : ℕ → ℝ × S → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n)) :
    (nativeOperators r ε fast z t v).dz (liftSlow F) =
      liftSlow (fun n x ↦ ε n * IntegratedMeanBalances.parameterPartial z (F n) x) := by
  funext n x
  simp only [MeanIncrementBounds.Operators.dz, nativeOperators, graphOperators, fderiv_liftSlow hF]
  rfl

/-- On lifted fields, the native time derivative is `-ε` times the slow `t` derivative. -/
private theorem native_time_lift (r : ReconstructionData) (ε fast : ℕ → ℝ) (z t : S)
    (v : Plane) {F : ℕ → ℝ × S → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n)) :
    (nativeOperators r ε fast z t v).time (liftSlow F) =
      liftSlow (fun n x ↦ -ε n * IntegratedMeanBalances.parameterPartial t (F n) x) := by
  funext n x
  simp only [MeanIncrementBounds.Operators.time, MeanIncrementBounds.Operators.slowTime,
    MeanIncrementBounds.Operators.fastTime, Pi.add_apply, nativeOperators, graphOperators,
    fderiv_liftSlow hF]
  simp [liftSlow, IntegratedMeanBalances.parameterPartial, neg_mul,
      show ((0 : ℝ), (0 : S)) = (0 : ℝ × S) from rfl]

/-- On lifted fields, the native radial divergence is the one-variable radial divergence. -/
private theorem native_radialDiv_lift (r : ReconstructionData) (ε fast : ℕ → ℝ) (z t : S)
    (v : Plane) {F : ℕ → ℝ × S → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (c : ℝ) (n : ℕ) (x : Lift S) :
    (nativeOperators r ε fast z t v).radialDiv c (liftSlow F) n x =
      IntegratedMeanBalances.radialDivergence c (fun q ↦ F n (q, x.2.1)) x.1 := by
  simp only [MeanIncrementBounds.Operators.radialDiv,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [native_dr_lift r ε fast z t v hF]
  simp only [ liftSlow,
    MeanIncrementBounds.Operators.invRadius, nativeOperators, graphOperators]
  rw [radialPartial_eq_deriv (hF n)]
  simp only [IntegratedMeanBalances.radialDivergence, div_eq_mul_inv, mul_assoc]

/-- On lifted fields, the native viscosity is `ε` times the radial viscosity plus the slow second
derivative and the `k / R^2` term. -/
private theorem native_viscosity_lift (r : ReconstructionData) (ε fast : ℕ → ℝ) (z t : S)
    (v : Plane) {F : ℕ → ℝ × S → ℝ} (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (c : ℝ) (n : ℕ) (x : Lift S) :
    (nativeOperators r ε fast z t v).viscosity c (liftSlow F) n x =
      ε n * (deriv (deriv (fun q ↦ F n (q, x.2.1))) x.1 +
        deriv (fun q ↦ F n (q, x.2.1)) x.1 / x.1 +
        ε n ^ 2 * IntegratedMeanBalances.parameterPartial z
          (IntegratedMeanBalances.parameterPartial z (F n)) (x.1, x.2.1) -
        c * F n (x.1, x.2.1) / x.1 ^ 2) := by
  have hr := native_dr_lift r ε fast z t v hF
  have hrr := native_dr_lift r ε fast z t v (fun n ↦ radialPartial_smooth (hF n))
  have hz := native_dz_lift r ε fast z t v hF
  have hzz := native_dz_lift r ε fast z t v
    (F := fun n x ↦ ε n * IntegratedMeanBalances.parameterPartial z (F n) x)
    (fun n ↦ contDiff_const.mul
    (IntegratedMeanBalances.parameterPartial_smooth z (hF n)))
  have hc {G : ℝ × S → ℝ} (hG : ContDiff ℝ ∞ G) (c : ℝ) :
      IntegratedMeanBalances.parameterPartial z (fun x ↦ c * G x) =
        fun x ↦ c * IntegratedMeanBalances.parameterPartial z G x := by
    funext x
    unfold IntegratedMeanBalances.parameterPartial
    rw [(((hG.differentiable (by simp)) x).hasFDerivAt.const_mul c).fderiv]
    rfl
  have h2 : radialPartial (radialPartial (F n)) (x.1, x.2.1) =
      deriv (deriv (fun q ↦ F n (q, x.2.1))) x.1 := by
    rw [radialPartial_eq_deriv (radialPartial_smooth (hF n))]
    exact congrArg (deriv · x.1) (funext fun q ↦ radialPartial_eq_deriv (hF n) q x.2.1)
  simp only [MeanIncrementBounds.Operators.viscosity, hr, hrr, hz, hzz]
  simp only [liftSlow, hc (IntegratedMeanBalances.parameterPartial_smooth z (hF n)),
    radialPartial_eq_deriv (hF n), h2,
    MeanIncrementBounds.Operators.invRadius, nativeOperators, graphOperators]
  simp only [div_eq_mul_inv]
  ring

/-- The conservative flux residual `∂_t u + div_d R + ∂_z Z - ν_k u - div_d T` of one mean momentum
row, as in Equation (8.3) of the paper. -/
noncomputable def fluxResidual (o : MeanIncrementBounds.Operators (Lift S)) (d k : ℝ)
    (u R Z T : ScalarField (Lift S)) : ScalarField (Lift S) :=
  o.time u + o.radialDiv d R + o.dz Z - o.viscosity k u - o.radialDiv d T

/-- The torus mean of the flux residual is the flux residual of the torus means. -/
private theorem meanBar_fluxResidual {a b : ℝ} (ha : 0 < a)
    (o : MeanIncrementBounds.Operators (Lift S)) (ho : DefectIncrementBounds.PositiveOperators o)
    (hprofile : ∀ R z Y, o.radialProfile (R, (z, Y)) = o.radialProfile (R, (z, 0)))
    (d k : ℝ) {u R Z T : ScalarField (Lift S)}
    (hu : DefectIncrementBounds.Shell a b u) (hR : DefectIncrementBounds.Shell a b R)
    (hZ : DefectIncrementBounds.Shell a b Z) (hT : DefectIncrementBounds.Shell a b T)
    (pu : ∀ n, PressureStream.TorusPeriodicLift (u n))
    (pR : ∀ n, PressureStream.TorusPeriodicLift (R n))
    (pZ : ∀ n, PressureStream.TorusPeriodicLift (Z n))
    (pT : ∀ n, PressureStream.TorusPeriodicLift (T n)) :
    meanBar (fluxResidual o d k u R Z T) =
      fluxResidual o d k (meanBar u) (meanBar R) (meanBar Z) (meanBar T) := by
  have hut := hu.time o
  have hRd := hR.radialDiv ha ho d
  have hZd := hZ.dz o
  have huv := hu.viscosity ha ho k
  have hTd := hT.radialDiv ha ho d
  have hadd {f g : ScalarField (Lift S)} (hf : ∀ n, ContDiff ℝ ∞ (f n))
      (hg : ∀ n, ContDiff ℝ ∞ (g n)) : meanBar (f + g) = meanBar f + meanBar g := by
    funext n x; exact AuxiliaryAverage.average_add (hf n).continuous (hg n).continuous _
  have hsub {f g : ScalarField (Lift S)} (hf : ∀ n, ContDiff ℝ ∞ (f n))
      (hg : ∀ n, ContDiff ℝ ∞ (g n)) : meanBar (f - g) = meanBar f - meanBar g := by
    funext n x; exact PressureStream.torusAverage_sub (hf n).continuous (hg n).continuous _
  simp only [fluxResidual]
  rw [hsub (((hut.add hRd).add hZd).sub huv).smooth hTd.smooth,
    hsub ((hut.add hRd).add hZd).smooth huv.smooth, hadd (hut.add hRd).smooth hZd.smooth,
    hadd hut.smooth hRd.smooth,
    AuxiliaryAverage.meanBar_time o u hu.smooth pu,
    AuxiliaryAverage.meanBar_radialDiv o ho.radius_eq hprofile R hR.smooth pR,
    AuxiliaryAverage.meanBar_dz o Z hZ.smooth pZ,
    AuxiliaryAverage.meanBar_viscosity ha o ho hprofile u hu pu,
    AuxiliaryAverage.meanBar_radialDiv o ho.radius_eq hprofile T hT.smooth pT]

/-- The flux residual written along the slow variables, for general divergence weight `d` and
viscosity index `k`. -/
noncomputable def balance (ε : ℝ) (z t : S) (d k : ℝ)
    (u R Z T : ℝ × S → ℝ) (x : ℝ × S) : ℝ :=
  -ε * IntegratedMeanBalances.parameterPartial t u x +
    IntegratedMeanBalances.radialDivergence d (fun q ↦ R (q, x.2)) x.1 +
    ε * IntegratedMeanBalances.parameterPartial z Z x -
    ε * (deriv (deriv (fun q ↦ u (q, x.2))) x.1 +
      deriv (fun q ↦ u (q, x.2)) x.1 / x.1 +
      ε ^ 2 * IntegratedMeanBalances.parameterPartial z
        (IntegratedMeanBalances.parameterPartial z u) x - k * u x / x.1 ^ 2) -
    IntegratedMeanBalances.radialDivergence d (fun q ↦ T (q, x.2)) x.1

/-- The torus average of the native flux residual is the slow `balance` of the averaged fields. -/
theorem averaged_fluxResidual {a b : ℝ} (ha : 0 < a)
    (r : ReconstructionData) (ε fast : ℕ → ℝ) (z t : S) (v : Plane)
    (d k : ℝ) {u R Z T : ScalarField (Lift S)}
    (hu : DefectIncrementBounds.Shell a b u) (hR : DefectIncrementBounds.Shell a b R)
    (hZ : DefectIncrementBounds.Shell a b Z) (hT : DefectIncrementBounds.Shell a b T)
    (pu : ∀ n, PressureStream.TorusPeriodicLift (u n))
    (pR : ∀ n, PressureStream.TorusPeriodicLift (R n))
    (pZ : ∀ n, PressureStream.TorusPeriodicLift (Z n))
    (pT : ∀ n, PressureStream.TorusPeriodicLift (T n)) (n : ℕ) (x : ℝ × S) :
    averaged (fluxResidual (nativeOperators r ε fast z t v) d k u R Z T) n x =
      balance (ε n) z t d k (averaged u n) (averaged R n) (averaged Z n) (averaged T n) x := by
  have hh := congrFun (congrFun (meanBar_fluxResidual ha _
    (nativeOperators_positive r ε fast z t v) (fun _ _ _ ↦ rfl)
    d k hu hR hZ hT pu pR pZ pT) n) (x.1, (x.2, 0))
  have hb (f : ScalarField (Lift S)) : meanBar f = liftSlow (averaged f) := rfl
  simp only [hb, fluxResidual, Pi.add_apply, Pi.sub_apply] at hh
  rw [native_time_lift r ε fast z t v (F := averaged u)
      (fun n ↦ PressureStream.torusAverage_contDiff (hu.smooth n)),
    native_radialDiv_lift r ε fast z t v (F := averaged R)
      (fun n ↦ PressureStream.torusAverage_contDiff (hR.smooth n)),
    native_dz_lift r ε fast z t v (F := averaged Z)
      (fun n ↦ PressureStream.torusAverage_contDiff (hZ.smooth n)),
    native_viscosity_lift r ε fast z t v (F := averaged u)
      (fun n ↦ PressureStream.torusAverage_contDiff (hu.smooth n)),
    native_radialDiv_lift r ε fast z t v (F := averaged T)
      (fun n ↦ PressureStream.torusAverage_contDiff (hT.smooth n))] at hh
  exact hh

/-- The swirl row of the slow balance, with divergence weight `2` and the swirl viscosity. -/
noncomputable def angularBalanceAlong (ε : ℝ) (z t : S) (u R Z T : ℝ × S → ℝ)
    (x : ℝ × S) : ℝ :=
  -ε * IntegratedMeanBalances.parameterPartial t u x +
    IntegratedMeanBalances.radialDivergence 2 (fun q ↦ R (q, x.2)) x.1 +
    ε * IntegratedMeanBalances.parameterPartial z Z x -
    ε * (IntegratedMeanBalances.angularRadialViscosity (fun q ↦ u (q, x.2)) x.1 +
      ε ^ 2 * IntegratedMeanBalances.parameterPartial z
        (IntegratedMeanBalances.parameterPartial z u) x) -
    IntegratedMeanBalances.radialDivergence 2 (fun q ↦ T (q, x.2)) x.1

/-- The axial row of the slow balance, with divergence weight `1` and the axial viscosity. -/
noncomputable def axialBalanceAlong (ε : ℝ) (z t : S) (u R Z T : ℝ × S → ℝ)
    (x : ℝ × S) : ℝ :=
  -ε * IntegratedMeanBalances.parameterPartial t u x +
    IntegratedMeanBalances.radialDivergence 1 (fun q ↦ R (q, x.2)) x.1 +
    ε * IntegratedMeanBalances.parameterPartial z Z x -
    ε * (IntegratedMeanBalances.axialRadialViscosity (fun q ↦ u (q, x.2)) x.1 +
      ε ^ 2 * IntegratedMeanBalances.parameterPartial z
        (IntegratedMeanBalances.parameterPartial z u) x) -
    IntegratedMeanBalances.radialDivergence 1 (fun q ↦ T (q, x.2)) x.1

/-- The balance with `d = 2`, `k = 1` is the swirl row. -/
theorem balance_angular (ε : ℝ) (z t : S) (u R Z T : ℝ × S → ℝ) :
    balance ε z t 2 1 u R Z T = angularBalanceAlong ε z t u R Z T := by
  funext x
  simp only [balance, angularBalanceAlong, IntegratedMeanBalances.angularRadialViscosity]
  ring

/-- The balance with `d = 1`, `k = 0` is the axial row. -/
theorem balance_axial (ε : ℝ) (z t : S) (u R Z T : ℝ × S → ℝ) :
    balance ε z t 1 0 u R Z T = axialBalanceAlong ε z t u R Z T := by
  funext x
  simp [balance, axialBalanceAlong, IntegratedMeanBalances.axialRadialViscosity]

section MomentIntegration

open IntegratedMeanBalances

/-- The same compact-shell calculus applies before choosing the slow parameter directions. -/
theorem integrated_angular_along {a b : ℝ} (ε : ℝ) (z t : S)
    {v radialFlux axialFlux virtualFlux : (ℝ × S → ℝ)}
    (hv : SmoothShell a b v) (hr : SmoothShell a b radialFlux)
    (hz : SmoothShell a b axialFlux) (hT : SmoothShell a b virtualFlux)
    (hmass : radialMoment 2 v = 0) (p : S) :
    radialMoment 2 (angularBalanceAlong ε z t v radialFlux axialFlux virtualFlux) p =
      ε * fderiv ℝ (radialMoment 2 axialFlux) p z := by
  have halg := moment_balance_algebra 2 (-ε) ε (ε ^ 2)
    (fun r ↦ parameterPartial t v (r, p))
    (radialDivergence 2 (fun r ↦ radialFlux (r, p)))
    (fun r ↦ parameterPartial z axialFlux (r, p))
    (angularRadialViscosity (fun r ↦ v (r, p)))
    (fun r ↦ parameterPartial z (parameterPartial z v) (r, p))
    (radialDivergence 2 (fun r ↦ virtualFlux (r, p)))
    ((hv.partial t).weighted_integrable 2 p)
    (angular_divergence_moment (hr.slice_smooth p) (hr.slice_compact p)).1
    ((hz.partial z).weighted_integrable 2 p)
    (angular_viscosity_moment (hv.slice_smooth p) (hv.slice_compact p)).1
    (((hv.partial z).partial z).weighted_integrable 2 p)
    (angular_divergence_moment (hT.slice_smooth p) (hT.slice_compact p)).1
  have ht := zero_mass_parameterPartial hv.smooth hv.supported 2 hmass p t
  have hzz := zero_mass_parameterPartial_twice hv.smooth hv.supported 2 hmass p z z
  have hd := radialMoment_parameterPartial hz.smooth hz.supported 2 p z
  change moment 2 _ = _
  simp only [angularBalanceAlong]
  rw [halg, (angular_divergence_moment (hr.slice_smooth p) (hr.slice_compact p)).2,
    (angular_divergence_moment (hT.slice_smooth p) (hT.slice_compact p)).2,
    (angular_viscosity_moment (hv.slice_smooth p) (hv.slice_compact p)).2]
  change (-ε) * radialMoment 2 (parameterPartial t v) p + 0 +
    ε * radialMoment 2 (parameterPartial z axialFlux) p -
    ε * (0 + ε ^ 2 * radialMoment 2 (parameterPartial z (parameterPartial z v)) p) - 0 = _
  rw [ht, hzz, ← hd]
  ring

/-- If the first moment of `γ` vanishes, the first moment of the axial row is `ε` times the `z`
derivative of the axial flux moment. -/
theorem integrated_axial_along {a b : ℝ} (ε : ℝ) (z t : S)
    {γ radialFlux axialFlux virtualFlux : (ℝ × S → ℝ)}
    (hγ : SmoothShell a b γ) (hr : SmoothShell a b radialFlux)
    (hz : SmoothShell a b axialFlux)
    (hT : SmoothShell a b virtualFlux)
    (hmass : radialMoment 1 γ = 0) (p : S) :
    radialMoment 1 (axialBalanceAlong ε z t γ radialFlux axialFlux virtualFlux) p =
      ε * fderiv ℝ (radialMoment 1 axialFlux) p z := by
  have halg := moment_balance_algebra 1 (-ε) ε (ε ^ 2)
    (fun r ↦ parameterPartial t γ (r, p))
    (radialDivergence 1 (fun r ↦ radialFlux (r, p)))
    (fun r ↦ parameterPartial z axialFlux (r, p))
    (axialRadialViscosity (fun r ↦ γ (r, p)))
    (fun r ↦ parameterPartial z (parameterPartial z γ) (r, p))
    (radialDivergence 1 (fun r ↦ virtualFlux (r, p)))
    ((hγ.partial t).weighted_integrable 1 p)
    (axial_divergence_moment (hr.slice_smooth p) (hr.slice_compact p)).1
    ((hz.partial z).weighted_integrable 1 p)
    (axial_viscosity_moment (hγ.slice_smooth p) (hγ.slice_compact p)).1
    (((hγ.partial z).partial z).weighted_integrable 1 p)
    (axial_divergence_moment (hT.slice_smooth p) (hT.slice_compact p)).1
  have ht := zero_mass_parameterPartial hγ.smooth hγ.supported 1 hmass p t
  have hzz := zero_mass_parameterPartial_twice hγ.smooth hγ.supported 1 hmass p z z
  have hd := radialMoment_parameterPartial hz.smooth hz.supported 1 p z
  change moment 1 _ = _
  simp only [axialBalanceAlong]
  rw [halg, (axial_divergence_moment (hr.slice_smooth p) (hr.slice_compact p)).2,
    (axial_divergence_moment (hT.slice_smooth p) (hT.slice_compact p)).2,
    (axial_viscosity_moment (hγ.slice_smooth p) (hγ.slice_compact p)).2]
  change (-ε) * radialMoment 1 (parameterPartial t γ) p + 0 +
    ε * radialMoment 1 (parameterPartial z axialFlux) p -
    ε * (0 + ε ^ 2 * radialMoment 1 (parameterPartial z (parameterPartial z γ)) p) - 0 = _
  rw [ht, hzz, ← hd]
  ring

/-- The torus average of a shell sequence is a smooth shell field. -/
theorem averaged_radialShell {a b : ℝ} {f : ScalarField (Lift S)}
    (hf : DefectIncrementBounds.Shell a b f) (n : ℕ) :
    SmoothShell a b (averaged f n) :=
  ⟨PressureStream.torusAverage_contDiff (hf.smooth n),
    PressureStream.torusAverage_supported (hf.supported n)⟩

end MomentIntegration

/-! ## State fluxes and debt identities -/

/-- The swirl radial flux: the mean part plus the covariance entry `(0, 1)`. -/
noncomputable def thetaRadialFlux (c : Context (Lift S))
    (u : State (Lift S)) : ScalarField (Lift S) :=
  MeanIncrementBounds.thetaRadial c.base u.mean + u.covariance 0 1

/-- The swirl axial flux: the mean part plus the covariance entry `(2, 1)`. -/
noncomputable def thetaAxialFlux (c : Context (Lift S))
    (u : State (Lift S)) : ScalarField (Lift S) :=
  MeanIncrementBounds.thetaAxial c.base u.mean + u.covariance 2 1

/-- The axial radial flux: the mean part plus the covariance entry `(0, 2)`. -/
noncomputable def axialRadialFlux (c : Context (Lift S))
    (u : State (Lift S)) : ScalarField (Lift S) :=
  MeanIncrementBounds.axialRadial c.base u.mean + u.covariance 0 2

/-- The axial axial flux: the mean part plus the covariance entry `(2, 2)`. -/
noncomputable def axialAxialFlux (c : Context (Lift S))
    (u : State (Lift S)) : ScalarField (Lift S) :=
  MeanIncrementBounds.axialAxial c.base u.mean + u.covariance 2 2

/-- Smoothness, shell support and torus periodicity of the four fields of one momentum row. -/
structure FluxInputs (a b : ℝ) (u R Z T : ScalarField (Lift S)) : Prop where
  /-- The velocity sequence is smooth and supported in the common radial shell. -/
  velocity : DefectIncrementBounds.Shell a b u
  /-- The radial-flux sequence is smooth and supported in the common radial shell. -/
  radial : DefectIncrementBounds.Shell a b R
  /-- The axial-flux sequence is smooth and supported in the common radial shell. -/
  axial : DefectIncrementBounds.Shell a b Z
  /-- The stress sequence is smooth and supported in the common radial shell. -/
  stress : DefectIncrementBounds.Shell a b T
  /-- Each velocity field has the two torus periods. -/
  velocity_periodic : ∀ n, PressureStream.TorusPeriodicLift (u n)
  /-- Each radial-flux field has the two torus periods. -/
  radial_periodic : ∀ n, PressureStream.TorusPeriodicLift (R n)
  /-- Each axial-flux field has the two torus periods. -/
  axial_periodic : ∀ n, PressureStream.TorusPeriodicLift (Z n)
  /-- Each stress field has the two torus periods. -/
  stress_periodic : ∀ n, PressureStream.TorusPeriodicLift (T n)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- State radial moments are radial moments of the torus averages. -/
theorem state_radialMoment_eq (k : ℕ) (f : ScalarField (Lift S)) (n : ℕ) (s : S) :
    CorrectionState.radialMoment k f n s =
      IntegratedMeanBalances.radialMoment k (averaged f n) s :=
  MeanMomentBounds.pressureMass_radialWeighted k (f n) s

/-! ## All-jet debt bounds yield the improved signed bump order -/

section ClassBounds

open WeightedClasses MeanMomentBounds SignedStressPrimitive

/-- The projection onto the slow variable. -/
noncomputable def slowProjection : Lift S →L[ℝ] S :=
  (ContinuousLinearMap.fst ℝ S Plane).comp
    (ContinuousLinearMap.snd ℝ ℝ (S × Plane))

/-- The slow projection has norm at most one. -/
theorem norm_slowProjection_le : ‖slowProjection (S := S)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x.2.1‖ ≤ 1 * ‖x‖
  simp only [one_mul, Prod.norm_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

end ClassBounds

end NavierStokes.StateMomentBalances
