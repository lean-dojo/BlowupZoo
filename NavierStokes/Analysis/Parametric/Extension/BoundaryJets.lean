/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Analysis.Parametric.Rephase

public import NavierStokes.Analysis.Calculus.EvenSmoothDescent
import NavierStokes.Analysis.Calculus.Holomorphic.Family
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Axis jets without a negative squared-radius extension

A profile that is regular at the axis in the sense of Definition 3.2 of the paper extends smoothly
to `X = 0`. The derivatives in the squared radius are computed directly from an even function of the
signed radius. The `k`th jet is the `k`th iterate of the Hadamard quotient `f ↦ (1/2) ⨍₀ʳ f''`,
which is the derivative in `r²`. The jets are right derivatives at the axis and ordinary derivatives
at positive squared radius, so no extension to negative squared radius is needed.

Families holomorphic in a complex parameter keep their holomorphy and joint smoothness, and an
interior cutoff reduces families defined on `(-R, R)` to globally defined ones.

## Main definitions

* `radialJet`: the `k`th squared-radius jet.
* `interiorCutoff`: the even cutoff used for localization.

## Main results

* `radialJet_joint_contDiffOn_full`, `radialJet_holomorphic_full`, `radialJet_even_full`: the
  jets of a family on `(-R, R)` are smooth, holomorphic and even.
* `axisJet_eq_ordinary_full`: on `(0, R²)` the jet is an ordinary derivative.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 3.2; the proof of Lemma 5.1, Step 3: an even smooth function of `ξ` is smooth in
  `X = ξ²` on the half-interval.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff

namespace NavierStokes.BoundaryAxisJets

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The `k`th squared-radius jet of `F` on the signed radial variable, the `k`th iterate of the
Hadamard quotient `f ↦ (1/2) ⨍₀ʳ f''`. -/
@[expose] noncomputable def radialJet (F : ℝ × P → E) (k : ℕ) (r : ℝ) (z : P) : E :=
  EvenSmoothDescent.radialIterate (fun s ↦ F (s, z)) k r

/-- The `k`th squared-radius jet at `(X, z)`, evaluated at the radius `√X`. -/
@[expose] noncomputable def axisJet (F : ℝ × P → E) (k : ℕ) (p : ℝ × P) : E :=
  radialJet F k (Real.sqrt p.1) p.2

omit [CompleteSpace E] in
/-- Each radial jet is the Hadamard quotient of the previous one. -/
private theorem radialJet_succ (F : ℝ × P → E) (k : ℕ) (r : ℝ) (z : P) :
    radialJet F (k + 1) r z =
      EvenSmoothDescent.radialDerivative (fun s ↦ radialJet F k s z) r :=
  congrFun (EvenSmoothDescent.radialIterate_succ (fun s ↦ F (s, z)) k) r

omit [CompleteSpace E] in
/-- Radial jets of an even function are even. -/
theorem radialJet_even {F : ℝ × P → E} {z : P}
    (he : Function.Even (fun r ↦ F (r, z))) (k : ℕ) :
    Function.Even (fun r ↦ radialJet F k r z) :=
  EvenSmoothDescent.even_radialIterate he k

/-- At positive squared radius, the axis jet is an ordinary `k`th derivative of `Y ↦ F(√Y, z)`. -/
private theorem axisJet_eq_iteratedDeriv_pos {F : ℝ × P → E} {z : P}
    (hf : ContDiff ℝ ∞ (fun r ↦ F (r, z)))
    (he : Function.Even (fun r ↦ F (r, z))) (k : ℕ) {X : ℝ} (hX : 0 < X) :
    axisJet F k (X, z) = iteratedDeriv k (fun Y ↦ F (Real.sqrt Y, z)) X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    have hEq : (fun Y ↦ axisJet F k (Y, z)) =ᶠ[𝓝 X]
        iteratedDeriv k (fun Y ↦ F (Real.sqrt Y, z)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hX] with Y hY
      exact ih hY
    rw [iteratedDeriv_succ, ← hEq.deriv_eq]
    simp only [axisJet, radialJet_succ]
    exact (EvenSmoothDescent.hasDerivAt_descent_pos
      (EvenSmoothDescent.contDiff_radialIterate hf k) (radialJet_even he k) hX).deriv.symm

/-! ## Locality of the Hadamard iterates -/

/-- The segment `[0, 1]` rescales a point of `(-R, R)` into `(-R, R)`. -/
theorem scaled_mem_Ioo {R r t : ℝ} (hr : r ∈ Ioo (-R) R) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * r ∈ Ioo (-R) R := by
  have habs : |r| < R := abs_lt.mpr hr
  apply abs_lt.mp
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg r) ht.2).trans_lt habs

omit [CompleteSpace E] in
/-- The Hadamard quotient depends only on the function on `(-R, R)`. -/
private theorem radialDerivative_congr {R : ℝ} {f g : ℝ → E} (hfg : EqOn f g (Ioo (-R) R))
    {r : ℝ} (hr : r ∈ Ioo (-R) R) :
    EvenSmoothDescent.radialDerivative f r = EvenSmoothDescent.radialDerivative g r := by
  unfold EvenSmoothDescent.radialDerivative EvenSmoothDescent.average
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have htr := scaled_mem_Ioo hr ht'
  have heq : f =ᶠ[𝓝 (t * r)] g := by
    filter_upwards [isOpen_Ioo.mem_nhds htr] with x hx
    exact hfg hx
  exact heq.iteratedDeriv_eq 2

omit [CompleteSpace E] in
/-- Radial jets on `(-R, R)` depend only on the function there. -/
private theorem radialJet_congr {R : ℝ} {F G : ℝ × P → E} {z : P}
    (hfg : ∀ r ∈ Ioo (-R) R, F (r, z) = G (r, z)) (k : ℕ) :
    ∀ r ∈ Ioo (-R) R, radialJet F k r z = radialJet G k r z := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro r hr
    rw [radialJet_succ, radialJet_succ]
    exact radialDerivative_congr (fun s hs ↦ ih s hs) hr

/-! ## Joint smoothness of the signed radial pullbacks -/

section Joint

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

/-- The derivative of `F` in the radial variable. -/
noncomputable def radialPartial (F : ℝ × P → E) (p : ℝ × P) : E :=
  deriv (fun r ↦ F (r, p.2)) p.1

/-- One Hadamard quotient of `F` in the radial variable, with the parameter fixed. -/
noncomputable def reduceFamily (F : ℝ × P → E) (p : ℝ × P) : E :=
  EvenSmoothDescent.radialDerivative (fun r ↦ F (r, p.2)) p.1

omit [CompleteSpace E] [ProperSpace P] in
/-- The radial partial derivative of a smooth family is smooth on `univ ×ˢ U`. -/
private theorem radialPartial_contDiffOn {U : Set P} (hU : IsOpen U) {F : ℝ × P → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (radialPartial F) (univ ×ˢ U) := by
  intro p hp
  have hbase : ContDiffAt ℝ ∞ F p := hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp)
  have hG : ContDiffAt ℝ ∞ (fun w : (ℝ × P) × ℝ ↦ F (w.2, w.1.2)) (p, p.1) :=
    hbase.comp (p, p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have hD : ContDiffAt ℝ ∞
      (fun q : ℝ × P ↦ fderiv ℝ (fun r ↦ F (r, q.2)) q.1) p :=
    hG.fderiv contDiffAt_fst (by simp)
  exact (hD.clm_apply contDiffAt_const).contDiffWithinAt

omit [CompleteSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] in
/-- The Hadamard quotient as the integral `(1/2) ∫₀¹ ∂_r² F(t r, z) dt`. -/
private theorem reduceFamily_integral (F : ℝ × P → E) (p : ℝ × P) :
    reduceFamily F p = (1 / 2 : ℝ) •
      ∫ t in (0 : ℝ)..1, radialPartial (radialPartial F) (t * p.1, p.2) := by
  simp only [reduceFamily, EvenSmoothDescent.radialDerivative, EvenSmoothDescent.average,
    radialPartial, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_zero]

omit [CompleteSpace E] in
/-- The Hadamard quotient of a smooth family is jointly smooth. -/
private theorem reduceFamily_contDiffOn {U : Set P} (hU : IsOpen U) {F : ℝ × P → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (reduceFamily F) (univ ×ˢ U) := by
  let G : (ℝ × P) × ℝ → E := fun w ↦ radialPartial (radialPartial F) (w.2 * w.1.1, w.1.2)
  have hG : ContDiffOn ℝ ∞ G ((univ ×ˢ U) ×ˢ univ) :=
    (radialPartial_contDiffOn hU (radialPartial_contDiffOn hU hF)).comp
      ((contDiffOn_snd.mul contDiffOn_fst.fst).prodMk contDiffOn_fst.snd)
      (fun w hw ↦ ⟨mem_univ _, hw.1.2⟩)
  have hi := ParametricRephase.intervalIntegral_contDiffOn_of_joint G (univ ×ˢ U)
    (isOpen_univ.prod hU) hG 0 1 zero_le_one
  have hEq : reduceFamily F = fun p ↦ (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, G (p, t) :=
    funext (reduceFamily_integral F)
  rw [hEq]
  exact hi.const_smul (1 / 2 : ℝ)

omit [CompleteSpace E] in
/-- Radial jets of a smooth family are jointly smooth in the radius and the parameter. -/
theorem radialJet_joint_contDiffOn {U : Set P} (hU : IsOpen U) {F : ℝ × P → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ radialJet F k p.1 p.2) (univ ×ˢ U) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    have h := reduceFamily_contDiffOn hU ih
    simp only [radialJet_succ]
    exact h

end Joint

/-! ## Holomorphy is preserved by the radial derivative -/

section Holomorphic

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- The radial difference quotients converge in the supremum norm on every
compact parameter disk.  The holomorphic limit theorem therefore applies to
the radial derivative. -/
private theorem radialPartial_holomorphic {U : Set ℂ} (hU : IsOpen U) {F : ℝ × ℂ → B}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hhol : ∀ r : ℝ, DifferentiableOn ℂ (fun z ↦ F (r, z)) U) (r : ℝ) :
    DifferentiableOn ℂ (fun z ↦ radialPartial F (r, z)) U := by
  intro z hz
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let σ := ε / 2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hDisk : closedBall z σ ⊆ U :=
    (closedBall_subset_ball (by dsimp [σ]; linarith : σ < ε)).trans hεsub
  let V : ℝ → C(CauchyRestriction.Disk z σ, B) :=
    CompactSmoothFamily.family (closedBall z σ) F
  have hV : ContDiff ℝ ∞ V := contDiffOn_univ.mp
    (CompactSmoothFamily.contDiffOn_family_of_joint (closedBall z σ) univ U
      isOpen_univ hU hDisk F hF)
  have hval (s : ℝ) (w : CauchyRestriction.Disk z σ) : V s w = F (s, w) :=
    CompactSmoothFamily.family_apply_of_joint (closedBall z σ) hDisk F hF.continuousOn
      (mem_univ s) w
  have hd : HasDerivAt V (deriv V r) r :=
    ((contDiff_infty_iff_deriv.mp hV).1 r).hasDerivAt
  have hderiv (w : CauchyRestriction.Disk z σ) : deriv V r w = radialPartial F (r, w) := by
    have he := (ContinuousMap.evalCLM ℝ w).hasFDerivAt.comp_hasDerivAt r hd
    have heq : (fun s ↦ V s w) = fun s ↦ F (s, w) := funext fun s ↦ hval s w
    change HasDerivAt (fun s ↦ V s w) (deriv V r w) r at he
    rw [heq] at he
    exact he.deriv.symm
  let Q : ℝ → ℂ → B := fun t w ↦ t⁻¹ • (F (r + t, w) - F (r, w))
  have hlim : TendstoUniformlyOn Q (fun w ↦ radialPartial F (r, w)) (𝓝[≠] (0 : ℝ))
      (ball z σ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have ht := Metric.tendsto_nhds.mp hd.tendsto_slope_zero δ hδ
    filter_upwards [ht] with t ht
    intro w hw
    let w' : CauchyRestriction.Disk z σ := ⟨w, ball_subset_closedBall hw⟩
    have hb := (deriv V r - t⁻¹ • (V (r + t) - V r)).norm_coe_le_norm w'
    have hn : ‖radialPartial F (r, w) - Q t w‖ ≤
        ‖deriv V r - t⁻¹ • (V (r + t) - V r)‖ := by
      simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, hderiv,
        hval, Q, w'] using hb
    rw [dist_eq_norm]
    apply hn.trans_lt
    simpa only [dist_eq_norm, norm_sub_rev] using ht
  have hQ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), DifferentiableOn ℂ (Q t) (ball z σ) := by
    apply Filter.Eventually.of_forall
    intro t
    exact (((hhol (r + t)).sub (hhol r)).const_smul t⁻¹).mono
      (ball_subset_closedBall.trans hDisk)
  have hdiff := hlim.tendstoLocallyUniformlyOn.differentiableOn hQ isOpen_ball
  exact (hdiff.differentiableAt (Metric.ball_mem_nhds z hσ)).differentiableWithinAt

/-- The unit segment `[0, 1]` as a subtype. -/
abbrev Segment := ↥(Icc (0 : ℝ) 1)

/-- Integration over `[0, 1]` of a function on the segment, extended to `ℝ` by clamping with
Mathlib's `IccExtend`. It is complex linear in the function. -/
private noncomputable def segmentIntegral : C(Segment, B) →L[ℂ] B :=
  LinearMap.mkContinuous {
    toFun f := ∫ t in (0 : ℝ)..1, IccExtend zero_le_one f t
    map_add' f g := intervalIntegral.integral_add
      ((f.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable 0 1)
      ((g.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable 0 1)
    map_smul' c f := intervalIntegral.integral_smul c (IccExtend zero_le_one f)
  } 1 fun f ↦ by
    change ‖∫ t in (0 : ℝ)..1, IccExtend zero_le_one f t‖ ≤ 1 * ‖f‖
    simpa only [sub_zero, abs_one, mul_one, one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := IccExtend zero_le_one f) fun t _ ↦ f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)

omit [CompleteSpace B] in
/-- An integral over `[0, 1]` of a smooth family holomorphic in `z` is holomorphic. -/
private theorem intervalIntegral_holomorphic {U : Set ℂ} (hU : IsOpen U) {G : ℂ × ℝ → B}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ))
    (hhol : ∀ t : ℝ, DifferentiableOn ℂ (fun z ↦ G (z, t)) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in (0 : ℝ)..1, G (z, t)) U := by
  have hf := HolomorphicFamily.differentiableOn_family_of_joint (Icc (0 : ℝ) 1)
    U univ hU isOpen_univ (subset_univ _) G hG (fun t _ ↦ hhol t)
  have hi : DifferentiableOn ℂ
      (fun z ↦ segmentIntegral (CompactSmoothFamily.family (Icc (0 : ℝ) 1) G z)) U :=
    (segmentIntegral : C(Segment, B) →L[ℂ] B).differentiable.comp_differentiableOn hf
  apply hi.congr
  intro z hz
  change (∫ t in (0 : ℝ)..1, G (z, t)) =
    ∫ t in (0 : ℝ)..1, IccExtend zero_le_one (CompactSmoothFamily.family (Icc (0 : ℝ) 1) G z) t
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  rw [IccExtend_of_mem zero_le_one _ ht']
  exact (CompactSmoothFamily.family_apply_of_joint (Icc (0 : ℝ) 1)
    (subset_univ _) G hG.continuousOn hz ⟨t, ht'⟩).symm

/-- The Hadamard quotient of a family holomorphic in the parameter is holomorphic in it. -/
private theorem reduceFamily_holomorphic {U : Set ℂ} (hU : IsOpen U) {F : ℝ × ℂ → B}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hhol : ∀ r : ℝ, DifferentiableOn ℂ (fun z ↦ F (r, z)) U) (r : ℝ) :
    DifferentiableOn ℂ (fun z ↦ reduceFamily F (r, z)) U := by
  have hD := radialPartial_contDiffOn hU hF
  have hDhol := radialPartial_holomorphic hU hF hhol
  have hD2 := radialPartial_contDiffOn hU hD
  have hD2hol := radialPartial_holomorphic hU hD hDhol
  let G : ℂ × ℝ → B := fun p ↦ radialPartial (radialPartial F) (p.2 * r, p.1)
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ univ) :=
    hD2.comp ((contDiffOn_snd.mul contDiffOn_const).prodMk contDiffOn_fst)
      (fun p hp ↦ ⟨mem_univ _, hp.1⟩)
  have hi := (intervalIntegral_holomorphic hU hG (fun t ↦ hD2hol (t * r))).const_smul
    (1 / 2 : ℝ)
  have heq : (fun z ↦ reduceFamily F (r, z)) =
      (fun z ↦ (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, G (z, t)) :=
    funext fun z ↦ reduceFamily_integral F (r, z)
  rw [heq]
  exact hi

/-- Radial jets of a family holomorphic in the parameter are holomorphic in it. -/
private theorem radialJet_holomorphic {U : Set ℂ} (hU : IsOpen U) {F : ℝ × ℂ → B}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hhol : ∀ r : ℝ, DifferentiableOn ℂ (fun z ↦ F (r, z)) U) (k : ℕ) (r : ℝ) :
    DifferentiableOn ℂ (fun z ↦ radialJet F k r z) U := by
  induction k generalizing r with
  | zero => exact hhol r
  | succ k ih =>
    have h := reduceFamily_holomorphic hU (radialJet_joint_contDiffOn hU hF k) ih r
    simp only [radialJet_succ]
    exact h

/-! ## Mixed parameter jets -/

/-- The complex derivative of `F` in the parameter. -/
@[expose] noncomputable def complexPartial (F : ℝ × ℂ → B) (p : ℝ × ℂ) : B :=
  deriv (fun z ↦ F (p.1, z)) p.2

omit [CompleteSpace B] in
/-- The complex parameter derivative of a smooth holomorphic family is smooth. -/
theorem complexPartial_contDiffOn {S : Set ℝ} {U : Set ℂ} (hS : IsOpen S) (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (S ×ˢ U))
    (hhol : ∀ r ∈ S, DifferentiableOn ℂ (fun z ↦ F (r, z)) U) :
    ContDiffOn ℝ ∞ (complexPartial F) (S ×ˢ U) := by
  intro p hp
  have hbase := hF.contDiffAt ((hS.prod hU).mem_nhds hp)
  have hG : ContDiffAt ℝ ∞ (fun w : (ℝ × ℂ) × ℂ ↦ F (w.1.1, w.2)) (p, p.2) :=
    hbase.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hD : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ ↦ fderiv ℝ (fun z ↦ F (q.1, z)) q.2) p :=
    hG.fderiv contDiffAt_snd (by simp)
  apply ContDiffAt.contDiffWithinAt
  apply (hD.clm_apply
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × ℂ ↦ (1 : ℂ)) p)).congr_of_eventuallyEq
  filter_upwards [(hS.prod hU).mem_nhds hp] with q hq
  have hd := (((hhol q.1 hq.1).differentiableAt (hU.mem_nhds hq.2)).hasDerivAt.hasFDerivAt
    |>.restrictScalars ℝ).fderiv
  simp only [complexPartial, hd, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-! ## Interior localization retaining the full radial domain -/

/-- A smooth bump equal to `1` on radius `S` and supported in radius `(S + R)/2`. -/
noncomputable def interiorBump {R S : ℝ} (hS : 0 < S) (hSR : S < R) : ContDiffBump (0 : ℝ) where
  rIn := S
  rOut := (S + R) / 2
  rIn_pos := hS
  rIn_lt_rOut := by linarith

/-- The even cutoff `r ↦ ψ(r) ψ(-r)` built from `interiorBump`. -/
noncomputable def interiorCutoff {R S : ℝ} (hS : 0 < S) (hSR : S < R) (r : ℝ) : ℝ :=
  interiorBump hS hSR r * interiorBump hS hSR (-r)

/-- The interior cutoff vanishes near every point with `|r| ≥ R`. -/
private theorem interiorCutoff_eventually_zero {R S r : ℝ} (hS : 0 < S) (hSR : S < R)
    (hr : R ≤ |r|) :
    interiorCutoff hS hSR =ᶠ[𝓝 r] (fun _ ↦ 0) := by
  have hn : r ∉ tsupport (interiorBump hS hSR : ℝ → ℝ) := by
    rw [(interiorBump hS hSR).tsupport_eq]
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, interiorBump]
    linarith
  have hz := notMem_tsupport_iff_eventuallyEq.mp hn
  filter_upwards [hz] with t ht
  change interiorBump hS hSR t = 0 at ht
  simp only [interiorCutoff, ht, zero_mul]

/-- The family `F` multiplied by the interior cutoff in the radial variable. -/
noncomputable def interiorLocalized {R S : ℝ} (hS : 0 < S) (hSR : S < R)
    (F : ℝ × ℂ → B) (p : ℝ × ℂ) : B := interiorCutoff hS hSR p.1 • F p

omit [CompleteSpace B] in
/-- The localized family agrees with `F` for `|r| ≤ S`. -/
private theorem interiorLocalized_eq {R S r : ℝ} (hS : 0 < S) (hSR : S < R) (hr : |r| ≤ S)
    (F : ℝ × ℂ → B) (z : ℂ) : interiorLocalized hS hSR F (r, z) = F (r, z) := by
  have hp : r ∈ closedBall (0 : ℝ) (interiorBump hS hSR).rIn := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, interiorBump] using hr
  have hn : -r ∈ closedBall (0 : ℝ) (interiorBump hS hSR).rIn := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, interiorBump] using hr
  simp only [interiorLocalized, interiorCutoff, (interiorBump hS hSR).one_of_mem_closedBall hp,
    (interiorBump hS hSR).one_of_mem_closedBall hn, mul_one, one_smul]

omit [CompleteSpace B] in
/-- A family smooth on `(-R, R) ×ˢ U` localizes to a family smooth on `univ ×ˢ U`. -/
private theorem interiorLocalized_contDiffOn {R S : ℝ} (hS : 0 < S) (hSR : S < R)
    {U : Set ℂ} (hU : IsOpen U) {F : ℝ × ℂ → B}
    (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U)) :
    ContDiffOn ℝ ∞ (interiorLocalized hS hSR F) (univ ×ˢ U) := by
  intro p hp
  by_cases hr : |p.1| < R
  · have hc : ContDiff ℝ ∞ (interiorCutoff hS hSR) :=
      (interiorBump hS hSR).contDiff.mul ((interiorBump hS hSR).contDiff.comp contDiff_id.neg)
    exact ((hc.comp contDiff_fst).contDiffAt.smul
      (hF.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨abs_lt.mp hr, hp.2⟩))).contDiffWithinAt
  · have hz := (interiorCutoff_eventually_zero hS hSR (le_of_not_gt hr)).comp_tendsto
      (continuous_fst.tendsto p)
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × ℂ ↦ (0 : B)) p).congr_of_eventuallyEq
    filter_upwards [hz] with q hq
    change interiorCutoff hS hSR q.1 = 0 at hq
    simp only [interiorLocalized, hq, zero_smul]

omit [CompleteSpace B] in
/-- A family even on `(-R, R)` localizes to an even family. -/
private theorem interiorLocalized_even {R S : ℝ} (hS : 0 < S) (hSR : S < R) {F : ℝ × ℂ → B} {z : ℂ}
    (he : ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) :
    Function.Even (fun r ↦ interiorLocalized hS hSR F (r, z)) := by
  intro r
  have hc : interiorCutoff hS hSR (-r) = interiorCutoff hS hSR r := by cas
  by_cases hr : |r| < R
  · simp only [interiorLocalized, hc, he r (abs_lt.mp hr)]
  · have hz := (interiorCutoff_eventually_zero hS hSR (le_of_not_gt hr)).eq_of_nhds
    simp only [interiorLocalized, hc, hz, zero_smul]

omit [CompleteSpace B] in
/-- The localized family is holomorphic in the parameter. -/
private theorem interiorLocalized_holomorphic {R S : ℝ} (hS : 0 < S) (hSR : S < R)
    {U : Set ℂ} {F : ℝ × ℂ → B}
    (hhol : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z ↦ F (r, z)) U) (r : ℝ) :
    DifferentiableOn ℂ (fun z ↦ interiorLocalized hS hSR F (r, z)) U := by
  by_cases hr : |r| < R
  · exact (hhol r (abs_lt.mp hr)).const_smul (interiorCutoff hS hSR r)
  · have hz := (interiorCutoff_eventually_zero hS hSR (le_of_not_gt hr)).eq_of_nhds
    simp only [interiorLocalized, hz, zero_smul]
    exact differentiableOn_const _

omit [CompleteSpace B] in
/-- Radial jets of the localized family agree with those of `F` on `(-S, S)`. -/
private theorem radialJet_interiorLocalized_eq {R S : ℝ} (hS : 0 < S) (hSR : S < R)
    (F : ℝ × ℂ → B) (z : ℂ) (k : ℕ) {r : ℝ} (hr : r ∈ Ioo (-S) S) :
    radialJet (interiorLocalized hS hSR F) k r z = radialJet F k r z :=
  radialJet_congr (fun _ hs ↦ interiorLocalized_eq hS hSR (abs_lt.mpr hs).le F z) k r hr

/-- Every point of `(-R, R)` lies in a smaller interval `(-S, S)` with `0 < S < R`. -/
private theorem exists_interior_radius {R r : ℝ} (hR : 0 < R) (hr : r ∈ Ioo (-R) R) :
    ∃ S, ∃ _ : 0 < S, ∃ _ : S < R, r ∈ Ioo (-S) S :=
  ⟨(|r| + R) / 2, by positivity, by linarith [abs_lt.mpr hr],
    abs_lt.mp (by linarith [abs_lt.mpr hr])⟩

omit [CompleteSpace B] in
/-- No radial radius is lost: localization is chosen around each interior
point while the canonical jet itself remains unchanged. -/
theorem radialJet_joint_contDiffOn_full {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ radialJet F k p.1 p.2) (Ioo (-R) R ×ˢ U) := by
  intro p hp
  obtain ⟨S, hS, hSR, hpS⟩ := exists_interior_radius hR hp.1
  have hg := radialJet_joint_contDiffOn hU (interiorLocalized_contDiffOn hS hSR hU hF) k
  have hlocal : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ radialJet F k q.1 q.2) (Ioo (-S) S ×ˢ U) :=
    (hg.mono (Set.prod_mono (subset_univ _) (Subset.refl _))).congr
      (fun q hq ↦ (radialJet_interiorLocalized_eq hS hSR F q.2 k hq.1).symm)
  exact (hlocal.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨hpS, hp.2⟩)).contDiffWithinAt

/-- Radial jets of a family smooth and holomorphic on `(-R, R) ×ˢ U` are holomorphic in the
parameter. -/
theorem radialJet_holomorphic_full {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U))
    (hhol : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z ↦ F (r, z)) U) (k : ℕ)
    {r : ℝ} (hr : r ∈ Ioo (-R) R) : DifferentiableOn ℂ (fun z ↦ radialJet F k r z) U := by
  obtain ⟨S, hS, hSR, hrS⟩ := exists_interior_radius hR hr
  have hg := radialJet_holomorphic hU (interiorLocalized_contDiffOn hS hSR hU hF)
    (interiorLocalized_holomorphic hS hSR hhol) k r
  exact hg.congr (fun z _ ↦ (radialJet_interiorLocalized_eq hS hSR F z k hrS).symm)

omit [CompleteSpace B] in
/-- Radial jets of a family even on `(-R, R)` are even there. -/
theorem radialJet_even_full {R : ℝ} (hR : 0 < R) {F : ℝ × ℂ → B} {z : ℂ}
    (he : ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) (k : ℕ)
    {r : ℝ} (hr : r ∈ Ioo (-R) R) : radialJet F k (-r) z = radialJet F k r z := by
  obtain ⟨S, hS, hSR, hrS⟩ := exists_interior_radius hR hr
  have hnS : -r ∈ Ioo (-S) S := by constructor <;> linarith [hrS.1, hrS.2]
  rw [← radialJet_interiorLocalized_eq hS hSR F z k hnS,
    ← radialJet_interiorLocalized_eq hS hSR F z k hrS]
  exact radialJet_even (interiorLocalized_even hS hSR he) k r

/-- On `(0, R²)` the axis jet is an ordinary derivative of `Y ↦ F(√Y, z)`. -/
theorem axisJet_eq_ordinary_full {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U))
    (he : ∀ z ∈ U, ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) (k : ℕ)
    {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2)) {z : ℂ} (hz : z ∈ U) :
    axisJet F k (X, z) = iteratedDeriv k (fun Y ↦ F (Real.sqrt Y, z)) X := by
  have hsqrt : Real.sqrt X < R := by nlinarith [Real.sq_sqrt hX.1.le, Real.sqrt_nonneg X, hX.2]
  obtain ⟨S, hS, hSR, hroot⟩ :=
    exists_interior_radius hR ⟨by linarith [Real.sqrt_nonneg X], hsqrt⟩
  let G := interiorLocalized hS hSR F
  have hG : ContDiff ℝ ∞ (fun r ↦ G (r, z)) := contDiffOn_univ.mp
    ((interiorLocalized_contDiffOn hS hSR hU hF).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun r _ ↦ ⟨mem_univ r, hz⟩)
  have hgerm : (fun r ↦ G (r, z)) =ᶠ[𝓝 (Real.sqrt X)] (fun r ↦ F (r, z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hroot] with r hr
    exact interiorLocalized_eq hS hSR (abs_lt.mpr hr).le F z
  change radialJet F k (Real.sqrt X) z = _
  rw [← radialJet_interiorLocalized_eq hS hSR F z k hroot]
  exact (axisJet_eq_iteratedDeriv_pos hG (interiorLocalized_even hS hSR (he z hz)) k hX.1).trans
    ((hgerm.comp_tendsto (Real.continuous_sqrt.tendsto X)).iteratedDeriv_eq k)

end Holomorphic

end NavierStokes.BoundaryAxisJets
