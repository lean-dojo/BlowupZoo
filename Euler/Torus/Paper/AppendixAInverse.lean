/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixAInverse.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PhysicalJetData
public import Euler.Torus.Fourier.PeriodicLerayHigherJets
public import Euler.Torus.Paper.MeanStatements

/-!
# Theorem A.1: the Hölder inverse of the endpoint problem on the time interval `[0, 1]`

## Motivation

Theorem A.1 of the paper (Appendix A) solves the endpoint problem (4.9) on the normalized
interval `[0, 1]`: for coefficients `K(t, a)` and `Ω(t, a)` and a source `L`, find a
divergence-free displacement `z` with `z(0) = z(1) = 0`, a divergence-free field `c` that does
not depend on time and a gradient `∇φ` with `K zₜ - J(Ω zₜ) + L = c + ∇φ`, where
`(Jf)(t) = ∫₀ᵗ f`. Theorem 4.2 reduces to it by rescaling time, and Theorem 4.2 gives the mean
correction of every step of the construction: the condition at the final time selects the
initial velocity of the correction. Does the library prove Theorem A.1 with its uniqueness,
its estimate (A.3) and its statement on smooth data? This module states it in the paper's
form. Neither main theorem uses this module.

## The idea

Write `v = zₜ`. The condition `z(1) = 0` says that `v` has mean zero in time at every label.
Projecting the equation on the divergence-free fields removes the gradient, and subtracting
the mean in time removes `c`. What is left is an equation `ℛ(Bv) = -ℛL` for the operator
`B = K - JΩ` on paths in time, and the hypothesis (A.2), read for the path `z = Jv`, says that
`B` is coercive on paths of mean zero. The freezing lemma A.2 for paths then gives a unique
`v`, bounded in the Hölder norm in space with values in `L²` in time. To get a velocity that
is continuous in time one solves, at each time, the equation `ℙ(K(t)v) = c + ℙJ(Ωv) - ℙL`,
whose right side is already continuous, with the freezing lemma for `ℝ³` and the ellipticity
`K ≥ κ`. The two solutions agree for almost every time, by ellipticity. The gradient is then
what is left of the equation. For smooth data the same two steps are repeated for all
derivatives.

## Main results

* **definition** `TorusEuler.EndpointCoefficientC1Bound`: a curve `K(t)` of half-Hölder fields
  of matrices is continuous on `[0, 1]`, and at each time its values are at most `C₀` and its
  first derivatives in space at most `C₁`.
* **definition** `TorusEuler.EndpointSobolevEnergyBound`: the coercivity (A.2), for the path
  `z = Jv` of a square-integrable `v` of mean zero.
* **lemma** `TorusEuler.endpointMixedPathCoefficient_inner_eq_sobolevEnergy`: for a path `v` of
  mean zero, `⟨(K - JΩ)v, v⟩ = ∫₀¹ (Kv·v + Ωv·Jv) dt`; so (A.2) is the coercivity of
  `K - JΩ` on paths.
* **lemma** `TorusEuler.paperTheoremA1`: Theorem A.1. There is a constant `C` such that, for
  all coefficients with these bounds, with `K ≥ κ > 0` and (A.2) with `μ > 0`, and every source
  that is continuous in time with half-Hölder values, the problem has a solution with
  `sup‖zₜ‖ ≤ C (2 + κ⁻¹ + μ⁻¹ + K₀ + K₁ + Ω₀ + Ω₁)^291 sup‖L‖`; the gradient has a periodic
  potential of mean zero; the velocity, the displacement, `c` and the gradient are unique; and
  if `K`, `Ω` and `L` are smooth on `[0, 1] × ℝ³`, so are `z`, `c` and the gradient.
* **lemma** `TorusEuler.exists_paperA1_smoothSolution`: for smooth data, a solution of the
  projected problem whose velocity is smooth on `[0, 1] × ℝ³`.

## Relations

The solution, its bound and its uniqueness come from
`TorusEuler.paperMeanIntegratedInverse_of_coercivity`, and the potential from
`TorusEuler.PaperMeanIntegratedSolution.exists_potential`
(`Euler.Torus.Paper.MeanStatements`); the record `TorusEuler.PaperMeanIntegratedSolution` is
the velocity form of the problem. The smooth solution is
`TorusEuler.exists_endpointJointVelocity_of_matchedSpatialData`
(`Euler.Torus.Endpoint.PhysicalMeanSolve`), fed with the derivatives of the data from
`TorusEuler.exists_endpointSlabHalfHolderJets` (`Euler.Torus.Endpoint.PhysicalJetData`). The
operator `K - JΩ` is `TorusEuler.endpointMixedPathCoefficient`. The two cases of the freezing
lemma are stated in `Euler.Torus.Paper.AppendixAFreezingHolder`.
`Euler.Torus.Paper.AppendixARecovery` imports this module and shows that a solution of the
equation with a gradient, as the paper writes it, is the solution found here.

## What stays open

The interval is `[0, 1]`; the passage to `[0, T]`, `T ≤ 1`, is in the statements of Theorem
4.2. The coefficients are measured by suprema of their values and of their first derivatives,
a `C¹` norm, where the paper uses the norm of `C^{1,1/2}`; the power is `291` and `C` is not
computed. `K` is not assumed symmetric and `Ω` is not assumed skew: only `K ≥ κ` and (A.2) are
used. That the coefficients of a flow satisfy (A.2) is Lemma 4.1 and belongs to the statements
of Section 4.
-/

@[expose] public section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "Path" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) 1))
local notation "TM" => volume.restrict (Ioc (0 : ℝ) 1)
local notation "I" => Icc (0 : ℝ) 1
local notation "LSlab" => Set.prod (Icc (0 : ℝ) 1) (univ : Set Vec3)
local notation "S" => endpointHalfHolderSolenoidal
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "V½" => HalfHolder A Vec3
local notation "KMix" => HalfHolder A (Path →L[ℝ] Path)
local notation "P" => endpointStrongSpatialProjection

/-- The divergence-free half-Hölder fields on the torus, as a normed group with the
half-Hölder norm. -/
instance : NormedAddCommGroup S := inferInstance
/-- The divergence-free half-Hölder fields on the torus, as a real normed space. -/
instance : NormedSpace ℝ S := inferInstance

/-- The coefficient norm bound supplied by one value and one spatial
derivative bound on the periodic lift. `EndpointCoefficientC1Bound K C₀ C₁` says that `C₀` and
`C₁` are not negative, that `K` is continuous on `[0, 1]` as a curve of half-Hölder fields of
matrices on the torus, and that at each time of `[0, 1]` the lift of `K(t)` to `ℝ³` is
differentiable with `|K| ≤ C₀` and `|DK| ≤ C₁` everywhere. The sum `C₀ + C₁` plays the role of
the norm of the coefficient in the quantity `Q` of Theorem A.1. -/
def EndpointCoefficientC1Bound (K : ℝ → K½) (C₀ C₁ : ℝ) : Prop :=
  0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ContinuousOn K I ∧
  ∀ t ∈ I,
    let k := fun x => HalfHolder.eval (toUnitTorus x) (K t)
    Differentiable ℝ k ∧ ∀ x, ‖k x‖ ≤ C₀ ∧ ‖fderiv ℝ k x‖ ≤ C₁

/-- The zero-trace Sobolev test path is represented by the primitive of
its mean-zero square-integrable derivative. `EndpointSobolevEnergyBound K Ω μ` is the coercivity
(A.2): for every point `a` of the torus and every `v` in `L²((0, 1]; ℝ³)` with `∫₀¹ v = 0`,
`μ ‖v‖² ≤ ∫₀¹ (K(t, a)v·v + Ω(t, a)v·Jv) dt`, where `Jv(t) = ∫₀ᵗ v`. The paths `z = Jv` with
such `v` are the paths of `H¹₀` of the paper, and `v = zₜ`. -/
def EndpointSobolevEnergyBound (K Ω : ℝ → K½) (μ : ℝ) : Prop :=
  ∀ a (v : Path), endpointIntegral 1 v = 0 →
    μ * ‖v‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1,
      (⟪HalfHolder.eval a (K t) (v t), v t⟫_ℝ +
       ⟪HalfHolder.eval a (Ω t) (v t), endpointPrimitive v t⟫_ℝ)

set_option maxHeartbeats 1800000 in
/-- Integration by parts identifies the mixed compression energy with
the Sobolev quadratic form in (A.2). Let `Kmix` and `Ωmix` be the operators on paths that act at
almost every time by the matrices `K(t, a)` and `Ω(t, a)`. Then, for a path `v` with
`∫₀¹ v = 0`, the quadratic form of the operator `K - JΩ` at the label `a` is
`⟨(K - JΩ)v, v⟩ = ∫₀¹ (K v·v + Ω v·Jv) dt`. So the hypothesis (A.2) is the coercivity that the
freezing lemma for paths asks of `K - JΩ`. The proof uses that `J` is minus its own adjoint on
paths of mean zero, `⟨Jw, v⟩ = -⟨w, Jv⟩`. -/
theorem endpointMixedPathCoefficient_inner_eq_sobolevEnergy
    (K Ω : ℝ → K½) (Kmix Ωmix : KMix) (a : A) (v : Path)
    (hv : endpointIntegral 1 v = 0)
    (hK : (fun t => HalfHolder.eval a Kmix v t) =ᵐ[TM]
      fun t => HalfHolder.eval a (K t) (v t))
    (hΩ : (fun t => HalfHolder.eval a Ωmix v t) =ᵐ[TM]
      fun t => HalfHolder.eval a (Ω t) (v t)) :
    ⟪HalfHolder.eval a (endpointMixedPathCoefficient zero_le_one Kmix Ωmix) v, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        (⟪HalfHolder.eval a (K t) (v t), v t⟫_ℝ +
         ⟪HalfHolder.eval a (Ω t) (v t), endpointPrimitive v t⟫_ℝ) := by
  rw [endpointMixedPathCoefficient_eval, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, endpointPrimitiveLp_inner_eq_neg_inner zero_le_one _ _ hv, sub_neg_eq_add]
  let Jv := endpointPrimitiveLp zero_le_one v
  let Kv := HalfHolder.eval a Kmix v
  let Ωv := HalfHolder.eval a Ωmix v
  change ⟪Kv, v⟫_ℝ + ⟪Ωv, Jv⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner Kv v)
    (L2.integrable_inner Ωv Jv), intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [hK, hΩ, endpointPrimitiveLp_apply_ae zero_le_one v] with t hk hω hj
  change ⟪Kv t, v t⟫_ℝ + ⟪Ωv t, Jv t⟫_ℝ = _
  rw [show Kv t = _ from hk, show Ωv t = _ from hω, show Jv t = _ from hj]

private theorem appendixCoefficient_caps {K : ℝ → K½} {C₀ C₁ : ℝ}
    (h : EndpointCoefficientC1Bound K C₀ C₁) :
    (∀ t ∈ I, ‖K t‖ ≤ C₀ + 2 * C₁) ∧
    ∀ t ∈ I, ∀ a b : A, ‖HalfHolder.eval a (K t) - HalfHolder.eval b (K t)‖ ≤ 2 * C₁ * dist a b := by
  exact endpointHalfHolderCaps_of_lift_gradient (T := 1) h.1 h.2.1 K
    (fun t x => HalfHolder.eval (toUnitTorus x) (K t)) (fun _ _ _ => rfl)
    (fun t ht => (h.2.2.2 t ht).1)
    (fun t ht x => ((h.2.2.2 t ht).2 x).1)
    (fun t ht x => ((h.2.2.2 t ht).2 x).2)

private theorem integratedMomentAgreement {v : ℝ → S} {Ω Ω' : ℝ → K½}
    (hΩ : EqOn Ω' Ω I) {t : ℝ} (ht : t ∈ I) :
    endpointPrimitive (fun r => (Ω' r).coefficientMul (v r).val) t =
      endpointPrimitive (fun r => (Ω r).coefficientMul (v r).val) t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro r hr
  change (Ω' r).coefficientMul (v r).val = (Ω r).coefficientMul (v r).val
  rw [hΩ ⟨hr.1, hr.2.trans ht.2⟩]

set_option maxHeartbeats 4800000 in
/-- Smooth coefficients and forcing give a jointly smooth integrated
solution on the exact normalized closed interval. Let `K` and `Ω` satisfy
`EndpointCoefficientC1Bound`, `K ≥ κ > 0` and (A.2) with `μ > 0`, and let the lifts of `K`, `Ω`
and of the source be smooth on `[0, 1] × ℝ³`. Then the projected problem has a solution
(`PaperMeanIntegratedSolution`) whose velocity is smooth on `[0, 1] × ℝ³`. `paperTheoremA1`
uses it, with uniqueness, for its last assertion. The proof takes all derivatives in space of
the three data as half-Hölder curves, checks the coercivity of `K - JΩ` by
`endpointMixedPathCoefficient_inner_eq_sobolevEnergy`, and applies
`exists_endpointJointVelocity_of_matchedSpatialData`. -/
theorem exists_paperA1_smoothSolution {K Ω : ℝ → K½} {src : ℝ → V½}
    {κ μ K₀ K₁ Ω₀ Ω₁ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hK : EndpointCoefficientC1Bound K K₀ K₁) (hΩ : EndpointCoefficientC1Bound Ω Ω₀ Ω₁)
    (hPos : ∀ t ∈ I, ∀ a v, κ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a (K t) v, v⟫_ℝ)
    (hEnergy : EndpointSobolevEnergyBound K Ω μ)
    (hsK : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (K z.1)) LSlab)
    (hsΩ : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (Ω z.1)) LSlab)
    (hsL : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (src z.1)) LSlab) :
    ∃ s : PaperMeanIntegratedSolution 1 K Ω src,
      ContDiffOn ℝ ∞ (Function.uncurry (endpointPhysicalLabelVelocity s.velocity)) LSlab := by
  have hper (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℝ → HalfHolder A E) (t : ℝ) :
      SpatiallyPeriodic (fun x => HalfHolder.eval (toUnitTorus x) (f t)) := by
    intro k x
    change HalfHolder.eval (toUnitTorus (x + latticeVector k)) (f t) = _
    rw [(toUnitTorus_eq_iff _ _).mpr ⟨k, rfl⟩]
  -- all derivatives in space of the three smooth data, as curves of half-Hölder fields
  obtain ⟨Jk⟩ := exists_endpointSlabHalfHolderJets zero_lt_one coordinateDirection _ hsK
    (fun t _ => hper _ K t)
  obtain ⟨Jω⟩ := exists_endpointSlabHalfHolderJets zero_lt_one coordinateDirection _ hsΩ
    (fun t _ => hper _ Ω t)
  obtain ⟨Jl⟩ := exists_endpointSlabHalfHolderJets zero_lt_one coordinateDirection _ hsL
    (fun t _ => hper _ src t)
  have hEq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℝ → HalfHolder A E)
      (J : EndpointSlabHalfHolderJets 1 coordinateDirection
        (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (f z.1))) :
      EqOn (J.curve []) f I := by
    intro t ht
    apply HalfHolder.ext
    intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    exact J.eval_lift [] t ht x
  have hKeq := hEq _ K Jk
  have hΩeq := hEq _ Ω Jω
  have hLeq := hEq _ src Jl
  -- the same data as operators on paths in time, with their derivatives in space
  obtain ⟨Kmix, hKa, hKd⟩ := exists_endpointMixedCoefficient_jets Jk
  obtain ⟨Ωmix, hΩa, hΩd⟩ := exists_endpointMixedCoefficient_jets Jω
  obtain ⟨Lmix, hLa, hLd⟩ := exists_endpointMixedSource_jets zero_le_one Jl
  -- Lipschitz constants, the bound and the ellipticity of the coefficients
  have hKl := (appendixCoefficient_caps hK).2
  have hΩl := (appendixCoefficient_caps hΩ).2
  have hkL : 0 ≤ 2 * K₁ := mul_nonneg zero_le_two hK.2.1
  have hωL : 0 ≤ 2 * Ω₁ := mul_nonneg zero_le_two hΩ.2.1
  have hKlip t (ht : t ∈ I) a b :
      ‖HalfHolder.eval a (Jk.curve [] t) - HalfHolder.eval b (Jk.curve [] t)‖ ≤
        2 * K₁ * dist a b := by rw [hKeq ht]; exact hKl t ht a b
  have hΩlip t (ht : t ∈ I) a b :
      ‖HalfHolder.eval a (Jω.curve [] t) - HalfHolder.eval b (Jω.curve [] t)‖ ≤
        2 * Ω₁ * dist a b := by rw [hΩeq ht]; exact hΩl t ht a b
  have hKbound t (ht : t ∈ I) : ‖(Jk.curve [] t).val.1‖ ≤ K₀ + 2 * K₁ := by
    rw [hKeq ht]
    exact (norm_fst_le (K t).val).trans ((appendixCoefficient_caps hK).1 t ht)
  have hKpos t (ht : t ∈ I) a v :
      κ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a (Jk.curve [] t) v, v⟫_ℝ := by
    rw [hKeq ht]
    exact hPos t ht a v
  have hLip := norm_endpointMixedPathCoefficient_sub_le zero_le_one (Kmix []) (Ωmix [])
    (norm_endpointMixedCoefficient_sub_le_of_timeSlices hkL (Kmix []) (Jk.curve [])
      hKlip (hKa []))
    (norm_endpointMixedCoefficient_sub_le_of_timeSlices hωL (Ωmix []) (Jω.curve [])
      hΩlip (hΩa []))
  have hA (kin : ℝ → K½) (c : KMix) (z : ℝ → K½)
      (hz : EqOn z kin I) (a : A) (v : Path)
      (hc : (fun t => HalfHolder.eval a c v t) =ᵐ[TM]
        fun t => HalfHolder.eval a (z t) (v t)) :
      (fun t => HalfHolder.eval a c v t) =ᵐ[TM]
        fun t => HalfHolder.eval a (kin t) (v t) := by
    filter_upwards [hc, ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr hmem
    change HalfHolder.eval a c v r = _ at hr ⊢
    rw [hr, hz (Ioc_subset_Icc_self hmem)]
  -- the coercivity of `K - JΩ` on paths of mean zero, from (A.2)
  have hMixPos a v (hv : endpointIntegral 1 v = 0) :
      μ * ‖v‖ ^ 2 ≤
        ⟪HalfHolder.eval a (endpointMixedPathCoefficient zero_le_one (Kmix []) (Ωmix [])) v, v⟫_ℝ := by
    rw [endpointMixedPathCoefficient_inner_eq_sobolevEnergy K Ω _ _ a v hv
      (hA K _ _ hKeq a v (hKa [] a v)) (hA Ω _ _ hΩeq a v (hΩa [] a v))]
    exact hEnergy a v hv
  -- the jointly smooth velocity `g` and the constant `c` of the projected problem
  obtain ⟨g, c, hg, hJoint, hProj, _, hEnd⟩ :=
    exists_endpointJointVelocity_of_matchedSpatialData zero_lt_one Kmix Ωmix Lmix
      Jk.curve Jω.curve Jl.curve Jk.smooth Jω.smooth Jl.smooth
      (fun q => ae_of_all _ (hLa q)) (fun q => ae_of_all _ (hKa q))
      (fun q => ae_of_all _ (hΩa q)) hKd hΩd hLd
      hκ hkL hKlip hKpos hKbound hμ (add_nonneg hkL (mul_nonneg zero_le_one hωL)) hLip hMixPos
  refine ⟨⟨g, c, hg.continuousOn, hEnd, ?_⟩, hJoint⟩
  intro t ht
  specialize hProj t ht
  rw [hKeq ht, hLeq ht, integratedMomentAgreement hΩeq ht] at hProj
  simp only [paperMeanIntegratedMomentum, map_add, map_sub, hProj]
  abel

private theorem paperA1_smoothData_conclusions
    {K Ω : ℝ → K½} {src : ℝ → V½} (s : PaperMeanIntegratedSolution 1 K Ω src)
    (hΩc : ContinuousOn Ω I) (G : ℝ → V½) (hG : ∀ t ∈ I, paperMeanIntegratedMomentum K Ω src s.velocity t =
      (s.constant : V½) + G t)
    (hJoint : ContDiffOn ℝ ∞ (Function.uncurry (endpointPhysicalLabelVelocity s.velocity)) LSlab)
    (hsK : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (K z.1)) LSlab)
    (hsΩ : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (Ω z.1)) LSlab)
    (hsL : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (src z.1)) LSlab) :
    ContDiffOn ℝ ∞ (Function.uncurry (endpointPhysicalLabelVelocity (endpointPrimitive s.velocity))) LSlab ∧
    ContDiff ℝ ∞ (fun x => HalfHolder.eval (toUnitTorus x) s.constant.val) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (G z.1)) LSlab := by
  let v := endpointPhysicalLabelVelocity s.velocity
  let omegaField (z : ℝ × Vec3) := HalfHolder.eval (toUnitTorus z.2) (Ω z.1)
  let ωv (t : ℝ) (x : Vec3) := omegaField (t, x) (v t x)
  have hωv : ContDiffOn ℝ ∞ (Function.uncurry ωv) LSlab := hsΩ.clm_apply hJoint
  have hPrim := contDiffOn_endpointPhysicalJointPrimitive zero_lt_one hJoint
  have hΩPrim := contDiffOn_endpointPhysicalJointPrimitive zero_lt_one hωv
  let r (z : ℝ × Vec3) := HalfHolder.eval (toUnitTorus z.2)
    (paperMeanIntegratedMomentum K Ω src s.velocity z.1)
  have hΩE (t : ℝ) (ht : t ∈ I) (x : Vec3) :
      HalfHolder.eval (toUnitTorus x)
        (endpointPrimitive (fun r => (Ω r).coefficientMul (s.velocity r).val) t) =
        endpointPrimitive (fun r => ωv r x) t := by
    have hCont : ContinuousOn (fun r => (Ω r).coefficientMul (s.velocity r).val) I := by
      exact (HalfHolder.coefficientMulL.continuous.comp_continuousOn hΩc).clm_apply
        (endpointHalfHolderSolenoidal.subtypeL.continuous.comp_continuousOn s.continuous)
    have hi : IntervalIntegrable (fun r => (Ω r).coefficientMul (s.velocity r).val) volume 0 t :=
      (hCont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    simpa only [endpointPrimitive, HalfHolder.eval_coefficientMul, ωv, omegaField, v, endpointPhysicalLabelVelocity]
      using ((HalfHolder.eval (toUnitTorus x)).intervalIntegral_comp_comm hi).symm
  have hR : ContDiffOn ℝ ∞ r LSlab := by
    refine (((hsK.clm_apply hJoint).sub hΩPrim).add hsL).congr ?_
    intro z hz
    simp only [r, paperMeanIntegratedMomentum, map_add, map_sub, HalfHolder.eval_coefficientMul, hΩE _ hz.1]
    rfl
  have hc0 : P (paperMeanIntegratedMomentum K Ω src s.velocity 0) = s.constant :=
    s.projected 0 ⟨le_rfl, zero_le_one⟩
  have hcSlice : ContDiff ℝ ∞ (fun x => r (0, x)) :=
    contDiffOn_univ.mp (hR.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨⟨le_rfl, zero_le_one⟩, mem_univ x⟩))
  have hc : ContDiff ℝ ∞ (fun x => HalfHolder.eval (toUnitTorus x) s.constant.val) := by
    rw [← hc0]
    let f0 := paperMeanIntegratedMomentum K Ω src s.velocity 0
    change ContDiff ℝ ∞ (fun x => HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray f0))
    rw [← periodicLerayHolderLift_pullback f0]
    apply contDiff_infty.mpr
    intro n
    have hPer : SpatiallyPeriodic (fun x => r (0, x)) := by
      intro k x
      exact congrArg (fun a => HalfHolder.eval a (paperMeanIntegratedMomentum K Ω src s.velocity 0))
        ((toUnitTorus_eq_iff _ _).mpr ⟨k, rfl⟩)
    exact (spatialHolderHalf_periodicLerayHolderLift hPer
      (spatialHolderHalf_of_contDiff_periodic hcSlice hPer n)).1.1
  refine ⟨?_, hc, ?_⟩
  · refine hPrim.congr ?_
    intro z hz
    let ev := (HalfHolder.eval (toUnitTorus z.2)).comp endpointHalfHolderSolenoidal.subtypeL
    let : CompleteSpace S := isClosed_endpointHalfHolderSolenoidal.completeSpace_coe
    have hi : IntervalIntegrable s.velocity volume 0 z.1 :=
      (s.continuous.mono (Icc_subset_Icc_right hz.1.2)).intervalIntegrable_of_Icc hz.1.1
    exact (ev.intervalIntegral_comp_comm hi).symm
  · refine (hR.sub (hc.comp contDiff_snd).contDiffOn).congr ?_
    intro z hz
    have h := congrArg (HalfHolder.eval (toUnitTorus z.2)) (hG z.1 hz.1)
    rw [map_add] at h
    dsimp only [r, Function.comp_apply]
    rw [h, add_sub_cancel_left]

end

end TorusEuler

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "Path" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) 1))
local notation "I" => Icc (0 : ℝ) 1
local notation "LSlab" => Set.prod (Icc (0 : ℝ) 1) (univ : Set Vec3)
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "V½" => HalfHolder A Vec3

set_option maxHeartbeats 5500000 in
/-- Theorem A.1. The integrated spatially solenoidal velocity on
`[0,1]` gives the displacement with both zero traces and a unique
time-independent solenoidal constant and pressure gradient. Smooth
data give jointly smooth conclusions on the same closed slab.

There is a constant `C ≥ 0` with the following property. Let `K` and `Ω` be curves of
half-Hölder fields of matrices on the torus with `EndpointCoefficientC1Bound K K₀ K₁` and
`EndpointCoefficientC1Bound Ω Ω₀ Ω₁`, with `K(t, a)w·w ≥ κ|w|²`, `κ > 0`, and with the coercivity
(A.2) for `μ > 0` (`EndpointSobolevEnergyBound`), and let the source `L` be continuous on
`[0, 1]` with half-Hölder values. Then there are a velocity `v`, continuous on `[0, 1]` with
values in the divergence-free half-Hölder fields, a divergence-free field `c`, a potential
`φ` and a curve `G` of half-Hölder fields such that, with `z(t) = ∫₀ᵗ v`, five things hold.
First, `z` is of class `C¹` on `[0, 1]` with `zₜ = v`, `z(0) = 0` and `z(1) = 0`. Second,
`sup‖v‖ ≤ C (2 + κ⁻¹ + μ⁻¹ + K₀ + K₁ + Ω₀ + Ω₁)^291 sup‖L‖`, with the suprema over `[0, 1]` of
the half-Hölder norms; this is (A.3) with `p = 291`. Third, `G` is continuous on `[0, 1]`,
`φ(t)` is periodic with mean zero and `∇φ(t) = G(t)`, and `K v - J(Ω v) + L = c + G` at every
time of `[0, 1]`. Fourth, every other such `v'`, `c'`, `G'` that satisfy the equation coincide
with `v`, `c`, `G` on `[0, 1]`, and so do the displacements. Fifth, if the lifts of `K`, `Ω` and
`L` are smooth on `[0, 1] × ℝ³`, then so are the lifts of `z` and `G`, and `c` is smooth.

Theorem 4.2 is this theorem after the change of time `τ = t/T`. The proof takes the solution,
the bound and the uniqueness from `paperMeanIntegratedInverse_of_coercivity`, in which the
coefficients enter through bounds and Lipschitz constants, the potential from
`PaperMeanIntegratedSolution.exists_potential`, and the smoothness from
`exists_paperA1_smoothSolution` and uniqueness. -/
theorem paperTheoremA1 :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K Ω : ℝ → K½) (src : ℝ → V½) {κ μ K₀ K₁ Ω₀ Ω₁ : ℝ},
        0 < κ → 0 < μ →
        EndpointCoefficientC1Bound K K₀ K₁ → EndpointCoefficientC1Bound Ω Ω₀ Ω₁ →
        (∀ t ∈ I, ∀ a v, κ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a (K t) v, v⟫_ℝ) →
        EndpointSobolevEnergyBound K Ω μ → ContinuousOn src I →
        ∃ (s : PaperMeanIntegratedSolution 1 K Ω src) (φ : Pressure) (G : ℝ → V½),
          ContDiffOn ℝ 1 (endpointPrimitive s.velocity) I ∧
          endpointPrimitive s.velocity 0 = 0 ∧
          (∀ t ∈ I, HasDerivWithinAt (endpointPrimitive s.velocity) (s.velocity t) I t) ∧
          endpointClosedTimeNorm 1 s.velocity ≤
            C * (2 + κ⁻¹ + μ⁻¹ + K₀ + K₁ + Ω₀ + Ω₁) ^ (291 : ℕ) * endpointClosedTimeNorm 1 src ∧
          ContinuousOn G I ∧
          (∀ t ∈ I, SpatiallyPeriodic (φ t) ∧ (∫ x in centeredCell, φ t x) = 0 ∧
            (∀ x, HasGradientAt (φ t) (HalfHolder.eval (toUnitTorus x) (G t)) x) ∧
            paperMeanIntegratedMomentum K Ω src s.velocity t = (s.constant : V½) + G t) ∧
          (∀ (other : PaperMeanIntegratedSolution 1 K Ω src) (G' : ℝ → V½),
            (∀ t ∈ I, paperMeanIntegratedMomentum K Ω src other.velocity t = (other.constant : V½) + G' t) →
            EqOn other.velocity s.velocity I ∧
            EqOn (endpointPrimitive other.velocity) (endpointPrimitive s.velocity) I ∧
            other.constant = s.constant ∧ EqOn G' G I) ∧
          (ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (K z.1)) LSlab →
            ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (Ω z.1)) LSlab →
            ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (src z.1)) LSlab →
            ContDiffOn ℝ ∞ (Function.uncurry (endpointPhysicalLabelVelocity (endpointPrimitive s.velocity))) LSlab ∧
            ContDiff ℝ ∞ (fun x => HalfHolder.eval (toUnitTorus x) s.constant.val) ∧
            ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => HalfHolder.eval (toUnitTorus z.2) (G z.1)) LSlab) := by
  obtain ⟨C, hC, hInv⟩ := paperMeanIntegratedInverse_of_coercivity
  refine ⟨C * (4 : ℝ) ^ (291 : ℕ), by positivity, ?_⟩
  intro K Ω src κ μ K₀ K₁ Ω₀ Ω₁ hκ hμ hK hΩ hPos hEnergy hL
  have hKc : ContinuousOn K I := hK.2.2.1
  have hΩc : ContinuousOn Ω I := hΩ.2.2.1
  -- half-Hölder norms and Lipschitz constants of the coefficients, from the `C¹` bounds
  obtain ⟨hKn, hKl⟩ := appendixCoefficient_caps hK
  obtain ⟨hΩn, hΩl⟩ := appendixCoefficient_caps hΩ
  have hK₀ := hK.1
  have hK₁ := hK.2.1
  have hΩ₀ := hΩ.1
  have hΩ₁ := hΩ.2.1
  have hKn₀ : 0 ≤ K₀ + 2 * K₁ := by positivity
  have hΩn₀ : 0 ≤ Ω₀ + 2 * Ω₁ := by positivity
  -- the coefficients as operators on paths, and the coercivity of `K - JΩ` from (A.2)
  obtain ⟨Kmix, _, hKa⟩ := exists_endpointMixedCoefficient_of_timeCurve hKn₀ K hKc hKn
  obtain ⟨Ωmix, _, hΩa⟩ := exists_endpointMixedCoefficient_of_timeCurve hΩn₀ Ω hΩc hΩn
  have hmixed (a : A) (v : Path) (hv : endpointIntegral 1 v = 0) :
      μ * ‖v‖ ^ 2 ≤
        ⟪HalfHolder.eval a (endpointMixedPathCoefficient zero_le_one Kmix Ωmix) v, v⟫_ℝ := by
    rw [endpointMixedPathCoefficient_inner_eq_sobolevEnergy K Ω Kmix Ωmix a v hv (hKa a v) (hΩa a v)]
    exact hEnergy a v hv
  -- the solution with its bound and its uniqueness, and then its potential
  obtain ⟨_, hSolve⟩ := hInv (T := 1) zero_lt_one le_rfl hκ hμ hKn₀ hΩn₀
    (by positivity : 0 ≤ 2 * K₁) (by positivity : 0 ≤ 2 * Ω₁) K Ω Kmix Ωmix
    hKc hΩc hKn hΩn hKl hΩl hKa hΩa hPos hmixed
  obtain ⟨s, hDisplacement, hStart, hDeriv, hBound, hUnique⟩ := hSolve src hL
  obtain ⟨φ, G, hGcont, hG⟩ := s.exists_potential hKc hΩc hL
  -- the base of the working bound is at most four times the quantity `Q` of the paper
  have hScale : 4 + κ⁻¹ + μ⁻¹ + (K₀ + 2 * K₁) + (Ω₀ + 2 * Ω₁) + 2 * K₁ + 2 * Ω₁ ≤
      4 * (2 + κ⁻¹ + μ⁻¹ + K₀ + K₁ + Ω₀ + Ω₁) := by
    linarith only [hK₀, hK₁, hΩ₀, hΩ₁, inv_nonneg.mpr hκ.le, inv_nonneg.mpr hμ.le]
  have hSrcNorm : 0 ≤ endpointClosedTimeNorm 1 src := by
    have h0 := norm_le_endpointClosedTimeNorm hL ⟨le_rfl, zero_le_one⟩
    exact (norm_nonneg _).trans h0
  have hFinalNorm := hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hScale 291) hC) hSrcNorm)
  refine ⟨s, φ, G, hDisplacement, hStart, hDeriv, ?_, hGcont, hG, ?_, ?_⟩
  · simpa only [mul_pow, mul_assoc] using hFinalNorm
  -- uniqueness of the velocity, the displacement, the constant and the gradient
  · intro other G' hG'
    obtain ⟨hEq, hc⟩ := hUnique other
    refine ⟨hEq, ?_, hc, ?_⟩
    · intro t ht
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun r hr => hEq ⟨hr.1, hr.2.trans ht.2⟩
    · intro t ht
      have hEqM : paperMeanIntegratedMomentum K Ω src other.velocity t =
          paperMeanIntegratedMomentum K Ω src s.velocity t := by
        unfold paperMeanIntegratedMomentum
        rw [hEq ht]
        congr 2
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.1]
        intro r hr
        change (Ω r).coefficientMul (other.velocity r).val = (Ω r).coefficientMul (s.velocity r).val
        rw [hEq ⟨hr.1, hr.2.trans ht.2⟩]
      have h := (hG' t ht).symm.trans (hEqM.trans (hG t ht).2.2.2)
      rw [hc] at h
      exact add_left_cancel h
  -- smooth data: the smooth solution is the one found above, by uniqueness
  · intro hsK hsΩ hsL
    obtain ⟨s', hs'⟩ := exists_paperA1_smoothSolution hκ hμ hK hΩ hPos hEnergy hsK hsΩ hsL
    have hEq := (hUnique s').1
    have hJoint : ContDiffOn ℝ ∞ (Function.uncurry (endpointPhysicalLabelVelocity s.velocity)) LSlab := by
      exact hs'.congr fun z hz => by
        change HalfHolder.eval (toUnitTorus z.2) (s.velocity z.1).val =
          HalfHolder.eval (toUnitTorus z.2) (s'.velocity z.1).val
        rw [hEq hz.1]
    exact paperA1_smoothData_conclusions s hΩc G (fun t ht => (hG t ht).2.2.2) hJoint hsK hsΩ hsL

end

end TorusEuler
