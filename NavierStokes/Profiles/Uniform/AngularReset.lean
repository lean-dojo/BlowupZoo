/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Analysis.Smooth.Moments.MomentRepair
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import NavierStokes.Profiles.Moments.AngularMomentReset
public import NavierStokes.Profiles.Outgoing.Tail.Basic
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Uniform applicability of the angular reset

The angular moment correction of Section A.2 of the paper is the step after profile interpolation
(A.10); its estimates are those of Section A.3. Two relative bumps of width .3, centered three and
one units before the end of the flat exponential stretch, impose the endpoint angular moment and the
pressure neutrality of (A.11).

The two-bump moment system is a linear map plus a quadratic term. Its linear part is invertible for
every `lam ∈ [0, 1/10]`, including `lam = 0`, so compactness gives one inverse bound and one
quadratic bound on the whole range. A quantitative inverse function argument on a ball then gives a
smooth solver whose radius and Lipschitz constant do not depend on `lam`.

The second half computes the discrepancy that the bumps must remove. The flattened angular history
is compared with its unflattened version, and the outgoing uniform wait damps the normalized debt
and its parameter derivative to size `lam ^ 28`. The witness `ResetWitness` packages the resulting
coefficients; its fields give positivity, the slope bound on the edit window, pressure neutrality
and the exact endpoint history, as used in Proposition A.4. Smoothness of the flattened history in
`eta` is LeanPDE's `PDE.Analysis.contDiff_intervalIntegral`.

## Main definitions

* `ResetWitness`: smooth reset coefficients with their moment identities and size bounds.
* `correctedAngular`: the angular field after the two relative bumps are applied.

## Main results

* `exists_scheduled_reset`: every outgoing tail with small `lam` admits a `ResetWitness`, from a
  smooth solver of the two-bump moment system that is uniform in `lam`.
* `ResetWitness.pressure_neutral`, `ResetWitness.exact_endpoint`: the corrected field keeps the
  pressure integral and hits the endpoint angular history exactly.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.2: the profile interpolation (A.10) and the two bumps that impose (A.11); Section A.3:
  the discrepancy `O(Cpre λ^{28})` and the exact conditions (A.11) from Lemma A.2.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology
open NavierStokes.AngularMomentReset
open PDE.Analysis (hasDerivAt_primitive primitive)

namespace NavierStokes.UniformAngularReset

/-- The parameter range `[0, 1/10]` on which the reset is solved uniformly. -/
def lambdaRange : Set ℝ := Icc 0 (1 / 10)

/-- The linear two-bump matrix is invertible for every nonnegative `lam`. -/
private theorem linearMatrix_det_ne_zero_nonneg (lam : ℝ) (hlam : 0 ≤ lam) :
    (linearMatrix lam).det ≠ 0 := by
  rw [AngularMomentReset.linearMatrix_det]
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (moment_pos _).ne') (moment_pos _).ne'
  · apply ne_of_lt
    apply sub_neg.mpr
    apply Real.exp_lt_exp.mpr
    unfold angularSlope pressureSlope
    linarith

/-- The bump moment depends continuously on its slope. -/
private theorem continuous_moment : Continuous moment := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support
    (k := Icc (-3 / 20 : ℝ) (3 / 20)) isCompact_Icc
  · exact ((Real.continuous_exp.comp (continuous_fst.mul continuous_snd)).mul
      (template_contDiff.continuous.comp continuous_snd)).continuousOn
  · intro s y _ hy
    have hz : template y = 0 := Classical.byContradiction (fun hn ↦ hy (template_support hn))
    simp [hz]

/-- The quadratic bump moments depend continuously on `lam`. -/
private theorem continuous_quadraticMoment (j : Fin 2) :
    Continuous (fun lam ↦ quadraticMoment lam j) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support
    (k := Icc (2 * (j.val : ℝ) - 3 / 20) (2 * (j.val : ℝ) + 3 / 20)) isCompact_Icc
  · exact ((Real.continuous_exp.comp
      ((continuous_const.sub (continuous_const.mul continuous_fst)).mul continuous_snd)).mul
      (((bump_contDiff j).continuous.comp continuous_snd).pow 2)).continuousOn
  · intro lam y _ hy
    have hz : bump j y = 0 := Classical.byContradiction (fun hn ↦ hy (bump_support j hn))
    simp [hz]

/-- The linear part of the two-bump system as a continuous linear map. -/
def linearCLM (lam : ℝ) : Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    { toFun := (linearMatrix lam).mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c ↦ Matrix.mulVec_smul _ r c }

/-- The linear part of the two-bump system as a continuous linear equivalence, for `0 ≤ lam`. -/
def linearEquivNonneg (lam : ℝ) (hlam : 0 ≤ lam) : Coeff ≃L[ℝ] Coeff :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (linearMatrix lam).mulVec
      invFun := (linearMatrix lam)⁻¹.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c ↦ Matrix.mulVec_smul _ r c
      left_inv := fun c ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr (linearMatrix_det_ne_zero_nonneg lam hlam)), Matrix.one_mulVec]
      right_inv := fun c ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (linearMatrix_det_ne_zero_nonneg lam hlam)), Matrix.one_mulVec] }

/-- The equivalence `linearEquivNonneg` has underlying map `linearCLM`. -/
private theorem linearEquivNonneg_coe (lam : ℝ) (hlam : 0 ≤ lam) :
    (linearEquivNonneg lam hlam).toContinuousLinearMap = linearCLM lam := rfl

/-- The linear part depends continuously on `lam` in operator norm. -/
private theorem continuous_linearCLM : Continuous linearCLM := by
  have := continuous_moment
  have hM : Continuous linearMatrix := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [linearMatrix, angularSlope, pressureSlope, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> fun_prop
  exact continuous_clm_apply.2 fun c ↦ hM.matrix_mulVec continuous_const

/-- The quadratic part depends continuously on `lam` in operator norm. -/
private theorem continuous_quadraticCLM : Continuous quadraticCLM := by
  have h₀ := continuous_quadraticMoment 0
  have h₁ := continuous_quadraticMoment 1
  refine continuous_clm_apply.2 fun c ↦ continuous_clm_apply.2 fun d ↦ ?_
  simp only [quadraticCLM_apply]
  exact continuous_pi fun i ↦ by fun_prop

/-- Both operator bounds follow from the compact parameter interval and the
proved determinant, including its nonzero value at zero. -/
private theorem uniform_operator_bounds :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ lam ∈ lambdaRange,
      ‖(linearCLM lam).inverse‖ ≤ β ∧ ‖quadraticCLM lam‖ ≤ K := by
  apply SmoothMomentRepair.compact_inverse_quadratic_bounds lambdaRange isCompact_Icc
    linearCLM quadraticCLM continuous_linearCLM.continuousOn continuous_quadraticCLM.continuousOn
  intro lam hlam
  exact ⟨linearEquivNonneg lam hlam.1, linearEquivNonneg_coe lam hlam.1⟩

section SmoothUniformInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `c ↦ B c + A c c`. -/
@[expose] def quadraticMap (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E) (c : E) : E :=
  B c + A c c

/-- The derivative of `quadraticMap B A` at `c`. -/
def tangent (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E) (c : E) : E →L[ℝ] E :=
  B.toContinuousLinearMap + A c + A.flip c

/-- The quadratic map is smooth. -/
private theorem quadraticMap_contDiff (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E) :
    ContDiff ℝ ∞ (quadraticMap B A) :=
  B.contDiff.add (A.contDiff.clm_apply contDiff_id)

/-- The derivative of the quadratic map at `c` is `tangent B A c`. -/
private theorem quadraticMap_hasFDerivAt (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E) (c : E) :
    HasFDerivAt (quadraticMap B A) (tangent B A c) c := by
  convert! B.hasFDerivAt.add (A.hasFDerivAt.clm_apply (hasFDerivAt_id c)) using 1
  apply ContinuousLinearMap.ext
  intro x
  change B x + A c x + A x c = B x + (A c x + A x c)
  abel

/-- If `B y = w - v`, `‖B⁻¹‖ ≤ β`, `‖v‖ ≤ 2Kr ‖y‖` and `4βKr ≤ 1`, then `‖y‖ ≤ 2β ‖w‖`. -/
private theorem norm_le_of_eq_sub (B : E ≃L[ℝ] E) {β K r : ℝ} (hβ : 0 ≤ β)
    (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hsmall : 4 * β * K * r ≤ 1) {y w v : E}
    (hv : ‖v‖ ≤ 2 * K * r * ‖y‖) (hy : B y = w - v) : ‖y‖ ≤ 2 * β * ‖w‖ := by
  have h : ‖y‖ ≤ β * (‖w‖ + 2 * K * r * ‖y‖) := calc
    ‖y‖ = ‖B.symm (B y)‖ := by rw [B.symm_apply_apply]
    _ ≤ β * ‖w - v‖ := hy ▸ hinv _
    _ ≤ β * (‖w‖ + 2 * K * r * ‖y‖) := by gcongr; exact (norm_sub_le _ _).trans (by gcongr)
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg y)]

/-- Under the smallness condition `4βKr ≤ 1`, the tangent is invertible on the `r`-ball. -/
private theorem tangent_invertible [FiniteDimensional ℝ E]
    (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E)
    (β K r : ℝ) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hA : ‖A‖ ≤ K)
    (hsmall : 4 * β * K * r ≤ 1) (c : E) (hc : ‖c‖ ≤ r) :
    (tangent B A c).IsInvertible := by
  have hi : Injective (tangent B A c) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ norm_le_zero_iff.1 ?_
    have hrem : ‖A c x + A x c‖ ≤ 2 * K * r * ‖x‖ := calc
      _ ≤ ‖A‖ * ‖c‖ * ‖x‖ + ‖A‖ * ‖x‖ * ‖c‖ :=
        (norm_add_le _ _).trans (add_le_add (A.le_opNorm₂ c x) (A.le_opNorm₂ x c))
      _ ≤ K * r * ‖x‖ + K * ‖x‖ * r := by gcongr
      _ = _ := by ring
    have hid : B x = tangent B A c x - (A c x + A x c) := by
      change B x = B x + A c x + A x c - (A c x + A x c)
      abel
    simpa [hx] using norm_le_of_eq_sub B hβ hinv hsmall hrem hid
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (tangent B A c).toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- Two solutions in the `r`-ball are at distance at most `2β` times the distance of their
right-hand sides. -/
private theorem quadratic_solution_distance (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E)
    (β K r : ℝ) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hA : ‖A‖ ≤ K)
    (hsmall : 4 * β * K * r ≤ 1) (c e d f : E)
    (hc : ‖c‖ ≤ r) (he : ‖e‖ ≤ r)
    (hceq : quadraticMap B A c = d) (heeq : quadraticMap B A e = f) :
    ‖c - e‖ ≤ 2 * β * ‖d - f‖ := by
  have hid : B (c - e) = (d - f) - (A c c - A e e) := by
    rw [map_sub, ← hceq, ← heeq, quadraticMap, quadraticMap]
    abel
  refine norm_le_of_eq_sub B hβ hinv hsmall ((SmoothMomentRepair.quadratic_sub_le A c e).trans ?_)
    hid
  calc ‖A‖ * (‖c‖ + ‖e‖) * ‖c - e‖ ≤ K * (r + r) * ‖c - e‖ := by gcongr
    _ = _ := by ring

/-- Contraction uniqueness patches the local smooth inverses throughout one
uniform debt ball. The resulting smoothness radius is quantitative. -/
private theorem exists_smooth_solver_on_ball [FiniteDimensional ℝ E]
    (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E)
    (β K r : ℝ) (hβ : 0 < β) (hK : 0 ≤ K) (hr : 0 < r)
    (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hA : ‖A‖ ≤ K)
    (hsmall : 4 * β * K * r ≤ 1) :
    ∃ g : E → E, ContDiffOn ℝ ∞ g (Metric.ball 0 (r / (4 * β))) ∧
      (∀ d ∈ Metric.ball 0 (r / (4 * β)), quadraticMap B A (g d) = d ∧ ‖g d‖ ≤ 2 * β * ‖d‖) ∧
      ∀ d ∈ Metric.ball 0 (r / (4 * β)), ∀ e ∈ Metric.ball 0 (r / (4 * β)),
        ‖g d - g e‖ ≤ 2 * β * ‖d - e‖ := by
  classical
  let ε : ℝ := r / (4 * β)
  have hεeq : 2 * β * ε = r / 2 := by dsimp [ε]; field_simp ; ring
  have hex : ∀ d : Metric.ball (0 : E) ε, ∃! c : E,
      ‖c‖ ≤ r ∧ quadraticMap B A c = d := by
    intro d
    apply MomentRepair.exists_unique_small_correction B (fun c ↦ A c c) d β K r hβ.le hK hr.le hinv
    · intro c _
      exact (SmoothMomentRepair.quadratic_norm_le A c).trans
        (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
    · intro c _ e _
      exact (SmoothMomentRepair.quadratic_sub_le A c e).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA (add_nonneg (norm_nonneg _) (norm_nonneg _)))
          (norm_nonneg _))
    · exact hsmall
    · have hd : ‖(d : E)‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using d.property
      have hb := mul_lt_mul_of_pos_left hd (show 0 < 2 * β by positivity)
      linarith
  choose f hf using hex
  let g : E → E := fun d ↦ if hd : d ∈ Metric.ball (0 : E) ε then f ⟨d, hd⟩ else 0
  have hspec : ∀ d (hd : d ∈ Metric.ball (0 : E) ε),
      (‖g d‖ ≤ r ∧ quadraticMap B A (g d) = d) ∧
      ∀ c, (‖c‖ ≤ r ∧ quadraticMap B A c = d) → c = g d := by grind
  have hbound : ∀ d ∈ Metric.ball (0 : E) ε, ‖g d‖ ≤ 2 * β * ‖d‖ := by
    intro d hd
    have hz : quadraticMap B A 0 = 0 := by simp [quadraticMap]
    simpa only [sub_zero] using quadratic_solution_distance B A β K r hβ.le hK hinv hA hsmall
      (g d) 0 d 0 (hspec d hd).1.1 (by simpa using hr.le) (hspec d hd).1.2 hz
  have hinterior : ∀ d ∈ Metric.ball (0 : E) ε, ‖g d‖ < r := by
    intro d hd
    have hd' : ‖d‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hd
    have ht := mul_lt_mul_of_pos_left hd' (show 0 < 2 * β by positivity)
    linarith [hbound d hd]
  refine ⟨g, ?_, fun d hd ↦ ⟨(hspec d hd).1.2, hbound d hd⟩, ?_⟩
  · intro d hd
    obtain ⟨D, hD⟩ := tangent_invertible B A β K r hβ.le hK hinv hA hsmall
      (g d) (hspec d hd).1.1
    have hderiv : HasFDerivAt (quadraticMap B A) D.toContinuousLinearMap (g d) := by
      rw [hD]
      exact quadraticMap_hasFDerivAt B A (g d)
    have hq : ContDiffAt ℝ ∞ (quadraticMap B A) (g d) :=
      (quadraticMap_contDiff B A).contDiffAt
    let inv : E → E := hq.localInverse hderiv (by simp)
    have hqd : quadraticMap B A (g d) = d := (hspec d hd).1.2
    have hinvsm : ContDiffAt ℝ ∞ inv d := by
      simpa only [hqd] using hq.to_localInverse hderiv (by simp)
    have hinv0 : inv d = g d := by
      simpa only [hqd] using hq.localInverse_apply_image hderiv (by simp)
    have hinvr : ∀ᶠ x in 𝓝 d, ‖inv x‖ < r :=
      hinvsm.continuousAt.norm.eventually
        (eventually_lt_nhds (by simpa only [hinv0] using hinterior d hd))
    have hinveq : ∀ᶠ x in 𝓝 d, quadraticMap B A (inv x) = x := by
      have h := HasStrictFDerivAt.eventually_right_inverse (f' := D)
        (hq.hasStrictFDerivAt' hderiv (by simp))
      change ∀ᶠ x in 𝓝 (quadraticMap B A (g d)), quadraticMap B A (inv x) = x at h
      simpa only [hqd] using h
    have hgeq : g =ᶠ[𝓝 d] inv := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hd, hinvr, hinveq] with x hx hxr hxe
      exact ((hspec x hx).2 (inv x) ⟨hxr.le, hxe⟩).symm
    exact (hinvsm.congr_of_eventuallyEq hgeq).contDiffWithinAt
  · intro d hd e he
    exact quadratic_solution_distance B A β K r hβ.le hK hinv hA hsmall
      (g d) (g e) d e (hspec d hd).1.1 (hspec e he).1.1 (hspec d hd).1.2 (hspec e he).1.2

/-- A smooth local inverse `g` of `c ↦ B c + A c c` near zero whose correction keeps a profile
positive. The correction `corr c` is at most `D ‖c‖` and vanishes off a set where `base ≥ m > 0`,
so `base + corr (g d)` stays positive for small `d`. The conclusion also gives
`D ‖g d‖ ≤ C ‖d‖`. -/
theorem exists_positive_solver [FiniteDimensional ℝ E]
    (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E) (corr : E → ℝ → ℝ) (base : ℝ → ℝ) (K : Set ℝ)
    {D m : ℝ} (hD : 0 ≤ D) (hm : 0 < m) (hcorr : ∀ c x, |corr c x| ≤ D * ‖c‖)
    (hsupp : ∀ c x, corr c x ≠ 0 → x ∈ K) (hmin : ∀ x ∈ K, m ≤ base x)
    (hbase : ∀ x, 0 < x → 0 < base x) :
    ∃ (g : E → E) (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 ε) ∧ g 0 = 0 ∧
      ∀ d ∈ Metric.ball (0 : E) ε,
        quadraticMap B A (g d) = d ∧ ‖g d‖ ≤ C * ‖d‖ ∧ ‖fderiv ℝ g d‖ ≤ C ∧
          D * ‖g d‖ ≤ C * ‖d‖ ∧ ∀ x : ℝ, 0 < x → 0 < base x + corr (g d) x := by
  let β : ℝ := ‖B.symm.toContinuousLinearMap‖ + 1
  let L : ℝ := ‖A‖ + 1
  let r : ℝ := 1 / (4 * β * L)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hinv : ∀ v, ‖B.symm v‖ ≤ β * ‖v‖ := fun v ↦
    (B.symm.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) (norm_nonneg v))
  have hA : ‖A‖ ≤ L := by dsimp [L]; linarith
  have hsmall : 4 * β * L * r ≤ 1 := by dsimp [r]; field_simp; rfl
  obtain ⟨g, hg, hgeq, hglip⟩ := exists_smooth_solver_on_ball B A β L r hβ hL.le hr hinv hA hsmall
  let C : ℝ := (1 + D) * (2 * β)
  let ε : ℝ := min (r / (4 * β)) (m / (2 * C))
  have hC : 0 < C := mul_pos (by linarith) (by positivity)
  have hε : 0 < ε := lt_min (div_pos hr (by positivity)) (div_pos hm (by positivity))
  have hsub : Metric.ball (0 : E) ε ⊆ Metric.ball 0 (r / (4 * β)) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hC₀ : 2 * β ≤ C := by dsimp [C]; nlinarith
  have hC₁ : D * (2 * β) ≤ C := by dsimp [C]; nlinarith
  have hzero : g 0 = 0 := by
    simpa only [norm_zero, mul_zero, norm_le_zero_iff] using
      (hgeq 0 (Metric.mem_ball_self (div_pos hr (by positivity)))).2
  refine ⟨g, ε, C, hε, hC, hg.mono hsub, hzero, fun d hd ↦ ?_⟩
  have hnorm : ‖g d‖ ≤ 2 * β * ‖d‖ := (hgeq d (hsub hd)).2
  have hbound : D * ‖g d‖ ≤ C * ‖d‖ :=
    (mul_le_mul_of_nonneg_left hnorm hD).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC₁ (norm_nonneg d))
  refine ⟨(hgeq d (hsub hd)).1, hnorm.trans (mul_le_mul_of_nonneg_right hC₀ (norm_nonneg d)), ?_,
    hbound, fun x hx ↦ ?_⟩
  · apply le_trans _ hC₀
    apply norm_fderiv_le_of_lip' ℝ (by positivity : 0 ≤ 2 * β)
    filter_upwards [Metric.isOpen_ball.mem_nhds (hsub hd)] with e he
    exact hglip e he d (hsub hd)
  by_cases hc : corr (g d) x = 0
  · simpa only [hc, add_zero] using hbase x hx
  have hbx := hmin x (hsupp (g d) x hc)
  have hd' : ‖d‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hd
  have hsize : C * ‖d‖ < m / 2 := by
    have ht := mul_lt_mul_of_pos_left (hd'.trans_le (min_le_right _ _)) hC
    have hcancel : C * (m / (2 * C)) = m / 2 := by field_simp
    rwa [hcancel] at ht
  have hlow := neg_abs_le (corr (g d) x)
  linarith [(hcorr (g d) x).trans hbound]

end SmoothUniformInverse

/-- The two-bump system computes the angular moment of the relative edit and its pressure change. -/
private theorem moment_map (lam : ℝ) (c : Coeff) :
    linearCLM lam c + quadraticCLM lam c c =
      ![∫ y, Real.exp (angularSlope lam * y) * relative c y,
        ∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)] := by
  rw [quadraticCLM_apply, relative_moment, pressure_change_moment]
  ext i
  fin_cases i <;> simp [linearCLM, linearMatrix, dotProduct, Fin.sum_univ_two]
  ring

/-- A single radius and a single bound work for the two-bump system for every `lam ∈ [0,1/10]`. For
each `lam` the correction is smooth in the debt variable, vanishes at zero debt, and obeys the
common derivative bound. -/
private theorem uniform_reset_branch :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ lam ∈ lambdaRange,
      ∃ c : ℝ → Coeff, ContDiffOn ℝ ∞ c (Ioo (-ε) ε) ∧ c 0 = 0 ∧
        ∀ δ ∈ Ioo (-ε) ε,
          (∫ y, Real.exp (angularSlope lam * y) * relative (c δ) y) = δ ∧
          (∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative (c δ) y) ^ 2 - 1)) = 0 ∧
          ‖c δ‖ ≤ L * |δ| ∧ ‖deriv c δ‖ ≤ L ∧ ∀ y,
            |relative (c δ) y| ≤ L * |δ| ∧ |deriv (relative (c δ)) y| ≤ L * |δ| := by
  obtain ⟨β, K, hβ, hK, hcoeff⟩ := uniform_operator_bounds
  obtain ⟨D, hD, hjet⟩ := relative_first_jet_bound
  let r : ℝ := 1 / (4 * β * K)
  let ε : ℝ := r / (4 * β)
  let L : ℝ := (1 + D) * (2 * β)
  have hr : 0 < r := by dsimp [r]; positivity
  have hε : 0 < ε := div_pos hr (by positivity)
  have hL : 0 < L := mul_pos (by linarith) (by positivity)
  have hLbase : 2 * β ≤ L := by dsimp [L]; nlinarith
  have hLD : D * (2 * β) ≤ L := by dsimp [L]; nlinarith
  have hsmall : 4 * β * K * r ≤ 1 := by dsimp [r]; field_simp ; rfl
  refine ⟨ε, L, hε, hL, fun lam hlam ↦ ?_⟩
  let B := linearEquivNonneg lam hlam.1
  have hBinv : ‖B.symm.toContinuousLinearMap‖ ≤ β := by
    have h := (hcoeff lam hlam).1
    rw [← linearEquivNonneg_coe lam hlam.1, ContinuousLinearMap.inverse_equiv] at h
    exact h
  have hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖ := B.symm.toContinuousLinearMap.le_of_opNorm_le hBinv
  obtain ⟨g, hg, hgeq, hglip⟩ := exists_smooth_solver_on_ball B (quadraticCLM lam)
    β K r hβ hK.le hr hinv (hcoeff lam hlam).2 hsmall
  let c : ℝ → Coeff := fun δ ↦ g (debt δ)
  have hd : ∀ δ ∈ Ioo (-ε) ε, debt δ ∈ Metric.ball (0 : Coeff) ε := by
    intro δ hδ
    simpa only [Metric.mem_ball, dist_zero_right] using (norm_debt_le δ).trans_lt (abs_lt.mpr hδ)
  have hc : ContDiffOn ℝ ∞ c (Ioo (-ε) ε) :=
    hg.comp debt_contDiff.contDiffOn hd
  have hc_norm : ∀ δ ∈ Ioo (-ε) ε, ‖c δ‖ ≤ (2 * β) * |δ| := fun δ hδ ↦
    (hgeq (debt δ) (hd δ hδ)).2.trans (mul_le_mul_of_nonneg_left (norm_debt_le δ) (by positivity))
  have hc_zero : c 0 = 0 := by simpa using hc_norm 0 ⟨by linarith, hε⟩
  have hclip : ∀ δ ∈ Ioo (-ε) ε, ∀ η ∈ Ioo (-ε) ε,
      ‖c δ - c η‖ ≤ (2 * β) * |δ - η| := by
    intro δ hδ η hη
    have hs : debt δ - debt η = debt (δ - η) := by ext i; fin_cases i <;> simp [debt]
    apply (hglip (debt δ) (hd δ hδ) (debt η) (hd η hη)).trans
    rw [hs]
    exact mul_le_mul_of_nonneg_left (norm_debt_le _) (by positivity)
  refine ⟨c, hc, hc_zero, ?_⟩
  intro δ hδ
  have heq := (hgeq (debt δ) (hd δ hδ)).1
  change linearCLM lam (c δ) + quadraticCLM lam (c δ) (c δ) = debt δ at heq
  rw [moment_map] at heq
  refine ⟨congrFun heq 0, congrFun heq 1,
    (hc_norm δ hδ).trans (mul_le_mul_of_nonneg_right hLbase (abs_nonneg δ)), ?_, ?_⟩
  · apply le_trans _ hLbase
    apply norm_deriv_le_of_lip' (show 0 ≤ 2 * β by positivity)
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with η hη
    simpa only [Real.norm_eq_abs] using hclip η hη δ hδ
  · intro y
    have hb : D * ‖c δ‖ ≤ L * |δ| :=
      (mul_le_mul_of_nonneg_left (hc_norm δ hδ) hD.le).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hLD (abs_nonneg δ))
    exact ⟨(hjet (c δ) y).1.trans hb, (hjet (c δ) y).2.trans hb⟩

section History

open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail

/-- The factor `sqrt 2` cancels in every angular-history ratio. -/
@[expose] def baseWeight (d : TailData) (y : ℝ) : ℝ :=
  Real.exp (3 * y / 2) * radialAmplitude d.core.P d.core.dropLength d.core.lam y

/-- The unflattened angular history: the ideal prefix `5P/8` plus the primitive of `baseWeight`. -/
def baseHistory (d : TailData) (y : ℝ) : ℝ :=
  (5 / 8) * d.core.P + primitive (baseWeight d) y

/-- The unflattened angular weight is smooth. -/
private theorem baseWeight_contDiff (d : TailData) : ContDiff ℝ ∞ (baseWeight d) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul (radialAmplitude_contDiff _ _ _)

/-- The unflattened angular weight is positive. -/
private theorem baseWeight_pos (d : TailData) (y : ℝ) : 0 < baseWeight d y :=
  mul_pos (Real.exp_pos _) (mul_pos d.core.P_pos (Real.exp_pos _))

/-- At `y = 0` the unflattened angular weight equals the amplitude `P`. -/
private theorem baseWeight_zero (d : TailData) : baseWeight d 0 = d.core.P := by
  simp [baseWeight, radialAmplitude, logAmplitude, primitive]

/-- The core logarithmic slope is at least `-lam`. -/
private theorem core_slope_lower (d : TailData) (y : ℝ) :
    -d.core.lam ≤ slope d.core.dropLength d.core.lam y := by
  unfold OutgoingSchedule.slope
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num)
    (sub_nonneg.mpr (sigma_le_one y))
  have h1 := mul_nonneg d.core.lam_pos.le
    (sub_nonneg.mpr (sigma_le_one (y - (d.core.dropLength + 1))))
  linarith

/-- Derivative of the unflattened angular weight. -/
private theorem baseWeight_hasDerivAt (d : TailData) (y : ℝ) :
    HasDerivAt (baseWeight d)
      (baseWeight d y * (1 + slope d.core.dropLength d.core.lam y)) y := by
  have he := (((hasDerivAt_id y).const_mul (3 : ℝ)).div_const 2).exp
  convert! he.mul (radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y) using 1
  dsimp [baseWeight]
  ring

/-- The unflattened history is a primitive of the unflattened weight. -/
private theorem baseHistory_hasDerivAt (d : TailData) (y : ℝ) :
    HasDerivAt (baseHistory d) (baseWeight d y) y :=
  (hasDerivAt_primitive (baseWeight_contDiff d).continuous y).const_add _

/-- The unflattened angular-history ratio is uniformly bounded;
the ideal incoming prefix is included explicitly. -/
private theorem baseHistory_le (d : TailData) {y : ℝ} (hy : 0 ≤ y) :
    baseHistory d y ≤ baseWeight d y / (1 - d.core.lam) := by
  have hk : 0 < 1 - d.core.lam := by linarith [d.core.lam_lt]
  let f : ℝ → ℝ := fun y ↦ baseWeight d y / (1 - d.core.lam) - baseHistory d y
  have hf : ∀ y, HasDerivAt f
      (baseWeight d y * (1 + slope d.core.dropLength d.core.lam y) / (1 - d.core.lam) -
        baseWeight d y) y := fun y ↦
    ((baseWeight_hasDerivAt d y).div_const _).sub (baseHistory_hasDerivAt d y)
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y ↦ (hf y).differentiableAt)
    intro y
    rw [(hf y).deriv]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hk).mpr
    exact mul_le_mul_of_nonneg_left (by linarith [core_slope_lower d y]) (baseWeight_pos d y).le
  have hzero : 0 ≤ f 0 := by
    change 0 ≤ baseWeight d 0 / (1 - d.core.lam) - baseHistory d 0
    rw [baseWeight_zero]
    simp only [baseHistory, primitive, intervalIntegral.integral_same, add_zero]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hk).mpr
    nlinarith [d.core.P_pos, d.core.lam_pos]
  have h := hmono hy
  dsimp [f] at h hzero
  linarith

/-- The factor by which the interpolation (A.10) replaces the angular shape: it moves from the
`eta`-dependent shape to the constant `1/2`. -/
def flattenShape (d : TailData) (y eta : ℝ) : ℝ :=
  Real.exp ((sigma ((y - d.core.endpoint) / flattenLength) - 1) * logShape eta -
    sigma ((y - d.core.endpoint) / flattenLength) * Real.log 2)

/-- The angular shape is the exponential of minus its logarithm. -/
private theorem shape_eq_exp (eta : ℝ) : shape eta = Real.exp (-logShape eta) := by
  rw [Real.exp_neg, logShape, Real.exp_log (by positivity)]
  rfl

/-- The angular shape is at most one. -/
theorem shape_le_one (eta : ℝ) : shape eta ≤ 1 := by
  unfold shape
  apply inv_le_one_of_one_le₀
  nlinarith [sq_nonneg eta]

/-- The flattened profile is the radial amplitude times the flattening factor. -/
private theorem flattened_eq (d : TailData) (y eta : ℝ) :
    flattened d (y, eta) =
      radialAmplitude d.core.P d.core.dropLength d.core.lam y * flattenShape d y eta := by
  unfold flattened angular flattenFactor flattenShape
  rw [shape_eq_exp]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The flattening factor is at most one, so the amplitude cannot increase. -/
private theorem flattenShape_le_one (d : TailData) (y eta : ℝ) : flattenShape d y eta ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hl : 0 ≤ logShape eta := Real.log_nonneg (by nlinarith [sq_nonneg eta])
  have ha := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (sigma_le_one ((y - d.core.endpoint) / flattenLength))) hl
  have hb := mul_nonneg (sigma_nonneg ((y - d.core.endpoint) / flattenLength))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

/-- The flattened angular weight, carrying the factor `exp (3y/2)`. -/
def flatWeight (d : TailData) (eta y : ℝ) : ℝ :=
  Real.exp (3 * y / 2) * flattened d (y, eta)

/-- The flattened angular history: ideal prefix plus the primitive of the flattened weight. -/
def flatHistory (d : TailData) (eta y : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta + primitive (flatWeight d eta) y

/-- The flattened weight is smooth in `y`. -/
private theorem flatWeight_contDiff (d : TailData) (eta : ℝ) : ContDiff ℝ ∞ (flatWeight d eta) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul
    ((flattened_contDiff d).comp (contDiff_id.prodMk contDiff_const))

/-- The flattened weight is positive. -/
private theorem flatWeight_pos (d : TailData) (eta y : ℝ) : 0 < flatWeight d eta y :=
  mul_pos (Real.exp_pos _) (flattened_pos d _)

/-- The flattened weight is the unflattened weight times the flattening factor. -/
private theorem flatWeight_eq (d : TailData) (eta y : ℝ) :
    flatWeight d eta y = baseWeight d y * flattenShape d y eta := by
  unfold flatWeight baseWeight
  rw [flattened_eq]
  ring

/-- Flattening does not increase the angular weight. -/
private theorem flatWeight_le_base (d : TailData) (eta y : ℝ) :
    flatWeight d eta y ≤ baseWeight d y := by
  rw [flatWeight_eq]
  exact mul_le_of_le_one_right (baseWeight_pos d y).le (flattenShape_le_one d y eta)

/-- For `y ≥ 0` the flattened history lies between zero and the unflattened history. -/
private theorem flatHistory_bounds (d : TailData) (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ flatHistory d eta y ∧ flatHistory d eta y ≤ baseHistory d y := by
  constructor
  · apply add_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) d.core.P_pos.le) (shape_pos eta).le
    · exact intervalIntegral.integral_nonneg hy (fun t _ ↦ (flatWeight_pos d eta t).le)
  · apply add_le_add
    · exact mul_le_of_le_one_right (mul_nonneg (by norm_num) d.core.P_pos.le) (shape_le_one eta)
    · exact intervalIntegral.integral_mono hy
        ((flatWeight_contDiff d eta).continuous.intervalIntegrable 0 y)
        ((baseWeight_contDiff d).continuous.intervalIntegrable 0 y) (flatWeight_le_base d eta)

/-- The flattened weight is jointly smooth in `eta` and `y`. -/
private theorem flatWeight_joint_contDiff (d : TailData) :
    ContDiff ℝ ∞ (Function.uncurry (flatWeight d)) :=
  ((contDiff_const.mul contDiff_snd).div_const 2).exp.mul
    ((flattened_contDiff d).comp (contDiff_snd.prodMk contDiff_fst))

/-- For fixed `y` the flattened history is smooth in `eta`. -/
private theorem flatHistory_contDiff (d : TailData) (y : ℝ) :
    ContDiff ℝ ∞ (fun eta ↦ flatHistory d eta y) :=
  (contDiff_const.mul shape_contDiff).add
    (PDE.Analysis.contDiff_intervalIntegral (flatWeight_joint_contDiff d) 0 y)

/-- The logarithmic `eta`-derivative of the flattened weight. -/
@[expose] def etaRate (d : TailData) (eta y : ℝ) : ℝ :=
  (sigma ((y - d.core.endpoint) / flattenLength) - 1) * (2 * eta / (1 + eta ^ 2))

/-- Derivative of the logarithm of the angular shape. -/
private theorem logShape_hasDerivAt (eta : ℝ) :
    HasDerivAt logShape (2 * eta / (1 + eta ^ 2)) eta := by
  convert! (((hasDerivAt_id eta).pow 2).const_add 1).log (by positivity : 1 + eta ^ 2 ≠ 0) using 1
  simp []

/-- The logarithmic shape derivative `2 eta / (1 + eta ^ 2)` has absolute value at most one. -/
theorem logShape_deriv_bound (eta : ℝ) : |2 * eta / (1 + eta ^ 2)| ≤ 1 := by
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
    abs_of_pos (by positivity : 0 < 1 + eta ^ 2)]
  apply (div_le_one (by positivity : 0 < 1 + eta ^ 2)).mpr
  nlinarith [sq_nonneg (|eta| - 1), sq_abs eta]

/-- The logarithmic `eta`-rate is bounded by one. -/
theorem etaRate_bound (d : TailData) (eta y : ℝ) : |etaRate d eta y| ≤ 1 := by
  unfold etaRate
  rw [abs_mul]
  have hs : |sigma ((y - d.core.endpoint) / flattenLength) - 1| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (sigma_le_one _))]
    linarith [sigma_nonneg ((y - d.core.endpoint) / flattenLength)]
  exact (mul_le_mul hs (logShape_deriv_bound eta) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Derivative of the flattened weight in `eta`. -/
private theorem flatWeight_eta_hasDerivAt (d : TailData) (eta y : ℝ) :
    HasDerivAt (fun eta ↦ flatWeight d eta y) (flatWeight d eta y * etaRate d eta y) eta := by
  have h := (((logShape_hasDerivAt eta).const_mul
    (sigma ((y - d.core.endpoint) / flattenLength) - 1)).sub_const
      (sigma ((y - d.core.endpoint) / flattenLength) * Real.log 2)).exp
  convert! h.const_mul (baseWeight d y) using 1
  · funext p
    exact flatWeight_eq d p y
  · rw [flatWeight_eq]
    dsimp [flattenShape, etaRate]
    ring

/-- The `eta`-derivative of the flattened weight is bounded by the unflattened weight. -/
private theorem flatWeight_eta_bound (d : TailData) (eta y : ℝ) :
    |flatWeight d eta y * etaRate d eta y| ≤ baseWeight d y := by
  rw [abs_mul, abs_of_pos (flatWeight_pos d eta y)]
  exact (mul_le_of_le_one_right (flatWeight_pos d eta y).le (etaRate_bound d eta y)).trans
    (flatWeight_le_base d eta y)

/-- The logarithmic `eta`-rate is continuous in `y`. -/
private theorem etaRate_continuous (d : TailData) (eta : ℝ) : Continuous (etaRate d eta) :=
  (sigma_contDiff.continuous.comp ((continuous_id.sub continuous_const).div_const _)
    |>.sub continuous_const).mul continuous_const

/-- Derivative of the angular shape. -/
theorem shape_hasDerivAt (eta : ℝ) :
    HasDerivAt shape (shape eta * (-(2 * eta / (1 + eta ^ 2)))) eta := by
  have h := (logShape_hasDerivAt eta).fun_neg.exp
  convert! h using 1
  · funext p
    exact shape_eq_exp p
  · rw [← shape_eq_exp]

/-- Derivative of the flattened history in `eta`. -/
private theorem flatHistory_hasDerivAt (d : TailData) (eta y : ℝ) :
    HasDerivAt (fun eta ↦ flatHistory d eta y)
      ((5 / 8) * d.core.P * (shape eta * (-(2 * eta / (1 + eta ^ 2)))) +
        ∫ t in (0 : ℝ)..y, flatWeight d eta t * etaRate d eta t) eta := by
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := flatWeight d) (F' := fun eta t ↦ flatWeight d eta t * etaRate d eta t)
    (bound := baseWeight d) (s := Metric.ball eta 1) (x₀ := eta) (a := 0) (b := y)
    (Metric.ball_mem_nhds eta (by norm_num))
    (Filter.Eventually.of_forall fun p ↦ (flatWeight_contDiff d p).continuous.aestronglyMeasurable)
    ((flatWeight_contDiff d eta).continuous.intervalIntegrable 0 y)
    (((flatWeight_contDiff d eta).continuous.mul (etaRate_continuous d eta)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t _ p _ ↦ by
      simpa only [Real.norm_eq_abs] using flatWeight_eta_bound d p t)
    ((baseWeight_contDiff d).continuous.intervalIntegrable 0 y)
    (Filter.Eventually.of_forall fun t _ p _ ↦ flatWeight_eta_hasDerivAt d p t)
  exact ((shape_hasDerivAt eta).const_mul ((5 / 8) * d.core.P)).fun_add hint.2

/-- The `eta`-derivative of the flattened history is bounded by the unflattened history. -/
private theorem flatHistory_deriv_bound (d : TailData) (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |deriv (fun eta ↦ flatHistory d eta y) eta| ≤ baseHistory d y := by
  rw [(flatHistory_hasDerivAt d eta y).deriv]
  have hpre : |(5 / 8 : ℝ) * d.core.P * (shape eta * (-(2 * eta / (1 + eta ^ 2))))| ≤
      (5 / 8 : ℝ) * d.core.P := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) d.core.P_pos.le), abs_mul,
      abs_of_pos (shape_pos eta), abs_neg]
    have hprod :=
      mul_le_mul (shape_le_one eta) (logShape_deriv_bound eta) (abs_nonneg _) zero_le_one
    simpa using mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) d.core.P_pos.le)
  have hint : |∫ t in (0 : ℝ)..y, flatWeight d eta t * etaRate d eta t| ≤
      ∫ t in (0 : ℝ)..y, baseWeight d t := by
    apply (intervalIntegral.abs_integral_le_integral_abs hy).trans
    apply intervalIntegral.integral_mono hy
      ((((flatWeight_contDiff d eta).continuous.mul
        (etaRate_continuous d eta)).abs).intervalIntegrable 0 y)
      ((baseWeight_contDiff d).continuous.intervalIntegrable 0 y)
    exact flatWeight_eta_bound d eta
  exact (abs_add_le _ _).trans (add_le_add hpre hint)

/-- The flattening ends at a positive coordinate. -/
theorem flattenEnd_pos (d : TailData) : 0 < d.flattenEnd :=
  (d.core.holdStart_pos.trans_le (coreEndpoint_ge_hold d)).trans (flattenEnd_gt_core d)

/-- After flattening, the weight is half the unflattened weight. -/
private theorem flatWeight_uniform (d : TailData) (eta : ℝ) {y : ℝ} (hy : d.flattenEnd ≤ y) :
    flatWeight d eta y = baseWeight d y / 2 := by
  unfold flatWeight baseWeight
  rw [flattened_uniform d eta hy]
  ring

/-- On the hold interval the unflattened weight grows at the exact rate `1 - lam`. -/
private theorem baseWeight_hold (d : TailData) {a y : ℝ}
    (ha : d.core.holdStart ≤ a) (hay : a ≤ y) :
    baseWeight d y = baseWeight d a * Real.exp ((1 - d.core.lam) * (y - a)) := by
  have h := radialAmplitude_hold (P := d.core.P) (lam := d.core.lam)
    d.core.dropLength_pos.le ha hay
  unfold baseWeight
  rw [h]
  calc
    _ = radialAmplitude d.core.P d.core.dropLength d.core.lam a *
        (Real.exp (3 * y / 2) * Real.exp (-(1 / 2 + d.core.lam) * (y - a))) := by ring
    _ = radialAmplitude d.core.P d.core.dropLength d.core.lam a *
        (Real.exp (3 * a / 2) * Real.exp ((1 - d.core.lam) * (y - a))) := by cas
    _ = _ := by ring

/-- After flattening, the history grows by an explicit exponential increment. -/
private theorem flatHistory_increment (d : TailData) (eta : ℝ) {y : ℝ} (hy : d.flattenEnd ≤ y) :
    flatHistory d eta y = flatHistory d eta d.flattenEnd +
      (baseWeight d y - baseWeight d d.flattenEnd) / (2 * (1 - d.core.lam)) := by
  have hk : 1 - d.core.lam ≠ 0 := by linarith [d.core.lam_lt]
  have hderiv : ∀ t ∈ uIcc d.flattenEnd y,
      HasDerivAt (fun t ↦ baseWeight d t / (2 * (1 - d.core.lam))) (flatWeight d eta t) t := by
    intro t ht
    have htF : d.flattenEnd ≤ t := (uIcc_of_le hy ▸ ht).1
    have htH : d.core.holdStart ≤ t :=
      (coreEndpoint_ge_hold d).trans ((flattenEnd_gt_core d).le.trans htF)
    rw [flatWeight_uniform d eta htF]
    convert! (baseWeight_hasDerivAt d t).div_const (2 * (1 - d.core.lam)) using 1
    rw [slope_hold d.core.dropLength_pos.le htH]
    field_simp ; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((flatWeight_contDiff d eta).continuous.intervalIntegrable d.flattenEnd y)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((flatWeight_contDiff d eta).continuous.intervalIntegrable 0 d.flattenEnd)
    ((flatWeight_contDiff d eta).continuous.intervalIntegrable d.flattenEnd y)
  unfold flatHistory primitive
  rw [← hadd, hi]
  ring

/-- The flattened history at the end of flattening, normalized by the weight there. -/
def flatRatio (d : TailData) (eta : ℝ) : ℝ :=
  flatHistory d eta d.flattenEnd / (baseWeight d d.flattenEnd / 2)

/-- The normalized flattened history lies in `[0, 3]` and its `eta`-derivative in `[-3, 3]`. -/
private theorem flatRatio_bounds (d : TailData) (eta : ℝ) :
    0 ≤ flatRatio d eta ∧ flatRatio d eta ≤ 3 ∧ |deriv (flatRatio d) eta| ≤ 3 := by
  have hW : 0 < baseWeight d d.flattenEnd / 2 := half_pos (baseWeight_pos d _)
  have hB : baseHistory d d.flattenEnd / (baseWeight d d.flattenEnd / 2) ≤ 3 := by
    have h := baseHistory_le d (flattenEnd_pos d).le
    rw [le_div_iff₀ (by linarith [d.core.lam_lt])] at h
    rw [div_le_iff₀ hW]
    nlinarith [d.core.lam_lt, d.core.lam_pos, baseWeight_pos d d.flattenEnd]
  have hI := flatHistory_bounds d eta (flattenEnd_pos d).le
  refine ⟨div_nonneg hI.1 hW.le, (div_le_div_of_nonneg_right hI.2 hW.le).trans hB, ?_⟩
  change
    |deriv (fun eta ↦ flatHistory d eta d.flattenEnd / (baseWeight d d.flattenEnd / 2)) eta| ≤ _
  rw [deriv_div_const, abs_div, abs_of_pos hW]
  exact (div_le_div_of_nonneg_right (flatHistory_deriv_bound d eta (flattenEnd_pos d).le)
    hW.le).trans hB

/-- The damping factor accumulated over the uniform wait before the first correction center. -/
def decayFactor (d : TailData) : ℝ :=
  Real.exp (-(1 - d.core.lam) * (d.uniformWait - 3))

/-- The normalized discrepancy at the first correction center. -/
def normalizedDebt (d : TailData) (eta : ℝ) : ℝ :=
  decayFactor d * (1 / (1 - d.core.lam) - flatRatio d eta)

/-- The normalized debt is smooth in `eta`. -/
theorem normalizedDebt_contDiff (d : TailData) : ContDiff ℝ ∞ (normalizedDebt d) :=
  contDiff_const.mul (contDiff_const.sub
    ((flatHistory_contDiff d d.flattenEnd).div_const _))

/-- For `lam ≤ 1/15` the damping factor is at most `exp 3 * lam ^ 28`. -/
private theorem decayFactor_le (d : TailData) (hlam : d.core.lam ≤ 1 / 15) :
    decayFactor d ≤ Real.exp 3 * d.core.lam ^ (28 : ℕ) := by
  have hlog : Real.log (1 / d.core.lam) = -Real.log d.core.lam := by norm_num
  have he : decayFactor d = Real.exp (3 * (1 - d.core.lam)) *
      d.core.lam ^ (30 * (1 - d.core.lam)) := by
    rw [decayFactor, TailData.uniformWait, hlog, Real.rpow_def_of_pos d.core.lam_pos,
      ← Real.exp_add]
    congr 1
    ring
  rw [he, ← Real.rpow_natCast]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [d.core.lam_pos]))
    (Real.rpow_le_rpow_of_exponent_ge d.core.lam_pos (by linarith [d.core.lam_lt])
      (by norm_num; linarith)) (Real.rpow_nonneg d.core.lam_pos.le _) (Real.exp_pos _).le

/-- The normalized debt and its first angular derivative obey the requested
power bound for the waiting duration. The constant is universal. -/
private theorem debt_first_jet_bound (d : TailData) (hlam : d.core.lam ≤ 1 / 15) (eta : ℝ) :
    |normalizedDebt d eta| ≤ (3 * Real.exp 3) * d.core.lam ^ (28 : ℕ) ∧
    |deriv (normalizedDebt d) eta| ≤ (3 * Real.exp 3) * d.core.lam ^ (28 : ℕ) := by
  have he := decayFactor_le d hlam
  have hD : 0 ≤ decayFactor d := (Real.exp_pos _).le
  have hR := flatRatio_bounds d eta
  have hinv : 0 ≤ 1 / (1 - d.core.lam) ∧ 1 / (1 - d.core.lam) ≤ 3 := by
    have hk : 0 < 1 - d.core.lam := by linarith [d.core.lam_lt]
    exact ⟨by positivity, (div_le_iff₀ hk).mpr (by linarith [d.core.lam_lt])⟩
  have hd : deriv (normalizedDebt d) eta = -decayFactor d * deriv (flatRatio d) eta := by
    unfold normalizedDebt
    rw [deriv_const_mul_field, deriv_const_sub]
    ring
  rw [hd, normalizedDebt, abs_mul, abs_mul, abs_neg, abs_of_nonneg hD]
  have hsmall : |1 / (1 - d.core.lam) - flatRatio d eta| ≤ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  constructor <;> nlinarith

/-- The angular history of the unedited full outgoing profile, divided
by its common harmless factor `sqrt 2`. -/
def fullHistory (d : TailData) (eta y : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta +
    ∫ t in (0 : ℝ)..y, Real.exp (3 * t / 2) * finalAngular d (t, eta)

/-- Before the release the full history coincides with the flattened history. -/
private theorem fullHistory_eq_flat (d : TailData) (eta : ℝ) {y : ℝ}
    (hy0 : 0 ≤ y) (hyR : y ≤ d.releaseStart) : fullHistory d eta y = flatHistory d eta y := by
  unfold fullHistory flatHistory primitive
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ y := (uIcc_of_le hy0 ▸ ht).2
  change Real.exp (3 * t / 2) * finalAngular d (t, eta) = flatWeight d eta t
  rw [finalAngular_before_release d eta (ht'.trans hyR)]
  rfl

/-- The first correction center lies after the end of flattening. -/
private theorem first_center_after_flatten (d : TailData) : d.flattenEnd ≤ d.releaseStart - 3 := by
  have h := uniformWait_gt_twentyseven d
  dsimp [TailData.releaseStart]
  linarith

/-- Identification with the endpoint discrepancy and first-center
normalization of the full profile. -/
private theorem normalizedDebt_eq_endpoint (d : TailData) (eta : ℝ) :
    normalizedDebt d eta =
      (baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) - fullHistory d eta d.releaseStart) /
        (baseWeight d (d.releaseStart - 3) / 2) := by
  have hR : 0 ≤ d.releaseStart := (flattenEnd_pos d).le.trans (releaseStart_gt_flattenEnd d).le
  rw [fullHistory_eq_flat d eta hR le_rfl]
  have hI := flatHistory_increment d eta (releaseStart_gt_flattenEnd d).le
  have hconst : baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) -
      flatHistory d eta d.releaseStart =
      baseWeight d d.flattenEnd / (2 * (1 - d.core.lam)) - flatHistory d eta d.flattenEnd := by cas
  have hcenter : baseWeight d (d.releaseStart - 3) =
      baseWeight d d.flattenEnd * Real.exp ((1 - d.core.lam) * (d.uniformWait - 3)) := by
    rw [baseWeight_hold d ((coreEndpoint_ge_hold d).trans (flattenEnd_gt_core d).le)
      (first_center_after_flatten d)]
    congr 2
    dsimp [TailData.releaseStart]
    ring
  rw [hconst, hcenter]
  unfold normalizedDebt flatRatio decayFactor
  rw [show -(1 - d.core.lam) * (d.uniformWait - 3) =
      -((1 - d.core.lam) * (d.uniformWait - 3)) by ring,
    Real.exp_neg]
  field_simp [(baseWeight_pos d d.flattenEnd).ne', Real.exp_ne_zero,
    show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]]

/-- A reset for the scheduled debt, including the uniform first angular
jet estimate needed for later profile estimates. -/
structure ResetWitness (d : TailData) (K : ℝ) where
  /-- The two bump coefficients as a function of the parameter `eta`. -/
  coefficients : ℝ → Coeff
  /-- The coefficients depend smoothly on `eta`. -/
  smooth : ContDiff ℝ ∞ coefficients
  /-- The bumps remove the normalized angular debt. -/
  angular : ∀ eta,
    (∫ u, Real.exp (angularSlope d.core.lam * u) * relative (coefficients eta) u) =
      normalizedDebt d eta
  /-- The bumps leave the pressure integral unchanged. -/
  pressure : ∀ eta,
    (∫ u, Real.exp (pressureSlope d.core.lam * u) *
      ((1 + relative (coefficients eta) u) ^ 2 - 1)) = 0
  /-- The coefficients are of size `K * lam ^ 28`. -/
  coefficient_bound : ∀ eta, ‖coefficients eta‖ ≤ K * d.core.lam ^ (28 : ℕ)
  /-- Their `eta` derivative is of size `K * lam ^ 28`. -/
  eta_derivative_bound : ∀ eta, ‖deriv coefficients eta‖ ≤ K * d.core.lam ^ (28 : ℕ)
  /-- The relative correction and its slope stay small on the edit window. -/
  small_jets : ∀ eta u,
    |relative (coefficients eta) u| ≤ 1 / 2 ∧
      |deriv (relative (coefficients eta)) u| ≤ d.core.lam / 4

/-- The complete outgoing data themselves supply a sufficiently small debt.
No small-debt assumption or parameter-derivative assumption remains. -/
theorem exists_scheduled_reset :
    ∃ lam0 K : ℝ, 0 < lam0 ∧ 0 < K ∧ ∀ d : TailData, d.core.lam < lam0 →
      Nonempty (ResetWitness d K) := by
  obtain ⟨ε, L, hε, hL, hsolve⟩ := uniform_reset_branch
  let C : ℝ := 3 * Real.exp 3
  have hC : 0 < C := by dsimp [C]; positivity
  let lam0 : ℝ := min (1 / 15) (min (ε / C) (1 / (4 * L * C)))
  have hlam0 : 0 < lam0 := lt_min (by norm_num) (lt_min (div_pos hε hC) (by positivity))
  refine ⟨lam0, L * C, hlam0, mul_pos hL hC, fun d hd ↦ ?_⟩
  have hsmall : d.core.lam ≤ 1 / 15 := (lt_of_lt_of_le hd (min_le_left _ _)).le
  have hpow {n : ℕ} (hn : n ≤ 28) : d.core.lam ^ (28 : ℕ) ≤ d.core.lam ^ n :=
    pow_le_pow_of_le_one d.core.lam_pos.le (by linarith [d.core.lam_lt]) hn
  have hδε : C * d.core.lam ^ (28 : ℕ) < ε := by
    apply lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ((hpow (n := 1) (by norm_num)).trans_eq (pow_one _)) hC.le)
    have hlam := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith [(lt_div_iff₀ hC).mp hlam]
  have hδsmall : L * (C * d.core.lam ^ (28 : ℕ)) ≤ d.core.lam / 4 := by
    have hlam := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (lt_div_iff₀ (show 0 < 4 * L * C by positivity)).mp hlam
    have hp :=
      mul_le_mul_of_nonneg_left (hpow (n := 2) (by norm_num)) (show 0 ≤ L * C by positivity)
    nlinarith [mul_lt_mul_of_pos_right hmul d.core.lam_pos]
  have hδ : ∀ eta, normalizedDebt d eta ∈ Ioo (-ε) ε := by
    intro eta
    exact abs_lt.mp ((debt_first_jet_bound d hsmall eta).1.trans_lt hδε)
  obtain ⟨c, hc, _, hceq⟩ := hsolve d.core.lam ⟨d.core.lam_pos.le, d.core.lam_lt.le⟩
  let a : ℝ → Coeff := fun eta ↦ c (normalizedDebt d eta)
  have ha : ContDiff ℝ ∞ a := by
    apply contDiffOn_univ.mp
    exact hc.comp (normalizedDebt_contDiff d).contDiffOn (fun eta _ ↦ hδ eta)
  refine ⟨{
    coefficients := a
    smooth := ha
    angular := fun eta ↦ (hceq _ (hδ eta)).1
    pressure := fun eta ↦ (hceq _ (hδ eta)).2.1
    coefficient_bound := ?_
    eta_derivative_bound := ?_
    small_jets := ?_ }⟩
  · intro eta
    have hb := (hceq _ (hδ eta)).2.2.1
    exact (hb.trans
      (mul_le_mul_of_nonneg_left (debt_first_jet_bound d hsmall eta).1 hL.le)).trans_eq (by ring)
  · intro eta
    have hcD : HasDerivAt c (deriv c (normalizedDebt d eta)) (normalizedDebt d eta) :=
      ((hc.contDiffAt (isOpen_Ioo.mem_nhds (hδ eta))).differentiableAt (by simp)).hasDerivAt
    have hdD := ((normalizedDebt_contDiff d).differentiable (by simp) eta).hasDerivAt
    have hchain := hcD.scomp eta hdD
    change HasDerivAt a _ eta at hchain
    rw [hchain.deriv, norm_smul, Real.norm_eq_abs]
    have hb := (hceq _ (hδ eta)).2.2.2.1
    have hd := (debt_first_jet_bound d hsmall eta).2
    calc
      _ ≤ (C * d.core.lam ^ (28 : ℕ)) * L :=
        mul_le_mul hd hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · intro eta u
    have hv := (hceq _ (hδ eta)).2.2.2.2 u
    have hb := mul_le_mul_of_nonneg_left (debt_first_jet_bound d hsmall eta).1 hL.le
    constructor
    · exact (hv.1.trans (hb.trans hδsmall)).trans (by linarith [d.core.lam_lt])
    · exact hv.2.trans (hb.trans hδsmall)

/-- The center of the first relative bump, three units before release. -/
@[expose] def correctionCenter (d : TailData) : ℝ := d.releaseStart - 3

/-- The amplitude of the uniform exponential matching the profile after flattening. -/
def referenceAmplitude (d : TailData) : ℝ :=
  (radialAmplitude d.core.P d.core.dropLength d.core.lam d.flattenEnd / 2) *
    Real.exp ((1 / 2 + d.core.lam) * d.flattenEnd)

/-- After flattening, the reference exponential equals half the radial amplitude. -/
private theorem reference_matches (d : TailData) {y : ℝ} (hy : d.flattenEnd ≤ y) :
    baseE d.core.lam (referenceAmplitude d) y =
      radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  have hh : d.core.holdStart ≤ d.flattenEnd :=
    (coreEndpoint_ge_hold d).trans (flattenEnd_gt_core d).le
  have h := radialAmplitude_hold (P := d.core.P) (lam := d.core.lam)
    d.core.dropLength_pos.le hh hy
  rw [h]
  unfold baseE referenceAmplitude
  rw [mul_assoc, ← Real.exp_add]
  have he : (1 / 2 + d.core.lam) * d.flattenEnd + (-1 / 2 - d.core.lam) * y =
      -(1 / 2 + d.core.lam) * (y - d.flattenEnd) := by ring
  rw [he]
  ring

/-- The edit window of four units before release starts after flattening ends. -/
theorem last_four_after_flatten (d : TailData) : d.flattenEnd < d.releaseStart - 4 := by
  have h := uniformWait_gt_twentyseven d
  dsimp [TailData.releaseStart]
  linarith

/-- On the edit window the final angular field is the reference exponential. -/
theorem original_matches_reference (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : y ∈ Icc (d.releaseStart - 4) d.releaseStart) :
    finalAngular d (y, eta) = baseE d.core.lam (referenceAmplitude d) y := by
  have hf : d.flattenEnd ≤ y := (last_four_after_flatten d).le.trans hy.1
  rw [finalAngular_uniform_wait d eta hf hy.2, reference_matches d hf]

/-- The weight `exp (3y/2)` turns the reference exponential into `e0 * exp ((1 - lam) y)`. -/
private theorem weighted_baseE (lam e0 y : ℝ) :
    Real.exp (3 * y / 2) * baseE lam e0 y = e0 * Real.exp ((1 - lam) * y) := by
  unfold baseE
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The reference amplitude at the correction center matches half the unflattened weight. -/
private theorem reference_scale (d : TailData) :
    referenceAmplitude d * Real.exp ((1 - d.core.lam) * correctionCenter d) =
      baseWeight d (correctionCenter d) / 2 := by
  rw [← weighted_baseE, reference_matches d (y := correctionCenter d)
    (first_center_after_flatten d)]
  unfold baseWeight
  ring

/-- The relative bumps vanish outside the edit window. -/
theorem relative_zero_outside (d : TailData) (c : Coeff) {y : ℝ}
    (hy : y ∉ Ioo (d.releaseStart - 4) d.releaseStart) :
    relative c (y - correctionCenter d) = 0 := by
  by_contra hn
  obtain ⟨h₁, h₂⟩ := relative_support c hn
  unfold correctionCenter at h₁ h₂
  exact hy ⟨by linarith, by linarith⟩

/-- The complete outgoing angular field after the two relative bumps. -/
@[expose] def correctedAngular (d : TailData) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  finalAngular d p * (1 + relative (c p.2) (p.1 - correctionCenter d))

/-- The corrected angular field is smooth when the coefficients are. -/
theorem correctedAngular_contDiff (d : TailData) (c : ℝ → Coeff) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (correctedAngular d c) :=
  (finalAngular_contDiff d).mul
    (contDiff_const.add (relative_joint_contDiff.comp
      ((hc.comp contDiff_snd).prodMk (contDiff_fst.sub contDiff_const))))

/-- Outside the edit window the corrected field equals the final field. -/
theorem correctedAngular_unchanged (d : TailData) (c : ℝ → Coeff) (eta : ℝ) {y : ℝ}
    (hy : y ∉ Ioo (d.releaseStart - 4) d.releaseStart) :
    correctedAngular d c (y, eta) = finalAngular d (y, eta) := by
  simp [correctedAngular, relative_zero_outside d (c eta) hy]

/-- On the edit window the corrected field is the modified reference exponential. -/
private theorem corrected_matches_reference (d : TailData) (c : ℝ → Coeff) (eta : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (d.releaseStart - 4) d.releaseStart) :
    correctedAngular d c (y, eta) =
      modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (c eta) y := by
  unfold correctedAngular modifiedE
  rw [original_matches_reference d eta ⟨hy.1.le, hy.2.le⟩]

/-- Any function of the corrected field changes as the same function of the reference
exponential does, since the correction only acts on the edit window. -/
private theorem corrected_map_reference (g : ℝ → ℝ) (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) :
    g (correctedAngular d c (y, eta)) - g (finalAngular d (y, eta)) =
      g (modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (c eta) y) -
        g (baseE d.core.lam (referenceAmplitude d) y) := by
  by_cases hy : y ∈ Ioo (d.releaseStart - 4) d.releaseStart
  · rw [corrected_matches_reference d c eta hy, original_matches_reference d eta ⟨hy.1.le, hy.2.le⟩]
  · rw [correctedAngular_unchanged d c eta hy]
    simp [modifiedE, relative_zero_outside d (c eta) hy]

/-- The change made by the correction equals the change of the reference exponential. -/
private theorem corrected_difference_reference (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) :
    correctedAngular d c (y, eta) - finalAngular d (y, eta) =
      modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (c eta) y -
        baseE d.core.lam (referenceAmplitude d) y :=
  corrected_map_reference id d c eta y

/-- The change in the squared field equals the corresponding change for the reference
exponential. -/
theorem corrected_pressure_reference (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) :
    (correctedAngular d c (y, eta)) ^ 2 - (finalAngular d (y, eta)) ^ 2 =
      (modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (c eta) y) ^ 2 -
        (baseE d.core.lam (referenceAmplitude d) y) ^ 2 :=
  corrected_map_reference (· ^ 2) d c eta y

namespace ResetWitness

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

/-- The corrected angular field is positive. -/
theorem positive (p : ℝ × ℝ) : 0 < correctedAngular d w.coefficients p := by
  apply mul_pos (finalAngular_pos d p)
  have h := (abs_le.mp (w.small_jets p.2 (p.1 - correctionCenter d)).1).1
  linarith

/-- The correction leaves the pressure integral unchanged. -/
theorem pressure_neutral (eta : ℝ) :
    (∫ y, (correctedAngular d w.coefficients (y, eta)) ^ 2 -
      (finalAngular d (y, eta)) ^ 2) = 0 := by
  simp_rw [corrected_pressure_reference]
  rw [pressure_integral_formula, w.pressure eta, mul_zero]

/-- The correction changes the weighted angular moment by the normalized debt times half the weight
at the correction center. -/
private theorem angular_change (eta : ℝ) :
    (∫ y, Real.exp (3 * y / 2) *
      (correctedAngular d w.coefficients (y, eta) - finalAngular d (y, eta))) =
      (baseWeight d (correctionCenter d) / 2) * normalizedDebt d eta := by
  simp_rw [corrected_difference_reference]
  have hf : (fun y ↦ Real.exp (3 * y / 2) *
      (modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (w.coefficients eta) y -
        baseE d.core.lam (referenceAmplitude d) y)) =
      (fun y ↦ referenceAmplitude d * (Real.exp ((1 - d.core.lam) * y) *
        relative (w.coefficients eta) (y - correctionCenter d))) := by
    funext y
    calc
      _ = (Real.exp (3 * y / 2) * baseE d.core.lam (referenceAmplitude d) y) *
          relative (w.coefficients eta) (y - correctionCenter d) := by unfold modifiedE; ring
      _ = _ := by rw [weighted_baseE]; ring
  have hm : (∫ y, Real.exp ((1 - d.core.lam) * y) * relative (w.coefficients eta) y) =
      normalizedDebt d eta := w.angular eta
  rw [hf, integral_const_mul, weighted_translate_integral, hm, ← mul_assoc, reference_scale]

end ResetWitness

/-- An integrand vanishing off the edit window has the same integral over `[0, releaseStart]` and
over the line. -/
private theorem integral_edit_window (d : TailData) (f : ℝ → ℝ)
    (hf : ∀ y, y ∉ Ioo (d.releaseStart - 4) d.releaseStart → f y = 0) :
    (∫ y in (0 : ℝ)..d.releaseStart, f y) = ∫ y, f y := by
  have hR : 0 ≤ d.releaseStart := (flattenEnd_pos d).le.trans (releaseStart_gt_flattenEnd d).le
  rw [intervalIntegral.integral_of_le hR]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hf y fun hw ↦
    hy ⟨(flattenEnd_pos d).trans ((last_four_after_flatten d).trans hw.1), hw.2.le⟩

/-- The corrected angular history at release. -/
@[expose] def correctedHistory (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta +
    ∫ t in (0 : ℝ)..d.releaseStart, Real.exp (3 * t / 2) * correctedAngular d c (t, eta)

namespace ResetWitness

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

/-- The corrected history at release has the exact value `baseWeight / (2 (1 - lam))` required by
(A.11). -/
theorem exact_endpoint (eta : ℝ) : correctedHistory d w.coefficients eta =
    baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) := by
  have hc := (correctedAngular_contDiff d w.coefficients w.smooth).continuous
  have hf := (finalAngular_contDiff d).continuous
  have hchange : correctedHistory d w.coefficients eta - fullHistory d eta d.releaseStart =
      (baseWeight d (correctionCenter d) / 2) * normalizedDebt d eta := by
    rw [correctedHistory, fullHistory, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp_rw [← mul_sub]
    rw [integral_edit_window d _ fun y hy ↦ by
      rw [correctedAngular_unchanged d w.coefficients eta hy, sub_self, mul_zero]]
    exact w.angular_change eta
  rw [normalizedDebt_eq_endpoint, correctionCenter,
    mul_div_cancel₀ _ (half_pos (baseWeight_pos d _)).ne'] at hchange
  linarith

end ResetWitness

/-- On the ideal prefix `y ≤ 0` the weighted angular field is an explicit exponential. -/
theorem full_weight_ideal (d : TailData) (eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    Real.exp (3 * y / 2) * finalAngular d (y, eta) =
      (d.core.P * shape eta) * Real.exp ((8 / 5 : ℝ) * y) := by
  rw [finalAngular_before d eta
    (hy.trans (d.core.holdStart_pos.le.trans (coreEndpoint_ge_hold d))),
    angular_ideal d.core.dropLength_pos.le hy]
  calc
    _ = (d.core.P * shape eta) * (Real.exp (3 * y / 2) * Real.exp (y / 10)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- The ideal incoming segment fixes the prefix as an improper integral. -/
theorem history_from_ideal_prefix (d : TailData) (eta : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f)
    (hprefix : ∀ y ≤ 0, f y = (d.core.P * shape eta) * Real.exp ((8 / 5 : ℝ) * y))
    {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn f (Iic y) ∧
      (∫ t in Iic y, f t) = (5 / 8) * d.core.P * shape eta + ∫ t in (0 : ℝ)..y, f t := by
  have hexp : IntegrableOn (fun t ↦ (d.core.P * shape eta) * Real.exp ((8 / 5 : ℝ) * t))
      (Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 8 / 5) 0).const_mul (d.core.P * shape eta)
  have h0 : IntegrableOn f (Iic (0 : ℝ)) :=
    IntegrableOn.congr_fun hexp (fun t ht ↦ (hprefix t ht).symm) measurableSet_Iic
  have hi : IntegrableOn f (Iic y) := by
    rw [← Iic_union_Ioc_eq_Iic hy]
    exact h0.union hf.integrableOn_Ioc
  have he : (∫ t in Iic (0 : ℝ), f t) = (5 / 8) * d.core.P * shape eta := by
    calc
      _ = ∫ t in Iic (0 : ℝ), (d.core.P * shape eta) * Real.exp ((8 / 5 : ℝ) * t) :=
        setIntegral_congr_fun measurableSet_Iic (fun t ht ↦ hprefix t ht)
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 8 / 5) 0]
        norm_num
        ring
  refine ⟨hi, ?_⟩
  have hdiff := intervalIntegral.integral_Iic_sub_Iic h0 hi
  rw [he] at hdiff
  linarith

end History

end NavierStokes.UniformAngularReset
