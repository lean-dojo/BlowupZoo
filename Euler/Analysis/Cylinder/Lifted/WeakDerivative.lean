/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.InnerProductSpace.Calculus

public import Euler.Analysis.Pressure.Regularity.SpatialRegularity
public import Euler.Analysis.Transport.Commutator.Derivatives
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Strong translation derivatives and weak derivatives on the cylinder

Smooth compactly supported vector fields on ℝ³ × T are realized in `LiftL2 period`, and their
translation orbits `t ↦ τ_{t a} f` are differentiable in the L² topology with derivative the
classical directional derivative (`smoothFieldLp_translation_hasDerivAt`). Translation is
antisymmetric for the inner product, so a strong L² translation derivative is a distributional
derivative (`strong_translation_derivative_weak`). The divergence-free space is invariant under
translations and closed under their strong derivatives.

## Main definitions

* `fieldFDeriv`: the full derivative of a field in covering coordinates, evaluated at the center
* `smoothFieldLp`: the L² class of a smooth compact vector field
* `derivativeFieldLp`: the L² class of the directional derivative of a compact test field

## Main results

* `fieldFDeriv_compact`: the full derivative of a compactly supported field is compactly supported
* `fieldDerivative_compact`: a directional derivative of a compactly supported field is compactly
  supported
* `translationPath_continuous`: the translation path `t ↦ t a` projected to the cylinder is
  continuous
* `smoothFieldLp_ae`: the L² class agrees almost everywhere with the field
* `derivativeFieldLp_ae`: the L² class agrees almost everywhere with the directional derivative
* `smoothFieldLp_translation_hasDerivAt`: the L² translation orbit of a smooth compact field is
  differentiable at zero, with derivative the L² class of its directional derivative
* `translation_derivative_pairing`: strong translation derivatives are antisymmetric:
  `⟪f', g⟫ = -⟪f, g'⟫`
* `strong_translation_derivative_weak`: a strong L² translation derivative is the distributional
  derivative

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.LiftedWeakDerivative

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.TransportDerivatives Euler.PressureSpatialRegularity
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

section FieldCalculus

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The full derivative of a field in covering coordinates, evaluated at the center. -/
@[expose]
def fieldFDeriv (f : LiftDomain period → W) (x : LiftDomain period) : LiftTangent →L[ℝ] W :=
  fderiv ℝ (localFieldLift period f x) 0

omit [Fact (0 < period)] in
/-- The local lift of the full derivative field is the derivative of the local lift. -/
theorem localFieldLift_fieldFDeriv (f : LiftDomain period → W) (x : LiftDomain period) :
    localFieldLift period (fieldFDeriv period f) x = fderiv ℝ (localFieldLift period f x) := by
  funext h
  exact fderiv_localFieldLift_shift period f x h

omit [Fact (0 < period)] in
/-- The full derivative field of a field with smooth local lifts again has smooth local lifts. -/
theorem fieldFDeriv_smooth (f : LiftDomain period → W)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (fieldFDeriv period f) x) := by
  rw [localFieldLift_fieldFDeriv]
  exact (hf x).fderiv_right (by simp)

omit [Fact (0 < period)] in
/-- The full derivative vanishes off the topological support. -/
theorem fieldFDeriv_zero_outside (f : LiftDomain period → W) (x : LiftDomain period)
    (hx : x ∉ tsupport f) : fieldFDeriv period f x = 0 := by
  have hc : Continuous (fun h : LiftTangent ↦
      (x.1 + h.1, x.2 + (h.2 : AddCircle period))) :=
    (continuous_const.add continuous_fst).prodMk
      (continuous_const.add ((AddCircle.continuous_mk' period).comp continuous_snd))
  have ht : Filter.Tendsto (fun h : LiftTangent ↦
      (x.1 + h.1, x.2 + (h.2 : AddCircle period))) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto (0 : LiftTangent)
  have hz : localFieldLift period f x =ᶠ[𝓝 0] (fun _ : LiftTangent ↦ (0 : W)) :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto ht
  change fderiv ℝ (localFieldLift period f x) 0 = 0
  rw [hz.fderiv_eq]
  simp

omit [Fact (0 < period)] in
/-- The full derivative of a compactly supported field is compactly supported. -/
theorem fieldFDeriv_compact (f : LiftDomain period → W) (hf : HasCompactSupport f) :
    HasCompactSupport (fieldFDeriv period f) :=
  HasCompactSupport.intro hf (fieldFDeriv_zero_outside period f)

omit [Fact (0 < period)] in
/-- A directional derivative of a compactly supported field is compactly supported. -/
theorem fieldDerivative_compact (a : LiftTangent) (f : LiftDomain period → W)
    (hf : HasCompactSupport f) : HasCompactSupport (fieldDerivative period a f) := by
  apply (fieldFDeriv_compact period f hf).mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change fieldFDeriv period f x a = 0
  rw [hx]
  rfl

/-- A directional derivative of a compact smooth field is square integrable. -/
private theorem fieldDerivative_memLp (a : LiftTangent) (f : LiftDomain period → W)
    (hfc : HasCompactSupport f) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    MemLp (fieldDerivative period a f) 2 (liftMeasure period) :=
  (smoothField_continuous period _
    (fieldDerivative_smooth period a f hf)).memLp_of_hasCompactSupport
    (fieldDerivative_compact period a f hfc)

omit [Fact (0 < period)] in
/-- A compact smooth field has uniformly bounded second derivatives. -/
private theorem compact_smooth_second_derivative_bound (f : LiftDomain period → W)
    (hfc : HasCompactSupport f) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∃ M : ℝ≥0, ∀ x y, ‖fderiv ℝ (fderiv ℝ (localFieldLift period f x)) y‖ ≤ M := by
  let F := fieldFDeriv period (fieldFDeriv period f)
  have hFc : HasCompactSupport F := fieldFDeriv_compact period _ (fieldFDeriv_compact period f hfc)
  have hFs : ∀ x, ContDiff ℝ ∞ (localFieldLift period F x) :=
    fieldFDeriv_smooth period _ (fieldFDeriv_smooth period f hf)
  have hFb := (hFc.isCompact_range (smoothField_continuous period F hFs)).isBounded
  obtain ⟨M, hM, hbound⟩ := hFb.exists_pos_norm_le
  refine ⟨⟨M, hM.le⟩, fun x y ↦ ?_⟩
  have hBy := hbound (F (x.1 + y.1, x.2 + (y.2 : AddCircle period))) (Set.mem_range_self _)
  change ‖fderiv ℝ (localFieldLift period (fieldFDeriv period f)
    (x.1 + y.1, x.2 + (y.2 : AddCircle period))) 0‖ ≤ M at hBy
  rw [fderiv_localFieldLift_shift, localFieldLift_fieldFDeriv] at hBy
  exact hBy

end FieldCalculus

omit [Fact (0 < period)] in
/-- The translation path `t ↦ t a` projected to the cylinder is continuous. -/
theorem translationPath_continuous (a : LiftTangent) : Continuous (translationPath period a) :=
  (coveringMap_isOpenQuotient period).isQuotientMap.continuous.comp
    (continuous_id.smul continuous_const)

/-- Translation by `a` is adjoint to translation by `-a`. -/
private theorem translation_pairing (a : LiftDomain period) (f g : LiftL2 period) :
    ⟪translation period a f, g⟫_ℝ = ⟪f, translation period (-a) g⟫_ℝ := by
  have hi := (translation period a).inner_map_map f (translation period (-a) g)
  simpa only [translation_add, add_neg_cancel, translation_zero] using hi

omit [Fact (0 < period)] in
/-- A compact field has one compact set containing its support and the supports of all its
translates for `|t| ≤ 1`. -/
private theorem compact_translation_support (a : LiftTangent)
    (f : LiftDomain period → ℝ^3) (hfc : HasCompactSupport f) :
    ∃ K : Set (LiftDomain period), IsCompact K ∧ tsupport f ⊆ K ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ x ∉ K, f (x + translationPath period a t) = 0 := by
  let K := (fun p : LiftDomain period × ℝ ↦ p.1 - translationPath period a p.2) ''
    (tsupport f ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (hfc.isCompact.prod isCompact_Icc).image
    (continuous_fst.sub ((translationPath_continuous period a).comp continuous_snd))
  refine ⟨K, hK, ?_, ?_⟩
  · intro x hx
    refine ⟨(x, 0), ⟨hx, by constructor <;> norm_num⟩, ?_⟩
    simp
  · intro t ht x hx
    by_contra hn
    apply hx
    refine ⟨(x + translationPath period a t, t),
      ⟨subset_tsupport f (Function.mem_support.mpr hn), abs_le.mp ht⟩, ?_⟩
    simp

/-- The L² class of a smooth compact vector field. -/
@[expose] def smoothFieldLp (f : LiftDomain period → ℝ^3) (hfc : HasCompactSupport f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) : LiftL2 period :=
  ((smoothField_continuous period f hf).memLp_of_hasCompactSupport hfc).toLp f

/-- The L² class agrees almost everywhere with the field. -/
theorem smoothFieldLp_ae (f : LiftDomain period → ℝ^3) (hfc : HasCompactSupport f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    smoothFieldLp period f hfc hf =ᵐ[liftMeasure period] f :=
  ((smoothField_continuous period f hf).memLp_of_hasCompactSupport hfc).coeFn_toLp

/-- The L² class of the directional derivative of a compact test field. -/
def derivativeFieldLp (a : LiftTangent) (f : LiftDomain period → ℝ^3)
    (hfc : HasCompactSupport f) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    LiftL2 period := (fieldDerivative_memLp period a f hfc hf).toLp (fieldDerivative period a f)

/-- The L² class agrees almost everywhere with the directional derivative. -/
theorem derivativeFieldLp_ae (a : LiftTangent) (f : LiftDomain period → ℝ^3)
    (hfc : HasCompactSupport f) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    derivativeFieldLp period a f hfc hf =ᵐ[liftMeasure period] fieldDerivative period a f :=
  (fieldDerivative_memLp period a f hfc hf).coeFn_toLp

omit [Fact (0 < period)] in
/-- Pointwise second-order Taylor remainder for translation of a smooth field, with the bound `M` on
second derivatives. -/
private theorem field_translation_remainder (a : LiftTangent)
    (f : LiftDomain period → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (M : ℝ≥0)
    (hDD : ∀ x y, ‖fderiv ℝ (fderiv ℝ (localFieldLift period f x)) y‖ ≤ M)
    (t : ℝ) (x : LiftDomain period) :
    ‖f (x + translationPath period a t) - f x - t • fieldDerivative period a f x‖ ≤
      (M : ℝ) * ‖a‖ ^ 2 * |t| ^ 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ localFieldLift period f x (u • a))
      (fderiv ℝ (localFieldLift period f x) (s • a) a) s := by
    intro s
    have hF := (((hf x).differentiable (by simp)) (s • a)).hasFDerivAt
    convert hF.comp_hasDerivAt s ((hasDerivAt_id s).smul_const a) using 1 <;>
      first | rfl | simp
  have hr := uniform_derivative_remainder
    (fun s ↦ localFieldLift period f x (s • a))
    (fun s ↦ fderiv ℝ (localFieldLift period f x) (s • a) a) hd (M * ‖a‖₊ ^ 2)
    (fun s ↦ by simpa only [zero_smul, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm] using
      directionalDerivative_line_lipschitz (localFieldLift period f x) (hf x) M (hDD x) a s) t
  change ‖f (x.1 + (t • a).1, x.2 + ((t • a).2 : AddCircle period)) - f x -
    t • fieldDerivative period a f x‖ ≤ _
  simpa only [localFieldLift, zero_smul, Prod.fst_zero, Prod.snd_zero,
    AddCircle.coe_zero, add_zero, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm,
    fieldDerivative] using hr

/-- The L² translation orbit of a smooth compact field is differentiable at zero, with derivative
the L² class of its directional derivative. -/
theorem smoothFieldLp_translation_hasDerivAt (a : LiftTangent)
    (f : LiftDomain period → ℝ^3) (hfc : HasCompactSupport f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    HasDerivAt (fun t ↦ translation period (translationPath period a t)
      (smoothFieldLp period f hfc hf)) (derivativeFieldLp period a f hfc hf) 0 := by
  obtain ⟨M, hM⟩ := compact_smooth_second_derivative_bound period f hfc hf
  obtain ⟨K, hK, hKf, hKshift⟩ := compact_translation_support period a f hfc
  let f₀ := smoothFieldLp period f hfc hf
  let df := derivativeFieldLp period a f hfc hf
  let χ : Lp ℝ 2 (liftMeasure period) :=
    indicatorConstLp 2 hK.isClosed.measurableSet hK.measure_ne_top (1 : ℝ)
  have hR : ∀ t : ℝ, |t| ≤ 1 →
      ‖translation period (translationPath period a t) f₀ - f₀ - t • df‖ ≤
        ((M : ℝ) * ‖a‖ ^ 2 * |t| ^ 2) * ‖χ‖ := by
    intro t ht
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [translation_ae period (translationPath period a t) f₀,
      (measurePreserving_translation period (translationPath period a t)).quasiMeasurePreserving.ae
        (smoothFieldLp_ae period f hfc hf), smoothFieldLp_ae period f hfc hf,
      derivativeFieldLp_ae period a f hfc hf,
      Lp.coeFn_sub (translation period (translationPath period a t) f₀) f₀,
      Lp.coeFn_smul t df,
      Lp.coeFn_sub (translation period (translationPath period a t) f₀ - f₀) (t • df),
      (indicatorConstLp_coeFn (p := 2) (hs := hK.isClosed.measurableSet)
        (hμs := hK.measure_ne_top) (c := (1 : ℝ)))]
      with x hτ hfx hf₀ hdf hsub hsmul hrem hχ
    simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul hrem
    rw [hrem, hsub, hsmul, hτ, hfx, hf₀, hdf]
    change ‖f (x + translationPath period a t) - f x -
      t • fieldDerivative period a f x‖ ≤ (M : ℝ) * ‖a‖ ^ 2 * |t| ^ 2 * ‖χ x‖
    change χ x = _ at hχ
    rw [hχ]
    by_cases hx : x ∈ K
    · simpa only [Set.indicator_of_mem hx, norm_one, mul_one] using
        field_translation_remainder period a f hf M hM t x
    · have hxf : x ∉ tsupport f := fun h ↦ hx (hKf h)
      have hdz : fieldDerivative period a f x = 0 := by
        change fieldFDeriv period f x a = 0
        rw [fieldFDeriv_zero_outside period f x hxf]
        rfl
      rw [hKshift t ht x hx, image_eq_zero_of_notMem_tsupport hxf, hdz,
        Set.indicator_of_notMem hx]
      simp
  apply (hasDerivAt_iff_tendsto
    (f := fun t ↦ translation period (translationPath period a t) f₀)
    (f' := df) (x := (0 : ℝ))).mpr
  simp only [translationPath_zero, translation_zero, sub_zero]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun t ↦ by positivity
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    have ht' : |t| ≤ 1 := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ht.le
    calc
      _ ≤ ‖t‖⁻¹ * (((M : ℝ) * ‖a‖ ^ 2 * |t| ^ 2) * ‖χ‖) :=
        mul_le_mul_of_nonneg_left (hR t ht') (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ ((M : ℝ) * ‖a‖ ^ 2 * ‖χ‖) * |t| := by
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [Real.norm_eq_abs]
          field_simp
          ring_nf
          exact le_rfl
  · simpa only [Pi.mul_def, abs_zero, mul_zero] using
      (continuous_const.mul continuous_abs).tendsto (0 : ℝ)

/-- Strong translation derivatives are antisymmetric: `⟪f', g⟫ = -⟪f, g'⟫`. -/
theorem translation_derivative_pairing (a : LiftTangent) (f f' g g' : LiftL2 period)
    (hf : HasDerivAt (fun t ↦ translation period (translationPath period a t) f) f' 0)
    (hg : HasDerivAt (fun t ↦ translation period (translationPath period a t) g) g' 0) :
    ⟪f', g⟫_ℝ = -⟪f, g'⟫_ℝ := by
  have hleft : HasDerivAt (fun t ↦
      ⟪translation period (translationPath period a t) f, g⟫_ℝ) ⟪f', g⟫_ℝ 0 := by
    simpa only [translationPath_zero, translation_zero, inner_zero_right, zero_add] using
      hf.inner ℝ (hasDerivAt_const (0 : ℝ) g)
  have hneg : HasDerivAt (fun t ↦ translation period (translationPath period a (-t)) g)
      (-g') 0 := by
    convert hg.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg) (by simp) using 1 <;>
      first | rfl | simp
  have hright : HasDerivAt (fun t ↦
      ⟪f, translation period (translationPath period a (-t)) g⟫_ℝ) (-⟪f, g'⟫_ℝ) 0 := by
    simpa only [inner_neg_right, inner_zero_left, add_zero] using
      (hasDerivAt_const (0 : ℝ) f).inner ℝ hneg
  have heq : (fun t ↦ ⟪translation period (translationPath period a t) f, g⟫_ℝ) =
      fun t ↦ ⟪f, translation period (translationPath period a (-t)) g⟫_ℝ := by
    funext t
    simpa only [translationPath_neg] using
      translation_pairing period (translationPath period a t) f g
  rw [heq] at hleft
  exact hleft.unique hright

/-- A strong L² translation derivative is the distributional derivative. -/
theorem strong_translation_derivative_weak (a : LiftTangent) (f f' : LiftL2 period)
    (hf : HasDerivAt (fun t ↦ translation period (translationPath period a t) f) f' 0)
    (φ : LiftDomain period → ℝ^3) (hφc : HasCompactSupport φ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localFieldLift period φ x)) :
    (∫ x, ⟪f' x, φ x⟫_ℝ ∂liftMeasure period) =
      -(∫ x, ⟪f x, fieldDerivative period a φ x⟫_ℝ ∂liftMeasure period) := by
  have hp := translation_derivative_pairing period a f f'
    (smoothFieldLp period φ hφc hφ) (derivativeFieldLp period a φ hφc hφ) hf
    (smoothFieldLp_translation_hasDerivAt period a φ hφc hφ)
  calc
    _ = ⟪f', smoothFieldLp period φ hφc hφ⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [smoothFieldLp_ae period φ hφc hφ] with x hx
      rw [hx]
    _ = -⟪f, derivativeFieldLp period a φ hφc hφ⟫_ℝ := hp
    _ = _ := by
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [derivativeFieldLp_ae period a φ hφc hφ] with x hx
      rw [hx]

end Euler.LiftedWeakDerivative

end

end
