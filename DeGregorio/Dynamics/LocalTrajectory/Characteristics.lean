/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Basic
import PDE.Analysis.Calculus.MeanValue.ClosedInterval
import PDE.Fluid.DeGregorio.Characteristics
import CAS.ExactTactic

/-!
# Characteristic identities for the constructed local trajectory

The H² Picard output is the initial vorticity multiplied by the flow
Jacobian, including the closed time
traces. At the stationary origin this identity preserves the initial slope
without assuming a second derivative of the evolving vorticity.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open scoped Topology Sobolev

open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

open PDE

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

/-- The coupled output satisfies the stretching formula on any of its
characteristics. Continuity supplies both endpoint values; the PDE is used
only in the open time interval. -/
theorem IsHkFrozenOutput.vorticity_eq_mul_jacobian
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    {X : ℝ → ℝ → ℝ} (hchar : HkForwardCharacteristics hT F c X)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w (X x t) t = w₀ x * Real.exp (∫ s in 0..t, c (X x s) s) := by
  let q : ℝ → ℝ := fun s ↦ c (X x (projIcc 0 T hT s)) s
  have hXc : Continuous (fun s : Icc (0 : ℝ) T ↦ X x s) :=
    hchar.flow_continuous.comp (continuous_const.prodMk continuous_id)
  have hq : Continuous q := h.coefficient_continuous.comp
    ((hXc.comp (continuous_projIcc (h := hT))).prodMk continuous_id)
  let P : ℝ → ℝ := fun s ↦ ∫ r in 0..s, q r
  have hP (s : ℝ) : HasDerivAt P (q s) s :=
    (hq.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hPc : Continuous P :=
    Differentiable.continuous (fun s ↦ (hP s).differentiableAt : Differentiable ℝ P)
  have hc : ContinuousOn (fun s ↦ w (X x s) s * Real.exp (-P s)) (Icc 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (h.continuous.comp (hXc.prodMk continuous_id)).mul
      ((hPc.comp continuous_subtype_val).neg.rexp)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r ↦ w (X x r) r * Real.exp (-P r)) 0 s := by
    apply hasDerivAt_vorticity_integratingFactor h.isClassicalSolutionOn.regularity
      h.isClassicalSolutionOn.transport hs
    · simpa only [one_mul] using hchar.flow_derivative x s (Ioo_subset_Icc_self hs)
    · simpa only [q, projIcc_of_mem hT (Ioo_subset_Icc_self hs),
        (h.velocity_derivative (X x s) s).deriv] using hP s
  have heq := constantOn_Icc_of_hasDerivAt_zero hpos hc hd t ht
  have hPt : P t = ∫ s in 0..t, c (X x s) s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [q, projIcc_of_mem hT ⟨hs.1, hs.2.trans ht.2⟩]
  simp only [P, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
    hchar.flow_initial, h.initial] at heq
  have hfinal := congrArg (fun z ↦ z * Real.exp (P t)) heq
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hfinal
  simpa only [hPt] using hfinal

/-- Differentiating the stretching identity expresses the vorticity derivative
through the logarithmic derivative of the characteristic Jacobian. The initial
datum inherits C¹ regularity from the constructed trajectory. -/
theorem IsHkFrozenOutput.spatial_deriv_eq_along_characteristic
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    {X : ℝ → ℝ → ℝ} (hchar : HkForwardCharacteristics hT F c X)
    (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let J : ℝ → ℝ := fun x ↦ Real.exp (∫ s in 0..t, c (X x s) s)
    deriv (fun y ↦ w y t) (X a t) =
      deriv w₀ a + w₀ a * deriv J a / J a := by
  let J : ℝ → ℝ := fun x ↦ Real.exp (∫ s in 0..t, c (X x s) s)
  have hJ : ContDiff ℝ 1 J := contDiff_one_hkCurve_jacobian_slice hT F hchar ht
  have hw₀ : DifferentiableAt ℝ w₀ a := by
    simpa only [h.initial] using
      ((h.contDiff_vorticity_on_Icc (left_mem_Icc.mpr hT)).differentiable one_ne_zero a)
  have heq : (fun x ↦ w (X x t) t) = fun x ↦ w₀ x * J x :=
    funext fun x ↦ h.vorticity_eq_mul_jacobian hpos hchar x ht
  have hl := ((h.contDiff_vorticity_on_Icc ht).differentiable one_ne_zero
    (X a t)).hasDerivAt.comp a
      (hasDerivAt_hkCurve_hilbert_flow_space hT F h.velocity_derivative
        hchar.flow_initial hchar.flow_derivative a t ht)
  have hr := hw₀.hasDerivAt.mul ((hJ.differentiable one_ne_zero) a).hasDerivAt
  change HasDerivAt (fun x ↦ w (X x t) t)
    (deriv (fun y ↦ w y t) (X a t) * J a) a at hl
  rw [heq] at hl
  have hid := hl.unique hr
  change deriv (fun y ↦ w y t) (X a t) * J a =
    deriv w₀ a * J a + w₀ a * deriv J a at hid
  have hne : J a ≠ 0 := Real.exp_ne_zero _
  dsimp only
  change deriv (fun y ↦ w y t) (X a t) = deriv w₀ a + w₀ a * deriv J a / J a
  field_simp [hne]
  exact hid

/-- At a zero of the initial datum fixed by the flow, stretching and the
spatial chain rule cancel. Only the regularity already constructed in H²
is used, including at both endpoint times. -/
private theorem IsHkFrozenOutput.origin_slope_eq_on_Icc
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hzero : w₀ 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun x ↦ w x t) 0 = deriv w₀ 0 := by
  obtain ⟨X, _, hX₀, hX', _, hgrowth, hXc, _⟩ := exists_hkCurve_hilbert_flow hT F
  have hchar : HkForwardCharacteristics hT F c X :=
    ⟨h.coefficient_continuous, h.hilbert_pair, h.velocity_derivative,
      h.coefficient_bound, hX₀, hX', hXc⟩
  have hXzero : X 0 t = 0 := abs_eq_zero.mp <|
    le_antisymm (by simpa only [abs_zero, zero_mul] using hgrowth 0 t ht)
      (abs_nonneg _)
  simpa only [hXzero, hzero, zero_mul, zero_div, add_zero] using
    h.spatial_deriv_eq_along_characteristic hpos hchar 0 ht

/-- The constructed equal-rate normalization has reciprocal amplitude and
length scales, so it preserves the same origin slope on the closed interval. -/
theorem IsHkFrozenOutput.normalized_origin_slope_eq_on_Icc
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (n : LocalEndpointNormalization (hkCurveHilbertVelocity hT F) T)
    (hzero : w₀ 0 = 0) {τ : ℝ} (hτ : τ ∈ Icc 0 n.duration) :
    deriv (fun x ↦ (dynamicallyRescaledFields n.data
      ⟨w, hkCurveHilbertVelocity hT F⟩).vorticity x τ) 0 = deriv w₀ 0 := by
  have hd := (((h.contDiff_vorticity_on_Icc (n.time_mem hτ)).differentiable
    one_ne_zero (n.data.spatialScale τ * 0)).hasDerivAt.comp 0
      ((hasDerivAt_id 0).const_mul (n.data.spatialScale τ))).const_mul
        (n.data.vorticityScale τ)
  change deriv (fun x ↦ n.data.vorticityScale τ *
    w (n.data.spatialScale τ * x) (n.data.physicalTime τ)) 0 = _
  have heq : deriv (fun x ↦ n.data.vorticityScale τ *
      w (n.data.spatialScale τ * x) (n.data.physicalTime τ)) 0 =
      n.data.vorticityScale τ *
        (deriv (fun x ↦ w x (n.data.physicalTime τ)) 0 * n.data.spatialScale τ) := by
    convert hd.deriv using 1 <;> simp
  rw [heq, h.origin_slope_eq_on_Icc hpos hzero (n.time_mem hτ), n.amplitude_eq]
  have hne := (n.scale_pos τ hτ).ne'
  cas using hne

end DeGregorio.Iteration
