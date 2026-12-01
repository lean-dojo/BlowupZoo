/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Inequalities.Hardy.SingularInterval
public import PDE.Analysis.Fourier.HilbertTransform.RealPair
public import DeGregorio.LinearStability.Estimates.HigherOrder
import CAS.ExactTactic
import PDE.Spaces.Sobolev.Inequalities.EndpointFlux
import PDE.Analysis.MeasureTheory.Integral.InitialLimit
import PDE.Analysis.MeasureTheory.Lp.Continuous

/-!
# Sharp Hardy identities for the De Gregorio interaction

The square completions (4.13) and (4.14) of Chen, Hou and Huang
retain negative boundary terms. They follow from singular-endpoint integration by parts
with the weights `x⁻⁵` and `(x-L)⁻³`.

Endpoint limits and square-integrability are hypotheses; the singular weight need not
be regular at its pole.

## Main results

* `integral_originInteriorCoefficient_sq`, `integral_rightInteriorCoefficient_sq`:
  equations (4.13) and (4.14) before the Hilbert comparison.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2.1, equations (4.13) and (4.14).
-/

@[expose] public section

open PDE.Analysis

namespace DeGregorio.LinearStability

open Filter MeasureTheory Set SobolevSpace.Hardy
open scoped Topology

noncomputable section

-- An integrable derivative supplies a finite trace; the weighted square forces that trace to zero.
private theorem tendsto_zero_of_weighted_memLp
    {b : ℝ} {f f' : ℝ → ℝ} (hb : 0 < b)
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt f (f' x) x)
    (hA : MemLp (fun x ↦ f' x / x) 2 (volume.restrict (Ioo 0 b)))
    (hB : MemLp (fun x ↦ f x / x ^ 2) 2 (volume.restrict (Ioo 0 b))) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hid : MemLp (fun x : ℝ ↦ x) 2 (volume.restrict (Ioo 0 b)) :=
    continuousOn_id.memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self
  have hint : IntegrableOn f' (Ioo 0 b) := by
    apply (hA.integrable_mul hid).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_mul_cancel₀ _ hx.1.ne'
  have hintcc : IntegrableOn f' (Icc 0 b) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (by finiteness) (by finiteness)).mpr hint
  have hinterval {x y : ℝ} (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) :
      IntervalIntegrable f' volume x y := by
    apply (intervalIntegrable_iff' (by finiteness)).mpr
    exact hintcc.mono_set (uIcc_subset_Icc hx hy)
  let a : ℝ := b / 2
  have ha : a ∈ Ioo 0 b := ⟨half_pos hb, by dsimp [a]; linarith⟩
  let F : ℝ → ℝ := fun x ↦ f a - (∫ y in 0..a, f' y) + ∫ y in 0..x, f' y
  have hF : ContinuousOn F (Icc 0 b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn f' (uIcc 0 b) by simpa only [uIcc_of_le hb.le] using hintcc)
    have hc' : ContinuousOn (fun x ↦ ∫ y in 0..x, f' y) (Icc 0 b) := by
      simpa only [uIcc_of_le hb.le] using hc
    exact continuousOn_const.add hc'
  have heq (x : ℝ) (hx : x ∈ Ioo 0 b) : f x = F x := by
    have hclosed : uIcc a x ⊆ Ioo 0 b := by
      intro y hy
      rcases mem_uIcc.mp hy with hy | hy
      · exact ⟨ha.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
      · exact ⟨hx.1.trans_le hy.1, hy.2.trans_lt ha.2⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hd y (hclosed hy)) (hinterval ⟨ha.1.le, ha.2.le⟩ ⟨hx.1.le, hx.2.le⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hinterval ⟨le_rfl, hb.le⟩ ⟨ha.1.le, ha.2.le⟩)
      (hinterval ⟨ha.1.le, ha.2.le⟩ ⟨hx.1.le, hx.2.le⟩)
    dsimp only [F]
    linarith
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (F 0)) := by
    have hneigh : Icc (0 : ℝ) b ∈ 𝓝[>] 0 :=
      mem_of_superset (Ioo_mem_nhdsGT hb) Ioo_subset_Icc_self
    have ht := (hF 0 ⟨le_rfl, hb.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem hneigh)
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    exact (heq x hx).symm
  obtain ⟨t, ht, ht0, hsmall⟩ :=
    exists_seq_tendsto_zero_mul_norm_of_integrableOn_Ioo hB.integrable_sq hb
  have htn : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall fun k ↦ (ht k).1⟩
  have hsq : Tendsto (fun k ↦ f (t k) ^ 2) atTop (𝓝 0) := by
    have hp := (ht0.pow 3).mul hsmall
    simp only [zero_pow (by decide : 3 ≠ 0), zero_mul] at hp
    apply hp.congr'
    apply Eventually.of_forall
    intro k
    change t k ^ 3 * (t k * ‖(f (t k) / t k ^ 2) ^ 2‖) = f (t k) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    field_simp [(ht k).1.ne']
  have hzero : F 0 = 0 := sq_eq_zero_iff.mp
    (tendsto_nhds_unique ((hlim.comp htn).pow 2) hsq)
  simpa only [hzero] using hlim

/-- Equation (4.13), before the Hilbert comparison: the coefficient's exact squared norm.

The endpoint normalization is `u(L) = -c L`. The only singular boundary assumption is
the vanishing of `(u-uₓ(0)x)²/x⁵` at the origin. -/
theorem integral_originInteriorCoefficient_sq
    {L c : ℝ} {u uX : ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ x ∈ Ioo 0 L, HasDerivAt u (uX x) x)
    (huL : u L = -c * L)
    (hA : MemLp (fun x ↦ (uX x - uX 0) / x ^ 2) 2 (volume.restrict (Ioo 0 L)))
    (hB : MemLp (fun x ↦ (u x - uX 0 * x) / x ^ 3) 2 (volume.restrict (Ioo 0 L)))
    (hleft : Tendsto (fun x ↦ (u x - uX 0 * x) ^ 2 / x ^ 5)
      (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto u (𝓝[<] L) (𝓝 (u L))) :
    (∫ x in Ioo 0 L, originInteriorCoefficient u uX x ^ 2) =
      (1 / 25 : ℝ) * (∫ x in Ioo 0 L, ((uX x - uX 0) / x ^ 2) ^ 2) -
        (c + uX 0) ^ 2 / (5 * L ^ 3) := by
  have hv : ∀ x ∈ Ioo 0 L,
      HasDerivAt (fun y ↦ u y - uX 0 * y) (uX x - uX 0) x := by
    intro x hx
    exact (hu x hx).sub (hasDerivAt_const_mul (uX 0))
  have hvL : Tendsto (fun x ↦ u x - uX 0 * x)
      (𝓝[<] L) (𝓝 (u L - uX 0 * L)) :=
    hright.sub (((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 L) (𝓝 L)).mono_left
      inf_le_left).const_mul (uX 0))
  have h := integral_origin_square_completion hL hv hA hB hleft hvL
  have hboundary :
      (u L - uX 0 * L) ^ 2 / (5 * L ^ 5) = (c + uX 0) ^ 2 / (5 * L ^ 3) := by
    rw [huL]
    cas using ne_of_gt hL
  rw [hboundary] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  unfold originInteriorCoefficient
  ring

/-- Equation (4.14), before the Hilbert comparison, including its negative endpoint term.

The endpoint normalization is `u(L) = -c L`. The weighted square-integrability hypotheses force
the left trace at `L`; endpoint continuity is not an additional assumption. -/
theorem integral_rightInteriorCoefficient_sq
    {L c : ℝ} {u uX : ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ x ∈ Ioo 0 L, HasDerivAt u (uX x) x)
    (huL : u L = -c * L)
    (hA : MemLp (fun x ↦ (uX x - uX L) / (x - L)) 2 (volume.restrict (Ioo 0 L)))
    (hB : MemLp (fun x ↦ (u x - u L - uX L * (x - L)) / (x - L) ^ 2)
      2 (volume.restrict (Ioo 0 L)))
    (hleft : Tendsto u (𝓝[>] 0) (𝓝 0)) :
    (∫ x in Ioo 0 L, rightInteriorCoefficient L u uX x ^ 2) =
      (1 / 9 : ℝ) * (∫ x in Ioo 0 L, ((uX x - uX L) / (x - L)) ^ 2) -
        (c + uX L) ^ 2 / (3 * L) := by
  have hv : ∀ x ∈ Ioo 0 L,
      HasDerivAt (fun y ↦ u y - u L - uX L * (y - L)) (uX x - uX L) x := by
    intro x hx
    have hd := ((hu x hx).sub_const (u L)).sub
      (((hasDerivAt_id x).sub_const L).const_mul (uX L))
    simp only [mul_one, id_eq] at hd
    exact hd.congr_of_eventuallyEq <| .of_forall fun y ↦ by simp only [Pi.sub_apply]
  have hv₀ : Tendsto (fun x ↦ u x - u L - uX L * (x - L))
      (𝓝[>] 0) (𝓝 (-u L + uX L * L)) := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, sub_neg_eq_add] using
      (hleft.sub_const (u L)).sub
      ((((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).mono_left
        inf_le_left).sub_const L).const_mul (uX L))
  -- The trace at `L`: with `x = L - t`, the left-endpoint trace on `[0, L / 2]`.
  let w : ℝ → ℝ := fun t ↦ u (L - t) - u L + uX L * t
  let wX : ℝ → ℝ := fun t ↦ -uX (L - t) + uX L
  have hw : ∀ t ∈ Ioo 0 L, HasDerivAt w (wX t) t := by
    intro t ht
    simpa only [w, wX, Function.comp_def, mul_neg_one] using
      (((hu (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
        ((hasDerivAt_id t).const_sub L)).sub_const (u L)).fun_add
          (hasDerivAt_const_mul (uX L))
  have hsub : Ioo (0 : ℝ) (L / 2) ⊆ Ioo 0 L := Ioo_subset_Ioo_right (by linarith)
  have hreflect : MeasurePreserving (fun x : ℝ ↦ L - x)
      (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
    have hpre : (fun x : ℝ ↦ L - x) ⁻¹' Ioo 0 L = Ioo 0 L := by
      ext x
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    simpa only [hpre] using
      (Measure.measurePreserving_sub_left volume L).restrict_preimage
        (s := Ioo 0 L) measurableSet_Ioo
  have hq : MemLp (fun t ↦ wX t / t) 2 (volume.restrict (Ioo 0 (L / 2))) := by
    apply ((hA.comp_measurePreserving hreflect).mono_measure
      (Measure.restrict_mono hsub le_rfl)).ae_eq
    apply Eventually.of_forall
    intro t
    simp only [Function.comp_def, wX]
    rw [show L - t - L = -t by cas, div_neg]
    ring
  have hwB : MemLp (fun t ↦ w t / t ^ 2) 2 (volume.restrict (Ioo 0 (L / 2))) := by
    apply ((hB.comp_measurePreserving hreflect).mono_measure
      (Measure.restrict_mono hsub le_rfl)).ae_eq
    apply Eventually.of_forall
    intro t
    simp only [Function.comp_def, w]
    rw [show L - t - L = -t by cas, neg_sq]
    congr 1
    ring
  have hw0 : ContinuousWithinAt w (Ioi 0) 0 := by
    have hzero := tendsto_zero_of_weighted_memLp (half_pos hL)
      (fun y hy ↦ hw y (hsub hy)) hq hwB
    simpa only [ContinuousWithinAt, w, sub_zero, sub_self, mul_zero, add_zero] using hzero
  have hwc : ContinuousOn w (Icc 0 (L / 2)) := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst h0
      exact (continuousWithinAt_Ioi_iff_Ici.mp hw0).mono Icc_subset_Ici_self
    · exact (hw t ⟨hpos, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have htrace := SobolevSpace.WeightedEndpoint.tendsto_sub_sq_div_cube_left (f' := wX)
    (half_pos hL) hwc (fun y hy ↦ hw y (hsub hy)) hq
  have hout : Tendsto (fun x : ℝ ↦ L - x) (𝓝[<] L) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self, id_eq] using
        ((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 L) (𝓝 L)).mono_left
          (nhdsWithin_le_nhds (s := Iio L))).const_sub L
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr hx
  have hwrefl (x : ℝ) : w (L - x) - w 0 = u x - u L - uX L * (x - L) := by
    dsimp only [w]
    rw [show L - (L - x) = x by cas, sub_zero]
    ring
  have htrace' : Tendsto (fun x ↦ (u x - u L - uX L * (x - L)) ^ 2 / (x - L) ^ 3)
      (𝓝[<] L) (𝓝 0) := by
    have ht := (htrace.comp hout).neg
    simp only [neg_zero] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro x
    change -((w (L - x) - w 0) ^ 2 / (L - x) ^ 3) = _
    rw [hwrefl, show (L - x) ^ 3 = -(x - L) ^ 3 by cas, div_neg, neg_neg]
  have h := integral_right_square_completion hL hv hA hB hv₀ htrace'
  have hboundary :
      (-u L + uX L * L) ^ 2 / (3 * L ^ 3) = (c + uX L) ^ 2 / (3 * L) := by
    rw [huL]
    cas using ne_of_gt hL
  rw [hboundary] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  unfold rightInteriorCoefficient
  ring

end

end DeGregorio.LinearStability
