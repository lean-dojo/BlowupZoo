/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import DeGregorio.Comparator.PrincipalValue
import PDE.Analysis.Fourier.HilbertTransform.Dilation
import PDE.Analysis.Fourier.HilbertTransform.Scaling
import PDE.Analysis.MeasureTheory.Lp.Composition.Dilation

/-!
# Dilation invariance of the Comparator notions

The self-similar equation `(1.4)` is invariant under `Ω ↦ Ω(l ·)` for `l > 0`, and so is
Definition 1.1: if `C_ω(t) w(C_l(t) x, t) → Ω` then `C_ω(t) w(l C_l(t) x, t) → Ω(l ·)` in the
same weighted norm, because the weight `1 + x⁻⁴` changes by at most the factor `max 1 l⁴`
under the dilation. The scaling exponent does not change. Reading (R7) of the statement file
uses this invariance.

The dilated profile matters for the self-similar form `(1.5)`. With equal normalization rates
and unit initial scales, `C_ω ~ |c| (T - t)` and `C_l ~ 1 / (|c| (T - t))`, so a dynamically
rescaled limit `F` with rate `c` corresponds to the field `(1.5)` of `F(|c| ·)`.

Besides Mathlib and the copied definitions of the statement file, it uses LeanPDE's dilation of
`Lᵖ` functions, of Lebesgue measure on the line and of the principal value, the last through
`hasHilbertTransformAt_iff`.

## Main results

* `HasH1Derivative.comp_mul`, `IsSelfSimilarProfile.comp_mul`: `H¹` functions and solutions of
  `(1.4)` stay so under `Ω ↦ Ω(l ·)`, `l > 0`.
* `HasHilbertTransformAt.comp_mul`: the principal value commutes with positive dilation.
* `IsExpandingAsymptoticallySelfSimilarSingularity.comp_mul`: Definition 1.1 holds for the
  dilated profile.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Equations (1.4) and (1.5), Definition 1.1 and the rescaling (3.1) to (3.3).
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace DeGregorioBlowup

variable {l : ℝ}

/-- Positive dilation of an `H¹` function: `Ω(l ·)` has derivative `l Ω'(l ·)`. -/
theorem HasH1Derivative.comp_mul {Ω Ω' : ℝ → ℝ} (h : HasH1Derivative Ω Ω') (hl : 0 < l) :
    HasH1Derivative (fun x ↦ Ω (l * x)) (fun x ↦ l * Ω' (l * x)) := by
  obtain ⟨h0, h1, hftc⟩ := h
  refine ⟨h0.comp_smul hl.ne', (h1.comp_smul hl.ne').const_mul l, fun a b ↦ ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hl.ne',
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  exact hftc (l * a) (l * b)

/-- Positive dilation of the principal-value Hilbert transform. -/
theorem HasHilbertTransformAt.comp_mul {f : ℝ → ℝ} {x v : ℝ}
    (h : HasHilbertTransformAt f (l * x) v) (hl : 0 < l) :
    HasHilbertTransformAt (fun y ↦ f (l * y)) x v :=
  hasHilbertTransformAt_iff.mpr ((hasHilbertTransformAt_iff.mp h).dilate hl)


/-- Positive dilation preserves local integrability on the line. -/
private theorem locallyIntegrable_comp_mul {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hl : 0 < l) :
    LocallyIntegrable (fun x ↦ V (l * x)) volume := by
  rw [locallyIntegrable_iff] at hV ⊢
  intro k hk
  have hk' : IsCompact ((fun x ↦ l * x) '' k) := hk.image (continuous_const.mul continuous_id)
  have hind := (hV _ hk').integrable_indicator hk'.measurableSet
  have hcomp := (integrable_comp_mul_left_iff _ hl.ne').mpr hind
  rw [← integrable_indicator_iff hk.measurableSet]
  refine hcomp.congr (ae_of_all _ fun y ↦ ?_)
  have hmem : l * y ∈ (fun x ↦ l * x) '' k ↔ y ∈ k :=
    (mul_right_injective₀ hl.ne').mem_set_image
  change ((fun x ↦ l * x) '' k).indicator V (l * y) = k.indicator (fun x ↦ V (l * x)) y
  by_cases hy : y ∈ k
  · rw [indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (fun h ↦ hy (hmem.mp h))]

/-- The self-similar equation `(1.4)` is invariant under positive dilation of the profile. -/
theorem IsSelfSimilarProfile.comp_mul {Ω : ℝ → ℝ} {cl cω : ℝ} (h : IsSelfSimilarProfile Ω cl cω)
    (hl : 0 < l) : IsSelfSimilarProfile (fun x ↦ Ω (l * x)) cl cω := by
  obtain ⟨Ω', V, hH1, hV, hH, hs⟩ := h
  have hqmp := PDE.Analysis.quasiMeasurePreserving_real_dilation hl.ne'
  refine ⟨fun x ↦ l * Ω' (l * x), fun x ↦ V (l * x), hH1.comp_mul hl,
    locallyIntegrable_comp_mul hV hl, ?_, ?_⟩
  · filter_upwards [hqmp.ae hH] with x hx
    exact hx.comp_mul hl
  · filter_upwards [hqmp.ae hs] with x hx
    have hint : ∫ y in (0 : ℝ)..x, V (l * y) = l⁻¹ * ∫ y in (0 : ℝ)..l * x, V y := by
      rw [intervalIntegral.integral_comp_mul_left _ hl.ne', mul_zero, smul_eq_mul]
    rw [hint, ← hx]
    field_simp

/-- Definition 1.1 is invariant under positive dilation of the profile: the spatial scaling
factor is multiplied by the dilation. -/
theorem IsAsymptoticallySelfSimilarSingularity.comp_mul {T : ℝ} {w : ℝ → ℝ → ℝ} {Ω : ℝ → ℝ}
    {cl cω : ℝ} (h : IsAsymptoticallySelfSimilarSingularity T w Ω cl cω) (hl : 0 < l) :
    IsAsymptoticallySelfSimilarSingularity T w (fun x ↦ Ω (l * x)) cl cω := by
  obtain ⟨hblow, hprofile, hne, hneg, Cω, Cl, hpos, hconv⟩ := h
  refine ⟨hblow, hprofile.comp_mul hl, ?_, hneg, Cω, fun t ↦ l * Cl t,
    fun t ht ↦ ⟨(hpos t ht).1, mul_pos hl (hpos t ht).2⟩, ?_⟩
  · intro hzero
    have hqmp := PDE.Analysis.quasiMeasurePreserving_real_dilation (inv_ne_zero hl.ne')
    apply hne
    filter_upwards [hqmp.ae_eq_comp hzero] with x hx
    simp only [Function.comp_apply, Pi.zero_apply] at hx ⊢
    rwa [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at hx
  · set K : ℝ≥0∞ := ENNReal.ofReal (max 1 (l ^ 4)) * ENNReal.ofReal |l⁻¹| with hK
    have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hsub (G : ℝ → ℝ≥0∞) : ∫⁻ x, G (l * x) = ENNReal.ofReal |l⁻¹| * ∫⁻ y, G y := by
      have h := lintegral_map_equiv G (MeasurableEquiv.mulLeft₀ l hl.ne') (μ := volume)
      rw [MeasurableEquiv.coe_mulLeft₀, Real.map_volume_mul_left hl.ne',
        lintegral_smul_measure, smul_eq_mul] at h
      exact h.symm
    have hweight (x : ℝ) : convergenceWeight x ≤ max 1 (l ^ 4) * convergenceWeight (l * x) := by
      unfold convergenceWeight
      rcases eq_or_ne x 0 with rfl | hx
      · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
          add_zero, mul_one]
        exact le_max_left _ _
      · have hx4 : 0 < x ^ 4 := by positivity
        have hl4 : 0 < l ^ 4 := by positivity
        rw [mul_pow, mul_add, mul_one]
        have h1 : 1 ≤ max 1 (l ^ 4) := le_max_left _ _
        have h2 : 1 / x ^ 4 ≤ max 1 (l ^ 4) * (1 / (l ^ 4 * x ^ 4)) := by
          rw [show max 1 (l ^ 4) * (1 / (l ^ 4 * x ^ 4)) = max 1 (l ^ 4) / l ^ 4 * (1 / x ^ 4) by
            field_simp]
          have : 1 ≤ max 1 (l ^ 4) / l ^ 4 := by
            rw [le_div_iff₀ hl4, one_mul]
            exact le_max_right _ _
          nlinarith [div_pos one_pos hx4]
        linarith
    have hbound (t : ℝ) :
        ∫⁻ x, ENNReal.ofReal (convergenceWeight x * (Cω t * w (l * Cl t * x) t - Ω (l * x)) ^ 2)
          ≤ K * ∫⁻ x, ENNReal.ofReal
            (convergenceWeight x * (Cω t * w (Cl t * x) t - Ω x) ^ 2) := by
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal (max 1 (l ^ 4)) * ENNReal.ofReal
            (convergenceWeight (l * x) * (Cω t * w (Cl t * (l * x)) t - Ω (l * x)) ^ 2) := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left _ _)), ← mul_assoc,
            show Cl t * (l * x) = l * Cl t * x by ring]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hweight x) (sq_nonneg _))
        _ = ENNReal.ofReal (max 1 (l ^ 4)) * (ENNReal.ofReal |l⁻¹| * ∫⁻ y, ENNReal.ofReal
            (convergenceWeight y * (Cω t * w (Cl t * y) t - Ω y) ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            hsub fun y ↦ ENNReal.ofReal (convergenceWeight y * (Cω t * w (Cl t * y) t - Ω y) ^ 2)]
        _ = _ := by rw [hK, mul_assoc]
    have hlim := ENNReal.Tendsto.const_mul hconv (Or.inr hKtop)
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hbound)

/-- The expanding type of Definition 1.1 is invariant under positive dilation of the
profile. -/
theorem IsExpandingAsymptoticallySelfSimilarSingularity.comp_mul {T : ℝ} {w : ℝ → ℝ → ℝ}
    {Ω : ℝ → ℝ} {cl cω : ℝ} (h : IsExpandingAsymptoticallySelfSimilarSingularity T w Ω cl cω)
    (hl : 0 < l) :
    IsExpandingAsymptoticallySelfSimilarSingularity T w (fun x ↦ Ω (l * x)) cl cω :=
  ⟨h.toIsAsymptoticallySelfSimilarSingularity.comp_mul hl, h.expanding⟩

end DeGregorioBlowup
