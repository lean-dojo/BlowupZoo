/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import NavierStokes.Unforced.FreqTr.FreqTrL1
public import NavierStokes.Unforced.Uniqueness.RegEmbedAux
public import PDE.Analysis.Complex.Definitions

/-!
# The projection orthogonal to the frequency, and the heat flow with projection of a field

The heat flow with projection onto divergence-free fields sends the physical field of a symbol `A`
to `φ(τ, ξ) P(ξ) A(ξ)`, where `φ(τ, ξ) = 2π |ξ| e^{-4π² τ |ξ|²}` and `P(ξ)` removes the component
along `ξ`. `Breakdown.SmoothFlow.coe_heatDivFree_physField` proves this for almost every `ξ`, for
`τ > 0` and `A` integrable and square integrable with `A(-ξ) = conj A(ξ)`, if `FieldOpRealized`
holds. `NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin` uses it, and
`NavierStokes.Unforced.CertTorus.BilinSymbol` reuses it.

## Motivation

The bilinear term of the mild framework applies the heat flow and the projection onto
divergence-free fields to an advection term. What does this operator do to a field that is given
by its symbol? This module computes it. It serves the identification of the Fourier solution with
the mild solution, in the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

On the Fourier side the projection onto gradients is the projection of `z` onto the line of
the frequency vector `ξ`, an operator of norm at most one, and `P(ξ) z` is `z` minus that
projection. So `P(ξ) z` is orthogonal to `ξ`, the projection of `P(ξ) z` along `ξ` is zero, and
`P` respects the symmetry `A(-ξ) = conj A(ξ)` of the symbols of real fields. Let `A` be
integrable and square integrable with this symmetry. Its physical field is real and square
integrable and its Fourier transform on `L²` is `A`. The operator of the bilinear term then
multiplies by `φ(τ, ξ) = 2π |ξ| e^{-4π² τ |ξ|²}` and applies `P(ξ)`.

## Main results

All but the last are in the namespace `Breakdown.SmoothFlow.Internal.RegIdentifyDivFree`.

* **general lemma** `Breakdown.SmoothFlow.Internal.RegIdentifyDivFree.divFreeC_eq_sub`,
  `Breakdown.Freq.norm_longitudinal_le` (in `NavierStokes.Unforced.FreqTr.Basic`): `P(ξ) z` is `z`
  minus the projection of `z` along `ξ`, and that projection has norm at most one.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegIdentifyDivFree.inner_freqVec_divFreeC`,
  `Breakdown.SmoothFlow.Internal.RegIdentifyDivFree.longitudinal_divFreeC`: for `ξ ≠ 0`,
  `P(ξ) z` is orthogonal to `ξ`; its projection along `ξ` is zero for every `ξ`.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegIdentifyDivFree.norm_phiFactor_le`: for
  `τ > 0`, `|φ(τ, ξ)| ≤ 2π (1 + (4π² τ)⁻¹)`.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegIdentifyDivFree.freqTrR_complexify_physField`:
  for `A` integrable and square integrable with `A(-ξ) = conj A(ξ)`, the Fourier transform on `L²`
  of the physical field of `A` is the class of `A`.
* **all** `Breakdown.SmoothFlow.coe_heatDivFree_physField`: assume `FieldOpRealized`. For such an
  `A` and `τ > 0`, the heat flow with projection at time `τ` of the physical field of `A` equals
  `φ(τ, ξ) P(ξ) A(ξ)` for almost every `ξ`.
* And 11 further lemmas on classes in `L²`, on the frequency vector and on `φ`.

## Relations

Uses `NavierStokes.Unforced.Uniqueness.RegEmbedAux` and `NavierStokes.Unforced.FreqTr.FreqTrL1`.
Used by `NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin`, and in other folders by
`NavierStokes.Unforced.CertTorus.BilinSymbol`,
`NavierStokes.Unforced.CertTorus.DuhamelSymbolOfBilinSymbol`,
`NavierStokes.Unforced.CertTorus.VelocityOfSymbol`,
`NavierStokes.Unforced.Frac.RegPowerHeatSolenoidal` and
`NavierStokes.Unforced.FracCert.WeakSymbolL1`.

The module uses the shared lemma `Breakdown.SmoothFlow.conjVec_divFreeC_neg` of
`NavierStokes.Unforced.Uniqueness.RegDefs`.

## What stays open

`FieldOpRealized` is a hypothesis of the last theorem; the folder `FreqTr` proves it. The other
lemmas are proved as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace Internal.RegIdentifyDivFree

open Breakdown.SmoothFlow.Internal.RegEmbed

theorem freqVec_zero : freqVec 0 = 0 := map_zero complexifyVec

theorem divFreeC_eq_sub (ξ : Space) (z : Coef) : divFreeC ξ z = z - longitudinal ξ z := by
  rw [divFreeC, Freq.longitudinal_eq, Freq.inner_freqVec, mul_smul, Complex.coe_smul]

/-- For `τ > 0`, `|phiFactor τ ξ| ≤ 2π (1 + (4π² τ)⁻¹)`. -/
theorem norm_phiFactor_le {τ : ℝ} (hτ : 0 < τ) (ξ : Space) :
    ‖phiFactor τ ξ‖ ≤ 2 * π * (1 + (4 * π ^ 2 * τ)⁻¹) := by
  set a := 4 * π ^ 2 * τ with ha_def
  have ha : 0 < a := by positivity
  have hr : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  have hexp := Real.add_one_le_exp (a * ‖ξ‖ ^ 2)
  have hprod : a⁻¹ * (a * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by field_simp
  have h1 : ‖ξ‖ ≤ (1 + a⁻¹) * Real.exp (a * ‖ξ‖ ^ 2) := by
    have h2 : (1 + a⁻¹) * (a * ‖ξ‖ ^ 2 + 1) ≤ (1 + a⁻¹) * Real.exp (a * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    have h3 : (1 + a⁻¹) * (a * ‖ξ‖ ^ 2 + 1) = a * ‖ξ‖ ^ 2 + 1 + ‖ξ‖ ^ 2 + a⁻¹ := by
      rw [mul_add, add_mul, add_mul, hprod]
      ring
    nlinarith [sq_nonneg (‖ξ‖ - 1), mul_nonneg ha.le (sq_nonneg ‖ξ‖)]
  have h4 : ‖ξ‖ * Real.exp (-(a * ‖ξ‖ ^ 2)) ≤ 1 + a⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h1
  have hnn : 0 ≤ phiFactor τ ξ := by unfold phiFactor; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold phiFactor
  rw [← ha_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

theorem inner_freqVec_divFreeC {ξ : Space} (hξ : ξ ≠ 0) (z : Coef) :
    inner ℂ (freqVec ξ) (divFreeC ξ z) = 0 := by
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  rw [divFreeC, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Freq.norm_freqVec,
    ← Freq.inner_freqVec]
  push_cast
  field_simp
  simp

theorem longitudinal_divFreeC (ξ : Space) (z : Coef) : longitudinal ξ (divFreeC ξ z) = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Freq.longitudinal_eq, freqVec_zero]
  · rw [Freq.longitudinal_eq, inner_freqVec_divFreeC hξ, zero_smul, smul_zero]

theorem inner_longitudinal_eq_zero {ξ : Space} {v : Coef} (hv : longitudinal ξ v = 0) (z : Coef) :
    inner ℝ (longitudinal ξ z) v = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Freq.longitudinal_eq, freqVec_zero]
  · have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
    have hf : freqVec ξ ≠ 0 := by
      intro h
      apply hn
      rw [← Freq.norm_freqVec, h, norm_zero]
    have hs : inner ℂ (freqVec ξ) v = 0 := by
      rw [Freq.longitudinal_eq] at hv
      rcases smul_eq_zero.1 hv with h | h
      · exact absurd h (inv_ne_zero (pow_ne_zero _ hn))
      · rcases smul_eq_zero.1 h with h' | h'
        · exact h'
        · exact absurd h' hf
    rw [show inner ℝ (longitudinal ξ z) v = (inner ℂ (longitudinal ξ z) v).re from rfl, Freq.longitudinal_eq, ← Complex.coe_smul, smul_smul, inner_smul_left,
      ← inner_conj_symm, hs]
    simp

/-- For `A` integrable and square integrable with `A(-ξ) = conj A(ξ)`, the Fourier transform on `L²`
of the physical field of `A` is the class of `A`. -/
theorem freqTrR_complexify_physField {A : Space → Coef} (h1 : MemLp A 1 volume)
    (h2 : MemLp A 2 volume) (hA : ∀ ξ, A (-ξ) = conjVec (A ξ)) :
    freqTrR (complexify (toLpOrZero 2 (physField A))) = toLpOrZero 2 A := by
  have hi : Integrable A volume := memLp_one_iff_integrable.1 h1
  have hm : MemLp (physField A) 2 volume := memLp_realVec_freqTrInv hi h2
  have e : complexify (toLpOrZero 2 (physField A)) = freqTrL2.symm (toLpOrZero 2 A) := by
    apply Lp.ext
    filter_upwards [Freq.coe_complexify (toLpOrZero 2 (physField A)), Freq.toLpOrZero_coe hm,
      freqTrInv_ae hi h2] with x a b c
    rw [a, b, ← c]
    exact Freq.complexifyVec_realVec (conjVec_freqTrInv hi hA x)
  rw [e]
  exact freqTrL2.apply_symm_apply _

end Internal.RegIdentifyDivFree

open Internal.RegIdentifyDivFree Internal.RegEmbed in
/-- If `FieldOpRealized` holds, then for `τ > 0`, `heatDivFree τ` of the physical field of `A`
equals `phiFactor τ ξ • divFreeC ξ (A ξ)` for almost every `ξ`. Here `A` is integrable and square
integrable with `A(-ξ) = conj A(ξ)`. -/
theorem coe_heatDivFree_physField (hR : FieldOpRealized) {A : Space → Coef}
    (h1 : MemLp A 1 volume) (h2 : MemLp A 2 volume) (hA : ∀ ξ, A (-ξ) = conjVec (A ξ))
    {τ : ℝ} (hτ : 0 < τ) :
    ((heatDivFree τ (toLpOrZero 2 (physField A)) : X) : Space → Coef) =ᵐ[volume]
      fun ξ => ((phiFactor τ ξ : ℝ) : ℂ) • divFreeC ξ (A ξ) := by
  set k : L2C := fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef)
    (toLpOrZero 2 A) with hk_def
  have hk : (k : Space → Coef) =ᵐ[volume] fun ξ => phiFactor τ ξ • A ξ := by
    have : (k : Space → Coef) =ᵐ[volume]
        fun ξ => (phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) ((toLpOrZero 2 A : Space → Coef) ξ) :=
      hR (ContinuousLinearEquiv.refl ℝ Space)
      (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) (2 * π * (1 + (4 * π ^ 2 * τ)⁻¹))
      ((Freq.continuous_phiFactor τ).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (fun ξ => (norm_smul_le _ _).trans (by
        calc ‖phiFactor τ ξ‖ * ‖ContinuousLinearMap.id ℝ Coef‖ ≤ ‖phiFactor τ ξ‖ * 1 :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact norm_phiFactor_le hτ ξ))
      (toLpOrZero 2 A)
    filter_upwards [this, Freq.toLpOrZero_ae_eq h2] with ξ a b
    rw [a]
    simp [b]
  set c : L2C := fieldOp id (fun ξ => ContinuousLinearMap.id ℝ Coef - longitudinal ξ) k with hc_def
  have hc0 : (c : Space → Coef) =ᵐ[volume] fun ξ => k ξ - longitudinal ξ (k ξ) := by
    have : (c : Space → Coef) =ᵐ[volume]
        fun ξ => (ContinuousLinearMap.id ℝ Coef - longitudinal ξ) ((k : Space → Coef) ξ) :=
      hR (ContinuousLinearEquiv.refl ℝ Space)
      (fun ξ => ContinuousLinearMap.id ℝ Coef - longitudinal ξ) 2
      (aestronglyMeasurable_const.sub Freq.aesm_longitudinal)
      (fun ξ => (norm_sub_le _ _).trans (by
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Coef), Freq.norm_longitudinal_le ξ]))
      k
    filter_upwards [this] with ξ a
    rw [a]
    rfl
  have hc : (c : Space → Coef) =ᵐ[volume] fun ξ => ((phiFactor τ ξ : ℝ) : ℂ) • divFreeC ξ (A ξ) := by
    filter_upwards [hc0, hk] with ξ a b
    rw [a, b, map_smul, ← smul_sub, ← divFreeC_eq_sub, Complex.coe_smul]
  have hcS : c ∈ Sig := by
    simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      _root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    constructor
    · apply Lp.ext
      have hneg : (fun ξ => (c : Space → Coef) (-ξ)) =ᵐ[volume]
          fun ξ => ((phiFactor τ (-ξ) : ℝ) : ℂ) • divFreeC (-ξ) (A (-ξ)) :=
        (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae_eq_comp hc
      filter_upwards [hR (ContinuousLinearEquiv.neg ℝ) (fun _ => conjVec) ‖conjVec‖
        aestronglyMeasurable_const (fun _ => le_rfl) c, hneg, hc] with ξ a b d
      change (reflConj c : Space → Coef) ξ = _ at a
      rw [a]
      change conjVec ((c : Space → Coef) (-ξ)) = _
      rw [b, d, Freq.phiFactor_neg, hA, conjVec_smul, conjVec_divFreeC_neg]
      simp [Complex.conj_ofReal]
    · apply Lp.ext
      have hl : (fieldOp id longitudinal c : Space → Coef) =ᵐ[volume]
          fun ξ => longitudinal ξ ((c : Space → Coef) ξ) :=
        hR (ContinuousLinearEquiv.refl ℝ Space) longitudinal 1
          Freq.aesm_longitudinal Freq.norm_longitudinal_le c
      filter_upwards [hl, hc, Lp.coeFn_zero Coef 2 volume] with ξ a b d
      rw [a, d, b, Complex.coe_smul, map_smul, longitudinal_divFreeC, smul_zero]
      rfl
  have horth : ∀ w ∈ Sig, inner ℝ (k - c) w = 0 := by
    intro w hw
    have hw2 : fieldOp id longitudinal w = 0 := by
      simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
      exact hw.2
    have hwl : ∀ᵐ ξ ∂(volume : Measure Space), longitudinal ξ ((w : Space → Coef) ξ) = 0 := by
      have hl : (fieldOp id longitudinal w : Space → Coef) =ᵐ[volume]
          fun ξ => longitudinal ξ ((w : Space → Coef) ξ) :=
        hR (ContinuousLinearEquiv.refl ℝ Space) longitudinal 1
          Freq.aesm_longitudinal Freq.norm_longitudinal_le w
      filter_upwards [hl, Lp.coeFn_zero Coef 2 volume] with ξ a d
      rw [← a, hw2, d]
      rfl
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_sub k c, hc0, hwl] with ξ a b d
    rw [a, Pi.sub_apply, b, sub_sub_cancel]
    exact inner_longitudinal_eq_zero d _
  have hproj : heatDivFree τ (toLpOrZero 2 (physField A)) = ⟨c, hcS⟩ := by
    have e : heatDivFree τ (toLpOrZero 2 (physField A)) = projX k := by
      simp only [heatDivFree, ContinuousLinearMap.comp_apply, freqTrR_complexify_physField h1 h2 hA, hk_def]
    rw [e]
    apply Subtype.ext
    have := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hcS horth
    rw [Submodule.starProjection_apply] at this
    exact this
  rw [hproj]
  exact hc

end Breakdown.SmoothFlow
