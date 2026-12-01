/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# The dilation on symbols: norm, group law and exchange with the heat flow

On symbols the dilation is `(D_μ g)(ξ) = (√μ)⁻¹ g(ξ/√μ)`, and for `μ, ν > 0` it obeys the rules of
the self-similar scaling: `‖D_μ g‖ = μ^(1/4) ‖g‖`, `D_1 = id`, `D_{μν} = D_μ D_ν` and
`D_μ G(μ t) = G(t) D_μ` with the heat flow `G` at `t ≥ 0`. This is `Breakdown.Freq.dilationAlgebra`,
which proves `DilationAlgebra` for `dilX` and `heatX` from `FieldOpRealized` and `HeatSemigroup`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.dilation_holds`, and
`NavierStokes.Unforced.Cert.DenseEnergyCurveBand` uses it too.

## Motivation

Does the dilation `D_μ` of the model satisfy the rules of the abstract setting:
`‖D_μ u‖ = μ^(1/4) ‖u‖`, `D_1 = id`, `D_{μν} = D_μ D_ν` and `D_μ G(μ t) = G(t) D_μ` (fields
`D_norm`, `D_one`, `D_mul`, `D_G` of `Breakdown.MildFramework`)? These rules carry the
self-similar scaling of the equations. The module serves the realization on the Fourier side
(step 1 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

On symbols the dilation is `(D_μ g)(ξ) = (√μ)⁻¹ g(ξ/√μ)`; on fields it is `f ↦ √μ f(√μ ·)`.
The change of variables `ξ ↦ ξ/√μ` in three dimensions gives `‖D_μ g‖ = μ^(1/4) ‖g‖` in `L²`.
The dilation keeps the subspace `Sig`, because the reality condition and the projection along
`ξ` do not change under `ξ ↦ c ξ` with `c > 0`. The group law is the composition of two
rescalings. The exchange with the heat flow is the identity
`exp(-4π² μ t |ξ/√μ|²) = exp(-4π² t |ξ|²)` of the multipliers.

## Main results

* **all** `Breakdown.Freq.dilationAlgebra`: if `FieldOpRealized` and `HeatSemigroup` hold, then
  the five clauses of `DilationAlgebra` hold: the norm rule, `dilX 1 = id`, the group law, the
  exchange with `heatX`, and `dilX μ` is the restriction of `dilL2 μ` to `X` for `μ > 0`.
* **all** `Breakdown.Freq.Internal.Dilation.dilL2_ae`: almost everywhere,
  `dilL2 μ f (ξ) = (√μ)⁻¹ f(ξ/√μ)`, for `μ > 0`.
* **all** `Breakdown.Freq.Internal.Dilation.dilL2_mem`: `dilL2 μ` maps `Sig` into `Sig`.
* **all** `Breakdown.Freq.Internal.Dilation.dilX_coe`: `dilX μ x`, seen in `L²`, is
  `dilL2 μ x`.
* **all** `Breakdown.Freq.Internal.Dilation.norm_dilL2`: `‖dilL2 μ f‖ = μ^(1/4) ‖f‖`.
* **all** `Breakdown.Freq.Internal.Dilation.heatL2_ae`: almost everywhere, `heatL2 t f` is the
  product of `f` with `heatFactor t`.
* **general lemma** `Breakdown.Freq.Internal.Dilation.heatFactor_dil`:
  `heatFactor (μ t) (ξ/√μ) = heatFactor t ξ` for `μ > 0` and `t ≥ 0`.
* **general lemma** `Breakdown.Freq.Internal.Dilation.fieldOp_isRealizedBy_of_exists`,
  `Breakdown.Freq.Internal.Dilation.fieldOp_eq_zero_of_not`: `fieldOp A F` has its formula if
  some bounded operator has it, and is zero otherwise.

There are 2 further lemmas.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`;
`NavierStokes.Unforced.FreqTr.FieldOp` and `NavierStokes.Unforced.FreqTr.Heat` prove them.
`NavierStokes.Unforced.FreqTr.Realization` uses the theorem as `Breakdown.Freq.dilation_holds`.
`NavierStokes.Unforced.Cert.DenseEnergyCurveBand`,
`NavierStokes.Unforced.Cert.FreeTransportHeatLimit` and `NavierStokes.Unforced.Frac.RDilation`
reuse the lemmas.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.Dilation

theorem fieldOp_isRealizedBy_of_exists {A : Space → Space} {F : Space → Coef →L[ℝ] Coef}
    (h : ∃ T, IsRealizedBy T A F) : IsRealizedBy (fieldOp A F) A F := by
  unfold fieldOp
  rw [dite_eq_left h]
  exact h.choose_spec

theorem fieldOp_eq_zero_of_not {A : Space → Space} {F : Space → Coef →L[ℝ] Coef}
    (h : ¬ ∃ T, IsRealizedBy T A F) : fieldOp A F = 0 := by
  unfold fieldOp
  rw [dite_eq_right h]

/-- If `FieldOpRealized` holds, then for `μ > 0`, `dilL2 μ f (ξ) = (√μ)⁻¹ f(ξ/√μ)` for almost every
`ξ`. Here `f` is in `L²(ℝ³; ℂ³)`, and `FieldOpRealized` says that `fieldOp E F` acts by its formula
`ξ ↦ F ξ (f (E ξ))` for every linear equivalence `E` of `ℝ³` and every bounded measurable multiplier
`F`. -/
theorem dilL2_ae (h1 : FieldOpRealized) {μ : ℝ} (hμ : 0 < μ) (f : L2C) :
    (dilL2 μ f : Space → Coef) =ᵐ[volume]
      fun ξ => (Real.sqrt μ)⁻¹ • (f : Space → Coef) ((Real.sqrt μ)⁻¹ • ξ) := by
  have hc : (Real.sqrt μ)⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 hμ)).ne'
  have := h1 (LinearEquiv.smulOfNeZero ℝ Space _ hc).toContinuousLinearEquiv
    (fun _ => (Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Coef)
    ‖(Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Coef‖
    aestronglyMeasurable_const (fun _ => le_rfl) f
  have e : fieldOp (⇑(LinearEquiv.smulOfNeZero ℝ Space _ hc).toContinuousLinearEquiv)
      (fun _ => (Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Coef) = dilL2 μ := rfl
  rw [e] at this
  exact this.mono fun ξ hξ => by rw [hξ]; rfl

/-- If `FieldOpRealized` holds, `heatL2 t f` equals `ξ ↦ heatFactor t ξ • f ξ` almost everywhere,
for every `t` and every `f` in `L²(ℝ³; ℂ³)`. -/
theorem heatL2_ae (h1 : FieldOpRealized) (t : ℝ) (f : L2C) :
    (heatL2 t f : Space → Coef) =ᵐ[volume] fun ξ => heatFactor t ξ • (f : Space → Coef) ξ := by
  have hcont : Continuous (fun ξ : Space => heatFactor t ξ) := by
    unfold heatFactor
    fun_prop
  have hF : Continuous (fun ξ : Space => heatFactor t ξ • ContinuousLinearMap.id ℝ Coef) :=
    hcont.smul continuous_const
  have hb : ∀ ξ, ‖heatFactor t ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ 1 := fun ξ => by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    calc |heatFactor t ξ| * ‖ContinuousLinearMap.id ℝ Coef‖ ≤ 1 * 1 :=
          mul_le_mul (heatFactor_le t ξ) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have := h1 (ContinuousLinearEquiv.refl ℝ Space) _ 1 hF.aestronglyMeasurable hb f
  have e : fieldOp (⇑(ContinuousLinearEquiv.refl ℝ Space))
      (fun ξ => heatFactor t ξ • ContinuousLinearMap.id ℝ Coef) = heatL2 t := rfl
  rw [e] at this
  exact this.mono fun ξ hξ => by rw [hξ]; rfl

theorem longitudinal_smul {c : ℝ} (hc : c ≠ 0) (ξ : Space) (v : Coef) :
    longitudinal (c • ξ) v = longitudinal ξ v := by
  simp only [longitudinal, freqVec, smul_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, smul_smul, RCLike.conj_ofReal]
  congr 1
  push_cast
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  field_simp
  exact mul_div_mul_left _ _ hc'

/-- If `FieldOpRealized` holds, then for `μ > 0`, `dilL2 μ` maps `Sig` into `Sig`. -/
theorem dilL2_mem (h1 : FieldOpRealized) {μ : ℝ} (hμ : 0 < μ) {f : L2C} (hf : f ∈ Sig) :
    dilL2 μ f ∈ Sig := by
  have hc : (Real.sqrt μ)⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 hμ)).ne'
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Space) hc
  have hn : QuasiMeasurePreserving (fun ξ : Space => -ξ) volume volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hD := dilL2_ae h1 hμ f
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hf ⊢
  obtain ⟨hf1, hf2⟩ := hf
  constructor
  · by_cases hR : ∃ T, IsRealizedBy T (fun ξ => -ξ) (fun _ => conjVec)
    · have hRr := fieldOp_isRealizedBy_of_exists hR
      have e1 : (fun η => conjVec ((f : Space → Coef) (-η))) =ᵐ[volume] (f : Space → Coef) := by
        have h := hRr f
        change (reflConj f : Space → Coef) =ᵐ[volume] _ at h
        rw [hf1] at h
        exact h.symm
      apply Lp.ext
      have hD' := hRr (dilL2 μ f)
      change (reflConj (dilL2 μ f) : Space → Coef) =ᵐ[volume] _ at hD'
      filter_upwards [hD', hn.ae_eq_comp hD, hq.ae_eq_comp e1, hD] with ξ a b c d
      simp only [Function.comp_apply] at b c
      rw [a, b, d, ← c, map_smul, smul_neg]
    · have h0 : reflConj = 0 := fieldOp_eq_zero_of_not hR
      rw [h0, zero_apply] at hf1
      rw [← hf1, map_zero, h0, zero_apply]
  · by_cases hL : ∃ T, IsRealizedBy T id longitudinal
    · have hLr := fieldOp_isRealizedBy_of_exists hL
      have e2 : (fun η => longitudinal η ((f : Space → Coef) η)) =ᵐ[volume] (0 : Space → Coef) := by
        have h := hLr f
        rw [hf2] at h
        exact h.symm.trans (Lp.coeFn_zero _ _ _)
      apply Lp.ext
      filter_upwards [hLr (dilL2 μ f), hq.ae_eq_comp e2, hD, Lp.coeFn_zero Coef 2 (volume : Measure Space)]
        with ξ a b d z
      simp only [Function.comp_apply, Pi.zero_apply] at b
      rw [a, z, id, d, map_smul, ← longitudinal_smul hc ξ, b, smul_zero, Pi.zero_apply]
    · rw [fieldOp_eq_zero_of_not hL, zero_apply]

/-- If `FieldOpRealized` holds, then for `μ > 0` and `x` in `X`, `dilX μ x`, seen in `L²`, is
`dilL2 μ x`. -/
theorem dilX_coe (h1 : FieldOpRealized) {μ : ℝ} (hμ : 0 < μ) (x : X) :
    (dilX μ x : L2C) = dilL2 μ x := by
  have hmem : ∀ y ∈ Sig, dilL2 μ y ∈ Sig := fun y hy => dilL2_mem h1 hμ hy
  simp only [dilX, ite_eq_left hμ, restrictX, dite_eq_left hmem]
  rfl

/-- If `FieldOpRealized` holds, then `‖dilL2 μ f‖ = μ^(1/4) ‖f‖` for `μ > 0` and `f` in
`L²(ℝ³; ℂ³)`. -/
theorem norm_dilL2 (h1 : FieldOpRealized) {μ : ℝ} (hμ : 0 < μ) (f : L2C) :
    ‖dilL2 μ f‖ = μ ^ (1 / 4 : ℝ) * ‖f‖ := by
  have hcpos : 0 < (Real.sqrt μ)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hμ)
  have hD := dilL2_ae h1 hμ f
  have key' : ‖dilL2 μ f‖ ^ 2 = Real.sqrt μ * ‖f‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (dilL2 μ f), ← inner_self_eq_norm_sq (𝕜 := ℂ) f,
      L2.inner_def, L2.inner_def, integral_congr_ae (hD.mono fun ξ hξ => congrArg (fun v => inner ℂ v v) hξ)]
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sqrt μ)⁻¹, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, ← mul_assoc]
    rw [integral_const_mul]
    have hsub := Measure.integral_comp_smul (volume : Measure Space)
      (fun a => inner ℂ ((f : Space → Coef) a) ((f : Space → Coef) a)) (Real.sqrt μ)⁻¹
    rw [hsub, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (inv_pos.2 (pow_pos hcpos 3))]
    generalize (∫ a, inner ℂ ((f : Space → Coef) a) ((f : Space → Coef) a)) = z
    have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
    have e : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * ((Real.sqrt μ)⁻¹ ^ 3)⁻¹ = Real.sqrt μ := by
      field_simp
    simp only [RCLike.re_to_complex, Complex.real_smul, ← mul_assoc, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [e]
  rw [← Real.sqrt_sq (norm_nonneg (dilL2 μ f)), key', Real.sqrt_mul (Real.sqrt_nonneg μ),
    Real.sqrt_sq (norm_nonneg f)]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le]
  norm_num

/-- `heatFactor (μ t) (ξ/√μ) = heatFactor t ξ` for `μ > 0` and `t ≥ 0`. -/
theorem heatFactor_dil {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) (ξ : Space) :
    heatFactor (μ * t) ((Real.sqrt μ)⁻¹ • ξ) = heatFactor t ξ := by
  unfold heatFactor
  rw [max_eq_left (mul_nonneg hμ.le ht), max_eq_left ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hμ)), mul_pow, inv_pow, Real.sq_sqrt hμ.le]
  congr 1
  field_simp

end Internal.Dilation

open Internal.Dilation in
/-- If `FieldOpRealized` and `HeatSemigroup` hold, then `DilationAlgebra` holds, with its five
clauses for `μ, ν > 0`. They are `‖dilX μ x‖ = μ^(1/4) ‖x‖`, `dilX 1 = id`,
`dilX (μ ν) = dilX μ ∘ dilX ν`, `dilX μ ∘ heatX (μ t) = heatX t ∘ dilX μ` for `t ≥ 0`, and
`dilX μ x`, seen in `L²`, is `dilL2 μ x`. -/
theorem dilationAlgebra (h1 : FieldOpRealized) (h2 : HeatSemigroup) : DilationAlgebra := by
  refine ⟨?_, ?_, ?_, ?_, fun μ hμ x => dilX_coe h1 hμ x⟩
  · intro μ hμ x
    rw [← Submodule.norm_coe, dilX_coe h1 hμ, norm_dilL2 h1 hμ, Submodule.norm_coe]
  · ext x : 1
    apply Subtype.ext
    rw [dilX_coe h1 one_pos, ContinuousLinearMap.id_apply]
    apply Lp.ext
    filter_upwards [dilL2_ae h1 one_pos ((x : X) : L2C)] with ξ a
    rw [a]
    simp
  · intro μ ν hμ hν
    ext x : 1
    apply Subtype.ext
    have hc : (Real.sqrt μ)⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 hμ)).ne'
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Space) hc
    rw [ContinuousLinearMap.comp_apply, dilX_coe h1 (mul_pos hμ hν), dilX_coe h1 hμ, dilX_coe h1 hν]
    apply Lp.ext
    filter_upwards [dilL2_ae h1 (mul_pos hμ hν) ((x : X) : L2C), dilL2_ae h1 hμ (dilL2 ν x),
      hq.ae_eq_comp (dilL2_ae h1 hν ((x : X) : L2C))] with ξ a b d
    simp only [Function.comp_apply] at d
    rw [a, b, d, Real.sqrt_mul hμ.le, mul_inv]
    simp only [smul_smul]
    rw [mul_comm (Real.sqrt ν)⁻¹ (Real.sqrt μ)⁻¹]
  · intro μ t hμ ht
    ext x : 1
    apply Subtype.ext
    have hc : (Real.sqrt μ)⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 hμ)).ne'
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Space) hc
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, dilX_coe h1 hμ,
      h2.2.2.2.2.2 (μ * t) x, h2.2.2.2.2.2 t, dilX_coe h1 hμ]
    apply Lp.ext
    filter_upwards [dilL2_ae h1 hμ (heatL2 (μ * t) ((x : X) : L2C)),
      hq.ae_eq_comp (heatL2_ae h1 (μ * t) ((x : X) : L2C)),
      heatL2_ae h1 t (dilL2 μ ((x : X) : L2C)), dilL2_ae h1 hμ ((x : X) : L2C)] with ξ a b d e
    simp only [Function.comp_apply] at b
    rw [a, b, d, e, heatFactor_dil hμ ht, smul_comm]

end Breakdown.Freq
