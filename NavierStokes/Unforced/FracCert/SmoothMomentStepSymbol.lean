/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StatementsSmooth
public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxMildPart1
public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxEstPart3
public import NavierStokes.Unforced.Frac.RegPowerBilinPhys
public import NavierStokes.Unforced.Frac.RegPowerHeatSolenoidal
public import NavierStokes.Unforced.Frac.RExports
public import NavierStokes.Unforced.FreqTr.H1Consistency
public import NavierStokes.Unforced.Cert.ProjectionSpec
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart1
public import NavierStokes.Unforced.Uniqueness.RegEmbed
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions

/-!
# A pointwise bound for the symbol of the bilinear term of the fractional equation

## Motivation

The bilinear term `fracBilinX α τ` is defined by duality, so its Fourier symbol is not given
by a formula. The gain of moments needs a bound of this symbol at almost every frequency by
the convolution of the symbol of the argument with itself. This module proves it. It serves
the step "a weak rotating profile is a profile" of the analogue with fractional dissipation
(question `unforced`).

## The idea

For a symbol `f` with finite Sobolev norms of all orders and finite `L¹` norms of `f` and
`|ξ| f`, the field of `f` is smooth, its advection term is computed on the Fourier side as a
sum of convolutions, and the bilinear term is the heat multiplier applied to the projection
of that term. This gives the bound
`|B_τ(x, x)^(ξ)| ≤ 2π|ξ| exp(-τ (2π|ξ|)^{2α}) · 2π|ξ| · ∑ᵢⱼ |fⱼ * fᵢ|(ξ)`. For a general `x`
whose symbol is in `L¹`, cut the symbol to the annulus `1/(n+1) ≤ |ξ| ≤ n+1`. The cut symbols
give elements that converge to `x` in `X`, the bilinear term is continuous, and the
convolutions converge almost everywhere, so the bound passes to the limit.

## Main results

* **all** `Breakdown.FracCert.smoothBilinSymbolBound`: for `α > 1`, `τ > 0` and `x` in `X`
  with `freqL1Norm (symbolX x) < ∞`, for almost every `ξ` the norm of the symbol of
  `fracBilinX α τ x x` at `ξ` is at most
  `fracPhiFactor α τ ξ · 2π|ξ| · convEnormSum (symbolX x) ξ`.
* **all** `Breakdown.FracCert.smoothBilinNiceBound`: the same bound for the embedded field of
  a measurable divergence-free symbol `f` with all Sobolev norms finite and with `f` and
  `|ξ| f` in `L¹`.
* **definition** `Breakdown.FracCert.SmoothMomentStepSymbol.Internal.cutSym`, `Breakdown.annulus`
  (in `NavierStokes.Unforced.Space.Coord`): the symbol cut to the annulus `1/(n+1) ≤ |ξ| ≤ n+1`, set
  to zero where it is not orthogonal to `ξ` or lacks the symmetry of a real field.
* **general lemma** `Breakdown.FracCert.SmoothMomentStepSymbol.Internal.approx_tendsto`: the
  embedded fields of the cut symbols of `x` converge to `x` in `X`.
* **general lemma** `Breakdown.FracCert.SmoothMomentStepSymbol.Internal.conv_tendsto_ae`: for a
  measurable symbol in `L¹`, the convolution sums of the cut symbols converge almost
  everywhere to that of the symbol.
* **general lemma** `Breakdown.FracCert.SmoothMomentStepSymbol.Internal.isBase_ae`,
  `Breakdown.FracCert.aesm_symbolX` (in `NavierStokes.Unforced.FracCert.StatementsSmooth`): the
  symbol of an element of `X` is orthogonal to `ξ` and has the symmetry of a real field almost
  everywhere, and is measurable.

There are 21 further lemmas and definitions, and 2 private ones.

## Relations

`symbolX` is defined in `NavierStokes.Unforced.FracCert.StatementsSmooth`; `convEnormSum` comes
from `NavierStokes.Unforced.Uniqueness.RegAprioriAuxMildPart1`. The formula for the bilinear
term of a smooth field uses `NavierStokes.Unforced.Frac.RegPowerBilinPhys` and the regularity
toolkit of `NavierStokes.Unforced.Uniqueness.RegToolkit`.
`NavierStokes.Unforced.FracCert.SmoothMomentStepAux` uses `smoothBilinSymbolBound`.

## What stays open

Nothing: the bound is proved for all `x` in `X` whose symbol is in `L¹`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

theorem smoothBilinNiceBound (α : ℝ) (hα : 1 < α) (τ : ℝ) (hτ : 0 < τ) (f : Space → Coef)
    (hm : AEStronglyMeasurable f volume) (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤)
    (h1 : freqL1Norm f < ⊤) (h2 : gradFreqL1Norm f < ⊤) :
    ∀ᵐ ξ ∂volume, ‖((fracBilinX α τ (embedX (physField f)) (embedX (physField f)) : X) : L2C) ξ‖ₑ ≤
      ENNReal.ofReal (fracPhiFactor α τ ξ * (2 * π * ‖ξ‖)) * convEnormSum f ξ := by
  have hK := powerBilinPhys_of α hα (fracBilinH1_holds α hα) (powerSolenoidal α hα) f hm hs hf τ hτ
  filter_upwards [hK] with ξ hξ
  have hφ : 0 ≤ fracPhiFactor α τ ξ := by unfold fracPhiFactor; positivity
  rw [hξ, Complex.coe_smul, eNorm_smul, eNorm_eq_ofReal hφ, ENNReal.ofReal_mul hφ, mul_assoc]
  gcongr
  unfold nonlinSymbol
  rw [eNorm_neg]
  refine le_trans ?_ (Breakdown.SmoothFlow.enorm_advectionSymbol_le hs hm h1 h2 (hf 1) ξ)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (SmoothFlow.pm_norm_projC_le ξ _)

namespace SmoothMomentStepSymbol.Internal

def IsBase (h : Space → Coef) (ξ : Space) : Prop :=
  (∑ i, ((ξ i : ℝ) : ℂ) * h ξ i = 0) ∧ h (-ξ) = conjVec (h ξ)

open Classical in
def cutSym (h : Space → Coef) (n : ℕ) (ξ : Space) : Coef :=
  if IsBase h ξ ∧ ξ ∈ annulus n then h ξ else 0

theorem mem_ann_neg {n : ℕ} {ξ : Space} (h : ξ ∈ annulus n) : -ξ ∈ annulus n := by
  simpa [annulus, norm_neg] using h

theorem isBase_neg {h : Space → Coef} {ξ : Space} (hb : IsBase h ξ) : IsBase h (-ξ) := by
  obtain ⟨h1, h2⟩ := hb
  refine ⟨?_, by rw [neg_neg, h2, Freq.conjVec_conjVec]⟩
  rw [h2]
  have e : ∑ i, ((((-ξ) i : ℝ)) : ℂ) * (conjVec (h ξ)) i = -star (∑ i, ((ξ i : ℝ) : ℂ) * h ξ i) := by
    simp only [conjVec_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
      PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  rw [e, h1, star_zero, neg_zero]

theorem cutSym_sol (h : Space → Coef) (n : ℕ) : IsSolenoidalSymbol (cutSym h n) := by
  intro ξ
  by_cases hg : IsBase h ξ ∧ ξ ∈ annulus n
  · have hg' : IsBase h (-ξ) ∧ -ξ ∈ annulus n := ⟨isBase_neg hg.1, mem_ann_neg hg.2⟩
    unfold cutSym
    rw [ite_eq_left hg, ite_eq_left hg']
    exact ⟨hg.1.1, hg.1.2⟩
  · have hg' : ¬ (IsBase h (-ξ) ∧ -ξ ∈ annulus n) := fun h' =>
      hg ⟨by simpa using isBase_neg h'.1, by simpa using mem_ann_neg h'.2⟩
    unfold cutSym
    rw [ite_eq_right hg, ite_eq_right hg']
    simp

theorem cutSym_of {h : Space → Coef} {n : ℕ} {ξ : Space} (hb : IsBase h ξ) :
    cutSym h n ξ = (annulus n).indicator h ξ := by
  by_cases hm : ξ ∈ annulus n
  · simp [cutSym, hb, hm]
  · simp [cutSym, hm]

theorem norm_cutSym_le (h : Space → Coef) (n : ℕ) (ξ : Space) : ‖cutSym h n ξ‖ ≤ ‖h ξ‖ := by
  unfold cutSym
  split_ifs <;> simp

theorem norm_cutSym_apply_le (h : Space → Coef) (n : ℕ) (ξ : Space) (j : Fin 3) :
    ‖cutSym h n ξ j‖ ≤ ‖h ξ‖ :=
  (PiLp.norm_apply_le _ j).trans (norm_cutSym_le h n ξ)

theorem eventually_ann {ξ : Space} (hξ : ξ ≠ 0) : ∀ᶠ n : ℕ in atTop, ξ ∈ annulus n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖ξ‖ ‖ξ‖⁻¹)
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := le_max_left ‖ξ‖ ‖ξ‖⁻¹
  have h2 := le_max_right ‖ξ‖ ‖ξ‖⁻¹
  refine ⟨?_, by linarith⟩
  rw [inv_le_comm₀ (by positivity) hpos]
  linarith

theorem isBase_ae (x : X) : ∀ᵐ ξ ∂volume, IsBase (symbolX x) ξ := by
  have hR := Freq.reflConj_ae Breakdown.Freq.fieldOpRealized (x : L2C)
  rw [Cert.Internal.ProjectionSpec.reflConj_of_mem x.2] at hR
  have hR' := ae_comp_neg hR
  have hL := Cert.Internal.ProjectionSpec.fieldOp_longitudinal_ae (x : L2C)
  rw [Cert.Internal.ProjectionSpec.fieldOp_longitudinal_of_mem x.2] at hL
  filter_upwards [hR', hL, Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ e1 e2 e3
  simp only [neg_neg] at e1
  rw [e3] at e2
  refine ⟨?_, ?_⟩
  · unfold symbolX
    by_cases hξ : ξ = 0
    · subst hξ
      simp
    have hfv : freqVec ξ ≠ 0 := by
      rw [← norm_ne_zero_iff, Freq.norm_freqVec]
      exact norm_ne_zero_iff.2 hξ
    have hc : ((‖ξ‖ ^ 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hξ))
    rw [Freq.longitudinal_eq] at e2
    have hin : inner ℂ (freqVec ξ) ((x : L2C) ξ) = 0 := by
      rcases smul_eq_zero.1 e2.symm with h | h
      · exact absurd h hc
      rcases smul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hfv
    have hsum : inner ℂ (freqVec ξ) ((x : L2C) ξ) = ∑ i, ((ξ i : ℝ) : ℂ) * (x : L2C) ξ i := by
      simp [freqVec, complexifyVec, PiLp.inner_apply, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [PiLp.smul_apply, Complex.real_smul]
    have e4 : ∀ i, ((ξ i : ℝ) : ℂ) * (((2 * π * ‖ξ‖)⁻¹ : ℝ) * (x : L2C) ξ i) =
        (((2 * π * ‖ξ‖)⁻¹ : ℝ) : ℂ) * (((ξ i : ℝ) : ℂ) * (x : L2C) ξ i) := fun i => by ring
    simp_rw [e4]
    rw [← Finset.mul_sum, ← hsum, hin, mul_zero]
  · unfold symbolX
    rw [norm_neg, e1, map_smul]

theorem aesm_cutSym {h : Space → Coef} (hm : AEStronglyMeasurable h volume)
    (hb : ∀ᵐ ξ ∂volume, IsBase h ξ) (n : ℕ) : AEStronglyMeasurable (cutSym h n) volume :=
  (hm.indicator (measurableSet_annulus n)).congr (by
    filter_upwards [hb] with ξ hξ
    exact (cutSym_of hξ).symm)

theorem norm_symbolX_le (x : X) {n : ℕ} {ξ : Space} (hξ : ξ ∈ annulus n) :
    ‖symbolX x ξ‖ ≤ ((n : ℝ) + 1) * ‖(x : L2C) ξ‖ := by
  have hpos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ.1
  unfold symbolX
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  calc ((n : ℝ) + 1)⁻¹ ≤ ‖ξ‖ := hξ.1
    _ ≤ 2 * π * ‖ξ‖ := le_mul_of_one_le_left hpos.le (by linarith [pi_gt_three])

theorem lintegral_sq_ne_top (x : L2C) : ∫⁻ ξ, ‖(x : Space → Coef) ξ‖ₑ ^ 2 ≠ ⊤ := by
  have hE : eLpNorm (x : Space → Coef) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top x
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable x)] at hE
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hE
  intro h
  rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hE
  exact hE rfl

theorem hsNormSq_cutSym_lt_top (x : X) (n m : ℕ) : hsNormSq m (cutSym (symbolX x) n) < ⊤ := by
  set K : ℝ := (1 + ((n : ℝ) + 1) ^ 2) ^ m * ((n : ℝ) + 1) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ ξ, ENNReal.ofReal (hsWeight m ξ) * ‖cutSym (symbolX x) n ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ‖(x : L2C) ξ‖ₑ ^ 2 := by
    intro ξ
    have hw : 0 ≤ hsWeight m ξ := by unfold hsWeight; positivity
    rw [ofReal_mul_enorm_sq_coef hw, ofReal_mul_enorm_sq_coef hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold cutSym
    split_ifs with hg
    · have h1 : hsWeight m ξ ≤ (1 + ((n : ℝ) + 1) ^ 2) ^ m := by
        unfold hsWeight
        gcongr
        exact hg.2.2
      have h2 : ‖symbolX x ξ‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * ‖(x : L2C) ξ‖ ^ 2 := by
        rw [← mul_pow]
        gcongr
        exact norm_symbolX_le x hg.2
      calc hsWeight m ξ * ‖symbolX x ξ‖ ^ 2 ≤
            (1 + ((n : ℝ) + 1) ^ 2) ^ m * (((n : ℝ) + 1) ^ 2 * ‖(x : L2C) ξ‖ ^ 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = K * ‖(x : L2C) ξ‖ ^ 2 := by rw [hK]; ring
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  calc hsNormSq m (cutSym (symbolX x) n) ≤ ∫⁻ ξ, ENNReal.ofReal K * ‖(x : L2C) ξ‖ₑ ^ 2 :=
        lintegral_mono hpt
    _ = ENNReal.ofReal K * ∫⁻ ξ, ‖(x : L2C) ξ‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_sq_ne_top _).lt_top

theorem symbolL1_cutSym_lt_top {h : Space → Coef} (hw : freqL1Norm h < ⊤) (n : ℕ) :
    freqL1Norm (cutSym h n) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ξ => ?_) hw
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_cutSym_le h n ξ)

theorem gradSymbolL1_cutSym_lt_top {h : Space → Coef} (hw : freqL1Norm h < ⊤) (n : ℕ) :
    gradFreqL1Norm (cutSym h n) < ⊤ := by
  have hpt : ∀ ξ, ENNReal.ofReal ‖ξ‖ * ‖cutSym h n ξ‖ₑ ≤ ENNReal.ofReal ((n : ℝ) + 1) * ‖h ξ‖ₑ := by
    intro ξ
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold cutSym
    split_ifs with hg
    · exact mul_le_mul_of_nonneg_right hg.2.2 (norm_nonneg _)
    · simp only [norm_zero, mul_zero]
      positivity
  calc gradFreqL1Norm (cutSym h n) ≤ ∫⁻ ξ, ENNReal.ofReal ((n : ℝ) + 1) * ‖h ξ‖ₑ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((n : ℝ) + 1) * freqL1Norm h :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw

theorem tendsto_lintegral_cut (x : L2C) :
    Tendsto (fun n : ℕ => ∫⁻ ξ, (annulus n)ᶜ.indicator (fun ξ => ‖(x : Space → Coef) ξ‖ₑ ^ 2) ξ)
      atTop (𝓝 0) := by
  have hmeas : Measurable fun ξ => ‖(x : Space → Coef) ξ‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable x).measurable.eNorm.pow_const 2
  have := tendsto_lintegral_of_dominated_convergence (fun ξ => ‖(x : Space → Coef) ξ‖ₑ ^ 2)
    (fun n => hmeas.indicator (measurableSet_annulus n).compl)
    (fun n => ae_of_all _ fun ξ => Set.indicator_le_self _ _ ξ) (lintegral_sq_ne_top x)
    (f := fun _ => 0) (by
      filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume 0] with ξ hξ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ann hξ] with n hn
      simp [hn])
  simpa using this

theorem smul_symbolX (x : X) {ξ : Space} (hξ : ξ ≠ 0) :
    (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • symbolX x ξ = (x : L2C) ξ := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  unfold symbolX
  rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem approx_tendsto (x : X) :
    Tendsto (fun n : ℕ => embedX (physField (cutSym (symbolX x) n))) atTop (𝓝 x) := by
  have hb := isBase_ae x
  have hmn := aesm_cutSym (aesm_symbolX x) hb
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have e : ∀ n : ℕ, eLpNorm (⇑(embedX (physField (cutSym (symbolX x) n)) : L2C) - ⇑(x : L2C)) 2 volume =
      (∫⁻ ξ, (annulus n)ᶜ.indicator (fun ξ => ‖(x : L2C) ξ‖ₑ ^ 2) ξ) ^ (1 / 2 : ℝ) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [coe_embedX_physField Breakdown.Freq.fieldOpRealized (hmn n) (cutSym_sol _ n)
      (hsNormSq_cutSym_lt_top x n), hb, MeasureTheory.Measure.ae_ne MeasureTheory.volume 0] with ξ e1 hξb hξ0
    rw [Pi.sub_apply, e1, cutSym_of hξb]
    by_cases hm : ξ ∈ annulus n
    · rw [Set.indicator_of_mem hm, smul_symbolX x hξ0, sub_self]
      simp [hm]
    · rw [Set.indicator_of_notMem hm]
      simp [hm]
  simp_rw [e]
  have h := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp
    (tendsto_lintegral_cut (x : L2C))
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

theorem conv_tendsto_ae {h : Space → Coef} (hm : AEStronglyMeasurable h volume)
    (hb : ∀ᵐ ξ ∂volume, IsBase h ξ) (hw : freqL1Norm h < ⊤) :
    ∀ᵐ ξ ∂volume, Tendsto (fun n => convEnormSum (cutSym h n) ξ) atTop (𝓝 (convEnormSum h ξ)) := by
  have ha := hm.eNorm
  have hfin : ∀ᵐ ξ ∂(volume : Measure Space), ∫⁻ η, ‖h η‖ₑ * ‖h (ξ - η)‖ₑ < ⊤ := by
    refine ae_lt_top' (PressureSingle.Internal.aemeasurable_conv ha ha).aemeasurable ?_
    rw [lintegral_conv _ _ ha ha]
    exact ENNReal.mul_ne_top hw.ne hw.ne
  have hmn := aesm_cutSym hm hb
  filter_upwards [hfin] with ξ hξ
  have hq := quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure Space) ξ
  have hmp := Measure.measurePreserving_sub_left (volume : Measure Space) ξ
  have key : ∀ i j, Tendsto (fun n => convC (fun η => cutSym h n η j) (fun η => cutSym h n η i) ξ)
      atTop (𝓝 (convC (fun η => h η j) (fun η => h η i) ξ)) := by
    intro i j
    unfold convC
    refine tendsto_integral_of_dominated_convergence (fun η => ‖h η‖ * ‖h (ξ - η)‖)
      (fun n => ?_) ?_ (fun n => ae_of_all _ fun η => ?_) ?_
    · exact ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable (hmn n)).mul
        ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable ((hmn n).comp_measurePreserving hmp))
    · refine ⟨hm.norm.mul (hm.comp_measurePreserving hmp).norm, ?_⟩
      show ∫⁻ η, ‖‖h η‖ * ‖h (ξ - η)‖‖ₑ < ⊤
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun η => ?_)) hξ
      rw [eNorm_mul, eNorm_norm, eNorm_norm]
    · rw [norm_mul]
      exact mul_le_mul (norm_cutSym_apply_le h n η j) (norm_cutSym_apply_le h n (ξ - η) i)
        (norm_nonneg _) (norm_nonneg _)
    · filter_upwards [hb, hq.ae hb, MeasureTheory.Measure.ae_ne MeasureTheory.volume 0, MeasureTheory.Measure.ae_ne MeasureTheory.volume ξ] with η h1 h2 h3 h4
      have h4' : ξ - η ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ann h3, eventually_ann h4'] with n n1 n2
      rw [cutSym_of h1, cutSym_of h2, Set.indicator_of_mem n1, Set.indicator_of_mem n2]
  unfold convEnormSum
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (continuous_eNorm.tendsto _).comp (key i j)

theorem bilin_tendsto (B : X →L[ℝ] X →L[ℝ] X) {y : ℕ → X} {x : X} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => ((B (y n) (y n) : X) : L2C)) atTop (𝓝 ((B x x : X) : L2C)) :=
  (continuous_subtype_val.tendsto _).comp ((B.continuous₂.tendsto (x, x)).comp (hy.prodMk_nhds hy))

end SmoothMomentStepSymbol.Internal

open SmoothMomentStepSymbol.Internal in
theorem smoothBilinSymbolBound (α : ℝ) (hα : 1 < α) (τ : ℝ) (hτ : 0 < τ) (x : X)
    (hx : freqL1Norm (symbolX x) < ⊤) :
    ∀ᵐ ξ ∂volume, ‖((fracBilinX α τ x x : X) : L2C) ξ‖ₑ ≤
      ENNReal.ofReal (fracPhiFactor α τ ξ * (2 * π * ‖ξ‖)) * convEnormSum (symbolX x) ξ := by
  have hb := isBase_ae x
  have hm := aesm_symbolX x
  have hmn := aesm_cutSym hm hb
  have hy := approx_tendsto x
  have hK : Tendsto (fun n : ℕ => ((fracBilinX α τ (embedX (physField (cutSym (symbolX x) n)))
      (embedX (physField (cutSym (symbolX x) n))) : X) : L2C)) atTop
      (𝓝 ((fracBilinX α τ x x : X) : L2C)) :=
    bilin_tendsto (fracBilinX α τ) hy
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hK).exists_seq_tendsto_ae
  have hbd : ∀ n : ℕ, ∀ᵐ ξ ∂volume,
      ‖((fracBilinX α τ (embedX (physField (cutSym (symbolX x) n)))
        (embedX (physField (cutSym (symbolX x) n))) : X) : L2C) ξ‖ₑ ≤
      ENNReal.ofReal (fracPhiFactor α τ ξ * (2 * π * ‖ξ‖)) * convEnormSum (cutSym (symbolX x) n) ξ :=
    fun n => smoothBilinNiceBound α hα τ hτ _ (hmn n) (cutSym_sol _ n)
      (hsNormSq_cutSym_lt_top x n) (symbolL1_cutSym_lt_top hx n) (gradSymbolL1_cutSym_lt_top hx n)
  filter_upwards [hae, ae_all_iff.2 hbd, conv_tendsto_ae hm hb hx] with ξ h1 h2 h3
  exact le_of_tendsto_of_tendsto' ((continuous_eNorm.tendsto _).comp h1)
    (ENNReal.Tendsto.const_mul (h3.comp hns.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top))
    fun k => h2 (ns k)

end Breakdown.FracCert
