/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeldParts
public import NavierStokes.Unforced.FracCert.StFree
public import NavierStokes.Unforced.FreqTr.VelocityInjective
public import NavierStokes.Unforced.FracCert.DefsLemmas
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
public import PDE.Analysis.Complex.Definitions

/-!
# Bounds for the split form of the steady certificate on the Fourier side

## Motivation

The certificate splits the dissipation `(-Δ)^α v` into `-c Δv`, with the constant
`c = splitVisc`, and a remainder `P + c trace H`, the split field. The a priori bound needs
three bounds for the pairing of the split field with `-Δv`. This module derives them from two
conditions of the certificate on numbers. It serves the step "a certificate gives a weak
rotating profile" of the analogue with fractional dissipation (question `unforced`); two
modules of the folder `FracCell` use its lemmas.

## The idea

Let `ŝ` be the symbol of `-trace H`. The symbol of the weak fractional power `P` is
`(2π|ξ|)^{2α-2} ŝ`, so the pairing of the split field with `-trace H` is
`∫ ((2π|ξ|)^{2α-2} - c) |ŝ|²`, while `∫ |trace H|² = ∫ |ŝ|²` and
`∫ ∑ᵢ |G eᵢ|² = ∫ |ŝ|²/(2π|ξ|)²`. The condition `lowLoss_bound` of a certificate, for the
number `κ₀ = 2π|ξ|`, is a bound of `max (c - κ₀^{2(α-1)}) 0` by `lowLoss (1 + weightMin/κ₀²)`,
and `formScale_bound` is a matching lower bound. Used at each frequency and integrated, they
give the three inequalities.

## Main results

* **all** `Breakdown.SteadyCert.splitFormBounds`: assume `SecondSymbolEnergyStatement` and
  `WeakPowerSymbolStatement`. Then for `1 < α < 5/4`, data `d` with `IsFracCert α d`, a field
  of second order `(v, G, H)` and a weak fractional power `P` of `v`, with
  `E = ∫ |trace H|² + weightMin ∫ ∑ᵢ |G eᵢ|²` and `B` the pairing of `d.splitField P H` with
  `-trace H`: `-lowLoss · E ≤ B`, `0 ≤ B + reducedCoercivity · E`, and
  `(∫ |trace H|²)^{1/2} ≤ formScale · d.splitEnergy P G H` (`SplitFormBoundsStatement`).
* **all** `Breakdown.SteadyCert.splitFormBounds_of`: the same statement with the data as
  explicit arguments.
* **general lemma** `Breakdown.SteadyCert.Internal.SplitFormBounds.pair_symbol`: for `F`, `E` in
  `L²`, `∫ ⟨F, E⟩ = ∫ ⟨F̂, Ê⟩` (the formula of Parseval for `fieldSymbol`).
* **general lemma** `Breakdown.SteadyCert.Internal.SplitFormBounds.comb_le`: an inequality
  `c₁ f + c₂ g + c₃ h ≤ 0` almost everywhere between integrable functions gives the same
  inequality between their integrals.

There are 5 further lemmas.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.StHeldParts`; the two hypotheses
are proved in `NavierStokes.Unforced.FracCert.SecondSymbol` and
`NavierStokes.Unforced.FracCert.PowerSymbol`. `NavierStokes.Unforced.FracCert.Main` passes the
theorem to `Breakdown.SteadyCert.aprioriBound`.
`NavierStokes.Unforced.FracCell.ReductionAdjointPowerPairing` and
`NavierStokes.Unforced.FracCell.SplitRows` use `pair_symbol`, `memLp_trace` and
`integrable_pair`.

The module uses the shared lemmas `Breakdown.SteadyCert.memLp_negSecondTrace` of
`NavierStokes.Unforced.FracCert.DefsLemmas`, and `MeasureTheory.integrable_inner_of_memLp_two` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

The two hypotheses are propositions that other modules prove. The numbers `lowLoss`,
`formScale`, `splitVisc` and `reducedCoercivity` and the two conditions on them belong to the
data `d` with `IsFracCert α d`, which is a hypothesis.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace Internal.SplitFormBounds

theorem pair_symbol {F E : Space → Space} (hF : MemLp F 2 volume) (hE : MemLp E 2 volume) :
    l2Pair F E = ∫ ξ, inner ℝ ((fieldSymbol F : Space → Coef) ξ)
      ((fieldSymbol E : Space → Coef) ξ) := by
  rw [← L2.inner_def]
  unfold fieldSymbol
  rw [Freq.Internal.VelocityInjective.freqTrR_inner, Freq.Internal.VelocityInjective.complexify_inner,
    L2.inner_def]
  unfold l2Pair
  apply integral_congr_ae
  filter_upwards [Freq.toLpOrZero_coe hF, Freq.toLpOrZero_coe hE] with y h1 h2
  rw [h1, h2]

theorem comb_le {f g h : Space → ℝ} (If : Integrable f) (Ig : Integrable g) (Ih : Integrable h)
    (c₁ c₂ c₃ : ℝ) (hpt : ∀ᵐ ξ ∂volume, c₁ * f ξ + c₂ * g ξ + c₃ * h ξ ≤ 0) :
    c₁ * (∫ ξ, f ξ) + c₂ * (∫ ξ, g ξ) + c₃ * (∫ ξ, h ξ) ≤ 0 := by
  have I12 : Integrable (fun ξ => c₁ * f ξ + c₂ * g ξ) := (If.const_mul c₁).add (Ig.const_mul c₂)
  have I123 : Integrable (fun ξ => c₁ * f ξ + c₂ * g ξ + c₃ * h ξ) := I12.add (Ih.const_mul c₃)
  have hi := integral_mono_ae (g := fun _ => (0 : ℝ)) I123 (integrable_zero Space ℝ volume) hpt
  rw [integral_add I12 (Ih.const_mul c₃), integral_add (If.const_mul c₁) (Ig.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_zero] at hi
  exact hi

theorem freqPow_eq {ξ : Space} (α : ℝ) : freqPow (2 * α - 2) ξ = (2 * π * ‖ξ‖) ^ (2 * (α - 1)) := by
  unfold freqPow
  congr 1
  ring

theorem freqPow_two_eq (ξ : Space) : freqPow 2 ξ = (2 * π * ‖ξ‖) ^ 2 := by
  unfold freqPow
  exact Real.rpow_two _

end Internal.SplitFormBounds

open Internal.SplitFormBounds in
theorem splitFormBounds_of (h1 : SecondSymbolEnergyStatement) (h2 : WeakPowerSymbolStatement)
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 5 / 4) {k N : ℕ} (d : FracCertData k N) (hd : IsFracCert α d)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (P : Space → Space) (hs : IsSecondOrderField d.order v G H) (hP : IsWeakFractionalPower α v P) :
    -d.lowLoss * ((∫ y, ‖secondTrace (H y)‖ ^ 2) + d.weightMin * ∫ y, entrySq (G y)) ≤
        l2Pair (d.splitField P H) (negSecondTrace H) ∧
      0 ≤ l2Pair (d.splitField P H) (negSecondTrace H) +
        d.reducedCoercivity * ((∫ y, ‖secondTrace (H y)‖ ^ 2) + d.weightMin * ∫ y, entrySq (G y)) ∧
      Real.sqrt (∫ y, ‖secondTrace (H y)‖ ^ 2) ≤ d.formScale * d.splitEnergy P G H := by
  obtain ⟨Iy, eG, -, eX⟩ := h1 d.order v G H hs
  have hsym := h2 α hα1 (by linarith) d.order v G H P hs hP
  have hw := memLp_negSecondTrace hs
  have In : Integrable (fun ξ => ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2) :=
    (Lp.memLp (secondSymbol H)).integrable_norm_pow two_ne_zero
  have hpt : ∀ᵐ ξ ∂volume, inner ℝ ((fieldSymbol P : Space → Coef) ξ)
      ((secondSymbol H : Space → Coef) ξ) =
      freqPow (2 * α - 2) ξ * ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 := by
    filter_upwards [hsym] with ξ hξ
    rw [hξ, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have IZ : Integrable (fun ξ => freqPow (2 * α - 2) ξ * ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2) :=
    (L2.integrable_inner (𝕜 := ℝ) (fieldSymbol P) (secondSymbol H)).congr hpt
  have eZ : l2Pair P (negSecondTrace H) =
      ∫ ξ, freqPow (2 * α - 2) ξ * ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 := by
    rw [pair_symbol hP.1 hw]
    exact integral_congr_ae hpt
  have It : Integrable (fun y => ‖secondTrace (H y)‖ ^ 2) := by
    simpa [negSecondTrace, norm_neg] using hw.integrable_norm_pow two_ne_zero
  have eB : l2Pair (d.splitField P H) (negSecondTrace H) =
      l2Pair P (negSecondTrace H) - d.splitVisc * ∫ y, ‖secondTrace (H y)‖ ^ 2 := by
    have Ip := MeasureTheory.integrable_inner_of_memLp_two hP.1 hw
    unfold l2Pair
    rw [← integral_const_mul, ← integral_sub Ip (It.const_mul _)]
    congr 1
    ext y
    simp only [FracCertData.splitField, negSecondTrace, inner_add_left, inner_neg_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hA := comb_le In Iy IZ (d.splitVisc - d.lowLoss) (-(d.lowLoss * d.weightMin)) (-1) (by
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have hκ : 0 < 2 * π * ‖ξ‖ := by have := norm_pos_iff.2 hξ; positivity
    have hb := (le_max_left _ _).trans (hd.lowLoss_bound _ hκ)
    rw [freqPow_eq, freqPow_two_eq]
    set n := ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2
    set A := (2 * π * ‖ξ‖) ^ (2 * (α - 1))
    set t := d.weightMin / (2 * π * ‖ξ‖) ^ 2
    have hn : 0 ≤ n := sq_nonneg _
    have e : d.lowLoss * d.weightMin * (n / (2 * π * ‖ξ‖) ^ 2) = d.lowLoss * t * n := by
      simp only [t]; ring
    have hm := mul_le_mul_of_nonneg_right hb hn
    nlinarith)
  have hC := comb_le In Iy IZ (1 + d.formScale ^ 2 * d.splitVisc - d.formScale ^ 2 * d.reducedCoercivity)
    (-(d.formScale ^ 2 * d.reducedCoercivity * d.weightMin)) (-(d.formScale ^ 2)) (by
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have hκ : 0 < 2 * π * ‖ξ‖ := by have := norm_pos_iff.2 hξ; positivity
    have hb := hd.formScale_bound _ hκ
    rw [freqPow_eq, freqPow_two_eq]
    set n := ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2
    set A := (2 * π * ‖ξ‖) ^ (2 * (α - 1))
    set t := d.weightMin / (2 * π * ‖ξ‖) ^ 2
    have hn : 0 ≤ n := sq_nonneg _
    have e : d.formScale ^ 2 * d.reducedCoercivity * d.weightMin * (n / (2 * π * ‖ξ‖) ^ 2) =
        d.formScale ^ 2 * d.reducedCoercivity * t * n := by
      simp only [t]; ring
    have hm := mul_le_mul_of_nonneg_right hb hn
    nlinarith)
  beta_reduce at hA hC
  have hX0 : 0 ≤ ∫ ξ, ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 :=
    integral_nonneg fun ξ => sq_nonneg _
  have hY0 : 0 ≤ ∫ ξ, ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 / freqPow 2 ξ :=
    integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (by unfold freqPow; positivity)
  have hgap := hd.reducedGap_pos
  unfold FracCertData.reducedGap at hgap
  have hw0 := hd.weightMin_pos
  have hf0 := hd.formScale_nonneg
  simp only [FracCertData.splitEnergy]
  rw [eB, eZ, eX, eG]
  generalize ∫ ξ, ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 = X at hA hC hX0 ⊢
  generalize ∫ ξ, ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 / freqPow 2 ξ = Y at hA hC hY0 ⊢
  generalize ∫ ξ, freqPow (2 * α - 2) ξ * ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2 = Z at hA hC ⊢
  refine ⟨by nlinarith, by nlinarith [mul_nonneg hgap.le (add_nonneg hX0 (mul_nonneg hw0.le hY0))], ?_⟩
  calc Real.sqrt X ≤ Real.sqrt (d.formScale ^ 2 *
        (Z - d.splitVisc * X + d.reducedCoercivity * (X + d.weightMin * Y))) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = d.formScale * Real.sqrt (Z - d.splitVisc * X + d.reducedCoercivity * (X + d.weightMin * Y)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf0]

theorem splitFormBounds (h1 : SecondSymbolEnergyStatement) (h2 : WeakPowerSymbolStatement) :
    SplitFormBoundsStatement := fun α hα1 hα2 _ _ d hd v G H P hs hP =>
  splitFormBounds_of h1 h2 α hα1 hα2 d hd v G H P hs hP

end SteadyCert

end Breakdown
