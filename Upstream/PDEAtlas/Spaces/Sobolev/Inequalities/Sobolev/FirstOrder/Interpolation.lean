/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Inequalities.Sobolev.FirstOrder.Weak
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.Interpolation

/-!
# The inequality of Gagliardo and Nirenberg for first derivatives, and a trilinear bound

## Motivation

The uniqueness theorem of Prodi and Serrin (the condition (1.3) of Hou, Wang and Yang,
arXiv:2509.25116v3: `u ∈ Lˢ_t L^q_x` with `3/q + 2/s ≤ 1`, `q > 3`) rests on one estimate: for a
field `u ∈ L^q(ℝ³)` and `w ∈ H¹(ℝ³)`,

`∫ |w| |∇w| |u| ≤ C ‖u‖_q ‖w‖₂^{1-3/q} ‖∇w‖₂^{1+3/q}`.

Which general inequalities give it?

## The idea

The Sobolev inequality bounds `‖f‖_{p*}` by the gradient, with `1/p* = 1/p - 1/n`. Interpolation
between `Lᵖ` and `L^{p*}` gives `‖f‖_r ≤ ‖f‖_p^θ (C ‖∇f‖_p)^{1-θ}` for `1/r = θ/p + (1-θ)/p*`.
On `ℝ³` with `p = 2`, `p* = 6` and `θ = 1 - 3/q` the exponent is `r = 2q/(q-2)`, and
`1/r + 1/2 + 1/q = 1`. Hölder's inequality for the three functions `w ∈ Lʳ`, `∇w ∈ L²`,
`u ∈ L^q` gives the trilinear bound.

## Main results

* `eLpNorm_le_rpow_mul_sum_eLpNorm_weakDeriv_rpow` (**all** dimensions `n > 0`, all
  `1 ≤ p` with `1/p* = 1/p - 1/n > 0`, all `0 < θ < 1`, all functions in `Lᵖ` with weak first
  derivatives in `Lᵖ`): the inequality of Gagliardo and Nirenberg,
  `‖f‖_r ≤ ‖f‖_p^θ (C Σᵢ ‖∂ᵢf‖_p)^{1-θ}`.
* `lintegral_enorm_mul_mul_le` (**all** measures, exponents with `1/r + 1/2 + 1/q = 1`):
  Hölder's inequality for three functions.
* `lintegral_enorm_mul_mul_le_of_weakDeriv` (`ℝ³`, **all** `q > 3`, all `a ∈ L²` with weak
  gradient in `L²`, all `b ∈ L²`, all `c ∈ L^q`): the trilinear bound of Prodi and Serrin,
  `∫ |a| |b| |c| ≤ ‖a‖₂^{1-3/q} (C Σᵢ ‖∂ᵢa‖₂)^{3/q} ‖b‖₂ ‖c‖_q`.

## Relations

Uses PDEAtlas's `eLpNorm_le_sum_eLpNorm_weakDeriv` (the Sobolev inequality for weak
derivatives, with Mathlib's constant) and the staged `MeasureTheory.eLpNorm_le_rpow_mul_rpow`.
PDEAtlas's `l4_ladyzhenskaya` is the case `r = 4` on `ℝ³` with an explicit constant.

## What stays open

The bound is stated for functions; its form for the convection form of `H¹(ℝ³)³` is
`NavierStokes.Stationary.exists_abs_convectionTrilinear_le_norm_Lp`, and the uniqueness
theorem of Prodi and Serrin that uses it is `NavierStokes.WeakStrong.ae_eq_of_isWeakSolution`.
The endpoint `q = 3` is not covered.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SobolevSpace.Inequalities

/-- **The inequality of Gagliardo and Nirenberg for first derivatives.** Let `1 ≤ p`,
`1/p* = 1/p - 1/n > 0`, `0 < θ < 1` and `1/r = θ/p + (1-θ)/p*`. For `f ∈ Lᵖ(ℝⁿ)` with weak first
derivatives `gᵢ ∈ Lᵖ`,

`‖f‖_r ≤ ‖f‖_p^θ (C Σᵢ ‖gᵢ‖_p)^{1-θ}`,

with the constant `C` of the Sobolev inequality. -/
theorem eLpNorm_le_rpow_mul_sum_eLpNorm_weakDeriv_rpow {n : ℕ} {p q : NNReal} (hp : 1 ≤ p)
    (hn : 0 < n) (hq0 : 0 < q) (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (n : ℝ)⁻¹) {r θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hr : r⁻¹ = θ / p + (1 - θ) / q) {f : ℝ^n → ℝ} {g : Fin n → ℝ^n → ℝ}
    (hf : MemLp f p volume) (hg : ∀ i, MemLp (g i) p volume)
    (hw : ∀ i, HasWeakDerivativeOn univ [i] f (g i)) :
    eLpNorm f (ENNReal.ofReal r) volume ≤ eLpNorm f p volume ^ θ *
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (ℝ^n)) (p : ℝ) : ℝ≥0∞) *
        ∑ i, eLpNorm (g i) p volume) ^ (1 - θ) := by
  have hp0 : (0 : ℝ) < p := by
    have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h := eLpNorm_le_rpow_mul_rpow hf.aestronglyMeasurable hp0 (by exact_mod_cast hq0)
    hθ0 hθ1 hr
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h
  refine h.trans (mul_le_mul_right ?_ _)
  exact ENNReal.rpow_le_rpow (eLpNorm_le_sum_eLpNorm_weakDeriv hp hn hq hf hg hw) (by linarith)

/-- **Hölder's inequality for three functions**, with the exponents `r`, `2`, `q` and
`1/r + 1/2 + 1/q = 1`: `∫ |a| |b| |c| ≤ ‖a‖_r ‖b‖₂ ‖c‖_q`. -/
theorem lintegral_enorm_mul_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c : α → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (h : r⁻¹ + 2⁻¹ + q⁻¹ = 1) :
    ∫⁻ x, ‖a x * b x * c x‖ₑ ∂μ ≤ eLpNorm a (ENNReal.ofReal r) μ * eLpNorm b 2 μ *
      eLpNorm c (ENNReal.ofReal q) μ := by
  set s : ℝ := (2⁻¹ + q⁻¹)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have h₁ : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal s) 1 := by
    have h' := PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq (r := 1) hr hs0 one_pos
      (by rw [hs, inv_inv]; linarith)
    rwa [ENNReal.ofReal_one] at h'
  have h₂ : ENNReal.HolderTriple 2 (ENNReal.ofReal q) (ENNReal.ofReal s) := by
    have h' := PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq (p := 2) two_pos hq hs0
      (by rw [hs, inv_inv])
    rwa [ENNReal.ofReal_ofNat 2] at h'
  have hmul : (fun x ↦ a x * b x * c x) = a • (b • c) := by
    funext x
    simp [mul_assoc]
  have hm : AEStronglyMeasurable (fun x ↦ a x * b x * c x) μ := (ha.mul hb).mul hc
  rw [← eLpNorm_one_eq_lintegral_eNorm hm, hmul, mul_assoc]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal r) (q := ENNReal.ofReal s) (r := 1)
    ha (hb.smul hc)).trans (mul_le_mul_right
      (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := ENNReal.ofReal q) (r := ENNReal.ofReal s)
        hb hc) _)

/-- **The trilinear bound of Prodi and Serrin on `ℝ³`.** Let `q > 3`. For `a ∈ L²(ℝ³)` with weak
first derivatives `gᵢ ∈ L²`, `b ∈ L²` and `c ∈ L^q`,

`∫ |a| |b| |c| ≤ ‖a‖₂^{1-3/q} (C Σᵢ ‖gᵢ‖₂)^{3/q} ‖b‖₂ ‖c‖_q`.

With `a` a component of `w`, `b` a first derivative of `w` and `c` a component of `u` this is
the bound `∫ |w| |∇w| |u| ≤ C ‖u‖_q ‖w‖₂^{1-3/q} ‖∇w‖₂^{1+3/q}` of the uniqueness theorem under
(1.3). The exponent of `a` is `r = 2q/(q-2)`: `1/r + 1/2 + 1/q = 1`, and
`1/r = (1-3/q)/2 + (3/q)/6`. -/
theorem lintegral_enorm_mul_mul_le_of_weakDeriv {q : ℝ} (hq : 3 < q) {a b c : ℝ^3 → ℝ}
    {g : Fin 3 → ℝ^3 → ℝ} (ha : MemLp a 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, HasWeakDerivativeOn univ [i] a (g i)) (hb : AEStronglyMeasurable b volume)
    (hc : AEStronglyMeasurable c volume) :
    ∫⁻ x, ‖a x * b x * c x‖ₑ ≤ eLpNorm a 2 volume ^ (1 - 3 / q) *
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (ℝ^3)) (2 : ℝ) : ℝ≥0∞) *
        ∑ i, eLpNorm (g i) 2 volume) ^ (3 / q) * eLpNorm b 2 volume *
      eLpNorm c (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  set r : ℝ := (2⁻¹ - q⁻¹)⁻¹ with hr
  have hr0 : 0 < r := by
    rw [hr, inv_pos, sub_pos]
    exact (inv_lt_inv₀ hq0 two_pos).mpr (by linarith)
  have hθ0 : 0 < 1 - 3 / q := by
    rw [sub_pos, div_lt_one hq0]
    exact hq
  have hGN := eLpNorm_le_rpow_mul_sum_eLpNorm_weakDeriv_rpow (n := 3) (p := 2) (q := 6)
    (r := r) (θ := 1 - 3 / q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ0
    (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hq0])
    (by rw [hr, inv_inv]; push_cast; field_simp; ring) (by simpa using ha)
    (fun i ↦ by simpa using hg i) hw
  have h3 := lintegral_enorm_mul_mul_le ha.aestronglyMeasurable hb hc hr0 hq0
    (by rw [hr, inv_inv]; ring)
  refine h3.trans ?_
  gcongr
  convert hGN using 2
  · simp
  · rw [show 1 - (1 - 3 / q) = 3 / q by ring]
    simp

end SobolevSpace.Inequalities
