/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique

import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.ConvL2
import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.CotlarStein
import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.WeakType

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Homogeneous.Hormander

/-!
# Uniform bounds for truncated homogeneous kernels

`truncated_L2_uniform` bounds convolution with `truncate (homKer Ω) ε R` on `L^2` by a constant
that depends on neither `ε` nor `R`. The truncation is cut into dyadic shells `shellKer Ω j`, the
product of two shells `i` and `j` has `L^1` norm `O(2^(-|i - j|))` because the mean zero of one
shell averages out over the scale of the other (`eLpNorm_shellKer_conv_shellKer_le`), and the
Cotlar-Stein lemma sums the shells. With Hörmander's condition, `Lp_of_L2` gives the uniform `L^p`
bounds `truncated_Lp_uniform`, and `smoothTruncate_Lp_uniform` does the same when the sharp
truncation is replaced by a smooth cutoff `χ`. The kernels, their bounds and Hörmander's condition
are in `BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Homogeneous.Hormander`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series 30, Princeton University Press, 1970,
  [doi:10.1515/9781400883882](https://doi.org/10.1515/9781400883882). Chapter II, Singular
  Integrals, on `L^p` estimates of Calderón-Zygmund type.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series 43, Princeton University Press, 1993,
  [doi:10.1515/9781400883929](https://doi.org/10.1515/9781400883929). Chapter VII,
  Pseudo-Differential and Singular Integral Operators: Almost Orthogonality.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  New York, 2014, [doi:10.1007/978-1-4939-1194-3](https://doi.org/10.1007/978-1-4939-1194-3).
  Chapter 5, Singular Integrals of Convolution Type.
-/

public section

set_option maxSynthPendingDepth 3
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution
noncomputable section
namespace BoussinesqBlowup.Lit.CalderonZygmund
variable {n : ℕ}

/-- `∫ |f (x - y) - f x| dx ≤ 2 ∫ |f|`. -/
private theorem eLpNorm_shellKer_sub_le_aux_trivial (f : En n → ℂ)
    (hf : AEStronglyMeasurable f volume)
    (y : En n) :
    ∫⁻ x, ‖f (x - y) - f x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
  have hfy : AEMeasurable (fun x ↦ ‖f (x - y)‖ₑ) volume :=
    (hf.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume y).quasiMeasurePreserving).enorm
  calc ∫⁻ x, ‖f (x - y) - f x‖ₑ ≤ ∫⁻ x, ‖f (x - y)‖ₑ + ‖f x‖ₑ :=
        lintegral_mono (fun x ↦ enorm_sub_le)
    _ = (∫⁻ x, ‖f (x - y)‖ₑ) + ∫⁻ x, ‖f x‖ₑ := lintegral_add_left' hfy _
    _ = 2 * ∫⁻ x, ‖f x‖ₑ := by
        rw [lintegral_sub_right_eq_self (fun x ↦ ‖f x‖ₑ) y, two_mul]

/-- The change of the kernel inside a dyadic shell, bounded pointwise by `C |y| |x|^(-n-1)` on
`|x| > a / 2`, for `4 |y| < a`. -/
private theorem eLpNorm_shellKer_sub_le_aux_ptA {Ω : En n → ℂ} (Cmv : ℝ) (hCmv : 0 ≤ Cmv)
    (hmv : ∀ x y : En n, 2 * ‖y‖ < ‖x‖ →
      ‖homKer Ω (x - y) - homKer Ω x‖ ≤ Cmv * ‖y‖ * ‖x‖ ^ (-(n : ℝ) - 1))
    {a : ℝ} (ha : 0 < a) {y : En n} (hy : 4 * ‖y‖ < a) (x : En n) :
    ‖{z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}.indicator (fun _ ↦ (1 : ℂ)) (x - y) *
        (homKer Ω (x - y) - homKer Ω x)‖ₑ ≤
      {x : En n | a / 2 < ‖x‖}.indicator
        (fun x ↦ ENNReal.ofReal (Cmv * ‖y‖) * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1))) x := by
  by_cases hx : x - y ∈ {z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}
  · have h1 : a < ‖x - y‖ := hx.1
    have h2 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hxa : a / 2 < ‖x‖ := by linarith [norm_nonneg y]
    have hxy : 2 * ‖y‖ < ‖x‖ := by linarith [norm_nonneg y]
    rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : En n | a / 2 < ‖x‖} from hxa), one_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmv x y hxy)
  · rw [indicator_of_notMem hx, zero_mul, enorm_zero]
    exact zero_le

/-- The change of the kernel inside a dyadic shell has integral at most `2 Cmv Ccb |y| / a`. -/
private theorem eLpNorm_shellKer_sub_le_aux_intA {Ω : En n → ℂ} (Cmv : ℝ) (hCmv : 0 ≤ Cmv)
    (hmv : ∀ x y : En n, 2 * ‖y‖ < ‖x‖ →
      ‖homKer Ω (x - y) - homKer Ω x‖ ≤ Cmv * ‖y‖ * ‖x‖ ^ (-(n : ℝ) - 1))
    (Ccb : ℝ) (hcb : ∀ a : ℝ, 0 < a →
      ∫⁻ x in {x : En n | a < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1)) ≤
        ENNReal.ofReal (Ccb / a))
    {a : ℝ} (ha : 0 < a) {y : En n} (hy : 4 * ‖y‖ < a) :
    ∫⁻ x, ‖{z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}.indicator (fun _ ↦ (1 : ℂ)) (x - y) *
        (homKer Ω (x - y) - homKer Ω x)‖ₑ ≤ ENNReal.ofReal (2 * Cmv * Ccb * ‖y‖ / a) := by
  have hT : MeasurableSet {x : En n | a / 2 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  calc _ ≤ ∫⁻ x, {x : En n | a / 2 < ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal (Cmv * ‖y‖) * ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1))) x :=
        lintegral_mono (fun x ↦ eLpNorm_shellKer_sub_le_aux_ptA Cmv hCmv hmv ha hy x)
    _ = ENNReal.ofReal (Cmv * ‖y‖) *
          ∫⁻ x in {x : En n | a / 2 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-(n : ℝ) - 1)) := by
        rw [lintegral_indicator hT, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Cmv * ‖y‖) * ENNReal.ofReal (Ccb / (a / 2)) := by
        gcongr; exact hcb (a / 2) (by positivity)
    _ = ENNReal.ofReal (2 * Cmv * Ccb * ‖y‖ / a) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- The change of the shell indicator, bounded pointwise by `2 L (a / 2)^(-n)` on the two thin
shells about the radii `a` and `2a`. -/
private theorem eLpNorm_shellKer_sub_le_aux_ptB {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω) (hL : 0 ≤ L)
    {a : ℝ} (ha : 0 < a) {y : En n} (hy : 4 * ‖y‖ < a) (x : En n) :
    ‖homKer Ω x * ({z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
        {z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ ≤
      ({x : En n | a - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ a + ‖y‖} ∪
          {x : En n | 2 * a - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * a + ‖y‖}).indicator
        (fun _ ↦ ENNReal.ofReal (2 * L * (a / 2) ^ (-(n : ℝ)))) x := by
  set S : Set (En n) := {z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}
  by_cases heq : S.indicator (fun _ ↦ (1 : ℂ)) (x - y) = S.indicator (fun _ ↦ (1 : ℂ)) x
  · rw [heq, sub_self, mul_zero, enorm_zero]; exact zero_le
  · have hmem := shell_indicator_ne heq
    have hxU : x ∈ ({x : En n | a - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ a + ‖y‖} ∪
        {x : En n | 2 * a - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * a + ‖y‖}) := by grind
    rw [indicator_of_mem hxU]
    have hxa : a / 2 ≤ ‖x‖ := by grind
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hxa; linarith
    have hK : ‖homKer Ω x‖ ≤ L * (a / 2) ^ (-(n : ℝ)) := by
      refine (norm_homKer_le h hx0).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hxa (neg_nonpos.mpr (Nat.cast_nonneg n))) hL
    have hind : ∀ w : En n, ‖S.indicator (fun _ ↦ (1 : ℂ)) w‖ ≤ 1 := by
      intro w
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw]; simp
      · rw [indicator_of_notMem hw]; simp
    have hd : ‖S.indicator (fun _ ↦ (1 : ℂ)) (x - y) - S.indicator (fun _ ↦ (1 : ℂ)) x‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith [hind (x - y), hind x]
    rw [← ofReal_norm, norm_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖homKer Ω x‖ * ‖S.indicator (fun _ ↦ (1 : ℂ)) (x - y) - S.indicator (fun _ ↦ (1 : ℂ)) x‖
        ≤ (L * (a / 2) ^ (-(n : ℝ))) * 2 :=
          mul_le_mul hK hd (norm_nonneg _) (by positivity)
      _ = 2 * L * (a / 2) ^ (-(n : ℝ)) := by ring

/-- The arithmetic that combines the two thin shells. -/
private theorem eLpNorm_shellKer_sub_le_aux_arith (n : ℕ) (hn : 0 < n) (L Cv a r : ℝ) (ha : 0 < a) :
    2 * L * (a / 2) ^ (-(n : ℝ)) * (Cv * a ^ (n - 1) * r + Cv * (2 * a) ^ (n - 1) * r) =
      (2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1))) * r / a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : (a / 2) ^ (-((m.succ : ℕ) : ℝ)) = 2 ^ (m + 1) / a ^ (m + 1) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
  rw [h1, Nat.succ_sub_one, Nat.succ_eq_add_one, mul_pow]
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- The change of the shell indicator has integral at most a constant times `|y| / a`. -/
private theorem eLpNorm_shellKer_sub_le_aux_intB {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω) (hL : 0 ≤ L)
    (hn : 0 < n) (Cv : ℝ) (hCv0 : 0 ≤ Cv) (hCv : ∀ c r : ℝ, 0 < r → r ≤ c →
      volume {x : En n | c - r ≤ ‖x‖ ∧ ‖x‖ ≤ c + r} ≤ ENNReal.ofReal (Cv * c ^ (n - 1) * r))
    {a : ℝ} (ha : 0 < a) {y : En n} (hy : 4 * ‖y‖ < a) (hy0 : y ≠ 0) :
    ∫⁻ x, ‖homKer Ω x * ({z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
        {z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ ≤
      ENNReal.ofReal ((2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1))) * ‖y‖ / a) := by
  set T₁ : Set (En n) := {x : En n | a - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ a + ‖y‖}
  set T₂ : Set (En n) := {x : En n | 2 * a - ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * a + ‖y‖}
  have hT₁m : MeasurableSet T₁ :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hT₂m : MeasurableSet T₂ :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hv₁ : volume T₁ ≤ ENNReal.ofReal (Cv * a ^ (n - 1) * ‖y‖) := hCv a ‖y‖ hy' (by linarith)
  have hv₂ : volume T₂ ≤ ENNReal.ofReal (Cv * (2 * a) ^ (n - 1) * ‖y‖) :=
    hCv (2 * a) ‖y‖ hy' (by linarith)
  have hcB : 0 ≤ 2 * L * (a / 2) ^ (-(n : ℝ)) := by positivity
  calc _ ≤ ∫⁻ x, (T₁ ∪ T₂).indicator (fun _ ↦ ENNReal.ofReal (2 * L * (a / 2) ^ (-(n : ℝ)))) x :=
        lintegral_mono (fun x ↦ eLpNorm_shellKer_sub_le_aux_ptB h hL ha hy x)
    _ = ENNReal.ofReal (2 * L * (a / 2) ^ (-(n : ℝ))) * volume (T₁ ∪ T₂) :=
        lintegral_indicator_const (hT₁m.union hT₂m) _
    _ ≤ ENNReal.ofReal (2 * L * (a / 2) ^ (-(n : ℝ))) * (volume T₁ + volume T₂) := by
        gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * L * (a / 2) ^ (-(n : ℝ))) *
          (ENNReal.ofReal (Cv * a ^ (n - 1) * ‖y‖) +
            ENNReal.ofReal (Cv * (2 * a) ^ (n - 1) * ‖y‖)) := by
        gcongr
    _ = ENNReal.ofReal (2 * L * (a / 2) ^ (-(n : ℝ)) *
          (Cv * a ^ (n - 1) * ‖y‖ + Cv * (2 * a) ^ (n - 1) * ‖y‖)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hcB]
    _ = ENNReal.ofReal ((2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1))) * ‖y‖ / a) := by
        rw [eLpNorm_shellKer_sub_le_aux_arith n hn L Cv a ‖y‖ ha]

/-- The translation bound for a dyadic shell: `|shellKer Ω j (· - y) - shellKer Ω j|_{L^1} ≤
C |y| / 2^j`. -/
private theorem eLpNorm_shellKer_sub_le (n : ℕ) (hn : 0 < n) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ (j : ℤ) (y : En n),
      eLpNorm (fun x ↦ shellKer Ω j (x - y) - shellKer Ω j x) 1 volume ≤
        ENNReal.ofReal (C * ‖y‖ / (2 : ℝ) ^ j) := by
  obtain ⟨Ct, hCt0, hCt⟩ := eLpNorm_truncate_homKer_le n L hL
  obtain ⟨Cmv, hCmv0, hmv⟩ := norm_homKer_sub_le n L
  obtain ⟨Ccb, hCcb0, hcb⟩ := lintegral_compl_ball_rpow_le n
  obtain ⟨Cv, hCv0, hCv⟩ := volume_thin_shell_le n hn
  refine ⟨8 * Ct + 2 * Cmv * Ccb + 2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1)), by positivity, ?_⟩
  intro Ω hΩ j y
  have ha : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have h2a : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  set a : ℝ := (2 : ℝ) ^ j with hadef
  have hshell : shellKer Ω j = truncate (homKer Ω) a (2 * a) := by
    simp only [shellKer, h2a, hadef]
  rw [hshell]
  set f := truncate (homKer Ω) a (2 * a) with hf
  have hfI : Integrable f volume := truncate_homKer_integrable hΩ ha _
  rw [eLpNorm_one_eq_lintegral_enorm (f := fun x ↦ f (x - y) - f x)
    ((hfI.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub hfI.aestronglyMeasurable)]
  have hpos : 0 ≤ (8 * Ct + 2 * Cmv * Ccb + 2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1))) *
      ‖y‖ / a := by
    positivity
  by_cases hy0 : y = 0
  · subst hy0
    simp
  rcases le_or_gt a (4 * ‖y‖) with hya | hya
  · calc ∫⁻ x, ‖f (x - y) - f x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ :=
          eLpNorm_shellKer_sub_le_aux_trivial f hfI.aestronglyMeasurable y
      _ = 2 * eLpNorm f 1 volume := by
          rw [eLpNorm_one_eq_lintegral_enorm hfI.aestronglyMeasurable]
      _ ≤ 2 * ENNReal.ofReal Ct := by
          gcongr; exact hCt Ω hΩ a (2 * a) ha (by linarith)
      _ = ENNReal.ofReal (2 * Ct) := by norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ ha]
          have h1 : 2 * Ct * a ≤ 8 * Ct * ‖y‖ := by nlinarith
          have h2 : 0 ≤ (2 * Cmv * Ccb + 2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1))) * ‖y‖ := by
            positivity
          nlinarith
  · set S : Set (En n) := {z : En n | a < ‖z‖ ∧ ‖z‖ < 2 * a}
    have hSm : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hK : AEStronglyMeasurable (homKer Ω) volume := aestronglyMeasurable_homKer hΩ
    have hqmp := (measurePreserving_sub_right (volume : Measure (En n)) y).quasiMeasurePreserving
    have hKy : AEStronglyMeasurable (fun x ↦ homKer Ω (x - y)) volume :=
      hK.comp_quasiMeasurePreserving hqmp
    have hI : AEStronglyMeasurable (fun x ↦ S.indicator (fun _ ↦ (1 : ℂ)) (x - y)) volume :=
      (aestronglyMeasurable_const.indicator hSm).comp_quasiMeasurePreserving hqmp
    have hA : AEMeasurable (fun x ↦ ‖S.indicator (fun _ ↦ (1 : ℂ)) (x - y) *
        (homKer Ω (x - y) - homKer Ω x)‖ₑ) volume := (hI.mul (hKy.sub hK)).enorm
    calc ∫⁻ x, ‖f (x - y) - f x‖ₑ
        = ∫⁻ x, ‖S.indicator (fun _ ↦ (1 : ℂ)) (x - y) * (homKer Ω (x - y) - homKer Ω x) +
            homKer Ω x * (S.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
              S.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ := by
          refine lintegral_congr (fun x ↦ ?_)
          rw [hf, truncate_sub_truncate_eq]
      _ ≤ ∫⁻ x, ‖S.indicator (fun _ ↦ (1 : ℂ)) (x - y) * (homKer Ω (x - y) - homKer Ω x)‖ₑ +
            ‖homKer Ω x * (S.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
              S.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ := lintegral_mono (fun x ↦ enorm_add_le _ _)
      _ = (∫⁻ x, ‖S.indicator (fun _ ↦ (1 : ℂ)) (x - y) * (homKer Ω (x - y) - homKer Ω x)‖ₑ) +
            ∫⁻ x, ‖homKer Ω x * (S.indicator (fun _ ↦ (1 : ℂ)) (x - y) -
              S.indicator (fun _ ↦ (1 : ℂ)) x)‖ₑ := lintegral_add_left' hA _
      _ ≤ ENNReal.ofReal (2 * Cmv * Ccb * ‖y‖ / a) +
            ENNReal.ofReal ((2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1))) * ‖y‖ / a) :=
          add_le_add (eLpNorm_shellKer_sub_le_aux_intA Cmv hCmv0 (hmv Ω hΩ) Ccb hcb ha hya)
            (eLpNorm_shellKer_sub_le_aux_intB hΩ hL hn Cv hCv0 hCv ha hya hy0)
      _ = ENNReal.ofReal
          ((2 * Cmv * Ccb + 2 ^ (n + 1) * L * Cv * (1 + 2 ^ (n - 1))) * ‖y‖ / a) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_div_iff_of_pos_right ha]
          have : 0 ≤ 8 * Ct * ‖y‖ := by positivity
          nlinarith [norm_nonneg y]

/-- For `g` of mean zero, `|F * g (x)| ≤ ∫ |F (x - y) - F x| |g y| dy`. -/
private theorem eLpNorm_conv_le_of_integral_right_eq_zero_aux_pt {F g : En n → ℂ}
    (hg : Integrable g volume) (hg0 : ∫ y, g y = 0) (x : En n) :
    ‖(F ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] g) x‖ₑ ≤
      ∫⁻ y, ‖F (x - y) - F x‖ₑ * ‖g y‖ₑ := by
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.mul_apply']
  by_cases hint : Integrable (fun y ↦ F (x - y) * g y) volume
  · have h1 : ∫ y, F (x - y) * g y = ∫ y, (F (x - y) - F x) * g y := by
      have : (fun y ↦ (F (x - y) - F x) * g y) = fun y ↦ F (x - y) * g y - F x * g y := by grind
      rw [this, integral_sub hint (hg.const_mul (F x)), integral_const_mul, hg0, mul_zero, sub_zero]
    rw [h1]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1
    funext y
    rw [enorm_mul]
  · rw [integral_undef hint, enorm_zero]
    exact zero_le

/-- For `g` of mean zero, `|F * g|_{L^1} ≤ ∫ |g y| |F (· - y) - F|_{L^1} dy`. -/
private theorem eLpNorm_conv_le_of_integral_right_eq_zero {F g : En n → ℂ}
    (hF : Integrable F volume) (hg : Integrable g volume) (hg0 : ∫ y, g y = 0) :
    eLpNorm (F ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] g) 1 volume ≤
      ∫⁻ y, ‖g y‖ₑ * eLpNorm (fun x ↦ F (x - y) - F x) 1 volume := by
  have hmeas : AEMeasurable (Function.uncurry fun x y : En n ↦ ‖F (x - y) - F x‖ₑ * ‖g y‖ₑ)
      ((volume : Measure (En n)).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : En n × En n ↦ F (p.1 - p.2))
        ((volume : Measure (En n)).prod volume) :=
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ F p.1)
        ((volume : Measure (En n)).prod volume) :=
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h3 : AEStronglyMeasurable (fun p : En n × En n ↦ g p.2)
        ((volume : Measure (En n)).prod volume) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1.sub h2).enorm.mul h3.enorm
  rw [eLpNorm_one_eq_lintegral_enorm
    (hF.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg).aestronglyMeasurable]
  calc ∫⁻ x, ‖(F ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] g) x‖ₑ
      ≤ ∫⁻ x, ∫⁻ y, ‖F (x - y) - F x‖ₑ * ‖g y‖ₑ :=
        lintegral_mono (fun x ↦ eLpNorm_conv_le_of_integral_right_eq_zero_aux_pt hg hg0 x)
    _ = ∫⁻ y, ∫⁻ x, ‖F (x - y) - F x‖ₑ * ‖g y‖ₑ := lintegral_lintegral_swap hmeas
    _ = ∫⁻ y, ‖g y‖ₑ * eLpNorm (fun x ↦ F (x - y) - F x) 1 volume := by
        congr 1
        funext y
        rw [lintegral_mul_const' _ _ enorm_ne_top,
          eLpNorm_one_eq_lintegral_enorm (f := fun x ↦ F (x - y) - F x)
          ((hF.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub
              hF.aestronglyMeasurable), mul_comm]

/-- For `F` of mean zero, `|F * g (x)| ≤ ∫ |F t| |g (x - t) - g x| dt`. -/
private theorem eLpNorm_conv_le_of_integral_left_eq_zero_aux_pt {F g : En n → ℂ}
    (hF : Integrable F volume) (hF0 : ∫ t, F t = 0) (x : En n) :
    ‖(F ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] g) x‖ₑ ≤
      ∫⁻ t, ‖F t‖ₑ * ‖g (x - t) - g x‖ₑ := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  by_cases hint : Integrable (fun t ↦ F t * g (x - t)) volume
  · have h1 : ∫ t, F t * g (x - t) = ∫ t, F t * (g (x - t) - g x) := by
      have : (fun t ↦ F t * (g (x - t) - g x)) = fun t ↦ F t * g (x - t) - F t * g x := by grind
      rw [this, integral_sub hint (hF.mul_const (g x)), integral_mul_const, hF0, zero_mul, sub_zero]
    rw [h1]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1
    funext t
    rw [enorm_mul]
  · rw [integral_undef hint, enorm_zero]
    exact zero_le

/-- For `F` of mean zero, `|F * g|_{L^1} ≤ ∫ |F t| |g (· - t) - g|_{L^1} dt`. -/
private theorem eLpNorm_conv_le_of_integral_left_eq_zero {F g : En n → ℂ} (hF : Integrable F volume)
    (hg : Integrable g volume) (hF0 : ∫ t, F t = 0) :
    eLpNorm (F ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] g) 1 volume ≤
      ∫⁻ t, ‖F t‖ₑ * eLpNorm (fun x ↦ g (x - t) - g x) 1 volume := by
  have hmeas : AEMeasurable (Function.uncurry fun x t : En n ↦ ‖F t‖ₑ * ‖g (x - t) - g x‖ₑ)
      ((volume : Measure (En n)).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : En n × En n ↦ g (p.1 - p.2))
        ((volume : Measure (En n)).prod volume) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ g p.1)
        ((volume : Measure (En n)).prod volume) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h3 : AEStronglyMeasurable (fun p : En n × En n ↦ F p.2)
        ((volume : Measure (En n)).prod volume) :=
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact h3.enorm.mul (h1.sub h2).enorm
  rw [eLpNorm_one_eq_lintegral_enorm
    (hF.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg).aestronglyMeasurable]
  calc ∫⁻ x, ‖(F ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] g) x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ‖F t‖ₑ * ‖g (x - t) - g x‖ₑ :=
        lintegral_mono (fun x ↦ eLpNorm_conv_le_of_integral_left_eq_zero_aux_pt hF hF0 x)
    _ = ∫⁻ t, ∫⁻ x, ‖F t‖ₑ * ‖g (x - t) - g x‖ₑ := lintegral_lintegral_swap hmeas
    _ = ∫⁻ t, ‖F t‖ₑ * eLpNorm (fun x ↦ g (x - t) - g x) 1 volume := by
        congr 1
        funext t
        rw [lintegral_const_mul' _ _ enorm_ne_top,
          eLpNorm_one_eq_lintegral_enorm (f := fun x ↦ g (x - t) - g x)
          ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume t).quasiMeasurePreserving).sub
              hg.aestronglyMeasurable)]

/-- Elementary facts about `2^j` and `2^(j+1)`. -/
private theorem eLpNorm_shellKer_conv_shellKer_le_aux_two (j : ℤ) :
    (0 : ℝ) < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) ∧ (2 : ℝ) ^ (j + 1) ≤ 4 * (2 : ℝ) ^ j ∧
      (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
  have h0 : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have h1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  refine ⟨h0, ?_, ?_, h1⟩ <;> rw [h1] <;> linarith

/-- A dyadic shell is integrable with integral zero. -/
private theorem eLpNorm_shellKer_conv_shellKer_le_aux_basic {L : ℝ} {Ω : En n → ℂ}
    (h : AngularPart L Ω)
    (j : ℤ) : Integrable (shellKer Ω j) volume ∧ ∫ t, shellKer Ω j t = 0 := by
  obtain ⟨h0, h1, -, -⟩ := eLpNorm_shellKer_conv_shellKer_le_aux_two j
  exact ⟨truncate_homKer_integrable h h0 _, integral_truncate_homKer_eq_zero h h0 h1⟩

/-- On the shell `i`, `|t| < 2^(i+1)` turns the bound `Cs |t| / a` into `Cs 2^(i+1) / a`. -/
private theorem eLpNorm_shellKer_conv_shellKer_le_aux_pt {Ω : En n → ℂ} (i : ℤ) (t : En n)
    (Cs : ℝ) (hCs : 0 ≤ Cs) (a : ℝ) (ha : 0 < a) (E : ℝ≥0∞)
    (hE : E ≤ ENNReal.ofReal (Cs * ‖t‖ / a)) :
    ‖shellKer Ω i t‖ₑ * E ≤ ‖shellKer Ω i t‖ₑ * ENNReal.ofReal (Cs * (2 : ℝ) ^ (i + 1) / a) := by
  by_cases ht : (2 : ℝ) ^ i < ‖t‖ ∧ ‖t‖ < (2 : ℝ) ^ (i + 1)
  · gcongr
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact ht.2.le
  · have : shellKer Ω i t = 0 := by simp [shellKer, truncate, ht]
    simp [this]

/-- `2^(i+1) / 2^j = 2 · 2^(-|i - j|)` for `i ≤ j`. -/
private theorem eLpNorm_shellKer_conv_shellKer_le_aux_zpow (i j : ℤ) (hij : i ≤ j) :
    (2 : ℝ) ^ (i + 1) / (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (-|i - j|) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [abs_of_nonpos (by linarith : i - j ≤ 0), neg_neg, zpow_sub₀ h2, zpow_add_one₀ h2]
  ring

/-- Almost orthogonality of the dyadic shells: `|shellKer Ω₁ i * shellKer Ω₂ j|_{L^1} ≤
C 2^(-|i - j|)`. -/
private theorem eLpNorm_shellKer_conv_shellKer_le (n : ℕ) (hn : 0 < n) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω₁ Ω₂ : En n → ℂ, AngularPart L Ω₁ → AngularPart L Ω₂ → ∀ i j : ℤ,
      eLpNorm (shellKer Ω₁ i ⋆[ContinuousLinearMap.mul ℂ ℂ,
        (volume : Measure (En n))] shellKer Ω₂ j)
        1 volume ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-|i - j|)) := by
  obtain ⟨Ct, hCt0, hCt⟩ := eLpNorm_truncate_homKer_le n L hL
  obtain ⟨Cs, hCs0, hCs⟩ := eLpNorm_shellKer_sub_le n hn L hL
  refine ⟨2 * Ct * Cs, by positivity, ?_⟩
  intro Ω₁ Ω₂ h₁ h₂ i j
  obtain ⟨hi0, -, hi4, -⟩ := eLpNorm_shellKer_conv_shellKer_le_aux_two i
  obtain ⟨hj0, -, hj4, -⟩ := eLpNorm_shellKer_conv_shellKer_le_aux_two j
  obtain ⟨hI1, hZ1⟩ := eLpNorm_shellKer_conv_shellKer_le_aux_basic h₁ i
  obtain ⟨hI2, hZ2⟩ := eLpNorm_shellKer_conv_shellKer_le_aux_basic h₂ j
  have hN1 : eLpNorm (shellKer Ω₁ i) 1 volume ≤ ENNReal.ofReal Ct := hCt Ω₁ h₁ _ _ hi0 hi4
  have hN2 : eLpNorm (shellKer Ω₂ j) 1 volume ≤ ENNReal.ofReal Ct := hCt Ω₂ h₂ _ _ hj0 hj4
  rcases le_or_gt i j with hij | hji
  · calc eLpNorm (shellKer Ω₁ i ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))]
            shellKer Ω₂ j) 1 volume
        ≤ ∫⁻ t, ‖shellKer Ω₁ i t‖ₑ * eLpNorm (fun x ↦ shellKer Ω₂ j (x - t) - shellKer Ω₂ j x)
            1 volume := eLpNorm_conv_le_of_integral_left_eq_zero hI1 hI2 hZ1
      _ ≤ ∫⁻ t, ‖shellKer Ω₁ i t‖ₑ * ENNReal.ofReal (Cs * (2 : ℝ) ^ (i + 1) / (2 : ℝ) ^ j) :=
          lintegral_mono (fun t ↦ eLpNorm_shellKer_conv_shellKer_le_aux_pt i t Cs hCs0 _ hj0 _
            (hCs Ω₂ h₂ j t))
      _ = eLpNorm (shellKer Ω₁ i) 1 volume *
            ENNReal.ofReal (Cs * (2 : ℝ) ^ (i + 1) / (2 : ℝ) ^ j) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_enorm hI1.aestronglyMeasurable]
      _ ≤ ENNReal.ofReal Ct * ENNReal.ofReal (Cs * (2 : ℝ) ^ (i + 1) / (2 : ℝ) ^ j) := by
          gcongr
      _ = ENNReal.ofReal (2 * Ct * Cs * (2 : ℝ) ^ (-|i - j|)) := by
          rw [← ENNReal.ofReal_mul hCt0, mul_div_assoc,
            eLpNorm_shellKer_conv_shellKer_le_aux_zpow i j hij]
          ring_nf
  · calc eLpNorm (shellKer Ω₁ i ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))]
            shellKer Ω₂ j) 1 volume
        ≤ ∫⁻ y, ‖shellKer Ω₂ j y‖ₑ * eLpNorm (fun x ↦ shellKer Ω₁ i (x - y) - shellKer Ω₁ i x)
            1 volume := eLpNorm_conv_le_of_integral_right_eq_zero hI1 hI2 hZ2
      _ ≤ ∫⁻ y, ‖shellKer Ω₂ j y‖ₑ * ENNReal.ofReal (Cs * (2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ i) :=
          lintegral_mono (fun y ↦ eLpNorm_shellKer_conv_shellKer_le_aux_pt j y Cs hCs0 _ hi0 _
            (hCs Ω₁ h₁ i y))
      _ = eLpNorm (shellKer Ω₂ j) 1 volume *
            ENNReal.ofReal (Cs * (2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ i) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_enorm hI2.aestronglyMeasurable]
      _ ≤ ENNReal.ofReal Ct * ENNReal.ofReal (Cs * (2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ i) := by
          gcongr
      _ = ENNReal.ofReal (2 * Ct * Cs * (2 : ℝ) ^ (-|i - j|)) := by
          rw [← ENNReal.ofReal_mul hCt0, mul_div_assoc, abs_sub_comm,
            eLpNorm_shellKer_conv_shellKer_le_aux_zpow j i hji.le]
          ring_nf

/-- A dyadic truncation is the sum of its dyadic shells almost everywhere. -/
private theorem truncate_dyadic_ae_eq_sum (Ω : En n → ℂ) {a b : ℤ} (hab : a ≤ b) :
    truncate (homKer Ω) ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) =ᵐ[volume] ∑ j ∈ Finset.Ico a b,
      shellKer Ω j := by
  induction b, hab using Int.leInduction with
  | base =>
    refine Filter.Eventually.of_forall (fun z ↦ ?_)
    simp only [Finset.Ico_self, Finset.sum_empty, Pi.zero_apply, truncate]
    split_ifs with h
    · exact absurd (h.1.trans h.2) (lt_irrefl _)
    · rfl
  | succ b hab ih =>
    rw [Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_insert_right hab,
      Finset.sum_insert Finset.right_notMem_Ico]
    have h2 : (1 : ℝ) ≤ 2 := by norm_num
    have hsplit := truncate_split_ae (homKer Ω) (ε := (2 : ℝ) ^ a) (m := (2 : ℝ) ^ b)
      (R := (2 : ℝ) ^ (b + 1)) (by positivity) (zpow_le_zpow_right₀ h2 hab)
      (zpow_le_zpow_right₀ h2 (by omega))
    exact hsplit.trans ((ih.add Filter.EventuallyEq.rfl).trans (add_comm _ _).eventuallyEq)

/-- An `L^p` bound passes to an a.e. equal kernel. -/
private theorem LpBound_congr_ae {p : ℝ≥0∞} {C : ℝ} {K K' : En n → ℂ} (h : K =ᵐ[volume] K')
    (hK : LpBound p C K) : LpBound p C K' := by
  intro f hf
  have heq : kop K' f = kop K f := by
    funext x
    rw [kop_apply, kop_apply]
    exact integral_congr_ae (h.mono fun z hz ↦ by simp only [hz])
  rw [heq]
  exact hK f hf

/-- `L^p` bounds add for `p ≥ 1`. -/
private theorem LpBound_add {p : ℝ≥0∞} (hp : 1 ≤ p) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {K₁ K₂ : En n → ℂ} (hK₁ : LocallyIntegrable K₁ volume) (hK₂ : LocallyIntegrable K₂ volume)
    (h₁ : LpBound p C₁ K₁) (h₂ : LpBound p C₂ K₂) : LpBound p (C₁ + C₂) (K₁ + K₂) := by
  intro f hf
  have heq : kop (K₁ + K₂) f = kop K₁ f + kop K₂ f := funext fun x ↦ kop_add_kernel hK₁ hK₂ hf x
  rw [heq, ENNReal.ofReal_add hC₁ hC₂, add_mul]
  exact (eLpNorm_add_le hp).trans (add_le_add (h₁ f hf) (h₂ f hf))

/-- An integrable kernel with `|K|_{L^1} ≤ C` has the `L^p` bound `C` for `p ≥ 1`. -/
private theorem LpBound_of_eLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ} {K : En n → ℂ}
    (hK : Integrable K volume) (hC : eLpNorm K 1 volume ≤ ENNReal.ofReal C) : LpBound p C K := by
  intro f hf
  exact (kop_Lp_of_integrable hK hf p hp).trans (mul_le_mul_left hC _)

/-- `Σ_k (3/4)^|k| = 7` over the integers. -/
private theorem truncated_L2_dyadic_aux_geom :
    HasSum (fun k : ℤ ↦ (3 / 4 : ℝ) ^ k.natAbs) (4 + 3) := by
  have h1 : HasSum (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m) 4 := by
    have := hasSum_geometric_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)
    norm_num at this
    exact this
  have h2 : HasSum (fun m : ℕ ↦ (3 / 4 : ℝ) ^ (m + 1)) 3 := by
    have := h1.mul_left (3 / 4 : ℝ)
    norm_num at this
    simpa [pow_succ'] using this
  refine HasSum.of_nat_of_neg_add_one (f := fun k : ℤ ↦ (3 / 4 : ℝ) ^ k.natAbs) ?_ ?_
  · convert h1 using 1
    funext m
    simp
  · convert h2 using 1
    funext m
    congr 1

/-- Each row sum of `(3/4)^|i - j|` is at most `7`. -/
private theorem truncated_L2_dyadic_aux_row (s : Finset ℤ) (i : ℤ) :
    ∑ j ∈ s, (3 / 4 : ℝ) ^ (i - j).natAbs ≤ 4 + 3 := by
  have h := (Equiv.subLeft i).hasSum_iff.mpr truncated_L2_dyadic_aux_geom
  exact sum_le_hasSum s (fun j _ ↦ by positivity) h

/-- `C 2^(-|k|) ≤ (max C 1 (3/4)^|k|)^2`. -/
private theorem truncated_L2_dyadic_aux_sq {C : ℝ} (k : ℤ) :
    C * (2 : ℝ) ^ (-|k|) ≤ (max C 1 * (3 / 4 : ℝ) ^ k.natAbs) ^ 2 := by
  have h2 : (2 : ℝ) ^ (-|k|) = (1 / 2 : ℝ) ^ k.natAbs := by
    rw [← Int.natCast_natAbs, zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h2, mul_pow, ← pow_mul, mul_comm k.natAbs 2, pow_mul]
  have hC1 : C ≤ (max C 1) ^ 2 := by
    have hm1 : 1 ≤ max C 1 := le_max_right _ _
    calc C ≤ max C 1 := le_max_left _ _
      _ = max C 1 * 1 := (mul_one _).symm
      _ ≤ max C 1 * max C 1 := mul_le_mul_of_nonneg_left hm1 (zero_le_one.trans hm1)
      _ = (max C 1) ^ 2 := (sq _).symm
  have h34 : (1 / 2 : ℝ) ^ k.natAbs ≤ ((3 / 4 : ℝ) ^ 2) ^ k.natAbs :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact mul_le_mul hC1 h34 (by positivity) (by positivity)

/-- The adjoint of a dyadic shell is the dyadic shell of the adjoint angular part. -/
private theorem truncated_L2_dyadic_aux_kadj (Ω : En n → ℂ) (i : ℤ) :
    kadj (shellKer Ω i) = shellKer (fun z ↦ starRingEnd ℂ (Ω (-z))) i := by
  unfold shellKer
  rw [kadj_truncate, kadj_homKer]

/-- The uniform `L^2` bound for dyadic truncations `2^a < |z| < 2^b`, by the Cotlar-Stein lemma on
the dyadic shells. -/
private theorem truncated_L2_dyadic (n : ℕ) (hn : 0 < n) (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ a b : ℤ, a < b →
      L2Bound B (truncate (homKer Ω) ((2 : ℝ) ^ a) ((2 : ℝ) ^ b)) := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_shellKer_conv_shellKer_le n hn L hL
  refine ⟨max C 1 * (4 + 3), by positivity, fun Ω hΩ a b hab ↦ ?_⟩
  have hΩ' : AngularPart L (fun z ↦ starRingEnd ℂ (Ω (-z))) := hΩ.kadj
  have hint : ∀ j : ℤ, Integrable (shellKer Ω j) volume := fun j ↦
    truncate_homKer_integrable hΩ (by positivity) _
  have hnorm : ∀ (K' : En n → ℂ) (h' : Integrable K' volume) (x : ℝ), 0 ≤ x →
      eLpNorm K' 1 volume ≤ ENNReal.ofReal x → ‖convL2 K' h'‖ ≤ x := by
    intro K' h' x hx hle
    refine (norm_convL2_le h').trans ?_
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hx] at this
  have hT : ‖∑ i ∈ Finset.Ico a b, convL2 (shellKer Ω i) (hint i)‖ ≤ max C 1 * (4 + 3) := by
    refine cotlarStein (Finset.Ico a b) (fun i ↦ convL2 (shellKer Ω i) (hint i))
      (fun i j ↦ max C 1 * (3 / 4 : ℝ) ^ (i - j).natAbs) (fun i j ↦ by positivity)
      (max C 1 * (4 + 3)) (by positivity) ?_ ?_ ?_
    · intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (truncated_L2_dyadic_aux_row _ i) (by positivity)
    · intro i _ j _
      rw [adjoint_convL2, convL2_comp]
      refine (hnorm _ _ _ (by positivity) ?_).trans (truncated_L2_dyadic_aux_sq (i - j))
      rw [truncated_L2_dyadic_aux_kadj]
      exact hC _ _ hΩ' hΩ i j
    · intro i _ j _
      rw [adjoint_convL2, convL2_comp]
      refine (hnorm _ _ _ (by positivity) ?_).trans (truncated_L2_dyadic_aux_sq (i - j))
      rw [truncated_L2_dyadic_aux_kadj]
      exact hC _ _ hΩ hΩ' i j
  have hsum : L2Bound (max C 1 * (4 + 3)) (∑ i ∈ Finset.Ico a b, shellKer Ω i) :=
    l2Bound_sum_of_convL2 (Finset.Ico a b) (fun i ↦ shellKer Ω i) hint (by positivity) hT
  exact LpBound_congr_ae (p := 2) (truncate_dyadic_ae_eq_sum Ω hab.le).symm hsum

/-- The uniform `L^2` bound for truncated homogeneous kernels: one `B` for every angular part with
constant `L` and every truncation `0 < ε < R`. -/
theorem truncated_L2_uniform (n : ℕ) (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ ε R : ℝ, 0 < ε → ε < R →
      L2Bound B (truncate (homKer Ω) ε R) := by
  -- In dimension `0` every truncation vanishes, since `‖z‖ = 0 < ε`.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, le_rfl, fun Ω _ ε R hε _ f _ ↦ ?_⟩
    have h0 : truncate (homKer Ω) ε R = 0 := by
      funext z
      have hz : ‖z‖ = 0 := by simp [EuclideanSpace.norm_eq]
      simp [truncate, hz, not_lt.2 hε.le]
    simp [h0, kop]
  -- `AngularPart L Ω` gives `AngularPart (max L 0) Ω`, so it suffices to treat `L ≥ 0`.
  suffices key : ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ Ω : En n → ℂ, AngularPart L Ω →
      ∀ ε R : ℝ, 0 < ε → ε < R → L2Bound B (truncate (homKer Ω) ε R) by
    obtain ⟨B, hB0, hB⟩ := key (max L 0) (le_max_right L 0)
    exact ⟨B, hB0, fun Ω h ↦ hB Ω ⟨h.smooth, fun z hz ↦ (h.bound z hz).trans (le_max_left _ _),
      fun z hz ↦ (h.dbound z hz).trans (le_max_left _ _), h.meanZero⟩⟩
  intro L hL
  obtain ⟨B₁, hB₁0, hB₁⟩ := truncated_L2_dyadic n hn L hL
  obtain ⟨C₁, hC₁0, hC₁⟩ := eLpNorm_truncate_homKer_le n L hL
  refine ⟨C₁ + (B₁ + C₁), by positivity, fun Ω hΩ ε R hε hεR ↦ ?_⟩
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have small : ∀ ε' R' : ℝ, 0 < ε' → R' ≤ 4 * ε' →
      LpBound 2 C₁ (truncate (homKer Ω) ε' R') := fun ε' R' hε' hR' ↦
    LpBound_of_eLpNorm_le h12 (truncate_homKer_integrable hΩ hε' R') (hC₁ Ω hΩ ε' R' hε' hR')
  by_cases h4 : R ≤ 4 * ε
  · intro f hf
    refine (small ε R hε h4 f hf).trans ?_
    gcongr
    linarith
  · push Not at h4
    obtain ⟨a', ha'⟩ := exists_mem_Ioc_zpow hε (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨b, hb⟩ := exists_mem_Ico_zpow (hε.trans hεR) (one_lt_two : (1 : ℝ) < 2)
    have h2a : (2 : ℝ) ^ (a' + 1) < 2 * ε := by
      rw [zpow_add_one₀ two_ne_zero]; linarith [ha'.1]
    have hεa : ε ≤ (2 : ℝ) ^ (a' + 1) := ha'.2
    have hbR : (2 : ℝ) ^ b ≤ R := hb.1
    have hR2b : R < 2 * (2 : ℝ) ^ b := by
      have := hb.2; rw [zpow_add_one₀ two_ne_zero] at this; linarith
    have hab_real : (2 : ℝ) ^ (a' + 1) < (2 : ℝ) ^ b := by linarith
    have hab : a' + 1 < b := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp hab_real
    have h2apos : (0 : ℝ) < (2 : ℝ) ^ (a' + 1) := by positivity
    have h2bpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hP1 : LpBound 2 C₁ (truncate (homKer Ω) ε ((2 : ℝ) ^ (a' + 1))) :=
      small ε _ hε (by linarith)
    have hP2 : LpBound 2 B₁ (truncate (homKer Ω) ((2 : ℝ) ^ (a' + 1)) ((2 : ℝ) ^ b)) :=
      hB₁ Ω hΩ (a' + 1) b hab
    have hP3 : LpBound 2 C₁ (truncate (homKer Ω) ((2 : ℝ) ^ b) R) :=
      small _ R h2bpos (by linarith)
    have hli : ∀ ε' R' : ℝ, 0 < ε' → LocallyIntegrable (truncate (homKer Ω) ε' R') volume :=
      fun ε' R' hε' ↦ (truncate_homKer_integrable hΩ hε' R').locallyIntegrable
    have h23 := LpBound_add h12 hB₁0 hC₁0 (hli _ _ h2apos) (hli _ _ h2bpos) hP2 hP3
    have h123 := LpBound_add h12 hC₁0 (by positivity) (hli _ _ hε)
      ((hli _ _ h2apos).add (hli _ _ h2bpos)) hP1 h23
    have hae1 := truncate_split_ae (homKer Ω) hε hεa (by linarith : (2 : ℝ) ^ (a' + 1) ≤ R)
    have hae2 := truncate_split_ae (homKer Ω) h2apos hab_real.le hbR
    exact LpBound_congr_ae ((Filter.EventuallyEq.rfl.add hae2.symm).trans hae1.symm) h123

/-- The uniform `L^p` bound for truncated homogeneous kernels, for every `1 < p < ∞`. -/
theorem truncated_Lp_uniform (n : ℕ) (hn : 0 < n) (L p : ℝ) (hL : 0 ≤ L) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ ε R : ℝ, 0 < ε → ε < R →
      LpBound (ENNReal.ofReal p) C (truncate (homKer Ω) ε R) := by
  obtain ⟨A, hA0, hA⟩ := truncated_hormander_uniform n L hL
  obtain ⟨B, hB0, hB⟩ := truncated_L2_uniform n L
  obtain ⟨C, hC0, hC⟩ := Lp_of_L2 n hn p A B hp hA0 hB0
  exact ⟨C, hC0, fun Ω hΩ ε R hε hεR ↦ hC _ (hA Ω hΩ ε R hε hεR) (hB Ω hΩ ε R hε hεR)⟩

/-- The smooth truncation `K z (1 - χ (z / ε)) χ (z / R)` of a kernel by a cutoff `χ`. -/
@[expose] def smoothTruncate (χ : En n → ℝ) (K : En n → ℂ) (ε R : ℝ) (z : En n) : ℂ :=
  K z * (((1 - χ (ε⁻¹ • z)) * χ (R⁻¹ • z) : ℝ) : ℂ)

/-- The smooth and the sharp truncation differ by at most the kernel on the two shells
`ε/2 < |z| < ε` and `R/2 < |z| < R`. -/
private theorem smoothTruncate_sub_truncate_aux (χ : En n → ℝ)
    (h1 : ∀ z : En n, ‖z‖ ≤ 1 / 2 → χ z = 1)
    (h0 : ∀ z : En n, 1 ≤ ‖z‖ → χ z = 0) (h01 : ∀ z : En n, χ z ∈ Set.Icc (0 : ℝ) 1)
    (K : En n → ℂ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (z : En n) :
    ‖(smoothTruncate χ K ε R - truncate K (ε / 2) R) z‖ ≤
      ‖truncate K (ε / 2) ε z‖ + ‖truncate K (R / 2) R z‖ := by
  have hnε : ‖ε⁻¹ • z‖ = ‖z‖ / ε := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div]
  have hnR : ‖R⁻¹ • z‖ = ‖z‖ / R := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div]
  have hsum : 0 ≤ ‖truncate K (ε / 2) ε z‖ + ‖truncate K (R / 2) R z‖ := by positivity
  simp only [Pi.sub_apply, smoothTruncate]
  by_cases hz1 : ‖z‖ ≤ ε / 2
  · have hχ : χ (ε⁻¹ • z) = 1 := h1 _ (by rw [hnε, div_le_iff₀ hε]; linarith)
    have hS : truncate K (ε / 2) R z = 0 := by
      simp only [truncate]; rw [ite_eq_right]; exact fun h ↦ absurd h.1 (not_lt.2 hz1)
    refine le_trans (le_of_eq ?_) hsum
    rw [hχ, hS]; simp
  by_cases hz2 : R ≤ ‖z‖
  · have hχ : χ (R⁻¹ • z) = 0 := h0 _ (by rw [hnR, le_div_iff₀ hR]; linarith)
    have hS : truncate K (ε / 2) R z = 0 := by
      simp only [truncate]; rw [ite_eq_right]; exact fun h ↦ absurd h.2 (not_lt.2 hz2)
    refine le_trans (le_of_eq ?_) hsum
    rw [hχ, hS]; simp
  push Not at hz1 hz2
  have hS : truncate K (ε / 2) R z = K z := by simp only [truncate]; rw [ite_eq_left ⟨hz1, hz2⟩]
  rw [hS]
  by_cases hmid : ε ≤ ‖z‖ ∧ ‖z‖ ≤ R / 2
  · have hχε : χ (ε⁻¹ • z) = 0 := h0 _ (by rw [hnε, le_div_iff₀ hε]; linarith [hmid.1])
    have hχR : χ (R⁻¹ • z) = 1 := h1 _ (by rw [hnR, div_le_iff₀ hR]; linarith [hmid.2])
    refine le_trans (le_of_eq ?_) hsum
    rw [hχε, hχR]; simp
  · have ha := h01 (ε⁻¹ • z)
    have hb := h01 (R⁻¹ • z)
    have hw0 : 0 ≤ (1 - χ (ε⁻¹ • z)) * χ (R⁻¹ • z) := mul_nonneg (by linarith [ha.2]) hb.1
    have hw1 : (1 - χ (ε⁻¹ • z)) * χ (R⁻¹ • z) ≤ 1 :=
      (mul_le_of_le_one_left hb.1 (by linarith [ha.1])).trans hb.2
    have hfac : ‖(((1 - χ (ε⁻¹ • z)) * χ (R⁻¹ • z) : ℝ) : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hD : ‖K z * (((1 - χ (ε⁻¹ • z)) * χ (R⁻¹ • z) : ℝ) : ℂ) - K z‖ ≤ ‖K z‖ := by
      rw [← mul_sub_one, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hfac
    rcases not_and_or.1 hmid with hlt | hgt
    · push Not at hlt
      have hT : truncate K (ε / 2) ε z = K z := by simp only [truncate]; rw [ite_eq_left ⟨hz1, hlt⟩]
      rw [hT]
      linarith [norm_nonneg (truncate K (R / 2) R z)]
    · push Not at hgt
      have hT : truncate K (R / 2) R z = K z := by simp only [truncate]; rw [ite_eq_left ⟨hgt, hz2⟩]
      rw [hT]
      linarith [norm_nonneg (truncate K (ε / 2) ε z)]

/-- The smooth truncation differs from `truncate (homKer Ω) (ε / 2) R` by an integrable kernel of
`L^1` norm at most a constant independent of `ε` and `R`. -/
private theorem smoothTruncate_sub_truncate (n : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ χ : En n → ℝ, Continuous χ →
      (∀ z : En n, ‖z‖ ≤ 1 / 2 → χ z = 1) → (∀ z : En n, 1 ≤ ‖z‖ → χ z = 0) →
      (∀ z : En n, χ z ∈ Set.Icc (0 : ℝ) 1) → ∀ ε R : ℝ, 0 < ε → ε < R →
        Integrable (smoothTruncate χ (homKer Ω) ε R - truncate (homKer Ω) (ε / 2) R) volume ∧
        eLpNorm (smoothTruncate χ (homKer Ω) ε R - truncate (homKer Ω) (ε / 2) R) 1 volume ≤
          ENNReal.ofReal C := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_truncate_homKer_le n L hL
  refine ⟨C + C, by positivity, fun Ω hΩ χ hχ h1 h0 h01 ε R hε hεR ↦ ?_⟩
  have hR : 0 < R := hε.trans hεR
  have hT1 := truncate_homKer_integrable hΩ (half_pos hε) ε
  have hT2 := truncate_homKer_integrable hΩ (half_pos hR) R
  have hptw := fun z ↦ smoothTruncate_sub_truncate_aux χ h1 h0 h01 (homKer Ω) hε hR z
  have hw : Continuous fun z : En n ↦ ((((1 - χ (ε⁻¹ • z)) * χ (R⁻¹ • z) : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hmeas : AEStronglyMeasurable
      (smoothTruncate χ (homKer Ω) ε R - truncate (homKer Ω) (ε / 2) R) volume :=
    ((aestronglyMeasurable_homKer hΩ).mul hw.aestronglyMeasurable).sub
      (truncate_homKer_integrable hΩ (half_pos hε) R).aestronglyMeasurable
  have hint : Integrable (smoothTruncate χ (homKer Ω) ε R - truncate (homKer Ω) (ε / 2) R)
      volume :=
    Integrable.mono' (hT1.norm.add hT2.norm) hmeas (Filter.Eventually.of_forall hptw)
  refine ⟨hint, ?_⟩
  have hb1 : eLpNorm (truncate (homKer Ω) (ε / 2) ε) 1 volume ≤ ENNReal.ofReal C :=
    hC Ω hΩ (ε / 2) ε (half_pos hε) (by linarith)
  have hb2 : eLpNorm (truncate (homKer Ω) (R / 2) R) 1 volume ≤ ENNReal.ofReal C :=
    hC Ω hΩ (R / 2) R (half_pos hR) (by linarith)
  rw [eLpNorm_one_eq_lintegral_enorm hT1.aestronglyMeasurable] at hb1
  rw [eLpNorm_one_eq_lintegral_enorm hT2.aestronglyMeasurable] at hb2
  rw [eLpNorm_one_eq_lintegral_enorm hmeas]
  calc ∫⁻ z, ‖(smoothTruncate χ (homKer Ω) ε R - truncate (homKer Ω) (ε / 2) R) z‖ₑ
      ≤ ∫⁻ z, (‖truncate (homKer Ω) (ε / 2) ε z‖ₑ + ‖truncate (homKer Ω) (R / 2) R z‖ₑ) := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hptw z)
    _ = (∫⁻ z, ‖truncate (homKer Ω) (ε / 2) ε z‖ₑ) + ∫⁻ z, ‖truncate (homKer Ω) (R / 2) R z‖ₑ :=
        lintegral_add_left' hT1.aestronglyMeasurable.enorm _
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C := add_le_add hb1 hb2
    _ = ENNReal.ofReal (C + C) := (ENNReal.ofReal_add hC0 hC0).symm

/-- The uniform `L^p` bound for smooth truncations of homogeneous kernels, for every `1 < p < ∞`. -/
theorem smoothTruncate_Lp_uniform (n : ℕ) (hn : 0 < n) (L p : ℝ) (hL : 0 ≤ L) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : En n → ℂ, AngularPart L Ω → ∀ χ : En n → ℝ, Continuous χ →
      (∀ z : En n, ‖z‖ ≤ 1 / 2 → χ z = 1) → (∀ z : En n, 1 ≤ ‖z‖ → χ z = 0) →
      (∀ z : En n, χ z ∈ Set.Icc (0 : ℝ) 1) → ∀ ε R : ℝ, 0 < ε → ε < R →
        LpBound (ENNReal.ofReal p) C (smoothTruncate χ (homKer Ω) ε R) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := truncated_Lp_uniform n hn L p hL hp
  obtain ⟨C₂, hC₂0, hC₂⟩ := smoothTruncate_sub_truncate n L hL
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun Ω hΩ χ hχ h1 h0 h01 ε R hε hεR ↦ ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by cas
  obtain ⟨hint, hnorm⟩ := hC₂ Ω hΩ χ hχ h1 h0 h01 ε R hε hεR
  have hsharp : LpBound (ENNReal.ofReal p) C₁ (truncate (homKer Ω) (ε / 2) R) :=
    hC₁ Ω hΩ (ε / 2) R (half_pos hε) (by linarith)
  have hdiff := LpBound_of_eLpNorm_le hp1 hint hnorm
  have hsum := LpBound_add hp1 hC₁0 hC₂0
    (truncate_homKer_integrable hΩ (half_pos hε) R).locallyIntegrable hint.locallyIntegrable
    hsharp hdiff
  rwa [add_sub_cancel] at hsum

end BoussinesqBlowup.Lit.CalderonZygmund
