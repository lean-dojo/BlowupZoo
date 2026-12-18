/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Group.Integral

import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Basic
public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Dyadic
import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Marcinkiewicz
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Weak type `(1, 1)` and `L^p` bounds for Calderón-Zygmund operators

`CZPair A B T K` describes a linear operator `T`, bounded on `L^2` with constant `B` and given off
the support of `f` by a kernel `K` that satisfies Hörmander's condition with constant `A`.
`weak11_of_CZPair` proves that such an operator has weak type `(1, 1)`. The proof is the
Calderón-Zygmund decomposition at height `t`: the good part is handled by the `L^2` bound, and each
bad part, of mean zero on its cube, is controlled by Hörmander's condition away from the doubled
cube (`lintegral_czBad_compl_le`), whose union `czStar` has measure `O(|f|_{L^1} / t)`.
Marcinkiewicz interpolation then gives `L^p` bounds for `1 < p ≤ 2` (`Lp_of_CZPair_small`), and
duality, through `kadj`, for `p > 2`. `Lp_of_L2` packages both ranges for convolution kernels.

## References

* A. P. Calderón and A. Zygmund, *On the existence of certain singular integrals*, Acta Math. 88
  (1952), 85–139, [doi:10.1007/BF02392130](https://doi.org/10.1007/BF02392130). Cited for the
  origin of the theory: convolution `∫ f(t) K(x - t) dt` with a kernel that is not absolutely
  integrable, the model case being `K(x) = 1/x`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series 30, Princeton University Press, 1970,
  [doi:10.1515/9781400883882](https://doi.org/10.1515/9781400883882). Chapter II, Singular
  Integrals, on `L^p` estimates of Calderón-Zygmund type.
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

/-- `z` when `|z| ≤ M`, and zero otherwise. -/
def cutoff (M : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ M then z else 0

/-- `h` restricted to the ball of radius `R` and cut off where `|h| > M`. -/
def truncBall (h : En n → ℂ) (R M : ℝ) : En n → ℂ :=
  (ball (0 : En n) R).indicator fun x ↦ cutoff M (h x)

/-- The dual witness `|φ|^(p-2) φ / |φ|_{L^p}^(p-1)`, which attains the `L^p` norm of `φ` in the
pairing with the dual exponent. -/
def dualWitness (p : ℝ) (φ : En n → ℂ) : En n → ℂ := fun x ↦
  ((‖φ x‖ ^ (p - 2) / (eLpNorm φ (ENNReal.ofReal p) volume).toReal ^ (p - 1) : ℝ) : ℂ) * φ x

/-- The cutoff `cutoff M` is measurable. -/
private theorem truncBall_bcs_aux1 (M : ℝ) : Measurable (cutoff M) := by
  unfold cutoff
  refine Measurable.ite ?_ measurable_id measurable_const
  exact (isClosed_le continuous_norm continuous_const).measurableSet

/-- The cutoff is bounded by `M` for `M ≥ 0`. -/
private theorem truncBall_bcs_aux2 {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖cutoff M z‖ ≤ M := by
  unfold cutoff
  split_ifs with h
  · exact h
  · simpa using hM

/-- A truncation `truncBall h R M` of a measurable `h` is bounded and compactly supported. -/
private theorem truncBall_bcs {h : En n → ℂ} (hh : AEStronglyMeasurable h volume) (R : ℝ) {M : ℝ}
    (hM : 0 ≤ M) : BoundedCompactSupport (truncBall h R M) := by
  refine ⟨?_, ⟨M, fun x ↦ ?_⟩, ?_⟩
  · exact ((truncBall_bcs_aux1 M).comp_aemeasurable hh.aemeasurable).aestronglyMeasurable.indicator
      measurableSet_ball
  · unfold truncBall
    by_cases hx : x ∈ ball (0 : En n) R
    · rw [Set.indicator_of_mem hx]; exact truncBall_bcs_aux2 hM _
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hM
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : En n) R) fun x hx ↦ ?_
    unfold truncBall
    exact Set.indicator_of_notMem (fun h' ↦ hx (ball_subset_closedBall h')) _

/-- Where the truncation is nonzero it equals `h`. -/
private theorem truncBall_eq_self {h : En n → ℂ} {R M : ℝ} {x : En n} (hx : truncBall h R M x ≠ 0) :
    truncBall h R M x = h x := by
  unfold truncBall at hx ⊢
  by_cases hx' : x ∈ ball (0 : En n) R
  · rw [Set.indicator_of_mem hx'] at hx ⊢
    unfold cutoff at hx ⊢
    split_ifs at hx ⊢ with h1
    · rfl
    · exact (hx rfl).elim
  · exact (hx (Set.indicator_of_notMem hx' _)).elim

/-- `|truncBall h N N x|` is nondecreasing in `N`. -/
private theorem monotone_enorm_truncBall (h : En n → ℂ) (x : En n) :
    Monotone fun N : ℕ ↦ ‖truncBall h N N x‖ₑ := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  by_cases h0 : truncBall h N N x = 0
  · simp only [h0, eNorm_zero]; exact zero_le
  · have e := truncBall_eq_self h0
    have h1 : x ∈ ball (0 : En n) (N : ℝ) := by
      by_contra hc; exact h0 (Set.indicator_of_notMem hc _)
    have h2 : ‖h x‖ ≤ N := by
      by_contra hc
      apply h0
      simp only [truncBall, Set.indicator_of_mem h1, cutoff, ite_eq_right hc]
    have h1' : x ∈ ball (0 : En n) ((N + 1 : ℕ) : ℝ) := by
      rw [mem_ball_zero_iff] at h1 ⊢; push_cast; linarith
    have h2' : ‖h x‖ ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have e' : truncBall h ((N + 1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ) x = h x := by
      simp only [truncBall, Set.indicator_of_mem h1', cutoff, ite_eq_left h2']
    simp only [e, e', le_refl]

/-- `|truncBall h N N x|` increases to `|h x|`. -/
private theorem iSup_enorm_truncBall (h : En n → ℂ) (x : En n) :
    ⨆ N : ℕ, ‖truncBall h N N x‖ₑ = ‖h x‖ₑ := by
  apply le_antisymm
  · refine iSup_le fun N ↦ ?_
    by_cases h0 : truncBall h N N x = 0
    · simp only [h0, eNorm_zero]; exact zero_le
    · rw [truncBall_eq_self h0]
  · obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ ‖h x‖)
    refine le_iSup_of_le N (le_of_eq ?_)
    have h1 : x ∈ ball (0 : En n) (N : ℝ) := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (le_max_left _ _) hN
    have h2 : ‖h x‖ ≤ (N : ℝ) := ((le_max_right _ _).trans hN.le)
    simp only [truncBall, Set.indicator_of_mem h1, cutoff, ite_eq_left h2]

/-- The `L^p` norm of `h` is the supremum of the `L^p` norms of its truncations. -/
private theorem eLpNorm_le_iSup_truncBall {h : En n → ℂ} (hh : AEStronglyMeasurable h volume)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ ⨆ N : ℕ,
      eLpNorm (truncBall h N N) (ENNReal.ofReal p) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmN : ∀ N : ℕ, AEStronglyMeasurable (truncBall h N N) volume := fun N ↦
    (truncBall_bcs hh (N : ℝ) (Nat.cast_nonneg N)).aesm
  simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt, hh, hmN, ENNReal.toReal_ofReal hp.le]
  have hmeas : ∀ N : ℕ, AEMeasurable (fun x ↦ ‖truncBall h N N x‖ₑ ^ p) volume := fun N ↦
    (hmN N).eNorm.pow_const p
  have hmono : ∀ᵐ x ∂volume, Monotone fun N : ℕ ↦ ‖truncBall h N N x‖ₑ ^ p :=
    ae_of_all _ fun x a b hab ↦ ENNReal.rpow_le_rpow (monotone_enorm_truncBall h x hab) hp.le
  have key : ∫⁻ x, ‖h x‖ₑ ^ p = ⨆ N : ℕ, ∫⁻ x, ‖truncBall h N N x‖ₑ ^ p := by
    rw [← lintegral_iSup' hmeas hmono]
    congr 1 with x
    have e := (ENNReal.orderIsoRpow p hp).map_iSup fun N : ℕ ↦ ‖truncBall h N N x‖ₑ
    simp only [ENNReal.orderIsoRpow_apply, iSup_enorm_truncBall] at e
    exact e
  rw [key]
  have e2 := (ENNReal.orderIsoRpow (1 / p) (one_div_pos.2 hp)).map_iSup
    fun N : ℕ ↦ ∫⁻ x, ‖truncBall h N N x‖ₑ ^ p
  simp only [ENNReal.orderIsoRpow_apply] at e2
  exact e2.le

/-- The dual witness of a bounded compactly supported function is one, for `p > 1`. -/
private theorem dualWitness_bcs {φ : En n → ℂ} (hφ : BoundedCompactSupport φ) {p : ℝ} (hp : 1 < p) :
    BoundedCompactSupport (dualWitness p φ) := by
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold dualWitness
    have hc : AEMeasurable (fun x ↦ ‖φ x‖ ^ (p - 2) /
        (eLpNorm φ (ENNReal.ofReal p) volume).toReal ^ (p - 1)) volume :=
      (hφ.aesm.norm.aemeasurable.pow_const (p - 2)).div_const _
    exact (Complex.measurable_ofReal.comp_aemeasurable hc).aestronglyMeasurable.mul hφ.aesm
  · obtain ⟨M, hM⟩ := hφ.bdd
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine ⟨M ^ (p - 1) / (eLpNorm φ (ENNReal.ofReal p) volume).toReal ^ (p - 1), fun x ↦ ?_⟩
    unfold dualWitness
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    by_cases hx : φ x = 0
    · simp only [hx, norm_zero, mul_zero]; exact Real.rpow_nonneg hM0 _
    · have hpos : 0 < ‖φ x‖ := norm_pos_iff.2 hx
      rw [← Real.rpow_add_one hpos.ne', show p - 2 + 1 = p - 1 by ring]
      exact Real.rpow_le_rpow (norm_nonneg _) (hM x) hp1.le
  · refine hφ.cpt.mono fun x hx ↦ ?_
    simp only [Function.mem_support, dualWitness, ne_eq, mul_eq_zero, not_or] at hx ⊢
    exact hx.2

/-- The dual witness has `L^q` norm one for the dual exponent `q`. -/
private theorem eLpNorm_dualWitness {φ : En n → ℂ} (hφ : BoundedCompactSupport φ) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (h0 : eLpNorm φ (ENNReal.ofReal p) volume ≠ 0) :
    eLpNorm (dualWitness p φ) (ENNReal.ofReal q) volume = 1 := by
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hP0 : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp0
  have hQ0 : ENNReal.ofReal q ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hq0
  have htop : eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ := (hφ.memLp _).eLpNorm_ne_top
  set Np := eLpNorm φ (ENNReal.ofReal p) volume with hNp
  have hN : 0 < Np.toReal := ENNReal.toReal_pos h0 htop
  have hnorm : ∀ x, ‖dualWitness p φ x‖ = ‖φ x‖ ^ (p - 1) / Np.toReal ^ (p - 1) := by
    intro x
    simp only [dualWitness, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    congr 1
    by_cases hx : φ x = 0
    · simp [hx, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · rw [← Real.rpow_add_one (norm_pos_iff.2 hx).ne', show p - 2 + 1 = p - 1 by ring]
  have hint : ∀ x, ‖dualWitness p φ x‖ₑ ^ q =
      ‖φ x‖ₑ ^ p * (ENNReal.ofReal (Np.toReal ^ p))⁻¹ := by
    intro x
    rw [← ofReal_norm (dualWitness p φ x), hnorm,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul hN.le, hpq.sub_one_mul_conj, ENNReal.ofReal_div_of_pos (by positivity),
      div_eq_mul_inv, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (φ x)) hp0.le,
      ofReal_norm]
  have hL : ∫⁻ x, ‖φ x‖ₑ ^ p = Np ^ p := by
    rw [hNp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hφ.aesm,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have h2 : ENNReal.ofReal (Np.toReal ^ p) = Np ^ p := by
    rw [← ENNReal.ofReal_rpow_of_pos hN, ENNReal.ofReal_toReal htop]
  have hNp0 : Np ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
  have hNpt : Np ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le htop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hQ0 ENNReal.ofReal_ne_top
      (dualWitness_bcs hφ hp1).aesm,
    ENNReal.toReal_ofReal hq0.le]
  simp_rw [hint]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by rw [h2]; exact hNp0)), hL, h2,
    ENNReal.mul_inv_cancel hNp0 hNpt, ENNReal.one_rpow]

/-- Pairing `φ` with its dual witness gives `|φ|_{L^p}`. -/
private theorem integral_mul_conj_dualWitness {φ : En n → ℂ} (hφ : BoundedCompactSupport φ)
    {p : ℝ} (hp : 1 < p)
    (h0 : eLpNorm φ (ENNReal.ofReal p) volume ≠ 0) :
    ∫ x, φ x * starRingEnd ℂ (dualWitness p φ x) =
      ((eLpNorm φ (ENNReal.ofReal p) volume).toReal : ℂ) := by
  have hp0 : 0 < p := by linarith
  have hP0 : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp0
  have htop : eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ := (hφ.memLp _).eLpNorm_ne_top
  have hI0 : 0 ≤ ∫ x, ‖φ x‖ ^ p := integral_nonneg fun x ↦ by positivity
  set Np := eLpNorm φ (ENNReal.ofReal p) volume with hNp
  have hN : 0 < Np.toReal := ENNReal.toReal_pos h0 htop
  have hI : Np.toReal ^ p = ∫ x, ‖φ x‖ ^ p := by
    have e := (hφ.memLp (ENNReal.ofReal p)).eLpNorm_eq_integral_rpow_norm hP0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at e
    rw [hNp, e, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul hI0,
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hpt : (fun x ↦ φ x * starRingEnd ℂ (dualWitness p φ x)) =
      fun x ↦ ((‖φ x‖ ^ p / Np.toReal ^ (p - 1) : ℝ) : ℂ) := by
    funext x
    simp only [dualWitness]
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.normSq_eq_norm_sq]
    congr 1
    rw [div_mul_eq_mul_div]
    congr 1
    by_cases hx : φ x = 0
    · simp [hx, Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 hx)]
      congr 1; push_cast; ring
  rw [hpt, integral_complex_ofReal, integral_div]
  congr 1
  rw [← hI, ← Real.rpow_sub hN, show p - (p - 1) = 1 by ring, Real.rpow_one]

/-- Hölder's inequality `|∫ h conj g| ≤ |h|_{L^p} |g|_{L^q}` for dual exponents. -/
theorem enorm_integral_mul_conj_le {h g : En n → ℂ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hh : AEStronglyMeasurable h volume) (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, h x * starRingEnd ℂ (g x)‖ₑ ≤
      eLpNorm h (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpq.pos
  have hq0 : ENNReal.ofReal q ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpq.symm.pos
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hh,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg]
  calc ‖∫ x, h x * starRingEnd ℂ (g x)‖ₑ
      ≤ ∫⁻ x, ‖h x * starRingEnd ℂ (g x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x, ((fun x ↦ ‖h x‖ₑ) * fun x ↦ ‖g x‖ₑ) x := by norm_num
    _ ≤ (∫⁻ x, ‖h x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hh.eNorm hg.eNorm

/-- Duality for the `L^p` norm: `|h|_{L^p}` is at most the supremum of `|∫ h conj g|` over bounded
compactly supported `g` with `|g|_{L^q} ≤ 1`. -/
private theorem eLpNorm_le_iSup_bcs {h : En n → ℂ} (hh : AEStronglyMeasurable h volume) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    eLpNorm h (ENNReal.ofReal p) volume ≤
      ⨆ (g : En n → ℂ) (_ : BoundedCompactSupport g ∧ eLpNorm g (ENNReal.ofReal q) volume ≤ 1),
        ‖∫ x, h x * starRingEnd ℂ (g x)‖ₑ := by
  have hp : 0 < p := hpq.pos
  refine (eLpNorm_le_iSup_truncBall hh hp).trans (iSup_le fun N ↦ ?_)
  have hφ : BoundedCompactSupport (truncBall h N N) := truncBall_bcs hh N (Nat.cast_nonneg N)
  by_cases h0 : eLpNorm (truncBall h N N) (ENNReal.ofReal p) volume = 0
  · rw [h0]; exact zero_le
  · have hg : BoundedCompactSupport (dualWitness p (truncBall h N N)) := dualWitness_bcs hφ hpq.lt
    have hg1 : eLpNorm (dualWitness p (truncBall h N N)) (ENNReal.ofReal q) volume ≤ 1 :=
      (eLpNorm_dualWitness hφ hpq h0).le
    apply le_iSup₂_of_le (dualWitness p (truncBall h N N)) ⟨hg, hg1⟩
    have heq : (fun x ↦ h x * starRingEnd ℂ (dualWitness p (truncBall h N N) x)) =
        fun x ↦ truncBall h N N x * starRingEnd ℂ (dualWitness p (truncBall h N N) x) := by
      funext x
      by_cases hx : truncBall h N N x = 0
      · simp [dualWitness, hx]
      · rw [truncBall_eq_self hx]
    rw [heq, integral_mul_conj_dualWitness hφ hpq.lt h0, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hφ.memLp _).eLpNorm_ne_top]

/-- A bound `|∫ h conj g| ≤ C |g|_{L^q}` for every bounded compactly supported `g` gives
`|h|_{L^p} ≤ C`. -/
theorem eLpNorm_le_of_dual_bound {h : En n → ℂ} (hh : AEStronglyMeasurable h volume) {p q : ℝ}
    (hpq : p.HolderConjugate q) (C : ℝ≥0∞)
    (hC : ∀ g : En n → ℂ, BoundedCompactSupport g →
      ‖∫ x, h x * starRingEnd ℂ (g x)‖ₑ ≤ C * eLpNorm g (ENNReal.ofReal q) volume) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ C := by
  refine (eLpNorm_le_iSup_bcs hh hpq).trans (iSup₂_le fun g hg ↦ ?_)
  calc ‖∫ x, h x * starRingEnd ℂ (g x)‖ₑ ≤ C * eLpNorm g (ENNReal.ofReal q) volume := hC g hg.1
    _ ≤ C * 1 := by gcongr; exact hg.2
    _ = C := mul_one C

/-- A Calderón-Zygmund pair: `T` is linear and measurable on bounded compactly supported
functions, bounded on `L^2` with constant `B`, and given off the support of `f` by the kernel `K`,
which is measurable, locally integrable away from the origin, and satisfies Hörmander's condition
with constant `A`. -/
structure CZPair (A B : ℝ) (T : (En n → ℂ) → (En n → ℂ)) (K : En n → ℂ) : Prop where
  /-- `T f` is a.e. strongly measurable. -/
  meas : ∀ f, BoundedCompactSupport f → AEStronglyMeasurable (T f) volume
  /-- `T` is additive almost everywhere. -/
  add : ∀ f g, BoundedCompactSupport f → BoundedCompactSupport g → T (f + g) =ᵐ[volume] T f + T g
  /-- `T` commutes with scalar multiples almost everywhere. -/
  smul : ∀ (c : ℂ) (f : En n → ℂ), BoundedCompactSupport f → T (c • f) =ᵐ[volume] c • T f
  /-- `T` is bounded on `L^2` with constant `B`. -/
  l2 : ∀ f, BoundedCompactSupport f → eLpNorm (T f) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume
  /-- The kernel is a.e. strongly measurable. -/
  kerMeas : AEStronglyMeasurable K volume
  /-- The kernel is locally integrable on `|z| ≥ δ` for every `δ > 0`. -/
  kerLocInt : ∀ δ : ℝ, 0 < δ → LocallyIntegrableOn K {z : En n | δ ≤ ‖z‖} volume
  /-- Hörmander's condition with constant `A`. -/
  hormander : ∀ y : En n, y ≠ 0 →
    ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal A
  /-- Off a closed set outside which `f` vanishes, `T f x = ∫ K (x - y) f y dy` almost everywhere.
  -/
  offSupport : ∀ f, BoundedCompactSupport f → ∀ S : Set (En n), IsClosed S →
    (∀ x, x ∉ S → f x = 0) →
    ∀ᵐ x ∂volume, x ∉ S → T f x = ∫ y, K (x - y) * f y

/-- The zero function is bounded and compactly supported. -/
theorem BoundedCompactSupport.zero : BoundedCompactSupport (0 : En n → ℂ) := by
  refine ⟨aestronglyMeasurable_const, ⟨0, fun x ↦ by simp⟩, ?_⟩
  exact HasCompactSupport.intro isCompact_empty fun x _ ↦ rfl

/-- A finite sum of bounded compactly supported functions is one. -/
private theorem BoundedCompactSupport.finset_sum {ι : Type*} (F : Finset ι) {g : ι → En n → ℂ}
    (hg : ∀ i ∈ F, BoundedCompactSupport (g i)) : BoundedCompactSupport (∑ i ∈ F, g i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (BoundedCompactSupport.zero : BoundedCompactSupport (0 : En n → ℂ))
  | insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a F)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- `T` is subtractive almost everywhere. -/
private theorem CZPair.ae_eq_sub {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {f g : En n → ℂ} (hf : BoundedCompactSupport f)
    (hg : BoundedCompactSupport g) :
    T (f - g) =ᵐ[volume] T f - T g := by
  have h := hT.add (f - g) g (hf.sub hg) hg
  simp only [sub_add_cancel] at h
  filter_upwards [h] with x hx
  simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
  rw [hx]; ring

/-- `T` commutes with finite sums almost everywhere. -/
private theorem CZPair.ae_eq_finset_sum {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {ι : Type*} (F : Finset ι) {g : ι → En n → ℂ}
    (hg : ∀ i ∈ F, BoundedCompactSupport (g i)) :
    T (∑ i ∈ F, g i) =ᵐ[volume] ∑ i ∈ F, T (g i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h := hT.smul 0 (0 : En n → ℂ) BoundedCompactSupport.zero
    simpa using h
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hT.add (g a) (∑ i ∈ F, g i) (hg a (Finset.mem_insert_self a F))
      (BoundedCompactSupport.finset_sum F fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact h1.trans (Filter.EventuallyEq.rfl.add h2)

/-- The doubled Calderón-Zygmund cubes: the closed balls of radius `√n 2^(-k)` about the centres of
the cubes. -/
def czStar (f : En n → ℂ) (t : ℝ) : Set (En n) :=
  ⋃ i ∈ czCubes f t, closedBall (dcubeCenter i.1 i.2) (Real.sqrt n * (2 : ℝ) ^ (-(i.1)))

/-- Chebyshev for the `L^2` bound: `|{|T g| > s}| ≤ (B / s)^2 |g|_{L^2}^2`. -/
private theorem CZPair.volume_gt_le {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {g : En n → ℂ} (hg : BoundedCompactSupport g) {s : ℝ} (hs : 0 < s) :
    volume {x : En n | s < ‖T g x‖} ≤ ENNReal.ofReal (B / s) ^ 2 * eLpNorm g 2 volume ^ 2 := by
  have hε : ENNReal.ofReal s ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hs
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm volume two_ne_zero ENNReal.ofNat_ne_top
    (f := T g) hε (fun h ↦ absurd h ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hcheb
  calc volume {x | s < ‖T g x‖}
      ≤ volume {x | ENNReal.ofReal s ≤ ‖T g x‖ₑ} := by
        refine measure_mono fun x hx ↦ ?_
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx.le
    _ ≤ (ENNReal.ofReal s)⁻¹ ^ 2 * eLpNorm (T g) 2 volume ^ 2 := hcheb
    _ ≤ (ENNReal.ofReal s)⁻¹ ^ 2 * (ENNReal.ofReal B * eLpNorm g 2 volume) ^ 2 := by
        gcongr; exact hT.l2 g hg
    _ = ENNReal.ofReal (B / s) ^ 2 * eLpNorm g 2 volume ^ 2 := by
        rw [ENNReal.ofReal_div_of_pos hs, div_eq_mul_inv]; ring

/-- At positive height, the doubled maximal bad cubes of any function have volume at most a
dimensional constant times `t⁻¹ ∫⁻ x, ‖f x‖ₑ`. -/
private theorem volume_czStar_le {f : En n → ℂ} {t : ℝ} (ht : 0 < t) :
    volume (czStar f t) ≤
      ENNReal.ofReal (Real.sqrt n ^ n) * volume (closedBall (0 : En n) 1) *
        (ENNReal.ofReal t⁻¹ * ∫⁻ x, ‖f x‖ₑ) := by
  have hcount : (czCubes f t).Countable := Set.to_countable _
  calc volume (czStar f t)
      ≤ ∑' i : czCubes f t, volume (closedBall (dcubeCenter i.val.1 i.val.2)
          (Real.sqrt n * (2 : ℝ) ^ (-(i.val.1)))) := measure_biUnion_le volume hcount _
    _ = ∑' i : czCubes f t, ENNReal.ofReal (Real.sqrt n ^ n) * volume (closedBall (0 : En n) 1) *
          volume (dcube i.val.1 i.val.2) := by
        congr 1 with i
        rw [Measure.addHaar_closedBall' volume _ (by positivity), finrank_euclideanSpace_fin,
          volume_dcube, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(i.val.1))),
          ← Real.rpow_intCast_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
        have e : ((-(i.val.1) : ℤ) : ℝ) * (n : ℝ) = ((-(n : ℤ) * i.val.1 : ℤ) : ℝ) := by
          push_cast; ring
        rw [e, Real.rpow_intCast]
        ring
    _ = ENNReal.ofReal (Real.sqrt n ^ n) * volume (closedBall (0 : En n) 1) *
          ∑' i : czCubes f t, volume (dcube i.val.1 i.val.2) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr; exact czCubes_tsum_volume ht

/-- Hörmander's condition centred at a cube: for `y` in the cube,
`∫ |K (x - y) - K (x - c)| dx ≤ A` over `x` outside the doubled cube, with `c` its centre. -/
private theorem hormander_off_ball {A : ℝ} {K : En n → ℂ}
    (hK : ∀ y : En n, y ≠ 0 →
      ∫⁻ x in {x : En n | 2 * ‖y‖ < ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal A)
    (k : ℤ) (m : Fin n → ℤ) {y : En n} (hy : y ∈ dcube k m) :
    ∫⁻ x in (closedBall (dcubeCenter k m) (Real.sqrt n * (2 : ℝ) ^ (-k)))ᶜ,
      ‖K (x - y) - K (x - dcubeCenter k m)‖ₑ ≤ ENNReal.ofReal A := by
  set c := dcubeCenter k m
  set r : ℝ := Real.sqrt n * (2 : ℝ) ^ (-k) with hr
  have hy' : 2 * ‖y - c‖ ≤ r := by
    have h := norm_sub_center_le hy
    calc 2 * ‖y - c‖ ≤ 2 * (Real.sqrt n / 2 * (2 : ℝ) ^ (-k)) := by gcongr
      _ = r := by rw [hr]; ring
  by_cases h0 : y - c = 0
  · have hyc : y = c := sub_eq_zero.mp h0
    simp [hyc]
  · have key : ∫⁻ x in (closedBall c r)ᶜ, ‖K (x - y) - K (x - c)‖ₑ =
        ∫⁻ x in {x : En n | r < ‖x‖}, ‖K (x - (y - c)) - K x‖ₑ := by
      rw [← lintegral_indicator measurableSet_closedBall.compl,
        ← lintegral_indicator (measurableSet_lt measurable_const measurable_norm),
        ← lintegral_add_left_eq_self
          (fun x ↦ (closedBall c r)ᶜ.indicator (fun x ↦ ‖K (x - y) - K (x - c)‖ₑ) x) c]
      refine lintegral_congr fun x ↦ ?_
      have hxy : c + x - y = x - (y - c) := by abel
      by_cases hxr : r < ‖x‖
      · have hmem : c + x ∈ (closedBall c r)ᶜ := by
          rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, not_le]; exact hxr
        rw [Set.indicator_of_mem hmem,
            Set.indicator_of_mem (by exact hxr : x ∈ {x : En n | r < ‖x‖})]
        change ‖K (c + x - y) - K (c + x - c)‖ₑ = _
        rw [hxy, add_sub_cancel_left]
      · have hmem : c + x ∉ (closedBall c r)ᶜ := by
          rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, not_le]; exact hxr
        rw [Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (by exact hxr : x ∉ {x : En n | r < ‖x‖})]
    rw [key]
    calc ∫⁻ x in {x : En n | r < ‖x‖}, ‖K (x - (y - c)) - K x‖ₑ
        ≤ ∫⁻ x in {x : En n | 2 * ‖y - c‖ < ‖x‖}, ‖K (x - (y - c)) - K x‖ₑ :=
          lintegral_mono_set (fun x (hx : r < ‖x‖) ↦ lt_of_le_of_lt hy' hx)
      _ ≤ ENNReal.ofReal A := hK _ h0

/-- Outside the doubled cube, `K (x - y)` times the bad part is integrable in `y`. -/
private theorem integrable_kernel_mul_czBad {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t)
    (i : ℤ × (Fin n → ℤ)) {x : En n}
    (hx : x ∉ closedBall (dcubeCenter i.1 i.2) (Real.sqrt n * (2 : ℝ) ^ (-(i.1)))) :
    Integrable (fun y ↦ K (x - y) * czBad f t i y) volume := by
  by_cases hi : i ∈ czCubes f t
  swap
  · simp only [czBad_eq_zero_of_not_mem hi, Pi.zero_apply, mul_zero]
    exact integrable_zero _ _ _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    apply hx
    subst hn
    rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    simp
  set c := dcubeCenter i.1 i.2
  set ρ : ℝ := (2 : ℝ) ^ (-(i.1))
  set δ : ℝ := Real.sqrt n / 2 * ρ with hδ
  have hδ0 : 0 < δ := by positivity
  set R' : ℝ := ‖x‖ + (‖c‖ + Real.sqrt n / 2 * ρ) with hR'
  set A' : Set (En n) := {z : En n | δ ≤ ‖z‖} ∩ closedBall 0 R'
  have hA'meas : MeasurableSet A' :=
    (measurableSet_le measurable_const measurable_norm).inter measurableSet_closedBall
  have hKA : IntegrableOn K A' volume :=
    (hT.kerLocInt δ hδ0).integrableOn_compact_subset inter_subset_left
      ((isCompact_closedBall (0 : En n) R').inter_left
        (isClosed_le continuous_const continuous_norm))
  have hInt : Integrable (A'.indicator K) volume := hKA.integrable_indicator hA'meas
  have h2 : Integrable (fun y ↦ A'.indicator K (x - y)) volume := hInt.comp_sub_left x
  obtain ⟨M, hM⟩ := (czBad_bcs hf ht i).bdd
  have h3 : Integrable (fun y ↦ A'.indicator K (x - y) * czBad f t i y) volume :=
    h2.mul_bdd (czBad_bcs hf ht i).aesm (ae_of_all _ hM)
  refine h3.congr (ae_of_all _ fun y ↦ ?_)
  change A'.indicator K (x - y) * czBad f t i y = K (x - y) * czBad f t i y
  by_cases hy : y ∈ dcube i.1 i.2
  · have hyc : ‖y - c‖ ≤ Real.sqrt n / 2 * ρ := norm_sub_center_le hy
    have hxc : Real.sqrt n * ρ < ‖x - c‖ := by
      have := hx
      rw [mem_closedBall, dist_eq_norm, not_le] at this
      exact this
    rw [Set.indicator_of_mem]
    refine ⟨?_, ?_⟩
    · change δ ≤ ‖x - y‖
      have h1 : ‖x - c‖ - ‖y - c‖ ≤ ‖x - y‖ := by
        have := norm_sub_norm_le (x - c) (y - c)
        rwa [sub_sub_sub_cancel_right] at this
      have : Real.sqrt n * ρ - Real.sqrt n / 2 * ρ = δ := by rw [hδ]; ring
      linarith
    · rw [mem_closedBall, dist_zero_right]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + (‖c‖ + ‖y - c‖) := by
            gcongr
            calc ‖y‖ = ‖c + (y - c)‖ := by rw [add_sub_cancel]
              _ ≤ ‖c‖ + ‖y - c‖ := norm_add_le _ _
        _ ≤ R' := by rw [hR']; gcongr
  · have : czBad f t i y = 0 := by simp only [czBad, ite_eq_left hi, Set.indicator_of_notMem hy]
    rw [this, mul_zero, mul_zero]

/-- Outside the doubled cube, `T` applied to a bad part is
`∫ (K (x - y) - K (x - c)) czBad f t i y dy`, using its mean zero. -/
private theorem czPair_apply_czBad {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t)
    {i : ℤ × (Fin n → ℤ)} (hi : i ∈ czCubes f t) :
    ∀ᵐ x ∂volume, x ∉ closedBall (dcubeCenter i.1 i.2) (Real.sqrt n * (2 : ℝ) ^ (-(i.1))) →
      T (czBad f t i) x = ∫ y, (K (x - y) - K (x - dcubeCenter i.1 i.2)) * czBad f t i y := by
  have hρ : (0 : ℝ) ≤ Real.sqrt n * (2 : ℝ) ^ (-(i.1)) := by positivity
  have hsub : ∀ x, x ∉ closedBall (dcubeCenter i.1 i.2) (Real.sqrt n / 2 * (2 : ℝ) ^ (-(i.1))) →
      czBad f t i x = 0 := by
    intro x hx
    have hx' : x ∉ dcube i.1 i.2 := fun h ↦
      hx (mem_closedBall.mpr (by rw [dist_eq_norm]; exact norm_sub_center_le h))
    simp only [czBad, ite_eq_left hi, Set.indicator_of_notMem hx']
  have hoff := hT.offSupport _ (czBad_bcs hf ht i) _ isClosed_closedBall hsub
  filter_upwards [hoff] with x hx hxR
  have hxS : x ∉ closedBall (dcubeCenter i.1 i.2) (Real.sqrt n / 2 * (2 : ℝ) ^ (-(i.1))) := by
    intro h
    apply hxR
    refine closedBall_subset_closedBall ?_ h
    have : Real.sqrt n / 2 * (2 : ℝ) ^ (-(i.1)) = (Real.sqrt n * (2 : ℝ) ^ (-(i.1))) / 2 := by ring
    rw [this]
    linarith
  rw [hx hxS]
  have hint1 : Integrable (fun y ↦ K (x - y) * czBad f t i y) volume :=
    integrable_kernel_mul_czBad hT hf ht i hxR
  have hint2 : Integrable (fun y ↦ K (x - dcubeCenter i.1 i.2) * czBad f t i y) volume :=
    (BoundedCompactSupport.integrable (czBad_bcs hf ht i)).const_mul _
  simp_rw [sub_mul]
  rw [integral_sub hint1 hint2, integral_const_mul, integral_czBad hf hi, mul_zero, sub_zero]

/-- `∫ |T (czBad f t i)|` over the outside of its doubled cube is at most `A |czBad f t i|_{L^1}`.
-/
private theorem lintegral_czBad_compl_le {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t)
    {i : ℤ × (Fin n → ℤ)} (hi : i ∈ czCubes f t) :
    ∫⁻ x in (closedBall (dcubeCenter i.1 i.2) (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ,
        ‖T (czBad f t i) x‖ₑ ≤
      ENNReal.ofReal A * ∫⁻ y, ‖czBad f t i y‖ₑ := by
  set c := dcubeCenter i.1 i.2
  have hBmeas : MeasurableSet (closedBall c (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ :=
    measurableSet_closedBall.compl
  have hrep := czPair_apply_czBad hT hf ht hi
  have h1 : ∫⁻ x in (closedBall c (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ, ‖T (czBad f t i) x‖ₑ =
      ∫⁻ x in (closedBall c (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ,
        ‖∫ y, (K (x - y) - K (x - c)) * czBad f t i y‖ₑ := by
    refine lintegral_congr_ae ((ae_restrict_iff' hBmeas).mpr (hrep.mono fun x hx hxB ↦ ?_))
    change ‖T (czBad f t i) x‖ₑ = ‖∫ y, (K (x - y) - K (x - c)) * czBad f t i y‖ₑ
    rw [hx hxB]
  rw [h1]
  have h2 : ∀ x, ‖∫ y, (K (x - y) - K (x - c)) * czBad f t i y‖ₑ ≤
      ∫⁻ y, ‖K (x - y) - K (x - c)‖ₑ * ‖czBad f t i y‖ₑ := fun x ↦ by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun y ↦ ?_
    rw [eNorm_mul]
  refine (lintegral_mono h2).trans ?_
  have hKx : ∀ w : En n, AEMeasurable (fun x : En n ↦ K (x - w)) volume := fun w ↦
    hT.kerMeas.aemeasurable.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume w).quasiMeasurePreserving
  have hmeas : AEMeasurable (Function.uncurry fun (x y : En n) ↦
      ‖K (x - y) - K (x - c)‖ₑ * ‖czBad f t i y‖ₑ)
      ((volume.restrict (closedBall c (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ).prod volume) := by
    have hle : (volume.restrict (closedBall c (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ).prod
        (volume : Measure (En n)) ≤ volume.prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    refine AEMeasurable.mono_measure ?_ hle
    have hK1 : AEMeasurable (fun z : En n × En n ↦ K (z.1 - z.2)) (volume.prod volume) :=
      hT.kerMeas.aemeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    have hK2 : AEMeasurable (fun z : En n × En n ↦ K (z.1 - c)) (volume.prod volume) :=
      (hKx c).comp_fst
    have hb : AEMeasurable (fun z : En n × En n ↦ ‖czBad f t i z.2‖ₑ) (volume.prod volume) :=
      (czBad_bcs hf ht i).aesm.eNorm.comp_snd
    exact ((hK1.sub hK2).eNorm).mul hb
  rw [lintegral_lintegral_swap hmeas]
  have h3 : ∀ y, ∫⁻ x in (closedBall c (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ,
      ‖K (x - y) - K (x - c)‖ₑ * ‖czBad f t i y‖ₑ ≤ ENNReal.ofReal A * ‖czBad f t i y‖ₑ := by
    intro y
    by_cases hy : y ∈ dcube i.1 i.2
    · rw [lintegral_mul_const' _ _ eNorm_ne_top]
      gcongr
      exact hormander_off_ball hT.hormander i.1 i.2 hy
    · have : czBad f t i y = 0 := by simp only [czBad, ite_eq_left hi, Set.indicator_of_notMem hy]
      simp [this]
  calc ∫⁻ y, ∫⁻ x in (closedBall c (Real.sqrt n * (2 : ℝ) ^ (-(i.1))))ᶜ,
        ‖K (x - y) - K (x - c)‖ₑ * ‖czBad f t i y‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal A * ‖czBad f t i y‖ₑ := lintegral_mono h3
    _ = ENNReal.ofReal A * ∫⁻ y, ‖czBad f t i y‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The finite partial sums of the bad parts tend to `f - czGood f t` in `L^2`. -/
private theorem tendsto_eLpNorm_bad_sub_partial {f : En n → ℂ} (hf : BoundedCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun F : Finset (czCubes f t) ↦
      eLpNorm ((f - czGood f t) - ∑ i ∈ F, czBad f t i) 2 volume) atTop (𝓝 0) := by
  classical
  set b : En n → ℂ := f - czGood f t with hbdef
  have hb : BoundedCompactSupport b := czBad_sum_bcs hf ht
  have hval1 : ∀ (i : czCubes f t) (x : En n), x ∈ dcube i.val.1 i.val.2 → czBad f t i x = b x := by
    intro i x hx
    rw [czBad, ite_eq_left i.property, Set.indicator_of_mem hx]
  have hval0 : ∀ (i : czCubes f t) (x : En n), x ∉ dcube i.val.1 i.val.2 → czBad f t i x = 0 := by
    intro i x hx
    rw [czBad, ite_eq_left i.property, Set.indicator_of_notMem hx]
  have key : ∀ x : En n,
      (∀ F : Finset (czCubes f t), (b - ∑ i ∈ F, czBad f t i) x = 0 ∨
        (b - ∑ i ∈ F, czBad f t i) x = b x) ∧
      ∀ᶠ F : Finset (czCubes f t) in atTop, (b - ∑ i ∈ F, czBad f t i) x = 0 := by
    intro x
    by_cases hx : ∃ j : czCubes f t, x ∈ dcube j.val.1 j.val.2
    · obtain ⟨j, hj⟩ := hx
      have hother : ∀ i : czCubes f t, i ≠ j → czBad f t i x = 0 := by
        intro i hij
        refine hval0 i x fun hxi ↦ ?_
        have hd := czCubes_disjoint i.property j.property (fun h ↦ hij (Subtype.ext h))
        exact Set.disjoint_left.mp hd hxi hj
      have hsum : ∀ F : Finset (czCubes f t),
          (∑ i ∈ F, czBad f t i) x = if j ∈ F then b x else 0 := by
        intro F
        rw [Finset.sum_apply]
        split_ifs with hjF
        · rw [Finset.sum_eq_single_of_mem j hjF (fun i _ hij ↦ hother i hij), hval1 j x hj]
        · exact Finset.sum_eq_zero fun i hi ↦ hother i (fun h ↦ hjF (h ▸ hi))
      refine ⟨fun F ↦ ?_, ?_⟩
      · rw [Pi.sub_apply, hsum]
        split_ifs <;> simp
      · filter_upwards [Filter.eventually_ge_atTop ({j} : Finset (czCubes f t))] with F hF
        have hjF : j ∈ F := Finset.singleton_subset_iff.mp hF
        rw [Pi.sub_apply, hsum, ite_eq_left hjF, sub_self]
    · push Not at hx
      have hzero : ∀ i : czCubes f t, czBad f t i x = 0 := fun i ↦ hval0 i x (hx i)
      have hbx : b x = 0 := by
        rw [hbdef, Pi.sub_apply, czGood_eq_off, sub_self]
        simp only [mem_iUnion, not_exists]
        intro i hi hxi
        exact hx ⟨i, hi⟩ hxi
      have hsum : ∀ F : Finset (czCubes f t), (∑ i ∈ F, czBad f t i) x = 0 := fun F ↦ by cas
      refine ⟨fun F ↦ Or.inl ?_, Filter.Eventually.of_forall fun F ↦ ?_⟩ <;>
        rw [Pi.sub_apply, hsum, hbx, sub_zero]
  have hfin : ∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      (BoundedCompactSupport.memLp hb 2).eLpNorm_lt_top
    have h22 : ENNReal.toReal 2 = (2 : ℝ) := by norm_num
    rw [h22] at h2
    exact h2.ne
  have hmF : ∀ F : Finset (czCubes f t),
      AEStronglyMeasurable (b - ∑ i ∈ F, czBad f t i) volume := fun F ↦
    (hb.sub (BoundedCompactSupport.finset_sum F fun i _ ↦
      czBad_bcs hf ht (i : ℤ × (Fin n → ℤ)))).aesm
  have hlin : Tendsto (fun F : Finset (czCubes f t) ↦
      ∫⁻ x, ‖(b - ∑ i ∈ F, czBad f t i) x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume) (l := atTop)
      (F := fun (F : Finset (czCubes f t)) (x : En n) ↦ ‖(b - ∑ i ∈ F, czBad f t i) x‖ₑ ^ (2 : ℝ))
      (f := fun _ ↦ 0) (fun x ↦ ‖b x‖ₑ ^ (2 : ℝ)) ?_ ?_ hfin ?_
    · simpa using h
    · exact Filter.Eventually.of_forall fun F ↦ (hmF F).eNorm.pow_const _
    · refine Filter.Eventually.of_forall fun F ↦ ae_of_all _ fun x ↦ ?_
      rcases (key x).1 F with h | h
      · rw [h]; simp
      · rw [h]
    · refine ae_of_all _ fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(key x).2] with F hF
      rw [hF]
      simp
  have h2 : ∀ F : Finset (czCubes f t), eLpNorm (b - ∑ i ∈ F, czBad f t i) 2 volume =
      (∫⁻ x, ‖(b - ∑ i ∈ F, czBad f t i) x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro F
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hmF F)]
    have h22 : ENNReal.toReal 2 = (2 : ℝ) := by norm_num
    rw [h22]
  simp_rw [h2]
  have hc : Tendsto (fun y : ℝ≥0∞ ↦ y ^ (1 / (2 : ℝ))) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using this
  exact hc.comp hlin

/-- `T` of the partial sums of the bad parts tends to `T (f - czGood f t)` in `L^2`. -/
private theorem tendsto_eLpNorm_czPair_sub_partial {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)}
    {K : En n → ℂ}
    (hT : CZPair A B T K) {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun F : Finset (czCubes f t) ↦
      eLpNorm (T (f - czGood f t) - ∑ i ∈ F, T (czBad f t i)) 2 volume) atTop (𝓝 0) := by
  have hb : BoundedCompactSupport (f - czGood f t) := czBad_sum_bcs hf ht
  have hbi : ∀ i : czCubes f t, BoundedCompactSupport (czBad f t i) := fun i ↦ czBad_bcs hf ht i
  have hbound : ∀ F : Finset (czCubes f t),
      eLpNorm (T (f - czGood f t) - ∑ i ∈ F, T (czBad f t i)) 2 volume ≤
        ENNReal.ofReal B * eLpNorm ((f - czGood f t) - ∑ i ∈ F, czBad f t i) 2 volume := by
    intro F
    have hS : BoundedCompactSupport (∑ i ∈ F, czBad f t (i : ℤ × (Fin n → ℤ))) :=
      BoundedCompactSupport.finset_sum F (fun i _ ↦ hbi i)
    have e1 := hT.ae_eq_sub hb hS
    have e2 := hT.ae_eq_finset_sum F (g := fun i : czCubes f t ↦ czBad f t i) (fun i _ ↦ hbi i)
    have h1 : T (f - czGood f t) - ∑ i ∈ F, T (czBad f t i) =ᵐ[volume]
        T ((f - czGood f t) - ∑ i ∈ F, czBad f t i) := by
      filter_upwards [e1, e2] with x h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae h1]
    exact hT.l2 _ (hb.sub hS)
  have hlim : Tendsto (fun F : Finset (czCubes f t) ↦ ENNReal.ofReal B *
      eLpNorm ((f - czGood f t) - ∑ i ∈ F, czBad f t i) 2 volume) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_bad_sub_partial hf ht)
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal B)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hbound

/-- `|T (f - czGood f t)| ≤ Σ |T (czBad f t i)|` almost everywhere. -/
private theorem ae_enorm_czPair_bad_le_tsum {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume, ‖T (f - czGood f t) x‖ₑ ≤ ∑' i : czCubes f t, ‖T (czBad f t i) x‖ₑ := by
  have hlim : Tendsto (fun F : Finset (czCubes f t) ↦
      eLpNorm (∑ i ∈ F, T (czBad f t i) - T (f - czGood f t)) 2 volume) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_czPair_sub_partial hT hf ht).congr fun F ↦ ?_
    exact eLpNorm_sub_comm _ _ _ _
  have hmeasure : TendstoInMeasure volume (fun F : Finset (czCubes f t) ↦ ∑ i ∈ F, T (czBad f t i))
      atTop (T (f - czGood f t)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim
  obtain ⟨ns, -, hns⟩ := hmeasure.exists_seq_tendsto_ae'
  filter_upwards [hns] with x hx
  have hx' : Tendsto (fun k ↦ ‖(∑ i ∈ ns k, T (czBad f t i)) x‖ₑ) atTop
      (𝓝 ‖T (f - czGood f t) x‖ₑ) := hx.eNorm
  refine le_of_tendsto' hx' fun k ↦ ?_
  calc ‖(∑ i ∈ ns k, T (czBad f t i)) x‖ₑ = ‖∑ i ∈ ns k, T (czBad f t i) x‖ₑ := by norm_num
    _ ≤ ∑ i ∈ ns k, ‖T (czBad f t i) x‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑' i : czCubes f t, ‖T (czBad f t i) x‖ₑ := sum_le_tsum _

/-- `∫ |T (f - czGood f t)|` off the doubled cubes is at most `2 A |f|_{L^1}`. -/
private theorem lintegral_czPair_bad_compl_le {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ x in (czStar f t)ᶜ, ‖T (f - czGood f t) x‖ₑ ≤ 2 * ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ := by
  have h1 : ∫⁻ x in (czStar f t)ᶜ, ‖T (f - czGood f t) x‖ₑ ≤
      ∫⁻ x in (czStar f t)ᶜ, ∑' i : czCubes f t, ‖T (czBad f t i) x‖ₑ :=
    lintegral_mono_ae (ae_restrict_of_ae (ae_enorm_czPair_bad_le_tsum hT hf ht))
  refine h1.trans ?_
  rw [lintegral_tsum fun i : czCubes f t ↦
      ((hT.meas _ (czBad_bcs hf ht (i : ℤ × (Fin n → ℤ)))).eNorm.restrict)]
  have h2 : ∀ i : czCubes f t, ∫⁻ x in (czStar f t)ᶜ, ‖T (czBad f t i) x‖ₑ ≤
      ENNReal.ofReal A * ∫⁻ y, ‖czBad f t i y‖ₑ := by
    intro i
    calc ∫⁻ x in (czStar f t)ᶜ, ‖T (czBad f t i) x‖ₑ
        ≤ ∫⁻ x in (closedBall (dcubeCenter i.val.1 i.val.2)
            (Real.sqrt n * (2 : ℝ) ^ (-(i.val.1))))ᶜ,
            ‖T (czBad f t i) x‖ₑ := by
          refine lintegral_mono_set (compl_subset_compl.mpr ?_)
          intro x hx
          simp only [czStar, mem_iUnion]
          exact ⟨i.val, i.property, hx⟩
      _ ≤ ENNReal.ofReal A * ∫⁻ y, ‖czBad f t i y‖ₑ := lintegral_czBad_compl_le hT hf ht i.property
  calc ∑' i : czCubes f t, ∫⁻ x in (czStar f t)ᶜ, ‖T (czBad f t i) x‖ₑ
      ≤ ∑' i : czCubes f t, ENNReal.ofReal A * ∫⁻ y, ‖czBad f t i y‖ₑ := tsum_le_tsum h2
    _ = ENNReal.ofReal A * ∑' i : czCubes f t, ∫⁻ y, ‖czBad f t i y‖ₑ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal A * (2 * ∫⁻ x, ‖f x‖ₑ) := by
        gcongr
        exact tsum_eLpNorm_one_czBad_le hf
    _ = 2 * ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ := by ring

/-- `|{|T (f - czGood f t)| > s} \ czStar f t| ≤ 2 A |f|_{L^1} / s`. -/
private theorem volume_czPair_bad_gt_le {A B : ℝ} {T : (En n → ℂ) → (En n → ℂ)} {K : En n → ℂ}
    (hT : CZPair A B T K) {f : En n → ℂ} (hf : BoundedCompactSupport f) {t : ℝ}
    (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    volume ({x : En n | s < ‖T (f - czGood f t) x‖} \ czStar f t) ≤
      ENNReal.ofReal s⁻¹ * (2 * ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ) := by
  have hb : BoundedCompactSupport (f - czGood f t) := czBad_sum_bcs hf ht
  have hmeas : AEMeasurable (fun x ↦ ‖T (f - czGood f t) x‖ₑ) (volume.restrict (czStar f t)ᶜ) :=
    (hT.meas _ hb).eNorm.restrict
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  calc volume ({x : En n | s < ‖T (f - czGood f t) x‖} \ czStar f t)
      = volume ({x | s < ‖T (f - czGood f t) x‖} ∩ (czStar f t)ᶜ) := by rw [sdiff_eq]
    _ ≤ volume.restrict (czStar f t)ᶜ {x | s < ‖T (f - czGood f t) x‖} :=
      Measure.le_restrict_apply _ _
    _ ≤ volume.restrict (czStar f t)ᶜ {x | ENNReal.ofReal s ≤ ‖T (f - czGood f t) x‖ₑ} := by
        refine measure_mono fun x (hx : s < ‖T (f - czGood f t) x‖) ↦ ?_
        change ENNReal.ofReal s ≤ ‖T (f - czGood f t) x‖ₑ
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx.le
    _ ≤ (ENNReal.ofReal s)⁻¹ * ∫⁻ x in (czStar f t)ᶜ, ‖T (f - czGood f t) x‖ₑ := by
        rw [← ENNReal.div_eq_inv_mul,
          ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact mul_meas_ge_le_lintegral₀ hmeas _
    _ ≤ ENNReal.ofReal s⁻¹ * (2 * ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ) := by
        rw [ENNReal.ofReal_inv_of_pos hs]
        gcongr
        exact lintegral_czPair_bad_compl_le hT hf ht

/-- Weak type `(1, 1)` for Calderón-Zygmund pairs: there is `C`, depending on `n`, `A` and `B`, with
`|{|T f| > t}| ≤ C |f|_{L^1} / t` for every pair, every bounded compactly supported `f` and every
`t > 0`. -/
theorem weak11_of_CZPair (n : ℕ) (hn : 0 < n) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : (En n → ℂ) → (En n → ℂ)) (K : En n → ℂ), CZPair A B T K →
      ∀ f : En n → ℂ, BoundedCompactSupport f → ∀ t : ℝ, 0 < t →
        volume {x : En n | t < ‖T f x‖} ≤ ENNReal.ofReal (C / t) * eLpNorm f 1 volume := by
  set v₁ : ℝ := (volume (closedBall (0 : En n) 1)).toReal
  have hv₁e : ENNReal.ofReal v₁ = volume (closedBall (0 : En n) 1) :=
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
  refine ⟨2 ^ (n + 2) * B ^ 2 + Real.sqrt n ^ n * v₁ + 4 * A, by positivity, ?_⟩
  intro T K hT f hf t ht
  have hg : BoundedCompactSupport (czGood f t) := czGood_bcs hf ht
  have hb : BoundedCompactSupport (f - czGood f t) := czBad_sum_bcs hf ht
  have hadd : ∀ᵐ x ∂volume, T f x = T (czGood f t) x + T (f - czGood f t) x := by
    have h := hT.add (czGood f t) (f - czGood f t) hg hb
    rw [add_sub_cancel] at h
    filter_upwards [h] with x hx
    rw [hx, Pi.add_apply]
  set L := ∫⁻ x, ‖f x‖ₑ
  have hL1 : eLpNorm f 1 volume = L := eLpNorm_one_eq_lintegral_eNorm hf.aesm
  have ht2 : 0 < t / 2 := by linarith
  have h1 : volume {x | t / 2 < ‖T (czGood f t) x‖} ≤
      ENNReal.ofReal (2 ^ (n + 2) * B ^ 2 / t) * L := by
    calc volume {x | t / 2 < ‖T (czGood f t) x‖}
        ≤ ENNReal.ofReal (B / (t / 2)) ^ 2 * eLpNorm (czGood f t) 2 volume ^ 2 :=
          hT.volume_gt_le hg ht2
      _ ≤ ENNReal.ofReal (B / (t / 2)) ^ 2 * (ENNReal.ofReal (2 ^ n * t) * eLpNorm f 1 volume) := by
          gcongr; exact eLpNorm_two_czGood_sq_le hf ht hn
      _ = ENNReal.ofReal (2 ^ (n + 2) * B ^ 2 / t) * L := by
          rw [hL1, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ B / (t / 2)),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (B / (t / 2)) ^ 2)]
          congr 2
          field_simp
          ring
  have h2 : volume (czStar f t) ≤ ENNReal.ofReal (Real.sqrt n ^ n * v₁ / t) * L := by
    calc volume (czStar f t) ≤ _ := volume_czStar_le ht
      _ = ENNReal.ofReal (Real.sqrt n ^ n * v₁ / t) * L := by
          rw [← hv₁e, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.sqrt n ^ n), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.sqrt n ^ n * v₁), div_eq_mul_inv]
  have h3 : volume ({x | t / 2 < ‖T (f - czGood f t) x‖} \ czStar f t) ≤
      ENNReal.ofReal (4 * A / t) * L := by
    calc volume ({x | t / 2 < ‖T (f - czGood f t) x‖} \ czStar f t) ≤ _ :=
          volume_czPair_bad_gt_le hT hf ht ht2
      _ = ENNReal.ofReal (4 * A / t) * L := by
          have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal A = ENNReal.ofReal (2 * A) := by norm_num
          rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (t / 2)⁻¹)]
          congr 2
          field_simp
          ring
  have h4 : volume {x | ¬ (T f x = T (czGood f t) x + T (f - czGood f t) x)} = 0 := ae_iff.1 hadd
  have hsub : {x | t < ‖T f x‖} ⊆ {x | t / 2 < ‖T (czGood f t) x‖} ∪ czStar f t ∪
      ({x | t / 2 < ‖T (f - czGood f t) x‖} \ czStar f t) ∪
      {x | ¬ (T f x = T (czGood f t) x + T (f - czGood f t) x)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_cases hN : T f x = T (czGood f t) x + T (f - czGood f t) x
    · rw [hN] at hx
      have hx' := lt_of_lt_of_le hx (norm_add_le _ _)
      by_cases hgx : t / 2 < ‖T (czGood f t) x‖
      · exact Or.inl (Or.inl (Or.inl hgx))
      · have hbx : t / 2 < ‖T (f - czGood f t) x‖ := by push Not at hgx; linarith
        by_cases hS : x ∈ czStar f t
        · exact Or.inl (Or.inl (Or.inr hS))
        · exact Or.inl (Or.inr ⟨hbx, hS⟩)
    · exact Or.inr hN
  calc volume {x | t < ‖T f x‖}
      ≤ volume ({x | t / 2 < ‖T (czGood f t) x‖} ∪ czStar f t ∪
          ({x | t / 2 < ‖T (f - czGood f t) x‖} \ czStar f t) ∪
          {x | ¬ (T f x = T (czGood f t) x + T (f - czGood f t) x)}) := measure_mono hsub
    _ ≤ volume {x | t / 2 < ‖T (czGood f t) x‖} + volume (czStar f t) +
          volume ({x | t / 2 < ‖T (f - czGood f t) x‖} \ czStar f t) +
          volume {x | ¬ (T f x = T (czGood f t) x + T (f - czGood f t) x)} := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 ^ (n + 2) * B ^ 2 / t) * L +
          ENNReal.ofReal (Real.sqrt n ^ n * v₁ / t) * L +
          ENNReal.ofReal (4 * A / t) * L + 0 := by
        rw [h4]; gcongr
    _ = ENNReal.ofReal ((2 ^ (n + 2) * B ^ 2 + Real.sqrt n ^ n * v₁ + 4 * A) / t) *
          eLpNorm f 1 volume := by
        rw [add_zero, hL1, ← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 2 ^ (n + 2) * B ^ 2 / t)
            (by positivity : (0 : ℝ) ≤ Real.sqrt n ^ n * v₁ / t),
          ← ENNReal.ofReal_add
            (by positivity : (0 : ℝ) ≤ 2 ^ (n + 2) * B ^ 2 / t + Real.sqrt n ^ n * v₁ / t)
            (by positivity : (0 : ℝ) ≤ 4 * A / t),
          ← add_div, ← add_div]

/-- Convolution with a kernel that satisfies Hörmander's condition and has an `L^2` bound is a
Calderón-Zygmund pair. -/
private theorem czPair_kop {A B : ℝ} {K : En n → ℂ} (hK : HormanderKernel A K) (hB : L2Bound B K) :
    CZPair A B (kop K) K := by
  refine ⟨fun f hf ↦ kop_aestronglyMeasurable hK.locInt hf, fun f g hf hg ↦ ?_, fun c f _ ↦ ?_,
    fun f hf ↦ hB f hf, hK.meas, fun δ _ ↦ hK.locInt.locallyIntegrableOn _, hK.hormander,
    fun f _ S _ _ ↦ ?_⟩
  · exact Filter.Eventually.of_forall fun x ↦ by
      rw [Pi.add_apply]; exact kop_add hK.locInt hf hg x
  · exact Filter.Eventually.of_forall fun x ↦ by
      rw [Pi.smul_apply, smul_eq_mul]; exact kop_smul c x
  · exact Filter.Eventually.of_forall fun x _ ↦ kop_apply' K f x

/-- `L^p` bounds for Calderón-Zygmund pairs for `1 < p ≤ 2`, by Marcinkiewicz interpolation between
weak type `(1, 1)` and `L^2`. -/
private theorem Lp_of_CZPair_small (n : ℕ) (hn : 0 < n) (p A B : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : (En n → ℂ) → (En n → ℂ)) (K : En n → ℂ), CZPair A B T K →
      ∀ f : En n → ℂ, BoundedCompactSupport f →
        eLpNorm (T f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := ENNReal.ofReal_ofNat 2
  rcases hp2.lt_or_eq with hlt | heq
  · obtain ⟨A₁, hA₁, hweak⟩ := weak11_of_CZPair n hn A B hA hB
    obtain ⟨C, hC, hM⟩ := marcinkiewicz_weak11_strong n p 2 A₁ B hp hlt hA₁ hB
    refine ⟨C, hC, fun T K hT f hf ↦ hM T (fun f hf ↦ hT.meas f hf) ?_
      (fun f hf t ht ↦ hweak T K hT f hf t ht) ?_ f hf⟩
    · intro f g hf hg
      filter_upwards [hT.add f g hf hg] with x hx
      rw [hx, Pi.add_apply]; exact norm_add_le _ _
    · intro f hf
      rw [h2]; exact hT.l2 f hf
  · subst heq
    refine ⟨B, hB, fun T K hT f hf ↦ ?_⟩
    rw [h2]; exact hT.l2 f hf

/-- The adjoint kernel satisfies Hörmander's condition with the same constant. -/
private theorem hormanderKernel_kadj {A : ℝ} {K : En n → ℂ} (h : HormanderKernel A K) :
    HormanderKernel A (kadj K) := by
  refine ⟨?_, kadj_locallyIntegrable h.locInt, fun y hy ↦ ?_⟩
  · have h1 : AEStronglyMeasurable (fun z : En n ↦ K (-z)) volume :=
      h.meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving
    exact Complex.continuous_conj.comp_aestronglyMeasurable h1
  · have hS : MeasurableSet {x : En n | 2 * ‖y‖ < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    have key : ∀ x : En n, ‖kadj K (x - y) - kadj K x‖ₑ = ‖K (-x - -y) - K (-x)‖ₑ := by
      intro x
      simp only [kadj, ← map_sub, RCLike.eNorm_conj, neg_sub', sub_neg_eq_add]
    simp_rw [key]
    have hy' : (-y : En n) ≠ 0 := neg_ne_zero.2 hy
    have H := h.hormander (-y) hy'
    rw [norm_neg] at H
    refine le_trans (le_of_eq ?_) H
    rw [← lintegral_indicator hS, ← lintegral_indicator hS,
      ← lintegral_neg_eq_self (fun x ↦ {x : En n | 2 * ‖y‖ < ‖x‖}.indicator
        (fun x ↦ ‖K (x - -y) - K x‖ₑ) x)]
    congr 1 with x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, norm_neg]

/-- The adjoint kernel has the same `L^2` bound. -/
private theorem l2Bound_kadj {B : ℝ} {K : En n → ℂ} (hK : LocallyIntegrable K volume)
    (h : L2Bound B K) : L2Bound B (kadj K) := by
  intro f hf
  have hK' : LocallyIntegrable (kadj K) volume := kadj_locallyIntegrable hK
  have hh : AEStronglyMeasurable (kop (kadj K) f) volume := kop_aestronglyMeasurable hK' hf
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := ENNReal.ofReal_ofNat 2
  have key := eLpNorm_le_of_dual_bound hh Real.HolderConjugate.two_two
    (ENNReal.ofReal B * eLpNorm f 2 volume) ?_
  · rw [h2] at key; exact key
  · intro g hg
    rw [kop_adjoint hK' hf hg, kadj_kadj]
    calc ‖∫ y, f y * starRingEnd ℂ (kop K g y)‖ₑ
        ≤ eLpNorm f (ENNReal.ofReal 2) volume * eLpNorm (kop K g) (ENNReal.ofReal 2) volume :=
          enorm_integral_mul_conj_le Real.HolderConjugate.two_two hf.aesm
            (kop_aestronglyMeasurable hK hg)
      _ ≤ eLpNorm f (ENNReal.ofReal 2) volume * (ENNReal.ofReal B * eLpNorm g 2 volume) := by
          rw [h2]; gcongr; exact h g hg
      _ = ENNReal.ofReal B * eLpNorm f 2 volume * eLpNorm g (ENNReal.ofReal 2) volume := by cas

/-- `L^p` bounds for `p > 2` by duality with the adjoint kernel. -/
private theorem LpBound_of_L2_two_lt (n : ℕ) (hn : 0 < n) (p A B : ℝ) (hp : 2 < p) (hA : 0 ≤ A)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : En n → ℂ, HormanderKernel A K → L2Bound B K →
      LpBound (ENNReal.ofReal p) C K := by
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq1 : 1 < p / (p - 1) := hpq.symm.lt
  have hq2 : p / (p - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨C, hC, hC'⟩ := Lp_of_CZPair_small n hn (p / (p - 1)) A B hq1 hq2 hA hB
  refine ⟨C, hC, fun K hK hL2 f hf ↦ ?_⟩
  have hKt : CZPair A B (kop (kadj K)) (kadj K) :=
    czPair_kop (hormanderKernel_kadj hK) (l2Bound_kadj hK.locInt hL2)
  have hh : AEStronglyMeasurable (kop K f) volume := kop_aestronglyMeasurable hK.locInt hf
  refine eLpNorm_le_of_dual_bound hh hpq (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    fun g hg ↦ ?_
  rw [kop_adjoint hK.locInt hf hg]
  calc ‖∫ y, f y * starRingEnd ℂ (kop (kadj K) g y)‖ₑ
      ≤ eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm (kop (kadj K) g) (ENNReal.ofReal (p / (p - 1))) volume :=
        enorm_integral_mul_conj_le hpq hf.aesm
          (kop_aestronglyMeasurable (kadj_locallyIntegrable hK.locInt) hg)
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
          (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) := by
        gcongr; exact hC' _ _ hKt g hg
    _ = ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume := by ring

/-- `L^p` bounds for every `1 < p < ∞` for convolution with a kernel that satisfies Hörmander's
condition and has an `L^2` bound, with a constant depending on `n`, `p`, `A` and `B`. -/
theorem Lp_of_L2 (n : ℕ) (hn : 0 < n) (p A B : ℝ) (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : En n → ℂ, HormanderKernel A K → L2Bound B K →
      LpBound (ENNReal.ofReal p) C K := by
  rcases le_or_gt p 2 with h2 | h2
  · obtain ⟨C, hC, h⟩ := Lp_of_CZPair_small n hn p A B hp h2 hA hB
    exact ⟨C, hC, fun K hK hB2 f hf ↦ h (kop K) K (czPair_kop hK hB2) f hf⟩
  · exact LpBound_of_L2_two_lt n hn p A B h2 hA hB

end BoussinesqBlowup.Lit.CalderonZygmund
