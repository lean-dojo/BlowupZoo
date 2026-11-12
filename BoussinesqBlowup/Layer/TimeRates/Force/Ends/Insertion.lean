/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Layer.TimeRates.Shear.NonlocalShear
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import PDE.FDeriv.PartialDeriv.Support.Iterated

import CAS.CEGA
import BoussinesqBlowup.Lit.PotentialTheory
public import BoussinesqBlowup.Layer.TimeRates.T3.PhaseRows.Leibniz

/-!
# Ingredients of the time rates of the insertion force

Pointwise derivative bounds on a set containing the support give `C^i` norm bounds
(`time_rates_force_ends_aux_cn_of_rows`), and the phase of a packet `g cos(N X + ϑ)` has time rows
(`time_rates_force_ends_aux_phase_rows`). The ramp derivative and the seed have bounded time rows
(`time_rates_force_ends_aux_ramp`, `time_rates_force_ends_aux_seed`). One master constant dominates
every constant of the insertion force estimate (`time_rates_force_ends_aux_master`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Pointwise derivative bounds `G λ^|w|` on a set `V` containing the support of `g`, for orders up
to `k`, give `‖g‖_(C^i) ≤ G λ^i` for every `i ≤ k`. -/
theorem time_rates_force_ends_aux_cn_of_rows (g : R2 → ℝ) (V : Set R2) (hgV : tsupport g ⊆ V)
    (G lam : ℝ) (hG : 0 ≤ G) (hlam : 1 ≤ lam) (k : ℕ)
    (hb : ∀ w : List (Fin 2), w.length ≤ k →
      ∀ y ∈ V, |iteratedPartialDeriv w g y| ≤ G * lam ^ w.length) :
    ∀ i ≤ k, Analysis.cnorm i g ≤ ENNReal.ofReal (G * lam ^ i) := by
  intro i hi
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  by_cases hx : x ∈ V
  · exact (hb w (hw.trans hi) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam hw) hG)
  · have hx' : x ∉ tsupport (iteratedPartialDeriv w g) := fun h ↦
        hx (hgV ((tsupport_iteratedPartialDeriv_subset w _) h))
    rw [image_eq_zero_of_notMem_tsupport hx', abs_zero]
    positivity

/-- The derivatives of the ramp profile `w_b'` up to order `itop + 1` are bounded by one constant on
the whole line. -/
private theorem time_rates_force_ends_aux_wb (Pr : Profiles) (itop : ℕ) : ∃ Wb : ℝ, 0 ≤ Wb ∧
    ∀ i ≤ itop + 1, ∀ y : ℝ, |iteratedDeriv i (deriv Pr.wb) y| ≤ Wb := by
  have hws : ContDiff ℝ ∞ Pr.wb := Pr.hw.smooth
  have hds : ∀ i, ContDiff ℝ ∞ (iteratedDeriv i (deriv Pr.wb)) := fun i ↦ by
    rw [← iteratedDeriv_succ', iteratedDeriv_eq_iterate]; exact hws.iterate_deriv _
  have hz : ∀ i, ∀ y : ℝ, y ∉ Icc (0 : ℝ) 1 → iteratedDeriv i (deriv Pr.wb) y = 0 := by
    intro i y hy
    rw [← iteratedDeriv_succ']
    by_cases hy0 : y < 0
    · have hev : Pr.wb =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hy0) fun z hz ↦ Pr.hw.zero z (le_of_lt hz)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const]; simp
    · have hy1 : 1 < y := by grind
      have hev : Pr.wb =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy1) fun z hz ↦ Pr.hw.one z (le_of_lt hz)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const]; simp
  have hb : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |iteratedDeriv i (deriv Pr.wb) y| ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
        ((hds i).continuous.continuousOn)
    refine ⟨max C 0, le_max_right _ _, fun y ↦ ?_⟩
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact ((Real.norm_eq_abs _).symm.le.trans (hC y hy)).trans (le_max_left _ _)
    · rw [hz i y hy, abs_zero]; exact le_max_right _ _
  choose C hC0 hC using hb
  refine ⟨∑ i ∈ Finset.range (itop + 2), C i, Finset.sum_nonneg fun i _ ↦
      hC0 i, fun i hi y ↦ (hC i y).trans ?_⟩
  exact Finset.single_le_sum (f := C) (fun i _ ↦ hC0 i) (Finset.mem_range.mpr (by omega))

/-- Time rows of the ramp derivative: there is a constant `Wb` such that, for every background and
`Nprev ≥ 1`, `rampDeriv` is smooth, its derivatives of order `i ≤ itop` are at most
`Wb Nprev^(i+1)`, and all its derivatives vanish after `tIn + 1/Nprev`. -/
theorem time_rates_force_ends_aux_ramp (Pr : Profiles) (itop : ℕ) : ∃ Wb : ℝ, 0 ≤ Wb ∧
    ∀ (B : Background) (Nprev : ℝ), 1 ≤ Nprev → ∀ {a b : ℝ}, a < b →
      ContDiffOn ℝ ∞ (rampDeriv Pr B Nprev) (Icc a b) ∧
      (∀ i ≤ itop, ∀ t ∈ Icc a b, |iteratedDerivWithin i (rampDeriv Pr B Nprev) (Icc a b) t| ≤
        Wb * Nprev ^ (i + 1)) ∧
      (∀ (i : ℕ), ∀ t ∈ Icc a b, B.tIn + Nprev⁻¹ < t →
        iteratedDerivWithin i (rampDeriv Pr B Nprev) (Icc a b) t = 0) := by
  obtain ⟨Wb, hWb0, hWb⟩ := time_rates_force_ends_aux_wb Pr itop
  refine ⟨Wb, hWb0, fun B Nprev hN1 a b hab ↦ ?_⟩
  have hws : ContDiff ℝ ∞ Pr.wb := Pr.hw.smooth
  have hdw : ContDiff ℝ ∞ (deriv Pr.wb) := by
    rw [← iteratedDeriv_one, iteratedDeriv_eq_iterate]; exact hws.iterate_deriv 1
  have hN0 : 0 < Nprev := by linarith
  have hrs : ContDiff ℝ ∞ (rampDeriv Pr B Nprev) := by
    unfold rampDeriv
    exact contDiff_const.mul (hdw.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hform : ∀ (i : ℕ) (t : ℝ), iteratedDeriv i (rampDeriv Pr B Nprev) t =
      Nprev ^ (i + 1) * iteratedDeriv i (deriv Pr.wb) (Nprev * (t - B.tIn)) := by
    intro i t
    set g₁ : ℝ → ℝ := fun u ↦ deriv Pr.wb (Nprev * u)
    set g₂ : ℝ → ℝ := fun s ↦ g₁ (s - B.tIn)
    have hg1 : ContDiff ℝ ∞ g₁ := hdw.comp (contDiff_const.mul contDiff_id)
    have hg2 : ContDiff ℝ ∞ g₂ := hg1.comp (contDiff_id.sub contDiff_const)
    have e0 : rampDeriv Pr B Nprev = fun s ↦ Nprev * g₂ s := by funext s; rfl
    have h1 : iteratedDeriv i g₁ = fun u ↦ Nprev ^ i * iteratedDeriv i (deriv Pr.wb) (Nprev * u) :=
      iteratedDeriv_comp_const_mul (hdw.of_le (by exact_mod_cast le_top)) Nprev
    have h2 : iteratedDeriv i g₂ = fun s ↦ iteratedDeriv i g₁ (s - B.tIn) :=
      iteratedDeriv_comp_sub_const i g₁ B.tIn
    rw [e0, iteratedDeriv_const_mul Nprev ((hg2.contDiffAt).of_le (by exact_mod_cast le_top)), h2]
    change Nprev * iteratedDeriv i g₁ (t - B.tIn) = _
    rw [h1]
    ring
  refine ⟨hrs.contDiffOn, fun i hi t ht ↦ ?_, fun i t ht hlt ↦ ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv hU (hrs.contDiffAt.of_le (by exact_mod_cast le_top))
        ht, hform, abs_mul,
      abs_of_nonneg (by positivity)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hWb i (by omega) _) (by positivity)
  · rw [iteratedDerivWithin_eq_iteratedDeriv hU
        (hrs.contDiffAt.of_le (by exact_mod_cast le_top)) ht]
    have hev : rampDeriv Pr B Nprev =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlt) fun s hs ↦
        (rampDeriv_bound Pr B Nprev hN0 s).2.2 (Or.inr hs)
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> rfl

/-- Time rows of a product `w G` with `w` a function of time alone, as the insertion force is. If
the derivatives of `w` of order `i ≤ jtop` are at most `Wb Np^(i+1)` and vanish after `tR`, and `G`
has rows `K₀ Rn(t) νe^k Θe^j''` with `Rn ≤ e3` up to `tR`, then the product is jointly smooth and
its derivatives satisfy `|∂_w ∂_t^n' (w G)| ≤ Wb Np K₀ e3 νe^|w| (Np + Θe)^n'`. -/
theorem time_rates_force_ends_aux_ins_rows {a b : ℝ} (hab : a < b) (w G : ℝ → R2 → ℝ) (tR e3 : ℝ)
    (hw : ContDiffOn ℝ ∞ (fun s ↦ w s 0) (Icc a b)) (hwc : ∀ s x, w s x = w s 0)
    (hG : EnvSmooth (Icc a b) G)
    (jtop itop : ℕ) (Wb Np K₀ νe Θe : ℝ) (hWb : 0 ≤ Wb) (hNp : 1 ≤ Np) (hK₀ : 0 ≤ K₀) (hνe : 1 ≤ νe)
    (hΘe : 1 ≤ Θe) (he3 : 0 ≤ e3)
    (Rn : ℝ → ℝ) (hRn0 : ∀ t, 0 ≤ Rn t) (hRn : ∀ t ∈ Icc a b, t ≤ tR → Rn t ≤ e3)
    (hwr : ∀ i ≤ jtop, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ w s 0) (Icc a b) t| ≤ Wb * Np ^ (i + 1))
    (hwz : ∀ (i : ℕ), ∀ t ∈ Icc a b, tR < t → iteratedDerivWithin i (fun s ↦ w s 0) (Icc a b) t = 0)
    (hGr : ∀ j'' ≤ jtop, ∀ k ≤ itop, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j'' (fun s ↦ G s x) (Icc a b) t) ≤
        ENNReal.ofReal (K₀ * Rn t * νe ^ k * Θe ^ j'')) :
    EnvSmooth (Icc a b) (fun s x ↦ w s x * G s x) ∧
    ∀ n' ≤ jtop, ∀ t ∈ Icc a b, ∀ wd : List (Fin 2), wd.length ≤ itop → ∀ y : R2,
      |iteratedPartialDeriv wd (fun x ↦
          iteratedDerivWithin n' (fun s ↦ w s x * G s x) (Icc a b) t) y| ≤
        (Wb * Np * K₀ * e3) * νe ^ wd.length * (Np + Θe) ^ n' := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hwE : EnvSmooth (Icc a b) w := by
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ w z.1 0) (Icc a b ×ˢ univ) :=
      hw.comp contDiffOn_fst (fun z hz ↦ hz.1)
    exact h.congr (fun z _ ↦ hwc z.1 z.2)
  refine ⟨hwE.mul hG, fun n' hn' t ht wd hwd y ↦ ?_⟩
  have hLeib : (fun x ↦ iteratedDerivWithin n' (fun s ↦ w s x * G s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n' + 1),
        ((n'.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ w s 0) (Icc a b) t) *
        iteratedDerivWithin (n' - i) (fun s ↦ G s x) (Icc a b) t := by
    funext x
    have hfx : ContDiffWithinAt ℝ (n' : ℕ) (fun s ↦ w s 0) (Icc a b) t :=
      (hw t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (n' : ℕ) (fun s ↦ G s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab G hG x) t ht).of_le (by exact_mod_cast le_top)
    have e1 : (fun s ↦ w s x * G s x) = (fun s ↦ w s 0) * (fun s ↦ G s x) := by
      funext s; simp [hwc s x]
    rw [e1, iteratedDerivWithin_mul ht hU hfx hgx]
  rw [hLeib, timeRows_recip_aux_sum (Finset.range (n' + 1)) _ _ (fun i _ ↦
      timeRows_mul_fun_aux_xsmooth hab G hG (n' - i) t ht)]
  have hterm : ∀ i ∈ Finset.range (n' + 1),
      |((n'.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ w s 0) (Icc a b) t) *
        iteratedPartialDeriv wd (fun x ↦
          iteratedDerivWithin (n' - i) (fun s ↦ G s x) (Icc a b) t) y| ≤
        (n'.choose i : ℝ) * (Wb * Np * K₀ * e3 * νe ^ wd.length) * (Np ^ i * Θe ^ (n' - i)) := by
    intro i hi
    have hi' : i ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hGb := hGr (n' - i) (by omega) wd.length hwd t ht
    have htop : Analysis.cnorm wd.length (fun x ↦
        iteratedDerivWithin (n' - i) (fun s ↦ G s x) (Icc a b) t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGb
    have hcn := (Analysis.cnorm_le_ofReal_iff htop (by have := hRn0 t; positivity)).1 hGb
    have hpt := (Analysis.abs_iterPartial_le_cn htop wd le_rfl y).trans hcn
    rw [abs_mul, abs_mul, Nat.abs_cast]
    by_cases hR : t ≤ tR
    · have h1 := hwr i (by omega) t ht
      have h2 : K₀ * Rn t * νe ^ wd.length * Θe ^ (n' - i) ≤
          K₀ * e3 * νe ^ wd.length * Θe ^ (n' - i) := by
        have := hRn t ht hR; gcongr
      calc (n'.choose i : ℝ) * |iteratedDerivWithin i (fun s ↦ w s 0) (Icc a b) t| *
            |iteratedPartialDeriv wd (fun x ↦
                iteratedDerivWithin (n' - i) (fun s ↦ G s x) (Icc a b) t) y|
          ≤ (n'.choose i : ℝ) * (Wb * Np ^ (i + 1)) *
                (K₀ * e3 * νe ^ wd.length * Θe ^ (n' - i)) := by
            gcongr
            exact hpt.trans h2
        _ = (n'.choose i : ℝ) * (Wb * Np * K₀ * e3 * νe ^ wd.length) *
            (Np ^ i * Θe ^ (n' - i)) := by ring
    · rw [hwz i t ht (not_le.mp hR), abs_zero, mul_zero, zero_mul]
      positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [add_pow]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Phase time rows for a phase pinned at the origin: if `X(s, 0) = 0` and `X` has phase time rows
`(Ξ₀, μ, ΘX)` on the ball of radius `2ℓ'`, then for `n' ≥ 1` every derivative of order `|w| ≤ itop`
of `∂_t^n' X`, the value included, is at most `4ℓ' Ξ₀ max(μ, 1/ℓ')^|w| ΘX^n'` on that ball. -/
theorem time_rates_force_ends_aux_phase_rows {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (ℓ' Ξ₀ μ ΘX : ℝ) (jX itop : ℕ)
    (hPTR : PhaseTimeRows (Icc a b) X (2 * ℓ') jX Ξ₀ μ ΘX) (hℓ' : 0 < ℓ')
    (h0 : ∀ s ∈ Icc a b, X s 0 = 0) :
    ∀ n', 1 ≤ n' → n' ≤ jX → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop →
    ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ X s x) (Icc a b) t) y| ≤
        (4 * ℓ' * Ξ₀) * (max μ ℓ'⁻¹) ^ w.length * ΘX ^ n' := by
  obtain ⟨hXs, hΞ₀, hμ, hΘX, hrows⟩ := hPTR
  intro n' hn1 hn' t ht w _ y hy
  have hν1 : μ ≤ max μ ℓ'⁻¹ := le_max_left _ _
  have hν2 : ℓ'⁻¹ ≤ max μ ℓ'⁻¹ := le_max_right _ _
  have hν0 : 0 ≤ max μ ℓ'⁻¹ := le_trans (by linarith) hν1
  cases w with
  | nil =>
    have hgrad : ∀ (i : Fin 2), ∀ y' ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv [i] (fun x ↦ iteratedDerivWithin n' (fun s ↦ X s x) (Icc a b) t) y'| ≤
            Ξ₀ * ΘX ^ n' := by
      intro i y' hy'
      have h := hrows n' hn1 hn' t ht [i] y' hy'
      simpa using h
    have h := shearDecomp_nonlocal_rows_aux_node hab X hXs h0 n' t ht (2 * ℓ') (Ξ₀ * ΘX ^ n')
      (by linarith) (by positivity) hgrad y hy
    simp only [iteratedPartialDeriv_word, List.length_nil, pow_zero, mul_one]
    calc |iteratedDerivWithin n' (fun s ↦ X s y) (Icc a b) t| ≤ 2 * (Ξ₀ * ΘX ^ n') * (2 * ℓ') := h
      _ = 4 * ℓ' * Ξ₀ * ΘX ^ n' := by ring
  | cons i w =>
    have h := hrows n' hn1 hn' t ht (i :: w) y hy
    refine h.trans ?_
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hkey : μ ^ w.length ≤ 4 * ℓ' * (max μ ℓ'⁻¹) ^ (w.length + 1) := by
      rw [pow_succ]
      have h1 : μ ^ w.length ≤ (max μ ℓ'⁻¹) ^ w.length := pow_le_pow_left₀ (by linarith) hν1 _
      have h2 : (1 : ℝ) ≤ 4 * ℓ' * max μ ℓ'⁻¹ := by
        have : (4 : ℝ) = 4 * ℓ' * ℓ'⁻¹ := by field_simp
        have h4 : 4 * ℓ' * ℓ'⁻¹ ≤ 4 * ℓ' * max μ ℓ'⁻¹ := mul_le_mul_of_nonneg_left hν2 (by linarith)
        linarith
      calc μ ^ w.length = μ ^ w.length * 1 := by ring
        _ ≤ (max μ ℓ'⁻¹) ^ w.length * (4 * ℓ' * max μ ℓ'⁻¹) :=
            mul_le_mul h1 h2 zero_le_one (pow_nonneg hν0 _)
        _ = 4 * ℓ' * ((max μ ℓ'⁻¹) ^ w.length * max μ ℓ'⁻¹) := by ring
    calc Ξ₀ * μ ^ w.length * ΘX ^ n' = Ξ₀ * ΘX ^ n' * μ ^ w.length := by ring
      _ ≤ Ξ₀ * ΘX ^ n' * (4 * ℓ' * (max μ ℓ'⁻¹) ^ (w.length + 1)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 4 * ℓ' * Ξ₀ * (max μ ℓ'⁻¹) ^ (w.length + 1) * ΘX ^ n' := by ring

/-- A bound `x ≤ U ν^k Θ^n` stays true when `ν` and `Θ` are replaced by larger values. -/
theorem time_rates_force_ends_aux_weaken {x U ν ν' Θ Θ' : ℝ} {k n : ℕ}
    (hx : x ≤ U * ν ^ k * Θ ^ n) (hU : 0 ≤ U)
    (hν : 0 ≤ ν) (hνν : ν ≤ ν') (hΘ : 0 ≤ Θ) (hΘΘ : Θ ≤ Θ') : x ≤ U * ν' ^ k * Θ' ^ n :=
  hx.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν hνν k) hU)
    (pow_le_pow_left₀ hΘ hΘΘ n)
    (pow_nonneg hΘ n) (mul_nonneg hU (pow_nonneg (hν.trans hνν) k)))

/-- Sizes of the seed at one time: there is a monotone nonnegative sequence `h` such that the
temperature coefficients of the seed are smooth with `C^k` norm at most `h k`, the vorticity
coefficients at most `ν l h k`, both are supported in the ball of radius `ℓ`, and
`h k ≤ θ_seed ‖f‖_(C^imax) (2N^(2β))^k` for `k ≤ imax`. The seed has one temperature harmonic and no
vorticity harmonic. -/
theorem time_rates_force_ends_aux_seed (Pr : Profiles) (p : LayerParams) (κ : ℝ) (B : Background)
    (hN1 : 1 ≤ p.N) (s : ℝ) :
    ∃ h : ℕ → ℝ, (∀ k, 0 ≤ h k) ∧ Monotone h ∧
      (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((seedMode Pr p).th.g l q s) ∧
        ContDiff ℝ ∞ ((seedMode Pr p).om.g l q s)) ∧
      (∀ (l : ℕ) (q : Fin 2) (k : ℕ), Analysis.cnorm k ((seedMode Pr p).th.g l q s) ≤
        ENNReal.ofReal (h k) ∧
        Analysis.cnorm k ((seedMode Pr p).om.g l q s) ≤ ENNReal.ofReal (B.nu κ p.N * l * h k) ∧
        tsupport ((seedMode Pr p).th.g l q s) ⊆ Metric.ball 0 p.ell ∧
        tsupport ((seedMode Pr p).om.g l q s) ⊆ Metric.ball 0 p.ell) ∧
      (∀ (imax : ℕ), ∀ k ≤ imax, h k ≤
        p.thetaSeed * Analysis.cn imax Pr.f * (2 * p.N ^ (2 * p.β)) ^ k) ∧
      (seedMode Pr p).th.L = 1 ∧ (seedMode Pr p).om.L = 0 := by
  have hfs : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hfc : HasCompactSupport Pr.f := Pr.hf.smooth.compact
  have hNpos : 0 < p.N := p.N_pos
  have hell : 0 < p.ell := p.ell_pos
  have hellinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hθ0 : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_nonneg hNpos.le _
  have hnu0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  set fℓ : R2 → ℝ := fun x ↦ Pr.f (p.ell⁻¹ • x)
  have hfℓs : ContDiff ℝ ∞ fℓ := hfs.comp (contDiff_id.const_smul p.ell⁻¹)
  have hfℓsupp : tsupport fℓ ⊆ Metric.ball 0 p.ell := by
    intro y hy
    have hsub : tsupport fℓ ⊆ (fun y : R2 ↦ p.ell⁻¹ • y) ⁻¹' tsupport Pr.f :=
      closure_minimal (fun y hy ↦ subset_closure (by simpa using hy))
        ((isClosed_tsupport _).preimage (continuous_const_smul _))
    have h1 := Pr.hf.smooth.support_subset (hsub hy)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hell] at h1
    rw [Metric.mem_ball, dist_zero_right]
    rwa [inv_mul_lt_iff₀ hell, mul_one] at h1
  have hfℓc : HasCompactSupport fℓ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) p.ell) (isClosed_tsupport _)
    (hfℓsupp.trans Metric.ball_subset_closedBall)
  have htop : ∀ k, Analysis.cnorm k fℓ ≠ ⊤ :=
    fun k ↦ (Analysis.cnorm_lt_top (hfℓs.of_le (by exact_mod_cast le_top)) hfℓc).ne
  have hth : ∀ (l : ℕ) (q : Fin 2), (seedMode Pr p).th.g l q s = fun x ↦ if l = 1 ∧
      q = 0 then -(p.thetaSeed * fℓ x) else 0 := by
    intro l q; funext x; rfl
  have hom : ∀ (l : ℕ) (q : Fin 2), (seedMode Pr p).om.g l q s = fun _ ↦ 0 := by
    intro l q; funext x; rfl
  have hz0 : ∀ k, Analysis.cnorm k (fun _ : R2 ↦ (0 : ℝ)) ≤ ENNReal.ofReal 0 := fun k ↦ by
    rw [← Analysis.cnormOn_univ]; exact (Evolution.cnormOn_const_le univ k 0).trans (by simp)
  have hmain : ∀ k, Analysis.cnorm k (fun x ↦ -(p.thetaSeed * fℓ x)) ≤
      ENNReal.ofReal (p.thetaSeed * Analysis.cn k fℓ) := by
    intro k
    have e : (fun x ↦ -(p.thetaSeed * fℓ x)) = fun x ↦ (-p.thetaSeed) * fℓ x := by funext x; ring
    rw [e]
    have hs : ContDiff ℝ k (fun x ↦ (-p.thetaSeed) * fℓ x) :=
      (contDiff_const.mul hfℓs).of_le (by exact_mod_cast le_top)
    have hc : HasCompactSupport (fun x ↦ (-p.thetaSeed) * fℓ x) := hfℓc.mul_left
    have htop' : Analysis.cnorm k (fun x ↦ (-p.thetaSeed) * fℓ x) ≠ ⊤ :=
      (Analysis.cnorm_lt_top hs hc).ne
    rw [← ENNReal.ofReal_toReal htop']
    apply ENNReal.ofReal_le_ofReal
    change Analysis.cn k (fun x ↦ (-p.thetaSeed) * fℓ x) ≤ _
    rw [Analysis.cn_smul, abs_neg, abs_of_nonneg hθ0]
  refine ⟨fun k ↦ p.thetaSeed * Analysis.cn k fℓ, fun k ↦ mul_nonneg hθ0 (Analysis.cn_nonneg _ _),
    fun i k hik ↦ mul_le_mul_of_nonneg_left (Analysis.cn_mono hik (htop k)) hθ0, fun l q ↦
      ?_, fun l q k ↦ ?_, fun imax k hk ↦ ?_, rfl, rfl⟩
  · rw [hth, hom]
    refine ⟨?_, contDiff_const⟩
    by_cases hc : l = 1 ∧ q = 0
    · simp only [hc, and_self, ite_true]; exact (contDiff_const.mul hfℓs).neg
    · simp only [hc, ite_false]; exact contDiff_const
  · rw [hth, hom]
    have hpos : 0 ≤ p.thetaSeed * Analysis.cn k fℓ := mul_nonneg hθ0 (Analysis.cn_nonneg _ _)
    refine ⟨?_, (hz0 k).trans (ENNReal.ofReal_le_ofReal (by positivity)), ?_, by simp⟩
    · by_cases hc : l = 1 ∧ q = 0
      · simp only [hc, and_self, ite_true]; exact hmain k
      · simp only [hc, ite_false]; exact (hz0 k).trans (ENNReal.ofReal_le_ofReal hpos)
    · by_cases hc : l = 1 ∧ q = 0
      · simp only [hc, and_self, ite_true]
        have e : (fun x ↦ -(p.thetaSeed * fℓ x)) = (fun _ ↦ -p.thetaSeed) * fℓ := by funext x; simp
        rw [e]
        exact (tsupport_mul_subset_right (f := fun _ : R2 ↦ -p.thetaSeed) (g := fℓ)).trans hfℓsupp
      · simp only [hc, ite_false]; simp
  · have hK : ‖((p.ell⁻¹ : ℝ) • ContinuousLinearMap.id ℝ R2)‖ ≤ p.N ^ (2 * p.β) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hell), hellinv]
      calc p.N ^ (2 * p.β) * ‖ContinuousLinearMap.id ℝ R2‖ ≤ p.N ^ (2 * p.β) * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
        _ = _ := mul_one _
    have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
    have hK1 : 1 / 2 ≤ p.N ^ (2 * p.β) := by linarith
    have hcomp := cnorm_comp_clm_le Pr.f hfs hfc ((p.ell⁻¹ : ℝ) • ContinuousLinearMap.id ℝ R2) _
        hK hK1 imax k hk
    have e : (fun x ↦ Pr.f (((p.ell⁻¹ : ℝ) • ContinuousLinearMap.id ℝ R2) x)) = fℓ := by rfl
    rw [e] at hcomp
    have :=
      (Analysis.cnorm_le_ofReal_iff (htop k)
          (mul_nonneg (Analysis.cn_nonneg _ _) (pow_nonneg (by positivity) _))).1 hcomp
    calc p.thetaSeed * Analysis.cn k fℓ ≤
          p.thetaSeed * (Analysis.cn imax Pr.f * (2 * p.N ^ (2 * p.β)) ^ k) :=
          mul_le_mul_of_nonneg_left this hθ0
      _ = _ := by ring

/-- Arithmetic for the temperature part of the insertion force: when `j' + m = m₀`,
`1 + NΦ₁ ≤ S N^(1-2b)`, `Θ ≤ S L N^(2b)`, `ν ≤ N` and the amplitude is `U ≤ KU S N^(-1-m₀)`, the
`C^m` bound of the time rows of one packet is at most a constant times `S^(e+2j'+1) L^j' N^(-1)`. -/
theorem time_rates_force_ends_aux_arithTh (N L S b Φ₁ Θ ν U γC C Cpl KU : ℝ) (e j' m m0 : ℕ)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hS : 1 ≤ S) (hC : 0 ≤ C) (hCpl : 0 ≤ Cpl) (hU0 : 0 ≤ U) (hΘ0 : 0 ≤ Θ)
    (hν0 : 0 ≤ ν) (hγC0 : 0 ≤ γC) (hΦ₁ : 0 ≤ Φ₁)
    (hKU : 0 ≤ KU) (hjm : j' + m = m0)
    (h1 : 1 + N * Φ₁ ≤ S * N ^ (1 - 2 * b)) (h2 : Θ ≤ S * L * N ^ (2 * b)) (h3 : ν ≤ N)
    (h4 : U ≤ KU * S * N ^ (-(1 : ℝ) - m0))
    (h5 : γC ≤ S) :
    2 *
      (C * γC ^ e * ((Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
        ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i))) ≤
      (2 * C * Cpl * ((m : ℝ) + 1) * KU) * S ^ (e + 2 * j' + 1) * L ^ j' * N ^ (-(1 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hsum : ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i) ≤ ((m : ℝ) + 1) * N ^ m := by
    have heach : ∀ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i) ≤ N ^ m := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc ν ^ i * N ^ (m - i) ≤
            N ^ i * N ^ (m - i) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν0 h3 i)
            (by positivity)
        _ = N ^ m := by rw [← pow_add, Nat.add_sub_cancel' him]
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hA : (1 + N * Φ₁) ^ j' ≤ S ^ j' * N ^ ((1 - 2 * b) * j') := by
    rw [Real.rpow_mul_natCast hN0.le, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 j'
  have hB : Θ ^ j' ≤ (S * L) ^ j' * N ^ (2 * b * j') := by
    rw [Real.rpow_mul_natCast hN0.le, ← mul_pow]; exact pow_le_pow_left₀ hΘ0 h2 j'
  have hE : γC ^ e ≤ S ^ e := pow_le_pow_left₀ hγC0 h5 e
  have hpow : N ^ ((1 - 2 * b) * j') * N ^ (2 * b * j') * N ^ (-(1 : ℝ) - m0) * N ^ m =
      N ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_natCast N m, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    have : (m0 : ℝ) = j' + m := by rw [← hjm]; push_cast; ring
    rw [this]; ring
  have hSj : S ^ j' * (S * L) ^ j' * S * S ^ e = S ^ (e + 2 * j' + 1) * L ^ j' := by
    rw [mul_pow]; ring
  calc 2 * (C * γC ^ e * ((Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
      ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i)))
      ≤ 2 *
        (C * S ^ e * ((Cpl * (S ^ j' * N ^ ((1 - 2 * b) * j')) * (KU * S * N ^ (-(1 : ℝ) - m0)) *
          ((S * L) ^ j' * N ^ (2 * b * j'))) *
          (((m : ℝ) + 1) * N ^ m))) := by
        gcongr
    _ = (2 * C * Cpl * ((m : ℝ) + 1) * KU) * (S ^ j' * (S * L) ^ j' * S * S ^ e) *
          (N ^ ((1 - 2 * b) * j') * N ^ (2 * b * j') * N ^ (-(1 : ℝ) - m0) * N ^ m) := by ring
    _ = _ := by rw [hpow, hSj]; ring

/-- Arithmetic for the vorticity part of the insertion force: when `j' + m = m₀`, `b ≤ 1/80`,
`Mb ≥ 1`, `ν ≤ S N^(2b)` and the amplitude is `U ≤ KU S N N^(-1-m₀)`, the velocity bound of the time
rows of one packet is at most a constant times `S^(e+2j'+Mb+2) L^j' N^(-1)`. -/
theorem time_rates_force_ends_aux_arithOm (N L S b Φ₁ Θ ν U γC C Cpl KU : ℝ) (e j' m m0 Mb : ℕ)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hS : 1 ≤ S) (hC : 0 ≤ C) (hCpl : 0 ≤ Cpl) (hU0 : 0 ≤ U) (hΘ0 : 0 ≤ Θ)
    (hν0 : 0 ≤ ν) (hγC0 : 0 ≤ γC) (hΦ₁ : 0 ≤ Φ₁)
    (hKU : 0 ≤ KU) (hb : b ≤ 1 / 80) (hMb : 1 ≤ Mb) (hjm : j' + m = m0)
    (h1 : 1 + N * Φ₁ ≤ S * N ^ (1 - 2 * b)) (h2 : Θ ≤ S * L * N ^ (2 * b))
    (h3 : ν ≤ S * N ^ (2 * b)) (h4 : U ≤ KU * S * N * N ^ (-(1 : ℝ) - m0))
    (h5 : γC ≤ S) :
    2 * (C * γC ^ e * (Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
      (N ^ m / N + (2 * N) ^ m * (ν / N) ^ (Mb + 1))) ≤
      (2 * C * Cpl * (1 + 2 ^ m) * KU) * S ^ (e + 2 * j' + Mb + 2) * L ^ j' * N ^ (-(1 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hA : (1 + N * Φ₁) ^ j' ≤ S ^ j' * N ^ ((1 - 2 * b) * j') := by
    rw [Real.rpow_mul_natCast hN0.le, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 j'
  have hB : Θ ^ j' ≤ (S * L) ^ j' * N ^ (2 * b * j') := by
    rw [Real.rpow_mul_natCast hN0.le, ← mul_pow]; exact pow_le_pow_left₀ hΘ0 h2 j'
  have hE : γC ^ e ≤ S ^ e := pow_le_pow_left₀ hγC0 h5 e
  have hνN : ν / N ≤ S * N ^ (2 * b - 1) := by
    rw [div_le_iff₀ hN0, show S * N ^ (2 * b - 1) * N =
        S * (N ^ (2 * b - 1) * N ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hN0, show 2 * b - 1 + 1 = 2 * b by ring]
    exact h3
  have htail : (ν / N) ^ (Mb + 1) ≤ S ^ (Mb + 1) * N⁻¹ := by
    have h0 : 0 ≤ ν / N := div_nonneg hν0 hN0.le
    calc (ν / N) ^ (Mb + 1) ≤ (S * N ^ (2 * b - 1)) ^ (Mb + 1) := pow_le_pow_left₀ h0 hνN _
      _ = S ^ (Mb + 1) * N ^ ((2 * b - 1) * (Mb + 1 : ℕ)) := by
        rw [mul_pow, Real.rpow_mul_natCast hN0.le]
      _ ≤ S ^ (Mb + 1) * N ^ (-(1 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN
          have hMb' : (2 : ℝ) ≤ (Mb + 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ Mb + 1)
          nlinarith
      _ = S ^ (Mb + 1) * N⁻¹ := by rw [Real.rpow_neg_one]
  have hbr : N ^ m / N + (2 * N) ^ m * (ν / N) ^ (Mb + 1) ≤
      (1 + 2 ^ m * S ^ (Mb + 1)) * (N ^ m * N⁻¹) := by
    rw [div_eq_mul_inv, mul_pow]
    have : 2 ^ m * N ^ m * (ν / N) ^ (Mb + 1) ≤ 2 ^ m * N ^ m * (S ^ (Mb + 1) * N⁻¹) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    nlinarith [this]
  have hpow : N ^ ((1 - 2 * b) * j') * N ^ (2 * b * j') * (N * N ^ (-(1 : ℝ) - m0)) *
      (N ^ m * N⁻¹) =
      N ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_natCast N m, ← Real.rpow_neg_one, ← Real.rpow_one N]
    simp only [← Real.rpow_add hN0, Real.rpow_one]
    rw [show N * N ^ (-(1 : ℝ) - m0) = N ^ (1 : ℝ) * N ^ (-(1 : ℝ) - m0) by rw [Real.rpow_one],
        ← Real.rpow_add hN0, ← Real.rpow_add hN0,
      ← Real.rpow_add hN0]
    congr 1
    have : (m0 : ℝ) = j' + m := by rw [← hjm]; push_cast; ring
    rw [this]; ring
  have hSj : S ^ e * (S ^ j' * (S * L) ^ j' * S) * S ^ (Mb + 1) =
      S ^ (e + 2 * j' + Mb + 2) * L ^ j' := by rw [mul_pow]; ring
  have hbig : 1 + 2 ^ m * S ^ (Mb + 1) ≤ (1 + 2 ^ m) * S ^ (Mb + 1) := by
    have : (1 : ℝ) ≤ S ^ (Mb + 1) := one_le_pow₀ hS
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
  calc 2 * (C * γC ^ e * (Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
      (N ^ m / N + (2 * N) ^ m * (ν / N) ^ (Mb + 1)))
      ≤ 2 *
        (C * S ^ e * (Cpl * (S ^ j' * N ^ ((1 - 2 * b) * j')) * (KU * S * N * N ^ (-(1 : ℝ) - m0)) *
          ((S * L) ^ j' * N ^ (2 * b * j'))) *
          ((1 + 2 ^ m * S ^ (Mb + 1)) * (N ^ m * N⁻¹))) := by
        gcongr
    _ = 2 * C * Cpl * KU * (1 + 2 ^ m * S ^ (Mb + 1)) * (S ^ e * (S ^ j' * (S * L) ^ j' * S)) *
          (N ^ ((1 - 2 * b) * j') * N ^ (2 * b * j') *
            (N * N ^ (-(1 : ℝ) - m0)) * (N ^ m * N⁻¹)) := by ring
    _ ≤ 2 * C * Cpl * KU * ((1 + 2 ^ m) * S ^ (Mb + 1)) * (S ^ e * (S ^ j' * (S * L) ^ j' * S)) *
          (N ^ ((1 - 2 * b) * j') * N ^ (2 * b * j') *
            (N * N ^ (-(1 : ℝ) - m0)) * (N ^ m * N⁻¹)) := by
        gcongr
    _ = (2 * C * Cpl * (1 + 2 ^ m) * KU) * (S ^ e * (S ^ j' * (S * L) ^ j' * S) * S ^ (Mb + 1)) *
          (N ^ ((1 - 2 * b) * j') * N ^ (2 * b * j') *
            (N * N ^ (-(1 : ℝ) - m0)) * (N ^ m * N⁻¹)) := by ring
    _ = _ := by rw [hpow, hSj]; ring

/-- One master constant `S = 64 c₂ (10 + 2R₂) Λb G^4`, with `G` the gauge, dominates every constant
of the insertion force estimate, where `E = 1/ℓ`: it is at least `1`, `G`, `G²` and `γ + CX`, the
phase factor `1 + N · 4γℓ Ξ₀` is at most `S N ℓ`, the time rates are at most `S L E`, and the space
scales `2γE`, `P` and `1/(γℓ)` are at most `2GE ≤ S E`. -/
theorem time_rates_force_ends_aux_master (N L G Λb c₂ R₂ r₂ γ CX Np σ P ℓ E Ξ₀ : ℝ)
    (hL : 1 ≤ L) (hG : 1 ≤ G) (hΛb : 1 ≤ Λb) (hc₂ : 1 ≤ c₂) (hR₂ : 1 ≤ R₂) (hr₂R : r₂ ≤ R₂)
    (hγ : 1 ≤ γ) (hγG : γ ≤ G) (hCXG : CX ≤ G) (hNpG : Np ≤ G) (hσG : σ ≤ G)
    (hP1 : 1 ≤ P) (hPG : P ≤ G) (hP2 : P ^ 2 ≤ L) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hE1 : 1 ≤ E)
    (hℓE : ℓ * E = 1) (hNℓ : 1 ≤ N * ℓ)
    (hΞ₀ : Ξ₀ = c₂ * (1 + |G ^ 2|)) :
    1 ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 ∧ G ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 ∧
    G * G ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 ∧
    γ + CX ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 ∧ 0 ≤ Ξ₀ ∧
    1 + N * (4 * (γ * ℓ) * Ξ₀) ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 * (N * ℓ) ∧
    max (Np + (L + Λb * L * σ) * γ ^ 2 * (1 + ℓ) * (2 * E)) (r₂ * (L + P ^ 2)) ≤
      64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 * L * E ∧
    max (2 * γ * E) (max P (γ * ℓ)⁻¹) ≤ 2 * G * E ∧
    2 * G * E ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 * E := by
  have hG0 : 0 ≤ G := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hΛ0 : 0 ≤ Λb := by linarith
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG
  have hG3 : 1 ≤ G ^ 3 := one_le_pow₀ hG
  have hG4 : 1 ≤ G ^ 4 := one_le_pow₀ hG
  have hGG4 : G ≤ G ^ 4 := by
    calc G = G * 1 := by ring
      _ ≤ G * G ^ 3 := mul_le_mul_of_nonneg_left hG3 hG0
      _ = G ^ 4 := by ring
  have hG3G4 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
  have hG2G4 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hcoefc : 640 * c₂ ≤ 64 * c₂ * (10 + 2 * R₂) := by
    have : 64 * c₂ * 10 ≤ 64 * c₂ * (10 + 2 * R₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hcoef : 640 ≤ 64 * c₂ * (10 + 2 * R₂) := le_trans (by linarith) hcoefc
  have hcoefR : 128 * R₂ ≤ 64 * c₂ * (10 + 2 * R₂) := by
    have h1 : 64 * 1 * (2 * R₂) ≤ 64 * c₂ * (10 + 2 * R₂) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc₂ (by norm_num)) (by linarith) (by positivity)
          (by positivity)
    linarith
  have hΛG4 : 1 ≤ Λb * G ^ 4 := one_le_mul_of_one_le_of_one_le hΛb hG4
  have hS1 : 640 * c₂ * G ^ 4 ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by
    calc 640 * c₂ * G ^ 4 = (640 * c₂) * 1 * G ^ 4 := by ring
      _ ≤ (64 * c₂ * (10 + 2 * R₂)) * Λb * G ^ 4 := by gcongr
  have hS2 : 640 * Λb * G ^ 4 ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by
    calc 640 * Λb * G ^ 4 = 640 * (Λb * G ^ 4) := by ring
      _ ≤ (64 * c₂ * (10 + 2 * R₂)) * (Λb * G ^ 4) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hS3 : 128 * R₂ ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by
    calc 128 * R₂ = (128 * R₂) * 1 := by ring
      _ ≤ (64 * c₂ * (10 + 2 * R₂)) * (Λb * G ^ 4) :=
        mul_le_mul hcoefR hΛG4 zero_le_one (by positivity)
      _ = _ := by ring
  have hG40 : 0 ≤ G ^ 4 := by positivity
  have hS640 : 640 * G ^ 4 ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by
    have : 640 * 1 * G ^ 4 ≤ 640 * c₂ * G ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₂ (by norm_num)) hG40
    linarith
  have hΞ : 0 ≤ Ξ₀ := by rw [hΞ₀]; positivity
  have hΞb : Ξ₀ ≤ 2 * c₂ * G ^ 2 := by
    rw [hΞ₀, abs_of_nonneg (by positivity)]
    have : c₂ * 1 ≤ c₂ * G ^ 2 := mul_le_mul_of_nonneg_left hG2 hc₂0
    linarith
  have h640 : (1 : ℝ) ≤ 640 * G ^ 4 := by linarith
  have hS1' : 1 ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := h640.trans hS640
  have hGS : G ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by linarith
  have h2GS : 2 * G ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by linarith
  have hGGS : G * G ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by rw [← pow_two]; linarith
  have hγCX : γ + CX ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by linarith
  refine ⟨hS1', hGS, hGGS, hγCX, hΞ, ?_, ?_, ?_, mul_le_mul_of_nonneg_right h2GS hE0⟩
  · have h9 : 1 + 8 * c₂ * G ^ 3 ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by
      have hcG34 : c₂ * G ^ 3 ≤ c₂ * G ^ 4 := mul_le_mul_of_nonneg_left hG3G4 (by linarith)
      linarith
    calc 1 + N * (4 * (γ * ℓ) * Ξ₀) = 1 + 4 * γ * Ξ₀ * (N * ℓ) := by ring
      _ ≤ N * ℓ + 4 * G * (2 * c₂ * G ^ 2) * (N * ℓ) := by
          apply add_le_add hNℓ
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul (by linarith) hΞb hΞ (by positivity)
      _ = (1 + 8 * c₂ * G ^ 3) * (N * ℓ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h9 (by linarith)
  · refine max_le ?_ ?_
    · have hL' : L + Λb * L * σ ≤ 2 * Λb * G * L := by
        have h1 : Λb * L * σ ≤ Λb * L * G := mul_le_mul_of_nonneg_left hσG (by positivity)
        have h2 : L ≤ Λb * G * L := by
          calc L = 1 * 1 * L := by ring
            _ ≤ Λb * G * L := by gcongr
        linarith
      have hγ2 : γ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) hγG 2
      have hterm : (L + Λb * L * σ) * γ ^ 2 * (1 + ℓ) * (2 * E) ≤
          (2 * Λb * G * L) * G ^ 2 * 2 * (2 * E) :=
        mul_le_mul (mul_le_mul (mul_le_mul hL' hγ2 (by positivity) (by positivity)) (by linarith)
          (by linarith) (by positivity))
          le_rfl (by positivity) (by positivity)
      have hNp' : Np ≤ Λb * G ^ 3 * L * E := by
        calc Np ≤ G := hNpG
          _ = 1 * G * 1 * 1 := by ring
          _ ≤ Λb * G ^ 3 * L * E := by
              gcongr
              calc G = G ^ 1 := (pow_one G).symm
                _ ≤ G ^ 3 := pow_le_pow_right₀ hG (by norm_num)
      have h9 : 9 * Λb * G ^ 3 ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by
        have hΛ34 : Λb * G ^ 3 ≤ Λb * G ^ 4 := mul_le_mul_of_nonneg_left hG3G4 hΛ0
        linarith
      calc Np + (L + Λb * L * σ) * γ ^ 2 * (1 + ℓ) * (2 * E)
          ≤ Λb * G ^ 3 * L * E + (2 * Λb * G * L) * G ^ 2 * 2 * (2 * E) := add_le_add hNp' hterm
        _ = (9 * Λb * G ^ 3) * (L * E) := by ring
        _ ≤ (64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4) * (L * E) :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = _ := by ring
    · have h2R : 2 * R₂ ≤ 64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4 := by linarith
      calc r₂ * (L + P ^ 2) ≤ R₂ * (L + L) := mul_le_mul hr₂R (by linarith)
            (by positivity) (by linarith)
        _ = (2 * R₂) * L * 1 := by ring
        _ ≤ (64 * c₂ * (10 + 2 * R₂) * Λb * G ^ 4) * L * E :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2R hL0) hE1 zero_le_one (by positivity)
  · have hinv : (γ * ℓ)⁻¹ = γ⁻¹ * E := by grind
    refine max_le (mul_le_mul_of_nonneg_right (by linarith) hE0) (max_le ?_ ?_)
    · calc P ≤ G := hPG
        _ = 1 * G * 1 := by ring
        _ ≤ 2 * G * E := by gcongr; norm_num
    · rw [hinv]
      calc γ⁻¹ * E ≤ 1 * E := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hγ) hE0
        _ ≤ 2 * G * E := by gcongr; linarith

end Layer
end BoussinesqBlowup
