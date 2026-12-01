/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Layer.TimeRates.Force.Total
import CAS.CEGA
import EulerBlowup.Layer.TimeRates.Transport.Smoothness

/-!
# Time rows of the torque remainder terms

Time rows of products and sums of fields, supported in the support of a factor
(`time_rates_force_good_rem_ring_s_pot_6_aux_prodField`,
`time_rates_force_good_rem_ring_s_pot_6_aux_sumField`), give the time rows of the third and fourth
terms of the torque remainder (`time_rates_force_good_rem_ring_s_pot_6_aux_T3term`,
`time_rates_force_good_rem_ring_s_pot_6_aux_T4term`). The arithmetic lemmas that follow glue the
remainder time rows into `L ^ j' N ^ (-1/4) / 8`
(`time_rates_force_good_rem_ring_s_pot_6_aux_glue`), using `k + 1 - 2β M ≤ -2 - 4β`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Time rows of `∂_z (A B)`, supported in the support of `A`:
`2 ^ (m + 2) (∑ binom(i, i2) GA i2 GB (i - i2)) Λ Λ ^ n`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_prodField {tIn τ : ℝ} (hab : tIn < τ)
    (A Bf : ℝ → R2 → ℝ)
    (hA : Layer.EnvSmooth (Icc tIn τ) A) (hB : Layer.EnvSmooth (Icc tIn τ) Bf) (j' m : ℕ)
    (GA GB : ℕ → ℝ)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hGA : ∀ i, 0 ≤ GA i) (hGB : ∀ i, 0 ≤ GB i) {t : ℝ} (ht : t ∈ Icc tIn τ)
    (hAr : ∀ i ≤ j', ∀ n ≤ m + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GA i * Λ ^ n))
    (hBr : ∀ i ≤ j', ∀ n ≤ m + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GB i * Λ ^ n)) :
    Layer.EnvSmooth (Icc tIn τ) (fun s y ↦ pd 0 (fun z ↦ A s z * Bf s z) y) ∧
    (∀ s, Function.support (fun y ↦ pd 0 (fun z ↦ A s z * Bf s z) y) ⊆ tsupport (A s)) ∧
    ∀ i ≤ j', ∀ n ≤ m + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i (fun s ↦
        pd 0 (fun z ↦ A s z * Bf s z) y) (Icc tIn τ) t) ≤
        (2 ^ (m + 2) * (∑ i2 ∈ Finset.range (i + 1),
          (i.choose i2 : ℝ) * (GA i2 * GB (i - i2))) * Λ) * Λ ^ n := by
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
  have hAB : Layer.EnvSmooth (Icc tIn τ) (fun s z ↦ A s z * Bf s z) := hA.mul hB
  have hpdS : Layer.EnvSmooth (Icc tIn τ) (fun s y ↦ pd 0 (fun z ↦ A s z * Bf s z) y) :=
    (Kit.iterPartial_slice_contDiffOn (fun s z ↦ A s z * Bf s z) tIn τ hAB [0]).1
  refine ⟨hpdS, fun s y hy ↦ ?_, ?_⟩
  · have h1 : y ∈ tsupport (iteratedPartialDeriv [0] (fun z ↦ A s z * Bf s z)) := subset_closure hy
    exact (tsupport_mul_subset_left (f := A s) (g := Bf s))
        ((tsupport_iteratedPartialDeriv_subset [0] _) h1)
  intro i hi n hn
  have hArp : ∀ i2 ≤ j', ∀ v : List (Fin 2), v.length ≤ m + 2 → ∀ y ∈ (univ : Set R2),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i2 (fun s ↦ A s y) (Icc tIn τ) t) y| ≤
          GA i2 * Λ ^ v.length := by
    intro i2 hi2 v hv y _
    have h := hAr i2 hi2 v.length hv
    rw [← Analysis.cnormOn_univ] at h
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (by have := hGA i2; positivity) h v
        le_rfl y (mem_univ _)
  have hBrp : ∀ i2 ≤ j', ∀ v : List (Fin 2), v.length ≤ m + 2 → ∀ y ∈ (univ : Set R2),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Bf s y) (Icc tIn τ) t) y| ≤
          GB i2 * Λ ^ v.length := by
    intro i2 hi2 v hv y _
    have h := hBr i2 hi2 v.length hv
    rw [← Analysis.cnormOn_univ] at h
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (by have := hGB i2; positivity) h v
        le_rfl y (mem_univ _)
  have hprod := time_rates_force_good_transport_ring_s_asm_1_aux_prodRows hab A Bf hA hB j' (m + 2)
      univ GA GB Λ hΛ hGA hGB ht hArp hBrp
  have hcomm :
      (fun y ↦ iteratedDerivWithin i (fun s ↦ pd 0 (fun z ↦ A s z * Bf s z) y) (Icc tIn τ) t) =
      iteratedPartialDeriv [0] (fun y ↦
        iteratedDerivWithin i (fun s ↦ A s y * Bf s y) (Icc tIn τ) t) := by
    funext y
    exact Layer.timeRows_Xt_aux_comm hab [0] (fun s z ↦ A s z * Bf s z) hAB i t ht y
  rw [hcomm]
  set K : ℝ := 2 ^ (m + 2) * ∑ i2 ∈ Finset.range (i + 1),
      (i.choose i2 : ℝ) * (GA i2 * GB (i - i2)) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦ by
      have := hGA i2; have := hGB (i - i2); positivity)
  refine Analysis.cn_le_of_forall_le (by positivity) fun w hw y ↦ ?_
  rw [← Analysis.iterPartial_append]
  have h := hprod i hi (w ++ [0]) (by simp; omega) y (mem_univ _)
  refine h.trans ?_
  rw [← hK]
  have hlen : (w ++ [0]).length = w.length + 1 := by simp
  rw [hlen]
  have hp : Λ ^ (w.length + 1) ≤ Λ * Λ ^ n := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hw) hΛ0
  calc K * Λ ^ (w.length + 1) ≤ K * (Λ * Λ ^ n) := mul_le_mul_of_nonneg_left hp hK0
    _ = K * Λ * Λ ^ n := by ring

/-- Time rows of `A B`, supported in the support of `B`:
`2 ^ (m + 1) ∑ binom(i, i2) GA i2 GB (i - i2) Λ ^ n`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_prodField0 {tIn τ : ℝ} (hab : tIn < τ)
    (A Bf : ℝ → R2 → ℝ)
    (hA : Layer.EnvSmooth (Icc tIn τ) A) (hB : Layer.EnvSmooth (Icc tIn τ) Bf) (j' m : ℕ)
    (GA GB : ℕ → ℝ)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hGA : ∀ i, 0 ≤ GA i) (hGB : ∀ i, 0 ≤ GB i) {t : ℝ} (ht : t ∈ Icc tIn τ)
    (hAr : ∀ i ≤ j', ∀ n ≤ m + 1,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GA i * Λ ^ n))
    (hBr : ∀ i ≤ j', ∀ n ≤ m + 1,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GB i * Λ ^ n)) :
    Layer.EnvSmooth (Icc tIn τ) (fun s y ↦ A s y * Bf s y) ∧
    (∀ s, Function.support (fun y ↦ A s y * Bf s y) ⊆ tsupport (A s)) ∧
    (∀ s, Function.support (fun y ↦ A s y * Bf s y) ⊆ tsupport (Bf s)) ∧
    ∀ i ≤ j', ∀ n ≤ m + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y * Bf s y) (Icc tIn τ) t) ≤
        (2 ^ (m + 1) * ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (GA i2 * GB (i - i2))) *
          Λ ^ n := by
  have hAB : Layer.EnvSmooth (Icc tIn τ) (fun s z ↦ A s z * Bf s z) := hA.mul hB
  refine ⟨hAB, fun s y hy ↦ subset_closure (Function.support_mul_subset_left _ _ hy),
    fun s y hy ↦ subset_closure (Function.support_mul_subset_right _ _ hy), ?_⟩
  intro i hi n hn
  have hArp : ∀ i2 ≤ j', ∀ v : List (Fin 2), v.length ≤ m + 1 → ∀ y ∈ (univ : Set R2),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i2 (fun s ↦ A s y) (Icc tIn τ) t) y| ≤
          GA i2 * Λ ^ v.length := by
    intro i2 hi2 v hv y _
    have h := hAr i2 hi2 v.length hv
    rw [← Analysis.cnormOn_univ] at h
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (by have := hGA i2; positivity) h v
        le_rfl y (mem_univ _)
  have hBrp : ∀ i2 ≤ j', ∀ v : List (Fin 2), v.length ≤ m + 1 → ∀ y ∈ (univ : Set R2),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Bf s y) (Icc tIn τ) t) y| ≤
          GB i2 * Λ ^ v.length := by
    intro i2 hi2 v hv y _
    have h := hBr i2 hi2 v.length hv
    rw [← Analysis.cnormOn_univ] at h
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (by have := hGB i2; positivity) h v
        le_rfl y (mem_univ _)
  have hprod := time_rates_force_good_transport_ring_s_asm_1_aux_prodRows hab A Bf hA hB j' (m + 1)
      univ GA GB Λ hΛ hGA hGB ht hArp hBrp
  set K : ℝ := 2 ^ (m + 1) * ∑ i2 ∈ Finset.range (i + 1),
      (i.choose i2 : ℝ) * (GA i2 * GB (i - i2)) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦ by
      have := hGA i2; have := hGB (i - i2); positivity)
  refine Analysis.cn_le_of_forall_le (by positivity) fun w hw y ↦ ?_
  refine (hprod i hi w (by omega) y (mem_univ _)).trans ?_
  rw [← hK]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hw) hK0

/-- Time rows of a sum of two fields: `(GA i + GB i) Λ ^ n`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_sumField {tIn τ : ℝ} (hab : tIn < τ)
    (A Bf : ℝ → R2 → ℝ)
    (hA : Layer.EnvSmooth (Icc tIn τ) A) (hB : Layer.EnvSmooth (Icc tIn τ) Bf) (j' mm : ℕ)
    (GA GB : ℕ → ℝ) (Λ : ℝ)
    (hGA : ∀ i, 0 ≤ GA i) (hGB : ∀ i, 0 ≤ GB i) (hΛ0 : 0 ≤ Λ) {t : ℝ} (ht : t ∈ Icc tIn τ)
    (hAr : ∀ i ≤ j', ∀ n ≤ mm,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GA i * Λ ^ n))
    (hBr : ∀ i ≤ j', ∀ n ≤ mm,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GB i * Λ ^ n)) :
    Layer.EnvSmooth (Icc tIn τ) (fun s y ↦ A s y + Bf s y) ∧
    ∀ i ≤ j', ∀ n ≤ mm,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y + Bf s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal ((GA i + GB i) * Λ ^ n) := by
  have hU := uniqueDiffOn_Icc hab
  refine ⟨hA.add hB, fun i hi n hn ↦ ?_⟩
  have e : (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y + Bf s y) (Icc tIn τ) t) =
      fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t +
        iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t := by
    funext y
    exact iteratedDerivWithin_add ht hU
        (((Layer.timeRows_mul_fun_aux_tslice hab A hA y) t ht).of_le (by exact_mod_cast le_top))
      (((Layer.timeRows_mul_fun_aux_tslice hab Bf hB y) t ht).of_le (by exact_mod_cast le_top))
  rw [e]
  have hAs : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab A hA i t ht
  have hBs : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab Bf hB i t ht
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_add (hAs.of_le (by exact_mod_cast le_top))
      (hBs.of_le (by exact_mod_cast le_top)) w le_rfl]
  have h1 := hAr i hi n hn; have h2 := hBr i hi n hn
  rw [← Analysis.cnormOn_univ] at h1 h2
  have h1' := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
      (by have := hGA i; positivity) h1 w
      hw x (mem_univ _)
  have h2' := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
      (by have := hGB i; positivity) h2 w
      hw x (mem_univ _)
  calc |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) x +
        iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) x|
      ≤ GA i * Λ ^ n + GB i * Λ ^ n := (abs_add_le _ _).trans (add_le_add h1' h2')
    _ = (GA i + GB i) * Λ ^ n := by ring

/-- Time rows with rate `μ` pass to any larger rate `Λ`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_regrade {F : ℝ → R2 → ℝ} {tIn τ t : ℝ}
    {j' mm : ℕ} {GA : ℕ → ℝ} {μ Λ : ℝ}
    (hGA : ∀ i, 0 ≤ GA i) (hμ0 : 0 ≤ μ) (hμ : μ ≤ Λ)
    (hr : ∀ i ≤ j', ∀ n ≤ mm,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ F s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GA i * μ ^ n)) :
    ∀ i ≤ j', ∀ n ≤ mm,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ F s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (GA i * Λ ^ n) :=
  fun i hi n hn ↦ (hr i hi n hn).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ0 hμ n) (hGA i)))

/-- Time rows of the fourth term of the torque remainder. -/
theorem time_rates_force_good_rem_ring_s_pot_6_aux_T4term {tIn τ : ℝ}
    (hab : tIn < τ) (m j' : ℕ)
    (c : ℝ → R2 → ℝ) (hc : Layer.EnvSmooth (Icc tIn τ) c) (KT : ℕ → ℝ) (hKT0 : ∀ i, 0 ≤ KT i)
    (A Bf : ℝ → R2 → ℝ) (hA : Layer.EnvSmooth (Icc tIn τ) A) (hB : Layer.EnvSmooth (Icc tIn τ) Bf)
    (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : 4 * ℓ₀ ≤ 1)
    (hAsupp : ∀ s ∈ Icc tIn τ, tsupport (A s) ⊆ Metric.ball (0 : R2) ℓ₀)
    (GA GB : ℕ → ℝ) (hGA : ∀ i, 0 ≤ GA i) (hGB : ∀ i, 0 ≤ GB i) (μ Λ : ℝ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ Λ)
    (hΛ : (2 * (2 * ℓ₀))⁻¹ ≤ Λ) {t : ℝ} (ht : t ∈ Icc tIn τ)
    (hcb : ∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * (2 * ℓ₀)),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i1 (fun s ↦ c s y) (Icc tIn τ) t) y| ≤
        KT i1 * ((2 * (2 * ℓ₀))⁻¹) ^ v.length)
    (hAr : ∀ i ≤ j', ∀ n ≤ m + 1,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) ≤
          ENNReal.ofReal (GA i * μ ^ n))
    (hBr : ∀ i ≤ j', ∀ n ≤ m + 1,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) ≤
          ENNReal.ofReal (GB i * Λ ^ n)) :
    Layer.EnvSmooth (Icc tIn τ) (fun s y ↦ c s y * (A s y * Bf s y)) ∧
    Analysis.cnorm m (fun x ↦
          iteratedDerivWithin j' (fun s ↦ c s x * (A s x * Bf s x)) (Icc tIn τ) t) ≤
      ENNReal.ofReal (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
        (2 * (2 ^ m * KT n1 * (((m : ℝ) + 1) *
          ((2 ^ (m + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1),
            ((j' - n1).choose i2 : ℝ) * (GA i2 * GB (j' - n1 - i2))) *
            Λ ^ (m + 1)))))) := by
  have h4 : 1 ≤ (2 * (2 * ℓ₀))⁻¹ := (one_le_inv₀ (by positivity)).mpr (by linarith)
  have hΛ1 : 1 ≤ Λ := h4.trans hΛ
  have hAr' := time_rates_force_good_rem_ring_s_pot_6_aux_regrade hGA hμ0 hμ hAr
  obtain ⟨hFs, hsuppA, -, hcn⟩ :=
    time_rates_force_good_rem_ring_s_pot_6_aux_prodField0 hab A Bf hA hB j' m GA GB Λ hΛ1
    hGA hGB ht hAr' hBr
  have hFrsupp : ∀ s ∈ Icc tIn τ, Function.support (fun y ↦ A s y * Bf s y) ⊆
      Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hsuppA s).trans (hAsupp s hs)
  set Gz : ℕ → ℝ := fun i ↦ 2 ^ (m + 1) * ∑ i2 ∈ Finset.range (i + 1),
      (i.choose i2 : ℝ) * (GA i2 * GB (i - i2)) with hGz
  have hGz0 : ∀ i, 0 ≤ Gz i := fun i ↦ by
    rw [hGz]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦ by
      have := hGA i2; have := hGB (i - i2); positivity)
  have hR := time_rates_force_good_transport_ring_s_asm_1_aux_remTerm hab m j' c hc KT hKT0
      (fun s y ↦ A s y * Bf s y) hFs ℓ₀ hℓ₀ hℓ
    hFrsupp Gz Λ hGz0 hΛ ht hcb hcn
  exact ⟨hc.mul hFs, hR.2⟩

/-- Time rows of the third term of the torque remainder. -/
theorem time_rates_force_good_rem_ring_s_pot_6_aux_T3term {tIn τ : ℝ}
    (hab : tIn < τ) (m j' : ℕ)
    (c : ℝ → R2 → ℝ) (hc : Layer.EnvSmooth (Icc tIn τ) c) (KT : ℕ → ℝ) (hKT0 : ∀ i, 0 ≤ KT i)
    (A B1 B2 : ℝ → R2 → ℝ) (hA : Layer.EnvSmooth (Icc tIn τ) A)
    (hB1 : Layer.EnvSmooth (Icc tIn τ) B1)
    (hB2 : Layer.EnvSmooth (Icc tIn τ) B2)
    (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : 4 * ℓ₀ ≤ 1)
    (hAsupp : ∀ s ∈ Icc tIn τ, tsupport (A s) ⊆ Metric.ball (0 : R2) ℓ₀)
    (GA GB1 GB2 : ℕ → ℝ) (hGA : ∀ i, 0 ≤ GA i) (hGB1 : ∀ i, 0 ≤ GB1 i)
    (hGB2 : ∀ i, 0 ≤ GB2 i) (Λ : ℝ)
    (hΛ : (2 * (2 * ℓ₀))⁻¹ ≤ Λ) {t : ℝ} (ht : t ∈ Icc tIn τ)
    (hcb : ∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * (2 * ℓ₀)),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i1 (fun s ↦ c s y) (Icc tIn τ) t) y| ≤
        KT i1 * ((2 * (2 * ℓ₀))⁻¹) ^ v.length)
    (hAr : ∀ i ≤ j', ∀ n ≤ m + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) ≤
          ENNReal.ofReal (GA i * Λ ^ n))
    (hB1r : ∀ i ≤ j', ∀ n ≤ m + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ B1 s y) (Icc tIn τ) t) ≤
          ENNReal.ofReal (GB1 i * Λ ^ n))
    (hB2r : ∀ i ≤ j', ∀ n ≤ m + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ B2 s y) (Icc tIn τ) t) ≤
          ENNReal.ofReal (GB2 i * Λ ^ n)) :
    Layer.EnvSmooth (Icc tIn τ) (fun s y ↦ c s y * pd 0 (fun z ↦ A s z * (B1 s z + B2 s z)) y) ∧
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦
          c s x * pd 0 (fun z ↦ A s z * (B1 s z + B2 s z)) x) (Icc tIn τ) t) ≤
      ENNReal.ofReal (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
        (2 * (2 ^ m * KT n1 * (((m : ℝ) + 1) *
          ((2 ^ (m + 2) * (∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
              (GA i2 * (GB1 (j' - n1 - i2) + GB2 (j' - n1 - i2)))) * Λ) * Λ ^ (m + 1)))))) := by
  have h4 : 1 ≤ (2 * (2 * ℓ₀))⁻¹ := (one_le_inv₀ (by positivity)).mpr (by linarith)
  have hΛ1 : 1 ≤ Λ := h4.trans hΛ
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  obtain ⟨hBs, hBr⟩ := time_rates_force_good_rem_ring_s_pot_6_aux_sumField hab B1 B2 hB1 hB2 j'
      (m + 2) GB1 GB2 Λ hGB1 hGB2 hΛ0 ht hB1r hB2r
  obtain ⟨hFs, hsuppA, hcn⟩ :=
    time_rates_force_good_rem_ring_s_pot_6_aux_prodField hab A
        (fun s y ↦ B1 s y + B2 s y) hA hBs j' m
    GA (fun i ↦ GB1 i + GB2 i) Λ hΛ1 hGA (fun i ↦ add_nonneg (hGB1 i) (hGB2 i)) ht hAr hBr
  have hFrsupp : ∀ s ∈ Icc tIn τ,
      Function.support (fun y ↦ pd 0 (fun z ↦ A s z * (B1 s z + B2 s z)) y) ⊆
      Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hsuppA s).trans (hAsupp s hs)
  set Gz : ℕ → ℝ := fun i ↦ (2 ^ (m + 2) * (∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) *
    (GA i2 * (GB1 (i - i2) + GB2 (i - i2)))) * Λ) with hGz
  have hGz0 : ∀ i, 0 ≤ Gz i := fun i ↦ by
    rw [hGz]
    refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦ ?_)) hΛ0
    have := hGA i2; have := hGB1 (i - i2); have := hGB2 (i - i2); positivity
  have hR := time_rates_force_good_transport_ring_s_asm_1_aux_remTerm hab m j' c hc KT hKT0
      _ hFs ℓ₀ hℓ₀ hℓ
    hFrsupp Gz Λ hGz0 hΛ ht hcb hcn
  exact ⟨hc.mul hFs, hR.2⟩

/-- Binomial convolution of two geometric rows: `2 ^ i X0 Y0 ρ ^ i`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_conv2 (i : ℕ) (X Y : ℕ → ℝ)
    (X0 Y0 ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX00 : 0 ≤ X0) (hYn : ∀ a, 0 ≤ Y a)
    (hX : ∀ a ≤ i, X a ≤ X0 * ρ ^ a) (hY : ∀ a ≤ i, Y a ≤ Y0 * ρ ^ a) :
    ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (X i2 * Y (i - i2)) ≤
      2 ^ i * X0 * Y0 * ρ ^ i := by
  have hterm : ∀ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (X i2 * Y (i - i2)) ≤
      (i.choose i2 : ℝ) * (X0 * Y0 * ρ ^ i) := by
    intro i2 hi2
    have h2 : i2 ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc X i2 * Y (i - i2) ≤ (X0 * ρ ^ i2) * (Y0 * ρ ^ (i - i2)) :=
          mul_le_mul (hX i2 h2) (hY (i - i2) (Nat.sub_le _ _)) (hYn _) (by positivity)
      _ = X0 * Y0 * (ρ ^ i2 * ρ ^ (i - i2)) := by ring
      _ = X0 * Y0 * ρ ^ i := by rw [← pow_add, Nat.add_sub_cancel' h2]
  calc ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (X i2 * Y (i - i2))
      ≤ ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (X0 * Y0 * ρ ^ i) :=
        Finset.sum_le_sum hterm
    _ = (∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ)) * (X0 * Y0 * ρ ^ i) := by
      rw [Finset.sum_mul]
    _ = 2 ^ i * X0 * Y0 * ρ ^ i := by
        rw [show (∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ)) =
            2 ^ i by exact_mod_cast Nat.sum_range_choose i]; ring

/-- Final absorption of the remainder time rows into `L ^ j' N ^ (-1/4) / 8`, using
`k + 1 - 2β M ≤ -2 - 4β`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_finR (k j' Mβ : ℕ)
    (N lg L β CONST EXP : ℝ) (hN : 1 ≤ N)
    (hL : 1 ≤ L) (hβ0 : 0 < β) (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β)
    (habs : 8 * CONST * lg ^ EXP ≤ N ^ (3 / 4 : ℝ)) :
    CONST * lg ^ EXP * L ^ j' * N ^ (k + 1) * N ^ (1 + 2 * β) * (N ^ (-(2 * β))) ^ (Mβ + 1) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 8 := by
  have hNpos : 0 < N := by linarith
  have hNpow : N ^ (k + 1) * N ^ (1 + 2 * β) * (N ^ (-(2 * β))) ^ (Mβ + 1) ≤ N ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast N (k + 1), ← Real.rpow_natCast (N ^ (-(2 * β))) (Mβ + 1),
        ← Real.rpow_mul hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN
    push_cast
    nlinarith [hexpo, hβ0]
  have hLj : 0 ≤ L ^ j' := pow_nonneg (by linarith) _
  have h1 : CONST * lg ^ EXP ≤ N ^ (3 / 4 : ℝ) / 8 := by linarith [habs]
  calc CONST * lg ^ EXP * L ^ j' * N ^ (k + 1) * N ^ (1 + 2 * β) * (N ^ (-(2 * β))) ^ (Mβ + 1)
      = (CONST * lg ^ EXP) * L ^ j' *
        (N ^ (k + 1) * N ^ (1 + 2 * β) * (N ^ (-(2 * β))) ^ (Mβ + 1)) := by ring
    _ ≤ (N ^ (3 / 4 : ℝ) / 8) * L ^ j' * N ^ (-1 : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h1 hLj) hNpow (by positivity) (by positivity)
    _ = L ^ j' * (N ^ (3 / 4 : ℝ) * N ^ (-1 : ℝ)) / 8 := by ring
    _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 8 := by rw [← Real.rpow_add hNpos]; norm_num

set_option maxHeartbeats 800000 in
-- 260565 heartbeats: 46 `positivity`, 25 `linarith`, 5 `omega`; 337-line proof, 52-line statement
/-- Core of the gluing of the remainder time rows into `L ^ j' N ^ (-1/4) / 8`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_glueCore (k j' Mβ jp : ℕ) (hj'k : j' ≤ k)
    (hjMβ : jp ≤ Mβ)
    (N lg G L P γ Ckj Crj Crp0 CωS Cbj ν σ E₁ T2 Φ Λ MX Lb1 Cu CKs β : ℝ)
    (Cω Aker Aω Gz GV KTk KTw : ℕ → ℝ) (GzS : ℕ → ℕ → ℝ)
    (hN1 : 1 ≤ N) (hlog1 : 1 ≤ lg) (hGg1 : 1 ≤ G) (hβ0 : 0 < β) (hβ80 : β ≤ 1 / 80)
    (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β) (hL1 : 1 ≤ L) (hP1 : 1 ≤ P) (hγ1 : 1 ≤ γ)
    (hCkj0 : 0 ≤ Ckj) (hCrj0 : 0 ≤ Crj) (hCrp1 : 1 ≤ Crp0) (hCω0 : ∀ i, 0 ≤ Cω i)
    (hCωle : ∀ i ≤ 2 * k + 2, Cω i ≤ CωS) (hCωS0 : 0 ≤ CωS) (hCb0 : 0 ≤ Cbj) (hCu0 : 0 ≤ Cu)
    (hCKs0 : 0 ≤ CKs)
    (hν0 : 0 ≤ ν) (hνG : ν ≤ N * G) (hσ0 : 0 ≤ σ) (hσG : σ ≤ G) (hE0 : 0 ≤ E₁)
    (hE : E₁ ≤ 64 * N ^ (-1 + β))
    (hT2 : T2 = 4 * γ * N ^ (-(2 * β))) (hMX0 : 0 ≤ MX) (hLb1 : Lb1 = 2 ^ jp + 1)
    (hΦdef : Φ = N ^ (1 - 2 * β) * Lb1 * γ * (MX + 1) * (L + P ^ 2))
    (hΛdef : Λ = N * Lb1 * (MX + 1))
    (hAker : ∀ i, Aker i = Cω i * lg ^ Cω i * (L + Cbj * lg ^ Cbj * L * σ) ^ i * E₁ *
      N ^ (2 * β * (i : ℝ)))
    (hAωdef : ∀ i, Aω i = ν * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i))
    (hGzdef : ∀ i2, Gz i2 = Crp0 * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a))
    (hGzSdef : ∀ c i2, GzS c i2 = Crp0 * Lb1 * ∑ a ∈ Finset.range (i2 + 1),
      Φ ^ a * (ν * 2 ^ jp * ((c : ℝ) * Aker (i2 - a))))
    (hGVdef : ∀ i, GV i = Cu * lg ^ Cu * (L + Cbj * lg ^ Cbj * L * σ) ^ i * N ^ (β + i))
    (hKTk : ∀ i1, KTk i1 = Ckj * P ^ (Mβ + 3) * L ^ i1 * T2 ^ (Mβ + 1))
    (hKTw : ∀ i1, KTw i1 = Crj * L ^ i1 * T2 ^ (Mβ + 1))
    (habs : 8 * (CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) *
        (Lb1 * γ * (MX + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k * (Lb1 * (MX + 1)) ^
          (k + 1) * (4 * γ) ^ (Mβ + 1) *
        (Ckj * P ^ (Mβ + 3) * (2 *
          (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))) * (Lb1 * (MX + 1))) +
          Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) *
            (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))) ^ 2 *
              (Lb1 * (MX + 1)) +
            2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) *
              (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS)))))) ≤
        N ^ (3 / 4 : ℝ)) :
    CKs * ((∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTk n1 *
        ((((k - j' : ℕ) : ℝ) + 1) * ((Gz (j' - n1) * Λ) * Λ ^ (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTk n1 *
        ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
        ((((k - j' : ℕ) : ℝ) + 1) *
          (((2 ^ (k - j' + 2) * (∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
          (Gz i2 * (GzS (jp - 1) (j' - n1 - i2) + GzS jp (j' - n1 - i2))))) * Λ) * Λ ^
            (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
        ((((k - j' : ℕ) : ℝ) + 1) *
          ((2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
          (GV i2 * GzS jp (j' - n1 - i2))) * Λ ^ (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
        ((((k - j' : ℕ) : ℝ) + 1) *
          ((2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
          (GV i2 * Gz (j' - n1 - i2))) * Λ ^ (k - j' + 1))))))) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 8 := by
  have hNle0 : 0 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hlog0 : 0 ≤ lg := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hLb1ge : 1 ≤ Lb1 := by
    rw [hLb1]; have : (0 : ℝ) ≤ 2 ^ jp := pow_nonneg zero_le_two jp; linarith
  have hLb10 : 0 ≤ Lb1 := zero_le_one.trans hLb1ge
  have hT20 : 0 ≤ T2 := by rw [hT2]; have := Real.rpow_nonneg hNle0 (-(2 * β)); positivity
  set r₁ : ℝ := 1 + Cbj * lg ^ Cbj * G with hr₁
  set W₀ : ℝ := 64 * 2 ^ Mβ * G * CωS * lg ^ CωS with hW₀
  set q₁ : ℝ := Lb1 * γ * (MX + 1) * (1 + P ^ 2) with hq₁
  set X0 : ℝ := Lb1 * (MX + 1) with hX0
  set Gz0 : ℝ := Crp0 * Lb1 * (((k : ℝ) + 1) * W₀ * N ^ β) with hGz0
  have hW₀0 : 0 ≤ W₀ := by rw [hW₀]; have : 0 ≤ lg ^ CωS := Real.rpow_nonneg hlog0 _; positivity
  have hr₁1 : 1 ≤ r₁ := by rw [hr₁]; have : 0 ≤ Cbj * lg ^ Cbj * G := (by positivity); linarith
  have hq₁0 : 0 ≤ q₁ := by rw [hq₁]; positivity
  have hq₂1 : 1 ≤ q₁ + r₁ := by linarith
  have hq₂0 : 0 ≤ q₁ + r₁ := by linarith
  have hX01 : 1 ≤ X0 := by rw [hX0]; exact one_le_mul_of_one_le_of_one_le hLb1ge (by linarith)
  have hX00 : 0 ≤ X0 := zero_le_one.trans hX01
  have hΛX : Λ = N * X0 := by rw [hΛdef, hX0]; ring
  have hΛle : Λ ≤ N * X0 := le_of_eq hΛX
  have hΛ0 : 0 ≤ Λ := by rw [hΛX]; positivity
  have hNβ0 : 0 ≤ N ^ β := Real.rpow_nonneg hNle0 _
  have hGz00 : 0 ≤ Gz0 := by rw [hGz0]; have := hCrp1; positivity
  set ρ : ℝ := N * L * (q₁ + r₁) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρr : N * L * r₁ ≤ ρ := by
    rw [hρ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hAker0 : ∀ i, 0 ≤ Aker i := fun i ↦ by
    rw [hAker]; have : 0 ≤ lg ^ Cω i := Real.rpow_nonneg hlog0 _; have := hCω0 i
    have : 0 ≤ N ^ (2 * β * (i : ℝ)) := Real.rpow_nonneg hNle0 _; positivity
  have hAω0 : ∀ i, 0 ≤ Aω i := fun i ↦ by rw [hAωdef]; have := hAker0 i; positivity
  have haω : ∀ i ≤ k, ν * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i) ≤ W₀ * N ^ β * (N * L * r₁) ^ i := by
    intro i hi
    have hE8 : E₁ / 32 ≤ 2 * N ^ (-1 + β) := by linarith
    have h := Layer.time_rates_force_good_transport_aux_aω i Mβ jp N lg G L ν σ (E₁ / 32) (Cω i) CωS
        Cbj β hN1 hlog1 hGg1 hL1 hνG hσ0
      hσG (by positivity) hE8 hβ0 (by linarith [hβ80]) (hCω0 i) (hCωle i (by omega)) hCb0 hjMβ
    rw [hAker, hW₀, hr₁]
    have e1 :
        ν * 2 ^ jp * (((1 : ℕ) : ℝ) * (Cω i * lg ^ Cω i * (L + Cbj * lg ^ Cbj * L * σ) ^ i * E₁ *
          N ^ (2 * β * (i : ℝ)))) =
        32 *
          (ν * 2 ^ jp * (((1 : ℕ) : ℝ) *
            (Cω i * lg ^ Cω i * (L + Cbj * lg ^ Cbj * L * σ) ^ i * (E₁ / 32) *
              N ^ (2 * β * (i : ℝ))))) := by ring
    have e2 : 64 * 2 ^ Mβ * G * CωS * lg ^ CωS * N ^ β * (N * L * (1 + Cbj * lg ^ Cbj * G)) ^ i =
        32 * (2 * 2 ^ Mβ * G * CωS * lg ^ CωS * N ^ β *
          (N * L * (1 + Cbj * lg ^ Cbj * G)) ^ i) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hΦ0 : 0 ≤ Φ := by rw [hΦdef]; have := Real.rpow_nonneg hNle0 (1 - 2 * β); positivity
  have hΦX : Φ ≤ N * L * q₁ := by
    rw [hΦdef, hq₁]
    have h1 : N ^ (1 - 2 * β) ≤ N := by
      conv_rhs => rw [← Real.rpow_one N]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ0])
    have h2 : L + P ^ 2 ≤ L * (1 + P ^ 2) := by
      have := le_mul_of_one_le_left (sq_nonneg P) hL1; linarith
    calc N ^ (1 - 2 * β) * Lb1 * γ * (MX + 1) * (L + P ^ 2)
        ≤ N * Lb1 * γ * (MX + 1) * (L * (1 + P ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hLb10)
            hγ0) (by linarith)) h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hconvG : ∀ (A : ℕ → ℝ) (W : ℝ), 0 ≤ W → (∀ i, 0 ≤ A i) →
      (∀ i ≤ k, A i ≤ W * N ^ β * (N * L * r₁) ^ i) →
      ∀ i2 ≤ k, Crp0 * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A (i2 - a) ≤
        Crp0 * Lb1 * (((k : ℝ) + 1) * W * N ^ β) * ρ ^ i2 := by
    intro A W hW hA0 hA i2 hi2
    have hY0' : 0 ≤ N * L * r₁ := by positivity
    have h := Layer.time_rates_force_good_transport_aux_gz i2 Φ (W * N ^ β) (N * L * q₁)
        (N * L * r₁) A hΦ0 hΦX
      hY0' (mul_nonneg hW hNβ0) hA0 (fun i hi ↦ hA i (by omega))
    have hC0 : 0 ≤ Crp0 * Lb1 := mul_nonneg (zero_le_one.trans hCrp1) hLb10
    refine (mul_le_mul_of_nonneg_left h hC0).trans ?_
    have hi2' : (i2 : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (i2 : ℝ) ≤ k := (by exact_mod_cast hi2); linarith
    have e : N * L * q₁ + N * L * r₁ = ρ := by rw [hρ]; ring
    rw [e]
    have h2 : ((i2 : ℝ) + 1) * (W * N ^ β) * ρ ^ i2 ≤ (((k : ℝ) + 1) * W * N ^ β) * ρ ^ i2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi2' hW) hNβ0) (pow_nonneg hρ0 _)
    calc Crp0 * Lb1 * (((i2 : ℝ) + 1) * (W * N ^ β) * ρ ^ i2) ≤
          Crp0 * Lb1 * ((((k : ℝ) + 1) * W * N ^ β) * ρ ^ i2) :=
          mul_le_mul_of_nonneg_left h2 hC0
      _ = _ := by ring
  have hGz0n : ∀ i, 0 ≤ Gz i := fun i ↦ by
    rw [hGzdef]; exact mul_nonneg (mul_nonneg (zero_le_one.trans hCrp1) hLb10)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦ0 _) (hAω0 _))
  have hGz : ∀ i ≤ k, Gz i ≤ Gz0 * ρ ^ i := by
    intro i hi
    rw [hGzdef, hGz0]
    exact hconvG Aω W₀ hW₀0 hAω0 (fun i hi ↦ by rw [hAωdef]; exact haω i hi) i hi
  have hGzSn : ∀ c i, 0 ≤ GzS c i := fun c i ↦ by
    rw [hGzSdef]; exact mul_nonneg (mul_nonneg (zero_le_one.trans hCrp1) hLb10)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦ0 _)
        (by have := hAker0 (i - a); positivity))
  have hGzS : ∀ c ≤ Mβ, ∀ i ≤ k, GzS c i ≤ ((Mβ : ℝ) + 1) * Gz0 * ρ ^ i := by
    intro c hc i hi
    rw [hGzSdef]
    have hcA : ∀ a ≤ k, ν * 2 ^ jp * ((c : ℝ) * Aker a) ≤
        (((Mβ : ℝ) + 1) * W₀) * N ^ β * (N * L * r₁) ^ a := by
      intro a ha
      have hc' : (c : ℝ) ≤ (Mβ : ℝ) + 1 := by
        have : (c : ℝ) ≤ Mβ := (by exact_mod_cast hc); linarith
      calc ν * 2 ^ jp * ((c : ℝ) * Aker a) =
            (c : ℝ) * (ν * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker a)) := by push_cast; ring
        _ ≤ ((Mβ : ℝ) + 1) * (W₀ * N ^ β * (N * L * r₁) ^ a) :=
            mul_le_mul hc' (haω a ha) (by have := hAker0 a; positivity) (by positivity)
        _ = _ := by ring
    refine (hconvG (fun a ↦ ν * 2 ^ jp * ((c : ℝ) * Aker a)) (((Mβ : ℝ) + 1) * W₀) (by positivity)
      (fun a ↦ by have := hAker0 a; positivity) hcA i hi).trans (le_of_eq ?_)
    rw [hGz0]; ring
  set GV0 : ℝ := Cu * lg ^ Cu * N ^ β with hGV0
  have hGV00 : 0 ≤ GV0 := by rw [hGV0]; have : 0 ≤ lg ^ Cu := Real.rpow_nonneg hlog0 _; positivity
  have hGVn : ∀ i, 0 ≤ GV i := fun i ↦ by cas
  have hGV : ∀ i ≤ k, GV i ≤ GV0 * ρ ^ i := by
    intro i _
    rw [hGVdef, hGV0]
    have h3 : L + Cbj * lg ^ Cbj * L * σ ≤ L * r₁ := by
      rw [hr₁]
      have : Cbj * lg ^ Cbj * L * σ ≤ Cbj * lg ^ Cbj * L * G :=
        mul_le_mul_of_nonneg_left hσG (by positivity)
      have e : L * (1 + Cbj * lg ^ Cbj * G) = L + Cbj * lg ^ Cbj * L * G := by ring
      rw [e]; linarith
    have h30 : 0 ≤ L + Cbj * lg ^ Cbj * L * σ := by positivity
    have h4 : (L + Cbj * lg ^ Cbj * L * σ) ^ i ≤ (L * r₁) ^ i := pow_le_pow_left₀ h30 h3 i
    have h5 : N ^ (β + i) = N ^ β * N ^ i := by rw [Real.rpow_add hNpos, Real.rpow_natCast]
    rw [h5]
    have hρi : (L * r₁) ^ i * N ^ i ≤ ρ ^ i := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ i
      calc L * r₁ * N = N * L * r₁ := by ring
        _ ≤ ρ := hρr
    have hc0 : 0 ≤ Cu * lg ^ Cu := mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _)
    calc Cu * lg ^ Cu * (L + Cbj * lg ^ Cbj * L * σ) ^ i * (N ^ β * N ^ i)
        = (Cu * lg ^ Cu * N ^ β) * ((L + Cbj * lg ^ Cbj * L * σ) ^ i * N ^ i) := by ring
      _ ≤ (Cu * lg ^ Cu * N ^ β) * ((L * r₁) ^ i * N ^ i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (pow_nonneg hNle0 _))
            (mul_nonneg hc0 hNβ0)
      _ ≤ (Cu * lg ^ Cu * N ^ β) * ρ ^ i := mul_le_mul_of_nonneg_left hρi (mul_nonneg hc0 hNβ0)
  have h2k : ∀ i ≤ k, (2 : ℝ) ^ i ≤ 2 ^ k := fun i hi ↦ pow_le_pow_right₀ (by norm_num) hi
  have hGz1 : ∀ i ≤ j', Gz i * Λ ≤ (Gz0 * (N * X0)) * ρ ^ i := by
    intro i hi
    calc Gz i * Λ ≤ (Gz0 * ρ ^ i) * (N * X0) := mul_le_mul (hGz i (hi.trans hj'k)) hΛle hΛ0
          (by positivity)
      _ = _ := by ring
  have hGz3 : ∀ i ≤ j', (2 ^ (k - j' + 2) * (∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) *
      (Gz i2 * (GzS (jp - 1) (i - i2) + GzS jp (i - i2))))) * Λ ≤
      (2 ^ (k + 2) * 2 ^ k * (Gz0 * (2 * (((Mβ : ℝ) + 1) * Gz0))) * (N * X0)) * ρ ^ i := by
    intro i hi
    have hik : i ≤ k := hi.trans hj'k
    have hc := time_rates_force_good_rem_ring_s_pot_6_aux_conv2 i Gz (fun a ↦
        GzS (jp - 1) a + GzS jp a) Gz0
      (2 * (((Mβ : ℝ) + 1) * Gz0)) ρ hρ0 hGz00 (fun a ↦ add_nonneg (hGzSn _ a) (hGzSn _ a))
      (fun a ha ↦ hGz a (ha.trans hik))
      (fun a ha ↦ by
        have h1 := hGzS (jp - 1) (by omega) a (ha.trans hik); have h2 :=
          hGzS jp hjMβ a (ha.trans hik); linarith)
    have h22 : (2 : ℝ) ^ (k - j' + 2) ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hS0 : 0 ≤ ∑ i2 ∈ Finset.range (i + 1),
        (i.choose i2 : ℝ) * (Gz i2 * (GzS (jp - 1) (i - i2) + GzS jp (i - i2))) :=
      Finset.sum_nonneg fun i2 _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hGz0n _) (add_nonneg (hGzSn _ _) (hGzSn _ _)))
    calc (2 ^ (k - j' + 2) * (∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) *
          (Gz i2 * (GzS (jp - 1) (i - i2) + GzS jp (i - i2))))) * Λ
        ≤ (2 ^ (k + 2) * (2 ^ i * Gz0 * (2 * (((Mβ : ℝ) + 1) * Gz0)) * ρ ^ i)) * (N * X0) :=
          mul_le_mul (mul_le_mul h22 hc hS0 (by positivity)) hΛle hΛ0 (by positivity)
      _ ≤ (2 ^ (k + 2) * (2 ^ k * Gz0 * (2 * (((Mβ : ℝ) + 1) * Gz0)) * ρ ^ i)) * (N * X0) := by
          have := h2k i hik
          gcongr
      _ = _ := by ring
  have hGz4 : ∀ (Y : ℕ → ℝ) (Y0 : ℝ), 0 ≤ Y0 → (∀ a, 0 ≤ Y a) → (∀ a ≤ k, Y a ≤ Y0 * ρ ^ a) →
      ∀ i ≤ j', 2 ^ (k - j' + 1) * (∑ i2 ∈ Finset.range (i + 1),
        (i.choose i2 : ℝ) * (GV i2 * Y (i - i2))) ≤
        (2 ^ (k + 1) * 2 ^ k * (GV0 * Y0)) * ρ ^ i := by
    intro Y Y0 hY00 hYn hY i hi
    have hik : i ≤ k := hi.trans hj'k
    have hc := time_rates_force_good_rem_ring_s_pot_6_aux_conv2 i GV Y GV0 Y0 ρ hρ0 hGV00 hYn
      (fun a ha ↦ hGV a (ha.trans hik)) (fun a ha ↦ hY a (ha.trans hik))
    have h21 : (2 : ℝ) ^ (k - j' + 1) ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hS0 : 0 ≤ ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (GV i2 * Y (i - i2)) :=
      Finset.sum_nonneg fun i2 _ ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hGVn _) (hYn _))
    calc 2 ^ (k - j' + 1) * (∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (GV i2 * Y (i - i2)))
        ≤ 2 ^ (k + 1) * (2 ^ i * GV0 * Y0 * ρ ^ i) := mul_le_mul h21 hc hS0 (by positivity)
      _ ≤ 2 ^ (k + 1) * (2 ^ k * GV0 * Y0 * ρ ^ i) := by have := h2k i hik; gcongr
      _ = _ := by ring
  have hKTk' : ∀ i1 ≤ j', KTk i1 = (Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1)) * L ^ i1 := fun i1 _ ↦ by
    rw [hKTk]; ring
  have hKTw' : ∀ i1 ≤ j', KTw i1 = (Crj * T2 ^ (Mβ + 1)) * L ^ i1 := fun i1 _ ↦ by rw [hKTw]; ring
  have hKk0 : 0 ≤ Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1) := by positivity
  have hKw0 : 0 ≤ Crj * T2 ^ (Mβ + 1) := by positivity
  have hbook := fun (KT0 Gz0x : ℝ) (KT Gzx : ℕ → ℝ) (hKT00 : 0 ≤ KT0) (hGz00x : 0 ≤ Gz0x)
      (hKT : ∀ i1 ≤ j', KT i1 = KT0 * L ^ i1) (hGzn : ∀ i, 0 ≤ Gzx i)
      (hGzx : ∀ i ≤ j', Gzx i ≤ Gz0x * (N * L * (q₁ + r₁)) ^ i) ↦
    Layer.time_rates_force_good_transport_aux_book k j' hj'k N L KT0 Gz0x (q₁ + r₁) Λ
      X0 KT Gzx hN1 hL1
      hKT00 hGz00x hq₂1 hΛ0 hΛle
      hX01 hKT hGzn hGzx
  have hB1 := hbook _ _ KTk (fun i ↦ Gz i * Λ) hKk0 (by positivity) hKTk' (fun i ↦
      mul_nonneg (hGz0n i) hΛ0) hGz1
  have hB2 := hbook _ _ KTk Gz hKk0 hGz00 hKTk' hGz0n (fun i hi ↦ hGz i (hi.trans hj'k))
  have hB3 := hbook _ _ KTw (fun i ↦
      (2 ^ (k - j' + 2) * (∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) *
      (Gz i2 * (GzS (jp - 1) (i - i2) + GzS jp (i - i2))))) * Λ) hKw0 (by positivity) hKTw'
      (fun i ↦ mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦
        mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hGz0n _) (add_nonneg (hGzSn _ _) (hGzSn _ _))))) hΛ0) hGz3
  have hB4 := hbook _ _ KTw (fun i ↦ 2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (i + 1),
      (i.choose i2 : ℝ) * (GV i2 * GzS jp (i - i2)))
      hKw0 (by positivity) hKTw'
      (fun i ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hGVn _) (hGzSn _ _))))
      (hGz4 (GzS jp) (((Mβ : ℝ) + 1) * Gz0) (by positivity) (hGzSn jp) (hGzS jp hjMβ))
  have hB5 := hbook _ _ KTw (fun i ↦ 2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (i + 1),
      (i.choose i2 : ℝ) * (GV i2 * Gz (i - i2)))
      hKw0 (by positivity) hKTw'
      (fun i ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hGVn _) (hGz0n _))))
      (hGz4 Gz Gz0 hGz00 hGz0n hGz)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4) hB5
  refine (mul_le_mul_of_nonneg_left hsum hCKs0).trans ?_
  have hcollect : CKs * (2 ^ (k + 2) * ((k : ℝ) + 1) * (Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1)) *
      (Gz0 * (N * X0)) * (q₁ + r₁) ^ k * X0 ^ (k + 1) * L ^ j' * N ^ (k + 1) +
      2 ^ (k + 2) * ((k : ℝ) + 1) * (Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1)) * Gz0 * (q₁ + r₁) ^ k *
      X0 ^ (k + 1) * L ^ j' * N ^ (k + 1) + 2 ^ (k + 2) * ((k : ℝ) + 1) * (Crj * T2 ^ (Mβ + 1)) *
      (2 ^ (k + 2) * 2 ^ k * (Gz0 * (2 * (((Mβ : ℝ) + 1) * Gz0))) * (N * X0)) * (q₁ + r₁) ^ k * X0 ^
      (k + 1) * L ^ j' * N ^ (k + 1) + 2 ^ (k + 2) * ((k : ℝ) + 1) * (Crj * T2 ^ (Mβ + 1)) *
      (2 ^ (k + 1) * 2 ^ k * (GV0 * (((Mβ : ℝ) + 1) * Gz0))) * (q₁ + r₁) ^ k * X0 ^ (k + 1) * L ^
      j' * N ^ (k + 1) + 2 ^ (k + 2) * ((k : ℝ) + 1) * (Crj * T2 ^ (Mβ + 1)) *
      (2 ^ (k + 1) * 2 ^ k * (GV0 * Gz0)) * (q₁ + r₁) ^ k * X0 ^ (k + 1) * L ^ j' * N ^ (k + 1)) =
      CKs * ((2 ^ (k + 2) * ((k : ℝ) + 1) * (q₁ + r₁) ^ k * X0 ^ (k + 1) * L ^ j' * N ^ (k + 1)) *
        ((Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1)) * (Gz0 * (N * X0) + Gz0) + (Crj * T2 ^ (Mβ + 1)) *
          ((2 ^ (k + 2) * 2 ^ k * (Gz0 * (2 * (((Mβ : ℝ) + 1) * Gz0))) * (N * X0)) +
            (2 ^ (k + 1) * 2 ^ k * (GV0 * (((Mβ : ℝ) + 1) * Gz0))) +
            (2 ^ (k + 1) * 2 ^ k * (GV0 * Gz0))))) := by ring
  rw [hcollect]
  set Gz0' : ℝ := Crp0 * Lb1 * (((k : ℝ) + 1) * W₀) with hGz0'
  have hGz0e : Gz0 = Gz0' * N ^ β := by rw [hGz0, hGz0']; ring
  have hGz0'0 : 0 ≤ Gz0' := by rw [hGz0']; have := hCrp1; positivity
  have hN1β : N ^ β ≤ N ^ (1 + 2 * β) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hN2β : N ^ β * N ^ β ≤ N ^ (1 + 2 * β) := by
    rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hNN : N ^ β * N ≤ N ^ (1 + 2 * β) := by
    conv_lhs => rw [show N ^ β * N = N ^ β * N ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hN2β1 : N ^ β * N ^ β * N ≤ N ^ (1 + 2 * β) := by
    conv_lhs => rw [show N ^ β * N ^ β * N = N ^ β * N ^ β * N ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le
        hN1 (by linarith)
  have hN12 : 0 ≤ N ^ (1 + 2 * β) := Real.rpow_nonneg hNle0 _
  set BR : ℝ := Ckj * P ^ (Mβ + 3) * (2 * Gz0' * X0) +
      Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * Gz0' ^ 2 * X0 + 2 ^ (k + 1) * 2 ^ k *
        (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * Gz0') with hBR
  have hbr : (Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1)) * (Gz0 * (N * X0) + Gz0) +
      (Crj * T2 ^ (Mβ + 1)) *
        ((2 ^ (k + 2) * 2 ^ k * (Gz0 * (2 * (((Mβ : ℝ) + 1) * Gz0))) * (N * X0)) +
        (2 ^ (k + 1) * 2 ^ k * (GV0 * (((Mβ : ℝ) + 1) * Gz0))) +
          (2 ^ (k + 1) * 2 ^ k * (GV0 * Gz0))) ≤
      T2 ^ (Mβ + 1) * N ^ (1 + 2 * β) * BR := by
    rw [hGz0e, hGV0, hBR]
    have t1 : Gz0' * N ^ β * (N * X0) + Gz0' * N ^ β ≤ N ^ (1 + 2 * β) * (2 * Gz0' * X0) := by
      have a1 : Gz0' * N ^ β * (N * X0) ≤ N ^ (1 + 2 * β) * (Gz0' * X0) := by
        calc Gz0' * N ^ β * (N * X0) = (N ^ β * N) * (Gz0' * X0) := by ring
          _ ≤ N ^ (1 + 2 * β) * (Gz0' * X0) := mul_le_mul_of_nonneg_right hNN (by positivity)
      have a2 : Gz0' * N ^ β ≤ N ^ (1 + 2 * β) * (Gz0' * X0) := by
        calc Gz0' * N ^ β = N ^ β * (Gz0' * 1) := by ring
          _ ≤ N ^ (1 + 2 * β) * (Gz0' * X0) :=
            mul_le_mul hN1β (mul_le_mul_of_nonneg_left hX01 hGz0'0) (by positivity) hN12
      linarith
    have t3 : 2 ^ (k + 2) * 2 ^ k *
        (Gz0' * N ^ β * (2 * (((Mβ : ℝ) + 1) * (Gz0' * N ^ β)))) * (N * X0) ≤
        N ^ (1 + 2 * β) * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * Gz0' ^ 2 * X0) := by
      calc 2 ^ (k + 2) * 2 ^ k * (Gz0' * N ^ β * (2 * (((Mβ : ℝ) + 1) * (Gz0' * N ^ β)))) * (N * X0)
          = (N ^ β * N ^ β * N) * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * Gz0' ^ 2 * X0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hN2β1 (by positivity)
    have t4 : 2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu * N ^ β * (((Mβ : ℝ) + 1) * (Gz0' * N ^ β))) +
        2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu * N ^ β * (Gz0' * N ^ β)) ≤
        N ^ (1 + 2 * β) * (2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * Gz0') := by
      have e : 2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu * N ^ β * (((Mβ : ℝ) + 1) * (Gz0' * N ^ β))) +
          2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu * N ^ β * (Gz0' * N ^ β)) =
          (N ^ β * N ^ β) * (2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * Gz0') := by
            ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hN2β (by positivity)
    calc (Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1)) * (Gz0' * N ^ β * (N * X0) + Gz0' * N ^ β) +
          (Crj * T2 ^ (Mβ + 1)) *
            ((2 ^ (k + 2) * 2 ^ k * (Gz0' * N ^ β *
              (2 * (((Mβ : ℝ) + 1) * (Gz0' * N ^ β)))) * (N * X0)) +
            (2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu * N ^ β * (((Mβ : ℝ) + 1) * (Gz0' * N ^ β)))) +
            (2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu * N ^ β * (Gz0' * N ^ β))))
        ≤ (Ckj * P ^ (Mβ + 3) * T2 ^ (Mβ + 1)) * (N ^ (1 + 2 * β) * (2 * Gz0' * X0)) +
          (Crj * T2 ^ (Mβ + 1)) * (N ^ (1 + 2 * β) *
            (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * Gz0' ^ 2 * X0) +
            N ^ (1 + 2 * β) * (2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * Gz0')) := by
          refine add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity))
              (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [add_assoc]; exact add_le_add t3 t4
      _ = _ := by ring
  have hpre0 : 0 ≤ 2 ^ (k + 2) * ((k : ℝ) + 1) * (q₁ + r₁) ^ k * X0 ^ (k + 1) * L ^
      j' * N ^ (k + 1) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (by positivity)) (pow_nonneg hq₂0 k))
      (pow_nonneg hX00 _)) (pow_nonneg hL0 _)) (pow_nonneg hNle0 _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr hpre0) hCKs0).trans ?_
  have hT2p : T2 ^ (Mβ + 1) = (4 * γ) ^ (Mβ + 1) * (N ^ (-(2 * β))) ^ (Mβ + 1) := by
    rw [hT2, mul_pow]
  rw [hT2p]
  have hfin := time_rates_force_good_rem_ring_s_pot_6_aux_finR k j' Mβ N lg L β
    (CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * (q₁ + r₁) ^ k * X0 ^ (k + 1) * (4 * γ) ^ (Mβ + 1) * BR) 0
      hN1 hL1 hβ0 hexpo
    (by
      rw [Real.rpow_zero, mul_one]
      have e : CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * (q₁ + r₁) ^ k * X0 ^ (k + 1) * (4 * γ) ^
          (Mβ + 1) * BR =
          CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) *
          (Lb1 * γ * (MX + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k * (Lb1 * (MX + 1)) ^
            (k + 1) * (4 * γ) ^ (Mβ + 1) *
          (Ckj * P ^ (Mβ + 3) * (2 *
            (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))) *
            (Lb1 * (MX + 1))) +
            Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) *
              (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))) ^ 2 *
                (Lb1 * (MX + 1)) +
              2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) *
                (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))))) := by
        rfl
      rw [e]; exact habs)
  rw [Real.rpow_zero, mul_one] at hfin
  refine le_trans (le_of_eq ?_) hfin
  ring

/-- Collecting powers of `G = lg ^ Cg` and `lg` into a single power of `lg`. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_lgpow (lg G Cg a1 a2 a3 : ℝ) (n m : ℕ)
    (hlg : 1 ≤ lg) (hG : G = lg ^ Cg) :
    G ^ n * (G ^ 5 * lg ^ a1 * lg ^ a2 * lg ^ a3) ^ m ≤
      lg ^ (|Cg| * ((n : ℝ) + 5 * m) + (a1 + a2 + a3) * m) := by
  have hlg0 : 0 < lg := by linarith
  have hGle : ∀ j : ℕ, G ^ j ≤ lg ^ (|Cg| * (j : ℝ)) := by
    intro j
    rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hlg0.le]
    exact Real.rpow_le_rpow_of_exponent_le hlg
        (by nlinarith [le_abs_self Cg, Nat.cast_nonneg (α := ℝ) j])
  have e : G ^ n * (G ^ 5 * lg ^ a1 * lg ^ a2 * lg ^ a3) ^ m =
      G ^ (n + 5 * m) * (lg ^ ((a1 + a2 + a3) * m)) := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, ← Real.rpow_natCast (lg ^ a1) m,
        ← Real.rpow_natCast (lg ^ a2) m,
      ← Real.rpow_natCast (lg ^ a3) m, ← Real.rpow_mul hlg0.le, ← Real.rpow_mul hlg0.le,
        ← Real.rpow_mul hlg0.le,
      show (a1 + a2 + a3) * (m : ℝ) = a1 * m + a2 * m + a3 * m by ring, Real.rpow_add hlg0,
        Real.rpow_add hlg0]
    ring
  rw [e, Real.rpow_add hlg0]
  refine mul_le_mul_of_nonneg_right ((hGle _).trans (le_of_eq ?_)) (Real.rpow_nonneg hlg0.le _)
  push_cast; ring_nf

set_option maxHeartbeats 800000 in
-- 236578 heartbeats: 42 `positivity`, 15 `linarith`; 178-line proof, 29-line statement
/-- Polynomial arithmetic of the remainder constants. -/
private theorem time_rates_force_good_rem_ring_s_pot_6_aux_poly (k Mβ jp : ℕ) (hjMβ : jp ≤ Mβ)
    (lg G Cg P γ Ckj Crj Crp0 CωS Cbj MX Lb1 Cu CKs : ℝ)
    (hlog1 : 1 ≤ lg) (hGdef : G = lg ^ Cg) (hGg1 : 1 ≤ G) (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hγ1 : 1 ≤ γ) (hγG : γ ≤ G)
    (hCkj0 : 0 ≤ Ckj) (hCrj0 : 0 ≤ Crj) (hCrp1 : 1 ≤ Crp0) (hCωS0 : 0 ≤ CωS) (hCb0 : 0 ≤ Cbj)
    (hCu0 : 0 ≤ Cu) (hCKs0 : 0 ≤ CKs)
    (hMXdef : MX = G ^ 2) (hLb1 : Lb1 = 2 ^ jp + 1) :
    CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) *
        (Lb1 * γ * (MX + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k * (Lb1 * (MX + 1)) ^
          (k + 1) * (4 * γ) ^ (Mβ + 1) *
        (Ckj * P ^ (Mβ + 3) * (2 *
          (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))) * (Lb1 * (MX + 1))) +
          Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) *
            (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))) ^ 2 *
              (Lb1 * (MX + 1)) +
            2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) *
              (Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))))) ≤
      (CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cbj) ^ k *
        (2 * ((2 : ℝ) ^ Mβ + 1)) ^ (k + 1) * 4 ^ (Mβ + 1) *
        (Ckj *
          (4 * (64 * Crp0 * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) *
            ((2 : ℝ) ^ Mβ + 1)) +
          Crj * (2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) *
            (64 * Crp0 * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) ^ 2 *
            ((2 : ℝ) ^ Mβ + 1) +
            2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) *
              (64 * Crp0 * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS)))) *
        lg ^ (|Cg| * (((2 * Mβ + 4 : ℕ) : ℝ) + 5 * ((2 * k + 4 : ℕ) : ℝ)) +
          (CωS + Cbj + Cu) * ((2 * k + 4 : ℕ) : ℝ)) := by
  have hlog0 : 0 < lg := by linarith
  have hG0 : 0 ≤ G := by linarith
  set Lbm : ℝ := (2 : ℝ) ^ Mβ + 1 with hLbm
  set u : ℝ := G ^ 5 * lg ^ CωS * lg ^ Cbj * lg ^ Cu with hu
  set cG : ℝ := 64 * Crp0 * Lbm * ((k : ℝ) + 1) * 2 ^ Mβ * CωS with hcG
  have hLb1le : Lb1 ≤ Lbm := by
    rw [hLb1, hLbm]; linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjMβ]
  have hLb1ge : 1 ≤ Lb1 := by
    rw [hLb1]; have : (0 : ℝ) ≤ 2 ^ jp := pow_nonneg zero_le_two jp; linarith
  have hLb10 : 0 ≤ Lb1 := by linarith
  have hLbm0 : 0 ≤ Lbm := by linarith
  have hl1 : 1 ≤ lg ^ CωS := Real.one_le_rpow hlog1 hCωS0
  have hl2 : 1 ≤ lg ^ Cbj := Real.one_le_rpow hlog1 hCb0
  have hl3 : 1 ≤ lg ^ Cu := Real.one_le_rpow hlog1 hCu0
  have hG5 : 1 ≤ G ^ 5 := one_le_pow₀ hGg1
  have hu1 : 1 ≤ u := by
    rw [hu]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hG5 hl1) hl2) hl3
  have hu0 : 0 ≤ u := by linarith
  have hGu : ∀ j ≤ 5, G ^ j ≤ u := by
    intro j hj
    calc G ^ j ≤ G ^ 5 := pow_le_pow_right₀ hGg1 hj
      _ = G ^ 5 * 1 * 1 * 1 := by ring
      _ ≤ u := by rw [hu]; gcongr
  have hMX : MX + 1 ≤ 2 * G ^ 2 := by rw [hMXdef]; nlinarith [one_le_pow₀ (n := 2) hGg1]
  have hMX0 : 0 ≤ MX + 1 := by rw [hMXdef]; positivity
  have hX0 : Lb1 * (MX + 1) ≤ 2 * Lbm * u := by
    calc Lb1 * (MX + 1) ≤ Lbm * (2 * G ^ 2) := mul_le_mul hLb1le hMX hMX0 hLbm0
      _ = 2 * Lbm * G ^ 2 := by ring
      _ ≤ 2 * Lbm * u := mul_le_mul_of_nonneg_left (hGu 2 (by norm_num)) (by positivity)
  have hP2 : 1 + P ^ 2 ≤ 2 * G ^ 2 := by
    nlinarith [one_le_pow₀ (n := 2) hGg1, pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ P) hPG 2]
  have hq : Lb1 * γ * (MX + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G) ≤
      (4 * Lbm + 1 + Cbj) * u := by
    have a1 : Lb1 * γ * (MX + 1) * (1 + P ^ 2) ≤ Lbm * G * (2 * G ^ 2) * (2 * G ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul hLb1le hγG (by linarith) hLbm0) hMX hMX0 (by positivity))
        hP2 (by positivity) (by positivity)
    have a3 : G ^ 5 ≤ u := hGu 5 le_rfl
    have a5 : lg ^ Cbj * G ≤ u := by
      calc lg ^ Cbj * G = G ^ 1 * 1 * lg ^ Cbj * 1 := by ring
        _ ≤ G ^ 5 * lg ^ CωS * lg ^ Cbj * lg ^ Cu :=
          mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_right₀ hGg1 (by norm_num)) hl1
            zero_le_one (by positivity)) le_rfl
            (by positivity) (by positivity)) hl3 zero_le_one (by positivity)
        _ = u := by rw [hu]
    have : Cbj * lg ^ Cbj * G = Cbj * (lg ^ Cbj * G) := by ring
    nlinarith [mul_le_mul_of_nonneg_left a5 hCb0,
        mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 4 * Lbm)]
  have hγ4 : (4 * γ) ^ (Mβ + 1) ≤ 4 ^ (Mβ + 1) * G ^ (Mβ + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hGz0 : Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS)) ≤ cG * u := by
    have a1 : G * lg ^ CωS ≤ u := by
      calc G * lg ^ CωS = G ^ 1 * lg ^ CωS * 1 * 1 := by ring
        _ ≤ u := by
          rw [hu]; exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hGg1 (by norm_num))
            (by positivity)) hl2 zero_le_one (by positivity)) hl3 zero_le_one (by positivity)
    calc Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS))
        = (64 * Crp0 * Lb1 * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) * (G * lg ^ CωS) := by ring
      _ ≤ (64 * Crp0 * Lbm * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) * u := by
          refine mul_le_mul ?_ a1 (by positivity) (by rw [← hcG]; positivity)
          have := hCrp1; gcongr
      _ = cG * u := by rw [hcG]
  have hPM : P ^ (Mβ + 3) ≤ G ^ (Mβ + 3) := pow_le_pow_left₀ (by linarith) hPG _
  have hGM1 : 1 ≤ G ^ (Mβ + 3) := one_le_pow₀ hGg1
  have hCulg : Cu * lg ^ Cu ≤ Cu * u := mul_le_mul_of_nonneg_left
    (by calc lg ^ Cu = 1 * 1 * 1 * lg ^ Cu := by ring
          _ ≤ u := by
            rw [hu]; exact mul_le_mul (mul_le_mul (mul_le_mul hG5 hl1 zero_le_one (by positivity))
                hl2 zero_le_one
              (by positivity)) le_rfl (by positivity) (by positivity)) hCu0
  set A0 : ℝ := Crp0 * Lb1 * (((k : ℝ) + 1) * (64 * 2 ^ Mβ * G * CωS * lg ^ CωS)) with hA0
  have hA00 : 0 ≤ A0 := by rw [hA0]; have := hCrp1; positivity
  have hBR : Ckj * P ^ (Mβ + 3) * (2 * A0 * (Lb1 * (MX + 1))) +
      Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * A0 ^ 2 * (Lb1 * (MX + 1)) +
        2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * A0) ≤
      (Ckj * (4 * cG * Lbm) + Crj * (2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) * cG ^ 2 * Lbm +
        2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) * cG)) *
        (G ^ (Mβ + 3) * u ^ 3) := by
    have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith
    have t1 : Ckj * P ^ (Mβ + 3) * (2 * A0 * (Lb1 * (MX + 1))) ≤
        Ckj * (4 * cG * Lbm) * (G ^ (Mβ + 3) * u ^ 3) := by
      have a : 2 * A0 * (Lb1 * (MX + 1)) ≤ 2 * (cG * u) * (2 * Lbm * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hGz0 (by norm_num)) hX0 (by positivity)
          (by positivity)
      calc Ckj * P ^ (Mβ + 3) * (2 * A0 * (Lb1 * (MX + 1))) ≤
            Ckj * G ^ (Mβ + 3) * (2 * (cG * u) * (2 * Lbm * u)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPM hCkj0) a (by positivity) (by positivity)
        _ = Ckj * (4 * cG * Lbm) * (G ^ (Mβ + 3) * u ^ 2) := by ring
        _ ≤ Ckj * (4 * cG * Lbm) * (G ^ (Mβ + 3) * u ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu3 (by positivity))
              (by positivity)
    have t2 : 2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * A0 ^ 2 * (Lb1 * (MX + 1)) ≤
        2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) * cG ^ 2 * Lbm * (G ^ (Mβ + 3) * u ^ 3) := by
      have a : A0 ^ 2 ≤ (cG * u) ^ 2 := pow_le_pow_left₀ hA00 hGz0 2
      calc 2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * A0 ^ 2 * (Lb1 * (MX + 1))
          ≤ 2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * (cG * u) ^ 2 * (2 * Lbm * u) :=
            mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) hX0 (by positivity)
              (by positivity)
        _ = 2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) * cG ^ 2 * Lbm * (1 * u ^ 3) := by ring
        _ ≤ 2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) * cG ^ 2 * Lbm * (G ^ (Mβ + 3) * u ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGM1 (by positivity))
              (by positivity)
    have t3 : 2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * A0 ≤
        2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) * cG * (G ^ (Mβ + 3) * u ^ 3) := by
      calc 2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * A0
          ≤ 2 ^ (k + 1) * 2 ^ k * (Cu * u) * ((Mβ : ℝ) + 2) * (cG * u) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCulg (by positivity)) (by positivity)) hGz0 hA00
              (by positivity)
        _ = 2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) * cG * (1 * u ^ 2) := by ring
        _ ≤ 2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) * cG * (G ^ (Mβ + 3) * u ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hGM1 hu3 (by positivity) (by positivity))
              (by positivity)
    calc Ckj * P ^ (Mβ + 3) * (2 * A0 * (Lb1 * (MX + 1))) +
          Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * A0 ^ 2 * (Lb1 * (MX + 1)) +
            2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * A0)
        ≤ Ckj * (4 * cG * Lbm) * (G ^ (Mβ + 3) * u ^ 3) +
          Crj * (2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) * cG ^ 2 * Lbm * (G ^ (Mβ + 3) * u ^ 3) +
            2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) * cG * (G ^ (Mβ + 3) * u ^ 3)) :=
          add_le_add t1 (mul_le_mul_of_nonneg_left (add_le_add t2 t3) hCrj0)
      _ = _ := by ring
  have hBR0 : 0 ≤ Ckj * P ^ (Mβ + 3) * (2 * A0 * (Lb1 * (MX + 1))) +
      Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * A0 ^ 2 * (Lb1 * (MX + 1)) +
        2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * A0) := by
    have : 0 ≤ lg ^ Cu := Real.rpow_nonneg hlog0.le _
    positivity
  have hqk : (Lb1 * γ * (MX + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k ≤
      (4 * Lbm + 1 + Cbj) ^ k * u ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀
        (by have : 0 ≤ lg ^ Cbj := Real.rpow_nonneg hlog0.le _; positivity) hq k
  have hXk : (Lb1 * (MX + 1)) ^ (k + 1) ≤ (2 * Lbm) ^ (k + 1) * u ^ (k + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hX0 _
  have hpow := time_rates_force_good_rem_ring_s_pot_6_aux_lgpow lg G Cg CωS Cbj Cu (2 * Mβ + 4)
      (2 * k + 4) hlog1 hGdef
  have hue : G ^ (Mβ + 1) * (G ^ (Mβ + 3) * u ^ 3) * (u ^ k * u ^ (k + 1)) =
      G ^ (2 * Mβ + 4) * (G ^ 5 * lg ^ CωS * lg ^ Cbj * lg ^ Cu) ^ (2 * k + 4) := by
    ring
  set cBR : ℝ := Ckj * (4 * cG * Lbm) + Crj * (2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) * cG ^ 2 * Lbm +
      2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) * cG)
    with hcBR
  calc CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) *
        (Lb1 * γ * (MX + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k * (Lb1 * (MX + 1)) ^
          (k + 1) * (4 * γ) ^ (Mβ + 1) *
        (Ckj * P ^ (Mβ + 3) * (2 * A0 * (Lb1 * (MX + 1))) +
          Crj * (2 ^ (k + 3) * 2 ^ k * ((Mβ : ℝ) + 1) * A0 ^ 2 * (Lb1 * (MX + 1)) +
            2 ^ (k + 1) * 2 ^ k * (Cu * lg ^ Cu) * ((Mβ : ℝ) + 2) * A0))
      ≤ CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * ((4 * Lbm + 1 + Cbj) ^ k * u ^ k) *
        ((2 * Lbm) ^ (k + 1) * u ^ (k + 1)) *
        (4 ^ (Mβ + 1) * G ^ (Mβ + 1)) * (cBR * (G ^ (Mβ + 3) * u ^ 3)) := by
        have n1 : 0 ≤ CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) := mul_nonneg hCKs0 (by positivity)
        have n2 : 0 ≤ (4 * Lbm + 1 + Cbj) ^ k * u ^ k :=
          mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hu0 _)
        have n3 : 0 ≤ (2 * Lbm) ^ (k + 1) * u ^ (k + 1) :=
          mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hu0 _)
        have n4 : 0 ≤ 4 ^ (Mβ + 1) * G ^ (Mβ + 1) :=
          mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hG0 _)
        have n5 : 0 ≤ (Lb1 * (MX + 1)) ^ (k + 1) := pow_nonneg (mul_nonneg hLb10 hMX0) _
        have n6 : 0 ≤ (4 * γ) ^ (Mβ + 1) := pow_nonneg (by linarith) _
        have hX : CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) *
            (Lb1 * γ * (MX + 1) * (1 + P ^ 2) + (1 + Cbj * lg ^ Cbj * G)) ^ k * (Lb1 * (MX + 1)) ^
              (k + 1) * (4 * γ) ^ (Mβ + 1) ≤
            CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * ((4 * Lbm + 1 + Cbj) ^ k * u ^ k) *
              ((2 * Lbm) ^ (k + 1) * u ^ (k + 1)) *
              (4 ^ (Mβ + 1) * G ^ (Mβ + 1)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqk n1) hXk n5 (mul_nonneg n1 n2)) hγ4
            n6 (mul_nonneg (mul_nonneg n1 n2) n3)
        exact mul_le_mul hX hBR hBR0 (mul_nonneg (mul_nonneg (mul_nonneg n1 n2) n3) n4)
    _ = (CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * (4 * Lbm + 1 + Cbj) ^ k * (2 * Lbm) ^
        (k + 1) * 4 ^ (Mβ + 1) * cBR) *
        (G ^ (Mβ + 1) * (G ^ (Mβ + 3) * u ^ 3) * (u ^ k * u ^ (k + 1))) := by ring
    _ ≤ (CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * (4 * Lbm + 1 + Cbj) ^ k * (2 * Lbm) ^
        (k + 1) * 4 ^ (Mβ + 1) * cBR) *
        lg ^ (|Cg| * (((2 * Mβ + 4 : ℕ) : ℝ) + 5 * ((2 * k + 4 : ℕ) : ℝ)) +
          (CωS + Cbj + Cu) * ((2 * k + 4 : ℕ) : ℝ)) := by
        rw [hue]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [hcBR, hcG, hLbm]

/-- The remainder time rows glued into `L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_rem_ring_s_pot_6_aux_glue (k j' Mβ jp : ℕ) (hj'k : j' ≤ k)
    (hjMβ : jp ≤ Mβ)
    (N lg G Cg L P γ Ckj Crj Crp0 CωS Cbj ν σ E₁ T2 Φ Λ MX Lb1 Cu CKs β : ℝ)
    (Cω Aker Aω Gz GV KTk KTw : ℕ → ℝ) (GzS : ℕ → ℕ → ℝ)
    (hN1 : 1 ≤ N) (hlog1 : 1 ≤ lg) (hGdef : G = lg ^ Cg) (hGg1 : 1 ≤ G) (hβ0 : 0 < β)
    (hβ80 : β ≤ 1 / 80)
    (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β) (hL1 : 1 ≤ L) (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hγ1 : 1 ≤ γ) (hγG : γ ≤ G)
    (hCkj0 : 0 ≤ Ckj) (hCrj0 : 0 ≤ Crj) (hCrp1 : 1 ≤ Crp0) (hCω0 : ∀ i, 0 ≤ Cω i)
    (hCωle : ∀ i ≤ 2 * k + 2, Cω i ≤ CωS) (hCωS0 : 0 ≤ CωS) (hCb0 : 0 ≤ Cbj) (hCu0 : 0 ≤ Cu)
    (hCKs0 : 0 ≤ CKs)
    (hν0 : 0 ≤ ν) (hνG : ν ≤ N * G) (hσ0 : 0 ≤ σ) (hσG : σ ≤ G) (hE0 : 0 ≤ E₁)
    (hE : E₁ ≤ 64 * N ^ (-1 + β))
    (hT2 : T2 = 4 * γ * N ^ (-(2 * β))) (hMXdef : MX = G ^ 2) (hLb1 : Lb1 = 2 ^ jp + 1)
    (hΦdef : Φ = N ^ (1 - 2 * β) * Lb1 * γ * (MX + 1) * (L + P ^ 2))
    (hΛdef : Λ = N * Lb1 * (MX + 1))
    (hAker : ∀ i, Aker i = Cω i * lg ^ Cω i * (L + Cbj * lg ^ Cbj * L * σ) ^ i * E₁ *
      N ^ (2 * β * (i : ℝ)))
    (hAωdef : ∀ i, Aω i = ν * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i))
    (hGzdef : ∀ i2, Gz i2 = Crp0 * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a))
    (hGzSdef : ∀ c i2, GzS c i2 = Crp0 * Lb1 * ∑ a ∈ Finset.range (i2 + 1),
      Φ ^ a * (ν * 2 ^ jp * ((c : ℝ) * Aker (i2 - a))))
    (hGVdef : ∀ i, GV i = Cu * lg ^ Cu * (L + Cbj * lg ^ Cbj * L * σ) ^ i * N ^ (β + i))
    (hKTk : ∀ i1, KTk i1 = Ckj * P ^ (Mβ + 3) * L ^ i1 * T2 ^ (Mβ + 1))
    (hKTw : ∀ i1, KTw i1 = Crj * L ^ i1 * T2 ^ (Mβ + 1))
    (habs : 8 * (CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) * (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cbj) ^ k *
      (2 * ((2 : ℝ) ^ Mβ + 1)) ^ (k + 1) * 4 ^ (Mβ + 1) *
        (Ckj *
          (4 * (64 * Crp0 * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) *
            ((2 : ℝ) ^ Mβ + 1)) +
          Crj * (2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) *
            (64 * Crp0 * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) ^ 2 *
            ((2 : ℝ) ^ Mβ + 1) +
            2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) *
              (64 * Crp0 * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS)))) *
        lg ^ (|Cg| * (((2 * Mβ + 4 : ℕ) : ℝ) + 5 * ((2 * k + 4 : ℕ) : ℝ)) +
          (CωS + Cbj + Cu) * ((2 * k + 4 : ℕ) : ℝ)) ≤ N ^ (3 / 4 : ℝ)) :
    CKs * ((∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTk n1 *
        ((((k - j' : ℕ) : ℝ) + 1) * ((Gz (j' - n1) * Λ) * Λ ^ (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTk n1 *
        ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
        ((((k - j' : ℕ) : ℝ) + 1) *
          (((2 ^ (k - j' + 2) * (∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
          (Gz i2 * (GzS (jp - 1) (j' - n1 - i2) + GzS jp (j' - n1 - i2))))) * Λ) * Λ ^
            (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
        ((((k - j' : ℕ) : ℝ) + 1) *
          ((2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
          (GV i2 * GzS jp (j' - n1 - i2))) * Λ ^ (k - j' + 1)))))) +
      (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
        ((((k - j' : ℕ) : ℝ) + 1) *
          ((2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
          (GV i2 * Gz (j' - n1 - i2))) * Λ ^ (k - j' + 1))))))) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 8  := by
  have hMX0 : 0 ≤ MX := by rw [hMXdef]; positivity
  have hpoly := time_rates_force_good_rem_ring_s_pot_6_aux_poly k Mβ jp hjMβ lg G Cg P γ Ckj Crj
      Crp0 CωS Cbj MX Lb1 Cu CKs hlog1 hGdef
    hGg1 hP1 hPG hγ1 hγG hCkj0 hCrj0 hCrp1 hCωS0 hCb0 hCu0 hCKs0 hMXdef hLb1
  exact time_rates_force_good_rem_ring_s_pot_6_aux_glueCore k j' Mβ jp hj'k hjMβ N lg G L P γ Ckj
      Crj Crp0 CωS Cbj ν σ E₁ T2 Φ Λ MX Lb1
    Cu CKs β Cω Aker Aω Gz GV KTk KTw GzS hN1 hlog1 hGg1 hβ0 hβ80 hexpo hL1 hP1 hγ1 hCkj0 hCrj0
      hCrp1 hCω0 hCωle hCωS0 hCb0 hCu0
    hCKs0 hν0 hνG hσ0 hσG hE0 hE hT2 hMX0 hLb1 hΦdef hΛdef hAker hAωdef hGzdef hGzSdef
      hGVdef hKTk hKTw
    (le_trans (by linarith [hpoly]) habs)

end Layer
end Ring
end EulerBlowup
