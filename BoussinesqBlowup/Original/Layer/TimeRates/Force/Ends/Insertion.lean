/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Original.Layer.TimeRates.Shear.NonlocalShear
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import PDE.FDeriv.PartialDeriv.Support.Iterated

import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory
public import BoussinesqBlowup.Original.Layer.TimeRates.T3.PhaseRows.Leibniz

/-!
# Ingredients of the time rates of the insertion force

Pointwise derivative bounds on a set containing the support give `C^i` norm bounds
(`time_rates_force_ends_aux_cn_of_rows`), and one packet `g cos(N X + ϑ)` has time rows from those
of `g` and of its phase (`time_rates_force_ends_aux_packet_rows`,
`time_rates_force_ends_aux_phase_rows`). The ramp derivative and the seed have bounded time rows
(`time_rates_force_ends_aux_ramp`, `time_rates_force_ends_aux_seed`), and the insertion force is
the ramp derivative times the evolved seed, supported inside the ball of radius `γ* ℓ`
(`time_rates_force_ends_aux_insF_eq`, `time_rates_force_ends_aux_insF_zero`). One master constant
dominates every constant of the insertion force estimate (`time_rates_force_ends_aux_master`).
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

/-- Time rows of one packet `g cos(N X + ϑ)`. The inputs are the Leibniz kit of the oscillating
factor (`twistRe`, `twistIm` and their bounds), the product bound of Lemma 4.5 in `C^m`, and the
bound on the Biot–Savart velocity of a packet. If the phase `X` and the envelope `g` have derivative
rows `Φ₁ ν^|w| Θ^n'` and `U ν^|w| Θ^n'` on the ball of radius `2ℓ'`, and `g` vanishes outside radius
`r₁ < ℓ'`, then for `j' ≤ jtop` the `j'`-th time derivative of the packet is smooth and supported in
the closed ball of radius `r₁`.

Its `C^m` norm is at most `2 C45 (γ + CX)^e45 Cpl (1 + NΦ₁)^j' U Θ^j' Σ_i ν^i N^(m-i)`, and the
velocity norm of its Biot–Savart velocity at most
`2 Cv (γ + CX)^ev Cpl (1 + NΦ₁)^j' U Θ^j' (N^m / N + (2N)^m (ν/N)^(Mb+1))`. -/
theorem time_rates_force_ends_aux_packet_rows
    (jtop itop Mb : ℕ) (Cpl : ℝ)
    (hCpl0 : 0 ≤ Cpl)
    (hCpl : ∀ {a b : ℝ}, a < b → ∀ (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ),
      EnvSmooth (Icc a b) φ → EnvSmooth (Icc a b) Tr → EnvSmooth (Icc a b) Ti → 0 ≤ N →
      ∀ n ≤ jtop,
        EnvSmooth (Icc a b) (twistRe (Icc a b) N φ Tr Ti n) ∧
        EnvSmooth (Icc a b) (twistIm (Icc a b) N φ Tr Ti n) ∧
        (∀ (ϑ : ℝ), ∀ t ∈ Icc a b, ∀ (y : R2),
          iteratedDerivWithin n (fun s ↦
            Real.cos (N * φ s y + ϑ) * Tr s y - Real.sin (N * φ s y + ϑ) * Ti s y)
              (Icc a b) t =
            Real.cos (N * φ t y + ϑ) * twistRe (Icc a b) N φ Tr Ti n t y -
              Real.sin (N * φ t y + ϑ) * twistIm (Icc a b) N φ Tr Ti n t y) ∧
        (∀ t ∈ Icc a b, ∀ (y : R2), (∀ s ∈ Icc a b, Tr s y = 0 ∧ Ti s y = 0) →
          twistRe (Icc a b) N φ Tr Ti n t y = 0 ∧ twistIm (Icc a b) N φ Tr Ti n t y = 0) ∧
        ∀ (V : Set R2) (Φ₁ ν Θ U : ℝ), IsOpen V → 0 ≤ Φ₁ → 1 ≤ ν → 1 ≤ Θ → 0 ≤ U →
          (∀ n', 1 ≤ n' → n' ≤ jtop → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop → ∀ y ∈ V,
            |iteratedPartialDeriv w (fun x ↦
                iteratedDerivWithin n' (fun s ↦ φ s x) (Icc a b) t) y| ≤
              Φ₁ * ν ^ w.length * Θ ^ n') →
          (∀ n' ≤ jtop, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop → ∀ y ∈ V,
            |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Tr s x) (Icc a b) t)
                y| ≤ U * ν ^ w.length * Θ ^ n' ∧
            |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Ti s x) (Icc a b) t)
                y| ≤ U * ν ^ w.length * Θ ^ n') →
          ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop → ∀ y ∈ V,
            |iteratedPartialDeriv w (twistRe (Icc a b) N φ Tr Ti n t) y| ≤
                Cpl * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n ∧
            |iteratedPartialDeriv w (twistIm (Icc a b) N φ Tr Ti n t) y| ≤
                Cpl * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n)
    (m : ℕ) (C45 : ℝ) (e45 : ℕ) (hC45 : 0 ≤ C45)
    (h45 : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
        ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
        Analysis.cnorm m (fun x ↦ g x * Real.sin (phaseΦ N l X ϑ x)) ≤
            ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (m + 1),
                Analysis.cn i g * (N * l) ^ (m - i)) ∧
          Analysis.cnorm m (fun x ↦ g x * Real.cos (phaseΦ N l X ϑ x)) ≤
            ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (m + 1),
                Analysis.cn i g * (N * l) ^ (m - i)))
    (Cv : ℝ) (ev : ℕ) (hCv : 0 ≤ Cv)
    (hvel : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHyp g ℓ' G0 lam (N * l) (m + 2 * Mb + 2) → ∀ ϑ : ℝ,
          velCnorm m (biotSavart (packet N l X ϑ g)) ≤
            ENNReal.ofReal (Cv * (γ + CX) ^ ev * G0 *
                ((N * l) ^ m / (N * l) + (2 * N * l) ^ m * (lam / (N * l)) ^ (Mb + 1))))
    {a b : ℝ} (hab : a < b) (X g : ℝ → R2 → ℝ) (N γ CX ℓ' r₁ Φ₁ ν Θ U : ℝ) (M : ℕ) (ϑ : ℝ)
    (hX : EnvSmooth (Icc a b) X) (hg : EnvSmooth (Icc a b) g)
    (hph : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ')
    (hΦ₁ : 0 ≤ Φ₁) (hν : 1 ≤ ν) (hνN : ν ≤ N) (hνℓ : 1 ≤ ν * ℓ') (hΘ : 1 ≤ Θ) (hU : 0 ≤ U)
                (hr₁ : r₁ < ℓ')
    (him : m + 2 * Mb + 2 ≤ itop)
    (hXr : ∀ n', 1 ≤ n' → n' ≤ jtop → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop →
                ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ X s x) (Icc a b) t) y| ≤
          Φ₁ * ν ^ w.length * Θ ^ n')
    (hgr : ∀ n' ≤ jtop, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop →
          ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ g s x) (Icc a b) t) y| ≤
          U * ν ^ w.length * Θ ^ n')
    (hgz : ∀ s ∈ Icc a b, ∀ y : R2, r₁ < ‖y‖ → g s y = 0) :
    ∀ j' ≤ jtop, ∀ t ∈ Icc a b,
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦
          g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ∧
      HasCompactSupport (fun x ↦
          iteratedDerivWithin j' (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ∧
      tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦
          g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ⊆ Metric.closedBall (0 : R2) r₁ ∧
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦
          g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ≤
        ENNReal.ofReal (2 * (C45 * (γ + CX) ^ e45 *
          ((Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
            ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i)))) ∧
      velCnorm m (biotSavart (fun x ↦
          iteratedDerivWithin j' (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t)) ≤
        ENNReal.ofReal (2 * (Cv * (γ + CX) ^ ev * (Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
          (N ^ m / N + (2 * N) ^ m * (ν / N) ^ (Mb + 1)))) := by
  have hP := Lit.potential_theory_R2
  have hN : 1 ≤ N := by linarith
  intro j' hj' t ht
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨hPs, hQs, hid, hvan, hrows⟩ :=
    hCpl hab X g (fun _ _ ↦ (0 : ℝ)) N hX hg contDiffOn_const hN0 j' hj'
  have hV : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  have hrw := hrows (Metric.ball (0 : R2) (2 * ℓ')) Φ₁ ν Θ U hV hΦ₁ hν hΘ hU hXr
      (fun n' hn' t' ht' w hw y hy ↦ by
    refine ⟨hgr n' hn' t' ht' w hw y hy, ?_⟩
    have e : (fun _ : R2 ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t') =
        fun _ ↦ 0 := by
      norm_num
    rw [e, Analysis.iterPartial_zero w]
    simp only [abs_zero]; positivity) t ht
  set P : R2 → ℝ := twistRe (Icc a b) N X g (fun _ _ ↦ (0 : ℝ)) j' t with hPdef
  set Q : R2 → ℝ := twistIm (Icc a b) N X g (fun _ _ ↦ (0 : ℝ)) j' t with hQdef
  set G0 : ℝ := Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j' with hG0def
  have hG00 : 0 ≤ G0 := by positivity
  have hϕ : ∀ (θ₀ : ℝ) (x : R2), phaseΦ N 1 (X t) θ₀ x = N * X t x + θ₀ := fun θ₀ x ↦ by
    simp [phaseΦ, phiL]
  have hF :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) =
      fun x ↦ packet N 1 (X t) ϑ P x + packet N 1 (X t) (ϑ + Real.pi / 2) Q x := by
    funext x
    have e1 : (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) = fun s ↦
        Real.cos (N * X s x + ϑ) * g s x - Real.sin (N * X s x + ϑ) * 0 := by
      funext s; ring
    rw [e1, hid ϑ t ht x]
    simp only [packet, hϕ, hPdef, hQdef]
    rw [show N * X t x + (ϑ + Real.pi / 2) = (N * X t x + ϑ) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
    ring
  have hPsm : ContDiff ℝ ∞ P := timeRows_recip_aux_slice hab _ hPs t ht
  have hQsm : ContDiff ℝ ∞ Q := timeRows_recip_aux_slice hab _ hQs t ht
  have hPQz : ∀ y : R2, r₁ < ‖y‖ → P y = 0 ∧ Q y = 0 := fun y hy ↦
    hvan t ht y (fun s hs ↦ ⟨hgz s hs y hy, rfl⟩)
  have hPt : tsupport P ⊆ Metric.closedBall (0 : R2) r₁ :=
    @Evolution.tsupport_subset_of_vanish P r₁ (fun y hy ↦ (hPQz y hy).1)
  have hQt : tsupport Q ⊆ Metric.closedBall (0 : R2) r₁ :=
    @Evolution.tsupport_subset_of_vanish Q r₁ (fun y hy ↦ (hPQz y hy).2)
  have hcb : Metric.closedBall (0 : R2) r₁ ⊆ Metric.ball (0 : R2) ℓ' :=
    Metric.closedBall_subset_ball hr₁
  have hℓ' : 0 < ℓ' := (hph t ht).ℓ'_pos
  have hbb : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hPc : HasCompactSupport P :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) r₁) (isClosed_tsupport _) hPt
  have hQc : HasCompactSupport Q :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) r₁) (isClosed_tsupport _) hQt
  have hPb := time_rates_force_ends_aux_cn_of_rows P _ ((hPt.trans hcb).trans hbb) G0 ν hG00 hν itop
    (fun w hw y hy ↦ by rw [hG0def]; exact (hrw w hw y hy).1.trans (le_of_eq (by ring)))
  have hQb := time_rates_force_ends_aux_cn_of_rows Q _ ((hQt.trans hcb).trans hbb) G0 ν hG00 hν itop
    (fun w hw y hy ↦ by rw [hG0def]; exact (hrw w hw y hy).2.trans (le_of_eq (by ring)))
  have hPE : EnvHyp P ℓ' G0 ν (N * (1 : ℕ)) (m + 2 * Mb + 2) :=
    ⟨hPsm, hPt.trans hcb, hG00, hν, by simpa using hνN, hνℓ, fun i hi ↦ hPb i (hi.trans him)⟩
  have hQE : EnvHyp Q ℓ' G0 ν (N * (1 : ℕ)) (m + 2 * Mb + 2) :=
    ⟨hQsm, hQt.trans hcb, hG00, hν, by simpa using hνN, hνℓ, fun i hi ↦ hQb i (hi.trans him)⟩
  have hcosm : ∀ θ₀ : ℝ, ContDiff ℝ ∞ (fun x ↦ Real.cos (phaseΦ N 1 (X t) θ₀ x)) := fun θ₀ ↦ by
    have hXs : ContDiff ℝ ∞ (X t) := timeRows_recip_aux_slice hab X hX t ht
    exact Real.contDiff_cos.comp
        ((contDiff_const.mul ((contDiff_const.mul hXs))).add contDiff_const)
  have hpk1 : ContDiff ℝ ∞ (packet N 1 (X t) ϑ P) := hPsm.mul (hcosm ϑ)
  have hpk2 : ContDiff ℝ ∞ (packet N 1 (X t) (ϑ + Real.pi / 2) Q) := hQsm.mul (hcosm _)
  have hpk1c : HasCompactSupport (packet N 1 (X t) ϑ P) := hPc.mul_right
  have hpk2c : HasCompactSupport (packet N 1 (X t) (ϑ + Real.pi / 2) Q) := hQc.mul_right
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hF]; exact hpk1.add hpk2
  · rw [hF]; exact hpk1c.add hpk2c
  · rw [hF]
    refine @Evolution.tsupport_subset_of_vanish _ r₁ (fun y hy ↦ ?_)
    simp only [packet, (hPQz y hy).1, (hPQz y hy).2, zero_mul, add_zero]
  · rw [hF, ← Analysis.cnormOn_univ]
    have h1 := (h45 (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl ϑ P hPsm (hPt.trans hcb)).2
    have h2 :=
      (h45 (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl (ϑ + Real.pi / 2) Q hQsm (hQt.trans hcb)).2
    have hcnP : ∀ i ∈ Finset.range (m + 1), Analysis.cn i P ≤ G0 * ν ^ i := fun i hi ↦ by
      have hi' : i ≤ itop := by have := Finset.mem_range.mp hi; omega
      have htop : Analysis.cnorm i P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hPb i hi')
      exact (Analysis.cnorm_le_ofReal_iff htop (by positivity)).1 (hPb i hi')
    have hcnQ : ∀ i ∈ Finset.range (m + 1), Analysis.cn i Q ≤ G0 * ν ^ i := fun i hi ↦ by
      have hi' : i ≤ itop := by have := Finset.mem_range.mp hi; omega
      have htop : Analysis.cnorm i Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQb i hi')
      exact (Analysis.cnorm_le_ofReal_iff htop (by positivity)).1 (hQb i hi')
    have hγCX : 0 ≤ γ + CX := by linarith [(hph t ht).one_le_γ, (hph t ht).CX_pos]
    have hS : ∀ (gg : R2 → ℝ), (∀ i ∈ Finset.range (m + 1), Analysis.cn i gg ≤ G0 * ν ^ i) →
        C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (m + 1),
          Analysis.cn i gg * (N * (1 : ℕ)) ^ (m - i) ≤
          C45 * (γ + CX) ^ e45 * (G0 * ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i)) := by
      intro gg hgg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Nat.cast_one, mul_one]
      calc Analysis.cn i gg * N ^ (m - i) ≤
            (G0 * ν ^ i) * N ^ (m - i) := mul_le_mul_of_nonneg_right (hgg i hi) (by positivity)
        _ = G0 * (ν ^ i * N ^ (m - i)) := by ring
    have hb0 : 0 ≤ C45 * (γ + CX) ^ e45 *
        (G0 * ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i)) := by positivity
    have h1' := h1.trans (ENNReal.ofReal_le_ofReal (hS P hcnP))
    have h2' := h2.trans (ENNReal.ofReal_le_ofReal (hS Q hcnQ))
    rw [← Analysis.cnormOn_univ] at h1' h2'
    refine (Evolution.cnormOn_add_le isOpen_univ hpk1.contDiffOn
        hpk2.contDiffOn hb0 hb0 h1' h2').trans
        (le_of_eq ?_)
    congr 1; ring
  · rw [hF, biotSavart_add _ _ hpk1 hpk1c hpk2 hpk2c]
    have hv1 := hvel (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl P G0 ν hPE ϑ
    have hv2 := hvel (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl Q G0 ν hQE (ϑ + Real.pi / 2)
    simp only [Nat.cast_one, mul_one] at hv1 hv2
    have hb0 : 0 ≤ Cv * (γ + CX) ^ ev * G0 * (N ^ m / N + (2 * N) ^ m * (ν / N) ^ (Mb + 1)) := by
      have hγCX : 0 ≤ γ + CX := by linarith [(hph t ht).one_le_γ, (hph t ht).CX_pos]
      positivity
    refine (velCnorm_add_le m _ _ (biotSavart_contDiff hP _ hpk1 hpk1c)
        (biotSavart_contDiff hP _ hpk2 hpk2c)).trans ?_
    refine (add_le_add hv1 hv2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hb0 hb0]
    congr 1; ring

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

/-- The coefficients of the insertion force in harmonic 1, slot 0, vanish outside a radius
`r₁ < γ* ℓ` at every time of the stage. -/
theorem time_rates_force_ends_aux_insF_zero (Pr : Profiles) (p : LayerParams) {κ : ℝ}
    {B : Background} (R : RecipeKin κ p.M B)
    (K : S4Const) (Nprev : ℝ) (hS : S4Hyp R p K) :
    ∃ r₁ : ℝ, r₁ < p.gammaStar * p.ell ∧ ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, r₁ < ‖y‖ →
      (insertionForce Pr p R Nprev).th.g 1 0 s y = 0 ∧
      (insertionForce Pr p R Nprev).om.g 1 0 s y = 0 := by
  obtain ⟨r', hr'1, hsub⟩ :=
    exists_lt_subset_ball (isClosed_tsupport Pr.f) Pr.hf.smooth.support_subset
  have hwf := hS.wf
  have hDc := continuousOn_D _ hwf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hNpos : 0 < p.N := p.N_pos
  have hell : 0 < p.ell := by unfold LayerParams.ell; exact Real.rpow_pos_of_pos hNpos _
  have hγ : 0 < p.gammaStar := by
    have h1 := hS.deform B.tIn htIn B.tIn htIn
    rw [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
    linarith
  have hr0 : max r' 0 < 1 := max_lt hr'1 one_pos
  refine ⟨p.gammaStar * p.ell * max r' 0, ?_, fun s hs y hy ↦ ?_⟩
  · calc p.gammaStar * p.ell * max r' 0 <
          p.gammaStar * p.ell * 1 := mul_lt_mul_of_pos_left hr0 (mul_pos hγ hell)
      _ = p.gammaStar * p.ell := mul_one _
  obtain ⟨hθ, hω, -⟩ := insertionForce_coef Pr p R Nprev s y
  suffices hf0 : Pr.f (p.ell⁻¹ • R.backLabel s B.tIn y) = 0 by grind
  by_contra hne
  have hmem : p.ell⁻¹ • R.backLabel s B.tIn y ∈ Metric.ball (0 : R2) r' :=
    hsub (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hell,
      inv_mul_lt_iff₀ hell] at hmem
  have hinv : R.Phi s B.tIn (R.Phi B.tIn s y) = y := by
    have h := linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow B.tIn htIn s hs
    simpa using DFunLike.congr_fun h y
  have hy' : ‖y‖ ≤ p.gammaStar * ‖R.Phi B.tIn s y‖ := by
    conv_lhs => rw [← hinv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hS.deform B.tIn htIn s hs) (norm_nonneg _))
  have hbl : R.backLabel s B.tIn y = R.Phi B.tIn s y := rfl
  rw [hbl] at hmem
  have : ‖y‖ < p.gammaStar * (p.ell * r') := hy'.trans_lt (mul_lt_mul_of_pos_left hmem hγ)
  have : p.gammaStar * (p.ell * r') ≤ p.gammaStar * p.ell * max r' 0 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_pos hγ hell).le
  linarith

/-- The insertion force in coordinates: its coefficients in harmonic 1, slot 0, are the ramp
derivative times those of the evolved seed, and the good force of piece 0 is that coefficient times
a cosine of `N X` with the slot phase, shifted by `-π/2` for the temperature. -/
theorem time_rates_force_ends_aux_insF_eq (Pr : Profiles) (p : LayerParams) {κ : ℝ}
    {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ) :
    ((insertionForce Pr p R Nprev).th.g 1 0 = fun s x ↦
      rampDeriv Pr B Nprev s * (solOp R p.N B.tIn (seedMode Pr p)).th.g 1 0 s x) ∧
    ((insertionForce Pr p R Nprev).om.g 1 0 = fun s x ↦
      rampDeriv Pr B Nprev s * (solOp R p.N B.tIn (seedMode Pr p)).om.g 1 0 s x) ∧
    (∀ s x, FgoodTh Pr p R Nprev 0 s x =
      (insertionForce Pr p R Nprev).th.g 1 0 s x *
        Real.cos (p.N * R.X s x + (Analysis.slotPhase 0 - Real.pi / 2))) ∧
    (∀ s x, FgoodOm Pr p R Nprev 0 s x = (insertionForce Pr p R Nprev).om.g 1 0 s x *
      Real.cos (p.N * R.X s x + Analysis.slotPhase 0)) := by
  refine ⟨rfl, rfl, fun s x ↦ ?_, fun s x ↦ ?_⟩
  · have h := congrFun (insertionForce_real Pr p R Nprev s).1 x
    rw [show FgoodTh Pr p R Nprev 0 s x =
        Pres2.realTh R.X p.N (insertionForce Pr p R Nprev) s x from by simp [FgoodTh], h,
      ← Real.cos_sub_pi_div_two]
    simp only [Pres2.phase, Nat.cast_one, mul_one]
    ring_nf
  · have h := congrFun (insertionForce_real Pr p R Nprev s).2 x
    rw [show FgoodOm Pr p R Nprev 0 s x =
        Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) s x from by simp [FgoodOm], h]
    simp only [Pres2.phase, Nat.cast_one, mul_one]

/-- Arithmetic for the temperature part of the insertion force: when `j' + m = m₀`,
`1 + NΦ₁ ≤ S N^(1-2b)`, `Θ ≤ S L N^(2b)`, `ν ≤ N` and the amplitude is `U ≤ KU S N^(-1-m₀)`, the
`C^m` bound of `time_rates_force_ends_aux_packet_rows` is at most a constant times
`S^(e+2j'+1) L^j' N^(-1)`. -/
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
`Mb ≥ 1`, `ν ≤ S N^(2b)` and the amplitude is `U ≤ KU S N N^(-1-m₀)`, the velocity bound of
`time_rates_force_ends_aux_packet_rows` is at most a constant times `S^(e+2j'+Mb+2) L^j' N^(-1)`. -/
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
