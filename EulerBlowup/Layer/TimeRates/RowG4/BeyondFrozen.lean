/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen

public import EulerBlowup.Layer.TimeRates.PresRows
import CAS.CEGA
public import EulerBlowup.Layer.Velocity.Bounds
import BoussinesqBlowup.Layer.TimeRates.T3.FrozenRows

/-!
# Time rows of the beyond-frozen velocity coefficients

A jointly smooth stand-in `ρ` for `1 / r` at a moving node has time rows
(`timeRows_wring_s_cyl_5_aux_rho`), and so do the products `ρ A` by the Leibniz rule. The
beyond-frozen velocity coefficients `wSRing` and `wCRing` of an envelope family are jointly
smooth, and in components they are the parallel part of the amplitude beyond `a₀` plus a
perpendicular part (`timeRows_wring_s_pot_5_aux_ident`). Their time rows follow
(`timeRows_wring_s_pot_5_aux_main`).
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

/-- Time rows of `q ∂_i X` on the ball of radius `3 ℓ' / 2`:
`KF (2 γ + CX + Ξ₀) ^ eF μ ^ |w| Θ ^ n`. -/
private theorem timeRows_wring_s_cyl_5_aux_Frows (rg : RingGeom) (jm m : ℕ) :
    ∃ KF : ℝ, 0 ≤ KF ∧ ∃ eF : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∀ (q : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) q →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y * Layer.gradSq (X t) y = 1) →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q t y| ≤ 9) →
      ∀ (i : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) y| ≤
          KF * (2 * γ + CX + Ξ₀) ^ eF * μ ^ w.length * Θ ^ n := by
  obtain ⟨Q, hQ, e, h⟩ := Layer.PhaseRows0.frozen_Frows jm m
  exact ⟨Q, hQ, e, fun hab X M γ CX ℓ' Ξ₀ μ Θ hX ↦
      h hab X γ CX ℓ' Ξ₀ μ Θ (phaseRows0_of_phaseRegimeRing rg hab.le hX)⟩

/-- The node radius in coordinates: `r₀ + xc 1 + y 1`. -/
private theorem timeRows_wring_s_cyl_5_aux_radN (rg : RingGeom) (xc y : R2) :
    rg.radN xc y = rg.r₀ + xc 1 + y 1 := by
  cas

/-- Iterated time derivatives commute with a fixed continuous linear map. -/
private theorem timeRows_wring_s_cyl_5_aux_clm {a b : ℝ} (hab : a < b)
    (Lf : R2 →L[ℝ] ℝ) (f : ℝ → R2)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) : ∀ n : ℕ,
    EqOn (iteratedDerivWithin n (fun s ↦ Lf (f s)) (Icc a b)) (fun t ↦
      Lf (iteratedDerivWithin n f (Icc a b) t)) (Icc a b)
  | 0 => fun t _ ↦ by simp
  | n + 1 => by
    intro t ht
    have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have ih := timeRows_wring_s_cyl_5_aux_clm hab Lf f hf n
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih ht), iteratedDerivWithin_succ]
    have hg : DifferentiableWithinAt ℝ (iteratedDerivWithin n f (Icc a b)) (Icc a b) t :=
      (hf.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n)) hU) t ht
    exact (Lf.hasFDerivAt.comp_hasDerivWithinAt t hg.hasDerivWithinAt).derivWithin (hU t ht)

/-- A jointly smooth stand-in `ρ` for `1 / r` at a moving node on the ball of radius `2 ℓ'`, with
time rows `Kρ Ξc ^ eρ Θ ^ n`. -/
private theorem timeRows_wring_s_cyl_5_aux_rho (rg : RingGeom) (jm m : ℕ) :
    ∃ Kρ : ℝ, 0 ≤ Kρ ∧ ∃ eρ : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (ℓ' Θ Ξc : ℝ), 0 < ℓ' → ℓ' ≤ rg.R₀ / 2 → 1 ≤ Θ → 1 ≤ Ξc →
      (∀ n, 1 ≤ n → n ≤ jm → ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
      ∃ ρ : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) ρ ∧
        (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), ρ t y = (rg.radN (xc t) y)⁻¹) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
        ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ ρ s x) (Icc a b) t) y| ≤
              Kρ * Ξc ^ eρ * Θ ^ n := by
  obtain ⟨Q, hQ, e, hrec⟩ := Layer.timeRows_recip jm m
  set B₀ : ℝ := 2 * rg.r₀ + 2 / rg.r₀ + 1 with hB₀
  have hr0 : 0 < rg.r₀ := rg.r₀_pos
  have h2r : 0 < 2 / rg.r₀ := by positivity
  have hB₀1 : 1 ≤ B₀ := by rw [hB₀]; linarith
  refine ⟨Q * B₀ ^ e, by positivity, e, ?_⟩
  intro a b hab xc hok hxc ℓ' Θ Ξc hℓ hℓR hΘ hΞc hrows
  have hRr : rg.R₀ ≤ rg.r₀ / 4 := rg.R₀_le
  have hxc1 : ∀ t ∈ Icc a b, |xc t 1| ≤ rg.r₀ / 8 := by
    intro t ht
    have h1 : |xc t 1| ≤ ‖xc t‖ := by
      have := PiLp.norm_apply_le (xc t) 1; rwa [Real.norm_eq_abs] at this
    have h2 := hok t ht; unfold RingGeom.NodeOK at h2
    linarith
  set f : ℝ → R2 → ℝ := fun s y ↦ rg.radN (xc s) y
  have hfeq : ∀ s y, f s y = rg.r₀ + xc s 1 + y 1 :=
    fun s y ↦ timeRows_wring_s_cyl_5_aux_radN rg (xc s) y
  have hy1 : ∀ y ∈ Metric.ball (0 : R2) (3 * ℓ'), |y 1| ≤ 3 * rg.r₀ / 8 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have := PiLp.norm_apply_le y 1; rw [Real.norm_eq_abs] at this
    linarith
  have hfpos : ∀ s ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 * ℓ'), rg.r₀ / 2 ≤ f s y ∧
      f s y ≤ 2 * rg.r₀ := by
    grind
  have hproj : ContDiff ℝ ∞ (fun y : R2 ↦ y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hxc1s : ContDiffOn ℝ ∞ (fun s ↦ xc s 1) (Icc a b) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxc
  have hfs : Layer.EnvSmooth (Icc a b) f := by
    have : f = fun s y ↦ rg.r₀ + xc s 1 + y 1 := by funext s y; exact hfeq s y
    rw [this]
    exact (contDiffOn_const.add (hxc1s.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1)).add
      (hproj.comp_contDiffOn contDiffOn_snd)
  let χ : ContDiffBump (0 : R2) := ⟨2 * ℓ', 5 / 2 * ℓ', by positivity, by linarith⟩
  set ρ : ℝ → R2 → ℝ := fun s y ↦ χ y * (f s y)⁻¹
  have hρs : Layer.EnvSmooth (Icc a b) ρ := by
    intro z hz
    by_cases hin : z.2 ∈ Metric.ball (0 : R2) (3 * ℓ')
    · have hsub : Icc a b ×ˢ Metric.ball (0 : R2) (3 * ℓ') ⊆
          Icc a b ×ˢ (univ : Set R2) := prod_mono le_rfl (subset_univ _)
      have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * (f z.1 z.2)⁻¹)
          (Icc a b ×ˢ Metric.ball (0 : R2) (3 * ℓ')) := by
        refine ((χ.contDiff.comp contDiff_snd).contDiffOn).mul ((hfs.mono hsub).inv ?_)
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        have := (hfpos s hs x hx).1
        change f s x ≠ 0
        linarith
      have hnhds : Icc a b ×ˢ Metric.ball (0 : R2) (3 * ℓ') ∈ 𝓝[Icc a b ×ˢ univ] z := by
        have h1 : (univ : Set ℝ) ×ˢ Metric.ball (0 : R2) (3 * ℓ') ∈ 𝓝 z :=
          (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hin⟩
        have h2 : Icc a b ×ˢ (univ : Set R2) ∈ 𝓝[Icc a b ×ˢ univ] z := self_mem_nhdsWithin
        filter_upwards [nhdsWithin_le_nhds h1, h2] with w hw1 hw2
        exact ⟨hw2.1, hw1.2⟩
      exact (hsm z ⟨hz.1, hin⟩).mono_of_mem_nhdsWithin hnhds
    · have hfar : 5 / 2 * ℓ' < ‖z.2‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hin; linarith
      have hopen : IsOpen {p : ℝ × R2 | 5 / 2 * ℓ' < ‖p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      have hev : (fun z : ℝ × R2 ↦ χ z.2 * (f z.1 z.2)⁻¹) =ᶠ[𝓝[Icc a b ×ˢ univ] z] fun _ ↦ 0 := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hfar)] with p hp
        have hχ : χ p.2 = 0 := by
          have : p.2 ∉ Function.support χ := by
            rw [χ.support_eq, Metric.mem_ball, dist_zero_right, not_lt]
            exact le_of_lt hp
          simpa [Function.mem_support] using this
        simp [hχ]
      have hz0 : χ z.2 * (f z.1 z.2)⁻¹ = 0 := by
        have : z.2 ∉ Function.support χ := by
          rw [χ.support_eq, Metric.mem_ball, dist_zero_right, not_lt]; exact le_of_lt hfar
        have hχ : χ z.2 = 0 := by simpa [Function.mem_support] using this
        simp [hχ]
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev hz0
  have hV : Metric.ball (0 : R2) (2 * ℓ') ⊆ Metric.ball (0 : R2) (3 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hχ1 : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), χ y = 1 := fun y hy ↦
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hρV : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), ρ t y = (rg.radN (xc t) y)⁻¹ := by
    grind
  refine ⟨ρ, hρs, hρV, ?_⟩
  set Bc : ℝ := B₀ * Ξc with hBc
  have hBc1 : 1 ≤ Bc := by rw [hBc]; exact one_le_mul_of_one_le_of_one_le hB₀1 hΞc
  have hprod : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), ρ t y * f t y = 1 := by grind
  have hρB : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |ρ t y| ≤ Bc := by
    intro t ht y hy
    rw [hρV t ht y hy]
    obtain ⟨h1, _⟩ := hfpos t ht y (hV hy)
    have hfp : 0 < f t y := by linarith
    rw [show rg.radN (xc t) y = f t y from rfl, abs_of_pos (inv_pos.2 hfp)]
    calc (f t y)⁻¹ ≤ (rg.r₀ / 2)⁻¹ := by
          exact inv_anti₀ (by positivity) h1
      _ = 2 / rg.r₀ := by rw [inv_div]
      _ ≤ B₀ := by rw [hB₀]; linarith
      _ ≤ Bc := by rw [hBc]; exact le_mul_of_one_le_right (by linarith) hΞc
  have hfrows : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          Bc * (1 : ℝ) ^ w.length * Θ ^ n := by
    intro n hn t ht w hw y hy
    rw [one_pow, mul_one]
    have hΘn : 1 ≤ Θ ^ n := one_le_pow₀ hΘ
    have hBΘ : Bc ≤ Bc * Θ ^ n := le_mul_of_one_le_right (by linarith) hΘn
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have h0 : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ f s x) (Icc a b) t) = fun x ↦
          rg.r₀ + xc t 1 + x 1 := by
        cas
      rw [h0]
      rcases w with _ | ⟨j, w'⟩
      · obtain ⟨h1, h2⟩ := hfpos t ht y (hV hy)
        rw [hfeq] at h1 h2
        change |rg.r₀ + xc t 1 + y 1| ≤ Bc * Θ ^ 0
        rw [pow_zero, mul_one, abs_of_pos (by linarith)]
        calc rg.r₀ + xc t 1 + y 1 ≤ 2 * rg.r₀ := h2
          _ ≤ B₀ := by rw [hB₀]; linarith
          _ ≤ Bc := by rw [hBc]; exact le_mul_of_one_le_right (by linarith) hΞc
      · have hpd : ∀ i : Fin 2, ∂[i] (fun x : R2 ↦ rg.r₀ + xc t 1 + x 1) = fun _ ↦
            if i = 1 then 1 else 0 := by
          intro i; funext x
          have h : HasFDerivAt (fun x : R2 ↦ rg.r₀ + xc t 1 + x 1)
              (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
            ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt).const_add (rg.r₀ + xc t 1)
          rw [PDE.partialDeriv, h.fderiv]
          fin_cases i <;> simp
        have hlast : ∀ (v : List (Fin 2)) (i : Fin 2), iteratedPartialDeriv (v ++ [i])
            (fun x : R2 ↦ rg.r₀ + xc t 1 + x 1) =
            iteratedPartialDeriv v (fun _ ↦ if i = 1 then (1 : ℝ) else 0) := by
          intro v i; rw [Analysis.iterPartial_append]; show iteratedPartialDeriv v
              (iteratedPartialDeriv [i] _) = _
          congr 1; simp only [iteratedPartialDeriv_word]; exact hpd i
        obtain ⟨v, i, hvi⟩ : ∃ (v : List (Fin 2)) (i : Fin 2), j :: w' = v ++ [i] := by
          have hne : (j :: w') ≠ [] := List.cons_ne_nil _ _
          exact ⟨(j :: w').dropLast, (j :: w').getLast hne, (List.dropLast_append_getLast hne).symm⟩
        rw [hvi, hlast v i]
        rcases v with _ | ⟨j', v'⟩
        · simp only [iteratedPartialDeriv_word]; split_ifs <;> simp <;> linarith
        · rw [BoussinesqBlowup.Evolution.cnormOn_const_le_aux _ j' v'];
              simp only [abs_zero]; positivity
    · have hconst : (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) =
          fun _ ↦ iteratedDerivWithin n xc (Icc a b) t 1 := by
        funext x
        have h1 : (fun s ↦ f s x) = fun s ↦
            (rg.r₀ + x 1) + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (xc s) := by
          funext s; rw [hfeq]; simp [EuclideanSpace.proj]; ring
        rw [h1, iteratedDerivWithin_const_add hnpos]
        exact timeRows_wring_s_cyl_5_aux_clm hab _ xc hxc n ht
      rw [hconst]
      rcases w with _ | ⟨j, w'⟩
      · simp only [iteratedPartialDeriv_word]
        have h1 : |iteratedDerivWithin n xc (Icc a b) t 1| ≤
            ‖iteratedDerivWithin n xc (Icc a b) t‖ := by
          have := PiLp.norm_apply_le (iteratedDerivWithin n xc (Icc a b) t) 1;
              rwa [Real.norm_eq_abs] at this
        calc _ ≤ ‖iteratedDerivWithin n xc (Icc a b) t‖ := h1
          _ ≤ Ξc * Θ ^ n := hrows n hnpos hn t ht
          _ ≤ Bc * Θ ^ n := by nlinarith
      · rw [BoussinesqBlowup.Evolution.cnormOn_const_le_aux _ j w'];
            simp only [abs_zero]; positivity
  have hres := hrec hab ρ f (Metric.ball (0 : R2) (2 * ℓ')) Bc 1 Θ Metric.isOpen_ball hρs hfs hBc1
      le_rfl hΘ hprod hρB hfrows
  intro n hn t ht w hw y hy
  have h := hres n hn t ht w hw y hy
  rw [one_pow, mul_one] at h
  refine h.trans ?_
  have : Bc ^ e = B₀ ^ e * Ξc ^ e := by rw [hBc, mul_pow]
  rw [this]
  have : 0 ≤ Θ ^ n := by positivity
  nlinarith [le_refl (Q * (B₀ ^ e * Ξc ^ e) * Θ ^ n)]

/-- Time rows of `ρ A` from those of `ρ` and `A`, by the Leibniz rule. -/
private theorem timeRows_wring_s_cyl_5_aux_rhoMul {a b : ℝ} (hab : a < b) {S : Set R2}
    (hS : IsOpen S)
    (ρ A : ℝ → R2 → ℝ)
    (hρ : Layer.EnvSmooth (Icc a b) ρ) (hA : Layer.EnvSmooth (Icc a b) A) (n k : ℕ)
    (Rr U : ℕ → ℝ) (lam : ℝ)
    (hR0 : ∀ i ≤ n, 0 ≤ Rr i) (hlam : 1 ≤ lam) (t : ℝ) (ht : t ∈ Icc a b)
    (hρb : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦ ρ s x) (Icc a b) t) y| ≤ Rr n')
    (hAb : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ A s x) (Icc a b) t) y| ≤
          U n' * lam ^ w.length) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ ρ s x * A s x) ∧
    ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ ρ s x * A s x) (Icc a b) t) y| ≤
        2 ^ w.length * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Rr i * U (n - i)) *
          lam ^ w.length := by
  refine ⟨hρ.mul hA, ?_⟩
  have hρb' : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ ρ s x) (Icc a b) t) y| ≤
          Rr n' * lam ^ w.length :=
    fun n' hn' w hw y hy ↦ (hρb n' hn' w hw y hy).trans
          (le_mul_of_one_le_right (hR0 n' hn') (one_le_pow₀ hlam))
  exact Layer.timeRows_quad_pres_aux_leib2 hab hS ρ A hρ hA n k Rr U lam t ht hρb' hAb

/-- The beyond-frozen velocity coefficients `wSRing` and `wCRing` of an envelope family with time
rows are jointly smooth. -/
private theorem timeRows_wring_s_cyl_5_aux_smooth (rg : RingGeom) (jm imax : ℕ) :
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      ∀ (K : ℕ) (k : Fin 2), Layer.EnvSmooth (Icc a b) (fun s x ↦
        wSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ wCRing rg (xc s) N l (X s) (g s) K x k) := by
  intro a b hab xc hok hxc X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G lam hE
      hμlam hrlam K k
  obtain ⟨C, _, eV, hv⟩ := timeRows_vring rg jm imax
  have h4 :=
    (hv hab xc hok hxc X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G lam hE hμlam hrlam).1 K k
  have hvS : Layer.EnvSmooth (Icc a b) (fun s x ↦ vSRing rg (xc s) N l (X s) (g s) K x k) :=
    (h4.1).add h4.2.2.1
  have hvC : Layer.EnvSmooth (Icc a b) (fun s x ↦ vCRing rg (xc s) N l (X s) (g s) K x k) :=
    (h4.2.1).add h4.2.2.2.1
  have hXs : Layer.EnvSmooth (Icc a b) X := hXr.1
  have hgS : Layer.EnvSmooth (Icc a b) g := hE.1
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hC' : (fun s x ↦ wCRing rg (xc s) N l (X s) (g s) K x k) =
      fun s x ↦ vCRing rg (xc s) N l (X s) (g s) K x k := by rfl
  refine ⟨?_, by rw [hC']; exact hvC⟩
  have hpdS : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd i (X s) 0) (Icc a b) := fun i ↦
    (Layer.timeRows_recip_aux_pd X hXs i).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦
      ⟨hs, mem_univ _⟩
  have hgs9 : ∀ s ∈ Icc a b, 1 / 9 ≤ Layer.gradSq (X s) 0 := fun s hs ↦
    (timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX s hs).2.2 0
      (Metric.mem_ball_self (by linarith [(hX s hs).ℓ'_pos]))
  have hnorm : ∀ s, ‖(l : ℝ) • (N • Layer.gradV (X s) 0)‖ ^ 2 =
      ((l : ℝ) * N) ^ 2 * Layer.gradSq (X s) 0 := by
    intro s
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hN0,
      EuclideanSpace.norm_eq, mul_pow, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Layer.gradV, e, Fin.sum_univ_two, Layer.gradSq, pd]
    ring
  set num : ℝ → ℝ := fun s ↦
      if k = 0 then -((l : ℝ) * (N * pd 1 (X s) 0)) else (l : ℝ) * (N * pd 0 (X s) 0) with hnum
  have hperp : ∀ s, Layer.perp ((l : ℝ) • (N • Layer.gradV (X s) 0)) k = num s := by
    intro s; rw [hnum]
    fin_cases k <;> simp [Layer.perp, Layer.gradV, e]
  have hnumS : ContDiffOn ℝ ∞ num (Icc a b) := by
    rw [hnum]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      exact (contDiffOn_const.mul (contDiffOn_const.mul (hpdS 1))).neg
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact contDiffOn_const.mul (contDiffOn_const.mul (hpdS 0))
  have hgsS : ContDiffOn ℝ ∞ (fun s ↦ Layer.gradSq (X s) 0) (Icc a b) := by
    have : (fun s ↦ Layer.gradSq (X s) 0) = fun s ↦ pd 0 (X s) 0 ^ 2 + pd 1 (X s) 0 ^ 2 := by
      funext s; rfl
    rw [this]; exact ((hpdS 0).pow 2).add ((hpdS 1).pow 2)
  have hden : ContDiffOn ℝ ∞ (fun s ↦ (((l : ℝ) * N) ^ 2 * Layer.gradSq (X s) 0)⁻¹) (Icc a b) := by
    refine (contDiffOn_const.mul hgsS).inv fun s hs ↦ ?_
    have := hgs9 s hs
    positivity
  set ck : ℝ → ℝ := fun s ↦ num s * (((l : ℝ) * N) ^ 2 * Layer.gradSq (X s) 0)⁻¹ with hck
  have hckS : ContDiffOn ℝ ∞ ck (Icc a b) := hnumS.mul hden
  have hS' : (fun s x ↦ wSRing rg (xc s) N l (X s) (g s) K x k) =
      fun s x ↦ vSRing rg (xc s) N l (X s) (g s) K x k - g s x * ck s := by
    funext s x
    rw [row_G4_aux_WS, hperp s, hnorm s, hck]
    ring
  rw [hS']
  exact hvS.sub (hgS.mul (hckS.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1))

/-- The beyond-frozen velocity coefficients in components: the parallel part of the amplitude beyond
`a₀` along `∇^⊥X` plus the perpendicular part. -/
private theorem timeRows_wring_s_pot_5_aux_ident (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ)
    (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ)
    (hl : 1 ≤ l) (g : R2 → ℝ)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (qt : R2 → ℝ)
    (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (Layer.gradSq X y)⁻¹) :
    (∀ y, wSRing rg xc N l X g K y 0 =
      g y / (N * l) * ((-1) * (qt y * pd 1 X y - qt 0 * pd 1 X 0)) +
      (((rg.radN xc y)⁻¹ * (N * l * ∑ k ∈ Finset.Ico 1 (K + 1),
        (aRing rg xc N (Layer.phiL l X) g k y).re)) *
          ((-1) * pd 1 X y) + vPerpSRing rg xc N l X g K y 0)) ∧
    (∀ y, wSRing rg xc N l X g K y 1 = g y / (N * l) * (1 * (qt y * pd 0 X y - qt 0 * pd 0 X 0)) +
      (((rg.radN xc y)⁻¹ * (N * l * ∑ k ∈ Finset.Ico 1 (K + 1),
        (aRing rg xc N (Layer.phiL l X) g k y).re)) *
          (1 * pd 0 X y) + vPerpSRing rg xc N l X g K y 1)) ∧
    (∀ y, wCRing rg xc N l X g K y 0 =
      ((rg.radN xc y)⁻¹ * (N * l * ∑ k ∈ Finset.Ico 1 (K + 1),
        (aRing rg xc N (Layer.phiL l X) g k y).im)) *
          ((-1) * pd 1 X y) + vPerpCRing rg xc N l X g K y 0) ∧
    (∀ y, wCRing rg xc N l X g K y 1 =
      ((rg.radN xc y)⁻¹ * (N * l * ∑ k ∈ Finset.Ico 1 (K + 1),
        (aRing rg xc N (Layer.phiL l X) g k y).im)) *
          (1 * pd 0 X y) + vPerpCRing rg xc N l X g K y 1) := by
  have hℓ := h.ℓ'_pos
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := (abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h).1
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hgs9 := one_ninth_le_gradSq_ring rg X M γ CX ℓ' h
  have hN0 : 0 < N := by linarith only [hN]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith only [hl1]
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.mem_ball_self (by linarith only [hℓ])
  have hgs0 : 0 < Layer.gradSq X 0 := by linarith only [hgs9 0 h0S]
  have hℓR : ℓ' ≤ rg.R₀ / 2 :=
    h.ℓ'_le.trans (by unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  have hpdφ : ∀ (k : Fin 2) (y : R2), pd k (Layer.phiL l X) y = l * pd k X y := by
    intro k y
    unfold pd
    have : fderiv ℝ (Layer.phiL l X) y = (l : ℝ) • fderiv ℝ X y := by
      unfold Layer.phiL; exact fderiv_const_mul (hXd y) (l : ℝ)
    rw [this]; rfl
  have hgsφ : ∀ y, Layer.gradSq (Layer.phiL l X) y = (l : ℝ) ^ 2 * Layer.gradSq X y := by
    intro y; unfold Layer.gradSq; rw [hpdφ 0 y, hpdφ 1 y]; ring
  have hsplit : ∀ y, ARing rg xc N (Layer.phiL l X) g K y =
      aRing rg xc N (Layer.phiL l X) g 0 y + ∑ k ∈ Finset.Ico 1 (K + 1),
        aRing rg xc N (Layer.phiL l X) g k y := by
    intro y
    unfold ARing
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
  have ha0re : ∀ y, (rg.radN xc y)⁻¹ * (N * l * (aRing rg xc N (Layer.phiL l X) g 0 y).re) =
      g y / (N * l) * qt y := by
    intro y
    by_cases hg0 : g y = 0
    · change (rg.radN xc y)⁻¹ *
          (N * l * (((rg.radN xc y * g y : ℝ) : ℂ) /
            ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ)).re) = _
      rw [hg0]; simp
    · have hyT : y ∈ tsupport g := subset_tsupport _ (Function.mem_support.2 hg0)
      have hyU : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ') :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))) hyT
      have hyS : y ∈ Metric.ball (0 : R2) (2 * ℓ') :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))) hyT
      have hyR : y ∈ Metric.ball (0 : R2) rg.R₀ :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓR, hℓ]))) hyT
      have hgs : 0 < Layer.gradSq X y := by linarith only [hgs9 y hyS]
      have hr : 0 < rg.radN xc y :=
        lt_of_lt_of_le (by linarith [rg.r₀_pos])
            (five_mul_r0_div_eight_le_radN rg xc hxc y hyR)
      change (rg.radN xc y)⁻¹ * (N * l *
          (((rg.radN xc y * g y : ℝ) : ℂ) /
            ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ)).re) = _
      rw [Complex.div_ofReal_re, Complex.ofReal_re, hgsφ y, hqV y hyU]
      field_simp
  have ha0im : ∀ y, (aRing rg xc N (Layer.phiL l X) g 0 y).im = 0 := by
    intro y
    change (((rg.radN xc y * g y : ℝ) : ℂ) /
        ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ)).im = 0
    rw [Complex.div_ofReal_im, Complex.ofReal_im]; simp
  have hn : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 = ((l : ℝ) * N) ^ 2 * Layer.gradSq X 0 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hN0,
      EuclideanSpace.norm_eq, mul_pow, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Layer.gradV, e, Fin.sum_univ_two, Layer.gradSq, pd]
    ring
  have hq0 : (Layer.gradSq X 0)⁻¹ = qt 0 :=
    (hqV 0 (Metric.mem_ball_self (by linarith only [hℓ]))).symm
  have hF0 : ∀ y, (g y / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) *
      (Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))) 0 =
      g y / (N * l) * ((-1) * pd 1 X 0 * qt 0) := by
    intro y; rw [hn, ← hq0]; simp [Layer.perp, Layer.gradV, e]; field_simp
  have hF1 : ∀ y, (g y / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) *
      (Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))) 1 =
      g y / (N * l) * (1 * pd 0 X 0 * qt 0) := by
    intro y; rw [hn, ← hq0]; simp [Layer.perp, Layer.gradV, e]; field_simp
  have hpg0 : ∀ y, (perpGrad X y) 0 = (-1) * pd 1 X y := by intro y; unfold perpGrad; simp [e]
  have hpg1 : ∀ y, (perpGrad X y) 1 = 1 * pd 0 X y := by intro y; unfold perpGrad; simp [e]
  have hre : ∀ y, (ARing rg xc N (Layer.phiL l X) g K y).re =
      (aRing rg xc N (Layer.phiL l X) g 0 y).re + ∑ k ∈ Finset.Ico 1 (K + 1),
        (aRing rg xc N (Layer.phiL l X) g k y).re := by
    intro y; rw [hsplit y, Complex.add_re, Complex.re_sum]
  have him : ∀ y, (ARing rg xc N (Layer.phiL l X) g K y).im =
      ∑ k ∈ Finset.Ico 1 (K + 1), (aRing rg xc N (Layer.phiL l X) g k y).im := by
    intro y; rw [hsplit y, Complex.add_im, Complex.im_sum, ha0im y, zero_add]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · have h1 := ha0re y
    unfold wSRing vSRing vParSRing
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, hre y, hF0 y]
    linear_combination ((-1) * pd 1 X y) * h1
  · have h1 := ha0re y
    unfold wSRing vSRing vParSRing
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, hre y, hF1 y]
    linear_combination (1 * pd 0 X y) * h1
  · unfold wCRing vCRing vParCRing
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, him y]
  · unfold wCRing vCRing vParCRing
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, him y]

/-- Derivatives of `s (h - h(0))` with `|s| = 1` on the ball of radius `3 ℓ' / 2` are at most
`3 KF ℓ' ν λ ^ |v|`. -/
private theorem timeRows_wring_s_pot_5_aux_Trows1 {h : R2 → ℝ} (hsm : ContDiff ℝ ∞ h)
    {ℓ' KF ν lam : ℝ} (hℓ : 0 < ℓ')
    (hKF : 0 ≤ KF) (hν : 1 ≤ ν) (hνlam : ν ≤ lam) (hlamℓ : 1 ≤ lam * ℓ') (kx : ℕ) (hkx : 1 ≤ kx)
    (hF : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ kx →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w h y| ≤ KF * ν ^ w.length)
    (s : ℝ) (hs1 : |s| = 1) :
    ∀ v : List (Fin 2), v.length ≤ kx → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ s * (h y - h 0)) y| ≤ 3 * KF * ℓ' * ν * lam ^ v.length := by
  have hlam1 : 1 ≤ lam := hν.trans hνlam
  have hν0 : 0 ≤ ν := by linarith
  have hd : Differentiable ℝ h := hsm.differentiable (by simp)
  have h1b : ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), ∀ k : Fin 2, |∂[k] h z| ≤ KF * ν := by
    intro z hz k
    have := hF [k] (by simp) (by simpa using hkx) z hz
    simpa [pow_one] using (show |∂[k] h z| ≤ KF * ν ^ ([k] : List (Fin 2)).length from this)
  have h0b : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |h y - h 0| ≤ 3 * ℓ' * KF * ν := by
    intro y hy
    have hm := Layer.timeRows_frozen_aux_mvt hd (r := 3 / 2 * ℓ') (B := KF * ν) (by positivity)
      (fun z hz k ↦ h1b z hz k) y hy
    calc _ ≤ 2 * (KF * ν) * (3 / 2 * ℓ') := hm
      _ = 3 * ℓ' * KF * ν := by ring
  intro v hv y hy
  rcases v with _ | ⟨k, v'⟩
  · change |s * (h y - h 0)| ≤ _
    rw [abs_mul, hs1, one_mul]
    simp only [List.length_nil, pow_zero, mul_one]
    calc |h y - h 0| ≤ 3 * ℓ' * KF * ν := h0b y hy
      _ = 3 * KF * ℓ' * ν := by ring
  · have hsplit : (fun y ↦ s * (h y - h 0)) = fun y ↦ s * h y + (-(s * h 0)) := by funext y; ring
    have hsn : ContDiff ℝ (k :: v').length (fun y ↦ s * h y) :=
      (contDiff_const.mul hsm).of_le (by exact_mod_cast le_top)
    have hcn : ContDiff ℝ (k :: v').length (fun _ : R2 ↦ -(s * h 0)) := contDiff_const
    rw [hsplit, Analysis.iterPartial_add hsn hcn (k :: v') le_rfl,
      Analysis.iterPartial_const _ (k :: v') (List.cons_ne_nil _ _),
        Analysis.iterPartial_const_mul]
    simp only [add_zero]
    rw [abs_mul, hs1, one_mul]
    have hb := hF (k :: v') (by simp) hv y hy
    refine hb.trans ?_
    set L := (k :: v').length
    have hνL : ν ^ L ≤ ν * lam ^ (L - 1) := by
      have : ν ^ L = ν * ν ^ (L - 1) := by rw [← pow_succ']; congr 1
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν0 hνlam _) hν0
    have hlamL : lam ^ (L - 1) ≤ ℓ' * lam ^ L := by
      have : ℓ' * lam ^ L = (lam * ℓ') * lam ^ (L - 1) := by grind
      rw [this]
      have h0 : 0 ≤ lam ^ (L - 1) := by positivity
      nlinarith
    calc KF * ν ^ L ≤ KF * (ν * lam ^ (L - 1)) := mul_le_mul_of_nonneg_left hνL hKF
      _ ≤ KF * (ν * (ℓ' * lam ^ L)) := by gcongr
      _ = 1 * KF * ℓ' * ν * lam ^ L := by ring
      _ ≤ 3 * KF * ℓ' * ν * lam ^ L := by gcongr; norm_num

/-- Time rows of the deviation of the leading parallel coefficient from its node value:
`KM (2 γ + CX + Ξ₀) ^ eM phaseConv G (μ² Θ) n / Nl ℓ' λ ^ |w|`. -/
private theorem timeRows_wring_s_pot_5_aux_Mrows (rg : RingGeom) (jm imax : ℕ) :
    ∃ KM : ℝ, 0 ≤ KM ∧ ∃ eM : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∀ (q : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) q →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y = (Layer.gradSq (X t) y)⁻¹) →
      ∀ (Nl : ℝ), 0 < Nl → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax → μ ≤ lam →
      ∀ (sg : ℝ), |sg| = 1 → ∀ (i : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤
        imax → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ g s x / Nl * (sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)))
              (Icc a b) t) y| ≤
          KM * (2 * γ + CX + Ξ₀) ^ eM *
            (Layer.phaseConv G (μ ^ 2 * Θ) n t / Nl * ℓ' * lam ^ w.length) := by
  obtain ⟨KF0, hKF0, eF0, hFr0⟩ := timeRows_wring_s_cyl_5_aux_Frows rg 0 (imax + 2)
  obtain ⟨KF1, hKF1, eF1, hFr1⟩ := timeRows_wring_s_cyl_5_aux_Frows rg jm (imax + 2)
  refine ⟨3 * (KF0 + KF1) * 2 ^ imax * 2 ^ jm, by positivity, eF0 + eF1, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr q hq hqV Nl hNl g G lam hg hμlam sg hsg i n hn t ht w hw y
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hℓ := (hX a ha).ℓ'_pos
  set Bc : ℝ := 2 * γ + CX + Ξ₀ with hBc
  have hBc1 : 1 ≤ Bc := by rw [hBc]; linarith
  have hVS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball 0 (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hgs9 : ∀ s ∈ Icc a b, ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), 1 / 9 ≤
      Layer.gradSq (X s) z :=
    fun s hs z hz ↦ one_ninth_le_gradSq_ring rg (X s) M γ CX ℓ' (hX s hs) z (hVS hz)
  have hprod : ∀ s ∈ Icc a b, ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      q s z * Layer.gradSq (X s) z = 1 := by
    grind
  have hq9 : ∀ s ∈ Icc a b, ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q s z| ≤ 9 := by
    intro s hs z hz
    have hG := hgs9 s hs z hz
    have hGpos : 0 < Layer.gradSq (X s) z := by linarith
    rw [hqV s hs z hz, abs_of_pos (inv_pos.2 hGpos), inv_le_comm₀ hGpos (by norm_num)]
    linarith
  obtain ⟨hgS, hgE⟩ := hg
  have hEt : ∀ n' ≤ jm, Layer.EnvHyp (fun x ↦ iteratedDerivWithin n' (fun s ↦ g s x) (Icc a b) t) ℓ'
      (G n' t) lam Nl imax :=
    fun n' hn' ↦ hgE n' hn' t ht
  have hlam1 : 1 ≤ lam := (hEt 0 (Nat.zero_le _)).one_le_lam
  have hlamℓ : 1 ≤ lam * ℓ' := (hEt 0 (Nat.zero_le _)).lam_ell
  have hlam0 : 0 ≤ lam := by linarith
  have hG0 : ∀ n' ≤ n, 0 ≤ G n' t := fun n' hn' ↦ (hEt n' (hn'.trans hn)).G0_nonneg
  have hXr0 : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') 0 Ξ₀ 1 1 :=
    ⟨hXs, hΞ, le_rfl, le_rfl, fun n h1 h0 ↦ absurd h0 (by omega)⟩
  have rows0 := hFr0 hab X M γ CX ℓ' Ξ₀ 1 1 hX hXr0 q hq hprod hq9 i
  have rows1 := hFr1 hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr q hq hprod hq9 i
  have hPi : Layer.EnvSmooth (Icc a b) (fun s x ↦ pd i (X s) x) :=
    Layer.timeRows_recip_aux_pd X hXs i
  have hFi : Layer.EnvSmooth (Icc a b) (fun s x ↦ q s x * pd i (X s) x) := hq.mul hPi
  have hFi0 : Layer.EnvSmooth (Icc a b) (fun s (_ : R2) ↦ q s 0 * pd i (X s) 0) := by
    have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, (0 : R2)) : ℝ × R2)) (Icc a b ×ˢ univ) :=
      (contDiffOn_fst.prodMk contDiffOn_const)
    have hmaps : MapsTo (fun z : ℝ × R2 ↦ ((z.1, (0 : R2)) : ℝ × R2)) (Icc a b ×ˢ univ)
        (Icc a b ×ˢ univ) :=
      fun z hz ↦ ⟨hz.1, mem_univ _⟩
    exact hFi.comp hmap hmaps
  have hu : Layer.EnvSmooth (Icc a b) (fun s x ↦ g s x / Nl) := hgS.div_const Nl
  have hv : Layer.EnvSmooth (Icc a b) (fun s x ↦
      sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) :=
    contDiffOn_const.mul (hFi.sub hFi0)
  have hub : ∀ n' ≤ n, ∀ w' : List (Fin 2), w'.length ≤ imax →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin n' (fun s ↦ g s x / Nl) (Icc a b) t) z| ≤
        G n' t / Nl * lam ^ w'.length := by
    intro n' hn' w' hw' z _
    have hfun : (fun x ↦ iteratedDerivWithin n' (fun s ↦ g s x / Nl) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n' (fun s ↦ Nl⁻¹ * g s x) (Icc a b) t := by cas
    rw [hfun, Layer.timeRows_parA_aux_cmul, abs_mul, abs_of_pos (inv_pos.2 hNl)]
    have hb := Analysis.abs_iterPartial_le_of_cnorm_le (by have := hG0 n' hn'; positivity)
      ((hEt n' (hn'.trans hn)).bound w'.length hw') w' le_rfl z
    calc Nl⁻¹ * |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin n' (fun s ↦ g s x) (Icc a b) t) z|
        ≤ Nl⁻¹ * (G n' t * lam ^ w'.length) := mul_le_mul_of_nonneg_left hb (inv_pos.2 hNl).le
      _ = G n' t / Nl * lam ^ w'.length := by ring
  set W : ℕ → ℝ := fun c ↦ 3 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' * (μ ^ 2 * Θ) ^ c with hW
  have hW0 : ∀ c ≤ n, 0 ≤ W c := fun c _ ↦ by rw [hW]; positivity
  have hvb : ∀ c ≤ n, ∀ v' : List (Fin 2), v'.length ≤ imax →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v' (fun x ↦ iteratedDerivWithin c
          (fun s ↦ sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) (Icc a b) t) z| ≤
            W c * lam ^ v'.length := by
    intro c hc v' hv' z hz
    have hfun :
        (fun x ↦ iteratedDerivWithin c (fun s ↦
          sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) (Icc a b) t) =
        fun x ↦
          sg * ((fun x' ↦ iteratedDerivWithin c (fun s ↦ q s x' * pd i (X s) x') (Icc a b) t) x -
          (fun x' ↦ iteratedDerivWithin c (fun s ↦ q s x' * pd i (X s) x') (Icc a b) t) 0) := by
      funext x
      rw [iteratedDerivWithin_const_mul_field]
      congr 1
      have h1 : ContDiffWithinAt ℝ (c : ℕ) (fun s ↦ q s x * pd i (X s) x) (Icc a b) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hFi x) t ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ (c : ℕ) (fun s ↦ q s 0 * pd i (X s) 0) (Icc a b) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hFi0 x) t ht).of_le (by exact_mod_cast le_top)
      have := iteratedDerivWithin_sub ht hU h1 h2
      exact this
    rw [hfun]
    have hsm := Layer.timeRows_mul_fun_aux_xsmooth hab _ hFi c t ht
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · subst hc0
      have hrows : ∀ w₁ : List (Fin 2), 1 ≤ w₁.length → w₁.length ≤ imax + 2 →
          ∀ y₁ ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w₁ (fun x ↦
              iteratedDerivWithin 0 (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) y₁| ≤
            (KF0 * Bc ^ eF0) * (1 : ℝ) ^ w₁.length := by
        intro w₁ _ hw₁ y₁ hy₁
        have := rows0 0 le_rfl t ht w₁ hw₁ y₁ hy₁
        simpa [hBc] using this
      have key := timeRows_wring_s_pot_5_aux_Trows1 hsm hℓ (by positivity) le_rfl hlam1 hlamℓ
          (imax + 2) (by omega) hrows sg hsg
        v' (by omega) z hz
      refine key.trans ?_
      rw [hW]
      simp only [pow_zero, mul_one]
      have h1 : KF0 * Bc ^ eF0 ≤ (KF0 + KF1) * Bc ^ (eF0 + eF1) :=
        mul_le_mul (by linarith) (pow_le_pow_right₀ hBc1 (by omega)) (by positivity) (by positivity)
      have h2 : 0 ≤ ℓ' * lam ^ v'.length := by positivity
      nlinarith
    · have hrows : ∀ w₁ : List (Fin 2), 1 ≤ w₁.length → w₁.length ≤ imax + 2 →
          ∀ y₁ ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w₁ (fun x ↦
              iteratedDerivWithin c (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) y₁| ≤
            (KF1 * Bc ^ eF1 * Θ ^ c) * μ ^ w₁.length := by
        intro w₁ _ hw₁ y₁ hy₁
        have h := rows1 c (hc.trans hn) t ht w₁ hw₁ y₁ hy₁
        calc _ ≤ KF1 * (2 * γ + CX + Ξ₀) ^ eF1 * μ ^ w₁.length * Θ ^ c := h
          _ = (KF1 * Bc ^ eF1 * Θ ^ c) * μ ^ w₁.length := by rw [hBc]; ring
      have key := timeRows_wring_s_pot_5_aux_Trows1 hsm hℓ (by positivity) hμ hμlam hlamℓ (imax + 2)
          (by omega) hrows sg hsg
        v' (by omega) z hz
      refine key.trans ?_
      rw [hW]
      have h1 : KF1 * Bc ^ eF1 ≤ (KF0 + KF1) * Bc ^ (eF0 + eF1) :=
        mul_le_mul (by linarith) (pow_le_pow_right₀ hBc1 (by omega)) (by positivity) (by positivity)
      have h3 : Θ ^ c * μ ≤ (μ ^ 2 * Θ) ^ c := by
        rw [mul_pow, mul_comm]
        have hμ2 : μ ≤ μ ^ 2 := le_self_pow₀ hμ (by norm_num)
        have : μ ^ 2 ≤ (μ ^ 2) ^ c := le_self_pow₀ (one_le_pow₀ hμ) (by omega)
        exact mul_le_mul_of_nonneg_right (hμ2.trans this) (by positivity)
      calc 3 * (KF1 * Bc ^ eF1 * Θ ^ c) * ℓ' * μ * lam ^ v'.length
          = 3 * (KF1 * Bc ^ eF1) * (Θ ^ c * μ) * (ℓ' * lam ^ v'.length) := by ring
        _ ≤ 3 * ((KF0 + KF1) * Bc ^ (eF0 + eF1)) * (μ ^ 2 * Θ) ^ c * (ℓ' * lam ^ v'.length) := by
            gcongr
        _ = 3 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' * (μ ^ 2 * Θ) ^ c * lam ^ v'.length := by ring
  by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  · have key := Layer.timeRows_quad_pres_aux_leib2 hab Metric.isOpen_ball (fun s x ↦ g s x / Nl)
      (fun s x ↦ sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) hu hv n imax
      (fun c ↦ G c t / Nl) W lam t ht hub hvb w hw y hy
    refine key.trans ?_
    have hsum : ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) ≤
        3 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' / Nl *
          (2 ^ n * Layer.phaseConv G (μ ^ 2 * Θ) n t) := by
      have hps := Layer.timeRows_frozen_aux_pcsum G (μ ^ 2 * Θ) n t hG0 (by positivity)
      have heq : ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) =
          3 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' / Nl *
            ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * G c t * (μ ^ 2 * Θ) ^ (n - c) := by
        simp only [hW, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hps (by positivity)
    have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hw
    have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
    have hpc0 : 0 ≤ Layer.phaseConv G (μ ^ 2 * Θ) n t :=
      Finset.sum_nonneg fun c hc ↦
        mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
    have hS0 : 0 ≤ ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) :=
      Finset.sum_nonneg fun c hc ↦ by
        have := hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))
        have := hW0 (n - c) (Nat.sub_le n c)
        positivity
    have hmid : ∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c) ≤
        3 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' / Nl *
          (2 ^ jm * Layer.phaseConv G (μ ^ 2 * Θ) n t) :=
      hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2n hpc0) (by positivity))
    calc 2 ^ w.length * (∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * (G c t / Nl) * W (n - c)) *
          lam ^ w.length
        ≤ 2 ^ imax * (3 * (KF0 + KF1) * Bc ^ (eF0 + eF1) * ℓ' / Nl *
          (2 ^ jm * Layer.phaseConv G (μ ^ 2 * Θ) n t)) *
            lam ^ w.length :=
          mul_le_mul (mul_le_mul h2w hmid hS0 (by positivity)) le_rfl (by positivity)
            (by positivity)
      _ = 3 * (KF0 + KF1) * 2 ^ imax * 2 ^ jm * Bc ^ (eF0 + eF1) *
            (Layer.phaseConv G (μ ^ 2 * Θ) n t / Nl * ℓ' * lam ^ w.length) := by ring
  · have hz : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
        g s x / Nl * (sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)) = 0 := by
      intro s hs x hx
      have hsupp := ((hgE 0 (Nat.zero_le _) s hs).supp)
      have hx' : x ∉ tsupport (fun x ↦ iteratedDerivWithin 0 (fun s' ↦ g s' x) (Icc a b) s) :=
        fun h ↦ hx (hsupp h)
      have h0 := image_eq_zero_of_notMem_tsupport hx'
      simp only [iteratedDerivWithin_zero] at h0
      rw [h0]; ring
    rw [Layer.timeRows_parA_aux_offV _ ℓ' hℓ hz n t ht w y hy, abs_zero]
    have hpc0 : 0 ≤ Layer.phaseConv G (μ ^ 2 * Θ) n t :=
      Finset.sum_nonneg fun c hc ↦
        mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
    positivity

/-- Time rows of `ρ A` for the amplitude tail on the ball of radius `2 ℓ'`. -/
private theorem timeRows_wring_s_pot_5_aux_tailRows {a b : ℝ} (hab : a < b) (ρ A : ℝ → R2 → ℝ)
    (hρ : Layer.EnvSmooth (Icc a b) ρ)
    (hA : Layer.EnvSmooth (Icc a b) A) {ℓ' Kρ Ξc Θ μ Cst ρk lam : ℝ} {eρ : ℕ}
    (G : ℕ → ℝ → ℝ) (jm : ℕ)
    (hKρ : 0 ≤ Kρ) (hΞc : 1 ≤ Ξc) (hΘ : 1 ≤ Θ) (hμ : 1 ≤ μ) (hCst : 0 ≤ Cst) (hρk : 0 ≤ ρk)
    (hlam : 1 ≤ lam)
    (n : ℕ) (hn : n ≤ jm) (t : ℝ) (ht : t ∈ Icc a b) (hG0 : ∀ i ≤ n, 0 ≤ G i t) (j : ℕ)
    (hρb : ∀ n' ≤ jm, ∀ w : List (Fin 2), w.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ ρ s x) (Icc a b) t) y| ≤
          Kρ * Ξc ^ eρ * Θ ^ n')
    (hAb : ∀ c ≤ n, ∀ j' ≤ j, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
        (fun x ↦ iteratedDerivWithin c (fun s ↦ A s x) (Icc a b) t) ≤
        ENNReal.ofReal (Cst * Layer.phaseConv G (μ * Θ) c t * ρk * lam ^ j')) :
    ∀ c ≤ n, ∀ j' ≤ j, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
        (fun x ↦ iteratedDerivWithin c (fun s ↦ ρ s x * A s x) (Icc a b) t) ≤
        ENNReal.ofReal ((2 ^ j * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Ξc ^ eρ * Cst *
          Layer.phaseConv G (μ * Θ) c t * ρk * lam ^ j') := by
  intro c hc j' hj'
  have hpc0 : ∀ i ≤ c, 0 ≤ Layer.phaseConv G (μ * Θ) i t := fun i hi ↦
    Finset.sum_nonneg fun c' hc' ↦
      mul_nonneg (hG0 c' ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hc')).trans (hi.trans hc)))
      (by positivity)
  have hAb' : ∀ n' ≤ c, ∀ w : List (Fin 2), w.length ≤ j' → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ A s x) (Icc a b) t) y| ≤
        (Cst * Layer.phaseConv G (μ * Θ) n' t * ρk) * lam ^ w.length := by
    intro n' hn' w hw y hy
    have h := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (by have := hpc0 n' hn'; positivity)
      (hAb n' (hn'.trans hc) w.length (hw.trans hj')) w le_rfl y hy
    linarith [h]
  have hmul := (timeRows_wring_s_cyl_5_aux_rhoMul hab Metric.isOpen_ball ρ A hρ hA c j'
    (fun i ↦ Kρ * Ξc ^ eρ * Θ ^ i) (fun i ↦ Cst * Layer.phaseConv G (μ * Θ) i t * ρk) lam
    (fun i _ ↦ by positivity) hlam t ht
    (fun n' hn' w hw y hy ↦ hρb n' (hn'.trans (hc.trans hn)) w (hw.trans hj') y hy) hAb').2
  have hsum : ∑ i ∈ Finset.range (c + 1), (c.choose i : ℝ) * (Kρ * Ξc ^ eρ * Θ ^ i) *
        (Cst * Layer.phaseConv G (μ * Θ) (c - i) t * ρk) ≤
      ((c : ℝ) + 1) * 2 ^ c * (Cst * ρk) * (Kρ * Ξc ^ eρ) * Layer.phaseConv G (μ * Θ) c t := by
    have hrefl : ∑ i ∈ Finset.range (c + 1), (c.choose i : ℝ) * (Kρ * Ξc ^ eρ * Θ ^ i) *
          (Cst * Layer.phaseConv G (μ * Θ) (c - i) t * ρk) =
        ∑ i ∈ Finset.range (c + 1), (c.choose i : ℝ) * (Cst * Layer.phaseConv G (μ * Θ) i t * ρk) *
          (Kρ * Ξc ^ eρ * Θ ^ (c - i)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [show c + 1 - 1 - i = c - i from by omega, Nat.choose_symm hi', Nat.sub_sub_self hi']
      ring
    rw [hrefl]
    exact Layer.timeRows_parA_aux_convGeo c (fun i ↦ Cst * Layer.phaseConv G (μ * Θ) i t * ρk)
      (fun i ↦ Kρ * Ξc ^ eρ * Θ ^ i) G (Cst * ρk) (Kρ * Ξc ^ eρ) (μ * Θ) t
        (fun i hi ↦ hG0 i (hi.trans hc)) (by positivity) (by positivity)
      (by positivity) (fun i _ ↦ le_of_eq (by ring))
      (fun i _ ↦ by
        have : Θ ^ i ≤ (μ * Θ) ^ i :=
          pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hμ) i
        exact mul_le_mul_of_nonneg_left this (by positivity))
      (fun i hi ↦ by have := hpc0 i hi; positivity) (fun i _ ↦ by positivity)
  refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
  refine (hmul w hw y hy).trans ?_
  have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (hw.trans hj')
  have h2c : ((c : ℝ) + 1) * 2 ^ c ≤ ((jm : ℝ) + 1) * 2 ^ jm := by
    have : (c : ℝ) + 1 ≤ (jm : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hc.trans hn)
    exact mul_le_mul this (pow_le_pow_right₀ (by norm_num) (hc.trans hn)) (by positivity)
        (by positivity)
  have hlw : lam ^ w.length ≤ lam ^ j' := pow_le_pow_right₀ hlam hw
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (c + 1), (c.choose i : ℝ) * (Kρ * Ξc ^ eρ * Θ ^ i) *
      (Cst * Layer.phaseConv G (μ * Θ) (c - i) t * ρk) :=
    Finset.sum_nonneg fun i _ ↦ by have := hpc0 (c - i) (Nat.sub_le c i); positivity
  have hpcc := hpc0 c le_rfl
  calc 2 ^ w.length * (∑ i ∈ Finset.range (c + 1), (c.choose i : ℝ) * (Kρ * Ξc ^ eρ * Θ ^ i) *
          (Cst * Layer.phaseConv G (μ * Θ) (c - i) t * ρk)) * lam ^ w.length
      ≤ 2 ^ j * (((jm : ℝ) + 1) * 2 ^ jm * (Cst * ρk) * (Kρ * Ξc ^ eρ) *
        Layer.phaseConv G (μ * Θ) c t) * lam ^ j' := by
        refine mul_le_mul (mul_le_mul h2w (hsum.trans ?_) hS0 (by positivity)) hlw (by positivity)
            (by positivity)
        exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2c (by positivity))
          (by positivity)) hpcc
    _ = (2 ^ j * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Ξc ^ eρ * Cst *
        Layer.phaseConv G (μ * Θ) c t * ρk *
        lam ^ j' := by ring

/-- Time rows of the beyond-frozen velocity coefficients:
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv G (μ² Θ) n / (N l) (ℓ' + λ / (N l)) λ ^ j` in the vector `C^j`
norm. -/
theorem timeRows_wring_s_pot_5_aux_main : ∀ (rg : RingGeom) (jm imax : ℕ), ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (k : Fin 2), Layer.EnvSmooth (Icc a b) (fun s x ↦
        wSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ wCRing rg (xc s) N l (X s) (g s) K x k)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          wSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' + lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          wCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' + lam / (N * l)) * lam ^ j))  := by
  intro rg jm imax
  obtain ⟨KM, hKM, eM, hMr⟩ := timeRows_wring_s_pot_5_aux_Mrows rg jm imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := timeRows_aRing_ring rg jm imax
  obtain ⟨C₂, hC₂, e₂, hvr⟩ := timeRows_vring rg jm imax
  obtain ⟨Kρ, hKρ, eρ, hrho⟩ := timeRows_wring_s_cyl_5_aux_rho rg jm imax
  set C₁' : ℝ := (2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * C₁ with hC₁'
  clear_value C₁'
  have hC₁'0 : 0 ≤ C₁' := by rw [hC₁']; positivity
  refine ⟨KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁' +
      C₂, by positivity,
    eM + (e₁ + eρ + 1) + e₂, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G lam hg hμlam hr0lam
  refine ⟨timeRows_wring_s_cyl_5_aux_smooth rg jm imax hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr
      hΞc hxcr N hN l hl
    g G lam hg hμlam hr0lam, ?_⟩
  intro n hn t ht j K hjK
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hγ := (hX t ht).one_le_γ
  have hCX := (hX t ht).CX_pos
  have hℓ := (hX t ht).ℓ'_pos
  have hℓR : ℓ' ≤ rg.R₀ / 2 :=
    (hX t ht).ℓ'_le.trans (by unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by nlinarith
  set Bx : ℝ := γ + CX + Ξ₀ + Ξc with hBx
  clear_value Bx
  have hBx1 : 1 ≤ Bx := by rw [hBx]; linarith
  have hBx0 : 0 < Bx := by linarith
  have hBc : 2 * γ + CX + Ξ₀ ≤ 2 * Bx := by rw [hBx]; linarith
  have hBc0 : 0 ≤ 2 * γ + CX + Ξ₀ := by linarith
  have hΞcB : Ξc ≤ Bx := by rw [hBx]; linarith
  have hgS := hg.1
  have hg0 : ∀ s ∈ Icc a b, (fun x ↦ iteratedDerivWithin 0 (fun s' ↦ g s' x) (Icc a b) s) = g s :=
    fun s _ ↦ by funext x; simp [iteratedDerivWithin_zero]
  have hgsupp : ∀ s ∈ Icc a b, tsupport (g s) ⊆ Metric.ball (0 : R2) ℓ' := fun s hs ↦ by
    have := (hg.2 0 (Nat.zero_le _) s hs).supp; rwa [hg0 s hs] at this
  have hE0 := hg.2 0 (Nat.zero_le _) t ht
  have hlam1 := hE0.one_le_lam
  have hlamNl := hE0.lam_le
  have hlam0 : 0 ≤ lam := by linarith
  have hρ0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hρ1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hlamNl
  have hG0 : ∀ i ≤ n, 0 ≤ G i t := fun i hi ↦ (hg.2 i (hi.trans hn) t ht).G0_nonneg
  have hK : (K : ℝ) ≤ (imax : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ imax + 1)
  have hn1 : (n : ℝ) + 1 ≤ (jm : ℝ) + 1 := by exact_mod_cast (by omega : n + 1 ≤ jm + 1)
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨q, hq, hqV, -, -⟩ := timeRows_aRing_ring_aux_qfam rg hab X M γ CX ℓ' hX hXs
  obtain ⟨ρ, hρS, hρV, hρb⟩ := hrho hab xc hxc hxcs ℓ' Θ Ξc hℓ hℓR hΘ hΞc hxcr
  have hAsm := fun k ↦ timeRows_aRing_smooth_ring hab rg xc hxc hxcs X M γ CX ℓ' hX hXs N hN l
      hl g hgS hgsupp k
  obtain ⟨hvS4, hvrows⟩ := hvr hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G
      lam hg hμlam hr0lam
  have hpc1 : 0 ≤ Layer.phaseConv G (μ * Θ) n t :=
    Finset.sum_nonneg fun c hc ↦
      mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
  have hpc2 : 0 ≤ Layer.phaseConv G (μ ^ 2 * Θ) n t :=
    Finset.sum_nonneg fun c hc ↦
      mul_nonneg (hG0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) (by positivity)
  have hpcm : Layer.phaseConv G (μ * Θ) n t ≤ Layer.phaseConv G (μ ^ 2 * Θ) n t :=
    Layer.timeRows_frozen_aux_pcmono G _ _ n t hG0 (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
  set Z : ℝ := Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j with hZ
  clear_value Z
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hMb : ∀ (sg : ℝ), |sg| = 1 → ∀ (i : Fin 2), ∀ w : List (Fin 2), w.length ≤ j → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s ↦ g s x / (N * l) * (sg * (q s x * pd i (X s) x - q s 0 * pd i (X s) 0)))
            (Icc a b) t) y| ≤
        (KM * 2 ^ eM) * Bx ^ eM * Z * ℓ' := by
    intro sg hsg i w hw y
    have h := hMr hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr q hq hqV (N * l) hNl g G lam hg hμlam sg hsg i n hn
        t ht w (by omega) y
    refine h.trans ?_
    have h1 : (2 * γ + CX + Ξ₀) ^ eM ≤ 2 ^ eM * Bx ^ eM := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hBc0 hBc _
    have h2 : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hlam1 hw
    have h3 : Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * ℓ' * lam ^ w.length ≤
        Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * ℓ' * lam ^ j :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    calc KM * (2 * γ + CX + Ξ₀) ^ eM * (Layer.phaseConv G (μ ^ 2 * Θ) n t /
        (N * l) * ℓ' * lam ^ w.length)
        ≤ KM * (2 ^ eM * Bx ^ eM) * (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * ℓ' * lam ^ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKM) h3 (by positivity) (by positivity)
      _ = (KM * 2 ^ eM) * Bx ^ eM * Z * ℓ' := by rw [hZ]; ring
  set ARe : ℕ → ℝ → R2 → ℝ :=
    fun k s x ↦ ρ s x * (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re with hARe
  set AIm : ℕ → ℝ → R2 → ℝ :=
    fun k s x ↦ ρ s x * (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im with hAIm
  clear_value ARe AIm
  have hAReS : ∀ k, Layer.EnvSmooth (Icc a b) (ARe k) := fun k ↦ by
    rw [hARe]; exact hρS.mul (hAsm k).1
  have hAImS : ∀ k, Layer.EnvSmooth (Icc a b) (AIm k) := fun k ↦ by
    rw [hAIm]; exact hρS.mul (hAsm k).2.1
  have hazero : ∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re = 0 ∧
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im = 0 := by
    intro k s hs x hx
    obtain ⟨hre, him⟩ := (hAsm k).2.2 s hs
    have h1 : x ∉ tsupport (fun x ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) :=
      fun h ↦ hx (hgsupp s hs (hre h))
    have h2 : x ∉ tsupport (fun x ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) :=
      fun h ↦ hx (hgsupp s hs (him h))
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) h1,
      image_eq_zero_of_notMem_tsupport (f := fun x ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) h2⟩
  have hAReZ : ∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → ARe k s x = 0 := by
    intro k s hs x hx; simp only [hARe, (hazero k s hs x hx).1, mul_zero]
  have hAImZ : ∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → AIm k s x = 0 := by
    intro k s hs x hx; simp only [hAIm, (hazero k s hs x hx).2, mul_zero]
  have hAk : ∀ k, 1 ≤ k → k ≤ K → ∀ c ≤ n, ∀ j' ≤ j,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
          (fun x ↦ iteratedDerivWithin c (fun s ↦ ARe k s x) (Icc a b) t) ≤
        ENNReal.ofReal (C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t *
          (lam / (N * l)) ^ k * lam ^ j') ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
          (fun x ↦ iteratedDerivWithin c (fun s ↦ AIm k s x) (Icc a b) t) ≤
        ENNReal.ofReal (C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t *
          (lam / (N * l)) ^ k * lam ^ j') := by
    intro k _ hkK
    have hrows : ∀ c ≤ n, ∀ j' ≤ j,
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
            (fun x ↦ iteratedDerivWithin c (fun s ↦
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) ≤
          ENNReal.ofReal (C₁ * Bx ^ e₁ / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t *
            (lam / (N * l)) ^ k * lam ^ j') ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
            (fun x ↦ iteratedDerivWithin c (fun s ↦
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) ≤
          ENNReal.ofReal (C₁ * Bx ^ e₁ / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t *
            (lam / (N * l)) ^ k * lam ^ j') := by
      intro c hc j' hj'
      have h := hak hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G lam hg hμlam
          hr0lam c (hc.trans hn)
        t ht j' k (by omega)
      have heq : C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁ *
          (Layer.phaseConv G (μ * Θ) c t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j') =
          C₁ * Bx ^ e₁ / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t * (lam / (N * l)) ^ k * lam ^
            j' := by rw [hBx]; ring
      rw [heq] at h
      exact h
    have key := fun (A : ℝ → R2 → ℝ) (hA : Layer.EnvSmooth (Icc a b) A)
        (hAb : ∀ c ≤ n, ∀ j' ≤ j, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j'
          (fun x ↦ iteratedDerivWithin c (fun s ↦ A s x) (Icc a b) t) ≤
          ENNReal.ofReal (C₁ * Bx ^ e₁ / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t *
            (lam / (N * l)) ^ k * lam ^ j')) ↦
      timeRows_wring_s_pot_5_aux_tailRows hab ρ A hρS hA G jm hKρ hΞc hΘ hμ
        (by positivity : 0 ≤ C₁ * Bx ^ e₁ / (N * l) ^ 2) (pow_nonneg hρ0 k) hlam1 n hn t ht hG0 j
        (fun n' hn' w hw y hy ↦ hρb n' hn' t ht w (hw.trans (by omega)) y hy)
        (fun c hc j' hj' ↦ by
          have := hAb c hc j' hj'
          exact this)
    have hfin : ∀ c ≤ n, ∀ j' ≤ j,
        (2 ^ j * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Ξc ^ eρ * (C₁ * Bx ^ e₁ / (N * l) ^ 2) *
          Layer.phaseConv G (μ * Θ) c t *
          (lam / (N * l)) ^ k * lam ^ j' ≤
        C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t * (lam / (N * l)) ^
          k * lam ^ j' := by
      intro c hc j' _
      have hpc : 0 ≤ Layer.phaseConv G (μ * Θ) c t :=
        Finset.sum_nonneg fun c' hc' ↦
          mul_nonneg (hG0 c' ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hc')).trans hc))
          (by positivity)
      have hΞe : Ξc ^ eρ ≤ Bx ^ eρ := pow_le_pow_left₀ (by linarith) hΞcB _
      have e1 : C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t *
          (lam / (N * l)) ^ k * lam ^ j' =
          (2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Bx ^ eρ * (C₁ * Bx ^ e₁ / (N * l) ^ 2) *
            Layer.phaseConv G (μ * Θ) c t *
          (lam / (N * l)) ^ k * lam ^ j' := by rw [hC₁', pow_add]; ring
      rw [e1]
      have h0 : 0 ≤ (C₁ * Bx ^ e₁ / (N * l) ^ 2) * Layer.phaseConv G (μ * Θ) c t * (lam / (N * l)) ^
          k * lam ^ j' := by positivity
      have hA : (2 ^ j * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Ξc ^ eρ ≤
          (2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Bx ^ eρ :=
        mul_le_mul (by gcongr) hΞe (by positivity) (by positivity)
      calc (2 ^ j * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Ξc ^ eρ * (C₁ * Bx ^ e₁ / (N * l) ^ 2) *
            Layer.phaseConv G (μ * Θ) c t *
            (lam / (N * l)) ^ k * lam ^ j'
          = ((2 ^ j * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Ξc ^ eρ) *
            ((C₁ * Bx ^ e₁ / (N * l) ^ 2) * Layer.phaseConv G (μ * Θ) c t *
              (lam / (N * l)) ^ k * lam ^ j') := by ring
        _ ≤ ((2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * Kρ) * Bx ^ eρ) *
            ((C₁ * Bx ^ e₁ / (N * l) ^ 2) * Layer.phaseConv G (μ * Θ) c t *
              (lam / (N * l)) ^ k * lam ^ j') :=
            mul_le_mul_of_nonneg_right hA h0
        _ = _ := by ring
    intro c hc j' hj'
    simp only [hARe, hAIm]
    exact ⟨(key _ (hAsm k).1 (fun c hc j' hj' ↦ (hrows c hc j' hj').1) c hc j' hj').trans
        (ENNReal.ofReal_le_ofReal (hfin c hc j' hj')),
      (key _ (hAsm k).2.1 (fun c hc j' hj' ↦ (hrows c hc j' hj').2) c hc j' hj').trans
        (ENNReal.ofReal_le_ofReal (hfin c hc j' hj'))⟩
  have hRb : ∀ (A : ℕ → ℝ → R2 → ℝ), (∀ k, Layer.EnvSmooth (Icc a b) (A k)) →
      (∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → A k s x = 0) →
      (∀ k, 1 ≤ k → k ≤ K → ∀ c ≤ n, ∀ j' ≤ j,
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j' (fun x ↦
          iteratedDerivWithin c (fun s ↦ A k s x) (Icc a b) t) ≤
          ENNReal.ofReal (C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2 * Layer.phaseConv G (μ * Θ) c t *
            (lam / (N * l)) ^ k * lam ^ j')) →
      ∀ (sg : ℝ), |sg| = 1 → ∀ (i : Fin 2), ∀ w : List (Fin 2), w.length ≤ j → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), A k s x)) * (sg * pd i (X s) x))
            (Icc a b) t) y| ≤
        (2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁') * Bx ^ (e₁ + eρ + 1) *
          Z * (lam / (N * l)) := by
    intro A hAS hAz' hAk' sg hsg i w hw y
    have h := Layer.PhaseRows0.frozen_Rrows hab X γ CX ℓ' Ξ₀ μ Θ jm
        (phaseRows0_of_phaseRegimeRing rg hab.le hX) hXr A hAS hAz' G (N * l) lam
      (C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2) (lam / (N * l)) hNl (by positivity) hρ0 hρ1 hlam1 hμlam j
        K n hn t ht hG0 hAk' sg
      hsg i w hw y
    refine h.trans ?_
    have h2 : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hlam1 hw
    have hBxe : Bx ^ (e₁ + eρ) * (2 * γ + CX + Ξ₀) ≤ 2 * Bx ^ (e₁ + eρ + 1) := by
      have hp0 : 0 ≤ Bx ^ (e₁ + eρ) := pow_nonneg (zero_le_one.trans hBx1) _
      calc Bx ^ (e₁ + eρ) * (2 * γ + CX + Ξ₀) ≤
            Bx ^ (e₁ + eρ) * (2 * Bx) := mul_le_mul_of_nonneg_left hBc hp0
        _ = 2 * Bx ^ (e₁ + eρ + 1) := by rw [pow_succ]; ring
    have hNl0 : N * l ≠ 0 := hNl.ne'
    have einv : N * l * (C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2) = C₁' * Bx ^ (e₁ + eρ) / (N * l) := by
      rw [pow_two, mul_div_assoc', mul_div_mul_left _ _ hNl0]
    have e1 : 2 ^ j * (((n : ℝ) + 1) * 2 ^ n) *
        (N * l * (K * (C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2 * (lam / (N * l))))) *
        (2 * γ + CX + Ξ₀) * Layer.phaseConv G (μ * Θ) n t * lam ^ w.length =
        (2 ^ j * ((n : ℝ) + 1) * 2 ^ n * K * C₁') * (Bx ^ (e₁ + eρ) * (2 * γ + CX + Ξ₀)) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ w.length) * (lam / (N * l)) := by
      have : N * l * (K * (C₁' * Bx ^ (e₁ + eρ) / (N * l) ^ 2 * (lam / (N * l)))) =
          K * (C₁' * Bx ^ (e₁ + eρ) / (N * l)) * (lam / (N * l)) := by
        rw [← einv]; ring
      rw [this, div_eq_mul_inv (C₁' * Bx ^ (e₁ + eρ)),
          div_eq_mul_inv (Layer.phaseConv G (μ * Θ) n t)]
      ring
    rw [e1]
    have hA : 2 ^ j * ((n : ℝ) + 1) * 2 ^ n * K * C₁' ≤
        2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁' := by
      gcongr
    have hB : Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ w.length ≤
        Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j :=
      mul_le_mul (div_le_div_of_nonneg_right hpcm hNl.le) h2 (by positivity) (by positivity)
    calc (2 ^ j * ((n : ℝ) + 1) * 2 ^ n * K * C₁') * (Bx ^ (e₁ + eρ) * (2 * γ + CX + Ξ₀)) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ w.length) * (lam / (N * l))
        ≤ (2 ^ imax * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁') * (2 * Bx ^ (e₁ + eρ + 1)) *
          (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j) * (lam / (N * l)) := by
          gcongr
      _ = (2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁') * Bx ^ (e₁ + eρ + 1) *
          Z * (lam / (N * l)) := by
          rw [hZ, pow_succ]; ring
  have hRre := hRb ARe hAReS hAReZ (fun k hk1 hkK c hc j' hj' ↦ (hAk k hk1 hkK c hc j' hj').1)
  have hRim := hRb AIm hAImS hAImZ (fun k hk1 hkK c hc j' hj' ↦ (hAk k hk1 hkK c hc j' hj').2)
  obtain ⟨-, -, hQSb, hQCb⟩ := hvrows n hn t ht j K hjK
  have hQS : ∀ c : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦
      vPerpSRing rg (xc s) N l (X s) (g s) K x c) :=
    fun c ↦ (hvS4 K c).2.2.1
  have hQC : ∀ c : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦
      vPerpCRing rg (xc s) N l (X s) (g s) K x c) :=
    fun c ↦ (hvS4 K c).2.2.2.1
  have hvecS : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x)
      (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c ↦
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hQS c) x) t ht).of_le (by exact_mod_cast le_top)
  have hvecC : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x)
      (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c ↦
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hQC c) x) t ht).of_le (by exact_mod_cast le_top)
  have hprojS : ∀ c : Fin 2,
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        vPerpSRing rg (xc s) N l (X s) (g s) K x c) (Icc a b) t) =
      fun x ↦
        (iteratedDerivWithin n (fun s ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) c :=
        fun c ↦ by
    funext x; exact Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c)
        (hvecS x) hU ht
  have hprojC : ∀ c : Fin 2,
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        vPerpCRing rg (xc s) N l (X s) (g s) K x c) (Icc a b) t) =
      fun x ↦
        (iteratedDerivWithin n (fun s ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) c :=
        fun c ↦ by
    funext x; exact Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c)
        (hvecC x) hU ht
  have hQle :
      ENNReal.ofReal (C₂ * (γ + CX + Ξ₀ + Ξc) ^ e₂ *
        (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ≤
      ENNReal.ofReal (C₂ * Bx ^ e₂ * Z * (lam / (N * l))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hZ, hBx]
    have h1 : Layer.phaseConv G (μ * Θ) n t / (N * l) ≤
        Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) :=
      div_le_div_of_nonneg_right hpcm hNl.le
    have h0 : 0 ≤ C₂ * (γ + CX + Ξ₀ + Ξc) ^ e₂ * (lam / (N * l)) * lam ^ j := by positivity
    calc C₂ * (γ + CX + Ξ₀ + Ξc) ^ e₂ * (Layer.phaseConv G (μ * Θ) n t / (N * l) *
        (lam / (N * l)) * lam ^ j)
        = (C₂ * (γ + CX + Ξ₀ + Ξc) ^ e₂ * (lam / (N * l)) * lam ^ j) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l)) := by ring
      _ ≤ (C₂ * (γ + CX + Ξ₀ + Ξc) ^ e₂ * (lam / (N * l)) * lam ^ j) *
          (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l)) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = C₂ * (γ + CX + Ξ₀ + Ξc) ^ e₂ * (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * lam ^ j) *
          (lam / (N * l)) := by ring
  have hQSn : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      iteratedDerivWithin n (fun s ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x c) (Icc a b) t) ≤
      ENNReal.ofReal (C₂ * Bx ^ e₂ * Z * (lam / (N * l))) := by
    intro c; rw [hprojS c]; unfold Layer.cnormV at hQSb
    fin_cases c
    · exact (le_trans (le_max_left _ _) hQSb).trans hQle
    · exact (le_trans (le_max_right _ _) hQSb).trans hQle
  have hQCn : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      iteratedDerivWithin n (fun s ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x c) (Icc a b) t) ≤
      ENNReal.ofReal (C₂ * Bx ^ e₂ * Z * (lam / (N * l))) := by
    intro c; rw [hprojC c]; unfold Layer.cnormV at hQCb
    fin_cases c
    · exact (le_trans (le_max_left _ _) hQCb).trans hQle
    · exact (le_trans (le_max_right _ _) hQCb).trans hQle
  have hid := fun s (hs : s ∈ Icc a b) ↦
    timeRows_wring_s_pot_5_aux_ident rg (xc s) (hxc s hs) (X s) M γ CX ℓ' (hX s hs) N hN l hl (g s)
      (hgsupp s hs) K (q s) (hqV s hs)
  have htail : ∀ (F : ℕ → ℝ → R2 → ℝ) (P : ℂ → ℝ),
      (∀ k s x, F k s x = ρ s x * P (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x)) →
      (∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
        P (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x) = 0) →
      ∀ s ∈ Icc a b, ∀ y : R2,
      (rg.radN (xc s) y)⁻¹ * (N * l * ∑ k ∈ Finset.Ico 1 (K + 1),
        P (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k y)) =
        N * l * ∑ k ∈ Finset.Ico 1 (K + 1), F k s y := by
    intro F P hF hP s hs y
    by_cases hy : y ∈ Metric.ball (0 : R2) (2 * ℓ')
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hF, hρV s hs y hy]; ring
    · have hy' : y ∉ Metric.ball (0 : R2) ℓ' := fun h ↦ hy (Metric.ball_subset_ball (by linarith) h)
      rw [Finset.sum_eq_zero (fun k _ ↦ hP k s hs y hy'), Finset.sum_eq_zero (fun k _ ↦ by
        rw [hF, hP k s hs y hy', mul_zero])]
      ring
  have htRe := htail ARe Complex.re (fun k s x ↦ by rw [hARe]) (fun k s hs x hx ↦
      (hazero k s hs x hx).1)
  have htIm := htail AIm Complex.im (fun k s x ↦ by rw [hAIm]) (fun k s hs x hx ↦
      (hazero k s hs x hx).2)
  have hs1 : |(1 : ℝ)| = 1 := abs_one
  have hsm1 : |(-1 : ℝ)| = 1 := by norm_num
  have hBxp : ∀ m : ℕ, 0 ≤ Bx ^ m := fun m ↦ pow_nonneg hBx0.le m
  have hCR0 : 0 ≤ 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁' :=
    mul_nonneg (by positivity) hC₁'0
  have haM0 : 0 ≤ (KM * 2 ^ eM) * Bx ^ eM * Z * ℓ' :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hBxp _)) hZ0) hℓ.le
  have haR0 : 0 ≤ (2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁') * Bx ^
      (e₁ + eρ + 1) * Z * (lam / (N * l)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCR0 (hBxp _)) hZ0) hρ0
  have haQ0 : 0 ≤ C₂ * Bx ^ e₂ * Z * (lam / (N * l)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₂ (hBxp _)) hZ0) hρ0
  have hS0 := Layer.timeRows_frozen_aux_comp3 hab (fun s y ↦
      wSRing rg (xc s) N l (X s) (g s) K y 0)
    (fun s x ↦ g s x / (N * l) * ((-1) * (q s x * pd 1 (X s) x - q s 0 * pd 1 (X s) 0)))
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), ARe k s x)) * (1 * pd 1 (X s) x))
    (fun s y ↦ vPerpSRing rg (xc s) N l (X s) (g s) K y 0)
    (Layer.timeRows_frozen_aux_Mfam X hXs q hq g hgS (N * l) (-1) 1)
    (Layer.timeRows_frozen_aux_Rfam X hXs ARe hAReS (N * l) 1 1 K)
    (hQS 0) (fun s hs y ↦ by rw [(hid s hs).1 y, htRe s hs y]; ring) n j t ht haR0 haQ0
      (hMb (-1) hsm1 1) (hRre 1 hs1 1) (hQSn 0)
  have hS1 := Layer.timeRows_frozen_aux_comp3 hab (fun s y ↦
      wSRing rg (xc s) N l (X s) (g s) K y 1)
    (fun s x ↦ g s x / (N * l) * (1 * (q s x * pd 0 (X s) x - q s 0 * pd 0 (X s) 0)))
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), ARe k s x)) * ((-1) * pd 0 (X s) x))
    (fun s y ↦ vPerpSRing rg (xc s) N l (X s) (g s) K y 1)
    (Layer.timeRows_frozen_aux_Mfam X hXs q hq g hgS (N * l) 1 0)
    (Layer.timeRows_frozen_aux_Rfam X hXs ARe hAReS (N * l) (-1) 0 K)
    (hQS 1) (fun s hs y ↦ by rw [(hid s hs).2.1 y, htRe s hs y]; ring) n j t ht haR0 haQ0
      (hMb 1 hs1 0) (hRre (-1) hsm1 0) (hQSn 1)
  have hC0 := Layer.timeRows_frozen_aux_comp2 hab (fun s y ↦
      wCRing rg (xc s) N l (X s) (g s) K y 0)
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), AIm k s x)) * (1 * pd 1 (X s) x))
    (fun s y ↦ vPerpCRing rg (xc s) N l (X s) (g s) K y 0)
    (Layer.timeRows_frozen_aux_Rfam X hXs AIm hAImS (N * l) 1 1 K)
    (hQC 0) (fun s hs y ↦ by rw [(hid s hs).2.2.1 y, htIm s hs y]; ring) n j t ht haR0 haQ0
      (hRim 1 hs1 1) (hQCn 0)
  have hC1 := Layer.timeRows_frozen_aux_comp2 hab (fun s y ↦
      wCRing rg (xc s) N l (X s) (g s) K y 1)
    (fun s x ↦ (-(N * l * ∑ k ∈ Finset.Ico 1 (K + 1), AIm k s x)) * ((-1) * pd 0 (X s) x))
    (fun s y ↦ vPerpCRing rg (xc s) N l (X s) (g s) K y 1)
    (Layer.timeRows_frozen_aux_Rfam X hXs AIm hAImS (N * l) (-1) 0 K)
    (hQC 1) (fun s hs y ↦ by rw [(hid s hs).2.2.2 y, htIm s hs y]; ring) n j t ht haR0 haQ0
      (hRim (-1) hsm1 0) (hQCn 1)
  have hvecW : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ wSRing rg (xc s) N l (X s) (g s) K x)
      (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 (Fin.forall_fin_two.2
      ⟨((hS0.1 x) t ht).of_le (by exact_mod_cast le_top),
        ((hS1.1 x) t ht).of_le (by exact_mod_cast le_top)⟩)
  have hvecWC : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ wCRing rg (xc s) N l (X s) (g s) K x)
      (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 (Fin.forall_fin_two.2
      ⟨((hC0.1 x) t ht).of_le (by exact_mod_cast le_top),
        ((hC1.1 x) t ht).of_le (by exact_mod_cast le_top)⟩)
  have hprojW : ∀ c : Fin 2,
      (fun x ↦
        (iteratedDerivWithin n (fun s ↦ wSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) c) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ wSRing rg (xc s) N l (X s) (g s) K x c) (Icc a b) t :=
        fun c ↦ by
    funext x; exact (Layer.timeRows_Xt_aux_clm
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) (hvecW x) hU ht).symm
  have hprojWC : ∀ c : Fin 2,
      (fun x ↦
        (iteratedDerivWithin n (fun s ↦ wCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) c) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ wCRing rg (xc s) N l (X s) (g s) K x c) (Icc a b) t :=
        fun c ↦ by
    funext x; exact (Layer.timeRows_Xt_aux_clm
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) (hvecWC x) hU ht).symm
  have hPM : Bx ^ eM ≤ Bx ^ (eM + (e₁ + eρ + 1) + e₂) := pow_le_pow_right₀ hBx1 (by omega)
  have hPR : Bx ^ (e₁ + eρ + 1) ≤ Bx ^ (eM + (e₁ + eρ + 1) + e₂) :=
    pow_le_pow_right₀ hBx1 (by omega)
  have hP2 : Bx ^ e₂ ≤ Bx ^ (eM + (e₁ + eρ + 1) + e₂) := pow_le_pow_right₀ hBx1 (by omega)
  have hfinS := Layer.three_bounds_add_le (by positivity : (0 : ℝ) ≤ KM * 2 ^ eM)
    hCR0 hC₂ hZ0 hℓ.le hρ0 hPM hPR hP2 (hBxp _)
    (le_refl ((KM * 2 ^ eM) * Bx ^ eM * Z * ℓ'))
    (le_refl ((2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁') * Bx ^
      (e₁ + eρ + 1) * Z * (lam / (N * l))))
    (le_refl (C₂ * Bx ^ e₂ * Z * (lam / (N * l))))
  have hfinC := Layer.three_bounds_add_le (by positivity : (0 : ℝ) ≤ KM * 2 ^ eM)
    hCR0 hC₂ hZ0 hℓ.le hρ0 hPM hPR hP2 (hBxp _)
    haM0
    (le_refl ((2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁') * Bx ^
      (e₁ + eρ + 1) * Z * (lam / (N * l))))
    (le_refl (C₂ * Bx ^ e₂ * Z * (lam / (N * l))))
  rw [zero_add] at hfinC
  have hEq :
      (KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁' + C₂) *
      Bx ^ (eM + (e₁ + eρ + 1) + e₂) * (Z * (ℓ' + lam / (N * l))) =
      (KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm * ((imax : ℝ) + 1) * C₁' + C₂) *
        Bx ^ (eM + (e₁ + eρ + 1) + e₂) *
          (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' + lam / (N * l)) * lam ^ j) := by
    rw [hZ]; ring
  have hcS : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      (iteratedDerivWithin n (fun s ↦ wSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) c) ≤
      ENNReal.ofReal ((KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm *
        ((imax : ℝ) + 1) * C₁' + C₂) *
        Bx ^ (eM + (e₁ + eρ + 1) + e₂) *
          (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' + lam / (N * l)) * lam ^ j)) := by
    intro c; rw [hprojW c, ← hEq]
    fin_cases c
    · exact hS0.2.trans (ENNReal.ofReal_le_ofReal hfinS)
    · exact hS1.2.trans (ENNReal.ofReal_le_ofReal hfinS)
  have hcC : ∀ c : Fin 2, Analysis.cnorm j (fun x ↦
      (iteratedDerivWithin n (fun s ↦ wCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) c) ≤
      ENNReal.ofReal ((KM * 2 ^ eM + 2 ^ (imax + 1) * ((jm : ℝ) + 1) * 2 ^ jm *
        ((imax : ℝ) + 1) * C₁' + C₂) *
        Bx ^ (eM + (e₁ + eρ + 1) + e₂) *
          (Layer.phaseConv G (μ ^ 2 * Θ) n t / (N * l) * (ℓ' + lam / (N * l)) * lam ^ j)) := by
    intro c; rw [hprojWC c, ← hEq]
    fin_cases c
    · exact hC0.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hfinC]))
    · exact hC1.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hfinC]))
  unfold Layer.cnormV
  exact ⟨max_le (hcS 0) (hcS 1), max_le (hcC 0) (hcC 1)⟩

end Layer
end Ring
end EulerBlowup
