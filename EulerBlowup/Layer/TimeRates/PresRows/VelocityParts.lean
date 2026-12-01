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

public import EulerBlowup.Layer.TimeRates.Amplitudes
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.T3.VelocityRows.LocalVelocity

/-!
# Time rows of the velocity terms of a packet

Time rows of the terms that make up the ring packet velocity: products on a ball
(`timeRows_vring_s_asm_3_aux_prod2`), the truncated amplitude and the phase gradient
(`timeRows_vring_s_asm_3_aux_Arows`, `timeRows_vring_s_asm_3_aux_Xrows`), the parallel terms
`c q F ∂_i X` and the perpendicular terms `c q ∂_i F`. These give the time rows of the parallel
and perpendicular velocity parts (`timeRows_vring_s_asm_3_aux_parParts`,
`timeRows_vring_s_pot_6_aux_perpPartsW`).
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

/-- Time rows of a product `F T` on the ball of radius `2 ℓ'`:
`2 ^ |w| ∑ binom(m, i) A i W (m - i) λ ^ |w|`. -/
theorem timeRows_vring_s_asm_3_aux_prod2 {a b : ℝ} (hab : a < b) (F T : ℝ → R2 → ℝ)
    (hFs : Layer.EnvSmooth (Icc a b) F) (hTs : Layer.EnvSmooth (Icc a b) T) {ℓ' : ℝ}
    {n : ℕ} {t : ℝ} (ht : t ∈ Icc a b) (j : ℕ) (A W : ℕ → ℝ) (hA : ∀ m ≤ n, 0 ≤ A m)
    (hW : ∀ m ≤ n, 0 ≤ W m)
    {lam μ : ℝ} (hμ : 1 ≤ μ) (hμl : μ ≤ lam)
    (hFb : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) y| ≤
          A m * lam ^ u.length)
    (hTb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ T s x) (Icc a b) t) y| ≤
          W m * μ ^ v.length) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ F s x * T s x) ∧
    ∀ m ≤ n, ∀ w : List (Fin 2), w.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin m (fun s ↦ F s x * T s x) (Icc a b) t) y| ≤
        2 ^ w.length * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A i * W (m - i))) *
          lam ^ w.length := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hlam1 : 1 ≤ lam := hμ.trans hμl
  have hμ0 : 0 ≤ μ := by linarith
  have hFT : Layer.EnvSmooth (Icc a b) (fun s x ↦ F s x * T s x) := hFs.mul hTs
  refine ⟨hFT, ?_⟩
  intro m hm w hw y hy
  have hFx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc a b) :=
    fun x ↦ Layer.timeRows_mul_fun_aux_tslice hab _ hFs x
  have hTx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ T s x) (Icc a b) :=
    fun x ↦ Layer.timeRows_mul_fun_aux_tslice hab _ hTs x
  have hFmS : ∀ m', ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin m' (fun s ↦ F s x) (Icc a b) t) :=
    fun m' ↦ Layer.timeRows_mul_fun_aux_xsmooth hab F hFs m' t ht
  have hTmS : ∀ m', ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin m' (fun s ↦ T s x) (Icc a b) t) :=
    fun m' ↦ Layer.timeRows_mul_fun_aux_xsmooth hab T hTs m' t ht
  have hLeib : (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x * T s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (m + 1),
        ((m.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) *
          iteratedDerivWithin (m - i) (fun s ↦ T s x) (Icc a b) t := by
    funext x
    have h1 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ F s x) (Icc a b) t :=
      ((hFx x) t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ T s x) (Icc a b) t :=
      ((hTx x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU h1 h2
    have hfg : (fun s ↦ F s x * T s x) = (fun s ↦ F s x) * (fun s ↦ T s x) := rfl
    rw [hfg, hmul]
  rw [hLeib]
  have hxS : ∀ i, ContDiff ℝ ∞ (fun x ↦
      ((m.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) *
      iteratedDerivWithin (m - i) (fun s ↦ T s x) (Icc a b) t) := fun i ↦
        (contDiff_const.mul (hFmS i)).mul (hTmS (m - i))
  rw [Analysis.iterPartial_finset_sum _ _ (fun i _ ↦ hxS i) w]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfs : ∀ k : ℕ, ContDiff ℝ k (fun x ↦
      (m.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) :=
    fun k ↦ (contDiff_const.mul (hFmS i)).of_le (by exact_mod_cast le_top)
  have hts : ∀ k : ℕ, ContDiff ℝ k (fun x ↦
      iteratedDerivWithin (m - i) (fun s ↦ T s x) (Icc a b) t) :=
    fun k ↦ (hTmS (m - i)).of_le (by exact_mod_cast le_top)
  have hM : ∀ u v : List (Fin 2), u.length + v.length ≤ w.length →
      ∀ z ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u (fun x ↦
          (m.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) z| *
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin (m - i) (fun s ↦ T s x) (Icc a b) t) z| ≤
        (m.choose i : ℝ) * (A i * W (m - i)) * lam ^ w.length := by
    intro u v huv z hz
    rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := hFb i (him.trans hm) u (by omega) z hz
    have h2 := hTb (m - i) ((Nat.sub_le m i).trans hm) v (by omega) z hz
    have h3 : μ ^ v.length ≤ lam ^ v.length := pow_le_pow_left₀ hμ0 hμl _
    have h4 : lam ^ u.length * lam ^ v.length ≤ lam ^ w.length := by
      rw [← pow_add]; exact pow_le_pow_right₀ hlam1 huv
    have hAi := hA i (him.trans hm)
    have hWi := hW (m - i) ((Nat.sub_le m i).trans hm)
    calc (m.choose i : ℝ) * |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) z| *
          |iteratedPartialDeriv v (fun x ↦
              iteratedDerivWithin (m - i) (fun s ↦ T s x) (Icc a b) t) z|
        ≤ (m.choose i : ℝ) * (A i * lam ^ u.length) * (W (m - i) * μ ^ v.length) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (abs_nonneg _)
              (by positivity)
      _ ≤ (m.choose i : ℝ) * (A i * lam ^ u.length) * (W (m - i) * lam ^ v.length) := by gcongr
      _ = (m.choose i : ℝ) * (A i * W (m - i)) * (lam ^ u.length * lam ^ v.length) := by ring
      _ ≤ (m.choose i : ℝ) * (A i * W (m - i)) * lam ^ w.length :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
  have hx := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod (Metric.ball (0 : R2) (2 * ℓ')) w
    (fun x ↦ (m.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t)
    (fun x ↦ iteratedDerivWithin (m - i) (fun s ↦ T s x) (Icc a b) t) _ (hfs _) (hts _) hM y hy
  refine hx.trans (le_of_eq ?_)
  ring

/-- Time rows of the real and imaginary parts of the truncated amplitude:
`(K + 1) D m / (N l)² λ ^ j'`. -/
private theorem timeRows_vring_s_asm_3_aux_Arows {a b : ℝ} (hab : a < b)
    (rg : RingGeom) (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ) (N : ℝ) (l : ℕ) (g : ℝ → R2 → ℝ) {ℓ' : ℝ}
    (hA : ∀ k : ℕ, Layer.EnvSmooth (Icc a b) (fun t x ↦
      (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).re) ∧
      Layer.EnvSmooth (Icc a b) (fun t x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).im) ∧
      ∀ t ∈ Icc a b, tsupport (fun x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).re) ⊆
        tsupport (g t) ∧
        tsupport (fun x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (g t) k x).im) ⊆ tsupport (g t))
    {jm imax : ℕ} {D : ℕ → ℝ → ℝ} (hD : ∀ m ≤ jm, ∀ t ∈ Icc a b, 0 ≤ D m t) {Nl lam : ℝ}
    (hNl : 0 < Nl) (hlam0 : 0 ≤ lam)
    (hq1 : lam / Nl ≤ 1)
    (hakS : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j k : ℕ, j + 2 * k ≤ imax →
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
          (fun x ↦ iteratedDerivWithin n (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) ≤
        ENNReal.ofReal (D n t / Nl ^ 2 * (lam / Nl) ^ k * lam ^ j) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
          (fun x ↦ iteratedDerivWithin n (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) ≤
        ENNReal.ofReal (D n t / Nl ^ 2 * (lam / Nl) ^ k * lam ^ j))
    (K : ℕ) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ∧
    Layer.EnvSmooth (Icc a b) (fun s x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ∧
    (∀ s ∈ Icc a b, tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆
      tsupport (g s) ∧
      tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆ tsupport (g s)) ∧
    ∀ m ≤ jm, ∀ t ∈ Icc a b, ∀ j' : ℕ, j' + 2 * K ≤ imax → ∀ w : List (Fin 2), w.length ≤ j' →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) (Icc a b) t) y| ≤
          (K + 1) * (D m t / Nl ^ 2 * lam ^ j') ∧
      |iteratedPartialDeriv w
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) (Icc a b) t) y| ≤
          (K + 1) * (D m t / Nl ^ 2 * lam ^ j') := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hq0 : 0 ≤ lam / Nl := div_nonneg hlam0 hNl.le
  have eR : (fun s x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) =
      fun s x ↦ ∑ k ∈ Finset.range (K + 1),
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re := by
    funext s x; unfold ARing; exact Complex.re_sum _ _
  have eI : (fun s x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) =
      fun s x ↦ ∑ k ∈ Finset.range (K + 1),
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im := by
    funext s x; unfold ARing; exact Complex.im_sum _ _
  have hR : Layer.EnvSmooth (Icc a b) (fun s x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) := by
    rw [eR]; exact ContDiffOn.sum fun k _ ↦ (hA k).1
  have hI : Layer.EnvSmooth (Icc a b) (fun s x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) := by
    rw [eI]; exact ContDiffOn.sum fun k _ ↦ (hA k).2.1
  have hsuppRI : ∀ s ∈ Icc a b,
      tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆ tsupport (g s) ∧
      tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆
        tsupport (g s) := by
    intro s hs
    have hsubR : Function.support (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆
        tsupport (g s) := by
      intro y hy
      by_contra hy'
      apply hy
      change (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K y).re = 0
      unfold ARing; rw [Complex.re_sum]
      exact Finset.sum_eq_zero fun k _ ↦
        image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re)
          (fun hx ↦ hy' (((hA k).2.2 s hs).1 hx))
    have hsubI : Function.support (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆
        tsupport (g s) := by
      intro y hy
      by_contra hy'
      apply hy
      change (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K y).im = 0
      unfold ARing; rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun k _ ↦
        image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im)
          (fun hx ↦ hy' (((hA k).2.2 s hs).2 hx))
    exact ⟨closure_minimal hsubR (isClosed_tsupport _), closure_minimal hsubI (isClosed_tsupport _)⟩
  refine ⟨hR, hI, hsuppRI, ?_⟩
  intro m hm t ht j' hj' w hw y hy
  have hslR : ∀ k x, ContDiffWithinAt ℝ m (fun s ↦
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t :=
    fun k x ↦ ((Layer.timeRows_mul_fun_aux_tslice hab _ (hA k).1 x) t ht).of_le
      (by exact_mod_cast le_top)
  have hslI : ∀ k x, ContDiffWithinAt ℝ m (fun s ↦
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t :=
    fun k x ↦ ((Layer.timeRows_mul_fun_aux_tslice hab _ (hA k).2.1 x) t ht).of_le
      (by exact_mod_cast le_top)
  have eRm :
      (fun x ↦ iteratedDerivWithin m (fun s ↦
        (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) (Icc a b) t) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1),
        iteratedDerivWithin m (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re)
          (Icc a b) t := by
    funext x
    have e1 : (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) =
        fun s ↦ ∑ k ∈ Finset.range (K + 1),
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re := by
      funext s; unfold ARing; exact Complex.re_sum _ _
    rw [e1]
    exact iteratedDerivWithin_fun_sum (f := fun k s ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) ht hU
      (fun k _ ↦ hslR k x)
  have eIm :
      (fun x ↦ iteratedDerivWithin m (fun s ↦
        (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) (Icc a b) t) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1),
        iteratedDerivWithin m (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im)
          (Icc a b) t := by
    funext x
    have e1 : (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) =
        fun s ↦ ∑ k ∈ Finset.range (K + 1),
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im := by
      funext s; unfold ARing; exact Complex.im_sum _ _
    rw [e1]
    exact iteratedDerivWithin_fun_sum (f := fun k s ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) ht hU
      (fun k _ ↦ hslI k x)
  have hxR : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ iteratedDerivWithin m (fun s ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) :=
    fun k ↦ Layer.timeRows_mul_fun_aux_xsmooth hab _ (hA k).1 m t ht
  have hxI : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ iteratedDerivWithin m (fun s ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) :=
    fun k ↦ Layer.timeRows_mul_fun_aux_xsmooth hab _ (hA k).2.1 m t ht
  have hDm := hD m hm t ht
  have hk : ∀ k ∈ Finset.range (K + 1),
      |iteratedPartialDeriv w
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) y| ≤
          D m t / Nl ^ 2 * lam ^ j' ∧
      |iteratedPartialDeriv w
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) y| ≤
          D m t / Nl ^ 2 * lam ^ j' := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨h1, h2⟩ := hakS m hm t ht j' k (by omega)
    have hb0 : 0 ≤ D m t / Nl ^ 2 * (lam / Nl) ^ k * lam ^ j' := by positivity
    have hmono : D m t / Nl ^ 2 * (lam / Nl) ^ k * lam ^ j' ≤ D m t / Nl ^ 2 * lam ^ j' := by
      have hqk : (lam / Nl) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
      have h3 : D m t / Nl ^ 2 * (lam / Nl) ^ k * lam ^ j' ≤ D m t / Nl ^ 2 * 1 * lam ^ j' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqk (by positivity)) (by positivity)
      rw [mul_one] at h3; exact h3
    exact ⟨(Evolution.abs_iterPartial_le_of_cnormOn hb0 h1 w hw y hy).trans hmono,
      (Evolution.abs_iterPartial_le_of_cnormOn hb0 h2 w hw y hy).trans hmono⟩
  have hcard : ((Finset.range (K + 1)).card : ℝ) = K + 1 := by simp
  constructor
  · rw [eRm, Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ hxR k) w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), |iteratedPartialDeriv w
            (fun x ↦ iteratedDerivWithin m (fun s ↦
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) y|
        ≤ ∑ _ ∈ Finset.range (K + 1), D m t / Nl ^ 2 * lam ^ j' :=
          Finset.sum_le_sum fun k hk' ↦ (hk k hk').1
      _ = (K + 1) * (D m t / Nl ^ 2 * lam ^ j') := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  · rw [eIm, Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ hxI k) w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), |iteratedPartialDeriv w
            (fun x ↦ iteratedDerivWithin m (fun s ↦
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) y|
        ≤ ∑ _ ∈ Finset.range (K + 1), D m t / Nl ^ 2 * lam ^ j' :=
          Finset.sum_le_sum fun k hk' ↦ (hk k hk').2
      _ = (K + 1) * (D m t / Nl ^ 2 * lam ^ j') := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Time rows of a first partial derivative of the phase: `(2 γ + CX + Ξ₀) Θ ^ m μ ^ |v|`. -/
private theorem timeRows_vring_s_asm_3_aux_Xrows {a b : ℝ} (hab : a < b) (rg : RingGeom)
    (X : ℝ → R2 → ℝ) (M : ℕ)
    (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ) (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ')
    (hXt : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) (i : Fin 2) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ iteratedPartialDeriv [i] (X s) x) ∧
    ∀ m ≤ jm, ∀ t ∈ Icc a b, ∀ v : List (Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t) y| ≤
        ((2 * γ + CX + Ξ₀) * Θ ^ m) * μ ^ v.length := by
  obtain ⟨hXs, hΞ₀, hμ, hΘ, hrows⟩ := hXt
  refine ⟨(Kit.iterPartial_slice_contDiffOn X a b hXs [i]).1, ?_⟩
  intro m hm t ht v y hy
  have hph := hX t ht
  have hγ := hph.one_le_γ
  have hCX := hph.CX_pos
  have hcomm :
      (fun x ↦ iteratedDerivWithin m (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t) =
      iteratedPartialDeriv [i] (fun x ↦ iteratedDerivWithin m (fun s ↦ X s x) (Icc a b) t) :=
    funext fun x ↦ Layer.timeRows_Xt_aux_comm hab [i] X hXs m t ht x
  rw [hcomm, ← Analysis.iterPartial_append]
  have hμv : 1 ≤ μ ^ v.length := one_le_pow₀ hμ
  have hΘm : 1 ≤ Θ ^ m := one_le_pow₀ hΘ
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    have e0 : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ X s x) (Icc a b) t) = X t := by rfl
    rw [e0]
    have hb := (abs_iteratedPartialDeriv_phase_le_ring rg (X t) M γ CX ℓ' hph).2
        (v ++ [i]) (by simp) y hy
    refine hb.trans ?_
    calc 2 * γ + CX = (2 * γ + CX) * 1 * 1 := by ring
      _ ≤ (2 * γ + CX + Ξ₀) * Θ ^ 0 * μ ^ v.length := by nlinarith
  · have hb := hrows m hm1 hm t ht (v ++ [i]) y hy
    have hlen : (v ++ [i]).length - 1 = v.length := by simp
    rw [hlen] at hb
    refine hb.trans ?_
    calc Ξ₀ * μ ^ v.length * Θ ^ m = Ξ₀ * (Θ ^ m * μ ^ v.length) := by ring
      _ ≤ (2 * γ + CX + Ξ₀) * (Θ ^ m * μ ^ v.length) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * γ + CX + Ξ₀) * Θ ^ m * μ ^ v.length := by ring

/-- Pointwise derivative bounds on the ball of radius `2 ℓ'` give the global `C^j` bound for a field
supported in it. -/
private theorem timeRows_vring_s_asm_3_aux_glob (H : ℝ → R2 → ℝ) {a b : ℝ} {ℓ' : ℝ} (hℓ : 0 < ℓ')
    (hsupp : ∀ s ∈ Icc a b, tsupport (H s) ⊆ Metric.ball (0 : R2) ℓ') (m j : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : List (Fin 2), w.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin m (fun s ↦ H s x) (Icc a b) t) y| ≤ B) :
    Analysis.cnorm j (fun x ↦ iteratedDerivWithin m (fun s ↦ H s x) (Icc a b) t) ≤
          ENNReal.ofReal B :=
  Analysis.cnorm_le_of_forall_le fun w hw x ↦
    Layer.timeRows_structure_aux_glob hB hℓ
          (Layer.timeRows_structure_aux_tsupp H hsupp m ht) h w hw x

/-- Time rows of a parallel velocity term `c q F ∂_i X`. -/
private theorem timeRows_vring_s_asm_3_aux_par {a b : ℝ} (hab : a < b) (rg : RingGeom)
    (X : ℝ → R2 → ℝ) (M : ℕ)
    (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ) (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ')
    (hXt : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) (lam : ℝ) (hμl : μ ≤ lam)
    (F q : ℝ → R2 → ℝ) (hFs : Layer.EnvSmooth (Icc a b) F) (hqs : Layer.EnvSmooth (Icc a b) q)
    (hFsupp : ∀ s ∈ Icc a b, tsupport (F s) ⊆ Metric.ball (0 : R2) ℓ') {n : ℕ} (hn : n ≤ jm) {t : ℝ}
    (ht : t ∈ Icc a b)
    (j : ℕ) (A W : ℕ → ℝ) (hA : ∀ m ≤ n, 0 ≤ A m) (hW : ∀ m ≤ n, 0 ≤ W m)
    (hFb : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) y| ≤
          A m * lam ^ u.length)
    (hqb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ q s x) (Icc a b) t) y| ≤
          W m * lam ^ v.length)
    (c : ℝ) (i : Fin 2) :
    (∀ x, ContDiffWithinAt ℝ n (fun s ↦
          (c * (q s x * F s x)) * iteratedPartialDeriv [i] (X s) x) (Icc a b) t) ∧
    Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦
          (c * (q s x * F s x)) * iteratedPartialDeriv [i] (X s) x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ j * |c| * (2 * γ + CX + Ξ₀) * 2 ^ j * lam ^ j *
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
          ((∑ i' ∈ Finset.range (m + 1),
            (m.choose i' : ℝ) * (A i' * W (m - i'))) * Θ ^ (n - m))) := by
  have hΞ₀ := hXt.2.1
  have hμ := hXt.2.2.1
  have hΘ := hXt.2.2.2.1
  have hph := hX t ht
  have hγ := hph.one_le_γ
  have hCX := hph.CX_pos
  have hℓ := hph.ℓ'_pos
  have hlam1 : 1 ≤ lam := hμ.trans hμl
  obtain ⟨hqF, hqFb⟩ := timeRows_vring_s_asm_3_aux_prod2 hab F q hFs hqs ht j A W hA hW
      hlam1 le_rfl hFb hqb
  have hqF' : Layer.EnvSmooth (Icc a b) (fun s x ↦ c * (q s x * F s x)) := by
    have : (fun z : ℝ × R2 ↦ c * (q z.1 z.2 * F z.1 z.2)) = fun z ↦
        c * (F z.1 z.2 * q z.1 z.2) := by
      grind
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ c * (q z.1 z.2 * F z.1 z.2)) (Icc a b ×ˢ univ)
    rw [this]; exact contDiffOn_const.mul hqF
  set A' : ℕ → ℝ := fun m ↦
      |c| * (2 ^ j * ∑ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i'))) with hA'
  have hA'0 : ∀ m ≤ n, 0 ≤ A' m := fun m hm ↦ by
    simp only [hA']
    refine mul_nonneg (abs_nonneg _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i' hi' ↦ ?_))
    have hi'm : i' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hA i' (hi'm.trans hm)) (hW _ ((Nat.sub_le m i').trans hm)))
  have hcqFb : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin m (fun s ↦ c * (q s x * F s x)) (Icc a b) t) y| ≤
          A' m * lam ^ u.length := by
    intro m hm u hu y hy
    have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hsl : ∀ x, ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ F s x * q s x) (Icc a b) t := fun x ↦
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hqF x) t ht).of_le (by exact_mod_cast le_top)
    have e1 : (fun x ↦ iteratedDerivWithin m (fun s ↦ c * (q s x * F s x)) (Icc a b) t) =
        fun x ↦ c * iteratedDerivWithin m (fun s ↦ F s x * q s x) (Icc a b) t := by
      funext x
      have : (fun s ↦ c * (q s x * F s x)) = fun s ↦ c * (F s x * q s x) := by funext s; ring
      rw [this, iteratedDerivWithin_const_mul ht hU c (hsl x)]
    rw [e1, Analysis.iterPartial_const_mul, abs_mul]
    have h2 := hqFb m hm u hu y hy
    have h2j : (2 : ℝ) ^ u.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hu
    have hS0 : 0 ≤ ∑ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i')) :=
      Finset.sum_nonneg fun i' hi' ↦ by
        have hi'm : i' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
        exact mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (hA i' (hi'm.trans hm)) (hW _ ((Nat.sub_le m i').trans hm)))
    simp only [hA']
    calc |c| * |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin m (fun s ↦ F s x * q s x) (Icc a b) t) y|
        ≤ |c| * (2 ^ u.length * (∑ i' ∈ Finset.range (m + 1),
          (m.choose i' : ℝ) * (A i' * W (m - i'))) * lam ^ u.length) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ |c| * (2 ^ j * (∑ i' ∈ Finset.range (m + 1),
          (m.choose i' : ℝ) * (A i' * W (m - i'))) * lam ^ u.length) := by
          refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j hS0) (by positivity))
              (abs_nonneg _)
      _ = |c| * (2 ^ j * ∑ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i'))) *
          lam ^ u.length := by ring
  obtain ⟨hTs, hTb⟩ := timeRows_vring_s_asm_3_aux_Xrows hab rg X M γ CX ℓ' Ξ₀ μ Θ jm hX hXt i
  obtain ⟨hPs, hPb⟩ := timeRows_vring_s_asm_3_aux_prod2 hab (fun s x ↦ c * (q s x * F s x))
    (fun s x ↦ iteratedPartialDeriv [i] (X s) x) hqF' hTs ht j A' (fun m ↦
      (2 * γ + CX + Ξ₀) * Θ ^ m) hA'0
    (fun m _ ↦ by positivity) hμ hμl hcqFb (fun m hm v _ y hy ↦ hTb m (hm.trans hn) t ht v y hy)
  refine ⟨fun x ↦ ((Layer.timeRows_mul_fun_aux_tslice hab _ hPs x) t ht).of_le
      (by exact_mod_cast le_top), ?_⟩
  have hPsupp : ∀ s ∈ Icc a b,
      tsupport (fun x ↦ (c * (q s x * F s x)) * iteratedPartialDeriv [i] (X s) x) ⊆
      Metric.ball (0 : R2) ℓ' :=
    fun s hs ↦ (tsupport_mul_subset_left (f := fun x ↦ c * (q s x * F s x))
      (g := fun x ↦ iteratedPartialDeriv [i] (X s) x)).trans
      ((tsupport_mul_subset_right (f := fun _ ↦ c) (g := fun x ↦ q s x * F s x)).trans
        ((tsupport_mul_subset_right (f := fun x ↦ q s x) (g := fun x ↦ F s x)).trans (hFsupp s hs)))
  set S : ℕ → ℝ := fun m ↦ ∑ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i'))
  set Bt : ℝ :=
    2 ^ j * (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (A' m * ((2 * γ + CX + Ξ₀) * Θ ^ (n - m)))) * lam ^ j with hBt
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) * (A' m * ((2 * γ + CX + Ξ₀) * Θ ^ (n - m))) :=
    Finset.sum_nonneg fun m hm ↦ by
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA'0 m hmn) (by positivity))
  have hBt0 : 0 ≤ Bt := by rw [hBt]; positivity
  have hball : ∀ w : List (Fin 2), w.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
        (fun s ↦ (c * (q s x * F s x)) * iteratedPartialDeriv [i] (X s) x) (Icc a b) t) y| ≤
          Bt := by
    intro w hw y hy
    refine (hPb n le_rfl w hw y hy).trans ?_
    rw [hBt]
    have h2j : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hw
    have hlj : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hlam1 hw
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2j hsum0) hlj (pow_nonneg (by linarith) _)
        (by positivity)
  refine (timeRows_vring_s_asm_3_aux_glob _ hℓ hPsupp n j ht hBt0 hball).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hBt, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [hA']
  ring

/-- Componentwise `C^j` time-row bounds give the vector bound. -/
private theorem timeRows_vring_s_pot_6_aux_vecOn (v : ℝ → R2 → R2) (f0 f1 : ℝ → R2 → ℝ) {J : Set ℝ}
    {t : ℝ} {n : ℕ}
    (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J) (h0 : ∀ s ∈ J, ∀ x, v s x 0 = f0 s x)
    (h1 : ∀ s ∈ J, ∀ x, v s x 1 = f1 s x)
    (hc0 : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ f0 s x) J t)
    (hc1 : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ f1 s x) J t)
    {j : ℕ} {B : ℝ≥0∞}
    (hb0 : Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ f0 s x) J t) ≤ B)
    (hb1 : Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ f1 s x) J t) ≤ B) :
    Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t) ≤ B := by
  have e0 : ∀ x, EqOn (fun s ↦ v s x 0) (fun s ↦ f0 s x) J := fun x s hs ↦ h0 s hs x
  have e1 : ∀ x, EqOn (fun s ↦ v s x 1) (fun s ↦ f1 s x) J := fun x s hs ↦ h1 s hs x
  have hcv : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ v s x) J t := fun x ↦
    contDiffWithinAt_euclidean.2 (Fin.forall_fin_two.2
      ⟨(hc0 x).congr (e0 x) (e0 x ht), (hc1 x).congr (e1 x) (e1 x ht)⟩)
  have c0 : (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t 0) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ f0 s x) J t := by
    funext x
    rw [← iteratedDerivWithin_congr (e0 x) ht]
    exact (Layer.timeRows_Xt_aux_clm
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) (hcv x) hJ ht).symm
  have c1 : (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t 1) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ f1 s x) J t := by
    funext x
    rw [← iteratedDerivWithin_congr (e1 x) ht]
    exact (Layer.timeRows_Xt_aux_clm
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) (hcv x) hJ ht).symm
  unfold Layer.cnormV
  rw [c0, c1]
  exact max_le hb0 hb1

/-- Time rows of a perpendicular velocity term `c q ∂_i F`. -/
private theorem timeRows_vring_s_pot_6_aux_perp {a b : ℝ} (hab : a < b) (F q : ℝ → R2 → ℝ)
    (hFs : Layer.EnvSmooth (Icc a b) F) (hqs : Layer.EnvSmooth (Icc a b) q) {ℓ' : ℝ} (hℓ : 0 < ℓ')
    (hFsupp : ∀ s ∈ Icc a b, tsupport (F s) ⊆ Metric.ball (0 : R2) ℓ') (j n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b)
    (A W : ℕ → ℝ) (hA : ∀ m ≤ n, 0 ≤ A m) (hW : ∀ m ≤ n, 0 ≤ W m) {lam : ℝ} (hlam : 1 ≤ lam)
    (hFb : ∀ m ≤ n, ∀ w : List (Fin 2), w.length ≤ j + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) y| ≤
          A m * lam ^ w.length)
    (hqb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ q s x) (Icc a b) t) y| ≤
          W m * lam ^ v.length)
    (c : ℝ) (i : Fin 2) :
    (∀ x, ContDiffWithinAt ℝ n (fun s ↦
          c * (q s x * iteratedPartialDeriv [i] (F s) x)) (Icc a b) t) ∧
    Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦
          c * (q s x * iteratedPartialDeriv [i] (F s) x)) (Icc a b) t) ≤
      ENNReal.ofReal
          (|c| * (2 ^ j * (∑ i' ∈ Finset.range (n + 1),
            (n.choose i' : ℝ) * (A i' * lam * W (n - i'))) *
        lam ^ j)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hlam0 : 0 ≤ lam := by linarith
  set F' : ℝ → R2 → ℝ := fun s x ↦ iteratedPartialDeriv [i] (F s) x
  have hF's : Layer.EnvSmooth (Icc a b) F' := (Kit.iterPartial_slice_contDiffOn F a b hFs [i]).1
  have hF'supp : ∀ s ∈ Icc a b, tsupport (F' s) ⊆ Metric.ball (0 : R2) ℓ' := fun s hs ↦
    (tsupport_iteratedPartialDeriv_subset [i] _).trans (hFsupp s hs)
  have hF'b : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin m (fun s ↦ F' s x) (Icc a b) t) y| ≤
          (A m * lam) * lam ^ u.length := by
    intro m hm u hu y hy
    have e : (fun x ↦ iteratedDerivWithin m (fun s ↦ F' s x) (Icc a b) t) =
        iteratedPartialDeriv [i] (fun y ↦ iteratedDerivWithin m (fun s ↦ F s y) (Icc a b) t) := by
      funext x; exact Layer.timeRows_Xt_aux_comm hab [i] F hFs m t ht x
    rw [e, ← Analysis.iterPartial_append]
    have h := hFb m hm (u ++ [i]) (by simp; omega) y hy
    calc |iteratedPartialDeriv (u ++ [i]) (fun y ↦
          iteratedDerivWithin m (fun s ↦ F s y) (Icc a b) t) y|
        ≤ A m * lam ^ (u ++ [i]).length := h
      _ = (A m * lam) * lam ^ u.length := by simp [pow_succ]; ring
  obtain ⟨hPs, hPb⟩ := timeRows_vring_s_asm_3_aux_prod2 hab F' q hF's hqs ht j (fun m ↦ A m * lam) W
    (fun m hm ↦ mul_nonneg (hA m hm) hlam0) hW hlam le_rfl hF'b hqb
  set Sn := ∑ i' ∈ Finset.range (n + 1), (n.choose i' : ℝ) * (A i' * lam * W (n - i')) with hSn
  have hSn0 : 0 ≤ Sn := Finset.sum_nonneg fun i' hi' ↦ by
    have hi'n : i' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    have := hA i' hi'n; have := hW (n - i') (by omega); positivity
  have hglob : ∀ w : List (Fin 2), w.length ≤ j → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ F' s x * q s x) (Icc a b) t)
          x| ≤ 2 ^ j * Sn * lam ^ j := by
    refine Layer.timeRows_structure_aux_glob (by positivity) hℓ
      (Layer.timeRows_structure_aux_tsupp (fun s x ↦ F' s x * q s x)
        (fun s hs ↦ (tsupport_mul_subset_left (f := F' s) (g := q s)).trans (hF'supp s hs)) n ht) ?_
    intro w hw y hy
    refine (hPb n le_rfl w hw y hy).trans ?_
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hw
    have h3 : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hlam hw
    rw [← hSn]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hSn0) h3 (pow_nonneg hlam0 _) (by positivity)
  have hPx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ F' s x * q s x) (Icc a b) :=
    fun x ↦ Layer.timeRows_mul_fun_aux_tslice hab _ hPs x
  have hcx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ c * (q s x * iteratedPartialDeriv [i] (F s) x))
      (Icc a b) := by
    intro x
    have : (fun s ↦ c * (q s x * iteratedPartialDeriv [i] (F s) x)) = fun s ↦
        c * (F' s x * q s x) := by
      grind
    rw [this]; exact contDiffOn_const.mul (hPx x)
  refine ⟨fun x ↦ ((hcx x) t ht).of_le (by exact_mod_cast le_top), ?_⟩
  have e :
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        c * (q s x * iteratedPartialDeriv [i] (F s) x)) (Icc a b) t) =
      fun x ↦ c * iteratedDerivWithin n (fun s ↦ F' s x * q s x) (Icc a b) t := by
    funext x
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ F' s x * q s x) (Icc a b) t :=
      ((hPx x) t ht).of_le (by exact_mod_cast le_top)
    have : (fun s ↦ c * (q s x * iteratedPartialDeriv [i] (F s) x)) = fun s ↦
        c * (F' s x * q s x) := by
      grind
    rw [this, iteratedDerivWithin_const_mul ht hU c h1]
  rw [e]
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hglob w hw x) (abs_nonneg c)

/-- `pd i f` is the iterated partial derivative along `[i]`. -/
theorem timeRows_vring_s_pot_6_aux_pd (f : R2 → ℝ) (i : Fin 2) (x : R2) :
    pd i f x = iteratedPartialDeriv [i] f x := by rfl

/-- Time rows of the perpendicular `sin` and `cos` velocity parts. -/
private theorem timeRows_vring_s_pot_6_aux_perpParts {a b : ℝ} (hab : a < b)
    (rg : RingGeom) (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ) (N : ℝ) (l : ℕ) (g : ℝ → R2 → ℝ) (K : ℕ) {ℓ' : ℝ} (hℓ : 0 < ℓ')
    (hℓR : ℓ' ≤ rg.R₀)
    (hRs : Layer.EnvSmooth (Icc a b) (fun s x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re))
    (hIs : Layer.EnvSmooth (Icc a b) (fun s x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im))
    (hRsupp : ∀ s ∈ Icc a b, tsupport (fun x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆
      Metric.ball (0 : R2) ℓ')
    (hIsupp : ∀ s ∈ Icc a b, tsupport (fun x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆
      Metric.ball (0 : R2) ℓ')
    (qr : ℝ → R2 → ℝ) (hqs : Layer.EnvSmooth (Icc a b) qr)
    (hqeq : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) rg.R₀, qr t y = (rg.radN (xc t) y)⁻¹)
    (n j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {lam : ℝ} (hlam : 1 ≤ lam) (A W : ℕ → ℝ)
    (hA : ∀ m ≤ n, 0 ≤ A m) (hW : ∀ m ≤ n, 0 ≤ W m)
    (hRb : ∀ m ≤ n, ∀ w : List (Fin 2), w.length ≤ j + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin m
        (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) (Icc a b) t) y| ≤
          A m * lam ^ w.length)
    (hIb : ∀ m ≤ n, ∀ w : List (Fin 2), w.length ≤ j + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin m
        (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) (Icc a b) t) y| ≤
          A m * lam ^ w.length)
    (hqb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ qr s x) (Icc a b) t) y| ≤
          W m * lam ^ v.length) :
    Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ j * (∑ i' ∈ Finset.range (n + 1),
          (n.choose i' : ℝ) * (A i' * lam * W (n - i'))) * lam ^ j) ∧
    Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ j * (∑ i' ∈ Finset.range (n + 1),
          (n.choose i' : ℝ) * (A i' * lam * W (n - i'))) * lam ^ j) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set FR : ℝ → R2 → ℝ := fun s x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re with hFR
  set FI : ℝ → R2 → ℝ := fun s x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im with hFI
  have hI := fun (c : ℝ) (i : Fin 2) ↦
      timeRows_vring_s_pot_6_aux_perp hab FI qr hIs hqs hℓ hIsupp j n ht A W hA hW hlam
    hIb hqb c i
  have hR := fun (c : ℝ) (i : Fin 2) ↦
      timeRows_vring_s_pot_6_aux_perp hab FR qr hRs hqs hℓ hRsupp j n ht A W hA hW hlam
    hRb hqb c i
  have h1a : |(1 : ℝ)| = 1 := abs_one
  have h1a' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hcomp : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ Metric.ball (0 : R2) ℓ') →
      ∀ s ∈ Icc a b, ∀ (x : R2) (i : Fin 2),
        (rg.radN (xc s) x)⁻¹ * pd i (F s) x = qr s x * iteratedPartialDeriv [i] (F s) x := by
    intro F hF s hs x i
    rw [timeRows_vring_s_pot_6_aux_pd]
    by_cases hx : x ∈ Metric.ball (0 : R2) rg.R₀
    · rw [hqeq s hs x hx]
    · have hx' : x ∉ tsupport (iteratedPartialDeriv [i] (F s)) := fun h ↦
        hx (Metric.ball_subset_ball hℓR (hF s hs ((tsupport_iteratedPartialDeriv_subset [i] _) h)))
      rw [image_eq_zero_of_notMem_tsupport hx', mul_zero, mul_zero]
  have hS0 : ∀ s ∈ Icc a b, ∀ x, vPerpSRing rg (xc s) N l (X s) (g s) K x 0 =
      (-1) * (qr s x * iteratedPartialDeriv [1] (FI s) x) := by
    intro s hs x
    rw [← hcomp FI hIsupp s hs x 1]
    simp [vPerpSRing, perpGrad, hFI, e, PiLp.smul_apply, PiLp.add_apply]
  have hS1 : ∀ s ∈ Icc a b, ∀ x, vPerpSRing rg (xc s) N l (X s) (g s) K x 1 =
      1 * (qr s x * iteratedPartialDeriv [0] (FI s) x) := by
    intro s hs x
    rw [← hcomp FI hIsupp s hs x 0]
    simp [vPerpSRing, perpGrad, hFI, e, PiLp.smul_apply, PiLp.add_apply]
  have hC0 : ∀ s ∈ Icc a b, ∀ x, vPerpCRing rg (xc s) N l (X s) (g s) K x 0 =
      1 * (qr s x * iteratedPartialDeriv [1] (FR s) x) := by
    intro s hs x
    rw [← hcomp FR hRsupp s hs x 1]
    simp [vPerpCRing, perpGrad, hFR, e, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply]
  have hC1 : ∀ s ∈ Icc a b, ∀ x, vPerpCRing rg (xc s) N l (X s) (g s) K x 1 =
      (-1) * (qr s x * iteratedPartialDeriv [0] (FR s) x) := by
    intro s hs x
    rw [← hcomp FR hRsupp s hs x 0]
    simp [vPerpCRing, perpGrad, hFR, e, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply]
  constructor
  · refine timeRows_vring_s_pot_6_aux_vecOn _ _ _ hU ht hS0 hS1 (hI (-1) 1).1 (hI 1 0).1 ?_ ?_
    · simpa [h1a'] using (hI (-1) 1).2
    · simpa [h1a] using (hI 1 0).2
  · refine timeRows_vring_s_pot_6_aux_vecOn _ _ _ hU ht hC0 hC1 (hR 1 1).1 (hR (-1) 0).1 ?_ ?_
    · simpa [h1a] using (hR 1 1).2
    · simpa [h1a'] using (hR (-1) 0).2

/-- Arithmetic folding the binomial sum of the perpendicular time rows into
`2 ^ n a Cr Ξc ^ n λ phaseConv G ρ n`. -/
private theorem timeRows_vring_s_pot_6_aux_perpSum (G : ℕ → ℝ → ℝ) (ρ Θ t : ℝ) (n : ℕ)
    (hΘ : 0 ≤ Θ) (hΘρ : Θ ≤ ρ)
    (hG : ∀ i ≤ n, 0 ≤ G i t) {a Cr Ξc lam : ℝ} (ha : 0 ≤ a) (hCr : 0 ≤ Cr) (hΞc : 1 ≤ Ξc)
    (hlam : 0 ≤ lam) :
    ∑ i' ∈ Finset.range (n + 1), (n.choose i' : ℝ) *
        (a * Layer.phaseConv G ρ i' t * lam * (Cr * Ξc ^ (n - i') * Θ ^ (n - i'))) ≤
      2 ^ n * a * Cr * Ξc ^ n * lam * Layer.phaseConv G ρ n t := by
  have hconv := Layer.timeRows_structure_aux_conv G ρ Θ t n hΘ hΘρ hG
  have hΞ : ∀ i' ∈ Finset.range (n + 1), Ξc ^ (n - i') ≤ Ξc ^ n := fun i' _ ↦
    pow_le_pow_right₀ hΞc (Nat.sub_le _ _)
  have hρ : 0 ≤ ρ := hΘ.trans hΘρ
  have hP : ∀ i ≤ n, 0 ≤ Layer.phaseConv G ρ i t := fun i hi ↦ Finset.sum_nonneg fun i' hi' ↦
    mul_nonneg (hG i' ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')).trans hi)) (pow_nonneg hρ _)
  calc ∑ i' ∈ Finset.range (n + 1), (n.choose i' : ℝ) *
          (a * Layer.phaseConv G ρ i' t * lam * (Cr * Ξc ^ (n - i') * Θ ^ (n - i')))
      ≤ ∑ i' ∈ Finset.range (n + 1), (a * Cr * Ξc ^ n * lam) *
          ((n.choose i' : ℝ) * (Layer.phaseConv G ρ i' t * Θ ^ (n - i'))) := by
        refine Finset.sum_le_sum fun i' hi' ↦ ?_
        have hi'n : i' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
        have h1 := hΞ i' hi'
        have hP' := hP i' hi'n
        have : 0 ≤ (n.choose i' : ℝ) *
            (a * Layer.phaseConv G ρ i' t * lam * (Cr * Θ ^ (n - i'))) := by
          positivity
        calc (n.choose i' : ℝ) * (a * Layer.phaseConv G ρ i' t * lam *
            (Cr * Ξc ^ (n - i') * Θ ^ (n - i')))
            = Ξc ^ (n - i') * ((n.choose i' : ℝ) *
              (a * Layer.phaseConv G ρ i' t * lam * (Cr * Θ ^ (n - i')))) := by ring
          _ ≤ Ξc ^ n * ((n.choose i' : ℝ) *
              (a * Layer.phaseConv G ρ i' t * lam * (Cr * Θ ^ (n - i')))) :=
            mul_le_mul_of_nonneg_right h1 this
          _ = (a * Cr * Ξc ^ n * lam) *
              ((n.choose i' : ℝ) * (Layer.phaseConv G ρ i' t * Θ ^ (n - i'))) := by ring
    _ = (a * Cr * Ξc ^ n * lam) * ∑ i' ∈ Finset.range (n + 1),
        (n.choose i' : ℝ) * (Layer.phaseConv G ρ i' t * Θ ^ (n - i')) := by
        rw [Finset.mul_sum]
    _ ≤ (a * Cr * Ξc ^ n * lam) * (2 ^ n * Layer.phaseConv G ρ n t) :=
        mul_le_mul_of_nonneg_left hconv (by have := le_trans zero_le_one hΞc; positivity)
    _ = 2 ^ n * a * Cr * Ξc ^ n * lam * Layer.phaseConv G ρ n t := by ring

/-- Time rows of the parallel velocity parts:
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv G (μ Θ) n / (N l) λ ^ j`. -/
theorem timeRows_vring_s_asm_3_aux_parParts (rg : RingGeom) (jm imax : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (k : Fin 2),
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vParSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vParCRing rg (xc s) N l (X s) (g s) K x k) ∧
        ∀ t ∈ Icc a b, tsupport (fun x ↦ vParSRing rg (xc t) N l (X t) (g t) K x k) ⊆
          tsupport (g t) ∧
          tsupport (fun x ↦ vParCRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vParCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) := by
  obtain ⟨C₁, hC₁, e₁, hak⟩ := timeRows_aRing_ring rg jm imax
  obtain ⟨Cr, hCr0, hrad⟩ := timeRows_radInv_ring rg jm imax
  refine ⟨2 * 4 ^ (imax + jm) * ((imax : ℝ) + 1) * C₁ * Cr, by positivity, e₁ + jm + 1, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl g G lam hE hμl hr0
  have hXs := hXt.1
  have hΞ₀ := hXt.2.1
  have hμ := hXt.2.2.1
  have hΘ := hXt.2.2.2.1
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hNl : 0 < N * l := by positivity
  have hE0 : ∀ s ∈ Icc a b, Layer.EnvHyp (g s) ℓ' (G 0 s) lam (N * l) imax := by
    intro s hs
    have h := hE.2 0 (Nat.zero_le _) s hs
    simpa only [iteratedDerivWithin_zero] using h
  have ht0 : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hph0 := hX a ht0
  have hγ := hph0.one_le_γ
  have hCX := hph0.CX_pos
  have hℓ := hph0.ℓ'_pos
  have hℓR : 2 * ℓ' ≤ rg.R₀ := by
    have h1 := hph0.ℓ'_le
    unfold ell0Ring at h1
    have : min 1 (min (rg.R₀ / 2) ((((2 : ℝ) ^ (-(1 / 2 : ℝ))) - 1 / 3) / CX)) ≤ rg.R₀ / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hballR : Metric.ball (0 : R2) (2 * ℓ') ⊆ Metric.ball (0 : R2) rg.R₀ :=
    Metric.ball_subset_ball hℓR
  have hB0 : 0 ≤ γ + CX + Ξ₀ + Ξc := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  have hμΘ : 0 ≤ μ * Θ := mul_nonneg (by linarith) hΘ0
  have hΘρ : Θ ≤ μ * Θ := le_mul_of_one_le_left hΘ0 hμ
  have hgsupp : ∀ s ∈ Icc a b, tsupport (g s) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun s hs ↦ (hE0 s hs).supp
  have hG0 : ∀ m ≤ jm, ∀ t ∈ Icc a b, 0 ≤ G m t := fun m hm t ht ↦ (hE.2 m hm t ht).G0_nonneg
  obtain ⟨qr, hqrs, hqr_eq, hqr_rows⟩ := hrad hab xc hxc hxcs Ξc Θ lam hΞc hΘ hr0 hxcr
  have hA := fun k ↦ timeRows_aRing_smooth_ring hab rg xc hxc hxcs X M γ CX ℓ' hX hXs N hN l hl
      g hE.1 hgsupp k
  have hakS0 := hak hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl g
      G lam hE hμl hr0
  set D : ℕ → ℝ → ℝ := fun m t ↦
      C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁ * Layer.phaseConv G (μ * Θ) m t with hDdef
  have hP0 : ∀ m ≤ jm, ∀ t ∈ Icc a b, 0 ≤ Layer.phaseConv G (μ * Θ) m t := by
    intro m hm t ht; unfold Layer.phaseConv
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hG0 i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm) t ht)
        (pow_nonneg hμΘ _)
  have hD0 : ∀ m ≤ jm, ∀ t ∈ Icc a b, 0 ≤ D m t := fun m hm t ht ↦ by
    rw [hDdef]; exact mul_nonneg (mul_nonneg hC₁ (pow_nonneg hB0 _)) (hP0 m hm t ht)
  have hakS : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j k : ℕ, j + 2 * k ≤ imax →
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
          (fun x ↦ iteratedDerivWithin n (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) ≤
        ENNReal.ofReal (D n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
          (fun x ↦ iteratedDerivWithin n (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) ≤
        ENNReal.ofReal (D n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) := by
    intro n hn t ht j k hjk
    have h := hakS0 n hn t ht j k hjk
    have e : C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁ *
        (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) =
        D n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j := by rw [hDdef]; ring
    rw [e] at h
    exact h
  have hEt0 := hE.2 0 (Nat.zero_le _) a ht0
  have hlam1 : 1 ≤ lam := hEt0.one_le_lam
  have hlam0 : 0 ≤ lam := by linarith
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hEt0.lam_le
  have hAr := fun K ↦ timeRows_vring_s_asm_3_aux_Arows hab rg xc X N l g hA (jm := jm)
      (imax := imax) hD0 hNl hlam0 hq1 hakS K
  have hcomp : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
      ∀ s ∈ Icc a b, ∀ (x : R2), (rg.radN (xc s) x)⁻¹ * F s x = qr s x * F s x := by
    intro F hF s hs x
    by_cases hx : x ∈ Metric.ball (0 : R2) rg.R₀
    · rw [hqr_eq s hs x hx]
    · have hx' : x ∉ tsupport (F s) := fun h ↦
        hx (hballR ((Metric.ball_subset_ball (by linarith)) ((hF s hs).trans (hgsupp s hs) h)))
      rw [image_eq_zero_of_notMem_tsupport hx', mul_zero, mul_zero]
  have hpS0 : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
      ∀ s ∈ Icc a b, ∀ x,
      (((rg.radN (xc s) x)⁻¹ * (N * l * F s x)) • perpGrad (X s) x) 0 =
        (-(N * l) * (qr s x * F s x)) * iteratedPartialDeriv [1] (X s) x := by
    intro F hF s hs x
    have h := hcomp F hF s hs x
    have e1 : (rg.radN (xc s) x)⁻¹ * (N * l * F s x) = N * l * (qr s x * F s x) := by
      rw [← h]; ring
    rw [e1]
    simp [perpGrad, e, PiLp.smul_apply, PiLp.add_apply, timeRows_vring_s_pot_6_aux_pd]
  have hpS1 : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
      ∀ s ∈ Icc a b, ∀ x,
      (((rg.radN (xc s) x)⁻¹ * (N * l * F s x)) • perpGrad (X s) x) 1 =
        ((N * l) * (qr s x * F s x)) * iteratedPartialDeriv [0] (X s) x := by
    intro F hF s hs x
    have h := hcomp F hF s hs x
    have e1 : (rg.radN (xc s) x)⁻¹ * (N * l * F s x) = N * l * (qr s x * F s x) := by
      rw [← h]; ring
    rw [e1]
    simp [perpGrad, e, PiLp.smul_apply, PiLp.add_apply, timeRows_vring_s_pot_6_aux_pd]
  refine ⟨?_, ?_⟩
  · intro K k
    obtain ⟨hRs, hIs, hsuppRI, -⟩ := hAr K
    have hRsupp : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆ tsupport (g s) :=
      fun s hs ↦ (hsuppRI s hs).1
    have hIsupp : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆ tsupport (g s) :=
      fun s hs ↦ (hsuppRI s hs).2
    have hprodS : ∀ (F : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) F → ∀ (c : ℝ) (i : Fin 2),
        Layer.EnvSmooth (Icc a b) (fun s x ↦
          (c * (qr s x * F s x)) * iteratedPartialDeriv [i] (X s) x) := by
      intro F hF c i
      have hT : Layer.EnvSmooth (Icc a b) (fun s x ↦ iteratedPartialDeriv [i] (X s) x) :=
        (Kit.iterPartial_slice_contDiffOn X a b hXs [i]).1
      exact (contDiffOn_const.mul (hqrs.mul hF)).mul hT
    have hsuppV : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
        ∀ t ∈ Icc a b, ∀ k' : Fin 2,
        tsupport (fun x ↦ (((rg.radN (xc t) x)⁻¹ * (N * l * F t x)) • perpGrad (X t) x) k') ⊆
          tsupport (g t) := by
      intro F hF t ht k'
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
      by_contra hx'
      apply hx
      have h0 : F t x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx' (hF t ht h))
      simp [h0]
    refine ⟨?_, ?_, fun t ht ↦ ⟨hsuppV _ hRsupp t ht k, hsuppV _ hIsupp t ht k⟩⟩
    · fin_cases k
      · refine (hprodS _ hRs (-(N * l)) 1).congr fun z hz ↦ ?_
        exact hpS0 _ hRsupp z.1 (Set.mem_prod.1 hz).1 z.2
      · refine (hprodS _ hRs (N * l) 0).congr fun z hz ↦ ?_
        exact hpS1 _ hRsupp z.1 (Set.mem_prod.1 hz).1 z.2
    · fin_cases k
      · refine (hprodS _ hIs (-(N * l)) 1).congr fun z hz ↦ ?_
        exact hpS0 _ hIsupp z.1 (Set.mem_prod.1 hz).1 z.2
      · refine (hprodS _ hIs (N * l) 0).congr fun z hz ↦ ?_
        exact hpS1 _ hIsupp z.1 (Set.mem_prod.1 hz).1 z.2
  · intro n hn t ht j K hjK
    obtain ⟨hRs, hIs, hsuppRI, hpt⟩ := hAr K
    have hRsupp : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆ tsupport (g s) :=
      fun s hs ↦ (hsuppRI s hs).1
    have hIsupp : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆ tsupport (g s) :=
      fun s hs ↦ (hsuppRI s hs).2
    have hRsupp' : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆
        Metric.ball (0 : R2) ℓ' :=
      fun s hs ↦ (hRsupp s hs).trans (hgsupp s hs)
    have hIsupp' : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆
        Metric.ball (0 : R2) ℓ' :=
      fun s hs ↦ (hIsupp s hs).trans (hgsupp s hs)
    set A : ℕ → ℝ := fun m ↦ (K + 1) * (D m t / (N * l) ^ 2) with hAdef
    have hA0 : ∀ m ≤ n, 0 ≤ A m := fun m hm ↦ by
      rw [hAdef]; exact mul_nonneg (by positivity)
          (div_nonneg (hD0 m (hm.trans hn) t ht) (by positivity))
    have hFbR : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin m
          (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) (Icc a b) t) y| ≤
            A m * lam ^ u.length :=
      fun m hm u hu y hy ↦ (hpt m (hm.trans hn) t ht u.length (by omega) u le_rfl y hy).1.trans
            (le_of_eq (by rw [hAdef]; ring))
    have hFbI : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin m
          (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) (Icc a b) t) y| ≤
            A m * lam ^ u.length :=
      fun m hm u hu y hy ↦ (hpt m (hm.trans hn) t ht u.length (by omega) u le_rfl y hy).2.trans
            (le_of_eq (by rw [hAdef]; ring))
    set W : ℕ → ℝ := fun m ↦ Cr * Ξc ^ m * Θ ^ m with hWdef
    have hW0 : ∀ m ≤ n, 0 ≤ W m := fun m _ ↦ by rw [hWdef]; positivity
    have hqb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ qr s x) (Icc a b) t) y| ≤
            W m * lam ^ v.length :=
      fun m hm v hv y hy ↦ (hqr_rows m (hm.trans hn) t ht v (by omega) y (hballR hy)).trans
            (le_of_eq (by rw [hWdef]))
    have hparR := fun (c : ℝ) (i : Fin 2) ↦
        timeRows_vring_s_asm_3_aux_par hab rg X M γ CX ℓ' Ξ₀ μ Θ jm hX hXt lam hμl
      _ qr hRs hqrs hRsupp' hn ht j A W hA0 hW0 hFbR hqb c i
    have hparI := fun (c : ℝ) (i : Fin 2) ↦
        timeRows_vring_s_asm_3_aux_par hab rg X M γ CX ℓ' Ξ₀ μ Θ jm hX hXt lam hμl
      _ qr hIs hqrs hIsupp' hn ht j A W hA0 hW0 hFbI hqb c i
    set Ssum : ℝ := ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
      ((∑ i' ∈ Finset.range (m + 1),
        (m.choose i' : ℝ) * (A i' * W (m - i'))) * Θ ^ (n - m)) with hSsum
    have habsc : ∀ c : ℝ, |c| = N * l → 2 ^ j * |c| * (2 * γ + CX + Ξ₀) * 2 ^ j * lam ^ j * Ssum ≤
        2 * 4 ^ (imax + jm) * ((imax : ℝ) + 1) * C₁ * Cr * (γ + CX + Ξ₀ + Ξc) ^ (e₁ + jm + 1) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j) := by
      intro c hc
      rw [hc]
      set Q : ℝ := ((K : ℝ) + 1) * Cr * Ξc ^ jm * (C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁) /
          (N * l) ^ 2 with hQ
      have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
      have hinner : ∀ m ≤ n, ∑ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i')) ≤
          Q * (2 ^ m * Layer.phaseConv G (μ * Θ) m t) := by
        intro m hm
        have hterm : ∀ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i')) ≤
            Q * ((m.choose i' : ℝ) * (Layer.phaseConv G (μ * Θ) i' t * Θ ^ (m - i'))) := by
          intro i' hi'
          have hi'm : i' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
          have hΞ : Ξc ^ (m - i') ≤ Ξc ^ jm := pow_le_pow_right₀ hΞc (by omega)
          have hPi := hP0 i' ((hi'm.trans hm).trans hn) t ht
          rw [hAdef, hWdef, hDdef, hQ]
          have e1 : (m.choose i' : ℝ) *
              (((K : ℝ) + 1) * (C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁ *
                Layer.phaseConv G (μ * Θ) i' t / (N * l) ^ 2) *
              (Cr * Ξc ^ (m - i') * Θ ^ (m - i'))) =
              (((K : ℝ) + 1) * Cr * Ξc ^ (m - i') * (C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁) / (N * l) ^ 2) *
                ((m.choose i' : ℝ) * (Layer.phaseConv G (μ * Θ) i' t * Θ ^ (m - i'))) := by ring
          rw [e1]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ (by positivity))
              (by positivity)
        calc ∑ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i'))
            ≤ ∑ i' ∈ Finset.range (m + 1),
              Q * ((m.choose i' : ℝ) * (Layer.phaseConv G (μ * Θ) i' t * Θ ^ (m - i'))) :=
              Finset.sum_le_sum hterm
          _ = Q * ∑ i' ∈ Finset.range (m + 1),
              (m.choose i' : ℝ) * (Layer.phaseConv G (μ * Θ) i' t * Θ ^ (m - i')) := by
              rw [Finset.mul_sum]
          _ ≤ Q * (2 ^ m * Layer.phaseConv G (μ * Θ) m t) :=
              mul_le_mul_of_nonneg_left (Layer.timeRows_structure_aux_conv G (μ * Θ) Θ t m hΘ0 hΘρ
                (fun i hi ↦ hG0 i ((hi.trans hm).trans hn) t ht)) hQ0
      have houter : Ssum ≤ Q * 2 ^ n * (2 ^ n * Layer.phaseConv G (μ * Θ) n t) := by
        rw [hSsum]
        calc ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
              ((∑ i' ∈ Finset.range (m + 1), (m.choose i' : ℝ) * (A i' * W (m - i'))) * Θ ^ (n - m))
            ≤ ∑ m ∈ Finset.range (n + 1),
              (n.choose m : ℝ) * ((Q * (2 ^ n * Layer.phaseConv G (μ * Θ) m t)) * Θ ^ (n - m)) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right ((hinner m hmn).trans ?_) (pow_nonneg hΘ0 _))
                  (by positivity)
              have h2 : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hmn
              exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h2 (hP0 m (hmn.trans hn) t ht)) hQ0
          _ = Q * 2 ^ n * ∑ m ∈ Finset.range (n + 1),
              (n.choose m : ℝ) * (Layer.phaseConv G (μ * Θ) m t * Θ ^ (n - m)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ Q * 2 ^ n * (2 ^ n * Layer.phaseConv G (μ * Θ) n t) :=
              mul_le_mul_of_nonneg_left (Layer.timeRows_structure_aux_conv G (μ * Θ) Θ t n hΘ0 hΘρ
                (fun i hi ↦ hG0 i (hi.trans hn) t ht)) (by positivity)
      have hPn := hP0 n hn t ht
      have h2γ : 2 * γ + CX + Ξ₀ ≤ 2 * (γ + CX + Ξ₀ + Ξc) := by linarith
      have hΞjm : Ξc ^ jm ≤ (γ + CX + Ξ₀ + Ξc) ^ jm :=
        pow_le_pow_left₀ (by linarith) (by linarith) jm
      have hK1 : (K : ℝ) + 1 ≤ (imax : ℝ) + 1 := by cas
      have h4 : (2 : ℝ) ^ j * 2 ^ j * (2 ^ n * 2 ^ n) ≤ 4 ^ (imax + jm) := by
        have e4 : (4 : ℝ) ^ (imax + jm) = 2 ^ imax * 2 ^ imax * (2 ^ jm * 2 ^ jm) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_add]; ring
        rw [e4]
        have hj2 : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
        have hn2 : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
        exact mul_le_mul (mul_le_mul hj2 hj2 (by positivity) (by positivity))
            (mul_le_mul hn2 hn2 (by positivity) (by positivity))
          (by positivity) (by positivity)
      calc 2 ^ j * (N * l) * (2 * γ + CX + Ξ₀) * 2 ^ j * lam ^ j * Ssum
          ≤ 2 ^ j * (N * l) * (2 * (γ + CX + Ξ₀ + Ξc)) * 2 ^ j * lam ^ j *
            (Q * 2 ^ n * (2 ^ n * Layer.phaseConv G (μ * Θ) n t)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2γ (by positivity)) (by positivity)) (by positivity))
                houter ?_ (by positivity)
            rw [hSsum]
            exact Finset.sum_nonneg fun m hm ↦ by
              have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.sum_nonneg fun i' hi' ↦ by
                have hi'm : i' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
                exact mul_nonneg (Nat.cast_nonneg _)
                    (mul_nonneg (hA0 i' (hi'm.trans hmn)) (hW0 _ ((Nat.sub_le m i').trans hmn))))
                (pow_nonneg hΘ0 _))
        _ = (2 ^ j * 2 ^ j * (2 ^ n * 2 ^ n)) * (2 * (((K : ℝ) + 1) * C₁ * Cr)) *
              (Ξc ^ jm * ((γ + CX + Ξ₀ + Ξc) * (γ + CX + Ξ₀ + Ξc) ^ e₁)) *
              (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j) := by
            rw [hQ]; field_simp
        _ ≤ 4 ^ (imax + jm) * (2 * (((imax : ℝ) + 1) * C₁ * Cr)) *
              ((γ + CX + Ξ₀ + Ξc) ^ jm * ((γ + CX + Ξ₀ + Ξc) * (γ + CX + Ξ₀ + Ξc) ^ e₁)) *
              (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h4 (by
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hC₁) hCr0;
                    linarith) (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right hΞjm (by positivity)) (by positivity) (by positivity))
                    (by positivity)
        _ = 2 * 4 ^ (imax + jm) * ((imax : ℝ) + 1) * C₁ * Cr * (γ + CX + Ξ₀ + Ξc) ^ (e₁ + jm + 1) *
              (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ j) := by ring
    have hcS : |(-(N * l))| = N * l := by rw [abs_neg, abs_of_pos hNl]
    have hcC : |(N * l)| = N * l := abs_of_pos hNl
    constructor
    · refine (timeRows_vring_s_pot_6_aux_vecOn _ _ _ hU ht
        (fun s hs x ↦ hpS0 _ hRsupp s hs x) (fun s hs x ↦ hpS1 _ hRsupp s hs x)
        (hparR (-(N * l)) 1).1 (hparR (N * l) 0).1
        ((hparR (-(N * l)) 1).2.trans (ENNReal.ofReal_le_ofReal (habsc _ hcS)))
        ((hparR (N * l) 0).2.trans (ENNReal.ofReal_le_ofReal (habsc _ hcC)))).trans le_rfl
    · refine (timeRows_vring_s_pot_6_aux_vecOn _ _ _ hU ht
        (fun s hs x ↦ hpS0 _ hIsupp s hs x) (fun s hs x ↦ hpS1 _ hIsupp s hs x)
        (hparI (-(N * l)) 1).1 (hparI (N * l) 0).1
        ((hparI (-(N * l)) 1).2.trans (ENNReal.ofReal_le_ofReal (habsc _ hcS)))
        ((hparI (N * l) 0).2.trans (ENNReal.ofReal_le_ofReal (habsc _ hcC)))).trans le_rfl

/-- Time rows of the perpendicular velocity parts, with the extra factor `λ / (N l)`. -/
theorem timeRows_vring_s_pot_6_aux_perpPartsW (rg : RingGeom) (jm imax : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (k : Fin 2),
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x k) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x k) ∧
        ∀ t ∈ Icc a b, tsupport (fun x ↦ vPerpSRing rg (xc t) N l (X t) (g t) K x k) ⊆
          tsupport (g t) ∧
          tsupport (fun x ↦ vPerpCRing rg (xc t) N l (X t) (g t) K x k) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦
          vPerpCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) := by
  obtain ⟨C₁, hC₁, e₁, hak⟩ := timeRows_aRing_ring rg jm imax
  obtain ⟨Cr, hCr0, hrad⟩ := timeRows_radInv_ring rg jm imax
  refine ⟨2 ^ (imax + jm) * ((imax : ℝ) + 1) * C₁ * Cr, by positivity, e₁ + jm, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl g G lam hE hμl hr0
  have hXs := hXt.1
  have hΞ₀ := hXt.2.1
  have hμ := hXt.2.2.1
  have hΘ := hXt.2.2.2.1
  have hNl : 0 < N * l := by positivity
  have hE0 : ∀ s ∈ Icc a b, Layer.EnvHyp (g s) ℓ' (G 0 s) lam (N * l) imax := by
    intro s hs
    have h := hE.2 0 (Nat.zero_le _) s hs
    simpa only [iteratedDerivWithin_zero] using h
  have ht0 : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hph0 := hX a ht0
  have hγ := hph0.one_le_γ
  have hCX := hph0.CX_pos
  have hℓ := hph0.ℓ'_pos
  have hℓR : 2 * ℓ' ≤ rg.R₀ := by
    have h1 := hph0.ℓ'_le
    unfold ell0Ring at h1
    have : min 1 (min (rg.R₀ / 2) ((((2 : ℝ) ^ (-(1 / 2 : ℝ))) - 1 / 3) / CX)) ≤ rg.R₀ / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hballR : Metric.ball (0 : R2) (2 * ℓ') ⊆ Metric.ball (0 : R2) rg.R₀ :=
    Metric.ball_subset_ball hℓR
  have hB0 : 0 ≤ γ + CX + Ξ₀ + Ξc := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  have hμΘ : 0 ≤ μ * Θ := mul_nonneg (by linarith) hΘ0
  have hΘρ : Θ ≤ μ * Θ := le_mul_of_one_le_left hΘ0 hμ
  have hgsupp : ∀ s ∈ Icc a b, tsupport (g s) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun s hs ↦ (hE0 s hs).supp
  have hG0 : ∀ m ≤ jm, ∀ t ∈ Icc a b, 0 ≤ G m t := fun m hm t ht ↦ (hE.2 m hm t ht).G0_nonneg
  obtain ⟨qr, hqrs, hqr_eq, hqr_rows⟩ := hrad hab xc hxc hxcs Ξc Θ lam hΞc hΘ hr0 hxcr
  have hA := fun k ↦ timeRows_aRing_smooth_ring hab rg xc hxc hxcs X M γ CX ℓ' hX hXs N hN l hl
      g hE.1 hgsupp k
  have hakS0 := hak hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl g
      G lam hE hμl hr0
  set D : ℕ → ℝ → ℝ := fun m t ↦
      C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁ * Layer.phaseConv G (μ * Θ) m t with hDdef
  have hP0 : ∀ m ≤ jm, ∀ t ∈ Icc a b, 0 ≤ Layer.phaseConv G (μ * Θ) m t := by
    intro m hm t ht; unfold Layer.phaseConv
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hG0 i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm) t ht)
        (pow_nonneg hμΘ _)
  have hD0 : ∀ m ≤ jm, ∀ t ∈ Icc a b, 0 ≤ D m t := fun m hm t ht ↦ by
    rw [hDdef]; exact mul_nonneg (mul_nonneg hC₁ (pow_nonneg hB0 _)) (hP0 m hm t ht)
  have hakS : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j k : ℕ, j + 2 * k ≤ imax →
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
          (fun x ↦ iteratedDerivWithin n (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) ≤
        ENNReal.ofReal (D n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
          (fun x ↦ iteratedDerivWithin n (fun s ↦
            (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) ≤
        ENNReal.ofReal (D n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) := by
    intro n hn t ht j k hjk
    have h := hakS0 n hn t ht j k hjk
    have e : C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁ *
        (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) =
        D n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j := by rw [hDdef]; ring
    rw [e] at h
    exact h
  have hEt0 := hE.2 0 (Nat.zero_le _) a ht0
  have hlam1 : 1 ≤ lam := hEt0.one_le_lam
  have hlam0 : 0 ≤ lam := by linarith
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hEt0.lam_le
  have hAr := fun K ↦ timeRows_vring_s_asm_3_aux_Arows hab rg xc X N l g hA (jm := jm)
      (imax := imax) hD0 hNl hlam0 hq1 hakS K
  refine ⟨?_, ?_⟩
  · intro K k
    obtain ⟨hRs, hIs, hsuppRI, -⟩ := hAr K
    have hRsupp : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆ tsupport (g s) :=
      fun s hs ↦ (hsuppRI s hs).1
    have hIsupp : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆ tsupport (g s) :=
      fun s hs ↦ (hsuppRI s hs).2
    have hℓR' : ℓ' ≤ rg.R₀ := by linarith
    have hcomp : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
        ∀ s ∈ Icc a b, ∀ (x : R2) (i : Fin 2),
          (rg.radN (xc s) x)⁻¹ * pd i (F s) x = qr s x * iteratedPartialDeriv [i] (F s) x := by
      intro F hF s hs x i
      rw [timeRows_vring_s_pot_6_aux_pd]
      by_cases hx : x ∈ Metric.ball (0 : R2) rg.R₀
      · rw [hqr_eq s hs x hx]
      · have hx' : x ∉ tsupport (iteratedPartialDeriv [i] (F s)) := fun h ↦
          hx (Metric.ball_subset_ball hℓR'
            ((hF s hs).trans (hgsupp s hs) ((tsupport_iteratedPartialDeriv_subset [i] _) h)))
        rw [image_eq_zero_of_notMem_tsupport hx', mul_zero, mul_zero]
    have hS0 : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
        ∀ s ∈ Icc a b, ∀ x,
        ((rg.radN (xc s) x)⁻¹ • perpGrad (F s) x) 0 =
          (-1) * (qr s x * iteratedPartialDeriv [1] (F s) x) := by
      intro F hF s hs x
      rw [← hcomp F hF s hs x 1]
      simp [perpGrad, e, PiLp.smul_apply, PiLp.add_apply]
    have hS1 : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
        ∀ s ∈ Icc a b, ∀ x,
        ((rg.radN (xc s) x)⁻¹ • perpGrad (F s) x) 1 =
          1 * (qr s x * iteratedPartialDeriv [0] (F s) x) := by
      intro F hF s hs x
      rw [← hcomp F hF s hs x 0]
      simp [perpGrad, e, PiLp.smul_apply, PiLp.add_apply]
    have hprodS : ∀ (F : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) F → ∀ (c : ℝ) (i : Fin 2),
        Layer.EnvSmooth (Icc a b) (fun s x ↦ c * (qr s x * iteratedPartialDeriv [i] (F s) x)) := by
      intro F hF c i
      exact contDiffOn_const.mul (hqrs.mul (Kit.iterPartial_slice_contDiffOn F a b hF [i]).1)
    have hsuppP : ∀ (F : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (F s) ⊆ tsupport (g s)) →
        ∀ t ∈ Icc a b,
        ∀ (c : ℝ) (k' : Fin 2),
        tsupport (fun x ↦ (c • ((rg.radN (xc t) x)⁻¹ • perpGrad (F t) x)) k') ⊆ tsupport (g t) := by
      intro F hF t ht c k'
      refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans (hF t ht)
      by_contra hx'
      apply hx
      have h0 : ∀ i : Fin 2, pd i (F t) x = 0 := fun i ↦ by
        rw [timeRows_vring_s_pot_6_aux_pd]
        exact image_eq_zero_of_notMem_tsupport fun h ↦
            hx' ((tsupport_iteratedPartialDeriv_subset [i] _) h)
      fin_cases k' <;> simp [perpGrad, h0 0, h0 1, e]
    have eS : ∀ s x, vPerpSRing rg (xc s) N l (X s) (g s) K x =
        (1 : ℝ) • ((rg.radN (xc s) x)⁻¹ • perpGrad (fun y ↦
          (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K y).im) x) := by
      intro s x; rw [one_smul]; rfl
    have eC : ∀ s x, vPerpCRing rg (xc s) N l (X s) (g s) K x =
        (-1 : ℝ) • ((rg.radN (xc s) x)⁻¹ • perpGrad (fun y ↦
          (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K y).re) x) := by
      intro s x; rw [neg_one_smul]; rfl
    refine ⟨?_, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · fin_cases k
      · refine (hprodS _ hIs (-1) 1).congr fun z hz ↦ ?_
        change vPerpSRing rg (xc z.1) N l (X z.1) (g z.1) K z.2 0 = _
        rw [eS, one_smul]; exact hS0 _ hIsupp z.1 (Set.mem_prod.1 hz).1 z.2
      · refine (hprodS _ hIs 1 0).congr fun z hz ↦ ?_
        change vPerpSRing rg (xc z.1) N l (X z.1) (g z.1) K z.2 1 = _
        rw [eS, one_smul]; exact hS1 _ hIsupp z.1 (Set.mem_prod.1 hz).1 z.2
    · fin_cases k
      · refine (hprodS _ hRs ((-1) * (-1)) 1).congr fun z hz ↦ ?_
        change vPerpCRing rg (xc z.1) N l (X z.1) (g z.1) K z.2 0 = _
        rw [eC, PiLp.smul_apply, smul_eq_mul, hS0 _ hRsupp z.1 (Set.mem_prod.1 hz).1 z.2]; ring
      · refine (hprodS _ hRs ((-1) * 1) 0).congr fun z hz ↦ ?_
        change vPerpCRing rg (xc z.1) N l (X z.1) (g z.1) K z.2 1 = _
        rw [eC, PiLp.smul_apply, smul_eq_mul, hS1 _ hRsupp z.1 (Set.mem_prod.1 hz).1 z.2]; ring
    · have := hsuppP _ hIsupp t ht 1 k
      refine (le_of_eq ?_).trans this
      congr 1; funext x; rw [eS]
    · have := hsuppP _ hRsupp t ht (-1) k
      refine (le_of_eq ?_).trans this
      congr 1; funext x; rw [eC]
  · intro n hn t ht j K hjK
    obtain ⟨hRs, hIs, hsuppRI, hpt⟩ := hAr K
    have hRsupp' : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) ⊆
        Metric.ball (0 : R2) ℓ' :=
      fun s hs ↦ ((hsuppRI s hs).1).trans (hgsupp s hs)
    have hIsupp' : ∀ s ∈ Icc a b,
        tsupport (fun x ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) ⊆
        Metric.ball (0 : R2) ℓ' :=
      fun s hs ↦ ((hsuppRI s hs).2).trans (hgsupp s hs)
    set A : ℕ → ℝ := fun m ↦ (K + 1) * (D m t / (N * l) ^ 2) with hAdef
    have hA0 : ∀ m ≤ n, 0 ≤ A m := fun m hm ↦ by
      rw [hAdef]; exact mul_nonneg (by positivity)
          (div_nonneg (hD0 m (hm.trans hn) t ht) (by positivity))
    have hRb : ∀ m ≤ n, ∀ w : List (Fin 2), w.length ≤ j + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin m
          (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) (Icc a b) t) y| ≤
            A m * lam ^ w.length :=
      fun m hm w hw y hy ↦ (hpt m (hm.trans hn) t ht w.length (by omega) w le_rfl y hy).1.trans
            (le_of_eq (by rw [hAdef]; ring))
    have hIb : ∀ m ≤ n, ∀ w : List (Fin 2), w.length ≤ j + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin m
          (fun s ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) (Icc a b) t) y| ≤
            A m * lam ^ w.length :=
      fun m hm w hw y hy ↦ (hpt m (hm.trans hn) t ht w.length (by omega) w le_rfl y hy).2.trans
            (le_of_eq (by rw [hAdef]; ring))
    set W : ℕ → ℝ := fun m ↦ Cr * Ξc ^ m * Θ ^ m with hWdef
    have hW0 : ∀ m ≤ n, 0 ≤ W m := fun m _ ↦ by rw [hWdef]; positivity
    have hqb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ qr s x) (Icc a b) t) y| ≤
            W m * lam ^ v.length :=
      fun m hm v hv y hy ↦ (hqr_rows m (hm.trans hn) t ht v (by omega) y (hballR hy)).trans
            (le_of_eq (by rw [hWdef]))
    obtain ⟨hPS, hPC⟩ := timeRows_vring_s_pot_6_aux_perpParts hab rg xc X N l g K hℓ (by linarith)
        hRs hIs hRsupp' hIsupp'
      qr hqrs hqr_eq n j ht hlam1 A W hA0 hW0 hRb hIb hqb
    have hsum : 2 ^ j * (∑ i' ∈ Finset.range (n + 1),
        (n.choose i' : ℝ) * (A i' * lam * W (n - i'))) * lam ^ j ≤
        2 ^ (imax + jm) * ((imax : ℝ) + 1) * C₁ * Cr * (γ + CX + Ξ₀ + Ξc) ^ (e₁ + jm) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j) := by
      set a₀ : ℝ := ((K : ℝ) + 1) * (C₁ * (γ + CX + Ξ₀ + Ξc) ^ e₁) / (N * l) ^ 2 with ha₀
      have ha₀0 : 0 ≤ a₀ := by rw [ha₀]; positivity
      have hAeq : ∀ m, A m = a₀ * Layer.phaseConv G (μ * Θ) m t := fun m ↦ by ring
      have hS := timeRows_vring_s_pot_6_aux_perpSum G (μ * Θ) Θ t n hΘ0 hΘρ (fun i hi ↦
          hG0 i (hi.trans hn) t ht)
        ha₀0 hCr0 hΞc hlam0
      have hS' : ∑ i' ∈ Finset.range (n + 1), (n.choose i' : ℝ) * (A i' * lam * W (n - i')) ≤
          2 ^ n * a₀ * Cr * Ξc ^ n * lam * Layer.phaseConv G (μ * Θ) n t := by
        refine (le_of_eq (Finset.sum_congr rfl fun i' _ ↦ ?_)).trans hS
        rw [hAeq, hWdef]
      have hPn := hP0 n hn t ht
      have hΞn : Ξc ^ n ≤ (γ + CX + Ξ₀ + Ξc) ^ jm :=
        (pow_le_pow_right₀ hΞc hn).trans (pow_le_pow_left₀ (by linarith) (by linarith) jm)
      have hK1 : (K : ℝ) + 1 ≤ (imax : ℝ) + 1 := by cas
      have h2 : (2 : ℝ) ^ j * 2 ^ n ≤ 2 ^ (imax + jm) := by
        rw [pow_add]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_right₀ (by norm_num) hn)
          (by positivity) (by positivity)
      calc 2 ^ j * (∑ i' ∈ Finset.range (n + 1),
            (n.choose i' : ℝ) * (A i' * lam * W (n - i'))) * lam ^ j
          ≤ 2 ^ j * (2 ^ n * a₀ * Cr * Ξc ^ n * lam * Layer.phaseConv G (μ * Θ) n t) * lam ^ j := by
            gcongr
        _ = (2 ^ j * 2 ^ n) * (((K : ℝ) + 1) * C₁ * Cr) * (Ξc ^ n * (γ + CX + Ξ₀ + Ξc) ^ e₁) *
              (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j) := by ring
        _ ≤ 2 ^ (imax + jm) * (((imax : ℝ) + 1) * C₁ * Cr) *
            ((γ + CX + Ξ₀ + Ξc) ^ jm * (γ + CX + Ξ₀ + Ξc) ^ e₁) *
              (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j) := by
            gcongr
        _ = 2 ^ (imax + jm) * ((imax : ℝ) + 1) * C₁ * Cr * (γ + CX + Ξ₀ + Ξc) ^ (e₁ + jm) *
              (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j) := by ring
    exact ⟨hPS.trans (ENNReal.ofReal_le_ofReal hsum), hPC.trans (ENNReal.ofReal_le_ofReal hsum)⟩

end Layer
end Ring
end EulerBlowup
