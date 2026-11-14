/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import EulerBlowup.Layer.TimeRates.Amplitudes.InverseRadius
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows.DuhamelRows

/-!
# Time rows of the packet amplitudes

Time rows of the amplitudes `aRing` of the packet velocity of Lemma 4.2 (`timeRows_aRing_ring`):
the `n`-th time derivative of the real and imaginary parts of `a_k` is bounded in `C^j` on the ball
of radius `2 ℓ'`. The proof starts from the time rows of `∂_j X`, of `ΔX` and of a stand-in for
`1 / |∇X|²`, bounds the leading amplitude `a₀`, and inducts on `k` with an extra factor `λ / (N l)`
per step (`timeRows_aRing_ring_aux_step`, `timeRows_aRing_ring_aux_ind`). The remainder envelope
`N² |∇φ|² a_{K+1}` gets the same kind of bound (`timeRows_rK_envelope_ring_s_asm_5_aux_main`). The
inverse radius and the smoothness of the amplitudes are in
`EulerBlowup.Layer.TimeRates.Amplitudes.InverseRadius`.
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

/-- Time rows of `∂_j X`: the `n`-th time derivative has spatial derivatives at most
`(2 γ + CX + Ξ₀) μ ^ |w| (μ Θ) ^ n`. -/
private theorem timeRows_aRing_ring_aux_rows_pdX (rg : RingGeom) {a b : ℝ} (hab : a < b)
    (X : ℝ → R2 → ℝ)
    (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ')
    (hXr : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) (j : Fin 2) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ pd j (X s) x) (Icc a b) t) y| ≤
        (2 * γ + CX + Ξ₀) * μ ^ w.length * (μ * Θ) ^ n :=
  Layer.PhaseRows0.rows_pdX hab X γ CX ℓ' Ξ₀ μ Θ jm
          (phaseRows0_of_phaseRegimeRing rg hab.le hX) hXr j

/-- Time rows of `ΔX` with the bound `2 (2 γ + CX + Ξ₀) μ μ ^ |w| (μ Θ) ^ n`. -/
private theorem timeRows_aRing_ring_aux_rows_lapX (rg : RingGeom) {a b : ℝ} (hab : a < b)
    (X : ℝ → R2 → ℝ)
    (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ')
    (hXr : Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ Layer.lap (X s) x) (Icc a b) t) y| ≤
        2 * (2 * γ + CX + Ξ₀) * μ * μ ^ w.length * (μ * Θ) ^ n :=
  Layer.PhaseRows0.rows_lapX hab X γ CX ℓ' Ξ₀ μ Θ jm
          (phaseRows0_of_phaseRegimeRing rg hab.le hX) hXr

/-- A jointly smooth stand-in `q` for `1 / |∇X|²` on the ball of radius `3 ℓ' / 2`, with `|q| ≤ 9`
there. -/
theorem timeRows_aRing_ring_aux_qfam (rg : RingGeom) {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') (hXs : Layer.EnvSmooth (Icc a b) X) :
    ∃ q : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) q ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y = (Layer.gradSq (X t) y)⁻¹) ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y * Layer.gradSq (X t) y = 1) ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q t y| ≤ 9) :=
  Layer.PhaseRows0.qfam X γ CX ℓ' (phaseRows0_of_phaseRegimeRing rg hab.le hX) hXs

/-- Time rows of that stand-in: the `n`-th time derivative has spatial derivatives at most
`Q (...) ^ e μ ^ |w| (μ Θ) ^ n`. -/
private theorem timeRows_aRing_ring_aux_qrows (rg : RingGeom) (jm m : ℕ) : ∃ Q : ℝ, 0 ≤ Q ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∃ q : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) q ∧
        (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y = (Layer.gradSq (X t) y)⁻¹) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ q s x) (Icc a b) t) y| ≤
            Q * (9 * 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2) ^ e * μ ^ w.length *
              (μ * Θ) ^ n := by
  obtain ⟨Q, hQ, e, h⟩ := Layer.PhaseRows0.qrows jm m
  exact ⟨Q, hQ, e, fun hab X M γ CX ℓ' Ξ₀ μ Θ hX ↦
      h hab X γ CX ℓ' Ξ₀ μ Θ (phaseRows0_of_phaseRegimeRing rg hab.le hX)⟩

/-- Time rows of the leading amplitude `a₀`: the `n`-th time derivative of its real and imaginary
parts has spatial derivatives at most
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv G (μ Θ) n / (N l)² λ ^ |w|`. -/
private theorem timeRows_aRing_ring_aux_k0 (rg : RingGeom) (jm imax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) 0 x).re) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) 0 x).im) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) *
              lam ^ w.length := by
  obtain ⟨Qr, hQr0, er, hrec⟩ := timeRows_aRing_ring_aux_qrows rg jm imax
  have hr0 := rg.r₀_pos
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * Qr *
      (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er :=
    ⟨_, rfl⟩
  obtain ⟨Wr, hWr⟩ : ∃ Wr : ℝ, Wr = (2 * rg.r₀ + 1) * max 1 rg.r₀ := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hWr0 : 0 ≤ Wr := by rw [hWr]; positivity
  refine ⟨2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * A0 * Wr, by positivity, 2 * er + 1, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg hμlam hrlam
      n hn t ht w hw y _
  obtain ⟨q, hqs, hqV, hqrows⟩ := hrec hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr
  obtain ⟨hgs, hlam1, _, _, hG0, _, hGrows⟩ := Layer.timeRows_parA_aux_grows hab hg
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hℓR : 2 * ℓ' ≤ rg.R₀ := by
    have h1 := (hX a ha).ℓ'_le
    have h2 : ell0Ring rg γ CX ≤ rg.R₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hgsl := fun s hs ↦ (Layer.timeRows_parA_aux_gslice hg s hs)
  obtain ⟨hrsm, _, hrow0, hrow1, h01, h02⟩ :=
    timeRows_radInv_ring_aux_radrows hab rg xc hxc hxcs Ξc Θ jm hrate
  set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hVo : IsOpen V := Metric.isOpen_ball
  have hVR : V ⊆ Metric.ball (0 : R2) rg.R₀ := Metric.ball_subset_ball (by linarith)
  have hpos : ∀ s ∈ Icc a b, ∀ z ∈ V, 0 < Layer.gradSq (X s) z := by
    intro s hs z hz
    have := (timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX s hs).2.2 z
        (Metric.ball_subset_ball (by linarith) hz)
    linarith
  have hGn : ∀ i ≤ n, 0 ≤ G i t := fun i hi ↦ hG0 i (hi.trans hn) t ht
  have hPC0 : 0 ≤ Layer.phaseConv G (μ * Θ) n t :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hGn i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (pow_nonneg hR0 _)
  have hb0 : 0 ≤ γ + CX + Ξ₀ := by linarith
  have hS0 : 0 ≤ γ + CX + Ξ₀ + Ξc := by linarith
  have hRHS : 0 ≤ 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * A0 * Wr *
      (γ + CX + Ξ₀ + Ξc) ^ (2 * er + 1) *
      (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA00) hWr0) (pow_nonneg hS0 _))
      (by positivity)) (pow_nonneg hlam0 _)
  have hgsl2 : ∀ s ∈ Icc a b, ∀ z, Layer.gradSq (Layer.phiL l (X s)) z =
      (l : ℝ) ^ 2 * Layer.gradSq (X s) z := by
    intro s hs z
    have hXd : DifferentiableAt ℝ (X s) z :=
      ((timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX s hs).1.differentiable
        (by simp)).differentiableAt
    unfold Layer.gradSq pd Layer.phiL
    rw [fderiv_const_mul hXd (l : ℝ)]
    simp only [smul_apply, smul_eq_mul]; ring
  have hv0 :
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) 0 x).im) (Icc a b) t) =
      fun _ ↦ (0 : ℝ) := by
    funext x
    have : (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) 0 x).im) = fun _ ↦ (0 : ℝ) := by
      funext s
      change ((((rg.radN (xc s) x * g s x : ℝ)) : ℂ) /
          ((N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x : ℝ) : ℂ)).im = 0
      rw [← Complex.ofReal_div, Complex.ofReal_im]
    rw [this]; simp
  refine ⟨?_, by rw [hv0, Analysis.iterPartial_zero, abs_zero]; exact hRHS⟩
  have hvan : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) 0 x).re = 0 := by
    intro s hs x hx
    obtain ⟨-, -, hre, -⟩ := contDiff_aRing_re_im rg (xc s) (hxc s hs) (X s) M γ CX ℓ'
        (hX s hs) N hN l hl
      (g s) (hgsl s hs).1 (hgsl s hs).2 0
    exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) 0 x).re)
      fun h ↦ hx ((hgsl s hs).2 (hre h))
  by_cases hyV : y ∈ V
  swap
  · rw [Layer.timeRows_parA_aux_offV _ ℓ' hℓ hvan n t ht w y hyV, abs_zero]
    exact hRHS
  have hid : ∀ s ∈ Icc a b, ∀ z ∈ V, (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) 0 z).re =
      (1 / (N * l) ^ 2) * ((g s z * q s z) * rg.radN (xc s) z) := by
    intro s hs z hz
    have hne : Layer.gradSq (X s) z ≠ 0 := (hpos s hs z hz).ne'
    change ((((rg.radN (xc s) z * g s z : ℝ)) : ℂ) /
        ((N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) z : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_div, Complex.ofReal_re, hgsl2 s hs z, hqV s hs z hz]
    field_simp
  rw [Layer.timeRows_parA_aux_onV hVo _ _ hid n t ht w y hyV]
  have hgq : Layer.EnvSmooth (Icc a b) (fun s x ↦ g s x * q s x) := hgs.mul hqs
  have hcm : ∀ x, iteratedDerivWithin n (fun s ↦
      (1 / (N * l) ^ 2) * ((g s x * q s x) * rg.radN (xc s) x)) (Icc a b) t =
      (1 / (N * l) ^ 2) * iteratedDerivWithin n (fun s ↦ (g s x * q s x) * rg.radN (xc s) x)
        (Icc a b) t := by
    norm_num
  rw [show (fun x ↦ iteratedDerivWithin n (fun s ↦
      (1 / (N * l) ^ 2) * ((g s x * q s x) * rg.radN (xc s) x)) (Icc a b) t) =
      fun x ↦ (1 / (N * l) ^ 2) * iteratedDerivWithin n (fun s ↦
        (g s x * q s x) * rg.radN (xc s) x) (Icc a b) t
      from funext hcm,
    Analysis.iterPartial_const_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hLgq : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ imax → ∀ z ∈ V,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦ g s x * q s x) (Icc a b) t) z| ≤
        (2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * (Qr * B ^ er) * Layer.phaseConv G (μ * Θ) n' t) *
          lam ^ v.length := by
    intro n' hn' v hv z hz
    have hGn' : ∀ i ≤ n', 0 ≤ G i t := fun i hi ↦ hGn i (hi.trans hn')
    have hL := Layer.timeRows_quad_pres_aux_leib2 hab hVo g q hgs hqs n' v.length (fun i ↦ G i t)
      (fun i ↦ Qr * B ^ er * (μ * Θ) ^ i) lam t ht
      (fun n'' hn'' u hu z' _ ↦ hGrows n'' ((hn''.trans hn').trans hn) t ht u (hu.trans hv) z')
      (fun n'' hn'' u hu z' hz' ↦ by
        have h := hqrows n'' ((hn''.trans hn').trans hn) t ht u (hu.trans hv) z' hz'
        rw [← hB] at h
        refine h.trans ?_
        have : μ ^ u.length ≤ lam ^ u.length := pow_le_pow_left₀ (by linarith) hμlam _
        calc Qr * B ^ er * μ ^ u.length * (μ * Θ) ^ n'' ≤ Qr * B ^ er * lam ^ u.length * (μ * Θ) ^
              n'' := by gcongr
          _ = Qr * B ^ er * (μ * Θ) ^ n'' * lam ^ u.length := by ring)
      v le_rfl z hz
    have hQB : 0 ≤ Qr * B ^ er := mul_nonneg hQr0 (pow_nonneg hB0 _)
    have hconv := Layer.timeRows_parA_aux_convGeo n' (fun i ↦ G i t) (fun i ↦
        Qr * B ^ er * (μ * Θ) ^ i) G 1 (Qr * B ^ er)
      (μ * Θ) t hGn' zero_le_one hQB hR0
      (fun i hi ↦ by
        show G i t ≤ 1 * Layer.phaseConv G (μ * Θ) i t
        rw [one_mul]; unfold Layer.phaseConv
        have := Finset.single_le_sum (f := fun j ↦ G j t * (μ * Θ) ^ (i - j))
          (fun j hj ↦
            mul_nonneg (hGn' j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi))
            (pow_nonneg hR0 _))
          (Finset.mem_range.mpr (Nat.lt_succ_self i))
        simpa using this)
      (fun i _ ↦ le_rfl) hGn' (fun i _ ↦ mul_nonneg hQB (pow_nonneg hR0 _))
    have hPCn' : 0 ≤ Layer.phaseConv G (μ * Θ) n' t :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hGn' i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (pow_nonneg hR0 _)
    have h1 : (2 : ℝ) ^ v.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hv
    have h2 : ((n' : ℝ) + 1) * 2 ^ n' ≤ ((jm : ℝ) + 1) * 2 ^ jm :=
      mul_le_mul (by exact_mod_cast Nat.succ_le_succ (hn'.trans hn))
        (pow_le_pow_right₀ (by norm_num) (hn'.trans hn))
        (by positivity) (by positivity)
    refine hL.trans ?_
    calc 2 ^ v.length * (∑ i ∈ Finset.range (n' + 1),
          (n'.choose i : ℝ) * G i t * (Qr * B ^ er * (μ * Θ) ^ (n' - i))) *
          lam ^ v.length
        ≤ 2 ^ imax * (((n' : ℝ) + 1) * 2 ^ n' * 1 * (Qr * B ^ er) *
          Layer.phaseConv G (μ * Θ) n' t) *
          lam ^ v.length := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h1 hconv ?_ (by positivity))
              (pow_nonneg hlam0 _)
          exact Finset.sum_nonneg fun i hi ↦
              mul_nonneg (mul_nonneg (by positivity)
                (hGn' i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
            (mul_nonneg hQB (pow_nonneg hR0 _))
      _ ≤ (2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * (Qr * B ^ er) * Layer.phaseConv G (μ * Θ) n' t) *
          lam ^ v.length := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam0 _)
          have h0 : 0 ≤ 2 ^ imax * (Qr * B ^ er) * Layer.phaseConv G (μ * Θ) n' t :=
            mul_nonneg (mul_nonneg (by positivity) hQB) hPCn'
          calc 2 ^ imax * (((n' : ℝ) + 1) * 2 ^ n' * 1 * (Qr * B ^ er) *
              Layer.phaseConv G (μ * Θ) n' t)
              = (2 ^ imax * (Qr * B ^ er) * Layer.phaseConv G (μ * Θ) n' t) *
                (((n' : ℝ) + 1) * 2 ^ n') := by ring
            _ ≤ (2 ^ imax * (Qr * B ^ er) * Layer.phaseConv G (μ * Θ) n' t) *
                (((jm : ℝ) + 1) * 2 ^ jm) :=
              mul_le_mul_of_nonneg_left h2 h0
            _ = _ := by ring
  have hLr : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ imax → ∀ z ∈ V,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦ rg.radN (xc s) x) (Icc a b) t) z| ≤
        (Wr * Ξc * Θ ^ n') * lam ^ v.length := by
    intro n' hn' v _ z hz
    have hzR := hVR hz
    have hΘn : 1 ≤ Θ ^ n' := one_le_pow₀ hΘ
    have hmax1 : 1 ≤ max 1 rg.r₀ := le_max_left _ _
    have hrl : 1 ≤ max 1 rg.r₀ * lam := by
      have h1 : 1 ≤ rg.r₀ * lam := by
        have := mul_le_mul_of_nonneg_left hrlam hr0.le
        rwa [mul_inv_cancel₀ hr0.ne'] at this
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam0)
    rcases Nat.eq_zero_or_pos n' with hn0 | hnpos
    · subst hn0
      have hb := hrow0 t ht v z hzR
      rcases v with _ | ⟨i, v'⟩
      · simp only [List.length_nil, pow_zero, mul_one]
        refine hb.trans ?_
        have hm1Ξ : 1 ≤ max 1 rg.r₀ * Ξc := one_le_mul_of_one_le_of_one_le hmax1 hΞc
        calc 2 * rg.r₀ + 1 = (2 * rg.r₀ + 1) * 1 := by ring
          _ ≤ (2 * rg.r₀ + 1) * (max 1 rg.r₀ * Ξc) := mul_le_mul_of_nonneg_left hm1Ξ (by linarith)
          _ = _ := by rw [hWr]; ring
      · rcases v' with _ | ⟨i', v''⟩
        · refine (h01 t ht i z).trans ?_
          simp only [List.length_singleton, pow_one, pow_zero, mul_one]
          rw [hWr]
          have h3 : 1 ≤ (2 * rg.r₀ + 1) * Ξc := one_le_mul_of_one_le_of_one_le (by linarith) hΞc
          calc (1 : ℝ) ≤ (2 * rg.r₀ + 1) * Ξc *
                (max 1 rg.r₀ * lam) := one_le_mul_of_one_le_of_one_le h3 hrl
            _ = (2 * rg.r₀ + 1) * max 1 rg.r₀ * Ξc * lam := by ring
        · rw [h02 t ht (i :: i' :: v'') (by simp) z, abs_zero]
          positivity
    · have hb := hrow1 n' hnpos (hn'.trans hn) t ht v z
      rcases v with _ | ⟨i, v'⟩
      · simp only [List.length_nil, pow_zero, mul_one]
        refine hb.trans ?_
        have hWr1 : 1 ≤ Wr := by rw [hWr]; exact one_le_mul_of_one_le_of_one_le (by linarith) hmax1
        have : Ξc * Θ ^ n' ≤ Wr * (Ξc * Θ ^ n') := le_mul_of_one_le_left (by positivity) hWr1
        linarith [this]
      · have e1 : (fun x ↦ iteratedDerivWithin n' (fun s ↦ rg.radN (xc s) x) (Icc a b) t) =
            fun _ ↦ (iteratedDerivWithin n' xc (Icc a b) t) 1 := by
          funext x
          have hrad : ∀ (u : R2) (x : R2), rg.radN u x = rg.r₀ + u 1 + x 1 := by
            intro u x; simp [RingGeom.radN, RingGeom.rad, Ring3D.rr]; ring
          have e2 : (fun s ↦ rg.radN (xc s) x) = fun s ↦ (rg.r₀ + x 1) + (xc s) 1 :=
            funext fun s ↦ by rw [hrad]; ring
          rw [e2, iteratedDerivWithin_const_add hnpos,
              BoussinesqBlowup.Layer.duhamelNodeVec_rows_aux_coord hab xc hxcs 1 n' ht]
        rw [e1, Analysis.iterPartial_const _ (i :: v') (List.cons_ne_nil _ _)]
        simp only [abs_zero]
        positivity
  obtain ⟨Agq, hAgq⟩ : ∃ Agq : ℝ, Agq = 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * (Qr * B ^ er) :=
    ⟨_, rfl⟩
  have hAgq0 : 0 ≤ Agq := by rw [hAgq]; positivity
  have hL2 := Layer.timeRows_quad_pres_aux_leib2 hab hVo (fun s x ↦ g s x * q s x)
      (fun s x ↦ rg.radN (xc s) x) hgq hrsm n w.length
    (fun i ↦ Agq * Layer.phaseConv G (μ * Θ) i t) (fun i ↦ Wr * Ξc * Θ ^ i) lam
    t ht
    (fun n' hn' v hv z hz ↦ by rw [hAgq]; exact hLgq n' hn' v (hv.trans hw) z hz)
    (fun n' hn' v hv z hz ↦ hLr n' hn' v (hv.trans hw) z hz) w le_rfl y hyV
  have hconv2 := Layer.timeRows_parA_aux_convGeo n (fun i ↦ Agq * Layer.phaseConv G (μ * Θ) i t)
      (fun i ↦ Wr * Ξc * Θ ^ i) G
    Agq (Wr * Ξc) (μ * Θ) t hGn hAgq0 (mul_nonneg hWr0 (by positivity)) hR0 (fun i _ ↦ le_rfl)
    (fun i _ ↦ by
      have : Θ ^ i ≤ (μ * Θ) ^ i := pow_le_pow_left₀ (by linarith) (by nlinarith) i
      exact mul_le_mul_of_nonneg_left this (mul_nonneg hWr0 (by positivity)))
    (fun i hi ↦ mul_nonneg hAgq0 (Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hGn j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi))
          (pow_nonneg hR0 _)))
    (fun i _ ↦ mul_nonneg (mul_nonneg hWr0 (by positivity)) (by positivity))
  have h1 : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hw
  have h2 : ((n : ℝ) + 1) * 2 ^ n ≤ ((jm : ℝ) + 1) * 2 ^ jm :=
    mul_le_mul (by exact_mod_cast Nat.succ_le_succ hn) (pow_le_pow_right₀ (by norm_num) hn)
      (by positivity) (by positivity)
  have h3 : B ^ er ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀) ^ (2 * er) := by
    have hB' : B ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2 := by
      have hsq : (2 * γ + CX + Ξ₀) ^ 2 ≤ (2 * (γ + CX + Ξ₀)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hγ, hCX, hΞ]) (by linarith only [hCX, hΞ]) 2
      calc B = 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 := hB
        _ ≤ 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * (γ + CX + Ξ₀)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2 := by ring
    calc B ^ er ≤ ((36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2) ^ er :=
          pow_le_pow_left₀ hB0 hB' er
      _ = _ := by rw [mul_pow, ← pow_mul]
  have h4 : Agq ≤ A0 * (γ + CX + Ξ₀) ^ (2 * er) := by
    rw [hAgq, hA0]
    have : 0 ≤ 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * Qr := by positivity
    calc 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * (Qr * B ^ er) =
          (2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * Qr) * B ^ er := by ring
      _ ≤ (2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * Qr) *
          ((36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀) ^ (2 * er)) :=
          mul_le_mul_of_nonneg_left h3 this
      _ = _ := by ring
  have h5 : (γ + CX + Ξ₀) ^ (2 * er) * Ξc ≤ (γ + CX + Ξ₀ + Ξc) ^ (2 * er + 1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hb0 (by linarith) _) (by linarith) (by linarith)
        (by positivity)
  calc 1 / (N * l) ^ 2 *
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ g s x * q s x * rg.radN (xc s) x) (Icc a b) t) y|
      ≤ 1 / (N * l) ^ 2 * (2 ^ w.length *
            (((n : ℝ) + 1) * 2 ^ n * Agq * (Wr * Ξc) * Layer.phaseConv G (μ * Θ) n t) *
          lam ^ w.length) := by
        refine mul_le_mul_of_nonneg_left (hL2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconv2 (by positivity))
            (pow_nonneg hlam0 _)
    _ ≤ 1 / (N * l) ^ 2 * (2 ^ imax *
        (((jm : ℝ) + 1) * 2 ^ jm * (A0 * (γ + CX + Ξ₀) ^ (2 * er)) * (Wr * Ξc) *
          Layer.phaseConv G (μ * Θ) n t) * lam ^ w.length) := by
        have hin : ((n : ℝ) + 1) * 2 ^ n * Agq * (Wr * Ξc) * Layer.phaseConv G (μ * Θ) n t ≤
            ((jm : ℝ) + 1) * 2 ^ jm * (A0 * (γ + CX + Ξ₀) ^ (2 * er)) * (Wr * Ξc) *
              Layer.phaseConv G (μ * Θ) n t := by
          have h6 : ((n : ℝ) + 1) * 2 ^ n * Agq ≤
              ((jm : ℝ) + 1) * 2 ^ jm * (A0 * (γ + CX + Ξ₀) ^ (2 * er)) :=
            mul_le_mul h2 h4 hAgq0 (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (by positivity)) hPC0
        have hin0 : 0 ≤ ((n : ℝ) + 1) * 2 ^ n * Agq * (Wr * Ξc) * Layer.phaseConv G (μ * Θ) n t :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hAgq0)
            (mul_nonneg hWr0 (by positivity))) hPC0
        have hin2 := mul_le_mul h1 hin hin0 (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hin2 (pow_nonneg hlam0 _))
            (by positivity)
    _ = 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * A0 * Wr * ((γ + CX + Ξ₀) ^ (2 * er) * Ξc) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length := by
        ring
    _ ≤ 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * A0 * Wr * (γ + CX + Ξ₀ + Ξc) ^ (2 * er + 1) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length := by
        have hq0 : 0 ≤ Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0 *
            lam ^ w.length :=
          mul_nonneg (by rw [pow_zero, mul_one]; exact div_nonneg hPC0 (by positivity))
            (pow_nonneg hlam0 _)
        have hc0 : 0 ≤ 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * A0 * Wr :=
          mul_nonneg (mul_nonneg (by positivity) hA00) hWr0
        have := mul_le_mul_of_nonneg_left h5 hc0
        have := mul_le_mul_of_nonneg_right this hq0
        linarith [this]

/-- Spatial derivatives of time derivatives are additive. -/
theorem timeRows_aRing_ring_aux_add2 {a b : ℝ} (hab : a < b) (u v : ℝ → R2 → ℝ)
    (hu : Layer.EnvSmooth (Icc a b) u) (hv : Layer.EnvSmooth (Icc a b) v) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (w : List (Fin 2)) (y : R2) :
    iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x + v s x) (Icc a b) t) y =
      iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t) y +
        iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) (Icc a b) t) y := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsum : (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x + v s x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ v s x) (Icc a b) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hU
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hu x) t ht).of_le (by exact_mod_cast le_top))
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hv x) t ht).of_le (by exact_mod_cast le_top))
  have cu : ContDiff ℝ (w.length : ℕ) (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t) :=
    (Layer.timeRows_mul_fun_aux_xsmooth hab _ hu n t ht).of_le (by exact_mod_cast le_top)
  have cv : ContDiff ℝ (w.length : ℕ) (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) (Icc a b) t) :=
    (Layer.timeRows_mul_fun_aux_xsmooth hab _ hv n t ht).of_le (by exact_mod_cast le_top)
  rw [hsum, Analysis.iterPartial_add cu cv w le_rfl]

/-- Time rows of the curvature correction `r⁻¹ (c₃ ∂_r p + c₄ N ∂_r φ q)` of the ring operator. -/
private theorem timeRows_aRing_ring_aux_corr {a b : ℝ} (hab : a < b) {S : Set R2}
    (hS : IsOpen S) (n kk : ℕ)
    (N lr lam μ R A Bφ Rr c₃ c₄ : ℝ) (p q φ1 ri : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (hp : Layer.EnvSmooth (Icc a b) p) (hq : Layer.EnvSmooth (Icc a b) q)
    (hφ1 : Layer.EnvSmooth (Icc a b) φ1)
    (hri : Layer.EnvSmooth (Icc a b) ri)
    (hN : 1 ≤ N) (hlr : 1 ≤ lr) (hlam : 1 ≤ lam) (hμ : 1 ≤ μ) (hμlam : μ ≤ lam) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hBφ : 1 ≤ Bφ) (hRr : 0 ≤ Rr) (hGn : ∀ i ≤ n, 0 ≤ G i t) (hc₃ : |c₃| ≤ 1)
    (hc₄ : |c₄| ≤ 1)
    (hpb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk + 1 → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ p s x) (Icc a b) t) z| ≤
        A * Layer.phaseConv G R i t * lam ^ v.length)
    (hqb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ q s x) (Icc a b) t) z| ≤
        A * Layer.phaseConv G R i t * lam ^ v.length)
    (hφ1b : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ φ1 s x) (Icc a b) t) z| ≤
          lr * Bφ * μ ^ v.length * R ^ i)
    (hrib : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ ri s x) (Icc a b) t) z| ≤
          Rr * R ^ i * lam ^ v.length) :
    ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦
          ri s x * (c₃ * pd 1 (p s) x + c₄ * N * (φ1 s x * q s x))) (Icc a b) t) z| ≤
        A * (N * lr) * lam *
          ((2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) * (1 + 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n))) * Bφ * Rr) *
          Layer.phaseConv G R n t * lam ^ v.length := by
  intro v hv z hz
  have hlam0 : 0 ≤ lam := by linarith
  have hNlr : 1 ≤ N * lr := one_le_mul_of_one_le_of_one_le hN hlr
  have hPC : ∀ i ≤ n, 0 ≤ Layer.phaseConv G R i t := fun i hi ↦
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hGn j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi)) (pow_nonneg hR _)
  set I : ℝ → R2 → ℝ := fun s x ↦ c₃ * pd 1 (p s) x + c₄ * N * (φ1 s x * q s x) with hI
  have hp1 : Layer.EnvSmooth (Icc a b) (fun s x ↦ pd 1 (p s) x) :=
    Layer.timeRows_recip_aux_pd _ hp 1
  have hIs : Layer.EnvSmooth (Icc a b) I :=
    (contDiffOn_const.mul hp1).add (contDiffOn_const.mul (hφ1.mul hq))
  set AI : ℝ := A * (N * lr) * lam * Bφ * (1 + 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n)) with hAI
  have hAI0 : 0 ≤ AI := by positivity
  have hIb : ∀ i ≤ n, ∀ u : List (Fin 2), u.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin i (fun s ↦ I s x) (Icc a b) t) z| ≤
        AI * Layer.phaseConv G R i t * lam ^ u.length := by
    intro i hi u hu z hz
    have e1 : iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin i (fun s ↦ I s x) (Icc a b) t) z =
        c₃ * iteratedPartialDeriv (u ++ [1]) (fun x ↦
          iteratedDerivWithin i (fun s ↦ p s x) (Icc a b) t) z +
        c₄ * N * iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin i (fun s ↦ φ1 s x * q s x) (Icc a b) t) z := by
      rw [hI, timeRows_aRing_ring_aux_add2 hab (fun s x ↦ c₃ * pd 1 (p s) x) (fun s x ↦
          c₄ * N * (φ1 s x * q s x))
          (contDiffOn_const.mul hp1) (contDiffOn_const.mul (hφ1.mul hq)) i t ht,
        Layer.timeRows_parA_aux_cmul,
          Layer.timeRows_parA_aux_cmul (c₄ * N) (fun s x ↦ φ1 s x * q s x),
        ← Layer.timeRows_parA_aux_appw hab i t ht u [1] p hp z]
      rfl
    rw [e1]
    have h1 : |c₃ * iteratedPartialDeriv (u ++ [1]) (fun x ↦
        iteratedDerivWithin i (fun s ↦ p s x) (Icc a b) t) z| ≤
        A * lam * Layer.phaseConv G R i t * lam ^ u.length := by
      rw [abs_mul]
      have hb := hpb i hi (u ++ [1]) (by simp; omega) z hz
      simp only [List.length_append, List.length_singleton, pow_succ] at hb
      calc |c₃| * |iteratedPartialDeriv (u ++ [1]) (fun x ↦
            iteratedDerivWithin i (fun s ↦ p s x) (Icc a b) t) z|
          ≤ 1 * (A * Layer.phaseConv G R i t * (lam ^ u.length * lam)) :=
            mul_le_mul hc₃ hb (abs_nonneg _) (by norm_num)
        _ = A * lam * Layer.phaseConv G R i t * lam ^ u.length := by ring
    have hL := Layer.timeRows_quad_pres_aux_leib2 hab hS q φ1 hq hφ1 i kk
      (fun j ↦ A * Layer.phaseConv G R j t) (fun j ↦ lr * Bφ * R ^ j) lam
      t ht
      (fun j hj u' hu' z' hz' ↦ hqb j (hj.trans hi) u' hu' z' hz')
      (fun j hj u' hu' z' hz' ↦ by
        refine (hφ1b j (hj.trans hi) u' hu' z' hz').trans ?_
        have : μ ^ u'.length ≤ lam ^ u'.length := pow_le_pow_left₀ (by linarith) hμlam _
        calc lr * Bφ * μ ^ u'.length * R ^ j ≤ lr * Bφ * lam ^ u'.length * R ^ j := by gcongr
          _ = lr * Bφ * R ^ j * lam ^ u'.length := by ring)
      u hu z hz
    have hconv := Layer.timeRows_parA_aux_convGeo i (fun j ↦ A * Layer.phaseConv G R j t)
        (fun j ↦ lr * Bφ * R ^ j) G A
      (lr * Bφ) R t (fun j hj ↦ hGn j (hj.trans hi)) hA (by positivity) hR (fun j _ ↦ le_rfl)
        (fun j _ ↦ le_rfl)
      (fun j hj ↦ mul_nonneg hA (hPC j (hj.trans hi))) (fun j _ ↦ by positivity)
    have hcomm : (fun x ↦ iteratedDerivWithin i (fun s ↦ φ1 s x * q s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin i (fun s ↦ q s x * φ1 s x) (Icc a b) t := by cas
    have h2 : |c₄ * N * iteratedPartialDeriv u (fun x ↦
        iteratedDerivWithin i (fun s ↦ φ1 s x * q s x) (Icc a b) t) z| ≤
        N * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) * A * (lr * Bφ)) * Layer.phaseConv G R i t *
          lam ^ u.length := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N), hcomm]
      have h2u : (2 : ℝ) ^ u.length ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) hu
      have hin : ((i : ℝ) + 1) * 2 ^ i ≤ ((n : ℝ) + 1) * 2 ^ n :=
        mul_le_mul (by exact_mod_cast Nat.succ_le_succ hi) (pow_le_pow_right₀ (by norm_num) hi)
          (by positivity) (by positivity)
      calc |c₄| * N * |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin i (fun s ↦ q s x * φ1 s x) (Icc a b) t) z|
          ≤ 1 * N * (2 ^ u.length *
            (((i : ℝ) + 1) * 2 ^ i * A * (lr * Bφ) * Layer.phaseConv G R i t) * lam ^
              u.length) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hc₄ (by linarith)) (hL.trans _)
                (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconv (by positivity))
                (by positivity)
        _ ≤ 1 * N *
            (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n * A * (lr * Bφ) * Layer.phaseConv G R i t) * lam ^
            u.length) := by
            have h0 : 0 ≤ A * (lr * Bφ) * Layer.phaseConv G R i t :=
              mul_nonneg (by positivity) (hPC i hi)
            gcongr 1 * N * (?_ * lam ^ u.length)
            calc 2 ^ u.length * (((i : ℝ) + 1) * 2 ^ i * A * (lr * Bφ) * Layer.phaseConv G R i t)
                = 2 ^ u.length * (((i : ℝ) + 1) * 2 ^ i) *
                  (A * (lr * Bφ) * Layer.phaseConv G R i t) := by ring
              _ ≤ 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) *
                  (A * (lr * Bφ) * Layer.phaseConv G R i t) := by gcongr
              _ = _ := by ring
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [hAI]
    have hX : 0 ≤ Layer.phaseConv G R i t * lam ^ u.length := mul_nonneg (hPC i hi) (by positivity)
    have e : A * lam * Layer.phaseConv G R i t * lam ^ u.length +
        N * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) * A * (lr * Bφ)) * Layer.phaseConv G R i t *
          lam ^ u.length =
        (A * lam + A * (N * lr) * Bφ * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n))) *
          (Layer.phaseConv G R i t * lam ^ u.length) := by ring
    rw [e, show A * (N * lr) * lam * Bφ * (1 + 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n)) *
        Layer.phaseConv G R i t * lam ^ u.length =
      (A * (N * lr) * lam * Bφ + A * (N * lr) * lam * Bφ * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n))) *
        (Layer.phaseConv G R i t * lam ^ u.length) by ring]
    apply mul_le_mul_of_nonneg_right _ hX
    have t1 : A * lam ≤ A * (N * lr) * lam * Bφ := by
      have : A * lam = A * 1 * lam * 1 := by ring
      rw [this]; gcongr
    have t2 : A * (N * lr) * Bφ * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n)) ≤
        A * (N * lr) * lam * Bφ * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n)) := by
      have : A * (N * lr) * Bφ * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n)) =
          A * (N * lr) * 1 * Bφ * (2 ^ kk * (((n : ℝ) + 1) * 2 ^ n)) := by ring
      rw [this]; gcongr
    linarith
  have hL := Layer.timeRows_quad_pres_aux_leib2 hab hS I ri hIs hri n kk
    (fun j ↦ AI * Layer.phaseConv G R j t) (fun j ↦ Rr * R ^ j) lam
    t ht hIb hrib v hv z hz
  have hconv := Layer.timeRows_parA_aux_convGeo n (fun j ↦ AI * Layer.phaseConv G R j t)
      (fun j ↦ Rr * R ^ j) G AI Rr R t
    hGn hAI0 hRr hR (fun j _ ↦ le_rfl) (fun j _ ↦ le_rfl) (fun j hj ↦ mul_nonneg hAI0 (hPC j hj))
      (fun j _ ↦ by positivity)
  have hfun :
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        ri s x * (c₃ * pd 1 (p s) x + c₄ * N * (φ1 s x * q s x))) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ I s x * ri s x) (Icc a b) t := by grind
  rw [hfun]
  refine hL.trans ?_
  have h2v : (2 : ℝ) ^ v.length ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) hv
  calc 2 ^ v.length * (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (AI * Layer.phaseConv G R i t) * (Rr * R ^ (n - i))) *
        lam ^ v.length
      ≤ 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n * AI * Rr * Layer.phaseConv G R n t) * lam ^ v.length := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h2v hconv (Finset.sum_nonneg fun i hi ↦ by
          have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hAI0 (hPC i hi')))
              (by positivity)) (by positivity)
    _ = A * (N * lr) * lam *
        ((2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) * (1 + 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n))) * Bφ * Rr) *
          Layer.phaseConv G R n t * lam ^ v.length := by rw [hAI]; ring

/-- Arithmetic `8 2 ^ wl m Bφ + 2 ^ wl m (1 + 2 ^ wl m) Bφ Rr ≤ (8 + 2 Rr) 4 ^ wl m² Bφ`. -/
private theorem timeRows_aRing_ring_aux_bracket (wl : ℕ) (m Bφ Rr : ℝ) (hm1 : 1 ≤ m) (hBφ0 : 0 ≤ Bφ)
    (hRr0 : 0 ≤ Rr) :
    8 * 2 ^ wl * m * Bφ + (2 ^ wl * m * (1 + 2 ^ wl * m)) * Bφ * Rr ≤
      (8 + 2 * Rr) * 4 ^ wl * m ^ 2 * Bφ := by
  have h2w1 : (1 : ℝ) ≤ 2 ^ wl := one_le_pow₀ (by norm_num)
  have h24 : (2 : ℝ) ^ wl ≤ 4 ^ wl := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h44 : (2 : ℝ) ^ wl * 2 ^ wl = 4 ^ wl := by rw [← mul_pow]; norm_num
  have h40 : (0 : ℝ) ≤ 4 ^ wl := by positivity
  have hm0 : 0 ≤ m := by linarith
  have t1 : 8 * 2 ^ wl * m ≤ 8 * 4 ^ wl * m ^ 2 := by
    have h1 : 2 ^ wl * m ≤ 4 ^ wl * m := mul_le_mul_of_nonneg_right h24 hm0
    have h2 : 4 ^ wl * m ≤ 4 ^ wl * m ^ 2 := by cas
    linarith
  have t2 : 2 ^ wl * m * (1 + 2 ^ wl * m) ≤ 2 * 4 ^ wl * m ^ 2 := by nlinarith
  have t1' := mul_le_mul_of_nonneg_right t1 hBφ0
  have t2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t2 hBφ0) hRr0
  have e : (8 + 2 * Rr) * 4 ^ wl * m ^ 2 * Bφ = 8 * 4 ^ wl * m ^ 2 * Bφ + 2 * 4 ^ wl * m ^ 2 *
      Bφ * Rr := by ring
  rw [e]
  exact add_le_add t1' t2'

set_option maxHeartbeats 800000 in
-- 365899 heartbeats: 28 `positivity`, 18 `linarith`; 448-line proof, 43-line statement
/-- Induction step of the amplitude time rows: the bound for `a_k` gives the bound for `a_{k+1}`
with an extra factor `λ / (N l)`. -/
private theorem timeRows_aRing_ring_aux_step (rg : RingGeom) (jm imax k : ℕ) (CC : ℝ)
    (hCC0 : 0 ≤ CC) (EE : ℕ)
    (hC : ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
      ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * k ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀ + Ξc) ^ EE *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀ + Ξc) ^ EE *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length) :
    ∃ CC' : ℝ, 0 ≤ CC' ∧ ∃ EE' : ℕ, ∀ {a b : ℝ}, a < b →
            ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
      ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
            Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
            ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * (k + 1) ≤ imax →
            ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) x).re) (Icc a b) t) y| ≤
          CC' * (γ + CX + Ξ₀ + Ξc) ^ EE' *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
            lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) x).im) (Icc a b) t) y| ≤
          CC' * (γ + CX + Ξ₀ + Ξc) ^ EE' *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
            lam ^ w.length := by
  obtain ⟨Qr, hQr0, er, hrec⟩ := timeRows_aRing_ring_aux_qrows rg jm imax
  obtain ⟨Cr, hCr0, hCr⟩ := timeRows_radInv_ring rg jm imax
  set Cf : ℝ := 2 ^ imax * 4 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) ^ 3 * (8 + 2 * Cr) * Qr * CC *
    (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * 2 with hCf
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  clear_value Cf
  refine ⟨Cf, hCf0, EE + jm + 2 * er + 1, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg hμlam hr0lam
      n hn t ht w hw y hy
  obtain ⟨q, hqs, hqV, hqrows⟩ := hrec hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr
  obtain ⟨hgs, hlam1, hlamN, _, hG0, _, _⟩ := Layer.timeRows_parA_aux_grows hab hg
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  obtain ⟨qr, hqrs, hqrV, hqrrows⟩ := hCr hab xc hxc hxcs Ξc Θ lam hΞc hΘ hr0lam hrate
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hℓR : ℓ' ≤ rg.R₀ / 2 := (hX a ha).ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hlam0 : 0 ≤ lam := by linarith
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hb1 : 1 ≤ γ + CX + Ξ₀ + Ξc := by linarith
  have hBφ : (1 : ℝ) ≤ 2 * γ + CX + Ξ₀ := by linarith
  set Rr : ℝ := Cr * Ξc ^ jm with hRr
  have hRr0 : 0 ≤ Rr := by positivity
  set B : ℝ := 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 with hB
  have h1 : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1' : (4 : ℝ) ^ w.length ≤ 4 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : ((n : ℝ) + 1) * 2 ^ n ≤ ((jm : ℝ) + 1) * 2 ^ jm :=
    mul_le_mul (by exact_mod_cast Nat.succ_le_succ hn) (pow_le_pow_right₀ (by norm_num) hn)
      (by positivity) (by positivity)
  have h3 : B ^ er ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀ + Ξc) ^ (2 * er) := by
    have hB' : B ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀ + Ξc) ^ 2 := by
      have hsq : (2 * γ + CX + Ξ₀) ^ 2 ≤ (2 * (γ + CX + Ξ₀ + Ξc)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hγ, hCX, hΞ]) (by linarith only [hCX, hΞ, hΞc]) 2
      calc B = 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 := hB
        _ ≤ 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * (γ + CX + Ξ₀ + Ξc)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀ + Ξc) ^ 2 := by ring
    calc B ^ er ≤ ((36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀ + Ξc) ^ 2) ^ er :=
          pow_le_pow_left₀ (by positivity) hB' er
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hRr1 : 8 + 2 * Rr ≤ (8 + 2 * Cr) * (γ + CX + Ξ₀ + Ξc) ^ jm := by
    have hΞj : Ξc ^ jm ≤ (γ + CX + Ξ₀ + Ξc) ^ jm := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h1j : (1 : ℝ) ≤ (γ + CX + Ξ₀ + Ξc) ^ jm := one_le_pow₀ hb1
    rw [hRr]; nlinarith [hCr0, mul_le_mul_of_nonneg_left hΞj hCr0]
  have hgsl := fun s hs ↦ Layer.timeRows_parA_aux_gslice hg s hs
  have hak : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k) :=
    fun s hs ↦
    ((contDiff_aRing_tsupport_subset rg (xc s) (hxc s hs) (X s) M γ CX ℓ' (hX s hs)
      N hN l hl (g s)
      (hgsl s hs).1 (hgsl s hs).2) k).1
  have hvan1 : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) x).re = 0 ∧
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) x).im = 0 := by
    intro s hs x hx
    obtain ⟨-, -, h3, h4⟩ := contDiff_aRing_re_im rg (xc s) (hxc s hs) (X s) M γ CX ℓ' (hX s hs)
        N hN l hl (g s)
      (hgsl s hs).1 (hgsl s hs).2 (k + 1)
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) x).re)
        fun h' ↦ hx ((hgsl s hs).2 (h3 h')),
      image_eq_zero_of_notMem_tsupport (f := fun x ↦
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) x).im)
        fun h' ↦ hx ((hgsl s hs).2 (h4 h'))⟩
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hSo : IsOpen S := Metric.isOpen_ball
  have hVo : IsOpen V := Metric.isOpen_ball
  have hVS : V ⊆ S := Metric.ball_subset_ball (by linarith)
  have hSR : S ⊆ Metric.ball (0 : R2) rg.R₀ := Metric.ball_subset_ball (by linarith)
  have hpos : ∀ s ∈ Icc a b, ∀ z ∈ V, 0 < Layer.gradSq (X s) z := by
    intro s hs z hz
    have := (timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX s hs).2.2 z (hVS hz)
    linarith
  have hGn : ∀ i ≤ n, 0 ≤ G i t := fun i hi ↦ hG0 i (hi.trans hn) t ht
  have hPC : ∀ i ≤ n, 0 ≤ Layer.phaseConv G (μ * Θ) i t := fun i hi ↦
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hGn j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi)) (pow_nonneg hR0 _)
  have hPCn := hPC n le_rfl
  obtain ⟨huks, hvks, -⟩ :=
    timeRows_aRing_smooth_ring hab rg xc hxc hxcs X M γ CX ℓ' hX hXs N hN l hl g hgs
    (fun s hs ↦ (hgsl s hs).2) k
  set uk : ℝ → R2 → ℝ := fun s x ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re
  set vk : ℝ → R2 → ℝ := fun s x ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im
  set φ0 : ℝ → R2 → ℝ := fun s x ↦ pd 0 (Layer.phiL l (X s)) x
  set φ1 : ℝ → R2 → ℝ := fun s x ↦ pd 1 (Layer.phiL l (X s)) x
  set Lφ : ℝ → R2 → ℝ := fun s x ↦ Layer.lap (Layer.phiL l (X s)) x
  have hXl : Layer.EnvSmooth (Icc a b) (fun s ↦ Layer.phiL l (X s)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (l : ℝ) * X z.1 z.2) (Icc a b ×ˢ univ)
    exact contDiffOn_const.mul hXs
  have hφ0s : Layer.EnvSmooth (Icc a b) φ0 := Layer.timeRows_recip_aux_pd _ hXl 0
  have hφ1s : Layer.EnvSmooth (Icc a b) φ1 := Layer.timeRows_recip_aux_pd _ hXl 1
  have hlapE : ∀ {h : ℝ → R2 → ℝ}, Layer.EnvSmooth (Icc a b) h →
      Layer.EnvSmooth (Icc a b) (fun s x ↦ Layer.lap (h s) x) :=
    fun hh ↦ (Layer.timeRows_parA_aux_pdw _ hh [0, 0]).add (Layer.timeRows_parA_aux_pdw _ hh [1, 1])
  have hLs : Layer.EnvSmooth (Icc a b) Lφ := hlapE hXl
  have hphi : ∀ s ∈ Icc a b, ∀ z : R2,
      (∀ j : Fin 2, pd j (Layer.phiL l (X s)) z = (l : ℝ) * pd j (X s) z) ∧
      Layer.lap (Layer.phiL l (X s)) z = (l : ℝ) * Layer.lap (X s) z := fun s hs z ↦
    Layer.timeRows_parA_aux_phiL l (X s)
      ((timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX s hs).1.differentiable (by simp)) z
  have hφb : ∀ (j : Fin 2), ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin i (fun s ↦ pd j (Layer.phiL l (X s)) x) (Icc a b) t) z| ≤
        l * (2 * γ + CX + Ξ₀) * μ ^ v.length * (μ * Θ) ^ i := by
    intro j i hi v _ z hz
    have hid : ∀ s ∈ Icc a b, ∀ x ∈ S, pd j (Layer.phiL l (X s)) x = (l : ℝ) * pd j (X s) x :=
      fun s hs x _ ↦ (hphi s hs x).1 j
    rw [Layer.timeRows_parA_aux_onV hSo _ _ hid i t ht v z hz,
        Layer.timeRows_parA_aux_cmul, abs_mul,
        abs_of_nonneg hl0.le]
    calc (l : ℝ) * _ ≤ l * ((2 * γ + CX + Ξ₀) * μ ^ v.length * (μ * Θ) ^ i) :=
          mul_le_mul_of_nonneg_left (timeRows_aRing_ring_aux_rows_pdX rg hab X M γ CX ℓ' Ξ₀ μ Θ jm
            hX hXr j i (hi.trans hn) t ht v z hz) hl0.le
      _ = _ := by ring
  have hLb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ Lφ s x) (Icc a b) t) z| ≤
        2 * l * (2 * γ + CX + Ξ₀) * μ * μ ^ v.length * (μ * Θ) ^ i := by
    intro i hi v _ z hz
    have hid : ∀ s ∈ Icc a b, ∀ x ∈ S, Lφ s x = (l : ℝ) * Layer.lap (X s) x :=
      fun s hs x _ ↦ (hphi s hs x).2
    rw [Layer.timeRows_parA_aux_onV hSo _ _ hid i t ht v z hz,
        Layer.timeRows_parA_aux_cmul, abs_mul,
        abs_of_nonneg hl0.le]
    calc (l : ℝ) * _ ≤ l * (2 * (2 * γ + CX + Ξ₀) * μ * μ ^ v.length * (μ * Θ) ^ i) :=
          mul_le_mul_of_nonneg_left (timeRows_aRing_ring_aux_rows_lapX rg hab X M γ CX ℓ' Ξ₀ μ Θ jm
            hX hXr i (hi.trans hn) t ht v z hz) hl0.le
      _ = _ := by ring
  have hrib : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ qr s x) (Icc a b) t) z| ≤
        Rr * (μ * Θ) ^ i * lam ^ v.length := by
    intro i hi v hv z hz
    refine (hqrrows i (hi.trans hn) t ht v (by omega) z (hSR hz)).trans ?_
    rw [hRr]
    have hΞi : Ξc ^ i ≤ Ξc ^ jm := pow_le_pow_right₀ hΞc (hi.trans hn)
    have hΘi : Θ ^ i ≤ (μ * Θ) ^ i := pow_le_pow_left₀ (by linarith) (by nlinarith) i
    calc Cr * Ξc ^ i * Θ ^ i * lam ^ v.length ≤
          Cr * Ξc ^ jm * (μ * Θ) ^ i * lam ^ v.length := by gcongr
      _ = _ := by ring
  set A : ℝ := CC * (γ + CX + Ξ₀ + Ξc) ^ EE / (N * l) ^ 2 * (lam / (N * l)) ^ k with hA
  have hA0 : 0 ≤ A := by positivity
  have IH := hC hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam
      hg hμlam hr0lam
  have hub : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ uk s x) (Icc a b) t) z| ≤
        A * Layer.phaseConv G (μ * Θ) i t * lam ^ v.length := by
    intro i hi v hv z hz
    exact (IH i (hi.trans hn) t ht v (by omega) z hz).1.trans (le_of_eq (by rw [hA]; ring))
  have hvb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ vk s x) (Icc a b) t) z| ≤
        A * Layer.phaseConv G (μ * Θ) i t * lam ^ v.length := by
    intro i hi v hv z hz
    exact (IH i (hi.trans hn) t ht v (by omega) z hz).2.trans (le_of_eq (by rw [hA]; ring))
  set RT : ℝ → R2 → ℝ := fun s z ↦
      Layer.lap (uk s) z + (-2) * N * (pd 0 (vk s) z * φ0 s z + pd 1 (vk s) z * φ1 s z)
      + (-1) * N * (vk s z * Lφ s z) with hRT
  set IT : ℝ → R2 → ℝ := fun s z ↦
      Layer.lap (vk s) z + 2 * N * (pd 0 (uk s) z * φ0 s z + pd 1 (uk s) z * φ1 s z)
      + 1 * N * (uk s z * Lφ s z) with hIT
  set CR : ℝ → R2 → ℝ := fun s z ↦
      qr s z * ((-1) * pd 1 (uk s) z + 1 * N * (φ1 s z * vk s z)) with hCR
  set CI : ℝ → R2 → ℝ := fun s z ↦
      qr s z * ((-1) * pd 1 (vk s) z + (-1) * N * (φ1 s z * uk s z)) with hCI
  have hRTeq : ∀ s ∈ Icc a b, ∀ z ∈ S,
      (TLop rg (xc s) N (Layer.phiL l (X s))
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k) z).re =
        RT s z + CR s z := by
    intro s hs z hz
    rw [(TLop_re_im rg (xc s) N (Layer.phiL l (X s)) (hak s hs) z).1,
      (Layer.parT_re_im N (Layer.phiL l (X s)) (hak s hs) z).1,
        ← hqrV s hs z (hSR hz), hRT, hCR]
    ring
  have hITeq : ∀ s ∈ Icc a b, ∀ z ∈ S,
      (TLop rg (xc s) N (Layer.phiL l (X s))
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k) z).im =
        IT s z + CI s z := by
    intro s hs z hz
    rw [(TLop_re_im rg (xc s) N (Layer.phiL l (X s)) (hak s hs) z).2,
      (Layer.parT_re_im N (Layer.phiL l (X s)) (hak s hs) z).2,
        ← hqrV s hs z (hSR hz), hIT, hCI]
    ring
  have hRTs : Layer.EnvSmooth (Icc a b) RT :=
    ((hlapE huks).add (contDiffOn_const.mul (((Layer.timeRows_recip_aux_pd _ hvks 0).mul hφ0s).add
      ((Layer.timeRows_recip_aux_pd _ hvks 1).mul hφ1s)))).add (contDiffOn_const.mul (hvks.mul hLs))
  have hITs : Layer.EnvSmooth (Icc a b) IT :=
    ((hlapE hvks).add (contDiffOn_const.mul (((Layer.timeRows_recip_aux_pd _ huks 0).mul hφ0s).add
      ((Layer.timeRows_recip_aux_pd _ huks 1).mul hφ1s)))).add (contDiffOn_const.mul (huks.mul hLs))
  have hCRs : Layer.EnvSmooth (Icc a b) CR :=
    hqrs.mul ((contDiffOn_const.mul (Layer.timeRows_recip_aux_pd _ huks 1)).add
      (contDiffOn_const.mul (hφ1s.mul hvks)))
  have hCIs : Layer.EnvSmooth (Icc a b) CI :=
    hqrs.mul ((contDiffOn_const.mul (Layer.timeRows_recip_aux_pd _ hvks 1)).add
      (contDiffOn_const.mul (hφ1s.mul huks)))
  have hRTb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ RT s x) (Icc a b) t) z| ≤
        A * (N * l) * lam * (8 * 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀)) *
          Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length := by
    intro n' hn' v hv z hz
    exact Layer.timeRows_parA_aux_T hab hSo n' w.length N l lam μ (μ * Θ) A
        (2 * γ + CX + Ξ₀) (-2) (-1)
      uk vk φ0 φ1 Lφ G t ht huks hvks hφ0s hφ1s hLs hN hl1 hlamN hμ hμlam hR0 hA0 hBφ
      (fun i hi ↦ hGn i (hi.trans hn')) (by norm_num) (by norm_num)
      (fun i hi v hv z hz ↦ hub i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hvb i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hφb 0 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hφb 1 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hLb i (hi.trans hn') v hv z hz) v hv z hz
  have hITb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ IT s x) (Icc a b) t) z| ≤
        A * (N * l) * lam * (8 * 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀)) *
          Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length := by
    intro n' hn' v hv z hz
    exact Layer.timeRows_parA_aux_T hab hSo n' w.length N l lam μ (μ * Θ) A (2 * γ + CX + Ξ₀) 2 1
      vk uk φ0 φ1 Lφ G t ht hvks huks hφ0s hφ1s hLs hN hl1 hlamN hμ hμlam hR0 hA0 hBφ
      (fun i hi ↦ hGn i (hi.trans hn')) (by norm_num) (by norm_num)
      (fun i hi v hv z hz ↦ hvb i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hub i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hφb 0 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hφb 1 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hLb i (hi.trans hn') v hv z hz) v hv z hz
  have hCRb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ CR s x) (Icc a b) t) z| ≤
        A * (N * l) * lam *
          ((2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') *
            (1 + 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n'))) *
          (2 * γ + CX + Ξ₀) * Rr) * Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length := by
    intro n' hn' v hv z hz
    exact timeRows_aRing_ring_aux_corr hab hSo n' w.length N l lam μ (μ * Θ) A
        (2 * γ + CX + Ξ₀) Rr (-1) 1
      uk vk φ1 qr G t ht huks hvks hφ1s hqrs hN hl1 hlam1 hμ hμlam hR0 hA0 hBφ hRr0
      (fun i hi ↦ hGn i (hi.trans hn')) (by norm_num) (by norm_num)
      (fun i hi v hv z hz ↦ hub i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hvb i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hφb 1 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hrib i (hi.trans hn') v hv z hz) v hv z hz
  have hCIb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ CI s x) (Icc a b) t) z| ≤
        A * (N * l) * lam *
          ((2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') *
            (1 + 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n'))) *
          (2 * γ + CX + Ξ₀) * Rr) * Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length := by
    intro n' hn' v hv z hz
    exact timeRows_aRing_ring_aux_corr hab hSo n' w.length N l lam μ (μ * Θ) A
        (2 * γ + CX + Ξ₀) Rr (-1) (-1)
      vk uk φ1 qr G t ht hvks huks hφ1s hqrs hN hl1 hlam1 hμ hμlam hR0 hA0 hBφ hRr0
      (fun i hi ↦ hGn i (hi.trans hn')) (by norm_num) (by norm_num)
      (fun i hi v hv z hz ↦ hvb i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hub i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hφb 1 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hrib i (hi.trans hn') v hv z hz) v hv z hz
  have hbr : ∀ n' : ℕ, 8 * 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀) +
      (2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (1 + 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n'))) *
        (2 * γ + CX + Ξ₀) * Rr ≤
      (8 + 2 * Rr) * 4 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') ^ 2 * (2 * γ + CX + Ξ₀) := fun n' ↦
    timeRows_aRing_ring_aux_bracket w.length _ _ _
      (one_le_mul_of_one_le_of_one_le (by linarith only [(Nat.cast_nonneg n' : (0 : ℝ) ≤ n')])
        (one_le_pow₀ (by norm_num)))
      (by linarith only [hγ, hCX, hΞ]) hRr0
  set A' : ℝ := A * (N * l) * lam *
      ((8 + 2 * Rr) * 4 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 2 * (2 * γ + CX + Ξ₀)) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  have hsumb : ∀ (P Cc : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) P → Layer.EnvSmooth (Icc a b) Cc →
      (∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ P s x) (Icc a b) t) z| ≤
          A * (N * l) * lam * (8 * 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀)) *
            Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length) →
      (∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ Cc s x) (Icc a b) t) z| ≤
          A * (N * l) * lam *
            ((2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') *
              (1 + 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n'))) *
            (2 * γ + CX + Ξ₀) * Rr) * Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length) →
      ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin n' (fun s ↦ P s x + Cc s x) (Icc a b) t) z| ≤
          A * (N * l) * lam * ((8 + 2 * Rr) * 4 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') ^
            2 * (2 * γ + CX + Ξ₀)) *
            Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length := by
    intro P Cc hPs hCcs hPb hCcb n' hn' v hv z hz
    rw [timeRows_aRing_ring_aux_add2 hab P Cc hPs hCcs n' t ht v z]
    refine (abs_add_le _ _).trans
        ((add_le_add (hPb n' hn' v hv z hz) (hCcb n' hn' v hv z hz)).trans ?_)
    have hX : 0 ≤ A * (N * l) * lam * (Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length) :=
      mul_nonneg (by positivity) (mul_nonneg (hPC n' hn') (by positivity))
    have e : ∀ c : ℝ, A * (N * l) * lam * c * Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length =
        c * (A * (N * l) * lam * (Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length)) :=
          fun c ↦ by ring
    rw [e, e, e, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hbr n') hX
  have hRT'b := hsumb RT CR hRTs hCRs hRTb hCRb
  have hIT'b := hsumb IT CI hITs hCIs hITb hCIb
  have hgsφ : ∀ s ∈ Icc a b, ∀ z, Layer.gradSq (Layer.phiL l (X s)) z =
      (l : ℝ) ^ 2 * Layer.gradSq (X s) z := by
    intro s hs z
    unfold Layer.gradSq
    rw [(hphi s hs z).1 0, (hphi s hs z).1 1]
    ring
  have hreV : ∀ s ∈ Icc a b, ∀ z ∈ V,
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) z).re =
        (1 / (N * l) ^ 2) * ((RT s z + CR s z) * q s z) := by
    intro s hs z hz
    have hne : Layer.gradSq (X s) z ≠ 0 := (hpos s hs z hz).ne'
    change (TLop rg (xc s) N (Layer.phiL l (X s))
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k) z /
      ((N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) z : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re, hRTeq s hs z (hVS hz), hgsφ s hs z, hqV s hs z hz]
    field_simp
  have himV : ∀ s ∈ Icc a b, ∀ z ∈ V,
      (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (k + 1) z).im =
        (1 / (N * l) ^ 2) * ((IT s z + CI s z) * q s z) := by
    intro s hs z hz
    have hne : Layer.gradSq (X s) z ≠ 0 := (hpos s hs z hz).ne'
    change (TLop rg (xc s) N (Layer.phiL l (X s))
        (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k) z /
      ((N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) z : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im, hITeq s hs z (hVS hz), hgsφ s hs z, hqV s hs z hz]
    field_simp
  have hRHS : 0 ≤ Cf * (γ + CX + Ξ₀ + Ξc) ^ (EE + jm + 2 * er + 1) *
      (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length :=
    mul_nonneg (mul_nonneg (mul_nonneg hCf0 (pow_nonneg (by linarith) _))
      (mul_nonneg (div_nonneg hPCn (pow_nonneg hNl.le _)) (pow_nonneg (div_nonneg hlam0 hNl.le) _)))
        (pow_nonneg hlam0 _)
  have hfin : 1 / (N * l) ^ 2 *
      (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n * A' * (Qr * B ^ er) * Layer.phaseConv G (μ * Θ) n t) *
      lam ^ w.length) ≤ Cf * (γ + CX + Ξ₀ + Ξc) ^ (EE + jm + 2 * er + 1) *
        (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
          lam ^ w.length := by
    have heq : 1 / (N * l) ^ 2 *
        (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n * A' * (Qr * B ^ er) *
          Layer.phaseConv G (μ * Θ) n t) *
        lam ^ w.length) =
        (2 ^ w.length * 4 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 3 * (8 + 2 * Rr) * Qr * CC) *
          (B ^ er * (2 * γ + CX + Ξ₀)) *
          (γ + CX + Ξ₀ + Ξc) ^ EE *
          ((Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^
            w.length) := by
      rw [hA', hA, pow_succ (lam / (N * l)) k]
      field_simp
    rw [heq]
    have htail :
        0 ≤ (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^
        w.length := by positivity
    have hX1 : 2 ^ w.length * 4 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 3 * (8 + 2 * Rr) * Qr * CC ≤
        2 ^ imax * 4 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) ^ 3 *
          ((8 + 2 * Cr) * (γ + CX + Ξ₀ + Ξc) ^ jm) * Qr * CC := by
      have hm3 : (((n : ℝ) + 1) * 2 ^ n) ^ 3 ≤ (((jm : ℝ) + 1) * 2 ^ jm) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2 3
      gcongr
    have hX2 : B ^ er * (2 * γ + CX + Ξ₀) ≤
        (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀ + Ξc) ^ (2 * er) *
        (2 * (γ + CX + Ξ₀ + Ξc)) :=
          mul_le_mul h3 (by linarith only [hCX, hΞ, hΞc]) (by positivity) (by positivity)
    calc (2 ^ w.length * 4 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 3 * (8 + 2 * Rr) * Qr * CC) *
          (B ^ er * (2 * γ + CX + Ξ₀)) *
          (γ + CX + Ξ₀ + Ξc) ^ EE *
            ((Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
              lam ^ w.length)
        ≤ (2 ^ imax * 4 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) ^ 3 *
          ((8 + 2 * Cr) * (γ + CX + Ξ₀ + Ξc) ^ jm) * Qr * CC) *
          ((36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀ + Ξc) ^ (2 * er) *
            (2 * (γ + CX + Ξ₀ + Ξc))) *
          (γ + CX + Ξ₀ + Ξc) ^ EE *
            ((Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^
              w.length) := by
          have h0X2 : 0 ≤ B ^ er * (2 * γ + CX + Ξ₀) := by positivity
          apply mul_le_mul_of_nonneg_right _ htail
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hX1 hX2 h0X2 (by positivity)
      _ = Cf * (γ + CX + Ξ₀ + Ξc) ^ (EE + jm + 2 * er + 1) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
            lam ^ w.length := by
          rw [hCf]; ring
  have key : ∀ (F P : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) P →
      (∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → F s x = 0) →
      (∀ s ∈ Icc a b, ∀ z ∈ V, F s z = (1 / (N * l) ^ 2) * (P s z * q s z)) →
      (∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ P s x) (Icc a b) t) z| ≤
          A * (N * l) * lam * ((8 + 2 * Rr) * 4 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') ^
            2 * (2 * γ + CX + Ξ₀)) *
            Layer.phaseConv G (μ * Θ) n' t * lam ^ v.length) →
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) y| ≤
        Cf * (γ + CX + Ξ₀ + Ξc) ^ (EE + jm + 2 * er + 1) *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
            lam ^ w.length := by
    intro F P hPs hF0 hFV hPb
    by_cases hyV : y ∈ V
    swap
    · rw [Layer.timeRows_parA_aux_offV F ℓ' hℓ hF0 n t ht w y hyV, abs_zero]; exact hRHS
    rw [Layer.timeRows_parA_aux_onV hVo _ _ hFV n t ht w y hyV,
        Layer.timeRows_parA_aux_cmul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
    have hL := Layer.timeRows_quad_pres_aux_leib2 hab hVo P q hPs hqs n w.length
      (fun i ↦ A * (N * l) * lam *
        ((8 + 2 * Rr) * 4 ^ w.length * (((i : ℝ) + 1) * 2 ^ i) ^ 2 * (2 * γ + CX + Ξ₀)) *
        Layer.phaseConv G (μ * Θ) i t)
      (fun i ↦ Qr * B ^ er * (μ * Θ) ^ i) lam
      t ht
      (fun n' hn' v hv z hz ↦ hPb n' hn' v hv z (hVS hz))
      (fun n' hn' v hv z hz ↦ by
        have h := hqrows n' (hn'.trans hn) t ht v (by omega) z hz
        refine h.trans ?_
        have : μ ^ v.length ≤ lam ^ v.length := pow_le_pow_left₀ (by linarith only [hμ]) hμlam _
        calc Qr * B ^ er * μ ^ v.length * (μ * Θ) ^ n' ≤ Qr * B ^ er * lam ^ v.length * (μ * Θ) ^
              n' := by gcongr
          _ = Qr * B ^ er * (μ * Θ) ^ n' * lam ^ v.length := by ring)
      w le_rfl y hyV
    have hconv := Layer.timeRows_parA_aux_convGeo n
      (fun i ↦ A * (N * l) * lam *
        ((8 + 2 * Rr) * 4 ^ w.length * (((i : ℝ) + 1) * 2 ^ i) ^ 2 * (2 * γ + CX + Ξ₀)) *
        Layer.phaseConv G (μ * Θ) i t)
      (fun i ↦ Qr * B ^ er * (μ * Θ) ^ i) G A' (Qr * B ^ er) (μ * Θ) t hGn hA'0 (by positivity) hR0
      (fun i hi ↦ by
        have h2' : ((i : ℝ) + 1) * 2 ^ i ≤ ((n : ℝ) + 1) * 2 ^ n :=
          mul_le_mul (by exact_mod_cast Nat.succ_le_succ hi) (pow_le_pow_right₀ (by norm_num) hi)
            (by positivity) (by positivity)
        have h2'' : (((i : ℝ) + 1) * 2 ^ i) ^ 2 ≤ (((n : ℝ) + 1) * 2 ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2' 2
        change _ ≤ A * (N * l) * lam *
            ((8 + 2 * Rr) * 4 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 2 * (2 * γ + CX + Ξ₀)) *
          Layer.phaseConv G (μ * Θ) i t
        apply mul_le_mul_of_nonneg_right _ (hPC i hi)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        gcongr)
      (fun i _ ↦ le_rfl) (fun i hi ↦ mul_nonneg (by positivity) (hPC i hi))
            (fun i _ ↦ by positivity)
    calc 1 / (N * l) ^ 2 * |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ P s x * q s x) (Icc a b) t) y|
        ≤ 1 / (N * l) ^ 2 * (2 ^ w.length *
          (((n : ℝ) + 1) * 2 ^ n * A' * (Qr * B ^ er) * Layer.phaseConv G (μ * Θ) n t) *
            lam ^ w.length) := by
          refine mul_le_mul_of_nonneg_left (hL.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconv (by positivity))
              (by positivity)
      _ ≤ _ := hfin
  exact ⟨key _ (fun s z ↦ RT s z + CR s z) (hRTs.add hCRs)
      (fun s hs x hx ↦ (hvan1 s hs x hx).1) hreV hRT'b,
    key _ (fun s z ↦ IT s z + CI s z) (hITs.add hCIs)
      (fun s hs x hx ↦ (hvan1 s hs x hx).2) himV hIT'b⟩

/-- Time rows of every amplitude term `a_k`, with the factor `(λ / (N l)) ^ k`. -/
private theorem timeRows_aRing_ring_aux_ind (rg : RingGeom) (jm imax : ℕ) :
    ∀ k : ℕ, ∃ CC : ℝ, 0 ≤ CC ∧ ∃ EE : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * k ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀ + Ξc) ^ EE *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀ + Ξc) ^ EE *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length
  | 0 => by
      obtain ⟨C, hC0, e, hC⟩ := timeRows_aRing_ring_aux_k0 rg jm imax
      exact ⟨C, hC0, e,
          fun hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam
          hg hμlam hr0lam
        n hn t ht w hw y hy ↦ hC hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl
          g G lam hg hμlam
          hr0lam n hn t ht w (by omega) y hy⟩
  | k + 1 => by
      obtain ⟨C, hC0, e, hC⟩ := timeRows_aRing_ring_aux_ind rg jm imax k
      exact timeRows_aRing_ring_aux_step rg jm imax k C hC0 e hC

/-- Time rows of the ring amplitudes: the `n`-th time derivative of the real and imaginary parts of
`a_k` has `C^j` norm on the ball of radius `2 ℓ'` at most
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv G (μ Θ) n / (N l)² (λ / (N l)) ^ k λ ^ j`. -/
theorem timeRows_aRing_ring : ∀ (rg : RingGeom) (jm imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j k : ℕ, j + 2 * k ≤ imax →
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
            (fun x ↦ iteratedDerivWithin n (fun s ↦
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).re) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
            (fun x ↦ iteratedDerivWithin n (fun s ↦
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) k x).im) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)) := by
  intro rg jm imax
  choose Cf hCf0 ef hCf using timeRows_aRing_ring_aux_ind rg jm imax
  refine ⟨∑ k ∈ Finset.range (imax + 1), Cf k, Finset.sum_nonneg fun k _ ↦
      hCf0 k, ∑ k ∈ Finset.range (imax + 1), ef k, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg hμlam hr0lam
      n hn t ht j k hjk
  obtain ⟨_, hlam1, _, _, hG0, _, _⟩ := Layer.timeRows_parA_aux_grows hab hg
  have hγ := (hX a (left_mem_Icc.mpr hab.le)).one_le_γ
  have hCX := (hX a (left_mem_Icc.mpr hab.le)).CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith [hXr.2.2.1, hXr.2.2.2.1]
  have hPC : 0 ≤ Layer.phaseConv G (μ * Θ) n t := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hG0 i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hn) t ht)
      (pow_nonneg hR0 _)
  have hZ : 0 ≤ Layer.phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k := by positivity
  have hrow := hCf k hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg
      hμlam hr0lam n hn t ht
  have hb1 : 1 ≤ γ + CX + Ξ₀ + Ξc := by linarith [hXr.2.1]
  exact ⟨Layer.cnormOn_le_uniform_of_rows (by omega) hCf0 hb1 hZ hlam1 fun w hw y hy ↦
      (hrow w (by omega) y hy).1,
    Layer.cnormOn_le_uniform_of_rows (by omega) hCf0 hb1 hZ hlam1 fun w hw y hy ↦
      (hrow w (by omega) y hy).2⟩

/-- Time rows of the remainder envelope `N² |∇φ|² a_{K+1}`, with the bound
`C (...) ^ e phaseConv G (μ Θ) n (λ / (N l)) ^ (K + 1) λ ^ |w|`. -/
theorem timeRows_rK_envelope_ring_s_asm_5_aux_main (rg : RingGeom) (jm imax K : ℕ) :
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
      Layer.EnvSmooth (Icc a b)
        (fun s x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).re) ∧
      Layer.EnvSmooth (Icc a b)
        (fun s x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).im) ∧
      (∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
        N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).re = 0 ∧
        N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
          (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).im = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * (K + 1) ≤ imax →
        ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).re)
            (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀ + Ξc) ^ e * (Layer.phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) *
            lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
              (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).im)
            (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀ + Ξc) ^ e * (Layer.phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) *
            lam ^ w.length := by
  obtain ⟨CC, hCC0, EE, hC⟩ := timeRows_aRing_ring rg jm imax
  set Cf : ℝ := 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * CC * (2 ^ (imax + 1) * 2 ^ jm * 4)
  refine ⟨Cf, by positivity, EE + 2, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G lam hg hμlam hr0lam
  have hX0 := phaseRows0_of_phaseRegimeRing rg hab.le hX
  obtain ⟨hgs, -, -, -, hG0, -, -⟩ := Layer.timeRows_parA_aux_grows hab hg
  obtain ⟨huks, hvks, hsuppk⟩ :=
    timeRows_aRing_smooth_ring hab rg xc hxc hxcs X M γ CX ℓ' hX hXr.1 N hN l hl g hgs
    (fun s hs ↦ (Layer.timeRows_parA_aux_gslice hg s hs).2) (K + 1)
  have hγ := hX0.one_le_γ
  have hCX := hX0.CX_pos
  have hΞ := hXr.2.1
  have hR0 : 0 ≤ μ * Θ := by nlinarith [hXr.2.2.1, hXr.2.2.2.1]
  have hlam0 : 0 ≤ lam := by linarith [(Layer.timeRows_parA_aux_grows hab hg).2.1]
  have IH0 := hC hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G lam
      hg hμlam hr0lam
  refine Layer.PhaseRows0.gradSq_mul_kernel_rows hab X hX0 hXr hN hl hg hμlam _ huks hvks hsuppk
      hCC0 (by linarith)
    (by nlinarith) fun i hi t' ht' v hv z hz ↦ ?_
  obtain ⟨h1, h2⟩ := IH0 i hi t' ht' v.length (K + 1) hv
  have hPCi : 0 ≤ Layer.phaseConv G (μ * Θ) i t' :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hG0 j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi) t' ht')
      (pow_nonneg hR0 _)
  have hnn : 0 ≤ CC * (γ + CX + Ξ₀ + Ξc) ^ EE *
      (Layer.phaseConv G (μ * Θ) i t' / (N * l) ^ 2 * (lam / (N * l)) ^
        (K + 1) * lam ^ v.length) := by
        positivity
  exact ⟨(BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hnn h1 v le_rfl z hz).trans_eq
      (by ring),
    (BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hnn h2 v le_rfl z hz).trans_eq
      (by ring)⟩

end Layer
end Ring
end EulerBlowup
