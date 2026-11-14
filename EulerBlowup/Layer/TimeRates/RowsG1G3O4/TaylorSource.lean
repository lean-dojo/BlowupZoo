/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import EulerBlowup.Layer.TimeRates.PresRows

public import EulerBlowup.Layer.TimeRates.RowsG1G3O4.TransportSource

/-!
# Time row G3

The time version of row G3 of the source table (`trow_G3`): the time derivatives of the Taylor
source of a piece satisfy the swirl time row with exponent `-2β`. Each product term `U T` of the
row has time rows (`trow_G3_s_cyl_1_aux_term`), from the time rows of the model velocity
presentation of an envelope family (`trow_G3_s_cyl_1_aux_vMcoef`).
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

/-- The model velocity presentation of an envelope family with time rows vanishes off the supports
of the envelopes and has `C^i` time rows
`C (γ + CX + Ξ₀ + Ξc) ^ e phaseConv G (μ Θ) n / (N l) λ ^ i`. -/
theorem trow_G3_s_cyl_1_aux_vMcoef : ∀ (rg : RingGeom) (jm imax : ℕ), ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (P : Analysis.Pres) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ q : Fin 2, Layer.EnvTimeRows (Icc a b) (P.g l q) ℓ' G lam (N * l) jm imax) → μ ≤ lam →
      rg.r₀⁻¹ ≤ lam →
      ∀ (m s : Fin 2),
        Layer.EnvSmooth (Icc a b) ((vMpres rg xc M X N P m).g l s) ∧
        (∀ t ∈ Icc a b, ∀ x, x ∉ tsupport (P.g l 0 t) → x ∉ tsupport (P.g l 1 t) →
          (vMpres rg xc M X N P m).g l s t x = 0) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ i : ℕ, i + 2 * M + 2 ≤ imax →
          Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
            (vMpres rg xc M X N P m).g l s s' x) (Icc a b) t) ≤
            ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
              (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ i)) := by
  intro rg jm imax
  obtain ⟨C, hC, ee, hst⟩ := timeRows_vring rg jm imax
  refine ⟨4 * C, by positivity, ee, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl P G lam hE hμl hr0 m s
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hq := fun q : Fin 2 ↦
      hst hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXt hΞc hxcr N hN l hl (P.g l q) G
      lam (hE q) hμl hr0
  have hsm := fun q : Fin 2 ↦ (hq q).1 M m
  have hvS : ∀ (q : Fin 2) (s' : ℝ) (x : R2), (vSRing rg (xc s') N l (X s') (P.g l q s') M x) m =
      vParSRing rg (xc s') N l (X s') (P.g l q s') M x m +
        vPerpSRing rg (xc s') N l (X s') (P.g l q s') M x m :=
    fun q s' x ↦ rfl
  have hvC : ∀ (q : Fin 2) (s' : ℝ) (x : R2), (vCRing rg (xc s') N l (X s') (P.g l q s') M x) m =
      vParCRing rg (xc s') N l (X s') (P.g l q s') M x m +
        vPerpCRing rg (xc s') N l (X s') (P.g l q s') M x m :=
    fun q s' x ↦ rfl
  have e0 : (vMpres rg xc M X N P m).g l 0 = fun s' x ↦
      (vParSRing rg (xc s') N l (X s') (P.g l 0 s') M x m +
        vPerpSRing rg (xc s') N l (X s') (P.g l 0 s') M x m) +
        (-(vParCRing rg (xc s') N l (X s') (P.g l 1 s') M x m) +
          -(vPerpCRing rg (xc s') N l (X s') (P.g l 1 s') M x m)) := by
    funext s' x
    change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc s') N l (X s') (P.g l q s') M x) m)
      ((vCRing rg (xc s') N l (X s') (P.g l q s') M x) m) 0) = _
    rw [Fin.sum_univ_two]
    simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hvS, hvC]; ring
  have e1 : (vMpres rg xc M X N P m).g l 1 = fun s' x ↦
      (vParCRing rg (xc s') N l (X s') (P.g l 0 s') M x m +
        vPerpCRing rg (xc s') N l (X s') (P.g l 0 s') M x m) +
        (vParSRing rg (xc s') N l (X s') (P.g l 1 s') M x m +
          vPerpSRing rg (xc s') N l (X s') (P.g l 1 s') M x m) := by
    funext s' x
    change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc s') N l (X s') (P.g l q s') M x) m)
      ((vCRing rg (xc s') N l (X s') (P.g l q s') M x) m) 1) = _
    rw [Fin.sum_univ_two]
    simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hvS, hvC]
  have hsmooth : Layer.EnvSmooth (Icc a b) ((vMpres rg xc M X N P m).g l s) := by
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · rw [e0]; exact ((hsm 0).1.add (hsm 0).2.2.1).add ((hsm 1).2.1.neg.add (hsm 1).2.2.2.1.neg)
    · rw [e1]; exact ((hsm 0).2.1.add (hsm 0).2.2.2.1).add ((hsm 1).1.add (hsm 1).2.2.1)
  have hzero : ∀ t ∈ Icc a b, ∀ x, x ∉ tsupport (P.g l 0 t) → x ∉ tsupport (P.g l 1 t) →
      (vMpres rg xc M X N P m).g l s t x = 0 := by
    intro t ht x hx0 hx1
    have hz : ∀ q : Fin 2, x ∉ tsupport (P.g l q t) →
        (vSRing rg (xc t) N l (X t) (P.g l q t) M x) m = 0 ∧
        (vCRing rg (xc t) N l (X t) (P.g l q t) M x) m = 0 := by
      intro q hxq
      obtain ⟨h1, h2⟩ := (hsm q).2.2.2.2 t ht
      exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (vSRing rg (xc t) N l (X t) (P.g l q t) M x) m)
          (fun h ↦ hxq (h1 h)),
        image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (vCRing rg (xc t) N l (X t) (P.g l q t) M x) m)
          (fun h ↦ hxq (h2 h))⟩
    change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc t) N l (X t) (P.g l q t) M x) m)
      ((vCRing rg (xc t) N l (X t) (P.g l q t) M x) m) s) = 0
    rw [Fin.sum_univ_two, (hz 0 hx0).1, (hz 0 hx0).2, (hz 1 hx1).1, (hz 1 hx1).2]
    simp [Layer.requad]
  refine ⟨hsmooth, hzero, fun n hn t ht i hi ↦ ?_⟩
  have hph := hX t ht
  have hγ := hph.one_le_γ
  have hCX := hph.CX_pos
  have hΞ₀ := hXt.2.1
  have hμ := hXt.2.2.1
  have hΘ := hXt.2.2.2.1
  have hNl : 0 < N * l := by positivity
  have hEt := (hE 0).2 n hn t ht
  have hlamle := hEt.lam_le
  have hlam0 : 0 ≤ lam := le_trans (inv_nonneg.2 rg.r₀_pos.le) hr0
  have hG0 : ∀ k ≤ jm, 0 ≤ G k t := fun k hk ↦ ((hE 0).2 k hk t ht).G0_nonneg
  have hμΘ : 0 ≤ μ * Θ := mul_nonneg (by linarith) (by linarith)
  have hPn : 0 ≤ Layer.phaseConv G (μ * Θ) n t := by
    unfold Layer.phaseConv
    exact Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hG0 k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn)) (pow_nonneg hμΘ _)
  set Bd : ℝ := C * (γ + CX + Ξ₀ + Ξc) ^ ee *
      (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ i) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hB2 : C * (γ + CX + Ξ₀ + Ξc) ^ ee *
      (Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ i) ≤ Bd := by
    have h1 : lam / (N * l) ≤ 1 := (div_le_one hNl).mpr hlamle
    have h2 : Layer.phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ i ≤
        Layer.phaseConv G (μ * Θ) n t / (N * l) * 1 * lam ^ i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    calc _ ≤ C * (γ + CX + Ξ₀ + Ξc) ^ ee *
          (Layer.phaseConv G (μ * Θ) n t / (N * l) * 1 * lam ^ i) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Bd := by rw [mul_one]
  have hcw : ∀ (F : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) F →
      ∀ x, ContDiffWithinAt ℝ n (fun s' ↦ F s' x) (Icc a b) t :=
    fun F hF x ↦ ((Layer.timeRows_mul_fun_aux_tslice hab F hF x) t ht).of_le
      (by exact_mod_cast le_top)
  have hxs : ∀ (F : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) F →
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) t) :=
    fun F hF ↦ Layer.timeRows_mul_fun_aux_xsmooth hab F hF n t ht
  have hvb : ∀ (q : Fin 2),
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vParSRing rg (xc s') N l (X s') (P.g l q s') M x m) (Icc a b) t) ≤
        ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vParCRing rg (xc s') N l (X s') (P.g l q s') M x m) (Icc a b) t) ≤
        ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vPerpSRing rg (xc s') N l (X s') (P.g l q s') M x m) (Icc a b) t) ≤
        ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vPerpCRing rg (xc s') N l (X s') (P.g l q s') M x m) (Icc a b) t) ≤
        ENNReal.ofReal Bd := by
    intro q
    obtain ⟨h1, h2, h3, h4⟩ := (hq q).2 n hn t ht i M hi
    have hc := fun k ↦ (hq q).1 M k
    exact ⟨Layer.timeRows_uM_coef_aux_pick (fun s' x ↦
        vParSRing rg (xc s') N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hc k').1 x) h1 m,
      Layer.timeRows_uM_coef_aux_pick (fun s' x ↦
        vParCRing rg (xc s') N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hc k').2.1 x) h2 m,
      Layer.timeRows_uM_coef_aux_pick (fun s' x ↦
        vPerpSRing rg (xc s') N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hc k').2.2.1 x) (h3.trans (ENNReal.ofReal_le_ofReal hB2)) m,
      Layer.timeRows_uM_coef_aux_pick (fun s' x ↦
        vPerpCRing rg (xc s') N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hc k').2.2.2.1 x) (h4.trans (ENNReal.ofReal_le_ofReal hB2)) m⟩
  have hfin : (4 : ℝ) * C * (γ + CX + Ξ₀ + Ξc) ^ ee *
      (Layer.phaseConv G (μ * Θ) n t / (N * l) * lam ^ i) =
      Bd + Bd + (Bd + Bd) := by rw [hBd]; ring
  rw [hfin]
  have cPS := fun q ↦ hcw _ (hsm q).1
  have cPC := fun q ↦ hcw _ (hsm q).2.1
  have cQS := fun q ↦ hcw _ (hsm q).2.2.1
  have cQC := fun q ↦ hcw _ (hsm q).2.2.2.1
  have xPS := fun q ↦ hxs _ (hsm q).1
  have xPC := fun q ↦ hxs _ (hsm q).2.1
  have xQS := fun q ↦ hxs _ (hsm q).2.2.1
  have xQC := fun q ↦ hxs _ (hsm q).2.2.2.1
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have e2 :
        (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (vMpres rg xc M X N P m).g l 0 s' x) (Icc a b) t) = fun x ↦
        (iteratedDerivWithin n (fun s' ↦
          vParSRing rg (xc s') N l (X s') (P.g l 0 s') M x m) (Icc a b) t +
          iteratedDerivWithin n (fun s' ↦
            vPerpSRing rg (xc s') N l (X s') (P.g l 0 s') M x m) (Icc a b) t) +
        (-iteratedDerivWithin n (fun s' ↦
          vParCRing rg (xc s') N l (X s') (P.g l 1 s') M x m) (Icc a b) t +
          -iteratedDerivWithin n (fun s' ↦ vPerpCRing rg (xc s') N l (X s') (P.g l 1 s') M x m)
            (Icc a b) t) := by
      funext x
      rw [e0]
      rw [iteratedDerivWithin_fun_add ht hU ((cPS 0 x).add (cQS 0 x))
          ((cPC 1 x).neg.add (cQC 1 x).neg),
        iteratedDerivWithin_fun_add ht hU (cPS 0 x) (cQS 0 x),
        iteratedDerivWithin_fun_add ht hU (cPC 1 x).neg (cQC 1 x).neg,
        iteratedDerivWithin_fun_neg, iteratedDerivWithin_fun_neg]
    rw [e2]
    exact Layer.cnorm_add_le_ofReal ((xPS 0).add (xQS 0)) ((xPC 1).neg.add (xQC 1).neg)
      (by positivity) (by positivity)
      (Layer.cnorm_add_le_ofReal (xPS 0) (xQS 0) hBd0 hBd0 (hvb 0).1 (hvb 0).2.2.1)
      (Layer.cnorm_add_le_ofReal (xPC 1).neg (xQC 1).neg hBd0 hBd0
        (Layer.cnorm_neg_le hBd0 (hvb 1).2.1)
          (Layer.cnorm_neg_le hBd0 (hvb 1).2.2.2))
  · have e2 :
        (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (vMpres rg xc M X N P m).g l 1 s' x) (Icc a b) t) = fun x ↦
        (iteratedDerivWithin n (fun s' ↦
          vParCRing rg (xc s') N l (X s') (P.g l 0 s') M x m) (Icc a b) t +
          iteratedDerivWithin n (fun s' ↦
            vPerpCRing rg (xc s') N l (X s') (P.g l 0 s') M x m) (Icc a b) t) +
        (iteratedDerivWithin n (fun s' ↦
          vParSRing rg (xc s') N l (X s') (P.g l 1 s') M x m) (Icc a b) t +
          iteratedDerivWithin n (fun s' ↦ vPerpSRing rg (xc s') N l (X s') (P.g l 1 s') M x m)
            (Icc a b) t) := by
      funext x
      rw [e1]
      rw [iteratedDerivWithin_fun_add ht hU ((cPC 0 x).add (cQC 0 x)) ((cPS 1 x).add (cQS 1 x)),
        iteratedDerivWithin_fun_add ht hU (cPC 0 x) (cQC 0 x),
        iteratedDerivWithin_fun_add ht hU (cPS 1 x) (cQS 1 x)]
    rw [e2]
    exact Layer.cnorm_add_le_ofReal ((xPC 0).add (xQC 0)) ((xPS 1).add (xQS 1))
      (by positivity) (by positivity)
      (Layer.cnorm_add_le_ofReal (xPC 0) (xQC 0) hBd0 hBd0 (hvb 0).2.1 (hvb 0).2.2.2)
      (Layer.cnorm_add_le_ofReal (xPS 1) (xQS 1) hBd0 hBd0 (hvb 1).1 (hvb 1).2.2.1)

/-- Time rows of one product term `U T` of row G3. -/
private theorem trow_G3_s_cyl_1_aux_term {a b : ℝ} (hab : a < b) (U T : ℝ → R2 → ℝ)
    (hUs : Layer.EnvSmooth (Icc a b) U)
    (hTs : Layer.EnvSmooth (Icc a b) T) (ℓ₂ KKp L Lr lam C4 Q Xg W Y Nl : ℝ)
    (e4 n m jt : ℕ) (hnj : n ≤ jt)
    (Gω : ℕ → ℝ → ℝ) (t : ℝ) (ht : t ∈ Icc a b)
    (hℓ2pos : 0 < ℓ₂) (hΛ1 : 1 ≤ ℓ₂⁻¹) (hΛlam : ℓ₂⁻¹ ≤ lam) (hKKp0 : 0 ≤ KKp) (hL0 : 0 ≤ L)
    (hLL' : L ≤ Lr) (hL'0 : 0 ≤ Lr)
    (hC4 : 0 ≤ C4) (hQ0 : 0 ≤ Q) (hXg0 : 0 ≤ Xg) (hW1 : 1 ≤ W) (hY0 : 0 ≤ Y) (hNl : 0 < Nl)
    (hG0 : ∀ b', 0 ≤ Gω b' t)
    (hUsupp : ∀ a' ≤ n, tsupport (fun x ↦ iteratedDerivWithin a' (fun s' ↦ U s' x) (Icc a b) t) ⊆
      Metric.ball (0 : R2) ℓ₂)
    (hTb : ∀ b' ≤ jt, ∀ (v : List (Fin 2)) (y : R2), y ∈ Metric.ball (0 : R2) (2 * ℓ₂) →
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin b' (fun s' ↦ T s' x) (Icc a b) t) y| ≤
        (KKp * ℓ₂) * L ^ b' * (ℓ₂⁻¹) ^ v.length)
    (hPC : ∀ a' ≤ n, Layer.phaseConv Gω Y a' t ≤ ((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a')
    (hrows : ∀ a' ≤ n, ∀ i' ≤ m,
          Analysis.cnorm i' (fun x ↦ iteratedDerivWithin a' (fun s' ↦ U s' x) (Icc a b) t) ≤
      ENNReal.ofReal (C4 * Q ^ e4 * (Layer.phaseConv Gω Y a' t / Nl * lam ^ i'))) :
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦ U s' x * T s' x) (Icc a b) t) ≤
      ENNReal.ofReal (((n : ℝ) + 1) * (2 ^ n * (2 ^ m * (KKp * ℓ₂) * (((m : ℝ) + 1) * (C4 * Q ^ e4 *
        (((n : ℝ) + 1) * Xg * W ^ n / Nl)) * lam ^ m)) * Lr ^ n)) := by
  set TB : ℝ := 2 ^ n * (2 ^ m * (KKp * ℓ₂) * (((m : ℝ) + 1) * (C4 * Q ^ e4 *
    (((n : ℝ) + 1) * Xg * W ^ n / Nl)) * lam ^ m)) * Lr ^ n with hTB
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hΛlam
  have hp := Layer.timeRows_rowTh_taylor_aux_prodT hab U T hUs hTs ℓ₂ ℓ₂⁻¹ hΛ1
    (fun b' ↦ (KKp * ℓ₂) * L ^ b') (fun b' ↦ by positivity) n m t ht hUsupp
    (fun b' hb v _ y hy ↦ hTb b' (hb.trans hnj) v y hy)
  refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
  have hIn : ∀ a' ≤ n, ∑ i' ∈ Finset.range (m + 1),
      Analysis.cn i' (fun x ↦ iteratedDerivWithin a' (fun s' ↦ U s' x) (Icc a b) t) *
        ℓ₂⁻¹ ^ (m - i') ≤
      ((m : ℝ) + 1) * (C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a' / Nl)) * lam ^ m := by
    intro a' ha
    have hZ0 : 0 ≤ C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a' / Nl) := by positivity
    refine Layer.timeRows_rowTh_taylor_aux_innerSum _ _ lam ℓ₂⁻¹ m hZ0 (by positivity) hΛlam
        fun i' hi' ↦ ?_
    have hb := hrows a' ha i' hi'
    have hpc0 : 0 ≤ Layer.phaseConv Gω Y a' t := by
      unfold Layer.phaseConv
      exact Finset.sum_nonneg fun b' _ ↦ mul_nonneg (hG0 b') (pow_nonneg hY0 _)
    have h1 : Analysis.cn i' (fun x ↦ iteratedDerivWithin a' (fun s' ↦ U s' x) (Icc a b) t) ≤
        C4 * Q ^ e4 * (Layer.phaseConv Gω Y a' t / Nl * lam ^ i') :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hb
    refine h1.trans ?_
    have h2 : Layer.phaseConv Gω Y a' t / Nl ≤ ((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a' / Nl :=
      div_le_div_of_nonneg_right (hPC a' ha) hNl.le
    calc C4 * Q ^ e4 * (Layer.phaseConv Gω Y a' t / Nl * lam ^ i')
        = C4 * Q ^ e4 * (Layer.phaseConv Gω Y a' t / Nl) * lam ^ i' := by ring
      _ ≤ C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a' / Nl) * lam ^ i' := by gcongr
  have hTBa : ∀ a' ∈ Finset.range (n + 1),
      (n.choose a' : ℝ) * (2 ^ m * ((KKp * ℓ₂) * L ^ (n - a')) *
      ∑ i' ∈ Finset.range (m + 1),
        Analysis.cn i' (fun x ↦ iteratedDerivWithin a' (fun s' ↦ U s' x) (Icc a b) t) * ℓ₂⁻¹ ^
          (m - i')) ≤ TB := by
    intro a' ha
    have ha' : a' ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hch : (n.choose a' : ℝ) ≤ 2 ^ n := by
      have h := Nat.choose_le_two_pow n a'
      exact_mod_cast h
    have hLL : L ^ (n - a') * Lr ^ a' ≤ Lr ^ n := by
      calc L ^ (n - a') * Lr ^ a' ≤ Lr ^ (n - a') * Lr ^ a' :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hLL' _) (pow_nonneg hL'0 _)
        _ = Lr ^ n := by rw [← pow_add, Nat.sub_add_cancel ha']
    calc (n.choose a' : ℝ) * (2 ^ m * ((KKp * ℓ₂) * L ^ (n - a')) *
          ∑ i' ∈ Finset.range (m + 1),
            Analysis.cn i' (fun x ↦ iteratedDerivWithin a' (fun s' ↦ U s' x) (Icc a b) t) *
              ℓ₂⁻¹ ^ (m - i'))
        ≤ (n.choose a' : ℝ) * (2 ^ m * ((KKp * ℓ₂) * L ^ (n - a')) *
          (((m : ℝ) + 1) * (C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a' / Nl)) *
            lam ^ m)) := by
          gcongr
          exact hIn a' ha'
      _ = (n.choose a' : ℝ) * (2 ^ m * (KKp * ℓ₂) * (((m : ℝ) + 1) * (C4 * Q ^ e4 *
          (((n : ℝ) + 1) * Xg * W ^ n / Nl)) * lam ^ m)) * (L ^ (n - a') * Lr ^ a') := by ring
      _ ≤ TB := by
          rw [hTB]; gcongr
  calc ∑ a' ∈ Finset.range (n + 1), (n.choose a' : ℝ) * (2 ^ m * ((KKp * ℓ₂) * L ^ (n - a')) *
        ∑ i' ∈ Finset.range (m + 1),
          Analysis.cn i' (fun x ↦ iteratedDerivWithin a' (fun s' ↦ U s' x) (Icc a b) t) *
            ℓ₂⁻¹ ^ (m - i'))
      ≤ ∑ _ ∈ Finset.range (n + 1), TB := Finset.sum_le_sum hTBa
    _ = ((n : ℝ) + 1) * TB := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 800000 in
-- 235510 heartbeats: 26 `positivity`, 19 `linarith`, 5 `omega`; 461-line proof, 14-line statement
/-- Time row G3: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the Taylor source of piece `j` satisfies the swirl time
row with exponent `-2β`. -/
theorem trow_G3 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .G3 (-(2 * p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m n j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N5, hN5⟩ := envTimeRows_of_envTimeBound_ring g β Cg
  obtain ⟨cX, hcX1, NX, hNX⟩ := timeRows_X_node_ring g β Cg
  obtain ⟨N7, hN7⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨N8, hN8⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by positivity)
  refine ⟨max N5 (max NX (max N7 N8)), fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨C4, hC4, e4, h4⟩ := trow_G3_s_cyl_1_aux_vMcoef g n (m + 2 * Mβ + 3)
  set KT : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKT
  set c₁ : ℝ := max C₀ 1 with hc₁
  set Cf : ℝ := ((m + 2 * Mβ + 3 + 1 : ℕ) : ℝ) * c₁ with hCf
  set rg : ℝ := Layer.rowG cX n with hrg
  set A₀ : ℝ := 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ n * 2 ^ m * KT * ((m : ℝ) + 1) * C4 * (3 + rg) ^ e4 *
      2 ^ n * Cf with hA₀
  set E : ℕ := Mβ + 2 * e4 + n + 3 with hEdef
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁1
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hrg1 : 1 ≤ rg := by rw [hrg]; unfold Layer.rowG; exact one_le_pow₀ hcX1
  have hrg0 : 0 ≤ rg := zero_le_one.trans hrg1
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  clear_value KT c₁ Cf A₀ E
  refine ⟨A₀ + |Cg| * E + Cf + |Cg|, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL hnj bbar hbbar hB hjM hE' l s
  have hpN5 : N5 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpNX : NX ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN7 : N7 ≤ p.N :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hpN
  have hpN8 : N8 ≤ p.N :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hH.gauge
  have hwf := hH.wf
  have hτ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hτ
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := hG.Aflat.1.trans hG.Aflat.2
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hP1 := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hσ, hσ1⟩ := row_G1_aux_sigma p hG hlog1
  have hLL' : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ)
  have hL'1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLL'
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by linarith
  have hM1 : 1 ≤ p.M := by linarith
  have hP : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hγ1 : 1 ≤ p.gammaStar := (hP B.tIn htIn).one_le_γ
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCX0 : 0 < K.CX := (hP B.tIn htIn).CX_pos
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hell0 : 0 < p.ell := p.ell_pos
  have hlam1 : (1 : ℝ) ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hlam0 : (0 : ℝ) ≤ p.N ^ (2 * p.β) := by linarith
  have hglam : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
    have h := hN7 p.N hpN7
    rw [one_mul, ← hpβ] at h
    exact h
  have hℓinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold Layer.LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hℓ2le : 2 * (p.gammaStar * p.ell) ≤ 1 := by
    have h := hN8 p.N hpN8
    rw [← hpβ] at h
    have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hγg
    have h2 : 2 * p.gammaStar ≤ p.N ^ (2 * p.β) := le_trans (by linarith) h
    calc 2 * (p.gammaStar * p.ell) = (2 * p.gammaStar) * p.ell := by ring
      _ ≤ p.N ^ (2 * p.β) * p.ell := mul_le_mul_of_nonneg_right h2 hell0.le
      _ = 1 := by rw [← hℓinv, inv_mul_cancel₀ hell0.ne']
  have hℓ2pos : 0 < 2 * (p.gammaStar * p.ell) := by positivity
  have hΛ1 : 1 ≤ (2 * (p.gammaStar * p.ell))⁻¹ := (one_le_inv₀ hℓ2pos).mpr hℓ2le
  have hΛlam : (2 * (p.gammaStar * p.ell))⁻¹ ≤ p.N ^ (2 * p.β) := by
    rw [← hℓinv]
    refine inv_anti₀ hell0 ?_
    have : p.ell * 1 ≤ p.ell * (2 * p.gammaStar) := mul_le_mul_of_nonneg_left (by linarith) hell0.le
    linarith
  have hZi : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  obtain ⟨ρ', hρ', hseed⟩ := seedSupp_closedBall_ring Pr p R K Nprev Cg hH
  have hsupp : ∀ (l' : ℕ) (q : Fin 2), ∀ t' ∈ Icc B.tIn B.τ,
      tsupport (((pieces Pr p R Nprev) j).th.g l' q t') ⊆ Metric.closedBall 0 ρ' ∧
        tsupport (((pieces Pr p R Nprev) j).om.g l' q t') ⊆ Metric.closedBall 0 ρ' := by
    intro l' q t' ht'
    obtain ⟨h1, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t' ht'
    exact ⟨(h1 j hj l' q).1.trans (hseed t' ht'), (h1 j hj l' q).2.1.trans (hseed t' ht')⟩
  have hZsm : ∀ (l' : ℕ) (q : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) (((pieces Pr p R Nprev) j).th.g l' q) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (((pieces Pr p R Nprev) j).om.g l' q) := fun l' q ↦
    ⟨(piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH j hj l' q).1,
      (piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH j hj l' q).2.1⟩
  have hTT := fun d : Fin 2 ↦
      trow_G3_s_cyl_1_aux_gradThT p hwf hBT.planar hM1 d (2 * (p.gammaStar * p.ell)) hℓ2pos hℓ2le
  have henv0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R j t' := fun t' ht' ↦ by
    unfold envScale
    have := (hA t' ht').1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hrhs0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ (A₀ + |Cg| * E + Cf + |Cg|) * Real.log p.N ^
      (A₀ + |Cg| * E + Cf + |Cg|) * B.sigma κ *
      (L + bbar * B.sigma κ) ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^
        (-(2 * p.β)) := by
    intro t ht
    have := henv0 t ht
    have : 0 ≤ Layer.lamPow p (m + n) := (Layer.lamPow_pos p (m + n)).le
    have : 0 < Real.log p.N ^ (A₀ + |Cg| * E + Cf + |Cg|) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
    have := abs_nonneg Cg
    positivity
  set U : Fin 2 → ℝ → R2 → ℝ :=
    fun d ↦ (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l s with hU
  set T : Fin 2 → ℝ → R2 → ℝ := fun d s' x ↦ pd d (B.PMTh p.M s') x - pd d (B.PMTh 1 s') x with hT
  have hcoefdef : ∀ (s' : ℝ) (x : R2),
      (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x =
      (if l ≤ (pieceFam Pr p R Nprev j j).om.L then T 0 s' x * U 0 s' x else 0) +
      (if l ≤ (pieceFam Pr p R Nprev j j).om.L then T 1 s' x * U 1 s' x else 0) := by
    intro s' x; rfl
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
        (Icc B.tIn B.τ) t) ≤
      trowRhsTh p κ B R (A₀ + |Cg| * E + Cf + |Cg|) (L + bbar * B.sigma κ) j n m t (-(2 * p.β))
  have hU0 : ∀ (d : Fin 2) (s' : ℝ), (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g
      0 s s' = fun _ ↦ 0 :=
    fun d s' ↦ piece_bands_ring_s_cyl_8_aux_vM0 g B.xc p.M R.X p.N _ d s s'
  have hzeroCase : (∀ (s' : ℝ) (x : R2),
      (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x = 0) →
      Layer.EnvSmooth (Icc B.tIn B.τ)
        ((Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s) ∧
      ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
          (Icc B.tIn B.τ) t) ≤
        trowRhsTh p κ B R (A₀ + |Cg| * E + Cf + |Cg|) (L + bbar * B.sigma κ) j n m t
          (-(2 * p.β)) := by
    intro hz
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ)
      have :
          (fun z : ℝ × R2 ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2) =
          fun _ ↦ (0 : ℝ) := funext fun z ↦ hz z.1 z.2
      rw [this]; exact contDiffOn_const
    · have hfun : (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
            (Icc B.tIn B.τ) t) =
          fun _ ↦ (0 : ℝ) := by
        funext x
        have : (fun s' ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x) =
            fun _ ↦ (0 : ℝ) :=
          funext fun s' ↦ hz s' x
        rw [this]; simp
      rw [hfun]
      exact Analysis.cnorm_zero_le m _ (hrhs0 t ht)
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · refine hzeroCase fun s' x ↦ ?_
    rw [hcoefdef]
    have e0 : U 0 s' x = 0 := by
      change (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g 0 s s' x = 0
      rw [hU0 0 s']
    have e1 : U 1 s' x = 0 := by
      change (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g 0 s s' x = 0
      rw [hU0 1 s']
    rw [e0, e1]; simp
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  swap
  · refine hzeroCase fun s' x ↦ ?_
    rw [hcoefdef, ite_eq_right hlL, ite_eq_right hlL, add_zero]
  have e : ∀ x, (fun s' ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x) =
      fun s' ↦ U 0 s' x * T 0 s' x + U 1 s' x * T 1 s' x := by
    intro x; funext s'
    rw [hcoefdef, ite_eq_left hlL, ite_eq_left hlL]; ring
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hXn := hNX p hpβ hpNX R K Nprev hH hA jt L hBT (p.gauge Cg ^ 2) hMX
  have hCTR := hXn.1
  set Ξ₀ : ℝ := rg * p.gauge Cg ^ 2 with hΞ₀
  set Θr : ℝ := L + K.P ^ 2 with hΘr
  have hΘ1 : 1 ≤ Θr := by rw [hΘr]; exact le_add_of_le_of_nonneg hL1 (sq_nonneg _)
  have hΞ₀1 : 1 ≤ Ξ₀ := by rw [hΞ₀]; exact one_le_mul_of_one_le_of_one_le hrg1 (one_le_pow₀ hg1)
  have hPTR : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n Ξ₀ K.P Θr := by
    refine ⟨hCTR.1, hΞ₀1, hP1, hΘ1, fun a _ han t' ht' w y hy ↦ ?_⟩
    have hy' : y ∈ Metric.ball (0 : R2) (2 * p.gammaStar * p.ell) := by rwa [mul_assoc]
    have hb := hCTR.2 a (by omega) w.length t' ht'
    have hnn : 0 ≤ Layer.rowG cX a * (L + K.P ^ 2) ^ a * K.P ^ (w.length - 1) * p.gauge Cg ^ 2 := by
      have : 0 ≤ Layer.rowG cX a := by unfold Layer.rowG; positivity
      positivity
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hnn hb w le_rfl y hy'
    refine hpt.trans ?_
    have hra : Layer.rowG cX a ≤ rg := by rw [hrg]; exact Layer.timeRows_ampGen_aux_rowG_le hcX1 han
    have h0 : 0 ≤ (L + K.P ^ 2) ^ a * K.P ^ (w.length - 1) * p.gauge Cg ^ 2 := by positivity
    calc Layer.rowG cX a * (L + K.P ^ 2) ^ a * K.P ^ (w.length - 1) * p.gauge Cg ^ 2
        = Layer.rowG cX a * ((L + K.P ^ 2) ^ a * K.P ^ (w.length - 1) * p.gauge Cg ^ 2) := by ring
      _ ≤ rg * ((L + K.P ^ 2) ^ a * K.P ^ (w.length - 1) * p.gauge Cg ^ 2) :=
        mul_le_mul_of_nonneg_right hra h0
      _ = Ξ₀ * K.P ^ (w.length - 1) * Θr ^ a := by rw [hΞ₀, hΘr]; ring
  have hxcr : ∀ a, 1 ≤ a → a ≤ n → ∀ t' ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a B.xc (Icc B.tIn B.τ) t'‖ ≤ K.P * Θr ^ a := by
    intro a ha1 han t' ht'
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h := hBT.dtXc a' (by omega) t' ht'
    refine h.trans ?_
    have hLΘ : L ≤ Θr := by rw [hΘr]; exact le_add_of_nonneg_right (sq_nonneg _)
    calc K.P * L ^ a' ≤ K.P * Θr ^ a' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLΘ _) hP0
      _ ≤ K.P * Θr ^ (a' + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ1 (by omega)) hP0
  have hKPlam : K.P ≤ p.N ^ (2 * p.β) := hPg.trans hglam
  have hr0lam : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hH.r0_gauge.2.trans hglam
  set ℓ₂ : ℝ := 2 * (p.gammaStar * p.ell) with hℓ₂
  set KKp : ℝ := ((p.M : ℝ) + 1) ^ 2 *
    (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
      ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) with hKKp
  have hKKp0 : 0 ≤ KKp := by rw [hKKp]; positivity
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  set Q : ℝ := p.gammaStar + K.CX + Ξ₀ + K.P with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set W : ℝ := 2 * p.gauge Cg with hW
  obtain ⟨Gω, hGω⟩ : ∃ Gω : ℕ → ℝ → ℝ, Gω = fun n' t' ↦ B.nu κ p.N * l *
      ((∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (n' + k')) *
        Real.log p.N ^ (∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1),
          (fun _ ↦ c₁) (n' + k')) * Lr ^ n' *
        envScale p R j t' * Layer.lamPow p n') := ⟨_, rfl⟩
  have hETB : ∀ n' ≤ n, ∀ k' ≤ m + 2 * Mβ + 3, ∀ t' ∈ Icc B.tIn B.τ,
      EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ c₁) Lr j n' k' t' := by
    intro n' hn' k' hk' t' ht'
    rw [hc₁]
    exact trow_G3_s_cyl_1_aux_etbMono p R _ C₀ _ j n' k' t' hlog1 hL'0 (henv0 t' ht') hν0
      (hE' j hj le_rfl n' hn' k' (by rw [hpM]; exact hk') t' ht')
  have hEnv : ∀ q : Fin 2, Layer.EnvTimeRows (Icc B.tIn B.τ) (((pieces Pr p R Nprev) j).om.g l q)
      (p.gammaStar * p.ell)
      Gω lam (p.N * l) n (m + 2 * Mβ + 3) := fun q ↦ by
    rw [hGω]
    exact (hN5 p hpβ hpN5 R K Nprev hH hA (pieces Pr p R Nprev) (fun _ ↦ c₁) Lr j n
      (m + 2 * Mβ + 3) hj (fun _ ↦ hc₁0) hL'0 (hZsm) ρ' hρ' hsupp hETB l hl1 q).2
  have h4' := fun d : Fin 2 ↦
      h4 hτ B.xc hwf.node_ok hwf.smoothxc R.X p.M p.gammaStar K.CX
      (p.gammaStar * p.ell) Ξ₀ K.P Θr K.P
    hP hPTR hP1 hxcr p.N hN1' l hl1 ((pieces Pr p R Nprev) j).om Gω lam hEnv hKPlam hr0lam d s
  have hUeq : ∀ d : Fin 2, U d = (vMpres g B.xc p.M R.X p.N ((pieces Pr p R Nprev) j).om d).g l s :=
    fun d ↦ rfl
  have hUs : ∀ d, Layer.EnvSmooth (Icc B.tIn B.τ) (U d) := fun d ↦ by rw [hUeq d]; exact (h4' d).1
  have hTs : ∀ d, Layer.EnvSmooth (Icc B.tIn B.τ) (T d) := fun d ↦ (hTT d).1
  have hUT : ∀ d, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦ U d s' x * T d s' x) :=
    fun d ↦ (hUs d).mul (hTs d)
  refine ⟨?_, fun t ht ↦ ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ)
    have :
        (fun z : ℝ × R2 ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2) =
        fun z ↦ U 0 z.1 z.2 * T 0 z.1 z.2 + U 1 z.1 z.2 * T 1 z.1 z.2 :=
      funext fun z ↦ congrFun (e z.2) z.1
    rw [this]; exact (hUT 0).add (hUT 1)
  have esplit : (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
        (Icc B.tIn B.τ) t) = fun x ↦
      iteratedDerivWithin n (fun s' ↦ U 0 s' x * T 0 s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ U 1 s' x * T 1 s' x) (Icc B.tIn B.τ) t := by
    funext x
    rw [e x]
    exact iteratedDerivWithin_add ht hUq
        (((Layer.timeRows_mul_fun_aux_tslice hτ _ (hUT 0) x) t ht).of_le (hle n))
      (((Layer.timeRows_mul_fun_aux_tslice hτ _ (hUT 1) x) t ht).of_le (hle n))
  change Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46r.FtG_taylor B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
        (Icc B.tIn B.τ) t) ≤
    ENNReal.ofReal ((A₀ + |Cg| * E + Cf + |Cg|) * Real.log p.N ^
      (A₀ + |Cg| * E + Cf + |Cg|) * B.sigma κ *
      (L + bbar * B.sigma κ) ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β)))
  rw [esplit]
  have hUz : ∀ (d : Fin 2), ∀ s' ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) ρ',
      U d s' x = 0 := by
    intro d s' hs' x hx
    rw [hUeq d]
    exact (h4' d).2.1 s' hs' x (fun h ↦ hx ((hsupp l 0 s' hs').2 h)) (fun h ↦
        hx ((hsupp l 1 s' hs').2 h))
  have hUsupp : ∀ (d : Fin 2), ∀ a ≤ n,
      tsupport (fun x ↦ iteratedDerivWithin a (fun s' ↦ U d s' x) (Icc B.tIn B.τ) t) ⊆
      Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) := by
    intro d a _
    refine (closure_minimal (t := Metric.closedBall (0 : R2) ρ') (fun x hx ↦ ?_)
      Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
    by_contra hx'
    refine hx ?_
    have heq : Set.EqOn (fun s' ↦ U d s' x) (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) :=
      fun s' hs' ↦ hUz d s' hs' x hx'
    change iteratedDerivWithin a (fun s' ↦ U d s' x) (Icc B.tIn B.τ) t = 0
    rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const]; simp
  have hW1 : 1 ≤ W := by rw [hW]; linarith only [hg1]
  have hYW : K.P * Θr ≤ W * Lr := by
    rw [hΘr, hW, hLr]
    have h1 : L + K.P ^ 2 ≤ 2 * (L + bbar * B.sigma κ) := by linarith only [hBT.planar.P2_le, hLL']
    have h2 : K.P * (L + K.P ^ 2) ≤ p.gauge Cg * (2 * (L + bbar * B.sigma κ)) :=
      mul_le_mul hPg h1 (by positivity) hg0
    linarith only [h2]
  have hY0 : 0 ≤ K.P * Θr := by positivity
  obtain ⟨Xg, hXg⟩ : ∃ Xg : ℝ, Xg =
      B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R j t * Layer.lamPow p n) := ⟨_, rfl⟩
  have hXg0 : 0 ≤ Xg := by
    rw [hXg]; have := henv0 t ht; have := Real.rpow_nonneg hlog0 Cf
    have : 0 ≤ Layer.lamPow p n := Real.rpow_nonneg hNpos.le _
    positivity
  have hG0 : ∀ b, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ Gω b t' := by
    intro b t' ht'
    rw [hGω]
    beta_reduce
    have hs : 0 ≤ (∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k')) :=
      Finset.sum_nonneg fun _ _ ↦ hc₁0
    have := henv0 t' ht'
    have := Real.rpow_nonneg hlog0 (∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k'))
    have : 0 ≤ Layer.lamPow p b := Real.rpow_nonneg hNpos.le _
    positivity
  have hGle : ∀ b ≤ n, Gω b t ≤ Xg * Lr ^ b := by
    intro b hb
    have hsum : (∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k')) = Cf := by cas
    have hlp : Layer.lamPow p b ≤ Layer.lamPow p n := by
      unfold Layer.lamPow
      exact Real.rpow_le_rpow_of_exponent_le hN1' (by have := p.β_pos; gcongr)
    rw [hGω, hXg]
    beta_reduce
    rw [hsum]
    have h0 : 0 ≤ B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R j t) * Lr ^ b := by
      have := henv0 t ht; have := Real.rpow_nonneg hlog0 Cf; positivity
    calc B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * Lr ^ b * envScale p R j t * Layer.lamPow p b)
        = (B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R j t) * Lr ^ b) *
          Layer.lamPow p b := by ring
      _ ≤ (B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R j t) * Lr ^ b) *
          Layer.lamPow p n :=
          mul_le_mul_of_nonneg_left hlp h0
      _ = _ := by ring
  have hPC : ∀ a ≤ n, Layer.phaseConv Gω (K.P * Θr) a t ≤ ((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a := by
    intro a ha
    have h := Layer.timeRows_rowTh_taylor_aux_phaseConv Gω Xg Lr W (K.P * Θr) a t hXg0
        hL'1 hW1 hY0 hYW
      (fun b hb ↦ hGle b (hb.trans ha))
    refine h.trans ?_
    have h1 : ((a : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ ha
    have h2 : W ^ a ≤ W ^ n := pow_le_pow_right₀ hW1 ha
    gcongr
  set TB : ℝ := 2 ^ n * (2 ^ m * (KKp * ℓ₂) * (((m : ℝ) + 1) * (C4 * Q ^ e4 *
    (((n : ℝ) + 1) * Xg * W ^ n / (p.N * l))) * lam ^ m)) * Lr ^ n with hTB
  have hNl : 0 < p.N * l := by positivity
  have hterm : ∀ d : Fin 2,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ U d s' x * T d s' x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (((n : ℝ) + 1) * TB) := by
    intro d
    rw [hTB]
    exact trow_G3_s_cyl_1_aux_term hτ (U d) (T d) (hUs d) (hTs d) ℓ₂ KKp L Lr lam C4 Q Xg W
        (K.P * Θr) (p.N * l) e4 n m jt hnj
      Gω t ht hℓ2pos hΛ1 hΛlam hKKp0 hL0 hLL' hL'0 hC4 hQ0 hXg0 hW1 hY0 hNl
        (fun b' ↦ hG0 b' t ht) (hUsupp d)
      (fun b' hb v y hy ↦ (hTT d).2 b' hb t ht v y hy) hPC
      (fun a' ha i' hi' ↦ by
        have hb := (h4' d).2.2 a' ha t ht i' (by rw [hpM]; omega); rw [← hUeq d] at hb; exact hb)
  have hTB0 : 0 ≤ ((n : ℝ) + 1) * TB := by
    rw [hTB]; have : 0 ≤ W := zero_le_one.trans hW1
    have : 0 ≤ Lr := hL'0
    have : 0 ≤ lam := hlam0
    positivity
  have hxs := fun d : Fin 2 ↦ Layer.timeRows_mul_fun_aux_xsmooth hτ _ (hUT d) n t ht
  refine (Layer.cnorm_add_le_ofReal (hxs 0) (hxs 1) hTB0 hTB0 (hterm 0) (hterm 1)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hνN : B.nu κ p.N / p.N ≤ p.gauge Cg := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by
      unfold Layer.Background.nu; exact mul_div_cancel_left₀ _ hN0
    rw [eν]
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
      _ ≤ p.gauge Cg := (Real.sqrt_le_left hg0).mpr (le_self_pow₀ hg1 two_ne_zero)
  have hν0' : 0 ≤ B.nu κ p.N / p.N := by positivity
  have hN2 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hls : ℓ₂ ≤ 2 * p.gauge Cg * p.N ^ (-(2 * p.β)) := by
    rw [hℓ₂]; unfold Layer.LayerParams.ell
    calc 2 * (p.gammaStar * p.N ^ (-(2 * p.β))) ≤ 2 * (p.gauge Cg * p.N ^ (-(2 * p.β))) := by gcongr
      _ = _ := by ring
  have hgpow : p.gauge Cg ^ E ≤ Real.log p.N ^ (|Cg| * E) := by
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
        (mul_le_mul_of_nonneg_right (le_abs_self Cg) (Nat.cast_nonneg E))
  have hlamkn : lam ^ m * Layer.lamPow p n = Layer.lamPow p (m + n) := by
    rw [hlam, Layer.lamPow, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  have hKKpe : KKp = KT * K.P ^ (Mβ + 1) := by rw [hKKp, hKT, hpM]; ring
  have hXgN : ((n : ℝ) + 1) * Xg * W ^ n / (p.N * l) =
      ((n : ℝ) + 1) * ((B.nu κ p.N / p.N) *
        (Cf * Real.log p.N ^ Cf * envScale p R j t * Layer.lamPow p n)) *
        (2 * p.gauge Cg) ^ n := by
    rw [hXg, hW]; field_simp
  have hid : ((n : ℝ) + 1) * TB + ((n : ℝ) + 1) * TB =
      2 *
        (((n : ℝ) + 1) * (2 ^ n *
          (2 ^ m * (KT * K.P ^ (Mβ + 1) * ℓ₂) * (((m : ℝ) + 1) * (C4 * Q ^ e4 *
        (((n : ℝ) + 1) * ((B.nu κ p.N / p.N) *
          (Cf * Real.log p.N ^ Cf * envScale p R j t * Layer.lamPow p n)) *
        (2 * p.gauge Cg) ^ n)) * lam ^ m)) * Lr ^ n)) := by
    rw [hTB, hXgN, hKKpe]; ring
  rw [hid, hQ, hΞ₀]
  have hfold := trow_G3_s_cyl_1_aux_fold n m Mβ e4 E KT C4 rg Cf Cg (p.gauge Cg) K.P
      p.gammaStar K.CX
    (B.nu κ p.N / p.N) ℓ₂ (p.N ^ (-(2 * p.β))) (Real.log p.N) Lr (envScale p R j t) (lam ^ m)
      (Layer.lamPow p n)
    (Layer.lamPow p (m + n)) A₀ hKT0 hC4 hrg1 hCf0 hg1 hP0 hPg hγ0 hγg hCX0.le hCXg hν0' hνN
      (by rw [hℓ₂]; positivity) hls hN2 hlog1
    hgpow hlamkn (pow_nonneg hlam0 m) (Real.rpow_nonneg hNpos.le _) (henv0 t ht) hL'0 hA₀ hEdef
  refine hfold.trans ?_
  set C₁ := A₀ + |Cg| * E + Cf with hC₁def
  have hC10 : 0 ≤ C₁ := by rw [hC₁def]; positivity
  set Lg := Real.log p.N with hLgdef
  have hLgpos : 0 < Lg := by rw [hLgdef]; exact lt_of_lt_of_le one_pos hlog1
  have hrest : 0 ≤ Lr ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β)) := by
    have := henv0 t ht; have : 0 ≤ Layer.lamPow p (m + n) := Real.rpow_nonneg hNpos.le _
    have : 0 ≤ Lr := hL'0
    positivity
  have hLC : C₁ * Lg ^ C₁ * (B.sigma κ * Lg ^ (Cg / 2)) ≤
      (C₁ + |Cg|) * Lg ^ (C₁ + |Cg|) * B.sigma κ := by
    have h1 : Lg ^ C₁ * Lg ^ (Cg / 2) = Lg ^ (C₁ + Cg / 2) := by rw [← Real.rpow_add hLgpos]
    have h2 : Lg ^ (C₁ + Cg / 2) ≤ Lg ^ (C₁ + |Cg|) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith only [le_abs_self Cg, abs_nonneg Cg])
    have h3 : C₁ ≤ C₁ + |Cg| := by linarith only [abs_nonneg Cg]
    calc C₁ * Lg ^ C₁ * (B.sigma κ * Lg ^ (Cg / 2)) =
          C₁ * (Lg ^ C₁ * Lg ^ (Cg / 2)) * B.sigma κ := by ring
      _ = C₁ * Lg ^ (C₁ + Cg / 2) * B.sigma κ := by rw [h1]
      _ ≤ (C₁ + |Cg|) * Lg ^ (C₁ + |Cg|) * B.sigma κ := by
          apply mul_le_mul_of_nonneg_right _ hσ
          exact mul_le_mul h3 h2 (Real.rpow_nonneg hLgpos.le _)
              (by linarith only [hC10, abs_nonneg Cg])
  calc C₁ * Lg ^ C₁ * Lr ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β))
      = (C₁ * Lg ^ C₁) * (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β))) *
        1 := by ring
    _ ≤ (C₁ * Lg ^ C₁) * (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β))) *
          (B.sigma κ * Lg ^ (Cg / 2)) :=
        mul_le_mul_of_nonneg_left hσ1
          (mul_nonneg (mul_nonneg hC10 (Real.rpow_nonneg hLgpos.le _)) hrest)
    _ = (C₁ * Lg ^ C₁ * (B.sigma κ * Lg ^ (Cg / 2))) *
        (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β))) := by
        ring
    _ ≤ ((C₁ + |Cg|) * Lg ^ (C₁ + |Cg|) * B.sigma κ) *
          (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β))) :=
            mul_le_mul_of_nonneg_right hLC hrest
    _ = (C₁ + |Cg|) * Real.log p.N ^ (C₁ + |Cg|) * B.sigma κ * Lr ^ n * envScale p R j t *
          Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β)) := by rw [hLgdef]; ring

end Layer
end Ring
end EulerBlowup
