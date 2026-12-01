/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.NodesB.ErrorRows.Products

public import EulerBlowup.Layer.TimeRates.NodeForceG
import CAS.CEGA

/-!
# Node rows of the terms of the vorticity force

Node time rows of each row of the vorticity force of a piece, from those of the background Taylor
polynomials and of the swirl and vorticity envelopes: the transport row O1
(`nodeRowsFt_O_ring_auxO1`), rows O3 and O4, the stretching row O5, the buoyancy row O9, the nodal
pumping rows O10 and O11, and the quadratic rows O12, O13 and O14. Node row bounds
`a Λ ^ m rowG c j R ^ j` are monotone in their parameters, and the combined constant is at most
`12 J E Nt` (`nodeRowsFt_O_ring_aux_abs`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {g : RingGeom}

/-- Node time rows of row O10, the nodal pumping term, from those of `-g_z` and of the swirl
envelopes. -/
theorem nodeRowsFt_O_ring_auxO10 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    (hl : l ≤ (Z j).th.L) {jm mt : ℕ} {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {aG : ℝ} (haG : 0 ≤ aG)
    {ΛZ ΛG Λ RZ RG Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛG : 0 ≤ ΛG) (hΛG' : ΛG ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRG : 0 ≤ RG) (hRG' : RG ≤ Rr)
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z j).th.g l' q') jm mt (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hG : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ -B.gz t) jm mt (fun n m _ ↦
      aG * ΛG ^ m * (Layer.rowG c n * RG ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_gzNodal B R N Z j).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aG * aZ t)) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
  Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haG) haZ hΛG hΛG' hΛZ hΛZ' hRG hRG' hRZ
    hRZ' hG (hZ l s hl)

/-- Node time rows of row O11, from those of `-(P_M g_z - g_z)` and of the swirl envelopes. -/
theorem nodeRowsFt_O_ring_auxO11 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    (hl : l ≤ (Z j).th.L) {jm mt : ℕ} {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {aG : ℝ} (haG : 0 ≤ aG)
    {ΛZ ΛG Λ RZ RG Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛG : 0 ≤ ΛG) (hΛG' : ΛG ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRG : 0 ≤ RG) (hRG' : RG ≤ Rr)
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z j).th.g l' q') jm mt (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hG : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ -(B.PMgz M t x - B.gz t)) jm mt
      (fun n m _ ↦ aG * ΛG ^ m * (Layer.rowG c n * RG ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_gzTaylor B R N Z j).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aG * aZ t)) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
  Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haG) haZ hΛG hΛG' hΛZ hΛZ' hRG hRG' hRZ
    hRZ' hG (hZ l s hl)

/-- Node time rows of row O5, from those of the stretching coefficient and of the vorticity
envelopes. -/
theorem nodeRowsFt_O_ring_auxO5 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    (hl : l ≤ (Z j).om.L) {jm mt : ℕ} {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {aV : ℝ} (haV : 0 ≤ aV)
    {ΛZ ΛV Λ RZ RV Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛV : 0 ≤ ΛV) (hΛV' : ΛV ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRV : 0 ≤ RV) (hRV' : RV ≤ Rr)
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z j).om.g l' q') jm mt (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hV : Layer.NodeTimeRows (Icc t₁ B.τ)
      (fun t x ↦ -(B.PMU M t x 1 * B.PMinvR M t x) - B.mu t * (B.PMrcOverR M t x - 1)) jm mt
      (fun n m _ ↦ aV * ΛV ^ m * (Layer.rowG c n * RV ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_stretchV B R N Z j).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aV * aZ t)) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
  Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haV) haZ hΛV hΛV' hΛZ hΛZ' hRV hRV' hRZ hRZ'
    hV (Layer.nodeRows_omToTrig hab _ l s (hZ l 0 hl) (hZ l 1 hl))

/-- Node time rows of row O9, from those of the buoyancy Taylor polynomial and of the swirl
envelopes. -/
theorem nodeRowsFt_O_ring_auxO9 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    (hl : l ≤ (Z j).th.L) {jm mt : ℕ} {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {aK : ℝ} (haK : 0 ≤ aK)
    {ΛZ ΛK Λ RZ RK Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛK : 0 ≤ ΛK) (hΛK' : ΛK ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRK : 0 ≤ RK) (hRK' : RK ≤ Rr)
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z j).th.g l' q') jm (mt + 1) (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hK : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMkappa M t x) jm mt
      (fun n m _ ↦ aK * ΛK ^ m * (Layer.rowG c n * RK ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_torqueEnv B R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * (aK * (aZ t * ΛZ)))) * (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
  have hpd : ∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      pd 0 ((Z j).th.g l q t) x) jm mt
      (fun n m t ↦ (aZ t * ΛZ) * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)) := fun q ↦
    Layer.nodeRows_mono (Layer.nodeRows_pd hab (hZ l q hl) 0) le_rfl le_rfl fun n _ m _ t _ ↦
      le_of_eq (by ring)
  have hprod : ∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      (fun t x ↦ -(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aK * (aZ t * ΛZ))) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
        fun q ↦
    Layer.nodeRows_sum_aux_neg hab (Layer.nodeRows_shp_mul hab hc (fun _ ↦ haK) (fun t ↦
      mul_nonneg (haZ t) hΛZ)
      hΛK hΛK' hΛZ hΛZ' hRK hRK' hRZ hRZ' hK (hpd q))
  have hzero : Layer.NodeTimeRows (Icc t₁ B.τ) (fun _ _ ↦ (0 : ℝ)) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aK * (aZ t * ΛZ))) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
    Layer.nodeRows_zero_le _ (Layer.nodeRows_nonneg (hprod 0))
  have hq : ∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      (fun t x ↦ Layer.requad q (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aK * (aZ t * ΛZ))) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
    fun q ↦ Layer.nodeRows_requad hab q s (hprod q) hzero
  have hsum := Layer.nodeRows_sum_const hab (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hq q)
  change Layer.NodeTimeRows (Icc t₁ B.τ)
    (fun t x ↦ ∑ q : Fin 2, Layer.requad q
      (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 s) jm mt _
  have h2 : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by simp
  refine Layer.nodeRows_mono hsum le_rfl le_rfl fun n _ m _ t _ ↦ le_of_eq ?_
  rw [h2]
  ring

/-- Row bounds for `∑ q, requad q 0 (-(k * (Z_q * (N * l * X)))) s` from row bounds on `k`, on the
pieces of `Z` and on `X`. -/
theorem nodeTimeRows_sum_requad_neg_mul (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ t₂ : ℝ}
    (hab : t₁ < t₂) {c : ℝ}
    (hc : 2 ≤ c) (l : ℕ) (s : Fin 2)
    (hl : l ≤ (Z j).th.L) {jm mt : ℕ} {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {aK aX : ℝ}
    {ΛZ ΛK ΛX Λ RZ RK RX Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛK : 0 ≤ ΛK) (hΛK' : ΛK ≤ Λ)
    (hΛX : 0 ≤ ΛX) (hΛX' : ΛX ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRK : 0 ≤ RK) (hRK' : RK ≤ Rr) (hRX : 0 ≤ RX) (hRX' : RX ≤ Rr)
    {kf xf : ℝ → R2 → ℝ}
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).th.L →
      Layer.NodeTimeRows (Icc t₁ t₂) ((Z j).th.g l' q') jm mt (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hK : Layer.NodeTimeRows (Icc t₁ t₂) kf jm mt (fun n m _ ↦
      aK * ΛK ^ m * (Layer.rowG c n * RK ^ n)))
    (hX : Layer.NodeTimeRows (Icc t₁ t₂) xf jm mt (fun n m _ ↦
      aX * ΛX ^ m * (Layer.rowG c n * RX ^ n))) :
    Layer.NodeTimeRows (Icc t₁ t₂)
      (fun t x ↦ ∑ q : Fin 2, Layer.requad q 0
        (-(kf t x * ((Z j).th.g l q t x * (N * l * xf t x)))) s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * (aK * (3 * c ^ 6 * (aZ t * (|N * l| * aX)))))) *
        (2 * (2 * Λ)) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
  have hrow : 0 < Layer.rowG c 0 := by unfold Layer.rowG; positivity
  have haK : 0 ≤ aK := by
    have h := Layer.nodeRows_nonneg hK 0 (Nat.zero_le _) 0 (Nat.zero_le _) t₁
      (left_mem_Icc.2 hab.le)
    simp only [pow_zero, mul_one] at h
    exact nonneg_of_mul_nonneg_left h hrow
  have haX : 0 ≤ aX := by
    have h := Layer.nodeRows_nonneg hX 0 (Nat.zero_le _) 0 (Nat.zero_le _) t₁
      (left_mem_Icc.2 hab.le)
    simp only [pow_zero, mul_one] at h
    exact nonneg_of_mul_nonneg_left h hrow
  have hΛ0 : 0 ≤ Λ := hΛZ.trans hΛZ'
  have hR0 : 0 ≤ Rr := hRZ.trans hRZ'
  have hNX : Layer.NodeTimeRows (Icc t₁ t₂) (fun t x ↦ N * l * xf t x) jm mt
      (fun n m _ ↦ (|N * l| * aX) * ΛX ^ m * (Layer.rowG c n * RX ^ n)) :=
    Layer.nodeRows_mono (Layer.nodeRows_const_mul hab hX (N * l)) le_rfl le_rfl fun n _ m _ t _ ↦
      le_of_eq (by ring)
  have hin : ∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ t₂)
      (fun t x ↦ (Z j).th.g l q t x * (N * l * xf t x)) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aZ t * (|N * l| * aX))) * (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) :=
        fun q ↦
    Layer.nodeRows_shp_mul hab hc haZ (fun _ ↦ by positivity) hΛZ hΛZ' hΛX hΛX' hRZ hRZ' hRX hRX'
      (hZ l q hl) hNX
  have hout : ∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ t₂)
      (fun t x ↦ -(kf t x * ((Z j).th.g l q t x * (N * l * xf t x)))) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aK * (3 * c ^ 6 * (aZ t * (|N * l| * aX))))) * (2 * (2 * Λ)) ^ m *
        (Layer.rowG c n * Rr ^ n)) := fun q ↦
    Layer.nodeRows_sum_aux_neg hab (Layer.nodeRows_shp_mul hab hc (fun _ ↦ haK)
      (fun t ↦ by have := haZ t; positivity) hΛK (hΛK'.trans (by linarith)) (by positivity) le_rfl
      hRK hRK' hR0 le_rfl hK (hin q))
  have hzero : Layer.NodeTimeRows (Icc t₁ t₂) (fun _ _ ↦ (0 : ℝ)) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aK * (3 * c ^ 6 * (aZ t * (|N * l| * aX))))) * (2 * (2 * Λ)) ^ m *
        (Layer.rowG c n * Rr ^ n)) :=
    Layer.nodeRows_zero_le _ (Layer.nodeRows_nonneg (hout 0))
  have hq : ∀ q : Fin 2, Layer.NodeTimeRows (Icc t₁ t₂)
      (fun t x ↦ Layer.requad q 0 (-(kf t x * ((Z j).th.g l q t x * (N * l * xf t x)))) s)
      jm mt (fun n m t ↦ (3 * c ^ 6 * (aK * (3 * c ^ 6 * (aZ t * (|N * l| * aX))))) *
        (2 * (2 * Λ)) ^ m *
        (Layer.rowG c n * Rr ^ n)) :=
    fun q ↦ Layer.nodeRows_requad hab q s hzero (hout q)
  have hsum := Layer.nodeRows_sum_const hab (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hq q)
  have h2 : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by simp
  refine Layer.nodeRows_mono hsum le_rfl le_rfl fun n _ m _ t _ ↦ le_of_eq ?_
  rw [h2]
  ring

/-- Node time rows of row O1, from those of the velocity Taylor remainder and of the vorticity
envelopes. -/
theorem nodeRowsFt_O_ring_auxO1 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    (hl : l ≤ (Z j).om.L) {jm mt : ℕ} {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {aU : ℝ} (haU : 0 ≤ aU)
    {ΛZ ΛU Λ RZ RU Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛU : 0 ≤ ΛU) (hΛU' : ΛU ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRU : 0 ≤ RU) (hRU' : RU ≤ Rr)
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z j).om.g l' q') jm (mt + 1) (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hU : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      B.PMU M t x d - B.PMU 1 t x d) jm mt
      (fun n m _ ↦ aU * ΛU ^ m * (Layer.rowG c n * RU ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_transport B R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * (aU * (aZ t * ΛZ)))) * (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
  have hOT : ∀ s' : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.omToTrig (Z j).om).g l s') jm (mt + 1)
      (fun n m t ↦ aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)) := fun s' ↦
    Layer.nodeRows_omToTrig hab _ l s' (hZ l 0 hl) (hZ l 1 hl)
  have hgrad : ∀ d : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((Layer.presGradCoeff d (Layer.omToTrig (Z j).om)).g l s) jm mt
      (fun n m t ↦ (aZ t * ΛZ) * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)) := fun d ↦
    Layer.nodeRows_mono (Layer.nodeRows_presGradCoeff hab d _ l s (hOT s)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)
  have hterm : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x d - B.PMU 1 t x d)
        (Layer.presGradCoeff d (Layer.omToTrig (Z j).om))).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aU * (aZ t * ΛZ))) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
        fun d ↦
    Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haU) (fun t ↦ mul_nonneg (haZ t) hΛZ)
      hΛU hΛU' hΛZ hΛZ'
      hRU hRU' hRZ hRZ' (hU d) (hgrad d)
  exact Layer.nodeRows_mono (Layer.nodeRows_presAdd hab _ _ l s (hterm 0) (hterm 1)) le_rfl le_rfl
    fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node time rows of row O3, from those of `H`, of `-Ω_c / r_c` and of the frozen velocity. -/
theorem nodeRowsFt_O_ring_auxO3 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    {jm mt : ℕ} {aF : ℝ → ℝ} (haF : ∀ t, 0 ≤ aF t) {aH aO : ℝ} (haH : 0 ≤ aH) (haO : 0 ≤ aO)
    {ΛF ΛH Λ RF RH Rr : ℝ} (hΛF : 0 ≤ ΛF) (hΛF' : ΛF ≤ Λ) (hΛH : 0 ≤ ΛH) (hΛH' : ΛH ≤ Λ)
    (hRF : 0 ≤ RF) (hRF' : RF ≤ Rr) (hRH : 0 ≤ RH) (hRH' : RH ≤ Rr)
    (hfr : ∀ m s' : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.uFrPres (R.xi N) (Z j).om m).g l s') jm mt
      (fun n m' t ↦ aF t * ΛF ^ m' * (Layer.rowG c n * RF ^ n)))
    (hH : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.H t d) jm mt
      (fun n m _ ↦ aH * ΛH ^ m * (Layer.rowG c n * RH ^ n)))
    (hO : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ -(B.OmC t / B.rc t)) jm mt
      (fun n m _ ↦ aO * ΛH ^ m * (Layer.rowG c n * RH ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_Hline B R N Z j).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * ((2 * aH + aO) * aF t)) * (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
  have hterm : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t _ ↦ B.H t d) (Layer.uFrPres (R.xi N) (Z j).om d)).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aH * aF t)) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) := fun d ↦
    Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haH) haF hΛH hΛH' hΛF hΛF' hRH hRH' hRF hRF'
      (hH d) (hfr d s)
  have hterm3 : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t _ ↦ -(B.OmC t / B.rc t))
        (Layer.uFrPres (R.xi N) (Z j).om 1)).g l s)
        jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aO * aF t)) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
    Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haO) haF hΛH hΛH' hΛF hΛF' hRH hRH' hRF
      hRF' hO (hfr 1 s)
  have h12 := Layer.nodeRows_presAdd hab _ _ l s (hterm 0) (hterm 1)
  exact Layer.nodeRows_mono (Layer.nodeRows_presAdd hab _ _ l s h12 hterm3) le_rfl le_rfl
    fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node time rows of row O4, from those of the vorticity Taylor polynomial, the model velocity and
the frozen line part. -/
theorem nodeRowsFt_O_ring_auxO4 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    {jm mt : ℕ} {aV aF : ℝ → ℝ} (haV : ∀ t, 0 ≤ aV t) (haF : ∀ t, 0 ≤ aF t)
    {aH aO aP : ℝ} (haH : 0 ≤ aH) (haO : 0 ≤ aO) (haP : 0 ≤ aP)
    {ΛV ΛF ΛH ΛP Λ RV RF RH RP Rr : ℝ} (hΛV : 0 ≤ ΛV) (hΛV' : ΛV ≤ Λ) (hΛF : 0 ≤ ΛF) (hΛF' : ΛF ≤ Λ)
    (hΛH : 0 ≤ ΛH) (hΛH' : ΛH ≤ Λ) (hΛP : 0 ≤ ΛP) (hΛP' : ΛP ≤ Λ)
    (hRV : 0 ≤ RV) (hRV' : RV ≤ Rr) (hRF : 0 ≤ RF) (hRF' : RF ≤ Rr)
    (hRH : 0 ≤ RH) (hRH' : RH ≤ Rr) (hRP : 0 ≤ RP) (hRP' : RP ≤ Rr)
    (hVM : ∀ d s' : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((vMpres g B.xc M R.X N (Z j).om d).g l s') jm mt
        (fun n m' t ↦ aV t * ΛV ^ m' * (Layer.rowG c n * RV ^ n)))
    (hfr : ∀ m s' : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.uFrPres (R.xi N) (Z j).om m).g l s') jm mt
      (fun n m' t ↦ aF t * ΛF ^ m' * (Layer.rowG c n * RF ^ n)))
    (hH : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.H t d) jm mt
      (fun n m _ ↦ aH * ΛH ^ m * (Layer.rowG c n * RH ^ n)))
    (hO : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ -(B.OmC t / B.rc t)) jm mt
      (fun n m _ ↦ aO * ΛH ^ m * (Layer.rowG c n * RH ^ n)))
    (hPO : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMOm M t) x) jm mt
      (fun n m _ ↦ aP * ΛP ^ m * (Layer.rowG c n * RP ^ n)))
    (hPR : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ -B.PMOmOverR M t x) jm mt
      (fun n m _ ↦ aP * ΛP ^ m * (Layer.rowG c n * RP ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_advTaylor B R N Z j).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * ((3 * aP) * aV t) + 3 * c ^ 6 * ((2 * aH + aO) * aF t)) *
        (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
  have hbg : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t x ↦ pd d (B.PMOm M t) x)
        (vMpres g B.xc M R.X N (Z j).om d)).g l s)
        jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aP * aV t)) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) := fun d ↦
    Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haP) haV hΛP hΛP' hΛV hΛV' hRP hRP' hRV hRV'
      (hPO d) (hVM d s)
  have hbg3 : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t x ↦ -B.PMOmOverR M t x)
        (vMpres g B.xc M R.X N (Z j).om 1)).g l s)
        jm mt
      (fun n m t ↦ (3 * c ^ 6 * (aP * aV t)) * (2 * Λ) ^ m * (Layer.rowG c n * Rr ^ n)) :=
    Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ haP) haV hΛP hΛP' hΛV hΛV' hRP hRP' hRV
      hRV' hPR (hVM 1 s)
  have hA :=
    Layer.nodeRows_presAdd hab _ _ l s (Layer.nodeRows_presAdd hab _ _ l s (hbg 0) (hbg 1)) hbg3
  have hHl := nodeRowsFt_O_ring_auxO3 R N Z j hab hc l s haF haH haO hΛF hΛF' hΛH hΛH' hRF hRF'
      hRH hRH' hfr hH hO
  have hN := Layer.nodeRows_presNeg hab _ l s hHl
  exact Layer.nodeRows_mono (Layer.nodeRows_presAdd hab _ _ l s hA hN) le_rfl le_rfl
    fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node time rows of one bracket `vM(P) · ∇Q` of the quadratic vorticity term. -/
private theorem nodeRowsFt_O_ring_auxO12_dot {g : RingGeom} (xc : ℝ → R2) {a b : ℝ}
    (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) (M : ℕ)
    (X : ℝ → R2 → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (P Q : Analysis.Pres) {jm mt LB : ℕ} (hPL : P.L ≤ LB) (hQL : Q.L ≤ LB) {aL aS aQ aX : ℝ → ℝ}
    (haL : ∀ t, 0 ≤ aL t)
    (haS : ∀ t, 0 ≤ aS t) (haQ : ∀ t, 0 ≤ aQ t) (haX : ∀ t, 0 ≤ aX t)
    {Λa Λb Λq Λx Λ Ra Rb Rq Rx Rr : ℝ} (hΛa : 0 ≤ Λa)
    (hΛa' : Λa ≤ Λ) (hΛb : 0 ≤ Λb) (hΛb' : Λb ≤ Λ) (hΛq : 0 ≤ Λq) (hΛq' : Λq ≤ Λ) (hΛx : 0 ≤ Λx)
    (hΛx' : Λx ≤ Λ)
    (hRa : 0 ≤ Ra) (hRa' : Ra ≤ Rr) (hRb : 0 ≤ Rb) (hRb' : Rb ≤ Rr) (hRq : 0 ≤ Rq)
    (hRq' : Rq ≤ Rr) (hRx : 0 ≤ Rx)
    (hRx' : Rx ≤ Rr)
    (hLead : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ P.L →
      Layer.NodeTimeRows (Icc a b) ((Layer.uMpresLead X N P m).g l s) jm mt (fun j m t ↦
        aL t * Λa ^ m * (Layer.rowG c j * Ra ^ j)))
    (hSub : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ P.L →
      Layer.NodeTimeRows (Icc a b) ((vMpresSub g xc M X N P m).g l s) jm mt (fun j m t ↦
        aS t * Λb ^ m * (Layer.rowG c j * Rb ^ j)))
    (hQ : ∀ (l : ℕ) (s : Fin 2), l ≤ Q.L →
      Layer.NodeTimeRows (Icc a b) (Q.g l s) jm (mt + 1) (fun j m t ↦
        aQ t * Λq ^ m * (Layer.rowG c j * Rq ^ j)))
    (hX : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd i (X t) x) jm mt
      (fun j m t ↦ aX t * Λx ^ m * (Layer.rowG c j * Rx ^ j)))
    (l : ℕ) (s : Fin 2) :
    Layer.NodeTimeRows (Icc a b)
      ((Analysis.Pres.dot (fun m ↦ vMpres g xc M X N P m) (fun m ↦
        Layer.presGrad X N m Q)).g l s) jm mt
      (fun j m t ↦ (4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) *
          (3 * c ^ 6 * (aL t * (aQ t * Λq) + aS t * (aQ t * (Λq + 3 * c ^ 6 * N * LB * aX t))))) *
            (4 * Λ) ^ m *
        (Layer.rowG c j * Rr ^ j)) := by
  exact Layer.nodeRows_quadDot_of_split hab hc X hN P Q (fun m ↦ vMpres g xc M X N P m) (fun m ↦
      vMpresSub g xc M X N P m)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun m l' s' t x ↦ by simp [vMpresSub]) hPL hQL haL haS haQ haX
      hΛa hΛa' hΛb hΛb'
    hΛq hΛq' hΛx hΛx' hRa hRa' hRb hRb' hRq hRq' hRx hRx' hLead hSub hQ hX l s

/-- Row O12, the sum of its two brackets, has node time rows. -/
theorem nodeRowsFt_O_ring_auxO12 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (hN : 0 ≤ N) (Z : ℕ → Layer.Pres2) (jp : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c)
    {jm mt LB : ℕ} (hL1 : (Z jp).om.L ≤ LB) (hL2 : (sumTo Z jp).om.L ≤ LB)
    (hL3 : (sumTo Z (jp - 1)).om.L ≤ LB) {aL1 aS1 aL2 aS2 aQ1 aQ2 aX : ℝ → ℝ}
    (haL1 : ∀ t, 0 ≤ aL1 t) (haS1 : ∀ t, 0 ≤ aS1 t) (haL2 : ∀ t, 0 ≤ aL2 t) (haS2 : ∀ t, 0 ≤ aS2 t)
    (haQ1 : ∀ t, 0 ≤ aQ1 t)
    (haQ2 : ∀ t, 0 ≤ aQ2 t) (haX : ∀ t, 0 ≤ aX t) {Λa Λb Λq Λx Λ Rr : ℝ} (hΛa : 0 ≤ Λa)
    (hΛa' : Λa ≤ Λ) (hΛb : 0 ≤ Λb)
    (hΛb' : Λb ≤ Λ) (hΛq : 0 ≤ Λq) (hΛq' : Λq ≤ Λ) (hΛx : 0 ≤ Λx) (hΛx' : Λx ≤ Λ) (hRr : 0 ≤ Rr)
    (hLead1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.uMpresLead R.X N (Z jp).om m).g l s) jm mt
        (fun j m t ↦ aL1 t * Λa ^ m * (Layer.rowG c j * Rr ^ j)))
    (hSub1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((vMpresSub g B.xc M R.X N (Z jp).om m).g l s) jm mt
        (fun j m t ↦ aS1 t * Λb ^ m * (Layer.rowG c j * Rr ^ j)))
    (hLead2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (sumTo Z (jp - 1)).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((Layer.uMpresLead R.X N (sumTo Z (jp - 1)).om m).g l s) jm mt
        (fun j m t ↦ aL2 t * Λa ^ m * (Layer.rowG c j * Rr ^ j)))
    (hSub2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (sumTo Z (jp - 1)).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((vMpresSub g B.xc M R.X N (sumTo Z (jp - 1)).om m).g l s) jm mt
        (fun j m t ↦ aS2 t * Λb ^ m * (Layer.rowG c j * Rr ^ j)))
    (hQ1 : ∀ (l : ℕ) (s : Fin 2), l ≤ (sumTo Z jp).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo Z jp).om.g l s) jm (mt + 1)
        (fun j m t ↦ aQ1 t * Λq ^ m * (Layer.rowG c j * Rr ^ j)))
    (hQ2 : ∀ (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z jp).om.g l s) jm (mt + 1) (fun j m t ↦
        aQ2 t * Λq ^ m * (Layer.rowG c j * Rr ^ j)))
    (hX : ∀ i : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd i (R.X t) x) jm mt
      (fun j m t ↦ aX t * Λx ^ m * (Layer.rowG c j * Rr ^ j)))
    (l : ℕ) (s : Fin 2) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_quad B R N Z jp).g l s) jm mt
      (fun j m t ↦ (4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c ^ 6 *
          (aL1 t * (aQ1 t * Λq) + aS1 t * (aQ1 t * (Λq + 3 * c ^ 6 * N * LB * aX t)) +
            (aL2 t * (aQ2 t * Λq) + aS2 t * (aQ2 t * (Λq + 3 * c ^ 6 * N * LB * aX t)))))) * (4 *
              Λ) ^ m *
        (Layer.rowG c j * Rr ^ j)) := by
  have hQ1' : ∀ (l' : ℕ) (s' : Fin 2), l' ≤ (Layer.omToTrig (sumTo Z jp).om).L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.omToTrig (sumTo Z jp).om).g l' s') jm (mt + 1)
        (fun j m t ↦ aQ1 t * Λq ^ m * (Layer.rowG c j * Rr ^ j)) :=
    fun l' s' hl' ↦ Layer.nodeRows_omToTrig hab _ l' s' (hQ1 l' 0 hl') (hQ1 l' 1 hl')
  have hQ2' : ∀ (l' : ℕ) (s' : Fin 2), l' ≤ (Layer.omToTrig (Z jp).om).L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.omToTrig (Z jp).om).g l' s') jm (mt + 1)
        (fun j m t ↦ aQ2 t * Λq ^ m * (Layer.rowG c j * Rr ^ j)) :=
    fun l' s' hl' ↦ Layer.nodeRows_omToTrig hab _ l' s' (hQ2 l' 0 hl') (hQ2 l' 1 hl')
  have h1 := fun l' ↦ nodeRowsFt_O_ring_auxO12_dot B.xc hab hc M R.X hN (Z jp).om
    (Layer.omToTrig (sumTo Z jp).om)
      (LB := LB) hL1 hL2 haL1 haS1 haQ1 haX hΛa hΛa' hΛb hΛb' hΛq hΛq' hΛx hΛx'
    hRr le_rfl hRr le_rfl hRr le_rfl hRr le_rfl hLead1 hSub1 hQ1' hX l' s
  have h2 := fun l' ↦ nodeRowsFt_O_ring_auxO12_dot B.xc hab hc M R.X hN (sumTo Z (jp - 1)).om
    (Layer.omToTrig (Z jp).om) (LB := LB) hL3 hL1 haL2 haS2 haQ2 haX hΛa hΛa' hΛb hΛb'
      hΛq hΛq' hΛx hΛx'
    hRr le_rfl hRr le_rfl hRr le_rfl hRr le_rfl hLead2 hSub2 hQ2' hX l' s
  unfold Def46r.FtO_quad Def46r.quadO
  refine Layer.nodeRows_Ppos _ l s
      (Layer.nodeRows_mono (Layer.nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ h1 l')
    (fun l' _ ↦ h2 l') l) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_)
  ring

/-- Row O13, the quadratic stretching term, has node time rows. -/
theorem nodeRowsFt_O_ring_auxO13 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    {jm mt : ℕ} {LZ LS LS1 : ℕ} (hLZ : (Z j).om.L ≤ LZ) (hLS : (sumTo Z j).om.L ≤ LS)
    (hLS1 : (sumTo Z (j - 1)).om.L ≤ LS1)
    {aZ aS aV aW : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) (haS : ∀ t, 0 ≤ aS t) (haV : ∀ t, 0 ≤ aV t)
    (haW : ∀ t, 0 ≤ aW t)
    {aR : ℝ} (haR : 0 ≤ aR)
    {ΛZ ΛV ΛR Λ RZ RV RR Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛV : 0 ≤ ΛV) (hΛV' : ΛV ≤ Λ)
    (hΛR : 0 ≤ ΛR) (hΛR' : ΛR ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRV : 0 ≤ RV) (hRV' : RV ≤ Rr) (hRR : 0 ≤ RR) (hRR' : RR ≤ Rr)
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z j).om.g l' q') jm mt (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hS : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (sumTo Z j).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo Z j).om.g l' q') jm mt (fun n m t ↦
        aS t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hVM : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((vMpres g B.xc M R.X N (Z j).om 1).g l' q') jm mt
        (fun n m' t ↦ aV t * ΛV ^ m' * (Layer.rowG c n * RV ^ n)))
    (hWM : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (sumTo Z (j - 1)).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((vMpres g B.xc M R.X N (sumTo Z (j - 1)).om 1).g l' q') jm mt
        (fun n m' t ↦ aW t * ΛV ^ m' * (Layer.rowG c n * RV ^ n)))
    (hRw : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ -B.PMinvR M t x) jm mt
      (fun n m _ ↦ aR * ΛR ^ m * (Layer.rowG c n * RR ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_stretchQuad B R N Z j).g l s) jm mt
      (fun n m t ↦
        (3 * c ^ 6 * (aR * (2 * ((LZ : ℝ) + 1) * ((LS : ℝ) + 1) * (3 * c ^ 6 * (aV t * aS t)) +
          2 * ((LS1 : ℝ) + 1) * ((LZ : ℝ) + 1) * (3 * c ^ 6 * (aW t * aZ t))))) *
            (2 * (2 * Λ)) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
  have hΛ0 : 0 ≤ Λ := hΛZ.trans hΛZ'
  have hR0 : 0 ≤ Rr := hRZ.trans hRZ'
  have hOS : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Layer.omToTrig (sumTo Z j).om).L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.omToTrig (sumTo Z j).om).g l' q') jm mt
        (fun n m t ↦ aS t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)) := fun l' q' hl' ↦
    Layer.nodeRows_omToTrig hab _ l' q' (hS l' 0 hl') (hS l' 1 hl')
  have hOZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Layer.omToTrig (Z j).om).L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.omToTrig (Z j).om).g l' q') jm mt
        (fun n m t ↦ aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)) := fun l' q' hl' ↦
    Layer.nodeRows_omToTrig hab _ l' q' (hZ l' 0 hl') (hZ l' 1 hl')
  have hM1 : ∀ l', Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.mul (vMpres g B.xc M R.X N (Z j).om 1)
        (Layer.omToTrig (sumTo Z j).om)).g l' s) jm mt
      (fun n m t ↦ (2 * ((LZ : ℝ) + 1) * ((LS : ℝ) + 1) * (3 * c ^ 6 * (aV t * aS t))) *
        (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
    intro l'
    refine Layer.nodeRows_mono
        (Layer.nodeRows_presMul_bands hab hc _ _ l' s haV haS hΛV hΛV' hΛZ hΛZ'
        hRV hRV' hRZ hRZ'
      (fun l₁ q h ↦ hVM l₁ q h) (fun l₂ q h ↦ hOS l₂ q h)) le_rfl le_rfl fun n _ m _ t _ ↦ ?_
    have h1 : ((vMpres g B.xc M R.X N (Z j).om 1).L : ℝ) + 1 ≤ (LZ : ℝ) + 1 := by
      have : (vMpres g B.xc M R.X N (Z j).om 1).L ≤ LZ := hLZ
      exact_mod_cast Nat.succ_le_succ this
    have h2 : ((Layer.omToTrig (sumTo Z j).om).L : ℝ) + 1 ≤ (LS : ℝ) + 1 := by
      have : (Layer.omToTrig (sumTo Z j).om).L ≤ LS := hLS
      exact_mod_cast Nat.succ_le_succ this
    have := haV t; have := haS t
    have : 0 ≤ Layer.rowG c n := by unfold Layer.rowG; positivity
    gcongr
  have hM2 : ∀ l', Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.mul (vMpres g B.xc M R.X N (sumTo Z (j - 1)).om 1)
        (Layer.omToTrig (Z j).om)).g l' s) jm mt
      (fun n m t ↦ (2 * ((LS1 : ℝ) + 1) * ((LZ : ℝ) + 1) * (3 * c ^ 6 * (aW t * aZ t))) *
        (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
    intro l'
    refine Layer.nodeRows_mono
        (Layer.nodeRows_presMul_bands hab hc _ _ l' s haW haZ hΛV hΛV' hΛZ hΛZ'
        hRV hRV' hRZ hRZ'
      (fun l₁ q h ↦ hWM l₁ q h) (fun l₂ q h ↦ hOZ l₂ q h)) le_rfl le_rfl fun n _ m _ t _ ↦ ?_
    have h1 : ((vMpres g B.xc M R.X N (sumTo Z (j - 1)).om 1).L : ℝ) + 1 ≤
        (LS1 : ℝ) + 1 := by
      have : (vMpres g B.xc M R.X N (sumTo Z (j - 1)).om 1).L ≤ LS1 := hLS1
      exact_mod_cast Nat.succ_le_succ this
    have h2 : ((Layer.omToTrig (Z j).om).L : ℝ) + 1 ≤ (LZ : ℝ) + 1 := by
      have : (Layer.omToTrig (Z j).om).L ≤ LZ := hLZ
      exact_mod_cast Nat.succ_le_succ this
    have := haW t; have := haZ t
    have : 0 ≤ Layer.rowG c n := by unfold Layer.rowG; positivity
    gcongr
  have hA : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.add (Analysis.Pres.mul (vMpres g B.xc M R.X N (Z j).om 1)
        (Layer.omToTrig (sumTo Z j).om))
        (Analysis.Pres.mul (vMpres g B.xc M R.X N (sumTo Z (j - 1)).om 1)
          (Layer.omToTrig (Z j).om))).g l s) jm mt
      (fun n m t ↦ (2 * ((LZ : ℝ) + 1) * ((LS : ℝ) + 1) * (3 * c ^ 6 * (aV t * aS t)) +
          2 * ((LS1 : ℝ) + 1) * ((LZ : ℝ) + 1) * (3 * c ^ 6 * (aW t * aZ t))) * (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) :=
    Layer.nodeRows_mono (Layer.nodeRows_presAdd hab _ _ l s (hM1 l) (hM2 l)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)
  have hSm := Layer.nodeRows_smulFun hab hc (fun t x ↦ -B.PMinvR M t x) _ l s (fun _ ↦ haR)
    (fun t ↦ by have := haV t; have := haS t; have := haW t; have := haZ t; positivity)
    hΛR (hΛR'.trans (by linarith)) (by positivity) le_rfl hRR hRR' hR0 le_rfl hRw hA
  exact Layer.nodeRows_Ppos _ l s
      (Layer.nodeRows_mono hSm le_rfl le_rfl fun n _ m _ t _ ↦ le_of_eq (by ring))

/-- Node time rows of row O14, the quadratic torque, from those of the `1 / r³` Taylor polynomial
and of the swirl envelopes. -/
theorem nodeRowsFt_O_ring_auxO14 {g : RingGeom} {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (hN : 0 ≤ N) (Z : ℕ → Layer.Pres2) (j : ℕ) {t₁ : ℝ} (hab : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c)
    (l : ℕ) (s : Fin 2)
    {jm mt : ℕ} {LZ LS : ℕ} (hLZ : (Z j).th.L ≤ LZ) (hLS : (sumTo Z j).th.L ≤ LS)
    (hLS1 : (sumTo Z (j - 1)).th.L ≤ LS)
    {aZ aS aS1 : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) (haS : ∀ t, 0 ≤ aS t) (haS1 : ∀ t, 0 ≤ aS1 t)
    {aX aR : ℝ} (haX : 0 ≤ aX) (haR : 0 ≤ aR)
    {ΛZ ΛX ΛR Λ RZ RX RR Rr : ℝ} (hΛZ : 0 ≤ ΛZ) (hΛZ' : ΛZ ≤ Λ) (hΛX : 0 ≤ ΛX) (hΛX' : ΛX ≤ Λ)
    (hΛR : 0 ≤ ΛR) (hΛR' : ΛR ≤ Λ)
    (hRZ : 0 ≤ RZ) (hRZ' : RZ ≤ Rr) (hRX : 0 ≤ RX) (hRX' : RX ≤ Rr) (hRR : 0 ≤ RR) (hRR' : RR ≤ Rr)
    (hZ : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z j).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z j).th.g l' q') jm (mt + 1) (fun n m t ↦
        aZ t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hS : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (sumTo Z j).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo Z j).th.g l' q') jm (mt + 1)
        (fun n m t ↦ aS t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hS1 : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (sumTo Z (j - 1)).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo Z (j - 1)).th.g l' q') jm (mt + 1)
        (fun n m t ↦ aS1 t * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)))
    (hX : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd 0 (R.X t) x) jm mt
      (fun n m _ ↦ aX * ΛX ^ m * (Layer.rowG c n * RX ^ n)))
    (hRw : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ -B.PMinvR3 M t x) jm mt
      (fun n m _ ↦ aR * ΛR ^ m * (Layer.rowG c n * RR ^ n))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_bilinear B R N Z j).g l s) jm mt
      (fun n m t ↦
        (3 * c ^ 6 *
          (aR * ((2 * ((LZ : ℝ) + 1) * ((LS : ℝ) + 1) * (3 * c ^ 6 * (aZ t * (aS1 t + aS t)))) *
          (2 * Λ + 3 * c ^ 6 * N * l * aX)))) * (2 * (2 * (2 * Λ))) ^ m *
            (Layer.rowG c n * Rr ^ n)) := by
  have hΛ0 : 0 ≤ Λ := hΛZ.trans hΛZ'
  have hR0 : 0 ≤ Rr := hRZ.trans hRZ'
  have hT : ∀ (l' : ℕ) (q' : Fin 2), l' ≤
      (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th).L →
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th).g l' q') jm (mt + 1)
        (fun n m t ↦ (aS1 t + aS t) * ΛZ ^ m * (Layer.rowG c n * RZ ^ n)) := fun l' q' _ ↦
    Layer.nodeRows_mono (Layer.nodeRows_presAdd_bands hab _ _ q' (fun l₁ h ↦ hS1 l₁ q' h)
      (fun l₂ h ↦ hS l₂ q' h) l')
      le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)
  have hTL : (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th).L ≤ LS :=
    max_le hLS1 hLS
  have hMul : ∀ (q' : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.mul (Z j).th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)).g
        l q') jm (mt + 1)
      (fun n m t ↦ (2 * ((LZ : ℝ) + 1) * ((LS : ℝ) + 1) * (3 * c ^ 6 * (aZ t * (aS1 t + aS t)))) *
        (2 * Λ) ^ m *
        (Layer.rowG c n * Rr ^ n)) := by
    intro q'
    refine Layer.nodeRows_mono (Layer.nodeRows_presMul_bands hab hc _ _ l q' haZ
      (fun t ↦ add_nonneg (haS1 t) (haS t)) hΛZ hΛZ' hΛZ hΛZ' hRZ hRZ' hRZ hRZ'
      (fun l₁ q h ↦ hZ l₁ q h) (fun l₂ q h ↦ hT l₂ q h)) le_rfl le_rfl fun n _ m _ t _ ↦ ?_
    have h1 : (((Z j).th).L : ℝ) + 1 ≤ (LZ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hLZ
    have h2 : ((Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th).L : ℝ) + 1 ≤
        (LS : ℝ) + 1 := by
      cas
    have := haZ t; have := haS t; have := haS1 t
    have : 0 ≤ Layer.rowG c n := by unfold Layer.rowG; positivity
    gcongr
  have haM : ∀ t, 0 ≤ 2 * ((LZ : ℝ) + 1) * ((LS : ℝ) + 1) * (3 * c ^ 6 * (aZ t * (aS1 t + aS t))) :=
    fun t ↦ by
    have := haZ t; have := haS t; have := haS1 t; positivity
  have hG := Layer.nodeRows_presGrad hab hc R.X hN 0 _ l s haM (fun _ ↦ haX)
      (by positivity) le_rfl hΛX
    (hΛX'.trans (by linarith)) hR0 le_rfl hRX hRX' (hMul 0) (hMul 1) hX
  have hSm := Layer.nodeRows_smulFun hab hc (fun t x ↦ -B.PMinvR3 M t x) _ l s (fun _ ↦ haR)
    (fun t ↦ by have := haM t; positivity) hΛR (hΛR'.trans (by linarith)) (by positivity) le_rfl
    hRR hRR' hR0 le_rfl hRw hG
  exact Layer.nodeRows_Ppos _ l s
      (Layer.nodeRows_mono hSm le_rfl le_rfl fun n _ m _ t _ ↦ le_of_eq (by ring))

/-- Node row bounds `a Λ ^ m rowG c j R ^ j` are monotone in all their parameters. -/
theorem nodeRowsFt_O_ring_aux_dom {a a' Λ Λ' R R' c c' : ℝ} (j m : ℕ) (ha0 : 0 ≤ a)
    (ha : a ≤ a') (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ Λ') (hR0 : 0 ≤ R) (hR : R ≤ R') (hc1 : 1 ≤ c) (hc : c ≤ c') :
    a * Λ ^ m * (Layer.rowG c j * R ^ j) ≤ a' * Λ' ^ m * (Layer.rowG c' j * R' ^ j) := by
  have hr : Layer.rowG c j ≤ Layer.rowG c' j := Layer.timeRows_solOp_aux_rowG_mono hc1 hc j
  have hr0 : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; exact pow_nonneg (by linarith) _
  have ha0' : 0 ≤ a' := ha0.trans ha
  have h1 : a * Λ ^ m ≤ a' * Λ' ^ m :=
    mul_le_mul ha (pow_le_pow_left₀ hΛ0 hΛ m) (by positivity) ha0'
  have h2 : Layer.rowG c j * R ^ j ≤ Layer.rowG c' j * R' ^ j :=
    mul_le_mul hr (pow_le_pow_left₀ hR0 hR j) (by positivity) (hr0.trans hr)
  exact mul_le_mul h1 h2 (mul_nonneg hr0 (pow_nonneg hR0 j))
      (mul_nonneg ha0' (pow_nonneg (hΛ0.trans hΛ) m))

/-- The combined constant of the vorticity force node rows is at most `12 J E Nt`. -/
theorem nodeRowsFt_O_ring_aux_abs
    {c' C N E Nt Nb N2b Nm1b ΛP Λs G2 ck1 KP G aZ aZω aSθ aSω J : ℝ}
    {LB n : ℕ}
    (hc'1 : 1 ≤ c') (hC1 : 1 ≤ C) (hN : 0 < N) (hE0 : 0 ≤ E) (hNt1 : 1 ≤ Nt) (hNb0 : 0 ≤ Nb)
    (hN2b0 : 0 ≤ N2b)
    (hNm1b0 : 0 ≤ Nm1b) (hΛPpos : 0 < ΛP) (hΛs0 : 0 < Λs) (hG20 : 0 ≤ G2)
    (hKP0 : 0 ≤ KP) (hG0 : 0 ≤ G)
    (hZ0' : 0 ≤ aZ) (hZω0 : 0 ≤ aZω) (haSθ0 : 0 ≤ aSθ) (haSω0 : 0 ≤ aSω) (hnr : (1 : ℝ) ≤ n)
    (hJ : J = 12800 * c' ^ 18 * ((LB : ℝ) + 1) ^ 3 * 4 ^ n * n * C ^ 7)
    (hq1 : N⁻¹ * N = 1) (hq2 : N2b ≤ Nt) (hq3 : Nb ≤ Nt) (hq4 : Nb * N2b ≤ Nt) (hq6 : ΛP⁻¹ * N ≤ Nt)
    (hq7 : ΛP⁻¹ ≤ 1)
    (hq9 : Nm1b * N = Nb) (hΛPΛ : ΛP⁻¹ * ΛP = 1)
    (hrG2 : G2 / Λs ≤ ΛP⁻¹) (hrk1 : ck1 / Λs ≤ ΛP⁻¹) (hrP : KP / Λs ≤ ΛP⁻¹)
    (bZω : aZω ≤ N * C * 2 ^ n * (C * E)) (bZ : aZ ≤ C * E)
    (bSω : aSω ≤ 64 * 2 ^ n * n * (C * C) * Nb)
    (bΛP : ΛP ≤ C * N2b) (bBr : ΛP + 3 * c' ^ 6 * N * LB * G ≤ 4 * c' ^ 6 * ((LB : ℝ) + 1) * C * N)
    (hGle : G ≤ C) (hG2le : G ^ 2 ≤ C) (hS2 : aSθ + aSθ ≤ 64 * n * C * Nm1b)
    (hbr : 2 * Λs + 3 * c' ^ 6 * N * ((LB : ℝ) + ((LB : ℝ) + LB)) * G ≤
      11 * c' ^ 6 * ((LB : ℝ) + 1) * (C * C) * N) :
    ((4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 *
        ((C * N⁻¹ * aZω) * (aSω * ΛP) +
          (C * N⁻¹ * ((ΛP * N⁻¹) * aZω)) * (aSω * (ΛP + 3 * c' ^ 6 * N * LB * G)) +
        ((C * N⁻¹ * aSω) * (aZω * ΛP) +
          (C * N⁻¹ * ((ΛP * N⁻¹) * aSω)) * (aZω * (ΛP + 3 * c' ^ 6 * N * LB * G)))))) +
      (3 * c' ^ 6 *
        (C * (2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * ((C * N⁻¹ * aZω) * aSω)) +
        2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * ((C * N⁻¹ * aSω) * aZω))))) +
      (3 * c' ^ 6 * ((2 * (C * C) + C * C) * (C * N⁻¹ * aZω))) +
      (3 * c' ^ 6 * ((3 * (C * C)) * (C * N⁻¹ * aZω)) +
        3 * c' ^ 6 * ((2 * (C * C) + C * C) * (C * N⁻¹ * aZω))) +
      (2 * (3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 2) * (aZω * ΛP)))) +
      (3 * c' ^ 6 * ((3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 1) * C) +
        3 * c' ^ 6 * ((C * C) * (C * (ck1 / Λs) ^ 1))) * aZω)) +
      (2 * (3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 1) * (3 * c' ^ 6 * (aZ * ((N * LB) * G)))))) +
      (2 * (3 * c' ^ 6 * ((C * C) * (3 * c' ^ 6 * (aZ * ((N * LB) * (G ^ 2 * (KP / Λs) ^ 1))))))) +
      (2 * (3 * c' ^ 6 * ((C * C) * (aZ * ΛP)))) +
      (3 * c' ^ 6 * ((C * C) * aZ)) +
      (3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 1) * aZ)) +
      (3 * c' ^ 6 *
        (C * ((2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * (aZ * (aSθ + aSθ)))) *
        (2 * Λs + 3 * c' ^ 6 * N * ((LB : ℝ) + ((LB : ℝ) + LB)) * G))))) ≤
    (12 * J) * (E * Nt) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hNt0 : 0 ≤ Nt := zero_le_one.trans hNt1
  have hΛP0 : 0 ≤ ΛP := hΛPpos.le
  have hΛPinv0 : 0 ≤ ΛP⁻¹ := inv_nonneg.mpr hΛP0
  have hr1 : (G2 / Λs) ^ 1 ≤ ΛP⁻¹ := by rw [pow_one]; exact hrG2
  have hr1' : (ck1 / Λs) ^ 1 ≤ ΛP⁻¹ := by rw [pow_one]; exact hrk1
  have hrP1 : (KP / Λs) ^ 1 ≤ ΛP⁻¹ := by rw [pow_one]; exact hrP
  have hr2 : 0 ≤ G2 / Λs := by positivity
  have hr2' : (G2 / Λs) ^ 2 ≤ ΛP⁻¹ * ΛP⁻¹ := by rw [pow_two]; exact mul_le_mul hrG2 hrG2 hr2 hΛPinv0
  have hCc2_0 : 0 ≤ C * C := by positivity
  have hLBr : (0 : ℝ) ≤ LB := Nat.cast_nonneg _
  have hLB1 : (1 : ℝ) ≤ (LB : ℝ) + 1 := le_add_of_nonneg_left hLBr
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have h24 : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h4n : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  have hC67 : C ^ 6 ≤ C ^ 7 := pow_le_pow_right₀ hC1 (by norm_num)
  have hc6 : (1 : ℝ) ≤ c' ^ 6 := one_le_pow₀ hc'1
  have hLB3 : (1 : ℝ) ≤ ((LB : ℝ) + 1) ^ 3 := one_le_pow₀ hLB1
  have hLB13 : (LB : ℝ) + 1 ≤ ((LB : ℝ) + 1) ^ 3 := le_self_pow₀ hLB1 (by norm_num)
  have hLB23 : ((LB : ℝ) + 1) ^ 2 ≤ ((LB : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hLB1 (by norm_num)
  have hLBcube : (LB : ℝ) ≤ ((LB : ℝ) + 1) ^ 3 := (le_add_of_nonneg_right zero_le_one).trans hLB13
  have h4n1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hEN0 : 0 ≤ E * Nt := mul_nonneg hE0 hNt0
  have hENE : E ≤ E * Nt := le_mul_of_one_le_right hE0 hNt1
  have hJdom : ∀ (a X Y W : ℝ) (e1 e3 : ℕ), 0 ≤ a → a ≤ 12800 → e1 ≤ 18 → 0 ≤ X →
      X ≤ ((LB : ℝ) + 1) ^ 3 →
      0 ≤ Y → Y ≤ 4 ^ n → 0 ≤ W → W ≤ n → e3 ≤ 7 → a * c' ^ e1 * X * Y * W * C ^ e3 ≤ J := by
    intro a X Y W e1 e3 _ ha he1 hX0 hX hY0 hY hW0 hW he3
    rw [hJ]
    have h1 : c' ^ e1 ≤ c' ^ 18 := pow_le_pow_right₀ hc'1 he1
    have h2 : C ^ e3 ≤ C ^ 7 := pow_le_pow_right₀ hC1 he3
    exact mul_le_mul (mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul ha h1 (by positivity) (by norm_num)) hX hX0
      (by positivity)) hY hY0 (by positivity)) hW hW0 (by positivity)) h2 (by positivity)
        (by positivity)
  have i12a : (C * N⁻¹ * aZω) * (aSω * ΛP) ≤ 64 * 4 ^ n * n * C ^ 6 * (E * Nt) :=
    calc (C * N⁻¹ * aZω) * (aSω * ΛP)
        ≤ (C * N⁻¹ * (N * C * 2 ^ n * (C * E))) *
          ((64 * 2 ^ n * n * (C * C) * Nb) * (C * N2b)) := by
          gcongr
      _ = 64 * 4 ^ n * n * C ^ 6 * ((N⁻¹ * N) * (Nb * N2b)) * E := by rw [← h4n]; ring
      _ ≤ 64 * 4 ^ n * n * C ^ 6 * (1 * Nt) * E := by rw [hq1]; gcongr
      _ = 64 * 4 ^ n * n * C ^ 6 * (E * Nt) := by ring
  have i12b : (C * N⁻¹ * ((ΛP * N⁻¹) * aZω)) * (aSω * (ΛP + 3 * c' ^ 6 * N * LB * G)) ≤
      256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt) :=
    calc (C * N⁻¹ * ((ΛP * N⁻¹) * aZω)) * (aSω * (ΛP + 3 * c' ^ 6 * N * LB * G))
        ≤ (C * N⁻¹ * (((C * N2b) * N⁻¹) * (N * C * 2 ^ n * (C * E)))) *
            ((64 * 2 ^ n * n * (C * C) * Nb) * (4 * c' ^ 6 * ((LB : ℝ) + 1) * C * N)) := by gcongr
      _ = 256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 *
            ((N⁻¹ * N) * (N⁻¹ * N) * (Nb * N2b)) * E := by rw [← h4n]; ring
      _ ≤ 256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (1 * 1 * Nt) * E := by
        rw [hq1]; gcongr
      _ = 256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt) := by ring
  have i12c : (C * N⁻¹ * aSω) * (aZω * ΛP) ≤ 64 * 4 ^ n * n * C ^ 6 * (E * Nt) :=
    calc (C * N⁻¹ * aSω) * (aZω * ΛP)
        ≤ (C * N⁻¹ * (64 * 2 ^ n * n * (C * C) * Nb)) *
          ((N * C * 2 ^ n * (C * E)) * (C * N2b)) := by
          gcongr
      _ = 64 * 4 ^ n * n * C ^ 6 * ((N⁻¹ * N) * (Nb * N2b)) * E := by rw [← h4n]; ring
      _ ≤ 64 * 4 ^ n * n * C ^ 6 * (1 * Nt) * E := by rw [hq1]; gcongr
      _ = 64 * 4 ^ n * n * C ^ 6 * (E * Nt) := by ring
  have i12d : (C * N⁻¹ * ((ΛP * N⁻¹) * aSω)) * (aZω * (ΛP + 3 * c' ^ 6 * N * LB * G)) ≤
      256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt) :=
    calc (C * N⁻¹ * ((ΛP * N⁻¹) * aSω)) * (aZω * (ΛP + 3 * c' ^ 6 * N * LB * G))
        ≤ (C * N⁻¹ * (((C * N2b) * N⁻¹) * (64 * 2 ^ n * n * (C * C) * Nb))) *
            ((N * C * 2 ^ n * (C * E)) * (4 * c' ^ 6 * ((LB : ℝ) + 1) * C * N)) := by gcongr
      _ = 256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 *
            ((N⁻¹ * N) * (N⁻¹ * N) * (Nb * N2b)) * E := by rw [← h4n]; ring
      _ ≤ 256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (1 * 1 * Nt) * E := by
        rw [hq1]; gcongr
      _ = 256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt) := by ring
  have i12 : 4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 *
        ((C * N⁻¹ * aZω) * (aSω * ΛP) +
          (C * N⁻¹ * ((ΛP * N⁻¹) * aZω)) * (aSω * (ΛP + 3 * c' ^ 6 * N * LB * G)) +
        ((C * N⁻¹ * aSω) * (aZω * ΛP) +
          (C * N⁻¹ * ((ΛP * N⁻¹) * aSω)) * (aZω * (ΛP + 3 * c' ^ 6 * N * LB * G))))) ≤
      J * (E * Nt) := by
    have hin : 64 * 4 ^ n * n * C ^ 6 * (E * Nt) ≤ 64 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^
        7 * (E * Nt) := by
      have : 64 * 4 ^ n * (n : ℝ) * C ^ 6 ≤ 64 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 := by
        calc 64 * 4 ^ n * (n : ℝ) * C ^ 6 = 64 * 1 * 1 * 4 ^ n * n * C ^ 6 := by ring
          _ ≤ 64 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 := by gcongr
      exact mul_le_mul_of_nonneg_right this hEN0
    have hs := add_le_add (add_le_add (i12a.trans hin) i12b) (add_le_add (i12c.trans hin) i12d)
    calc _ ≤ 4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 *
          (64 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt) +
            256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt) +
          (64 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt) +
            256 * c' ^ 6 * ((LB : ℝ) + 1) * 4 ^ n * n * C ^ 7 * (E * Nt)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
      _ = (7680 * c' ^ 12 * ((LB : ℝ) + 1) ^ 3 * 4 ^ n * n * C ^ 7) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 7680 _ _ _ 12 7 (by norm_num) (by norm_num) (by norm_num)
            (by positivity) le_rfl (by positivity) le_rfl hn0 le_rfl le_rfl) hEN0
  have i13a : (C * N⁻¹ * aZω) * aSω ≤ 64 * 4 ^ n * n * C ^ 5 * (E * Nt) :=
    calc (C * N⁻¹ * aZω) * aSω ≤ (C * N⁻¹ * (N * C * 2 ^ n * (C * E))) *
          (64 * 2 ^ n * n * (C * C) * Nb) := by
          gcongr
      _ = 64 * 4 ^ n * n * C ^ 5 * ((N⁻¹ * N) * Nb) * E := by rw [← h4n]; ring
      _ ≤ 64 * 4 ^ n * n * C ^ 5 * (1 * Nt) * E := by rw [hq1]; gcongr
      _ = 64 * 4 ^ n * n * C ^ 5 * (E * Nt) := by ring
  have i13b : (C * N⁻¹ * aSω) * aZω ≤ 64 * 4 ^ n * n * C ^ 5 * (E * Nt) :=
    calc (C * N⁻¹ * aSω) * aZω ≤ (C * N⁻¹ * (64 * 2 ^ n * n * (C * C) * Nb)) *
          (N * C * 2 ^ n * (C * E)) := by
          gcongr
      _ = 64 * 4 ^ n * n * C ^ 5 * ((N⁻¹ * N) * Nb) * E := by rw [← h4n]; ring
      _ ≤ 64 * 4 ^ n * n * C ^ 5 * (1 * Nt) * E := by rw [hq1]; gcongr
      _ = 64 * 4 ^ n * n * C ^ 5 * (E * Nt) := by ring
  have i13 :
      3 * c' ^ 6 *
      (C * (2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * ((C * N⁻¹ * aZω) * aSω)) +
        2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * ((C * N⁻¹ * aSω) * aZω)))) ≤
          J * (E * Nt) := by
    have hs :=
      add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left i13a (by positivity : (0 : ℝ) ≤ 3 * c' ^ 6))
        (by positivity : (0 : ℝ) ≤ 2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1)))
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left i13b (by positivity : (0 : ℝ) ≤ 3 * c' ^ 6))
        (by positivity : (0 : ℝ) ≤ 2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1)))
    calc _ ≤ 3 * c' ^ 6 * (C *
        (2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * (64 * 4 ^ n * n * C ^ 5 * (E * Nt))) +
        2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) *
          (3 * c' ^ 6 * (64 * 4 ^ n * n * C ^ 5 * (E * Nt))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC0) (by positivity)
      _ = (2304 * c' ^ 12 * ((LB : ℝ) + 1) ^ 2 * 4 ^ n * n * C ^ 6) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 2304 _ _ _ 12 6 (by norm_num) (by norm_num) (by norm_num)
            (by positivity) hLB23 (by positivity) le_rfl hn0 le_rfl (by norm_num)) hEN0
  have i34 : C * N⁻¹ * aZω ≤ 2 ^ n * C ^ 3 * (E * Nt) :=
    calc C * N⁻¹ * aZω ≤ C * N⁻¹ * (N * C * 2 ^ n * (C * E)) := by gcongr
      _ = 2 ^ n * C ^ 3 * (N⁻¹ * N) * E := by ring
      _ = 2 ^ n * C ^ 3 * E := by rw [hq1, mul_one]
      _ ≤ 2 ^ n * C ^ 3 * (E * Nt) := mul_le_mul_of_nonneg_left hENE (by positivity)
  have i3 : 3 * c' ^ 6 * ((2 * (C * C) + C * C) * (C * N⁻¹ * aZω)) ≤ J * (E * Nt) := by
    calc _ ≤ 3 * c' ^ 6 * ((2 * (C * C) + C * C) * (2 ^ n * C ^ 3 * (E * Nt))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i34 (by positivity)) (by positivity)
      _ = (9 * c' ^ 6 * 1 * 2 ^ n * 1 * C ^ 5) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 9 1 _ 1 6 5 (by norm_num) (by norm_num) (by norm_num)
            zero_le_one hLB3 (by positivity) h24 zero_le_one hnr (by norm_num)) hEN0
  have i4 : 3 * c' ^ 6 * ((3 * (C * C)) * (C * N⁻¹ * aZω)) +
        3 * c' ^ 6 * ((2 * (C * C) + C * C) * (C * N⁻¹ * aZω)) ≤ J * (E * Nt) := by
    calc _ ≤ 3 * c' ^ 6 * ((3 * (C * C)) * (2 ^ n * C ^ 3 * (E * Nt))) +
        3 * c' ^ 6 * ((2 * (C * C) + C * C) * (2 ^ n * C ^ 3 * (E * Nt))) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left i34 (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left i34 (by positivity)) (by positivity))
      _ = (18 * c' ^ 6 * 1 * 2 ^ n * 1 * C ^ 5) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 18 1 _ 1 6 5 (by norm_num) (by norm_num) (by norm_num)
            zero_le_one hLB3 (by positivity) h24 zero_le_one hnr (by norm_num)) hEN0
  have i1 : 2 * (3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 2) * (aZω * ΛP))) ≤ J * (E * Nt) := by
    have h : ((C * C) * (G2 / Λs) ^ 2) * (aZω * ΛP) ≤ 2 ^ n * C ^ 4 * (E * Nt) :=
      calc ((C * C) * (G2 / Λs) ^ 2) * (aZω * ΛP) ≤
            ((C * C) * (ΛP⁻¹ * ΛP⁻¹)) * ((N * C * 2 ^ n * (C * E)) * ΛP) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr2' hCc2_0) (mul_le_mul_of_nonneg_right bZω hΛP0)
              (by positivity)
              (by positivity)
        _ = 2 ^ n * C ^ 4 * (ΛP⁻¹ * ΛP) * (ΛP⁻¹ * N) * E := by ring
        _ ≤ 2 ^ n * C ^ 4 * 1 * Nt * E := by rw [hΛPΛ]; gcongr
        _ = 2 ^ n * C ^ 4 * (E * Nt) := by ring
    calc _ ≤ 2 * (3 * c' ^ 6 * (2 ^ n * C ^ 4 * (E * Nt))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      _ = (6 * c' ^ 6 * 1 * 2 ^ n * 1 * C ^ 4) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 6 1 _ 1 6 4 (by norm_num) (by norm_num) (by norm_num)
            zero_le_one hLB3 (by positivity) h24 zero_le_one hnr (by norm_num)) hEN0
  have i5 : 3 * c' ^ 6 * ((3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 1) * C) +
        3 * c' ^ 6 * ((C * C) * (C * (ck1 / Λs) ^ 1))) * aZω) ≤ J * (E * Nt) := by
    have h : (3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 1) * C) +
        3 * c' ^ 6 * ((C * C) * (C * (ck1 / Λs) ^ 1))) * aZω ≤
        6 * c' ^ 6 * 2 ^ n * C ^ 5 * (E * Nt) :=
      calc _ ≤ (3 * c' ^ 6 * (((C * C) * ΛP⁻¹) * C) + 3 * c' ^ 6 * ((C * C) * (C * ΛP⁻¹))) *
            (N * C * 2 ^ n * (C * E)) :=
            mul_le_mul (add_le_add
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hCc2_0) hC0)
                (by positivity))
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1' hC0) hCc2_0)
                (by positivity)))
              bZω hZω0 (by positivity)
        _ = 6 * c' ^ 6 * 2 ^ n * C ^ 5 * (ΛP⁻¹ * N) * E := by ring
        _ ≤ 6 * c' ^ 6 * 2 ^ n * C ^ 5 * Nt * E := by gcongr
        _ = 6 * c' ^ 6 * 2 ^ n * C ^ 5 * (E * Nt) := by ring
    calc _ ≤ 3 * c' ^ 6 * (6 * c' ^ 6 * 2 ^ n * C ^ 5 * (E * Nt)) := mul_le_mul_of_nonneg_left h
          (by positivity)
      _ = (18 * c' ^ 12 * 1 * 2 ^ n * 1 * C ^ 5) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 18 1 _ 1 12 5 (by norm_num) (by norm_num) (by norm_num)
            zero_le_one hLB3 (by positivity) h24 zero_le_one hnr (by norm_num)) hEN0
  have i7 : 2 * (3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 1) * (3 * c' ^ 6 * (aZ * ((N * LB) * G))))) ≤
      J * (E * Nt) := by
    have h : ((C * C) * (G2 / Λs) ^ 1) * (3 * c' ^ 6 * (aZ * ((N * LB) * G))) ≤
        3 * c' ^ 6 * LB * C ^ 4 * (E * Nt) :=
      calc _ ≤ ((C * C) * ΛP⁻¹) * (3 * c' ^ 6 * ((C * E) * ((N * LB) * C))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr1 hCc2_0)
              (mul_le_mul_of_nonneg_left (mul_le_mul bZ
              (mul_le_mul_of_nonneg_left hGle (by positivity)) (by positivity) (by positivity))
                (by positivity))
              (by positivity) (by positivity)
        _ = 3 * c' ^ 6 * LB * C ^ 4 * (ΛP⁻¹ * N) * E := by ring
        _ ≤ 3 * c' ^ 6 * LB * C ^ 4 * Nt * E := by gcongr
        _ = 3 * c' ^ 6 * LB * C ^ 4 * (E * Nt) := by ring
    calc _ ≤ 2 * (3 * c' ^ 6 * (3 * c' ^ 6 * LB * C ^ 4 * (E * Nt))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      _ = (18 * c' ^ 12 * LB * 1 * 1 * C ^ 4) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 18 _ 1 1 12 4 (by norm_num) (by norm_num) (by norm_num)
            hLBr hLBcube zero_le_one h4n1 zero_le_one hnr (by norm_num)) hEN0
  have i8 :
      2 * (3 * c' ^ 6 * ((C * C) * (3 * c' ^ 6 * (aZ * ((N * LB) * (G ^ 2 * (KP / Λs) ^ 1)))))) ≤
      J * (E * Nt) := by
    have h : (C * C) * (3 * c' ^ 6 * (aZ * ((N * LB) * (G ^ 2 * (KP / Λs) ^ 1)))) ≤
        3 * c' ^ 6 * LB * C ^ 4 * (E * Nt) :=
      calc _ ≤ (C * C) * (3 * c' ^ 6 * ((C * E) * ((N * LB) * (C * ΛP⁻¹)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul bZ (mul_le_mul_of_nonneg_left
              (mul_le_mul hG2le hrP1 (by positivity) hC0) (by positivity)) (by positivity)
                (by positivity)) (by positivity)) hCc2_0
        _ = 3 * c' ^ 6 * LB * C ^ 4 * (ΛP⁻¹ * N) * E := by ring
        _ ≤ 3 * c' ^ 6 * LB * C ^ 4 * Nt * E := by gcongr
        _ = 3 * c' ^ 6 * LB * C ^ 4 * (E * Nt) := by ring
    calc _ ≤ 2 * (3 * c' ^ 6 * (3 * c' ^ 6 * LB * C ^ 4 * (E * Nt))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      _ = (18 * c' ^ 12 * LB * 1 * 1 * C ^ 4) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 18 _ 1 1 12 4 (by norm_num) (by norm_num) (by norm_num)
            hLBr hLBcube zero_le_one h4n1 zero_le_one hnr (by norm_num)) hEN0
  have i9 : 2 * (3 * c' ^ 6 * ((C * C) * (aZ * ΛP))) ≤ J * (E * Nt) := by
    have h : (C * C) * (aZ * ΛP) ≤ C ^ 4 * (E * Nt) :=
      calc (C * C) * (aZ * ΛP) ≤ (C * C) * ((C * E) * (C * N2b)) := by gcongr
        _ = C ^ 4 * (E * N2b) := by ring
        _ ≤ C ^ 4 * (E * Nt) := by gcongr
    calc _ ≤ 2 * (3 * c' ^ 6 * (C ^ 4 * (E * Nt))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      _ = (6 * c' ^ 6 * 1 * 1 * 1 * C ^ 4) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 6 1 1 1 6 4 (by norm_num) (by norm_num) (by norm_num)
            zero_le_one hLB3 zero_le_one h4n1 zero_le_one hnr (by norm_num)) hEN0
  have i10 : 3 * c' ^ 6 * ((C * C) * aZ) ≤ J * (E * Nt) := by
    calc _ ≤ 3 * c' ^ 6 * ((C * C) * (C * (E * Nt))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (bZ.trans (mul_le_mul_of_nonneg_left hENE hC0))
            (by positivity)) (by positivity)
      _ = (3 * c' ^ 6 * 1 * 1 * 1 * C ^ 3) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 3 1 1 1 6 3 (by norm_num) (by norm_num) (by norm_num)
            zero_le_one hLB3 zero_le_one h4n1 zero_le_one hnr (by norm_num)) hEN0
  have i11 : 3 * c' ^ 6 * (((C * C) * (G2 / Λs) ^ 1) * aZ) ≤ J * (E * Nt) := by
    calc _ ≤ 3 * c' ^ 6 * (((C * C) * 1) * (C * (E * Nt))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hr1.trans hq7) hCc2_0)
            (bZ.trans (mul_le_mul_of_nonneg_left hENE hC0)) hZ0' (by positivity)) (by positivity)
      _ = (3 * c' ^ 6 * 1 * 1 * 1 * C ^ 3) * (E * Nt) := by ring
      _ ≤ J * (E * Nt) :=
        mul_le_mul_of_nonneg_right (hJdom 3 1 1 1 6 3 (by norm_num) (by norm_num) (by norm_num)
            zero_le_one hLB3 zero_le_one h4n1 zero_le_one hnr (by norm_num)) hEN0
  have i14 :
      3 * c' ^ 6 * (C * ((2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * (aZ * (aSθ + aSθ)))) *
        (2 * Λs + 3 * c' ^ 6 * N * ((LB : ℝ) + ((LB : ℝ) + LB)) * G))) ≤ J * (E * Nt) := by
    have hbr0 : 0 ≤ 2 * Λs + 3 * c' ^ 6 * N * ((LB : ℝ) + ((LB : ℝ) + LB)) * G := by positivity
    have hx : aZ * (aSθ + aSθ) ≤ (C * E) * (64 * n * C * Nm1b) :=
      mul_le_mul bZ hS2 (by positivity) (by positivity)
    calc _ ≤ 3 * c' ^ 6 * (C *
        ((2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * ((C * E) * (64 * n * C * Nm1b)))) *
        (11 * c' ^ 6 * ((LB : ℝ) + 1) * (C * C) * N))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)) hbr hbr0
              (by positivity)) hC0) (by positivity)
      _ = (12672 * c' ^ 18 * ((LB : ℝ) + 1) ^ 3 * 1 * n * C ^ 5) * (E * (Nm1b * N)) := by ring
      _ ≤ J * (E * Nt) := by
          rw [hq9]
          exact mul_le_mul (hJdom 12672 _ 1 _ 18 5 (by norm_num) (by norm_num) le_rfl
              (by positivity) le_rfl zero_le_one h4n1
            hn0 le_rfl (by norm_num)) (mul_le_mul_of_nonneg_left hq3 hE0) (by positivity) hJ0
  have htot :=
    add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add i12 i13) i3) i4) i1) i5) i7) i8) i9) i10) i11) i14
  exact htot.trans (le_of_eq (by ring))

end Layer
end Ring
end EulerBlowup
