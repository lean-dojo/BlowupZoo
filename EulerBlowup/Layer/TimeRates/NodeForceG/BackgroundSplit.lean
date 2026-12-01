/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import EulerBlowup.Layer.TimeRates.Weights
import CAS.CEGA
import EulerBlowup.Layer.TimeRates.JointSmooth

/-!
# Node rows of the split of the background

A well-formed background has node time rows `P ^ (m + 1) L ^ j` of its swirl, velocity and
vorticity on the whole window (`nodeRows_bg_era_aux`), from their joint smoothness near the node
and the time-derivative data. They give node time rows after `t₁` of the derived background fields
and of the background items that enter the force (`nodeRows_bg_base_aux`,
`nodeRows_bg_itemsA_aux`), and so node rows of the split of the background: the background Taylor
polynomials and node quantities such as `Ω_c / r_c` (`nodeRows_bgSplit_ring`).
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

/-- A field constant in space keeps only its order-0 node time rows. -/
private theorem nodeRows_xconst_aux {a b : ℝ} {f : ℝ → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hf : Layer.NodeTimeRows (Icc a b) (fun t _ ↦ f t) jm mt A) :
    Layer.NodeTimeRows (Icc a b) (fun t _ ↦ f t) jm mt (fun j m t ↦
      if m = 0 then A j 0 t else 0) := by
  refine ⟨hf.1, fun w hw j' hj' t ht ↦ ?_⟩
  rcases w with _ | ⟨k, w⟩
  · simpa using hf.2 [] hw j' hj' t ht
  · have h0 : (fun s : ℝ ↦ iteratedPartialDeriv (k :: w) (fun _ : R2 ↦ f s) 0) = fun _ ↦ 0 := by
      funext s; rw [Evolution.cnormOn_const_le_aux (f s) k w]
    rw [h0, iteratedDerivWithin_const]; simp

/-- Node time rows give function time rows for each jet `∂^w h(t, 0)` at the node. -/
private theorem nodeRows_nodeval_aux {a b : ℝ} (hab : a < b) {h : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hh : Layer.NodeTimeRows (Icc a b) h jm mt A) (w : List (Fin 2))
    (hw : w.length ≤ mt) {γ : ℕ → ℝ}
    (hγ : ∀ j ≤ jm, ∀ t ∈ Icc a b, A j w.length t ≤ γ j) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ iteratedPartialDeriv w (h t) 0) jm γ := by
  refine ⟨Layer.nodeRows_smooth hab hh w, fun j' hj' t ht ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact (hh.2 w hw j' hj' t ht).trans (hγ j' hj' t ht)

/-- Node time rows of the background swirl, velocity and vorticity, `P ^ (m + 1) L ^ j`, from their
joint smoothness near the node and the time-derivative data. -/
private theorem nodeRows_bg_era_aux_V {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hab : B.tIn < B.τ) (hBT : BgTimeDataRing κ p B K i L) {V : Set R2} (hV : IsOpen V)
    (h0 : (0 : R2) ∈ V)
    (hTh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2) (Icc B.tIn B.τ ×ˢ V))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2) (Icc B.tIn B.τ ×ˢ V))
    (hOm : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ V, B.Om t x = curl2 (B.U t) x)
    (mt : ℕ) (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) (d : Fin 2) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.Th t x) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.U t x d) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.Om t x) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) := by
  have hP0 : 0 ≤ K.P := zero_le_one.trans (Layer.S4Const.P_one K)
  have hL0 : 0 ≤ L := hP0.trans hBT.planar.P_le
  have hB0 : ∀ j k : ℕ, 0 ≤ K.P ^ (k + 1) * L ^ j := fun j k ↦ by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV 0 h0
  have hsmU' : ∀ d' : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 d') (Icc B.tIn B.τ ×ˢ Metric.ball 0 ρ) :=
    fun d' ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) d').contDiff.comp_contDiffOn
      (hU.mono (Set.prod_mono le_rfl hball))
  have hpd : ∀ (c' dd : Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd dd (fun y ↦ B.U z.1 y c') z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball 0 ρ) :=
    fun c' dd ↦ Layer.nodeRows_smooth_aux_pd hab (g := fun t y ↦ B.U t y c') (hsmU' c') dd
  have hsmOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball 0 ρ) := by
    have h := (hpd 1 0).sub (hpd 0 1)
    refine h.congr fun z hz ↦ ?_
    exact hOm z.1 hz.1 z.2 (hball hz.2)
  have hbρ : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  exact ⟨trow_O7_aux_d_bgRowsV hab hV h0 hTh hB0 (fun i' hi' t ht k hk ↦
      hBT.planar.dtTh' i' hi' t ht k (hk.trans hmt)),
    trow_O7_aux_d_bgRowsV hab Metric.isOpen_ball hbρ (hsmU' d) hB0
      (fun i' hi' t ht k hk ↦ hBT.planar.dtU' i' hi' t ht d k (hk.trans hmt)),
    trow_O7_aux_d_bgRowsV hab Metric.isOpen_ball hbρ hsmOm hB0
      (fun i' hi' t ht k hk ↦ hBT.dtOm' i' hi' t ht k (hk.trans hmt))⟩

/-- The same node time rows of the background with the smoothness taken on the half-plane of the
ring. -/
private theorem nodeRows_bg_era_aux_W {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hab : B.tIn < B.τ) (hnode : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t))
    (hBT : BgTimeDataRing κ p B K i L)
    (hTh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hOm : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t), B.Om t x = curl2 (B.U t) x)
    (mt : ℕ) (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) (d : Fin 2) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.Th t x) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.U t x d) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.Om t x) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) := by
  have hr0 := g.r₀_pos
  have hsub : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, trow_O7_aux_d_ballHalf (hnode z.1 hz.1) hz.2⟩
  exact nodeRows_bg_era_aux_V p K hab hBT Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
      (hTh.mono hsub)
    (hU.mono hsub) (fun t ht x hx ↦ hOm t ht x (trow_O7_aux_d_ballHalf (hnode t ht) hx)) mt hmt d

/-- Node time rows `P ^ (m + 1) L ^ j` of the background swirl, velocity and vorticity on the whole
window, for a well-formed background. -/
private theorem nodeRows_bg_era_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (mt : ℕ)
    (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) (d : Fin 2) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.Th t x) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.U t x d) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.Om t x) i mt (fun j m _ ↦
      K.P ^ (m + 1) * L ^ j) := by
  have hab := hwf.tIn_lt
  exact nodeRows_bg_era_aux_W p K hab (fun t ht ↦ hwf.node_ok t ht) hBT hwf.smoothTh hwf.smoothU
      hwf.Om_eq mt hmt d

/-- Node time rows after `t₁` of the derived background fields that enter the force, built from
those of the background and of the radial weights. -/
private theorem nodeRows_bg_base_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) {A₀ : ℝ}
    (hAinv : ∀ mt, mt ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) (i + 1) mt
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hAinv3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) (i + 1) (p.M + 1)
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hA1 : 1 ≤ A₀) (mt : ℕ) (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) (d : Fin 2) :
    let Λ₀ := A₀ * K.P
    let R₀ := A₀ * L
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.Th t x) i mt (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.U t x d) i mt (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.Om t x) i mt (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    (∀ mt', mt' ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) i mt' (fun j m _ ↦
        (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j))) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) i (p.M + 1) (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ (B.rc t)⁻¹) i mt (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ (B.rc t ^ 3)⁻¹) i mt (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.mu t) i mt (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.kappaC t) i mt (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
    (∀ w : List (Fin 2), w.length ≤ 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ iteratedPartialDeriv w (B.Th t) 0) i mt
        (fun j m _ ↦ (A₀ * K.P * Λ₀) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ iteratedPartialDeriv w (B.Om t) 0) i mt
        (fun j m _ ↦ (A₀ * K.P * Λ₀) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j))) := by
  intro Λ₀ R₀
  have hP1 : 1 ≤ K.P := Layer.S4Const.P_one K
  have hP0 : 0 ≤ K.P := by linarith
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hA0 : 0 ≤ A₀ := by linarith
  have hΛ1 : 1 ≤ Λ₀ := one_le_mul_of_one_le_of_one_le hA1 hP1
  have hPΛ : K.P ≤ Λ₀ := le_mul_of_one_le_left hP0 hA1
  have hAΛ : A₀ ≤ Λ₀ := le_mul_of_one_le_right hA0 hP1
  have hLR : L ≤ R₀ := le_mul_of_one_le_left hL0 hA1
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ one_le_pow₀ hc1
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by linarith [hrow1 j]
  have hkTop : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := hmt
  obtain ⟨hTh, hU, hOm⟩ := nodeRows_bg_era_aux p K hwf hBT mt hkTop d
  have hshape1 : ∀ (j m : ℕ), K.P ^ (m + 1) * L ^ j ≤
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j) := by
    intro j m
    rw [pow_succ]
    calc K.P ^ m * K.P * L ^ j = K.P * K.P ^ m * (1 * L ^ j) := by ring
      _ ≤ (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j) := by
          refine mul_le_mul (mul_le_mul (le_mul_of_one_le_left hP0 hA1) (pow_le_pow_left₀ hP0 hPΛ m)
              (by positivity)
            (by positivity)) (mul_le_mul (hrow1 j) (pow_le_pow_left₀ hL0 hLR j) (by positivity)
              (hrow0 j)) (by positivity)
            (by positivity)
  have hTh' := Layer.nodeRows_mono (Layer.nodeRows_restrict ht₁τ ht₁ le_rfl hTh) le_rfl le_rfl
      fun j _ m _ t _ ↦ hshape1 j m
  have hU' := Layer.nodeRows_mono (Layer.nodeRows_restrict ht₁τ ht₁ le_rfl hU) le_rfl le_rfl
      fun j _ m _ t _ ↦ hshape1 j m
  have hOm' := Layer.nodeRows_mono (Layer.nodeRows_restrict ht₁τ ht₁ le_rfl hOm) le_rfl le_rfl
      fun j _ m _ t _ ↦ hshape1 j m
  have hshape2 : ∀ (j m : ℕ), A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j) ≤
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j) := by
    intro j m
    have := hrow0 j
    refine mul_le_mul (mul_le_mul (le_mul_of_one_le_right hA0 hP1) (pow_le_pow_left₀ hA0 hAΛ m)
        (by positivity)
      (by positivity)) le_rfl (by positivity) (by positivity)
  have hinv' : ∀ mt', mt' ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) i mt'
      (fun j m _ ↦ (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := fun mt' hmt' ↦
    Layer.nodeRows_mono (hAinv mt' hmt') (Nat.le_succ i) le_rfl fun j _ m _ t _ ↦ hshape2 j m
  have hinv3' := Layer.nodeRows_mono hAinv3 (Nat.le_succ i) le_rfl fun j _ m _ t _ ↦ hshape2 j m
  have hrc0 : ∀ t, B.rad t 0 = B.rc t := by
    intro t; simp only [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc, add_zero]
  have hrcinv : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ (B.rc t)⁻¹) i mt
      (fun j m _ ↦ (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    have hf := nodeRows_nodeval_aux ht₁τ (hinv' 0 (Nat.zero_le _)) [] (by simp)
      (γ := fun j ↦ (A₀ * K.P) * (Layer.rowG c j * R₀ ^ j)) (fun j _ t _ ↦ by simp)
    have hf' : Layer.FunTimeRows (Icc t₁ B.τ) (fun t ↦ (B.rc t)⁻¹) i (fun j ↦
        (A₀ * K.P) * (Layer.rowG c j * R₀ ^ j)) := by
      refine ⟨hf.1.congr (fun t _ ↦ by simp [iteratedPartialDeriv_word, hrc0]),
          fun j' hj' t ht ↦ ?_⟩
      have := hf.2 j' hj' t ht
      rwa [show (fun t ↦ iteratedPartialDeriv [] (fun x ↦ (B.rad t x)⁻¹) 0) = fun t ↦ (B.rc t)⁻¹ by
        funext t; simp [iteratedPartialDeriv_word, hrc0]] at this
    refine Layer.nodeRows_mono (Layer.nodeRows_time hf' mt) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs with hm
    · subst hm; simp
    · have := hrow0 j; positivity
  have hrcinv3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ (B.rc t ^ 3)⁻¹) i mt
      (fun j m _ ↦ (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    have hf := nodeRows_nodeval_aux ht₁τ hinv3' [] (by simp)
      (γ := fun j ↦ (A₀ * K.P) * (Layer.rowG c j * R₀ ^ j)) (fun j _ t _ ↦ by simp)
    have hf' : Layer.FunTimeRows (Icc t₁ B.τ) (fun t ↦ (B.rc t ^ 3)⁻¹) i (fun j ↦
        (A₀ * K.P) * (Layer.rowG c j * R₀ ^ j)) := by
      refine ⟨hf.1.congr (fun t _ ↦ by simp [iteratedPartialDeriv_word, hrc0]),
          fun j' hj' t ht ↦ ?_⟩
      have := hf.2 j' hj' t ht
      rwa [show (fun t ↦ iteratedPartialDeriv [] (fun x ↦ (B.rad t x ^ 3)⁻¹) 0) = fun t ↦
          (B.rc t ^ 3)⁻¹ by
        funext t; simp [iteratedPartialDeriv_word, hrc0]] at this
    refine Layer.nodeRows_mono (Layer.nodeRows_time hf' mt) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs with hm
    · subst hm; simp
    · have := hrow0 j; positivity
  have htime : ∀ (f : ℝ → ℝ), ContDiffOn ℝ ∞ f (Icc B.tIn B.τ) →
      (∀ i' ≤ i, ∀ t ∈ Icc B.tIn B.τ, |iteratedDerivWithin i' f (Icc B.tIn B.τ) t| ≤ K.P * L ^ i') →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ f t) i mt (fun j m _ ↦
        (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    intro f hf hb
    have hF : Layer.FunTimeRows (Icc B.tIn B.τ) f i (fun j ↦
        (A₀ * K.P) * (Layer.rowG c j * R₀ ^ j)) := by
      refine ⟨hf, fun j' hj' t ht ↦ ?_⟩
      rw [Real.norm_eq_abs]
      refine (hb j' hj' t ht).trans ?_
      exact mul_le_mul (le_mul_of_one_le_left hP0 hA1)
        ((le_mul_of_one_le_left (by positivity) (hrow1 j')).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLR j') (hrow0 j')))
        (by positivity) (by positivity)
    refine Layer.nodeRows_mono (Layer.nodeRows_time (funRows_restrict_aux ht₁τ ht₁ hF) mt)
        le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    split_ifs with hm
    · subst hm; simp
    · have := hrow0 j; positivity
  have hmu := htime B.mu hBT.smoothMu hBT.dtMu
  have hka := htime B.kappaC hBT.smoothKappaC hBT.dtKappaC
  have hval : ∀ (h : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) h i mt
      (fun j m _ ↦ (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) → ∀ w : List (Fin 2), w.length ≤
        1 → w.length ≤ mt →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ iteratedPartialDeriv w (h t) 0) i mt
        (fun j m _ ↦ (A₀ * K.P * Λ₀) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    intro h hh w hw1 hwm
    have hf := nodeRows_nodeval_aux ht₁τ hh w hwm (γ := fun j ↦
        (A₀ * K.P * Λ₀) * (Layer.rowG c j * R₀ ^ j)) (fun j _ t _ ↦ by
      have hG := hrow0 j
      have hpow : Λ₀ ^ w.length ≤ Λ₀ := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw1 with h0 | h1
        · rw [h0, pow_zero]; exact hΛ1
        · rw [h1, pow_one]
      calc (A₀ * K.P) * Λ₀ ^ w.length * (Layer.rowG c j * R₀ ^ j) ≤
            (A₀ * K.P) * Λ₀ * (Layer.rowG c j * R₀ ^ j) := by
            gcongr
        _ = (A₀ * K.P * Λ₀) * (Layer.rowG c j * R₀ ^ j) := by ring)
    refine Layer.nodeRows_mono (Layer.nodeRows_time hf mt) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs with hm
    · subst hm; simp
    · have := hrow0 j; positivity
  by_cases hmt1 : 1 ≤ mt
  · exact ⟨hTh', hU', hOm', hinv', hinv3', hrcinv, hrcinv3, hmu, hka, fun w hw ↦
      ⟨hval _ hTh' w hw (hw.trans hmt1), hval _ hOm' w hw (hw.trans hmt1)⟩⟩
  · have hmt0 : mt = 0 := by omega
    subst hmt0
    obtain ⟨hTh1, -, hOm1⟩ := nodeRows_bg_era_aux p K hwf hBT 1 (by omega) d
    have hTh1' := Layer.nodeRows_mono (Layer.nodeRows_restrict ht₁τ ht₁ le_rfl hTh1) le_rfl le_rfl
        fun j _ m _ t _ ↦ hshape1 j m
    have hOm1' := Layer.nodeRows_mono (Layer.nodeRows_restrict ht₁τ ht₁ le_rfl hOm1) le_rfl le_rfl
        fun j _ m _ t _ ↦ hshape1 j m
    have hval1 : ∀ (h : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) h i 1
        (fun j m _ ↦ (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) →
        ∀ w : List (Fin 2), w.length ≤ 1 →
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ iteratedPartialDeriv w (h t) 0) i 0
          (fun j m _ ↦ (A₀ * K.P * Λ₀) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
      intro h hh w hw1
      have hf := nodeRows_nodeval_aux ht₁τ hh w hw1 (γ := fun j ↦
          (A₀ * K.P * Λ₀) * (Layer.rowG c j * R₀ ^ j)) (fun j _ t _ ↦ by
        have hG := hrow0 j
        have hpow : Λ₀ ^ w.length ≤ Λ₀ := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw1 with h0 | h1
          · rw [h0, pow_zero]; exact hΛ1
          · rw [h1, pow_one]
        calc (A₀ * K.P) * Λ₀ ^ w.length * (Layer.rowG c j * R₀ ^ j) ≤
              (A₀ * K.P) * Λ₀ * (Layer.rowG c j * R₀ ^ j) := by
              gcongr
          _ = (A₀ * K.P * Λ₀) * (Layer.rowG c j * R₀ ^ j) := by ring)
      refine Layer.nodeRows_mono (Layer.nodeRows_time hf 0) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
      split_ifs with hm
      · subst hm; simp
      · have := hrow0 j; positivity
    exact ⟨hTh', hU', hOm', hinv', hinv3', hrcinv, hrcinv3, hmu, hka, fun w hw ↦
        ⟨hval1 _ hTh1' w hw, hval1 _ hOm1' w hw⟩⟩

/-- First group of node time rows of the background items of the force. -/
private theorem nodeRows_bg_itemsA_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) {A₀ : ℝ}
    (hAinv : ∀ mt, mt ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) (i + 1) mt
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hAinv3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) (i + 1) (p.M + 1)
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hA1 : 1 ≤ A₀) (mt : ℕ) (hmt : mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2)) (d : Fin 2) :
    let U₀ := 12 * c ^ 6 * (A₀ * K.P) ^ 3
    let Sh : ℕ → ℕ → ℝ → ℝ := fun j m _ ↦
         U₀ * (2 * (A₀ * K.P)) ^ m * (Layer.rowG c j * (A₀ * L) ^ j)
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMTh p.M t) x - pd d (B.PMTh 1 t) x) i mt
      (fun j m t ↦ if 1 ≤ m then Sh j m t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU p.M t x d - B.PMU 1 t x d) i mt
      (fun j m t ↦ if 2 ≤ m then Sh j m t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMOm p.M t) x) i mt Sh ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU p.M t x d) i mt (fun j m t ↦
      if 1 ≤ m then Sh j m t else 0) := by
  intro U₀ Sh
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hP1 : 1 ≤ K.P := Layer.S4Const.P_one K
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hc1 : 1 ≤ c := by linarith
  set a : ℝ := A₀ * K.P with ha
  set Λ₀ : ℝ := A₀ * K.P with hΛ₀
  set R₀ : ℝ := A₀ * L
  have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le hA1 hP1
  have ha0 : 0 ≤ a := by linarith
  have hΛ1 : 1 ≤ Λ₀ := ha1
  have hΛ00 : 0 ≤ Λ₀ := ha0
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ one_le_pow₀ hc1
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by linarith [hrow1 j]
  have hc6 : (1 : ℝ) ≤ 3 * c ^ 6 := by have := one_le_pow₀ (n := 6) hc1; linarith
  have hU₀ : U₀ = 12 * c ^ 6 * a ^ 3 := by change 12 * c ^ 6 * (A₀ * K.P) ^ 3 = _; rw [ha]
  have hM1 : 1 ≤ p.M := by
    have h80 := p.β_le; have hβ := p.β_pos
    have : (1 : ℝ) ≤ 1 / p.β ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (lt_of_lt_of_le one_pos this)))
  set mX : ℕ := max (mt + 1) (p.M + 2)
  have hmXb : mX ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by grind
  have hM2X : p.M + 2 ≤ mX := le_max_right _ _
  obtain ⟨hTh, hU, hOm, _, _, _, _, _, _, _⟩ :=
    nodeRows_bg_base_aux p K hwf hBT hPL ht₁ ht₁τ hc hAinv hAinv3 hA1 mX hmXb d
  have dom1 : ∀ (q : ℝ) (j m : ℕ), 0 ≤ q → q ≤ U₀ →
      q * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j) ≤ Sh j m 0 := by
    intro q j m _ hq
    change q * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j) ≤
        U₀ * (2 * (A₀ * K.P)) ^ m * (Layer.rowG c j * (A₀ * L) ^ j)
    have := hrow0 j
    have h2 : Λ₀ ^ m ≤ (2 * (A₀ * K.P)) ^ m := pow_le_pow_left₀ hΛ00 (by rw [hΛ₀]; linarith) m
    gcongr
  have hc6' : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1
  have haΛ : Λ₀ = a := by rw [hΛ₀, ha]
  have ha2 : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have ha3 : a * a ≤ a ^ 3 := by nlinarith
  have h12a : a ^ 3 ≤ U₀ := by nlinarith
  have haU : a ≤ U₀ := ha2.trans h12a
  have haaU : 2 * (3 * c ^ 6 * (a * a)) ≤ U₀ := by
    rw [hU₀]; have := mul_le_mul_of_nonneg_left ha3 (by positivity : (0 : ℝ) ≤ 6 * c ^ 6); linarith
  have haΛU : 2 * (a * Λ₀) ≤ U₀ := by
    rw [haΛ, hU₀]; have := mul_le_mul_of_nonneg_left ha3 (by positivity : (0 : ℝ) ≤ 2);
        nlinarith [pow_nonneg ha0 3]
  have hTT : ∀ (h : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) h i mX (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) →
      ∀ M' ≤ p.M, ∀ mt', Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        Analysis.taylorTrunc M' (h t) x) i mt'
        (fun j m _ ↦ a * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    intro h hh M' hM' mt'
    have hT := nodeRows_taylorTrunc_aux ht₁τ hh (fun j _ _ ↦ by
      have := hrow0 j; positivity) M' (by omega) mt'
    refine Layer.nodeRows_mono hT le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · exact le_rfl
    · have := hrow0 j; positivity
  have hpdTT : ∀ (h : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) h i mX (fun j m _ ↦
      (A₀ * K.P) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) →
      ∀ M' ≤ p.M, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        pd d (Analysis.taylorTrunc M' (h t)) x) i mt
        (fun j m _ ↦ (a * Λ₀) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    intro h hh M' hM'
    refine Layer.nodeRows_mono (Layer.nodeRows_pd ht₁τ (hTT h hh M' hM' (mt + 1)) d) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    rw [pow_succ]; ring
  have hPMU : ∀ (k : ℕ) (t : ℝ) (x : R2), B.PMU k t x d =
      Analysis.taylorTrunc k (fun y ↦ B.U t y d) x := by
    intro k t x
    fin_cases d <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub := Layer.nodeRows_sum_aux_sub ht₁τ (hpdTT _ hTh p.M le_rfl) (hpdTT _ hTh 1 hM1)
    have hv := Layer.nodeRows_vanish hsub (fun m ↦ m < 1) fun t _ w _ hV ↦ by
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw
      change pd d (Analysis.taylorTrunc p.M (B.Th t)) 0 -
          pd d (Analysis.taylorTrunc 1 (B.Th t)) 0 = 0
      rw [Layer.nodeRows_bgSplit_aux_pd1 p.M hM1 (B.Th t) d, sub_self]
    refine Layer.nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm : 1 ≤ m
    · rw [ite_eq_right (by omega), ite_eq_left hm]
      refine (le_of_eq (by ring)).trans (dom1 (2 * (a * Λ₀)) j m (by positivity) haΛU)
    · rw [ite_eq_left (by omega), ite_eq_right hm]
  · have hsub := Layer.nodeRows_sum_aux_sub ht₁τ (hTT _ hU p.M le_rfl mt) (hTT _ hU 1 hM1 mt)
    have hv := Layer.nodeRows_vanish hsub (fun m ↦ m < 2) fun t _ w _ hV ↦ by
      have hV' : w.length < 2 := hV
      rcases w with _ | ⟨i', w'⟩
      · change Analysis.taylorTrunc p.M (fun y ↦ B.U t y d) 0 -
            Analysis.taylorTrunc 1 (fun y ↦ B.U t y d) 0 = 0
        rw [node_column_ring_s_cyl_2_aux_tT0, node_column_ring_s_cyl_2_aux_tT0, sub_self]
      · have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hV'; omega)
        subst hw'
        have hsub' := BoussinesqBlowup.Evolution.cnormOn_sub_le_aux_eq isOpen_univ
            (Layer.nodeRows_bgSplit_aux_tsmooth p.M (fun y ↦ B.U t y d))
          (Layer.nodeRows_bgSplit_aux_tsmooth 1 (fun y ↦ B.U t y d)) [i'] (mem_univ 0)
        rw [hsub']
        change pd i' (Analysis.taylorTrunc p.M (fun y ↦ B.U t y d)) 0 -
            pd i' (Analysis.taylorTrunc 1 (fun y ↦ B.U t y d)) 0 = 0
        rw [Layer.nodeRows_bgSplit_aux_pd1 p.M hM1 _ i', sub_self]
    have hv' := Layer.nodeRows_congr hv one_pos fun t _ x _ ↦ by
      change Analysis.taylorTrunc p.M (fun y ↦ B.U t y d) x -
          Analysis.taylorTrunc 1 (fun y ↦ B.U t y d) x =
          B.PMU p.M t x d - B.PMU 1 t x d
      rw [hPMU, hPMU]
    refine Layer.nodeRows_mono hv' le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm : 2 ≤ m
    · rw [ite_eq_right (by omega), ite_eq_left hm]
      refine (le_of_eq (by ring)).trans
          (dom1 (2 * a) j m (by positivity) (by linarith [haΛU, mul_le_mul_of_nonneg_left hΛ1 ha0]))
    · rw [ite_eq_left (by omega), ite_eq_right hm]
  · refine Layer.nodeRows_mono (hpdTT _ hOm p.M le_rfl) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    exact dom1 _ j m (by positivity) (by linarith [haΛU, mul_nonneg ha0 hΛ00])
  · have hk := hTT _ hU p.M le_rfl mt
    have hk' := Layer.nodeRows_congr hk one_pos fun t _ x _ ↦ (hPMU p.M t x).symm
    have hv := nodeRows_weights_vanish0_aux hk' (fun t ht ↦ by
      rw [hPMU, node_column_ring_s_cyl_2_aux_tT0]
      have := hwf.restU t (hera ht)
      rw [this]; rfl)
    refine Layer.nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · exact dom1 _ j m ha0 haU
    · exact le_rfl

/-- Second group of node time rows of the background items of the force. -/
private theorem nodeRows_bg_itemsB_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) {A₀ : ℝ}
    (hAinv : ∀ mt, mt ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) (i + 1) mt
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hAinv3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) (i + 1) (p.M + 1)
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hA1 : 1 ≤ A₀) (mt : ℕ) (hmt : mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2)) (d : Fin 2) :
    let U₀ := 12 * c ^ 6 * (A₀ * K.P) ^ 3
    let Sh : ℕ → ℕ → ℝ → ℝ := fun j m _ ↦
         U₀ * (2 * (A₀ * K.P)) ^ m * (Layer.rowG c j * (A₀ * L) ^ j)
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.G t d) i mt (fun j m t ↦
      if m = 0 then Sh j 0 t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.mu t) i mt (fun j m t ↦
      if m = 0 then Sh j 0 t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.kappaC t) i mt (fun j m t ↦
      if m = 0 then Sh j 0 t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.gz t) i mt (fun j m t ↦
      if m = 0 then Sh j 0 t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.H t d) i mt (fun j m t ↦
      if m = 0 then Sh j 0 t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.OmC t / B.rc t) i mt (fun j m t ↦
      if m = 0 then Sh j 0 t else 0) := by
  intro U₀ Sh
  have hP1 : 1 ≤ K.P := Layer.S4Const.P_one K
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hc1 : 1 ≤ c := by linarith
  set a : ℝ := A₀ * K.P with ha
  set Λ₀ : ℝ := A₀ * K.P with hΛ₀
  set R₀ : ℝ := A₀ * L
  have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le hA1 hP1
  have ha0 : 0 ≤ a := by linarith
  have hΛ00 : 0 ≤ Λ₀ := ha0
  have hR00 : 0 ≤ R₀ := by positivity
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ one_le_pow₀ hc1
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by linarith [hrow1 j]
  have hc6 : (1 : ℝ) ≤ 3 * c ^ 6 := by have := one_le_pow₀ (n := 6) hc1; linarith
  have hU₀ : U₀ = 12 * c ^ 6 * a ^ 3 := by change 12 * c ^ 6 * (A₀ * K.P) ^ 3 = _; rw [ha]
  set mX : ℕ := max (mt + 1) (p.M + 2)
  have hmXb : mX ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by grind
  have hmt1 : mt + 1 ≤ mX := le_max_left _ _
  obtain ⟨_, hU, _, _, _, hrci, hrci3, hmu, hka, hvals⟩ :=
    nodeRows_bg_base_aux p K hwf hBT hPL ht₁ ht₁τ hc hAinv hAinv3 hA1 mX hmXb d
  have hc6' : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1
  have haΛ : Λ₀ = a := by rw [hΛ₀, ha]
  have ha2 : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have ha3 : a * a ≤ a ^ 3 := by nlinarith
  have h12a : a ^ 3 ≤ U₀ := by nlinarith
  have haU : a ≤ U₀ := ha2.trans h12a
  have haaU : 2 * (3 * c ^ 6 * (a * a)) ≤ U₀ := by
    rw [hU₀]; have := mul_le_mul_of_nonneg_left ha3 (by positivity : (0 : ℝ) ≤ 6 * c ^ 6); linarith
  have haΛU : 2 * (a * Λ₀) ≤ U₀ := by
    rw [haΛ, hU₀]; have := mul_le_mul_of_nonneg_left ha3 (by positivity : (0 : ℝ) ≤ 2);
        nlinarith [pow_nonneg ha0 3]
  have haaΛU : 2 * (3 * c ^ 6 * (a * Λ₀ * a)) ≤ U₀ := by linarith
  have xc : ∀ (f : ℝ → ℝ) (q : ℝ) (Λ' : ℝ), 0 ≤ q → q ≤ U₀ → 0 ≤ Λ' →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ f t) i mt (fun j m _ ↦
        q * Λ' ^ m * (Layer.rowG c j * R₀ ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ f t) i mt (fun j m t ↦
        if m = 0 then Sh j 0 t else 0) := by
    intro f q Λ' _ hq _ hf
    have hx := nodeRows_xconst_aux hf
    refine Layer.nodeRows_mono hx le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · change q * Λ' ^ 0 * (Layer.rowG c j * R₀ ^ j) ≤
          U₀ * (2 * (A₀ * K.P)) ^ 0 * (Layer.rowG c j * (A₀ * L) ^ j)
      rw [pow_zero, pow_zero]; have := hrow0 j; gcongr
    · exact le_rfl
  have hmX0 : mt ≤ mX := by omega
  obtain ⟨hG1, hO1⟩ := hvals [d] (by simp)
  obtain ⟨_, hO0⟩ := hvals [] (by simp)
  obtain ⟨hGz, -⟩ := hvals [0] (by simp)
  have haΛ0 : 0 ≤ a * Λ₀ := by positivity
  have haΛU' : a * Λ₀ ≤ U₀ := by linarith [haΛU]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx :=
      xc _ _ _ haΛ0 haΛU' hΛ00 (Layer.nodeRows_mono hG1 le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
    refine Layer.nodeRows_congr hx one_pos fun t _ x _ ↦ ?_
    show iteratedPartialDeriv [d] (B.Th t) 0 = B.G t d
    fin_cases d <;> simp [Layer.Background.G, e] <;> rfl
  · exact xc _ _ _ ha0 haU hΛ00 (Layer.nodeRows_mono hmu le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
  · exact xc _ _ _ ha0 haU hΛ00 (Layer.nodeRows_mono hka le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
  · have hp := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ haΛ0) (fun _ ↦ ha0) hΛ00 le_rfl
        hΛ00 le_rfl hR00
        le_rfl hR00 le_rfl
      (Layer.nodeRows_mono hGz le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hrci3 le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
    have hp2 := Layer.nodeRows_const_mul ht₁τ hp 2
    have hp2' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
        2 * (iteratedPartialDeriv [0] (B.Th t) 0 * (B.rc t ^ 3)⁻¹)) i mt
        (fun j m _ ↦ (2 * (3 * c ^ 6 * (a * Λ₀ * a))) * (2 * Λ₀) ^ m *
          (Layer.rowG c j * R₀ ^ j)) := by
      grind
    have hx := xc _ _ _ (by positivity) haaΛU (by positivity) hp2'
    refine Layer.nodeRows_congr hx one_pos fun t _ x _ ↦ ?_
    change 2 * (pd 0 (B.Th t) 0 * (B.rc t ^ 3)⁻¹) = B.gz t
    have hG0 : B.G t 0 = pd 0 (B.Th t) 0 := by simp [Layer.Background.G, e]
    unfold NodeBackground.gz
    rw [hG0, div_eq_mul_inv, mul_assoc]
  · have hx :=
      xc _ _ _ haΛ0 haΛU' hΛ00 (Layer.nodeRows_mono hO1 le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
    refine Layer.nodeRows_congr hx one_pos fun t _ x _ ↦ ?_
    show iteratedPartialDeriv [d] (B.Om t) 0 = B.H t d
    fin_cases d <;> simp [NodeBackground.H, e] <;> rfl
  · have hp := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ haΛ0) (fun _ ↦ ha0) hΛ00 le_rfl
        hΛ00 le_rfl hR00
        le_rfl hR00 le_rfl
      (Layer.nodeRows_mono hO0 le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hrci le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl)
    have hx :=
      xc _ _ _ (by positivity)
          (by linarith [haaΛU, mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * c ^ 6)
               (mul_nonneg haΛ0 ha0)])
      (by positivity) hp
    refine Layer.nodeRows_congr hx one_pos fun t _ x _ ↦ ?_
    show iteratedPartialDeriv [] (B.Om t) 0 * (B.rc t)⁻¹ = B.OmC t / B.rc t
    rw [div_eq_mul_inv]; rfl

/-- Third group of node time rows of the background items of the force. -/
private theorem nodeRows_bg_itemsC_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) {A₀ : ℝ}
    (hAinv : ∀ mt, mt ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) (i + 1) mt
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hAinv3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) (i + 1) (p.M + 1)
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)))
    (hA1 : 1 ≤ A₀) (mt : ℕ) (hmt : mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2)) (d : Fin 2) :
    let U₀ := 12 * c ^ 6 * (A₀ * K.P) ^ 3
    let Sh : ℕ → ℕ → ℝ → ℝ := fun j m _ ↦
         U₀ * (2 * (A₀ * K.P)) ^ m * (Layer.rowG c j * (A₀ * L) ^ j)
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMkappa p.M t x - B.kappaC t) i mt
      (fun j m t ↦ if 1 ≤ m then Sh j m t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMkappa p.M t x) i mt Sh ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMgz p.M t x - B.gz t) i mt (fun j m t ↦
      if 1 ≤ m then Sh j m t else 0) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMOmOverR p.M t x) i mt Sh := by
  intro U₀ Sh
  have hP1 : 1 ≤ K.P := Layer.S4Const.P_one K
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hc1 : 1 ≤ c := by linarith
  set a : ℝ := A₀ * K.P with ha
  set Λ₀ : ℝ := A₀ * K.P with hΛ₀
  set R₀ : ℝ := A₀ * L
  have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le hA1 hP1
  have ha0 : 0 ≤ a := by linarith
  have hΛ00 : 0 ≤ Λ₀ := ha0
  have hR00 : 0 ≤ R₀ := by positivity
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ one_le_pow₀ hc1
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by linarith [hrow1 j]
  have hU₀ : U₀ = 12 * c ^ 6 * a ^ 3 := by change 12 * c ^ 6 * (A₀ * K.P) ^ 3 = _; rw [ha]
  set mX : ℕ := max (mt + 1) (p.M + 2)
  have hmXb : mX ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by grind
  have hmt1 : mt + 1 ≤ mX := le_max_left _ _
  have hM2X : p.M + 2 ≤ mX := le_max_right _ _
  have hM1X : p.M + 1 ≤ mX := by omega
  obtain ⟨hTh, _, hOm, hinv, hinv3, _, hrci3, _, hka, hvals⟩ :=
    nodeRows_bg_base_aux p K hwf hBT hPL ht₁ ht₁τ hc hAinv hAinv3 hA1 mX hmXb d
  have dom2 : ∀ (q : ℝ) (j m : ℕ), 0 ≤ q → q ≤ U₀ →
      q * (2 * Λ₀) ^ m * (Layer.rowG c j * R₀ ^ j) ≤ Sh j m 0 := by
    intro q j m _ hq
    change q * (2 * Λ₀) ^ m * (Layer.rowG c j * R₀ ^ j) ≤
        U₀ * (2 * (A₀ * K.P)) ^ m * (Layer.rowG c j * (A₀ * L) ^ j)
    have := hrow0 j
    gcongr
  have hc6' : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1
  have haΛ : Λ₀ = a := by rw [hΛ₀, ha]
  have ha2 : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have ha3 : a * a ≤ a ^ 3 := by nlinarith
  have h12a : a ^ 3 ≤ U₀ := by nlinarith
  have haaU : 2 * (3 * c ^ 6 * (a * a)) ≤ U₀ := by
    rw [hU₀]; have := mul_le_mul_of_nonneg_left ha3 (by positivity : (0 : ℝ) ≤ 6 * c ^ 6); linarith
  have hrc0 : ∀ t, B.rad t 0 = B.rc t := by
    intro t; simp only [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc, add_zero]
  have haΛ0 : 0 ≤ a * Λ₀ := by positivity
  have hThM := Layer.nodeRows_mono hTh le_rfl hM1X fun _ _ _ _ _ _ ↦ le_rfl
  have hOmM := Layer.nodeRows_mono hOm le_rfl hM1X fun _ _ _ _ _ _ ↦ le_rfl
  have hdThM : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd 0 (B.Th t) x) i (p.M + 1)
      (fun j m _ ↦ (a * Λ₀) * Λ₀ ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    refine Layer.nodeRows_mono (Layer.nodeRows_pd ht₁τ
        (Layer.nodeRows_mono hTh le_rfl hM2X fun _ _ _ _ _ _ ↦ le_rfl) 0) le_rfl le_rfl
      fun j _ m _ t _ ↦ le_of_eq ?_
    rw [pow_succ]; ring
  have hk0 := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ ha0) (fun _ ↦ ha0) hΛ00 le_rfl
      hΛ00 le_rfl hR00
      le_rfl hR00 le_rfl hThM hinv3
  have hg0 := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ haΛ0) (fun _ ↦ ha0) hΛ00 le_rfl
      hΛ00 le_rfl hR00
      le_rfl hR00 le_rfl hdThM hinv3
  have ho0 := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ ha0) (fun _ ↦ ha0) hΛ00 le_rfl
      hΛ00 le_rfl hR00
      le_rfl hR00 le_rfl hOmM
    (hinv (p.M + 1) le_rfl)
  have hk1 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.kappaEffN t x) i (p.M + 1)
      (fun j m _ ↦ (2 * (3 * c ^ 6 * (a * a))) * (2 * Λ₀) ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    have h2 := Layer.nodeRows_const_mul ht₁τ hk0 2
    have h2' := Layer.nodeRows_sum_aux_congr h2 fun t x ↦
      (by unfold NodeBackground.kappaEffN; rw [div_eq_mul_inv, mul_assoc] :
        2 * (B.Th t x * (B.rad t x ^ 3)⁻¹) = B.kappaEffN t x)
    refine Layer.nodeRows_mono h2' le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hg1 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.gzField t x) i (p.M + 1)
      (fun j m _ ↦ (2 * (3 * c ^ 6 * (a * Λ₀ * a))) * (2 * Λ₀) ^ m *
        (Layer.rowG c j * R₀ ^ j)) := by
    have h2 := Layer.nodeRows_const_mul ht₁τ hg0 2
    have h2' := Layer.nodeRows_sum_aux_congr h2 fun t x ↦
      (by unfold NodeBackground.gzField; rw [div_eq_mul_inv, mul_assoc] :
        2 * (pd 0 (B.Th t) x * (B.rad t x ^ 3)⁻¹) = B.gzField t x)
    refine Layer.nodeRows_mono h2' le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have ho1 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.Om t x / B.rad t x) i (p.M + 1)
      (fun j m _ ↦ (3 * c ^ 6 * (a * a)) * (2 * Λ₀) ^ m * (Layer.rowG c j * R₀ ^ j)) :=
    Layer.nodeRows_sum_aux_congr ho0 fun t x ↦ by rw [div_eq_mul_inv]
  have hTT : ∀ (h : ℝ → R2 → ℝ) (q : ℝ), 0 ≤ q →
      Layer.NodeTimeRows (Icc t₁ B.τ) h i (p.M + 1) (fun j m _ ↦
        q * (2 * Λ₀) ^ m * (Layer.rowG c j * R₀ ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ Analysis.taylorTrunc p.M (h t) x) i mt
        (fun j m _ ↦ q * (2 * Λ₀) ^ m * (Layer.rowG c j * R₀ ^ j)) := by
    intro h q hq hh
    have hT := nodeRows_taylorTrunc_aux ht₁τ hh (fun j _ _ ↦ by
      have := hrow0 j; positivity) p.M (Nat.le_succ _) mt
    refine Layer.nodeRows_mono hT le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · exact le_rfl
    · have := hrow0 j; positivity
  have hPk := hTT _ _ (by positivity) hk1
  have hPg := hTT _ _ (by positivity) hg1
  have hPo := hTT _ _ (by positivity) ho1
  have hmX0 : mt ≤ mX := by omega
  have hka' := Layer.nodeRows_mono hka le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hka'' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.kappaC t) i mt
        (fun j m _ ↦ a * (2 * Λ₀) ^ m * (Layer.rowG c j * R₀ ^ j)) := by
      refine Layer.nodeRows_mono hka' le_rfl le_rfl fun j _ m _ t _ ↦ ?_
      have := hrow0 j
      have : Λ₀ ^ m ≤ (2 * Λ₀) ^ m := pow_le_pow_left₀ hΛ00 (by linarith) m
      gcongr
    have hsub := Layer.nodeRows_sum_aux_sub ht₁τ hPk hka''
    have hv := nodeRows_weights_vanish0_aux hsub (fun t _ ↦ by
      change Analysis.taylorTrunc p.M (B.kappaEffN t) 0 - B.kappaC t = 0
      rw [node_column_ring_s_cyl_2_aux_tT0]
      simp only [NodeBackground.kappaEffN, NodeBackground.kappaC,
          NodeBackground.GamC, hrc0, sub_self])
    refine Layer.nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · refine (le_of_eq (by ring)).trans
          (dom2 (2 * (3 * c ^ 6 * (a * a)) + a) j m (by positivity) ?_)
      rw [hU₀]
      have e1 : 2 * (3 * c ^ 6 * (a * a)) ≤ 6 * c ^ 6 * a ^ 3 := by
        have := mul_le_mul_of_nonneg_left ha3 (by positivity : (0 : ℝ) ≤ 6 * c ^ 6); linarith
      have e2 : a ≤ 6 * c ^ 6 * a ^ 3 :=
        ha2.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      linarith
    · exact le_rfl
  · exact Layer.nodeRows_mono hPk le_rfl le_rfl fun j _ m _ t _ ↦ dom2 _ j m (by positivity) haaU
  · obtain ⟨hGz, -⟩ := hvals [0] (by simp)
    have hrci3' := Layer.nodeRows_mono hrci3 le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl
    have hp := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ haΛ0) (fun _ ↦ ha0) hΛ00 le_rfl
        hΛ00 le_rfl hR00
        le_rfl hR00 le_rfl
      (Layer.nodeRows_mono hGz le_rfl hmX0 fun _ _ _ _ _ _ ↦ le_rfl) hrci3'
    have hp2 := Layer.nodeRows_const_mul ht₁τ hp 2
    have hgz : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.gz t) i mt
        (fun j m _ ↦ (2 * (3 * c ^ 6 * (a * Λ₀ * a))) * (2 * Λ₀) ^ m *
          (Layer.rowG c j * R₀ ^ j)) := by
      have h2' := Layer.nodeRows_sum_aux_congr hp2 fun t _ ↦ by
        change 2 * (pd 0 (B.Th t) 0 * (B.rc t ^ 3)⁻¹) = B.gz t
        have hG0 : B.G t 0 = pd 0 (B.Th t) 0 := by simp [Layer.Background.G, e]
        unfold NodeBackground.gz
        rw [hG0, div_eq_mul_inv, mul_assoc]
      refine Layer.nodeRows_mono h2' le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have hsub := Layer.nodeRows_sum_aux_sub ht₁τ hPg hgz
    have hv := nodeRows_weights_vanish0_aux hsub (fun t _ ↦ by
      change Analysis.taylorTrunc p.M (B.gzField t) 0 - B.gz t = 0
      rw [node_column_ring_s_cyl_2_aux_tT0]
      have hG0 : B.G t 0 = pd 0 (B.Th t) 0 := by simp [Layer.Background.G, e]
      simp only [NodeBackground.gzField, NodeBackground.gz, hG0, hrc0]; ring)
    refine Layer.nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · refine (le_of_eq (by ring)).trans
          (dom2 (2 * (2 * (3 * c ^ 6 * (a * Λ₀ * a)))) j m (by positivity) ?_)
      rw [haΛ, hU₀]; have : a * a * a = a ^ 3 := by ring
      rw [this]; linarith
    · exact le_rfl
  · refine Layer.nodeRows_mono hPo le_rfl le_rfl fun j _ m _ t _ ↦ dom2 _ j m (by positivity) ?_
    linarith [haaU, mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * c ^ 6) (mul_nonneg ha0 ha0)]

/-- Node rows of the split of the background after `t₁`: the background Taylor polynomials and node
quantities that enter the force, such as `Ω_c / r_c` and `P_M(Ω / r)`, have node time rows with
constants `c ^ k P ^ 3` and rates `c ^ k P` and `c ^ k L`. -/
theorem nodeRows_bgSplit_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → ∀ (jm : ℕ), jm ≤ i →
      ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) → ∀ (d : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
          pd d (B.PMTh p.M t) x - pd d (B.PMTh 1 t) x) jm mt
          (fun j m _ ↦
            if 1 ≤
            m then
            (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
                (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU p.M t x d - B.PMU 1 t x d) jm mt
          (fun j m _ ↦
            if 2 ≤
            m then
            (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
                (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMOm p.M t) x) jm mt
          (fun j m _ ↦ (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
            (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.G t d) jm mt
          (fun j m _ ↦
            if m = 0 then (c ^ k * K.P ^ 3) * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.mu t) jm mt
          (fun j m _ ↦
            if m = 0 then (c ^ k * K.P ^ 3) * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.kappaC t) jm mt
          (fun j m _ ↦
            if m = 0 then (c ^ k * K.P ^ 3) * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.gz t) jm mt
          (fun j m _ ↦
            if m = 0 then (c ^ k * K.P ^ 3) * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMkappa p.M t x - B.kappaC t) jm mt
          (fun j m _ ↦
            if 1 ≤
            m then
            (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
                (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMkappa p.M t x) jm mt
          (fun j m _ ↦ (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
            (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMgz p.M t x - B.gz t) jm mt
          (fun j m _ ↦
            if 1 ≤
            m then
            (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
                (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU p.M t x d) jm mt
          (fun j m _ ↦
            if 1 ≤
            m then
            (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
                (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.H t d) jm mt
          (fun j m _ ↦
            if m = 0 then (c ^ k * K.P ^ 3) * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.OmC t / B.rc t) jm mt
          (fun j m _ ↦
            if m = 0 then (c ^ k * K.P ^ 3) * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMOmOverR p.M t x) jm mt
          (fun j m _ ↦ (c ^ k * K.P ^ 3) * (c ^ k * K.P) ^ m *
            (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  set κ₀ : ℝ := 2 * (g.r₀ + g.R₀ + 2) / g.r₀ with hκ₀
  have hκ1 : 1 ≤ κ₀ := by rw [hκ₀, le_div_iff₀ hr0]; linarith
  set Q : ℝ := 9 * ((g.r₀ / 2)⁻¹) ^ 3 + 3 * (g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹ + (g.r₀ / 2)⁻¹ +
      144 * κ₀ * 4 ^ (M₀ + 1) + 3 * κ₀ with hQ
  have hδ0 : 0 ≤ (g.r₀ / 2)⁻¹ := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = Nat.ceil Q + 1 := ⟨_, rfl⟩
  have hQk : Q ≤ 2 ^ k₁ := by
    have h1 : Q ≤ Nat.ceil Q := Nat.le_ceil Q
    have h2 : ((Nat.ceil Q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil Q) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ (Nat.ceil Q) ≤ 2 ^ k₁ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨10 + 3 * (12 + k₁), by omega, 2, le_rfl, 0, ?_⟩
  intro p hpβ _ κ B R K Nprev hRH _ i L hBT hPL t₁ bbar ht₁ ht₁τ _ c hc jm hjm mt hmt d
  have hM : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hwf := hRH.wf
  have hNp : 0 < Nprev := zero_lt_one.trans_le hRH.gauge.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hP1 : 1 ≤ K.P := Layer.S4Const.P_one K
  have hP0 : 0 ≤ K.P := by linarith
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hc1 : 1 ≤ c := by linarith
  set A₀ : ℝ := c ^ (12 + k₁) with hA₀
  have hc12 : (1 : ℝ) ≤ c ^ 12 := one_le_pow₀ hc1
  have h2k : (2 : ℝ) ^ k₁ ≤ c ^ k₁ := pow_le_pow_left₀ (by norm_num) hc k₁
  have hAQ : c ^ 12 * Q ≤ A₀ := by
    rw [hA₀, pow_add]; exact mul_le_mul_of_nonneg_left (hQk.trans h2k) (by positivity)
  have hQA : Q ≤ A₀ := le_trans (by nlinarith) hAQ
  have hA1 : 1 ≤ A₀ := one_le_pow₀ hc1
  have hA00 : 0 ≤ A₀ := by linarith
  have hs1 : 0 ≤ 9 * ((g.r₀ / 2)⁻¹) ^ 3 := by positivity
  have hs2 : 0 ≤ 3 * (g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹ := by positivity
  have hs4 : 0 ≤ 144 * κ₀ * 4 ^ (M₀ + 1) := by positivity
  have hQ1 : 9 * ((g.r₀ / 2)⁻¹) ^ 3 ≤ Q := by rw [hQ]; linarith
  have hQ3 : (g.r₀ / 2)⁻¹ ≤ Q := by rw [hQ]; linarith
  have hQ4 : 144 * κ₀ * 4 ^ (M₀ + 1) ≤ Q := by rw [hQ]; linarith
  have hQ5 : 3 * κ₀ ≤ Q := by rw [hQ]; linarith
  have hgrad : ∀ mt₀, mt₀ ≤ p.M + 1 → ∀ (a : ℝ), 0 ≤ a → a ≤ 4 →
      a * (36 * c ^ 12 * κ₀ * 4 ^ mt₀ * 1) ≤ A₀ := by
    intro mt₀ hmt₀ a _ ha4
    have h4' : (4 : ℝ) ^ mt₀ ≤ 4 ^ (M₀ + 1) :=
      pow_le_pow_right₀ (by norm_num) (by rw [← hM]; exact hmt₀)
    calc a * (36 * c ^ 12 * κ₀ * 4 ^ mt₀ * 1) ≤
          4 * (36 * c ^ 12 * κ₀ * 4 ^ (M₀ + 1) * 1) := by gcongr
      _ = c ^ 12 * (144 * κ₀ * 4 ^ (M₀ + 1)) := by ring
      _ ≤ c ^ 12 * Q := mul_le_mul_of_nonneg_left hQ4 (by positivity)
      _ ≤ A₀ := hAQ
  have hrate : 3 * c ^ 6 * κ₀ * L ≤ A₀ * L := by
    refine mul_le_mul_of_nonneg_right ?_ hL0
    have hc6 : c ^ 6 ≤ c ^ 12 := pow_le_pow_right₀ hc1 (by norm_num)
    calc 3 * c ^ 6 * κ₀ = c ^ 6 * (3 * κ₀) := by ring
      _ ≤ c ^ 12 * Q := mul_le_mul hc6 hQ5 (by positivity) (by positivity)
      _ ≤ A₀ := hAQ
  have hG0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  have domA : ∀ (a Λ R : ℝ) (j m : ℕ), 0 ≤ a → a ≤ A₀ → 0 ≤ Λ → Λ ≤ A₀ → 0 ≤ R → R ≤ A₀ * L →
      a * Λ ^ m * (Layer.rowG c j * R ^ j) ≤ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j) := by
    intro a Λ R j m _ ha hΛ0 hΛ hR0 hR
    have := hG0 j
    gcongr
  have hAinv : ∀ mt', mt' ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) (i + 1) mt'
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)) := by
    intro mt' hmt'
    have h := nodeRows_weights_inv_aux p K hwf hBT hL1 hPL ht₁' ht₁τ hc mt'
    simp only [← hκ₀] at h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦
        domA _ _ _ j m hδ0 (hQ3.trans hQA) (by positivity) ?_ (by positivity) hrate
    have := hgrad mt' hmt' 1 zero_le_one (by norm_num); linarith
  have hAinv3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) (i + 1) (p.M + 1)
      (fun j m _ ↦ A₀ * A₀ ^ m * (Layer.rowG c j * (A₀ * L) ^ j)) := by
    have h := (nodeRows_weights_prod_aux p K hwf hBT hL1 hPL ht₁' ht₁τ hc (p.M + 1)).1
    simp only [← hκ₀] at h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦
        domA _ _ _ j m (by positivity) ?_ (by positivity) ?_ (by positivity) hrate
    · calc 3 * c ^ 6 * (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (g.r₀ / 2)⁻¹) * (g.r₀ / 2)⁻¹) =
            c ^ 12 * (9 * ((g.r₀ / 2)⁻¹) ^ 3) := by ring
        _ ≤ c ^ 12 * Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)
        _ ≤ A₀ := hAQ
    · have := hgrad (p.M + 1) le_rfl 4 (by norm_num) le_rfl; linarith
  obtain ⟨iA1, iA2, iA3, iA4⟩ :=
    nodeRows_bg_itemsA_aux p K hwf hBT hPL ht₁' ht₁τ hc hAinv hAinv3 hA1 mt hmt d
  obtain ⟨iB1, iB2, iB3, iB4, iB5, iB6⟩ :=
    nodeRows_bg_itemsB_aux p K hwf hBT hPL ht₁' ht₁τ hc hAinv hAinv3 hA1 mt hmt d
  obtain ⟨iC1, iC2, iC3, iC4⟩ :=
    nodeRows_bg_itemsC_aux p K hwf hBT hPL ht₁' ht₁τ hc hAinv hAinv3 hA1 mt hmt d
  set ck : ℝ := c ^ (10 + 3 * (12 + k₁)) with hck
  have hck' : ck = c ^ 10 * A₀ ^ 3 := by rw [hck, pow_add, pow_mul']
  have h12c : (12 : ℝ) * c ^ 6 ≤ c ^ 10 := by
    have h24 : (2 : ℝ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
    have h16 : (12 : ℝ) ≤ c ^ 4 := by norm_num at h24; linarith
    calc (12 : ℝ) * c ^ 6 ≤ c ^ 4 * c ^ 6 := mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = c ^ 10 := by rw [← pow_add]
  have hckA : 12 * c ^ 6 * A₀ ^ 3 ≤ ck := by
    rw [hck']; exact mul_le_mul_of_nonneg_right h12c (by positivity)
  have hAck : A₀ ≤ ck := by
    have : A₀ ≤ A₀ ^ 3 := le_self_pow₀ hA1 (by norm_num)
    have h12 : (1 : ℝ) ≤ 12 * c ^ 6 := by nlinarith [one_le_pow₀ (n := 6) hc1]
    calc A₀ ≤ A₀ ^ 3 := this
      _ ≤ 12 * c ^ 6 * A₀ ^ 3 := le_mul_of_one_le_left (by positivity) h12
      _ ≤ ck := hckA
  have h2Ack : 2 * A₀ ≤ ck := by
    have hA3 : A₀ ≤ A₀ ^ 3 := le_self_pow₀ hA1 (by norm_num)
    have h12 : (2 : ℝ) ≤ 12 * c ^ 6 := by have := one_le_pow₀ (n := 6) hc1; linarith
    calc 2 * A₀ ≤ (12 * c ^ 6) * A₀ ^ 3 := mul_le_mul h12 hA3 hA00 (by positivity)
      _ ≤ ck := hckA
  have hcck : c ≤ ck := by rw [hck]; exact le_self_pow₀ hc1 (by omega)
  have hGk0 : ∀ j, 0 ≤ Layer.rowG ck j := fun j ↦ by unfold Layer.rowG; positivity
  have hrowG : ∀ j, Layer.rowG c j ≤ Layer.rowG ck j :=
    fun j ↦ Layer.timeRows_solOp_aux_rowG_mono hc1 hcck j
  have dom : ∀ (j m : ℕ), (12 * c ^ 6 * (A₀ * K.P) ^ 3) * (2 * (A₀ * K.P)) ^ m *
      (Layer.rowG c j * (A₀ * L) ^ j) ≤
      (ck * K.P ^ 3) * (ck * K.P) ^ m * (Layer.rowG ck j * (ck * L) ^ j) := by
    intro j m
    have h1 : 12 * c ^ 6 * (A₀ * K.P) ^ 3 ≤ ck * K.P ^ 3 := by
      rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hckA (by positivity)
    have h2 : (2 * (A₀ * K.P)) ^ m ≤ (ck * K.P) ^ m :=
      pow_le_pow_left₀ (by positivity)
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2Ack hP0) m
    have h3 : Layer.rowG c j * (A₀ * L) ^ j ≤ Layer.rowG ck j * (ck * L) ^ j :=
      mul_le_mul (hrowG j) (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hAck hL0) j) (by positivity) (hGk0 j)
    have := hG0 j
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
        (by positivity)
  have domIf : ∀ (P : ℕ → Prop) [DecidablePred P] (j m : ℕ),
      (if P m then
        (12 * c ^ 6 * (A₀ * K.P) ^ 3) * (2 * (A₀ * K.P)) ^ m *
         (Layer.rowG c j * (A₀ * L) ^ j) else 0) ≤
      (if P m then (ck * K.P ^ 3) * (ck * K.P) ^ m * (Layer.rowG ck j * (ck * L) ^ j) else 0) := by
    intro P _ j m; split_ifs; exacts [dom j m, le_rfl]
  have dom0 : ∀ (j m : ℕ),
      (if m =
        0 then
        (12 * c ^ 6 * (A₀ * K.P) ^ 3) * (2 * (A₀ * K.P)) ^ 0 *
         (Layer.rowG c j * (A₀ * L) ^ j) else 0) ≤
      (if m = 0 then (ck * K.P ^ 3) * (Layer.rowG ck j * (ck * L) ^ j) else 0) := by
    intro j m; split_ifs
    · have := dom j 0; simpa using this
    · exact le_rfl
  refine ⟨Layer.nodeRows_mono iA1 hjm le_rfl fun j _ m _ t _ ↦ domIf _ j m,
    Layer.nodeRows_mono iA2 hjm le_rfl fun j _ m _ t _ ↦ domIf _ j m,
    Layer.nodeRows_mono iA3 hjm le_rfl fun j _ m _ t _ ↦ dom j m,
    Layer.nodeRows_mono iB1 hjm le_rfl fun j _ m _ t _ ↦ dom0 j m,
    Layer.nodeRows_mono iB2 hjm le_rfl fun j _ m _ t _ ↦ dom0 j m,
    Layer.nodeRows_mono iB3 hjm le_rfl fun j _ m _ t _ ↦ dom0 j m,
    Layer.nodeRows_mono iB4 hjm le_rfl fun j _ m _ t _ ↦ dom0 j m,
    Layer.nodeRows_mono iC1 hjm le_rfl fun j _ m _ t _ ↦ domIf _ j m,
    Layer.nodeRows_mono iC2 hjm le_rfl fun j _ m _ t _ ↦ dom j m,
    Layer.nodeRows_mono iC3 hjm le_rfl fun j _ m _ t _ ↦ domIf _ j m,
    Layer.nodeRows_mono iA4 hjm le_rfl fun j _ m _ t _ ↦ domIf _ j m,
    Layer.nodeRows_mono iB5 hjm le_rfl fun j _ m _ t _ ↦ dom0 j m,
    Layer.nodeRows_mono iB6 hjm le_rfl fun j _ m _ t _ ↦ dom0 j m,
    Layer.nodeRows_mono iC4 hjm le_rfl fun j _ m _ t _ ↦ dom j m⟩

end Layer
end Ring
end EulerBlowup
