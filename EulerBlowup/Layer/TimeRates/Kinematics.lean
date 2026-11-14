/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Layer.TimeRates.JointSmooth

public import EulerBlowup.Layer.TimeRates.Kinematics.RowO3

/-!
# Node time rows for the shear decomposition

Helpers for the node time rows of the shear decomposition on the ring: the node time rows of the
real and imaginary parts of each amplitude term `a_k` and of the truncated amplitude
(`shearDecomp_node_rows_ring_s_for_3_aux_nodeRows_aRing`,
`shearDecomp_node_rows_ring_s_for_3_aux_nodeRows_ARing`), the comparison of the rates and the
smallness of the ratio `Θ` past a threshold in `N`
(`shearDecomp_node_rows_ring_s_for_3_aux_Theta_small`). The bridges to the phase rows give node
time rows of `∂_d X`, of `1 / (N² |∇(l X)|²)` and of the vorticity envelopes of each piece
(`shearDecomp_node_rows_ring_s_pot_3_aux_bridgeX`,
`shearDecomp_node_rows_ring_s_pot_3_aux_bridgeGrad`,
`shearDecomp_node_rows_ring_s_pot_3_aux_bridgePiece`). The time rows of the kinematics and row O3
are in `EulerBlowup.Layer.TimeRates.Kinematics.RowO3`.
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

/-- `4 8 ^ k Λ` is monotone in `k`. -/
private theorem shearDecomp_node_rows_ring_s_for_3_aux_grade_mono {Λ : ℝ} (hΛ : 0 ≤ Λ) {k K : ℕ}
    (hkK : k ≤ K) :
    4 * 8 ^ k * Λ ≤ 4 * 8 ^ K * Λ := by
  have : (8 : ℝ) ^ k ≤ 8 ^ K := pow_le_pow_right₀ (by norm_num) hkK
  nlinarith

/-- Node time rows of the real and imaginary parts of each amplitude term `a_k`, with the factor
`Θ ^ k` and spatial rate `4 8 ^ k Λ`. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_nodeRows_aRing (rg : RingGeom) (xc : ℝ → R2)
    {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm : ℕ} {Λ R N : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) (hN : 0 ≤ N) {g φ : ℝ → R2 → ℝ}
    {ag aφ ρr ρw ρrad : ℝ → ℝ} (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t) (hρr : ∀ t, 0 ≤ ρr t)
    (hρw : ∀ t, 0 ≤ ρw t)
    (hρrad : ∀ t, 0 ≤ ρrad t) {ρ : ℝ} (hρ : 0 < ρ)
    (hφs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (φ t) (Metric.ball 0 ρ))
    (hgs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (g t) (Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, N ^ 2 * Layer.gradSq (φ t) x ≠ 0)
    (hrne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, rg.radN (xc t) x ≠ 0)
    (K mt : ℕ) (A₀ Θ : ℝ → ℝ)
    (hA₀ : A₀ = fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t))
    (hΘ : Θ = fun t ↦ ρr t * (4 * 8 ^ K * Λ + 9 * c ^ 6 * N * aφ t) *
      (6 * c ^ 6 * (4 * 8 ^ K * Λ) + 9 * c ^ 12 * ρw t))
    (hg : Layer.NodeTimeRows (Icc a b) g jm (mt + 2 * K) (fun j m t ↦
      ag t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hφ0 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm (mt + 2 * K) (fun j m t ↦
      aφ t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hφ1 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm (mt + 2 * K) (fun j m t ↦
      aφ t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hr : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * Layer.gradSq (φ t) x)⁻¹) jm (mt + 2 * K)
      (fun j m t ↦ ρr t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hrad : Layer.NodeTimeRows (Icc a b) (fun t x ↦ rg.radN (xc t) x) jm (mt + 2 * K)
      (fun j m t ↦ ρrad t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hw : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (rg.radN (xc t) x)⁻¹) jm (mt + 2 * K)
      (fun j m t ↦ ρw t * Λ ^ m * (Layer.rowG c j * R ^ j))) :
    ∀ k ≤ K,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).re) jm
        (mt + 2 * (K - k))
        (fun j m t ↦ (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λ) ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).im) jm
        (mt + 2 * (K - k))
        (fun j m t ↦ (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λ) ^ m * (Layer.rowG c j * R ^ j)) := by
  have hc0 : 0 ≤ c := by linarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hO : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have hrec := fun t (ht : t ∈ Icc a b) x (hx : x ∈ Metric.ball (0 : R2) ρ) (k : ℕ) ↦
    nodeRows_vM_recipe_ring_aux_recursionR hO rg (xc t) N (hφs t ht) (hgs t ht) (hne t ht)
      (hrne t ht) hx k
  have hG := shearDecomp_node_rows_ring_s_for_3_aux_grade_one hΛ
  set G : ℝ := 4 * 8 ^ K * Λ
  have hA₀t : ∀ t, A₀ t = 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t) := fun t ↦ by rw [hA₀]
  have hΘt : ∀ t, Θ t = ρr t * (G + 9 * c ^ 6 * N * aφ t) * (6 * c ^ 6 * G + 9 * c ^ 12 * ρw t) :=
    fun t ↦ by rw [hΘ]
  have hA₀0 : ∀ t, 0 ≤ A₀ t := fun t ↦ by
    rw [hA₀t]; have := hρrad t; have := hag t; have := hρr t; positivity
  have hΘ0 : ∀ t, 0 ≤ Θ t := fun t ↦ by
    rw [hΘt]; have := hρr t; have := haφ t; have := hρw t; positivity
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero]
    have h1 := Layer.nodeRows_shp_mul hab hc hρrad hag hΛ0 le_rfl hΛ0 le_rfl hR le_rfl
        hR le_rfl hrad hg
    have h2Λ : Λ ≤ 2 * Λ := by linarith
    have h2 := Layer.nodeRows_shp_mul hab hc (fun t ↦ by
      have := hρrad t; have := hag t; positivity) hρr
      (by positivity) le_rfl hΛ0 h2Λ hR le_rfl hR le_rfl h1 hr
    constructor
    · refine Layer.nodeRows_congr
          (Layer.nodeRows_mono h2 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) hρ
          fun t ht x hx ↦ ?_
      · rw [hA₀t]; ring
      · rw [(hrec t ht x hx 0).1]
    · have hz := Layer.nodeRows_sum_aux_zero (Icc a b) jm (mt + 2 * K)
      refine Layer.nodeRows_congr (Layer.nodeRows_mono hz le_rfl le_rfl fun j _ m _ t _ ↦ ?_) hρ
          fun t ht x hx ↦ ?_
      · have := hA₀0 t; have := (hG 0).1; unfold Layer.rowG; positivity
      · rw [(hrec t ht x hx 0).2.1]
  | succ k ih =>
    intro hk
    obtain ⟨hAR, hAI⟩ := ih (Nat.le_of_succ_le hk)
    have hmt : mt + 2 * (K - k) = (mt + 2 * (K - (k + 1))) + 2 := by omega
    rw [hmt] at hAR hAI
    set mt' := mt + 2 * (K - (k + 1))
    set Gk : ℝ := 4 * 8 ^ k * Λ with hGk
    set Ak : ℝ → ℝ := fun t ↦ A₀ t * Θ t ^ k with hAk
    have hGk1 : 1 ≤ Gk := (hG k).1
    have hGk0 : 0 ≤ Gk := zero_le_one.trans hGk1
    have hΛGk : Λ ≤ Gk := (hG k).2
    have hGkG : Gk ≤ G := shearDecomp_node_rows_ring_s_for_3_aux_grade_mono hΛ0
        (Nat.le_of_succ_le hk)
    have hAk0 : ∀ t, 0 ≤ Ak t := fun t ↦ mul_nonneg (hA₀0 t) (pow_nonneg (hΘ0 t) k)
    have hAR' : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        (aRing rg (xc t) N (φ t) (g t) k x).re) jm (mt' + 2)
        (fun j m t ↦ Ak t * Gk ^ m * (Layer.rowG c j * R ^ j)) := hAR
    have hAI' : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        (aRing rg (xc t) N (φ t) (g t) k x).im) jm (mt' + 2)
        (fun j m t ↦ Ak t * Gk ^ m * (Layer.rowG c j * R ^ j)) := hAI
    have hφ0' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm (mt' + 1) (fun j m t ↦
        aφ t * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc haφ hΛ0 hΛGk hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hφ0 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hφ1' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm (mt' + 1) (fun j m t ↦
        aφ t * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc haφ hΛ0 hΛGk hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hφ1 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hφ1'' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm mt' (fun j m t ↦
        aφ t * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hφ1' le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
    have hr' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * Layer.gradSq (φ t) x)⁻¹) jm mt'
        (fun j m t ↦ ρr t * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc hρr hΛ0 hΛGk hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hr le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hw' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (rg.radN (xc t) x)⁻¹) jm mt' (fun j m t ↦
        ρw t * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc hρw hΛ0 hΛGk hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hw le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    obtain ⟨hre, him⟩ := Layer.nodeRows_parT_step hab hc hGk1 hR hN hAk0 haφ hρr hAR'
        hAI' hφ0' hφ1' hr'
    have hAR0 : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        (aRing rg (xc t) N (φ t) (g t) k x).re) jm mt'
        (fun j m t ↦ Ak t * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
          Layer.nodeRows_mono hAR' le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
    have hAI0 : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        (aRing rg (xc t) N (φ t) (g t) k x).im) jm mt'
        (fun j m t ↦ Ak t * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
          Layer.nodeRows_mono hAI' le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
    have hpdR :=
      Layer.nodeRows_pd hab (Layer.nodeRows_mono hAR' le_rfl (by omega : mt' + 1 ≤ mt' + 2)
          fun _ _ _ _ _ _ ↦ le_rfl) (1 : Fin 2)
    have hpdI :=
      Layer.nodeRows_pd hab (Layer.nodeRows_mono hAI' le_rfl (by omega : mt' + 1 ≤ mt' + 2)
          fun _ _ _ _ _ _ ↦ le_rfl) (1 : Fin 2)
    have hpdR' : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).re) x) jm mt'
        (fun j m t ↦ (Ak t * Gk) * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hpdR le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [pow_succ]; ring)
    have hpdI' : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).im) x) jm mt'
        (fun j m t ↦ (Ak t * Gk) * Gk ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hpdI le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [pow_succ]; ring)
    have hφI :=
      Layer.nodeRows_const_mul hab
        (Layer.nodeRows_shp_mul hab hc haφ hAk0 hGk0 le_rfl hGk0 le_rfl hR
          le_rfl hR le_rfl hφ1'' hAI0) N
    have hφR :=
      Layer.nodeRows_const_mul hab
        (Layer.nodeRows_shp_mul hab hc haφ hAk0 hGk0 le_rfl hGk0 le_rfl hR
          le_rfl hR le_rfl hφ1'' hAR0) N
    have hDk0 : ∀ t, 0 ≤ Ak t * Gk + |N| * (3 * c ^ 6 * (aφ t * Ak t)) := fun t ↦ by
      have := hAk0 t; have := haφ t; positivity
    have hbrR : Layer.NodeTimeRows (Icc a b)
        (fun t x ↦ pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).re) x -
          N * (pd 1 (φ t) x * (aRing rg (xc t) N (φ t) (g t) k x).im))
        jm mt' (fun j m t ↦ (Ak t * Gk + |N| * (3 * c ^ 6 * (aφ t * Ak t))) * (2 * Gk) ^ m *
          (Layer.rowG c j * R ^ j)) := by
      refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_sub hab hpdR' hφI) le_rfl le_rfl
          fun j _ m _ t _ ↦ ?_
      have h1 : Gk ^ m ≤ (2 * Gk) ^ m := pow_le_pow_left₀ hGk0 (by linarith) m
      have h2 : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
      have h3 : 0 ≤ Ak t * Gk := mul_nonneg (hAk0 t) hGk0
      nlinarith [mul_nonneg h3 h2,
          mul_nonneg (mul_nonneg (abs_nonneg N) (by have := haφ t; have := hAk0 t; positivity :
        (0 : ℝ) ≤ 3 * c ^ 6 * (aφ t * Ak t))) h2]
    have hbrI : Layer.NodeTimeRows (Icc a b)
        (fun t x ↦ pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).im) x +
          N * (pd 1 (φ t) x * (aRing rg (xc t) N (φ t) (g t) k x).re))
        jm mt' (fun j m t ↦ (Ak t * Gk + |N| * (3 * c ^ 6 * (aφ t * Ak t))) * (2 * Gk) ^ m *
          (Layer.rowG c j * R ^ j)) := by
      refine Layer.nodeRows_mono (Layer.nodeRows_add hab hpdI' hφR) le_rfl le_rfl
          fun j _ m _ t _ ↦ ?_
      have h1 : Gk ^ m ≤ (2 * Gk) ^ m := pow_le_pow_left₀ hGk0 (by linarith) m
      have h2 : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
      have h3 : 0 ≤ Ak t * Gk := mul_nonneg (hAk0 t) hGk0
      nlinarith [mul_nonneg h3 h2,
          mul_nonneg (mul_nonneg (abs_nonneg N) (by have := haφ t; have := hAk0 t; positivity :
        (0 : ℝ) ≤ 3 * c ^ 6 * (aφ t * Ak t))) h2]
    have h2G : Gk ≤ 2 * Gk := by linarith
    have hWR1 := Layer.nodeRows_shp_mul hab hc hρw hDk0 hGk0 h2G (by positivity) le_rfl hR le_rfl hR
        le_rfl hw' hbrR
    have hWI1 := Layer.nodeRows_shp_mul hab hc hρw hDk0 hGk0 h2G (by positivity) le_rfl hR le_rfl hR
        le_rfl hw' hbrI
    have hE0 : ∀ t, 0 ≤ 3 * c ^ 6 * (ρw t * (Ak t * Gk + |N| * (3 * c ^ 6 * (aφ t * Ak t)))) :=
      fun t ↦ by
      have := hρw t; have := hDk0 t; positivity
    have hWR := Layer.nodeRows_shp_mul hab hc hE0 hρr (by positivity) (le_refl (2 * (2 * Gk))) hGk0
        (by linarith) hR le_rfl hR le_rfl hWR1 hr'
    have hWI := Layer.nodeRows_shp_mul hab hc hE0 hρr (by positivity) (le_refl (2 * (2 * Gk))) hGk0
        (by linarith) hR le_rfl hR le_rfl hWI1 hr'
    have hstep : ∀ t, 6 * c ^ 6 * ρr t * Ak t * Gk * (Gk + 9 * c ^ 6 * N * aφ t) +
        3 * c ^ 6 * (3 * c ^ 6 * (ρw t * (Ak t * Gk + |N| * (3 * c ^ 6 * (aφ t * Ak t)))) * ρr t) ≤
          Ak t * Θ t := by
      intro t
      have hρr0 := hρr t; have haφ0 := haφ t; have hρw0 := hρw t; have hA0 := hAk0 t
      have hNabs : |N| = N := abs_of_nonneg hN
      rw [hNabs, hΘt]
      have h2 : Ak t * Gk + N * (3 * c ^ 6 * (aφ t * Ak t)) ≤
          Ak t * (G + 9 * c ^ 6 * N * aφ t) := by
        nlinarith [mul_nonneg hA0 (mul_nonneg hN haφ0), pow_nonneg hc0 6,
            mul_nonneg hA0 (sub_nonneg.2 hGkG)]
      calc 6 * c ^ 6 * ρr t * Ak t * Gk * (Gk + 9 * c ^ 6 * N * aφ t) +
            3 * c ^ 6 * (3 * c ^ 6 * (ρw t * (Ak t * Gk + N * (3 * c ^ 6 * (aφ t * Ak t)))) * ρr t)
          ≤ 6 * c ^ 6 * ρr t * Ak t * G * (G + 9 * c ^ 6 * N * aφ t) +
            3 * c ^ 6 * (3 * c ^ 6 * (ρw t * (Ak t * (G + 9 * c ^ 6 * N * aφ t))) * ρr t) := by
            gcongr
        _ = Ak t * (ρr t * (G + 9 * c ^ 6 * N * aφ t) * (6 * c ^ 6 * G + 9 * c ^ 12 * ρw t)) := by
          ring
    have hshape : ∀ j m t,
        6 * c ^ 6 * ρr t * Ak t * Gk * (Gk + 9 * c ^ 6 * N * aφ t) * (4 * Gk) ^ m *
          (Layer.rowG c j * R ^ j) +
          3 * c ^ 6 *
            (3 * c ^ 6 * (ρw t * (Ak t * Gk + |N| * (3 * c ^ 6 * (aφ t * Ak t)))) * ρr t) *
            (2 * (2 * (2 * Gk))) ^ m * (Layer.rowG c j * R ^ j) ≤
        (A₀ t * Θ t ^ (k + 1)) * (4 * 8 ^ (k + 1) * Λ) ^ m * (Layer.rowG c j * R ^ j) := by
      intro j m t
      have e8 : (2 * (2 * (2 * Gk))) = 4 * 8 ^ (k + 1) * Λ := by
        simp only [hGk]; rw [pow_succ]; ring
      have h48 : (4 * Gk) ^ m ≤ (4 * 8 ^ (k + 1) * Λ) ^ m := by
        rw [← e8]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
      have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
      have hP0 : 0 ≤ 6 * c ^ 6 * ρr t * Ak t * Gk * (Gk + 9 * c ^ 6 * N * aφ t) := by
        have := hρr t; have := hAk0 t; have := haφ t; positivity
      have eA : A₀ t * Θ t ^ (k + 1) = Ak t * Θ t := by simp only [hAk]; rw [pow_succ]; ring
      rw [e8, eA]
      have hg0 : 0 ≤ (4 * 8 ^ (k + 1) * Λ) ^ m := by positivity
      nlinarith [mul_nonneg hP0 hrow, h48,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hstep t) hg0) hrow,
        mul_nonneg (mul_nonneg hP0 (sub_nonneg.2 h48)) hrow]
    constructor
    · refine Layer.nodeRows_congr
          (Layer.nodeRows_mono (Layer.nodeRows_sum_aux_sub hab hre hWR) le_rfl le_rfl
        fun j _ m _ t _ ↦ hshape j m t) hρ fun t ht x hx ↦ ?_
      rw [(hrec t ht x hx k).2.2.1]; ring
    · refine Layer.nodeRows_congr
          (Layer.nodeRows_mono (Layer.nodeRows_sum_aux_sub hab him hWI) le_rfl le_rfl
        fun j _ m _ t _ ↦ hshape j m t) hρ fun t ht x hx ↦ ?_
      rw [(hrec t ht x hx k).2.2.2]; ring

/-- Node time rows of the truncated amplitude, summing those of its terms. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_nodeRows_ARing (rg : RingGeom) (xc : ℝ → R2)
    {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm mt K : ℕ} {Λ R N : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    {g φ : ℝ → R2 → ℝ} {A₀ Θ : ℝ → ℝ}
    (hA₀0 : ∀ t, 0 ≤ A₀ t) (hΘ0 : ∀ t, 0 ≤ Θ t)
    (hk : ∀ k ≤ K,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).re) jm mt
        (fun j m t ↦ (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λ) ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).im) jm mt
        (fun j m t ↦ (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λ) ^ m * (Layer.rowG c j * R ^ j))) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ (ARing rg (xc t) N (φ t) (g t) K x).re) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), A₀ t * Θ t ^ k) * (4 * 8 ^ K * Λ) ^ m *
        (Layer.rowG c j * R ^ j)) ∧
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ (ARing rg (xc t) N (φ t) (g t) K x).im) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), A₀ t * Θ t ^ k) * (4 * 8 ^ K * Λ) ^ m *
        (Layer.rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hmem : ∀ k ∈ Finset.range (K + 1), k ≤ K :=
    fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm : ∀ k ∈ Finset.range (K + 1), ∀ j m t,
      (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λ) ^ m * (Layer.rowG c j * R ^ j) ≤
        (A₀ t * Θ t ^ k) * (4 * 8 ^ K * Λ) ^ m * (Layer.rowG c j * R ^ j) := by
    intro k hk j m t
    have h4 : (4 * 8 ^ k * Λ) ^ m ≤ (4 * 8 ^ K * Λ) ^ m :=
      pow_le_pow_left₀ (by positivity)
        (shearDecomp_node_rows_ring_s_for_3_aux_grade_mono hΛ0 (hmem k hk)) m
    have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4 (mul_nonneg (hA₀0 t) (pow_nonneg (hΘ0 t) k))) hrow
  constructor
  · have hs := Layer.nodeRows_sum hab (Finset.range (K + 1)) (fun k hk' ↦ (hk k (hmem k hk')).1)
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range (K + 1), (aRing rg (xc t) N (φ t) (g t) k x).re) =
          (ARing rg (xc t) N (φ t) (g t) K x).re
      unfold ARing; rw [Complex.re_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k hk' j m t
  · have hs := Layer.nodeRows_sum hab (Finset.range (K + 1)) (fun k hk' ↦ (hk k (hmem k hk')).2)
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range (K + 1), (aRing rg (xc t) N (φ t) (g t) k x).im) =
          (ARing rg (xc t) N (φ t) (g t) K x).im
      unfold ARing; rw [Complex.im_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k hk' j m t

/-- `1 ≤ 2 r₀⁻¹ (9 r₀ / 8 + 1)`. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_kw_one (g : RingGeom) :
    1 ≤ (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := by
  have hr := g.r₀_pos
  rw [show 2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1) = 9 / 4 + 2 * g.r₀⁻¹ by field_simp; ring]
  have : 0 ≤ 2 * g.r₀⁻¹ := by positivity
  linarith

/-- Comparison of the time-row rates used in the shear decomposition. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_rates (g : RingGeom) {c : ℝ} (hc : 2 ≤ c)
    {L P bbar σ : ℝ} (hL : 1 ≤ L)
    (hP2L : P ^ 2 ≤ L) (hb : 0 ≤ bbar) (hσ : 0 ≤ σ) :
    0 ≤ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * σ)) ∧ c * (L + bbar * σ) ≤
      (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * σ)) ∧
      L + P ^ 2 ≤ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * σ)) ∧
    18 * c ^ 12 * (L + P ^ 2) ≤ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * σ)) ∧
    L ≤ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * σ)) ∧
    3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L ≤
    (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * σ)) := by
  have hkw := shearDecomp_node_rows_ring_s_for_3_aux_kw_one g
  have hkw0 : 0 ≤ (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := by linarith
  set L' := L + bbar * σ
  have hLL' : L ≤ L' := le_add_of_nonneg_right (mul_nonneg hb hσ)
  have hL'0 : 0 ≤ L' := by linarith
  have hc12 : (1 : ℝ) ≤ c ^ 12 := one_le_pow₀ (by linarith)
  have hc7 : (1 : ℝ) ≤ c ^ 7 := one_le_pow₀ (by linarith)
  have e13 : c ^ 13 = c ^ 12 * c := by ring
  have hA : 36 * c ^ 12 ≤ 36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := by
    rw [e13]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c ^ 12) hkw0]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have hcc : c ≤ c ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
    have : c ≤ 36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hL'0
  · have h1 : L + P ^ 2 ≤ 2 * L' := by linarith
    have h2 : 2 * L' ≤ 36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L' := by nlinarith
    linarith
  · have h1 : 18 * c ^ 12 * (L + P ^ 2) ≤ 36 * c ^ 12 * L' := by nlinarith
    have h2 : 36 * c ^ 12 * L' ≤ 36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L' :=
      mul_le_mul_of_nonneg_right hA hL'0
    linarith
  · have h36 : (1 : ℝ) ≤ 36 * c ^ 12 := by nlinarith
    have : (1 : ℝ) ≤ 36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := h36.trans hA
    nlinarith
  · have h1 : 3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) ≤
        36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := by
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * c ^ 6) hkw0)
        (by linarith : (0 : ℝ) ≤ L' - L)]

/-- Arithmetic absorbing the squared spatial rate into a power of `log N`. -/
private theorem shearDecomp_node_rows_ring_s_for_3_aux_Gsq (g : RingGeom) {c Cg : ℝ}
    (hc : 2 ≤ c) (K : ℕ)
    (p : Layer.LayerParams) (hlog : 1 ≤ Real.log p.N) (hNpos : 0 < p.N) {MX P : ℝ} (hMX0 : 0 ≤ MX)
    (hMX : MX ≤ Real.log p.N ^ (2 * Cg))
    (hP0 : 0 ≤ P) (hP : P ≤ Real.log p.N ^ Cg) (Λc : ℝ)
    (hΛc : Λc = (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K))) *
    (Real.log p.N ^ c * Layer.lamPow p 1 * MX * P)) :
    (4 * 8 ^ K * Λc) ^ 2 ≤
      (4 * 8 ^ K * (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K)))) ^ 2 * Real.log p.N ^
      (2 * c + 6 * Cg) * p.N ^ (4 * p.β) := by
  have hkw := shearDecomp_node_rows_ring_s_for_3_aux_kw_one g
  set Cc : ℝ :=
    (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K)))
  have hL : 0 ≤ Real.log p.N := by linarith
  have hG : 4 * 8 ^ K * Λc = 4 * 8 ^ K * Cc * (Real.log p.N ^ c * Layer.lamPow p 1 * MX * P) := by
    rw [hΛc]; ring
  have hlam : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; norm_num
  have hX : Real.log p.N ^ c * Layer.lamPow p 1 * MX * P ≤
      Real.log p.N ^ (c + 3 * Cg) * p.N ^ (2 * p.β) := by
    rw [hlam]
    have h1 : Real.log p.N ^ c * MX * P ≤ Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) *
        Real.log p.N ^ Cg :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMX (Real.rpow_nonneg hL _)) hP hP0
        (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hL _))
    have h2 : Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg =
        Real.log p.N ^ (c + 3 * Cg) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
    have h3 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
    calc Real.log p.N ^ c * p.N ^ (2 * p.β) * MX * P =
          (Real.log p.N ^ c * MX * P) * p.N ^ (2 * p.β) := by ring
      _ ≤ Real.log p.N ^ (c + 3 * Cg) * p.N ^ (2 * p.β) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 h3
  have hX0 : 0 ≤ Real.log p.N ^ c * Layer.lamPow p 1 * MX * P := by cas
  have hsq : (Real.log p.N ^ (c + 3 * Cg) * p.N ^ (2 * p.β)) ^ 2 =
      Real.log p.N ^ (2 * c + 6 * Cg) * p.N ^ (4 * p.β) := by
    rw [mul_pow, ← Real.rpow_natCast (Real.log p.N ^ (c + 3 * Cg)) 2,
        ← Real.rpow_natCast (p.N ^ (2 * p.β)) 2,
      ← Real.rpow_mul hL, ← Real.rpow_mul hNpos.le]; push_cast; ring_nf
  rw [hG, mul_pow]
  calc (4 * 8 ^ K * Cc) ^ 2 * (Real.log p.N ^ c * Layer.lamPow p 1 * MX * P) ^ 2
      ≤ (4 * 8 ^ K * Cc) ^ 2 * (Real.log p.N ^ (c + 3 * Cg) * p.N ^ (2 * p.β)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hX 2) (by positivity)
    _ = _ := by rw [hsq]; ring

/-- Past a threshold in `N`, the ratio `Θ = 120 c¹⁸ (1 + 3 / r₀) γ* (4 8 ^ K Λc)² / (N l)` of
consecutive amplitude terms is at most 1. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_Theta_small (g : RingGeom) {c Cg β : ℝ} (hc : 2 ≤ c)
    (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (K : ℕ) :
    ∃ Nθ : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nθ ≤ p.N → ∀ (MX P : ℝ), 0 ≤ P → P ≤ p.gauge Cg →
      0 ≤ p.gammaStar → p.gammaStar ≤ p.gauge Cg → 0 ≤ MX → MX ≤ p.gauge Cg ^ 2 →
      ∀ Λc : ℝ, Λc = (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K))) *
        (Real.log p.N ^ c * Layer.lamPow p 1 * MX * P) → ∀ l : ℝ, 1 ≤ l →
      120 * c ^ 18 * (1 + 3 / g.r₀) * p.gammaStar * (4 * 8 ^ K * Λc) ^ 2 / (p.N * l) ≤ 1 := by
  set Cc : ℝ :=
    (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K)))
  set A : ℝ := 120 * c ^ 18 * (1 + 3 / g.r₀) * (4 * 8 ^ K * Cc) ^ 2 with hA
  have hr := g.r₀_pos
  have hA0 : 0 ≤ A := by positivity
  have hb : 0 < (1 - 4 * β) / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := Layer.exists_log_rpow_le_rpow (2 * c + 7 * Cg) hb
  refine ⟨max N₁ (max (Real.exp 1) (A ^ (2 / (1 - 4 * β)) + 1)), ?_⟩
  intro p hpβ hN MX P hP0 hP _ hγ hMX0 hMX Λc hΛc l hl
  have hN1 : N₁ ≤ p.N := le_trans (le_max_left _ _) hN
  have hNe : Real.exp 1 ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNA : A ^ (2 / (1 - 4 * β)) ≤ p.N := by grind
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hL : 0 ≤ Real.log p.N := by linarith
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hMX' : MX ≤ Real.log p.N ^ (2 * Cg) := by
    rw [hgauge, ← Real.rpow_natCast, ← Real.rpow_mul hL] at hMX; convert hMX using 2; ring
  have hP' : P ≤ Real.log p.N ^ Cg := hgauge ▸ hP
  have hG2 := shearDecomp_node_rows_ring_s_for_3_aux_Gsq g hc K p hlog hNpos hMX0
      hMX' hP0 hP' Λc hΛc
  rw [hpβ] at hG2
  have hγ' : p.gammaStar ≤ Real.log p.N ^ Cg := hgauge ▸ hγ
  have hnum : 120 * c ^ 18 * (1 + 3 / g.r₀) * p.gammaStar * (4 * 8 ^ K * Λc) ^ 2 ≤
      A * (Real.log p.N ^ (2 * c + 7 * Cg) * p.N ^ (4 * β)) := by
    have h0 : 0 ≤ 120 * c ^ 18 * (1 + 3 / g.r₀) := by positivity
    have e : Real.log p.N ^ Cg * (Real.log p.N ^ (2 * c + 6 * Cg) * p.N ^ (4 * β)) =
        Real.log p.N ^ (2 * c + 7 * Cg) * p.N ^ (4 * β) := by
      rw [← mul_assoc, ← Real.rpow_add (by linarith)]; ring_nf
    calc 120 * c ^ 18 * (1 + 3 / g.r₀) * p.gammaStar * (4 * 8 ^ K * Λc) ^ 2
        ≤ 120 * c ^ 18 * (1 + 3 / g.r₀) * Real.log p.N ^ Cg *
          ((4 * 8 ^ K * Cc) ^ 2 * Real.log p.N ^ (2 * c + 6 * Cg) * p.N ^ (4 * β)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hγ' h0) hG2 (by positivity) (by positivity)
      _ = A * (Real.log p.N ^ (2 * c + 7 * Cg) * p.N ^ (4 * β)) := by rw [hA, ← e]; ring
  have h1 := hN₁ p.N hN1
  have hA1 : A ≤ p.N ^ ((1 - 4 * β) / 2) := by
    rcases le_or_gt A 1 with hA1 | _
    · exact hA1.trans (Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ)]) hb.le)
    · have h2 : (A ^ (2 / (1 - 4 * β))) ^ ((1 - 4 * β) / 2) ≤ p.N ^ ((1 - 4 * β) / 2) :=
        Real.rpow_le_rpow (by positivity) hNA hb.le
      rw [← Real.rpow_mul hA0] at h2
      have hne : (1 - 4 * β) ≠ 0 := ne_of_gt (by linarith)
      have : 2 / (1 - 4 * β) * ((1 - 4 * β) / 2) = 1 := by field_simp
      rw [this, Real.rpow_one] at h2
      exact h2
  have hden : 0 < p.N * l := by positivity
  rw [div_le_one hden]
  have hNl : p.N ≤ p.N * l := le_mul_of_one_le_right hNpos.le hl
  have hkey : A * (Real.log p.N ^ (2 * c + 7 * Cg) * p.N ^ (4 * β)) ≤ p.N := by
    have h3 : A * (Real.log p.N ^ (2 * c + 7 * Cg) * p.N ^ (4 * β)) ≤
        p.N ^ ((1 - 4 * β) / 2) * (p.N ^ ((1 - 4 * β) / 2) * p.N ^ (4 * β)) :=
      mul_le_mul hA1 (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)) (by positivity)
        (Real.rpow_nonneg hNpos.le _)
    have h4 : p.N ^ ((1 - 4 * β) / 2) * (p.N ^ ((1 - 4 * β) / 2) * p.N ^ (4 * β)) = p.N := by cas
    linarith
  linarith

/-- Past a threshold, `(log N) ^ c γ*³ MX P (4 8 ^ K Λc)² / N` is at most a constant times a
negative power of `N`. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_Gsq_absorb (g : RingGeom) {c Cg β : ℝ} (hc : 2 ≤ c)
    (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (K : ℕ) :
    ∃ Nab : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nab ≤ p.N → ∀ (MX P : ℝ), 0 ≤ P →
    P ≤ p.gauge Cg →
      0 ≤ p.gammaStar → p.gammaStar ≤ p.gauge Cg → 0 ≤ MX → MX ≤ p.gauge Cg ^ 2 →
      ∀ Λc : ℝ, Λc = (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K))) *
        (Real.log p.N ^ c * Layer.lamPow p 1 * MX * P) →
      Real.log p.N ^ c * p.gammaStar ^ 3 * MX * P * (4 * 8 ^ K * Λc) ^ 2 / p.N ≤
        (4 * 8 ^ K * (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K)))) ^ 2 * p.N ^
          (-(4 * p.β + p.β / 2)) := by
  set Cc : ℝ :=
    (c * (432 * c ^ 18 * 4 ^ (2 + 2 * K) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (2 + 2 * K)))
  have hkw := shearDecomp_node_rows_ring_s_for_3_aux_kw_one g
  have hb : 0 < 1 - 17 / 2 * β := by linarith
  obtain ⟨N₁, hN₁⟩ := Layer.exists_log_rpow_le_rpow (3 * c + 12 * Cg) hb
  refine ⟨max N₁ (Real.exp 1), ?_⟩
  intro p hpβ hN MX P hP0 hP hγ0 hγ hMX0 hMX Λc hΛc
  have hN1 : N₁ ≤ p.N := le_trans (le_max_left _ _) hN
  have hNe : Real.exp 1 ≤ p.N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hL : 0 ≤ Real.log p.N := by linarith
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hMX' : MX ≤ Real.log p.N ^ (2 * Cg) := by
    rw [hgauge, ← Real.rpow_natCast, ← Real.rpow_mul hL] at hMX; convert hMX using 2; ring
  have hP' : P ≤ Real.log p.N ^ Cg := hgauge ▸ hP
  have hγ' : p.gammaStar ≤ Real.log p.N ^ Cg := hgauge ▸ hγ
  have hG2 := shearDecomp_node_rows_ring_s_for_3_aux_Gsq g hc K p hlog hNpos hMX0
      hMX' hP0 hP' Λc hΛc
  have hC2 : 0 ≤ (4 * 8 ^ K * Cc) ^ 2 := by positivity
  have hγ3 : p.gammaStar ^ 3 ≤ Real.log p.N ^ (3 * Cg) := by
    calc p.gammaStar ^ 3 ≤ (Real.log p.N ^ Cg) ^ 3 := pow_le_pow_left₀ hγ0 hγ' 3
      _ = Real.log p.N ^ (3 * Cg) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; ring_nf
  have hnum : Real.log p.N ^ c * p.gammaStar ^ 3 * MX * P * (4 * 8 ^ K * Λc) ^ 2 ≤
      (4 * 8 ^ K * Cc) ^ 2 * (Real.log p.N ^ (3 * c + 12 * Cg) * p.N ^ (4 * p.β)) := by
    have e : Real.log p.N ^ c * Real.log p.N ^ (3 * Cg) * Real.log p.N ^ (2 * Cg) *
        Real.log p.N ^ Cg *
        Real.log p.N ^ (2 * c + 6 * Cg) = Real.log p.N ^ (3 * c + 12 * Cg) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
          ← Real.rpow_add (by linarith),
        ← Real.rpow_add (by linarith)]; ring_nf
    have hl0 : ∀ a : ℝ, 0 ≤ Real.log p.N ^ a := fun a ↦ Real.rpow_nonneg hL a
    calc Real.log p.N ^ c * p.gammaStar ^ 3 * MX * P * (4 * 8 ^ K * Λc) ^ 2
        ≤ Real.log p.N ^ c * Real.log p.N ^ (3 * Cg) * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg *
            ((4 * 8 ^ K * Cc) ^ 2 * Real.log p.N ^ (2 * c + 6 * Cg) * p.N ^ (4 * p.β)) := by
          apply mul_le_mul _ hG2 (by positivity)
              (by have := hl0 c; have := hl0 (3*Cg); have := hl0 (2*Cg); have := hl0 Cg; positivity)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hγ3 (hl0 c)) hMX' hMX0
              (by have := hl0 c; have := hl0 (3*Cg); positivity))
            hP' hP0 (by have := hl0 c; have := hl0 (3*Cg); have := hl0 (2*Cg); positivity)
      _ = (4 * 8 ^ K * Cc) ^ 2 * (Real.log p.N ^ (3 * c + 12 * Cg) * p.N ^ (4 * p.β)) := by
        rw [← e]; ring
  have h1 := hN₁ p.N hN1
  rw [div_le_iff₀ hNpos]
  have hrhs : (4 * 8 ^ K * Cc) ^ 2 * (Real.log p.N ^ (3 * c + 12 * Cg) * p.N ^ (4 * p.β)) ≤
      (4 * 8 ^ K * Cc) ^ 2 * p.N ^ (-(4 * p.β + p.β / 2)) * p.N := by
    have h2 : Real.log p.N ^ (3 * c + 12 * Cg) * p.N ^ (4 * p.β) ≤
        p.N ^ (1 - 17 / 2 * β) * p.N ^ (4 * p.β) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
    have h3 : p.N ^ (1 - 17 / 2 * β) * p.N ^ (4 * p.β) = p.N ^ (-(4 * p.β + p.β / 2)) * p.N := by
      rw [← Real.rpow_add hNpos, hpβ]
      conv_rhs => rw [← Real.rpow_one p.N, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      ring_nf
    calc (4 * 8 ^ K * Cc) ^ 2 * (Real.log p.N ^ (3 * c + 12 * Cg) * p.N ^ (4 * p.β))
        ≤ (4 * 8 ^ K * Cc) ^ 2 * (p.N ^ (-(4 * p.β + p.β / 2)) * p.N) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hC2
      _ = _ := by ring
  exact hnum.trans hrhs

/-- Bridge to the phase rows: time rows of the normalised wave vector and node time rows of `∂_d X`
after `t₁`. -/
theorem shearDecomp_node_rows_ring_s_pot_3_aux_bridgeX (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) {c₀ c L MX t₁ : ℝ} {i : ℕ}
    (hc₀ : 1 ≤ c₀) (hc : c₀ ≤ c) (hMX : 1 ≤ MX) (hP : 1 ≤ K'.P) (hL : 0 ≤ L)
    (h : ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) ∧ ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧
      (∀ (j' : ℕ), ∀ t ∈ Icc t₁ B.τ,
        iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t =
          iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t) ∧
      (∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c₀ j' * L ^ j' * ‖R.xiN t‖) ∧
      ∀ (mt : ℕ) (d : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) mt
        (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K'.P) ^ m * (Layer.rowG c₀ j * (L + K'.P ^ 2) ^ j))) :
    ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) ∧ ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧ 1 ≤ MX ∧
    (∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
        Layer.rowG c j' * L ^ j' * ‖R.xiN t‖) ∧
    ∀ (mt : ℕ) (d : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) mt
      (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K'.P) ^ m * (Layer.rowG c j * (L + K'.P ^ 2) ^ j)) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  have hrow : ∀ j, Layer.rowG c₀ j ≤ Layer.rowG c j :=
    fun j ↦ Layer.timeRows_solOp_aux_rowG_mono hc₀ hc j
  refine ⟨h1, h2, hMX, fun j' hj' t ht ↦ (h4 j' hj' t ht).trans ?_, fun mt d ↦ ?_⟩
  · have : 0 ≤ L ^ j' * ‖R.xiN t‖ := by positivity
    calc Layer.rowG c₀ j' * L ^ j' * ‖R.xiN t‖ = Layer.rowG c₀ j' * (L ^ j' * ‖R.xiN t‖) := by ring
      _ ≤ Layer.rowG c j' * (L ^ j' * ‖R.xiN t‖) := mul_le_mul_of_nonneg_right (hrow j') this
      _ = _ := by ring
  · refine Layer.nodeRows_mono (h5 mt d) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have : 0 ≤ ‖R.xiN t‖ * (2 * MX * K'.P) ^ m := by positivity
    have : 0 ≤ (L + K'.P ^ 2) ^ j := by positivity
    gcongr
    exact hrow j

/-- Node time rows of `1 / (N² |∇(l X)|²)`. -/
theorem shearDecomp_node_rows_ring_s_pot_3_aux_bridgeGrad (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) {c₀ c L MX t₁ : ℝ} {i : ℕ}
    (hc₀ : 1 ≤ c₀) (hc : c₀ ≤ c) (hMX : 1 ≤ MX) (hP : 1 ≤ K'.P) (hL : 0 ≤ L)
    (h : (∀ t ∈ Icc t₁ B.τ, Layer.gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖) ∧
      (∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        Layer.gradSq (R.X t) x ≠ 0) ∧
      ∀ (l : ℕ), 1 ≤ l → ∀ (mt : ℕ),
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
          (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) mt
          (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
            (432 * c₀ ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m *
            (Layer.rowG c₀ j * (18 * c₀ ^ 12 * (L + K'.P ^ 2)) ^ j))) :
    (∀ t ∈ Icc t₁ B.τ, Layer.gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖) ∧
    (∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      Layer.gradSq (R.X t) x ≠ 0) ∧
    ∀ (l : ℕ), 1 ≤ l → ∀ (mt : ℕ),
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) mt
        (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
          (432 * c ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m *
          (Layer.rowG c j * (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hrow : ∀ j, Layer.rowG c₀ j ≤ Layer.rowG c j :=
    fun j ↦ Layer.timeRows_solOp_aux_rowG_mono hc₀ hc j
  have hc00 : 0 ≤ c₀ := by linarith
  have h18 : c₀ ^ 18 ≤ c ^ 18 := pow_le_pow_left₀ hc00 hc 18
  have h12 : c₀ ^ 12 ≤ c ^ 12 := pow_le_pow_left₀ hc00 hc 12
  refine ⟨h1, h2, fun l hl mt ↦ Layer.nodeRows_mono (h3 l hl mt) le_rfl le_rfl fun j _ m _ t _ ↦ ?_⟩
  have hA : (432 * c₀ ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m ≤
      (432 * c ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m := by
    apply pow_le_pow_left₀ (by positivity); gcongr
  have hB : (18 * c₀ ^ 12 * (L + K'.P ^ 2)) ^ j ≤ (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j := by
    apply pow_le_pow_left₀ (by positivity); gcongr
  have h0 : 0 ≤ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ := by positivity
  have hr0 : 0 ≤ Layer.rowG c₀ j := by unfold Layer.rowG; positivity
  calc (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ * (432 * c₀ ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m *
        (Layer.rowG c₀ j * (18 * c₀ ^ 12 * (L + K'.P ^ 2)) ^ j)
      ≤ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ * (432 * c ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m *
        (Layer.rowG c j * (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA h0)
            (mul_le_mul (hrow j) hB (by positivity) (hr0.trans (hrow j)))
          (by positivity) (by positivity)

/-- Node time rows of the vorticity envelopes of piece `n`:
`|ν l| c (log N) ^ c envScale n (c (log N) ^ c λ) ^ m rowG c j (c (L + b σ)) ^ j`. -/
theorem shearDecomp_node_rows_ring_s_pot_3_aux_bridgePiece (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) {c₀ c L bbar t₁ : ℝ} {i n l : ℕ} {q : Fin 2}
    (htIn : B.tIn ≤ t₁) (hc₀ : 1 ≤ c₀) (hc : c₀ ≤ c) (hlog : 1 ≤ Real.log p.N) (hN : 1 ≤ p.N)
    (hLb : 0 ≤ L + bbar * B.sigma κ) (henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n t)
    (hJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev n).om.g l q z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ))
    (h : ∀ (w : List (Fin 2)), w.length ≤ 2 * p.M + 3 → ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w ((piece Pr p R Nprev n).om.g l q s) 0)
          (Icc t₁ B.τ) t| ≤
        B.nu κ p.N * l * (Layer.rowG c₀ j' * Real.log p.N ^ c₀ * (L + bbar * B.sigma κ) ^ j' *
          (envScale p R n t * Layer.lamPow p w.length))) :
    ∀ mt ≤ 2 * p.M + 3,
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l q) (i + 1) mt
        (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n t) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  intro mt hmt
  have hc1 : 1 ≤ c := hc₀.trans hc
  have hc0 : 0 ≤ c := by linarith
  have hNpos : 0 < p.N := by linarith
  have hrow : ∀ j, Layer.rowG c₀ j ≤ Layer.rowG c j :=
    fun j ↦ Layer.timeRows_solOp_aux_rowG_mono hc₀ hc j
  have hlogc : Real.log p.N ^ c₀ ≤ Real.log p.N ^ c := Real.rpow_le_rpow_of_exponent_le hlog hc
  have hlogc1 : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog hc0
  have hlam : ∀ m : ℕ, Layer.lamPow p m = Layer.lamPow p 1 ^ m := by
    intro m; unfold Layer.lamPow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN (by have := p.β_pos; positivity)
  refine ⟨⟨1, one_pos, hJ.mono (prod_mono (Icc_subset_Icc htIn le_rfl) (subset_univ _))⟩,
      fun w hw j' hj' t ht ↦ ?_⟩
  refine (h w (hw.trans hmt) j' hj' t ht).trans ?_
  have hg := henv t ht
  have hνl : B.nu κ p.N * l ≤ |B.nu κ p.N * l| := le_abs_self _
  rw [hlam w.length]
  have f1 : Layer.rowG c₀ j' * Real.log p.N ^ c₀ * (L + bbar * B.sigma κ) ^ j' *
      (envScale p R n t * Layer.lamPow p 1 ^ w.length) ≤
      (c * Real.log p.N ^ c * envScale p R n t) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ w.length *
        (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
    have a1 : Layer.rowG c₀ j' ≤ Layer.rowG c j' := hrow j'
    have a2 : Real.log p.N ^ c₀ ≤ c * Real.log p.N ^ c := by nlinarith
    have a3 : (L + bbar * B.sigma κ) ^ j' ≤ (c * (L + bbar * B.sigma κ)) ^ j' := by
      apply pow_le_pow_left₀ hLb
      calc L + bbar * B.sigma κ = 1 * (L + bbar * B.sigma κ) := (one_mul _).symm
        _ ≤ c * (L + bbar * B.sigma κ) := mul_le_mul_of_nonneg_right hc1 hLb
    have a4 : Layer.lamPow p 1 ^ w.length ≤
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ w.length := by
      apply pow_le_pow_left₀ (by linarith)
      calc Layer.lamPow p 1 = 1 * 1 * Layer.lamPow p 1 := by ring
        _ ≤ c * Real.log p.N ^ c * Layer.lamPow p 1 := by gcongr
    have hr0 : 0 ≤ Layer.rowG c₀ j' := by unfold Layer.rowG; positivity
    calc Layer.rowG c₀ j' * Real.log p.N ^ c₀ * (L + bbar * B.sigma κ) ^ j' * (envScale p R n t *
        Layer.lamPow p 1 ^ w.length)
        = (Real.log p.N ^ c₀ * envScale p R n t) * Layer.lamPow p 1 ^ w.length *
          (Layer.rowG c₀ j' * (L + bbar * B.sigma κ) ^ j') := by
          linarith
      _ ≤ (c * Real.log p.N ^ c * envScale p R n t) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ w.length *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
          apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right a2 hg) a4
              (by positivity) (by positivity))
            (mul_le_mul a1 a3 (by positivity) (hr0.trans a1)) (by positivity) (by positivity)
  calc B.nu κ p.N * l * (Layer.rowG c₀ j' * Real.log p.N ^ c₀ * (L + bbar * B.sigma κ) ^ j' *
        (envScale p R n t * Layer.lamPow p 1 ^ w.length))
      ≤ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n t) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ w.length *
        (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) :=
        by
          have hr0 : 0 ≤ Layer.rowG c₀ j' := by unfold Layer.rowG; positivity
          have h0 : 0 ≤ Layer.rowG c₀ j' * Real.log p.N ^ c₀ * (L + bbar * B.sigma κ) ^ j' *
              (envScale p R n t * Layer.lamPow p 1 ^ w.length) := by positivity
          exact mul_le_mul hνl f1 h0 (abs_nonneg _)

/-- Facts used by the bridges: the phase is in the ring regime, `N ≥ 1`, and the vorticity envelopes
are smooth and supported in the ball of radius `γ* ℓ`. -/
theorem shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi (Pr : Layer.Profiles) (β Cg : ℝ)
    (p : Layer.LayerParams) (hpβ : p.β = β)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ)
    (hH : RecipeHyp p R K' Nprev Cg) :
    ∀ s ∈ Icc B.tIn B.τ,
      R.X s 0 = 0 ∧ Layer.gradV (R.X s) 0 = R.xiN s ∧ p.N • Layer.gradV (R.X s) 0 = R.xi p.N s ∧
      ContDiff ℝ ∞ (R.X s) ∧
      PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) ∧ 1 ≤ p.N ∧
      ∀ n, 1 ≤ n → ∀ (l : ℕ) (q : Fin 2),
        ContDiff ℝ ∞ ((piece Pr p R Nprev n).om.g l q s) ∧
        tsupport ((piece Pr p R Nprev n).om.g l q s) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  intro s hs
  have hph := hH.phase s hs
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hH.gauge.N_ge
  have hX0 : R.X s 0 = 0 := hph.hx.zero
  have hpdX0 : ∀ i : Fin 2, pd i (R.X s) 0 = R.xiN s i := by
    intro i
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt s)
    fin_cases i
    · exact h.1
    · exact h.2
  have hgradV : Layer.gradV (R.X s) 0 = R.xiN s := by
    rw [BoussinesqBlowup.eq_smul_e_add_smul_e (R.xiN s)]; unfold Layer.gradV; rw [hpdX0 0, hpdX0 1]
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs
  have hsm := piece_smooth_ring Pr β Cg p hpβ R K' Nprev hH
  refine ⟨hX0, hgradV, by rw [hgradV]; rfl,
      contDiff_of_phaseHypRing _ _ _ _ _ hph.hx, hph, hN1,
    fun n hn l q ↦ ⟨(hsm n hn s hs l q).2.1.1, ((hsp n hn l q).2.1).trans hball⟩⟩

end Layer
end Ring
end EulerBlowup
