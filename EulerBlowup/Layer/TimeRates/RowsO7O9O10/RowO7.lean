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
import PDE.FDeriv.PartialDeriv.WithinExtension

import EulerBlowup.Layer.TimeRates.RowsO7O9O10.Radius
public import EulerBlowup.Layer.Recipe.QuadPres
public import EulerBlowup.Layer.TimeRates.Weights.Radial

/-!
# Time row O7

The time version of row O7 of the source table (`trow_O7`), under time-dependent envelope bounds on
the pieces up to `j` at order `m + 2 M + 3`. The vorticity and the swirl of a well-formed node
background have node time rows `P ^ (m + 1) L ^ j` (`trow_O7_aux_d_OmRows`,
`trow_O7_aux_d_ThRows`), and so do the effective buoyancy field `2 Θ / r ^ 3` and the pumping field
`2 ∂_z Θ / r ^ 3` (`trow_O7_aux_d_kappaEffRows`). Their Taylor polynomials, the polynomial models
of the buoyancy and the pumping, are jointly smooth with bounded derivatives on a ball
(`trow_O9_s_unq_4_aux_c2_coeffBall`, `trow_O9_s_unq_4_aux_c2_PMkappaTime`).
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

/-- Node time rows `P ^ (m + 1) L ^ j` of the background vorticity, when the velocity is jointly
smooth on an open set `V` around the node and `Ω` is its curl there. -/
private theorem trow_O7_aux_d_OmRowsV {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L)
    (hab : B.tIn < B.τ) {V : Set R2}
    (hV : IsOpen V) (h0 : (0 : R2) ∈ V)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2) (Icc B.tIn B.τ ×ˢ V))
    (hOm : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ V, B.Om t x = pd 0 (fun y ↦ B.U t y 1) x -
      pd 1 (fun y ↦ B.U t y 0) x)
    {mt : ℕ} (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Om i mt (fun j m _ ↦ K.P ^ (m + 1) * L ^ j) := by
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := hP0.trans hBT.planar.P_le
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV 0 h0
  have hsmc : ∀ c' : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c') (Icc B.tIn B.τ ×ˢ Metric.ball 0 ρ) :=
    fun c' ↦ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) c').contDiff.comp_contDiffOn
      (hU.mono (Set.prod_mono le_rfl hball)))
  have hpd : ∀ (c' dd : Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd dd (fun y ↦ B.U z.1 y c') z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball 0 ρ) :=
    fun c' dd ↦ Layer.nodeRows_smooth_aux_pd hab (g := fun t y ↦ B.U t y c') (hsmc c') dd
  have hOmS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball 0 ρ) := by
    have h := (hpd 1 0).sub (hpd 0 1)
    refine h.congr fun z hz ↦ ?_
    exact hOm z.1 hz.1 z.2 (hball hz.2)
  exact trow_O7_aux_d_bgRowsV hab Metric.isOpen_ball (Metric.mem_ball_self hρ) hOmS
    (B := fun j k ↦ K.P ^ (k + 1) * L ^ j) (fun j k ↦ by positivity)
    fun i' hi' t ht k hk ↦ hBT.dtOm' i' hi' t ht k (hk.trans hmt)

/-- Node time rows `P ^ (m + 1) L ^ j` of the background swirl, when it is jointly smooth on an open
set `V` around the node. -/
private theorem trow_O7_aux_d_ThRowsV {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L)
    (hab : B.tIn < B.τ) {V : Set R2}
    (hV : IsOpen V) (h0 : (0 : R2) ∈ V)
    (hTh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2) (Icc B.tIn B.τ ×ˢ V))
    {mt : ℕ} (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Th i mt (fun j m _ ↦ K.P ^ (m + 1) * L ^ j) := by
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := hP0.trans hBT.planar.P_le
  exact trow_O7_aux_d_bgRowsV hab hV h0 hTh (B := fun j k ↦ K.P ^ (k + 1) * L ^ j)
    (fun j k ↦ by positivity) fun i' hi' t ht k hk ↦ hBT.planar.dtTh' i' hi' t ht k (hk.trans hmt)

/-- Node time rows `P ^ (m + 1) L ^ j` of the background vorticity, when the velocity is jointly
smooth on the moving half plane around the node and `Ω` is its curl there. -/
private theorem trow_O7_aux_d_OmRowsW {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hab : B.tIn < B.τ)
    (hnode : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hOm : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
      B.Om t x = pd 0 (fun y ↦ B.U t y 1) x - pd 1 (fun y ↦ B.U t y 0) x)
    {mt : ℕ} (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Om i mt (fun j m _ ↦ K.P ^ (m + 1) * L ^ j) := by
  have hr0 := g.r₀_pos
  have hsub : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, trow_O7_aux_d_ballHalf (hnode z.1 hz.1) hz.2⟩
  exact trow_O7_aux_d_OmRowsV hBT hab Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
    (hU.mono hsub) (fun t ht x hx ↦ hOm t ht x (trow_O7_aux_d_ballHalf (hnode t ht) hx)) hmt

/-- Node time rows `P ^ (m + 1) L ^ j` of the background swirl, when it is jointly smooth on the
moving half plane around the node. -/
private theorem trow_O7_aux_d_ThRowsW {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hab : B.tIn < B.τ)
    (hnode : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t))
    (hTh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    {mt : ℕ} (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Th i mt (fun j m _ ↦ K.P ^ (m + 1) * L ^ j) := by
  have hr0 := g.r₀_pos
  have hsub : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, trow_O7_aux_d_ballHalf (hnode z.1 hz.1) hz.2⟩
  exact trow_O7_aux_d_ThRowsV hBT hab Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
    (hTh.mono hsub) hmt

/-- The vorticity of a well-formed node background has node time rows `P ^ (m + 1) L ^ j`. -/
private theorem trow_O7_aux_d_OmRows {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L)
    (hW : B.WellFormed) {mt : ℕ}
    (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Om i mt (fun j m _ ↦ K.P ^ (m + 1) * L ^ j) := by
  have hab := hW.tIn_lt
  first
  | exact trow_O7_aux_d_OmRowsW hBT hab (fun t ht ↦ hW.node_ok t ht) hW.smoothU hW.Om_eq hmt

/-- The swirl of a well-formed node background has node time rows `P ^ (m + 1) L ^ j`. -/
private theorem trow_O7_aux_d_ThRows {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L)
    (hW : B.WellFormed) {mt : ℕ}
    (hmt : mt ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Th i mt (fun j m _ ↦ K.P ^ (m + 1) * L ^ j) := by
  have hab := hW.tIn_lt
  exact trow_O7_aux_d_ThRowsW hBT hab (fun t ht ↦ hW.node_ok t ht) hW.smoothTh hmt

/-- The node time rows of `Ω`, `Θ`, `∂_z Θ`, `1 / r` and `r_c` up to space order `M`, all in the
common shape `A Λb ^ m rowG c j Rb ^ j` with the constants `Λb` and `Rb` of the statement. -/
theorem trow_O7_aux_d_baseShp {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed)
    {c : ℝ} (hc : 2 ≤ c) :
    let κ' : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)
    let L1 : ℝ := max L 1
    let Λb : ℝ := 36 * c ^ 12 * κ' * 4 ^ p.M * K.P
    let Rb : ℝ := 3 * c ^ 6 * κ' * L1
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Om i p.M (fun j m _ ↦
      K.P * Λb ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.Th i p.M (fun j m _ ↦
      K.P * Λb ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ pd 0 (B.Th t) x) i p.M (fun j m _ ↦
      K.P ^ 2 * Λb ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ (B.rad t x)⁻¹) i p.M
      (fun j m _ ↦ (7 * g.r₀ / 8)⁻¹ * Λb ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t _ ↦ B.rc t) i p.M
      (fun j m _ ↦ (g.r₀ + g.R₀ / 2 + K.P) * Λb ^ m * (Layer.rowG c j * Rb ^ j)) := by
  intro κ' L1 Λb Rb
  have hab := hW.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hL0 : 0 ≤ L := hP0.trans hBT.planar.P_le
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hc1 : 1 ≤ c := by linarith
  have hκ1 : 1 ≤ κ' := le_max_left _ _
  have hL1 : 1 ≤ L1 := le_max_right _ _
  have hLL1 : L ≤ L1 := le_max_left _ _
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc1
  have hc12 : 1 ≤ c ^ 12 := one_le_pow₀ hc1
  have h4M : (1 : ℝ) ≤ 4 ^ p.M := one_le_pow₀ (by norm_num)
  have hRb1 : L1 ≤ Rb := by
    change L1 ≤ 3 * c ^ 6 * κ' * L1
    have : (1 : ℝ) ≤ 3 * c ^ 6 * κ' := by nlinarith
    nlinarith
  have hΛb1 : K.P ≤ Λb := by
    change K.P ≤ 36 * c ^ 12 * κ' * 4 ^ p.M * K.P
    have : (1 : ℝ) ≤ 36 * c ^ 12 * κ' * 4 ^ p.M := by
      have := mul_le_mul hc12 hκ1 zero_le_one (zero_le_one.trans hc12)
      nlinarith
    nlinarith
  have hΛb0 : 1 ≤ Λb := hP1.trans hΛb1
  have hΛb2 : 36 * c ^ 12 * κ' * 4 ^ p.M * 1 ≤ Λb := by nlinarith
  have hrow : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; exact one_le_pow₀ hc1
  have hMx : p.M + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  have hOm : Layer.NodeTimeRows (Icc B.tIn B.τ) B.Om i p.M (fun j m _ ↦
      K.P * Λb ^ m * (Layer.rowG c j * Rb ^ j)) := by
    refine Layer.nodeRows_mono (trow_O7_aux_d_OmRows hBT hW (by omega)) le_rfl le_rfl
      fun j _ m _ t _ ↦ ?_
    calc K.P ^ (m + 1) * L ^ j = K.P * (K.P ^ m * (1 * L ^ j)) := by ring
      _ ≤ K.P * (Λb ^ m * (Layer.rowG c j * Rb ^ j)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hP0 hΛb1 m)
            (mul_le_mul (hrow j) (pow_le_pow_left₀ hL0 (hLL1.trans hRb1) j) (by positivity)
              (zero_le_one.trans (hrow j)))
            (by positivity) (by positivity)) hP0
      _ = _ := by ring
  have hTh' : Layer.NodeTimeRows (Icc B.tIn B.τ) B.Th i (p.M + 1) (fun j m _ ↦
      K.P * K.P ^ m * (Layer.rowG c j * L1 ^ j)) := by
    refine Layer.nodeRows_mono (trow_O7_aux_d_ThRows hBT hW hMx) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    calc K.P ^ (m + 1) * L ^ j ≤ K.P ^ (m + 1) * L1 ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLL1 _) (by positivity)
      _ = K.P * K.P ^ m * (1 * L1 ^ j) := by ring
      _ ≤ K.P * K.P ^ m * (Layer.rowG c j * L1 ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow j) (by positivity))
            (by positivity)
  have hTh : Layer.NodeTimeRows (Icc B.tIn B.τ) B.Th i p.M (fun j m _ ↦
      K.P * Λb ^ m * (Layer.rowG c j * Rb ^ j)) :=
    Layer.nodeRows_shp_regrade hc (fun _ ↦ hP0) (fun _ _ ↦ le_rfl) hP0 hΛb1
      (zero_le_one.trans hL1) hRb1
        (Layer.nodeRows_mono hTh' le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl)
  have hdTh : Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ pd 0 (B.Th t) x) i p.M
      (fun j m _ ↦ K.P ^ 2 * Λb ^ m * (Layer.rowG c j * Rb ^ j)) := by
    have h := Layer.nodeRows_pd hab hTh' 0
    refine Layer.nodeRows_shp_regrade hc (fun _ ↦ by positivity) (fun _ _ ↦ le_rfl) hP0 hΛb1
      (zero_le_one.trans hL1) hRb1
        (Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_)
    ring
  have hrc := trow_O7_aux_d_rcRows hBT hW
  have har : ∀ j ≤ i + 1, (if j = 0 then g.r₀ + g.R₀ / 2 else K.P * L ^ (j - 1)) ≤
      (g.r₀ + g.R₀ / 2 + K.P) * (Layer.rowG c j * L1 ^ j) := by
    intro j _
    have hLj : 1 ≤ L1 ^ j := one_le_pow₀ hL1
    have hprod : 1 ≤ Layer.rowG c j * L1 ^ j := by nlinarith [hrow j]
    split_ifs with hj
    · nlinarith
    · have hLpow : L ^ (j - 1) ≤ L1 ^ j := by
        calc L ^ (j - 1) ≤ L1 ^ (j - 1) := pow_le_pow_left₀ hL0 hLL1 _
          _ ≤ L1 ^ j := pow_le_pow_right₀ hL1 (by omega)
      have : K.P * L ^ (j - 1) ≤ K.P * (Layer.rowG c j * L1 ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ hP0
        calc L ^ (j - 1) ≤ L1 ^ j := hLpow
          _ = 1 * L1 ^ j := (one_mul _).symm
          _ ≤ Layer.rowG c j * L1 ^ j := mul_le_mul_of_nonneg_right (hrow j) (by positivity)
      nlinarith
  have hinv0 := trow_O7_aux_d_radInvRows hab hrc p.M hc hL1 har
    (fun t ht ↦ hW.node_ok t ht)
  have hinv : Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ (B.rad t x)⁻¹) i p.M
      (fun j m _ ↦ (7 * g.r₀ / 8)⁻¹ * Λb ^ m * (Layer.rowG c j * Rb ^ j)) :=
    Layer.nodeRows_shp_regrade hc (fun _ ↦ by positivity) (fun _ _ ↦ le_rfl) (by positivity) hΛb2
      (by positivity) le_rfl
      (Layer.nodeRows_mono hinv0 (Nat.le_succ i) le_rfl fun _ _ _ _ _ _ ↦ le_rfl)
  have hrcN0 := Layer.nodeRows_time hrc p.M
  have hrcN : Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t _ ↦ B.rc t) i p.M
      (fun j m _ ↦ (g.r₀ + g.R₀ / 2 + K.P) * Λb ^ m * (Layer.rowG c j * Rb ^ j)) := by
    refine Layer.nodeRows_mono hrcN0 (Nat.le_succ i) le_rfl fun j hj m _ t _ ↦ ?_
    have hΛ1 : 1 ≤ Λb ^ m := one_le_pow₀ hΛb0
    have hG : 1 ≤ Layer.rowG c j * Rb ^ j := by
      have := one_le_pow₀ (hL1.trans hRb1) (n := j); nlinarith [hrow j]
    change (if m = 0 then (if j = 0 then g.r₀ + g.R₀ / 2 else K.P * L ^ (j - 1)) else 0) ≤ _
    by_cases hm : m = 0
    · rw [ite_eq_left hm]
      have h1 := har j (by omega)
      have h2 : Layer.rowG c j * L1 ^ j ≤ Layer.rowG c j * Rb ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hL1) hRb1 j)
          (zero_le_one.trans (hrow j))
      calc (if j = 0 then g.r₀ + g.R₀ / 2 else K.P * L ^ (j - 1)) ≤
            (g.r₀ + g.R₀ / 2 + K.P) * (Layer.rowG c j * Rb ^ j) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (g.r₀ + g.R₀ / 2 + K.P) * 1 * (Layer.rowG c j * Rb ^ j) := by ring
        _ ≤ (g.r₀ + g.R₀ / 2 + K.P) * Λb ^ m * (Layer.rowG c j * Rb ^ j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ1 (by positivity))
              (by positivity)
    · rw [ite_eq_right hm]; positivity
  exact ⟨hOm, hTh, hdTh, hinv, hrcN⟩

/-- Time rows at the node of the effective buoyancy field `2 Θ / r ^ 3` and the pumping field
`2 ∂_z Θ / r ^ 3`, with leading constants `54 c ^ 18 P δ ^ 3` and `54 c ^ 18 P ^ 2 δ ^ 3`, where
`δ = (7 r₀ / 8)⁻¹`. -/
theorem trow_O7_aux_d_kappaEffRows {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed)
    {c : ℝ} (hc : 2 ≤ c) :
    let κ' : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)
    let L1 : ℝ := max L 1
    let Λb : ℝ := 36 * c ^ 12 * κ' * 4 ^ p.M * K.P
    let Rb : ℝ := 3 * c ^ 6 * κ' * L1
    let δi : ℝ := (7 * g.r₀ / 8)⁻¹
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.kappaEffN i p.M
      (fun j m _ ↦ (54 * c ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) B.gzField i p.M
      (fun j m _ ↦ (54 * c ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ m *
        (Layer.rowG c j * Rb ^ j)) := by
  intro κ' L1 Λb Rb δi
  obtain ⟨_, hTh, hdTh, hinv, _⟩ := trow_O7_aux_d_baseShp hBT hW hc
  have hab := hW.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hδ0 : 0 < δi := by positivity
  have hΛ0 : 0 ≤ Λb := by positivity
  have hRb0 : 0 ≤ Rb := by positivity
  have hΛ2 : Λb ≤ 2 * Λb := by linarith
  have hΛ4 : 2 * Λb ≤ 4 * Λb := by linarith
  have hinv2 := Layer.nodeRows_shp_mul hab hc (fun _ ↦ hδ0.le) (fun _ ↦ hδ0.le) hΛ0
      le_rfl hΛ0 le_rfl
      hRb0 le_rfl hRb0 le_rfl
    hinv hinv
  have hinv3 := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) (fun _ ↦ hδ0.le)
      (by positivity) le_rfl hΛ0 hΛ2
    hRb0 le_rfl hRb0 le_rfl hinv2 hinv
  have hinv3' : Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) i p.M
      (fun j m _ ↦ (9 * c ^ 12 * δi ^ 3) * (4 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) := by
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hinv3 fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    · rw [← inv_pow]; ring
    · ring
  refine ⟨?_, ?_⟩
  · have hk := Layer.nodeRows_shp_mul hab hc (fun _ ↦ hP0) (fun _ ↦ by positivity) hΛ0
        (hΛ2.trans hΛ4)
      (by positivity) le_rfl hRb0 le_rfl hRb0 le_rfl hTh hinv3'
    have hk2 := Layer.nodeRows_const_mul hab hk 2
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hk2 fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    · show 2 * (B.Th t x * (B.rad t x ^ 3)⁻¹) = B.kappaEffN t x
      unfold NodeBackground.kappaEffN; ring
    · rw [abs_two]; ring
  · have hk := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) (fun _ ↦ by positivity) hΛ0
        (hΛ2.trans hΛ4)
      (by positivity) le_rfl hRb0 le_rfl hRb0 le_rfl hdTh hinv3'
    have hk2 := Layer.nodeRows_const_mul hab hk 2
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hk2 fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    · show 2 * (pd 0 (B.Th t) x * (B.rad t x ^ 3)⁻¹) = B.gzField t x
      unfold NodeBackground.gzField; ring
    · rw [abs_two]; ring

/-- A polynomial of degree `M` with coefficients at most `A` has every partial derivative on the
ball of radius `2 ℓ'`, `ℓ' ≤ 1`, at most `A` times the polynomial constant
`(M + 1) ^ 2 (M + 1) ^ (M + 2) (M + 1) ^ (M + 2) 2 ^ M`. -/
private theorem trow_O9_s_unq_4_aux_c2_polyBall0 {M : ℕ} (G : Analysis.Poly M)
    (A ℓ' : ℝ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (hG : ∀ ij : Analysis.Idx M, |G ij| ≤ A) (w : List (Fin 2)) (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |iteratedPartialDeriv w (Analysis.Poly.eval G) x| ≤
      ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) := by
  have hRf : Analysis.Poly.eval G = fun y ↦ ∑ ij : Analysis.Idx M,
      (if (ij.val.1 : ℕ) + ij.val.2 < 0 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y := by
    rw [Analysis.D3_2_equiv_aux1]
    funext y; simp
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (Analysis.Poly.eval G) := Analysis.D3_2_equiv_aux2 G
  rw [Analysis.iterPartial_eq_mixedPartial (hsmooth.of_le (by exact_mod_cast le_top)) w le_rfl, hRf]
  have h := Layer.abs_mixedPartial_high_part_le G A ℓ' hA hℓ hℓ1 0 (fun ij _ ↦ hG ij) (w.count 0)
      (w.count 1) x hx
  simpa using h

/-- A polynomial of degree `M` whose nonconstant coefficients are at most `A`, minus its value at
`0`, has partial derivatives on the ball of radius `2 ℓ'` at most `A` times the polynomial constant
`(M + 1) ^ 2 (M + 1) ^ (M + 2) (M + 1) ^ (M + 2) 2 ^ M`, with an extra factor `ℓ'` at order zero. -/
theorem trow_O11_s_cyl_2_aux_polyBall1 {M : ℕ} (G : Analysis.Poly M) (A ℓ' : ℝ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A) (w : List (Fin 2))
    (e : ℕ) (he : max (1 - w.length) 0 = e) (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |iteratedPartialDeriv w (fun y ↦ Analysis.Poly.eval G y - Analysis.Poly.eval G 0) x| ≤
      ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
        ℓ' ^ e := by
  have hRf : (fun y ↦ Analysis.Poly.eval G y - Analysis.Poly.eval G 0) =
      fun y ↦ ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 < 1 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y := by
    funext y
    rw [Analysis.D3_2_equiv_aux1]
    simp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h0 : (ij.val.1 : ℕ) + ij.val.2 < 1
    · have hi : (ij.val.1 : ℕ) = 0 := by omega
      have hj : (ij.val.2 : ℕ) = 0 := by omega
      rw [ite_eq_left h0, hi, hj]
      simp [Analysis.monom]
    · rw [ite_eq_right h0, Analysis.monom_zero]
      have : ¬ ((ij.val.1 : ℕ) = 0 ∧ (ij.val.2 : ℕ) = 0) := by omega
      rw [ite_eq_right this]; ring
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
      ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 < 1 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y) :=
    ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [hRf, Analysis.iterPartial_eq_mixedPartial (hsmooth.of_le (by exact_mod_cast le_top)) w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have h := Layer.abs_mixedPartial_high_part_le G A ℓ' hA hℓ hℓ1 1 hG (w.count 0) (w.count 1) x hx
  rw [hcnt, he] at h
  exact h

/-- From node time rows of `h` bounded by `Abar`: the Taylor polynomial of degree `M` of `h t` is
jointly smooth, and every space derivative of its `a`-th time derivative on the ball of radius
`2 ℓ'` is at most `Abar a t` times the polynomial constant
`(M + 1) ^ 2 (M + 1) ^ (M + 2) (M + 1) ^ (M + 2) 2 ^ M`. -/
private theorem trow_O9_s_unq_4_aux_c2_coeffBall {a₀ b₀ : ℝ} (hab : a₀ < b₀) {h : ℝ → R2 → ℝ}
    (M : ℕ) {jm : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hh : Layer.NodeTimeRows (Icc a₀ b₀) h jm M A) {Abar : ℕ → ℝ → ℝ}
    (hAbar0 : ∀ a t, 0 ≤ Abar a t)
    (hAA : ∀ a ≤ jm, ∀ m ≤ M, ∀ t ∈ Icc a₀ b₀, A a m t ≤ Abar a t) :
    Layer.EnvSmooth (Icc a₀ b₀) (fun t x ↦ Analysis.taylorTrunc M (h t) x) ∧
    ∀ a ≤ jm, ∀ t ∈ Icc a₀ b₀, ∀ (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ 1 → ∀ (w : List (Fin 2)),
      ∀ y : R2, ‖y‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc M (h s) x) (Icc a₀ b₀) t) y| ≤
          ((M : ℝ) + 1) ^ 2 * (Abar a t * ((M : ℝ) + 1) ^ (M + 2) *
            ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) := by
  have hU := uniqueDiffOn_Icc hab
  obtain ⟨ρ, hρ, hj⟩ := hh.1
  have hcoord : ∀ ij : Analysis.Idx M,
      ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t) ij) (Icc a₀ b₀) := by
    intro ij
    change ContDiffOn ℝ ∞ (fun t ↦
        iteratedPartialDeriv (List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2)) (h t) 0) (Icc a₀ b₀)
    exact Layer.nodeRows_smooth_aux_node hab hρ hj _
  have hXt : ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t)) (Icc a₀ b₀) := contDiffOn_pi.2 hcoord
  have hfam : ∀ t x, Analysis.taylorTrunc M (h t) x =
      Analysis.Poly.eval (Analysis.jet M (h t)) x := by
    intro t x; rw [Analysis.D3_1_eval_jet]
  have hevalLin : ∀ x : R2, ∃ Ev : Analysis.Poly M →L[ℝ] ℝ, ∀ G, Ev G = Analysis.Poly.eval G x := by
    intro x
    refine ⟨∑ ij : Analysis.Idx M,
        (Analysis.monom ij.val.1 ij.val.2 x /
          ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) •
      (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ), fun G ↦ ?_⟩
    rw [Analysis.D3_2_equiv_aux1]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    ring
  refine ⟨?_, ?_⟩
  · have heq : (fun z : ℝ × R2 ↦ Analysis.taylorTrunc M (h z.1) z.2) = fun z ↦
        ∑ ij : Analysis.Idx M,
        (Analysis.jet M (h z.1) ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 :
            ℝ))) *
          Analysis.monom ij.val.1 ij.val.2 z.2 := by
      funext z; rw [hfam, Analysis.D3_2_equiv_aux1]
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.taylorTrunc M (h z.1) z.2) (Icc a₀ b₀ ×ˢ univ)
    rw [heq]
    refine ContDiffOn.sum fun ij _ ↦
        ContDiffOn.mul ?_ ((Analysis.monom_contDiff _ _).comp_contDiffOn contDiffOn_snd)
    exact ((hcoord ij).div_const _).comp contDiffOn_fst fun z hz ↦ hz.1
  · intro a ha t ht ℓ' hℓ hℓ1 w y hy
    set Gt : Analysis.Poly M :=
      iteratedDerivWithin a (fun s ↦ Analysis.jet M (h s)) (Icc a₀ b₀) t with hGt
    have hder :
        (fun x ↦ iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc M (h s) x) (Icc a₀ b₀) t) =
        Analysis.Poly.eval Gt := by
      funext x
      obtain ⟨Ev, hEv⟩ := hevalLin x
      have hf : (fun s ↦ Analysis.taylorTrunc M (h s) x) = fun s ↦
          Ev (Analysis.jet M (h s)) := by grind
      rw [hf, Layer.timeRows_Xt_aux_clm Ev ((hXt t ht).of_le (by exact_mod_cast le_top)) hU ht, hEv]
    rw [hder]
    have hG : ∀ ij : Analysis.Idx M, |Gt ij| ≤ Abar a t := by
      intro ij
      set w₀ : List (Fin 2) := List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2) with hw₀
      have hlen : w₀.length = (ij.val.1 : ℕ) + (ij.val.2 : ℕ) := by simp [hw₀]
      have hproj : Gt ij = iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv w₀ (h s) 0)
          (Icc a₀ b₀) t := by
        have h1 := Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ)
          ((hXt t ht).of_le (by exact_mod_cast le_top)) hU ht (n := a)
        rw [ContinuousLinearMap.proj_apply] at h1
        rw [hGt, ← h1]
        rfl
      rw [hproj]
      have hdeg : w₀.length ≤ M := by rw [hlen]; exact ij.property
      exact (hh.2 w₀ hdeg a ha t ht).trans (hAA a ha _ hdeg t ht)
    exact trow_O9_s_unq_4_aux_c2_polyBall0 Gt (Abar a t) ℓ' (hAbar0 a t) hℓ hℓ1 hG w y hy

/-- From node time rows of `h` bounded by `Abar`: the Taylor polynomial of `h t` minus its node
value is jointly smooth, and its `a`-th time derivative is `G - G 0` for a polynomial `G` whose
nonconstant coefficients are at most `Abar a t`. -/
theorem trow_O7_aux_p_coeffRepr1 {a₀ b₀ : ℝ} (hab : a₀ < b₀) {h : ℝ → R2 → ℝ}
    (M : ℕ) {jm : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hh : Layer.NodeTimeRows (Icc a₀ b₀) h jm M A) {Abar : ℕ → ℝ → ℝ}
    (hAbar0 : ∀ a t, 0 ≤ Abar a t)
    (hAA : ∀ a ≤ jm, ∀ m ≤ M, ∀ t ∈ Icc a₀ b₀, A a m t ≤ Abar a t) :
    Layer.EnvSmooth (Icc a₀ b₀) (fun t x ↦ Analysis.taylorTrunc M (h t) x - h t 0) ∧
    ∀ a ≤ jm, ∀ t ∈ Icc a₀ b₀, ∃ G : Analysis.Poly M,
      (∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ Abar a t) ∧
      (fun x ↦ iteratedDerivWithin a (fun s ↦
        Analysis.taylorTrunc M (h s) x - h s 0) (Icc a₀ b₀) t) =
        fun x ↦ Analysis.Poly.eval G x - Analysis.Poly.eval G 0 := by
  have hU := uniqueDiffOn_Icc hab
  obtain ⟨ρ, hρ, hj⟩ := hh.1
  have hcoord : ∀ ij : Analysis.Idx M,
      ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t) ij) (Icc a₀ b₀) := by
    intro ij
    change ContDiffOn ℝ ∞ (fun t ↦
        iteratedPartialDeriv (List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2)) (h t) 0) (Icc a₀ b₀)
    exact Layer.nodeRows_smooth_aux_node hab hρ hj _
  have hXt : ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t)) (Icc a₀ b₀) := contDiffOn_pi.2 hcoord
  have hfam : ∀ t x, Analysis.taylorTrunc M (h t) x =
      Analysis.Poly.eval (Analysis.jet M (h t)) x := by
    intro t x; rw [Analysis.D3_1_eval_jet]
  have hval : ∀ t, Analysis.Poly.eval (Analysis.jet M (h t)) 0 = h t 0 := by
    intro t
    rw [← hfam]
    have hD := Analysis.D3_1_jet M (h t) 0 0
    rw [ite_eq_left (Nat.zero_le _)] at hD
    exact hD
  have hevalLin : ∀ x : R2, ∃ Ev : Analysis.Poly M →L[ℝ] ℝ, ∀ G, Ev G = Analysis.Poly.eval G x := by
    intro x
    refine ⟨∑ ij : Analysis.Idx M,
        (Analysis.monom ij.val.1 ij.val.2 x /
          ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) •
      (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ), fun G ↦ ?_⟩
    rw [Analysis.D3_2_equiv_aux1]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    ring
  obtain ⟨hsm0, -⟩ := trow_O9_s_unq_4_aux_c2_coeffBall hab M hh hAbar0 hAA
  refine ⟨?_, ?_⟩
  · have hsm0' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.taylorTrunc M (h z.1) z.2)
        (Icc a₀ b₀ ×ˢ univ) := hsm0
    have hnode : ContDiffOn ℝ ∞ (fun t ↦ iteratedPartialDeriv [] (h t) 0) (Icc a₀ b₀) :=
      Layer.nodeRows_smooth_aux_node hab hρ hj []
    have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 0) (Icc a₀ b₀ ×ˢ univ) :=
      hnode.comp contDiffOn_fst fun z hz ↦ hz.1
    exact hsm0'.sub h0
  · intro a ha t ht
    set Gt : Analysis.Poly M :=
      iteratedDerivWithin a (fun s ↦ Analysis.jet M (h s)) (Icc a₀ b₀) t with hGt
    have hderx : ∀ x : R2, iteratedDerivWithin a (fun s ↦
        Analysis.Poly.eval (Analysis.jet M (h s)) x)
        (Icc a₀ b₀) t =
        Analysis.Poly.eval Gt x := by
      intro x
      obtain ⟨Ev, hEv⟩ := hevalLin x
      have hf : (fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) x) = fun s ↦
          Ev (Analysis.jet M (h s)) := by
        grind
      rw [hf, Layer.timeRows_Xt_aux_clm Ev ((hXt t ht).of_le (by exact_mod_cast le_top)) hU ht, hEv]
    have hder :
        (fun x ↦ iteratedDerivWithin a (fun s ↦
          Analysis.taylorTrunc M (h s) x - h s 0) (Icc a₀ b₀) t) =
        fun x ↦ Analysis.Poly.eval Gt x - Analysis.Poly.eval Gt 0 := by
      funext x
      have hf : (fun s ↦ Analysis.taylorTrunc M (h s) x - h s 0) =
          fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) x -
            Analysis.Poly.eval (Analysis.jet M (h s)) 0 := by
        grind
      have hcx : ContDiffWithinAt ℝ (a : ℕ) (fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) x)
          (Icc a₀ b₀) t := by
        obtain ⟨Ev, hEv⟩ := hevalLin x
        have : (fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) x) = fun s ↦
            Ev (Analysis.jet M (h s)) := by
          funext s; rw [hEv]
        rw [this]; exact Ev.contDiff.comp_contDiffWithinAt
            ((hXt t ht).of_le (by exact_mod_cast le_top))
      have hc0 : ContDiffWithinAt ℝ (a : ℕ) (fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) 0)
          (Icc a₀ b₀) t := by
        obtain ⟨Ev, hEv⟩ := hevalLin 0
        have : (fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) 0) = fun s ↦
            Ev (Analysis.jet M (h s)) := by
          funext s; rw [hEv]
        rw [this]; exact Ev.contDiff.comp_contDiffWithinAt
            ((hXt t ht).of_le (by exact_mod_cast le_top))
      rw [hf]
      have hsub := iteratedDerivWithin_sub ht hU hcx hc0
      rw [show ((fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) x) - fun s ↦
          Analysis.Poly.eval (Analysis.jet M (h s)) 0) =
          fun s ↦ Analysis.Poly.eval (Analysis.jet M (h s)) x -
            Analysis.Poly.eval (Analysis.jet M (h s)) 0 from rfl] at hsub
      rw [hsub, hderx x, hderx 0]
    have hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |Gt ij| ≤ Abar a t := by
      intro ij _
      set w₀ : List (Fin 2) := List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2) with hw₀
      have hlen : w₀.length = (ij.val.1 : ℕ) + (ij.val.2 : ℕ) := by simp [hw₀]
      have hproj : Gt ij = iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv w₀ (h s) 0)
          (Icc a₀ b₀) t := by
        have h1 := Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ)
          ((hXt t ht).of_le (by exact_mod_cast le_top)) hU ht (n := a)
        rw [ContinuousLinearMap.proj_apply] at h1
        rw [hGt, ← h1]
        rfl
      rw [hproj]
      have hdeg : w₀.length ≤ M := by rw [hlen]; exact ij.property
      exact (hh.2 w₀ hdeg a ha t ht).trans (hAA a ha _ hdeg t ht)
    exact ⟨Gt, hG, hder⟩

/-- Partial derivatives of order above `M` of `G - G 0` vanish, for a polynomial `G` of degree `M`.
-/
private theorem trow_O7_aux_polyHigh {M : ℕ} (G : Analysis.Poly M) (w : List (Fin 2))
    (hw : M < w.length) (y : R2) :
    iteratedPartialDeriv w (fun x ↦ Analysis.Poly.eval G x - Analysis.Poly.eval G 0) y = 0 := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (Analysis.Poly.eval G) := Analysis.D3_2_equiv_aux2 G
  obtain ⟨a, w', rfl⟩ : ∃ a w', w = a :: w' := by
    cases w with
    | nil => simp at hw
    | cons a w' => exact ⟨a, w', rfl⟩
  have hsub : (fun x ↦ Analysis.Poly.eval G x - Analysis.Poly.eval G 0) = fun x ↦
      Analysis.Poly.eval G x + -(Analysis.Poly.eval G 0) := by
    rfl
  rw [hsub, Analysis.iterPartial_add (hP.of_le (by exact_mod_cast le_top)) contDiff_const
      (a :: w') le_rfl,
    Analysis.iterPartial_const _ (a :: w') (by simp)]
  dsimp only
  rw [add_zero]
  rw [Analysis.D3_2_equiv_aux1 G,
    Analysis.iterPartial_eq_mixedPartial
      ((ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _ :
      ContDiff ℝ (⊤ : ℕ∞) _).of_le (by exact_mod_cast le_top) : ContDiff ℝ ((a :: w').length :
        ℕ) _) (a :: w') le_rfl,
    Layer.mixedPartial_sum_monom_idx]
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  have hcnt := PDE.count_zero_add_count_one (a :: w')
  rcases Nat.lt_or_ge (ij.val.1 : ℕ) ((a :: w').count 0) with h1 | h1
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h1]; simp
  · have h2 : (ij.val.2 : ℕ) < (a :: w').count 1 := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h2]; simp

/-- A partial derivative of a finite sum `∑ c i F i` of smooth functions is at most `∑ b i` when
each `|c i| |∂^w F i|` is at most `b i`. -/
theorem trow_O7_aux_sumbound {ι : Type*} (I : Finset ι) (c : ι → ℝ) (F : ι → R2 → ℝ)
    (hF : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (F i)) (w : List (Fin 2)) (x : R2) (b : ι → ℝ)
    (hb : ∀ i ∈ I, |c i| * |iteratedPartialDeriv w (F i) x| ≤ b i) :
    |iteratedPartialDeriv w (fun y ↦ ∑ i ∈ I, c i * F i y) x| ≤ ∑ i ∈ I, b i := by
  have hterm : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c i * F i y) :=
    fun i hi ↦ contDiff_const.mul (hF i hi)
  rw [Analysis.iterPartial_finset_sum _ _ hterm w]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Analysis.iterPartial_const_mul, abs_mul]
  exact hb i hi

/-- The constant bookkeeping of `trow_O7`: with `C = Q₁ + |C₀| + (eA + 2) |Cg| + 1`, the bound
collected from the pieces is at most `l C Lg ^ C σν Lrn Es λ N^e`. -/
private theorem trow_O7_aux_gauge {κ Lg Cg C₀ KA AJK A0 γ Q₁ C Mb Es Lrn lam Npow N σν : ℝ}
    {n k eA : ℕ} (l : ℕ)
    (hΓ : 0 < Lg) (hlog : 1 ≤ Lg) (hk2 : (Lg ^ Cg)⁻¹ ≤ κ) (hγ0 : 0 ≤ γ) (hγg : γ ≤ Lg ^ Cg)
    (hKA : 0 ≤ KA) (hAJK : AJK ≤ KA * (Lg ^ Cg) ^ eA)
    (hQ₁ : Q₁ = 2 ^ (2 * n + k) * |C₀| * KA) (hC : C = Q₁ + |C₀| + ((eA : ℝ) + 2) * |Cg| + 1)
    (hA0 : A0 = |C₀| * Lg ^ C₀ * Es) (hMb : Mb = A0 * AJK * (γ * (lam * Npow) * (2 ^ n * Lrn)))
    (hEs : 0 ≤ Es) (hLrn : 0 ≤ Lrn) (hlam : 0 ≤ lam) (hNpow : 0 ≤ Npow) (hN : 0 ≤ N)
    (hσν : σν = N * κ) :
    (N * l) * (2 ^ n * (2 ^ k * Mb)) ≤ l * (C * Lg ^ C * σν * Lrn * Es * lam * Npow) := by
  have hLC : ∀ e : ℝ, 0 < Lg ^ e := fun e ↦ Real.rpow_pos_of_pos hΓ e
  have hQ₁0 : 0 ≤ Q₁ := by rw [hQ₁]; positivity
  have hE2 : 0 ≤ ((eA : ℝ) + 2) * |Cg| := by positivity
  have hC1 : 1 ≤ C := by rw [hC]; have := abs_nonneg C₀; linarith
  have hC0 : 0 ≤ C := by linarith
  have hQC : Q₁ ≤ C := by rw [hC]; have := abs_nonneg C₀; linarith
  have hpowE : (Lg ^ Cg) ^ eA = Lg ^ (Cg * (eA : ℝ)) := by
    rw [← Real.rpow_natCast (Lg ^ Cg) eA, ← Real.rpow_mul hΓ.le]
  have hexp : C₀ + Cg * (eA : ℝ) + Cg + Cg ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg; have := neg_abs_le Cg
    have h6 : Cg * ((eA : ℝ) + 2) ≤ ((eA : ℝ) + 2) * |Cg| := by
      have : 0 ≤ (eA : ℝ) + 2 := by positivity
      nlinarith
    rw [hC]; nlinarith
  have hpow : Lg ^ C₀ * Lg ^ (Cg * (eA : ℝ)) * Lg ^ Cg * Lg ^ Cg ≤ Lg ^ C := by
    rw [← Real.rpow_add hΓ, ← Real.rpow_add hΓ, ← Real.rpow_add hΓ]
    exact Real.rpow_le_rpow_of_exponent_le hlog hexp
  have hmid : Lg ^ C₀ * AJK * γ ≤ KA * ((Lg ^ Cg)⁻¹ * Lg ^ C) := by
    have hinv : (Lg ^ Cg)⁻¹ * (Lg ^ C₀ * Lg ^ (Cg * (eA : ℝ)) * Lg ^ Cg * Lg ^ Cg) =
        Lg ^ C₀ * Lg ^ (Cg * (eA : ℝ)) * Lg ^ Cg := by grind
    calc Lg ^ C₀ * AJK * γ ≤ Lg ^ C₀ * (KA * (Lg ^ Cg) ^ eA) * Lg ^ Cg := by
          have := hLC C₀; gcongr
      _ = KA * (Lg ^ C₀ * Lg ^ (Cg * (eA : ℝ)) * Lg ^ Cg) := by rw [hpowE]; ring
      _ = KA * ((Lg ^ Cg)⁻¹ * (Lg ^ C₀ * Lg ^ (Cg * (eA : ℝ)) * Lg ^ Cg * Lg ^ Cg)) := by rw [hinv]
      _ ≤ KA * ((Lg ^ Cg)⁻¹ * Lg ^ C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (inv_pos.2 (hLC Cg)).le) hKA
  have hrest : 0 ≤ Lrn * Es * lam * Npow := by positivity
  have h2 : (2 : ℝ) ^ (2 * n + k) = 2 ^ n * 2 ^ k * 2 ^ n := by ring
  calc (N * l) * (2 ^ n * (2 ^ k * Mb))
      = (N * l) * ((2 ^ (2 * n + k) * |C₀|) * (Lg ^ C₀ * AJK * γ) * (Lrn * Es * lam * Npow)) := by
        grind
    _ ≤ (N * l) * ((2 ^ (2 * n + k) * |C₀|) * (KA * ((Lg ^ Cg)⁻¹ * Lg ^ C)) *
        (Lrn * Es * lam * Npow)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by positivity)) hrest
    _ = (N * l) * (Q₁ * ((Lg ^ Cg)⁻¹ * Lg ^ C) * (Lrn * Es * lam * Npow)) := by rw [hQ₁]; ring
    _ ≤ (N * l) * (C * (κ * Lg ^ C) * (Lrn * Es * lam * Npow)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hrest
        exact mul_le_mul hQC (mul_le_mul_of_nonneg_right hk2 (hLC C).le) (by positivity) hC0
    _ = l * (C * Lg ^ C * σν * Lrn * Es * lam * Npow) := by rw [hσν]; ring

/-- Leibniz bound on a set `S`: if the derivatives of `F` are at most `α`, with an extra `ℓ'` at
order zero, and those of `G` of order `u` are at most `βc P ^ u`, then the derivatives of `F G` of
order at most `k` are at most `2 ^ k α βc P ^ k`, keeping the extra `ℓ'` at order zero. -/
private theorem trow_O7_aux_prodBall (S : Set R2) (F G : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G)
    (α βc P ℓ' : ℝ) (hα : 0 ≤ α) (hβc : 0 ≤ βc) (hP : 1 ≤ P) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) (k : ℕ)
    (hFb : ∀ u : List (Fin 2), ∀ y ∈ S, |iteratedPartialDeriv u F y| ≤
      α * ℓ' ^ (max (1 - u.length) 0))
    (hGb : ∀ u : List (Fin 2), ∀ y ∈ S, |iteratedPartialDeriv u G y| ≤ βc * P ^ u.length) :
    ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv v (fun z ↦ F z * G z) y| ≤
          2 ^ k * (α * βc * P ^ k) * ℓ' ^ (max (1 - v.length) 0) := by
  intro v hv y hy
  set Md : ℝ := α * βc * P ^ k * ℓ' ^ (max (1 - v.length) 0) with hMd
  have hMd0 : 0 ≤ Md := by positivity
  have hL := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod S v F G Md
      (hF.of_le (by exact_mod_cast le_top))
    (hG.of_le (by exact_mod_cast le_top)) ?_ y hy
  · calc |iteratedPartialDeriv v (fun z ↦ F z * G z) y| ≤ 2 ^ v.length * Md := hL
      _ ≤ 2 ^ k * Md := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hv) hMd0
      _ = 2 ^ k * (α * βc * P ^ k) * ℓ' ^ (max (1 - v.length) 0) := by rw [hMd]; ring
  intro u w huw z hz
  have h1 := hFb u z hz
  have h2 := hGb w z hz
  refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
  have hPw : P ^ w.length ≤ P ^ k := pow_le_pow_right₀ hP (by omega)
  have hℓu : ℓ' ^ (max (1 - u.length) 0) ≤ ℓ' ^ (max (1 - v.length) 0) :=
    pow_le_pow_of_le_one hℓ.le hℓ1 (by omega)
  calc α * ℓ' ^ (max (1 - u.length) 0) * (βc * P ^ w.length)
      = (α * βc) * (P ^ w.length * ℓ' ^ (max (1 - u.length) 0)) := by ring
    _ ≤ (α * βc) * (P ^ k * ℓ' ^ (max (1 - v.length) 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPw hℓu (by positivity) (by positivity))
          (by positivity)
    _ = Md := by rw [hMd]; ring

/-- Time row O7: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the torque source of piece `j` built from the deviation
of the effective buoyancy polynomial from `κ_C` satisfies the vorticity time row with exponent
`-2β`. -/
theorem trow_O7 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O7 (-(2 * p.β)) := by
  obtain ⟨c₁, hc₁, N₁, hXn⟩ := timeRows_X_node_ring g β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨N₄, hN₄⟩ : ∃ N₄ : ℝ, ∀ N : ℝ, N₄ ≤ N → 0 < β → 1 * Real.log N ^ Cg ≤ N ^ (2 * β) := by
    by_cases hβ : 0 < β
    · obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
      exact ⟨N₀, fun N hN _ ↦ hN₀ N hN⟩
    · exact ⟨0, fun N _ h ↦ absurd h hβ⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 =
      ((M₀ : ℝ) + 1) ^ 2 * (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) :=
    ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) := ⟨_, rfl⟩
  have hκ₁1 : 1 ≤ κ₁ := by rw [hκ₁]; exact le_max_left _ _
  obtain ⟨δi, hδi⟩ : ∃ δi : ℝ, δi = (7 * g.r₀ / 8)⁻¹ := ⟨_, rfl⟩
  have hδi0 : 0 < δi := by rw [hδi]; have := g.r₀_pos; positivity
  obtain ⟨lam1, hlam1⟩ : ∃ lam1 : ℝ, lam1 = 36 * (2 : ℝ) ^ 12 * κ₁ * 4 ^ M₀ := ⟨_, rfl⟩
  have hlam10 : 0 ≤ lam1 := by rw [hlam1]; positivity
  refine ⟨max N₁ N₄, fun k n i hi C₀ ↦ ?_⟩
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : ℝ, CJ = (54 * (2 : ℝ) ^ 18 * δi ^ 3) * (8 * lam1) ^ M₀ *
      (Layer.rowG 2 n * (192 * κ₁) ^ n) := ⟨_, rfl⟩
  have hCJ0 : 0 ≤ CJ := by rw [hCJ]; unfold Layer.rowG; positivity
  have hrowG0 : 0 ≤ Layer.rowG c₁ n := by unfold Layer.rowG; positivity
  obtain ⟨KA, hKA⟩ : ∃ KA : ℝ, KA = 2 ^ (k + n) * K0 * CJ * Layer.rowG c₁ n := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := by rw [hKA]; positivity
  obtain ⟨eA, heA⟩ : ∃ eA : ℕ, eA = 2 * M₀ + n + 1 + k + 2 := ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, Q₁ = 2 ^ (2 * n + k) * |C₀| * KA := ⟨_, rfl⟩
  refine ⟨Q₁ + |C₀| + ((eA : ℝ) + 2) * |Cg| + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA j L hBT hnj bbar hbbar hE l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  have hpN1 : N₁ ≤ p.N := (le_max_left _ _).trans hN
  have hpN4 : N₄ ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨hNpos, hlog, hgpos, _⟩ := Layer.gauge_basic_bounds p hG
  set C : ℝ := Q₁ + |C₀| + ((eA : ℝ) + 2) * |Cg| + 1 with hCdef
  set Lg := Real.log p.N with hLg
  have hLgpos : 0 < Lg := lt_of_lt_of_le one_pos hlog
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hβ]
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = L + bbar * B.sigma κ := ⟨_, rfl⟩
  rw [← hLr] at hE ⊢
  have hLLr : L ≤ Lr := by rw [hLr]; exact le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hLr0 : 0 ≤ Lr := zero_le_one.trans (hL1.trans hLLr)
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hS
  obtain ⟨hXcoef, _⟩ := hXn p hβ hpN1 R K Nprev hS hA j L hBT _ hMX
  have hXj : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := hXcoef.1
  obtain ⟨hKrows, -⟩ := trow_O7_aux_d_kappaEffRows (p := p) (bgTimeDataRing_mono hBT hnj) hwf
      (c := (2 : ℝ)) (le_refl _)
  set Abar : ℕ → ℝ → ℝ := fun a _ ↦ CJ * K.P ^ (2 * M₀ + n + 1) * L ^ a with hAbar
  have hAbar0 : ∀ a t, 0 ≤ Abar a t := fun a t ↦ by rw [hAbar]; positivity
  have hκ'le : max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) ≤ κ₁ * K.P := by
    rw [hκ₁]
    have hr := g.r₀_pos; have hR := g.R₀_pos
    have h7 : 0 < (7 * g.r₀ / 8)⁻¹ := by positivity
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) * K.P :=
          mul_le_mul (le_max_left _ _) hP1 zero_le_one (by positivity)
    · have e1 : (g.r₀ + g.R₀ / 2 + 2) * K.P = (g.r₀ + g.R₀ / 2 + 1) * (K.P - 1) +
          (g.r₀ + g.R₀ / 2 + 1) + K.P := by ring
      have e2 : 0 ≤ (g.r₀ + g.R₀ / 2 + 1) * (K.P - 1) :=
        mul_nonneg (by positivity) (by linarith only [hP1])
      calc (g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹
          ≤ ((g.r₀ + g.R₀ / 2 + 2) * K.P) * (7 * g.r₀ / 8)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ h7.le; linarith only [e1, e2]
        _ = ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) * K.P := by ring
        _ ≤ max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) * K.P :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le
  obtain ⟨hJ1J, hJ1repr⟩ := trow_O7_aux_p_coeffRepr1 hab p.M hKrows hAbar0 (by
    intro a ha m' hm' t ht
    set κ' := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) with hκ'
    have hκ'0 : 0 ≤ κ' := le_trans zero_le_one (le_max_left _ _)
    have hmaxL : max L 1 = L := max_eq_left hL1
    rw [hmaxL]
    simp only [hAbar]
    rw [hMp] at hm'
    have h1 : 8 * (36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P) ≤ (8 * lam1) * K.P ^ 2 := by
      rw [hlam1, hMp]
      have hk : κ' * K.P ≤ κ₁ * K.P * K.P := mul_le_mul_of_nonneg_right hκ'le hP0.le
      have h4 : (0 : ℝ) ≤ 4 ^ M₀ := pow_nonneg (by norm_num) M₀
      calc 8 * (36 * (2 : ℝ) ^ 12 * κ' * 4 ^ M₀ * K.P) =
            (8 * 36 * 2 ^ 12 * 4 ^ M₀) * (κ' * K.P) := by ring
        _ ≤ (8 * 36 * 2 ^ 12 * 4 ^ M₀) * (κ₁ * K.P * K.P) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        _ = 8 * (36 * 2 ^ 12 * κ₁ * 4 ^ M₀) * K.P ^ 2 := by ring
    have h1' : 1 ≤ 8 * (36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P) := by
      have h4M : (1 : ℝ) ≤ 4 ^ p.M := one_le_pow₀ (by norm_num)
      have hκ1 : (1 : ℝ) ≤ κ' := le_max_left _ _
      have h36 : (1 : ℝ) ≤ 36 * (2 : ℝ) ^ 12 := by norm_num
      have hprod : (1 : ℝ) ≤ 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h36 hκ1) h4M) hP1
      linarith
    have h2 : (8 * (36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P)) ^ m' ≤ ((8 * lam1) * K.P ^ 2) ^ M₀ :=
      (pow_le_pow_right₀ h1' hm').trans (pow_le_pow_left₀ (by positivity) h1 M₀)
    have h3 : (3 * (2 : ℝ) ^ 6 * κ' * L) ^ a ≤ (192 * κ₁ * K.P) ^ a * L ^ a := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hkL : κ' * L ≤ κ₁ * K.P * L := mul_le_mul_of_nonneg_right hκ'le (by linarith only [hL1])
      calc 3 * (2 : ℝ) ^ 6 * κ' * L = 192 * (κ' * L) := by ring
        _ ≤ 192 * (κ₁ * K.P * L) := mul_le_mul_of_nonneg_left hkL (by norm_num)
        _ = 192 * κ₁ * K.P * L := by ring
    have h4 : Layer.rowG 2 a ≤ Layer.rowG 2 n := Layer.timeRows_ampGen_aux_rowG_le (by norm_num) ha
    have h5 : (192 * κ₁ * K.P) ^ a ≤ (192 * κ₁) ^ n * K.P ^ n := by
      rw [← mul_pow]
      have h192 : (1 : ℝ) ≤ 192 * κ₁ := by linarith only [hκ₁1]
      exact (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h192 hP1) ha).trans
          (le_of_eq (by ring))
    have hX2 : (3 * (2 : ℝ) ^ 6 * κ' * L) ^ a ≤ (192 * κ₁) ^ n * K.P ^ n * L ^ a :=
      h3.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
    have hr0 : 0 ≤ Layer.rowG 2 a := by unfold Layer.rowG; positivity
    have hr0' : 0 ≤ Layer.rowG 2 n := by unfold Layer.rowG; positivity
    have hfin : 54 * (2 : ℝ) ^ 18 * K.P * (7 * g.r₀ / 8)⁻¹ ^ 3 *
        (8 * (36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P)) ^ m' *
          (Layer.rowG 2 a * (3 * (2 : ℝ) ^ 6 * κ' * L) ^ a)
        ≤ 54 * (2 : ℝ) ^ 18 * K.P * (7 * g.r₀ / 8)⁻¹ ^ 3 * (((8 * lam1) * K.P ^ 2) ^ M₀) *
          (Layer.rowG 2 n * ((192 * κ₁) ^ n * K.P ^ n * L ^ a)) := by
      have hg0 : 0 < (7 * g.r₀ / 8)⁻¹ := by have := g.r₀_pos; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul h4 hX2 (by positivity) hr0')
        (by positivity) (by positivity)
    refine hfin.trans (le_of_eq ?_)
    rw [hCJ, hδi, mul_pow, ← pow_mul]; ring)
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i := rfl
  have hrad0 : ∀ s₁, B.rad s₁ 0 = B.rc s₁ := by
    intro s₁; simp [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc,
        RingGeom.rad, Ring3D.rr]
  have hJ1id : ∀ s₁ x, B.PMkappa p.M s₁ x - B.kappaC s₁ =
      Analysis.taylorTrunc p.M (B.kappaEffN s₁) x -
      B.kappaEffN s₁ 0 := by
    intro s₁ x
    simp only [NodeBackground.PMkappa, NodeBackground.kappaC, NodeBackground.kappaEffN,
        NodeBackground.GamC, hrad0]
  obtain ⟨hJ, hhJ⟩ : ∃ hJ : ℝ → R2 → ℝ, hJ = fun s x ↦
      (Analysis.taylorTrunc p.M (B.kappaEffN s) x - B.kappaEffN s 0) * pd 0 (R.X s) x := ⟨_, rfl⟩
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  obtain ⟨s', c, hcoef, hcabs⟩ : ∃ (s' : Fin 2) (c : ℝ),
      ((Def46r.FtO_torqueJet B R p.N (pieceFam Pr p R Nprev i) i).g l s =
        fun t x ↦ c * ((piece Pr p R Nprev i).th.g l s' t x * hJ t x)) ∧ |c| = p.N * l := by
    have hNl : 0 ≤ p.N * l := by positivity
    rcases hs01 with rfl | rfl
    · refine ⟨1, p.N * l, ?_, by rw [abs_of_nonneg hNl]⟩
      funext t x
      rw [hhJ]
      simp [Def46r.FtO_torqueJet, hZ, Layer.requad, Fin.sum_univ_two, hJ1id]
      ring
    · refine ⟨0, -(p.N * l), ?_, by rw [abs_neg, abs_of_nonneg hNl]⟩
      funext t x
      rw [hhJ]
      simp [Def46r.FtO_torqueJet, hZ, Layer.requad, Fin.sum_univ_two, hJ1id]
      ring
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtO_torqueJet B R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
      (fun s₁ ↦ (Def46r.FtO_torqueJet B R p.N (pieceFam Pr p R Nprev i) i).g l s s₁ x)
        (Icc B.tIn B.τ) t) ≤
      trowRhsOm p κ B R C Lr i n k t l (-(2 * p.β))
  rw [hcoef]
  obtain ⟨g₁, hgdef⟩ : ∃ g₁ : ℝ → R2 → ℝ, g₁ = (piece Pr p R Nprev i).th.g l s' := ⟨_, rfl⟩
  rw [← hgdef]
  have hgJ : Layer.EnvSmooth (Icc B.tIn B.τ) g₁ :=
    hgdef ▸ (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS i hi l s').1
  obtain ⟨hX1, -⟩ := Kit.iterPartial_slice_contDiffOn R.X B.tIn B.τ hXj [0]
  have hJ2J : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s₁ x ↦ pd 0 (R.X s₁) x) := hX1
  have hhJJ : Layer.EnvSmooth (Icc B.tIn B.τ) hJ := by rw [hhJ]; exact hJ1J.mul hJ2J
  have hFJ : Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ c * (g₁ t x * hJ t x)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ c * (g₁ z.1 z.2 * hJ z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ)
    exact contDiffOn_const.mul (hgJ.mul hhJJ)
  refine ⟨hFJ, fun t ht ↦ ?_⟩
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
  have hℓ'1 : ℓ' ≤ 1 := by
    have h1 := hN₄ p.N hpN4 (hβ ▸ p.β_pos)
    rw [one_mul, ← hβ] at h1
    have h2 : p.ell = p.N ^ (-(2 * p.β)) := rfl
    have h3 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
    calc ℓ' = p.gammaStar * p.N ^ (-(2 * p.β)) := by rw [hℓ', h2]
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (hγg.trans h1) (Real.rpow_nonneg hNpos.le _)
      _ = 1 := h3
  have hball : Metric.ball (0 : R2) (2 * p.gammaStar * p.ell) = Metric.ball (0 : R2) (2 * ℓ') := by
    rw [hℓ', mul_assoc]
  obtain ⟨Ga, hGa⟩ : ∃ Ga : ℕ → R2 → ℝ, Ga = fun a y ↦
      iteratedDerivWithin a (fun s₁ ↦ g₁ s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J1 : ℕ → R2 → ℝ, J1 = fun b y ↦ iteratedDerivWithin b
      (fun s₁ ↦ Analysis.taylorTrunc p.M (B.kappaEffN s₁) y - B.kappaEffN s₁ 0) (Icc B.tIn B.τ) t :=
        ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J2 : ℕ → R2 → ℝ, J2 = fun d y ↦
      iteratedDerivWithin d (fun s₁ ↦ pd 0 (R.X s₁) y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  obtain ⟨HJ, hHJ⟩ : ∃ HJ : ℕ → R2 → ℝ, HJ = fun b y ↦
      iteratedDerivWithin b (fun s₁ ↦ hJ s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  have hGas : ∀ a, ContDiff ℝ ∞ (Ga a) := fun a ↦ by
    rw [hGa]; exact Layer.timeRows_mul_fun_aux_xsmooth hab g₁ hgJ a t ht
  have hJ1s : ∀ b, ContDiff ℝ ∞ (J1 b) := fun b ↦ by
    rw [hJ1]; exact Layer.timeRows_mul_fun_aux_xsmooth hab _ hJ1J b t ht
  have hJ2s : ∀ d, ContDiff ℝ ∞ (J2 d) := fun d ↦ by
    rw [hJ2]; exact Layer.timeRows_mul_fun_aux_xsmooth hab _ hJ2J d t ht
  have hHJs : ∀ b, ContDiff ℝ ∞ (HJ b) := fun b ↦ by
    rw [hHJ]; exact Layer.timeRows_mul_fun_aux_xsmooth hab hJ hhJJ b t ht
  have hB1 : ∀ b ≤ n, ∀ v : List (Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (J1 b) y| ≤ K0 * (CJ * K.P ^ (2 * M₀ + n + 1) * L ^ b) * ℓ' ^
          (max (1 - v.length) 0) := by
    intro b hb v y hy
    have hyn : ‖y‖ ≤ 2 * ℓ' := by
      have : dist y 0 < 2 * ℓ' := hy
      rw [dist_zero_right] at this; exact this.le
    obtain ⟨Gb, hGb, hrepr⟩ := hJ1repr b hb t ht
    have hJ1b : J1 b = fun x ↦ Analysis.Poly.eval Gb x - Analysis.Poly.eval Gb 0 := by
      rw [hJ1]; exact hrepr
    rw [hJ1b]
    rcases Nat.lt_or_ge (p.M + 2) v.length with hbig | -
    · rw [trow_O7_aux_polyHigh Gb v (by omega) y, abs_zero]; positivity
    · have h := trow_O11_s_cyl_2_aux_polyBall1 Gb (Abar b t) ℓ' (hAbar0 b t) hℓ'pos hℓ'1 hGb v
        (max (1 - v.length) 0) rfl y hyn
      refine h.trans (le_of_eq ?_)
      simp only [hAbar, hK0, hMp]
      ring
  have hB2 : ∀ d ≤ n, ∀ v : List (Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (J2 d) y| ≤ Layer.rowG c₁ n * (2 * Lr) ^ d * K.P ^ v.length *
          p.gauge Cg ^ 2 := by
    intro d hd v y hy
    have hJ2d : J2 d = iteratedPartialDeriv [0] (fun x ↦
        iteratedDerivWithin d (fun s₁ ↦ R.X s₁ x) (Icc B.tIn B.τ) t) := by
      rw [hJ2]; funext y'
      exact Layer.timeRows_Xt_aux_comm hab [0] R.X hXj d t ht y'
    rw [hJ2d, ← Analysis.iterPartial_append]
    have hrow := hXcoef.2 d (by omega) (v.length + 1) t ht
    rw [hball] at hrow
    have h0 : 0 ≤ Layer.rowG c₁ d * (L + K.P ^ 2) ^ d * K.P ^ (v.length + 1 - 1) *
        p.gauge Cg ^ 2 := by
      have : 0 ≤ Layer.rowG c₁ d := by unfold Layer.rowG; positivity
      positivity
    refine (BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn h0 hrow
        (v ++ [0]) (by simp) y hy).trans ?_
    have h1 : Layer.rowG c₁ d ≤ Layer.rowG c₁ n := Layer.timeRows_ampGen_aux_rowG_le hc₁ hd
    have h2 : (L + K.P ^ 2) ^ d ≤ (2 * Lr) ^ d := by
      apply pow_le_pow_left₀ (by positivity); linarith [hBT.planar.P2_le]
    have h3 : K.P ^ (v.length + 1 - 1) = K.P ^ v.length := by congr 1
    rw [h3]
    have : 0 ≤ Layer.rowG c₁ d := by unfold Layer.rowG; positivity
    gcongr
  obtain ⟨AJK, hAJK⟩ : ∃ AJK : ℝ, AJK = 2 ^ (k + n) * K0 * CJ * Layer.rowG c₁ n * K.P ^
      (2 * M₀ + n + 1 + k) * p.gauge Cg ^ 2 :=
    ⟨_, rfl⟩
  have hAJK0 : 0 ≤ AJK := by rw [hAJK]; positivity
  have hHJeq' : ∀ b ≤ n, HJ b = fun y ↦ ∑ d ∈ Finset.range (b + 1),
      (b.choose d : ℝ) * (J1 d y * J2 (b - d) y) := by
    intro b _
    rw [hHJ]; funext y
    dsimp only
    have h1 : ContDiffWithinAt ℝ (b : ℕ) (fun s₁ ↦
        Analysis.taylorTrunc p.M (B.kappaEffN s₁) y - B.kappaEffN s₁ 0)
        (Icc B.tIn B.τ) t := ((Layer.timeRows_mul_fun_aux_tslice hab _ hJ1J y) t ht).of_le
          (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (b : ℕ) (fun s₁ ↦ pd 0 (R.X s₁) y) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hJ2J y) t ht).of_le (by exact_mod_cast le_top)
    have hm := iteratedDerivWithin_mul ht hU h1 h2
    have hfg : (fun s₁ ↦ hJ s₁ y) =
        (fun s₁ ↦ Analysis.taylorTrunc p.M (B.kappaEffN s₁) y - B.kappaEffN s₁ 0) *
        (fun s₁ ↦ pd 0 (R.X s₁) y) := by funext s₁; rw [hhJ]; rfl
    rw [hfg, hm]
    simp only [hJ1, hJ2]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB : ∀ b ≤ n, ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (HJ b) y| ≤ AJK * (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0) := by
    intro b hb v hv y hy
    rw [hHJeq' b hb]
    have hterm : ∀ d ∈ Finset.range (b + 1),
        |(b.choose d : ℝ)| * |iteratedPartialDeriv v (fun y ↦ J1 d y * J2 (b - d) y) y| ≤
          (b.choose d : ℝ) * (2 ^ k * (K0 * (CJ * K.P ^ (2 * M₀ + n + 1) * L ^ d) *
            (Layer.rowG c₁ n * (2 * Lr) ^ (b - d) * p.gauge Cg ^ 2) * K.P ^ k) * ℓ' ^
              (max (1 - v.length) 0)) := by
      intro d hd
      have hd' : d ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      rw [Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hα : 0 ≤ K0 * (CJ * K.P ^ (2 * M₀ + n + 1) * L ^ d) := by positivity
      have hβc : 0 ≤ Layer.rowG c₁ n * (2 * Lr) ^ (b - d) * p.gauge Cg ^ 2 := by positivity
      have h := trow_O7_aux_prodBall (Metric.ball (0 : R2) (2 * ℓ')) (J1 d) (J2 (b - d))
          (hJ1s d) (hJ2s (b - d))
        _ _ K.P ℓ' hα hβc hP1 hℓ'pos hℓ'1 k (fun u z hz ↦ hB1 d (hd'.trans hb) u z hz)
        (fun u z hz ↦ by
          have := hB2 (b - d) (by omega) u z hz
          calc |iteratedPartialDeriv u (J2 (b - d)) z| ≤
                Layer.rowG c₁ n * (2 * Lr) ^ (b - d) * K.P ^
                u.length * p.gauge Cg ^ 2 := this
            _ = Layer.rowG c₁ n * (2 * Lr) ^ (b - d) * p.gauge Cg ^ 2 * K.P ^ u.length := by ring)
        v hv y hy
      exact h
    refine (trow_O7_aux_sumbound (Finset.range (b + 1)) (fun d ↦ (b.choose d : ℝ)) (fun d y ↦
        J1 d y * J2 (b - d) y)
      (fun d _ ↦ (hJ1s d).mul (hJ2s (b - d))) v y _ hterm).trans ?_
    have hLd : ∀ d ≤ b, L ^ d * (2 * Lr) ^ (b - d) ≤ (2 * Lr) ^ b := by
      intro d hd
      have hL2 : L ≤ 2 * Lr := by linarith
      calc L ^ d * (2 * Lr) ^ (b - d) ≤ (2 * Lr) ^ d * (2 * Lr) ^ (b - d) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hL2 d) (by positivity)
        _ = (2 * Lr) ^ b := by rw [← pow_add]; congr 1; omega
    have hterm2 : ∀ d ∈ Finset.range (b + 1),
        (b.choose d : ℝ) * (2 ^ k * (K0 * (CJ * K.P ^ (2 * M₀ + n + 1) * L ^ d) *
            (Layer.rowG c₁ n * (2 * Lr) ^ (b - d) * p.gauge Cg ^ 2) * K.P ^ k) * ℓ' ^
              (max (1 - v.length) 0)) ≤
        (b.choose d : ℝ) * (2 ^ k * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) *
          p.gauge Cg ^ 2 *
            (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0)) := by
      intro d hd
      have hd' : d ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      have := hLd d hd'
      have h0 : 0 ≤ (b.choose d : ℝ) * 2 ^ k * K0 * CJ * Layer.rowG c₁ n * K.P ^
          (2 * M₀ + n + 1 + k) *
          p.gauge Cg ^ 2 *
          ℓ' ^ (max (1 - v.length) 0) := by positivity
      calc (b.choose d : ℝ) * (2 ^ k * (K0 * (CJ * K.P ^ (2 * M₀ + n + 1) * L ^ d) *
            (Layer.rowG c₁ n * (2 * Lr) ^ (b - d) * p.gauge Cg ^ 2) * K.P ^ k) * ℓ' ^
              (max (1 - v.length) 0))
          = ((b.choose d : ℝ) * 2 ^ k * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) *
            p.gauge Cg ^ 2 *
            ℓ' ^ (max (1 - v.length) 0)) * (L ^ d * (2 * Lr) ^ (b - d)) := by rw [pow_add]; ring
        _ ≤ ((b.choose d : ℝ) * 2 ^ k * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) *
            p.gauge Cg ^ 2 *
            ℓ' ^ (max (1 - v.length) 0)) * (2 * Lr) ^ b := mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm2).trans ?_
    rw [← Finset.sum_mul]
    have hchoose : ∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ) = 2 ^ b := by
      exact_mod_cast Nat.sum_range_choose b
    rw [hchoose, hAJK]
    have h2b : (2 : ℝ) ^ b ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hb
    have h0 : 0 ≤ 2 ^ k * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) * p.gauge Cg ^ 2 *
        (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0) := by positivity
    calc (2 : ℝ) ^ b * (2 ^ k * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) *
        p.gauge Cg ^ 2 *
          (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0))
        ≤ 2 ^ n * (2 ^ k * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) * p.gauge Cg ^ 2 *
          (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0)) := mul_le_mul_of_nonneg_right h2b h0
      _ = 2 ^ (k + n) * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) * p.gauge Cg ^
          2 * (2 * Lr) ^ b *
          ℓ' ^ (max (1 - v.length) 0) := by rw [pow_add]; ring
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = |C₀| * Lg ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hAg : ∀ a ≤ n, ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
      |iteratedPartialDeriv u (Ga a) y| ≤ A0 * Lr ^ a * Layer.lamPow p (u.length + a) := by
    intro a ha u hu y
    have h1 := ((hE i hi le_rfl a ha u.length (by omega) t ht) l s').1
    simp only [pieces] at h1
    rw [← hgdef] at h1
    have h2 : Analysis.cnorm u.length (Ga a) ≤
        ENNReal.ofReal (A0 * Lr ^ a * Layer.lamPow p (u.length + a)) := by
      rw [hGa]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have : 0 ≤ Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a) := by
        have := hlam (u.length + a); positivity
      calc C₀ * Real.log p.N ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a)
          = C₀ * (Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a)) := by
            rw [hLg]; ring
        _ ≤ |C₀| * (Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam (u.length + a); positivity) h2 u le_rfl y
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hscale : ∀ a k' : ℕ, k' ≤ 1 → a + 1 ≤ k + n + k' →
      Layer.lamPow p a * ℓ' ^ k' ≤ p.gammaStar * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := by
    intro a k' hk2 hak
    have hkab : (a : ℝ) + 1 ≤ ((k + n : ℕ) : ℝ) + k' := by exact_mod_cast hak
    have hℓk : ℓ' ^ k' = p.gammaStar ^ k' * p.N ^ (-(2 * p.β) * k') := by
      rw [hℓ', mul_pow]; unfold Layer.LayerParams.ell
      rw [← Real.rpow_natCast (p.N ^ (-(2 * p.β))) k', ← Real.rpow_mul hNpos.le]
    rw [hℓk]
    unfold Layer.lamPow
    have hβ0 : 0 < p.β := p.β_pos
    calc p.N ^ (2 * p.β * a) * (p.gammaStar ^ k' * p.N ^ (-(2 * p.β) * k'))
        = p.gammaStar ^ k' * p.N ^ (2 * p.β * a + -(2 * p.β) * k') := by
          rw [Real.rpow_add hNpos]; ring
      _ ≤ p.gammaStar ^ 1 * p.N ^ (2 * p.β * ((k + n : ℕ) : ℝ) + -(2 * p.β)) := by
          apply mul_le_mul (pow_le_pow_right₀ hγ1 hk2) _ (Real.rpow_nonneg hNpos.le _)
              (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN1
          have h2β : 0 ≤ 2 * p.β := by linarith only [hβ0]
          have hh := mul_le_mul_of_nonneg_left hkab h2β
          have e1 : 2 * p.β * ((a : ℝ) + 1) = 2 * p.β * a + 2 * p.β := by ring
          have e2 : 2 * p.β * (((k + n : ℕ) : ℝ) + k') = 2 * p.β * ((k + n : ℕ) : ℝ) +
              2 * p.β * k' := by ring
          have e3 : -(2 * p.β) * (k' : ℝ) = -(2 * p.β * k') := by ring
          rw [e1, e2] at hh
          rw [e3]
          linarith only [hh]
      _ = p.gammaStar * (p.N ^ (2 * p.β * ((k + n : ℕ) : ℝ)) * p.N ^ (-(2 * p.β))) := by
          rw [pow_one, Real.rpow_add hNpos]
  have hscale2 : ∀ a b : ℕ, a + b = n → Lr ^ a * (2 * Lr) ^ b ≤ 2 ^ n * Lr ^ n := by
    intro a b habn
    rw [← habn, mul_pow, pow_add, pow_add]
    have hb2 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ 2 ^ b * (Lr ^ a * Lr ^ b) := by positivity
    calc Lr ^ a * (2 ^ b * Lr ^ b) = 1 * (2 ^ b * (Lr ^ a * Lr ^ b)) := by ring
      _ ≤ 2 ^ a * (2 ^ b * (Lr ^ a * Lr ^ b)) := mul_le_mul_of_nonneg_right hb2 h0
      _ = 2 ^ a * 2 ^ b * (Lr ^ a * Lr ^ b) := by ring
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ,
      Mb =
        A0 * AJK * (p.gammaStar *
          (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) * (2 ^ n * Lr ^ n)) :=
        ⟨_, rfl⟩
  have hN2β : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
  have hMb0 : 0 ≤ Mb := by rw [hMb]; have := hlam (k + n); positivity
  have hsuppg : ∀ s₁ ∈ Icc B.tIn B.τ, tsupport (g₁ s₁) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro s₁ hs₁
    obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS s₁ hs₁
    rw [hgdef]; exact (hsupp1 i hi l s').1.trans hsupp2
  have hclos : closure (Metric.ball (0 : R2) ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hLeib :
      (fun x ↦ iteratedDerivWithin n (fun s₁ ↦ c * (g₁ s₁ x * hJ s₁ x)) (Icc B.tIn B.τ) t) =
      fun x ↦ c * ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (Ga a x * HJ (n - a) x) := by
    funext x
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ g₁ s₁ x) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab g₁ hgJ x) t ht).of_le (by exact_mod_cast le_top)
    have hhx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ hJ s₁ x) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab hJ hhJJ x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_const_mul ht hU c (hgx.mul hhx)]
    have hfg : (fun s₁ ↦ g₁ s₁ x * hJ s₁ x) = (fun s₁ ↦ g₁ s₁ x) * (fun s₁ ↦ hJ s₁ x) := rfl
    rw [hfg, iteratedDerivWithin_mul ht hU hgx hhx]
    simp only [hGa, hHJ]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  change Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n (fun s₁ ↦ c * (g₁ s₁ x * hJ s₁ x)) (Icc B.tIn B.τ) t) ≤ _
  rw [hLeib]
  have hsum : Analysis.cnorm k (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * (Ga a x * HJ (n - a) x)) ≤
      ENNReal.ofReal (2 ^ n * (2 ^ k * Mb)) := by
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    have hterm_s : ∀ a ∈ Finset.range (n + 1),
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (n.choose a : ℝ) * (Ga a y * HJ (n - a) y)) :=
      fun a _ ↦ contDiff_const.mul ((hGas a).mul (hHJs (n - a)))
    rw [Analysis.iterPartial_finset_sum _ _ hterm_s w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Finset.range (n + 1),
        |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * HJ (n - a) y)) x| ≤
            (n.choose a : ℝ) * (2 ^ k * Mb) := by
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
      · have hL := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod
            (Metric.ball (0 : R2) (2 * ℓ')) w (Ga a)
            (HJ (n - a)) Mb
          ((hGas a).of_le (by exact_mod_cast le_top))
            ((hHJs (n - a)).of_le (by exact_mod_cast le_top)) ?_ x hx
        · exact hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hMb0)
        intro u v huv y hy
        have h1 := hAg a ha' u (by omega) y
        have h2 := hB (n - a) (by omega) v (by omega) y hy
        refine (mul_le_mul h1 h2 (abs_nonneg _)
            (by have := hlam (u.length + a); positivity)).trans ?_
        have hs1 := hscale (u.length + a) (max (1 - v.length) 0) (by omega) (by omega)
        have hs2 := hscale2 a (n - a) (by omega)
        have hs12 := mul_le_mul hs1 hs2 (by positivity) (by have := hlam (k + n); positivity)
        calc A0 * Lr ^ a * Layer.lamPow p (u.length + a) * (AJK * (2 * Lr) ^ (n - a) * ℓ' ^
            (max (1 - v.length) 0))
            = A0 * AJK * ((Layer.lamPow p (u.length + a) * ℓ' ^ (max (1 - v.length) 0)) *
              (Lr ^ a * (2 * Lr) ^ (n - a))) := by
              linarith
          _ ≤ A0 * AJK *
              ((p.gammaStar * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))) * (2 ^ n * Lr ^ n)) :=
              mul_le_mul_of_nonneg_left hs12 (by positivity)
          _ = Mb := by rw [hMb]
      · have hx' : x ∉ closure (Metric.ball (0 : R2) ℓ') := fun h ↦ hx (hclos h)
        have hcomm : (fun y ↦ Ga a y * HJ (n - a) y) =
            fun y ↦ HJ (n - a) y * iteratedDerivWithin a (fun s₁ ↦ g₁ s₁ y) (Icc B.tIn B.τ) t := by
          funext y; rw [hGa]; ring
        rw [hcomm, Layer.timeRows_smulFun_aux_vanish g₁ hsuppg (HJ (n - a)) a ht w hx', abs_zero]
        positivity
    calc ∑ a ∈ Finset.range (n + 1),
          |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * HJ (n - a) y)) x|
        ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (2 ^ k * Mb) := Finset.sum_le_sum hterm
      _ = (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ)) * (2 ^ k * Mb) := by rw [Finset.sum_mul]
      _ = 2 ^ n * (2 ^ k * Mb) := by
          congr 1
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h2kM : (0 : ℝ) ≤ 2 ^ n * (2 ^ k * Mb) :=
    mul_nonneg (pow_nonneg (by norm_num) n) (mul_nonneg (pow_nonneg (by norm_num) k) hMb0)
  refine (Layer.cnorm_const_mul_le_of_le h2kM hsum c).trans ?_
  change ENNReal.ofReal (|c| * (2 ^ n * (2 ^ k * Mb))) ≤ ENNReal.ofReal (B.nu κ p.N * l *
    (C * Real.log p.N ^ C * B.sigma κ * Lr ^ n * envScale p R i t *
      Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hcabs, ← hLg]
  obtain ⟨hk0, _, hk2⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hνσ : B.nu κ p.N * B.sigma κ = p.N * κ := by
    rw [hν, hσ, Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
      show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
      Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]
  have hPg : K.P ≤ Lg ^ Cg := hgauge ▸ hG.P
  have hAJKle : AJK ≤ KA * (Lg ^ Cg) ^ eA := by
    rw [hAJK, hKA, heA, hgauge]
    have h1 : K.P ^ (2 * M₀ + n + 1 + k) ≤ (Lg ^ Cg) ^ (2 * M₀ + n + 1 + k) :=
      pow_le_pow_left₀ hP0.le hPg _
    calc 2 ^ (k + n) * K0 * CJ * Layer.rowG c₁ n * K.P ^ (2 * M₀ + n + 1 + k) * (Lg ^ Cg) ^ 2
        ≤ 2 ^ (k + n) * K0 * CJ * Layer.rowG c₁ n * (Lg ^ Cg) ^ (2 * M₀ + n + 1 + k) *
          (Lg ^ Cg) ^ 2 := by
          have : 0 ≤ (Lg ^ Cg) ^ 2 := by positivity
          gcongr
      _ = 2 ^ (k + n) * K0 * CJ * Layer.rowG c₁ n * (Lg ^ Cg) ^ (2 * M₀ + n + 1 + k + 2) := by
        rw [pow_add _ _ 2]; ring
  have key := trow_O7_aux_gauge (κ := κ) (N := p.N) (σν := B.nu κ p.N * B.sigma κ) l hLgpos hlog
    (hgauge ▸ hk2) hγpos.le hγg hKA0 hAJKle hQ₁ hCdef hA0 hMb henv
    (pow_nonneg hLr0 n) (hlam (k + n)).le hN2β.le hNpos.le hνσ
  calc p.N * l * (2 ^ n * (2 ^ k * Mb)) ≤ l * (C * Lg ^ C * (B.nu κ p.N * B.sigma κ) * Lr ^ n *
      envScale p R i t *
        Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := key
    _ = B.nu κ p.N * l * (C * Lg ^ C * B.sigma κ * Lr ^ n * envScale p R i t *
        Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := by
        linarith

/-- The pumping coefficient `g_z` is the pumping field at the node. -/
theorem trow_O9_s_unq_4_aux_c2_gz_node {g : RingGeom} (B : NodeBackground g) (t : ℝ) :
    B.gz t = B.gzField t 0 := by
  unfold NodeBackground.gz NodeBackground.gzField Layer.Background.G
  have hr : B.rad t 0 = B.rc t := by
    simp [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc]
  rw [hr]
  simp [e]

/-- The Taylor polynomial of degree `M` of the effective buoyancy field is jointly smooth, and every
space derivative of its `a`-th time derivative, `a ≤ i`, on the ball of radius `2 ℓ'` is at most
`Ak a` times the polynomial constant `(M + 1) ^ 2 (M + 1) ^ (M + 2) (M + 1) ^ (M + 2) 2 ^ M`. -/
theorem trow_O9_s_unq_4_aux_c2_PMkappaTime {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed) :
    let κ' : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)
    let L1 : ℝ := max L 1
    let Λb : ℝ := 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P
    let Rb : ℝ := 3 * (2 : ℝ) ^ 6 * κ' * L1
    let δi : ℝ := (7 * g.r₀ / 8)⁻¹
    let Ak : ℕ → ℝ := fun a ↦
      (54 * (2 : ℝ) ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a)
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ B.PMkappa p.M t x) ∧
    ∀ a ≤ i, ∀ t ∈ Icc B.tIn B.τ, ∀ (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ 1 → ∀ (w : List (Fin 2)),
      ∀ y : R2, ‖y‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMkappa p.M s x) (Icc B.tIn B.τ) t) y| ≤
          ((p.M : ℝ) + 1) ^ 2 * (Ak a * ((p.M : ℝ) + 1) ^ (p.M + 2) *
            ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) := by
  intro κ' L1 Λb Rb δi Ak
  have hab := hW.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hκ1 : 1 ≤ κ' := le_max_left _ _
  have hΛb1 : 1 ≤ 8 * Λb := by
    have : (1 : ℝ) ≤ Λb := by
      change 1 ≤ 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P
      have h4 : (1 : ℝ) ≤ 4 ^ p.M := one_le_pow₀ (by norm_num)
      have := mul_le_mul hκ1 h4 zero_le_one (zero_le_one.trans hκ1)
      nlinarith
    linarith
  obtain ⟨hk, -⟩ := trow_O7_aux_d_kappaEffRows hBT hW (c := 2) le_rfl
  have hmono : ∀ a ≤ i, ∀ m ≤ p.M, ∀ t ∈ Icc B.tIn B.τ,
      (54 * (2 : ℝ) ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ m * (Layer.rowG 2 a * Rb ^ a) ≤ Ak a := by
    intro a _ m hm t _
    change _ ≤ (54 * (2 : ℝ) ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a)
    have hG : 0 ≤ Layer.rowG 2 a * Rb ^ a := by unfold Layer.rowG; positivity
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛb1 hm) (by positivity)) hG
  have hAk0 : ∀ a, 0 ≤ Ak a := fun a ↦ by
    change (0 : ℝ) ≤ (54 * (2 : ℝ) ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a)
    unfold Layer.rowG; positivity
  exact trow_O9_s_unq_4_aux_c2_coeffBall hab p.M hk (Abar := fun a _ ↦ Ak a)
      (fun a _ ↦ hAk0 a) hmono

end Layer
end Ring
end EulerBlowup
