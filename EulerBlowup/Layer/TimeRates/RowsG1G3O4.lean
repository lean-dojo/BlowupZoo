/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PolyFam
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import EulerBlowup.Layer.Recipe.RowsO3O11
import EulerBlowup.Layer.TimeRates.PresRows.VelocityParts
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.TimeRates.RowsG1G3O4.TaylorSource

/-!
# Time row O4

The time version of row O4 of the source table (`trow_O4`): the time derivatives of the advection
Taylor source of a piece satisfy the vorticity time row with exponent `-1`. The proof bounds the
time rows of the gradient of the vorticity Taylor polynomial, of the Taylor polynomial of `Ω / r`
and of the model velocity presentation of the piece (`trow_O4_s_pot_6_aux_core`). Rows G1 and G3
are in `EulerBlowup.Layer.TimeRates.RowsG1G3O4.TransportSource` and
`EulerBlowup.Layer.TimeRates.RowsG1G3O4.TaylorSource`.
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

/-- Functions equal on an open set containing 0 have the same Taylor truncation. -/
private theorem trow_O4_s_pot_6_aux_TTcongr (M : ℕ) {f g : R2 → ℝ} {S : Set R2} (hS : IsOpen S)
    (h0 : (0 : R2) ∈ S)
    (h : EqOn f g S) : Analysis.taylorTrunc M f = Analysis.taylorTrunc M g := by
  funext x
  unfold Analysis.taylorTrunc Analysis.mixedPartial
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BoussinesqBlowup.Evolution.iterPartial_congr hS h _ h0]

/-- A jointly smooth field equal to the background vorticity on the ball of radius `R₀ / 3`. -/
private theorem trow_O4_s_pot_6_aux_OmSmooth {B : NodeBackground g} (hwf : B.WellFormed) :
    ∃ Omt : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc B.tIn B.τ) Omt ∧
    ∀ s, ∀ x ∈ Metric.ball (0 : R2) (g.R₀ / 3), Omt s x = B.Om s x := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hR := g.R₀_pos
  have hRr := g.R₀_le
  have hHo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    row_O7_s_pot_6_aux_hpN hwf.node_ok
  have hbH : Metric.ball (0 : R2) g.R₀ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun x hx ↦
    row_O7_s_pot_6_aux_hpρ g g.R₀ (by linarith)
      (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hx))
  have hF0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono hsub
  obtain ⟨Ut, hUt, hUtEq⟩ :=
    recipe_iterHyp_s_pot_6_aux_ext hHo hR (row_O7_s_pot_6_aux_hpρ g g.R₀ (by linarith)) B.U hF0
  have hU :
      ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Ut t x i)) (Icc B.tIn B.τ ×ˢ univ)) := by
    fun_prop
  have hC := Layer.piece_jointSmooth_auxJ_sub (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 (hU 1))
    (Layer.piece_jointSmooth_auxJ_pderiv hAU 1 (hU 0))
  simp only [Layer.piece_jointSmooth_auxJ_unc] at hC
  have hEq : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) g.R₀,
      B.Om t x = ∂[0] (fun y ↦ Ut t y 1) x - ∂[1] (fun y ↦ Ut t y 0) x := by
    intro t ht x hx
    have hxN : x ∈ halfPlaneN g (B.xc t) := (hsub (mk_mem_prod ht (hbH hx))).2
    have hOm : B.Om t x = curl2 (B.U t) x := by
      exact hwf.Om_eq t ht x hxN
    rw [hOm]
    have hE1 : EqOn (fun y ↦ B.U t y 1) (fun y ↦ Ut t y 1) (Metric.ball (0 : R2) g.R₀) :=
      fun y hy ↦ by
      grind
    have hE0 : EqOn (fun y ↦ B.U t y 0) (fun y ↦ Ut t y 0) (Metric.ball (0 : R2) g.R₀) :=
      fun y hy ↦ by
      grind
    change iteratedPartialDeriv [0] (fun y ↦ B.U t y 1) x -
        iteratedPartialDeriv [1] (fun y ↦ B.U t y 0) x =
      iteratedPartialDeriv [0] (fun y ↦ Ut t y 1) x - iteratedPartialDeriv [1] (fun y ↦ Ut t y 0) x
    rw [BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball hE1 _ hx,
        BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball hE0 _ hx]
  have hF1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) g.R₀) :=
    (hC.mono (Set.prod_mono le_rfl (Set.subset_univ _))).congr fun z hz ↦ hEq z.1 hz.1 z.2 hz.2
  obtain ⟨Omt, hOmt, hOmtEq⟩ :=
    recipe_iterHyp_s_pot_6_aux_ext Metric.isOpen_ball (ρ := g.R₀ / 3) (by positivity)
    (Metric.closedBall_subset_ball (by linarith)) B.Om hF1
  exact ⟨Omt, by simpa [Layer.EnvSmooth, Layer.piece_jointSmooth_auxJ_unc] using hOmt, hOmtEq⟩

/-- Time rows of the gradient of the vorticity Taylor polynomial on the unit ball:
`CJ P ^ (M + 1) L ^ a`. -/
private theorem trow_O4_s_pot_6_aux_gradOmT (M kTop : ℕ) : ∃ CJ : ℝ, 0 ≤ CJ ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) (B : NodeBackground g) (K : Layer.S4Const) (jm : ℕ) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jm L → M = p.M →
      ∀ (i : Fin 2),
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd i (B.PMOm M s) x) ∧
        ∀ a ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ kTop →
        ∀ x ∈ Metric.ball (0 : R2) 1,
          |iteratedPartialDeriv v (fun x ↦
              iteratedDerivWithin a (fun s ↦ pd i (B.PMOm M s) x) (Icc B.tIn B.τ) t) x| ≤
            CJ * K.P ^ (M + 1) * L ^ a := by
  obtain ⟨CT, hCT, hT⟩ := BoussinesqBlowup.Evolution.cnormOn_taylorTrunc_le M (kTop + 1) 1
  refine ⟨CT, hCT, fun p B K jm L hwf hbg hM i ↦ ?_⟩
  have hab : B.tIn < B.τ := hwf.tIn_lt
  obtain ⟨Omt, hOm, hOmEq⟩ := trow_O4_s_pot_6_aux_OmSmooth hwf
  have hR3 : 0 < g.R₀ / 3 := by have := g.R₀_pos; positivity
  have hTT : ∀ s, Analysis.taylorTrunc M (B.Om s) = Analysis.taylorTrunc M (Omt s) := fun s ↦
    trow_O4_s_pot_6_aux_TTcongr M Metric.isOpen_ball (Metric.mem_ball_self hR3)
      (fun y hy ↦ (hOmEq s y hy).symm)
  obtain ⟨hsM, hcM⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab Omt hOm M
  have hpM := Layer.timeRows_parA_aux_pdw _ hsM [i]
  have hfam : (fun s x ↦ pd i (B.PMOm M s) x) = fun s x ↦
      iteratedPartialDeriv [i] (fun y ↦ Analysis.taylorTrunc M (Omt s) y) x := by
    funext s x
    change iteratedPartialDeriv [i] (fun y ↦ Analysis.taylorTrunc M (B.Om s) y) x = _
    rw [hTT s]
  refine ⟨by rw [hfam]; exact hpM, ?_⟩
  intro a ha t ht v hv x hx
  set gg : R2 → ℝ := fun y ↦ iteratedDerivWithin a (fun s ↦ B.Om s y) (Icc B.tIn B.τ) t with hgdef
  have hP1 := K.P_one
  have hK0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hL0 : 0 < L := lt_of_lt_of_le hK0 hbg.planar.P_le
  have hJ0 : 0 ≤ K.P ^ (M + 1) * L ^ a := by positivity
  have hJ : ∀ p' q' : ℕ, p' + q' ≤ M → |Analysis.mixedPartial p' q' gg 0| ≤
      K.P ^ (M + 1) * L ^ a := by
    intro p' q' hpq
    have h1 := hbg.dtOm' a ha t ht M (by rw [hM]; nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hJ0 h1 _ (by simp; omega) 0
      (Metric.mem_ball_self (by norm_num))
  have hid : (fun x ↦ iteratedDerivWithin a (fun s ↦ pd i (B.PMOm M s) x) (Icc B.tIn B.τ) t) =
      iteratedPartialDeriv [i] (Analysis.taylorTrunc M gg) := by
    funext x'
    have e1 : (fun s ↦ pd i (B.PMOm M s) x') = fun s ↦
        pd i (fun y ↦ Analysis.taylorTrunc M (Omt s) y) x' :=
      funext fun s ↦ congrFun (congrFun hfam s) x'
    rw [e1, ← Layer.timeRows_recip_aux_comm hab i a _ hsM t ht x']
    change iteratedPartialDeriv [i] (fun y ↦
        iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc M (Omt s) y) (Icc B.tIn B.τ) t) x' = _
    have e2 :
        (fun y ↦ iteratedDerivWithin a (fun s ↦
          Analysis.taylorTrunc M (Omt s) y) (Icc B.tIn B.τ) t) =
        Analysis.taylorTrunc M gg := by
      funext y
      rw [hcM a t ht y]
      refine congrFun (trow_O4_s_pot_6_aux_TTcongr M Metric.isOpen_ball
          (Metric.mem_ball_self hR3) (fun z hz ↦ ?_)) y
      show iteratedDerivWithin a (fun s ↦ Omt s z) (Icc B.tIn B.τ) t = gg z
      simp only [hgdef]
      congr 1; funext s; exact hOmEq s z hz
    rw [e2]
  rw [hid, ← Analysis.iterPartial_append]
  have hb := hT gg (K.P ^ (M + 1) * L ^ a) hJ0 hJ
  exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (mul_nonneg hCT hJ0) hb (v ++ [i])
      (by simp; omega) x hx |>.trans (le_of_eq (by ring))

/-- Time rows of the Taylor polynomial of `Ω / r` on the unit ball. -/
private theorem trow_O4_s_pot_6_aux_PMOmOverRT (g : RingGeom) (M kTop jm : ℕ) : ∃ CJ : ℝ, 0 ≤ CJ ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) (B : NodeBackground g) (K : Layer.S4Const) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jm L → M = p.M →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ B.PMOmOverR M s x) ∧
      ∀ a ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ kTop →
      ∀ x ∈ Metric.ball (0 : R2) 1,
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMOmOverR M s x) (Icc B.tIn B.τ) t) x| ≤
          CJ * K.P ^ (a + 1) * (K.P + 1 + g.r₀⁻¹) ^ (2 * M) * L ^ a := by
  obtain ⟨CT, hCT, hT⟩ := BoussinesqBlowup.Evolution.cnormOn_taylorTrunc_le M kTop 1
  obtain ⟨Cr, hCr0, hrad⟩ := timeRows_radInv_ring g jm M
  refine ⟨CT * (2 ^ M * 2 ^ jm * Cr), by positivity, fun p B K L hwf hbg hM ↦ ?_⟩
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hP1 := K.P_one
  have hK0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hL1 : 1 ≤ L := hP1.trans hbg.planar.P_le
  have hr0 : 0 < g.r₀ := g.r₀_pos
  set Λ : ℝ := K.P + 1 + g.r₀⁻¹ with hΛ
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; have := inv_pos.mpr hr0; linarith
  have hΛr : g.r₀⁻¹ ≤ Λ := by rw [hΛ]; linarith
  have hΛK : K.P ≤ Λ := by rw [hΛ]; have := inv_pos.mpr hr0; linarith
  have hxcr : ∀ n, 1 ≤ n → n ≤ jm → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤ K.P * L ^ n := by
    intro n hn1 hnj t ht
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    calc ‖iteratedDerivWithin (i + 1) B.xc (Icc B.tIn B.τ) t‖ ≤
          K.P * L ^ i := hbg.dtXc i (by omega) t ht
      _ ≤ K.P * L ^ (i + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hK0.le
  obtain ⟨qr, hqrs, hqr_eq, hqr_rows⟩ :=
    hrad hab B.xc hwf.node_ok hwf.smoothxc K.P L Λ hP1 hL1 hΛr hxcr
  obtain ⟨Omt, hOm, hOmEq⟩ := trow_O4_s_pot_6_aux_OmSmooth hwf
  set U : ℝ → R2 → ℝ := fun s x ↦ Omt s x * qr s x
  have hUs : Layer.EnvSmooth (Icc B.tIn B.τ) U := hOm.mul hqrs
  have hR0 : 0 < g.R₀ := g.R₀_pos
  have hR3 : 0 < g.R₀ / 3 := by positivity
  have hb3 : Metric.ball (0 : R2) (g.R₀ / 3) ⊆ Metric.ball (0 : R2) g.R₀ :=
    Metric.ball_subset_ball (by linarith)
  have hPM : ∀ s ∈ Icc B.tIn B.τ, B.PMOmOverR M s = Analysis.taylorTrunc M (U s) := by
    intro s hs
    refine trow_O4_s_pot_6_aux_TTcongr M Metric.isOpen_ball (Metric.mem_ball_self hR3) fun y hy ↦ ?_
    change B.Om s y / B.rad s y = Omt s y * qr s y
    rw [hOmEq s y hy, hqr_eq s hs y (hb3 hy), div_eq_mul_inv]; rfl
  obtain ⟨hsM, hcM⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab U hUs M
  refine ⟨hsM.congr fun z hz ↦ (congrFun (hPM z.1 (Set.mem_prod.1 hz).1) z.2 : _), ?_⟩
  intro a ha t ht v hv x hx
  have heq : (fun x ↦ iteratedDerivWithin a (fun s ↦ B.PMOmOverR M s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc M (U s) x) (Icc B.tIn B.τ) t := by
    funext x'
    exact iteratedDerivWithin_congr (fun s hs ↦ (congrFun (hPM s hs) x' : _)) ht
  rw [heq]
  set ℓ₀ : ℝ := min 1 (g.R₀ / 8)
  have hℓ₀0 : 0 < ℓ₀ := lt_min one_pos (by linarith)
  have hball2 : Metric.ball (0 : R2) (2 * ℓ₀) ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (by have := min_le_left (1 : ℝ) (g.R₀ / 8); linarith)
  have hballR : Metric.ball (0 : R2) (2 * ℓ₀) ⊆ Metric.ball (0 : R2) g.R₀ :=
    Metric.ball_subset_ball (by have := min_le_right (1 : ℝ) (g.R₀ / 8); linarith)
  have hball3 : Metric.ball (0 : R2) (2 * ℓ₀) ⊆ Metric.ball (0 : R2) (g.R₀ / 3) :=
    Metric.ball_subset_ball (by have := min_le_right (1 : ℝ) (g.R₀ / 8); linarith)
  have hFb : ∀ m ≤ a, ∀ u : List (Fin 2), u.length ≤ M → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ₀),
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin m (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) y| ≤
        (K.P * Λ ^ M * L ^ m) * Λ ^ u.length := by
    intro m hm u hu y hy
    have h1 :=
      hbg.dtOm' m (hm.trans ha) t ht M (by rw [hM]; nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    have h2 := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1 u
        hu y (hball2 hy)
    have h3 : K.P ^ M ≤ Λ ^ M := pow_le_pow_left₀ hK0.le hΛK M
    have h4 : (1 : ℝ) ≤ Λ ^ u.length := one_le_pow₀ hΛ1
    calc |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin m (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) y|
        ≤ K.P ^ (M + 1) * L ^ m := h2
      _ = (K.P * K.P ^ M * L ^ m) * 1 := by ring
      _ ≤ (K.P * Λ ^ M * L ^ m) * Λ ^ u.length := by gcongr
  have hTb : ∀ m ≤ a, ∀ w : List (Fin 2), w.length ≤ M → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ₀),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin m (fun s ↦ qr s x) (Icc B.tIn B.τ) t) y| ≤
        (Cr * K.P ^ m * L ^ m) * Λ ^ w.length :=
    fun m hm w hw y hy ↦ (hqr_rows m (hm.trans ha) t ht w hw y (hballR hy)).trans
          (le_of_eq (by ring))
  have hFb' : ∀ m ≤ a, ∀ u : List (Fin 2), u.length ≤ M → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ₀),
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin m (fun s ↦ Omt s x) (Icc B.tIn B.τ) t) y| ≤
        (K.P * Λ ^ M * L ^ m) * Λ ^ u.length := by
    intro m hm u hu y hy
    rw [BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball (fun x hx ↦
      (by congr 1; funext s; exact hOmEq s x hx :
        iteratedDerivWithin m (fun s ↦ Omt s x) (Icc B.tIn B.τ) t =
          iteratedDerivWithin m (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t)) u (hball3 hy)]
    exact hFb m hm u hu y hy
  obtain ⟨-, hPb⟩ := timeRows_vring_s_asm_3_aux_prod2 hab Omt qr hOm hqrs ht M
    (fun m ↦ K.P * Λ ^ M * L ^ m) (fun m ↦ Cr * K.P ^ m * L ^ m) (fun m _ ↦ by positivity)
      (fun m _ ↦ by positivity)
    hΛ1 le_rfl hFb' hTb
  set gg : R2 → ℝ := fun y ↦ iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t
  set J : ℝ := 2 ^ M * 2 ^ jm * Cr * K.P ^ (a + 1) * Λ ^ (2 * M) * L ^ a with hJdef
  have hJ0 : 0 ≤ J := by positivity
  have hsum : ∑ i ∈ Finset.range (a + 1),
      (a.choose i : ℝ) * ((K.P * Λ ^ M * L ^ i) * (Cr * K.P ^ (a - i) * L ^ (a - i))) ≤
      2 ^ jm * Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a := by
    have hterm : ∀ i ∈ Finset.range (a + 1),
        (a.choose i : ℝ) * ((K.P * Λ ^ M * L ^ i) * (Cr * K.P ^ (a - i) * L ^ (a - i))) ≤
        (a.choose i : ℝ) * (Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a) := by
      intro i hi
      have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hKa : K.P ^ (a - i) ≤ K.P ^ a := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
      have hLL : L ^ i * L ^ (a - i) = L ^ a := by rw [← pow_add, Nat.add_sub_cancel' hia]
      calc (K.P * Λ ^ M * L ^ i) * (Cr * K.P ^ (a - i) * L ^ (a - i))
          = Cr * (K.P * K.P ^ (a - i)) * Λ ^ M * (L ^ i * L ^ (a - i)) := by ring
        _ ≤ Cr * (K.P * K.P ^ a) * Λ ^ M * (L ^ i * L ^ (a - i)) := by gcongr
        _ = Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a := by rw [hLL]; ring
    calc ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * ((K.P * Λ ^ M * L ^ i) *
        (Cr * K.P ^ (a - i) * L ^ (a - i)))
        ≤ ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * (Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ)) *
          (Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a) := by rw [Finset.sum_mul]
      _ = 2 ^ a * (Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a) := by
        congr 1; exact_mod_cast Nat.sum_range_choose a
      _ ≤ 2 ^ jm * (Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (by positivity)
      _ = _ := by ring
  have hjets : ∀ p' q' : ℕ, p' + q' ≤ M → |Analysis.mixedPartial p' q' gg 0| ≤ J := by
    intro p' q' hpq
    have h := hPb a le_rfl (List.replicate p' 0 ++ List.replicate q' 1) (by simp; omega) 0
        (Metric.mem_ball_self (by positivity))
    refine h.trans ?_
    have hw : (List.replicate p' (0 : Fin 2) ++ List.replicate q' 1).length ≤ M := by simp; omega
    have h2 : (2 : ℝ) ^ (List.replicate p' (0 : Fin 2) ++ List.replicate q' 1).length ≤ 2 ^ M :=
      pow_le_pow_right₀ (by norm_num) hw
    have hΛw : Λ ^ (List.replicate p' (0 : Fin 2) ++ List.replicate q' 1).length ≤ Λ ^ M :=
      pow_le_pow_right₀ hΛ1 hw
    calc 2 ^ (List.replicate p' (0 : Fin 2) ++ List.replicate q' 1).length *
          (∑ i ∈ Finset.range (a + 1),
            (a.choose i : ℝ) * ((K.P * Λ ^ M * L ^ i) * (Cr * K.P ^ (a - i) * L ^ (a - i)))) *
          Λ ^ (List.replicate p' (0 : Fin 2) ++ List.replicate q' 1).length
        ≤ 2 ^ M * (2 ^ jm * Cr * K.P ^ (a + 1) * Λ ^ M * L ^ a) * Λ ^ M := by gcongr
      _ = J := by rw [hJdef]; ring
  have hid :
      (fun x ↦ iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc M (U s) x) (Icc B.tIn B.τ) t) =
      Analysis.taylorTrunc M gg := by grind
  rw [hid]
  have hb := hT gg J hJ0 hjets
  refine (BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
      (mul_nonneg hCT hJ0) hb v hv x hx).trans
      (le_of_eq ?_)
  rw [hJdef]; ring

/-- Binomial sum of the tail terms of row O4, at most
`2 ^ n 2 ^ m Kc (m + 1) Z B₀ / NL λ ^ m Lr ^ n`. -/
private theorem trow_O4_s_pot_6_aux_coreTail (n m : ℕ) (u : ℕ → ℕ → ℝ) (PC : ℕ → ℝ)
    (Kc Z B₀ Lr lam Λ NL : ℝ)
    (hKc : 0 ≤ Kc) (hZ : 0 ≤ Z) (hB₀ : 0 ≤ B₀) (hLr : 0 ≤ Lr) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ lam) (hNL : 0 < NL)
    (hu : ∀ a ≤ n, ∀ i ≤ m, u a i ≤ Z * (PC a / NL * lam ^ i)) (hPC : ∀ a ≤ n, PC a ≤ B₀ * Lr ^ a) :
    ∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ) * (2 ^ m * (Kc * Lr ^ (n - m')) *
        ∑ i ∈ Finset.range (m + 1), u m' i * Λ ^ (m - i)) ≤
      2 ^ n * (2 ^ m * Kc * (((m : ℝ) + 1) * (Z * (B₀ / NL)) * lam ^ m)) * Lr ^ n := by
  have hIn : ∀ a ≤ n, ∑ i ∈ Finset.range (m + 1), u a i * Λ ^ (m - i) ≤
      ((m : ℝ) + 1) * (Z * (B₀ * Lr ^ a / NL)) * lam ^ m := by
    intro a ha
    have hZ0 : 0 ≤ Z * (B₀ * Lr ^ a / NL) := by positivity
    refine Layer.timeRows_rowTh_taylor_aux_innerSum _ _ lam Λ m hZ0 hΛ0 hΛ fun i hi ↦ ?_
    refine (hu a ha i hi).trans ?_
    have hlam0 : 0 ≤ lam := hΛ0.trans hΛ
    have h2 : PC a / NL ≤ B₀ * Lr ^ a / NL := div_le_div_of_nonneg_right (hPC a ha) hNL.le
    have h4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hlam0 i)
    calc Z * (PC a / NL * lam ^ i) ≤
          Z * (B₀ * Lr ^ a / NL * lam ^ i) := mul_le_mul_of_nonneg_left h4 hZ
      _ = _ := by ring
  have hterm : ∀ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ) * (2 ^ m * (Kc * Lr ^ (n - m')) *
      ∑ i ∈ Finset.range (m + 1), u m' i * Λ ^ (m - i)) ≤
      (n.choose m' : ℝ) * (2 ^ m * Kc * (((m : ℝ) + 1) * (Z * (B₀ / NL)) * lam ^ m)) * Lr ^ n := by
    intro m' hm'
    have hmn : m' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
    have h1 := hIn m' hmn
    have hLL : Lr ^ (n - m') * Lr ^ m' = Lr ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
    calc (n.choose m' : ℝ) * (2 ^ m * (Kc * Lr ^ (n - m')) * ∑ i ∈ Finset.range (m + 1),
        u m' i * Λ ^ (m - i))
        ≤ (n.choose m' : ℝ) * (2 ^ m * (Kc * Lr ^ (n - m')) *
          (((m : ℝ) + 1) * (Z * (B₀ * Lr ^ m' / NL)) * lam ^ m)) := by
          gcongr
      _ = (n.choose m' : ℝ) * (2 ^ m * Kc * (((m : ℝ) + 1) * (Z * (B₀ / NL)) * lam ^ m)) *
          (Lr ^ (n - m') * Lr ^ m') := by
          ring
      _ = _ := by rw [hLL]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hchoose : ∑ m' ∈ Finset.range (n + 1), (n.choose m' : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hchoose]

set_option maxHeartbeats 800000 in
-- 255388 heartbeats: 25 `positivity`, 20 `linarith`, 5 `omega`; 314-line proof, 22-line statement
/-- Time rows of the model velocity presentation of piece `j`:
`C' (log N) ^ C' ν N⁻¹ (L + b σ) ^ a envScale j λ (N ^ (2β)) ^ i'`. -/
private theorem trow_O4_s_pot_6_aux_vMrows (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → n ≤ jt → ∀ (bbar : ℝ), 0 ≤ bbar →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      ∀ (d : Fin 2) (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        Layer.EnvSmooth (Icc B.tIn B.τ)
          ((vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l q) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          (∀ a ≤ n, tsupport (fun x ↦ iteratedDerivWithin a
              (fun s ↦ (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l q s x)
                (Icc B.tIn B.τ) t) ⊆
            Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
          ∀ a ≤ n, ∀ i' ≤ m, Analysis.cn i' (fun x ↦ iteratedDerivWithin a
              (fun s ↦ (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l q s x)
                (Icc B.tIn B.τ) t) ≤
            C' * Real.log p.N ^ C' * (B.nu κ p.N * p.N ^ (-1 : ℝ)) * (L + bbar * B.sigma κ) ^ a *
              envScale p R j t *
              Layer.lamPow p n * (p.N ^ (2 * p.β)) ^ i' := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m n j _ C₀ ↦ ⟨0, le_rfl, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N5, hN5⟩ := envTimeRows_of_envTimeBound_ring g β Cg
  obtain ⟨cX, hcX1, NX, hNX⟩ := timeRows_X_node_ring g β Cg
  obtain ⟨N7, hN7⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨N8, hN8⟩ := Layer.polylog_absorb 4 Cg (2 * β) (by positivity)
  refine ⟨max N5 (max NX (max N7 N8)), fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨C4, hC4, e4, h4⟩ := trow_G3_s_cyl_1_aux_vMcoef g n (m + 2 * Mβ + 3)
  set c₁ : ℝ := max C₀ 1 with hc₁
  set Cf : ℝ := ((m + 2 * Mβ + 3 + 1 : ℕ) : ℝ) * c₁ with hCf
  set rg : ℝ := Layer.rowG cX n with hrg
  set A₁ : ℝ := ((n : ℝ) + 1) * C4 * Cf * (3 + rg) ^ e4 * 2 ^ n with hA₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁1
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have hrg1 : 1 ≤ rg := by rw [hrg]; unfold Layer.rowG; exact one_le_pow₀ hcX1
  have hrg0 : 0 ≤ rg := zero_le_one.trans hrg1
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  refine ⟨A₁ + |Cg| * ((2 * e4 + n : ℕ) : ℝ) + Cf, by positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hnj bbar hbbar hE' d l hl1 q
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
  have hℓ4le : 4 * (p.gammaStar * p.ell) ≤ 1 := by
    have h := hN8 p.N hpN8
    rw [← hpβ] at h
    have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hγg
    have h2 : 4 * p.gammaStar ≤ p.N ^ (2 * p.β) := le_trans (by linarith) h
    calc 4 * (p.gammaStar * p.ell) = (4 * p.gammaStar) * p.ell := by ring
      _ ≤ p.N ^ (2 * p.β) * p.ell := mul_le_mul_of_nonneg_right h2 hell0.le
      _ = 1 := by rw [← hℓinv, inv_mul_cancel₀ hell0.ne']
  have hℓ2le : 2 * (p.gammaStar * p.ell) ≤ 1 := by nlinarith [hγ0, hell0.le]
  have hℓ2pos : 0 < 2 * (p.gammaStar * p.ell) := by positivity
  have hΛ1 : 1 ≤ (2 * (p.gammaStar * p.ell))⁻¹ := (one_le_inv₀ hℓ2pos).mpr hℓ2le
  have hΛlam : (2 * (p.gammaStar * p.ell))⁻¹ ≤ p.N ^ (2 * p.β) := by
    rw [← hℓinv]
    refine inv_anti₀ hell0 ?_
    have : p.ell * 1 ≤ p.ell * (2 * p.gammaStar) := mul_le_mul_of_nonneg_left (by linarith) hell0.le
    linarith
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
  have henv0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R j t' := fun t' ht' ↦ by
    unfold envScale
    have := (hA t' ht').1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  set U : ℝ → R2 → ℝ := (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l q with hU
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hXn := hNX p hpβ hpNX R K Nprev hH hA jt L hBT (p.gauge Cg ^ 2) hMX
  have hCTR := hXn.1
  set Ξ₀ : ℝ := rg * p.gauge Cg ^ 2 with hΞ₀
  set Θr : ℝ := L + K.P ^ 2 with hΘr
  have hΘ1 : 1 ≤ Θr := by rw [hΘr]; have := sq_nonneg K.P; linarith only [hL1, this]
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
  have hETB : ∀ n' ≤ n, ∀ k' ≤ m + 2 * Mβ + 3, ∀ t' ∈ Icc B.tIn B.τ,
      EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ c₁) (L + bbar * B.sigma κ) j n' k' t' := by
    intro n' hn' k' hk' t' ht'
    rw [hc₁]
    exact trow_G3_s_cyl_1_aux_etbMono p R _ C₀ _ j n' k' t' hlog1 hL'0 (henv0 t' ht') hν0
      (hE' j hj le_rfl n' hn' k' (by rw [hpM]; exact hk') t' ht')
  have hEnv := fun q' : Fin 2 ↦
      (hN5 p hpβ hpN5 R K Nprev hH hA (pieces Pr p R Nprev) (fun _ ↦ c₁) (L + bbar * B.sigma κ) j n
    (m + 2 * Mβ + 3) hj (fun _ ↦ hc₁0) hL'0 (hZsm) ρ' hρ' hsupp hETB l hl1 q').2
  have h4' := h4 hτ B.xc hwf.node_ok hwf.smoothxc R.X p.M p.gammaStar K.CX
      (p.gammaStar * p.ell) Ξ₀ K.P Θr K.P
    hP hPTR hP1 hxcr p.N hN1' l hl1 ((pieces Pr p R Nprev) j).om _ (p.N ^ (2 * p.β)) hEnv
      hKPlam hr0lam d q
  have hUeq : U = (vMpres g B.xc p.M R.X p.N ((pieces Pr p R Nprev) j).om d).g l q := rfl
  have hUs : Layer.EnvSmooth (Icc B.tIn B.τ) U := by rw [hUeq]; exact h4'.1
  refine ⟨hUs, fun t ht ↦ ?_⟩
  have hUz : ∀ s' ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) ρ', U s' x = 0 := by
    intro s' hs' x hx
    rw [hUeq]
    exact h4'.2.1 s' hs' x (fun h ↦ hx ((hsupp l 0 s' hs').2 h)) (fun h ↦
        hx ((hsupp l 1 s' hs').2 h))
  have hUsupp : ∀ a ≤ n, tsupport (fun x ↦
      iteratedDerivWithin a (fun s' ↦ U s' x) (Icc B.tIn B.τ) t) ⊆
      Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) := by
    intro a _
    refine (closure_minimal (t := Metric.closedBall (0 : R2) ρ') (fun x hx ↦ ?_)
      Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
    by_contra hx'
    refine hx ?_
    have heq : Set.EqOn (fun s' ↦ U s' x) (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) :=
      fun s' hs' ↦ hUz s' hs' x hx'
    change iteratedDerivWithin a (fun s' ↦ U s' x) (Icc B.tIn B.τ) t = 0
    rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const]; simp
  set ℓ₂ : ℝ := 2 * (p.gammaStar * p.ell) with hℓ₂
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  set Q : ℝ := p.gammaStar + K.CX + Ξ₀ + K.P with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set W : ℝ := 2 * p.gauge Cg with hW
  clear_value lam Lr Q W
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hYW : K.P * Θr ≤ W * Lr := by
    rw [hΘr, hW, hLr]
    have h1 : L + K.P ^ 2 ≤ 2 * (L + bbar * B.sigma κ) := by
      linarith only [hBT.planar.P2_le, mul_nonneg hbbar hσ]
    have h2 : K.P * (L + K.P ^ 2) ≤ p.gauge Cg * (2 * (L + bbar * B.sigma κ)) :=
      mul_le_mul hPg h1 (by positivity) hg0
    linarith only [h2]
  have hY0 : 0 ≤ K.P * Θr := by positivity
  set Gω : ℕ → ℝ → ℝ := fun n' t' ↦
      B.nu κ p.N * l * ((∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (n' + k')) *
    Real.log p.N ^ (∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (n' + k')) * Lr ^ n' *
    envScale p R j t' * Layer.lamPow p n') with hGω
  set Xg : ℝ :=
    B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R j t * Layer.lamPow p n) with hXg
  have hXg0 : 0 ≤ Xg := by
    rw [hXg]; have := henv0 t ht; have := Real.rpow_nonneg hlog0 Cf
    have : 0 ≤ Layer.lamPow p n := Real.rpow_nonneg hNpos.le _
    positivity
  have hG0 : ∀ b, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ Gω b t' := by
    intro b t' ht'
    rw [hGω]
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
    change B.nu κ p.N * l * ((∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k')) *
      Real.log p.N ^ (∑ k' ∈ Finset.range (m + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k')) * Lr ^ b *
      envScale p R j t * Layer.lamPow p b) ≤ Xg * Lr ^ b
    rw [hsum, hXg]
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
    have hW0 : 0 ≤ W := by linarith
    have hLa : 0 ≤ Lr ^ a := pow_nonneg hL'0 a
    have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right h1 hXg0) h2 (pow_nonneg hW0 a)
      (mul_nonneg hn1 hXg0)) hLa
  refine ⟨hUsupp, fun a ha i' hi' ↦ ?_⟩
  have hb := h4'.2.2 a ha t ht i' (by rw [hpM]; omega)
  rw [← hUeq] at hb
  have hpc0 : 0 ≤ Layer.phaseConv Gω (K.P * Θr) a t := by
    unfold Layer.phaseConv
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hG0 b t ht) (pow_nonneg hY0 _)
  have h1 : Analysis.cn i' (fun x ↦ iteratedDerivWithin a (fun s' ↦ U s' x) (Icc B.tIn B.τ) t) ≤
      C4 * Q ^ e4 * (Layer.phaseConv Gω (K.P * Θr) a t / (p.N * l) * lam ^ i') :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  refine h1.trans ?_
  have hNl : 0 < p.N * l := by positivity
  have h2 : Layer.phaseConv Gω (K.P * Θr) a t / (p.N * l) ≤
      ((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l) :=
    div_le_div_of_nonneg_right (hPC a ha) hNl.le
  have hlami : 0 ≤ lam ^ i' := by rw [hlam]; positivity
  have h3 : C4 * Q ^ e4 * (Layer.phaseConv Gω (K.P * Θr) a t / (p.N * l) * lam ^ i') ≤
      C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l) * lam ^ i') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hlami)
      (mul_nonneg hC4 (pow_nonneg hQ0 e4))
  refine h3.trans ?_
  have hXgN : ((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l) * lam ^ i' =
      (((n : ℝ) + 1) * Cf * W ^ n) * Real.log p.N ^ Cf *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t *
        Layer.lamPow p n * lam ^ i') := by
    rw [hXg, Real.rpow_neg_one]; field_simp
  rw [hXgN]
  have hQle : Q ≤ (3 + rg) * p.gauge Cg ^ 2 := by
    rw [hQ, hΞ₀]
    have hgg : p.gauge Cg ≤ p.gauge Cg ^ 2 := le_self_pow₀ hg1 (by norm_num)
    linarith [hγg, hCXg, hPg, hgg]
  have hQe : Q ^ e4 ≤ (3 + rg) ^ e4 * (p.gauge Cg ^ 2) ^ e4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hQ0 hQle _
  have hWn : W ^ n = 2 ^ n * p.gauge Cg ^ n := by rw [hW, mul_pow]
  have hgpow : p.gauge Cg ^ (2 * e4 + n) ≤ Real.log p.N ^ (|Cg| * ((2 * e4 + n : ℕ) : ℝ)) := by
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
        (mul_le_mul_of_nonneg_right (le_abs_self Cg) (Nat.cast_nonneg _))
  have hX0 : 0 ≤ (B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t *
      Layer.lamPow p n * lam ^ i' := by
    have := henv0 t ht; have : 0 ≤ Layer.lamPow p n := Real.rpow_nonneg hNpos.le _
    have : 0 ≤ p.N ^ (-1 : ℝ) := Real.rpow_nonneg hNpos.le _
    positivity
  have hlnCf : 0 ≤ Real.log p.N ^ Cf := Real.rpow_nonneg hlog0 _
  calc C4 * Q ^ e4 * ((((n : ℝ) + 1) * Cf * W ^ n) * Real.log p.N ^ Cf *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t * Layer.lamPow p n * lam ^ i'))
      ≤ C4 * ((3 + rg) ^ e4 * (p.gauge Cg ^ 2) ^ e4) *
        ((((n : ℝ) + 1) * Cf * W ^ n) * Real.log p.N ^ Cf *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t *
          Layer.lamPow p n * lam ^ i')) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQe hC4) ?_
        exact mul_nonneg (mul_nonneg (by positivity) hlnCf) hX0
    _ = A₁ * p.gauge Cg ^ (2 * e4 + n) * Real.log p.N ^ Cf *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t *
          Layer.lamPow p n * lam ^ i') := by
        cas
    _ ≤ A₁ * Real.log p.N ^ (|Cg| * ((2 * e4 + n : ℕ) : ℝ)) * Real.log p.N ^ Cf *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t * Layer.lamPow p n * lam ^ i') :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgpow hA₁0) hlnCf) hX0
    _ = A₁ * Real.log p.N ^ (|Cg| * ((2 * e4 + n : ℕ) : ℝ) + Cf) *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t *
          Layer.lamPow p n * lam ^ i') := by
        rw [Real.rpow_add (by linarith)]; ring
    _ ≤ (A₁ + |Cg| * ((2 * e4 + n : ℕ) : ℝ) + Cf) * Real.log p.N ^
        (A₁ + |Cg| * ((2 * e4 + n : ℕ) : ℝ) + Cf) *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ a * envScale p R j t *
          Layer.lamPow p n * lam ^ i') := by
        refine mul_le_mul_of_nonneg_right ?_ hX0
        refine mul_le_mul
            (by linarith [abs_nonneg Cg,
                 mul_nonneg (abs_nonneg Cg) (Nat.cast_nonneg (2 * e4 + n))]) ?_
          (Real.rpow_nonneg hlog0 _) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    _ = _ := by rw [hlam]; ring

/-- Absorbing `lnN ^ Cc lnN ^ C'` into a power times `σ`, using `σ lnN ^ (Cg / 2) ≥ 1`. -/
private theorem trow_O4_s_pot_6_aux_foldB (A Cc C' Cg lnN σ X : ℝ) (hA : 0 ≤ A) (hCc : 0 ≤ Cc)
    (hC' : 0 ≤ C') (hln : 1 ≤ lnN)
    (hσ0 : 0 ≤ σ) (hσ1 : 1 ≤ σ * lnN ^ (Cg / 2)) (hX : 0 ≤ X) :
    A * lnN ^ Cc * lnN ^ C' * X ≤ (A + Cc + C' + |Cg|) * lnN ^ (A + Cc + C' + |Cg|) * σ * X := by
  have hln0 : 0 < lnN := by linarith
  have h1 : lnN ^ Cc * lnN ^ C' * lnN ^ (Cg / 2) ≤ lnN ^ (A + Cc + C' + |Cg|) := by
    rw [← Real.rpow_add hln0, ← Real.rpow_add hln0]
    exact Real.rpow_le_rpow_of_exponent_le hln (by linarith [le_abs_self Cg, abs_nonneg Cg])
  have h2 : A ≤ A + Cc + C' + |Cg| := by linarith [abs_nonneg Cg]
  have hpos : 0 ≤ A * lnN ^ Cc * lnN ^ C' := by positivity
  calc A * lnN ^ Cc * lnN ^ C' * X = A * lnN ^ Cc * lnN ^ C' * 1 * X := by ring
    _ ≤ A * lnN ^ Cc * lnN ^ C' * (σ * lnN ^ (Cg / 2)) * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ1 hpos) hX
    _ = A * (lnN ^ Cc * lnN ^ C' * lnN ^ (Cg / 2)) * σ * X := by ring
    _ ≤ (A + Cc + C' + |Cg|) * lnN ^ (A + Cc + C' + |Cg|) * σ * X := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hσ0) hX
        exact mul_le_mul h2 h1 (by positivity) (by linarith [abs_nonneg Cg])

/-- Core of row O4: a background coefficient times the model velocity presentation of piece `j`
satisfies the vorticity time row with exponent `-1`. -/
private theorem trow_O4_s_pot_6_aux_core (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ Cc : ℝ, 0 ≤ Cc → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → n ≤ jt → ∀ (bbar : ℝ), 0 ≤ bbar →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      ∀ (c : ℝ → R2 → ℝ) (d : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) c →
      (∀ a ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ m →
        ∀ x ∈ Metric.ball (0 : R2) 1,
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin a (fun s ↦ c s x) (Icc B.tIn B.τ) t) x| ≤
          Cc * Real.log p.N ^ Cc * (L + bbar * B.sigma κ) ^ a) →
      ∀ (l : ℕ) (q : Fin 2),
        Layer.EnvSmooth (Icc B.tIn B.τ)
          (fun s x ↦
            c s x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l q s x) ∧
        ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
            (fun s ↦ c s x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l q s x)
              (Icc B.tIn B.τ) t) ≤
          trowRhsOm p κ B R C (L + bbar * B.sigma κ) j n m t l (-1) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m n j _ C₀ Cc _ ↦ ⟨0, le_rfl, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  obtain ⟨NA, hNA⟩ := trow_O4_s_pot_6_aux_vMrows g Pr β Cg
  obtain ⟨N8, hN8⟩ := Layer.polylog_absorb 4 Cg (2 * β) (by positivity)
  refine ⟨max NA N8, fun m n j hj C₀ Cc hCc0 ↦ ?_⟩
  obtain ⟨C', hC'0, hA'⟩ := hNA m n j hj C₀
  set A : ℝ := 2 ^ n * 2 ^ m * ((m : ℝ) + 1) * Cc * C' with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  refine ⟨A + Cc + C' + |Cg|, by positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hnj bbar hbbar hE' c d hcs hcb l q
  have hpNA : NA ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN8 : N8 ≤ p.N := le_trans (le_max_right _ _) hpN
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hH.gauge
  have hwf := hH.wf
  have hτ := hwf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  obtain ⟨hσ, hσ1⟩ := row_G1_aux_sigma p hG hlog1
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ; linarith
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hγ1 : 1 ≤ p.gammaStar := (hH.phase B.tIn htIn).one_le_γ
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hell0 : 0 < p.ell := p.ell_pos
  have hℓinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold Layer.LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hℓ4le : 4 * (p.gammaStar * p.ell) ≤ 1 := by
    have h := hN8 p.N hpN8
    rw [← hpβ] at h
    have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hγg
    have h2 : 4 * p.gammaStar ≤ p.N ^ (2 * p.β) := le_trans (by linarith) h
    calc 4 * (p.gammaStar * p.ell) = (4 * p.gammaStar) * p.ell := by ring
      _ ≤ p.N ^ (2 * p.β) * p.ell := mul_le_mul_of_nonneg_right h2 hell0.le
      _ = 1 := by rw [← hℓinv, inv_mul_cancel₀ hell0.ne']
  have hℓ2pos : 0 < 2 * (p.gammaStar * p.ell) := by positivity
  have hℓ2le : 2 * (p.gammaStar * p.ell) ≤ 1 := by linarith
  have hΛ1 : 1 ≤ (2 * (p.gammaStar * p.ell))⁻¹ := (one_le_inv₀ hℓ2pos).mpr hℓ2le
  have hΛlam : (2 * (p.gammaStar * p.ell))⁻¹ ≤ p.N ^ (2 * p.β) := by
    rw [← hℓinv]
    refine inv_anti₀ hell0 ?_
    have : p.ell * 1 ≤ p.ell * (2 * p.gammaStar) := mul_le_mul_of_nonneg_left (by linarith) hell0.le
    linarith
  have henv0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R j t' := fun t' ht' ↦ by
    unfold envScale
    have := (hA t' ht').1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  set CC : ℝ := A + Cc + C' + |Cg| with hCC
  have hCC0 : 0 ≤ CC := by rw [hCC]; positivity
  have hrhs0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ B.nu κ p.N * l * (CC * Real.log p.N ^ CC * B.sigma κ *
      (L + bbar * B.sigma κ) ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ)) := by
    intro t ht
    have h1 := henv0 t ht
    have h2 : 0 ≤ Layer.lamPow p (m + n) := (Layer.lamPow_pos p (m + n)).le
    have h3 : 0 ≤ Real.log p.N ^ CC := Real.rpow_nonneg hlog0 _
    have h4 : 0 ≤ p.N ^ (-1 : ℝ) := Real.rpow_nonneg hNpos.le _
    have h5 : 0 ≤ (L + bbar * B.sigma κ) ^ n := pow_nonneg hL'0 n
    exact mul_nonneg (mul_nonneg hν0 (Nat.cast_nonneg l))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hCC0 h3) hσ) h5) h1) h2) h4)
  set U : ℝ → R2 → ℝ := (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om d).g l q with hU
  change Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ c s x * U s x) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ c s x * U s x) (Icc B.tIn B.τ) t) ≤
      trowRhsOm p κ B R CC (L + bbar * B.sigma κ) j n m t l (-1)
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hU0 : ∀ s', U s' = fun _ ↦ 0 :=
      fun s' ↦ piece_bands_ring_s_cyl_8_aux_vM0 g B.xc p.M R.X p.N _ d q s'
    have hz : (fun s x ↦ c s x * U s x) = fun _ _ ↦ (0 : ℝ) := by
      funext s x; rw [hU0 s]; simp
    refine ⟨by
        rw [show (fun s x ↦ c s x * U s x) = fun _ _ ↦ (0 : ℝ) from hz]; exact contDiffOn_const,
      fun t ht ↦ ?_⟩
    have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ c s x * U s x) (Icc B.tIn B.τ) t) =
        fun _ ↦ (0 : ℝ) := by
      funext x
      have : (fun s ↦ c s x * U s x) = fun _ ↦ (0 : ℝ) := by funext s'; rw [hU0 s']; simp
      rw [this]; simp
    rw [hfun]
    unfold trowRhsOm
    exact Analysis.cnorm_zero_le m _ (hrhs0 t ht)
  obtain ⟨hUs, hrest⟩ := hA' p hpβ hpNA R K Nprev hH hA jt L hBT hnj bbar hbbar hE' d l hl1 q
  have hUT : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ c s x * U s x) := hcs.mul hUs
  refine ⟨hUT, fun t ht ↦ ?_⟩
  obtain ⟨hUsupp, hcnU⟩ := hrest t ht
  change Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ c s x * U s x) (Icc B.tIn B.τ) t) ≤
    ENNReal.ofReal (B.nu κ p.N * l * (CC * Real.log p.N ^ CC * B.sigma κ *
      (L + bbar * B.sigma κ) ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ)))
  have ecomm : (fun x ↦ iteratedDerivWithin n (fun s ↦ c s x * U s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ U s x * c s x) (Icc B.tIn B.τ) t := by cas
  rw [ecomm]
  set ℓ₂ : ℝ := 2 * (p.gammaStar * p.ell) with hℓ₂
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  have hball1 : Metric.ball (0 : R2) (2 * ℓ₂) ⊆ Metric.ball (0 : R2) 1 :=
    Metric.ball_subset_ball (by rw [hℓ₂]; linarith)
  have hKc0 : 0 ≤ Cc * Real.log p.N ^ Cc := mul_nonneg hCc0 (Real.rpow_nonneg hlog0 Cc)
  have hTb : ∀ b ≤ n, ∀ (v : List (Fin 2)), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ₂),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin b (fun s ↦ c s x) (Icc B.tIn B.τ) t) y| ≤
        (Cc * Real.log p.N ^ Cc * Lr ^ b) * ℓ₂⁻¹ ^ v.length := by
    intro b hb v hv y hy
    refine (hcb b hb t ht v hv y (hball1 hy)).trans ?_
    exact le_mul_of_one_le_right (mul_nonneg hKc0 (pow_nonneg hL'0 b)) (one_le_pow₀ hΛ1)
  have hp := Layer.timeRows_rowTh_taylor_aux_prodT hτ U c hUs hcs ℓ₂ ℓ₂⁻¹ hΛ1
    (fun b ↦ Cc * Real.log p.N ^ Cc * Lr ^ b) (fun b ↦ mul_nonneg hKc0 (pow_nonneg hL'0 b)) n m
      t ht hUsupp hTb
  refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
  set Z : ℝ := C' * Real.log p.N ^ C' * (B.nu κ p.N * p.N ^ (-1 : ℝ)) * envScale p R j t *
      Layer.lamPow p n with hZ
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    have := henv0 t ht; have : 0 ≤ Layer.lamPow p n := Real.rpow_nonneg hNpos.le _
    have : 0 ≤ p.N ^ (-1 : ℝ) := Real.rpow_nonneg hNpos.le _
    have : 0 ≤ Real.log p.N ^ C' := Real.rpow_nonneg hlog0 _
    positivity
  set uu : ℕ → ℕ → ℝ := fun a i' ↦
      Analysis.cn i' (fun x ↦ iteratedDerivWithin a (fun s' ↦ U s' x) (Icc B.tIn B.τ) t)
  have hcn' : ∀ a ≤ n, ∀ i' ≤ m, uu a i' ≤ Z * (Lr ^ a / 1 * lam ^ i') := by
    intro a ha i' hi'
    refine (hcnU a ha i' hi').trans (le_of_eq ?_)
    rw [hZ, hlam, hLr]; ring
  have hPC' : ∀ a ≤ n, (fun a : ℕ ↦ Lr ^ a) a ≤ 1 * Lr ^ a := fun a _ ↦ by simp
  have hΛ0 : 0 ≤ ℓ₂⁻¹ := le_trans zero_le_one hΛ1
  have hsum := trow_O4_s_pot_6_aux_coreTail n m uu (fun a ↦ Lr ^ a) (Cc * Real.log p.N ^ Cc) Z 1
    Lr lam ℓ₂⁻¹ 1 hKc0 hZ0 zero_le_one hL'0 hΛ0 hΛlam one_pos hcn' hPC'
  refine hsum.trans ?_
  have hlamkn : lam ^ m * Layer.lamPow p n = Layer.lamPow p (m + n) := by
    rw [hlam, Layer.lamPow, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  have hX0 : 0 ≤ (B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ n * envScale p R j t *
      Layer.lamPow p (m + n) := by
    have := henv0 t ht; have : 0 ≤ Layer.lamPow p (m + n) := Real.rpow_nonneg hNpos.le _
    have : 0 ≤ p.N ^ (-1 : ℝ) := Real.rpow_nonneg hNpos.le _
    positivity
  have hid :
      2 ^ n * (2 ^ m * (Cc * Real.log p.N ^ Cc) * (((m : ℝ) + 1) * (Z * (1 / 1)) * lam ^ m)) *
      Lr ^ n =
      A * Real.log p.N ^ Cc * Real.log p.N ^ C' *
        ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ n * envScale p R j t * Layer.lamPow p (m + n)) := by
    rw [hZ, hAdef, ← hlamkn]; ring
  rw [hid]
  have hfold := trow_O4_s_pot_6_aux_foldB A Cc C' Cg (Real.log p.N) (B.sigma κ) _ hA0 hCc0 hC'0
      hlog1 hσ hσ1 hX0
  refine hfold.trans ?_
  rw [← hCC]
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hfin : 0 ≤ CC * Real.log p.N ^ CC * B.sigma κ * Lr ^ n * envScale p R j t *
      Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ) := by
    have := henv0 t ht; have : 0 ≤ Layer.lamPow p (m + n) := Real.rpow_nonneg hNpos.le _
    have := Real.rpow_nonneg hlog0 CC; have : 0 ≤ p.N ^ (-1 : ℝ) := Real.rpow_nonneg hNpos.le _
    positivity
  calc CC * Real.log p.N ^ CC * B.sigma κ * ((B.nu κ p.N * p.N ^ (-1 : ℝ)) * Lr ^ n *
      envScale p R j t * Layer.lamPow p (m + n))
      = B.nu κ p.N * 1 * (CC * Real.log p.N ^ CC * B.sigma κ * Lr ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ)) := by
        linarith
    _ ≤ B.nu κ p.N * l * (CC * Real.log p.N ^ CC * B.sigma κ * Lr ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1' hν0) hfin

/-- Negating a presentation keeps it jointly smooth with the same time-row norms. -/
private theorem trow_O4_s_unq_1_aux_negT {a b : ℝ} (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (hP : Layer.EnvSmooth (Icc a b) (P.g l s)) :
    Layer.EnvSmooth (Icc a b) ((Analysis.Pres.neg P).g l s) ∧ ∀ (n k : ℕ) (t : ℝ),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦
        (Analysis.Pres.neg P).g l s s' x) (Icc a b) t) =
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ P.g l s s' x) (Icc a b) t) := by
  have hfun : (Analysis.Pres.neg P).g l s = fun t x ↦ -P.g l s t x := rfl
  rw [hfun]
  refine ⟨hP.neg, fun n k t ↦ ?_⟩
  have : (fun x ↦ iteratedDerivWithin n (fun s' ↦ -P.g l s s' x) (Icc a b) t) =
      fun x ↦ -iteratedDerivWithin n (fun s' ↦ P.g l s s' x) (Icc a b) t := by
    funext x; exact iteratedDerivWithin_fun_neg (𝕜 := ℝ) (f := fun s' ↦ P.g l s s' x)
  rw [this, Evolution.reg_neg_size_aux]

/-- The vorticity time row right side is at most an explicit real bound. -/
private theorem trow_O4_s_unq_1_aux_up (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    (B : NodeBackground g)
    (R : NodeRecipeKin κ p.M B) (C Cm Ltot : ℝ) (j n m : ℕ) (t : ℝ) (l : ℕ) (a : ℝ)
    (hC : C ≤ Cm) (hCm : 1 ≤ Cm) (hlog : 1 ≤ Real.log p.N)
    (hν : 0 ≤ B.nu κ p.N) (hσ : 0 ≤ B.sigma κ) (hL : 0 ≤ Ltot) (henv : 0 ≤ envScale p R j t) :
    trowRhsOm p κ B R C Ltot j n m t l a ≤
      ENNReal.ofReal (B.nu κ p.N * l * (Cm * Real.log p.N ^ Cm * (B.sigma κ * Ltot ^ n *
        envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a))) := by
  unfold trowRhsOm
  have hlam : 0 ≤ Layer.lamPow p (m + n) := by unfold Layer.lamPow; positivity
  have hG : 0 ≤ B.sigma κ * Ltot ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a := by
    positivity
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hνl)
  have hCC : C * Real.log p.N ^ C ≤ Cm * Real.log p.N ^ Cm := by
    rcases le_or_gt C 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hlog hC)
          (Real.rpow_nonneg hlog0 _) (by linarith)
  calc C * Real.log p.N ^ C * B.sigma κ * Ltot ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ a
      = (C * Real.log p.N ^ C) *
        (B.sigma κ * Ltot ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a) := by ring
    _ ≤ (Cm * Real.log p.N ^ Cm) *
        (B.sigma κ * Ltot ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a) :=
        mul_le_mul_of_nonneg_right hCC hG
    _ = _ := by ring

/-- Summing four vorticity time row bounds. -/
private theorem trow_O4_s_unq_1_aux_four (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    (B : NodeBackground g)
    (R : NodeRecipeKin κ p.M B) (Cm Ltot : ℝ) (j n m : ℕ) (t : ℝ) (l : ℕ) (a : ℝ)
    (hCm : 1 ≤ Cm) (hlog : 1 ≤ Real.log p.N)
    (hν : 0 ≤ B.nu κ p.N) (hσ : 0 ≤ B.sigma κ) (hL : 0 ≤ Ltot) (henv : 0 ≤ envScale p R j t) :
    let Y := ENNReal.ofReal (B.nu κ p.N * l * (Cm * Real.log p.N ^ Cm * (B.sigma κ * Ltot ^ n *
        envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a)))
    Y + Y + Y + Y ≤ trowRhsOm p κ B R (4 * Cm + 4) Ltot j n m t l a := by
  intro Y
  unfold trowRhsOm
  have hlam : 0 ≤ Layer.lamPow p (m + n) := by unfold Layer.lamPow; positivity
  have hG : 0 ≤ B.sigma κ * Ltot ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a := by
    positivity
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hX0 : 0 ≤ B.nu κ p.N * l * (Cm * Real.log p.N ^ Cm * (B.sigma κ * Ltot ^ n *
      envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a)) := by positivity
  have h4 : Y + Y + Y + Y =
      ENNReal.ofReal (4 * (B.nu κ p.N * l * (Cm * Real.log p.N ^ Cm * (B.sigma κ * Ltot ^ n *
      envScale p R j t * Layer.lamPow p (m + n) * p.N ^ a)))) := by
    change ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ = _
    rw [← ENNReal.ofReal_add hX0 hX0, ← ENNReal.ofReal_add (by positivity) hX0,
        ← ENNReal.ofReal_add (by positivity) hX0]
    congr 1; ring
  rw [h4]
  refine ENNReal.ofReal_le_ofReal ?_
  have hCC : 4 * (Cm * Real.log p.N ^ Cm) ≤ (4 * Cm + 4) * Real.log p.N ^ (4 * Cm + 4) := by
    have h1 : Real.log p.N ^ Cm ≤ Real.log p.N ^ (4 * Cm + 4) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
    have h2 : 0 ≤ Real.log p.N ^ Cm := Real.rpow_nonneg hlog0 _
    nlinarith
  calc 4 * (B.nu κ p.N * l * (Cm * Real.log p.N ^ Cm * (B.sigma κ * Ltot ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ a)))
      = B.nu κ p.N * l * ((4 * (Cm * Real.log p.N ^ Cm)) *
        (B.sigma κ * Ltot ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ a)) := by ring
    _ ≤ B.nu κ p.N * l * (((4 * Cm + 4) * Real.log p.N ^ (4 * Cm + 4)) *
        (B.sigma κ * Ltot ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ a)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hCC hG) hνl
    _ = _ := by ring

/-- Time row O4: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the advection Taylor source of piece `j` satisfies the
vorticity time row with exponent `-1`. -/
theorem trow_O4 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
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
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O4 (-1) := by
  obtain ⟨Nc, hcore⟩ := trow_O4_s_pot_6_aux_core g Pr β Cg
  obtain ⟨N3, h3⟩ := trow_O3 g Pr β Cg hCg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨max Nc N3, fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨CJ1, hCJ1, hJ1⟩ := trow_O4_s_pot_6_aux_gradOmT (g := g) M₀ m
  obtain ⟨CJ2, hCJ2, hJ2⟩ := trow_O4_s_pot_6_aux_PMOmOverRT g M₀ m n
  obtain ⟨Cc1, hCc1⟩ : ∃ c : ℝ, c = CJ1 + |Cg| * ((M₀ : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨Cc3, hCc3⟩ : ∃ c : ℝ, c = CJ2 * 3 ^ (2 * M₀) + |Cg| * ((n : ℝ) + 1 + 2 * M₀) := ⟨_, rfl⟩
  have hCc10 : 0 ≤ Cc1 := by rw [hCc1]; positivity
  have hCc30 : 0 ≤ Cc3 := by rw [hCc3]; positivity
  obtain ⟨Ca, _, hCoreA⟩ := hcore m n j hj C₀ Cc1 hCc10
  obtain ⟨Cb, _, hCoreB⟩ := hcore m n j hj C₀ Cc3 hCc30
  obtain ⟨C3, hC3⟩ := h3 m n j hj C₀
  obtain ⟨Cm, hCmdef⟩ : ∃ c : ℝ, c = max (max Ca Cb) (max |C3| 1) := ⟨_, rfl⟩
  have hCm1 : 1 ≤ Cm := by rw [hCmdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hCaCm : Ca ≤ Cm := by rw [hCmdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hCbCm : Cb ≤ Cm := by rw [hCmdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3Cm : C3 ≤ Cm := by
    rw [hCmdef]; exact le_trans ((le_abs_self _).trans (le_max_left _ _)) (le_max_right _ _)
  refine ⟨4 * Cm + 4, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL hnjt bbar hbbar0 hbrows hjM hUp l q
  have hNc : Nc ≤ p.N := (le_max_left _ _).trans hpN
  have hN3 : N3 ≤ p.N := (le_max_right _ _).trans hpN
  have hGg := hH.gauge
  have hτ := hH.wf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hGg.N_ge
  have hN0 : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hLog1 : 1 ≤ Real.log p.N := hGg.one_le_log_N
  have hLog0 : 0 ≤ Real.log p.N := zero_le_one.trans hLog1
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hPG : K.P ≤ p.gauge Cg := hGg.P
  have hG1 : 1 ≤ p.gauge Cg := hP1.trans hPG
  have hGpow : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hr0G : g.r₀⁻¹ ≤ p.gauge Cg := hH.r0_gauge.2
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := by
    show 0 ≤ Layer.Background.sigma B.toBackground κ
    unfold Layer.Background.sigma
    exact Real.sqrt_nonneg _
  have hν0 : 0 ≤ B.nu κ p.N := by
    show 0 ≤ Layer.Background.nu B.toBackground κ p.N
    unfold Layer.Background.nu
    exact mul_nonneg hN0.le (Real.sqrt_nonneg _)
  have hLLtot : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar0 hσ0; linarith
  have hLtot0 : 0 ≤ L + bbar * B.sigma κ := hL0.trans hLLtot
  have hMp : M₀ = p.M := by rw [hM₀]; change _ = Nat.ceil (1 / p.β ^ 2); rw [hpβ]
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnjt
  have hGk : ∀ k : ℕ, p.gauge Cg ^ k = Real.log p.N ^ (Cg * k) := by
    intro k; rw [hGpow, ← Real.rpow_natCast, ← Real.rpow_mul hLog0]
  have hGkle : ∀ (k : ℕ) (e : ℝ), Cg * k ≤ e → p.gauge Cg ^ k ≤ Real.log p.N ^ e := by
    intro k e he; rw [hGk]; exact Real.rpow_le_rpow_of_exponent_le hLog1 he
  obtain ⟨hc0s, hc0b⟩ := hJ1 p B K n L hH.wf hBTn hMp 0
  obtain ⟨hc1s, hc1b⟩ := hJ1 p B K n L hH.wf hBTn hMp 1
  obtain ⟨hcRs, hcRb⟩ := hJ2 p B K L hH.wf hBTn hMp
  have hPow1 : CJ1 * K.P ^ (M₀ + 1) ≤ Cc1 * Real.log p.N ^ Cc1 := by
    have h1 : K.P ^ (M₀ + 1) ≤ p.gauge Cg ^ (M₀ + 1) := pow_le_pow_left₀ hP0 hPG _
    have h2 : p.gauge Cg ^ (M₀ + 1) ≤ Real.log p.N ^ Cc1 := by
      refine hGkle _ _ ?_
      rw [hCc1]; push_cast; nlinarith [le_abs_self Cg, abs_nonneg Cg, hCJ1]
    have h3 : CJ1 ≤ Cc1 := by
      rw [hCc1]; linarith [show (0 : ℝ) ≤ |Cg| * ((M₀ : ℝ) + 1) from by positivity]
    exact mul_le_mul h3 (h1.trans h2) (pow_nonneg hP0 _) hCc10
  have hPow3 : ∀ a ≤ n, CJ2 * K.P ^ (a + 1) * (K.P + 1 + g.r₀⁻¹) ^ (2 * M₀) ≤
      Cc3 * Real.log p.N ^ Cc3 := by
    intro a ha
    have h1 : K.P ^ (a + 1) ≤ p.gauge Cg ^ (n + 1) :=
      (pow_le_pow_left₀ hP0 hPG _).trans (pow_le_pow_right₀ hG1 (by omega))
    have h2 : (K.P + 1 + g.r₀⁻¹) ^ (2 * M₀) ≤ (3 * p.gauge Cg) ^ (2 * M₀) :=
      pow_le_pow_left₀ (by have := g.r₀_pos; positivity) (by linarith) _
    have h3 : p.gauge Cg ^ (n + 1) * (3 * p.gauge Cg) ^ (2 * M₀) =
        3 ^ (2 * M₀) * p.gauge Cg ^ (n + 1 + 2 * M₀) := by
      ring
    have h4 : p.gauge Cg ^ (n + 1 + 2 * M₀) ≤ Real.log p.N ^ Cc3 := by
      refine hGkle _ _ ?_
      rw [hCc3]
      push_cast
      nlinarith [le_abs_self Cg, abs_nonneg Cg, hCJ2,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (2 * M₀)]
    have h5 : CJ2 * 3 ^ (2 * M₀) ≤ Cc3 := by
      rw [hCc3]; linarith [show (0 : ℝ) ≤ |Cg| * ((n : ℝ) + 1 + 2 * M₀) from by positivity]
    calc CJ2 * K.P ^ (a + 1) * (K.P + 1 + g.r₀⁻¹) ^ (2 * M₀)
        ≤ CJ2 * (p.gauge Cg ^ (n + 1) * (3 * p.gauge Cg) ^ (2 * M₀)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (pow_nonneg (by have := g.r₀_pos; positivity) _) (by positivity)) hCJ2
      _ = (CJ2 * 3 ^ (2 * M₀)) * p.gauge Cg ^ (n + 1 + 2 * M₀) := by rw [h3]; ring
      _ ≤ Cc3 * Real.log p.N ^ Cc3 := mul_le_mul h5 h4 (by positivity) hCc30
  have hcc0 : ∀ a ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ m →
      ∀ x ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin a (fun s ↦ pd 0 (B.PMOm p.M s) x) (Icc B.tIn B.τ) t) x| ≤
        Cc1 * Real.log p.N ^ Cc1 * (L + bbar * B.sigma κ) ^ a := by
    intro a ha t ht v hv x hx
    rw [← hMp]
    refine (hc0b a ha t ht v hv x hx).trans ?_
    exact mul_le_mul hPow1 (pow_le_pow_left₀ hL0 hLLtot a) (pow_nonneg hL0 _) (by positivity)
  have hcc1 : ∀ a ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ m →
      ∀ x ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin a (fun s ↦ pd 1 (B.PMOm p.M s) x) (Icc B.tIn B.τ) t) x| ≤
        Cc1 * Real.log p.N ^ Cc1 * (L + bbar * B.sigma κ) ^ a := by
    intro a ha t ht v hv x hx
    rw [← hMp]
    refine (hc1b a ha t ht v hv x hx).trans ?_
    exact mul_le_mul hPow1 (pow_le_pow_left₀ hL0 hLLtot a) (pow_nonneg hL0 _) (by positivity)
  have hccR : ∀ a ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ m →
      ∀ x ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin a (fun s ↦ -B.PMOmOverR p.M s x) (Icc B.tIn B.τ) t) x| ≤
        Cc3 * Real.log p.N ^ Cc3 * (L + bbar * B.sigma κ) ^ a := by
    intro a ha t ht v hv x hx
    have hfun : (fun x ↦ iteratedDerivWithin a (fun s ↦ -B.PMOmOverR p.M s x) (Icc B.tIn B.τ) t) =
        fun x ↦ -iteratedDerivWithin a (fun s ↦ B.PMOmOverR p.M s x) (Icc B.tIn B.τ) t := by
      funext y; exact iteratedDerivWithin_fun_neg (𝕜 := ℝ) (f := fun s ↦ B.PMOmOverR p.M s y)
    rw [hfun, Analysis.iteratedPartialDeriv_neg, abs_neg, ← hMp]
    refine (hcRb a ha t ht v hv x hx).trans ?_
    exact mul_le_mul (hPow3 a ha) (pow_le_pow_left₀ hL0 hLLtot a) (pow_nonneg hL0 _) (by positivity)
  have hcRs' : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ -B.PMOmOverR p.M s x) := by
    rw [← hMp]; exact hcRs.neg
  have hc0s' : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd 0 (B.PMOm p.M s) x) := by
    rw [← hMp]; exact hc0s
  have hc1s' : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd 1 (B.PMOm p.M s) x) := by
    rw [← hMp]; exact hc1s
  obtain ⟨hs0, hb0⟩ := hCoreA p hpβ hNc R K Nprev hH hA jt L hBT hnjt bbar hbbar0 hUp _
      0 hc0s' hcc0 l q
  obtain ⟨hs1, hb1⟩ := hCoreA p hpβ hNc R K Nprev hH hA jt L hBT hnjt bbar hbbar0 hUp _
      1 hc1s' hcc1 l q
  obtain ⟨hs2, hb2⟩ := hCoreB p hpβ hNc R K Nprev hH hA jt L hBT hnjt bbar hbbar0 hUp _
      1 hcRs' hccR l q
  have hO3 := hC3 p hpβ hN3 R K Nprev hH hA jt L hBT hNL hnjt bbar hbbar0 hbrows hjM hUp l q
  have hO3s : Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q) := hO3.1
  obtain ⟨hnegs, hnegb⟩ := trow_O4_s_unq_1_aux_negT (a := B.tIn) (b := B.τ)
    (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j) l q hO3s
  have h4 := Layer.timeRows_pieces_src_auxAdd4T hτ
    (Analysis.Pres.smulFun (fun t x ↦ pd 0 (B.PMOm p.M t) x)
      (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0))
    (Analysis.Pres.smulFun (fun t x ↦ pd 1 (B.PMOm p.M t) x)
      (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1))
    (Analysis.Pres.smulFun (fun t x ↦ -B.PMOmOverR p.M t x)
      (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1))
    (Analysis.Pres.neg (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j)) l q hs0 hs1 hs2 hnegs
  constructor
  · exact h4.1
  intro t ht
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 (by positivity))
        (Real.rpow_nonneg hN0.le _)
  refine (h4.2 n m t ht).trans ?_
  have hbH : Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦
        (Analysis.Pres.neg (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j)).g l q s' x)
        (Icc B.tIn B.τ) t) ≤
      trowRhsOm p κ B R C3 (L + bbar * B.sigma κ) j n m t l (-1) := by
    rw [hnegb n m t]; exact hO3.2 t ht
  have up := fun (C : ℝ) (hC : C ≤ Cm) ↦
      trow_O4_s_unq_1_aux_up p B R C Cm (L + bbar * B.sigma κ) j n m t l (-1)
    hC hCm1 hLog1 hν0 hσ0 hLtot0 henv
  refine (add_le_add (add_le_add
      (add_le_add ((hb0 t ht).trans (up Ca hCaCm)) ((hb1 t ht).trans (up Ca hCaCm)))
    ((hb2 t ht).trans (up Cb hCbCm))) (hbH.trans (up C3 hC3Cm))).trans ?_
  exact trow_O4_s_unq_1_aux_four p B R Cm (L + bbar * B.sigma κ) j n m t l (-1) hCm1 hLog1 hν0 hσ0
      hLtot0 henv

end Layer
end Ring
end EulerBlowup
