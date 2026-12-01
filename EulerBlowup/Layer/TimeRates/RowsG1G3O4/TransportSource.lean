/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus
import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Layer.TimeRates.Kinematics
public import EulerBlowup.Layer.TimeRates.ModelVelocity
import CAS.CEGA

/-!
# Time row G1

The time version of row G1 of the source table (`trow_G1`): given time-dependent envelope bounds on
the pieces, the time derivatives of the transport source of a piece satisfy the swirl time row with
exponent `-2β`. The proof bounds the time rows of the velocity Taylor part between degrees 1 and
`M` on the ball (`trow_G1_s_cyl_1_aux_taylorU`). We also prove the time rows of the gradient of the
swirl Taylor part (`trow_G3_s_cyl_1_aux_gradThT`) used by row G3.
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

/-- The half-plane `x 1 > -3 r₀ / 4` is open, contains the node offset 0 and the closed disc of
radius `r₀ / 2`, and lies in the half-plane `r > 0` of offsets from any admissible node. -/
private theorem trow_G1_s_cyl_1_aux_hp (g : RingGeom) :
    IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) ∧ (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) ∧
    Metric.closedBall (0 : R2) (g.r₀ / 2) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) ∧
    ∀ xc : R2, g.NodeOK xc → Ring3D.halfPlane (3 * g.r₀ / 4) ⊆ halfPlaneN g xc := by
  have hc : Continuous fun x : R2 ↦ x 1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hr := g.r₀_pos
  refine ⟨isOpen_lt continuous_const hc, ?_, ?_, ?_⟩
  · change -(3 * g.r₀ / 4) < (0 : R2) 1
    simp only [PiLp.zero_apply]; linarith
  · intro x hx
    change -(3 * g.r₀ / 4) < x 1
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖x‖ ≤ g.r₀ / 2 := mem_closedBall_zero_iff.mp hx
    linarith [(abs_le.mp (h1.trans h2)).1]
  · intro xc hxc x hx
    change 0 < g.radN xc x
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    have h1 : |xc 1| ≤ ‖xc‖ := by have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h3 := g.R₀_le
    have h4 := (abs_le.mp (h1.trans h2)).1
    change 0 < g.r₀ + (xc + x) 1
    rw [PiLp.add_apply]
    linarith

/-- A field jointly smooth on the window times that half-plane agrees on the ball of radius
`min 1 (r₀ / 4)` with a field jointly smooth on the plane. -/
private theorem trow_G1_s_cyl_1_aux_cut (g : RingGeom) {a b : ℝ} (U : ℝ → R2 → ℝ)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ U z.1 z.2)
      (Icc a b ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) :
    ∃ V : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) V ∧
    ∀ s, ∀ y ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 4)),
      V s y = U s y := by
  obtain ⟨hS, -, hball, -⟩ := trow_G1_s_cyl_1_aux_hp g
  have hr := g.r₀_pos
  have hio : min 1 (g.r₀ / 4) < min 2 (g.r₀ / 2) := min_lt_min (by norm_num) (by linarith)
  set φ : ContDiffBump (0 : R2) :=
    ⟨min 1 (g.r₀ / 4), min 2 (g.r₀ / 2), lt_min one_pos (by linarith), hio⟩
  set ψ : R2 → ℝ := fun y ↦ φ y with hψ
  have hψs : ContDiff ℝ ∞ ψ := φ.contDiff
  have hψ1 : ∀ y ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 4)), ψ y = 1 := fun y hy ↦
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hψS : tsupport ψ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    rw [hψ, show (fun y ↦ φ y) = (φ : R2 → ℝ) from rfl, φ.tsupport_eq]
    exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hball
  refine ⟨fun s y ↦ ψ y * U s y, ?_, fun s y hy ↦ by
    change ψ y * U s y = U s y; rw [hψ1 y hy, one_mul]⟩
  intro z hz
  obtain ⟨hz1, -⟩ := mem_prod.mp hz
  by_cases hx : z.2 ∈ Ring3D.halfPlane (3 * g.r₀ / 4)
  · have hn : Icc a b ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ∈ 𝓝[Icc a b ×ˢ univ] z := by
      have h1 : Icc a b ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) = (Icc a b ×ˢ univ) ∩
          (univ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
        grind
      rw [h1]
      exact inter_mem_nhdsWithin _ ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hx⟩)
    have h2 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.2 * U z.1 z.2)
        (Icc a b ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) z :=
      ((hψs.comp contDiff_snd).contDiffWithinAt).mul (hU z ⟨hz1, hx⟩)
    exact h2.mono_of_mem_nhdsWithin hn
  · have hx' : z.2 ∉ tsupport ψ := fun h ↦ hx (hψS h)
    have hn : (univ ×ˢ (tsupport ψ)ᶜ : Set (ℝ × R2)) ∈ 𝓝 z :=
      (isOpen_univ.prod (isClosed_tsupport ψ).isOpen_compl).mem_nhds ⟨mem_univ _, hx'⟩
    have h0 : (fun z : ℝ × R2 ↦ ψ z.2 * U z.1 z.2) =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem hn fun w hw ↦ by
        simp only [image_eq_zero_of_notMem_tsupport (mem_prod.mp hw).2, zero_mul]
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0).contDiffWithinAt

/-- Functions equal on an open set containing 0 have the same Taylor truncation. -/
private theorem trow_G1_s_cyl_1_aux_tayEq {S : Set R2} (hS : IsOpen S) (h0 : (0 : R2) ∈ S)
    {f f' : R2 → ℝ}
    (h : EqOn f f' S)
    (k : ℕ) (x : R2) : Analysis.taylorTrunc k f x = Analysis.taylorTrunc k f' x := by
  unfold Analysis.taylorTrunc Analysis.mixedPartial
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BoussinesqBlowup.Evolution.iterPartial_congr hS h _ h0]

/-- Time rows of the velocity Taylor part between degrees 1 and `M` on the ball of radius `2 ℓ'`: an
explicit constant times `P ^ (M + 1) L ^ a ℓ' ^ max (2 - |w|) 0`. -/
private theorem trow_G1_s_cyl_1_aux_taylorU {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    {K : Layer.S4Const} {j : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hbg : BgTimeDataPlanarR κ p B K j L) (hM1 : 1 ≤ p.M) (c : Fin 2)
    (ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hℓ1 : ℓ' ≤ 1) :
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U s y c) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U s y c) x) ∧
    ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin a (fun s ↦
        Analysis.taylorTrunc p.M (fun y ↦ B.U s y c) x -
          Analysis.taylorTrunc 1 (fun y ↦ B.U s y c) x) (Icc
          B.tIn B.τ) t) x| ≤
        ((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
          L ^ a * ℓ' ^ (max (2 - w.length) 0) := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  obtain ⟨_, _, -, hsubN⟩ := trow_G1_s_cyl_1_aux_hp g
  have hUhp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hwf.smoothU.mono (fun z hz ↦
        ⟨(mem_prod.mp hz).1, hsubN _ (hwf.node_ok z.1 (mem_prod.mp hz).1) (mem_prod.mp hz).2⟩))
  obtain ⟨U, hU, hUeq⟩ := trow_G1_s_cyl_1_aux_cut g (fun s y ↦ B.U s y c) hUhp
  set ρ : ℝ := min 1 (g.r₀ / 4)
  have hρ : 0 < ρ := lt_min one_pos (by linarith [g.r₀_pos])
  have hρ2 : Metric.ball (0 : R2) ρ ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (by norm_num))
  have hBo : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have hB0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  have hTT : ∀ (k : ℕ) (s : ℝ) (x : R2), Analysis.taylorTrunc k (fun y ↦ B.U s y c) x =
      Analysis.taylorTrunc k (U s) x :=
    fun k s x ↦ trow_G1_s_cyl_1_aux_tayEq hBo hB0 (fun y hy ↦ (hUeq s y hy).symm) k x
  simp only [hTT]
  obtain ⟨hsM, hcM⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab U hU p.M
  obtain ⟨hs1, hc1⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab U hU 1
  refine ⟨hsM.sub hs1, ?_⟩
  intro a ha t ht w x hx
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hbg.P_le
  have hLa : 0 < L ^ a := by positivity
  set gg : R2 → ℝ := fun y ↦ iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t with hgdef
  set h : R2 → ℝ := fun y ↦ (L ^ a)⁻¹ * gg y
  have hgeq : EqOn gg (fun y ↦ iteratedDerivWithin a (fun s ↦ B.U s y c) (Icc B.tIn B.τ) t)
      (Metric.ball (0 : R2) ρ) := by
    intro y hy
    change iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t = _
    have : (fun s ↦ U s y) = fun s ↦ B.U s y c := funext fun s ↦ hUeq s y hy
    rw [this]
  have hb : ∀ k ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) ρ) k h ≤
      ENNReal.ofReal (K.P ^ (k + 1)) := by
    intro k hk
    have h1 := hbg.dtU' a ha t ht c k (by nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    have h1' : Analysis.cnormOn (Metric.ball (0 : R2) ρ) k gg ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ a) := by
      rw [BoussinesqBlowup.Evolution.cnormOn_congr hBo hgeq k]
      exact (Analysis.cnormOn_mono_set hρ2 k _).trans h1
    have h2 := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (L ^ a)⁻¹ h1'
    rw [abs_of_pos (by positivity), show (L ^ a)⁻¹ * (K.P ^ (k + 1) * L ^ a) = K.P ^ (k + 1) by
      field_simp] at h2
    exact h2
  obtain ⟨-, hT⟩ := trow_G3_s_cyl_1_aux_taylor p.M hM1 h K.P hP1 ρ hρ hb ℓ' hℓ hℓ1
  have hid : (fun x ↦ iteratedDerivWithin a (fun s ↦
      Analysis.taylorTrunc p.M (U s) x - Analysis.taylorTrunc 1 (U s) x) (Icc B.tIn B.τ) t) =
      fun x ↦ L ^ a * (Analysis.taylorTrunc p.M h x - Analysis.taylorTrunc 1 h x) := by
    funext x'
    have hsub : iteratedDerivWithin a ((fun s ↦ Analysis.taylorTrunc p.M (U s) x') -
        (fun s ↦ Analysis.taylorTrunc 1 (U s) x'))
        (Icc B.tIn B.τ) t = iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc p.M (U s) x')
          (Icc B.tIn B.τ) t -
          iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc 1 (U s) x') (Icc B.tIn B.τ) t :=
      iteratedDerivWithin_sub ht hUq
        (((Layer.timeRows_mul_fun_aux_tslice hab _ hsM x') t ht).of_le (by exact_mod_cast le_top))
        (((Layer.timeRows_mul_fun_aux_tslice hab _ hs1 x') t ht).of_le (by exact_mod_cast le_top))
    change iteratedDerivWithin a ((fun s ↦ Analysis.taylorTrunc p.M (U s) x') -
        (fun s ↦ Analysis.taylorTrunc 1 (U s) x'))
      (Icc B.tIn B.τ) t = _
    rw [hsub, hcM a t ht x', hc1 a t ht x', ← hgdef, Layer.timeRows_rowTh_taylor_aux_tayLin,
      Layer.timeRows_rowTh_taylor_aux_tayLin, mul_sub, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hLa.ne', one_mul, one_mul]
  rw [hid, Analysis.iterPartial_const_mul, abs_mul, abs_of_pos hLa]
  calc L ^ a * |iteratedPartialDeriv w (fun x ↦
        Analysis.taylorTrunc p.M h x - Analysis.taylorTrunc 1 h x) x|
      ≤ L ^ a * (((p.M : ℝ) + 1) ^ 2 *
        (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
          ℓ' ^ (max (2 - w.length) 0)) := mul_le_mul_of_nonneg_left (hT w x hx) hLa.le
    _ = _ := by ring

/-- Time row G1: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the transport source of piece `j` satisfies the swirl
time row with exponent `-2β`. -/
theorem trow_G1 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .G1 (-(2 * p.β)) := by
  by_cases hβ0 : 0 < β
  swap
  · refine ⟨0, fun m n j _ C₀ ↦ ⟨0, ?_⟩⟩
    intro p hβ; intros
    exact absurd (hβ ▸ p.β_pos) hβ0
  obtain ⟨N₂, hN₂⟩ := Layer.exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  refine ⟨N₂, fun m n j hj C₀ ↦
    ⟨2 ^ (m + n + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 + |Cg|, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hS hA jt L hbg hnj bbar hbbar hE l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  have hN2' : N₂ ≤ p.N := hN
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  set C₁ : ℝ := 2 ^ (m + n + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hC₁def
  have hC1 : 2 ^ (m + n + 1) * |C₀| * KM ≤ C₁ := by
    have : 0 ≤ 2 ^ (m + n + 1) * KM := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg
    nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 3) ≤ C₁ := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 3) ≤ ((M₀ : ℝ) + 4) * |Cg| := by
      nlinarith [abs_nonneg Cg, le_abs_self Cg, neg_abs_le Cg]
    have : 0 ≤ 2 ^ (m + n + 1) * (|C₀| + 1) * KM := by positivity
    linarith
  have hC10 : 0 ≤ C₁ := le_trans (by positivity) hC1
  set Lg := Real.log p.N with hLgdef
  have hLgpos : 0 < Lg := by linarith
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hbg.planar.P_le
  obtain ⟨hσ0, hσ1⟩ := row_G1_aux_sigma p hG hlog
  have hLL' : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hL'1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLL'
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  have hlamdef : ∀ m : ℕ, Layer.lamPow p m = p.N ^ (2 * p.β * (m : ℝ)) := fun m ↦ rfl
  have hlamadd : ∀ a' b' : ℕ, Layer.lamPow p (a' + b') = Layer.lamPow p a' * Layer.lamPow p b' := by
    intro a' b'; rw [hlamdef, hlamdef, hlamdef, ← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hlammono : ∀ a' b' : ℕ, a' ≤ b' → Layer.lamPow p a' ≤ Layer.lamPow p b' := by
    intro a' b' h
    rw [hlamdef, hlamdef]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : (a' : ℝ) ≤ b' := by exact_mod_cast h
    have := p.β_pos
    nlinarith
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hℓ'1 : ℓ' ≤ 1 := by
    rw [hℓ']
    have hγg : p.gammaStar ≤ Lg ^ Cg := hG.gammaStar
    have h2 := hN₂ p.N hN2'
    rw [← hLgdef] at h2
    unfold Layer.LayerParams.ell
    rw [hβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ Lg ^ Cg * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right hγg (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  obtain ⟨gFam, hgFdef⟩ : ∃ gFam : ℝ → R2 → ℝ, gFam = (piece Pr p R Nprev j).th.g l s := ⟨_, rfl⟩
  obtain ⟨aFam, haFdef⟩ : ∃ aFam : Fin 2 → ℝ → R2 → ℝ, aFam = fun c s' x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U s' y c) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U s' y c) x :=
        ⟨_, rfl⟩
  have hTay := fun c : Fin 2 ↦ trow_G1_s_cyl_1_aux_taylorU p hwf hbg.planar hM1 c ℓ' hℓ'pos hℓ'1
  have hgFs : Layer.EnvSmooth (Icc B.tIn B.τ) gFam := by
    rw [hgFdef]; exact (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS j hj l s).1
  have haFs : ∀ c : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (aFam c) := fun c ↦ by
    rw [haFdef]; exact (hTay c).1
  have hGFs : ∀ c : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦
      iteratedPartialDeriv [c] (gFam s') x) :=
    fun c ↦ Layer.timeRows_parA_aux_pdw gFam hgFs [c]
  have hPFs : ∀ c : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦
      iteratedPartialDeriv [c] (gFam s') x * aFam c s' x) :=
    fun c ↦ (hGFs c).mul (haFs c)
  have hPMU : ∀ (kk : ℕ) (t : ℝ) (c : Fin 2) (x : R2), B.PMU kk t x c =
      Analysis.taylorTrunc kk (fun y ↦ B.U t y c) x := by
    intro kk t c x; fin_cases c <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  have hrhs0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ (C₁ + |Cg|) * Real.log p.N ^ (C₁ + |Cg|) * B.sigma κ *
      (L + bbar * B.sigma κ) ^ n * envScale p R j t * Layer.lamPow p (m + n) * p.N ^
        (-(2 * p.β)) := by
    intro t ht
    have hth : 0 < p.thetaSeed := p.thetaSeed_pos
    have henv : 0 ≤ envScale p R j t := by
      unfold envScale
      exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
    have := hlam (m + n); have : 0 < Real.log p.N ^ (C₁ + |Cg|) := Real.rpow_pos_of_pos hLgpos _
    have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
    have := abs_nonneg Cg
    positivity
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
        (Icc B.tIn B.τ) t) ≤
      trowRhsTh p κ B R (C₁ + |Cg|) (L + bbar * B.sigma κ) j n m t (-(2 * p.β))
  by_cases hl : l ≤ (piece Pr p R Nprev j).th.L
  swap
  · have hz : ∀ (s' : ℝ) (x : R2), (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l
        s s' x = 0 := by
      intro s' x
      simp [Def46r.FtG_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
          Layer.presGradCoeff, hZ, hl]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ)
      have :
          (fun z : ℝ × R2 ↦
            (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2) =
          fun _ ↦ (0 : ℝ) := funext fun z ↦ hz z.1 z.2
      rw [this]; exact contDiffOn_const
    · have hfun : (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
            (Icc B.tIn B.τ) t) =
          fun _ ↦ (0 : ℝ) := by cas
      rw [hfun]
      exact Analysis.cnorm_zero_le m _ (hrhs0 t ht)
  have hcoef : ∀ (s' : ℝ) (x : R2),
      (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x =
      iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x + iteratedPartialDeriv [1] (gFam s') x *
        aFam 1 s' x := by
    intro s' x
    simp only [Def46r.FtG_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
        Layer.presGradCoeff, hZ, hPMU]
    rw [ite_eq_left (show l ≤ ((piece Pr p R Nprev j).th).L from hl),
      ite_eq_left (show l ≤ ((piece Pr p R Nprev j).th).L from hl), haFdef, hgFdef]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e]
    ring
  refine ⟨?_, fun t ht ↦ ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ)
    have :
        (fun z : ℝ × R2 ↦
          (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s z.1 z.2) =
        fun z ↦ iteratedPartialDeriv [0] (gFam z.1) z.2 * aFam 0 z.1 z.2 +
          iteratedPartialDeriv [1] (gFam z.1) z.2 * aFam 1 z.1 z.2 :=
      funext fun z ↦ hcoef z.1 z.2
    rw [this]; exact (hPFs 0).add (hPFs 1)
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hfun : (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
        (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x)
        (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ iteratedPartialDeriv [1] (gFam s') x * aFam 1 s' x)
          (Icc B.tIn B.τ) t := by
    funext x
    have h0 : ContDiffWithinAt ℝ (n : ℕ) (fun s' ↦
        iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hPFs 0) x) t ht).of_le (by exact_mod_cast le_top)
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s' ↦
        iteratedPartialDeriv [1] (gFam s') x * aFam 1 s' x) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hPFs 1) x) t ht).of_le (by exact_mod_cast le_top)
    rw [show (fun s' ↦ (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x) =
        fun s' ↦ iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x +
          iteratedPartialDeriv [1] (gFam s') x * aFam 1 s' x
      from funext fun s' ↦ hcoef s' x]
    exact iteratedDerivWithin_fun_add ht hUq h0 h1
  change Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
        (Icc B.tIn B.τ) t) ≤
    ENNReal.ofReal ((C₁ + |Cg|) * Real.log p.N ^ (C₁ + |Cg|) * B.sigma κ *
      (L + bbar * B.sigma κ) ^ n *
      envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β)))
  rw [hfun]
  set A0 : ℝ := |C₀| * Lg ^ C₀ * envScale p R j t with hA0
  have hA00 : 0 ≤ A0 := by have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; positivity
  set KM' : ℝ := KM * K.P ^ (M₀ + 1) with hKM'
  have hKM'0 : 0 ≤ KM' := by positivity
  set Mb : ℝ := A0 * KM' * (p.gammaStar ^ 2 * ((L + bbar * B.sigma κ) ^ n *
      (Layer.lamPow p n * (Layer.lamPow p m * p.N ^ (-(2 * p.β)))))) with hMb
  have hMb0 : 0 ≤ Mb := by
    have := hlam n; have := hlam m; have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
    positivity
  have hAg : ∀ (c : Fin 2), ∀ n' ≤ n, ∀ (u' : List (Fin 2)), u'.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv u' (fun x ↦
          iteratedDerivWithin n' (fun s' ↦
            iteratedPartialDeriv [c] (gFam s') x) (Icc B.tIn B.τ) t) y| ≤
        A0 * (L + bbar * B.sigma κ) ^ n' * Layer.lamPow p n' * Layer.lamPow p (u'.length + 1) := by
    intro c n' hn' u' hu' y
    rw [Layer.timeRows_parA_aux_commw hab n' t ht [c] gFam hgFs, ← Analysis.iterPartial_append]
    have h1 := (hE j hj le_rfl n' hn' (u'.length + 1) (by omega) t ht l s).1
    simp only [pieces] at h1
    rw [← hgFdef] at h1
    have h2 : Analysis.cnorm (u'.length + 1) (fun x ↦
        iteratedDerivWithin n' (fun s' ↦ gFam s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (A0 * (L + bbar * B.sigma κ) ^ n' * Layer.lamPow p n' *
          Layer.lamPow p (u'.length + 1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hrw : Layer.lamPow p (u'.length + 1 + n') =
          Layer.lamPow p n' * Layer.lamPow p (u'.length + 1) := by
        grind
      change C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R j t *
          Layer.lamPow p (u'.length + 1 + n') ≤ _
      rw [hrw, hA0]
      have h0 : 0 ≤ Lg ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R j t *
          (Layer.lamPow p n' * Layer.lamPow p (u'.length + 1)) := by
        have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _
        have := hlam n'; have := hlam (u'.length + 1); positivity
      calc C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R j t *
            (Layer.lamPow p n' * Layer.lamPow p (u'.length + 1))
          = C₀ * (Lg ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R j t *
            (Layer.lamPow p n' * Layer.lamPow p (u'.length + 1))) := by
            linarith
        _ ≤ |C₀| * (Lg ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R j t *
            (Layer.lamPow p n' * Layer.lamPow p (u'.length + 1))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
      (by have := hlam n'; have := hlam (u'.length + 1); positivity) h2 (u' ++ [c]) (by simp) y
  have hBh : ∀ (c : Fin 2), ∀ n' ≤ n, ∀ (v' : List (Fin 2)), ∀ y : R2, ‖y‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv v' (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ aFam c s' x) (Icc B.tIn B.τ) t) y| ≤
        KM' * (L + bbar * B.sigma κ) ^ n' * ℓ' ^ (max (2 - v'.length) 0) := by
    intro c n' hn' v' y hy
    have h := (hTay c).2 n' (by omega) t ht v' y hy
    rw [hMeq] at h
    have haF : (fun x ↦ iteratedDerivWithin n' (fun s' ↦ aFam c s' x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin n' (fun s' ↦
          Analysis.taylorTrunc M₀ (fun y ↦ B.U s' y c) x -
            Analysis.taylorTrunc 1 (fun y ↦ B.U s' y c) x)
            (Icc B.tIn B.τ) t := by
      grind
    rw [haF]
    refine h.trans ?_
    have hLn : L ^ n' ≤ (L + bbar * B.sigma κ) ^ n' := pow_le_pow_left₀ (by linarith) hLL' n'
    have hℓk : 0 ≤ ℓ' ^ (max (2 - v'.length) 0) := by positivity
    calc ((M₀ : ℝ) + 1) ^ 2 *
          (K.P ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) *
          L ^ n' * ℓ' ^ (max (2 - v'.length) 0)
        = KM' * L ^ n' * ℓ' ^ (max (2 - v'.length) 0) := by rw [hKM', hKM]; ring
      _ ≤ KM' * (L + bbar * B.sigma κ) ^ n' * ℓ' ^ (max (2 - v'.length) 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLn hKM'0) hℓk
  have hM : ∀ n' ≤ n, ∀ a' b' : ℕ, a' + b' ≤ m →
      (A0 * (L + bbar * B.sigma κ) ^ n' * Layer.lamPow p n' * Layer.lamPow p (a' + 1)) *
        (KM' * (L + bbar * B.sigma κ) ^ (n - n') * ℓ' ^ (max (2 - b') 0)) ≤ Mb := by
    intro n' hn' a' b' hab'
    have hsc := row_G1_aux_scale p.N p.β p.gammaStar hN1 p.β_pos hγ1 m a' b' hab'
    have hLsplit : (L + bbar * B.sigma κ) ^ n' * (L + bbar * B.sigma κ) ^ (n - n') =
        (L + bbar * B.sigma κ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hn']
    have hln : Layer.lamPow p n' ≤ Layer.lamPow p n := hlammono n' n hn'
    have hprodsc : Layer.lamPow p (a' + 1) * ℓ' ^ (max (2 - b') 0) ≤
        p.gammaStar ^ 2 * (Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
      rw [hlamdef, hlamdef, hℓ']; unfold Layer.LayerParams.ell; exact hsc
    have h0a : 0 ≤ Layer.lamPow p (a' + 1) * ℓ' ^ (max (2 - b') 0) := by
      have := hlam (a' + 1); positivity
    calc (A0 * (L + bbar * B.sigma κ) ^ n' * Layer.lamPow p n' * Layer.lamPow p (a' + 1)) *
          (KM' * (L + bbar * B.sigma κ) ^ (n - n') * ℓ' ^ (max (2 - b') 0))
        = A0 * KM' * ((L + bbar * B.sigma κ) ^ n' * (L + bbar * B.sigma κ) ^ (n - n')) *
            (Layer.lamPow p n' * (Layer.lamPow p (a' + 1) * ℓ' ^ (max (2 - b') 0))) := by ring
      _ ≤ A0 * KM' * (L + bbar * B.sigma κ) ^ n *
            (Layer.lamPow p n * (p.gammaStar ^ 2 * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) := by
          rw [hLsplit]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hln hprodsc h0a (hlam n).le) (by positivity)
      _ = Mb := by rw [hMb]; ring
  have hgsupp : ∀ s' ∈ Icc B.tIn B.τ, tsupport (gFam s') ⊆ Metric.ball (0 : R2) ℓ' := by
    intro s' hs'
    obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS s' hs'
    rw [hgFdef]; exact (hsupp1 j hj l s).1.trans hsupp2
  have hPz : ∀ (c : Fin 2), ∀ s' ∈ Icc B.tIn B.τ, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      iteratedPartialDeriv [c] (gFam s') x * aFam c s' x = 0 := by
    intro c s' hs' x hx
    rw [image_eq_zero_of_notMem_tsupport (f := iteratedPartialDeriv [c] (gFam s'))
        (fun h ↦ hx (hgsupp s' hs' ((tsupport_iteratedPartialDeriv_subset [c] _) h))),
      zero_mul]
  have hprod : ∀ c : Fin 2, Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ iteratedPartialDeriv [c] (gFam s') x * aFam c s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (2 ^ m * 2 ^ n * Mb) := by
    intro c
    refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    by_cases hy : ‖y‖ ≤ 2 * ℓ'
    · refine (Layer.timeRows_rowTh_transport_aux_leib3 hab _ _ (hGFs c) (haFs c) n t ht y
        (fun n' a' ↦ A0 * (L + bbar * B.sigma κ) ^ n' * Layer.lamPow p n' * Layer.lamPow p (a' + 1))
        (fun n' b' ↦ KM' * (L + bbar * B.sigma κ) ^ n' * ℓ' ^ (max (2 - b') 0)) Mb w
        (fun n' hn' u' hu' ↦ hAg c n' hn' u' (hu'.trans hw) y)
        (fun n' hn' v' _ ↦ hBh c n' hn' v' y hy)
        (fun n' hn' a' b' hab' ↦ hM n' hn' a' b' (hab'.trans hw))).trans ?_
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) (by positivity)) hMb0
    · have hy' : y ∉ Metric.ball (0 : R2) (3 / 2 * ℓ') := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]; push Not at hy; linarith
      rw [Layer.timeRows_parA_aux_offV _ ℓ' hℓ'pos (hPz c) n t ht w y hy', abs_zero]
      positivity
  have hsm : ∀ c : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ iteratedPartialDeriv [c] (gFam s') x * aFam c s' x) (Icc B.tIn B.τ) t) :=
    fun c ↦ Layer.timeRows_mul_fun_aux_xsmooth hab _ (hPFs c) n t ht
  have h2M0 : 0 ≤ 2 ^ m * 2 ^ n * Mb := by positivity
  refine (Analysis.cnorm_add_le_ofReal (hsm 0) (hsm 1) h2M0 h2M0 (hprod 0) (hprod 1)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hPg : K.P ≤ Lg ^ Cg := hgauge ▸ hG.P
  have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
  have hkey := row_G1_aux_gauge Lg C₀ Cg KM K.P p.gammaStar C₁ (m + n) M₀ hlog hKM0 K.P_one hPg
    hγpos.le hγg hC1 hC2
  have hlkn : Layer.lamPow p n * Layer.lamPow p m = Layer.lamPow p (m + n) := by rw [hlamadd]; ring
  have hrest : 0 ≤ (L + bbar * B.sigma κ) ^ n * envScale p R j t *
      (Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β))) := by
    have := hlam (m + n); have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hLC : C₁ * Lg ^ C₁ * (B.sigma κ * Lg ^ (Cg / 2)) ≤
      (C₁ + |Cg|) * Lg ^ (C₁ + |Cg|) * B.sigma κ := by
    have h1 : Lg ^ C₁ * Lg ^ (Cg / 2) = Lg ^ (C₁ + Cg / 2) := by rw [← Real.rpow_add hLgpos]
    have h2 : Lg ^ (C₁ + Cg / 2) ≤ Lg ^ (C₁ + |Cg|) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by linarith [le_abs_self Cg, abs_nonneg Cg])
    have h3 : C₁ ≤ C₁ + |Cg| := by linarith [abs_nonneg Cg]
    calc C₁ * Lg ^ C₁ * (B.sigma κ * Lg ^ (Cg / 2)) =
          C₁ * (Lg ^ C₁ * Lg ^ (Cg / 2)) * B.sigma κ := by ring
      _ = C₁ * Lg ^ (C₁ + Cg / 2) * B.sigma κ := by rw [h1]
      _ ≤ (C₁ + |Cg|) * Lg ^ (C₁ + |Cg|) * B.sigma κ := by
          apply mul_le_mul_of_nonneg_right _ hσ0
          exact mul_le_mul h3 h2 (Real.rpow_nonneg hLgpos.le _) (by linarith)
  clear_value Mb KM' A0 C₁ ℓ'
  set REST := (L + bbar * B.sigma κ) ^ n * envScale p R j t *
      (Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β))) with hREST
  calc 2 ^ m * 2 ^ n * Mb + 2 ^ m * 2 ^ n * Mb
      = (2 ^ (m + n + 1) * (|C₀| * Lg ^ C₀) * (KM * K.P ^ (M₀ + 1)) * p.gammaStar ^ 2) *
          ((L + bbar * B.sigma κ) ^ n * envScale p R j t *
            ((Layer.lamPow p n * Layer.lamPow p m) * p.N ^ (-(2 * p.β)))) := by
        simp only [hMb, hKM', hA0]; ring
    _ ≤ (C₁ * Lg ^ C₁) * REST := by
        rw [hlkn, ← hREST]; exact mul_le_mul_of_nonneg_right hkey hrest
    _ ≤ (C₁ * Lg ^ C₁) * (B.sigma κ * Lg ^ (Cg / 2)) * REST := by
        have h0 : 0 ≤ C₁ * Lg ^ C₁ := mul_nonneg hC10 (Real.rpow_nonneg hLgpos.le _)
        have := mul_le_mul_of_nonneg_left hσ1 (mul_nonneg h0 hrest)
        calc (C₁ * Lg ^ C₁) * REST = (C₁ * Lg ^ C₁) * REST * 1 := by ring
          _ ≤ (C₁ * Lg ^ C₁) * REST * (B.sigma κ * Lg ^ (Cg / 2)) := this
          _ = _ := by ring
    _ ≤ ((C₁ + |Cg|) * Lg ^ (C₁ + |Cg|) * B.sigma κ) * REST := mul_le_mul_of_nonneg_right hLC hrest
    _ = (C₁ + |Cg|) * Real.log p.N ^ (C₁ + |Cg|) * B.sigma κ * (L + bbar * B.sigma κ) ^ n *
          envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(2 * p.β)) := by
            rw [hREST, hLgdef]; ring

/-- A time-dependent envelope bound with constant `C₀` also holds with `max C₀ 1`. -/
theorem trow_G3_s_cyl_1_aux_etbMono (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (Z : ℕ → Layer.Pres2) (C₀ Lr : ℝ) (i n' k' : ℕ) (t : ℝ) (hlog : 1 ≤ Real.log p.N) (hLr : 0 ≤ Lr)
    (henv : 0 ≤ envScale p R i t) (hν : 0 ≤ B.nu κ p.N)
    (h : EnvTimeBoundAtR p R Z (fun _ ↦ C₀) Lr i n' k' t) :
    EnvTimeBoundAtR p R Z (fun _ ↦ max C₀ 1) Lr i n' k' t := by
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hNpos : 0 < p.N := p.N_pos
  have hlam : 0 ≤ Layer.lamPow p (k' + n') := (Layer.lamPow_pos p (k' + n')).le
  have hc := trow_G3_s_cyl_1_aux_cmax C₀ (Real.log p.N) hlog
  have hrest : 0 ≤ Lr ^ n' * envScale p R i t * Layer.lamPow p (k' + n') := by positivity
  have hmono : C₀ * Real.log p.N ^ C₀ * Lr ^ n' * envScale p R i t * Layer.lamPow p (k' + n') ≤
      max C₀ 1 * Real.log p.N ^ (max C₀ 1) * Lr ^ n' * envScale p R i t *
        Layer.lamPow p (k' + n') := by
    nlinarith
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hmono),
    h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmono (by positivity)))⟩

/-- Arithmetic folding the constants of row G3 into
`(A₀ + |Cg| E + Cf) lnN ^ (...) Lr ^ n env λ N2`. -/
theorem trow_G3_s_cyl_1_aux_fold (n k Mβ e4 E : ℕ)
    (KT C4 rg Cf Cg g P γ CX νN ls N2 lnN Lr env lamk lamn lamkn A₀ : ℝ)
    (hKT : 0 ≤ KT) (hC4 : 0 ≤ C4) (hrg : 1 ≤ rg) (hCf : 0 ≤ Cf) (hg : 1 ≤ g)
    (hP0 : 0 ≤ P) (hP : P ≤ g)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ g) (hCX0 : 0 ≤ CX) (hCX : CX ≤ g) (hν0 : 0 ≤ νN)
    (hν : νN ≤ g) (hl0 : 0 ≤ ls)
    (hl : ls ≤ 2 * g * N2) (hN2 : 0 ≤ N2) (hln : 1 ≤ lnN) (hgE : g ^ E ≤ lnN ^ (|Cg| * E))
    (hlam : lamk * lamn = lamkn) (hlamk : 0 ≤ lamk) (hlamn : 0 ≤ lamn)
    (henv : 0 ≤ env) (hLr : 0 ≤ Lr)
    (hA₀ : A₀ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ n * 2 ^ k * KT * ((k : ℝ) + 1) * C4 *
      (3 + rg) ^ e4 * 2 ^ n * Cf)
    (hE : E = Mβ + 2 * e4 + n + 3) :
    2 *
      (((n : ℝ) + 1) * (2 ^ n *
        (2 ^ k * (KT * P ^ (Mβ + 1) * ls) * (((k : ℝ) + 1) * (C4 * (γ + CX + rg * g ^ 2 + P) ^ e4 *
      (((n : ℝ) + 1) * (νN * (Cf * lnN ^ Cf * env * lamn)) * (2 * g) ^ n)) * lamk)) * Lr ^ n)) ≤
      (A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf) * Lr ^ n * env * lamkn * N2 := by
  have hln0 : 0 < lnN := by linarith
  have hA0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hE0 : (0 : ℝ) ≤ |Cg| * E := by positivity
  have hQ : γ + CX + rg * g ^ 2 + P ≤ (3 + rg) * g ^ 2 := by
    have hgg : g ≤ g ^ 2 := by nlinarith
    nlinarith
  have hQ0 : 0 ≤ γ + CX + rg * g ^ 2 + P := by positivity
  have hPM : P ^ (Mβ + 1) ≤ g ^ (Mβ + 1) := pow_le_pow_left₀ hP0 hP _
  have hQe : (γ + CX + rg * g ^ 2 + P) ^ e4 ≤ (3 + rg) ^ e4 * (g ^ 2) ^ e4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hQ0 hQ _
  have step1 :
      2 * (((n : ℝ) + 1) * (2 ^ n * (2 ^ k * (KT * P ^ (Mβ + 1) * ls) * (((k : ℝ) + 1) * (C4 *
      (γ + CX + rg * g ^ 2 + P) ^ e4 *
        (((n : ℝ) + 1) * (νN * (Cf * lnN ^ Cf * env * lamn)) * (2 * g) ^ n)) * lamk)) *
      Lr ^ n)) ≤
      2 *
        (((n : ℝ) + 1) * (2 ^ n *
          (2 ^ k * (KT * g ^ (Mβ + 1) * (2 * g * N2)) * (((k : ℝ) + 1) * (C4 *
      ((3 + rg) ^ e4 * (g ^ 2) ^ e4) *
        (((n : ℝ) + 1) * (g * (Cf * lnN ^ Cf * env * lamn)) * (2 * g) ^ n)) * lamk)) *
      Lr ^ n)) := by
    gcongr
  refine step1.trans ?_
  have hid :
      2 *
      (((n : ℝ) + 1) * (2 ^ n * (2 ^ k * (KT * g ^ (Mβ + 1) * (2 * g * N2)) * (((k : ℝ) + 1) * (C4 *
      ((3 + rg) ^ e4 * (g ^ 2) ^ e4) *
        (((n : ℝ) + 1) * (g * (Cf * lnN ^ Cf * env * lamn)) * (2 * g) ^ n)) * lamk)) *
      Lr ^ n)) = (A₀ / 4) * g ^ E * lnN ^ Cf * (Lr ^ n * env * (lamk * lamn) * N2) := by
    rw [hA₀, hE]; ring
  rw [hid, hlam]
  have hX0 : 0 ≤ Lr ^ n * env * lamkn * N2 := by rw [← hlam]; positivity
  have h3 : (A₀ / 4) * g ^ E * lnN ^ Cf ≤ (A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf) := by
    have h31 : g ^ E * lnN ^ Cf ≤ lnN ^ (A₀ + |Cg| * E + Cf) := by
      calc g ^ E * lnN ^ Cf ≤ lnN ^ (|Cg| * E) * lnN ^ Cf :=
            mul_le_mul_of_nonneg_right hgE (Real.rpow_nonneg hln0.le _)
        _ = lnN ^ (|Cg| * E + Cf) := by rw [← Real.rpow_add hln0]
        _ ≤ lnN ^ (A₀ + |Cg| * E + Cf) := Real.rpow_le_rpow_of_exponent_le hln (by linarith)
    have h32 : A₀ / 4 ≤ A₀ + |Cg| * E + Cf := by linarith
    calc (A₀ / 4) * g ^ E * lnN ^ Cf = (A₀ / 4) * (g ^ E * lnN ^ Cf) := by ring
      _ ≤ (A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf) :=
          mul_le_mul h32 h31 (by have := Real.rpow_nonneg hln0.le Cf; positivity) (by linarith)
  calc (A₀ / 4) * g ^ E * lnN ^ Cf * (Lr ^ n * env * lamkn * N2) ≤
      ((A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf)) * (Lr ^ n * env * lamkn * N2) :=
        mul_le_mul_of_nonneg_right h3 hX0
    _ = _ := by ring

/-- Time rows of the gradient of the swirl Taylor part between degrees 1 and `M`:
`(...) ℓ' L ^ a ℓ'^-|v|`. -/
theorem trow_G3_s_cyl_1_aux_gradThT {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    {K : Layer.S4Const} {j : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hbg : BgTimeDataPlanarR κ p B K j L) (hM1 : 1 ≤ p.M) (i : Fin 2)
    (ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hℓ1 : ℓ' ≤ 1) :
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) ∧
    ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)) (x : R2), x ∈ Metric.ball (0 : R2) (2 * ℓ') →
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin a (fun s ↦
        pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) (Icc B.tIn B.τ) t) x| ≤
        (((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
          ℓ') * L ^ a * (ℓ'⁻¹) ^ v.length := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  obtain ⟨_, _, -, hsubN⟩ := trow_G1_s_cyl_1_aux_hp g
  have hUhp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothTh.mono (fun z hz ↦
        ⟨(mem_prod.mp hz).1, hsubN _ (hwf.node_ok z.1 (mem_prod.mp hz).1) (mem_prod.mp hz).2⟩)
  obtain ⟨U, hU, hUeq⟩ := trow_G1_s_cyl_1_aux_cut g (fun s y ↦ B.Th s y) hUhp
  set ρ : ℝ := min 1 (g.r₀ / 4)
  have hρ : 0 < ρ := lt_min one_pos (by linarith [g.r₀_pos])
  have hρ2 : Metric.ball (0 : R2) ρ ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (by norm_num))
  have hBo : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have hB0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  have hTT : ∀ (k : ℕ) (s : ℝ), Analysis.taylorTrunc k (B.Th s) = Analysis.taylorTrunc k (U s) :=
    fun k s ↦
    funext fun x ↦ trow_G1_s_cyl_1_aux_tayEq hBo hB0 (fun y hy ↦ (hUeq s y hy).symm) k x
  have hPM : ∀ (k : ℕ) (s : ℝ), B.PMTh k s = Analysis.taylorTrunc k (U s) := fun k s ↦ by
    change Analysis.taylorTrunc k (B.Th s) = _; exact hTT k s
  obtain ⟨hsM, hcM⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab U hU p.M
  obtain ⟨hs1, hc1⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab U hU 1
  have hpM := Layer.timeRows_parA_aux_pdw _ hsM [i]
  have hp1 := Layer.timeRows_parA_aux_pdw _ hs1 [i]
  have hfam : (fun s x ↦ pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) =
      fun s x ↦ iteratedPartialDeriv [i] (fun y ↦ Analysis.taylorTrunc p.M (U s) y) x -
        iteratedPartialDeriv [i] (fun y ↦ Analysis.taylorTrunc 1 (U s) y) x := by
    funext s x; rw [hPM, hPM]; rfl
  refine ⟨by rw [hfam]; exact hpM.sub hp1, ?_⟩
  intro a ha t ht v x hx
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hbg.P_le
  have hLa : 0 < L ^ a := by positivity
  set gg : R2 → ℝ := fun y ↦ iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t with hgdef
  set h : R2 → ℝ := fun y ↦ (L ^ a)⁻¹ * gg y
  have hgeq : EqOn gg (fun y ↦ iteratedDerivWithin a (fun s ↦ B.Th s y) (Icc B.tIn B.τ) t)
      (Metric.ball (0 : R2) ρ) := by
    intro y hy
    change iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t = _
    have : (fun s ↦ U s y) = fun s ↦ B.Th s y := funext fun s ↦ hUeq s y hy
    rw [this]
  have hb : ∀ k ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) ρ) k h ≤
      ENNReal.ofReal (K.P ^ (k + 1)) := by
    intro k hk
    have h1₀ := hbg.dtTh' a ha t ht k (by nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    have h1 : Analysis.cnormOn (Metric.ball (0 : R2) ρ) k gg ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ a) := by
      rw [BoussinesqBlowup.Evolution.cnormOn_congr hBo hgeq k]
      exact (Analysis.cnormOn_mono_set hρ2 k _).trans h1₀
    have h2 := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (L ^ a)⁻¹ h1
    rw [abs_of_pos (by positivity), show (L ^ a)⁻¹ * (K.P ^ (k + 1) * L ^ a) = K.P ^ (k + 1) by
      field_simp] at h2
    exact h2
  obtain ⟨-, hT⟩ := trow_G3_s_cyl_1_aux_gradTaylor p.M hM1 h K.P hP1 ρ hρ hb ℓ' hℓ hℓ1 i
  have hid :
      (fun x ↦ iteratedDerivWithin a (fun s ↦
        pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) (Icc B.tIn B.τ) t) =
      fun x ↦ L ^ a * (pd i (Analysis.taylorTrunc p.M h) x -
        pd i (Analysis.taylorTrunc 1 h) x) := by
    funext x'
    simp only [hPM]
    have hsub : iteratedDerivWithin a (fun s ↦
        pd i (Analysis.taylorTrunc p.M (U s)) x' - pd i (Analysis.taylorTrunc 1 (U s)) x')
        (Icc B.tIn B.τ) t =
        iteratedDerivWithin a (fun s ↦ pd i (fun y ↦ Analysis.taylorTrunc p.M (U s) y) x')
          (Icc B.tIn B.τ) t -
          iteratedDerivWithin a (fun s ↦ pd i (fun y ↦ Analysis.taylorTrunc 1 (U s) y) x')
            (Icc B.tIn B.τ) t :=
      iteratedDerivWithin_sub ht hUq
        (((Layer.timeRows_mul_fun_aux_tslice hab _ hpM x') t ht).of_le (hle a))
        (((Layer.timeRows_mul_fun_aux_tslice hab _ hp1 x') t ht).of_le (hle a))
    have hgh : gg = fun y ↦ L ^ a * h y := by grind
    have hcMf :
        (fun y ↦ iteratedDerivWithin a (fun s ↦
          Analysis.taylorTrunc p.M (U s) y) (Icc B.tIn B.τ) t) =
        fun y ↦ L ^ a * Analysis.taylorTrunc p.M h y := by
      funext y; rw [hcM a t ht y, ← hgdef, hgh, Layer.timeRows_rowTh_taylor_aux_tayLin]
    have hc1f :
        (fun y ↦ iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc 1 (U s) y) (Icc B.tIn B.τ) t) =
        fun y ↦ L ^ a * Analysis.taylorTrunc 1 h y := by
      funext y; rw [hc1 a t ht y, ← hgdef, hgh, Layer.timeRows_rowTh_taylor_aux_tayLin]
    rw [hsub, ← Layer.timeRows_recip_aux_comm hab i a _ hsM t ht x',
        ← Layer.timeRows_recip_aux_comm hab i a _ hs1 t ht x', hcMf, hc1f]
    have e1 : pd i (fun y ↦ L ^ a * Analysis.taylorTrunc p.M h y) x' =
        L ^ a * pd i (Analysis.taylorTrunc p.M h) x' :=
      congrFun (Analysis.iterPartial_const_mul (L ^ a) (Analysis.taylorTrunc p.M h) [i]) x'
    have e2 : pd i (fun y ↦ L ^ a * Analysis.taylorTrunc 1 h y) x' =
        L ^ a * pd i (Analysis.taylorTrunc 1 h) x' :=
      congrFun (Analysis.iterPartial_const_mul (L ^ a) (Analysis.taylorTrunc 1 h) [i]) x'
    rw [e1, e2]; ring
  rw [hid, Analysis.iterPartial_const_mul, abs_mul, abs_of_pos hLa]
  calc L ^ a * |iteratedPartialDeriv v (fun x ↦
        pd i (Analysis.taylorTrunc p.M h) x - pd i (Analysis.taylorTrunc 1 h) x) x|
      ≤ L ^ a *
        ((((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) *
          2 ^ p.M) * ℓ') * (ℓ'⁻¹) ^ v.length) := mul_le_mul_of_nonneg_left (hT v x hx) hLa.le
    _ = _ := by ring

end Layer
end Ring
end EulerBlowup
