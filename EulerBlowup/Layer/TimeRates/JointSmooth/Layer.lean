/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.ParamConvolution
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.Layer.LayerSup
import EulerBlowup.Layer.Recipe.QuadPres

public import EulerBlowup.Layer.TimeRatesNodes
public import EulerBlowup.Layer.Stage.Causal
import PDE.Spaces.Sobolev.Approximation.Density.UpToBoundary.Translation
import BoussinesqBlowup.Layer.TimeRates.T3.PhaseRows.Leibniz
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Joint smoothness of the layer and time rows of the phase

The layer and its cut-off version are smooth jointly in time and space (`layer_jointSmooth_ring`,
`layer_cut_jointSmooth_ring`); the cut-off is glued at the insertion time from fields whose jets
all vanish there (`layer_cut_jointSmooth_ring_s_unq_4_aux_extU`). The phase has time rows on the
window and at the node, bounded by the gauge (`timeRows_Xt_ring`, `timeRows_X_node_ring`,
`Xt_le_gauge_ring`). We also define the right side `trowRhsTh` of a swirl time row.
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

/-- The phase of a ring recipe is jointly smooth in time and space. -/
private theorem layer_jointSmooth_ring_auxX {p : Layer.LayerParams} {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
  have hr := g.r₀_pos
  have hpSub : ∀ xc : R2, g.NodeOK xc → Ring3D.halfPlane (3 * g.r₀ / 4) ⊆ halfPlaneN g xc := by
    intro xc hxc x hx
    have h1 : |xc 1| ≤ ‖xc‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le xc 1
    have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h3 := g.R₀_le
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    change 0 < g.radN xc x
    unfold RingGeom.radN RingGeom.rad Ring3D.rr
    have := neg_abs_le (xc 1)
    simp only [PiLp.add_apply]
    linarith
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, hpSub _ (hwf.node_ok z.1 hz.1) hz.2⟩
  have hsmU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono hsub
  let χb : ContDiffBump (0 : R2) := ⟨g.r₀ / 4, g.r₀ / 2, by positivity, by linarith⟩
  have hχs : ContDiff ℝ ∞ (χb : R2 → ℝ) := χb.contDiff
  have hχsupp : tsupport (χb : R2 → ℝ) ⊆ Metric.closedBall (0 : R2) (g.r₀ / 2) := by
    rw [χb.tsupport_eq]
  have hballHP : Metric.ball (0 : R2) (3 * g.r₀ / 4) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x 1
    change -(3 * g.r₀ / 4) < x 1
    have := neg_abs_le (x 1); linarith
  have hUo : IsOpen (Metric.ball (0 : R2) (3 * g.r₀ / 4)) := Metric.isOpen_ball
  set Ut : ℝ → R2 → R2 := fun t x ↦ (χb : R2 → ℝ) x • B.U t x with hUt
  have hprod : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ut z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)) :=
    (hχs.comp_contDiffOn contDiffOn_snd).smul (hsmU.mono (prod_mono le_rfl hballHP))
  have hUts : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ut z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    intro z hz
    by_cases hx : z.2 ∈ Metric.ball (0 : R2) (3 * g.r₀ / 4)
    · have hmem : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4) ∈
          𝓝[Icc B.tIn B.τ ×ˢ univ] z := by
        have h1 : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4) = (Icc B.tIn B.τ ×ˢ univ) ∩
            (univ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)) := by
          grind
        rw [h1]
        exact inter_mem_nhdsWithin _ ((isOpen_univ.prod hUo).mem_nhds ⟨mem_univ _, hx⟩)
      exact (hprod z ⟨hz.1, hx⟩).mono_of_mem_nhdsWithin hmem
    · have hx' : z.2 ∉ tsupport (χb : R2 → ℝ) := fun h ↦ hx (by
        have := hχsupp h; rw [Metric.mem_closedBall, dist_zero_right] at this
        rw [Metric.mem_ball, dist_zero_right]; linarith)
      have hev : (fun z : ℝ × R2 ↦ Ut z.1 z.2) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have h0 : (χb : R2 → ℝ) =ᶠ[𝓝 z.2] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
        have h1 : ∀ᶠ w in 𝓝 z, (χb : R2 → ℝ) w.2 = 0 := (continuous_snd.tendsto z).eventually h0
        exact h1.mono fun w hw ↦ by simp [hUt, hw]
      exact (contDiffWithinAt_const.congr_of_eventuallyEq_insert
          (hev.filter_mono nhdsWithin_le_nhds)).of_le le_rfl
  have hjet : ∀ t (m : Fin 2) (a c : ℕ), Analysis.truncJet p.M (Ut t) m a c =
      Analysis.truncJet p.M (B.U t) m a c := by
    intro t m a c
    unfold Analysis.truncJet Analysis.vjet Analysis.mixedPartial
    have hev : (fun x ↦ Ut t x m) =ᶠ[𝓝 (0 : R2)] fun x ↦ B.U t x m := by
      have hmem : Metric.ball (0 : R2) (g.r₀ / 4) ∈ 𝓝 (0 : R2) :=
        Metric.ball_mem_nhds 0 (by positivity)
      exact Filter.eventually_of_mem hmem fun y hy ↦ by
        simp only [hUt, PiLp.smul_apply, smul_eq_mul]
        rw [χb.one_of_mem_closedBall
            (by rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hy; exact hy.le), one_mul]
    rw [(Filter.EventuallyEq.iteratedPartialDeriv hev _).eq_of_nhds]
  have hfield : ∀ t G, Analysis.truncField p.M p.M Ut t G =
      Analysis.truncField p.M p.M B.U t G := by
    intro t G; unfold Analysis.truncField; simp only [hjet]
  have hsol : Analysis.SolvesTrunc p.M p.M Ut (Icc B.tIn B.τ) R.Xt := fun t ht ↦ by
    rw [hfield]; exact R.phase.solves t ht
  have hXt : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    Kit.solvesTrunc_contDiffOn p.M p.M Ut B.tIn B.τ hUts R.Xt hsol
  have hXij : ∀ ij : Analysis.Idx p.M, ContDiffOn ℝ ∞ (fun t ↦ R.Xt t ij) (Icc B.tIn B.τ) :=
    fun ij ↦
    (contDiffOn_pi.1 hXt) ij
  have hXf : ∀ t, R.X t = fun x ↦ ∑ ij : Analysis.Idx p.M,
      (R.Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    intro t; funext x
    simp only [NodeRecipeKin.X, Analysis.Poly.eval, Analysis.monom]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have h := Layer.piece_jointSmooth_auxJ_sum (A := Icc B.tIn B.τ)
      (Finset.univ : Finset (Analysis.Idx p.M))
    (F := fun ij t x ↦
      (R.Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
      Analysis.monom ij.val.1 ij.val.2 x)
    (fun ij _ ↦ Layer.piece_jointSmooth_auxJ_smul ((hXij ij).div_const _)
      (Layer.piece_jointSmooth_auxJ_xonly (Analysis.monom_contDiff _ _)))
  exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ hXf t) h

/-- The realized swirl and vorticity of each piece are jointly smooth. -/
theorem layer_jointSmooth_ring_auxReal (Pr : Layer.Profiles) (β Cg : ℝ) {p : Layer.LayerParams}
    (hpβ : p.β = β)
    {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (j : ℕ) (hj : 1 ≤ j) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := by
  have hX := layer_jointSmooth_ring_auxX R hH.wf
  have hph : ∀ (l : ℕ) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.Pres2.phase R.X p.N l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) := by
    intro l q
    unfold Layer.Pres2.phase
    exact (contDiffOn_const.mul hX).add contDiffOn_const
  have hco := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH j hj
  constructor
  · unfold Layer.Pres2.realTh
    refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    exact (hco l q).1.mul (Real.contDiff_sin.comp_contDiffOn (hph l q))
  · unfold Layer.Pres2.realOm
    refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    exact (hco l q).2.1.mul (Real.contDiff_cos.comp_contDiffOn (hph l q))

/-- Joint smoothness of the ring layer: its swirl and vorticity are jointly smooth on the stage, its
velocity components on the window times the half-plane `x 1 > -3 r₀ / 4`, and the correction
coefficient is smooth in time. -/
theorem layer_jointSmooth_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gamLayer Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaLayerR Pr p R Nprev χ₀ z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
          (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) ∧
        ContDiffOn ℝ ∞ (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb (2 * g.R₀⁻¹) Cg (2 * β) (by linarith)
  refine ⟨N₀, fun p hpβ hpN κ B R K Nprev hH _ ↦ ?_⟩
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hsmall : p.gammaStar * p.ell ≤ g.R₀ / 2 := by
    have h1 := hN₀ p.N hpN
    rw [← hpβ] at h1
    have hγg : p.gammaStar ≤ Real.log p.N ^ Cg := hH.gauge.gammaStar
    have hR0 := g.R₀_pos
    have hpow : 0 < p.N ^ (2 * p.β) := Real.rpow_pos_of_pos hNpos _
    change p.gammaStar * p.N ^ (-(2 * p.β)) ≤ g.R₀ / 2
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
    calc p.gammaStar ≤ Real.log p.N ^ Cg := hγg
      _ = g.R₀ / 2 * (2 * g.R₀⁻¹ * Real.log p.N ^ Cg) := by field_simp
      _ ≤ g.R₀ / 2 * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hreal := fun j (hj : 1 ≤ j) ↦ layer_jointSmooth_ring_auxReal Pr β Cg hpβ R K Nprev hH j hj
  have hGam : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gamLayer Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := by
    unfold gamLayer gamUpTo
    exact ContDiffOn.sum fun j _ ↦ (hreal (j + 1) (Nat.le_add_left 1 j)).1
  have hOmP : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := by
    unfold omegaPiecesR omUpTo
    exact ContDiffOn.sum fun j _ ↦ (hreal (j + 1) (Nat.le_add_left 1 j)).2
  have hvan : ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2, p.gammaStar * p.ell + 1 ≤ ‖x‖ →
      omegaPiecesR Pr p R Nprev t x = 0 := by
    intro t ht x hx
    obtain ⟨hsub, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
    have hxb : x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    unfold omegaPiecesR omUpTo Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have h0 : (piece Pr p R Nprev (j + 1)).om.g l q t x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hxb (hball ((hsub (j + 1) (Nat.le_add_left 1 j) l q).2.1 hm))
    rw [h0, zero_mul]
  have hvan0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2, g.R₀ / 2 < ‖x‖ →
      omegaPiecesR Pr p R Nprev t x = 0 := by
    intro t ht x hx
    obtain ⟨hsub, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
    have hxb : x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    unfold omegaPiecesR omUpTo Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have h0 : (piece Pr p R Nprev (j + 1)).om.g l q t x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hxb (hball ((hsub (j + 1) (Nat.le_add_left 1 j) l q).2.1 hm))
    rw [h0, zero_mul]
  have hcorr : ContDiffOn ℝ ∞ (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) := by
    have hint := (Kit.integral_iteratedDerivWithin_comm B.tIn B.τ (p.gammaStar * p.ell + 1) hab
      (omegaPiecesR Pr p R Nprev) hOmP hvan).1
    unfold corrCoeffN
    change ContDiffOn ℝ ∞ (fun t ↦ corrCoeffR (omegaPiecesR Pr p R Nprev) t) (Icc B.tIn B.τ)
    unfold corrCoeffR
    exact hint.neg
  have hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaLayerR Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := by
    unfold omegaLayerR omegaCorrected
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrCoeffR (omegaPiecesR Pr p R Nprev) z.1)
        (Icc B.tIn B.τ ×ˢ univ) :=
      hcorr.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1
    have hχz : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ₀ z.2) (Icc B.tIn B.τ ×ˢ univ) :=
      hχ.smooth.comp_contDiffOn contDiffOn_snd
    exact hOmP.add (hc.mul hχz)
  have hsuppOm : ∀ t ∈ Icc B.tIn B.τ, tsupport (omegaLayerR Pr p R Nprev χ₀ t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) := by
    intro t ht
    have hP : tsupport (omegaPiecesR Pr p R Nprev t) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) := by
      refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      exact hx (hvan0 t ht x (not_le.mp hlt))
    have hC : tsupport (fun x ↦ corrCoeffR (omegaPiecesR Pr p R Nprev) t * χ₀ x) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) :=
      (tsupport_mul_subset_right.trans hχ.supp).trans Metric.ball_subset_closedBall
    change tsupport (fun x ↦ omegaPiecesR Pr p R Nprev t x +
        corrCoeffR (omegaPiecesR Pr p R Nprev) t * χ₀ x) ⊆ _
    exact (tsupport_add _ _).trans (union_subset hP hC)
  have hV : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := fun i ↦
    contDiffOn_euclidean.1 (pjw_s_pot_6_auxv_KN hwf Kop hK _ hOm (le_refl (g.R₀ / 2)) hsuppOm) i
  have hVfix2 : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    intro i
    refine (hV i).mono fun z hz ↦ ⟨hz.1, ?_⟩
    have hnode : ‖B.xc z.1‖ ≤ g.R₀ / 2 := hwf.node_ok z.1 hz.1
    have h1 : |B.xc z.1 1| ≤ ‖B.xc z.1‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc z.1) 1
    have h2 : -(3 * g.r₀ / 4) < z.2 1 := hz.2
    have h3 := g.R₀_le
    have h4 := neg_abs_le (B.xc z.1 1)
    have h5 := g.r₀_pos
    change 0 < g.r₀ + (B.xc z.1 + z.2) 1
    rw [PiLp.add_apply]
    linarith
  exact ⟨hGam, hOm, hVfix2, hcorr⟩

/-- The `C^m` norm on `S` of a translate is at most the norm on a set containing the translated `S`.
-/
private theorem layer_cut_jointSmooth_ring_s_cyl_8_aux_cnormOn_transl (S T : Set R2) (p : R2)
    (hST : ∀ x ∈ S, x + p ∈ T) (m : ℕ) (h : R2 → ℝ) :
    Analysis.cnormOn S m (fun y ↦ h (y + p)) ≤ Analysis.cnormOn T m h := by
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  rw [SobolevSpace.Approximation.UpToBoundary.iteratedPartialDeriv_comp_add w h p x]
  exact le_iSup₂_of_le w hw (le_iSup₂_of_le (x + p) (hST x hx) le_rfl)

/-- Translation does not increase the global `C^m` norm. -/
private theorem layer_cut_jointSmooth_ring_s_cyl_8_aux_cnorm_transl (p : R2) (m : ℕ) (h : R2 → ℝ) :
    Analysis.cnorm m (fun y ↦ h (y + p)) ≤ Analysis.cnorm m h := by
  unfold Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  rw [SobolevSpace.Approximation.UpToBoundary.iteratedPartialDeriv_comp_add w h p x]
  exact le_iSup₂_of_le w hw (le_iSup_of_le (x + p) le_rfl)

/-- A time slice of a jointly smooth field, translated, is smooth. -/
private theorem layer_cut_jointSmooth_ring_s_cyl_8_aux_slice (F : ℝ → R2 → ℝ) {a b t : ℝ} (q : R2)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (fun y : R2 ↦ F t (y - q)) := by
  have hι : ContDiff ℝ ∞ (fun y : R2 ↦ ((t, y - q) : ℝ × R2)) :=
    contDiff_const.prodMk (contDiff_id.sub contDiff_const)
  exact hF.comp_contDiff hι fun y ↦ mk_mem_prod ht (mem_univ _)

/-- The layer velocity is jointly smooth on the half-plane `x 1 > -7 r₀ / 8` and is
`O((t - tIn) ^ n)` in every `C^m` norm there, for every `n`. -/
private theorem layer_cut_jointSmooth_ring_s_cyl_8_aux_vel (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaLayerR Pr p R Nprev χ₀ z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) →
      (∀ n m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm m (fun x ↦ omegaLayerR Pr p R Nprev χ₀ t x) ≤
          ENNReal.ofReal (C * (t - B.tIn) ^ n)) →
        (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
          (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (7 * g.r₀ / 8))) ∧
        (∀ (i : Fin 2) (n m : ℕ), ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnormOn (Ring3D.halfPlane (7 * g.r₀ / 8)) m (fun x ↦
            vLayer Kop Pr p R Nprev χ₀ t x i) ≤
            ENNReal.ofReal (C * (t - B.tIn) ^ n)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb (2 * g.R₀⁻¹) Cg (2 * β) (by linarith)
  refine ⟨N₀, fun p hpβ hpN κ B R K Nprev hH _ hω hωflat ↦ ?_⟩
  have hwf := hH.wf
  have hNpos : 0 < p.N := p.N_pos
  have hR : g.R₀ < g.r₀ := by linarith [g.R₀_le, g.r₀_pos, g.R₀_pos]
  have hsmall : p.gammaStar * p.ell ≤ g.R₀ / 2 := by
    have h1 := hN₀ p.N hpN
    rw [← hpβ] at h1
    have hγg : p.gammaStar ≤ Real.log p.N ^ Cg := hH.gauge.gammaStar
    have hR0 := g.R₀_pos
    have hpow : 0 < p.N ^ (2 * p.β) := Real.rpow_pos_of_pos hNpos _
    change p.gammaStar * p.N ^ (-(2 * p.β)) ≤ g.R₀ / 2
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
    calc p.gammaStar ≤ Real.log p.N ^ Cg := hγg
      _ = g.R₀ / 2 * (2 * g.R₀⁻¹ * Real.log p.N ^ Cg) := by field_simp
      _ ≤ g.R₀ / 2 * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hvan0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2, g.R₀ / 2 < ‖x‖ →
      omegaPiecesR Pr p R Nprev t x = 0 := by
    intro t ht x hx
    obtain ⟨hsub, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
    have hxb : x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    unfold omegaPiecesR omUpTo Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have h0 : (piece Pr p R Nprev (j + 1)).om.g l q t x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hxb (hball ((hsub (j + 1) (Nat.le_add_left 1 j) l q).2.1 hm))
    rw [h0, zero_mul]
  have hsuppOm : ∀ t ∈ Icc B.tIn B.τ, tsupport (omegaLayerR Pr p R Nprev χ₀ t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) := by
    intro t ht
    have hP : tsupport (omegaPiecesR Pr p R Nprev t) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) := by
      refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      exact hx (hvan0 t ht x (not_le.mp hlt))
    have hC : tsupport (fun x ↦ corrCoeffR (omegaPiecesR Pr p R Nprev) t * χ₀ x) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) :=
      (tsupport_mul_subset_right.trans hχ.supp).trans Metric.ball_subset_closedBall
    change tsupport (fun x ↦ omegaPiecesR Pr p R Nprev t x +
        corrCoeffR (omegaPiecesR Pr p R Nprev) t * χ₀ x) ⊆ _
    exact (tsupport_add _ _).trans (union_subset hP hC)
  have hin : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Ring3D.halfPlane (7 * g.r₀ / 8), B.xc t + x ∈
      Ring3D.halfPlane g.r₀ := by
    intro t ht x hx
    have hnode : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t ht
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t) 1
    have h2 : -(7 * g.r₀ / 8) < x 1 := hx
    have h3 := g.R₀_le
    have h4 := neg_abs_le (B.xc t 1)
    change -g.r₀ < (B.xc t + x) 1
    rw [PiLp.add_apply]
    linarith
  have hV : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := fun i ↦
    contDiffOn_euclidean.1 (pjw_s_pot_6_auxv_KN hwf Kop hK _ hω (le_refl (g.R₀ / 2)) hsuppOm) i
  have hVfix : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (7 * g.r₀ / 8)) := by
    intro i
    refine (hV i).mono fun z hz ↦ ⟨hz.1, ?_⟩
    have h := hin z.1 hz.1 z.2 hz.2
    change 0 < g.r₀ + (B.xc z.1 + z.2) 1
    have h' : -g.r₀ < (B.xc z.1 + z.2) 1 := h
    linarith
  refine ⟨hVfix, fun i n m ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hK.cbound g.R₀ hR m
  obtain ⟨C₂, hC₂⟩ := hωflat n m
  refine ⟨(C₁ : ℝ) * C₂, fun t ht ↦ ?_⟩
  obtain ⟨Om, hOm⟩ : ∃ Om : R2 → ℝ, Om = fun y ↦ omegaLayerR Pr p R Nprev χ₀ t (y - B.xc t) :=
    ⟨_, rfl⟩
  have hOmC : ContDiff ℝ ∞ Om := by
    rw [hOm]
    exact layer_cut_jointSmooth_ring_s_cyl_8_aux_slice (fun s y ↦
        omegaLayerR Pr p R Nprev χ₀ s y) (B.xc t) hω ht
  have hOmS : tsupport Om ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    rw [hOm]
    have hnode : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t ht
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have hy' : y - B.xc t ∈ tsupport (omegaLayerR Pr p R Nprev χ₀ t) := subset_tsupport _ hy
    have h1 : ‖y - B.xc t‖ ≤ g.R₀ / 2 := mem_closedBall_zero_iff.1 (hsuppOm t ht hy')
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - B.xc t) + B.xc t‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - B.xc t‖ + ‖B.xc t‖ := norm_add_le _ _
      _ ≤ g.R₀ := by linarith
  have hOmI : IsSmoothSupportedIn (Metric.closedBall (0 : R2) g.R₀) Om :=
    ⟨hOmC, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 g.R₀)
      ((subset_tsupport _).trans hOmS), hOmS⟩
  have hvK : (fun x ↦ vLayer Kop Pr p R Nprev χ₀ t x i) = fun x ↦
      (fun y ↦ Kop Om y i) (x + B.xc t) := by
    funext x
    rw [hOm]
    change (KN Kop (B.xc t) (omegaLayerR Pr p R Nprev χ₀ t) x) i = _
    unfold KN
    rw [add_comm (B.xc t) x]
  have step1 : Analysis.cnormOn (Ring3D.halfPlane (7 * g.r₀ / 8)) m (fun x ↦
      vLayer Kop Pr p R Nprev χ₀ t x i) ≤
      Analysis.cnormOn (Ring3D.halfPlane g.r₀) m (fun y ↦ Kop Om y i) := by
    rw [hvK]
    exact layer_cut_jointSmooth_ring_s_cyl_8_aux_cnormOn_transl (Ring3D.halfPlane (7 * g.r₀ / 8))
        (Ring3D.halfPlane g.r₀) (B.xc t)
      (fun x hx ↦ by rw [add_comm]; exact hin t ht x hx) m (fun y ↦ Kop Om y i)
  have step2 : Analysis.cnormOn (Ring3D.halfPlane g.r₀) m (fun y ↦ Kop Om y i) ≤
      C₁ * Analysis.cnorm m Om := by
    have h := hC₁ Om hOmI i
    unfold cnorm at h
    rwa [Analysis.cnormOn_univ] at h
  have step3 : Analysis.cnorm m Om ≤
      Analysis.cnorm m (fun x ↦ omegaLayerR Pr p R Nprev χ₀ t x) := by
    have : Om = fun y ↦ omegaLayerR Pr p R Nprev χ₀ t (y + (-B.xc t)) := by
      rw [hOm]; funext y; simp [sub_eq_add_neg]
    rw [this]
    exact layer_cut_jointSmooth_ring_s_cyl_8_aux_cnorm_transl (-B.xc t) m (fun x ↦
        omegaLayerR Pr p R Nprev χ₀ t x)
  have step4 := hC₂ t ht
  calc Analysis.cnormOn (Ring3D.halfPlane (7 * g.r₀ / 8)) m (fun x ↦
      vLayer Kop Pr p R Nprev χ₀ t x i)
      ≤ Analysis.cnormOn (Ring3D.halfPlane g.r₀) m (fun y ↦ Kop Om y i) := step1
    _ ≤ C₁ * Analysis.cnorm m Om := step2
    _ ≤ C₁ * ENNReal.ofReal (C₂ * (t - B.tIn) ^ n) := mul_le_mul_right (step3.trans step4) _
    _ = ENNReal.ofReal ((C₁ : ℝ) * C₂ * (t - B.tIn) ^ n) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), mul_assoc]

/-- If all jets at time `a` from the left and from the right agree, so do the first derivatives
within the two half-slabs. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_mj_jet1 {E' F' : Type}
    [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (a b : ℝ) (hab : a < b) (U : Set E') (hUo : IsOpen U)
    (f : ℝ × E' → F')
    (hjet : ∀ (k : ℕ), ∀ x ∈ U,
      iteratedFDerivWithin ℝ k f (Iic a ×ˢ U) (a, x) =
        iteratedFDerivWithin ℝ k f (Icc a b ×ˢ U) (a, x))
    (x : E') (hxU : x ∈ U) : fderivWithin ℝ f (Iic a ×ˢ U) (a, x) =
      fderivWithin ℝ f (Icc a b ×ˢ U) (a, x) := by
  have hU1 : UniqueDiffOn ℝ (Iic a ×ˢ U) := (uniqueDiffOn_Iic a).prod hUo.uniqueDiffOn
  have hU2 : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hUo.uniqueDiffOn
  have hx1 : ((a, x) : ℝ × E') ∈ Iic a ×ˢ U := ⟨mem_Iic.2 le_rfl, hxU⟩
  have hx2 : ((a, x) : ℝ × E') ∈ Icc a b ×ˢ U := ⟨⟨le_rfl, hab.le⟩, hxU⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have e :=
    congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ × E') F' ↦ M (fun _ ↦ v))
        (hjet 1 x hxU)
  simpa only [iteratedFDerivWithin_one_apply (hU1 _ hx1),
      iteratedFDerivWithin_one_apply (hU2 _ hx2)] using e

/-- Gluing two half-slabs: under matching first jets the field is differentiable on the union with
the derivative of each piece. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_mj_deriv {E' F' : Type}
    [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (a b : ℝ) (hab : a < b) (U : Set E') (hUo : IsOpen U)
    (f : ℝ × E' → F')
    (h1 : ContDiffOn ℝ ∞ f (Iic a ×ˢ U)) (h2 : ContDiffOn ℝ ∞ f (Icc a b ×ˢ U))
    (hjet1 : ∀ x ∈ U, fderivWithin ℝ f (Iic a ×ˢ U) (a, x) =
      fderivWithin ℝ f (Icc a b ×ˢ U) (a, x)) :
    DifferentiableOn ℝ f (Iic b ×ˢ U) ∧
      EqOn (fderivWithin ℝ f (Iic b ×ˢ U)) (fderivWithin ℝ f (Iic a ×ˢ U)) (Iic a ×ˢ U) ∧
      EqOn (fderivWithin ℝ f (Iic b ×ˢ U)) (fderivWithin ℝ f (Icc a b ×ˢ U)) (Icc a b ×ˢ U) := by
  have d1 : DifferentiableOn ℝ f (Iic a ×ˢ U) := h1.differentiableOn (by simp)
  have d2 : DifferentiableOn ℝ f (Icc a b ×ˢ U) := h2.differentiableOn (by simp)
  have hI : Iic a ∪ Icc a b = Iic b := by grind
  have hunion : (Iic a ×ˢ U) ∪ (Icc a b ×ˢ U) = Iic b ×ˢ U := by rw [← Set.union_prod, hI]
  have nb1 : ∀ p : ℝ × E', p.1 < a → (Iic a ×ˢ U) ∈ 𝓝[Iic b ×ˢ U] p := by
    intro p hp
    rw [mem_nhdsWithin]
    exact ⟨Iio a ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hp, mem_univ _⟩,
      fun z hz ↦ ⟨mem_Iic.2 (le_of_lt (mem_Iio.1 hz.1.1)), hz.2.2⟩⟩
  have nb2 : ∀ p : ℝ × E', a < p.1 → (Icc a b ×ˢ U) ∈ 𝓝[Iic b ×ˢ U] p := by
    intro p hp
    rw [mem_nhdsWithin]
    exact ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hp, mem_univ _⟩,
      fun z hz ↦ ⟨⟨le_of_lt (mem_Ioi.1 hz.1.1), mem_Iic.1 hz.2.1⟩, hz.2.2⟩⟩
  have hU : UniqueDiffOn ℝ (Iic b ×ˢ U) := (uniqueDiffOn_Iic b).prod hUo.uniqueDiffOn
  have hderb : ∀ x ∈ U, HasFDerivWithinAt f (fderivWithin ℝ f (Iic a ×ˢ U) (a, x))
      (Iic b ×ˢ U) (a, x) := by
    intro x hxU
    have l := (d1 (a, x) ⟨mem_Iic.2 le_rfl, hxU⟩).hasFDerivWithinAt
    have r := (d2 (a, x) ⟨⟨le_rfl, hab.le⟩, hxU⟩).hasFDerivWithinAt
    rw [← hjet1 x hxU] at r
    have := l.union r
    rwa [hunion] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hxU⟩
    replace ht : t ≤ b := ht
    rcases lt_trichotomy t a with hta | hta | hta
    · exact (d1 (t, x) ⟨mem_Iic.2 hta.le, hxU⟩).mono_of_mem_nhdsWithin (nb1 (t, x) hta)
    · subst hta; exact (hderb x hxU).differentiableWithinAt
    · exact (d2 (t, x) ⟨⟨hta.le, ht⟩, hxU⟩).mono_of_mem_nhdsWithin (nb2 (t, x) hta)
  · rintro ⟨t, x⟩ ⟨ht, hxU⟩
    replace ht : t ≤ a := ht
    rcases eq_or_lt_of_le ht with hta | hta
    · rw [hta]; exact (hderb x hxU).fderivWithin (hU (a, x) ⟨mem_Iic.2 hab.le, hxU⟩)
    · exact fderivWithin_of_mem_nhdsWithin (nb1 (t, x) hta)
          (hU (t, x) ⟨mem_Iic.2 (ht.trans hab.le), hxU⟩)
        (d1 (t, x) ⟨mem_Iic.2 ht, hxU⟩)
  · rintro ⟨t, x⟩ ⟨ht, hxU⟩
    replace ht : a ≤ t ∧ t ≤ b := ht
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · rw [← hta, (hderb x hxU).fderivWithin (hU (a, x) ⟨mem_Iic.2 hab.le, hxU⟩), hjet1 x hxU]
    · exact fderivWithin_of_mem_nhdsWithin (nb2 (t, x) hta) (hU (t, x) ⟨mem_Iic.2 ht.2, hxU⟩)
        (d2 (t, x) ⟨ht, hxU⟩)

/-- Gluing at every finite order: a field smooth on `(-∞, a] × U` and on `[a, b] × U` with matching
jets at `a` is `C^m` on `(-∞, b] × U`. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_mj_glue {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    (a b : ℝ) (hab : a < b) (U : Set E') (hUo : IsOpen U) (m : ℕ) {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : ℝ × E' → F')
    (h1 : ContDiffOn ℝ ∞ f (Iic a ×ˢ U)) (h2 : ContDiffOn ℝ ∞ f (Icc a b ×ˢ U))
    (hjet : ∀ (k : ℕ), ∀ x ∈ U,
      iteratedFDerivWithin ℝ k f (Iic a ×ˢ U) (a, x) =
        iteratedFDerivWithin ℝ k f (Icc a b ×ˢ U) (a, x)) :
    ContDiffOn ℝ m f (Iic b ×ˢ U) := by
  have hU : UniqueDiffOn ℝ (Iic b ×ˢ U) := (uniqueDiffOn_Iic b).prod hUo.uniqueDiffOn
  have hU1 : UniqueDiffOn ℝ (Iic a ×ˢ U) := (uniqueDiffOn_Iic a).prod hUo.uniqueDiffOn
  have hU2 : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hUo.uniqueDiffOn
  induction m generalizing F' with
  | zero =>
    obtain ⟨hd, -, -⟩ := layer_cut_jointSmooth_ring_s_unq_4_aux_mj_deriv a b hab U hUo f h1 h2
        (layer_cut_jointSmooth_ring_s_unq_4_aux_mj_jet1 a b hab U hUo f hjet)
    rw [Nat.cast_zero]
    exact contDiffOn_zero.2 hd.continuousOn
  | succ m ih =>
    obtain ⟨hd, he1, he2⟩ := layer_cut_jointSmooth_ring_s_unq_4_aux_mj_deriv a b hab U hUo f h1 h2
        (layer_cut_jointSmooth_ring_s_unq_4_aux_mj_jet1 a b hab U hUo f hjet)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨hd, by intro h; simp at h, ?_⟩
    apply ih (fderivWithin ℝ f (Iic b ×ˢ U))
    · exact ((contDiffOn_infty_iff_fderivWithin hU1).1 h1).2.congr he1
    · exact ((contDiffOn_infty_iff_fderivWithin hU2).1 h2).2.congr he2
    · intro k x hxU
      have hx1 : ((a, x) : ℝ × E') ∈ Iic a ×ˢ U := ⟨mem_Iic.2 le_rfl, hxU⟩
      have hx2 : ((a, x) : ℝ × E') ∈ Icc a b ×ˢ U := ⟨⟨le_rfl, hab.le⟩, hxU⟩
      rw [iteratedFDerivWithin_congr he1 hx1, iteratedFDerivWithin_congr he2 hx2]
      have e := hjet (k + 1) x hxU
      rw [iteratedFDerivWithin_succ_eq_comp_right hU1 hx1,
          iteratedFDerivWithin_succ_eq_comp_right hU2 hx2] at e
      exact (continuousMultilinearCurryRightEquiv' ℝ k (ℝ × E') F').symm.injective e

/-- The glued field is smooth on `(-∞, b] × U`. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_mj {E' F' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (a b : ℝ) (hab : a < b) (U : Set E') (hUo : IsOpen U)
    (f : ℝ × E' → F')
    (h1 : ContDiffOn ℝ ∞ f (Iic a ×ˢ U)) (h2 : ContDiffOn ℝ ∞ f (Icc a b ×ˢ U))
    (hjet : ∀ (k : ℕ), ∀ x ∈ U,
      iteratedFDerivWithin ℝ k f (Iic a ×ˢ U) (a, x) =
        iteratedFDerivWithin ℝ k f (Icc a b ×ˢ U) (a, x)) :
    ContDiffOn ℝ ∞ f (Iic b ×ˢ U) := by
  rw [contDiffOn_infty]
  intro m
  exact layer_cut_jointSmooth_ring_s_unq_4_aux_mj_glue a b hab U hUo m f h1 h2 hjet

/-- A field smooth on `[a, b] × U` whose jets all vanish at time `a` extends by zero to a smooth
field on `(-∞, b] × U`. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_extU {E' F' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (a b : ℝ) (hab : a < b) (U : Set E') (hUo : IsOpen U) (F : ℝ × E' → F')
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ U))
    (hjet : ∀ (k : ℕ), ∀ x ∈ U, iteratedFDerivWithin ℝ k F (Icc a b ×ˢ U) (a, x) = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E' ↦ if a ≤ z.1 then F z else 0) (Iic b ×ˢ U) := by
  have hFa : ∀ x ∈ U, F (a, x) = 0 := by
    intro x hxU
    have h :=
      congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ℝ × E') F' ↦ M Fin.elim0)
          (hjet 0 x hxU)
    simpa only [iteratedFDerivWithin_zero_apply, zero_apply] using h
  have heq1 : EqOn (fun z : ℝ × E' ↦ if a ≤ z.1 then F z else 0) (fun _ ↦ (0 : F'))
      (Iic a ×ˢ U) := by
    rintro ⟨t, x⟩ ⟨ht, hxU⟩
    replace ht : t ≤ a := ht
    rcases eq_or_lt_of_le ht with h | h
    · subst h; simp [hFa x hxU]
    · simp [not_le.2 h]
  have heq2 : EqOn (fun z : ℝ × E' ↦ if a ≤ z.1 then F z else 0) F (Icc a b ×ˢ U) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp [ht.1]
  refine layer_cut_jointSmooth_ring_s_unq_4_aux_mj a b hab U hUo _ (contDiffOn_const.congr heq1)
      (hF.congr heq2) ?_
  intro k x hxU
  have hx1 : ((a, x) : ℝ × E') ∈ Iic a ×ˢ U := ⟨mem_Iic.2 le_rfl, hxU⟩
  have hx2 : ((a, x) : ℝ × E') ∈ Icc a b ×ˢ U := ⟨⟨le_rfl, hab.le⟩, hxU⟩
  rw [iteratedFDerivWithin_congr heq1 hx1, iteratedFDerivWithin_congr heq2 hx2,
      iteratedFDerivWithin_fun_zero,
    hjet k x hxU]

/-- Iterated spatial partial derivatives of a jointly smooth field on `[a, b] × U` are jointly
smooth. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_iterSliceU (g : ℝ → R2 → ℝ)
    (a b : ℝ) (hab : a < b)
    (U : Set R2) (hUo : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ U)) (L : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedPartialDeriv L (g z.1) z.2) (Icc a b ×ˢ U) := by
  induction L with
  | nil => simpa [iteratedPartialDeriv_word] using hg
  | cons i w ih =>
    have h :=
      (Kit.fderiv_slice_contDiffOn_open (fun t x ↦
          iteratedPartialDeriv w (g t) x) a b hab U hUo ih).2
    have h2 := h.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))
    simpa [iteratedPartialDeriv_word, PDE.partialDeriv] using h2

/-- Time slices are smooth and the joint time derivative is their derivative. -/
theorem layer_cut_jointSmooth_ring_s_unq_4_aux_sliceT {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    (a b : ℝ) (hab : a < b) (U : Set R2) (H : ℝ × R2 → F') (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ U))
    (t : ℝ) (ht : t ∈ Icc a b) (y : R2) (hy : y ∈ U) :
    ContDiffOn ℝ ∞ (fun s ↦ H (s, y)) (Icc a b) ∧
    fderivWithin ℝ H (Icc a b ×ˢ U) (t, y) ((1 : ℝ), (0 : R2)) =
      derivWithin (fun s ↦ H (s, y)) (Icc a b) t := by
  have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, y) : ℝ × R2)) := contDiff_id.prodMk contDiff_const
  have hmaps : MapsTo (fun s : ℝ ↦ ((s, y) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ U) :=
    fun s hs ↦ ⟨hs, hy⟩
  refine ⟨hH.comp hmap.contDiffOn hmaps, ?_⟩
  have hd : HasFDerivWithinAt H (fderivWithin ℝ H (Icc a b ×ˢ U) (t, y)) (Icc a b ×ˢ U) (t, y) :=
    (hH.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun s : ℝ ↦ ((s, y) : ℝ × R2)) ((1 : ℝ), (0 : R2)) (Icc a b) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hcomp := hd.comp_hasDerivWithinAt t hι hmaps
  exact (hcomp.derivWithin (uniqueDiffOn_Icc hab t ht)).symm

/-- The joint derivative in a spatial direction is the spatial derivative of the time slice. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_sliceX {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    (a b : ℝ) (hab : a < b) (U : Set R2) (hUo : IsOpen U) (H : ℝ × R2 → F')
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ U))
    (t : ℝ) (ht : t ∈ Icc a b) (y : R2) (hy : y ∈ U) (v : R2) :
    fderivWithin ℝ H (Icc a b ×ˢ U) (t, y) ((0 : ℝ), v) = fderiv ℝ (fun y' ↦ H (t, y')) y v := by
  have h := (Kit.fderiv_slice_contDiffOn_open (fun t' y' ↦ H (t', y')) a b hab U hUo hH).1 t ht y hy
  rw [h.fderiv]
  simp

/-- A spatial partial derivative commutes with the time derivative for a jointly smooth field. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_comm1 (a b : ℝ) (hab : a < b) (U : Set R2)
    (hUo : IsOpen U) (K : ℝ × R2 → ℝ)
    (hK : ContDiffOn ℝ ∞ K (Icc a b ×ˢ U)) (t : ℝ) (ht : t ∈ Icc a b) (x : R2)
    (hx : x ∈ U) (i : Fin 2) :
    ∂[i] (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) x =
      derivWithin (fun s ↦ ∂[i] (fun y ↦ K (s, y)) x) (Icc a b) t := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hUo.uniqueDiffOn
  have hmem : ((t, x) : ℝ × R2) ∈ Icc a b ×ˢ U := ⟨ht, hx⟩
  set DK := fderivWithin ℝ K (Icc a b ×ˢ U)
  have hDK : ContDiffOn ℝ ∞ DK (Icc a b ×ˢ U) := ((contDiffOn_infty_iff_fderivWithin hU).1 hK).2
  have hDKd : DifferentiableWithinAt ℝ DK (Icc a b ×ˢ U) (t, x) :=
    hDK.differentiableOn (by simp) (t, x) hmem
  have step1 : (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) =ᶠ[𝓝 x] fun y ↦
      DK (t, y) ((1 : ℝ), (0 : R2)) := by
    refine Filter.mem_of_superset (hUo.mem_nhds hx) fun y hy ↦ ?_
    exact (layer_cut_jointSmooth_ring_s_unq_4_aux_sliceT a b hab U K hK t ht y hy).2.symm
  have lhs : ∂[i] (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) x =
      (fderivWithin ℝ DK (Icc a b ×ˢ U) (t, x) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
        ((1 : ℝ), (0 : R2)) := by
    unfold PDE.partialDeriv
    rw [step1.fderiv_eq]
    have h2 := layer_cut_jointSmooth_ring_s_unq_4_aux_sliceX a b hab U hUo (fun p ↦
        DK p ((1 : ℝ), (0 : R2)))
      (hDK.clm_apply contDiffOn_const) t ht x hx (EuclideanSpace.single i (1 : ℝ))
    rw [← h2]
    exact Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_eval_clm DK _ (t, x) hDKd (hU _ hmem) _ _
  have step2 : EqOn (fun s ↦ ∂[i] (fun y ↦ K (s, y)) x) (fun s ↦
      DK (s, x) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
      (Icc a b) := by
    intro s hs
    change fderiv ℝ (fun y ↦ K (s, y)) x (EuclideanSpace.single i (1 : ℝ)) =
        DK (s, x) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))
    exact (layer_cut_jointSmooth_ring_s_unq_4_aux_sliceX a b hab U hUo K hK s hs x hx
        (EuclideanSpace.single i (1 : ℝ))).symm
  have rhs : derivWithin (fun s ↦ ∂[i] (fun y ↦ K (s, y)) x) (Icc a b) t =
      (fderivWithin ℝ DK (Icc a b ×ˢ U) (t, x) ((1 : ℝ), (0 : R2))) ((0 : ℝ),
        EuclideanSpace.single i (1 : ℝ)) := by
    rw [derivWithin_congr step2 (step2 ht)]
    have h3 :=
      (layer_cut_jointSmooth_ring_s_unq_4_aux_sliceT a b hab U (fun p ↦
          DK p ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
      (hDK.clm_apply contDiffOn_const) t ht x hx).2
    rw [← h3]
    exact Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_eval_clm DK _ (t, x) hDKd (hU _ hmem) _ _
  have hsym : IsSymmSndFDerivWithinAt ℝ K (Icc a b ×ˢ U) (t, x) := by
    apply (hK (t, x) hmem).isSymmSndFDerivWithinAt (n := ∞)
      (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast) hU _ hmem
    rw [interior_prod_eq, interior_Icc, hUo.interior_eq, closure_prod_eq, closure_Ioo hab.ne]
    exact ⟨ht, subset_closure hx⟩
  rw [lhs, rhs]
  exact hsym _ _

/-- Iterated spatial partial derivatives commute with the time derivative. -/
theorem layer_cut_jointSmooth_ring_s_unq_4_aux_comm (a b : ℝ) (hab : a < b) (U : Set R2)
    (hUo : IsOpen U) (w : List (Fin 2)) :
    ∀ (H : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ H (Icc a b ×ˢ U) → ∀ t ∈ Icc a b, ∀ x ∈ U,
      iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t) x =
        derivWithin (fun s ↦ iteratedPartialDeriv w (fun y ↦ H (s, y)) x) (Icc a b) t := by
  induction w with
  | nil => intro H _ t _ x _; rfl
  | cons i w ih =>
    intro H hH t ht x hx
    have hK := layer_cut_jointSmooth_ring_s_unq_4_aux_iterSliceU (fun s y ↦ H (s, y)) a
        b hab U hUo hH w
    have hfun :
        (iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t)) =ᶠ[𝓝 x]
        fun y ↦ derivWithin (fun s ↦ iteratedPartialDeriv w (fun y' ↦ H (s, y')) y) (Icc a b) t :=
      Filter.mem_of_superset (hUo.mem_nhds hx) fun y hy ↦ ih H hH t ht y hy
    change ∂[i] (iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t)) x =
      derivWithin (fun s ↦ ∂[i] (iteratedPartialDeriv w (fun y ↦ H (s, y))) x) (Icc a b) t
    unfold PDE.partialDeriv
    rw [hfun.fderiv_eq]
    exact layer_cut_jointSmooth_ring_s_unq_4_aux_comm1 a b hab U hUo (fun p ↦
        iteratedPartialDeriv w (fun y' ↦ H (p.1, y')) p.2) hK t ht x hx i

/-- If all spatial derivatives of a jointly smooth field are `O((t - a) ^ n)` near `a`, so are all
spatial derivatives of its joint jets. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_flatMain (a b : ℝ) (hab : a < b) (U : Set R2)
    (hUo : IsOpen U) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ U))
    (hflat : ∀ (w : List (Fin 2)) (n : ℕ), ∀ x ∈ U, ∃ C δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc a b, t ≤ a + δ → |iteratedPartialDeriv w (fun y ↦ F (t, y)) x| ≤
        C * (t - a) ^ n) (k : ℕ) :
    ∀ (wd : Fin k → Option (Fin 2)) (w : List (Fin 2)), ∀ x ∈ U, ∀ (n : ℕ), ∃ C δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc a b, t ≤ a + δ →
        |iteratedPartialDeriv w (fun y ↦ iteratedFDerivWithin ℝ k F (Icc a b ×ˢ U) (t, y)
          (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
            ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) x| ≤ C * (t - a) ^ n := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hUo.uniqueDiffOn
  induction k with
  | zero =>
    intro wd w x hx n
    simpa only [iteratedFDerivWithin_zero_apply] using hflat w n x hx
  | succ k ih =>
    intro wd w x hx n
    set m : Fin k → ℝ × R2 :=
      fun j ↦ (wd j.succ).elim ((1 : ℝ), (0 : R2)) (fun i ↦
          ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
    set H : ℝ × R2 → ℝ := fun p ↦ iteratedFDerivWithin ℝ k F (Icc a b ×ˢ U) p m
    have hG : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k F (Icc a b ×ˢ U)) (Icc a b ×ˢ U) :=
      fun p hp ↦ (hF p hp).iteratedFDerivWithin_right (m := ∞) hU (by norm_cast) hp
    have hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ U) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × R2) ℝ m).contDiff.comp_contDiffOn hG
    have hpeel : ∀ t ∈ Icc a b, ∀ y ∈ U,
        iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ U) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) =
          fderivWithin ℝ H (Icc a b ×ˢ U) (t, y) ((wd 0).elim ((1 : ℝ), (0 : R2)) (fun i ↦
            ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) := by
      intro t ht y hy
      rw [iteratedFDerivWithin_succ_apply_left]
      rw [Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_eval_cmm _ _ (t, y)
        (hG.differentiableOn (by simp) (t, y) ⟨ht, hy⟩) (hU _ ⟨ht, hy⟩)]
      rfl
    cases hwd : wd 0 with
    | none =>
      obtain hprev := ih (fun j ↦ wd j.succ) w x hx
      have hsl := layer_cut_jointSmooth_ring_s_unq_4_aux_sliceT a b hab U H hH
      have hflat1 : ∀ n' : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, t ≤ a + δ →
          |iteratedPartialDeriv w (fun y ↦ H (t, y)) x| ≤ C * (t - a) ^ n' := fun n' ↦ hprev n'
      have hslw : ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (fun y ↦ H (s, y)) x) (Icc a b) :=
        (layer_cut_jointSmooth_ring_s_unq_4_aux_iterSliceU
          (fun s y ↦ H (s, y)) a b hab U hUo hH w).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs ↦ ⟨hs, hx⟩)
      obtain ⟨C, δ, hδ, hC⟩ := Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_deriv_flat a b hab
          _ hslw hflat1 n
      refine ⟨C, δ, hδ, fun t ht htδ ↦ ?_⟩
      have hfun : (fun y ↦ iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ U) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) =ᶠ[𝓝 x]
          fun y ↦ derivWithin (fun s ↦ H (s, y)) (Icc a b) t := by
        refine Filter.mem_of_superset (hUo.mem_nhds hx) fun y hy ↦ ?_
        change iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ U) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) =
              derivWithin (fun s ↦ H (s, y)) (Icc a b) t
        rw [hpeel t ht y hy, hwd]
        exact (hsl t ht y hy).2
      rw [pjw_s_pot_6_aux10_iter_congr_pt hfun _,
          layer_cut_jointSmooth_ring_s_unq_4_aux_comm a b hab U hUo w H hH t ht x hx]
      exact hC t ht htδ
    | some i =>
      obtain ⟨C, δ, hδ, hC⟩ := ih (fun j ↦ wd j.succ) (w ++ [i]) x hx n
      refine ⟨C, δ, hδ, fun t ht htδ ↦ ?_⟩
      have hfun : (fun y ↦ iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ U) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) =ᶠ[𝓝 x]
          iteratedPartialDeriv [i] (fun y ↦ H (t, y)) := by
        refine Filter.mem_of_superset (hUo.mem_nhds hx) fun y hy ↦ ?_
        change iteratedFDerivWithin ℝ (k + 1) F (Icc a b ×ˢ U) (t, y)
            (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) =
              iteratedPartialDeriv [i] (fun y ↦ H (t, y)) y
        rw [hpeel t ht y hy, hwd]
        exact layer_cut_jointSmooth_ring_s_unq_4_aux_sliceX a b hab U hUo H hH t ht y hy
            (EuclideanSpace.single i (1 : ℝ))
      rw [pjw_s_pot_6_aux10_iter_congr_pt hfun _, ← Analysis.iterPartial_append]
      exact hC t ht htδ

/-- Such a field has all joint jets zero at time `a`. -/
private theorem layer_cut_jointSmooth_ring_s_unq_4_aux_flatU (a b : ℝ) (hab : a < b) (U : Set R2)
    (hUo : IsOpen U) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ U))
    (hflat : ∀ (w : List (Fin 2)) (n : ℕ), ∀ x ∈ U, ∃ C δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc a b, t ≤ a + δ → |iteratedPartialDeriv w (fun y ↦ F (t, y)) x| ≤ C * (t - a) ^ n) :
    ∀ (k : ℕ), ∀ x ∈ U, iteratedFDerivWithin ℝ k F (Icc a b ×ˢ U) (a, x) = 0 := by
  intro k x hx
  have hz : ∀ wd : Fin k → Option (Fin 2), iteratedFDerivWithin ℝ k F (Icc a b ×ˢ U) (a, x)
      (fun j ↦ (wd j).elim ((1 : ℝ), (0 : R2)) (fun i ↦
        ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) = 0 := by
    intro wd
    obtain ⟨C, δ, hδ, hC⟩ := layer_cut_jointSmooth_ring_s_unq_4_aux_flatMain a b hab U hUo F hF
        hflat k wd [] x hx 1
    have h := hC a ⟨le_rfl, hab.le⟩ (by linarith)
    simp only [iteratedPartialDeriv_word, sub_self, pow_one, mul_zero] at h
    exact abs_nonpos_iff.1 h
  ext M
  have hM : M = fun j ↦ ∑ o : Option (Fin 2), ((fun j o ↦ o.elim (M j).1 (fun i ↦ (M j).2 i)) j o) •
      (o.elim ((1 : ℝ), (0 : R2)) (fun i ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) := by
    funext j
    exact Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_decomp (M j)
  rw [hM, ContinuousMultilinearMap.map_sum]
  simp only [zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [ContinuousMultilinearMap.map_smul_univ, hz r, smul_zero]

/-- The layer cut off before its insertion time is smooth: the swirl, vorticity and correction
coefficient extended by zero before `tIn` are smooth up to `τ`, and so is the velocity on the
half-plane `x 1 > -7 r₀ / 8`. -/
theorem layer_cut_jointSmooth_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      (∀ n m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm m (fun x ↦ gamLayer Pr p R Nprev t x) ≤
            ENNReal.ofReal (C * (t - B.tIn) ^ n)) →
      (∀ n m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm m (fun x ↦ omegaPiecesR Pr p R Nprev t x) ≤
            ENNReal.ofReal (C * (t - B.tIn) ^ n)) →
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then gamLayer Pr p R Nprev z.1 z.2 else 0)
          (Iic B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          if B.tIn ≤ z.1 then omegaLayerR Pr p R Nprev χ₀ z.1 z.2 else 0)
          (Iic B.τ ×ˢ univ) ∧
        (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          if B.tIn ≤ z.1 then vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i else 0)
          (Iic B.τ ×ˢ Ring3D.halfPlane (7 * g.r₀ / 8))) ∧
        ContDiffOn ℝ ∞ (fun t ↦ if B.tIn ≤ t then corrCoeffN Pr p R Nprev t else 0) (Iic B.τ) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨N₁, hN₁⟩ := layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  obtain ⟨N₃, hN₃⟩ := layer_cut_jointSmooth_ring_s_cyl_8_aux_vel g Kop hK Pr β Cg χ₀ hχ
  refine ⟨max N₁ N₃, fun p hpβ hpN κ B R K Nprev hH hA hflatG hflatO ↦ ?_⟩
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN3 : N₃ ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨hGam, hOm, -, hcorr⟩ := hN₁ p hpβ hN1 R K Nprev hH hA
  have hflat : ∀ n m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun x ↦ gamLayer Pr p R Nprev t x) ≤ ENNReal.ofReal (C * (t - B.tIn) ^ n) ∧
      Analysis.cnorm m (fun x ↦ omegaPiecesR Pr p R Nprev t x) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ n) := by
    intro n m
    obtain ⟨C₁, h₁⟩ := hflatG n m
    obtain ⟨C₂, h₂⟩ := hflatO n m
    refine ⟨max C₁ C₂, fun t ht ↦ ⟨(h₁ t ht).trans ?_, (h₂ t ht).trans ?_⟩⟩ <;>
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by simp) (pow_nonneg (by linarith [ht.1]) n))
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  set a := B.tIn - 1 with ha
  have haI : a < B.tIn := by rw [ha]; linarith
  have hab' : a < B.τ := haI.trans hab
  have hOmP : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := by
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrCoeffN Pr p R Nprev z.1)
        (Icc B.tIn B.τ ×ˢ univ) :=
      hcorr.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1
    have hχz : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ₀ z.2) (Icc B.tIn B.τ ×ˢ univ) :=
      hχ.smooth.comp_contDiffOn contDiffOn_snd
    refine (hOm.sub (hc.mul hχz)).congr ?_
    rintro ⟨t, x⟩ -
    change omegaPiecesR Pr p R Nprev t x = omegaLayerR Pr p R Nprev χ₀ t x -
        corrCoeffN Pr p R Nprev t * χ₀ x
    unfold omegaLayerR omegaCorrected corrCoeffN; ring
  have hjet : ∀ (F : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) →
      (∀ n m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (fun x ↦ F t x) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ n)) →
      ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ F z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0 := by
    intro F hF hcn
    apply Kit.iteratedFDerivWithin_eq_zero_of_flat B.tIn B.τ hab (fun z ↦ F z.1 z.2) hF
    intro w n x
    obtain ⟨C, hC⟩ := hcn n w.length
    refine ⟨|C|, 1, one_pos, fun t ht _ ↦ ?_⟩
    have h0 : 0 ≤ (t - B.tIn) ^ n := pow_nonneg (by linarith [ht.1]) n
    have hle : Analysis.cnorm w.length (fun y ↦ F t y) ≤ ENNReal.ofReal (|C| * (t - B.tIn) ^ n) :=
      (hC t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) h0))
    exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hle w le_rfl x
  have hΓj := hjet (gamLayer Pr p R Nprev) hGam (fun n m ↦ by
    obtain ⟨C, hC⟩ := hflat n m; exact ⟨C, fun t ht ↦ (hC t ht).1⟩)
  have hωj := hjet (omegaPiecesR Pr p R Nprev) hOmP (fun n m ↦ by
    obtain ⟨C, hC⟩ := hflat n m; exact ⟨C, fun t ht ↦ (hC t ht).2⟩)
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if B.tIn ≤ z.1 then gamLayer Pr p R Nprev z.1 z.2 else 0) (Iic B.τ ×ˢ univ) :=
    Layer.layer_cut_smooth_aux_ext B.tIn B.τ hab _ hGam hΓj
  set ρ := p.gammaStar * p.ell + 1 with hρ
  have hvan : ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2, x ∉ Metric.closedBall (0 : R2) ρ →
      omegaPiecesR Pr p R Nprev t x = 0 := by
    intro t ht x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    obtain ⟨hsub, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
    have hxb : x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      rw [Metric.mem_ball, dist_zero_right]; rw [hρ] at hx; linarith
    unfold omegaPiecesR omUpTo Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have h0 : (piece Pr p R Nprev (j + 1)).om.g l q t x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hxb (hball ((hsub (j + 1) (Nat.le_add_left 1 j) l q).2.1 hm))
    rw [h0, zero_mul]
  set Z0 : ℝ → R2 → ℝ := fun t x ↦ if B.tIn ≤ t then omegaPiecesR Pr p R Nprev t x else 0 with hZ0
  have hZ0s : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Z0 z.1 z.2) (Iic B.τ ×ˢ univ) :=
    Layer.layer_cut_smooth_aux_ext B.tIn B.τ hab _ hOmP hωj
  have hZ0s' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Z0 z.1 z.2) (Icc a B.τ ×ˢ univ) :=
    hZ0s.mono (Set.prod_mono Icc_subset_Iic_self subset_rfl)
  have hZ0supp : ∀ t ∈ Icc a B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → Z0 t x = 0 := by
    intro t ht x hx
    by_cases h : B.tIn ≤ t
    · simp only [hZ0, ite_eq_left h]; exact hvan t ⟨h, ht.2⟩ x hx
    · simp only [hZ0, ite_eq_right h]
  have hker := Kit.paramKernel_contDiffOn (P := ℝ)
      (E := ℝ) (Icc a B.τ) (convex_Icc a B.τ) isClosed_Icc
    (uniqueDiffOn_Icc hab') (fun _ ↦ (1 : ℝ)) (locallyIntegrable_const 1) Z0 ρ hZ0s' hZ0supp
  have hct : ContDiffOn ℝ ∞ (fun t ↦ ∫ y, Z0 t y) (Icc a B.τ) := by
    have hι : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t, (0 : R2)) : ℝ × R2)) (Icc a B.τ) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have h := hker.comp hι (fun t ht ↦ ⟨ht, mem_univ _⟩)
    refine h.congr (fun t _ ↦ ?_)
    change ∫ y, Z0 t y = ∫ y, (1 : ℝ) • Z0 t (0 - y)
    simp only [one_smul, zero_sub]
    exact (integral_neg_eq_self (fun y ↦ Z0 t y) volume).symm
  have hceq : ∀ t, (if B.tIn ≤ t then corrCoeffN Pr p R Nprev t else 0) = -(∫ y, Z0 t y) := by
    intro t
    by_cases h : B.tIn ≤ t
    · simp only [hZ0, ite_eq_left h]; rfl
    · simp only [hZ0, ite_eq_right h, integral_zero, neg_zero]
  have hca : ContDiffOn ℝ ∞ (fun t ↦
      if B.tIn ≤ t then corrCoeffN Pr p R Nprev t else 0) (Icc a B.τ) :=
    hct.neg.congr fun t _ ↦ hceq t
  have h4 : ContDiffOn ℝ ∞ (fun t ↦ if B.tIn ≤ t then corrCoeffN Pr p R Nprev t else 0)
      (Iic B.τ) := by
    intro t ht
    rcases lt_or_ge t B.tIn with hlt | hge
    · have hev : (fun t ↦ if B.tIn ≤ t then corrCoeffN Pr p R Nprev t else 0) =ᶠ[𝓝[Iic B.τ] t]
          fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)) fun s hs ↦
          ite_eq_right (not_le.2 hs)
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
          (ite_eq_right (not_le.2 hlt))
    · have hmem : Icc a B.τ ∈ 𝓝[Iic B.τ] t := by
        refine mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, haI.trans_le hge, fun s hs ↦
            ⟨le_of_lt hs.1, hs.2⟩⟩
      exact (hca t ⟨(haI.trans_le hge).le, ht⟩).mono_of_mem_nhdsWithin hmem
  have h2a : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if B.tIn ≤ z.1 then omegaLayerR Pr p R Nprev χ₀ z.1 z.2 else 0)
      (Icc a B.τ ×ˢ univ) := by
    have h :=
      hZ0s'.add ((hca.comp contDiffOn_fst (fun _ ↦ And.left)).mul
          (hχ.smooth.comp_contDiffOn contDiffOn_snd))
    refine h.congr ?_
    rintro ⟨t, x⟩ -
    change (if B.tIn ≤ t then omegaLayerR Pr p R Nprev χ₀ t x else 0) =
      Z0 t x + (if B.tIn ≤ t then corrCoeffN Pr p R Nprev t else 0) * χ₀ x
    by_cases ht : B.tIn ≤ t
    · simp only [hZ0, ite_eq_left ht]; rfl
    · simp only [hZ0, ite_eq_right ht, zero_mul, add_zero]
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if B.tIn ≤ z.1 then omegaLayerR Pr p R Nprev χ₀ z.1 z.2 else 0)
      (Iic B.τ ×ˢ univ) :=
    Layer.layer_cut_smooth_aux_two a B.tIn B.τ haI _ (fun z hz ↦ ite_eq_right (not_le.2 hz)) h2a
  have hωflat : ∀ n m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun x ↦ omegaLayerR Pr p R Nprev χ₀ t x) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ n) := by
    intro n m
    obtain ⟨C₁, hC₁⟩ := hflat n m
    obtain ⟨C₀, hC₀⟩ := hflat n 0
    have hχcpt : HasCompactSupport χ₀ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) (g.R₀ / 2))
        ((subset_tsupport χ₀).trans (hχ.supp.trans Metric.ball_subset_closedBall))
    have hχtop : Analysis.cnorm m χ₀ ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hχ.smooth.of_le (by exact_mod_cast le_top)) hχcpt).ne
    set Mχ : ℝ := (Analysis.cnorm m χ₀).toReal with hMχ
    have hMχ0 : 0 ≤ Mχ := ENNReal.toReal_nonneg
    have hχb : ∀ w : List (Fin 2), w.length ≤ m → ∀ y, |iteratedPartialDeriv w χ₀ y| ≤
        Mχ := fun w hw y ↦
      Analysis.abs_iterPartial_le_of_cnorm_le hMχ0 (by rw [hMχ, ENNReal.ofReal_toReal hχtop]) w hw y
    set V : ℝ := (volume (Metric.closedBall (0 : R2) ρ)).toReal
    refine ⟨|C₁| + V * |C₀| * Mχ, fun t ht ↦ ?_⟩
    have h0 : 0 ≤ (t - B.tIn) ^ n := pow_nonneg (by linarith [ht.1]) n
    have hP0 : ∀ y, |omegaPiecesR Pr p R Nprev t y| ≤ |C₀| * (t - B.tIn) ^ n := by
      intro y
      have h1 := (hC₀ t ht).2
      have h2 : Analysis.cnorm 0 (fun x ↦ omegaPiecesR Pr p R Nprev t x) ≤
          ENNReal.ofReal (|C₀| * (t - B.tIn) ^ n) :=
        h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) h0))
      have := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) h2 [] (by simp) y
      simpa [iteratedPartialDeriv_word] using this
    have hc : |corrCoeffN Pr p R Nprev t| ≤ V * |C₀| * (t - B.tIn) ^ n := by
      unfold corrCoeffN corrCoeffR
      rw [abs_neg]
      have hsupp : ∀ y, y ∉ Metric.closedBall (0 : R2) ρ → omegaPiecesR Pr p R Nprev t y = 0 :=
        fun y hy ↦ hvan t ht y hy
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := Metric.closedBall (0 : R2) ρ) (fun y hy ↦ hsupp y hy)]
      have hfin : volume (Metric.closedBall (0 : R2) ρ) < ⊤ := measure_closedBall_lt_top
      have := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin (fun y _ ↦
          (Real.norm_eq_abs _).le.trans (hP0 y))
      rw [Real.norm_eq_abs] at this
      calc |∫ y in Metric.closedBall (0 : R2) ρ, omegaPiecesR Pr p R Nprev t y| ≤
            |C₀| * (t - B.tIn) ^ n * V := this
        _ = V * |C₀| * (t - B.tIn) ^ n := by ring
    have hPs : ContDiff ℝ ∞ (fun x ↦ omegaPiecesR Pr p R Nprev t x) :=
      Layer.timeRows_recip_aux_slice hab _ hOmP t ht
    apply Analysis.cnorm_le_of_forall_le
    intro w hw y
    have hcχ : ContDiff ℝ ∞ (fun x ↦ corrCoeffN Pr p R Nprev t * χ₀ x) :=
      contDiff_const.mul hχ.smooth
    have hadd := Analysis.iterPartial_add (f := fun x ↦ omegaPiecesR Pr p R Nprev t x)
        (g := fun x ↦ corrCoeffN Pr p R Nprev t * χ₀ x)
      (n := w.length) (hPs.of_le (by exact_mod_cast le_top))
        (hcχ.of_le (by exact_mod_cast le_top)) w le_rfl
    have hfun : (fun x ↦ omegaLayerR Pr p R Nprev χ₀ t x) = fun x ↦
        omegaPiecesR Pr p R Nprev t x + corrCoeffN Pr p R Nprev t * χ₀ x := by
      rfl
    rw [hfun, hadd]
    simp only []
    rw [Analysis.iterPartial_const_mul (corrCoeffN Pr p R Nprev t) χ₀ w]
    have h1 := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity)
      ((hC₁ t ht).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) h0))) w hw y
    have h2 := hχb w hw y
    calc |iteratedPartialDeriv w (fun x ↦ omegaPiecesR Pr p R Nprev t x) y +
          corrCoeffN Pr p R Nprev t * iteratedPartialDeriv w χ₀ y|
        ≤ |C₁| * (t - B.tIn) ^ n + |corrCoeffN Pr p R Nprev t| * Mχ := by
          refine (abs_add_le _ _).trans (add_le_add h1 ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ |C₁| * (t - B.tIn) ^ n + V * |C₀| * (t - B.tIn) ^ n * Mχ := by nlinarith
      _ = (|C₁| + V * |C₀| * Mχ) * (t - B.tIn) ^ n := by ring
  obtain ⟨hvs, hvj⟩ := hN₃ p hpβ hN3 R K Nprev hH hA hOm hωflat
  have hU : IsOpen (Ring3D.halfPlane (7 * g.r₀ / 8)) :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun x : R2 ↦ x 1)
  have hvjet : ∀ i : Fin 2, ∀ (k : ℕ), ∀ x ∈ Ring3D.halfPlane (7 * g.r₀ / 8),
      iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (7 * g.r₀ / 8)) (B.tIn, x) = 0 := by
    intro i
    apply layer_cut_jointSmooth_ring_s_unq_4_aux_flatU B.tIn B.τ hab _ hU (fun z ↦
        vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i) (hvs i)
    intro w n x hx
    obtain ⟨C, hC⟩ := hvj i n w.length
    refine ⟨|C|, 1, one_pos, fun t ht _ ↦ ?_⟩
    have h0 : 0 ≤ (t - B.tIn) ^ n := pow_nonneg (by linarith [ht.1]) n
    have hle : Analysis.cnormOn (Ring3D.halfPlane (7 * g.r₀ / 8)) w.length (fun y ↦
        vLayer Kop Pr p R Nprev χ₀ t y i) ≤
        ENNReal.ofReal (|C| * (t - B.tIn) ^ n) :=
      (hC t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) h0))
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hle w le_rfl x hx
  have h3 : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if B.tIn ≤ z.1 then vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i else 0)
      (Iic B.τ ×ˢ Ring3D.halfPlane (7 * g.r₀ / 8)) := fun i ↦
    layer_cut_jointSmooth_ring_s_unq_4_aux_extU B.tIn B.τ hab _ hU (fun z ↦
      vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i) (hvs i) (hvjet i)
  exact ⟨h1, h2, h3, h4⟩

/-- The ball of radius `3 r₀ / 4` lies in the half-plane `r > 0` of offsets from an admissible node.
-/
theorem timeRows_Xt_ring_s_unq_4_aux_ballHalfN (g : RingGeom) {xc : R2} (hxc : g.NodeOK xc) :
    Metric.ball (0 : R2) (3 * g.r₀ / 4) ⊆ halfPlaneN g xc := by
  intro x hx
  refine ((isOpen_halfPlaneN_and_mem_iff g xc).2 x).mpr ?_
  change -g.r₀ < (xc + x) 1
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h1 : |(xc + x) 1| ≤ ‖xc + x‖ := by
    have := PiLp.norm_apply_le (xc + x) 1
    simpa [Real.norm_eq_abs] using this
  have h2 : ‖xc + x‖ ≤ g.R₀ / 2 + 3 * g.r₀ / 4 := by
    have : ‖xc‖ ≤ g.R₀ / 2 := hxc
    linarith [norm_add_le xc x]
  have h3 := g.R₀_le
  have h4 := g.r₀_pos
  have := neg_abs_le ((xc + x) 1)
  linarith

/-- A time-row bound on the ball of radius 2 bounds the time derivatives of the jets at the node. -/
private theorem timeRows_Xt_ring_s_unq_4_aux_jetCut {a b : ℝ} (hab : a < b) (H H' : ℝ → R2 → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hH' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H' z.1 z.2) (Icc a b ×ˢ univ))
    (hagree : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, H' s x = H s x)
    (n p q k : ℕ) (hpq : p + q ≤ k) {t : ℝ} (ht : t ∈ Icc a b) {Lb : ℝ} (hLb : 0 ≤ Lb)
    (hrow : Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
      iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) ≤
      ENNReal.ofReal Lb) :
    |iteratedDerivWithin n (fun s ↦ Analysis.mixedPartial p q (H s) 0) (Icc a b) t| ≤ Lb := by
  have hb0 : Metric.ball (0 : R2) ρ ∈ 𝓝 (0 : R2) := Metric.ball_mem_nhds _ hρ
  have hjet : Set.EqOn (fun s ↦ Analysis.mixedPartial p q (H s) 0) (fun s ↦
      Analysis.mixedPartial p q (H' s) 0) (Icc a b) := by
    intro s hs
    change Analysis.mixedPartial p q (H s) 0 = Analysis.mixedPartial p q (H' s) 0
    unfold Analysis.mixedPartial
    exact pjw_s_pot_6_aux10_iter_congr_pt (Filter.mem_of_superset hb0 fun x hx ↦
        (hagree s hs x hx).symm) _
  rw [iteratedDerivWithin_congr hjet ht]
  unfold Analysis.mixedPartial
  rw [Layer.timeRows_Xt_aux_comm hab _ H' hH' n t ht 0]
  have hsl : (fun y ↦ iteratedDerivWithin n (fun s ↦ H' s y) (Icc a b) t) =ᶠ[𝓝 (0 : R2)]
      fun y ↦ iteratedDerivWithin n (fun s ↦ H s y) (Icc a b) t := by
    refine Filter.mem_of_superset hb0 fun y hy ↦ ?_
    change iteratedDerivWithin n (fun s ↦ H' s y) (Icc a b) t =
        iteratedDerivWithin n (fun s ↦ H s y) (Icc a b) t
    exact iteratedDerivWithin_congr (fun s hs ↦ hagree s hs y hy) ht
  rw [pjw_s_pot_6_aux10_iter_congr_pt hsl]
  exact Evolution.abs_iterPartial_le_of_cnormOn hLb hrow _ (by simp; omega) 0
      (Metric.mem_ball_self (by norm_num))

/-- The partial derivatives of the background velocity at the node are the entries of `D`. -/
private theorem timeRows_Xt_ring_s_unq_4_aux_D {g : RingGeom} (B : NodeBackground g)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)))
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (m c : Fin 2) : ∂[c] (fun y ↦ B.U t y m) 0 = (B.D t (e c)) m := by
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (3 * g.r₀ / 4) :=
    Metric.mem_ball_self (by have := g.r₀_pos; positivity)
  have hsl : ContDiffOn ℝ ∞ (B.U t) (Metric.ball (0 : R2) (3 * g.r₀ / 4)) :=
    hU.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
  have hd : DifferentiableAt ℝ (B.U t) 0 :=
    ((hsl.differentiableOn (by simp)) 0 h0).differentiableAt (Metric.isOpen_ball.mem_nhds h0)
  have hcomp : (fun y ↦ B.U t y m) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m) ∘ (B.U t) := rfl
  unfold PDE.partialDeriv Layer.Background.D
  rw [hcomp, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hd, ContinuousLinearMap.fderiv]
  rfl

/-- Time rows of the phase coefficients: each coefficient of degree `n` of the `j'`-th time
derivative of the polynomial phase is at most `rowG c j' L ^ j' L ^ (2 (n - 1)) MX`, and the whole
polynomial at most `rowG c j' L ^ ((M + 1) j') MX`. -/
theorem timeRows_Xt_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) ∧
      ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        (∀ ij : Analysis.Idx p.M, |iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t ij| ≤
            Layer.rowG c j' * L ^ j' * L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)) * MX) ∧
        ‖iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t‖ ≤
          Layer.rowG c j' * L ^ ((p.M + 1) * j') * MX := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hα₀0 : (0 : ℝ) ≤ 2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 := by positivity
  refine ⟨3 * (2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 + 1), by linarith, 0, ?_⟩
  intro p hpβ _ κ B R K Nprev hRH _ j L hBT MX hMX
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hMk : p.M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M]
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hUball : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)) :=
    hRH.wf.smoothU.mono (fun z hz ↦
      ⟨hz.1, timeRows_Xt_ring_s_unq_4_aux_ballHalfN g (hRH.wf.node_ok z.1 hz.1) hz.2⟩)
  obtain ⟨U', hU's, hJcut, hUagree⟩ := timeRows_Xt_ring_s_unq_4_aux_Ucut B hUball p.M
  have hUm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ U' z.1 z.2 m)
      (Icc B.tIn B.τ ×ˢ univ) := fun m ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn hU's).congr
      (fun z _ ↦ rfl)
  exact Layer.timeRows_Xt_of_jets hRH.wf.tIn_lt B.U R.Xt R.phase.solves
      (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)) (by rw [hMp])
    (fun m a b ↦ (Kit.truncJet_contDiffOn U' B.tIn B.τ hU's p.M m a b).2.congr fun s _ ↦ by
      show Analysis.truncJet p.M (B.U s) m a b = Analysis.truncJet p.M (U' s) m a b
      rw [hJcut s])
    (fun s hs m ↦ by simpa using congrArg (fun v : R2 ↦ v m) (hRH.wf.restU s hs))
    B.D (fun s hs m c ↦ timeRows_Xt_ring_s_unq_4_aux_D B hUball s hs m c) hBT.planar.smoothD j
          hL1 hBT.planar.dtD
    (fun m a b hr n hn t ht ↦
          timeRows_Xt_ring_s_unq_4_aux_jetCut hRH.wf.tIn_lt (fun s x ↦ B.U s x m)
      (fun s x ↦ U' s x m) (by have := g.r₀_pos; positivity : 0 < g.r₀ / 4) (hUm m)
      (fun s _ x hx ↦ by change U' s x m = B.U s x m; rw [hUagree s x hx]) n a b (a + b) le_rfl ht
          (by positivity)
      (hBT.planar.dtU n hn t ht m (a + b) (hr.trans hMk))) MX hMX

/-- The split form of the phase time rows, with the factor `(L + P²) ^ j' P ^ (n - 1) MX`. -/
theorem timeRows_Xt_split_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ, ∀ ij : Analysis.Idx p.M,
        |iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t ij| ≤
          Layer.rowG c j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) -
              1) * MX := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hα₀0 : (0 : ℝ) ≤ 2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 := by positivity
  refine ⟨3 * (2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 + 1), by linarith, 0, ?_⟩
  intro p hpβ _ κ B R K Nprev hRH hA j L hBT MX hMX
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hMk : p.M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M]
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hUball : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)) :=
    hRH.wf.smoothU.mono (fun z hz ↦
      ⟨hz.1, timeRows_Xt_ring_s_unq_4_aux_ballHalfN g (hRH.wf.node_ok z.1 hz.1) hz.2⟩)
  obtain ⟨U', hU's, hJcut, hUagree⟩ := timeRows_Xt_ring_s_unq_4_aux_Ucut B hUball p.M
  have hUm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ U' z.1 z.2 m)
      (Icc B.tIn B.τ ×ˢ univ) := fun m ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn hU's).congr
      (fun z _ ↦ rfl)
  exact Layer.timeRows_Xt_split_of_jets hRH.wf.tIn_lt B.U R.Xt R.phase.solves
      (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)) (by rw [hMp])
    (fun m a b ↦ (Kit.truncJet_contDiffOn U' B.tIn B.τ hU's p.M m a b).2.congr fun s _ ↦ by
      show Analysis.truncJet p.M (B.U s) m a b = Analysis.truncJet p.M (U' s) m a b
      rw [hJcut s])
    (fun s hs m ↦ by simpa using congrArg (fun v : R2 ↦ v m) (hRH.wf.restU s hs))
    B.D (fun s hs m c ↦ timeRows_Xt_ring_s_unq_4_aux_D B hUball s hs m c) hBT.planar.smoothD j
          K.P_one hL1 hBT.planar.dtD
    (fun m a b hr n hn t ht ↦
          timeRows_Xt_ring_s_unq_4_aux_jetCut hRH.wf.tIn_lt (fun s x ↦ B.U s x m)
      (fun s x ↦ U' s x m) (by have := g.r₀_pos; positivity : 0 < g.r₀ / 4) (hUm m)
      (fun s _ x hx ↦ by change U' s x m = B.U s x m; rw [hUagree s x hx]) n a b (a + b) le_rfl ht
          (by positivity)
      (hBT.planar.dtU' n hn t ht m (a + b) (hr.trans hMk))) MX hMX

/-- Node time rows of the phase: its time derivatives vanish at the node and are at most
`rowG c a (L + P²) ^ a MX |y|` on the ball of radius `2 γ* ℓ`. -/
theorem timeRows_X_node_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      Layer.CoefTimeRows (Icc B.tIn B.τ)
        (Metric.ball (0 : R2) (2 * p.gammaStar * p.ell)) R.X (jt + 1)
        (fun a k _ ↦ Layer.rowG c a * (L + K.P ^ 2) ^ a * K.P ^ (k - 1) * MX) ∧
      ∀ a ≤ jt + 1, ∀ s ∈ Icc B.tIn B.τ,
        (∀ y : R2, iteratedDerivWithin a (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) s =
            Analysis.Poly.eval (iteratedDerivWithin a R.Xt (Icc B.tIn B.τ) s) y) ∧
        iteratedDerivWithin a (fun s' ↦ R.X s' 0) (Icc B.tIn B.τ) s = 0 ∧
        ∀ y ∈ Metric.ball (0 : R2) (2 * p.gammaStar * p.ell),
          |iteratedDerivWithin a (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) s| ≤
            Layer.rowG c a * (L + K.P ^ 2) ^ a * MX * ‖y‖ := by
  obtain ⟨c, hc1, Nthr, hT⟩ := timeRows_Xt_split_ring g β Cg
  obtain ⟨c', _, Nthr', hT'⟩ := timeRows_Xt_ring g β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hC1 : (1 : ℝ) ≤ ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
  obtain ⟨Nabs, hNabs⟩ : ∃ Nabs : ℝ, ∀ N : ℝ, Nabs ≤ N → 0 < β → 2 * Real.log N ^ (2 * Cg) ≤
      N ^ (2 * β) := by
    by_cases hβ : 0 < β
    · obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 2 (2 * Cg) (2 * β) (by linarith)
      exact ⟨N₀, fun N hN _ ↦ hN₀ N hN⟩
    · exact ⟨0, fun N _ h ↦ absurd h hβ⟩
  refine ⟨c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6), one_le_mul_of_one_le_of_one_le hc1 hC1,
      max (max Nthr Nthr') Nabs, ?_⟩
  intro p hpβ hpN κ B R K Nprev hRH hA j L hBT MX hMX
  have hG := hRH.gauge
  have hpN1 : Nthr ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hpN2 : Nthr' ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hpN3 : Nabs ≤ p.N := (le_max_right _ _).trans hpN
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hrows := hT p hpβ hpN1 R K Nprev hRH hA j L hBT MX hMX
  have hXC : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    (hT' p hpβ hpN2 R K Nprev hRH hA j L hBT MX hMX).1
  have habs : 2 * Real.log p.N ^ (2 * Cg) ≤ p.N ^ (2 * p.β) := by
    rw [hpβ]; exact hNabs p.N hpN3 (hpβ ▸ p.β_pos)
  exact Layer.timeRows_X_node_of_rows hMp hRH.wf.tIn_lt R.Xt hXC (fun s hs ↦
      (hRH.phase s hs).hx.zero)
      p hG habs hc1 j
    (K.P_one.trans hBT.planar.P_le) hMX hrows

/-- Under the recipe hypotheses the polynomial phase has norm at most `gauge²` on the stage. -/
theorem Xt_le_gauge_ring (g : RingGeom) (Cg : ℝ) :
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → ∀ t ∈ Icc B.tIn B.τ, ‖R.Xt t‖ ≤ p.gauge Cg ^ 2 := by
  intro p κ B R K Nprev hH t ht
  set X := R.X t
  have hph := hH.phase t ht
  have hX : PhaseHypRing X p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hph.hx
  have hG := hH.gauge
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hγ : 0 < p.gammaStar := by linarith
  have hℓ' : 0 < p.gammaStar * p.ell := hph.ℓ'_pos
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := zero_le_one.trans hg1
  have hentry : ∀ ij : Analysis.Idx p.M,
      R.Xt t ij = Analysis.mixedPartial ij.val.1 ij.val.2 X 0 := by
    intro ij
    have h := congrFun (Analysis.D3_1_jet_eval p.M (R.Xt t)) ij
    rw [← h]; rfl
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing _ _ _ _ _ hX
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ij ↦ ?_
  rw [hentry, Real.norm_eq_abs]
  set a : ℕ := (ij.val.1 : ℕ)
  set b : ℕ := (ij.val.2 : ℕ)
  rcases Nat.lt_or_ge (a + b) 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos (a + b) with h0 | h1
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hX0 : X 0 = 0 := hX.zero
      rw [ha0, hb0]
      change |iteratedPartialDeriv [] X 0| ≤ _
      simp only [iteratedPartialDeriv_word, hX0, abs_zero]
      positivity
    · have hgs : ‖fderiv ℝ X 0‖ ≤ p.gammaStar := hX.grad_upper
      have hpd : ∀ i : Fin 2, |pd i X 0| ≤ p.gammaStar := by
        intro i
        calc |pd i X 0| = |fderiv ℝ X 0 (e i)| := rfl
          _ ≤ ‖fderiv ℝ X 0‖ * ‖(e i : R2)‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ p.gammaStar * 1 := by
            refine mul_le_mul hgs ?_ (norm_nonneg _) hγ.le
            simp [e]
          _ = p.gammaStar := mul_one _
      have hcase : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
      rcases hcase with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
      · rw [ha1, hb0]
        calc |Analysis.mixedPartial 1 0 X 0| = |pd 0 X 0| := rfl
          _ ≤ p.gammaStar := hpd 0
          _ ≤ p.gauge Cg ^ 2 := hG.gammaStar.trans (by nlinarith)
      · rw [ha0, hb1]
        calc |Analysis.mixedPartial 0 1 X 0| = |pd 1 X 0| := rfl
          _ ≤ p.gammaStar := hpd 1
          _ ≤ p.gauge Cg ^ 2 := hG.gammaStar.trans (by nlinarith)
  · have hj : a + b ≤ p.M + 2 := by have := ij.property; omega
    have hnl := hX.nonlin (a + b) hj
    set Y : R2 → ℝ := fun x ↦ X x - Analysis.taylorTrunc 1 X x with hYdef
    have hT1s : ContDiff ℝ ∞ (Analysis.taylorTrunc 1 X) := Layer.brace_split_aux_taylor 1 X
    have hsplit : Analysis.mixedPartial a b X 0 = Analysis.mixedPartial a b Y 0 := by
      have hXeq : X = fun x ↦ Y x + Analysis.taylorTrunc 1 X x := by funext x; simp [hYdef]
      have hYs : ContDiff ℝ ∞ Y := hXs.sub hT1s
      conv_lhs => rw [hXeq]
      unfold Analysis.mixedPartial
      rw [Analysis.iterPartial_add (hYs.of_le (by exact_mod_cast le_top))
          (hT1s.of_le (by exact_mod_cast le_top)) _ le_rfl]
      change iteratedPartialDeriv _ Y 0 + Analysis.mixedPartial a b (Analysis.taylorTrunc 1 X) 0 = _
      rw [Layer.Xt_le_gauge_aux_taylor1 X a b hge, add_zero]
    rw [hsplit]
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) :=
      Metric.mem_ball_self (by positivity)
    have hmax : max (2 - (a + b)) 0 = 0 := by omega
    rw [hmax, pow_zero, mul_one] at hnl
    have hb0 : 0 ≤ K.CX := K.CX_pos.le
    have hle := Evolution.abs_iterPartial_le_of_cnormOn hb0 hnl
        (List.replicate a 0 ++ List.replicate b 1) (by simp) 0 h0
    refine hle.trans ?_
    calc K.CX ≤ p.gauge Cg := hG.CX
      _ = p.gauge Cg * 1 := (mul_one _).symm
      _ ≤ p.gauge Cg * p.gauge Cg := mul_le_mul_of_nonneg_left hg1 hg0
      _ = p.gauge Cg ^ 2 := by ring

/-- Right side of a swirl time row: `C (log N) ^ C σ Ltot ^ n envScale λ ^ (m + n) N ^ a`. -/
@[expose] def trowRhsTh (p : Layer.LayerParams) (κ : ℝ) (B : NodeBackground g)
    (R : NodeRecipeKin κ p.M B) (C Ltot : ℝ)
    (j n m : ℕ) (t a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * Real.log p.N ^ C * B.sigma κ * Ltot ^ n * envScale p R j t *
    Layer.lamPow p (m + n) * p.N ^ a)

end Layer
end Ring
end EulerBlowup
