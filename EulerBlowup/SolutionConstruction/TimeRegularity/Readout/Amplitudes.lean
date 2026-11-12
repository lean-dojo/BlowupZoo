/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

import EulerBlowup.Geometry.Objects
import EulerBlowup.TowerData.State
import EulerBlowup.SolutionConstruction.ForceSum
public import EulerBlowup.SolutionConstruction.FanRing.Induction
import CAS.CEGA
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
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

/-!
# The thresholds and the amplitudes at the readout

The tower satisfies the thresholds `ThresholdsR` (`thresholdsR_of_tower`), using that the
background swirl `GamBar` is flat on the disc of radius `R₀/2`. We define the half wavelength shift
`xHalf` along the wave vector of layer `k + 1`, which has length at most `4.5 / N`. On stage `k`
the gradient amplitude `Agrad k` stays above `e^(-10⁻⁶) Aflat k`, the older gradient amplitudes sum
to at most `10⁻⁹ Agrad k` (`readout_two_points_ring_older_aux`), and the errors `epsJRing` of the
first layers are at most `10⁻⁸`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The background swirl `GamBar` is smooth and flat on the disc of radius `R₀/2`. -/
theorem thresholdsR_of_tower_aux_gamBar (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ)
    (hB : T.BaseOKRing Cg b) :
    ContDiff ℝ ∞ T.GamBar ∧ ∀ y : R2, ‖y‖ < g.R₀ / 2 → fderiv ℝ T.GamBar y = 0 := by
  have hG : T.GamBar = fun x ↦ b.Gbar0 * b.η ‖x‖ := by rw [hB.GamBar_eq]; rfl
  have hflat : ∀ y : R2, ‖y‖ < g.R₀ / 2 → T.GamBar =ᶠ[𝓝 y] fun _ ↦ b.Gbar0 := by
    intro y hy
    have hy' : y ∈ Metric.ball (0 : R2) (g.R₀ / 2) := by rwa [Metric.mem_ball, dist_zero_right]
    filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [hG]
    change b.Gbar0 * b.η ‖z‖ = b.Gbar0
    rw [b.η_one _ hz.le, mul_one]
  refine ⟨?_, fun y hy ↦ by rw [(hflat y hy).fderiv_eq]; simp⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < g.R₀ / 2
  · exact (contDiffAt_const (c := b.Gbar0)).congr_of_eventuallyEq (hflat x hx)
  · have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; linarith [g.R₀_pos]
    rw [hG]
    exact contDiffAt_const.mul ((b.η_smooth.contDiffAt).comp x (contDiffAt_norm ℝ hx0))

/-- The base cutoff `η` has zero derivative for `s ≤ R₀/2`. -/
private theorem thresholdsR_of_tower_aux_eta_deriv (bp : Tower.RingBaseParams g) (s : ℝ)
    (hs : s ≤ g.R₀ / 2) :
    deriv bp.η s = 0 := by
  have hd : DifferentiableAt ℝ bp.η s := (bp.η_smooth.differentiable (by simp)).differentiableAt
  have hU : UniqueDiffWithinAt ℝ (Iic (g.R₀ / 2)) s := (uniqueDiffOn_Iic _) s hs
  rw [← hd.derivWithin hU]
  have hc : EqOn bp.η (fun _ ↦ (1 : ℝ)) (Iic (g.R₀ / 2)) := fun u hu ↦ bp.η_one u hu
  rw [derivWithin_congr hc (hc hs)]; simp

/-- `GamBar` has zero derivative at every point of the closed disc of radius `R₀/2`. -/
private theorem thresholdsR_of_tower_aux_core (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ)
    (hB : T.BaseOKRing Cg b) (x : R2)
    (hx : ‖x‖ ≤ g.R₀ / 2) : HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) x := by
  obtain ⟨hcd, hint⟩ := thresholdsR_of_tower_aux_gamBar T Cg hB
  rcases lt_or_eq_of_le hx with hlt | heq
  · have h := (hcd.differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
    rwa [hint x hlt] at h
  · have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at heq; linarith [g.R₀_pos]
    have hG : T.GamBar = fun y ↦ b.Gbar0 * b.η ‖y‖ := by rw [hB.GamBar_eq]; rfl
    have hn : HasFDerivAt (fun y : R2 ↦ ‖y‖) (fderiv ℝ (fun y : R2 ↦ ‖y‖) x) x :=
      ((contDiffAt_norm ℝ (n := 1) hx0).differentiableAt one_ne_zero).hasFDerivAt
    have hη : HasDerivAt b.η 0 ‖x‖ := by
      have := ((b.η_smooth.differentiable (by simp)).differentiableAt (x := ‖x‖)).hasDerivAt
      rwa [thresholdsR_of_tower_aux_eta_deriv b ‖x‖ hx] at this
    have hcomp := (hη.hasFDerivAt.comp x hn).const_mul b.Gbar0
    rw [hG]
    exact hcomp.congr_fderiv (by ext v; simp)

/-- The tower satisfies the thresholds `ThresholdsR`, given the threshold inequalities on `NStar`,
the smooth base node, the burn in and the flatness of the layers at birth. -/
theorem thresholdsR_of_tower (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsize : ∀ β : ℝ, 0 < β → NthrSizeRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNkinR : ∀ (β : ℝ) (hβ : 0 < β), Layer.NthrKinRing g β (Cr β) (hCr0 β hβ).le ≤ NStar β)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (hcore0 : ∀ N : ℝ, NStar (1 / 80) ≤ N →
      N ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log N ^ (Cg (1 / 80)) ≤ b.ell0 / 4)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hnode0 : ContDiffOn ℝ ∞ (T.node 0) (Ici (T.pl.tIn 0) ∩ Iio T.pl.Tstar))
    (hburn : ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, T.pl.t m ≤ s → s < T.pl.Tstar →
      ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
        (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
          ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
        (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc)
    (hflat : ∀ k m : ℕ, 1 ≤ m → m ≤ k →
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m (T.pl.t (k + 1)))),
      T.IsKinOnRing m (T.pl.t (k + 1)) R →
        (∀ n' m' : ℕ, ∃ C : ℝ,
          ∀ t ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ,
          Analysis.cnorm m' (fun x ↦ Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t x) ≤
            ENNReal.ofReal (C * (t - (T.nbg m (T.pl.t (k + 1))).tIn) ^ n')) ∧
        (∀ n' m' : ℕ, ∃ C : ℝ,
          ∀ t ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ,
          Analysis.cnorm m' (fun x ↦ Layer.omegaPiecesR Pr (T.pl.P m) R (T.pl.N (m - 1)) t x) ≤
            ENNReal.ofReal (C * (t - (T.nbg m (T.pl.t (k + 1))).tIn) ^ n'))) :
    ThresholdsR NStar Cr Cg K hK χ₀ hχ b T := by
  refine
    { ndom := ⟨Kexp, hNdom⟩, nuni := hNuni, nreg := hNreg, cg := hCg, cr0 := hCr0, crle := hCrle,
       rateR := hNrateR, kinR := hNkinR,
      cutR := hNcutR, sizeR := hNsize, regR := hNregR, nring := ⟨thr4, Kc, hKc, hNring⟩, core :=
        ?_, core0 := ?_, xc := ?_, node := ?_,
      burn := hburn, flat := hflat }
  · intro u hu0 hu
    obtain ⟨-, hnear⟩ := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
    obtain ⟨-, hOK, -, -⟩ := hnear u ⟨hu0, hu⟩
    exact thresholdsR_of_tower_aux_core T Cg hT.base (T.xc u) hOK
  · have hβ1 : T.betaL 1 = 1 / 80 := hT.base.beta1
    have hN1 : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
    have hthr : NStar (1 / 80) ≤ T.pl.N 1 := by
      have h := hT.thresholds 1 le_rfl
      rw [show (T.pl.P 1).β = 1 / 80 from hT.base.beta1] at h
      exact h
    have hP : T.gaugeL Cg 1 = Real.log (T.pl.N 1) ^ (Cg (1 / 80)) := by
      simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, hN1, show (T.pl.P 1).β =
          1 / 80 from hT.base.beta1]
    rw [hβ1, hP]
    exact hcore0 _ hthr
  · intro x hx
    obtain ⟨n, hn⟩ := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT x hx
    have hsm : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (n + 1))) :=
      (hT.state (n + 1) (by omega)).1.xc_smooth
    refine (hsm x ⟨hx.1, hn.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨Iio (T.pl.t (n + 1)), isOpen_Iio, hn, ?_⟩
    rintro y ⟨hy1, hy2⟩; exact ⟨hy2.1, le_of_lt hy1⟩
  · intro m
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0; exact hnode0
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have htin0 : 0 ≤ T.pl.tIn m := by
      have hRm := (hT.state m hm).1
      change 0 ≤ T.pl.t (m - 1)
      rw [← hRm.t_zero]
      exact hRm.t_mono.monotoneOn (by simp) (by change m - 1 ≤ m; omega) (by omega)
    obtain ⟨n, hn⟩ := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT x
        ⟨htin0.trans hx1, hx2⟩
    set K' := max (n + 1) m
    have hKm : m ≤ K' := le_max_right _ _
    have hK1 : 1 ≤ K' := le_trans (show 1 ≤ m from hm) hKm
    have hRK := (hT.state (K' + 1) (by omega)).1
    have hxK : x < T.pl.t K' := lt_of_lt_of_le hn
      (hRK.t_mono.monotoneOn (show n + 1 ∈ {i | i ≤ K' + 1} by simp; omega) (show K' ∈
        {i | i ≤ K' + 1} by simp) (le_max_left _ _))
    have hI : T.pl.t K' ∈ T.pl.I K' :=
      ⟨le_rfl, hRK.t_mono.monotoneOn (show K' ∈ {i | i ≤ K' + 1} by simp) (show K' + 1 ∈
        {i | i ≤ K' + 1} by simp) (by omega)⟩
    obtain ⟨-, -, hst, -, -⟩ := hT.older K' hK1 (T.pl.t K') hI m hm hKm
    obtain ⟨Rb, -, -, Ks, hH2, -, -⟩ := hst
    have hnodeC : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) (T.pl.t K')) := by
      refine hH2.wf.smoothxc.congr fun τ hτ ↦ ?_
      have hτ' : T.pl.tIn m ≤ τ ∧ τ ≤ T.pl.t K' := hτ
      change T.node m τ = T.node m (max (min τ (T.pl.t K')) (T.pl.tIn m)) +
          (τ - max (min τ (T.pl.t K')) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) (T.pl.t K')) (max (min τ (T.pl.t K')) (T.pl.tIn m))
      rw [min_eq_left hτ'.2, max_eq_left hτ'.1]; simp
    refine (hnodeC x ⟨hx1, hxK.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨Iio (T.pl.t K'), isOpen_Iio, hxK, ?_⟩
    rintro y ⟨hy1, hy2, -⟩; exact ⟨hy2, le_of_lt hy1⟩

/-- The half wavelength shift `(π / |ξ|²) ξ` along the wave vector of layer `k + 1`. -/
@[expose] def xHalf (T : Tower.TowerData g κc Pr) (k : ℕ) (τ : ℝ) : R2 :=
  (Real.pi / ‖T.pl.xi (k + 1) τ‖ ^ 2) • T.pl.xi (k + 1) τ

/-- On stage `k` the gradient amplitude `Agrad k` stays above `e^(-10⁻⁶) Aflat k`. -/
theorem readout_two_points_ring_hold_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T.pl.Agrad k τ := by
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  have hW := hT.windows (k + 1) (by omega) (T.pl.t (k + 1)) ht' k (by omega)
  have hu : τ ∈ Icc (T.pl.tIn k) (T.pl.t (k + 1)) :=
    ⟨le_trans (hmono (show k - 1 ≤ k by omega)) hτ.1, hτ.2.le⟩
  have hg := (hW.grad τ hu hτ.1).1
  have hA : 0 < T.pl.Aflat k := hsf.A_pos k
  rwa [le_div_iff₀ hA] at hg

/-- A kinematic recipe on the ring has the ramp, growth and wave vector of the tower layer. -/
theorem readout_two_points_ring_ident_aux (T : Tower.TowerData g κc Pr) (m : ℕ)
    (hm : 1 ≤ m) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hKin : T.IsKinOnRing m τ' R)
    (t : ℝ) (ht : t ∈ Icc (T.pl.tIn m) τ') :
    Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)) = T.pl.ramp m ∧ R.growth t = T.pl.growth m t ∧
      R.xi (T.pl.P m).N t = T.pl.xi m t := by
  have hm0 : m ≠ 0 := by omega
  have hN : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have h0 : T.pl.tIn m ∈ Icc (T.pl.tIn m) τ' := ⟨le_rfl, ht.1.trans ht.2⟩
  have hR := hKin.Rtil_eq (T.pl.tIn m) h0 t ht
  refine ⟨rfl, ?_, ?_⟩
  · change R.Rhat t (T.pl.tIn m) (e 0) 0 = T.pl.Rhat m t (T.pl.tIn m) (e 0) 0
    rw [← hR]
    unfold Layer.NodeRecipeKin.Rtil
    simp [e]
  · have hX : Analysis.Poly.eval (R.Xt t) = T.pl.X m t := funext fun x ↦ hKin.X_eq t ht x
    have hxiN : R.xiN t = T.pl.xiN m t := by
      unfold Layer.NodeRecipeKin.xiN Layer.xiN
      rw [TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
      simp only [Tower.TowerData.xiN, ite_eq_right hm0]
    unfold Layer.NodeRecipeKin.xi Tower.TowerData.xi
    rw [hxiN, hN]

/-- `log N ≥ 6400`, `N ≥ 1` and `β log N ≥ 80` for every layer. -/
theorem readout_two_points_ring_logN_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    6400 ≤ Real.log (T.pl.P m).N ∧ 1 ≤ (T.pl.P m).N ∧ T.pl.N m = (T.pl.P m).N ∧
      80 ≤ (T.pl.P m).β * Real.log (T.pl.P m).N := by
  have hm0 : m ≠ 0 := by omega
  have hN : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hthr := hT.thresholds m hm
  rw [hN] at hthr
  have hβ := (T.pl.P m).β_pos
  have hβ' := (T.pl.P m).β_le
  have habs :=
    (Tower.nstar_spec _ Cg (T.pl.P m).β (T.pl.P m).N hβ (hCg _ hβ).le ((hNdom _ hβ).trans hthr)).2
  have h14 := habs.abs14
  have hlog80 : 0 ≤ Real.log (1 / (T.pl.P m).β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have h1 : 80 ≤ (T.pl.P m).β * Real.log (T.pl.P m).N := by linarith
  have hNpos : 0 < (T.pl.P m).N := Real.exp_pos _
  refine ⟨?_, ?_, hN, h1⟩
  · have h2 : 80 / (T.pl.P m).β ≤ Real.log (T.pl.P m).N := by rw [div_le_iff₀ hβ]; linarith
    have h3 : (6400 : ℝ) ≤ 80 / (T.pl.P m).β := by rw [le_div_iff₀ hβ]; nlinarith
    linarith
  · have h2 : 0 ≤ Real.log (T.pl.P m).N := by nlinarith
    exact (Real.log_nonneg_iff hNpos).mp h2

/-- The gradient amplitude of an older layer stays between `e^(-10⁻⁶) Aflat` and `e^0.123 Aflat`. -/
private theorem readout_two_points_ring_window_aux (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Icc (T.pl.t k) (T.pl.t (k + 1))) (m : ℕ) (hm : m ≤ k) :
    Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m ≤ T.pl.Agrad m τ ∧
    T.pl.Agrad m τ ≤ Real.exp 0.123 * T.pl.Aflat m := by
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  have hW := hT.windows (k + 1) (by omega) (T.pl.t (k + 1)) ht' m (by omega)
  have hu : τ ∈ Icc (T.pl.tIn m) (T.pl.t (k + 1)) :=
    ⟨le_trans (hmono (show m - 1 ≤ k by omega)) hτ.1, hτ.2⟩
  have hg := hW.grad τ hu (le_trans (hmono hm) hτ.1)
  have hA : 0 < T.pl.Aflat m := hsf.A_pos m
  rw [le_div_iff₀ hA, div_le_iff₀ hA] at hg
  exact ⟨hg.1, hg.2⟩

/-- The older flat amplitudes sum to at most `2·10⁻¹⁰ Aflat k`. -/
private theorem readout_two_points_ring_aflat_sum_aux (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl) (k : ℕ) :
    ∑ m ∈ Finset.range k, T.pl.Aflat m ≤ 2e-10 * T.pl.Aflat k := by
  have hstep : ∀ n, T.pl.Aflat n ≤ 1e-10 * T.pl.Aflat (n + 1) := by
    intro n
    have hρ := (hT.state (n + 1) (by omega)).1.S7_rho (n + 1) (by omega) le_rfl
    have hA : 0 < T.pl.Aflat n := hsf.A_pos n
    unfold Tower.TowerData.rho at hρ
    rw [Nat.add_sub_cancel, le_div_iff₀ hA] at hρ
    nlinarith
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    exact mul_nonneg (by norm_num) (hsf.A_pos 0).le
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := hstep k
    have hA := hsf.A_pos (k + 1)
    nlinarith

/-- The older gradient amplitudes sum to at most `10⁻⁹ Agrad k`. -/
theorem readout_two_points_ring_older_aux (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Icc (T.pl.t k) (T.pl.t (k + 1))) :
    ∑ m ∈ Finset.range k, T.pl.Agrad m τ ≤ 1e-9 * T.pl.Agrad k τ := by
  have hwin := readout_two_points_ring_window_aux NStar Cr Cg T hT hsf k τ hτ
  have h1 : ∑ m ∈ Finset.range k, T.pl.Agrad m τ ≤ Real.exp 0.123 * ∑ m ∈ Finset.range k,
      T.pl.Aflat m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ (hwin m (Finset.mem_range.1 hm).le).2
  have h2 := readout_two_points_ring_aflat_sum_aux NStar Cr Cg T hT hsf k
  have h3 := (hwin k le_rfl).1
  have he1 : Real.exp 0.123 ≤ 1.14 := by cega
  have he2 : Real.exp (1e-6) ≤ 1.001 := by cega
  have he3 : T.pl.Aflat k ≤ Real.exp (1e-6) * T.pl.Agrad k τ := by
    have hpos : 0 < Real.exp (1e-6 : ℝ) := Real.exp_pos _
    have : Real.exp (1e-6 : ℝ) * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) = T.pl.Aflat k := by cas
    nlinarith
  have hS : 0 ≤ ∑ m ∈ Finset.range k, T.pl.Aflat m := Finset.sum_nonneg fun m _ ↦ (hsf.A_pos m).le
  have hAg : 0 ≤ T.pl.Agrad k τ := by unfold Tower.TowerData.Agrad; positivity
  have c1 : ∑ m ∈ Finset.range k, T.pl.Agrad m τ ≤ 1.14 * (2e-10 * T.pl.Aflat k) :=
    h1.trans (mul_le_mul he1 h2 hS (by norm_num))
  have c2 : T.pl.Aflat k ≤ 1.001 * T.pl.Agrad k τ := he3.trans (mul_le_mul_of_nonneg_right he2 hAg)
  calc ∑ m ∈ Finset.range k, T.pl.Agrad m τ ≤ 1.14 * (2e-10 * T.pl.Aflat k) := c1
    _ ≤ 1.14 * (2e-10 * (1.001 * T.pl.Agrad k τ)) := by gcongr
    _ ≤ 1e-9 * T.pl.Agrad k τ := by nlinarith

/-- `N^(-β/2) ≤ 0.0064` and `2 Nn / N ≤ N^(-1/2)` for `Nn` up to the gauge, with the gauge at least
`1`. -/
private theorem readout_two_points_ring_layer_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    (T.pl.P m).N ^ (-((T.pl.P m).β / 2)) ≤ 0.0064 ∧
    (T.pl.P m).gauge (Cg (T.pl.P m).β) * (T.pl.P m).N ^ (-((T.pl.P m).β / 2)) ≤ 0.0064 ∧
    (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2 * (T.pl.P m).N ^ (-((T.pl.P m).β / 2)) ≤ 2e-3 ∧
    (∀ Nn : ℝ, 0 ≤ Nn → Nn ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) →
      2 * Nn * (T.pl.P m).N⁻¹ ≤ (T.pl.P m).N ^ (-(1 / 2 : ℝ))) ∧
    1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) := by
  obtain ⟨hlog, _, hN, _⟩ := readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT m hm
  have hβ := (T.pl.P m).β_pos
  have hNpos : 0 < (T.pl.P m).N := Real.exp_pos _
  have hthr := hT.thresholds m hm
  rw [hN] at hthr
  have habs :=
    (Tower.nstar_spec _ Cg (T.pl.P m).β (T.pl.P m).N hβ (hCg _ hβ).le ((hNdom _ hβ).trans hthr)).2
  have hgp : Tower.gaugeP (Cg (T.pl.P m).β) (T.pl.P m).N = (T.pl.P m).gauge (Cg (T.pl.P m).β) := rfl
  have hg1 : 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) := by
    rw [← hgp]; exact Real.one_le_rpow (by linarith) (hCg _ hβ).le
  have h12 := habs.abs12
  have h13 := habs.abs13
  rw [hgp] at h12 h13
  set X := (T.pl.P m).gauge (Cg (T.pl.P m).β) * (T.pl.P m).N ^ (-((T.pl.P m).β / 2))
  have hNβ : 0 ≤ (T.pl.P m).N ^ (-((T.pl.P m).β / 2)) := Real.rpow_nonneg hNpos.le _
  have hX0 : 0 ≤ X := mul_nonneg (by linarith) hNβ
  have h7 : (2.645 : ℝ) ≤ Real.sqrt 7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : 3 * 2.645 * X ≤ 3 * Real.sqrt 7 * X := by nlinarith
  have hXle : X ≤ 0.0064 := by linarith
  have hhalf : (T.pl.P m).N ^ (-((T.pl.P m).β / 2)) ≤ 0.0064 := by nlinarith
  exact ⟨hhalf, hXle, h13, habs.abs1, hg1⟩

/-- The errors `epsJRing` of the first `k + 2` layers are at most `10⁻⁸`. -/
theorem readout_two_points_ring_eps_aux (T : Tower.TowerData g κc Pr) (Cε : ℝ → ℝ) (k : ℕ)
    (habs : T.pl.Abs10Sched Cε (k + 2)) (hN1 : 1 ≤ (T.pl.P 1).N) :
      ∀ i ≤ k + 1, T.epsJRing Cε i ≤ 1e-8 := by
  intro i hi
  have hclause := habs.2
  have h2pow : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℝ) + 1)) ≤ 1 := fun j ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have h1 := hclause 1 (by omega)
    have hNdef : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; simp
    have hβ := (T.pl.P 1).β_pos
    have hβ' := (T.pl.P 1).β_le
    have hNpos : 0 < (T.pl.P 1).N := Real.exp_pos _
    unfold Tower.TowerData.epsJ at h1
    rw [ite_eq_right one_ne_zero, hNdef] at h1
    have hG0 : 0 ≤ T.pl.gaugeJ Cε 1 := by
      unfold Tower.TowerData.gaugeJ; rw [hNdef]
      exact Real.rpow_nonneg (Real.log_nonneg hN1) _
    have h1' : (T.pl.P 1).N ^ (-(3 * (T.pl.P 1).β / 2)) * T.pl.gaugeJ Cε 1 ≤ 1e-8 := by linarith
    have hgauge : T.gaugeL Cε 1 = T.pl.gaugeJ Cε 1 := by rfl
    change T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cε 1 ≤ 1e-8
    rw [hgauge, hNdef]
    unfold Tower.TowerData.betaL
    have hsplit : (T.pl.P 1).N ^ (-2 + 2 * (T.pl.P 1).β) =
        (T.pl.P 1).N ^ (-2 + 7 * (T.pl.P 1).β / 2) * (T.pl.P 1).N ^ (-(3 * (T.pl.P 1).β / 2)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hle1 : (T.pl.P 1).N ^ (-2 + 7 * (T.pl.P 1).β / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    rw [hsplit, mul_assoc]
    calc (T.pl.P 1).N ^ (-2 + 7 * (T.pl.P 1).β / 2) * ((T.pl.P 1).N ^
        (-(3 * (T.pl.P 1).β / 2)) * T.pl.gaugeJ Cε 1)
        ≤ 1 * 1e-8 :=
          mul_le_mul hle1 h1' (mul_nonneg (Real.rpow_nonneg hNpos.le _) hG0) (by norm_num)
      _ = 1e-8 := one_mul _
  · have hi0 : i ≠ 0 := by omega
    have h1 := hclause i (by omega)
    have hNdef : T.pl.N i = (T.pl.P i).N := by unfold Tower.TowerData.N; rw [ite_eq_right hi0]
    have heq : T.epsJRing Cε i = T.pl.epsJ Cε i := by
      unfold Tower.TowerData.epsJRing Tower.TowerData.epsJ Tower.TowerData.gaugeL
          Tower.TowerData.gaugeJ
          Layer.LayerParams.gauge
      rw [ite_eq_right hi0, ite_eq_right hi0, hNdef]
    rw [heq]
    have := h2pow i
    nlinarith

/-- The half wavelength shift has length `π / |ξ| ≤ 4.5 / N`, and the node and the shifted node lie
in the torus. -/
theorem readout_two_points_ring_torus_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    {pde : Tower.PDEIface g κc Pr} (K : (R2 → ℝ) → (R2 → R2))
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hpde : ∀ m s, pde.stagePDE T Cr m s → T.StagePDEAtRing Cr m s)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    (T.pl.P (k + 1)).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xi (k + 1) τ‖ ∧
    ‖xHalf T k τ‖ = Real.pi / ‖T.pl.xi (k + 1) τ‖ ∧
    ‖xHalf T k τ‖ ≤ 4.5 * (T.pl.P (k + 1)).N⁻¹ ∧ ‖T.node (k + 1) τ‖ ≤ g.R₀ / 2 ∧
    T.node (k + 1) τ + xHalf T k τ ∈ g.torus ∧ T.node (k + 1) τ ∈ g.torus ∧
    20 ≤ g.R₀ * (T.pl.P (k + 1)).N := by
  have hk1 : 1 ≤ k + 1 := by omega
  obtain ⟨hlog, hN1, hN, _⟩ :=
    readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT (k + 1) hk1
  have hβ := (T.pl.P (k + 1)).β_pos
  have hβ' := (T.pl.P (k + 1)).β_le
  have hNpos : 0 < (T.pl.P (k + 1)).N := Real.exp_pos _
  have hR0 := g.R₀_pos
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) ht' (k + 1) hk1 le_rfl
  obtain ⟨R, hKin, -, K4, hRH, -⟩ := hpde _ _ hst
  have hera : τ ∈ Icc (T.pl.tIn (k + 1)) (T.pl.t (k + 1)) := by
    refine ⟨?_, hτ.2.le⟩
    change T.pl.t (k + 1 - 1) ≤ τ
    rw [Nat.add_sub_cancel]; exact hτ.1
  have hnode : ‖T.node (k + 1) τ‖ ≤ g.R₀ / 2 := by
    have h := hRH.wf.node_ok τ hera
    have heq : (T.nbg (k + 1) (T.pl.t (k + 1))).xc τ = T.node (k + 1) τ := by
      simp only [Tower.TowerData.nbg, min_eq_left hτ.2.le, max_eq_left hera.1,
          sub_self, zero_smul, add_zero]
    rw [heq] at h
    exact h
  have hstr := (hRH.stretch τ hera).1
  obtain ⟨-, -, hxi⟩ := readout_two_points_ring_ident_aux T (k + 1) hk1
      (T.pl.t (k + 1)) R hKin τ hera
  have hξ : (T.pl.P (k + 1)).N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xi (k + 1) τ‖ := by
    rw [← hxi]; unfold Layer.NodeRecipeKin.xi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_left hstr hNpos.le
  have hs : (0.7 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  have hξpos : 0 < ‖T.pl.xi (k + 1) τ‖ := lt_of_lt_of_le (by positivity) hξ
  have hthr := hT.thresholds (k + 1) hk1
  rw [hN] at hthr
  have habs :=
    (Tower.nstarRing_spec thr4 Cg Kc (T.pl.P (k + 1)).β (T.pl.P (k + 1)).N hβ hβ' (hCg _ hβ)
    ((hNring _ hβ hβ').trans hthr)).2
  have hgauge : 1 ≤ Tower.gaugeP (Cg (T.pl.P (k + 1)).β) (T.pl.P (k + 1)).N :=
    Real.one_le_rpow (by linarith) (hCg _ hβ).le
  have hell : Tower.ell0Ring Kc.R₀ (Tower.gaugeP (Cg (T.pl.P (k + 1)).β) (T.pl.P (k + 1)).N) ≤
      g.R₀ / 2 := by
    unfold Tower.ell0Ring; rw [hKc.2]; exact min_le_left _ _
  have h2β : (T.pl.P (k + 1)).N ^ (-(2 * (T.pl.P (k + 1)).β)) ≤ g.R₀ / 20 := by
    have h1 := habs.abs0R.trans hell
    unfold Tower.gammaStarGauge at h1
    have hpow : 0 ≤ (T.pl.P (k + 1)).N ^ (-(2 * (T.pl.P (k + 1)).β)) := by positivity
    nlinarith
  have hinv : (T.pl.P (k + 1)).N ^ (-(1 : ℝ)) ≤ (T.pl.P (k + 1)).N ^ (-(2 * (T.pl.P (k + 1)).β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h20 : 20 ≤ g.R₀ * (T.pl.P (k + 1)).N := by
    have h3 : (T.pl.P (k + 1)).N⁻¹ ≤ g.R₀ / 20 := by rw [← Real.rpow_neg_one]; exact hinv.trans h2β
    have h4 := mul_le_mul_of_nonneg_left h3 hNpos.le
    rw [mul_inv_cancel₀ hNpos.ne'] at h4
    linarith
  have hxt : ‖xHalf T k τ‖ = Real.pi / ‖T.pl.xi (k + 1) τ‖ := by
    unfold xHalf
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hxt45 : ‖xHalf T k τ‖ ≤ 4.5 * (T.pl.P (k + 1)).N⁻¹ := by
    rw [hxt, div_le_iff₀ hξpos]
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have hNinv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (T.pl.P (k + 1)).N⁻¹ * ‖T.pl.xi (k + 1) τ‖ := by
      have := mul_le_mul_of_nonneg_left hξ (inv_nonneg.2 hNpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at this
    have : 0 ≤ (T.pl.P (k + 1)).N⁻¹ := inv_nonneg.2 hNpos.le
    nlinarith
  have hxt' : ‖xHalf T k τ‖ ≤ g.R₀ / 4 := by
    refine hxt45.trans ?_
    have h3 : (T.pl.P (k + 1)).N⁻¹ ≤ g.R₀ / 20 := by rw [← Real.rpow_neg_one]; exact hinv.trans h2β
    linarith
  refine ⟨hξ, hxt, hxt45, hnode, ?_, ?_, h20⟩
  · change T.node (k + 1) τ + xHalf T k τ ∈ Metric.closedBall (0 : R2) g.R₀
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith)
  · change T.node (k + 1) τ ∈ Metric.closedBall (0 : R2) g.R₀
    rw [Metric.mem_closedBall, dist_zero_right]; linarith

/-- The background swirl of the newest node is smooth near `0` and its gradient moves by at most
`2·10⁻⁴ A` within distance `4.5 / N`. -/
theorem readout_two_points_ring_shift_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    {pde : Tower.PDEIface g κc Pr} (K : (R2 → ℝ) → (R2 → R2))
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hpde : ∀ m s, pde.stagePDE T Cr m s → T.StagePDEAtRing Cr m s)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1)))
    (A : ℝ) (hA : 0.69 ≤ A * (T.pl.P (k + 1)).gauge (Cg (T.pl.P (k + 1)).β)) :
    let Th : R2 → ℝ := (T.nbg (k + 1) (T.pl.t (k + 1))).Th τ
    ContDiffOn ℝ ∞ Th (Metric.ball (0 : R2) 2) ∧
    ∀ z : R2, ‖z‖ ≤ 4.5 * (T.pl.P (k + 1)).N⁻¹ →
    ∀ i : Fin 2, |pd i Th z - pd i Th 0| ≤ 2e-4 * A := by
  intro Th
  have hk1 : 1 ≤ k + 1 := by omega
  obtain ⟨hlog, hN1, _, _⟩ :=
    readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT (k + 1) hk1
  obtain ⟨-, hX, h13, habs1, hg1⟩ :=
    readout_two_points_ring_layer_aux NStar Cr Cg Kexp hNdom hCg T hT (k + 1) hk1
  have hβ := (T.pl.P (k + 1)).β_pos
  have hβ' := (T.pl.P (k + 1)).β_le
  have hNpos : 0 < (T.pl.P (k + 1)).N := Real.exp_pos _
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) ht' (k + 1) hk1 le_rfl
  obtain ⟨R, _, -, K4, hRH, -⟩ := hpde _ _ hst
  have hera : τ ∈ Icc (T.pl.tIn (k + 1)) (T.pl.t (k + 1)) := by
    refine ⟨?_, hτ.2.le⟩
    change T.pl.t (k + 1 - 1) ≤ τ
    rw [Nat.add_sub_cancel]; exact hτ.1
  set P := (T.pl.P (k + 1)).gauge (Cg (T.pl.P (k + 1)).β)
  have hP0 : 0 ≤ P := by linarith
  have hPrg : (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) ≤ P := by
    change Real.log (T.pl.P (k + 1)).N ^ Cr (T.pl.P (k + 1)).β ≤
        Real.log (T.pl.P (k + 1)).N ^ Cg (T.pl.P (k + 1)).β
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hCrle _ hβ hβ')
  have hKP : K4.P ≤ P := hRH.gauge.P.trans hPrg
  have hnode := hRH.wf.node_ok τ hera
  have hU : ∀ y ∈ Metric.ball (0 : R2) 2, y ∈
      Layer.halfPlaneN g ((T.nbg (k + 1) (T.pl.t (k + 1))).xc τ) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 : |((T.nbg (k + 1) (T.pl.t (k + 1))).xc τ) 1| ≤
        ‖(T.nbg (k + 1) (T.pl.t (k + 1))).xc τ‖ :=
      abs_apply_le_norm _ 1
    have h2 : |y 1| ≤ ‖y‖ := abs_apply_le_norm y 1
    have h3 : ‖(T.nbg (k + 1) (T.pl.t (k + 1))).xc τ‖ ≤ g.R₀ / 2 := hnode
    have h4 := g.R₀_le; have h5 := g.one_le_R₀
    change 0 < g.r₀ + ((T.nbg (k + 1) (T.pl.t (k + 1))).xc τ + y) 1
    have : ((T.nbg (k + 1) (T.pl.t (k + 1))).xc τ + y) 1 =
        ((T.nbg (k + 1) (T.pl.t (k + 1))).xc τ) 1 + y 1 := by simp
    rw [this]
    linarith [(abs_le.mp (h1.trans h3)).1, (abs_le.mp h2).1]
  have hThs : ContDiffOn ℝ ∞ Th (Metric.ball (0 : R2) 2) :=
    hRH.wf.smoothTh.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨hera, hU y hy⟩)
  have hpd_s : ∀ i : Fin 2, ContDiffOn ℝ ∞ (pd i Th) (Metric.ball (0 : R2) 2) := fun i ↦
    (hThs.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hpd_d : ∀ i : Fin 2, ∀ x ∈ Metric.ball (0 : R2) 2, DifferentiableAt ℝ (pd i Th) x :=
    fun i x hx ↦
    ((hpd_s i).differentiableOn (by simp) x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hM : Analysis.cnormOn (Metric.ball (0 : R2) 2) 2 Th ≤ ENNReal.ofReal (P ^ 3) := by
    have h := hRH.taylorTh τ hera 2 (by omega)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change K4.P ^ 3 ≤ P ^ 3
    by_cases hK0 : 0 ≤ K4.P
    · exact pow_le_pow_left₀ hK0 hKP 3
    · push Not at hK0
      have : K4.P ^ 3 ≤ 0 := by
        have : K4.P ^ 3 = K4.P * K4.P ^ 2 := by ring
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hK0.le (sq_nonneg _)
      linarith [pow_nonneg hP0 3]
  have hsecond : ∀ i j : Fin 2, ∀ x ∈ Metric.ball (0 : R2) 2, |pd j (pd i Th) x| ≤ P ^ 3 := by
    intro i j x hx
    have := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (pow_nonneg hP0 3) hM
        [j, i] (by simp) x hx
    have hrw : iteratedPartialDeriv [j, i] Th x = pd j (pd i Th) x := rfl
    rwa [hrw] at this
  have hgradbd : ∀ i : Fin 2, ∀ x ∈ Metric.ball (0 : R2) 2, ‖fderiv ℝ (pd i Th) x‖ ≤ 2 * P ^ 3 := by
    intro i x hx
    refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
    have h0 := hsecond i 0 x hx
    have h1 := hsecond i 1 x hx
    unfold pd at h0 h1 ⊢
    linarith
  have hNbig : (1000 : ℝ) ≤ (T.pl.P (k + 1)).N := by
    have := Real.add_one_le_exp (Real.log (T.pl.P (k + 1)).N)
    rw [Real.exp_log hNpos] at this; linarith
  have h0_ball : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self two_pos
  have hfull_le : (T.pl.P (k + 1)).N ^ (-(1 / 2 : ℝ)) ≤
      (T.pl.P (k + 1)).N ^ (-(T.pl.P (k + 1)).β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hNh0 : 0 ≤ (T.pl.P (k + 1)).N ^ (-((T.pl.P (k + 1)).β / 2)) := Real.rpow_nonneg hNpos.le _
  have hsqβ : (T.pl.P (k + 1)).N ^ (-(T.pl.P (k + 1)).β) =
      (T.pl.P (k + 1)).N ^ (-((T.pl.P (k + 1)).β / 2)) * (T.pl.P (k + 1)).N ^
        (-((T.pl.P (k + 1)).β / 2)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hP4 : P ^ 4 * (T.pl.P (k + 1)).N⁻¹ ≤ 6.4e-6 := by
    have h1 : P ^ 4 * (T.pl.P (k + 1)).N⁻¹ = (2 * P * (T.pl.P (k + 1)).N⁻¹) * (P ^ 3 / 2) := by ring
    have h2 : (2 * P * (T.pl.P (k + 1)).N⁻¹) * (P ^ 3 / 2) ≤
        (T.pl.P (k + 1)).N ^ (-(T.pl.P (k + 1)).β) * (P ^ 3 / 2) :=
      mul_le_mul_of_nonneg_right ((habs1 P hP0 le_rfl).trans hfull_le) (by positivity)
    have h3 : (T.pl.P (k + 1)).N ^ (-(T.pl.P (k + 1)).β) * (P ^ 3 / 2) =
        ((P ^ 2 * (T.pl.P (k + 1)).N ^ (-((T.pl.P (k + 1)).β / 2))) *
          (P * (T.pl.P (k + 1)).N ^ (-((T.pl.P (k + 1)).β / 2)))) / 2 := by grind
    have h4 : (P ^ 2 * (T.pl.P (k + 1)).N ^ (-((T.pl.P (k + 1)).β / 2))) *
        (P * (T.pl.P (k + 1)).N ^ (-((T.pl.P (k + 1)).β / 2))) ≤ 2e-3 * 0.0064 :=
      mul_le_mul h13 hX (mul_nonneg hP0 hNh0) (by norm_num)
    rw [h1]
    refine h2.trans ?_
    rw [h3]
    linarith
  refine ⟨hThs, fun z hz i ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : R2) 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    have : (T.pl.P (k + 1)).N⁻¹ ≤ 1 / 1000 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hNpos (by norm_num)]; linarith
    linarith
  have hmv : |pd i Th z - pd i Th 0| ≤ 2 * P ^ 3 * ‖z‖ := by
    have := (convex_ball (0 : R2) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ hpd_d i x hx) (fun x hx ↦ hgradbd i x hx) h0_ball hz_ball
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this
  refine hmv.trans ?_
  have hPpos : 0 < P := by linarith
  have h1 : 2 * P ^ 3 * ‖z‖ ≤ 9 * (P ^ 4 * (T.pl.P (k + 1)).N⁻¹) / P := by
    rw [le_div_iff₀ hPpos]
    have hP4nn : 0 ≤ 2 * P ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left hz hP4nn
    nlinarith [this]
  have h2 : 9 * (P ^ 4 * (T.pl.P (k + 1)).N⁻¹) / P ≤ 9 * 6.4e-6 / P := by gcongr
  have h3 : 9 * 6.4e-6 / P ≤ 2e-4 * A := by
    rw [div_le_iff₀ hPpos]; nlinarith
  linarith

/-- The base amplitude facts and `0.99 A0 ≤ Agrad k`, `0.69 ≤ Agrad k P` on stage `k`. -/
theorem readout_two_points_ring_AkP_aux (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} (K : (R2 → ℝ) → (R2 → R2))
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hpde : ∀ m s, pde.stagePDE T Cr m s → T.StagePDEAtRing Cr m s)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    0 < T.pl.base.A0 ∧ 0 < T.pl.base.N0 ∧ T.pl.Aflat 0 = T.pl.base.A0 ∧ κc * T.pl.base.A0 = 1e5 ∧
    0.99 * T.pl.base.A0 ≤ T.pl.Agrad k τ ∧
    0.69 ≤ T.pl.Agrad k τ * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hκ : 0 < κc := hT.kpos
  have hnorm : κc * T.pl.base.A0 = 1e5 := hT.base.normalisation
  have hA0pos : 0 < T.pl.base.A0 := by nlinarith
  have hN0pos : 0 < T.pl.base.N0 := by
    have h1 := hT.base.N0_ge
    rw [hnorm] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad
    have hΘ : T.pl.Theta 0 (T.pl.t 0) = T.pl.base.Theta0 := by unfold Tower.TowerData.Theta; simp
    have hξ0 : ‖T.pl.xi 0 (T.pl.t 0)‖ = |T.pl.base.N0| := by
      have hf : ‖frameE2 (T.pl.ψ (T.pl.t 0))‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [frameE2, Real.norm_eq_abs, sq_abs]
        simp [e, Real.sin_sq_add_cos_sq]
      simp only [Tower.TowerData.xi, Tower.TowerData.xiN, Tower.TowerData.N, ite_true, norm_smul,
          Real.norm_eq_abs, hf,
        mul_one]
    rw [hΘ, hξ0, Tower.BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hN0pos, abs_of_pos hA0pos,
      div_mul_cancel₀ _ hN0pos.ne']
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) ht' (k + 1) hk1 le_rfl
  obtain ⟨R, _, -, K4, hRH, -⟩ := hpde _ _ hst
  have hκP : κc ≤ (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) := hRH.gauge.kappa.2.1
  have hstep : ∀ n, T.pl.Aflat n ≤ T.pl.Aflat (n + 1) := by
    intro n
    have hρ := (hT.state (n + 1) (by omega)).1.S7_rho (n + 1) (by omega) le_rfl
    have hA : 0 < T.pl.Aflat n := hsf.A_pos n
    have hA' : 0 < T.pl.Aflat (n + 1) := hsf.A_pos (n + 1)
    unfold Tower.TowerData.rho at hρ
    rw [Nat.add_sub_cancel, le_div_iff₀ hA] at hρ
    nlinarith
  have hchain : ∀ n, T.pl.Aflat 0 ≤ T.pl.Aflat n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hstep n)
  have hAw := readout_two_points_ring_hold_aux NStar Cr Cg T hT hsf k τ hτ
  have he : (0.99 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
  have h1 : 0.99 * T.pl.base.A0 ≤ T.pl.Agrad k τ := by
    rw [← hA0]
    calc 0.99 * T.pl.Aflat 0 ≤ Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k :=
          mul_le_mul he (hchain k) (hsf.A_pos 0).le (Real.exp_pos _).le
      _ ≤ T.pl.Agrad k τ := hAw
  refine ⟨hA0pos, hN0pos, hA0, hnorm, h1, ?_⟩
  have hAP : 1e5 ≤ T.pl.base.A0 * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) :=
    calc (1e5 : ℝ) = T.pl.base.A0 * κc := by rw [← hnorm, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hκP hA0pos.le
  have hP0 : 0 ≤ (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) := by linarith
  calc (0.69 : ℝ) ≤ 0.99 * 1e5 := by norm_num
    _ ≤ 0.99 * (T.pl.base.A0 * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β)) :=
        mul_le_mul_of_nonneg_left hAP (by norm_num)
    _ = (0.99 * T.pl.base.A0) * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP0

end SolutionConstruction
end Ring
end EulerBlowup
