/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Evolution.TowerTimeSmooth
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.SolutionConstruction.FanRing.Thresholds
import CAS.CEGA

/-!
# Layer time rows and the fan bounds

We define the time rows `LayerTimeRowsRing` of a layer seen from its node, the gauge scales
`RndGrow`, `LvPin`, `LvGrow`, `SndN` and `SndNGrow`, the gauge-structured layer stack
`LayersStructGaugeRing` and the fan bounds `FanBoundsR` of the tower. With them come the node
velocity rows (`LayersStructGaugeRing.nodeVel_rows`), the rows of the centre weights `cwt`
(`cwt_rows_ring`) and two-sided bounds on the slow rates `varpiS` (`varpiS_ge_ring`,
`varpiS_le_N_ring`). The kinematic facts of the fan bridge (`fanBridge_kin_facts`) and weighted
rows of the base swirl gradient error on a stage window
(`fanBridge_errG_base_rows_s_cyl_8_aux_stage`) follow.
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The time rate constants of layer `m`, from `Layer.nthrRatesRing_spec` at its `β`. -/
@[expose] def CfR (Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (m : ℕ) : ℕ → ℝ :=
  Classical.choose (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P m).β (max (Cg (T.pl.P m).β) 0)
    (le_max_right _ _) χ₀ hχ)

/-- The swirl gradient of layer `m` at its node. -/
@[expose] def nodeG (T : Tower.TowerData g κc Pr) (m : ℕ) (τ : ℝ) : R2 :=
  (pd 0 (T.pl.θL m τ) (T.nodeRel m τ)) • e 0 + (pd 1 (T.pl.θL m τ) (T.nodeRel m τ)) • e 1

/-- The velocity gradient of layer `m` at its node. -/
@[expose] def nodeD (T : Tower.TowerData g κc Pr) (m : ℕ) (τ : ℝ) : R2 →L[ℝ] R2 :=
  fderiv ℝ (T.pl.uL m τ) (T.nodeRel m τ)

/-- The time rows of layer `m` up to order `j`: `C^k` bounds on the time derivatives of its swirl,
vorticity and velocity seen from its node, crude and sharp bounds on its node gradients and their
errors, and rows of its weighted velocity at the centre. -/
structure LayerTimeRowsRing (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (j m : ℕ)
    (L Ls Ls' Lv Lv' : ℝ) : Prop where
  /-- Time rows of the layer swirl seen from the node. -/
  fieldTh : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
      if T.pl.tIn m ≤ τ then T.pl.θL m τ (T.nodeRel m τ + y) else 0) t) ≤
      ENNReal.ofReal (CfR Cr K hK χ₀ hχ T m (j' + k) * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
        (j' + k) * L ^ j' *
        (T.pl.P m).thetaPark * T.pl.N m ^ ((j' + k : ℕ) : ℝ))
  /-- Time rows of the layer vorticity seen from the node. -/
  fieldOm : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
      if T.pl.tIn m ≤ τ then T.pl.omL m τ (T.nodeRel m τ + y) else 0) t) ≤
      ENNReal.ofReal (CfR Cr K hK χ₀ hχ T m (j' + k) * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
        (j' + k) * L ^ j' *
        T.pl.nu m * (T.pl.P m).thetaPark * T.pl.N m ^ ((j' + k : ℕ) : ℝ))
  /-- Time rows of the layer velocity seen from the node. -/
  fieldV : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t → ∀ i : Fin 2,
    Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn m ≤ τ then T.pl.uL m τ (T.nodeRel m τ + y) i else 0) t) ≤
      ENNReal.ofReal (CfR Cr K hK χ₀ hχ T m (j' + k) * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
        (j' + k) * L ^ j' *
        T.pl.nu m * (T.pl.P m).thetaPark * T.pl.N m ^ ((j' + k : ℕ) : ℝ))
  /-- Crude bounds on the time derivatives of the node and site gradients. -/
  siteCrude : ∀ j' ≤ j + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
    ‖iteratedDerivWithin j' (nodeG T m) (Ici 0) t‖ ≤ C ∧
    ‖iteratedDerivWithin j' (nodeD T m) (Ici 0) t‖ ≤ C ∧
    ‖iteratedDerivWithin j' (SolutionConstruction.Reg.siteG T.pl m) (Ici 0) t‖ ≤ C ∧
    ‖iteratedDerivWithin j' (SolutionConstruction.Reg.siteD T.pl m) (Ici 0) t‖ ≤ C
  /-- Rows `Ls^j' N^(-13β/8) A_grad` of the node swirl gradient error after the manoeuvre start. -/
  siteG : j ≤ (T.pl.P m).m0 → ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.manStart (m + 1) ≤ t →
    ‖iteratedDerivWithin j' (fun s ↦ nodeG T m s - T.pl.Theta m s • T.pl.xi m s) (Ici 0) t‖ ≤
      Ls ^ j' * (T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) * T.pl.Agrad m t)
  /-- Rows `Ls^j' N^(-13β/8) ν |Theta|` of the node velocity gradient error. -/
  siteD : j ≤ (T.pl.P m).m0 → ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.manStart (m + 1) ≤ t →
    ‖iteratedDerivWithin j' (fun s ↦
      nodeD T m s - (T.conjFactor m s * T.pl.Omega m s) • Layer.shearCLM (T.pl.xi m s)) (Ici 0) t‖ ≤
      Ls ^ j' * (T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|))
  /-- Rows `Ls^j' N^(-29β/8) ν |Theta|` of the node cross strain. -/
  cross : j ≤ (T.pl.P m).m0 → ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.manStart (m + 1) ≤ t →
    |iteratedDerivWithin j'
        (fun s ↦ inner ℝ (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)
          ((nodeD T m s) (perp (‖T.pl.xi m s‖⁻¹ • T.pl.xi m s)))) (Ici 0) t| ≤
      Ls ^ j' * (T.pl.N m ^ (-(29 / 8 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t|))
  /-- Rows of the weighted layer velocity at the centre, `Ls^j' Lv` after `t_m` and `Ls'^(j'+1) Lv'`
  before. -/
  nodeVel : j ≤ (T.pl.P m).m0 → ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
    (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
        (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
    (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
        Ls' ^ (j' + 1) * Lv')
  /-- Crude bounds on the time derivatives of the weighted layer velocity at the centre. -/
  nodeVelCrude : ∀ j' ≤ j + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
    ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C

/-- The growing row scale `Rnd N^(3β/4)`. -/
@[expose] noncomputable def RndGrow (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (n m : ℕ) : ℝ :=
  Rnd Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)

/-- The pinned size `σ_flat N^(-2+7β/4) P` of a layer velocity at the centre. -/
@[expose] noncomputable def LvPin (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (m : ℕ) : ℝ :=
  T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m

/-- The growing size `N^(-2+2β) P²` of a layer velocity at the centre. -/
@[expose] noncomputable def LvGrow (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (m : ℕ) : ℝ :=
  T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2

/-- The scale `σ_flat² N^(-1+11β/16)`. -/
@[expose] noncomputable def SndN (T : Tower.TowerData g κc Pr) (m : ℕ) : ℝ :=
  T.pl.sigmaFlat m ^ 2 * T.pl.N m ^ (-1 + 11 / 16 * (T.pl.P m).β)

/-- The scale `N^(-1+23β/16) P²`. -/
@[expose] noncomputable def SndNGrow (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (m : ℕ) : ℝ :=
  T.pl.N m ^ (-1 + 23 / 16 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2

/-- Every layer of the tower has time rows `LayerTimeRowsRing` of order `j` with constants
controlled by one `Kc` times the gauge scales `envU`, `RndGrow`, `LvPin`, `LvGrow`. -/
@[expose] def LayersStructGaugeRing (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (j : ℕ) : Prop :=
  ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ m, 1 ≤ m → ∃ L Ls Ls' Lv Lv' : ℝ,
    SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧
    0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
    L ≤ Kc * envU Cg T j m ∧
    Ls ≤ Kc * (envU Cg T j m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
    Ls' ≤ Kc * RndGrow Cg T j m ∧
    Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
    LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j m L Ls Ls' Lv Lv'

/-- The node velocity rows carried by a gauge-structured layer stack, read at orders up to
`a₁ ≤ n + 1`. -/
theorem LayersStructGaugeRing.nodeVel_rows {Cr Cg : ℝ → ℝ} {K : (R2 → ℝ) → R2 → R2}
    {hK : Ring3D.KaxiFacts g.r₀ K}
    {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀} {T : Tower.TowerData g κc Pr} {n a₁ : ℕ}
    (h : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (ha₁ : a₁ ≤ n + 1) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ m, 1 ≤ m → ∃ Ls Ls' Lv Lv' : ℝ, 0 ≤ Ls ∧ 0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
      Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      (n ≤ (T.pl.P m).m0 → ∀ j' ≤ a₁, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
          (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
        (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
          Ls' ^ (j' + 1) * Lv')) ∧
      (∀ j' ≤ a₁, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C) := by
  obtain ⟨Kc, hKc, h⟩ := h
  refine ⟨Kc, hKc, fun m hm ↦ ?_⟩
  obtain ⟨L, Ls, Ls', Lv, Lv', -, h1, h2, h3, h4, -, h5, h6, h7, h8, hR⟩ := h m hm
  exact ⟨Ls, Ls', Lv, Lv', h1, h2, h3, h4, h5, h6, h7, h8, fun hn j' hj' ↦
      hR.nodeVel hn j' (hj'.trans ha₁),
    fun j' hj' ↦ hR.nodeVelCrude j' (hj'.trans ha₁)⟩

/-- The centre weight of layer `m` is 1 after its stage time. -/
theorem cwt_old_eq_one_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∀ m, 1 ≤ m → ∀ u, T.pl.t m ≤ u → u < T.pl.Tstar → T.cwt m u = 1 := by
  intro m hm u htu _huT
  have hS := hT.state m hm
  have hpark : (37 / 20 : ℝ) ≤ T.pl.slow (m - 1) (T.pl.t m) := hS.1.S9_slowPark m hm le_rfl
  have hψ : 0 < T.pl.psi0 m := ((Tower.schedule_sizes_ring _ T Cg m hS).1 m hm le_rfl).1
  have hm1 : m - 1 + 1 = m := by omega
  have hϖ : 0 ≤ T.pl.varpiS (m - 1) := by
    unfold Tower.TowerData.varpiS
    rw [hm1]
    exact mul_nonneg hψ.le (Real.sqrt_nonneg _)
  have hslow : T.pl.slow (m - 1) (T.pl.t m) ≤ T.pl.slow (m - 1) u := by
    have e : ∀ t, T.pl.slow (m - 1) t = T.pl.varpiS (m - 1) * (t - T.pl.manStart (m - 1 + 1)) :=
      fun t ↦ by
      rfl
    rw [e, e]
    exact mul_le_mul_of_nonneg_left (by linarith) hϖ
  have h := T.chiK_eq_one_of_slow_ge (m - 1) u (hpark.trans hslow)
  unfold Tower.TowerData.cwt
  rw [ite_eq_right (by omega)]
  exact h

/-- The slow rates are nonnegative. -/
theorem cwt_rows_ring_aux_varpiS_nonneg (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (n : ℕ) : 0 ≤ T.pl.varpiS n := by
  have hψ : 0 ≤ T.pl.psi0 (n + 1) := by
    change 0 ≤ (T.pl.P (n + 1)).steer * (T.pl.P (n + 1)).aPrev ^ (-(1 / 3 : ℝ))
    refine mul_nonneg ?_ (Real.rpow_nonneg (T.pl.P (n + 1)).aPrev_pos.le _)
    rcases Nat.eq_zero_or_pos n with h0 | h1
    · subst h0; rw [hT.base.steer1]; positivity
    · rw [(hT.params n h1).2.2]
      change 0 ≤ Schedule.steerR T.pl.frakA T.pl.rho (n + 1)
      exact (Schedule.steer_small_facts_aux T.pl.frakA T.pl.rho
          (SolutionConstruction.Tstar_le_gap_aux NStar T.pl hT.toCore)).2.2.2.2.2 _
  unfold TowerData.varpiS
  exact mul_nonneg hψ (Real.sqrt_nonneg _)

/-- The centre weights are smooth, between 0 and 1, and their derivatives are at most
`Cχ^j varpiS(m - 1)^j`. -/
theorem cwt_rows_ring (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (N : ℕ) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ m, 1 ≤ m →
      ContDiffOn ℝ ∞ (T.cwt m) (Ico 0 T.pl.Tstar) ∧
      (∀ u ∈ Ico 0 T.pl.Tstar, 0 ≤ T.cwt m u ∧ T.cwt m u ≤ 1) ∧
      ∀ j ≤ N, ∀ u ∈ Ico (T.pl.tIn m) T.pl.Tstar, |iteratedDerivWithin j (T.cwt m) (Ici 0) u| ≤
        Cχ ^ j * T.pl.varpiS (m - 1) ^ j := by
  have hC := fun j ↦ Tower.TowerData.cwt_iteratedDeriv_le (g := g) (κc := κc) (Pr := Pr) j
  choose C hC0 hC using hC
  set S : ℝ := max 1 (∑ j ∈ Finset.range (N + 1), C j)
  have hS1 : 1 ≤ S := le_max_left _ _
  have hCS : ∀ j ≤ N, C j ≤ S := fun j hj ↦
    (Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans
      (le_max_right _ _)
  refine ⟨4 * S, by positivity, fun m hm ↦ ?_⟩
  have hfun : T.cwt m = fun t ↦ T.chiK (m - 1) t := by
    funext t; rw [show m = (m - 1) + 1 by omega, Tower.TowerData.cwt_succ_eq, Nat.add_sub_cancel]
  have hsmooth : ContDiff ℝ ∞ (T.cwt m) := by rw [hfun]; exact T.chiK_contDiff (m - 1)
  refine ⟨hsmooth.contDiffOn, fun u _ ↦ T.cwt_mem_Icc m u, fun j hj u hu ↦ ?_⟩
  have hϖ : 0 ≤ T.pl.varpiS (m - 1) := cwt_rows_ring_aux_varpiS_nonneg NStar Cr Cg T hT (m - 1)
  have hu0 : 0 ≤ u := by
    have h1 : 0 ≤ T.pl.tIn m := by
      change 0 ≤ T.pl.t (m - 1)
      have hmono : T.pl.t 0 ≤ T.pl.t (m - 1) := by
        rcases Nat.eq_zero_or_pos (m - 1) with h0 | h1
        · rw [h0]
        · exact ((hT.state (m - 1) h1).1.t_mono (show 0 ≤ m - 1 by omega)
              (show m - 1 ≤ m - 1 from le_rfl) h1).le
      rw [(hT.state 1 le_rfl).1.t_zero] at hmono; exact hmono
    exact h1.trans hu.1
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hsmooth.contDiffAt.of_le (by exact_mod_cast le_top)) hu0]
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · subst hj0
    rw [iteratedDeriv_zero, pow_zero, pow_zero, mul_one]
    obtain ⟨h0, h1⟩ := T.cwt_mem_Icc m u
    rw [abs_of_nonneg h0]; exact h1
  have h := hC j T m u
  have h4 : |4 * T.pl.varpiS (m - 1)| ^ j = 4 ^ j * T.pl.varpiS (m - 1) ^ j := by
    rw [abs_of_nonneg (by positivity), mul_pow]
  rw [h4] at h
  refine h.trans ?_
  rw [mul_pow]
  have hpow : 0 ≤ 4 ^ j * T.pl.varpiS (m - 1) ^ j := by positivity
  have hCj : C j ≤ S ^ j := (hCS j hj).trans (le_self_pow₀ hS1 (by omega))
  calc C j * (4 ^ j * T.pl.varpiS (m - 1) ^ j) ≤
        S ^ j * (4 ^ j * T.pl.varpiS (m - 1) ^ j) := mul_le_mul_of_nonneg_right hCj hpow
    _ = 4 ^ j * S ^ j * T.pl.varpiS (m - 1) ^ j := by ring

/-- The fan bounds of order `n`: time rows of the tilts, rotation rates, `log A_grad`, `log |ξ|`,
site gradient errors and true strains, and slow-time rows of the lever coordinates and dressing
slots. -/
structure FanBoundsR (T : Tower.TowerData g κc Pr) (n : ℕ) : Prop where
  /-- Rows of the tilts, `C ∑ ψ₀ varpiS^i`. -/
  tilt : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i
  /-- Rows of the rotation rates, `C σ_flat Ufan`. -/
  shear : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Omega l) (Ici 0) t'| ≤ C * T.pl.sigmaFlat l * T.pl.Ufan l k i
  /-- Rows of `log A_grad`, `C Ufan`. -/
  logA : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤ C * T.pl.Ufan l k i
  /-- Rows of `log |ξ|`, `C Ufan`. -/
  xinorm : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Ici 0) t'| ≤
          C * T.pl.Ufan (l - 1) k i
  /-- Rows of the site velocity and swirl gradient errors and of the cross strain of the older
  layers. -/
  err : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' < k →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Ici 0) t'‖ ≤
          C * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i ∧
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖ ≤
          C * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k i
  /-- The true strains have bounded time derivatives. -/
  strue : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
          |iteratedDerivWithin i (T.pl.Strue k) (Ici 0) t'| ≤ C
  /-- The first two lever coordinates have bounded slow-time derivatives. -/
  leverSlow : ∃ C : ℝ, ∀ i ≤ n + 1, ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
    ∀ j : Fin 4, (j = 0 ∨ j = 1) →
          |iteratedDerivWithin i (fun s' ↦ T.pl.zOf k s' j)
          (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C
  /-- The dressing slots `ε₃`, `Λ`, `η` have bounded slow-time derivatives. -/
  slots : ∃ C : ℝ, ∀ i ≤ n, ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
    |iteratedDerivWithin i (T.pl.realEps1 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.pl.realEps2 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.pl.realEps3 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.pl.realLam k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.pl.realEta k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C
  /-- The true strains are smooth on each stage. -/
  strue_smooth : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc (T.pl.t k) (T.pl.t (k + 1)))
  /-- The child coefficient is smooth in slow time. -/
  childC_smooth : ∀ k, ContDiffOn ℝ ∞ (fun s ↦ T.pl.childC k (T.pl.ofSlow k s))
        (Icc 0 (T.pl.slow k (T.pl.t (k + 1))))
  /-- Tilts, rotation rates, `A_grad`, `|ξ|` and the true strain are smooth from slightly before
  each stage. -/
  smooth : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
        ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
        ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1)))

/-- `0.73 ≤ (1/2)^(1/6)`, checked by `cega`. -/
private theorem varpiS_ge_ring_num1_aux : (0.73 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 6 : ℝ) := by cega

/-- `150 ≤ (1.4 × 10^13)^(1/6)`, checked by `cega`. -/
private theorem varpiS_ge_ring_num2_aux : (150 : ℝ) ≤ (1.4e13 : ℝ) ^ (1 / 6 : ℝ) := by cega

/-- `θ X^(-1/3) sqrt X = θ X^(1/6)`. -/
private theorem varpiS_ge_ring_pow_aux (θ X : ℝ) (hX : 0 < X) :
    θ * X ^ (-(1 / 3 : ℝ)) * Real.sqrt X =
    θ * X ^ (1 / 6 : ℝ) := by
  cas

/-- The slow rates are large: `varpiS m ≥ 40 sqrt (frakA (m - 1))`. -/
theorem varpiS_ge_ring (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ m, 1 ≤ m → 40 * Real.sqrt (T.pl.frakA (m - 1)) ≤ T.pl.varpiS m := by
  intro m hm
  have hκ := hT.kpos
  have hgl := SolutionConstruction.Tstar_le_gap_aux NStar T.pl hT.toCore
  have hRed : T.StateRed Cg (m + 1) := (hT.state (m + 1) (by omega)).1
  obtain ⟨hsteer, haPrev⟩ := hRed.sched (m + 1) (by omega) le_rfl
  have hman := hRed.man_mem (m + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at haPrev hman
  have hI : T.pl.manStart (m + 1) ∈ T.pl.I m := ⟨hman.1.le, hman.2.le⟩
  have hA := ((hT.older m hm _ hI m hm le_rfl).1.L.A_window (T.pl.manStart (m + 1))
    ⟨(hRed.t_mono.monotoneOn (by simp; omega) (by simp) (by omega : m - 1 ≤ m)).trans hman.1.le,
      le_rfl⟩ hman.1.le).1
  have hAf : 0 < T.pl.Aflat m := hRed.Aflat_pos m (by omega)
  have hAf1 : 0 < T.pl.Aflat (m - 1) := hRed.Aflat_pos (m - 1) (by omega)
  set X : ℝ := κc * T.pl.Agrad m (T.pl.manStart (m + 1)) with hXdef
  have hXge : T.pl.frakA m / 2 ≤ X := by
    change κc * T.pl.Aflat m / 2 ≤ κc * T.pl.Agrad m (T.pl.manStart (m + 1))
    nlinarith
  have hfA : 0 < T.pl.frakA m := by change 0 < κc * T.pl.Aflat m; positivity
  have hfA1 : 0 < T.pl.frakA (m - 1) := by change 0 < κc * T.pl.Aflat (m - 1); positivity
  have hX : 0 < X := by linarith
  have hvarpi : T.pl.varpiS m = T.pl.steerSched (m + 1) * X ^ (1 / 6 : ℝ) := by
    change T.pl.psi0 (m + 1) * Real.sqrt (κc * T.pl.Agrad m (T.pl.manStart (m + 1))) = _
    rw [show T.pl.psi0 (m + 1) = (T.pl.P (m + 1)).steer * (T.pl.P (m + 1)).aPrev ^
        (-(1 / 3 : ℝ)) from rfl,
      hsteer, haPrev]
    exact varpiS_ge_ring_pow_aux _ _ hX
  rw [hvarpi]
  have hX6 : (T.pl.frakA m / 2) ^ (1 / 6 : ℝ) ≤ X ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hXge (by norm_num)
  have hsplit : (T.pl.frakA m / 2) ^ (1 / 6 : ℝ) = T.pl.frakA m ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^
      (1 / 6 : ℝ) := by
    cas
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · obtain rfl : m = 1 := by omega
    have hθ : T.pl.steerSched 2 = 0.45 / Real.sqrt 2 := by rfl
    rw [hθ]
    simp only [Nat.sub_self] at hfA1 ⊢
    have hρ1 := hgl.rho1
    have hmult := hgl.mult 1 le_rfl
    simp only [Nat.sub_self] at hmult
    have ha1 : 2.8e13 * T.pl.frakA 0 ^ 3 ≤ T.pl.frakA 1 := by nlinarith
    have hXge' : 1.4e13 * T.pl.frakA 0 ^ 3 ≤ X := by linarith
    have hX6' : (1.4e13 * T.pl.frakA 0 ^ 3) ^ (1 / 6 : ℝ) ≤ X ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hXge' (by norm_num)
    have hsp : (1.4e13 * T.pl.frakA 0 ^ 3) ^ (1 / 6 : ℝ) =
        (1.4e13 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (T.pl.frakA 0) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow]
      congr 1
      rw [show T.pl.frakA 0 ^ 3 = T.pl.frakA 0 ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
          ← Real.rpow_mul hfA1.le]
      norm_num
    have hθge : 0.318 ≤ 0.45 / Real.sqrt 2 := by cega
    have hsq0 : 0 ≤ Real.sqrt (T.pl.frakA 0) := Real.sqrt_nonneg _
    calc 40 * Real.sqrt (T.pl.frakA 0) ≤ 0.318 * (150 * Real.sqrt (T.pl.frakA 0)) := by nlinarith
      _ ≤ (0.45 / Real.sqrt 2) * ((1.4e13 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (T.pl.frakA 0)) := by
          apply mul_le_mul hθge (mul_le_mul_of_nonneg_right varpiS_ge_ring_num2_aux hsq0)
              (by positivity) (by positivity)
      _ ≤ (0.45 / Real.sqrt 2) * X ^ (1 / 6 : ℝ) := by
          rw [← hsp]; exact mul_le_mul_of_nonneg_left hX6' (by positivity)
  · have hθ : T.pl.steerSched (m + 1) = 55.2 * T.pl.frakA m ^ (1 / 3 : ℝ) * T.pl.rho m ^
        (-(1 / 2 : ℝ)) := by
      change Tower.Schedule.steerR T.pl.frakA T.pl.rho (m + 1) = _
      rw [Tower.Schedule.steerR, ite_eq_right (by omega)]
      simp
    have hρ : T.pl.rho m = T.pl.frakA m / T.pl.frakA (m - 1) := by
      change T.pl.Aflat m / T.pl.Aflat (m - 1) = κc * T.pl.Aflat m / (κc * T.pl.Aflat (m - 1))
      rw [mul_div_mul_left _ _ hκ.ne']
    rw [hθ, hρ]
    have hkey : 55.2 * T.pl.frakA m ^ (1 / 3 : ℝ) * (T.pl.frakA m / T.pl.frakA (m - 1)) ^
        (-(1 / 2 : ℝ)) *
        (T.pl.frakA m ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (1 / 6 : ℝ)) =
        55.2 * (1 / 2 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (T.pl.frakA (m - 1)) := by
      rw [Real.div_rpow hfA.le hfA1.le, Real.sqrt_eq_rpow]
      have e1 : T.pl.frakA m ^ (1 / 3 : ℝ) *
          (T.pl.frakA m ^ (-(1 / 2 : ℝ)) / T.pl.frakA (m - 1) ^ (-(1 / 2 : ℝ))) *
          T.pl.frakA m ^ (1 / 6 : ℝ) = T.pl.frakA (m - 1) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hfA1.le, div_inv_eq_mul]
        have h2 : T.pl.frakA m ^ (1 / 3 : ℝ) * T.pl.frakA m ^ (-(1 / 2 : ℝ)) * T.pl.frakA m ^
            (1 / 6 : ℝ) = 1 := by
          cas
        calc _ = (T.pl.frakA m ^ (1 / 3 : ℝ) * T.pl.frakA m ^ (-(1 / 2 : ℝ)) *
              T.pl.frakA m ^ (1 / 6 : ℝ)) *
              T.pl.frakA (m - 1) ^ (1 / 2 : ℝ) := by ring
          _ = _ := by rw [h2, one_mul]
      calc _ = 55.2 * (1 / 2 : ℝ) ^ (1 / 6 : ℝ) * (T.pl.frakA m ^ (1 / 3 : ℝ) *
            (T.pl.frakA m ^ (-(1 / 2 : ℝ)) / T.pl.frakA (m - 1) ^ (-(1 / 2 : ℝ))) * T.pl.frakA m ^
              (1 / 6 : ℝ)) := by ring
        _ = _ := by rw [e1]
    have hsq : 0 ≤ Real.sqrt (T.pl.frakA (m - 1)) := Real.sqrt_nonneg _
    have hcoef : 0 ≤ 55.2 * T.pl.frakA m ^ (1 / 3 : ℝ) * (T.pl.frakA m / T.pl.frakA (m - 1)) ^
        (-(1 / 2 : ℝ)) := by positivity
    calc 40 * Real.sqrt (T.pl.frakA (m - 1)) ≤
          55.2 * (1 / 2 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (T.pl.frakA (m - 1)) := by
          nlinarith [varpiS_ge_ring_num1_aux]
      _ = _ := hkey.symm
      _ ≤ 55.2 * T.pl.frakA m ^ (1 / 3 : ℝ) * (T.pl.frakA m / T.pl.frakA (m - 1)) ^ (-(1 / 2 : ℝ)) *
          X ^ (1 / 6 : ℝ) := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left hX6 hcoef

/-- Numerical facts for `varpiS_le_N_ring`. -/
private theorem varpiS_le_N_ring_aux_num :
    0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 ≤ 143 ∧
    (316 : ℝ) ≤ Real.sqrt 1e5 ∧
      (1652 : ℝ) ≤ Real.exp 100 ∧ Real.exp (4e-7 : ℝ) ≤ 3 ∧ Real.exp (0.042 : ℝ) ≤ 3 := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
  have ha : 0.45 / Real.sqrt 2 ≤ 0.45 := div_le_self (by norm_num) h2
  have hb : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hc : Real.sqrt 1e5 ≤ 317 := by cega
  have hd : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega
  have he1 := Real.exp_one_gt_d9
  have he1' := Real.exp_one_lt_d9
  refine ⟨?_, hd, ?_, ?_, ?_⟩
  · calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 ≤ 0.45 * 1 * 317 :=
        mul_le_mul (mul_le_mul ha hb (Real.rpow_nonneg (by norm_num) _) (by norm_num)) hc
          (Real.sqrt_nonneg _)
          (by norm_num)
      _ ≤ 143 := by norm_num
  · have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
    have : (1652 : ℝ) ≤ Real.exp 1 ^ 8 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h27 8)
    calc (1652 : ℝ) ≤ Real.exp 8 := by rw [h8]; exact this
      _ ≤ Real.exp 100 := Real.exp_le_exp.2 (by norm_num)
  · exact (Real.exp_le_exp.2 (by norm_num : (4e-7 : ℝ) ≤ 1)).trans (by linarith)
  · exact (Real.exp_le_exp.2 (by norm_num : (0.042 : ℝ) ≤ 1)).trans (by linarith)

/-- The slow rates are at most `8/5 N_k`. -/
theorem varpiS_le_N_ring (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ k, T.pl.varpiS k ≤ 8 / 5 * T.pl.N k := by
  obtain ⟨hnum0, h316', h1652, he4, he42⟩ := varpiS_le_N_ring_aux_num
  have hκ := hT.kpos
  have hκA : κc * T.pl.base.A0 = 1e5 := hT.base.normalisation
  have hN0eq : T.pl.N 0 = T.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
  have h316 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by rw [hκA]; exact h316'
  have h100 : 100 ≤ Real.log (T.pl.N 1) := by linarith [hT.base.N0_ge, hT.basesmall.1]
  have hdbl : ∀ n, 1 ≤ n → 2 * Real.log (T.pl.N n) ≤ Real.log (T.pl.N (n + 1)) := fun n hn ↦
    ((hT.state (n + 1) (by omega)).1.S7_gauge n hn le_rfl).2.2.2
  have hlog100 : ∀ n, 1 ≤ n → 100 ≤ Real.log (T.pl.N n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h100
    | succ k hk ih => have := hdbl k hk; linarith
  intro k
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    have hψ : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hT.base.steer1, hT.base.units1, hκA]
    have hϖ : T.pl.varpiS 0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 := by
      unfold Tower.TowerData.varpiS; rw [hψ, chain_drive_man_budget_aux_Agrad0, hκA]
    rw [hϖ, hN0eq]
    linarith [hT.base.N0_ge]
  · have hSt := hT.state (k + 1) (by omega)
    have hRed : T.StateRed Cg (k + 1) := hSt.1
    have hsz := Tower.schedule_sizes_ring pde T Cg (k + 1) hSt
    obtain ⟨hψ1pos, hψ1le, -, hψ1S⟩ := hsz.1 (k + 1) (by omega) le_rfl
    obtain ⟨hψ0pos, -, hψ0S, -⟩ := hsz.1 k hk (by omega)
    have hSS : T.pl.psi0Sched (k + 1) ≤ 4.65e-4 * T.pl.psi0Sched k := hsz.2.2.1 k hk (by omega)
    have hSk : T.pl.psi0Sched k ≤ Real.exp 0.042 * T.pl.psi0 k := by
      have h := mul_le_mul_of_nonneg_left hψ0S (Real.exp_pos 0.042).le
      rwa [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h
    have hratio : T.pl.psi0 (k + 1) ≤ 0.0042 * T.pl.psi0 k := by
      calc T.pl.psi0 (k + 1) ≤ Real.exp 4e-7 * T.pl.psi0Sched (k + 1) := hψ1S
        _ ≤ 3 * (4.65e-4 * (3 * T.pl.psi0 k)) :=
            mul_le_mul he4 (hSS.trans (mul_le_mul_of_nonneg_left (hSk.trans
              (mul_le_mul_of_nonneg_right he42 hψ0pos.le)) (by norm_num)))
              ((hsz.2.1 (k + 1) (by omega) (by omega)).1.le) (by norm_num)
        _ ≤ 0.0042 * T.pl.psi0 k := by nlinarith [hψ0pos]
    have hNeq : T.pl.N k = (T.pl.P k).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hNpos : 0 < T.pl.N k := by rw [hNeq]; exact Real.exp_pos _
    have hN1652 : (1652 : ℝ) ≤ T.pl.N k := by
      have h := Real.exp_le_exp.2 (hlog100 k hk)
      rw [Real.exp_log hNpos] at h
      exact h1652.trans h
    have hN1 : (1 : ℝ) ≤ T.pl.N k := by linarith
    obtain ⟨_, hβle, -⟩ := hRed.beta_dyadic k (k + 1) hk (by omega) le_rfl
    obtain ⟨tv, -, -, -, -, -, -, hgΛ, hg32⟩ := hSt.2.birth32 k hk (by omega)
    have hseed : 0 < (T.pl.P k).thetaSeed := (T.pl.P k).thetaSeed_pos
    have hgpos : 0 < T.pl.growth k (T.pl.t k) := (Real.exp_pos _).trans_le hgΛ
    have hramp := Layer.wb_mem_Icc Pr (T.pl.N (k - 1) * (T.pl.t k - T.pl.tIn k))
    have hTheta : |T.pl.Theta k (T.pl.t k)| ≤ 32 * (T.pl.P k).thetaPark := by
      unfold Tower.TowerData.Theta
      rw [ite_eq_right (by omega), Tower.TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul]
      unfold Tower.TowerData.ramp
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hramp.1 hseed.le) hgpos.le)]
      calc Pr.wb (T.pl.N (k - 1) * (T.pl.t k - T.pl.tIn k)) * (T.pl.P k).thetaSeed *
            T.pl.growth k (T.pl.t k)
          ≤ 1 * (T.pl.P k).thetaSeed * T.pl.growth k (T.pl.t k) := by gcongr; exact hramp.2
        _ = T.pl.growth k (T.pl.t k) * (T.pl.P k).thetaSeed := by ring
        _ ≤ 32 * (T.pl.P k).thetaPark := hg32
    have hW3 := (hRed.W3_stretch k hk (by omega)).2
    have hxiN : ‖T.pl.xiN k (T.pl.t k)‖ ≤ 5.7 / T.pl.psi0 k := by
      rw [le_div_iff₀ hψ0pos, mul_comm]; exact hW3
    have hxi : ‖T.pl.xi k (T.pl.t k)‖ ≤ T.pl.N k * (5.7 / T.pl.psi0 k) := by
      unfold Tower.TowerData.xi; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
      exact mul_le_mul_of_nonneg_left hxiN hNpos.le
    have hPark : (T.pl.P k).thetaPark * T.pl.N k ≤ T.pl.N k := by
      have : (T.pl.P k).thetaPark * T.pl.N k = T.pl.N k ^ (T.pl.P k).β := by
        unfold Layer.LayerParams.thetaPark; rw [← hNeq]
        rw [show T.pl.N k ^ (-1 + (T.pl.P k).β) * T.pl.N k =
            T.pl.N k ^ (-1 + (T.pl.P k).β) * T.pl.N k ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hNpos]
        congr 1; ring
      rw [this]
      calc T.pl.N k ^ (T.pl.P k).β ≤
            T.pl.N k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = T.pl.N k := Real.rpow_one _
    have hAflat : T.pl.Aflat k ≤ 182.4 * T.pl.N k / T.pl.psi0 k := by
      unfold Tower.TowerData.Aflat Tower.TowerData.Agrad
      calc |T.pl.Theta k (T.pl.t k)| * ‖T.pl.xi k (T.pl.t k)‖
          ≤ (32 * (T.pl.P k).thetaPark) * (T.pl.N k * (5.7 / T.pl.psi0 k)) :=
            mul_le_mul hTheta hxi (norm_nonneg _)
              (by linarith [abs_nonneg (T.pl.Theta k (T.pl.t k))])
        _ = 32 * 5.7 * ((T.pl.P k).thetaPark * T.pl.N k) / T.pl.psi0 k := by ring
        _ ≤ 32 * 5.7 * T.pl.N k / T.pl.psi0 k := by gcongr
        _ = 182.4 * T.pl.N k / T.pl.psi0 k := by ring
    have hman := hRed.man_mem (k + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at hman
    have hI : T.pl.manStart (k + 1) ∈ T.pl.I k := ⟨hman.1.le, hman.2.le⟩
    have hAw := ((hT.older k hk _ hI k hk le_rfl).1.L.A_window (T.pl.manStart (k + 1))
      ⟨(hRed.t_mono.monotoneOn (by simp; omega) (by simp) (by omega : k - 1 ≤ k)).trans hman.1.le,
        le_rfl⟩ hman.1.le).2
    have hκle : κc ≤ 1e5 := by
      have hA0 := T.pl.base.A0_ge
      calc κc = κc * 1 := (mul_one _).symm
        _ ≤ κc * T.pl.base.A0 := mul_le_mul_of_nonneg_left hA0 hκ.le
        _ = 1e5 := hκA
    have hAg0 : 0 ≤ T.pl.Agrad k (T.pl.manStart (k + 1)) := by
      unfold Tower.TowerData.Agrad; positivity
    have hX : κc * T.pl.Agrad k (T.pl.manStart (k + 1)) ≤
        1e5 * (8 * (182.4 * T.pl.N k / T.pl.psi0 k)) :=
      mul_le_mul hκle (hAw.trans (by linarith)) hAg0 (by norm_num)
    have hϖ0 : 0 ≤ T.pl.varpiS k := mul_nonneg hψ1pos.le (Real.sqrt_nonneg _)
    have hsq : T.pl.varpiS k ^ 2 ≤ (8 / 5 * T.pl.N k) ^ 2 := by
      have hϖsq : T.pl.varpiS k ^ 2 =
          T.pl.psi0 (k + 1) ^ 2 * (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) := by
        unfold Tower.TowerData.varpiS; rw [mul_pow, Real.sq_sqrt (mul_nonneg hκ.le hAg0)]
      rw [hϖsq]
      have h1 : T.pl.psi0 (k + 1) ^ 2 * (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) ≤
          T.pl.psi0 (k + 1) ^ 2 * (1e5 * (8 * (182.4 * T.pl.N k / T.pl.psi0 k))) :=
        mul_le_mul_of_nonneg_left hX (sq_nonneg _)
      have h2 : T.pl.psi0 (k + 1) ^ 2 * (1e5 * (8 * (182.4 * T.pl.N k / T.pl.psi0 k))) =
          1.4592e8 * T.pl.N k * (T.pl.psi0 (k + 1) * (T.pl.psi0 (k + 1) / T.pl.psi0 k)) := by ring
      have h3 : T.pl.psi0 (k + 1) * (T.pl.psi0 (k + 1) / T.pl.psi0 k) ≤ 0.0069 * 0.0042 :=
        mul_le_mul hψ1le (by rw [div_le_iff₀ hψ0pos]; exact hratio)
          (div_nonneg hψ1pos.le hψ0pos.le) (by norm_num)
      have h4 : 1.4592e8 * T.pl.N k * (T.pl.psi0 (k + 1) * (T.pl.psi0 (k + 1) / T.pl.psi0 k)) ≤
          1.4592e8 * T.pl.N k * (0.0069 * 0.0042) := mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith [hN1652, hNpos]
    exact (pow_le_pow_iff_left₀ hϖ0 (by positivity) two_ne_zero).1 hsq

/-- The ring background time data are monotone in `L`. -/
theorem bgLicence_mono_ring {g : RingGeom} {κ : ℝ} {p : Layer.LayerParams}
    {B : Layer.NodeBackground g}
    {K : Layer.S4Const} {j : ℕ}
    {L L' : ℝ} (h : Layer.BgTimeDataRing κ p B K j L) (hLL : L ≤ L') :
      Layer.BgTimeDataRing κ p B K j L' := by
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := hP0.trans h.planar.P_le
  have hpow : ∀ i : ℕ, L ^ i ≤ L' ^ i := fun i ↦ pow_le_pow_left₀ hL0 hLL i
  have hmono1 : ∀ (a : ℝ) (i : ℕ), 0 ≤ a → a * L ^ i ≤ a * L' ^ i :=
    fun a i ha ↦ mul_le_mul_of_nonneg_left (hpow i) ha
  have hE : ∀ {x : ENNReal} (a : ℝ) (i : ℕ), 0 ≤ a → x ≤ ENNReal.ofReal (a * L ^ i) →
      x ≤ ENNReal.ofReal (a * L' ^ i) :=
    fun a i ha hx ↦ hx.trans (ENNReal.ofReal_le_ofReal (hmono1 a i ha))
  have hE' : ∀ {x : ENNReal} (i : ℕ), x ≤ ENNReal.ofReal (L ^ i) → x ≤ ENNReal.ofReal (L' ^ i) :=
    fun i hx ↦ hx.trans (ENNReal.ofReal_le_ofReal (hpow i))
  have hpl := h.planar
  refine ⟨⟨hpl.P_le.trans hLL, hpl.P2_le.trans hLL,
    fun i hi t ht c k hk ↦ hE' _ (hpl.dtU i hi t ht c k hk), fun i hi t ht k hk ↦
      hE' _ (hpl.dtTh i hi t ht k hk),
    fun i hi t ht c k hk ↦ hE _ i (pow_nonneg hP0 _) (hpl.dtU' i hi t ht c k hk),
    fun i hi t ht k hk ↦ hE _ i (pow_nonneg hP0 _) (hpl.dtTh' i hi t ht k hk),
    fun i hi t ht k hk ↦ hE _ i (pow_nonneg hP0 _) (hpl.dtThG i hi t ht k hk),
    fun i hi t ht c k hk ↦ hE _ i (pow_nonneg hP0 _) (hpl.dtUH i hi t ht c k hk),
    hpl.smoothD, fun i hi t ht ↦ (hpl.dtD i hi t ht).trans (hpow _),
    hpl.smoothG, fun i hi t ht ↦ (hpl.dtG i hi t ht).trans (hpow _),
    fun i hi t ht ↦ (hpl.dtG' i hi t ht).trans (hmono1 _ i (by positivity))⟩,
    fun i hi t ht k hk ↦ hE _ i (pow_nonneg hP0 _) (h.dtOm' i hi t ht k hk),
    fun i hi t ht k hk ↦ hE _ i (pow_nonneg hP0 _) (h.dtOmG i hi t ht k hk),
    h.smoothMu, fun i hi t ht ↦ (h.dtMu i hi t ht).trans (hmono1 _ i hP0),
    h.smoothKappaC, fun i hi t ht ↦ (h.dtKappaC i hi t ht).trans (hmono1 _ i hP0),
    h.smoothXc, fun i hi t ht ↦ (h.dtXc i hi t ht).trans (hmono1 _ i hP0)⟩

/-- Kinematic facts of layer `m`: smooth wave vector and amplitude propagator, flat value at least 1
and equal to `Aflat4`. -/
theorem fanBridge_kin_facts (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁) :
    T.pl.tIn m < t' ∧
    (∀ s ∈ Icc (T.pl.tIn m) t', (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN m s‖) ∧
    ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ T.pl.Rhat m p.1 p.2)
      (Icc (T.pl.tIn m) t' ×ˢ Icc (T.pl.tIn m) t') ∧
    1 ≤ (T.pl.bg m t').Aflat ∧ (T.pl.bg m t').Aflat = T.pl.Aflat4 m := by
  have hk₁ : 1 ≤ k₁ := hm.trans hmk
  obtain ⟨-, -, hst, -, -⟩ := hT.older k₁ hk₁ t' ht' m hm hmk
  obtain ⟨R, hK, -, Kc, hRH, -, -⟩ := (show T.StagePDEAtRing Cr m t' from hst)
  have hwf := hRH.wf
  obtain ⟨hadS, hbdS, hmuS⟩ := hRH.coefSmooth
  have ha : T.pl.tIn m < t' := hwf.tIn_lt
  have hb : ∀ s ∈ Icc (T.pl.tIn m) t', (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN m s‖ := fun s hs ↦ by
    rw [hK.xiN_eq s hs]; exact (hRH.stretch s hs).1
  have hD : ContDiffOn ℝ ∞ (fun u ↦ (T.nbg m t').D u) (Icc (T.pl.tIn m) t') :=
    (EulerBlowup.Kit.fderiv_slice_contDiffOn_open (T.nbg m t').U (T.nbg m t').tIn
      (T.nbg m t').τ hwf.tIn_lt _
      (Layer.NodeBackground.WellFormed.isOpen_slab34 g) hwf.smoothU_slab).2.comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦
        mk_mem_prod hu (Layer.NodeBackground.WellFormed.zero_mem_slab34 g))
  have hc : ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc (T.pl.tIn m) t') := by
    obtain ⟨htr, -, -⟩ := Tower.K1_xiN_transport_ring T m t' R hK hwf
    have hA : ContDiffOn ℝ ∞ (fun u ↦ -ContinuousLinearMap.adjoint ((T.nbg m t').D u))
        (Icc (T.pl.tIn m) t') :=
      (SolutionConstruction.fan_order0_aux_adjoint_smooth.comp_contDiffOn hD).neg
    refine Kit.linearODE_contDiffOn (fun u ↦ -ContinuousLinearMap.adjoint ((T.nbg m t').D u))
        (fun _ ↦ 0) _ _ hA
      contDiffOn_const (T.pl.xiN m) (fun u hu ↦ ?_)
    have h : HasDerivWithinAt (T.pl.xiN m)
        (-(ContinuousLinearMap.adjoint ((T.nbg m u).D u)) (T.pl.xiN m u))
        (Icc (T.pl.tIn m) t') u := htr u hu
    rw [← (Tower.K0c_nbg_clamp T m t' u hu.2).1] at h
    simpa using h
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ T.pl.Rhat m p.1 p.2)
      (Icc (T.pl.tIn m) t' ×ˢ Icc (T.pl.tIn m) t') := by
    have hμc : ContinuousOn (T.nbg m t').mu (Icc (T.nbg m t').tIn (T.nbg m t').τ) :=
      hmuS.continuousOn
    have himu : ContDiffOn ℝ ∞ (T.nbg m t').imu (Icc (T.pl.tIn m) t') := by
      refine Kit.linearODE_contDiffOn (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (T.nbg m t').mu _ _
          contDiffOn_const hmuS
        (T.nbg m t').imu (fun u _ ↦ ?_)
      simpa using Layer.Rtil_prop_aux_imu (T.nbg m t') hμc u
    have hac : ContDiffOn ℝ ∞ R.ac (Icc (T.pl.tIn m) t') := hadS.mul himu.exp
    have hbc : ContDiffOn ℝ ∞ R.bc (Icc (T.pl.tIn m) t') := hbdS.mul himu.neg.exp
    have hgen : ContDiffOn ℝ ∞ (fun t ↦ (T.nbg m t').sigma κc • Layer.ampGen (R.ac t) (R.bc t))
        (Icc (T.pl.tIn m) t') := by
      simp only [BoussinesqBlowup.Evolution.Tower.tower_timeSmooth_aux_ampGen]
      have h1 : ContDiffOn ℝ ∞ (fun t ↦
          R.ac t • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0))
          (Icc (T.pl.tIn m) t') := hac.smul contDiffOn_const
      have h2 : ContDiffOn ℝ ∞ (fun t ↦
          R.bc t • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1))
          (Icc (T.pl.tIn m) t') := hbc.smul contDiffOn_const
      have h3 : ContDiffOn ℝ ∞ (fun t ↦ (T.nbg m t').sigma κc •
          (R.ac t • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
            R.bc t • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1))) (Icc
              (T.pl.tIn m) t') :=
        ((h1.add h2).const_smul ((T.nbg m t').sigma κc)).congr fun t _ ↦ rfl
      exact h3
    have hR := Kit.linPropagator_contDiffOn_joint _ _ _ hgen R.Rtil (Layer.Rtil_prop R hμc)
    exact hR.congr (fun p hp ↦ (hK.Rtil_eq p.2 hp.2 p.1 hp.1).symm)
  have he : (T.pl.bg m t').Aflat = T.pl.Aflat4 m :=
    (Tower.WindowKit.child_coeff_band_aux_bg T.pl m t' t' le_rfl ha.le).2.1
  have hf : 1 ≤ (T.pl.bg m t').Aflat := by
    have hred : T.StateRed Cg k₁ := (hT.state k₁ hk₁).1
    obtain ⟨-, hlt, -⟩ := Tstar_finite NStar Cr Cg T hT
    have hmono : ∀ a c : ℕ, a ≤ c → c ≤ k₁ → T.pl.t a ≤ T.pl.t c := fun a c hac hck ↦
      hred.t_mono.monotoneOn (show a ∈ {i | i ≤ k₁} from hac.trans hck) (show c ∈
        {i | i ≤ k₁} from hck) hac
    have htIn0 : 0 ≤ T.pl.tIn m := by
      have h := hmono 0 (m - 1) (Nat.zero_le _) (by omega)
      rw [hred.t_zero] at h; exact h
    have htInT : T.pl.tIn m < T.pl.Tstar := lt_of_le_of_lt (ha.le.trans ht'.2) (hlt (k₁ + 1))
    have hc0 := hcore (T.pl.tIn m) htIn0 htInT
    have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
      intro i hi
      obtain ⟨Cε, -, hjets⟩ := hT.jets
      exact (hjets i (T.pl.tIn m) (hmono i (m - 1) (by omega) (by omega)) htInT).diffθ
    have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := hred.node_ins m hm (by omega)
    obtain ⟨hA4, -, -⟩ := Tower.K0e_nbg_Aflat T m t' ha.le hc0.fderiv
        hc0.differentiableAt hdiff hins
    rw [he, ← hA4]; exact hRH.gauge.Aflat.1
  exact ⟨ha, hb, hc, hd, hf, he⟩

/-- Near the middle of the core the base swirl gradient error is `Θ₀ N₀ (cos (N₀ c₀) - 1) ξ₀`. -/
private theorem fanBridge_errG_base_rows_s_cyl_8_aux_closedForm {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (s : ℝ) (hs : 0 ≤ s) (hxc : ‖T.xc s‖ < b.ell0 / 2) :
    Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s =
      (T.pl.base.Theta0 * T.pl.base.N0 * (Real.cos (T.pl.base.N0 * T.basePhaseOff s) - 1)) •
        T.pl.xiN 0 s := by
  have hθ := (hB.layer0 s hs).1
  simp only at hθ
  set ξ : R2 := T.pl.xiN 0 s with hξ
  set c : ℝ := T.basePhaseOff s
  set Θ₀ : ℝ := T.pl.base.Theta0
  set N₀ : ℝ := T.pl.base.N0
  have hℓ := b.ell0_pos
  have hflat : ∀ᶠ x in 𝓝 (0 : R2), T.pl.θL 0 s x = Θ₀ * Real.sin (N₀ * (inner ℝ ξ x + c)) := by
    have hδ : 0 < b.ell0 / 2 - ‖T.xc s‖ := by linarith
    filter_upwards [Metric.ball_mem_nhds (0 : R2) hδ] with x hx
    have hx' : ‖x‖ < b.ell0 / 2 - ‖T.xc s‖ := by simpa using hx
    have h1 : Pr.f (b.ell0⁻¹ • (x + T.xc s)) = 1 := by
      apply Pr.hf.eq_one
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ, inv_mul_le_iff₀ hℓ]
      have := norm_add_le x (T.xc s)
      linarith
    have h := hθ (x + T.xc s)
    rw [add_sub_cancel_right] at h
    rw [h, h1, mul_one]
  have hmodel : HasFDerivAt (fun x : R2 ↦ Θ₀ * Real.sin (N₀ * (inner ℝ ξ x + c)))
      (Θ₀ • (Real.cos (N₀ * c) • (N₀ • innerSL ℝ ξ))) 0 := by
    have h1 : HasFDerivAt (fun x : R2 ↦ inner ℝ ξ x + c) (innerSL ℝ ξ) 0 :=
      ((innerSL ℝ ξ).hasFDerivAt).add_const c
    have h2 : HasFDerivAt (fun x : R2 ↦ N₀ * (inner ℝ ξ x + c)) (N₀ • innerSL ℝ ξ) 0 :=
      h1.const_mul N₀
    have h3 := (Real.hasDerivAt_sin (N₀ * (inner ℝ ξ (0 : R2) + c))).comp_hasFDerivAt (0 : R2) h2
    rw [inner_zero_right, zero_add] at h3
    exact h3.const_mul Θ₀
  have hflat' : T.pl.θL 0 s =ᶠ[𝓝 (0 : R2)]
      (fun x : R2 ↦ Θ₀ * Real.sin (N₀ * (inner ℝ ξ x + c))) := hflat
  have hfd : fderiv ℝ (T.pl.θL 0 s) 0 = Θ₀ • (Real.cos (N₀ * c) • (N₀ • innerSL ℝ ξ)) := by
    rw [hflat'.fderiv_eq]; exact hmodel.fderiv
  have hinner : ∀ j : Fin 2, (innerSL ℝ ξ) (e j) = ξ j := by
    intro j
    change inner ℝ ξ (e j) = ξ j
    fin_cases j <;> simp [e, EuclideanSpace.inner_single_right]
  have hpd : ∀ j : Fin 2, pd j (T.pl.θL 0 s) 0 = Θ₀ * (Real.cos (N₀ * c) * N₀) * ξ j := by
    intro j
    change fderiv ℝ (T.pl.θL 0 s) 0 (e j) = _
    rw [hfd]
    simp only [smul_apply, smul_eq_mul, hinner]
    ring
  have hsite : Reg.siteG T.pl 0 s = (Θ₀ * (Real.cos (N₀ * c) * N₀)) • ξ := by
    change (pd 0 (T.pl.θL 0 s) 0) • e 0 + (pd 1 (T.pl.θL 0 s) 0) • e 1 = _
    rw [hpd 0, hpd 1]
    conv_rhs => rw [eq_smul_e_add_smul_e ξ]
    rw [smul_add, smul_smul, smul_smul]
  have hdes : T.pl.Theta 0 s • T.pl.xi 0 s = (Θ₀ * N₀) • ξ := by
    simp only [Tower.TowerData.Theta, Tower.TowerData.xi, Tower.TowerData.N,
        ↓reduceIte, smul_smul, hξ]
    rfl
  rw [hsite, hdes, ← sub_smul]
  congr 1; ring

/-- The primitive of a smooth function is smooth with that derivative. -/
theorem timeReg_zero_base_ring_s_cyl_8_aux_primitive (gf : ℝ → ℝ) {T₁ : ℝ} (hT : 0 < T₁)
    (hg : ContDiffOn ℝ ∞ gf (Icc 0 T₁)) :
    ContDiffOn ℝ ∞ (fun s ↦ ∫ u in (0 : ℝ)..s, gf u) (Icc 0 T₁) ∧
    ∀ s ∈ Icc 0 T₁, HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, gf u) (gf s) (Icc 0 T₁) s := by
  have hU : UniqueDiffOn ℝ (Icc 0 T₁) := uniqueDiffOn_Icc hT
  have hgc : ContinuousOn gf (Icc 0 T₁) := hg.continuousOn
  have hder : ∀ s ∈ Icc 0 T₁,
      HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, gf u) (gf s) (Icc 0 T₁) s := by
    intro s hs
    have hint : IntervalIntegrable gf volume 0 s :=
      (hgc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have hmeas : StronglyMeasurableAtFilter gf (𝓝[Icc 0 T₁] s) volume :=
      hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    have : Fact (s ∈ Icc (0 : ℝ) T₁) := ⟨hs⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hgc.continuousWithinAt hs)
  have hdiff : DifferentiableOn ℝ (fun s ↦ ∫ u in (0 : ℝ)..s, gf u) (Icc 0 T₁) :=
    fun s hs ↦ (hder s hs).differentiableWithinAt
  have heq : ∀ s ∈ Icc 0 T₁, derivWithin (fun s ↦ ∫ u in (0 : ℝ)..s, gf u) (Icc 0 T₁) s = gf s :=
    fun s hs ↦ (hder s hs).derivWithin (hU s hs)
  exact ⟨(contDiffOn_infty_iff_derivWithin hU).2 ⟨hdiff, hg.congr heq⟩, hder⟩

/-- The primitive of a smooth function is smooth with that derivative within the interval. -/
theorem fanBridge_errG_base_rows_s_cyl_8_aux_primitive (gf : ℝ → ℝ) {T₁ : ℝ} (hT : 0 < T₁)
    (hg : ContDiffOn ℝ ∞ gf (Icc 0 T₁)) :
    ContDiffOn ℝ ∞ (fun s ↦ ∫ u in (0 : ℝ)..s, gf u) (Icc 0 T₁) ∧
    ∀ s ∈ Icc 0 T₁, derivWithin (fun s ↦ ∫ u in (0 : ℝ)..s, gf u) (Icc 0 T₁) s = gf s := by
  obtain ⟨h1, h2⟩ := timeReg_zero_base_ring_s_cyl_8_aux_primitive gf hT hg
  exact ⟨h1, fun s hs ↦ (h2 s hs).derivWithin (uniqueDiffOn_Icc hT s hs)⟩

/-- The base phase offset is smooth with derivative `⟨ξ₀, ẋ_c⟩`, and the base swirl gradient error
is smooth. -/
theorem fanBridge_errG_base_rows_s_cyl_8_aux_Esmooth {Cn : ℝ → ℝ} (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    {T₁ T₂ : ℝ} (h0 : 0 < T₁) (h12 : T₁ < T₂)
    (hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 T₁)) (hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 T₂))
    (hcore : ∀ s ∈ Icc 0 T₁, ‖T.xc s‖ < b.ell0 / 2) :
    ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 T₁) ∧
    (∀ s ∈ Icc 0 T₁, derivWithin T.basePhaseOff (Icc 0 T₁) s = inner ℝ (T.pl.xiN 0 s) (T.xcDot s)) ∧
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 T₁) := by
  have hU₂ : UniqueDiffOn ℝ (Icc 0 T₂) := uniqueDiffOn_Icc (h0.trans h12)
  have hdx : ContDiffOn ℝ ∞ (derivWithin T.xc (Icc 0 T₂)) (Icc 0 T₂) :=
    ((contDiffOn_infty_iff_derivWithin hU₂).1 hxc).2
  have hveq : ∀ s ∈ Icc 0 T₁, T.xcDot s = derivWithin T.xc (Icc 0 T₂) s := by
    intro s hs
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    show u ∈ Ici 0 ↔ u ∈ Icc 0 T₂
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hv : ContDiffOn ℝ ∞ T.xcDot (Icc 0 T₁) :=
    (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr hveq
  have hξeq : ∀ s, T.pl.xiN 0 s = frameE2 (T.pl.ψ s) := fun s ↦ by simp [Tower.TowerData.xiN]
  have hfr : ContDiffOn ℝ ∞ (fun s ↦ frameE2 (T.pl.ψ s)) (Icc 0 T₁) := by
    unfold frameE2
    exact ((Real.contDiff_sin.comp_contDiffOn hψ).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hψ).smul contDiffOn_const)
  have hξ : ContDiffOn ℝ ∞ (T.pl.xiN 0) (Icc 0 T₁) := hfr.congr fun s _ ↦ hξeq s
  have hg : ContDiffOn ℝ ∞ (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 T₁) := hξ.inner ℝ hv
  obtain ⟨hc, hc'⟩ := fanBridge_errG_base_rows_s_cyl_8_aux_primitive (fun u ↦
      inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) h0 hg
  have hcdef : T.basePhaseOff = fun s ↦ ∫ u in (0 : ℝ)..s, inner ℝ (T.pl.xiN 0 u) (T.xcDot u) := rfl
  refine ⟨hcdef ▸ hc, fun s hs ↦ by rw [hcdef]; exact hc' s hs, ?_⟩
  have hφ : ContDiffOn ℝ ∞ (fun s ↦ T.pl.base.Theta0 * T.pl.base.N0 *
      (Real.cos (T.pl.base.N0 * T.basePhaseOff s) - 1)) (Icc 0 T₁) :=
    contDiffOn_const.mul
      ((Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul (hcdef ▸ hc))).sub
      contDiffOn_const)
  have hE : ContDiffOn ℝ ∞ (fun s ↦ (T.pl.base.Theta0 * T.pl.base.N0 *
      (Real.cos (T.pl.base.N0 * T.basePhaseOff s) - 1)) • T.pl.xiN 0 s) (Icc 0 T₁) := hφ.smul hξ
  refine hE.congr fun s hs ↦ ?_
  exact fanBridge_errG_base_rows_s_cyl_8_aux_closedForm T hB s hs.1 (hcore s hs)

/-- Weighted bounds are monotone in the constant. -/
private theorem fanBridge_errG_base_rows_s_cyl_8_aux_bddLe {F F' : ℝ} {W : ℕ → ℝ} {n : ℕ}
    {f : ℝ → ℝ} {s : Set ℝ}
    (h : Kit.Weight.Bdd F W n f s) (hF : F ≤ F') (hW : ∀ m, 0 ≤ W m) : Kit.Weight.Bdd F' W n f s :=
  fun m hm x hx ↦ (h m hm x hx).trans (mul_le_mul_of_nonneg_right hF (hW m))

/-- A constant has weighted bound its absolute value. -/
private theorem fanBridge_errG_base_rows_s_cyl_8_aux_bddConst {W : ℕ → ℝ} (hW0 : 1 ≤ W 0)
    (hW : ∀ m, 0 ≤ W m) (c₀ : ℝ) (n : ℕ)
    (s : Set ℝ) : Kit.Weight.Bdd |c₀| W n (fun _ ↦ c₀) s := by
  intro m hm x _
  rcases m with _ | m
  · simp only [iteratedDerivWithin_zero]
    exact le_mul_of_one_le_right (abs_nonneg _) hW0
  · rw [iteratedDerivWithin_const]
    simp only [Nat.succ_ne_zero, ite_false, abs_zero]
    exact mul_nonneg (abs_nonneg _) (hW _)

/-- Weighted rows of the base swirl gradient error from rows of the tilt and the layer
velocities. -/
private theorem fanBridge_errG_base_rows_s_cyl_8_aux_rowsJ {K Pτ P₀ A N₀ : ℝ} {W : ℕ → ℝ}
    {a : ℕ} {a' b' : ℝ}
    (hab : a' < b') (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0)
    (τ c : ℝ → ℝ) (hτC : ContDiffOn ℝ ∞ τ (Icc a' b'))
    (hτ : Kit.Weight.Bdd Pτ W a τ (Icc a' b')) (hPτ : 0 ≤ Pτ)
    (hcC : ContDiffOn ℝ ∞ c (Icc a' b'))
    (L : Finset ℕ) (v : ℕ → ℝ → R2)
    (hvC : ∀ l ∈ L, ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ v l s i) (Icc a' b'))
    (G : ℕ → ℝ) (hG0 : ∀ l ∈ L, 0 ≤ G l)
    (hv : ∀ l ∈ L, ∀ i : Fin 2,
      Kit.Weight.Bdd (G l) (fun m ↦ W (m + 1)) a (fun s ↦ v l s i) (Icc a' b'))
    (hc' : ∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ N₀ * c s)
      (N₀ * ∑ l ∈ L, (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1)) (Icc a' b') s)
    (h0 : ∀ s ∈ Icc a' b', |N₀ * c s| ≤ P₀) (hP₀ : 0 ≤ P₀) (P : ℝ)
    (hP : P₀ + |N₀| * ((2 ^ a * K * (Pτ * ((Pτ + 1) * (2 ^ a * K * (Pτ ^ 2 + 1) + 1) ^ a)) +
      2 ^ a * K * ((Pτ + 1) * (2 ^ a * K * (Pτ ^ 2 + 1) + 1) ^ a)) * ∑ l ∈ L, G l) ≤ P) :
    let cτ : ℝ := (Pτ + 1) * (2 ^ a * K * (Pτ ^ 2 + 1) + 1) ^ a
    let Cc : ℝ := (P + 1) * (2 ^ a * K * (P ^ 2 + 1) + 1) ^ a
    Kit.Weight.Bdd (2 ^ a * K * (|A| * (Cc + 1)) * (Pτ * cτ)) W a
        (fun s ↦ A * (Real.cos (N₀ * c s) - 1) * -Real.sin (τ s)) (Icc a' b') ∧
      Kit.Weight.Bdd (2 ^ a * K * (|A| * (Cc + 1)) * cτ) W a
        (fun s ↦ A * (Real.cos (N₀ * c s) - 1) * Real.cos (τ s)) (Icc a' b') := by
  intro cτ Cc
  have hK := hW.K_pos
  have hWpos : ∀ m, 0 ≤ W m := fun m ↦ (hW.pos m).le
  have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (a : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  obtain ⟨hsinτ, hcosτ⟩ := fan_kit_aux_sincos hab hW hW0 hτC hPτ a hτ
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (τ s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (τ s)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hnsinC : ContDiffOn ℝ ∞ (fun s ↦ -Real.sin (τ s)) (Icc a' b') := hsinC.neg
  have hnsin : Kit.Weight.Bdd (Pτ * cτ) W a (fun s ↦ -Real.sin (τ s)) (Icc a' b') := by
    have h := Kit.Weight.Bdd.const_mul hab (-1) (top hsinC) hsinτ
    simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
    exact h
  have hterm : ∀ l ∈ L, ContDiffOn ℝ ∞ (fun s ↦
      -Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1) (Icc a' b') ∧
      Kit.Weight.Bdd (2 ^ a * K * (Pτ * cτ) * G l + 2 ^ a * K * cτ * G l) (fun m ↦ W (m + 1)) a
        (fun s ↦ -Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1) (Icc a' b') := by
    intro l hl
    have h1 := Kit.Weight.Bdd.mul_shift hab hW (top hnsinC) (top (hvC l hl 0)) hnsin (hv l hl 0)
    have h2 := Kit.Weight.Bdd.mul_shift hab hW (top hcosC) (top (hvC l hl 1)) hcosτ (hv l hl 1)
    exact ⟨(hnsinC.mul (hvC l hl 0)).add (hcosC.mul (hvC l hl 1)),
      Kit.Weight.Bdd.add hab (top (hnsinC.mul (hvC l hl 0))) (top (hcosC.mul (hvC l hl 1))) h1 h2⟩
  have hsum := fan_kit_aux_sum hab L (fun l s ↦
      -Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1)
    (fun l ↦ 2 ^ a * K * (Pτ * cτ) * G l + 2 ^ a * K * cτ * G l) (fun l hl ↦ (hterm l hl).1)
      (fun l hl ↦ (hterm l hl).2)
  have hsumC : ContDiffOn ℝ ∞ (fun s ↦
      ∑ l ∈ L, (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1)) (Icc a' b') :=
    ContDiffOn.sum fun l hl ↦ (hterm l hl).1
  have hrate : Kit.Weight.Bdd (|N₀| * ∑ l ∈ L, (2 ^ a * K * (Pτ * cτ) * G l + 2 ^ a * K * cτ * G l))
      (fun m ↦ W (m + 1)) a
      (fun s ↦ N₀ * ∑ l ∈ L, (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1)) (Icc a' b') :=
    Kit.Weight.Bdd.const_mul hab N₀ (top hsumC) hsum
  have hGsum0 : 0 ≤ ∑ l ∈ L, G l := Finset.sum_nonneg fun l hl ↦ hG0 l hl
  have hsumEq : ∑ l ∈ L, (2 ^ a * K * (Pτ * cτ) * G l + 2 ^ a * K * cτ * G l) =
      (2 ^ a * K * (Pτ * cτ) + 2 ^ a * K * cτ) * ∑ l ∈ L, G l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hP0P : P₀ ≤ P := by
    have : 0 ≤ |N₀| * ((2 ^ a * K * (Pτ * cτ) + 2 ^ a * K * cτ) * ∑ l ∈ L, G l) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) hGsum0)
    linarith
  have hPpos : 0 ≤ P := hP₀.trans hP0P
  have hrateP : |N₀| * ∑ l ∈ L, (2 ^ a * K * (Pτ * cτ) * G l + 2 ^ a * K * cτ * G l) ≤ P := by
    rw [hsumEq]; linarith
  have hcN : Kit.Weight.Bdd P W (a + 1) (fun s ↦ N₀ * c s) (Icc a' b') :=
    Kit.Weight.Bdd.of_deriv hab hc'
      (fanBridge_errG_base_rows_s_cyl_8_aux_bddLe hrate hrateP (fun m ↦ hWpos _))
      (fun s hs ↦
        (h0 s hs).trans ((le_mul_of_one_le_right hP₀ hW0).trans
          (mul_le_mul_of_nonneg_right hP0P (hWpos 0))))
  have hcNa : Kit.Weight.Bdd P W a (fun s ↦ N₀ * c s) (Icc a' b') :=
    hcN.mono (Nat.le_succ a) le_rfl hW
  have hcNC : ContDiffOn ℝ ∞ (fun s ↦ N₀ * c s) (Icc a' b') := contDiffOn_const.mul hcC
  obtain ⟨-, hcos⟩ := fan_kit_aux_sincos hab hW hW0 hcNC hPpos a hcNa
  have hcosNC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (N₀ * c s)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hcNC
  have hφ : Kit.Weight.Bdd (|A| * (Cc + 1)) W a (fun s ↦ A * (Real.cos (N₀ * c s) - 1))
      (Icc a' b') := by
    have h1 : Kit.Weight.Bdd (Cc + 1) W a (fun s ↦ Real.cos (N₀ * c s) - 1) (Icc a' b') := by
      have hc1 := fanBridge_errG_base_rows_s_cyl_8_aux_bddConst hW0 hWpos (-1 : ℝ) a (Icc a' b')
      rw [abs_neg, abs_one] at hc1
      have h := Kit.Weight.Bdd.add hab (top hcosNC) (top contDiffOn_const) hcos hc1
      have he : (fun s ↦ Real.cos (N₀ * c s) - 1) = (fun x ↦ Real.cos (N₀ * c x) + -1) := by
        funext s; ring
      rw [he]; exact h
    exact Kit.Weight.Bdd.const_mul hab A (top (hcosNC.sub contDiffOn_const)) h1
  have hφC : ContDiffOn ℝ ∞ (fun s ↦ A * (Real.cos (N₀ * c s) - 1)) (Icc a' b') :=
    contDiffOn_const.mul (hcosNC.sub contDiffOn_const)
  have hE0 := Kit.Weight.Bdd.mul hab hW (top hφC) (top hnsinC) hφ hnsin
  have hE1 := Kit.Weight.Bdd.mul hab hW (top hφC) (top hcosC) hφ hcosτ
  exact ⟨hE0, hE1⟩

/-- Near the middle of the core the base velocity at the centre is orthogonal to `ξ₀`. -/
private theorem fanBridge_errG_base_rows_s_cyl_8_aux_baseOwn {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (s : ℝ) (hs : 0 ≤ s) (hxc : ‖T.xc s‖ < b.ell0 / 2) :
    inner ℝ (T.pl.xiN 0 s) (T.pl.uL 0 s 0) = 0 := by
  have hu := (hB.layer0 s hs).2.1
  simp only at hu
  set ξ : R2 := T.pl.xiN 0 s
  set c : ℝ := T.basePhaseOff s
  set N₀ : ℝ := T.pl.base.N0
  set C₀ : ℝ := T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀
  have hℓ := b.ell0_pos
  set Ψ : R2 → ℝ := fun y ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 s) (y - T.xc s) + T.basePhaseOff s)) *
        Pr.f (b.ell0⁻¹ • y) with hΨ
  have hu0 : T.pl.uL 0 s 0 = vOfPsi g Ψ (T.xc s) := by
    have h := hu (T.xc s); rw [sub_self] at h; exact h
  have hflat : Ψ =ᶠ[𝓝 (T.xc s)] (fun y ↦ C₀ * Real.cos (N₀ * (inner ℝ ξ (y - T.xc s) + c))) := by
    have hδ : 0 < b.ell0 / 2 - ‖T.xc s‖ := by linarith
    filter_upwards [Metric.ball_mem_nhds (T.xc s) hδ] with y hy
    have hy' : ‖y - T.xc s‖ < b.ell0 / 2 - ‖T.xc s‖ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : Pr.f (b.ell0⁻¹ • y) = 1 := by
      apply Pr.hf.eq_one
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ, inv_mul_le_iff₀ hℓ]
      have : ‖y‖ ≤ ‖y - T.xc s‖ + ‖T.xc s‖ := by
        have := norm_add_le (y - T.xc s) (T.xc s); rwa [sub_add_cancel] at this
      linarith
    simp only [hΨ, h1, mul_one]
    rfl
  have hmodel : HasFDerivAt (fun y : R2 ↦ C₀ * Real.cos (N₀ * (inner ℝ ξ (y - T.xc s) + c)))
      (C₀ • (-Real.sin (N₀ * c) • (N₀ • innerSL ℝ ξ))) (T.xc s) := by
    have h1 : HasFDerivAt (fun y : R2 ↦ inner ℝ ξ (y - T.xc s) + c) (innerSL ℝ ξ) (T.xc s) := by
      have h0 : HasFDerivAt (fun y : R2 ↦ y - T.xc s) (ContinuousLinearMap.id ℝ R2) (T.xc s) :=
        (hasFDerivAt_id (T.xc s)).sub_const (T.xc s)
      have := ((innerSL ℝ ξ).hasFDerivAt).comp (T.xc s) h0
      simp only [ContinuousLinearMap.comp_id] at this
      exact this.add_const c
    have h2 : HasFDerivAt (fun y : R2 ↦ N₀ * (inner ℝ ξ (y - T.xc s) + c)) (N₀ • innerSL ℝ ξ)
        (T.xc s) := h1.const_mul N₀
    have h3 :=
      (Real.hasDerivAt_cos (N₀ * (inner ℝ ξ (T.xc s - T.xc s) + c))).comp_hasFDerivAt (T.xc s) h2
    rw [sub_self, inner_zero_right, zero_add] at h3
    exact h3.const_mul C₀
  have hfd : fderiv ℝ Ψ (T.xc s) = C₀ • (-Real.sin (N₀ * c) • (N₀ • innerSL ℝ ξ)) := by
    rw [hflat.fderiv_eq]; exact hmodel.fderiv
  have hinner : ∀ j : Fin 2, (innerSL ℝ ξ) (e j) = ξ j := by
    intro j
    change inner ℝ ξ (e j) = ξ j
    fin_cases j <;> simp [e, EuclideanSpace.inner_single_right]
  have hpd : ∀ j : Fin 2, pd j Ψ (T.xc s) = C₀ * (-Real.sin (N₀ * c) * N₀) * ξ j := by
    intro j
    change fderiv ℝ Ψ (T.xc s) (e j) = _
    rw [hfd]
    simp only [smul_apply, smul_eq_mul, hinner]
    ring
  rw [hu0]
  change inner ℝ ξ (-((Ring3D.rr g.r₀ (T.xc s))⁻¹) • perpGrad Ψ (T.xc s)) = 0
  simp only [perpGrad, hpd 0, hpd 1, inner_smul_right, inner_add_right]
  have he0 : inner ℝ ξ (e 0) = ξ 0 := hinner 0
  have he1 : inner ℝ ξ (e 1) = ξ 1 := hinner 1
  rw [he0, he1]
  ring

/-- `varpiS k ≤ Cϖ (envU (k + 1) + ψ₀ σ_flat (k + 1))`. -/
theorem fanBridge_errG_base_rows_s_cyl_8_aux_varpiNext (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ Cϖ : ℝ, 0 ≤ Cϖ ∧ ∀ k, 1 ≤ k →
    T.pl.varpiS k ≤ Cϖ * (envU Cg T n (k + 1) + T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
  refine ⟨max 1 C₁, by positivity, fun k hk ↦ ?_⟩
  obtain ⟨hNe, hNp1, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle (k + 1) (by omega)
  have hN1 : 1 ≤ T.pl.N (k + 1) := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have henv0 : 0 ≤ envU Cg T n (k + 1) := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P (k + 1)).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _))
        (pow_nonneg (by linarith) 3)
  have hσ0 : 0 ≤ T.pl.sigmaFlat (k + 1) := Real.sqrt_nonneg _
  have hψ0 : 0 ≤ T.pl.psi0 (k + 2) := (hFS.pos (k + 1)).1.le
  have hstep : T.pl.varpiS k ≤ T.pl.varpiS (k + 1) :=
    (hlad k).trans (by nlinarith [(hFS.pos (k + 1)).2])
  have h2 : T.pl.varpiS (k + 1) ≤ max 1 C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by
    calc T.pl.varpiS (k + 1) ≤
          C₁ * T.pl.sigmaFlat (k + 1) * T.pl.psi0 (k + 1 + 1) := (hC₁ (k + 1)).2
      _ = C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by ring
      _ ≤ max 1 C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hψ0 hσ0)
  calc T.pl.varpiS k ≤ max 1 C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := hstep.trans h2
    _ ≤ max 1 C₁ * (envU Cg T n (k + 1) + T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by cas

/-- Inside a stage the centre velocity is the base velocity plus the weighted velocities of the
inserted layers. -/
theorem fanBridge_errG_base_rows_s_cyl_8_aux_xcDot (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), T.xcDot s = T.pl.uL 0 s 0 +
      ∑ l ∈ Finset.Icc 1 (k + 1),
        T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)) := by
  intro s hs
  have hmono := fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono NStar Cr Cg K hK χ₀ hχ η T hT
  have ht00 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hk0 : 0 ≤ T.pl.t k := by rw [← ht00]; exact hmono (Nat.zero_le _)
  have hs0 : 0 ≤ s := hk0.trans hs.1.le
  obtain ⟨hD, hrun⟩ := hT.run k hk
  have hc := hrun.nodeKin.centre s ⟨hs0, hs.2.le⟩
  have hev : Icc 0 (T.pl.t (k + 1)) =ᶠ[𝓝 s] Ici 0 := by
    filter_upwards [Iio_mem_nhds hs.2] with u hu
    apply propext
    show u ∈ Icc 0 (T.pl.t (k + 1)) ↔ u ∈ Ici 0
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩⟩
  have hc' := hc.congr_set hev
  have hd : T.xcDot s = ∑ m ∈ Finset.range (k + 2),
      (if T.pl.tIn m ≤ s then T.cwt m s • T.pl.uL m s 0 else 0) := by
    change derivWithin T.xc (Ici 0) s = _
    exact hc'.derivWithin (uniqueDiffOn_Ici 0 s hs0)
  rw [hd]
  have hin : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ s := fun m hm ↦ by
    have : T.pl.tIn m = T.pl.t (m - 1) := rfl
    rw [this]
    exact (hmono (show m - 1 ≤ k by omega)).trans hs.1.le
  rw [Finset.sum_congr rfl (fun m hm ↦
      ite_eq_left (hin m (by have := Finset.mem_range.1 hm; omega))), Finset.sum_range_succ',
    add_comm]
  have h0 : T.cwt 0 s • T.pl.uL 0 s 0 = T.pl.uL 0 s 0 := by simp [Tower.TowerData.cwt]
  rw [h0]
  congr 1
  have hI : Finset.Icc 1 (k + 1) = Finset.Ico (0 + 1) (k + 1 + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, ← Finset.sum_Ico_add', Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [ite_eq_left (hin (m + 1) (by have := Finset.mem_Ico.1 hm; omega))]

/-- Weighted rows of the components of the layer part of the centre velocity. -/
theorem fanBridge_errG_base_rows_s_cyl_8_aux_vrows {W : ℕ → ℝ} {a₁ : ℕ} {a₀ b₀ a' b' Ls Lv : ℝ}
    (hW : ∀ m, 0 < W m)
    (h₀ : 0 ≤ a₀) (ha : a₀ < a') (hab : a' < b') (hb : b' < b₀) (hLs : 0 ≤ Ls) (hLv : 0 ≤ Lv)
    (v : ℝ → R2) (hvC : ContDiffOn ℝ ∞ v (Icc a₀ b₀))
    (hrow : ∀ j ≤ a₁, ∀ x ∈ Icc a' b', ‖iteratedDerivWithin j v (Ici 0) x‖ ≤ Ls ^ j * Lv) :
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ v s i) (Icc a' b')) ∧
    ∀ i : Fin 2, Kit.Weight.Bdd (∑ m ∈ Finset.range (a₁ + 1), Ls ^ m * Lv / W (m + 1))
      (fun m ↦ W (m + 1)) a₁
      (fun s ↦ v s i) (Icc a' b') := by
  have hsub : Icc a' b' ⊆ Icc a₀ b₀ := Icc_subset_Icc ha.le hb.le
  have hcomp : ∀ i : Fin 2, (fun s ↦ v s i) = fun s ↦ inner ℝ (e i) (v s) := fun i ↦ by
    funext s; fin_cases i <;> simp [e, EuclideanSpace.inner_single_left]
  have hvi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ v s i) (Icc a₀ b₀) := fun i ↦ by fun_prop
  refine ⟨fun i ↦ (hvi i).mono hsub, fun i m hm x hx ↦ ?_⟩
  have hU := uniqueDiffOn_Icc hab
  have hE := fan_kit_aux_readE hvC h₀ ha hab hb hrow m hm x hx
  have hent : |iteratedDerivWithin m (fun s ↦ v s i) (Icc a' b') x| ≤
      ‖iteratedDerivWithin m v (Icc a' b') x‖ := by
    rw [hcomp i]
    exact fan_read1_aux_ventry hU hx
        (((hvC.mono hsub).of_le (by exact_mod_cast le_top)).contDiffWithinAt hx) i
  refine hent.trans (hE.trans ?_)
  have hterm : Ls ^ m * Lv = (Ls ^ m * Lv / W (m + 1)) * W (m + 1) := by grind
  rw [hterm]
  refine mul_le_mul_of_nonneg_right ?_ (hW _).le
  exact Finset.single_le_sum (f := fun m ↦ Ls ^ m * Lv / W (m + 1))
    (fun j _ ↦ div_nonneg (mul_nonneg (pow_nonneg hLs _) hLv) (hW _).le)
      (Finset.mem_range.2 (by omega))

/-- The base phase offset is at most the total distance travelled by the centre. -/
theorem fanBridge_errG_base_rows_s_cyl_8_aux_cbound (T : Tower.TowerData g κc Pr) {T₁ : ℝ}
    (hg : ContinuousOn (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 T₁))
    (hv : ContinuousOn T.xcDot (Icc 0 T₁))
    (s : ℝ) (hs : s ∈ Icc 0 T₁) : |T.basePhaseOff s| ≤ T.dTot 0 s := by
  have hn1 : ∀ u, ‖T.pl.xiN 0 u‖ = 1 := fun u ↦ by
    simp only [Tower.TowerData.xiN, ↓reduceIte];
        exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hle : ∀ u, |inner ℝ (T.pl.xiN 0 u) (T.xcDot u)| ≤ ‖T.xcDot u‖ := fun u ↦
    (abs_real_inner_le_norm _ _).trans (by rw [hn1, one_mul])
  have hs' : Icc 0 s ⊆ Icc 0 T₁ := Icc_subset_Icc le_rfl hs.2
  change |∫ u in (0 : ℝ)..s, inner ℝ (T.pl.xiN 0 u) (T.xcDot u)| ≤ ∫ u in (0 : ℝ)..s, ‖T.xcDot u‖
  calc |∫ u in (0 : ℝ)..s, inner ℝ (T.pl.xiN 0 u) (T.xcDot u)|
      = ‖∫ u in (0 : ℝ)..s, inner ℝ (T.pl.xiN 0 u) (T.xcDot u)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in (0 : ℝ)..s, ‖inner ℝ (T.pl.xiN 0 u) (T.xcDot u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs.1
    _ ≤ ∫ u in (0 : ℝ)..s, ‖T.xcDot u‖ := by
        apply intervalIntegral.integral_mono_on hs.1
        · exact ((hg.mono hs').norm).intervalIntegrable_of_Icc hs.1
        · exact ((hv.mono hs').norm).intervalIntegrable_of_Icc hs.1
        · intro u _; rw [Real.norm_eq_abs]; exact hle u

/-- On a stage window the base swirl gradient error has weighted rows. -/
theorem fanBridge_errG_base_rows_s_cyl_8_aux_stage {Cn : ℝ → ℝ} (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (k a₁ : ℕ) {T₂ aS K Pτ Ccmp : ℝ}
    (hk1 : T.pl.t k < T.pl.t (k + 1)) (h12 : T.pl.t (k + 1) < T₂)
    (hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1)))) (hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 T₂))
    (hcore : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ < b.ell0 / 2)
    (hW : Kit.Weight.SubMult K (fun i ↦ T.pl.Ufan 0 k i)) (hW0 : 1 ≤ T.pl.Ufan 0 k 0)
    (hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1))
    (haS0 : 0 ≤ aS) (haS : aS < T.pl.t k)
    (hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt 0) (Icc aS (T.pl.t (k + 1))))
    (hPτ : 0 ≤ Pτ) (hτrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) x| ≤ Pτ * T.pl.Ufan 0 k i)
    (Ls Lv : ℕ → ℝ) (hLs0 : ∀ l, 0 ≤ Ls l) (hLv0 : ∀ l, 0 ≤ Lv l) (V : ℕ → ℝ → R2)
    (hvC : ∀ l ∈ Finset.Icc 1 (k + 1), ContDiffOn ℝ ∞ (V l) (Icc 0 (T.pl.t (k + 1))))
    (hvrow : ∀ l ∈ Finset.Icc 1 (k + 1), ∀ j ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin j (V l) (Ici 0) x‖ ≤ Ls l ^ j * Lv l)
    (hxcDot : ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), T.xcDot s =
          T.pl.uL 0 s 0 + ∑ l ∈ Finset.Icc 1 (k + 1), V l s)
    (hCcmp0 : 0 ≤ Ccmp)
    (hcmp : ∀ m ≤ a₁, T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 (k + 1), Ls l ^ m * Lv l ≤
          Ccmp * T.pl.Ufan 0 k m)
    (hc0 : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.base.N0 * T.basePhaseOff s| ≤ 1)
          (hN0 : 0 < T.pl.base.N0) :
    let cτ : ℝ := (Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁
    let P : ℝ := 1 + (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp)
    let Cc : ℝ := (P + 1) * (2 ^ a₁ * K * (P ^ 2 + 1) + 1) ^ a₁
    ∀ i ≤ a₁, ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        T.pl.Agrad 0 t' * (2 ^ a₁ * K * (Cc + 1) * (Pτ * cτ + cτ)) * T.pl.Ufan 0 k i := by
  have h0k : 0 < T.pl.t k := by linarith
  intro cτ P Cc i hi t' ht'
  set W : ℕ → ℝ := fun i ↦ T.pl.Ufan 0 k i
  set N₀ : ℝ := T.pl.base.N0 with hN₀
  set Θ₀ : ℝ := T.pl.base.Theta0 with hΘ₀
  set A : ℝ := Θ₀ * N₀ with hA
  set c : ℝ → ℝ := T.basePhaseOff with hcdef
  set τ : ℝ → ℝ := T.pl.tauTilt 0
  have hKpos := hW.K_pos
  have hWpos : ∀ m, 0 < W m := fun m ↦ hW.pos m
  have hT1pos : 0 < T.pl.t (k + 1) := h0k.trans hk1
  obtain ⟨hcC, hcd, _⟩ := fanBridge_errG_base_rows_s_cyl_8_aux_Esmooth T hB hT1pos h12 hψ hxc hcore
  have hξne : ∀ s, T.pl.xiN 0 s ≠ 0 := fun s ↦ by
    have h1 : ‖T.pl.xiN 0 s‖ = 1 := by
      simp only [Tower.TowerData.xiN, ↓reduceIte];
          exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hframe : ∀ s, T.pl.xiN 0 s = (-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2) :=
    fun s ↦ by
    have h := (fan_frame T.pl 0 0 s (hξne s) (hξne s) 0).1
    have hn : ‖T.pl.xiN 0 s‖ = 1 := by
      simp only [Tower.TowerData.xiN, ↓reduceIte];
          exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    rw [unitVec, hn, div_one, one_smul] at h
    exact h
  set f₀ : ℝ → ℝ := fun s ↦ A * (Real.cos (N₀ * c s) - 1) * -Real.sin (τ s) with hf₀
  set f₁ : ℝ → ℝ := fun s ↦ A * (Real.cos (N₀ * c s) - 1) * Real.cos (τ s) with hf₁
  have hEform : ∀ s ∈ Icc 0 (T.pl.t (k + 1)),
      Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s = f₀ s • (e 0 : R2) +
        f₁ s • (e 1 : R2) := by
    intro s hs
    rw [fanBridge_errG_base_rows_s_cyl_8_aux_closedForm T hB s hs.1 (hcore s hs), hframe s]
    simp only [hf₀, hf₁, smul_add, smul_smul, hA, hN₀, hΘ₀, hcdef]
  have hsubS : Icc aS (T.pl.t (k + 1)) ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc haS0 le_rfl
  have hcS : ContDiffOn ℝ ∞ (fun s ↦ A * (Real.cos (N₀ * c s) - 1)) (Icc aS (T.pl.t (k + 1))) :=
    contDiffOn_const.mul
      ((Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul (hcC.mono hsubS))).sub
        contDiffOn_const)
  have hf₀C : ContDiffOn ℝ ∞ f₀ (Icc aS (T.pl.t (k + 1))) :=
    hcS.mul (Real.contDiff_sin.comp_contDiffOn hτC).neg
  have hf₁C : ContDiffOn ℝ ∞ f₁ (Icc aS (T.pl.t (k + 1))) :=
    hcS.mul (Real.contDiff_cos.comp_contDiffOn hτC)
  set G : ℕ → ℝ := fun l ↦ ∑ m ∈ Finset.range (a₁ + 1), Ls l ^ m * Lv l / W (m + 1) with hGdef
  have hG0 : ∀ l, 0 ≤ G l := fun l ↦ Finset.sum_nonneg fun m _ ↦
    div_nonneg (mul_nonneg (pow_nonneg (hLs0 l) _) (hLv0 l)) (hWpos _).le
  have hGsum : |N₀| * ∑ l ∈ Finset.Icc 1 (k + 1), G l ≤ (a₁ + 1) * Ccmp := by
    rw [abs_of_pos hN0, Finset.mul_sum]
    have hswap : ∑ l ∈ Finset.Icc 1 (k + 1), N₀ * G l =
        ∑ m ∈ Finset.range (a₁ + 1), (N₀ * ∑ l ∈ Finset.Icc 1 (k + 1), Ls l ^ m * Lv l) /
          W (m + 1) := by
      simp only [hGdef, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hswap]
    calc ∑ m ∈ Finset.range (a₁ + 1), (N₀ * ∑ l ∈ Finset.Icc 1 (k + 1), Ls l ^ m * Lv l) / W (m + 1)
        ≤ ∑ _ ∈ Finset.range (a₁ + 1), Ccmp := by
          apply Finset.sum_le_sum
          intro m hm
          have hm' : m ≤ a₁ := by have := Finset.mem_range.1 hm; omega
          rw [div_le_iff₀ (hWpos _)]
          exact (hcmp m hm').trans (mul_le_mul_of_nonneg_left (hWmono m) hCcmp0)
      _ = (a₁ + 1) * Ccmp := by simp
  have hJ : ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      Kit.Weight.Bdd (2 ^ a₁ * K * (|A| * (Cc + 1)) * (Pτ * cτ)) W a₁ f₀ (Icc a' b') ∧
      Kit.Weight.Bdd (2 ^ a₁ * K * (|A| * (Cc + 1)) * cτ) W a₁ f₁ (Icc a' b') := by
    intro a' b' hka hab hbk
    have hJsub : Icc a' b' ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc (h0k.le.trans hka.le) hbk.le
    have hJsubS : Icc a' b' ⊆ Icc aS (T.pl.t (k + 1)) := Icc_subset_Icc (haS.le.trans hka.le) hbk.le
    have hJo : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := fun s hs ↦
      ⟨lt_of_lt_of_le hka hs.1, lt_of_le_of_lt hs.2 hbk⟩
    have hτJ : Kit.Weight.Bdd Pτ W a₁ τ (Icc a' b') :=
      fan_kit_aux_read hτC haS0 (haS.trans hka) hab hbk (fun i hi x hx ↦ hτrow i hi x (hJo x hx))
    set v : ℕ → ℝ → R2 := V
    have hvJ : ∀ l ∈ Finset.Icc 1 (k + 1),
        (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ v l s i) (Icc a' b')) ∧
        ∀ i : Fin 2, Kit.Weight.Bdd (G l) (fun m ↦ W (m + 1)) a₁ (fun s ↦ v l s i) (Icc a' b') :=
      fun l hl ↦ fanBridge_errG_base_rows_s_cyl_8_aux_vrows hWpos le_rfl (h0k.trans hka) hab hbk
        (hLs0 l) (hLv0 l)
        (v l) (hvC l hl) (fun j hj x hx ↦ hvrow l hl j hj x (hJo x hx))
    have hc' : ∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ N₀ * c s)
        (N₀ * ∑ l ∈ Finset.Icc 1 (k + 1), (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1))
          (Icc a' b') s := by
      intro s hs
      have hsI : s ∈ Icc 0 (T.pl.t (k + 1)) := hJsub hs
      have hd : HasDerivWithinAt c (inner ℝ (T.pl.xiN 0 s) (T.xcDot s))
          (Icc 0 (T.pl.t (k + 1))) s := by
        have h := ((hcC.differentiableOn (by simp)) s hsI).hasDerivWithinAt
        rwa [hcd s hsI] at h
      have hval : inner ℝ (T.pl.xiN 0 s) (T.xcDot s) =
          ∑ l ∈ Finset.Icc 1 (k + 1), (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1) := by
        rw [hxcDot s (hJo s hs), inner_add_right,
            fanBridge_errG_base_rows_s_cyl_8_aux_baseOwn T hB s hsI.1 (hcore s hsI),
          zero_add, inner_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hframe s, inner_add_left, inner_smul_left, inner_smul_left]
        simp [e, EuclideanSpace.inner_single_left]
      rw [hval] at hd
      exact (hd.mono hJsub).const_mul N₀
    have h0J : ∀ s ∈ Icc a' b', |N₀ * c s| ≤ 1 := fun s hs ↦ hc0 s (hJsub hs)
    have hP : 1 + |N₀| * ((2 ^ a₁ * K * (Pτ * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
        2 ^ a₁ * K * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ∑ l ∈ Finset.Icc 1 (k +
          1), G l) ≤ P := by
      change 1 + |N₀| * ((2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) *
          ∑ l ∈ Finset.Icc 1 (k + 1), G l) ≤
        1 + (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp)
      have hcc : 0 ≤ 2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ := by positivity
      have := mul_le_mul_of_nonneg_left hGsum hcc
      nlinarith [this, abs_nonneg N₀,
          Finset.sum_nonneg (fun l (_ : l ∈ Finset.Icc 1 (k + 1)) ↦ hG0 l)]
    exact fanBridge_errG_base_rows_s_cyl_8_aux_rowsJ hab hW hW0 τ c (hτC.mono hJsubS) hτJ hPτ
        (hcC.mono hJsub)
      (Finset.Icc 1 (k + 1)) v (fun l hl ↦ (hvJ l hl).1) G (fun l _ ↦ hG0 l)
        (fun l hl ↦ (hvJ l hl).2) hc' h0J
      zero_le_one P hP
  have hg₀ := fan_kit_aux_glue (i := i) haS0 haS hk1 hf₀C (fun a' b' hka hab hbk x hx ↦
      (hJ a' b' hka hab hbk).1 i hi x hx)
  have hg₁ := fan_kit_aux_glue (i := i) haS0 haS hk1 hf₁C (fun a' b' hka hab hbk x hx ↦
      (hJ a' b' hka hab hbk).2 i hi x hx)
  have hU : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have ht'0 : t' ∈ Ici (0 : ℝ) := h0k.le.trans ht'.1
  have hnh : Icc aS (T.pl.t (k + 1)) ∈ 𝓝[Ici 0] t' := by
    have : Ioo aS (T.pl.t (k + 1)) ∈ 𝓝 t' := Ioo_mem_nhds (haS.trans_le ht'.1) ht'.2
    exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset this Ioo_subset_Icc_self)
  have hf₀t : ContDiffWithinAt ℝ i f₀ (Ici 0) t' :=
    (((hf₀C.of_le (by exact_mod_cast le_top)).contDiffWithinAt
      ⟨haS.le.trans ht'.1, ht'.2.le⟩).mono_of_mem_nhdsWithin hnh)
  have hf₁t : ContDiffWithinAt ℝ i f₁ (Ici 0) t' :=
    (((hf₁C.of_le (by exact_mod_cast le_top)).contDiffWithinAt
      ⟨haS.le.trans ht'.1, ht'.2.le⟩).mono_of_mem_nhdsWithin hnh)
  have hev : (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) =ᶠ[𝓝[Ici 0] t']
      (fun s ↦ f₀ s • (e 0 : R2) + f₁ s • (e 1 : R2)) := by
    have : Icc 0 (T.pl.t (k + 1)) ∈ 𝓝[Ici 0] t' := by
      have h1 : Iio (T.pl.t (k + 1)) ∈ 𝓝 t' := Iio_mem_nhds ht'.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs0
      exact ⟨hs0, (mem_Iio.1 hs).le⟩
    filter_upwards [this] with s hs
    exact hEform s hs
  have hf₀t' : ContDiffWithinAt ℝ i (fun s ↦ f₀ s • (e 0 : R2)) (Ici 0) t' :=
    hf₀t.smul contDiffWithinAt_const
  have hf₁t' : ContDiffWithinAt ℝ i (fun s ↦ f₁ s • (e 1 : R2)) (Ici 0) t' :=
    hf₁t.smul contDiffWithinAt_const
  rw [hev.iteratedDerivWithin_eq (hEform t' ⟨ht'0, ht'.2.le⟩),
    show (fun s ↦ f₀ s • (e 0 : R2) + f₁ s • (e 1 : R2)) = (fun s ↦ f₀ s • (e 0 : R2)) + fun s ↦
      f₁ s • (e 1 : R2) from rfl,
    iteratedDerivWithin_add ht'0 hU hf₀t' hf₁t',
    iteratedDerivWithin_smul_const ht'0 hU hf₀t, iteratedDerivWithin_smul_const ht'0 hU hf₁t]
  refine (norm_smul_e_add_smul_e_le _ _).trans ?_
  have hAeq : T.pl.Agrad 0 t' = |A| := by
    have hn : ‖T.pl.xiN 0 t'‖ = 1 := by
      simp only [Tower.TowerData.xiN, ↓reduceIte];
          exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    simp only [Tower.TowerData.Agrad, Tower.TowerData.Theta, Tower.TowerData.xi, Tower.TowerData.N,
        ↓reduceIte, norm_smul,
      Real.norm_eq_abs, hn, mul_one, hA, abs_mul]
    rfl
  rw [hAeq]
  have b0 := hg₀ t' ht'
  have b1 := hg₁ t' ht'
  have : 2 ^ a₁ * K * (|A| * (Cc + 1)) * (Pτ * cτ) * W i +
      2 ^ a₁ * K * (|A| * (Cc + 1)) * cτ * W i =
      |A| * (2 ^ a₁ * K * (Cc + 1) * (Pτ * cτ + cτ)) * W i := by ring
  linarith [b0, b1]

end SolutionConstruction
end Ring
end EulerBlowup
