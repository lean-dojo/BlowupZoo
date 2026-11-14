/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb
import EulerBlowup.TowerData.CentreWeight

import EulerBlowup.Geometry.Objects
import EulerBlowup.TowerData.State
import EulerBlowup.SolutionConstruction.ForceSum
public import EulerBlowup.SolutionConstruction.LayerRows.SiteRows
public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.RingTheory.PiTensorProduct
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The time regularity record

The record `TimeRegR` of what the time regularity of the ring tower gives at each order: rows of
the control, the base and the layers, the residuals, the sites, the backgrounds and the fan. Also
proves a threshold lemma for coefficient rows (`mul_rpow_row_le_of_rpow_threshold`), the first
numerical step of `ringDesignExists` (`ringDesignExists_thrM_aux`), and the derivative and value
of the normal node component `⟨ξ_m, nodeRel m⟩` (`nodeRelN_deriv_bound_s_cyl_7_aux_phiDeriv`,
`nodeRelN_deriv_bound_s_cyl_7_aux_phiValue`).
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- What the time regularity of the ring tower gives at order `j`: rows of the control, the base and
the layers, the residuals, the sites, the backgrounds, the fan bounds, the nodes and the steering
fields. -/
structure TimeRegR (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (bp : Tower.RingBaseParams g)
    (T : Tower.TowerData g κc Pr) (j : ℕ) : Prop where
  /-- The control `ψ` has derivatives up to order `j + 1` at most `PsiBar`. -/
  control : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
    |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiBar T j'
  /-- Time rows of order up to `j + 1` of the base swirl, vorticity and velocity with the constants
  `CbaseRT`. -/
  base : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
      ENNReal.ofReal (CbaseRT Pr g bp κc T (PsiMax T) (XMax T) j' k) ∧
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
      ENNReal.ofReal (CbaseRT Pr g bp κc T (PsiMax T) (XMax T) j' k) ∧
    ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k
      (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g bp κc T (PsiMax T) (XMax T) j' k)
  /-- Uniform time rows of order up to `j` of each layer swirl, vorticity and velocity. -/
  layers_plain : ∀ m, 1 ≤ m → ∀ j' ≤ j, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.θL m τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.omL m τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (5 * g.r₀ / 8)) k
      (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.uL m τ y i else 0) t) ≤
        ENNReal.ofReal C
  /-- Time rows of order below `j` of the layer residuals `fGamma` and `fOmega` after the birth of
  the layer. -/
  forceRows : ∀ m, 1 ≤ m → ∀ j' : ℕ, j' + 1 ≤ j → ∀ k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
    T.pl.tIn m < t →
    cnorm k (SolutionConstruction.Designed.dtj j'
        (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m) t) ≤
      ENNReal.ofReal Φ ∧
    cnorm k (SolutionConstruction.Designed.dtj j'
      (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
        (Designed.GamL T) (Designed.omL T) m) t) ≤
      ENNReal.ofReal Φ
  /-- The gauge structure of the layer sites at order `j`. -/
  sites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T j
  /-- Every layer has a rate `L` between `SolutionConstruction.Reg.rate` and `Kb envU` for which its
  node backgrounds
  have time data. -/
  bg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m → ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
    L ≤ Kb * envU Cg T j m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L
  /-- The fan bounds at order `j + 1`. -/
  fan : FanBoundsR T (j + 1)
  /-- The conjugation factor and its product with `Omega` are smooth on each stage with weighted
  bounds `Mc` and `Mc σ_flat`. -/
  conjOm : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
    ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
      Kit.Weight.Bdd Mc (fun m ↦ T.pl.Ufan lam k m) j (T.conjFactor l') (Icc a' b') ∧
      Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun m ↦ T.pl.Ufan lam k m) j
        (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b')
  /-- The site rows `SiteRowsRing` at order `j` on every stage. -/
  siteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j
  /-- The reduced structure at order `j + 1`. -/
  reduced : SolutionConstruction.ReducedStruct T.pl (j + 1)
  /-- The centre `xc` is smooth on `[0, Tstar)`. -/
  node_smooth : ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar)
  /-- The centre has derivatives up to order `j + 1` at most `XBar`. -/
  node : ∀ j', 1 ≤ j' → j' ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
    ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XBar T j'
  /-- `XBar T 1 + 1 ≤ N 0`. -/
  node_base : XBar T 1 + 1 ≤ T.pl.N 0
  /-- Graded rows of the relative node position, pinned after `t_m` and growing before it. -/
  nodeRel : ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ j + 1 →
    j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
    (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
      (Kn * Snd Cg T j m) * (Kn * Rnd Cg T j m) ^ (j' - 1)) ∧
    (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
      (Kn * SndGrow Cg T j m) * (Kn * RndGrow Cg T j m) ^ (j' - 1))
  /-- Crude bounds on the derivatives of the relative node position. -/
  nodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ j + 1 → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
    T.pl.tIn m ≤ t →
    ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C
  /-- Graded rows of the normal node component `⟨ξ_m, nodeRel m⟩`. -/
  nodeRelN : ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → j ≤ (T.pl.P m).m0 → ∀ j', j' ≤ j + 1 →
    j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
    (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
      (Ici (T.pl.tIn m)) t| ≤
      (Kn * SndN T m) * (Kn * Rnd Cg T j m) ^ j') ∧
    (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
      (Ici (T.pl.tIn m)) t| ≤
      (Kn * SndNGrow Cg T m) * (Kn * RndGrow Cg T j m) ^ j')
  /-- Time rows of order up to `j` of the steering vorticity and velocity with the constants
  `EsteerKinR`. -/
  steerKin : ∀ j' ≤ j, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
    cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
      ENNReal.ofReal (EsteerKinR g bp η (PsiMax T) (XMax T) j' k) ∧
    ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
      ENNReal.ofReal (EsteerKinR g bp η (PsiMax T) (XMax T) j' k)
  /-- Time rows of order below `j` of the steering residuals with the constants `EsteerR`. -/
  steerRes : ∀ j' : ℕ, j' + 1 ≤ j → ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
    cnorm k (SolutionConstruction.Designed.dtj j' (Designed.fSteerPhi T) t) ≤
      ENNReal.ofReal (EsteerR g bp η (PsiMax T) (XMax T) j' k) ∧
    cnorm k (SolutionConstruction.Designed.dtj j' (Designed.rSt T) t) ≤
      ENNReal.ofReal (EsteerR g bp η (PsiMax T) (XMax T) j' k)
  /-- `C^k` bounds `CgamR` on the background swirl. -/
  gamBar_le : ∀ k : ℕ, cnorm k T.GamBar ≤ ENNReal.ofReal (CgamR g bp k)
  /-- The background swirl is smooth, compactly supported and has finite `C^k` norms. -/
  gamBar : ContDiff ℝ ∞ T.GamBar ∧ HasCompactSupport T.GamBar ∧ ∀ k : ℕ, cnorm k T.GamBar < ⊤

/-- The derivative of the normal node component `⟨ξ_m, nodeRel m⟩`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_phiDeriv (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k + 1) :
    ∀ t' ∈ Ico (T.pl.tIn m) (T.pl.t (k + 1)),
      HasDerivWithinAt (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (inner ℝ (T.pl.xi m t') (T.Vlt m t' (T.nodeRel m t')
          - (∑ l ∈ Finset.range (k + 2), if T.pl.tIn l ≤ t' then T.cwt l t' • T.pl.uL l t' 0 else 0)
          - (T.nbg m t').D t' (T.nodeRel m t')))
        (Ici (T.pl.tIn m)) t' := by
  intro t' ht'
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  set τ : ℝ := T.pl.t (k + 1)
  have hIτ : τ ∈ T.pl.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1)
    rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  obtain ⟨hDsel, hrun⟩ := hT.run k hk
  have hNK := hrun.nodeKin
  have hnode := hNK.nodes m hmk t' ⟨ht'.1, ht'.2.le⟩ (htIn0.trans ht'.1)
  have hcen := (hNK.centre t' ⟨htIn0.trans ht'.1, ht'.2.le⟩).mono (Icc_subset_Icc_left htIn0)
  have hrel : HasDerivWithinAt (T.nodeRel m)
      (T.Vlt m t' (T.nodeRel m t') - ∑ l ∈ Finset.range (k + 2),
        if T.pl.tIn l ≤ t' then T.cwt l t' • T.pl.uL l t' 0 else 0)
      (Icc (T.pl.tIn m) τ) t' := hnode.sub hcen
  obtain ⟨-, -, hPDE, -, -⟩ := hT.older (k + 1) (by omega) τ hIτ m hm hmk
  obtain ⟨R, hKin, -, Kc, hRH, -, -⟩ := hPDE
  obtain ⟨-, hξ, -⟩ := Tower.K1_xiN_transport_ring T m τ R hKin hRH.wf
  have hξ' := hξ t' ⟨ht'.1, ht'.2.le⟩
  have hprod := hξ'.inner ℝ hrel
  have hnhds : Icc (T.pl.tIn m) τ ∈ 𝓝[Ici (T.pl.tIn m)] t' := by
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds ht'.2)
  refine (hprod.mono_of_mem_nhdsWithin hnhds).congr_deriv ?_
  simp only [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
  ring

/-- The `ξ_m` component of the node velocity, minus the centre velocities and the linear term
`D nodeRel`, is minus the Taylor remainder of the background velocity minus the centre velocities of
the layers `l ≥ m`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_phiValue (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) (m : ℕ) (hm : 1 ≤ m) (τ t' : ℝ) (ht' : t' ∈ Ico (T.pl.tIn m) T.pl.Tstar)
    (hτ : t' ≤ τ) (hm_le : m ≤ k + 1) :
    inner ℝ (T.pl.xi m t') (T.Vlt m t' (T.nodeRel m t')
        - (∑ l ∈ Finset.range (k + 2), if T.pl.tIn l ≤ t' then T.cwt l t' • T.pl.uL l t' 0 else 0)
        - (T.nbg m t').D t' (T.nodeRel m t')) =
      - inner ℝ (T.pl.xi m t') ((T.nbg m τ).U t' (-T.nodeRel m t') - (T.nbg m τ).U t' 0
          - (fderiv ℝ ((T.nbg m τ).U t') 0) (-T.nodeRel m t'))
      - ∑ l ∈ Finset.Ico m (k + 2),
        (if T.pl.tIn l ≤ t' then T.cwt l t' * inner ℝ (T.pl.xi m t') (T.pl.uL l t' 0) else 0) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  have ht0 : 0 ≤ t' := htIn0.trans ht'.1
  have hU : ∀ x, (T.nbg m τ).U t' x = T.Vlt m t' (T.nodeRel m t' + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) τ) t' := by
    intro x; simp only [Tower.TowerData.nbg, min_eq_left hτ, max_eq_left ht'.1]
  have hD : fderiv ℝ ((T.nbg m τ).U t') 0 = (T.nbg m t').D t' := by
    rw [← (Tower.K0c_nbg_clamp T m τ t' hτ).1]; rfl
  have hvSt : T.vStS t' 0 = 0 := by
    unfold Tower.TowerData.vStS; rw [add_zero]
    exact nodeRelN_deriv_bound_s_cyl_7_aux_vSt0 NStar Cr Cg K hK χ₀ hχ η T hT
      (fun s hs ↦ (siteRows_of_nodeRows_ring_s_unq_2_aux_siteSmall NStar Cr Cg T hT hΘ s hs).trans
        (by linarith [g.r₀_pos])) t' ⟨ht0, ht'.2⟩
  have hold : ∀ l, l < m → (if T.pl.tIn l ≤ t' then T.cwt l t' • T.pl.uL l t' 0 else 0) =
      T.pl.uL l t' 0 := by
    intro l hl
    have htl : T.pl.tIn l ≤ t' := by
      refine le_trans ?_ ht'.1
      change T.pl.t (l - 1) ≤ T.pl.t (m - 1); exact hSF.t_strictMono.monotone (by omega)
    rw [ite_eq_left htl]
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · rw [T.cwt_zero_eq, one_smul]
    · rw [cwt_old_eq_one_ring NStar Cr Cg K hK χ₀ hχ η T hT l hl1 t' ?_ ht'.2, one_smul]
      refine le_trans ?_ ht'.1
      change T.pl.t l ≤ T.pl.t (m - 1); exact hSF.t_strictMono.monotone (by omega)
  have hsplit : (∑ l ∈ Finset.range (k + 2),
      if T.pl.tIn l ≤ t' then T.cwt l t' • T.pl.uL l t' 0 else 0) =
      (∑ l ∈ Finset.range m, T.pl.uL l t' 0) + ∑ l ∈ Finset.Ico m (k + 2),
        (if T.pl.tIn l ≤ t' then T.cwt l t' • T.pl.uL l t' 0 else 0) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) (by omega : m ≤ k + 2),
        ← Finset.range_eq_Ico]
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦ hold l (Finset.mem_range.mp hl)
  have hV0 : T.Vlt m t' 0 = ∑ l ∈ Finset.range m, T.pl.uL l t' 0 := by
    unfold Tower.TowerData.Vlt; rw [hvSt, zero_add]
  have hs2 : ∑ l ∈ Finset.Ico m (k + 2),
      inner ℝ (T.pl.xi m t') (if T.pl.tIn l ≤ t' then T.cwt l t' • T.pl.uL l t' 0 else 0) =
      ∑ l ∈ Finset.Ico m (k + 2),
        (if T.pl.tIn l ≤ t' then T.cwt l t' * inner ℝ (T.pl.xi m t') (T.pl.uL l t' 0) else 0) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp [inner_smul_right]
  rw [hsplit, hU, hU, hD]
  simp only [add_neg_cancel, add_zero, map_neg, inner_sub_right, inner_add_right,
      inner_neg_right, hV0, inner_sum, hs2]
  ring

/-- Size facts on `σ_flat`, `envU` and `ψ₀` for a layer: `σ_flat` is at most a constant times
`√(κc P) N^(β/2)` and at least `√(3.2 κc N^β)`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_layerFacts (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (Kσ : ℝ)
    (hKσ : ∀ m, 1 ≤ m → 10 / T.pl.psi0 m ≤ T.gaugeL Cg m →
      T.pl.sigmaFlat m ≤ Kσ * Real.sqrt (T.gaugeL Cg m) * T.pl.N m ^ ((T.pl.P m).β / 2))
    (j l : ℕ) (hl : 1 ≤ l) (hcapl : j ≤ (T.pl.P l).m0) (hγ : 10 / T.pl.psi0 l ≤ T.gaugeL Cg l) :
    1 ≤ T.pl.N l ∧ 0 < (T.pl.P l).β ∧ (T.pl.P l).β ≤ 1 / 80 ∧
    ((j : ℝ) + 1) * (T.pl.P l).β ≤ 3 / 20 ∧
    1 ≤ T.gaugeL Cg l ∧ T.gaugeL Cg l ≤ T.pl.N l ^ ((T.pl.P l).β / 4) ∧
    0 ≤ T.pl.sigmaFlat l ∧ T.pl.sigmaFlat l ≤ (Kσ / Real.sqrt κc) * Real.sqrt (κc * T.gaugeL Cg l) *
      T.pl.N l ^ ((T.pl.P l).β / 2) ∧
    0 ≤ envU Cg T j l ∧ envU Cg T j l ≤ T.pl.N l ^ ((T.pl.P l).β / 8) ∧
    0 ≤ T.pl.psi0 (l + 1) ∧ T.pl.psi0 (l + 1) ≤ 1 ∧ 3.2 * κc * T.pl.N l ^ (T.pl.P l).β ≤
      T.pl.sigmaFlat l ^ 2 := by
  have hκ := hT.kpos
  obtain ⟨hNe, _, _, hGN4, -, hunit⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle l hl
  obtain ⟨-, _, hG1, _⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hΘ.cg l hl
  have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < T.pl.N l := zero_lt_one.trans_le hN1
  have hβ := (T.pl.P l).β_pos
  obtain ⟨-, hβ80, -⟩ := (hT.state l hl).1.beta_dyadic l l hl le_rfl le_rfl
  have hm0 : (T.pl.P l).m0 = Tower.m0β (T.pl.P l).β := rfl
  have hjβ : ((j : ℝ) + 1) * (T.pl.P l).β ≤ 3 / 20 := by
    have h1 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul (T.pl.P l).β hβ
    have h2 : (j : ℝ) ≤ (Tower.m0β (T.pl.P l).β : ℕ) := by rw [← hm0]; exact_mod_cast hcapl
    have h3 : (j : ℝ) * (T.pl.P l).β ≤ (Tower.m0β (T.pl.P l).β : ℕ) * (T.pl.P l).β :=
      mul_le_mul_of_nonneg_right h2 hβ.le
    linarith
  have hGL : T.gaugeL Cg l ≤ T.pl.N l ^ ((T.pl.P l).β / 4) := hGN4
  have hcur := (SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1
  have hσ0 : 0 ≤ T.pl.sigmaFlat l := (hcur l).2.2.le
  have hσup : T.pl.sigmaFlat l ≤ (Kσ / Real.sqrt κc) * Real.sqrt (κc * T.gaugeL Cg l) * T.pl.N l ^
      ((T.pl.P l).β / 2) := by
    have h1 := hKσ l hl hγ
    have : (Kσ / Real.sqrt κc) * Real.sqrt (κc * T.gaugeL Cg l) =
        Kσ * Real.sqrt (T.gaugeL Cg l) := by
      rw [Real.sqrt_mul hκ.le]; field_simp
    rw [this]; exact h1
  obtain ⟨hE1, -⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
      hΘ.crle hΘ.cg j l hl
    (Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg j (T.pl.P l).β)
  have hE8 : envU Cg T j l ≤ T.pl.N l ^ ((T.pl.P l).β / 8) := by
    have hu := hunit j (by rw [← hm0]; exact hcapl)
    have h13 : 0 < T.pl.N l ^ (-(13 / 8 * (T.pl.P l).β)) := Real.rpow_pos_of_pos hN0 _
    have hpow : envU Cg T j l ^ (Tower.m0β (T.pl.P l).β + 1) ≤ T.pl.N l ^ ((T.pl.P l).β / 8) := by
      have h1 : envU Cg T j l ^ (Tower.m0β (T.pl.P l).β + 1) ≤
          T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) / T.pl.N l ^ (-(13 / 8 * (T.pl.P l).β)) :=
        (le_div_iff₀ h13).mpr hu
      have h2 : T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) / T.pl.N l ^ (-(13 / 8 * (T.pl.P l).β)) =
          T.pl.N l ^ ((T.pl.P l).β / 8) := by
        rw [div_eq_iff h13.ne', ← Real.rpow_add hN0]; ring_nf
      rw [h2] at h1; exact h1
    calc envU Cg T j l = envU Cg T j l ^ 1 := (pow_one _).symm
      _ ≤ envU Cg T j l ^ (Tower.m0β (T.pl.P l).β + 1) := pow_le_pow_right₀ hE1 (by omega)
      _ ≤ _ := hpow
  have hψ := (Tower.schedule_sizes_ring _ T Cg (l + 1) (hT.state (l + 1) (by omega))).1 (l + 1)
      (by omega) le_rfl
  have hσlo : 3.2 * κc * T.pl.N l ^ (T.pl.P l).β ≤ T.pl.sigmaFlat l ^ 2 := by
    have hA := nodeRelN_deriv_bound_s_cyl_7_aux_AflatLower NStar Cr Cg K hK χ₀ hχ η T hT l hl
    have hNl : T.pl.N l = (T.pl.P l).N := by
      change (if l = 0 then T.pl.base.N0 else (T.pl.P l).N) = _; rw [ite_eq_right (by omega)]
    rw [hNl]
    have : T.pl.sigmaFlat l ^ 2 = κc * T.pl.Aflat l := by
      change Real.sqrt (κc * T.pl.Aflat l) ^ 2 = _
      rw [Real.sq_sqrt (mul_nonneg hκ.le
          (zero_le_one.trans (SolutionConstruction.fan_err_rows_aux_Aflat_ge
            NStar T.pl hT.toCore l)))]
    rw [this]; nlinarith [hκ.le]
  exact ⟨hN1, hβ, hβ80, hjβ, hG1, hGL, hσ0, hσup, (zero_le_one.trans hE1), hE8, hψ.1.le,
      by linarith [hψ.2.1], hσlo⟩

/-- A sequence halving after `m + 1` sums to at most twice its first term. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_geomSumIco (a : ℕ → ℝ) (m : ℕ) (B : ℝ) (ha0 : ∀ l, 0 ≤ a l)
    (hfirst : a (m + 1) ≤ B)
    (hstep : ∀ l, m + 1 ≤ l → a (l + 1) ≤ a l / 2) : ∀ K, ∑ l ∈ Finset.Ico (m + 1) K,
      a l ≤ 2 * B := by
  have hB : 0 ≤ B := (ha0 _).trans hfirst
  have key : ∀ K, m + 2 ≤ K → ∑ l ∈ Finset.Ico (m + 1) K, a l ≤ 2 * B - a (K - 1) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases Nat.lt_or_ge K (m + 2) with hlt | hge
      · have hKm : K = m + 1 := by omega
        subst hKm
        rw [Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty]
        simp only [Nat.add_sub_cancel]; linarith
      · rw [Finset.sum_Ico_succ_top (by omega)]
        have := ih hge
        have := hstep (K - 1) (by omega)
        rw [show K - 1 + 1 = K by omega] at this
        simp only [Nat.add_sub_cancel]; linarith
  intro K
  rcases Nat.lt_or_ge K (m + 2) with hlt | hge
  · rcases Nat.lt_or_ge K (m + 1) with h1 | h1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; linarith
    · have : K = m + 1 := by omega
      subst this; rw [Finset.Ico_self, Finset.sum_empty]; linarith
  · exact (key K hge).trans (by linarith [ha0 (K - 1)])

set_option maxHeartbeats 400000 in
-- 232867 heartbeats: 12 `nlinarith`, 8 `positivity`, 8 `linarith`; 99-line proof, 7-line statement
/-- Numerical step of `ringDesignExists`: `P_k N_k^(-2+2β) P_k + P_1 N_1^(-2+2β₁) P_1` is at most
`10⁻¹⁴ ψ ϖ` and `10⁻¹² ψ`. -/
theorem ringDesignExists_thrM_aux (Nk N1 Pk P1 β β1 ψ ϖ : ℝ)
    (hNk1 : 1 ≤ Nk) (hN11 : 1 ≤ N1)
    (hPk1 : 1 ≤ Pk) (hP11 : 1 ≤ P1) (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hβ1' : β1 ≤ 1 / 80)
    (hdk : 1e13 * Pk ^ 4 ≤ Nk ^ (β / 4)) (hd1 : 1e13 * P1 ^ 4 ≤ N1 ^ (β1 / 4)) (hlad : Nk ^ 2 ≤ N1)
    (hψfl : Nk ^ (-(β / 2)) ≤ ψ * Pk) (hϖ : 316 * ψ ≤ ϖ) :
    Pk * (Nk ^ (-2 + 2 * β) * Pk) + P1 * (N1 ^ (-2 + 2 * β1) * P1) ≤ 1e-14 * ψ * ϖ ∧
      Pk * (Nk ^ (-2 + 2 * β) * Pk) + P1 * (N1 ^ (-2 + 2 * β1) * P1) ≤ 1e-12 * ψ := by
  have hN1 : 0 < N1 := by positivity
  have hNk : 0 < Nk := by positivity
  have hNkb : 0 < Nk ^ (-(β / 2)) := Real.rpow_pos_of_pos hNk _
  have hψpos : 0 < ψ := by nlinarith
  have hka : Pk * (Nk ^ (-2 + 2 * β) * Pk) * (Pk ^ 2 * Nk ^ β) ≤ 1e-13 := by
    have e : Pk * (Nk ^ (-2 + 2 * β) * Pk) * (Pk ^ 2 * Nk ^ β) = Pk ^ 4 * Nk ^ (-2 + 3 * β) := by
      rw [show (-2 + 3 * β) = (-2 + 2 * β) + β by ring, Real.rpow_add hNk (-2 + 2 * β) β]; ring
    rw [e]
    have h1 : Pk ^ 4 * Nk ^ (-2 + 3 * β) ≤ (1e-13 * Nk ^ (β / 4)) * Nk ^ (-2 + 3 * β) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNk.le _)
    have h2 : (1e-13 * Nk ^ (β / 4)) * Nk ^ (-2 + 3 * β) = 1e-13 * Nk ^ (β / 4 + (-2 + 3 * β)) := by
      rw [Real.rpow_add hNk (β / 4) (-2 + 3 * β)]; ring
    have h3 : Nk ^ (β / 4 + (-2 + 3 * β)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hNk1 (by nlinarith)
    nlinarith
  have hP4 : Pk ^ 4 ≤ Nk ^ (β / 4) := by nlinarith [Real.rpow_nonneg hNk.le (β / 4)]
  have hP2 : Pk ^ 2 ≤ Nk ^ (β / 4) := (pow_le_pow_right₀ hPk1 (by norm_num)).trans hP4
  have hP1' : Pk ≤ Nk ^ (β / 4) := le_trans (by nlinarith) hP2
  have hPNa : Pk ^ 2 * Nk ^ β ≤ Nk :=
    calc Pk ^ 2 * Nk ^ β ≤ Nk ^ (β / 4) * Nk ^ β := mul_le_mul_of_nonneg_right hP2
          (Real.rpow_nonneg hNk.le _)
      _ = Nk ^ (β / 4 + β) := by rw [← Real.rpow_add hNk (β / 4) β]
      _ ≤ Nk ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNk1 (by nlinarith)
      _ = Nk := Real.rpow_one _
  have hPNb : Pk * Nk ^ (β / 2) ≤ Nk :=
    calc Pk * Nk ^ (β / 2) ≤ Nk ^ (β / 4) * Nk ^ (β / 2) := mul_le_mul_of_nonneg_right hP1'
          (Real.rpow_nonneg hNk.le _)
      _ = Nk ^ (β / 4 + β / 2) := by rw [← Real.rpow_add hNk (β / 4) (β / 2)]
      _ ≤ Nk ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNk1 (by nlinarith)
      _ = Nk := Real.rpow_one _
  have hsqrt : Nk ≤ N1 ^ (1 / 2 : ℝ) :=
    calc Nk = (Nk ^ 2) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hNk.le]
      _ ≤ N1 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hlad (by norm_num)
  have hk1 : P1 * (N1 ^ (-2 + 2 * β1) * P1) * N1 ^ (1 / 2 : ℝ) ≤ 1e-13 := by
    have e : P1 * (N1 ^ (-2 + 2 * β1) * P1) * N1 ^ (1 / 2 : ℝ) =
        P1 ^ 2 * N1 ^ (-3 / 2 + 2 * β1) := by
      rw [show (-3 / 2 + 2 * β1) = (-2 + 2 * β1) + 1 / 2 by ring,
          Real.rpow_add hN1 (-2 + 2 * β1) (1 / 2)]; ring
    rw [e]
    have hP24 : P1 ^ 2 ≤ P1 ^ 4 := pow_le_pow_right₀ hP11 (by norm_num)
    have h1 : P1 ^ 2 * N1 ^ (-3 / 2 + 2 * β1) ≤ (1e-13 * N1 ^ (β1 / 4)) * N1 ^ (-3 / 2 + 2 * β1) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN1.le _)
    have h2 : (1e-13 * N1 ^ (β1 / 4)) * N1 ^ (-3 / 2 + 2 * β1) =
        1e-13 * N1 ^ (β1 / 4 + (-3 / 2 + 2 * β1)) := by
      rw [Real.rpow_add hN1 (β1 / 4) (-3 / 2 + 2 * β1)]; ring
    have h3 : N1 ^ (β1 / 4 + (-3 / 2 + 2 * β1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN11 (by nlinarith)
    nlinarith
  have hGk0 : 0 ≤ Pk * (Nk ^ (-2 + 2 * β) * Pk) := by positivity
  have hG10 : 0 ≤ P1 * (N1 ^ (-2 + 2 * β1) * P1) := by positivity
  have hψ1 : 1 ≤ ψ * (Pk * Nk ^ (β / 2)) := by
    have e : Nk ^ (-(β / 2)) * Nk ^ (β / 2) = 1 := by cas
    calc (1 : ℝ) = Nk ^ (-(β / 2)) * Nk ^ (β / 2) := e.symm
      _ ≤ (ψ * Pk) * Nk ^ (β / 2) := mul_le_mul_of_nonneg_right hψfl (Real.rpow_nonneg hNk.le _)
      _ = ψ * (Pk * Nk ^ (β / 2)) := by ring
  have hψ2 : 1 ≤ ψ ^ 2 * (Pk ^ 2 * Nk ^ β) := by
    have hh : (Nk ^ (β / 2)) ^ 2 = Nk ^ β := by cas
    have e : (ψ * (Pk * Nk ^ (β / 2))) ^ 2 = ψ ^ 2 * (Pk ^ 2 * Nk ^ β) := by
      rw [mul_pow, mul_pow, hh]
    rw [← e]; nlinarith
  set G := Pk * (Nk ^ (-2 + 2 * β) * Pk) + P1 * (N1 ^ (-2 + 2 * β1) * P1) with hG
  constructor
  · have hb : P1 * (N1 ^ (-2 + 2 * β1) * P1) * (Pk ^ 2 * Nk ^ β) ≤ 1e-13 :=
      (mul_le_mul_of_nonneg_left (hPNa.trans hsqrt) hG10).trans hk1
    have hL : G * (Pk ^ 2 * Nk ^ β) ≤ 2e-13 := by rw [hG, add_mul]; linarith
    have h3 : G ≤ 2e-13 * ψ ^ 2 := by
      have hG0 : 0 ≤ G := by positivity
      have e1 : G * 1 ≤ G * (ψ ^ 2 * (Pk ^ 2 * Nk ^ β)) := mul_le_mul_of_nonneg_left hψ2 hG0
      have e2 : G * (ψ ^ 2 * (Pk ^ 2 * Nk ^ β)) = (G * (Pk ^ 2 * Nk ^ β)) * ψ ^ 2 := by ring
      rw [mul_one, e2] at e1
      have := mul_le_mul_of_nonneg_right hL (sq_nonneg ψ)
      linarith
    have h4 : 1e-14 * ψ * (316 * ψ) ≤ 1e-14 * ψ * ϖ := mul_le_mul_of_nonneg_left hϖ (by positivity)
    linarith
  · have hb : P1 * (N1 ^ (-2 + 2 * β1) * P1) * (Pk * Nk ^ (β / 2)) ≤ 1e-13 :=
      (mul_le_mul_of_nonneg_left (hPNb.trans hsqrt) hG10).trans hk1
    have ha : Pk * (Nk ^ (-2 + 2 * β) * Pk) * (Pk * Nk ^ (β / 2)) ≤ 1e-13 := by
      have e : Pk * (Nk ^ (-2 + 2 * β) * Pk) * (Pk * Nk ^ (β / 2)) =
          Pk ^ 3 * Nk ^ (-2 + 5 / 2 * β) := by
        rw [show (-2 + 5 / 2 * β) = (-2 + 2 * β) + β / 2 by ring,
            Real.rpow_add hNk (-2 + 2 * β) (β / 2)]; ring
      rw [e]
      have hP34 : Pk ^ 3 ≤ Pk ^ 4 := pow_le_pow_right₀ hPk1 (by norm_num)
      have h1 : Pk ^ 3 * Nk ^ (-2 + 5 / 2 * β) ≤ (1e-13 * Nk ^ (β / 4)) * Nk ^ (-2 + 5 / 2 * β) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNk.le _)
      have h2 : (1e-13 * Nk ^ (β / 4)) * Nk ^ (-2 + 5 / 2 * β) =
          1e-13 * Nk ^ (β / 4 + (-2 + 5 / 2 * β)) := by
        rw [Real.rpow_add hNk (β / 4) (-2 + 5 / 2 * β)]; ring
      have h3 : Nk ^ (β / 4 + (-2 + 5 / 2 * β)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hNk1 (by nlinarith)
      nlinarith
    have hL : G * (Pk * Nk ^ (β / 2)) ≤ 2e-13 := by rw [hG, add_mul]; linarith
    have hG0 : 0 ≤ G := by positivity
    have e1 : G * 1 ≤ G * (ψ * (Pk * Nk ^ (β / 2))) := mul_le_mul_of_nonneg_left hψ1 hG0
    have e2 : G * (ψ * (Pk * Nk ^ (β / 2))) = (G * (Pk * Nk ^ (β / 2))) * ψ := by ring
    rw [mul_one, e2] at e1
    have := mul_le_mul_of_nonneg_right hL hψpos.le
    linarith

/-- A threshold `6 (|c| + 1) L ^ (|c| + m) ≤ N ^ a` bounds the coefficient row by
`N ^ (-(3 β / 2)) Pe σ N ^ e` whenever `a - 1 + 4 β ≤ e - 3 β / 2`. -/
theorem mul_rpow_row_le_of_rpow_threshold (N σ c Pe β L m a e : ℝ) (hN1 : 1 ≤ N)
    (hσ : 1 ≤ σ) (hPe : 1 ≤ Pe)
    (hβ : 0 < β) (hL1 : 1 ≤ L) (hm : 0 ≤ m) (hae : a + (-1 + 4 * β) ≤ e + -(3 * β / 2))
    (hthr : 6 * (|c| + 1) * L ^ (|c| + m) ≤ N ^ a) :
    c * L ^ c * (3.4 * σ * N ^ (-1 + 4 * β) +
      N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) ≤
      N ^ (-(3 * β / 2)) * Pe * σ * N ^ e := by
  have hN : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hLc : 0 ≤ L ^ c := Real.rpow_nonneg hL0.le _
  have hLm : 0 ≤ L ^ m := Real.rpow_nonneg hL0.le _
  have hbr0 : 0 ≤ 3.4 * σ * N ^ (-1 + 4 * β) +
      N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β)) := by positivity
  have hR : σ * N ^ (e + -(3 * β / 2)) ≤ N ^ (-(3 * β / 2)) * Pe * σ * N ^ e := by
    rw [Real.rpow_add hN e (-(3 * β / 2))]
    have h0 : 0 ≤ N ^ (-(3 * β / 2)) * σ * N ^ e := by positivity
    calc σ * (N ^ e * N ^ (-(3 * β / 2))) = (N ^ (-(3 * β / 2)) * σ * N ^ e) * 1 := by ring
      _ ≤ (N ^ (-(3 * β / 2)) * σ * N ^ e) * Pe := mul_le_mul_of_nonneg_left hPe h0
      _ = _ := by ring
  rcases le_or_gt c 0 with hc | hc
  · have : c * L ^ c * _ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hLc) hbr0
    exact this.trans (le_trans (by positivity) hR)
  · have hca : |c| = c := abs_of_pos hc
    rw [hca] at hthr
    have hLcm : L ^ c * L ^ m = L ^ (c + m) := by rw [← Real.rpow_add hL0]
    have hLc_le : L ^ c ≤ L ^ (c + m) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hp2 : N ^ β * N ^ (-1 + 2 * β) ≤ N ^ (-1 + 4 * β) := by
      rw [← Real.rpow_add hN]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hp3 : N ^ β * N ^ (-1 + 9 / 4 * β) ≤ N ^ (-1 + 4 * β) := by
      rw [← Real.rpow_add hN]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    set X := N ^ (-1 + 4 * β) with hX
    have hX0 : 0 ≤ X := Real.rpow_nonneg hN.le _
    have h1 :
        c * L ^ c * (3.4 * σ * X + N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) ≤
        σ * (6 * c * L ^ (c + m)) * X := by
      have hA : c * L ^ c * (3.4 * σ * X) ≤ σ * (3.4 * c * L ^ (c + m)) * X := by
        have := mul_le_mul_of_nonneg_left hLc_le hc.le
        have h0 : 0 ≤ σ * X := by positivity
        nlinarith
      have hB : c * L ^ c * (N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) ≤
          σ * (2 * c * L ^ (c + m)) * X := by
        have e : c * L ^ c * (N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) =
            c * (L ^ c * L ^ m) * (N ^ β * N ^ (-1 + 2 * β) +
              N ^ β * N ^ (-1 + 9 / 4 * β)) := by ring
        rw [e, hLcm]
        have h0 : 0 ≤ c * L ^ (c + m) := by positivity
        have h2 : c * L ^ (c + m) * (N ^ β * N ^ (-1 + 2 * β) + N ^ β * N ^ (-1 + 9 / 4 * β)) ≤
            c * L ^ (c + m) * (2 * X) :=
          mul_le_mul_of_nonneg_left (by linarith) h0
        have h3 : c * L ^ (c + m) * (2 * X) ≤ σ * (c * L ^ (c + m) * (2 * X)) :=
          le_mul_of_one_le_left (by positivity) hσ
        linarith
      have : σ * (3.4 * c * L ^ (c + m)) * X + σ * (2 * c * L ^ (c + m)) * X ≤
          σ * (6 * c * L ^ (c + m)) * X := by
        have h0 : 0 ≤ σ * (c * L ^ (c + m)) * X := by positivity
        nlinarith
      calc _ = c * L ^ c * (3.4 * σ * X) +
            c * L ^ c * (N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) := by ring
        _ ≤ _ := by linarith
    have h6 : 6 * c * L ^ (c + m) ≤ N ^ a := by linarith
    have h2 : σ * (6 * c * L ^ (c + m)) * X ≤ σ * N ^ a * X := by
      have h0 : 0 ≤ σ := by linarith
      have := mul_le_mul_of_nonneg_left h6 h0
      exact mul_le_mul_of_nonneg_right this hX0
    have h3 : σ * N ^ a * X ≤ σ * N ^ (e + -(3 * β / 2)) := by
      rw [hX, mul_assoc, ← Real.rpow_add hN]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Real.rpow_le_rpow_of_exponent_le hN1 hae
    linarith

end SolutionConstruction
end Ring
end EulerBlowup
