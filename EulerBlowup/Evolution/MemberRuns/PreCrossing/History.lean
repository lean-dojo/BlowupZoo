/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.HistoryDict
public import EulerBlowup.Evolution.StageLaws.InitialRun
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The stage equations before the crossing and the history of a run

We define `SolvesStagePre`: before the crossing the history of the run stays continuous and in the
region, solves the tower system with the window law `lawW` before the manoeuvre, and with the
open-loop law `lawO` from the manoeuvre start until the crossing. Along the run the fields, the
dressing coefficients and the node data built from the history are the recorded ones
(`run_solvesStagePre_aux_hist`, `run_solvesStagePre_aux_coef`, `run_solvesStagePre_aux_histL`), and
the velocity of the first `n` layers built from the history is the recorded flow `Vlt n`
(`run_solvesStagePre_aux_velL`).
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- Before the crossing the history of the run stays continuous and in the region, solves the tower
system with the window law `lawW` before the manoeuvre, and with the open-loop law `lawO` from the
manoeuvre start until the crossing. -/
structure SolvesStagePre {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k) : Prop where
  /-- The history is continuous on `[0, t₁]`. -/
  cont : ContinuousOn (historyOf T T' b k pn Γ.box.Tera) (Icc 0 t₁)
  /-- The history stays in the region of the frame. -/
  mem : ∀ s ∈ Icc 0 t₁, historyOf T T' b k pn Γ.box.Tera s ∈
    Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀
  /-- Between the stage time and the manoeuvre start the history solves the tower system with
  `lawW`. -/
  window : ∀ t ∈ Ioo (T.pl.t k) (min t₁ (T'.pl.manStart (k + 1))),
    HasDerivAt (historyOf T T' b k pn Γ.box.Tera)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')) t
  /-- From the manoeuvre start up to any time before the crossing the history solves the tower
  system with `lawO`. -/
  openLoop : ∀ (sv σv tEnd : ℝ), T'.pl.manStart (k + 1) ≤ tEnd → tEnd ≤ t₁ →
    (∀ s ∈ Ico 0 (T'.pl.slow k tEnd),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
    ∀ t ∈ Ioo (T'.pl.manStart (k + 1)) tEnd,
      HasDerivAt (historyOf T T' b k pn Γ.box.Tera)
        (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawO (frameOf T b k pn Γ.box.Tera)
            (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
              (Tower.TowerData.cwt T') t
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T')) t

/-- Along the run the recorded steering velocity and vorticity are those of the tower system at the
recorded centre and rate. -/
theorem run_solvesStagePre_aux_vSt {g : RingGeom} {κc : ℝ} {Pr : Profiles} (ηc : ℝ → ℝ)
    (T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (τ : ℝ)
    (hst : T'.SteerAlongRun ηc τ)
    (F : Frame g) (hrb : F.rbase = b) (Z : ℝ → E F) (υ : ℝ → ℝ) (s : ℝ) (hs : s ∈ Icc 0 τ)
    (hxc : xcOf F Z s = T'.xc s) (hυ : υ s = deriv T'.pl.ψ s) (y : R2) :
    T'.vSt s y = vStAt F Z υ s y ∧ T'.omSt s y = omStAt F Z υ s y := by
  obtain ⟨-, hst'⟩ := hst
  obtain ⟨hv, hom, -⟩ := hst' s hs
  set Φ : R2 → ℝ := fun w ↦ -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖w‖ * ‖w‖ ^ 2 / 2) with hΦ
  have hfun : ∀ y, ReducedSystem.vSt g ηc T'.xc T'.pl.ψ s y = vStAt F Z υ s y := by
    intro y
    have hin :
        (fun y' ↦ -deriv T'.pl.ψ s * g.rc T'.xc s * ReducedSystem.steerH ηc g.R₀ (y' - T'.xc s)) =
        fun y' ↦ Φ (y' - T'.xc s) := by
      funext y'
      simp only [hΦ, ReducedSystem.steerH, RingGeom.rc, hxc, hυ, hrb]
      rw [hηb _ (norm_nonneg _)]
      ring
    have hsc : Ring3D.rr g.r₀ y = g.rad (xcOf F Z s) + (y - xcOf F Z s) 1 := by
      rw [hxc]
      simp only [RingGeom.rad, Ring3D.rr, PiLp.sub_apply]
      ring
    change Ring3D.streamVel g.r₀ (ReducedSystem.PsiSt g ηc T'.xc T'.pl.ψ s) y =
        vSt F (υ s) (g.rad (xcOf F Z s)) (y - xcOf F Z s)
    rw [show ReducedSystem.PsiSt g ηc T'.xc T'.pl.ψ s = fun y' ↦ Φ (y' - T'.xc s) from hin]
    unfold Ring3D.streamVel vSt
    rw [hsc, neg_smul]
    congr 1
    change (g.rad (xcOf F Z s) + (y - xcOf F Z s) 1)⁻¹ • perpGrad (fun y' ↦ Φ (y' - T'.xc s)) y =
      (g.rad (xcOf F Z s) + (y - xcOf F Z s) 1)⁻¹ • perpGrad Φ (y - xcOf F Z s)
    congr 1
    unfold perpGrad
    rw [Layer.pd_comp_sub_const Φ (T'.xc s) 0,
        Layer.pd_comp_sub_const Φ (T'.xc s) 1, hxc]
  refine ⟨by rw [hv, hfun], ?_⟩
  rw [hom]
  change curl2 (ReducedSystem.vSt g ηc T'.xc T'.pl.ψ s) y =
      curl2 (vSt F (υ s) (g.rad (xcOf F Z s))) (y - xcOf F Z s)
  have hf2 : ReducedSystem.vSt g ηc T'.xc T'.pl.ψ s = fun y' ↦
      vSt F (υ s) (g.rad (xcOf F Z s)) (y' - xcOf F Z s) :=
    funext fun y' ↦ hfun y'
  rw [hf2]
  unfold curl2
  rw [show (fun y' : R2 ↦ vSt F (υ s) (g.rad (xcOf F Z s)) (y' - xcOf F Z s) 1) =
      fun y' ↦ (fun w ↦ vSt F (υ s) (g.rad (xcOf F Z s)) w 1) (y' - xcOf F Z s) from rfl,
    show (fun y' : R2 ↦ vSt F (υ s) (g.rad (xcOf F Z s)) (y' - xcOf F Z s) 0) =
      fun y' ↦ (fun w ↦ vSt F (υ s) (g.rad (xcOf F Z s)) w 0) (y' - xcOf F Z s) from rfl,
    Layer.pd_comp_sub_const (fun w ↦ vSt F (υ s) (g.rad (xcOf F Z s)) w 1) (xcOf F Z s) 0,
    Layer.pd_comp_sub_const (fun w ↦ vSt F (υ s) (g.rad (xcOf F Z s)) w 0) (xcOf F Z s) 1]

/-- On the run, the fields built from the history are the recorded layer fields. -/
theorem run_solvesStagePre_aux_hist {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (htk : T.pl.t k ≤ t₁) :
    (∀ s ∈ Icc 0 t₁,
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') 0).Gam s = fun x ↦ T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') 0).om s = fun x ↦ T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') 0).v s = fun x ↦ T'.pl.uL 0 s (x + T'.nodeRel 0 s))) ∧
    (∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') s y) ∧
    ∀ n, n + 1 ≤ k + 1 →
      (∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).U s = (runBgR Pr T' (n + 1) Γ.box.Tera).U s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).Th s = (runBgR Pr T' (n + 1) Γ.box.Tera).Th s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).Om s = (runBgR Pr T' (n + 1) Γ.box.Tera).Om s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).xc s = T'.node (n + 1) s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).xcdot s = (runBgR Pr T' (n + 1) Γ.box.Tera).xcdot s) ∧
      (∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).Gam s = fun x ↦ T'.pl.θL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).om s = fun x ↦ T'.pl.omL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).v s = fun x ↦
              T'.pl.uL (n + 1) s (x + T'.nodeRel (n + 1) s))) := by
  obtain ⟨hA, -, -, htk₁, -, -, -, -, -, -, -, -, -, -, hkin, -, hsteer, hreal, hNK, -⟩ := hrun
  have hAp := hA.pl
  have ht₁T : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hFk : (frameOf T b k pn Γ.box.Tera).k = k := rfl
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T'.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T'.pl.t (j - 1); exact ((hAp.times (j - 1) (by omega)).1).symm
  have hmono := hΓ.frameOK.tIn_mono
  have hle : ∀ m, m ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn m ≤ t₁ := fun m hm ↦
    (hmono m (k + 1) hm).trans (by rw [hFtIn (k + 1) le_rfl]; exact htk₁)
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 - 1 : ℕ) = 0 from rfl, ← (hAp.times 0 (Nat.zero_le _)).1]; exact hB.t_zero
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
  have hera : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ t₁ := fun m hm ↦ by
    rw [← htInTT m hm]; exact (htInle m hm).trans htk
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T'.pl.tIn m := fun m hm ↦ by grind
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s :=
        fun m hm s hs ↦
    hNK.nodes m hm s hs ((htIn0 m hm).trans hs.1)
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hok : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁, g.NodeOK (T'.node m s) :=
    fun m hm s hs ↦ by
    have h :=
      (hΓ.mem s ⟨(htIn0 m hm).trans hs.1, hs.2⟩ (Metric.mem_closedBall_self hΓ.r_pos.le)).2.2.2.2.1
          ⟨m, by change m < k + 2; omega⟩
    have e := (hreads s).2.2.2.2.1 ⟨m, by show m < k + 2; omega⟩
    have h' : g.NodeOK (T'.node m (max s (T.pl.tIn m))) := (congrArg g.NodeOK e).mp h
    have hs' : T.pl.tIn m ≤ s := by rw [htInTT m hm]; exact hs.1
    rwa [max_eq_left hs'] at h'
  have hκ27 : 0 < κc := by
    rw [hB.kapC_eq]; change 0 < kappa0 g b.Gbar0; unfold kappa0
    exact div_pos (mul_pos two_pos b.Gbar0_pos) (pow_pos g.r₀_pos 3)
  have hrad27 : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁, 0 < g.rad (T'.node m s) :=
    fun m hm s hs ↦ by
    have hx := hok m hm s hs
    have h1 : |T'.node m s 1| ≤ ‖T'.node m s‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T'.node m s) 1
    have h2 := g.R₀_le; have h3 := g.r₀_pos
    unfold RingGeom.NodeOK at hx
    change 0 < g.r₀ + T'.node m s 1
    have := neg_abs_le (T'.node m s 1); linarith
  have hvc27 : ∀ m, m ≤ k + 1 →
      ContinuousOn (fun s ↦ T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) :=
    fun m hm ↦ hNK.nodes_cont m hm
  have hvSt : ∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
      (rateHist T') s y :=
    fun s hs y ↦ run_solvesStagePre_aux_vSt ηc T' b hηb t₁ hsteer (frameOf T b k pn Γ.box.Tera) rfl
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s hs (hreads s).2.2.2.1 rfl y
  have hbase : (frameOf T b k pn Γ.box.Tera).base = T'.pl.base := hAp.base.symm
  have hbase0 : ∀ s ∈ Icc 0 t₁,
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).Gam s = fun x ↦
        T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).om s = fun x ↦
        T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).v s = fun x ↦
        T'.pl.uL 0 s (x + T'.nodeRel 0 s)) :=
    fun s hs ↦ baseLF_eq_base (frameOf T b k pn Γ.box.Tera) Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b Cg
      hB (historyOf T T' b k pn Γ.box.Tera) (rateHist T') hbase rfl s hs.1
      (hreads s).1 (hreads s).2.1 (hreads s).2.2.1 (hreads s).2.2.2.1
      (by
        refine ((hreads s).2.2.2.2.1 ⟨0, by omega⟩).trans ?_
        change T'.node 0 (max s (T.pl.tIn 0)) = T'.node 0 s
        rw [ht00, max_eq_left hs.1])
  refine ⟨hbase0, hvSt, ?_⟩
  refine history_fields (frameOf T b k pn Γ.box.Tera) Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b t₁
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (k + 1) le_rfl hbase rfl hB.GamBar_eq
    (fun m _ hm ↦ ?_) (fun m hm ↦ ?_) (fun m _ hm ↦ ?_)
      (hΓ.frameOK.tIn_mem 1 (by change 1 ≤ k + 1; omega)).1 hmono hle
    (fun j hj s _ ↦ ?_) (fun i hi s _ ↦ ?_) (fun i hi s _ ↦ ?_) (fun i hi s _ ↦ ?_) hvSt hbase0
    (fun m h1 hm ↦
      (runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' m t₁ Γ.box.Tera (hera m hm) ht₁T (hnodes m hm)
      hκ27 (htIn0 m hm) (hrad27 m hm) (hvc27 m hm) (hreal m h1 hm)).1)
    (fun m h1 hm ↦ (hkin m h1 hm).2.2)
  · change (if m ≤ k then T.pl.P m else pn) = T'.pl.P m
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk]; exact ((hAp.params m hmk).1).symm
    · rw [ite_eq_right hmk, show m = k + 1 by omega]; exact hΓ.pn_eq.symm
  · rw [hFtIn m hm, htInTT m hm]
  · change T.pl.frameAt (min m (k + 1)) = T'.pl.frameAt m
    rw [min_eq_left hm]
    have ht : T.pl.tIn m = T'.pl.tIn m := htInTT m hm
    have hle' : T.pl.tIn m ≤ T.pl.t k := by
      have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
    unfold Tower.TowerData.frameAt
    split_ifs with h1'
    · simp
    · have hX := ((hAp.fields (m - 1) (by omega) (T.pl.tIn m) hle').2.2.2)
      rw [← ht, hX]
  · rw [(hreads s).2.2.2.2.1 j, hFtIn j.val hj]
  · change Analysis.jet _ (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) =
      Analysis.jet _ (T'.pl.X (i.val + 1) (max s ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1))))
    rw [hFtIn (i.val + 1) hi]
  · change T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
    rw [hFtIn (i.val + 1) hi]
  · change T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
    rw [hFtIn (i.val + 1) hi]

/-- On the run, the dressing coefficients built from the history are those of the node recipes. -/
theorem run_solvesStagePre_aux_coef {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (htk : T.pl.t k ≤ t₁) :
    ∀ n (hn : n + 1 ≤ k + 1), ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (n + 1)).M (T'.nbg (n + 1) t₁),
      T'.IsKinOnRing (n + 1) t₁ R → ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        (recipeOps g Pr κc χ₀ hχ).ad ((frameOf T b k pn Γ.box.Tera).P (n + 1))
            (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k pn Γ.box.Tera)
              (rateHist T') (n + 1)) (kinOf (frameOf T b k pn Γ.box.Tera)
                (historyOf T T' b k pn Γ.box.Tera) ⟨n, by change n < k + 1; omega⟩) s = R.ad s ∧
        (recipeOps g Pr κc χ₀ hχ).bd ((frameOf T b k pn Γ.box.Tera).P (n + 1))
            (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k pn Γ.box.Tera)
              (rateHist T') (n + 1)) (kinOf (frameOf T b k pn Γ.box.Tera)
                (historyOf T T' b k pn Γ.box.Tera) ⟨n, by change n < k + 1; omega⟩) s = R.bd s := by
  obtain ⟨hA, -, -, htk₁, -, -, -, -, -, -, -, -, -, -, hkin, -, hsteer, hreal, hNK, -⟩ := hrun
  have hAp := hA.pl
  have ht₁T : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hFk : (frameOf T b k pn Γ.box.Tera).k = k := rfl
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T'.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T'.pl.t (j - 1); exact ((hAp.times (j - 1) (by omega)).1).symm
  have hmono := hΓ.frameOK.tIn_mono
  have hle : ∀ m, m ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn m ≤ t₁ := fun m hm ↦
    (hmono m (k + 1) hm).trans (by rw [hFtIn (k + 1) le_rfl]; exact htk₁)
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 - 1 : ℕ) = 0 from rfl, ← (hAp.times 0 (Nat.zero_le _)).1]; exact hB.t_zero
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
  have hera : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ t₁ := fun m hm ↦ by
    rw [← htInTT m hm]; exact (htInle m hm).trans htk
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T'.pl.tIn m := fun m hm ↦ by grind
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s :=
        fun m hm s hs ↦
    hNK.nodes m hm s hs ((htIn0 m hm).trans hs.1)
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hok : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁, g.NodeOK (T'.node m s) :=
    fun m hm s hs ↦ by
    have h :=
      (hΓ.mem s ⟨(htIn0 m hm).trans hs.1, hs.2⟩ (Metric.mem_closedBall_self hΓ.r_pos.le)).2.2.2.2.1
          ⟨m, by change m < k + 2; omega⟩
    have e := (hreads s).2.2.2.2.1 ⟨m, by show m < k + 2; omega⟩
    have h' : g.NodeOK (T'.node m (max s (T.pl.tIn m))) := (congrArg g.NodeOK e).mp h
    have hs' : T.pl.tIn m ≤ s := by rw [htInTT m hm]; exact hs.1
    rwa [max_eq_left hs'] at h'
  have hκ27 : 0 < κc := by
    rw [hB.kapC_eq]; change 0 < kappa0 g b.Gbar0; unfold kappa0
    exact div_pos (mul_pos two_pos b.Gbar0_pos) (pow_pos g.r₀_pos 3)
  have hrad27 : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁, 0 < g.rad (T'.node m s) :=
    fun m hm s hs ↦ by
    have hx := hok m hm s hs
    have h1 : |T'.node m s 1| ≤ ‖T'.node m s‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T'.node m s) 1
    have h2 := g.R₀_le; have h3 := g.r₀_pos
    unfold RingGeom.NodeOK at hx
    change 0 < g.r₀ + T'.node m s 1
    have := neg_abs_le (T'.node m s 1); linarith
  have hvc27 : ∀ m, m ≤ k + 1 →
      ContinuousOn (fun s ↦ T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) :=
    fun m hm ↦ hNK.nodes_cont m hm
  have hvSt : ∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
      (rateHist T') s y :=
    fun s hs y ↦ run_solvesStagePre_aux_vSt ηc T' b hηb t₁ hsteer (frameOf T b k pn Γ.box.Tera) rfl
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s hs (hreads s).2.2.2.1 rfl y
  have hbase : (frameOf T b k pn Γ.box.Tera).base = T'.pl.base := hAp.base.symm
  have hbase0 : ∀ s ∈ Icc 0 t₁,
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).Gam s = fun x ↦
        T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).om s = fun x ↦
        T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).v s = fun x ↦
        T'.pl.uL 0 s (x + T'.nodeRel 0 s)) :=
    fun s hs ↦ baseLF_eq_base (frameOf T b k pn Γ.box.Tera) Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b Cg
      hB (historyOf T T' b k pn Γ.box.Tera) (rateHist T') hbase rfl s hs.1
      (hreads s).1 (hreads s).2.1 (hreads s).2.2.1 (hreads s).2.2.2.1
      (by
        refine ((hreads s).2.2.2.2.1 ⟨0, by omega⟩).trans ?_
        change T'.node 0 (max s (T.pl.tIn 0)) = T'.node 0 s
        rw [ht00, max_eq_left hs.1])
  refine history_coeffs (frameOf T b k pn Γ.box.Tera) Kop Pr χ₀ hχ T' b t₁
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (k + 1) le_rfl hbase rfl hB.GamBar_eq
    (fun m _ hm ↦ ?_) (fun m _ hm ↦ ?_) (fun m hm ↦ ?_) (fun m _ hm ↦ ?_)
      (hΓ.frameOK.tIn_mem 1 (by change 1 ≤ k + 1; omega)).1 hmono hle
    (fun j hj s _ ↦ ?_) (fun i hi s _ ↦ ?_) (fun i hi s _ ↦ ?_) (fun i hi s _ ↦ ?_) hvSt hbase0
    (fun m h1 hm ↦
      (runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' m t₁ Γ.box.Tera (hera m hm) ht₁T (hnodes m hm)
      hκ27 (htIn0 m hm) (hrad27 m hm) (hvc27 m hm) (hreal m h1 hm)).1)
    (fun m h1 hm ↦ (hkin m h1 hm).2.2)
  · change (if m ≤ k then T.pl.P m else pn) = T'.pl.P m
    rw [ite_eq_left (by omega)]; exact ((hAp.params m (by omega)).1).symm
  · refine congrArg LayerParams.M ?_
    change (if m ≤ k then T.pl.P m else pn) = T'.pl.P m
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk]; exact ((hAp.params m hmk).1).symm
    · rw [ite_eq_right hmk, show m = k + 1 by omega]; exact hΓ.pn_eq.symm
  · rw [hFtIn m hm, htInTT m hm]
  · change T.pl.frameAt (min m (k + 1)) = T'.pl.frameAt m
    rw [min_eq_left hm]
    have ht : T.pl.tIn m = T'.pl.tIn m := htInTT m hm
    have hle' : T.pl.tIn m ≤ T.pl.t k := by
      have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
    unfold Tower.TowerData.frameAt
    split_ifs with h1'
    · simp
    · have hX := ((hAp.fields (m - 1) (by omega) (T.pl.tIn m) hle').2.2.2)
      rw [← ht, hX]
  · rw [(hreads s).2.2.2.2.1 j, hFtIn j.val hj]
  · change Analysis.jet _ (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) =
      Analysis.jet _ (T'.pl.X (i.val + 1) (max s ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1))))
    rw [hFtIn (i.val + 1) hi]
  · change T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
    rw [hFtIn (i.val + 1) hi]
  · change T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
    rw [hFtIn (i.val + 1) hi]

/-- The history dictionary for the first `L` layers: backgrounds, nodes and node velocities are
those of the recorded tower. -/
theorem run_solvesStagePre_aux_histL {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Γ : StepConsts k) (t₁ tlow : ℝ) (L : ℕ) (hL : L ≤ k + 1)
    (hF : FrameOK (frameOf T b k pn Γ.box.Tera) κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀)
    (ht₁T : t₁ ≤ Γ.box.Tera) (htlow : tlow < t₁)
    (hins : ∀ m, m ≤ L → T.pl.tIn m ≤ tlow) (ht00 : T.pl.tIn 0 = 0)
    (htInTT : ∀ j, j ≤ L → T.pl.tIn j = T'.pl.tIn j)
    (hbase : T.pl.base = T'.pl.base)
    (hP : ∀ m, 1 ≤ m → m ≤ L → (frameOf T b k pn Γ.box.Tera).P m = T'.pl.P m)
    (hfr : ∀ m, 1 ≤ m → m ≤ L → T.pl.frameAt m = T'.pl.frameAt m)
    (hB : T'.BaseOKRing Cg b) (hsteer : T'.SteerAlongRun ηc t₁)
    (hreal : ∀ m, 1 ≤ m → m ≤ L → T'.RealisedAtRing Kop χ₀ m t₁)
    (hcocy : ∀ m, 1 ≤ m → m ≤ L → ∀ s ∈ Icc (T'.pl.tIn m) t₁, ∀ t' ∈ Icc (T'.pl.tIn m) t₁,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (hnodes : ∀ m, m ≤ L → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s)
    (hnc : ∀ m, m ≤ L → ContinuousOn (fun u ↦ T'.Vlt m u (T'.nodeRel m u)) (Icc (T'.pl.tIn m) t₁))
    (hokn : ∀ j, j ≤ L → ∀ u ∈ Icc 0 t₁, g.NodeOK (T'.node j (max u (T.pl.tIn j)))) :
    (∀ s ∈ Icc 0 t₁,
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') 0).Gam s = fun x ↦ T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') 0).om s = fun x ↦ T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') 0).v s = fun x ↦ T'.pl.uL 0 s (x + T'.nodeRel 0 s))) ∧
    (∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') s y) ∧
    (∀ n, n + 1 ≤ L →
      (∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).U s = (runBgR Pr T' (n + 1) Γ.box.Tera).U s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).Th s = (runBgR Pr T' (n + 1) Γ.box.Tera).Th s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).Om s = (runBgR Pr T' (n + 1) Γ.box.Tera).Om s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).xc s = T'.node (n + 1) s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).xcdot s = (runBgR Pr T' (n + 1) Γ.box.Tera).xcdot s) ∧
      (∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).Gam s = fun x ↦ T'.pl.θL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).om s = fun x ↦ T'.pl.omL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
            (rateHist T') (n + 1)).v s = fun x ↦ T'.pl.uL (n + 1) s (x + T'.nodeRel (n + 1) s)))) ∧
    (∀ n (hn : n + 1 ≤ L), ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (n + 1)).M (T'.nbg (n + 1) t₁),
      T'.IsKinOnRing (n + 1) t₁ R → ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        (recipeOps g Pr κc χ₀ hχ).ad ((frameOf T b k pn Γ.box.Tera).P (n + 1))
          (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1))
            (kinOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) ⟨n,
              by change n < k + 1; omega⟩) s = R.ad s ∧
        (recipeOps g Pr κc χ₀ hχ).bd ((frameOf T b k pn Γ.box.Tera).P (n + 1))
          (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1))
            (kinOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) ⟨n,
              by change n < k + 1; omega⟩) s = R.bd s) := by
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have hmono := hF.tIn_mono
  have hle : ∀ m, m ≤ L → (frameOf T b k pn Γ.box.Tera).tIn m ≤ t₁ := fun m hm ↦ by grind
  have hera : ∀ m, m ≤ L → T'.pl.tIn m < t₁ := fun m hm ↦ by grind
  have htIn0 : ∀ m, m ≤ L → 0 ≤ T'.pl.tIn m := fun m hm ↦ by grind
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hκ27 : 0 < κc := by
    rw [hB.kapC_eq]; change 0 < kappa0 g b.Gbar0; unfold kappa0
    exact div_pos (mul_pos two_pos b.Gbar0_pos) (pow_pos g.r₀_pos 3)
  have hrad27 : ∀ m, m ≤ L → ∀ s ∈ Icc (T'.pl.tIn m) t₁, 0 < g.rad (T'.node m s) :=
    fun m hm s hs ↦ by
    have hx := hokn m hm s ⟨(htIn0 m hm).trans hs.1, hs.2⟩
    rw [max_eq_left (show T.pl.tIn m ≤ s by rw [htInTT m hm]; exact hs.1)] at hx
    have h1 : |T'.node m s 1| ≤ ‖T'.node m s‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T'.node m s) 1
    have h2 := g.R₀_le; have h3 := g.r₀_pos
    unfold RingGeom.NodeOK at hx
    change 0 < g.r₀ + T'.node m s 1
    have := neg_abs_le (T'.node m s 1); linarith
  have hvSt : ∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
      (rateHist T') s y :=
    fun s hs y ↦ run_solvesStagePre_aux_vSt ηc T' b hηb t₁ hsteer (frameOf T b k pn Γ.box.Tera) rfl
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s hs (hreads s).2.2.2.1 rfl y
  have hbase' : (frameOf T b k pn Γ.box.Tera).base = T'.pl.base := hbase
  have hbase0 : ∀ s ∈ Icc 0 t₁,
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).Gam s = fun x ↦
        T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).om s = fun x ↦
        T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') 0).v s = fun x ↦
        T'.pl.uL 0 s (x + T'.nodeRel 0 s)) :=
    fun s hs ↦ baseLF_eq_base (frameOf T b k pn Γ.box.Tera) Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b Cg
      hB (historyOf T T' b k pn Γ.box.Tera) (rateHist T') hbase' rfl s hs.1
      (hreads s).1 (hreads s).2.1 (hreads s).2.2.1 (hreads s).2.2.2.1
      (by
        refine ((hreads s).2.2.2.2.1 ⟨0, by omega⟩).trans ?_
        change T'.node 0 (max s (T.pl.tIn 0)) = T'.node 0 s
        rw [ht00, max_eq_left hs.1])
  have hRR : ∀ m, 1 ≤ m → m ≤ L →
      RunRealised Kop Pr (recipeOps g Pr κc χ₀ hχ) T' m t₁ (frameOf T b k pn Γ.box.Tera).horizon :=
    fun m h1 hm ↦
    (runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' m t₁ Γ.box.Tera (hera m hm).le ht₁T (hnodes m hm)
      hκ27 (htIn0 m hm) (hrad27 m hm) (hnc m hm) (hreal m h1 hm)).1
  have hP' := hP
  have htIn' : ∀ m, m ≤ L → (frameOf T b k pn Γ.box.Tera).tIn m = T'.pl.tIn m := fun m hm ↦ by
    rw [hFtIn m (by omega), htInTT m hm]
  have hfr' : ∀ m, 1 ≤ m → m ≤ L → (frameOf T b k pn Γ.box.Tera).frame m = T'.pl.frameAt m :=
    fun m h1 hm ↦ by
    change T.pl.frameAt (min m (k + 1)) = T'.pl.frameAt m
    rw [min_eq_left (by omega)]; exact hfr m h1 hm
  have ht01 : 0 ≤ (frameOf T b k pn Γ.box.Tera).tIn 1 :=
    (hF.tIn_mem 1 (by change 1 ≤ k + 1; omega)).1
  have hnode' : ∀ (j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2)), j.val ≤ L → ∀ s ∈ Icc 0 t₁,
      ((historyOf T T' b k pn Γ.box.Tera) s).2.2.2.2.1 j =
        T'.node j.val (max s ((frameOf T b k pn Γ.box.Tera).tIn j.val)) := fun j _ s _ ↦ by
    have hj2 : j.val < k + 2 := j.isLt
    change T'.node j.val (max s (T.pl.tIn j.val)) =
        T'.node j.val (max s ((frameOf T b k pn Γ.box.Tera).tIn j.val))
    rw [hFtIn j.val (by omega)]
  have hXt' : ∀ (i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₁,
      (((historyOf T T' b k pn Γ.box.Tera) s).2.2.2.2.2 i).1 =
        Analysis.jet ((frameOf T b k pn Γ.box.Tera).P (i.val + 1)).M
        (T'.pl.X (i.val + 1) (max s ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)))) :=
    fun i hi s _ ↦ by
      change Analysis.jet _ (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) =
        Analysis.jet _ (T'.pl.X (i.val + 1) (max s ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1))))
      rw [hFtIn (i.val + 1) (by omega)]
  have hY' : ∀ (i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₁,
      (((historyOf T T' b k pn Γ.box.Tera) s).2.2.2.2.2 i).2.1 =
        T'.pl.Phi (i.val + 1) (max s ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)))
        ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) :=
    fun i hi s _ ↦ by
      change T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [hFtIn (i.val + 1) (by omega)]
  have hYR' : ∀ (i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₁,
      (((historyOf T T' b k pn Γ.box.Tera) s).2.2.2.2.2 i).2.2 =
        T'.pl.Rhat (i.val + 1) (max s ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)))
        ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) :=
    fun i hi s _ ↦ by
      change T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [hFtIn (i.val + 1) (by omega)]
  refine ⟨hbase0, hvSt, ?_, ?_⟩
  · exact history_fields (frameOf T b k pn Γ.box.Tera) Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b t₁
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') L hL hbase' rfl hB.GamBar_eq hP' htIn'
        hfr' ht01 hmono hle
      hnode' hXt' hY' hYR' hvSt hbase0 hRR hcocy
  · exact history_coeffs (frameOf T b k pn Γ.box.Tera) Kop Pr χ₀ hχ T' b t₁
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') L hL hbase' rfl hB.GamBar_eq
        (fun m h1 hm ↦ hP' m h1 (by omega)) (fun m h1 hm ↦ congrArg LayerParams.M (hP' m h1 hm))
        htIn' hfr' ht01 hmono hle
      hnode' hXt' hY' hYR' hvSt hbase0 hRR hcocy

/-- The velocity of the first `n` layers at a point, built from the history, is the recorded flow
`Vlt n` seen from the centre. -/
theorem run_solvesStagePre_aux_velL {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (T' : Tower.TowerData g κc Pr) (Z : ℝ → E F) (υ : ℝ → ℝ) (t₁ : ℝ)
    (hvSt : ∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y = vStAt F Z υ s y ∧ T'.omSt s y = omStAt F Z υ s y)
    (hnode : ∀ j : Fin (F.k + 2), ∀ s ∈ Icc 0 t₁, nodeOf F Z j s =
      T'.node j.val (max s (F.tIn j.val)))
    (n : ℕ) (hn : n ≤ F.k + 2)
    (hfield : ∀ i, i < n → ∀ s ∈ Icc (F.tIn i) t₁, 0 ≤ s →
      (fieldOf F Kop Pr κc ops Z υ i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s))
    (s : ℝ) (hs : s ∈ Icc 0 t₁) (hins : ∀ i, i < n → F.tIn i ≤ s) (y : R2) :
    UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s y = T'.Vlt n s (y - T'.xc s) := by
  unfold UltAt Tower.TowerData.Vlt Tower.TowerData.vStS
  rw [← (hvSt s hs y).1, add_sub_cancel, Finset.sum_range (fun i ↦ T'.pl.uL i s (y - T'.xc s))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val < n := i.isLt
  rw [fieldsUpTo_apply, hfield i.val hi s ⟨hins i.val hi, hs.2⟩ hs.1]
  have hnd : nodeN F Z i.val s = T'.node i.val s := by
    unfold nodeN
    rw [dite_eq_left (by omega), hnode ⟨i.val, by omega⟩ s hs, max_eq_left (hins i.val hi)]
  change T'.pl.uL i.val s (y - nodeN F Z i.val s + T'.nodeRel i.val s) =
      T'.pl.uL i.val s (y - T'.xc s)
  rw [hnd]
  unfold Tower.TowerData.nodeRel
  congr 1
  abel

end Evolution
end Ring
end EulerBlowup
