/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns.HistoryFields
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Calculus.Deriv.Prod

public import EulerBlowup.Evolution.MemberRuns.PreCrossing.TowerRows

/-!
# Stage runs before the crossing

Before the crossing a stage run solves the stage equations of its member (`run_solvesStagePre`): a
partial run of stage `k` with the step facts and the node gradients below `RJ` satisfies
`SolvesStagePre`. `run_solvesStagePre_crossFrame` gives the same with the equations written in the
frame of the crossing member, whose layer parameter `Λ₁` may differ. The stage equations
`SolvesStagePre` and the reading of the history are in
`EulerBlowup.Evolution.MemberRuns.PreCrossing.History`, and the rows of the tower system along
a run are in `EulerBlowup.Evolution.MemberRuns.PreCrossing.TowerRows`.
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

/-- The strain identity on an interval where the first `L` layers are present. -/
theorem run_solvesStagePre_aux_strainL {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Γ : StepConsts k) (t₁ tlow : ℝ) (L : ℕ) (hL : L ≤ k + 1)
    (hF : FrameOK (frameOf T b k pn Γ.box.Tera) κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀)
    (ht₁T : t₁ ≤ Γ.box.Tera) (htlow0 : 0 ≤ tlow) (htlow : tlow < t₁)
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
    (hokn : ∀ j, j ≤ L → ∀ u ∈ Icc 0 t₁, g.NodeOK (T'.node j (max u (T.pl.tIn j))))
    (hk1 : 1 ≤ k) (hkL : k ≤ L) (t : ℝ) (ht : t ∈ Ioo tlow t₁) :
    -(T'.StrueR k t) = inner ℝ (T'.pl.xiN k t)
      ((Dhat0 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t)) (perp (T'.pl.xiN k t)) -
        deriv T'.pl.ψ t • perp (perp (T'.pl.xiN k t))) / ‖T'.pl.xiN k t‖ ^ 2 := by
  obtain ⟨hbase0, hvSt, hlay, _⟩ :=
    run_solvesStagePre_aux_histL Cg Kop χ₀ hχ ηc T T' b hηb k pn Γ t₁ tlow L hL hF ht₁T htlow
    hins ht00 htInTT hbase hP hfr hB hsteer hreal hcocy hnodes hnc hokn
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have ht0 : 0 < t := htlow0.trans_lt ht.1
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hinsAll : ∀ i, i < L + 1 → T.pl.tIn i ≤ t := fun i hi ↦ (hins i (by omega)).trans ht.1.le
  have hnodeN : ∀ j, j ≤ k + 1 →
      ∀ u, nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j u =
      T'.node j (max u (T.pl.tIn j)) := fun j hj u ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    exact (hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩
  have hradN : ∀ j, j ≤ L → ∀ u ∈ Icc 0 t₁, 0 < g.rad (T'.node j (max u (T.pl.tIn j))) :=
    fun j hj u hu ↦
    run_solvesStagePre_aux_radPos g _ (hokn j hj u hu)
  have hfield : ∀ n, n ≤ L + 1 → ∀ i, i < n →
      ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn i) t₁, 0 ≤ s →
      (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') i).v s = fun x ↦
        T'.pl.uL i s (x + T'.nodeRel i s) := by
    intro n hn i hi s hs hs0
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact (hbase0 s ⟨hs0, hs.2⟩).2.2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ((hlay i' (by omega)).2 s hs).2.2
  have hvel : ∀ n, n ≤ L + 1 → ∀ s ∈ Icc 0 t₁, (∀ i, i < n → T.pl.tIn i ≤ s) → ∀ y,
      UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') n
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') n) s y = T'.Vlt n s (y - T'.xc s) :=
        fun n hn s hs hins' y ↦
    run_solvesStagePre_aux_velL (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₁ hvSt
      (fun j s _ ↦ by
        have hj2 : j.val < k + 2 := j.isLt
        change T'.node j.val (max s (T.pl.tIn j.val)) =
            T'.node j.val (max s ((frameOf T b k pn Γ.box.Tera).tIn j.val))
        rw [hFtIn j.val (by omega)])
      n (by change n ≤ k + 2; omega) (hfield n hn) s hs (fun i hi ↦ by
        rw [hFtIn i (by omega)]; exact hins' i hi) y
  have hdiffAt : ∀ i, i < k → DifferentiableAt ℝ
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') i).v t)
        (T'.node k t - nodeN (frameOf T b k pn Γ.box.Tera)
          (historyOf T T' b k pn Γ.box.Tera) i t) := by
    intro i hi
    rw [hfield (L + 1) le_rfl i (by omega) t
        ⟨by rw [hFtIn i (by omega)]; exact hinsAll i (by omega), ht.2.le⟩ ht0.le,
      hnodeN i (by omega), max_eq_left (hinsAll i (by omega))]
    have hpt : 0 < g.rad (T'.node k t - T'.node i t + T'.nodeRel i t + T'.xc t) := by
      unfold Tower.TowerData.nodeRel
      rw [show T'.node k t - T'.node i t + (T'.node i t - T'.xc t) + T'.xc t = T'.node k t by abel]
      have := hradN k hkL t ⟨ht0.le, ht.2.le⟩; rwa [max_eq_left (hinsAll k (by omega))] at this
    have hd : DifferentiableAt ℝ (T'.pl.uL i t) (T'.node k t - T'.node i t + T'.nodeRel i t) := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact run_solvesStagePre_aux_diffBaseAt T' b Cg hB t ht0.le _ hpt
      · exact run_solvesStagePre_aux_diffRealAt Kop χ₀ T' i t₁ t (hreal i hpos (by omega))
          ⟨by rw [← htInTT i (by omega)]; exact hinsAll i (by omega), ht.2.le⟩ _ hpt
    have hc := DifferentiableAt.comp (T'.node k t - T'.node i t) hd
        ((differentiableAt_id).add_const (T'.nodeRel i t))
    exact hc
  have hnN : ∀ j (hj : j ≤ k + 1),
      nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j t =
      ((historyOf T T' b k pn Γ.box.Tera) t).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩ :=
    fun j hj ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    rfl
  have hk0 : k ≠ 0 := by omega
  unfold Tower.TowerData.StrueR
  rw [ite_eq_right hk0]
  have hG : fderiv ℝ (T'.Vlt k t) (T'.nodeRel k t) =
      Dhat0 (frameOf T b k pn Γ.box.Tera)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
      deriv T'.pl.ψ t • steerS0 (frameOf T b k pn Γ.box.Tera)
      ((historyOf T T' b k pn Γ.box.Tera) t) := by
    have hndk : nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) k t =
        T'.node k t := by rw [hnodeN k (by omega), max_eq_left (hinsAll k (by omega))]
    have hrk : 0 < g.rad (T'.node k t) := by
      have := hradN k hkL t ⟨ht0.le, ht.2.le⟩; rwa [max_eq_left (hinsAll k (by omega))] at this
    rw [run_solvesStagePre_aux_DVlt (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) T' (historyOf T T' b k pn Γ.box.Tera) (rateHist T') k t
      (by rw [← htInTT k hkL]; exact hinsAll k (by omega))
      (hvel k (by omega) t ⟨ht0.le, ht.2.le⟩ (fun i hi ↦ hinsAll i (by omega))) hndk
      (run_solvesStagePre_aux_diffSt (frameOf T b k pn Γ.box.Tera)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t _ hrk) (fun i ↦ hdiffAt i.val i.isLt)]
    unfold Dhat0 steerS0
    rw [dite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k = 0 from hk0),
        dite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k = 0 from hk0)]
    congr 1
    · unfold nodeGrads
      rw [Fin.sum_univ_eq_sum_range (fun m ↦
          fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m).v t)
        (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) k t -
          nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t)) k]
      change _ = ∑ m : Fin (k - 1 + 1),
          fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m.val).v t)
        (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (k - 1 + 1) t -
          nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m.val t)
      rw [Fin.sum_univ_eq_sum_range (fun m ↦
          fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m).v t)
        (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (k - 1 + 1) t -
          nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t)) (k - 1 + 1),
          Nat.sub_add_cancel hk1]
    · show rateHist T' t • _ = deriv T'.pl.ψ t • _
      rw [hnN k (by omega)]
      rfl
  rw [hG]
  ring

/-- A partial run of stage `k` with the step facts and the node gradients below `RJ` satisfies
`SolvesStagePre` before the crossing. -/
theorem run_solvesStagePre {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (hJ : ∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t i‖ < Γ.RJ) :
    SolvesStagePre Kop χ₀ hχ T T' b k pn c t₁ Γ := by
  have hmemZ : ∀ s ∈ Icc 0 t₁, historyOf T T' b k pn Γ.box.Tera s ∈
      Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ :=
        fun s hs ↦ hΓ.mem s hs (mem_closedBall_self hΓ.r_pos.le)
  have hrun' := hrun
  obtain ⟨-, -, -, -, htkm, -, -, -, -, -, -, hwin, -, -, -, hman, -, -, -, -⟩ := hrun'
  refine ⟨hΓ.cont, hmemZ, fun t ht ↦ ?_, fun sv σv tEnd hms hte hnc t ht ↦ ?_⟩
  · have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hψ : HasDerivAt T'.pl.ψ (-(T'.StrueR k t)) t :=
      (hwin t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hsol := run_solvesStagePre_aux_winId Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ
        hJ t ⟨ht'.1.le, ht'.2.le⟩ 0
      (by rw [add_zero]; exact hψ.deriv)
    have hψ' :
        HasDerivAt T'.pl.ψ (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) t := by
      refine hψ.congr_deriv ?_
      rw [← hψ.deriv, hsol, add_zero]
      rfl
    exact run_solvesStagePre_aux_ode Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun
        hB hΓ _ t ht' hψ'
  · have hϖ : 0 < T'.pl.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi (hms.trans hte)).1
    have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨htkm.trans ht.1, ht.2.trans_le hte⟩
    have hψ := run_solvesStagePre_aux_openLaw T T' k c t₁ hman htkm hϖ tEnd hms hte hnc t ht
    have hsol := run_solvesStagePre_aux_winId Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ
        hJ t ⟨ht'.1.le, ht'.2.le⟩ _ hψ.deriv
    have hψ' :
        HasDerivAt T'.pl.ψ (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ)
        (lawO (frameOf T b k pn Γ.box.Tera)
          (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) t := by
      refine hψ.congr_deriv ?_
      rw [← hψ.deriv, hsol]
      rfl
    exact run_solvesStagePre_aux_ode Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun
        hB hΓ _ t ht' hψ'

/-- In the frame of the crossing member, the history solves the tower system with the given law. -/
private theorem run_solvesStagePre_crossFrame_aux_ode {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Λ₁ : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hpn : T'.pl.P (k + 1) = pn)
    (hΓF : StepFactsFrame Kop χ₀ hχ T T' b k {pn with Λ := Λ₁} c t₁ Γ)
    (hcap : t₁ ≤ T'.pl.ofSlow k (8 / 5))
    (φ : SteeringLaw (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)) (t : ℝ)
    (ht : t ∈ Ioo (T.pl.t k) t₁)
    (hψ : HasDerivAt T'.pl.ψ (rateMap (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) φ
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) t) :
    HasDerivAt (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
      (G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T')) t := by
  have htk : T.pl.t k ≤ t₁ := (ht.1.trans ht.2).le
  obtain ⟨hA, -, -, htk₁, -, -, -, -, -, -, -, -, hψs, -, hkin, -, hsteer, hreal, hNK, -⟩ := id hrun
  have hAp := hA.pl
  have ht₁T : t₁ ≤ Γ.box.Tera := by linarith [hΓF.room, hΓF.r_pos]
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn j =
      T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T'.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T'.pl.t (j - 1); exact ((hAp.times (j - 1) (by omega)).1).symm
  have hmono := hΓF.frameOK.tIn_mono
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← hFtIn m hm]; exact (hΓF.frameOK.tIn_mem m hm).1
  have ht0 : 0 < t := (hΓF.tk_nonneg).trans_lt ht.1
  have ht01 : t ∈ Ioo 0 t₁ := ⟨ht0, ht.2⟩
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 t₁) := hψs.continuousOn
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k {pn with Λ := Λ₁} Γ.box.Tera s
  have hxc : ∀ s ∈ Icc 0 t₁,
      xcOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) s = T'.xc s :=
    fun s _ ↦ (hreads s).2.2.2.1
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s :=
        fun m hm s hs ↦
    hNK.nodes m hm s hs ((htIn0 m hm).trans (by rw [htInTT m hm]; exact hs.1))
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 - 1 : ℕ) = 0 from rfl, ← (hAp.times 0 (Nat.zero_le _)).1]; exact hB.t_zero
  have hbaseT : T.pl.base = T'.pl.base := hAp.base.symm
  have hPk : ∀ m, 1 ≤ m → m ≤ k → (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).P m = T'.pl.P m :=
    fun m _ hm ↦ by
    change (if m ≤ k then T.pl.P m else {pn with Λ := Λ₁}) = T'.pl.P m
    rw [ite_eq_left hm]; exact ((hAp.params m hm).1).symm
  have hfr : ∀ m, 1 ≤ m → m ≤ k → T.pl.frameAt m = T'.pl.frameAt m := fun m _ hm ↦ by
    have ht' : T.pl.tIn m = T'.pl.tIn m := htInTT m (by omega)
    have hle' : T.pl.tIn m ≤ T.pl.t k := htInle m (by omega)
    unfold Tower.TowerData.frameAt
    split_ifs with h1'
    · simp
    · have hX := ((hAp.fields (m - 1) (by omega) (T.pl.tIn m) hle').2.2.2)
      rw [← ht', hX]
  have hcocy := fun m (h1 : 1 ≤ m) (hm : m ≤ k) ↦ (hkin m h1 (by omega)).2.2
  obtain ⟨hbase0, hvSt, hlay, -⟩ :=
    run_solvesStagePre_aux_histL Cg Kop χ₀ hχ ηc T T' b hηb k {pn with Λ := Λ₁} Γ t₁ (T.pl.t k) k
    (by omega) hΓF.frameOK ht₁T (ht.1.trans ht.2)
    (fun m hm ↦ htInle m (by omega)) ht00 (fun j hj ↦ htInTT j (by omega)) hbaseT hPk hfr hB hsteer
    (fun m h1 hm ↦ hreal m h1 (by omega)) hcocy (fun m hm ↦ hnodes m (by omega))
    (fun m hm ↦ hNK.nodes_cont m (by omega))
    (fun j hj u hu ↦ (congrArg g.NodeOK ((hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩)).mp
      ((hΓF.mem u hu (mem_closedBall_self hΓF.r_pos.le)).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩))
  have hnodeN : ∀ j, j ≤ k + 1 →
      ∀ u, nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) j u =
      T'.node j (max u (T.pl.tIn j)) := fun j hj u ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k +
        2 by change j < k + 2; omega)]
    exact (hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩
  have hradN : ∀ j, j ≤ k + 1 → ∀ u ∈ Icc 0 t₁, 0 < g.rad (T'.node j (max u (T.pl.tIn j))) :=
    fun j hj u hu ↦ by
    have hm := hΓF.mem u hu (mem_closedBall_self hΓF.r_pos.le)
    have := hm.2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩
    exact run_solvesStagePre_aux_radPos g _ this
  have hκ27 : 0 < κc := by
    rw [hB.kapC_eq]; change 0 < kappa0 g b.Gbar0; unfold kappa0
    exact div_pos (mul_pos two_pos b.Gbar0_pos) (pow_pos g.r₀_pos 3)
  have hrad27 : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁, 0 < g.rad (T'.node m s) :=
    fun m hm s hs ↦ by
    have h := hradN m hm s ⟨(htIn0 m hm).trans (by rw [htInTT m hm]; exact hs.1), hs.2⟩
    rwa [max_eq_left (show T.pl.tIn m ≤ s by rw [htInTT m hm]; exact hs.1)] at h
  have hfield : ∀ n, n ≤ k + 1 → ∀ i, i < n →
      ∀ s ∈ Icc ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn i) t₁, 0 ≤ s →
      (fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T') i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s) := by
    intro n hn i hi s hs hs0
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact (hbase0 s ⟨hs0, hs.2⟩).2.2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ((hlay i' (by omega)).2 s hs).2.2
  have hvel : ∀ n, n ≤ k + 1 → ∀ s ∈ Icc 0 t₁, (∀ i, i < n → T.pl.tIn i ≤ s) → ∀ y,
      UltAt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') n
        (fieldsUpTo (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T') n) s y = T'.Vlt n s (y - T'.xc s) := fun n hn s hs hins y ↦
    run_solvesStagePre_aux_velL (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t₁ hvSt
      (fun j s _ ↦ by
        have hj2 : j.val < k + 2 := j.isLt
        change T'.node j.val (max s (T.pl.tIn j.val)) =
            T'.node j.val (max s ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn j.val))
        rw [hFtIn j.val (by omega)])
      n (by change n ≤ k + 2; omega) (hfield n hn) s hs (fun i hi ↦ by
        rw [hFtIn i (by omega)]; exact hins i hi) y
  have hinsAll : ∀ i, i < k + 2 → T.pl.tIn i ≤ t := fun i hi ↦ (htInle i (by omega)).trans ht.1.le
  have hψ0 : 0 < T'.pl.psi0 (k + 1) := hΓF.boxOK.psi.trans_le hΓF.psi_box.1
  have hcwt0 : ∀ u, u ≤ t₁ → T'.cwt (k + 1) u = 0 := fun u hu ↦ by
    rw [Tower.TowerData.cwt_succ_eq]
    refine T'.chiK_eq_zero_of_slow_le k u ?_
    have hϖ0 : 0 ≤ T'.pl.varpiS k := by
      unfold Tower.TowerData.varpiS; exact mul_nonneg hψ0.le (Real.sqrt_nonneg _)
    have hu' : u ≤ T'.pl.manStart (k + 1) + (8 / 5) / T'.pl.varpiS k := hu.trans hcap
    change T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) *
        (u - T'.pl.manStart (k + 1)) ≤ 8 / 5
    rw [show T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
        T'.pl.varpiS k from rfl]
    rcases eq_or_lt_of_le hϖ0 with h0 | hpos
    · rw [← h0, zero_mul]; norm_num
    · have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hu') hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hsum : UltAtW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) (Tower.TowerData.cwt T')
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T')
      ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 2)
      (fieldsUpTo (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T')
        ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 2)) t
        (xcOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) =
      ∑ m ∈ Finset.range (k + 2), (if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0) := by
    rw [show (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 2 = (k + 1) + 1 from rfl,
        tower_layers_reg_aux_UltAtW_succ,
      Finset.sum_range_succ, hcwt0 t ht.2.le, zero_smul, add_zero]
    rw [show (if T'.pl.tIn (k + 1) ≤ t then (0 : ℝ) • T'.pl.uL (k + 1) t 0 else 0) = 0 by simp]
    rw [add_zero]
    unfold UltAtW
    rw [vStAt_centre, zero_add,
        Finset.sum_range (fun m ↦ if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < k + 1 := i.isLt
    rw [ite_eq_left (by rw [← htInTT i.val (by omega)]; exact hinsAll i.val (by omega)),
        fieldsUpTo_apply,
      hfield (k + 1) le_rfl i.val hi t
        ⟨by rw [hFtIn i.val (by omega)]; exact hinsAll i.val (by omega), ht.2.le⟩ ht0.le,
      hnodeN i.val (by omega), max_eq_left (hinsAll i.val (by omega)), hxc t ⟨ht0.le, ht.2.le⟩]
    change T'.cwt i.val t • T'.pl.uL i.val t (T'.xc t - T'.node i.val t + T'.nodeRel i.val t) = _
    unfold Tower.TowerData.nodeRel
    rw [show T'.xc t - T'.node i.val t + (T'.node i.val t - T'.xc t) = 0 by abel]
  have hOm : HasDerivAt (fun s ↦ (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.1)
      (G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T')).2.1 t := by
    change HasDerivAt T'.pl.Om0 (κc * (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).base.A0 *
        Real.sin (T'.pl.ψ t)) t
    rw [show (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).base = T'.pl.base from hAp.base.symm]
    exact BoussinesqBlowup.Evolution.Tower.run_solvesStage_aux_Om0 T'.pl t₁ t hψc ht01
  have hxcDot : T'.xcDot t =
      UltAtW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) (Tower.TowerData.cwt T')
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T')
      ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 2)
      (fieldsUpTo (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T') ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 2)) t
        (xcOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) := by
    rw [hsum]; exact run_solvesStagePre_aux_xcDot T' k t₁ t hNK ht01
  have hc0 : HasDerivAt (fun s ↦ (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.2.1)
      (G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T')).2.2.1 t := by
    change HasDerivAt T'.basePhaseOff (inner ℝ (frameE2 (T'.pl.ψ t)) _) t
    rw [← hxcDot]
    exact run_solvesStagePre_aux_c0 T' k t₁ t hNK hψc ht01
  have hx : HasDerivAt (fun s ↦ (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.2.2.1)
      (G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T')).2.2.2.1 t := by
    change HasDerivAt T'.xc _ t
    rw [show (G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
      (rateHist T')).2.2.2.1 = _ from hsum]
    exact (hNK.centre t ⟨ht0.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht0 ht.2)
  have hnod : ∀ j : Fin ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 2),
      HasDerivAt (fun s ↦ (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.2.2.2.1 j)
        ((G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T')).2.2.2.2.1 j) t := by
    intro j
    have hj2 : j.val < k + 2 := j.isLt
    have hj : j.val ≤ k + 1 := by omega
    have htj : T'.pl.tIn j.val < t := by
      rw [← htInTT j.val hj]; exact (htInle j.val hj).trans_lt ht.1
    have h := run_solvesStagePre_aux_node T T' k t₁ t hNK j.val hj (htInTT j.val hj)
      (by rw [← htInTT j.val hj]; exact htIn0 j.val hj) ⟨htj, ht.2⟩
    refine h.congr_deriv ?_
    change T'.Vlt j.val t (T'.nodeRel j.val t) =
      UltAt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') j.val _ t
        (nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) j.val t)
    rw [hvel j.val (by omega) t ⟨ht0.le, ht.2.le⟩ (fun i hi ↦ hinsAll i (by omega)),
        hnodeN j.val hj,
      max_eq_left (hinsAll j.val (by omega))]
    rfl
  have hMall : ∀ i : Fin ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 1),
      (T'.pl.P (i.val + 1)).M = ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).P (i.val + 1)).M :=
    fun i ↦ by
    have hik : i.val < k + 1 := i.isLt
    change (T'.pl.P (i.val + 1)).M =
        (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else {pn with Λ := Λ₁}).M
    by_cases h : i.val + 1 ≤ k
    · rw [ite_eq_left h, (hAp.params (i.val + 1) h).1]
    · rw [ite_eq_right h, show i.val + 1 = k + 1 by omega, hpn]; rfl
  have hsucc := history_fields_succ_aux (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr
      (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') k
      (by change k < k + 1; omega)
  have hUlt : ∀ s y, vStAt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') s y +
      ∑ i ∈ Finset.range (k + 1),
        (fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') i).v s
        (y - nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) i s) =
      UltAt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') (k + 1)
        (fieldsUpTo (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') (k + 1)) s y :=
        fun s y ↦ by
    unfold UltAt
    rw [Finset.sum_range (fun i ↦
        (fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') i).v s
        (y - nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) i s))]
    simp only [fieldsUpTo_apply]
  have hbgk : ∀ s ∈ Icc ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn (k + 1)) t₁,
      (bg (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') (k + 1)).U s =
        (runBgR Pr T' (k + 1) Γ.box.Tera).U s ∧
      (bg (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') (k + 1)).Th s =
        (runBgR Pr T' (k + 1) Γ.box.Tera).Th s := by
    intro s hs
    rw [hFtIn (k + 1) le_rfl] at hs
    have hs0 : 0 ≤ s := (htIn0 (k + 1) le_rfl).trans hs.1
    have hsI : s ∈ Icc 0 t₁ := ⟨hs0, hs.2⟩
    have hinsS : ∀ i, i < k + 2 → T.pl.tIn i ≤ s := fun i hi ↦ (htInle i (by omega)).trans hs.1
    have hnd : nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (k + 1) s = T'.node (k + 1) s := by
      rw [hnodeN (k + 1) le_rfl, max_eq_left (hinsS (k + 1) (by omega))]
    refine ⟨?_, ?_⟩
    · funext x
      rw [hsucc.2.2.1, hUlt, hUlt, hvel (k + 1) le_rfl s hsI (fun i hi ↦ hinsS i (by omega)),
        hvel (k + 1) le_rfl s hsI (fun i hi ↦ hinsS i (by omega)), hnd]
      change T'.Vlt (k + 1) s (T'.node (k + 1) s + x - T'.xc s) -
          T'.Vlt (k + 1) s (T'.node (k + 1) s - T'.xc s) =
        T'.Vlt (k + 1) s (x + T'.nodeRel (k + 1) s) - T'.Vlt (k + 1) s (T'.nodeRel (k + 1) s)
      unfold Tower.TowerData.nodeRel
      rw [show T'.node (k + 1) s + x - T'.xc s = x + (T'.node (k + 1) s - T'.xc s) by abel]
    · funext x
      rw [hsucc.2.1, hnd]
      change b.GamBar (T'.node (k + 1) s + x) + ∑ i ∈ Finset.range (k + 1),
          (fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') i).Gam s
          (T'.node (k + 1) s + x - nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) i s) =
            T'.GamBar (T'.xc s + (x + T'.nodeRel (k + 1) s)) +
          ∑ i ∈ Finset.range (k + 1), T'.pl.θL i s (x + T'.nodeRel (k + 1) s)
      rw [hB.GamBar_eq]
      congr 1
      · unfold Tower.TowerData.nodeRel; congr 1; abel
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < k + 1 := Finset.mem_range.1 hi
        have hGam :
            (fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
              (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') i).Gam s = fun x ↦
            T'.pl.θL i s (x + T'.nodeRel i s) := by
          rcases Nat.eq_zero_or_pos i with h0 | hpos
          · subst h0; exact (hbase0 s hsI).1
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            exact ((hlay i' (by omega)).2 s
                ⟨by rw [hFtIn (i' + 1) (by omega)]; exact hinsS (i' + 1) (by omega), hs.2⟩).1
        rw [hGam, hnodeN i (by omega), max_eq_left (hinsS i (by omega))]
        change T'.pl.θL i s (T'.node (k + 1) s + x - T'.node i s + T'.nodeRel i s) = _
        unfold Tower.TowerData.nodeRel; congr 1; abel
  have hbgAll : ∀ i : Fin ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 1),
      ∀ s ∈ Icc ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn (i.val + 1)) t₁,
      (bg (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') (i.val + 1)).U s =
        (runBgR Pr T' (i.val + 1) Γ.box.Tera).U s ∧
      (bg (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') (i.val + 1)).Th s =
        (runBgR Pr T' (i.val + 1) Γ.box.Tera).Th s := by
    intro i s hs
    have hik : i.val < k + 1 := i.isLt
    by_cases h : i.val + 1 ≤ k
    · exact ⟨((hlay i.val h).1 s hs).1, ((hlay i.val h).1 s hs).2.1⟩
    · have hi : i.val = k := by omega
      obtain ⟨iv, hiv⟩ := i
      simp only at hi hs ⊢
      subst hi
      exact hbgk s hs
  have hera : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ t₁ := fun m hm ↦ by
    rw [← htInTT m hm]; exact (htInle m hm).trans htk
  have hcoefAll := history_coeffs (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr χ₀ hχ T' b t₁
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') (k + 1) le_rfl hAp.base.symm
      rfl hB.GamBar_eq
    (fun m h1 hm ↦ hPk m h1 (by omega))
    (fun m _ hm ↦ by
      change ((if m ≤ k then T.pl.P m else {pn with Λ := Λ₁}) : LayerParams).M = (T'.pl.P m).M
      by_cases h : m ≤ k
      · rw [ite_eq_left h, (hAp.params m h).1]
      · rw [ite_eq_right h, show m = k + 1 by omega, hpn]; rfl)
    (fun m hm ↦ by rw [hFtIn m hm, htInTT m hm])
    (fun m _ hm ↦ by
      change T.pl.frameAt (min m (k + 1)) = T'.pl.frameAt m
      rw [min_eq_left hm]
      have ht' : T.pl.tIn m = T'.pl.tIn m := htInTT m hm
      have hle' : T.pl.tIn m ≤ T.pl.t k := htInle m hm
      unfold Tower.TowerData.frameAt
      split_ifs with h1'
      · simp
      · have hX := ((hAp.fields (m - 1) (by omega) (T.pl.tIn m) hle').2.2.2)
        rw [← ht', hX])
    (hΓF.frameOK.tIn_mem 1 (by change 1 ≤ k + 1; omega)).1 hmono
    (fun m hm ↦ (hmono m (k + 1) hm).trans (by rw [hFtIn (k + 1) le_rfl]; exact htk₁))
    (fun j hj s _ ↦ by rw [(hreads s).2.2.2.2.1 j, hFtIn j.val hj])
    (fun i hi s _ ↦ by
      change Analysis.jet _ (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) =
        Analysis.jet _ (T'.pl.X (i.val + 1)
          (max s ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn (i.val + 1))))
      rw [hFtIn (i.val + 1) hi])
    (fun i hi s _ ↦ by
      change T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [hFtIn (i.val + 1) hi])
    (fun i hi s _ ↦ by
      change T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [hFtIn (i.val + 1) hi])
    hvSt hbase0
    (fun m h1 hm ↦
          (runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' m t₁ Γ.box.Tera (hera m hm)
            ht₁T (hnodes m hm)
      hκ27 (by rw [← htInTT m hm]; exact htIn0 m hm) (hrad27 m hm) (hNK.nodes_cont m hm)
          (hreal m h1 hm)).1)
    (fun m h1 hm ↦ (hkin m h1 hm).2.2)
  have hlayer : ∀ i : Fin ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k + 1),
      HasDerivAt (fun s ↦ (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.2.2.2.2 i)
        ((G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T')).2.2.2.2.2 i) t := by
    intro i
    have hik : i.val < k + 1 := i.isLt
    have him : i.val + 1 ≤ k + 1 := by omega
    have htIn : T.pl.tIn (i.val + 1) = T'.pl.tIn (i.val + 1) := htInTT _ him
    have hM : (T'.pl.P (i.val + 1)).M =
        ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).P (i.val + 1)).M := hMall i
    have htt : T'.pl.tIn (i.val + 1) < t := by rw [← htIn]; exact (htInle _ him).trans_lt ht.1
    have htI : t ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ := ⟨htt.le, ht.2.le⟩
    have htin : T'.pl.tIn (i.val + 1) ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ :=
      ⟨le_rfl, htt.le.trans ht.2.le⟩
    have hera : T'.pl.tIn (i.val + 1) < t₁ := htt.trans ht.2
    have hreal' : T'.RealisedAtRing Kop χ₀ (i.val + 1) t₁ := hreal (i.val + 1) (by omega) him
    have hbr := runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' (i.val + 1) t₁ Γ.box.Tera hera.le ht₁T
      (hnodes _ him) hκ27 (by rw [← htIn]; exact htIn0 _ him) (hrad27 _ him)
        (hNK.nodes_cont _ him) hreal'
    have hsF : ∀ s, s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ →
        s ∈ Icc ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn (i.val + 1)) t₁ :=
      fun s hs ↦ by rw [hFtIn _ him, htIn]; exact hs
    have hU : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₁, (T'.nbg (i.val + 1) t₁).U s =
        (bg (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T') (i.val + 1)).U s := fun s hs ↦ by cas
    obtain ⟨hX, hY⟩ := run_solvesStagePre_aux_XY (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr
        κc (recipeOps g Pr κc χ₀ hχ) χ₀ T T'
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t₁ i hM htIn (fun s ↦ rfl)
        (fun s ↦ rfl) hreal' hU t ⟨htt, ht.2⟩
    obtain ⟨R, hKin, -⟩ := hreal'
    have himu := run_solvesStagePre_aux_imu T' (i.val + 1) t₁ (hnodes _ him) (hNK.nodes_cont _ him)
      (fun u hu ↦ by cas)
      (by rw [← htIn]; exact htIn0 _ him)
    obtain ⟨hexp, himu'⟩ := himu.2 t ⟨htt, ht.2⟩
    have hconj : conjFactor (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (i.val + 1) t =
        g.rad (T'.node (i.val + 1) t) / g.rad (T'.node (i.val + 1) (T'.pl.tIn (i.val + 1))) := by
      unfold conjFactor
      rw [hnodeN _ him, hnodeN _ him, hFtIn _ him, max_self,
          max_eq_left ((htInle _ him).trans ht.1.le), htIn]
    have hRt := run_solvesStagePre_aux_Rtil R t _ htin ⟨htt, ht.2⟩ himu' (hexp.trans hconj.symm)
    have hYReq : ∀ s ∈ Ioo (T'.pl.tIn (i.val + 1)) t₁,
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.2.2.2.2 i).2.2 =
          R.Rtil s (T'.pl.tIn (i.val + 1)) := fun s hs ↦ by
      change T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)) = _
      rw [htIn, max_eq_left hs.1.le, hKin.Rtil_eq _ htin s ⟨hs.1.le, hs.2.le⟩]
    have hsig : (T'.nbg (i.val + 1) t₁).sigma κc =
        (bg (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T') (i.val + 1)).toBackground.sigma κc := by
      unfold Layer.Background.sigma Layer.Background.Aflat Layer.Background.G
      have h1 : (T'.nbg (i.val + 1) t₁).tIn = T'.pl.tIn (i.val + 1) := rfl
      have h2 : (bg (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T') (i.val + 1)).toBackground.tIn = T'.pl.tIn (i.val + 1) := by
        change (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn (i.val + 1) = _
        rw [hFtIn _ him, htIn]
      rw [h1, h2, (hbr.2 _ htin).2.1, (hbgAll i _ (hsF _ htin)).2]
    have hcf := hcoefAll i.val him R hKin t (hsF t htI)
    have hYR : HasDerivAt (fun s ↦
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.2.2.2.2 i).2.2)
        (((G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
          (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T')).2.2.2.2.2 i).2.2) t := by
      have h := hRt.congr_of_eventuallyEq (f₁ := fun s ↦
          ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).2.2.2.2.2 i).2.2)
        (Filter.eventually_of_mem (Ioo_mem_nhds htt ht.2) fun s hs ↦ hYReq s hs)
      refine h.congr_deriv ?_
      change (Layer.ampGenRing _ _ 0).comp (R.Rtil t (T'.pl.tIn (i.val + 1))) =
        (Layer.ampGenRing _ _ 0).comp
          (YROf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) i t)
      rw [show YROf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) i t = R.Rtil t (T'.pl.tIn (i.val + 1))
        from hYReq t ⟨htt, ht.2⟩, hsig, ← hcf.1, ← hcf.2]
    exact hX.prodMk (hY.prodMk hYR)
  have hψ' : HasDerivAt (fun s ↦ (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera s).1)
      (G0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (Tower.TowerData.cwt T') t (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T')).1 t :=
    hψ
  exact hψ'.prodMk (hOm.prodMk
      (hc0.prodMk (hx.prodMk ((hasDerivAt_pi.2 hnod).prodMk (hasDerivAt_pi.2 hlayer)))))

/-- The strain identity in the frame of the crossing member. -/
private theorem run_solvesStagePre_crossFrame_aux_strain {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Λ₁ : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hpn : T'.pl.P (k + 1) = pn)
    (hΓF : StepFactsFrame Kop χ₀ hχ T T' b k {pn with Λ := Λ₁} c t₁ Γ)
    (hcap : t₁ ≤ T'.pl.ofSlow k (8 / 5))
    (t : ℝ) (ht' : t ∈ Ioo (T.pl.t k) t₁) :
    -(T'.StrueR k t) = inner ℝ (T'.pl.xiN k t)
      ((Dhat0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t)) (perp (T'.pl.xiN k t)) -
        deriv T'.pl.ψ t • perp (perp (T'.pl.xiN k t))) / ‖T'.pl.xiN k t‖ ^ 2 := by
  have ht : t ∈ Icc (T.pl.t k) t₁ := ⟨ht'.1.le, ht'.2.le⟩
  have htk : T.pl.t k ≤ t₁ := ht.1.trans ht.2
  obtain ⟨hA, -, -, htk₁, -, -, -, -, -, -, -, -, _, -, hkin, -, hsteer, hreal, hNK, -⟩ := id hrun
  have hAp := hA.pl
  have ht₁T : t₁ ≤ Γ.box.Tera := by linarith [hΓF.room, hΓF.r_pos]
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn j =
      T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T'.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T'.pl.t (j - 1); exact ((hAp.times (j - 1) (by omega)).1).symm
  have hmono := hΓF.frameOK.tIn_mono
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← hFtIn m hm]; exact (hΓF.frameOK.tIn_mem m hm).1
  have ht0 : 0 ≤ t := (hΓF.tk_nonneg).trans ht.1
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k {pn with Λ := Λ₁} Γ.box.Tera s
  have hxc : ∀ s ∈ Icc 0 t₁,
      xcOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) s = T'.xc s :=
    fun s _ ↦ (hreads s).2.2.2.1
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s :=
        fun m hm s hs ↦
    hNK.nodes m hm s hs ((htIn0 m hm).trans (by rw [htInTT m hm]; exact hs.1))
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 - 1 : ℕ) = 0 from rfl, ← (hAp.times 0 (Nat.zero_le _)).1]; exact hB.t_zero
  have hbaseT : T.pl.base = T'.pl.base := hAp.base.symm
  have hPk : ∀ m, 1 ≤ m → m ≤ k → (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).P m = T'.pl.P m :=
    fun m _ hm ↦ by
    change (if m ≤ k then T.pl.P m else {pn with Λ := Λ₁}) = T'.pl.P m
    rw [ite_eq_left hm]; exact ((hAp.params m hm).1).symm
  have hfr : ∀ m, 1 ≤ m → m ≤ k → T.pl.frameAt m = T'.pl.frameAt m := fun m _ hm ↦ by
    have ht' : T.pl.tIn m = T'.pl.tIn m := htInTT m (by omega)
    have hle' : T.pl.tIn m ≤ T.pl.t k := htInle m (by omega)
    unfold Tower.TowerData.frameAt
    split_ifs with h1'
    · simp
    · have hX := ((hAp.fields (m - 1) (by omega) (T.pl.tIn m) hle').2.2.2)
      rw [← ht', hX]
  have hcocy := fun m (h1 : 1 ≤ m) (hm : m ≤ k) ↦ (hkin m h1 (by omega)).2.2
  obtain ⟨hbase0, hvSt, hlay, -⟩ :=
    run_solvesStagePre_aux_histL Cg Kop χ₀ hχ ηc T T' b hηb k {pn with Λ := Λ₁} Γ t₁ (T.pl.t k) k
    (by omega) hΓF.frameOK ht₁T (ht'.1.trans ht'.2)
    (fun m hm ↦ htInle m (by omega)) ht00 (fun j hj ↦ htInTT j (by omega)) hbaseT hPk hfr hB hsteer
    (fun m h1 hm ↦ hreal m h1 (by omega)) hcocy (fun m hm ↦ hnodes m (by omega))
    (fun m hm ↦ hNK.nodes_cont m (by omega))
    (fun j hj u hu ↦ (congrArg g.NodeOK ((hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩)).mp
      ((hΓF.mem u hu (mem_closedBall_self hΓF.r_pos.le)).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩))
  have hnodeN : ∀ j, j ≤ k + 1 →
      ∀ u, nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) j u =
      T'.node j (max u (T.pl.tIn j)) := fun j hj u ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k +
        2 by change j < k + 2; omega)]
    exact (hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩
  have hradN : ∀ j, j ≤ k + 1 → ∀ u ∈ Icc 0 t₁, 0 < g.rad (T'.node j (max u (T.pl.tIn j))) :=
    fun j hj u hu ↦ by
    have hm := hΓF.mem u hu (mem_closedBall_self hΓF.r_pos.le)
    have := hm.2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩
    exact run_solvesStagePre_aux_radPos g _ this
  have hfield : ∀ n, n ≤ k + 1 → ∀ i, i < n →
      ∀ s ∈ Icc ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn i) t₁, 0 ≤ s →
      (fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T') i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s) := by
    intro n hn i hi s hs hs0
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact (hbase0 s ⟨hs0, hs.2⟩).2.2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ((hlay i' (by omega)).2 s hs).2.2
  have hvel : ∀ n, n ≤ k + 1 → ∀ s ∈ Icc 0 t₁, (∀ i, i < n → T.pl.tIn i ≤ s) → ∀ y,
      UltAt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') n
        (fieldsUpTo (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T') n) s y = T'.Vlt n s (y - T'.xc s) := fun n hn s hs hins y ↦
    run_solvesStagePre_aux_velL (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t₁ hvSt
      (fun j s _ ↦ by
        have hj2 : j.val < k + 2 := j.isLt
        change T'.node j.val (max s (T.pl.tIn j.val)) =
            T'.node j.val (max s ((frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn j.val))
        rw [hFtIn j.val (by omega)])
      n (by change n ≤ k + 2; omega) (hfield n hn) s hs (fun i hi ↦ by
        rw [hFtIn i (by omega)]; exact hins i hi) y
  have hinsAll : ∀ i, i < k + 2 → T.pl.tIn i ≤ t := fun i hi ↦ (htInle i (by omega)).trans ht.1
  have hdiffAt : ∀ m, m ≤ k + 1 → ∀ i, i < m → DifferentiableAt ℝ
      ((fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
        (rateHist T') i).v t) (T'.node m t - nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) i t) := by
    intro m hm i hi
    rw [hfield (k + 1) le_rfl i (by omega) t
        ⟨by rw [hFtIn i (by omega)]; exact hinsAll i (by omega), ht.2⟩ ht0,
      hnodeN i (by omega), max_eq_left (hinsAll i (by omega))]
    have hpt : 0 < g.rad (T'.node m t - T'.node i t + T'.nodeRel i t + T'.xc t) := by
      unfold Tower.TowerData.nodeRel
      rw [show T'.node m t - T'.node i t + (T'.node i t - T'.xc t) + T'.xc t = T'.node m t by abel]
      have := hradN m hm t ⟨ht0, ht.2⟩; rwa [max_eq_left (hinsAll m (by omega))] at this
    have hd : DifferentiableAt ℝ (T'.pl.uL i t) (T'.node m t - T'.node i t + T'.nodeRel i t) := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact run_solvesStagePre_aux_diffBaseAt T' b Cg hB t ht0 _ hpt
      · exact run_solvesStagePre_aux_diffRealAt Kop χ₀ T' i t₁ t (hreal i hpos (by omega))
          ⟨by rw [← htInTT i (by omega)]; exact hinsAll i (by omega), ht.2⟩ _ hpt
    have hc := DifferentiableAt.comp (T'.node m t - T'.node i t) hd
        ((differentiableAt_id).add_const (T'.nodeRel i t))
    exact hc
  have hD : ∀ m, 1 ≤ m → m ≤ k + 1 → (T'.nbg m t).D t =
      (∑ i : Fin m,
        fderiv ℝ ((fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') i.val).v t)
          (nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) m t -
            nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
              (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) i.val t)) +
      rateHist T' t • vStGrad (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (g.rad (xcOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t))
        (nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) m t -
          xcOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) := by
    intro m _ hm
    have hndm : nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) m t = T'.node m t := by
      rw [hnodeN m hm, max_eq_left (hinsAll m (by omega))]
    refine run_solvesStagePre_aux_D (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') m t
        (by rw [← htInTT m hm]; exact hinsAll m (by omega))
      (hvel m (by omega) t ⟨ht0, ht.2⟩ (fun i hi ↦ hinsAll i (by omega))) hndm ?_
      (fun i ↦ hdiffAt m hm i.val i.isLt)
    have := hradN m hm t ⟨ht0, ht.2⟩
    rw [max_eq_left (hinsAll m (by omega))] at this
    exact run_solvesStagePre_aux_diffSt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t _ this
  have hnN : ∀ j (hj : j ≤ k + 1),
      nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) j t =
      ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t).2.2.2.2.1 ⟨j,
        by change j < k + 2; omega⟩ := fun j hj ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k +
        2 by change j < k + 2; omega)]
    rfl
  by_cases hk : k = 0
  · subst hk
    have hD₀J : Dhat0 (frameOf T b 0 {pn with Λ := Λ₁} Γ.box.Tera)
        (nodeGrads (frameOf T b 0 {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b 0 {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b 0 {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b 0 {pn with Λ := Λ₁} Γ.box.Tera t) = deriv T'.pl.ψ t • Jop := by
      cas
    rw [hD₀J]
    unfold Tower.TowerData.StrueR
    rw [ite_eq_left rfl]
    have hDlt : T'.pl.Dlt 0 t = deriv T'.pl.ψ t • fderiv ℝ (perpGrad Pr.H) 0 := by
      change fderiv ℝ ((T'.pl.bg 0 t).U t) 0 = _
      have hU : (T'.pl.bg 0 t).U t = deriv T'.pl.ψ t • perpGrad Pr.H := by
        funext x
        rw [Pi.smul_apply]
        change T'.pl.Ult 0 (min t t) x = _
        unfold Tower.TowerData.Ult Tower.TowerData.uSt
        rw [min_self, Finset.sum_range_zero, add_zero]
      rw [hU]
      exact ((run_solvesStagePre_aux_perpGrad Pr).const_smul (deriv T'.pl.ψ t)).fderiv
    unfold Tower.TowerData.Strue
    rw [hDlt, smul_apply, smul_apply,
        (BoussinesqBlowup.Evolution.Tower.steeringProfile_core_jets Pr).2.1,
      Cof_deriv_along_aux_Jop_apply]
    ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    unfold Tower.TowerData.StrueR
    rw [ite_eq_right hk]
    have hG : fderiv ℝ (T'.Vlt k t) (T'.nodeRel k t) =
        Dhat0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) := by
      have hndk : nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) k t = T'.node k t := by
        rw [hnodeN k (by omega), max_eq_left (hinsAll k (by omega))]
      have hrk : 0 < g.rad (T'.node k t) := by
        have := hradN k (by omega) t ⟨ht0, ht.2⟩; rwa [max_eq_left (hinsAll k (by omega))] at this
      rw [run_solvesStagePre_aux_DVlt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) T' (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
          (rateHist T') k t
        (by rw [← htInTT k (by omega)]; exact hinsAll k (by omega))
        (hvel k (by omega) t ⟨ht0, ht.2⟩ (fun i hi ↦ hinsAll i (by omega))) hndk
        (run_solvesStagePre_aux_diffSt (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t _ hrk) (fun i ↦
          hdiffAt k (by omega) i.val i.isLt)]
      unfold Dhat0 steerS0
      rw [dite_eq_right (show ¬ (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k = 0 from hk),
          dite_eq_right (show ¬ (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).k = 0 from hk)]
      congr 1
      · unfold nodeGrads
        rw [Fin.sum_univ_eq_sum_range (fun m ↦
            fderiv ℝ ((fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
              (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') m).v t)
          (nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) k t -
            nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) m t)) k]
        change _ = ∑ m : Fin (k - 1 + 1),
            fderiv ℝ ((fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
              (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') m.val).v t)
          (nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (k - 1 + 1) t -
            nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) m.val t)
        rw [Fin.sum_univ_eq_sum_range (fun m ↦
            fderiv ℝ ((fieldOf (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
              (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') m).v t)
          (nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (k - 1 + 1) t -
            nodeN (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
            (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) m t)) (k - 1 + 1),
            Nat.sub_add_cancel hk1]
      · show rateHist T' t • _ = deriv T'.pl.ψ t • _
        rw [hnN k (by omega)]
        rfl
    rw [hG]
    ring

/-- The steering equation solved in the frame of the crossing member. -/
private theorem run_solvesStagePre_crossFrame_aux_lawSolve {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Λ₁ : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hpn : T'.pl.P (k + 1) = pn)
    (hΓF : StepFactsFrame Kop χ₀ hχ T T' b k {pn with Λ := Λ₁} c t₁ Γ)
    (hcap : t₁ ≤ T'.pl.ofSlow k (8 / 5))
    (t : ℝ) (ht' : t ∈ Ioo (T.pl.t k) t₁)
    (hJ : ∀ i : Fin (k + 1), ‖nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera)
      (rateHist T') t i‖ < Γ.RJ)
    (e₀ e₁ : ℝ) (hden : 1 / 2 <
      sigW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) - e₁)
    (hψ : deriv T'.pl.ψ t = -(T'.StrueR k t) + e₀ + deriv T'.pl.ψ t * e₁) :
    deriv T'.pl.ψ t =
      (aW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Γ.RJ
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t)
        (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) + e₀) /
      denClamp (sigW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) - e₁) := by
  have ht : t ∈ Icc (T.pl.t k) t₁ := ⟨ht'.1.le, ht'.2.le⟩
  have hstrain := run_solvesStagePre_crossFrame_aux_strain Kop hK χ₀ hχ ηc Cg T T' b hηb k pn Λ₁ c
      t₁ Γ hrun hB hpn hΓF hcap t ht'
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera).tIn j =
      T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hΓF.frameOK.tIn_mono m (k + 1) hm
    rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this
    exact this
  obtain ⟨-, hpar, hlevr, -⟩ :=
    historyOf_reads T T' b k {pn with Λ := Λ₁} Γ.box.Tera t ((htInle (k + 1) le_rfl).trans ht.1)
    ((htInle k (by omega)).trans ht.1)
  have hlev' := hΓF.level t ⟨ht.1, ht.2⟩ _ (mem_closedBall_self hΓF.r_pos.le)
  have hn : T'.pl.xiN k t ≠ 0 := by
    intro h0
    have : level (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) = 0 := by
      rw [hlevr, h0, inner_zero_right]
    exact (hΓF.boxOK.lev.trans hlev').ne' this
  rw [hstrain] at hψ
  have hsol := run_solvesStagePre_aux_solve (T'.pl.xiN k t) hn
      (Dhat0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t))
      (steerS0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t)) (deriv T'.pl.ψ t) e₀ e₁ hψ
  have hRJ : 0 < Γ.RJ := (norm_nonneg _).trans_lt (hJ ⟨0, by omega⟩)
  have hclamp :
      clampOp Γ.RJ (Dhat0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t)) =
      Dhat0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) := by
    refine run_solvesStagePre_aux_clampOp _ ?_
    unfold Dhat0
    split_ifs with h0
    · rw [norm_zero]; exact hRJ
    · exact hJ _
  have haW : aW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Γ.RJ
      ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t)
      (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) =
      inner ℝ (T'.pl.xiN k t) (Dhat0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t)
        (perp (T'.pl.xiN k t))) / ‖T'.pl.xiN k t‖ ^ 2 := by
    unfold aW; rw [hclamp, hpar]
  have hsig : sigW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) =
      -inner ℝ (T'.pl.xiN k t) (steerS0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) (perp (T'.pl.xiN k t))) /
      ‖T'.pl.xiN k t‖ ^ 2 := by
    unfold sigW; rw [hpar]
  unfold denClamp
  rw [max_eq_left hden.le, haW]
  rw [hsig] at hden ⊢
  have hpos : (0 : ℝ) < -inner ℝ (T'.pl.xiN k t)
      (steerS0 (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t)
      (perp (T'.pl.xiN k t))) / ‖T'.pl.xiN k t‖ ^ 2 - e₁ := by linarith
  exact (eq_div_iff hpos.ne').2 hsol

/-- The window law identity in the frame of the crossing member. -/
private theorem run_solvesStagePre_crossFrame_aux_winId {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Λ₁ : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hpn : T'.pl.P (k + 1) = pn)
    (hΓF : StepFactsFrame Kop χ₀ hχ T T' b k {pn with Λ := Λ₁} c t₁ Γ)
    (hcap : t₁ ≤ T'.pl.ofSlow k (8 / 5))
    (hJ : ∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t i‖ < Γ.RJ)
    (t : ℝ) (ht' : t ∈ Ioo (T.pl.t k) t₁) (e₀ : ℝ) (hψ : deriv T'.pl.ψ t = -(T'.StrueR k t) + e₀) :
    deriv T'.pl.ψ t =
      (aW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Γ.RJ
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t)
        (nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) + e₀) /
      denClamp (sigW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
        ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t)) := by
  have ht : t ∈ Icc (T.pl.t k) t₁ := ⟨ht'.1.le, ht'.2.le⟩
  have hsig : 3 / 4 < sigW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
      ((historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) t) :=
    hΓF.sigW_ok t ⟨ht.1, ht.2⟩ _ (mem_closedBall_self hΓF.r_pos.le)
  have h := run_solvesStagePre_crossFrame_aux_lawSolve Kop hK χ₀ hχ ηc Cg T T' b hηb k pn Λ₁ c t₁ Γ
      hrun hB hpn hΓF hcap t ht' (hJ t ht)
    e₀ 0 (by linarith) (by rw [mul_zero, add_zero]; exact hψ)
  rwa [sub_zero] at h

/-- `run_solvesStagePre` with the stage equations written in the frame of the crossing member, whose
layer parameter `Λ₁` may differ. -/
theorem run_solvesStagePre_crossFrame {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams)
    (Λ₁ : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hpn : T'.pl.P (k + 1) = pn)
    (hΓF : StepFactsFrame Kop χ₀ hχ T T' b k {pn with Λ := Λ₁} c t₁ Γ)
    (hJ : ∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t i‖ < Γ.RJ)
    (hcap : t₁ ≤ T'.pl.ofSlow k (8 / 5)) :
    SolvesStagePre Kop χ₀ hχ T T' b k {pn with Λ := Λ₁} c t₁ Γ := by
  have hmemZ : ∀ s ∈ Icc 0 t₁, (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) s ∈
      Region (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ :=
        fun s hs ↦ hΓF.mem s hs (mem_closedBall_self hΓF.r_pos.le)
  have hrun' := hrun
  obtain ⟨-, -, -, -, htkm, -, -, -, -, -, -, hwin, -, -, -, hman, -, -, -, -⟩ := hrun'
  refine ⟨hΓF.cont, hmemZ, fun t ht ↦ ?_, fun sv σv tEnd hms hte hnc t ht ↦ ?_⟩
  · have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hψ : HasDerivAt T'.pl.ψ (-(T'.StrueR k t)) t :=
      (hwin t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hsol := run_solvesStagePre_crossFrame_aux_winId Cg Kop hK χ₀ hχ ηc T T' b hηb k pn Λ₁ c t₁
        Γ hrun hB hpn hΓF hcap hJ t ht' 0
      (by rw [add_zero]; exact hψ.deriv)
    have hψ' : HasDerivAt T'.pl.ψ (rateMap (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) (lawW (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Γ.RJ)
        (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) t := by
      refine hψ.congr_deriv ?_
      rw [← hψ.deriv, hsol, add_zero]
      rfl
    exact run_solvesStagePre_crossFrame_aux_ode Cg Kop hK χ₀ hχ ηc T T' b hηb k pn Λ₁ c t₁ Γ hrun hB
        hpn hΓF hcap _ t ht' hψ'
  · have hϖ : 0 < T'.pl.varpiS k := hΓF.boxOK.varpi.trans_le (hΓF.varpi (hms.trans hte)).1
    have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨htkm.trans ht.1, ht.2.trans_le hte⟩
    have hψ := run_solvesStagePre_aux_openLaw T T' k c t₁ hman htkm hϖ tEnd hms hte hnc t ht
    have hsol := run_solvesStagePre_crossFrame_aux_winId Cg Kop hK χ₀ hχ ηc T T' b hηb k pn Λ₁ c t₁
        Γ hrun hB hpn hΓF hcap hJ t ht' _ hψ.deriv
    have hψ' : HasDerivAt T'.pl.ψ (rateMap (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ)
        (lawO (frameOf T b k {pn with Λ := Λ₁} Γ.box.Tera)
          (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
          (historyOf T T' b k {pn with Λ := Λ₁} Γ.box.Tera) (rateHist T') t) t := by
      refine hψ.congr_deriv ?_
      rw [← hψ.deriv, hsol]
      rfl
    exact run_solvesStagePre_crossFrame_aux_ode Cg Kop hK χ₀ hχ ηc T T' b hηb k pn Λ₁ c t₁ Γ hrun hB
        hpn hΓF hcap _ t ht' hψ'

end Evolution
end Ring
end EulerBlowup
