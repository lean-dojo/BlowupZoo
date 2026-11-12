/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns.SolvesStage
import EulerBlowup.Evolution.Repack.Phases.WindowManoeuvre
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Evolution.MemberRuns.PreCrossing
import CAS.CEGA
import BoussinesqBlowup.Tower.BaseRun.Built.Reduced

/-!
# Stage runs after the crossing

We define the crossing slope `CrossSlope` of the over-tilt control and the stage equations after the
crossing, `SolvesStagePost`: the over-tilt law `lawV` and then the hold law `lawH`. After the
crossing a stage run with inactive clamps satisfies them (`run_solvesStagePost`), through the
derivative of the child coefficient (`run_solvesStagePost_aux_Cdot`) and the uniqueness of the
crossing slow time and slope (`run_solvesStagePost_aux_align`). Two partial runs of a stage have
the same history up to the stage time (`members_agree_aux_prefix`).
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

/-- `σv` is the slope at the crossing slow time `sv` of the over-tilt control of the child
coefficient. -/
@[expose]
def CrossSlope {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (sv σv : ℝ) : Prop :=
  HasDerivWithinAt (fun s ↦
    overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s))) σv
    (Iic sv) sv

/-- After the crossing the run solves the stage equations with the over-tilt law `lawV` and then the
hold law `lawH`, and ψ has the over-tilt rate at the crossing time. -/
structure SolvesStagePost {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (Γ : StepConsts k) : Prop where
  /-- During the over-tilt the history solves the tower system with `lawV`. -/
  overTilt : ∀ (sv σv : ℝ), T'.pl.manStart (k + 1) ≤ t₁ → Crossed T' k sv → CrossSlope T' k sv σv →
    ∀ t ∈ Ioo (T'.pl.ofSlow k sv) (min t₁ (T'.pl.ofSlow k (sv + c.D))),
      HasDerivAt (historyOf T T' b k pn Γ.box.Tera)
        (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawV (frameOf T b k pn Γ.box.Tera)
            (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
              (Tower.TowerData.cwt T') t
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T')) t
  /-- During the hold the history solves the tower system with `lawH`. -/
  hold : ∀ (sv σv : ℝ), T'.pl.manStart (k + 1) ≤ t₁ → Crossed T' k sv → CrossSlope T' k sv σv →
    ∀ t ∈ Ioo (T'.pl.ofSlow k (sv + c.D)) t₁,
      HasDerivAt (historyOf T T' b k pn Γ.box.Tera)
        (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawH (frameOf T b k pn Γ.box.Tera)
            (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
              (Tower.TowerData.cwt T') t
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T')) t
  /-- At the crossing time ψ has derivative equal to the rate of `lawV`. -/
  cross : ∀ (sv σv : ℝ), T'.pl.manStart (k + 1) ≤ t₁ → Crossed T' k sv → CrossSlope T' k sv σv →
    T'.pl.ofSlow k sv < t₁ →
    HasDerivAt T'.pl.ψ
      (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawV (frameOf T b k pn Γ.box.Tera)
          (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (T'.pl.ofSlow k sv)) (T'.pl.ofSlow k sv)

/-- The child coefficient is `ψ₀ ⟨ξ_{k+1}, ξ_k⟩ / ⟨ξ_{k+1}^⊥, ξ_k⟩`. -/
private theorem run_solvesStagePost_aux_childC_eq {κ : ℝ} {Pr : Profiles}
    (T' : BoussinesqBlowup.Tower.TowerData κ Pr)
    (k : ℕ) (t : ℝ) :
    T'.childC k t = T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) t) (T'.xiN k t) /
      inner ℝ (perp (T'.xiN (k + 1) t)) (T'.xiN k t) := by
  unfold Tower.TowerData.childC
  rw [inner_smul_right, inner_smul_right]
  by_cases h0 : ‖T'.xiN k t‖ = 0
  · have hη : T'.xiN k t = 0 := norm_eq_zero.1 h0
    simp [hη]
  · rw [mul_div_assoc, mul_div_mul_left _ _ (inv_ne_zero h0), ← mul_div_assoc]

/-- The derivative of `ψ₀ ⟨ξ, η⟩ / ⟨ξ^⊥, η⟩` along wave vectors with derivatives `-D₀ᵀ ξ`,
`-D₁ᵀ η`. -/
private theorem run_solvesStagePost_aux_quot (ψ₀ : ℝ) (ξ η : ℝ → R2) (D₀ D₁ : R2 →L[ℝ] R2) (t : ℝ)
    (hξ : HasDerivAt ξ (-(ContinuousLinearMap.adjoint D₁) (ξ t)) t)
    (hη : HasDerivAt η (-(ContinuousLinearMap.adjoint D₀) (η t)) t)
    (hL : inner ℝ (perp (ξ t)) (η t) ≠ 0) :
    HasDerivAt (fun s ↦ ψ₀ * inner ℝ (ξ s) (η s) / inner ℝ (perp (ξ s)) (η s))
      (ψ₀ * (((-inner ℝ (ξ t) (D₁ (η t)) - inner ℝ (D₀ (ξ t)) (η t)) * inner ℝ (perp (ξ t)) (η t) -
          inner ℝ (ξ t) (η t) * (inner ℝ (ξ t) (D₁ (perp (η t))) -
            inner ℝ (D₀ (perp (ξ t))) (η t))) /
        inner ℝ (perp (ξ t)) (η t) ^ 2)) t := by
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  have hN := hξ.inner ℝ hη
  have hpξ : HasDerivAt (fun s ↦ perp (ξ s)) (Lp (-(ContinuousLinearMap.adjoint D₁) (ξ t))) t := by
    have := Lp.hasFDerivAt.comp_hasDerivAt t hξ
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    change perp (ξ s) = Lp (ξ s); rw [hLp]
  have hLd := hpξ.inner ℝ hη
  have h0 := ((hN.div hLd hL).const_mul ψ₀)
  have h : HasDerivAt (fun s ↦ ψ₀ * inner ℝ (ξ s) (η s) / inner ℝ (perp (ξ s)) (η s)) _ t :=
    h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      change _ = ψ₀ * ((fun t ↦ inner ℝ (ξ t) (η t)) / fun t ↦ inner ℝ (perp (ξ t)) (η t)) s
      simp only [Pi.div_apply]; ring)
  refine h.congr_deriv ?_
  rw [hLp]
  have e1 : inner ℝ (ξ t) (-(ContinuousLinearMap.adjoint D₀) (η t)) =
      -inner ℝ (D₀ (ξ t)) (η t) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have e2 : inner ℝ (-(ContinuousLinearMap.adjoint D₁) (ξ t)) (η t) =
      -inner ℝ (ξ t) (D₁ (η t)) := by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have e3 : inner ℝ (perp (ξ t)) (-(ContinuousLinearMap.adjoint D₀) (η t)) =
      -inner ℝ (D₀ (perp (ξ t))) (η t) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have e4 : inner ℝ (perp (-(ContinuousLinearMap.adjoint D₁) (ξ t))) (η t) =
      inner ℝ (ξ t) (D₁ (perp (η t))) := by
    rw [← hLp, map_neg, inner_neg_left, hLp, Layer.inner_perp_left,
      ContinuousLinearMap.adjoint_inner_left, neg_neg]
  rw [e1, e2, e3, e4]
  ring

/-- The derivative of the child coefficient is `CdotAt` at the history state, with the node
gradients and the rate of ψ. -/
private theorem run_solvesStagePost_aux_Cdot {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (hwfc : ∀ s ∈ Ioo (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧
      (1 ≤ k → (T'.nbg k s).WellFormed))
    (t : ℝ) (ht : t ∈ Ioo (T.pl.t k) t₁) :
    HasDerivAt (T'.pl.childC k)
      (CdotAt (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
        (historyOf T T' b k pn Γ.box.Tera t)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') t) (deriv T'.pl.ψ t)) t := by
  have htk : T.pl.t k ≤ t₁ := (ht.1.trans ht.2).le
  obtain ⟨hbase0, hvSt, hlay⟩ :=
    run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ htk
  obtain ⟨hA, -, -, htk₁, -, -, -, -, -, -, -, -, hψs, -, -, -, -, hreal, hNK, -⟩ := hrun
  have hAp := hA.pl
  have ht₁T : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T'.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T'.pl.t (j - 1); exact ((hAp.times (j - 1) (by omega)).1).symm
  have hmono := hΓ.frameOK.tIn_mono
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hmono m (k + 1) hm; rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this; exact this
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← hFtIn m hm]; exact (hΓ.frameOK.tIn_mem m hm).1
  have ht0 : 0 < t := (hΓ.tk_nonneg).trans_lt ht.1
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  have hxc : ∀ s ∈ Icc 0 t₁,
      xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) s = T'.xc s :=
    fun s _ ↦ (hreads s).2.2.2.1
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₁,
      HasDerivWithinAt (T'.node m) (T'.Vlt m s (T'.nodeRel m s)) (Icc (T'.pl.tIn m) t₁) s :=
        fun m hm s hs ↦
    hNK.nodes m hm s hs ((htIn0 m hm).trans (by rw [htInTT m hm]; exact hs.1))
  have hnodeN : ∀ j, j ≤ k + 1 →
      ∀ u, nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j u =
      T'.node j (max u (T.pl.tIn j)) := fun j hj u ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    exact (hreads u).2.2.2.2.1 ⟨j, by show j < k + 2; omega⟩
  have hradN : ∀ j, j ≤ k + 1 → ∀ u ∈ Icc 0 t₁, 0 < g.rad (T'.node j (max u (T.pl.tIn j))) :=
    fun j hj u hu ↦ by
    have hm := hΓ.mem u hu (mem_closedBall_self hΓ.r_pos.le)
    have := hm.2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩
    exact run_solvesStagePre_aux_radPos g _ this
  have hfield : ∀ n, n ≤ k + 2 → ∀ i, i < n →
      ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn i) t₁, 0 ≤ s →
      (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s) := by
    intro n hn i hi s hs hs0
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact (hbase0 s ⟨hs0, hs.2⟩).2.2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ((hlay i' (by omega)).2 s hs).2.2
  have hvel : ∀ n, n ≤ k + 2 → ∀ s ∈ Icc 0 t₁, (∀ i, i < n → T.pl.tIn i ≤ s) → ∀ y,
      UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') n
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') n) s y = T'.Vlt n s (y - T'.xc s) := fun n hn s hs hins y ↦
    run_solvesStagePre_aux_velL (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₁ hvSt
      (fun j s _ ↦ by
        have hj2 : j.val < k + 2 := j.isLt
        change T'.node j.val (max s (T.pl.tIn j.val)) =
            T'.node j.val (max s ((frameOf T b k pn Γ.box.Tera).tIn j.val))
        rw [hFtIn j.val (by omega)])
      n hn (hfield n hn) s hs (fun i hi ↦ by rw [hFtIn i (by omega)]; exact hins i hi) y
  have hinsAll : ∀ i, i < k + 2 → T.pl.tIn i ≤ t := fun i hi ↦ (htInle i (by omega)).trans ht.1.le
  have hdiffAt : ∀ m, m ≤ k + 1 → ∀ i, i < m → DifferentiableAt ℝ
      ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') i).v t) (T'.node m t - nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k
          pn Γ.box.Tera) i t) := by
    intro m hm i hi
    rw [hfield (k + 2) le_rfl i (by omega) t
        ⟨by rw [hFtIn i (by omega)]; exact hinsAll i (by omega), ht.2.le⟩ ht0.le,
      hnodeN i (by omega), max_eq_left (hinsAll i (by omega))]
    have hpt : 0 < g.rad (T'.node m t - T'.node i t + T'.nodeRel i t + T'.xc t) := by
      unfold Tower.TowerData.nodeRel
      rw [show T'.node m t - T'.node i t + (T'.node i t - T'.xc t) + T'.xc t = T'.node m t by abel]
      have := hradN m hm t ⟨ht0.le, ht.2.le⟩; rwa [max_eq_left (hinsAll m (by omega))] at this
    have hd : DifferentiableAt ℝ (T'.pl.uL i t) (T'.node m t - T'.node i t + T'.nodeRel i t) := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact run_solvesStagePre_aux_diffBaseAt T' b Cg hB t ht0.le _ hpt
      · exact run_solvesStagePre_aux_diffRealAt Kop χ₀ T' i t₁ t (hreal i hpos (by omega))
          ⟨by rw [← htInTT i (by omega)]; exact hinsAll i (by omega), ht.2.le⟩ _ hpt
    have hc := DifferentiableAt.comp (T'.node m t - T'.node i t) hd
        ((differentiableAt_id).add_const (T'.nodeRel i t))
    exact hc
  have hD : ∀ m, 1 ≤ m → m ≤ k + 1 → (T'.nbg m t).D t =
      (∑ i : Fin m,
        fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') i.val).v t)
          (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t -
            nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i.val t)) +
      rateHist T' t • vStGrad (frameOf T b k pn Γ.box.Tera)
        (g.rad (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t))
        (nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t -
          xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) t) := by
    intro m _ hm
    have hndm : nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t =
        T'.node m t := by
      rw [hnodeN m hm, max_eq_left (hinsAll m (by omega))]
    refine run_solvesStagePre_aux_D (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) T'
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') m t
        (by rw [← htInTT m hm]; exact hinsAll m (by omega))
      (hvel m (by omega) t ⟨ht0.le, ht.2.le⟩ (fun i hi ↦ hinsAll i (by omega))) hndm ?_
      (fun i ↦ hdiffAt m hm i.val i.isLt)
    have := hradN m hm t ⟨ht0.le, ht.2.le⟩
    rw [max_eq_left (hinsAll m (by omega))] at this
    exact run_solvesStagePre_aux_diffSt (frameOf T b k pn Γ.box.Tera)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t _ this
  set s : ℝ := (t + t₁) / 2 with hsdef
  have hts : t < s := by rw [hsdef]; linarith [ht.2]
  have hst : s < t₁ := by rw [hsdef]; linarith [ht.2]
  have hks : T.pl.t k < s := ht.1.trans hts
  obtain ⟨hwf1, hwf0⟩ := hwfc s ⟨hks, hst⟩
  have htrans : ∀ m, 1 ≤ m → m ≤ k + 1 → (T'.nbg m s).WellFormed →
      HasDerivAt (T'.pl.xiN m)
        (-(ContinuousLinearMap.adjoint ((T'.nbg m t).D t)) (T'.pl.xiN m t)) t := by
    intro m h1 hm hwf
    have htIns : T'.pl.tIn m < s := by rw [← htInTT m hm]; exact (htInle m hm).trans_lt hks
    have hR := Tower.realisedAtRing_restrict Kop χ₀ T' m t₁ s ⟨htIns.le, hst.le⟩ htIns
      (fun u hu ↦ (hnodes m hm u hu).differentiableWithinAt) (hreal m h1 hm)
    obtain ⟨R, hKin, -⟩ := hR
    have hT := (Tower.K1_xiN_transport_ring T' m s R hKin hwf).1
    have htI : t ∈ Icc (T'.pl.tIn m) s :=
      ⟨by rw [← htInTT m hm]; exact hinsAll m (by omega), hts.le⟩
    exact (hT t htI).hasDerivAt
        (Icc_mem_nhds (by rw [← htInTT m hm]; exact (htInle m hm).trans_lt ht.1) hts)
  have hξ := htrans (k + 1) (by omega) le_rfl hwf1
  obtain ⟨hchild, hpar, hlevr, -⟩ :=
    historyOf_reads T T' b k pn Γ.box.Tera t ((htInle (k + 1) le_rfl).trans ht.1.le)
    ((htInle k (by omega)).trans ht.1.le)
  have hlev' := hΓ.level t ⟨ht.1.le, ht.2.le⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hlev0 : inner ℝ (perp (T'.pl.xiN (k + 1) t)) (T'.pl.xiN k t) ≠ 0 := by
    rw [← hlevr]; exact (hΓ.boxOK.lev.trans hlev').ne'
  have hfun : T'.pl.childC k = fun s ↦
      T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) s) (T'.pl.xiN k s) /
      inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) :=
        funext fun s ↦ run_solvesStagePost_aux_childC_eq T'.pl k s
  rw [hfun]
  have hnN : ∀ j (hj : j ≤ k + 1),
      nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j t =
      ((historyOf T T' b k pn Γ.box.Tera) t).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩ :=
    fun j hj ↦ by
    unfold nodeN
    rw [dite_eq_left (show j < (frameOf T b k pn Γ.box.Tera).k + 2 by change j < k + 2; omega)]
    rfl
  have hD1 : (T'.nbg (k + 1) t).D t =
      Dhat1 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS1 (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t) := by
    rw [hD (k + 1) (by omega) le_rfl]
    congr 1
    show rateHist T' t • _ = deriv T'.pl.ψ t • _
    unfold steerS1
    rw [hnN (k + 1) le_rfl]
    rfl
  by_cases hk : k = 0
  · subst hk
    have hψd : HasDerivAt T'.pl.ψ (deriv T'.pl.ψ t) t :=
      ((hψs.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds ht0 ht.2)).hasDerivAt
    have hxi0 : ∀ s, T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) := fun s ↦ by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
    have hη0 : HasDerivAt (T'.pl.xiN 0) (deriv T'.pl.ψ t • perp (frameE2 (T'.pl.ψ t))) t :=
      (Tower.base_drive_level_aux_frameE2_hasDerivAt hψd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ hxi0 s)
    have hD₀J : Dhat0 (frameOf T b 0 pn Γ.box.Tera)
        (nodeGrads (frameOf T b 0 pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b 0 pn Γ.box.Tera) (rateHist T') t) +
        deriv T'.pl.ψ t • steerS0 (frameOf T b 0 pn Γ.box.Tera)
          (historyOf T T' b 0 pn Γ.box.Tera t) = deriv T'.pl.ψ t • Jop := by
      cas
    have hη : HasDerivAt (T'.pl.xiN 0)
        (-(ContinuousLinearMap.adjoint (deriv T'.pl.ψ t • Jop)) (T'.pl.xiN 0 t)) t := by
      refine hη0.congr_deriv ?_
      simp only [map_smul, Cof_deriv_along_aux_Jop_adjoint, hxi0, smul_apply, neg_apply,
        smul_neg, neg_neg, Cof_deriv_along_aux_Jop_apply]
    have hq := run_solvesStagePost_aux_quot (T'.pl.psi0 (0 + 1)) (T'.pl.xiN (0 + 1)) (T'.pl.xiN 0) _
        _ t hξ hη hlev0
    refine hq.congr_deriv ?_
    simp only [CdotAt, CdotBG]
    rw [max_eq_left hlev'.le, hchild, hpar, hlevr, hD1, hD₀J]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have hη := htrans k hk1 (by omega) (hwf0 hk1)
    have hD0 : (T'.nbg k t).D t =
        Dhat0 (frameOf T b k pn Γ.box.Tera)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
          deriv T'.pl.ψ t • steerS0 (frameOf T b k pn Γ.box.Tera)
          ((historyOf T T' b k pn Γ.box.Tera) t) := by
      rw [hD k hk1 (by omega)]
      unfold Dhat0 steerS0
      rw [dite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k = 0 from hk),
          dite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k = 0 from hk)]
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
            nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) m t)) (k - 1 +
            1), Nat.sub_add_cancel hk1]
      · show rateHist T' t • _ = deriv T'.pl.ψ t • _
        rw [hnN k (by omega)]
        rfl
    have hq := run_solvesStagePost_aux_quot (T'.pl.psi0 (k + 1)) (T'.pl.xiN (k + 1)) (T'.pl.xiN k) _
        _ t hξ hη hlev0
    refine hq.congr_deriv ?_
    simp only [CdotAt, CdotBG]
    rw [max_eq_left hlev'.le, hchild, hpar, hlevr, hD1, hD0]

/-- The crossing slow time and slope are unique: any other crossing with a slope of the same control
gives the same pair. -/
private theorem run_solvesStagePost_aux_align {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr) (k : ℕ) (t₁ : ℝ)
    (hϖ : 0 < T'.pl.varpiS k) (C : ℝ → ℝ) (sv' σv' sv σv : ℝ) (hpos' : 0 < sv')
    (hlt' : ∀ s ∈ Ico 0 sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s) < 1)
    (heq' : overTilt (T'.pl.psi0 (k + 1)) (flatControl sv') (C sv') = 1)
    (hslope' : HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s)) σv' (Iic sv') sv')
    (hC : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, C (T'.pl.slow k t') = T'.pl.childC k t')
    (hX : Crossed T' k sv) (hS : CrossSlope T' k sv σv) (hle : T'.pl.ofSlow k sv ≤ t₁) :
    sv' = sv ∧ σv' = σv := by
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.pl.ofSlow k) := fun a b hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hCC : ∀ s, 0 ≤ s → s ≤ sv → C s = T'.pl.childC k (T'.pl.ofSlow k s) := fun s hs hsv ↦ by
    have := hC _ ⟨hof0 s hs, (hofmono hsv).trans hle⟩; rwa [hofs] at this
  have hsv : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have := hX.2.1 sv' ⟨hpos'.le, h⟩
      rw [← hCC sv' hpos'.le h.le, heq'] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := hlt' sv ⟨hX.1.le, h⟩
      rw [hCC sv hX.1.le le_rfl, hX.2.2] at this
      exact absurd this (lt_irrefl _)
  subst hsv
  refine ⟨rfl, ?_⟩
  have hagree : ∀ s ∈ Iic sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s) =
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)) := by
    intro s hs
    rcases le_or_gt s 0 with h0 | h0
    · rw [BoussinesqBlowup.Evolution.Tower.run_solvesStagePost_aux_beta_nonpos _ _ s h0,
          BoussinesqBlowup.Evolution.Tower.run_solvesStagePost_aux_beta_nonpos _ _ s h0]
    · rw [hCC s h0.le hs]
  have h2 : HasDerivWithinAt (fun s ↦ overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s)) σv
      (Iic sv') sv' :=
    (show HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s))) σv
      (Iic sv') sv' from hS).congr (fun s hs ↦ hagree s hs) (hagree sv' self_mem_Iic)
  exact (uniqueDiffWithinAt_Iic sv').eq_deriv _ hslope' h2

/-- Inside the over-tilt interval ψ has derivative equal to the rate of `lawV`. -/
private theorem run_solvesStagePost_aux_overLaw {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (hwfc : ∀ s ∈ Ioo (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧
      (1 ≤ k → (T'.nbg k s).WellFormed))
    (hms : T'.pl.manStart (k + 1) ≤ t₁) (sv σv : ℝ) (hX : Crossed T' k sv)
    (hS : CrossSlope T' k sv σv)
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')
      (T'.pl.ofSlow k sv) t₁)
    (t : ℝ) (ht : t ∈ Ioo (T'.pl.ofSlow k sv) (min t₁ (T'.pl.ofSlow k (sv + c.D)))) :
    HasDerivAt T'.pl.ψ (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawV (frameOf T b k pn Γ.box.Tera)
        (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) t := by
  have htt₁ : t < t₁ := ht.2.trans_le (min_le_left _ _)
  have htD : t < T'.pl.ofSlow k (sv + c.D) := ht.2.trans_le (min_le_right _ _)
  have hD : 0 < c.D := by
    have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo
    rw [Tower.flatScheme.u0_eq] at h1; linarith
  have hϖ : 0 < T'.pl.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
  have hrun' := hrun
  obtain ⟨-, -, -, -, htkm, -, -, -, -, -, -, -, -, -, -, hman, -, -, -, -⟩ := hrun'
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hslmono : StrictMono (T'.pl.slow k) := fun a b' hab ↦ by cas
  have hmt : T'.pl.manStart (k + 1) < t := (hof0 sv hX.1.le).trans_lt ht.1
  have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨htkm.trans hmt, htt₁⟩
  have hsvle : T'.pl.ofSlow k sv ≤ t₁ := ht.1.le.trans htt₁.le
  obtain ⟨ψref, pe, C, SD, -, hψref, hexc, hCψ⟩ := hman hms
  obtain ⟨sv', σv', hpos', hlt', heq', hslope', hpe, -⟩ := hexc
  obtain ⟨rfl, rfl⟩ := run_solvesStagePost_aux_align T' k t₁ hϖ C sv' σv' sv σv hpos'
      hlt' heq' hslope'
    (fun t' ht' ↦ (hCψ t' ht').1) hX hS hsvle
  obtain ⟨hCf', hCh'⟩ := hΓ.reads sv' hX hsvle t ⟨ht.1.le, htt₁.le⟩ _
      (mem_closedBall_self hΓ.r_pos.le)
  have hlev' := hΓ.level t ⟨ht'.1.le, htt₁.le⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have hmk : T.pl.tIn k ≤ T.pl.t k := by
    have := hΓ.frameOK.tIn_mono k (k + 1) (by omega)
    rw [hFtIn k (by omega), hFtIn (k + 1) le_rfl] at this; exact this
  obtain ⟨-, -, -, hC⟩ := historyOf_reads T T' b k pn Γ.box.Tera t
    (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht'.1.le) (hmk.trans ht'.1.le)
  have hCpos : 0 < T'.pl.childC k t := by rw [← hC]; exact hΓ.boxOK.C.trans hCf'
  set pd : PhaseData := phaseDataOf T' k sv' σv' c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor
  have hclampC : clampC (frameOf T b k pn Γ.box.Tera) pd (historyOf T T' b k pn Γ.box.Tera t) =
      T'.pl.childC k t := by
    rw [clampC_eq _ pd _ hlev'.le hCf'.le hCh'.le]; exact hC
  obtain ⟨hgr, hden⟩ := hclamp t ⟨ht.1.le, htt₁.le⟩
  have hCdot := run_solvesStagePost_aux_Cdot Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun
      hB hΓ hwfc t ht'
  rw [local_step_repack_window_aux_CdotAt] at hCdot
  set u : ℝ → ℝ := fun t' ↦ T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) - sv' with hu
  have hnear : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (T'.pl.ofSlow k sv') (min t₁ (T'.pl.ofSlow k (sv' + c.D))) :=
    Ioo_mem_nhds ht.1 ht.2
  have heqf : T'.pl.ψ =ᶠ[𝓝 t] fun t' ↦ ψref t' + T'.pl.psi0 (k + 1) *
      ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D (u t')
        (T'.pl.childC k t') := by
    refine hnear.mono fun t' ht'' ↦ ?_
    have hmt' : T'.pl.manStart (k + 1) ≤ t' := (hof0 sv' hX.1.le).trans ht''.1.le
    have ht'₁ : t' ≤ t₁ := ht''.2.le.trans (min_le_left _ _)
    have hs1 : sv' < T'.pl.slow k t' := by rw [← hofs sv']; exact hslmono ht''.1
    have hs2 : T'.pl.slow k t' ≤ sv' + c.D := by
      rw [← hofs (sv' + c.D)]; exact (hslmono (ht''.2.trans_le (min_le_right _ _))).le
    have hs0 : 0 ≤ T'.pl.slow k t' := hX.1.le.trans hs1.le
    obtain ⟨hC', hψ'⟩ := hCψ t' ⟨hmt', ht'₁⟩
    rw [hψ', hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.2 hs1), ite_eq_left hs2, hC']
    rfl
  have h1 : HasDerivAt ψref (-(T'.StrueR k t)) t :=
    (hψref t ⟨hmt.le, htt₁.le⟩).hasDerivAt (Icc_mem_nhds hmt htt₁)
  set P3 : ℝ × ℝ × ℝ → ℝ :=
    fun w ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' w.1 w.2.1 w.2.2 with hP3
  have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hw : ((c.D, u t, T'.pl.childC k t) : ℝ × ℝ × ℝ) ∈ {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    ⟨hD.ne', hCpos.ne'⟩
  have hfd : HasFDerivAt P3 (fderiv ℝ P3 (c.D, u t, T'.pl.childC k t)) (c.D,
      u t, T'.pl.childC k t) :=
    (((BoussinesqBlowup.Evolution.Tower.flatOverTiltControl_contDiffOn
      (T'.pl.psi0 (k + 1)) σv').differentiableOn (by simp)) _ hw).differentiableAt
      (hΩ.mem_nhds hw) |>.hasFDerivAt
  have hu' : HasDerivAt u (T'.pl.varpiS k) t := by cas
  set Cd : ℝ := Cdot0 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      (historyOf T T' b k pn Γ.box.Tera t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
    deriv T'.pl.ψ t * Cdot1 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      (historyOf T T' b k pn Γ.box.Tera t)
    with hCd
  have hγ : HasDerivAt (fun t' ↦ ((c.D, u t', T'.pl.childC k t') : ℝ × ℝ × ℝ))
      ((0 : ℝ), T'.pl.varpiS k, Cd) t :=
    (hasDerivAt_const t c.D).prodMk (hu'.prodMk hCdot)
  have hcomp := hfd.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun t' ↦
      T'.pl.psi0 (k + 1) * ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D
      (u t') (T'.pl.childC k t'))
      (T'.pl.psi0 (k + 1) * (fderiv ℝ P3 (c.D, u t, T'.pl.childC k t))
        ((0 : ℝ), T'.pl.varpiS k, Cd)) t :=
    hcomp.const_mul _
  have h := (h1.add h2).congr_of_eventuallyEq heqf
  obtain ⟨hsu, hsC, -⟩ := BoussinesqBlowup.Evolution.Tower.flatOverTiltControl_deriv_slices
      (T'.pl.psi0 (k + 1)) σv' (D := c.D) (u := u t)
    (C := T'.pl.childC k t) hD.ne' hCpos.ne'
  have hlin : (fderiv ℝ P3 (c.D, u t, T'.pl.childC k t)) ((0 : ℝ), T'.pl.varpiS k, Cd) =
      T'.pl.varpiS k * Evolution.Tower.dPu pd (u t) (T'.pl.childC k t) +
        Cd * Evolution.Tower.dPC pd (u t) (T'.pl.childC k t) := by
    have e : (((0 : ℝ), T'.pl.varpiS k, Cd) : ℝ × ℝ × ℝ) =
        T'.pl.varpiS k • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + Cd • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      norm_num
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change _ = T'.pl.varpiS k * deriv (fun u' ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D u'
          (T'.pl.childC k t)) (u t) +
      Cd * deriv (fun C' ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D (u t) C')
        (T'.pl.childC k t)
    rw [hsu, hsC]
  have hueq : pd.varpi * (t - pd.tCross) = u t := by
    change T'.pl.varpiS k * (t - T'.pl.ofSlow k sv') =
        T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) - sv'
    unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsv2 : BoussinesqBlowup.Evolution.Tower.svOf pd <
      BoussinesqBlowup.Evolution.Tower.slowOf pd t := by
    change T'.pl.varpiS k * (T'.pl.ofSlow k sv' - T'.pl.manStart (k + 1)) <
        T'.pl.varpiS k * (t - T'.pl.manStart (k + 1))
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right ht.1 _) hϖ
  have hs : BoussinesqBlowup.Evolution.Tower.slowOf pd t -
      BoussinesqBlowup.Evolution.Tower.svOf pd =
      pd.varpi * (t - pd.tCross) := by
    unfold Evolution.Tower.slowOf Evolution.Tower.svOf; ring
  have hp1 : pd.psi0 = T'.pl.psi0 (k + 1) := rfl
  have hp2 : pd.varpi = T'.pl.varpiS k := rfl
  have hp3 : pd.levFloor = Γ.box.levFloor := rfl
  have hdC : Evolution.Tower.dPsiC pd (BoussinesqBlowup.Evolution.Tower.slowOf pd t)
      (clampC (frameOf T b k pn Γ.box.Tera) pd ((historyOf T T' b k pn Γ.box.Tera) t)) =
      T'.pl.psi0 (k + 1) * Evolution.Tower.dPC pd (u t) (T'.pl.childC k t) := by
    rw [(BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_post pd hsv2 _).2,
        hs, hueq, hclampC, hp1]
  rw [hdC, hp1, hp3] at hden
  have hgrD : clampGr (frameOf T b k pn Γ.box.Tera) Γ.RJ
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) =
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) :=
    lawU_smooth_aux_clampGr_eq _ fun i ↦ (hgr i).2
  have hv : deriv T'.pl.ψ t = -(T'.StrueR k t) + T'.pl.psi0 (k + 1) *
      (T'.pl.varpiS k * Evolution.Tower.dPu pd (u t) (T'.pl.childC k t) +
      Cd * Evolution.Tower.dPC pd (u t) (T'.pl.childC k t)) := by rw [← hlin]; exact h.deriv
  set e₀ : ℝ := T'.pl.varpiS k * T'.pl.psi0 (k + 1) * Evolution.Tower.dPu pd (u t)
      (T'.pl.childC k t) +
    T'.pl.psi0 (k + 1) * Evolution.Tower.dPC pd (u t) (T'.pl.childC k t) *
      Cdot0 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) with he₀
  set e₁ : ℝ := T'.pl.psi0 (k + 1) * Evolution.Tower.dPC pd (u t) (T'.pl.childC k t) *
    Cdot1 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t)
  have hψ' : deriv T'.pl.ψ t = -(T'.StrueR k t) + e₀ + deriv T'.pl.ψ t * e₁ := by linarith
  have hsolve := run_solvesStagePre_aux_lawSolve Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun hB
      hΓ t ⟨ht'.1.le, ht'.2.le⟩ (fun i ↦ (hgr i).2)
    e₀ e₁ hden hψ'
  refine h.congr_deriv ?_
  rw [hlin, ← hv, hsolve]
  change _ = lawV (frameOf T b k pn Γ.box.Tera) pd Γ.RJ t ((historyOf T T' b k pn Γ.box.Tera) t)
      (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)
  unfold lawV
  rw [hueq, hclampC, hgrD, hp1, hp2, hp3]
  congr 1
  rw [he₀]
  ring

/-- Inside the hold interval ψ has derivative equal to the rate of `lawH`. -/
private theorem run_solvesStagePost_aux_holdLaw {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (hwfc : ∀ s ∈ Ioo (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧
      (1 ≤ k → (T'.nbg k s).WellFormed))
    (hms : T'.pl.manStart (k + 1) ≤ t₁) (sv σv : ℝ) (hX : Crossed T' k sv)
    (hS : CrossSlope T' k sv σv)
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')
      (T'.pl.ofSlow k sv) t₁)
    (t : ℝ) (ht : t ∈ Ioo (T'.pl.ofSlow k (sv + c.D)) t₁) :
    HasDerivAt T'.pl.ψ (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawH (frameOf T b k pn Γ.box.Tera)
        (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) t := by
  have htt₁ : t < t₁ := ht.2
  have hD : 0 < c.D := by
    have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo
    rw [Tower.flatScheme.u0_eq] at h1; linarith
  have hϖ : 0 < T'.pl.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
  have hrun' := hrun
  obtain ⟨-, -, -, -, htkm, -, -, -, -, -, -, -, -, -, -, hman, -, -, -, -⟩ := hrun'
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hslmono : StrictMono (T'.pl.slow k) := fun a b' hab ↦ by cas
  have hofmono : Monotone (T'.pl.ofSlow k) := fun a b' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hsvt : T'.pl.ofSlow k sv < t := (hofmono (le_add_of_nonneg_right hD.le)).trans_lt ht.1
  have hmt : T'.pl.manStart (k + 1) < t := (hof0 sv hX.1.le).trans_lt hsvt
  have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨htkm.trans hmt, htt₁⟩
  have hsvle : T'.pl.ofSlow k sv ≤ t₁ := hsvt.le.trans htt₁.le
  obtain ⟨ψref, pe, C, SD, -, hψref, hexc, hCψ⟩ := hman hms
  obtain ⟨sv', σv', hpos', hlt', heq', hslope', hpe, -⟩ := hexc
  obtain ⟨rfl, rfl⟩ := run_solvesStagePost_aux_align T' k t₁ hϖ C sv' σv' sv σv hpos'
      hlt' heq' hslope'
    (fun t' ht' ↦ (hCψ t' ht').1) hX hS hsvle
  obtain ⟨hCf', hCh'⟩ := hΓ.reads sv' hX hsvle t ⟨hsvt.le, htt₁.le⟩ _
      (mem_closedBall_self hΓ.r_pos.le)
  have hlev' := hΓ.level t ⟨ht'.1.le, htt₁.le⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have hmk : T.pl.tIn k ≤ T.pl.t k := by
    have := hΓ.frameOK.tIn_mono k (k + 1) (by omega)
    rw [hFtIn k (by omega), hFtIn (k + 1) le_rfl] at this; exact this
  obtain ⟨-, -, -, hC⟩ := historyOf_reads T T' b k pn Γ.box.Tera t
    (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht'.1.le) (hmk.trans ht'.1.le)
  have hCpos : 0 < T'.pl.childC k t := by rw [← hC]; exact hΓ.boxOK.C.trans hCf'
  set pd : PhaseData := phaseDataOf T' k sv' σv' c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor
  have hclampC : clampC (frameOf T b k pn Γ.box.Tera) pd (historyOf T T' b k pn Γ.box.Tera t) =
      T'.pl.childC k t := by
    rw [clampC_eq _ pd _ hlev'.le hCf'.le hCh'.le]; exact hC
  obtain ⟨hgr, hden⟩ := hclamp t ⟨hsvt.le, htt₁.le⟩
  have hCdot := run_solvesStagePost_aux_Cdot Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun
      hB hΓ hwfc t ht'
  rw [local_step_repack_window_aux_CdotAt] at hCdot
  have hnear : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (T'.pl.ofSlow k (sv' + c.D)) t₁ := Ioo_mem_nhds ht.1 ht.2
  have hhold : ∀ C', ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D c.D C' =
      holdControl (T'.pl.psi0 (k + 1)) C' :=
    fun C' ↦ BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_hold _ _ _ _ _
      (by have h := c.lo; have e : (ReducedSystem.u0 : ℝ) =
           Tower.flatScheme.u0 := (by rw [Tower.flatScheme.u0_eq]; norm_num [ReducedSystem.u0]);
             rw [e]; exact h)
      le_rfl
  have heqf : T'.pl.ψ =ᶠ[𝓝 t] fun t' ↦ ψref t' + T'.pl.psi0 (k + 1) *
      ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D c.D (T'.pl.childC k t') := by
    refine hnear.mono fun t' ht'' ↦ ?_
    have hmt' : T'.pl.manStart (k + 1) ≤ t' :=
      ((hof0 sv' hX.1.le).trans (hofmono (le_add_of_nonneg_right hD.le))).trans ht''.1.le
    have ht'₁ : t' ≤ t₁ := ht''.2.le
    have hs1 : sv' + c.D < T'.pl.slow k t' := by rw [← hofs (sv' + c.D)]; exact hslmono ht''.1
    have hs0 : 0 ≤ T'.pl.slow k t' := by linarith [hX.1, hD]
    obtain ⟨hC', hψ'⟩ := hCψ t' ⟨hmt', ht'₁⟩
    rw [hψ', hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 hs1), hC']
    change _ = ψref t' + T'.pl.psi0 (k + 1) * ReducedSystem.flatOverTiltControl
        (T'.pl.psi0 (k + 1)) σv' c.D c.D
        (T'.pl.childC k t')
    rw [hhold]
  have h1 : HasDerivAt ψref (-(T'.StrueR k t)) t :=
    (hψref t ⟨hmt.le, htt₁.le⟩).hasDerivAt (Icc_mem_nhds hmt htt₁)
  set P3 : ℝ × ℝ × ℝ → ℝ :=
    fun w ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' w.1 w.2.1 w.2.2 with hP3
  have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hw : ((c.D, c.D, T'.pl.childC k t) : ℝ × ℝ × ℝ) ∈ {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    ⟨hD.ne', hCpos.ne'⟩
  have hfd : HasFDerivAt P3 (fderiv ℝ P3 (c.D, c.D, T'.pl.childC k t)) (c.D,
      c.D, T'.pl.childC k t) :=
    (((BoussinesqBlowup.Evolution.Tower.flatOverTiltControl_contDiffOn
      (T'.pl.psi0 (k + 1)) σv').differentiableOn (by simp)) _ hw).differentiableAt
      (hΩ.mem_nhds hw) |>.hasFDerivAt
  set Cd : ℝ := Cdot0 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
    deriv T'.pl.ψ t * Cdot1 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t) with hCd
  have hγ : HasDerivAt (fun t' ↦ ((c.D, c.D, T'.pl.childC k t') : ℝ × ℝ × ℝ))
      ((0 : ℝ), (0 : ℝ), Cd) t :=
    (hasDerivAt_const t c.D).prodMk ((hasDerivAt_const t c.D).prodMk hCdot)
  have hcomp := hfd.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun t' ↦
      T'.pl.psi0 (k + 1) * ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D
      c.D (T'.pl.childC k t'))
      (T'.pl.psi0 (k + 1) * (fderiv ℝ P3 (c.D, c.D, T'.pl.childC k t)) ((0 : ℝ), (0 : ℝ), Cd)) t :=
    hcomp.const_mul _
  have h := (h1.add h2).congr_of_eventuallyEq heqf
  obtain ⟨-, hsC, -⟩ := BoussinesqBlowup.Evolution.Tower.flatOverTiltControl_deriv_slices
      (T'.pl.psi0 (k + 1)) σv' (D := c.D) (u := c.D)
    (C := T'.pl.childC k t) hD.ne' hCpos.ne'
  have hPC : Evolution.Tower.dPC pd c.D (T'.pl.childC k t) =
      Evolution.Tower.dHold pd (T'.pl.childC k t) := by
    unfold Evolution.Tower.dPC Evolution.Tower.dHold
    congr 1
    funext x
    exact hhold x
  have hlin : (fderiv ℝ P3 (c.D, c.D, T'.pl.childC k t)) ((0 : ℝ), (0 : ℝ), Cd) =
      Cd * Evolution.Tower.dHold pd (T'.pl.childC k t) := by
    have e : (((0 : ℝ), (0 : ℝ), Cd) : ℝ × ℝ × ℝ) = Cd • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_smul, smul_eq_mul, ← hPC]
    change _ = Cd * deriv (fun C' ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D c.D C')
        (T'.pl.childC k t)
    rw [hsC]
  have hsv2 : BoussinesqBlowup.Evolution.Tower.svOf pd <
      BoussinesqBlowup.Evolution.Tower.slowOf pd t := by
    change T'.pl.varpiS k * (T'.pl.ofSlow k sv' - T'.pl.manStart (k + 1)) <
        T'.pl.varpiS k * (t - T'.pl.manStart (k + 1))
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hsvt _) hϖ
  have hs : BoussinesqBlowup.Evolution.Tower.slowOf pd t -
      BoussinesqBlowup.Evolution.Tower.svOf pd =
      pd.varpi * (t - pd.tCross) := by
    unfold Evolution.Tower.slowOf Evolution.Tower.svOf; ring
  have huD : c.D < pd.varpi * (t - pd.tCross) := by
    change c.D < T'.pl.varpiS k * (t - T'.pl.ofSlow k sv')
    have h1 := ht.1
    unfold Tower.TowerData.ofSlow at h1 ⊢
    rw [mul_sub]
    have : T'.pl.varpiS k * (T'.pl.manStart (k + 1) + (sv' + c.D) / T'.pl.varpiS k) <
        T'.pl.varpiS k * t :=
      mul_lt_mul_of_pos_left h1 hϖ
    rw [mul_add, mul_div_cancel₀ _ hϖ.ne'] at this
    rw [mul_add, mul_div_cancel₀ _ hϖ.ne']
    linarith
  have hPCu : Evolution.Tower.dPC pd (pd.varpi * (t - pd.tCross)) (T'.pl.childC k t) =
      Evolution.Tower.dHold pd (T'.pl.childC k t) := by
    unfold Evolution.Tower.dPC Evolution.Tower.dHold
    congr 1
    funext x
    exact BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_hold _ _ _ _ _
        (by have h := c.lo; have e : (ReducedSystem.u0 : ℝ) =
             Tower.flatScheme.u0 := (by rw [Tower.flatScheme.u0_eq]; norm_num [ReducedSystem.u0]);
               rw [e]; exact h)
        huD.le
  have hp1 : pd.psi0 = T'.pl.psi0 (k + 1) := rfl
  have hp3 : pd.levFloor = Γ.box.levFloor := rfl
  have hdC : Evolution.Tower.dPsiC pd (BoussinesqBlowup.Evolution.Tower.slowOf pd t)
      (clampC (frameOf T b k pn Γ.box.Tera) pd ((historyOf T T' b k pn Γ.box.Tera) t)) =
      T'.pl.psi0 (k + 1) * Evolution.Tower.dHold pd (T'.pl.childC k t) := by
    rw [(BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_post pd hsv2 _).2,
        hs, hclampC, hPCu, hp1]
  rw [hdC, hp1, hp3] at hden
  have hgrD : clampGr (frameOf T b k pn Γ.box.Tera) Γ.RJ
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) =
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) :=
    lawU_smooth_aux_clampGr_eq _ fun i ↦ (hgr i).2
  have hv : deriv T'.pl.ψ t = -(T'.StrueR k t) + T'.pl.psi0 (k + 1) *
      (Cd * Evolution.Tower.dHold pd (T'.pl.childC k t)) := by
    rw [← hlin]; exact h.deriv
  set e₀ : ℝ := T'.pl.psi0 (k + 1) * Evolution.Tower.dHold pd (T'.pl.childC k t) *
    Cdot0 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)
  set e₁ : ℝ := T'.pl.psi0 (k + 1) * Evolution.Tower.dHold pd (T'.pl.childC k t) *
    Cdot1 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t)
  have hψ' : deriv T'.pl.ψ t = -(T'.StrueR k t) + e₀ + deriv T'.pl.ψ t * e₁ := by linarith
  have hsolve := run_solvesStagePre_aux_lawSolve Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun hB
      hΓ t ⟨ht'.1.le, ht'.2.le⟩ (fun i ↦ (hgr i).2)
    e₀ e₁ hden hψ'
  refine h.congr_deriv ?_
  rw [hlin, ← hv, hsolve]
  change _ = lawH (frameOf T b k pn Γ.box.Tera) pd Γ.RJ t ((historyOf T T' b k pn Γ.box.Tera) t)
      (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)
  unfold lawH
  rw [hclampC, hgrD, hp1, hp3]

/-- The flat over-tilt control is 1 before the crossing, where its argument `u` is nonpositive. -/
private theorem run_solvesStagePost_aux_PD_nonpos (ψ₀ σv D u C : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1)
    (hC : C ≠ 0) (hu : u ≤ 0) :
    ReducedSystem.flatOverTiltControl ψ₀ σv D u C = 1 := by
  have hu0 : 0 < ReducedSystem.u0 := by norm_num [ReducedSystem.u0]
  have h0 : flatStep (u / ReducedSystem.u0) = 0 :=
    ReducedSystem.flatStep_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hu hu0.le)
  unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta
  rw [h0, mul_zero, add_zero, sub_zero, mul_one]
  have hpi : ψ₀ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  rw [show ψ₀ * (C * Real.tan ψ₀ / ψ₀) / C = Real.tan ψ₀ by field_simp,
      Real.arctan_tan (by linarith) hpi, div_self hψ.ne']

/-- At the crossing time ψ has derivative equal to the rate of `lawV`. -/
private theorem run_solvesStagePost_aux_crossLaw {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (ηc : ℝ → ℝ) (Cg : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (hwfc : ∀ s ∈ Ioo (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧
      (1 ≤ k → (T'.nbg k s).WellFormed))
    (hms : T'.pl.manStart (k + 1) ≤ t₁) (sv σv : ℝ) (hX : Crossed T' k sv)
    (hS : CrossSlope T' k sv σv)
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')
      (T'.pl.ofSlow k sv) t₁)
    (hsv₁ : T'.pl.ofSlow k sv < t₁) :
    HasDerivAt T'.pl.ψ (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawV (frameOf T b k pn Γ.box.Tera)
        (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (T'.pl.ofSlow k sv))
        (T'.pl.ofSlow k sv) := by
  set t : ℝ := T'.pl.ofSlow k sv with htdef
  have htt₁ : t < t₁ := hsv₁
  have hD : 0 < c.D := by
    have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo
    rw [Tower.flatScheme.u0_eq] at h1; linarith
  have hϖ : 0 < T'.pl.varpiS k := hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
  have hψ₀ : 0 < T'.pl.psi0 (k + 1) := hΓ.boxOK.psi.trans_le (hΓ.psi0 hms).1
  have hrun' := hrun
  obtain ⟨-, -, -, -, htkm, -, -, -, -, -, -, -, -, -, -, hman, -, -, -, -⟩ := hrun'
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hslmono : StrictMono (T'.pl.slow k) := fun a b' hab ↦ by cas
  have hmt : T'.pl.manStart (k + 1) < t := by
    rw [htdef]; unfold Tower.TowerData.ofSlow; exact lt_add_of_pos_right _ (div_pos hX.1 hϖ)
  have ht' : t ∈ Ioo (T.pl.t k) t₁ := ⟨htkm.trans hmt, htt₁⟩
  have hsvle : T'.pl.ofSlow k sv ≤ t₁ := htt₁.le
  obtain ⟨ψref, pe, C, SD, -, hψref, hexc, hCψ⟩ := hman hms
  obtain ⟨sv', σv', hpos', hlt', heq', hslope', hpe, -⟩ := hexc
  obtain ⟨rfl, rfl⟩ := run_solvesStagePost_aux_align T' k t₁ hϖ C sv' σv' sv σv hpos'
      hlt' heq' hslope'
    (fun t' ht' ↦ (hCψ t' ht').1) hX hS hsvle
  obtain ⟨hCf', hCh'⟩ := hΓ.reads sv' hX hsvle t ⟨le_rfl, htt₁.le⟩ _
      (mem_closedBall_self hΓ.r_pos.le)
  have hlev' := hΓ.level t ⟨ht'.1.le, htt₁.le⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have hmk : T.pl.tIn k ≤ T.pl.t k := by
    have := hΓ.frameOK.tIn_mono k (k + 1) (by omega)
    rw [hFtIn k (by omega), hFtIn (k + 1) le_rfl] at this; exact this
  obtain ⟨-, -, -, hC⟩ := historyOf_reads T T' b k pn Γ.box.Tera t
    (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht'.1.le) (hmk.trans ht'.1.le)
  have hCpos : 0 < T'.pl.childC k t := by rw [← hC]; exact hΓ.boxOK.C.trans hCf'
  set pd : PhaseData := phaseDataOf T' k sv' σv' c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor
  have hclampC : clampC (frameOf T b k pn Γ.box.Tera) pd (historyOf T T' b k pn Γ.box.Tera t) =
      T'.pl.childC k t := by
    rw [clampC_eq _ pd _ hlev'.le hCf'.le hCh'.le]; exact hC
  obtain ⟨hgr, -⟩ := hclamp t ⟨le_rfl, htt₁.le⟩
  have hCdot := run_solvesStagePost_aux_Cdot Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun
      hB hΓ hwfc t ht'
  rw [local_step_repack_window_aux_CdotAt] at hCdot
  have hψ1 : T'.pl.psi0 (k + 1) ≤ 1 := (hΓ.psi0 hms).2.trans hΓ.boxOK.psiHi
  have hsv1 : 1 ≤ sv' := hΓ.svCoast sv' hX hsvle
  set u : ℝ → ℝ := fun t' ↦ T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) - sv'
  have hut : u t = 0 := by grind
  have hslt : T'.pl.slow k t = sv' := by rw [htdef]; exact hofs sv'
  have hDt : t < T'.pl.ofSlow k (sv' + c.D) := by
    rw [htdef]; unfold Tower.TowerData.ofSlow
    have := div_lt_div_of_pos_right (show sv' < sv' + c.D by linarith) hϖ
    linarith
  have hnear : ∀ᶠ t' in 𝓝 t, t' ∈
      Ioo (T'.pl.manStart (k + 1)) (min t₁ (T'.pl.ofSlow k (sv' + c.D))) ∧
      T'.pl.childC k t' ∈ Ioi (0 : ℝ) :=
    Filter.Eventually.and (show ∀ᶠ t' in 𝓝 t, t' ∈
      Ioo (T'.pl.manStart (k + 1)) (min t₁ (T'.pl.ofSlow k (sv' + c.D))) from
      Ioo_mem_nhds hmt (lt_min htt₁ hDt)) (hCdot.continuousAt.eventually_mem (Ioi_mem_nhds hCpos))
  have heqf : T'.pl.ψ =ᶠ[𝓝 t] fun t' ↦ ψref t' + T'.pl.psi0 (k + 1) *
      ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D (u t') (T'.pl.childC k t') +
      T'.pl.psi0 (k + 1) * (flatStep (T'.pl.slow k t') - 1) := by
    refine hnear.mono fun t' hh ↦ ?_
    obtain ⟨ht'', hCt'⟩ := hh
    have ht'₁ : t' ≤ t₁ := ht''.2.le.trans (min_le_left _ _)
    have hs0 : 0 ≤ T'.pl.slow k t' := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [ht''.1])
    have hs2 : T'.pl.slow k t' ≤ sv' + c.D := by
      rw [← hofs (sv' + c.D)]; exact (hslmono (ht''.2.trans_le (min_le_right _ _))).le
    obtain ⟨hC', hψ'⟩ := hCψ t' ⟨ht''.1.le, ht'₁⟩
    have hCpos' : T'.pl.childC k t' ≠ 0 := ne_of_gt hCt'
    rw [hψ', hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    by_cases hs1 : T'.pl.slow k t' ≤ sv'
    · rw [ite_eq_left hs1]
      have hu0 : u t' ≤ 0 := by
        change T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) - sv' ≤ 0; rw [← hslow]; linarith
      change ψref t' + T'.pl.psi0 (k + 1) * flatStep (T'.pl.slow k t') =
        ψref t' + T'.pl.psi0 (k + 1) * ReducedSystem.flatOverTiltControl
          (T'.pl.psi0 (k + 1)) σv' c.D (u t')
          (T'.pl.childC k t') +
          T'.pl.psi0 (k + 1) * (flatStep (T'.pl.slow k t') - 1)
      rw [run_solvesStagePost_aux_PD_nonpos _ _ _ _ _ hψ₀ hψ1 hCpos' hu0]
      ring
    · rw [ite_eq_right hs1, ite_eq_left hs2, hC']
      change ψref t' + T'.pl.psi0 (k + 1) * ReducedSystem.flatOverTiltControl
          (T'.pl.psi0 (k + 1)) σv' c.D
          (T'.pl.slow k t' - sv')
          (T'.pl.childC k t') =
        ψref t' + T'.pl.psi0 (k + 1) * ReducedSystem.flatOverTiltControl
          (T'.pl.psi0 (k + 1)) σv' c.D (u t')
          (T'.pl.childC k t') +
          T'.pl.psi0 (k + 1) * (flatStep (T'.pl.slow k t') - 1)
      have hu' : u t' = T'.pl.slow k t' - sv' := rfl
      rw [hu', ReducedSystem.flatStep_of_one_le _ (hsv1.trans (not_le.1 hs1).le),
          sub_self, mul_zero, add_zero]
  have h1 : HasDerivAt ψref (-(T'.StrueR k t)) t :=
    (hψref t ⟨hmt.le, htt₁.le⟩).hasDerivAt (Icc_mem_nhds hmt htt₁)
  set P3 : ℝ × ℝ × ℝ → ℝ :=
    fun w ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' w.1 w.2.1 w.2.2
  have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hw : ((c.D, u t, T'.pl.childC k t) : ℝ × ℝ × ℝ) ∈ {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    ⟨hD.ne', hCpos.ne'⟩
  have hfd : HasFDerivAt P3 (fderiv ℝ P3 (c.D, u t, T'.pl.childC k t)) (c.D,
      u t, T'.pl.childC k t) :=
    (((BoussinesqBlowup.Evolution.Tower.flatOverTiltControl_contDiffOn
      (T'.pl.psi0 (k + 1)) σv').differentiableOn (by simp)) _ hw).differentiableAt
      (hΩ.mem_nhds hw) |>.hasFDerivAt
  have hu' : HasDerivAt u (T'.pl.varpiS k) t := by cas
  set Cd : ℝ := Cdot0 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) +
    deriv T'.pl.ψ t * Cdot1 (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) Γ.box.levFloor
      ((historyOf T T' b k pn Γ.box.Tera) t)
  have hγ : HasDerivAt (fun t' ↦ ((c.D, u t', T'.pl.childC k t') : ℝ × ℝ × ℝ))
      ((0 : ℝ), T'.pl.varpiS k, Cd) t :=
    (hasDerivAt_const t c.D).prodMk (hu'.prodMk hCdot)
  have hcomp := hfd.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun t' ↦
      T'.pl.psi0 (k + 1) * ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D
      (u t') (T'.pl.childC k t'))
      (T'.pl.psi0 (k + 1) * (fderiv ℝ P3 (c.D, u t, T'.pl.childC k t))
        ((0 : ℝ), T'.pl.varpiS k, Cd)) t :=
    hcomp.const_mul _
  have hsl : HasDerivAt (T'.pl.slow k) (T'.pl.varpiS k) t := by
    have : T'.pl.slow k = fun t' ↦ T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) :=
      funext fun t' ↦ hslow t'
    rw [this]
    exact (((hasDerivAt_id t).sub_const (T'.pl.manStart (k + 1))).const_mul
        (T'.pl.varpiS k)).congr_deriv (by simp)
  have hH : HasDerivAt (fun t' ↦ T'.pl.psi0 (k + 1) * (flatStep (T'.pl.slow k t') - 1))
      (T'.pl.psi0 (k + 1) * (deriv flatStep (T'.pl.slow k t) * T'.pl.varpiS k)) t :=
    ((((ReducedSystem.flatStep_contDiff.differentiable (by simp)) _).hasDerivAt.comp
      t hsl).sub_const
      1).const_mul _
  have h := ((h1.add h2).add hH).congr_of_eventuallyEq heqf
  have hHd : deriv flatStep (T'.pl.slow k t) = 0 := by
    rw [hslt]
    have hd : DifferentiableAt ℝ flatStep sv' :=
      (ReducedSystem.flatStep_contDiff.differentiable (by simp)) _
    have e1 : derivWithin flatStep (Ici sv') sv' = deriv flatStep sv' :=
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici sv')
    have e2 : derivWithin flatStep (Ici sv') sv' = 0 := by
      rw [derivWithin_congr (s := Set.Ici sv') (f := fun _ ↦ (1 : ℝ))
        (fun x (hx : x ∈ Set.Ici sv') ↦ ReducedSystem.flatStep_of_one_le x (hsv1.trans hx))
          (ReducedSystem.flatStep_of_one_le sv' hsv1)]
      simp
    rw [← e1, e2]
  obtain ⟨hsu, hsC, -⟩ := BoussinesqBlowup.Evolution.Tower.flatOverTiltControl_deriv_slices
      (T'.pl.psi0 (k + 1)) σv' (D := c.D) (u := u t)
    (C := T'.pl.childC k t) hD.ne' hCpos.ne'
  have hPu0 : Evolution.Tower.dPu pd (u t) (T'.pl.childC k t) = 0 := by
    unfold Evolution.Tower.dPu
    have hd : DifferentiableAt ℝ (fun u' ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D u'
          (T'.pl.childC k t)) (u t) := by
      have hi : DifferentiableAt ℝ (fun u' : ℝ ↦ ((c.D, u', T'.pl.childC k t) : ℝ × ℝ × ℝ)) (u t) :=
        (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))
      have hc := DifferentiableAt.comp (u t) hfd.differentiableAt hi
      exact hc
    change deriv (fun u' ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D
        u' (T'.pl.childC k t))
        (u t) = 0
    have e1 : derivWithin (fun u' ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D u' (T'.pl.childC k t))
        (Iic (u t)) (u t) =
        deriv (fun u' ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D
          u' (T'.pl.childC k t))
          (u t) :=
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (u t))
    have e2 : derivWithin (fun u' ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D u'
          (T'.pl.childC k t)) (Iic (u t))
        (u t) = 0 := by
      rw [derivWithin_congr (s := Set.Iic (u t)) (f := fun _ ↦ (1 : ℝ))
        (fun x (hx : x ∈ Set.Iic (u t)) ↦
          run_solvesStagePost_aux_PD_nonpos _ _ _ _ _ hψ₀ hψ1 hCpos.ne' (le_trans hx hut.le))
        (run_solvesStagePost_aux_PD_nonpos _ _ _ _ _ hψ₀ hψ1 hCpos.ne' hut.le)]
      simp
    rw [← e1, e2]
  have hPC0 : Evolution.Tower.dPC pd (u t) (T'.pl.childC k t) = 0 := by
    unfold Evolution.Tower.dPC
    change deriv (fun C' ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D (u t) C')
        (T'.pl.childC k t) = 0
    have hev :
        (fun C' ↦ ReducedSystem.flatOverTiltControl
          (T'.pl.psi0 (k + 1)) σv' c.D (u t) C') =ᶠ[𝓝 (T'.pl.childC k t)] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hCpos) fun C' hC' ↦
        run_solvesStagePost_aux_PD_nonpos _ _ _ _ _ hψ₀ hψ1 (ne_of_gt hC') hut.le
    rw [hev.deriv_eq, deriv_const]
  have hlin : (fderiv ℝ P3 (c.D, u t, T'.pl.childC k t)) ((0 : ℝ), T'.pl.varpiS k, Cd) = 0 := by
    have e : (((0 : ℝ), T'.pl.varpiS k, Cd) : ℝ × ℝ × ℝ) =
        T'.pl.varpiS k • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + Cd • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      norm_num
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hsu, ← hsC]
    have e1 : deriv (fun u' ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D u' (T'.pl.childC k t))
          (u t) = 0 := hPu0
    have e2 : deriv (fun C' ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv' c.D (u t) C')
        (T'.pl.childC k t) = 0 := hPC0
    rw [e1, e2, mul_zero, mul_zero, add_zero]
  have hueq : pd.varpi * (t - pd.tCross) = u t := by
    rw [hut]; change T'.pl.varpiS k * (t - T'.pl.ofSlow k sv') = 0; rw [htdef, sub_self, mul_zero]
  have hgrD : clampGr (frameOf T b k pn Γ.box.Tera) Γ.RJ
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) =
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t) :=
    lawU_smooth_aux_clampGr_eq _ fun i ↦ (hgr i).2
  have hsig : 3 / 4 < sigW (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t) :=
    hΓ.sigW_ok t ⟨ht'.1.le, ht'.2.le⟩ _ (mem_closedBall_self hΓ.r_pos.le)
  have hψ' : deriv T'.pl.ψ t = -(T'.StrueR k t) + 0 + deriv T'.pl.ψ t * 0 := by
    rw [h.deriv, hlin, hHd]; ring
  have hsolve := run_solvesStagePre_aux_lawSolve Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun hB
      hΓ t ⟨ht'.1.le, ht'.2.le⟩ (fun i ↦ (hgr i).2)
    0 0 (by linarith) hψ'
  refine h.congr_deriv ?_
  rw [← h.deriv, hsolve]
  change _ = lawV (frameOf T b k pn Γ.box.Tera) pd Γ.RJ t ((historyOf T T' b k pn Γ.box.Tera) t)
      (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t)
  unfold lawV
  rw [hueq, hclampC, hPu0, hPC0, hgrD]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]

/-- A stage run with inactive clamps after the crossing satisfies `SolvesStagePost`. -/
theorem run_solvesStagePost {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (Cg : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : StepConsts k)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁) (hB : T'.BaseOKRing Cg b)
      (hΓ : StepFactsCore Kop χ₀ hχ T T' b k pn c t₁ Γ)
    (hwfc : ∀ s ∈ Ioo (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧
      (1 ≤ k → (T'.nbg k s).WellFormed))
    (hclamp : ∀ sv σv : ℝ, Crossed T' k sv → CrossSlope T' k sv σv → T'.pl.ofSlow k sv ≤ t₁ →
      ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (T'.pl.ofSlow k sv) t₁) :
    SolvesStagePost Kop χ₀ hχ T T' b k pn c t₁ Γ := by
  have hrun' := hrun
  obtain ⟨-, -, -, -, htkm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hrun'
  have hϖ : ∀ _ : T'.pl.manStart (k + 1) ≤ t₁, 0 < T'.pl.varpiS k :=
    fun hms ↦ hΓ.boxOK.varpi.trans_le (hΓ.varpi hms).1
  have hof0 : ∀ hms : T'.pl.manStart (k + 1) ≤ t₁, ∀ s, 0 ≤ s → T'.pl.manStart (k + 1) ≤
      T'.pl.ofSlow k s := fun hms s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs (hϖ hms).le)
  refine ⟨fun sv σv hms hX hS t ht ↦ ?_, fun sv σv hms hX hS t ht ↦
      ?_, fun sv σv hms hX hS hlt ↦ ?_⟩
  · have ht' : t ∈ Ioo (T.pl.t k) t₁ :=
      ⟨(htkm.trans_le (hof0 hms sv hX.1.le)).trans ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hψ := run_solvesStagePost_aux_overLaw Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun hB hΓ
        hwfc hms sv σv hX hS
      (hclamp sv σv hX hS (ht.1.le.trans (ht.2.le.trans (min_le_left _ _)))) t ht
    exact run_solvesStagePre_aux_ode Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ _ t ht' hψ
  · have hD : 0 ≤ c.D := by
      have h1 : Tower.flatScheme.u0 ≤ c.D := c.lo; rw [Tower.flatScheme.u0_eq] at h1; linarith
    have hmono : T'.pl.ofSlow k sv ≤ T'.pl.ofSlow k (sv + c.D) := by
      unfold Tower.TowerData.ofSlow
      linarith [div_le_div_of_nonneg_right (le_add_of_nonneg_right hD : sv ≤ sv + c.D) (hϖ hms).le]
    have ht' : t ∈ Ioo (T.pl.t k) t₁ :=
      ⟨(htkm.trans_le (hof0 hms sv hX.1.le)).trans (hmono.trans_lt ht.1), ht.2⟩
    have hψ := run_solvesStagePost_aux_holdLaw Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun hB hΓ
        hwfc hms sv σv hX hS
      (hclamp sv σv hX hS (hmono.trans (ht.1.le.trans ht.2.le))) t ht
    exact run_solvesStagePre_aux_ode Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₁ Γ hrun hB hΓ _ t ht' hψ
  · exact run_solvesStagePost_aux_crossLaw Kop hK χ₀ hχ ηc Cg T T' b hηb k pn c t₁ Γ hrun hB hΓ hwfc
        hms sv σv hX hS
      (hclamp sv σv hX hS hlt.le) hlt

/-- Runs that agree up to `τ` have the same history on `[0, τ]`. -/
theorem historyOf_congr_of_agree {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T₁ T₂ : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (horizon τ : ℝ)
    (h : RunsAgreeUpTo T₁ T₂ k τ) (hbase : T₁.pl.base = T₂.pl.base)
    (htin : ∀ m, 1 ≤ m → m ≤ k + 1 → T₁.pl.tIn m = T.pl.tIn m ∧ T.pl.tIn m ≤ τ) :
    ∀ s ∈ Icc 0 τ, historyOf T T₁ b k pn horizon s = historyOf T T₂ b k pn horizon s := by
  intro s hs
  obtain ⟨hpl, -, hnd⟩ := h
  obtain ⟨hψ, -, hkin, -⟩ := hpl
  have hOm : T₁.pl.Om0 s = T₂.pl.Om0 s := by
    unfold Tower.TowerData.Om0
    rw [hbase]
    congr 1
    refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
    rw [uIcc_of_le hs.1] at hτ'
    show Real.sin (T₁.pl.ψ τ') = Real.sin (T₂.pl.ψ τ')
    rw [hψ τ' (hτ'.2.trans hs.2)]
  have hxc : T₁.xc s = T₂.xc s := (hnd s hs.2).1
  have hc0 : T₁.basePhaseOff s = T₂.basePhaseOff s := by
    unfold Tower.TowerData.basePhaseOff
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s' : ℝ, s' ≠ τ := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
    filter_upwards [hne] with s' hs'ne hs'
    rw [uIoc_of_le hs.1] at hs'
    have hlt : s' < τ := lt_of_le_of_ne (hs'.2.trans hs.2) hs'ne
    have h1 : T₁.pl.xiN 0 s' = T₂.pl.xiN 0 s' := by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hψ s' hlt.le]
    have h2 : T₁.xcDot s' = T₂.xcDot s' := by
      unfold Tower.TowerData.xcDot nodeVel
      refine Filter.EventuallyEq.derivWithin_eq ?_ ((hnd s' hlt.le).1)
      exact Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
        fun y hy ↦ (hnd y (le_of_lt hy)).1
    rw [h1, h2]
  have ht10 : T.pl.tIn 0 = T.pl.tIn 1 := rfl
  have hnode : (fun j : Fin (k + 2) ↦ T₁.node j.val (max s (T.pl.tIn j.val))) =
      fun j : Fin (k + 2) ↦ T₂.node j.val (max s (T.pl.tIn j.val)) := by
    funext j
    have hj : j.val < k + 2 := j.isLt
    have hle : max s (T.pl.tIn j.val) ≤ τ := by grind
    have htj : T₁.pl.tIn j.val ≤ max s (T.pl.tIn j.val) := by
      refine le_max_of_le_right (le_of_eq ?_)
      rcases Nat.eq_zero_or_pos j.val with h0 | hpos
      · have h01 : T₁.pl.tIn 0 = T₁.pl.tIn 1 := rfl
        rw [h0, h01, ht10]; exact (htin 1 le_rfl (by omega)).1
      · exact (htin j.val hpos (by omega)).1
    exact (hnd _ hle).2.2.2 j.val (by omega) htj
  unfold historyOf
  refine Prod.ext (hψ s hs.2) (Prod.ext hOm (Prod.ext hc0 (Prod.ext hxc (Prod.ext hnode ?_))))
  funext i
  have hi : i.val < k + 1 := i.isLt
  have hi1 : 1 ≤ i.val + 1 := by omega
  have hi2 : i.val + 1 ≤ k + 1 := by omega
  obtain ⟨ht₁, hτ⟩ := htin (i.val + 1) hi1 hi2
  have hmem : max s (T.pl.tIn (i.val + 1)) ∈ Icc (T₁.pl.tIn (i.val + 1)) τ :=
    ⟨ht₁ ▸ le_max_right _ _, max_le hs.2 hτ⟩
  have hmem0 : T.pl.tIn (i.val + 1) ∈ Icc (T₁.pl.tIn (i.val + 1)) τ := ⟨ht₁ ▸ le_rfl, hτ⟩
  obtain ⟨hX, hPR⟩ := hkin (i.val + 1) hi1 hi2 _ hmem
  obtain ⟨hPhi, hRhat⟩ := hPR _ hmem0
  have hXf : T₁.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1))) =
      T₂.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1))) :=
    funext hX
  dsimp only
  rw [hXf, hPhi, hRhat]

/-- Evaluating jets of equal degrees gives the same value. -/
theorem members_agree_aux_evalJet {M M' : ℕ} (h : M = M') (f : R2 → ℝ) (x : R2) :
    Analysis.Poly.eval (Analysis.jet M f) x = Analysis.Poly.eval (Analysis.jet M' f) x := by
      subst h; rfl

/-- Two partial runs of stage `k` agree up to the stage time `t_k`. -/
theorem members_agree_aux_prefixAgree {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T₁ T₂ : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ)
    {Λ₁ : ℝ} (h₁ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k
      c₁ pn.β Λ₁ pn.aPrev t₁)
    {Λ₂ : ℝ} (h₂ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k
      c₂ pn.β Λ₂ pn.aPrev t₂)
    (hP₁ : (T₁.pl.P (k + 1)).M = pn.M) (hP₂ : (T₂.pl.P (k + 1)).M = pn.M) :
    RunsAgreeUpTo T₁ T₂ k (T.pl.t k) := by
  obtain ⟨hA₁, -, -, htk₁, htm₁, -, -, -, -, -, -, -, -, -, -, -, -, hreal₁, -, -⟩ := h₁
  obtain ⟨hA₂, -, -, htk₂, htm₂, -, -, -, -, -, -, -, -, -, -, -, -, hreal₂, -, -⟩ := h₂
  have hp₁ := hA₁.pl
  have hp₂ := hA₂.pl
  have htI₁ : ∀ m, m ≤ k + 1 → T₁.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T₁.pl.t (m - 1) = T.pl.t (m - 1); exact (hp₁.times (m - 1) (by omega)).1
  have htI₂ : ∀ m, m ≤ k + 1 → T₂.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T₂.pl.t (m - 1) = T.pl.t (m - 1); exact (hp₂.times (m - 1) (by omega)).1
  have hTk : T.pl.tIn (k + 1) = T.pl.t k := by
    change T.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]
  have htIn₁ : T₁.pl.tIn (k + 1) = T.pl.t k := (htI₁ (k + 1) le_rfl).trans hTk
  have htIn₂ : T₂.pl.tIn (k + 1) = T.pl.t k := (htI₂ (k + 1) le_rfl).trans hTk
  have hψ : ∀ s ≤ T.pl.t k, T₁.pl.ψ s = T₂.pl.ψ s := fun s hs ↦ by
    rw [hp₁.control s hs, hp₂.control s hs]
  have hfr : T₁.pl.frameAt (k + 1) = T₂.pl.frameAt (k + 1) := by
    unfold Tower.TowerData.frameAt
    by_cases hk1 : k + 1 ≤ 1
    · rw [ite_eq_left hk1, ite_eq_left hk1, sub_self, sub_self]
    · rw [ite_eq_right hk1, ite_eq_right hk1, Nat.add_sub_cancel, htIn₁, htIn₂,
          (hp₁.fields k le_rfl _ le_rfl).2.2.2, (hp₂.fields k le_rfl _ le_rfl).2.2.2]
  have hseed : (T₁.nbg (k + 1) t₁).toBackground.seedDir =
      (T₂.nbg (k + 1) t₂).toBackground.seedDir := by
    change frameE1 (T₁.pl.frameAt (k + 1)) - Tower.TowerData.entryXOf (k + 1) •
        frameE2 (T₁.pl.frameAt (k + 1)) =
      frameE1 (T₂.pl.frameAt (k + 1)) - Tower.TowerData.entryXOf (k + 1) •
        frameE2 (T₂.pl.frameAt (k + 1))
    rw [hfr]
  obtain ⟨R₁, hK₁, -⟩ := hreal₁ (k + 1) (by omega) le_rfl
  obtain ⟨R₂, hK₂, -⟩ := hreal₂ (k + 1) (by omega) le_rfl
  have hM : (T₁.pl.P (k + 1)).M = (T₂.pl.P (k + 1)).M := by rw [hP₁, hP₂]
  have hera₁ : T.pl.t k ∈ Icc (T₁.pl.tIn (k + 1)) t₁ := ⟨htIn₁.le, htk₁⟩
  have hera₂ : T.pl.t k ∈ Icc (T₂.pl.tIn (k + 1)) t₂ := ⟨htIn₂.le, htk₂⟩
  have hX : ∀ x, T₁.pl.X (k + 1) (T.pl.t k) x = T₂.pl.X (k + 1) (T.pl.t k) x := by
    intro x
    rw [← hK₁.X_eq _ hera₁ x, ← hK₂.X_eq _ hera₂ x]
    change Analysis.Poly.eval (R₁.Xt (T.pl.t k)) x = Analysis.Poly.eval (R₂.Xt (T.pl.t k)) x
    have e1 : R₁.Xt (T.pl.t k) =
        Layer.phaseDatum (T₁.nbg (k + 1) t₁).toBackground (T₁.pl.P (k + 1)).M := by
      rw [← htIn₁]; exact R₁.phase.datum
    have e2 : R₂.Xt (T.pl.t k) =
        Layer.phaseDatum (T₂.nbg (k + 1) t₂).toBackground (T₂.pl.P (k + 1)).M := by
      rw [← htIn₂]; exact R₂.phase.datum
    rw [e1, e2]
    unfold Layer.phaseDatum
    rw [hseed, members_agree_aux_evalJet hM]
  have hPhi₁ : T₁.pl.Phi (k + 1) (T.pl.t k) (T.pl.t k) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hK₁.Phi_eq _ hera₁ _ hera₁]
    exact R₁.flow.init _ (show T.pl.t k ∈
        Icc (T₁.nbg (k + 1) t₁).tIn (T₁.nbg (k + 1) t₁).τ from ⟨htIn₁.le, htk₁⟩)
  have hPhi₂ : T₂.pl.Phi (k + 1) (T.pl.t k) (T.pl.t k) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hK₂.Phi_eq _ hera₂ _ hera₂]
    exact R₂.flow.init _ (show T.pl.t k ∈
        Icc (T₂.nbg (k + 1) t₂).tIn (T₂.nbg (k + 1) t₂).τ from ⟨htIn₂.le, htk₂⟩)
  have hRh₁ : T₁.pl.Rhat (k + 1) (T.pl.t k) (T.pl.t k) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hK₁.Rtil_eq _ hera₁ _ hera₁]
    have h0 : R₁.Rhat (T₁.nbg (k + 1) t₁).tIn (T₁.nbg (k + 1) t₁).tIn =
        ContinuousLinearMap.id ℝ R2 :=
      R₁.prop.init _
        (by change T₁.pl.tIn (k + 1) ∈ Icc (T₁.pl.tIn (k + 1)) t₁; exact ⟨le_rfl, htIn₁ ▸ htk₁⟩)
    have := initial_partialRun_aux_Rtil R₁ h0
    rw [show (T₁.nbg (k + 1) t₁).tIn = T.pl.t k from htIn₁] at this
    exact this
  have hRh₂ : T₂.pl.Rhat (k + 1) (T.pl.t k) (T.pl.t k) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hK₂.Rtil_eq _ hera₂ _ hera₂]
    have h0 : R₂.Rhat (T₂.nbg (k + 1) t₂).tIn (T₂.nbg (k + 1) t₂).tIn =
        ContinuousLinearMap.id ℝ R2 :=
      R₂.prop.init _
        (by change T₂.pl.tIn (k + 1) ∈ Icc (T₂.pl.tIn (k + 1)) t₂; exact ⟨le_rfl, htIn₂ ▸ htk₂⟩)
    have := initial_partialRun_aux_Rtil R₂ h0
    rw [show (T₂.nbg (k + 1) t₂).tIn = T.pl.t k from htIn₂] at this
    exact this
  refine ⟨⟨hψ, fun m hm t' ht' x ↦ ?_, fun m hm1 hm t' ht' ↦ ?_, fun hor ↦ ?_⟩,
      hA₁.gamBar.trans hA₂.gamBar.symm, fun t ht ↦ ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := hp₁.fields m hm t' ht'.2
    obtain ⟨b1, b2, b3, -⟩ := hp₂.fields m hm t' ht'.2
    rw [a1, a2, a3, b1, b2, b3]; exact ⟨rfl, rfl, rfl⟩
  · by_cases hmk : m ≤ k
    · refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
      · rw [(hp₁.fields m hmk t' ht'.2).2.2.2, (hp₂.fields m hmk t' ht'.2).2.2.2]
      · obtain ⟨p1, r1⟩ := hp₁.kin m hmk s hs.2 t' ht'.2
        obtain ⟨p2, r2⟩ := hp₂.kin m hmk s hs.2 t' ht'.2
        rw [p1, p2, r1, r2]; exact ⟨rfl, rfl⟩
    · have hm' : m = k + 1 := by omega
      subst hm'
      rw [htIn₁] at ht'
      have ht'k : t' = T.pl.t k := le_antisymm ht'.2 ht'.1
      subst ht'k
      refine ⟨hX, fun s hs ↦ ?_⟩
      rw [htIn₁] at hs
      have hsk : s = T.pl.t k := le_antisymm hs.2 hs.1
      subst hsk
      rw [hPhi₁, hPhi₂, hRh₁, hRh₂]; exact ⟨rfl, rfl⟩
  · exfalso
    rcases hor with h | h
    · exact absurd h (not_le.2 htm₁)
    · exact absurd h (not_le.2 htm₂)
  · refine ⟨by rw [hA₁.site t ht, hA₂.site t ht], by rw [(hA₁.steer t ht).1, (hA₂.steer t ht).1],
      by rw [(hA₁.steer t ht).2, (hA₂.steer t ht).2], fun j hj hjt ↦ ?_⟩
    by_cases hjk : j ≤ k
    · rw [hA₁.nodes j hjk t ht, hA₂.nodes j hjk t ht]
    · have hj' : j = k + 1 := by omega
      subst hj'
      rw [htIn₁] at hjt
      have htt : t = T.pl.t k := le_antisymm ht hjt
      subst htt
      rw [hA₁.node_succ, hA₂.node_succ]

/-- Two partial runs have the same history up to `t_k`. -/
theorem members_agree_aux_prefix {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T₁ T₂ : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (Tera : ℝ) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ)
    {Λ₁ : ℝ} (h₁ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k
      c₁ pn.β Λ₁ pn.aPrev t₁)
    {Λ₂ : ℝ} (h₂ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k
      c₂ pn.β Λ₂ pn.aPrev t₂)
    (hP₁ : (T₁.pl.P (k + 1)).M = pn.M) (hP₂ : (T₂.pl.P (k + 1)).M = pn.M)
    (hmono : ∀ j, j ≤ k + 1 → T.pl.tIn j ≤ T.pl.t k) :
    ∀ s ∈ Icc 0 (T.pl.t k), historyOf T T₁ b k pn Tera s = historyOf T T₂ b k pn Tera s := by
  have hag := members_agree_aux_prefixAgree Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ h₁ h₂ hP₁ hP₂
  have hbase : T₁.pl.base = T₂.pl.base := h₁.1.pl.base.trans h₂.1.pl.base.symm
  have htin : ∀ m, 1 ≤ m → m ≤ k + 1 → T₁.pl.tIn m = T.pl.tIn m ∧
      T.pl.tIn m ≤ T.pl.t k := fun m hm1 hm ↦
    ⟨by change T₁.pl.t (m - 1) =
         T.pl.t (m - 1); exact (h₁.1.pl.times (m - 1) (by omega)).1, hmono m hm⟩
  exact historyOf_congr_of_agree T T₁ T₂ b k pn Tera (T.pl.t k) hag hbase htin

end Evolution
end Ring
end EulerBlowup
