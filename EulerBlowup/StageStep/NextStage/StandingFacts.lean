/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.NextStage.CentreRows
import EulerBlowup.StageStep.NextStage.ChainPde.RowsAndStretching
import EulerBlowup.StageStep.NextStage.NodeRows
import Mathlib.Analysis.Complex.ExponentialBounds

import EulerBlowup.StageStep.NextStage.StandingFacts.AngleBound
public import EulerBlowup.StageStep.NextStage.ChainClosed

/-!
# The standing facts of the chain step

`chainAt_binders_of_hyps` derives from the stage hypotheses the facts that every time of the chain
step uses: the stretching rates at the nodes, the length of the stage, the speed of the centre, the
base phase offset and the frequency thresholds of the layer velocity. The steering velocity is a
pure rotation at the origin (`chainAt_binders_of_hyps_aux_steerJet`), and `C²` bounds transfer to
the node segment, which bounds the Hessian of the new layer
(`chainAt_binders_of_hyps_aux_hessian`). The steering angle floor `psi0_ge_rpow_of_state` and the
node transport are in `EulerBlowup.StageStep.NextStage.StandingFacts.AngleBound`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Along a regular partial run the steering velocity `vStS u` has derivative `ψ'(u) J` at the
origin, a pure rotation at the steering rate. -/
private theorem chainAt_binders_of_hyps_aux_steerJet {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext w : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w)
    (hreg : T'.RunRegular k w) :
    ∀ u ∈ Icc (T.pl.t k) w, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0 := by
  intro u hu
  obtain ⟨hA, -, -, _, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, -, -⟩ := hrun
  have h0k : 0 ≤ T.pl.t k := by
    have h := hreg.tIn_nonneg (k + 1) le_rfl
    have : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, (hA.pl.times k le_rfl).1]
    rwa [this] at h
  have hu0 : u ∈ Icc 0 w := ⟨h0k.trans hu.1, hu.2⟩
  obtain ⟨hηc, hst⟩ := hsteer
  have hvSt : T'.vSt u = ReducedSystem.vSt g η T'.xc T'.pl.ψ u := (hst u hu0).1
  have hxc : ‖T'.xc u‖ ≤ g.r₀ / 2 := by
    have := hreg.siteOK u hu0; linarith [g.R₀_le, g.r₀_pos]
  have h26 := (ReducedSystem.vSt_eq_rotation_near_node g η hηc T'.xc T'.pl.ψ u hxc).2.2.1
  rw [pdeR_row13_growing_s_unq_3_aux_Jclm_eq, ← hvSt] at h26
  have htr : HasFDerivAt (fun x : R2 ↦ T'.xc u + x) (ContinuousLinearMap.id ℝ R2) 0 :=
    (hasFDerivAt_id (0 : R2)).const_add _
  have hcomp :=
    (show HasFDerivAt (T'.vSt u) ((deriv T'.pl.ψ u) • Tower.Jop)
        (T'.xc u + 0) by rw [add_zero]; exact h26).comp (0 : R2) htr
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

/-- Transfers `C²` bounds on the ball of radius `2 N m ^ (-2 + 9β/4)` to the segment from `0` to the
node offset: when the node stays in that ball, `Vlt m u` and its derivative are differentiable along
the segment and the Hessian is at most `8 gaugeL Cr m ³`. -/
theorem chainAt_binders_of_hyps_aux_segmentC2 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cr : ℝ → ℝ)
    (T' : TowerData g κc Pr) (m : ℕ) (a w : ℝ)
    (hC2 : ∀ u ∈ Icc a w, ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^
      (-2 + 9 / 4 * (T'.pl.P m).β)),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
        8 * T'.gaugeL Cr m ^ 3)
    (hdist : ∀ u ∈ Icc a w, ‖T'.nodeRel m u‖ ≤ 2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)) :
    ∀ u ∈ Icc a w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ 8 * T'.gaugeL Cr m ^ 3 := by
  intro u hu x hx
  have hseg : segment ℝ (0 : R2) (T'.nodeRel m u) ⊆ Metric.closedBall (0 : R2) ‖T'.nodeRel m u‖ :=
    (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_zero_right])
  have hxball : x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ ‖T'.nodeRel m u‖ := by
      have := hseg hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
    exact h1.trans (hdist u hu)
  obtain ⟨hd1, hd2, -, hH⟩ := hC2 u hu x hxball
  exact ⟨hd1, hd2, hH⟩

/-- Hessian bound for the new layer along the node segment: with `Cn β ≥ 3 Cr β + 4` and
`log N (k + 1) ≥ 2`, the second derivative of `Vlt (k + 1) u` on the segment from `0` to
`nodeRel (k + 1) u` is at most `gaugeL Cn (k + 1)`. -/
theorem chainAt_binders_of_hyps_aux_hessian {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cr Cn : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ) (w : ℝ)
    (hC2 : ∀ u ∈ Icc (T.pl.t k) w,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)),
      DifferentiableAt ℝ (T'.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x ∧
      ‖fderiv ℝ (T'.Vlt (k + 1) u) x‖ ≤ 4 * T'.gaugeL Cr (k + 1) ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x‖ ≤ 8 * T'.gaugeL Cr (k + 1) ^ 3)
    (hdist : ∀ u ∈ Icc (T.pl.t k) w, ‖T'.nodeRel (k + 1) u‖ ≤
      2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β))
    (hCn3 : ∀ β : ℝ, 3 * Cr β + 4 ≤ Cn β) (hlogN : 2 ≤ Real.log (T'.pl.N (k + 1))) :
    ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
      DifferentiableAt ℝ (T'.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1) := by
  intro u hu x hx
  obtain ⟨hd1, hd2, hH⟩ := chainAt_binders_of_hyps_aux_segmentC2 Cr T' (k + 1) (T.pl.t k) w hC2
      hdist u hu x hx
  refine ⟨hd1, hd2, hH.trans ?_⟩
  have hk0 : k + 1 ≠ 0 := by omega
  have hNm : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by rfl
  have hG : ∀ C : ℝ → ℝ, T'.gaugeL C (k + 1) = Real.log (T'.pl.N (k + 1)) ^ C (T'.pl.P (k + 1)).β :=
    fun C ↦ by
    rfl
  set L := Real.log (T'.pl.N (k + 1))
  have hL1 : 1 ≤ L := by linarith
  rw [hG, hG, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have h8 : (8 : ℝ) ≤ L ^ (4 : ℝ) := by
    have : (2 : ℝ) ^ (4 : ℝ) ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogN (by norm_num)
    linarith
  calc 8 * L ^ (Cr (T'.pl.P (k + 1)).β * (3 : ℕ)) ≤
        L ^ (4 : ℝ) * L ^ (Cr (T'.pl.P (k + 1)).β * (3 : ℕ)) :=
        mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (by linarith) _)
    _ = L ^ (4 + Cr (T'.pl.P (k + 1)).β * 3) := by rw [← Real.rpow_add (by linarith)]; norm_num
    _ ≤ L ^ Cn (T'.pl.P (k + 1)).β :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hCn3 (T'.pl.P (k + 1)).β])

/-- Splits the Jacobian that transports the wave vector of layer `k`. On every subwindow there are
fields `Dk`, `Ek` and a trace `trk` with `xi k' = -(Dk)^T xi k`, `Dk` equal to the steering rotation
plus the trace part plus the shear terms of the older layers plus `Ek`, with
`‖Ek‖ (ts' - t k) ≤ 1/2`, the remainder of the new Jacobian bounded by
`epsJRing Cε k · sigmaFlat k + Sd ‖nodeRel k u‖`, and `trk = 0`. -/
theorem chainAt_binders_of_hyps_aux_T12 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (w : ℝ) (htIn : T'.pl.tIn k < T.pl.t k)
    (Rk : Layer.NodeRecipeKin κc (T'.pl.P k).M (T'.nbg k w)) (hKk : T'.IsKinOnRing k w Rk)
    (hwf : (T'.nbg k w).WellFormed)
    (hjets : ∀ u ∈ Icc (T.pl.t k) w, ∀ j, j ≤ k → SiteJetBoundsRing T' (T'.epsJRing Cε) j u)
    (hsteer : ∀ u ∈ Icc (T.pl.t k) w, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0)
    (hnr : ∀ u ∈ Icc (T.pl.t k) w, ∀ v : R2,
      |inner ℝ (Tower.unitVec (T'.pl.xi k u))
        ((fderiv ℝ (T'.pl.uL k u) 0 -
          (T'.conjFactor k u * T'.pl.Omega k u) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
              (perp (Tower.unitVec (T'.pl.xi k u)))) v)| ≤
      2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k * ‖v‖)
    (Sd : ℝ) (hC2 : ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel k u),
      DifferentiableAt ℝ (T'.Vlt k u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt k u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.Vlt k u)) x‖ ≤ Sd)
    (hsched : (∑ j ∈ Finset.range k, T'.epsJRing Cε j * T'.pl.sigmaFlat j) * (w - T.pl.t k) ≤ 1 / 4)
    (hoff : ∀ u ∈ Icc (T.pl.t k) w, Sd * ‖T'.nodeRel k u‖ * (w - T.pl.t k) ≤ 1 / 4) :
    ∀ ts' ∈ Icc (T.pl.t k) w, ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) ts',
          HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
          (Icc (T.pl.t k) ts') u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
          (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
            (perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', ‖Ek u‖ * (ts' - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
          (T'.conjFactor k u * T'.pl.Omega k u) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
              (perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤
        T'.epsJRing Cε k * T'.pl.sigmaFlat k + Sd * ‖T'.nodeRel k u‖) ∧
      (∀ u ∈ Icc (T.pl.t k) ts',
          |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
          (T'.conjFactor k u * T'.pl.Omega k u) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
              (perp (Tower.unitVec (T'.pl.xi k u))))
          (perp (Tower.unitVec (T'.pl.xi k u))))| ≤
        2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
          Sd * ‖T'.nodeRel k u‖) ∧
      (∀ u ∈ Icc (T.pl.t k) ts', trk u = 0) := by
  -- `hk` is not needed: the frequencies `N k` are positive for every `k`
  have _ := hk
  intro ts' hts'
  set Sh : ℕ → ℝ → (R2 →L[ℝ] R2) := fun j u ↦ (T'.conjFactor j u * T'.pl.Omega j u) •
    ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
      (perp (Tower.unitVec (T'.pl.xi j u))) with hSh
  set Dk : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T'.nbg k u).D u with hDk
  set Ek : ℝ → (R2 →L[ℝ] R2) :=
    fun u ↦ Dk u - ((deriv T'.pl.ψ u) • Tower.Jop + ∑ j ∈ Finset.range k, Sh j u) with hEk
  have hunit : ∀ j u, Tower.unitVec (T'.pl.xi j u) = ‖T'.pl.xi j u‖⁻¹ • T'.pl.xi j u := fun j u ↦ by
    unfold Tower.unitVec; rw [one_div]
  have hK1 := (K1_xiN_transport_ring T' k w Rk hKk hwf).2.1
  have hstruct : ∀ u ∈ Icc (T.pl.t k) w,
      ‖(∑ j ∈ Finset.range k, fderiv ℝ (T'.pl.uL j u) 0) - ∑ j ∈ Finset.range k, Sh j u‖ ≤
        ∑ j ∈ Finset.range k, T'.epsJRing Cε j * T'.pl.sigmaFlat j := by
    intro u hu
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have h := (hjets u hu j (Finset.mem_range.mp hj).le).vel
    simp only [hSh, hunit]; exact h
  have hsplit : ∀ u ∈ Icc (T.pl.t k) w, ∃ E : R2 →L[ℝ] R2,
      Dk u = (deriv T'.pl.ψ u) • Tower.Jop + ∑ j ∈ Finset.range k, fderiv ℝ (T'.pl.uL j u) 0 + E ∧
      ‖E‖ ≤ Sd * ‖T'.nodeRel k u‖ := by
    intro u hu
    have huI : T'.pl.tIn k ≤ u := htIn.le.trans hu.1
    obtain ⟨E, hE, hEb⟩ := K0f_nbg_D_split T' k u u huI le_rfl (hsteer u hu).differentiableAt
      (fun i hi ↦ (hjets u hu i hi.le).diffu) Sd (hC2 u hu)
    refine ⟨E, ?_, hEb⟩
    simp only [hDk]; rw [hE, (hsteer u hu).fderiv]
  have hEk_bd : ∀ u ∈ Icc (T.pl.t k) w, ‖Ek u‖ ≤
      (∑ j ∈ Finset.range k, T'.epsJRing Cε j * T'.pl.sigmaFlat j) + Sd * ‖T'.nodeRel k u‖ := by
    intro u hu
    obtain ⟨E, hE, hEb⟩ := hsplit u hu
    have : Ek u = ((∑ j ∈ Finset.range k, fderiv ℝ (T'.pl.uL j u) 0) -
        ∑ j ∈ Finset.range k, Sh j u) + E := by
      simp only [hEk]; rw [hE]; abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (hstruct u hu) hEb)
  have hR : ∀ u ∈ Icc (T.pl.t k) w, ∃ E : R2 →L[ℝ] R2, ‖E‖ ≤ Sd * ‖T'.nodeRel k u‖ ∧
      fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u - Sh k u = (fderiv ℝ (T'.pl.uL k u) 0 - Sh k u) - E := by
    intro u huw
    obtain ⟨E, hE, hEb⟩ := hsplit u huw
    have hdS : DifferentiableAt ℝ (T'.vStS u) 0 := (hsteer u huw).differentiableAt
    have hdu : ∀ j ∈ Finset.range (k + 1), DifferentiableAt ℝ (T'.pl.uL j u) 0 := fun j hj ↦
      (hjets u huw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).diffu
    have hV : T'.Vlt (k + 1) u = fun x ↦ T'.vStS u x + ∑ j ∈ Finset.range (k + 1),
        T'.pl.uL j u x := by funext x; rfl
    have hsum : DifferentiableAt ℝ (fun x ↦ ∑ j ∈ Finset.range (k + 1), T'.pl.uL j u x) 0 := by
      fun_prop
    have hfd : fderiv ℝ (T'.Vlt (k + 1) u) 0 = (deriv T'.pl.ψ u) • Tower.Jop +
        ∑ j ∈ Finset.range (k + 1), fderiv ℝ (T'.pl.uL j u) 0 := by
      rw [hV, fderiv_fun_add hdS hsum, (hsteer u huw).fderiv]
      congr 1
      rw [fderiv_fun_sum (fun j hj ↦ hdu j hj)]
    refine ⟨E, hEb, ?_⟩
    rw [hfd, hE, Finset.sum_range_succ]; abel
  refine ⟨Dk, Ek, fun _ ↦ 0, fun u hu ↦ ?_, fun u _ ↦ ?_, fun u hu ↦ ?_, fun u hu ↦
      ?_, fun u hu ↦ ?_, fun u _ ↦ rfl⟩
  · have huI : u ∈ Icc (T'.pl.tIn k) w := ⟨htIn.le.trans hu.1, hu.2.trans hts'.2⟩
    exact (hK1 u huI).mono (Icc_subset_Icc htIn.le hts'.2)
  · change Dk u = deriv T'.pl.ψ u • Tower.Jop + (0 : ℝ) • ContinuousLinearMap.id ℝ R2 +
        ∑ j ∈ Finset.range k, Sh j u + Ek u
    rw [zero_smul ℝ (ContinuousLinearMap.id ℝ R2), add_zero]; simp only [hEk]; abel
  · have huw : u ∈ Icc (T.pl.t k) w := ⟨hu.1, hu.2.trans hts'.2⟩
    have := mul_le_mul (hEk_bd u huw) (show ts' - T.pl.t k ≤ w - T.pl.t k by linarith [hts'.2])
      (by linarith [hts'.1]) ((norm_nonneg _).trans (hEk_bd u huw))
    linarith [hsched, hoff u huw]
  · have huw : u ∈ Icc (T.pl.t k) w := ⟨hu.1, hu.2.trans hts'.2⟩
    obtain ⟨E, hEb, hexpr⟩ := hR u huw
    have h1 : ‖fderiv ℝ (T'.pl.uL k u) 0 - Sh k u‖ ≤ T'.epsJRing Cε k * T'.pl.sigmaFlat k := by
      simp only [hSh, hunit]; exact (hjets u huw k le_rfl).vel
    change ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u - Sh k u‖ ≤ _
    rw [hexpr]
    exact (norm_sub_le _ _).trans (add_le_add h1 hEb)
  · have huw : u ∈ Icc (T.pl.t k) w := ⟨hu.1, hu.2.trans hts'.2⟩
    obtain ⟨E, hEb, hexpr⟩ := hR u huw
    have hû : ‖Tower.unitVec (T'.pl.xi k u)‖ ≤ 1 := by
      unfold Tower.unitVec
      rw [norm_smul, one_div, norm_inv, norm_norm]
      rcases eq_or_ne ‖T'.pl.xi k u‖ 0 with h0 | h0
      · rw [h0]; simp
      · rw [inv_mul_cancel₀ h0]
    have hv : ‖perp (Tower.unitVec (T'.pl.xi k u))‖ ≤ 1 := by
      rw [Tower.frame2D_facts_aux_norm_perp]; exact hû
    have hN0 : 0 ≤ 2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
        T'.pl.sigmaFlat k :=
      mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k).le _))
        (Real.sqrt_nonneg _)
    change |inner ℝ (Tower.unitVec (T'.pl.xi k u))
        ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u - Sh k u) (perp (Tower.unitVec (T'.pl.xi k u))))| ≤ _
    rw [hexpr, sub_apply, inner_sub_right]
    have hA : |inner ℝ (Tower.unitVec (T'.pl.xi k u))
        ((fderiv ℝ (T'.pl.uL k u) 0 - Sh k u) (perp (Tower.unitVec (T'.pl.xi k u))))| ≤
        2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k :=
      (hnr u huw (perp (Tower.unitVec (T'.pl.xi k u)))).trans (mul_le_of_le_one_right hN0 hv)
    have hB : |inner ℝ (Tower.unitVec (T'.pl.xi k u)) (E (perp (Tower.unitVec (T'.pl.xi k u))))| ≤
        Sd * ‖T'.nodeRel k u‖ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hû).trans
        ((E.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hEb)))
    exact (abs_sub _ _).trans (add_le_add hA hB)

/-- Near the node, for `|x| ≤ R₀ / 2` and `|ψ'| ≤ 1`, the steering velocity at `xc t + x` has size
at most `2 |x|`. -/
private theorem norm_vSt_node_add_le (g : RingGeom) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ) (hxc : ‖xc t‖ ≤ g.R₀ / 2) (hψ : |deriv ψ t| ≤ 1) (x : R2)
    (hx : ‖x‖ ≤ g.R₀ / 2) :
    ‖ReducedSystem.vSt g η xc ψ t (xc t + x)‖ ≤ 2 * ‖x‖ := by
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have hc1 : |xc t 1| ≤ g.r₀ / 8 := by
    have := PiLp.norm_apply_le (xc t) 1; rw [Real.norm_eq_abs] at this; linarith
  have hx1 : |x 1| ≤ g.r₀ / 8 := by
    have := PiLp.norm_apply_le x 1; rw [Real.norm_eq_abs] at this; linarith
  have hca := abs_le.1 hc1
  have hxa := abs_le.1 hx1
  have hrc : g.rc xc t = g.r₀ + xc t 1 := rfl
  have hden : 0 < g.rc xc t + x 1 := by rw [hrc]; linarith
  have hrat : |g.rc xc t / (g.rc xc t + x 1)| ≤ 2 := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, hrc, abs_of_pos (by linarith)]; linarith
  rw [(ReducedSystem.vSt_eq_rotation_near_node g η hη xc ψ t (by linarith)).1 x hx, norm_smul,
    ReducedSystem.norm_rotJ, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul hψ hrat (abs_nonneg _) zero_le_one).trans_eq
    (one_mul 2)) (norm_nonneg x)

/-- Arithmetic step of `chainAt_binders_of_hyps`: `x ≤ e1 S1`, `S1 ≤ 4.65·10⁻⁴ S0`, `e2 S0 ≤ y` with
`e1 ≤ 3` and `e2 ≥ 0.958` give `x ≤ y`. -/
private theorem chainAt_binders_of_hyps_aux_psiMono (x S1 S0 y e1 e2 : ℝ) (h1 : x ≤ e1 * S1)
    (h2 : S1 ≤ 4.65e-4 * S0)
    (h3 : e2 * S0 ≤ y) (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (he1 : e1 ≤ 3) (he2 : 0.958 ≤ e2) : x ≤ y := by
  nlinarith

set_option maxHeartbeats 1000000 in
-- 384272 heartbeats: 83 `omega`, 49 `linarith`, 19 `norm_num`; 528-line proof, 90-line statement
/-- The standing facts of the chain step at stage `k`. From the stage hypotheses, the node-row bound
and the threshold conditions it produces a radius `ρ` where the profile is 1 and a bound `μB` such
that: `log N j ≥ 4`, the centre weights are 1, the step lasts at most `min 2 (varsigma k)`, the
centre speed and base phase offset are small, the new steering angle is at most the old one and
`10 / psi0 j ≤ gaugeL Cr j`, the steering velocity is a rotation at the origin, and the ring
stretching rates `mu` of the two node backgrounds are at most `μB` on every carried PDE window. -/
theorem chainAt_binders_of_hyps
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hB' : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k t₁)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlogN4T : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))))
    (hcoreL0R : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hL0coreR : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      3 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ 1 / 2 * b.ell0 ∧
        2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ g.R₀ / 2)
    (hL0roomR : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) → g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → 0 ≤ t₁ →
      t₁ ≤ 2 * Real.log (T'.pl.N 1) →
      16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ T'.gaugeL Cn 1)
    (hμthrR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          ((T'.gaugeL Cr j ^ 4 + 4 * T'.gaugeL Cr j ^ 2 + T'.gaugeL Cn j + 2) *
            (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-12 ∧
        Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
          (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-12)
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hstJR : ∀ (T' : TowerData g κc Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1) :
    ∃ (ρ : ℝ) (μB : ℝ),
      (0 < ρ) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) ∧
      (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) t₁, T'.cwt m u = 1) ∧
      (t₁ - T.pl.t k ≤ 2) ∧
      (t₁ - T.pl.t k ≤ T.pl.varsigma k) ∧
      (∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) ∧
      (3 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ ρ * b.ell0 ∧
        2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ g.R₀ / 2) ∧
      (16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ T'.gaugeL Cn 1) ∧
      (∀ u ∈ Icc 0 (T.pl.t k), ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
        T'.gaugeL (speedLetter En) 1 ^ 2) ∧
      (∀ u ∈ Icc 0 (T.pl.t k),
        |T'.basePhaseOff u| ≤ u *
            (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1)) ∧
      ((T'.pl.P (k + 1)).psi0 ≤ (T'.pl.P k).psi0) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁, ∀ j, 1 ≤ j → j ≤ k → w - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j)) ∧
      (∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
        NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j) ∧
      (∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
        NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
              T'.pl.N j ^ ((T'.pl.P j).β / 2)) ∧
      (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)) ∧
      (steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1) ∧
      (∀ u ∈ Icc (T.pl.t k) t₁, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0) ∧
      (ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) t₁)) ∧
      (ContinuousOn (fun u ↦ ‖T'.pl.xi (k + 1) u‖) (Icc (T.pl.t k) t₁)) ∧
      (1 ≤ k → T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
            T'.gaugeL Cn (k + 1)) + μB ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
        T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
        (∀ u ∈ Icc (T.pl.t k) w, ∀ j, 1 ≤ j → j ≤ k →
            (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j u) →
        (∀ u ∈ Icc (T.pl.t k) w, T'.Lnode0 Cn 0 u) →
        ∀ ts' ∈ Ioc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) ts', |(T'.nbg k ts').mu u| ≤ μB ∧
            |(T'.nbg (k + 1) ts').mu u| ≤ μB) := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  obtain ⟨hag, hβpin, hst, hkt₁, -, -, -, haP, -, -, -, -, hsmooth, -, hprop, -, hsteering, hreal,
      hnk, -⟩ := id hrun
  obtain ⟨hsc, hsc2, -, hbase', hψOm, hfld, -⟩ :=
    Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hk hSR.t_zero hSR.t_mono
  have htk' : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have hPj : ∀ j, j ≤ k → T'.pl.P j = T.pl.P j := fun j hj ↦ (hsc j hj).2.2.1
  have hNj : ∀ j, j ≤ k → T'.pl.N j = T.pl.N j := fun j hj ↦ (hsc j hj).2.2.2.1
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hlogNk : 4 ≤ Real.log (T.pl.N k) := hlogN4T k hk le_rfl
  have hleT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (by simp; omega) (by simpa using hj) hij
  have ht0 : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hleT 0 k (Nat.zero_le _) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k
    rw [(hsc (m - 1) (by omega)).1]
    exact hleT (m - 1) k (by omega) le_rfl
  obtain ⟨hcA, hGW⟩ := theoremHR_chain_at_aux_cont (Tr := T') (kk := k) ht0 htin hsmooth
    (fun m h1 hm ↦ ⟨(hprop m h1 hm).1, (hprop m h1 hm).2.1⟩)
    (fun m h1 hm ↦ (hreal m h1 hm).imp fun _ h ↦ h.1)
  have c12 := chainAt_binders_of_hyps_aux_steerJet K hK χ₀ hχ η b T T' k c βnext Λnext
      aPrevNext t₁ hrun hreg
  have c1 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) := by
    intro j hj hjk
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · rw [hNj j (by omega)]; exact hlogN4T j hj (by omega)
    · have : j = k + 1 := by omega
      subst this; rw [hNk1]; linarith [hlam.2.1]
  obtain ⟨hss1, hss2, hss3, -, -, -, -, -, -, -, hlast⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨hςk, h12k, -⟩ := hlast k hk le_rfl
  obtain ⟨-, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hAfk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAfk1 : 0 < T.pl.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (by omega)
  have hF : 0 < T.pl.frakA k := by unfold Tower.TowerData.frakA; exact mul_pos hκ hAfk
  have hσk1 : 316 ≤ T.pl.sigmaFlat (k - 1) :=
    hSR.sigmaFlat_ge_316 (k - 1) (by omega)
  have hrho0 : 0 < T.pl.rho k := by linarith [hSR.S7_rho k hk le_rfl]
  have hθpos : 0 < T.pl.steerSched (k + 1) := by
    by_cases hk2 : k + 1 ≤ 2
    · unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_left hk2]; positivity
    · unfold Tower.TowerData.steerSched Tower.Schedule.steerR;
          rw [ite_eq_right hk2, Nat.add_sub_cancel]
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hF _))
          (Real.rpow_pos_of_pos hrho0 _)
  have c4 : t₁ - T.pl.t k ≤ T.pl.varsigma k := by
    have hσinv : 1.09 / T.pl.sigmaFlat (k - 1) = 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
      unfold Tower.TowerData.sigmaFlat Tower.TowerData.frakA
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (mul_nonneg hκ.le hAfk1.le), div_eq_mul_inv]
    have hsix : 0.999 * T.pl.frakA k ^ (1 / 6 : ℝ) ≤ (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^
        (1 / 6 : ℝ) := by
      have e1 : κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k =
          Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k := by
        unfold Tower.TowerData.frakA; ring
      rw [e1, Real.mul_rpow (Real.exp_pos _).le hF.le, ← Real.exp_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hF.le _)
      have := Real.add_one_le_exp (-(1e-6 : ℝ) * (1 / 6)); norm_num at this ⊢; linarith
    have hden : 0 < T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ)) := by positivity
    have hden2 : 0 < T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) := by positivity
    have hterm2 :
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ≤
        3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) := by
      have h1 :
          3.75 / (T.pl.steerSched (k + 1) *
            (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)) ≤
          3.75 / (T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) hden (mul_le_mul_of_nonneg_left hsix hθpos.le)
      refine h1.trans ?_
      have e2 : 3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) =
          3.8 / (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) := by
        rw [Real.rpow_neg hF.le, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
      rw [e2, div_le_div_iff₀ hden hden2]
      have e3 : 3.8 * (T.pl.steerSched (k + 1) * (0.999 * T.pl.frakA k ^ (1 / 6 : ℝ))) =
          3.7962 * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) := by ring
      rw [e3]; nlinarith
    unfold Tower.TowerData.varsigma
    rw [hσinv] at hlenS
    linarith
  have c3 : t₁ - T.pl.t k ≤ 2 := by
    have h1 : T.pl.varsigma k * T.pl.sigmaFlat (k - 1) ≤ 1.2 := by
      linarith [h12k, mul_comm (T.pl.sigmaFlat (k - 1)) (T.pl.varsigma k)]
    have h2 : T.pl.varsigma k ≤ 2 := by nlinarith [hςk]
    linarith
  have hxd : ∀ s ∈ Icc 0 (T.pl.t k), T'.xcDot s = T.xcDot s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact hag.site_deriv
    · unfold TowerData.xcDot nodeVel
      refine Filter.EventuallyEq.derivWithin_eq ?_ (hag.site s hs.2)
      exact (Filter.eventually_of_mem (Iio_mem_nhds h) fun v hv ↦
          hag.site v (le_of_lt hv)).filter_mono nhdsWithin_le_nhds
  have hβ1 : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hPj 1 hk]
  have hgL : ∀ G, T'.gaugeL G 1 = T.gaugeL G 1 := fun G ↦ by unfold TowerData.gaugeL; rw [hPj 1 hk]
  have c10 : ∀ u ∈ Icc 0 (T.pl.t k), ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
      T'.gaugeL (speedLetter En) 1 ^ 2 := fun u hu ↦ by
    rw [hxd u hu, hNj 1 hk, hβ1, hgL]; exact hD.siteSpeed u hu
  have hNst1 : NStar (T'.pl.P 1).β ≤ T'.pl.N 1 := by
    rw [hPj 1 hk, hNj 1 hk]; exact hD.thr 1 le_rfl hk
  have hN0' : T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) := by rw [hbase', hNj 1 hk]; exact hD.basesmall.1
  have hr0' : g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) := by rw [hNj 1 hk]; exact hD.basesmall.2.2.2.2.1
  have hlogN1 : 4 ≤ Real.log (T.pl.N 1) := hlogN4T 1 le_rfl hk
  have htk : T.pl.t k ≤ Real.log (T.pl.N 1) + 2 :=
    chainAt_binders_of_hyps_aux_tk T (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn b k hD.state
      hD.base hκ hD.free
  have ht₁L : t₁ ≤ 2 * Real.log (T'.pl.N 1) := by rw [hNj 1 hk]; linarith only [htk, c3, hlogN1]
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j h1 hj
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [hPj j (by omega), hNj j (by omega)]; exact hD.thr j h1 (by omega)
    · have hjk : j = k + 1 := by omega
      subst hjk; rw [hβpin, hNk1]; exact hlam.1
  have hNPj : ∀ j, 1 ≤ j → T'.pl.N j = (T'.pl.P j).N := fun j hj ↦ by
    simp [Tower.TowerData.N, show j ≠ 0 by omega]
  have hNpos : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j hj ↦ by rw [hNPj j hj]; exact Real.exp_pos _
  have hSL : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
    intro j hj hjk
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn j (by omega)]
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · have hA := (hD.absRing j hj (by omega)).2.1
      rw [hNj j (by omega), hPj j (by omega)]
      exact pdeR_row4_interval_form_s_cyl_6_aux_SL (by rw [← hNj j (by omega)]; exact hNpos j hj) hA
    · have hjk' : j = k + 1 := by omega
      subst hjk'
      have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
      have hβn80 : βnext ≤ 1 / 80 := by
        rcases hD.beta with e | e <;> rw [e] <;> linarith [(T.pl.P k).β_pos, (T.pl.P k).β_le]
      have hCr0 : 0 < Cr βnext := by
        have h1 := hD.cg βnext hβn0 hβn80; have : 0 < 8 / βnext := by positivity
        linarith
      have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (hD.cn βnext)
      have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
        ((hD.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact hlam.1)
      obtain ⟨-, hAbs⟩ := nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS
      rw [hβpin]
      exact pdeR_row4_interval_form_s_cyl_6_aux_SL (hNpos (k + 1) (by omega)) hAbs
  have hGpos : ∀ (G : ℝ → ℝ) j, 1 ≤ j → j ≤ k + 1 → 0 ≤ T'.gaugeL G j := by
    intro G j hj hjk
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' G j (by omega)]
    exact Real.rpow_nonneg (by linarith [c1 j hj hjk]) _
  have hball1 : ∀ m, 1 ≤ m → m ≤ k + 1 →
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤
        T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    intro m hm hmk
    have hβe : T'.betaL m = (T'.pl.P m).β := rfl
    have hN := hNpos m hm
    have h1 := mul_le_mul_of_nonneg_left (hSL m hm hmk)
        (Real.rpow_nonneg hN.le (-2 + 2 * (T'.pl.P m).β))
    rw [← Real.rpow_add hN] at h1
    rw [hβe]
    have e : -2 + 2 * (T'.pl.P m).β + (T'.pl.P m).β / 4 = -2 + 9 / 4 * (T'.pl.P m).β := by ring
    rw [e] at h1; exact h1
  have hball : ∀ m, 1 ≤ m → m ≤ k + 1 →
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤
        2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := fun m hm hmk ↦ by
    linarith [hball1 m hm hmk, Real.rpow_nonneg (hNpos m hm).le (-2 + 9 / 4 * (T'.pl.P m).β)]
  have hX0 : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 ≤ T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j :=
    fun j hj hjk ↦ mul_nonneg (Real.rpow_nonneg (hNpos j hj).le _) (hGpos Cn j hj hjk)
  have hY0 : 0 ≤ T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3 :=
    mul_nonneg (Real.rpow_nonneg (hNpos 1 le_rfl).le _)
      (pow_nonneg (hGpos Cn 1 le_rfl (by omega)) 3)
  have hr2 : 0 < g.r₀ / 2 := by linarith [g.r₀_pos]
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).psi0 = _
    unfold LayerParams.psi0
    rw [hst, haP]
  set VS : ℕ → ℝ := fun j ↦ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
      Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
      T'.pl.sigmaFlat j * (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β) with hVS
  set VB : ℝ := 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
      (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
      (4 * T'.gaugeL Cr 1 ^ 2 + 2) *
        (2 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) with hVB
  set μB : ℝ := (VB + ∑ i ∈ Finset.Ico 1 (k + 1), VS i +
      4 * T'.gaugeL Cr k ^ 2 * (T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k) +
      4 * T'.gaugeL Cr (k + 1) ^ 2 *
        (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1))) /
        (g.r₀ / 2) with hμB
  refine ⟨1 / 2, μB,
    by norm_num, c1, ?_, c3, c4, fun y hy ↦ Pr.hf.eq_one y hy, hL0coreR T' hNst1,
    hL0roomR T' t₁ hNst1 hN0' hr0' (ht0.trans hkt₁) ht₁L, c10, ?_, ?_, ?_, ?_, hthrvlR, hvlCR,
      hcoreL0R T' hNst1, hstJR T' hNst1, c12, hGW (k + 1) (by omega) le_rfl,
      (hcA (k + 1) le_rfl).2, ?_, ?_⟩
  · intro m hm hmk u hu
    have hψm : 0 < T.pl.psi0 m := (hss1 m hm hmk).1
    have hms : T'.pl.manStart m = T.pl.manStart m := (hsc m hmk).2.1
    have hψ' : T'.pl.psi0 m = T.pl.psi0 m := (hsc m hmk).2.2.2.2.2.2.2.2.1
    have hmsle : T.pl.manStart m ≤ T.pl.t k :=
      (hSR.man_mem m hm hmk).2.le.trans (hleT m k hmk le_rfl)
    have hAg : T'.pl.Agrad (m - 1) (T.pl.manStart m) = T.pl.Agrad (m - 1) (T.pl.manStart m) :=
      (hfld (m - 1) (by omega) _ hmsle).2.2.2.1
    have hslowEq : ∀ t, T'.pl.slow (m - 1) t = T.pl.slow (m - 1) t := by
      intro t; unfold Tower.TowerData.slow; rw [show m - 1 + 1 = m by omega, hms, hψ', hAg]
    have hpark : (37 / 20 : ℝ) ≤ T.pl.slow (m - 1) (T.pl.t m) := hSR.S9_slowPark m hm hmk
    have hϖ : 0 ≤ T.pl.psi0 m * Real.sqrt (κc * T.pl.Agrad (m - 1) (T.pl.manStart m)) :=
      mul_nonneg hψm.le (Real.sqrt_nonneg _)
    have htm : T.pl.t m ≤ u := (hleT m k hmk le_rfl).trans hu.1
    have hslow : T.pl.slow (m - 1) (T.pl.t m) ≤ T.pl.slow (m - 1) u := by
      unfold Tower.TowerData.slow; rw [show m - 1 + 1 = m by omega]
      exact mul_le_mul_of_nonneg_left (by linarith) hϖ
    have hge : (37 / 20 : ℝ) ≤ T'.pl.slow (m - 1) u := by rw [hslowEq]; exact hpark.trans hslow
    have h : T'.chiK (m - 1) u = 1 := by
      unfold TowerData.chiK
      exact ReducedSystem.flatStep_of_one_le _
          (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4)]; linarith)
    unfold TowerData.cwt; rw [ite_eq_right (by omega)]; exact h
  · intro u hu
    have hxi : ∀ s ∈ Icc 0 (T.pl.t k), T'.pl.xiN 0 s = T.pl.xiN 0 s := fun s hs ↦ by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hag.pl.control s hs.2]
    have hcEq : T'.basePhaseOff u = T.basePhaseOff u := by
      unfold TowerData.basePhaseOff
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu.1] at hs
      change inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s) = inner ℝ (T.pl.xiN 0 s) (T.xcDot s)
      rw [hxi s ⟨hs.1, hs.2.trans hu.2⟩, hxd s ⟨hs.1, hs.2.trans hu.2⟩]
    rw [hcEq, hNj 1 hk, hβ1, hgL]
    exact hD.phase u hu
  · have hψk : T'.pl.psi0 k = T.pl.psi0 k := (hsc k le_rfl).2.2.2.2.2.2.2.2.1
    have ha0 : Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤ aPrevNext := by
      unfold Tower.TowerData.frakA; linarith [hpa.1]
    have hEF : 0 < Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k := by positivity
    have h13 : aPrevNext ^ (-(1 / 3 : ℝ)) ≤ (Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k) ^
        (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hEF ha0 (by norm_num)
    have hsplit : (Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) =
        Real.exp (1e-6 / 3) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hF.le, ← Real.exp_mul]; norm_num
    have hSched : T.pl.psi0Sched (k + 1) = T.pl.steerSched (k + 1) * T.pl.frakA k ^
        (-(1 / 3 : ℝ)) := by
      rfl
    have h1 : T'.pl.psi0 (k + 1) ≤ Real.exp (1e-6 / 3) * T.pl.psi0Sched (k + 1) := by
      rw [hψpin, hSched]
      calc T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ))
          ≤ T.pl.steerSched (k + 1) * (Real.exp (1e-6 / 3) * T.pl.frakA k ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsplit ▸ h13) hθpos.le
        _ = _ := by ring
    have h2 : T.pl.psi0Sched (k + 1) ≤ 4.65e-4 * T.pl.psi0Sched k := hss3 k hk le_rfl
    have h3 : Real.exp (-0.042) * T.pl.psi0Sched k ≤ T.pl.psi0 k := (hss1 k hk le_rfl).2.2.1
    have hS0 : 0 ≤ T.pl.psi0Sched k := (hss2 k hk (by omega)).1.le
    have hS1 : 0 ≤ T.pl.psi0Sched (k + 1) := (hss2 (k + 1) (by omega) le_rfl).1.le
    have he1 : Real.exp (1e-6 / 3 : ℝ) ≤ 3 :=
      (Real.exp_le_exp.2 (by norm_num)).trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
    have he2 : (0.958 : ℝ) ≤ Real.exp (-0.042 : ℝ) := by cega
    change T'.pl.psi0 (k + 1) ≤ T'.pl.psi0 k
    rw [hψk]
    exact chainAt_binders_of_hyps_aux_psiMono _ _ _ _ _ _ h1 h2 h3 hS0 hS1 he1 he2
  · intro j hj hjk
    rcases Nat.lt_or_ge j (k + 1) with hjlt | hjge
    · have hjk' : j ≤ k := by omega
      obtain ⟨-, -, hG⟩ := hD.psiGamma j hj hjk'
      have hβ := (T.pl.P j).β_pos
      have hβ' := (T.pl.P j).β_le
      have hl1 : 1 ≤ Real.log (T.pl.N j) := by linarith [hlogN4T j hj hjk']
      unfold Layer.LayerParams.gammaStar at hG
      change 10 / (T'.pl.P j).psi0 ≤ T'.gaugeL Cr j
      rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr j (by omega), hPj j hjk', hNj j hjk']
      exact hG.trans (Real.rpow_le_rpow_of_exponent_le hl1 (hD.cg _ hβ hβ'))
    · obtain rfl : j = k + 1 := by omega
      exact (psi0_next_facts (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa) (hCr := hD.cg)
        (hψpin := hψpin)).2.2
  · intro w hw j hj hjk
    have hlog1j : Real.log (T'.pl.N 1) ≤ Real.log (T'.pl.N j) := by
      rw [hNj 1 hk, hNj j hjk]
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        linarith [ih (by omega), (hSR.S7_gauge i hi (by omega)).2.2.2, hlogN4T i hi (by omega)]
    linarith [hw.2, ht₁L, hreg.tIn_nonneg j (by omega)]
  · intro _
    have hNγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) := fun j hj hjk ↦
      Real.one_le_rpow ((Real.log_nonneg_iff (hNpos j hj)).1 (by linarith [c1 j hj hjk]))
        (by linarith [(T'.pl.P j).β_pos])
    have hR : ∀ j, 1 ≤ j → j ≤ k + 1 →
        VS j * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) ≤ 1e-12 * T'.pl.sigmaFlat j ∧
        (T'.gaugeL Cr j ^ 4 + 4 * T'.gaugeL Cr j ^ 2 + T'.gaugeL Cn j + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j) ≤ 1e-12 ∧
        T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3 ≤ 1e-12 := by
      intro j hj hjk
      obtain ⟨ha, hb, hc⟩ := hμthrR T' j hj (hNst j hj hjk)
      have hL6 : 1 ≤ Real.log (T'.pl.N j) ^ 6 := one_le_pow₀ (by linarith [c1 j hj hjk])
      have hW := one_le_mul_of_one_le_of_one_le hL6 (hNγ j hj hjk)
      have hσ0 : 0 ≤ T'.pl.sigmaFlat j := Real.sqrt_nonneg _
      have hσ := mul_le_mul_of_nonneg_left ha hσ0
      refine ⟨le_of_mul_le_of_one_le ?_ (mul_nonneg (by norm_num) hσ0) hL6,
        le_of_mul_le_of_one_le (by linarith) (by norm_num) hW,
        le_of_mul_le_of_one_le (by linarith) (by norm_num) hW⟩
      simp only [hVS]; linarith
    have hσeq : ∀ j, j ≤ k → T'.pl.sigmaFlat j = T.pl.sigmaFlat j :=
      fun j hj ↦ (hsc j hj).2.2.2.2.2.2.2.1
    have hσpos : ∀ j, j ≤ k → 0 < T.pl.sigmaFlat j := fun j hj ↦ by
      unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos j hj))
    have hσstep : ∀ j, j + 1 ≤ k → T.pl.sigmaFlat j * 1e5 ≤ T.pl.sigmaFlat (j + 1) := by
      intro j hj
      have hρ : (1e10 : ℝ) ≤ T.pl.rho (j + 1) := hSR.S7_rho (j + 1) (by omega) hj
      have hAj : 0 < T.pl.Aflat j := hSR.Aflat_pos j (by omega)
      have hρdef : T.pl.rho (j + 1) = T.pl.Aflat (j + 1) / T.pl.Aflat j := by
        unfold Tower.TowerData.rho; rw [Nat.add_sub_cancel]
      rw [hρdef, le_div_iff₀ hAj] at hρ
      unfold Tower.TowerData.sigmaFlat
      rw [show (1e5 : ℝ) = Real.sqrt
          1e10 by rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (mul_pos hκ hAj).le]
      exact Real.sqrt_le_sqrt (by have h := mul_le_mul_of_nonneg_left hρ hκ.le; linarith)
    have hσsum : ∀ n, n ≤ k → ∑ j ∈ Finset.Ico 1 (n + 1), T.pl.sigmaFlat j ≤
        2 * T.pl.sigmaFlat n := by
      intro n hn
      induction n with
      | zero => simp only [zero_add, Finset.Ico_self, Finset.sum_empty]; linarith [hσpos 0 hn]
      | succ m ih =>
        rw [Finset.sum_Ico_succ_top (by omega)]
        linarith [ih (by omega), hσstep m hn, hσpos m (by omega)]
    have hNkpos : 0 < T.pl.N k := by rw [← hNj k le_rfl]; exact hNpos k hk
    have hσk : T.pl.sigmaFlat k ≤ 19.1 * T.pl.N k ^ (3 / 4 * (T.pl.P k).β) *
        T.pl.sigmaFlat (k - 1) := by
      have hNe : Real.exp 1 ≤ T.pl.N k := by rw [← Real.le_log_iff_exp_le hNkpos]; linarith [hlogNk]
      obtain ⟨tv, -, -, -, -, -, -, hΛ, hup32⟩ := hD.state.2.birth k hk le_rfl
      have hθ : 0 ≤ (T.pl.P k).thetaPark := (T.pl.P k).thetaPark_pos.le
      obtain ⟨hρ, -⟩ := rInputsRing_of_run_aux_rho (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k
          hD.state k hk le_rfl hNe ((Real.exp_pos _).le.trans hΛ) (hup32.trans (by linarith))
      have hψ := psi0_ge_rpow_of_state T (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k hD.state b
          hD.base hκ (fun m hm hmk ↦ (hD.absRing m hm hmk).2.1.abs14) k hk le_rfl
      have hρ2 : T.pl.rho k ≤ 364.8 * T.pl.N k ^ (3 / 2 * (T.pl.P k).β) := by
        refine hρ.trans ((div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos hNkpos _) hψ).trans_eq ?_)
        rw [div_eq_mul_inv, ← Real.rpow_neg hNkpos.le, neg_neg, mul_assoc, ← Real.rpow_add hNkpos]
        ring_nf
      have hNγsq : (T.pl.N k ^ (3 / 4 * (T.pl.P k).β)) ^ 2 = T.pl.N k ^ (3 / 2 * (T.pl.P k).β) := by
        rw [← Real.rpow_mul_natCast hNkpos.le]; congr 1; push_cast; ring
      have hA : κc * T.pl.Aflat k = T.pl.rho k * (κc * T.pl.Aflat (k - 1)) := by
        rw [show T.pl.rho k = T.pl.Aflat k / T.pl.Aflat (k - 1) from rfl, mul_left_comm,
          div_mul_cancel₀ _ (hSR.Aflat_pos (k - 1) (by omega)).ne']
      unfold Tower.TowerData.sigmaFlat
      rw [hA, Real.sqrt_mul' _ (mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega))).le]
      gcongr
      rw [Real.sqrt_le_left (by positivity), mul_pow, hNγsq]
      linarith [Real.rpow_nonneg hNkpos.le (3 / 2 * (T.pl.P k).β)]
    have hσ0le : Real.sqrt (κc * T'.pl.base.A0) ≤ T.pl.sigmaFlat (k - 1) := by
      have e : Real.sqrt (κc * T'.pl.base.A0) = T.pl.sigmaFlat 0 := by
        rw [hbase']; unfold Tower.TowerData.sigmaFlat;
            rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
      rw [e]; exact hσmono 0 (k - 1) (by omega) (by omega)
    have hVSlt : ∀ j, 1 ≤ j → j < k → VS j ≤ 1e-12 * T.pl.sigmaFlat j := fun j hj hjk ↦
      le_of_mul_le_of_one_le (by rw [← hσeq j hjk.le]; exact (hR j hj (by omega)).1)
        (mul_nonneg (by norm_num) (hσpos j hjk.le).le) (hNγ j hj (by omega))
    have hVSk : VS k ≤ 19.1e-12 * T.pl.sigmaFlat (k - 1) := by
      have h := (hR k hk (by omega)).1
      rw [hσeq k le_rfl, hNj k le_rfl, hPj k le_rfl] at h
      exact le_of_mul_le_mul_right (h.trans (by linarith [hσk])) (Real.rpow_pos_of_pos hNkpos _)
    have hSum : ∑ i ∈ Finset.Ico 1 (k + 1), VS i ≤ 21.1e-12 * T.pl.sigmaFlat (k - 1) := by
      have h1 : ∑ i ∈ Finset.Ico 1 k, VS i ≤
          1e-12 * ∑ i ∈ Finset.Ico 1 (k - 1 + 1), T.pl.sigmaFlat i := by
        rw [Finset.mul_sum, Nat.sub_add_cancel hk]
        exact Finset.sum_le_sum fun i hi ↦ hVSlt i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
      rw [Finset.sum_Ico_succ_top hk]
      linarith [hσsum (k - 1) (by omega), hVSk]
    have hX : ∀ j, 1 ≤ j → j ≤ k + 1 →
        (4 * T'.gaugeL Cr j ^ 2 + 2) * (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j) ≤
          1e-12 ∧
        T'.gaugeL Cn j * (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j) ≤ 1e-12 := by
      intro j hj hjk
      have h := (hR j hj hjk).2.1
      have h4 := mul_nonneg (pow_nonneg (hGpos Cr j hj hjk) 4) (hX0 j hj hjk)
      have hn := mul_nonneg (hGpos Cn j hj hjk) (hX0 j hj hjk)
      have h2 := mul_nonneg (sq_nonneg (T'.gaugeL Cr j)) (hX0 j hj hjk)
      exact ⟨by linarith [hX0 j hj hjk], by linarith [hX0 j hj hjk]⟩
    have hY := mul_le_mul hσ0le (hR 1 le_rfl (by omega)).2.2 hY0 (hσpos (k - 1) (by omega)).le
    have hμ : μB * (g.r₀ / 2) ≤ 30e-12 * T.pl.sigmaFlat (k - 1) + 4e-12 := by
      rw [hμB, div_mul_cancel₀ _ hr2.ne', hVB]
      linarith [hX 1 le_rfl (by omega), hX k hk (by omega), hX (k + 1) (by omega) le_rfl,
        hX0 k hk (by omega), hX0 (k + 1) (by omega) le_rfl, hσpos (k - 1) (by omega)]
    have hμ' := le_of_mul_le_of_one_le hμ (by linarith [hσk1]) (by linarith [g.four_le_r₀])
    rw [show (T'.pl.P k).β = T'.betaL k from rfl,
      show (T'.pl.P (k + 1)).β = T'.betaL (k + 1) from rfl]
    linarith [(hX k hk (by omega)).2, (hX (k + 1) (by omega) le_rfl).2]
  · intro w hw hcarW hpdeW htkw _ hszW hLn0W ts' hts' u hu
    have hts'I : ts' ∈ Icc (T.pl.t k) t₁ := ⟨hts'.1.le, hts'.2.trans hw.2⟩
    have huw : u ∈ Icc (T.pl.t k) w := ⟨hu.1, hu.2.trans hts'.2⟩
    have hu0 : u ∈ Icc 0 t₁ := ⟨ht0.trans hu.1, huw.2.trans hw.2⟩
    have hrunAt : ∀ w' ∈ Icc (T.pl.t k) t₁,
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w' :=
      Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hSR.t_mono.monotoneOn
        hSR.t_zero
    have hregAt : ∀ w' ∈ Icc (T.pl.t k) t₁, T'.RunRegular k w' := fun w' hw' ↦ hreg.mono hw'.2
    have hψdot : ∀ v ∈ Icc 0 w, |deriv T'.pl.ψ v| ≤ 1 :=
      mu_L1_small_parked_ring_aux_psidot Cn T T' k (fun t' ht' ↦ (hψOm t' ht').1) hSR
        (fun s hs ↦ (hcarW s hs).1)
    have hC2 := olderBackground_C2_along_run_of_rows (hD := hD) (hNR := hNR) (c := c) (T' := T')
        (t₁ := w) (hrun := hrunAt w hw)
      (hB' := hB') (hreg := hregAt w hw) (hcar := hcarW)
        (hpre := fun s hs ↦ ⟨(hpdeW s hs).1, (hpdeW s hs).2.1⟩) (hlam := hlam) (hlogN4 := c1)
    have hkin : T'.NodeKinematics k ts' :=
      pdeR_row4_interval_form_s_cyl_6_aux_kin_restrict T' k hnk hts'I.2 (ht0.trans hts'I.1)
    have hREG := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext ts'
        (hrunAt ts' hts'I) (hregAt ts' hts'I)
    have htInk1 : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, htk']
    have htInlt : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m < ts' :=
      fun m _ hmk ↦ (htin m hmk).trans_lt hts'.1
    have hSeg : ∀ m, 1 ≤ m → m ≤ k + 1 →
        (∀ u ∈ Icc (T.pl.t k) ts', ‖T'.nodeRel m u‖ ≤
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) →
        ∀ u ∈ Icc (T.pl.t k) ts', ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.Vlt m u) x ∧ ‖fderiv ℝ (T'.Vlt m u) x‖ ≤
            4 * T'.gaugeL Cr m ^ 2 := by
      intro m hm hmk hdist
      refine nbg_mu_sharp_ring_aux_hS_of_C1ball T' m (T.pl.t k) ts'
          (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β))
        (4 * T'.gaugeL Cr m ^ 2) (fun u hu x hx ↦ ?_) (fun u hu ↦
          (hdist u hu).trans (hball m hm hmk))
      have h := hC2 m hm hmk (fun _ ↦ htkw) u ⟨(htin m hmk).trans hu.1, hu.2.trans hts'.2⟩ x hx
      exact ⟨h.1, h.2.2.1⟩
    have hcarts := hcarW ts' ⟨hts'.1.le, hts'.2⟩
    have hdistk : ∀ u ∈ Icc (T.pl.t k) ts', ‖T'.nodeRel k u‖ ≤
        T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k :=
      fun u hu ↦ (hcarts.2.1 k hk le_rfl).dist u ⟨(htin k (by omega)).trans hu.1, hu.2⟩
    have hdistk1 : ∀ u ∈ Icc (T.pl.t k) ts',
        ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) *
          T'.gaugeL Cn (k + 1) :=
      fun u hu ↦ hcarts.2.2.1 u ⟨by rw [htInk1]; exact hu.1, hu.2⟩
    have hSk := hSeg k hk (by omega) hdistk
    have hSk1 := hSeg (k + 1) (by omega) le_rfl hdistk1
    have hμk := nbg_mu_sharp_ring T' k k (T.pl.t k) ts' hkin (by omega)
        (hreg.tIn_nonneg k (by omega)) (htin k (by omega))
      (hREG k hk (by omega) (htInlt k hk (by omega))).1 _ hSk u hu
    have hμk1 := nbg_mu_sharp_ring T' k (k + 1) (T.pl.t k) ts' hkin le_rfl
        (hreg.tIn_nonneg (k + 1) le_rfl) (htin (k + 1) le_rfl)
      (hREG (k + 1) (by omega) le_rfl (htInlt (k + 1) (by omega) le_rfl)).1 _ hSk1 u hu
    have hsite0 : T'.vStS u 0 = 0 := by
      obtain ⟨hηc, hstF⟩ := hsteering
      have hxc : ‖T'.xc u‖ ≤ g.r₀ / 2 := by have := hreg.siteOK u hu0; linarith [g.R₀_le, g.r₀_pos]
      unfold TowerData.vStS; rw [add_zero, (hstF u hu0).1]
      exact (ReducedSystem.vSt_eq_rotation_near_node g η hηc T'.xc T'.pl.ψ u hxc).2.1
    have hOm0 : |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) :=
      pdeR_row4_interval_form_s_cyl_6_aux_Om0 Cn T T' k hk hag.pl hSR
        (fun s hs ↦ (hcarW s hs).1.1) u huw
    have hsv : ∀ i, 1 ≤ i → i ≤ k → ‖T'.pl.uL i u 0‖ ≤ VS i := by
      intro i hi hik
      have htIi : T'.pl.tIn i ≤ u := (htin i (by omega)).trans hu.1
      have hti : T'.pl.t i ≤ u := by rw [(hsc i hik).1]; exact (hleT i k hik le_rfl).trans hu.1
      have hd : ‖T'.nodeRel i u‖ ≤ (T'.pl.P i).N ^ (-2 + 9 / 4 * (T'.pl.P i).β) := by
        have h := ((hcarW u huw).2.1 i hi hik).dist u ⟨htIi, le_rfl⟩
        rw [← hNPj i hi]; exact h.trans (hball1 i hi (by omega))
      exact mu_L1_small_parked_ring_aux_siteVel K hK χ₀ hχ Cr T' i u u (hszW u huw i hi hik)
          ⟨htIi, le_rfl⟩ hti hd
    have hsv0 : ‖T'.pl.uL 0 u 0‖ ≤ VB := by
      have hu0u : u ∈ Icc (0 : ℝ) u := ⟨hu0.1, le_rfl⟩
      have hdd := (hLn0W u huw).dist u hu0u
      set d : R2 := T'.nodeRel 0 u with hd
      have hvel : ‖T'.pl.uL 0 u d‖ ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
          (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) :=
        ((hLn0W u huw).vel u hu0u).trans (mul_le_mul_of_nonneg_right hOm0 hY0)
      have hN1 := hNpos 1 le_rfl
      have hN5 : (5 : ℝ) ≤ T'.pl.N 1 := by
        linarith [Real.add_one_le_exp (4 : ℝ),
          (Real.le_log_iff_exp_le hN1).1 (c1 1 le_rfl (by omega))]
      have hρ1 : T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) ≤ 1 / 5 := by
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (show _ ≤ (-1 : ℝ) by linarith [(T'.pl.P 1).β_le])).trans ?_
        rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hN5
      have hdball : ‖d‖ ≤ 2 * T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) :=
        hdd.trans (by linarith [hball1 1 le_rfl (by omega)])
      have hvStd : ‖T'.vStS u d‖ ≤ 2 * ‖d‖ := by
        unfold TowerData.vStS; rw [(hsteering.2 u hu0).1]
        exact norm_vSt_node_add_le g η hsteering.1 T'.xc T'.pl.ψ u (hreg.siteOK u hu0)
          (hψdot u ⟨hu0.1, huw.2⟩) d (by linarith [g.one_le_R₀])
      have hC1 : ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β)),
          DifferentiableAt ℝ (T'.Vlt 1 u) x ∧ ‖fderiv ℝ (T'.Vlt 1 u) x‖ ≤ 4 * T'.gaugeL Cr 1 ^ 2 :=
            fun x hx ↦ by
        have h := hC2 1 le_rfl (by omega) (fun _ ↦ htkw) u
            ⟨(htin 1 (by omega)).trans hu.1, huw.2⟩ x hx
        exact ⟨h.1, h.2.2.1⟩
      have hmv := (convex_closedBall (0 : R2) _).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ (hC1 x hx).1) (fun x hx ↦ (hC1 x hx).2)
        (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.2 hdball)
      rw [sub_zero] at hmv
      have hV0 : T'.Vlt 1 u 0 = T'.pl.uL 0 u 0 := by
        unfold TowerData.Vlt; rw [Finset.sum_range_one, hsite0, zero_add]
      have hVd : T'.Vlt 1 u d = T'.vStS u d + T'.pl.uL 0 u d := by
        unfold TowerData.Vlt; rw [Finset.sum_range_one]
      have htri := norm_sub_le (T'.Vlt 1 u d) (T'.Vlt 1 u d - T'.Vlt 1 u 0)
      rw [sub_sub_cancel] at htri
      have hn := norm_add_le (T'.vStS u d) (T'.pl.uL 0 u d)
      rw [← hVd] at hn
      rw [← hV0, hVB]
      have hG2 : 0 ≤ 4 * T'.gaugeL Cr 1 ^ 2 + 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hdd hG2]
    have hVS0 : ∀ i ∈ Finset.Ico 1 (k + 1), 0 ≤ VS i := fun i hi ↦ by
      have h := Finset.mem_Ico.1 hi; exact (norm_nonneg _).trans (hsv i h.1 (by omega))
    have hVlt : ∀ m, 1 ≤ m → m ≤ k + 1 →
        ‖T'.Vlt m u 0‖ ≤ VB + ∑ i ∈ Finset.Ico 1 (k + 1), VS i := by
      intro m hm hmk
      refine (nbg_mu_sharp_ring_aux_Vlt_site T' m u hsite0).2.trans ?_
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < m by omega)]
      have h1 : ∑ i ∈ Finset.Ico (0 + 1) m, ‖T'.pl.uL i u 0‖ ≤ ∑ i ∈ Finset.Ico 1 m, VS i :=
        Finset.sum_le_sum fun i hi ↦ by have h := Finset.mem_Ico.1 hi; exact hsv i h.1 (by omega)
      have h2 : ∑ i ∈ Finset.Ico 1 m, VS i ≤ ∑ i ∈ Finset.Ico 1 (k + 1), VS i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmk) fun i hi _ ↦
          hVS0 i hi
      linarith
    have hGk : 0 ≤ 4 * T'.gaugeL Cr k ^ 2 := by positivity
    have hGk1 : 0 ≤ 4 * T'.gaugeL Cr (k + 1) ^ 2 := by positivity
    refine ⟨hμk.trans ((div_le_iff₀ hr2).2 ?_), hμk1.trans ((div_le_iff₀ hr2).2 ?_)⟩ <;>
      rw [hμB, div_mul_cancel₀ _ hr2.ne']
    · linarith [hVlt k hk (by omega), mul_le_mul_of_nonneg_left (hdistk u hu) hGk,
        mul_nonneg hGk1 (hX0 (k + 1) (by omega) le_rfl)]
    · linarith [hVlt (k + 1) (by omega) le_rfl, mul_le_mul_of_nonneg_left (hdistk1 u hu) hGk1,
        mul_nonneg hGk (hX0 k hk (by omega))]

end Chain
end Tower
end EulerBlowup.Ring
