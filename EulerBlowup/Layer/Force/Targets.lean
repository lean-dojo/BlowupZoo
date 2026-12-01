/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import EulerBlowup.Layer.Force.Regularity
import EulerBlowup.Layer.Products
import EulerBlowup.Layer.Recipe.Tables
import EulerBlowup.Layer.Velocity.Bounds
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Layer.Force.Targets.PieceSums
public import EulerBlowup.Layer.Recipe.QuadPres

/-!
# The model velocity of the pieces and the insertion force

`vM_ring` bounds the model velocity of the pieces on the ring: past a threshold in `N`, each
component of the model velocity of piece `j` is smooth, supported in the ball of radius `γ* ℓ` and
bounded in `C^n` (`exists_cnorm_vMf_le`). The insertion force has the single mode `(1, 0)`
(`time_rates_force_ends_ring_s_cyl_0_aux_vcoef`) with the envelope bounds `s_lit3_1_aux_env`, and
`s_lit3_1_aux_velPacket` bounds the recentred velocity of a packet in the ring velocity norm. The
target bounds `targets_ring` and the velocity difference `vDiff_ring` are in
`EulerBlowup.Layer.Force.Targets.PieceSums`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {g : RingGeom}

/-- The explicit packet velocity vanishes off the support of the envelope. -/
private theorem vM_ring_s_cyl_4_aux_vK_offSupp (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (ϑ : ℝ) (K : ℕ) : ∀ x ∉ tsupport g, vKRing rg xc N (Layer.phiL l X) ϑ g K x = 0 := by
  have hA : ∀ k, ∀ x ∉ tsupport g, aRing rg xc N (Layer.phiL l X) g k x = 0 := by
    intro k x hx
    obtain ⟨-, -, hre, him⟩ :=
      contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    have h1 : (aRing rg xc N (Layer.phiL l X) g k x).re = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y ↦ (aRing rg xc N (Layer.phiL l X) g k y).re)
        fun hh ↦ hx (hre hh)
    have h2 : (aRing rg xc N (Layer.phiL l X) g k x).im = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y ↦ (aRing rg xc N (Layer.phiL l X) g k y).im)
        fun hh ↦ hx (him hh)
    exact Complex.ext h1 h2
  have hΨ : ∀ x ∉ tsupport g, PsiK_ring rg xc N (Layer.phiL l X) ϑ g K x = 0 := by
    intro x hx
    have : ARing rg xc N (Layer.phiL l X) g K x = 0 := by
      unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ hA k x hx
    simp [PsiK_ring, this]
  intro x hx
  have hD := Layer.fderiv_eq_zero_of_eq_zero_off (isClosed_tsupport g) hΨ x hx
  unfold vKRing perpGrad pd
  rw [hD]
  simp

/-- Negation does not change a `C^m` norm. -/
private theorem vM_ring_s_cyl_4_aux_cnormOn_neg (S : Set R2) (m : ℕ) (f : R2 → ℝ) :
    Analysis.cnormOn S m (fun x ↦ -f x) = Analysis.cnormOn S m f := by
  have e : (fun x ↦ -f x) = fun x ↦ (-1 : ℝ) * f x := by funext x; ring
  unfold Analysis.cnormOn
  rw [e]
  congr 1; funext w; congr 1; funext _; congr 1; funext x; congr 1; funext _
  rw [Analysis.iterPartial_const_mul]
  simp

/-- The global `C^m` norm of a function is at most its norm on any set containing its support. -/
private theorem vM_ring_s_cyl_4_aux_cnorm_of_tsupport {U : Set R2} {f : R2 → ℝ}
    (hU : tsupport f ⊆ U) (m : ℕ) :
    Analysis.cnorm m f ≤ Analysis.cnormOn U m f := by
  rw [← Analysis.cnormOn_univ]
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x _ ↦ ?_
  by_cases hx : x ∈ U
  · exact le_iSup₂_of_le w hw (le_iSup₂_of_le
      (f := fun y (_ : y ∈ U) ↦ (‖iteratedPartialDeriv w f y‖₊ : ℝ≥0∞)) x hx le_rfl)
  · have hx' : x ∉ tsupport (iteratedPartialDeriv w f) := fun hh ↦
        hx (hU ((tsupport_iteratedPartialDeriv_subset w _) hh))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp

/-- Core bound for the model velocity of a presentation: each component of the sum of its explicit
packet velocities has `C^k` norm at most `CK TQ` plus the tail of `vDiff_ring`. -/
private theorem vM_ring_s_cyl_4_aux_core (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (k imax : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∃ CK : ℝ≥0, ∀ (xc : R2), rg.NodeOK xc →
    ∀ (M : ℕ), k + 2 * M + 2 ≤ imax →
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (Q : Layer.Pres2) (G0 lam : ℝ), 0 ≤ G0 → 0 ≤ lam →
      (∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → l ≤ Q.om.L → ∀ q : Fin 2, EnvHypRing rg (Q.om.g l q t) ℓ' G0 lam (N * l) imax) →
      ∀ TQ : ℝ, 0 ≤ TQ → Analysis.cnorm k (Layer.Pres2.realOm X N Q t) ≤ ENNReal.ofReal TQ →
      ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ (∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
            vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x) i) ∧
        tsupport (fun x ↦ (∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
            vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x) i) ⊆
              Metric.ball (0 : R2) ℓ' ∧
        Analysis.cnorm k (fun x ↦ (∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
            vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x) i) ≤
          ENNReal.ofReal ((CK : ℝ) * TQ + 4 * ((Q.om.L : ℝ) + 1) *
            (C * (γ + CX) ^ e * (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^
              k * (lam / N) ^ (M + 1)))) := by
  obtain ⟨C, hC0, e, hV⟩ := vDiff_ring rg Kop hK k imax
  obtain ⟨CK, hCK⟩ := vM_ring_s_cyl_4_aux_p9_KN_cbound hK k
  refine ⟨C, hC0, e, CK, ?_⟩
  intro xc hxc M hMi X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv TQ hTQ hreal i
  obtain ⟨hRsm, hRc, hRts, hRadm, hDsm, hDle⟩ :=
    hV xc hxc M hMi X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv
  have hHP := (isOpen_halfPlaneN_and_mem_iff rg xc).1
  set VM : R2 → R2 := fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
      vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x with hVM
  have hℓR : ℓ' ≤ rg.R₀ / 2 := by
    have h1 := hPh.ℓ'_le
    unfold ell0Ring at h1
    exact h1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hballH : Metric.ball (0 : R2) ℓ' ⊆ halfPlaneN rg xc := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa [Real.norm_eq_abs] using this
    have h2 : |xc 1| ≤ ‖xc‖ := by
      have := PiLp.norm_apply_le xc 1; simpa [Real.norm_eq_abs] using this
    have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
    have h4 := rg.R₀_le
    have h5 := rg.r₀_pos
    change 0 < rg.r₀ + (xc + x) 1
    have := (abs_le.mp h1).1; have := (abs_le.mp h2).1
    simp only [PiLp.add_apply]
    linarith
  have hVM0 : ∀ x ∉ Metric.ball (0 : R2) ℓ', VM x = 0 := by
    intro x hx
    simp only [hVM]
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hzero q]
      have := vDiff_ring_s_cyl_4_aux_vK_zero rg xc N (fun y ↦ ((0 : ℕ) : ℝ) * X t y)
          (Analysis.slotPhase q) M
      exact congrFun this x
    · have hlL : l ≤ Q.om.L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact vM_ring_s_cyl_4_aux_vK_offSupp rg xc hxc (X t) M γ CX ℓ' hPh N hN l hpos _
        (hEnv l hpos hlL q).smooth (hEnv l hpos hlL q).supp _ M x (fun hh ↦
          hx ((hEnv l hpos hlL q).supp hh))
  have hVMi0 : ∀ x ∉ Metric.ball (0 : R2) ℓ', VM x i = 0 := fun x hx ↦ by rw [hVM0 x hx]; rfl
  have hts : tsupport (fun x ↦ VM x i) ⊆ Metric.ball (0 : R2) ℓ' := by
    have hK : IsClosed (⋃ l ∈ Finset.range (Q.om.L + 1), ⋃ q : Fin 2, tsupport (Q.om.g l q t)) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun l _ ↦
        isClosed_iUnion_of_finite fun q ↦ isClosed_tsupport _
    have hsub : Function.support (fun x ↦ VM x i) ⊆ ⋃ l ∈ Finset.range (Q.om.L + 1), ⋃ q : Fin 2,
        tsupport (Q.om.g l q t) := by
      intro x hx
      by_contra hx'
      apply hx
      change VM x i = 0
      have : VM x = 0 := by
        simp only [hVM]
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hxg : x ∉ tsupport (Q.om.g l q t) :=
          fun hh ↦ hx' (Set.mem_biUnion (Finset.mem_coe.mpr hl) (Set.mem_iUnion.mpr ⟨q, hh⟩))
        rcases Nat.eq_zero_or_pos l with h0 | hpos
        · subst h0; rw [hzero q]
          exact congrFun (vDiff_ring_s_cyl_4_aux_vK_zero rg xc N (fun y ↦ ((0 : ℕ) : ℝ) * X t y)
              (Analysis.slotPhase q) M) x
        · have hlL : l ≤ Q.om.L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          exact vM_ring_s_cyl_4_aux_vK_offSupp rg xc hxc (X t) M γ CX ℓ' hPh N hN l hpos _
            (hEnv l hpos hlL q).smooth (hEnv l hpos hlL q).supp _ M x hxg
      rw [this]; rfl
    refine (closure_minimal hsub hK).trans ?_
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨l, hl, q, hq⟩ := hx
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hzero q] at hq; simp [tsupport] at hq
    · exact (hEnv l hpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) q).supp hq
  set D : R2 → R2 := fun x ↦ KN Kop xc (Layer.Pres2.realOm X N Q t) x - VM x with hD
  have hKNs : ContDiffOn ℝ ∞ (KN Kop xc (Layer.Pres2.realOm X N Q t)) (halfPlaneN rg xc) :=
    vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc _ hRadm
  have hVMeq : VM = fun x ↦ KN Kop xc (Layer.Pres2.realOm X N Q t) x + -D x := by grind
  have hVMs : ContDiffOn ℝ ∞ VM (halfPlaneN rg xc) := by rw [hVMeq]; exact hKNs.add hDsm.neg
  have hVMis : ContDiffOn ℝ ∞ (fun x ↦ VM x i) (halfPlaneN rg xc) := contDiffOn_euclidean.mp hVMs i
  have hsm : ContDiff ℝ ∞ (fun x ↦ VM x i) :=
    Layer.contDiff_of_contDiffOn_tsupport_subset hHP hVMis (hts.trans hballH)
  refine ⟨hsm, hts, ?_⟩
  have hKNb : velCnormRing rg xc k (KN Kop xc (Layer.Pres2.realOm X N Q t)) ≤
      CK * Analysis.cnorm k (Layer.Pres2.realOm X N Q t) :=
    hCK xc hxc _ hRsm hRc (hRts.trans
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [rg.R₀_pos]))))
  have hneg : velCnormRing rg xc k (fun x ↦ -D x) = velCnormRing rg xc k D := by
    unfold velCnormRing cnormVOn
    have e0 : (fun x ↦ (-D x) 0) = fun x ↦ -(D x 0) := by funext x; rfl
    have e1 : (fun x ↦ (-D x) 1) = fun x ↦ -(D x 1) := by funext x; rfl
    rw [e0, e1, vM_ring_s_cyl_4_aux_cnormOn_neg, vM_ring_s_cyl_4_aux_cnormOn_neg]
  have hVMb : velCnormRing rg xc k VM ≤ ENNReal.ofReal ((CK : ℝ) * TQ + 4 * ((Q.om.L : ℝ) + 1) *
      (C * (γ + CX) ^ e * (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ k * (lam / N) ^ (M + 1)))) := by
    rw [hVMeq]
    refine (vDiff_ring_s_cyl_4_aux_p9_vel_add rg xc k _ _ hKNs hDsm.neg).trans ?_
    rw [hneg]
    refine (add_le_add (hKNb.trans (mul_le_mul_right hreal _)) hDle).trans ?_
    have hn1 : 0 ≤ (CK : ℝ) * TQ := mul_nonneg CK.coe_nonneg hTQ
    have hγ : 0 ≤ γ + CX := by linarith [hPh.one_le_γ, hPh.CX_pos]
    have hn2 : 0 ≤ 4 * ((Q.om.L : ℝ) + 1) *
        (C * (γ + CX) ^ e * (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ k * (lam / N) ^ (M + 1))) := by
          positivity
    rw [ENNReal.ofReal_add hn1 hn2, ENNReal.ofReal_mul CK.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  calc Analysis.cnorm k (fun x ↦ VM x i) ≤ Analysis.cnormOn (halfPlaneN rg xc) k (fun x ↦ VM x i) :=
        vM_ring_s_cyl_4_aux_cnorm_of_tsupport (hts.trans hballH) k
    _ ≤ velCnormRing rg xc k VM := by
        unfold velCnormRing cnormVOn
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ ≤ _ := hVMb

/-- Arithmetic absorbing the constants of the model velocity bound into `C (log N) ^ C N ^ (β + k)`.
-/
private theorem vM_ring_s_cyl_4_aux_vMarith (k Mβ e M : ℕ)
    (N L β Cg' C C₀ CK T γs CX G0 Lb es ν : ℝ)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hCg' : 0 ≤ Cg') (hC : 0 ≤ C) (hC₀ : 1 ≤ C₀)
    (hCK : 0 ≤ CK) (hT : 1 ≤ T)
    (hγ1 : 1 ≤ γs) (hγ : γs ≤ L ^ Cg') (hCX0 : 0 < CX) (hCX : CX ≤ L ^ Cg')
    (hLb0 : 0 ≤ Lb) (hLb : Lb ≤ 2 ^ Mβ) (hes0 : 0 ≤ es) (hes : es ≤ 64 * N ^ (-1 + β))
    (hν0 : 0 ≤ ν) (hν : ν ≤ N * L ^ Cg') (hG0 : G0 = ν * 2 ^ Mβ * (C₀ * L ^ C₀ * es)) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 80) :
    CK * (T * L ^ T * N ^ (β + k)) +
        4 * (Lb + 1) * (C * (γs + CX) ^ e *
          (G0 * (2 * N * (Lb + 1)) ^ k * (N ^ (2 * β) / N) ^ (M + 1))) ≤
      (CK * T + 4 * 2 ^ (Mβ + 1) * C * 2 ^ e * (2 ^ Mβ * C₀ * 64) * (2 ^ (Mβ + 2)) ^ k + T +
        (Cg' * (e + 1) + C₀ + Cg') + 1) *
        L ^ (CK * T + 4 * 2 ^ (Mβ + 1) * C * 2 ^ e * (2 ^ Mβ * C₀ * 64) * (2 ^ (Mβ + 2)) ^ k + T +
          (Cg' * (e + 1) + C₀ + Cg') + 1) *
        N ^ (β + k) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hg1 : 1 ≤ L ^ Cg' := Real.one_le_rpow hL hCg'
  have hg0 : 0 ≤ L ^ Cg' := by linarith
  set g := L ^ Cg' with hg
  set A₂ := 4 * 2 ^ (Mβ + 1) * C * 2 ^ e * (2 ^ Mβ * C₀ * 64) * (2 ^ (Mβ + 2)) ^ k with hA₂
  set Cu := CK * T + A₂ + T + (Cg' * (e + 1) + C₀ + Cg') + 1 with hCu
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hCKT : 0 ≤ CK * T := mul_nonneg hCK (by linarith)
  have hNk0 : 0 ≤ N ^ (β + k) := Real.rpow_nonneg hN0.le _
  have hQ : N * N ^ (-1 + β) * N ^ (k : ℝ) * (N ^ (2 * β) / N) ^ (M + 1) ≤ N ^ (β + k) := by
    have e4 : N ^ (2 * β) / N = N ^ (2 * β - 1) := by rw [Real.rpow_sub hN0, Real.rpow_one]
    have e3 : (N ^ (2 * β) / N) ^ (M + 1) = N ^ ((2 * β - 1) * ((M + 1 : ℕ) : ℝ)) := by
      rw [e4, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have e0 : N ^ (1 + (-1 + β) + k + (2 * β - 1) * ((M + 1 : ℕ) : ℝ)) =
        N * N ^ (-1 + β) * N ^ (k : ℝ) * N ^ ((2 * β - 1) * ((M + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    rw [e3, ← e0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hM0 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hneg : (2 * β - 1) * ((M + 1 : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hM0
    linarith
  have hLb1 : Lb + 1 ≤ 2 ^ (Mβ + 1) := by
    rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ Mβ := one_le_pow₀ (by norm_num); linarith
  have hX : (γs + CX) ^ e ≤ (2 * g) ^ e := pow_le_pow_left₀ (by linarith) (by linarith) e
  have hG0le : G0 ≤ N * g * 2 ^ Mβ * (C₀ * L ^ C₀ * (64 * N ^ (-1 + β))) := by
    rw [hG0]
    have h2 : C₀ * L ^ C₀ * es ≤ C₀ * L ^ C₀ * (64 * N ^ (-1 + β)) :=
      mul_le_mul_of_nonneg_left hes (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hν (by positivity)) h2 (by positivity)
        (by positivity)
  have hG0nn : 0 ≤ G0 := by rw [hG0]; positivity
  have hPk : (2 * N * (Lb + 1)) ^ k ≤ (2 ^ (Mβ + 2)) ^ k * N ^ (k : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h2 : 2 * (Lb + 1) ≤ 2 ^ (Mβ + 2) := by rw [pow_succ]; linarith
    calc 2 * N * (Lb + 1) = 2 * (Lb + 1) * N := by ring
      _ ≤ 2 ^ (Mβ + 2) * N := mul_le_mul_of_nonneg_right h2 hN0.le
  have hQ0 : 0 ≤ (N ^ (2 * β) / N) ^ (M + 1) := by positivity
  have hterm2 : 4 * (Lb + 1) *
      (C * (γs + CX) ^ e * (G0 * (2 * N * (Lb + 1)) ^ k * (N ^ (2 * β) / N) ^ (M + 1))) ≤
      A₂ * (g ^ e * g * L ^ C₀) * N ^ (β + k) := by
    calc 4 * (Lb + 1) * (C * (γs + CX) ^ e *
        (G0 * (2 * N * (Lb + 1)) ^ k * (N ^ (2 * β) / N) ^ (M + 1)))
        ≤ 4 * 2 ^ (Mβ + 1) * (C * (2 * g) ^ e *
            ((N * g * 2 ^ Mβ * (C₀ * L ^ C₀ * (64 * N ^ (-1 + β)))) *
              ((2 ^ (Mβ + 2)) ^ k * N ^ (k : ℝ)) *
              (N ^ (2 * β) / N) ^ (M + 1))) := by
          apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_left hX hC) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul hG0le hPk (by positivity) (by positivity)) hQ0
      _ = A₂ * (g ^ e * g * L ^ C₀) *
          (N * N ^ (-1 + β) * N ^ (k : ℝ) * (N ^ (2 * β) / N) ^ (M + 1)) := by
          ring
      _ ≤ A₂ * (g ^ e * g * L ^ C₀) * N ^ (β + k) := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hgpow : g ^ e * g * L ^ C₀ = L ^ (Cg' * e + Cg' + C₀) := by
    rw [hg, ← Real.rpow_natCast (L ^ Cg') e, ← Real.rpow_mul hL0.le,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  have hL2 : L ^ (Cg' * e + Cg' + C₀) ≤ L ^ Cu :=
    Real.rpow_le_rpow_of_exponent_le hL (by rw [hCu]; linarith)
  have hL1 : L ^ T ≤ L ^ Cu :=
    Real.rpow_le_rpow_of_exponent_le hL
        (by rw [hCu]; have := mul_nonneg hCg' (Nat.cast_nonneg e); linarith)
  have hLCu0 : 0 ≤ L ^ Cu := Real.rpow_nonneg hL0.le _
  calc CK * (T * L ^ T * N ^ (β + k)) +
        4 * (Lb + 1) * (C * (γs + CX) ^ e *
          (G0 * (2 * N * (Lb + 1)) ^ k * (N ^ (2 * β) / N) ^ (M + 1)))
      ≤ CK * T * L ^ T * N ^ (β + k) + A₂ * (g ^ e * g * L ^ C₀) * N ^ (β + k) := by linarith
    _ ≤ CK * T * L ^ Cu * N ^ (β + k) + A₂ * L ^ Cu * N ^ (β + k) := by
        rw [hgpow]
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 hCKT) hNk0)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 hA₂0) hNk0)
    _ = (CK * T + A₂) * L ^ Cu * N ^ (β + k) := by ring
    _ ≤ Cu * L ^ Cu * N ^ (β + k) := by
        apply mul_le_mul_of_nonneg_right _ hNk0
        apply mul_le_mul_of_nonneg_right _ hLCu0
        rw [hCu]; have := mul_nonneg hCg' (Nat.cast_nonneg e); linarith

/-- The model velocity of piece `j` at order `n`: each component is smooth, supported in the ball of
radius `γ* ℓ`, with `C^n` norm at most `Cu (log N) ^ Cu N ^ (β + n)`. -/
theorem exists_cnorm_vMf_le (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (n : ℕ)
    (hTar : ∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k)))
    (hEnv : ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t)
    (hBands : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
      (R : NodeRecipeKin κ p.M B) (Nprev : ℝ),
      ∀ j, 1 ≤ j → (piece Pr p R Nprev j).om.L ≤ 2 ^ j ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0)) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
        tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm n (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 1, le_rfl, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ80⟩ := hβ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set mtop : ℕ := n + 2 * Mβ + 2
  obtain ⟨C, hC0, e, CK, hcore⟩ := vM_ring_s_cyl_4_aux_core g Kop hK n mtop
  obtain ⟨NT, hT⟩ := hTar
  obtain ⟨T, hT1, hTk⟩ := hT n
  obtain ⟨NE, hE⟩ := hEnv
  obtain ⟨NH, hH⟩ := row_G3_aux_envHyp g Pr β Cg
  have hex : ∀ m j : ℕ, ∃ Cmj : ℝ, ∀ (p : Layer.LayerParams), p.β = β → NE ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j + 1 ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R Cmj (j + 1) m t :=
          fun m j ↦ hE m (j + 1) (Nat.le_add_left 1 j)
  choose Cenv hCenv using hex
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = 1 + ∑ m ∈ Finset.range (mtop + 1),
      ∑ j ∈ Finset.range (Mβ + 1), |Cenv m j| := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ m ∈ Finset.range (mtop + 1), ∑ j ∈ Finset.range (Mβ + 1),
      |Cenv m j| := by positivity
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀def]; linarith
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hCle : ∀ m ≤ mtop, ∀ j ≤ Mβ, Cenv m j ≤ C₀ := by
    intro m hm j hj
    have h1 : |Cenv m j| ≤ ∑ j' ∈ Finset.range (Mβ + 1), |Cenv m j'| :=
      Finset.single_le_sum (f := fun j' ↦ |Cenv m j'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h2 : ∑ j' ∈ Finset.range (Mβ + 1), |Cenv m j'| ≤ ∑ m' ∈ Finset.range (mtop + 1),
        ∑ j' ∈ Finset.range (Mβ + 1), |Cenv m' j'| :=
      Finset.single_le_sum (f := fun m' ↦ ∑ j' ∈ Finset.range (Mβ + 1), |Cenv m' j'|)
        (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have := le_abs_self (Cenv m j)
    rw [hC₀def]; linarith
  obtain ⟨Cg', hCg'⟩ : ∃ x : ℝ, x = max Cg 0 := ⟨_, rfl⟩
  have hCg'0 : 0 ≤ Cg' := by rw [hCg']; exact le_max_right _ _
  obtain ⟨A₂, hA₂⟩ : ∃ x : ℝ, x = 4 * 2 ^ (Mβ + 1) * C * 2 ^ e * (2 ^ Mβ * C₀ * 64) *
      (2 ^ (Mβ + 2)) ^ n := ⟨_, rfl⟩
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  obtain ⟨Cu, hCu⟩ : ∃ x : ℝ, x = (CK : ℝ) * T + A₂ + T + (Cg' * (e + 1) + C₀ + Cg') + 1 := ⟨_, rfl⟩
  have hCKT : 0 ≤ (CK : ℝ) * T := mul_nonneg CK.coe_nonneg (by linarith)
  have hCu1 : 1 ≤ Cu := by
    rw [hCu]; have := mul_nonneg hCg'0 (Nat.cast_nonneg e); nlinarith [hCKT, hA₂0, hT1, hC₀0, hCg'0]
  refine ⟨max (max NT NE) NH, Cu, hCu1, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht i
  have hNT : NT ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNE : NE ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNH : NH ≤ p.N := le_trans (le_max_right _ _) hN
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hwf := hS.wf
  have hG := hS.gauge
  have hPH := hS.phase t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXG : K.CX ≤ p.gauge Cg := hG.CX
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ Cg' := by
    rw [hCg']; exact Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  obtain ⟨hes0, hesle, _, hϑle⟩ := targets_ring_s_cyl_8_aux_envScale p R hA t ht j hj hN1
  have hν0 : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hνle : B.nu κ p.N ≤ p.N * p.gauge Cg := by
    unfold Layer.Background.nu
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    have hA1 := hG.Aflat.1
    have hκ := hG.kappa
    have h1 : κ / B.Aflat ≤ p.gauge Cg := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hκ.2.1, hκ.1]
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
      _ ≤ p.gauge Cg := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
  have hTQ := hTk p hp hNT R K Nprev hS hA j hj hjM t ht
  have hTQ0 : 0 ≤ T * Real.log p.N ^ T * p.N ^ (p.β + n) := by positivity
  have hjM' : j ≤ Mβ := hM ▸ hjM
  have hEB : ∀ m ≤ mtop, EnvBoundAt (pieces Pr p R Nprev) p κ B R C₀ j m t := by
    intro m hm
    have hj1 : j - 1 + 1 = j := by omega
    have h := hCenv m (j - 1) p hp hNE R K Nprev hS hA (by omega) t ht
    rw [hj1] at h
    exact envBound_recipe_ring_s_unq_1_aux_mono _ p _ _ R _ _ j m t h (hCle m hm (j - 1) (by omega))
        hC₀0 hlog1 hes0 hν0
  obtain ⟨G0, hG0def⟩ : ∃ x : ℝ, x =
      B.nu κ p.N * 2 ^ Mβ * (C₀ * Real.log p.N ^ C₀ * envScale p R j t) := ⟨_, rfl⟩
  have hG0nn : 0 ≤ G0 := by rw [hG0def]; positivity
  obtain ⟨hL, hz0⟩ := hBands p R Nprev j hj
  have hLM : ((piece Pr p R Nprev j).om.L : ℝ) ≤ 2 ^ Mβ := by
    have h1 : ((piece Pr p R Nprev j).om.L : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hL
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hjM')
  have hEH : ∀ l, 1 ≤ l → l ≤ (piece Pr p R Nprev j).om.L → ∀ q : Fin 2,
      EnvHypRing g ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell) G0 (p.N ^ (2 * p.β))
        (p.N * l) mtop := by
    intro l hl1 hlL q
    have h := (hH p hp hNH R K Nprev hS C₀ j mtop hj t ht hEB l hl1 q).2
    refine envHypRing_mono_size h ?_
    refine max_le hG0nn ?_
    rw [hG0def]
    have hl : (l : ℝ) ≤ 2 ^ Mβ := by
      have : (l : ℝ) ≤ (piece Pr p R Nprev j).om.L := by exact_mod_cast hlL
      exact this.trans hLM
    have hin : 0 ≤ C₀ * Real.log p.N ^ C₀ * envScale p R j t := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hν0) hin
  have hmt : n + 2 * p.M + 2 ≤ mtop := by rw [hM]
  have hc := hcore (B.xc t) (hwf.node_ok t ht) p.M hmt R.X t p.gammaStar K.CX
      (p.gammaStar * p.ell) hPH p.N hN1
    (piece Pr p R Nprev j) G0 (p.N ^ (2 * p.β)) hG0nn (Real.rpow_nonneg hNpos.le _)
      (fun q ↦ hz0 q t) hEH
    (T * Real.log p.N ^ T * p.N ^ (p.β + n)) hTQ0 hTQ i
  obtain ⟨hsm, hts, hbd⟩ := hc
  have hfun : (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) =
      fun x ↦ (∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
        vKRing g (B.xc t) p.N (fun y ↦ l * R.X t y) (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t) p.M x) i := by
    rfl
  rw [hfun]
  refine ⟨hsm, hts, hbd.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [hCu, hA₂]
  exact vM_ring_s_cyl_4_aux_vMarith n Mβ e p.M p.N (Real.log p.N) p.β Cg' C C₀ CK T
      p.gammaStar K.CX G0 _
    (envScale p R j t) (B.nu κ p.N) hN1 hlog1 hCg'0 hC0 hC₀1 CK.coe_nonneg hT1 hγs
      (hγG.trans hΓG) hPH.CX_pos
    (hCXG.trans hΓG) (Nat.cast_nonneg _) hLM hes0 (hesle.trans hϑle) hν0
      (hνle.trans (mul_le_mul_of_nonneg_left hΓG hNpos.le))
    hG0def p.β_pos p.β_le

/-- The model velocity bound at the order `m0` of the layer. -/
private theorem vM_ring_s_cyl_4_aux_wrap (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hTar : ∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k)))
    (hEnv : ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t)
    (hBands : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
      (R : NodeRecipeKin κ p.M B) (Nprev : ℝ),
      ∀ j, 1 ≤ j → (piece Pr p R Nprev j).om.L ≤ 2 ^ j ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0)) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
        tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + p.m0)) := by
  obtain ⟨Nthr, Cu, hCu, h⟩ :=
    exists_cnorm_vMf_le g Kop hK Pr β Cg (Nat.floor (1 / (8 * β)) - 10) hTar hEnv hBands
  refine ⟨Nthr, Cu, hCu, fun p hp hN ↦ ?_⟩
  intro κ B R K Nprev hR hA j hj hjM t ht i
  have hm0 : p.m0 = Nat.floor (1 / (8 * β)) - 10 := by unfold Layer.LayerParams.m0; rw [hp]
  rw [hm0]
  exact h p hp hN R K Nprev hR hA j hj hjM t ht i

/-- The model velocity of the pieces on the ring: past a threshold in `N`, each component of the
model velocity of piece `j` is smooth, supported in the ball of radius `γ* ℓ`, with `C^{m0}` norm at
most `Cu (log N) ^ Cu N ^ (β + m0)`. -/
theorem vM_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
        tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + p.m0)) := by
  obtain ⟨NT, hT⟩ := targets_ring g Pr β (max Cg 0)
  obtain ⟨NE, hE⟩ := envBound_recipe_ring g Pr β (max Cg 0) (le_max_right _ _)
  obtain ⟨Nthr, Cu, hCu, h⟩ := vM_ring_s_cyl_4_aux_wrap g Kop hK Pr β (max Cg 0)
    ⟨NT, fun k ↦ by
      obtain ⟨T, hT1, hTk⟩ := hT k
      exact ⟨T, hT1, fun p hp hN {κ} {B} R K Nprev hS hA j hj hjM t ht ↦
          (hTk p hp hN R K Nprev hS hA j hj hjM t ht).2.1.2.2⟩⟩
    ⟨NE, fun m j hj ↦ by
      obtain ⟨C, hC⟩ := hE m j hj
      exact ⟨C, fun p hp hN {κ} {B} R K Nprev hS hA hjM t ht ↦
          hC p hp hN R K Nprev hS hA (by omega) t ht⟩⟩
    (fun p {κ} {B} R Nprev j hj ↦
          ⟨(piece_bands_ring Pr p R Nprev j hj).2.1,
            (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1⟩)
  exact ⟨Nthr, Cu, hCu, fun p hp hN {κ} {B} R K Nprev hS hA ↦
    h p hp hN R K Nprev (targets_ring_s_cyl_8_aux_recipeMono p R K Nprev (le_max_left Cg 0) hS) hA⟩

/-- The insertion force has a single mode `(1, 0)`, with explicit swirl and vorticity envelopes
built from the seed profile carried back along the linear flow. -/
theorem time_rates_force_ends_ring_s_cyl_0_aux_vcoef {κ : ℝ} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) (x : R2) :
    (insertionForce Pr p R Nprev).th.g 1 0 t x =
        -(rampDeriv Pr B Nprev t *
          (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)) ∧
    (insertionForce Pr p R Nprev).om.g 1 0 t x =
        -(rampDeriv Pr B Nprev t *
          (B.nu κ p.N * 1 * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.whatD t))) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
        (insertionForce Pr p R Nprev).th.g l q t x = 0 ∧
        (insertionForce Pr p R Nprev).om.g l q t x = 0) ∧
    (insertionForce Pr p R Nprev).th.L = 1 ∧ (insertionForce Pr p R Nprev).om.L = 1 := by
  exact R.layerKin.smulTime_solOp_seedMode_coef Pr p (rampDeriv Pr B Nprev)
      (P := insertionForce Pr p R Nprev) rfl t x

/-- The realized insertion force is that single mode times `sin` and `cos` of its phase. -/
theorem time_rates_force_ends_ring_s_cyl_0_aux_vreal {κ : ℝ} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) :
    (Layer.Pres2.realTh R.X p.N (insertionForce Pr p R Nprev) t =
        fun x ↦ (insertionForce Pr p R Nprev).th.g 1 0 t x *
          Real.sin (Layer.Pres2.phase R.X p.N 1 0 t x)) ∧
    (Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t =
        fun x ↦ (insertionForce Pr p R Nprev).om.g 1 0 t x *
          Real.cos (Layer.Pres2.phase R.X p.N 1 0 t x)) := by
  constructor
  · funext x
    obtain ⟨-, -, hz, hL1, -⟩ := time_rates_force_ends_ring_s_cyl_0_aux_vcoef Pr p R Nprev t x
    have h00 := (hz 0 0 (by decide)).1
    have h01 := (hz 0 1 (by decide)).1
    have h11 := (hz 1 1 (by decide)).1
    unfold Layer.Pres2.realTh
    rw [hL1]
    simp [Finset.sum_range_succ, Fin.sum_univ_two, h00, h01, h11]
  · funext x
    obtain ⟨-, -, hz, -, hL2⟩ := time_rates_force_ends_ring_s_cyl_0_aux_vcoef Pr p R Nprev t x
    have h00 := (hz 0 0 (by decide)).2
    have h01 := (hz 0 1 (by decide)).2
    have h11 := (hz 1 1 (by decide)).2
    unfold Layer.Pres2.realOm
    rw [hL2]
    simp [Finset.sum_range_succ, Fin.sum_univ_two, h00, h01, h11]

/-- Envelope bounds for the insertion force: its envelopes have `C^i` norms at most
`|c| ‖f‖_{C^imax} (2 γ* N ^ (2β)) ^ i`, with coefficients `|cθ| ≤ 2 gauge e³ θ_seed` and
`|cω| ≤ 2 gauge N gauge θ_seed e⁴`. -/
theorem s_lit3_1_aux_env (Pr : Layer.Profiles) (Cg : ℝ) (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (hramp3 : ∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (imax : ℕ) :
    ∃ cθ cω : ℝ,
      ContDiff ℝ ∞ ((insertionForce Pr p R Nprev).th.g 1 0 t) ∧
      ContDiff ℝ ∞ ((insertionForce Pr p R Nprev).om.g 1 0 t) ∧
      tsupport ((insertionForce Pr p R Nprev).th.g 1 0 t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      tsupport ((insertionForce Pr p R Nprev).om.g 1 0 t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      HasCompactSupport ((insertionForce Pr p R Nprev).om.g 1 0 t) ∧
      (∀ i ≤ imax, Analysis.cn i ((insertionForce Pr p R Nprev).th.g 1 0 t) ≤
        |cθ| * Analysis.cn imax Pr.f * (2 * (p.gammaStar * p.N ^ (2 * p.β))) ^ i) ∧
      (∀ i ≤ imax, Analysis.cn i ((insertionForce Pr p R Nprev).om.g 1 0 t) ≤
        |cω| * Analysis.cn imax Pr.f * (2 * (p.gammaStar * p.N ^ (2 * p.β))) ^ i) ∧
      |cθ| ≤ 2 * p.gauge Cg * Real.exp 3 * p.thetaSeed ∧
      |cω| ≤ 2 * p.gauge Cg * (p.N * p.gauge Cg) * p.thetaSeed * Real.exp 4 := by
  have hG := hH.gauge
  have hfs : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hfc : HasCompactSupport Pr.f := Pr.hf.smooth.compact
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγs : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  obtain ⟨hNp1, hNpG⟩ := hG.Nprev
  have hNp0 : 0 < Nprev := by linarith
  obtain ⟨hnu0, hnuG⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have htS0 : 0 < p.thetaSeed := p.thetaSeed_pos
  obtain ⟨hr0p, hr2, hroff⟩ := Layer.rampDeriv_bound Pr B.toBackground Nprev hNp0 t
  have hr0 : 0 ≤ rampDeriv Pr B Nprev t := hr0p
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hH.wf.tIn_lt.le
  have hram : rampDeriv Pr B Nprev t * ‖R.Rtil t B.tIn‖ ≤ 2 * Nprev * Real.exp 3 := by
    unfold rampDeriv
    by_cases htr : t ≤ B.tIn + Nprev⁻¹
    · have hb := hramp3 t ht htr
      exact mul_le_mul hr2 hb (norm_nonneg _) (by positivity)
    · rw [hroff (Or.inr (lt_of_not_ge htr)), zero_mul]; positivity
  have hcoord : ∀ (L : R2 →L[ℝ] R2) (j : Fin 2), |L (e 0) j| ≤ ‖L‖ := fun L j ↦
    calc |L (e 0) j| ≤ ‖L (e 0)‖ := abs_apply_le_norm _ _
      _ ≤ ‖L‖ * ‖(e 0 : R2)‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [iteratedFDeriv_iterPartial_aux2, mul_one]
  have hgrowth : |R.growth t| ≤ ‖R.Rtil t B.tIn‖ := by
    rw [← (Rtil_design R t).1]; exact hcoord _ 0
  have hwhat : |R.whatD t| ≤ Real.exp 1 * ‖R.Rtil t B.tIn‖ := by
    have h1 : |R.whatDc t| ≤ ‖R.Rtil t B.tIn‖ := by rw [← (Rtil_design R t).2]; exact hcoord _ 1
    have h2 : R.whatD t = Real.exp (B.imu t) * R.whatDc t := by
      unfold NodeRecipeKin.whatDc; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
    have h3 : Real.exp (B.imu t) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 ((le_abs_self _).trans (hH.imu_le t ht))
    rw [h2, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul h3 h1 (abs_nonneg _) (Real.exp_pos 1).le
  set A : R2 →L[ℝ] R2 := (p.ell⁻¹ : ℝ) • R.Phi B.tIn t with hAdef
  have hell0 : 0 < p.ell := p.ell_pos
  have hellinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold Layer.LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hK1 : 1 / 2 ≤ p.gammaStar * p.N ^ (2 * p.β) := by nlinarith
  have hAK : ‖A‖ ≤ p.gammaStar * p.N ^ (2 * p.β) := by
    rw [hAdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hell0), hellinv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hH.deform t ht B.tIn htIn) (by positivity)
  have hcomp := Layer.cnorm_comp_clm_le Pr.f hfs hfc A _ hAK hK1 imax
  have hfA : ContDiff ℝ ∞ (fun x ↦ Pr.f (A x)) := hfs.comp A.contDiff
  set cθ : ℝ := -(rampDeriv Pr B Nprev t * p.thetaSeed * R.growth t) with hcθ
  set cω : ℝ := -(rampDeriv Pr B Nprev t * B.nu κ p.N * p.thetaSeed * R.whatD t) with hcω
  have hcoef := fun x ↦ time_rates_force_ends_ring_s_cyl_0_aux_vcoef Pr p R Nprev t x
  have hgθ : (insertionForce Pr p R Nprev).th.g 1 0 t = fun x ↦ cθ * Pr.f (A x) := by
    funext x; rw [(hcoef x).1, hcθ, hAdef]
    simp only [smul_apply, NodeRecipeKin.backLabel]; ring
  have hgω : (insertionForce Pr p R Nprev).om.g 1 0 t = fun x ↦ cω * Pr.f (A x) := by
    funext x; rw [(hcoef x).2.1, hcω, hAdef]
    simp only [smul_apply, NodeRecipeKin.backLabel]; ring
  obtain ⟨-, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hcl : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hsub : ∀ c : ℝ, tsupport (fun x ↦ c * Pr.f (A x)) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro c
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans hseed
    have hfx : Pr.f (A x) ≠ 0 := fun h0 ↦ hx (by simp [h0])
    change R.backLabel t B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))
    apply subset_tsupport
    rw [Function.mem_support]
    simpa [hAdef, NodeRecipeKin.backLabel] using hfx
  refine ⟨cθ, cω, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgθ]; exact contDiff_const.mul hfA
  · rw [hgω]; exact contDiff_const.mul hfA
  · rw [hgθ]; exact hsub cθ
  · rw [hgω]; exact hsub cω
  · rw [hgω]
    exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
      (isClosed_tsupport _) ((hsub cω).trans Metric.ball_subset_closedBall)
  · intro i hi
    rw [hgθ, Analysis.cn_smul cθ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Layer.cn_le_of_cnorm_le
      (mul_nonneg (Analysis.cn_nonneg _ _) (pow_nonneg (by linarith [hK1]) _))
        (hcomp i hi)) (abs_nonneg _)
  · intro i hi
    rw [hgω, Analysis.cn_smul cω, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Layer.cn_le_of_cnorm_le
      (mul_nonneg (Analysis.cn_nonneg _ _) (pow_nonneg (by linarith [hK1]) _))
        (hcomp i hi)) (abs_nonneg _)
  · rw [hcθ, abs_neg, abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_pos htS0]
    calc rampDeriv Pr B Nprev t * p.thetaSeed * |R.growth t|
        ≤ rampDeriv Pr B Nprev t * p.thetaSeed * ‖R.Rtil t B.tIn‖ := by gcongr
      _ = (rampDeriv Pr B Nprev t * ‖R.Rtil t B.tIn‖) * p.thetaSeed := by ring
      _ ≤ (2 * Nprev * Real.exp 3) * p.thetaSeed := mul_le_mul_of_nonneg_right hram htS0.le
      _ ≤ (2 * p.gauge Cg * Real.exp 3) * p.thetaSeed := by gcongr
  · rw [hcω, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_pos htS0,
      abs_of_nonneg hnu0]
    calc rampDeriv Pr B Nprev t * B.nu κ p.N * p.thetaSeed * |R.whatD t|
        ≤ rampDeriv Pr B Nprev t * B.nu κ p.N * p.thetaSeed *
          (Real.exp 1 * ‖R.Rtil t B.tIn‖) := by gcongr
      _ = (rampDeriv Pr B Nprev t * ‖R.Rtil t B.tIn‖) * B.nu κ p.N * p.thetaSeed *
          Real.exp 1 := by ring
      _ ≤ (2 * Nprev * Real.exp 3) * (p.N * p.gauge Cg) * p.thetaSeed * Real.exp 1 := by gcongr
      _ ≤ (2 * p.gauge Cg * Real.exp 3) * (p.N * p.gauge Cg) * p.thetaSeed * Real.exp 1 := by gcongr
      _ = _ := by
        rw [show Real.exp 4 = Real.exp 3 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; ring

/-- The ring velocity norm of order `m` of the recentred velocity of a packet is at most
`C (γ + CX) ^ e G0 ((N l) ^ m / (N l) + (2 N l) ^ m (λ / (N l)) ^ (K + 1))`. -/
theorem s_lit3_1_aux_velPacket (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) : ∀ m K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) (m + 2 * K + 2) → ∀ ϑ : ℝ,
        velCnormRing rg xc m (KN Kop xc (Layer.packet N l X ϑ g)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * G0 *
            ((N * l) ^ m / (N * l) + (2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by
  intro m K
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le_ring rg m
  obtain ⟨Cs, hCs, es, hst⟩ := exists_cnormV_vParts_ring_le rg (m + 2 * K + 2)
  obtain ⟨Cz, hCz, ez, hsz⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK (m + 2 * K + 2)
  refine ⟨2 * (2 * (C45 * (((m : ℝ) + 1) * (2 * Cs))) + Cz), by positivity, e45 + es + ez, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hg := hE.smooth
  have hsupp := hE.supp
  have hG0 := hE.G0_nonneg
  have hlam0 : 0 ≤ lam := le_trans (inv_pos.2 rg.r₀_pos).le hE.r0inv_le_lam
  have hlamNl := hE.lam_le
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hNl0 : 0 < N * l := by linarith
  have hratio : lam / (N * l) ≤ 1 := (div_le_one hNl0).mpr hlamNl
  have hℓR : ℓ' ≤ rg.R₀ / 2 := (h.ℓ'_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  set pk := Layer.packet N l X ϑ g with hpk
  set VS := vSRing rg xc N l X g K with hVS
  set VC := vCRing rg xc N l X g K with hVC
  set Φ := Layer.phaseΦ N l X ϑ
  set U : R2 → R2 := fun x ↦ Real.sin (Φ x) • VS x + Real.cos (Φ x) • VC x with hU
  have huK : ∀ x, vKRing rg xc N (Layer.phiL l X) ϑ g K x = U x :=
    vK_ring_eq_sin_add_cos rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ
  have hvenv := vParts_ring_contDiff_eq_zero_off rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  obtain ⟨hsinS, hcosS⟩ := contDiff_sin_cos_phase_ring rg X M γ CX ℓ' h N l ϑ
  have hVSi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ VS x i) ∧ ∀ y, y ∉ tsupport g → VS y i = 0 := by
    intro i
    obtain ⟨⟨h1, z1⟩, -, ⟨h3, z3⟩, -⟩ := hvenv i
    have e : (fun x ↦ VS x i) = fun x ↦
        vParSRing rg xc N l X g K x i + vPerpSRing rg xc N l X g K x i := by
      rfl
    rw [e]
    exact ⟨h1.add h3, fun y hy ↦ by
      change (vParSRing rg xc N l X g K y + vPerpSRing rg xc N l X g K y) i = 0
      rw [PiLp.add_apply, z1 y hy, z3 y hy, add_zero]⟩
  have hVCi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ VC x i) ∧ ∀ y, y ∉ tsupport g → VC y i = 0 := by
    intro i
    obtain ⟨-, ⟨h2, z2⟩, -, ⟨h4, z4⟩⟩ := hvenv i
    have e : (fun x ↦ VC x i) = fun x ↦
        vParCRing rg xc N l X g K x i + vPerpCRing rg xc N l X g K x i := by
      rfl
    rw [e]
    exact ⟨h2.add h4, fun y hy ↦ by
      change (vParCRing rg xc N l X g K y + vPerpCRing rg xc N l X g K y) i = 0
      rw [PiLp.add_apply, z2 y hy, z4 y hy, add_zero]⟩
  have hsS : ∀ i : Fin 2, tsupport (fun x ↦ VS x i) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun i ↦ (Layer.tsupport_subset_tsupport_of_eq_zero (hVSi i).2).trans hsupp
  have hsC : ∀ i : Fin 2, tsupport (fun x ↦ VC x i) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun i ↦ (Layer.tsupport_subset_tsupport_of_eq_zero (hVCi i).2).trans hsupp
  have hUi_s : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ U x i) := by
    intro i
    have e : (fun x ↦ U x i) = fun x ↦ VS x i * Real.sin (Φ x) + VC x i * Real.cos (Φ x) := by
      funext x; rw [hU]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact ((hVSi i).1.mul hsinS).add ((hVCi i).1.mul hcosS)
  have hU_s : ContDiff ℝ ∞ U := contDiff_euclidean.2 hUi_s
  have hpk_s : ContDiff ℝ ∞ pk := by rw [hpk]; exact hg.mul hcosS
  have hpk_T : tsupport pk ⊆ tsupport g :=
    Layer.tsupport_subset_tsupport_of_eq_zero fun y hy ↦ by
      rw [hpk]; change g y * _ = 0; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hadm : Ring3D.AdmSrc rg.r₀ (fun y ↦ pk (y - xc)) :=
    FgParts_reg_ring_aux_adm rg xc hxc pk hpk_s ℓ' (by linarith [rg.R₀_pos])
      ((hpk_T.trans hsupp).trans Metric.ball_subset_closedBall)
  have hKN_s : ContDiffOn ℝ ∞ (KN Kop xc pk) (halfPlaneN rg xc) :=
    vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc pk hadm
  set T2 : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1)) with hT2
  have hT2_0 : 0 ≤ T2 := by positivity
  have herr : velCnormRing rg xc m (fun x ↦ KN Kop xc pk x - U x) ≤ ENNReal.ofReal T2 := by
    have hz := hsz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE m K ϑ le_rfl
    have hfun : (fun x ↦ KN Kop xc pk x - U x) =
        fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x -
          vKRing rg xc N (Layer.phiL l X) ϑ g K x := by cas
    unfold velCnormRing
    rw [hfun]
    exact hz
  have hcnv : ∀ (i' : ℕ), i' ≤ m → ∀ i : Fin 2,
      Analysis.cn i' (fun x ↦ VS x i) ≤ 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' ∧
      Analysis.cn i' (fun x ↦ VC x i) ≤ 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' := by
    intro i' hi' i
    obtain ⟨hPS, hPC, hQS, hQC⟩ := hst xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE i' K (by omega)
    have hlampow : lam ^ i' ≤ (N * l) ^ i' := pow_le_pow_left₀ hlam0 hlamNl i'
    have hA0 : 0 ≤ Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ i') := by positivity
    have hB0 : 0 ≤ Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ i') := by positivity
    have hcomp_le : ∀ (F : R2 → R2) (r : ℝ), 0 ≤ r → Layer.cnormV i' F ≤ ENNReal.ofReal r →
        Analysis.cn i' (fun x ↦ F x i) ≤ r := by
      intro F r hr hF
      apply Layer.cn_le_of_cnorm_le hr
      refine le_trans ?_ hF
      unfold Layer.cnormV
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have e1 := hcomp_le _ _ hA0 hPS
    have e2 := hcomp_le _ _ hA0 hPC
    have e3 := hcomp_le _ _ hB0 hQS
    have e4 := hcomp_le _ _ hB0 hQC
    have hB_le_A : Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ i') ≤
        Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ i') := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc G0 / (N * l) * (lam / (N * l)) * lam ^ i' ≤ G0 / (N * l) * 1 * lam ^ i' := by gcongr
        _ = G0 / (N * l) * lam ^ i' := by ring
    have hA_le : Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ i') ≤
        Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' := by
      rw [mul_assoc (Cs * (γ + CX) ^ es)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlampow (by positivity))
        (by positivity)
    have hi'top : ((i' : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have hcpt : ∀ f : R2 → ℝ, (∀ y, y ∉ tsupport g → f y = 0) → HasCompactSupport f := fun f hf ↦
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
        (((Layer.tsupport_subset_tsupport_of_eq_zero hf).trans hsupp).trans
          Metric.ball_subset_closedBall)
    have hfin : ∀ f : R2 → ℝ, ContDiff ℝ i' f → (∀ y, y ∉ tsupport g → f y = 0) →
        Analysis.cnorm i' f ≠ ⊤ := fun f hf hz ↦ (Analysis.cnorm_lt_top hf (hcpt f hz)).ne
    obtain ⟨⟨hp1, z1⟩, ⟨hp2, z2⟩, ⟨hp3, z3⟩, ⟨hp4, z4⟩⟩ := hvenv i
    constructor
    · have hsplit : (fun x ↦ VS x i) =
          fun x ↦ vParSRing rg xc N l X g K x i + vPerpSRing rg xc N l X g K x i := by rfl
      rw [hsplit]
      have hs1 : ContDiff ℝ i' (fun x ↦ vParSRing rg xc N l X g K x i) := hp1.of_le hi'top
      have hs2 : ContDiff ℝ i' (fun x ↦ vPerpSRing rg xc N l X g K x i) := hp3.of_le hi'top
      calc Analysis.cn i' (fun x ↦ vParSRing rg xc N l X g K x i + vPerpSRing rg xc N l X g K x i)
          ≤ Analysis.cn i' (fun x ↦ vParSRing rg xc N l X g K x i) +
              Analysis.cn i' (fun x ↦ vPerpSRing rg xc N l X g K x i) :=
            Analysis.cn_add_le hs1 hs2 (hfin _ hs1 z1) (hfin _ hs2 z3)
        _ ≤ Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' +
            Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' :=
            add_le_add (e1.trans hA_le) ((e3.trans hB_le_A).trans hA_le)
        _ = _ := by ring
    · have hsplit : (fun x ↦ VC x i) =
          fun x ↦ vParCRing rg xc N l X g K x i + vPerpCRing rg xc N l X g K x i := by rfl
      rw [hsplit]
      have hs1 : ContDiff ℝ i' (fun x ↦ vParCRing rg xc N l X g K x i) := hp2.of_le hi'top
      have hs2 : ContDiff ℝ i' (fun x ↦ vPerpCRing rg xc N l X g K x i) := hp4.of_le hi'top
      calc Analysis.cn i' (fun x ↦ vParCRing rg xc N l X g K x i + vPerpCRing rg xc N l X g K x i)
          ≤ Analysis.cn i' (fun x ↦ vParCRing rg xc N l X g K x i) +
              Analysis.cn i' (fun x ↦ vPerpCRing rg xc N l X g K x i) :=
            Analysis.cn_add_le hs1 hs2 (hfin _ hs1 z2) (hfin _ hs2 z4)
        _ ≤ Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' +
            Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' :=
            add_le_add (e2.trans hA_le) ((e4.trans hB_le_A).trans hA_le)
        _ = _ := by ring
  set T1 : ℝ := C45 * (γ + CX) ^ e45 *
      (((m : ℝ) + 1) * (2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m)) with hT1
  have hT1_0 : 0 ≤ T1 := by positivity
  have hsumv : ∀ (v : R2 → R2), (∀ i' ≤ m, ∀ i : Fin 2,
        Analysis.cn i' (fun x ↦ v x i) ≤ 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i') →
      ∀ i : Fin 2, C45 * (γ + CX) ^ e45 *
        ∑ i' ∈ Finset.range (m + 1), Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i') ≤ T1 := by
    intro v hv i
    rw [hT1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have heach : ∀ i' ∈ Finset.range (m + 1), Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i') ≤
        2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m := by
      intro i' hi'
      have hi'm : i' ≤ m := by have := Finset.mem_range.mp hi'; omega
      calc Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i')
          ≤ (2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i') * (N * l) ^ (m - i') :=
            mul_le_mul_of_nonneg_right (hv i' hi'm i) (by positivity)
        _ = 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi'm]
    calc ∑ i' ∈ Finset.range (m + 1), Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i')
        ≤ ∑ i' ∈ Finset.range (m + 1), 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m :=
          Finset.sum_le_sum heach
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hUi : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ U x i) ≤ ENNReal.ofReal T1 +
      ENNReal.ofReal T1 := by
    intro i
    have hsplit : (fun x ↦ U x i) =
        fun x ↦ VS x i * Real.sin (Φ x) + VC x i * Real.cos (Φ x) := by
      funext x; rw [hU]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hs1 : ContDiff ℝ m (fun x ↦ VS x i * Real.sin (Φ x)) :=
      ((hVSi i).1.mul hsinS).of_le (by exact_mod_cast le_top)
    have hs2 : ContDiff ℝ m (fun x ↦ VC x i * Real.cos (Φ x)) :=
      ((hVCi i).1.mul hcosS).of_le (by exact_mod_cast le_top)
    refine (Analysis.cnorm_add_le hs1 hs2).trans (add_le_add ?_ ?_)
    · refine ((h45 X M γ CX ℓ' h N hN l hl ϑ (fun x ↦ VS x i) (hVSi i).1 (hsS i)).1).trans
        (ENNReal.ofReal_le_ofReal (hsumv VS (fun i' hi' i ↦ (hcnv i' hi' i).1) i))
    · refine ((h45 X M γ CX ℓ' h N hN l hl ϑ (fun x ↦ VC x i) (hVCi i).1 (hsC i)).2).trans
        (ENNReal.ofReal_le_ofReal (hsumv VC (fun i' hi' i ↦ (hcnv i' hi' i).2) i))
  have hUvel : velCnormRing rg xc m U ≤ ENNReal.ofReal (2 * T1) := by
    have h2 : ENNReal.ofReal T1 + ENNReal.ofReal T1 = ENNReal.ofReal (2 * T1) := by cas
    unfold velCnormRing cnormVOn
    refine max_le ?_ ?_
    · exact ((Analysis.cnormOn_le_cnorm _ m _).trans (hUi 0)).trans h2.le
    · exact ((Analysis.cnormOn_le_cnorm _ m _).trans (hUi 1)).trans h2.le
  have hvel : velCnormRing rg xc m (KN Kop xc pk) ≤ ENNReal.ofReal (2 * (2 * T1 + T2)) := by
    have hsplit : KN Kop xc pk = fun x ↦ U x + (KN Kop xc pk x - U x) := by norm_num
    rw [hsplit]
    refine (vDiff_ring_s_cyl_4_aux_p9_vel_add rg xc m U _ hU_s.contDiffOn
        (hKN_s.sub hU_s.contDiffOn)).trans ?_
    calc velCnormRing rg xc m U + velCnormRing rg xc m (fun x ↦ KN Kop xc pk x - U x)
        ≤ ENNReal.ofReal (2 * T1) + ENNReal.ofReal T2 := add_le_add hUvel herr
      _ = ENNReal.ofReal (2 * T1 + T2) := by rw [← ENNReal.ofReal_add (by positivity) hT2_0]
      _ ≤ ENNReal.ofReal (2 * (2 * T1 + T2)) := ENNReal.ofReal_le_ofReal (by nlinarith)
  refine hvel.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow1 : (γ + CX) ^ (e45 + es) ≤ (γ + CX) ^ (e45 + es + ez) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hpow2 : (γ + CX) ^ ez ≤ (γ + CX) ^ (e45 + es + ez) := pow_le_pow_right₀ hb1 (by omega)
  have hQ1 : 0 ≤ G0 * ((N * l) ^ m / (N * l)) := by positivity
  have hQ2 : 0 ≤ G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1)) := by positivity
  have hT1' : T1 = C45 * (((m : ℝ) + 1) * (2 * Cs)) * (γ + CX) ^ (e45 + es) *
      (G0 * ((N * l) ^ m / (N * l))) := by rw [hT1, pow_add]; ring
  have hT2' : T2 = Cz * (γ + CX) ^ ez * (G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by
    linarith
  have i1 : T1 ≤ C45 * (((m : ℝ) + 1) * (2 * Cs)) * (γ + CX) ^ (e45 + es + ez) *
      (G0 * ((N * l) ^ m / (N * l))) := by
    rw [hT1']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hQ1
  have i2 : T2 ≤ Cz * (γ + CX) ^ (e45 + es + ez) *
      (G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by
    rw [hT2']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCz) hQ2
  have j1 : 0 ≤ C45 * (((m : ℝ) + 1) * (2 * Cs)) * (γ + CX) ^ (e45 + es + ez) *
      (G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by positivity
  have j2 : 0 ≤ Cz * (γ + CX) ^ (e45 + es + ez) * (G0 * ((N * l) ^ m / (N * l))) := by positivity
  nlinarith [i1, i2, j1, j2]

end EulerBlowup.Ring.Layer
