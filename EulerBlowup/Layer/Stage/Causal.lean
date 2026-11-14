/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RawCongr
import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.Stage.Layer
import BoussinesqBlowup.Layer.Stage.StageProposition
import CAS.CEGA

/-!
# Causality of the ring layer

The layer vanishes before it is inserted (`layer_vanishes_at_insertion_ring`), and it depends only
on the background and the kinematics up to the current time: data that agree up to a time give the
same layer up to that time (`layer_causal_congr`). Also the sup bound on the swirl
(`gamLayer_sup_le`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Every member of the piece family vanishes at the insertion time. -/
theorem layer_vanishes_at_insertion_ring_s_cyl_8_aux_pieces (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ (i : ℕ) (l : ℕ) (q : Fin 2) (x : R2),
      (piece Pr p R Nprev i).th.g l q B.tIn x = 0 ∧
      (piece Pr p R Nprev i).om.g l q B.tIn x = 0 := by
  intro i l q x
  have hramp : ramp Pr B Nprev B.tIn = 0 := by
    change Pr.wb (Nprev * (B.tIn - B.tIn)) = 0
    rw [sub_self, mul_zero]; exact Pr.hw.zero 0 le_rfl
  rcases Nat.lt_or_ge i 2 with h1 | h2
  · rcases Nat.lt_or_ge i 1 with h0 | h01
    · obtain rfl : i = 0 := by omega
      exact ⟨rfl, rfl⟩
    obtain rfl : i = 1 := by omega
    have e : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by simp [piece, pieceFam]
    rw [e]
    constructor
    · change ramp Pr B Nprev B.tIn * _ = 0
      rw [hramp, zero_mul]
    · change ramp Pr B Nprev B.tIn * _ = 0
      rw [hramp, zero_mul]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have e : piece Pr p R Nprev (j + 2) =
        Def46r.nextPiece B R p.N (pieceFam Pr p R Nprev (j + 1)) (j + 1) := by
      simp [piece, pieceFam]
    rw [e]
    constructor
    · change (∫ s in B.tIn..B.tIn, _) = (0 : ℝ)
      exact intervalIntegral.integral_same
    · change (∫ s in B.tIn..B.tIn, _) = (0 : ℝ)
      exact intervalIntegral.integral_same

/-- The velocity law sends the zero source to zero. -/
theorem layer_vanishes_at_insertion_ring_s_cyl_8_aux_K0 {r₀ : ℝ} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ Kop) :
    Kop (0 : R2 → ℝ) = 0 := by
  have hz : Ring3D.AdmSrc r₀ (0 : R2 → ℝ) := by
    refine ⟨contDiff_const, HasCompactSupport.intro isCompact_empty (fun x _ ↦ rfl), ?_⟩
    intro y hy
    rw [tsupport, Function.support_zero, closure_empty] at hy
    exact hy.elim
  have h := hK.linear 0 0 0 0 hz hz
  simpa using h

/-- At the insertion time the layer swirl, the uncorrected vorticity, the correction coefficient,
the corrected vorticity and the layer velocity all vanish. -/
theorem layer_vanishes_at_insertion_ring {g : RingGeom} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ)
    (χ₀ : R2 → ℝ) :
    gamLayer Pr p R Nprev B.tIn = 0 ∧ omegaPiecesR Pr p R Nprev B.tIn = 0 ∧
    corrCoeffN Pr p R Nprev B.tIn = 0 ∧
      omegaLayerR Pr p R Nprev χ₀ B.tIn = 0 ∧ vLayer Kop Pr p R Nprev χ₀ B.tIn = 0 := by
  have hP := layer_vanishes_at_insertion_ring_s_cyl_8_aux_pieces Pr p R Nprev
  have h1 : gamLayer Pr p R Nprev B.tIn = 0 := by
    funext x
    change (∑ j ∈ Finset.range p.M,
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) B.tIn x) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realTh
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [(hP (j + 1) l q x).1, zero_mul]
  have h2 : omegaPiecesR Pr p R Nprev B.tIn = 0 := by
    funext x
    change (∑ j ∈ Finset.range p.M,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) B.tIn x) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [(hP (j + 1) l q x).2, zero_mul]
  have h3 : corrCoeffN Pr p R Nprev B.tIn = 0 := by
    change -(∫ x, omegaPiecesR Pr p R Nprev B.tIn x) = 0
    rw [h2]; simp
  have h4 : omegaLayerR Pr p R Nprev χ₀ B.tIn = 0 := by
    funext x
    change omegaPiecesR Pr p R Nprev B.tIn x +
        corrCoeffR (omegaPiecesR Pr p R Nprev) B.tIn * χ₀ x = 0
    have h3' : corrCoeffR (omegaPiecesR Pr p R Nprev) B.tIn = 0 := h3
    rw [h2, h3']; simp
  refine ⟨h1, h2, h3, h4, ?_⟩
  funext x
  change Kop (fun y ↦ omegaLayerR Pr p R Nprev χ₀ B.tIn (y - B.xc B.tIn)) (B.xc B.tIn + x) = 0
  rw [h4]
  change Kop (0 : R2 → ℝ) (B.xc B.tIn + x) = 0
  rw [layer_vanishes_at_insertion_ring_s_cyl_8_aux_K0 hK]
  rfl

/-- Two node backgrounds agree up to time `t`: same start, frame and flag, and the same swirl,
velocity, vorticity, node and node velocity at every time in `[tIn, t]`. -/
@[expose] def BgAgreeRing (B B' : NodeBackground g) (t : ℝ) : Prop :=
  B.tIn = B'.tIn ∧ B.frame = B'.frame ∧ B.Xin = B'.Xin ∧
    ∀ s ∈ Icc B.tIn t, B.Th s = B'.Th s ∧ B.U s = B'.U s ∧ B.Om s = B'.Om s ∧ B.xc s = B'.xc s ∧
      nodeVel B.xc s = nodeVel B'.xc s

/-- Two ring recipes agree up to time `t`: same phase and coefficients at every time in `[tIn, t]`,
and the same linear flow and propagator between any two such times. -/
@[expose]
def KinAgreeRing {B B' : NodeBackground g} (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B')
    (t : ℝ) : Prop :=
  (∀ s ∈ Icc B.tIn t, R.Xt s = R'.Xt s ∧ R.ad s = R'.ad s ∧ R.bd s = R'.bd s) ∧
    ∀ s ∈ Icc B.tIn t, ∀ s' ∈ Icc B.tIn t, R.Phi s s' = R'.Phi s s' ∧ R.Rhat s s' = R'.Rhat s s'

/-- The model velocity presentation at time `t` depends only on the node, the phase and the
presentation at time `t`. -/
theorem layer_causal_congr_aux_vMpres {P P' : Analysis.Pres} {t : ℝ} (g : RingGeom)
    {xc xc' : ℝ → R2}
    (hxc : xc t = xc' t)
    (M : ℕ) {X X' : ℝ → R2 → ℝ} (hX : X t = X' t) (N : ℝ) (m : Fin 2)
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (vMpres g xc M X N P m).L = (vMpres g xc' M X' N P' m).L ∧
      ∀ (l : ℕ) (s : Fin 2), (vMpres g xc M X N P m).g l s t =
        (vMpres g xc' M X' N P' m).g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [vMpres, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [vMpres, hPg, hX, hxc]

/-- The same for the model velocity minus its frozen part, which also depends on the wave vector at
time `t`. -/
theorem layer_causal_congr_aux_wMpres {P P' : Analysis.Pres} {t : ℝ} (g : RingGeom)
    {xc xc' : ℝ → R2}
    (hxc : xc t = xc' t)
    (M : ℕ) {X X' : ℝ → R2 → ℝ} (hX : X t = X' t) (N : ℝ) {ξ ξ' : ℝ → R2}
    (hξ : ξ t = ξ' t) (m : Fin 2)
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (wMpres g xc M X N ξ P m).L = (wMpres g xc' M X' N ξ' P' m).L ∧
      ∀ (l : ℕ) (s : Fin 2), (wMpres g xc M X N ξ P m).g l s t =
        (wMpres g xc' M X' N ξ' P' m).g l s t :=
  Evolution.raw_piece_congr_aux_add (layer_causal_congr_aux_vMpres g hxc M hX N m hP)
    (Evolution.raw_piece_congr_aux_neg (Evolution.raw_piece_congr_aux_uFrPres hξ m hP))

/-- The solution operator from time `s` to `t'` depends only on the recipe up to `t'` and the data
at `s`. -/
private theorem layer_causal_congr_aux_solOp {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ) {s t' : ℝ} {P P' : Layer.Pres2}
    (hP : (P.th.L = P'.th.L ∧ ∀ (l : ℕ) (q : Fin 2), P.th.g l q s = P'.th.g l q s) ∧
      (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (q : Fin 2), P.om.g l q s = P'.om.g l q s))
    (hR : R.Rhat t' s = R'.Rhat t' s) (hΦ : R.Phi s t' = R'.Phi s t') (hν : B.nu κ N = B'.nu κ N) :
    ((solOp R N s P).th.L = (solOp R' N s P').th.L ∧
        ∀ (l : ℕ) (q : Fin 2), (solOp R N s P).th.g l q t' = (solOp R' N s P').th.g l q t') ∧
      ((solOp R N s P).om.L = (solOp R' N s P').om.L ∧
        ∀ (l : ℕ) (q : Fin 2), (solOp R N s P).om.g l q t' = (solOp R' N s P').om.g l q t') := by
  obtain ⟨⟨hL1, hg1⟩, ⟨hL2, hg2⟩⟩ := hP
  refine ⟨⟨by simp only [solOp, hL1, hL2], fun l q ↦ ?_⟩,
      ⟨by simp only [solOp, hL1, hL2], fun l q ↦ ?_⟩⟩
  · funext x
    simp only [solOp, solOpPair, NodeRecipeKin.backLabel, Analysis.Pres.coef, hL1, hL2,
        hg1, hg2, hR, hΦ, hν]
  · funext x
    simp only [solOp, solOpPair, NodeRecipeKin.backLabel, Analysis.Pres.coef, hL1, hL2,
        hg1, hg2, hR, hΦ, hν]

/-- The Duhamel integral at time `t'` depends only on the recipe and the source up to `t'`. -/
private theorem layer_causal_congr_aux_duhamel {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ) {t' : ℝ}
    {H H' : Layer.Pres2} (htIn : B.tIn = B'.tIn) (ht' : B.tIn ≤ t')
    (hH : ∀ s ∈ Icc B.tIn t',
      (H.th.L = H'.th.L ∧ ∀ (l : ℕ) (q : Fin 2), H.th.g l q s = H'.th.g l q s) ∧
      (H.om.L = H'.om.L ∧ ∀ (l : ℕ) (q : Fin 2), H.om.g l q s = H'.om.g l q s))
    (hR : ∀ s ∈ Icc B.tIn t', R.Rhat t' s = R'.Rhat t' s)
    (hΦ : ∀ s ∈ Icc B.tIn t', R.Phi s t' = R'.Phi s t')
    (hν : B.nu κ N = B'.nu κ N) :
    ((duhamel R N H).th.L = (duhamel R' N H').th.L ∧
        ∀ (l : ℕ) (q : Fin 2), (duhamel R N H).th.g l q t' = (duhamel R' N H').th.g l q t') ∧
      ((duhamel R N H).om.L = (duhamel R' N H').om.L ∧
        ∀ (l : ℕ) (q : Fin 2), (duhamel R N H).om.g l q t' = (duhamel R' N H').om.g l q t') := by
  have htin : B.tIn ∈ Icc B.tIn t' := ⟨le_rfl, ht'⟩
  obtain ⟨⟨hL1, -⟩, ⟨hL2, -⟩⟩ := hH B.tIn htin
  have key := fun s (hs : s ∈ Icc B.tIn t') ↦
      layer_causal_congr_aux_solOp R R' N (hH s hs) (hR s hs) (hΦ s hs) hν
  refine ⟨⟨by simp only [duhamel, hL1, hL2], fun l q ↦ ?_⟩,
      ⟨by simp only [duhamel, hL1, hL2], fun l q ↦ ?_⟩⟩
  · funext x
    change ∫ s in B.tIn..t', (solOp R N s H).th.g l q t' x = ∫ s in B'.tIn..t',
        (solOp R' N s H').th.g l q t' x
    rw [← htIn]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht'] at hs
    exact congrFun ((key s hs).1.2 l q) x
  · funext x
    change ∫ s in B.tIn..t', (solOp R N s H).om.g l q t' x = ∫ s in B'.tIn..t',
        (solOp R' N s H').om.g l q t' x
    rw [← htIn]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht'] at hs
    exact congrFun ((key s hs).2.2 l q) x

/-- The main piece at time `t'` depends only on the recipe up to `t'`. -/
private theorem layer_causal_congr_aux_mainPiece (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {M : ℕ} {g : RingGeom}
    {B B' : NodeBackground g} (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B')
    (Nprev : ℝ) {t' : ℝ}
    (htIn : B.tIn = B'.tIn) (hR : R.Rhat t' B.tIn = R'.Rhat t' B.tIn)
    (hΦ : R.Phi B.tIn t' = R'.Phi B.tIn t')
    (hν : B.nu κ p.N = B'.nu κ p.N) :
    ((mainPiece Pr p R Nprev).th.L = (mainPiece Pr p R' Nprev).th.L ∧
        ∀ (l : ℕ) (q : Fin 2), (mainPiece Pr p R Nprev).th.g l q t' =
          (mainPiece Pr p R' Nprev).th.g l q t') ∧
      ((mainPiece Pr p R Nprev).om.L = (mainPiece Pr p R' Nprev).om.L ∧
        ∀ (l : ℕ) (q : Fin 2), (mainPiece Pr p R Nprev).om.g l q t' =
          (mainPiece Pr p R' Nprev).om.g l q t') := by
  have hramp : ramp Pr B Nprev t' = ramp Pr B' Nprev t' := by
    simp only [ramp, BoussinesqBlowup.Layer.ramp, htIn]
  have hsol := layer_causal_congr_aux_solOp R R' p.N (s := B.tIn) (t' := t') (P := seedMode Pr p)
    (P' := seedMode Pr p) ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩ hR hΦ hν
  refine ⟨⟨rfl, fun l q ↦ ?_⟩, ⟨rfl, fun l q ↦ ?_⟩⟩
  · funext x
    change ramp Pr B Nprev t' * (solOp R p.N B.tIn (seedMode Pr p)).th.g l q t' x =
      ramp Pr B' Nprev t' * (solOp R' p.N B'.tIn (seedMode Pr p)).th.g l q t' x
    rw [hramp, ← htIn, hsol.1.2 l q]
  · funext x
    change ramp Pr B Nprev t' * (solOp R p.N B.tIn (seedMode Pr p)).om.g l q t' x =
      ramp Pr B' Nprev t' * (solOp R' p.N B'.tIn (seedMode Pr p)).om.g l q t' x
    rw [hramp, ← htIn, hsol.2.2 l q]

/-- Rows O7, O8 and O9 at time `t` depend only on the data at time `t`. -/
private theorem layer_causal_congr_aux_torque {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ) {Z Z' : ℕ → Layer.Pres2}
    {t : ℝ} (j : ℕ)
    (hZ : (Z j).th.L = (Z' j).th.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z j).th.g l s t = (Z' j).th.g l s t)
    (hX : R.X t = R'.X t) (hkC : B.kappaC t = B'.kappaC t)
    (hkap : ∀ k : ℕ, B.PMkappa k t = B'.PMkappa k t) :
    ((Def46r.FtO_torqueJet B R N Z j).L = (Def46r.FtO_torqueJet B' R' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Def46r.FtO_torqueJet B R N Z j).g l s t =
        (Def46r.FtO_torqueJet B' R' N Z' j).g l s t) ∧
    ((Def46r.FtO_torqueCurv B R N Z j).L = (Def46r.FtO_torqueCurv B' R' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Def46r.FtO_torqueCurv B R N Z j).g l s t =
        (Def46r.FtO_torqueCurv B' R' N Z' j).g l s t) ∧
    ((Def46r.FtO_torqueEnv B R N Z j).L = (Def46r.FtO_torqueEnv B' R' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Def46r.FtO_torqueEnv B R N Z j).g l s t =
        (Def46r.FtO_torqueEnv B' R' N Z' j).g l s t) := by
  obtain ⟨hL, hg⟩ := hZ
  refine ⟨⟨by simp only [Def46r.FtO_torqueJet, hL], fun l s ↦ ?_⟩,
    ⟨by simp only [Def46r.FtO_torqueCurv, hL], fun l s ↦ ?_⟩,
    ⟨by simp only [Def46r.FtO_torqueEnv, hL], fun l s ↦ ?_⟩⟩
  · funext x; simp only [Def46r.FtO_torqueJet, hg, hX, hkC, hkap]
  · funext x; simp only [Def46r.FtO_torqueCurv, hg, hX, hkC]
  · funext x; simp only [Def46r.FtO_torqueEnv, hg, hkap]

/-- The force of piece `j` at time `t` depends only on the background, the recipe and the pieces at
time `t`. -/
private theorem layer_causal_congr_aux_Ft {κ : ℝ} {M : ℕ} {g : RingGeom} {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ) {Z Z' : ℕ → Layer.Pres2}
    (j : ℕ) {t : ℝ}
    (hZ : ∀ i, i ≤ j →
      ((Z i).th.L = (Z' i).th.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).om.g l s t = (Z' i).om.g l s t))
    (hX : R.X t = R'.X t) (hxi : R.xi N t = R'.xi N t) (hxc : B.xc t = B'.xc t)
    (hG : B.G t = B'.G t) (hH : B.H t = B'.H t) (hOmC : B.OmC t = B'.OmC t) (hrc : B.rc t = B'.rc t)
    (hmu : B.mu t = B'.mu t) (hkC : B.kappaC t = B'.kappaC t) (hgz : B.gz t = B'.gz t)
    (hTh : ∀ k : ℕ, B.PMTh k t = B'.PMTh k t) (hU : ∀ k : ℕ, B.PMU k t = B'.PMU k t)
    (hOm : ∀ k : ℕ, B.PMOm k t = B'.PMOm k t) (hinvR : ∀ k : ℕ, B.PMinvR k t = B'.PMinvR k t)
    (hOmR : ∀ k : ℕ, B.PMOmOverR k t = B'.PMOmOverR k t)
    (hrcR : ∀ k : ℕ, B.PMrcOverR k t = B'.PMrcOverR k t)
    (hkap : ∀ k : ℕ, B.PMkappa k t = B'.PMkappa k t) (hgzT : ∀ k : ℕ, B.PMgz k t = B'.PMgz k t)
    (hinvR3 : ∀ k : ℕ, B.PMinvR3 k t = B'.PMinvR3 k t) :
    ((Def46r.Ft B R N Z j).th.L = (Def46r.Ft B' R' N Z' j).th.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Def46r.Ft B R N Z j).th.g l s t =
          (Def46r.Ft B' R' N Z' j).th.g l s t) ∧
      ((Def46r.Ft B R N Z j).om.L = (Def46r.Ft B' R' N Z' j).om.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Def46r.Ft B R N Z j).om.g l s t =
          (Def46r.Ft B' R' N Z' j).om.g l s t) := by
  have hj := hZ j le_rfl
  have hsj := Evolution.raw_piece_congr_aux_sumTo (Z := Z) (Z' := Z') (t := t) j
    (fun i _ h2 ↦ hZ i h2)
  have hsj1 := Evolution.raw_piece_congr_aux_sumTo (Z := Z) (Z' := Z') (t := t) (j - 1)
    (fun i _ h2 ↦ hZ i (h2.trans (Nat.sub_le j 1)))
  have hvM : ∀ {P P' : Analysis.Pres},
      (P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) →
      ∀ m : Fin 2, (vMpres g B.xc M R.X N P m).L = (vMpres g B'.xc M R'.X N P' m).L ∧
        ∀ (l : ℕ) (s : Fin 2), (vMpres g B.xc M R.X N P m).g l s t =
          (vMpres g B'.xc M R'.X N P' m).g l s t :=
    fun hP m ↦ layer_causal_congr_aux_vMpres g hxc M hX N m hP
  have hwM : ∀ {P P' : Analysis.Pres},
      (P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) →
      ∀ m : Fin 2, (wMpres g B.xc M R.X N (R.xi N) P m).L =
        (wMpres g B'.xc M R'.X N (R'.xi N) P' m).L ∧
        ∀ (l : ℕ) (s : Fin 2), (wMpres g B.xc M R.X N (R.xi N) P m).g l s t =
          (wMpres g B'.xc M R'.X N (R'.xi N) P' m).g l s t :=
    fun hP m ↦ layer_causal_congr_aux_wMpres g hxc M hX N hxi m hP
  have hquadG := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hj.2 m) (fun m ↦
      Evolution.raw_piece_congr_aux_presGrad hX N m hsj.1))
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hsj1.2 m) (fun m ↦
      Evolution.raw_piece_congr_aux_presGrad hX N m hj.1))
  have hquad := Evolution.raw_piece_congr_aux_Ppos hquadG
  have htay := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦
      pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
      (a' := fun t x ↦ pd 0 (B'.PMTh M t) x - pd 0 (B'.PMTh 1 t) x)
        (by funext x; simp only [hTh]) (hvM hj.2 0))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦
      pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
      (a' := fun t x ↦ pd 1 (B'.PMTh M t) x - pd 1 (B'.PMTh 1 t) x)
        (by funext x; simp only [hTh]) (hvM hj.2 1))
  have hfro := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.G t 0)
      (a' := fun t _ ↦ B'.G t 0) (by funext _; simp only [hG])
      (hwM hj.2 0))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.G t 1)
      (a' := fun t _ ↦ B'.G t 1) (by funext _; simp only [hG])
      (hwM hj.2 1))
  have htra := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (a' := fun t x ↦ B'.PMU M t x 0 - B'.PMU 1 t x 0) (by funext x; simp only [hU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 0 hj.1))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (a' := fun t x ↦ B'.PMU M t x 1 - B'.PMU 1 t x 1) (by funext x; simp only [hU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 1 hj.1))
  have hth :=
    Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add hquad htay) hfro) htra
  have hquadO := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hj.2 m)
      (fun m ↦ Evolution.raw_piece_congr_aux_presGrad hX N m
        (Evolution.raw_piece_congr_aux_omToTrig hsj.2)))
    (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hsj1.2 m)
      (fun m ↦ Evolution.raw_piece_congr_aux_presGrad hX N m
        (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
  have hoquad := Evolution.raw_piece_congr_aux_Ppos hquadO
  have hstretchQ := Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMinvR M t x)
      (a' := fun t x ↦ -B'.PMinvR M t x)
    (by funext x; simp only [hinvR])
    (Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_mul (hvM hj.2 1)
        (Evolution.raw_piece_congr_aux_omToTrig hsj.2))
      (Evolution.raw_piece_congr_aux_mul (hvM hsj1.2 1)
        (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
  have hostretch := Evolution.raw_piece_congr_aux_Ppos hstretchQ
  have hHline := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.H t 0)
        (a' := fun t _ ↦ B'.H t 0) (by funext _; simp only [hH])
        (Evolution.raw_piece_congr_aux_uFrPres hxi 0 hj.2))
      (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.H t 1)
        (a' := fun t _ ↦ B'.H t 1) (by funext _; simp only [hH])
        (Evolution.raw_piece_congr_aux_uFrPres hxi 1 hj.2)))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ -(B.OmC t / B.rc t))
      (a' := fun t _ ↦ -(B'.OmC t / B'.rc t))
      (by funext _; simp only [hOmC, hrc]) (Evolution.raw_piece_congr_aux_uFrPres hxi 1 hj.2))
  have hadvBg := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 0 (B.PMOm M t) x)
        (a' := fun t x ↦ pd 0 (B'.PMOm M t) x)
        (by funext x; simp only [hOm]) (hvM hj.2 0))
      (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 1 (B.PMOm M t) x)
        (a' := fun t x ↦ pd 1 (B'.PMOm M t) x)
        (by funext x; simp only [hOm]) (hvM hj.2 1)))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMOmOverR M t x)
      (a' := fun t x ↦ -B'.PMOmOverR M t x)
      (by funext x; simp only [hOmR]) (hvM hj.2 1))
  have hadvTay := Evolution.raw_piece_congr_aux_add hadvBg
      (Evolution.raw_piece_congr_aux_neg hHline)
  have hotra := Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (a' := fun t x ↦ B'.PMU M t x 0 - B'.PMU 1 t x 0) (by funext x; simp only [hU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 0 (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (a' := fun t x ↦ B'.PMU M t x 1 - B'.PMU 1 t x 1) (by funext x; simp only [hU])
      (Evolution.raw_piece_congr_aux_presGradCoeff 1 (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
  have hstretchV := Evolution.raw_piece_congr_aux_smulFun
    (a := fun t x ↦ -(B.PMU M t x 1 * B.PMinvR M t x) - B.mu t * (B.PMrcOverR M t x - 1))
    (a' := fun t x ↦ -(B'.PMU M t x 1 * B'.PMinvR M t x) - B'.mu t * (B'.PMrcOverR M t x - 1))
    (by funext x; simp only [hU, hinvR, hmu, hrcR]) (Evolution.raw_piece_congr_aux_omToTrig hj.2)
  obtain ⟨hjet, hcurv, henv⟩ := layer_causal_congr_aux_torque R R' N j hj.1 hX hkC hkap
  have hgzN := Evolution.raw_piece_congr_aux_smulFun (a := fun t _ ↦ -B.gz t)
      (a' := fun t _ ↦ -B'.gz t)
    (by funext _; simp only [hgz]) hj.1
  have hgzTay := Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -(B.PMgz M t x - B.gz t))
    (a' := fun t x ↦ -(B'.PMgz M t x - B'.gz t)) (by funext x; simp only [hgzT, hgz]) hj.1
  have hbil := Evolution.raw_piece_congr_aux_Ppos
    (Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMinvR3 M t x)
      (a' := fun t x ↦ -B'.PMinvR3 M t x)
      (by funext x; simp only [hinvR3])
      (Evolution.raw_piece_congr_aux_presGrad hX N 0
        (Evolution.raw_piece_congr_aux_mul hj.1 (Evolution.raw_piece_congr_aux_add hsj1.1 hsj.1))))
  have hotrig :=
    Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add
    (Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_add (Evolution.raw_piece_congr_aux_add
      hoquad hostretch) hHline) hadvTay) hotra) hstretchV) hjet) hcurv) henv) hgzN) hgzTay) hbil
  have hom := Evolution.raw_piece_congr_aux_trigToOm hotrig
  exact ⟨hth, hom⟩

/-- Backgrounds that agree at time `s` have the same derived node quantities and Taylor polynomials
at `s`. -/
theorem layer_causal_congr_aux_data {κ : ℝ} {M : ℕ} {g : RingGeom} {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') {t : ℝ}
    (hB : BgAgreeRing B B' t) (hR : KinAgreeRing R R' t) (ht : B.tIn ≤ t) (N : ℝ) :
    B.nu κ N = B'.nu κ N ∧ B.sigma κ = B'.sigma κ ∧ ∀ s ∈ Icc B.tIn t,
      R.X s = R'.X s ∧ R.xi N s = R'.xi N s ∧ B.xc s = B'.xc s ∧ B.G s = B'.G s ∧ B.H s = B'.H s ∧
      B.OmC s = B'.OmC s ∧ B.rc s = B'.rc s ∧ B.mu s = B'.mu s ∧ B.kappaC s = B'.kappaC s ∧
      B.gz s = B'.gz s ∧
      (∀ k : ℕ, B.PMTh k s = B'.PMTh k s) ∧ (∀ k : ℕ, B.PMU k s = B'.PMU k s) ∧
      (∀ k : ℕ, B.PMOm k s = B'.PMOm k s) ∧
      (∀ k : ℕ, B.PMinvR k s = B'.PMinvR k s) ∧ (∀ k : ℕ, B.PMOmOverR k s = B'.PMOmOverR k s) ∧
      (∀ k : ℕ, B.PMrcOverR k s = B'.PMrcOverR k s) ∧ (∀ k : ℕ, B.PMkappa k s = B'.PMkappa k s) ∧
      (∀ k : ℕ, B.PMgz k s = B'.PMgz k s) ∧ (∀ k : ℕ, B.PMinvR3 k s = B'.PMinvR3 k s) := by
  obtain ⟨htIn, -, -, hf⟩ := hB
  have hG : ∀ s ∈ Icc B.tIn t, B.G s = B'.G s := fun s hs ↦ by
    simp only [Layer.Background.G, (hf s hs).1]
  have hrc : ∀ s ∈ Icc B.tIn t, B.rc s = B'.rc s := fun s hs ↦ by
    simp only [NodeBackground.rc, RingGeom.rc, (hf s hs).2.2.2.1]
  have hrad : ∀ s ∈ Icc B.tIn t, B.rad s = B'.rad s := fun s hs ↦ by
    funext x; simp only [NodeBackground.rad, (hf s hs).2.2.2.1]
  have hA : B.Aflat = B'.Aflat := by
    simp only [Layer.Background.Aflat]
    rw [show B'.toBackground.tIn = B.toBackground.tIn from htIn.symm]
    exact congrArg _ (hG B.tIn ⟨le_rfl, ht⟩)
  refine ⟨by simp only [Layer.Background.nu, hA],
      by simp only [Layer.Background.sigma, hA], fun s hs ↦ ?_⟩
  obtain ⟨hTh, hU, hOm, hxc, hvel⟩ := hf s hs
  refine ⟨?_, ?_, hxc, hG s hs, ?_, ?_, hrc s hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x; simp only [NodeRecipeKin.X, (hR.1 s hs).1]
  · simp only [NodeRecipeKin.xi, NodeRecipeKin.xiN, Layer.xiN, (hR.1 s hs).1]
  · simp only [NodeBackground.H, hOm]
  · simp only [NodeBackground.OmC, hOm]
  · simp only [NodeBackground.mu, RingGeom.mu, RingGeom.rc, hxc, hvel]
  · simp only [NodeBackground.kappaC, NodeBackground.GamC, hTh, hrc s hs]
  · simp only [NodeBackground.gz, hG s hs, hrc s hs]
  · intro k; simp only [Layer.Background.PMTh, hTh]
  · intro k; funext x; simp only [Layer.Background.PMU, hU]
  · intro k; simp only [Layer.Background.PMOm, hOm]
  · intro k; simp only [NodeBackground.PMinvR, hrad s hs]
  · intro k; simp only [NodeBackground.PMOmOverR, hOm, hrad s hs]
  · intro k; simp only [NodeBackground.PMrcOverR, hrc s hs, hrad s hs]
  · intro k
    have hk : B.kappaEffN s = B'.kappaEffN s := by
      funext x; simp only [NodeBackground.kappaEffN, hTh, hrad s hs]
    simp only [NodeBackground.PMkappa, hk]
  · intro k
    have hk : B.gzField s = B'.gzField s := by
      funext x; simp only [NodeBackground.gzField, hTh, hrad s hs]
    simp only [NodeBackground.PMgz, hk]
  · intro k; simp only [NodeBackground.PMinvR3, hrad s hs]

/-- The piece family at time `t'` depends only on the background and recipe up to `t'`. -/
private theorem layer_causal_congr_aux_fam (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B B' : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (R' : NodeRecipeKin κ p.M B') (Nprev t : ℝ)
    (hB : BgAgreeRing B B' t) (hR : KinAgreeRing R R' t) (ht : B.tIn ≤ t) :
    ∀ (j i : ℕ), ∀ t' ∈ Icc B.tIn t,
      ((pieceFam Pr p R Nprev j i).th.L = (pieceFam Pr p R' Nprev j i).th.L ∧
          ∀ (l : ℕ) (q : Fin 2), (pieceFam Pr p R Nprev j i).th.g l q t' =
            (pieceFam Pr p R' Nprev j i).th.g l q t') ∧
        ((pieceFam Pr p R Nprev j i).om.L = (pieceFam Pr p R' Nprev j i).om.L ∧
          ∀ (l : ℕ) (q : Fin 2), (pieceFam Pr p R Nprev j i).om.g l q t' =
            (pieceFam Pr p R' Nprev j i).om.g l q t') := by
  obtain ⟨hν, -, hdat⟩ := layer_causal_congr_aux_data R R' hB hR ht p.N
  have htIn : B.tIn = B'.tIn := hB.1
  intro j
  induction j with
  | zero =>
    intro i t' _
    exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩
  | succ j ih =>
    intro i t' ht'
    by_cases hi : i ≤ j
    · have e : pieceFam Pr p R Nprev (j + 1) i = pieceFam Pr p R Nprev j i := by
        simp only [pieceFam, hi, ite_true]
      have e' : pieceFam Pr p R' Nprev (j + 1) i = pieceFam Pr p R' Nprev j i := by
        simp only [pieceFam, hi, ite_true]
      rw [e, e']
      exact ih i t' ht'
    by_cases hi2 : i = j + 1
    · by_cases hj0 : j = 0
      · have e : pieceFam Pr p R Nprev (j + 1) i = mainPiece Pr p R Nprev := by
          simp only [pieceFam, hi2, hj0, ite_true]; simp
        have e' : pieceFam Pr p R' Nprev (j + 1) i = mainPiece Pr p R' Nprev := by
          simp only [pieceFam, hi2, hj0, ite_true]; simp
        rw [e, e']
        have htin : B.tIn ∈ Icc B.tIn t := ⟨le_rfl, ht⟩
        exact layer_causal_congr_aux_mainPiece Pr p R R' Nprev htIn (hR.2 t' ht' B.tIn htin).2
          (hR.2 B.tIn htin t' ht').1 hν
      · have e : pieceFam Pr p R Nprev (j + 1) i =
            Def46r.nextPiece B R p.N (pieceFam Pr p R Nprev j) j := by
          simp only [pieceFam, hi2, hj0, ite_true, ite_false]; simp
        have e' : pieceFam Pr p R' Nprev (j + 1) i =
            Def46r.nextPiece B' R' p.N (pieceFam Pr p R' Nprev j) j := by
          simp only [pieceFam, hi2, hj0, ite_true, ite_false]; simp
        rw [e, e']
        refine layer_causal_congr_aux_duhamel R R' p.N htIn ht'.1 (fun s hs ↦ ?_)
          (fun s hs ↦ (hR.2 t' ht' s ⟨hs.1, hs.2.trans ht'.2⟩).2)
          (fun s hs ↦ (hR.2 s ⟨hs.1, hs.2.trans ht'.2⟩ t' ht').1) hν
        have hs' : s ∈ Icc B.tIn t := ⟨hs.1, hs.2.trans ht'.2⟩
        obtain ⟨hX, hxi, hxc, hG, hH, hOmC, hrc, hmu, hkC, hgz, hTh, hU, hOm, hinvR, hOmR,
            hrcR, hkap, hgzT, hinvR3⟩ :=
          hdat s hs'
        have hF := layer_causal_congr_aux_Ft R R' p.N j (fun i' _ ↦ ih i' s hs') hX hxi hxc hG hH
            hOmC hrc hmu hkC hgz
          hTh hU hOm hinvR hOmR hrcR hkap hgzT hinvR3
        exact ⟨Evolution.raw_piece_congr_aux_neg hF.1, Evolution.raw_piece_congr_aux_neg hF.2⟩
    · have e : pieceFam Pr p R Nprev (j + 1) i = Layer.Pres2.zero := by
        simp only [pieceFam, hi, hi2, ite_false]
      have e' : pieceFam Pr p R' Nprev (j + 1) i = Layer.Pres2.zero := by
        simp only [pieceFam, hi, hi2, ite_false]
      rw [e, e']
      exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- The realized swirl of a presentation at time `t` depends only on the phase and the swirl
envelopes at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_realTh {X X' : ℝ → R2 → ℝ} {t : ℝ}
    (hX : X t = X' t) (N : ℝ)
    {P P' : Layer.Pres2}
    (h : (P.th.L = P'.th.L ∧ ∀ (l : ℕ) (s : Fin 2), P.th.g l s t = P'.th.g l s t)) :
    Layer.Pres2.realTh X N P t = Layer.Pres2.realTh X' N P' t := by
  obtain ⟨hL, hg⟩ := h
  funext x
  simp only [Layer.Pres2.realTh, Layer.Pres2.phase, hL, hg, hX]

/-- The realized vorticity of a presentation at time `t` depends only on the phase and the vorticity
envelopes at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_realOm {X X' : ℝ → R2 → ℝ} {t : ℝ}
    (hX : X t = X' t) (N : ℝ)
    {P P' : Layer.Pres2}
    (h : (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = P'.om.g l s t)) :
    Layer.Pres2.realOm X N P t = Layer.Pres2.realOm X' N P' t := by
  obtain ⟨hL, hg⟩ := h
  funext x
  simp only [Layer.Pres2.realOm, Layer.Pres2.phase, hL, hg, hX]

/-- The zero-mode part at time `t` depends only on the envelopes at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_P0 {P P' : Analysis.Pres} {t : ℝ}
    (h : (P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t)) :
    Analysis.Pres.P0 P t = Analysis.Pres.P0 P' t := h.2 0 1

/-- The exact velocity of a piece at time `t` depends only on the node, the phase and the vorticity
envelopes at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_vEx {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B B' : NodeBackground g}
    (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ) {t : ℝ}
    (hxc : B.xc t = B'.xc t) (hX : R.X t = R'.X t) {P P' : Layer.Pres2}
    (h : (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = P'.om.g l s t)) :
    Def46r.vEx B Kop R N P t = Def46r.vEx B' Kop R' N P' t := by
  unfold Def46r.vEx
  rw [layer_causal_congr_s_pot_8_aux_realOm hX N h, hxc]

/-- The model velocity field at time `t` depends only on the node, the phase and the envelopes at
`t`. -/
private theorem layer_causal_congr_s_pot_8_aux_vMfun {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ) {t : ℝ}
    (hxc : B.xc t = B'.xc t) (hX : R.X t = R'.X t) {P P' : Analysis.Pres}
    (h : (P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t)) :
    Def46r.vMfun B R N P t = Def46r.vMfun B' R' N P' t := by
  obtain ⟨hL, hg⟩ := h
  funext x
  simp only [Def46r.vMfun, hL, hg, hX, hxc]

/-- The model velocity of a piece at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_vMf {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ) {t : ℝ}
    (hxc : B.xc t = B'.xc t) (hX : R.X t = R'.X t) {P P' : Layer.Pres2}
    (h : (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = P'.om.g l s t)) :
    Def46r.vMf B R N P t = Def46r.vMf B' R' N P' t :=
  layer_causal_congr_s_pot_8_aux_vMfun R R' N hxc hX h

/-- The transport remainder at time `t` depends only on the phase and the velocity Taylor polynomial
at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_RX {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B B' : NodeBackground g}
    (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') {t : ℝ}
    (hX : R.X t = R'.X t) (hPMU : B.PMU M t = B'.PMU M t) : R.RX t = R'.RX t := by
  funext x
  simp only [NodeRecipeKin.RX, hX, hPMU]

/-- The good swirl force at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_FgG {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B B' : NodeBackground g}
    (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ)
    {Z Z' : ℕ → Layer.Pres2} (j : ℕ) {t : ℝ}
    (hZ : ∀ i, ((Z i).th.L = (Z' i).th.L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).om.g l s t = (Z' i).om.g l s t))
    (hS : ∀ n, ((sumTo Z n).th.L = (sumTo Z' n).th.L ∧ ∀ (l : ℕ) (s : Fin 2),
      (sumTo Z n).th.g l s t = (sumTo Z' n).th.g l s t) ∧
      ((sumTo Z n).om.L = (sumTo Z' n).om.L ∧ ∀ (l : ℕ) (s : Fin 2),
        (sumTo Z n).om.g l s t = (sumTo Z' n).om.g l s t))
    (hQ : ((Def46r.quadG B R N Z j).L = (Def46r.quadG B' R' N Z' j).L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Def46r.quadG B R N Z j).g l s t = (Def46r.quadG B' R' N Z' j).g l s t))
    (hxc : B.xc t = B'.xc t) (hX : R.X t = R'.X t) (hTh : B.Th t = B'.Th t) (hU : B.U t = B'.U t)
    (hPMTh : B.PMTh M t = B'.PMTh M t) (hPMU : B.PMU M t = B'.PMU M t) :
    Def46r.FgG B Kop R N Z j t = Def46r.FgG B' Kop R' N Z' j t := by
  have hvE : ∀ {P P' : Layer.Pres2},
      (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = P'.om.g l s t) →
      Def46r.vEx B Kop R N P t = Def46r.vEx B' Kop R' N P' t :=
    fun h ↦ layer_causal_congr_s_pot_8_aux_vEx Kop R R' N hxc hX h
  have hvM : ∀ {P P' : Layer.Pres2},
      (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = P'.om.g l s t) →
      Def46r.vMf B R N P t = Def46r.vMf B' R' N P' t :=
    fun h ↦ layer_causal_congr_s_pot_8_aux_vMf R R' N hxc hX h
  have hTZ : ∀ i, Layer.Pres2.realTh R.X N (Z i) t = Layer.Pres2.realTh R'.X N (Z' i) t :=
    fun i ↦ layer_causal_congr_s_pot_8_aux_realTh hX N (hZ i).1
  have hTS : ∀ n, Layer.Pres2.realTh R.X N (sumTo Z n) t =
      Layer.Pres2.realTh R'.X N (sumTo Z' n) t :=
    fun n ↦ layer_causal_congr_s_pot_8_aux_realTh hX N (hS n).1
  have hRX := layer_causal_congr_s_pot_8_aux_RX R R' hX hPMU
  funext x
  simp only [Def46r.FgG, Def46r.FgG_quad, Def46r.FgG_leakSelf, Def46r.FgG_leakOlder,
      Def46r.FgG_brace,
    Def46r.FgG_transport, Def46r.FgG_RX]
  rw [layer_causal_congr_s_pot_8_aux_P0 hQ, hvE (hZ j).2, hvM (hZ j).2, hTS j, hvE (hS (j - 1)).2,
      hvM (hS (j - 1)).2,
    hTZ j, hTh, hPMTh, hU, hPMU, hRX, (hZ j).1.1]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(hZ j).1.2 l q]
  simp only [Layer.Pres2.phase, hX]

/-- The good vorticity force at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_FgO {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B B' : NodeBackground g}
    (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (R' : NodeRecipeKin κ M B') (N : ℝ)
    {Z Z' : ℕ → Layer.Pres2} (j : ℕ) {t : ℝ}
    (hZ : ∀ i, ((Z i).th.L = (Z' i).th.L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).om.g l s t = (Z' i).om.g l s t))
    (hS : ∀ n, ((sumTo Z n).th.L = (sumTo Z' n).th.L ∧ ∀ (l : ℕ) (s : Fin 2),
      (sumTo Z n).th.g l s t = (sumTo Z' n).th.g l s t) ∧
      ((sumTo Z n).om.L = (sumTo Z' n).om.L ∧ ∀ (l : ℕ) (s : Fin 2),
        (sumTo Z n).om.g l s t = (sumTo Z' n).om.g l s t))
    (hQ : ((Def46r.quadO B R N Z j).L = (Def46r.quadO B' R' N Z' j).L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Def46r.quadO B R N Z j).g l s t = (Def46r.quadO B' R' N Z' j).g l s t))
    (hSQ : ((Def46r.stretchQuadO B R N Z j).L = (Def46r.stretchQuadO B' R' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Def46r.stretchQuadO B R N Z j).g l s t =
      (Def46r.stretchQuadO B' R' N Z' j).g l s t))
    (hBil : ((Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
      (Layer.presGrad R.X N 0 (Analysis.Pres.mul (Z j).th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))).L =
      (Analysis.Pres.smulFun (fun t x ↦ -B'.PMinvR3 M t x)
        (Layer.presGrad R'.X N 0 (Analysis.Pres.mul (Z' j).th
          (Analysis.Pres.add (sumTo Z' (j - 1)).th (sumTo Z' j).th)))).L ∧
      ∀ (l : ℕ) (s : Fin 2),
      (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
        (Layer.presGrad R.X N 0 (Analysis.Pres.mul (Z j).th
          (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))).g l s t =
      (Analysis.Pres.smulFun (fun t x ↦ -B'.PMinvR3 M t x)
        (Layer.presGrad R'.X N 0 (Analysis.Pres.mul (Z' j).th
          (Analysis.Pres.add (sumTo Z' (j - 1)).th (sumTo Z' j).th)))).g l s t))
    (hxc : B.xc t = B'.xc t) (hX : R.X t = R'.X t) (hU : B.U t = B'.U t)
    (hOm : B.Om t = B'.Om t) (hPMU : B.PMU M t = B'.PMU M t) (hPMOm : B.PMOm M t = B'.PMOm M t)
    (hrad : B.rad t = B'.rad t) (hmu : B.mu t = B'.mu t) (hrc : B.rc t = B'.rc t)
    (hPMOmOverR : B.PMOmOverR M t = B'.PMOmOverR M t) (hPMinvR : B.PMinvR M t = B'.PMinvR M t)
    (hPMrcOverR : B.PMrcOverR M t = B'.PMrcOverR M t) (hPMinvR3 : B.PMinvR3 M t = B'.PMinvR3 M t)
    (hkap : B.kappaEffN t = B'.kappaEffN t) (hPMkap : B.PMkappa M t = B'.PMkappa M t)
    (hgz : B.gzField t = B'.gzField t) (hPMgz : B.PMgz M t = B'.PMgz M t) :
    Def46r.FgO B Kop R N Z j t = Def46r.FgO B' Kop R' N Z' j t := by
  have hvE : ∀ {P P' : Layer.Pres2},
      (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = P'.om.g l s t) →
      Def46r.vEx B Kop R N P t = Def46r.vEx B' Kop R' N P' t :=
    fun h ↦ layer_causal_congr_s_pot_8_aux_vEx Kop R R' N hxc hX h
  have hvM : ∀ {P P' : Layer.Pres2},
      (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = P'.om.g l s t) →
      Def46r.vMf B R N P t = Def46r.vMf B' R' N P' t :=
    fun h ↦ layer_causal_congr_s_pot_8_aux_vMf R R' N hxc hX h
  have hTZ : ∀ i, Layer.Pres2.realTh R.X N (Z i) t = Layer.Pres2.realTh R'.X N (Z' i) t :=
    fun i ↦ layer_causal_congr_s_pot_8_aux_realTh hX N (hZ i).1
  have hTS : ∀ n, Layer.Pres2.realTh R.X N (sumTo Z n) t =
      Layer.Pres2.realTh R'.X N (sumTo Z' n) t :=
    fun n ↦ layer_causal_congr_s_pot_8_aux_realTh hX N (hS n).1
  have hOZ : ∀ i, Layer.Pres2.realOm R.X N (Z i) t = Layer.Pres2.realOm R'.X N (Z' i) t :=
    fun i ↦ layer_causal_congr_s_pot_8_aux_realOm hX N (hZ i).2
  have hOS : ∀ n, Layer.Pres2.realOm R.X N (sumTo Z n) t =
      Layer.Pres2.realOm R'.X N (sumTo Z' n) t :=
    fun n ↦ layer_causal_congr_s_pot_8_aux_realOm hX N (hS n).2
  have hRX := layer_causal_congr_s_pot_8_aux_RX R R' hX hPMU
  funext x
  simp only [Def46r.FgO, Def46r.FgO_quad, Def46r.FgO_bilinearZero, Def46r.FgO_leakSelf,
      Def46r.FgO_leakOlder,
    Def46r.FgO_brace, Def46r.FgO_transport, Def46r.FgO_torqueRem,
      Def46r.FgO_stretchRem, Def46r.FgO_RX]
  rw [layer_causal_congr_s_pot_8_aux_P0 hQ, layer_causal_congr_s_pot_8_aux_P0 hSQ,
      layer_causal_congr_s_pot_8_aux_P0 hBil,
    hvE (hZ j).2, hvM (hZ j).2, hOS j, hvE (hS (j - 1)).2, hvM (hS (j - 1)).2, hOZ j, hTZ j,
      hTS j, hTS (j - 1),
    hOm, hPMOm, hrad, hPMOmOverR, hU, hPMU, hPMinvR, hmu, hrc, hPMrcOverR, hkap, hPMkap, hgz,
      hPMgz, hPMinvR3, hRX,
    (hZ j).2.1]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(hZ j).2.2 l q]
  simp only [Layer.Pres2.phase, hX]

/-- The good swirl force of piece `j` at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_FgoodG {g : RingGeom} {κ : ℝ} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {B B' : NodeBackground g} (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ p.M B)
    (R' : NodeRecipeKin κ p.M B')
    (Nprev : ℝ) (j : ℕ) {t : ℝ}
    (hIns : ((insertionForce Pr p R Nprev).th.L = (insertionForce Pr p R' Nprev).th.L ∧
      ∀ (l : ℕ) (s : Fin 2), (insertionForce Pr p R Nprev).th.g l s t =
      (insertionForce Pr p R' Nprev).th.g l s t))
    (hfam : ∀ i, ((pieceFam Pr p R Nprev j i).th.L = (pieceFam Pr p R' Nprev j i).th.L ∧
      ∀ (l : ℕ) (s : Fin 2), (pieceFam Pr p R Nprev j i).th.g l s t =
      (pieceFam Pr p R' Nprev j i).th.g l s t) ∧
      ((pieceFam Pr p R Nprev j i).om.L = (pieceFam Pr p R' Nprev j i).om.L ∧ ∀ (l : ℕ) (s : Fin 2),
        (pieceFam Pr p R Nprev j i).om.g l s t = (pieceFam Pr p R' Nprev j i).om.g l s t))
    (hQ : ((Def46r.quadG B R p.N (pieceFam Pr p R Nprev j) j).L =
      (Def46r.quadG B' R' p.N (pieceFam Pr p R' Nprev j) j).L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Def46r.quadG B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      (Def46r.quadG B' R' p.N (pieceFam Pr p R' Nprev j) j).g l s t))
    (hxc : B.xc t = B'.xc t) (hX : R.X t = R'.X t) (hTh : B.Th t = B'.Th t) (hU : B.U t = B'.U t)
    (hPMTh : B.PMTh p.M t = B'.PMTh p.M t) (hPMU : B.PMU p.M t = B'.PMU p.M t) :
    FgoodG Kop Pr p R Nprev j t = FgoodG Kop Pr p R' Nprev j t := by
  funext x
  by_cases hj : j = 0
  · simp only [FgoodG, hj, ite_true]
    rw [layer_causal_congr_s_pot_8_aux_realTh hX p.N hIns]
  · simp only [FgoodG, hj, ite_false]
    rw [layer_causal_congr_s_pot_8_aux_FgG Kop R R' p.N j hfam
        (fun n ↦ Evolution.raw_piece_congr_aux_sumTo n fun i _ _ ↦ hfam i) hQ
      hxc hX hTh hU hPMTh hPMU]

/-- The good vorticity force of piece `j` at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_FgoodO {g : RingGeom} {κ : ℝ} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {B B' : NodeBackground g} (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ p.M B)
    (R' : NodeRecipeKin κ p.M B')
    (Nprev : ℝ) (j : ℕ) {t : ℝ}
    (hIns : ((insertionForce Pr p R Nprev).om.L = (insertionForce Pr p R' Nprev).om.L ∧
      ∀ (l : ℕ) (s : Fin 2), (insertionForce Pr p R Nprev).om.g l s t =
      (insertionForce Pr p R' Nprev).om.g l s t))
    (hfam : ∀ i, ((pieceFam Pr p R Nprev j i).th.L = (pieceFam Pr p R' Nprev j i).th.L ∧
      ∀ (l : ℕ) (s : Fin 2), (pieceFam Pr p R Nprev j i).th.g l s t =
      (pieceFam Pr p R' Nprev j i).th.g l s t) ∧
      ((pieceFam Pr p R Nprev j i).om.L = (pieceFam Pr p R' Nprev j i).om.L ∧ ∀ (l : ℕ) (s : Fin 2),
        (pieceFam Pr p R Nprev j i).om.g l s t = (pieceFam Pr p R' Nprev j i).om.g l s t))
    (hQ : ((Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j).L =
      (Def46r.quadO B' R' p.N (pieceFam Pr p R' Nprev j) j).L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      (Def46r.quadO B' R' p.N (pieceFam Pr p R' Nprev j) j).g l s t))
    (hSQ : ((Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev j) j).L =
      (Def46r.stretchQuadO B' R' p.N (pieceFam Pr p R' Nprev j) j).L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      (Def46r.stretchQuadO B' R' p.N (pieceFam Pr p R' Nprev j) j).g l s t))
    (hBil : ((Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 p.M t x)
      (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul (pieceFam Pr p R Nprev j j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)))).L =
      (Analysis.Pres.smulFun (fun t x ↦ -B'.PMinvR3 p.M t x)
        (Layer.presGrad R'.X p.N 0 (Analysis.Pres.mul (pieceFam Pr p R' Nprev j j).th
          (Analysis.Pres.add (sumTo (pieceFam Pr p R' Nprev j) (j - 1)).th
            (sumTo (pieceFam Pr p R' Nprev j) j).th)))).L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 p.M t x)
        (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul (pieceFam Pr p R Nprev j j).th
          (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
            (sumTo (pieceFam Pr p R Nprev j) j).th)))).g l s t =
      (Analysis.Pres.smulFun (fun t x ↦ -B'.PMinvR3 p.M t x)
        (Layer.presGrad R'.X p.N 0 (Analysis.Pres.mul (pieceFam Pr p R' Nprev j j).th
          (Analysis.Pres.add (sumTo (pieceFam Pr p R' Nprev j) (j - 1)).th
            (sumTo (pieceFam Pr p R' Nprev j) j).th)))).g l s t))
    (hxc : B.xc t = B'.xc t) (hX : R.X t = R'.X t) (hU : B.U t = B'.U t)
    (hOm : B.Om t = B'.Om t) (hPMU : B.PMU p.M t = B'.PMU p.M t)
    (hPMOm : B.PMOm p.M t = B'.PMOm p.M t)
    (hrad : B.rad t = B'.rad t) (hmu : B.mu t = B'.mu t) (hrc : B.rc t = B'.rc t)
    (hPMOmOverR : B.PMOmOverR p.M t = B'.PMOmOverR p.M t)
    (hPMinvR : B.PMinvR p.M t = B'.PMinvR p.M t)
    (hPMrcOverR : B.PMrcOverR p.M t = B'.PMrcOverR p.M t)
    (hPMinvR3 : B.PMinvR3 p.M t = B'.PMinvR3 p.M t)
    (hkap : B.kappaEffN t = B'.kappaEffN t) (hPMkap : B.PMkappa p.M t = B'.PMkappa p.M t)
    (hgz : B.gzField t = B'.gzField t) (hPMgz : B.PMgz p.M t = B'.PMgz p.M t) :
    FgoodO Kop Pr p R Nprev j t = FgoodO Kop Pr p R' Nprev j t := by
  funext x
  by_cases hj : j = 0
  · simp only [FgoodO, hj, ite_true]
    rw [layer_causal_congr_s_pot_8_aux_realOm hX p.N hIns]
  · simp only [FgoodO, hj, ite_false]
    rw [layer_causal_congr_s_pot_8_aux_FgO Kop R R' p.N j hfam
        (fun n ↦ Evolution.raw_piece_congr_aux_sumTo n fun i _ _ ↦ hfam i) hQ hSQ hBil
      hxc hX hU hOm hPMU hPMOm hrad hmu hrc hPMOmOverR hPMinvR hPMrcOverR hPMinvR3 hkap
        hPMkap hgz hPMgz]

/-- The swirl force through level `j₀` at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_forceGamThrough {g : RingGeom} {κ : ℝ}
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {B B' : NodeBackground g} (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ p.M B)
    (R' : NodeRecipeKin κ p.M B')
    (Nprev : ℝ) (j₀ : ℕ) {t : ℝ} (hX : R.X t = R'.X t)
    (hF : ∀ j, FgoodG Kop Pr p R Nprev j t = FgoodG Kop Pr p R' Nprev j t)
    (hFt : ((Ftilde Pr p R Nprev j₀).th.L = (Ftilde Pr p R' Nprev j₀).th.L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Ftilde Pr p R Nprev j₀).th.g l s t = (Ftilde Pr p R' Nprev j₀).th.g l s t)) :
    forceGamThrough Kop Pr p R Nprev j₀ t = forceGamThrough Kop Pr p R' Nprev j₀ t := by
  funext x
  unfold forceGamThrough
  rw [layer_causal_congr_s_pot_8_aux_realTh hX p.N hFt]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hF j]

/-- The vorticity force through level `j₀` at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_forceOmThrough {g : RingGeom} {κ : ℝ}
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {B B' : NodeBackground g} (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ p.M B)
    (R' : NodeRecipeKin κ p.M B')
    (Nprev : ℝ) (j₀ : ℕ) {t : ℝ} (hX : R.X t = R'.X t)
    (hF : ∀ j, FgoodO Kop Pr p R Nprev j t = FgoodO Kop Pr p R' Nprev j t)
    (hFt : ((Ftilde Pr p R Nprev j₀).om.L = (Ftilde Pr p R' Nprev j₀).om.L ∧ ∀ (l : ℕ) (s : Fin 2),
      (Ftilde Pr p R Nprev j₀).om.g l s t = (Ftilde Pr p R' Nprev j₀).om.g l s t)) :
    forceOmThrough Kop Pr p R Nprev j₀ t = forceOmThrough Kop Pr p R' Nprev j₀ t := by
  funext x
  unfold forceOmThrough
  rw [layer_causal_congr_s_pot_8_aux_realOm hX p.N hFt]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hF j]

/-- The swirl layer force at time `t` depends only on the data at `t`. -/
private theorem layer_causal_congr_s_pot_8_aux_FlayerGam {g : RingGeom} {κ : ℝ}
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {B B' : NodeBackground g} (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ p.M B)
    (R' : NodeRecipeKin κ p.M B')
    (Nprev : ℝ) (χ₀ : R2 → ℝ) {t : ℝ}
    (hforce : forceGamThrough Kop Pr p R Nprev p.M t = forceGamThrough Kop Pr p R' Nprev p.M t)
    (hc : corrCoeffN Pr p R Nprev t = corrCoeffN Pr p R' Nprev t)
    (hG : gamLayer Pr p R Nprev t = gamLayer Pr p R' Nprev t)
    (hxc : B.xc t = B'.xc t) (hTh : B.Th t = B'.Th t) :
    FlayerGam Kop Pr p R Nprev χ₀ t = FlayerGam Kop Pr p R' Nprev χ₀ t := by
  funext x
  simp only [FlayerGam, corrResGam, corrVelR, hforce, hc, hG, hxc, hTh]

/-- The layer fields and forces at time `t'` agree for backgrounds and recipes that agree up to
`t'`. -/
private theorem layer_causal_congr_aux_fields (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B B' : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (R' : NodeRecipeKin κ p.M B') (Nprev : ℝ)
    (χ₀ : R2 → ℝ) (t : ℝ) (hB : BgAgreeRing B B' t) (hR : KinAgreeRing R R' t) (ht : B.tIn ≤ t) :
    ∀ t' ∈ Icc B.tIn t,
      gamLayer Pr p R Nprev t' = gamLayer Pr p R' Nprev t' ∧
      omegaPiecesR Pr p R Nprev t' = omegaPiecesR Pr p R' Nprev t' ∧
      corrCoeffN Pr p R Nprev t' = corrCoeffN Pr p R' Nprev t' ∧
      omegaLayerR Pr p R Nprev χ₀ t' = omegaLayerR Pr p R' Nprev χ₀ t' ∧
      vLayer Kop Pr p R Nprev χ₀ t' = vLayer Kop Pr p R' Nprev χ₀ t' ∧
      FlayerGam Kop Pr p R Nprev χ₀ t' = FlayerGam Kop Pr p R' Nprev χ₀ t' ∧
      forceOmThrough Kop Pr p R Nprev p.M t' = forceOmThrough Kop Pr p R' Nprev p.M t' := by
  intro t' ht'
  obtain ⟨hν, _, hdat⟩ := layer_causal_congr_aux_data R R' hB hR ht p.N
  obtain ⟨hX, hxi, hxc, hG, hH, hOmC, hrc, hmu, hkC, hgz, hTh, hU, hOm, hinvR, hOmR,
      hrcR, hkap, hgzT, hinvR3⟩ := hdat t' ht'
  have hfam := fun j i ↦ layer_causal_congr_aux_fam Pr p R R' Nprev t hB hR ht j i t' ht'
  have hThf : B.Th t' = B'.Th t' := (hB.2.2.2 t' ht').1
  have hUf : B.U t' = B'.U t' := (hB.2.2.2 t' ht').2.1
  have hOmf : B.Om t' = B'.Om t' := (hB.2.2.2 t' ht').2.2.1
  have hrad : B.rad t' = B'.rad t' := by funext x; simp only [NodeBackground.rad, hxc]
  have hkapE : B.kappaEffN t' = B'.kappaEffN t' := by
    funext x; simp only [NodeBackground.kappaEffN, hThf, hrad]
  have hgzE : B.gzField t' = B'.gzField t' := by
    funext x; simp only [NodeBackground.gzField, hThf, hrad]
  have hgam : gamLayer Pr p R Nprev t' = gamLayer Pr p R' Nprev t' := by
    funext x
    unfold gamLayer gamUpTo
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrFun (layer_causal_congr_s_pot_8_aux_realTh hX p.N (hfam (j + 1) (j + 1)).1) x
  have homP : omegaPiecesR Pr p R Nprev t' = omegaPiecesR Pr p R' Nprev t' := by
    funext x
    unfold omegaPiecesR omUpTo
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrFun (layer_causal_congr_s_pot_8_aux_realOm hX p.N (hfam (j + 1) (j + 1)).2) x
  have hcorr : corrCoeffN Pr p R Nprev t' = corrCoeffN Pr p R' Nprev t' := by
    unfold corrCoeffN corrCoeffR; rw [homP]
  have homL : omegaLayerR Pr p R Nprev χ₀ t' = omegaLayerR Pr p R' Nprev χ₀ t' := by
    funext x
    unfold omegaLayerR omegaCorrected corrCoeffR; rw [homP]
  have hv : vLayer Kop Pr p R Nprev χ₀ t' = vLayer Kop Pr p R' Nprev χ₀ t' := by
    unfold vLayer; rw [homL, hxc]
  have hIns : ((insertionForce Pr p R Nprev).th.L = (insertionForce Pr p R' Nprev).th.L ∧
      ∀ (l : ℕ) (s : Fin 2), (insertionForce Pr p R Nprev).th.g l s t' =
        (insertionForce Pr p R' Nprev).th.g l s t') ∧
      ((insertionForce Pr p R Nprev).om.L = (insertionForce Pr p R' Nprev).om.L ∧
      ∀ (l : ℕ) (s : Fin 2), (insertionForce Pr p R Nprev).om.g l s t' =
        (insertionForce Pr p R' Nprev).om.g l s t') := by
    have htIn : B.tIn = B'.tIn := hB.1
    have htin : B.tIn ∈ Icc B.tIn t := ⟨le_rfl, ht⟩
    have hrampD : rampDeriv Pr B Nprev t' = rampDeriv Pr B' Nprev t' := by
      simp only [rampDeriv, BoussinesqBlowup.Layer.rampDeriv, htIn]
    have hsol := layer_causal_congr_aux_solOp R R' p.N (s := B.tIn) (t' := t') (P := seedMode Pr p)
      (P' := seedMode Pr p) ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩ (hR.2 t' ht' B.tIn htin).2
      (hR.2 B.tIn htin t' ht').1 hν
    refine ⟨⟨rfl, fun l q ↦ ?_⟩, ⟨rfl, fun l q ↦ ?_⟩⟩
    · funext x
      change rampDeriv Pr B Nprev t' * (solOp R p.N B.tIn (seedMode Pr p)).th.g l q t' x =
        rampDeriv Pr B' Nprev t' * (solOp R' p.N B'.tIn (seedMode Pr p)).th.g l q t' x
      rw [hrampD, ← htIn, hsol.1.2 l q]
    · funext x
      change rampDeriv Pr B Nprev t' * (solOp R p.N B.tIn (seedMode Pr p)).om.g l q t' x =
        rampDeriv Pr B' Nprev t' * (solOp R' p.N B'.tIn (seedMode Pr p)).om.g l q t' x
      rw [hrampD, ← htIn, hsol.2.2 l q]
  have hvM : ∀ {P P' : Analysis.Pres},
      (P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t' = P'.g l s t') →
      ∀ m : Fin 2, (vMpres g B.xc p.M R.X p.N P m).L = (vMpres g B'.xc p.M R'.X p.N P' m).L ∧
        ∀ (l : ℕ) (s : Fin 2), (vMpres g B.xc p.M R.X p.N P m).g l s t' =
          (vMpres g B'.xc p.M R'.X p.N P' m).g l s t' :=
    fun hP m ↦ layer_causal_congr_aux_vMpres g hxc p.M hX p.N m hP
  have hFG : ∀ j, FgoodG Kop Pr p R Nprev j t' = FgoodG Kop Pr p R' Nprev j t' := by
    intro j
    have hj := hfam j j
    have hsj := Evolution.raw_piece_congr_aux_sumTo (t := t') j (fun i _ _ ↦ hfam j i)
    have hsj1 := Evolution.raw_piece_congr_aux_sumTo (t := t') (j - 1) (fun i _ _ ↦ hfam j i)
    have hQ := Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hj.2 m) (fun m ↦
        Evolution.raw_piece_congr_aux_presGrad hX p.N m hsj.1))
      (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hsj1.2 m) (fun m ↦
        Evolution.raw_piece_congr_aux_presGrad hX p.N m hj.1))
    exact layer_causal_congr_s_pot_8_aux_FgoodG Pr p Kop R R' Nprev j hIns.1 (fun i ↦ hfam j i) hQ
        hxc hX hThf hUf
      (hTh p.M) (hU p.M)
  have hFO : ∀ j, FgoodO Kop Pr p R Nprev j t' = FgoodO Kop Pr p R' Nprev j t' := by
    intro j
    have hj := hfam j j
    have hsj := Evolution.raw_piece_congr_aux_sumTo (t := t') j (fun i _ _ ↦ hfam j i)
    have hsj1 := Evolution.raw_piece_congr_aux_sumTo (t := t') (j - 1) (fun i _ _ ↦ hfam j i)
    have hQ := Evolution.raw_piece_congr_aux_add
      (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hj.2 m)
        (fun m ↦ Evolution.raw_piece_congr_aux_presGrad hX p.N m
          (Evolution.raw_piece_congr_aux_omToTrig hsj.2)))
      (Evolution.raw_piece_congr_aux_dot (fun m ↦ hvM hsj1.2 m)
        (fun m ↦ Evolution.raw_piece_congr_aux_presGrad hX p.N m
          (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
    have hSQ := Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMinvR p.M t x)
        (a' := fun t x ↦ -B'.PMinvR p.M t x)
      (by funext x; simp only [hinvR])
      (Evolution.raw_piece_congr_aux_add
        (Evolution.raw_piece_congr_aux_mul (hvM hj.2 1)
          (Evolution.raw_piece_congr_aux_omToTrig hsj.2))
        (Evolution.raw_piece_congr_aux_mul (hvM hsj1.2 1)
          (Evolution.raw_piece_congr_aux_omToTrig hj.2)))
    have hBil := Evolution.raw_piece_congr_aux_smulFun (a := fun t x ↦ -B.PMinvR3 p.M t x)
        (a' := fun t x ↦ -B'.PMinvR3 p.M t x)
      (by funext x; simp only [hinvR3])
      (Evolution.raw_piece_congr_aux_presGrad hX p.N 0
        (Evolution.raw_piece_congr_aux_mul hj.1 (Evolution.raw_piece_congr_aux_add hsj1.1 hsj.1)))
    exact layer_causal_congr_s_pot_8_aux_FgoodO Pr p Kop R R' Nprev j hIns.2 (fun i ↦ hfam j i) hQ
        hSQ hBil hxc hX hUf
      hOmf (hU p.M) (hOm p.M) hrad hmu hrc (hOmR p.M) (hinvR p.M) (hrcR p.M) (hinvR3 p.M) hkapE
        (hkap p.M) hgzE (hgzT p.M)
  have hFt : ∀ j, ((Ftilde Pr p R Nprev j).th.L = (Ftilde Pr p R' Nprev j).th.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Ftilde Pr p R Nprev j).th.g l s t' =
          (Ftilde Pr p R' Nprev j).th.g l s t') ∧
      ((Ftilde Pr p R Nprev j).om.L = (Ftilde Pr p R' Nprev j).om.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Ftilde Pr p R Nprev j).om.g l s t' =
          (Ftilde Pr p R' Nprev j).om.g l s t') :=
    fun j ↦ layer_causal_congr_aux_Ft R R' p.N j (fun i _ ↦ hfam j i) hX hxi hxc hG hH hOmC hrc hmu
      hkC hgz hTh hU hOm
      hinvR hOmR hrcR hkap hgzT hinvR3
  have hfG := layer_causal_congr_s_pot_8_aux_forceGamThrough Pr p Kop R R' Nprev p.M hX
      hFG (hFt p.M).1
  have hfO := layer_causal_congr_s_pot_8_aux_forceOmThrough Pr p Kop R R' Nprev p.M hX
      hFO (hFt p.M).2
  have hFl := layer_causal_congr_s_pot_8_aux_FlayerGam Pr p Kop R R' Nprev χ₀ hfG
      hcorr hgam hxc hThf
  exact ⟨hgam, homP, hcorr, homL, hv, hFl, hfO⟩

/-- Causality of the ring layer: if two backgrounds and their recipes agree up to time `t'`, the
layer swirl, vorticity, velocity and the two layer forces agree at `t'`. -/
theorem layer_causal_congr (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B B' : NodeBackground g} (R : NodeRecipeKin κ p.M B) (R' : NodeRecipeKin κ p.M B')
    (Nprev : ℝ) (χ₀ : R2 → ℝ)
    (t : ℝ) (hB : BgAgreeRing B B' t) (hR : KinAgreeRing R R' t) (ht : B.tIn ≤ t) :
    ∀ t' ∈ Icc B.tIn t,
      gamLayer Pr p R Nprev t' = gamLayer Pr p R' Nprev t' ∧
      omegaPiecesR Pr p R Nprev t' = omegaPiecesR Pr p R' Nprev t' ∧
      corrCoeffN Pr p R Nprev t' = corrCoeffN Pr p R' Nprev t' ∧
      omegaLayerR Pr p R Nprev χ₀ t' = omegaLayerR Pr p R' Nprev χ₀ t' ∧
      vLayer Kop Pr p R Nprev χ₀ t' = vLayer Kop Pr p R' Nprev χ₀ t' ∧
      FlayerGam Kop Pr p R Nprev χ₀ t' = FlayerGam Kop Pr p R' Nprev χ₀ t' ∧
      FlayerOm Kop Pr p R Nprev χ₀ t' = FlayerOm Kop Pr p R' Nprev χ₀ t' := by
  intro t' ht'
  have hF := layer_causal_congr_aux_fields Kop Pr p R R' Nprev χ₀ t hB hR ht
  obtain ⟨hgam, homP, hcorr, homL, hv, hFl, hfO⟩ := hF t' ht'
  refine ⟨hgam, homP, hcorr, homL, hv, hFl, ?_⟩
  have htIn : B.tIn = B'.tIn := hB.1
  obtain ⟨-, hUf, hOmf, hxc, hvel⟩ := hB.2.2.2 t' ht'
  have hcEq : EqOn (corrCoeffN Pr p R Nprev) (corrCoeffN Pr p R' Nprev) (Icc B.tIn t') :=
    fun s hs ↦ (hF s ⟨hs.1, hs.2.trans ht'.2⟩).2.2.1
  have hder : derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn t') t' =
      derivWithin (corrCoeffN Pr p R' Nprev) (Icc B'.tIn t') t' := by
    rw [derivWithin_congr hcEq (hcEq ⟨ht'.1, le_rfl⟩), htIn]
  funext x
  simp only [FlayerOm, corrResOm, stretchFrame, corrVelR, hder, hcorr, hv, homP, hUf,
      hOmf, hxc, hvel,
    congrFun hfO x]

/-- The insertion ramp takes values in `[0, 1]`. -/
private theorem gamLayer_sup_le_aux_ramp {g : RingGeom} (Pr : Layer.Profiles) (B : NodeBackground g)
    (Nprev t : ℝ) :
    0 ≤ ramp Pr B Nprev t ∧ ramp Pr B Nprev t ≤ 1 := by
  have hw := Pr.hw
  have hmono : Monotone Pr.wb :=
    monotone_of_deriv_nonneg (hw.smooth.differentiable (by simp)) fun s ↦ (hw.deriv_range s).1
  unfold ramp BoussinesqBlowup.Layer.ramp
  set s := Nprev * (t - B.tIn)
  constructor
  · rcases le_or_gt s 0 with h | h
    · rw [hw.zero s h]
    · have := hmono h.le; rwa [hw.zero 0 le_rfl] at this
  · rcases le_or_gt 1 s with h | h
    · rw [hw.one s h]
    · have := hmono h.le; rwa [hw.one 1 le_rfl] at this

/-- The swirl envelopes of the main piece are at most `θ_seed growth` in mode `(1, 0)` and zero in
the other modes. -/
private theorem gamLayer_sup_le_aux_main {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ) (y : R2)
    (hgr : 0 ≤ R.growth t) :
    |(mainPiece Pr p R Nprev).th.g l q t y| ≤
      (if l = 1 ∧ q = 0 then 1 else 0) * (p.thetaSeed * R.growth t) := by
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hw := gamLayer_sup_le_aux_ramp Pr B Nprev t
  have hom : ∀ z, (seedMode Pr p).om.coef l q B.tIn z = 0 := by
    intro z; unfold BoussinesqBlowup.Layer.seedMode Analysis.Pres.coef
        Analysis.Pres.zero; simp
  have hth : ∀ z, (seedMode Pr p).th.coef l q B.tIn z =
      if l = 1 ∧ q = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • z)) else 0 := by
    intro z; unfold BoussinesqBlowup.Layer.seedMode Analysis.Pres.coef
    by_cases h : l = 1 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp only [h, ite_false]
      split_ifs <;> simp_all
  have hval : (mainPiece Pr p R Nprev).th.g l q t y =
      ramp Pr B Nprev t * ((if l = 1 ∧
        q = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn y)) else 0) *
        R.growth t) := by
    change ramp Pr B Nprev t * (solOpPair R (B.nu κ p.N * l) ((seedMode Pr p).th.coef l q B.tIn)
      ((seedMode Pr p).om.coef l q B.tIn) B.tIn t).1 y = _
    unfold solOpPair NodeRecipeKin.growth
    simp only [hom, hth, zero_div, zero_smul, add_zero, map_smul]
    rfl
  rw [hval]
  by_cases h : l = 1 ∧ q = 0
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    have hf := (Pr.hf.range (p.ell⁻¹ • R.backLabel t B.tIn y))
    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hts,
        abs_of_nonneg hf.1, abs_of_nonneg hgr]
    calc ramp Pr B Nprev t * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn y) * R.growth t)
        ≤ 1 * (p.thetaSeed * 1 * R.growth t) := by
          apply mul_le_mul hw.2 _ (mul_nonneg (mul_nonneg hts hf.1) hgr) zero_le_one
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.2 hts) hgr
      _ = p.thetaSeed * R.growth t := by ring
  · rw [ite_eq_right h, ite_eq_right h]; simp

/-- Sup bound on the layer swirl: past a threshold in `N`, under the recipe hypotheses and the
amplitude bound, `|gamLayer| ≤ 65 θ_park` everywhere on the stage. -/
theorem gamLayer_sup_le (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ, ∀ y : R2, |gamLayer Pr p R Nprev u y| ≤ 65 * p.thetaPark := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Ne, he⟩ := envBound_recipe_ring g Pr β Cg hCg
  have he' : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → Ne ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C j 0 t := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC⟩ := he 0 j hj
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Cj hCj using he'
  set Cs : ℝ := 1 + ∑ j ∈ Finset.range (Mβ + 2), |Cj j|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ j ∈ Finset.range (Mβ + 2), |Cj j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCjs : ∀ j ≤ Mβ + 1, Cj j ≤ Cs := by
    intro j hj
    have h1 : |Cj j| ≤ ∑ i ∈ Finset.range (Mβ + 2), |Cj i| :=
      Finset.single_le_sum (f := fun i ↦ |Cj i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    linarith [le_abs_self (Cj j)]
  set A : ℝ := (Mβ : ℝ) * (2 * ((2 : ℝ) ^ Mβ + 1)) * 64 * (Cs * 1) with hA
  obtain ⟨Na, hNa⟩ := Layer.polylog_absorb (A * 1) Cs β hβ
  refine ⟨max (max Ne Na) (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hAmp u hu y
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hNe, hNa'⟩, hNe1⟩ := hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.one_lt_exp_iff.mpr one_pos; linarith [Real.add_one_le_exp 1]) hNe1
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hNe1
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hpβ, hMβ]
  have hθ0 : 0 < p.thetaPark := p.thetaPark_pos
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  obtain ⟨hgr0, hgr2⟩ := hAmp u hu
  have hgr : R.growth u * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
  have hreal : ∀ P : Layer.Pres2, |Layer.Pres2.realTh R.X p.N P u y| ≤
      ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2, |P.th.g l q u y| := by
    intro P
    unfold Layer.Pres2.realTh
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by rw [mul_one])
  have hp1 : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by simp [piece, pieceFam]
  have hmain : |Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 1) u y| ≤ 64 * p.thetaPark := by
    rw [hp1]
    refine (hreal _).trans ?_
    have hL : (mainPiece Pr p R Nprev).th.L = 1 := rfl
    rw [hL]
    have hterm : ∀ l ∈ Finset.range (1 + 1), ∀ q : Fin 2, |(mainPiece Pr p R Nprev).th.g l q u y| ≤
        (if l = 1 ∧ q = 0 then 1 else 0) * (p.thetaSeed * R.growth u) := fun l _ q ↦
      gamLayer_sup_le_aux_main Pr p R Nprev l q u y hgr0
    calc ∑ l ∈ Finset.range (1 + 1), ∑ q : Fin 2, |(mainPiece Pr p R Nprev).th.g l q u y|
        ≤ ∑ l ∈ Finset.range (1 + 1), ∑ q : Fin 2,
          (if l = 1 ∧ q = 0 then 1 else 0) * (p.thetaSeed * R.growth u) :=
          Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun q _ ↦ hterm l hl q
      _ = p.thetaSeed * R.growth u := by simp [Fin.sum_univ_two]
      _ ≤ 64 * p.thetaPark := by rw [mul_comm]; exact hgr
  have htail : ∀ j ∈ Finset.range Mβ, 1 ≤ j →
      |Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) u y| ≤
        (2 * ((2 : ℝ) ^ Mβ + 1)) * 64 * (Cs * Real.log p.N ^ Cs) * p.thetaPark * p.N ^ (-p.β) := by
    intro j hj hj1
    have hjM : j < Mβ := Finset.mem_range.mp hj
    have hjle : j + 1 ≤ p.M + 1 := by rw [hM]; omega
    refine (hreal _).trans ?_
    have hEB := hCj (j + 1) (by omega) p hpβ hNe R K Nprev hH hAmp hjle u hu
    have henv0 : 0 ≤ envScale p R (j + 1) u := by unfold envScale; positivity
    have hE : envScale p R (j + 1) u ≤ 64 * p.thetaPark * p.N ^ (-p.β) := by
      unfold envScale
      have h1 : p.N ^ (-(p.β * (((j + 1 : ℕ) : ℝ) - 1))) ≤ p.N ^ (-p.β) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - 1 := by cas
        nlinarith
      calc R.growth u * p.thetaSeed * p.N ^ (-(p.β * (((j + 1 : ℕ) : ℝ) - 1)))
          ≤ (64 * p.thetaPark) * p.N ^ (-p.β) :=
            mul_le_mul hgr h1 (Real.rpow_nonneg hNpos.le _) (by positivity)
        _ = 64 * p.thetaPark * p.N ^ (-p.β) := by ring
    have hg : ∀ (l : ℕ) (q : Fin 2), |(piece Pr p R Nprev (j + 1)).th.g l q u y| ≤
        Cs * Real.log p.N ^ Cs * (64 * p.thetaPark * p.N ^ (-p.β)) := by
      intro l q
      have h := (hEB l q).1
      have hC : Cj (j + 1) * Real.log p.N ^ Cj (j + 1) ≤ Cs * Real.log p.N ^ Cs := by
        by_cases hc : 0 ≤ Cj (j + 1)
        · exact Layer.mul_rpow_mul_le_of_le (hCjs (j + 1) (by omega)) hCs0 hlog
              zero_le_one |>.trans_eq'
              (by ring) |> fun h ↦ by
            simpa using h
        · push Not at hc
          have : Cj (j + 1) * Real.log p.N ^ Cj (j + 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
          have : 0 ≤ Cs * Real.log p.N ^ Cs := by positivity
          linarith
      have hrhs : Cj (j + 1) * Real.log p.N ^ Cj (j + 1) * envScale p R (j + 1) u *
          Layer.lamPow p 0 ≤
          Cs * Real.log p.N ^ Cs * (64 * p.thetaPark * p.N ^ (-p.β)) := by
        have hl0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; simp
        rw [hl0, mul_one]
        exact mul_le_mul hC hE henv0 (by positivity)
      have hr0 : 0 ≤ Cs * Real.log p.N ^ Cs * (64 * p.thetaPark * p.N ^ (-p.β)) := by positivity
      have h' : Analysis.cnorm 0 ((pieces Pr p R Nprev (j + 1)).th.g l q u) ≤
          ENNReal.ofReal (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark * p.N ^ (-p.β))) :=
        h.trans (ENNReal.ofReal_le_ofReal hrhs)
      have := Analysis.abs_iterPartial_le_of_cnorm_le hr0 h' [] (by simp) y
      simpa [iteratedPartialDeriv_word, pieces] using this
    have hLj : (piece Pr p R Nprev (j + 1)).th.L ≤ 2 ^ (j + 1) :=
      (piece_bands_ring Pr p R Nprev (j + 1) (by omega)).1
    have hLM : ((piece Pr p R Nprev (j + 1)).th.L : ℝ) + 1 ≤ (2 : ℝ) ^ Mβ + 1 := by
      have : (2 : ℕ) ^ (j + 1) ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : ((piece Pr p R Nprev (j + 1)).th.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by
        exact_mod_cast hLj.trans this
      linarith
    calc ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).th.L + 1), ∑ q : Fin 2,
          |(piece Pr p R Nprev (j + 1)).th.g l q u y|
        ≤ ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).th.L + 1), ∑ q : Fin 2,
            Cs * Real.log p.N ^ Cs * (64 * p.thetaPark * p.N ^ (-p.β)) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun q _ ↦ hg l q
      _ = (((piece Pr p R Nprev (j + 1)).th.L : ℝ) + 1) * 2 *
          (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark * p.N ^ (-p.β))) := by
          cas
      _ ≤ ((2 : ℝ) ^ Mβ + 1) * 2 *
          (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark * p.N ^ (-p.β))) := by
          gcongr
      _ = (2 * ((2 : ℝ) ^ Mβ + 1)) * 64 * (Cs * Real.log p.N ^ Cs) * p.thetaPark * p.N ^
          (-p.β) := by ring
  have habs : (Mβ : ℝ) * ((2 * ((2 : ℝ) ^ Mβ + 1)) * 64 * (Cs * Real.log p.N ^ Cs) *
      p.thetaPark * p.N ^ (-p.β)) ≤
      p.thetaPark := by
    have h1 : A * 1 * Real.log p.N ^ Cs ≤ p.N ^ β := hNa p.N hNa'
    have h2 : (Mβ : ℝ) * ((2 * ((2 : ℝ) ^ Mβ + 1)) * 64 * (Cs * Real.log p.N ^ Cs) *
        p.thetaPark * p.N ^ (-p.β))
        = (A * 1 * Real.log p.N ^ Cs) * p.N ^ (-p.β) * p.thetaPark := by rw [hA]; ring
    rw [h2]
    have h3 : (A * 1 * Real.log p.N ^ Cs) * p.N ^ (-p.β) ≤ 1 := by
      calc (A * 1 * Real.log p.N ^ Cs) * p.N ^ (-p.β) ≤ p.N ^ β * p.N ^ (-p.β) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
        _ = 1 := by rw [← hpβ, ← Real.rpow_add hNpos]; simp
    calc (A * 1 * Real.log p.N ^ Cs) * p.N ^ (-p.β) * p.thetaPark ≤ 1 * p.thetaPark :=
          mul_le_mul_of_nonneg_right h3 hθ0.le
      _ = p.thetaPark := one_mul _
  unfold gamLayer gamUpTo
  have hrange : Finset.range p.M = Finset.range Mβ := by rw [hM]
  rw [hrange]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsplit : ∀ j ∈ Finset.range Mβ,
      |Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) u y| ≤
      (if j = 0 then 64 * p.thetaPark else 0) +
        (2 * ((2 : ℝ) ^ Mβ + 1)) * 64 * (Cs * Real.log p.N ^ Cs) * p.thetaPark * p.N ^ (-p.β) := by
    intro j hj
    have htail0 : 0 ≤ (2 * ((2 : ℝ) ^ Mβ + 1)) * 64 * (Cs * Real.log p.N ^ Cs) * p.thetaPark *
        p.N ^ (-p.β) := by
      positivity
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left rfl]; linarith [hmain]
    · rw [ite_eq_right hj0, zero_add]; exact htail j hj (by omega)
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfirst : ∑ j ∈ Finset.range Mβ, (if j = 0 then 64 * p.thetaPark else 0) ≤
      64 * p.thetaPark := by
    rcases Nat.eq_zero_or_pos Mβ with h0 | hpos
    · rw [h0]; simp only [Finset.range_zero, Finset.sum_ite_eq', Finset.notMem_empty, ↓reduceIte,
          Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]; positivity
    · rw [Finset.sum_ite_eq' (Finset.range Mβ) 0 (fun _ ↦ 64 * p.thetaPark)]
      simp [Finset.mem_range.mpr hpos]
  linarith [habs, hfirst]

end EulerBlowup.Ring.Layer
