/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.TowerData.RunClass
import BoussinesqBlowup.Original.TowerData.Base
public import BoussinesqBlowup.Original.TowerData.Threshold
public import BoussinesqBlowup.TowerData.Escalation
import BoussinesqBlowup.Original.TowerEstimates.Reduced
public import BoussinesqBlowup.Original.StageStep.Window
public import BoussinesqBlowup.Original.Layer.LayerSup
import CAS.CEGA
import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.StageStep.Landing.Prefix.LeverTilt
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Data.Rat.Cast.OfScientific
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
# Stage hypotheses and the transport of the state

Transports the state of the tower to every run that agrees with it up to the stage
(`state_transport`) and defines the hypotheses `HStageHyps` of one stage of Theorem H. It proves
the facts of the free window before the manoeuvre, where the parent's tilt is zero and the parent
stays parked (`chain_drive_window_aux_shear`), and the sizes of the steering and amplitude scales
up to the stage (`steer_frakA_sizes_of_stage`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Towers that agree up to stage `k` have the same times, parameters, frequencies, readings,
increments and sweep separation. -/
theorem state_transport_aux_dict {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k)
    (hk : 1 ≤ k) (htz : T.t 0 = 0) (htmono : StrictMonoOn T.t {i | i ≤ k}) :
    (∀ i, i ≤ k → T'.t i = T.t i ∧ T'.manStart i = T.manStart i ∧ T'.P i = T.P i ∧ T'.N i = T.N i ∧
      T'.Aflat i = T.Aflat i ∧ T'.frakA i = T.frakA i ∧ T'.rho i = T.rho i ∧
      T'.sigmaFlat i = T.sigmaFlat i ∧
      T'.psi0 i = T.psi0 i ∧ T'.steer i = T.steer i) ∧
    (∀ i, i ≤ k + 1 → T'.steerSched i = T.steerSched i ∧ T'.tIn i = T.tIn i) ∧
    (∀ i, i ≤ k → T'.varsigma i = T.varsigma i) ∧ T'.base = T.base ∧
    (∀ t', t' ≤ T.t k → T'.ψ t' = T.ψ t' ∧ T'.Om0 t' = T.Om0 t') ∧
    (∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.xiN m t' = T.xiN m t' ∧ T'.xi m t' = T.xi m t' ∧
      T'.Theta m t' = T.Theta m t' ∧ T'.Agrad m t' = T.Agrad m t' ∧ T'.Omega m t' = T.Omega m t' ∧
      T'.zc m t' = T.zc m t' ∧ T'.phiAng m t' = T.phiAng m t' ∧ T'.tauTilt m t' = T.tauTilt m t' ∧
      T'.growth m t' = T.growth m t' ∧ T'.whatD m t' = T.whatD m t') ∧
    (∀ m, m < k → T'.sigmaS2 m = T.sigmaS2 m ∧ ∀ t', t' ≤ T.t k → T'.clock m t' = T.clock m t' ∧
      T'.delta m t' = T.delta m t') ∧
    (∀ m, m ≤ k + 1 → ∀ s t', s ≤ T.t k → t' ≤ T.t k → T'.strain m s t' = T.strain m s t') ∧
    (∀ m, m ≤ k → ∀ s, s ≤ T.t k → ∀ t', t' ≤ T.t k → T'.Phi m t' s = T.Phi m t' s ∧
      T'.Rhat m t' s = T.Rhat m t' s) ∧
    (∀ m k', m + 1 ≤ k → k' ≤ k → T'.incrC m k' = T.incrC m k') ∧
    (∀ m k', m ≤ k → k' ≤ k → T'.incrA m k' = T.incrA m k' ∧
      T'.incrLambda m k' = T.incrLambda m k') ∧
    T'.sweepSep k = T.sweepSep k := by
  obtain ⟨hsc, hsched, hvs, hbase⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA htmono
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (htmono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have ht0 : 0 ≤ T.t k := by have h := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [htz] at h
  have htIn : ∀ i, i ≤ k + 1 → T'.tIn i = T.tIn i := fun i hi ↦ by
    unfold TowerData.tIn; exact (hA.times (i - 1) (by omega)).1
  have htIn_le : ∀ i, i ≤ k + 1 → T.tIn i ≤ T.t k := fun i hi ↦ hmonoT (i - 1) k (by omega) le_rfl
  have hψ : ∀ t', t' ≤ T.t k → T'.ψ t' = T.ψ t' := hA.control
  have hN : ∀ i, i ≤ k → T'.N i = T.N i := fun i hi ↦ (hsc i hi).2.2.2.1
  have hP : ∀ i, i ≤ k → T'.P i = T.P i := fun i hi ↦ (hsc i hi).2.2.1
  have hkin : ∀ m, m ≤ k → ∀ s, s ≤ T.t k → ∀ t', t' ≤ T.t k →
      T'.Phi m t' s = T.Phi m t' s ∧ T'.Rhat m t' s = T.Rhat m t' s := hA.kin
  have hgrowth : ∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.growth m t' = T.growth m t' ∧
      T'.whatD m t' = T.whatD m t' := by
    intro m hm t' ht'
    unfold TowerData.growth TowerData.whatD
    rw [htIn m (by omega), (hkin m hm _ (htIn_le m (by omega)) t' ht').2]
    exact ⟨rfl, rfl⟩
  have hramp : ∀ m, m ≤ k → ∀ t', T'.ramp m t' = T.ramp m t' := fun m hm t' ↦ by
    unfold TowerData.ramp; rw [htIn m (by omega)]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [TowerData.N, hbase]
    · rw [hN (m - 1) (by omega)]
  have hTheta : ∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.Theta m t' = T.Theta m t' := by
    intro m hm t' ht'
    unfold TowerData.Theta
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [hbase]
    · rw [ite_eq_right h0.ne', ite_eq_right h0.ne', hramp m hm, hP m hm, (hgrowth m hm t' ht').1]
  have hxiN : ∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.xiN m t' = T.xiN m t' := by
    intro m hm t' ht'
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [TowerData.xiN, hψ t' ht']
    · have hX : T'.X m t' = T.X m t' := (hA.fields m hm t' ht').2.2.2
      simp [TowerData.xiN, h0.ne', hX]
  have hxi : ∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.xi m t' = T.xi m t' := fun m hm t' ht' ↦ by
    unfold TowerData.xi; rw [hN m hm, hxiN m hm t' ht']
  have hAgrad : ∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.Agrad m t' = T.Agrad m t' := fun m hm t' ht' ↦ by
    unfold TowerData.Agrad; rw [hTheta m hm t' ht', hxi m hm t' ht']
  have hnu : ∀ m, m ≤ k → T'.nu m = T.nu m := by
    intro m hm
    have hbg : T'.bg m (T.tIn m) = T.bg m (T.tIn m) :=
      bg_eq_of_agrees T T' k hA m (by omega) (htIn_le m (by omega)) (T.tIn m) (htIn_le m (by omega))
    have hA4 : T'.Aflat4 m = T.Aflat4 m := by
      unfold TowerData.Aflat4 TowerData.Glt; rw [htIn m (by omega), hbg]
    unfold TowerData.nu; rw [hN m hm, hA4]
  have hOmega : ∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.Omega m t' = T.Omega m t' := by
    intro m hm t' ht'
    have hOm0 : T'.Om0 t' = T.Om0 t' := by
      unfold TowerData.Om0
      rw [hbase]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ' : τ ≤ T.t k := hτ.2.trans (max_le ht0 ht')
      change Real.sin (T'.ψ τ) = Real.sin (T.ψ τ)
      rw [hψ τ hτ']
    unfold TowerData.Omega
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [hOm0]
    · rw [ite_eq_right h0.ne', ite_eq_right h0.ne', hnu m hm, hramp m hm, hP m hm,
          (hgrowth m hm t' ht').2]
  have hzc : ∀ m, m ≤ k → ∀ t', t' ≤ T.t k → T'.zc m t' = T.zc m t' := fun m hm t' ht' ↦ by
    unfold TowerData.zc; rw [hxiN m hm t' ht']
  have hsigmaS2 : ∀ m, m < k → T'.sigmaS2 m = T.sigmaS2 m := fun m hm ↦ by
    unfold TowerData.sigmaS2
    rw [(hA.times (m + 1) (by omega)).1, hAgrad m hm.le _ (hmonoT (m + 1) k (by omega) le_rfl)]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ⟨(hsched i hi).1, htIn i hi⟩, hvs, hbase, fun t' ht' ↦
      ⟨hψ t' ht', ?_⟩,
    fun m hm t' ht' ↦ ⟨hxiN m hm t' ht', hxi m hm t' ht', hTheta m hm t' ht', hAgrad m hm t' ht',
      hOmega m hm t' ht',
      hzc m hm t' ht', by unfold TowerData.phiAng; rw [hzc m hm t' ht'],
      by unfold TowerData.tauTilt; rw [hzc m hm t' ht'], (hgrowth m hm t' ht').1,
        (hgrowth m hm t' ht').2⟩,
    fun m hm ↦ ⟨hsigmaS2 m hm, fun t' ht' ↦ ⟨?_, ?_⟩⟩, fun m hm s t' hs ht' ↦ ?_, hkin,
    fun m k' hm hk' ↦ ?_, fun m k' hm hk' ↦ ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hsc i hi
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by unfold TowerData.steer; rw [h3]⟩
  · have h := hOmega 0 (Nat.zero_le _) t' ht'
    simpa [TowerData.Omega] using h
  · unfold TowerData.clock; rw [hOmega m hm.le t' ht', hsigmaS2 m hm]
  · unfold TowerData.delta; rw [hzc m hm.le t' ht', hzc (m + 1) (by omega) t' ht']
  · unfold TowerData.strain
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ≤ T.t k := hτ.2.trans (max_le hs ht')
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hOmega i (by have := Finset.mem_range.1 hi; omega) τ hτ']
  · unfold TowerData.incrC
    rw [show T'.steer (m + 1) = T.steer (m + 1) by unfold TowerData.steer; rw [hP (m + 1) hm],
      (hsc m (by omega)).2.2.2.2.2.1, hvs k' hk']
  · unfold TowerData.incrA
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    · rw [ite_eq_right h0.ne', ite_eq_right h0.ne', show T'.steer m =
          T.steer m by unfold TowerData.steer; rw [hP m hm],
        (hsc (m - 1) (by omega)).2.2.2.2.2.1, hvs k' hk']
  · unfold TowerData.incrLambda; rw [(hsc (m - 1) (by omega)).2.2.2.2.2.1, hvs k' hk']
  · unfold TowerData.sweepSep TowerData.clock
    rw [(hA.times k le_rfl).1, hOmega (k - 1) (by omega) _ le_rfl, hsigmaS2 (k - 1) (by omega),
      (hsc (k - 1) (by omega)).2.2.2.2.2.1, (hsc k le_rfl).2.2.2.2.2.2.1, (hsched (k + 1) le_rfl).1]

/-- The kinematic record of `StatePDE` restated for equal parameters, background and frequency. -/
private theorem state_transport_aux_kin {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k m : ℕ)
    (hkin : ∃ R : RecipeKin κ (T.P m).M (T.bg m (T.t k)), T.IsKinOn m (T.t k) R ∧
      (∀ t' ∈ Icc (T.tIn m) (T.t k), 0 ≤ R.growth t' ∧ R.growth t' * (T.P m).thetaSeed ≤
        2 * (T.P m).thetaPark) ∧
      ∃ K : S4Const, S4Hyp R (T.P m) K ∧
      GaugeHyp κ (T.P m) (T.bg m (T.t k)) K (T.N (m - 1)) (Cg (T.P m).β) ∧
        Layer.S4GlobalHyp (T.bg m (T.t k)) (T.P m) K)
    (p' : LayerParams) (B' : Background) (τ Nprev : ℝ) (hp : p' = T.P m) (hB : B' = T.bg m (T.t k))
    (hτ : τ = T.t k)
    (hNp : Nprev = T.N (m - 1)) :
    ∃ R : RecipeKin κ p'.M B', (∀ t' ∈ Icc (T.tIn m) τ, ∀ x, R.X t' x = T.X m t' x) ∧
      (∀ s ∈ Icc (T.tIn m) τ, ∀ t' ∈ Icc (T.tIn m) τ, R.Phi t' s = T.Phi m t' s) ∧
      (∀ s ∈ Icc (T.tIn m) τ, ∀ t' ∈ Icc (T.tIn m) τ, R.Rhat t' s = T.Rhat m t' s) ∧
      (∀ t' ∈ Icc (T.tIn m) τ, 0 ≤ R.growth t' ∧ R.growth t' * p'.thetaSeed ≤ 2 * p'.thetaPark) ∧
      ∃ K : S4Const, S4Hyp R p' K ∧ GaugeHyp κ p' B' K Nprev (Cg p'.β) ∧
      Layer.S4GlobalHyp B' p' K := by
  subst hp; subst hB; subst hτ; subst hNp
  obtain ⟨R, hK, hamp, K, h1, h2, h3⟩ := hkin
  exact ⟨R, hK.X_eq, hK.Phi_eq, hK.Rhat_eq, hamp, K, h1, h2, h3⟩

/-- The state at stage `k` passes to every tower that agrees up to stage `k`. -/
theorem state_transport {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T T' : TowerData κ Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k) (hS : T.State Cg k) : T'.State Cg k := by
  obtain ⟨hSR, hPDE⟩ := hS
  obtain ⟨hsc, hsched, hvs, hbase, hctl, hsite, hclk, hstrain, hkin, hincrC, hincrAL, hsweep⟩ :=
    state_transport_aux_dict T T' k hA hSR.hk hSR.t_zero hSR.t_mono
  have hk := hSR.hk
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have ht : ∀ i, i ≤ k → T'.t i = T.t i := fun i hi ↦ (hsc i hi).1
  have hman : ∀ i, i ≤ k → T'.manStart i = T.manStart i := fun i hi ↦ (hsc i hi).2.1
  have hP : ∀ i, i ≤ k → T'.P i = T.P i := fun i hi ↦ (hsc i hi).2.2.1
  have hN : ∀ i, i ≤ k → T'.N i = T.N i := fun i hi ↦ (hsc i hi).2.2.2.1
  have hAflat : ∀ i, i ≤ k → T'.Aflat i = T.Aflat i := fun i hi ↦ (hsc i hi).2.2.2.2.1
  have hfrakA : ∀ i, i ≤ k → T'.frakA i = T.frakA i := fun i hi ↦ (hsc i hi).2.2.2.2.2.1
  have hrho : ∀ i, i ≤ k → T'.rho i = T.rho i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.1
  have hσ : ∀ i, i ≤ k → T'.sigmaFlat i = T.sigmaFlat i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.1
  have hψ0 : ∀ i, i ≤ k → T'.psi0 i = T.psi0 i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.2.1
  have htIn : ∀ i, i ≤ k + 1 → T'.tIn i = T.tIn i := fun i hi ↦ (hsched i hi).2
  have htIn_le : ∀ i, i ≤ k + 1 → T.tIn i ≤ T.t k := fun i hi ↦ hmonoT (i - 1) k (by omega) le_rfl
  have hψ : ∀ t', t' ≤ T.t k → T'.ψ t' = T.ψ t' := fun t' ht' ↦ (hctl t' ht').1
  have htk : T'.t k = T.t k := ht k le_rfl
  have ht0 : 0 ≤ T.t k := by have h := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at h
  have hman_le : ∀ m, 1 ≤ m → m ≤ k → T.manStart m ≤ T.t k := fun m hm1 hmk ↦
    ((hSR.man_mem m hm1 hmk).2.le).trans (hmonoT m k hmk le_rfl)
  have hψset : EqOn T'.ψ T.ψ (Icc 0 (T.t k)) := fun t' ht' ↦ hψ t' ht'.2
  refine ⟨?_, ?_⟩
  · exact {
      hk := hk
      t_zero := by rw [ht 0 (Nat.zero_le _)]; exact hSR.t_zero
      t_mono := fun a ha b hb hab ↦ by
        change T'.t a < T'.t b
        rw [ht a (by simpa using ha), ht b (by simpa using hb)]; exact hSR.t_mono ha hb hab
      man_mem := fun m hm1 hmk ↦ by
        rw [hman m hmk, ht (m - 1) (by omega), ht m hmk]; exact hSR.man_mem m hm1 hmk
      S1_sign := by
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · rw [htk, (hsite i hi.le _ le_rfl).2.2.2.2.1]; exact hSR.S1_sign.1 i hi
        · rw [htk, (hsite k le_rfl _ le_rfl).2.2.2.2.1]; exact hSR.S1_sign.2
      S1_vertical := by rw [htk, (hsite k le_rfl _ le_rfl).2.2.2.2.2.2.1]; exact hSR.S1_vertical
      S1_order := fun i hi ↦ by
        rw [htk, (hclk i hi).2 _ le_rfl |>.2, (hsite 0 (Nat.zero_le _) _ le_rfl).2.2.2.2.2.1,
          (hsite k le_rfl _ le_rfl).2.2.2.2.2.1]
        exact hSR.S1_order i hi
      S2_land := fun m hm ↦ by
        rw [ht (m + 1) (by omega), ((hclk m hm).2 _ (hmonoT (m + 1) k (by omega) le_rfl)).1]
        exact hSR.S2_land m hm
      S2_incr := fun m hm t' ht' ↦ by
        rw [ht (m + 1) (by omega), htk] at ht'
        rw [ht (m + 1) (by omega), ((hclk m hm).2 t' ht'.2).1,
          ((hclk m hm).2 _ (hmonoT (m + 1) k (by omega) le_rfl)).1,
          Finset.sum_congr rfl fun k' hk' ↦ hincrC m k' (by omega)
            (by have := (Finset.mem_Ico.1 hk').2; omega)]
        exact hSR.S2_incr m hm t' ht'
      S3_land := fun m hm ↦ by
        rw [ht (m + 1) (by omega), ((hclk m hm).2 _ (hmonoT (m + 1) k (by omega) le_rfl)).2,
            hψ0 (m + 1) (by omega)]
        exact hSR.S3_land m hm
      S3_lower := fun m hm t' ht' ↦ by
        rw [ht (m + 1) (by omega), htk] at ht'
        rw [((hclk m hm).2 t' ht'.2).2, hψ0 (m + 1) (by omega)]
        exact hSR.S3_lower m hm t' ht'
      S3_mono := fun m hm t' ht' t'' ht'' ↦ by
        rw [ht (m + 1) (by omega), htk] at ht'
        rw [ht (m + 1) (by omega)] at ht''
        rw [((hclk m hm).2 t' ht'.2).2, ((hclk m hm).2 t'' (ht''.2.trans ht'.2)).2,
            hψ0 (m + 1) (by omega)]
        exact hSR.S3_mono m hm t' ht' t'' ht''
      S4_grad := fun m hm t' ht' ↦ by
        rw [ht m hm, htk] at ht'
        rw [(hsite m hm t' ht'.2).2.2.2.1, hAflat m hm,
          Finset.sum_congr rfl fun k' hk' ↦
            (hincrAL m k' hm (by have := (Finset.mem_Ico.1 hk').2; omega)).1]
        exact hSR.S4_grad m hm t' ht'
      S5_amp := fun m hm t' ht' ↦ by
        rw [ht m hm, htk] at ht'
        rw [ht m hm, (hsite m hm t' ht'.2).2.2.1, (hsite m hm _ (hmonoT m k hm le_rfl)).2.2.1]
        exact hSR.S5_amp m hm t' ht'
      Aflat_pos := fun m hm ↦ by rw [hAflat m hm]; exact hSR.Aflat_pos m hm
      Theta_ne := fun m hm ↦ by
        rw [ht m hm, (hsite m hm _ (hmonoT m k hm le_rfl)).2.2.1]; exact hSR.Theta_ne m hm
      S6_strain := fun m hm1 hmk ↦ by
        rw [htIn m (by omega), htk,
            hstrain m (by omega) _ _ (htIn_le m (by omega)) le_rfl, hψ0 m hmk,
          Finset.sum_congr rfl fun k' hk' ↦
            (hincrAL m k' hmk (by have := (Finset.mem_Ico.1 hk').2; omega)).2]
        exact hSR.S6_strain m hm1 hmk
      W3_stretch := fun m hm1 hmk ↦ by
        rw [hψ0 m hmk, ht m hmk, (hsite m hmk _ (hmonoT m k hmk le_rfl)).1]
        exact hSR.W3_stretch m hm1 hmk
      stretch_mono := fun m hm1 hmk s hs u hu ↦ by
        rw [ht m hmk, htk] at hs
        rw [htk] at hu
        rw [(hsite m hmk s hs.2).2.1, (hsite m hmk u hu.2).2.1]
        exact hSR.stretch_mono m hm1 hmk s hs u hu
      sched := fun m hm1 hmk ↦ by
        rw [hP m hmk, (hsched m (by omega)).1, hman m hmk,
          (hsite (m - 1) (by omega) _ (hman_le m hm1 hmk)).2.2.2.1]
        exact hSR.sched m hm1 hmk
      ramp_end := fun m hm1 hmk ↦ by
        rw [htIn m (by omega), hN (m - 1) (by omega), ht m hmk]; exact hSR.ramp_end m hm1 hmk
      lever_tilt := fun m hm t' ht' ↦ by
        rw [ht m (by omega), ht (m + 1) hm] at ht'
        rw [hman (m + 1) hm,
            (hsite m (by omega) t' (ht'.2.trans (hmonoT (m + 1) k hm le_rfl))).2.2.2.2.2.2.2.1,
          hψ0 (m + 1) hm]
        exact hSR.lever_tilt m hm t' ht'
      S9_sup := fun t' ht' ↦ by
        rw [htk] at ht'
        rw [hψ t' ht'.2, Finset.sum_congr rfl fun j hj ↦ by
          rw [(hsched j (by have := (Finset.mem_Icc.1 hj).2; omega)).1,
            hfrakA (j - 1) (by have := (Finset.mem_Icc.1 hj).2; omega)]]
        exact hSR.S9_sup t' ht'
      S7_rho := fun i hi1 hik ↦ by rw [hrho i hik]; exact hSR.S7_rho i hi1 hik
      S7_rho1 := by rw [hrho 1 hk, hbase]; exact hSR.S7_rho1
      S7_gap := fun i hi2 hik ↦ by
        rw [hfrakA (i - 1) (by omega), hrho i hik]; exact hSR.S7_gap i hi2 hik
      S7_base := by rw [hbase]; exact hSR.S7_base
      S7_sweep := by
        rw [hsweep, htk, ((hclk (k - 1) (by omega)).2 _ le_rfl).1]; exact hSR.S7_sweep
      S7_gauge := fun n hn1 hnk ↦ by
        rw [hP (n + 1) hnk, hrho n (by omega), hN (n + 1) hnk, hN n (by omega),
            hP n (by omega), hfrakA n (by omega)]
        exact hSR.S7_gauge n hn1 hnk
      S9_smooth := by rw [htk]; exact hSR.S9_smooth.congr fun t' ht' ↦ hψ t' ht'.2
      S9_vel := fun t' ht' ↦ by
        rw [htk] at ht' ⊢
        rw [derivWithin_congr hψset (hψ t' ht'.2)]; exact hSR.S9_vel t' ht'
      S9_rest := by
        rw [htk, hψ 0 ht0, derivWithin_congr hψset (hψ 0 ht0)]; exact hSR.S9_rest
      abs_Om0_le := fun t' ht' ↦ by
        rw [htk] at ht'
        rw [(hctl t' ht'.2).2, hbase]; exact hSR.abs_Om0_le t' ht'
      lengths := fun j hj1 hjk ↦ by
        rw [ht (j + 1) hjk, ht j (by omega), hvs j (by omega)]; exact hSR.lengths j hj1 hjk
      dur1 := by rw [ht 1 hk, hman 1 hk, hψ0 1 hk, hbase]; exact hSR.dur1
      man_dur := fun m hm1 hmk ↦ by
        rw [ht (m + 1) hmk, hman (m + 1) hmk, hψ0 (m + 1) hmk, hσ m (by omega)]
        exact hSR.man_dur m hm1 hmk
      beta_dyadic := fun i j hi1 hij hjk ↦ by
        rw [hP i (by omega), hP j hjk]; exact hSR.beta_dyadic i j hi1 hij hjk }
  · refine ⟨fun m hm1 hmk ↦ ?_, fun m hm1 hmk ↦ ?_, fun m hm1 hmk ↦
        ?_, fun m hm1 hmk ↦ ?_, fun m hm ↦ ?_⟩
    · have hbg : T'.bg m (T'.t k) = T.bg m (T.t k) := by
        rw [htk]; exact bg_eq_of_agrees T T' k hA m (by omega) (htIn_le m (by omega)) (T.t k) le_rfl
      obtain ⟨R, hX, hPhi, hRhat, hamp, K, h1, h2, h3⟩ :=
        state_transport_aux_kin Cg T k m (hPDE.kin m hm1 hmk)
        (T'.P m) (T'.bg m (T'.t k)) (T'.t k) (T'.N (m - 1)) (hP m hmk) hbg htk
          (hN (m - 1) (by omega))
      refine ⟨R, ⟨fun t' ht' x ↦ ?_, fun s hs t' ht' ↦ ?_, fun s hs t' ht' ↦ ?_⟩,
          fun t' ht' ↦ ?_, K, h1, h2, h3⟩
      · rw [htIn m (by omega)] at ht'
        rw [hX t' ht' x]
        exact (congrFun (hA.fields m hmk t' (by rw [← htk]; exact ht'.2)).2.2.2 x).symm
      · rw [htIn m (by omega)] at hs ht'
        rw [hPhi s hs t' ht']
        exact (hkin m hmk s (by rw [← htk]; exact hs.2) t' (by rw [← htk]; exact ht'.2)).1.symm
      · rw [htIn m (by omega)] at hs ht'
        rw [hRhat s hs t' ht']
        exact (hkin m hmk s (by rw [← htk]; exact hs.2) t' (by rw [← htk]; exact ht'.2)).2.symm
      · rw [htIn m (by omega)] at ht'
        exact hamp t' ht'
    · obtain ⟨hAw, hΩ, hst, hdef⟩ := hPDE.L m hm1 hmk
      refine ⟨fun u hu hg ↦ ?_, fun u hu hg ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
      · rw [htIn m (by omega), htk] at hu
        rw [ht m hmk] at hg
        rw [hAflat m hmk, (hsite m hmk u hu.2).2.2.2.1]; exact hAw u hu hg
      · rw [htIn m (by omega), htk] at hu
        rw [ht m hmk] at hg
        rw [(hsite m hmk u hu.2).2.2.2.2.1, hσ m hmk]; exact hΩ u hu hg
      · rw [htIn m (by omega), htk] at hu
        rw [(hsite m hmk u hu.2).2.1, hP m hmk, hN m hmk]; exact hst u hu
      · rw [htIn m (by omega), htk] at hu hv
        rw [(hkin m hmk u hu.2 v hv.2).1, hP m hmk]; exact hdef u hu v hv
    · obtain ⟨C, hC0, hCg, hH1, hH2⟩ := hPDE.H1own m hm1 hmk
      have htm : T.t m ≤ T.t k := hmonoT m k hmk le_rfl
      refine ⟨C, hC0, by rw [hP m hmk]; exact hCg, fun s hs u hu ↦ ?_, fun s hs u hu ↦ ?_⟩
      · rw [htIn m (by omega), ht m hmk] at hs
        rw [ht m hmk] at hu
        rw [(hkin m hmk s (hs.2.trans htm) u (hu.2.trans htm)).2,
          (hsite m hmk s (hs.2.trans htm)).2.2.2.2.2.2.2.2.1,
            (hsite m hmk u (hu.2.trans htm)).2.2.2.2.2.2.2.2.1]
        exact hH1 s hs u hu
      · rw [htIn m (by omega), htk] at hs
        rw [htk] at hu
        rw [(hkin m hmk s hs.2 u hu.2).2, (hsite m hmk s hs.2).2.2.2.2.2.2.2.2.1,
            (hsite m hmk u hu.2).2.2.2.2.2.2.2.2.1]
        exact hH2 s hs u hu
    · obtain ⟨tv, h1, h2, h3, h4, h5, h6, h7⟩ := hPDE.birth m hm1 hmk
      have htm : T.t m ≤ T.t k := hmonoT m k hmk le_rfl
      have hre : T.tIn m + (T.N (m - 1))⁻¹ ≤ T.t m := hSR.ramp_end m hm1 hmk
      refine ⟨tv, by rw [htIn m (by omega)]; exact h1, by rw [ht m hmk]; exact h2, fun t' ht' ↦
          ?_, ?_, fun t' ht' ↦ ?_, ?_, ?_⟩
      · rw [htIn m (by omega), hN (m - 1) (by omega)] at ht'
        rw [htIn m (by omega),
            (hkin m hmk _ (htIn_le m (by omega)) t' (ht'.2.trans (hre.trans htm))).2]
        exact h3 t' ht'
      · rw [ht m hmk]
        exact h4.congr fun t' ht' ↦ ((hsite m hmk t' (ht'.2.trans htm)).2.2.2.2.2.2.2.2.1).symm
      · rw [ht m hmk] at ht'
        rw [(hsite m hmk t' (ht'.2.le.trans htm)).2.2.2.2.2.2.2.2.2]; exact h5 t' ht'
      · rw [ht m hmk, (hsite m hmk _ htm).2.2.2.2.2.2.2.2.2]; exact h6
      · rw [hP m hmk, ht m hmk, (hsite m hmk _ htm).2.2.2.2.2.2.2.2.1]; exact h7
    · obtain ⟨htilt⟩ := hPDE.abandoned m hm
      refine ⟨fun u hu ↦ ?_⟩
      rw [ht (m + 1) hm, htk] at hu
      rw [(hsite m (by omega) u hu.2).2.2.2.2.2.2.2.1, hψ0 (m + 1) hm]
      exact htilt u hu

/-- The hypotheses of one stage of Theorem H: the threshold dominations and the analytic rows,
potential theory, the Bogovskii operator, the bump, the windows, bounds on `κ`, the tower in its
state at stage `k` with its base conditions, the choice of `βnext` with its floor and escalation
condition, the thresholds, the built layers, a self run, the jet history and the scheduled jet
bounds. -/
structure HStageHyps {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) : Prop where
  /-- `NStar` dominates the thresholds of chapter 07. -/
  ndom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β
  /-- `NStar` dominates the uniform threshold. -/
  nuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β
  /-- `NStar` dominates the jet threshold. -/
  nabs : ∀ β : ℝ, 0 < β → Tower.NthrAbs β (Cε β) ≤ NStar β
  /-- The cross row. -/
  cross : CrossRow (Pr := Pr) Cg NStar
  /-- The gauge exponent is at least `8 / β + 4`. -/
  cg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cg β
  /-- The jet gauge dominates the gauge. -/
  ceps : ∀ β : ℝ, Cg β ≤ Cε β
  /-- The background and jet rows. -/
  rows : BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ R1primeRow (κ := κ) (Pr := Pr) Cg Cε Nrow
  /-- The Taylor rows with a Taylor gauge below `Cg`. -/
  taylor : ∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
    TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow
  /-- `NStar` dominates the row threshold. -/
  nrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β
  /-- Potential theory in the plane. -/
  pot : PotentialTheoryR2
  /-- The Bogovskii operator on an annulus. -/
  bog : BogovskiiAnnulusR2
  /-- The correction bump is supported in the unit disc. -/
  bump : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1
  /-- The landing windows. -/
  lw : LandingWindowsW
  /-- The buoyancy constant is positive. -/
  kpos : 0 < κ
  /-- `|log κ| ≤ 30`. -/
  klog : |Real.log κ| ≤ 30
  /-- The stage index is at least `1`. -/
  hk : 1 ≤ k
  /-- The tower is in its state at stage `k`. -/
  state : T.State Cg k
  /-- The base satisfies `BaseOK`. -/
  base : T.BaseOK
  /-- The free window is at most `log N 1`. -/
  free : T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)
  /-- The base frequency, amplitude and rate are at most `log N 1`. -/
  basesmall : T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
    Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)
  /-- `βnext` keeps or halves the parent's `β`. -/
  beta : βnext = (T.P k).β ∨ βnext = (T.P k).β / 2
  /-- `βnext` is above the floor `2^(-(k - 1)) / 80`. -/
  betafloor : (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ βnext
  /-- The escalation condition at stage `k` for `βnext`. -/
  esc : SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k βnext
  /-- Every built layer is above its threshold. -/
  thr : ∀ m, 1 ≤ m → m ≤ k → NStar (T.P m).β ≤ T.N m
  /-- Every built layer is built. -/
  built : ∀ m, 1 ≤ m → m ≤ k → T.ChildBuiltAt Cg m
  /-- The tower is a self run at stage `k`. -/
  self : T.SelfRun k
  /-- The site jet bounds of every layer up to `t k`. -/
  jetsPrefix : ∀ i, i ≤ k → ∀ s ∈ Icc (T.t i) (T.t k), SiteJetBounds T (T.epsJ Cε) i s
  /-- The scheduled jet bounds up to `k + 1`. -/
  abs10 : T.Abs10Sched Cε (k + 1)

/-- The constants of the free window: positivity, the jet error of the parent at most `1e-5` of the
older rate, small tilts, and older jet errors at most `2.7e-8`. -/
theorem chain_drive_window_aux_consts0 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s) :
    0 < κ ∧ 1 ≤ k ∧ T'.t k = T.t k ∧ T.t k < T'.manStart (k + 1) ∧ T.t k ≤ ts ∧ ts ≤ t₁ ∧
    T'.tIn (k + 1) = T.t k ∧ T'.tIn k = T.t (k - 1) ∧ T.t (k - 1) < T.t k ∧
    (∀ i ≤ k, 0 < T'.Aflat i ∧ T'.Aflat i = T.Aflat i ∧ T'.t i = T.t i ∧
      T'.sigmaFlat i = T.sigmaFlat i ∧
      ∀ t' ≤ T.t k, T'.xiN i t' = T.xiN i t') ∧
    (∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i ≤ 1.1e-5 * T'.sigmaFlat (k - 1)) ∧
    T'.epsJ Cε k * T'.sigmaFlat k ≤ 1e-5 * T'.sigmaFlat (k - 1) ∧
    (0 < T'.psi0 k ∧ T'.psi0 k ≤ 0.01) ∧ 0 < T'.psi0 (k + 1) ∧ 0 < T'.sigmaFlat (k - 1) ∧
    (∀ i < k, 0 ≤ T'.epsJ Cε i ∧ T'.epsJ Cε i ≤ 2.7e-8) ∧ T.Aflat 0 = T.base.A0 := by
  have hk := hD.hk
  have hSR := hD.state.1
  have hκ := hD.kpos
  obtain ⟨-, hAflat0, hκA0⟩ := WindowKit.child_sweep_band_aux_kappa T k Cg hD.state
  have hagree := WindowKit.child_sweep_band_aux_agree T T' k hrun.1 hSR.t_mono
  have htk : T'.t k = T.t k := (hagree k le_rfl).2.2.2.2.2
  have ht0D : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have htkm1 : T.t (k - 1) < T.t k :=
    hSR.t_mono (show k - 1 ∈ {i : ℕ | i ≤ k} by change k - 1 ≤ k; omega) (show k ∈
      {i : ℕ | i ≤ k} by
      change k ≤ k; exact le_rfl) (by omega)
  have htInk : T'.tIn k = T.t (k - 1) := by
    change T'.t (k - 1) = _; exact (hagree (k - 1) (by omega)).2.2.2.2.2
  have htInk1 : T'.tIn (k + 1) = T.t k := by cas
  obtain ⟨_, hPDE, _⟩ := hrec ts ⟨hts.1, le_rfl⟩
  have hAflat_pos : ∀ i ≤ k, 0 < T'.Aflat i := by
    intro i hi; rw [(hagree i hi).2.2.1]; exact hSR.Aflat_pos i hi
  have hψk : 0 < T'.psi0 k ∧ T'.psi0 k ≤ 0.01 := by
    obtain ⟨⟨Rk, -, -, Kk, -, hGk, -⟩, -⟩ := hPDE k hk le_rfl
    exact ⟨hGk.psi0_pos, hGk.psi0_le⟩
  have hfr : 0 < T.frakA k := by unfold TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos k le_rfl)
  have hρ : 0 < T.rho k := by
    unfold TowerData.rho; exact div_pos (hSR.Aflat_pos k le_rfl) (hSR.Aflat_pos (k - 1) (by omega))
  have hψ0 : 0 < T'.psi0 (k + 1) := (steerSched_pos T k hfr hρ (T'.P (k + 1)) hrun.2.2.1).2
  have hσpos : 0 < T'.sigmaFlat (k - 1) :=
    Real.sqrt_pos.2 (mul_pos hκ (hAflat_pos (k - 1) (by omega)))
  have hsqσ : ∀ i, T'.sigmaFlat i = Real.sqrt κ * Real.sqrt (T'.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hladder := WindowKit.geometric_ladder_sums (fun i ↦ T'.Aflat i) k hk
      (fun i hi ↦ hAflat_pos i hi)
    (fun i h1 h2 ↦ by
      have hρ := hSR.S7_rho i h1 h2
      change (1e10 : ℝ) * T'.Aflat (i - 1) ≤ T'.Aflat i
      rw [(hagree i h2).2.2.1, (hagree (i - 1) (by omega)).2.2.1]
      unfold TowerData.rho at hρ
      rw [le_div_iff₀ (hSR.Aflat_pos (i - 1) (by omega))] at hρ
      exact hρ)
  have hsumσ : ∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i ≤ 1.1e-5 * T'.sigmaFlat (k - 1) := by
    have h := mul_le_mul_of_nonneg_left hladder.2 (Real.sqrt_nonneg κ)
    rw [Finset.mul_sum] at h
    simp_rw [hsqσ]
    calc ∑ i ∈ Finset.range (k - 1), Real.sqrt κ * Real.sqrt (T'.Aflat i)
        ≤ Real.sqrt κ * (1.1e-5 * Real.sqrt (T'.Aflat (k - 1))) := h
      _ = 1.1e-5 * (Real.sqrt κ * Real.sqrt (T'.Aflat (k - 1))) := by ring
  have hepsJ : ∀ i ≤ k, T'.epsJ Cε i = T.epsJ Cε i := by
    intro i hi
    unfold TowerData.epsJ TowerData.gaugeJ
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), (hagree i hi).2.1,
          (hrun.1.params i hi).1]
  obtain ⟨hab1, hab2⟩ := hD.abs10
  have hεold : ∀ i < k, 0 ≤ T'.epsJ Cε i ∧ T'.epsJ Cε i ≤ 2.7e-8 := by
    intro i hi
    rw [hepsJ i hi.le]
    refine ⟨(hab1 i (by omega)).1, (hab2 i (by omega)).trans ?_⟩
    have h2 : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    nlinarith
  have hεk : T'.epsJ Cε k * T'.sigmaFlat k ≤ 1e-5 * T'.sigmaFlat (k - 1) := by
    obtain ⟨hε0, hε⟩ := hab1 k le_rfl
    rw [hepsJ k le_rfl]
    have hρ10 : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk le_rfl
    have hσk : T'.sigmaFlat k = T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k) := by
      rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul (hAflat_pos (k - 1) (by omega)).le]
      congr 2
      rw [(hagree k le_rfl).2.2.1, (hagree (k - 1) (by omega)).2.2.1]
      unfold TowerData.rho
      field_simp [(hSR.Aflat_pos (k - 1) (by omega)).ne']
    have hε' : T.epsJ Cε k ≤ 2.7e-4 * T.psi0Sched (k + 1) ^ 2 := by
      refine hε.trans ?_
      have he : Real.exp (-0.05) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have he0 : 0 < Real.exp (-0.05) := Real.exp_pos _
      have : (Real.exp (-0.05) * T.psi0Sched (k + 1)) ^ 2 ≤ T.psi0Sched (k + 1) ^ 2 := by
        rw [mul_pow]; nlinarith [pow_le_one₀ he0.le he (n := 2)]
      nlinarith
    have hψeq : T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA (k + 1 - 1) ^
        (-(1 / 3 : ℝ)) := rfl
    rw [Nat.add_sub_cancel] at hψeq
    have hbudget : T.epsJ Cε k * Real.sqrt (T.rho k) ≤ 1e-5 := by
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have hk1' : k = 1 := by omega
        have hsteer : T.steerSched (k + 1) = 0.45 / Real.sqrt 2 := by
          unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left (by omega)]
        rw [hsteer] at hψeq
        have hρ1 := hSR.S7_rho1
        have hρpos : 0 < T.rho k := hρ
        have hA1 : Real.exp (-1e-6) * 1e5 * T.rho k ≤ T.frakA k := by
          have hfr' : T.frakA k = κ * T.Aflat 0 * T.rho k := by
            unfold TowerData.frakA TowerData.rho; rw [hk1']
            field_simp [(hSR.Aflat_pos 0 (by omega)).ne']
          rw [hfr']
          have h1 := Real.exp_pos (-1e-6)
          have h2 : Real.exp (-1e-6) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left hκA0 (mul_nonneg h1.le hρpos.le),
            mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1e5 * T.rho k)]
        have hρbig : (2.8e23 : ℝ) ≤ T.rho k := by
          rw [hk1']
          refine le_trans ?_ hρ1
          have h5 : (1 : ℝ) ≤ κ * T.base.A0 / 1e5 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1e5), one_mul]
            simpa only [hAflat0] using hκA0
          nlinarith [one_le_pow₀ (n := 2) h5]
        exact (WindowKit.window_jet_budget (T.epsJ Cε k) (T.psi0Sched (k + 1)) (T.rho k)
            (T.frakA k) (T.frakA k)
          hε' (Or.inr ⟨hA1, hρbig, hψeq⟩)).1
      · have hsteer : T.steerSched (k + 1) =
            55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) := by
          unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega)]; simp
        rw [hsteer] at hψeq
        have hAm : Real.exp (-1e-6) * T.frakA k ≤ T.frakA k := by cas
        exact (WindowKit.window_jet_budget (T.epsJ Cε k) (T.psi0Sched (k + 1)) (T.rho k)
            (T.frakA k) (T.frakA k)
          hε' (Or.inl ⟨hfr, hAm, hρ10, by rw [hψeq]⟩)).1
    rw [hσk]
    calc T.epsJ Cε k * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k))
        = (T.epsJ Cε k * Real.sqrt (T.rho k)) * T'.sigmaFlat (k - 1) := by ring
      _ ≤ 1e-5 * T'.sigmaFlat (k - 1) := mul_le_mul_of_nonneg_right hbudget hσpos.le
  exact ⟨hκ, hk, htk, ht0D, hts.1, hts.2, htInk1, htInk, htkm1,
    fun i hi ↦ ⟨hAflat_pos i hi, (hagree i hi).2.2.1, (hagree i hi).2.2.2.2.2,
      (hagree i hi).2.2.2.1,
      fun t' ht' ↦ ((hagree i hi).1 t' ht').1⟩,
    hsumσ, hεk, hψk, hψ0, hσpos, hεold, hAflat0⟩

/-- On the free window the parent's tilt is zero. -/
private theorem chain_drive_window_aux_tilt00 {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s) :
    ∀ t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), T'.tauTilt k t = 0 := by
  obtain ⟨_, hk, _, ht0D, htks, htst, _, _, _, _, -, -, -, -, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  set S := min ts (T'.manStart (k + 1))
  have hSge : T.t k ≤ S := le_min htks ht0D.le
  have hSts : S ≤ ts := min_le_left _ _
  have hSms : S ≤ T'.manStart (k + 1) := min_le_right _ _
  have hSt1 : S ≤ t₁ := hSts.trans htst
  have htk0 : 0 < T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
      (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
  have hdiffS : DifferentiableAt ℝ T'.ψ S := by
    obtain ⟨-, hd1, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le hSt1 with h1 | h1
    · rw [h1]; exact hd1
    · have hc : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
      exact (hc.differentiableOn (by norm_num) S ⟨htk0.le.trans hSge, h1.le⟩).differentiableAt
        (Icc_mem_nhds (lt_of_lt_of_le htk0 hSge) h1)
  have hrunS : IsPartialRun T T' k c βnext S :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ S hrun hSR.t_mono.monotoneOn
      ⟨hSge, hSt1⟩ hdiffS
  obtain ⟨-, hPDE, -⟩ := hrec S ⟨hSge, hSts⟩
  obtain ⟨⟨Rk, -, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  have hpe : ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) S,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) S) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) S, |T'.ψ t' - ψref t'| < Real.pi / 2 := by
    refine ⟨T'.ψ, rfl, fun t' ht' ↦ ?_, fun t' _ ↦ by rw [sub_self, abs_zero]; positivity⟩
    have hteq : t' = T'.manStart (k + 1) := le_antisymm (ht'.2.trans hSms) ht'.1
    have hlaw := hrunS.2.2.2.2.2.2.2.2.1 t' ⟨by rw [hteq]; exact ht0D.le,
        le_min ht'.2 (by rw [hteq])⟩
    refine hlaw.mono ?_
    rw [min_eq_left hSms]
    exact Icc_subset_Icc ht0D.le le_rfl
  have h := (lever_tilt_eq_excursion T T' k hk c βnext S hrunS Cg hD.state hHk.wf hpe).1
  intro t ht
  exact h t ⟨ht.1, by rw [min_eq_left hSms]; exact ht.2⟩

/-- On the free window the parent stays parked: `whatD = 0`, `Omega = 0`, and its growth constant.
-/
theorem chain_drive_window_aux_shear {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s) :
    ∀ t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))),
      T'.whatD k t = 0 ∧ T'.Omega k t = 0 ∧ T'.growth k t = T'.growth k (T.t k) := by
  obtain ⟨hκ, hk, _, ht0D, htks, _, _, htInk, htkm1, _, -, -, -, -, -, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hk0 : k ≠ 0 := by omega
  set S := min ts (T'.manStart (k + 1))
  have hSge : T.t k ≤ S := le_min htks ht0D.le
  have hSts : S ≤ ts := min_le_left _ _
  have hτ0 : ∀ t ∈ Icc (T.t k) S, T'.tauTilt k t = 0 := fun t ht ↦
    chain_drive_window_aux_tilt00 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  obtain ⟨_, hPDE, -⟩ := hrec S ⟨hSge, hSts⟩
  obtain ⟨⟨Rk, hRk, -, Kk, _, -⟩, -⟩ := hPDE k hk le_rfl
  have hb0 : ∀ t ∈ Icc (T.t k) S, Rk.b t = 0 := by
    intro t ht
    rw [WindowKit.lever_shear_zero_on_window_aux_b T' k hk S t Rk hRk
        ⟨by rw [htInk]; exact htkm1.le.trans ht.1, ht.2⟩]
    exact WindowKit.lever_shear_zero_on_window_aux_vertical (T'.xiN k t) (hτ0 t ht)
  have hode := WindowKit.lever_shear_zero_on_window_aux_ode T' k S Rk hRk
      (by rw [htInk]; exact htkm1.le.trans hSge)
  rw [htInk] at hode
  have hW0 : T'.whatD k (T.t k) = 0 := by
    have hΩ := hSR.S1_sign.2
    obtain ⟨R₀, hR₀, -, K₀, -, hG₀, -⟩ := hD.state.2.kin k hk le_rfl
    have hA4 : 1 ≤ T.Aflat4 k := by
      have h := hG₀.Aflat.1
      have : (T.bg k (T.t k)).Aflat = T.Aflat4 k := by
        simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G,
            TowerData.bg, min_self,
          min_eq_left (show T.tIn k ≤ T.t k from htkm1.le)]
      rwa [this] at h
    have hnu : 0 < T.nu k := by
      unfold TowerData.nu
      refine mul_pos ?_ (Real.sqrt_pos.2 (div_pos hκ (by linarith)))
      unfold TowerData.N; rw [ite_eq_right hk0]; exact Real.exp_pos _
    have hramp : T.ramp k (T.t k) = 1 := by
      unfold TowerData.ramp
      apply Pr.hw.one
      have hre := hSR.ramp_end k hk le_rfl
      have hNpos : 0 < T.N (k - 1) := by
        unfold TowerData.N; split_ifs
        · exact T.base.N0_pos
        · exact Real.exp_pos _
      have h1 : (T.N (k - 1))⁻¹ ≤ T.t k - T.tIn k := by linarith
      calc (1 : ℝ) = T.N (k - 1) * (T.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNpos.ne']
        _ ≤ T.N (k - 1) * (T.t k - T.tIn k) := mul_le_mul_of_nonneg_left h1 hNpos.le
    have hseed : 0 < (T.P k).thetaSeed := by
      unfold LayerParams.thetaSeed LayerParams.N; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
    unfold TowerData.Omega at hΩ
    rw [ite_eq_right hk0, hramp] at hΩ
    unfold TowerData.sgnAmp at hΩ
    have hT : T.whatD k (T.t k) = 0 := by
      have h1 : T.nu k * ((T.P k).thetaSeed * T.whatD k (T.t k)) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hnu.ne'
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hseed.ne'
        · exact h'
    have hwhat : T'.whatD k (T.t k) = T.whatD k (T.t k) := by
      unfold TowerData.whatD
      rw [htInk, show T.tIn k = T.t (k - 1) from rfl,
        (hrun.1.kin k le_rfl (T.t (k - 1)) htkm1.le (T.t k) le_rfl).2]
    rw [hwhat, hT]
  have hWc : ContinuousOn (T'.whatD k) (Icc (T.t k) S) :=
    fun t ht ↦ ((hode t ⟨htkm1.le.trans ht.1, ht.2⟩).2.continuousWithinAt).mono
      (Icc_subset_Icc htkm1.le le_rfl)
  have hWzero : ∀ t ∈ Icc (T.t k) S, T'.whatD k t = 0 := by
    have h := constant_of_has_deriv_right_zero hWc (fun x hx ↦ by
      have hd := (hode x ⟨htkm1.le.trans hx.1, hx.2.le⟩).2
      rw [hb0 x ⟨hx.1, hx.2.le⟩, mul_zero, zero_mul] at hd
      exact hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
        (Icc_subset_Icc (htkm1.le.trans hx.1) le_rfl)))
    intro t ht; rw [h t ht, hW0]
  have hGc : ContinuousOn (T'.growth k) (Icc (T.t k) S) :=
    fun t ht ↦ ((hode t ⟨htkm1.le.trans ht.1, ht.2⟩).1.continuousWithinAt).mono
      (Icc_subset_Icc htkm1.le le_rfl)
  have hGconst := constant_of_has_deriv_right_zero hGc (fun x hx ↦ by
    have hd := (hode x ⟨htkm1.le.trans hx.1, hx.2.le⟩).1
    rw [hWzero x ⟨hx.1, hx.2.le⟩, mul_zero] at hd
    exact hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
      (Icc_subset_Icc (htkm1.le.trans hx.1) le_rfl)))
  intro t ht
  refine ⟨hWzero t ht, ?_, hGconst t ht⟩
  unfold TowerData.Omega
  rw [ite_eq_right hk0, hWzero t ht]; ring

/-- The geometric facts of the free window: the older unit wave vectors in terms of their tilts,
`childZ < 1` before the manoeuvre, `childZ = -1` at `t k`, and `childZ` the child's slope. -/
theorem chain_drive_window_aux_facts0 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (t : ℝ) (ht : t ∈ Icc (T.t k) (min ts (T'.manStart (k + 1)))) :
    T'.tauTilt k t = 0 ∧ T'.xiN k t = (T'.xiN k t 1) • e 1 ∧ 0 < T'.xiN k t 1 ∧
    (T'.bg (k + 1) ts).D t = T'.Dlt k t + fderiv ℝ (T'.uL k t) 0 ∧
    (T'.bg k (min ts (T'.manStart (k + 1)))).D t = T'.Dlt k t ∧
    (T'.Omega k t = 0 → ‖fderiv ℝ (T'.uL k t) 0‖ ≤ T'.epsJ Cε k * T'.sigmaFlat k) ∧
    ‖T'.Dlt k t - TowerEstimates.TowerData.DM T' k t‖ ≤ ∑ i ∈ Finset.range k,
      T'.epsJ Cε i * T'.sigmaFlat i ∧
    (|T'.Omega (k - 1) t| ≤ 2.64 * T'.sigmaFlat (k - 1) ∧
      2.1199 * T'.sigmaFlat (k - 1) ≤ T'.Omega (k - 1) t) ∧
    (∀ i, i + 2 ≤ k → |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i) ∧
    (0 ≤ T'.tauTilt (k - 1) t ∧ T'.tauTilt (k - 1) t ≤ 0.00312) ∧
    ((unitVec (T'.xi (k - 1) t)) 1 = Real.cos (T'.tauTilt (k - 1) t) ∧
      (unitVec (T'.xi (k - 1) t)) 0 = -Real.sin (T'.tauTilt (k - 1) t)) ∧
    (t < T'.manStart (k + 1) → T'.childZ k t < 1) ∧ T'.childZ k (T.t k) = -1 ∧
    (0 < T'.xiN (k + 1) t 0 → T'.childZ k t = T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0) := by
  obtain ⟨hκ, hk, htk, _, _, htst, _, _, _, hlay, _, _, hψk, hψ0, _, _, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htts : t ≤ ts := le_trans ht.2 (min_le_left _ _)
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := by
    intro i j hij hjk
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk)
      (show j ∈ {l : ℕ | l ≤ k} from show j ≤ k from hjk) hij
  obtain ⟨hSCt, _, hSJt⟩ := hrec t ⟨ht.1, htts⟩
  have hτ0 : T'.tauTilt k t = 0 :=
    chain_drive_window_aux_tilt00 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec t ht
  have hAk := (hSCt.2.2.2.2.1 t ⟨ht.1, le_rfl⟩).1
  have hxi_ne : T'.xiN k t ≠ 0 := by
    intro hzero
    have h2 : T'.Agrad k t = 0 := by
      unfold TowerData.Agrad TowerData.xi; rw [hzero, smul_zero, norm_zero, mul_zero]
    rw [h2, zero_div] at hAk
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  obtain ⟨hx0, hy⟩ := WindowKit.child_sweep_band_aux_vertical (T'.xiN k t) hxi_ne hτ0
  have hvert : T'.xiN k t = (T'.xiN k t 1) • e 1 := by ext i; fin_cases i <;> simp [e, hx0]
  have hdiffu : ∀ i ≤ k, DifferentiableAt ℝ (T'.uL i t) 0 := fun i hi ↦ (hSJt i hi).diffu
  obtain ⟨hsplit, hDk⟩ := WindowKit.child_sweep_band_aux_D_split T' k ts
      (min ts (T'.manStart (k + 1))) t htts ht.2 hdiffu
  rw [hDk] at hsplit
  have hEk : T'.Omega k t = 0 → ‖fderiv ℝ (T'.uL k t) 0‖ ≤ T'.epsJ Cε k * T'.sigmaFlat k := by
    intro hΩ0
    have h := (hSJt k le_rfl).vel
    rw [hΩ0, zero_smul, sub_zero] at h; exact h
  have hErr :=
    (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) k t
      (fun i' hi' ↦ hSJt i' hi'.le)).1
  have hWB : T'.WindowsBcore (k - 1) (T'.tIn (k - 1)) t := hSCt.2.1 (k - 1) (by omega)
  have htIn_le : T'.tIn (k - 1) ≤ T'.t k := by
    change T'.t (k - 1 - 1) ≤ T'.t k; exact hmono _ _ (by omega) le_rfl
  have htk_le : T'.t k ≤ t := by rw [htk]; exact ht.1
  have hclock : T'.clock (k - 1) t ∈ Icc (2.12 : ℝ) 2.467 := by
    have := hWB.clock t ⟨htIn_le.trans htk_le, le_rfl⟩ (by rw [hk1]; exact htk_le)
    exact this
  have hgradk : Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad (k - 1) (T'.t (k - 1 + 1)) / T'.Aflat (k - 1) ∧
      T'.Agrad (k - 1) (T'.t (k - 1 + 1)) / T'.Aflat (k - 1) ≤ Real.exp 0.123 := by
    rw [hk1]
    exact hWB.grad (T'.t k) ⟨htIn_le, htk_le⟩ (hmono _ _ (by omega) le_rfl)
  have hΩlever := WindowKit.child_sweep_band_aux_Omega T' hκ (k - 1) t
      (hlay (k - 1) (by omega)).1 hclock hgradk
  have hΩold : ∀ i, i + 2 ≤ k → |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i := by
    intro i hi
    have hW := (hSCt.1 i hi).toWindowsBcore
    have hti1 : T'.t (i + 1) ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
    have htIni : T'.tIn i ≤ T'.t (i + 1) := by
      change T'.t (i - 1) ≤ _; exact hmono _ _ (by omega) (by omega)
    exact (WindowKit.child_sweep_band_aux_Omega T' hκ i t (hlay i (by omega)).1
      (hW.clock t ⟨htIni.trans hti1, le_rfl⟩ hti1)
      (hW.grad (T'.t (i + 1)) ⟨htIni, hti1⟩ (hmono _ _ (by omega) (by omega)))).1
  have hδ : T'.delta (k - 1) t = T'.tauTilt (k - 1) t := by
    have := WindowKit.child_sweep_band_aux_delta T' (k - 1) t _ hy (by rw [hk1]; exact hvert)
    exact this
  have hτ : 0 ≤ T'.tauTilt (k - 1) t ∧ T'.tauTilt (k - 1) t ≤ 0.00312 := by
    have ha := hWB.angle t ⟨htIn_le.trans htk_le, le_rfl⟩ (by rw [hk1]; exact htk_le)
    rw [hk1, hδ] at ha
    obtain ⟨h1, h2⟩ := ha
    constructor
    · nlinarith [hψk.1]
    · nlinarith [hψk.1, hψk.2]
  have hxik_ne : T'.xi (k - 1) t ≠ 0 := by
    intro hzero
    have h1 :=
      (hWB.grad t ⟨htIn_le.trans htk_le, le_rfl⟩ ((hmono _ _ (by omega) le_rfl).trans htk_le)).1
    have h2 : T'.Agrad (k - 1) t = 0 := by unfold TowerData.Agrad; rw [hzero, norm_zero, mul_zero]
    rw [h2, zero_div] at h1
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  have hunit : ‖unitVec (T'.xi (k - 1) t)‖ = 1 := by
    unfold unitVec
    rw [norm_smul, one_div, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hxik_ne)]
  have htrig := WindowKit.child_sweep_band_aux_trig (unitVec (T'.xi (k - 1) t)) hunit
  have harg : Complex.arg ((⟨(unitVec (T'.xi (k - 1) t)) 0, (unitVec (T'.xi (k - 1) t)) 1⟩ : ℂ) *
      (starRingEnd ℂ) Complex.I) = T'.tauTilt (k - 1) t := by
    have hN : 0 < T'.N (k - 1) := by
      unfold TowerData.N
      split_ifs with h0
      · rw [hrun.1.base]; exact T.base.N0_pos
      · exact Real.exp_pos _
    have hc : 0 < T'.N (k - 1) / ‖T'.xi (k - 1) t‖ := div_pos hN (norm_pos_iff.2 hxik_ne)
    have hv : unitVec (T'.xi (k - 1) t) =
        (T'.N (k - 1) / ‖T'.xi (k - 1) t‖) • T'.xiN (k - 1) t := by
      unfold unitVec TowerData.xi; rw [smul_smul]; congr 1; field_simp
    unfold TowerData.tauTilt TowerData.zc
    rw [hv]
    have hce : (⟨((T'.N (k - 1) / ‖T'.xi (k - 1) t‖) • T'.xiN (k - 1) t) 0,
        ((T'.N (k - 1) / ‖T'.xi (k - 1) t‖) • T'.xiN (k - 1) t) 1⟩ : ℂ) =
        ((T'.N (k - 1) / ‖T'.xi (k - 1) t‖ : ℝ) : ℂ) *
          (⟨T'.xiN (k - 1) t 0, T'.xiN (k - 1) t 1⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [hce, mul_assoc]
    exact Complex.arg_real_mul _ hc
  rw [harg] at htrig
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hz1 : t < T'.manStart (k + 1) → T'.childZ k t < 1 := by
    intro hlt
    have h := hrun.2.2.2.2.2.2.1 hk t ⟨ht.1, htts.trans htst⟩ hlt
    rw [hX, one_mul] at h
    unfold TowerData.childZ
    rwa [div_lt_one hψ0]
  have hz0 : T'.childZ k (T.t k) = -1 := by
    have h := hrun.2.2.2.2.2.1
    rw [hX, one_mul] at h
    unfold TowerData.childZ; rw [h, neg_div, div_self hψ0.ne']
  have hz : 0 < T'.xiN (k + 1) t 0 →
      T'.childZ k t = T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0 := fun _ ↦
    child_sweep_band_aux_childZ T' k t _ hy hvert hψ0.ne'
  exact ⟨hτ0, hvert, hy, hsplit, hDk, hEk, hErr, hΩlever, hΩold, hτ, htrig, hz1, hz0, hz⟩

/-- After the manoeuvre start the slow clock is nonnegative and increasing. -/
theorem chain_drive_classfacts_aux_slow {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (hϖ : 0 < T'.varpiS k)
    (u v : ℝ) (hu : T'.manStart (k + 1) ≤ u) (huv : u ≤ v) :
    0 ≤ T'.slow k u ∧ T'.slow k u ≤ T'.slow k v := by
  unfold TowerData.slow
  have h : T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) = T'.varpiS k := rfl
  rw [h]
  exact ⟨mul_nonneg hϖ.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hϖ.le⟩

/-- The steering scales, amplitude scales and steering angles of the layers up to stage `k + 1`. -/
theorem steer_frakA_sizes_of_stage {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (ts : ℝ)
    (hk : 1 ≤ k) (hSR : T.StateCore k)
    (hsz1 : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m)
    (hσ : ∀ i ≤ k, T'.sigmaFlat i = T.sigmaFlat i) (hAk : 0 < T'.Aflat k ∧ T'.Aflat k = T.Aflat k)
    (hψeq' : ∀ i < k, T'.psi0 (i + 1) = T.psi0 (i + 1)) (hψ0 : 0 < T'.psi0 (k + 1))
    (hman : T'.manStart (k + 1) ≤ ts →
      (Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ∧
        T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ≤ Real.exp 0.123) ∧
      T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
        (-(1 / 3 : ℝ))) :
    (∀ m, m ≤ k + 1 → 0 ≤ T.steerSched m ∧ T.steerSched m ≤ 0.3182) ∧
    (∀ i, i ≤ k → (1e5 : ℝ) ≤ T.frakA i ∧ T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧
      (1 ≤ i → (1e10 : ℝ) * T.frakA (i - 1) ≤ T.frakA i)) ∧
    (∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069 ∧
      T'.sigmaFlat i * T'.psi0 (i + 1) ^ 2 ≤ 0.1014 * T.frakA i ^ (-(1 / 6 : ℝ))) ∧
    (T'.manStart (k + 1) ≤ ts → 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1e-3 ∧
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) * T'.psi0 (k + 1) ^ 2 ≤
        0.1085 * T.frakA k ^ (-(1 / 6 : ℝ)) ∧
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤ 1.07 * T'.sigmaFlat k) ∧
    (∑ i ∈ Finset.range (k + 1), T.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
  have hκ : 0 < κ := hSR.kappa_pos
  obtain ⟨fA, ρ, hG, hfA, _, hθ⟩ := TowerEstimates.TowerData.schedule_prefix T k hSR
  obtain ⟨hA5, hgrow, -, -, hsmall, hnn⟩ := Schedule.steer_small_facts_aux fA ρ hG
  have hθb : ∀ m, m ≤ k + 1 → 0 ≤ T.steerSched m ∧ T.steerSched m ≤ 0.3182 := by
    intro m hm
    rw [← hθ m hm]
    refine ⟨hnn m, ?_⟩
    by_cases h2 : m ≤ 2
    · unfold Schedule.steerR; rw [ite_eq_left h2]
      have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
      rw [div_le_iff₀ (by positivity)]; nlinarith
    · have := hsmall (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      linarith
  have hfrak : ∀ i, i ≤ k → (1e5 : ℝ) ≤ T.frakA i ∧ T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧
      (1 ≤ i → (1e10 : ℝ) * T.frakA (i - 1) ≤ T.frakA i) := by
    intro i hi
    refine ⟨by rw [← hfA i hi]; exact hA5 i, ?_, fun h1 ↦ by
      rw [← hfA i hi, ← hfA (i - 1) (by omega)]; exact hgrow i h1⟩
    rw [hσ i hi]; unfold TowerData.sigmaFlat TowerData.frakA; rfl
  have hprod : ∀ (a θ ψ c : ℝ), 1e5 ≤ a → 0 ≤ θ → θ ≤ 0.3182 → 0 ≤ ψ → 0 < c →
      ψ ≤ c * (θ * a ^ (-(1 / 3 : ℝ))) → Real.sqrt a * ψ ^ 2 ≤
        c ^ 2 * 0.1013 * a ^ (-(1 / 6 : ℝ)) := by
    intro a θ ψ c ha hθ0 hθ1 hψ0 _ hψ
    have ha0 : 0 < a := by linarith
    have hsq : ψ ^ 2 ≤ (c * (θ * a ^ (-(1 / 3 : ℝ)))) ^ 2 := pow_le_pow_left₀ hψ0 hψ 2
    have hθ2 : θ ^ 2 ≤ 0.1013 := by nlinarith
    have hkey : Real.sqrt a * (a ^ (-(1 / 3 : ℝ))) ^ 2 = a ^ (-(1 / 6 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
      norm_num
    calc Real.sqrt a * ψ ^ 2 ≤ Real.sqrt a * (c * (θ * a ^ (-(1 / 3 : ℝ)))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = c ^ 2 * θ ^ 2 * (Real.sqrt a * (a ^ (-(1 / 3 : ℝ))) ^ 2) := by ring
      _ = c ^ 2 * θ ^ 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hkey]
      _ ≤ c ^ 2 * 0.1013 * a ^ (-(1 / 6 : ℝ)) := by
          have : 0 ≤ a ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg ha0.le _
          have hc2 : 0 ≤ c ^ 2 := sq_nonneg _
          have := mul_le_mul_of_nonneg_left hθ2 (mul_nonneg hc2 this)
          nlinarith
  have hold : ∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069 ∧
      T'.sigmaFlat i * T'.psi0 (i + 1) ^ 2 ≤ 0.1014 * T.frakA i ^ (-(1 / 6 : ℝ)) := by
    intro i hi
    have hpeq : T'.psi0 (i + 1) = T.psi0 (i + 1) := hψeq' i hi
    obtain ⟨hp0, hp1, -, hp2⟩ := hsz1 (i + 1) (by omega) (by omega)
    rw [hpeq]
    refine ⟨hp0, hp1, ?_⟩
    obtain ⟨ha5, hσ, -⟩ := hfrak i hi.le
    rw [hσ]
    have hSched : T.psi0Sched (i + 1) = T.steerSched (i + 1) * T.frakA i ^ (-(1 / 3 : ℝ)) := by rfl
    have he : Real.exp 4e-7 ≤ 1.0000005 := by cega
    have h := hprod (T.frakA i) (T.steerSched (i + 1)) (T.psi0 (i + 1)) 1.0000005 ha5
        (hθb (i + 1) (by omega)).1
      (hθb (i + 1) (by omega)).2 hp0.le (by norm_num) (by
        rw [hSched] at hp2
        refine hp2.trans ?_
        have : 0 ≤ T.steerSched (i + 1) * T.frakA i ^ (-(1 / 3 : ℝ)) :=
          mul_nonneg (hθb (i + 1) (by omega)).1 (Real.rpow_nonneg (by linarith) _)
        nlinarith)
    refine h.trans ?_
    have : 0 ≤ T.frakA i ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
    norm_num
    linarith
  have hnew : T'.manStart (k + 1) ≤ ts → 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1e-3 ∧
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) * T'.psi0 (k + 1) ^ 2 ≤
        0.1085 * T.frakA k ^ (-(1 / 6 : ℝ)) ∧
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤ 1.07 * T'.sigmaFlat k := by
    intro hms
    obtain ⟨⟨hA1, hA2⟩, hψeq⟩ := hman hms
    rw [le_div_iff₀ hAk.1] at hA1
    rw [div_le_iff₀ hAk.1] at hA2
    obtain ⟨ha5, _, hgr⟩ := hfrak k le_rfl
    have hfr : T.frakA k = κ * T'.Aflat k := by rw [hAk.2]; rfl
    have ham_lo : Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
      rw [hfr]; have := mul_le_mul_of_nonneg_left hA1 hκ.le; linarith
    have he1 : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
    have ham999 : 0.999 * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by nlinarith
    have hampos : 0 < κ * T'.Agrad k (T'.manStart (k + 1)) := by linarith
    have hθk := hθb (k + 1) le_rfl
    have hψpos : 0 < T'.psi0 (k + 1) := hψ0
    have h15 : (1e15 : ℝ) ≤ T.frakA k := by
      linarith only [hgr hk, (hfrak (k - 1) (Nat.sub_le k 1)).1]
    have hr : (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) ≤
        (9.99e14 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    have hnum : (9.99e14 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1.002e-5 := by cega
    have hψle : T'.psi0 (k + 1) ≤ 1e-3 := by
      rw [hψeq]
      calc T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ))
          ≤ 0.3182 * 1.002e-5 :=
            mul_le_mul hθk.2 (hr.trans hnum) (Real.rpow_nonneg hampos.le _) (by norm_num)
        _ ≤ 1e-3 := by norm_num
    have hp := hprod (κ * T'.Agrad k (T'.manStart (k + 1))) (T.steerSched (k + 1))
        (T'.psi0 (k + 1)) 1
      (by linarith) hθk.1 hθk.2 hψpos.le one_pos (by rw [hψeq, one_mul])
    have hmono : (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 6 : ℝ)) ≤
        (0.999 * T.frakA k) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) ham999 (by norm_num)
    have hsplit : (0.999 * T.frakA k) ^ (-(1 / 6 : ℝ)) = (0.999 : ℝ) ^ (-(1 / 6 : ℝ)) * T.frakA k ^
        (-(1 / 6 : ℝ)) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h999 : (0.999 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1.00021 := by cega
    have hfr6 : 0 ≤ T.frakA k ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
    refine ⟨hψpos, hψle, ?_, ?_⟩
    · calc Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) * T'.psi0 (k + 1) ^ 2
          ≤ 1 ^ 2 * 0.1013 * (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 6 : ℝ)) := hp
        _ ≤ 0.1013 * (1.00021 * T.frakA k ^ (-(1 / 6 : ℝ))) := by
            rw [one_pow, one_mul]
            refine mul_le_mul_of_nonneg_left (hmono.trans ?_) (by norm_num)
            rw [hsplit]; exact mul_le_mul_of_nonneg_right h999 hfr6
        _ ≤ 0.1085 * T.frakA k ^ (-(1 / 6 : ℝ)) := by linarith
    · have hexp1 : Real.exp (0.123 / 2) ≤ 1.07 := by cega
      calc Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤
            Real.sqrt (κ * (Real.exp 0.123 * T'.Aflat k)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA2 hκ.le)
        _ = Real.exp (0.123 / 2) * T'.sigmaFlat k := by
            unfold TowerData.sigmaFlat
            rw [show κ * (Real.exp 0.123 * T'.Aflat k) =
                Real.exp (0.123 / 2) ^ 2 * (κ * T'.Aflat k) by
              rw [sq, ← Real.exp_add]; ring_nf]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
        _ ≤ 1.07 * T'.sigmaFlat k := mul_le_mul_of_nonneg_right hexp1 (Real.sqrt_nonneg _)
  have hsum : (∑ i ∈ Finset.range (k + 1), T.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
    have hterm : ∀ i, i ≤ k → T.frakA i ^ (-(1 / 6 : ℝ)) ≤ 0.1469 * (0.0216 : ℝ) ^ i := by
      intro i hi
      induction i with
      | zero =>
        have h := (hfrak 0 (Nat.zero_le _)).1
        have h2 : T.frakA 0 ^ (-(1 / 6 : ℝ)) ≤ (1e5 : ℝ) ^ (-(1 / 6 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h (by norm_num)
        have hnum : (1e5 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 0.1469 := by cega
        simpa using h2.trans hnum
      | succ j ih =>
        have ihj := ih (by omega)
        obtain ⟨_, -, hgr⟩ := hfrak (j + 1) hi
        have hg := hgr (by omega)
        rw [Nat.add_sub_cancel] at hg
        have haj : 0 < T.frakA j := by linarith [(hfrak j (by omega)).1]
        have h1 : T.frakA (j + 1) ^ (-(1 / 6 : ℝ)) ≤ (1e10 * T.frakA j) ^ (-(1 / 6 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hg (by norm_num)
        rw [Real.mul_rpow (by norm_num) haj.le] at h1
        have hnum : (1e10 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 0.0216 := by cega
        have hfr6 : 0 ≤ T.frakA j ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg haj.le _
        calc T.frakA (j + 1) ^ (-(1 / 6 : ℝ)) ≤ (1e10 : ℝ) ^ (-(1 / 6 : ℝ)) * T.frakA j ^
              (-(1 / 6 : ℝ)) := h1
          _ ≤ 0.0216 * (0.1469 * 0.0216 ^ j) := mul_le_mul hnum ihj hfr6 (by norm_num)
          _ = 0.1469 * 0.0216 ^ (j + 1) := by rw [pow_succ]; ring
    calc (∑ i ∈ Finset.range (k + 1), T.frakA i ^ (-(1 / 6 : ℝ)))
        ≤ ∑ i ∈ Finset.range (k + 1), 0.1469 * (0.0216 : ℝ) ^ i :=
          Finset.sum_le_sum fun i hi ↦ hterm i (by have := Finset.mem_range.1 hi; omega)
      _ = 0.1469 * ∑ i ∈ Finset.range (k + 1), (0.0216 : ℝ) ^ i := by rw [Finset.mul_sum]
      _ ≤ 0.1469 * (1 / (1 - 0.0216)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have := geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.0216)
              (by norm_num : (0.0216 : ℝ) < 1)
            (m := 0) (n := k + 1)
          simpa using this
      _ ≤ 0.151 := by norm_num
  exact ⟨hθb, hfrak, hold, hnew, hsum⟩

/-- Size bounds on the slow rate and tilts, and `∑ frakA i^(-1/6) ≤ 0.151`. -/
theorem chain_drive_classfacts_aux_sizes0 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s) :
    (∀ m, m ≤ k + 1 → 0 ≤ T.steerSched m ∧ T.steerSched m ≤ 0.3182) ∧
    (∀ i, i ≤ k → (1e5 : ℝ) ≤ T.frakA i ∧ T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧
      (1 ≤ i → (1e10 : ℝ) * T.frakA (i - 1) ≤ T.frakA i)) ∧
    (∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069 ∧
      T'.sigmaFlat i * T'.psi0 (i + 1) ^ 2 ≤ 0.1014 * T.frakA i ^ (-(1 / 6 : ℝ))) ∧
    (T'.manStart (k + 1) ≤ ts → 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1e-3 ∧
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) * T'.psi0 (k + 1) ^ 2 ≤
        0.1085 * T.frakA k ^ (-(1 / 6 : ℝ)) ∧
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤ 1.07 * T'.sigmaFlat k) ∧
    (∑ i ∈ Finset.range (k + 1), T.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
  obtain ⟨hκ, hk, _, ht0D, _, htst, _, _, _, hlay, -, -, -, hψ0, -, -, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  refine steer_frakA_sizes_of_stage T T' k ts hk hD.state.1.toStateCore
    (TowerEstimates.TowerData.schedule_sizes T k Cg hD.state).1 (fun i hi ↦ (hlay i hi).2.2.2.1)
    ⟨(hlay k le_rfl).1, (hlay k le_rfl).2.1⟩ (fun i hi ↦ ?_) hψ0 (fun hms ↦
      ⟨((hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩).1).2.2.2.2.1 (T'.manStart (k + 1))
        ⟨ht0D.le, le_rfl⟩, ?_⟩)
  · change (T'.P (i + 1)).psi0 = (T.P (i + 1)).psi0; rw [(hrun.1.params (i + 1) (by omega)).1]
  · change (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
    rw [hrun.2.2.1, (hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 (hms.trans htst)).1]; rfl

/-- The stirrer of a partial run is differentiable on the stage with continuous derivative. -/
theorem chain_drive_classfacts_aux_diff {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁) :
    (∀ x ∈ Icc (T.t k) ts, DifferentiableAt ℝ T'.ψ x) ∧ 0 < T.t k ∧
    ContinuousOn (deriv T'.ψ) (Icc (T.t k) ts) := by
  have hk := hD.hk
  have hSR := hD.state.1
  have htk0 : 0 < T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
      (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by have := hD.hk; omega)
  have hsmooth : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, hd1, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
  have ht1 : 0 < t₁ := lt_of_lt_of_le htk0 (hts.1.trans hts.2)
  have h1 : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hsmooth.of_le (by norm_cast)
  have hdiff : ∀ x ∈ Icc (T.t k) ts, DifferentiableAt ℝ T'.ψ x := by
    intro x hx
    rcases eq_or_lt_of_le (hx.2.trans hts.2) with hx1 | hx1
    · rw [hx1]; exact hd1
    · have hxint : Icc 0 t₁ ∈ nhds x := Icc_mem_nhds (lt_of_lt_of_le htk0 hx.1) hx1
      exact (h1.differentiableOn (by norm_num) x
          ⟨(htk0.le.trans hx.1), hx1.le⟩).differentiableAt hxint
  refine ⟨hdiff, htk0, ?_⟩
  have hcW : ContinuousOn (derivWithin T'.ψ (Icc 0 t₁)) (Icc 0 t₁) := by
    have h1' : ContDiffOn ℝ (0 + 1) T'.ψ (Icc 0 t₁) := by simpa using h1
    exact ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc ht1)).1 h1').2.2.continuousOn
  refine (hcW.mono (Icc_subset_Icc htk0.le hts.2)).congr (fun x hx ↦ ?_)
  exact ((hdiff x hx).derivWithin
      (uniqueDiffOn_Icc ht1 x ⟨htk0.le.trans hx.1, hx.2.trans hts.2⟩)).symm

end Tower
end BoussinesqBlowup
