/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerData.RunClass
import BoussinesqBlowup.TowerData.Base
public import BoussinesqBlowup.TowerData.Threshold
public import BoussinesqBlowup.TowerData.Escalation
import BoussinesqBlowup.TowerEstimates.Reduced
public import BoussinesqBlowup.StageStep.Window
public import BoussinesqBlowup.Layer.LayerSup
import CAS.CEGA
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.StageStep.Landing.Prefix.LeverTilt
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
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

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `state_transport_aux_dict`: Towers that agree up to stage `k` have the same times, parameters,
  frequencies, readings, increments and sweep separation.
* `chain_drive_classfacts_aux_slow`: After the manoeuvre start the slow clock is nonnegative and
  increasing.
* `steer_frakA_sizes_of_stage`: The steering scales, amplitude scales and steering angles of the
  layers up to stage `k + 1`.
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

end Tower
end BoussinesqBlowup
