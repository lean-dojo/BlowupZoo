/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE

import BoussinesqBlowup.Original.ReducedSystem.LandingWindows
import BoussinesqBlowup.Original.TowerData.RunClass
import BoussinesqBlowup.Original.TowerData.Base
public import BoussinesqBlowup.Original.StageStep.WindowKit
import CAS.CEGA
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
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
# The lever tilt and the manoeuvre conditions

The tilt of the lever equals the excursion of the parent (`lever_tilt_eq_excursion`): on a partial
run the parent's tilt vanishes before the manoeuvre and has derivative `ψ' + Strue k` inside it.
It defines the dressing terms `realLam`, `realRaw` and `realEta` of the child tilt at slow time `s`
and the level, fan and budget conditions of the manoeuvre, `ManoeuvreLevel`, `ManoeuvreFan` and
`ManoeuvreBudget`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer ReducedSystem

/-- Multiplying a vector, read as a complex number, by `conj i` gives real part `v_1`, imaginary
part `-v_0` and the same norm. -/
theorem lever_tilt_eq_excursion_aux_geom (v : R2) :
    ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I).re = v 1 ∧
    ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I).im = -(v 0) ∧
    ‖(⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I‖ = ‖v‖ := by
  refine ⟨by simp [Complex.conj_I], by simp [Complex.conj_I], ?_⟩
  rw [norm_mul, Complex.norm_conj, Complex.norm_I, mul_one, EuclideanSpace.norm_eq,
      Fin.sum_univ_two,
    Complex.norm_eq_sqrt_sq_add_sq]
  simp [Real.norm_eq_abs, sq_abs]

/-- A vector with `v_1 > 0` is nonzero, and its tilt from the vertical lies in the slit plane with
argument of size below `π / 2`. -/
private theorem lever_tilt_eq_excursion_aux_up (v : R2) (h : 0 < v 1) :
    v ≠ 0 ∧ (⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane ∧
    |Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)| < Real.pi / 2 := by
  obtain ⟨hre, -, -⟩ := lever_tilt_eq_excursion_aux_geom v
  refine ⟨fun hv ↦ ?_, Or.inl (by rw [hre]; exact h), ?_⟩
  · rw [hv] at h; simp at h
  · rw [Complex.abs_arg_lt_pi_div_two_iff, hre]; exact Or.inl h

/-- `v_1 = ‖v‖ cos τ` with `τ` the tilt of `v` from the vertical. -/
theorem lever_tilt_eq_excursion_aux_cos (v : R2) (hv : v ≠ 0) :
    v 1 = ‖v‖ * Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) := by
  obtain ⟨hre, -, hn⟩ := lever_tilt_eq_excursion_aux_geom v
  have hw : (⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I ≠ 0 := by
    intro h0; apply hv
    have : ‖v‖ = 0 := by rw [← hn, h0, norm_zero]
    exact norm_eq_zero.1 this
  rw [Complex.cos_arg hw, hn, hre, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hv)]

/-- If the wave vector of layer `m` is transported by `-Bᵀ`, its tilt has derivative
`-⟨ξ̂, B ξ̂^⊥⟩`. -/
theorem lever_tilt_eq_excursion_aux_rate {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (m : ℕ)
    {S : Set ℝ} {u : ℝ}
    {B : R2 →L[ℝ] R2}
    (h : HasDerivWithinAt (T'.xiN m) (-(ContinuousLinearMap.adjoint B (T'.xiN m u))) S u)
    (hs : T'.zc m u * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane) :
    HasDerivWithinAt (T'.tauTilt m)
      (-inner ℝ (unitVec (T'.xiN m u)) (B (perp (unitVec (T'.xiN m u))))) S u := by
  have h0 : T'.xiN m u ≠ 0 := by
    intro h0
    refine Complex.slitPlane_ne_zero hs ?_
    have hz : T'.zc m u = 0 := by
      apply Complex.ext <;> simp [TowerData.zc, h0]
    rw [hz, zero_mul]
  have hz : HasDerivWithinAt (T'.zc m)
      (⟨(-(ContinuousLinearMap.adjoint B (T'.xiN m u))) 0,
        (-(ContinuousLinearMap.adjoint B (T'.xiN m u))) 1⟩ : ℂ)
      S u := TowerEstimates.argRate_mk_hasDerivWithinAt h
  have him := (TowerEstimates.covector_rates h h0).2.1
  have hI : HasDerivWithinAt (fun _ : ℝ ↦ Complex.I) 0 S u := hasDerivWithinAt_const _ _ _
  have hd := TowerEstimates.argRate_mul_conj_hasDerivWithinAt hz hI hs
  unfold TowerData.tauTilt
  refine hd.congr_deriv ?_
  simp only [TowerData.zc] at him ⊢
  rw [him, zero_div, Complex.zero_im, sub_zero]

/-- The rotation rate `-⟨ξ̂, Dlt m ξ̂^⊥⟩` of the wave vector of layer `m` is `ψ' + Strue m`. -/
theorem lever_tilt_eq_excursion_aux_Strue {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (m : ℕ) (u : ℝ)
    (h0 : T'.xiN m u ≠ 0) :
    -inner ℝ (unitVec (T'.xiN m u)) ((T'.Dlt m u) (perp (unitVec (T'.xiN m u)))) =
      deriv T'.ψ u + T'.Strue m u := by
  have h1 := (TowerEstimates.argRate_unit (T'.Dlt m u) (T'.xiN m u) h0).1
  unfold TowerData.Strue
  rw [← h1, perp_perp, smul_neg, sub_neg_eq_add, inner_add_right,
      inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- For `0 < ψ0 < π / 2` the realised over-tilt angle `ψ0 p` is below `π / 2` in size. -/
theorem lever_tilt_eq_excursion_aux_pe_lt (ψ₀ σv D sv : ℝ) (C : ℝ → ℝ) (hψ₀ : 0 < ψ₀)
    (hψ₀' : ψ₀ < Real.pi / 2) (s : ℝ) :
    |ψ₀ * flatRealizedControl ψ₀ σv D sv C s| < Real.pi / 2 := by
  unfold flatRealizedControl
  split_ifs with h1 h2
  · have hm := ReducedSystem.flatStep_monotone.1
    have h0 : 0 ≤ flatStep s := by
      rcases le_or_gt 0 s with h | h
      · calc (0 : ℝ) = flatStep 0 := (ReducedSystem.flatStep_of_nonpos 0 le_rfl).symm
          _ ≤ flatStep s := hm h
      · exact (ReducedSystem.flatStep_of_nonpos s h.le).ge
    have h1' : flatStep s ≤ 1 := by
      rcases le_or_gt s 1 with h | h
      · calc flatStep s ≤ flatStep 1 := hm h
          _ = 1 := ReducedSystem.flatStep_of_one_le 1 le_rfl
      · exact (ReducedSystem.flatStep_of_one_le s h.le).le
    unfold flatControl
    rw [abs_of_nonneg (mul_nonneg hψ₀.le h0)]
    nlinarith
  · unfold ReducedSystem.flatOverTiltControl
    rw [mul_div_cancel₀ _ hψ₀.ne', abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  · unfold holdControl
    rw [mul_div_cancel₀ _ hψ₀.ne', abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- A partial run that has started its manoeuvre has a reference angle `ψref` that follows the
window law from the manoeuvre start and stays within `π / 2` of the stirrer angle. -/
theorem lever_tilt_eq_excursion_aux_hpe {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (hms : T'.manStart (k + 1) ≤ t₁) (hψ₀ : 0 < T'.psi0 (k + 1))
    (hψ₀' : T'.psi0 (k + 1) < Real.pi / 2) :
    ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, |T'.ψ t' - ψref t'| < Real.pi / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hman, -⟩ := hrun
  obtain ⟨-, ψref, pe, C, SD, hinit, hder, hexc, hrel⟩ := hman hms
  obtain ⟨sv, σv, -, -, -, -, hpe, -⟩ := hexc
  refine ⟨ψref, hinit, hder, fun t' ht' ↦ ?_⟩
  have hslow : 0 ≤ T'.slow k t' := by
    unfold TowerData.slow
    exact mul_nonneg (mul_nonneg hψ₀.le (Real.sqrt_nonneg _)) (by linarith [ht'.1])
  rw [(hrel t' ht').2, add_sub_cancel_left, hpe _ hslow]
  exact lever_tilt_eq_excursion_aux_pe_lt _ _ _ _ _ hψ₀ hψ₀' _

/-- The tilt of layer `k` vanishes before the manoeuvre and follows the excursion after it, for any
velocity gradient `Dk` that transports the frame and turns it at the strain rate `S`. -/
theorem lever_tilt_eq_excursion_of_frame {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (t₁ : ℝ) (S : ℕ → ℝ → ℝ) (Dk : ℝ → R2 →L[ℝ] R2) (hSR : T.StateCore k) (hA : T.AgreesUpTo T' k)
    (hkt₁ : T.t k ≤ t₁) (hkms : T.t k < T'.manStart (k + 1))
    (hwin : ∀ t' ∈ Icc (T.t k) (min t₁ (T'.manStart (k + 1))),
      HasDerivWithinAt T'.ψ (-(S k t')) (Icc (T.t k) (min t₁ (T'.manStart (k + 1)))) t')
    (hsmooth : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₁)) (hdiffk : DifferentiableAt ℝ T'.ψ (T.t k))
    (hdifft₁ : DifferentiableAt ℝ T'.ψ t₁)
    (htrD : T'.tIn k < t₁ → ∀ t ∈ Icc (T'.tIn k) t₁, HasDerivWithinAt (T'.xiN k)
      (-(ContinuousLinearMap.adjoint (Dk t) (T'.xiN k t))) (Icc (T'.tIn k) t₁) t)
    (hDcD : T'.tIn k < t₁ → ContinuousOn (fun u ↦ Dk u) (Icc (T'.tIn k) t₁))
    (hSD : ∀ u ∈ Icc (T'.tIn k) t₁, T'.xiN k u ≠ 0 →
      -inner ℝ (unitVec (T'.xiN k u)) ((Dk u) (perp (unitVec (T'.xiN k u)))) = deriv T'.ψ u + S k u)
    (hpe : ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(S k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, |T'.ψ t' - ψref t'| < Real.pi / 2) :
    (∀ t' ∈ Icc (T.t k) (min t₁ (T'.manStart (k + 1))), T'.tauTilt k t' = 0) ∧
    ContinuousOn (T'.tauTilt k) (Icc (T.t k) t₁) ∧
    (∀ t' ∈ Ioo (T.t k) t₁, HasDerivAt (T'.tauTilt k) (deriv T'.ψ t' + S k t') t') ∧
    (T'.manStart (k + 1) ≤ t₁ → ∀ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) =
      T'.ψ (T'.manStart (k + 1)) →
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(S k t')) (Icc (T'.manStart (k + 1)) t₁) t') →
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, T'.tauTilt k t' = T'.ψ t' - ψref t') := by
  obtain ⟨ψref₀, hψ₀init, hψ₀der, hψ₀bd⟩ := hpe
  set a : ℝ := T.t k with ha_def
  set ms : ℝ := T'.manStart (k + 1)
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have ha0 : 0 ≤ a := by have h := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at h
  have hk0 : k ≠ 0 := by omega
  have htIn' : T'.tIn k = T.tIn k := by unfold TowerData.tIn; exact (hA.times (k - 1) (by omega)).1
  have htIn_lt : T'.tIn k < a := by
    rw [htIn']; unfold TowerData.tIn
    exact hSR.t_mono (by simp) (by simp) (by omega)
  have hxik : T'.xiN k a = T.xiN k a := by
    have hX : T'.X k a = T.X k a := (hA.fields k le_rfl a le_rfl).2.2.2
    simp [TowerData.xiN, hk0, hX]
  have hv0 : T.xiN k a ≠ 0 := by
    intro h0
    have h := (hSR.W3_stretch k hk le_rfl).1
    rw [← ha_def, h0, norm_zero, mul_zero] at h
    linarith
  obtain ⟨_, hsin0, htilt0⟩ := TowerEstimates.tilt_geometry (T.xiN k a) hv0
  have hφ : Complex.arg (⟨T.xiN k a 0, T.xiN k a 1⟩ : ℂ) = Real.pi / 2 := by
    have h := hSR.S1_vertical
    unfold TowerData.phiAng TowerData.zc at h
    rw [← ha_def] at h
    exact h
  have hτa : T'.tauTilt k a = 0 := by
    unfold TowerData.tauTilt TowerData.zc
    rw [hxik, htilt0 (by rw [hφ]; linarith [Real.pi_pos]), hφ]; ring
  have hup_a : 0 < T'.xiN k a 1 := by
    rw [hxik, hsin0, hφ, Real.sin_pi_div_two, mul_one]; exact norm_pos_iff.2 hv0
  rcases hkt₁.lt_or_eq with hab | hab
  swap
  · have hmin : min t₁ ms = a := by rw [← hab]; exact min_eq_left hkms.le
    refine ⟨fun t' ht' ↦ ?_, ?_, fun t' ht' ↦ ?_, fun hms ↦
        absurd (hms.trans_lt (hab ▸ hkms)) (lt_irrefl _)⟩
    · rw [hmin] at ht'; rw [le_antisymm ht'.2 ht'.1]; exact hτa
    · rw [← hab, Icc_self]; exact continuousOn_singleton _ _
    · rw [← hab] at ht'; exact absurd ht'.1 (not_lt.2 ht'.2.le)
  have htr := htrD (htIn_lt.trans hab)
  have hsubI : Icc a t₁ ⊆ Icc (T'.tIn k) t₁ := Icc_subset_Icc htIn_lt.le le_rfl
  have hξc : ContinuousOn (T'.xiN k) (Icc (T'.tIn k) t₁) := fun t ht ↦ (htr t ht).continuousWithinAt
  have hDc := hDcD (htIn_lt.trans hab)
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hDc).isBounded.exists_norm_le
  have hKD : ∀ u ∈ Icc (T'.tIn k) t₁, ‖Dk u‖ ≤ K := fun u hu ↦ hK _ ⟨u, hu, rfl⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hKD a (hsubI ⟨le_rfl, hab.le⟩))
  set v : ℝ → R2 → R2 := fun t x ↦ -(ContinuousLinearMap.adjoint (Dk t) x) with hv_def
  have hLip : ∀ t ∈ Icc (T'.tIn k) t₁, LipschitzOnWith K.toNNReal (v t) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    have hxy : v t x - v t y = ContinuousLinearMap.adjoint (Dk t) (y - x) := by
      simp only [hv_def, map_sub]; abel
    rw [Real.coe_toNNReal _ hK0, dist_eq_norm, dist_eq_norm, hxy]
    calc ‖ContinuousLinearMap.adjoint (Dk t) (y - x)‖
        ≤ ‖ContinuousLinearMap.adjoint (Dk t)‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖x - y‖ := by
          rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (hKD t ht) (norm_nonneg _)
  have hnv : ∀ u ∈ Icc a t₁, T'.xiN k u ≠ 0 := by
    intro u hu hzero
    have hau : a ≤ u := hu.1
    have heq : EqOn (T'.xiN k) (fun _ ↦ (0 : R2)) (Icc a u) := by
      refine ODE_solution_unique_of_mem_Icc_left (v := v) (s := fun _ ↦ univ) (K := K.toNNReal)
        (fun t ht ↦ hLip t ⟨(htIn_lt.trans ht.1).le, ht.2.trans hu.2⟩)
        (hξc.mono (Icc_subset_Icc htIn_lt.le hu.2)) (fun t ht ↦ ?_) (fun _ _ ↦ mem_univ _)
        continuousOn_const (fun t _ ↦ ?_) (fun _ _ ↦ mem_univ _) (by simpa using hzero)
      · have htI : t ∈ Icc (T'.tIn k) t₁ := ⟨(htIn_lt.trans ht.1).le, ht.2.trans hu.2⟩
        exact (htr t htI).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsLE (htIn_lt.trans ht.1)) (Icc_subset_Icc le_rfl htI.2))
      · have : v t 0 = 0 := by simp [hv_def]
        rw [this]; exact hasDerivWithinAt_const _ _ _
    exact hv0 (by rw [← hxik]; exact heq ⟨le_rfl, hau⟩)
  have hψdiff : ∀ u ∈ Icc a t₁, DifferentiableAt ℝ T'.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; exact hdiffk
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u ⟨ha0.trans hu.1, hu.2⟩).differentiableAt
      (Icc_mem_nhds (ha0.trans_lt h1) h2)
  have hmlt : a < min t₁ ms := lt_min hab hkms
  have hψ' : ∀ u ∈ Icc a (min t₁ ms), deriv T'.ψ u = -(S k u) := by
    intro u hu
    have h1 : HasDerivWithinAt T'.ψ (deriv T'.ψ u) (Icc a (min t₁ ms)) u :=
      (hψdiff u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩).hasDerivAt.hasDerivWithinAt
    exact (uniqueDiffOn_Icc hmlt u hu).eq_deriv _ h1 (hwin u hu)
  have hcore : ∀ b' ∈ Icc a t₁, (∀ u ∈ Icc a b', 0 < T'.xiN k u 1) →
      (∀ u ∈ Icc a b', HasDerivWithinAt (T'.tauTilt k) (deriv T'.ψ u + S k u) (Icc a b') u) ∧
      (∀ u ∈ Icc a (min b' ms), T'.tauTilt k u = 0) ∧
      (∀ ψref : ℝ → ℝ, ψref ms = T'.ψ ms →
        (∀ t' ∈ Icc ms t₁, HasDerivWithinAt ψref (-(S k t')) (Icc ms t₁) t') →
        ms ≤ b' → ∀ u ∈ Icc ms b', T'.tauTilt k u = T'.ψ u - ψref u) := by
    intro b' hb' hpos
    have hsub' : Icc a b' ⊆ Icc (T'.tIn k) t₁ := Icc_subset_Icc htIn_lt.le hb'.2
    have hE1 : ∀ u ∈ Icc a b',
        HasDerivWithinAt (T'.tauTilt k) (deriv T'.ψ u + S k u) (Icc a b') u := by
      intro u hu
      obtain ⟨h0u, hslit, -⟩ := lever_tilt_eq_excursion_aux_up (T'.xiN k u) (hpos u hu)
      have h := ((htr u (hsub' hu)).mono hsub')
      have hr := lever_tilt_eq_excursion_aux_rate T' k h (by unfold TowerData.zc; exact hslit)
      rw [hSD u (hsub' hu) h0u] at hr
      exact hr
    have hτc : ContinuousOn (T'.tauTilt k) (Icc a b') := fun u hu ↦ (hE1 u hu).continuousWithinAt
    have hwin0 : ∀ u ∈ Icc a (min b' ms), T'.tauTilt k u = 0 := by
      have hsubw : Icc a (min b' ms) ⊆ Icc a b' := Icc_subset_Icc le_rfl (min_le_left _ _)
      have hzero : ∀ u ∈ Icc a (min b' ms),
          HasDerivWithinAt (T'.tauTilt k) 0 (Icc a (min b' ms)) u := by
        intro u hu
        have hu' : u ∈ Icc a (min t₁ ms) := ⟨hu.1, hu.2.trans (min_le_min hb'.2 le_rfl)⟩
        have h := (hE1 u (hsubw hu)).mono hsubw
        rw [hψ' u hu', neg_add_cancel] at h
        exact h
      intro u hu
      rcases eq_or_lt_of_le (hu.1.trans hu.2) with hdeg | _
      · have : u = a := le_antisymm (hdeg ▸ hu.2) hu.1
        rw [this]; exact hτa
      have hc := constant_of_has_deriv_right_zero (hτc.mono hsubw) (fun x hx ↦
        (hzero x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) u hu
      rw [hc]; exact hτa
    refine ⟨hE1, hwin0, fun ψref hinit hder hmsb u hu ↦ ?_⟩
    have hams : a < ms := hkms
    have hsubm : Icc ms b' ⊆ Icc a b' := Icc_subset_Icc hams.le le_rfl
    set h : ℝ → ℝ := fun s ↦ T'.tauTilt k s - (T'.ψ s - ψref s) with hh
    have hψc' : ContinuousOn T'.ψ (Icc ms b') := fun s hs ↦
      (hψdiff s ⟨hams.le.trans hs.1, hs.2.trans hb'.2⟩).continuousAt.continuousWithinAt
    have hrefc : ContinuousOn ψref (Icc ms b') := fun s hs ↦
      ((hder s ⟨hs.1, hs.2.trans hb'.2⟩).continuousWithinAt).mono (Icc_subset_Icc le_rfl hb'.2)
    have hhc : ContinuousOn h (Icc ms b') := (hτc.mono hsubm).sub (hψc'.sub hrefc)
    have hhd : ∀ s ∈ Icc ms b', HasDerivWithinAt h 0 (Icc ms b') s := by
      intro s hs
      have h1 := (hE1 s (hsubm hs)).mono hsubm
      have h2 : HasDerivWithinAt T'.ψ (deriv T'.ψ s) (Icc ms b') s :=
        (hψdiff s ⟨hams.le.trans hs.1, hs.2.trans hb'.2⟩).hasDerivAt.hasDerivWithinAt
      have h3 := (hder s ⟨hs.1, hs.2.trans hb'.2⟩).mono (Icc_subset_Icc le_rfl hb'.2)
      have h4 := h1.sub (h2.sub h3)
      rw [show deriv T'.ψ s + S k s - (deriv T'.ψ s - -S k s) = 0 by ring] at h4
      exact h4
    have hms0 : h ms = 0 := by
      simp only [hh]
      rw [hinit, sub_self, sub_zero]
      exact hwin0 ms ⟨hams.le, le_min hmsb le_rfl⟩
    rcases eq_or_lt_of_le hu.1 with heq | _
    · rw [← heq]; have := hms0; simp only [hh] at this; linarith
    have hc := constant_of_has_deriv_right_zero hhc (fun x hx ↦
      (hhd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) u hu
    rw [hms0] at hc
    simp only [hh] at hc
    linarith
  have hξ1c : ContinuousOn (fun u ↦ T'.xiN k u 1) (Icc a t₁) :=
    ((continuous_apply 1).comp_continuousOn
      ((PiLp.continuous_ofLp 2 _).comp_continuousOn (hξc.mono hsubI)))
  have hnc : ContinuousOn (fun u ↦ ‖T'.xiN k u‖) (Icc a t₁) := (hξc.mono hsubI).norm
  have hfin : ∀ ustar ∈ Icc a t₁, ∀ c M : ℝ, a ≤ c → c < ustar → 0 ≤ M → M < Real.pi / 2 →
      (∀ s ∈ Ioo c ustar, |T'.tauTilt k s| ≤ M) → 0 < T'.xiN k ustar 1 := by
    intro ustar hustar c M hac hcu hM0 hMlt hbound
    have hcosM : 0 < Real.cos M := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hMlt⟩
    set F : ℝ → ℝ := fun s ↦ ‖T'.xiN k s‖ * Real.cos M - T'.xiN k s 1 with hF
    have hFc : ContinuousWithinAt F (Icc a t₁) ustar :=
      ((hnc.mul continuousOn_const).sub hξ1c) ustar hustar
    have hsubc : Ioo c ustar ⊆ Icc a t₁ := fun s hs ↦ ⟨hac.trans hs.1.le, hs.2.le.trans hustar.2⟩
    have hFle : ∀ s ∈ Ioo c ustar, F s ≤ 0 := by
      intro s hs
      have hs0 := hnv s (hsubc hs)
      have hcs := lever_tilt_eq_excursion_aux_cos (T'.xiN k s) hs0
      have hτs : |T'.tauTilt k s| ≤ M := hbound s hs
      have hcosle : Real.cos M ≤ Real.cos (T'.tauTilt k s) := by
        rw [← Real.cos_abs (T'.tauTilt k s)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hτs
      simp only [hF]
      unfold TowerData.tauTilt TowerData.zc at hcosle
      rw [hcs]
      nlinarith [norm_nonneg (T'.xiN k s)]
    have hlim : Filter.Tendsto F (𝓝[Ioo c ustar] ustar) (𝓝 (F ustar)) :=
      hFc.mono_left (nhdsWithin_mono _ hsubc)
    have : (𝓝[Ioo c ustar] ustar).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hcu.ne]; exact ⟨hcu.le, le_rfl⟩
    have hF0 : F ustar ≤ 0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hFle)
    have hn0 : 0 < ‖T'.xiN k ustar‖ := norm_pos_iff.2 (hnv ustar hustar)
    simp only [hF] at hF0
    nlinarith
  have hup : ∀ u ∈ Icc a t₁, 0 < T'.xiN k u 1 := by
    by_contra hcon
    push Not at hcon
    set Bad : Set ℝ := {u ∈ Icc a t₁ | T'.xiN k u 1 ≤ 0}
    have hBne : Bad.Nonempty := by obtain ⟨u, hu, hle⟩ := hcon; exact ⟨u, hu, hle⟩
    have hBclosed : IsClosed Bad := hξ1c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hBbdd : BddBelow Bad := ⟨a, fun u hu ↦ hu.1.1⟩
    set ustar := sInf Bad
    have hmem : ustar ∈ Bad := hBclosed.csInf_mem hBne hBbdd
    have hustar : ustar ∈ Icc a t₁ := hmem.1
    have hle0 : T'.xiN k ustar 1 ≤ 0 := hmem.2
    have haus : a < ustar := by
      rcases eq_or_lt_of_le hustar.1 with h | h
      · exfalso; rw [← h] at hle0; linarith
      · exact h
    have hgood : ∀ s ∈ Ico a ustar, 0 < T'.xiN k s 1 := by
      intro s hs
      by_contra hneg
      push Not at hneg
      have hsB : s ∈ Bad := ⟨⟨hs.1, hs.2.le.trans hustar.2⟩, hneg⟩
      exact absurd (csInf_le hBbdd hsB) (not_le.2 hs.2)
    have hcoreS : ∀ s ∈ Ico a ustar, (s ≤ ms → T'.tauTilt k s = 0) ∧
        (ms ≤ s → T'.tauTilt k s = T'.ψ s - ψref₀ s) := by
      intro s hs
      have hsI : s ∈ Icc a t₁ := ⟨hs.1, hs.2.le.trans hustar.2⟩
      obtain ⟨-, hw, hm⟩ := hcore s hsI (fun u hu ↦ hgood u ⟨hu.1, hu.2.trans_lt hs.2⟩)
      exact ⟨fun hsm ↦ hw s ⟨hs.1, le_min le_rfl hsm⟩,
        fun hms ↦ hm ψref₀ hψ₀init hψ₀der hms s ⟨hms, le_rfl⟩⟩
    rcases le_or_gt ustar ms with hum | hum
    · refine absurd (hfin ustar hustar a 0 le_rfl haus le_rfl (by linarith [Real.pi_pos]) fun s hs ↦
          ?_) (not_lt.2 hle0)
      rw [(hcoreS s ⟨hs.1.le, hs.2⟩).1 (hs.2.le.trans hum), abs_zero]
    · have hums : ustar ∈ Icc ms t₁ := ⟨hum.le, hustar.2⟩
      set φ : ℝ → ℝ := fun s ↦ T'.ψ s - ψref₀ s
      have hφc : ContinuousWithinAt φ (Icc ms t₁) ustar :=
        ((hψdiff ustar hustar).continuousAt.continuousWithinAt).sub
          (hψ₀der ustar hums).continuousWithinAt
      have hφb : |φ ustar| < Real.pi / 2 := hψ₀bd ustar hums
      set ε : ℝ := (Real.pi / 2 - |φ ustar|) / 2 with hε
      have hεpos : 0 < ε := by rw [hε]; linarith
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 hφc ε hεpos
      set c : ℝ := max ms (ustar - δ)
      have hac : a ≤ c := hkms.le.trans (le_max_left _ _)
      have hcu : c < ustar := max_lt hum (by linarith)
      refine absurd (hfin ustar hustar c (|φ ustar| + ε) hac hcu (by positivity)
          (by rw [hε]; linarith)
        fun s hs ↦ ?_) (not_lt.2 hle0)
      have hsms : ms ≤ s := (le_max_left _ _).trans hs.1.le
      have hsI : s ∈ Icc ms t₁ := ⟨hsms, hs.2.le.trans hustar.2⟩
      have hdist : dist s ustar < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hs.1, hs.2, le_max_right ms (ustar - δ)]
      have hclose : dist (φ s) (φ ustar) < ε := hδ hsI hdist
      rw [(hcoreS s ⟨hac.trans hs.1.le, hs.2⟩).2 hsms]
      rw [Real.dist_eq] at hclose
      have := abs_sub_abs_le_abs_sub (φ s) (φ ustar)
      change |φ s| ≤ |φ ustar| + ε
      linarith
  obtain ⟨hE1, hw, hm⟩ := hcore t₁ ⟨hab.le, le_rfl⟩ hup
  refine ⟨hw, fun u hu ↦ (hE1 u hu).continuousWithinAt, fun t' ht' ↦
      ?_, fun hmsb ψref hinit hder u hu ↦ ?_⟩
  · exact (hE1 t' ⟨ht'.1.le, ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  · exact hm ψref hinit hder hmsb u hu

/-- The parent's tilt on a partial run: it has derivative `ψ' + Strue k` inside the stage, and after
the manoeuvre starts it equals the excursion `ψ - ψref` of the stirrer from any reference angle that
follows the window law. -/
theorem lever_tilt_eq_excursion {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed)
    (hpe : ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, |T'.ψ t' - ψref t'| < Real.pi / 2) :
    (∀ t' ∈ Icc (T.t k) (min t₁ (T'.manStart (k + 1))), T'.tauTilt k t' = 0) ∧
    ContinuousOn (T'.tauTilt k) (Icc (T.t k) t₁) ∧
    (∀ t' ∈ Ioo (T.t k) t₁, HasDerivAt (T'.tauTilt k) (deriv T'.ψ t' + T'.Strue k t') t') ∧
    (T'.manStart (k + 1) ≤ t₁ → ∀ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) =
      T'.ψ (T'.manStart (k + 1)) →
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') →
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, T'.tauTilt k t' = T'.ψ t' - ψref t') := by
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, hwin, hsmooth, ⟨hdiffk, hdifft₁, -⟩, -, -, hkin⟩ := id hrun
  obtain ⟨R, hR, -⟩ := hkin k hk (by omega)
  refine lever_tilt_eq_excursion_of_frame T T' k hk t₁ T'.Strue (T'.bg k t₁).D hS.1.toStateCore
      hA hkt₁ hkms hwin
    hsmooth hdiffk hdifft₁ (fun _ ↦
      (WindowKit.child_sweep_band_aux_xiN_deriv T' k hk t₁ R hR hwfk).1)
    (fun _ ↦ ?_) (fun u hu h0u ↦ ?_) hpe
  · have hIcc : Icc (T'.bg k t₁).tIn (T'.bg k t₁).τ = Icc (T'.tIn k) t₁ := rfl
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × R2 ↦ (T'.bg k t₁).U z.1 z.2) (Icc (T'.tIn k) t₁ ×ˢ univ) := by
      have h := hwfk.smoothU; rw [hIcc] at h; exact h
    have hj := (Kit.fderiv_slice_contDiffOn (T'.bg k t₁).U (T'.tIn k) t₁ hsm).2
    have hmap : MapsTo (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc (T'.tIn k) t₁)
        (Icc (T'.tIn k) t₁ ×ˢ univ) :=
      fun u hu ↦ ⟨hu, mem_univ _⟩
    have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) :=
      contDiff_id.prodMk contDiff_const
    exact (hj.comp hφ.contDiffOn hmap).continuousOn
  · rw [show (T'.bg k t₁).D u = T'.Dlt k u by
      simp only [TowerData.Dlt, Background.D, TowerData.bg, min_self, min_eq_left hu.2]]
    exact lever_tilt_eq_excursion_aux_Strue T' k u h0u

/-- For `0 < ψ0 ≤ 0.01`, `ψ0 ≤ tan ψ0 ≤ 1.0001 ψ0`. -/
theorem excursion_le_aux_tan (ψ₀ : ℝ) (hψ₀ : 0 < ψ₀) (hψ₀' : ψ₀ ≤ 0.01) :
    0 < Real.tan ψ₀ ∧ ψ₀ ≤ Real.tan ψ₀ ∧ Real.tan ψ₀ ≤ 1.0001 * ψ₀ := by
  have hpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < Real.tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀ hpi
  refine ⟨htan, (Real.lt_tan hψ₀ hpi).le, ?_⟩
  have hcos : 1 - ψ₀ ^ 2 / 2 ≤ Real.cos ψ₀ := Real.one_sub_sq_div_two_le_cos
  have hψsq : ψ₀ ^ 2 ≤ 0.0001 := by nlinarith
  have hcos_pos : 0 < Real.cos ψ₀ := by nlinarith
  have hsin : Real.sin ψ₀ ≤ ψ₀ := Real.sin_le hψ₀.le
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
  have h1 : 0 ≤ 0.0001 - 1.0001 * ψ₀ ^ 2 / 2 := by nlinarith
  calc Real.sin ψ₀ ≤ ψ₀ := hsin
    _ ≤ 1.0001 * ψ₀ * (1 - ψ₀ ^ 2 / 2) := by nlinarith [mul_nonneg hψ₀.le h1]
    _ ≤ 1.0001 * ψ₀ * Real.cos ψ₀ := by nlinarith

namespace TowerData
variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The proportional dressing term `Λ` at slow time `s`: the strain of the child's background beyond
the parent's, read on the parent's wave vector, in units of the slow rate. -/
@[expose] def realLam (k : ℕ) (s : ℝ) : ℝ :=
  -((inner ℝ (T.xiN k (T.ofSlow k s))
    ((T.Dlt (k + 1) (T.ofSlow k s) - T.Dlt k (T.ofSlow k s)) (T.xiN k (T.ofSlow k s))) -
        inner ℝ (perp (T.xiN k (T.ofSlow k s)))
          ((T.Dlt (k + 1) (T.ofSlow k s) - T.Dlt k (T.ofSlow k s))
            (perp (T.xiN k (T.ofSlow k s))))) +
      (inner ℝ (T.xiN k (T.ofSlow k s)) (T.Dlt k (T.ofSlow k s) (T.xiN k (T.ofSlow k s))) -
        inner ℝ (perp (T.xiN k (T.ofSlow k s)))
          (T.Dlt k (T.ofSlow k s) (perp (T.xiN k (T.ofSlow k s)))))) /
    (‖T.xiN k (T.ofSlow k s)‖ ^ 2 * T.varpiS k)

/-- The raw rate of change of the child tilt at slow time `s`, written with the background gradients
of the parent and the child. -/
@[expose] def realRaw (k : ℕ) (s : ℝ) : ℝ :=
  ((-(inner ℝ (T.xiN (k + 1) (T.ofSlow k s))
    (T.Dlt (k + 1) (T.ofSlow k s) (T.xiN k (T.ofSlow k s)))) -
        inner ℝ (T.Dlt k (T.ofSlow k s) (T.xiN (k + 1) (T.ofSlow k s))) (T.xiN k (T.ofSlow k s))) *
      inner ℝ (perp (T.xiN (k + 1) (T.ofSlow k s))) (T.xiN k (T.ofSlow k s)) -
    inner ℝ (T.xiN (k + 1) (T.ofSlow k s)) (T.xiN k (T.ofSlow k s)) *
      (inner ℝ (T.xiN (k + 1) (T.ofSlow k s))
        (T.Dlt (k + 1) (T.ofSlow k s) (perp (T.xiN k (T.ofSlow k s)))) -
        inner ℝ (T.Dlt k (T.ofSlow k s) (perp (T.xiN (k + 1) (T.ofSlow k s))))
          (T.xiN k (T.ofSlow k s)))) /
    inner ℝ (perp (T.xiN (k + 1) (T.ofSlow k s))) (T.xiN k (T.ofSlow k s)) ^ 2

/-- The additive dressing term `η` at slow time `s`: the child tilt's rate less the reduced right
side `Φ + Λ C`. -/
@[expose] def realEta (k : ℕ) (s : ℝ) : ℝ :=
  T.psi0 (k + 1) * T.realRaw k s / T.varpiS k -
    (T.Omega k (T.ofSlow k s) - T.Omega k (T.manStart (k + 1))) /
      Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) -
    T.realLam k s * T.childC k (T.ofSlow k s)

end TowerData

/-- The level condition on `[ms, t₁]`: `|C| ≤ 7` and the summed rate bounds of the parent's gradient
and of the cross terms stay below their budget. -/
@[expose] def ManoeuvreLevel {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T' : TowerData κ Pr) (k : ℕ)
    (ms t₁ : ℝ) : Prop :=
  ∀ u ∈ Icc ms t₁,
    |T'.childC k u| ≤ 7 ∧
    ((‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
        (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1)) +
      (T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) +
        ∑ i ∈ Finset.range k, (|T'.Omega i u| *
            |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) *
              inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| +
          T'.epsJ Cε i * T'.sigmaFlat i))) * (t₁ - ms)
      ≤ (if k = 1 then 0.0013 else 0.0007) ∧
    ‖T'.xiN (k + 1) u‖ / inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) *
        ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) + T'.epsJ Cε k * T'.Agrad k u) /
          T'.Agrad k u
      ≤ 2e-5

/-- The fan condition on `[ms, t₁]`: the older layers have ordered angles within `π / 2` of the
parent and nonnegative vorticity, and the bound on the log rate of the parent's gradient (equation
(9.9) of the book) times the elapsed time stays below the budget, `0.0013` at `k = 1` and `0.0007`
after. -/
@[expose] def ManoeuvreFan {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T' : TowerData κ Pr) (k : ℕ)
    (ms t₁ : ℝ) : Prop :=
  (∀ i, i < k → 0 ≤ T'.epsJ Cε i ∧ T'.sigmaFlat i ≤ T'.sigmaFlat (k - 1)) ∧
  ∀ u ∈ Icc ms t₁,
    (∀ i, i < k → T'.xiN i u ≠ 0 ∧ T'.phiAng i u ∈ Ioo 0 Real.pi ∧ T'.phiAng k u ≤ T'.phiAng i u ∧
        T'.phiAng i u - T'.phiAng k u ≤ Real.pi / 2 ∧ 0 ≤ T'.Omega i u) ∧
    (‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
        (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1)) * (t₁ - ms)
      ≤ (if k = 1 then 0.0013 else 0.0007)

/-- The budget of the child tilt rate on `[ms, t₁]`: `|C| ≤ 7`, nonzero wave vectors, and the bound
on the cross shear terms of the older layers and the parent's jet error stays below its budget. -/
@[expose] def ManoeuvreBudget {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T' : TowerData κ Pr) (k : ℕ)
    (ms t₁ : ℝ) : Prop :=
  ∀ u ∈ Icc ms t₁,
    |T'.childC k u| ≤ 7 ∧
    (∀ i, i ≤ k → T'.xi i u ≠ 0) ∧
    2 * T'.epsJ Cε k * T'.sigmaFlat k +
        (∑ i ∈ Finset.range k, (|T'.Omega i u| *
            |2 * inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) *
              inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| +
          2 * T'.epsJ Cε i * T'.sigmaFlat i))
      ≤ (if k = 1 then 3.0e-4 else 3.5e-12) * T'.varpiS k ∧
    T'.psi0 (k + 1) * (T'.epsJ Cε k * T'.sigmaFlat k +
        ∑ i ∈ Finset.range k, (|T'.Omega i u| + 2 * T'.epsJ Cε i * T'.sigmaFlat i)) +
      49 * (T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ))) / T'.psi0 (k + 1)
      ≤ (if k = 1 then 5e-11 else 6e-12) * T'.varpiS k

end Tower
end BoussinesqBlowup
