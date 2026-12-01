/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain

public import EulerBlowup.TowerEstimates.Angles
import CAS.CEGA

/-!
# The strain bound and the H2 condition

Along a steered run (`SteerAlongRun`) the strain of each layer over the stage is at most its share
of the growth, the H2 condition holds and the two-time flows stay bounded (`RInputsRing.strainH2`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Adding `c(t) Id` to a gradient field multiplies its propagator by `exp(∫_s^t c)`. -/
private theorem RInputsRing.strainH2_aux_conjFlow (B : ℝ → (R2 →L[ℝ] R2)) (c : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hc : ContinuousOn c (Icc t₀ t₁)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : Layer.IsLinPropagator B (Icc t₀ t₁) Φ) :
    Layer.IsLinPropagator (fun t ↦ B t + c t • ContinuousLinearMap.id ℝ R2) (Icc t₀ t₁)
      (fun t s ↦ Real.exp (∫ τ in s..t, c τ) • Φ t s) := by
  have hftc : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun τ ↦ ∫ x in s..τ, c x) (c t) (Icc t₀ t₁) t := by
    intro s hs t ht
    have : Fact (t ∈ Icc t₀ t₁) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right (a := s) (b := t)
      ((hc.mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable) (s := Icc t₀ t₁)
      (t := Icc t₀ t₁) (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hc.continuousWithinAt ht)
  refine ⟨fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
  · show Real.exp (∫ τ in s..s, c τ) • Φ s s = ContinuousLinearMap.id ℝ R2
    rw [intervalIntegral.integral_same, Real.exp_zero, one_smul, hΦ.init s hs]
  · have hE : HasDerivWithinAt (fun τ ↦ Real.exp (∫ x in s..τ, c x))
        (Real.exp (∫ x in s..t, c x) * c t) (Icc t₀ t₁) t := (hftc s hs t ht).exp
    have h := hE.smul (hΦ.eqn s hs t ht)
    refine h.congr_deriv ?_
    ext x i
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_smul]
    ring

/-- Adding `c(t) Id` to a gradient field multiplies a dual transported vector by `exp(-∫ c)`. -/
private theorem RInputsRing.strainH2_aux_conjDual (B : ℝ → (R2 →L[ℝ] R2)) (c : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hc : ContinuousOn c (Icc t₀ t₁)) (ζ : ℝ → R2) (hζ : Tower.IsDualTransported B (Icc t₀ t₁) ζ) :
    Tower.IsDualTransported (fun t ↦ B t + c t • ContinuousLinearMap.id ℝ R2) (Icc t₀ t₁)
      (fun t ↦ Real.exp (-∫ τ in t₀..t, c τ) • ζ t) := by
  have hftc : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun τ ↦ ∫ x in t₀..τ, c x) (c t) (Icc t₀ t₁) t := by
    intro t ht
    have : Fact (t ∈ Icc t₀ t₁) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right (a := t₀) (b := t)
      ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) (s := Icc t₀ t₁)
      (t := Icc t₀ t₁) (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hc.continuousWithinAt ht)
  intro t ht
  have hE : HasDerivWithinAt (fun τ ↦ Real.exp (-∫ x in t₀..τ, c x))
      (Real.exp (-∫ x in t₀..t, c x) * (-c t)) (Icc t₀ t₁) t := (hftc t ht).neg.exp
  have h := hE.smul (hζ t ht)
  refine h.congr_deriv ?_
  have hadj : ∀ v : R2, ContinuousLinearMap.adjoint (B t + c t • ContinuousLinearMap.id ℝ R2) v =
      ContinuousLinearMap.adjoint (B t) v + c t • v := by
    intro v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left,
      real_inner_smul_left]
    change inner ℝ v (B t w + c t • w) = _
    rw [inner_add_right, real_inner_smul_right]
  change _ = -(ContinuousLinearMap.adjoint (B t + c t • ContinuousLinearMap.id ℝ R2))
        (Real.exp (-∫ (τ : ℝ) in t₀..t, c τ) • ζ t)
  rw [ContinuousLinearMap.map_smul, hadj]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, smul_neg, smul_add]
  ring

/-- `tr(A + c Id) = tr A + 2c` on `R2`. -/
private theorem RInputsRing.strainH2_aux_trConj (A : R2 →L[ℝ] R2) (c : ℝ) :
    Tower.tr2 (A + c • ContinuousLinearMap.id ℝ R2) = Tower.tr2 A + 2 * c := by
  simp only [Tower.tr2, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply]
  simp
  ring

/-- A strain setting for a layer whose gradient is the shear along its crests up to `E_own`: there
is a transported vector `ζ` starting at `ξ(t₀)` with `‖ζ(u)‖ ≤ 1.16 ‖ζ(s)‖` and
`‖ζ(s)‖ ‖ζ(u)‖ ≤ 1.16 ‖ζ(τ)‖²`. -/
private theorem RInputsRing.strainH2_aux_pct (t₀ τ' : ℝ) (hτ : t₀ ≤ τ') (D Nf : ℝ → (R2 →L[ℝ] R2))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2) (Ω Eown : ℝ → ℝ) (cW cM : ℝ)
    (hcW : 1 ≤ cW ∧ cW ≤ 1.1312) (hcM : 1 ≤ cM ∧ cM ≤ 1.000002)
    (hflow : Layer.IsLinPropagator D (Icc t₀ τ') Φ) (hcont : ContinuousOn D (Icc t₀ τ'))
    (htr : ∀ u ∈ Icc t₀ τ', Tower.tr2 (D u) = 0)
    (hpar : Tower.IsDualTransported (fun u ↦ D u - Nf u) (Icc t₀ τ') ξ)
    (hDu : ContinuousOn Nf (Icc t₀ τ')) (htru : ∀ u ∈ Icc t₀ τ', Tower.tr2 (Nf u) = 0)
    (hΩc : ContinuousOn Ω (Icc t₀ τ')) (hEc : ContinuousOn Eown (Icc t₀ τ'))
    (hE : ∀ u ∈ Icc t₀ τ', ‖Nf u -
        (Ω u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (ξ u)))
          (Layer.perp (Tower.unitVec (ξ u)))‖ ≤ Eown u)
    (hEint : (∫ u in t₀..τ', Eown u) * (2 + 3 * ∫ u in t₀..τ', (‖D u‖ + |Ω u|)) ≤ 2e-3)
    (hxi : ∀ u ∈ Icc t₀ τ', ξ u ≠ 0)
    (hwin : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ‖ξ u‖ ≤ cW * ‖ξ s‖)
    (hmono : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', s ≤ u → ‖ξ s‖ ≤ cM * ‖ξ u‖) :
    ∃ ζ : ℝ → R2, Tower.StrainSetting D Φ ζ t₀ τ' ∧ ζ t₀ = ξ t₀ ∧
      (∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ‖ζ u‖ ≤ 1.16 * ‖ζ s‖) ∧
      ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ∀ τ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤ 1.16 * ‖ζ τ‖ ^ 2 := by
  set J : Set ℝ := Icc t₀ τ'
  have ht₀J : t₀ ∈ J := left_mem_Icc.mpr hτ
  have hAc : ContinuousOn (fun u ↦ -(ContinuousLinearMap.adjoint (D u))) J :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hcont).neg
  obtain ⟨Ψ, hΨ⟩ := Layer.linPropagator_exists (fun u ↦
      -(ContinuousLinearMap.adjoint (D u))) t₀ τ' hAc
  set ζ : ℝ → R2 := fun u ↦ Ψ u t₀ (ξ t₀)
  have hζdual : Tower.IsDualTransported D J ζ := by
    intro u hu
    have h1 := (hΨ.eqn t₀ ht₀J u hu).clm_apply (hasDerivWithinAt_const u J (ξ t₀))
    simp only [ContinuousLinearMap.comp_apply, neg_apply, add_zero, map_zero] at h1
    convert h1 using 1
  have hζ0 : ζ t₀ = ξ t₀ := by
    change Ψ t₀ t₀ (ξ t₀) = ξ t₀
    rw [hΨ.init t₀ ht₀J, ContinuousLinearMap.id_apply]
  have hζne : ∀ u ∈ J, ζ u ≠ 0 := by
    intro u hu hzero
    have hinv := Layer.linPropagator_inv (fun u ↦ -(ContinuousLinearMap.adjoint (D u))) t₀ τ' hAc Ψ
        hΨ u hu t₀ ht₀J
    have : ξ t₀ = 0 := by
      have e := congrArg (fun L : R2 →L[ℝ] R2 ↦ L (ξ t₀)) hinv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e
      rw [← e]
      change (Ψ t₀ u) (Ψ u t₀ (ξ t₀)) = 0
      have hz : Ψ u t₀ (ξ t₀) = 0 := hzero
      rw [hz, map_zero]
    exact hxi t₀ ht₀J this
  have hsetζ : Tower.StrainSetting D Φ ζ t₀ τ' := ⟨hτ, hcont, htr, hflow, hζdual, hζne⟩
  have hD'c : ContinuousOn (fun u ↦ D u - Nf u) J := hcont.sub hDu
  have htr' : ∀ u ∈ J, Tower.tr2 (D u - Nf u) = 0 := by
    intro u hu
    unfold Tower.tr2
    rw [sub_apply, sub_apply, PiLp.sub_apply, PiLp.sub_apply]
    have h1 := htr u hu
    have h2 := htru u hu
    unfold Tower.tr2 at h1 h2
    linarith
  obtain ⟨Φ', hΦ'⟩ := Layer.linPropagator_exists (fun u ↦ D u - Nf u) t₀ τ' hD'c
  have hsetξ : Tower.StrainSetting (fun u ↦ D u - Nf u) Φ' ξ t₀ τ' :=
    ⟨hτ, hD'c, htr', hΦ', hpar, hxi⟩
  have hζc : ContinuousOn ζ J := fun u hu ↦ (hζdual u hu).continuousWithinAt
  have hξc : ContinuousOn ξ J := fun u hu ↦ (hpar u hu).continuousWithinAt
  have hdevZ : ∀ Z : ℝ, 0 ≤ Z → (∀ u ∈ J, ‖ζ u‖ ≤ Z) → ∀ u ∈ J, ‖ζ u - ξ u‖ ≤ 0.0022 * Z :=
    fun Z hZ0 hZ ↦ Tower.TowerData.parent_covector_transport_dev_aux t₀ τ' hτ D Nf Φ'
      ξ ζ Ω Eown cW cM
      hcW hcM hcont hDu hΩc hEc hE
      hEint hxi hwin hmono hsetξ hζdual hζ0 Z hZ hZ0
  obtain ⟨h3, h4⟩ := Tower.TowerData.parent_covector_transport_close_aux t₀ τ' hτ ξ ζ
      cW cM hcW hcM hξc
      hζc hxi hwin hmono hdevZ
  exact ⟨ζ, hsetζ, hζ0, h3, h4⟩

/-- Offset bounds for layer `m`: the node background gradient differs from the parent's plus the
parent layer (or from the steering plus the base layer for `m = 1`) by at most `D_par`, from `Dlt`
by at most `D_off` with `D_off (t - t_in) ≤ 10⁻⁵`, and the `H2` budget is at most `2·10⁻³`. -/
private theorem RInputsRing.strainH2_aux_offsets2 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    ∃ Dpar Doff : ℝ, 0 ≤ Dpar ∧ 0 ≤ Doff ∧
      (2 ≤ m → ∀ u ∈ Icc (T.pl.tIn m) t,
        ‖((T.nbg m u).D u - (T.nbg (m - 1) u).D u) - fderiv ℝ (T.pl.uL (m - 1) u) 0‖ ≤ Dpar) ∧
      (m = 1 → ∀ u ∈ Icc (T.pl.tIn 1) t,
        ‖((T.nbg 1 u).D u - (deriv T.pl.ψ u) • Tower.Jop) - fderiv ℝ (T.pl.uL 0 u) 0‖ ≤ Dpar) ∧
      (∀ u ∈ Icc (T.pl.tIn m) t, ‖(T.nbg m u).D u - T.pl.Dlt m u‖ ≤ Doff) ∧
      Doff * (t - T.pl.tIn m) ≤ 1e-5 ∧
      ((t - T.pl.tIn m) * (T.epsJRing Cε (m - 1) * T.pl.sigmaFlat (m - 1) + Dpar) + DmuR Cg T m t) *
        (2 + 3 * ((t - T.pl.tIn m) * (1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff) + 1e-7)) ≤ 2e-3 := by
  have hSR := H.state.1
  have hmono := hSR.t_mono
  have hle : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hmono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  have htk : T.pl.t k ≤ t := H.cls.elapsed.1
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have htin0 : 0 ≤ T.pl.tIn m := by rw [← ht0]; exact hle 0 (m - 1) (by omega) (by omega)
  have htint : T.pl.tIn m ≤ t := (hle (m - 1) k (by omega) (by omega)).trans htk
  have hg : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ T.gaugeL Cg j := fun j hj hjk ↦ by
    have hj0 : T.pl.tIn j ≤ t := (hle (j - 1) k (by omega) (by omega)).trans htk
    have h := (H.hess j hj hjk (T.pl.tIn j) ⟨le_rfl, hj0⟩ 0 (left_mem_segment ℝ _ _)).2.2.2
    exact le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ (T.Vlt j (T.pl.tIn j))) 0)) h
  have hgm := hg m hm hmk
  have hgp : 0 ≤ max (T.gaugeL Cg (m - 1)) 0 := le_max_right _ _
  have hNp : 0 < T.pl.N (m - 1) := by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hNm : 0 < T.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have hP1 : 0 ≤ T.pl.N (m - 1) ^ (-2 + 2 * T.betaL (m - 1)) * max (T.gaugeL Cg (m - 1)) 0 :=
    mul_nonneg (Real.rpow_nonneg hNp.le _) hgp
  have hP2 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
    mul_nonneg (Real.rpow_nonneg hNm.le _) hgm
  have hDoffb : ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖(T.nbg m u).D u - T.pl.Dlt m u‖ ≤
        T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := by
    intro u hu
    have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.uL i u) 0 := fun i hi ↦
      (H.jets i (by omega) u ⟨(hle i (m - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).diffu
    obtain ⟨E, hE, hEn⟩ :=
      K0f'_nbg_D_eq_Dlt T m u u hu.1 le_rfl (H.steerJet u ⟨htin0.trans hu.1, hu.2⟩) hdiff
          (T.gaugeL Cg m)
      (fun x hx ↦ (H.hess m hm hmk u hu x hx).2)
    rw [hE, add_sub_cancel_left]
    refine hEn.trans ?_
    have hn := H.nodeOff m hm hmk u hu
    nlinarith [norm_nonneg (T.nodeRel m u)]
  rcases (show m = 1 ∨ 2 ≤ m by omega) with h1 | h2
  · subst h1
    refine ⟨T.gaugeL Cg 1 * (T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.gaugeL Cg 1),
      T.gaugeL Cg 1 ^ 2 * T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β),
      mul_nonneg hgm hP2, mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hNm.le _), fun h2 ↦
        absurd h2 (by omega), ?_,
      hDoffb, H.offH2 1 hm hmk, H.linH2R.1 hmk⟩
    intro _ u hu
    have hst := H.steerJet u ⟨htin0.trans hu.1, hu.2⟩
    obtain ⟨E, hE, hEn⟩ := K0f_nbg_D_split T 1 u u hu.1 le_rfl hst.differentiableAt
      (fun i hi ↦ (H.jets i (by omega) u ⟨(hle i 0 (by omega) (by omega)).trans hu.1, hu.2⟩).diffu)
      (T.gaugeL Cg 1) (fun x hx ↦ (H.hess 1 hm hmk u hu x hx).2)
    have heq : ((T.nbg 1 u).D u - (deriv T.pl.ψ u) • Tower.Jop) - fderiv ℝ (T.pl.uL 0 u) 0 = E := by
      rw [hE, hst.fderiv, Finset.sum_range_one]; abel
    rw [heq]
    refine hEn.trans ?_
    have hn := H.nodeOff 1 hm hmk u hu
    nlinarith [norm_nonneg (T.nodeRel 1 u), mul_le_mul_of_nonneg_left hn hgm]
  · refine ⟨max (T.gaugeL Cg (m - 1)) 0 *
        (T.pl.N (m - 1) ^ (-2 + 2 * T.betaL (m - 1)) * max (T.gaugeL Cg (m - 1)) 0) +
        T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m),
      T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β),
      add_nonneg (mul_nonneg hgp hP1) (mul_nonneg hgm hP2),
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hNm.le _), ?_,
      fun h1 ↦ absurd h1 (by omega), hDoffb, H.offH2 m hm hmk, H.linH2R.2 m h2 hmk⟩
    intro _ u hu
    obtain ⟨R', hK', -, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ (m - 1) (by omega) (by omega)
    have hK8 := K8_parent_isDualTransported_ring (b := b) Cg T m hm t htint (H.wfAt m hm hmk).1
      (fun _ ↦ (H.wfAt (m - 1) (by omega) (by omega)).1)
      (fun _ ↦ show T.pl.t (m - 1 - 1) ≤
        T.pl.t (m - 1) from hle (m - 1 - 1) (m - 1) (by omega) (by omega))
      (fun _ ↦ ⟨R', hK'⟩) (fun h1 ↦ absurd h1 (by omega))
      (fun u' hu' i hi ↦
        (H.jets i (by omega) u' ⟨(hle i (m - 1) (by omega) (by omega)).trans hu'.1, hu'.2⟩).diffu)
      (fun u' hu' ↦ H.steerJet u' ⟨htin0.trans hu'.1, hu'.2⟩) (max (T.gaugeL Cg (m - 1)) 0)
        (T.gaugeL Cg m)
      (fun h2' u' hu' x hx ↦ by
        obtain ⟨h1, h2, h3⟩ := (H.hessPar m h2' hmk u' hu').1 x hx
        exact ⟨h1, h2, h3.trans (le_max_left _ _)⟩) (fun u' hu' ↦ (H.hessPar m h2 hmk u' hu').2)
    obtain ⟨E, hE, hEn⟩ := (hK8.1 h2).2 u hu
    have heq : ((T.nbg m u).D u - (T.nbg (m - 1) u).D u) - fderiv ℝ (T.pl.uL (m - 1) u) 0 = E := by
      rw [hE]; abel
    rw [heq]
    refine hEn.trans ?_
    have hs : ‖T.sepVec (m - 1) u‖ ≤ T.pl.N (m - 1) ^ (-2 + 2 * T.betaL (m - 1)) *
        max (T.gaugeL Cg (m - 1)) 0 :=
      (H.sepOff m h2 hmk u hu).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hNp.le _))
    have hn := H.nodeOff m hm hmk u hu
    nlinarith [norm_nonneg (T.sepVec (m - 1) u), norm_nonneg (T.nodeRel m u),
      mul_le_mul_of_nonneg_left hs hgp, mul_le_mul_of_nonneg_left hn hgm]

/-- Strain setting for a layer `m ≥ 2` on its node background, conjugated by `μ/2`: the transported
vector satisfies the `1.16` bounds, the propagator is within `e^(5·10⁻⁸)` of the conjugated one, and
the shifted gradients are continuous. -/
private theorem RInputsRing.strainH2_aux_pctNode4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) (h2 : 2 ≤ m)
    (Ω' : ℝ → ℝ) (Eown : ℝ → ℝ) (hEc : ContinuousOn Eown (Icc (T.pl.tIn m) t))
    (hE : ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖((T.nbg m u).D u - (T.nbg (m - 1) u).D u) -
        (Ω' u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi (m - 1) u)))
          (Layer.perp (Tower.unitVec (T.pl.xi (m - 1) u)))‖ ≤ Eown u)
    (hEint : ((∫ u in (T.pl.tIn m)..t, Eown u) + DmuR Cg T m t) *
      (2 + 3 * ((∫ u in (T.pl.tIn m)..t, (‖(T.nbg m u).D u‖ + |Ω' u|)) + 1e-7)) ≤ 2e-3)
    (hxi : ∀ u ∈ Icc (T.pl.tIn m) t, T.pl.xi (m - 1) u ≠ 0)
    (hwin : ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖T.pl.xi (m - 1) u‖ ≤ Real.exp (0.1231 + 2e-7) * ‖T.pl.xi (m - 1) s‖)
    (hmono : ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, s ≤ u →
      ‖T.pl.xi (m - 1) s‖ ≤ Real.exp (1e-6 + 2e-7) * ‖T.pl.xi (m - 1) u‖)
    (hΩc : ContinuousOn Ω' (Icc (T.pl.tIn m) t)) :
    (∃ ζ : ℝ → R2,
      Tower.StrainSetting (fun u ↦
        (T.nbg m u).D u + ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
        (fun a s ↦ Real.exp (∫ x in s..a, (T.nbg m t).mu x / 2) • T.pl.Phi m a s) ζ (T.pl.tIn m) t ∧
      ζ (T.pl.tIn m) = T.pl.xi (m - 1) (T.pl.tIn m) ∧
      (∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, ‖ζ u‖ ≤ 1.16 * ‖ζ s‖) ∧
      ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, ∀ τ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤
        1.16 * ‖ζ τ‖ ^ 2) ∧
    (∀ a ∈ Icc (T.pl.tIn m) t, ∀ s ∈ Icc (T.pl.tIn m) t,
      ‖T.pl.Phi m a s‖ ≤ Real.exp 5e-8 * ‖Real.exp (∫ x in s..a, (T.nbg m t).mu x / 2) •
        T.pl.Phi m a s‖) ∧
    ContinuousOn (fun u ↦ (T.nbg m u).D u + ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
      (Icc (T.pl.tIn m) t) ∧
    ContinuousOn (fun u ↦ (T.nbg m u).D u - (T.nbg (m - 1) u).D u) (Icc (T.pl.tIn m) t) := by
  obtain ⟨htk, htIn, hmono'⟩ := RInputsRing.angles_aux_times4 H m hm hmk
  have hJ : T.pl.tIn m ≤ t := htIn.trans htk
  set t₀ := T.pl.tIn m
  set J : Set ℝ := Icc t₀ t
  set μ : ℝ → ℝ := (T.nbg m t).mu
  set μ' : ℝ → ℝ := (T.nbg (m - 1) t).mu
  set A : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T.nbg m u).D u
  set A' : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T.nbg (m - 1) u).D u
  set ξ : ℝ → R2 := T.pl.xi (m - 1)
  set Ω : ℝ → ℝ := Ω'
  obtain ⟨hμc, hμi⟩ := RInputsRing.angles_aux_mu4 H m hm hmk
  obtain ⟨hμ'c0, hμ'i0⟩ := RInputsRing.angles_aux_mu4 H (m - 1) (by omega) (by omega)
  have hsubJ : J ⊆ Icc (T.pl.tIn (m - 1)) t := Icc_subset_Icc (hmono' h2) le_rfl
  have hμ'c : ContinuousOn μ' J := hμ'c0.mono hsubJ
  have hμ'i : ∫ u in t₀..t, |μ' u| ≤ 1e-7 := by
    refine le_trans ?_ hμ'i0
    have hfi : IntervalIntegrable (fun u ↦ |μ' u|) volume (T.pl.tIn (m - 1)) t := by
      have h : IntervalIntegrable (fun u ↦ ‖μ' u‖) volume (T.pl.tIn (m - 1)) t :=
        (hμ'c0.norm).intervalIntegrable_of_Icc ((hmono' h2).trans hJ)
      simpa only [Real.norm_eq_abs] using h
    exact intervalIntegral.integral_mono_interval (hmono' h2) hJ le_rfl
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hfi
  have hc2 : ContinuousOn (fun u ↦ μ u / 2) J := hμc.div_const 2
  have hc2' : ContinuousOn (fun u ↦ μ' u / 2) J := hμ'c.div_const 2
  obtain ⟨hnode, hcontA, hprev⟩ := RInputsRing.angles_aux_K6facts4 H m hm hmk
  obtain ⟨hnode', hcontA'⟩ := hprev h2
  have hflow := RInputsRing.angles_aux_K7flow4 H m hm hmk
  have hpar' := RInputsRing.angles_aux_K8par4 H m hmk h2
  set B₀ : ℝ → (R2 →L[ℝ] R2) := fun u ↦ A u + (μ u / 2) • ContinuousLinearMap.id ℝ R2
  set Φ₀ : ℝ → ℝ → (R2 →L[ℝ] R2) := fun a s ↦ Real.exp (∫ x in s..a, μ x / 2) • T.pl.Phi m a s
  have hflow0 : Layer.IsLinPropagator B₀ J Φ₀ :=
    RInputsRing.strainH2_aux_conjFlow A (fun u ↦ μ u / 2) t₀ t hc2 _ hflow
  have hcont0 : ContinuousOn B₀ J := hcontA.add (hc2.smul continuousOn_const)
  have htrsub : ∀ X Y : R2 →L[ℝ] R2, Tower.tr2 (X - Y) = Tower.tr2 X - Tower.tr2 Y := fun X Y ↦ by
    simp only [Tower.tr2, sub_apply, PiLp.sub_apply]; ring
  have htr0 : ∀ u ∈ J, Tower.tr2 (B₀ u) = 0 := by
    intro u hu
    change Tower.tr2 (A u + (μ u / 2) • ContinuousLinearMap.id ℝ R2) = 0
    rw [RInputsRing.strainH2_aux_trConj, show Tower.tr2 (A u) = -μ u from (hnode u hu).2]
    ring
  set P' : ℝ → (R2 →L[ℝ] R2) := fun u ↦ A' u + (μ' u / 2) • ContinuousLinearMap.id ℝ R2
  set ξ₀ : ℝ → R2 := fun u ↦ Real.exp (-∫ x in t₀..u, μ' x / 2) • ξ u
  have hpar0 : Tower.IsDualTransported P' J ξ₀ :=
    RInputsRing.strainH2_aux_conjDual A' (fun u ↦ μ' u / 2) t₀ t hc2' ξ hpar'
  set Nf : ℝ → (R2 →L[ℝ] R2) := fun u ↦ B₀ u - P' u
  have hDN : ∀ u, B₀ u - Nf u = P' u := fun u ↦ by change B₀ u - (B₀ u - P' u) = P' u; abel
  have hparN : Tower.IsDualTransported (fun u ↦ B₀ u - Nf u) J ξ₀ := by
    intro u hu
    have h := hpar0 u hu
    simp only [hDN]
    exact h
  have hcontP' : ContinuousOn P' J := hcontA'.add (hc2'.smul continuousOn_const)
  have hDu : ContinuousOn Nf J := hcont0.sub hcontP'
  have htru : ∀ u ∈ J, Tower.tr2 (Nf u) = 0 := by
    intro u hu
    change Tower.tr2 (B₀ u - (A' u + (μ' u / 2) • ContinuousLinearMap.id ℝ R2)) = 0
    rw [htrsub, htr0 u hu, RInputsRing.strainH2_aux_trConj, show Tower.tr2 (A' u) =
        -μ' u from (hnode' u hu).2]
    ring
  have hIu : ∀ u ∈ J, |∫ x in t₀..u, μ' x / 2| ≤ 5e-8 := fun u hu ↦ by
    have h := RInputsRing.angles_aux_halfint4 μ' t₀ t hJ hμ'c t₀ ⟨le_rfl, hJ⟩ u hu
    linarith
  have hunit : ∀ u ∈ J, Tower.unitVec (ξ₀ u) = Tower.unitVec (ξ u) := fun u _ ↦
    TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ (Real.exp_pos _) _
  set Pf : ℝ → (R2 →L[ℝ] R2) := fun u ↦
    ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (ξ u)))
      (Layer.perp (Tower.unitVec (ξ u)))
  have hNf_form : ∀ u, Nf u = (A u - A' u) + ((μ u - μ' u) / 2) • ContinuousLinearMap.id ℝ R2 :=
    fun u ↦ by
    change (A u + (μ u / 2) • ContinuousLinearMap.id ℝ R2) -
        (A' u + (μ' u / 2) • ContinuousLinearMap.id ℝ R2) = _
    ext v i
    simp only [sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  set Eown' : ℝ → ℝ := fun u ↦ Eown u + |μ u - μ' u| / 2
  have hE' : ∀ u ∈ J, ‖Nf u -
      (Ω u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (ξ₀ u)))
      (Layer.perp (Tower.unitVec (ξ₀ u)))‖ ≤ Eown' u := by
    intro u hu
    rw [hunit u hu, hNf_form u]
    have h1 := hE u hu
    have hid : ‖((μ u - μ' u) / 2) • ContinuousLinearMap.id ℝ R2‖ ≤ |μ u - μ' u| / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    calc ‖(A u - A' u) + ((μ u - μ' u) / 2) • ContinuousLinearMap.id ℝ R2 - Ω u • Pf u‖
        = ‖((A u - A' u) - Ω u • Pf u) + ((μ u - μ' u) / 2) • ContinuousLinearMap.id ℝ
          R2‖ := by abel_nf
      _ ≤ ‖(A u - A' u) - Ω u • Pf u‖ + ‖((μ u - μ' u) / 2) • ContinuousLinearMap.id ℝ R2‖ :=
        norm_add_le _ _
      _ ≤ Eown u + |μ u - μ' u| / 2 := add_le_add h1 hid
  have hEc' : ContinuousOn Eown' J := hEc.add ((hμc.sub hμ'c).abs.div_const 2)
  have hEown0 : ∀ u ∈ J, 0 ≤ Eown u := fun u hu ↦ (norm_nonneg _).trans (hE u hu)
  have hEi : IntervalIntegrable Eown volume t₀ t := hEc.intervalIntegrable_of_Icc hJ
  have hAΩi : IntervalIntegrable (fun u ↦ ‖A u‖ + |Ω u|) volume t₀ t :=
    (hcontA.norm.add hΩc.abs).intervalIntegrable_of_Icc hJ
  have hμ2i : IntervalIntegrable (fun u ↦ |μ u| / 2) volume t₀ t :=
    (hμc.abs.div_const 2).intervalIntegrable_of_Icc hJ
  have hdiffi : IntervalIntegrable (fun u ↦ |μ u - μ' u| / 2) volume t₀ t :=
    ((hμc.sub hμ'c).abs.div_const 2).intervalIntegrable_of_Icc hJ
  have hIE' : (∫ u in t₀..t, Eown' u) ≤ (∫ u in t₀..t, Eown u) + DmuR Cg T m t := by
    have hsplit : (∫ u in t₀..t, Eown' u) = (∫ u in t₀..t, Eown u) + ∫ u in t₀..t,
        |μ u - μ' u| / 2 :=
      intervalIntegral.integral_add hEi hdiffi
    have hmd : (∫ u in t₀..t, |μ u - μ' u|) ≤ 2 * DmuR Cg T m t := H.muDiffR.2 m h2 hmk
    have heq : (∫ u in t₀..t, |μ u - μ' u| / 2) = (∫ u in t₀..t, |μ u - μ' u|) / 2 :=
      intervalIntegral.integral_div _ _
    linarith
  have hΩa : ContinuousOn (fun u ↦ |Ω u|) J := hΩc.abs
  have hB0le : ∀ u ∈ J, ‖B₀ u‖ ≤ ‖A u‖ + |μ u| / 2 := fun u _ ↦ by
    have hid : ‖(μ u / 2) • ContinuousLinearMap.id ℝ R2‖ ≤ |μ u| / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    exact (norm_add_le _ _).trans (add_le_add le_rfl hid)
  have hΛ' : (∫ u in t₀..t, (‖B₀ u‖ + |Ω u|)) ≤ (∫ u in t₀..t, (‖A u‖ + |Ω u|)) + 1e-7 := by
    have hB0i : IntervalIntegrable (fun u ↦ ‖B₀ u‖ + |Ω u|) volume t₀ t :=
      (hcont0.norm.add hΩa).intervalIntegrable_of_Icc hJ
    have hle : (∫ u in t₀..t, (‖B₀ u‖ + |Ω u|)) ≤ ∫ u in t₀..t, ((‖A u‖ + |Ω u|) + |μ u| / 2) :=
      intervalIntegral.integral_mono_on hJ hB0i (hAΩi.add hμ2i) fun u hu ↦ by
          have := hB0le u hu; linarith
    have heq : (∫ u in t₀..t, ((‖A u‖ + |Ω u|) + |μ u| / 2)) =
        (∫ u in t₀..t, (‖A u‖ + |Ω u|)) + (∫ u in t₀..t, |μ u|) / 2 := by cas
    linarith
  have hIE'0 : 0 ≤ ∫ u in t₀..t, Eown' u :=
    intervalIntegral.integral_nonneg hJ fun u hu ↦ add_nonneg (hEown0 u hu) (by positivity)
  have hΛ0 : 0 ≤ ∫ u in t₀..t, (‖B₀ u‖ + |Ω u|) :=
    intervalIntegral.integral_nonneg hJ fun u _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hEint' : (∫ u in t₀..t, Eown' u) * (2 + 3 * ∫ u in t₀..t, (‖B₀ u‖ + |Ω u|)) ≤ 2e-3 := by
    nlinarith
  have hxi0 : ∀ u ∈ J, ξ₀ u ≠ 0 := fun u hu ↦ smul_ne_zero (Real.exp_pos _).ne' (hxi u hu)
  have hnorm0 : ∀ u ∈ J, ‖ξ₀ u‖ = Real.exp (-∫ x in t₀..u, μ' x / 2) * ‖ξ u‖ := fun u _ ↦ by
    change ‖Real.exp (-∫ x in t₀..u, μ' x / 2) • ξ u‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hup : ∀ u ∈ J, ‖ξ₀ u‖ ≤ Real.exp 5e-8 * ‖ξ u‖ := fun u hu ↦ by
    rw [hnorm0 u hu]
    have hI2 := (abs_le.1 (hIu u hu)).1
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
  have hdn : ∀ u ∈ J, ‖ξ u‖ ≤ Real.exp 5e-8 * ‖ξ₀ u‖ := fun u hu ↦ by
    rw [hnorm0 u hu, ← mul_assoc, ← Real.exp_add]
    have hI2 := (abs_le.1 (hIu u hu)).2
    have h1 : (1 : ℝ) ≤ Real.exp (5e-8 + -∫ x in t₀..u, μ' x / 2) := Real.one_le_exp (by linarith)
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  obtain ⟨⟨hcW1, hcW2⟩, ⟨hcM1, hcM2⟩⟩ := RInputsRing.angles_aux_windows4
  have hwin0 : ∀ s ∈ J, ∀ u ∈ J, ‖ξ₀ u‖ ≤ Real.exp (0.1231 + 3e-7) * ‖ξ₀ s‖ := by
    intro s hs u hu
    calc ‖ξ₀ u‖ ≤ Real.exp 5e-8 * ‖ξ u‖ := hup u hu
      _ ≤ Real.exp 5e-8 * (Real.exp (0.1231 + 2e-7) * ‖ξ s‖) :=
          mul_le_mul_of_nonneg_left (hwin s hs u hu) (Real.exp_pos _).le
      _ ≤ Real.exp 5e-8 * (Real.exp (0.1231 + 2e-7) * (Real.exp 5e-8 * ‖ξ₀ s‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdn s hs) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (0.1231 + 3e-7) * ‖ξ₀ s‖ := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hmono0 : ∀ s ∈ J, ∀ u ∈ J, s ≤ u → ‖ξ₀ s‖ ≤ Real.exp (1e-6 + 3e-7) * ‖ξ₀ u‖ := by
    intro s hs u hu hsu
    calc ‖ξ₀ s‖ ≤ Real.exp 5e-8 * ‖ξ s‖ := hup s hs
      _ ≤ Real.exp 5e-8 * (Real.exp (1e-6 + 2e-7) * ‖ξ u‖) :=
          mul_le_mul_of_nonneg_left (hmono s hs u hu hsu) (Real.exp_pos _).le
      _ ≤ Real.exp 5e-8 * (Real.exp (1e-6 + 2e-7) * (Real.exp 5e-8 * ‖ξ₀ u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdn u hu) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (1e-6 + 3e-7) * ‖ξ₀ u‖ := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; norm_num
  obtain ⟨ζ, hset, hζ0, h3, h4⟩ :=
    RInputsRing.strainH2_aux_pct t₀ t hJ B₀ Nf Φ₀ ξ₀ Ω Eown' _ _ ⟨hcW1, hcW2⟩ ⟨hcM1, hcM2⟩
    hflow0 hcont0 htr0 hparN hDu htru hΩc hEc' hE' hEint' hxi0 hwin0 hmono0
  have hζ0' : ζ t₀ = ξ t₀ := by
    rw [hζ0]
    change Real.exp (-∫ x in t₀..t₀, μ' x / 2) • ξ t₀ = ξ t₀
    rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_smul]
  refine ⟨⟨ζ, hset, hζ0', h3, h4⟩, ?_, hcont0, ?_⟩
  · intro a ha s hs
    have hI := RInputsRing.angles_aux_halfint4 μ t₀ t hJ hμc s hs a ha
    have hI' : |∫ x in s..a, μ x / 2| ≤ 5e-8 := by linarith
    change ‖T.pl.Phi m a s‖ ≤ Real.exp 5e-8 * ‖Real.exp (∫ x in s..a, μ x / 2) • T.pl.Phi m a s‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
    have hI2 := (abs_le.1 hI').1
    have h1 : (1 : ℝ) ≤ Real.exp (5e-8 + ∫ x in s..a, μ x / 2) := Real.one_le_exp (by linarith)
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  · exact hcontA.sub hcontA'

/-- The strain setting of `RInputsRing.strainH2_aux_pctNode4` for the first layer, read against the
steering rotation. -/
private theorem RInputsRing.strainH2_aux_pctNode4_one {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (hk1 : 1 ≤ k)
    (Ω' : ℝ → ℝ) (Eown : ℝ → ℝ) (hEc : ContinuousOn Eown (Icc (T.pl.tIn 1) t))
    (hE : ∀ u ∈ Icc (T.pl.tIn 1) t,
      ‖((T.nbg 1 u).D u - (deriv T.pl.ψ u) • Tower.Jop) -
        (Ω' u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi 0 u)))
          (Layer.perp (Tower.unitVec (T.pl.xi 0 u)))‖ ≤ Eown u)
    (hEint : ((∫ u in (T.pl.tIn 1)..t, Eown u) + DmuR Cg T 1 t) *
      (2 + 3 * ((∫ u in (T.pl.tIn 1)..t, (‖(T.nbg 1 u).D u‖ + |Ω' u|)) + 1e-7)) ≤ 2e-3)
    (hxi : ∀ u ∈ Icc (T.pl.tIn 1) t, T.pl.xi 0 u ≠ 0)
    (hwin : ∀ s ∈ Icc (T.pl.tIn 1) t, ∀ u ∈ Icc (T.pl.tIn 1) t,
      ‖T.pl.xi 0 u‖ ≤ Real.exp (0.1231 + 2e-7) * ‖T.pl.xi 0 s‖)
    (hmono : ∀ s ∈ Icc (T.pl.tIn 1) t, ∀ u ∈ Icc (T.pl.tIn 1) t, s ≤ u →
      ‖T.pl.xi 0 s‖ ≤ Real.exp (1e-6 + 2e-7) * ‖T.pl.xi 0 u‖)
    (hΩc : ContinuousOn Ω' (Icc (T.pl.tIn 1) t)) :
    (∃ ζ : ℝ → R2,
      Tower.StrainSetting (fun u ↦
        (T.nbg 1 u).D u + ((T.nbg 1 t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
        (fun a s ↦ Real.exp (∫ x in s..a, (T.nbg 1 t).mu x / 2) • T.pl.Phi 1 a s) ζ (T.pl.tIn 1) t ∧
      ζ (T.pl.tIn 1) = T.pl.xi 0 (T.pl.tIn 1) ∧
      (∀ s ∈ Icc (T.pl.tIn 1) t, ∀ u ∈ Icc (T.pl.tIn 1) t, ‖ζ u‖ ≤ 1.16 * ‖ζ s‖) ∧
      ∀ s ∈ Icc (T.pl.tIn 1) t, ∀ u ∈ Icc (T.pl.tIn 1) t, ∀ τ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤
        1.16 * ‖ζ τ‖ ^ 2) ∧
    (∀ a ∈ Icc (T.pl.tIn 1) t, ∀ s ∈ Icc (T.pl.tIn 1) t,
      ‖T.pl.Phi 1 a s‖ ≤ Real.exp 5e-8 * ‖Real.exp (∫ x in s..a, (T.nbg 1 t).mu x / 2) •
        T.pl.Phi 1 a s‖) ∧
    ContinuousOn (fun u ↦ (T.nbg 1 u).D u + ((T.nbg 1 t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
      (Icc (T.pl.tIn 1) t) ∧
    ContinuousOn (fun u ↦ (T.nbg 1 u).D u - (deriv T.pl.ψ u) • Tower.Jop) (Icc (T.pl.tIn 1) t) := by
  have hk := H.hk
  obtain ⟨htk, htIn, -⟩ := RInputsRing.angles_aux_times4 H 1 le_rfl hk
  have hJ : T.pl.tIn 1 ≤ t := htIn.trans htk
  have ht0 : T.pl.tIn 1 = 0 := by
    change T.pl.t (1 - 1) = 0; rw [show 1 - 1 = 0 from rfl]; exact H.base.t_zero
  set t₀ := T.pl.tIn 1
  set J : Set ℝ := Icc t₀ t with hJdef
  set μ : ℝ → ℝ := (T.nbg 1 t).mu
  set A : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T.nbg 1 u).D u
  set A' : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (deriv T.pl.ψ u) • Tower.Jop
  set ξ : ℝ → R2 := T.pl.xi 0
  set Ω : ℝ → ℝ := Ω'
  obtain ⟨hμc, hμi⟩ := RInputsRing.angles_aux_mu4 H 1 le_rfl hk
  have hc2 : ContinuousOn (fun u ↦ μ u / 2) J := hμc.div_const 2
  obtain ⟨hnode, hcontA, -⟩ := RInputsRing.angles_aux_K6facts4 H 1 le_rfl hk
  have hflow := RInputsRing.angles_aux_K7flow4 H 1 le_rfl hk
  obtain ⟨hψd, hψc, -, -⟩ := RInputsRing.angles_aux_stubK_steering_facts H
  have hJ0 : J = Icc 0 t := by rw [hJdef, ht0]
  have hψd' : ∀ u ∈ J, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) J u := by rw [hJ0]; exact hψd
  have hψc' : ContinuousOn (deriv T.pl.ψ) J := by rw [hJ0]; exact hψc
  set B₀ : ℝ → (R2 →L[ℝ] R2) := fun u ↦ A u + (μ u / 2) • ContinuousLinearMap.id ℝ R2
  set Φ₀ : ℝ → ℝ → (R2 →L[ℝ] R2) := fun a s ↦ Real.exp (∫ x in s..a, μ x / 2) • T.pl.Phi 1 a s
  have hflow0 : Layer.IsLinPropagator B₀ J Φ₀ :=
    RInputsRing.strainH2_aux_conjFlow A (fun u ↦ μ u / 2) t₀ t hc2 _ hflow
  have hcont0 : ContinuousOn B₀ J := hcontA.add (hc2.smul continuousOn_const)
  have htrsub : ∀ X Y : R2 →L[ℝ] R2, Tower.tr2 (X - Y) = Tower.tr2 X - Tower.tr2 Y := fun X Y ↦ by
    simp only [Tower.tr2, sub_apply, PiLp.sub_apply]; ring
  have htr0 : ∀ u ∈ J, Tower.tr2 (B₀ u) = 0 := by
    intro u hu
    change Tower.tr2 (A u + (μ u / 2) • ContinuousLinearMap.id ℝ R2) = 0
    rw [RInputsRing.strainH2_aux_trConj, show Tower.tr2 (A u) = -μ u from (hnode u hu).2]
    ring
  have htrJ : ∀ c : ℝ, Tower.tr2 (c • Tower.Jop) = 0 := fun c ↦ by
    simp [Tower.tr2, TowerEstimates.classM_rates_J_aux, (Tower.frame2D_facts_aux_perp_coord _).1,
      (Tower.frame2D_facts_aux_perp_coord _).2, e]
  have hparξ : Tower.IsDualTransported A' J ξ := by
    intro u hu
    obtain ⟨hd, heq, -⟩ := TowerEstimates.TowerData.xiN_base_hasDeriv T.pl (hψd' u hu)
    have hN : T.pl.xi 0 = fun s ↦ T.pl.N 0 • T.pl.xiN 0 s := rfl
    change HasDerivWithinAt (T.pl.xi 0)
        (-(ContinuousLinearMap.adjoint ((deriv T.pl.ψ u) • Tower.Jop)) (T.pl.xi 0 u)) J u
    rw [hN]
    have h := hd.const_smul (T.pl.N 0)
    refine h.congr_deriv ?_
    rw [heq]
    simp only [map_smul, smul_apply, smul_neg, smul_smul, mul_comm]
  have hcontP' : ContinuousOn A' J := hψc'.smul continuousOn_const
  set Nf : ℝ → (R2 →L[ℝ] R2) := fun u ↦ B₀ u - A' u
  have hDN : ∀ u, B₀ u - Nf u = A' u := fun u ↦ by change B₀ u - (B₀ u - A' u) = A' u; abel
  have hparN : Tower.IsDualTransported (fun u ↦ B₀ u - Nf u) J ξ := by
    intro u hu
    have h := hparξ u hu
    simp only [hDN]
    exact h
  have hDu : ContinuousOn Nf J := hcont0.sub hcontP'
  have htru : ∀ u ∈ J, Tower.tr2 (Nf u) = 0 := by
    intro u hu
    change Tower.tr2 (B₀ u - (deriv T.pl.ψ u) • Tower.Jop) = 0
    rw [htrsub, htr0 u hu, htrJ]; ring
  set Pf : ℝ → (R2 →L[ℝ] R2) := fun u ↦
    ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (ξ u)))
      (Layer.perp (Tower.unitVec (ξ u)))
  have hNf_form : ∀ u, Nf u = (A u - A' u) + (μ u / 2) • ContinuousLinearMap.id ℝ R2 := fun u ↦ by
    change (A u + (μ u / 2) • ContinuousLinearMap.id ℝ R2) - A' u = _
    abel
  set Eown' : ℝ → ℝ := fun u ↦ Eown u + |μ u| / 2
  have hE' : ∀ u ∈ J, ‖Nf u - (Ω u) • Pf u‖ ≤ Eown' u := by
    intro u hu
    rw [hNf_form u]
    have h1 := hE u hu
    have hid : ‖(μ u / 2) • ContinuousLinearMap.id ℝ R2‖ ≤ |μ u| / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    calc ‖(A u - A' u) + (μ u / 2) • ContinuousLinearMap.id ℝ R2 - Ω u • Pf u‖
        = ‖((A u - A' u) - Ω u • Pf u) + (μ u / 2) • ContinuousLinearMap.id ℝ R2‖ := by abel_nf
      _ ≤ ‖(A u - A' u) - Ω u • Pf u‖ + ‖(μ u / 2) • ContinuousLinearMap.id ℝ R2‖ := norm_add_le _ _
      _ ≤ Eown u + |μ u| / 2 := add_le_add h1 hid
  have hEc' : ContinuousOn Eown' J := hEc.add (hμc.abs.div_const 2)
  have hEown0 : ∀ u ∈ J, 0 ≤ Eown u := fun u hu ↦ (norm_nonneg _).trans (hE u hu)
  have hEi : IntervalIntegrable Eown volume t₀ t := hEc.intervalIntegrable_of_Icc hJ
  have hμ2i : IntervalIntegrable (fun u ↦ |μ u| / 2) volume t₀ t :=
    (hμc.abs.div_const 2).intervalIntegrable_of_Icc hJ
  have hAΩi : IntervalIntegrable (fun u ↦ ‖A u‖ + |Ω u|) volume t₀ t :=
    (hcontA.norm.add hΩc.abs).intervalIntegrable_of_Icc hJ
  have hIE' : (∫ u in t₀..t, Eown' u) ≤ (∫ u in t₀..t, Eown u) + DmuR Cg T 1 t := by
    have hsplit : (∫ u in t₀..t, Eown' u) = (∫ u in t₀..t, Eown u) + ∫ u in t₀..t, |μ u| / 2 :=
      intervalIntegral.integral_add hEi hμ2i
    have hmd : (∫ u in t₀..t, |μ u|) ≤ 2 * DmuR Cg T 1 t := H.muDiffR.1 hk1
    have heq : (∫ u in t₀..t, |μ u| / 2) = (∫ u in t₀..t, |μ u|) / 2 :=
      intervalIntegral.integral_div _ _
    linarith
  have hΩa : ContinuousOn (fun u ↦ |Ω u|) J := hΩc.abs
  have hB0le : ∀ u ∈ J, ‖B₀ u‖ ≤ ‖A u‖ + |μ u| / 2 := fun u _ ↦ by
    have hid : ‖(μ u / 2) • ContinuousLinearMap.id ℝ R2‖ ≤ |μ u| / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    exact (norm_add_le _ _).trans (add_le_add le_rfl hid)
  have hΛ' : (∫ u in t₀..t, (‖B₀ u‖ + |Ω u|)) ≤ (∫ u in t₀..t, (‖A u‖ + |Ω u|)) + 1e-7 := by
    have hB0i : IntervalIntegrable (fun u ↦ ‖B₀ u‖ + |Ω u|) volume t₀ t :=
      (hcont0.norm.add hΩa).intervalIntegrable_of_Icc hJ
    have hle : (∫ u in t₀..t, (‖B₀ u‖ + |Ω u|)) ≤ ∫ u in t₀..t, ((‖A u‖ + |Ω u|) + |μ u| / 2) :=
      intervalIntegral.integral_mono_on hJ hB0i (hAΩi.add hμ2i) fun u hu ↦ by
          have := hB0le u hu; linarith
    have heq : (∫ u in t₀..t, ((‖A u‖ + |Ω u|) + |μ u| / 2)) =
        (∫ u in t₀..t, (‖A u‖ + |Ω u|)) + (∫ u in t₀..t, |μ u|) / 2 := by
      rw [intervalIntegral.integral_add hAΩi hμ2i, intervalIntegral.integral_div]
    linarith
  have hΛ0 : 0 ≤ ∫ u in t₀..t, (‖B₀ u‖ + |Ω u|) :=
    intervalIntegral.integral_nonneg hJ fun u _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hIE'0 : 0 ≤ ∫ u in t₀..t, Eown' u :=
    intervalIntegral.integral_nonneg hJ fun u hu ↦ add_nonneg (hEown0 u hu) (by positivity)
  have hEint' : (∫ u in t₀..t, Eown' u) * (2 + 3 * ∫ u in t₀..t, (‖B₀ u‖ + |Ω u|)) ≤ 2e-3 := by
    nlinarith
  have hcW : 1 ≤ Real.exp (0.1231 + 2e-7) ∧ Real.exp (0.1231 + 2e-7) ≤ 1.1312 := by cega
  have hcM : 1 ≤ Real.exp (1e-6 + 2e-7) ∧ Real.exp (1e-6 + 2e-7) ≤ 1.000002 := by cega
  obtain ⟨ζ, hset, hζ0, h3, h4⟩ :=
    RInputsRing.strainH2_aux_pct t₀ t hJ B₀ Nf Φ₀ ξ Ω Eown' _ _ hcW hcM
    hflow0 hcont0 htr0 hparN hDu htru hΩc hEc' hE' hEint' hxi hwin hmono
  refine ⟨⟨ζ, hset, hζ0, h3, h4⟩, ?_, hcont0, hcontA.sub hcontP'⟩
  intro a ha s hs
  have hI := RInputsRing.angles_aux_halfint4 μ t₀ t hJ hμc s hs a ha
  have hI' : |∫ x in s..a, μ x / 2| ≤ 5e-8 := by linarith
  change ‖T.pl.Phi 1 a s‖ ≤ Real.exp 5e-8 * ‖Real.exp (∫ x in s..a, μ x / 2) • T.pl.Phi 1 a s‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  have hI2 := (abs_le.1 hI').1
  have h1 : (1 : ℝ) ≤ Real.exp (5e-8 + ∫ x in s..a, μ x / 2) := Real.one_le_exp (by linarith)
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- Under the Theorem R inputs the amplitudes, shears and wave vector lengths of the inserted layers
are continuous with nonzero wave vectors, and the base shear is continuous. -/
private theorem RInputsRing.strainH2_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ i, 1 ≤ i → i ≤ k → ContinuousOn (T.pl.Theta i) (Icc (T.pl.tIn i) t) ∧
      ContinuousOn (T.pl.Omega i) (Icc (T.pl.tIn i) t) ∧
        ContinuousOn (fun u ↦ ‖T.pl.xi i u‖) (Icc (T.pl.tIn i) t) ∧
        (∀ u ∈ Icc (T.pl.tIn i) t, T.pl.xiN i u ≠ 0 ∧ T.pl.xi i u ≠ 0)) ∧
    ContinuousOn (T.pl.Omega 0) (Icc 0 t) ∧
    (∀ u, T.pl.xi 0 u ≠ 0 ∧ ‖Tower.unitVec (T.pl.xi 0 u)‖ = 1) := by
  have hk := H.hk
  obtain ⟨-, hle, htk, -⟩ := (RInputsRing.prelim_aux_times H)
  have ht0 : T.pl.t 0 = 0 := H.state.1.t_zero
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hik
    obtain ⟨-, hnorm, -, hΘ, hΩ, -⟩ := RInputsRing.angles_aux_reduced_continuity4 H i hi hik
    obtain ⟨-, -, hne⟩ := RInputsRing.angles_aux_xiN_transport4 H i hi hik
    exact ⟨hΘ, hΩ, hnorm, fun u hu ↦
        ⟨hne u hu, smul_ne_zero (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl i).ne' (hne u hu)⟩⟩
  · obtain ⟨-, -, -, -, ⟨hcd, -, -⟩, -⟩ := RInputsRing.angles_aux_pins H
    have hψc : ContinuousOn T.pl.ψ (Icc 0 t) := hcd.continuousOn
    have hsinc : ContinuousOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (Icc 0 t) :=
      Real.continuous_sin.comp_continuousOn hψc
    have hΩdef : T.pl.Omega 0 = fun s ↦ κc * T.pl.base.A0 * ∫ τ in (0 : ℝ)..s,
        Real.sin (T.pl.ψ τ) := by
      rfl
    have h0t : (0 : ℝ) ≤ t := by rw [← ht0]; exact (hle 0 k (by omega) le_rfl).trans htk
    have hint : IntervalIntegrable (fun τ ↦ Real.sin (T.pl.ψ τ)) MeasureTheory.volume 0 t :=
      (hsinc.mono (by rw [Set.uIcc_of_le h0t])).intervalIntegrable
    have hFc : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (T.pl.ψ τ)) (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval' (μ := MeasureTheory.volume) hint
        (by rw [Set.uIcc_of_le h0t]; exact ⟨le_rfl, h0t⟩)
      rwa [Set.uIcc_of_le h0t] at h
    rw [hΩdef]
    exact (continuousOn_const.mul hFc)
  · intro u
    obtain ⟨hn1, -, -, -⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u
    have hne : T.pl.xiN 0 u ≠ 0 := by
      intro h; rw [h, norm_zero] at hn1; norm_num at hn1
    have hxi : T.pl.xi 0 u ≠ 0 :=
      smul_ne_zero (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 0).ne' hne
    exact ⟨hxi, Tower.frame2D_facts_aux_unit_norm _ hxi⟩

/-- The shears of the finished layers are at most `3.3 σ_i`, and at most `(2.42 + 0.0031) σ_S2`
after `t_k`. -/
private theorem RInputsRing.strainH2_aux_Omega {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ i, i + 1 ≤ k → ∀ u ∈ Icc (T.pl.t i) t,
      |T.pl.Omega i u| ≤ 3.3 * T.pl.sigmaFlat i ∧
          (T.pl.t k ≤ u → |T.pl.Omega i u| ≤ (2.42 + 0.0031) * T.pl.sigmaS2 i) := by
  intro i hi u hu
  obtain ⟨-, hle, _, -⟩ := (RInputsRing.prelim_aux_times H)
  have ht0 : T.pl.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hS2le, hS2pos⟩ := H.past.2.1 i hi
  have he : Real.exp 0.0046 ≤ 1.005 := by cega
  have hσ0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
  by_cases hku : T.pl.t k ≤ u
  · obtain ⟨-, -, -, hclk, hpos⟩ := H.torque i hi u ⟨hku, hu.2⟩
    have hΩ : T.pl.Omega i u ≤ (2.42 + 0.003 * (1 + 1.1e-5) + 1e-7) * T.pl.sigmaS2 i := by
      have := (div_le_iff₀ hS2pos).1 hclk
      exact this
    rw [abs_of_pos hpos]
    constructor
    · calc T.pl.Omega i u ≤ (2.42 + 0.003 * (1 + 1.1e-5) + 1e-7) * T.pl.sigmaS2 i := hΩ
        _ ≤ (2.42 + 0.003 * (1 + 1.1e-5) + 1e-7) * (Real.exp 0.0046 * T.pl.sigmaFlat i) :=
            mul_le_mul_of_nonneg_left hS2le (by norm_num)
        _ ≤ 3.3 * T.pl.sigmaFlat i := by nlinarith
    · intro _; exact hΩ.trans (mul_le_mul_of_nonneg_right (by norm_num) hS2pos.le)
  · push Not at hku
    refine ⟨?_, fun h ↦ absurd h (not_le.2 hku)⟩
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0
      have h := H.state.1.abs_Om0_le u ⟨by rw [← ht0]; exact hu.1, hku.le⟩
      have hΩ : T.pl.Omega 0 u = T.pl.Om0 u := by simp [Tower.TowerData.Omega]
      have hσ : T.pl.sigmaFlat 0 = Real.sqrt (κc * T.pl.base.A0) := by
        unfold Tower.TowerData.sigmaFlat; rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
      rw [hΩ, hσ]; exact h
    · exact (H.state.2.L i hi1 (by omega)).Omega_le u
          ⟨(hle (i - 1) i (by omega) (by omega)).trans hu.1, hku.le⟩ hu.1

/-- The planar gradient `Dlt` of layer `m` is the class-M gradient with conjugated shears up to the
jet tolerances, `∑ eps_i σ_i ≤ 1.85·10⁻⁸ σ_{m-1}`, and `‖Dlt‖ + |Ω_{m-1}| ≤ 1 + 6.69 σ_{m-1}`. -/
private theorem RInputsRing.strainH2_aux_Dlt {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) (m : ℕ) (hm :
        1 ≤ m) (hmk : m ≤ k) :
    (∑ i ∈ Finset.range m, T.epsJRing Cε i * T.pl.sigmaFlat i ≤ 1.85e-8 * T.pl.sigmaFlat (m - 1)) ∧
    ∀ u ∈ Icc (T.pl.tIn m) t, ‖T.pl.Dlt m u - Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦
      T.conjFactor i u * T.pl.Omega i u) (fun i ↦ Tower.unitVec (T.pl.xi i u)) m‖ ≤
      ∑ i ∈ Finset.range m, T.epsJRing Cε i * T.pl.sigmaFlat i ∧
      ‖T.pl.Dlt m u‖ + |T.pl.Omega (m - 1) u| ≤ 1 + 6.69 * T.pl.sigmaFlat (m - 1) := by
  obtain ⟨-, hle, _, -⟩ := (RInputsRing.prelim_aux_times H)
  have ht0 : T.pl.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hlay, -, hbase⟩ := (RInputsRing.strainH2_aux_cont H)
  obtain ⟨-, -, -, hvel⟩ := (RInputsRing.angles_aux_stubK_steering_facts H)
  obtain ⟨-, hσmono, hσsum⟩ := RInputsRing.angles_aux_aflat_chain H
  have hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have heps0 : ∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i :=
    fun i hi ↦ (RInputsRing.angles_aux_absR H hεR i (by omega)).1
  have hεsum : ∑ i ∈ Finset.range m, T.epsJRing Cε i ≤ 1.85e-8 := by
    have h := (RInputsRing.angles_aux_epsUpToR H hεR m (by omega)).2
    have he : (1.84 : ℝ) * TowerEstimates.epsUpTo (T.epsJRing Cε) m = ∑ i ∈ Finset.range m,
        T.epsJRing Cε i := by
      unfold TowerEstimates.epsUpTo; rw [← Finset.sum_div]; field_simp
    linarith
  clear hεR
  have hεσ : ∑ i ∈ Finset.range m, T.epsJRing Cε i * T.pl.sigmaFlat i ≤
      1.85e-8 * T.pl.sigmaFlat (m - 1) := by
    calc ∑ i ∈ Finset.range m, T.epsJRing Cε i * T.pl.sigmaFlat i
        ≤ ∑ i ∈ Finset.range m, T.epsJRing Cε i * T.pl.sigmaFlat (m - 1) :=
          Finset.sum_le_sum fun i hi ↦ by
          have hi' := Finset.mem_range.1 hi
          exact mul_le_mul_of_nonneg_left (hσmono i (m - 1) (by omega) (by omega))
              (heps0 i (by omega))
      _ = (∑ i ∈ Finset.range m, T.epsJRing Cε i) * T.pl.sigmaFlat (m - 1) := by rw [Finset.sum_mul]
      _ ≤ 1.85e-8 * T.pl.sigmaFlat (m - 1) := mul_le_mul_of_nonneg_right hεsum (hσ0 _)
  refine ⟨hεσ, fun u hu ↦ ?_⟩
  have htiu : ∀ i, i + 1 ≤ m → T.pl.t i ≤ u :=
    fun i hi ↦ (hle i (m - 1) (by omega) (by omega)).trans hu.1
  have h0u : 0 ≤ u := by rw [← ht0]; exact htiu 0 (by omega)
  have hjets : ∀ i < m, SiteJetBoundsRing T (T.epsJRing Cε) i u := fun i hi ↦
    H.jets i (by omega) u ⟨htiu i hi, hu.2⟩
  have hE :=
    (K12_delta_rate_bounds_ring_s_asm_6_aux_sitecoefc T (T.epsJRing Cε)
        (fun i ↦ T.conjFactor i u) m u hjets
    (fun i hi ↦ (hjets i hi).vel)).1
  refine ⟨hE, ?_⟩
  have hv : ∀ i < m, ‖Tower.unitVec (T.pl.xi i u)‖ = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact (hbase u).2
    · exact Tower.frame2D_facts_aux_unit_norm _
        ((hlay i hi1 (by omega)).2.2.2 u
          ⟨(hle (i - 1) (m - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).2
  have hDM : ‖Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦ T.conjFactor i u * T.pl.Omega i u)
      (fun i ↦ Tower.unitVec (T.pl.xi i u)) m‖ ≤ |deriv T.pl.ψ u| + ∑ i ∈ Finset.range m,
      |(fun i ↦ T.conjFactor i u * T.pl.Omega i u) i| :=
    BoussinesqBlowup.TowerEstimates.TowerData.RInputs.strainH2_aux_opnorm _ _ _ m hv
  have he7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
  have hĉ : ∑ i ∈ Finset.range m, |(fun i ↦ T.conjFactor i u * T.pl.Omega i u) i| ≤
      (1 + 2e-7) * ∑ i ∈ Finset.range m, |T.pl.Omega i u| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    obtain ⟨hc1, hc2⟩ := (hjets i hi').conj
    have hc0 : 0 ≤ T.conjFactor i u := le_trans (Real.exp_pos _).le hc1
    change |T.conjFactor i u * T.pl.Omega i u| ≤ (1 + 2e-7) * |T.pl.Omega i u|
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right (hc2.trans he7) (abs_nonneg _)
  have hΩi : ∑ i ∈ Finset.range m, |T.pl.Omega i u| ≤
      3.3 * ((1 + 2e-5) * T.pl.sigmaFlat (m - 1)) := by
    calc ∑ i ∈ Finset.range m, |T.pl.Omega i u| ≤ ∑ i ∈ Finset.range m, 3.3 * T.pl.sigmaFlat i :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi' := Finset.mem_range.1 hi
            exact ((RInputsRing.strainH2_aux_Omega H) i (by omega) u ⟨htiu i (by omega), hu.2⟩).1
      _ = 3.3 * ∑ i ∈ Finset.range m, T.pl.sigmaFlat i := by rw [Finset.mul_sum]
      _ ≤ 3.3 * ((1 + 2e-5) * T.pl.sigmaFlat (m - 1)) :=
        mul_le_mul_of_nonneg_left (hσsum m hm (by omega)) (by norm_num)
  have hΩm : |T.pl.Omega (m - 1) u| ≤ 3.3 * T.pl.sigmaFlat (m - 1) :=
    ((RInputsRing.strainH2_aux_Omega H) (m - 1) (by omega) u ⟨htiu (m - 1) (by omega), hu.2⟩).1
  have hψ1 : |deriv T.pl.ψ u| ≤ 1 := hvel u ⟨h0u, hu.2⟩
  have hD : ‖T.pl.Dlt m u‖ ≤ ‖Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦
      T.conjFactor i u * T.pl.Omega i u) (fun i ↦ Tower.unitVec (T.pl.xi i u)) m‖ + ‖T.pl.Dlt m u -
      Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦ T.conjFactor i u * T.pl.Omega i u) (fun i ↦
        Tower.unitVec (T.pl.xi i u)) m‖ := by
    have :=
      norm_add_le (Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦ T.conjFactor i u * T.pl.Omega i u)
          (fun i ↦ Tower.unitVec (T.pl.xi i u)) m)
          (T.pl.Dlt m u - Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦
            T.conjFactor i u * T.pl.Omega i u) (fun i ↦ Tower.unitVec (T.pl.xi i u)) m)
    rwa [add_sub_cancel] at this
  have hσm := hσ0 (m - 1)
  have hS0 : 0 ≤ ∑ i ∈ Finset.range m, |T.pl.Omega i u| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  nlinarith only [hD, hDM, hĉ, hΩi, hΩm, hψ1, hE, hεσ, hσm, hS0]

/-- The strain of layer `m` is nonnegative and monotone in the window, its increment over the stage
is at most `(1 + 1.1·10⁻⁵)` times the planar increment, and its total is at most `5.261 +
5.7/ψ₀`. -/
theorem RInputsRing.strainH2_aux_strain {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range m, |T.pl.Omega i τ|) (Icc (T.pl.tIn m) t) ∧
    (∀ s u, T.pl.tIn m ≤ s → s ≤ u → u ≤ t → 0 ≤ T.pl.strain m s u ∧ T.pl.strain m s u ≤
      T.pl.strain m (T.pl.tIn m) t) ∧
    T.pl.strain m (T.pl.t k) t ≤ (1 + 1.1e-5) * T.pl.incrLambda m k ∧
    T.pl.strain m (T.pl.tIn m) t ≤ 5.261 + 5.7 / T.pl.psi0 m := by
  have hκ := (RInputsRing.prelim_aux_kpos H)
  have hk := H.hk
  obtain ⟨-, hle, htk, -⟩ := (RInputsRing.prelim_aux_times H)
  have ht0 : T.pl.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hlay, hbase, -⟩ := (RInputsRing.strainH2_aux_cont H)
  obtain ⟨-, _, hσsum⟩ := RInputsRing.angles_aux_aflat_chain H
  have hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have htInk : T.pl.tIn m ≤ T.pl.t k := hle (m - 1) k (by omega) le_rfl
  have htIn0 : 0 ≤ T.pl.tIn m := by rw [← ht0]; exact hle 0 (m - 1) (by omega) (by omega)
  have hcont : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range m, |T.pl.Omega i τ|)
      (Icc (T.pl.tIn m) t) := by
    refine continuousOn_finsetSum _ fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact (hbase.mono (Icc_subset_Icc_left htIn0)).abs
    · exact ((hlay i hi1 (by omega)).2.1.mono
          (Icc_subset_Icc_left (hle (i - 1) (m - 1) (by omega) (by omega)))).abs
  have hnn : ∀ τ, 0 ≤ ∑ i ∈ Finset.range m, |T.pl.Omega i τ| :=
    fun τ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hii : ∀ a b, T.pl.tIn m ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range m, |T.pl.Omega i τ|)
        MeasureTheory.volume a b := by
    intro a b ha hab hb
    exact (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hmono : ∀ s u, T.pl.tIn m ≤ s → s ≤ u → u ≤ t → 0 ≤ T.pl.strain m s u ∧ T.pl.strain m s u ≤
      T.pl.strain m (T.pl.tIn m) t := by
    intro s u hs hsu hu
    unfold Tower.TowerData.strain
    refine ⟨intervalIntegral.integral_nonneg hsu fun τ _ ↦ hnn τ, ?_⟩
    exact intervalIntegral.integral_mono_interval hs hsu hu
        (Filter.Eventually.of_forall fun τ ↦ hnn τ)
      (hii _ _ le_rfl (htInk.trans htk) le_rfl)
  have hstage : T.pl.strain m (T.pl.t k) t ≤ T.pl.incrLambda m k := by
    have hS2 : ∀ i < m, T.pl.sigmaS2 i ≤ Real.exp 0.0615 * T.pl.sigmaFlat i := fun i hi ↦
      (H.past.2.1 i (by omega)).1.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (hσ0 i))
    have h := TowerEstimates.TowerData.strain_stage T.pl m (T.pl.t k) t (T.pl.varsigma k) htk
        H.durations.2.1 (hσ0 _)
      (fun i hi ↦ by
        rcases Nat.eq_zero_or_pos i with hi0 | hi1
        · subst hi0; exact hbase.mono
              (Icc_subset_Icc_left (by rw [← ht0]; exact hle 0 k (by omega) le_rfl))
        · exact (hlay i hi1 (by omega)).2.1.mono
              (Icc_subset_Icc_left (hle (i - 1) k (by omega) le_rfl)))
      (fun i hi u hu ↦
              ((RInputsRing.strainH2_aux_Omega H) i (by omega) u
                ⟨(hle i k (by omega) le_rfl).trans hu.1, hu.2⟩).2 hu.1)
      hS2 (hσsum m hm (by omega))
    exact h.trans (le_of_eq rfl)
  have hΛ0 : 0 ≤ T.pl.incrLambda m k := by grind
  refine ⟨hcont, hmono, ?_, ?_⟩
  · exact hstage.trans (le_mul_of_one_le_left hΛ0 (by norm_num))
  · have hadd : T.pl.strain m (T.pl.tIn m) t = T.pl.strain m (T.pl.tIn m) (T.pl.t k) +
        T.pl.strain m (T.pl.t k) t := by
      unfold Tower.TowerData.strain
      rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _ le_rfl htInk htk)
          (hii _ _ htInk htk le_rfl)]
    have hpast := H.state.1.S6_strain m hm hmk
    have htot := (schedule_sizes_ring pde T Cg k H.state).2.2.2.2.2.2.2.2.1 m hm hmk
    rw [Finset.sum_Ico_succ_top hmk] at htot
    rw [hadd]
    simp only [TowerData.ηrelR] at hpast ⊢
    nlinarith

/-- Deformation bound: with the offset and `H2` budgets, the kinematic propagator of layer `m` stays
at most `7.3 + 6.7/ψ₀`. -/
private theorem RInputsRing.strainH2_aux_deform {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) (m : ℕ) (hm :
        1 ≤ m) (hmk : m ≤ k)
    (Dpar : ℝ) (hDpar0 : 0 ≤ Dpar)
    (hNf2 : 2 ≤ m → ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖((T.nbg m u).D u - (T.nbg (m - 1) u).D u) - fderiv ℝ (T.pl.uL (m - 1) u) 0‖ ≤ Dpar)
    (hNf1 : m = 1 → ∀ u ∈ Icc (T.pl.tIn 1) t,
      ‖((T.nbg 1 u).D u - (deriv T.pl.ψ u) • Tower.Jop) - fderiv ℝ (T.pl.uL 0 u) 0‖ ≤ Dpar)
    (Doff : ℝ) (hDoff0 : 0 ≤ Doff)
    (hDoff : ∀ u ∈ Icc (T.pl.tIn m) t, ‖(T.nbg m u).D u - T.pl.Dlt m u‖ ≤ Doff)
    (hDoffL : Doff * (t - T.pl.tIn m) ≤ 1e-5)
    (hH2R : ((t - T.pl.tIn m) *
      (T.epsJRing Cε (m - 1) * T.pl.sigmaFlat (m - 1) + Dpar) + DmuR Cg T m t) *
      (2 + 3 * ((t - T.pl.tIn m) * (1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff) + 1e-7)) ≤ 2e-3) :
    ∀ u ∈ Icc (T.pl.tIn m) t, ∀ v ∈ Icc (T.pl.tIn m) t, ‖T.pl.Phi m u v‖ ≤
      7.3 + 6.7 / T.pl.psi0 m := by
  have hκ := (RInputsRing.prelim_aux_kpos H)
  obtain ⟨-, hle, htk, -⟩ := (RInputsRing.prelim_aux_times H)
  have ht0 : T.pl.t 0 = 0 := H.state.1.t_zero
  obtain ⟨hlay, hbase, hbase'⟩ := (RInputsRing.strainH2_aux_cont H)
  obtain ⟨hεσ, hDl⟩ := RInputsRing.strainH2_aux_Dlt H hεR m hm hmk
  have hepsR0 : ∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i :=
    fun i hi ↦ (RInputsRing.angles_aux_absR H hεR i (by omega)).1
  have hDltPrev : 2 ≤ m → ∑ i ∈ Finset.range (m - 1), T.epsJRing Cε i * T.pl.sigmaFlat i ≤
      1.85e-8 * T.pl.sigmaFlat (m - 1 - 1) :=
        fun h2 ↦ (RInputsRing.strainH2_aux_Dlt H hεR (m - 1) (by omega) (by omega)).1
  clear hεR
  obtain ⟨hSc, hSmono, -, hStot⟩ := (RInputsRing.strainH2_aux_strain H) m hm hmk
  have hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have htInk : T.pl.tIn m ≤ T.pl.t k := hle (m - 1) k (by omega) le_rfl
  have htIn : T.pl.tIn m ≤ t := htInk.trans htk
  have htIn0 : 0 ≤ T.pl.tIn m := by rw [← ht0]; exact hle 0 (m - 1) (by omega) (by omega)
  have hmono' : 2 ≤ m → T.pl.tIn (m - 1) ≤ T.pl.tIn m :=
    fun h2 ↦ hle (m - 1 - 1) (m - 1) (by omega) (by omega)
  have hlen : 0 ≤ t - T.pl.tIn m := by linarith
  obtain ⟨hμc, hμint⟩ := RInputsRing.angles_aux_mu4 H m hm hmk
  obtain ⟨-, hDc, -⟩ := RInputsRing.angles_aux_K6facts4 H m hm hmk
  have hΩc : ContinuousOn (T.pl.Omega (m - 1)) (Icc (T.pl.tIn m) t) := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m - 1 = 0 := by omega
      rw [this]; exact hbase.mono (Icc_subset_Icc_left htIn0)
    · exact (hlay (m - 1) (by omega) (by omega)).2.1.mono (Icc_subset_Icc_left (hmono' h2))
  obtain ⟨Eo, hEo⟩ : ∃ E : ℝ, E = T.epsJRing Cε (m - 1) * T.pl.sigmaFlat (m - 1) := ⟨_, rfl⟩
  have hEo0 : 0 ≤ Eo := by rw [hEo]; exact mul_nonneg (hepsR0 (m - 1) (by omega)) (hσ0 _)
  have hvel : ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖fderiv ℝ (T.pl.uL (m - 1) u) 0 -
        ((fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (Tower.unitVec (T.pl.xi (m - 1) u)))
          (Layer.perp (Tower.unitVec (T.pl.xi (m - 1) u)))‖ ≤
        Eo := by
    intro u hu
    have h := (H.jets (m - 1) (by omega) u ⟨by simpa [Tower.TowerData.tIn] using hu.1, hu.2⟩).vel
    simp only [Tower.unitVec, one_div]
    rw [hEo]
    exact h
  have hΩ'c : ContinuousOn (fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v)
      (Icc (T.pl.tIn m) t) :=
    ((RInputsRing.angles_aux_conjFactor_cont4 H (m - 1) (by omega)).mono
      (Icc_subset_Icc_left (hle (m - 1 - 1) (m - 1) (by omega) (by omega)))).mul hΩc
  have hΩ'le : ∀ u ∈ Icc (T.pl.tIn m) t, |T.conjFactor (m - 1) u * T.pl.Omega (m - 1) u| ≤
      |T.pl.Omega (m - 1) u| + 6.6e-7 * T.pl.sigmaFlat (m - 1) := by
    intro u hu
    obtain ⟨hc1, hc2⟩ :=
      (H.jets (m - 1) (by omega) u ⟨by simpa [Tower.TowerData.tIn] using hu.1, hu.2⟩).conj
    have hc0 : 0 ≤ T.conjFactor (m - 1) u := le_trans (Real.exp_pos _).le hc1
    have he7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
    have hΩ33 : |T.pl.Omega (m - 1) u| ≤ 3.3 * T.pl.sigmaFlat (m - 1) :=
      ((RInputsRing.strainH2_aux_Omega H) (m - 1) (by omega) u
        ⟨by simpa [Tower.TowerData.tIn] using hu.1, hu.2⟩).1
    rw [abs_mul, abs_of_nonneg hc0]
    nlinarith [abs_nonneg (T.pl.Omega (m - 1) u), hσ0 (m - 1)]
  have hxi : ∀ u ∈ Icc (T.pl.tIn m) t, T.pl.xi (m - 1) u ≠ 0 := by
    intro u hu
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m - 1 = 0 := by omega
      rw [this]; exact (hbase' u).1
    · exact ((hlay (m - 1) (by omega) (by omega)).2.2.2 u ⟨(hmono' h2).trans hu.1, hu.2⟩).2
  have horr := (H.orr (m - 1) (by omega)).2
  have hwin : ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖T.pl.xi (m - 1) u‖ ≤ Real.exp (0.1231 + 2e-7) * ‖T.pl.xi (m - 1) s‖ := by
    intro s hs u hu
    have hn := norm_nonneg (T.pl.xi (m - 1) s)
    rcases le_total s u with hsu | hus
    · exact (horr s ⟨hs.1, hs.2⟩ u ⟨hsu, hu.2⟩).2.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) hn)
    · calc ‖T.pl.xi (m - 1) u‖ ≤
            Real.exp 1e-6 * ‖T.pl.xi (m - 1) s‖ := (horr u ⟨hu.1, hu.2⟩ s ⟨hus, hs.2⟩).1
        _ ≤ Real.exp (0.1231 + 2e-7) * ‖T.pl.xi (m - 1) s‖ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) hn
  have hmono : ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, s ≤ u →
      ‖T.pl.xi (m - 1) s‖ ≤ Real.exp (1e-6 + 2e-7) * ‖T.pl.xi (m - 1) u‖ := fun s hs u hu hsu ↦
    (horr s ⟨hs.1, hs.2⟩ u ⟨hsu, hu.2⟩).1.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (norm_nonneg _))
  have hDn : ∀ u ∈ Icc (T.pl.tIn m) t, ‖(T.nbg m u).D u‖ ≤ ‖T.pl.Dlt m u‖ + Doff := fun u hu ↦ by
    have h := norm_add_le (T.pl.Dlt m u) ((T.nbg m u).D u - T.pl.Dlt m u)
    rw [add_sub_cancel] at h
    linarith [hDoff u hu]
  have hDΩc : ContinuousOn (fun u ↦
      ‖(T.nbg m u).D u‖ + |(fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u|)
      (Icc (T.pl.tIn m) t) := hDc.norm.add hΩ'c.abs
  have hpt : ∀ u ∈ Icc (T.pl.tIn m) t,
      (fun u ↦ ‖(T.nbg m u).D u‖ + |(fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u|) u ≤
        (fun _ ↦ 1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff) u := by
    intro u hu
    have h1 := (hDl u hu).2; have h2 := hDn u hu; have h3 := hΩ'le u hu; have h4 := hσ0 (m - 1)
    change ‖(T.nbg m u).D u‖ + |T.conjFactor (m - 1) u * T.pl.Omega (m - 1) u| ≤
        1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff
    linarith
  have hI2 : ∫ u in (T.pl.tIn m)..t,
      (‖(T.nbg m u).D u‖ + |(fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u|) ≤
      (t - T.pl.tIn m) * (1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff) := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) htIn
      ((hDΩc.mono (by rw [Set.uIcc_of_le htIn])).intervalIntegrable (μ := MeasureTheory.volume))
      intervalIntegrable_const hpt
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hI2nn : 0 ≤ ∫ u in (T.pl.tIn m)..t,
      (‖(T.nbg m u).D u‖ + |(fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u|) :=
    intervalIntegral.integral_nonneg htIn fun u _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hI1 : ∫ u in (T.pl.tIn m)..t, (fun _ ↦ Eo + Dpar) u = (t - T.pl.tIn m) * (Eo + Dpar) := by
    cas
  have h67 : 0 ≤ 1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff := by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 6.7) (hσ0 (m - 1))]
  have hDmu0 : 0 ≤ DmuR Cg T m t := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have hm1 : m = 1 := by omega
      subst hm1
      have h := H.muDiffR.1 hmk
      have h0 : 0 ≤ ∫ u in (T.pl.tIn 1)..t, |(T.nbg 1 t).mu u| :=
        intervalIntegral.integral_nonneg htIn fun u _ ↦ abs_nonneg _
      linarith
    · have h := H.muDiffR.2 m h2 hmk
      have h0 : 0 ≤ ∫ u in (T.pl.tIn m)..t, |(T.nbg m t).mu u - (T.nbg (m - 1) t).mu u| :=
        intervalIntegral.integral_nonneg htIn fun u _ ↦ abs_nonneg _
      linarith
  have hEint : ((∫ u in (T.pl.tIn m)..t, (fun _ ↦ Eo + Dpar) u) + DmuR Cg T m t) *
      (2 +
        3 * ((∫ u in (T.pl.tIn m)..t,
          (‖(T.nbg m u).D u‖ + |(fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u|)) +
        1e-7)) ≤ 2e-3 := by
    rw [hI1]
    have h2 :
        2 +
        3 * ((∫ u in (T.pl.tIn m)..t,
          (‖(T.nbg m u).D u‖ + |(fun v ↦
            T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u|)) + 1e-7) ≤
        2 + 3 * ((t - T.pl.tIn m) * (1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff) + 1e-7) := by
          linarith [hI2]
    have hnn : 0 ≤ (t - T.pl.tIn m) * (Eo + Dpar) + DmuR Cg T m t := by positivity
    calc ((t - T.pl.tIn m) * (Eo + Dpar) + DmuR Cg T m t) * (2 +
        3 * ((∫ u in (T.pl.tIn m)..t,
          (‖(T.nbg m u).D u‖ + |(fun v ↦
            T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u|)) + 1e-7))
        ≤ ((t - T.pl.tIn m) * (Eo + Dpar) + DmuR Cg T m t) *
          (2 + 3 * ((t - T.pl.tIn m) * (1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff) + 1e-7)) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ ≤ 2e-3 := by rw [hEo]; exact hH2R
  have hown' : Eo * (t - T.pl.tIn m) ≤ 1e-3 := by
    have hbr : (2 : ℝ) ≤ 2 + 3 *
        ((t - T.pl.tIn m) * (1 + 6.7 * T.pl.sigmaFlat (m - 1) + Doff) + 1e-7) := by
      linarith
    have hnn : 0 ≤ (t - T.pl.tIn m) * (Eo + Dpar) + DmuR Cg T m t := by positivity
    have h3 : ((t - T.pl.tIn m) * (Eo + Dpar) + DmuR Cg T m t) * 2 ≤ 2e-3 :=
      (mul_le_mul_of_nonneg_left hbr hnn).trans (by rw [hEo]; exact hH2R)
    nlinarith only [h3, mul_nonneg hlen hDpar0, mul_nonneg hlen hEo0, hEo0, hDpar0, hlen, hDmu0]
  clear hH2R
  obtain ⟨ηc, hηc⟩ : ∃ E : ℝ, E = (∑ i ∈ Finset.range m, T.epsJRing Cε i * T.pl.sigmaFlat i) +
      Doff := ⟨_, rfl⟩
  have hη0' : 0 ≤ ∑ i ∈ Finset.range m, T.epsJRing Cε i * T.pl.sigmaFlat i :=
    Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hepsR0 i (by have := Finset.mem_range.1 hi; omega)) (hσ0 i)
  have hη0 : 0 ≤ ηc := by rw [hηc]; exact add_nonneg hη0' hDoff0
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ → ℝ, η = fun u ↦ ηc + |(T.nbg m t).mu u| / 2 := ⟨_, rfl⟩
  have hηpos : ∀ u ∈ Icc (T.pl.tIn m) t, 0 ≤ η u := fun u _ ↦ by
    rw [hηdef]; exact add_nonneg hη0 (div_nonneg (abs_nonneg _) (by norm_num))
  have hηcont : ContinuousOn η (Icc (T.pl.tIn m) t) := by
    rw [hηdef]; exact continuousOn_const.add ((continuous_abs.comp_continuousOn hμc).div_const _)
  have hxi' : ∀ i < m, ∀ u ∈ Icc (T.pl.tIn m) t, T.pl.xi i u ≠ 0 := by
    intro i hi u hu
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact (hbase' u).1
    · exact ((hlay i hi1 (by omega)).2.2.2 u
          ⟨(hle (i - 1) (m - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).2
  have hΩc' : ∀ i < m, ContinuousOn (T.pl.Omega i) (Icc (T.pl.tIn m) t) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0; exact hbase.mono (Icc_subset_Icc_left htIn0)
    · exact (hlay i hi1 (by omega)).2.1.mono
          (Icc_subset_Icc_left (hle (i - 1) (m - 1) (by omega) (by omega)))
  have hDM : ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖((T.nbg m u).D u + ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2) -
        Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦ T.conjFactor i u * T.pl.Omega i u) (fun i ↦
          Tower.unitVec (T.pl.xi i u)) m‖ ≤ η u := by
    intro u hu
    have h1 := norm_add_le ((T.nbg m u).D u - T.pl.Dlt m u)
        (T.pl.Dlt m u - Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦
          T.conjFactor i u * T.pl.Omega i u) (fun i ↦ Tower.unitVec (T.pl.xi i u)) m)
    rw [sub_add_sub_cancel] at h1
    have h2 : ‖((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2‖ ≤ |(T.nbg m t).mu u| / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
          ContinuousLinearMap.norm_id_le
    have h3 :=
      norm_add_le ((T.nbg m u).D u - Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦
          T.conjFactor i u * T.pl.Omega i u) (fun i ↦ Tower.unitVec (T.pl.xi i u)) m)
          (((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
    have e : (T.nbg m u).D u + ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2 -
        Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦ T.conjFactor i u * T.pl.Omega i u) (fun i ↦
          Tower.unitVec (T.pl.xi i u)) m =
        ((T.nbg m u).D u - Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦
          T.conjFactor i u * T.pl.Omega i u) (fun i ↦ Tower.unitVec (T.pl.xi i u)) m) +
          ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2 := by abel
    have hηu : η u = ηc + |(T.nbg m t).mu u| / 2 := by rw [hηdef]
    have key' : _ ≤ η u :=
      le_trans h3 (by linarith only [hDoff u hu, (hDl u hu).1, hηc, h1, h2, hηu.le, hηu.ge])
    exact (congrArg (fun z ↦ ‖z‖) e).trans_le key'
  have hηL : ηc * (t - T.pl.tIn m) ≤ 1.06e-3 := by
    have hsplitη : ηc = (∑ i ∈ Finset.range (m - 1), T.epsJRing Cε i * T.pl.sigmaFlat i) +
        Eo + Doff := by
      rw [hηc, hEo, ← Finset.sum_range_succ, Nat.sub_add_cancel hm]
    have hη0'' : 0 ≤ ∑ i ∈ Finset.range (m - 1), T.epsJRing Cε i * T.pl.sigmaFlat i :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hepsR0 i (by have := Finset.mem_range.1 hi; omega)) (hσ0 i)
    have holdT : (∑ i ∈ Finset.range (m - 1), T.epsJRing Cε i * T.pl.sigmaFlat i) *
        (t - T.pl.tIn m) ≤ 5e-5 := by
      rcases Nat.lt_or_ge m 2 with h1 | h2
      · have h0 : m - 1 = 0 := by omega
        rw [h0, Finset.sum_range_zero, zero_mul]; norm_num
      have hL := H.durations.2.2.1 m h2 (by omega)
      set L' := Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j with hL'
      have hς0 : 0 ≤ ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.1 hj
        exact ((schedule_sizes_ring pde T Cg k H.state).2.2.2.2.2.2.2.2.2.2 j
            (by omega) (by omega)).1.le
      have hL'0 : 0 ≤ L' := by rw [hL']; positivity
      have htt : t - T.pl.tIn m ≤ L' := hL
      have hold : (∑ i ∈ Finset.range (m - 1), T.epsJRing Cε i * T.pl.sigmaFlat i) * L' ≤ 5e-5 := by
        have hεσ' := hDltPrev h2
        have hΛ := (schedule_sizes_ring pde T Cg k H.state).2.2.2.2.2.2.2.2.1 (m - 1)
            (by omega) (by omega)
        have hsum : ∑ k' ∈ Finset.Ico (m - 1) (k + 1), T.pl.incrLambda (m - 1) k' =
            2.621 * T.pl.sigmaFlat (m - 1 - 1) * ∑ j ∈ Finset.Ico (m - 1) (k + 1),
              T.pl.varsigma j := by
          rw [Finset.mul_sum]; rfl
        rw [hsum] at hΛ
        have hσς : T.pl.sigmaFlat (m - 1 - 1) * ∑ j ∈ Finset.Ico (m - 1) (k + 1),
            T.pl.varsigma j ≤ 1.17 := by
          linarith
        have he22 : Real.exp 0.0022 ≤ 1.0023 := by cega
        calc (∑ i ∈ Finset.range (m - 1), T.epsJRing Cε i * T.pl.sigmaFlat i) * L'
            ≤ (1.85e-8 * T.pl.sigmaFlat (m - 1 - 1)) * L' := mul_le_mul_of_nonneg_right hεσ' hL'0
          _ = 1.85e-8 * Real.exp 0.0022 *
              (T.pl.sigmaFlat (m - 1 - 1) * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j) := by
              ring
          _ ≤ 1.85e-8 * 1.0023 * 1.17 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left he22 (by norm_num)) hσς
                (mul_nonneg (hσ0 _) hς0) (by positivity)
          _ ≤ 5e-5 := by norm_num
      exact (mul_le_mul_of_nonneg_left htt hη0'').trans hold
    calc ηc * (t - T.pl.tIn m)
        = (∑ i ∈ Finset.range (m - 1), T.epsJRing Cε i * T.pl.sigmaFlat i) * (t - T.pl.tIn m) +
          Eo * (t - T.pl.tIn m) +
            Doff * (t - T.pl.tIn m) := by rw [hsplitη]; ring
      _ ≤ 5e-5 + 1e-3 + 1e-5 := add_le_add (add_le_add holdT hown') hDoffL
      _ ≤ 1.06e-3 := by norm_num
  have hfiμ : IntervalIntegrable (fun x ↦ |(T.nbg m t).mu x|) MeasureTheory.volume (T.pl.tIn m) t :=
    ((continuous_abs.comp_continuousOn hμc).mono (by rw [Set.uIcc_of_le htIn])).intervalIntegrable
  have hIη : ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, s ≤ u →
      ∫ τ in s..u, η τ ≤ 1.06e-3 + 5e-8 := by
    intro s hs u hu hsu
    have hsub : Icc s u ⊆ Icc (T.pl.tIn m) t := Icc_subset_Icc hs.1 hu.2
    have hci : IntervalIntegrable (fun τ ↦ |(T.nbg m t).mu τ| / 2) MeasureTheory.volume s u :=
      ((((continuous_abs.comp_continuousOn hμc).div_const 2).mono
        (by rw [Set.uIcc_of_le hsu]; exact hsub)).intervalIntegrable
        (μ := MeasureTheory.volume))
    have hsplit : ∫ τ in s..u, η τ = (u - s) * ηc + ∫ τ in s..u, |(T.nbg m t).mu τ| / 2 := by cas
    have h0 : (u - s) * ηc ≤ (t - T.pl.tIn m) * ηc :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1, hu.2]) hη0
    have h1 : (u - s) * ηc ≤ 1.06e-3 := h0.trans (by rw [mul_comm]; exact hηL)
    have hmn : ∫ x in s..u, |(T.nbg m t).mu x| ≤ ∫ x in (T.pl.tIn m)..t, |(T.nbg m t).mu x| :=
      intervalIntegral.integral_mono_interval hs.1 hsu hu.2
        (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) hfiμ
    have hdiv : ∫ τ in s..u, |(T.nbg m t).mu τ| / 2 = (∫ τ in s..u, |(T.nbg m t).mu τ|) / 2 :=
      intervalIntegral.integral_div _ _
    have h3 : ∫ τ in s..u, |(T.nbg m t).mu τ| / 2 ≤ 5e-8 := by rw [hdiv]; linarith only [hmn, hμint]
    rw [hsplit]; linarith only [h1, h3]
  have hE2 : 2 ≤ m → ∀ u ∈ Icc (T.pl.tIn m) t,
      ‖((T.nbg m u).D u - (T.nbg (m - 1) u).D u) -
        ((fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (Tower.unitVec (T.pl.xi (m - 1) u)))
          (Layer.perp (Tower.unitVec (T.pl.xi (m - 1) u)))‖ ≤
        (fun _ ↦ Eo + Dpar) u := by
    intro h2 u hu
    have h :=
      norm_add_le (((T.nbg m u).D u - (T.nbg (m - 1) u).D u) - fderiv ℝ (T.pl.uL (m - 1) u) 0)
      (fderiv ℝ (T.pl.uL (m - 1) u) 0 -
        ((fun v ↦ T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v) u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (Tower.unitVec (T.pl.xi (m - 1) u)))
          (Layer.perp (Tower.unitVec (T.pl.xi (m - 1) u))))
    rw [sub_add_sub_cancel] at h
    have h1' := hNf2 h2 u hu
    have h2' := hvel u hu
    change _ ≤ Eo + Dpar
    linarith only [h, h1', h2']
  have hE1 : m = 1 → ∀ u ∈ Icc (T.pl.tIn 1) t,
      ‖((T.nbg 1 u).D u - (deriv T.pl.ψ u) • Tower.Jop) -
        ((fun v ↦ T.conjFactor (1 - 1) v * T.pl.Omega (1 - 1) v) u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (Tower.unitVec (T.pl.xi 0 u))) (Layer.perp (Tower.unitVec (T.pl.xi 0 u)))‖ ≤
        (fun _ ↦ Eo + Dpar) u := by
    intro h1; subst h1; intro u hu
    have h := norm_add_le (((T.nbg 1 u).D u - (deriv T.pl.ψ u) • Tower.Jop) -
        fderiv ℝ (T.pl.uL (1 - 1) u) 0)
      (fderiv ℝ (T.pl.uL (1 - 1) u) 0 -
        ((fun v ↦ T.conjFactor (1 - 1) v * T.pl.Omega (1 - 1) v) u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (Tower.unitVec (T.pl.xi (1 - 1) u)))
          (Layer.perp (Tower.unitVec (T.pl.xi (1 - 1) u))))
    rw [sub_add_sub_cancel] at h
    have h1' := hNf1 rfl u hu
    have h2' := hvel u hu
    simp only [Nat.sub_self] at h h1' h2' ⊢
    linarith only [h, h1', h2']
  obtain ⟨⟨ζ, hset, -, hG, hW⟩, hundo, -, -⟩ :
      (∃ ζ : ℝ → R2,
        Tower.StrainSetting (fun u ↦
          (T.nbg m u).D u + ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
          (fun a s ↦ Real.exp (∫ x in s..a, (T.nbg m t).mu x / 2) • T.pl.Phi m a s) ζ
            (T.pl.tIn m) t ∧
        ζ (T.pl.tIn m) = T.pl.xi (m - 1) (T.pl.tIn m) ∧
        (∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, ‖ζ u‖ ≤ 1.16 * ‖ζ s‖) ∧
        ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, ∀ τ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤
          1.16 * ‖ζ τ‖ ^ 2) ∧
      (∀ a ∈ Icc (T.pl.tIn m) t, ∀ s ∈ Icc (T.pl.tIn m) t,
        ‖T.pl.Phi m a s‖ ≤ Real.exp 5e-8 * ‖Real.exp (∫ x in s..a, (T.nbg m t).mu x / 2) •
          T.pl.Phi m a s‖) ∧
      ContinuousOn (fun u ↦ (T.nbg m u).D u + ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
        (Icc (T.pl.tIn m) t) ∧ True := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · obtain rfl : m = 1 := by omega
      obtain ⟨A, B, C, -⟩ := RInputsRing.strainH2_aux_pctNode4_one H (by omega) (fun v ↦
          T.conjFactor (1 - 1) v * T.pl.Omega (1 - 1) v)
        (fun _ ↦ Eo + Dpar) continuousOn_const (hE1 rfl) hEint hxi hwin hmono hΩ'c
      exact ⟨A, B, C, trivial⟩
    · obtain ⟨A, B, C, -⟩ := RInputsRing.strainH2_aux_pctNode4 H m hm hmk h2 (fun v ↦
          T.conjFactor (m - 1) v * T.pl.Omega (m - 1) v)
        (fun _ ↦ Eo + Dpar) continuousOn_const (hE2 h2) hEint hxi hwin hmono hΩ'c
      exact ⟨A, B, C, trivial⟩
  have hcb : ∀ i < m, ∀ u ∈ Icc (T.pl.tIn m) t, Real.exp (-1e-7) ≤ T.conjFactor i u ∧
      T.conjFactor i u ≤ Real.exp 1e-7 :=
    fun i hi u hu ↦
      (H.jets i (by omega) u ⟨(hle i (m - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).conj
  have hcc : ∀ i < m, ContinuousOn (T.conjFactor i) (Icc (T.pl.tIn m) t) := fun i hi ↦
    (RInputsRing.angles_aux_conjFactor_cont4 H i (by omega)).mono
      (Icc_subset_Icc_left (by
        rcases Nat.eq_zero_or_pos i with hi0 | hi1
        · rw [hi0]; change T.pl.t 0 ≤ T.pl.tIn m; rw [ht0]; exact htIn0
        · exact hle (i - 1) (m - 1) (by omega) (by omega)))
  have hadd := RInputsRing.angles_aux_H2addHat4 T.pl m t
    (fun u ↦ (T.nbg m u).D u + ((T.nbg m t).mu u / 2) • ContinuousLinearMap.id ℝ R2)
    (fun a s ↦ Real.exp (∫ x in s..a, (T.nbg m t).mu x / 2) • T.pl.Phi m a s) ζ hset 1.16 1.16 hG hW
    η hηcont (fun i u ↦ T.conjFactor i u) hcb hcc hDM hxi' hΩc'
  have hψ := (H.durations.2.2.2.2.1 m hm hmk)
  have he5 : Real.exp 5e-8 ≤ 1 + 1e-7 := by cega
  have key : ∀ s ∈ Icc (T.pl.tIn m) t, ∀ u ∈ Icc (T.pl.tIn m) t, s ≤ u →
      ‖T.pl.Phi m u s‖ ≤ 7.3 + 6.7 / T.pl.psi0 m ∧ ‖T.pl.Phi m s u‖ ≤ 7.3 + 6.7 / T.pl.psi0 m := by
    intro s hs u hu hsu
    obtain ⟨h1, h2⟩ := hadd s hs u hu hsu
    have hI := hIη s hs u hu hsu
    have hstr := (hSmono s u hs.1 hsu hu.2).2.trans hStot
    have hψ0 := hψ.1
    have he7' : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
    have hS0 : 0 ≤ T.pl.strain m s u := (hSmono s u hs.1 hsu hu.2).1
    have heS : Real.exp 1e-7 * T.pl.strain m s u ≤ (1 + 2e-7) * T.pl.strain m s u :=
      mul_le_mul_of_nonneg_right he7' hS0
    have hψinv : 0 ≤ 5.7 / T.pl.psi0 m := by positivity
    have hX : 1.16 + 1.16 * (Real.exp 1e-7 * T.pl.strain m s u + 2 * ∫ τ in s..u, η τ) ≤
        7.2653 + 6.6121 / T.pl.psi0 m := by
      have h57 : 1.16 * (5.7 / T.pl.psi0 m) = 6.612 / T.pl.psi0 m := by ring
      have h571 : 6.6121 / T.pl.psi0 m = 6.612 / T.pl.psi0 m + 0.0001 / T.pl.psi0 m := by ring
      have hsmall : (1.16 * (2e-7 * (5.7 / T.pl.psi0 m))) ≤ 0.0001 / T.pl.psi0 m := by
        rw [show (1.16 * (2e-7 * (5.7 / T.pl.psi0 m))) = (1.16 * 2e-7 * 5.7) / T.pl.psi0 m by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hψ0.le
      nlinarith only [hstr, hI, h57, h571, hsmall, heS, hS0, hψinv]
    have hX0 : 0 ≤ 7.2653 + 6.6121 / T.pl.psi0 m := by positivity
    have hfin : Real.exp 5e-8 * (7.2653 + 6.6121 / T.pl.psi0 m) ≤ 7.3 + 6.7 / T.pl.psi0 m := by
      have hA : Real.exp 5e-8 * (7.2653 + 6.6121 / T.pl.psi0 m) ≤
          (1 + 1e-7) * (7.2653 + 6.6121 / T.pl.psi0 m) :=
        mul_le_mul_of_nonneg_right he5 hX0
      have hB : (1 + 1e-7) * (6.6121 / T.pl.psi0 m) ≤ 6.7 / T.pl.psi0 m := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hψ0.le
      linarith only [hA, hB]
    have hepos : 0 ≤ Real.exp 5e-8 := (Real.exp_pos _).le
    constructor
    · calc ‖T.pl.Phi m u s‖ ≤ Real.exp 5e-8 * ‖Real.exp (∫ x in s..u, (T.nbg m t).mu x / 2) •
            T.pl.Phi m u s‖ :=
            hundo u hu s hs
        _ ≤ Real.exp 5e-8 * (7.2653 + 6.6121 / T.pl.psi0 m) :=
          mul_le_mul_of_nonneg_left (h1.trans hX) hepos
        _ ≤ 7.3 + 6.7 / T.pl.psi0 m := hfin
    · calc ‖T.pl.Phi m s u‖ ≤ Real.exp 5e-8 * ‖Real.exp (∫ x in u..s, (T.nbg m t).mu x / 2) •
            T.pl.Phi m s u‖ :=
            hundo s hs u hu
        _ ≤ Real.exp 5e-8 * (7.2653 + 6.6121 / T.pl.psi0 m) :=
          mul_le_mul_of_nonneg_left (h2.trans hX) hepos
        _ ≤ 7.3 + 6.7 / T.pl.psi0 m := hfin
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact (key u hu v hv huv).2
  · exact (key v hv u hu hvu).1

/-- The wave vector of layer `m` stays in `[2^(-1/2) N_m, 6.46 N_m/ψ₀]` after landing and in
`[2^(-1/2) N_m, 6.5 N_m/ψ₀]` before `t_k`. -/
private theorem RInputsRing.strainH2_aux_stretch {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    (∀ u ∈ Icc (T.pl.t m) t, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N m ≤ ‖T.pl.xi m u‖ ∧
      ‖T.pl.xi m u‖ ≤ 6.46 * T.pl.N m / T.pl.psi0 m) ∧
    (∀ u ∈ Icc (T.pl.tIn m) (T.pl.t k), (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N m ≤ ‖T.pl.xi m u‖ ∧
      ‖T.pl.xi m u‖ ≤ 6.5 * T.pl.N m / T.pl.psi0 m) := by
  obtain ⟨-, hle, htk, -⟩ := (RInputsRing.prelim_aux_times H)
  have hN : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hψ := H.durations.2.2.2.2.1 m hm hmk
  have hxi : ∀ u, ‖T.pl.xi m u‖ = T.pl.N m * ‖T.pl.xiN m u‖ := fun u ↦ by
    simp only [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hN.le]
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.7072 := by cega
  constructor
  · intro u hu
    obtain ⟨hlo, hhi⟩ :=
      (H.orr m hmk).2 (T.pl.t m) ⟨le_rfl, (hle m k hmk le_rfl).trans htk⟩ u ⟨hu.1, hu.2⟩
    have hW := H.state.1.W3_stretch m hm hmk
    have hpark : ‖T.pl.xi m (T.pl.t m)‖ = T.pl.N m * ‖T.pl.xiN m (T.pl.t m)‖ := hxi _
    have he1 : Real.exp (0.1231 + 1e-7) ≤ 1.1311 := by cega
    have he2 : (0.999 : ℝ) ≤ (Real.exp 1e-6)⁻¹ := by cega
    have hψ0 := hψ.1
    constructor
    · have h1 : ‖T.pl.xi m (T.pl.t m)‖ ≤ Real.exp 1e-6 * ‖T.pl.xi m u‖ := hlo
      have h3 : 3.2 * T.pl.N m / T.pl.psi0 m ≤ ‖T.pl.xi m (T.pl.t m)‖ := by
        rw [hpark, div_le_iff₀ hψ0]; nlinarith [hW.1, hN]
      have h4 : (463 : ℝ) * T.pl.N m ≤ 3.2 * T.pl.N m / T.pl.psi0 m := by
        rw [le_div_iff₀ hψ0]; nlinarith [hψ.2, hN]
      have h5 : ‖T.pl.xi m u‖ ≥ (Real.exp 1e-6)⁻¹ * ‖T.pl.xi m (T.pl.t m)‖ := by
        rw [ge_iff_le, inv_mul_le_iff₀ (Real.exp_pos _)]; exact h1
      nlinarith [h2, hN, norm_nonneg (T.pl.xi m (T.pl.t m))]
    · have h3 : ‖T.pl.xi m (T.pl.t m)‖ ≤ 5.7 * T.pl.N m / T.pl.psi0 m := by
        rw [hpark, le_div_iff₀ hψ0]; nlinarith [hW.2, hN]
      calc ‖T.pl.xi m u‖ ≤ Real.exp (0.1231 + 1e-7) * ‖T.pl.xi m (T.pl.t m)‖ := hhi
        _ ≤ 1.1311 * (5.7 * T.pl.N m / T.pl.psi0 m) :=
          mul_le_mul he1 h3 (norm_nonneg _) (by norm_num)
        _ ≤ 6.46 * T.pl.N m / T.pl.psi0 m := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right hψ0]; nlinarith [hN]
  · exact RInputsRing.stretch H m hm hmk

/-- Main step of the strain bound: for every layer the strain increment is within `(1 + 1.1·10⁻⁵)`
of the planar one, the `H2` condition holds, the propagator is at most `7.3 + 6.7/ψ₀`, and the wave
vector at most `6.46 N/ψ₀`. -/
private theorem RInputsRing.strainH2_aux_main {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) :
    ∀ m, 1 ≤ m → m ≤ k →
      T.pl.strain m (T.pl.t k) t ≤ (1 + 1.1e-5) * T.pl.incrLambda m k ∧ T.pl.H2m m t ∧
      (∀ u ∈ Icc (T.pl.tIn m) t, ∀ v ∈ Icc (T.pl.tIn m) t, ‖T.pl.Phi m u v‖ ≤
        7.3 + 6.7 / T.pl.psi0 m) ∧
      (∀ u ∈ Icc (T.pl.t k) t, ‖T.pl.xi m u‖ ≤ 6.46 * T.pl.N m / T.pl.psi0 m) := by
  intro m hm hmk
  obtain ⟨-, hle, _, -⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨-, -, hstage, -⟩ := (RInputsRing.strainH2_aux_strain H) m hm hmk
  obtain ⟨Dpar, Doff, hDpar0, hDoff0, hNf2, hNf1, hDoff, hDoffL, hH2R⟩ :=
    RInputsRing.strainH2_aux_offsets2 H m hm hmk
  have hdef := RInputsRing.strainH2_aux_deform H hεR m hm hmk Dpar hDpar0 hNf2 hNf1 Doff hDoff0
      hDoff hDoffL hH2R
  obtain ⟨hafter, hbefore⟩ := (RInputsRing.strainH2_aux_stretch H) m hm hmk
  have hψ := H.durations.2.2.2.2.1 m hm hmk
  have htmk : T.pl.t m ≤ T.pl.t k := hle m k hmk le_rfl
  refine ⟨hstage, ⟨?_, ?_⟩, hdef, fun u hu ↦ (hafter u ⟨htmk.trans hu.1, hu.2⟩).2⟩
  · intro s hs u hu
    have h := hdef u hu s hs
    have hψ0 := hψ.1
    have h10 : 7.3 + 6.7 / T.pl.psi0 m ≤ 10 / T.pl.psi0 m := by
      have h73 : (7.3 : ℝ) ≤ 3.3 / T.pl.psi0 m := by rw [le_div_iff₀ hψ0]; nlinarith [hψ.2]
      have h33 : 3.3 / T.pl.psi0 m + 6.7 / T.pl.psi0 m = 10 / T.pl.psi0 m := by ring
      linarith
    exact h.trans h10
  · intro u hu
    rcases le_total u (T.pl.t k) with h1 | h1
    · exact hbefore u ⟨hu.1, h1⟩
    · obtain ⟨a, b⟩ := hafter u ⟨htmk.trans h1, hu.2⟩
      refine ⟨a, b.trans ?_⟩
      exact div_le_div_of_nonneg_right
          (by nlinarith [TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m]) hψ.1.le

/-- The strain and `H2` bound of Theorem R: for every layer `1 ≤ m ≤ k`, the strain over the stage
is at most `(1 + 1.1·10⁻⁵)` times its planar increment, `H2m` holds at `t`, the two-time propagators
are at most `(7.3 + 6.7/ψ₀)(1 + 10⁻⁷)`, and the wave vector at most `6.46(1 + 10⁻⁷) N/ψ₀`. -/
theorem RInputsRing.strainH2 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, 1 ≤ m → m ≤ k →
      T.pl.strain m (T.pl.t k) t ≤ (1 + 1.1e-5) * T.pl.incrLambda m k ∧ T.pl.H2m m t ∧
      (∀ u ∈ Icc (T.pl.tIn m) t, ∀ v ∈ Icc (T.pl.tIn m) t, ‖T.pl.Phi m u v‖ ≤
        (7.3 + 6.7 / T.pl.psi0 m) * (1 + 1e-7)) ∧
      (∀ u ∈ Icc (T.pl.t k) t, ‖T.pl.xi m u‖ ≤ 6.46 * (1 + 1e-7) * T.pl.N m / T.pl.psi0 m) := by
  intro m hm hmk
  have hεR := H.eps0
  obtain ⟨h1, h2, h3, h4⟩ := RInputsRing.strainH2_aux_main H hεR m hm hmk
  have hψ := (H.durations.2.2.2.2.1 m hm hmk).1
  have hN : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  refine ⟨h1, h2, fun u hu v hv ↦ (h3 u hu v hv).trans ?_, fun u hu ↦ (h4 u hu).trans ?_⟩
  · have : 0 ≤ 7.3 + 6.7 / T.pl.psi0 m := by positivity
    nlinarith
  · rw [mul_div_assoc, mul_div_assoc, mul_assoc]
    have : 0 ≤ T.pl.N m / T.pl.psi0 m := by positivity
    nlinarith

end Tower
end EulerBlowup.Ring
