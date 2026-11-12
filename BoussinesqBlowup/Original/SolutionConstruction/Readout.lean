/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts.ParkingTime

public import BoussinesqBlowup.Original.SolutionConstruction.Readout.Gradient
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# Reading off the blowup

The vorticity readout of chapter 11 for a tower satisfying `TowerSpec`. Each layer vanishes at its
entry time (`layer_vanishes_at_insertion`), and at a parking time `t k` the vorticity of the
designed velocity at the origin is the stirrer term plus the vorticities of the layers
(`designed_vorticity_at_parking`). After parking each layer's vorticity at the origin is close to
`Omega m` (`parked_node_vorticity`), and since the rates separate the vorticity at the origin is at
least `sigmaFlat (k - 1) - |ΔH (0)|` (`node_vorticity_lower`). So `readout_vorticity` shows that
the vorticity is unbounded near `Tstar`. The staircase and the gradient readout `readout_grad` are
in `BoussinesqBlowup.SolutionConstruction.Readout.Gradient`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}

/-- A continuous function that vanishes before `a` vanishes at `a`. -/
private theorem layer_vanishes_at_insertion_aux_limit (F : ℝ × R2 → ℝ) (a τ' : ℝ) (haτ : a ≤ τ')
    (hF : ContinuousOn F (Iic τ' ×ˢ univ)) (hzero : ∀ t < a, ∀ x, F (t, x) = 0) (x : R2) :
      F (a, x) = 0 := by
  have hcont : ContinuousWithinAt F (Iic τ' ×ˢ univ) (a, x) := hF (a, x) ⟨haτ, mem_univ _⟩
  have hcurve : Tendsto (fun s : ℝ ↦ (s, x)) (𝓝[<] a) (𝓝[Iic τ' ×ˢ univ] (a, x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.prodMk continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨(le_of_lt hs).trans haτ, mem_univ _⟩
  have hlim : Tendsto (fun s : ℝ ↦ F (s, x)) (𝓝[<] a) (𝓝 (F (a, x))) := hcont.tendsto.comp hcurve
  have hlim0 : Tendsto (fun s : ℝ ↦ F (s, x)) (𝓝[<] a) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hzero s hs x).symm
  exact tendsto_nhds_unique hlim hlim0

/-- Each layer vanishes at its entry time, in temperature, vorticity and velocity. -/
theorem layer_vanishes_at_insertion (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ m, 1 ≤ m → ∀ x, T.θL m (T.tIn m) x = 0 ∧ T.omL m (T.tIn m) x = 0 ∧
    T.uL m (T.tIn m) x = 0 := by
  intro m hm x
  have hm0 : m ≠ 0 := by omega
  have hmono : Monotone T.t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((theta_bounded_red_aux NStar Cg T hT (b + 1) (by omega)).t_mono
        (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) h).le
  have hI : T.t m ∈ T.I m := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, _, _, K, _, _, -⟩, -⟩ := hT.older m hm (T.t m) hI m hm le_rfl
  have hI' : T.t (m + 1) ∈ T.I (m + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R', hKin', hAmp', K', hS4', hG', -⟩, -⟩ :=
    hT.older (m + 1) (by omega) (T.t (m + 1)) hI' m hm (by omega)
  obtain ⟨hDsel, hrun⟩ := hT.run m hm
  have hreal := hrun.realised m hm (by omega) R' hKin' (T.tIn m) ⟨le_rfl,
      hmono (show m - 1 ≤ m + 1 by omega)⟩
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hthr : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
    rw [← hN]; exact (hNuni _ (T.P m).β_pos).trans (hT.thresholds m hm)
  obtain ⟨-, hθc, hωc, huc⟩ :=
    Layer.nthrUniform_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthr R' K'
      (T.N (m - 1)) hG' hS4' hAmp'
  have hτ' : (T.bg m (T.t (m + 1))).tIn ≤ (T.bg m (T.t (m + 1))).τ :=
    hmono (show m - 1 ≤ m + 1 by omega)
  have hzθ := layer_vanishes_at_insertion_aux_limit _ _ _ hτ' hθc.continuousOn
    (fun t ht y ↦ by simp only [ite_eq_right (not_le.2 ht)]) x
  have hzω := layer_vanishes_at_insertion_aux_limit _ _ _ hτ' hωc.continuousOn
    (fun t ht y ↦ by simp only [ite_eq_right (not_le.2 ht)]) x
  have hzu : ∀ i : Fin 2, uLayer Pr (T.P m) R' (T.N (m - 1)) (T.tIn m) x i = 0 := by
    intro i
    have h := layer_vanishes_at_insertion_aux_limit _ _ _ hτ' (huc i).continuousOn
      (fun t ht y ↦ by simp only [ite_eq_right (not_le.2 ht)]) x
    simp only [ite_eq_left (le_refl _)] at h
    exact h
  simp only [ite_eq_left (le_refl _)] at hzθ hzω
  obtain ⟨h1, h2, h3⟩ := hreal x
  refine ⟨by rw [h1]; exact hzθ, by rw [h2]; exact hzω, ?_⟩
  rw [h3]
  ext i
  rw [hzu i]; rfl

/-- The curl is additive. -/
private theorem designed_vorticity_at_parking_aux_curl_add (f g : R2 → R2) (x : R2)
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : curl2 (fun y ↦ f y + g y) x = curl2 f x + curl2 g x := by
  have hc : ∀ j : Fin 2, ∀ u : R2 → R2, DifferentiableAt ℝ u x →
      DifferentiableAt ℝ (fun y ↦ (u y) j) x :=
    fun j u hu ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).differentiableAt).comp x hu
  have hsplit : ∀ j : Fin 2, (fun y ↦ (f y + g y) j) = (fun y ↦ (f y) j) + fun y ↦ (g y) j := by
    intro j; funext y; simp
  unfold curl2 pd
  rw [hsplit 1, hsplit 0, fderiv_add (hc 1 f hf) (hc 1 g hg), fderiv_add (hc 0 f hf) (hc 0 g hg)]
  simp only [add_apply]
  ring

/-- The curl of a finite sum. -/
private theorem designed_vorticity_at_parking_aux_curl_sum (g : R2 → R2) (G : ℕ → R2 → R2) (x : R2)
    (hg : DifferentiableAt ℝ g x) (hG : ∀ m, DifferentiableAt ℝ (G m) x) (s : Finset ℕ) :
    curl2 (fun y ↦ g y + ∑ m ∈ s, G m y) x = curl2 g x + ∑ m ∈ s, curl2 (G m) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : DifferentiableAt ℝ (fun y ↦ g y + ∑ m ∈ s, G m y) x :=
      hg.add (by fun_prop)
    have heq : (fun y ↦ g y + ∑ m ∈ insert a s, G m y) = fun y ↦
        (g y + ∑ m ∈ s, G m y) + G a y := by
      grind
    rw [heq, designed_vorticity_at_parking_aux_curl_add _ _ x hsum (hG a), ih, Finset.sum_insert ha]
    ring

/-- `curl (c ∇^⊥ f) = c Δ f`. -/
theorem designed_vorticity_at_parking_aux_curl_smul_perpGrad (c : ℝ) (f : R2 → ℝ) (x : R2)
    (hf : ContDiff ℝ ∞ f) : curl2 (fun y ↦ c • perpGrad f y) x = c * lap f x := by
  have hpd : ∀ i : Fin 2, Differentiable ℝ (pd i f) := fun i ↦
    ((hf.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).differentiable (by simp)
  have h0 : (fun y ↦ (c • perpGrad f y) 0) = fun y ↦ c * (-(pd 1 f y)) := by
    funext y; simp [perpGrad, e]
  have h1 : (fun y ↦ (c • perpGrad f y) 1) = fun y ↦ c * pd 0 f y := by funext y; simp [perpGrad, e]
  unfold curl2
  rw [h0, h1]
  have hneg : (fun y ↦ c * -(pd 1 f y)) = fun y ↦ (-c) * pd 1 f y := by funext y; ring
  change fderiv ℝ (fun y ↦ c * pd 0 f y) x (e 0) - fderiv ℝ (fun y ↦ c * -(pd 1 f y)) x (e 1) = _
  rw [hneg, fderiv_const_mul ((hpd 0) x), fderiv_const_mul ((hpd 1) x)]
  simp only [smul_apply, smul_eq_mul]
  unfold lap
  simp only [pd]
  ring

/-- At a parking time `t k` the vorticity of the designed velocity at the origin is
`ψ'(t k) ΔH (0) + ∑_{m ≤ k} ω_m (t k, 0)`, with `|ψ'(t k)| ≤ 1`. -/
theorem designed_vorticity_at_parking (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) :
    curl2 (Designed.vel T (T.t k)) 0 = deriv T.ψ (T.t k) * lap Pr.H 0 + ∑ m ∈ Finset.range (k + 1),
      T.omL m (T.t k) 0 ∧
    |deriv T.ψ (T.t k)| ≤ 1 := by
  have hP := Lit.potential_theory_R2
  classical
  set τ := T.t k with hτdef
  have hredk := theta_bounded_red_aux NStar Cg T hT (k + 1) (by omega)
  have hmono : Monotone T.t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((theta_bounded_red_aux NStar Cg T hT (b + 1) (by omega)).t_mono
        (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) h).le
  have hτpos : 0 < τ := by
    have := hredk.t_mono (Nat.zero_le (k + 1)) (show k ≤ k + 1 by omega) (by omega : 0 < k)
    rwa [hredk.t_zero] at this
  have hτlt : τ < T.t (k + 1) :=
    hredk.t_mono (show k ≤ k + 1 by omega) (show k + 1 ≤ k + 1 from le_rfl) (by omega)
  have hψ : |deriv T.ψ τ| ≤ 1 := by
    have hv := hredk.S9_vel τ ⟨hτpos.le, hτlt.le⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hτpos hτlt)] at hv
  refine ⟨?_, hψ⟩
  have hvan := layer_vanishes_at_insertion NStar Cg hNuni T hT (k + 1) (by omega)
  have htIn : T.tIn (k + 1) = τ := by unfold TowerData.tIn; simp [hτdef]
  have hvel : Designed.vel T τ = fun x ↦ T.uSt τ x + ∑ m ∈ Finset.range (k + 1), T.uL m τ x := by
    funext x
    unfold Designed.vel
    congr 1
    rw [tsum_eq_sum (s := Finset.range (k + 2)) (fun m hm ↦ ?_)]
    · rw [Finset.sum_range_succ]
      have hlast : (if T.tIn (k + 1) ≤ τ then T.uL (k + 1) τ x else 0) = 0 := by grind
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left (show T.tIn m ≤
          τ from hmono (show m - 1 ≤ k by have := Finset.mem_range.1 hm; omega))]
    · have hm' : k + 2 ≤ m := by have := Finset.mem_range.not.1 hm; omega
      rw [ite_eq_right]
      unfold TowerData.tIn
      exact not_le.2 (lt_of_lt_of_le hτlt (hmono (by omega)))
  have ht' : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨hDsel, hrun⟩ := hT.run k hk
  have hlayer : ∀ m, 1 ≤ m → m ≤ k → Differentiable ℝ (T.uL m τ) ∧ curl2 (T.uL m τ) 0 =
      T.omL m τ 0 := by
    intro m hm1 hmk
    have hm0 : m ≠ 0 := by omega
    obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
      hT.older (k + 1) (by omega) (T.t (k + 1)) ht' m hm1 (by omega)
    obtain ⟨tv, hSO⟩ := hT.sizes (k + 1) (by omega) (T.t (k + 1)) ht' m hm1 (by omega) R hKin
    have htin : T.tIn m ≤ τ := hmono (show m - 1 ≤ k by omega)
    have hera : τ ∈ Icc (T.bg m (T.t (k + 1))).tIn (T.bg m (T.t (k + 1))).τ := ⟨htin, hτlt.le⟩
    have hreal := hrun.realised m hm1 (by omega) R hKin τ ⟨htin, hτlt.le⟩
    set ζ := omegaLayer Pr (T.P m) R (T.N (m - 1)) τ
    have hueq : T.uL m τ = biotSavart ζ := funext fun y ↦ (hreal y).2.2
    have hωeq : T.omL m τ 0 = ζ 0 := (hreal 0).2.1
    have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
    have hthr : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
      rw [← hN]; exact (hNuni _ (T.P m).β_pos).trans (hT.thresholds m hm1)
    have hcut :=
      (Layer.nthrUniform_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthr R K
          (T.N (m - 1)) hG hS4 hAmp).2.2.1
    have hsm : ContDiff ℝ ∞ ζ := by
      have hcomp : ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ if (T.bg m (T.t (k + 1))).tIn ≤ z.1 then
          omegaLayer Pr (T.P m) R (T.N (m - 1)) z.1 z.2 else 0) ∘ fun y : R2 ↦ (τ, y)) univ :=
        hcut.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦
              ⟨show τ ≤ T.t (k + 1) from hτlt.le, mem_univ _⟩)
      have h2 : ContDiffOn ℝ ∞ ζ univ := hcomp.congr fun y _ ↦ by grind
      exact contDiffOn_univ.1 h2
    obtain ⟨Rχ, hRχ⟩ : ∃ r, tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) r :=
      (Pr.hχc.compact : IsCompact (tsupport Pr.χc)).isBounded.subset_closedBall 0
    have hcs : HasCompactSupport ζ := by
      refine (isCompact_closedBall (0 : R2)
          (max ((T.P m).gammaStar * (T.P m).ell) Rχ)).of_isClosed_subset
        (isClosed_tsupport _) ((hSO.supp_om τ hera).trans ?_)
      intro x hx
      rcases hx with h | h
      · exact Metric.closedBall_subset_closedBall (le_max_left _ _) h
      · exact Metric.closedBall_subset_closedBall (le_max_right _ _) (hRχ h)
    obtain ⟨hNPsm, -, -⟩ := hP.newtonian ζ hsm hcs
    have hud : Differentiable ℝ (biotSavart ζ) := by
      have hpd : ∀ i : Fin 2, Differentiable ℝ (pd i (newtonPotential ζ)) := fun i ↦
        ((hNPsm.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).differentiable
          (by simp)
      change Differentiable ℝ (perpGrad (newtonPotential ζ))
      unfold perpGrad
      exact ((hpd 1).neg.smul_const _).add ((hpd 0).smul_const _)
    rw [hueq, hωeq]
    exact ⟨hud, biotSavart_curl hP ζ hsm hcs 0⟩
  have hbase : Differentiable ℝ (T.uL 0 τ) ∧ curl2 (T.uL 0 τ) 0 = T.omL 0 τ 0 := by
    have hu : T.uL 0 τ = perpGrad (T.basePsi τ) := funext fun x ↦ hT.base.u0 τ hτpos.le x
    have hψb : ContDiff ℝ ∞ (T.basePsi τ) := by
      have h1 : ContDiff ℝ ∞ fun x : R2 ↦ Real.cos (inner ℝ (T.xi 0 τ) x) :=
        Real.contDiff_cos.comp (innerSL ℝ (T.xi 0 τ)).contDiff
      have h2 : ContDiff ℝ ∞ fun x : R2 ↦ Pr.χ0 (rot (-(T.ψ τ)) x) :=
        Pr.hχ.smooth.comp (stepFacts_suppliers_aux_rot_contDiff _)
      have : T.basePsi τ = fun x ↦ -(T.Om0 τ / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 τ) x) *
          Pr.χ0 (rot (-(T.ψ τ)) x) := rfl
      rw [this]
      exact (contDiff_const.mul h1).mul h2
    have hpd : ∀ i : Fin 2, Differentiable ℝ (pd i (T.basePsi τ)) := fun i ↦
      ((hψb.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).differentiable (by simp)
    refine ⟨?_, (hT.base.om0 τ hτpos.le 0).symm⟩
    rw [hu]
    unfold perpGrad
    exact ((hpd 1).neg.smul_const _).add ((hpd 0).smul_const _)
  have hall : ∀ m, m ≤ k → Differentiable ℝ (T.uL m τ) ∧ curl2 (T.uL m τ) 0 = T.omL m τ 0 := by
    grind
  have hH : ContDiff ℝ ∞ Pr.H := Pr.hH.smooth
  have hst_diff : Differentiable ℝ (T.uSt τ) := by
    have hpd : ∀ i : Fin 2, Differentiable ℝ (pd i Pr.H) := fun i ↦
      ((hH.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).differentiable (by simp)
    have hperp : Differentiable ℝ (perpGrad Pr.H) := by
      unfold perpGrad
      exact ((hpd 1).neg.smul_const _).add ((hpd 0).smul_const _)
    have : T.uSt τ = fun x ↦ deriv T.ψ τ • perpGrad Pr.H x := rfl
    rw [this]
    exact hperp.const_smul (deriv T.ψ τ)
  have hst_curl : curl2 (T.uSt τ) 0 = deriv T.ψ τ * lap Pr.H 0 :=
    designed_vorticity_at_parking_aux_curl_smul_perpGrad _ _ 0 hH
  rw [hvel]
  have hG : ∀ m, DifferentiableAt ℝ (fun y ↦ if m ≤ k then T.uL m τ y else 0) 0 := by
    intro m
    by_cases hm : m ≤ k
    · simp only [ite_eq_left hm]; exact ((hall m hm).1 0)
    · simp only [ite_eq_right hm]; exact differentiableAt_const _
  have hrew : (fun x ↦ T.uSt τ x + ∑ m ∈ Finset.range (k + 1), T.uL m τ x) =
      fun x ↦ T.uSt τ x + ∑ m ∈ Finset.range (k + 1),
        (fun y ↦ if m ≤ k then T.uL m τ y else 0) x := by
    funext x; congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by
      simp only [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
  rw [hrew, designed_vorticity_at_parking_aux_curl_sum _ _ 0 (hst_diff 0) hG, hst_curl]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have : (fun y ↦ if m ≤ k then T.uL m τ y else 0) = T.uL m τ := by funext y; rw [ite_eq_left hmk]
  rw [this]
  exact (hall m hmk).2

/-- `curl ∇^⊥ f = ∂_0^2 f + ∂_1^2 f`. -/
private theorem parked_node_vorticity_aux_curl_perpGrad (f : R2 → ℝ) (x : R2) :
    curl2 (perpGrad f) x = pd 0 (pd 0 f) x + pd 1 (pd 1 f) x := by
  have h0 : (fun y ↦ (perpGrad f y) 0) = fun y ↦ -(pd 1 f y) := by funext y; simp [perpGrad, e]
  have h1 : (fun y ↦ (perpGrad f y) 1) = fun y ↦ pd 0 f y := by funext y; simp [perpGrad, e]
  have hneg : pd 1 (fun y ↦ -(pd 1 f y)) x = -(pd 1 (fun y ↦ pd 1 f y) x) := by
    change fderiv ℝ (fun y ↦ -(pd 1 f y)) x (e 1) = _
    rw [show (fun y ↦ -(pd 1 f y)) = -(fun y ↦ pd 1 f y) from rfl, fderiv_neg]; rfl
  unfold curl2; rw [h0, h1, hneg]; ring

/-- The antisymmetric part of a matrix is at most twice its norm. -/
private theorem parked_node_vorticity_aux_cpart_le (M : R2 →L[ℝ] R2) : |(M (e 0)) 1 -
    (M (e 1)) 0| ≤ 2 * ‖M‖ := by
  have he : ∀ i : Fin 2, ‖(e i : R2)‖ = 1 := fun i ↦ by simp [e]
  have hc : ∀ i j : Fin 2, |(M (e i)) j| ≤ ‖M‖ := by
    intro i j
    calc |(M (e i)) j| = ‖(M (e i)) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖M (e i)‖ := PiLp.norm_apply_le (M (e i)) j
      _ ≤ ‖M‖ * ‖(e i : R2)‖ := M.le_opNorm _
      _ = ‖M‖ := by rw [he, mul_one]
  calc |(M (e 0)) 1 - (M (e 1)) 0| ≤ |(M (e 0)) 1| + |(M (e 1)) 0| := abs_sub _ _
    _ ≤ ‖M‖ + ‖M‖ := add_le_add (hc 0 1) (hc 1 0)
    _ = 2 * ‖M‖ := by ring

/-- The antisymmetric part of the unit shear along `ξ` is `1`. -/
private theorem parked_node_vorticity_aux_cpart_shear (ξ : R2) (hξ : ξ ≠ 0) :
    (shearCLM ξ (e 0)) 1 - (shearCLM ξ (e 1)) 0 = 1 := by
  have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hn0 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  have h0 : (shearCLM ξ (e 0)) 1 = (‖ξ‖ ^ 2)⁻¹ * (ξ 0 * ξ 0) := by
    simp [shearCLM, perp, e, EuclideanSpace.inner_single_right]
  have h1 : (shearCLM ξ (e 1)) 0 = (‖ξ‖ ^ 2)⁻¹ * (ξ 1 * -(ξ 1)) := by
    simp [shearCLM, perp, e, EuclideanSpace.inner_single_right]
  have hs : ξ 0 ^ 2 + ξ 1 ^ 2 ≠ 0 := hn ▸ hn0
  rw [h0, h1, hn]
  field_simp
  ring

/-- `∂_i^2 (c cos ⟨ξ, x⟩)` at the origin is `-c ξ_i^2`. -/
private theorem parked_node_vorticity_aux_cos2 (c : ℝ) (ξ : R2) (i : Fin 2) :
    pd i (pd i (fun x : R2 ↦ c * Real.cos (inner ℝ ξ x))) 0 = -(c * ξ i ^ 2) := by
  have hξi : ∀ _ : R2, innerSL ℝ ξ (e i) = ξ i := by
    intro _; rw [innerSL_apply_apply]
    simpa [e] using EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) ξ
  have hd1 : ∀ y : R2, HasFDerivAt (fun x : R2 ↦ c * Real.cos (inner ℝ ξ x))
      (c • (-(Real.sin (inner ℝ ξ y)) • innerSL ℝ ξ)) y := by
    intro y
    exact ((Real.hasDerivAt_cos _).comp_hasFDerivAt y (innerSL ℝ ξ).hasFDerivAt).const_mul c
  have hpd : pd i (fun x : R2 ↦ c * Real.cos (inner ℝ ξ x)) = fun y ↦
      -(c * ξ i) * Real.sin (inner ℝ ξ y) := by
    funext y
    change fderiv ℝ (fun x : R2 ↦ c * Real.cos (inner ℝ ξ x)) y (e i) = _
    rw [(hd1 y).fderiv, smul_apply, smul_apply, hξi y]
    simp [smul_eq_mul]; ring
  rw [hpd]
  have hd2 : HasFDerivAt (fun y : R2 ↦ -(c * ξ i) * Real.sin (inner ℝ ξ y))
      (-(c * ξ i) • (Real.cos (inner ℝ ξ (0 : R2)) • innerSL ℝ ξ)) 0 :=
    ((Real.hasDerivAt_sin _).comp_hasFDerivAt 0 (innerSL ℝ ξ).hasFDerivAt).const_mul _
  change fderiv ℝ (fun y : R2 ↦ -(c * ξ i) * Real.sin (inner ℝ ξ y)) 0 (e i) = _
  rw [hd2.fderiv, smul_apply, smul_apply, hξi 0]
  simp [smul_eq_mul]; ring

/-- The flat value of layer `m`'s frozen background is `Aflat4 m`. -/
theorem parked_node_vorticity_aux_aflat (T : TowerData κ Pr) (m : ℕ) (τ' : ℝ) (hτ : T.tIn m ≤ τ') :
    (T.bg m τ').Aflat = T.Aflat4 m := by
  simp only [TowerData.Aflat4, TowerData.Glt, TowerData.bg, Background.Aflat, Background.G,
      min_eq_left hτ,
    min_self]

/-- The ramp, `whatD`, wave vector and `ν` of a matching recipe are those of the tower. -/
theorem parked_node_vorticity_aux_ident (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hKin : T.IsKinOn m τ' R) (t : ℝ)
    (ht : t ∈ Icc (T.tIn m) τ') :
    Layer.ramp Pr (T.bg m τ') (T.N (m - 1)) = T.ramp m ∧ R.whatD t = T.whatD m t ∧
      R.xi (T.P m).N t = T.xi m t ∧ (T.bg m τ').nu κ (T.P m).N = T.nu m := by
  have hm0 : m ≠ 0 := by omega
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  obtain ⟨hramp, -, hwh, hxi⟩ := parked_site_grad_aux_ident T m hm τ' R hKin t ht
  refine ⟨hramp, hwh, hxi, ?_⟩
  unfold Background.nu TowerData.nu
  rw [parked_node_vorticity_aux_aflat T m τ' (ht.1.trans ht.2), hN]

/-- The base vorticity at the origin is exactly `Omega 0`. -/
theorem parked_node_vorticity_aux_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (τ : ℝ) (hτ : 0 ≤ τ) : T.omL 0 τ 0 = T.Omega 0 τ := by
  have hN0pos : 0 < T.base.N0 := by
    have h1 := hT.base.N0_ge
    have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
    rw [h2] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  set ξ := T.xi 0 τ
  set c : ℝ := -(T.Om0 τ / T.base.N0 ^ 2) with hc
  set a : ℝ := -(T.ψ τ)
  set g : R2 → ℝ := fun x ↦ c * Real.cos (inner ℝ ξ x) with hg
  have hψb : T.basePsi τ = fun x ↦ c * Real.cos (inner ℝ ξ x) * Pr.χ0 (rot a x) := by rfl
  have hloc : ∀ y ∈ Metric.ball (0 : R2) 2, T.basePsi τ =ᶠ[𝓝 y] g := by
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx
    rw [hψb]
    have : Pr.χ0 (rot a x) = 1 := Pr.hχ.one_on_core _ (by
      rw [TowerEstimates.TowerData.siteJets_base_aux_norm_rot]; exact (mem_ball_zero_iff.1 hx).le)
    simp only [this, mul_one, hg]
  have hpd : ∀ i : Fin 2, ∀ y ∈ Metric.ball (0 : R2) 2, pd i (T.basePsi τ) y = pd i g y := by
    intro i y hy; unfold pd; rw [(hloc y hy).fderiv_eq]
  have hpd2 : ∀ i : Fin 2, pd i (pd i (T.basePsi τ)) 0 = pd i (pd i g) 0 := by
    intro i
    have hev : pd i (T.basePsi τ) =ᶠ[𝓝 (0 : R2)] pd i g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))] with y hy
      exact hpd i y hy
    change fderiv ℝ (pd i (T.basePsi τ)) 0 (e i) = fderiv ℝ (pd i g) 0 (e i)
    rw [hev.fderiv_eq]
  have hu : T.uL 0 τ = perpGrad (T.basePsi τ) := funext fun x ↦ hT.base.u0 τ hτ x
  have hnormξ : ‖ξ‖ ^ 2 = T.base.N0 ^ 2 := by
    have hf : ‖frameE2 (T.ψ τ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [frameE2, Real.norm_eq_abs, sq_abs]
      simp [e, Real.sin_sq_add_cos_sq]
    have : ξ = T.base.N0 • frameE2 (T.ψ τ) := by rfl
    rw [this, norm_smul, Real.norm_eq_abs, hf, mul_one, sq_abs]
  have hsq : ξ 0 ^ 2 + ξ 1 ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hT.base.om0 τ hτ 0, hu, parked_node_vorticity_aux_curl_perpGrad, hpd2 0, hpd2 1,
    parked_node_vorticity_aux_cos2, parked_node_vorticity_aux_cos2]
  simp only [TowerData.Omega, ite_true]
  calc -(c * ξ 0 ^ 2) + -(c * ξ 1 ^ 2) = -c * (ξ 0 ^ 2 + ξ 1 ^ 2) := by ring
    _ = T.Om0 τ := by rw [hsq, hnormξ, hc]; field_simp

/-- After parking, each layer's vorticity at the origin is `Omega m` up to
`2 (|Omega m| N^(-β) + sqrt (κ Aflat4) N^(-β/2))`. -/
theorem parked_node_vorticity (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNshear : ∀ β : ℝ, 0 < β → NthrShear Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ m : ℕ, ∀ τ ∈ Ico 0 T.Tstar, T.t m ≤ τ →
      |T.omL m τ 0 - T.Omega m τ| ≤
        2 * (|T.Omega m τ| * T.N m ^ (-(T.P m).β) + Real.sqrt (κ * T.Aflat4 m) *
          T.N m ^ (-((T.P m).β / 2))) := by
  have hP := Lit.potential_theory_R2
  intro m τ hτ htm
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    rw [parked_node_vorticity_aux_base NStar Cg T hT τ hτ.1, sub_self, abs_zero]
    have hN0 : 0 ≤ T.N 0 := by
      unfold TowerData.N; simp only [ite_true]
      have h1 := hT.base.N0_ge
      have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
      rw [h2] at h1; linarith [Real.sqrt_nonneg (1e5 : ℝ)]
    have : 0 ≤ |T.Omega 0 τ| * T.N 0 ^ (-(T.P 0).β) + Real.sqrt (κ * T.Aflat4 0) * T.N 0 ^
        (-((T.P 0).β / 2)) :=
      add_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hN0 _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN0 _))
    linarith
  have hm0 : m ≠ 0 := by omega
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have htin : T.tIn m ≤ τ := le_trans (hmono (show m - 1 ≤ m by omega)) htm
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, τ < T.t k₀ := by
    have := hτ.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  set k' := max k₀ m
  have hk1 : 1 ≤ k' := le_trans hm (le_max_right _ _)
  have htk' : τ ≤ T.t (k' + 1) := le_trans hk₀.le (hmono (by omega))
  obtain ⟨hD, hrun⟩ := hT.run k' hk1
  have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
    hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
  obtain ⟨tv, hSO⟩ := hT.sizes (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega) R hKin
  have hera : τ ∈ Icc (T.bg m (T.t (k' + 1))).tIn (T.bg m (T.t (k' + 1))).τ := ⟨htin, htk'⟩
  have hreal := hrun.realised m hm (by omega) R hKin τ ⟨htin, htk'⟩
  obtain ⟨hramp, hwh, hxi, hnu⟩ :=
    parked_node_vorticity_aux_ident T m hm (T.t (k' + 1)) R hKin τ ⟨htin, htk'⟩
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hNpos : 0 < (T.P m).N := Real.exp_pos _
  have hramp1 : T.ramp m τ = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := (theta_bounded_red_aux NStar Cg T hT m hm).ramp_end m hm le_rfl
    have hNprev : 0 < T.N (m - 1) := by
      unfold TowerData.N
      split
      · have h1 := hT.base.N0_ge
        have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
        rw [h2] at h1
        have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
        linarith
      · exact Real.exp_pos _
    have hdt : (T.N (m - 1))⁻¹ ≤ τ - T.tIn m := by linarith
    calc (1 : ℝ) = T.N (m - 1) * (T.N (m - 1))⁻¹ := by field_simp
      _ ≤ T.N (m - 1) * (τ - T.tIn m) := mul_le_mul_of_nonneg_left hdt hNprev.le
  set ζ := omegaLayer Pr (T.P m) R (T.N (m - 1)) τ
  have hωeq : T.omL m τ 0 = ζ 0 := (hreal 0).2.1
  have hueq : T.uL m τ = biotSavart ζ := funext fun y ↦ (hreal y).2.2
  have hthr : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
    rw [← hN]; exact (hNuni _ (T.P m).β_pos).trans (hT.thresholds m hm)
  have hcut :=
    (Layer.nthrUniform_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthr R K
        (T.N (m - 1)) hG hS4 hAmp).2.2.1
  have hsm : ContDiff ℝ ∞ ζ := by
    have hcomp : ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ if (T.bg m (T.t (k' + 1))).tIn ≤ z.1 then
        omegaLayer Pr (T.P m) R (T.N (m - 1)) z.1 z.2 else 0) ∘ fun y : R2 ↦ (τ, y)) univ :=
      hcut.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦
            ⟨show τ ≤ T.t (k' + 1) from htk', mem_univ _⟩)
    have h2 : ContDiffOn ℝ ∞ ζ univ := hcomp.congr fun y _ ↦ by grind
    exact contDiffOn_univ.1 h2
  obtain ⟨Rχ, hRχ⟩ : ∃ r, tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) r :=
    (Pr.hχc.compact : IsCompact (tsupport Pr.χc)).isBounded.subset_closedBall 0
  have hcs : HasCompactSupport ζ := by
    refine (isCompact_closedBall (0 : R2)
        (max ((T.P m).gammaStar * (T.P m).ell) Rχ)).of_isClosed_subset
      (isClosed_tsupport _) ((hSO.supp_om τ hera).trans ?_)
    intro x hx
    rcases hx with h | h
    · exact Metric.closedBall_subset_closedBall (le_max_left _ _) h
    · exact Metric.closedBall_subset_closedBall (le_max_right _ _) (hRχ h)
  have hcurl : ζ 0 = curl2 (biotSavart ζ) 0 := (biotSavart_curl hP ζ hsm hcs 0).symm
  obtain ⟨hNPsm, -, -⟩ := hP.newtonian ζ hsm hcs
  set u : R2 → R2 := biotSavart ζ
  have hud : Differentiable ℝ u := by
    have hpd : ∀ i : Fin 2, Differentiable ℝ (pd i (newtonPotential ζ)) := fun i ↦
      ((hNPsm.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).differentiable
        (by simp)
    change Differentiable ℝ (perpGrad (newtonPotential ζ))
    unfold perpGrad
    exact ((hpd 1).neg.smul_const _).add ((hpd 0).smul_const _)
  set M := fderiv ℝ u 0
  have hcoord : ∀ i j : Fin 2, pd i (fun y ↦ (u y) j) 0 = (M (e i)) j := by
    intro i j
    have h :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt.comp 0 (hud 0).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ (u y) j) 0 (e i) = (M (e i)) j
    have hfun : (fun y ↦ (u y) j) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) ∘ u := rfl
    rw [hfun, h]; rfl
  have hcurlM : curl2 u 0 = (M (e 0)) 1 - (M (e 1)) 0 := by
    unfold curl2; rw [hcoord 0 1, hcoord 1 0]
  have hss := hSO.site_shear τ hera
  rw [hxi] at hss
  set Om := R.Omega (T.P m).N (Layer.ramp Pr (T.bg m (T.t (k' + 1))) (T.N (m - 1)))
      (T.P m).thetaSeed τ with hOm
  have hTO : T.Omega m τ = -Om := by
    rw [hOm]; simp only [RecipeKin.Omega, TowerData.Omega, ite_eq_right hm0, TowerData.sgnAmp,
        hramp, hramp1, hwh, hnu]; ring
  have hξne : T.xi m τ ≠ 0 := by
    rw [← hxi]
    unfold RecipeKin.xi
    have hst := (hS4.stretch τ hera).1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    intro h0
    rw [smul_eq_zero] at h0
    rcases h0 with h | h
    · exact hNpos.ne' h
    · rw [h, norm_zero] at hst; linarith
  set Aerr := M + Om • shearCLM (T.xi m τ) with hAerr
  have huM : fderiv ℝ (uLayer Pr (T.P m) R (T.N (m - 1)) τ) 0 = M := rfl
  rw [huM] at hss
  have hthrS : NthrShear Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
    rw [← hN]; exact (hNshear _ (T.P m).β_pos).trans (hT.thresholds m hm)
  have habs := nthrShear_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthrS
  have hσ : (T.bg m (T.t (k' + 1))).sigma κ = Real.sqrt (κ * T.Aflat4 m) := by
    unfold Background.sigma; rw [parked_node_vorticity_aux_aflat T m _ (htin.trans htk')]
  have herr : ‖Aerr‖ ≤ |T.Omega m τ| * (T.P m).N ^ (-(T.P m).β) +
      Real.sqrt (κ * T.Aflat4 m) * (T.P m).N ^ (-((T.P m).β / 2)) := by
    have hTOabs : |T.Omega m τ| = |Om| := by rw [hTO, abs_neg]
    have hmul := mul_le_mul_of_nonneg_left habs (abs_nonneg (T.Omega m τ))
    calc ‖Aerr‖ ≤ Tower.CshOf Pr (T.P m).β (Cg (T.P m).β) * Real.log (T.P m).N ^
          Tower.CshOf Pr (T.P m).β
          (Cg (T.P m).β) *
            |Om| * ((T.P m).N ^ (-1 + 2 * (T.P m).β) + (T.P m).N ^ (-(4 * (T.P m).β))) +
            (T.bg m (T.t (k' + 1))).sigma κ * (T.P m).N ^ (-((T.P m).β / 2)) := hss
      _ = |T.Omega m τ| * (Tower.CshOf Pr (T.P m).β (Cg (T.P m).β) *
              Real.log (T.P m).N ^ Tower.CshOf Pr (T.P m).β (Cg (T.P m).β) *
              ((T.P m).N ^ (-1 + 2 * (T.P m).β) + (T.P m).N ^ (-(4 * (T.P m).β)))) +
            Real.sqrt (κ * T.Aflat4 m) * (T.P m).N ^ (-((T.P m).β / 2)) := by rw [hTOabs, hσ]; ring
      _ ≤ _ := add_le_add hmul le_rfl
  have hM' : M = Aerr - Om • shearCLM (T.xi m τ) := by rw [hAerr]; abel
  have hc : (M (e 0)) 1 - (M (e 1)) 0 = ((Aerr (e 0)) 1 - (Aerr (e 1)) 0) - Om := by
    have hsh := parked_node_vorticity_aux_cpart_shear (T.xi m τ) hξne
    rw [hM']
    simp only [sub_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    calc (Aerr (e 0)) 1 - Om * (shearCLM (T.xi m τ) (e 0)) 1 - ((Aerr (e 1)) 0 -
        Om * (shearCLM (T.xi m τ) (e 1)) 0)
        = ((Aerr (e 0)) 1 - (Aerr (e 1)) 0) -
          Om * ((shearCLM (T.xi m τ) (e 0)) 1 - (shearCLM (T.xi m τ) (e 1)) 0) := by
          linarith
      _ = ((Aerr (e 0)) 1 - (Aerr (e 1)) 0) - Om := by rw [hsh, mul_one]
  have hfinal : T.omL m τ 0 - T.Omega m τ = (Aerr (e 0)) 1 - (Aerr (e 1)) 0 := by linarith
  rw [hfinal, hN]
  exact (parked_node_vorticity_aux_cpart_le Aerr).trans (by linarith [herr])

/-- `κ Aflat4 m ≤ gauge^2` and `gauge ≥ 1` for every built layer. -/
theorem node_vorticity_lower_aux_gauge (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (m : ℕ) (hm : 1 ≤ m) :
    0 < κ ∧ 0 ≤ Cg (T.P m).β ∧ κ * T.Aflat4 m ≤ (T.P m).gauge (Cg (T.P m).β) ^ 2 ∧
      1 ≤ (T.P m).gauge (Cg (T.P m).β) := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hI : T.t m ∈ T.I m := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, _, _, K, _, hG, -⟩, -⟩ := hT.older m hm (T.t m) hI m hm le_rfl
  have hκ := hG.kappa
  have hNprev := hG.Nprev
  have hA := hG.Aflat
  have hg1 : 1 ≤ (T.P m).gauge (Cg (T.P m).β) := hNprev.1.trans hNprev.2
  have hτ : T.tIn m ≤ T.t m := hmono (show m - 1 ≤ m by omega)
  have haf : (T.bg m (T.t m)).Aflat = T.Aflat4 m := by
    simp only [TowerData.Aflat4, TowerData.Glt, TowerData.bg, Background.Aflat, Background.G,
        min_eq_left hτ, min_self]
  refine ⟨hκ.1, ?_, ?_, hg1⟩
  · by_contra hC
    push Not at hC
    have hlog : 1 < Real.log (T.P m).N := by
      have h := SolutionConstruction.theta_bounded_logN_aux NStar Cg T hT m hm
      have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
      rw [hN] at h
      have h2 : (1 : ℝ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
      linarith
    have := Real.rpow_lt_one_of_one_lt_of_neg hlog hC
    unfold LayerParams.gauge at hg1
    linarith
  · rw [← haf]
    calc κ * (T.bg m (T.t m)).Aflat ≤ (T.P m).gauge (Cg (T.P m).β) * (T.P m).gauge (Cg (T.P m).β) :=
          mul_le_mul hκ.2.1 hA.2 (by linarith [hA.1]) (by linarith)
      _ = (T.P m).gauge (Cg (T.P m).β) ^ 2 := by ring

/-- `N^(-β) ≤ 0.013` and `sqrt (κ Aflat4) N^(-β/2) ≤ 0.0064` for every built layer. -/
theorem node_vorticity_lower_aux_small (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) :
    T.N m ^ (-(T.P m).β) ≤ 0.013 ∧
    Real.sqrt (κ * T.Aflat4 m) * T.N m ^ (-((T.P m).β / 2)) ≤ 0.0064 := by
  obtain ⟨_, hC, hκA, hg1⟩ := node_vorticity_lower_aux_gauge NStar Cg T hT m hm
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  have hthr : Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T.P m).β ≤ (T.P m).N := by
    rw [← hN]; exact (hNdom _ (T.P m).β_pos).trans (hT.thresholds m hm)
  obtain ⟨-, habs⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T.P m).β (T.P m).N
      (T.P m).β_pos hC hthr
  have hNpos : 0 < (T.P m).N := Real.exp_pos _
  rw [hN]
  have hgp : Tower.gaugeP (Cg (T.P m).β) (T.P m).N = (T.P m).gauge (Cg (T.P m).β) := rfl
  constructor
  · have h8 := habs.abs8; linarith
  · have h12 := habs.abs12
    rw [hgp] at h12
    have hsq : Real.sqrt (κ * T.Aflat4 m) ≤ (T.P m).gauge (Cg (T.P m).β) := by
      rw [Real.sqrt_le_left (by linarith)]; exact hκA
    have hNβ : 0 ≤ (T.P m).N ^ (-((T.P m).β / 2)) := Real.rpow_nonneg hNpos.le _
    have h7 : (2.645 : ℝ) ≤ Real.sqrt 7 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    set X := (T.P m).gauge (Cg (T.P m).β) * (T.P m).N ^ (-((T.P m).β / 2))
    have hP0 : 0 ≤ X := mul_nonneg (by linarith) hNβ
    have h3 : 3 * 2.645 * X ≤ 3 * Real.sqrt 7 * X := by nlinarith
    calc Real.sqrt (κ * T.Aflat4 m) * (T.P m).N ^ (-((T.P m).β / 2))
        ≤ X := mul_le_mul_of_nonneg_right hsq hNβ
      _ ≤ 0.0064 := by linarith

/-- The rates separate, `sigmaFlat (m + 1) ≥ 1e5 sigmaFlat m`, starting from
`sigmaFlat 0 = sqrt 1e5`. -/
theorem node_vorticity_lower_aux_sigma (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    (∀ m, 1e5 * T.sigmaFlat m ≤ T.sigmaFlat (m + 1)) ∧ T.sigmaFlat 0 = Real.sqrt 1e5 ∧
      (∀ m, 0 < T.sigmaFlat m) := by
  obtain ⟨hκ, -, -, -⟩ := node_vorticity_lower_aux_gauge NStar Cg T hT 1 le_rfl
  have hApos : ∀ n, 0 < T.Aflat n := fun n ↦
    (theta_bounded_red_aux NStar Cg T hT (n + 1) (by omega)).Aflat_pos n (by omega)
  have hstep : ∀ n, 1e10 * T.Aflat n ≤ T.Aflat (n + 1) := by
    intro n
    have hρ := (theta_bounded_red_aux NStar Cg T hT (n + 1) (by omega)).S7_rho (n + 1)
        (by omega) le_rfl
    unfold TowerData.rho at hρ
    rw [Nat.add_sub_cancel, le_div_iff₀ (hApos n)] at hρ
    linarith
  refine ⟨fun m ↦ ?_, ?_, fun m ↦ Real.sqrt_pos.2 (mul_pos hκ (hApos m))⟩
  · unfold TowerData.sigmaFlat
    have h1 : (1e5 : ℝ) = Real.sqrt 1e10 := by
      symm
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      norm_num
    rw [h1, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [hstep m, hκ])
  · unfold TowerData.sigmaFlat TowerData.Aflat TowerData.Agrad
    have hΘ : T.Theta 0 (T.t 0) = T.base.Theta0 := by unfold TowerData.Theta; simp
    have hξ : ‖T.xi 0 (T.t 0)‖ = |T.base.N0| := by
      have hf : ‖frameE2 (T.ψ (T.t 0))‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [frameE2, Real.norm_eq_abs, sq_abs]
        simp [e, Real.sin_sq_add_cos_sq]
      simp only [TowerData.xi, TowerData.xiN, TowerData.N, ite_true, norm_smul,
          Real.norm_eq_abs, hf, mul_one]
    have hN0pos : 0 < T.base.N0 := by
      have h1 := hT.base.N0_ge
      have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
      rw [h2] at h1
      have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
      linarith
    rw [hΘ, hξ, BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hN0pos,
        div_mul_cancel₀ _ hN0pos.ne']
    have hA0 : 0 < T.base.A0 := by
      have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
      by_contra h; push Not at h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le h]
    rw [abs_of_pos hA0, hT.base.normalisation]

/-- The older rates sum to at most `2e-5 sigmaFlat j`, and `sigmaFlat j ≥ 316 (j + 1)`. -/
theorem node_vorticity_lower_aux_sigma_sum (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (j : ℕ) : ∑ m ∈ Finset.range j, T.sigmaFlat m ≤ 2e-5 * T.sigmaFlat j ∧ 316 * ((j : ℝ) + 1) ≤
      T.sigmaFlat j := by
  obtain ⟨hstep, h0, hpos⟩ := node_vorticity_lower_aux_sigma NStar Cg T hT
  have hs0 : (316 : ℝ) ≤ T.sigmaFlat 0 := by
    rw [h0, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  constructor
  · induction j with
    | zero => rw [Finset.sum_range_zero]; exact mul_nonneg (by norm_num) (hpos 0).le
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have := hstep j
      nlinarith [hpos j, hpos (j + 1)]
  · induction j with
    | zero => simpa using hs0
    | succ j ih =>
      have := hstep j
      push_cast
      nlinarith [hpos j]

/-- At `t (j + 2)` the newest layer is parked, its parent has vorticity at least
`2.1 sigmaFlat (j + 1)`, and the base vorticity is at most `3.3 sigmaFlat 0`. -/
theorem node_vorticity_lower_aux_shears (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (j : ℕ) : T.Omega (j + 2) (T.t (j + 2)) = 0 ∧ 2.1 * T.sigmaFlat (j + 1) ≤
      T.Omega (j + 1) (T.t (j + 2)) ∧
      |T.Omega 0 (T.t (j + 2))| ≤ 3.3 * T.sigmaFlat 0 := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hκ, -, -, -⟩ := node_vorticity_lower_aux_gauge NStar Cg T hT 1 le_rfl
  obtain ⟨-, h0, hpos⟩ := node_vorticity_lower_aux_sigma NStar Cg T hT
  refine ⟨?_, ?_, ?_⟩
  · have hp := (hT.parks (j + 1) (by omega)).1
    unfold TowerData.Omega
    rw [ite_eq_right (by omega), hp]; ring
  · have hI : T.t (j + 2) ∈ T.I (j + 2) := ⟨le_rfl, hmono (by omega)⟩
    have hW := hT.windows (j + 2) (by omega) (T.t (j + 2)) hI (j + 1) (by omega)
    have hu : T.t (j + 2) ∈ Icc (T.tIn (j + 1)) (T.t (j + 2)) :=
      ⟨hmono (show j + 1 - 1 ≤ j + 2 by omega), le_rfl⟩
    have hclock := hW.clock (T.t (j + 2)) hu (le_of_eq (by ring_nf))
    have hgrad := hW.grad (T.t (j + 2)) hu (hmono (by omega))
    have hApos : 0 < T.Aflat (j + 1) :=
      (theta_bounded_red_aux NStar Cg T hT (j + 2) (by omega)).Aflat_pos (j + 1) (by omega)
    have hAg : Real.exp (-(1e-6 : ℝ)) * T.Aflat (j + 1) ≤ T.Agrad (j + 1) (T.t (j + 2)) := by
      have := hgrad.1; rwa [le_div_iff₀ hApos] at this
    have hS2pos : 0 < T.sigmaS2 (j + 1) := by
      unfold TowerData.sigmaS2
      exact Real.sqrt_pos.2 (mul_pos hκ (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hApos) hAg))
    have hOm : 2.12 * T.sigmaS2 (j + 1) ≤ T.Omega (j + 1) (T.t (j + 2)) := by
      have := hclock.1
      unfold TowerData.clock at this
      rwa [le_div_iff₀ hS2pos] at this
    have hS2 : 0.999 * T.sigmaFlat (j + 1) ≤ T.sigmaS2 (j + 1) := by
      unfold TowerData.sigmaS2 TowerData.sigmaFlat
      have he : (0.999 : ℝ) ^ 2 ≤ Real.exp (-(1e-6 : ℝ)) := by cega
      have h1 : Real.sqrt (0.999 ^ 2 * (κ * T.Aflat (j + 1))) =
          (0.999 : ℝ) * Real.sqrt (κ * T.Aflat (j + 1)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      rw [← h1]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_pos hκ hApos]
    nlinarith [hpos (j + 1)]
  · have hL := (theta_bounded_red_aux NStar Cg T hT (j + 2) (by omega)).abs_Om0_le (T.t (j + 2))
      ⟨(theta_bounded_red_aux NStar Cg T hT (j + 2) (by omega)).t_zero ▸
        hmono (Nat.zero_le _), le_rfl⟩
    unfold TowerData.Omega
    rw [ite_eq_left rfl, h0, hT.base.normalisation] at *
    simpa using hL

/-- At every parking time `t k` with `k ≥ 2` the vorticity at the origin is at least
`sigmaFlat (k - 1) - |ΔH (0)|`, and `sigmaFlat k → ∞`. -/
theorem node_vorticity_lower (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNshear : ∀ β : ℝ, 0 < β → NthrShear Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    (∀ k, 2 ≤ k → T.sigmaFlat (k - 1) - |lap Pr.H 0| ≤ |curl2 (Designed.vel T (T.t k)) 0|) ∧
    Tendsto T.sigmaFlat atTop atTop := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨_, _, hpos⟩ := node_vorticity_lower_aux_sigma NStar Cg T hT
  refine ⟨fun k hk ↦ ?_, ?_⟩
  swap
  · refine tendsto_atTop_mono (fun j ↦ (node_vorticity_lower_aux_sigma_sum NStar Cg T hT j).2) ?_
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  set τ := T.t (j + 2) with hτdef
  obtain ⟨_, -, hlt, -⟩ := Tstar_le NStar Cg T hT
  have hτI : τ ∈ Ico 0 T.Tstar := by
    refine ⟨?_, hlt (j + 2)⟩
    have := hmono (Nat.zero_le (j + 2))
    rwa [(theta_bounded_red_aux NStar Cg T hT 1 le_rfl).t_zero] at this
  obtain ⟨hvort, hψ⟩ := designed_vorticity_at_parking NStar Cg hNuni T hT (j + 2) (by omega)
  obtain ⟨hΩtop, hΩprev, hΩ0⟩ := node_vorticity_lower_aux_shears NStar Cg T hT j
  obtain ⟨hSumσ, hσbig⟩ := node_vorticity_lower_aux_sigma_sum NStar Cg T hT (j + 1)
  rw [← hτdef] at hvort hψ hΩtop hΩprev hΩ0
  have hnode : ∀ m, 1 ≤ m → m ≤ j + 2 →
      |T.omL m τ 0 - T.Omega m τ| ≤ 0.026 * |T.Omega m τ| + 0.0128 := by
    intro m hm1 hm2
    have h := parked_node_vorticity NStar Cg hNuni hNshear T hT m τ hτI (hmono hm2)
    obtain ⟨hs1, hs2⟩ := node_vorticity_lower_aux_small NStar Cg Kexp hNdom T hT m hm1
    nlinarith [abs_nonneg (T.Omega m τ), mul_le_mul_of_nonneg_left hs1 (abs_nonneg (T.Omega m τ))]
  have hω0 : T.omL 0 τ 0 = T.Omega 0 τ := parked_node_vorticity_aux_base NStar Cg T hT τ hτI.1
  have hΩle : ∀ m, 1 ≤ m → m ≤ j + 2 → |T.Omega m τ| ≤ 3.3 * T.sigmaFlat m := by
    intro m hm1 hm2
    have hI : τ ∈ T.I (j + 2) := ⟨le_rfl, hmono (by omega)⟩
    obtain ⟨hL, -, -, -⟩ := hT.older (j + 2) (by omega) τ hI m hm1 hm2
    exact hL.Omega_le τ ⟨hmono (show m - 1 ≤ j + 2 by omega), le_rfl⟩ (hmono hm2)
  have htop : |T.omL (j + 2) τ 0| ≤ 0.0128 := by
    simpa only [hΩtop, sub_zero, abs_zero, mul_zero, zero_add] using
      hnode (j + 2) (by omega) le_rfl
  have hprev : 2.04 * T.sigmaFlat (j + 1) - 0.0128 ≤ T.omL (j + 1) τ 0 := by
    have hΩpos : 0 ≤ T.Omega (j + 1) τ :=
      (mul_nonneg (by norm_num) (hpos (j + 1)).le).trans hΩprev
    have herror := (abs_le.mp (hnode (j + 1) (by omega) (by omega))).1
    rw [abs_of_nonneg hΩpos] at herror
    linarith only [herror, hΩprev, hpos (j + 1)]
  have holder : ∀ m ≤ j, |T.omL m τ 0| ≤ 3.386 * T.sigmaFlat m + 0.0128 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0' | hm1
    · subst h0'
      rw [hω0]
      nlinarith [hΩ0, hpos 0]
    · have h := hnode m hm1 (by omega)
      have hΩ := hΩle m hm1 (by omega)
      calc |T.omL m τ 0| = |(T.omL m τ 0 - T.Omega m τ) + T.Omega m τ| := by ring_nf
        _ ≤ |T.omL m τ 0 - T.Omega m τ| + |T.Omega m τ| := abs_add_le _ _
        _ ≤ 0.026 * |T.Omega m τ| + 0.0128 + |T.Omega m τ| := by linarith
        _ ≤ 3.386 * T.sigmaFlat m + 0.0128 := by linarith [hpos m]
  have hsumold : |∑ m ∈ Finset.range (j + 1), T.omL m τ 0| ≤ 3.386 * (2e-5 * T.sigmaFlat (j + 1)) +
      0.0128 * ((j : ℝ) + 1) := by
    calc |∑ m ∈ Finset.range (j + 1), T.omL m τ 0| ≤ ∑ m ∈ Finset.range (j + 1), |T.omL m τ 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (j + 1), (3.386 * T.sigmaFlat m + 0.0128) :=
          Finset.sum_le_sum fun m hm ↦ holder m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      _ = 3.386 * ∑ m ∈ Finset.range (j + 1), T.sigmaFlat m + 0.0128 * ((j : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, Finset.mul_sum]; simp; ring
      _ ≤ 3.386 * (2e-5 * T.sigmaFlat (j + 1)) + 0.0128 * ((j : ℝ) + 1) := by nlinarith
  have hsplit : ∑ m ∈ Finset.range (j + 2 + 1), T.omL m τ 0 =
      ∑ m ∈ Finset.range (j + 1), T.omL m τ 0 + T.omL (j + 1) τ 0 + T.omL (j + 2) τ 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hSum : T.sigmaFlat (j + 1) ≤ |∑ m ∈ Finset.range (j + 2 + 1), T.omL m τ 0| := by
    rw [hsplit]
    have hσ : 316 * ((j : ℝ) + 1 + 1) ≤ T.sigmaFlat (j + 1) := by push_cast at hσbig; linarith
    have h1 := (abs_le.mp hsumold).1
    have h2 := (abs_le.mp htop).1
    rw [le_abs]
    left
    nlinarith
  have hlap : |deriv T.ψ τ * lap Pr.H 0| ≤ |lap Pr.H 0| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hψ
  rw [hvort]
  have := abs_add_le (deriv T.ψ τ * lap Pr.H 0 + ∑ m ∈ Finset.range (j + 2 + 1), T.omL m τ 0)
    (-(deriv T.ψ τ * lap Pr.H 0))
  rw [add_neg_cancel_comm, abs_neg] at this
  have hk : (j + 2 - 1 : ℕ) = j + 1 := by omega
  rw [hk]
  linarith

/-- The vorticity readout: for every `M` there are times arbitrarily close to `Tstar` at which the
vorticity of the designed velocity exceeds `M` somewhere. -/
theorem readout_vorticity (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNshear : ∀ β : ℝ, 0 < β → NthrShear Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T.Tstar, ∃ x, |curl2 (Designed.vel T τ) x| ≥ M := by
  intro M
  obtain ⟨hlow, hσ⟩ := node_vorticity_lower NStar Cg Kexp hNdom hNuni hNshear T hT
  obtain ⟨hbdd, -, hlt, -⟩ := Tstar_le NStar Cg T hT
  have hmono : Monotone T.t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((hT.state (b + 1) (by omega)).1.t_mono (show a ≤ b + 1 by omega)
          (show b ≤ b + 1 by omega) h).le
  have htend : Tendsto T.t atTop (𝓝[<] T.Tstar) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun k ↦ hlt k⟩
    exact tendsto_atTop_ciSup hmono hbdd
  have hev : ∀ᶠ k : ℕ in atTop, M ≤ |curl2 (Designed.vel T (T.t k)) 0| := by
    have h1 : ∀ᶠ n : ℕ in atTop, M + |lap Pr.H 0| ≤ T.sigmaFlat n := (tendsto_atTop.1 hσ) _
    have h2 : ∀ᶠ k : ℕ in atTop, M + |lap Pr.H 0| ≤ T.sigmaFlat (k - 1) := by
      rw [Filter.eventually_atTop] at h1 ⊢
      obtain ⟨N, hN⟩ := h1
      exact ⟨N + 1, fun k hk ↦ hN (k - 1) (by omega)⟩
    filter_upwards [h2, Filter.eventually_ge_atTop 2] with k hk hk2
    linarith [hlow k hk2]
  have hfreq : ∃ᶠ τ in 𝓝[<] T.Tstar, M ≤ |curl2 (Designed.vel T τ) 0| :=
    htend.frequently hev.frequently
  exact hfreq.mono fun τ hτ ↦ ⟨0, hτ⟩

end SolutionConstruction
end BoussinesqBlowup
