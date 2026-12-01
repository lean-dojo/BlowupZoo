/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts.History

/-!
# The facts of a partial run at the parking time

At the parking time `t k` the child of a partial run enters with identity propagators and the seed
direction as wave vector, and the parent's wave vector has length in `[3.2, 5.7] / psi0 k` with
growth `exp Λ_k` (`stepFacts_suppliers_aux_b_pointdata`,
`stepFacts_suppliers_aux_xiN_parent_window`). The parking and entry times are ordered, the frame
passes `FrameOK` and every built layer has its recipe records (`stepFacts_suppliers_aux_frameOK`,
`stepFacts_suppliers_aux_b_records`). Along the run the child tilt is bounded through the cross
level and lies in `[3/4, 7]` after the crossing (`stepFacts_suppliers_aux_childC`), the parent's
growth stays bounded below (`stepFacts_suppliers_aux_growth_path`), and the child's tilt and slow
rate stay between their scheduled values (`stepFacts_suppliers_aux_psi0`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The shear `Ω ξ̂ ⊗ ξ̂^⊥` has norm at most `|Ω|`. -/
theorem stepFacts_suppliers_aux_rank1 (Ω : ℝ) (ξ : R2) :
    ‖Ω • ContinuousLinearMap.smulRight (innerSL ℝ (‖ξ‖⁻¹ • ξ)) (perp (‖ξ‖⁻¹ • ξ))‖ ≤ |Ω| := by
  have hu : ‖(‖ξ‖⁻¹ • ξ : R2)‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖ξ‖ 0 with h | h
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  have hp : ‖perp (‖ξ‖⁻¹ • ξ)‖ ≤ 1 := by rw [stepFacts_suppliers_aux_perp_facts.2]; exact hu
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_)
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, one_mul]
  calc ‖inner ℝ (‖ξ‖⁻¹ • ξ) v‖ * ‖perp (‖ξ‖⁻¹ • ξ)‖ ≤ (‖(‖ξ‖⁻¹ • ξ : R2)‖ * ‖v‖) * 1 :=
        mul_le_mul (norm_inner_le_norm _ _) hp (norm_nonneg _) (by positivity)
    _ ≤ ‖v‖ := by nlinarith [norm_nonneg v]

/-- The bound on the background gradient of layer `m` is dominated by the bound for layer `k + 1`.
-/
theorem stepFacts_suppliers_aux_KD_dom {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k m : ℕ) (hm : m ≤ k + 1) :
    1 + ∑ i ∈ Finset.range m, (3.3 + T.epsJ Cε i) * T.sigmaFlat i ≤
      1 + ∑ i ∈ Finset.range (k + 1), (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i := by
  have hσ : ∀ i, 0 ≤ T.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have h1 : ∑ i ∈ Finset.range m, (3.3 + T.epsJ Cε i) * T.sigmaFlat i ≤
      ∑ i ∈ Finset.range m, (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self (T.epsJ Cε i)]) (hσ i)
  have h2 : ∑ i ∈ Finset.range m, (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i ≤
      ∑ i ∈ Finset.range (k + 1), (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun i _ _ ↦ by
      have := abs_nonneg (T.epsJ Cε i); have := hσ i; positivity
  linarith

/-- A well formed background has a velocity differentiable at the origin. -/
theorem stepFacts_suppliers_aux_WF_Udiff (B : Background) (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ,
    DifferentiableAt ℝ (B.U t) 0 := by
  intro t ht
  have hslice : ContDiffOn ℝ ∞ (B.U t) univ :=
    hB.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x (_ : x ∈ (univ : Set R2)) ↦ show (t, x) ∈ Icc _ _ ×ˢ univ from ⟨ht, mem_univ _⟩)
  exact (hslice.differentiableOn (by simp) 0 (mem_univ _)).differentiableAt Filter.univ_mem

/-- The seed direction `e₁' - X e₂'` has length `sqrt (1 + X^2)`. -/
private theorem stepFacts_suppliers_aux_norm_seed (a X : ℝ) : ‖(frameE1 a - X • frameE2 a : R2)‖ =
    Real.sqrt (1 + X ^ 2) := by
  have hseed : (frameE1 a - X • frameE2 a : R2) = (Real.cos a + X * Real.sin a) • e 0 +
      (Real.sin a - X * Real.cos a) • e 1 := by
    simp only [frameE1, frameE2, smul_add, smul_smul]
    module
  rw [hseed, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  simp [e]
  linear_combination (1 + X ^ 2) * Real.cos_sq_add_sin_sq a

/-- The initial phase datum of a background has norm at most `sqrt (1 + Xin^2)` and linear part the
seed direction. -/
theorem stepFacts_suppliers_aux_phaseDatum_facts (B : Background) (M : ℕ) (hM : 1 ≤ M) :
    ‖Layer.phaseDatum B M‖ ≤ Real.sqrt (1 + B.Xin ^ 2) ∧
    Analysis.Poly.linVec (Layer.phaseDatum B M) = B.seedDir ∧
      ‖B.seedDir‖ = Real.sqrt (1 + B.Xin ^ 2) := by
  have hnorm : ‖B.seedDir‖ = Real.sqrt (1 + B.Xin ^ 2) := by
    unfold Background.seedDir Background.e1' Background.e2'
    exact stepFacts_suppliers_aux_norm_seed _ _
  refine ⟨?_, ?_, hnorm⟩
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun ij ↦ ?_
    rw [← hnorm, Real.norm_eq_abs]
    have hc : Layer.phaseDatum B M ij =
        (Analysis.jet M (Analysis.linForm B.seedDir)).coeff ij.1.1 ij.1.2 := by
      unfold Layer.phaseDatum Analysis.Poly.coeff
      rw [dite_eq_left ij.2]
    rw [hc, Analysis.jet_linForm]
    split_ifs
    · exact abs_apply_le_norm _ 0
    · exact abs_apply_le_norm _ 1
    · rw [abs_zero]; exact norm_nonneg _
  · rw [TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
    exact Evolution.Tower.initial_partialRun_aux_seed B M hM

/-- Along a partial run with its records, the child tilt is bounded in terms of the cross level, and
after the crossing it lies in `[3/4, 7]`. -/
theorem stepFacts_suppliers_aux_childC {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hSR : T.StateRed k)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) {pLo pHi : ℝ}
    (hpLo : 0 < pLo)
    (hpHi : pHi ≤ 1 / 100) (hψpos : 0 < T'.psi0 (k + 1))
    (hpbox : T'.manStart (k + 1) ≤ t₁ → pLo ≤ T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ pHi) :
    (∀ s ∈ Icc (T.t k) t₁, 0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) ∧
      |inner ℝ (T'.xiN (k + 1) s) (T'.xiN k s)| ≤
          max 1 (7 / pLo) * inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s)) ∧
    (∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.ofSlow k sv ≤ t₁ →
      ∀ s ∈ Icc (T'.ofSlow k sv) t₁, 3 / 4 ≤ T'.childC k s ∧ T'.childC k s ≤ 7) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  obtain ⟨hA, -, -, -, htkm, -, hwin, -⟩ := id hrun
  have hX : TowerData.entryXOf (k + 1) = 1 := by
    unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hratio : ∀ s, inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) ≠ 0 →
      inner ℝ (T'.xiN (k + 1) s) (T'.xiN k s) =
        T'.childC k s / T'.psi0 (k + 1) * inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) := by
    intro s hne
    have hw : T'.xiN k s ≠ 0 := by intro h0; apply hne; rw [h0, inner_zero_right]
    unfold TowerData.childC
    rw [inner_smul_right, inner_smul_right]
    field_simp
  have hCbd : ∀ s ∈ Icc (T.t k) t₁, |T'.childC k s| ≤ max 1 (7 / pLo) * T'.psi0 (k + 1) := by
    intro s hs
    obtain ⟨-, hdrive, -⟩ := hrec s hs
    obtain ⟨-, -, -, -, hcap, -, hlow, -⟩ := hdrive
    rcases lt_or_ge s (T'.manStart (k + 1)) with hlt | hge
    · have hlo : -(T'.psi0 (k + 1)) ≤ T'.childC k s := by grind
      have hhi : T'.childC k s < T'.psi0 (k + 1) := by grind
      rw [abs_le]
      constructor <;> nlinarith [le_max_left 1 (7 / pLo), hψpos]
    · have hhi := hcap hge
      have hlo : -1 ≤ T'.childC k s := (hlow s ⟨hs.1, le_rfl⟩).2 hge
      obtain ⟨hpl, -⟩ := hpbox (hge.trans hs.2)
      have h7 : (7 : ℝ) ≤ 7 / pLo * T'.psi0 (k + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpLo]; nlinarith
      rw [abs_le]
      constructor <;> nlinarith [le_max_right 1 (7 / pLo), hψpos]
  refine ⟨fun s hs ↦ ?_, fun sv hsv _ s hs ↦ ?_⟩
  · obtain ⟨-, hdrive, -⟩ := hrec s hs
    have hlev : 0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) := hdrive.2.2.2.1
    refine ⟨hlev, ?_⟩
    rw [hratio s hlev.ne', abs_mul, abs_of_pos hlev]
    refine mul_le_mul_of_nonneg_right ?_ hlev.le
    rw [abs_div, abs_of_pos hψpos, div_le_iff₀ hψpos]
    exact hCbd s hs
  · have hϖ0 : 0 ≤ T'.varpiS k := by
      unfold TowerData.varpiS; exact mul_nonneg hψpos.le (Real.sqrt_nonneg _)
    have hofs : T'.manStart (k + 1) ≤ T'.ofSlow k sv := by
      unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ0)
    have hman : T'.manStart (k + 1) ≤ s := hofs.trans hs.1
    have hst : s ∈ Icc (T.t k) t₁ := ⟨(htkm.le.trans hman), hs.2⟩
    obtain ⟨_, hdrive, -⟩ := hrec s hst
    obtain ⟨-, -, hfloor, -, hcap, -⟩ := hdrive
    have hmst : T'.manStart (k + 1) ∈ Icc (T.t k) t₁ := ⟨htkm.le, hman.trans hs.2⟩
    obtain ⟨hcondm, -⟩ := hrec _ hmst
    have hAw := (hcondm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨htkm.le, le_rfl⟩).1
    have hAflat' : T'.Aflat k = T.Aflat k :=
      (stepFacts_suppliers_aux_agree T T' k hk hA hSR).2.2.2.2.1
    have hApos : 0 < T'.Agrad k (T'.manStart (k + 1)) := by
      rw [hAflat', le_div_iff₀ (hSR.Aflat_pos k le_rfl)] at hAw
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hSR.Aflat_pos k le_rfl)) hAw
    have hϖ : 0 < T'.varpiS k := by
      unfold TowerData.varpiS; exact mul_pos hψpos (Real.sqrt_pos.2 (mul_pos hκ hApos))
    have hslow : sv ≤ T'.slow k s := by
      have h1 : T'.slow k s = T'.varpiS k * (s - T'.manStart (k + 1)) := rfl
      have h2 : T'.manStart (k + 1) + sv / T'.varpiS k ≤ s := hs.1
      rw [h1]
      have h3 : sv / T'.varpiS k ≤ s - T'.manStart (k + 1) := by linarith
      rwa [div_le_iff₀' hϖ] at h3
    have hfl := hfloor hman ⟨sv, ⟨hsv.1.le, hslow⟩, hsv.2.2⟩
    obtain ⟨_, hph⟩ := hpbox (hman.trans hs.2)
    exact ⟨(stepFacts_suppliers_aux_tan _ hψpos (hph.trans hpHi)).trans hfl, hcap hman⟩

/-- The rotation of the plane by a fixed angle is smooth. -/
theorem stepFacts_suppliers_aux_rot_contDiff (a : ℝ) : ContDiff ℝ ∞ (rot a) := by
  have h0 : ContDiff ℝ ∞ (fun x : R2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : R2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  unfold rot
  exact (((contDiff_const.mul h0).sub (contDiff_const.mul h1)).smul contDiff_const).add
    (((contDiff_const.mul h0).add (contDiff_const.mul h1)).smul contDiff_const)

/-- The base layer's velocity and vorticity are smooth at every time. -/
theorem stepFacts_suppliers_aux_base_smooth {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (hB' : T'.BaseOK) :
    ∀ s, 0 ≤ s → ContDiff ℝ ∞ (T'.uL 0 s) ∧ ContDiff ℝ ∞ (T'.omL 0 s) := by
  intro s hs
  have hψb : ContDiff ℝ ∞ (T'.basePsi s) := by
    have h1 : ContDiff ℝ ∞ fun x : R2 ↦ Real.cos (inner ℝ (T'.xi 0 s) x) :=
      Real.contDiff_cos.comp (innerSL ℝ (T'.xi 0 s)).contDiff
    have h2 : ContDiff ℝ ∞ fun x : R2 ↦ Pr.χ0 (rot (-(T'.ψ s)) x) :=
      Pr.hχ.smooth.comp (stepFacts_suppliers_aux_rot_contDiff _)
    have hfun : T'.basePsi s = fun x ↦
        -(T'.Om0 s / T'.base.N0 ^ 2) * Real.cos (inner ℝ (T'.xi 0 s) x) *
        Pr.χ0 (rot (-(T'.ψ s)) x) := rfl
    rw [hfun]
    exact (contDiff_const.mul h1).mul h2
  have hpd : ∀ {g : R2 → ℝ}, ContDiff ℝ ∞ g → ∀ i : Fin 2, ContDiff ℝ ∞ (pd i g) := fun hg i ↦
    (hg.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hu : T'.uL 0 s = perpGrad (T'.basePsi s) := funext fun x ↦ hB'.u0 s hs x
  have huC : ContDiff ℝ ∞ (T'.uL 0 s) := by
    rw [hu]; unfold perpGrad
    exact ((hpd hψb 1).neg.smul contDiff_const).add ((hpd hψb 0).smul contDiff_const)
  have hom : T'.omL 0 s = curl2 (T'.uL 0 s) := funext fun x ↦ hB'.om0 s hs x
  refine ⟨huC, ?_⟩
  rw [hom]; unfold curl2
  have hc : ∀ q : Fin 2, ContDiff ℝ ∞ (fun y ↦ T'.uL 0 s y q) := fun q ↦ contDiff_euclidean.1 huC q
  exact (hpd (hc 1) 0).sub (hpd (hc 0) 1)

/-- The history of a run lies in the half region when every block of every layer satisfies the half
bounds. -/
theorem stepFacts_suppliers_aux_halfRegion_of_data {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (βnext Te t₁ R c : ℝ) (r₀ : Fin (k + 1) → ℝ) (hA : T.AgreesUpTo T' k)
    (hβ : (T'.P (k + 1)).β = βnext)
    (hins : ∀ m, m ≤ k + 1 → T.tIn m ≤ t₁)
    (hψΩ : ∀ s ∈ Icc 0 t₁, |T'.ψ s| ≤ R / 2 ∧ |T'.Om0 s| ≤ R / 2)
    (hkinB : ∀ i : Fin (k + 1), ∃ Rw : RecipeKin κ (T'.P (i.val + 1)).M (T'.bg (i.val + 1) t₁),
      T'.IsKinOn (i.val + 1) t₁ Rw ∧
      ∀ t ∈ Icc (T'.tIn (i.val + 1)) t₁,
        ‖Rw.Xt t‖ ≤ R / 2 ∧
        (IsUnit (Rw.Phi t (T'.tIn (i.val + 1))) ∧ ‖Rw.Phi t (T'.tIn (i.val + 1))‖ ≤
          Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i / 2 ∧
          ‖Ring.inverse (Rw.Phi t (T'.tIn (i.val + 1)))‖ ≤
            Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i / 2) ∧
        (IsUnit (Rw.Rhat t (T'.tIn (i.val + 1))) ∧ ‖Rw.Rhat t (T'.tIn (i.val + 1))‖ ≤ R / 2 ∧
          ‖Ring.inverse (Rw.Rhat t (T'.tIn (i.val + 1)))‖ ≤ R / 2) ∧
        (i.val + 1 ≤ k → ∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Rw.X t) x) ∧
        2 * c ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖) :
    ∀ s ∈ Icc 0 t₁, Evolution.Tower.historyOf T T' k βnext Te s ∈
      RegionHalf (Evolution.Tower.frameOf T k βnext Te) R c r₀ := by
  intro s hs
  refine ⟨(hψΩ s hs).1, (hψΩ s hs).2, fun i ↦ ?_⟩
  have hi : i.val < k + 1 := i.isLt
  have htIn : T'.tIn (i.val + 1) = T.tIn (i.val + 1) := by
    unfold TowerData.tIn; exact (hA.times _ (by omega)).1
  have hM : (T'.P (i.val + 1)).M = (Evolution.Tower.Pnorm T k βnext (i.val + 1)).M := by
    by_cases hik : i.val + 1 ≤ k
    · unfold Evolution.Tower.Pnorm; rw [ite_eq_left hik, (hA.params _ hik).1]
    · have hik' : i.val = k := by omega
      unfold Evolution.Tower.Pnorm; rw [ite_eq_right hik]
      have hb : 0 < βnext ∧ βnext ≤ 1 / 80 := by
        rw [← hβ]; exact ⟨(T'.P (k + 1)).β_pos, (T'.P (k + 1)).β_le⟩
      have hpb : (Evolution.Tower.pNorm βnext).β = (T'.P (i.val + 1)).β := by
        unfold Evolution.Tower.pNorm; rw [dite_eq_left hb, hik', hβ]
      unfold LayerParams.M; rw [hpb]
  set t : ℝ := max s (T.tIn (i.val + 1))
  have ht : t ∈ Icc (T'.tIn (i.val + 1)) t₁ := by grind
  obtain ⟨Rw, hK, hB⟩ := hkinB i
  obtain ⟨hXt, ⟨hPu, hPb, hPi⟩, ⟨hRu, hRb, hRi⟩, hgs, hlv⟩ := hB t ht
  obtain ⟨hXe, -, hPhie, hRhate⟩ := records_layer_kin_tower T' (i.val + 1) t₁ Rw hK t ht
  have hjet : ∀ (M : ℕ) (_ : (T'.P (i.val + 1)).M = M),
      ‖Analysis.jet M (T'.X (i.val + 1) t)‖ ≤ R / 2 ∧
      (i.val + 1 ≤ k → ∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤
        gradSq (Analysis.Poly.eval (Analysis.jet M (T'.X (i.val + 1) t))) x) ∧
      2 * c ≤ ‖Analysis.Poly.linVec (Analysis.jet M (T'.X (i.val + 1) t))‖ := by
    intro M hMM
    subst hMM
    have hXfun : T'.X (i.val + 1) t = Analysis.Poly.eval (Rw.Xt t) := funext hXe
    rw [hXfun, Analysis.D3_1_jet_eval]
    exact ⟨hXt, fun hik x hx ↦ hgs hik x hx, hlv⟩
  obtain ⟨j1, j2, j3⟩ := hjet _ hM
  change ‖Analysis.jet (Evolution.Tower.Pnorm T k βnext (i.val + 1)).M
      (T'.X (i.val + 1) t)‖ ≤ R / 2 ∧
    IsUnit (T'.Phi (i.val + 1) t (T.tIn (i.val + 1))) ∧
    ‖T'.Phi (i.val + 1) t (T.tIn (i.val + 1))‖ ≤
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i / 2 ∧
    ‖Ring.inverse (T'.Phi (i.val + 1) t (T.tIn (i.val + 1)))‖ ≤
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i / 2 ∧
    IsUnit (T'.Rhat (i.val + 1) t (T.tIn (i.val + 1))) ∧
      ‖T'.Rhat (i.val + 1) t (T.tIn (i.val + 1))‖ ≤ R / 2 ∧
    ‖Ring.inverse (T'.Rhat (i.val + 1) t (T.tIn (i.val + 1)))‖ ≤ R / 2 ∧
    (i.val + 1 ≤ k → ∀ x ∈ ball (0 : R2) (r₀ i),
      2 * c ≤
        gradSq (Analysis.Poly.eval (Analysis.jet (Evolution.Tower.Pnorm T k βnext (i.val + 1)).M
          (T'.X (i.val + 1) t))) x) ∧
    2 * c ≤ ‖Analysis.Poly.linVec
      (Analysis.jet (Evolution.Tower.Pnorm T k βnext (i.val + 1)).M (T'.X (i.val + 1) t))‖
  rw [← htIn, hPhie, hRhate]
  exact ⟨j1, hPu, hPb, hPi, hRu, hRb, hRi, j2, j3⟩

/-- The child tilt is differentiable with the slope bound of `childC_deriv_bound` in terms of the
background gradient bound `KD`. -/
theorem stepFacts_suppliers_aux_childC_deriv {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (t₁ t : ℝ) (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) t₁)) (hR : T'.IsKinOn (k + 1) t₁ R)
    (R' : RecipeKin κ (T'.P k).M (T'.bg k t₁)) (hR' : T'.IsKinOn k t₁ R')
    (hM : 1 ≤ (T'.P (k + 1)).M) (hM' : 1 ≤ (T'.P k).M)
    (hmono : T'.tIn k ≤ T'.tIn (k + 1)) (ht : T'.tIn (k + 1) < t) (ht₁ : t ≤ t₁)
    (h0 : ∀ s ∈ Icc (T'.tIn (k + 1)) t₁, (T'.bg (k + 1) t₁).U s 0 = 0)
    (h0' : ∀ s ∈ Icc (T'.tIn k) t₁, (T'.bg k t₁).U s 0 = 0)
    (hd : DifferentiableAt ℝ ((T'.bg (k + 1) t₁).U t) 0)
    (hd' : DifferentiableAt ℝ ((T'.bg k t₁).U t) 0)
    (KD : ℝ) (hD : ‖(T'.bg (k + 1) t₁).D t‖ ≤ KD) (hD' : ‖(T'.bg k t₁).D t‖ ≤ KD)
    (lam BC BP : ℝ) (hlam : 0 < lam) (hlev : lam ≤ inner ℝ (perp (T'.xiN (k + 1) t)) (T'.xiN k t))
    (hBC : ‖T'.xiN (k + 1) t‖ ≤ BC) (hBP : ‖T'.xiN k t‖ ≤ BP) (hψ : 0 ≤ T'.psi0 (k + 1)) :
    ∃ C' : ℝ, HasDerivWithinAt (T'.childC k) C' (Iic t) t ∧
      |C'| ≤ T'.psi0 (k + 1) * (KD + KD) * (BC * BP / lam) * (1 + BC * BP / lam) := by
  have hKD : 0 ≤ KD := (norm_nonneg _).trans hD
  have transport :
      ∀ (m : ℕ) (_ : m ≠ 0) (_ : 1 ≤ (T'.P m).M) (Rw : RecipeKin κ (T'.P m).M (T'.bg m t₁))
      (_ : T'.IsKinOn m t₁ Rw) (_ : T'.tIn m < t)
      (_ : ∀ s ∈ Icc (T'.tIn m) t₁, (T'.bg m t₁).U s 0 = 0)
      (_ : DifferentiableAt ℝ ((T'.bg m t₁).U t) 0)
      (_ : ‖(T'.bg m t₁).D t‖ ≤ KD),
      ∃ ξ' : R2, HasDerivWithinAt (T'.xiN m) ξ' (Iic t) t ∧ ‖ξ'‖ ≤ KD * ‖T'.xiN m t‖ := by
    intro m hm0 hMm Rw hRw hat h0w hdw hDw
    have htI : t ∈ Icc (T'.bg m t₁).tIn (T'.bg m t₁).τ := ⟨hat.le, ht₁⟩
    have hL := Analysis.LA6_linVec (T'.P m).M (T'.P m).M hMm hMm (T'.bg m t₁).U
        (Icc (T'.bg m t₁).tIn (T'.bg m t₁).τ)
      h0w Rw.Xt Rw.phase.solves t htI
    rw [linField_jacobianAtZero_eq_neg_adjoint (T'.bg m t₁) t hdw] at hL
    have hxi : ∀ u ∈ Icc (T'.tIn m) t₁, T'.xiN m u = Analysis.Poly.linVec (Rw.Xt u) := by
      intro u hu
      have hX : T'.X m u = Analysis.Poly.eval (Rw.Xt u) := by
        funext x; exact (hRw.X_eq u hu x).symm
      conv_rhs => rw [← Analysis.D3_1_jet_eval (T'.P m).M (Rw.Xt u)]
      rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hMm]
      simp [Tower.TowerData.xiN, hm0, hX]
    have hnhds : Icc (T'.tIn m) t₁ ∈ nhdsWithin t (Iic t) :=
      Filter.mem_of_superset (Icc_mem_nhdsLE hat) (Icc_subset_Icc_right ht₁)
    refine ⟨-(ContinuousLinearMap.adjoint ((T'.bg m t₁).D t) (T'.xiN m t)), ?_, ?_⟩
    · have h : HasDerivWithinAt (T'.xiN m)
          (-(ContinuousLinearMap.adjoint ((T'.bg m t₁).D t) (T'.xiN m t)))
          (Icc (T'.bg m t₁).tIn (T'.bg m t₁).τ) t :=
        (hL.congr (fun u hu ↦ hxi u hu) (hxi t htI)).congr_deriv (by rw [hxi t htI])
      exact h.mono_of_mem_nhdsWithin hnhds
    · rw [norm_neg]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hDw (norm_nonneg _)
  obtain ⟨ξ', hξ, hξ'⟩ := transport (k + 1) (by omega) hM R hR ht h0 hd hD
  obtain ⟨η', hη, hη'⟩ := transport k (by omega) hM' R' hR' (lt_of_le_of_lt hmono ht) h0' hd' hD'
  obtain ⟨C', hC, hb⟩ := childC_deriv_bound (s := Iic t) (T'.psi0 (k + 1)) lam KD KD hξ hη hlev
      hlam hξ' hη' hψ
  have hfun : T'.childC k = fun u ↦ T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) u) (T'.xiN k u) /
      inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u) := by
    funext u
    unfold Tower.TowerData.childC
    rw [real_inner_smul_right, real_inner_smul_right]
    by_cases hz : T'.xiN k u = 0
    · simp [hz]
    · have hc : (‖T'.xiN k u‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hz)
      rw [← mul_assoc, mul_comm (T'.psi0 (k + 1)), mul_assoc, mul_div_mul_left _ _ hc]
  refine ⟨C', by rw [hfun]; exact hC, hb.trans ?_⟩
  have hP0 : 0 ≤ ‖T'.xiN (k + 1) t‖ * ‖T'.xiN k t‖ := by positivity
  have hPQ : ‖T'.xiN (k + 1) t‖ * ‖T'.xiN k t‖ ≤ BC * BP :=
    mul_le_mul hBC hBP (norm_nonneg _) ((norm_nonneg _).trans hBC)
  have h1 : ‖T'.xiN (k + 1) t‖ * ‖T'.xiN k t‖ / lam ≤ BC * BP / lam :=
    div_le_div_of_nonneg_right hPQ hlam.le
  have h2 : 0 ≤ ‖T'.xiN (k + 1) t‖ * ‖T'.xiN k t‖ / lam := div_nonneg hP0 hlam.le
  have h3 : 0 ≤ T'.psi0 (k + 1) * (KD + KD) := mul_nonneg hψ (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) (by linarith) (by linarith)
      (mul_nonneg h3 (h2.trans h1))

/-- The parking times of a tower at stage `k` are nonnegative. -/
theorem stepFacts_suppliers_aux_t_nonneg {κ : ℝ} {Pr : Profiles} {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) :
    ∀ j : ℕ, j ≤ k → 0 ≤ T.t j := by
  intro j hj
  rw [← hSR.t_zero]
  exact stepFacts_suppliers_aux_t_mono hSR 0 j (Nat.zero_le _) hj

/-- The entry times of the frame lie in `[0, Te]`. -/
private theorem stepFacts_suppliers_aux_tIn_mem {κ : ℝ} {Pr : Profiles} {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (βnext Te : ℝ) (hTe : T.t k ≤ Te) :
    ∀ m : ℕ, m ≤ k + 1 → (Evolution.Tower.frameOf T k βnext Te).tIn m ∈ Icc 0 Te := by
  intro m _
  change T.tIn (min m (k + 1)) ∈ Icc 0 Te
  unfold TowerData.tIn
  have h1 : min m (k + 1) - 1 ≤ k := by omega
  exact ⟨stepFacts_suppliers_aux_t_nonneg hSR _ h1,
      (stepFacts_suppliers_aux_t_mono hSR _ k h1 le_rfl).trans hTe⟩

/-- The entry times of the frame increase. -/
private theorem stepFacts_suppliers_aux_tIn_mono {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (βnext Te : ℝ) : ∀ j n : ℕ, j ≤ n → (Evolution.Tower.frameOf T k βnext Te).tIn j ≤
      (Evolution.Tower.frameOf T k βnext Te).tIn n := by
  intro j n hjn
  change T.tIn (min j (k + 1)) ≤ T.tIn (min n (k + 1))
  unfold TowerData.tIn
  exact stepFacts_suppliers_aux_t_mono hSR _ _ (by omega) (by omega)

/-- The parent's ramp is over at its parking time: `N (k - 1) (t k - t (k - 1)) ≥ 1`. -/
theorem stepFacts_suppliers_aux_rampEnded {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (hk : 1 ≤ k) : 1 ≤ T.N (k - 1) * (T.t k - T.t (k - 1)) := by
  have h := hSR.ramp_end k hk le_rfl
  unfold TowerData.tIn at h
  have hN := TowerEstimates.TowerData.amp_ode_aux_N_pos T (k - 1)
  have h2 : (T.N (k - 1))⁻¹ ≤ T.t k - T.t (k - 1) := by linarith
  calc (1 : ℝ) = T.N (k - 1) * (T.N (k - 1))⁻¹ := by field_simp
    _ ≤ T.N (k - 1) * (T.t k - T.t (k - 1)) := mul_le_mul_of_nonneg_left h2 hN.le

/-- The first manoeuvre starts before `t k`. -/
theorem stepFacts_suppliers_aux_manStart1 {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (hk : 1 ≤ k) : T.manStart 1 ≤ T.t k :=
  ((hSR.man_mem 1 le_rfl hk).2).le.trans (stepFacts_suppliers_aux_t_mono hSR 1 k hk le_rfl)

/-- The manoeuvre of a partial run starts after `t k`. -/
theorem stepFacts_suppliers_aux_pr_lt {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ} (h : IsPartialRun T T' k c βnext t₁) :
    T.t k < T'.manStart (k + 1) := h.2.2.2.2.1

/-- A partial run agrees with `T` up to stage `k`. -/
theorem stepFacts_suppliers_aux_pr_agrees {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ} (h : IsPartialRun T T' k c βnext t₁) :
      T.AgreesUpTo T' k := h.1

/-- Positive slow times come after `t k`. -/
theorem stepFacts_suppliers_aux_ofSlow_gt {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (hϖ : 0 ≤ T'.varpiS k) (hms : T.t k < T'.manStart (k + 1)) {sv : ℝ} (hsv : 0 < sv) :
    T.t k < T'.ofSlow k sv := by
  unfold TowerData.ofSlow
  have h1 : 0 ≤ sv / T'.varpiS k := div_nonneg hsv.le hϖ
  linarith

/-- The frame built from a tower at stage `k` passes the checks `FrameOK` of the tower field. -/
theorem stepFacts_suppliers_aux_frameOK {κ : ℝ} {Pr : Profiles} {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (βnext Te : ℝ) (hTe : T.t k ≤ Te) {R γ c : ℝ} (hR : 0 ≤ R)
    (hγ : 1 ≤ γ) (hc : 0 < c)
    {r₀ : Fin (k + 1) → ℝ} (hrad : ∀ i : Fin (k + 1), 0 < r₀ i)
    (hγL1 : ∀ i : Fin (k + 1), 1 ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i)
    (hγLle : ∀ i : Fin (k + 1),
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ) :
    Evolution.Tower.FrameOK (Evolution.Tower.frameOf T k βnext Te) κ Te R γ c r₀ where
  tIn_mem := stepFacts_suppliers_aux_tIn_mem hSR βnext Te hTe
  tIn_mono := stepFacts_suppliers_aux_tIn_mono hSR βnext Te
  κ_pos := hSR.toStateCore.kappa_pos
  R_nonneg := hR
  γ_one := hγ
  c_pos := hc
  radii := hrad
  γL_one := hγL1
  γL_le := hγLle
  N0_pos := T.base.N0_pos

/-- The flat values of a tower at stage `k` are positive. -/
theorem stepFacts_suppliers_aux_Aflat_pos {κ : ℝ} {Pr : Profiles} {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) :
    ∀ i : ℕ, i ≤ k → 0 < T.Aflat i := by
  intro i
  induction i with
  | zero =>
      intro _; rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]; linarith [T.base.A0_ge]
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hρ : (1e10 : ℝ) ≤ T.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
    have hρ' : 0 < T.Aflat (i + 1) / T.Aflat i := lt_of_lt_of_le (by norm_num) hρ
    have := div_pos_iff.1 hρ'
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.2 hprev.le)

/-- The scheduled steering constant of the child is positive. -/
private theorem stepFacts_suppliers_aux_steer_pos {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (hk : 1 ≤ k) : 0 < T.steerSched (k + 1) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  have hA : 0 < T.frakA k := by
    unfold TowerData.frakA; exact mul_pos hκ (stepFacts_suppliers_aux_Aflat_pos hSR k le_rfl)
  have hρ : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk le_rfl)
  unfold TowerData.steerSched Schedule.steerR
  split_ifs with h
  · positivity
  · rw [Nat.add_sub_cancel]; positivity

/-- A partial run has a positive tilt and a nonnegative slow rate. -/
theorem stepFacts_suppliers_aux_psi0_pos {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (hk : 1 ≤ k) {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (hrun : IsPartialRun T T' k c βnext t₁) :
    0 < T'.psi0 (k + 1) ∧ 0 ≤ T'.varpiS k := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  have hst : (T'.P (k + 1)).steer = T.steerSched (k + 1) := hrun.2.2.1
  have hψ : 0 < T'.psi0 (k + 1) := by
    unfold TowerData.psi0 LayerParams.psi0
    rw [hst]
    exact mul_pos (stepFacts_suppliers_aux_steer_pos hSR hk)
        (Real.rpow_pos_of_pos (T'.P (k + 1)).aPrev_pos _)
  refine ⟨hψ, ?_⟩
  unfold TowerData.varpiS
  exact mul_nonneg hψ.le (Real.sqrt_nonneg _)

/-- A partial run has a matching recipe for every layer up to `k + 1`, and its layers are the layers
of those recipes. -/
theorem stepFacts_suppliers_aux_pr_kin {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ} (h : IsPartialRun T T' k c βnext t₁) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧
      ∀ t' ∈ Icc (T'.tIn m) t₁, ∀ x,
        T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.uL m t' x = Layer.uLayer Pr (T'.P m) R (T'.N (m - 1)) t' x :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The child of a partial run enters at `t k`. -/
theorem stepFacts_suppliers_aux_tIn_child {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ} (h : IsPartialRun T T' k c βnext t₁) :
    T'.tIn (k + 1) = T.t k := by
  unfold TowerData.tIn
  rw [Nat.add_sub_cancel]
  exact ((stepFacts_suppliers_aux_pr_agrees h).times k le_rfl).1

/-- At its entry the child has identity propagators and the initial phase datum of its background.
-/
private theorem stepFacts_suppliers_aux_child_rest {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext : ℝ} (hrun : IsPartialRun T T' k c βnext (T.t k)) :
    T'.Phi (k + 1) (T.t k) (T.t k) = ContinuousLinearMap.id ℝ R2 ∧
    T'.Rhat (k + 1) (T.t k) (T.t k) = ContinuousLinearMap.id ℝ R2 ∧
    ∀ x, T'.X (k + 1) (T.t k) x =
      Analysis.Poly.eval (Layer.phaseDatum (T'.bg (k + 1) (T.t k)) (T'.P (k + 1)).M) x := by
  obtain ⟨R, hK, -⟩ := stepFacts_suppliers_aux_pr_kin hrun (k + 1) (by omega) le_rfl
  have htin := stepFacts_suppliers_aux_tIn_child hrun
  have hmem : T.t k ∈ Icc (T'.tIn (k + 1)) (T.t k) := ⟨htin.le, le_rfl⟩
  have hmemB : T.t k ∈ Icc (T'.bg (k + 1) (T.t k)).tIn (T'.bg (k + 1) (T.t k)).τ :=
    ⟨htin.le, le_rfl⟩
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [← hK.Phi_eq _ hmem _ hmem]
    exact R.flow.init _ hmemB
  · rw [← hK.Rhat_eq _ hmem _ hmem]
    exact R.prop.init _ hmemB
  · rw [← hK.X_eq _ hmem x]
    change Analysis.Poly.eval (R.Xt (T.t k)) x = _
    have h1 : R.Xt (T.t k) = R.Xt (T'.tIn (k + 1)) := congrArg R.Xt htin.symm
    have h2 : R.Xt (T'.tIn (k + 1)) = Layer.phaseDatum (T'.bg (k + 1) (T.t k)) (T'.P (k + 1)).M :=
      R.phase.datum
    rw [h1, h2]

/-- The seed direction built from the parent's angle has cross component `‖v‖` against the parent.
-/
private theorem stepFacts_suppliers_aux_level_seed (v : R2) (hv : v ≠ 0) (X : ℝ) :
    inner ℝ (perp (frameE1 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2) -
        X • frameE2 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2))) v = ‖v‖ := by
  obtain ⟨h0, h1⟩ := Evolution.Tower.initial_partialRun_aux_polar v hv
  set φ := Complex.arg (⟨v 0, v 1⟩ : ℂ)
  have hc : Real.cos (φ - Real.pi / 2) = Real.sin φ := by rw [Real.cos_sub_pi_div_two]
  have hs : Real.sin (φ - Real.pi / 2) = -Real.cos φ := by rw [Real.sin_sub_pi_div_two]
  have hseed : (frameE1 (φ - Real.pi / 2) - X • frameE2 (φ - Real.pi / 2) : R2) =
      (Real.sin φ - X * Real.cos φ) • e 0 + (-Real.cos φ - X * Real.sin φ) • e 1 := by
    simp only [frameE1, frameE2, hc, hs, smul_add, smul_smul, neg_neg]
    module
  have hv' : v = (v 0) • e 0 + (v 1) • e 1 := by ext i; fin_cases i <;> simp [e]
  rw [hseed, BoussinesqBlowup.Layer.perp_smul_e_add_smul_e]
  conv_lhs => rw [hv']
  rw [Evolution.Tower.initial_partialRun_aux_inner, h0, h1]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linear_combination ‖v‖ * hcs

/-- The parent's parked wave vector has length at least `3.2 / psi0 k`. -/
private theorem stepFacts_suppliers_aux_xiN_parent {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (hk : 1 ≤ k) (hψ : 0 < T.psi0 k) : 3.2 / T.psi0 k ≤ ‖T.xiN k (T.t k)‖ ∧
    T.xiN k (T.t k) ≠ 0 := by
  have hW := (hSR.W3_stretch k hk le_rfl).1
  have h1 : 3.2 / T.psi0 k ≤ ‖T.xiN k (T.t k)‖ := by
    rw [div_le_iff₀ hψ]; linarith [mul_comm (T.psi0 k) ‖T.xiN k (T.t k)‖]
  refine ⟨h1, fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at h1
  have : 0 < 3.2 / T.psi0 k := by positivity
  linarith

/-- At `t k` a partial run has the parent's wave vector of `T`, and the child's is the seed
direction `e₁' - e₂'` of the parent's frame. -/
private theorem stepFacts_suppliers_aux_xiN_at_tk {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr}
    {k : ℕ} (hk : 1 ≤ k)
    {c : ControlMember flatScheme} {βnext : ℝ} (hrun : IsPartialRun T T' k c βnext (T.t k)) :
    T'.xiN k (T.t k) = T.xiN k (T.t k) ∧
    T'.xiN (k + 1) (T.t k) =
      frameE1 (Complex.arg ⟨T.xiN k (T.t k) 0, T.xiN k (T.t k) 1⟩ - Real.pi / 2) -
        (1 : ℝ) • frameE2 (Complex.arg ⟨T.xiN k (T.t k) 0, T.xiN k (T.t k) 1⟩ - Real.pi / 2) := by
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have hX : T'.X k (T.t k) = T.X k (T.t k) := (hag.fields k le_rfl (T.t k) le_rfl).2.2.2
  have hk0 : k ≠ 0 := by omega
  have hxiNk : T'.xiN k (T.t k) = T.xiN k (T.t k) := by
    unfold TowerData.xiN; rw [ite_eq_right hk0, ite_eq_right hk0, hX]
  refine ⟨hxiNk, ?_⟩
  obtain ⟨-, -, hXd⟩ := stepFacts_suppliers_aux_child_rest hrun
  have hM : 1 ≤ (T'.P (k + 1)).M := Evolution.reg_solOp_size_aux_M _
  have h1 : T'.xiN (k + 1) (T.t k) = (T'.bg (k + 1) (T.t k)).seedDir := by
    unfold TowerData.xiN
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    have : T'.X (k + 1) (T.t k) =
        Analysis.Poly.eval (Layer.phaseDatum (T'.bg (k + 1) (T.t k)) (T'.P (k + 1)).M) :=
      funext hXd
    rw [this]
    exact Evolution.Tower.initial_partialRun_aux_seed _ _ hM
  rw [h1]
  have htin : T'.tIn (k + 1) = T.t k := stepFacts_suppliers_aux_tIn_child hrun
  have hv : T.xiN k (T.t k) = (pd 0 (T.X k (T.t k)) 0) • e 0 + (pd 1 (T.X k (T.t k)) 0) • e 1 := by
    unfold TowerData.xiN; rw [ite_eq_right hk0]
  have hv0 : T.xiN k (T.t k) 0 = pd 0 (T.X k (T.t k)) 0 := by rw [hv]; simp [e]
  have hv1 : T.xiN k (T.t k) 1 = pd 1 (T.X k (T.t k)) 0 := by rw [hv]; simp [e]
  have h2 : ¬ (k + 1 ≤ 1) := by omega
  simp only [Background.seedDir, Background.e1', Background.e2', TowerData.bg, TowerData.frameAt,
      TowerData.entryXOf,
    ite_eq_right h2, Nat.add_sub_cancel, htin, hX, hv0, hv1]

/-- The scheduled steering constants up to `k + 1` are positive. -/
theorem stepFacts_suppliers_aux_steerSched_pos {κ : ℝ} {Pr : Profiles} {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → 0 < T.steerSched m := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro m _ hmk
  unfold TowerData.steerSched Schedule.steerR
  split_ifs with h
  · positivity
  · have hm3 : 1 ≤ m - 1 ∧ m - 1 ≤ k := by omega
    have hA : 0 < T.frakA (m - 1) := by
      unfold TowerData.frakA; exact mul_pos hκ (stepFacts_suppliers_aux_Aflat_pos hSR (m - 1) hm3.2)
    have hρ : 0 < T.rho (m - 1) := lt_of_lt_of_le (by norm_num) (hSR.S7_rho (m - 1) hm3.1 hm3.2)
    positivity

/-- The tilts up to `k` are positive. -/
theorem stepFacts_suppliers_aux_psi0_prefix_pos {κ : ℝ} {Pr : Profiles} {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    : ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 < T.psi0 m := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro m hm1 hmk
  unfold TowerData.psi0 LayerParams.psi0
  rw [(hSR.sched m hm1 hmk).1]
  exact mul_pos (stepFacts_suppliers_aux_steerSched_pos hSR m hm1 (by omega))
      (Real.rpow_pos_of_pos (T.P m).aPrev_pos _)

/-- The seed direction built from the parent's angle has inner product `-X ‖v‖` with the parent. -/
private theorem stepFacts_suppliers_aux_inner_seed (v : R2) (hv : v ≠ 0) (X : ℝ) :
    inner ℝ (frameE1 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2) -
        X • frameE2 (Complex.arg ⟨v 0, v 1⟩ - Real.pi / 2)) v = -X * ‖v‖ := by
  obtain ⟨h0, h1⟩ := Evolution.Tower.initial_partialRun_aux_polar v hv
  set φ := Complex.arg (⟨v 0, v 1⟩ : ℂ)
  have hc : Real.cos (φ - Real.pi / 2) = Real.sin φ := by rw [Real.cos_sub_pi_div_two]
  have hs : Real.sin (φ - Real.pi / 2) = -Real.cos φ := by rw [Real.sin_sub_pi_div_two]
  have hseed : (frameE1 (φ - Real.pi / 2) - X • frameE2 (φ - Real.pi / 2) : R2) =
      (Real.sin φ - X * Real.cos φ) • e 0 + (-Real.cos φ - X * Real.sin φ) • e 1 := by
    simp only [frameE1, frameE2, hc, hs, smul_add, smul_smul, neg_neg]
    module
  have hv' : v = (v 0) • e 0 + (v 1) • e 1 := by ext i; fin_cases i <;> simp [e]
  rw [hseed]
  conv_lhs => rw [hv']
  rw [Evolution.Tower.initial_partialRun_aux_inner, h0, h1]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linear_combination (-X * ‖v‖) * hcs

/-- The parent's parked wave vector has length in `[3.2, 5.7] / psi0 k`. -/
private theorem stepFacts_suppliers_aux_xiN_parent_window {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) (hk : 1 ≤ k) (hψ : 0 < T.psi0 k) :
    3.2 / T.psi0 k ≤ ‖T.xiN k (T.t k)‖ ∧ ‖T.xiN k (T.t k)‖ ≤ 5.7 / T.psi0 k := by
  obtain ⟨hlo, hhi⟩ := hSR.W3_stretch k hk le_rfl
  constructor
  · rw [div_le_iff₀ hψ]; linarith [mul_comm (T.psi0 k) ‖T.xiN k (T.t k)‖]
  · rw [le_div_iff₀ hψ]; linarith [mul_comm (T.psi0 k) ‖T.xiN k (T.t k)‖]

/-- At `t k` the parent's growth is `exp Λ_k`. -/
private theorem stepFacts_suppliers_aux_growth_tower_tk {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) {Cg : ℝ → ℝ} (hSP : T.StatePDE Cg k) (hk : 1 ≤ k)
    {c : ControlMember flatScheme} {βnext : ℝ}
    (hrun : IsPartialRun T T' k c βnext (T.t k)) : T'.growth k (T.t k) = Real.exp (T.P k).Λ := by
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have htink : T.tIn k ≤ T.t k := by
    unfold TowerData.tIn; exact stepFacts_suppliers_aux_t_mono hSR _ _ (Nat.sub_le k 1) le_rfl
  have htin' : T'.tIn k = T.tIn k := by
    unfold TowerData.tIn; exact (hag.times (k - 1) (Nat.sub_le k 1)).1
  unfold TowerData.growth
  rw [htin', (hag.kin k le_rfl _ htink _ le_rfl).2]
  obtain ⟨tv, -, -, -, -, -, -, hΛ⟩ := hSP.birth k hk le_rfl
  rw [hΛ]
  rfl

/-- The data of a run at the single time `t k`: the child's wave vector has length `sqrt 2`, the
parent's lies in `[3.2, 5.7] / psi0 k`, and the parent's growth is at least `exp Λ_k`. -/
theorem stepFacts_suppliers_aux_b_pointdata {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    {Cg : ℝ → ℝ} (hSP : T.StatePDE Cg k) (hk : 1 ≤ k)
    {c : ControlMember flatScheme} {βnext : ℝ}
    (hrun : IsPartialRun T T' k c βnext (T.t k)) :
    (∀ s ∈ Icc (T.t k) (T.t k), 0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s)) ∧
    (∀ s ∈ Icc (T.t k) (T.t k),
      |inner ℝ (T'.xiN (k + 1) s) (T'.xiN k s)| ≤
          1 * inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s)) ∧
    (∀ s ∈ Icc (T.t k) (T.t k), Real.sqrt 2 ≤ ‖T'.xiN (k + 1) s‖ ∧
          ‖T'.xiN (k + 1) s‖ ≤ Real.sqrt 2) ∧
    (∀ s ∈ Icc (T.t k) (T.t k), 3.2 / T.psi0 k ≤ ‖T'.xiN k s‖ ∧ ‖T'.xiN k s‖ ≤ 5.7 / T.psi0 k) ∧
    (∀ s ∈ Icc (T.t k) (T.t k), Real.exp (T.P k).Λ ≤ T'.growth k s) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  have hψ : 0 < T.psi0 k := stepFacts_suppliers_aux_psi0_prefix_pos hSR k hk le_rfl
  obtain ⟨hwlo, hwhi⟩ := stepFacts_suppliers_aux_xiN_parent_window hSR hk hψ
  have hne : T.xiN k (T.t k) ≠ 0 := (stepFacts_suppliers_aux_xiN_parent hSR hk hψ).2
  obtain ⟨hxk, hx1⟩ := stepFacts_suppliers_aux_xiN_at_tk hk hrun
  have hpt : ∀ {P : ℝ → Prop}, P (T.t k) → ∀ s ∈ Icc (T.t k) (T.t k), P s := by norm_num
  have hlev : inner ℝ (perp (T'.xiN (k + 1) (T.t k))) (T'.xiN k (T.t k)) = ‖T.xiN k (T.t k)‖ := by
    rw [hxk, hx1]; exact stepFacts_suppliers_aux_level_seed _ hne 1
  have hin : inner ℝ (T'.xiN (k + 1) (T.t k)) (T'.xiN k (T.t k)) = -1 * ‖T.xiN k (T.t k)‖ := by
    rw [hxk, hx1]; exact stepFacts_suppliers_aux_inner_seed _ hne 1
  have hnC : ‖T'.xiN (k + 1) (T.t k)‖ = Real.sqrt 2 := by
    rw [hx1, stepFacts_suppliers_aux_norm_seed]; norm_num
  have hnpos : 0 < ‖T.xiN k (T.t k)‖ := norm_pos_iff.2 hne
  refine ⟨hpt ?_, hpt ?_, hpt ?_, hpt ?_, hpt ?_⟩
  · rw [hlev]; exact hnpos
  · rw [hlev, hin]; rw [abs_of_nonpos (by linarith)]; linarith
  · rw [hnC]; exact ⟨le_rfl, le_rfl⟩
  · rw [hxk]; exact ⟨hwlo, hwhi⟩
  · rw [stepFacts_suppliers_aux_growth_tower_tk hSR hSP hk hrun]

/-- The recipe records of `StatePDE` restated for any parameters, background and frequency equal to
those of layer `m`. -/
private theorem stepFacts_suppliers_aux_record_transport {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (m : ℕ)
    (τ : ℝ) (p' : LayerParams) (B' : Background) (N' : ℝ) (hp : p' = T.P m) (hB : B' = T.bg m τ)
    (hN : N' = T.N (m - 1))
    (h : ∃ R : RecipeKin κ (T.P m).M (T.bg m τ), T.IsKinOn m τ R ∧ Layer.AmpBound (T.P m) R ∧
      ∃ K : S4Const, S4Hyp R (T.P m) K ∧
      GaugeHyp κ (T.P m) (T.bg m τ) K (T.N (m - 1)) (Cg (T.P m).β) ∧
        Layer.S4GlobalHyp (T.bg m τ) (T.P m) K) :
    ∃ R' : RecipeKin κ p'.M B',
      (∀ t' ∈ Icc (T.tIn m) τ, ∀ x, R'.X t' x = T.X m t' x) ∧
      (∀ s ∈ Icc (T.tIn m) τ, ∀ t' ∈ Icc (T.tIn m) τ, R'.Phi t' s = T.Phi m t' s) ∧
      (∀ s ∈ Icc (T.tIn m) τ, ∀ t' ∈ Icc (T.tIn m) τ, R'.Rhat t' s = T.Rhat m t' s) ∧
      Layer.AmpBound p' R' ∧
      ∃ K : S4Const, S4Hyp R' p' K ∧ GaugeHyp κ p' B' K N' (Cg p'.β) ∧
      Layer.S4GlobalHyp B' p' K := by
  subst hp; subst hB; subst hN
  obtain ⟨R, hK, hA, K, h1, h2, h3⟩ := h
  exact ⟨R, hK.X_eq, hK.Phi_eq, hK.Rhat_eq, hA, K, h1, h2, h3⟩

/-- At `t k` a partial run has the recipe records of every built layer. -/
theorem stepFacts_suppliers_aux_b_records {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    {Cg : ℝ → ℝ} (hSP : T.StatePDE Cg k) {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (hrun : IsPartialRun T T' k c βnext t₁) :
    ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : RecipeKin κ (T'.P m).M (T'.bg m (T.t k)), T'.IsKinOn m (T.t k) R ∧
      Layer.AmpBound (T'.P m) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
        GaugeHyp κ (T'.P m) (T'.bg m (T.t k)) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
          Layer.S4GlobalHyp (T'.bg m (T.t k)) (T'.P m) K := by
  intro m hm1 hmk
  have h := stepFacts_suppliers_aux_pr_agrees hrun
  have hP : T'.P m = T.P m := (h.params m hmk).1
  have htIn : T.tIn m ≤ T.t k := by
    unfold TowerData.tIn; exact stepFacts_suppliers_aux_t_mono hSR _ _ (by omega) le_rfl
  have htIn' : T'.tIn m = T.tIn m := by unfold TowerData.tIn; exact (h.times (m - 1) (by omega)).1
  have hbg : T'.bg m (T.t k) = T.bg m (T.t k) :=
    bg_eq_of_agrees T T' k h m (by omega) htIn (T.t k) le_rfl
  have hN : T'.N (m - 1) = T.N (m - 1) := by
    unfold TowerData.N
    rcases Nat.eq_zero_or_pos (m - 1) with h0 | h0
    · simp [h0, h.base]
    · rw [ite_eq_right h0.ne', ite_eq_right h0.ne', (h.params (m - 1) (by omega)).1]
  obtain ⟨R', hX, hPhi, hRhat, hA, K, h1, h2, h3⟩ :=
    stepFacts_suppliers_aux_record_transport Cg T m (T.t k) (T'.P m) (T'.bg m (T.t k))
      (T'.N (m - 1)) hP hbg hN
      (hSP.kin m hm1 hmk)
  refine ⟨R', ⟨fun t' ht' x ↦ ?_, fun s hs t' ht' ↦ ?_, fun s hs t' ht' ↦ ?_⟩, hA, K, h1, h2, h3⟩
  · rw [hX t' ⟨htIn' ▸ ht'.1, ht'.2⟩ x]
    exact (congrFun (h.fields m hmk t' ht'.2).2.2.2 x).symm
  · rw [hPhi s ⟨htIn' ▸ hs.1, hs.2⟩ t' ⟨htIn' ▸ ht'.1, ht'.2⟩]
    exact ((h.kin m hmk s hs.2 t' ht'.2).1).symm
  · rw [hRhat s ⟨htIn' ▸ hs.1, hs.2⟩ t' ⟨htIn' ▸ ht'.1, ht'.2⟩]
    exact ((h.kin m hmk s hs.2 t' ht'.2).2).symm

/-- At `t k` a partial run has the parent's flat value and its gradient size in the window. -/
private theorem stepFacts_suppliers_aux_b_Awindow {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    {c : ControlMember flatScheme} {βnext t₁ : ℝ} (hrun : IsPartialRun T T' k c βnext t₁) :
    T'.Aflat k = T.Aflat k ∧
    ∀ s ∈ Icc (T.t k) (T.t k),
      Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k s / T'.Aflat k ∧ T'.Agrad k s / T'.Aflat k ≤
        Real.exp 0.123 := by
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have hmono : T.t (k - 1) ≤ T.t k := stepFacts_suppliers_aux_t_mono hSR _ _ (Nat.sub_le k 1) le_rfl
  have ht : ∀ m, m ≤ k → T'.t m = T.t m := fun m hm ↦ (hag.times m hm).1
  have hP : ∀ m, m ≤ k → T'.P m = T.P m := fun m hm ↦ (hag.params m hm).1
  have hAg : T'.Agrad k (T.t k) = T.Aflat k := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi TowerData.xiN TowerData.Theta
        TowerData.growth
      TowerData.ramp TowerData.N TowerData.tIn
    have hX : T'.X k (T.t k) = T.X k (T.t k) := (hag.fields k le_rfl (T.t k) le_rfl).2.2.2
    have hR : T'.Rhat k (T.t k) (T.t (k - 1)) = T.Rhat k (T.t k) (T.t (k - 1)) :=
      (hag.kin k le_rfl _ hmono _ le_rfl).2
    have hψ : T'.ψ (T.t k) = T.ψ (T.t k) := hag.control _ le_rfl
    rw [ht (k - 1) (Nat.sub_le k 1), hag.base, hX, hR, hψ, hP k le_rfl]
    split_ifs with h0 h1 <;> first | rfl | (rw [hP (k - 1) (Nat.sub_le k 1)])
  have hAf : T'.Aflat k = T.Aflat k := by
    change T'.Agrad k (T'.t k) = T.Aflat k
    rw [ht k le_rfl, hAg]
  have hpos : 0 < T.Aflat k := stepFacts_suppliers_aux_Aflat_pos hSR k le_rfl
  refine ⟨hAf, fun s hs ↦ ?_⟩
  rw [Icc_self, mem_singleton_iff] at hs
  rw [hs, hAg, hAf, div_self hpos.ne']
  constructor
  · exact Real.exp_le_one_iff.2 (by norm_num)
  · exact Real.one_le_exp (by norm_num)

/-- The phases of the built layers are odd and smooth, from their recipe records. -/
theorem stepFacts_suppliers_aux_odd_of_J1 {κ : ℝ} {Pr : Profiles}
    {T' : TowerData κ Pr} {k : ℕ}
    {Cg : ℝ → ℝ} {t₁ : ℝ}
    (hJ : ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧ Layer.AmpBound (T'.P m) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
        GaugeHyp κ (T'.P m) (T'.bg m t₁) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
          Layer.S4GlobalHyp (T'.bg m t₁) (T'.P m) K) :
    ∀ m, 1 ≤ m → m ≤ k → ∀ t ∈ Icc (T'.tIn m) t₁,
      Analysis.IsOdd (T'.X m t) ∧ ∀ n : ℕ, ContDiff ℝ n (T'.X m t) := by
  intro m hm1 hmk t ht
  obtain ⟨R, hK, -, K, hS, -, -⟩ := hJ m hm1 hmk
  have hX : T'.X m t = Analysis.Poly.eval (R.Xt t) := by funext x; exact (hK.X_eq t ht x).symm
  rw [hX]
  refine ⟨fun x ↦ ?_, fun n ↦ (Analysis.D3_2_equiv_aux2 (R.Xt t)).of_le (by exact_mod_cast le_top)⟩
  exact Layer.X_neg R hS.wf t ht x

/-- The child's phase is odd and smooth at its entry. -/
theorem stepFacts_suppliers_aux_odd_child_rest {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext : ℝ} (hrun : IsPartialRun T T' k c βnext (T.t k)) :
    ∀ t ∈ Icc (T.tIn (k + 1)) (T.t k), Analysis.IsOdd (T'.X (k + 1) t) ∧
    ∀ n : ℕ, ContDiff ℝ n (T'.X (k + 1) t) := by
  intro t ht
  have htin : T.tIn (k + 1) = T.t k := by unfold TowerData.tIn; rw [Nat.add_sub_cancel]
  have ht' : t = T.t k := le_antisymm ht.2 (htin ▸ ht.1)
  obtain ⟨-, -, hXd⟩ := stepFacts_suppliers_aux_child_rest hrun
  have hX : T'.X (k + 1) t =
      Analysis.Poly.eval (Layer.phaseDatum (T'.bg (k + 1) (T.t k)) (T'.P (k + 1)).M) := by
    grind
  rw [hX]
  refine ⟨?_, fun n ↦ (Analysis.D3_2_equiv_aux2 _).of_le (by exact_mod_cast le_top)⟩
  unfold Layer.phaseDatum
  have hlin : ContDiff ℝ ∞ (Analysis.linForm (T'.bg (k + 1) (T.t k)).seedDir) := by
    change ContDiff ℝ ∞ (fun x : R2 ↦ (T'.bg (k + 1) (T.t k)).seedDir 0 * x 0 +
        (T'.bg (k + 1) (T.t k)).seedDir 1 * x 1)
    exact (contDiff_const.mul (Analysis.contDiff_coord 0)).add
        (contDiff_const.mul (Analysis.contDiff_coord 1))
  refine stepFacts_suppliers_aux_odd_jet _ (hlin.of_le (by exact_mod_cast le_top)) fun x ↦ ?_
  simp only [Analysis.linForm, PiLp.neg_apply]
  ring

/-- The parent's readings on the trivial path `[t k, t k]`: wave vector length and gradient size in
their windows. -/
theorem stepFacts_suppliers_aux_b_psipath {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    {Cg : ℝ → ℝ} (hSP : T.StatePDE Cg k) (hk : 1 ≤ k)
    {c : ControlMember flatScheme} {βnext : ℝ}
    (hrun : IsPartialRun T T' k c βnext (T.t k)) :
    ∀ s ∈ Icc (T.t k) (T.t k),
      T'.ramp k s = 1 ∧ 0 ≤ T'.growth k s ∧ T'.growth k s ≤ Real.exp (T.P k).Λ ∧
        ‖T'.xiN k s‖ ≤ 5.7 / T.psi0 k ∧
        κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ≤ κ * T'.Agrad k s ∧
        κ * T'.Agrad k s ≤ κ * (Real.exp 0.123 * T.Aflat k) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro s hs
  have hs' : s = T.t k := by rw [Icc_self, mem_singleton_iff] at hs; exact hs
  subst hs'
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  obtain ⟨-, -, -, hwin, _⟩ := stepFacts_suppliers_aux_b_pointdata hSR hSP hk hrun
  obtain ⟨hAf, hAw⟩ := stepFacts_suppliers_aux_b_Awindow hSR hrun
  have hmem : T.t k ∈ Icc (T.t k) (T.t k) := ⟨le_rfl, le_rfl⟩
  have hgr := stepFacts_suppliers_aux_growth_tower_tk hSR hSP hk hrun
  have hpos : 0 < T.Aflat k := stepFacts_suppliers_aux_Aflat_pos hSR k le_rfl
  have hramp : T'.ramp k (T.t k) = 1 := by
    unfold TowerData.ramp
    have hN : T'.N (k - 1) = T.N (k - 1) := by
      unfold TowerData.N
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
      · simp [h0, hag.base]
      · rw [ite_eq_right h0.ne', ite_eq_right h0.ne', (hag.params (k - 1) (by omega)).1]
    have htin : T'.tIn k = T.t (k - 1) := by
      unfold TowerData.tIn; exact (hag.times (k - 1) (Nat.sub_le k 1)).1
    rw [hN, htin]
    exact Pr.hw.one _ (stepFacts_suppliers_aux_rampEnded hSR hk)
  obtain ⟨h1, h2⟩ := hAw (T.t k) hmem
  rw [hAf] at h1 h2
  rw [le_div_iff₀ hpos] at h1
  rw [div_le_iff₀ hpos] at h2
  refine ⟨hramp, by rw [hgr]; exact (Real.exp_pos _).le, le_of_eq hgr, (hwin _ hmem).2, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- The manoeuvre start of a partial run is nonnegative. -/
theorem stepFacts_suppliers_aux_manStart {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme)
    (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hSR : T.StateRed k) :
      0 ≤ T'.manStart (k + 1) := by
  obtain ⟨-, -, -, -, hman, -⟩ := hrun
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have h0 : 0 ≤ T.t k := by rw [← hSR.t_zero]; exact hmonoT 0 k (Nat.zero_le _) le_rfl
  exact h0.trans hman.le

/-- Along a partial run the parent's growth stays at least `e^(-1e-6) Aflat k / (γ⋆ N θseed)`. -/
theorem stepFacts_suppliers_aux_growth_path {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hSR : T.StateRed k)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) :
    ∀ s ∈ Icc (T.t k) t₁,
      Real.exp (-(1e-6 : ℝ)) * T.Aflat k / ((T.P k).gammaStar * T.N k * (T.P k).thetaSeed) ≤
        T'.growth k s := by
  intro s hs
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id hrun
  obtain ⟨ht', hP', hN', htIn', hAflat', _⟩ := stepFacts_suppliers_aux_agree T T' k hk hA hSR
  obtain ⟨hcond, -, hpde, -⟩ := hrec s hs
  have hAw := (hcond.2.2.2.2.1 s ⟨hs.1, le_rfl⟩).1
  have htIn : T'.tIn k ≤ s := by
    rw [htIn']
    exact ((hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.sub_le k 1)).trans hs.1
  have htk : T'.t k ≤ s := by rw [ht']; exact hs.1
  have hstretch := (hcond.2.2.1 k hk le_rfl).1.stretch s ⟨htIn, le_rfl⟩
  obtain ⟨⟨R, hK, hAmp, -⟩, -⟩ := hpde k hk le_rfl
  have hgrowth : R.growth s = T'.growth k s := by
    change R.Rhat s (T'.tIn k) (e 0) 0 = T'.Rhat k s (T'.tIn k) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn k) ⟨le_rfl, htIn⟩ s ⟨htIn, le_rfl⟩]
  obtain ⟨hg0, -⟩ := hAmp s (show s ∈ Icc (T'.bg k s).tIn (T'.bg k s).τ from ⟨htIn, le_rfl⟩)
  rw [hgrowth] at hg0
  have hflat : 0 < T.Aflat k := hSR.Aflat_pos k le_rfl
  have hψ : 0 < T.psi0 k := by
    have h := (hSR.W3_stretch k hk le_rfl).1
    rcases lt_or_ge 0 (T.psi0 k) with h' | h'
    · exact h'
    · nlinarith [norm_nonneg (T.xiN k (T.t k))]
  have hγ : 0 < (T.P k).gammaStar := by unfold LayerParams.gammaStar; exact div_pos (by norm_num) hψ
  have hNpos : 0 < T.N k := by
    unfold TowerData.N; split
    · exact T.base.N0_pos
    · exact Real.exp_pos _
  have hseed : 0 < (T.P k).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hw : 0 ≤ T'.ramp k s ∧ T'.ramp k s ≤ 1 := Layer.wb_mem_Icc Pr _
  have hAgrad : T'.Agrad k s ≤
      ((T.P k).thetaSeed * T'.growth k s) * ((T.P k).gammaStar * T.N k) := by
    have hΘ : |T'.Theta k s| ≤ (T.P k).thetaSeed * T'.growth k s := by
      have hfun : T'.Theta k s =
          TowerData.sgnAmp * (T'.ramp k s * (T'.P k).thetaSeed * T'.growth k s) := by
        simp [TowerData.Theta, hk0]
      rw [hfun, hP', TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg hw.1 hseed.le) hg0)]
      calc T'.ramp k s * (T.P k).thetaSeed * T'.growth k s ≤
            1 * (T.P k).thetaSeed * T'.growth k s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw.2 hseed.le) hg0
        _ = (T.P k).thetaSeed * T'.growth k s := by ring
    have hξ : ‖T'.xi k s‖ ≤ (T.P k).gammaStar * T.N k := by rw [← hP', ← hN']; exact hstretch
    change |T'.Theta k s| * ‖T'.xi k s‖ ≤ _
    exact mul_le_mul hΘ hξ (norm_nonneg _) (mul_nonneg hseed.le hg0)
  have hlow : Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤ T'.Agrad k s := by
    rw [hAflat'] at hAw
    rwa [le_div_iff₀ hflat] at hAw
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hlow, hAgrad]

/-- The child's tilt and slow rate along a partial run, bounded by the scheduled values at the two
ends of the gradient window. -/
theorem stepFacts_suppliers_aux_psi0 {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (hSR : T.StateRed k)
    (hθ : 0 < T.steerSched (k + 1)) (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s)
    (hman : T'.manStart (k + 1) ≤ t₁) :
    (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ)) ≤ T'.psi0 (k + 1) ∧
      T'.psi0 (k + 1) ≤ T.steerSched (k + 1) * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)) ^
        (-(1 / 3 : ℝ))) ∧
    (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ)) *
      Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))
        ≤ T'.varpiS k ∧
      T'.varpiS k ≤ T.steerSched (k + 1) * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)) ^
        (-(1 / 3 : ℝ)) *
        Real.sqrt (κ * (Real.exp 0.123 * T.Aflat k))) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  set θ : ℝ := T.steerSched (k + 1)
  set A : ℝ := T.Aflat k
  have hApos : 0 < A := hSR.Aflat_pos k le_rfl
  have hθpos : 0 < θ := hθ
  set aLo : ℝ := κ * (Real.exp (-(1e-6 : ℝ)) * A) with haLo
  set aHi : ℝ := κ * (Real.exp 0.123 * A) with haHi
  have haLo0 : 0 < aLo := by positivity
  have hanti : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) := fun ha hab ↦
    Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)
  obtain ⟨hA, -, hsteer, -, htkm, -, -, -, -, -, -, -, hmanC, -⟩ := hrun
  obtain ⟨haPrev, -⟩ := hmanC hman
  obtain ⟨_, _, _, _, hAflat', _⟩ := stepFacts_suppliers_aux_agree T T' k hk hA hSR
  have hmem : T'.manStart (k + 1) ∈ Icc (T.t k) t₁ := ⟨htkm.le, hman⟩
  obtain ⟨hcond, -⟩ := hrec _ hmem
  have hAw := hcond.2.2.2.2.1 (T'.manStart (k + 1)) ⟨htkm.le, le_rfl⟩
  rw [hAflat'] at hAw
  obtain ⟨hlo, hhi⟩ := hAw
  rw [le_div_iff₀ hApos] at hlo
  rw [div_le_iff₀ hApos] at hhi
  have haP : (T'.P (k + 1)).aPrev = κ * T'.Agrad k (T'.manStart (k + 1)) := haPrev
  have hbox : aLo ≤ (T'.P (k + 1)).aPrev ∧ (T'.P (k + 1)).aPrev ≤ aHi := by
    rw [haP, haLo, haHi]
    exact ⟨mul_le_mul_of_nonneg_left hlo hκ.le, mul_le_mul_of_nonneg_left hhi hκ.le⟩
  have haPpos : 0 < (T'.P (k + 1)).aPrev := haLo0.trans_le hbox.1
  have hψ : T'.psi0 (k + 1) = θ * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) := by
    change (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
    rw [hsteer]
  have hψlo : θ * aHi ^ (-(1 / 3 : ℝ)) ≤ T'.psi0 (k + 1) := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left (hanti haPpos hbox.2) hθpos.le
  have hψhi : T'.psi0 (k + 1) ≤ θ * aLo ^ (-(1 / 3 : ℝ)) := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left (hanti haLo0 hbox.1) hθpos.le
  have hψpos : 0 < T'.psi0 (k + 1) := lt_of_lt_of_le (by positivity) hψlo
  have hvarpi : T'.varpiS k = T'.psi0 (k + 1) * Real.sqrt ((T'.P (k + 1)).aPrev) := by
    unfold TowerData.varpiS; rw [haP]
  refine ⟨⟨hψlo, hψhi⟩, ?_, ?_⟩
  · rw [hvarpi]
    exact mul_le_mul hψlo (Real.sqrt_le_sqrt hbox.1) (Real.sqrt_nonneg _) hψpos.le
  · rw [hvarpi]
    exact mul_le_mul hψhi (Real.sqrt_le_sqrt hbox.2) (Real.sqrt_nonneg _) (by positivity)

end Tower
end BoussinesqBlowup
