/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Original.StageStep.Landing.Prefix.DressingBounds

/-!
# The reduced dressed prefix

Along the manoeuvre a partial run follows the dressed reduced equation, with the level, fan and
budget recorded in `ManoeuvreLevel`, `ManoeuvreFan` and `ManoeuvreBudget`
(`reduced_dressed_prefix`). The child tilt obeys `C' / varpi = Φ + Λ C + η`
(`reduced_dressed_prefix_aux_sweep`), and `contDiff_one_extend_Icc` extends a `C^1` function on
`[a, b]` to the line. The lever tilt and the manoeuvre conditions are in
`BoussinesqBlowup.StageStep.Landing.Prefix.LeverTilt`, and the readings and the dressing bounds in
`BoussinesqBlowup.StageStep.Landing.Prefix.DressingBounds`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- The background velocity gradient of a layer is `C^1` in time after its entry. -/
private theorem reduced_dressed_prefix_aux_sweep_D {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (m : ℕ) (t₁ : ℝ)
    (hwf : (T'.bg m t₁).WellFormed) {a : ℝ} (ha : T'.tIn m ≤ a) :
    ContDiffOn ℝ 1 (fun u ↦ T'.Dlt m u) (Icc a t₁) := by
  have hIcc : Icc (T'.bg m t₁).tIn (T'.bg m t₁).τ = Icc (T'.tIn m) t₁ := rfl
  have hsub : Icc a t₁ ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc ha le_rfl
  have hD : ∀ u ∈ Icc (T'.tIn m) t₁, (T'.bg m t₁).D u = T'.Dlt m u := fun u hu ↦ by
    simp only [Tower.TowerData.Dlt, Background.D, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × R2 ↦ (T'.bg m t₁).U z.1 z.2) (Icc (T'.tIn m) t₁ ×ˢ univ) := by
    have h := hwf.smoothU; rw [hIcc] at h; exact h
  have hj := (Kit.fderiv_slice_contDiffOn (T'.bg m t₁).U (T'.tIn m) t₁ hsm).2
  have hmap : MapsTo (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc a t₁)
      (Icc (T'.tIn m) t₁ ×ˢ univ) :=
    fun u hu ↦ ⟨hsub hu, mem_univ _⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) :=
    contDiff_id.prodMk contDiff_const
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ fderiv ℝ ((T'.bg m t₁).U u) 0) (Icc a t₁) :=
    hj.comp hφ.contDiffOn hmap
  exact (hF.of_le (by simp)).congr fun u hu ↦ (hD u (hsub hu)).symm

/-- The child tilt on the manoeuvre obeys `C' / varpi = Φ + Λ C + η` with `Λ = realLam` and
`η = realEta`, and `|Λ| ≤ 3.0e-4`, `|η| ≤ 5e-11` at `k = 1`, `|Λ| ≤ 3.5e-12`, `|η| ≤ 6e-12` after.
-/
theorem reduced_dressed_prefix_aux_sweep {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁)
    (hms : T'.manStart (k + 1) ≤ t₁)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ₀' : T'.psi0 (k + 1) < Real.pi / 2)
    (hlevel : ∀ u ∈ Icc (T.t k) t₁, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u))
    (hwfc : (T'.bg (k + 1) t₁).WellFormed) (hA4c : 0 < T'.Aflat4 (k + 1))
    (hτ : ∀ u ∈ Icc (T.t k) t₁, |T'.tauTilt k u| < Real.pi / 2)
    (hbud : ManoeuvreBudget Cε T' k (T'.manStart (k + 1)) t₁)
    (hcross : ∀ u ∈ Icc (T'.manStart (k + 1)) t₁, T'.LeverCross (T'.epsJ Cε) k u) :
    T'.Omega k (T'.manStart (k + 1)) = 0 ∧
    ∃ Λf ηf : ℝ → ℝ, ContDiffOn ℝ 1 Λf (Icc (T'.manStart (k + 1)) t₁) ∧
    ContDiffOn ℝ 1 ηf (Icc (T'.manStart (k + 1)) t₁) ∧
      (∀ u ∈ Ioo (T'.manStart (k + 1)) t₁, DifferentiableAt ℝ (T'.childC k) u ∧
        deriv (T'.childC k) u / T'.varpiS k -
            (T'.Omega k u - T'.Omega k (T'.manStart (k + 1))) /
              Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) =
          Λf u * T'.childC k u + ηf u) ∧
      (∀ u ∈ Icc (T'.manStart (k + 1)) t₁,
        (k = 1 → |Λf u| ≤ 3.0e-4 ∧ |ηf u| ≤ 5e-11) ∧ (2 ≤ k → |Λf u| ≤ 3.5e-12 ∧ |ηf u| ≤ 6e-12)) ∧
      ∀ u ∈ Icc (T'.manStart (k + 1)) t₁, Λf u = T'.realLam k (T'.slow k u) ∧
      ηf u = T'.realEta k (T'.slow k u) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨htk, htms, hink, hinc, hrampk, hN, hA4k, -, hwfk, -, ⟨Rk, hKk⟩,
      ⟨Rc, hKc⟩, hxik, hΘ, hφ, hAms⟩ :=
    reduced_dressed_prefix_aux_facts Cg Cε T T' k hk hS c βnext t₁ hrun hms hrec hwfc hA4c hτ
  have hk0 : k ≠ 0 := by omega
  have htk' : T'.t k < T'.manStart (k + 1) := by rw [htk]; exact htms
  have htkt1 : T'.t k < t₁ := htk'.trans_le hms
  have hσpos : 0 < Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) :=
    Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hϖ : T'.varpiS k = T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) := rfl
  have hϖpos : 0 < T'.varpiS k := by rw [hϖ]; exact mul_pos hψ₀ hσpos
  have hIccsub : Icc (T'.manStart (k + 1)) t₁ ⊆ Icc (T'.t k) t₁ := Icc_subset_Icc htk'.le le_rfl
  have hIccsubT : Icc (T'.manStart (k + 1)) t₁ ⊆ Icc (T.t k) t₁ := by rw [← htk]; exact hIccsub
  have hden : ∀ u ∈ Icc (T'.t k) t₁,
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) ≠ 0 := by
    intro u hu
    have hl := hlevel u (by rw [← htk]; exact hu)
    have hw : T'.xiN k u ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hl; exact lt_irrefl _ hl
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hw)) hl.ne'
  obtain ⟨_, hΩC, hξkC, hξcC, _, hCC, _, _⟩ :=
    reduced_dressed_prefix_aux_smooth T' k hk t₁ htkt1 Rk hKk hwfk Rc hKc hwfc hink hN
      hrampk hxik hΘ hden
  have hagree := hrun.1
  have hΩtk : T'.Omega k (T'.t k) = 0 := by
    have htin : T'.tIn k = T.tIn k := by
      change T'.t (k - 1) = T.t (k - 1); exact (hagree.times (k - 1) (Nat.sub_le k 1)).1
    have hmono : T.t (k - 1) ≤ T.t k :=
      (hS.1.t_mono (show k - 1 ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp) (by omega)).le
    have hwhat : T'.whatD k (T.t k) = T.whatD k (T.t k) := by
      change T'.Rhat k (T.t k) (T'.tIn k) (e 0) 1 = T.Rhat k (T.t k) (T.tIn k) (e 0) 1
      rw [htin, (hagree.kin k le_rfl (T.tIn k) hmono (T.t k) le_rfl).2]
    have hPk : T'.P k = T.P k := (hagree.params k le_rfl).1
    have hNk : T.N k = T'.N k := by
      unfold Tower.TowerData.N; rw [ite_eq_right hk0, ite_eq_right hk0, hPk]
    have hNkm1 : T.N (k - 1) = T'.N (k - 1) := by
      unfold Tower.TowerData.N; rw [hagree.base]
      split_ifs with h
      · rfl
      · rw [(hagree.params (k - 1) (Nat.sub_le k 1)).1]
    have hThlt : ∀ x, T'.Thlt k (T.tIn k) x = T.Thlt k (T.tIn k) x := by
      intro x; simp only [Tower.TowerData.Thlt]
      exact Finset.sum_congr rfl fun i hi ↦
        by rw [((hagree.fields i (Finset.mem_range.1 hi).le (T.tIn k) hmono)).1]
    have hGlt : T'.Glt k (T.tIn k) = T.Glt k (T.tIn k) := by
      have h1 : (T'.bg k (T.tIn k)).Th (T.tIn k) = (T.bg k (T.tIn k)).Th (T.tIn k) := by
        funext x
        change T'.Thlt k (min (T.tIn k) (T.tIn k)) x = T.Thlt k (min (T.tIn k) (T.tIn k)) x
        rw [min_self]; exact hThlt x
      simp only [Tower.TowerData.Glt, Background.G, h1]
    have hA4 : T'.Aflat4 k = T.Aflat4 k := by
      change ‖T'.Glt k (T'.tIn k)‖ = ‖T.Glt k (T.tIn k)‖; rw [htin, hGlt]
    have hTA4 : 0 < T.Aflat4 k := hA4 ▸ hA4k
    have hTN : 0 < T.N (k - 1) := hNkm1 ▸ hN
    have hTNk : 0 < T.N k := hNk ▸ TowerEstimates.TowerData.amp_ode_aux_N_pos T' k
    have hTramp : T.ramp k (T.t k) = 1 :=
      (Layer.ramp_flat Pr (T.bg k (T.t k)) (T.N (k - 1)) hTN (T.t k)).2 (hS.1.ramp_end k hk le_rfl)
    have hnu : T.nu k ≠ 0 := by
      unfold Tower.TowerData.nu
      exact mul_ne_zero hTNk.ne' (Real.sqrt_pos.2 (div_pos hκ hTA4)).ne'
    have hθs : (T.P k).thetaSeed ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
    have hTΩ := hS.1.S1_sign.2
    have hTwhat : T.whatD k (T.t k) = 0 := by
      unfold Tower.TowerData.Omega Tower.TowerData.sgnAmp at hTΩ
      rw [ite_eq_right hk0, hTramp] at hTΩ
      have : T.nu k * ((T.P k).thetaSeed * T.whatD k (T.t k)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hnu
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hθs
        · exact h'
    rw [htk]
    unfold Tower.TowerData.Omega Tower.TowerData.sgnAmp
    rw [ite_eq_right hk0, hwhat, hTwhat]; ring
  have hΩms : T'.Omega k (T'.manStart (k + 1)) = 0 := by
    obtain ⟨hτ0, -, -, -⟩ := lever_tilt_eq_excursion T T' k hk c βnext t₁ hrun Cg hS hwfk
      (lever_tilt_eq_excursion_aux_hpe T T' k c βnext t₁ hrun hms hψ₀ hψ₀')
    have hlev := reduced_dressed_prefix_aux_lever T' k hk hκ t₁ Rk hKk hwfk hA4k hN
        hrampk hxik hΘ hφ
    have hd : ∀ u ∈ Ioo (T'.t k) (T'.manStart (k + 1)), ∃ r, HasDerivAt (T'.Omega k) r u ∧
        (0 : ℝ) ≤ r ∧ r ≤ 0 := by
      intro u hu
      refine ⟨_, hlev u ⟨hu.1, hu.2.trans_le hms⟩, ?_, ?_⟩ <;>
      · have h0 : T'.tauTilt k u = 0 :=
          hτ0 u ⟨by rw [← htk]; exact hu.1.le, le_min (hu.2.le.trans hms) hu.2.le⟩
        rw [h0, Real.sin_zero, mul_zero]
    have hcont : ContinuousOn (T'.Omega k) (Icc (T'.t k) (T'.manStart (k + 1))) :=
      hΩC.continuousOn.mono (Icc_subset_Icc le_rfl hms)
    obtain ⟨h1, h2⟩ := TowerEstimates.increment_of_rate (T'.Omega k) (T'.t k)
        (T'.manStart (k + 1)) 0 0 hcont hd
      (T'.manStart (k + 1)) ⟨htk'.le, le_rfl⟩
    have : T'.Omega k (T'.manStart (k + 1)) - T'.Omega k (T'.t k) = 0 := by linarith
    linarith
  refine ⟨hΩms, ?_⟩
  have hperpC : ContDiff ℝ 1 (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : ContDiff ℝ 1 (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    have h0 : ContDiff ℝ 1 (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  have hDkC : ContDiffOn ℝ 1 (fun u ↦ T'.Dlt k u) (Icc (T'.t k) t₁) :=
    reduced_dressed_prefix_aux_sweep_D T' k t₁ hwfk hink
  have hDcC : ContDiffOn ℝ 1 (fun u ↦ T'.Dlt (k + 1) u) (Icc (T'.t k) t₁) :=
    reduced_dressed_prefix_aux_sweep_D T' (k + 1) t₁ hwfc (le_of_eq hinc)
  set ξf : ℝ → R2 := T'.xiN (k + 1) with hξf
  set wf : ℝ → R2 := T'.xiN k with hwf_def
  set A₀ : ℝ → (R2 →L[ℝ] R2) := fun u ↦ T'.Dlt k u with hA₀
  set A₁ : ℝ → (R2 →L[ℝ] R2) := fun u ↦ T'.Dlt (k + 1) u with hA₁
  set Nf : ℝ → ℝ := fun u ↦ inner ℝ (ξf u) (wf u) with hNf
  set Df : ℝ → ℝ := fun u ↦ inner ℝ (perp (ξf u)) (wf u) with hDf
  set raw : ℝ → ℝ := fun u ↦
    ((-(inner ℝ (ξf u) (A₁ u (wf u))) - inner ℝ (A₀ u (ξf u)) (wf u)) * Df u
      - Nf u * (inner ℝ (ξf u) (A₁ u (perp (wf u))) - inner ℝ (A₀ u (perp (ξf u))) (wf u))) /
        Df u ^ 2 with hraw
  set T25 : ℝ → ℝ := fun u ↦
    (inner ℝ (wf u) ((A₁ u - A₀ u) (wf u)) - inner ℝ (perp (wf u)) ((A₁ u - A₀ u) (perp (wf u))))
      + (inner ℝ (wf u) (A₀ u (wf u)) - inner ℝ (perp (wf u)) (A₀ u (perp (wf u)))) with hT25
  set ψ₀ : ℝ := T'.psi0 (k + 1) with hψ₀_def
  set σ : ℝ := Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) with hσ_def
  set Λf : ℝ → ℝ := fun u ↦ -(T25 u) / (‖wf u‖ ^ 2 * T'.varpiS k) with hΛf
  set ηf : ℝ → ℝ := fun u ↦
    ψ₀ * raw u / T'.varpiS k - (T'.Omega k u - T'.Omega k (T'.manStart (k + 1))) / σ -
      Λf u * T'.childC k u with hηf
  have hw0 : ∀ u ∈ Icc (T'.t k) t₁, wf u ≠ 0 := fun u hu ↦ hxik u ⟨hink.trans hu.1, hu.2⟩
  have hD0 : ∀ u ∈ Icc (T'.t k) t₁, Df u ≠ 0 := fun u hu ↦
    (hlevel u (by rw [← htk]; exact hu)).ne'
  have hCeq : ∀ s ∈ Icc (T'.tIn k) t₁, T'.childC k s = ψ₀ * (Nf s / Df s) := by
    intro s hs
    have hr : (‖wf s‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hxik s hs))
    change T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) s) ((‖T'.xiN k s‖)⁻¹ • T'.xiN k s) /
        inner ℝ (perp (T'.xiN (k + 1) s)) ((‖T'.xiN k s‖)⁻¹ • T'.xiN k s) = _
    rw [inner_smul_right, inner_smul_right, mul_div_assoc, mul_div_mul_left _ _ hr]
  have hξC' : ContDiffOn ℝ 1 ξf (Icc (T'.t k) t₁) := hξcC
  have hwC' : ContDiffOn ℝ 1 wf (Icc (T'.t k) t₁) := hξkC
  have hpξ : ContDiffOn ℝ 1 (fun u ↦ perp (ξf u)) (Icc (T'.t k) t₁) := hperpC.comp_contDiffOn hξC'
  have hpw : ContDiffOn ℝ 1 (fun u ↦ perp (wf u)) (Icc (T'.t k) t₁) := hperpC.comp_contDiffOn hwC'
  have hNC : ContDiffOn ℝ 1 Nf (Icc (T'.t k) t₁) := hξC'.inner ℝ hwC'
  have hDC : ContDiffOn ℝ 1 Df (Icc (T'.t k) t₁) := hpξ.inner ℝ hwC'
  have hrawC : ContDiffOn ℝ 1 raw (Icc (T'.t k) t₁) := by
    have h1 := hξC'.inner ℝ (hDcC.clm_apply hwC')
    have h2 := (hDkC.clm_apply hξC').inner ℝ hwC'
    have h3 := hξC'.inner ℝ (hDcC.clm_apply hpw)
    have h4 := (hDkC.clm_apply hpξ).inner ℝ hwC'
    exact (((h1.neg.sub h2).mul hDC).sub (hNC.mul (h3.sub h4))).div (hDC.pow 2) fun u hu ↦
        pow_ne_zero 2 (hD0 u hu)
  have hT25C : ContDiffOn ℝ 1 T25 (Icc (T'.t k) t₁) := by
    have hG := hDcC.sub hDkC
    have h5 := hwC'.inner ℝ (hG.clm_apply hwC')
    have h6 := hpw.inner ℝ (hG.clm_apply hpw)
    have h7 := hwC'.inner ℝ (hDkC.clm_apply hwC')
    have h8 := hpw.inner ℝ (hDkC.clm_apply hpw)
    exact (h5.sub h6).add (h7.sub h8)
  have hΛC : ContDiffOn ℝ 1 Λf (Icc (T'.manStart (k + 1)) t₁) := by
    refine (hT25C.neg.div ((hwC'.norm_sq ℝ).mul contDiffOn_const) ?_).mono hIccsub
    intro u hu
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hw0 u hu))) hϖpos.ne'
  have hηC : ContDiffOn ℝ 1 ηf (Icc (T'.manStart (k + 1)) t₁) := by
    have hΛ' : ContDiffOn ℝ 1 Λf (Icc (T'.t k) t₁) := by
      refine hT25C.neg.div ((hwC'.norm_sq ℝ).mul contDiffOn_const) ?_
      intro u hu
      exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hw0 u hu))) hϖpos.ne'
    exact ((((contDiffOn_const.mul hrawC).div_const _).sub
        ((hΩC.sub contDiffOn_const).div_const _)).sub
      (hΛ'.mul hCC)).mono hIccsub
  obtain ⟨htrc, -, -⟩ := TowerEstimates.TowerData.xiN_transport T' (k + 1) (by omega) t₁ Rc hKc hwfc
  obtain ⟨htrk, -, -⟩ := TowerEstimates.TowerData.xiN_transport T' k hk t₁ Rk hKk hwfk
  have hid : ∀ u ∈ Ioo (T'.manStart (k + 1)) t₁,
      HasDerivAt (T'.childC k) (ψ₀ * raw u) u := by
    intro u hu
    have huk : u ∈ Ioo (T'.t k) t₁ := ⟨htk'.trans hu.1, hu.2⟩
    have huc : Icc (T'.tIn (k + 1)) t₁ ∈ nhds u := by rw [hinc]; exact Icc_mem_nhds huk.1 huk.2
    have hukn : Icc (T'.tIn k) t₁ ∈ nhds u := Icc_mem_nhds (lt_of_le_of_lt hink huk.1) huk.2
    have hξ' : HasDerivAt ξf (-(ContinuousLinearMap.adjoint (A₁ u) (ξf u))) u :=
      (htrc u (by rw [hinc]; exact ⟨huk.1.le, huk.2.le⟩)).hasDerivAt huc
    have hw' : HasDerivAt wf (-(ContinuousLinearMap.adjoint (A₀ u) (wf u))) u :=
      (htrk u ⟨hink.trans huk.1.le, huk.2.le⟩).hasDerivAt hukn
    have hc := reduced_dressed_prefix_aux_sweep_c hξ' hw' (hD0 u ⟨huk.1.le, huk.2.le⟩)
    have hev : T'.childC k =ᶠ[nhds u] fun s ↦
        ψ₀ * (inner ℝ (ξf s) (wf s) / inner ℝ (perp (ξf s)) (wf s)) := by
      filter_upwards [hukn] with s hs
      exact hCeq s hs
    exact (hc.const_mul ψ₀).congr_of_eventuallyEq hev
  refine ⟨Λf, ηf, hΛC, hηC, fun u hu ↦ ⟨(hid u hu).differentiableAt, ?_⟩, ?_, ?_⟩
  · rw [(hid u hu).deriv, hηf]
    simp only []
    ring
  · intro u hu
    have huk : u ∈ Icc (T'.t k) t₁ := hIccsub hu
    have huT : u ∈ Icc (T.t k) t₁ := hIccsubT hu
    obtain ⟨hcap, hxi0, hlin, hadd⟩ := hbud u hu
    obtain ⟨-, -, hjets⟩ := hrec u huT
    have hJk : SiteJetBounds T' (T'.epsJ Cε) k u := hjets k le_rfl
    have hwu : wf u ≠ 0 := hw0 u huk
    have hDu : Df u ≠ 0 := hD0 u huk
    have hRu : ‖wf u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hwu)
    have hϖ0 : T'.varpiS k ≠ 0 := hϖpos.ne'
    have hψ0 : ψ₀ ≠ 0 := hψ₀.ne'
    have hσ0 : σ ≠ 0 := hσpos.ne'
    have hNk : 0 < T'.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T' k
    have hûeq : unitVec (T'.xi k u) = unitVec (wf u) :=
      TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ hNk _
    have hxis : (‖T'.xi k u‖)⁻¹ • T'.xi k u = unitVec (wf u) := by
      rw [← hûeq]; unfold unitVec; rw [one_div]
    obtain ⟨-, hû1, hûû, hpp1, hûp, hpû, hp1⟩ := reduced_dressed_prefix_aux_eps23_frame (wf u) hwu
    set û : R2 := unitVec (wf u)
    have hsplit : A₁ u - A₀ u = fderiv ℝ (T'.uL k u) 0 := by
      have h :=
        (TowerEstimates.TowerData.site_gradients_traceless T' (k + 1) (by omega) t₁
            hwfc (fun _ ↦ hwfk)
        (fun _ ↦ by rw [hinc]; exact hink) (fun h1 ↦ absurd h1 (by omega))).2.1 u
          (by rw [hinc]; exact huk)
      have h2 := h.1
      simp only [Nat.add_sub_cancel] at h2
      exact h2.symm
    set Gu : R2 →L[ℝ] R2 := fderiv ℝ (T'.uL k u) 0
    set P' : R2 →L[ℝ] R2 := ContinuousLinearMap.smulRight (innerSL ℝ û) (perp û)
    set E : R2 →L[ℝ] R2 := Gu - (T'.Omega k u) • P' with hE
    have hEn : ‖E‖ ≤ T'.epsJ Cε k * T'.sigmaFlat k := by
      have h := hJk.vel; rw [hxis] at h; exact h
    have hGdec : Gu = E + (T'.Omega k u) • P' := by rw [hE]; abel
    have hP'a : ∀ x, P' x = inner ℝ û x • perp û := reduced_dressed_prefix_aux_eps23_P û
    have hG11 : inner ℝ û (Gu û) - inner ℝ (perp û) (Gu (perp û)) =
        inner ℝ û (E û) - inner ℝ (perp û) (E (perp û)) := by
      rw [hGdec]
      simp only [add_apply, smul_apply, hP'a, inner_add_right,
        inner_smul_right, hûû, hûp, one_smul, zero_smul, smul_zero, inner_zero_right]
      ring
    have hG21 : inner ℝ (perp û) (Gu û) = T'.Omega k u + inner ℝ (perp û) (E û) := by
      rw [hGdec]
      simp only [add_apply, smul_apply, hP'a, inner_add_right,
        inner_smul_right, hûû, one_smul, hpp1]
      ring
    have hcr : |inner ℝ û (Gu (perp û))| ≤ T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^
        (-(1 / 2 : ℝ)) := by
      have h := hcross u hu
      unfold Tower.TowerData.LeverCross at h
      rw [hxis] at h
      exact h
    have hjets' : ∀ i < k, SiteJetBounds T' (T'.epsJ Cε) i u := fun i hi ↦ hjets i hi.le
    have hErn := (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) k u hjets').1
    set Er : R2 →L[ℝ] R2 := T'.Dlt k u - TowerEstimates.TowerData.DM T' k u with hEr_def
    have hA0dec : A₀ u = TowerEstimates.TowerData.DM T' k u + Er := by cas
    have hJop : ∀ x : R2, Jop x = perp x := TowerEstimates.classM_rates_J_aux
    have hsw : ∀ y : R2, inner ℝ û (perp y) = -inner ℝ y (perp û) := fun y ↦ by
      rw [real_inner_comm, inner_perp_left]
    have hsw2 : ∀ y : R2, inner ℝ (perp û) (perp y) = inner ℝ y û := fun y ↦ by
      rw [reduced_dressed_prefix_aux_eps23_pp, real_inner_comm]
    have hDMa : ∀ x y : R2, inner ℝ x (TowerEstimates.TowerData.DM T' k u y) =
        deriv T'.ψ u * inner ℝ x (perp y) +
        ∑ i ∈ Finset.range k, T'.Omega i u *
          (inner ℝ (unitVec (T'.xi i u)) y * inner ℝ x (perp (unitVec (T'.xi i u)))) := by
      intro x y
      simp only [TowerEstimates.TowerData.DM, TowerEstimates.TowerData.OmegaS,
          classMGradient, add_apply,
        smul_apply, sum_apply, reduced_dressed_prefix_aux_eps23_P, hJop,
        inner_add_right, inner_smul_right, inner_sum]
    have hDM11 : inner ℝ û (TowerEstimates.TowerData.DM T' k u û) -
        inner ℝ (perp û) (TowerEstimates.TowerData.DM T' k u (perp û)) =
        ∑ i ∈ Finset.range k, -(T'.Omega i u * (2 * inner ℝ (unitVec (T'.xi i u)) û *
          inner ℝ (unitVec (T'.xi i u)) (perp û))) := by
      rw [hDMa, hDMa, perp_perp]
      simp only [inner_neg_right, hûp, hpû, hsw, hsw2, neg_zero, mul_zero, zero_add]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (perp û) (unitVec (T'.xi i u))]
      ring
    have hDM12 : inner ℝ û (TowerEstimates.TowerData.DM T' k u (perp û)) +
        inner ℝ (perp û) (TowerEstimates.TowerData.DM T' k u û) =
        ∑ i ∈ Finset.range k, T'.Omega i u * (inner ℝ (unitVec (T'.xi i u)) û ^ 2 -
          inner ℝ (unitVec (T'.xi i u)) (perp û) ^ 2) := by
      rw [hDMa, hDMa, perp_perp]
      simp only [inner_neg_right, hûû, hpp1, hsw, hsw2]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      have h0 : deriv T'.ψ u * -1 + deriv T'.ψ u * 1 = 0 := by ring
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (perp û) (unitVec (T'.xi i u))]
      ring
    have hent : ∀ (M : R2 →L[ℝ] R2) (x y : R2), ‖x‖ = 1 → ‖y‖ = 1 → |inner ℝ x (M y)| ≤ ‖M‖ :=
      fun M x y hx hy ↦ reduced_dressed_prefix_aux_eps23_entry M x y hx hy
    have hvi : ∀ i ∈ Finset.range k, inner ℝ (unitVec (T'.xi i u)) û ^ 2 +
        inner ℝ (unitVec (T'.xi i u)) (perp û) ^ 2 = 1 := by
      intro i hi
      have hv1 : ‖unitVec (T'.xi i u)‖ = 1 :=
        Tower.frame2D_facts_aux_unit_norm _ (hxi0 i (Finset.mem_range.1 hi).le)
      have hex := Tower.frame2D_facts_aux_expand û (unitVec (T'.xi i u)) hû1
      have hns := Tower.frame2D_facts_aux_normsq_expand û hû1 (inner ℝ û (unitVec (T'.xi i u)))
        (inner ℝ (perp û) (unitVec (T'.xi i u)))
      rw [← hex, hv1] at hns
      rw [real_inner_comm (unitVec (T'.xi i u)) û,
          real_inner_comm (unitVec (T'.xi i u)) (perp û), one_pow] at hns
      linarith
    obtain ⟨hs1, hs2, hs3, hs4⟩ := reduced_dressed_prefix_aux_eps23_scale (A₁ u - A₀ u) (wf u) hwu
    obtain ⟨ha1, ha2, ha3, ha4⟩ := reduced_dressed_prefix_aux_eps23_scale (A₀ u) (wf u) hwu
    have hT25u : T25 u = ‖wf u‖ ^ 2 * ((inner ℝ û (E û) - inner ℝ (perp û) (E (perp û))) +
        (∑ i ∈ Finset.range k, -(T'.Omega i u * (2 * inner ℝ (unitVec (T'.xi i u)) û *
          inner ℝ (unitVec (T'.xi i u)) (perp û))) +
         (inner ℝ û (Er û) - inner ℝ (perp û) (Er (perp û))))) := by
      change (inner ℝ (wf u) ((A₁ u - A₀ u) (wf u)) -
          inner ℝ (perp (wf u)) ((A₁ u - A₀ u) (perp (wf u))))
        + (inner ℝ (wf u) (A₀ u (wf u)) - inner ℝ (perp (wf u)) (A₀ u (perp (wf u)))) = _
      rw [hs1, hs2, ha1, ha2, hsplit, hA0dec]
      simp only [add_apply, inner_add_right]
      rw [← hG11, ← hDM11]
      ring
    have hRpos : (0 : ℝ) < ‖wf u‖ ^ 2 := by positivity
    have e1 := hent E û û hû1 hû1
    have e2 := hent E (perp û) (perp û) hp1 hp1
    have e3 := hent Er û û hû1 hû1
    have e4 := hent Er (perp û) (perp û) hp1 hp1
    have e5 := hent E (perp û) û hp1 hû1
    have e6 := hent Er û (perp û) hû1 hp1
    have e7 := hent Er (perp û) û hp1 hû1
    have hEr2 : 2 * ‖Er‖ ≤ ∑ i ∈ Finset.range k, 2 * T'.epsJ Cε i * T'.sigmaFlat i := by
      have : ∑ i ∈ Finset.range k, 2 * T'.epsJ Cε i * T'.sigmaFlat i =
          2 * ∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.sigmaFlat i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this]; linarith
    have hsum1 : |∑ i ∈ Finset.range k, -(T'.Omega i u * (2 * inner ℝ (unitVec (T'.xi i u)) û *
        inner ℝ (unitVec (T'.xi i u)) (perp û)))| ≤
        ∑ i ∈ Finset.range k, |T'.Omega i u| * |2 * inner ℝ (unitVec (T'.xi i u)) û *
          inner ℝ (unitVec (T'.xi i u)) (perp û)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [abs_neg, abs_mul, mul_assoc]
    have hsum2 : |∑ i ∈ Finset.range k, T'.Omega i u * (inner ℝ (unitVec (T'.xi i u)) û ^ 2 -
        inner ℝ (unitVec (T'.xi i u)) (perp û) ^ 2)| ≤ ∑ i ∈ Finset.range k, |T'.Omega i u| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [abs_mul]
      have h1 := hvi i hi
      have h2 : |inner ℝ (unitVec (T'.xi i u)) û ^ 2 -
          inner ℝ (unitVec (T'.xi i u)) (perp û) ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg (inner ℝ (unitVec (T'.xi i u)) û),
          sq_nonneg (inner ℝ (unitVec (T'.xi i u)) (perp û))]
      calc |T'.Omega i u| * |_| ≤ |T'.Omega i u| * 1 := by gcongr
        _ = |T'.Omega i u| := mul_one _
    have hΛu : |Λf u| * T'.varpiS k ≤ 2 * T'.epsJ Cε k * T'.sigmaFlat k +
        ∑ i ∈ Finset.range k, (|T'.Omega i u| *
            |2 * inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) *
              inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| +
          2 * T'.epsJ Cε i * T'.sigmaFlat i) := by
      have hval : |Λf u| * T'.varpiS k = |(inner ℝ û (E û) - inner ℝ (perp û) (E (perp û))) +
          (∑ i ∈ Finset.range k, -(T'.Omega i u * (2 * inner ℝ (unitVec (T'.xi i u)) û *
            inner ℝ (unitVec (T'.xi i u)) (perp û))) +
           (inner ℝ û (Er û) - inner ℝ (perp û) (Er (perp û))))| := by
        change |-(T25 u) / (‖wf u‖ ^ 2 * T'.varpiS k)| * T'.varpiS k = _
        rw [hT25u, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hϖpos, abs_of_pos hRpos,
          mul_div_mul_left _ _ hRu, div_mul_cancel₀ _ hϖ0]
      rw [hval, hûeq, Finset.sum_add_distrib]
      have t1 := abs_add_le (inner ℝ û (E û) - inner ℝ (perp û) (E (perp û)))
        ((∑ i ∈ Finset.range k, -(T'.Omega i u * (2 * inner ℝ (unitVec (T'.xi i u)) û *
            inner ℝ (unitVec (T'.xi i u)) (perp û)))) +
          (inner ℝ û (Er û) - inner ℝ (perp û) (Er (perp û))))
      have t2 :=
        abs_add_le (∑ i ∈ Finset.range k, -(T'.Omega i u * (2 * inner ℝ (unitVec (T'.xi i u)) û *
            inner ℝ (unitVec (T'.xi i u)) (perp û)))) (inner ℝ û (Er û) -
              inner ℝ (perp û) (Er (perp û)))
      have t3 := abs_sub (inner ℝ û (E û)) (inner ℝ (perp û) (E (perp û)))
      have t4 := abs_sub (inner ℝ û (Er û)) (inner ℝ (perp û) (Er (perp û)))
      linarith
    have hCu : T'.childC k u = ψ₀ * (Nf u / Df u) := hCeq u ⟨hink.trans huk.1, huk.2⟩
    have hrawu := reduced_dressed_prefix_aux_sweep_alg (ξf u) (wf u) (A₀ u) (A₁ u) hDu
    have hηu : ηf u * T'.varpiS k = ψ₀ * (inner ℝ (perp û) (E û) +
        (inner ℝ û (A₀ u (perp û)) + inner ℝ (perp û) (A₀ u û))) -
        T'.childC k u ^ 2 * inner ℝ û (Gu (perp û)) / ψ₀ := by
      have hη : ηf u = ψ₀ * raw u / T'.varpiS k -
          (T'.Omega k u - T'.Omega k (T'.manStart (k + 1))) / σ -
        (-(T25 u) / (‖wf u‖ ^ 2 * T'.varpiS k)) * T'.childC k u := rfl
      have hT : T25 u = (inner ℝ (wf u) ((A₁ u - A₀ u) (wf u)) -
          inner ℝ (perp (wf u)) ((A₁ u - A₀ u) (perp (wf u))))
        + (inner ℝ (wf u) (A₀ u (wf u)) - inner ℝ (perp (wf u)) (A₀ u (perp (wf u)))) := rfl
      have hr' : raw u = ((-(inner ℝ (ξf u) (A₁ u (wf u))) - inner ℝ (A₀ u (ξf u)) (wf u)) * Df u
        - Nf u * (inner ℝ (ξf u) (A₁ u (perp (wf u))) - inner ℝ (A₀ u (perp (ξf u))) (wf u))) /
          Df u ^ 2 := rfl
      rw [hη, hT, hr', hrawu, hCu, hΩms, hs1, hs2, hs3, hs4, ha1, ha2, ha3, ha4, hsplit, hG21, hϖ]
      rw [show inner ℝ (ξf u) (wf u) = Nf u from rfl,
          show inner ℝ (perp (ξf u)) (wf u) = Df u from rfl,
        show unitVec (wf u) = û from rfl]
      field_simp
      ring
    have hC2 : T'.childC k u ^ 2 ≤ 49 := by cega
    have hT4 : |inner ℝ û (A₀ u (perp û)) + inner ℝ (perp û) (A₀ u û)| ≤
        ∑ i ∈ Finset.range k, (|T'.Omega i u| + 2 * T'.epsJ Cε i * T'.sigmaFlat i) := by
      rw [hA0dec, Finset.sum_add_distrib]
      simp only [add_apply, inner_add_right]
      rw [show inner ℝ û (TowerEstimates.TowerData.DM T' k u (perp û)) + inner ℝ û (Er (perp û)) +
          (inner ℝ (perp û) (TowerEstimates.TowerData.DM T' k u û) + inner ℝ (perp û) (Er û)) =
          (inner ℝ û (TowerEstimates.TowerData.DM T' k u (perp û)) +
            inner ℝ (perp û) (TowerEstimates.TowerData.DM T' k u û)) +
          (inner ℝ û (Er (perp û)) + inner ℝ (perp û) (Er û)) by ring, hDM12]
      have t1 :=
        abs_add_le (∑ i ∈ Finset.range k, T'.Omega i u * (inner ℝ (unitVec (T'.xi i u)) û ^ 2 -
          inner ℝ (unitVec (T'.xi i u)) (perp û) ^ 2)) (inner ℝ û (Er (perp û)) +
            inner ℝ (perp û) (Er û))
      have t2 := abs_add_le (inner ℝ û (Er (perp û))) (inner ℝ (perp û) (Er û))
      linarith
    have hηb : |ηf u| * T'.varpiS k ≤ ψ₀ * (T'.epsJ Cε k * T'.sigmaFlat k +
        ∑ i ∈ Finset.range k, (|T'.Omega i u| + 2 * T'.epsJ Cε i * T'.sigmaFlat i)) +
        49 * (T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ))) / ψ₀ := by
      rw [← abs_of_pos hϖpos, ← abs_mul, hηu]
      have t1 :=
        abs_sub (ψ₀ * (inner ℝ (perp û) (E û) +
            (inner ℝ û (A₀ u (perp û)) + inner ℝ (perp û) (A₀ u û))))
        (T'.childC k u ^ 2 * inner ℝ û (Gu (perp û)) / ψ₀)
      have t2 : |ψ₀ * (inner ℝ (perp û) (E û) +
          (inner ℝ û (A₀ u (perp û)) + inner ℝ (perp û) (A₀ u û)))| ≤
          ψ₀ * (T'.epsJ Cε k * T'.sigmaFlat k +
            ∑ i ∈ Finset.range k, (|T'.Omega i u| + 2 * T'.epsJ Cε i * T'.sigmaFlat i)) := by
        rw [abs_mul, abs_of_pos hψ₀]
        refine mul_le_mul_of_nonneg_left ?_ hψ₀.le
        exact (abs_add_le _ _).trans (add_le_add (e5.trans hEn) hT4)
      have t3 : |T'.childC k u ^ 2 * inner ℝ û (Gu (perp û)) / ψ₀| ≤
          49 * (T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ))) / ψ₀ := by
        rw [abs_div, abs_mul, abs_of_pos hψ₀, abs_of_nonneg (sq_nonneg _)]
        exact div_le_div_of_nonneg_right (mul_le_mul hC2 hcr (abs_nonneg _) (by norm_num)) hψ₀.le
      linarith
    have hΛfin : |Λf u| ≤ (if k = 1 then 3.0e-4 else 3.5e-12) :=
      le_of_mul_le_mul_right (hΛu.trans hlin) hϖpos
    have hηfin : |ηf u| ≤ (if k = 1 then 5e-11 else 6e-12) :=
      le_of_mul_le_mul_right (hηb.trans hadd) hϖpos
    constructor
    · intro hk1
      rw [ite_eq_left hk1] at hΛfin hηfin
      exact ⟨hΛfin, hηfin⟩
    · intro hk2
      have hk1 : ¬ k = 1 := by omega
      rw [ite_eq_right hk1] at hΛfin hηfin
      exact ⟨hΛfin, hηfin⟩
  · intro u _
    have hϖ0 : T'.varpiS k ≠ 0 := hϖpos.ne'
    have hos : T'.ofSlow k (T'.slow k u) = u := by
      change T'.manStart (k + 1) + T'.varpiS k * (u - T'.manStart (k + 1)) / T'.varpiS k = u
      rw [mul_div_cancel_left₀ _ hϖ0]; ring
    refine ⟨?_, ?_⟩
    · simp only [hΛf, hT25, hA₀, hA₁, hwf_def, TowerData.realLam, hos]
    · simp only [hηf, hΛf, hT25, hraw, hNf, hDf, hξf, hwf_def, hA₀, hA₁, hψ₀_def, hσ_def,
          TowerData.realEta,
        TowerData.realRaw, TowerData.realLam, hos]

/-- The derivative of `δ tanh ((x - c) / δ)`. -/
private theorem contDiff_one_extend_Icc_aux_tanh (c δ : ℝ) (hδ : δ ≠ 0) (x : ℝ) :
    HasDerivAt (fun x ↦ δ * Real.tanh ((x - c) / δ)) (1 / Real.cosh ((x - c) / δ) ^ 2) x := by
  have h1 : HasDerivAt (fun x ↦ (x - c) / δ) (1 / δ) x :=
    ((hasDerivAt_id x).sub_const c).div_const δ
  have htanh : ∀ y : ℝ, HasDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
    intro y
    have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hc
    have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    refine h.congr_deriv ?_
    have hsq := Real.cosh_sq y
    field_simp
    nlinarith [hsq]
  have h := ((htanh _).comp x h1).const_mul δ
  refine h.congr_deriv ?_
  field_simp

/-- A `C^1` function on `[a, b]` extends to a `C^1` function on the line that stays within `μ` of
its end values outside the interval. -/
theorem contDiff_one_extend_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ EqOn g f (Icc a b) ∧
      (∀ s, s ≤ a → |g s - f a| ≤ μ) ∧ (∀ s, b ≤ s → |g s - f b| ≤ μ) := by
  have hU := uniqueDiffOn_Icc hab
  set f' : ℝ → ℝ := derivWithin f (Icc a b)
  have hf'c : ContinuousOn f' (Icc a b) := hf.continuousOn_derivWithin hU le_rfl
  have hfd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := fun x hx ↦
    (hf.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hfc : ContinuousOn f (Icc a b) := hf.continuousOn
  set K : ℝ := |f' a| + |f' b| + 1
  have hKpos : 0 < K := by positivity
  set δ : ℝ := μ / K with hδ
  have hδpos : 0 < δ := div_pos hμ hKpos
  have hδa : |f' a| * δ ≤ μ := by
    rw [hδ, mul_div_assoc', div_le_iff₀ hKpos]; nlinarith [abs_nonneg (f' a), abs_nonneg (f' b)]
  have hδb : |f' b| * δ ≤ μ := by
    rw [hδ, mul_div_assoc', div_le_iff₀ hKpos]; nlinarith [abs_nonneg (f' a), abs_nonneg (f' b)]
  set P : ℝ → ℝ := fun s ↦ (projIcc a b hab.le s : ℝ) with hP
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPmem : ∀ s, P s ∈ Icc a b := fun s ↦ (projIcc a b hab.le s).2
  have hPid : ∀ s ∈ Icc a b, P s = s := fun s hs ↦ by simp only [hP, projIcc_of_mem hab.le hs]
  have hPa : ∀ s, s ≤ a → P s = a := fun s hs ↦ by simp only [hP, projIcc_of_le_left hab.le hs]
  have hPb : ∀ s, b ≤ s → P s = b := fun s hs ↦ by simp only [hP, projIcc_of_right_le hab.le hs]
  set φ : ℝ → ℝ := fun s ↦ 1 / Real.cosh ((s - P s) / δ) ^ 2 with hφ
  have hφc : Continuous φ := by
    refine continuous_const.div
        ((Real.continuous_cosh.comp ((continuous_id.sub hPc).div_const δ)).pow 2) ?_
    intro s; exact pow_ne_zero 2 (Real.cosh_pos _).ne'
  set h : ℝ → ℝ := fun s ↦ f' (P s) * φ s with hh
  have hhc : Continuous h := (hf'c.comp_continuous hPc hPmem).mul hφc
  set g : ℝ → ℝ := fun s ↦ f a + ∫ x in a..s, h x
  have hgd : ∀ s, HasDerivAt g (h s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable _ _)
      hhc.stronglyMeasurable.stronglyMeasurableAtFilter hhc.continuousAt).const_add (f a)
  have hderiv : deriv g = h := funext fun s ↦ (hgd s).deriv
  refine ⟨g, contDiff_one_iff_deriv.2 ⟨fun s ↦ (hgd s).differentiableAt,
      by rw [hderiv]; exact hhc⟩, ?_, ?_, ?_⟩
  · intro s hs
    have hhs : ∀ x ∈ Icc a s, h x = f' x := fun x hx ↦ by
      have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.trans hs.2⟩
      simp only [hh, hφ, hPid x hx', sub_self, zero_div, Real.cosh_zero, one_pow, div_one, mul_one]
    have hI : ∫ x in a..s, h x = f s - f a := by
      rw [intervalIntegral.integral_congr fun x hx ↦ hhs x (by rwa [uIcc_of_le hs.1] at hx)]
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by rw [uIcc_of_le hs.1]; exact hfc.mono (Icc_subset_Icc_right hs.2))
        (fun x hx ↦ ?_) ((hf'c.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
      rw [min_eq_left hs.1, max_eq_right hs.1] at hx
      have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.le.trans hs.2⟩
      exact ((hfd x hxI).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le hs.2))).hasDerivWithinAt
    change f a + ∫ x in a..s, h x = f s
    rw [hI]; ring
  · intro s hs
    have hhx : ∀ x ∈ uIcc a s, h x = f' a * (1 / Real.cosh ((x - a) / δ) ^ 2) := fun x hx ↦ by
      rw [uIcc_of_ge hs] at hx
      simp only [hh, hφ, hPa x hx.2]
    have hF := contDiff_one_extend_Icc_aux_tanh a δ hδpos.ne'
    have hI : ∫ x in a..s, h x = f' a * (δ * Real.tanh ((s - a) / δ)) := by
      rw [intervalIntegral.integral_congr hhx, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)]
      · simp
      · exact (continuous_const.div
            ((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const δ)).pow 2)
          fun x ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').intervalIntegrable _ _
    have hval : g s - f a = f' a * (δ * Real.tanh ((s - a) / δ)) := by
      change f a + _ - f a = _; rw [hI]; ring
    rw [hval, abs_mul, abs_mul, abs_of_pos hδpos]
    have ht : |Real.tanh ((s - a) / δ)| ≤ 1 :=
      abs_le.2 ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    calc |f' a| * (δ * |Real.tanh ((s - a) / δ)|) ≤ |f' a| * (δ * 1) := by gcongr
      _ = |f' a| * δ := by ring
      _ ≤ μ := hδa
  · intro s hs
    have hgb : g b = f b := by
      have hhs : ∀ x ∈ Icc a b, h x = f' x := fun x hx ↦ by
        simp only [hh, hφ, hPid x hx, sub_self, zero_div, Real.cosh_zero, one_pow, div_one, mul_one]
      have hI : ∫ x in a..b, h x = f b - f a := by
        rw [intervalIntegral.integral_congr fun x hx ↦ hhs x (by rwa [uIcc_of_le hab.le] at hx)]
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
            (by rw [uIcc_of_le hab.le]; exact hfc)
          (fun x hx ↦ ?_) (hf'c.intervalIntegrable_of_Icc hab.le)
        rw [min_eq_left hab.le, max_eq_right hab.le] at hx
        exact ((hfd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
      change f a + ∫ x in a..b, h x = f b
      rw [hI]; ring
    have hhx : ∀ x ∈ uIcc b s, h x = f' b * (1 / Real.cosh ((x - b) / δ) ^ 2) := fun x hx ↦ by
      rw [uIcc_of_le hs] at hx
      simp only [hh, hφ, hPb x hx.1]
    have hF := contDiff_one_extend_Icc_aux_tanh b δ hδpos.ne'
    have hsplit : g s - g b = ∫ x in b..s, h x := by
      change (f a + ∫ x in a..s, h x) - (f a + ∫ x in a..b, h x) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hhc.intervalIntegrable a b)
          (hhc.intervalIntegrable b s)]
      ring
    have hI : ∫ x in b..s, h x = f' b * (δ * Real.tanh ((s - b) / δ)) := by
      rw [intervalIntegral.integral_congr hhx, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)]
      · simp
      · exact (continuous_const.div
            ((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const δ)).pow 2)
          fun x ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').intervalIntegrable _ _
    have hval : g s - f b = f' b * (δ * Real.tanh ((s - b) / δ)) := by rw [← hgb, hsplit, hI]
    rw [hval, abs_mul, abs_mul, abs_of_pos hδpos]
    have ht : |Real.tanh ((s - b) / δ)| ≤ 1 :=
      abs_le.2 ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    calc |f' b| * (δ * |Real.tanh ((s - b) / δ)|) ≤ |f' b| * (δ * 1) := by gcongr
      _ = |f' b| * δ := by ring
      _ ≤ μ := hδb

/-- The reduced state of a partial run on its manoeuvre solves the dressed reduced equation for a
`C^1` dressing in the realised Big box at `k = 1` and in the realised Small box for `k ≥ 2`, given
the fan and level budgets. -/
theorem reduced_dressed_prefix {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State Cg k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁)
    (hms : T'.manStart (k + 1) ≤ t₁)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ₀' : T'.psi0 (k + 1) < Real.pi / 2)
    (hlevel : ∀ u ∈ Icc (T.t k) t₁, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u))
    (hwfc : (T'.bg (k + 1) t₁).WellFormed) (hA4c : 0 < T'.Aflat4 (k + 1))
    (hτ : ∀ u ∈ Icc (T.t k) t₁, |T'.tauTilt k u| < Real.pi / 2)
    (hbud : ManoeuvreBudget Cε T' k (T'.manStart (k + 1)) t₁)
    (hcross : ∀ u ∈ Icc (T'.manStart (k + 1)) t₁, T'.LeverCross (T'.epsJ Cε) k u)
    (hfan : ManoeuvreFan Cε T' k (T'.manStart (k + 1)) t₁)
    (hlvl : ManoeuvreLevel Cε T' k (T'.manStart (k + 1)) t₁) :
    ∃ d : Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧ (2 ≤ k → d.InRealizedSmallBox) ∧
      SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦ T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
        (T'.zOf k) 0 (T'.slow k t₁) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨htk, htms, hink, hinc, hrampk, hN, hA4k, hA4c, hwfk, hwfc, ⟨Rk, hKk⟩,
      ⟨Rc, hKc⟩, hxik, hΘ, hφ, hAms⟩ :=
    reduced_dressed_prefix_aux_facts Cg Cε T T' k hk hS c βnext t₁ hrun hms hrec hwfc hA4c hτ
  set ms := T'.manStart (k + 1)
  set ψ₀ := T'.psi0 (k + 1)
  set σ := Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hσ2 : σ ^ 2 = κ * T'.Agrad k ms := Real.sq_sqrt (mul_pos hκ hAms).le
  have hϖ : T'.varpiS k = ψ₀ * σ := rfl
  have hϖpos : 0 < T'.varpiS k := by rw [hϖ]; exact mul_pos hψ₀ hσpos
  have hψ0 : ψ₀ ≠ 0 := hψ₀.ne'
  set S := T'.slow k t₁
  have hSeq : S = T'.varpiS k * (t₁ - ms) := rfl
  have hofs : ∀ s, T'.ofSlow k s = ms + s / T'.varpiS k := fun s ↦ rfl
  have htk' : T'.t k ≤ ms := by rw [htk]; exact htms.le
  rcases eq_or_lt_of_le hms with hdeg | hlt
  · have hS00 : S = 0 := by rw [hSeq, ← hdeg]; simp
    refine ⟨Dressing.trivial,
        ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩,
      fun _ ↦ ⟨fun s ↦ by norm_num [Dressing.trivial], fun s ↦ by
        norm_num [Dressing.trivial], fun s ↦ by norm_num [Dressing.trivial],
        fun s ↦ by norm_num [Dressing.trivial], fun s ↦ by norm_num [Dressing.trivial]⟩,
      fun _ ↦ ⟨fun s ↦ by norm_num [Dressing.trivial], fun s ↦ by
        norm_num [Dressing.trivial], fun s ↦ by norm_num [Dressing.trivial],
        fun s ↦ by norm_num [Dressing.trivial], fun s ↦ by norm_num [Dressing.trivial]⟩, ?_, ?_⟩
    · rw [hS00, Icc_self]; exact continuousOn_singleton _ _
    · intro s hs; rw [hS00] at hs; exact absurd hs.1 (not_lt.2 hs.2.le)
  have hSpos : 0 < S := by rw [hSeq]; exact mul_pos hϖpos (by linarith)
  have ht_mem : ∀ s ∈ Icc 0 S, T'.ofSlow k s ∈ Icc ms t₁ := by
    intro s hs
    rw [hofs]
    constructor
    · have : 0 ≤ s / T'.varpiS k := div_nonneg hs.1 hϖpos.le
      linarith
    · have : s / T'.varpiS k ≤ t₁ - ms := by
        rw [div_le_iff₀ hϖpos]; rw [hSeq] at hs; linarith [hs.2]
      linarith
  have ht_mem' : ∀ s ∈ Ioo 0 S, T'.ofSlow k s ∈ Ioo ms t₁ := by grind
  have hIcc_sub : Icc ms t₁ ⊆ Icc (T'.t k) t₁ := Icc_subset_Icc htk' le_rfl
  have hIcc_subT : Icc ms t₁ ⊆ Icc (T.t k) t₁ := by rw [← htk]; exact hIcc_sub
  have hder_of : ∀ s, HasDerivAt (T'.ofSlow k) (T'.varpiS k)⁻¹ s := by
    intro s
    have h := ((hasDerivAt_id s).div_const (T'.varpiS k)).const_add ms
    simp only [one_div] at h
    exact h
  have hmaps : MapsTo (T'.ofSlow k) (Icc 0 S) (Icc (T'.t k) t₁) := fun s hs ↦ hIcc_sub (ht_mem s hs)
  have hofC : ContDiff ℝ 1 (T'.ofSlow k) := by
    have : T'.ofSlow k = fun s ↦ ms + s / T'.varpiS k := funext hofs
    rw [this]; exact contDiff_const.add (contDiff_id.div_const _)
  obtain ⟨hAC, hΩC, hξkC, hξcC, hGC, hCC, hgrC, hwhC⟩ :=
    reduced_dressed_prefix_aux_smooth T' k hk t₁ (by linarith) Rk hKk hwfk Rc hKc hwfc hink
      hN hrampk hxik hΘ
      (fun u hu ↦ by
        have hl := hlevel u (by rw [← htk]; exact hu)
        have hw : T'.xiN k u ≠ 0 := by
          intro h0; rw [h0, inner_zero_right] at hl; exact lt_irrefl _ hl
        rw [inner_smul_right]
        exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hw)) hl.ne')
  have hlev := reduced_dressed_prefix_aux_lever T' k hk hκ t₁ Rk hKk hwfk hA4k hN hrampk hxik hΘ hφ
  have hchild := reduced_dressed_prefix_aux_child T' k t₁ Rc hKc
  have heps1 := reduced_dressed_prefix_aux_eps1 Cg Cε T T' k hk hS c βnext t₁ hrun hms hrec
      hlevel hwfc hA4c hτ hfan
  have hlampos : 0 < T'.levelScale k := by
    unfold Tower.TowerData.levelScale
    refine div_pos hσpos (mul_pos (Real.sqrt_pos.2 (mul_pos hκ hA4c)) ?_)
    have hl := hlevel ms (by rw [← htk]; exact ⟨htk', hms⟩)
    have hw : T'.xiN k ms ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hl; exact lt_irrefl _ hl
    rw [inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) hl
  set lam : ℝ := T'.levelScale k
  have heps23 := reduced_dressed_prefix_aux_eps23 Cg Cε T T' k hk hS c βnext t₁ hrun hms hrec hψ₀
      hlevel hwfc hA4c hτ hfan hlvl hcross
  obtain ⟨_, Λf, ηf, hΛC, hηC, hsweepI, hsweepB, -⟩ :=
    reduced_dressed_prefix_aux_sweep Cg Cε T T' k hk hS c βnext t₁ hrun hms hrec hψ₀ hψ₀' hlevel
      hwfc hA4c hτ hbud hcross
  set est1 : ℝ := if k = 1 then 0.0014 else 7.36e-4 with hest1
  set box1 : ℝ := if k = 1 then 0.0015 else 0.0008 with hbox1
  set estΛ : ℝ := if k = 1 then 3.0e-4 else 3.5e-12 with hestΛ
  set boxΛ : ℝ := if k = 1 then 0.00032 else 4e-12 with hboxΛ
  set estη : ℝ := if k = 1 then 5e-11 else 6e-12 with hestη
  set boxη : ℝ := 1e-10 with hboxη
  have hμ1 : 0 < box1 - est1 := by rw [hbox1, hest1]; split_ifs <;> norm_num
  have hμΛ : 0 < boxΛ - estΛ := by rw [hboxΛ, hestΛ]; split_ifs <;> norm_num
  have hμη : 0 < boxη - estη := by rw [hboxη, hestη]; split_ifs <;> norm_num
  set σc : ℝ := (T'.bg (k + 1) t₁).sigma κ
  set aT : ℝ → ℝ := fun u ↦ -(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u)) /
    (‖T'.xiN (k + 1) u‖ ^ 2 * T'.Aflat4 (k + 1)) with haT
  set DT : ℝ → ℝ := fun u ↦
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) with hDT
  set f1 : ℝ → ℝ := fun s ↦ T'.Agrad k (T'.ofSlow k s) / T'.Agrad k ms - 1 with hf1
  set f2 : ℝ → ℝ := fun s ↦ σc * aT (T'.ofSlow k s) * feedDen ψ₀ (T'.childC k (T'.ofSlow k s)) /
    (ψ₀ * lam * T'.varpiS k) - 1 with hf2
  set f3 : ℝ → ℝ := fun s ↦ ψ₀ * lam * σc * DT (T'.ofSlow k s) / T'.varpiS k - 1 with hf3
  set f4 : ℝ → ℝ := fun s ↦ Λf (T'.ofSlow k s) with hf4
  set f5 : ℝ → ℝ := fun s ↦ ηf (T'.ofSlow k s) with hf5
  have hE1 : ∀ s ∈ Icc 0 S, |f1 s| ≤ est1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := heps1 _ (ht_mem s hs)
    rw [hest1]; split_ifs with hk1
    · exact h1 hk1
    · exact h2 (by omega)
  have hE23 : ∀ s ∈ Icc 0 S, |f2 s| ≤ est1 ∧ |f3 s| ≤ est1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := heps23 _ (ht_mem s hs)
    rw [hest1]; split_ifs with hk1
    · exact h1 hk1
    · exact h2 (by omega)
  have hE45 : ∀ s ∈ Icc 0 S, |f4 s| ≤ estΛ ∧ |f5 s| ≤ estη := by
    intro s hs
    obtain ⟨h1, h2⟩ := hsweepB _ (ht_mem s hs)
    rw [hestΛ, hestη]; split_ifs with hk1
    · exact h1 hk1
    · exact h2 (by omega)
  have hξk0 : ∀ u ∈ Icc ms t₁, T'.xiN k u ≠ 0 :=
    fun u hu ↦ hxik u ⟨hink.trans (hIcc_sub hu).1, hu.2⟩
  have hξc0 : ∀ u ∈ Icc ms t₁, T'.xiN (k + 1) u ≠ 0 := by
    intro u hu h0
    have hl := hlevel u (hIcc_subT hu)
    rw [h0] at hl
    simp [perp] at hl
  have hDpos : ∀ u ∈ Icc ms t₁, 0 < DT u := by
    intro u hu
    have hl := hlevel u (hIcc_subT hu)
    simp only [hDT, inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hξk0 u hu))) hl
  have hmaps' : MapsTo (T'.ofSlow k) (Icc 0 S) (Icc ms t₁) := ht_mem
  have hofD : ContDiffOn ℝ 1 (T'.ofSlow k) (Icc 0 S) := hofC.contDiffOn
  have hperpC : ContDiff ℝ 1 (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : ContDiff ℝ 1 (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    have h0 : ContDiff ℝ 1 (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  have hξkS := hξkC.comp hofD hmaps
  have hξcS := hξcC.comp hofD hmaps
  have hGS := hGC.comp hofD hmaps
  have hCS := hCC.comp hofD hmaps
  have hf1C : ContDiffOn ℝ 1 f1 (Icc 0 S) :=
    ((hAC.comp hofD hmaps).div_const _).sub contDiffOn_const
  have haTS : ContDiffOn ℝ 1 (fun s ↦ aT (T'.ofSlow k s)) (Icc 0 S) := by
    simp only [haT]
    refine ((hperpC.comp_contDiffOn hξcS).inner ℝ hGS).neg.div
        ((hξcS.norm_sq ℝ).mul contDiffOn_const) ?_
    intro s hs
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hξc0 _ (ht_mem s hs)))) hA4c.ne'
  have hf2C : ContDiffOn ℝ 1 f2 (Icc 0 S) := by
    have hfd : ContDiffOn ℝ 1 (fun s ↦ feedDen ψ₀ (T'.childC k (T'.ofSlow k s))) (Icc 0 S) := by
      change ContDiffOn ℝ 1 (fun s ↦ ψ₀ ^ 2 + (T'.childC k (T'.ofSlow k s)) ^ 2) (Icc 0 S)
      exact contDiffOn_const.add (hCS.pow 2)
    exact (((contDiffOn_const.mul haTS).mul hfd).div_const _).sub contDiffOn_const
  have hDTS : ContDiffOn ℝ 1 (fun s ↦ DT (T'.ofSlow k s)) (Icc 0 S) := by
    simp only [hDT]
    refine (hperpC.comp_contDiffOn hξcS).inner ℝ (((hξkS.norm ℝ ?_).inv ?_).smul hξkS)
    · intro s hs; exact hξk0 _ (ht_mem s hs)
    · intro s hs; exact norm_ne_zero_iff.2 (hξk0 _ (ht_mem s hs))
  have hf3C : ContDiffOn ℝ 1 f3 (Icc 0 S) :=
    ((contDiffOn_const.mul hDTS).div_const _).sub contDiffOn_const
  have hf4C : ContDiffOn ℝ 1 f4 (Icc 0 S) := hΛC.comp hofD hmaps'
  have hf5C : ContDiffOn ℝ 1 f5 (Icc 0 S) := hηC.comp hofD hmaps'
  obtain ⟨g1, hg1C, hg1E, hg1L, hg1R⟩ := contDiff_one_extend_Icc hSpos hf1C hμ1
  obtain ⟨g2, hg2C, hg2E, hg2L, hg2R⟩ := contDiff_one_extend_Icc hSpos hf2C hμ1
  obtain ⟨g3, hg3C, hg3E, hg3L, hg3R⟩ := contDiff_one_extend_Icc hSpos hf3C hμ1
  obtain ⟨g4, hg4C, hg4E, hg4L, hg4R⟩ := contDiff_one_extend_Icc hSpos hf4C hμΛ
  obtain ⟨g5, hg5C, hg5E, hg5L, hg5R⟩ := contDiff_one_extend_Icc hSpos hf5C hμη
  have hbox : ∀ (f g : ℝ → ℝ) (est box : ℝ), est ≤ box → (∀ s ∈ Icc 0 S, |f s| ≤ est) →
      EqOn g f (Icc 0 S) →
      (∀ s, s ≤ 0 → |g s - f 0| ≤ box - est) → (∀ s, S ≤ s → |g s - f S| ≤ box - est) →
      ∀ s, |g s| ≤ box := by
    intro f g est box hle hf hE hL hR s
    have h0 := hf 0 ⟨le_rfl, hSpos.le⟩
    have hS1 := hf S ⟨hSpos.le, le_rfl⟩
    rcases lt_or_ge s 0 with h | h
    · have := hL s h.le
      calc |g s| = |(g s - f 0) + f 0| := by ring_nf
        _ ≤ |g s - f 0| + |f 0| := abs_add_le _ _
        _ ≤ (box - est) + est := add_le_add this h0
        _ = box := by ring
    · rcases le_or_gt s S with h' | h'
      · rw [hE ⟨h, h'⟩]; exact (hf s ⟨h, h'⟩).trans hle
      · have := hR s h'.le
        calc |g s| = |(g s - f S) + f S| := by ring_nf
          _ ≤ |g s - f S| + |f S| := abs_add_le _ _
          _ ≤ (box - est) + est := add_le_add this hS1
          _ = box := by ring
  have hle1 : est1 ≤ box1 := by linarith
  have hleΛ : estΛ ≤ boxΛ := by linarith
  have hleη : estη ≤ boxη := by linarith
  have hB1 := hbox f1 g1 est1 box1 hle1 hE1 hg1E hg1L hg1R
  have hB2 := hbox f2 g2 est1 box1 hle1 (fun s hs ↦ (hE23 s hs).1) hg2E hg2L hg2R
  have hB3 := hbox f3 g3 est1 box1 hle1 (fun s hs ↦ (hE23 s hs).2) hg3E hg3L hg3R
  have hB4 := hbox f4 g4 estΛ boxΛ hleΛ (fun s hs ↦ (hE45 s hs).1) hg4E hg4L hg4R
  have hB5 := hbox f5 g5 estη boxη hleη (fun s hs ↦ (hE45 s hs).2) hg5E hg5L hg5R
  refine ⟨⟨g1, g2, g3, g4, g5⟩, ⟨hg1C, hg2C, hg3C, hg4C, hg5C⟩, fun hk1 ↦ ?_, fun hk2 ↦
      ?_, ?_, fun s hs ↦ ?_⟩
  · have hb1 : box1 = 0.0015 := by rw [hbox1, ite_eq_left hk1]
    have hbΛ : boxΛ = 0.00032 := by rw [hboxΛ, ite_eq_left hk1]
    exact ⟨fun s ↦ hb1 ▸ hB1 s, fun s ↦ hb1 ▸ hB2 s, fun s ↦ hb1 ▸ hB3 s, fun s ↦
        hbΛ ▸ hB4 s, fun s ↦ hB5 s⟩
  · have hk1 : ¬ k = 1 := by omega
    have hb1 : box1 = 0.0008 := by rw [hbox1, ite_eq_right hk1]
    have hbΛ : boxΛ = 4e-12 := by rw [hboxΛ, ite_eq_right hk1]
    exact ⟨fun s ↦ hb1 ▸ hB1 s, fun s ↦ hb1 ▸ hB2 s, fun s ↦ hb1 ▸ hB3 s, fun s ↦
        hbΛ ▸ hB4 s, fun s ↦ hB5 s⟩
  · rw [continuousOn_pi]
    intro i
    fin_cases i
    · change ContinuousOn (fun s ↦ T'.childC k (T'.ofSlow k s)) (Icc 0 S)
      exact hCS.continuousOn
    · change ContinuousOn (fun s ↦ (T'.Omega k (T'.ofSlow k s) - T'.Omega k ms) / σ) (Icc 0 S)
      exact ((hΩC.comp hofD hmaps).continuousOn.sub continuousOn_const).div_const σ
    · change ContinuousOn (fun s ↦ T'.growth (k + 1) (T'.ofSlow k s)) (Icc 0 S)
      exact (hgrC.comp hofD hmaps).continuousOn
    · change ContinuousOn (fun s ↦ ψ₀ * lam * T'.whatD (k + 1) (T'.ofSlow k s)) (Icc 0 S)
      exact continuousOn_const.mul (hwhC.comp hofD hmaps).continuousOn
  · have hsI : s ∈ Icc 0 S := ⟨hs.1.le, hs.2.le⟩
    have huI : T'.ofSlow k s ∈ Ioo ms t₁ := ht_mem' s hs
    have huIcc : T'.ofSlow k s ∈ Icc ms t₁ := ⟨huI.1.le, huI.2.le⟩
    have huk : T'.ofSlow k s ∈ Ioo (T'.t k) t₁ := ⟨lt_of_le_of_lt htk' huI.1, huI.2⟩
    have huc : T'.ofSlow k s ∈ Ioo (T'.tIn (k + 1)) t₁ := by rw [hinc]; exact huk
    obtain ⟨hCd, hsplit⟩ := hsweepI _ huI
    have hΩd := hlev _ huk
    obtain ⟨hgrd, hwhd⟩ := hchild _ huc
    have hD0 : DT (T'.ofSlow k s) ≠ 0 := (hDpos _ huIcc).ne'
    have hfd0 : feedDen ψ₀ (T'.childC k (T'.ofSlow k s)) ≠ 0 := by unfold feedDen; positivity
    have hAms0 : T'.Agrad k ms ≠ 0 := hAms.ne'
    have hϖ0 : T'.varpiS k ≠ 0 := hϖpos.ne'
    have hq : torque ψ₀ (T'.tauTilt k (T'.ofSlow k s) / ψ₀) (T'.childC k (T'.ofSlow k s)) *
        DT (T'.ofSlow k s) =
        (T'.xiN (k + 1) (T'.ofSlow k s)) 0 :=
      reduced_dressed_prefix_aux_torque ψ₀ hψ0 (T'.xiN (k + 1) (T'.ofSlow k s))
        (T'.xiN k (T'.ofSlow k s))
        (hξk0 _ huIcc) (hφ _ ⟨huk.1.le, huk.2.le⟩) hD0
    have e1 : g1 s = T'.Agrad k (T'.ofSlow k s) / T'.Agrad k ms - 1 := by rw [hg1E hsI, hf1]
    have e2 : g2 s = σc * aT (T'.ofSlow k s) * feedDen ψ₀ (T'.childC k (T'.ofSlow k s)) /
        (ψ₀ * lam * T'.varpiS k) - 1 := by
      rw [hg2E hsI, hf2]
    have e3 : g3 s = ψ₀ * lam * σc * DT (T'.ofSlow k s) / T'.varpiS k - 1 := by rw [hg3E hsI, hf3]
    have hlam0 : lam ≠ 0 := hlampos.ne'
    have e4 : g4 s = Λf (T'.ofSlow k s) := by rw [hg4E hsI, hf4]
    have e5 : g5 s = ηf (T'.ofSlow k s) := by rw [hg5E hsI, hf5]
    have hderu : HasDerivAt (T'.ofSlow k) (T'.varpiS k)⁻¹ s := hder_of s
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun x ↦ T'.childC k (T'.ofSlow k x))
        ((T'.Omega k (T'.ofSlow k s) - T'.Omega k ms) / σ +
          (g4 s * T'.childC k (T'.ofSlow k s) + g5 s)) s
      have h := hCd.hasDerivAt.comp s hderu
      refine h.congr_deriv ?_
      rw [e4, e5]
      rw [div_eq_mul_inv] at hsplit
      linarith
    · change HasDerivAt (fun x ↦ (T'.Omega k (T'.ofSlow k x) - T'.Omega k ms) / σ)
        ((1 + g1 s) * (Real.sin (ψ₀ * (T'.tauTilt k (T'.ofSlow k s) / ψ₀)) / ψ₀)) s
      have h := ((hΩd.comp s hderu).sub_const (T'.Omega k ms)).div_const σ
      refine h.congr_deriv ?_
      rw [e1, hϖ]
      have hc : ψ₀ * (T'.tauTilt k (T'.ofSlow k s) / ψ₀) = T'.tauTilt k (T'.ofSlow k s) := by
        field_simp
      rw [hc]
      have hA : T'.Agrad k ms = σ ^ 2 / κ := by rw [hσ2]; field_simp
      rw [hA]
      field_simp
      ring
    · change HasDerivAt (fun x ↦ T'.growth (k + 1) (T'.ofSlow k x))
        ((1 + g2 s) * (ψ₀ * lam * T'.whatD (k + 1) (T'.ofSlow k s) /
          feedDen ψ₀ (T'.childC k (T'.ofSlow k s)))) s
      have h := hgrd.comp s hderu
      refine h.congr_deriv ?_
      rw [e2]
      simp only [haT]
      field_simp
      ring
    · change HasDerivAt (fun x ↦ ψ₀ * lam * T'.whatD (k + 1) (T'.ofSlow k x))
        ((1 + g3 s) * (torque ψ₀ (T'.tauTilt k (T'.ofSlow k s) / ψ₀) (T'.childC k (T'.ofSlow k s)) *
          T'.growth (k + 1) (T'.ofSlow k s))) s
      have h := (hwhd.comp s hderu).const_mul (ψ₀ * lam)
      refine h.congr_deriv ?_
      rw [e3]
      have hq' : (T'.xiN (k + 1) (T'.ofSlow k s)) 0 =
          torque ψ₀ (T'.tauTilt k (T'.ofSlow k s) / ψ₀) (T'.childC k (T'.ofSlow k s)) *
          DT (T'.ofSlow k s) := hq.symm
      rw [hq']
      field_simp
      ring

end Tower
end BoussinesqBlowup
