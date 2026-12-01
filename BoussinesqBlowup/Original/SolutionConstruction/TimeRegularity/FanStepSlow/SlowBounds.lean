/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.BackgroundRows.Decomposition
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati

/-!
# Slow time bounds on the reduced coordinates

`fan_step_slow_aux_core` is the core of the slow step: weighted bounds of order `a + 1` in slow
time on the reduced coordinates and dressing errors. Real time bounds `C varpi^i` become slow time
bounds through `fan_step_slow_aux_slowify` and `fan_step_slow_aux_compose`, and
`fan_step_slow_aux_core2` bounds the right side of the child tilt equation on the manoeuvre, with
the child's background temperature gradient read across the parent (`fan_step_slow_aux_Grows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- Weighted bounds on the child's background temperature gradient read across the parent,
normalised by `psi0 Agrad`. -/
private theorem fan_step_slow_aux_Grows (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (a : ℕ)
    (M : ℝ) (hM : 1 ≤ M)
    (hread : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b' : ℝ, T.t k < a' → a' < b' → b' < T.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s))
          (Icc a' b')) ∧
      Kit.Weight.SubMult M (fun i ↦ T.Ufan lam k i) ∧ 1 ≤ T.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan lam k i) (a + 1)
        (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M * T.psi0 (lam + 1)) (fun i ↦ T.Ufan lam k i) (a + 1)
          (T.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan lam k i) (a + 1)
        (T.Omega l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → l' ≤ k → (l' = k → T.manStart (k + 1) ≤ a') → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan lam k i) (a + 1)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e j)))
            (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.manStart (k + 1) ≤ a') →
        Kit.Weight.Bdd (M * T.psi0 (l' + 1) ^ 3 * T.varpiS l') (fun i ↦ T.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
            ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.manStart (k + 1) ≤ a') → ∀ j : Fin 2,
        Kit.Weight.Bdd (8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l') (fun i ↦ T.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a + 1 → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M * T.Ufan lam k (m + 1))) :
    ∃ G₁ G₂ : ℝ, ∀ k, 1 ≤ k → ∀ a' b' : ℝ, T.t k < a' → a' < b' → b' < T.t (k + 1) →
            T.manStart (k + 1) ≤ a' →
      ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) /
            T.Agrad k (T.manStart (k + 1))) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
        (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1)))) (Icc a' b') ∧
      Kit.Weight.Bdd G₁ (fun i ↦ T.Ufan k k i) (a + 1)
        (fun t ↦ inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) / T.Agrad k (T.manStart (k + 1)))
            (Icc a' b') ∧
      Kit.Weight.Bdd G₂ (fun i ↦ T.Ufan k k i) (a + 1)
        (fun t ↦ inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
          (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1)))) (Icc a' b') := by
  have hFS := fan_sched NStar T hT.toCore
  have hSF := staircase_facts NStar Cg T hT
  have hκ : 0 < κ := hT.klog.1
  have hmonoT := hSF.t_strictMono.monotone
  obtain ⟨Cm, hCm⟩ := hFS.U_mono
  set Cm' : ℝ := max Cm 0
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  obtain ⟨⟨c, hc0, hcρ⟩, hAρ, hρ10, -⟩ := fan_rho_psi NStar Cg T hT
  have hψ1 := (hFS.pos 0).1
  have hψmono : ∀ l, T.psi0 (l + 1) ≤ T.psi0 1 := by
    intro l
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (hFS.psi_mono l).trans ih
  have hψanti : ∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1) := by
    intro l l' h
    induction l', h using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hFS.psi_mono m).trans ih
  have hM0 : 0 ≤ M := by linarith
  have h2M : 0 ≤ 2 ^ (a + 1) * M := by positivity
  set Pm : ℝ := M * T.psi0 1
  set cA : ℝ := (2 ^ (a + 1) * M * M + 1) ^ (a + 1) with hcA
  have hcA1 : 1 ≤ cA := one_le_pow₀ (by linarith only [mul_nonneg h2M hM0])
  set Bc : ℝ := 2 * 2 ^ (a + 1) * M *
      ((Pm + 1) ^ 2 * (2 ^ (a + 1) * M * (4 * Pm ^ 2 + 1) + 1) ^ (a + 1)) with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  set Γ : ℝ := Bc * (8 * cA + 8 * M * T.psi0 1 ^ 2) with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  set ΓP : ℝ := Bc * (8 * cA * M + 8 * M * T.psi0 1) with hΓP
  have hΓP0 : 0 ≤ ΓP := by positivity
  refine ⟨2 * (Cm' + 1) * Γ * 3, 2 * (Cm' + 1) * (ΓP * (2 * T.psi0 1 * (T.psi0 1 / c) + 1)),
      fun k hk a' b' ha' hab hb' hms ↦ ?_⟩
  have hSR := (hT.state (k + 1) (by omega)).1
  have hmsI : T.manStart (k + 1) ∈ Ioo (T.t k) (T.t (k + 1)) := by
    have := hSR.man_mem (k + 1) (by omega) le_rfl; simpa using this
  have hJI : ∀ y ∈ Icc a' b', y ∈ T.I k :=
    fun y hy ↦ ⟨(ha'.trans_le hy.1).le, (hy.2.trans_lt hb').le⟩
  have hJt : ∀ y ∈ Icc a' b', ∀ l', l' ≤ k → y ∈ Icc (T.t l') (T.t (k + 1)) := fun y hy l' hl' ↦
    ⟨(hmonoT hl').trans (ha'.trans_le hy.1).le, (hy.2.trans_lt hb').le⟩
  obtain ⟨hne0, hsm0, hW0sub, hW00, hτ0, hτ0', -, -, -, hG0, hlog0⟩ :=
    hread k hk (k - 1) (Nat.sub_le k 1) a' b' ha' hab hb'
  obtain ⟨hne1, hsm1, hW1sub, hW10, hτ1, -, -, -, -, hG1, hlog1⟩ :=
    hread k hk k le_rfl a' b' ha' hab hb'
  set W0 : ℕ → ℝ := fun i ↦ T.Ufan (k - 1) k i with hW0
  set W1 : ℕ → ℝ := fun i ↦ T.Ufan k k i with hW1
  have hW0pos : ∀ i, 0 < W0 i := fun i ↦ hFS.U_pos (k - 1) k i (Nat.sub_le k 1)
  have hW1pos : ∀ i, 0 < W1 i := fun i ↦ hFS.U_pos k k i le_rfl
  have hW01 : ∀ i, W0 i ≤ (Cm' + 1) * W1 i := fun i ↦
    (hCm (k - 1) k k i (Nat.sub_le k 1) le_rfl).trans
      (mul_le_mul_of_nonneg_right (by linarith only [le_max_left Cm 0]) (hW1pos i).le)
  have hAflat_pos : ∀ l', 0 < T.Aflat l' := fun l' ↦ staircase_facts_Apos_aux NStar T hT.toCore l'
  have hAwin : ∀ l', l' ≤ k → ∀ y ∈ Icc a' b', T.Aflat l' / 2 ≤ T.Agrad l' y ∧
      T.Agrad l' y ≤ 8 * T.Aflat l' := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · have hA : T.Aflat 0 = T.base.A0 := by
        change T.Agrad 0 (T.t 0) =
            _; exact (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T _).2.2.1
      rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).2.2.1, hA]
      constructor <;> linarith [T.base.A0_ge]
    · have hIL := (hT.older k hk y (hJI y hy) l' hl'1 hl').1
      exact hIL.A_window y ⟨(hmonoT (show l' - 1 ≤ k by omega)).trans (hJI y hy).1, le_rfl⟩
          (hJt y hy l' hl').1
  have hAms : T.Aflat k / 2 ≤ T.Agrad k (T.manStart (k + 1)) := by
    have hIL := (hT.older k hk a' (hJI a' ⟨le_rfl, hab.le⟩) k hk le_rfl).1
    exact (hIL.A_window (T.manStart (k + 1))
        ⟨(hmonoT (Nat.sub_le k 1)).trans hmsI.1.le, hms⟩ hmsI.1.le).1
  have hAms_pos : 0 < T.Agrad k (T.manStart (k + 1)) :=
    lt_of_lt_of_le (half_pos (hAflat_pos k)) hAms
  have hk12 : T.t (k + 1) < T.t (k + 2) := by
    have h := (hT.state (k + 2) (by omega)).1.t_mono
    exact h (by simp) (by simp) (by omega)
  have hIk1 : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hk12.le⟩
  have hbgG : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ContDiffOn ℝ ∞ (fun s ↦ (T.bg m (T.t (k + 1))).G s) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (T.Theta m) (Icc a' b') ∧ ContDiffOn ℝ ∞ (T.xiN m) (Icc a' b') := by
    intro m hm1 hmk
    obtain ⟨R, hK, hwf, hA1, hst⟩ := fan_order0_aux_kin2 NStar Cg T hT m (k + 1) hm1 hmk _ hIk1
    have hsub : Icc a' b' ⊆ Icc (T.tIn m) (T.t (k + 1)) :=
      Icc_subset_Icc ((hmonoT (show m - 1 ≤ k by omega)).trans ha'.le) hb'.le
    obtain ⟨hx, -, -⟩ := fan_order0_aux_xiN_smooth T m hm1 _ R hK hwf
        (fan_order0_aux_bgD_smooth _ hwf)
    obtain ⟨-, -, -, hΘ⟩ := fan_order0_aux_amp_smooth T m hm1 _ R hK hwf hA1 hst
    have hF : ContDiffOn ℝ ∞ (fun t ↦ fderiv ℝ ((T.bg m (T.t (k + 1))).Th t) (0 : R2))
        (Icc (T.tIn m) (T.t (k + 1))) :=
      (Kit.fderiv_slice_contDiffOn (T.bg m (T.t (k + 1))).Th _ _ hwf.smoothTh).2.comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ mk_mem_prod ht (mem_univ (0 : R2)))
    have hG : ContDiffOn ℝ ∞ (fun s ↦ (T.bg m (T.t (k + 1))).G s)
        (Icc (T.tIn m) (T.t (k + 1))) := by
      unfold Background.G pd
      exact ((hF.clm_apply contDiffOn_const).smul contDiffOn_const).add
          ((hF.clm_apply contDiffOn_const).smul contDiffOn_const)
    exact ⟨hG.mono hsub, hΘ.mono hsub, hx.mono hsub⟩
  have hTh0 : ∀ u, T.Thlt 0 u = fun _ ↦ (0 : ℝ) := fun u ↦ by funext _; simp [TowerData.Thlt]
  have hbgG0 : ∀ s, (T.bg 0 (T.t (k + 1))).G s = 0 := fun s ↦ by
    simp [Background.G, TowerData.bg, hTh0, pd]
  have hsiteGs : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s) (Icc a' b') := by
    intro l' hl'
    have h1 := (hbgG (l' + 1) (by omega) (by omega)).1
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · refine (h1.sub (contDiffOn_const (c := (0 : R2)))).congr fun s hs ↦ ?_
      rw [fan_read1_aux_siteG_eq NStar Cg T hT k 0 s (hJt s hs 0 hl'), hbgG0]
    · exact (h1.sub (hbgG l' hl'1 (by omega)).1).congr fun s hs ↦
        fan_read1_aux_siteG_eq NStar Cg T hT k l' s (hJt s hs l' hl')
  have hbase0 : ∀ s ∈ Icc a' b', Reg.siteG T 0 s - T.Theta 0 s • T.xi 0 s = 0 := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rw [← hSF.t_zero]; exact (hmonoT (Nat.zero_le k)).trans (ha'.le.trans hs.1)
    have h := (TowerEstimates.TowerData.siteJets_base T hT.base (fun _ ↦ (0 : ℝ)) rfl s hs0).theta
    rw [zero_mul] at h
    exact norm_le_zero_iff.mp h
  have hEGs : ∀ l', l' ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a' b') := by
    intro l' hl'
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · exact contDiffOn_const.congr fun s hs ↦ hbase0 s hs
    · obtain ⟨-, hΘ, hx⟩ := hbgG l' hl'1 (by omega)
      exact (hsiteGs l' hl').sub
          (hΘ.smul (show ContDiffOn ℝ ∞ (T.xi l') _ from hx.const_smul (T.N l')))
  have hsgn : ∀ l', l' ≤ k → ∀ y ∈ Icc a' b', T.Theta l' y < 0 := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).2.1]
      exact neg_neg_of_pos (div_pos (by linarith [T.base.A0_ge]) T.base.N0_pos)
    · have hle := (fan_read1_aux_theta_xi NStar Cg T hT k l' hl'1 hl' y (hJt y hy l' hl')).1
      have hA := (hAwin l' hl' y hy).1
      have hne : T.Theta l' y ≠ 0 := by
        intro h0
        have : T.Agrad l' y = 0 := by unfold TowerData.Agrad; rw [h0, abs_zero, zero_mul]
        linarith only [hA, this, hAflat_pos l']
      exact lt_of_le_of_ne hle hne
  have hArow : ∀ (lam : ℕ) (Wl : ℕ → ℝ), Kit.Weight.SubMult M Wl → 1 ≤ Wl 0 →
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a + 1 → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤ M * Wl (m + 1)) →
      ∀ l', l' ≤ lam → l' ≤ k →
            Kit.Weight.Bdd (8 * T.Aflat l' * cA) Wl (a + 1) (T.Agrad l') (Icc a' b') := by
    intro lam Wl hWl hWl0 hlg l' hl'lam hl'k
    have hAC := (hsm0 l' hl'k).2.2.1
    have hApos : ∀ y ∈ Icc a' b', 0 < T.Agrad l' y :=
      fun y hy ↦ lt_of_lt_of_le (half_pos (hAflat_pos l')) (hAwin l' hl'k y hy).1
    have hU := uniqueDiffOn_Icc hab
    have hlC : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b') :=
      hAC.log fun y hy ↦ (hApos y hy).ne'
    have hhC :
        ContDiffOn ℝ ∞ (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b')) (Icc a' b') :=
      hlC.derivWithin hU (by exact_mod_cast le_top)
    have hqd : ∀ y ∈ Icc a' b', HasDerivWithinAt (T.Agrad l')
        (derivWithin (fun x ↦ Real.log (T.Agrad l' x)) (Icc a' b') y * T.Agrad l' y)
          (Icc a' b') y := by
      intro y hy
      have hd : HasDerivWithinAt (T.Agrad l') (derivWithin (T.Agrad l') (Icc a' b') y)
          (Icc a' b') y :=
        ((hAC.differentiableOn (by simp)) y hy).hasDerivWithinAt
      have hl : HasDerivWithinAt (fun x ↦ Real.log (T.Agrad l' x))
          ((T.Agrad l' y)⁻¹ * derivWithin (T.Agrad l') (Icc a' b') y)
          (Icc a' b') y := (Real.hasDerivAt_log (hApos y hy).ne').comp_hasDerivWithinAt y hd
      rw [hl.derivWithin (hU y hy)]
      convert hd using 1
      field_simp [(hApos y hy).ne']
    have h0 : ∀ y ∈ Icc a' b', |T.Agrad l' y| ≤ 8 * T.Aflat l' * Wl 0 := fun y hy ↦ by
      rw [abs_of_pos (hApos y hy)]
      exact (hAwin l' hl'k y hy).2.trans
          (le_mul_of_one_le_right (by linarith only [hAflat_pos l']) hWl0)
    have h := fan_kit_aux_ode hab hWl hAC hhC hqd hM0 h0 (a + 1) (fun m hm y hy ↦
        hlg l' hl'lam m hm y hy)
    rw [hcA]; exact h
  have hBmono : ∀ P, 0 ≤ P → P ≤ Pm →
      2 * 2 ^ (a + 1) * M * ((P + 1) ^ 2 * (2 ^ (a + 1) * M * (4 * P ^ 2 + 1) + 1) ^ (a + 1)) ≤
        Bc := by
    intro P hP0 hPle
    rw [hBc]
    have h1 : (P + 1) ^ 2 ≤ (Pm + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hP0]) (by linarith only [hPle]) 2
    have h2 : (2 ^ (a + 1) * M * (4 * P ^ 2 + 1) + 1) ^ (a + 1) ≤
        (2 ^ (a + 1) * M * (4 * Pm ^ 2 + 1) + 1) ^ (a + 1) := by
      apply pow_le_pow_left₀ (by positivity)
      have : P ^ 2 ≤ Pm ^ 2 := pow_le_pow_left₀ hP0 hPle 2
      have h4 := mul_le_mul_of_nonneg_left (show 4 * P ^ 2 + 1 ≤
          4 * Pm ^ 2 + 1 by linarith only [this]) h2M
      linarith only [h4]
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hne_k : ∀ y ∈ Icc a' b', T.xiN k y ≠ 0 := hne0 k (by omega)
  have hτkC := (hsm0 k le_rfl).1
  have hlayer : ∀ l', l' ≤ k →
      Kit.Weight.Bdd ((Cm' + 1) * (T.Aflat l' * Γ)) W1 (a + 1) (fun s ↦
        inner ℝ (unitVec (T.xiN k s)) (Reg.siteG T l' s)) (Icc a' b') ∧
      Kit.Weight.Bdd ((Cm' + 1) * (T.Aflat l' * T.psi0 (l' + 1) * ΓP)) W1 (a + 1)
        (fun s ↦ inner ℝ (perp (unitVec (T.xiN k s))) (Reg.siteG T l' s)) (Icc a' b') := by
    intro l' hl'
    have hA0 : 0 ≤ T.Aflat l' := (hAflat_pos l').le
    have hψ'0 : 0 ≤ T.psi0 (l' + 1) := (hFS.pos l').1.le
    have hP0 : 0 ≤ M * T.psi0 (l' + 1) := mul_nonneg hM0 hψ'0
    have hPle : M * T.psi0 (l' + 1) ≤ Pm := mul_le_mul_of_nonneg_left (hψmono l') hM0
    have hSA0 : 0 ≤ 8 * T.Aflat l' * cA :=
      mul_nonneg (mul_nonneg (by norm_num) hA0) (by linarith only [hcA1])
    have heG0 : 0 ≤ 8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l' := by positivity
    have hFU : 2 * 2 ^ (a + 1) * M *
        (((M * T.psi0 (l' + 1)) + 1) ^ 2 *
          (2 ^ (a + 1) * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) *
        (8 * T.Aflat l' * cA + 8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l') ≤ T.Aflat l' * Γ := by
      have hB := hBmono _ hP0 hPle
      have hS : 8 * T.Aflat l' * cA + 8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l' ≤
          T.Aflat l' * (8 * cA + 8 * M * T.psi0 1 ^ 2) := by
        have : T.psi0 (l' + 1) ^ 2 ≤ T.psi0 1 ^ 2 := pow_le_pow_left₀ hψ'0 (hψmono l') 2
        have h :=
          mul_le_mul_of_nonneg_left this
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM0) hA0)
        linarith only [h]
      rw [hΓ]
      calc _ ≤ Bc * (T.Aflat l' * (8 * cA + 8 * M * T.psi0 1 ^ 2)) := mul_le_mul hB hS
            (by positivity) hBc0
        _ = _ := by ring
    have hFP : 2 * 2 ^ (a + 1) * M *
        (((M * T.psi0 (l' + 1)) + 1) ^ 2 *
          (2 ^ (a + 1) * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) *
        (8 * T.Aflat l' * cA * (M * T.psi0 (l' + 1)) + 8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l') ≤
        T.Aflat l' * T.psi0 (l' + 1) * ΓP := by
      have hB := hBmono _ hP0 hPle
      have hS : 8 * T.Aflat l' * cA * (M * T.psi0 (l' + 1)) + 8 * M * T.psi0 (l' + 1) ^
          2 * T.Aflat l' ≤
          T.Aflat l' * T.psi0 (l' + 1) * (8 * cA * M + 8 * M * T.psi0 1) := by
        have h :=
          mul_le_mul_of_nonneg_left (hψmono l')
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM0) hA0) hψ'0)
        linarith only [h]
      rw [hΓP]
      calc _ ≤ Bc * (T.Aflat l' * T.psi0 (l' + 1) * (8 * cA * M + 8 * M * T.psi0 1)) := mul_le_mul
            hB hS (by positivity) hBc0
        _ = _ := by ring
    have hEGof : ∀ (Wl : ℕ → ℝ), (∀ i, 0 < Wl i) →
        (1 ≤ l' → ∀ j : Fin 2, Kit.Weight.Bdd (8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l') Wl (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b')) →
        ∀ j : Fin 2, Kit.Weight.Bdd (8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l') Wl (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') := by
      intro Wl hWl h j
      rcases Nat.eq_zero_or_pos l' with hl0 | hl'1
      · subst hl0
        intro i _ x hx
        have heq : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (fun s ↦
            inner ℝ (e j) (Reg.siteG T 0 s - T.Theta 0 s • T.xi 0 s)) (Icc a' b') :=
          fun s hs ↦ by
            change (0 : ℝ) = inner ℝ (e j) (Reg.siteG T 0 s - T.Theta 0 s • T.xi 0 s);
                rw [hbase0 s hs, inner_zero_right]
        have hz : iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') x = 0 := by norm_num
        rw [← iteratedDerivWithin_congr heq hx, hz, abs_zero]
        exact mul_nonneg heG0 (hWl i).le
      · exact h hl'1 j
    rcases Nat.lt_or_ge l' k with hlt | hge
    · have hψk : T.psi0 (k - 1 + 1) ≤ T.psi0 (l' + 1) := hψanti l' (k - 1) (by omega)
      have hτk : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) W0 (a + 1) (T.tauTilt k) (Icc a' b') :=
        (hτ0' k (Nat.sub_le k 1) le_rfl).mono le_rfl (mul_le_mul_of_nonneg_left hψk hM0) hW0sub
      have hτl : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) W0 (a + 1) (T.tauTilt l') (Icc a' b') :=
        hτ0 l' (by omega)
      have hA := hArow (k - 1) W0 hW0sub hW00 hlog0 l' (by omega) hl'
      have hEG := hEGof W0 hW0pos fun hl'1 j ↦
          hG0 l' hl'1 (by omega) hl' (fun h ↦ absurd h (by omega)) j
      obtain ⟨hU, hP⟩ := fan_Gentry_rows T k l' hab (a + 1) hW0sub hW00 hP0 hSA0 hne_k
          (hne0 l' (by omega)) hτkC
        (hsm0 l' hl').1 (hsm0 l' hl').2.2.1 (hEGs l' hl') (hsgn l' hl') hτk hτl hA hEG
      constructor
      · have h := (hU.mono le_rfl hFU hW0sub).weight_le_mul (mul_nonneg hA0 hΓ0) (fun m _ ↦ hW01 m)
        exact h
      · have h := (hP.mono le_rfl hFP hW0sub).weight_le_mul (mul_nonneg (mul_nonneg hA0 hψ'0) hΓP0)
          (fun m _ ↦ hW01 m)
        exact h
    · have hlk : l' = k := le_antisymm hl' hge
      subst hlk
      have hτk : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) W1 (a + 1) (T.tauTilt l') (Icc a' b') :=
        hτ1 l' le_rfl
      have hA := hArow l' W1 hW1sub hW10 hlog1 l' le_rfl le_rfl
      have hEG := hEGof W1 hW1pos fun hl'1 j ↦ hG1 l' hl'1 le_rfl le_rfl (fun _ ↦ hms) j
      obtain ⟨hU, hP⟩ := fan_Gentry_rows T l' l' hab (a + 1) hW1sub hW10 hP0 hSA0 hne_k
          hne_k hτkC hτkC
        (hsm0 l' le_rfl).2.2.1 (hEGs l' le_rfl) (hsgn l' le_rfl) hτk hτk hA hEG
      have hW11 : ∀ m ≤ a + 1, W1 m ≤ (Cm' + 1) * W1 m :=
        fun m _ ↦ le_mul_of_one_le_left (hW1pos m).le (by linarith only [hCm'0])
      exact ⟨(hU.mono le_rfl hFU hW1sub).weight_le_mul (mul_nonneg hA0 hΓ0) hW11,
        (hP.mono le_rfl hFP hW1sub).weight_le_mul (mul_nonneg (mul_nonneg hA0 hψ'0) hΓP0) hW11⟩
  have hGsum : ∀ s ∈ Icc a' b', T.Glt (k + 1) s = ∑ l' ∈ Finset.range (k + 1),
      Reg.siteG T l' s := by
    intro s hs
    have h : ∀ l' ∈ Finset.range (k + 1), Reg.siteG T l' s =
        (T.bg (l' + 1) (T.t (k + 1))).G s - (T.bg l' (T.t (k + 1))).G s := fun l' hl' ↦
      fan_read1_aux_siteG_eq NStar Cg T hT k l' s
        (hJt s hs l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')))
    rw [Finset.sum_congr rfl h,
        Finset.sum_range_sub (fun i ↦ (T.bg i (T.t (k + 1))).G s), hbgG0, sub_zero]
    simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left (hs.2.trans hb'.le)]
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.xiN k s)) (Icc a' b') := by
    obtain ⟨-, -, hx⟩ := hbgG k hk (by omega)
    have h := ((hx.norm ℝ hne_k).inv fun t ht ↦ norm_ne_zero_iff.2 (hne_k t ht)).smul hx
    refine h.congr fun t _ ↦ ?_
    change (1 / ‖T.xiN k t‖) • T.xiN k t = ‖T.xiN k t‖⁻¹ • T.xiN k t
    rw [one_div]
  have hupC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.xiN k s))) (Icc a' b') :=
    fan_order0_aux_perp_smooth.comp_contDiffOn huC
  have hfUC : ∀ l' ∈ Finset.range (k + 1),
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.xiN k s)) (Reg.siteG T l' s)) (Icc a' b') :=
    fun l' hl' ↦ huC.inner ℝ (hsiteGs l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')))
  have hfPC : ∀ l' ∈ Finset.range (k + 1),
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.xiN k s))) (Reg.siteG T l' s))
        (Icc a' b') :=
    fun l' hl' ↦ hupC.inner ℝ (hsiteGs l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')))
  have hsumU := fan_kit_aux_sum hab (Finset.range (k + 1)) (fun l' s ↦
      inner ℝ (unitVec (T.xiN k s)) (Reg.siteG T l' s))
    (fun l' ↦ (Cm' + 1) * (T.Aflat l' * Γ)) hfUC (fun l' hl' ↦
      (hlayer l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl'))).1)
  have hsumP := fan_kit_aux_sum hab (Finset.range (k + 1)) (fun l' s ↦
      inner ℝ (perp (unitVec (T.xiN k s))) (Reg.siteG T l' s))
    (fun l' ↦ (Cm' + 1) * (T.Aflat l' * T.psi0 (l' + 1) * ΓP)) hfPC
    (fun l' hl' ↦ (hlayer l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl'))).2)
  have heqU : ∀ s ∈ Icc a' b', ∑ l' ∈ Finset.range (k + 1),
      inner ℝ (unitVec (T.xiN k s)) (Reg.siteG T l' s) =
      inner ℝ (unitVec (T.xiN k s)) (T.Glt (k + 1) s) := fun s hs ↦ by
    rw [hGsum s hs, inner_sum]
  have heqP : ∀ s ∈ Icc a' b', ∑ l' ∈ Finset.range (k + 1),
      inner ℝ (perp (unitVec (T.xiN k s))) (Reg.siteG T l' s) =
      inner ℝ (perp (unitVec (T.xiN k s))) (T.Glt (k + 1) s) := fun s hs ↦ by
    rw [hGsum s hs, inner_sum]
  have hGUC : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (unitVec (T.xiN k s)) (T.Glt (k + 1) s)) (Icc a' b') :=
    (ContDiffOn.sum hfUC).congr fun s hs ↦ (heqU s hs).symm
  have hGPC : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (perp (unitVec (T.xiN k s))) (T.Glt (k + 1) s)) (Icc a' b') :=
    (ContDiffOn.sum hfPC).congr fun s hs ↦ (heqP s hs).symm
  have hsumA : ∑ l' ∈ Finset.range k, T.Aflat l' ≤ 2 * T.Aflat (k - 1) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this
      rw [Finset.sum_range_one]; simp only [Nat.sub_self]; linarith only [hAflat_pos 0]
    · have h := Tower.propN_aux_sum T (k - 1) (fun i _ ↦ hAflat_pos i) (fun i hi1 _ ↦ hρ10 i hi1)
          (k - 1) (by omega) le_rfl
      rw [show Finset.range k = Finset.range (k - 1 + 1) by rw [Nat.sub_add_cancel hk],
          Finset.sum_range_succ]
      linarith only [h, hAflat_pos (k - 1)]
  have hAk1 : T.Aflat (k - 1) ≤ T.Aflat k * T.psi0 (k + 1) ^ 2 / c := by
    have hρ := hAρ k hk
    have hcle := hcρ k hk
    rw [le_div_iff₀ hc0, hρ]
    calc T.Aflat (k - 1) * c ≤ T.Aflat (k - 1) * (T.rho k * T.psi0 (k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hcle (hAflat_pos (k - 1)).le
      _ = T.rho k * T.Aflat (k - 1) * T.psi0 (k + 1) ^ 2 := by ring
  have hAk1' : T.Aflat (k - 1) ≤ T.Aflat k := by
    rw [hAρ k hk]
    have h1 : (1 : ℝ) ≤ T.rho k := le_trans (by norm_num) (hρ10 k hk)
    exact le_mul_of_one_le_left (hAflat_pos (k - 1)).le h1
  have hψk0 := (hFS.pos k).1
  have hSU : ∑ l' ∈ Finset.range (k + 1), (Cm' + 1) * (T.Aflat l' * Γ) ≤
      (Cm' + 1) * Γ * (3 * T.Aflat k) := by
    rw [Finset.sum_range_succ]
    have e1 : ∑ l' ∈ Finset.range k, (Cm' + 1) * (T.Aflat l' * Γ) =
        (Cm' + 1) * Γ * ∑ l' ∈ Finset.range k, T.Aflat l' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [e1]
    have h0 : 0 ≤ (Cm' + 1) * Γ := mul_nonneg (by linarith only [hCm'0]) hΓ0
    have h1 : ∑ l' ∈ Finset.range k, T.Aflat l' ≤ 2 * T.Aflat k :=
      hsumA.trans (by linarith only [hAk1'])
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    have e2 : (Cm' + 1) * (T.Aflat k * Γ) = (Cm' + 1) * Γ * T.Aflat k := by ring
    rw [e2]
    linarith only [h2]
  have hSP : ∑ l' ∈ Finset.range (k + 1), (Cm' + 1) * (T.Aflat l' * T.psi0 (l' + 1) * ΓP) ≤
      (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.Aflat k * T.psi0 (k + 1) ^ 2 / c) +
        T.Aflat k * T.psi0 (k + 1)) := by
    rw [Finset.sum_range_succ]
    have e1 : ∑ l' ∈ Finset.range k, (Cm' + 1) * (T.Aflat l' * T.psi0 (l' + 1) * ΓP) =
        (Cm' + 1) * ΓP * ∑ l' ∈ Finset.range k, T.Aflat l' * T.psi0 (l' + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have e2 : ∑ l' ∈ Finset.range k, T.Aflat l' * T.psi0 (l' + 1) ≤
        T.psi0 1 * ∑ l' ∈ Finset.range k, T.Aflat l' := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l' _ ↦ by
        have := mul_le_mul_of_nonneg_left (hψmono l') (hAflat_pos l').le
        linarith only [this]
    rw [e1]
    have h0 : 0 ≤ (Cm' + 1) * ΓP := mul_nonneg (by linarith only [hCm'0]) hΓP0
    have e3 : ∑ l' ∈ Finset.range k, T.Aflat l' * T.psi0 (l' + 1) ≤
        2 * T.psi0 1 * (T.Aflat k * T.psi0 (k + 1) ^ 2 / c) := by
      have h5 : ∑ l' ∈ Finset.range k, T.Aflat l' ≤ 2 * (T.Aflat k * T.psi0 (k + 1) ^ 2 / c) :=
        hsumA.trans (by linarith only [hAk1])
      have := mul_le_mul_of_nonneg_left h5 hψ1.le
      linarith only [e2, this]
    have h6 := mul_le_mul_of_nonneg_left e3 h0
    have e4 : (Cm' + 1) * (T.Aflat k * T.psi0 (k + 1) * ΓP) =
        (Cm' + 1) * ΓP * (T.Aflat k * T.psi0 (k + 1)) := by ring
    rw [e4]
    linarith only [h6]
  have hbdU := (hsumU.mono le_rfl hSU hW1sub)
  have hbdP := (hsumP.mono le_rfl hSP hW1sub)
  have hn : (((a + 1 : ℕ)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hcU := Kit.Weight.Bdd.const_mul hab (1 / T.Agrad k (T.manStart (k + 1)))
      ((ContDiffOn.sum hfUC).of_le hn) hbdU
  have hcP := Kit.Weight.Bdd.const_mul hab (1 / (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))))
    ((ContDiffOn.sum hfPC).of_le hn) hbdP
  have hApos' : 0 < T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1)) := mul_pos hψk0 hAms_pos
  refine ⟨hGUC.div_const _, hGPC.div_const _, ?_, ?_⟩
  · intro i hi x hx
    have heq : EqOn (fun s ↦ 1 / T.Agrad k (T.manStart (k + 1)) *
        ∑ l' ∈ Finset.range (k + 1), inner ℝ (unitVec (T.xiN k s)) (Reg.siteG T l' s))
        (fun t ↦ inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) / T.Agrad k (T.manStart (k + 1)))
          (Icc a' b') :=
      fun s hs ↦ by
        change 1 / T.Agrad k (T.manStart (k + 1)) * ∑ l' ∈ Finset.range (k + 1),
            inner ℝ (unitVec (T.xiN k s)) (Reg.siteG T l' s) =
          inner ℝ (unitVec (T.xiN k s)) (T.Glt (k + 1) s) / T.Agrad k (T.manStart (k + 1))
        rw [heqU s hs]; ring
    rw [← iteratedDerivWithin_congr heq hx]
    refine (hcU i hi x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW1pos i).le)
    rw [abs_of_pos (one_div_pos.2 hAms_pos), div_mul_eq_mul_div, one_mul, div_le_iff₀ hAms_pos]
    have h0 : 0 ≤ 2 * (Cm' + 1) * Γ * 3 := by positivity
    have h7 := mul_le_mul_of_nonneg_left hAms h0
    linarith only [h7]
  · intro i hi x hx
    have heq : EqOn (fun s ↦ 1 / (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))) *
        ∑ l' ∈ Finset.range (k + 1), inner ℝ (perp (unitVec (T.xiN k s))) (Reg.siteG T l' s))
        (fun t ↦ inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
          (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1)))) (Icc a' b') :=
      fun s hs ↦ by
        change 1 / (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))) *
          ∑ l' ∈ Finset.range (k + 1), inner ℝ (perp (unitVec (T.xiN k s))) (Reg.siteG T l' s) =
          inner ℝ (perp (unitVec (T.xiN k s))) (T.Glt (k + 1) s) /
            (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1)))
        rw [heqP s hs]; ring
    rw [← iteratedDerivWithin_congr heq hx]
    refine (hcP i hi x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW1pos i).le)
    rw [abs_of_pos (one_div_pos.2 hApos'), div_mul_eq_mul_div, one_mul, div_le_iff₀ hApos']
    have h0 : 0 ≤ (Cm' + 1) * ΓP := mul_nonneg (by linarith only [hCm'0]) hΓP0
    have hψle : T.psi0 (k + 1) ≤ T.psi0 1 := hψmono k
    have hA0 := (hAflat_pos k).le
    have e1 : T.Aflat k * T.psi0 (k + 1) ^ 2 / c ≤ T.psi0 1 / c * (T.Aflat k * T.psi0 (k + 1)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0, pow_two]
      have := mul_le_mul_of_nonneg_left hψle (mul_nonneg hA0 hψk0.le)
      linarith only [this]
    have e2 : (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.Aflat k * T.psi0 (k + 1) ^ 2 / c) +
        T.Aflat k * T.psi0 (k + 1)) ≤
        (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.psi0 1 / c) + 1) * (T.Aflat k * T.psi0 (k + 1)) := by
      have h8 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hψ1.le)
      have h9 := mul_le_mul_of_nonneg_left h8 h0
      have e5 : (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.psi0 1 / c) + 1) *
          (T.Aflat k * T.psi0 (k + 1)) =
          (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.psi0 1 / c * (T.Aflat k * T.psi0 (k + 1)))) +
            (Cm' + 1) * ΓP * (T.Aflat k * T.psi0 (k + 1)) := by ring
      rw [e5]
      linarith only [h9]
    have e3 : T.Aflat k * T.psi0 (k + 1) ≤
        2 * (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))) := by
      have := mul_le_mul_of_nonneg_left hAms hψk0.le
      linarith only [this]
    have h1 : 0 ≤ (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.psi0 1 / c) + 1) :=
      mul_nonneg h0 (by have := div_nonneg hψ1.le hc0.le; positivity)
    calc _ ≤ (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.psi0 1 / c) + 1) *
          (T.Aflat k * T.psi0 (k + 1)) := e2
      _ ≤ (Cm' + 1) * ΓP * (2 * T.psi0 1 * (T.psi0 1 / c) + 1) *
          (2 * (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1)))) :=
          mul_le_mul_of_nonneg_left e3 h1
      _ = 2 * (Cm' + 1) * (ΓP * (2 * T.psi0 1 * (T.psi0 1 / c) + 1)) *
          (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))) := by
          ring

/-- Real time bounds `C varpi^i` on `F` give slow time bounds `C` on `f = F ∘ ofSlow`. -/
theorem fan_step_slow_aux_slowify (T : TowerData κ Pr) (k : ℕ) (hϖ : 0 < T.varpiS k)
    (hms : T.manStart (k + 1) < T.t (k + 1)) (F f : ℝ → ℝ)
    (hfF : ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))), f s = F (T.ofSlow k s))
    (hF : ContDiffOn ℝ ∞ F (Icc (T.manStart (k + 1)) (T.t (k + 1)))) (i : ℕ) (C : ℝ)
    (hB : ∀ b', T.manStart (k + 1) < b' → b' < T.t (k + 1) → ∀ t ∈ Icc (T.manStart (k + 1)) b',
      |iteratedDerivWithin i F (Icc (T.manStart (k + 1)) b') t| ≤ C * T.varpiS k ^ i) :
    ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
          |iteratedDerivWithin i f (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C := by
  set ms := T.manStart (k + 1)
  set b := T.t (k + 1)
  set ϖ := T.varpiS k
  have hslow : ∀ u, T.slow k u = ϖ * (u - ms) := fun u ↦ by rfl
  have hofslow : ∀ s, T.ofSlow k s = ms + s / ϖ := fun s ↦ rfl
  have hS : T.slow k b = ϖ * (b - ms) := hslow b
  have hSpos : 0 < T.slow k b := by rw [hS]; exact mul_pos hϖ (by linarith)
  have hmaps : MapsTo (T.ofSlow k) (Icc 0 (T.slow k b)) (Icc ms b) := by
    intro s hs
    rw [hofslow]
    have h1 : 0 ≤ s / ϖ := div_nonneg hs.1 hϖ.le
    have h2 : s / ϖ ≤ b - ms := by
      rw [div_le_iff₀ hϖ]; have := hs.2; rw [hS] at this; linarith
    exact ⟨by linarith, by linarith⟩
  have hof : ContDiff ℝ ∞ (T.ofSlow k) := by
    have : T.ofSlow k = fun s ↦ ms + s / ϖ := funext hofslow
    rw [this]; exact contDiff_const.add (contDiff_id.div_const _)
  have hg : ContDiffOn ℝ ∞ (fun s ↦ F (T.ofSlow k s)) (Icc 0 (T.slow k b)) :=
    hF.comp hof.contDiffOn hmaps
  have hinv : ∀ t', T.ofSlow k (ϖ * (t' - ms)) = t' := fun t' ↦ by grind
  intro s hs
  rw [iteratedDerivWithin_congr
      (show EqOn f (fun s ↦ F (T.ofSlow k s)) (Icc 0 (T.slow k b)) from hfF) hs]
  refine fan_step_slow_aux_endpt hSpos hg (fun S' hS'0 hS'S x hx ↦ ?_) s hs
  set b' := ms + S' / ϖ with hb'def
  have hb'1 : ms < b' := by rw [hb'def]; linarith [div_pos hS'0 hϖ]
  have hb'2 : b' < b := by
    rw [hb'def]
    have : S' / ϖ < b - ms := by rw [div_lt_iff₀ hϖ]; rw [hS] at hS'S; linarith
    linarith
  have hS'eq : S' = ϖ * (b' - ms) := by rw [hb'def]; field_simp; ring
  have hg' : ContDiffOn ℝ ∞ (fun s ↦ F (T.ofSlow k s)) (Icc 0 (ϖ * (b' - ms))) :=
    hg.mono (Icc_subset_Icc le_rfl (by rw [← hS'eq]; exact hS'S.le))
  rw [hS'eq] at hx ⊢
  refine fan_step_slow_aux_toSlow ϖ ms b' C hϖ hb'1 i (fun s ↦ F (T.ofSlow k s)) hg'
      (fun t ht ↦ ?_) x hx
  have hEq : EqOn (fun t' ↦ F (T.ofSlow k (ϖ * (t' - ms)))) F (Icc ms b') := fun t' _ ↦ by grind
  change |iteratedDerivWithin i (fun t' ↦ F (T.ofSlow k (ϖ * (t' - ms)))) (Icc ms b') t| ≤ C * ϖ ^ i
  rw [iteratedDerivWithin_congr hEq ht]
  exact hB b' hb'1 hb'2 t ht

/-- The reduced coordinates and dressing errors as compositions with `ofSlow`. -/
theorem fan_step_slow_aux_compose (T : TowerData κ Pr) (k : ℕ) :
    (∀ s, T.zOf k s 0 = T.childC k (T.ofSlow k s)) ∧
    (∀ s, T.zOf k s 1 = (T.Omega k (T.ofSlow k s) - T.Omega k (T.manStart (k + 1))) /
      Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))) ∧
    (∀ s, T.realEps1 k s = T.Agrad k (T.ofSlow k s) / T.Agrad k (T.manStart (k + 1)) - 1) ∧
    (∀ (a' b' s : ℝ), a' < b' → T.ofSlow k s ∈ Icc a' b' →
      HasDerivWithinAt (T.childC k) (T.psi0 (k + 1) * T.realRaw k s) (Icc a' b') (T.ofSlow k s) →
      T.realEta k s = derivWithin (T.childC k) (Icc a' b') (T.ofSlow k s) /
        T.varpiS k - T.zOf k s 1 -
        T.realLam k s * T.childC k (T.ofSlow k s)) := by
  refine ⟨fun s ↦ by simp only [TowerData.zOf, Matrix.cons_val_zero],
    fun s ↦ by simp only [TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero],
      fun s ↦ rfl, ?_⟩
  intro a' b' s hab ht hC'
  rw [hC'.derivWithin (uniqueDiffOn_Icc hab _ ht)]
  simp only [TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero]
  unfold TowerData.realEta
  rfl

/-- The child tilt has derivative `psi0 realRaw` within the interval at every slow time inside it.
-/
private theorem fan_step_slow_aux_C_hasderiv (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) (a' b' s : ℝ) (ha : T.t k < a') (hb : b' < T.t (k + 1))
    (hs : T.ofSlow k s ∈ Icc a' b') :
    HasDerivWithinAt (T.childC k) (T.psi0 (k + 1) * T.realRaw k s) (Icc a' b') (T.ofSlow k s) := by
  have hSF := staircase_facts NStar Cg T hT
  have hu : T.ofSlow k s ∈ Ioo (T.t k) (T.t (k + 1)) := ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have huT : T.ofSlow k s < T.Tstar := hu.2.trans (hSF.t_lt (k + 1))
  obtain ⟨hTT, -, -, -, -, -⟩ := fan_ident NStar Cg T hT k hk _ hu huT
  have h1 := (hTT (k + 1) (by omega) le_rfl).2
  have h0 := (hTT k hk (by omega)).2
  have hden : inner ℝ (perp (T.xiN (k + 1) (T.ofSlow k s))) (T.xiN k (T.ofSlow k s)) ≠ 0 :=
    ((hT.drive k _ ⟨hu.1.le, hu.2.le⟩).2.2.2.1).ne'
  exact (fan_step_slow_aux_raw_realRaw T k s h1 h0 hden).hasDerivWithinAt

/-- `realRaw` unfolded at the time `ofSlow s`. -/
theorem fan_step_slow_aux_rawLab_eq (T : TowerData κ Pr) (k : ℕ) (s : ℝ) :
    T.realRaw k s = (fun t ↦ ((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
        inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
          (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
      inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) (T.ofSlow k s) := by rfl

/-- On the closed manoeuvre the readings are smooth and the wave vectors and `khat` do not vanish.
-/
theorem fan_step_slow_aux_smooth_closed (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) :
    (ContDiffOn ℝ ∞ (T.xiN k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.xiN (k + 1)) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ unitVec (T.xiN k t)) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ perp (unitVec (T.xiN k t)))
        (Icc (T.manStart (k + 1)) (T.t (k + 1)))) ∧
    (ContDiffOn ℝ ∞ (T.childC k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.khat k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ T.khat k t / T.khat k (T.manStart (k + 1)))
        (Icc (T.manStart (k + 1)) (T.t (k + 1)))) ∧
    (ContDiffOn ℝ ∞ (T.tauTilt k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Omega k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ ‖T.xiN k t‖) (Icc (T.manStart (k + 1)) (T.t (k + 1)))) ∧
    ((∀ l', l' ≤ k → ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc (T.manStart (k + 1)) (T.t (k + 1)))) ∧
      ContDiffOn ℝ ∞ (T.Dlt k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Dlt (k + 1)) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Glt (k + 1)) (Icc (T.manStart (k + 1)) (T.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (fun t ↦ ((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
        inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
          (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
      inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
    (∀ t ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), T.xiN k t ≠ 0 ∧ T.xiN (k + 1) t ≠ 0 ∧
      0 < inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ∧ T.khat k t ≠ 0) := by
  have hSF := staircase_facts NStar Cg T hT
  have hmono := hSF.t_strictMono.monotone
  have hSR := (hT.state (k + 1) (by omega)).1
  have hms := hSR.man_mem (k + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hms
  have hIk : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  have hsubk : Icc (T.manStart (k + 1)) (T.t (k + 1)) ⊆ Icc (T.tIn k) (T.t (k + 1)) := fun u hu ↦
    ⟨show T.t (k - 1) ≤ u from (hmono (Nat.sub_le k 1)).trans (hms.1.le.trans hu.1), hu.2⟩
  have hsubk1 : Icc (T.manStart (k + 1)) (T.t (k + 1)) ⊆ Icc (T.tIn (k + 1)) (T.t (k + 1)) :=
    fun u hu ↦
    ⟨show T.t (k + 1 - 1) ≤ u by rw [Nat.add_sub_cancel]; exact hms.1.le.trans hu.1, hu.2⟩
  have hsubI : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), u ∈ Icc (T.t k) (T.t (k + 1)) :=
    fun u hu ↦
    ⟨hms.1.le.trans hu.1, hu.2⟩
  obtain ⟨Rk, hKk, hwfk⟩ := fan_order0_aux_kin NStar Cg T hT k (k + 1) hk (by omega) _ hIk
  obtain ⟨hxk, hDk, hnek⟩ := fan_order0_aux_xiN_smooth T k hk _ Rk hKk hwfk
    (fan_order0_aux_bgD NStar Cg T hT k (k + 1) hk (by omega) _ hIk)
  obtain ⟨Rk1, hKk1, hwfk1⟩ :=
    fan_order0_aux_kin NStar Cg T hT (k + 1) (k + 1) (by omega) le_rfl _ hIk
  obtain ⟨hxk1, hDk1, hnek1⟩ := fan_order0_aux_xiN_smooth T (k + 1) (by omega) _ Rk1 hKk1 hwfk1
    (fan_order0_aux_bgD NStar Cg T hT (k + 1) (k + 1) (by omega) le_rfl _ hIk)
  have hx0 := hxk.mono hsubk
  have hx1 := hxk1.mono hsubk1
  have hD0 := hDk.mono hsubk
  have hD1 := hDk1.mono hsubk1
  have hnz : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), T.xiN k u ≠ 0 ∧ T.xiN (k + 1) u ≠ 0 ∧
      0 < inner ℝ (perp (T.xiN (k + 1) u)) (T.xiN k u) := fun u hu ↦
    ⟨hnek u (hsubk hu), hnek1 u (hsubk1 hu), (hT.drive k u (hsubI u hu)).2.2.2.1⟩
  have hn0 : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN k u‖) (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    hx0.norm ℝ fun u hu ↦ (hnz u hu).1
  have hunit' : ContDiffOn ℝ ∞ (fun u ↦ (‖T.xiN k u‖)⁻¹ • T.xiN k u)
      (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    (hn0.inv fun u hu ↦ norm_ne_zero_iff.2 (hnz u hu).1).smul hx0
  have hunit : ContDiffOn ℝ ∞ (fun u ↦ unitVec (T.xiN k u))
      (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    hunit'.congr fun u _ ↦ (fan_step_slow_aux_alg_unit _).symm
  have hpunit : ContDiffOn ℝ ∞ (fun u ↦ perp (unitVec (T.xiN k u)))
      (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hunit
  have hp1 : ContDiffOn ℝ ∞ (fun u ↦ perp (T.xiN (k + 1) u))
      (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hx1
  have hp0 : ContDiffOn ℝ ∞ (fun u ↦ perp (T.xiN k u)) (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hx0
  have hlev : ContDiffOn ℝ ∞ (fun u ↦
      inner ℝ (perp (T.xiN (k + 1) u)) ((‖T.xiN k u‖)⁻¹ • T.xiN k u))
      (Icc (T.manStart (k + 1)) (T.t (k + 1))) := hp1.inner ℝ hunit'
  have hlev0 : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)),
      inner ℝ (perp (T.xiN (k + 1) u)) ((‖T.xiN k u‖)⁻¹ • T.xiN k u) ≠ 0 := by
    intro u hu
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hnz u hu).1)) (hnz u hu).2.2.ne'
  have hkh : ContDiffOn ℝ ∞ (T.khat k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    hlev.congr fun u _ ↦ by unfold TowerData.khat; rfl
  have hkh0 : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), T.khat k u ≠ 0 := fun u hu ↦ by
    unfold TowerData.khat; exact hlev0 u hu
  have hC : ContDiffOn ℝ ∞ (T.childC k) (Icc (T.manStart (k + 1)) (T.t (k + 1))) := by
    have := ((contDiffOn_const (c := T.psi0 (k + 1))).mul (hx1.inner ℝ hunit')).div hlev hlev0
    exact this.congr fun u _ ↦ by unfold TowerData.childC; rfl
  have hkhq : ContDiffOn ℝ ∞ (fun t ↦ T.khat k t / T.khat k (T.manStart (k + 1)))
      (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    hkh.div_const _
  obtain ⟨a, hak, hfam, -⟩ :=
    fan_order0_aux_smooth_field T (fanOrder0Facts_of_spec NStar Cg T hT) k hk
  obtain ⟨hτ, hΩ, hA, hnrm⟩ := hfam k le_rfl
  have hsuba : Icc (T.manStart (k + 1)) (T.t (k + 1)) ⊆ Icc a (T.t (k + 1)) := fun u hu ↦
    ⟨hak.le.trans (hms.1.le.trans hu.1), hu.2⟩
  have hsite : ∀ l', l' ≤ k →
      ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    fun l' hl' ↦ fan_kit_aux_siteD_smooth NStar Cg hNuni T hT k l' hl' _
      ((hmono hl').trans hms.1.le)
  have hG1 : ContDiffOn ℝ ∞ (T.Glt (k + 1)) (Icc (T.manStart (k + 1)) (T.t (k + 1))) :=
    ((bg_coeff_smooth NStar Cg hNuni T hT (k + 1) (k + 1) le_rfl _ hIk).2.mono hsubk1).congr
      fun u hu ↦ by
      simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left hu.2]
  have hdenR : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)),
      inner ℝ (perp (T.xiN (k + 1) u)) (T.xiN k u) ^ 2 ≠ 0 :=
    fun u hu ↦ pow_ne_zero 2 (hnz u hu).2.2.ne'
  have hRlab : ContDiffOn ℝ ∞ (fun t ↦
      ((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
        inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
          (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
      inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) (Icc (T.manStart (k + 1))
        (T.t (k + 1))) := by
    have hnum : ContDiffOn ℝ ∞ (fun t ↦
        (-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
              inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
                inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
          inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
            (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
              inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) (Icc (T.manStart (k + 1))
                (T.t (k + 1))) :=
      ((((hx1.inner ℝ (hD1.clm_apply hx0)).neg).sub ((hD0.clm_apply hx1).inner ℝ hx0)).mul
        (hp1.inner ℝ hx0)).sub
        ((hx1.inner ℝ hx0).mul ((hx1.inner ℝ (hD1.clm_apply hp0)).sub
          ((hD0.clm_apply hp1).inner ℝ hx0)))
    have := hnum.div ((hp1.inner ℝ hx0).pow 2) hdenR
    exact this.congr fun u _ ↦ rfl
  exact ⟨⟨hx0, hx1, hunit, hpunit⟩, ⟨hC, hkh, hkhq⟩,
      ⟨hτ.mono hsuba, hΩ.mono hsuba, hA.mono hsuba, hnrm.mono hsuba⟩,
    ⟨hsite, hD0, hD1, hG1⟩, hRlab, fun u hu ↦
      ⟨(hnz u hu).1, (hnz u hu).2.1, (hnz u hu).2.2, hkh0 u hu⟩⟩

/-- Adding a constant adds `|c|` to the weighted bound. -/
theorem fan_step_slow_aux_bdd_add_const {F c : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (h : Kit.Weight.Bdd F W n f (Icc a b)) (hpos : ∀ i, 0 < W i) (hW0 : 1 ≤ W 0) :
    Kit.Weight.Bdd (F + |c|) W n (fun z ↦ c + f z) (Icc a b) := by
  intro m hm x hx
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0
    have h1 := h 0 (Nat.zero_le _) x hx
    simp only [iteratedDerivWithin_zero] at h1 ⊢
    calc |c + f x| ≤ |c| + |f x| := abs_add_le _ _
      _ ≤ |c| * W 0 + F * W 0 := add_le_add (le_mul_of_one_le_right (abs_nonneg c) hW0) h1
      _ = (F + |c|) * W 0 := by ring
  · rw [iteratedDerivWithin_const_add hmpos]
    exact (h m hm x hx).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg c)) (hpos m).le)

/-- Weighted bounds on the right side of the child tilt equation on the manoeuvre. -/
private theorem fan_step_slow_aux_core2 (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {b' : ℝ}
    (hmb : T.manStart (k + 1) < b') (hbt : b' < T.t (k + 1)) (hkm : T.t k < T.manStart (k + 1))
    {M RC cΦ Hc R₂ G₁ G₂ : ℝ} (hWϖ : Kit.Weight.SubMult M (fun i ↦ T.varpiS k ^ i))
    (hϖk : 0 < T.varpiS k)
    (hofslow : ∀ t, T.ofSlow k (T.slow k t) = t)
    (hCsm : ContDiffOn ℝ ∞ (T.childC k) (Icc (T.manStart (k + 1)) b'))
    (hρsm : ContDiffOn ℝ ∞ (fun t ↦ T.khat k t / T.khat k (T.manStart (k + 1)))
      (Icc (T.manStart (k + 1)) b'))
    (hρ1 : ∀ t ∈ Icc (T.manStart (k + 1)) b',
      |T.khat k t / T.khat k (T.manStart (k + 1)) - 1| ≤ 0.0015)
    (hΩC : ContDiffOn ℝ ∞ (T.Omega k) (Icc (T.manStart (k + 1)) b'))
    (hgC : ContDiffOn ℝ ∞ (fun t ↦
      -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))))
          (Icc (T.manStart (k + 1)) b'))
    (hgUC : ContDiffOn ℝ ∞ (fun t ↦
      inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) / T.Agrad k (T.manStart (k + 1)))
      (Icc (T.manStart (k + 1)) b'))
    (hgPC : ContDiffOn ℝ ∞ (fun t ↦
      inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
      (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))))
      (Icc (T.manStart (k + 1)) b'))
    (hgU : Kit.Weight.Bdd G₁ (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) / T.Agrad k (T.manStart (k + 1)))
        (Icc (T.manStart (k + 1)) b'))
    (hgP : Kit.Weight.Bdd G₂ (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
        (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))))
      (Icc (T.manStart (k + 1)) b'))
    (hB : Kit.Weight.Bdd RC (fun i ↦ T.varpiS k ^ i) (n + 1) (T.childC k)
      (Icc (T.manStart (k + 1)) b'))
    (hΦ : Kit.Weight.Bdd cΦ (fun i ↦ T.varpiS k ^ i) (n + 1)
      (fun t ↦ (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
        Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))) (Icc (T.manStart (k + 1)) b'))
    (hΛ : Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ i) n (fun t ↦
      (T.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))))
          (Icc (T.manStart (k + 1)) b'))
    (hρinv : Kit.Weight.Bdd R₂ (fun i ↦ T.varpiS k ^ i) (n + 1) (fun t ↦
      (T.khat k t / T.khat k (T.manStart (k + 1)))⁻¹)
      (Icc (T.manStart (k + 1)) b')) :
    Kit.Weight.Bdd (2 ^ n * M * (|G₁| + 2 ^ n * M * RC * |G₂|) * R₂ + |(-1 : ℝ)|)
      (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦
        -((inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) / T.Agrad k (T.manStart (k + 1))) +
        T.childC k t * (inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
          (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))))) *
        (T.khat k t / T.khat k (T.manStart (k + 1)))⁻¹ - 1) (Icc (T.manStart (k + 1)) b') ∧
    Kit.Weight.Bdd (RC + cΦ + 2 ^ n * M * Hc * RC) (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ T.psi0 (k + 1) * (fun t ↦
        ((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
          inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
            (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
          inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) t / T.varpiS k -
        (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
          Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) -
          (fun t ↦ (T.varpiS k)⁻¹ *
            -((∑ l' ∈ Finset.range k,
              inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))))
          t * T.childC k t)
      (Icc (T.manStart (k + 1)) b') := by
  set ms := T.manStart (k + 1)
  have hϖpos : ∀ i, 0 < T.varpiS k ^ i := fun i ↦ pow_pos hϖk i
  have hϖ0 : (1 : ℝ) ≤ T.varpiS k ^ 0 := by rw [pow_zero]
  have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  obtain ⟨cE2, hcE2⟩ : ∃ cE2 : ℝ, cE2 = 2 ^ n * M * (|G₁| + 2 ^ n * M * RC * |G₂|) * R₂ +
      |(-1 : ℝ)| := ⟨_, rfl⟩
  obtain ⟨cη, hcη⟩ : ∃ cη : ℝ, cη = RC + cΦ + 2 ^ n * M * Hc * RC := ⟨_, rfl⟩
  have hgU' : Kit.Weight.Bdd |G₁| (fun i ↦ T.varpiS k ^ i) n _ (Icc ms b') := fun m hm x hx ↦
    (hgU m hm x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖpos m).le)
  have hgP' : Kit.Weight.Bdd |G₂| (fun i ↦ T.varpiS k ^ i) n _ (Icc ms b') := fun m hm x hx ↦
    (hgP m hm x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖpos m).le)
  have hCn : Kit.Weight.Bdd RC (fun i ↦ T.varpiS k ^ i) n (T.childC k) (Icc ms b') :=
    fun m hm x hx ↦ hB m (by omega) x hx
  have hρn : Kit.Weight.Bdd R₂ (fun i ↦ T.varpiS k ^ i) n (fun t ↦
      (T.khat k t / T.khat k ms)⁻¹) (Icc ms b') :=
    fun m hm x hx ↦ hρinv m (by omega) x hx
  have hρne : ∀ t ∈ Icc ms b', T.khat k t / T.khat k ms ≠ 0 := fun t ht h0 ↦ by
    have hclose := hρ1 t ht
    rw [h0] at hclose
    norm_num at hclose
  have hρiC : ContDiffOn ℝ ∞ (fun t ↦ (T.khat k t / T.khat k ms)⁻¹) (Icc ms b') := hρsm.inv hρne
  have p1 := Kit.Weight.Bdd.mul hmb hWϖ (hCsm.of_le htop) (hgPC.of_le htop) hCn hgP'
  have s1 := Kit.Weight.Bdd.add hmb (hgUC.of_le htop) ((hCsm.mul hgPC).of_le htop) hgU' p1
  have s2 := fan_step_slow_aux_bdd_neg s1
  have p2 := Kit.Weight.Bdd.mul hmb hWϖ ((hgUC.add (hCsm.mul hgPC)).neg.of_le htop)
      (hρiC.of_le htop) s2 hρn
  have hE2 := fan_step_slow_aux_bdd_add_const (c := (-1 : ℝ)) p2 hϖpos hϖ0
  have hE2' : Kit.Weight.Bdd cE2 (fun i ↦ T.varpiS k ^ i) n (fun t ↦
      -((inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) /
      T.Agrad k ms) + T.childC k t * (inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
        (T.psi0 (k + 1) * T.Agrad k ms))) *
      (T.khat k t / T.khat k ms)⁻¹ - 1) (Icc ms b') := by grind
  obtain ⟨-, -, -, -, hrawC, -⟩ := fan_step_slow_aux_smooth_closed NStar Cg hNuni T hT k hk
  have hrawC' := hrawC.mono (Icc_subset_Icc le_rfl hbt.le)
  have hder : Kit.Weight.Bdd RC (fun i ↦ T.varpiS k ^ (i + 1)) n
      (derivWithin (T.childC k) (Icc ms b')) (Icc ms b') :=
    fan_kit_aux_deriv hB
  have hderC : ContDiffOn ℝ ∞ (derivWithin (T.childC k) (Icc ms b')) (Icc ms b') :=
    hCsm.derivWithin (uniqueDiffOn_Icc hmb) (by norm_cast)
  have hd1 := Kit.Weight.Bdd.const_mul hmb (T.varpiS k)⁻¹ (hderC.of_le htop) hder
  have hd2 : Kit.Weight.Bdd RC (fun i ↦ T.varpiS k ^ i) n (fun t ↦
      (T.varpiS k)⁻¹ * derivWithin (T.childC k) (Icc ms b') t) (Icc ms b') := by
    intro m hm x hx
    have h1 := hd1 m hm x hx
    dsimp only at h1
    rw [abs_of_pos (inv_pos.2 hϖk)] at h1
    have hgen : ∀ c : ℝ, (T.varpiS k)⁻¹ * c * T.varpiS k ^ (m + 1) = c * T.varpiS k ^ m := by grind
    exact h1.trans (le_of_eq (hgen _))
  have hderiv_eq : ∀ t ∈ Icc ms b', (T.varpiS k)⁻¹ * derivWithin (T.childC k) (Icc ms b') t =
      T.psi0 (k + 1) * T.realRaw k (T.slow k t) / T.varpiS k := by
    intro t ht
    have hC' := fan_step_slow_aux_C_hasderiv NStar Cg T hT k hk ms b' (T.slow k t) hkm hbt
        (by rw [hofslow]; exact ht)
    rw [hofslow] at hC'
    rw [hC'.derivWithin (uniqueDiffOn_Icc hmb t ht), div_eq_inv_mul]
  have hd3 : Kit.Weight.Bdd RC (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ T.psi0 (k + 1) * T.realRaw k (T.slow k t) / T.varpiS k) (Icc ms b') :=
    fan_step_slow_aux_bdd_congr hd2 hderiv_eq
  have hrawS : ContDiffOn ℝ ∞ (fun t ↦ T.psi0 (k + 1) * T.realRaw k (T.slow k t) / T.varpiS k)
      (Icc ms b') := by
    have h := ((contDiffOn_const (c := T.psi0 (k + 1))).mul hrawC').div_const (T.varpiS k)
    refine h.congr fun t _ ↦ ?_
    rw [fan_step_slow_aux_rawLab_eq, hofslow]
  have hΦn : Kit.Weight.Bdd cΦ (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
        Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))) (Icc ms b') :=
    fun m hm x hx ↦ hΦ m (by omega) x hx
  have hΦC : ContDiffOn ℝ ∞ (fun t ↦
      (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
      Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))))
      (Icc ms b') := (hΩC.sub contDiffOn_const).div_const _
  have hΛC : ContDiffOn ℝ ∞ (fun t ↦ (T.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
      inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
      inner ℝ (unitVec (T.xiN k t))
        ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
      ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
        ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
      inner ℝ (perp (unitVec (T.xiN k t)))
        ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
          (perp (unitVec (T.xiN k t)))))))
      (Icc ms b') := contDiffOn_const.mul hgC
  have q1 := Kit.Weight.Bdd.mul hmb hWϖ (hΛC.of_le htop) (hCsm.of_le htop) hΛ hCn
  have q2 := Kit.Weight.Bdd.add hmb (hrawS.of_le htop) (hΦC.neg.of_le htop) hd3
      (fan_step_slow_aux_bdd_neg hΦn)
  have q3 := Kit.Weight.Bdd.add hmb ((hrawS.add hΦC.neg).of_le htop) ((hΛC.mul hCsm).neg.of_le htop)
      q2 (fan_step_slow_aux_bdd_neg q1)
  have hη : Kit.Weight.Bdd cη (fun i ↦ T.varpiS k ^ i) n (fun t ↦
      T.psi0 (k + 1) * (((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
          inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
            (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
          inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) / T.varpiS k -
      (T.Omega k t - T.Omega k ms) / Real.sqrt (κ * T.Agrad k ms) -
        ((T.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t))))))) * T.childC k t) (Icc ms b') := by
    rw [hcη]
    refine fan_step_slow_aux_bdd_congr q3 fun x _ ↦ ?_
    rw [fan_step_slow_aux_rawLab_eq, hofslow]
    beta_reduce
    ring
  rw [hcE2] at hE2'; rw [hcη] at hη
  exact ⟨hE2', hη⟩

set_option maxHeartbeats 500000 in
-- 355598 heartbeats: 22 `linarith`, 13 `positivity`, 12 `omega`; 308-line proof, 24-line statement
/-- The core of the slow step: weighted bounds of order `a + 1` in slow time on the reduced
coordinates and dressing errors on every proper part of the manoeuvre. -/
theorem fan_step_slow_aux_core (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i)
    (herr' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
              ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) t'| ≤
            C * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i) :
    ∃ K₀ : ℝ, ∀ k, 1 ≤ k → ∀ b', T.manStart (k + 1) < b' → b' < T.t (k + 1) →
      let û : ℝ → R2 := fun t ↦ unitVec (T.xiN k t)
      let E : ℝ → (R2 →L[ℝ] R2) := fun t ↦ Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)
      let α : ℝ → ℝ := fun t ↦ (∑ l' ∈ Finset.range k, inner ℝ (û t) ((Reg.siteD T l' t) (û t))) +
            inner ℝ (û t) (E t (û t))
      let δ : ℝ → ℝ := fun t ↦ (∑ l' ∈ Finset.range k,
            inner ℝ (perp (û t)) ((Reg.siteD T l' t) (perp (û t)))) +
        inner ℝ (perp (û t)) (E t (perp (û t)))
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 2) (T.childC k)
            (Icc (T.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 2)
        (fun t ↦ (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
            Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))))
        (Icc (T.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 1) (fun t ↦
            T.Agrad k t / T.Agrad k (T.manStart (k + 1)) - 1)
        (Icc (T.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 1) (fun t ↦ (T.varpiS k)⁻¹ * -(α t - δ t))
            (Icc (T.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 2) (fun t ↦
            T.khat k t / T.khat k (T.manStart (k + 1)) - 1)
        (Icc (T.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 2) (fun t ↦
            (T.khat k t / T.khat k (T.manStart (k + 1)))⁻¹)
        (Icc (T.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 1)
        (fun t ↦ -((inner ℝ (û t) (T.Glt (k + 1) t) / T.Agrad k (T.manStart (k + 1))) +
          T.childC k t * (inner ℝ (perp (û t)) (T.Glt (k + 1) t) /
            (T.psi0 (k + 1) * T.Agrad k (T.manStart (k + 1))))) *
          (T.khat k t / T.khat k (T.manStart (k + 1)))⁻¹ - 1) (Icc (T.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.varpiS k ^ i) (a + 1)
        (fun t ↦ T.psi0 (k + 1) *
            ((fun t ↦ ((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
          inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
            (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
          inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) t) / T.varpiS k -
          (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
            Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) -
          ((T.varpiS k)⁻¹ * -(α t - δ t)) * T.childC k t) (Icc (T.manStart (k + 1)) b') := by
  have hcur := fan_currency NStar T hT.toCore
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, hW1, ⟨_, _⟩, hcur_eq, _, hshift, ⟨C10, h10⟩, -, -⟩ :=
    fan_currency NStar T hT.toCore
  obtain ⟨M, hM1, hread⟩ := fan_read1 NStar Cg hNuni T hT a hfan hcur htilt' hshear' hlogA' herr'
  obtain ⟨CM, hCM⟩ := (fan_sched NStar T hT.toCore).U_mono
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  obtain ⟨-, hArec, hρ10, -⟩ := fan_rho_psi NStar Cg T hT
  have hM0 : 0 ≤ M := by linarith
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.sigmaFlat m := fun m ↦ (hpos m).2.2
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M + |Cσ| + |C10| + |CM| + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CM]
  have hN0 : 0 ≤ N := by linarith
  have hMN : M ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CM]
  have hCσN : |Cσ| ≤ N := by rw [hNdef]; linarith [abs_nonneg C10, abs_nonneg CM]
  have hC10N : |C10| ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg CM]
  set n := a + 1
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE =
      16 * 4 ^ n * M ^ 2 * ((2 * (2 * N) + 1) ^ 4 *
        ((2 ^ n * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ n) ^ 2) :=
    ⟨_, rfl⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, cR = 8 * N ^ 6 * cE := ⟨_, rfl⟩
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = 4 * N ^ 3 * cE := ⟨_, rfl⟩
  have hcR0 : 0 ≤ cR := by rw [hcR]; positivity
  have hcA0 : 0 ≤ cA := by rw [hcA]; positivity
  set cF : ℝ := 4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2
  set Hc : ℝ := (cA + 2 * cR) * |CM| + M * |Cσ| + 3 * cF * M
  have hHc0 : 0 ≤ Hc := by positivity
  obtain ⟨RC, h7R, hRic⟩ := fan_step_slow_aux_ricW M Hc 7 (by norm_num) n
  have hRC0 : 0 ≤ RC := le_trans (by norm_num) h7R
  obtain ⟨R₁, R₂, R₃, _, hR₂, hR₃, hRho⟩ := fan_step_slow_aux_rho M Hc RC n
  obtain ⟨CL, hCL⟩ := hfan.leverSlow
  obtain ⟨cΦ, hcΦ⟩ : ∃ cΦ : ℝ, cΦ = |CL| + 2 ^ n * 1 * (1.0015 * (2 ^ n * 1 * M + 1) ^ n) *
      (M * ((M + 1) * (2 ^ n * 1 * (M ^ 2 + 1) + 1) ^ n)) := ⟨_, rfl⟩
  have hcΦ0 : 0 ≤ cΦ := by rw [hcΦ]; positivity
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = 1.0015 * (2 ^ n * 1 * M + 1) ^ n := ⟨_, rfl⟩
  have hcr0 : 0 ≤ cr := by rw [hcr]; positivity
  obtain ⟨G₁, G₂, hG⟩ := fan_step_slow_aux_Grows NStar Cg T hT a M hM1 hread
  obtain ⟨cE2, hcE2⟩ : ∃ cE2 : ℝ, cE2 = 2 ^ n * M * (|G₁| + 2 ^ n * M * RC * |G₂|) * R₂ +
      |(-1 : ℝ)| := ⟨_, rfl⟩
  obtain ⟨cη, hcη⟩ : ∃ cη : ℝ, cη = RC + cΦ + 2 ^ n * M * Hc * RC := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = RC + cΦ + (cr + 1) + Hc + R₃ + R₂ + cE2 + cη := ⟨_, rfl⟩
  have hcE20 : 0 ≤ cE2 := by rw [hcE2]; positivity
  have hcη0 : 0 ≤ cη := by rw [hcη]; positivity
  have hKE2 : cE2 ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKη : cη ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKRC : RC ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKΦ : cΦ ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKr : cr + |(-1 : ℝ)| ≤ K₀ := by
    rw [hK₀, abs_neg, abs_one]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKH : Hc ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hK3 : R₃ ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hK2 : R₂ ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  refine ⟨K₀, fun k hk b' hmb hbt ↦ ?_⟩
  dsimp only
  set ms := T.manStart (k + 1) with hms
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have hkm : T.t k < ms := hrun.tD_gt.1
  have hk1 : 1 ≤ k + 1 := by omega
  have hψle : ∀ m, m ≤ k → T.psi0 (m + 1) ≤ 1 := fun m hm ↦ by
    have :=
      ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg (hT.state (k + 1) hk1)).1 (m + 1)
          (by omega) (by omega)).2.1
    linarith
  have hUeq : (fun i ↦ T.Ufan k k i) = fun i ↦ T.varpiS k ^ i := by
    funext i
    have h := hcur_eq k k i le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton] at h
    exact mul_left_cancel₀ (hψ k).ne' h
  obtain ⟨hneJ, hsmJ, hWk, hWk0, hτoldk, -, hΩk, hEk, -, -, hlogAk⟩ :=
    hread k hk k le_rfl ms b' hkm hmb hbt
  obtain ⟨-, -, hWm, hWm0, hτoldm, hτyoungm, hΩm, hEm, -, -, -⟩ :=
    hread k hk (k - 1) (by omega) ms b' hkm hmb hbt
  obtain ⟨hbup, hbuu, hbpp, hbpu⟩ :=
    fan_step_slow_aux_Bsum T k T.Omega hk hmb n hM0 hN1 hMN hcE hψ hϖ hσp hψle hψmono
    (fun l ↦ (hσ l).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l).le))
    (fun l ↦
      (hσ l).2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN)
        (mul_nonneg (hσp l).le (hψ l).le)))
    hWm hWm0 hneJ hsmJ hτoldm (hτyoungm k (by omega) le_rfl) hΩm (fun l' hl' hl'k i j ↦
      hEm l' hl' (by omega) (by omega) i j)
  have hsumϖ : ∑ l' ∈ Finset.range k, T.varpiS l' ≤ N * T.varpiS k := by
    have hs1 := h10 0 k hk
    simp only [zero_add, pow_one] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC10N) (hϖ _).le).trans
      (mul_le_mul_of_nonneg_left (hϖmono (k - 1) k (by omega)) hN0))
  have hSR := (hT.state k hk).1
  have hA0 : 0 ≤ T.Aflat 0 := (hSR.Aflat_pos 0 (Nat.zero_le _)).le
  have hσmono : T.sigmaFlat (k - 1) ≤ T.sigmaFlat k := by
    unfold TowerData.sigmaFlat
    apply Real.sqrt_le_sqrt
    have h1 := hArec k hk
    have h2 := hρ10 k hk
    have h3 : 0 ≤ T.Aflat (k - 1) := (hSR.Aflat_pos (k - 1) (by omega)).le
    nlinarith [mul_nonneg hκ.le h3]
  have hsumσ : ∑ l' ∈ Finset.range k, T.sigmaFlat l' ≤ 2 * T.sigmaFlat k :=
    (fan_step_slow_aux_sigma_sum T hκ hA0 hArec hρ10 k hk).trans (by linarith)
  have hBR : 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l' ≤ cR * T.varpiS k := by
    rw [hcR]
    calc 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l' ≤ 8 * N ^ 5 * cE * (N * T.varpiS k) :=
          mul_le_mul_of_nonneg_left hsumϖ (by positivity)
      _ = 8 * N ^ 6 * cE * T.varpiS k := by ring
  have hBA : T.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.sigmaFlat l') ≤
      cA * T.varpiS k := by
    rw [hcA]
    have h1 : T.sigmaFlat k * T.psi0 (k + 1) ≤ N * T.varpiS k :=
      (hσ k).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ k).le)
    calc T.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.sigmaFlat l')
        ≤ T.psi0 (k + 1) * (2 * N ^ 2 * cE * (2 * T.sigmaFlat k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumσ (by positivity)) (hψ k).le
      _ = 4 * N ^ 2 * cE * (T.sigmaFlat k * T.psi0 (k + 1)) := by ring
      _ ≤ 4 * N ^ 2 * cE * (N * T.varpiS k) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * N ^ 3 * cE * T.varpiS k := by ring
  have hσψ : T.sigmaFlat k * T.psi0 (k + 1) ≤ |Cσ| * T.varpiS k :=
    (hσ k).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖ k).le)
  have hUmono : ∀ i, T.Ufan (k - 1) k i ≤ |CM| * T.Ufan k k i := fun i ↦
    (hCM (k - 1) k k i (by omega) le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hWk.pos i).le)
  have hSw0 : 0 ≤ 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l' :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ (hϖ l).le)
  have hSs0 : 0 ≤ 2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.sigmaFlat l' :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ (hσp l).le)
  have hco := fan_step_slow_aux_coef T k hmb n hM1 (abs_nonneg CM) (abs_nonneg Cσ) hcR0
    hcA0 hSw0 hSs0 (hψ k) (hψle k le_rfl) (hϖ k) hWk hWk0 hUmono
    (fun i ↦ hshift k k k i le_rfl le_rfl) hBR hBA hσψ (hneJ k (by omega)) (hsmJ k le_rfl).1
      (hsmJ k le_rfl).2.1
    (fun l' hl' ↦ (hsmJ l' hl').2.2.2.1) (hsmJ k le_rfl).2.2.2.2 hbuu hbup hbpp hbpu (hΩk k le_rfl)
      (hτoldk k le_rfl)
    (hEk k le_rfl le_rfl (fun _ ↦ le_rfl))
  dsimp only at hco
  obtain ⟨⟨hfC, hgC, hhC, hγC, hδC⟩, hf, hg, hh, hγr, hδr⟩ := hco
  have hric := fan_step_slow_aux_riccati NStar Cg T hT k hk ms b' hkm hbt le_rfl
  have hCsm := (fan_step_slow_aux_pq_smooth NStar Cg T hT k hk ms b' hkm hbt le_rfl).2.2.1
  have hB := hRic (fun i ↦ T.Ufan k k i) hWk hWk0 ms b' hmb (T.childC k) _ _ _ hCsm hfC hgC hhC
    (fun t ht ↦ (hric t ht).2.2.1.congr_deriv (by ring)) (fun t ht ↦ (hric t ht).2.1) hf hg hh
  rw [hUeq] at hB
  have hWϖ : Kit.Weight.SubMult M (fun i ↦ T.varpiS k ^ i) := hUeq ▸ hWk
  have hϖpos : ∀ i, 0 < T.varpiS k ^ i := fun i ↦ pow_pos (hϖ k) i
  have hϖ0 : (1 : ℝ) ≤ T.varpiS k ^ 0 := by rw [pow_zero]
  have hmono : ∀ {F G : ℝ} {m : ℕ} {f : ℝ → ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.varpiS k ^ i) m f (Icc ms b') → F ≤ G →
      Kit.Weight.Bdd G (fun i ↦ T.varpiS k ^ i) m f (Icc ms b') :=
    fun hF hle i hi x hx ↦ (hF i hi x hx).trans (mul_le_mul_of_nonneg_right hle (hϖpos i).le)
  have hJI : ∀ t ∈ Icc ms b', t ∈ T.I k ∧ t ∈ Ioo (T.t k) (T.t (k + 1)) ∧ t < T.Tstar := fun t ht ↦
    ⟨⟨(hkm.trans_le ht.1).le, (ht.2.trans_lt hbt).le⟩, ⟨hkm.trans_le ht.1, ht.2.trans_lt hbt⟩,
      (ht.2.trans_lt hbt).trans (hSF.t_lt (k + 1))⟩
  have hmsI : ms ∈ T.I k := (hJI ms ⟨le_rfl, hmb.le⟩).1
  have hdict := fun t (ht : t ∈ Icc ms b') ↦
      fan_err_rows_aux_dict NStar Cg T hT k k hk le_rfl t (hJI t ht).1
  have hAflat : 0 < T.Aflat k := (hdict ms ⟨le_rfl, hmb.le⟩).1
  have hApos : ∀ t ∈ Icc ms b', 0 < T.Agrad k t := fun t ht ↦ by
    have h := (hdict t ht).2.2.1; linarith
  have hAms : 0 < T.Agrad k ms := hApos ms ⟨le_rfl, hmb.le⟩
  have htorque : ∀ t ∈ Icc ms b',
      HasDerivWithinAt (T.Omega k) (κ * T.Agrad k t * Real.sin (T.tauTilt k t)) (Icc ms b') t := by
    intro t ht
    obtain ⟨-, hΩ', -⟩ := fan_ident NStar Cg T hT k hk t (hJI t ht).2.1 (hJI t ht).2.2
    exact (hΩ' k hk le_rfl).hasDerivWithinAt
  have hslowI : ∀ t ∈ Icc ms b', T.slow k t ∈ Icc 0 (T.slow k (T.t (k + 1))) := by
    intro t ht
    unfold TowerData.slow
    have hc : 0 ≤ T.psi0 (k + 1) * Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) :=
      mul_nonneg (hψ k).le (Real.sqrt_nonneg _)
    exact ⟨mul_nonneg hc (by rw [← hms]; linarith [ht.1]),
      mul_le_mul_of_nonneg_left (by rw [← hms]; linarith [ht.2, hbt.le]) hc⟩
  have hofslow : ∀ t, T.ofSlow k (T.slow k t) = t := by
    intro t
    have hne : T.varpiS k ≠ 0 := (hϖ k).ne'
    have e : T.slow k t = T.varpiS k * (t - T.manStart (k + 1)) := by
      unfold TowerData.slow TowerData.varpiS; ring
    rw [e]; unfold TowerData.ofSlow
    field_simp
    ring
  have hratio : ∀ t ∈ Icc ms b', T.Agrad k t / T.Agrad k ms ≤ 1.0015 := by
    intro t ht
    have h := (hT.slotbox k (T.slow k t) (hslowI t ht)).1
    unfold TowerData.realEps1 at h
    rw [hofslow] at h
    have := (abs_le.1 h).2
    norm_num at this ⊢; linarith
  have hΦ0 : ∀ t ∈ Icc ms b', |(T.Omega k t - T.Omega k (T.manStart (k + 1))) /
      Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))| ≤ |CL| := by
    intro t ht
    have h := hCL 0 (Nat.zero_le _) k (T.slow k t) (hslowI t ht) 1 (Or.inr rfl)
    rw [iteratedDerivWithin_zero] at h
    have hz : T.zOf k (T.slow k t) 1 = (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
        Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) := by
      simp [TowerData.zOf, hofslow]
    rw [hz] at h
    exact h.trans (le_abs_self _)
  have hτϖ : Kit.Weight.Bdd (M * T.psi0 (k + 1)) (fun i ↦ T.varpiS k ^ i) n (T.tauTilt k)
      (Icc ms b') := hUeq ▸ hτoldk k le_rfl
  have hlogAϖ : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc ms b',
      |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad k x)) (Icc ms b')) (Icc ms b')
          y| ≤ M * T.varpiS k ^ (m + 1) := by
    intro m hm y hy
    have h := hlogAk k le_rfl m hm y hy
    have he : T.Ufan k k (m + 1) = T.varpiS k ^ (m + 1) := congrFun hUeq (m + 1)
    rw [he] at h; exact h
  obtain ⟨hr, hΦ⟩ := fan_step_slow_aux_Phi T k hmb n hκ (hW1 k) (hϖ k) (hψ k) (hψle k le_rfl) hM0
      hM0 (abs_nonneg CL)
    (hsmJ k le_rfl).1 (hsmJ k le_rfl).2.2.1 hApos hAms htorque hlogAϖ hτϖ hratio hΦ0
  have hE1 : Kit.Weight.Bdd (cr + |(-1 : ℝ)|) (fun i ↦ T.varpiS k ^ i) n (fun t ↦
      T.Agrad k t / T.Agrad k ms - 1) (Icc ms b') := by
    have h := fan_step_slow_aux_bdd_add_const (c := (-1 : ℝ)) (hcr ▸ hr) hϖpos hϖ0
    exact fan_step_slow_aux_bdd_congr h fun x _ ↦ by ring
  have hΛ : Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ i) n (fun t ↦
      (T.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
      inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
      inner ℝ (unitVec (T.xiN k t))
        ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
      ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
        ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
      inner ℝ (perp (unitVec (T.xiN k t)))
        ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
          (perp (unitVec (T.xiN k t)))))))
        (Icc ms b') := by
    have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
    have h := Kit.Weight.Bdd.const_mul hmb (T.varpiS k)⁻¹ (hgC.of_le htop) hg
    intro m hm x hx
    have h1 := h m hm x hx
    dsimp only at h1
    have he : T.Ufan k k (m + 1) = T.varpiS k ^ (m + 1) := congrFun hUeq (m + 1)
    rw [he, abs_of_pos (inv_pos.2 (hϖ k))] at h1
    have hgen : ∀ c : ℝ, (T.varpiS k)⁻¹ * c * T.varpiS k ^ (m + 1) = c * T.varpiS k ^ m := by
      intro c
      have hne : T.varpiS k ≠ 0 := (hϖ k).ne'
      rw [pow_succ]; field_simp
    exact h1.trans (le_of_eq (hgen _))
  have hAf4 : 0 < T.Aflat4 (k + 1) := by
    have hI1 : T.t (k + 1) ∈ T.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self (k + 1))).le⟩
    have h :=
      (fan_err_rows_aux_dict NStar Cg T hT (k + 1) (k + 1) hk1 le_rfl (T.t (k + 1)) hI1).2.2.2.1
    linarith
  have hkq : ∀ s, T.khat k s = -inner ℝ (T.xiN (k + 1) s) (perp (unitVec (T.xiN k s))) :=
    fan_step_slow_aux_alg_khat T k
  have hkms : T.khat k ms ≠ 0 := by
    have hq := (hric ms ⟨le_rfl, hmb.le⟩).1
    rw [hkq]; linarith
  have hρ1 : ∀ t ∈ Icc ms b', |T.khat k t / T.khat k ms - 1| ≤ 0.0015 := by
    intro t ht
    have h := (hT.slotbox k (T.slow k t) (hslowI t ht)).2.2.1
    rw [fan_step_slow_aux_alg2_eps3 T k (T.slow k t) (hψ k).ne'
        (Real.sqrt_pos.2 (mul_pos hκ hAms)).ne'
      (Real.sqrt_pos.2 (mul_pos hκ hAf4)).ne', hofslow] at h
    exact h
  have hρsm := (fan_step_slow_aux_pq_smooth NStar Cg T hT k hk ms b' hkm hbt le_rfl).2.2.2
  have hBn : Kit.Weight.Bdd RC (fun i ↦ T.Ufan k k i) n (T.childC k) (Icc ms b') :=
    fun m hm x hx ↦ (hUeq ▸ hB) m (by omega) x hx
  obtain ⟨hρB, hρinv, hρm1⟩ :=
    hRho (fun i ↦ T.Ufan k k i) hWk hWk0 ms b' hmb (T.psi0 (k + 1)) _ (T.childC k) _ _
        hρsm hCsm hγC hδC
    (fun t ht ↦ (hric t ht).2.2.2.congr_deriv (by ring)) hBn hγr hδr hρ1
  rw [hUeq] at hρinv hρm1
  have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  obtain ⟨hgUC, hgPC, hgU, hgP⟩ := hG k hk ms b' hkm hmb hbt le_rfl
  rw [hUeq] at hgU hgP
  obtain ⟨hE2', hη⟩ := fan_step_slow_aux_core2 NStar Cg hNuni T hT k hk n hmb hbt hkm hWϖ (hϖ k)
      hofslow hCsm hρsm hρ1
    (hsmJ k le_rfl).2.1 hgC hgUC hgPC hgU hgP hB hΦ hΛ hρinv
  exact ⟨hmono hB hKRC, hmono hΦ (by rw [hcΦ] at hKΦ; exact hKΦ), hmono hE1 hKr, hmono hΛ hKH,
      hmono hρm1 hK3, hmono hρinv hK2,
    hmono hE2' (by rw [hcE2] at hKE2; exact hKE2), hmono hη (by rw [hcη, hcΦ] at hKη; exact hKη)⟩

/-- Continuous functions equal on `[0, S)` are equal on `[0, S]`. -/
theorem fan_step_slow_aux_eq_endpt {f g : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hf : ContinuousOn f (Icc 0 S)) (hg : ContinuousOn g (Icc 0 S))
    (h : ∀ s ∈ Ico 0 S, f s = g s) : ∀ s ∈ Icc 0 S, f s = g s := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with heq | hlt
  · subst heq
    have hmem : s ∈ closure (Ico 0 s) := by rw [closure_Ico hS.ne]; exact ⟨hS.le, le_rfl⟩
    have : (nhdsWithin s (Ico 0 s)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hfc : Filter.Tendsto f (nhdsWithin s (Ico 0 s)) (nhds (f s)) :=
      ((hf s ⟨hS.le, le_rfl⟩).mono (fun y hy ↦ ⟨And.left hy, (And.right hy).le⟩)).tendsto
    have hgc : Filter.Tendsto g (nhdsWithin s (Ico 0 s)) (nhds (g s)) :=
      ((hg s ⟨hS.le, le_rfl⟩).mono (fun y hy ↦ ⟨And.left hy, (And.right hy).le⟩)).tendsto
    have hev : f =ᶠ[nhdsWithin s (Ico 0 s)] g := eventually_nhdsWithin_of_forall fun y hy ↦ h y hy
    exact tendsto_nhds_unique (hfc.congr' hev) hgc
  · exact h s ⟨hs.1, hlt⟩

end SolutionConstruction
end BoussinesqBlowup
