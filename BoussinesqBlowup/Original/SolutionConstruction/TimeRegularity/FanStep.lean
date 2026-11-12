/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanStepSlow
import BoussinesqBlowup.Original.TowerEstimates.TheoremR.Rates

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanStep.LogAmplitude

/-!
# The fan step and the fan induction

Raises the fan bounds from order `a` to order `a + 1` for the shears, the log wave vector lengths
and the older tilts (`fan_step_aux_shear`, `fan_step_aux_xinorm`, `fan_step_aux_tilt`), and
assembles the full step (`fan_step`). Induction gives the fan bounds at every order
(`fan_induction`). The steps for the true strain and the log gradient sizes are in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStep.LogAmplitude`.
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

set_option maxHeartbeats 400000 in
-- 204125 heartbeats: 24 `linarith`, 7 `nlinarith`, 7 `omega`; 201-line proof, 23-line statement
/-- The fan step for the shears: the derivative of order `a + 1` is at most `C sigmaFlat Ufan`. -/
private theorem fan_step_aux_shear (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (a : ℕ) (hfan : FanBounds T a)
    (hcur : ((∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.varpiS l ≤ T.varpiS l') ∧
    (∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
      T.varpiS l ≤ C * (T.sigmaFlat l * T.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.varpiS l' * T.Ufan l k i ≤ T.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.varpiS l' ^ (i + 1) ≤
      C * T.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ C))) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.Omega l) (Ici 0) t'| ≤
          C * T.sigmaFlat l * T.Ufan l k (a + 1) := by
  obtain ⟨_, _, hpos, ⟨Cσ, hσ⟩, _, ⟨CU, hU⟩, hcur_eq, hterm, hshift, -, -, -⟩ := hcur
  obtain ⟨C1, h1⟩ := hfan.tilt
  obtain ⟨C2, h2⟩ := hfan.shear
  obtain ⟨C3, h3⟩ := hfan.logA
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  set P : ℝ := |C1| with hP
  set cS : ℝ := (P + 1) * (2 ^ a * CU * (P ^ 2 + 1) + 1) ^ a with hcS
  set cA : ℝ := (2 ^ a * CU * |C3| + 1) ^ a with hcA
  refine ⟨2 ^ a * CU * 8 * cA * P * cS * Cσ + |C2|, ?_⟩
  intro k hk l hl t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hψl : 0 < T.psi0 (l + 1) := (hpos l).1
  have hϖl : 0 < T.varpiS l := (hpos l).2.1
  have hσl : 0 < T.sigmaFlat l := (hpos l).2.2
  have hψle : T.psi0 (l + 1) ≤ 1 := by
    have :=
      ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg (hT.state (k + 1) hk1)).1 (l + 1)
          (by omega) (by omega)).2.1
    linarith
  have hUK : Kit.Weight.SubMult CU (fun i ↦ T.Ufan l k i) := hU l k hl
  have hCU : 0 < CU := hUK.K_pos
  have hU0 : 1 ≤ T.Ufan l k 0 := by
    have h := hterm l k 0 hl l (Finset.mem_Icc.2 ⟨le_rfl, hl⟩)
    rw [pow_zero, mul_one] at h
    exact le_of_mul_le_mul_left (by linarith) hψl
  have hCσ : 0 ≤ Cσ := by
    have h := (hσ l).1
    have : 0 < T.sigmaFlat l * T.psi0 (l + 1) := mul_pos hσl hψl
    nlinarith
  have hP0 : 0 ≤ P := abs_nonneg _
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have htk1 : T.t (k + 1) < T.Tstar := hSF.t_lt (k + 1)
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  obtain ⟨hτC, hΩC, hAC, -⟩ := hsm l hl
  set a₁ : ℝ := max a₀ (T.t k / 2)
  have ha₁0 : 0 ≤ a₁ := le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.t k := max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) :=
    Icc_subset_Icc (le_max_left _ _) le_rfl
  set F : ℝ := 2 ^ a * CU * 8 * cA * P * cS * Cσ * T.sigmaFlat l with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hgoal := fan_kit_aux_glue (f := T.Omega l) (i := a + 1)
      (B := (F + |C2| * T.sigmaFlat l) * T.Ufan l k (a + 1))
    ha₁0 ha₁k htkk (hΩC.mono hsub₁) ?_
  · have := hgoal t' ht'
    calc |iteratedDerivWithin (a + 1) (T.Omega l) (Ici 0) t'| ≤
          (F + |C2| * T.sigmaFlat l) * T.Ufan l k (a + 1) := this
      _ = (2 ^ a * CU * 8 * cA * P * cS * Cσ + |C2|) * T.sigmaFlat l * T.Ufan l k (a + 1) := by
        rw [hF]; ring
  intro a' b' hka hab hbk x hx
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.t k) (T.t (k + 1)) ∧ y < T.Tstar ∧
      y ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.2],
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  set a₂ : ℝ := (T.t k + a') / 2 with ha₂
  have ha₂k : T.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have hsub₂ : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
  have hsubJ : Icc a' b' ⊆ Icc a₂ (T.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hAwin : ∀ y ∈ Icc a₂ (T.t (k + 1)), T.Aflat l / 2 ≤ T.Agrad l y ∧
      T.Agrad l y ≤ 8 * T.Aflat l := by
    intro y hy
    have hyI : y ∈ T.I k := ⟨by linarith [hy.1], hy.2⟩
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · subst hl0
      have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).2.2.1
      have h2 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T (T.t 0)).2.2.1
      have hA0 : T.Aflat 0 = T.base.A0 := h2
      rw [h1, hA0]
      have := T.base.A0_ge
      constructor <;> linarith
    · have hL := (hT.older k hk y hyI l hl1 hl).1
      have htl : T.t l ≤ y := (hSF.t_strictMono.monotone hl).trans (by linarith [hy.1])
      exact hL.A_window y ⟨by
        change T.t (l - 1) ≤ y
        exact (hSF.t_strictMono.monotone (show l - 1 ≤ k by omega)).trans (by linarith [hy.1]),
            le_rfl⟩ htl
  have hAflat : 0 < T.Aflat l := hSF.A_pos l
  have hApos : ∀ y ∈ Icc a₂ (T.t (k + 1)), 0 < T.Agrad l y := fun y hy ↦ by
    linarith [(hAwin y hy).1]
  have hAC₂ : ContDiffOn ℝ ∞ (T.Agrad l) (Icc a₂ (T.t (k + 1))) := hAC.mono hsub₂
  have hlogC₂ : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad l x)) (Icc a₂ (T.t (k + 1))) :=
    hAC₂.log fun y hy ↦ (hApos y hy).ne'
  have hτC₂ : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a₂ (T.t (k + 1))) := hτC.mono hsub₂
  have hΩCJ : ContDiffOn ℝ ∞ (T.Omega l) (Icc a' b') := (hΩC.mono hsub₂).mono hsubJ
  have hACJ : ContDiffOn ℝ ∞ (T.Agrad l) (Icc a' b') := hAC₂.mono hsubJ
  have hτCJ : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b') := hτC₂.mono hsubJ
  have hlogCJ : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad l x)) (Icc a' b') := hlogC₂.mono hsubJ
  have hUJ := uniqueDiffOn_Icc hab
  have hτB : Kit.Weight.Bdd (P * T.psi0 (l + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l)
      (Icc a' b') := by
    refine fan_kit_aux_read hτC₂ (by linarith) ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h1 i hi k hk l hl y (hJ y hy).2.2 (hJ y hy).2.1
    rw [← hcur_eq l k i hl] at h
    calc |iteratedDerivWithin i (T.tauTilt l) (Ici 0) y| ≤ C1 * (T.psi0 (l + 1) * T.Ufan l k i) := h
      _ ≤ |C1| * (T.psi0 (l + 1) * T.Ufan l k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hψl.le (hUK.pos i).le)
      _ = P * T.psi0 (l + 1) * T.Ufan l k i := by rw [hP]; ring
  have hsinB : Kit.Weight.Bdd (P * T.psi0 (l + 1) * cS) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.sin (T.tauTilt l x)) (Icc a' b') := by
    have hPψ : 0 ≤ P * T.psi0 (l + 1) := mul_nonneg hP0 hψl.le
    have h := (fan_kit_aux_sincos hab hUK hU0 hτCJ hPψ a hτB).1
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ (hUK.pos m).le)
    apply mul_le_mul_of_nonneg_left _ hPψ
    have hle : P * T.psi0 (l + 1) ≤ P := by nlinarith
    rw [hcS]
    apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hCU.le)
        (by nlinarith : (0 : ℝ) ≤ P ^ 2 - (P * T.psi0 (l + 1)) ^ 2)]
  set h : ℝ → ℝ := derivWithin (fun x ↦ Real.log (T.Agrad l x)) (Icc a' b') with hh
  have hhC : ContDiffOn ℝ ∞ h (Icc a' b') := hlogCJ.derivWithin hUJ (by norm_cast)
  have hAd : ∀ y ∈ Icc a' b', HasDerivWithinAt (T.Agrad l) (h y * T.Agrad l y) (Icc a' b') y := by
    intro y hy
    have hyA : 0 < T.Agrad l y := hApos y (hsubJ hy)
    have hd : HasDerivWithinAt (T.Agrad l) (derivWithin (T.Agrad l) (Icc a' b') y) (Icc a' b') y :=
      ((hACJ.differentiableOn (by simp)) y hy).hasDerivWithinAt
    have hlog := hd.log hyA.ne'
    have : h y = derivWithin (T.Agrad l) (Icc a' b') y / T.Agrad l y := by
      rw [hh]; exact hlog.derivWithin (hUJ y hy)
    refine hd.congr_deriv ?_
    rw [this]; field_simp
  have hAB : Kit.Weight.Bdd (8 * T.Aflat l * cA) (fun i ↦ T.Ufan l k i) a (T.Agrad l)
      (Icc a' b') := by
    have h0 : ∀ y ∈ Icc a' b', |T.Agrad l y| ≤ 8 * T.Aflat l * T.Ufan l k 0 := by
      intro y hy
      rw [abs_of_pos (hApos y (hsubJ hy))]
      calc T.Agrad l y ≤ 8 * T.Aflat l := (hAwin y (hsubJ hy)).2
        _ ≤ 8 * T.Aflat l * T.Ufan l k 0 := by nlinarith
    have hrows : ∀ m, m + 1 ≤ a → ∀ y ∈ Icc a' b', |iteratedDerivWithin m h (Icc a' b') y| ≤
        |C3| * T.Ufan l k (m + 1) := by
      intro m hm y hy
      have heq : iteratedDerivWithin m h (Icc a' b') y =
          iteratedDerivWithin (m + 1) (fun x ↦ Real.log (T.Agrad l x)) (Icc a' b') y := by
        rw [hh, iteratedDerivWithin_succ']
      rw [heq, iteratedDerivWithin_Icc_subset hab ha₂a.le hbk.le hlogC₂ hy]
      have hev : Icc a₂ (T.t (k + 1)) =ᶠ[nhds y] Ici 0 := by
        have h1' : Ioo a₂ (T.t (k + 1)) ∈ nhds y :=
          Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
        filter_upwards [h1'] with z hz
        simp only [eq_iff_iff]
        exact ⟨fun _ ↦ (by linarith [hz.1] : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
      rw [iteratedDerivWithin_congr_set hev]
      have := h3 (m + 1) (by omega) (by omega) k hk l hl y (hJ y hy).2.2 (hJ y hy).2.1
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hUK.pos _).le)
    have := fan_kit_aux_ode hab hUK hACJ hhC hAd (abs_nonneg C3) h0 a hrows
    rwa [hcA]
  have hprod := Kit.Weight.Bdd.mul hab hUK (hACJ.of_le (by norm_cast; exact le_top))
    ((Real.contDiff_sin.comp_contDiffOn hτCJ).of_le (by norm_cast; exact le_top)) hAB hsinB
  have hprodκ :=
    Kit.Weight.Bdd.const_mul hab κ
        ((hACJ.mul (Real.contDiff_sin.comp_contDiffOn hτCJ)).of_le
          (by norm_cast; exact le_top)) hprod
  have hsize : |κ| * (2 ^ a * CU * (8 * T.Aflat l * cA) * (P * T.psi0 (l + 1) * cS)) ≤
      F * T.varpiS l := by
    rw [abs_of_pos hκ, hF]
    have hσ2 : κ * T.Aflat l = T.sigmaFlat l ^ 2 := by
      rw [Tower.TowerData.sigmaFlat, Real.sq_sqrt (mul_nonneg hκ.le hAflat.le)]
    have h1' := (hσ l).1
    calc κ * (2 ^ a * CU * (8 * T.Aflat l * cA) * (P * T.psi0 (l + 1) * cS))
        = 2 ^ a * CU * 8 * cA * P * cS * T.sigmaFlat l * (T.sigmaFlat l * T.psi0 (l + 1)) := by
          grind
      _ ≤ 2 ^ a * CU * 8 * cA * P * cS * T.sigmaFlat l * (Cσ * T.varpiS l) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = 2 ^ a * CU * 8 * cA * P * cS * Cσ * T.sigmaFlat l * T.varpiS l := by ring
  have hrate : Kit.Weight.Bdd F (fun i ↦ T.Ufan l k (i + 1)) a (fun x ↦
      κ * (T.Agrad l x * Real.sin (T.tauTilt l x)))
      (Icc a' b') := by
    refine fan_kit_aux_toRate (ρ := T.varpiS l) ?_ hF0 (fun i _ ↦ hshift l l k i le_rfl hl)
    exact fun m hm y hy ↦ (hprodκ m hm y hy).trans (mul_le_mul_of_nonneg_right hsize (hUK.pos m).le)
  have hq : ∀ y ∈ Icc a' b',
      HasDerivWithinAt (T.Omega l) (κ * (T.Agrad l y * Real.sin (T.tauTilt l y)))
      (Icc a' b') y := by
    intro y hy
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · subst hl0
      have := fan_kit_aux_base_shear NStar Cg T hT k hk y (hJ y hy).1
      rw [mul_assoc] at this
      exact this.hasDerivWithinAt
    · have := (fan_ident NStar Cg T hT k hk y (hJ y hy).1 (hJ y hy).2.1).2.1 l hl1 hl
      rw [mul_assoc] at this
      exact this.hasDerivWithinAt
  have h0Ω : ∀ y ∈ Icc a' b', |T.Omega l y| ≤ (F + |C2| * T.sigmaFlat l) * T.Ufan l k 0 := by
    intro y hy
    have := h2 0 (Nat.zero_le _) k hk l hl y (hJ y hy).2.2 (hJ y hy).2.1
    simp only [iteratedDerivWithin_zero] at this
    calc |T.Omega l y| ≤ C2 * T.sigmaFlat l * T.Ufan l k 0 := this
      _ ≤ |C2| * T.sigmaFlat l * T.Ufan l k 0 := by
          apply mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) hσl.le) (by linarith)
      _ ≤ (F + |C2| * T.sigmaFlat l) * T.Ufan l k 0 := by nlinarith
  have hrate' : Kit.Weight.Bdd (F + |C2| * T.sigmaFlat l) (fun i ↦ T.Ufan l k (i + 1)) a
      (fun x ↦ κ * (T.Agrad l x * Real.sin (T.tauTilt l x))) (Icc a' b') :=
    fun m hm y hy ↦ (hrate m hm y hy).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C2]) (hUK.pos _).le)
  have hfin := Kit.Weight.Bdd.of_deriv hab hq hrate' h0Ω
  exact hfin (a + 1) le_rfl x hx

set_option maxHeartbeats 400000 in
-- 206678 heartbeats: 24 `omega`, 6 `nlinarith`, 15 `linarith`; 157-line proof, 23-line statement
/-- The fan step for the log wave vector lengths. -/
private theorem fan_step_aux_xinorm (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (hcur : ((∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.varpiS l ≤ T.varpiS l') ∧
    (∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
      T.varpiS l ≤ C * (T.sigmaFlat l * T.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.varpiS l' * T.Ufan l k i ≤ T.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.varpiS l' ^ (i + 1) ≤
      C * T.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ C))) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin (a + 1) (fun x ↦ Real.log ‖T.xiN l x‖) (Ici 0) t'| ≤
          C * T.Ufan (l - 1) k (a + 1) := by
  obtain ⟨M, hM1, hread⟩ := fan_kit NStar Cg hNuni T hT a hfan hcur
  obtain ⟨hψmono, _, hpos, ⟨Cσ, hσ⟩, _, ⟨_, _⟩, _, _, hshift, ⟨C10, h10⟩, -, -⟩ := hcur
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  have hM0 : 0 ≤ M := by linarith
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.sigmaFlat m := fun m ↦ (hpos m).2.2
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M + |Cσ| + |C10| + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hMN : M ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hCσN : |Cσ| ≤ N := by rw [hNdef]; linarith [abs_nonneg C10]
  have hC10N : |C10| ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ]
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE = 16 * 4 ^ a * M ^ 2 * ((2 * (2 * N) + 1) ^ 4 *
      ((2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a) ^ 2) := ⟨_, rfl⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  refine ⟨2 * N ^ 5 * cE, ?_⟩
  intro k hk l hl1 hl t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hψle : ∀ m, m ≤ k → T.psi0 (m + 1) ≤ 1 := fun m hm ↦ by
    have :=
      ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg (hT.state (k + 1) hk1)).1 (m + 1)
          (by omega) (by omega)).2.1
    linarith
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have htkm : T.t (k - 1) < T.t k := hSF.t_strictMono (by omega)
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hne : ∀ y ∈ Icc (T.t (k - 1)) (T.t (k + 1)), T.xiN l y ≠ 0 := fun y hy ↦
    fan_kit_aux_xi_ne NStar Cg T hT k hk l hl1 (by omega) y
      ⟨(hSF.t_strictMono.monotone (show l - 1 ≤ k - 1 by omega)).trans hy.1, hy.2⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max a₀ ((T.t (k - 1) + T.t k) / 2) := ⟨_, rfl⟩
  have ht0le : 0 ≤ T.t (k - 1) := by
    have := hSF.t_strictMono.monotone (Nat.zero_le (k - 1)); rwa [hSF.t_zero] at this
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.t k := by rw [ha₁]; exact max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact le_max_left _ _) le_rfl
  have hsub₁' : Icc a₁ (T.t (k + 1)) ⊆ Icc (T.t (k - 1)) (T.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)) le_rfl
  have hξC₁ : ContDiffOn ℝ ∞ (fun x ↦ Real.log ‖T.xiN l x‖) (Icc a₁ (T.t (k + 1))) :=
    ((hsm l hl).2.2.2.mono hsub₁).log fun y hy ↦ (norm_ne_zero_iff.2 (hne y (hsub₁' hy)))
  have hgoal := fan_kit_aux_glue (f := fun x ↦ Real.log ‖T.xiN l x‖) (i := a + 1)
    (B := 2 * N ^ 5 * cE * T.Ufan (l - 1) k (a + 1)) ha₁0 ha₁k htkk hξC₁ ?_
  · exact hgoal t' ht'
  intro a' b' hka hab hbk x hx
  obtain ⟨hneJ, hsmJ, hW, hW0, hτold, hτyoung, hΩold, hEold, -⟩ :=
    hread k hk (l - 1) (by omega) a' b' hka hab hbk
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.t k) (T.t (k + 1)) ∧ y < T.Tstar ∧
      y ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
      lt_trans (by linarith [hy.2]) (hSF.t_lt (k + 1)),
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hUJ := uniqueDiffOn_Icc hab
  have hterm' : ∀ l' ∈ Finset.range l,
      Kit.Weight.Bdd (2 * N ^ 4 * cE * T.varpiS l') (fun i ↦ T.Ufan (l - 1) k i) a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (unitVec (T.xiN l s))))
        (Icc a' b') := by
    intro l' hl'm
    have hl' : l' ≤ l - 1 := by have := Finset.mem_range.1 hl'm; omega
    have hψl' := hψ l'
    have hϖl' := hϖ l'
    have hσl' := hσp l'
    have hP0 : 0 ≤ M * T.psi0 (l' + 1) := mul_nonneg hM0 (hψ l').le
    have hτl : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan (l - 1) k i) a (T.tauTilt l)
        (Icc a' b') := by
      have h := hτyoung l (by omega) hl
      have hψll : T.psi0 (l - 1 + 1) ≤ T.psi0 (l' + 1) := hψmono l' (l - 1) hl'
      exact fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hψll hM0) (hW.pos m).le)
    have h :=
      (fan_entry_rows T (T.Omega l') (Reg.siteD T l') l l' hab a hW hW0 hP0
          (mul_nonneg hM0 (hσp l').le)
      (mul_nonneg (mul_nonneg hM0 (hψ l').le) (hϖ l').le) (hneJ l (by omega)) (hneJ l' (by omega))
      (hsmJ l hl).1 (hsmJ l' (by omega)).1 (hsmJ l' (by omega)).2.1 (hsmJ l' (by omega)).2.2.2.2
      hτl (hτold l' hl') (hΩold l' hl') (hEold l' hl' (by omega))).2.1
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ (hW.pos m).le)
    have hPle : M * T.psi0 (l' + 1) ≤ 2 * N := by nlinarith [hψle l' (by omega)]
    have hc_le : 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) ≤ cE := by
      rw [hcE]
      have hq : (2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 ≤ (2 * (2 * N) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have hr : (2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a ≤
          (2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a := by
        apply pow_le_pow_left₀ (by positivity)
        have : (M * T.psi0 (l' + 1)) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hP0 hPle 2
        nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hM0)
            (by nlinarith : (0 : ℝ) ≤ (2 * N) ^ 2 - (M * T.psi0 (l' + 1)) ^ 2)]
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
        (by positivity)
    have hsize : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l' ≤
        2 * N ^ 4 * T.varpiS l' := by
      have h1' : T.sigmaFlat l' * T.psi0 (l' + 1) ≤ N * T.varpiS l' :=
        (hσ l').1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l').le)
      have hM2 : M ^ 2 ≤ N ^ 3 := by
        nlinarith [pow_le_pow_left₀ hM0 hMN 2, pow_le_pow_right₀ hN1 (show 2 ≤ 3 by norm_num)]
      have b1 : M ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) ≤ N ^ 3 * (N * T.varpiS l') :=
        mul_le_mul hM2 h1' (mul_nonneg (hσp l').le (hψ l').le) (by positivity)
      have b2 : M * T.psi0 (l' + 1) * T.varpiS l' ≤ N ^ 4 * T.varpiS l' := by
        have : M * T.psi0 (l' + 1) ≤ N ^ 4 := by
          calc M * T.psi0 (l' + 1) ≤ M * 1 := mul_le_mul_of_nonneg_left (hψle l' (by omega)) hM0
            _ ≤ N ^ 4 := by nlinarith [pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num)]
        exact mul_le_mul_of_nonneg_right this (hϖ l').le
      nlinarith
    calc 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
          ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) *
          (M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l')
        ≤ cE * (2 * N ^ 4 * T.varpiS l') := mul_le_mul hc_le hsize (by positivity) hcE0
      _ = 2 * N ^ 4 * cE * T.varpiS l' := by ring
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.xiN l s)) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.tauTilt l s)) • e 0 + Real.cos (T.tauTilt l s) • e 1 : R2)) (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn (hsmJ l hl).1).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn (hsmJ l hl).1).smul contDiffOn_const))
    exact h.congr fun s hs ↦
        (fan_frame T l l s (hneJ l (by omega) s hs) (hneJ l (by omega) s hs) 0).1
  have hsumC : ∀ l' ∈ Finset.range l, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (unitVec (T.xiN l s))))
        (Icc a' b') := by
    intro l' hl'm
    have hl' : l' ≤ k := by have := Finset.mem_range.1 hl'm; omega
    exact huC.inner ℝ (((hsmJ l' hl').2.2.2.1).clm_apply huC)
  have hGsum := fan_kit_aux_sum_gen hab (Finset.range l)
    (fun l' s ↦ inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (unitVec (T.xiN l s))))
    (fun l' ↦ 2 * N ^ 4 * cE * T.varpiS l') (fun _ i ↦ T.Ufan (l - 1) k i) hsumC
      hterm' a le_rfl x hx
  have hder : ∀ y ∈ Icc a' b', derivWithin (fun x ↦ Real.log ‖T.xiN l x‖) (Icc a' b') y =
      -(∑ l' ∈ Finset.range l, inner ℝ (unitVec (T.xiN l y))
        ((Reg.siteD T l' y) (unitVec (T.xiN l y)))) := by
    intro y hy
    obtain ⟨hTT, -, -, -, hD, -⟩ := fan_ident NStar Cg T hT k hk y (hJ y hy).1 (hJ y hy).2.1
    have hd :=
      (TowerEstimates.covector_rates ((hTT l hl1 (by omega)).2.hasDerivWithinAt (s := Set.univ))
          (hneJ l (by omega) y hy)).1
    have hd' := (hasDerivWithinAt_univ.1 hd).hasDerivWithinAt (s := Icc a' b')
    rw [hd'.derivWithin (hUJ y hy), hD l (by omega), fan_kit_aux_Jdiag, mul_zero, zero_add]
  have hcongr : iteratedDerivWithin (a + 1) (fun x ↦ Real.log ‖T.xiN l x‖) (Icc a' b') x =
      iteratedDerivWithin a (fun y ↦ -(∑ l' ∈ Finset.range l,
        inner ℝ (unitVec (T.xiN l y)) ((Reg.siteD T l' y) (unitVec (T.xiN l y)))))
          (Icc a' b') x := by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun y hy ↦ hder y hy) hx]
  rw [hcongr, iteratedDerivWithin_fun_neg, abs_neg]
  refine hGsum.trans ?_
  have hsumϖ : ∑ l' ∈ Finset.range l, T.varpiS l' ≤ N * T.varpiS (l - 1) := by
    have hs1 := h10 0 l hl1
    simp only [zero_add, pow_one] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC10N) (hϖ _).le)
  calc ∑ l' ∈ Finset.range l, 2 * N ^ 4 * cE * T.varpiS l' * T.Ufan (l - 1) k a
      = 2 * N ^ 4 * cE * T.Ufan (l - 1) k a * ∑ l' ∈ Finset.range l, T.varpiS l' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * N ^ 4 * cE * T.Ufan (l - 1) k a * (N * T.varpiS (l - 1)) :=
        mul_le_mul_of_nonneg_left hsumϖ (mul_nonneg (by positivity) (hW.pos a).le)
    _ = 2 * N ^ 5 * cE * (T.varpiS (l - 1) * T.Ufan (l - 1) k a) := by ring
    _ ≤ 2 * N ^ 5 * cE * T.Ufan (l - 1) k (a + 1) :=
        mul_le_mul_of_nonneg_left (hshift (l - 1) (l - 1) k a le_rfl (by omega)) (by positivity)

/-- Weighted bounds on the difference of the cross shears read in the frames of two layers. -/
theorem fan_step_aux_tilt_diff (T : TowerData κ Pr) (k l l' : ℕ) (Ω : ℝ → ℝ) {a' b' : ℝ}
    (hab : a' < b') (a : ℕ)
    {K Pl P' SΩ e₀ N : ℝ} {W : ℕ → ℝ} (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0) (hPl : 0 ≤ Pl)
    (hPlP : Pl ≤ P')
    (hPN : P' ≤ N) (hS : 0 ≤ SΩ)
    (hnek : ∀ y ∈ Icc a' b', T.xiN k y ≠ 0) (hnel : ∀ y ∈ Icc a' b', T.xiN l y ≠ 0)
    (hne' : ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hτkC : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a' b'))
    (hτlC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b')) (hΩ'C : ContDiffOn ℝ ∞ (Ω) (Icc a' b'))
    (hE'C : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (Icc a' b'))
    (hτk : Kit.Weight.Bdd Pl W a (T.tauTilt k) (Icc a' b'))
    (hτl : Kit.Weight.Bdd Pl W a (T.tauTilt l) (Icc a' b'))
    (hτ' : Kit.Weight.Bdd P' W a (T.tauTilt l') (Icc a' b'))
    (hΩ' : Kit.Weight.Bdd SΩ W a (Ω) (Icc a' b'))
    (hE' : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W a
      (fun s ↦ inner ℝ (e i) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e j)))
        (Icc a' b')) :
    Kit.Weight.Bdd (8 * 4 ^ a * K ^ 2 * ((4 * N + 1) * (2 ^ a * K * ((4 * N) ^ 2 + 1) + 1) ^ a) ^
      2 * (4 * N + 1) *
        Pl * (SΩ * P' + e₀)) W a
      (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
        inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))
          (Icc a' b') := by
  have hK := hW.K_pos
  have hP' : 0 ≤ P' := hPl.trans hPlP
  have hN0 : 0 ≤ N := hP'.trans hPN
  have hUJ := uniqueDiffOn_Icc hab
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    norm_cast; exact le_top
  obtain ⟨cS, hcS⟩ : ∃ cS : ℝ, cS = (4 * N + 1) * (2 ^ a * K * ((4 * N) ^ 2 + 1) + 1) ^ a :=
    ⟨_, rfl⟩
  have hcore1 : (1 : ℝ) ≤ (2 ^ a * K * ((4 * N) ^ 2 + 1) + 1) ^ a :=
    one_le_pow₀
      (by nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hK.le)
           (by positivity : (0 : ℝ) ≤ (4 * N) ^ 2 + 1)])
  have hcS1 : 1 ≤ cS := by rw [hcS]; nlinarith
  have hcS0 : 0 ≤ cS := by linarith
  have hcmono : ∀ F, 0 ≤ F → F ≤ 4 * N → (F + 1) * (2 ^ a * K * (F ^ 2 + 1) + 1) ^ a ≤ cS :=
    fun F hF hF4 ↦ by
    rw [hcS]; exact fan_kit_aux_cmono a hK.le hF hF4
  have hDmC : ContDiffOn ℝ ∞ (fun y ↦ T.tauTilt k y - T.tauTilt l y) (Icc a' b') := hτkC.sub hτlC
  have hDpC : ContDiffOn ℝ ∞ (fun y ↦ T.tauTilt k y + T.tauTilt l y) (Icc a' b') := hτkC.add hτlC
  have hDm : Kit.Weight.Bdd (2 * Pl) W a (fun y ↦ T.tauTilt k y - T.tauTilt l y) (Icc a' b') := by
    intro m hm y hy
    rw [fan_kit_aux_dsub hy hUJ ((hτkC.contDiffWithinAt hy).of_le (le_top' m))
        ((hτlC.contDiffWithinAt hy).of_le (le_top' m))]
    calc _ ≤ |iteratedDerivWithin m (T.tauTilt k) (Icc a' b') y| +
          |iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y| := abs_sub _ _
      _ ≤ Pl * W m + Pl * W m := add_le_add (hτk m hm y hy) (hτl m hm y hy)
      _ = 2 * Pl * W m := by ring
  have hDp : Kit.Weight.Bdd (2 * Pl) W a (fun y ↦ T.tauTilt k y + T.tauTilt l y) (Icc a' b') := by
    intro m hm y hy
    rw [iteratedDerivWithin_fun_add hy hUJ ((hτkC.contDiffWithinAt hy).of_le (le_top' m))
        ((hτlC.contDiffWithinAt hy).of_le (le_top' m))]
    calc _ ≤ |iteratedDerivWithin m (T.tauTilt k) (Icc a' b') y| +
          |iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y| := abs_add_le _ _
      _ ≤ Pl * W m + Pl * W m := add_le_add (hτk m hm y hy) (hτl m hm y hy)
      _ = 2 * Pl * W m := by ring
  have h2Pl : 2 * Pl ≤ 4 * N := by linarith
  obtain ⟨hsDm, -⟩ := fan_kit_aux_sincos hab hW hW0 hDmC (by linarith : (0 : ℝ) ≤ 2 * Pl) a hDm
  obtain ⟨hsDp, hcDp⟩ := fan_kit_aux_sincos hab hW hW0 hDpC (by linarith : (0 : ℝ) ≤ 2 * Pl) a hDp
  have hc1 := hcmono (2 * Pl) (by linarith) h2Pl
  have hsD : Kit.Weight.Bdd (2 * Pl * cS) W a (fun y ↦
      Real.sin (T.tauTilt k y - T.tauTilt l y)) (Icc a' b') :=
    fun m hm y hy ↦ (hsDm m hm y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc1 (by linarith)) (hW.pos m).le)
  have h5N : 2 * Pl * ((2 * Pl + 1) * (2 ^ a * K * ((2 * Pl) ^ 2 + 1) + 1) ^ a) ≤ (4 * N + 1) * cS ∧
      (2 * Pl + 1) * (2 ^ a * K * ((2 * Pl) ^ 2 + 1) + 1) ^ a ≤ (4 * N + 1) * cS := by
    constructor
    · calc _ ≤ 4 * N * cS := mul_le_mul h2Pl hc1 (by positivity) (by positivity)
        _ ≤ (4 * N + 1) * cS := by nlinarith
    · exact hc1.trans (by nlinarith [mul_nonneg hN0 hcS0])
  have hcP : Kit.Weight.Bdd ((4 * N + 1) * cS) W a (fun y ↦
      Real.cos (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    fun m hm y hy ↦ (hcDp m hm y hy).trans (mul_le_mul_of_nonneg_right h5N.2 (hW.pos m).le)
  have hsP : Kit.Weight.Bdd ((4 * N + 1) * cS) W a (fun y ↦
      Real.sin (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    fun m hm y hy ↦ (hsDp m hm y hy).trans (mul_le_mul_of_nonneg_right h5N.1 (hW.pos m).le)
  have hsDC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt k y - T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hDmC
  have hcPC : ContDiffOn ℝ ∞ (fun y ↦ Real.cos (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hDpC
  have hsPC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hDpC
  have hEC : ∀ i j : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (e i) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e j)))
        (Icc a' b') := by
    intro i j
    have h :=
      (((innerSL ℝ (e i : R2)).comp
          (ContinuousLinearMap.apply ℝ R2 (e j))).contDiff.comp_contDiffOn hE'C)
    exact h.congr fun s _ ↦ by simp
  obtain ⟨E00, hE00⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 0) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 0)) := ⟨_, rfl⟩
  obtain ⟨E01, hE01⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 0) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 1)) := ⟨_, rfl⟩
  obtain ⟨E10, hE10⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 1) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 0)) := ⟨_, rfl⟩
  obtain ⟨E11, hE11⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 1) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 1)) := ⟨_, rfl⟩
  have hE00C : ContDiffOn ℝ ∞ E00 (Icc a' b') := by rw [hE00]; exact hEC 0 0
  have hE01C : ContDiffOn ℝ ∞ E01 (Icc a' b') := by rw [hE01]; exact hEC 0 1
  have hE10C : ContDiffOn ℝ ∞ E10 (Icc a' b') := by rw [hE10]; exact hEC 1 0
  have hE11C : ContDiffOn ℝ ∞ E11 (Icc a' b') := by rw [hE11]; exact hEC 1 1
  have hE00B : Kit.Weight.Bdd e₀ W a E00 (Icc a' b') := by rw [hE00]; exact hE' 0 0
  have hE01B : Kit.Weight.Bdd e₀ W a E01 (Icc a' b') := by rw [hE01]; exact hE' 0 1
  have hE10B : Kit.Weight.Bdd e₀ W a E10 (Icc a' b') := by rw [hE10]; exact hE' 1 0
  have hE11B : Kit.Weight.Bdd e₀ W a E11 (Icc a' b') := by rw [hE11]; exact hE' 1 1
  have hdC : ContDiffOn ℝ ∞ (fun s ↦ (E00 s - E11 s) / 2) (Icc a' b') :=
    (hE00C.sub hE11C).div_const _
  have hsC : ContDiffOn ℝ ∞ (fun s ↦ (E01 s + E10 s) / 2) (Icc a' b') :=
    (hE01C.add hE10C).div_const _
  have hdB : Kit.Weight.Bdd e₀ W a (fun s ↦ (E00 s - E11 s) / 2) (Icc a' b') := by
    intro m hm y hy
    have hdiv : (fun s ↦ (E00 s - E11 s) / 2) = fun s ↦
        (1/2 : ℝ) * (E00 s - E11 s) := by funext s; ring
    rw [hdiv, iteratedDerivWithin_const_mul hy hUJ _
        (((hE00C.sub hE11C).contDiffWithinAt hy).of_le (le_top' m)),
      fan_kit_aux_dsub hy hUJ ((hE00C.contDiffWithinAt hy).of_le (le_top' m))
        ((hE11C.contDiffWithinAt hy).of_le (le_top' m)),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    calc _ ≤ (1/2 : ℝ) * (e₀ * W m + e₀ * W m) :=
          mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hE00B m hm y hy) (hE11B m hm y hy))) (by norm_num)
      _ = e₀ * W m := by ring
  have hsB : Kit.Weight.Bdd e₀ W a (fun s ↦ (E01 s + E10 s) / 2) (Icc a' b') := by
    intro m hm y hy
    have hdiv : (fun s ↦ (E01 s + E10 s) / 2) = fun s ↦
        (1/2 : ℝ) * (E01 s + E10 s) := by funext s; ring
    rw [hdiv, iteratedDerivWithin_const_mul hy hUJ _
        (((hE01C.add hE10C).contDiffWithinAt hy).of_le (le_top' m)),
      iteratedDerivWithin_fun_add hy hUJ ((hE01C.contDiffWithinAt hy).of_le (le_top' m))
        ((hE10C.contDiffWithinAt hy).of_le (le_top' m)),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    calc _ ≤ (1/2 : ℝ) * (e₀ * W m + e₀ * W m) :=
          mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add (hE01B m hm y hy) (hE10B m hm y hy))) (by norm_num)
      _ = e₀ * W m := by ring
  have hQC : ContDiffOn ℝ ∞ (fun y ↦
      2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    (contDiffOn_const.mul hτ'C).sub hDpC
  have hQ : Kit.Weight.Bdd (4 * P') W a (fun y ↦
      2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') := by
    intro m hm y hy
    rw [fan_kit_aux_dsub hy hUJ
        (((contDiffOn_const.mul hτ'C).contDiffWithinAt hy).of_le (le_top' m))
      ((hDpC.contDiffWithinAt hy).of_le (le_top' m)),
      iteratedDerivWithin_const_mul hy hUJ _ ((hτ'C.contDiffWithinAt hy).of_le (le_top' m))]
    calc _ ≤ |2 * iteratedDerivWithin m (T.tauTilt l') (Icc a' b') y| +
          |iteratedDerivWithin m (fun y ↦ T.tauTilt k y + T.tauTilt l y) (Icc a' b') y| :=
            abs_sub _ _
      _ ≤ 2 * (P' * W m) + 2 * Pl * W m := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hτ' m hm y hy) (by norm_num)) (hDp m hm y hy)
      _ ≤ 4 * P' * W m := by nlinarith [mul_le_mul_of_nonneg_right hPlP (hW.pos m).le]
  have h4P : 4 * P' ≤ 4 * N := by linarith
  obtain ⟨hsQ0, -⟩ := fan_kit_aux_sincos hab hW hW0 hQC (by linarith : (0 : ℝ) ≤ 4 * P') a hQ
  have hsQ : Kit.Weight.Bdd (4 * P' * cS) W a
      (fun y ↦ Real.sin (2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y))) (Icc a' b') :=
    fun m hm y hy ↦ (hsQ0 m hm y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcmono _ (by linarith) h4P) (by linarith)) (hW.pos m).le)
  have hsQC : ContDiffOn ℝ ∞ (fun y ↦
      Real.sin (2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y))) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hQC
  have hP1 := Kit.Weight.Bdd.mul hab hW (hdC.of_le (le_top' a)) (hcPC.of_le (le_top' a)) hdB hcP
  have hP2 := Kit.Weight.Bdd.mul hab hW (hsC.of_le (le_top' a)) (hsPC.of_le (le_top' a)) hsB hsP
  have hP3 := Kit.Weight.Bdd.mul hab hW (hΩ'C.of_le (le_top' a)) (hsQC.of_le (le_top' a)) hΩ' hsQ
  have h12C := (hdC.mul hcPC).add (hsC.mul hsPC)
  have hP12 := Kit.Weight.Bdd.add hab ((hdC.mul hcPC).of_le (le_top' a))
      ((hsC.mul hsPC).of_le (le_top' a)) hP1 hP2
  have hP12' := Kit.Weight.Bdd.const_mul hab 2 (h12C.of_le (le_top' a)) hP12
  have hbrC := ((contDiffOn_const (c := (2 : ℝ))).mul h12C).add (hΩ'C.mul hsQC)
  have hbr :=
    Kit.Weight.Bdd.add hab (((contDiffOn_const (c := (2 : ℝ))).mul h12C).of_le (le_top' a))
      ((hΩ'C.mul hsQC).of_le (le_top' a)) hP12' hP3
  have hbrsize : |(2 : ℝ)| * (2 ^ a * K * e₀ * ((4 * N + 1) * cS) +
      2 ^ a * K * e₀ * ((4 * N + 1) * cS)) +
      2 ^ a * K * SΩ * (4 * P' * cS) ≤ 4 * 2 ^ a * K * cS * (4 * N + 1) * (SΩ * P' + e₀) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx : 0 ≤ 2 ^ a * K * cS * SΩ * P' := by positivity
    nlinarith [hx]
  have hbr' : Kit.Weight.Bdd (4 * 2 ^ a * K * cS * (4 * N + 1) * (SΩ * P' + e₀)) W a
      _ (Icc a' b') :=
    fun m hm y hy ↦ (hbr m hm y hy).trans (mul_le_mul_of_nonneg_right hbrsize (hW.pos m).le)
  have hprod := Kit.Weight.Bdd.mul hab hW (hsDC.of_le (le_top' a)) (hbrC.of_le (le_top' a)) hsD hbr'
  have h2a : (2 : ℝ) ^ a * 2 ^ a = 4 ^ a := by rw [← mul_pow]; norm_num
  have hprodsize : 2 ^ a * K * (2 * Pl * cS) * (4 * 2 ^ a * K * cS * (4 * N + 1) * (SΩ * P' + e₀)) =
      8 * 4 ^ a * K ^ 2 * cS ^ 2 * (4 * N + 1) * Pl * (SΩ * P' + e₀) := by rw [← h2a]; ring
  intro m hm y hy
  have heq : Set.EqOn (fun s ↦
      inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
        inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))
      (fun y ↦ Real.sin (T.tauTilt k y - T.tauTilt l y) *
        (2 * ((fun s ↦ (E00 s - E11 s) / 2) y * Real.cos (T.tauTilt k y + T.tauTilt l y) +
            (fun s ↦ (E01 s + E10 s) / 2) y * Real.sin (T.tauTilt k y + T.tauTilt l y)) +
          Ω y * Real.sin (2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y)))) (Icc a' b') := by
    intro z hz
    have hk0 := hnek z hz
    have hl0 := hnel z hz
    have hl'0 := hne' z hz
    have hsplit : ∀ v w : R2, inner ℝ v ((Reg.siteD T l' z) w) =
        inner ℝ v ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) w) +
          Ω z * inner ℝ v (Layer.shearCLM (T.xi l' z) w) := by
      intro v w
      rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right]; ring
    obtain ⟨-, hk2, -, hk4, -⟩ :=
      fan_frame T k l' z hk0 hl'0 (Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z))
    obtain ⟨-, hl2, -, hl4, -⟩ :=
      fan_frame T l l' z hl0 hl'0 (Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z))
    simp only
    rw [hsplit, hsplit, hk2, hl2, hk4, hl4, hE00, hE01, hE10, hE11]
    have key := fan_kit_aux_trig_cancel
      ((inner ℝ (e 0) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 1)) -
        inner ℝ (e 1) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 0))) / 2)
      ((inner ℝ (e 0) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 0)) -
        inner ℝ (e 1) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 1))) / 2)
      ((inner ℝ (e 0) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 1)) +
        inner ℝ (e 1) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 0))) / 2)
      (Ω z) (T.tauTilt k z) (T.tauTilt l z) (T.tauTilt l' z)
    linarith [key]
  rw [iteratedDerivWithin_congr heq hy]
  have h := hprod m hm y hy
  rw [hprodsize] at h
  exact h.trans (le_of_eq (by subst hcS; ring))

set_option maxHeartbeats 400000 in
-- 330487 heartbeats: 25 `linarith`, 23 `omega`, 17 `positivity`; 389-line proof, 30-line statement
/-- The fan step for the older tilts: the derivative of order `a + 1` is at most
`C ∑ psi0 varpi^(a + 1)`. -/
private theorem fan_step_aux_tilt (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (hcur : ((∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.varpiS l ≤ T.varpiS l') ∧
    (∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
      T.varpiS l ≤ C * (T.sigmaFlat l * T.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.varpiS l' * T.Ufan l k i ≤ T.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.varpiS l' ^ (i + 1) ≤
      C * T.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ C)))
    (hrho : ((∃ c : ℝ, 0 < c ∧ ∀ m, 1 ≤ m → c ≤ T.rho m * T.psi0 (m + 1) ^ 2) ∧
      (∀ m, 1 ≤ m → T.Aflat m = T.rho m * T.Aflat (m - 1)) ∧ (∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.rho m) ∧
      (∃ C : ℝ, ∀ l k i, l ≤ k → ∑ l' ∈ Finset.Ico l k,
        T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤
        C * (T.psi0 (l + 1) * T.Ufan l k (i + 1)))))
    (hlev : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt k) (Ici 0) t'| ≤ C * T.psi0 (k + 1) * T.varpiS k ^ i) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, l < k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ (a + 1) := by
  obtain ⟨M, hM1, hread⟩ := fan_kit NStar Cg hNuni T hT a hfan hcur
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, _, ⟨_, _⟩, hcur_eq, hterm,
      hshift, ⟨C10, h10⟩, -, -⟩ := hcur
  obtain ⟨-, -, -, ⟨CI, hIco⟩⟩ := hrho
  obtain ⟨CL, hL⟩ := hlev
  obtain ⟨C1, _⟩ := hfan.tilt
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  have hM0 : 0 ≤ M := by linarith
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.sigmaFlat m := fun m ↦ (hpos m).2.2
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M + |Cσ| + |C10| + |CI| + |CL| + |C1| + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI,
        abs_nonneg CL, abs_nonneg C1]
  have hN0 : 0 ≤ N := by linarith
  have hMN : M ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI,
        abs_nonneg CL, abs_nonneg C1]
  have hCσN : |Cσ| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg C10, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hC10N : |C10| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hCIN : |CI| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CL, abs_nonneg C1]
  have hCLN : |CL| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI, abs_nonneg C1]
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE = 16 * 4 ^ a * M ^ 2 * ((2 * (2 * N) + 1) ^ 4 *
      ((2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a) ^ 2) := ⟨_, rfl⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  obtain ⟨cT, hcT⟩ : ∃ cT : ℝ, cT =
      8 * 4 ^ a * M ^ 2 * ((4 * M + 1) * (2 ^ a * M * ((4 * M) ^ 2 + 1) + 1) ^ a) ^ 2 *
      (4 * M + 1) := ⟨_, rfl⟩
  have hcT0 : 0 ≤ cT := by rw [hcT]; positivity
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = (2 * cT * N ^ 5 + 2 * N ^ 5 * cE) + 2 * N + N :=
    ⟨_, rfl⟩
  refine ⟨Cfin, ?_⟩
  intro k hk l hl t' ht'
  have hlk : l ≤ k := hl.le
  have hk1 : 1 ≤ k + 1 := by omega
  have hψle : ∀ m, m ≤ k → T.psi0 (m + 1) ≤ 1 := fun m hm ↦ by
    have :=
      ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg (hT.state (k + 1) hk1)).1 (m + 1)
          (by omega) (by omega)).2.1
    linarith
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max a₀ (T.t k / 2) := ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.t k := by rw [ha₁]; exact max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact le_max_left _ _) le_rfl
  have hτC₁ : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a₁ (T.t (k + 1))) := (hsm l hlk).1.mono hsub₁
  have hcur0 : 0 ≤ ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ (a + 1) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)
  have hgoal := fan_kit_aux_glue (f := T.tauTilt l) (i := a + 1)
    (B := Cfin * ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ (a + 1)) ha₁0 ha₁k htkk hτC₁ ?_
  · exact hgoal t' ht'
  intro a' b' hka hab hbk x hx
  obtain ⟨hne, hsmJ, hW, hW0, hτold, hτyoung, hΩold, hEold, -⟩ := hread k hk l hlk a' b' hka hab hbk
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.t k) (T.t (k + 1)) ∧ y < T.Tstar ∧
      y ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
      lt_trans (by linarith [hy.2]) (hSF.t_lt (k + 1)),
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hUJ := uniqueDiffOn_Icc hab
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    norm_cast; exact le_top
  have hcur_l : ∀ i, T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i :=
    fun i ↦ hcur_eq l k i hlk
  have hR2term : ∀ l' ∈ Finset.Ico l k,
      Kit.Weight.Bdd (2 * N ^ 4 * cE * T.varpiS l' * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l' k i) a
        (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
          (Icc a' b') := by
    intro l' hl'm
    obtain ⟨_, hl'2⟩ := Finset.mem_Ico.1 hl'm
    obtain ⟨hne', hsmJ', hW', hW0', hτold', hτyoung', hΩold', hEold', -⟩ :=
      hread k hk l' hl'2.le a' b' hka hab hbk
    have hψl' := hψ l'
    have hϖl' := hϖ l'
    have hσl' := hσp l'
    have hP0 : 0 ≤ M * T.psi0 (l' + 1) := mul_nonneg hM0 (hψ l').le
    have h :=
      (fan_entry_rows T (T.Omega l') (Reg.siteD T l') k l' hab a hW' hW0' hP0
          (mul_nonneg hM0 (hσp l').le)
      (mul_nonneg (mul_nonneg hM0 (hψ l').le) (hϖ l').le) (hne' k (by omega)) (hne' l' (by omega))
      (hsmJ' k le_rfl).1 (hsmJ' l' hl'2.le).1 (hsmJ' l' hl'2.le).2.1 (hsmJ' l' hl'2.le).2.2.2.2
      (hτyoung' k hl'2.le le_rfl) (hτold' l' le_rfl) (hΩold' l' le_rfl) (hEold' l' le_rfl hl'2)).1
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ ((hW'.pos m).le))
    have hPle : M * T.psi0 (l' + 1) ≤ 2 * N := by nlinarith [hψle l' (by omega)]
    have hc_le : 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) ≤ cE := by
      rw [hcE]
      have hq : (2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 ≤ (2 * (2 * N) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have hr : (2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a ≤
          (2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a := by
        apply pow_le_pow_left₀ (by positivity)
        have : (M * T.psi0 (l' + 1)) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hP0 hPle 2
        have h4 : 4 * (M * T.psi0 (l' + 1)) ^ 2 + 1 ≤ 4 * (2 * N) ^ 2 + 1 := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (pow_pos two_pos a).le hM0)
        linarith
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
        (by positivity)
    have hsize : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ^ 2 +
        M * T.psi0 (l' + 1) * T.varpiS l' ≤
        2 * N ^ 4 * T.varpiS l' * T.psi0 (l' + 1) := by
      have h1' : T.sigmaFlat l' * T.psi0 (l' + 1) ≤ N * T.varpiS l' :=
        (hσ l').1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l').le)
      have hx : 0 ≤ T.psi0 (l' + 1) * T.varpiS l' := mul_nonneg (hψ l').le (hϖ l').le
      have hM3N : M ^ 3 * N ≤ N ^ 4 := by
        calc M ^ 3 * N ≤ N ^ 3 * N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0 hMN 3) hN0
          _ = N ^ 4 := by ring
      have hMN4 : M ≤ N ^ 4 := hMN.trans (le_self_pow₀ hN1 (by norm_num))
      have t1 : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ^ 2 ≤
          N ^ 4 * (T.psi0 (l' + 1) * T.varpiS l') := by
        calc M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ^ 2 =
              M ^ 3 * T.psi0 (l' + 1) * (T.sigmaFlat l' * T.psi0 (l' + 1)) := by ring
          _ ≤ M ^ 3 * T.psi0 (l' + 1) * (N * T.varpiS l') :=
              mul_le_mul_of_nonneg_left h1' (mul_nonneg (pow_nonneg hM0 3) (hψ l').le)
          _ = (M ^ 3 * N) * (T.psi0 (l' + 1) * T.varpiS l') := by ring
          _ ≤ N ^ 4 * (T.psi0 (l' + 1) * T.varpiS l') := mul_le_mul_of_nonneg_right hM3N hx
      have t2 : M * T.psi0 (l' + 1) * T.varpiS l' ≤ N ^ 4 * (T.psi0 (l' + 1) * T.varpiS l') := by
        calc M * T.psi0 (l' + 1) * T.varpiS l' = M * (T.psi0 (l' + 1) * T.varpiS l') := by ring
          _ ≤ N ^ 4 * (T.psi0 (l' + 1) * T.varpiS l') := mul_le_mul_of_nonneg_right hMN4 hx
      calc _ ≤ N ^ 4 * (T.psi0 (l' + 1) * T.varpiS l') +
            N ^ 4 * (T.psi0 (l' + 1) * T.varpiS l') := add_le_add t1 t2
        _ = 2 * N ^ 4 * T.varpiS l' * T.psi0 (l' + 1) := by ring
    calc 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
          ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) *
          (M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ^ 2 + M * T.psi0 (l' + 1) * T.varpiS l')
        ≤ cE * (2 * N ^ 4 * T.varpiS l' * T.psi0 (l' + 1)) :=
          mul_le_mul hc_le hsize (by positivity) hcE0
      _ = 2 * N ^ 4 * cE * T.varpiS l' * T.psi0 (l' + 1) := by ring
  have hR2C : ∀ l' ∈ Finset.Ico l k, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
        (Icc a' b') := by
    intro l' hl'm
    obtain ⟨-, hl'2⟩ := Finset.mem_Ico.1 hl'm
    have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.xiN k s)) (Icc a' b') := by
      have h : ContDiffOn ℝ ∞ (fun s ↦
          ((-Real.sin (T.tauTilt k s)) • e 0 + Real.cos (T.tauTilt k s) • e 1 : R2)) (Icc a' b') :=
        (((Real.contDiff_sin.comp_contDiffOn (hsmJ k le_rfl).1).neg.smul contDiffOn_const).add
          ((Real.contDiff_cos.comp_contDiffOn (hsmJ k le_rfl).1).smul contDiffOn_const))
      exact h.congr fun s hs ↦
          (fan_frame T k k s (hne k (by omega) s hs) (hne k (by omega) s hs) 0).1
    have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.xiN k s))) (Icc a' b') := by
      have hp : ContDiff ℝ ∞ (perp : R2 → R2) := by
        have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
        rw [this]
        exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.neg.smul contDiff_const).add
          ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const))
      exact hp.comp_contDiffOn huC
    exact huC.inner ℝ (((hsmJ l' hl'2.le).2.2.2.1).clm_apply hpC)
  have hψl_ := hψ l
  have hR2 : ∀ m ≤ a, ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦ ∑ l' ∈ Finset.Ico l k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
          (Icc a' b') y| ≤
        2 * N ^ 5 * cE * (T.psi0 (l + 1) * T.Ufan l k (m + 1)) := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.Ico l k) _ (fun l' ↦
        2 * N ^ 4 * cE * T.varpiS l' * T.psi0 (l' + 1))
      (fun l' i ↦ T.Ufan l' k i) hR2C hR2term m hm y hy
    refine h.trans ?_
    have hs := hIco l k m hlk
    calc ∑ l' ∈ Finset.Ico l k, 2 * N ^ 4 * cE * T.varpiS l' * T.psi0 (l' + 1) * T.Ufan l' k m
        = 2 * N ^ 4 * cE * ∑ l' ∈ Finset.Ico l k,
          T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * N ^ 4 * cE * (CI * (T.psi0 (l + 1) * T.Ufan l k (m + 1))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 2 * N ^ 4 * cE * (N * (T.psi0 (l + 1) * T.Ufan l k (m + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCIN)
              (mul_nonneg (hψ l).le (hW.pos _).le)
      _ = 2 * N ^ 5 * cE * (T.psi0 (l + 1) * T.Ufan l k (m + 1)) := by ring
  have hτl := hτold l le_rfl
  have hτk := hτyoung k hlk le_rfl
  have hτlC := (hsmJ l hlk).1
  have hτkC := (hsmJ k le_rfl).1
  have hψl1 := hψle l (by omega)
  have hR1term : ∀ l' ∈ Finset.range l,
      Kit.Weight.Bdd (2 * cT * N ^ 4 * T.psi0 (l + 1) * T.varpiS l') (fun i ↦ T.Ufan l k i) a
        (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
          inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))
            (Icc a' b') := by
    intro l' hl'm
    have hl' : l' < l := Finset.mem_range.1 hl'm
    have hl'k : l' ≤ k := by omega
    have hψl' := hψ l'
    have hϖl' := hϖ l'
    have hσl' := hσp l'
    obtain ⟨hτ'C, hΩ'C, -, -, hE'C⟩ := hsmJ l' hl'k
    have hPl : 0 ≤ M * T.psi0 (l + 1) := mul_nonneg hM0 (hψ l).le
    have hPlP : M * T.psi0 (l + 1) ≤ M * T.psi0 (l' + 1) :=
      mul_le_mul_of_nonneg_left (hψmono l' l hl'.le) hM0
    have hPN : M * T.psi0 (l' + 1) ≤ M := by nlinarith [hψle l' hl'k]
    have h := fan_step_aux_tilt_diff T k l l' (T.Omega l') hab a hW hW0 hPl hPlP hPN
        (mul_nonneg hM0 (hσp l').le)
      (hne k (by omega)) (hne l (by omega)) (hne l' (by omega))
      hτkC hτlC hτ'C hΩ'C hE'C hτk hτl (hτold l' hl'.le) (hΩold l' hl'.le)
        (hEold l' hl'.le (by omega))
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ (hW.pos m).le)
    rw [← hcT]
    have hsize : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l' ≤
        2 * N ^ 3 * T.varpiS l' := by
      have h1' : T.sigmaFlat l' * T.psi0 (l' + 1) ≤ N * T.varpiS l' :=
        (hσ l').1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l').le)
      have e1 : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) =
          M ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) := by ring
      have hM2 : M ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hM0 hMN 2
      have b1 : M ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) ≤ N ^ 2 * (N * T.varpiS l') :=
        mul_le_mul hM2 h1' (mul_nonneg (hσp l').le (hψ l').le) (by positivity)
      have b2 : M * T.psi0 (l' + 1) * T.varpiS l' ≤ N ^ 3 * T.varpiS l' := by
        have : M * T.psi0 (l' + 1) ≤ N ^ 3 := by
          calc M * T.psi0 (l' + 1) ≤ M * 1 := mul_le_mul_of_nonneg_left (hψle l' hl'k) hM0
            _ ≤ N ^ 3 := by rw [mul_one]; exact hMN.trans (le_self_pow₀ hN1 (by norm_num))
        exact mul_le_mul_of_nonneg_right this (hϖ l').le
      calc _ = M ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) *
            T.varpiS l' := by rw [e1]
        _ ≤ N ^ 2 * (N * T.varpiS l') + N ^ 3 * T.varpiS l' := add_le_add b1 b2
        _ = 2 * N ^ 3 * T.varpiS l' := by ring
    calc cT * (M * T.psi0 (l + 1)) * (M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) +
        M * T.psi0 (l' + 1) * T.varpiS l')
        ≤ cT * (N * T.psi0 (l + 1)) * (2 * N ^ 3 * T.varpiS l') := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hMN (hψ l).le) hcT0) hsize
            (by positivity) (by positivity)
      _ = 2 * cT * N ^ 4 * T.psi0 (l + 1) * T.varpiS l' := by ring
  have huC : ∀ j, j ≤ k → ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.xiN j s)) (Icc a' b') := by
    intro j hj
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.tauTilt j s)) • e 0 + Real.cos (T.tauTilt j s) • e 1 : R2)) (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn (hsmJ j hj).1).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn (hsmJ j hj).1).smul contDiffOn_const))
    exact h.congr fun s hs ↦ (fan_frame T j j s (hne j (by omega) s hs) (hne j (by omega) s hs) 0).1
  have hperpC : ContDiff ℝ ∞ (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.neg.smul contDiff_const).add
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const))
  have hentC : ∀ j, j ≤ k → ∀ l', l' ≤ k → ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.xiN j s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN j s)))))
        (Icc a' b') :=
    fun j hj l' hl' ↦
      (huC j hj).inner ℝ (((hsmJ l' hl').2.2.2.1).clm_apply (hperpC.comp_contDiffOn (huC j hj)))
  have hR1C : ∀ l' ∈ Finset.range l, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
        inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))
          (Icc a' b') := by
    intro l' hl'm
    have hl'k : l' ≤ k := by have := Finset.mem_range.1 hl'm; omega
    exact (hentC k le_rfl l' hl'k).sub (hentC l hlk l' hl'k)
  have hR1 : ∀ m ≤ a, ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦ ∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
          inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s))))))
            (Icc a' b') y| ≤
        2 * cT * N ^ 5 * (T.psi0 (l + 1) * T.Ufan l k (m + 1)) := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range l) (fun l' s ↦
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
          inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))
      (fun l' ↦ 2 * cT * N ^ 4 * T.psi0 (l + 1) * T.varpiS l') (fun _ i ↦ T.Ufan l k i)
      (fun l' hl' ↦ hR1C l' hl') (fun l' hl' ↦ hR1term l' hl') m hm y hy
    refine h.trans ?_
    have hsumϖ : ∑ l' ∈ Finset.range l, T.varpiS l' ≤ N * T.varpiS l := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl1
      · subst hl0; simp only [Finset.range_zero, Finset.sum_empty]; exact mul_nonneg hN0 (hϖ 0).le
      · have hs1 := h10 0 l hl1
        simp only [zero_add, pow_one] at hs1
        calc ∑ l' ∈ Finset.range l, T.varpiS l' ≤ C10 * T.varpiS (l - 1) := hs1
          _ ≤ |C10| * T.varpiS l :=
            mul_le_mul (le_abs_self _) (hϖmono (l - 1) l (by omega)) (hϖ _).le (abs_nonneg _)
          _ ≤ N * T.varpiS l := mul_le_mul_of_nonneg_right hC10N (hϖ l).le
    have hshl := hshift l l k m le_rfl hlk
    calc ∑ l' ∈ Finset.range l, 2 * cT * N ^ 4 * T.psi0 (l + 1) * T.varpiS l' * T.Ufan l k m
        = 2 * cT * N ^ 4 * T.psi0 (l + 1) * T.Ufan l k m * ∑ l' ∈ Finset.range l, T.varpiS l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * cT * N ^ 4 * T.psi0 (l + 1) * T.Ufan l k m * (N * T.varpiS l) :=
          mul_le_mul_of_nonneg_left hsumϖ (by have := (hψ l).le; have := (hW.pos m).le; positivity)
      _ = 2 * cT * N ^ 5 * T.psi0 (l + 1) * (T.varpiS l * T.Ufan l k m) := by ring
      _ ≤ 2 * cT * N ^ 5 * T.psi0 (l + 1) * T.Ufan l k (m + 1) :=
          mul_le_mul_of_nonneg_left hshl (by have := (hψ l).le; positivity)
      _ = 2 * cT * N ^ 5 * (T.psi0 (l + 1) * T.Ufan l k (m + 1)) := by ring
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 2 * cT * N ^ 5 + 2 * N ^ 5 * cE := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; have := hcE0; positivity
  have hRC : ContDiffOn ℝ ∞ (fun s ↦ (∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
          inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))) +
      ∑ l' ∈ Finset.Ico l k, inner ℝ (unitVec (T.xiN k s))
        ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s))))) (Icc a' b') :=
    (ContDiffOn.sum fun l' hl' ↦ hR1C l' hl').add (ContDiffOn.sum fun l' hl' ↦ hR2C l' hl')
  have hRB : Kit.Weight.Bdd (Q * T.psi0 (l + 1)) (fun i ↦ T.Ufan l k (i + 1)) a (fun s ↦
      (∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
          inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))) +
      ∑ l' ∈ Finset.Ico l k, inner ℝ (unitVec (T.xiN k s))
        ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s))))) (Icc a' b') := by
    intro m hm y hy
    rw [iteratedDerivWithin_fun_add hy hUJ
        (((ContDiffOn.sum fun l' hl' ↦ hR1C l' hl').contDiffWithinAt hy).of_le (le_top' m))
      (((ContDiffOn.sum fun l' hl' ↦ hR2C l' hl').contDiffWithinAt hy).of_le (le_top' m))]
    refine (abs_add_le _ _).trans ?_
    have h1' := hR1 m hm y hy
    have h2' := hR2 m hm y hy
    rw [hQdef]
    nlinarith [h1', h2', mul_nonneg (hψ l).le (hW.pos (m + 1)).le]
  have hPd : ∀ y ∈ Icc a' b', HasDerivWithinAt (fun x ↦ T.tauTilt l x - T.tauTilt k x)
      ((∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.xiN k y)) ((Reg.siteD T l' y) (perp (unitVec (T.xiN k y)))) -
          inner ℝ (unitVec (T.xiN l y)) ((Reg.siteD T l' y) (perp (unitVec (T.xiN l y)))))) +
      ∑ l' ∈ Finset.Ico l k, inner ℝ (unitVec (T.xiN k y))
        ((Reg.siteD T l' y) (perp (unitVec (T.xiN k y))))) (Icc a' b') y := by
    intro y hy
    obtain ⟨-, -, hE1, -, hD, -⟩ := fan_ident NStar Cg T hT k hk y (hJ y hy).1 (hJ y hy).2.1
    have hl' : HasDerivAt (T.tauTilt l)
        (-inner ℝ (unitVec (T.xiN l y)) ((T.Dlt l y) (perp (unitVec (T.xiN l y))))) y := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl1
      · subst hl0; exact fan_kit_aux_base_tilt NStar Cg T hT k hk y (hJ y hy).1
      · exact hE1 l hl1 hlk
    have hk' := hE1 k hk le_rfl
    have h := (hl'.sub hk').hasDerivWithinAt (s := Icc a' b')
    refine h.congr_deriv ?_
    rw [hD l (by omega), hD k (by omega), fan_kit_aux_Jframe _ (hne l (by omega) y hy),
      fan_kit_aux_Jframe _ (hne k (by omega) y hy), Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le l) hlk, Finset.sum_sub_distrib]
    ring
  have hPB : Kit.Weight.Bdd ((Q + 2 * N) * T.psi0 (l + 1)) (fun i ↦ T.Ufan l k i) (a + 1)
      (fun x ↦ T.tauTilt l x - T.tauTilt k x) (Icc a' b') := by
    refine Kit.Weight.Bdd.of_deriv hab hPd ?_ (fun y hy ↦ ?_)
    · intro m hm y hy
      exact (hRB m hm y hy).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [(hψ l).le]) (hW.pos _).le)
    · have h1' := hτl 0 (Nat.zero_le _) y hy
      have h2' := hτk 0 (Nat.zero_le _) y hy
      simp only [iteratedDerivWithin_zero] at h1' h2'
      calc |T.tauTilt l y - T.tauTilt k y| ≤ |T.tauTilt l y| + |T.tauTilt k y| := abs_sub _ _
        _ ≤ M * T.psi0 (l + 1) * T.Ufan l k 0 + M * T.psi0 (l + 1) * T.Ufan l k 0 :=
          add_le_add h1' h2'
        _ ≤ (Q + 2 * N) * T.psi0 (l + 1) * T.Ufan l k 0 := by
            nlinarith [mul_nonneg (hψ l).le (hW.pos 0).le,
                mul_nonneg hQ0 (mul_nonneg (hψ l).le (hW.pos 0).le)]
  have hτkA : |iteratedDerivWithin (a + 1) (T.tauTilt k) (Icc a' b') x| ≤
      N * (T.psi0 (l + 1) * T.Ufan l k (a + 1)) := by
    obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.t k + a') / 2 := ⟨_, rfl⟩
    have ha₂k : T.t k < a₂ := by rw [ha₂]; linarith
    have ha₂a : a₂ < a' := by rw [ha₂]; linarith
    have hτkC₂ : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a₂ (T.t (k + 1))) :=
      (hsm k le_rfl).1.mono (Icc_subset_Icc (by linarith) le_rfl)
    rw [iteratedDerivWithin_Icc_subset hab ha₂a.le hbk.le hτkC₂ hx]
    have hev : Icc a₂ (T.t (k + 1)) =ᶠ[nhds x] Ici 0 := by
      have h1' : Ioo a₂ (T.t (k + 1)) ∈ nhds x :=
        Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
      filter_upwards [h1'] with z hz
      simp only [eq_iff_iff]
      exact ⟨fun _ ↦ (by linarith [hz.1] : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
    rw [iteratedDerivWithin_congr_set hev]
    have h := hL (a + 1) le_rfl k hk x (hJ x hx).2.2
    have ht := hterm l k (a + 1) hlk k (Finset.mem_Icc.2 ⟨hlk, le_rfl⟩)
    calc |iteratedDerivWithin (a + 1) (T.tauTilt k) (Ici 0) x| ≤
          CL * T.psi0 (k + 1) * T.varpiS k ^ (a + 1) := h
      _ ≤ |CL| * (T.psi0 (k + 1) * T.varpiS k ^ (a + 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _)
              (mul_nonneg (hψ k).le (pow_nonneg (hϖ k).le _))
      _ ≤ N * (T.psi0 (l + 1) * T.Ufan l k (a + 1)) :=
        mul_le_mul hCLN ht (mul_nonneg (hψ k).le (pow_nonneg (hϖ k).le _)) hN0
  have hsplitτ : iteratedDerivWithin (a + 1) (T.tauTilt l) (Icc a' b') x =
      iteratedDerivWithin (a + 1) (fun x ↦ T.tauTilt l x - T.tauTilt k x) (Icc a' b') x +
        iteratedDerivWithin (a + 1) (T.tauTilt k) (Icc a' b') x := by
    rw [fan_kit_aux_dsub hx hUJ ((hτlC.contDiffWithinAt hx).of_le (le_top' _))
        ((hτkC.contDiffWithinAt hx).of_le (le_top' _))]
    ring
  rw [hsplitτ]
  have hP := hPB (a + 1) le_rfl x hx
  calc |iteratedDerivWithin (a + 1) (fun x ↦ T.tauTilt l x - T.tauTilt k x) (Icc a' b') x +
        iteratedDerivWithin (a + 1) (T.tauTilt k) (Icc a' b') x|
      ≤ (Q + 2 * N) * T.psi0 (l + 1) * T.Ufan l k (a + 1) +
        N * (T.psi0 (l + 1) * T.Ufan l k (a + 1)) :=
        (abs_add_le _ _).trans (add_le_add hP hτkA)
    _ = Cfin * (T.psi0 (l + 1) * T.Ufan l k (a + 1)) := by rw [hCfin, hQdef]; ring
    _ = Cfin * ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ (a + 1) := by rw [hcur_l]

/-- Bounds for all orders up to `a` and one for `a + 1` give one constant for all orders up to
`a + 1`. -/
theorem fan_step_aux_extend {a : ℕ} (P : ℕ → ℝ → Prop) (hmono : ∀ i C C', C ≤ C' → P i C → P i C')
    (hold : ∃ C, ∀ i ≤ a, P i C) (hnew : ∃ C, P (a + 1) C) : ∃ C, ∀ i ≤ a + 1, P i C := by
  obtain ⟨C, hC⟩ := hold
  obtain ⟨C', hC'⟩ := hnew
  refine ⟨max C C', fun i hi ↦ ?_⟩
  rcases Nat.lt_or_ge i (a + 1) with h | h
  · exact hmono i C _ (le_max_left _ _) (hC i (by omega))
  · have : i = a + 1 := by omega
    subst this; exact hmono _ C' _ (le_max_right _ _) hC'

/-- The fan step: the fan bounds of order `a` give the fan bounds of order `a + 1`. -/
private theorem fan_step (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGauge Cg T n) (hfan : FanBounds T a) :
    FanBounds T (a + 1) := by
  have hcur := fan_currency NStar T hT.toCore
  have hrho := fan_rho_psi NStar Cg T hT
  have hSF := staircase_facts NStar Cg T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, _, _, -, -, -, -⟩ := hcur
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.sigmaFlat m := fun m ↦ (hpos m).2.2
  have hUp : ∀ l k i, l ≤ k → 0 < T.Ufan l k i := fun l k i h ↦ (hU l k h).pos i
  have hcur0 : ∀ l k i, 0 ≤ ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i :=
    fun l k i ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)
  have hlev := fan_step_aux_levertilt NStar Cg T hT a hfan (fan_currency NStar T hT.toCore)
  have htiltNew := fan_step_aux_tilt NStar Cg hNuni T hT a hfan
      (fan_currency NStar T hT.toCore) hrho hlev
  have htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, 1 ≤ k → ∀ l, l ≤ k →
        ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
      (fun i C C' hCC' h k hk l hl t' ht' hT' ↦
          (h k hk l hl t' ht' hT').trans (mul_le_mul_of_nonneg_right hCC' (hcur0 l k i)))
      hfan.tilt ?_
    obtain ⟨C2, h2⟩ := htiltNew
    obtain ⟨CL, hL⟩ := hlev
    refine ⟨max C2 |CL|, fun k hk l hl t' ht' _ ↦ ?_⟩
    rcases lt_or_eq_of_le hl with hlt | heq
    · exact (h2 k hk l hlt t' ht').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hcur0 l k _))
    · subst heq
      rw [Finset.Icc_self, Finset.sum_singleton]
      calc |iteratedDerivWithin (a + 1) (T.tauTilt l) (Ici 0) t'| ≤
            CL * T.psi0 (l + 1) * T.varpiS l ^ (a + 1) :=
            hL (a + 1) le_rfl l hk t' ht'
        _ ≤ |CL| * (T.psi0 (l + 1) * T.varpiS l ^ (a + 1)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _)
                (mul_nonneg (hψ l).le (pow_nonneg (hϖ l).le _))
        _ ≤ max C2 |CL| * (T.psi0 (l + 1) * T.varpiS l ^ (a + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (hψ l).le (pow_nonneg (hϖ l).le _))
  have htilt'' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i := by
    obtain ⟨C, hC⟩ := htilt'
    exact ⟨C, fun i hi k hk l hl t' ht' ↦
        hC i hi k hk l hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, 1 ≤ k → ∀ l, l ≤ k →
        ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
      (fun i C C' hCC' h k hk l hl t' ht' hT' ↦ (h k hk l hl t' ht' hT').trans ?_) hfan.shear ?_
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hCC' (mul_nonneg (hσp l).le (hUp l k i hl).le)
    · obtain ⟨C, hC⟩ := fan_step_aux_shear NStar Cg T hT a hfan (fan_currency NStar T hT.toCore)
      exact ⟨C, fun k hk l hl t' ht' _ ↦ hC k hk l hl t' ht'⟩
  have hshear'' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i := by
    obtain ⟨C, hC⟩ := hshear'
    exact ⟨C, fun i hi k hk l hl t' ht' ↦
        hC i hi k hk l hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i := by
    have h := fan_step_aux_extend (a := a) (fun i C ↦ 1 ≤ i → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
        ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i)
      (fun i C C' hCC' h hi k hk l hl t' ht' hT' ↦ (h hi k hk l hl t' ht' hT').trans
        (mul_le_mul_of_nonneg_right hCC' (hUp l k i hl).le))
      (by obtain ⟨C, hC⟩ := hfan.logA; exact ⟨C, fun i hi hi1 ↦ hC i hi1 hi⟩)
      (by obtain ⟨C, hC⟩ := fan_step_logA NStar Cg hNuni T hT a hfan
          exact ⟨C, fun _ k hk l hl t' ht' _ ↦ hC k hk l hl t' ht'⟩)
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun i hi1 hi ↦ hC i hi hi1⟩
  have hlogA'' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i := by
    obtain ⟨C, hC⟩ := hlogA'
    exact ⟨C, fun i hi1 hi k hk l hl t' ht' ↦
        hC i hi1 hi k hk l hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have hxinorm' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log ‖T.xiN l x‖) (Ici 0) t'| ≤
            C * T.Ufan (l - 1) k i := by
    have h := fan_step_aux_extend (a := a) (fun i C ↦ 1 ≤ i → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
        ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log ‖T.xiN l x‖) (Ici 0) t'| ≤ C * T.Ufan (l - 1) k i)
      (fun i C C' hCC' h hi k hk l hl1 hl t' ht' hT' ↦ (h hi k hk l hl1 hl t' ht' hT').trans
        (mul_le_mul_of_nonneg_right hCC' (hUp (l - 1) k i (by omega)).le))
      (by obtain ⟨C, hC⟩ := hfan.xinorm; exact ⟨C, fun i hi hi1 ↦ hC i hi1 hi⟩)
      (by obtain ⟨C, hC⟩ := fan_step_aux_xinorm NStar Cg hNuni T hT a hfan
            (fan_currency NStar T hT.toCore)
          exact ⟨C, fun _ k hk l hl1 hl t' ht' _ ↦ hC k hk l hl1 hl t' ht'⟩)
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun i hi1 hi ↦ hC i hi hi1⟩
  have hxinorm'' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
        |iteratedDerivWithin i (fun x ↦ Real.log ‖T.xiN l x‖) (Ici 0) t'| ≤
            C * T.Ufan (l - 1) k i := by
    obtain ⟨C, hC⟩ := hxinorm'
    exact ⟨C, fun i hi1 hi k hk l hl1 hl t' ht' ↦
        hC i hi1 hi k hk l hl1 hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have herr' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
              ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) t'| ≤
            C * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i := by
    obtain ⟨CS, hS⟩ := fan_err_rows NStar Cg hNreg T hT n hsites
    obtain ⟨CE, hE⟩ := fan_err_exceptional NStar Cg hNuni T hT n a ha hsites hfan htilt''
        hshear'' hlogA''
    refine ⟨max CS CE, fun i hi k hk l' hl1 hl' t' ht' hms ↦ ?_⟩
    have hT' : t' < T.Tstar := lt_trans ht'.2 (hSF.t_lt (k + 1))
    have hA0 : 0 ≤ T.Agrad l' t' := by unfold Tower.TowerData.Agrad; positivity
    have hm1 : 0 ≤ T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i := by
      have := (hψ l').le; have := (hϖ l').le; have := (hUp l' k i hl').le; positivity
    have hm2 : 0 ≤ T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i := by cas
    have hm3 : 0 ≤ T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i := by nlinarith
    by_cases hstr : n ≤ (T.P l').m0
    · obtain ⟨h1, h2, h3⟩ := hS i (by omega) k hk l' hl1 hl' hstr t' ht' hT' hms
      exact ⟨h1.trans (by nlinarith [le_max_left CS CE]),
          h2.trans (by nlinarith [le_max_left CS CE]),
        h3.trans (by nlinarith [le_max_left CS CE])⟩
    · obtain ⟨h1, h2, h3⟩ := hE i hi k hk l' hl1 hl' (by omega) t' ht' hms
      exact ⟨h1.trans (by nlinarith [le_max_right CS CE]),
          h2.trans (by nlinarith [le_max_right CS CE]),
        h3.trans (by nlinarith [le_max_right CS CE])⟩
  have herrFB : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' < k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i := by
    obtain ⟨C, hC⟩ := herr'
    refine ⟨C, fun i hi k hk l' hl1 hl' t' ht' _ ↦ ?_⟩
    have hms : T.manStart (l' + 1) ≤ t' := by
      obtain ⟨hDsel', hrun'⟩ := hT.run l' hl1
      exact (hrun'.tD_gt.2.le.trans
          (hSF.t_strictMono.monotone (show l' + 1 ≤ k by omega))).trans ht'.1
    obtain ⟨h1, h2, -⟩ := hC i hi k hk l' hl1 hl'.le t' ht' hms
    exact ⟨h1, h2⟩
  have herrD : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' < k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i := by
    obtain ⟨C, hC⟩ := herrFB
    exact ⟨C, fun i hi k hk l' hl1 hl' t' ht' ↦
        (hC i hi k hk l' hl1 hl' t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))).1⟩
  have hstrueNew := fan_step_strue NStar Cg hNuni T hT a hfan htilt'' hshear'' herrD
  have hstrue' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.Strue k) (Ici 0) t'| ≤ C := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, 1 ≤ k →
        ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.Strue k) (Ici 0) t'| ≤ C) (fun i C C' hCC' h k hk t' ht' hT' ↦
          (h k hk t' ht' hT').trans hCC')
      hfan.strue ?_
    obtain ⟨C, hC⟩ := hstrueNew
    exact ⟨C, fun k hk t' ht' _ ↦ hC k hk t' ht'⟩
  obtain ⟨hslots, hleverNew⟩ :=
    fan_step_slow NStar Cg hNuni T hT a hfan htilt'' hshear'' hlogA'' herr'
  have hleverSlow' : ∃ C : ℝ, ∀ i ≤ a + 1 + 1, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      |iteratedDerivWithin i (fun s' ↦ T.zOf k s' j) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C := by
    refine fan_step_aux_extend (a := a + 1) (fun i C ↦ ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      ∀ j : Fin 4, (j = 0 ∨ j = 1) →
        |iteratedDerivWithin i (fun s' ↦ T.zOf k s' j) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C)
      (fun i C C' hCC' h k s hs j hj ↦ (h k s hs j hj).trans hCC') hfan.leverSlow hleverNew
  have hslots' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |iteratedDerivWithin i (T.realEps1 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realEps2 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realEps3 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realEta k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |iteratedDerivWithin i (T.realEps1 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realEps2 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realEps3 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.realEta k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C)
      (fun i C C' hCC' h k s hs ↦ ?_) hfan.slots hslots
    obtain ⟨h1, h2, h3, h4, h5⟩ := h k s hs
    exact ⟨h1.trans hCC', h2.trans hCC', h3.trans hCC', h4.trans hCC', h5.trans hCC'⟩
  exact ⟨htilt', hshear', hlogA', hxinorm', herrFB, hstrue', hleverSlow', hslots',
      hfan.strue_smooth, hfan.childC_smooth,
    hfan.smooth⟩

/-- The fan induction: with the structured rate gauge at order `n`, the fan bounds hold at order
`n + 1`. -/
theorem fan_induction (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ)
    (hsites : LayersStructGauge Cg T n) :
    FanBounds T (n + 1) := by
  have h : ∀ a, a ≤ n + 1 → FanBounds T a := by
    intro a
    induction a with
    | zero => intro _; exact fan_order0 NStar Cg T hT
    | succ a ih =>
      intro ha
      exact fan_step NStar Cg hNuni hNreg T hT n a (by omega) hsites (ih (by omega))
  exact h (n + 1) le_rfl

end SolutionConstruction
end BoussinesqBlowup
