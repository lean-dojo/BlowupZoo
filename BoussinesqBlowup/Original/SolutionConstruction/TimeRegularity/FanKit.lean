/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds

/-!
# Tools for the fan induction

Reads the site gradient one order up from the fan bounds (`fan_read1`, `fan_read_cross_of_rows`)
and bounds the entries of a matrix in the frame of a layer (`fan_frame_entries_bdd`,
`fan_entry_rows`), with the rows of the entries of the site temperature gradient
(`fan_Gentry_rows`). It ends with the reciprocal `fan_weight_inv` and the sums over older layers
used by the slow step. The fan identities, the frame and `fan_kit` are in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds`.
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

/-- The cross shear of a layer read on its own unit wave vector is smooth in time. -/
private theorem fan_read1_aux_cross_smooth (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) (l' : ℕ) (hl'1 : 1 ≤ l')
    (hl'k : l' ≤ k)
    (a₂ : ℝ) (ha₂k : T.t l' ≤ a₂)
    (hτ : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1)))) :
    ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
        ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s))))
      (Icc a₂ (T.t (k + 1))) := by
  have hSF := staircase_facts NStar Cg T hT
  have hsub : Icc a₂ (T.t (k + 1)) ⊆ Icc (T.t l') (T.t (k + 1)) := Icc_subset_Icc ha₂k le_rfl
  have hne : ∀ s ∈ Icc a₂ (T.t (k + 1)), T.xiN l' s ≠ 0 := fun s hs ↦
    fan_kit_aux_xi_ne NStar Cg T hT k hk l' hl'1 (by omega) s
      ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ l' by omega)).trans (hsub hs).1, (hsub hs).2⟩
  have hsite := fan_kit_aux_siteD_smooth NStar Cg hNuni T hT k l' hl'k a₂ ha₂k
  have hu : ContDiffOn ℝ ∞ (fun s ↦
      ((-Real.sin (T.tauTilt l' s)) • e 0 + Real.cos (T.tauTilt l' s) • e 1 : R2))
      (Icc a₂ (T.t (k + 1))) :=
    (((Real.contDiff_sin.comp_contDiffOn hτ).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hτ).smul contDiffOn_const))
  have hp : ContDiffOn ℝ ∞ (fun s ↦
      ((-Real.cos (T.tauTilt l' s)) • e 0 + (-Real.sin (T.tauTilt l' s)) • e 1 : R2))
      (Icc a₂ (T.t (k + 1))) :=
    (((Real.contDiff_cos.comp_contDiffOn hτ).neg.smul contDiffOn_const).add
      ((Real.contDiff_sin.comp_contDiffOn hτ).neg.smul contDiffOn_const))
  have hN : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
  have hunit : ∀ s ∈ Icc a₂ (T.t (k + 1)),
      ‖T.xi l' s‖⁻¹ • T.xi l' s =
        ((-Real.sin (T.tauTilt l' s)) • e 0 + Real.cos (T.tauTilt l' s) • e 1 : R2) := by
    intro s hs
    rw [← (fan_frame T l' l' s (hne s hs) (hne s hs) 0).1, unitVec, show T.xi l' s =
        T.N l' • T.xiN l' s from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hN, smul_smul]
    congr 1
    have hv : ‖T.xiN l' s‖ ≠ 0 := norm_ne_zero_iff.2 (hne s hs)
    field_simp
  have hperp : ∀ τ : ℝ, perp (((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) = (-Real.cos τ) • e 0 +
      (-Real.sin τ) • e 1 := by
    intro τ; ext i; fin_cases i <;> simp [perp, e]
  refine (hu.inner ℝ (hsite.clm_apply hp)).congr fun s hs ↦ ?_
  simp only [hunit s hs, hperp]

/-- On a window after `t k` the manoeuvre of each layer `l' ≤ k` has started, given that it has for
`l' = k`. -/
theorem manStart_le_of_window (T : TowerData κ Pr) (hSF : StaircaseFacts T)
    (hman : ∀ l', 1 ≤ l' → T.manStart (l' + 1) < T.t (l' + 1)) {k l' : ℕ} {a' b' : ℝ}
    (hka : T.t k < a')
    (hl'1 : 1 ≤ l') (hl'k : l' ≤ k) (hg : l' = k → T.manStart (k + 1) ≤ a') :
    ∀ y ∈ Icc a' b', T.manStart (l' + 1) ≤ y := by
  intro y hy
  rcases Nat.lt_or_ge l' k with hlt | hge
  · have h2' : T.t (l' + 1) ≤ T.t k := hSF.t_strictMono.monotone (by omega)
    linarith [hy.1, hman l' hl'1]
  · have hlk : l' = k := le_antisymm hl'k hge
    have hg' := hg hlk
    rw [hlk]; linarith [hy.1]

/-- The cross term and the gradient error of a planar tower, read off on the stage windows from
their rows. -/
theorem fan_read_cross_of_rows (NStar : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpecCore NStar T)
    (hSF : StaircaseFacts T)
    (n : ℕ) (hold : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, 1 ≤ m → m ≤ k → T.IntervalL m (T.tIn m) t')
    (hman : ∀ l', 1 ≤ l' → T.manStart (l' + 1) < T.t (l' + 1))
    (hpos : ∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l)
    (hU : ∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i))
    (hXsm : ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k → ∀ a₂, T.t l' ≤ a₂ →
      ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1))) →
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
        ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s))))
        (Icc a₂ (T.t (k + 1))))
    (hGsm : ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k → ∀ a₂, T.t l' ≤ a₂ →
      ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1))) →
      ContDiffOn ℝ ∞ (T.Agrad l') (Icc a₂ (T.t (k + 1))) →
      ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a₂ (T.t (k + 1))))
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1))))
    (herr : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
              ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) t'| ≤
            C * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.t k < a' → a' < b' →
            b' < T.t (k + 1) →
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.manStart (k + 1) ≤ a') →
        Kit.Weight.Bdd (M * T.psi0 (l' + 1) ^ 3 * T.varpiS l') (fun i ↦ T.Ufan lam k i) n
          (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
            ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.manStart (k + 1) ≤ a') → ∀ j : Fin 2,
        Kit.Weight.Bdd (8 * M * T.psi0 (l' + 1) ^ 2 * T.Aflat l') (fun i ↦ T.Ufan lam k i) n
          (fun s ↦ inner ℝ (e j) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b')) := by
  obtain ⟨CU, hU⟩ := hU
  obtain ⟨C5, h5⟩ := herr
  obtain ⟨CM, hM⟩ := (fan_sched NStar T hT).U_mono
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + |C5| + |CM| := ⟨_, rfl⟩
  have ha5 := abs_nonneg C5
  have haM := abs_nonneg CM
  have hM0 : 0 ≤ M := by linarith
  have hC5M : |C5| ≤ M := by rw [hMdef]; linarith
  have hCMM : |CM| ≤ M := by rw [hMdef]; linarith
  refine ⟨M ^ 2, by nlinarith, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hUK : Kit.Weight.SubMult CU (fun i ↦ T.Ufan lam k i) := hU lam k hlam
  have hmono : ∀ l', l' ≤ lam → ∀ i, T.Ufan l' k i ≤ M * T.Ufan lam k i := by
    intro l' hl' i
    calc T.Ufan l' k i ≤ CM * T.Ufan lam k i := hM l' lam k i hl' hlam
      _ ≤ |CM| * T.Ufan lam k i := mul_le_mul_of_nonneg_right (le_abs_self _) (hUK.pos i).le
      _ ≤ M * T.Ufan lam k i := mul_le_mul_of_nonneg_right hCMM (hUK.pos i).le
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.t k + a') / 2 := ⟨_, rfl⟩
  have ha₂k : T.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  obtain ⟨a₀, ha₀, hsm, -⟩ := hsmooth k hk
  have hsub₂ : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
  have hsubJ : Icc a' b' ⊆ Icc a₂ (T.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hUJ := uniqueDiffOn_Icc hab
  have hτC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').1.mono hsub₂
  have hAC₂ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.Agrad l') (Icc a₂ (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').2.2.1.mono hsub₂
  have hAwin : ∀ l', 1 ≤ l' → l' ≤ k → ∀ y ∈ Icc a₂ (T.t (k + 1)), 0 ≤ T.Agrad l' y ∧
      T.Agrad l' y ≤ 8 * T.Aflat l' := by
    intro l' hl1 hl' y hy
    have hyI : y ∈ T.I k := ⟨by linarith [hy.1], hy.2⟩
    have h := (hold k hk y hyI l' hl1 hl').A_window y
      ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans (by linarith [hy.1]), le_rfl⟩
      ((hSF.t_strictMono.monotone hl').trans (by linarith [hy.1]))
    exact ⟨by linarith [hSF.A_pos l', h.1], h.2⟩
  have hms : ∀ l', 1 ≤ l' → l' ≤ k → (l' = k → T.manStart (k + 1) ≤ a') →
      ∀ y ∈ Icc a' b', T.manStart (l' + 1) ≤ y :=
    fun l' hl'1 hl'k hg ↦ manStart_le_of_window T hSF hman hka hl'1 hl'k hg
  refine ⟨?_, ?_⟩
  · intro l' hl'1 hl' hl'k hguard
    refine fan_kit_aux_read (hXsm k hk l' hl'1 hl'k a₂
        ((hSF.t_strictMono.monotone hl'k).trans ha₂k.le) (hτC₂ l' hl'k))
      ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := (h5 i hi k hk l' hl'1 hl'k y (hJ y hy) (hms l' hl'1 hl'k hguard y hy)).2
    have hUi := (hU l' k hl'k).pos i
    have hψ3 : 0 ≤ T.psi0 (l' + 1) ^ 3 := pow_nonneg (hψ l').le 3
    calc |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
              ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) y|
          ≤ C5 * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i := h
      _ ≤ |C5| * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i := by
          apply mul_le_mul_of_nonneg_right _ hUi.le
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) hψ3) (hϖ l').le
      _ ≤ M * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * (M * T.Ufan lam k i) := by
          apply mul_le_mul _ (hmono l' hl' i) hUi.le (mul_nonneg (mul_nonneg hM0 hψ3) (hϖ l').le)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5M hψ3) (hϖ l').le
      _ = M ^ 2 * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan lam k i := by ring
  · intro l' hl'1 hl' hl'k hguard j m hm y hy
    have hGsm' := hGsm k hk l' hl'1 hl'k a₂ ((hSF.t_strictMono.monotone hl'k).trans ha₂k.le)
        (hτC₂ l' hl'k) (hAC₂ l' hl'k)
    have hψ2 : 0 ≤ T.psi0 (l' + 1) ^ 2 := pow_nonneg (hψ l').le 2
    have hAf : 0 ≤ T.Aflat l' := (hSF.A_pos l').le
    have hrow := fan_kit_aux_readE hGsm' ha₂0 ha₂a hab hbk
      (B := fun i ↦ |C5| * T.psi0 (l' + 1) ^ 2 * (8 * T.Aflat l') * T.Ufan l' k i) (n := n)
      (fun i hi y hy ↦ by
        have h := (h5 i hi k hk l' hl'1 hl'k y (hJ y hy) (hms l' hl'1 hl'k hguard y hy)).1
        have hUi := (hU l' k hl'k).pos i
        obtain ⟨hAy, hA8⟩ := hAwin l' hl'1 hl'k y (hsubJ hy)
        calc ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) y‖
              ≤ C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' y * T.Ufan l' k i := h
          _ ≤ |C5| * T.psi0 (l' + 1) ^ 2 * T.Agrad l' y * T.Ufan l' k i := by
              apply mul_le_mul_of_nonneg_right _ hUi.le
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hψ2) hAy
          _ ≤ |C5| * T.psi0 (l' + 1) ^ 2 * (8 * T.Aflat l') * T.Ufan l' k i := by
              apply mul_le_mul_of_nonneg_right _ hUi.le
              exact mul_le_mul_of_nonneg_left hA8 (mul_nonneg ha5 hψ2))
    have hUm := (hU l' k hl'k).pos m
    calc |iteratedDerivWithin m (fun s ↦
          inner ℝ (e j) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') y|
          ≤ ‖iteratedDerivWithin m (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s)
            (Icc a' b') y‖ :=
            fan_read1_aux_ventry hUJ hy
              (((hGsm'.mono hsubJ).contDiffWithinAt hy).of_le (by norm_cast; exact le_top)) j
      _ ≤ |C5| * T.psi0 (l' + 1) ^ 2 * (8 * T.Aflat l') * T.Ufan l' k m := hrow m hm y hy
      _ ≤ M * T.psi0 (l' + 1) ^ 2 * (8 * T.Aflat l') * (M * T.Ufan lam k m) := by
          apply mul_le_mul _ (hmono l' hl' m) hUm.le (mul_nonneg (mul_nonneg hM0 hψ2) (by linarith))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5M hψ2) (by linarith)
      _ = 8 * M ^ 2 * T.psi0 (l' + 1) ^ 2 * T.Aflat l' * T.Ufan lam k m := by ring

/-- The fan kit one order up: the bounds of `fan_kit` with the log gradient derivatives to order
`a + 1`. -/
theorem fan_read1 (NStar Cg : ℝ → ℝ)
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
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.t k < a' → a' < b' →
            b' < T.t (k + 1) →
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
          M * T.Ufan lam k (m + 1)) := by
  have hSF := staircase_facts NStar Cg T hT
  obtain ⟨-, -, hpos, -, -, hU, hcur_eq, hterm, -⟩ := hcur
  have hman : ∀ l', 1 ≤ l' → T.manStart (l' + 1) < T.t (l' + 1) := fun l' hl' ↦ by
    obtain ⟨_, hrun⟩ := hT.run l' hl'; exact hrun.tD_gt.2
  have hold : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, 1 ≤ m → m ≤ k → T.IntervalL m (T.tIn m) t' :=
    fun k hk t' ht m h1 h2 ↦ (hT.older k hk t' ht m h1 h2).1
  obtain ⟨C5, h5⟩ := herr'
  obtain ⟨M₀, hM₀1, hM₀⟩ := fan_kit_of_rows NStar T hT.toCore hSF
    (fun l' s ↦ Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (fun _ l' t' ↦
      T.manStart (l' + 1) ≤ t') (a + 1)
    hold (fan_kit_aux_xi_ne NStar Cg T hT) (fun k _ ↦
      fan_kit_aux_siteD_smooth NStar Cg hNuni T hT k)
    (fun k hk l' hl' a₂ b₂ ha _ hb ↦ by
      obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
      have hsub : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
      exact (fan_kit_aux_err_smooth NStar Cg hNuni T hT k hk l' hl' a₂
          ((hSF.t_strictMono.monotone hl').trans ha.le)
        ((hsm l' hl').1.mono hsub) ((hsm l' hl').2.1.mono hsub)).mono (Icc_subset_Icc le_rfl hb.le))
    hpos hU hcur_eq hterm (let ⟨C, h⟩ := htilt'; ⟨C, fun i hi k hk l hl t' ht _ ↦
          h i hi k hk l hl t' ht⟩)
    (let ⟨C, h⟩ := hshear'; ⟨C, fun i hi k hk l hl t' ht _ ↦ h i hi k hk l hl t' ht⟩)
    (let ⟨C, h⟩ := hlogA'; ⟨C, fun i hi1 hi k hk l hl t' ht _ ↦ h i hi1 hi k hk l hl t' ht⟩)
    ⟨C5, fun i hi k hk l' h1 h2 t' ht _ hG ↦ (h5 i hi k hk l' h1 h2 t' ht hG).1⟩ hfan.smooth
  obtain ⟨M₁, hM₁1, hM₁⟩ := fan_read_cross_of_rows NStar T hT.toCore hSF (a + 1) hold hman hpos hU
    (fan_read1_aux_cross_smooth NStar Cg hNuni T hT)
      (fan_read1_aux_errG_smooth NStar Cg hNuni T hT) hfan.smooth
    ⟨C5, fun i hi k hk l' h1 h2 t' ht hG ↦ (h5 i hi k hk l' h1 h2 t' ht hG).2⟩
  refine ⟨M₀ + M₁, by linarith, fun k hk lam hlam a' b' hka hab hbk ↦ ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hM₀ k hk lam hlam a' b' hka hab hbk
  obtain ⟨rX, rG⟩ := hM₁ k hk lam hlam a' b' hka hab hbk
  have hle : M₀ ≤ M₀ + M₁ := by linarith
  have hle' : M₁ ≤ M₀ + M₁ := by linarith
  refine ⟨r1, r2, ⟨r3.pos, fun m n ↦
      (r3.mul_le m n).trans (mul_le_mul_of_nonneg_right hle (r3.pos _).le)⟩, r4,
    fun l' hl' ↦ (r5 l' hl').mono le_rfl (mul_le_mul_of_nonneg_right hle (hpos l').1.le) r3,
    fun l' h1' h2' ↦ (r6 l' h1' h2').mono le_rfl
      (mul_le_mul_of_nonneg_right hle (hpos lam).1.le) r3,
    fun l' hl' ↦ (r7 l' hl').mono le_rfl (mul_le_mul_of_nonneg_right hle (hpos l').2.2.le) r3,
    fun l' hl' hl'k hg i j ↦ ?_,
    fun l' hl'1 hl' hl'k hg ↦ (rX l' hl'1 hl' hl'k hg).mono le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle' (pow_nonneg (hpos l').1.le 3)) (hpos l').2.1.le) r3,
    fun l' hl'1 hl' hl'k hg j ↦ (rG l' hl'1 hl' hl'k hg j).mono le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hpos l').1.le 2))
        (hSF.A_pos l').le) r3,
    fun l' hl' m hm y hy ↦ (r9 l' hl' m hm y hy).trans
      (mul_le_mul_of_nonneg_right hle (r3.pos _).le)⟩
  rcases Nat.eq_zero_or_pos l' with rfl | hl'1
  · have htk0 : 0 < T.t k := by
      have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
    intro m _ y hy
    have hz : Set.EqOn (fun s ↦
        inner ℝ (e i) ((Reg.siteD T 0 s - T.Omega 0 s • Layer.shearCLM (T.xi 0 s)) (e j)))
        (fun _ ↦ (0 : ℝ)) (Icc a' b') := fun s hs ↦ by
      simp only [fan_kit_aux_err_base NStar Cg T hT s (by linarith [hs.1]),
          zero_apply, inner_zero_right]
    rw [iteratedDerivWithin_congr hz hy]
    have h0 : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') y = 0 := by norm_num
    rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (hpos 0).1.le) (hpos 0).2.1.le)
        (r3.pos m).le
  · exact (r8 l' hl'1 hl' hl'k (manStart_le_of_window T hSF hman hka hl'1 hl'k hg) i j).mono le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (hpos l').1.le) (hpos l').2.1.le) r3

/-- The entries of a unit shear in the frame of another layer, in terms of the difference of tilts.
-/
private theorem fan_entry_rows_aux_frame2 (T : TowerData κ Pr) (l l' : ℕ) (u : ℝ)
    (h0 : T.xiN l u ≠ 0)
    (h0' : T.xiN l' u ≠ 0) :
    inner ℝ (perp (unitVec (T.xiN l u))) (Layer.shearCLM (T.xi l' u) (perp (unitVec (T.xiN l u)))) =
      Real.sin (T.tauTilt l' u - T.tauTilt l u) * Real.cos (T.tauTilt l' u - T.tauTilt l u) ∧
    inner ℝ (perp (unitVec (T.xiN l u))) (Layer.shearCLM (T.xi l' u) (unitVec (T.xiN l u))) =
      Real.cos (T.tauTilt l' u - T.tauTilt l u) ^ 2 := by
  have hNl' : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
  set s := Real.sin (T.tauTilt l u)
  set c := Real.cos (T.tauTilt l u)
  set s' := Real.sin (T.tauTilt l' u)
  set c' := Real.cos (T.tauTilt l' u)
  have hu : unitVec (T.xiN l u) = (-s) • e 0 + c • e 1 := fan_frame_aux_unit _ h0
  have hu' : unitVec (T.xiN l' u) = (-s') • e 0 + c' • e 1 := fan_frame_aux_unit _ h0'
  have hsh : Layer.shearCLM (T.xi l' u) = Layer.shearCLM (T.xiN l' u) := by
    change Layer.shearCLM (T.N l' • T.xiN l' u) = _
    exact fan_frame_aux_shear_smul _ hNl'.ne' _
  have hu0 : unitVec (T.xiN l u) 0 = -s := by rw [hu]; simp [e]
  have hu1 : unitVec (T.xiN l u) 1 = c := by rw [hu]; simp [e]
  have hu'0 : unitVec (T.xiN l' u) 0 = -s' := by rw [hu']; simp [e]
  have hu'1 : unitVec (T.xiN l' u) 1 = c' := by rw [hu']; simp [e]
  have hp0 : perp (unitVec (T.xiN l u)) 0 = -c := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).1, hu1]
  have hp1 : perp (unitVec (T.xiN l u)) 1 = -s := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).2, hu0]
  have hp'0 : perp (unitVec (T.xiN l' u)) 0 = -c' := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).1, hu'1]
  have hp'1 : perp (unitVec (T.xiN l' u)) 1 = -s' := by
    rw [(Tower.frame2D_facts_aux_perp_coord _).2, hu'0]
  have hsd : Real.sin (T.tauTilt l' u - T.tauTilt l u) = s' * c - c' * s := by rw [Real.sin_sub]
  have hcd : Real.cos (T.tauTilt l' u - T.tauTilt l u) = c' * c + s' * s := by rw [Real.cos_sub]
  refine ⟨?_, ?_⟩
  · rw [hsh, fan_frame_aux_shear_apply _ _ h0', inner_smul_right,
        BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.inner_coord, hu'0, hu'1, hp0, hp1, hp'0, hp'1, hsd, hcd]
    ring
  · rw [hsh, fan_frame_aux_shear_apply _ _ h0', inner_smul_right,
        BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.inner_coord, hu'0, hu'1, hu0, hu1, hp0, hp1, hp'0, hp'1, hcd]
    ring

/-- Weighted bounds on the four frame entries of `X` at site `l`, from bounds on the tilts, on `Om`
and on `X - Om • shear`. -/
theorem fan_frame_entries_bdd (T : TowerData κ Pr) (l l' : ℕ) (X : ℝ → (R2 →L[ℝ] R2)) (Om : ℝ → ℝ)
    {a' b' : ℝ} (hab : a' < b') (a : ℕ)
    {K P SΩ e₀ : ℝ} {W : ℕ → ℝ} (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0) (hP : 0 ≤ P)
    (hS : 0 ≤ SΩ) (he : 0 ≤ e₀)
    (hne : ∀ y ∈ Icc a' b', T.xiN l y ≠ 0) (hne' : ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b'))
    (hΩC : ContDiffOn ℝ ∞ (Om) (Icc a' b'))
    (hEijC : ∀ i j : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (e i) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e j))) (Icc a' b'))
    (hτ : Kit.Weight.Bdd P W a (T.tauTilt l) (Icc a' b'))
    (hτ' : Kit.Weight.Bdd P W a (T.tauTilt l') (Icc a' b'))
    (hΩ : Kit.Weight.Bdd SΩ W a (Om) (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W a
      (fun s ↦ inner ℝ (e i) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e j))) (Icc a' b')) :
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ * P ^ 2 + e₀)) W a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((X s) (perp (unitVec (T.xiN l s))))) (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ * P + e₀)) W a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((X s) (unitVec (T.xiN l s)))) (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ * P + e₀)) W a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) ((X s) (perp (unitVec (T.xiN l s)))))
        (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ + e₀)) W a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) ((X s) (unitVec (T.xiN l s)))) (Icc a' b') := by
  have hK := hW.K_pos
  obtain ⟨core, hcore⟩ : ∃ core : ℝ, core = (2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 * P + 1) ^ 2 * core := ⟨_, rfl⟩
  have hcore1 : 1 ≤ core := by
    rw [hcore]; exact one_le_pow₀
        (by nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hK.le)
             (by positivity : (0 : ℝ) ≤ 4 * P ^ 2 + 1)])
  have hcore0 : 0 ≤ core := by linarith
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [sq_nonneg P, hcore1]
  have hU := uniqueDiffOn_Icc hab
  have hcP : (P + 1) * (2 ^ a * K * (P ^ 2 + 1) + 1) ^ a ≤ (P + 1) * core := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [hcore]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hK.le) (sq_nonneg P)]
  have hc2P : (2 * P + 1) * (2 ^ a * K * ((2 * P) ^ 2 + 1) + 1) ^ a = (2 * P + 1) * core := by grind
  have hsC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcC : ContDiffOn ℝ ∞ (fun y ↦ Real.cos (T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hnsC : ContDiffOn ℝ ∞ (fun y ↦ -Real.sin (T.tauTilt l y)) (Icc a' b') := hsC.neg
  have hncC : ContDiffOn ℝ ∞ (fun y ↦ -Real.cos (T.tauTilt l y)) (Icc a' b') := hcC.neg
  have hDC : ContDiffOn ℝ ∞ (fun y ↦ T.tauTilt l' y - T.tauTilt l y) (Icc a' b') := hτ'C.sub hτC
  have hsDC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hDC
  have hcDC : ContDiffOn ℝ ∞ (fun y ↦ Real.cos (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hDC
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    exact_mod_cast le_top
  have hD : Kit.Weight.Bdd (2 * P) W a (fun y ↦ T.tauTilt l' y - T.tauTilt l y) (Icc a' b') := by
    intro m hm y hy
    change |iteratedDerivWithin m (T.tauTilt l' - T.tauTilt l) (Icc a' b') y| ≤ _
    rw [iteratedDerivWithin_sub hy hU ((hτ'C.contDiffWithinAt hy).of_le (le_top' m))
      ((hτC.contDiffWithinAt hy).of_le (le_top' m))]
    calc |iteratedDerivWithin m (T.tauTilt l') (Icc a' b') y -
          iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y|
        ≤ |iteratedDerivWithin m (T.tauTilt l') (Icc a' b') y| +
          |iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y| :=
          abs_sub _ _
      _ ≤ P * W m + P * W m := add_le_add (hτ' m hm y hy) (hτ m hm y hy)
      _ = 2 * P * W m := by ring
  obtain ⟨hsD, hcD⟩ := fan_kit_aux_sincos hab hW hW0 hDC (by linarith : (0 : ℝ) ≤ 2 * P) a hD
  obtain ⟨hs, hc⟩ := fan_kit_aux_sincos hab hW hW0 hτC hP a hτ
  rw [hc2P] at hsD hcD
  have hmonoB : ∀ {f : ℝ → ℝ} {F : ℝ}, Kit.Weight.Bdd F W a f (Icc a' b') → F ≤ B →
      Kit.Weight.Bdd B W a f (Icc a' b') :=
    fun h hle m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right hle (hW.pos m).le)
  have hsB : Kit.Weight.Bdd B W a (fun y ↦ Real.sin (T.tauTilt l y)) (Icc a' b') :=
    hmonoB hs (by rw [hB]; nlinarith [hcP, mul_nonneg hP hcore0, sq_nonneg P, hcore0])
  have hcB : Kit.Weight.Bdd B W a (fun y ↦ Real.cos (T.tauTilt l y)) (Icc a' b') :=
    hmonoB hc (by rw [hB]; nlinarith [hcP, hcore0, sq_nonneg P])
  have hneg : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → Kit.Weight.Bdd B W a f (Icc a' b') →
      Kit.Weight.Bdd B W a (fun y ↦ -f y) (Icc a' b') := by
    intro f _ hf m hm y hy
    rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hf m hm y hy
  have hnsB := hneg hsC hsB
  have hncB := hneg hcC hcB
  have h2a : (2 : ℝ) ^ a * 2 ^ a = 4 ^ a := by rw [← mul_pow]; norm_num
  have hquadB : ∀ (v0 v1 w0 w1 : ℝ → ℝ),
      ContDiffOn ℝ ∞ v0 (Icc a' b') → ContDiffOn ℝ ∞ v1 (Icc a' b') →
      ContDiffOn ℝ ∞ w0 (Icc a' b') →
      ContDiffOn ℝ ∞ w1 (Icc a' b') →
      Kit.Weight.Bdd B W a v0 (Icc a' b') → Kit.Weight.Bdd B W a v1 (Icc a' b') →
      Kit.Weight.Bdd B W a w0 (Icc a' b') → Kit.Weight.Bdd B W a w1 (Icc a' b') →
      Kit.Weight.Bdd (4 * 4 ^ a * K ^ 2 * B ^ 2 * e₀) W a
        (fun s ↦ v0 s * (w0 s * inner ℝ (e 0) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 0)) +
            w1 s * inner ℝ (e 0) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 1))) +
          v1 s * (w0 s * inner ℝ (e 1) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 0)) +
            w1 s * inner ℝ (e 1) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 1))))
        (Icc a' b') := by
    intro v0 v1 w0 w1 hv0C hv1C hw0C hw1C hv0 hv1 hw0 hw1
    have hin : ∀ (i : Fin 2), Kit.Weight.Bdd (2 ^ a * K * B * e₀ + 2 ^ a * K * B * e₀) W a
        (fun s ↦ w0 s * inner ℝ (e i) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 0)) +
          w1 s * inner ℝ (e i) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 1))) (Icc a' b') := by
      intro i
      exact Kit.Weight.Bdd.add hab ((hw0C.mul (hEijC i 0)).of_le (le_top' a))
          ((hw1C.mul (hEijC i 1)).of_le (le_top' a))
        (Kit.Weight.Bdd.mul hab hW (hw0C.of_le (le_top' a))
          ((hEijC i 0).of_le (le_top' a)) hw0 (hE i 0))
        (Kit.Weight.Bdd.mul hab hW (hw1C.of_le (le_top' a))
          ((hEijC i 1).of_le (le_top' a)) hw1 (hE i 1))
    have hinC : ∀ (i : Fin 2), ContDiffOn ℝ ∞
        (fun s ↦ w0 s * inner ℝ (e i) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 0)) +
          w1 s * inner ℝ (e i) ((X s - Om s • Layer.shearCLM (T.xi l' s)) (e 1))) (Icc a' b') :=
      fun i ↦ (hw0C.mul (hEijC i 0)).add (hw1C.mul (hEijC i 1))
    have h0 := Kit.Weight.Bdd.mul hab hW (hv0C.of_le (le_top' a))
        ((hinC 0).of_le (le_top' a)) hv0 (hin 0)
    have h1 := Kit.Weight.Bdd.mul hab hW (hv1C.of_le (le_top' a))
        ((hinC 1).of_le (le_top' a)) hv1 (hin 1)
    have h := Kit.Weight.Bdd.add hab ((hv0C.mul (hinC 0)).of_le (le_top' a))
        ((hv1C.mul (hinC 1)).of_le (le_top' a)) h0 h1
    refine fun m hm y hy ↦ (h m hm y hy).trans (le_of_eq ?_)
    rw [← h2a]; ring
  have hpt : ∀ y ∈ Icc a' b',
      unitVec (T.xiN l y) 0 = -Real.sin (T.tauTilt l y) ∧ unitVec (T.xiN l y) 1 =
        Real.cos (T.tauTilt l y) ∧
      perp (unitVec (T.xiN l y)) 0 = -Real.cos (T.tauTilt l y) ∧ perp (unitVec (T.xiN l y)) 1 =
        -Real.sin (T.tauTilt l y) := by
    intro y hy
    have hu := (fan_frame T l l' y (hne y hy) (hne' y hy) 0).1
    have h0 : unitVec (T.xiN l y) 0 = -Real.sin (T.tauTilt l y) := by rw [hu]; simp [e]
    have h1 : unitVec (T.xiN l y) 1 = Real.cos (T.tauTilt l y) := by rw [hu]; simp [e]
    exact ⟨h0, h1, by rw [(Tower.frame2D_facts_aux_perp_coord _).1, h1],
        by rw [(Tower.frame2D_facts_aux_perp_coord _).2, h0]⟩
  have hsplit : ∀ y ∈ Icc a' b', ∀ v w : R2, inner ℝ v ((X y) w) =
      inner ℝ v ((X y - Om y • Layer.shearCLM (T.xi l' y)) w) +
        Om y * inner ℝ v (Layer.shearCLM (T.xi l' y) w) := by
    intro y _ v w
    rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right]; ring
  have hΩs2 :
      Kit.Weight.Bdd (2 ^ a * K * SΩ *
        (2 ^ a * K * (2 * P * ((2 * P + 1) * core)) * (2 * P * ((2 * P + 1) * core))))
      W a (fun y ↦
        Om y * (Real.sin (T.tauTilt l' y - T.tauTilt l y) *
          Real.sin (T.tauTilt l' y - T.tauTilt l y)))
      (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hΩC.of_le (le_top' a)) ((hsDC.mul hsDC).of_le (le_top' a)) hΩ
      (Kit.Weight.Bdd.mul hab hW (hsDC.of_le (le_top' a)) (hsDC.of_le (le_top' a)) hsD hsD)
  have hΩsc :
      Kit.Weight.Bdd (2 ^ a * K * SΩ *
        (2 ^ a * K * (2 * P * ((2 * P + 1) * core)) * ((2 * P + 1) * core)))
      W a (fun y ↦
        Om y * (Real.sin (T.tauTilt l' y - T.tauTilt l y) *
          Real.cos (T.tauTilt l' y - T.tauTilt l y)))
      (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hΩC.of_le (le_top' a)) ((hsDC.mul hcDC).of_le (le_top' a)) hΩ
      (Kit.Weight.Bdd.mul hab hW (hsDC.of_le (le_top' a)) (hcDC.of_le (le_top' a)) hsD hcD)
  have hΩc2 :
      Kit.Weight.Bdd (2 ^ a * K * SΩ * (2 ^ a * K * ((2 * P + 1) * core) * ((2 * P + 1) * core)))
      W a (fun y ↦
        Om y * (Real.cos (T.tauTilt l' y - T.tauTilt l y) *
          Real.cos (T.tauTilt l' y - T.tauTilt l y)))
      (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hΩC.of_le (le_top' a)) ((hcDC.mul hcDC).of_le (le_top' a)) hΩ
      (Kit.Weight.Bdd.mul hab hW (hcDC.of_le (le_top' a)) (hcDC.of_le (le_top' a)) hcD hcD)
  have hE1 := hquadB _ _ _ _ hnsC hcC hncC hnsC hnsB hcB hncB hnsB
  have hE2 := hquadB _ _ _ _ hnsC hcC hnsC hcC hnsB hcB hnsB hcB
  have hE3 := hquadB _ _ _ _ hncC hnsC hncC hnsC hncB hnsB hncB hnsB
  have hE4 := hquadB _ _ _ _ hncC hnsC hnsC hcC hncB hnsB hnsB hcB
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 16 * 4 ^ a * K ^ 2 * ((2 * P + 1) ^ 4 * core ^ 2) := ⟨_, rfl⟩
  have h4a : (0 : ℝ) < 4 ^ a := pow_pos (by norm_num) a
  have hKK : 0 ≤ K ^ 2 := sq_nonneg K
  have hEle : 4 * 4 ^ a * K ^ 2 * B ^ 2 * e₀ ≤ c * e₀ := by
    rw [hc, hB]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h4a.le hKK)
        (by positivity : (0 : ℝ) ≤ (2*P+1)^4 * core^2)) he]
  have hq4 : (2 * P + 1) ^ 2 ≤ (2 * P + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (2 * P + 1) ^ 2 := by nlinarith
    nlinarith [h1]
  have hΩle1 : 2 ^ a * K * SΩ *
      (2 ^ a * K * (2 * P * ((2 * P + 1) * core)) * (2 * P * ((2 * P + 1) * core))) ≤
      c * (SΩ * P ^ 2) := by
    have : 2 ^ a * K * SΩ * (2 ^ a * K * (2 * P * ((2 * P + 1) * core)) *
        (2 * P * ((2 * P + 1) * core)))
        = (4 * (2 * P + 1) ^ 2) * (4 ^ a * K ^ 2 * core ^ 2 * (SΩ * P ^ 2)) := by rw [← h2a]; ring
    rw [this, hc]
    have hx : 0 ≤ 4 ^ a * K ^ 2 * core ^ 2 * (SΩ * P ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hq4 hx]
  have hΩle2 : 2 ^ a * K * SΩ *
      (2 ^ a * K * (2 * P * ((2 * P + 1) * core)) * ((2 * P + 1) * core)) ≤ c * (SΩ * P) := by
    have : 2 ^ a * K * SΩ * (2 ^ a * K * (2 * P * ((2 * P + 1) * core)) * ((2 * P + 1) * core))
        = (2 * (2 * P + 1) ^ 2) * (4 ^ a * K ^ 2 * core ^ 2 * (SΩ * P)) := by rw [← h2a]; ring
    rw [this, hc]
    have hx : 0 ≤ 4 ^ a * K ^ 2 * core ^ 2 * (SΩ * P) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hq4 hx]
  have hΩle3 : 2 ^ a * K * SΩ * (2 ^ a * K * ((2 * P + 1) * core) * ((2 * P + 1) * core)) ≤
      c * SΩ := by
    have : 2 ^ a * K * SΩ * (2 ^ a * K * ((2 * P + 1) * core) * ((2 * P + 1) * core))
        = ((2 * P + 1) ^ 2) * (4 ^ a * K ^ 2 * core ^ 2 * SΩ) := by rw [← h2a]; ring
    rw [this, hc]
    have hx : 0 ≤ 4 ^ a * K ^ 2 * core ^ 2 * SΩ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hq4 hx]
  have hfin : ∀ {f g h : ℝ → ℝ} {F G Ftot : ℝ}, ContDiffOn ℝ ∞ g (Icc a' b') →
      ContDiffOn ℝ ∞ h (Icc a' b') →
      Kit.Weight.Bdd F W a g (Icc a' b') → Kit.Weight.Bdd G W a h (Icc a' b') →
      (∀ y ∈ Icc a' b', f y = g y + h y) → F + G ≤ Ftot →
      Kit.Weight.Bdd Ftot W a f (Icc a' b') := by
    intro f g h F G Ftot hgC hhC hg hh heq hle m hm y hy
    have hsum := Kit.Weight.Bdd.add hab (hgC.of_le (le_top' a)) (hhC.of_le (le_top' a)) hg hh
    rw [iteratedDerivWithin_congr (f := f) (fun z hz ↦ heq z hz) hy]
    exact (hsum m hm y hy).trans (mul_le_mul_of_nonneg_right hle (hW.pos m).le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hfin ?_ ((hΩC.mul (hsDC.mul hsDC)).neg) hE1 (fun m hm y hy ↦ by
        rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hΩs2 m hm y hy) (fun y hy ↦
            ?_) (by rw [← hcore, ← hc]; linarith [hEle, hΩle1])
    · exact ((hnsC.mul ((hncC.mul (hEijC 0 0)).add (hnsC.mul (hEijC 0 1)))).add
        (hcC.mul ((hncC.mul (hEijC 1 0)).add (hnsC.mul (hEijC 1 1)))))
    · obtain ⟨h0, h1, hp0, hp1⟩ := hpt y hy
      rw [hsplit y hy, (fan_frame T l l' y (hne y hy) (hne' y hy) 0).2.1,
          fan_kit_aux_quad, h0, h1, hp0, hp1]
      ring
  · refine hfin ?_ ((hΩC.mul (hsDC.mul hcDC)).neg) hE2 (fun m hm y hy ↦ by
        rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hΩsc m hm y hy) (fun y hy ↦
            ?_) (by rw [← hcore, ← hc]; linarith [hEle, hΩle2])
    · exact ((hnsC.mul ((hnsC.mul (hEijC 0 0)).add (hcC.mul (hEijC 0 1)))).add
        (hcC.mul ((hnsC.mul (hEijC 1 0)).add (hcC.mul (hEijC 1 1)))))
    · obtain ⟨h0, h1, _, _⟩ := hpt y hy
      rw [hsplit y hy, (fan_frame T l l' y (hne y hy) (hne' y hy) 0).2.2.1,
          fan_kit_aux_quad, h0, h1]
      ring
  · refine hfin ?_ (hΩC.mul (hsDC.mul hcDC)) hE3 hΩsc (fun y hy ↦ ?_)
        (by rw [← hcore, ← hc]; linarith [hEle, hΩle2])
    · exact ((hncC.mul ((hncC.mul (hEijC 0 0)).add (hnsC.mul (hEijC 0 1)))).add
        (hnsC.mul ((hncC.mul (hEijC 1 0)).add (hnsC.mul (hEijC 1 1)))))
    · obtain ⟨_, _, hp0, hp1⟩ := hpt y hy
      rw [hsplit y hy, (fan_entry_rows_aux_frame2 T l l' y (hne y hy) (hne' y hy)).1,
          fan_kit_aux_quad, hp0, hp1]
  · refine hfin ?_ (hΩC.mul (hcDC.mul hcDC)) hE4 hΩc2 (fun y hy ↦ ?_)
        (by rw [← hcore, ← hc]; linarith [hEle, hΩle3])
    · exact ((hncC.mul ((hnsC.mul (hEijC 0 0)).add (hcC.mul (hEijC 0 1)))).add
        (hnsC.mul ((hnsC.mul (hEijC 1 0)).add (hcC.mul (hEijC 1 1)))))
    · obtain ⟨h0, h1, hp0, hp1⟩ := hpt y hy
      rw [hsplit y hy, (fan_entry_rows_aux_frame2 T l l' y (hne y hy) (hne' y hy)).2,
          fan_kit_aux_quad, h0, h1, hp0, hp1]
      ring

/-- `fan_frame_entries_bdd` for `X = Dop`, from the smoothness of `Dop - Om • shear` instead of that
of its entries. -/
theorem fan_entry_rows (T : TowerData κ Pr) (Om : ℝ → ℝ) (Dop : ℝ → (R2 →L[ℝ] R2)) (l l' : ℕ)
    {a' b' : ℝ} (hab : a' < b') (a : ℕ)
    {K P SΩ e₀ : ℝ} {W : ℕ → ℝ} (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0) (hP : 0 ≤ P)
    (hS : 0 ≤ SΩ) (he : 0 ≤ e₀)
    (hne : ∀ y ∈ Icc a' b', T.xiN l y ≠ 0) (hne' : ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b'))
    (hΩC : ContDiffOn ℝ ∞ Om (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦ Dop s - Om s • Layer.shearCLM (T.xi l' s)) (Icc a' b'))
    (hτ : Kit.Weight.Bdd P W a (T.tauTilt l) (Icc a' b'))
    (hτ' : Kit.Weight.Bdd P W a (T.tauTilt l') (Icc a' b'))
    (hΩ : Kit.Weight.Bdd SΩ W a Om (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W a
      (fun s ↦ inner ℝ (e i) ((Dop s - Om s • Layer.shearCLM (T.xi l' s)) (e j))) (Icc a' b')) :
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ * P ^ 2 + e₀)) W a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Dop s) (perp (unitVec (T.xiN l s))))) (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ * P + e₀)) W a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Dop s) (unitVec (T.xiN l s)))) (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ * P + e₀)) W a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) ((Dop s) (perp (unitVec (T.xiN l s)))))
        (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * (SΩ + e₀)) W a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) ((Dop s) (unitVec (T.xiN l s)))) (Icc a' b') :=
  fan_frame_entries_bdd T l l' Dop Om hab a hW hW0 hP hS he hne hne' hτC hτ'C hΩC
    (fun i j ↦
      (((innerSL ℝ (e i : R2)).comp
        (ContinuousLinearMap.apply ℝ R2 (e j))).contDiff.comp_contDiffOn hEC).congr
      fun s _ ↦ by simp) hτ hτ' hΩ hE

/-- `⟨v, w⟩ = v_0 ⟨e_0, w⟩ + v_1 ⟨e_1, w⟩`. -/
private theorem fan_Gentry_rows_aux_coord (v w : R2) :
    inner ℝ v w = v 0 * inner ℝ (e 0) w + v 1 * inner ℝ (e 1) w := by
  rw [BoussinesqBlowup.inner_coord, BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.inner_coord]
  simp [e]

/-- Weighted bounds on the entries of a site temperature gradient in the frame of layer `l`. -/
theorem fan_Gentry_rows (T : TowerData κ Pr) (l l' : ℕ) {a' b' : ℝ} (hab : a' < b') (a : ℕ)
    {K P SA eG : ℝ} {W : ℕ → ℝ} (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0)
    (hP : 0 ≤ P) (hSA : 0 ≤ SA)
    (hne : ∀ y ∈ Icc a' b', T.xiN l y ≠ 0) (hne' : ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b'))
    (hAC : ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b'))
    (hGC : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a' b'))
    (hsgn : ∀ y ∈ Icc a' b', T.Theta l' y < 0)
    (hτ : Kit.Weight.Bdd P W a (T.tauTilt l) (Icc a' b'))
    (hτ' : Kit.Weight.Bdd P W a (T.tauTilt l') (Icc a' b'))
    (hA : Kit.Weight.Bdd SA W a (T.Agrad l') (Icc a' b'))
    (hEG : ∀ j : Fin 2, Kit.Weight.Bdd eG W a
      (fun s ↦ inner ℝ (e j) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b')) :
    Kit.Weight.Bdd (2 * 2 ^ a * K *
      ((P + 1) ^ 2 * (2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) * (SA + eG)) W a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) (Reg.siteG T l' s)) (Icc a' b') ∧
    Kit.Weight.Bdd (2 * 2 ^ a * K *
      ((P + 1) ^ 2 * (2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) * (SA * P + eG)) W a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a' b') := by
  have hK := hW.K_pos
  obtain ⟨core, hcore⟩ : ∃ core : ℝ, core = (2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (P + 1) ^ 2 * core := ⟨_, rfl⟩
  have h2aK : (0 : ℝ) ≤ 2 ^ a * K := mul_nonneg (pow_pos two_pos a).le hK.le
  have hcore1 : 1 ≤ core := by
    rw [hcore]; exact one_le_pow₀
        (by nlinarith [mul_nonneg h2aK (by positivity : (0 : ℝ) ≤ 4 * P ^ 2 + 1)])
  have hcore0 : 0 ≤ core := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hU := uniqueDiffOn_Icc hab
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    exact_mod_cast le_top
  have hsC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcC : ContDiffOn ℝ ∞ (fun y ↦ Real.cos (T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hnsC : ContDiffOn ℝ ∞ (fun y ↦ -Real.sin (T.tauTilt l y)) (Icc a' b') := hsC.neg
  have hncC : ContDiffOn ℝ ∞ (fun y ↦ -Real.cos (T.tauTilt l y)) (Icc a' b') := hcC.neg
  have hDC : ContDiffOn ℝ ∞ (fun y ↦ T.tauTilt l' y - T.tauTilt l y) (Icc a' b') := hτ'C.sub hτC
  have hsDC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hDC
  have hcDC : ContDiffOn ℝ ∞ (fun y ↦ Real.cos (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hDC
  have hEjC : ∀ j : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (e j) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') := by
    intro j
    have h := (innerSL ℝ (e j : R2)).contDiff.comp_contDiffOn hGC
    exact h.congr fun s _ ↦ by simp
  have hD : Kit.Weight.Bdd (2 * P) W a (fun y ↦ T.tauTilt l' y - T.tauTilt l y) (Icc a' b') := by
    intro m hm y hy
    change |iteratedDerivWithin m (T.tauTilt l' - T.tauTilt l) (Icc a' b') y| ≤ _
    rw [iteratedDerivWithin_sub hy hU ((hτ'C.contDiffWithinAt hy).of_le (le_top' m))
      ((hτC.contDiffWithinAt hy).of_le (le_top' m))]
    calc |iteratedDerivWithin m (T.tauTilt l') (Icc a' b') y -
          iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y|
        ≤ |iteratedDerivWithin m (T.tauTilt l') (Icc a' b') y| +
          |iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y| :=
          abs_sub _ _
      _ ≤ P * W m + P * W m := add_le_add (hτ' m hm y hy) (hτ m hm y hy)
      _ = 2 * P * W m := by ring
  obtain ⟨hsD, hcD⟩ := fan_kit_aux_sincos hab hW hW0 hDC (by linarith : (0 : ℝ) ≤ 2 * P) a hD
  obtain ⟨hs, hc⟩ := fan_kit_aux_sincos hab hW hW0 hτC hP a hτ
  have hc2P : (2 * P + 1) * (2 ^ a * K * ((2 * P) ^ 2 + 1) + 1) ^ a = (2 * P + 1) * core := by grind
  rw [hc2P] at hsD hcD
  have hcP : (P + 1) * (2 ^ a * K * (P ^ 2 + 1) + 1) ^ a ≤ (P + 1) * core := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [hcore]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg h2aK (sq_nonneg P)]
  have hmonoB : ∀ {f : ℝ → ℝ} {F F' : ℝ}, Kit.Weight.Bdd F W a f (Icc a' b') → F ≤ F' →
      Kit.Weight.Bdd F' W a f (Icc a' b') :=
    fun h hle m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right hle (hW.pos m).le)
  have hneg : ∀ {f : ℝ → ℝ} {F : ℝ}, Kit.Weight.Bdd F W a f (Icc a' b') →
      Kit.Weight.Bdd F W a (fun y ↦ -f y) (Icc a' b') := by
    intro f F hf m hm y hy
    rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hf m hm y hy
  have hPc : (P + 1) * core ≤ B := by rw [hB]; nlinarith [mul_nonneg hP hcore0]
  have hsB : Kit.Weight.Bdd B W a (fun y ↦ Real.sin (T.tauTilt l y)) (Icc a' b') :=
    hmonoB hs
      (by rw [hB]; nlinarith [hcP, mul_nonneg hP hcore0, mul_nonneg (mul_nonneg hP hP) hcore0])
  have hcB : Kit.Weight.Bdd B W a (fun y ↦ Real.cos (T.tauTilt l y)) (Icc a' b') :=
    hmonoB hc (hcP.trans hPc)
  have hnsB := hneg hsB
  have hncB := hneg hcB
  have hcDB : Kit.Weight.Bdd B W a (fun y ↦
      Real.cos (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    hmonoB hcD (by rw [hB]; nlinarith [hcore0])
  have hsDB : Kit.Weight.Bdd (2 * P * B) W a (fun y ↦
      Real.sin (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    hmonoB hsD (by rw [hB]; nlinarith [mul_nonneg hP hcore0, mul_nonneg (mul_nonneg hP hP) hcore0])
  have hlin : ∀ (v0 v1 : ℝ → ℝ), ContDiffOn ℝ ∞ v0 (Icc a' b') → ContDiffOn ℝ ∞ v1 (Icc a' b') →
      Kit.Weight.Bdd B W a v0 (Icc a' b') → Kit.Weight.Bdd B W a v1 (Icc a' b') →
      Kit.Weight.Bdd (2 ^ a * K * B * eG + 2 ^ a * K * B * eG) W a
        (fun s ↦ v0 s * inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s) +
          v1 s * inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') := by
    intro v0 v1 hv0C hv1C hv0 hv1
    exact Kit.Weight.Bdd.add hab ((hv0C.mul (hEjC 0)).of_le (le_top' a))
        ((hv1C.mul (hEjC 1)).of_le (le_top' a))
      (Kit.Weight.Bdd.mul hab hW (hv0C.of_le (le_top' a)) ((hEjC 0).of_le (le_top' a)) hv0 (hEG 0))
      (Kit.Weight.Bdd.mul hab hW (hv1C.of_le (le_top' a)) ((hEjC 1).of_le (le_top' a)) hv1 (hEG 1))
  have hlinC : ∀ (v0 v1 : ℝ → ℝ), ContDiffOn ℝ ∞ v0 (Icc a' b') →
      ContDiffOn ℝ ∞ v1 (Icc a' b') → ContDiffOn ℝ ∞
      (fun s ↦ v0 s * inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s) +
        v1 s * inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') :=
    fun v0 v1 hv0C hv1C ↦ (hv0C.mul (hEjC 0)).add (hv1C.mul (hEjC 1))
  have hAc : Kit.Weight.Bdd (2 ^ a * K * SA * B) W a
      (fun y ↦ T.Agrad l' y * Real.cos (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hAC.of_le (le_top' a)) (hcDC.of_le (le_top' a)) hA hcDB
  have hAs : Kit.Weight.Bdd (2 ^ a * K * SA * (2 * P * B)) W a
      (fun y ↦ T.Agrad l' y * Real.sin (T.tauTilt l' y - T.tauTilt l y)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hAC.of_le (le_top' a)) (hsDC.of_le (le_top' a)) hA hsDB
  have hpt : ∀ y ∈ Icc a' b',
      inner ℝ (unitVec (T.xiN l y)) (Reg.siteG T l' y) =
        (-Real.sin (T.tauTilt l y) * inner ℝ (e 0) (Reg.siteG T l' y - T.Theta l' y • T.xi l' y) +
          Real.cos (T.tauTilt l y) * inner ℝ (e 1) (Reg.siteG T l' y - T.Theta l' y • T.xi l' y)) +
        -(T.Agrad l' y * Real.cos (T.tauTilt l' y - T.tauTilt l y)) ∧
      inner ℝ (perp (unitVec (T.xiN l y))) (Reg.siteG T l' y) =
        (-Real.cos (T.tauTilt l y) * inner ℝ (e 0) (Reg.siteG T l' y - T.Theta l' y • T.xi l' y) +
          -Real.sin (T.tauTilt l y) * inner ℝ (e 1) (Reg.siteG T l' y - T.Theta l' y • T.xi l' y)) +
        -(T.Agrad l' y * Real.sin (T.tauTilt l' y - T.tauTilt l y)) := by
    intro y hy
    have hNl' : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
    have hn : ‖T.xiN l' y‖ ≠ 0 := norm_ne_zero_iff.2 (hne' y hy)
    have hu := (fan_frame T l l' y (hne y hy) (hne' y hy) 0).1
    have hu' := (fan_frame T l' l y (hne' y hy) (hne y hy) 0).1
    have hu0 : unitVec (T.xiN l y) 0 = -Real.sin (T.tauTilt l y) := by rw [hu]; simp [e]
    have hu1 : unitVec (T.xiN l y) 1 = Real.cos (T.tauTilt l y) := by rw [hu]; simp [e]
    have hu'0 : unitVec (T.xiN l' y) 0 = -Real.sin (T.tauTilt l' y) := by rw [hu']; simp [e]
    have hu'1 : unitVec (T.xiN l' y) 1 = Real.cos (T.tauTilt l' y) := by rw [hu']; simp [e]
    have hp0 : perp (unitVec (T.xiN l y)) 0 = -Real.cos (T.tauTilt l y) := by
      rw [(Tower.frame2D_facts_aux_perp_coord _).1, hu1]
    have hp1 : perp (unitVec (T.xiN l y)) 1 = -Real.sin (T.tauTilt l y) := by
      rw [(Tower.frame2D_facts_aux_perp_coord _).2, hu0]
    have hxi : T.xi l' y = (T.N l' * ‖T.xiN l' y‖) • unitVec (T.xiN l' y) := by
      unfold TowerData.xi unitVec
      rw [smul_smul, mul_assoc, mul_one_div_cancel hn, mul_one]
    have hAmp : T.Theta l' y * (T.N l' * ‖T.xiN l' y‖) = -T.Agrad l' y := by
      unfold TowerData.Agrad TowerData.xi
      rw [norm_smul, Real.norm_of_nonneg hNl'.le, abs_of_neg (hsgn y hy)]; ring
    have hsplit : Reg.siteG T l' y = (Reg.siteG T l' y - T.Theta l' y • T.xi l' y) +
        T.Theta l' y • T.xi l' y :=
      (sub_add_cancel _ _).symm
    have hcd : Real.cos (T.tauTilt l' y - T.tauTilt l y) =
        Real.cos (T.tauTilt l' y) * Real.cos (T.tauTilt l y) + Real.sin (T.tauTilt l' y) *
          Real.sin (T.tauTilt l y) :=
      Real.cos_sub _ _
    have hsd : Real.sin (T.tauTilt l' y - T.tauTilt l y) =
        Real.sin (T.tauTilt l' y) * Real.cos (T.tauTilt l y) - Real.cos (T.tauTilt l' y) *
          Real.sin (T.tauTilt l y) :=
      Real.sin_sub _ _
    constructor
    · conv_lhs => rw [hsplit]
      rw [inner_add_right, hxi, smul_smul, inner_smul_right, hAmp,
        fan_Gentry_rows_aux_coord (unitVec (T.xiN l y)) (Reg.siteG T l' y - _),
        BoussinesqBlowup.inner_coord (unitVec (T.xiN l y)) (unitVec (T.xiN l' y)), hu0, hu1,
          hu'0, hu'1, hcd]
      ring
    · conv_lhs => rw [hsplit]
      rw [inner_add_right, hxi, smul_smul, inner_smul_right, hAmp,
        fan_Gentry_rows_aux_coord (perp (unitVec (T.xiN l y))) (Reg.siteG T l' y - _),
        BoussinesqBlowup.inner_coord (perp (unitVec (T.xiN l y)))
          (unitVec (T.xiN l' y)), hp0,
          hp1, hu'0, hu'1, hsd]
      ring
  have hfin : ∀ {f g h : ℝ → ℝ} {F G Ftot : ℝ}, ContDiffOn ℝ ∞ g (Icc a' b') →
      ContDiffOn ℝ ∞ h (Icc a' b') →
      Kit.Weight.Bdd F W a g (Icc a' b') → Kit.Weight.Bdd G W a h (Icc a' b') →
      (∀ y ∈ Icc a' b', f y = g y + h y) → F + G ≤ Ftot →
      Kit.Weight.Bdd Ftot W a f (Icc a' b') := by
    intro f g h F G Ftot hgC hhC hg hh heq hle m hm y hy
    have hsum := Kit.Weight.Bdd.add hab (hgC.of_le (le_top' a)) (hhC.of_le (le_top' a)) hg hh
    rw [iteratedDerivWithin_congr (f := f) (fun z hz ↦ heq z hz) hy]
    exact (hsum m hm y hy).trans (mul_le_mul_of_nonneg_right hle (hW.pos m).le)
  have hSAB : 0 ≤ 2 ^ a * K * SA * B := by positivity
  refine ⟨?_, ?_⟩
  · refine hfin (hlinC _ _ hnsC hcC) (hAC.mul hcDC).neg (hlin _ _ hnsC hcC hnsB hcB) (hneg hAc)
      (fun y hy ↦ (hpt y hy).1) ?_
    rw [← hcore, ← hB]; nlinarith [mul_nonneg h2aK hB0]
  · refine hfin (hlinC _ _ hncC hnsC) (hAC.mul hsDC).neg (hlin _ _ hncC hnsC hncB hnsB) (hneg hAs)
      (fun y hy ↦ (hpt y hy).2) ?_
    rw [← hcore, ← hB]; nlinarith [mul_nonneg h2aK hB0]

/-- Weighted bounds pass to the reciprocal of a function bounded away from zero. -/
theorem fan_weight_inv (K Q δ₀ : ℝ) (hδ : 0 < δ₀) (n : ℕ) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ (W : ℕ → ℝ), Kit.Weight.SubMult K W → 1 ≤ W 0 →
    ∀ (a b : ℝ), a < b → ∀ (q : ℝ → ℝ), ContDiffOn ℝ ∞ q (Icc a b) → (∀ x ∈ Icc a b, δ₀ ≤ |q x|) →
    Kit.Weight.Bdd Q W n q (Icc a b) → Kit.Weight.Bdd R W n (fun x ↦ (q x)⁻¹) (Icc a b) := by
  induction n with
  | zero =>
    refine ⟨1 / δ₀, by positivity, ?_⟩
    intro W _ hW0 a b _ q _ hqδ _ m hm x hx
    rw [Nat.le_zero.1 hm, iteratedDerivWithin_zero, abs_inv]
    calc |q x|⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ (hqδ x hx)
      _ = 1 / δ₀ * 1 := by ring
      _ ≤ 1 / δ₀ * W 0 := mul_le_mul_of_nonneg_left hW0 (by positivity)
  | succ n ih =>
    obtain ⟨Rn, _, hRn⟩ := ih
    refine ⟨max (1 / δ₀) (2 ^ n * K * (2 ^ n * K * Rn * Rn) * Q),
        le_trans (by positivity) (le_max_left _ _), ?_⟩
    intro W hW hW0 a b hab q hq hqδ hQ
    have hU := uniqueDiffOn_Icc hab
    have hq0 : ∀ x ∈ Icc a b, q x ≠ 0 := fun x hx h ↦ by grind
    have hr : Kit.Weight.Bdd Rn W n (fun x ↦ (q x)⁻¹) (Icc a b) :=
      hRn W hW hW0 a b hab q hq hqδ (hQ.mono (Nat.le_succ n) le_rfl hW)
    have hrn : ContDiffOn ℝ n (fun x ↦ (q x)⁻¹) (Icc a b) :=
      (hq.inv hq0).of_le (by exact_mod_cast le_top)
    have hqn1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) q (Icc a b) := hq.of_le (by exact_mod_cast le_top)
    have hdqC : ContDiffOn ℝ n (derivWithin q (Icc a b)) (Icc a b) :=
      hqn1.derivWithin hU (by norm_cast)
    have hr2 := Kit.Weight.Bdd.mul hab hW hrn hrn hr hr
    have hq' := fan_kit_aux_deriv hQ
    have hp0 := Kit.Weight.Bdd.mul_shift hab hW (hrn.mul hrn) hdqC hr2 hq'
    have hp := Kit.Weight.Bdd.const_mul hab (-1) ((hrn.mul hrn).mul hdqC) hp0
    rw [abs_neg, abs_one, one_mul] at hp
    have hp' : Kit.Weight.Bdd (max (1 / δ₀) (2 ^ n * K * (2 ^ n * K * Rn * Rn) * Q))
        (fun m ↦ W (m + 1)) n
        (fun x ↦ -1 * ((q x)⁻¹ * (q x)⁻¹ * derivWithin q (Icc a b) x)) (Icc a b) :=
      fun m hm x hx ↦ (hp m hm x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW.pos _).le)
    refine Kit.Weight.Bdd.of_deriv hab (fun x hx ↦ ?_) hp' (fun x hx ↦ ?_)
    · have hd : HasDerivWithinAt q (derivWithin q (Icc a b) x) (Icc a b) x :=
        ((hq.differentiableOn (by simp)) x hx).hasDerivWithinAt
      refine (hd.inv (hq0 x hx)).congr_deriv ?_
      rw [div_eq_mul_inv, pow_two, mul_inv]
      ring
    · rw [abs_inv]
      calc |q x|⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ (hqδ x hx)
        _ = 1 / δ₀ * 1 := by ring
        _ ≤ max (1 / δ₀) (2 ^ n * K * (2 ^ n * K * Rn * Rn) * Q) * W 0 :=
            mul_le_mul (le_max_left _ _) hW0 zero_le_one
              (le_trans (by positivity) (le_max_left _ _))

/-- Weighted bounds on the sum over older layers of the site gradients read in the frame of layer
`k`. -/
theorem fan_step_slow_aux_Bsum (T : TowerData κ Pr) (k : ℕ) (Om : ℕ → ℝ → ℝ) (hk : 1 ≤ k)
    {a' b' : ℝ} (hab : a' < b') (n : ℕ)
    {M N cE : ℝ} (hM0 : 0 ≤ M) (hN1 : 1 ≤ N) (hMN : M ≤ N)
    (hcE : cE = 16 * 4 ^ n * M ^ 2 *
      ((2 * (2 * N) + 1) ^ 4 * ((2 ^ n * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ n) ^ 2))
    (hψ : ∀ m, 0 < T.psi0 (m + 1)) (hϖ : ∀ m, 0 < T.varpiS m) (hσp : ∀ m, 0 < T.sigmaFlat m)
    (hψle : ∀ m, m ≤ k → T.psi0 (m + 1) ≤ 1)
    (hψmono : ∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1))
    (hσN : ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ N * T.varpiS l)
    (hϖσ : ∀ l, T.varpiS l ≤ N * (T.sigmaFlat l * T.psi0 (l + 1)))
    (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan (k - 1) k i)) (hW0 : 1 ≤ T.Ufan (k - 1) k 0)
    (hneJ : ∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hsmJ : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b') ∧
      ContDiffOn ℝ ∞ (Om l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T l' s -
          Om l' s • Layer.shearCLM (T.xi l' s)) (Icc a' b'))
    (hτold : ∀ l', l' ≤ k - 1 →
      Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan (k - 1) k i) n
        (T.tauTilt l') (Icc a' b'))
    (hτk : Kit.Weight.Bdd (M * T.psi0 (k - 1 + 1)) (fun i ↦ T.Ufan (k - 1) k i) n
      (T.tauTilt k) (Icc a' b'))
    (hΩold : ∀ l', l' ≤ k - 1 →
      Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan (k - 1) k i) n (Om l') (Icc a' b'))
    (hEold : ∀ l', l' ≤ k - 1 → l' < k → ∀ i j : Fin 2,
      Kit.Weight.Bdd (M * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan (k - 1) k i) n
        (fun s ↦ inner ℝ (e i) ((Reg.siteD T l' s - Om l' s • Layer.shearCLM (T.xi l' s)) (e j)))
          (Icc a' b')) :
    Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
        (Icc a' b') ∧
    Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (unitVec (T.xiN k s)))) (Icc a' b') ∧
    Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
      (Icc a' b') ∧
    Kit.Weight.Bdd (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.sigmaFlat l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (unitVec (T.xiN k s))))
        (Icc a' b') := by
  have hN0 : 0 ≤ N := by linarith
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  have hper : ∀ l' ∈ Finset.range k,
      Kit.Weight.Bdd (8 * N ^ 5 * cE * T.varpiS l') (fun i ↦ T.Ufan (k - 1) k i) n
        (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
          (Icc a' b') ∧
      Kit.Weight.Bdd (8 * N ^ 5 * cE * T.varpiS l') (fun i ↦ T.Ufan (k - 1) k i) n
        (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (unitVec (T.xiN k s))))
          (Icc a' b') ∧
      Kit.Weight.Bdd (8 * N ^ 5 * cE * T.varpiS l') (fun i ↦ T.Ufan (k - 1) k i) n
        (fun s ↦ inner ℝ (perp (unitVec (T.xiN k s)))
          ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s))))) (Icc a' b') ∧
      Kit.Weight.Bdd (2 * N ^ 2 * cE * T.sigmaFlat l') (fun i ↦ T.Ufan (k - 1) k i) n
        (fun s ↦ inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (unitVec (T.xiN k s))))
          (Icc a' b') := by
    intro l' hl'm
    have hl' : l' ≤ k - 1 := by have := Finset.mem_range.1 hl'm; omega
    have hl'k : l' < k := Finset.mem_range.1 hl'm
    have hψl' := hψ l'
    have hϖl' := hϖ l'
    have hσl' := hσp l'
    have hP0 : 0 ≤ M * T.psi0 (l' + 1) := mul_nonneg hM0 (hψ l').le
    have hτl : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan (k - 1) k i) n (T.tauTilt k)
        (Icc a' b') := by
      have hψll : T.psi0 (k - 1 + 1) ≤ T.psi0 (l' + 1) := hψmono l' (k - 1) hl'
      exact fun m hm y hy ↦ (hτk m hm y hy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hψll hM0) (hW.pos m).le)
    obtain ⟨h1, h2, h3, h4⟩ :=
      fan_entry_rows T (Om l') (Reg.siteD T l') k l' hab n hW hW0 hP0 (mul_nonneg hM0 (hσp l').le)
      (mul_nonneg (mul_nonneg hM0 (hψ l').le) (hϖ l').le) (hneJ k (by omega)) (hneJ l' (by omega))
      (hsmJ k le_rfl).1 (hsmJ l' (by omega)).1 (hsmJ l' (by omega)).2.1 (hsmJ l' (by omega)).2.2.2.2
      hτl (hτold l' hl') (hΩold l' hl') (hEold l' hl' hl'k)
    have hPle : M * T.psi0 (l' + 1) ≤ 2 * N := by nlinarith [hψle l' (by omega)]
    have hc_le : 16 * 4 ^ n * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ n * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ n) ^ 2) ≤ cE := by
      rw [hcE]
      have hq : (2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 ≤ (2 * (2 * N) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have hr : (2 ^ n * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ n ≤
          (2 ^ n * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        have : (M * T.psi0 (l' + 1)) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hP0 hPle 2
        nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos n).le hM0)
            (by nlinarith : (0 : ℝ) ≤ (2 * N) ^ 2 - (M * T.psi0 (l' + 1)) ^ 2)]
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
        (by positivity)
    have hSP : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ≤ N ^ 4 * T.varpiS l' := by
      have h1' : T.sigmaFlat l' * T.psi0 (l' + 1) ≤ N * T.varpiS l' := hσN l'
      have e1 : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) =
          M ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) := by ring
      have hM2 : M ^ 2 ≤ N ^ 3 := by
        nlinarith [pow_le_pow_left₀ hM0 hMN 2, pow_le_pow_right₀ hN1 (show 2 ≤ 3 by norm_num)]
      rw [e1]
      calc M ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) ≤ N ^ 3 * (N * T.varpiS l') :=
            mul_le_mul hM2 h1' (mul_nonneg (hσp l').le (hψ l').le) (by positivity)
        _ = N ^ 4 * T.varpiS l' := by ring
    have he0 : M * T.psi0 (l' + 1) * T.varpiS l' ≤ N ^ 4 * T.varpiS l' := by
      have : M * T.psi0 (l' + 1) ≤ N ^ 4 := by
        calc M * T.psi0 (l' + 1) ≤ M * 1 := mul_le_mul_of_nonneg_left (hψle l' (by omega)) hM0
          _ ≤ N ^ 4 := by nlinarith [pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num)]
      exact mul_le_mul_of_nonneg_right this (hϖ l').le
    have hN41 : N ^ 4 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
    have hsize1 : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ^ 2 + M * T.psi0 (l' + 1) *
        T.varpiS l' ≤ 8 * N ^ 5 * T.varpiS l' := by
      have hx : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ^ 2 =
          (M * T.sigmaFlat l' * (M * T.psi0 (l' + 1))) * (M * T.psi0 (l' + 1)) := by
        linarith
      rw [hx]
      have h2 : (M * T.sigmaFlat l' * (M * T.psi0 (l' + 1))) * (M * T.psi0 (l' + 1)) ≤
          (N ^ 4 * T.varpiS l') * (2 * N) :=
        mul_le_mul hSP hPle hP0 (by positivity)
      nlinarith [mul_nonneg (pow_nonneg hN0 4) (hϖ l').le, mul_nonneg (pow_nonneg hN0 5) (hϖ l').le]
    have hsize2 : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l' ≤
        8 * N ^ 5 * T.varpiS l' := by
      nlinarith [mul_nonneg (pow_nonneg hN0 4) (hϖ l').le,
          mul_le_mul_of_nonneg_right hN41 (hϖ l').le]
    have hsize4 : M * T.sigmaFlat l' + M * T.psi0 (l' + 1) * T.varpiS l' ≤
        2 * N ^ 2 * T.sigmaFlat l' := by
      have h1 : M * T.sigmaFlat l' ≤ N ^ 2 * T.sigmaFlat l' :=
        mul_le_mul_of_nonneg_right (hMN.trans (by nlinarith)) (hσp l').le
      have h2 : M * T.psi0 (l' + 1) * T.varpiS l' ≤ N ^ 2 * T.sigmaFlat l' := by
        have h3 : T.varpiS l' ≤ N * T.sigmaFlat l' := by
          calc T.varpiS l' ≤ N * (T.sigmaFlat l' * T.psi0 (l' + 1)) := hϖσ l'
            _ ≤ N * (T.sigmaFlat l' * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hψle l' (by omega)) (hσp l').le) hN0
            _ = N * T.sigmaFlat l' := by ring
        calc M * T.psi0 (l' + 1) * T.varpiS l' ≤ N * 1 * (N * T.sigmaFlat l') :=
              mul_le_mul (mul_le_mul hMN (hψle l' (by omega)) (hψ l').le hN0) h3 (hϖ l').le
                (by positivity)
          _ = N ^ 2 * T.sigmaFlat l' := by ring
      linarith
    have hfin : ∀ {f : ℝ → ℝ} {S : ℝ} (B : ℝ),
        Kit.Weight.Bdd (16 * 4 ^ n * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ n * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ n) ^ 2) * S) (fun i ↦
          T.Ufan (k - 1) k i) n f (Icc a' b') →
        0 ≤ S → S ≤ B → Kit.Weight.Bdd (cE * B) (fun i ↦ T.Ufan (k - 1) k i) n f (Icc a' b') := by
      intro f S B hB hS hSB m hm y hy
      exact (hB m hm y hy).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul hc_le hSB hS hcE0) (hW.pos m).le)
    have hnn1 : 0 ≤ M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) ^ 2 + M * T.psi0 (l' + 1) *
        T.varpiS l' := by positivity
    have hnn2 : 0 ≤ M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) *
        T.varpiS l' := by positivity
    have hnn4 : 0 ≤ M * T.sigmaFlat l' + M * T.psi0 (l' + 1) * T.varpiS l' := by positivity
    have e8 : cE * (8 * N ^ 5 * T.varpiS l') = 8 * N ^ 5 * cE * T.varpiS l' := by ring
    have e2 : cE * (2 * N ^ 2 * T.sigmaFlat l') = 2 * N ^ 2 * cE * T.sigmaFlat l' := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hfin _ h1 hnn1 hsize1; rwa [e8] at this
    · have := hfin _ h2 hnn2 hsize2; rwa [e8] at this
    · have := hfin _ h3 hnn2 hsize2; rwa [e8] at this
    · have := hfin _ h4 hnn4 hsize4; rwa [e2] at this
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.xiN k s)) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.tauTilt k s)) • e 0 + Real.cos (T.tauTilt k s) • e 1 : R2)) (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn (hsmJ k le_rfl).1).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn (hsmJ k le_rfl).1).smul contDiffOn_const))
    exact h.congr fun s hs ↦
        (fan_frame T k k s (hneJ k (by omega) s hs) (hneJ k (by omega) s hs) 0).1
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.xiN k s))) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦ Jop (unitVec (T.xiN k s))) (Icc a' b') :=
      Jop.contDiff.comp_contDiffOn huC
    exact h.congr fun s _ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
  have hC : ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v (Icc a' b') → ContDiffOn ℝ ∞ w (Icc a' b') →
      ∀ l' ∈ Finset.range k, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (v s) ((Reg.siteD T l' s) (w s)))
        (Icc a' b') := by
    intro v w hv hw l' hl'm
    have hl' : l' ≤ k := by have := Finset.mem_range.1 hl'm; omega
    exact hv.inner ℝ (((hsmJ l' hl').2.2.2.1).clm_apply hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range k)
      (fun l' s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
      (fun l' ↦ 8 * N ^ 5 * cE * T.varpiS l') (fun _ i ↦ T.Ufan (k - 1) k i) (hC _ _ huC hpC)
      (fun l' hl' ↦ (hper l' hl').1) m hm y hy
    refine h.trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  · intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range k)
      (fun l' s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (unitVec (T.xiN k s))))
      (fun l' ↦ 8 * N ^ 5 * cE * T.varpiS l') (fun _ i ↦ T.Ufan (k - 1) k i) (hC _ _ huC huC)
      (fun l' hl' ↦ (hper l' hl').2.1) m hm y hy
    refine h.trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  · intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range k)
      (fun l' s ↦ inner ℝ (perp (unitVec (T.xiN k s)))
        ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
      (fun l' ↦ 8 * N ^ 5 * cE * T.varpiS l') (fun _ i ↦ T.Ufan (k - 1) k i) (hC _ _ hpC hpC)
      (fun l' hl' ↦ (hper l' hl').2.2.1) m hm y hy
    refine h.trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  · intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range k)
      (fun l' s ↦ inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (unitVec (T.xiN k s))))
      (fun l' ↦ 2 * N ^ 2 * cE * T.sigmaFlat l') (fun _ i ↦ T.Ufan (k - 1) k i) (hC _ _ hpC huC)
      (fun l' hl' ↦ (hper l' hl').2.2.2) m hm y hy
    refine h.trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]

/-- `fan_step_slow_aux_Phi` when the derivative of the shear carries an extra term `R`. -/
theorem fan_step_slow_aux_Phi_forced (T : TowerData κ Pr) (k : ℕ) {a' b' : ℝ} (hab : a' < b')
    (n : ℕ) {K M H Φ₀ : ℝ} (R : ℝ → ℝ) {ER YR : ℝ}
    (hκ : 0 < κ) (hW : Kit.Weight.SubMult K (fun i ↦ T.varpiS k ^ i)) (hϖ : 0 < T.varpiS k)
    (hψ : 0 < T.psi0 (k + 1))
    (hψ1 : T.psi0 (k + 1) ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H) (hΦ₀ : 0 ≤ Φ₀)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a' b'))
    (hAC : ContDiffOn ℝ ∞ (T.Agrad k) (Icc a' b')) (hApos : ∀ t ∈ Icc a' b', 0 < T.Agrad k t)
    (hAms : 0 < T.Agrad k (T.manStart (k + 1)))
    (htorque : ∀ t ∈ Icc a' b',
      HasDerivWithinAt (T.Omega k) (κ * T.Agrad k t * Real.sin (T.tauTilt k t) + R t) (Icc a' b') t)
    (hYR : 0 ≤ YR) (hRC : ContDiffOn ℝ ∞ R (Icc a' b'))
    (hR : Kit.Weight.Bdd ER (fun i ↦ T.varpiS k ^ i) n R (Icc a' b'))
    (hRs : |(Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))))⁻¹| * ER ≤ YR * T.varpiS k)
    (hlogA : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad k x)) (Icc a' b')) (Icc a' b')
          y| ≤ H * T.varpiS k ^ (m + 1))
    (hτ : Kit.Weight.Bdd (M * T.psi0 (k + 1)) (fun i ↦ T.varpiS k ^ i) n (T.tauTilt k) (Icc a' b'))
    (hratio : ∀ t ∈ Icc a' b', T.Agrad k t / T.Agrad k (T.manStart (k + 1)) ≤ 1.0015)
    (hΦ0 : ∀ t ∈ Icc a' b', |(T.Omega k t - T.Omega k (T.manStart (k + 1))) /
          Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))| ≤ Φ₀) :
    Kit.Weight.Bdd (1.0015 * (2 ^ n * K * H + 1) ^ n) (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ T.Agrad k t / T.Agrad k (T.manStart (k + 1))) (Icc a' b') ∧
    Kit.Weight.Bdd (Φ₀ + 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
          (M * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n)) + YR)
      (fun i ↦ T.varpiS k ^ i) (n + 1)
      (fun t ↦ (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
          Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))) (Icc a' b') := by
  have hU := uniqueDiffOn_Icc hab
  have hK := hW.K_pos
  have hW0 : (fun i ↦ T.varpiS k ^ i) 0 = 1 := pow_zero _
  set Ams := T.Agrad k (T.manStart (k + 1))
  set s := κ * Ams with hsdef
  have hs : 0 < s := mul_pos hκ hAms
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hϖeq : T.varpiS k = T.psi0 (k + 1) * Real.sqrt s := rfl
  set r : ℝ → ℝ := fun t ↦ T.Agrad k t / Ams with hr
  set h : ℝ → ℝ := derivWithin (fun x ↦ Real.log (T.Agrad k x)) (Icc a' b') with hh
  have hAne : ∀ t ∈ Icc a' b', T.Agrad k t ≠ 0 := fun t ht ↦ (hApos t ht).ne'
  have hlogC : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad k x)) (Icc a' b') := hAC.log hAne
  have hrC : ContDiffOn ℝ ∞ r (Icc a' b') := hAC.div_const _
  have hhC : ContDiffOn ℝ ∞ h (Icc a' b') := hlogC.derivWithin hU (by exact_mod_cast le_top)
  have hrd : ∀ x ∈ Icc a' b', HasDerivWithinAt r (h x * r x) (Icc a' b') x := by
    intro x hx
    have hAd : HasDerivWithinAt (T.Agrad k) (derivWithin (T.Agrad k) (Icc a' b') x) (Icc a' b') x :=
      ((hAC.differentiableOn (by simp)) x hx).hasDerivWithinAt
    have hlogd : HasDerivWithinAt (fun y ↦ Real.log (T.Agrad k y))
        (derivWithin (T.Agrad k) (Icc a' b') x / T.Agrad k x)
        (Icc a' b') x := hAd.log (hAne x hx)
    have hhx : h x = derivWithin (T.Agrad k) (Icc a' b') x / T.Agrad k x := by
      rw [hh]; exact hlogd.derivWithin (hU x hx)
    refine (hAd.div_const Ams).congr_deriv ?_
    rw [hhx, hr]
    have := hAne x hx
    field_simp
  have hr0 : ∀ x ∈ Icc a' b', |r x| ≤ 1.0015 * (fun i ↦ T.varpiS k ^ i) 0 := by grind
  have hrB := fan_kit_aux_ode hab hW hrC hhC hrd hH hr0 n hlogA
  refine ⟨hrB, ?_⟩
  have h1W : (1 : ℝ) ≤ (fun i ↦ T.varpiS k ^ i) 0 := by rw [hW0]
  have hsin := (fan_kit_aux_sincos hab hW h1W hτC (by positivity : 0 ≤ M * T.psi0 (k + 1)) n hτ).1
  have hsinC : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (T.tauTilt k x)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hG := Kit.Weight.Bdd.mul hab hW (hrC.of_le (by exact_mod_cast le_top))
      (hsinC.of_le (by exact_mod_cast le_top)) hrB hsin
  set Y : ℝ := 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
      (M * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n)) with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hSG : 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
      (M * T.psi0 (k + 1) * ((M * T.psi0 (k + 1) + 1) *
        (2 ^ n * K * ((M * T.psi0 (k + 1)) ^ 2 + 1) + 1) ^ n)) ≤
      T.psi0 (k + 1) * Y := by
    have hMψ : M * T.psi0 (k + 1) ≤ M := mul_le_of_le_one_right hM hψ1
    have hMψ0 : 0 ≤ M * T.psi0 (k + 1) := by positivity
    have h2 : (M * T.psi0 (k + 1)) ^ 2 + 1 ≤ M ^ 2 + 1 := by nlinarith [pow_le_pow_left₀ hMψ0 hMψ 2]
    have h3 : (M * T.psi0 (k + 1) + 1) * (2 ^ n * K * ((M * T.psi0 (k + 1)) ^ 2 + 1) + 1) ^ n ≤
        (M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n := by gcongr
    have e : T.psi0 (k + 1) * Y = 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
        (M * T.psi0 (k + 1) * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n)) := by rw [hY]; ring
    rw [e]
    gcongr
  have hpC : ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt s * (r x * Real.sin (T.tauTilt k x))) (Icc a' b') :=
    contDiffOn_const.mul (hrC.mul hsinC)
  have hp0 := Kit.Weight.Bdd.const_mul hab (Real.sqrt s)
      ((hrC.mul hsinC).of_le (by exact_mod_cast le_top)) hG
  rw [abs_of_pos hsq] at hp0
  have hp : Kit.Weight.Bdd (Φ₀ + Y) (fun m ↦ T.varpiS k ^ (m + 1)) n
      (fun x ↦ Real.sqrt s * (r x * Real.sin (T.tauTilt k x))) (Icc a' b') := by
    intro m hm x hx
    refine (hp0 m hm x hx).trans ?_
    have hϖm : 0 ≤ T.varpiS k ^ m := pow_nonneg hϖ.le m
    calc Real.sqrt s * (2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
          (M * T.psi0 (k + 1) * ((M * T.psi0 (k + 1) + 1) *
            (2 ^ n * K * ((M * T.psi0 (k + 1)) ^ 2 + 1) + 1) ^ n))) *
          T.varpiS k ^ m
        ≤ Real.sqrt s * (T.psi0 (k + 1) * Y) * T.varpiS k ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSG hsq.le) hϖm
      _ = Y * T.varpiS k ^ (m + 1) := by rw [pow_succ, hϖeq]; ring
      _ ≤ (Φ₀ + Y) * T.varpiS k ^ (m + 1) := by
          have : 0 ≤ T.varpiS k ^ (m + 1) := pow_nonneg hϖ.le _
          nlinarith
  have hRsC : ContDiffOn ℝ ∞ (fun x ↦ (Real.sqrt s)⁻¹ * R x) (Icc a' b') := contDiffOn_const.mul hRC
  have hR0 := Kit.Weight.Bdd.const_mul hab (Real.sqrt s)⁻¹ (hRC.of_le (by exact_mod_cast le_top)) hR
  have hRs' : Kit.Weight.Bdd YR (fun m ↦ T.varpiS k ^ (m + 1)) n (fun x ↦ (Real.sqrt s)⁻¹ * R x)
      (Icc a' b') := by
    intro m hm x hx
    refine (hR0 m hm x hx).trans ?_
    have hϖm : 0 ≤ T.varpiS k ^ m := pow_nonneg hϖ.le m
    have h1 : |(Real.sqrt s)⁻¹| * ER ≤ YR * T.varpiS k := by rw [hsdef]; exact hRs
    calc |(Real.sqrt s)⁻¹| * ER * T.varpiS k ^ m ≤
          YR * T.varpiS k * T.varpiS k ^ m := mul_le_mul_of_nonneg_right h1 hϖm
      _ = YR * T.varpiS k ^ (m + 1) := by rw [pow_succ]; ring
  have hp' : Kit.Weight.Bdd (Φ₀ + Y + YR) (fun m ↦ T.varpiS k ^ (m + 1)) n
      (fun x ↦ Real.sqrt s * (r x * Real.sin (T.tauTilt k x)) +
        (Real.sqrt s)⁻¹ * R x) (Icc a' b') :=
    Kit.Weight.Bdd.add hab (hpC.of_le (by exact_mod_cast le_top))
      (hRsC.of_le (by exact_mod_cast le_top)) hp hRs'
  have hΦd : ∀ x ∈ Icc a' b', HasDerivWithinAt
      (fun t ↦ (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
        Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))))
      ((fun x ↦ Real.sqrt s * (r x * Real.sin (T.tauTilt k x)) + (Real.sqrt s)⁻¹ * R x) x)
        (Icc a' b') x := by
    intro x hx
    refine (((htorque x hx).sub_const _).div_const _).congr_deriv ?_
    simp only [hr]
    rw [← hsdef]
    have e1 : κ * T.Agrad k x = s * (T.Agrad k x / Ams) := by rw [hsdef]; field_simp
    rw [e1]
    have e2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    rw [div_eq_iff hsq.ne', add_mul]
    have e3 : (Real.sqrt s)⁻¹ * R x * Real.sqrt s = R x := by field_simp
    rw [e3, show Real.sqrt s * (T.Agrad k x / Ams * Real.sin (T.tauTilt k x)) * Real.sqrt s =
      (Real.sqrt s * Real.sqrt s) * (T.Agrad k x / Ams * Real.sin (T.tauTilt k x)) by ring, e2]
    ring
  refine Kit.Weight.Bdd.of_deriv hab hΦd hp' fun x hx ↦ ?_
  simp only [pow_zero, mul_one]
  exact (hΦ0 x hx).trans (by linarith [hY0, hYR])

end SolutionConstruction
end BoussinesqBlowup
